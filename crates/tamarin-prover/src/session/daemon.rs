// Currently GPL 3.0; see README.md for licensing details.

//! Unix-domain socket daemon and JSON-lines client for `tamarin-rs session`.

use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use crate::session::engine::SessionEngine;
use crate::session::protocol::{Request, Response};

/// Default session idle timeout (30 minutes) so forgotten daemons never leak
/// RAM or Maude subprocesses across long scans.
pub(crate) const DEFAULT_IDLE_TIMEOUT_SECS: u64 = 1_800;

/// 64 MiB stack for request handling and HughesPJ pretty-printing on large
/// theories (mirrors `run_interactive` and `init_rayon_pool`).
const DAEMON_STACK_BYTES: usize = 64 * 1024 * 1024;

struct SocketGuard(PathBuf);

impl Drop for SocketGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Bind `socket_path` and serve `engine` until `Request::Stop` or `idle_timeout`
/// elapses without any client connection.
pub(crate) fn serve(
    socket_path: PathBuf,
    idle_timeout: Duration,
    engine: SessionEngine,
) -> Result<(), String> {
    if let Some(parent) = socket_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("create socket dir {}: {e}", parent.display()))?;
    }
    if socket_path.exists() {
        // Only remove a stale socket; refuse to clobber a live session.
        if UnixStream::connect(&socket_path).is_ok() {
            return Err(format!(
                "a session is already running at {}; stop it first or pass --socket=PATH",
                socket_path.display()
            ));
        }
        let _ = std::fs::remove_file(&socket_path);
    }

    let listener = UnixListener::bind(&socket_path)
        .map_err(|e| format!("bind {}: {e}", socket_path.display()))?;
    listener
        .set_nonblocking(true)
        .map_err(|e| format!("set_nonblocking: {e}"))?;
    let _guard = SocketGuard(socket_path.clone());

    let handle = std::thread::Builder::new()
        .name("tamarin-session-daemon".to_string())
        .stack_size(DAEMON_STACK_BYTES)
        .spawn(move || serve_loop(listener, &socket_path, idle_timeout, engine))
        .map_err(|e| format!("spawn daemon thread: {e}"))?;

    handle
        .join()
        .map_err(|_| "session daemon thread panicked".to_string())?
}

fn serve_loop(
    listener: UnixListener,
    socket_path: &Path,
    idle_timeout: Duration,
    mut engine: SessionEngine,
) -> Result<(), String> {
    let mut last_activity = Instant::now();
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                let should_stop = handle_connection(stream, socket_path, &mut engine);
                last_activity = Instant::now();
                if should_stop {
                    return Ok(());
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if !idle_timeout.is_zero() && last_activity.elapsed() >= idle_timeout {
                    return Ok(());
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            Err(e) => {
                return Err(format!("accept failed: {e}"));
            }
        }
    }
}

fn handle_connection(stream: UnixStream, socket_path: &Path, engine: &mut SessionEngine) -> bool {
    let _ = stream.set_nonblocking(false);
    let Ok(writer_stream) = stream.try_clone() else {
        return false;
    };
    let mut reader = BufReader::new(stream);
    let mut writer = writer_stream;
    let mut line = String::new();
    match reader.read_line(&mut line) {
        Ok(0) | Err(_) => return false,
        Ok(_) => {}
    }
    let (response, should_stop) = match serde_json::from_str::<Request>(line.trim()) {
        Ok(req) => engine.handle(req),
        Err(e) => (
            Response::Err {
                message: format!("malformed session request: {e}"),
            },
            false,
        ),
    };
    // Unlink the socket BEFORE replying to `Stop` so the client sees a clean
    // filesystem immediately on return (no race with a follow-up `start`).
    if should_stop {
        let _ = std::fs::remove_file(socket_path);
    }
    if let Ok(encoded) = serde_json::to_string(&response) {
        let _ = writeln!(writer, "{encoded}");
        let _ = writer.flush();
    }
    should_stop
}

/// Send one JSON-line request to the daemon at `socket_path` and decode its
/// single JSON-line response.
pub(crate) fn send_request(socket_path: &Path, req: &Request) -> Result<Response, String> {
    let mut stream = UnixStream::connect(socket_path).map_err(|e| {
        format!(
            "cannot connect to session at {} ({e}); start one with `tamarin-rs session start <theory.spthy>`",
            socket_path.display()
        )
    })?;
    let encoded = serde_json::to_string(req).map_err(|e| format!("serialize request: {e}"))?;
    writeln!(stream, "{encoded}").map_err(|e| format!("write request: {e}"))?;
    stream.flush().map_err(|e| format!("flush request: {e}"))?;

    let mut reader = BufReader::new(stream);
    let mut line = String::new();
    let n = reader
        .read_line(&mut line)
        .map_err(|e| format!("read response: {e}"))?;
    if n == 0 {
        return Err("session daemon closed the connection without replying".to_string());
    }
    serde_json::from_str::<Response>(line.trim()).map_err(|e| format!("decode response: {e}"))
}
