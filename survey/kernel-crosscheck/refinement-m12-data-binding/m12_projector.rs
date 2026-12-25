//! Fixed independently stock-authenticated fixture demo. No caller expected
//! artifact, no caller target, certificate root, or projection input.
#![forbid(unsafe_code)]
use slean_olean::ndjson::alpha_research::baseline_research::{
    FixedBaselineSession, data_binding::bind_verified_candidate,
};
use std::{
    io::{self, Write},
    time::Instant,
};
const EXPECTED: &[u8] = include_bytes!("m12_expected_verified.ndjson");
fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let candidate = args.next().ok_or("expected one candidate NDJSON path")?;
    if args.next().is_some() {
        return Err("only candidate NDJSON path is accepted".into());
    }
    let start = Instant::now();
    let raw = std::fs::read(candidate).map_err(|e| e.to_string())?;
    // Fixed exact independently stock-authenticated example fixture. The
    // generic binding API requires an independently authenticated artifact.
    if raw != EXPECTED {
        return Err("candidate is not the pinned authenticated Replay.verified bytes".into());
    }
    let session = FixedBaselineSession::expanded_replay()?;
    let setup = Instant::now();
    let bound = bind_verified_candidate(&session, &raw, EXPECTED)?;
    let projected = Instant::now();
    let bytes = bound.encode();
    io::stdout()
        .lock()
        .write_all(bytes.as_bytes())
        .map_err(|e| e.to_string())?;
    eprintln!(
        "M12 source-bound constructor rows={} frozen roots={:?}/{:?} setup_ms={:.2} partition_projection_ms={:.2} total_ms={:.2}",
        bound.node_count(),
        bound.target_frozen_id(),
        bound.certificate_frozen_id(),
        setup.duration_since(start).as_secs_f64() * 1000.0,
        projected.duration_since(setup).as_secs_f64() * 1000.0,
        start.elapsed().as_secs_f64() * 1000.0
    );
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("M12 projector rejected: {e}");
        std::process::exit(1)
    }
}
