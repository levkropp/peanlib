#![forbid(unsafe_code)]
use slean_olean::ndjson::{
    alpha_research::baseline_research::{BlockClass, FixedBaselineSession},
    restricted::NamePart,
};
use std::time::Instant;
fn counts(s: &FixedBaselineSession, bytes: &[u8], parts: &[NamePart]) -> ([usize; 3], [usize; 3]) {
    let p = s.partition(bytes, bytes, parts).unwrap();
    let mut n = [0; 3];
    let mut blocks = [0; 3];
    for b in p.blocks() {
        let i = match b.class() {
            BlockClass::StockMatched => 0,
            BlockClass::NewConstant => 1,
            BlockClass::NewInductive => 2,
        };
        n[i] += b.names().len();
        blocks[i] += 1
    }
    (n, blocks)
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert!(args.len() >= 3 && args.len() % 2 == 1);
    for mode in [0, 1, 2] {
        let start = Instant::now();
        let s = match mode {
            0 => FixedBaselineSession::examples_only().unwrap(),
            1 => FixedBaselineSession::expanded_replay().unwrap(),
            _ => FixedBaselineSession::expanded_replay_with_rules().unwrap(),
        };
        println!(
            "mode={mode} stock_names={} authorized_rules={} author_setup_ms={:.2}",
            s.declaration_count(),
            s.rule_sources()
                .iter()
                .map(|r| r.rules().len())
                .sum::<usize>(),
            start.elapsed().as_secs_f64() * 1000.0
        );
        for pair in args[1..].chunks(2) {
            let bytes = std::fs::read(&pair[0]).unwrap();
            let parts = pair[1]
                .split('.')
                .map(|s| NamePart::Str(s.into()))
                .collect::<Vec<_>>();
            let mut elapsed = vec![];
            let mut last = ([0; 3], [0; 3]);
            for _ in 0..3 {
                let t = Instant::now();
                last = counts(&s, &bytes, &parts);
                elapsed.push(t.elapsed().as_secs_f64() * 1000.0)
            }
            elapsed.sort_by(|a, b| a.partial_cmp(b).unwrap());
            println!(
                "{} counts={:?} blocks={:?} warm_partition_median_ms={:.2} samples={elapsed:?}",
                pair[1], last.0, last.1, elapsed[1]
            );
        }
    }
}
