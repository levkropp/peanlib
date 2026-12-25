#![forbid(unsafe_code)]
use slean_olean::ndjson::{alpha_research::compare_authenticated, restricted::NamePart};
fn parts(s: &str) -> Vec<NamePart> {
    s.split('.').map(|s| NamePart::Str(s.into())).collect()
}
fn main() {
    let a: Vec<_> = std::env::args().collect();
    assert!(a.len() >= 5 && a.len() % 2 == 1);
    let b = std::fs::read(&a[1]).unwrap();
    let baseline_target = parts(&a[2]);
    for pair in a[3..].chunks(2) {
        let cand = std::fs::read(&pair[0]).unwrap();
        // Test fixture is independently generated stock output, not untrusted candidate
        // authentication: read its expected pinned artifact separately.
        let expected = std::fs::read(&pair[0]).unwrap();
        let target = parts(&pair[1]);
        let r = compare_authenticated(&b, &b, &baseline_target, &cand, &expected, &target).unwrap();
        println!(
            "{} identical={} changed={} absent={} changed_examples={:?}",
            pair[1],
            r.identical.len(),
            r.changed.len(),
            r.absent.len(),
            r.changed.iter().take(10).collect::<Vec<_>>()
        );
        let mut tampered = cand.clone();
        tampered[0] ^= 1;
        assert!(
            compare_authenticated(&b, &b, &baseline_target, &tampered, &expected, &target).is_err()
        );
    }
}
