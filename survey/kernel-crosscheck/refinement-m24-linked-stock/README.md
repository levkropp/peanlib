# Linked stock Peanis v0.0.2 candidate, with dual receipt provenance

The second isolated checked-stock candidate factors the identical verified
proof body from its self-contained source: the first stock kernel check
imports pinned, precompiled Peanis support; the independently compiled
standalone source embeds that support. No extra axiom is assumed, and
the exact original certificate acceptance theorem is retained.

Previous candidate: 7470659aed1d47b803bc0f8935e942a853078b94.
Linked local candidate: c72f0ed14a6c4ff08610a32eabc36c181b481889.
Versioned candidate on top of the public main (preserving its Peanlib
link): 5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0.
Source branch: https://github.com/levkropp/peanis/tree/v0.0.2-stock-candidate
Neither the public main nor v0.0.1 tag was moved. The new checkout is
opt-in via PEANIS_FAST_ROOT; the old Peanis pin and historical
receipts remain separate. No slean or CakeML acceptance is trusted.

On exact same input, the two candidate exporters' canonical LF-normalized
standalone source digest is identical (medium and large). Three alternating
first CLI verification runs: medium self-contained median 5125ms vs
linked 2610ms, large self-contained 9281ms vs linked 5984ms; no changes
in the independently emitted proof body. The verified linked CLI
reports verificationSource: linked-stock-v1. Actual checked regression
includes 12 forced/hybrid/legacy/invalid cases, and independent
standalone small/medium exact six-line stock audits. The full versioned
candidate builds 116 jobs and its original audit checks 1108 project
theorems and 127 rule projections with zero axioms; MCP 72 requests pass.

The actual linked-stock pipeline pilot reused the historical Nat.bit_mod_two
and Nat.bodd_bit source corpus: raw original typed declarations and
normalized fresh type assignment both exactly match previous audit logs.
One paired full run, including check/verify/emit/standalone, graph bridge
and both fresh source imports: legacy 20.968s, linked 17.704s; first
proof pipeline alone 9.593s vs 6.266s. Single full-workflow timing, not a
general end-to-end benchmark. Historical proof artifacts remain intact.

The final versioned candidate emitted the same canonical standalone source
as the linked pilot (SHA256
2a363ef07f138556baaa07b9f190267bf4a905291003d70d1495ddaaecddd216).
Actual opt-in Peanlib producer independently compiled it and recorded
the new schema separately; test-checked-receipts.mjs and the dedicated
v002-stock-receipt fixture exercise dual historical/current provenance.
No new source credit from the historical migration pilot.
