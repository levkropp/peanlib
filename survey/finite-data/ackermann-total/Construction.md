# Ackermann as a finite coded PA graph

This is a proof of totality and functionality in first-order PA, not an inference from the computability of a Lean definition. The formula contains only natural number arithmetic, equality, quantification and logical connectives. All beta-code, row, validity and graph notation is expanded by the generators.

## Construction

A trace is represented by two natural numbers coding a finite beta table. Row i uses cells 3i, 3i+1 and 3i+2 for (argument m, argument n, result z). Validity requires the Ackermann recursion equation at each row. For m=0 the row result is n+1. For m+1,0 a strictly earlier row supplies A(m,1). For m+1,n+1 two strictly earlier rows supply t=A(m+1,n) and z=A(m,t). A graph witness consists of such a finite valid table and its last row.

1. Prove arbitrary finite beta-table concatenation by induction on the second table length, appending one cell while preserving earlier cells; both forward and backward cell lookup use remainder uniqueness.
2. Lift that to three-cell rows (append, prefix/suffix copy and inverse, per-row functionality).
3. Prove validity preserved under concatenation and extending a valid root; truncating a valid trace at an earlier row gives a graph witness at that row. These lemmas prove all three graph inversions.
4. Nested PA induction proves totality: induct on m, then n for m+1. Append root rows to existing traces or concatenate the two supplied finite traces before adding the successor root. A separate nested PA induction using the graph inversions proves functionality.
5. A stock Lean clean WellFounded.fix definition is kernel-definitionally equal to the native Mathlib ack. The host bridge derives graph-to-native equality by nested induction and actual graph inversion, and native-to-graph via the PA negative-existential totality and equality transport. The three source recursion theorem ports use the PA graph constructor and functionality receipts. No theorem is credited merely because the graph is total or because the native function computes.

## Reproducibility and frozen receipts

Generators: survey/ackermann-concat.mjs, ackermann-rows.mjs, ackermann-graph.mjs, ackermann-bounds.mjs and corresponding scope-ackermann-* traces scripts. Each generated task/proof is accepted by the Peanis PA checker and its independently rendered standalone stock Lean Replay.lean. Recurrence and bounds source comparisons independently verify actual original Mathlib types, explicit raw type dependency closure, normalized clean types and zero-axiom proofs. The immutable files are:

| Receipt | File | SHA-256 |
|---|---|---|
| ackermann-concat | task.json | `fdcc405845a4de8de5f603632cc75be24142be629f5656a347bb3c5539bfcf52` |
| ackermann-concat | proof.json | `2ce56120e34c0caceab1b5acd88b57eff7558c489a1947d900701290953ef541` |
| ackermann-concat | Replay.lean | `cb5da9edcd7481d4842db1a7a64935a5e88df9b83855285013fbc429d3e00e7a` |
| ackermann-concat | evidence.json | `f6c909e364894ae3d6ecdcbc2ee1ab988472f6b4cde6f98d390b83d40c7f9e5e` |
| ackermann-rows | task.json | `b441748906dc942ce629420822255a7146cd276ffe7262dfb393a5b75fe68836` |
| ackermann-rows | proof.json | `3dffe1f5076f27d7783f8dc735cf98d6d4a584ec7d65c366835fcdb0729881d2` |
| ackermann-rows | Replay.lean | `93dd00aaf9bcb6ea97494a65c1546628eaadab6c4b6de6df656835964a57d87c` |
| ackermann-rows | evidence.json | `3325a62ff42be866ee76a036f835b27b32b8b30a1e33547c7c67351ef89c8d0d` |
| ackermann-graph | task.json | `67f3745e1b3ce42111bfc5396315f20b0a384b077b45efe91fd017be089704c0` |
| ackermann-graph | proof.json | `500baf27fc1ee1c7a24c3b5996c0b4ded70e19a2cc5315144a3a42e886cf2095` |
| ackermann-graph | Replay.lean | `e030e7c929368d67de6d70b7c2b31bc21afa0535afdca6254282b91814504476` |
| ackermann-graph | evidence.json | `b1163c7851e0a7b58251f0ea4d3a6f1b20d9a6eaf45d8c4f163759c1b2112516` |
| ackermann-total | task.json | `d7419738df98cbf7e9c9f766a226118245c54384fd9bc1bb446e162efbd34274` |
| ackermann-total | proof.json | `c6bcf878262fe77c4855aab700ecc6d84c2f97d66e624238031c099161eb6d36` |
| ackermann-total | Replay.lean | `0e28034a31ce4e5153fe4e04013067c1515bf1849a6e61f797bcac977d5bed91` |
| ackermann-total | evidence.json | `25a77ee7ab61bc5b4b80aa726cad47f5546110c8446d7545e3c81b539e12008d` |
| ackermann-bounds-pa | task.json | `d79956e8d055adc928bf7b790f8f97fa3a7e35a0ed69df2eb34ceb8c4ef8b6fe` |
| ackermann-bounds-pa | proof.json | `198f8aa4fac66e25ee714b0dfc80072f86856b6a53c898c7ad4c96dc07e10fdd` |
| ackermann-bounds-pa | Replay.lean | `b3b98f6f1d5a9a06fd42dad7a40ca8c5bbb657ca451f79318543eb8ac7a8aa82` |
| ackermann-bounds-pa | evidence.json | `e220d7021e505ee15366850a59781051ac8b341d33380efa16a580777f2a49af` |
| ackermann-bounds | task.json | `51b6085c706d72c9d02eb0f8872254cdae4b8986839bf782e14933997d9dd845` |
| ackermann-bounds | proof.json | `ed790882fc9198e92d2d685a40bd19aca2229bfc64a2d5c4f485c844a0962e9c` |
| ackermann-bounds | Replay.lean | `644a5d2a5a8c12e6808df4d523f870c091de06f84cc4c9e1928a126686f17616` |
| ackermann-bounds | evidence.json | `cd866ce57c9afbad3f24fae11db280973c34e91484f6e2faa1c6ce9f850242e5` |

Graph totality/functionality is foundational evidence, not an additional Mathlib exact source slot. The source-specific exact fragments separately count the native source theorem identities.
