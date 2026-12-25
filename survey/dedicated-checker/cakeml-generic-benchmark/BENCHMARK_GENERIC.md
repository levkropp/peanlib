# Same-work fresh native processes (diagnostic only)
- CakeML exact official v3757 / companion pinned HOL4 compiled the actual
  theorem-linked generic-wrapper.sexp; binary SHA
  fcfd4978ccbe7a0486f01fb6fedbc21ee25d0f3534da3de54d6818d11f212cb7.
- Minimal stock Lean 4.33.1 x86_64 release commit
  819816b2e0a3bf405af45ae5c7af2491d8f5bee6, plain C code generation and leanc
  -O3, Peanis Kernel/Syntax exact pinned source hashes in manifest.
  Native binary SHA f24e9415fb615f3c55900222b3cf6fbaf0b18ac3aca7b017b4538977c3fe5ee9.
  MainGeneric.lean uses exact same constructor protocol and gate; fast mutable
  array representation vs CakeML verified persistent sptree. This Lean benchmark
  adapter itself is not claimed verified; native acceptance is diagnostic.
- Identical stdin bytes for each fresh process, exact stdout and success status
  comparison, no file-specific or precompiled candidate shortcut. 14
  direct differential cases accepted/rejected consistently. Generic carry
  authority 168 rows plus 9,956 proof rows; second independent 0=0 authority
  and small proof; empty input rejection floor.
- 12 ABBA or BAAB blocks, 24 runs/language per case, same input each time.
  First and CPU-accounted repeat happened while official single-thread HOL
  I/O dependencies were building; scheduler variance is high. Second run child
  process CPU times via POSIX getrusage removes scheduler waiting.
- Carry whole-wall medians run 1 Cake 69.063ms, Lean 44.434ms. Run 2 Cake
  71.569ms, Lean 65.842ms. CPU medians Cake 30.291ms, Lean 20.039ms.
  Here the verified-source translated CakeML checker is ~1.51x slower in CPU
  time than minimal native Lean for the realistic fixture.
- Small run 2 wall 2.182/11.568ms Cake/Lean; CPU 1.345/3.560ms.
  Empty input wall 3.720/23.332ms; CPU 1.467/6.696ms. These show a launch
  advantage in CakeML, not intrinsic proof-check acceleration at scale.
- Lean separate stage sample instrumented read / parse / constructor decode /
  equality + accept / exact output. Carry median wall 1.823 / 32.481 / 2.021 /
  13.642 / 5.502ms, high scheduler variability. Cake AST intentionally not
  modified to add timing instrumentation because benchmark should represent
  exact generated candidate. Small and empty cases measure approximate
  launch and I/O floors.
- The expected verified implementation benefit is independent trust, not
  speed. Do not extrapolate source translation plus successful native
  experiment into an executable machine theorem. No production switch.
