# Reusable authorized-target CakeML verifier checkpoint

See COMPILER_CHAIN.md for exact pins, official theorem statements and explicit
remaining machine/I/O assumptions. This checkpoint adds an independently
verified arbitrary-authority prefix, not a new production kernel.

- peanisGeneric: all seven theorems checked by exact pinned HOL4. Prefix
  parser preserves separately authorized target across any proof suffix.
  Verify_generic_exact ties verification to exact structural equality of
  target p and prior verified PA certificate checker. Generic_authorized_sound
  yields precise parsed proof target/certificate, closed first-order PA
  derivability and truth in every Nat valuation. Generic_host_sound requires
  successful exit and exact complete record, and independently authenticated
  authority bytes known to decode expected. A short/prefix/wrong report is
  never sufficient.
- peanisGenericProg: proof-producing translator theorem for the entire
  verify_generic function, Arrow (LIST_TYPE NUM) BOOL, no hypotheses.
  peanisGenericWrapper's exact parser roundtrip ties the actual emitted
  83,977-byte AST to official compiler --sexp=true parser.
- peanisRecordText: universally proves the pure text-to-bytes output
  corresponds to generic_record; full TextIO characteristic-formula proof
  is still under development and is not included as a passed theorem.
- GenericAudit.sml reloads all nine generic theorems with no hypotheses,
  normal DISK_THM only and no extra axiom/oracle tags. Standard HOL4
  foundation remains trusted. Actual PA reference equivalence previously
  checked in official pinned stock Lean, with zero axioms.
- Real program produced using the downloaded exact compiler:
  cake --sexp=true < generic-wrapper.sexp > generic-wrapper.S
  cc generic-wrapper.S basis_ffi.c -lm -o generic-wrapper.cake
  AST SHA 8663b2291632f4d8770ac1590f10ca754d4b7d88c1d76bab04ffe75ae7573c92
  assembly SHA 387f563cf5134a94c3aa24ffc59afffc7324e8b1e412aff613baf6c19662c901
  binary SHA fcfd4978ccbe7a0486f01fb6fedbc21ee25d0f3534da3de54d6818d11f212cb7
  Same executable passed 14 explicit tests: three accepts, eleven rejects.
  The separately supplied 168-row carry authorization and independently
  authorized 0=0 both work; carry's valid distinct proof also works.
  Verified record contents by exact byte equality, not merely ACCEPT.
- Exact authority prefix syntax M12-TARGET-1 <count> LF, N/C/A rows,
  T <root> LF; only term/form constructors <=10; prior reference
  restriction, closed first-order root; then ordinary constructor proof
  stream including its independently checked target/root. Host must pin
  exact authority bytes and proof input separately against known task.
  Authority choices are not globally pinned by executable. This is necessary
  for reuse across tasks, not an allowance for untrusted substitution.

Fixed-target generated AST and test report included for previous baseline.
No generated native executable or compiled HOL artifacts included in packet.
No production switch and no new Mathlib proof credit; full application
machine theorem remains blocked by explicit compiler proof-build and
I/O translation obligations.
