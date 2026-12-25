import SharedEmitter
import AuthorizedTarget
open Lean Peanis PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace PALarge
run_cmd do
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile "new-valid.stream"
  let .ok parsed := parseStream input | throwError "invalid candidate"
  let .some expected := expectedTarget | throwError "missing expected"
  let .some root := selectRoots parsed.nodes parsed.targetId parsed.certId | throwError "invalid roots"
  unless root.target == expected do throwError "wrong target"
  let t1 ← IO.monoMsNow
  IO.println s!"decoded exact target-certificate {t1-t0}ms"
  let .some ((ty,proof),n) := SharedDirect.run expected root.certificate | throwError "emitter rejected"
  let t2 ← IO.monoMsNow
  IO.println s!"shared proof expression emit {t2-t1}ms, interned nodes {n}"
  Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl { name := `PALarge.directProof, levelParams := [], type := ty, value := proof })
  let t3 ← IO.monoMsNow
  IO.println s!"stock kernel addDecl {t3-t2}ms; total {t3-t0}ms"
#print axioms PALarge.directProof
end PALarge