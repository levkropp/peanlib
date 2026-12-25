import DirectEmitter
open Lean Peanis PAData DirectPA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace PAFast
run_cmd do
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile "new-valid.stream"
  let .ok parsed := parseStream input | throwError "invalid candidate stream"
  let .some expected := expectedTarget | throwError "missing authorized target"
  let .some roots := selectRoots parsed.nodes parsed.targetId parsed.certId | throwError "malformed data"
  unless roots.target == expected do throwError "wrong target"
  let pe := qForm expected
  let t1 ← IO.monoMsNow
  let .some proof := emit [] qNil expected pe roots.certificate | throwError "direct derivation emitter rejected"
  let t2 ← IO.monoMsNow
  Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name := `PAFast.directProof, levelParams := [], type := deriveType qNil pe, value := proof})
  let t3 ← IO.monoMsNow
  logInfo m!"data={t1-t0}ms emit={t2-t1}ms stock addDecl={t3-t2}ms total={t3-t0}ms"
#print axioms PAFast.directProof
end PAFast