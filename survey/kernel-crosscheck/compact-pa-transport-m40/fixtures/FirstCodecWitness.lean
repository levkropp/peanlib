import CompactTransport
import FirstTraceData
open Lean Elab Command WholeSource
run_cmd do
 let bytes ← IO.FS.readFile "FirstTransport.compact.json"
 let .ok parsed := Json.parse bytes | throwError "invalid transport JSON"
 let .ok data := CompactTransport.decodePinned "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" bytes | throwError "compact typed decode rejected"
 let expected := CompactTransport.jdata "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" FirstTraceData.data
 let actual := CompactTransport.jdata "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" data
 unless expected.compress==actual.compress && parsed.compress==actual.compress do throwError "transport changed typed normalized data"
 logInfo m!"exact canonical roundtrip for every imported source/runtime/environment/frame/target/context row; frames={data.frames.length}"
 let wrong := CompactTransport.decodePinned "wrong" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" bytes
 unless wrong.isOk == false do throwError "wrong wire identity accepted"
 let .ok arr := parsed.getArr? | throwError "outer transport"
 let bad := Json.arr (arr.setIfInBounds 0 (.str "foreign-schema"))
 unless (CompactTransport.decode bad).isOk == false do throwError "foreign schema accepted"
 let .ok fs := arr[7]!.getArr? | throwError "frames"
 let .ok first := fs[0]!.getArr? | throwError "first frame"
 let badMode := Json.arr (arr.setIfInBounds 7 (.arr (fs.setIfInBounds 0 (.arr (first.setIfInBounds 2 (.str "Invalid"))))))
 unless (CompactTransport.decode badMode).isOk == false do throwError "wrong frame mode accepted"
 logInfo "wrong wire, foreign schema, and malformed mode rejected"
