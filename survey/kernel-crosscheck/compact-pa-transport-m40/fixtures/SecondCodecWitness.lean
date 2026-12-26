import CompactTransport
import SecondTraceData
open Lean Elab Command WholeSource
run_cmd do
 let bytes ← IO.FS.readFile "SecondTransport.compact.json"
 let .ok parsed := Json.parse bytes | throwError "invalid transport JSON"
 let .ok data := CompactTransport.decodePinned "37afe31271470843cd1dbfaf34b373659df4ab8fd5d59d7537ab75a05aa0df4a" "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076" bytes | throwError "compact typed decode rejected"
 let expected := CompactTransport.jdata "37afe31271470843cd1dbfaf34b373659df4ab8fd5d59d7537ab75a05aa0df4a" "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076" SecondTraceData.data
 let actual := CompactTransport.jdata "37afe31271470843cd1dbfaf34b373659df4ab8fd5d59d7537ab75a05aa0df4a" "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076" data
 unless expected.compress==actual.compress && parsed.compress==actual.compress do throwError "transport changed typed normalized data"
 logInfo m!"exact canonical roundtrip for every imported source/runtime/environment/frame/target/context row; frames={data.frames.length}"
 let wrong := CompactTransport.decodePinned "wrong" "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076" bytes
 unless wrong.isOk == false do throwError "wrong wire identity accepted"
 let .ok arr := parsed.getArr? | throwError "outer transport"
 let bad := Json.arr (arr.setIfInBounds 0 (.str "foreign-schema"))
 unless (CompactTransport.decode bad).isOk == false do throwError "foreign schema accepted"
 let .ok fs := arr[7]!.getArr? | throwError "frames"
 let .ok first := fs[0]!.getArr? | throwError "first frame"
 let badMode := Json.arr (arr.setIfInBounds 7 (.arr (fs.setIfInBounds 0 (.arr (first.setIfInBounds 2 (.str "Invalid"))))))
 unless (CompactTransport.decode badMode).isOk == false do throwError "wrong frame mode accepted"
 logInfo "wrong wire, foreign schema, and malformed mode rejected"
