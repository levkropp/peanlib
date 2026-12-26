import QuotChunkProof
namespace RustQuot
open RustByteGate RustTypedReadback RustLevelFlags SleanMetadata QuotFixture
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem read_raw_chain (names : NameTable) (levels : SparseTable LevelRow) (st mid fin : RawTable)
    (xs ys : List WRow) (hx : readRaw names levels st xs=some mid)
    (hy : readRaw names levels mid ys=some fin) : readRaw names levels st (xs++ys)=some fin := by
  rw [read_raw_append,hx]
  exact hy
theorem tail120 : readRaw quotNames quotLevels raw100 (chunk120++(chunk121))=some raw121 :=
  read_raw_chain quotNames quotLevels raw100 raw120 raw121 chunk120 (chunk121) chunk120_exact chunk121_exact
theorem tail100 : readRaw quotNames quotLevels raw80 (chunk100++(chunk120++(chunk121)))=some raw121 :=
  read_raw_chain quotNames quotLevels raw80 raw100 raw121 chunk100 (chunk120++(chunk121)) chunk100_exact tail120
theorem tail80 : readRaw quotNames quotLevels raw60 (chunk80++(chunk100++(chunk120++(chunk121))))=some raw121 :=
  read_raw_chain quotNames quotLevels raw60 raw80 raw121 chunk80 (chunk100++(chunk120++(chunk121))) chunk80_exact tail100
theorem tail60 : readRaw quotNames quotLevels raw40 (chunk60++(chunk80++(chunk100++(chunk120++(chunk121)))))=some raw121 :=
  read_raw_chain quotNames quotLevels raw40 raw60 raw121 chunk60 (chunk80++(chunk100++(chunk120++(chunk121)))) chunk60_exact tail80
theorem tail40 : readRaw quotNames quotLevels raw20 (chunk40++(chunk60++(chunk80++(chunk100++(chunk120++(chunk121))))))=some raw121 :=
  read_raw_chain quotNames quotLevels raw20 raw40 raw121 chunk40 (chunk60++(chunk80++(chunk100++(chunk120++(chunk121))))) chunk40_exact tail60
theorem tail20 : readRaw quotNames quotLevels raw0 (chunk20++(chunk40++(chunk60++(chunk80++(chunk100++(chunk120++(chunk121)))))))=some raw121 :=
  read_raw_chain quotNames quotLevels raw0 raw20 raw121 chunk20 (chunk40++(chunk60++(chunk80++(chunk100++(chunk120++(chunk121)))))) chunk20_exact tail40
theorem actual_quot_raw : readRaw quotNames quotLevels raw0 quotRows=some raw121 :=
  (congrArg (readRaw quotNames quotLevels raw0) quot_chunks).trans tail20
#print axioms read_raw_chain
#print axioms actual_quot_raw
end RustQuot
