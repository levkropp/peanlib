import Replay
import GraphHost
import IntSemantic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Nat
import Mathlib.Tactic.IntervalCases
namespace Peanlib.CloudOrderResidual
open Peanlib.Compare Peanlib.SignedEncoding
set_option maxHeartbeats 16000000
theorem exactGC {k:Nat} (h:0<k) : GaloisConnection (fun n:Nat=> n*k) (fun n:Nat=>n/k) := by
 intro a b
 have hk:nle 1 k := (nltIff 0 k).mpr h
 have q:nQuot b k (b/k) := (ndivIff _ _ _).mpr rfl
 constructor
 · intro ha
   apply (nleIff a (b/k)).mp
   intro deny
   exact Replay.exportedNegative (fun gc _=>gc k a b (b/k) hk q (fun f _=>f ((nleIff _ _).mpr ha) deny))
 · intro hb
   apply (nleIff (a*k) b).mp
   intro deny
   exact Replay.exportedNegative (fun gc _=>gc k a b (b/k) hk q (fun _ f=>f ((nleIff _ _).mpr hb) deny))
theorem exactNoMax : NoMaxOrder Nat := by
 constructor
 intro n
 refine ⟨n+1,(nltIff n (n+1)).mp ?_⟩
 intro deny
 exact Replay.exportedNegative (fun _ rest=>rest (fun succ _=>succ n deny))
theorem codeNotLE (a b:Int) (h:¬b≤a) : ¬nle ((encode b).pos+(encode a).neg) ((encode a).pos+(encode b).neg) := by
 intro e
 have q:Le (encode b) (encode a) := by
   change (encode b).pos+(encode a).neg≤(encode b).neg+(encode a).pos
   rw [Nat.add_comm (encode b).neg (encode a).pos]
   exact (nleIff _ _).mp e
 have z:decode (encode b)≤decode (encode a) := (le_iff _ _).mp q
 rw [decode_encode,decode_encode] at z
 exact h z
theorem exactAddOne {a b:Int} (h:¬b≤a) : a+1≤b := by
 let x:=encode a
 let y:=encode b
 have hg:nle ((x.pos+1)+y.neg) ((x.neg+0)+y.pos) := by
   intro deny
   exact Replay.exportedNegative (fun _ rest=>rest (fun _ gap=>gap x.pos x.neg y.pos y.neg (codeNotLE a b h) (fun e _=>e deny)))
 have z:Le (rawAdd x (natCode 1)) y := (nleIff _ _).mp hg
 have hz:= (le_iff _ _).mp z
 have eqx:=add_correct x (natCode 1) (decode_encode a) (natCode_correct 1)
 rw [eqx,decode_encode b] at hz
 exact hz
theorem exactSubOne {a b:Int} (h:¬b≤a) : a≤b-1 := by
 let x:=encode a
 let y:=encode b
 have hg:nle (x.pos+(y.neg+1)) (x.neg+(y.pos+0)) := by
   intro deny
   exact Replay.exportedNegative (fun _ rest=>rest (fun _ gap=>gap x.pos x.neg y.pos y.neg (codeNotLE a b h) (fun _ e=>e deny)))
 have z:Le x (rawAdd y (rawNeg (natCode 1))) := (nleIff _ _).mp hg
 have hz:= (le_iff _ _).mp z
 have ey:=add_correct y (rawNeg (natCode 1)) (decode_encode b) (neg_correct _ (natCode_correct 1))
 rw [decode_encode a,ey,←Int.sub_eq_add_neg] at hz
 exact hz
#print axioms exactGC
#print axioms exactNoMax
#print axioms exactAddOne
#print axioms exactSubOne
end Peanlib.CloudOrderResidual
