import Replay
import FinTableBase
import Mathlib.Data.Sign.Basic
namespace Peanlib.CloudSignPower
open Peanlib.FinTableBase
def code : SignType → Nat
  | .neg => 0
  | .zero => 1
  | .pos => 2
def decode : Nat→SignType
  | 0 => .neg
  | 1 => .zero
  | _ => .pos
theorem decodeCode (a:SignType) : decode (code a)=a := by cases a <;> rfl
theorem codeInject {a b:SignType} (h:code a=code b) : a=b :=
  (decodeCode a).symm.trans ((congrArg decode h).trans (decodeCode b))
theorem codeBound (a:SignType) : code a≤2 := by cases a <;> decide
def negCF : SignType→SignType
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg
def mulCF (x y:SignType) : SignType :=
  match x with
  | .neg => negCF y
  | .zero => .zero
  | .pos => y
def powCF : Nat→SignType→SignType
  | 0,_ => .pos
  | n+1,a => mulCF (powCF n a) a
def zpowCF : Int→SignType→SignType
  | .ofNat n,a => powCF n a
  | .negSucc n,a => powCF n.succ a
abbrev MulGraph (a u w:Nat) :=
  NPair (a=0 → u+w=2) (NPair (a=1 → w=1) (a=2 → w=u))
abbrev Step (a A B n:Nat) := ∀ i u w, NLt i n → Cell A B i u → Cell A B (i+1) w → MulGraph a u w
abbrev Trace (a n z:Nat) := NEx fun A=>NEx fun B=>NPair (Cell A B 0 2) (NPair (Step a A B n) (Cell A B n z))
abbrev EvenLaw := ∀ a n k z : Nat, NLe a 2 → (a=1→False) → n=k+k → Trace a n z → z=2
abbrev OddLaw := ∀ a n k z : Nat, NLe a 2 → n=(k+k).succ → Trace a n z → z=a
abbrev Cert := NPair AppendLaw (NPair EvenLaw OddLaw)
theorem certificate : Cert := Replay.exportedNegative
theorem appendLaw : AppendLaw := fun A B n z no=>certificate (fun law _=>law A B n z no)
theorem evenLaw : EvenLaw := fun a n k z ha hn h ht=>Decidable.byContradiction fun no=>
  certificate (fun _ rest=>rest (fun law _=>no (law a n k z ha hn h ht)))
theorem oddLaw : OddLaw := fun a n k z ha h ht=>Decidable.byContradiction fun no=>
  certificate (fun _ rest=>rest (fun _ law=>no (law a n k z ha h ht)))
theorem mulGraph (a u:SignType) : MulGraph (code a) (code u) (code (mulCF u a)) := by
  intro h
  apply h
  · cases a <;> cases u <;> intro he <;> first | rfl | exact False.elim ((by decide : code SignType.zero ≠ 0) he) | exact False.elim ((by decide : code SignType.pos ≠ 0) he) 
  · intro h
    apply h
    · cases a <;> cases u <;> intro he <;> first | rfl | exact False.elim ((by decide : code SignType.neg ≠ 1) he) | exact False.elim ((by decide : code SignType.pos ≠ 1) he) 
    · cases a <;> cases u <;> intro he <;> first | rfl | exact False.elim ((by decide : code SignType.neg ≠ 2) he) | exact False.elim ((by decide : code SignType.zero ≠ 2) he) 
theorem trace (s:SignType) (n:Nat) : Trace (code s) n (code (powCF n s)) := by
  intro no
  apply tableExists appendLaw (fun i=>code (powCF i s)) (n+1)
  intro A hA
  apply hA
  intro B ht
  apply no A
  intro hB
  apply hB B
  intro h
  apply h
  · exact ht 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  · intro h
    apply h
    · intro i u w hi hu hw
      have hi' := (nLtIff _ _).mp hi
      have hui : Cell A B i (code (powCF i s)) := ht i ((nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self n)))
      have hwi : Cell A B (i+1) (code (powCF (i+1) s)) := ht (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi'))
      exact (cellUnique hu hui).symm ▸ (cellUnique hw hwi).symm ▸ mulGraph s (powCF i s)
    · exact ht n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
theorem twoMul (k:Nat) : 2*k=k+k :=
  (Nat.mul_comm 2 k).trans ((Nat.mul_succ k 1).trans (congrArg (fun t=>t+k) (Nat.mul_one k)))
theorem powOdd : ∀ (s:SignType) {n:Nat}, (∃ k:Nat, n=2*k+1) → powCF n s=s := by
  intro s n h
  obtain ⟨k,he⟩ := h
  have he' : n=(k+k).succ := he.trans (congrArg Nat.succ (twoMul k))
  exact codeInject (oddLaw (code s) n k _ ((nLeIff _ _).mpr (codeBound s)) he' (trace s n))
theorem powEven : ∀ (s:SignType) {n:Nat}, (∃ k:Nat, n=k+k) → s≠SignType.zero → powCF n s=SignType.pos := by
  intro s n h hn
  obtain ⟨k,he⟩ := h
  have nz : code s≠1 := fun no=>hn (codeInject no)
  exact codeInject (evenLaw (code s) n k _ ((nLeIff _ _).mpr (codeBound s)) nz he (trace s n))
theorem twiceSucc (r:Nat) : r.succ+r.succ=(r+r).succ.succ :=
  (Nat.succ_add r r.succ).trans (congrArg Nat.succ (Nat.add_succ r r))
theorem oddAbs (r:Int) : ∃ k:Nat, (Int.add (Int.mul (Int.ofNat 2) r) (Int.ofNat 1)).natAbs=2*k+1 := by
  cases r with
  | ofNat r => exact ⟨r,rfl⟩
  | negSucc r =>
    refine ⟨r,?_⟩
    change (Int.add (Int.negOfNat (2*r.succ)) (Int.ofNat 1)).natAbs=2*r+1
    rw [(twoMul r.succ).trans (twiceSucc r),twoMul r]
    rfl
theorem evenAbs (r:Int) : ∃ k:Nat, (Int.add r r).natAbs=k+k := by
  cases r with
  | ofNat r => exact ⟨r,rfl⟩
  | negSucc r => exact ⟨r.succ,(twiceSucc r).symm⟩
theorem zpowOdd : ∀ (s:SignType) {z:Int}, (∃ k:Int, z=Int.add (Int.mul (Int.ofNat 2) k) (Int.ofNat 1)) → zpowCF z s=s := by
  intro s z h
  obtain ⟨k,hk⟩ := h
  have he : ∃ r:Nat, z.natAbs=2*r+1 := by
    obtain ⟨r,hr⟩:=oddAbs k
    exact ⟨r,(congrArg Int.natAbs hk).trans hr⟩
  cases z with
  | ofNat n => exact powOdd s he
  | negSucc n => exact powOdd s he
theorem zpowEven : ∀ (s:SignType) {z:Int}, (∃ k:Int,z=Int.add k k) → s≠SignType.zero → zpowCF z s=SignType.pos := by
  intro s z h hn
  obtain ⟨k,hk⟩ := h
  have he : ∃ r:Nat, z.natAbs=r+r := by
    obtain ⟨r,hr⟩:=evenAbs k
    exact ⟨r,(congrArg Int.natAbs hk).trans hr⟩
  cases z with
  | ofNat n => exact powEven s he hn
  | negSucc n => exact powEven s he hn
end Peanlib.CloudSignPower
#print axioms Peanlib.CloudSignPower.certificate
#print axioms Peanlib.CloudSignPower.trace
#print axioms Peanlib.CloudSignPower.oddAbs
#print axioms Peanlib.CloudSignPower.evenAbs
#print axioms Peanlib.CloudSignPower.powOdd
#print axioms Peanlib.CloudSignPower.powEven
#print axioms Peanlib.CloudSignPower.zpowOdd
#print axioms Peanlib.CloudSignPower.zpowEven
