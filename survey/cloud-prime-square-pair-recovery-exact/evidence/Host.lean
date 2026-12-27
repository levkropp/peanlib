import Replay
import FactorView
import IntCongrBridge
import Mathlib.FieldTheory.Finite.Basic
namespace Peanlib.CloudSquarePair
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SignedEncoding Peanlib.SignedCongr
set_option maxHeartbeats 16000000
abbrev Goal (p q x:Nat) := ∃ a b:Nat,a≤q ∧ b≤q ∧ a*a+b*b ≡ x [MOD p]
def boundedDec (P:Nat→Prop) (d:DecidablePred P) : (n:Nat) → Decidable (∃ k,k≤n ∧ P k)
 | 0=>match d 0 with
   | isTrue h=>isTrue ⟨0,Nat.le_refl _,h⟩
   | isFalse h=>isFalse (fun ⟨_k,hk,hp⟩=>h ((Nat.eq_zero_of_le_zero hk) ▸ hp))
 | n+1=>match boundedDec P d n with
   | isTrue h=>isTrue (let ⟨k,hk,hp⟩:=h;⟨k,Nat.le_trans hk (Nat.le_succ _),hp⟩)
   | isFalse h=>match d (n+1) with
     | isTrue e=>isTrue ⟨n+1,Nat.le_refl _,e⟩
     | isFalse e=>isFalse (fun ⟨k,hk,hp⟩=>match Nat.eq_or_lt_of_le hk with
       | Or.inl ek=>e (ek ▸ hp)
       | Or.inr lk=>h ⟨k,Nat.le_of_lt_succ lk,hp⟩)
theorem goalStable (p q x:Nat) : (¬¬Goal p q x)→Goal p q x := by
 intro h
 let P (a b:Nat) : Prop := (a*a+b*b)%p=x%p
 let Pb (a:Nat) : Prop := ∃ b,b≤q ∧ P a b
 let dec : Decidable (∃ a,a≤q ∧ Pb a) := boundedDec Pb (fun a=>boundedDec (P a) (fun b=>inferInstanceAs (Decidable ((a*a+b*b)%p=x%p))) q) q
 have ex : ∃ a,a≤q ∧ Pb a := @Decidable.byContradiction _ dec (fun deny=>h (fun ⟨a,b,ha,hb,hp⟩=>deny ⟨a,ha,b,hb,hp⟩))
 obtain ⟨a,ha,b,hb,hp⟩:=ex
 exact ⟨a,b,ha,hb,hp⟩
theorem sqEq (x:Nat) : Nat.pow x 2=x*x := congrArg (fun n:Nat=>n*x) (Nat.one_mul x)
theorem exactNat (p:Nat) [hp:Fact (factorPrime p)] (x:Nat) : ∃ a b:Nat,a≤p/2 ∧ b≤p/2 ∧ Nat.pow a 2+Nat.pow b 2 ≡ x [MOD p] := by
 have hg:Goal p (p/2) x := by
   apply goalStable
   intro deny
   exact Replay.exportedNegative p (p/2) x (primePAFromValue p hp.out) ((ndivIff _ _ _).mpr rfl) (fun a ha=>ha (fun b hb=>hb (fun leA rest=>rest (fun leB e=>deny ⟨a,b,(nleIff _ _).mp leA,(nleIff _ _).mp leB,(nModEqIff _ _ _).mp e⟩))))
 obtain ⟨a,b,ha,hb,he⟩:=hg
 refine ⟨a,b,ha,hb,?_⟩
 rw [sqEq,sqEq]
 exact he
theorem smallMod {n i:Nat} (hp:0<n) (hi:i<n) : i%n=i := by
  have E:= (Peanlib.Compare.splitNat hp i).trans (show i=n*0+i by rw [Nat.mul_zero,Nat.zero_add])
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i hp) hi E).2
theorem exactInt (p:Nat) [hp:Fact (factorPrime p)] (x:Int) : ∃ a b:Nat,a≤p/2 ∧ b≤p/2 ∧ Int.ModEq (Int.ofNat p) (Int.add (Int.pow (Int.ofNat a) 2) (Int.pow (Int.ofNat b) 2)) x := by
 have hpos:0<p:=Nat.lt_trans (Nat.succ_pos 0) (factorPrimeLower p hp.out)
 obtain ⟨r,er,hr,_⟩:=remRep x (Int.ofNat p) hpos
 obtain ⟨a,b,ha,hb,h⟩:=exactNat p r
 refine ⟨a,b,ha,hb,?_⟩
 change Int.ofNat ((Nat.pow a 2+Nat.pow b 2)%p)= x%Int.ofNat p
 have hm:r%p=r:=smallMod hpos hr
 have hh : (Nat.pow a 2+Nat.pow b 2)%p=r%p := h
 exact (congrArg Int.ofNat (hh.trans hm)).trans er.symm
#print axioms boundedDec
#print axioms goalStable
#print axioms exactNat
#print axioms smallMod
#print axioms exactInt
end Peanlib.CloudSquarePair
