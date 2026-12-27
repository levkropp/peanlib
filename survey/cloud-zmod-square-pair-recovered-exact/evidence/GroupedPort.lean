import Replay
import FactorView
import Mathlib.FieldTheory.Finite.Basic
namespace Peanlib.CloudZModSquarePair
open Peanlib.Compare Peanlib.ScopeListSum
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
def zone (n : Nat) : ZMod n := Nat.casesOn n (Int.ofNat 1) (fun n => ⟨1 % n.succ, Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zmul (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.mul (fun n a b => ⟨(a.val*b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zadd (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.add (fun n a b => ⟨(a.val+b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zpow (n:Nat) : Nat→ZMod n→ZMod n :=
  Nat.casesOn n (fun k a=>Int.pow a k)
    (fun m=> @npowRec (Fin m.succ) ⟨zone m.succ⟩ ⟨zmul m.succ⟩)

theorem modAddLeft {n:Nat}(hn:0<n)(a b:Nat) : (a%n+b)%n=(a+b)%n := by
  apply readBalanced (u:=a/n) (v:=0)
  calc
    _=n*(a/n)+(a%n+b):=Nat.add_comm _ _
    _=(n*(a/n)+a%n)+b:=(Nat.add_assoc _ _ _).symm
    _=a+b:=congrArg (·+b) (Peanlib.Compare.splitNat hn a)
    _=_:=rfl
theorem modAddRight {n:Nat}(hn:0<n)(a b:Nat) : (a+b%n)%n=(a+b)%n :=
  (congrArg (·%n) (Nat.add_comm _ _)).trans ((modAddLeft hn b a).trans (congrArg (·%n) (Nat.add_comm b a)))
theorem addMulCF (a b c:Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans ((congrArg (fun t=>t+c*b) (Nat.mul_comm c a)).trans (congrArg (fun t=>a*c+t) (Nat.mul_comm c b))))
theorem modMulLeft {n:Nat}(hn:0<n)(a b:Nat) : (a%n*b)%n=(a*b)%n := by
  apply readBalanced (u:=(a/n)*b) (v:=0)
  calc
    _=n*((a/n)*b)+(a%n*b):=Nat.add_comm _ _
    _=(n*(a/n)+a%n)*b:=(congrArg (fun t=>t+a%n*b) (Peanlib.Compare.mulAssoc n (a/n) b).symm).trans (addMulCF (n*(a/n)) (a%n) b).symm
    _=a*b:=congrArg (·*b) (Peanlib.Compare.splitNat hn a)
    _=_:=rfl
theorem squareVal {m:Nat} (h:1<m.succ) (a:ZMod m.succ) :
    (zpow m.succ 2 a).val=(a.val*a.val)%m.succ := by
  have hn := Nat.succ_pos m
  change (((1%m.succ)*a.val)%m.succ*a.val)%m.succ=(a.val*a.val)%m.succ
  rw [smallMod hn h,Nat.one_mul]
  exact modMulLeft hn a.val a.val
theorem halfLtCF {p:Nat} (hp:0<p) : p/2<p := by
  let q := p/2
  change q<p
  by_cases e:q=0
  · exact e.symm ▸ hp
  · have hq:0<q:=Nat.pos_of_ne_zero e
    have hlt : q<q+q := (Nat.add_zero q) ▸ (Nat.add_lt_add_left hq q)
    have E:2*q=q+q:=(Nat.succ_mul 1 q).trans (congrArg (fun t=>t+q) (Nat.one_mul q))
    have hle : 2*q≤p := Nat.le.intro (Peanlib.Compare.splitNat (Nat.succ_pos 1) p)
    exact Nat.lt_of_lt_of_le (E.symm ▸ hlt) hle
theorem squarePair : ∀ (p:Nat) [hp:Fact (factorPrime p)] (x:ZMod p),
    ∃ a b:ZMod p, zadd p (zpow p 2 a) (zpow p 2 b)=x := by
  intro p prime x
  have hprime : 1<p := factorPrimeLower p prime.out
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hprime)
  | succ m =>
    have hn : 0<m.succ := Nat.succ_pos m
    obtain ⟨a,b,ha,hb,h⟩:=exactNat m.succ x.val
    have halfLt : m.succ/2<m.succ := halfLtCF hn
    let A : ZMod m.succ := ⟨a,Nat.lt_of_le_of_lt ha halfLt⟩
    let B : ZMod m.succ := ⟨b,Nat.lt_of_le_of_lt hb halfLt⟩
    refine ⟨A,B,?_⟩
    apply Fin.eq_of_val_eq
    change ((zpow m.succ 2 A).val+(zpow m.succ 2 B).val)%m.succ=x.val
    rw [squareVal hprime A,squareVal hprime B]
    change (a*a%m.succ+b*b%m.succ)%m.succ=x.val
    have H : (Nat.pow a 2+Nat.pow b 2)%m.succ=x.val%m.succ := h
    rw [sqEq,sqEq] at H
    exact (modAddLeft hn (a*a) (b*b%m.succ)).trans ((modAddRight hn (a*a) (b*b)).trans (H.trans (smallMod hn x.isLt)))
end Peanlib.CloudZModSquarePair
#print axioms Peanlib.CloudZModSquarePair.exactNat
#print axioms Peanlib.CloudZModSquarePair.modMulLeft
#print axioms Peanlib.CloudZModSquarePair.squareVal
#print axioms Peanlib.CloudZModSquarePair.squarePair

#print axioms Peanlib.CloudZModSquarePair.addMulCF
#print axioms Nat.div_lt_self
#print axioms Peanlib.CloudZModSquarePair.modAddLeft
#print axioms Peanlib.CloudZModSquarePair.modAddRight

#print axioms Peanlib.CloudZModSquarePair.halfLtCF
