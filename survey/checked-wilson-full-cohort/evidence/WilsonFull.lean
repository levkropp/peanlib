import Replay
import FactorView
import ZModExtBridge
import Mathlib.NumberTheory.Wilson
namespace Peanlib.WilsonFull
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev FactPA (n z:Nat) := NEx fun r=>NEx fun b=>NPair (Cell r b 0 1) (NPair (∀ i x, NLt i n→Cell r b i x→Cell r b (i+1) ((i+1)*x)) (Cell r b n z))
theorem factWitness (app:AppendLaw) (n:Nat) : FactPA n (Nat.factorial n) := by
  intro no; apply tableExists app Nat.factorial (n+1)
  intro r ax; apply ax; intro b tf
  apply no r; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
private theorem smallMod {n i:Nat} (hp:0<n) (hi:i<n) : i%n=i := by
  have E:= (Peanlib.Compare.splitNat hp i).trans (show i=n*0+i by rw [Nat.mul_zero,Nat.zero_add])
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i hp) hi E).2
private theorem castDvd (n f:Nat) (h:zcast n f=zneg n (zone n)) (h1:n≠1) : n∣f+1 := by
  cases n with
  | zero => exact False.elim (Int.noConfusion h)
  | succ n => cases n with
    | zero => exact False.elim (h1 rfl)
    | succ n =>
      let p:=n.succ.succ
      have pp:0<p:=Nat.succ_pos _
      have oneLt:1<p:=Nat.succ_lt_succ (Nat.succ_pos _)
      have r1:1%p=1:=smallMod pp oneLt
      have rn:n.succ%p=n.succ:=smallMod pp (Nat.lt_succ_self _)
      have ef:f%p=(p-(1%p))%p:=congrArg Fin.val h
      rw [r1] at ef
      have ef':f%p=n.succ:=ef.trans rn
      refine ⟨f/p+1,?_⟩
      symm
      calc
        p*(f/p+1)=p*(f/p)+p:=Nat.mul_succ _ _
        _=(p*(f/p)+n.succ)+1:=(Nat.add_assoc (p*(f/p)) n.succ 1).symm
        _=(p*(f/p)+f%p)+1:=congrArg (fun r=>p*(f/p)+r+1) ef'.symm
        _=f+1:=congrArg (fun r=>r+1) (Peanlib.Compare.splitNat pp f)
private theorem forwardCast (p:Nat) (hp:factorPrime p) (e:Nat.factorial (p-1)%p=(p-1)%p) : zcast p (Nat.factorial (p-1))=zneg p (zone p) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (factorPrimeLower _ hp))
  | succ p => cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ (factorPrimeLower _ hp))
    | succ p =>
      let q:=p.succ.succ
      have pos:0<q:=Nat.succ_pos _
      have r:1%q=1:=smallMod pos (Nat.succ_lt_succ (Nat.succ_pos _))
      apply Fin.ext
      change Nat.factorial (q-1)%q=(q-(1%q))%q
      rw [r]
      exact e
theorem exact_forward (p:Nat) [hp:Fact (factorPrime p)] : zcast p (Nat.factorial (p-1))=zneg p (zone p) := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest; apply rest; intro forward conv
  have e := forward p (p-1) (Nat.factorial (p-1)) (primePAFromValue _ hp.out) ((nsubIff _ _ _).mpr rfl) (factWitness app _)
  exact deny (forwardCast p hp.out ((nModEqIff _ _ _).mp e))
theorem exact_iff {p:Nat} (h1:p≠1) : factorPrime p↔zcast p (Nat.factorial (p-1))=zneg p (zone p) := by
  constructor
  · intro hp
    apply Decidable.byContradiction
    intro deny
    apply Replay.exportedNegative
    intro app rest; apply rest; intro forward conv
    have e := forward p (p-1) (Nat.factorial (p-1)) (primePAFromValue _ hp) ((nsubIff _ _ _).mpr rfl) (factWitness app _)
    exact deny (forwardCast p hp ((nModEqIff _ _ _).mp e))
  · intro h
    apply primePAValue p
    intro deny
    apply Replay.exportedNegative
    intro app rest; apply rest; intro forward conv
    exact (conv p (p-1) (Nat.factorial (p-1)) h1 ((nsubIff _ _ _).mpr rfl) (factWitness app _) (dvdGraphPA (castDvd _ _ h h1))) deny
private theorem addMulCF (a b c:Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem modMulRight (m a b c:Nat) (h:a%m=b%m) : (a*c)%m=(b*c)%m := by
  have E:=congrArg (fun z=>z*c) (Peanlib.Compare.writeBalanced h)
  rw [addMulCF,addMulCF,Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc] at E
  exact Peanlib.Compare.readBalanced E
private theorem zcastProduct (p a b:Nat) (hp:0<p) : zcast p (a*b)=zmul p (zcast p a) (zcast p b) := by
  have ra : a%p=(a%p)%p := (smallMod hp (Nat.mod_lt a hp)).symm
  have rb : b%p=(b%p)%p := (smallMod hp (Nat.mod_lt b hp)).symm
  have e1 := modMulRight p a (a%p) b ra
  have e2 := modMulRight p b (b%p) (a%p) rb
  rw [Nat.mul_comm b (a%p),Nat.mul_comm (b%p) (a%p)] at e2
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => apply Fin.ext;exact e1.trans e2
private def zprodList (p:Nat) (l:List Nat) : ZMod p := (l.map (zcast p)).foldr (zmul p) (zone p)
private def natProd (l:List Nat) := l.foldr Nat.mul 1
private theorem zprodCast (p:Nat) (hp:0<p) (l:List Nat) : zprodList p l=zcast p (natProd l) := by
  induction l with
  | nil => cases p <;> rfl
  | cons a l ih =>
    change zmul p (zcast p a) (zprodList p l)=zcast p (a*natProd l)
    rw [ih];exact (zcastProduct p a _ hp).symm
private theorem natProdAppend (l r:List Nat) : natProd (l++r)=natProd l*natProd r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons a l ih =>
    change a*natProd (l++r)=(a*natProd l)*natProd r
    rw [ih];exact (Peanlib.Compare.mulAssoc _ _ _).symm
private theorem rangeSnoc (a n:Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a::List.range' (a+1) (n+1)=a::(List.range' (a+1) n++[a+(n+1)])
    rw [ih]
    rw [Nat.add_right_comm a 1 n,Nat.add_assoc]
private theorem rangeFactorial (n:Nat) : natProd (List.range' 1 n)=Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSnoc,natProdAppend,ih]
    change Nat.factorial n*((1+n)*1)=(n+1)*Nat.factorial n
    rw [Nat.mul_one,Nat.add_comm 1 n,Nat.mul_comm (Nat.factorial n) (n+1)]
def cleanProd (p:Nat) : ZMod p := ((List.range' 1 (p-1)).map (zcast p)).foldr (zmul p) (zone p)
theorem exact_prod (p:Nat) [hp:Fact (factorPrime p)] : cleanProd p=zneg p (zone p) := by
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have E:cleanProd p=zcast p (Nat.factorial (p-1)) := (zprodCast p pos _).trans (congrArg (zcast p) (rangeFactorial _))
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest; apply rest; intro forward conv
  have e := forward p (p-1) (Nat.factorial (p-1)) (primePAFromValue _ hp.out) ((nsubIff _ _ _).mpr rfl) (factWitness app _)
  exact deny (E.trans (forwardCast p hp.out ((nModEqIff _ _ _).mp e)))
end Peanlib.WilsonFull
#print axioms Peanlib.WilsonFull.exact_forward
#print axioms Peanlib.WilsonFull.exact_iff
#print axioms Peanlib.WilsonFull.exact_prod
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.wilsons_lemma,`Peanlib.WilsonFull.exact_forward),(`Nat.prime_iff_fac_equiv_neg_one,`Peanlib.WilsonFull.exact_iff),(`ZMod.prod_Ico_one_prime,`Peanlib.WilsonFull.exact_prod)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
