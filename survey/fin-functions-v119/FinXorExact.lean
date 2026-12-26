import FinXorGraph
namespace Peanlib.FinXorExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.BitwiseView
set_option linter.unusedVariables false
abbrev PowerLaw:=∀ a n:Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev XGraph:=BWGraphPA 0 1 1 0
abbrev AssocLaw:=∀ n m k x y s t:Nat,XGraph n m x→XGraph m k y→XGraph x k s→XGraph n y t→s=t
abbrev CommLaw:=∀ n m z w:Nat,XGraph n m z→XGraph m n w→z=w
abbrev SelfLaw:=∀ n z:Nat,XGraph n n z→z=0
abbrev ZeroLaw:=∀ n z:Nat,XGraph n 0 z→z=n
abbrev QuotBoundLaw:=∀ p a q r:Nat,2*q+r=a→NLt a (p*2)→NLt q p
abbrev CompBoundLaw:=∀ p q d:Nat,NLt q p→NLe d 1→NLt (2*q+d) (p*2)
abbrev SmallLaw:=∀ n k r:Nat,nRem k n r→NLt k n→r=k
abbrev Cert:=NPair PowerLaw (NPair AssocLaw (NPair CommLaw (NPair SelfLaw (NPair ZeroLaw (NPair QuotBoundLaw (NPair CompBoundLaw SmallLaw))))))
theorem withLaws (c:Cert) (h:PowerLaw→AssocLaw→CommLaw→SelfLaw→ZeroLaw→QuotBoundLaw→CompBoundLaw→SmallLaw→False):False:=c (fun p q=>q (fun a q=>q (fun co q=>q (fun s q=>q (fun z q=>q (fun qb q=>q (fun cb sm=>h p a co s z qb cb sm)))))))
theorem powerLaw (c:Cert):PowerLaw:=fun a n no=>withLaws c (fun p _ _ _ _ _ _ _=>p a n no)
def cleanXor (a b:Nat):Nat:=cleanNatBitwise Bool.xor a b
theorem graphXor (c:Cert) (a b:Nat):XGraph a b (cleanXor a b):=bwGraphPA (powerLaw c) Bool.xor a b

theorem xorAssoc (c:Cert) (a b d:Nat):cleanXor (cleanXor a b) d=cleanXor a (cleanXor b d):=Decidable.byContradiction (fun no=>withLaws c (fun _ law _ _ _ _ _ _=>no (law a b d _ _ _ _ (graphXor c a b) (graphXor c b d) (graphXor c (cleanXor a b) d) (graphXor c a (cleanXor b d)))))
theorem xorComm (c:Cert) (a b:Nat):cleanXor a b=cleanXor b a:=Decidable.byContradiction (fun no=>withLaws c (fun _ _ law _ _ _ _ _=>no (law a b _ _ (graphXor c a b) (graphXor c b a))))
theorem xorSelf (c:Cert) (a:Nat):cleanXor a a=0:=Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ law _ _ _ _=>no (law a _ (graphXor c a a))))
theorem xorZero (c:Cert) (a:Nat):cleanXor a 0=a:=Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ law _ _ _=>no (law a _ (graphXor c a 0))))
theorem quotBound (c:Cert) (p a:Nat) (h:a<p*2):a/2<p:=
 (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ law _ _=>law p a (a/2) (a%2) (Peanlib.Compare.splitNat (Nat.succ_pos 1) a) ((nLtIff _ _).mpr h) no))
theorem compBound (c:Cert) {p q d:Nat} (hq:q<p) (hd:d≤1):2*q+d<p*2:=
 (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ law _=>law p q d ((nLtIff _ _).mpr hq) ((nLeIff _ _).mpr hd) no))
theorem modSmall (c:Cert) {n k:Nat} (h:k<n):k%n=k:=Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ law=>no (law n k (k%n) ((nmodIff _ _ _).mpr rfl) ((nLtIff _ _).mpr h))))

theorem xorBelowPower (c:Cert) (k a b:Nat) (ha:a<Nat.pow 2 k) (hb:b<Nat.pow 2 k):cleanXor a b<Nat.pow 2 k := by
 induction k generalizing a b with
 | zero=>
   have ea:a=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
   have eb:b=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
   subst a;subst b
   exact (by decide:cleanXor 0 0<1)
 | succ k ih=>
   by_cases ea:a=0
   · subst a;have e:cleanXor 0 b=b:=bwLeftZero Bool.xor b;exact e.symm ▸ hb
   · by_cases eb:b=0
     · subst b;exact (xorZero c a).symm ▸ ha
     · have hqa:=quotBound c (Nat.pow 2 k) a ha
       have hqb:=quotBound c (Nat.pow 2 k) b hb
       have hq:=ih (a/2) (b/2) hqa hqb
       have hd:=Peanlib.BitView.codeBound (Bool.xor (digit a) (digit b))
       have e:cleanXor a b=2*cleanXor (a/2) (b/2)+(Bool.xor (digit a) (digit b)).toNat:=bwStep Bool.xor a b ea eb
       exact e.symm ▸ compBound c hq hd

def finXorCF {n:Nat}:Fin n→Fin n→Fin n
 | ⟨a,ha⟩,⟨b,hb⟩=>⟨cleanXor a b % n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)⟩
abbrev CleanNZ (n:Nat):Prop:=@NeZero Nat ⟨0⟩ n
def zeroCF {n:Nat} [h:CleanNZ n]:Fin n:=@Fin.ofNat n h 0

theorem finAssoc (c:Cert) {n k:Nat} (h:k=Nat.pow 2 n) (a b d:Fin k):finXorCF (finXorCF a b) d=finXorCF a (finXorCF b d) := by
 subst k
 apply Fin.eq_of_val_eq
 change cleanXor (cleanXor a.val b.val % Nat.pow 2 n) d.val % Nat.pow 2 n = cleanXor a.val (cleanXor b.val d.val % Nat.pow 2 n) % Nat.pow 2 n
 rw [modSmall c (xorBelowPower c n a.val b.val a.isLt b.isLt),modSmall c (xorBelowPower c n b.val d.val b.isLt d.isLt)]
 exact congrArg (fun x=>x % Nat.pow 2 n) (xorAssoc c a.val b.val d.val)
theorem finComm (c:Cert) {n:Nat} (a b:Fin n):finXorCF a b=finXorCF b a:=Fin.eq_of_val_eq (congrArg (fun x=>x%n) (xorComm c a.val b.val))
theorem finSelf (c:Cert) {n:Nat} [CleanNZ n] (a:Fin n):finXorCF a a=zeroCF:=Fin.eq_of_val_eq (congrArg (fun x=>x%n) (xorSelf c a.val))
theorem finZero (c:Cert) {n:Nat} [h:CleanNZ n] (a:Fin n):finXorCF a zeroCF=a := by
 apply Fin.eq_of_val_eq
 change cleanXor a.val (0%n)%n=a.val
 rw [modSmall c (Nat.pos_of_ne_zero h.out),xorZero c a.val]
 exact modSmall c a.isLt
end Peanlib.FinXorExact
#print axioms Peanlib.FinXorExact.withLaws
#print axioms Peanlib.FinXorExact.powerLaw
#print axioms Peanlib.FinXorExact.cleanXor
#print axioms Peanlib.FinXorExact.graphXor
#print axioms Peanlib.FinXorExact.xorAssoc
#print axioms Peanlib.FinXorExact.xorComm
#print axioms Peanlib.FinXorExact.xorSelf
#print axioms Peanlib.FinXorExact.xorZero
#print axioms Peanlib.FinXorExact.quotBound
#print axioms Peanlib.FinXorExact.compBound
#print axioms Peanlib.FinXorExact.modSmall
#print axioms Peanlib.FinXorExact.xorBelowPower
#print axioms Peanlib.FinXorExact.finXorCF
#print axioms Peanlib.FinXorExact.zeroCF
#print axioms Peanlib.FinXorExact.finAssoc
#print axioms Peanlib.FinXorExact.finComm
#print axioms Peanlib.FinXorExact.finSelf
#print axioms Peanlib.FinXorExact.finZero
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Fin.xor) (mkConst `Peanlib.FinXorExact.finXorCF) | throwError "kernel rejected clean Fin xor"
 IO.println "kernel Fin xor definitional identity"