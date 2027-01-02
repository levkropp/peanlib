import PellSolutionSupport
import QuadDifference
namespace PellMatHost.CheckedPellPowerDifference
open PellMatHost.CheckedPellRecurrence PellMatHost.Compare PellMatHost.CheckedPellSolution
open PellMatHost.CheckedQuad.Difference
abbrev nTrace (b n z:Nat) :=
 nEx fun a=>nEx fun stride=>nPair (nCell a stride 0 1)
   (nPair (∀ i x,nle i.succ n→nCell a stride i x→nCell a stride i.succ (x*b)) (nCell a stride n z))
theorem readPow {b n z:Nat} (trace:nTrace b n z) : z=Nat.pow b n := by
 apply Decidable.byContradiction
 intro bad
 apply trace
 intro a row
 apply row
 intro stride cells
 apply cells
 intro first rest
 apply rest
 intro advance last
 have atIndex (i:Nat) (hi:i≤n) : nCell a stride i (Nat.pow b i) := by
   induction i with
   | zero => exact first
   | succ i ih => exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
 exact bad (singleCell last (atIndex n (Nat.le_refl n)))
theorem realizePow (total : ∀ b n,nEx fun z=>nTrace b n z) (b n:Nat) : nTrace b n (Nat.pow b n) :=
 fun no=>total b n (fun z h => (show nTrace b n (Nat.pow b n) from (readPow h) ▸ h) no)
abbrev DPos (a b:Nat) := 2*a*b
abbrev DNeg (b:Nat) := b*b+1
abbrev EPos (a y p:Nat) := a*y+p
abbrev ENeg (b x y:Nat) := b*y+x
abbrev DRel (a b x y p k:Nat) := EPos a y p+DPos a b*k=ENeg b x y+DNeg b*k
structure PowerDvdCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 powTotal : ∀ b n,nEx fun z=>nTrace b n z
 dvd : ∀ a d b, a*a=d+1 → ∀ n x y p,nPell a d n x y→nTrace b n p→nEx fun k=>DRel a b x y p k
theorem leftDistrib (a b k:Nat) : (a+b)*k=a*k+b*k := by
 calc
  (a+b)*k = k*(a+b) := Nat.mul_comm _ _
  _ = k*a+k*b := Nat.mul_add _ _ _
  _ = a*k+b*k := congrArg₂ Nat.add (Nat.mul_comm _ _) (Nat.mul_comm _ _)
theorem rightCancel {a b c:Nat} (h:a+c=b+c):a=b := by
 induction c with
 | zero => exact h
 | succ c ih => exact ih (Nat.succ.inj h)
theorem sideBound {a b l r k:Nat} (h:a≠b) (e:l+a*k=r+b*k) : k≤l+r := by
 cases Nat.le_total b a with
 | inl le =>
   obtain ⟨c,hc⟩ := Nat.le.dest le
   have cz : c≠0 := by
     intro z
     apply h
     exact hc.symm.trans (by rw [z,Nat.add_zero])
   have cpos : 1≤c := by
     cases c with
     | zero => exact False.elim (cz rfl)
     | succ i => exact Nat.succ_le_succ (Nat.zero_le i)
   have e1 : (l+c*k)+b*k=r+b*k := by
     calc
      (l+c*k)+b*k = l+(b*k+c*k) := (Nat.add_assoc _ _ _).trans (congrArg (l+·) (Nat.add_comm _ _))
      _ = l+(b+c)*k := congrArg (l+·) (leftDistrib b c k).symm
      _ = l+a*k := congrArg (fun t=>l+t*k) hc
      _ = r+b*k := e
   have e2 : l+c*k=r := rightCancel e1
   have kl : k≤c*k := by
     have h1 := Nat.mul_le_mul_right k cpos
     rw [Nat.one_mul] at h1
     exact h1
   exact Nat.le_trans kl (Nat.le_trans (e2 ▸ Nat.le_add_left (c*k) l) (Nat.le_add_left r l))
 | inr le =>
   obtain ⟨c,hc⟩ := Nat.le.dest le
   have cz : c≠0 := by
     intro z
     apply h
     exact (hc.symm.trans (by rw [z,Nat.add_zero])).symm
   have cpos : 1≤c := by
     cases c with
     | zero => exact False.elim (cz rfl)
     | succ i => exact Nat.succ_le_succ (Nat.zero_le i)
   have e1 : (r+c*k)+a*k=l+a*k := by
     calc
      (r+c*k)+a*k = r+(a*k+c*k) := (Nat.add_assoc _ _ _).trans (congrArg (r+·) (Nat.add_comm _ _))
      _ = r+(a+c)*k := congrArg (r+·) (leftDistrib a c k).symm
      _ = r+b*k := congrArg (fun t=>r+t*k) hc
      _ = l+a*k := e.symm
   have e2 : r+c*k=l := rightCancel e1
   have kl : k≤c*k := by
     have h1 := Nat.mul_le_mul_right k cpos
     rw [Nat.one_mul] at h1
     exact h1
   exact Nat.le_trans kl (Nat.le_trans (e2 ▸ Nat.le_add_left (c*k) r) (Nat.le_add_right l r))
theorem getWitness {a b l r:Nat} (e:nEx fun k=>l+a*k=r+b*k) : ∃ k,l+a*k=r+b*k := by
 cases Nat.decEq a b with
 | isTrue he =>
   have eq : l=r := by
     apply Decidable.byContradiction
     intro ne
     exact e fun k hk=>ne (rightCancel (he ▸ hk))
   exact ⟨0,by rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,eq]⟩
 | isFalse he =>
   let p : Nat→Prop := fun k=>l+a*k=r+b*k
   cases boundedDec p (fun k=>Nat.decEq (l+a*k) (r+b*k)) (l+r) with
   | inl h =>
     obtain ⟨k,_,hp⟩ := h
     exact ⟨k,hp⟩
   | inr no =>
     exact False.elim (e fun k hk=>no k (sideBound he hk) hk)
theorem divisorValue (a b:Nat) : (2*(a:Int)*b-(b:Int)*b-1)=value (DPos a b) (DNeg b) := by
 have h0 : value (DPos a b) 0=2*(a:Int)*b := pos _
 have h1 : value 0 (b*b) = -((b:Int)*b) := negative _
 have h2 : value 0 1 = -(1:Int) := negative _
 calc
  (2*(a:Int)*b-(b:Int)*b-1) = ((2*(a:Int)*b)+(-((b:Int)*b)))+(-(1:Int)) := by rw [← Int.sub_eq_add_neg,← Int.sub_eq_add_neg]
  _ = (value (DPos a b) 0+value 0 (b*b))+value 0 1 := by rw [h0,h1,h2]
  _ = value (DPos a b) (DNeg b) := by rw [← add,← add,Nat.add_zero,Nat.zero_add,Nat.add_zero]
theorem expressionValue (a b x y p:Nat) : ((y:Int)*((a:Int)-b)+(p:Int)-(x:Int))=value (EPos a y p) (ENeg b x y) := by
 have h0 : (y:Int)=value y 0 := (pos y).symm
 have h1 : (a:Int)-(b:Int)=value a b := (as_sub a b).symm
 have h2 : (p:Int)=value p 0 := (pos p).symm
 have h3 : -(x:Int)=value 0 x := (negative x).symm
 calc
  ((y:Int)*((a:Int)-b)+(p:Int)-(x:Int)) = ((y:Int)*((a:Int)-b)+(p:Int))+(-(x:Int)) := Int.sub_eq_add_neg
  _ = (value y 0 * value a b+value p 0)+value 0 x := by rw [← h0,← h1,← h2,← h3]
  _ = value (EPos a y p) (ENeg b x y) := by
   rw [← mul,← add,← add,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.add_zero,Nat.add_zero,Nat.mul_comm y a,Nat.mul_comm y b]
theorem dvdCF (C:PowerDvdCert) (a:Nat) (a1:1<a) (b n:Nat) : (2*(a:Int)*b-(b:Int)*b-1) ∣ (ynClean a a1 n:Int)*((a:Int)-b)+(Nat.pow b n:Nat)-(xnClean a a1 n:Int) := by
 let x := xnClean a a1 n
 let y := ynClean a a1 n
 let p := Nat.pow b n
 have htr : nPell a (a*a-1) n x y := (pellIff C.total a (a*a-1) n x y).mpr rfl
 obtain ⟨k,hk⟩ := getWitness (C.dvd a (a*a-1) b (paramCF a a1) n x y p htr (realizePow C.powTotal b n))
 refine ⟨value 0 k,?_⟩
 change (y:Int)*((a:Int)-b)+(p:Int)-(x:Int) = (2*(a:Int)*b-(b:Int)*b-1)*value 0 k
 rw [expressionValue,divisorValue,← mul,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
 exact (eq (EPos a y p) (ENeg b x y) (DNeg b*k) (DPos a b*k)).mpr hk
end PellMatHost.CheckedPellPowerDifference
#print axioms PellMatHost.CheckedPellPowerDifference.dvdCF
#print axioms PellMatHost.CheckedPellPowerDifference.readPow
#print axioms PellMatHost.CheckedPellPowerDifference.realizePow
#print axioms PellMatHost.CheckedPellPowerDifference.leftDistrib
#print axioms PellMatHost.CheckedPellPowerDifference.sideBound
#print axioms PellMatHost.CheckedPellPowerDifference.getWitness
#print axioms PellMatHost.CheckedPellPowerDifference.divisorValue
#print axioms PellMatHost.CheckedPellPowerDifference.expressionValue
