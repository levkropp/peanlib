import KummerValExact
import Mathlib.Data.ZMod.Basic
namespace Peanlib.QR
open KummerVal.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000

abbrev cleanPrime := KummerVal.MathlibView.prime
def zcast (n:Nat):Nat→ZMod n := Nat.casesOn n Int.ofNat (fun n a=>⟨a%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zzero (n:Nat) : ZMod n :=
  match n with
  | 0=> Int.ofNat 0
  | n+1=> ⟨0,Nat.succ_pos _⟩

def sumNat (l:List Nat):Nat:=l.foldr Nat.add 0
def floorPrefix (p q l:Nat):Nat:=sumNat ((List.range' 1 l).map (fun i=>i*q/p))
theorem rangeUpperEq (a k:Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))
theorem rangeSnoc (a k:Nat): List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (rangeUpperEq a k)))
theorem mapAppend (f:Nat→Nat) (l r:List Nat): (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem sumAppend (l r:List Nat): sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm
theorem floorStep (p q l:Nat):floorPrefix p q l.succ=floorPrefix p q l+l.succ*q/p := by
  unfold floorPrefix
  rw [rangeSnoc,mapAppend,sumAppend]
  change sumNat ((List.range' 1 l).map fun i=>i*q/p)+((1+l)*q/p+0)=sumNat ((List.range' 1 l).map fun i=>i*q/p)+l.succ*q/p
  rw [Nat.add_zero,Nat.add_comm 1 l]

abbrev NPr (n:Nat) := nPair (nle 2 n) (∀ d:Nat,nDvd d n→(d=1→False)→d=n)
abbrev FloorStep (p q i x y:Nat) := nEx fun k=>nPair (nQuot (i.succ*q) p k) (y=x+k)
abbrev FloorGraph (p q l z:Nat) := nEx fun a => nEx fun b =>
  nPair (nCell a b 0 0) (nPair (nCell a b l z)
    (∀ i x y:Nat, nle i.succ l → nCell a b i x → nCell a b i.succ y → FloorStep p q i x y))
abbrev FloorTotal := ∀ p q l:Nat,nEx (FloorGraph p q l)
abbrev FloorUnique := ∀ p q l x y:Nat, FloorGraph p q l x → FloorGraph p q l y → x=y
abbrev LatticeLaw := ∀ p q l m x y:Nat,NPr p → (nDvd p q→False) →
  nQuot p 2 l → nQuot q 2 m → FloorGraph p q l x → FloorGraph q p m y → x+y=l*m

theorem cellRem (a b i:Nat):nCell a b i (a % cellMod b i) := by
  have h : 0<cellMod b i := Nat.succ_pos _
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt a h))
  intro no
  apply no (a/cellMod b i)
  exact (splitNat h a).symm.trans (congrArg (·+a%cellMod b i) (Nat.mul_comm _ _))
theorem floorStepValue {p q i y:Nat} (h:FloorStep p q i (floorPrefix p q i) y): y=floorPrefix p q i.succ := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro k hk
  apply hk
  intro hq eq
  exact bad (eq.trans ((congrArg (fun k=>floorPrefix p q i+k) ((ndivIff _ _ _).mp hq)).trans (floorStep p q i).symm))
theorem floorValue {p q l z:Nat} (g:FloorGraph p q l z):z=floorPrefix p q l := by
  apply Decidable.byContradiction
  intro bad
  apply g
  intro a ha; apply ha; intro b hb; apply hb; intro first rest; apply rest; intro last step
  have iter (i:Nat) (hi:i≤l) : nCell a b i (floorPrefix p q i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      let y := a % cellMod b i.succ
      have cy : nCell a b i.succ y := cellRem a b i.succ
      have st := step i _ y ((nltIff _ _).mpr hi) (ih (Nat.le_of_lt hi)) cy
      exact floorStepValue st ▸ cy
  exact bad (singleCell last (iter l (Nat.le_refl l)))
theorem floorAt (total:FloorTotal) (p q l:Nat):FloorGraph p q l (floorPrefix p q l) := by
  intro reject
  apply total p q l
  intro z hz
  have e := floorValue hz
  cases e
  exact hz reject

theorem zcastNeDvd {p q:Nat}(hp:cleanPrime p)(h:zcast p q≠zzero p):¬p∣q := by
  intro hd
  cases p with
  | zero=>exact Nat.not_lt_zero 1 (KummerVal.MathlibView.lower _ hp)
  | succ n=>
    apply h
    apply Fin.ext
    exact (dvdMod _ _).mp hd

theorem latticeNative (law:LatticeLaw)(total:FloorTotal)(p q:Nat)[hp:Fact (cleanPrime p)](h:zcast p q≠zzero p):
    floorPrefix p q (p/2)+floorPrefix q p (q/2)=p/2*(q/2) := by
  apply law p q (p/2) (q/2)
  · exact (nPrimeIff _).mpr ((KummerVal.MathlibView.primeIff _).mpr hp.out)
  · exact fun hd=>zcastNeDvd hp.out h ((nDvdIff _ _).mp hd)
  · exact (ndivIff _ _ _).mpr rfl
  · exact (ndivIff _ _ _).mpr rfl
  · exact floorAt total _ _ _
  · exact floorAt total _ _ _
end Peanlib.QR
#print axioms Peanlib.QR.floorStep
#print axioms Peanlib.QR.floorValue
#print axioms Peanlib.QR.floorAt
#print axioms Peanlib.QR.zcastNeDvd
#print axioms Peanlib.QR.latticeNative
