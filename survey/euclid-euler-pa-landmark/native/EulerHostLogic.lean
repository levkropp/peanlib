import KummerValExact
namespace Peanlib.EuclidEuler
open KummerVal.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

-- Same computational list/monoid definitions as the prior exact divisor
-- gateway, but only the isolated KummerVal namespace is imported here.
abbrev cleanPrime := KummerVal.MathlibView.prime
def cleanDvdDec (d n:Nat) : Decidable (d∣n) :=
  decidable_of_decidable_of_iff (dvdMod d n).symm
def divFilter (n:Nat) (l:List Nat) := l.filter fun d => @decide (d∣n) (cleanDvdDec d n)
def sumNat (l:List Nat) := l.foldr Nat.add 0
def scan (n l:Nat) := sumNat (divFilter n (List.range' 1 l))
def properSum (n:Nat) := sumNat ((divFilter n (List.range' 1 (n-1))).map id)
def cleanPerfect (n:Nat) := properSum n=n ∧ 0<n
def mersenneVal (k:Nat) := Nat.pow 2 k-1

theorem rangeUpperEq (a k:Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))
theorem rangeSnoc (a k:Nat): List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (rangeUpperEq a k)))

theorem filterStep (n d:Nat) (l:List Nat) : divFilter n (d::l) =
    (match @decide (d∣n) (cleanDvdDec d n) with
     | false => divFilter n l
     | true => d::divFilter n l) := by
  let : Decidable (d∣n) := cleanDvdDec d n
  by_cases h:d∣n
  · have e : @decide (d∣n) (cleanDvdDec d n)=true := decide_eq_true h
    calc
      divFilter n (d::l)=d::divFilter n l := List.filter_cons_of_pos e
      _ = _ := by rw [e]
  · have e : @decide (d∣n) (cleanDvdDec d n)=false := decide_eq_false h
    calc
      divFilter n (d::l)=divFilter n l := List.filter_cons_of_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))
      _ = _ := by rw [e]

theorem filterAppend (n:Nat) (l r:List Nat): divFilter n (l++r)=divFilter n l++divFilter n r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change divFilter n (a::(l++r))=divFilter n (a::l)++divFilter n r
    rw [filterStep,filterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
      rw [e]
      exact congrArg (List.cons a) ih
    · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
      rw [e]
      exact ih

theorem sumAppend (l r:List Nat): sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

theorem sumMapId (l:List Nat) : sumNat (l.map id)=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a+·) ih

theorem scanStep (n i:Nat): scan n i.succ =
    if @decide (i.succ∣n) (cleanDvdDec _ _)=true then scan n i+i.succ else scan n i := by
  unfold scan
  rw [rangeSnoc,filterAppend,sumAppend,Nat.add_comm 1 i]
  rw [filterStep]
  let : Decidable (i.succ∣n) := cleanDvdDec _ _
  by_cases h:i.succ∣n
  · have e : @decide (i.succ∣n) (cleanDvdDec _ _)=true := decide_eq_true h
    rw [e]; exact congrArg (_+·) (Nat.add_zero _)
  · have e : @decide (i.succ∣n) (cleanDvdDec _ _)=false := decide_eq_false h
    rw [e]; exact Nat.add_zero _

theorem scanHit (n i:Nat) (h:i.succ∣n):scan n i.succ=scan n i+i.succ := by
  rw [scanStep,@decide_eq_true _ (cleanDvdDec _ _) h];rfl

theorem scanMiss (n i:Nat) (h:¬i.succ∣n):scan n i.succ=scan n i := by
  rw [scanStep,@decide_eq_false _ (cleanDvdDec _ _) h];rfl

theorem scanLast (n:Nat) (hn:0<n): scan n n=properSum n+n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    have h : n.succ∣n.succ := ⟨1,(Nat.mul_one _).symm⟩
    change scan n.succ n.succ=sumNat ((divFilter n.succ (List.range' 1 n)).map id)+n.succ
    exact (scanHit _ _ h).trans (congrArg (·+n.succ) (sumMapId _).symm)

abbrev NPr (n:Nat) := nPair (nle 2 n) (∀ d:Nat,nDvd d n→(d=1→False)→d=n)
abbrev SumStep (n i x y:Nat) := nPair (nDvd i.succ n → y=x+i.succ) ((nDvd i.succ n → False) → y=x)
abbrev SumGraph (n l z:Nat) := nEx fun a => nEx fun b =>
  nPair (nCell a b 0 0) (nPair (nCell a b l z)
    (∀ i x y:Nat, nle i.succ l → nCell a b i x → nCell a b i.succ y → SumStep n i x y))
abbrev Sigma (n z:Nat) := SumGraph n n z
abbrev SumTotal := ∀ n l:Nat,nEx (SumGraph n l)

theorem cellRem (a b i:Nat):nCell a b i (a % cellMod b i) := by
  have h : 0<cellMod b i := Nat.succ_pos _
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt a h))
  intro no
  apply no (a/cellMod b i)
  exact (splitNat h a).symm.trans (congrArg (·+a%cellMod b i) (Nat.mul_comm _ _))

theorem sumStepValue {n i y:Nat} (h:SumStep n i (scan n i) y): y=scan n i.succ := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro yes no
  let : Decidable (i.succ∣n) := cleanDvdDec _ _
  by_cases hd:i.succ∣n
  · exact bad ((yes ((nDvdIff _ _).mpr hd)).trans (scanHit _ _ hd).symm)
  · exact bad ((no (fun p=>hd ((nDvdIff _ _).mp p))).trans (scanMiss _ _ hd).symm)

theorem sumValue {n l z:Nat} (g:SumGraph n l z):z=scan n l := by
  apply Decidable.byContradiction
  intro bad
  apply g
  intro a ha; apply ha; intro b hb; apply hb; intro first rest; apply rest; intro last step
  have iter (i:Nat) (hi:i≤l) : nCell a b i (scan n i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      let y := a % cellMod b i.succ
      have cy : nCell a b i.succ y := cellRem a b i.succ
      have st := step i _ y ((nltIff _ _).mpr hi) (ih (Nat.le_of_lt hi)) cy
      exact sumStepValue st ▸ cy
  exact bad (singleCell last (iter l (Nat.le_refl l)))

theorem sumAt (total:SumTotal) (n l:Nat):SumGraph n l (scan n l) :=
  by
  intro reject
  apply total n l
  intro z hz
  have e := sumValue hz
  cases e
  exact hz reject

abbrev EvenGraph (n:Nat) := nEx fun a=>n=a+a
abbrev PerfectGraph (n:Nat) := nPair (n≠0) (Sigma n (2*n))
abbrev PowerGraph (a k p:Nat) := nTrace (fun _ x=>x*a) k p
abbrev EvenPerfectGraph (n:Nat) := nPair (EvenGraph n) (PerfectGraph n)
abbrev EulerForm (n:Nat) := nEx fun k=>nEx fun p=>nEx fun m=>
  nPair (PowerGraph 2 k p) (nPair (NPr m) (nPair (m.succ=2*p) (n=p*m)))
abbrev EulerLaw := ∀ n:Nat,nPair (EvenPerfectGraph n → EulerForm n) (EulerForm n → EvenPerfectGraph n)
abbrev NativeForm (n:Nat) := ∃ k:Nat, cleanPrime (mersenneVal k.succ) ∧ n=Nat.pow 2 k*mersenneVal k.succ

theorem doubleEq (n:Nat):2*n=n+n := (Nat.succ_mul 1 n).trans (congrArg (·+n) (Nat.one_mul n))
theorem fromPerfectGraph {n:Nat} (h:PerfectGraph n):cleanPerfect n := by
  have nz : n≠0 := fun e=>h fun no _=>no e
  have hv : scan n n=2*n := by
    apply Decidable.byContradiction
    intro bad
    exact h fun _ g=>bad (sumValue g).symm
  have pos := Nat.pos_of_ne_zero nz
  refine ⟨?_,pos⟩
  have e : n+properSum n=n+n := (Nat.add_comm n (properSum n)).trans ((scanLast n pos).symm.trans (hv.trans (doubleEq n)))
  exact (undo n (properSum n)).symm.trans ((congrArg (·-n) e).trans (undo n n))

theorem toPerfectGraph (total:SumTotal) {n:Nat} (h:cleanPerfect n):PerfectGraph n := by
  have hv : scan n n=2*n := (scanLast n h.2).trans ((congrArg (·+n) h.1).trans (doubleEq n).symm)
  intro reject
  exact reject (Nat.ne_of_gt h.2) (hv ▸ sumAt total n n)

theorem powAt (a k:Nat):PowerGraph a k (Nat.pow a k) :=
  (traceIff (f:=fun j=>Nat.pow a j) rfl (fun _=>rfl) k _
    (KummerVal.Checked.power_total.exportedNegative a k)).mpr rfl
theorem powValue {a k p:Nat} (g:PowerGraph a k p):p=Nat.pow a k :=
  readTrace (f:=fun j=>Nat.pow a j) rfl (fun _=>rfl) g

theorem powTwoBound (k:Nat):k.succ≤Nat.pow 2 k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have q:1≤Nat.pow 2 k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) ih
    have h: k.succ.succ≤Nat.pow 2 k+1 := Nat.succ_le_succ ih
    have e : Nat.pow 2 k.succ=Nat.pow 2 k+Nat.pow 2 k :=
      (Nat.mul_succ _ 1).trans (congrArg (·+Nat.pow 2 k) (Nat.mul_one _))
    exact Nat.le_trans h (e.symm ▸ Nat.add_le_add_left q _)

theorem succPred (x:Nat) (h:0<x):(x-1).succ=x := by
  cases x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ x => rfl

theorem mersenneSucc (k:Nat): (mersenneVal k.succ).succ=2*Nat.pow 2 k := by
  have pos : 1≤Nat.pow 2 k.succ := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (powTwoBound _)
  exact (succPred _ pos).trans (Nat.mul_comm _ _)

theorem mersenneExact {k p m:Nat} (hp:PowerGraph 2 k p) (hm:m.succ=2*p):
    m=mersenneVal k.succ := by
  have h := hm.trans (congrArg (2*·) (powValue hp))
  exact Nat.succ.inj (h.trans (mersenneSucc k).symm)

theorem nativeBound (n:Nat) :
 Stable (∃ k:Nat,primeNat (mersenneVal k.succ) ∧ n=Nat.pow 2 k*mersenneVal k.succ) :=
  byBound (P:=fun k=>primeNat (mersenneVal k.succ) ∧ n=Nat.pow 2 k*mersenneVal k.succ) n.succ
    (fun k h => by
      have mpos:1≤mersenneVal k.succ := Nat.le_of_lt h.1.1
      have pLe:Nat.pow 2 k≤n := h.2.symm ▸ ((Nat.le_of_eq (Nat.mul_one _).symm).trans (Nat.mul_le_mul_left _ mpos))
      exact ⟨k,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (powTwoBound k)) pLe),h⟩)

theorem fromEulerForm {n:Nat} (g:EulerForm n):NativeForm n := by
  have ex:∃ k:Nat,primeNat (mersenneVal k.succ) ∧ n=Nat.pow 2 k*mersenneVal k.succ := by
    apply (nativeBound n).take
    intro reject
    apply g; intro k h; apply h; intro p h; apply h; intro m h; apply h
    intro hp rest; apply rest; intro hpr tail; apply tail; intro hm hn
    have em := mersenneExact hp hm
    have ep := powValue hp
    exact reject ⟨k,em ▸ ((nPrimeIff _).mp hpr),hn.trans (congrArg₂ Nat.mul ep em)⟩
  obtain ⟨k,hp,hn⟩ := ex
  exact ⟨k,(KummerVal.MathlibView.primeIff _).mp hp,hn⟩

theorem toEulerForm {n:Nat} (g:NativeForm n):EulerForm n := by
  obtain ⟨k,hp,hn⟩ := g
  intro reject; apply reject k; intro h; apply h (Nat.pow 2 k); intro h; apply h (mersenneVal k.succ)
  intro h; apply h (powAt 2 k); intro rest
  apply rest ((nPrimeIff _).mpr ((KummerVal.MathlibView.primeIff _).mpr hp))
  intro tail; exact tail (mersenneSucc k) hn

theorem forward (law:EulerLaw) (total:SumTotal) {n:Nat} (h:Even n) (hp:cleanPerfect n):NativeForm n := by
  have ge : EvenGraph n := (nEvenIff _).mpr h
  have gp := toPerfectGraph total hp
  have gf:EulerForm n := by
    intro reject
    apply law n
    intro forward _
    exact forward (fun reject => reject ge gp) reject
  exact fromEulerForm gf

theorem backward (law:EulerLaw) {n:Nat} (h:NativeForm n):Even n ∧ cleanPerfect n := by
  let : Stable (Even n) := stableEven n
  let : Stable (cleanPerfect n) := andStable
  apply Stable.take
  intro reject
  apply law n
  intro _ back
  apply back (toEulerForm h)
  intro ev pf
  exact reject ⟨(nEvenIff _).mp ev,fromPerfectGraph pf⟩

theorem characterize (law:EulerLaw) (total:SumTotal) {n:Nat}:
    Even n ∧ cleanPerfect n ↔ NativeForm n :=
  ⟨fun h=>forward law total h.1 h.2,backward law⟩
end Peanlib.EuclidEuler
#print axioms Peanlib.EuclidEuler.sumValue
#print axioms Peanlib.EuclidEuler.sumAt
#print axioms Peanlib.EuclidEuler.fromPerfectGraph
#print axioms Peanlib.EuclidEuler.toPerfectGraph
#print axioms Peanlib.EuclidEuler.fromEulerForm
#print axioms Peanlib.EuclidEuler.toEulerForm
#print axioms Peanlib.EuclidEuler.characterize

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in [`Peanlib.EuclidEuler.scanStep,`Peanlib.EuclidEuler.scanLast,`Peanlib.EuclidEuler.sumValue,`Peanlib.EuclidEuler.fromPerfectGraph,`Peanlib.EuclidEuler.powValue,`Peanlib.EuclidEuler.powAt,`Peanlib.EuclidEuler.powTwoBound,`Peanlib.EuclidEuler.mersenneSucc,`Peanlib.EuclidEuler.mersenneExact,`Peanlib.EuclidEuler.nativeBound,`Peanlib.EuclidEuler.fromEulerForm,`Peanlib.EuclidEuler.toEulerForm,`Peanlib.EuclidEuler.characterize] do
    let some ci := env.find? name | continue
    let some v := ci.value? true | continue
    for n in v.getUsedConstants.toList do
      let a ← collectAxioms n
      unless a.isEmpty do logInfo m!"{name}: {n}: {a}"
