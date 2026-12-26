import NormSub
import NNRatDivisionSupport
import PSumReplay
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Lean.Elab.Command
namespace Peanlib.RangePadicExact
open Peanlib.Compare Peanlib.PadicNormExact Peanlib.RatValuation Peanlib.PadicNormAdd
open Peanlib.RatOrderBridge
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Good p x y d := nPair (nDvd p x) (nPair (nDvd p y) (¬nDvd p d))
abbrev Red x y d := nPair (x*y=0) (∀ k,nDvd k (x+y)→nDvd k d→k=1)
abbrev GoodFromVal := ∀ p x y d a b,nPrime p→Red x y d→Peanlib.ValuationView.nVal p (x+y) a→Peanlib.ValuationView.nVal p d b→nle b.succ a→Good p x y d
abbrev ValFromGood := ∀ p x y d a b,nPrime p→Good p x y d→x+y≠0→Peanlib.ValuationView.nVal p (x+y) a→Peanlib.ValuationView.nVal p d b→nle b.succ a
abbrev Cross (a b d c e f x y g:Nat) := x*(d*f)+(b*(f*g)+e*(d*g))=y*(d*f)+(a*(f*g)+c*(d*g))
abbrev InputGood p n A B C D E F := ∀ i a b d,nle i.succ n→nCell A B i a→nCell C D i b→nCell E F i d→Good p a b d
abbrev Rule n A B C D E F S T U W H J := ∀ i a b d c e f x y g,nle i.succ n→nCell S T i.succ a→nCell U W i.succ b→nCell H J i.succ d→nCell A B i c→nCell C D i e→nCell E F i f→nCell S T i x→nCell U W i y→nCell H J i g→nPair (Red x y g) (Cross a b d c e f x y g)
abbrev RangeLaw := ∀ p n A B C D E F S T U W H J x y g,nPrime p→nCell S T n 0→nCell U W n 0→nCell H J n 1→InputGood p n A B C D E F→Rule n A B C D E F S T U W H J→nCell S T 0 x→nCell U W 0 y→nCell H J 0 g→Good p x y g
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair GoodFromVal (nPair ValFromGood (nPair RangeLaw AppendLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `PSumReplay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.RangePadicExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full rational range PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.RangePadicExact.certified,levelParams:=[],type:=ty,value:=mkConst `PSumReplay.exportedNegative})
theorem goodFrom : GoodFromVal := fun p x y d a b h r g v l no=>certified (fun f _=>f p x y d a b h r g v l no)
theorem valFrom : ValFromGood := fun p x y d a b h r z g v no=>certified (fun _ rest=>rest (fun f _=>f p x y d a b h r z g v no))
theorem rangeGood : RangeLaw := fun p n A B C D E F S T U W H J x y g h e1 e2 e3 inp rule p1 p2 p3 no=>certified (fun _ rest=>rest (fun _ tail=>tail (fun f _=>f p n A B C D E F S T U W H J x y g h e1 e2 e3 inp rule p1 p2 p3 no)))
theorem appendLaw : AppendLaw := fun a b n y no=>certified (fun _ rest=>rest (fun _ tail=>tail (fun _ f=>f a b n y no)))
abbrev Table (a b n:Nat) (f:Nat→Nat) := ∀ i,nle i.succ n→nCell a b i (f i)
theorem tableExists (f : Nat→Nat) (n:Nat):nEx fun a=>nEx fun b=>Table a b n f := by
  induction n with
  | zero =>
    intro no;apply no 0;intro no';apply no' 0;intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nltIff _ _).mp hi))
  | succ n ih =>
    intro no;apply ih;intro a ax;apply ax;intro b old
    apply appendLaw a b n (f n)
    intro c cx;apply cx;intro d both;apply both;intro last keep
    apply no c;intro no';apply no' d;intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have h : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nltIff _ _).mp hi)) e
      exact keep i (f i) ((nltIff _ _).mpr h) (old i ((nltIff _ _).mpr h))
def cleanSum (n:Nat) (F:Nat→Rat) : Rat := ((List.range n).map F).foldr add rzero
def seg (F:Nat→Rat) (i:Nat) : Nat→Rat
 | 0=>rzero
 | k+1=>add (F i) (seg F (i+1) k)
def suffix (F:Nat→Rat) (n i:Nat):Rat:=seg F i (n-i)
theorem segRange (F:Nat→Rat) (i k:Nat):((List.range' i k).map F).foldr add rzero=seg F i k := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>change add (F i) (((List.range' (i+1) k).map F).foldr add rzero)=_
               rw [ih];rfl
theorem sumSuffix (F:Nat→Rat) (n:Nat):cleanSum n F=suffix F n 0:= by
  unfold cleanSum suffix
  rw [List.range_eq_range',Nat.sub_zero]
  exact segRange F 0 n
theorem suffixEnd (F:Nat→Rat) (n:Nat):suffix F n n=rzero := by unfold suffix;rw [Nat.sub_self];rfl
theorem suffixStep (F:Nat→Rat) (n i:Nat) (h:i<n):suffix F n i=add (F i) (suffix F n (i+1)):=by
  have e : i+((n-(i+1))+1)=n := by
    rw [←Nat.add_assoc,Nat.add_comm i (n-(i+1)),Nat.add_assoc,Nat.add_comm (n-(i+1)) (i+1)]
    exact addSub h
  unfold suffix
  rw [←readSub e]
  rfl
theorem ratRed (q:Rat):Red (ipos q.num) (ineg q.num) q.den := by
  intro no;apply no (Peanlib.RatAdditionBridge.normalCoord _)
  intro k h1 h2
  exact (nCoprimeIff _ _).mpr q.reduced k (by rw [Peanlib.RatAdditionBridge.absCoord];exact h1) h2
#print axioms certified
#print axioms tableExists
#print axioms sumSuffix
#print axioms suffixEnd
#print axioms suffixStep
#print axioms ratRed

theorem addMulClean (a b k:Nat):(a+b)*k=a*k+b*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,ih]
    calc
      (a*k+b*k)+(a+b) = a*k+(b*k+(a+b)) := Nat.add_assoc _ _ _
      _ = a*k+(a+(b*k+b)) := congrArg (fun t=>a*k+t) ((Nat.add_assoc _ _ _).symm.trans ((congrArg (fun t=>t+b) (Nat.add_comm (b*k) a)).trans (Nat.add_assoc _ _ _)))
      _ = (a*k+a)+(b*k+b) := (Nat.add_assoc _ _ _).symm
theorem ratCross (a b:Rat):Cross (ipos a.num) (ineg a.num) a.den (ipos b.num) (ineg b.num) b.den (ipos (add a b).num) (ineg (add a b).num) (add a b).den := by
  let z:=add a b
  let d:=a.den
  let f:=b.den
  let g:=z.den
  let ap:=ipos a.num
  let an:=ineg a.num
  let bp:=ipos b.num
  let bn:=ineg b.num
  let xp:=ipos z.num
  let xn:=ineg z.num
  have h:=Peanlib.RatAdditionBridge.addCross addCertCF a b
  rw [←addSame] at h
  open Peanis.Analysis.Difference in
  have e1 : value (xp*(d*f)) (xn*(d*f)) = Int.mul (Int.mul z.num (Int.ofNat d)) (Int.ofNat f) := by
    calc
      _ = Int.mul (value xp xn) (Int.ofNat (d*f)) := scale _ _ _
      _ = Int.mul z.num (Int.ofNat (d*f)) := congrArg (fun z=>Int.mul z (Int.ofNat (d*f))) (decode _)
      _ = _ := (Peanlib.RatProductBridge.intMulAssoc z.num (Int.ofNat d) (Int.ofNat f)).symm
  open Peanis.Analysis.Difference in
  have ea:= (scale f ap an).trans (congrArg (fun v=>Int.mul v (Int.ofNat f)) (decode a.num))
  open Peanis.Analysis.Difference in
  have eb:= (scale d bp bn).trans (congrArg (fun v=>Int.mul v (Int.ofNat d)) (decode b.num))
  open Peanis.Analysis.Difference in
  have rhsSum : value (ap*f+bp*d) (an*f+bn*d) = Peanlib.RatAdditionBridge.rawNum a b :=
    (Peanis.Analysis.Difference.add _ _ _ _).trans ((congrArg (fun v=>Int.add v (Peanis.Analysis.Difference.value (bp*d) (bn*d))) ea).trans (congrArg (Int.add (Int.mul a.num (Int.ofNat f))) eb))
  open Peanis.Analysis.Difference in
  have e2 : value (ap*(f*g)+bp*(d*g)) (an*(f*g)+bn*(d*g)) = Int.mul (Peanlib.RatAdditionBridge.rawNum a b) (Int.ofNat g) := by
    have e:= (scale g (ap*f+bp*d) (an*f+bn*d)).trans (congrArg (fun v=>Int.mul v (Int.ofNat g)) rhsSum)
    rw [addMulClean,addMulClean,Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc] at e
    exact e
  exact (Peanis.Analysis.Difference.eq _ _ _ _).mp (e1.trans (h.trans e2.symm))
theorem diffPos (a b:Nat):0<(Int.ofNat a)-(Int.ofNat b) ↔ b<a := by
  have e := Peanis.Analysis.Difference.as_sub a b
  change 0 < ((a: Int) - (b:Int)) ↔ b<a
  rw [←e]
  change Int.ofNat 1≤Peanis.Analysis.Difference.value a b ↔ _
  rw [←Peanis.Analysis.Difference.pos 1]
  constructor
  · intro h
    have e:1+b≤0+a := (Peanis.Analysis.Difference.le 1 0 a b).mp h
    rw [Nat.add_comm 1 b,Nat.zero_add] at e
    exact e
  · intro h
    apply (Peanis.Analysis.Difference.le 1 0 a b).mpr
    rw [Nat.add_comm 1 b,Nat.zero_add]
    exact h
theorem ratValGraph (p:Nat) (q:Rat):Peanlib.ValuationView.nVal p (ipos q.num+ineg q.num) (V p q.num.natAbs) := by
  have h:=valGraph p q.num.natAbs
  rw [Peanlib.RatAdditionBridge.absCoord] at h ⊢
  exact h
theorem ratGood (p:Nat) (hp:Peanlib.PadicNormExact.Prime p) (q:Rat) (h:0<R p q):Good p (ipos q.num) (ineg q.num) q.den := by
  exact goodFrom p _ _ _ _ _ (primeGraph p hp) (ratRed q) (ratValGraph p q) (valGraph p q.den) ((nltIff _ _).mpr ((diffPos _ _).mp h))
theorem ratPositive (p:Nat) (hp:Peanlib.PadicNormExact.Prime p) (q:Rat) (h:Good p (ipos q.num) (ineg q.num) q.den) (hz:q≠rzero):0<R p q := by
  have hne : ipos q.num+ineg q.num≠0 := by
    intro e
    apply hz
    apply Peanlib.RatDivisionBridge.ratZeroByNum
    cases hq:q.num with
    | ofNat n => have e':n=0:=by rw [hq] at e;exact e
                 exact congrArg Int.ofNat e'
    | negSucc n => have e':n+1=0:=by rw [hq] at e;change 0+(n+1)=0 at e;rw [Nat.zero_add] at e;exact e
                   exact False.elim (Nat.noConfusion e')
  exact (diffPos _ _).mpr ((nltIff _ _).mp (valFrom p _ _ _ _ _ (primeGraph p hp) h hne (ratValGraph p q) (valGraph p q.den)))
#print axioms ratCross
#print axioms Peanlib.Compare.mulAssoc
#print axioms Peanlib.RatAdditionBridge.addCross
#print axioms Peanlib.RatProductBridge.intMulAssoc
#print axioms Peanis.Analysis.Difference.scale
#print axioms Peanis.Analysis.Difference.add
#print axioms Peanis.Analysis.Difference.eq
#print axioms Peanlib.RatOrderBridge.decode
#print axioms diffPos
#print axioms ratGood
#print axioms ratPositive
theorem suffixGood (p n:Nat) (hp:Peanlib.PadicNormExact.Prime p) (F:Nat→Rat) (hf:∀i,i<n→0<R p (F i)):Good p (ipos (suffix F n 0).num) (ineg (suffix F n 0).num) (suffix F n 0).den := by
  intro no
  apply tableExists (fun i=>ipos (F i).num) n
  intro A na;apply na;intro B ta
  apply tableExists (fun i=>ineg (F i).num) n
  intro C nc;apply nc;intro D tc
  apply tableExists (fun i=>(F i).den) n
  intro E ne;apply ne;intro F0 te
  apply tableExists (fun i=>ipos (suffix F n i).num) (n+1)
  intro S ns;apply ns;intro T ts
  apply tableExists (fun i=>ineg (suffix F n i).num) (n+1)
  intro U nu;apply nu;intro W tu
  apply tableExists (fun i=>(suffix F n i).den) (n+1)
  intro H nh;apply nh;intro J th
  have init : nle n.succ (n+1) := (nleIff _ _).mpr (Nat.le_refl _)
  have e1:=ts n init;have e2:=tu n init;have e3:=th n init
  change nCell S T n (ipos (suffix F n n).num) at e1
  change nCell U W n (ineg (suffix F n n).num) at e2
  change nCell H J n (suffix F n n).den at e3
  rw [suffixEnd] at e1 e2 e3
  have inp : InputGood p n A B C D E F0 := by
    intro i a b d hi ha hb hd
    have ea:=singleCell ha (ta i hi)
    have eb:=singleCell hb (tc i hi)
    have ed:=singleCell hd (te i hi)
    rw [ea,eb,ed]
    exact ratGood p hp _ (hf i ((nltIff _ _).mp hi))
  have rule : Rule n A B C D E F0 S T U W H J := by
    intro i a b d c e f x y g hi ha hb hd hc he hf0 hx hy hg
    have il := (nltIff _ _).mp hi
    have iprev : nle i.succ.succ (n+1) :=(nleIff _ _).mpr (Nat.succ_le_succ il)
    have icur : nle i.succ (n+1) :=(nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ n))
    rw [singleCell ha (ts _ iprev),singleCell hb (tu _ iprev),singleCell hd (th _ iprev),
      singleCell hc (ta _ hi),singleCell he (tc _ hi),singleCell hf0 (te _ hi),
      singleCell hx (ts _ icur),singleCell hy (tu _ icur),singleCell hg (th _ icur)]
    intro reject
    apply reject (ratRed _)
    have e := ratCross (F i) (suffix F n i.succ)
    have step := suffixStep F n i il
    change Cross (ipos (suffix F n i.succ).num) (ineg (suffix F n i.succ).num) (suffix F n i.succ).den (ipos (F i).num) (ineg (F i).num) (F i).den (ipos (suffix F n i).num) (ineg (suffix F n i).num) (suffix F n i).den
    rw [step]
    unfold Cross at *
    rw [Nat.mul_comm (suffix F n i.succ).den (F i).den]
    rw [Nat.add_comm (ineg (suffix F n i.succ).num * ((F i).den * (add (F i) (suffix F n i.succ)).den)),
      Nat.add_comm (ipos (suffix F n i.succ).num * ((F i).den * (add (F i) (suffix F n i.succ)).den))]
    exact e
  have first : nle 1 (n+1):=(nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le n))
  exact rangeGood p n A B C D E F0 S T U W H J _ _ _ (primeGraph p hp) e1 e2 e3 inp rule (ts 0 first) (tu 0 first) (th 0 first) no
theorem exact : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {n:Nat} {F:Nat→Rat},(∀ i,i<n→0<R p (F i))→cleanSum n F≠rzero→0<R p (cleanSum n F) := by
  intro p hp n F hf hz
  rw [sumSuffix] at hz ⊢
  exact ratPositive p hp.out _ (suffixGood p n hp.out F hf) hz
#print axioms suffixGood
#print axioms exact
end Peanlib.RangePadicExact