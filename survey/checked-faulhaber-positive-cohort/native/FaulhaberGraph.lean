import BernConvSupport
import RatPowerCrossSupport
import BernPowPriorReplay
namespace Peanlib.FaulhaberGraph
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open Peanlib.RatPowerSupport Peanlib.RatPowerCrossSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev pcPow : PowCert := powSide BernPowPriorReplay.exportedNegative
abbrev Even (i:Nat):Prop := NX fun k=>i=k+k
abbrev Sub (a b z:Nat):Prop := NC (NL b a→b+z=a) (NL a b→z=0)
abbrev Pow (a n z:Nat):Prop := NX fun c=>NX fun d=>NC (Entry c d 0 1) (NC (∀ i x,NL i.succ n→Entry c d i x→Entry c d i.succ (x*a)) (Entry c d n z))
abbrev Fold (T:Nat→Nat→Prop)(l z:Nat):Prop := NX fun c=>NX fun d=>NC (Entry c d 0 0) (NC (Entry c d l z) (∀ i,NL i.succ l → NX fun x=>NX fun y=>NC (Entry c d i x) (NC (T i y) (Entry c d i.succ (x+y)))))
abbrev UTerm (a b r i z:Nat):Prop := NX fun x=>NX fun h=>NC (Entry a b i x) (NC (Choose r i h) (z=x*h))
abbrev USum (a b r l z:Nat):Prop := Fold (UTerm a b r) l z
abbrev WTerm (a b m r i z:Nat):Prop := NX fun f=>NX fun g=>NX fun q=>NX fun h=>NX fun v=>NC (Fact m f) (NC (Fact i.succ g) (NC (Peanlib.Compare.nQuot f g q) (NC (Choose r i h) (NC (Entry a b i v) (z=(q*h)*v)))))
abbrev Base (a b m A B:Nat):Prop := ∀ i z,NL i.succ m→Entry A B i z→WTerm a b m i i z
abbrev UniformConv (A B C D m F:Nat):Prop := ∀ r X Y,NL r m→USum A B r r X→USum C D r r Y→X=Y+r*F
abbrev Uniform (m F A B C D:Nat):Prop := NX fun a=>NX fun b=>NX fun c=>NX fun d=>NC (Valid a b c d m) (NC (Base a b m A B) (NC (Base c d m C D) (NC (Fact m F) (UniformConv A B C D m F))))
abbrev SwapTerm (A B C D i z:Nat):Prop := NX fun x=>NX fun y=>NC (Entry A B i x) (NC (Entry C D i y) (NC (Even i→z=x) ((Even i→False)→z=y)))
abbrev Swap (A B C D m SA SB:Nat):Prop := ∀ i z,NL i.succ m→Entry SA SB i z→SwapTerm A B C D i z
abbrev SignedConv (SA SB SC SD m F:Nat):Prop := ∀ r X Y,NL r m→USum SA SB r r X→USum SC SD r r Y→NC (r=1→X=Y+F) ((r=1→False)→X=Y)
abbrev SignedUniform (m F SA SB SC SD:Nat):Prop := NX fun A=>NX fun B=>NX fun C=>NX fun D=>NC (Uniform m F A B C D) (NC (Swap A B C D m SA SB) (NC (Swap C D A B m SC SD) (SignedConv SA SB SC SD m F)))
abbrev PolyTerm (a b m x i z:Nat):Prop := NX fun g=>NX fun v=>NX fun h=>NX fun w=>NC (Sub m i g) (NC (Entry a b i v) (NC (Choose m i h) (NC (Pow x g w) (z=(v*h)*w))))
abbrev Poly (a b m x l z:Nat):Prop := Fold (PolyTerm a b m x) l z
abbrev PowerSum (p n z:Nat):Prop := Fold (fun i z=>Pow i p z) n z
abbrev FaulhaberCert := ∀ p:Nat,NX fun F=>NX fun SA=>NX fun SB=>NX fun SC=>NX fun SD=>NC (SignedUniform p.succ F SA SB SC SD)
  (∀ n:Nat,NX fun X=>NX fun Y=>NX fun S=>NC (Poly SA SB p.succ n p.succ X) (NC (Poly SC SD p.succ n p.succ Y) (NC (PowerSum p n S) (X=Y+(p.succ*F)*S))))
theorem powVal {a n z:Nat}(h:Pow a n z):z=Nat.pow a n := by
  apply Decidable.byContradiction; intro no; apply h; intro c hc; apply hc; intro d hd; apply hd; intro h0 rest; apply rest; intro step hn
  apply no; apply (cellValue hn).trans
  have go : ∀ i,i≤n→get c d i=Nat.pow a i := by
    intro i; induction i with
    | zero=>intro _; exact (cellValue h0).symm
    | succ i ih=>intro hi; have he:=cellValue (step i (get c d i) (nleTo hi) (cellRead c d i)); exact he.symm.trans (congrArg (fun z=>z*a) (ih (Nat.le_trans (Nat.le_succ _) hi)))
  exact go n (Nat.le_refl _)
theorem foldVal {T:Nat→Nat→Prop}{f:Nat→Nat}(H:∀ i z,T i z→z=f i){l z:Nat}(h:Fold T l z):z=sumTo f l := by
  apply Decidable.byContradiction; intro no; apply h; intro c hc; apply hc; intro d hd; apply hd; intro h0 rest; apply rest; intro hl step
  apply no; apply (cellValue hl).trans
  have go:∀ i,i≤l→get c d i=sumTo f i := by
    intro i; induction i with
    | zero=>intro _; exact (cellValue h0).symm
    | succ i ih=>intro hi; have h1:=ih (Nat.le_trans (Nat.le_succ _) hi)
                 apply Decidable.byContradiction; intro no
                 apply step i (nleTo hi); intro x hx; apply hx; intro y hy; apply hy; intro ex rest; apply rest; intro ey ez
                 exact no ((cellValue ez).symm.trans (congrArg₂ Nat.add ((cellValue ex).trans h1) (H i y ey)))
  exact go l (Nat.le_refl _)
def polyNative (a b m x i:Nat):Nat := (get a b i*chooseNat m i)*Nat.pow x (m-i)
theorem polyTermVal {a b m x i z:Nat}(h:PolyTerm a b m x i z):z=polyNative a b m x i := by
  apply Decidable.byContradiction; intro no; apply h; intro g hg; apply hg; intro v hv; apply hv; intro c hc; apply hc; intro w hw; apply hw; intro eg rest; apply rest; intro ev rest; apply rest; intro ec rest; apply rest; intro ew eq
  apply no
  have es: g=m-i := (Peanlib.Compare.nsubIff m i g).mp eg
  rw [eq,cellValue ev,chooseVal ec,powVal ew,es]; rfl
theorem polyVal {a b m x l z:Nat}(h:Poly a b m x l z):z=sumTo (polyNative a b m x) l := foldVal (fun _ _ h=>polyTermVal h) h
theorem powerSumVal {p n z:Nat}(h:PowerSum p n z):z=sumTo (fun i=>Nat.pow i p) n := foldVal (fun _ _ h=>powVal h) h
theorem facDvd {a b:Nat}(h:a≤b):∃ q,facNat b=q*facNat a := by
  induction b generalizing a with
  | zero=>have e:=Nat.eq_zero_of_le_zero h; subst a; exact ⟨1,rfl⟩
  | succ b ih=>
    by_cases e:a=b.succ
    · subst a; exact ⟨1,(Nat.one_mul _).symm⟩
    · have hb: a≤b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)
      obtain ⟨q,hq⟩:=ih hb
      refine ⟨b.succ*q,?_⟩
      change b.succ*facNat b=(b.succ*q)*facNat a
      rw [hq,Peanlib.Compare.mulAssoc]
theorem factorialQuot {i m:Nat}(hi:i<m):facNat (i+1)*(facNat m/facNat (i+1))=facNat m := by
  obtain ⟨q,hq⟩:=facDvd hi
  have h2:facNat (i+1)*(facNat m/facNat (i+1))+facNat m%facNat (i+1)=facNat (i+1)*q+0 := by
    rw [Peanlib.Compare.splitNat (facPos _),Nat.add_zero,Nat.mul_comm]; exact hq
  have eqs:=Peanlib.Compare.splitUnique (Nat.mod_lt _ (facPos _)) (facPos _) h2
  rw [eqs.1,Nat.mul_comm]; exact hq.symm
-- Actual weighted base graph equals the raw original coordinate times its exact factorial quotient.
theorem baseVal {a b m i z:Nat}(h:WTerm a b m i i z):z=(facNat m/facNat i.succ)*get a b i := by
  apply Decidable.byContradiction; intro no; apply h; intro f hf; apply hf; intro g hg; apply hg; intro q hq; apply hq; intro c hc; apply hc; intro v hv; apply hv; intro ef rest; apply rest; intro eg rest; apply rest; intro eq rest; apply rest; intro ec rest; apply rest; intro ev ez
  apply no
  rw [ez,(Peanlib.Compare.ndivIff f g q).mp eq,factVal ef,factVal eg,chooseVal ec,chooseSelf,Nat.mul_one,cellValue ev]
theorem evenMod {i:Nat}(h:Even i):i%2=0 := by
  apply Decidable.byContradiction; intro no; apply h; intro k e; apply no
  have e2:2*(i/2)+i%2=2*k+0 := by
    rw [Peanlib.Compare.splitNat (by decide : 0<2),Nat.add_zero]
    calc i=k+k:=e
         _=2*k := by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i (by decide)) (by decide) e2).2
theorem modEven {i:Nat}(h:i%2=0):Even i := by
  intro no; apply no (i/2)
  have e:=Peanlib.Compare.splitNat (by decide : 0<2) i
  rw [h,Nat.add_zero,Nat.mul_comm,Nat.mul_succ,Nat.mul_one] at e
  exact e.symm
theorem swapRead {A B C D i z:Nat}(h:SwapTerm A B C D i z):z=if i%2=0 then get A B i else get C D i := by
  apply Decidable.byContradiction; intro no; apply h; intro a ha; apply ha; intro b hb; apply hb; intro ea rest; apply rest; intro eb rest; apply rest; intro ee eo
  by_cases e:i%2=0
  · rw [if_pos e] at no; exact no ((ee (modEven e)).trans (cellValue ea))
  · rw [if_neg e] at no; exact no ((eo (fun h=>e (evenMod h))).trans (cellValue eb))
def cleanSignedBern (i:Nat):Rat := rmul pc (rpow pcPow (rint (-1)) i) (cleanBern i)
def cleanFaulhaberL (n p:Nat):Rat := cleanRange n fun k=>rpow pcPow (rnat k) p
def cleanFaulhaberR (n p:Nat):Rat := cleanRange p.succ fun i=>
  rdiv pc (rmul pc (rmul pc (cleanSignedBern i) (rnat (Nat.choose p.succ i))) (rpow pcPow (rnat n) (p.succ-i))) (radd ac (rnat p) rone)
end Peanlib.FaulhaberGraph
#print axioms Peanlib.FaulhaberGraph.powVal
#print axioms Peanlib.FaulhaberGraph.foldVal
#print axioms Peanlib.FaulhaberGraph.polyVal
#print axioms Peanlib.FaulhaberGraph.powerSumVal
#print axioms Peanlib.FaulhaberGraph.factorialQuot
#print axioms Peanlib.FaulhaberGraph.baseVal
#print axioms Peanlib.FaulhaberGraph.evenMod
#print axioms Peanlib.FaulhaberGraph.modEven
#print axioms Peanlib.FaulhaberGraph.swapRead
#print axioms Peanlib.FaulhaberGraph.cleanSignedBern
#print axioms Peanlib.FaulhaberGraph.cleanFaulhaberL
#print axioms Peanlib.FaulhaberGraph.cleanFaulhaberR
