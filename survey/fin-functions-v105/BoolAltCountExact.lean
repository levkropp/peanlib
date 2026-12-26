import ListBoolCount
import FinTupleRepeat
import ModListScalar
import Mathlib.Data.Bool.Count
namespace Peanlib.BoolAltCountExact
open Peanlib.FinTableBase Peanlib.ListBoolCount
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev RG (a m r:Nat):=NPair (m=0  →  r=a) (NLt 0 m  →  NPair (NLt r m) (NEx fun q=>m*q+r=a))
abbrev EG (n:Nat):=NEx (fun k=>n=k+k)
abbrev RemIs (n r:Nat):=∀ z:Nat,RG n 2 z → z=r
abbrev NIff (P Q:Prop):=NPair (P → Q) (Q → P)
abbrev LeftLaw:=∀ n x y:Nat,x+y=n → x.succ+y=n.succ
abbrev RightLaw:=∀ n x y:Nat,x+y=n → x+y.succ=n.succ
abbrev SwitchLaw:=∀ n p q:Nat,RG n 2 p → RG (n+1) 2 q → p+q=1
abbrev RemBoundLaw:=∀ n r:Nat,RG n 2 r → NLe r 1
abbrev EvenLaw:=∀ n:Nat,NIff (EG n) (RemIs n 0)
abbrev OddLaw:=∀ n:Nat,NIff (¬EG n) (RemIs n 1)
abbrev ZeroLaw:=∀ m r:Nat,RG 0 m r → r=0
abbrev AdjustLaw:=∀ x y p q:Nat,y=x+p → p+q=1 → x.succ=y+q
abbrev BoundLLaw:=∀ x y p:Nat,y=x+p → NLe p 1 → NLe y x.succ
abbrev BoundRLaw:=∀ x y p:Nat,y=x+p → NLe x.succ y.succ
abbrev DoubleLaw:=∀ n x y:Nat,x+y=n → x=y → 2*x=n
abbrev DoublePosLaw:=∀ n x y:Nat,x+y=n → x=y.succ → 2*x=n.succ
abbrev DoubleNegLaw:=∀ n x y:Nat,x+y=n → y=x.succ → (2*x).succ=n
abbrev LowerLaw:=∀ n x y:Nat,x+y=n → NLe y x.succ → NLe n (2*x).succ
abbrev UpperLaw:=∀ n x y:Nat,x+y=n → NLe x y.succ → NLe (2*x) n.succ
abbrev QuotLaw:=∀ n x q r:Nat,n=2*q+r → NLe n (2*x).succ → NLe q x
abbrev Cert := NPair LeftLaw (NPair RightLaw (NPair SwitchLaw (NPair RemBoundLaw (NPair EvenLaw (NPair OddLaw (NPair ZeroLaw (NPair AdjustLaw (NPair BoundLLaw (NPair BoundRLaw (NPair DoubleLaw (NPair DoublePosLaw (NPair DoubleNegLaw (NPair LowerLaw (NPair UpperLaw (QuotLaw)))))))))))))))
theorem withLaws (c:Cert) (h:LeftLaw → RightLaw → SwitchLaw → RemBoundLaw → EvenLaw → OddLaw → ZeroLaw → AdjustLaw → BoundLLaw → BoundRLaw → DoubleLaw → DoublePosLaw → DoubleNegLaw → LowerLaw → UpperLaw → QuotLaw → False) : False := c (fun ls q=>q (fun rs q=>q (fun sw q=>q (fun rb q=>q (fun ev q=>q (fun od q=>q (fun ze q=>q (fun adj q=>q (fun bl q=>q (fun br q=>q (fun dou q=>q (fun dp q=>q (fun dn q=>q (fun lower q=>q (fun upper quot=>h ls rs sw rb ev od ze adj bl br dou dp dn lower upper quot)))))))))))))))

theorem remGraph (a m:Nat) : RG a m (a%m) := by
  intro h
  apply h
  · intro e;cases e;exact Peanlib.Compare.modZero a
  · intro hp no
    have h:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt a h))
    intro reject
    exact reject (a/m) (Peanlib.FinTupleRepeat.splitNat h a)
theorem leftStep (c:Cert) {n x y:Nat} (h:x+y=n):x.succ+y=n.succ :=
 Decidable.byContradiction (fun no=>withLaws c (fun ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>no (ls n x y h)))
theorem rightStep (c:Cert) {n x y:Nat} (h:x+y=n):x+y.succ=n.succ :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ rs _ _ _ _ _ _ _ _ _ _ _ _ _ _=>no (rs n x y h)))
theorem remSwitch (c:Cert) (n:Nat) : n%2+(n+1)%2=1 :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _=>no (sw n _ _ (remGraph n 2) (remGraph (n+1) 2))))
theorem remBound (c:Cert) (n:Nat) : n%2≤1 :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ rb _ _ _ _ _ _ _ _ _ _ _ _=>rb n _ (remGraph n 2) no))
theorem remZero (c:Cert) (m:Nat) : 0%m=0 :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ ze _ _ _ _ _ _ _ _ _=>no (ze m _ (remGraph 0 m))))
theorem evenGraph (n:Nat) (h:Even n) : EG n := fun no=>by obtain ⟨x,e⟩:=h;exact no x e
theorem cleanEvenRem (n:Nat) : Even n ↔ n%2=0 := by
  constructor
  · intro h;obtain ⟨k,e⟩:=h
    have hM : 2*(n/2)+n%2=2*k+0 := (Peanlib.FinTupleRepeat.splitNat (by decide :0<2) n).trans (e.trans (by rw [Nat.two_mul,Nat.add_zero]))
    exact (splitUnique (Nat.mod_lt _ (by decide :0<2)) (by decide :0<2) hM).2
  · intro h
    have he:=Peanlib.FinTupleRepeat.splitNat (by decide :0<2) n
    rw [h,Nat.add_zero,Nat.two_mul] at he
    exact ⟨n/2,he.symm⟩

def evenDecCF (n:Nat):Decidable (Even n) := decidable_of_iff (n%2=0) (cleanEvenRem n).symm

theorem evenResid (c:Cert) {n:Nat} (h:Even n) : n%2=0 :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ ev _ _ _ _ _ _ _ _ _ _ _=>ev n (fun fw _=>no (fw (evenGraph n h) _ (remGraph n 2)))))
theorem noEvenGraph (n:Nat) (h:¬Even n) : ¬EG n := fun e=>h ((cleanEvenRem n).mpr (Decidable.byContradiction (fun no=>e (fun k hk=>no ((cleanEvenRem n).mp ⟨k,hk⟩)))))
theorem oddResid (c:Cert) {n:Nat} (h:¬Even n) : n%2=1 :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ od _ _ _ _ _ _ _ _ _ _=>od n (fun fw _=>no (fw (noEvenGraph n h) _ (remGraph n 2)))))
theorem adjust (c:Cert) {x y p q:Nat} (h:y=x+p) (g:p+q=1):x.succ=y+q :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ adj _ _ _ _ _ _ _ _=>no (adj x y p q h g)))
theorem boundL (c:Cert) {x y p:Nat} (h:y=x+p) (g:p≤1):y≤x.succ :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ bl _ _ _ _ _ _ _=>bl x y p h ((nLeIff _ _).mpr g) no))
theorem boundR (c:Cert) {x y p:Nat} (h:y=x+p):x.succ≤y.succ :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ br _ _ _ _ _ _=>br x y p h no))
theorem doubleEq (c:Cert) {n x y:Nat} (h:x+y=n) (e:x=y):2*x=n :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ dou _ _ _ _ _=>no (dou n x y h e)))
theorem doublePos (c:Cert) {n x y:Nat} (h:x+y=n) (e:x=y.succ):2*x=n.succ :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ dp _ _ _ _=>no (dp n x y h e)))
theorem doubleNeg (c:Cert) {n x y:Nat} (h:x+y=n) (e:y=x.succ):(2*x).succ=n :=
 Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ dn _ _ _=>no (dn n x y h e)))
theorem lower (c:Cert) {n x y:Nat} (h:x+y=n) (e:y≤x.succ):n≤(2*x).succ :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ low _ _=>low n x y h ((nLeIff _ _).mpr e) no))
theorem upper (c:Cert) {n x y:Nat} (h:x+y=n) (e:x≤y.succ):2*x≤n.succ :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ up _=>up n x y h ((nLeIff _ _).mpr e) no))
theorem quotBound (c:Cert) {n x:Nat} (h:n≤(2*x).succ):n/2≤x :=
 (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ quot=>quot n x (n/2) (n%2) (Peanlib.FinTupleRepeat.splitNat (by decide :0<2) n).symm ((nLeIff _ _).mpr h) no))

theorem boolNe {b x:Bool} (h:b≠x) : x=(!b) := by
 cases b <;> cases x <;> first | rfl | exact False.elim (h rfl)
theorem negNeg (b:Bool): (!(!b)) = b := by cases b <;> rfl

theorem countStep (b x:Bool) (l:List Bool) : (x::l).count b=(if x==b then 1 else 0)+l.count b := by
 change (x::l).countP (fun a=>a==b)=_
 exact (countTally (fun a=>a==b) (x::l)).trans ((tallyCons (fun a=>a==b) x l l.length).trans (congrArg (Nat.add (bit (fun a=>a==b) x)) (countTally (fun a=>a==b) l).symm))
theorem countHit (b:Bool) (l:List Bool) : (b::l).count b=(l.count b).succ := by
 rw [countStep]
 cases b <;> exact Nat.one_add _
theorem countMiss (b:Bool) (l:List Bool) : (b::l).count (!b)=l.count (!b) := by
 rw [countStep]
 cases b <;> exact Nat.zero_add _
theorem countMissFlip (b:Bool) (l:List Bool) : ((!b)::l).count b=l.count b := by
 rw [countStep]
 cases b <;> exact Nat.zero_add _

theorem countSum (c:Cert) (l:List Bool) (b:Bool) : l.count b+l.count (!b)=l.length := by
 induction l with
 | nil=>rfl
 | cons x l ih=>
   by_cases h:x=b
   · subst x;rw [countHit,countMiss];exact leftStep c ih
   · have e:x=(!b):=boolNe (fun h'=>h h'.symm)
     subst x;rw [countMissFlip,countHit];exact rightStep c ih

theorem countNotSum (c:Cert) (l:List Bool) (b:Bool) : l.count (!b)+l.count b=l.length :=
 (Nat.add_comm _ _).trans (countSum c l b)

theorem countNotCons (c:Cert) (b:Bool) (l:List Bool) (h:List.IsChain (·≠·) (b::l)) : l.count (!b)=l.count b+l.length%2 := by
 induction l generalizing b with
 | nil=>exact (remZero c 2).symm
 | cons x l ih=>
   cases h with
   | cons_cons hne ht=>
     have e:x=(!b):=boolNe hne
     subst x
     have p:=ih (!b) ht
     rw [negNeg] at p
     rw [countHit,countMissFlip]
     exact adjust c p (remSwitch c l.length)

theorem countEqual (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (he:Even l.length) (b:Bool) : l.count (!b)=l.count b := by
 cases l with
 | nil=>rfl
 | cons x t=>
   have e:=evenResid c he
   change (t.length+1)%2=0 at e
   have sw:=remSwitch c t.length
   rw [e,Nat.add_zero] at sw
   have q:=countNotCons c x t h
   rw [sw] at q
   have eq:(x::t).count (!x)=(x::t).count x := by rw [countMiss,countHit];exact q
   cases x <;> cases b <;> first | exact eq | exact eq.symm

theorem countBound (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (b:Bool) : l.count (!b)≤l.count b+1 := by
 cases l with
 | nil=>exact Nat.zero_le _
 | cons x t=>
   have q:=countNotCons c x t h
   have ql:=boundL c q (remBound c t.length)
   have qr:=boundR c q
   have e₁:(x::t).count (!x)≤(x::t).count x+1 := by
     rw [countMiss,countHit];exact Nat.le_trans ql (Nat.le_succ _)
   have e₂:(x::t).count x≤(x::t).count (!x)+1 := by
     rw [countMiss,countHit];exact qr
   cases x <;> cases b <;> first | exact e₁ | exact e₂

theorem twoEven (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (he:Even l.length) (b:Bool):2*l.count b=l.length :=
 doubleEq c (countSum c l b) (countEqual c h he b).symm

def parityIte (l:List Bool) (b:Bool):Nat := @ite Nat (Even l.length) (evenDecCF l.length)
  l.length (if (some b==l.head?)=true then l.length+1 else l.length-1)

theorem twoIte (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (b:Bool) : 2*l.count b=parityIte l b := by
 letI := evenDecCF l.length
 unfold parityIte
 by_cases he:Even l.length
 · rw [if_pos he];exact twoEven c h he b
 · rw [if_neg he]
   cases l with
   | nil=>exact False.elim (he ⟨0,rfl⟩)
   | cons x t=>
     have e:=oddResid c he
     change (t.length+1)%2=1 at e
     have sw:=remSwitch c t.length
     rw [e] at sw
     have hz:t.length%2=0:=Nat.succ.inj sw
     have q:=countNotCons c x t h
     rw [hz,Nat.add_zero] at q
     by_cases hn:b=x
     · subst b
       have head:((some x== (x::t).head?)=true):=by cases x <;> rfl
       rw [if_pos head]
       apply doublePos c (countSum c (x::t) x)
       rw [countHit,countMiss,q]
     · have e₂:b=(!x):=boolNe (fun h'=>hn h'.symm)
       subst b
       have head:¬((some (!x)==(x::t).head?)=true):=by cases x <;> exact Bool.noConfusion
       rw [if_neg head]
       have eq:((x::t).count (!(!x)))=((x::t).count (!x)).succ := by rw [negNeg,countHit,countMiss,q]
       have dd:=doubleNeg c (countSum c (x::t) (!x)) eq
       exact (show 2*(x::t).count (!x)=(2*(x::t).count (!x)).succ-1 from rfl).trans (congrArg (fun n:Nat=>n-1) dd) 

theorem lowerCount (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (b:Bool):l.length-1≤2*l.count b := by
 have q:=lower c (countSum c l b) (countBound c h b)
 cases l with
 | nil=>exact Nat.zero_le _
 | cons x t=>exact Nat.le_of_succ_le_succ q

theorem divisionCount (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (b:Bool):l.length/2≤l.count b :=
 quotBound c (lower c (countSum c l b) (countBound c h b))

theorem upperCount (c:Cert) {l:List Bool} (h:List.IsChain (·≠·) l) (b:Bool):2*l.count b≤l.length+1 := by
 have q:=countBound c h (!b)
 rw [negNeg] at q
 exact upper c (countSum c l b) q
end Peanlib.BoolAltCountExact
#print axioms Peanlib.BoolAltCountExact.withLaws
#print axioms Peanlib.BoolAltCountExact.remGraph
#print axioms Peanlib.BoolAltCountExact.leftStep
#print axioms Peanlib.BoolAltCountExact.rightStep
#print axioms Peanlib.BoolAltCountExact.remSwitch
#print axioms Peanlib.BoolAltCountExact.remBound
#print axioms Peanlib.BoolAltCountExact.remZero
#print axioms Peanlib.BoolAltCountExact.evenGraph
#print axioms Peanlib.BoolAltCountExact.cleanEvenRem
#print axioms Peanlib.BoolAltCountExact.evenDecCF
#print axioms Peanlib.BoolAltCountExact.evenResid
#print axioms Peanlib.BoolAltCountExact.noEvenGraph
#print axioms Peanlib.BoolAltCountExact.oddResid
#print axioms Peanlib.BoolAltCountExact.adjust
#print axioms Peanlib.BoolAltCountExact.boundL
#print axioms Peanlib.BoolAltCountExact.boundR
#print axioms Peanlib.BoolAltCountExact.doubleEq
#print axioms Peanlib.BoolAltCountExact.doublePos
#print axioms Peanlib.BoolAltCountExact.doubleNeg
#print axioms Peanlib.BoolAltCountExact.lower
#print axioms Peanlib.BoolAltCountExact.upper
#print axioms Peanlib.BoolAltCountExact.quotBound
#print axioms Peanlib.BoolAltCountExact.boolNe
#print axioms Peanlib.BoolAltCountExact.negNeg
#print axioms Peanlib.BoolAltCountExact.countStep
#print axioms Peanlib.BoolAltCountExact.countHit
#print axioms Peanlib.BoolAltCountExact.countMiss
#print axioms Peanlib.BoolAltCountExact.countMissFlip
#print axioms Peanlib.BoolAltCountExact.countSum
#print axioms Peanlib.BoolAltCountExact.countNotSum
#print axioms Peanlib.BoolAltCountExact.countNotCons
#print axioms Peanlib.BoolAltCountExact.countEqual
#print axioms Peanlib.BoolAltCountExact.countBound
#print axioms Peanlib.BoolAltCountExact.twoEven
#print axioms Peanlib.BoolAltCountExact.parityIte
#print axioms Peanlib.BoolAltCountExact.twoIte
#print axioms Peanlib.BoolAltCountExact.lowerCount
#print axioms Peanlib.BoolAltCountExact.divisionCount
#print axioms Peanlib.BoolAltCountExact.upperCount
