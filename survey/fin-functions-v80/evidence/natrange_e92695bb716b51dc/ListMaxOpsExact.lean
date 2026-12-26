import ListMaxExact
import PrefixExact
import TakeBoundaryExact
namespace Peanlib.ListMaxOpsExact
open Peanlib.NatRangeExact Peanlib.ArgMaxExact Peanlib.ListMaxExact Peanlib.ReplicateExact Peanlib.PrefixExact

def botMax {α:Type u} [o:LinearOrder α] : WithBot α→WithBot α→WithBot α
  | none,none=>none
  | some a,none=>some a
  | none,some b=>some b
  | some a,some b=>some (@max α o.toMax a b)

def topMin {α:Type u} [o:LinearOrder α] : WithTop α→WithTop α→WithTop α
  | none,none=>none
  | some a,none=>some a
  | none,some b=>some b
  | some a,some b=>some (@min α o.toMin a b)

theorem maxAppend (c:RangeCert) {α:Type u} [o:LinearOrder α] (l r:List α) : maxDirect (l++r)=botMax (maxDirect l) (maxDirect r) := by
  cases el:maxDirect l with
  | bot=>
    have z:l=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp el
    subst l
    cases er:maxDirect r <;> exact er
  | coe a=>
    cases er:maxDirect r with
    | bot=>
      have z:r=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) r).mp er
      subst r
      exact (congrArg maxDirect (Peanlib.TakeBoundaryExact.appNil l)).trans el
    | coe b=>
      have hl:=(maxEq c l a).mp el
      have hr:=(maxEq c r b).mp er
      by_cases hab:baseLE a b
      · have e:@max α o.toMax a b=b:=(@LinearOrder.max_def α o a b).trans (if_pos hab)
        change maxDirect (l++r)=some (@max α o.toMax a b)
        rw [e]
        apply (maxEq c (l++r) b).mpr
        refine ⟨memAppendRight l hr.1,?_⟩
        intro x hx
        exact (appendMem _ _ _ hx).elim (fun hx=>@le_trans α directPre x a b (hl.2 x hx) hab) (hr.2 x)
      · have hba:baseLE b a:=(@le_total α o a b).elim (fun h=>False.elim (hab h)) id
        have e:@max α o.toMax a b=a:=(@LinearOrder.max_def α o a b).trans (if_neg hab)
        change maxDirect (l++r)=some (@max α o.toMax a b)
        rw [e]
        apply (maxEq c (l++r) a).mpr
        refine ⟨memAppendLeft r hl.1,?_⟩
        intro x hx
        exact (appendMem _ _ _ hx).elim (hl.2 x) (fun hx=>@le_trans α directPre x b a (hr.2 x hx) hba)

theorem minAppend (c:RangeCert) {α:Type u} [o:LinearOrder α] (l r:List α) : minDirect (l++r)=topMin (minDirect l) (minDirect r) := by
  cases el:minDirect l with
  | top=>
    have z:l=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp el
    subst l
    cases er:minDirect r <;> exact er
  | coe a=>
    cases er:minDirect r with
    | top=>
      have z:r=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) r).mp er
      subst r
      exact (congrArg minDirect (Peanlib.TakeBoundaryExact.appNil l)).trans el
    | coe b=>
      have hl:=(minEq c l a).mp el
      have hr:=(minEq c r b).mp er
      by_cases hab:baseLE a b
      · have e:@min α o.toMin a b=a:=(@LinearOrder.min_def α o a b).trans (if_pos hab)
        change minDirect (l++r)=some (@min α o.toMin a b)
        rw [e]
        apply (minEq c (l++r) a).mpr
        refine ⟨memAppendLeft r hl.1,?_⟩
        intro x hx
        exact (appendMem _ _ _ hx).elim (hl.2 x) (fun hx=>@le_trans α directPre a b x hab (hr.2 x hx))
      · have hba:baseLE b a:=(@le_total α o a b).elim (fun h=>False.elim (hab h)) id
        have e:@min α o.toMin a b=b:=(@LinearOrder.min_def α o a b).trans (if_neg hab)
        change minDirect (l++r)=some (@min α o.toMin a b)
        rw [e]
        apply (minEq c (l++r) b).mpr
        refine ⟨memAppendRight l hr.1,?_⟩
        intro x hx
        exact (appendMem _ _ _ hx).elim (fun hx=>@le_trans α directPre b a x hba (hl.2 x hx)) (hr.2 x)

theorem maxCons (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) : maxDirect (a::l)=botMax (some a) (maxDirect l) := maxAppend c [a] l

theorem minCons (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) : minDirect (a::l)=topMin (some a) (minDirect l) := minAppend c [a] l

theorem maxConcat (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) : maxDirect (l++[a])=botMax (maxDirect l) (some a) := maxAppend c l [a]

theorem minConcat (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) : minDirect (l++[a])=topMin (minDirect l) (some a) := minAppend c l [a]

theorem maxAll (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (b:WithBot α) (h:∀ a∈l,botLE (some a) b) : botLE (maxDirect l) b := by
  cases e:maxDirect l with
  | bot=>exact @WithBot.LE.bot_le α directPre.toLE b
  | coe a=>exact h a (@maxRawMem c α directPre (@LinearOrder.toDecidableLT α o) l a e)

theorem minAll (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (b:WithTop α) (h:∀ a∈l,topLE b (some a)) : topLE b (minDirect l) := by
  cases e:minDirect l with
  | top=>exact @WithBot.LE.bot_le α (⟨fun x y=>baseLE y x⟩) b
  | coe a=>exact h a (@minRawMem c α directPre (@LinearOrder.toDecidableLT α o) l a e)

theorem maxMono (c:RangeCert) {α:Type u} [LinearOrder α] (l r:List α) (h:∀ {a},a∈l→a∈r) : botLE (maxDirect l) (maxDirect r) := maxAll c l _ (fun _ ha=>maxMemQ c r _ (h ha))

theorem minAnti (c:RangeCert) {α:Type u} [LinearOrder α] (l r:List α) (h:∀ {a},a∈l→a∈r) : topLE (minDirect r) (minDirect l) := minAll c l _ (fun _ ha=>minMemQ c r _ (h ha))

theorem maxWitness (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a:α) : botLE (some a) (maxDirect l) ↔ ∃ b∈l,baseLE a b := by
  constructor
  · intro h
    cases e:maxDirect l with
    | bot=>have z:botLE (some a) none:=Eq.mp (congrArg (botLE (some a)) e) h;cases z
    | coe b=>
      have z:botLE (some a) (some b):=Eq.mp (congrArg (botLE (some a)) e) h
      cases z with
      | coe_le_coe hb=>exact ⟨b,@maxRawMem c α directPre (@LinearOrder.toDecidableLT α o) l b e,hb⟩
  · intro h
    obtain ⟨b,hb,hab⟩:=h
    cases e:maxDirect l with
    | bot=>have z:l=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:b∈([]:List α):=z ▸ hb;exact False.elim (nomatch hz)
    | coe m=>exact WithBot.LE.coe_le_coe (@le_trans α directPre a b m hab (maxLeOfMem c l b m hb e))

theorem minWitness (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a:α) : topLE (minDirect l) (some a) ↔ ∃ b∈l,baseLE b a := by
  constructor
  · intro h
    cases e:minDirect l with
    | top=>have z:topLE none (some a):=Eq.mp (congrArg (fun n=>topLE n (some a)) e) h;cases z
    | coe b=>
      have z:topLE (some b) (some a):=Eq.mp (congrArg (fun n=>topLE n (some a)) e) h
      cases z with
      | coe_le_coe hb=>exact ⟨b,@minRawMem c α directPre (@LinearOrder.toDecidableLT α o) l b e,hb⟩
  · intro h
    obtain ⟨b,hb,hab⟩:=h
    cases e:minDirect l with
    | top=>have z:l=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:b∈([]:List α):=z ▸ hb;exact False.elim (nomatch hz)
    | coe m=>exact WithBot.LE.coe_le_coe (@le_trans α directPre m b a (minLeOfMem c l b m hb e) hab)

theorem maxValIff (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) (h:0<l.length) : baseLE a (maxVal c l h) ↔ botLE (some a) (maxDirect l) := by
  have e:=maxValCoe c l h
  constructor
  · intro h;exact Eq.mp (congrArg (botLE (some a)) e) (WithBot.LE.coe_le_coe h)
  · intro h;have z:botLE (some a) (some (maxVal c l ‹0<l.length›)):=Eq.mpr (congrArg (botLE (some a)) e) h;cases z with | coe_le_coe h=>exact h

theorem minValIff (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) (h:0<l.length) : baseLE (minVal c l h) a ↔ topLE (minDirect l) (some a) := by
  have e:=minValCoe c l h
  constructor
  · intro h;exact Eq.mp (congrArg (fun x=>topLE x (some a)) e) (WithBot.LE.coe_le_coe h)
  · intro h;have z:topLE (some (minVal c l ‹0<l.length›)) (some a):=Eq.mpr (congrArg (fun x=>topLE x (some a)) e) h;cases z with | coe_le_coe h=>exact h

theorem permSymm {α:Type u} {l r:List α} (h:l.Perm r) : r.Perm l := by
  induction h with
  | nil=>exact .nil
  | cons a h ih=>exact .cons a ih
  | swap a b l=>exact .swap b a l
  | trans h g ih ig=>exact ig.trans ih

theorem permLen {α:Type u} {l r:List α} (h:l.Perm r) : l.length=r.length := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg Nat.succ ih
  | swap a b l=>rfl
  | trans h g ih ig=>exact ih.trans ig

theorem maxPerm (c:RangeCert) {α:Type u} [o:LinearOrder α] (l r:List α) (h:l.Perm r) : maxDirect l=maxDirect r := by
  cases e:maxDirect l with
  | bot=>
    have z:l=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e
    subst l
    have len:=permLen h
    cases r with | nil=>rfl | cons a r=>exact False.elim (Nat.noConfusion len)
  | coe a=>
    have data:=(maxEq c l a).mp e
    exact ((maxEq c r a).mpr ⟨permMem h data.1,fun x hx=>data.2 x (permMem (permSymm h) hx)⟩).symm

theorem minPerm (c:RangeCert) {α:Type u} [o:LinearOrder α] (l r:List α) (h:l.Perm r) : minDirect l=minDirect r := by
  cases e:minDirect l with
  | top=>
    have z:l=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e
    subst l
    have len:=permLen h
    cases r with | nil=>rfl | cons a r=>exact False.elim (Nat.noConfusion len)
  | coe a=>
    have data:=(minEq c l a).mp e
    exact ((minEq c r a).mpr ⟨permMem h data.1,fun x hx=>data.2 x (permMem (permSymm h) hx)⟩).symm

#print axioms permSymm
#print axioms permLen
#print axioms maxPerm
#print axioms minPerm
#print axioms maxAppend
#print axioms minAppend
#print axioms maxCons
#print axioms minCons
#print axioms maxConcat
#print axioms minConcat
#print axioms maxAll
#print axioms minAll
#print axioms maxMono
#print axioms minAnti
#print axioms maxWitness
#print axioms minWitness
#print axioms maxValIff
#print axioms minValIff
end Peanlib.ListMaxOpsExact
