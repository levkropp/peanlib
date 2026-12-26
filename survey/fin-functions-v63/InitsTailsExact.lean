import RevzipExact
import TakeBoundaryExact
import Mathlib.Data.List.Infix
namespace Peanlib.InitsTailsExact
open Peanlib.NatRangeExact Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.RevzipExact Peanlib.ReplicateExact

theorem mapLen {α:Type u} {β:Type v} (l:List α) (f:α→β) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih

theorem initsTally {α:Type u} (l:List α) : l.inits.length=tally unit (l.length+1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (l.inits.map (List.cons a)).length+1=tally unit (l.length+1+1)
    exact congrArg Nat.succ ((mapLen l.inits (List.cons a)).trans ih)
theorem tailsTally {α:Type u} (l:List α) : l.tails.length=tally unit (l.length+1) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih

theorem initsLen (c:RangeCert) {α:Type u} (l:List α) : l.inits.length=l.length+1 := (initsTally l).trans (unitIdentity (sumCert c) _)
theorem tailsLen (c:RangeCert) {α:Type u} (l:List α) : l.tails.length=l.length+1 := (tailsTally l).trans (unitIdentity (sumCert c) _)

theorem mapGet {α:Type u} {β:Type v} (l:List α) (f:α→β) (n:Nat) (h:n<l.length) (g:n<(l.map f).length) : (l.map f).get ⟨n,g⟩=f (l.get ⟨n,h⟩) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact ih n (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ g)

theorem getInitsNative {α:Type u} (l:List α) (n:Nat) (h:n≤l.length) (g:n<l.inits.length) : l.inits.get ⟨n,g⟩=l.take n := by
  induction l generalizing n with
  | nil=>cases n with | zero=>rfl | succ n=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      have hm:n<(l.inits.map (List.cons a)).length:=Nat.lt_of_succ_lt_succ g
      have hi:n<l.inits.length:=Eq.mp (congrArg (Nat.lt n) (mapLen l.inits (List.cons a))) hm
      change (l.inits.map (List.cons a)).get ⟨n,hm⟩=a::l.take n
      exact (mapGet l.inits (List.cons a) n hi hm).trans (congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h) hi))

theorem getTailsNative {α:Type u} (l:List α) (n:Nat) (h:n≤l.length) (g:n<l.tails.length) : l.tails.get ⟨n,g⟩=l.drop n := by
  induction l generalizing n with
  | nil=>cases n with | zero=>rfl | succ n=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact ih n (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ g)

theorem getInits (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (g:n<l.inits.length) : l.inits.get ⟨n,g⟩=l.take n :=
  getInitsNative l n (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt n) (initsLen c l)) g)) g
theorem getTails (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (g:n<l.tails.length) : l.tails.get ⟨n,g⟩=l.drop n :=
  getTailsNative l n (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt n) (tailsLen c l)) g)) g

theorem getInitsFin (c:RangeCert) {α:Type u} (l:List α) (n:Fin l.inits.length) : l.inits.get n=l.take n.val := getInits c l n.val n.isLt
theorem getTailsFin (c:RangeCert) {α:Type u} (l:List α) (n:Fin l.tails.length) : l.tails.get n=l.drop n.val := getTails c l n.val n.isLt

theorem memGet {α:Type u} {l:List α} {x:α} (h:x∈l) : ∃ i:Fin l.length,l.get i=x := by
  induction h with
  | head l=>exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
  | tail a h ih=>obtain ⟨i,e⟩:=ih;exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩

theorem getMem {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>rcases i with ⟨i,hi⟩;cases i with | zero=>exact .head _ | succ n=>exact .tail _ (ih ⟨n,Nat.lt_of_succ_lt_succ hi⟩)

theorem splitAppend {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l)

theorem takePrefix {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem dropPrefix {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with | nil=>rfl | cons a l ih=>exact ih

theorem memInits (c:RangeCert) {α:Type u} (s t:List α) : s∈t.inits↔List.IsPrefix s t := by
  constructor
  · intro h;obtain ⟨i,e⟩:=memGet h
    have f: s=t.take i.val:=e.symm.trans (getInitsFin c t i)
    exact ⟨t.drop i.val,(congrArg (fun k=>k++t.drop i.val) f).trans (splitAppend t i.val)⟩
  · intro h;obtain ⟨r,e⟩:=h;subst t
    have hi:s.length<(s++r).inits.length := by rw [initsLen c,appendLen];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hg:=getMem (s++r).inits ⟨s.length,hi⟩
    have he:((s++r).inits).get ⟨s.length,hi⟩=s := (getInits c (s++r) s.length hi).trans (takePrefix s r)
    exact Eq.mp (congrArg (fun u=>u∈(s++r).inits) he) hg

theorem memTails (c:RangeCert) {α:Type u} (s t:List α) : s∈t.tails↔List.IsSuffix s t := by
  constructor
  · intro h;obtain ⟨i,e⟩:=memGet h
    have f:s=t.drop i.val:=e.symm.trans (getTailsFin c t i)
    exact ⟨t.take i.val,(congrArg (List.append (t.take i.val)) f).trans (splitAppend t i.val)⟩
  · intro h;obtain ⟨r,e⟩:=h;subst t
    have hi:r.length<(r++s).tails.length := by rw [tailsLen c,appendLen];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hg:=getMem (r++s).tails ⟨r.length,hi⟩
    have he:((r++s).tails).get ⟨r.length,hi⟩=s := (getTails c (r++s) r.length hi).trans (dropPrefix r s)
    exact Eq.mp (congrArg (fun u=>u∈(r++s).tails) he) hg

theorem zipGet {α:Type u} {β:Type v} (l:List α) (r:List β) (n:Nat) (h:n<(l.zip r).length) (hl:n<l.length) (hr:n<r.length) :
    (l.zip r).get ⟨n,h⟩=(l.get ⟨n,hl⟩,r.get ⟨n,hr⟩) := by
  induction l generalizing r n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons b r=>cases n with | zero=>rfl | succ n=>exact ih r n (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hr)

theorem zipSplitLen (c:RangeCert) {α:Type u} (l:List α) : (l.inits.zip l.tails).length=l.length+1 :=
  (zipLen c l.inits l.tails ((initsLen c l).trans (tailsLen c l).symm)).trans (initsLen c l)

theorem zipSplitGet (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n<(l.inits.zip l.tails).length) :
    (l.inits.zip l.tails).get ⟨n,h⟩=(l.take n,l.drop n) := by
  have hi:n<l.inits.length:=Eq.mpr (congrArg (Nat.lt n) (initsLen c l)) (Eq.mp (congrArg (Nat.lt n) (zipSplitLen c l)) h)
  have ht:n<l.tails.length:=Eq.mpr (congrArg (Nat.lt n) (tailsLen c l)) (Eq.mp (congrArg (Nat.lt n) (zipSplitLen c l)) h)
  exact (zipGet l.inits l.tails n h hi ht).trans (congrArg₂ Prod.mk (getInits c l n hi) (getTails c l n ht))

theorem memZipSplit (c:RangeCert) {α:Type u} (l s t:List α) : (s,t)∈l.inits.zip l.tails↔s++t=l := by
  constructor
  · intro h;obtain ⟨i,e⟩:=memGet h
    have he:(s,t)=(l.take i.val,l.drop i.val):=e.symm.trans (zipSplitGet c l i.val i.isLt)
    exact (congrArg (fun p:List α×List α=>p.1++p.2) he).trans (splitAppend l i.val)
  · intro e;subst l
    have h:s.length<((s++t).inits.zip (s++t).tails).length := by rw [zipSplitLen c,appendLen];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hg:=getMem ((s++t).inits.zip (s++t).tails) ⟨s.length,h⟩
    have he:= (zipSplitGet c (s++t) s.length h).trans (congrArg₂ Prod.mk (takePrefix s t) (dropPrefix s t))
    exact he ▸ hg
theorem equalOfGet {α:Type u} (l r:List α) (h:l.length=r.length)
    (p:∀ n (hl:n<l.length) (hr:n<r.length),l.get ⟨n,hl⟩=r.get ⟨n,hr⟩) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>
      have he:a=b:=p 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have ht:=ih r (Nat.succ.inj h) (fun n hl hr=>p (n+1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hr))
      exact congrArg₂ List.cons he ht

theorem mapTake {α:Type u} {β:Type v} (l:List α) (f:α→β) (n:Nat) : (l.map f).take n=(l.take n).map f := by
  induction n generalizing l with | zero=>rfl | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons (f a)) (ih l)

theorem mapDrop {α:Type u} {β:Type v} (l:List α) (f:α→β) (n:Nat) : (l.map f).drop n=(l.drop n).map f := by
  induction n generalizing l with | zero=>rfl | succ n ih=>cases l with | nil=>rfl | cons a l=>exact ih l

theorem mapInits (c:RangeCert) {α:Type u} {β:Type v} (l:List α) (f:α→β) : (l.map f).inits=l.inits.map (List.map f) := by
  apply equalOfGet
  · rw [initsLen c,mapLen,mapLen,initsLen c]
  · intro n hn hm
    have h:n<l.inits.length:=Eq.mp (congrArg (Nat.lt n) (mapLen l.inits (List.map f))) hm
    exact (getInits c (l.map f) n hn).trans ((mapTake l f n).trans ((congrArg (List.map f) (getInits c l n h)).symm.trans (mapGet l.inits (List.map f) n h hm).symm))

theorem mapTails (c:RangeCert) {α:Type u} {β:Type v} (l:List α) (f:α→β) : (l.map f).tails=l.tails.map (List.map f) := by
  apply equalOfGet
  · rw [tailsLen c,mapLen,mapLen,tailsLen c]
  · intro n hn hm
    have h:n<l.tails.length:=Eq.mp (congrArg (Nat.lt n) (mapLen l.tails (List.map f))) hm
    exact (getTails c (l.map f) n hn).trans ((mapDrop l f n).trans ((congrArg (List.map f) (getTails c l n h)).symm.trans (mapGet l.tails (List.map f) n h hm).symm))

theorem minRightBound (a b:Nat) : Nat.min a b≤b := by
  by_cases h:a≤b
  · exact Eq.mpr (congrArg (fun k=>k≤b) (show Nat.min a b=a from Nat.min_eq_left h)) h
  · exact Eq.mpr (congrArg (fun k=>k≤b) (Peanlib.TakeBoundaryExact.minRight (Nat.le_of_lt (Nat.lt_of_not_ge h)))) (Nat.le_refl _)

theorem getTake {α:Type u} (l:List α) (n i:Nat) (h:i<(l.take n).length) (hl:i<l.length) : (l.take n).get ⟨i,h⟩=l.get ⟨i,hl⟩ := by
  induction n generalizing l i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hl) | cons a l=>cases i with | zero=>rfl | succ i=>exact ih l i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hl)

theorem takeTake {α:Type u} (l:List α) (n m:Nat) : (l.take n).take m=l.take (Nat.min m n) := by
  induction n generalizing m l with
  | zero=>have h:Nat.min m 0=0:=Peanlib.TakeBoundaryExact.minRight (Nat.zero_le _);rw [h];cases m <;> rfl
  | succ n ih=>
    cases m with
    | zero=>have h:Nat.min 0 (n+1)=0:=Nat.min_eq_left (Nat.zero_le _);rw [h];rfl
    | succ m=>
      rw [Peanlib.TakeBoundaryExact.minSucc m n]
      cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l m)

theorem takeInits (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : (l.take n).inits=l.inits.take (n+1) := by
  apply equalOfGet
  · rw [initsLen c,Peanlib.TakeBoundaryExact.takeLen c,Peanlib.TakeBoundaryExact.takeLen c,initsLen c,Peanlib.TakeBoundaryExact.minSucc]
  · intro i h1 h2
    have he:i<l.inits.length := by
      have h:=Eq.mp (congrArg (Nat.lt i) (Peanlib.TakeBoundaryExact.takeLen c l.inits (n+1))) h2
      exact Nat.lt_of_lt_of_le h (minRightBound _ _)
    have hin:i≤n:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Eq.mp (congrArg (Nat.lt i) (Peanlib.TakeBoundaryExact.takeLen c l.inits (n+1))) h2) (Peanlib.TakeBoundaryExact.minLeftBound _ _))
    have ht:(l.take n).take i=l.take i := (takeTake l n i).trans (congrArg (fun k=>l.take k) (Nat.min_eq_left hin))
    exact (getInits c (l.take n) i h1).trans (ht.trans ((getInits c l i he).symm.trans (getTake l.inits (n+1) i h2 he).symm))
end Peanlib.InitsTailsExact
#print axioms Peanlib.InitsTailsExact.mapLen
#print axioms Peanlib.InitsTailsExact.initsTally
#print axioms Peanlib.InitsTailsExact.tailsTally
#print axioms Peanlib.InitsTailsExact.initsLen
#print axioms Peanlib.InitsTailsExact.tailsLen
#print axioms Peanlib.InitsTailsExact.mapGet
#print axioms Peanlib.InitsTailsExact.getInitsNative
#print axioms Peanlib.InitsTailsExact.getTailsNative
#print axioms Peanlib.InitsTailsExact.getInits
#print axioms Peanlib.InitsTailsExact.getTails
#print axioms Peanlib.InitsTailsExact.getInitsFin
#print axioms Peanlib.InitsTailsExact.getTailsFin
#print axioms Peanlib.InitsTailsExact.memGet
#print axioms Peanlib.InitsTailsExact.getMem
#print axioms Peanlib.InitsTailsExact.splitAppend
#print axioms Peanlib.InitsTailsExact.takePrefix
#print axioms Peanlib.InitsTailsExact.dropPrefix
#print axioms Peanlib.InitsTailsExact.memInits
#print axioms Peanlib.InitsTailsExact.memTails
#print axioms Peanlib.InitsTailsExact.zipGet
#print axioms Peanlib.InitsTailsExact.zipSplitLen
#print axioms Peanlib.InitsTailsExact.zipSplitGet
#print axioms Peanlib.InitsTailsExact.memZipSplit
#print axioms Peanlib.InitsTailsExact.equalOfGet
#print axioms Peanlib.InitsTailsExact.mapTake
#print axioms Peanlib.InitsTailsExact.mapDrop
#print axioms Peanlib.InitsTailsExact.mapInits
#print axioms Peanlib.InitsTailsExact.mapTails
#print axioms Peanlib.InitsTailsExact.minRightBound
#print axioms Peanlib.InitsTailsExact.getTake
#print axioms Peanlib.InitsTailsExact.takeTake
#print axioms Peanlib.InitsTailsExact.takeInits