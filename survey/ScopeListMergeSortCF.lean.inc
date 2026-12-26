
namespace Peanlib.ScopeListSum
universe u
theorem mergeSortHalf (n:Nat) (hn:2≤n) : 0<(n+1)/2 ∧ (n+1)/2<n := by
  have hsplit:=splitNat (Nat.succ_pos 1) (n+1)
  have lo:2*((n+1)/2)≤n+1:=Nat.le.intro hsplit
  have hi:n+1<2*((n+1)/2+1):=by
    have e:=Nat.add_lt_add_left (Nat.mod_lt (n+1) (Nat.succ_pos 1)) (2*((n+1)/2))
    rw [hsplit] at e
    rw [Nat.mul_succ]
    exact e
  constructor
  · apply Nat.pos_of_ne_zero
    intro e
    rw [e] at hi
    exact Nat.not_lt_of_ge (Nat.le_trans hn (Nat.le_succ _)) hi
  · apply Nat.lt_of_not_ge
    intro h
    have le:=Nat.le_trans (Nat.mul_le_mul_left 2 h) lo
    rw [Nat.two_mul] at le
    have ne:1<n:=hn
    exact Nat.not_lt_of_ge le (Nat.add_lt_add_left ne n)
theorem mergeSortSplitEq {α:Type u} (l:List α) (n:Nat) :
    (List.splitAt n l).1=l.take n ∧ (List.splitAt n l).2=l.drop n :=
  ⟨rotGoTake l l [] n rfl,rotGoDrop l l [] n⟩
theorem mergeSortSplitLt {α:Type u} (a b:α) (l:List α) :
    let xs:=a::b::l
    let lr:=List.splitAt ((xs.length+1)/2) xs
    lr.1.length<xs.length ∧ lr.2.length<xs.length := by
  let xs:=a::b::l
  let n:=xs.length
  have hn:2≤n:=Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have hb:=mergeSortHalf n hn
  have eq:=mergeSortSplitEq xs ((n+1)/2)
  change (List.splitAt ((n+1)/2) xs).1.length<n ∧ (List.splitAt ((n+1)/2) xs).2.length<n
  rw [eq.1,eq.2,rotTakeLen _ _ (Nat.le_of_lt hb.2),rotDropLen]
  exact ⟨hb.2,Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn) hb.1⟩
def mergeSortCFFun {α:Type u} (xs:List α) (le:α→α→Bool) : List α :=
  match xs,le with
  | [],_=>[]
  | [a],_=>[a]
  | a::b::l,le=>
    let lr:=List.splitAt (((a::b::l).length+1)/2) (a::b::l)
    sortMergeCF (mergeSortCFFun lr.1 le) (mergeSortCFFun lr.2 le) le
termination_by xs.length
decreasing_by
  · exact (mergeSortSplitLt a b l).1
  · exact (mergeSortSplitLt a b l).2
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let e ← getEnv
  let .ok same := Kernel.isDefEq e {} (mkConst ``List.mergeSort [Level.zero]) (mkConst ``mergeSortCFFun [Level.zero]) | throwError "defeq error"
  unless same do throwError "native mergeSort kernel definitional identity failed"

abbrev MSInput (α:Type u) := (_:List α) ×' (α→α→Bool)
def msLen {α:Type u} (x:MSInput α) : Nat := x.1.length
def msStep {α:Type u} (x:MSInput α) (rec:∀ y:MSInput α,InvImage Nat.lt msLen y x→List α) : List α :=
  match x with
  | ⟨xs,le⟩ =>
    (match (motive := (xs:List α)→(le:α→α→Bool)→(∀ y:MSInput α,InvImage Nat.lt msLen y ⟨xs,le⟩→List α)→List α) xs,le with
      | [],_ => fun _=>[]
      | [a],_ => fun _=>[a]
      | a::b::l,le => fun rec=>
        let lr:=List.splitAt (((a::b::l).length+1)/2) (a::b::l)
        sortMergeCF (rec ⟨lr.1,le⟩ (mergeSortSplitLt a b l).1) (rec ⟨lr.2,le⟩ (mergeSortSplitLt a b l).2) le) rec

theorem msFunFix {α:Type u} (l:List α) (le:α→α→Bool) : mergeSortCFFun l le=WellFounded.Nat.fix msLen msStep ⟨l,le⟩ := by
  delta mergeSortCFFun mergeSortCFFun._unary
  rfl
theorem msGoPair {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (fuel:Nat) (l:List α) (h:l.length<fuel) :
    List.Pairwise r (WellFounded.Nat.fix.go msLen msStep fuel ⟨l,fun a b=>decide (r a b)⟩ h) := by
  induction fuel generalizing l with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    cases l with
    | nil=>exact List.Pairwise.nil
    | cons a l=>cases l with
      | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) .nil
      | cons b l=>
        let xs:=a::b::l
        let k:=(xs.length+1)/2
        let lr:=List.splitAt k xs
        have hs:=mergeSortSplitLt a b l
        have h1:lr.1.length<fuel:=Nat.lt_of_lt_of_le hs.1 (Nat.le_of_lt_succ h)
        have h2:lr.2.length<fuel:=Nat.lt_of_lt_of_le hs.2 (Nat.le_of_lt_succ h)
        change List.Pairwise r (sortMergeCF
          (WellFounded.Nat.fix.go msLen msStep fuel ⟨lr.1,fun a b=>decide (r a b)⟩ h1)
          (WellFounded.Nat.fix.go msLen msStep fuel ⟨lr.2,fun a b=>decide (r a b)⟩ h2) (fun a b=>decide (r a b)))
        exact sortMergePairwisePA shift unshift zero r _ _ (ih lr.1 h1) (ih lr.2 h2)

theorem msPairwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] (l:List α) :
    List.Pairwise r (mergeSortCFFun l (fun a b=>decide (r a b))) := by
  rw [msFunFix]
  unfold WellFounded.Nat.fix
  apply msGoPair shift unshift zero r

theorem msGoPerm {α:Type u} (fuel:Nat) (l:List α) (le:α→α→Bool) (h:l.length<fuel) :
    (WellFounded.Nat.fix.go msLen msStep fuel ⟨l,le⟩ h).Perm l := by
  induction fuel generalizing l with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    cases l with
    | nil=>exact List.Perm.nil
    | cons a l=>cases l with
      | nil=>exact List.Perm.cons _ .nil
      | cons b l=>
        let xs:=a::b::l
        let k:=(xs.length+1)/2
        let lr:=List.splitAt k xs
        have hs:=mergeSortSplitLt a b l
        have h1:lr.1.length<fuel:=Nat.lt_of_lt_of_le hs.1 (Nat.le_of_lt_succ h)
        have h2:lr.2.length<fuel:=Nat.lt_of_lt_of_le hs.2 (Nat.le_of_lt_succ h)
        let l1:=WellFounded.Nat.fix.go msLen msStep fuel ⟨lr.1,le⟩ h1
        let l2:=WellFounded.Nat.fix.go msLen msStep fuel ⟨lr.2,le⟩ h2
        change (sortMergeCF l1 l2 le).Perm xs
        refine (sortMergePermCF l1 l2 le).trans ((List.Perm.append (ih lr.1 h1) (ih lr.2 h2)).trans ?_)
        have e:=mergeSortSplitEq xs k
        change ((List.splitAt k xs).1++(List.splitAt k xs).2).Perm xs
        rw [e.1,e.2,rotTakeDrop]
theorem msPerm {α:Type u} (l:List α) (le:α→α→Bool) : (mergeSortCFFun l le).Perm l := by
  rw [msFunFix]
  unfold WellFounded.Nat.fix
  apply msGoPerm

theorem msSelfPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] [Std.Antisymm r] (l:List α) (h:List.Pairwise r l) :
    mergeSortCFFun l (fun a b=>decide (r a b))=l :=
  sortPermUniquePA shift unshift zero r _ l (msPairwisePA shift unshift zero r l) h (msPerm l _)
theorem msInsertionPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] [Std.Antisymm r] (l:List α) :
    mergeSortCFFun l (fun a b=>decide (r a b))=List.insertionSort r l :=
  sortPermUniquePA shift unshift zero r _ _ (msPairwisePA shift unshift zero r l) (sortPairwisePA shift zero r l) ((msPerm l _).trans (sortPermPA shift zero r l).symm)
def msLinearLE {α:Type u} (g:LinearOrder α) (l:List α) : List α := mergeSortCFFun l (fun a b=>@decide (sortLinearLE g a b) (sortLinearDecLE g a b))
def msLinearGE {α:Type u} (g:LinearOrder α) (l:List α) : List α := mergeSortCFFun l (fun a b=>@decide (sortLinearLE g b a) (sortLinearDecLE g b a))
theorem msLinearLEPA {α:Type u} (g:LinearOrder α) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    @sortLECF α (sortLinearPreorder g) (msLinearLE g l) := by
  let total : Std.Total (sortLinearLE g):=⟨@LinearOrder.le_total α g⟩
  let tr : IsTrans α (sortLinearLE g):=⟨@Preorder.le_trans α (sortLinearPreorder g)⟩
  exact (@sortLEPairPA α (sortLinearPreorder g) shift unshift zero strict _).mpr
    (@msPairwisePA α shift unshift zero (sortLinearLE g) (sortLinearDecLE g) total tr l)
theorem msLinearGEPA {α:Type u} (g:LinearOrder α) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    @sortGECF α (sortLinearPreorder g) (msLinearGE g l) := by
  let total : Std.Total (fun a b=>sortLinearLE g b a):=⟨fun a b=>@LinearOrder.le_total α g b a⟩
  let tr : IsTrans α (fun a b=>sortLinearLE g b a):=⟨fun a b c h1 h2=>@Preorder.le_trans α (sortLinearPreorder g) c b a h2 h1⟩
  exact (@sortGEPairPA α (sortLinearPreorder g) shift unshift zero strict _).mpr
    (@msPairwisePA α shift unshift zero (fun a b=>sortLinearLE g b a) (fun a b=>sortLinearDecLE g b a) total tr l)
end Peanlib.ScopeListSum
