import ListPowerShape
namespace Peanlib.ListPowerArrayShape
open Peanlib.ListPowerShape
theorem concatSize {α:Type u} (l:List α) (x:α) : (l.concat x).length=l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem pushSize {α:Type u} (xs:Array α) (x:α) : (xs.push x).size=xs.size+1 := concatSize xs.toList x
def pushStep {α:Type u} (a:α) (r:Array (List α)) (l:List α) : Id (Array (List α)) := r.push (a::l)
theorem loopSize {α:Type u} (a:α) (xs:Array (List α)) (i j:Nat) (acc:Array (List α))
    (h:j+i=xs.size) : ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) i j acc).run).size=acc.size+i := by
  induction i generalizing j acc with
  | zero =>
    have hj:j=xs.size := h
    have hn : ¬j<xs.size := fun he=>Nat.lt_irrefl j (Eq.mp (congrArg (fun z=>j<z) hj.symm) he)
    unfold Array.foldlM.loop
    rw [dif_neg hn]
    rfl
  | succ i ih =>
    have hlt:j<xs.size := h ▸ Nat.lt_succ_of_le (Nat.le_add_right j i)
    unfold Array.foldlM.loop
    rw [dif_pos hlt]
    change ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) i (j+1) (acc.push (a::xs[j]))).run).size=acc.size+(i+1)
    have hnext : j+1+i=xs.size := (Nat.succ_add j i).trans h
    rw [ih (j+1) (acc.push (a::xs[j])) hnext,pushSize,Nat.succ_add]
    rfl
theorem foldPushSize {α:Type u} (a:α) (xs:Array (List α)) :
    (xs.foldl (fun r l=>r.push (a::l)) xs).size=xs.size*2 := by
  unfold Array.foldl Array.foldlM
  rw [dif_pos (Nat.le_refl xs.size)]
  change ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) xs.size 0 xs).run).size=xs.size*2
  rw [loopSize a xs xs.size 0 xs (Nat.zero_add _)]
  change xs.size+xs.size=xs.size*1+xs.size
  exact congrArg (fun z=>z+xs.size) (Nat.zero_add xs.size).symm
theorem sublistsPrimeStep {α:Type u} (a:α) (l:List α) : (a::l).sublists'.length=l.sublists'.length*2 := by
  let f := fun (a:α) (arr:Array (List α))=>arr.foldl (fun r l=>r.push (a::l)) arr
  change (f a (l.foldr f #[[]])).size=(l.foldr f #[[]]).size*2
  exact foldPushSize a _
theorem sublistsPrimeLength (cert:Cert) {α:Type u} (l:List α) : l.sublists'.length=Nat.pow 2 l.length :=
  unique cert 2 l.length _ _ (traceGraph (append cert) (fun l:List α=>l.sublists'.length) 2 rfl sublistsPrimeStep l)
    (nativeGraph (append cert) 2 l.length)
end Peanlib.ListPowerArrayShape
#print axioms Peanlib.ListPowerArrayShape.concatSize
#print axioms Peanlib.ListPowerArrayShape.pushSize
#print axioms Peanlib.ListPowerArrayShape.loopSize
#print axioms Peanlib.ListPowerArrayShape.foldPushSize
#print axioms Peanlib.ListPowerArrayShape.sublistsPrimeStep
#print axioms Peanlib.ListPowerArrayShape.sublistsPrimeLength

