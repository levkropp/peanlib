import ListFirstShape
namespace Peanlib.TakeWhileExact
open Peanlib.ListFirstShape
open Peanlib.ListBoolCount hiding Cert
abbrev Cert := Peanlib.FinPredicate.Cert

theorem falseOfNotTrue (b:Bool) (h:¬b=true) : b=false := by cases b with | false=>rfl | true=>exact False.elim (h rfl)
theorem trueOfNotFalse (b:Bool) (h:¬b=false) : b=true := by cases b with | true=>rfl | false=>exact False.elim (h rfl)
theorem firstFalse {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k<l.length)
    (h:readBool (fun a=>!p a) l k=1) (before:∀ j<k,readBool (fun a=>!p a) l j≠1) :
    l.dropWhile p ≠ [] ∧ l.takeWhile p ≠ l ∧ (∀ hn:0<(l.dropWhile p).length, ¬p ((l.dropWhile p).get ⟨0,hn⟩)) := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases k with
    | zero=>
      have e:=bitOne (fun a=>!p a) a h
      have hp:p a=false:=by cases z:p a with | false=>rfl | true=>exact False.elim (Bool.noConfusion (z ▸ e))
      rw [List.dropWhile, List.takeWhile,hp]
      refine ⟨?_,?_,?_⟩
      · intro e;cases e
      · intro e;cases e
      · intro _ z;exact Bool.noConfusion (hp.symm.trans z)
    | succ k=>
      have e:=bitNotOne (fun a=>!p a) a (before 0 (Nat.succ_pos k))
      have hp:p a=true:=by cases z:p a with | true=>rfl | false=>exact False.elim (Bool.noConfusion (z ▸ e))
      have res:=ih k (Nat.lt_of_succ_lt_succ hk) h (fun j hj=>before (j+1) (Nat.succ_lt_succ hj))
      rw [List.dropWhile,List.takeWhile,hp]
      exact ⟨res.1,fun e=>res.2.1 (List.cons.inj e).2,res.2.2⟩

theorem takeAll {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=true) : l.takeWhile p=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [List.takeWhile,h a (.head _),ih (fun x hx=>h x (.tail _ hx))]

theorem firstFailure (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∃ a∈l,p a=false)
    (no: (l.dropWhile p≠[] ∧ l.takeWhile p≠l ∧ (∀ hn:0<(l.dropWhile p).length,¬p ((l.dropWhile p).get ⟨0,hn⟩)))→False) : False := by
  obtain ⟨a,ha,hp⟩:=h
  exact firstMarked c (fun a=>!p a) l ⟨a,ha,hp ▸ rfl⟩ (fun k hk h before=>no (firstFalse p l k hk h before))

theorem dropNil (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.dropWhile p=[] ↔ ∀ x∈l,p x := by
  constructor
  · intro h x hx
    cases e:p x with
    | true=>rfl
    | false=>exact False.elim (firstFailure c p l ⟨x,hx,e⟩ (fun q=>q.1 h))
  · intro h
    have e:=dropAll p l h
    cases z:l.dropWhile p with | nil=>rfl | cons a t=>exact False.elim (Nat.noConfusion (z ▸ e))

theorem takeSelf (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.takeWhile p=l ↔ ∀ x∈l,p x := by
  constructor
  · intro h x hx
    cases e:p x with | true=>rfl | false=>exact False.elim (firstFailure c p l ⟨x,hx,e⟩ (fun q=>q.2.1 h))
  · exact takeAll p l

theorem dropHead (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (hn:0<(l.dropWhile p).length) : ¬p ((l.dropWhile p).get ⟨0,hn⟩) := by
  intro h
  cases allOrMiss p l with
  | inl all=>exact Nat.not_lt_zero _ ((dropAll p l all) ▸ hn)
  | inr fail=>exact firstFailure c p l fail (fun q=>q.2.2 hn h)

theorem dropSelf (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.dropWhile p=l ↔ ∀ hn:0<l.length, ¬p (l.get ⟨0,hn⟩) := by
  cases l with
  | nil=>exact ⟨fun _ hn=>False.elim (Nat.not_lt_zero _ hn),fun _=>rfl⟩
  | cons a l=>
    cases hp:p a with
    | false=>exact ⟨fun _ _ h=>Bool.noConfusion (hp.symm.trans h),fun _=>by rw [List.dropWhile,hp]⟩
    | true=>
      constructor
      · intro h hn
        have e:=congrArg List.length h
        rw [List.dropWhile,hp] at e
        change (l.dropWhile p).length=l.length+1 at e
        exact False.elim (Nat.not_succ_le_self l.length (Eq.mp (congrArg (fun n=>n≤l.length) e) (dropWhileBound c p l)))
      · intro h;exact False.elim (h (Nat.succ_pos _) hp)

theorem memTake {α:Type u} (p:α→Bool) (l:List α) (x:α) (h:x∈l.takeWhile p) : p x=true := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih=>
    rw [List.takeWhile] at h
    cases hp:p a with
    | false=>rw [hp] at h;exact False.elim (nomatch h)
    | true=>rw [hp] at h;cases h with | head=>exact hp | tail _ h=>exact ih h

theorem takeIdem (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : (l.takeWhile p).takeWhile p=l.takeWhile p :=
  (takeSelf c p _).mpr (memTake p l)

#print axioms firstFalse
#print axioms takeAll
#print axioms firstFailure
#print axioms dropNil
#print axioms takeSelf
#print axioms dropHead
#print axioms dropSelf
#print axioms memTake
#print axioms takeIdem
end Peanlib.TakeWhileExact
