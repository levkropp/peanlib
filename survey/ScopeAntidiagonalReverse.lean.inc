namespace Peanlib.ScopeIco

theorem appendAssoc {α : Type u} (l r s : List α) : (l++r)++s = l++(r++s) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem reverseAuxAppend {α : Type u} (l r : List α) : l.reverseAux r = l.reverseAux [] ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change l.reverseAux (a::r) = l.reverseAux [a] ++ r
    exact (ih (a::r)).trans ((appendAssoc (l.reverseAux []) [a] r).symm.trans
      (congrArg (fun t => t++r) (ih [a]).symm))

theorem reverseCons {α : Type u} (a : α) (l : List α) : (a::l).reverse = l.reverse ++ [a] := reverseAuxAppend l [a]

theorem reverseLen {α : Type u} (l : List α) : l.reverse.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons, appendLen]
    exact congrArg Nat.succ ih

theorem indexTransport {α : Type u} {l r : List α} (e : l=r) (i : Nat)
    (hl : i<l.length) (hr : i<r.length) : l[i] = r[i] := by
  cases e
  rfl

theorem reverseIndexSum {α : Type u} (l : List α) (i j : Nat)
    (hi : i<l.reverse.length) (hj : j<l.length) (hs : i+j+1=l.length) : l.reverse[i] = l[j] := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons a l ih =>
    let r := l.reverse ++ [a]
    have e : (a::l).reverse = r := reverseCons a l
    have hi' : i<r.length := e ▸ hi
    have p := indexTransport e i hi hi'
    cases j with
    | zero =>
      have eqi : i = l.length := Nat.succ.inj hs
      exact p.trans (appendSingletonIndex l.reverse a i hi' (eqi.trans (reverseLen l).symm))
    | succ j =>
      have hs' : i+j+1=l.length := Nat.succ.inj hs
      have j' : j<l.length := Nat.lt_of_succ_lt_succ hj
      have i' : i<l.length := hs' ▸ Nat.lt_succ_of_le (Nat.le_add_right i j)
      have hir : i<l.reverse.length := (reverseLen l).symm ▸ i'
      exact p.trans ((List.getElem_append_left hir).trans (ih i j hir j' hs'))
end Peanlib.ScopeIco
