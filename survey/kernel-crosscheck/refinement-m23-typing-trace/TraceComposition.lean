import Lean
namespace M23
structure Semantics where
  eq : Nat → Nat → Prop
  ty : Nat → Nat → Prop
  refl : ∀ a, eq a a
  symm : ∀ {a b}, eq a b → eq b a
  cast : ∀ {a t d}, ty a t → eq t d → ty a d
inductive J where
| eq (l r : Nat)
| ty (v t : Nat)
deriving DecidableEq, Repr
def J.Valid (s : Semantics) : J → Prop
| .eq l r => s.eq l r
| .ty v t => s.ty v t
structure Checked (s : Semantics) where
  j : J
  sound : j.Valid s
inductive Rule where
| identity (v : Nat)
| memo (prior l r : Nat)
| arg (typing equality arg actual expected : Nat)
| typedCache (prior v t : Nat)
deriving Repr
def derive (s : Semantics) (rows : Array (Checked s)) : Rule → Option (Checked s)
| .identity v => some ⟨.eq v v,s.refl v⟩
| .memo p l r => do
  let x ← rows[p]?
  if h : x.j = .eq l r then
    return ⟨.eq l r, Eq.mp (congrArg (J.Valid s) h) x.sound⟩
  else if h : x.j = .eq r l then
    have hv : s.eq r l := Eq.mp (congrArg (J.Valid s) h) x.sound
    return ⟨.eq l r, s.symm hv⟩
  else none
| .typedCache p v t => do
  let x ← rows[p]?
  if h : x.j = .ty v t then
    return ⟨.ty v t,Eq.mp (congrArg (J.Valid s) h) x.sound⟩
  else none
| .arg tp ep a t d => do
  let x ← rows[tp]?
  if ht : x.j = .ty a t then
    let y ← rows[ep]?
    if he : y.j = .eq t d then
      have hxt : s.ty a t := Eq.mp (congrArg (J.Valid s) ht) x.sound
      have hye : s.eq t d := Eq.mp (congrArg (J.Valid s) he) y.sound
      return ⟨.ty a d,s.cast hxt hye⟩
    else none
  else none
theorem derive_sound {s rows rule out} (_h : derive s rows rule = some out) :
    out.j.Valid s := out.sound
theorem exact_receipt {s rows p l r}
    (h : rows[p]? = none) : derive s rows (.memo p l r) = none := by
  simp [derive,h]
theorem wrong_memo_pair {s rows p l r x}
    (h : rows[p]? = some x) (h1 : x.j ≠ .eq l r) (h2 : x.j ≠ .eq r l) :
    derive s rows (.memo p l r) = none := by
  simp [derive,h,h1,h2]
theorem wrong_arg_type {s rows tp ep a t d x}
    (h : rows[tp]? = some x) (hx : x.j ≠ .ty a t) :
    derive s rows (.arg tp ep a t d) = none := by
  simp [derive,h,hx]
theorem wrong_arg_eq {s rows tp ep a t d x y}
    (h : rows[tp]? = some x) (h2 : rows[ep]? = some y)
    (hx : x.j = .ty a t) (hy : y.j ≠ .eq t d) :
    derive s rows (.arg tp ep a t d) = none := by
  simp [derive,h,h2,hx,hy]
theorem wrong_ty_cache {s rows p v t x}
    (h : rows[p]? = some x) (hx : x.j ≠ .ty v t) :
    derive s rows (.typedCache p v t) = none := by
  simp [derive,h,hx]
#print axioms derive_sound
#print axioms exact_receipt
#print axioms wrong_memo_pair
#print axioms wrong_arg_type
#print axioms wrong_arg_eq
#print axioms wrong_ty_cache
end M23
