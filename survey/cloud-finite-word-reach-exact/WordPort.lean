import CastMapPrimePort
import Mathlib.Algebra.FreeMonoid.Basic
namespace Peanlib.CloudFiniteWord
open Peanlib.CloudNatCastMapPrime
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
private theorem wordInd (P : List A → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a::l)) (l : List A) : P l := by
  refine propagate (fun n=>∀ x:List A,x.length=n→P x) ?_ ?_ l.length l rfl
  · intro l h
    cases l with
    | nil=>exact h0
    | cons a l=>exact False.elim (Nat.noConfusion h)
  · intro n ih l h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons a l=>exact hs a l (ih l (Nat.succ.inj h))
theorem wordIndGeneral {motive : List A → Prop} (z : List A) (one : motive [])
    (of : ∀ x : A, motive [x]) (mul : ∀ x y : List A, motive x→motive y→motive (x++y)) : motive z :=
  wordInd motive one (fun a l ih=>mul [a] l (of a) ih) z
theorem wordIndCons {motive : List A → Prop} (a : List A) (one : motive [])
    (of_mul : ∀ b a, motive a → motive (b::a)) : motive a :=
  wordInd motive one of_mul a
theorem lengthSurj [Nonempty A] : Function.Surjective (@List.length A) := by
  rcases ‹Nonempty A› with ⟨a⟩
  intro n
  refine propagate (fun k=>∃ l:List A,l.length=k) ?_ ?_ n
  · exact ⟨[],rfl⟩
  · intro k ⟨l,h⟩; exact ⟨a::l,congrArg Nat.succ h⟩
theorem lengthAppend (a b : List A) : (a++b).length=a.length+b.length := by
  refine wordInd (fun a=>(a++b).length=a.length+b.length) ?_ ?_ a
  · exact (Nat.zero_add _).symm
  · intro x l ih
    change (l++b).length.succ=l.length.succ+b.length
    rw [ih,Nat.succ_add]
theorem memAppend {m:A} {a b:List A} : m∈a++b↔m∈a∨m∈b := by
  refine wordInd (fun a=>m∈a++b↔m∈a∨m∈b) ?_ ?_ a
  · exact ⟨Or.inr,fun h=>h.elim (fun h=>False.elim (List.not_mem_nil h)) id⟩
  · intro x l ih
    constructor
    · intro h
      change m∈x::(l++b) at h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>exact (ih.mp h).elim (fun q=>Or.inl (List.Mem.tail _ q)) Or.inr
    · intro h
      change m∈x::(l++b)
      rcases h with h|h
      · cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      · exact List.Mem.tail _ (ih.mpr (Or.inr h))
private theorem appendAssocCF (a b c:List A) : (a++b)++c=a++(b++c) := by
  refine wordInd (fun a=>(a++b)++c=a++(b++c)) ?_ ?_ a
  · rfl
  · intro x l ih;change x::((l++b)++c)=x::(l++(b++c));rw [ih]
private theorem appendNilCF (a:List A) : a++[]=a := by
  refine wordInd (fun a=>a++[]=a) ?_ ?_ a
  · rfl
  · intro x l ih;change x::(l++[])=x::l;rw [ih]
private theorem reverseAuxAppend (l tail extra:List A) :
    List.reverseAux l (tail++extra)=List.reverseAux l tail++extra := by
  refine wordInd (fun l=>∀ tail:List A,List.reverseAux l (tail++extra)=List.reverseAux l tail++extra) ?_ ?_ l tail
  · intro tail;rfl
  · intro x l ih tail
    change List.reverseAux l ((x::tail)++extra)=List.reverseAux l (x::tail)++extra
    exact ih (x::tail)
private theorem reverseConsCF (x:A) (l:List A) : (x::l).reverse=l.reverse++[x] := by
  exact reverseAuxAppend l [] [x]
theorem lengthReverse {a:List A} : a.reverse.length=a.length := by
  refine wordInd (fun l=>l.reverse.length=l.length) ?_ ?_ a
  · rfl
  · intro x l ih;rw [reverseConsCF,lengthAppend,ih];rfl
theorem reverseAppend {a b:List A} : (a++b).reverse=b.reverse++a.reverse := by
  refine wordInd (fun l=>(l++b).reverse=b.reverse++l.reverse) ?_ ?_ a
  · exact (appendNilCF _).symm
  · intro x l ih
    change (x::(l++b)).reverse=_
    rw [reverseConsCF,reverseConsCF,ih,appendAssocCF]
theorem reverseReverse {a:List A} : a.reverse.reverse=a := by
  refine wordInd (fun l=>l.reverse.reverse=l) ?_ ?_ a
  · rfl
  · intro x l ih;rw [reverseConsCF,reverseAppend,ih];rfl
theorem mapMap {f : B→C} {g : A→B} {x : List A} : (x.map g).map f=x.map (f∘g) := by
  refine wordInd (fun l=>(l.map g).map f=l.map (f∘g)) ?_ ?_ x
  · rfl
  · intro a l ih;change f (g a)::(l.map g).map f=f (g a)::l.map (f∘g);rw [ih]
theorem mapMapExact {D : Type u} {E : Type v} {f : D→E} {F : Type w} {g : F→D} {x : List F} : (x.map g).map f=x.map (f∘g) := mapMap
theorem memMap {f:A→B} {a:List A} {m:B} : m∈a.map f↔∃ n∈a,f n=m := by
  refine wordInd (fun a=>m∈a.map f↔∃ n∈a,f n=m) ?_ ?_ a
  · constructor
    · intro h; exact False.elim (List.not_mem_nil h)
    · intro ⟨n,h,e⟩;exact False.elim (List.not_mem_nil h)
  · intro x l ih
    constructor
    · intro h
      change m∈f x::l.map f at h
      cases h with
      | head=>exact ⟨x,List.Mem.head _,rfl⟩
      | tail _ h=>obtain ⟨n,hn,e⟩:=ih.mp h;exact ⟨n,List.Mem.tail _ hn,e⟩
    · intro ⟨n,hn,e⟩
      change m∈f x::l.map f
      cases hn with
      | head=>rw [e];exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih.mpr ⟨n,h,e⟩)
theorem mapInverse {x:List A} (e:A≃B) : (x.map e.toFun).map e.invFun=x := by
  refine wordInd (fun l=>(l.map e.toFun).map e.invFun=l) ?_ ?_ x
  · rfl
  · intro a l ih;change e.invFun (e.toFun a)::(l.map e.toFun).map e.invFun=a::l;rw [e.left_inv,ih]
theorem mapInverseOther {x:List B} (e:A≃B) : (x.map e.invFun).map e.toFun=x := by
  refine wordInd (fun l=>(l.map e.invFun).map e.toFun=l) ?_ ?_ x
  · rfl
  · intro b l ih;change e.toFun (e.invFun b)::(l.map e.invFun).map e.toFun=b::l;rw [e.right_inv,ih]
theorem mapSurj {f:A→B} : Function.Surjective (List.map f) ↔ Function.Surjective f := by
  constructor
  · intro h b
    obtain ⟨l,e⟩:=h [b]
    cases l with
    | nil=>change ([]:List B)=[b] at e;cases e
    | cons a l=>exact ⟨a,List.cons.inj e |>.1⟩
  · intro h l
    refine wordInd (fun l=>∃ x:List A,x.map f=l) ?_ ?_ l
    · exact ⟨[],rfl⟩
    · intro b l ⟨x,e⟩
      obtain ⟨a,ha⟩:=h b
      exact ⟨a::x,by change f a::x.map f=b::l;rw [ha,e]⟩
private theorem mulFold [Monoid A] (xs:List A) (acc:A) : xs.foldl (·*·) acc=acc*xs.prod := by
  refine wordInd (fun xs=>∀ acc:A,xs.foldl (·*·) acc=acc*xs.prod) ?_ ?_ xs acc
  · intro a;exact (mul_one a).symm
  · intro x l ih a
    change l.foldl (·*·) (a*x)=a*(x*l.prod)
    rw [ih,mul_assoc]
theorem prodAux [Monoid A] (l:List A) : FreeMonoid.prodAux l=l.prod := by
  cases l with
  | nil=>rfl
  | cons a l=>exact mulFold l a
private theorem addFold [AddMonoid A] (xs:List A) (acc:A) : xs.foldl (·+·) acc=acc+xs.sum := by
  refine wordInd (fun xs=>∀ acc:A,xs.foldl (·+·) acc=acc+xs.sum) ?_ ?_ xs acc
  · intro a;exact (add_zero a).symm
  · intro x l ih a
    change l.foldl (·+·) (a+x)=a+(x+l.sum)
    rw [ih,add_assoc]
theorem sumAux [AddMonoid A] (l:List A) : FreeAddMonoid.sumAux l=l.sum := by
  cases l with
  | nil=>rfl
  | cons a l=>exact addFold l a
theorem toListProd (xs:List (List A)) : xs.foldr (·++·) []=(xs.map id).flatten := by
  refine wordInd (fun xs:List (List A)=>xs.foldr (·++·) []=(xs.map id).flatten) ?_ ?_ xs
  · rfl
  · intro a l ih
    change a++l.foldr (·++·) []=(a::l.map id).flatten
    rw [ih,List.flatten_cons]
theorem ofListFlatten (xs:List (List A)) : xs.flatten=(xs.map id).foldr (·++·) [] := by
  refine wordInd (fun xs:List (List A)=>xs.flatten=(xs.map id).foldr (·++·) []) ?_ ?_ xs
  · rfl
  · intro a l ih
    change a++l.flatten=a++(l.map id).foldr (·++·) []
    exact congrArg (fun z:List A=>a++z) ih
end Peanlib.CloudFiniteWord
