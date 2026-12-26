namespace Peanlib.ScopeListSum
universe u v
def cleanHasNotBitCF (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n)≠1
-- The generated sparse cases use exactly this primitive recursor with a proof
-- of the impossible constructor tag. The only proof field is irrelevant.
def sparseNilCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (nil:motive []) (other:cleanHasNotBitCF 1 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=> (cleanHasNotBitCF 1 t.ctorIdx→motive t)→motive t)
    (fun _=>nil) (fun _a _l _ e=>e (show cleanHasNotBitCF 1 1 from by unfold cleanHasNotBitCF;decide)) t other

def sparseConsCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (cons:∀ a l,motive (a::l)) (other:cleanHasNotBitCF 2 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=>(cleanHasNotBitCF 2 t.ctorIdx→motive t)→motive t)
    (fun e=>e (show cleanHasNotBitCF 2 0 from by unfold cleanHasNotBitCF;decide)) (fun a l _ _=>cons a l) t other

def basicForallSparseCF {α:Type u} (p:α→Prop) (l:List α) : Prop :=
  List.brecOn (motive:=fun _=>Prop) l (fun x f=>
    List.casesOn (motive:=fun t=>List.below (motive:=fun _=>Prop) t→Prop) x (fun _=>True)
      (fun a t=>sparseNilCF (motive:=fun t=>List.below (motive:=fun _=>Prop) (a::t)→Prop) t
        (fun _=>p a) (fun _ f=>p a ∧ f.1)) f)

def basicLastISparseCF {α:Type u} [Inhabited α] (l:List α) : α :=
  List.brecOn (motive:=fun _=>α) l (fun x f=>
    List.casesOn (motive:=fun t=>List.below (motive:=fun _=>α) t→α) x (fun _=>default)
      (fun a t=>List.casesOn (motive:=fun t=>List.below (motive:=fun _=>α) (a::t)→α) t (fun _=>a)
        (fun b s=>sparseNilCF (motive:=fun s=>List.below (motive:=fun _=>α) (a::b::s)→α) s
          (fun _=>b) (fun _ f=>f.2.1))) f)

def basicBangSparseCF {α:Type u} [Inhabited α] (l:List α) (n:Nat) : α :=
  List.brecOn (motive:=fun _=>Nat→α) l (fun x f n=>
    sparseConsCF (motive:=fun t=>List.below (motive:=fun _=>Nat→α) t→α) x
      (fun a t=>Nat.casesOn (motive:=fun _=>List.below (motive:=fun _=>Nat→α) (a::t)→α) n
        (fun _=>a) (fun n f=>f.1 n))
      (fun _ _=>panicWithPosWithDecl "Init.GetElem" "List.get!Internal" 333 18 "invalid index") f) n
end Peanlib.ScopeListSum
