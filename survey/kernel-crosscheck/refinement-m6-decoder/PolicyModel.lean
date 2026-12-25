namespace StrictExport
inductive Kind where
  | safeDef | unsafeDef | partialDef | theorem | safeInduct | unsafeInduct
  | safeCtor | unsafeCtor | safeRec | unsafeRec | axiom | quot | opaque
  deriving DecidableEq
def allowed : Kind → Bool
  | .safeDef | .theorem | .safeInduct | .safeCtor | .safeRec => true
  | _ => false
structure Node where
  admissible : Bool
  refs : List Nat
  children : List Nat
-- Source loop abstraction: read combines allocated membership and row projection.
-- Children/worklist are reversed relative to Vec's push/pop order.
def execVisit (ns : List Nat) (read : Nat → Option Node) :
    Nat → List Nat → List Nat → Option (List Nat)
  | _, seen, [] => some seen
  | 0, _, _::_ => none
  | f+1, seen, e::todo =>
    do
      let x ← read e
      if seen.contains e then execVisit ns read f seen todo else
      if x.admissible && x.refs.all (fun n => ns.contains n) then
        execVisit ns read f (e::seen) (x.children ++ todo)
      else none
end StrictExport
