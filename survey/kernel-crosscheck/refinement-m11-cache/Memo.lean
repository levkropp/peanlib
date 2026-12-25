import Conversion10
namespace TypedMemo
open Lean4Lean RestrictedDependent CompactDependent TypedConversion

/-- Proof-relevant memo cells: key includes environment (as static index),
universe scope, complete context, and exact expression. -/
structure Entry (C : CheckEnv) where
  depth : Nat
  ctx : List RExpr
  expr : RExpr
  ty : RExpr
  checked : Typing C depth ctx expr ty

abbrev Cache (C : CheckEnv) := List (Entry C)

/-- Exact-key lookup, so a cache can neither invent a type nor use a stale
result for another context. Even arbitrary hash or bucket selection may
at most cause misses, not change the returned proof. -/
def get (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) :
    Cache C → Option (InferResult C u g e)
  | [] => none
  | x::xs =>
    if hu : x.depth = u then
      if hg : x.ctx = g then
        if he : x.expr = e then some ⟨x.ty,by rw [← hu,← hg,← he]; exact x.checked⟩
        else get C u g e xs
      else get C u g e xs
    else get C u g e xs

def put (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr)
    (p : InferResult C u g e) (s : Cache C) : Cache C :=
  ⟨u,g,e,p.type,p.proof⟩::s

def checkedApp (C : CheckEnv) (u : Nat) (g : List RExpr) (fuel : Nat)
    (f a : RExpr) (hf : InferResult C u g f) (ha : InferResult C u g a) :
    Option (InferResult C u g (.app f a)) := do
  let pf ← forcePi C u g fuel f hf
  let pa ← convertArgument C u g fuel a pf.domain ha
  return ⟨inst a pf.body 0,app_eq pf.proof pa.down⟩

/-- Minimal state-threaded inference. Reuses positive results only; no claim
that a miss proves failure. The same environment is maintained across a
cache lifetime. -/
def inferMemo (C : CheckEnv) (u : Nat) :
    Nat → (g : List RExpr) → (e : RExpr) → Cache C →
      Option (InferResult C u g e) × Cache C
  | 0,_,_,s => (none,s)
  | fuel+1,g,e,s =>
    match get C u g e s with
    | some p => (some p,s)
    | none =>
      let (r,s') : Option (InferResult C u g e) × Cache C :=
        match e with
        | .app f a =>
          let (rf,s₁) := inferMemo C u fuel g f s
          match rf with
          | none => (none,s₁)
          | some hf =>
            let (ra,s₂) := inferMemo C u fuel g a s₁
            (ra.bind (checkedApp C u g fuel f a hf),s₂)
        | .lam A b =>
          let (ra,s₁) := inferMemo C u fuel g A s
          match ra with
          | none => (none,s₁)
          | some ha =>
            match h : ha.type with
            | .sort l =>
              let (rb,s₂) := inferMemo C u fuel (A::g) b s₁
              let out : Option (InferResult C u g (.lam A b)) := rb.map fun hb =>
                ⟨.pi A hb.type,.lamDF (h ▸ ha.proof) hb.proof⟩
              (out,s₂)
            | _ => (none,s₁)
        | .pi A B =>
          let (ra,s₁) := inferMemo C u fuel g A s
          match ra with
          | none => (none,s₁)
          | some ha =>
            match h : ha.type with
            | .sort l =>
              let (rb,s₂) := inferMemo C u fuel (A::g) B s₁
              match rb with
              | none => (none,s₂)
              | some hb =>
                match h' : hb.type with
                | .sort m =>
                  have pa : Typing C u g A (.sort l) := h ▸ ha.proof
                  have pb : Typing C u (A::g) B (.sort m) := h' ▸ hb.proof
                  (some ⟨.sort (.imax l m),.forallEDF pa pb⟩,s₂)
                | _ => (none,s₂)
            | _ => (none,s₁)
        | x => (structuralResult C u g x,s)
      (r,match r with
        | none => s'
        | some p => put C u g e p s')

#print axioms get
#print axioms checkedApp
#print axioms inferMemo
end TypedMemo