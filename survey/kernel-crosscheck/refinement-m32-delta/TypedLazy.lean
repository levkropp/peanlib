import ConversionFrames
import DeclarationGate
open Lean4Lean RestrictedDependent NativeTyping
namespace TypedLazy

/-- Authority is an exact definition equation already authorized in the independent
environment. Supplying an arbitrary candidate equation cannot synthesize membership. -/
structure Head (env:VEnv) (n:Name) where
  d : VDefEq
  shape : d.lhs=.const n (VLevel.params d.uvars)
  authorized : env.defeqs d

abbrev Authority (env:VEnv) := (n:Name) → Option (Head env n)

structure Reduction (env:VEnv) (u:Nat) (g:List VExpr) (e A:VExpr) where
  next : VExpr
  eq : env.IsDefEq u g e next A

def delta (env:VEnv) (auth:Authority env) (u:Nat) (g:List VExpr) (n:Name)
    (ls:List VLevel) (A:VExpr) : Option (Reduction env u g (.const n ls) A) := do
  let r ← auth n
  if h:ls.length=r.d.uvars ∧ levelsWF u ls=true ∧ r.d.type.instL ls=A then
    let hq:=VEnv.IsDefEq.extra (Γ:=g) r.authorized (levelsWF_sound h.2.1) h.1
    have heq : env.IsDefEq u g (.const n ls) (r.d.rhs.instL ls) A := by
      rw [r.shape,VExpr.instL,VLevel.inst_map_id h.1,h.2.2] at hq
      exact hq
    return ⟨r.d.rhs.instL ls,heq⟩
  else none

def typed (env:VEnv) (u:Nat) (g:List VExpr) (e A:VExpr) :
    Option (PLift (env.HasType u g e A)) :=
  match hi:infer env u g e with
  | none=>none
  | some q=>if h:q=A then some ⟨h ▸ infer_sound hi⟩ else none

/-- Restricted one-step head delta/beta/application congruence in the
independent declarative relation. No eager arithmetic, projection,
native calls, recursive equations, or blind conversion. -/
def headStep (env:VEnv) (auth:Authority env) (u:Nat) (g:List VExpr) :
    (e A:VExpr) → Option (Reduction env u g e A)
  | .const n ls,A=>delta env auth u g n ls A
  | .app f a,T=>do
    let .forallE A B ← infer env u g f | none
    let ha ← typed env u g a A
    if ht:B.inst a=T then
      match hf:f with
      | .lam D body =>
        if hd:D=A then
          let hb ← typed env u (D::g) body B
          return ⟨body.inst a,by rw [hf]; subst D; subst T; exact .beta hb.down ha.down⟩
        else none
      | _ =>
        let q ← headStep env auth u g f (.forallE A B)
        return ⟨.app q.next a,ht ▸ .appDF q.eq ha.down⟩
    else none
  | _,_=>none

/-- Deterministic exact witness chain. The bound and expected endpoint
are independently supplied; exhaustion or mismatch rejects. -/
def reduceN (env:VEnv) (auth:Authority env) (u:Nat) (g:List VExpr)
    (e A:VExpr) (h:env.HasType u g e A) : Nat → Option (Reduction env u g e A)
  | 0=>some ⟨e,h⟩
  | n+1=>do
    let q ← reduceN env auth u g e A h n
    let r ← headStep env auth u g q.next A
    return ⟨r.next,.trans q.eq r.eq⟩

structure RawUnfold where
  before : Nat
  unfolded : Nat
  after : Nat
  name : Name
  steps1 : Nat
  steps2 : Nat

/-- Bind the exact runtime source head/spine and both intermediate values
returned by unfold_with/whnf_core_cheap. All computation is independently
proved. Currently only delta and beta; other native paths reject. -/
def checkUnfold (o:Obs) (auth:Authority o.env) (c:Nat) (A:VExpr)
    (u:RawUnfold) : Option (Checked o) := do
  let g ← readCtx o c
  let x ← o.values c u.before
  let y ← o.values c u.unfolded
  let z ← o.values c u.after
  let h ← typed o.env o.U g.gamma x A
  let hd ← match o.spines c u.before with
    | some (head,_)=>o.values c head
    | none=>some x
  match hd with
  | .const n _ =>
    if n=u.name ∧ u.steps1>0 then
      let q ← reduceN o.env auth o.U g.gamma x A h.down u.steps1
      if hy:q.next=y then
        let hY : o.env.HasType o.U g.gamma y A := by
          rw [←hy]; exact .trans (.symm q.eq) q.eq
        let r ← reduceN o.env auth o.U g.gamma y A hY u.steps2
        if hz:r.next=z then
          emit o (.C c u.before u.after A) (.eq g x z A) (.trans (hy ▸ q.eq) (hz ▸ r.eq))
        else none
      else none
    else none
  | _=>none

theorem unfold_sound {o:Obs} {auth:Authority o.env} {c A u q}
    (h:checkUnfold o auth c A u=some q) : Valid o.env o.U q.sem := q.proof

/-- Exact successful terminal comparison and actual pair readbacks must
already have typed equality. No native success boolean serves as a proof. -/
structure Pair (o:Obs) (g:Context) (A:VExpr) where
  l : VExpr
  r : VExpr
  x : VExpr
  y : VExpr
  lstep : o.env.IsDefEq o.U g.gamma l x A
  rstep : o.env.IsDefEq o.U g.gamma r y A

def conclude (o:Obs) (g:Context) (c l r:Nat) (A:VExpr)
    (p:Pair o g A) (terminal:o.env.IsDefEq o.U g.gamma p.x p.y A) : Option (Checked o) :=
  emit o (.C c l r A) (.eq g p.l p.r A) (.trans p.lstep (.trans terminal (.symm p.rstep)))

#print axioms delta
#print axioms headStep
#print axioms reduceN
#print axioms checkUnfold
#print axioms unfold_sound
#print axioms conclude

/-- Actual source E identity and typed C-to-E wrapper. -/
def eExact (o:Obs) (c v:Nat) (A:VExpr) : Option (Checked o) := do
  let g ← readCtx o c
  let x ← o.values c v
  let h ← TypedLazy.typed o.env o.U g.gamma x A
  emit o (.E c v v A) (.eq g x x A) h.down

def fromCore (o:Obs) (p:Array (Checked o)) (c l r i:Nat) (A:VExpr) : Option (Checked o) := do
  let g ← readCtx o c
  let x ← o.values c l
  let y ← o.values c r
  let h ← take o p i (.C c l r A) (.eq g x y A)
  emit o (.E c l r A) (.eq g x y A) h.down

/-- Exact right-to-left transformation of an observed native input pair
through a checked reduction and checked comparison of reduced values. -/
def completeRight (o:Obs) (p:Array (Checked o)) (c l r mid i j:Nat) (A:VExpr) : Option (Checked o) := do
  let g ← readCtx o c
  let x ← o.values c l
  let y ← o.values c r
  let z ← o.values c mid
  let h ← take o p i (.C c l mid A) (.eq g x z A)
  let k ← take o p j (.C c r mid A) (.eq g y z A)
  emit o (.C c l r A) (.eq g x y A) (.trans h.down (.symm k.down))

def reverseCore (o:Obs) (p:Array (Checked o)) (c l r i:Nat) (A:VExpr) : Option (Checked o) := do
  let g ← readCtx o c
  let x ← o.values c l
  let y ← o.values c r
  let h ← take o p i (.C c r l A) (.eq g y x A)
  emit o (.C c l r A) (.eq g x y A) (.symm h.down)

#print axioms eExact
#print axioms fromCore
#print axioms completeRight
#print axioms reverseCore

end TypedLazy