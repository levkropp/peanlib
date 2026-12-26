import DependentFrames
import BinderSource
open Lean4Lean CompactDependent RestrictedDependent NativeTyping DependentFrames
namespace ConversionFrames

def levelsEq : List VLevel→List VLevel→Bool
  | [],[]=>true
  | a::as,b::bs=>levelEq a b && levelsEq as bs
  | _,_=>false
theorem levelsEq_sound {as bs:List VLevel} (h:levelsEq as bs=true) :
    List.Forall₂ (fun a b:VLevel=>a≈b) as bs := by
  induction as generalizing bs with
  | nil=>cases bs <;> simp [levelsEq] at h; exact .nil
  | cons a as ih=>
    cases bs with
    | nil=>simp [levelsEq] at h
    | cons b bs=>
      simp [levelsEq] at h
      exact .cons (levelEq_sound h.1) (ih h.2)

def cQuick (o:Obs) (p:Array (Checked o)) (c l r t tp:Nat) (A:VExpr) : Option (Checked o) := do
  let g←readCtx o c
  let x←o.values c l
  let y←o.values c r
  let h←takeTyped o p tp c l t g x A
  if hxy:x=y then emit o (.C c l r A) (.eq g x y A) (by rw [←hxy]; exact h.down) else none

def cSort (o:Obs) (c l r:Nat) (A:VExpr) : Option (Checked o) := do
  match observe o (.C c l r A) with
  | some (.eq g (.sort u) (.sort v) B)=>
    if h:u.WF o.U ∧ v.WF o.U ∧ levelEq u v=true ∧ B=.sort (.succ u) then
      emit o (.C c l r A) (.eq g (.sort u) (.sort v) B)
        (by rw [h.2.2.2]; exact .sortDF h.1 h.2.1 (levelEq_sound h.2.2.1))
    else none
  | _=>none

def cConst (o:Obs) (c l r:Nat) (A:VExpr) : Option (Checked o) := do
  match observe o (.C c l r A) with
  | some (.eq g (.const n ls) (.const m ms) B)=>
    if hnm:n=m then
      match hc:o.env.constants n with
      | none=>none
      | some ci=>
        if h:ls.length=ci.uvars ∧ levelsWF o.U ls=true ∧ levelsWF o.U ms=true ∧
             levelsEq ls ms=true ∧ B=ci.type.instL ls then
          emit o (.C c l r A) (.eq g (.const n ls) (.const m ms) B) (by
            subst m
            rw [h.2.2.2.2]
            exact .constDF hc (levelsWF_sound h.2.1) (levelsWF_sound h.2.2.1) h.1 (levelsEq_sound h.2.2.2.1))
        else none
    else none
  | _=>none

structure PairTyped (o:Obs) (g:Context) where
  left : VExpr
  right : VExpr
  ty : VExpr
  proof : o.env.IsDefEq o.U g.gamma left right ty

def castPair (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context)
    (f:PairTyped o g) (st:Option CastStep) : Option (PairTyped o g) := do
  match st with
  | none=>return f
  | some s=>
    let out←o.values c s.expected
    let h←take o p s.ref (.E c s.actual s.expected (.sort s.rank)) (.eq g f.ty out (.sort s.rank))
    return ⟨f.left,f.right,out,.defeqDF h.down f.proof⟩

structure EqStep where
  left : Nat
  right : Nat
  ref : Nat
  ensurePi : Option CastStep

def eqOne (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (f:PairTyped o g)
    (s:EqStep) : Option (PairTyped o g) := do
  let ft←castPair o p c g f s.ensurePi
  match hf:ft.ty with
  | .forallE A B=>
    let a←o.values c s.left
    let b←o.values c s.right
    let he←take o p s.ref (.E c s.left s.right A) (.eq g a b A)
    return ⟨.app ft.left a,.app ft.right b,B.inst a,.appDF (hf ▸ ft.proof) he.down⟩
  | _=>none

def eqWalk (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) :
    PairTyped o g→List EqStep→Option (PairTyped o g)
  | f,[]=>some f
  | f,s::ss=>do eqWalk o p c g (←eqOne o p c g f s) ss

/-- Native def_eq_app requires actual heads and equal-length ordered spines.
The proof casts at typed function shape only via earlier exact E evidence. -/
def cApp (o:Obs) (p:Array (Checked o)) (c l r hl hr headRef:Nat)
    (F A:VExpr) (ss:List EqStep) (final:Option CastStep) : Option (Checked o) := do
  if o.tags l=some .app ∧ o.tags r=some .app ∧
     o.spines c l=some (hl,ss.map EqStep.left) ∧
     o.spines c r=some (hr,ss.map EqStep.right) ∧ ss≠[] then
    let g←readCtx o c
    let f←o.values c hl
    let h←o.values c hr
    let he←take o p headRef (.E c hl hr F) (.eq g f h F)
    let result←eqWalk o p c g ⟨f,h,F,he.down⟩ ss
    let q←castPair o p c g result final
    if hq:q.ty=A then emit o (.C c l r A) (.eq g q.left q.right A) (hq ▸ q.proof)
    else none
  else none

structure EqBinder where
  child : Nat
  binderId : Nat
  leftDomain : Nat
  rightDomain : Nat
  rank : VLevel
  domainRef : Nat
  identity : Bool
  domainType : Nat

structure EqBody where
  left : Nat
  right : Nat
  carrier : VExpr
  ref : Nat

def openRight (o:Obs) (g:Context) (D:VExpr) (s:EqBinder) : Bool :=
  decide (s.binderId∉g.locals ∧ o.tags s.binderId=some .fvar ∧
    readCtx o s.child=some (extend g s.binderId D) ∧ o.values s.child s.binderId=some (.bvar 0))

/-- Native binder loop skips E when raw domain values are identical. This
still needs a prior independent typed domain witness; direct child edges
must not invent a native E call for this shortcut. -/
def domainProof (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (b:EqBinder)
    (A D:VExpr) : Option (PLift (o.env.IsDefEq o.U g.gamma A D (.sort b.rank))) := do
  if b.identity then
    if h:b.leftDomain=b.rightDomain ∧ A=D then
      let t←takeTyped o p b.domainRef c b.leftDomain b.domainType g A (.sort b.rank)
      return ⟨by rw [←h.2]; exact t.down⟩
    else none
  else
    take o p b.domainRef (.E c b.leftDomain b.rightDomain (.sort b.rank)) (.eq g A D (.sort b.rank))
/-- Both native sides walk the same binder chain. A shared runtime local
is typed with the RIGHT domain; declarative context conversion is essential
and comes from the previously audited Lean4Lean Ordered environment proof,
not uniqueness of typing. -/
def eqBinderWalk (o:Obs) (p:Array (Checked o)) (henv:o.env.Ordered) (leaf:EqBody) :
    (c:Nat)→(g:Context)→VExpr→VExpr→List EqBinder→Option (PairTyped o g)
  | c,g,t,s,[]=>
    do
      let h←take o p leaf.ref (.E c leaf.left leaf.right leaf.carrier) (.eq g t s leaf.carrier)
      return ⟨t,s,leaf.carrier,h.down⟩
  | c,g,t,s,b::bs=>do
    match t,s with
    | .lam A a,.lam D d=>
      let h←domainProof o p c g b A D
      if openRight o g D b then
        let r←eqBinderWalk o p henv leaf b.child (extend g b.binderId D) a d bs
        return ⟨.lam A r.left,.lam D r.right,.forallE A r.ty,SleanBinder.lamRight henv h.down r.proof⟩
      else none
    | .forallE A a,.forallE D d=>
      let h←domainProof o p c g b A D
      if openRight o g D b then
        let r←eqBinderWalk o p henv leaf b.child (extend g b.binderId D) a d bs
        match hr:r.ty with
        | .sort u=>return ⟨.forallE A r.left,.forallE D r.right,.sort (.imax b.rank u),
            SleanBinder.piRight henv h.down (hr ▸ r.proof)⟩
        | _=>none
      else none
    | _,_=>none

def cBinder (o:Obs) (p:Array (Checked o)) (henv:o.env.Ordered) (c l r:Nat)
    (A:VExpr) (ss:List EqBinder) (leaf:EqBody) (final:Option CastStep) : Option (Checked o) := do
  if ss≠[] then
    let g←readCtx o c
    let x←o.values c l
    let y←o.values c r
    let result←eqBinderWalk o p henv leaf c g x y ss
    let q←castPair o p c g result final
    if hq:q.ty=A then emit o (.C c l r A) (.eq g q.left q.right A) (hq ▸ q.proof)
    else none
  else none

/-- Proof irrelevance is never inferred from native is_prop alone.
Both terms and both proposition types are exactly typed. -/
def cProofIrrel (o:Obs) (p:Array (Checked o)) (c l r P Q pTy pRef lRef rRef eqRef:Nat)
    (A:VExpr) : Option (Checked o) := do
  let g←readCtx o c
  let x←o.values c l
  let y←o.values c r
  let a←o.values c P
  let b←o.values c Q
  let hp←take o p pRef (.T c P pTy) (.ty g a (.sort .zero))
  let hx←take o p lRef (.T c l P) (.ty g x a)
  let hy←take o p rRef (.T c r Q) (.ty g y b)
  let he←take o p eqRef (.E c P Q (.sort .zero)) (.eq g a b (.sort .zero))
  if h:A=a then
    emit o (.C c l r A) (.eq g x y A) (by rw [h]; exact .proofIrrel hp.down hx.down (.defeqDF (.symm he.down) hy.down))
  else none

#print axioms levelsEq_sound
#print axioms cQuick
#print axioms cSort
#print axioms cConst
#print axioms eqOne
#print axioms eqWalk
#print axioms cApp
#print axioms eqBinderWalk
#print axioms cBinder
#print axioms cProofIrrel
end ConversionFrames