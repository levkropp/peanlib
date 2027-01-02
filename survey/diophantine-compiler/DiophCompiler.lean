import PellPowerDiophPort

/- Reusable existential arithmetic-to-Diophantine compiler. The arithmetic
   graph closure theorems come from checked ordinary PA certificates.
   This is not a decision procedure, nor a compiler for unrestricted universal
   quantifiers or arbitrary complementation. -/
namespace Peanlib.DiophCompiler
open Peanlib.CloudDiophPolynomial
set_option genInjectivity false

inductive Expr (α:Type) where
  | var : α → Expr α
  | const : Nat → Expr α
  | add : Expr α → Expr α → Expr α
  | sub : Expr α → Expr α → Expr α
  | mul : Expr α → Expr α → Expr α
  | div : Expr α → Expr α → Expr α
  | mod : Expr α → Expr α → Expr α
  | pow : Expr α → Expr α → Expr α

def Expr.eval {α:Type} (e:Expr α) (v:α→Nat) : Nat :=
  match e with
  | .var i=>v i
  | .const k=>k
  | .add f g=>f.eval v+g.eval v
  | .sub f g=>f.eval v-g.eval v
  | .mul f g=>f.eval v*g.eval v
  | .div f g=>f.eval v/g.eval v
  | .mod f g=>f.eval v%g.eval v
  | .pow f g=>Nat.pow (f.eval v) (g.eval v)

theorem Expr.compile {α:Type} (e:Expr α) : Dioph.DiophFn e.eval := by
  induction e with
  | var i=>exact projection i
  | const k=>exact constant k
  | add f g df dg=>exact addDioph df dg
  | sub f g df dg=>exact subDioph df dg
  | mul f g df dg=>exact mulDioph df dg
  | div f g df dg=>exact quotientDioph df dg
  | mod f g df dg=>exact remainderDioph df dg
  | pow f g df dg=>exact powerDioph df dg

-- Explicitly preserve only the existential arithmetic fragment.
inductive Formula : Type → Type 1 where
  | eq {α:Type} : Expr α → Expr α → Formula α
  | ne {α:Type} : Expr α → Expr α → Formula α
  | le {α:Type} : Expr α → Expr α → Formula α
  | lt {α:Type} : Expr α → Expr α → Formula α
  | dvd {α:Type} : Expr α → Expr α → Formula α
  | modEq {α:Type} : Expr α → Expr α → Expr α → Formula α
  | conj {α:Type} : Formula α → Formula α → Formula α
  | disj {α:Type} : Formula α → Formula α → Formula α
  | ex {α:Type} : Formula (Option α) → Formula α

def Formula.eval {α:Type} (p:Formula α) (v:α→Nat) : Prop :=
  match p with
  | .eq f g=>f.eval v=g.eval v
  | .ne f g=>f.eval v≠g.eval v
  | .le f g=>f.eval v≤g.eval v
  | .lt f g=>f.eval v<g.eval v
  | .dvd f g=>f.eval v∣g.eval v
  | .modEq m f g=>Nat.ModEq (m.eval v) (f.eval v) (g.eval v)
  | .conj p q=>p.eval v∧q.eval v
  | .disj p q=>p.eval v∨q.eval v
  | .ex p=>∃ x:Nat,p.eval (Option.elim' x v)

private theorem evalCongr {α:Type} {p:(α→Nat)→Int} (hp:IsPoly p)
    (x y:α→Nat) (h:∀ i,x i=y i) : p x=p y := by
  induction hp with
  | proj i=>exact congrArg Int.ofNat (h i)
  | const k=>rfl
  | sub hf hg ihf ihg=>exact congrArg₂ Int.sub ihf ihg
  | mul hf hg ihf ihg=>exact congrArg₂ Int.mul ihf ihg
private theorem remapPolyProp {α β:Type} {p:(α→Nat)→Int}
    (hp:IsPoly p) (f:α→β) : IsPoly (fun w:β→Nat=>p (fun i=>w (f i))) := by
  induction hp with
  | proj i=>exact IsPoly.proj (f i)
  | const k=>exact IsPoly.const k
  | sub hf hg ihf ihg=>exact IsPoly.sub ihf ihg
  | mul hf hg ihf ihg=>exact IsPoly.mul ihf ihg

private theorem exOne {α:Type} {S:Set (Option α→Nat)} (d:Dioph S) :
    Dioph {v:α→Nat|∃ x:Nat,S (Option.elim' x v)} := by
  obtain ⟨β,p,hp⟩:=d
  let f:Option α⊕β→α⊕Option β :=
    Sum.elim (Option.elim' (Sum.inr none) Sum.inl) (Sum.inr ∘ some)
  let q:Poly (α⊕Option β):=⟨fun w=>p.1 (w ∘ f),remapPolyProp p.2 f⟩
  refine ⟨Option β,q,?_⟩
  intro v
  have eqv (t:Option β→Nat) :
      q.1 (Sum.elim v t)=p.1 (Sum.elim (Option.elim' (t none) v) (t ∘ some)) := by
    apply evalCongr p.2
    intro i
    cases i with
    | inl i=>cases i <;> rfl
    | inr i=>rfl
  constructor
  · intro ⟨x,hx⟩
    obtain ⟨t,ht⟩:=(hp (Option.elim' x v)).mp hx
    exact ⟨Option.elim' x t,(eqv (Option.elim' x t)).trans ht⟩
  · intro ⟨t,ht⟩
    exact ⟨t none,(hp _).mpr ⟨t ∘ some,(eqv t).symm.trans ht⟩⟩

theorem Formula.compile {α:Type} (p:Formula α) : Dioph {v:α→Nat|p.eval v} := by
  induction p with
  | eq f g=>exact eqDioph f.compile g.compile
  | ne f g=>exact neDioph f.compile g.compile
  | le f g=>exact leDioph f.compile g.compile
  | lt f g=>exact ltDioph f.compile g.compile
  | dvd f g=>exact dvdDioph f.compile g.compile
  | modEq m f g=>exact modEqDioph f.compile g.compile m.compile
  | conj p q dp dq=>exact intersection dp dq
  | disj p q dp dq=>exact union dp dq
  | ex p dp=>exact exOne dp

-- A pointwise equivalence transports an expression graph or predicate
-- without requiring equality of arbitrary function objects.
theorem Expr.compileAs {α:Type} (e:Expr α) (f:(α→Nat)→Nat)
    (h:∀ v,f v=e.eval v) : Dioph.DiophFn f := by
  obtain ⟨β,p,hp⟩:=e.compile
  refine ⟨β,p,?_⟩
  intro v
  change (f (v ∘ some)=v none) ↔ _
  rw [h]
  exact hp v

theorem Formula.compileAs {α:Type} (p:Formula α) (S:Set (α→Nat))
    (h:∀ v,p.eval v↔S v) : Dioph S := by
  obtain ⟨β,q,hq⟩:=p.compile
  exact ⟨β,q,fun v=>(h v).symm.trans (hq v)⟩

-- Four nonnegative Bézout-coefficient witnesses. This theorem states the
-- explicit existential graph only; it does not assert a gcd equivalence.
def bezoutWitnessFormula : Formula Bool :=
  .ex (.ex (.ex (.ex
    (.eq
      (.add (.mul (.var (some (some (some (some false))))) (.var (some (some (some none)))))
            (.mul (.var (some (some (some (some true))))) (.var (some (some none)))))
      (.add (.add (.mul (.var (some (some (some (some false))))) (.var (some none)))
                  (.mul (.var (some (some (some (some true))))) (.var none)))
            (.const 1))))))

theorem bezoutWitnessGraph :
    Dioph {v:Bool→Nat|∃ u w s t:Nat,v false*u+v true*w=v false*s+v true*t+1} :=
  Formula.compile bezoutWitnessFormula

-- Example: a positive divisor witness. This is an ordinary reusable
-- proof constructor, not a counted Mathlib theorem or a solution finder.
def positiveDivisorFormula (i j:Bool) : Formula Bool :=
  .ex (.conj (.lt (.const 0) (.var none))
    (.eq (.mul (.var (some i)) (.var none)) (.var (some j))))
theorem positiveDivisorGraph (i j:Bool) :
    Dioph {v:Bool→Nat|∃ q:Nat,0<q∧v i*q=v j} :=
  Formula.compile (positiveDivisorFormula i j)

#print axioms Expr.compile
#print axioms Formula.compile
#print axioms positiveDivisorGraph
#print axioms Expr.compileAs
#print axioms Formula.compileAs
#print axioms bezoutWitnessGraph
end Peanlib.DiophCompiler
