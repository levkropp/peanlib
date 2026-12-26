-- Self-contained FactorCountKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorCountKernel
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end FactorCountKernel



namespace FactorCountKernel
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end FactorCountKernel



namespace FactorCountKernel
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end FactorCountKernel



namespace FactorCountKernel

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end FactorCountKernel



namespace FactorCountKernel
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end FactorCountKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorCountKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorCountKernel.Term.var
  | "z" => some ``FactorCountKernel.Term.zero
  | "s" => some ``FactorCountKernel.Term.succ
  | "+" => some ``FactorCountKernel.Term.add
  | "*" => some ``FactorCountKernel.Term.mul
  | "bot" => some ``FactorCountKernel.Form.bot
  | "=" => some ``FactorCountKernel.Form.eq
  | "in" => some ``FactorCountKernel.Form.mem
  | "imp" => some ``FactorCountKernel.Form.imp
  | "all" => some ``FactorCountKernel.Form.allN
  | "allS" => some ``FactorCountKernel.Form.allS
  | "refl" => some ``FactorCountKernel.Law.refl
  | "inj" => some ``FactorCountKernel.Law.injective
  | "nz" => some ``FactorCountKernel.Law.nonzero
  | "add0" => some ``FactorCountKernel.Law.addZero
  | "addS" => some ``FactorCountKernel.Law.addSucc
  | "mul0" => some ``FactorCountKernel.Law.mulZero
  | "mulS" => some ``FactorCountKernel.Law.mulSucc
  | "?" => some ``FactorCountKernel.Proof.hole
  | "hyp" => some ``FactorCountKernel.Proof.hyp
  | "law" => some ``FactorCountKernel.Proof.law
  | "intro" => some ``FactorCountKernel.Proof.intro
  | "mp" => some ``FactorCountKernel.Proof.app
  | "dne" => some ``FactorCountKernel.Proof.dne
  | "gen" => some ``FactorCountKernel.Proof.genN
  | "genS" => some ``FactorCountKernel.Proof.genS
  | "spec" => some ``FactorCountKernel.Proof.specN
  | "specS" => some ``FactorCountKernel.Proof.specS
  | "subst" => some ``FactorCountKernel.Proof.subst
  | "ind" => some ``FactorCountKernel.Proof.ind
  | "comp" => some ``FactorCountKernel.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end FactorCountKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorCountKernel.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end FactorCountKernel.ReplayBlock


namespace FactorCountReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorCountKernel.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
imp 839 10
imp 680 840
imp 841 10
imp 842 10
imp 625 843
imp 844 10
imp 845 10
imp 614 846
imp 847 10
imp 848 10
imp 525 849
imp 850 10
imp 851 10
imp 507 852
imp 853 10
imp 854 10
imp 472 855
imp 856 10
imp 857 10
imp 435 858
imp 859 10
imp 860 10
imp 416 861
imp 862 10
imp 863 10
imp 391 864
imp 865 10
imp 866 10
imp 283 867
imp 868 10
imp 869 10
imp 81 870
imp 871 10"
noncomputable def certificate : FactorCountKernel.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
imp 2782 89
imp 2125 2783
imp 2784 89
imp 2785 89
imp 1951 2786
imp 2787 89
imp 2788 89
imp 1945 2789
imp 2790 89
imp 2791 89
imp 1463 2792
imp 2793 89
imp 2794 89
imp 1442 2795
imp 2796 89
imp 2797 89
imp 1200 2798
imp 2799 89
imp 2800 89
imp 1150 2801
imp 2802 89
imp 2803 89
imp 1131 2804
imp 2805 89
imp 2806 89
imp 1110 2807
imp 2808 89
imp 2809 89
imp 1013 2810
imp 2811 89
hyp
mp 746 2813 2813
mp 1013 2813 2813
mp 1110 2813 2813
mp 1131 2813 2813
mp 1150 2813 2813
mp 1200 2813 2813
mp 1442 2813 2813
mp 1463 2813 2813
mp 1945 2813 2813
mp 1951 2813 2813
mp 2125 2813 2813
mp 2782 2824 2813
intro 2825
mp 2785 2823 2826
intro 2827
mp 2788 2822 2828
intro 2829
mp 2791 2821 2830
intro 2831
mp 2794 2820 2832
intro 2833
mp 2797 2819 2834
intro 2835
mp 2800 2818 2836
intro 2837
mp 2803 2817 2838
intro 2839
mp 2806 2816 2840
intro 2841
mp 2809 2815 2842
intro 2843
mp 2812 2814 2844
intro 2845
intro 2846
imp 2673 89
= 25 142
imp 2849 89
all 2850
imp 2851 89
= 2518 5
imp 2853 89
all 2854
imp 2855 89
= 8 394
imp 2857 89
all 2858
imp 2859 89
= 142 1
imp 2860 2861
imp 2856 2862
spec 229 127 2813
spec 2863 5 2864
imp 2706 1777
all 2866
imp 2867 2503
imp 2503 2867
imp 2869 89
imp 2868 2870
imp 2751 2752
all 2872
= 846 549
imp 2874 89
all 2875
imp 2876 89
= 394 0
imp 2878 89
* 5 956
s 2880
+ 2881 1
= 2882 1976
imp 2883 89
all 2884
imp 2885 89
+ 1981 2880
= 142 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 355 2894
imp 2368 2895
all 2896
all 2897
imp 2898 2540
imp 2899 89
imp 2900 89
imp 1966 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 64 542
imp 2909 2910
all 2911
* 549 1
= 2913 5
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
= 184 903
imp 2919 89
all 2920
imp 2921 89
imp 2922 2895
all 2923
all 2924
s 720
* 2926 5
s 2927
= 695 2928
imp 2929 89
all 2930
imp 2931 89
* 1 2928
+ 2933 127
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2932 2939
imp 2940 89
imp 2941 89
imp 2925 2942
imp 2943 89
imp 2944 89
imp 1966 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 59 549
imp 2954 89
all 2955
imp 2956 89
imp 2953 2957
all 2958
= 2518 127
imp 2960 89
all 2961
imp 2962 89
imp 2959 2963
imp 2963 2959
imp 2965 89
imp 2964 2966
imp 2967 89
imp 2918 2968
imp 2912 2969
imp 2879 2970
imp 2877 2971
= 846 720
imp 2973 89
all 2974
imp 2975 89
= 542 0
imp 2977 89
v n13
* 5 2979
s 2980
+ 2981 1
= 2982 1976
imp 2983 89
all 2984
imp 2985 89
+ 1981 2980
= 142 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 355 2994
imp 2199 2995
all 2996
all 2997
imp 2998 2234
imp 2999 89
imp 3000 89
imp 1966 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
= 64 549
imp 3009 3010
all 3011
* 720 1
= 3013 5
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
= 184 949
imp 3019 89
all 3020
imp 3021 89
imp 3022 2995
all 3023
all 3024
s 896
* 3026 5
s 3027
= 695 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 127
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3041 89
imp 3025 3042
imp 3043 89
imp 3044 89
imp 1966 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
= 59 720
imp 3054 89
all 3055
imp 3056 89
imp 3053 3057
all 3058
= 2669 17
imp 3060 89
all 3061
imp 3062 89
imp 3059 3063
imp 3063 3059
imp 3065 89
imp 3064 3066
imp 3067 89
imp 3018 3068
imp 3012 3069
imp 2978 3070
imp 2976 3071
all 3072
= 846 896
imp 3074 89
all 3075
imp 3076 89
v n14
* 5 3078
s 3079
+ 3080 1
= 3081 1976
imp 3082 89
all 3083
imp 3084 89
+ 1981 3079
= 142 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 355 3093
imp 2199 3094
all 3095
all 3096
imp 3097 2234
imp 3098 89
imp 3099 89
imp 1966 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 2455
all 3109
* 896 1
= 3111 5
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
= 184 956
imp 3117 89
all 3118
imp 3119 89
imp 3120 3094
all 3121
all 3122
s 903
* 3124 5
s 3125
= 695 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 127
= 17 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 89
imp 3123 3140
imp 3141 89
imp 3142 89
imp 1966 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 527
all 3152
+ 549 1
= 3154 17
imp 3155 89
all 3156
imp 3157 89
imp 3153 3158
imp 3158 3153
imp 3160 89
imp 3159 3161
imp 3162 89
imp 3116 3163
imp 3110 3164
imp 1760 3165
imp 3077 3166
all 3167
all 3168
= 846 903
imp 3170 89
all 3171
imp 3172 89
v n15
* 5 3174
s 3175
+ 3176 1
= 3177 1976
imp 3178 89
all 3179
imp 3180 89
+ 1981 3175
= 142 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 355 3189
imp 2199 3190
all 3191
all 3192
imp 3193 2234
imp 3194 89
imp 3195 89
imp 1966 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 2455
all 3205
* 903 1
= 3207 5
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 2466 3190
all 3213
all 3214
imp 3215 2486
imp 3216 89
imp 3217 89
imp 1966 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 527
all 3227
imp 3228 2503
imp 2503 3228
imp 3230 89
imp 3229 3231
imp 3232 89
imp 3212 3233
imp 3206 3234
imp 1760 3235
imp 3173 3236
all 3237
all 3238
all 3239
spec 2516 394 2813
spec 3240 127 3241
spec 3169 142 3242
spec 3073 5 3243
spec 2972 1 3244
= 3154 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
= 7 549
imp 3251 89
all 3252
imp 3253 89
imp 3250 3254
spec 589 394 2813
spec 3255 51 3256
mp 2848 3257 2813
mp 2717 3245 3258
mp 2718 3259 2813
= 3154 51
imp 3261 89
all 3262
imp 3263 89
imp 3264 780
imp 2878 780
imp 2910 89
imp 2909 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2879 2918
imp 2877 3273
imp 3274 89
imp 3272 3275
imp 3276 89
imp 3277 89
imp 3266 3278
imp 3279 89
imp 3280 89
imp 3265 3281
imp 3282 89
imp 3283 2912
+ 720 1
= 3285 51
imp 3286 89
all 3287
imp 3288 89
imp 3289 781
imp 2977 781
imp 3010 89
imp 3009 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 2978 3018
imp 2976 3298
imp 3299 89
imp 3297 3300
imp 3301 89
imp 3302 89
imp 3291 3303
imp 3304 89
imp 3305 89
imp 3290 3306
imp 3307 89
imp 3308 3012
all 3309
+ 896 1
= 3311 51
imp 3312 89
all 3313
imp 3314 89
imp 3315 781
imp 3108 2589
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 1760 3116
imp 3077 3322
imp 3323 89
imp 3321 3324
imp 3325 89
imp 3326 89
imp 782 3327
imp 3328 89
imp 3329 89
imp 3316 3330
imp 3331 89
imp 3332 3110
all 3333
all 3334
spec 2619 394 2813
spec 3335 142 3336
spec 3310 5 3337
spec 3284 1 3338
mp 2774 3339 2813
mp 2873 3260 3340
imp 3283 3274
imp 3308 3299
all 3343
imp 3332 3323
all 3345
all 3346
spec 2624 394 2813
spec 3347 142 3348
spec 3344 5 3349
spec 3342 1 3350
mp 2774 3351 2813
mp 2717 3352 3258
mp 2718 3353 2813
mp 2763 3341 3354
mp 2868 2813 2813
intro 3356
intro 3357
mp 2871 3355 3358
intro 3359
dne 3360
imp 3264 2675
imp 2878 2675
imp 2953 3267
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 3275
imp 3369 89
imp 3370 89
imp 3363 3371
imp 3372 89
imp 3373 89
imp 3362 3374
imp 3375 89
imp 3376 2959
imp 3009 3057
all 3378
imp 3308 3379
all 3380
imp 3108 527
all 3382
imp 3332 3383
all 3384
all 3385
spec 2631 394 2813
spec 3386 142 3387
spec 3381 127 3388
spec 3377 17 3389
mp 2735 3390 2813
mp 2867 3361 3391
mp 2503 2865 3392
imp 2751 1777
all 3394
imp 3395 2852
imp 2852 3395
imp 3397 89
imp 3396 3398
imp 2706 2707
all 3400
imp 2953 2910
all 3402
imp 2909 2957
all 3404
= 128 394
imp 3406 89
all 3407
imp 3408 89
imp 3405 3409
imp 3409 3405
imp 3411 89
imp 3410 3412
imp 3413 89
imp 2918 3414
imp 3403 3415
imp 2879 3416
imp 2877 3417
imp 2466 2995
all 3419
all 3420
imp 3421 2486
imp 3422 89
imp 3423 89
imp 1966 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 3057
all 3433
imp 3434 2503
imp 2503 3434
imp 3436 89
imp 3435 3437
imp 3438 89
imp 3018 3439
imp 3012 3440
imp 2978 3441
imp 2976 3442
all 3443
imp 2922 3094
all 3445
all 3446
imp 3447 2942
imp 3448 89
imp 3449 89
imp 1966 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 527
all 3459
= 2518 17
imp 3461 89
all 3462
imp 3463 89
imp 3460 3464
imp 3464 3460
imp 3466 89
imp 3465 3467
imp 3468 89
imp 3116 3469
imp 3110 3470
imp 1760 3471
imp 3077 3472
all 3473
all 3474
spec 3240 5 3241
spec 3475 142 3476
spec 3444 127 3477
spec 3418 17 3478
mp 2717 3479 3258
mp 2718 3480 2813
imp 3376 3403
spec 3310 127 3337
spec 3482 17 3483
mp 2735 3484 2813
mp 3401 3481 3485
imp 3376 3274
spec 3344 127 3349
spec 3487 17 3488
mp 2735 3489 2813
mp 2717 3490 3258
mp 2718 3491 2813
mp 2724 3486 3492
mp 3396 2813 2813
intro 3494
intro 3495
mp 3399 3493 3496
intro 3497
dne 3498
imp 3283 3405
spec 3381 5 3388
spec 3500 1 3501
mp 2774 3502 2813
mp 3395 3499 3503
mp 2852 3393 3504
mp 767 2813 3505
intro 3506
imp 2751 2641
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 2647 2763
imp 2717 3513
imp 3514 89
imp 3512 3515
imp 3516 89
imp 3517 89
imp 2639 3518
imp 3519 89
imp 3520 89
imp 2736 3521
imp 3522 89
imp 2638 780
imp 2909 2641
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2647 2918
imp 2877 3530
imp 3531 89
imp 3529 3532
imp 3533 89
imp 3534 89
imp 3524 3535
imp 3536 89
imp 3537 89
imp 3265 3538
imp 3539 89
imp 3540 780
imp 3009 2641
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 2647 3018
imp 2976 3547
imp 3548 89
imp 3546 3549
imp 3550 89
imp 3551 89
imp 2639 3552
imp 3553 89
imp 3554 89
imp 3290 3555
imp 3556 89
imp 3557 781
all 3558
spec 2662 394 2813
spec 3559 5 3560
spec 3541 1 3561
imp 206 780
= 2552 5
imp 3564 89
imp 2909 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 2913 17
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 207 3575
imp 2877 3576
imp 3577 89
imp 3570 3578
imp 3579 89
imp 3580 89
imp 3563 3581
imp 3582 89
imp 3583 89
imp 3265 3584
imp 3585 89
subst 3586 142 0 2813 2813
mp 3523 3562 3587
refl 5
law 3589
subst 1399 5 0 3588 3590
imp 2638 1713
= 2246 0
imp 3593 89
imp 2706 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 2647 2724
imp 2717 3600
imp 3601 89
imp 3599 3602
imp 3603 89
imp 3604 89
imp 3592 3605
imp 3606 89
imp 3607 89
imp 2674 3608
imp 3609 89
imp 2638 2675
imp 2953 2641
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 3532
imp 3617 89
imp 3618 89
imp 3611 3619
imp 3620 89
imp 3621 89
imp 3362 3622
imp 3623 89
imp 3624 2675
spec 3559 127 3560
spec 3625 17 3626
imp 206 2675
* 1 142
= 3629 5
imp 3630 89
imp 2953 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 2913 142
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 207 3641
imp 2877 3642
imp 3643 89
imp 3636 3644
imp 3645 89
imp 3646 89
imp 3628 3647
imp 3648 89
imp 3649 89
imp 3362 3650
imp 3651 89
subst 3652 142 0 2813 2813
mp 3610 3627 3653
subst 2861 0 5 3591 3654
mp 767 2813 3655
intro 3656
mp 2718 3507 3657
intro 3658
dne 3659
mp 767 2813 3660
intro 3661
imp 3283 3265
imp 3308 3290
all 3664
imp 3332 3316
all 3666
all 3667
spec 2667 394 2813
spec 3668 142 3669
spec 3665 5 3670
spec 3663 1 3671
mp 2774 3672 2813
mp 2673 3673 2813
subst 1399 5 0 3674 3590
imp 3376 3362
spec 3665 127 3670
spec 3676 17 3677
mp 2735 3678 2813
mp 2673 3679 2813
subst 2861 0 5 3675 3680
mp 767 2813 3681
intro 3682
mp 2848 3662 3683
intro 3684
dne 3685
intro 3686
intro 3687
gen 3688
gen 3689
gen 3690
gen 3691
gen 3692
gen 3693
mp 2782 2847 3694
intro 3695
mp 2587 2813 2813
intro 3697
mp 2605 2813 2813
intro 3699
intro 3700
mp 2607 2813 3701
intro 3702
dne 3703
mp 2605 3698 3704
intro 3705
mp 2594 2813 2813
intro 3707
intro 3708
mp 2607 2813 3709
intro 3710
dne 3711
mp 2594 3706 3712
intro 3713
mp 2608 2813 2813
intro 3715
intro 3716
mp 2610 2813 3717
intro 3718
dne 3719
mp 2608 3714 3720
intro 3721
mp 782 2813 2813
intro 3723
intro 3724
mp 2610 2813 3725
intro 3726
dne 3727
mp 782 3722 3728
intro 3729
mp 2611 2813 2813
intro 3731
intro 3732
mp 2613 2813 3733
intro 3734
dne 3735
mp 2611 3730 3736
intro 3737
mp 2588 2813 2813
intro 3739
intro 3740
mp 2613 2813 3741
intro 3742
dne 3743
mp 2588 3738 3744
intro 3745
mp 2614 3746 2813
intro 3747
intro 3748
gen 3749
gen 3750
gen 3751
gen 3752
mp 2668 3696 3753
intro 3754
refl 0
law 3756
mp 2638 2813 3757
intro 3758
mp 2650 2813 2813
intro 3760
intro 3761
mp 2652 2813 3762
intro 3763
dne 3764
mp 2650 3759 3765
intro 3766
mp 2646 2813 2813
intro 3768
intro 3769
mp 2652 2813 3770
intro 3771
dne 3772
mp 2646 3767 3773
intro 3774
mp 2653 2813 2813
intro 3776
intro 3777
mp 2655 2813 3778
intro 3779
dne 3780
mp 2653 3775 3781
intro 3782
mp 2639 2813 2813
intro 3784
intro 3785
mp 2655 2813 3786
intro 3787
dne 3788
mp 2639 3783 3789
intro 3790
mp 2656 2813 2813
intro 3792
intro 3793
mp 2658 2813 3794
intro 3795
dne 3796
mp 2656 3791 3797
intro 3798
mp 2637 2813 2813
intro 3800
intro 3801
mp 2658 2813 3802
intro 3803
dne 3804
mp 2637 3799 3805
intro 3806
mp 2659 3807 2813
intro 3808
gen 3809
gen 3810
gen 3811
mp 2663 3755 3812
intro 3813
spec 525 5 2813
imp 2551 2553
imp 2735 3816
= 2552 542
imp 3818 89
imp 2953 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 2879 3575
imp 2877 3825
imp 3826 89
imp 3824 3827
imp 3828 89
imp 3829 89
imp 3363 3830
imp 3831 89
imp 3832 89
imp 3362 3833
imp 3834 89
imp 2706 2752
imp 3835 3836
all 3837
imp 3289 780
imp 2977 780
imp 2368 2995
all 3841
all 3842
imp 3843 2540
imp 3844 89
imp 3845 89
imp 1966 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
= 2552 549
imp 3855 89
imp 3854 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
= 3013 17
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 2978 3866
imp 2976 3867
imp 3868 89
imp 3861 3869
imp 3870 89
imp 3871 89
imp 3840 3872
imp 3873 89
imp 3874 89
imp 3839 3875
imp 3876 89
imp 2199 2895
all 3878
all 3879
imp 3880 2234
imp 3881 89
imp 3882 89
imp 1966 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 2910
imp 3877 3892
all 3893
all 3894
imp 3315 780
imp 2368 3094
all 3897
all 3898
imp 3899 2540
imp 3900 89
imp 3901 89
imp 1966 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 2554
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
= 3111 17
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 2560 3920
imp 3077 3921
imp 3922 89
imp 3915 3923
imp 3924 89
imp 3925 89
imp 2524 3926
imp 3927 89
imp 3928 89
imp 3896 3929
imp 3930 89
imp 3009 2455
imp 3931 3932
all 3933
all 3934
all 3935
spec 2582 142 2813
spec 3936 127 3937
spec 3895 17 3938
spec 3838 5 3939
spec 3817 1 3940
mp 2576 3941 2813
mp 2412 3942 2813
mp 2455 3815 3943
intro 3944
intro 3945
gen 3946
intro 3947
gen 3948
gen 3949
gen 3950
gen 3951
mp 2632 3814 3952
intro 3953
mp 2598 2813 2813
mp 1760 3955 2813
intro 3956
mp 2605 3957 3704
intro 3958
mp 2594 3959 3712
intro 3960
mp 2608 3961 3720
intro 3962
mp 782 3963 3728
intro 3964
mp 2611 3965 3736
intro 3966
mp 2588 3967 3744
intro 3968
mp 2614 3969 2813
intro 3970
intro 3971
intro 3972
gen 3973
gen 3974
gen 3975
gen 3976
mp 2625 3954 3977
intro 3978
intro 3943
gen 3980
intro 3981
gen 3982
gen 3983
gen 3984
gen 3985
mp 2620 3979 3986
intro 3987
= 1069 142
imp 2527 2387
imp 3990 89
imp 3991 89
imp 1966 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
= 592 2472
imp 4001 89
all 4002
imp 4003 89
+ 2477 142
= 17 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4004 4010
imp 4011 89
imp 4012 89
imp 2695 4013
imp 4014 89
imp 4015 89
imp 1966 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 2706 119
imp 4024 4025
= 592 2928
imp 4027 89
all 4028
imp 4029 89
+ 2933 142
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 89
imp 2925 4039
imp 4040 89
imp 4041 89
imp 1966 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 2953 119
imp 4050 4051
all 4052
imp 2998 2270
imp 4054 89
imp 4055 89
imp 1966 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3009 119
imp 4064 4065
all 4066
all 4067
spec 2286 394 2813
spec 4068 127 4069
spec 4053 1 4070
spec 4026 5 4071
mp 2551 4072 2813
mp 4000 4073 2813
subst 2707 1 5 4074 2813
intro 4075
mp 2553 2813 2813
intro 4077
intro 4078
mp 2555 2813 4079
intro 4080
dne 4081
mp 2553 4076 4082
intro 4083
mp 2551 2813 2813
intro 4085
intro 4086
mp 2555 2813 4087
intro 4088
dne 4089
mp 2551 4084 4090
intro 4091
mp 2556 4092 2813
mp 3989 2813 4093
intro 4094
gen 4095
mp 2558 2813 4096
intro 4097
dne 4098
intro 4099
mp 2567 2813 2813
intro 4101
intro 4102
mp 2569 2813 4103
intro 4104
dne 4105
mp 2567 4100 4106
intro 4107
mp 2559 2813 2813
intro 4109
intro 4110
mp 2569 2813 4111
intro 4112
dne 4113
mp 2559 4108 4114
intro 4115
mp 2570 2813 2813
intro 4117
intro 4118
mp 2572 2813 4119
intro 4120
dne 4121
mp 2570 4116 4122
intro 4123
mp 2524 2813 2813
intro 4125
intro 4126
mp 2572 2813 4127
intro 4128
dne 4129
mp 2524 4124 4130
intro 4131
mp 2573 2813 2813
intro 4133
intro 4134
mp 2575 2813 4135
intro 4136
dne 4137
mp 2573 4132 4138
intro 4139
mp 2523 2813 2813
intro 4141
intro 4142
mp 2575 2813 4143
intro 4144
dne 4145
mp 2523 4140 4146
intro 4147
mp 2576 4148 2813
intro 4149
intro 4150
gen 4151
gen 4152
gen 4153
gen 4154
gen 4155
mp 2583 3988 4156
intro 4157
imp 2454 89
all 4159
imp 713 2692
all 4161
all 4162
imp 4163 2066
imp 4164 89
imp 4165 89
imp 1966 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
spec 2124 142 2813
spec 4177 5 4178
imp 2922 2692
all 4180
all 4181
imp 4182 2942
imp 4183 89
imp 4184 89
imp 1966 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 713 2895
all 4196
all 4197
imp 4198 2066
imp 4199 89
imp 4200 89
imp 1966 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
spec 2124 394 2813
spec 4212 142 4213
* 17 549
* 4215 1
= 4216 394
imp 4217 89
all 4218
imp 4219 89
= 2913 127
imp 4221 89
all 4222
imp 4223 89
= 4216 929
imp 4225 89
all 4226
imp 4227 89
* 127 720
* 4229 1
= 4230 163
imp 4231 89
all 4232
imp 4233 89
imp 4234 3017
imp 1760 4235
* 161 1
= 4237 761
imp 4238 89
all 4239
imp 4240 89
imp 4241 944
imp 2560 4242
all 4243
spec 1764 5 2813
spec 4244 542 4245
spec 4236 17 4246
= 394 1
subst 1399 5 0 2813 3590
spec 49 17 2813
subst 3593 0 5 4249 4250
= 1 929
refl 1069
law 4253
subst 4252 1069 142 2813 4254
subst 4248 1069 0 4251 4255
mp 2675 2813 4256
intro 4257
mp 1340 4247 4258
= 4230 5
imp 4260 89
all 4261
imp 4262 89
subst 4263 142 1069 4255 2813
mp 4228 4259 4264
mp 4224 2813 4265
intro 4266
= 4216 5
imp 4268 89
all 4269
imp 4270 89
= 4230 17
imp 4272 89
all 4273
imp 4274 89
imp 944 4263
imp 4275 4276
* 142 896
* 4278 1
= 4279 17
imp 4280 89
all 4281
imp 4282 89
= 4279 5
imp 4284 89
all 4285
imp 4286 89
imp 944 4287
imp 4283 4288
all 4289
spec 1158 2126 2813
spec 4290 1 4291
spec 4277 142 4292
= 184 2926
imp 4294 89
all 4295
imp 4296 89
imp 4297 2692
all 4298
all 4299
s 4278
+ 4301 1
s 2078
* 4303 5
s 4304
= 4302 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 4278
= 17 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
imp 4318 89
imp 4300 4319
imp 4320 89
imp 4321 89
imp 1966 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
= 592 542
imp 4331 89
all 4332
imp 4333 89
+ 593 1
= 4335 549
imp 4336 89
all 4337
imp 4338 89
= 184 3026
imp 4340 89
all 4341
imp 4342 89
imp 4343 2895
all 4344
all 4345
* 394 903
s 4347
+ 4348 1
s 2470
* 4350 5
s 4351
= 4349 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 4347
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 89
imp 4346 4366
imp 4367 89
imp 4368 89
imp 1966 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 3022 2895
all 4378
all 4379
imp 4380 3042
imp 4381 89
imp 4382 89
imp 1966 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 4263
imp 4377 4392
imp 4339 4393
+ 2078 1
= 4395 720
imp 4396 89
all 4397
imp 4398 89
= 184 3124
imp 4400 89
all 4401
imp 4402 89
imp 4403 2995
all 4404
all 4405
s 2926
* 4407 5
s 4408
= 592 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 142
= 17 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
imp 4422 89
imp 4406 4423
imp 4424 89
imp 4425 89
imp 1966 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 3120 2995
all 4435
all 4436
imp 4437 3140
imp 4438 89
imp 4439 89
imp 1966 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 944
imp 4434 4449
imp 4399 4450
all 4451
+ 2470 1
= 4453 127
imp 4454 89
all 4455
imp 4456 89
s 949
= 184 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 3094
all 4463
all 4464
s 3026
* 4466 5
s 4467
= 592 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 142
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
imp 4481 89
imp 4465 4482
imp 4483 89
imp 4484 89
imp 1966 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 3108 944
imp 4493 4494
imp 4457 4495
all 4496
all 4497
imp 2368 3190
all 4499
all 4500
imp 4501 2387
imp 4502 89
imp 4503 89
imp 1966 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 3204 944
imp 4512 4513
imp 147 4514
all 4515
all 4516
all 4517
spec 2419 542 2813
spec 4518 313 4519
spec 4498 394 4520
spec 4452 2126 4521
spec 4394 1 4522
= 2669 142
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
spec 3255 127 3256
mp 4528 4529 2813
mp 4334 4523 4530
imp 2368 2692
all 4532
all 4533
imp 4534 2387
imp 4535 89
imp 4536 89
imp 1966 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 2466 2895
all 4546
all 4547
imp 4548 2486
imp 4549 89
imp 4550 89
imp 1966 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
* 127 903
s 4560
+ 4561 1
= 4562 4352
imp 4563 89
all 4564
imp 4565 89
+ 4357 4560
= 17 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4566 4572
imp 4573 89
imp 4574 89
imp 4346 4575
imp 4576 89
imp 4577 89
imp 1966 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4559 4586
imp 713 2995
all 4588
all 4589
imp 4590 2066
imp 4591 89
imp 4592 89
imp 1966 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 2082 2995
all 4602
all 4603
* 127 949
s 4605
+ 4606 1
= 4607 2091
imp 4608 89
all 4609
imp 4610 89
+ 2096 4605
= 17 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 4619 89
imp 4604 4620
imp 4621 89
imp 4622 89
imp 1966 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4601 4631
all 4632
spec 2119 542 2813
spec 4633 127 4634
spec 4587 5 4635
mp 4545 4636 2813
mp 4330 4531 4637
mp 4193 4638 2813
mp 4271 4293 4639
imp 4391 1777
spec 4641 1 2813
mp 4193 4642 2813
mp 398 4640 4643
mp 4220 4267 4644
intro 4645
imp 4559 2707
spec 4647 5 2813
mp 4545 4648 2813
mp 3989 4646 4649
mp 89 2813 4650
intro 4651
gen 4652
mp 4195 4214 4653
intro 4654
dne 4655
mp 89 2813 4656
intro 4657
gen 4658
mp 4160 4179 4659
intro 4660
dne 4661
intro 4662
dne 4663
intro 4664
mp 2504 2813 4665
imp 4534 2540
imp 4667 89
imp 4668 89
imp 1966 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
spec 4212 17 4213
= 70 394
imp 4681 89
all 4682
imp 4683 89
= 1620 17
imp 4685 89
all 4686
imp 4687 89
imp 944 2602
imp 4688 4689
all 4690
spec 1158 5 2813
spec 4691 1 4692
spec 1156 142 4693
imp 4182 4039
imp 4695 89
imp 4696 89
imp 1966 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 3154 394
imp 4706 89
all 4707
imp 4708 89
= 4335 3028
imp 4710 89
all 4711
imp 4712 89
+ 3033 394
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 4380 4722
imp 4723 89
imp 4724 89
imp 1966 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4559 1154
imp 4733 4734
imp 4709 4735
= 3285 542
imp 4737 89
all 4738
imp 4739 89
= 592 3126
imp 4741 89
all 4742
imp 4743 89
+ 3131 142
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 4437 4753
imp 4754 89
imp 4755 89
imp 1966 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 2922 2995
all 4765
all 4766
imp 4767 2942
imp 4768 89
imp 4769 89
imp 1966 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 944
imp 4764 4779
imp 4740 4780
all 4781
= 3311 127
imp 4783 89
all 4784
imp 4785 89
= 184 2979
imp 4787 89
all 4788
imp 4789 89
imp 4790 3094
all 4791
all 4792
* 4458 5
s 4794
= 592 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 142
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
imp 4793 4809
imp 4810 89
imp 4811 89
imp 1966 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 4494
imp 4786 4821
all 4822
all 4823
spec 4518 394 4519
spec 4824 127 4825
spec 4782 5 4826
spec 4736 1 4827
mp 4527 4828 2813
mp 4705 4829 2813
mp 4677 4830 2813
mp 944 4694 4831
spec 396 17 2813
spec 4647 1 2813
mp 4677 4834 2813
mp 2553 4833 4835
intro 4836
mp 398 4832 4837
mp 4684 2813 4838
intro 4839
gen 4840
mp 4679 4680 4841
intro 4842
dne 4843
intro 4844
gen 4845
intro 4846
mp 2505 4666 4847
intro 4848
intro 4849
intro 4850
intro 4851
intro 4852
gen 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 2517 4158 4858
intro 4859
spec 4212 1 4213
= 4335 2472
imp 4862 89
all 4863
imp 4864 89
+ 2477 394
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
imp 4873 89
imp 2695 4874
imp 4875 89
imp 4876 89
imp 1966 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
* 542 127
s 4886
+ 4887 1
= 4888 2472
imp 4889 89
all 4890
imp 4891 89
+ 2477 4886
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4892 4898
imp 4899 89
imp 4900 89
imp 2695 4901
imp 4902 89
imp 4903 89
imp 1966 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
* 549 142
s 4913
+ 4914 1
= 4915 2928
imp 4916 89
all 4917
imp 4918 89
+ 2933 4913
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 2925 4928
imp 4929 89
imp 4930 89
imp 1966 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
= 761 1
imp 2953 4940
imp 4939 4941
= 592 3028
imp 4943 89
all 4944
imp 4945 89
+ 3033 142
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
imp 4954 89
imp 3025 4955
imp 4956 89
imp 4957 89
imp 1966 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 3053 119
imp 4966 4967
all 4968
imp 3097 2270
imp 4970 89
imp 4971 89
imp 1966 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 3108 119
imp 4980 4981
all 4982
all 4983
spec 2286 542 2813
spec 4984 142 4985
spec 4969 268 4986
spec 4942 17 4987
imp 541 2895
all 4989
all 4990
* 313 5
s 4992
= 4915 4993
imp 4994 89
all 4995
imp 4996 89
* 1 4993
+ 4998 4913
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4997 5004
imp 5005 89
imp 5006 89
imp 4991 5007
imp 5008 89
imp 5009 89
imp 1966 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
+ 949 549
= 184 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 2895
all 5024
all 5025
* 549 127
s 5027
+ 5028 1
+ 896 394
s 5030
* 5031 5
s 5032
= 5029 5033
imp 5034 89
all 5035
imp 5036 89
* 1 5033
+ 5038 5027
= 17 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
imp 5046 89
imp 5026 5047
imp 5048 89
imp 5049 89
imp 1966 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 3891 5058
+ 956 542
= 184 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 2995
all 5065
all 5066
* 720 127
s 5068
+ 5069 1
+ 903 142
s 5071
* 5072 5
s 5073
= 5070 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 5068
= 17 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
imp 5087 89
imp 5067 5088
imp 5089 89
imp 5090 89
imp 1966 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 4601 5099
all 5100
= 4395 2928
imp 5102 89
all 5103
imp 5104 89
+ 2933 542
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5105 5111
imp 5112 89
imp 5113 89
imp 4182 5114
imp 5115 89
imp 5116 89
imp 1966 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 713 3094
all 5126
all 5127
imp 5128 2066
imp 5129 89
imp 5130 89
imp 1966 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
+ 2979 542
= 184 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 3094
all 5145
all 5146
+ 949 142
s 5148
* 5149 5
s 5150
= 2328 5151
imp 5152 89
all 5153
imp 5154 89
* 1 5151
+ 5156 2326
= 17 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
imp 5164 89
imp 5147 5165
imp 5166 89
imp 5167 89
imp 1966 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5139 5176
all 5177
all 5178
imp 4391 5179
imp 713 3190
all 5181
all 5182
imp 5183 2066
imp 5184 89
imp 5185 89
imp 1966 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 2322 3190
all 5195
all 5196
imp 5197 2346
imp 5198 89
imp 5199 89
imp 1966 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5194 5208
all 5209
all 5210
imp 4601 5211
all 5212
spec 2363 542 2813
spec 5213 394 5214
spec 5180 127 5215
mp 5125 5216 2813
spec 5101 5 5217
spec 5059 1 5218
mp 4174 5219 2813
subst 5018 505 142 2813 5220
mp 4912 4988 5221
mp 4885 5222 2813
= 268 268
= 1620 761
imp 5225 89
spec 5226 1 2813
refl 268
law 5228
mp 5224 5227 5229
intro 5230
subst 2461 268 17 5223 5231
mp 1645 2813 5232
intro 5233
gen 5234
mp 4176 4861 5235
intro 5236
dne 5237
mp 272 2813 5238
intro 5239
gen 5240
mp 146 2813 5241
intro 5242
dne 5243
intro 5244
intro 5245
intro 5246
gen 5247
gen 5248
gen 5249
gen 5250
gen 5251
mp 2420 4860 5252
intro 5253
imp 2082 2303
all 5255
all 5256
imp 5257 2184
imp 5258 89
imp 5259 89
imp 1966 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 720 2078
= 184 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 2303
all 5274
all 5275
+ 542 591
s 5277
* 5278 5
s 5279
= 2328 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 2326
= 17 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 5293 89
imp 5276 5294
imp 5295 89
imp 5296 89
imp 1966 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5268 5305
all 5306
imp 2359 5307
all 5308
imp 1970 2215
all 5310
all 5311
imp 5312 2157
imp 5313 89
imp 5314 89
imp 1966 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
+ 549 0
= 184 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 2215
all 5329
all 5330
s 751
+ 5332 1
+ 394 0
s 5334
* 5335 5
s 5336
= 5333 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 751
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 89
imp 5331 5351
imp 5352 89
imp 5353 89
imp 1966 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5323 5362
all 5363
ind 2359
+ 720 0
= 184 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 2303
all 5371
all 5372
+ 542 0
s 5374
* 5375 5
s 5376
= 695 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 127
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
imp 5373 5391
imp 5392 89
imp 5393 89
imp 1966 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
= 1 69
imp 1970 2303
all 5404
all 5405
imp 5406 2157
imp 5407 89
imp 5408 89
imp 1966 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 1203
spec 2170 127 2813
spec 5418 1 5419
mp 5323 5420 2813
refl 1
law 5422
subst 1205 1 51 5421 5423
spec 53 5 2813
subst 1424 51 1 5424 5425
refl 59
law 5427
subst 5403 59 5 5426 5428
imp 541 2303
all 5430
all 5431
= 4335 4993
imp 5433 89
all 5434
imp 5435 89
+ 4998 394
= 17 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
imp 5444 89
imp 5432 5445
imp 5446 89
imp 5447 89
imp 1966 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 17 0
+ 127 0
= 1 5458
add0 17
law 5460
refl 5457
law 5462
subst 5459 5457 17 5461 5463
subst 5456 17 5457 5464 2813
subst 5402 5 59 5429 5465
intro 5466
gen 5467
mp 5364 5365 5468
* 1 394
= 5 5470
imp 5471 89
imp 2454 5472
imp 5473 89
imp 5474 89
all 5475
= 184 2470
imp 5477 89
all 5478
imp 5479 89
imp 5480 2440
all 5481
all 5482
* 948 5
s 5484
= 695 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 127
= 17 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
imp 5498 89
imp 5483 5499
imp 5500 89
imp 5501 89
imp 1966 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
* 1 542
= 5 5511
imp 5512 89
imp 4677 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5510 5518
imp 2082 2692
all 5520
all 5521
imp 5522 2184
imp 5523 89
imp 5524 89
imp 1966 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 1 549
= 5 5534
imp 5535 89
imp 3891 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5533 5541
all 5542
spec 2256 142 2813
spec 5543 5 5544
spec 5519 1 5545
mp 5268 5546 2813
+ 896 2470
= 184 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 2440
all 5553
all 5554
* 542 142
s 5556
+ 5557 1
+ 549 593
s 5559
* 5560 5
s 5561
= 5558 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 5556
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 89
imp 5555 5576
imp 5577 89
imp 5578 89
imp 1966 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
+ 903 2926
= 184 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 2692
all 5593
all 5594
s 5269
* 5596 5
s 5597
= 695 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 127
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
imp 5611 89
imp 5595 5612
imp 5613 89
imp 5614 89
imp 1966 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
* 268 394
* 761 542
= 5625 1
* 127 5470
* 142 2126
= 5628 1620
subst 1399 5 5470 2813 3590
refl 5627
law 5631
subst 5629 5470 5 5630 5632
* 1 2086
= 1 5628
= 5628 1
* 2246 394
* 5 142
* 5638 1
* 5 1620
= 5639 5640
spec 86 1 2813
spec 85 127 5642
spec 5641 394 5643
= 5625 5511
= 1620 3629
spec 66 127 2813
spec 5646 1 5647
refl 5624
law 5649
subst 5645 268 2246 5648 5650
= 1 5625
* 761 1
* 142 59
= 5653 5654
* 1586 1
* 394 59
= 5656 5657
all 5658
spec 86 127 2813
spec 5659 1 5660
spec 5655 394 5661
subst 5652 5624 5627 5662 5650
subst 5636 5624 5637 5651 5663
subst 5636 5637 5634 5644 5664
subst 5635 5627 5634 5665 5632
subst 5626 5637 5634 5644 5651
subst 5626 5634 5627 5666 5667
subst 5626 5627 163 5633 5668
imp 541 2692
all 5670
all 5671
* 4913 896
s 5673
+ 5674 1
= 5675 4993
imp 5676 89
all 5677
imp 5678 89
+ 4998 5673
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
imp 5672 5688
imp 5689 89
imp 5690 89
imp 1966 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
s 148
+ 142 183
+ 394 127
s 5702
= 5703 1
+ 17 142
+ 51 5705
+ 394 313
= 1 5707
= 5707 1
+ 51 17
+ 142 5710
+ 51 127
+ 394 5712
= 5713 1
+ 51 148
+ 51 5702
= 5716 246
+ 1 394
= 2518 5718
spec 15 142 2813
spec 5719 17 5720
refl 5715
law 5722
subst 5717 148 5705 5721 5723
+ 394 246
+ 51 2518
= 5725 5726
+ 542 8
+ 5 2669
= 5728 5729
all 5730
spec 34 142 2813
spec 5731 51 5732
spec 5727 17 5733
subst 5714 5715 5706 5724 5734
= 5707 2518
= 313 1
+ 17 51
+ 1 127
= 128 5739
spec 15 17 2813
spec 5740 51 5741
+ 127 51
= 1 5743
= 5743 1
s 5457
s 5458
= 5747 208
refl 5746
law 5749
subst 5748 5457 17 5461 5750
addS 17 0
law 5752
subst 5745 5746 183 5751 5753
refl 5738
law 5755
subst 5744 5738 183 5754 5756
subst 5737 5738 5710 5742 5757
refl 5701
law 5759
subst 5736 183 5710 5758 5760
subst 5709 5711 5706 5735 5761
subst 5708 5701 5706 5762 5760
+ 5705 51
+ 127 394
+ 5765 51
= 5766 1
+ 51 142
+ 17 5768
+ 127 246
+ 51 128
= 5770 5771
+ 142 8
+ 5 143
= 5773 5774
all 5775
spec 34 17 2813
spec 5776 51 5777
spec 5772 142 5778
+ 142 51
+ 17 5780
+ 394 51
+ 127 5782
= 5783 128
spec 5719 51 5720
refl 5781
law 5786
subst 5784 5780 5768 5785 5787
+ 5765 1
+ 127 2518
= 5789 5790
+ 142 5
+ 5792 1
= 5793 5773
all 5794
spec 23 17 2813
spec 5795 142 5796
spec 5791 51 5797
subst 5767 5781 5769 5788 5798
subst 5767 5769 5706 5779 5799
s 5705
= 1 5766
+ 5705 0
s 5803
+ 5765 0
s 5805
= 5806 208
add0 5705
law 5808
refl 5804
law 5810
subst 5807 5803 5705 5809 5811
addS 5705 0
law 5813
subst 5767 5804 5801 5812 5814
refl 5764
law 5816
subst 5802 5764 5801 5815 5817
= 5703 208
refl 5700
law 5820
subst 5819 148 5705 5721 5821
subst 5704 5801 5764 5818 5822
subst 5704 5764 5706 5800 5823
subst 5704 5706 5701 5763 5824
+ 896 549
= 184 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 2440
all 5831
all 5832
+ 549 394
s 5834
* 5835 5
s 5836
= 4888 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 4886
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5850 89
imp 5833 5851
imp 5852 89
imp 5853 89
imp 1966 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
+ 903 720
= 184 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 2692
all 5868
all 5869
s 2318
* 5871 5
s 5872
= 695 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 127
= 17 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5886 89
imp 5870 5887
imp 5888 89
imp 5889 89
imp 1966 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
s 5863
= 184 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 2692
all 5904
all 5905
* 127 896
s 5907
+ 5908 1
s 5871
* 5910 5
s 5911
= 5909 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 5907
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5906 5926
imp 5927 89
imp 5928 89
imp 1966 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5898 5937
imp 2082 2895
all 5939
all 5940
= 4562 2091
imp 5942 89
all 5943
imp 5944 89
+ 2096 4560
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
imp 5953 89
imp 5941 5954
imp 5955 89
imp 5956 89
imp 1966 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 4209 5965
all 5966
spec 2119 394 2813
spec 5967 148 5968
spec 5938 268 5969
= 5029 5873
imp 5971 89
all 5972
imp 5973 89
+ 5878 5027
= 17 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5974 5980
imp 5981 89
imp 5982 89
imp 5870 5983
imp 5984 89
imp 5985 89
imp 1966 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 4677 5994
spec 5995 1 2813
mp 2454 5996 2813
mp 5862 5970 5997
subst 5699 5700 5701 5825 5998
subst 5623 5624 163 5669 5999
intro 6000
mp 5471 2813 2813
intro 6002
intro 6003
mp 5473 2813 6004
intro 6005
dne 6006
mp 5471 6001 6007
intro 6008
mp 2454 2813 2813
intro 6010
intro 6011
mp 5473 2813 6012
intro 6013
dne 6014
mp 2454 6009 6015
intro 6016
mp 5474 6017 2813
mp 5587 2813 6018
intro 6019
gen 6020
mp 5476 5547 6021
intro 6022
dne 6023
intro 6024
gen 6025
intro 6026
gen 6027
mp 5309 5469 6028
intro 6029
gen 6030
gen 6031
gen 6032
mp 2364 5254 6033
intro 6034
imp 5480 2215
all 6036
all 6037
= 592 5485
imp 6039 89
all 6040
imp 6041 89
+ 5490 142
= 17 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 6050 89
imp 6038 6051
imp 6052 89
imp 6053 89
imp 1966 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6038 5499
imp 6063 89
imp 6064 89
imp 1966 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 119
imp 6062 6074
all 6075
all 6076
imp 2285 6077
all 6078
imp 1970 2062
all 6080
all 6081
= 592 1953
imp 6083 89
all 6084
imp 6085 89
+ 1958 142
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6094 89
imp 6082 6095
imp 6096 89
imp 6097 89
imp 1966 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6082 2157
imp 6107 89
imp 6108 89
imp 1966 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 119
imp 6106 6118
all 6119
all 6120
ind 2285
imp 5323 1203
spec 2170 17 2813
spec 6123 1 6124
mp 6117 6125 2813
subst 1205 1 51 6126 5423
spec 6123 5 6124
mp 6106 6128 2813
subst 768 51 1 6127 6129
intro 6130
intro 6131
gen 6132
gen 6133
mp 6121 6122 6134
imp 2371 2540
imp 6136 89
imp 6137 89
imp 1966 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
= 17 3629
imp 6147 89
imp 6146 6148
imp 6149 89
imp 6150 89
all 6151
imp 4297 2303
all 6153
all 6154
= 695 4305
imp 6156 89
all 6157
imp 6158 89
+ 4310 127
= 17 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
imp 6167 89
imp 6155 6168
imp 6169 89
imp 6170 89
imp 1966 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 2497 5472
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6179 6184
imp 2082 2440
all 6186
all 6187
imp 6188 2184
imp 6189 89
imp 6190 89
imp 1966 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 2751 5513
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6199 6204
all 6205
spec 2256 127 2813
spec 6206 17 6207
spec 6185 5 6208
mp 6062 6209 2813
= 17 5470
imp 6211 89
imp 2497 6212
imp 6213 89
imp 6214 89
all 6215
= 592 4305
imp 6217 89
all 6218
imp 6219 89
+ 4310 142
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 89
imp 6155 6229
imp 6230 89
imp 6231 89
imp 1966 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 4343 2440
all 6241
all 6242
= 695 4352
imp 6244 89
all 6245
imp 6246 89
+ 4357 127
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 89
imp 6243 6256
imp 6257 89
imp 6258 89
imp 1966 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 4193 5513
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6267 6272
spec 5543 127 5544
spec 6273 5 6274
mp 6240 6275 2813
= 127 17
* 17 542
= 6278 1
mp 6211 2813 2813
intro 6280
intro 6281
mp 6213 2813 6282
intro 6283
dne 6284
refl 17
law 6286
subst 1501 17 5470 6285 6287
= 6278 5511
imp 2469 4013
imp 6290 89
imp 6291 89
imp 1966 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
= 4335 2928
imp 6301 89
all 6302
imp 6303 89
+ 2933 394
= 17 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6304 6310
imp 6311 89
imp 6312 89
imp 4182 6313
imp 6314 89
imp 6315 89
imp 1966 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 4193 768
imp 6324 6325
imp 4380 4955
imp 6327 89
imp 6328 89
imp 1966 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 4391 119
imp 6337 6338
all 6339
spec 6340 5 2813
spec 6326 1 6341
= 127 1971
imp 6343 89
imp 6300 6344
mp 6300 2813 2813
intro 6346
intro 6347
mp 6345 2813 6348
intro 6349
dne 6350
mp 6300 6342 6351
mp 2497 2813 2813
intro 6353
intro 6354
mp 6213 2813 6355
intro 6356
dne 6357
mp 2497 6352 6358
refl 1971
law 6360
subst 6289 5 1 6359 6361
subst 6279 5470 17 6288 6362
mp 6343 2813 2813
intro 6364
intro 6365
mp 6345 2813 6366
intro 6367
dne 6368
subst 2861 1971 17 6363 6369
mp 6277 2813 6370
intro 6371
gen 6372
mp 6216 6276 6373
intro 6374
dne 6375
mp 37 2813 6376
intro 6377
gen 6378
mp 6152 6210 6379
intro 6380
dne 6381
intro 6382
intro 6383
gen 6384
gen 6385
intro 6386
gen 6387
mp 6079 6135 6388
gen 6389
mp 2287 6035 6390
intro 6391
imp 6152 89
= 127 5470
imp 6394 89
imp 2497 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
* 593 17
s 6401
= 7 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 5
= 127 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
imp 6415 89
all 6416
= 394 348
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 337 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
all 6427
spec 365 5 2813
spec 6428 1 6429
spec 363 127 6430
= 142 5511
imp 6432 89
imp 4193 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
spec 6436 1 2813
= 142 1959
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 1957 6444
imp 6445 89
= 542 348
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 337 6451
imp 6452 89
= 542 2295
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 2294 6458
imp 6459 89
imp 6453 6460
imp 2368 6461
all 6462
all 6463
= 184 2373
imp 6465 89
all 6466
imp 6467 89
+ 2378 17
= 142 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 6464 6477
imp 6478 89
imp 6479 89
imp 6446 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
spec 2495 17 2813
* 51 17
s 6487
= 846 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 51
= 127 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
* 1974 142
s 6502
= 2202 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 2200
= 394 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 2036 6516
imp 2199 6517
all 6518
all 6519
imp 6520 6416
imp 6521 89
imp 6522 89
imp 6501 6523
imp 6524 89
spec 6483 5 2813
mp 6501 2813 2813
= 695 2926
imp 6528 89
all 6529
imp 6530 89
= 7 414
imp 6532 89
all 6533
imp 6534 89
* 1 414
+ 6536 5
= 542 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
* 1072 394
s 6545
= 2290 6546
imp 6547 89
all 6548
imp 6549 89
* 1 6546
+ 6551 2288
= 542 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
imp 6544 6559
imp 6531 6560
* 1974 542
s 6562
= 2427 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 2425
= 549 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 558 6576
imp 4343 6577
all 6578
spec 6579 5 2813
spec 6561 1 6580
= 3154 2470
imp 6582 89
all 6583
imp 6584 89
= 695 720
imp 6586 89
all 6587
imp 6588 89
= 3285 5
imp 6590 89
all 6591
imp 6592 89
= 695 5
imp 6594 89
all 6595
imp 6596 89
imp 6593 6597
imp 6589 6598
= 592 17
imp 6600 89
all 6601
imp 6602 89
= 592 5
imp 6604 89
all 6605
imp 6606 89
imp 123 6607
imp 6603 6608
all 6609
spec 140 6 2813
spec 6610 542 6611
spec 6599 2078 6612
mp 2199 6613 2813
spec 117 542 2813
mp 6585 6614 6615
mp 5480 6581 6616
mp 2036 6617 2813
intro 6618
intro 6619
gen 6620
gen 6621
mp 6520 2813 6622
mp 6415 6623 2813
intro 6624
mp 6522 6527 6625
intro 6626
mp 6525 6526 6627
intro 6628
mp 6485 6486 6629
intro 6630
mp 2497 2813 6631
* 948 17
s 6633
= 2128 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 2126
= 127 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 592 6634
imp 6648 89
all 6649
imp 6650 89
+ 6639 142
= 127 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6651 6657
imp 6658 89
* 4303 127
s 6660
= 4335 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 394
= 142 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
= 7 6661
imp 6675 89
all 6676
imp 6677 89
+ 6666 5
= 142 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6678 6684
imp 6685 89
imp 6686 2861
imp 6674 6687
* 4350 142
s 6689
= 184 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 17
= 394 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 7 6690
imp 6704 89
all 6705
imp 6706 89
+ 6695 5
= 394 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 119
imp 6703 6716
all 6717
= 184 414
imp 6719 89
all 6720
imp 6721 89
+ 6536 17
= 542 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6722 6728
imp 6729 89
imp 6544 119
imp 6730 6731
all 6732
all 6733
= 549 492
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 490 6739
imp 6740 89
= 549 647
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 646 6746
imp 6747 89
imp 6748 119
imp 6741 6749
all 6750
all 6751
all 6752
spec 660 17 2813
spec 6753 5 6754
spec 6734 591 6755
spec 6718 127 6756
spec 6688 5470 6757
mp 6659 6758 2813
= 4335 593
imp 6760 89
all 6761
imp 6762 89
= 4395 2078
imp 6764 89
all 6765
imp 6766 89
* 2078 127
s 6768
= 7 6769
imp 6770 89
all 6771
imp 6772 89
* 1 6769
+ 6774 5
= 142 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6773 6780
imp 6781 89
= 2049 6661
imp 6783 89
all 6784
imp 6785 89
+ 6666 2047
= 142 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6786 6792
imp 6793 89
imp 6782 6794
imp 6767 6795
imp 5480 6517
all 6797
spec 6798 142 2813
spec 6796 1 6799
spec 107 591 2813
mp 6763 6800 6801
mp 6415 6802 2813
mp 6647 6759 6803
mp 6394 6632 6804
intro 6805
mp 6397 6439 6806
intro 6807
mp 6438 2813 6808
intro 6809
gen 6810
mp 6417 6431 6811
intro 6812
dne 6813
intro 6814
mp 2183 2813 2813
intro 6816
intro 6817
mp 2185 2813 6818
intro 6819
dne 6820
mp 2183 6815 6821
intro 6822
mp 2085 2813 2813
intro 6824
intro 6825
mp 2185 2813 6826
intro 6827
dne 6828
mp 2085 6823 6829
intro 6830
mp 2186 2813 2813
intro 6832
intro 6833
mp 2188 2813 6834
intro 6835
dne 6836
mp 2186 6831 6837
intro 6838
mp 1966 2813 2813
intro 6840
intro 6841
mp 2188 2813 6842
intro 6843
dne 6844
mp 1966 6839 6845
intro 6846
mp 2189 6847 2813
mp 6400 2813 6848
intro 6849
gen 6850
mp 2191 2813 6851
intro 6852
dne 6853
mp 6393 2813 6854
intro 6855
gen 6856
mp 2194 2813 6857
intro 6858
dne 6859
intro 6860
gen 6861
gen 6862
gen 6863
mp 2257 6392 6864
intro 6865
= 17 51
= 592 6488
imp 6868 89
all 6869
imp 6870 89
+ 6493 142
= 127 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6871 6877
imp 6878 89
= 7 6488
imp 6880 89
all 6881
imp 6882 89
+ 6493 5
= 127 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
= 127 1
imp 6891 6892
imp 6879 6893
* 51 127
s 6895
= 184 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 17
= 142 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
= 7 6896
imp 6910 89
all 6911
imp 6912 89
+ 6901 5
= 142 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6913 6919
imp 6920 89
imp 6921 119
imp 6909 6922
all 6923
= 542 492
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 490 6929
imp 6930 89
= 542 647
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 646 6936
imp 6937 89
imp 6938 119
imp 6931 6939
all 6940
all 6941
all 6942
spec 660 5 2813
spec 6943 1 6944
spec 658 0 6945
spec 6924 17 6946
spec 6894 51 6947
mp 2156 6948 2813
mp 1966 6949 2813
intro 6950
mp 2156 2813 2813
intro 6952
intro 6953
mp 2158 2813 6954
intro 6955
dne 6956
mp 2156 6951 6957
intro 6958
mp 2144 2813 2813
intro 6960
intro 6961
mp 2158 2813 6962
intro 6963
dne 6964
mp 2144 6959 6965
intro 6966
mp 2159 2813 2813
intro 6968
intro 6969
mp 2161 2813 6970
intro 6971
dne 6972
mp 2159 6967 6973
intro 6974
mp 2161 2813 6842
intro 6976
dne 6977
mp 1966 6975 6978
intro 6979
mp 2162 6980 2813
mp 6867 2813 6981
intro 6982
gen 6983
mp 2164 2813 6984
intro 6985
dne 6986
mp 1201 2813 6987
intro 6988
gen 6989
mp 2167 2813 6990
intro 6991
dne 6992
intro 6993
gen 6994
gen 6995
mp 2171 6866 6996
intro 6997
imp 2195 89
all 6999
imp 7000 89
imp 2123 7001
all 7002
imp 2168 89
all 7004
imp 7005 89
ind 2123
spec 7004 51 2813
spec 2005 1 2813
mp 2005 7008 7009
intro 7010
mp 7006 7007 7011
imp 6073 89
all 7013
imp 7014 89
spec 7013 2552 2813
* 127 542
s 7017
+ 7018 1
= 7019 5485
imp 7020 89
all 7021
imp 7022 89
+ 5490 7017
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
imp 6038 7032
imp 7033 89
imp 7034 89
imp 1966 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 2245 7043
* 127 549
s 7045
+ 7046 1
= 7047 2091
imp 7048 89
all 7049
imp 7050 89
+ 2096 7045
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7051 7057
imp 7058 89
imp 7059 89
imp 5257 7060
imp 7061 89
imp 7062 89
imp 1966 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 2317 7071
all 7072
spec 2119 17 2813
spec 7073 5 7074
spec 7044 1 7075
mp 2077 7076 2813
mp 2116 7016 7077
intro 7078
mp 7015 2813 7079
intro 7080
gen 7081
mp 2122 2813 7082
intro 7083
dne 7084
intro 7085
gen 7086
mp 7003 7012 7087
gen 7088
mp 2125 6998 7089
intro 7090
* 142 542
s 7092
+ 7093 1
= 7094 5485
imp 7095 89
all 7096
imp 7097 89
+ 5490 7092
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 89
imp 6038 7107
imp 7108 89
imp 7109 89
imp 1966 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
* 394 549
s 7119
+ 7120 1
= 7121 4305
imp 7122 89
all 7123
imp 7124 89
+ 4310 7119
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 6155 7134
imp 7135 89
imp 7136 89
imp 1966 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 1041 355
imp 4297 7146
all 7147
all 7148
imp 7149 89
imp 7133 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 558 355
imp 4343 7158
all 7159
all 7160
imp 7161 89
imp 6255 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
= 896 722
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 719 7175
imp 7176 89
imp 7177 355
imp 713 7178
all 7179
all 7180
imp 7181 89
imp 709 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
all 7190
all 7191
spec 745 5 2813
spec 7192 1 7193
spec 743 313 7194
spec 7170 945 7195
* 542 720
s 7197
+ 7198 1
= 7199 4352
imp 7200 89
all 7201
imp 7202 89
+ 4357 7197
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 6243 7212
imp 7213 89
imp 7214 89
imp 1966 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 4403 2692
all 7224
all 7225
* 549 896
s 7227
+ 7228 1
= 7229 4409
imp 7230 89
all 7231
imp 7232 89
+ 4414 7227
= 17 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7233 7239
imp 7240 89
imp 7241 89
imp 7226 7242
imp 7243 89
imp 7244 89
imp 1966 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
= 127 1959
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 1957 7258
imp 7259 89
= 394 2432
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 2431 7265
imp 7266 89
imp 6424 7267
imp 4343 7268
all 7269
all 7270
= 127 7204
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7203 7276
imp 7277 89
imp 7278 89
imp 7271 7279
imp 7280 89
imp 7281 89
imp 7260 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
spec 7251 5 2813
spec 7285 1 2813
= 846 6896
imp 7290 89
all 7291
imp 7292 89
+ 6901 51
= 142 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
= 246 2078
imp 7302 89
all 7303
imp 7304 89
= 246 2470
imp 7306 89
all 7307
imp 7308 89
= 7 863
imp 7310 89
all 7311
imp 7312 89
+ 868 5
= 394 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 6891
imp 7309 7322
spec 7148 0 2813
spec 7323 51 7324
spec 250 394 2813
mp 7305 7325 7326
mp 7301 7327 2813
mp 1966 2813 7328
= 5 549
imp 7330 89
* 1974 394
s 7332
= 2290 7333
imp 7334 89
all 7335
imp 7336 89
* 1 7333
+ 7338 2288
= 542 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7337 7344
imp 7345 89
+ 1974 1
= 7347 2926
imp 7348 89
all 7349
imp 7350 89
= 1273 3026
imp 7352 89
all 7353
imp 7354 89
* 1072 542
s 7356
= 7 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 5
= 549 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
* 1072 142
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 394 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
imp 7370 7385
imp 7355 7386
* 1 720
imp 729 1041
imp 4403 7389
all 7390
spec 7391 6 2813
spec 7387 7388 7392
= 1273 6
imp 7394 89
all 7395
imp 7396 89
imp 6597 7397
spec 190 6 2813
spec 7398 549 7399
mp 2368 7400 2813
mp 7351 7393 7401
= 695 896
imp 7403 89
all 7404
imp 7405 89
= 2427 7357
imp 7407 89
all 7408
imp 7409 89
+ 7362 2425
= 549 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
imp 1068 7418
imp 7406 7419
* 1974 549
s 7421
= 2679 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 2677
= 720 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
imp 729 7435
imp 2922 7436
all 7437
spec 7438 5 2813
spec 7420 1 7439
mp 2368 7440 2813
all 7391
imp 4462 2022
all 7443
all 7444
= 695 3026
imp 7446 89
all 7447
imp 7448 89
imp 654 1068
imp 7449 7450
imp 7445 7451
s 956
= 184 7453
imp 7454 89
all 7455
imp 7456 89
* 183 896
s 7458
= 7 7459
imp 7460 89
all 7461
imp 7462 89
* 1 7459
+ 7464 5
= 903 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7463 7470
imp 7471 89
imp 7472 729
imp 7457 7473
all 7474
all 7475
imp 1041 729
imp 4403 7477
imp 7476 7478
all 7479
* 183 903
s 7481
= 7 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 5
= 949 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7495 2021
imp 541 7496
all 7497
all 7498
imp 558 2021
imp 2029 7500
imp 7499 7501
all 7502
all 7503
* 183 949
s 7505
= 7 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 5
= 956 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
= 903 551
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 548 7524
imp 7525 89
imp 7519 7526
imp 541 7527
all 7528
all 7529
= 720 673
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 671 7535
imp 7536 89
imp 7537 7472
imp 2029 7538
imp 7530 7539
all 7540
all 7541
all 7542
* 183 956
s 7544
= 7 7545
imp 7546 89
all 7547
imp 7548 89
* 1 7545
+ 7550 5
= 2979 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7549 7556
imp 7557 89
imp 7558 558
imp 541 7559
all 7560
all 7561
imp 2036 7495
imp 2029 7563
imp 7562 7564
all 7565
all 7566
all 7567
all 7568
= 3078 2014
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 2012 7574
imp 7575 89
imp 7576 558
imp 541 7577
all 7578
all 7579
= 956 551
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 548 7585
imp 7586 89
imp 2036 7587
imp 2029 7588
imp 7580 7589
all 7590
all 7591
all 7592
all 7593
all 7594
spec 2045 394 2813
spec 7595 142 7596
spec 7569 127 7597
spec 7543 17 7598
spec 7504 2470 7599
spec 7480 5 7600
spec 7452 1 7601
mp 7442 7602 2813
mp 4297 7603 2813
mp 355 7604 2813
mp 1041 7441 7605
mp 7346 7402 7606
intro 7607
= 25 720
imp 7609 89
all 7610
imp 7611 89
imp 769 6597
imp 136 7613
spec 225 5 2813
spec 7614 549 7615
= 695 6
imp 7617 89
all 7618
imp 7619 89
imp 7620 136
spec 282 5 2813
spec 7621 549 7622
mp 4297 7623 2813
mp 7612 7616 7624
mp 7331 7625 2813
mp 2368 7608 7626
mp 2302 2813 7627
intro 7628
* 17 903
s 7630
+ 7631 1
s 6
* 7633 142
s 7634
= 7632 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 7630
= 394 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
subst 1399 5 549 2813 3590
* 4466 142
s 7650
= 2427 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 2425
= 394 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
* 2926 127
s 7665
= 7 7666
imp 7667 89
all 7668
imp 7669 89
* 1 7666
+ 7671 5
= 142 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
= 4453 7666
imp 7680 89
all 7681
imp 7682 89
+ 7671 549
= 142 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
+ 2926 1
* 3026 142
s 7693
= 7692 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 720
= 394 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
= 7 7694
imp 7708 89
all 7709
imp 7710 89
+ 7699 5
= 394 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
= 549 1
imp 7719 7720
imp 7707 7721
* 3124 394
s 7723
= 184 7724
imp 7725 89
all 7726
imp 7727 89
* 1 7724
+ 7729 17
= 542 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
= 7 7724
imp 7738 89
all 7739
imp 7740 89
+ 7729 5
= 542 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7741 7747
imp 7748 89
imp 7749 119
imp 7737 7750
all 7751
imp 1068 119
imp 891 7753
all 7754
all 7755
= 720 492
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 490 7761
imp 7762 89
= 720 647
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 646 7768
imp 7769 89
imp 7770 119
imp 7763 7771
all 7772
all 7773
all 7774
spec 660 127 2813
spec 7775 17 7776
spec 7756 549 7777
spec 7752 542 7778
spec 7722 1 7779
* 2926 394
s 7781
= 4453 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 549
= 542 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
= 7692 2926
imp 7796 89
all 7797
imp 7798 89
+ 3026 1
= 7800 3026
imp 7801 89
all 7802
imp 7803 89
* 3026 542
s 7805
= 7 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 5
= 549 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
imp 7819 7719
imp 7804 7820
spec 7391 549 2813
spec 7821 542 7822
spec 107 2470 2813
mp 7799 7823 7824
mp 7795 7825 2813
mp 7691 7780 7826
= 184 455
imp 7828 89
all 7829
imp 7830 89
* 1 455
+ 7832 17
= 394 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
subst 7840 5 549 2813 2813
mp 7679 7827 7841
subst 7664 542 1 7842 2813
subst 7648 549 5 7649 7843
mp 2302 2813 7844
intro 7845
mp 7331 7629 7846
intro 7847
dne 7848
intro 7849
intro 7850
gen 7851
gen 7852
mp 6155 2813 7853
mp 7133 7854 2813
intro 7855
mp 7136 7329 7856
intro 7857
mp 7139 7289 7858
intro 7859
mp 7287 7288 7860
intro 7861
intro 7862
mp 7149 2813 2813
intro 7864
intro 7865
mp 7151 2813 7866
intro 7867
dne 7868
mp 7149 7863 7869
intro 7870
mp 7133 2813 2813
intro 7872
intro 7873
mp 7151 2813 7874
intro 7875
dne 7876
mp 7133 7871 7877
intro 7878
mp 7152 7879 2813
mp 7253 2813 7880
intro 7881
gen 7882
mp 7154 2813 7883
intro 7884
dne 7885
mp 7223 2813 7886
intro 7887
gen 7888
mp 7157 7196 7889
intro 7890
dne 7891
intro 7892
mp 709 2813 2813
intro 7894
intro 7895
mp 2067 2813 7896
intro 7897
dne 7898
mp 709 7893 7899
intro 7900
mp 2065 2813 2813
intro 7902
intro 7903
mp 2067 2813 7904
intro 7905
dne 7906
mp 2065 7901 7907
intro 7908
mp 2068 2813 2813
intro 7910
intro 7911
mp 2070 2813 7912
intro 7913
dne 7914
mp 2068 7909 7915
intro 7916
mp 2070 2813 6842
intro 7918
dne 7919
mp 1966 7917 7920
intro 7921
mp 2071 7922 2813
mp 7145 2813 7923
intro 7924
gen 7925
mp 2073 2813 7926
intro 7927
dne 7928
mp 7118 2813 7929
intro 7930
gen 7931
mp 2076 2813 7932
intro 7933
dne 7934
intro 7935
gen 7936
gen 7937
gen 7938
mp 2120 7091 7939
intro 7940
imp 927 89
all 7942
imp 2021 89
all 7944
imp 7945 89
= 903 348
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 337 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
all 7956
spec 365 542 2813
spec 7957 394 7958
spec 7946 5 7959
= 184 914
imp 7961 89
all 7962
imp 7963 89
+ 919 17
= 720 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
* 591 720
s 7973
= 7 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 5
= 896 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
* 591 542
s 7988
= 184 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 17
= 549 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
= 7 7989
imp 8003 89
all 8004
imp 8005 89
+ 7994 5
= 549 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8006 8012
imp 8013 89
imp 8014 119
imp 8002 8015
* 593 549
s 8017
= 184 8018
imp 8019 89
all 8020
imp 8021 89
* 1 8018
+ 8023 17
= 720 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8022 8029
imp 8030 89
= 7 8018
imp 8032 89
all 8033
imp 8034 89
+ 8023 5
= 720 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8035 8041
imp 8042 89
imp 8043 119
imp 8031 8044
all 8045
= 7 1043
imp 8047 89
all 8048
imp 8049 89
+ 1048 5
= 896 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8050 8056
imp 8057 89
imp 8058 119
imp 1056 8059
all 8060
all 8061
= 903 492
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 490 8067
imp 8068 89
= 903 647
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 646 8074
imp 8075 89
imp 8076 119
imp 8069 8077
all 8078
all 8079
all 8080
spec 660 394 2813
spec 8081 142 8082
spec 8062 17 8083
spec 8046 1 8084
spec 8016 5 8085
= 695 142
imp 8087 89
all 8088
imp 8089 89
= 592 394
imp 8091 89
all 8092
imp 8093 89
imp 7987 8014
imp 8094 8095
imp 713 7473
all 8097
spec 8098 17 2813
spec 8096 1 8099
mp 8090 8100 2813
mp 927 8101 2813
mp 6544 8086 8102
mp 6730 8103 2813
subst 7987 1 5 8104 2813
mp 7972 2813 8105
intro 8106
gen 8107
mp 7943 7960 8108
intro 8109
dne 8110
intro 8111
intro 8112
intro 8113
gen 8114
gen 8115
gen 8116
gen 8117
gen 8118
gen 8119
gen 8120
mp 2046 7941 8121
intro 8122
= 51 1959
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 1957 8128
imp 8129 89
= 51 348
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 337 8135
imp 8136 89
s 5638
+ 8138 1
= 8139 1976
imp 8140 89
all 8141
imp 8142 89
+ 1981 5638
= 51 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8137 8151
imp 1970 8152
all 8153
all 8154
imp 8130 89
imp 8155 8156
imp 8157 89
imp 8158 89
imp 8130 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
spec 2003 51 2813
s 1233
= 846 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 51
= 51 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
* 183 51
s 8180
= 7 8181
imp 8182 89
all 8183
imp 8184 89
* 1 8181
+ 8186 5
= 51 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
* 5 127
s 8195
+ 8196 1
* 1974 51
s 8198
= 8197 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 8195
= 51 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
imp 8194 8212
imp 1970 8213
all 8214
all 8215
imp 8179 89
imp 8216 8217
imp 8218 89
imp 8219 89
imp 8179 8220
imp 8221 89
spec 8162 51 2813
+ 845 0
= 8224 8166
spec 8168 0 2813
= 8224 1
+ 51 51
= 1 8166
= 8166 1
= 1 8228
= 8228 1
+ 51 0
s 8233
= 8234 208
add0 51
law 8236
refl 8234
law 8238
subst 8235 8233 51 8237 8239
addS 51 0
law 8241
subst 8232 8234 845 8240 8242
refl 8228
law 8244
subst 8231 8228 845 8243 8245
= 8166 208
spec 56 51 2813
refl 8166
law 8249
subst 8247 1233 51 8248 8250
subst 8230 845 8228 8246 8251
subst 8229 8166 8228 8252 8250
+ 8228 0
add0 8228
law 8255
+ 1 0
= 8224 8257
refl 8224
law 8259
subst 8258 845 8228 8246 8260
subst 8227 8254 8228 8256 8261
subst 8227 8228 8166 8253 8262
mp 8225 8226 8263
intro 8264
mp 8170 2813 8265
* 0 8166
+ 8267 51
= 51 8268
spec 8174 0 2813
= 1 8268
= 8268 1
+ 0 51
spec 3 51 2813
+ 1 51
= 8268 8275
= 8267 1
* 0 8228
spec 49 8228 2813
= 8267 48
refl 8267
law 8281
subst 8280 8166 8228 8252 8282
subst 8277 8278 0 8279 8283
refl 8268
law 8285
subst 8276 8267 0 8284 8286
subst 8272 8273 51 8274 8287
subst 8271 8268 51 8288 8286
mp 8269 8270 8289
intro 8290
mp 8176 8266 8291
intro 8292
mp 8179 2813 8293
= 184 17
imp 8295 89
all 8296
imp 8297 89
spec 196 5 2813
= 2 17
imp 8300 89
all 8301
imp 8302 89
= 695 0
imp 8304 89
all 8305
imp 8306 89
imp 112 6597
imp 8307 8308
spec 6610 0 6611
spec 8309 5 8310
mp 1970 8311 2813
spec 112 5 2813
mp 8303 8312 8313
mp 8298 8299 8314
intro 8315
dne 8316
intro 8317
intro 8318
gen 8319
gen 8320
mp 8216 2813 8321
mp 8179 8322 8293
intro 8323
mp 8219 8294 8324
intro 8325
mp 8222 8223 8326
intro 8327
mp 8164 8165 8328
intro 8329
gen 8330
mp 2006 8123 8331
intro 8332
= 127 208
imp 8334 89
all 8335
spec 213 17 2813
= 0 17
= 0 1
imp 8339 89
imp 259 8340
spec 204 0 2813
spec 8341 17 8342
mp 523 8343 2813
subst 1501 17 0 2813 6287
mp 8338 8344 8345
intro 8346
mp 1760 8337 8347
* 127 208
= 8349 235
imp 8350 6277
* 142 208
= 8352 236
= 142 5
imp 8353 8354
all 8355
spec 244 17 2813
spec 8356 5 8357
spec 8351 1 8358
= 268 70
* 127 142
= 8361 1
= 751 1
spec 5646 5 5647
subst 8363 163 8195 8364 2813
= 1 751
spec 5646 17 5647
refl 378
law 8368
subst 8366 378 929 8367 8369
subst 8362 378 8195 8365 8370
subst 8360 127 208 2813 8371
mp 237 8359 8372
mp 37 2813 8373
intro 8374
gen 8375
mp 8336 8348 8376
intro 8377
dne 8378
intro 8379
intro 8380
gen 8381
gen 8382
gen 8383
mp 1951 8333 8384
intro 8385
* 6 549
s 8387
= 4335 8388
imp 8389 89
all 8390
imp 8391 89
* 1 8388
+ 8393 394
= 720 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
imp 8401 89
imp 453 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 2602 8407
imp 2021 8408
all 8409
imp 393 8410
all 8411
* 591 549
s 8413
= 7 8414
imp 8415 89
all 8416
imp 8417 89
* 1 8414
+ 8419 5
= 720 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8418 8425
imp 8426 89
* 6 542
s 8428
= 592 8429
imp 8430 89
all 8431
imp 8432 89
* 1 8429
+ 8434 142
= 549 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
imp 8442 89
imp 760 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 1154 8448
imp 8427 8449
= 128 127
imp 8451 89
all 8452
imp 8453 89
spec 8411 17 2813
spec 107 17 2813
mp 8454 8455 8456
spec 8450 1 8457
mp 1068 8458 2813
mp 944 8459 2813
intro 8460
* 1974 720
s 8462
= 7 8463
imp 8464 89
all 8465
imp 8466 89
* 1 8463
+ 8468 5
= 896 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
imp 317 8402
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 2602 8481
imp 8476 8482
all 8483
imp 786 8484
imp 8411 8485
all 8486
= 2 127
imp 8488 89
all 8489
imp 8490 89
* 51 549
s 8492
= 7 8493
imp 8494 89
all 8495
imp 8496 89
* 1 8493
+ 8498 5
= 720 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8497 8504
imp 8505 89
= 7 0
imp 8507 89
all 8508
imp 8509 89
imp 8510 8443
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 1154 8515
imp 8506 8516
all 8517
imp 8491 8518
ind 8411
= 268 51
imp 8521 89
all 8522
imp 8523 89
spec 1475 17 2813
mp 1867 8525 2813
= 846 8493
imp 8527 89
all 8528
imp 8529 89
+ 8498 51
= 720 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
* 51 720
s 8539
= 184 8540
imp 8541 89
all 8542
imp 8543 89
* 1 8540
+ 8545 17
= 896 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8544 8551
imp 8552 89
= 7 8540
imp 8554 89
all 8555
imp 8556 89
+ 8545 5
= 896 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 8565 119
imp 8553 8566
* 51 896
s 8568
= 184 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 17
= 903 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
= 7 8569
imp 8583 89
all 8584
imp 8585 89
+ 8574 5
= 903 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8586 8592
imp 8593 89
imp 8594 119
imp 8582 8595
all 8596
* 313 903
s 8598
= 184 8599
imp 8600 89
all 8601
imp 8602 89
* 1 8599
+ 8604 17
= 949 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8603 8610
imp 8611 89
= 7 8599
imp 8613 89
all 8614
imp 8615 89
+ 8604 5
= 949 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 119
imp 8612 8625
all 8626
all 8627
= 956 492
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 490 8633
imp 8634 89
= 956 647
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 646 8640
imp 8641 89
imp 8642 119
imp 8635 8643
all 8644
all 8645
all 8646
spec 660 549 2813
spec 8647 542 8648
spec 8628 0 8649
spec 8597 1 8650
spec 8567 51 8651
mp 8506 8652 2813
mp 8538 8653 2813
subst 2602 1 51 8654 2813
mp 8524 8526 8655
intro 8656
dne 8657
intro 8658
intro 8659
gen 8660
intro 8661
mp 8519 8520 8662
= 7 898
imp 8664 89
all 8665
imp 8666 89
+ 904 5
= 903 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8667 8673
imp 8674 89
imp 8675 89
all 8676
imp 7495 89
all 8678
imp 8679 89
= 956 348
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 337 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
all 8690
spec 365 720 2813
spec 8691 549 8692
spec 8680 5 8693
= 7 591
imp 8695 89
all 8696
imp 8697 89
* 6 720
s 8699
= 4395 8700
imp 8701 89
all 8702
imp 8703 89
* 1 8700
+ 8705 542
= 896 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8704 8711
imp 8712 89
imp 8713 89
imp 8698 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 7987 89
all 8720
imp 7472 89
all 8722
imp 8723 89
= 949 348
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 337 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
all 8734
spec 365 549 2813
spec 8735 542 8736
spec 8724 17 8737
= 7 593
imp 8739 89
all 8740
imp 8741 89
* 6 896
s 8743
= 4453 8744
imp 8745 89
all 8746
imp 8747 89
* 1 8744
+ 8749 549
= 903 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
imp 8757 89
imp 8742 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 760 8758
imp 8764 89
imp 8765 89
all 8766
= 2719 17
imp 8768 89
all 8769
imp 8770 89
* 591 903
s 8772
= 184 8773
imp 8774 89
all 8775
imp 8776 89
* 1 8773
+ 8778 17
= 949 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8777 8784
imp 8785 89
* 593 949
s 8787
= 7 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 5
= 956 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
= 7 542
imp 8802 89
all 8803
imp 8804 89
* 6 903
s 8806
= 7692 8807
imp 8808 89
all 8809
imp 8810 89
* 1 8807
+ 8812 720
= 949 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
imp 8820 89
imp 8805 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 2917 8826
imp 8801 8827
= 143 549
imp 8829 89
all 8830
imp 8831 89
= 592 549
imp 8833 89
all 8834
imp 8835 89
= 143 591
imp 8837 89
all 8838
imp 8839 89
= 2518 593
imp 8841 89
all 8842
imp 8843 89
= 4335 5
imp 8845 89
all 8846
imp 8847 89
imp 8848 2856
imp 8844 8849
= 2669 5
imp 8851 89
all 8852
imp 8853 89
imp 123 8854
imp 3063 8855
all 8856
spec 140 127 2813
spec 8857 313 8858
spec 8850 542 8859
spec 117 127 2813
mp 8840 8860 8861
mp 8836 8862 2813
mp 8832 2813 8863
spec 8828 5 8864
mp 8786 8865 2813
= 2719 1069
imp 8867 89
all 8868
imp 8869 89
imp 2763 8771
imp 8870 8871
imp 8871 8870
imp 8873 89
imp 8872 8874
= 1 542
imp 1204 8876
imp 2957 8877
all 8878
imp 8879 89
imp 2717 8880
imp 8881 89
= 1 549
imp 1204 8883
imp 3057 8884
all 8885
imp 8886 89
imp 2877 8887
imp 8888 89
= 2913 69
imp 8890 89
all 8891
imp 8892 89
imp 3575 2917
imp 8893 8894
imp 8894 8893
imp 8896 89
imp 8895 8897
imp 8898 89
imp 8889 8899
= 59 896
imp 8901 89
all 8902
imp 8903 89
= 1 720
imp 1204 8905
imp 8904 8906
all 8907
imp 8908 89
imp 2976 8909
imp 8910 89
= 3013 69
imp 8912 89
all 8913
imp 8914 89
imp 3866 3017
imp 8915 8916
imp 8916 8915
imp 8918 89
imp 8917 8919
imp 8920 89
imp 8911 8921
all 8922
spec 1877 394 2813
spec 8923 1 8924
spec 8900 5 8925
mp 8882 8926 2813
mp 8872 2813 2813
intro 8928
intro 8929
mp 8875 8927 8930
intro 8931
dne 8932
= 1 1069
* 2089 903
s 8935
= 695 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 127
= 949 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
= 1071 8936
imp 8950 89
all 8951
imp 8952 89
+ 8941 1069
= 949 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
s 929
+ 8962 1
= 8963 951
imp 8964 89
all 8965
imp 8966 89
+ 957 929
= 956 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8967 8973
imp 8974 89
= 7 951
imp 8976 89
all 8977
imp 8978 89
+ 957 5
= 956 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
= 1069 1
imp 8987 8988
imp 8975 8989
* 4303 956
s 8991
= 184 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 17
= 2979 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
= 7 8992
imp 9006 89
all 9007
imp 9008 89
+ 8997 5
= 2979 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 119
imp 9005 9018
all 9019
* 313 2979
s 9021
= 184 9022
imp 9023 89
all 9024
imp 9025 89
* 1 9022
+ 9027 17
= 3078 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
= 7 9022
imp 9036 89
all 9037
imp 9038 89
+ 9027 5
= 3078 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9039 9045
imp 9046 89
imp 9047 119
imp 9035 9048
all 9049
all 9050
= 3174 492
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 490 9056
imp 9057 89
= 3174 647
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 646 9063
imp 9064 89
imp 9065 119
imp 9058 9066
all 9067
all 9068
all 9069
spec 660 903 2813
spec 9070 896 9071
spec 9051 313 9072
spec 9020 64 9073
spec 8990 17 9074
= 4335 720
imp 9076 89
all 9077
imp 9078 89
= 695 8788
imp 9080 89
all 9081
imp 9082 89
+ 8793 127
= 956 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
* 593 896
s 9092
= 7 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 5
= 903 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
= 8197 951
imp 9107 89
all 9108
imp 9109 89
+ 957 8195
= 956 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9106 9118
imp 9091 9119
imp 9079 9120
= 4395 896
imp 9122 89
all 9123
imp 9124 89
* 2078 956
s 9126
= 184 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 17
= 2979 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
* 2078 903
s 9141
= 7 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 5
= 949 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
= 1071 8992
imp 9156 89
all 9157
imp 9158 89
+ 8997 1069
= 2979 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9159 9165
imp 9166 89
imp 9155 9167
imp 9140 9168
imp 9125 9169
all 9170
= 695 903
imp 9172 89
all 9173
imp 9174 89
* 313 949
s 9176
= 7 9177
imp 9178 89
all 9179
imp 9180 89
* 1 9177
+ 9182 5
= 956 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9181 9188
imp 9189 89
* 1072 2979
s 9191
= 1071 9192
imp 9193 89
all 9194
imp 9195 89
* 1 9192
+ 9197 1069
= 3078 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9196 9203
imp 9204 89
imp 9190 9205
imp 9035 9206
imp 9175 9207
all 9208
all 9209
spec 9210 127 2813
spec 9171 5 9211
spec 9121 1 9212
mp 8836 9213 2813
mp 8786 9214 2813
mp 7987 9215 2813
mp 8961 9075 9216
mp 8949 9217 2813
refl 64
law 9219
subst 8934 64 17 9218 9220
subst 2917 17 64 9221 2813
mp 8870 8933 9222
mp 2763 9223 2813
mp 8771 8866 9224
= 7 2078
imp 9226 89
all 9227
imp 9228 89
imp 9229 8821
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
spec 9232 1 2813
imp 8854 201
imp 713 9236
= 695 17
imp 9238 89
all 9239
imp 9240 89
imp 123 6597
imp 9241 9242
all 9243
spec 140 208 2813
spec 9244 142 9245
spec 9237 591 9246
mp 760 9247 2813
spec 117 142 2813
mp 8844 9248 9249
mp 8742 2813 9250
mp 8757 9251 2813
intro 9252
mp 8760 9235 9253
intro 9254
intro 9255
mp 8757 2813 2813
intro 9257
intro 9258
mp 8764 2813 9259
intro 9260
dne 9261
mp 8757 9256 9262
intro 9263
mp 760 2813 2813
intro 9265
intro 9266
mp 8764 2813 9267
intro 9268
dne 9269
mp 760 9264 9270
intro 9271
mp 8765 9272 2813
mp 9234 2813 9273
intro 9274
gen 9275
mp 8767 9225 9276
intro 9277
dne 9278
mp 8763 2813 9279
intro 9280
= 592 591
imp 9282 89
all 9283
imp 9284 89
= 4395 7974
imp 9286 89
all 9287
imp 9288 89
+ 7979 542
= 896 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 9285 9298
imp 9299 89
spec 8761 127 2813
spec 107 313 2813
mp 9285 2813 9302
imp 2762 4248
imp 4248 2762
imp 9305 89
imp 9304 9306
= 542 1
imp 2917 9308
imp 9308 2917
imp 9310 89
imp 9309 9311
imp 9312 89
imp 1211 9313
imp 8889 9314
spec 1885 394 2813
spec 9315 1 9316
mp 8882 9317 2813
imp 9106 1211
imp 9079 9319
imp 7495 1211
imp 2466 9321
all 9322
spec 9323 127 2813
spec 9320 1 9324
mp 8836 9325 2813
mp 7987 9326 2813
mp 1211 9318 9327
mp 9304 2813 2813
intro 9329
intro 9330
mp 9307 9328 9331
intro 9332
dne 9333
mp 2762 9334 2813
refl 394
law 9336
subst 8876 394 1 9335 9337
subst 9106 1 394 9338 2813
mp 9297 9303 9339
intro 9340
mp 9300 9301 9341
intro 9342
mp 8763 2813 9343
intro 9344
mp 2763 9281 9345
intro 9346
dne 9347
mp 8763 2813 9348
intro 9349
gen 9350
mp 8721 8738 9351
intro 9352
dne 9353
mp 8719 2813 9354
intro 9355
gen 9356
mp 8677 8694 9357
intro 9358
dne 9359
intro 9360
intro 9361
gen 9362
intro 9363
intro 9364
gen 9365
mp 8487 8663 9366
mp 8412 8461 9367
intro 9368
intro 9369
intro 9370
intro 9371
intro 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
gen 9378
gen 9379
gen 9380
mp 1945 8386 9381
intro 9382
mp 1208 2813 2813
intro 9384
intro 9385
mp 1210 2813 9386
intro 9387
dne 9388
spec 1207 5 9389
mp 944 9390 2813
= 51 5
= 51 1
imp 9393 89
imp 1120 9394
spec 204 51 2813
spec 9395 5 9396
mp 1221 2813 2813
intro 9398
intro 9399
mp 1404 2813 9400
intro 9401
dne 9402
mp 1221 9397 9403
subst 1399 5 51 2813 3590
mp 9392 9404 9405
intro 9406
mp 1202 9391 9407
intro 9408
mp 1879 2813 9409
spec 92 5 2813
subst 1154 5 1 2813 9411
intro 9412
mp 1808 9410 9413
intro 9414
intro 9415
intro 9416
gen 9417
gen 9418
mp 1886 9383 9419
intro 9420
imp 276 1154
imp 1154 276
imp 9423 89
imp 9422 9424
imp 527 1830
all 9426
imp 398 1203
imp 298 9428
all 9429
= 59 161
imp 9431 89
all 9432
imp 9433 89
imp 9434 298
imp 298 9434
imp 9436 89
imp 9435 9437
imp 9438 89
imp 9430 9439
all 9440
spec 1856 5 2813
spec 9441 1 9442
spec 1854 17 9443
= 1 142
imp 1204 9445
imp 398 9446
all 9447
imp 9448 89
imp 2598 9449
mp 9448 2813 2813
intro 9451
intro 9452
mp 9450 2813 9453
intro 9454
dne 9455
spec 9447 1 9456
mp 527 9457 2813
mp 1204 9458 2813
subst 527 1 127 9459 2813
mp 1645 2813 9460
intro 9461
dne 9462
intro 9463
intro 9464
gen 9465
mp 9427 9444 9466
mp 9422 2813 2813
intro 9468
intro 9469
mp 9425 9467 9470
intro 9471
dne 9472
mp 276 9473 2813
intro 9474
intro 9475
mp 1870 2813 9476
= 70 2552
spec 66 5 2813
spec 9478 1 9479
subst 5403 59 64 9480 5428
= 1620 69
imp 9482 89
all 9483
imp 9484 89
imp 4688 9485
= 1588 69
imp 9487 89
all 9488
imp 9489 89
imp 2564 9490
all 9491
spec 279 17 2813
spec 9492 1 9493
spec 9486 5 9494
mp 1868 2813 2813
mp 1154 9495 9496
subst 2602 64 59 9481 9497
mp 276 2813 9498
intro 9499
= 1620 163
imp 9501 89
all 9502
imp 9503 89
imp 1645 9504
spec 9492 5 9493
spec 9505 1 9506
mp 272 9507 2813
mp 276 2813 9508
intro 9509
mp 1868 9500 9510
intro 9511
dne 9512
intro 9513
mp 1871 9477 9514
intro 9515
intro 9516
gen 9517
gen 9518
gen 9519
mp 1878 9421 9520
intro 9521
imp 1799 298
imp 298 1799
imp 9524 89
imp 9523 9525
= 59 8361
imp 9527 89
all 9528
imp 9529 89
imp 9530 446
imp 446 9530
imp 9532 89
imp 9531 9533
imp 9534 89
imp 9430 9535
imp 9434 527
imp 527 9434
imp 9538 89
imp 9537 9539
imp 9540 89
imp 1832 9541
all 9542
spec 1844 5 2813
spec 9543 17 9544
spec 9536 1 9545
mp 1848 9546 2813
mp 9523 2813 2813
intro 9548
intro 9549
mp 9526 9547 9550
intro 9551
dne 9552
= 268 2246
spec 66 17 2813
spec 9554 5 9555
subst 944 69 1069 9556 2813
mp 1799 9553 9557
intro 9558
mp 1849 2813 9559
= 1 378
refl 69
law 9562
subst 9561 69 1069 9556 9563
= 70 127
imp 9565 89
all 9566
imp 9567 89
= 70 163
imp 9569 89
all 9570
imp 9571 89
imp 9568 9572
spec 279 1 2813
spec 278 5 9574
spec 9573 17 9575
mp 298 9576 2813
subst 944 1069 69 9564 9577
intro 9578
mp 1850 9560 9579
intro 9580
intro 9581
gen 9582
gen 9583
gen 9584
mp 1857 9522 9585
intro 9586
* 17 51
spec 53 17 2813
= 59 163
imp 9590 89
all 9591
imp 9592 89
imp 446 1471
imp 298 9594
all 9595
imp 9596 89
imp 1817 9597
imp 9598 89
imp 9599 89
imp 97 9600
imp 9601 89
= 55 127
imp 9603 89
all 9604
imp 9605 89
imp 527 1471
imp 446 9607
all 9608
imp 9609 89
imp 9606 9610
imp 9611 89
imp 9612 89
imp 1817 9613
imp 9614 89
= 59 751
imp 9616 89
all 9617
imp 9618 89
* 142 51
= 59 9620
imp 9621 89
all 9622
imp 9623 89
imp 9619 9624
imp 9434 9625
imp 9615 9626
= 55 142
imp 9628 89
all 9629
imp 9630 89
imp 398 1471
imp 527 9632
all 9633
imp 9634 89
imp 9631 9635
imp 9636 89
imp 9637 89
imp 9606 9638
imp 9639 89
= 59 9588
imp 9641 89
all 9642
imp 9643 89
imp 1795 9644
imp 1799 9645
imp 9640 9646
all 9647
imp 1777 527
imp 398 9649
all 9650
imp 9651 89
imp 1769 9652
imp 9653 89
imp 9654 89
imp 1773 9655
imp 9656 89
imp 1791 1799
imp 1795 9658
imp 9657 9659
all 9660
all 9661
spec 1806 1 2813
spec 1805 5 9663
spec 9662 51 9664
spec 9648 17 9665
spec 9627 1 9666
spec 1828 1 2813
spec 1827 5 9668
mp 1832 9669 2813
mp 9602 9667 9670
= 2552 70
spec 9591 17 2813
= 1 163
spec 9554 1 9555
refl 70
law 9676
subst 9674 70 2552 9675 9677
mp 9672 9673 9678
intro 9679
mp 9593 9671 9680
mp 1836 9681 2813
subst 944 9588 17 9589 9682
intro 9683
mp 1837 2813 9684
= 70 142
imp 9686 89
all 9687
imp 9688 89
= 70 761
imp 9690 89
all 9691
imp 9692 89
imp 9689 9693
spec 278 17 9574
spec 9694 5 9695
mp 446 9696 2813
intro 9697
mp 1838 9685 9698
intro 9699
intro 9700
gen 9701
gen 9702
gen 9703
mp 1845 9587 9704
intro 9705
spec 97 5 2813
mp 1817 2813 9707
spec 97 1 2813
mp 97 2813 9709
spec 1809 1 2813
spec 1808 51 9711
spec 9426 1 2813
mp 446 9713 2813
mp 298 9714 2813
mp 1203 9712 9715
intro 9716
intro 9717
gen 9718
mp 1820 9710 9719
intro 9720
mp 1823 9708 9721
intro 9722
intro 9723
gen 9724
gen 9725
mp 1829 9706 9726
intro 9727
gen 9413
gen 9729
mp 1810 9728 9730
intro 9731
= 59 7017
imp 9733 89
all 9734
imp 9735 89
= 59 2086
imp 9737 89
all 9738
imp 9739 89
* 142 549
= 59 9741
imp 9742 89
all 9743
imp 9744 89
= 59 7092
imp 9746 89
all 9747
imp 9748 89
imp 9749 298
imp 9745 9750
all 9751
imp 9752 89
imp 9740 9753
imp 9754 89
imp 9755 89
imp 9736 9756
imp 9757 89
imp 9758 89
all 9759
* 394 720
= 59 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 1538
all 9766
imp 9767 89
imp 298 9768
imp 9769 89
imp 9770 89
imp 9745 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
spec 1749 5638 2813
spec 9776 8195 9777
= 70 8361
imp 9779 89
all 9780
imp 9781 89
= 268 2086
imp 9783 89
all 9784
imp 9785 89
= 268 7017
imp 9787 89
all 9788
imp 9789 89
mp 9755 2813 2813
intro 9791
intro 9792
mp 9757 2813 9793
intro 9794
dne 9795
mp 9752 2813 2813
intro 9797
intro 9798
mp 9754 9796 9799
intro 9800
dne 9801
spec 9751 17 9802
= 1787 1787
spec 9788 394 2813
refl 1787
law 9806
mp 9804 9805 9807
intro 9808
mp 9790 9803 9809
= 945 945
spec 9784 142 2813
refl 945
law 9813
mp 9811 9812 9814
intro 9815
mp 9786 9810 9816
* 142 394
= 268 9818
imp 9819 89
all 9820
imp 9821 89
= 70 9818
imp 9823 89
all 9824
imp 9825 89
imp 1154 2602
imp 1645 9827
imp 944 2461
imp 2564 9829
all 9830
spec 1158 17 2813
spec 9831 5 9832
spec 9828 8361 9833
= 268 7092
imp 9835 89
all 9836
imp 9837 89
= 268 9741
imp 9839 89
all 9840
imp 9841 89
= 59 7119
imp 9843 89
all 9844
imp 9845 89
imp 9846 446
imp 9765 9847
= 70 7092
imp 9849 89
all 9850
imp 9851 89
all 9848
imp 9853 89
imp 9852 9854
= 70 9741
imp 9856 89
all 9857
imp 9858 89
imp 9855 89
imp 9860 89
imp 9859 9861
mp 9860 2813 2813
intro 9863
intro 9864
mp 9862 2813 9865
intro 9866
dne 9867
mp 9853 2813 2813
intro 9869
intro 9870
mp 9855 9868 9871
intro 9872
dne 9873
spec 9848 17 9874
mp 9842 9875 2813
mp 9838 9876 2813
mp 272 9834 9877
* 394 542
= 59 9879
imp 9880 89
all 9881
imp 9882 89
* 394 17
* 9884 1
= 9885 1586
imp 9886 89
all 9887
imp 9888 89
imp 944 9889
* 542 17
* 9891 1
* 542 5
= 9892 9893
imp 9894 89
all 9895
imp 9896 89
imp 944 9897
all 9898
spec 1758 127 2813
spec 9899 1 9900
spec 9890 142 9901
imp 2957 1777
imp 3057 9903
= 1588 542
imp 9905 89
all 9906
imp 9907 89
all 9904
imp 9909 89
imp 9908 9910
= 1588 549
imp 9912 89
all 9913
imp 9914 89
imp 9911 89
imp 9916 89
imp 9915 9917
mp 9916 2813 2813
intro 9919
intro 9920
mp 9918 2813 9921
intro 9922
dne 9923
mp 9909 2813 2813
intro 9925
intro 9926
mp 9911 9924 9927
intro 9928
dne 9929
spec 9904 1 9930
= 5653 9741
imp 9932 89
all 9933
imp 9934 89
imp 9889 944
imp 2718 9936
imp 9897 944
imp 2879 9938
all 9939
spec 1764 127 2813
spec 9940 1 9941
spec 9937 542 9942
mp 2560 9943 2813
= 1 761
subst 9945 268 5 2813 5229
mp 9859 2813 2813
intro 9947
intro 9948
mp 9862 2813 9949
intro 9950
dne 9951
subst 9765 5 268 9946 9952
mp 9935 9944 9953
mp 2957 9931 9954
= 5653 7092
imp 9956 89
all 9957
imp 9958 89
spec 9937 394 9942
mp 2560 9960 2813
mp 9852 2813 2813
intro 9962
intro 9963
mp 9855 9868 9964
intro 9965
dne 9966
subst 9846 5 268 9946 9967
mp 9959 9961 9968
mp 1777 9955 9969
mp 398 9902 9970
subst 9883 268 5 2813 9971
mp 9826 9878 9972
mp 9822 2813 9973
intro 9974
gen 9975
mp 1153 9817 9976
intro 9977
dne 9978
mp 9782 2813 9979
intro 9980
gen 9981
mp 9760 9778 9982
intro 9983
dne 9984
mp 1799 2813 9985
intro 9986
subst 4252 1069 0 4251 4254
spec 102 1 2813
subst 944 0 1069 9988 9989
mp 1799 2813 9990
intro 9991
mp 1340 9987 9992
intro 9993
dne 9994
intro 9995
intro 9996
intro 9997
gen 9998
gen 9999
gen 10000
gen 10001
gen 10002
mp 1807 9732 10003
intro 10004
spec 270 1 2813
= 142 208
imp 10007 89
all 10008
spec 213 127 2813
mp 2560 10010 2813
= 163 17
* 163 208
= 10013 235
* 161 208
= 10015 8349
= 161 127
imp 10016 10017
* 2326 208
= 10019 236
= 2326 5
imp 10020 10021
all 10022
spec 244 163 2813
spec 10023 17 10024
spec 10018 1 10025
= 4237 268
* 161 394
= 10028 1
* 751 5
* 394 142
* 10031 17
= 10032 1
= 1588 5470
spec 66 142 2813
spec 10034 17 10035
subst 10033 161 945 10036 2813
* 5 8361
= 1 10032
* 8361 5
* 9818 17
= 10041 1
* 127 5638
* 142 1787
= 10044 1
* 8195 142
* 945 1
* 17 1620
= 10047 10048
* 163 1
* 127 59
= 10050 10051
all 10052
spec 86 5 2813
spec 10053 127 10054
spec 10049 142 10055
* 163 142
= 10028 5470
refl 10057
law 10059
subst 10058 163 8195 8364 10060
= 1 10028
* 142 70
= 4237 10063
spec 5659 5 5660
spec 10064 142 10065
subst 10062 10057 10043 10066 10060
subst 10045 10057 10046 10061 10067
subst 10045 10046 10038 10056 10068
* 127 761
* 142 9884
= 10071 1620
spec 10034 5 10035
refl 10070
law 10074
subst 10072 761 5638 10073 10075
* 9818 1
* 142 1588
= 10077 10078
spec 5659 142 5660
spec 10079 5 10080
subst 10042 10070 10043 10076 10081
subst 10042 10043 10038 10069 10082
= 10032 2552
spec 10034 127 10035
refl 10030
law 10086
subst 10084 751 8361 10085 10087
subst 10033 10040 10038 10083 10088
subst 10039 10030 10038 10089 10087
subst 10029 10046 10038 10056 10061
subst 10029 10038 10030 10090 10091
subst 10029 10030 945 10037 10092
subst 10027 142 208 2813 10093
mp 10014 10026 10094
mp 10012 2813 10095
intro 10096
gen 10097
mp 10009 10011 10098
intro 10099
dne 10100
mp 839 10006 10101
intro 10102
mp 272 2813 10103
intro 10104
gen 10105
mp 1754 2813 10106
intro 10107
dne 10108
intro 10109
intro 10110
gen 10111
gen 10112
gen 10113
mp 1765 10005 10114
intro 10115
* 751 1
= 10117 161
imp 10118 89
all 10119
imp 10120 89
spec 10119 1 2813
= 10030 1
* 127 70
* 142 163
= 10125 1620
refl 10124
law 10127
subst 10126 70 5 2813 10128
* 1 929
= 1 10125
= 10125 1
* 127 2552
* 142 8195
= 10134 1
* 1 378
* 5 751
= 10137 59
refl 10136
law 10139
subst 10138 378 929 8367 10140
* 2246 17
spec 5641 17 5643
* 268 17
* 761 127
= 10145 2246
refl 10144
law 10147
subst 10146 268 2246 5648 10148
= 1 10145
spec 5655 17 5661
subst 10150 10144 10133 10151 10148
subst 10135 10144 10142 10149 10152
subst 10135 10142 10136 10143 10153
subst 10135 10136 10130 10141 10154
subst 10126 70 2552 9675 10128
subst 10132 10133 10130 10155 10156
subst 10131 10124 10130 10157 10128
* 929 1
= 10040 1
* 17 2246
= 10043 1
* 2552 127
* 8195 1
* 5 268
= 10164 10165
spec 85 17 5642
spec 10166 127 10167
* 70 127
= 10057 3629
refl 10169
law 10171
subst 10170 70 2552 9675 10172
= 1 10057
all 5655
spec 86 17 2813
spec 10175 1 10176
spec 10052 127 10177
subst 10174 10169 10161 10178 10172
subst 10162 10169 10163 10173 10179
subst 10162 10163 10130 10168 10180
* 17 268
= 10070 268
refl 10182
law 10184
subst 10183 268 2246 5648 10185
* 8361 1
* 127 1620
= 10187 10188
spec 10175 127 10176
spec 10189 1 10190
subst 10160 10182 10161 10186 10191
subst 10160 10161 10130 10181 10192
= 10030 64
refl 1751
law 10195
subst 10194 378 929 8367 10196
subst 10123 10159 10130 10193 10197
subst 10123 10130 10124 10158 10198
subst 10123 10124 163 10129 10199
mp 1752 10122 10200
intro 10201
mp 10121 2813 10202
intro 10203
gen 10204
mp 943 2813 10205
intro 10206
dne 10207
intro 10208
gen 10209
gen 10210
gen 10211
mp 1759 10116 10212
intro 10213
= 25 17
imp 10215 89
all 10216
imp 10217 89
imp 398 1538
all 10219
imp 10220 89
imp 298 10221
imp 10222 89
imp 10223 89
imp 527 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 8454 10229
imp 2852 1744
all 10231
spec 1747 5 2813
spec 10232 5 10233
spec 10230 1 10234
spec 107 5 2813
mp 10218 10235 10236
gen 10237
gen 10238
mp 1750 10214 10239
intro 10240
= 25 313
imp 10242 89
all 10243
imp 10244 89
imp 10245 1744
all 10246
all 10247
imp 1747 10248
all 10249
= 25 0
imp 10251 89
all 10252
imp 10253 89
imp 10254 1744
all 10255
all 10256
ind 1747
imp 446 1482
all 10259
imp 10260 89
imp 92 10261
imp 10262 89
imp 10263 89
imp 298 10264
imp 10265 89
spec 1742 1 2813
imp 446 446
imp 298 10268
all 10269
imp 10270 89
imp 1427 10271
imp 10272 89
imp 10273 89
imp 944 10274
imp 10275 89
spec 1480 5 2813
mp 10254 10277 2813
subst 1399 5 0 10278 3590
spec 1490 1 2813
subst 10276 0 5 10279 10280
mp 10266 10267 10281
intro 10282
intro 10283
gen 10284
gen 10285
mp 10257 10258 10286
imp 780 1205
= 1503 17
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 453 10293
imp 10294 89
imp 523 10295
imp 10296 89
imp 10288 10297
imp 10298 89
imp 10299 89
all 10300
spec 1536 1 2813
spec 1535 5 10302
imp 1735 89
all 10304
imp 10305 89
imp 1671 89
all 10307
= 25 394
imp 10309 89
all 10310
imp 10311 89
imp 10312 1744
= 25 542
imp 10314 89
all 10315
imp 10316 89
imp 10317 1744
all 10318
spec 10319 1 2813
spec 10313 17 10320
spec 282 1 2813
spec 281 127 10322
= 128 591
imp 10324 89
all 10325
imp 10326 89
imp 665 201
imp 1097 10328
spec 9244 17 9245
spec 10329 313 10330
mp 10296 2813 2813
intro 10332
intro 10333
mp 10298 2813 10334
intro 10335
dne 10336
imp 8338 89
imp 8340 259
imp 112 10339
spec 225 0 2813
spec 10340 17 10341
spec 112 17 2813
mp 8491 10342 10343
subst 206 0 17 2813 3757
mp 780 2813 10345
intro 10346
mp 10338 10344 10347
mp 523 10337 10348
mp 453 2813 2813
intro 10350
intro 10351
mp 10294 10349 10352
intro 10353
dne 10354
mp 453 10331 10355
mp 10327 10356 2813
mp 8698 10323 10357
mp 393 10321 10358
imp 1777 1655
all 10360
imp 10361 89
imp 527 10362
imp 10363 89
imp 10364 89
imp 398 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
spec 10368 1 2813
= 17 127
imp 2675 10372
= 246 394
imp 10374 89
all 10375
imp 10376 89
+ 1588 127
= 10378 142
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 750 10383
imp 10384 89
imp 10377 10385
imp 10386 89
imp 10373 10387
imp 10388 89
imp 1777 298
imp 527 10390
all 10391
imp 10392 89
imp 398 10393
imp 10394 89
imp 10395 89
imp 446 10396
imp 10397 89
imp 10398 10367
imp 10389 10399
= 5 142
imp 2878 10401
= 246 542
imp 10403 89
all 10404
imp 10405 89
+ 2719 17
= 10407 394
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 713 10412
imp 10413 89
imp 10406 10414
imp 10415 89
imp 10402 10416
imp 10417 89
imp 2957 298
imp 446 10419
all 10420
imp 10421 89
imp 1777 10422
imp 10423 89
imp 10424 89
imp 298 10425
imp 10426 89
imp 2957 10390
all 10428
imp 10429 89
imp 398 10430
imp 10431 89
imp 10432 89
imp 1777 10433
imp 10434 89
imp 10427 10435
imp 10418 10436
all 10437
imp 2977 1714
= 246 549
imp 10440 89
all 10441
imp 10442 89
+ 2913 17
= 10444 127
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 2199 10449
imp 10450 89
imp 10443 10451
imp 10452 89
imp 10439 10453
imp 10454 89
imp 3057 298
imp 446 10456
all 10457
imp 10458 89
imp 2957 10459
imp 10460 89
imp 10461 89
imp 298 10462
imp 10463 89
imp 3057 1547
all 10465
imp 10466 89
imp 446 10467
imp 10468 89
imp 10469 89
imp 2957 10470
imp 10471 89
imp 10464 10472
imp 10455 10473
all 10474
all 10475
spec 1740 127 2813
spec 10476 17 10477
spec 10438 5 10478
spec 10400 1 10479
mp 1727 10480 2813
mp 1671 10481 2813
mp 1735 10371 10482
intro 10483
mp 10370 2813 10484
intro 10485
gen 10486
mp 10308 10359 10487
intro 10488
dne 10489
mp 10306 2813 10490
intro 10491
gen 10492
mp 10301 10303 10493
intro 10494
dne 10495
mp 1744 2813 10496
intro 10497
subst 10276 0 5 4249 10280
mp 10266 10267 10499
intro 10500
mp 1744 2813 10501
intro 10502
mp 1340 10498 10503
intro 10504
dne 10505
intro 10506
gen 10507
gen 10508
intro 10509
gen 10510
mp 10250 10287 10511
mp 1748 10241 10512
intro 10513
imp 398 10390
all 10515
imp 10516 89
imp 398 10517
imp 10518 89
imp 10519 89
imp 527 10520
imp 10521 89
imp 10522 10367
imp 1777 1538
all 10524
imp 10525 89
imp 298 10526
imp 10527 89
imp 10528 89
imp 398 10529
imp 10530 89
imp 446 10390
all 10532
imp 10533 89
imp 398 10534
imp 10535 89
imp 10536 89
imp 298 10537
imp 10538 89
imp 10531 10539
all 10540
spec 1558 17 2813
spec 10541 127 10542
spec 10523 1 10543
+ 142 1588
= 1597 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
+ 142 9893
+ 394 2719
= 10553 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10398 10522
imp 10561 10562
* 549 5
+ 394 10564
+ 127 2913
= 10565 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 398 10419
all 10574
imp 10575 89
imp 1777 10576
imp 10577 89
imp 10578 89
imp 527 10579
imp 10580 89
imp 10581 10427
imp 10573 10582
all 10583
* 720 5
+ 142 10585
+ 127 3013
= 10586 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 527 10456
all 10595
imp 10596 89
imp 2957 10597
imp 10598 89
imp 10599 89
imp 446 10600
imp 10601 89
imp 10602 10464
imp 10594 10603
all 10604
all 10605
spec 1676 127 2813
spec 10606 5 10607
spec 10584 17 10608
spec 10563 1 10609
imp 2675 1501
+ 1588 5
= 10612 142
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 760 10617
imp 10618 89
imp 10377 10619
imp 10620 89
imp 10611 10621
imp 10622 89
+ 17 9893
= 10624 10554
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10623 10631
imp 781 9445
= 1521 394
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 409 10638
imp 10639 89
imp 255 10640
imp 10641 89
imp 10633 10642
imp 10643 89
+ 542 268
= 1574 10645
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10644 10652
all 10653
spec 1711 17 2813
spec 10654 127 10655
spec 10632 5 10656
mp 1727 10657 2813
mp 10552 10610 10658
mp 1671 10659 2813
mp 1663 10544 10660
intro 10661
intro 10662
gen 10663
gen 10664
gen 10665
gen 10666
mp 1741 10514 10667
intro 10668
imp 811 89
all 10670
= 818 394
imp 10672 89
imp 453 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 255 10678
imp 10679 89
imp 1678 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
spec 1686 17 2813
spec 10685 5 10686
+ 394 1620
= 1619 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
spec 10693 1 2813
+ 5 70
* 17 0
+ 127 10698
= 10697 10699
spec 1703 0 2813
= 1574 1
+ 163 17
= 10703 1
* 127 0
+ 142 10705
= 1 10706
= 10706 1
add0 127
law 10709
= 10706 143
mul0 17
law 10712
refl 10699
law 10714
subst 10711 10698 0 10713 10715
subst 10708 5458 127 10710 10716
subst 10707 10699 127 10717 10715
= 5 127
imp 780 10719
+ 268 17
= 10721 142
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 2029 10726
imp 10727 89
imp 523 10728
imp 10729 89
imp 10720 10730
imp 10731 89
imp 1713 781
= 162 394
imp 10734 89
imp 760 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 389 10740
imp 10741 89
imp 10733 10742
imp 10743 89
imp 1713 9445
+ 1620 5
= 10746 394
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 786 10751
imp 10752 89
imp 389 10753
imp 10754 89
imp 10745 10755
imp 10756 89
imp 10757 801
imp 10744 10758
+ 9884 1
= 10760 542
imp 10761 89
imp 8805 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10377 10767
imp 10768 89
imp 2737 10769
imp 10770 89
= 1 394
imp 2675 10772
= 10612 542
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 760 10778
imp 10779 89
imp 10377 10780
imp 10781 89
imp 10773 10782
imp 10783 89
imp 10784 763
imp 10771 10785
all 10786
= 787 549
imp 10788 89
imp 786 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 523 10794
imp 10795 89
imp 782 10796
imp 10797 89
imp 780 8876
= 1503 549
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 453 10804
imp 10805 89
imp 523 10806
imp 10807 89
imp 10799 10808
imp 10809 89
= 818 542
imp 10810 10811
imp 10798 10812
all 10813
all 10814
spec 1699 127 2813
spec 10815 17 10816
spec 10787 1 10817
spec 10759 5 10818
mp 811 10819 2813
mp 10732 10820 2813
subst 10704 127 10699 10718 10821
+ 2552 5
= 1 10703
= 10703 42
refl 1521
law 10826
subst 10825 70 2552 9675 10827
subst 10824 1521 10823 10828 10827
+ 5 2552
= 25 42
spec 15 5 2813
spec 10831 2552 10832
= 1574 25
refl 10697
law 10835
subst 10834 70 2552 9675 10836
subst 10702 10830 10823 10833 10837
subst 10702 10823 1521 10829 10838
subst 10702 1521 10699 10822 10839
mp 10700 10701 10840
intro 10841
mp 1705 10696 10842
intro 10843
mp 10695 2813 10844
intro 10845
gen 10846
mp 10671 10687 10847
intro 10848
dne 10849
intro 10850
gen 10851
gen 10852
gen 10853
mp 1712 10669 10854
intro 10855
+ 751 1
= 10857 394
imp 10858 89
imp 760 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 389 10864
imp 10865 89
imp 2524 10866
imp 10867 89
imp 10757 791
imp 10868 10869
imp 389 10870
imp 10784 766
imp 10771 10872
imp 10377 10873
all 10874
imp 10811 89
imp 453 10876
imp 10877 89
imp 10810 10878
imp 10798 10879
imp 523 10880
all 10881
all 10882
spec 1693 127 2813
spec 10883 17 10884
spec 10875 5 10885
spec 10871 1 10886
mp 523 10887 10348
mp 798 10888 2813
mp 1514 10889 2813
mp 819 2813 2813
intro 10891
intro 10892
mp 821 10890 10893
intro 10894
dne 10895
mp 819 2813 10896
intro 10897
= 475 1
mp 1502 2813 2813
intro 10900
intro 10901
mp 1513 2813 10902
intro 10903
dne 10904
mp 780 10905 2813
spec 3 1 2813
= 475 13
= 378 1
* 0 5
spec 49 5 2813
= 378 2552
subst 10912 17 0 2813 9563
subst 10909 10910 0 10911 10913
refl 818
law 10915
subst 10908 69 0 10914 10916
subst 10899 2 1 10907 10917
subst 10899 1 127 10906 10918
mp 819 2813 10919
intro 10920
mp 1760 10898 10921
intro 10922
dne 10923
intro 10924
intro 10925
gen 10926
gen 10927
gen 10928
gen 10929
mp 1700 10856 10930
intro 10931
mp 795 2813 2813
intro 10933
intro 10934
mp 797 2813 10935
intro 10936
dne 10937
mp 523 10938 2813
= 475 142
imp 10940 89
imp 1097 10941
imp 10942 89
= 1716 394
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 1097 10948
imp 10949 89
imp 750 10945
imp 10951 89
+ 10031 1
= 10953 542
imp 10954 89
imp 8805 10955
imp 10956 89
imp 1714 89
imp 6892 10958
+ 751 5
= 10960 394
imp 10961 89
imp 541 10962
imp 10963 89
+ 10031 17
= 10965 542
imp 10966 89
imp 895 10967
imp 10968 89
+ 1586 1
= 10970 542
imp 10971 89
imp 8805 10972
imp 10973 89
imp 8354 769
imp 10975 89
imp 10974 10976
imp 10969 10977
* 542 394
+ 10979 127
= 10980 549
imp 10981 89
imp 8836 10982
imp 10983 89
+ 9893 1
= 10985 549
imp 10986 89
imp 3254 10987
imp 10988 89
= 394 5
imp 6892 89
imp 10990 10991
imp 10992 89
imp 10989 10993
imp 10984 10994
all 10995
* 549 542
+ 10997 17
= 10998 720
imp 10999 89
imp 6589 11000
imp 11001 89
= 7 720
imp 11003 89
all 11004
imp 11005 89
+ 10564 1
= 11007 720
imp 11008 89
imp 11006 11009
imp 11010 89
= 542 5
imp 11012 769
imp 11013 89
imp 11011 11014
imp 11002 11015
all 11016
all 11017
+ 5068 17
= 11019 896
imp 11020 89
imp 7406 11021
imp 11022 89
= 7 896
imp 11024 89
all 11025
imp 11026 89
+ 10585 1
= 11028 896
imp 11029 89
imp 11027 11030
imp 11031 89
imp 11032 771
imp 11023 11033
all 11034
all 11035
all 11036
= 752 903
imp 11038 89
imp 750 11039
imp 11040 89
= 762 903
imp 11042 89
imp 760 11043
imp 11044 89
imp 11045 771
imp 11041 11046
all 11047
all 11048
all 11049
all 11050
spec 778 394 2813
spec 11051 142 11052
spec 11037 127 11053
spec 11018 5 11054
spec 10996 1 11055
spec 10978 17 11056
mp 10964 11057 2813
mp 10952 11058 2813
mp 1714 2813 2813
intro 11060
intro 11061
mp 10959 11059 11062
intro 11063
dne 11064
subst 10957 5 17 11065 2813
intro 11066
mp 750 2813 2813
mp 10944 11068 2813
intro 11069
mp 10952 11067 11070
mp 756 2813 11071
intro 11072
gen 11073
mp 10946 2813 11074
intro 11075
dne 11076
intro 11077
mp 10947 2813 2813
intro 11079
intro 11080
mp 10949 2813 11081
intro 11082
dne 11083
mp 10947 11078 11084
intro 11085
mp 1097 2813 2813
intro 11087
intro 11088
mp 10949 2813 11089
intro 11090
dne 11091
mp 1097 11086 11092
intro 11093
imp 1713 10401
imp 389 10950
imp 11096 89
imp 11095 11097
mp 11096 2813 2813
intro 11099
intro 11100
mp 11098 2813 11101
intro 11102
dne 11103
mp 389 11104 2813
mp 10950 11094 11105
intro 11106
mp 788 2813 2813
intro 11108
intro 11109
mp 790 2813 11110
intro 11111
dne 11112
mp 788 11107 11113
intro 11114
mp 786 2813 2813
intro 11116
intro 11117
mp 790 2813 11118
intro 11119
dne 11120
mp 786 11115 11121
intro 11122
mp 791 11123 2813
mp 10943 2813 11124
intro 11125
gen 11126
mp 793 10939 11127
intro 11128
dne 11129
intro 11130
intro 11131
intro 11132
gen 11133
gen 11134
gen 11135
gen 11136
mp 1694 10932 11137
intro 11138
= 818 142
imp 11140 89
imp 453 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 259 11149
spec 1499 5 2813
spec 11150 1 11151
spec 10340 1 10341
spec 112 1 2813
mp 112 11153 11154
subst 206 0 1 2813 3757
mp 206 2813 11156
intro 11157
mp 8340 11155 11158
mp 259 11152 11159
imp 10671 89
imp 1713 206
imp 766 89
all 11163
imp 11164 89
imp 389 11165
imp 11166 89
imp 11162 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
spec 11170 5 2813
imp 791 10868
imp 766 10771
all 11175
imp 10878 10798
all 11177
all 11178
spec 826 127 2813
spec 11179 17 11180
spec 11176 5 11181
spec 11174 1 11182
mp 822 11183 2813
mp 798 11173 11184
intro 11185
mp 11172 2813 11186
intro 11187
gen 11188
mp 1493 2813 11189
intro 11190
dne 11191
mp 11161 2813 11192
intro 11193
gen 11194
mp 1496 11160 11195
intro 11196
dne 11197
mp 1685 2813 11198
intro 11199
imp 206 2638
* 5 0
+ 11202 1
= 11203 17
imp 11204 89
imp 409 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 259 11210
imp 11211 89
imp 11201 11212
imp 11213 89
spec 1683 0 2813
intro 3757
mp 11201 2813 11216
spec 8341 1 8342
mp 259 11218 2813
subst 1205 1 0 2813 5423
mp 8339 11219 11220
intro 11221
dne 11222
intro 11223
mp 11211 11217 11224
intro 11225
mp 11214 11215 11226
intro 11227
mp 1685 2813 11228
intro 11229
mp 207 11200 11230
intro 11231
dne 11232
gen 11233
gen 11234
mp 1687 11139 11235
intro 11236
+ 127 69
+ 0 70
= 11238 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
spec 1584 1 2813
spec 1583 5 11247
+ 142 69
= 11249 11239
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
+ 142 70
= 11238 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
+ 142 163
+ 394 268
= 11265 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
+ 394 163
+ 17 268
= 11274 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
= 11265 11275
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11282 11289
imp 11273 11290
+ 394 761
= 11292 1630
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
= 11292 1621
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 1628 11306
imp 11299 11307
all 11308
spec 1617 1 2813
spec 1616 5 11310
spec 11309 17 11311
spec 11291 0 11312
+ 127 70
= 11249 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
= 1574 11266
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11282 11328
spec 1640 1 2813
spec 1639 17 11330
spec 11329 5 11331
+ 394 9893
+ 17 2719
= 11333 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 11282
imp 4684 11342
= 268 542
imp 11344 89
all 11345
imp 11346 89
+ 127 10564
+ 17 2913
= 11348 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 1628
imp 11347 11357
all 11358
spec 1650 1 2813
spec 1649 127 11360
spec 11359 17 11361
spec 11343 5 11362
mp 1660 2813 2813
intro 11364
intro 11365
mp 1662 2813 11366
intro 11367
dne 11368
mp 527 2813 2813
intro 11370
intro 11371
mp 1659 11369 11372
intro 11373
dne 11374
mp 527 11363 11375
mp 1596 11376 2813
mp 11321 11332 11377
mp 11264 11313 11378
spec 1653 1 2813
spec 1652 17 11380
mp 446 2813 2813
intro 11382
intro 11383
mp 1662 2813 11384
intro 11385
dne 11386
mp 446 11381 11387
mp 11256 11379 11388
mp 11246 11248 11389
mp 298 2813 11390
mp 527 2813 11375
imp 1777 446
imp 398 11393
all 11394
imp 11395 89
imp 4684 11396
imp 11397 89
imp 11398 89
imp 9689 11399
mp 11398 2813 2813
intro 11401
intro 11402
mp 11400 2813 11403
intro 11404
dne 11405
mp 11395 2813 2813
intro 11407
intro 11408
mp 11397 11406 11409
intro 11410
dne 11411
spec 11394 1 11412
+ 394 69
= 11414 11239
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
spec 1583 127 11247
= 11414 11257
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
+ 542 163
= 11430 11266
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
= 11430 11275
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11282 11444
imp 11437 11445
+ 549 761
= 11447 1630
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
= 11447 1621
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 1628 11461
imp 11454 11462
all 11463
spec 1616 127 11310
spec 11464 17 11465
spec 11446 0 11466
+ 394 70
= 11249 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
spec 11329 127 11331
= 70 542
imp 11477 89
all 11478
imp 11479 89
= 10565 11349
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 11282
imp 11480 11488
= 268 549
imp 11490 89
all 11491
imp 11492 89
+ 127 10585
+ 17 3013
= 11494 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 1628
imp 11493 11503
all 11504
spec 1649 142 11360
spec 11505 17 11506
spec 11489 127 11507
mp 398 11508 2813
+ 142 2719
= 11333 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
+ 542 10564
= 11518 11349
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
+ 17 10564
+ 542 2913
= 11526 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11525 11534
+ 17 10585
= 11536 10587
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11502 11543
all 11544
spec 1640 142 2813
spec 11545 127 11546
spec 11535 17 11547
mp 11517 11548 2813
mp 10561 11509 11549
mp 11475 11476 11550
mp 11429 11467 11551
mp 446 11381 2813
mp 11256 11552 11553
mp 11421 11422 11554
mp 527 11413 11555
mp 398 11556 2813
intro 11557
intro 11558
gen 11559
mp 1665 11392 11560
intro 11561
mp 1668 11391 11562
intro 11563
intro 11564
intro 11565
gen 11566
gen 11567
gen 11568
gen 11569
mp 1677 11237 11570
intro 11571
+ 0 1620
= 1619 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
+ 17 10705
= 11581 1575
imp 11582 89
all 11583
imp 11584 89
spec 11578 0 2813
+ 5 10698
= 11587 11239
spec 11583 1 2813
= 11581 1
= 163 1
+ 0 163
= 1 11592
= 11592 1
+ 0 2552
spec 3 2552 2813
= 11592 2
refl 11239
law 11598
subst 11597 70 2552 9675 11599
subst 11594 11595 2552 11596 11600
subst 11593 11239 2552 11601 11599
subst 11591 2552 11239 11602 9675
subst 9674 70 5 2813 9677
subst 768 70 11239 11603 11604
+ 5 0
add0 5
law 11607
= 11581 25
refl 11587
law 11610
subst 11609 10698 0 10713 11611
subst 11590 11606 5 11608 11612
subst 11590 5 11239 11605 11613
mp 11588 11589 11614
intro 11615
mp 11585 11586 11616
intro 11617
mp 11580 2813 11618
intro 11619
gen 11620
mp 943 2813 11621
intro 11622
dne 11623
intro 11624
gen 11625
gen 11626
mp 1654 11572 11627
intro 11628
+ 127 2719
= 10553 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
+ 142 2913
= 10565 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
+ 542 10585
+ 394 3013
= 11646 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
* 549 378
+ 394 11655
= 11656 11638
imp 11657 89
all 11658
imp 11659 89
spec 11652 69 2813
* 542 69
+ 142 11662
* 542 70
+ 127 11664
= 11663 11665
spec 11658 70 2813
= 11656 1
* 9891 5
+ 142 11669
* 5027 17
+ 394 11671
= 11672 1
+ 394 9891
= 11674 1
= 10553 1
+ 127 9892
* 5027 5
+ 142 11678
= 11679 1
* 1 6278
+ 11681 127
* 549 163
+ 142 11683
= 1 11684
= 11684 1
+ 127 11681
+ 1 142
= 143 11688
spec 15 127 2813
spec 11689 11681 11690
= 11684 143
= 11683 1
* 542 2552
* 549 8195
= 11695 1
* 1 9891
* 5 5027
= 11698 59
= 2913 5534
spec 66 542 2813
spec 11700 17 11701
refl 11697
law 11703
subst 11699 9891 6278 11702 11704
* 5511 17
* 2047 1
* 5 2913
= 11707 11708
spec 85 542 5642
spec 11709 17 11710
* 2719 17
* 10564 127
= 11713 2246
spec 11700 1 11701
refl 11712
law 11716
subst 11714 2719 5511 11715 11717
= 1 11713
* 10564 1
* 549 59
= 11720 11721
* 10585 1
* 720 59
= 11723 11724
all 11725
spec 86 542 2813
spec 11726 1 11727
spec 11722 17 11728
subst 11719 11712 11694 11729 11717
subst 11696 11712 11706 11718 11730
subst 11696 11706 11697 11711 11731
subst 11696 11697 11681 11705 11732
= 11683 2913
refl 11664
law 11735
subst 11734 70 2552 9675 11736
subst 11693 11694 11681 11733 11737
refl 11665
law 11739
subst 11692 11664 11681 11738 11740
subst 11686 11687 11682 11691 11741
subst 11685 11665 11682 11742 11740
= 11679 143
= 11678 1
* 6278 1
* 7045 5
= 11747 1
* 17 5511
* 127 2047
= 11750 1
* 2552 542
spec 10166 542 10167
* 70 542
* 163 549
= 11755 5534
refl 11754
law 11757
subst 11756 70 2552 9675 11758
= 1 11755
spec 10052 542 10177
subst 11760 11754 11749 11761 11758
subst 11751 11754 11752 11759 11762
subst 11751 11752 11681 11753 11763
* 17 2719
* 127 10564
= 11766 268
refl 11765
law 11768
subst 11767 2719 5511 11715 11769
* 7045 1
* 127 2913
= 11771 11772
spec 10175 542 10176
spec 11773 1 11774
subst 11748 11765 11749 11770 11775
subst 11748 11749 11681 11764 11776
= 11678 64
refl 9892
law 11779
subst 11778 9891 6278 11702 11780
subst 11745 11746 11681 11777 11781
refl 11677
law 11783
subst 11744 9892 11681 11782 11784
subst 11680 11687 11682 11691 11785
subst 11680 11682 11665 11743 11786
+ 142 64
= 10553 11788
= 1 5027
refl 9891
law 11791
subst 11790 9891 394 2813 11792
refl 1589
law 11794
subst 11789 394 9891 11793 11795
subst 11676 11677 11665 11787 11796
subst 11675 1589 11665 11797 2813
+ 394 2552
= 11672 11799
refl 11670
law 11801
subst 11800 9891 394 2813 11802
subst 11673 1587 11665 11798 11803
* 5 6278
+ 11805 142
= 1 11672
+ 142 11805
spec 5719 11805 5720
= 11672 2518
= 11671 1
* 6278 5
* 7045 17
= 11813 1
* 17 2126
* 127 4215
= 11816 1
* 1069 542
= 10159 10182
spec 10053 17 10054
spec 11819 542 11820
* 69 542
* 378 549
= 11823 5534
refl 11822
law 11825
subst 11824 69 1069 9556 11826
= 1 11823
= 1751 10124
spec 10175 5 10176
spec 11829 542 11830
subst 11828 11822 11815 11831 11826
subst 11817 11822 11818 11827 11832
subst 11817 11818 11805 11821 11833
* 17 9893
* 549 17
* 127 11836
= 11837 268
spec 11700 5 11701
refl 11835
law 11840
subst 11838 9893 2126 11839 11841
spec 11773 5 11774
subst 11814 11835 11815 11842 11843
subst 11814 11815 11805 11834 11844
= 11671 2552
refl 11669
law 11847
subst 11846 9891 6278 11702 11848
subst 11811 11812 11805 11845 11849
subst 11810 11669 11805 11850 11802
subst 11673 11808 11806 11809 11851
subst 11807 11670 11806 11852 11802
= 11656 2518
= 11655 1
* 542 1069
* 549 929
= 11857 1
* 5 9891
* 17 5027
= 11860 70
refl 11859
law 11862
subst 11861 9891 6278 11702 11863
* 2126 17
* 17 2913
= 4216 11866
spec 10053 542 10054
spec 11867 17 11868
* 9893 17
* 11836 127
= 11871 2246
refl 11870
law 11873
subst 11872 9893 2126 11839 11874
= 1 11871
* 11836 1
* 549 70
= 11877 11878
spec 11726 5 11727
spec 11879 17 11880
subst 11876 11870 11856 11881 11874
subst 11858 11870 11865 11875 11882
subst 11858 11865 11859 11869 11883
subst 11858 11859 11805 11864 11884
= 11655 2913
refl 11662
law 11887
subst 11886 69 1069 9556 11888
subst 11855 11856 11805 11885 11889
refl 11663
law 11891
subst 11854 11662 11805 11890 11892
subst 11668 11808 11806 11809 11893
subst 11668 11806 11670 11853 11894
subst 11668 11670 11665 11804 11895
mp 11666 11667 11896
intro 11897
mp 11660 11661 11898
intro 11899
mp 11654 2813 11900
intro 11901
gen 11902
mp 1592 2813 11903
intro 11904
dne 11905
mp 11645 2813 11906
intro 11907
gen 11908
mp 1595 2813 11909
intro 11910
dne 11911
mp 11637 2813 11912
intro 11913
gen 11914
mp 1644 2813 11915
intro 11916
dne 11917
intro 11918
intro 11919
gen 11920
gen 11921
gen 11922
gen 11923
mp 1651 11629 11924
intro 11925
spec 10559 1 2813
= 1621 1619
spec 10547 5 2813
+ 142 9884
= 1 11930
refl 1619
law 11932
subst 11931 1619 1621 2813 11933
mp 11928 11929 11934
intro 11935
mp 10549 11927 11936
intro 11937
mp 10561 2813 11938
intro 11939
gen 11940
mp 1624 2813 11941
intro 11942
dne 11943
mp 10552 2813 11944
intro 11945
gen 11946
mp 1627 2813 11947
intro 11948
dne 11949
intro 11950
gen 11951
gen 11952
gen 11953
mp 1641 11926 11954
intro 11955
= 11333 11630
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
= 11518 11638
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
+ 549 10585
= 11971 11647
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
* 896 5
+ 720 11979
+ 542 3111
= 11980 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
* 720 148
+ 549 11989
= 11990 11647
imp 11991 89
all 11992
imp 11993 89
spec 11986 150 2813
* 549 150
+ 542 11996
* 549 25
+ 142 11998
= 11997 11999
spec 11992 25 2813
= 11990 1
+ 542 5027
+ 12003 10564
* 720 142
+ 549 12005
* 720 17
+ 12006 12007
= 12008 1
+ 394 11836
+ 12010 10564
+ 542 5068
+ 12012 12007
= 12013 1
+ 10565 11836
+ 542 12007
+ 12016 5068
= 12017 1
+ 11638 11836
+ 394 10585
+ 12020 5068
= 12021 1
+ 4215 142
+ 5534 12023
* 720 150
+ 394 12025
= 1 12026
= 12026 1
+ 5534 4215
+ 142 12029
+ 2200 4229
+ 394 12031
= 12032 1
+ 142 4215
+ 5534 12034
+ 394 4229
+ 2200 12036
+ 2200 1
= 12037 12038
spec 5719 4215 5720
refl 12035
law 12041
subst 12039 12034 12023 12040 12042
+ 394 12038
+ 2200 2518
= 12044 12045
spec 5731 5534 5732
spec 12046 4215 12047
subst 12033 12035 12024 12043 12048
= 12026 2518
= 12025 1
* 549 42
+ 5 127
* 720 12053
= 12054 1
+ 2913 11836
+ 10585 5068
= 12057 1
+ 5534 11836
+ 2200 5068
= 12060 12038
= 3013 7388
spec 66 549 2813
spec 12062 17 12063
refl 12059
law 12065
subst 12061 11836 4215 12064 12066
+ 1 5068
= 12057 12068
spec 12062 1 12063
refl 12056
law 12071
subst 12069 2913 5534 12070 12072
subst 12058 12059 12029 12067 12073
* 720 8
+ 10585 3013
= 12075 12076
* 896 8
+ 11979 3111
= 12078 12079
all 12080
spec 74 549 2813
spec 12081 1 12082
spec 12077 17 12083
subst 12055 12056 12029 12074 12084
= 12025 3013
spec 5740 1 5741
refl 11998
law 12088
subst 12086 25 42 12087 12089
subst 12051 12052 12029 12085 12090
refl 11999
law 12092
subst 12050 11998 12029 12091 12093
subst 12028 12030 12024 12049 12094
subst 12027 11999 12024 12095 12093
+ 5534 142
+ 12097 4215
+ 2200 394
+ 12099 4229
= 12100 1
+ 12099 1
= 12102 12045
* 17 896
+ 12104 5
+ 12105 1
+ 12104 8
= 12106 12107
all 12108
spec 23 5534 2813
spec 12109 142 12110
spec 12103 4215 12111
subst 12101 12035 12024 12043 12112
+ 12097 11836
+ 12099 5068
= 12115 12102
refl 12114
law 12117
subst 12116 11836 4215 12064 12118
= 12021 12068
= 12020 1
+ 142 5534
spec 5719 5534 5720
= 12020 2518
refl 11638
law 12125
subst 12124 2913 5534 12070 12126
subst 12121 12122 12097 12123 12127
refl 12019
law 12129
subst 12120 11638 12097 12128 12130
subst 12022 12114 12098 12119 12131
subst 12022 12098 12024 12113 12132
subst 12022 12024 11999 12096 12133
= 12017 12068
refl 12015
law 12136
subst 12135 10565 11638 2813 12137
subst 12018 12019 11999 12134 12138
+ 4215 394
+ 2047 12140
= 1 12017
+ 2047 394
+ 12143 4215
* 17 720
+ 12145 542
+ 12146 4229
= 12147 1
+ 394 4215
+ 2047 12149
+ 542 4229
+ 12145 12151
+ 12145 1
= 12152 12153
+ 1 542
= 2669 12155
spec 15 394 2813
spec 12156 4215 12157
refl 12150
law 12159
subst 12154 12149 12140 12158 12160
+ 12146 1
+ 12145 2669
= 12162 12163
+ 5907 5
+ 12165 1
+ 5907 8
= 12166 12167
all 12168
spec 23 2047 2813
spec 12169 394 12170
spec 12164 4215 12171
subst 12148 12150 12141 12161 12172
+ 12143 11836
+ 12146 5068
= 12175 12162
refl 12174
law 12177
subst 12176 11836 4215 12064 12178
= 12016 1
+ 394 2047
spec 12156 2047 12157
= 12016 2669
spec 12062 5 12063
refl 10565
law 12185
subst 12183 10564 2047 12184 12186
subst 12180 12181 12143 12182 12187
subst 12135 10565 12143 12188 12137
subst 12018 12174 12144 12179 12189
subst 12018 12144 12141 12173 12190
subst 12142 12015 12141 12191 12137
+ 12140 2047
+ 4229 542
+ 12194 12145
= 12195 1
+ 4215 12143
+ 4229 12153
+ 4229 1
+ 12145 12199
= 12198 12200
+ 4278 8
+ 4278 1
+ 5 12203
= 12202 12204
all 12205
spec 34 4215 2813
spec 12206 2047 12207
spec 12201 394 12208
+ 4215 12181
+ 542 12145
+ 4229 12211
= 12212 12199
refl 12210
law 12214
subst 12213 12181 12143 12182 12215
+ 12194 1
+ 4229 2669
= 12217 12218
+ 4278 5
+ 12220 1
= 12221 12202
all 12222
spec 23 4215 2813
spec 12223 394 12224
spec 12219 2047 12225
subst 12196 12210 12197 12216 12226
subst 12196 12197 12141 12209 12227
+ 12140 10564
+ 12194 12007
= 12230 12217
refl 12229
law 12232
subst 12231 10564 2047 12184 12233
+ 1 12007
= 12013 12235
= 12012 1
= 12012 2669
refl 12010
law 12239
subst 12238 11836 4215 12064 12240
subst 12237 12149 12140 12158 12241
refl 12011
law 12243
subst 12236 12010 12140 12242 12244
subst 12014 12229 12193 12234 12245
subst 12014 12193 12141 12228 12246
subst 12014 12141 12015 12192 12247
subst 12014 12015 11999 12139 12248
= 12008 12235
refl 12004
law 12251
subst 12250 12003 12010 2813 12252
subst 12009 12011 11999 12249 12253
+ 7045 542
+ 2047 12255
= 1 12008
+ 12255 2047
* 142 720
+ 12259 549
+ 12260 12145
= 12261 1
+ 2047 542
+ 7045 12263
+ 12259 12153
+ 12259 1
+ 12145 12266
= 12265 12267
* 394 896
+ 12269 8
+ 12269 1
+ 5 12271
= 12270 12272
all 12273
spec 34 7045 2813
spec 12274 2047 12275
spec 12268 542 12276
+ 542 2047
+ 7045 12278
+ 549 12145
+ 12259 12280
= 12281 12266
+ 1 549
= 3154 12283
spec 15 542 2813
spec 12284 2047 12285
refl 12279
law 12287
subst 12282 12278 12263 12286 12288
+ 12260 1
+ 12259 3154
= 12290 12291
+ 12269 5
+ 12293 1
= 12294 12270
all 12295
spec 23 7045 2813
spec 12296 542 12297
spec 12292 2047 12298
subst 12262 12279 12264 12289 12299
subst 12262 12264 12256 12277 12300
+ 12255 10564
+ 12260 12007
= 12303 12290
refl 12302
law 12305
subst 12304 10564 2047 12184 12306
= 12006 1
+ 542 7045
spec 12284 7045 12285
= 12006 3154
spec 12062 127 12063
refl 12003
law 12313
subst 12311 5027 7045 12312 12314
subst 12308 12309 12255 12310 12315
subst 12250 12003 12255 12316 12252
subst 12009 12302 12258 12307 12317
subst 12009 12258 12256 12301 12318
subst 12257 12004 12256 12319 12252
+ 2047 7045
+ 542 12321
+ 12145 12259
+ 549 12323
= 12324 1
+ 2047 12309
+ 549 12259
+ 12145 12327
= 12328 12153
refl 12326
law 12330
subst 12329 12309 12255 12310 12331
+ 549 12153
+ 12145 3154
= 12333 12334
+ 720 8
+ 5 3285
= 12336 12337
all 12338
spec 34 542 2813
spec 12339 2047 12340
spec 12335 7045 12341
subst 12325 12326 12256 12332 12342
= 11990 3154
= 11989 1
* 549 12053
* 720 5705
= 12347 1
+ 10564 5027
+ 12007 12005
= 12350 1
+ 2047 5027
+ 12145 12005
= 12353 12153
refl 12352
law 12355
subst 12354 5027 7045 12312 12356
+ 1 12005
= 12350 12358
refl 12349
law 12360
subst 12359 10564 2047 12184 12361
subst 12351 12352 12321 12357 12362
* 720 25
+ 12007 3013
= 12364 12365
spec 12081 5 12082
spec 12366 127 12367
subst 12348 12349 12321 12363 12368
= 11989 3013
spec 11689 5 11690
refl 11996
law 12372
subst 12370 150 12053 12371 12373
subst 12345 12346 12321 12369 12374
refl 11997
law 12376
subst 12344 11996 12321 12375 12377
subst 12002 12322 12256 12343 12378
subst 12002 12256 12004 12320 12379
subst 12002 12004 11999 12254 12380
mp 12000 12001 12381
intro 12382
mp 11994 11995 12383
intro 12384
mp 11988 2813 12385
intro 12386
gen 12387
mp 11641 2813 12388
intro 12389
dne 12390
mp 11978 2813 12391
intro 12392
gen 12393
mp 11644 2813 12394
intro 12395
dne 12396
mp 11970 2813 12397
intro 12398
gen 12399
mp 1592 2813 12400
intro 12401
dne 12402
mp 11963 2813 12403
intro 12404
gen 12405
mp 1595 2813 12406
intro 12407
dne 12408
intro 12409
intro 12410
gen 12411
gen 12412
gen 12413
gen 12414
mp 1618 11956 12415
intro 12416
+ 127 161
= 1620 12418
imp 12419 89
all 12420
imp 12421 89
= 1620 161
imp 12423 89
all 12424
imp 12425 89
= 1588 5792
imp 12427 89
all 12428
imp 12429 89
= 1588 142
imp 12431 89
all 12432
imp 12433 89
imp 12430 12434
imp 2461 12435
= 2719 18
imp 12437 89
all 12438
imp 12439 89
imp 12440 8771
imp 2762 12441
all 12442
spec 1572 127 2813
spec 12443 17 12444
spec 12436 163 12445
= 163 163
spec 12424 5 2813
refl 163
law 12449
mp 12447 12448 12450
intro 12451
mp 12426 12446 12452
= 268 1574
spec 12420 1 2813
= 1 12418
refl 1574
law 12457
subst 12456 1574 1575 2813 12458
+ 0 761
= 1 12460
= 12460 1
+ 0 2246
spec 3 2246 2813
= 12460 2
refl 1575
law 12466
subst 12465 268 2246 5648 12467
subst 12462 12463 2246 12464 12468
subst 12461 1575 2246 12469 12467
subst 4940 2246 1575 12470 5648
subst 4940 1575 1574 12459 12471
mp 12454 12455 12472
intro 12473
mp 12422 12453 12474
mp 1645 2813 12475
intro 12476
gen 12477
mp 1578 2813 12478
intro 12479
dne 12480
mp 272 2813 12481
intro 12482
gen 12483
mp 1581 2813 12484
intro 12485
dne 12486
intro 12487
gen 12488
gen 12489
mp 1585 12417 12490
intro 12491
+ 5 17
= 268 12493
imp 12494 89
all 12495
imp 12496 89
= 1620 18
imp 12498 89
all 12499
imp 12500 89
imp 12501 2602
imp 4688 12502
= 1588 18
imp 12504 89
all 12505
imp 12506 89
imp 12507 2461
imp 2564 12508
all 12509
spec 1567 17 2813
spec 12510 1 12511
spec 12503 5 12512
mp 1154 12513 2813
spec 10831 1 10832
subst 2602 8 13 12515 2813
mp 12497 12514 12516
intro 12517
intro 12518
gen 12519
gen 12520
gen 12521
mp 1573 12492 12522
intro 12523
+ 127 17
= 1620 12525
imp 12526 89
all 12527
= 1588 127
imp 12529 89
all 12530
imp 12531 89
+ 142 127
+ 12533 1
= 12534 142
imp 12535 89
all 12536
imp 12537 89
spec 102 142 2813
subst 2762 0 17 8345 12539
intro 12540
= 128 0
imp 12542 89
all 12543
imp 12544 89
spec 1480 17 2813
+ 127 142
+ 12547 1
+ 0 142
= 12548 12549
imp 12550 89
all 12551
imp 12552 89
+ 0 5
= 5793 12554
imp 12555 89
all 12556
imp 12557 89
= 143 0
imp 12559 89
all 12560
imp 12561 89
imp 12558 12562
+ 505 1
= 12564 18
imp 12565 89
all 12566
imp 12567 89
imp 12568 3464
all 12569
spec 181 17 2813
spec 12570 0 12571
spec 12563 127 12572
= 12534 12549
imp 12574 89
all 12575
imp 12576 89
= 12548 12533
imp 12578 89
all 12579
imp 12580 89
+ 142 394
+ 12582 1
+ 394 142
= 12583 12584
imp 12585 89
all 12586
imp 12587 89
+ 12584 1
= 12589 5
imp 12590 89
all 12591
imp 12592 89
= 12583 5
imp 12594 89
all 12595
imp 12596 89
imp 12593 12597
imp 12588 12598
+ 0 127
+ 394 542
+ 12601 1
= 12602 17
imp 12603 89
all 12604
imp 12605 89
= 12602 5
imp 12607 89
all 12608
imp 12609 89
imp 123 12610
imp 12606 12611
all 12612
+ 17 127
spec 140 12614 2813
spec 12613 12525 12615
spec 12599 12600 12616
= 12614 12525
= 12547 1
imp 12619 12597
spec 125 12614 2813
spec 12620 12525 12621
= 1 12533
spec 11689 17 11690
refl 12525
law 12625
subst 12623 12525 12614 12624 12626
mp 12618 12622 12627
mp 12581 12617 12628
= 143 12549
imp 12630 89
all 12631
imp 12632 89
= 12589 394
imp 12634 89
all 12635
imp 12636 89
imp 2856 12593
imp 12637 12638
+ 542 394
+ 12640 1
= 12641 17
imp 12642 89
all 12643
imp 12644 89
= 12641 5
imp 12646 89
all 12647
imp 12648 89
imp 123 12649
imp 12645 12650
all 12651
spec 140 12525 2813
spec 12652 127 12653
spec 12639 12600 12654
mp 12538 12655 2813
= 127 12600
imp 2861 2856
spec 125 127 2813
spec 12658 12600 12659
= 1 12549
spec 3 127 2813
refl 12600
law 12663
subst 12661 12600 127 12662 12664
mp 12657 12660 12665
mp 12633 12656 12666
mp 12577 12629 12667
mp 12553 12573 12668
mp 12545 12546 12669
mp 780 12541 12670
intro 12671
= 10970 142
imp 12673 89
all 12674
imp 12675 89
= 12534 1586
imp 12677 89
all 12678
imp 12679 89
= 12589 9891
imp 12681 89
all 12682
imp 12683 89
+ 9891 1
= 12685 5
imp 12686 89
all 12687
imp 12688 89
imp 12689 12593
imp 12684 12690
spec 12652 1620 12653
spec 12691 127 12692
= 12525 1620
= 12533 1
imp 12695 12593
spec 125 12525 2813
spec 12696 1620 12697
= 1 1586
refl 1620
law 12700
subst 12699 1620 12525 2813 12701
mp 12694 12698 12702
mp 12680 12693 12703
= 10760 142
imp 12705 89
all 12706
imp 12707 89
= 10970 9884
imp 12709 89
all 12710
imp 12711 89
= 12685 4886
imp 12713 89
all 12714
imp 12715 89
+ 4886 1
= 12717 5
imp 12718 89
all 12719
imp 12720 89
imp 12721 12689
imp 12716 12722
+ 5027 1
= 12724 17
imp 12725 89
all 12726
imp 12727 89
= 12724 5
imp 12729 89
all 12730
imp 12731 89
imp 123 12732
imp 12728 12733
all 12734
spec 140 1620 2813
spec 12735 761 12736
spec 12723 127 12737
= 2518 394
imp 12739 89
all 12740
imp 12741 89
= 2669 542
imp 12743 89
all 12744
imp 12745 89
= 12685 9893
imp 12747 89
all 12748
imp 12749 89
imp 123 12750
imp 12746 12751
= 3154 549
imp 12753 89
all 12754
imp 12755 89
+ 11836 1
= 12757 10564
imp 12758 89
all 12759
imp 12760 89
imp 123 12761
imp 12756 12762
all 12763
= 3285 127
imp 12765 89
all 12766
imp 12767 89
+ 12007 1
= 12769 163
imp 12770 89
all 12771
imp 12772 89
imp 123 12773
imp 12768 12774
all 12775
all 12776
spec 172 142 2813
spec 12777 142 12778
spec 12764 1 12779
spec 12752 5 12780
spec 107 142 2813
mp 12742 12781 12782
imp 302 294
spec 221 5 2813
spec 12784 1 12785
mp 215 12786 2813
mp 219 12783 12787
mp 12712 12738 12788
= 761 127
= 9884 1
imp 12791 12721
spec 125 761 2813
spec 12792 127 12793
mp 12790 12794 2813
mp 12708 12789 12795
mp 12676 12704 12796
mp 12538 12672 12797
mp 12532 2813 12798
intro 12799
= 2719 142
imp 12801 89
all 12802
imp 12803 89
spec 12802 1 2813
= 10545 12533
+ 1 9893
= 12807 11688
= 9893 142
imp 12808 12809
+ 1 11836
= 12811 13
= 11836 5
imp 12812 12813
all 12814
spec 46 1588 2813
spec 12815 127 12816
spec 12810 142 12817
= 11333 1
+ 9884 1588
+ 4886 9893
= 12821 1
* 394 25
* 542 150
= 12824 1
= 12824 2719
refl 12823
law 12827
subst 12826 25 5 2813 12828
subst 12825 1586 12533 2813 12829
= 1 12824
* 542 128
+ 4886 2719
= 12832 12833
* 549 8
+ 10564 2913
= 12835 12836
all 12837
spec 74 394 2813
spec 12838 17 12839
spec 12834 1 12840
subst 12831 12823 12820 12841 12828
subst 12822 12823 12533 12830 12842
= 11333 12807
= 1 4886
refl 9884
law 12846
subst 12845 9884 142 2813 12847
refl 10545
law 12849
subst 12844 142 9884 12848 12850
subst 12819 12820 12533 12843 12851
mp 12806 12818 12852
mp 12529 12805 12853
intro 12854
mp 12804 2813 12855
intro 12856
gen 12857
mp 122 2813 12858
intro 12859
dne 12860
mp 12532 2813 12861
intro 12862
mp 215 12800 12863
intro 12864
dne 12865
mp 12532 2813 12866
intro 12867
gen 12868
mp 12528 2813 12869
intro 12870
dne 12871
mp 4688 2813 12872
intro 12873
gen 12874
mp 271 2813 12875
intro 12876
dne 12877
intro 12878
intro 12879
gen 12880
gen 12881
gen 12882
mp 1568 12524 12883
intro 12884
mp 1543 2813 2813
intro 12886
intro 12887
mp 1545 2813 12888
intro 12889
dne 12890
mp 298 2813 2813
intro 12892
intro 12893
mp 1542 12891 12894
intro 12895
dne 12896
mp 298 2813 12897
mp 1545 2813 11384
intro 12899
dne 12900
mp 446 2813 12901
imp 527 446
imp 398 12903
all 12904
imp 12905 89
imp 9568 12906
imp 12907 89
imp 12908 89
imp 9689 12909
mp 12908 2813 2813
intro 12911
intro 12912
mp 12910 2813 12913
intro 12914
dne 12915
mp 12905 2813 2813
intro 12917
intro 12918
mp 12907 12916 12919
intro 12920
dne 12921
spec 12904 1 12922
mp 527 12923 2813
mp 446 12924 2813
intro 12925
intro 12926
gen 12927
mp 1549 12902 12928
intro 12929
mp 1552 12898 12930
intro 12931
intro 12932
gen 12933
gen 12934
gen 12935
mp 1559 12885 12936
intro 12937
imp 1514 89
all 12939
imp 12940 89
imp 10757 89
all 12942
imp 12943 89
spec 12942 1 2813
imp 791 10757
imp 766 10784
all 12947
imp 10878 10810
all 12949
all 12950
spec 1518 127 2813
spec 12951 17 12952
spec 12948 5 12953
spec 12946 1 12954
mp 822 12955 2813
mp 1514 12945 12956
intro 12957
mp 12944 2813 12958
intro 12959
gen 12960
mp 1493 2813 12961
intro 12962
dne 12963
mp 12941 2813 12964
intro 12965
gen 12966
mp 1496 11160 12967
intro 12968
dne 12969
mp 1535 2813 12970
intro 12971
= 5 5
imp 206 12973
+ 59 17
= 12975 17
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 201 12980
imp 12981 89
imp 259 12982
imp 12983 89
imp 12974 12984
imp 12985 89
spec 1533 5 2813
intro 3590
mp 12974 2813 12988
mp 12983 12989 11224
intro 12990
mp 12986 12987 12991
intro 12992
mp 1535 2813 12993
intro 12994
mp 207 12972 12995
intro 12996
dne 12997
gen 12998
gen 12999
mp 1537 12938 13000
intro 13001
= 246 183
imp 13003 89
all 13004
imp 13005 89
imp 201 259
imp 13006 13007
imp 123 259
imp 255 13009
all 13010
spec 140 51 2813
spec 13011 208 13012
spec 13008 17 13013
imp 112 250
spec 190 0 2813
spec 13015 1 13016
mp 112 13017 11154
mp 250 13014 13018
mp 821 2813 10352
intro 13020
dne 13021
mp 453 13019 13022
mp 523 8343 13023
mp 8338 13024 8345
intro 13025
dne 13026
intro 13027
mp 1502 2813 13028
mp 453 2813 13022
spec 1505 5 2813
mp 821 2813 10893
intro 13032
dne 13033
mp 819 13031 13034
intro 13035
mp 1507 13030 13036
intro 13037
intro 13038
mp 1511 13029 13039
intro 13040
intro 13041
gen 13042
gen 13043
gen 13044
gen 13045
mp 1519 13002 13046
intro 13047
spec 367 1 2813
mp 259 13049 2813
imp 807 89
all 13051
imp 13052 89
imp 10678 89
all 13054
imp 13055 89
subst 1399 5 208 2813 3590
= 7 183
imp 13058 89
all 13059
imp 13060 89
* 183 1
+ 13062 5
= 13063 142
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13061 13068
imp 13069 89
imp 13070 89
all 13071
spec 330 1 2813
spec 329 17 13073
+ 4992 1
= 13075 394
imp 13076 89
imp 8698 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
+ 598 1
= 13086 542
imp 13087 89
imp 8742 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
spec 13094 1 2813
imp 616 13065
imp 13098 89
spec 13080 5 2813
mp 616 2813 2813
mp 13064 13101 2813
intro 13102
mp 13099 13100 13103
intro 13104
mp 13082 13097 13105
intro 13106
mp 13096 2813 13107
intro 13108
gen 13109
mp 13066 2813 13110
intro 13111
dne 13112
intro 13113
mp 13067 2813 2813
intro 13115
intro 13116
mp 13069 2813 13117
intro 13118
dne 13119
mp 13067 13114 13120
intro 13121
mp 13061 2813 2813
intro 13123
intro 13124
mp 13069 2813 13125
intro 13126
dne 13127
mp 13061 13122 13128
intro 13129
mp 13070 13130 2813
mp 13085 2813 13131
intro 13132
gen 13133
mp 13072 13074 13134
intro 13135
dne 13136
subst 13056 208 5 13057 13137
mp 13053 2813 13138
intro 13139
gen 13140
mp 211 13050 13141
intro 13142
dne 13143
intro 13144
gen 13145
gen 13146
mp 1500 13048 13147
intro 13148
mp 102 2813 9989
spec 92 1 2813
mp 92 2813 13151
intro 2813
intro 13153
gen 13154
mp 1484 13152 13155
intro 13156
mp 1487 13150 13157
intro 13158
gen 13159
mp 1491 13149 13160
intro 13161
spec 229 1 2813
spec 228 0 13163
mp 1479 13164 2813
mp 112 13165 11154
intro 13166
gen 13167
mp 1481 13162 13168
intro 13169
spec 9395 1 9396
mp 1120 2813 2813
intro 13172
intro 13173
mp 1210 2813 13174
intro 13175
dne 13176
mp 1120 13171 13177
subst 1205 1 51 2813 5423
mp 9393 13178 13179
intro 13180
spec 1472 1 2813
mp 1471 13182 2813
mp 1203 13181 13183
intro 13184
intro 13185
gen 13186
mp 1476 13170 13187
intro 13188
spec 1466 1 2813
spec 1465 51 13190
mp 1471 13191 2813
mp 97 13192 9709
intro 13193
gen 13194
mp 1473 13189 13195
intro 13196
imp 294 768
imp 136 13198
spec 229 5 2813
spec 13199 1 13200
imp 207 136
imp 1154 13202
spec 1347 5 2813
spec 13203 1 13204
mp 944 13205 2813
mp 207 13206 2813
mp 123 13201 13207
spec 1347 1 2813
spec 1346 5 13209
mp 298 13210 2813
mp 1340 13211 2813
mp 219 13208 13212
mp 119 2813 13213
intro 13214
subst 119 0 5 4249 2813
intro 13216
= 48 17
imp 13218 89
all 13219
imp 13220 89
spec 1338 5 2813
subst 446 1 0 2813 2813
mp 13221 13222 13223
mp 781 13217 13224
subst 1205 1 5 13225 5423
mp 119 2813 13226
intro 13227
mp 207 13215 13228
intro 13229
dne 13230
mp 119 2813 13231
intro 13232
subst 768 0 1 11220 2813
intro 13234
spec 1338 1 2813
subst 298 5 0 2813 2813
mp 1337 13236 13237
mp 206 13235 13238
mp 119 2813 13239
intro 13240
mp 1340 13233 13241
intro 13242
dne 13243
intro 13244
intro 13245
gen 13246
gen 13247
mp 1467 13197 13248
intro 13249
spec 1453 1 2813
mp 1450 2813 2813
intro 13252
intro 13253
mp 1452 13251 13254
intro 13255
dne 13256
imp 527 89
imp 453 13258
imp 1120 13259
spec 13260 1 2813
mp 1120 13261 2813
mp 409 13262 2813
imp 1154 944
imp 9568 13264
spec 1158 1 2813
spec 1157 5 13266
spec 13265 17 13267
mp 298 13268 2813
mp 9568 13269 2813
mp 446 13263 13270
intro 13271
intro 13272
intro 13273
gen 13274
mp 1445 13172 13275
intro 13276
mp 1448 13257 13277
intro 13278
mp 1417 2813 2813
intro 13280
intro 13281
mp 1456 2813 13282
intro 13283
dne 13284
mp 1417 13279 13285
intro 13286
mp 1456 2813 12894
intro 13288
dne 13289
mp 298 13287 13290
intro 13291
mp 1457 2813 2813
intro 13293
intro 13294
mp 1459 2813 13295
intro 13296
dne 13297
mp 1457 13292 13298
intro 13299
mp 1459 2813 13174
intro 13301
dne 13302
mp 1120 13300 13303
intro 13304
mp 1460 13305 2813
intro 13306
gen 13307
gen 13308
mp 1463 13250 13309
intro 13310
mp 1120 2813 13177
spec 1225 1 2813
spec 1224 5 13313
mp 298 13314 2813
mp 1120 13315 2813
mp 409 13316 2813
mp 1405 13317 2813
intro 13318
intro 13319
intro 13320
gen 13321
mp 1445 13312 13322
intro 13323
intro 13324
mp 1449 2813 13325
spec 1359 1 2813
mp 1120 13327 2813
mp 1212 13328 2813
spec 1429 1 2813
mp 1120 13330 2813
mp 409 13331 2813
mp 298 13332 2813
intro 13333
mp 409 2813 2813
intro 13335
intro 13336
mp 1350 2813 13337
intro 13338
dne 13339
mp 409 13334 13340
intro 13341
mp 1350 2813 13174
intro 13343
dne 13344
mp 1120 13342 13345
intro 13346
mp 1351 2813 2813
intro 13348
intro 13349
mp 1353 2813 13350
intro 13351
dne 13352
mp 1351 13347 13353
intro 13354
mp 1353 2813 12894
intro 13356
dne 13357
mp 298 13355 13358
intro 13359
mp 1354 13360 2813
mp 89 2813 13361
intro 13362
gen 13363
mp 1356 13329 13364
intro 13365
dne 13366
intro 13367
dne 13368
intro 13369
mp 1445 2813 2813
intro 13371
intro 13372
mp 1447 2813 13373
intro 13374
dne 13375
mp 1445 13370 13376
intro 13377
mp 1447 2813 13174
intro 13379
dne 13380
mp 1120 13378 13381
intro 13382
mp 1448 13383 2813
intro 13384
mp 1450 13326 13385
intro 13386
gen 13387
mp 1454 13311 13388
intro 13389
mp 1427 2813 9411
spec 1224 17 13313
mp 446 13392 2813
mp 1120 13393 2813
mp 453 13394 2813
all 13260
= 695 1361
imp 13397 89
all 13398
imp 13399 89
= 592 369
imp 13401 89
all 13402
imp 13403 89
imp 398 89
imp 409 13405
imp 1120 13406
all 13407
imp 9450 89
imp 13408 13409
imp 13404 13410
imp 1120 13411
imp 2598 13412
spec 1422 17 2813
spec 13413 5 13414
mp 1861 13415 2813
mp 1221 13416 2813
mp 13400 13417 2813
mp 13396 13418 2813
mp 1867 13395 13419
intro 13420
intro 13421
intro 13422
gen 13423
mp 1430 13391 13424
intro 13425
mp 1433 9398 13426
intro 13427
intro 13428
intro 13429
intro 13430
intro 13431
gen 13432
gen 13433
mp 1442 13390 13434
intro 13435
= 246 845
imp 13437 89
all 13438
imp 13439 89
imp 1120 259
imp 13440 13441
spec 13011 845 13012
spec 13442 1 13443
spec 117 51 2813
mp 13440 13444 13445
mp 1120 13446 2813
mp 259 13049 13447
imp 219 13258
imp 1120 13449
all 13450
= 592 1243
imp 13452 89
all 13453
imp 13454 89
imp 219 13405
imp 1120 13456
all 13457
imp 13458 13409
imp 13455 13459
imp 2598 13460
spec 1409 17 2813
spec 13461 1 13462
mp 1861 13463 2813
subst 13404 5 208 2813 2813
mp 1374 13464 13465
imp 786 13405
imp 1120 13467
spec 13468 1 2813
mp 1120 13469 2813
subst 1501 17 6 2813 6287
spec 190 1 2813
spec 189 5 13472
mp 219 13473 2813
subst 201 6 17 13471 13474
mp 453 13470 13475
intro 13476
intro 13477
gen 13478
mp 13451 13466 13479
mp 1867 2813 13480
intro 13481
gen 13482
mp 211 13448 13483
intro 13484
dne 13485
intro 13486
intro 13487
intro 13488
intro 13489
gen 13490
gen 13491
mp 1423 13436 13492
intro 13493
= 1249 142
imp 13495 89
all 13496
imp 13497 89
imp 13455 89
imp 13498 13499
imp 13500 89
imp 13501 123
all 13502
imp 13503 1170
imp 1120 13504
all 13505
imp 13506 89
imp 1221 13507
imp 13508 89
imp 1405 13509
imp 13509 1405
imp 13511 89
imp 13510 13512
spec 1394 5 2813
mp 13511 2813 2813
intro 13515
intro 13516
mp 13513 13514 13517
intro 13518
dne 13519
imp 294 13258
imp 1120 13521
spec 13522 1 2813
mp 1120 13523 2813
imp 6597 89
imp 13525 294
spec 1162 5 2813
spec 13526 1 13527
imp 13501 89
all 13529
spec 1289 17 2813
= 592 142
imp 13532 89
all 13533
imp 13534 89
spec 196 127 2813
* 313 313
+ 13537 1
= 13538 142
imp 13539 89
all 13540
imp 13541 89
= 592 13537
imp 13543 89
all 13544
imp 13545 89
* 591 591
= 4335 13547
imp 13548 89
all 13549
imp 13550 89
+ 13547 1
= 13552 5
imp 13553 89
all 13554
imp 13555 89
imp 13556 8848
imp 13551 13557
= 4395 17
imp 13559 89
all 13560
imp 13561 89
= 4395 5
imp 13563 89
all 13564
imp 13565 89
imp 123 13566
imp 13562 13567
all 13568
* 183 183
spec 140 313 2813
spec 13569 13570 13571
spec 13558 127 13572
mp 13546 13573 2813
= 13538 369
imp 13575 89
all 13576
imp 13577 89
= 13552 1361
imp 13579 89
all 13580
imp 13581 89
= 1362 5
imp 13583 89
all 13584
imp 13585 89
imp 13586 13556
imp 13582 13587
* 593 593
+ 13589 1
= 13590 17
imp 13591 89
all 13592
imp 13593 89
= 13590 5
imp 13595 89
all 13596
imp 13597 89
imp 123 13598
imp 13594 13599
all 13600
* 1 1
spec 140 13570 2813
spec 13601 13602 13603
spec 13588 127 13604
= 13552 69
imp 13606 89
all 13607
imp 13608 89
imp 6607 13609
imp 6603 13610
= 4335 127
imp 13612 89
all 13613
imp 13614 89
+ 6401 1
= 13616 163
imp 13617 89
all 13618
imp 13619 89
imp 123 13620
imp 13615 13621
all 13622
= 4395 127
imp 13624 89
all 13625
imp 13626 89
* 2078 17
+ 13628 1
= 13629 163
imp 13630 89
all 13631
imp 13632 89
imp 123 13633
imp 13627 13634
all 13635
all 13636
spec 172 183 2813
spec 13637 1 13638
spec 13623 183 13639
spec 13611 1 13640
imp 136 6607
imp 1294 13642
= 4335 17
imp 13644 89
all 13645
imp 13646 89
imp 123 8848
imp 13647 13648
all 13649
spec 140 183 2813
spec 13650 5 13651
spec 13643 1 13652
mp 9241 13653 2813
= 1249 394
imp 13655 89
all 13656
imp 13657 89
= 4335 1243
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13658 13663
imp 13664 89
imp 13665 136
spec 13666 1 2813
mp 13501 13667 2813
mp 123 13654 13668
mp 6597 13641 13669
mp 6597 13670 13669
mp 13578 13605 13671
mp 13498 2813 2813
intro 13673
intro 13674
mp 13500 2813 13675
intro 13676
dne 13677
mp 13498 13672 13678
mp 13542 13574 13679
mp 13535 13536 13680
mp 89 2813 13681
intro 13682
gen 13683
mp 13530 13531 13684
intro 13685
dne 13686
intro 13687
mp 1160 13528 13688
mp 219 13524 13689
mp 446 13690 2813
intro 13691
intro 13692
intro 13693
gen 13694
mp 13506 9398 13695
intro 13696
mp 13509 13520 13697
intro 13698
intro 13699
intro 13700
gen 13701
gen 13702
mp 1410 13494 13703
intro 13704
imp 1377 89
all 13706
spec 1289 5 2813
imp 6597 1212
imp 1861 13709
imp 1154 13710
spec 1225 5 2813
spec 13711 17 13712
mp 9568 13713 2813
mp 1221 13714 2813
= 695 183
imp 13716 89
all 13717
imp 13718 89
imp 201 6597
imp 13719 13720
spec 6610 208 6611
spec 13721 17 13722
imp 136 7620
spec 190 5 2813
spec 13724 1 13725
imp 13501 136
spec 13727 1 2813
mp 1377 13728 2813
mp 123 13726 13729
mp 188 13723 13730
imp 13501 786
spec 1319 17 2813
mp 1861 2813 2813
intro 13734
intro 13735
mp 1866 2813 13736
intro 13737
dne 13738
mp 1861 13733 13739
spec 13732 1 13740
mp 1377 13741 2813
mp 453 13731 13742
mp 2029 13715 13743
mp 1867 13744 2813
mp 89 2813 13745
intro 13746
gen 13747
mp 13707 13708 13748
intro 13749
dne 13750
intro 13751
intro 13752
intro 13753
gen 13754
mp 1386 13312 13755
intro 13756
intro 13757
mp 1390 2813 13758
imp 13665 123
all 13760
imp 13761 13258
imp 1120 13762
spec 13763 1 2813
imp 9394 1120
imp 259 13765
spec 225 51 2813
spec 13766 1 13767
spec 1343 1 2813
spec 1342 17 13769
= 64 17
spec 444 5 2813
subst 8988 59 17 2813 9481
mp 13771 13772 13773
intro 13774
mp 446 13770 13775
spec 13442 17 13443
mp 13440 13777 13445
mp 1861 13778 2813
mp 523 8343 13779
mp 8338 13780 8345
intro 13781
mp 1760 13776 13782
mp 206 13783 11156
intro 13784
mp 8340 11155 13785
mp 259 13768 13786
imp 6597 769
spec 204 5 2813
spec 13788 17 13789
mp 2029 13790 2813
subst 1424 51 1 13179 5425
subst 5403 59 5 13792 5428
subst 768 59 17 2813 13793
mp 1714 13791 13794
intro 13795
refl 51
law 13797
subst 1203 51 1 2813 13798
mp 1203 13796 13799
intro 13800
mp 9394 13787 13801
mp 1120 13764 13802
= 1362 142
imp 13804 89
all 13805
imp 13806 89
* 127 127
+ 13808 1
= 13809 394
imp 13810 89
all 13811
imp 13812 89
imp 13813 13666
= 1362 542
imp 13815 89
all 13816
imp 13817 89
= 1249 542
imp 13819 89
all 13820
imp 13821 89
= 4395 1243
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13822 13827
imp 13828 89
imp 13829 123
imp 13818 13830
all 13831
spec 1381 127 2813
spec 13832 5 13833
spec 13814 1 13834
all 789
imp 13836 89
= 1362 378
imp 13838 89
all 13839
imp 13840 89
= 13809 751
imp 13842 89
all 13843
imp 13844 89
= 10857 5
imp 13846 89
all 13847
imp 13848 89
= 13809 5
imp 13850 89
all 13851
imp 13852 89
imp 13849 13853
imp 13845 13854
* 142 142
+ 13856 1
= 13857 17
imp 13858 89
all 13859
imp 13860 89
= 13857 5
imp 13862 89
all 13863
imp 13864 89
imp 123 13865
imp 13861 13866
all 13867
spec 140 369 2813
spec 13868 69 13869
spec 13855 127 13870
= 128 142
imp 13872 89
all 13873
imp 13874 89
= 13809 761
imp 13876 89
all 13877
imp 13878 89
imp 136 13879
imp 13875 13880
= 143 394
imp 13882 89
all 13883
imp 13884 89
= 162 1586
imp 13886 89
all 13887
imp 13888 89
imp 123 13889
imp 13885 13890
all 13891
= 10760 163
imp 13893 89
all 13894
imp 13895 89
imp 123 13896
imp 2963 13897
all 13898
all 13899
spec 172 5 2813
spec 13900 17 13901
spec 13892 5 13902
spec 13881 5 13903
imp 132 89
imp 665 89
imp 13906 393
spec 221 17 2813
spec 13907 5 13908
mp 13905 13909 2813
mp 405 13904 13910
mp 10218 13911 10236
mp 13841 13871 13912
= 69 127
imp 10909 13849
spec 125 69 2813
spec 13915 127 13916
mp 13914 13917 2813
mp 13837 13913 13918
mp 13807 13835 13919
mp 13501 13920 2813
intro 13921
gen 13922
mp 13503 13803 13923
mp 446 13924 13775
mp 89 2813 13925
intro 13926
all 13727
spec 13763 5 2813
mp 1221 13929 2813
= 13809 142
imp 13931 89
all 13932
imp 13933 89
= 13857 394
imp 13935 89
all 13936
imp 13937 89
imp 13665 665
imp 13938 13939
spec 13832 17 13833
spec 13940 1 13941
= 13809 378
imp 13943 89
all 13944
imp 13945 89
= 13857 751
imp 13947 89
all 13948
imp 13949 89
imp 13849 13865
imp 13950 13951
* 394 394
+ 13953 1
= 13954 17
imp 13955 89
all 13956
imp 13957 89
= 13954 5
imp 13959 89
all 13960
imp 13961 89
imp 123 13962
imp 13958 13963
all 13964
spec 140 1361 2813
spec 13965 69 13966
spec 13952 127 13967
= 143 142
imp 13969 89
all 13970
imp 13971 89
= 13857 761
imp 13973 89
all 13974
imp 13975 89
imp 665 13976
imp 13972 13977
= 10760 1586
imp 13979 89
all 13980
imp 13981 89
imp 123 13982
imp 12742 13983
all 13984
= 2669 127
imp 13986 89
all 13987
imp 13988 89
= 12685 163
imp 13990 89
all 13991
imp 13992 89
imp 123 13993
imp 13989 13994
all 13995
all 13996
spec 172 17 2813
spec 13997 17 13998
spec 13985 17 13999
spec 13978 5 14000
mp 8454 14001 8456
mp 132 14002 2813
mp 13946 13968 14003
mp 13837 14004 13918
mp 13934 13942 14005
mp 13501 14006 2813
intro 14007
gen 14008
mp 13928 13930 14009
mp 9568 14010 2813
mp 89 2813 14011
intro 14012
mp 215 13927 14013
intro 14014
dne 14015
mp 89 2813 14016
intro 14017
gen 14018
mp 297 2813 14019
intro 14020
dne 14021
intro 14022
mp 409 14023 13340
intro 14024
mp 1120 14025 13345
intro 14026
mp 1351 14027 13353
intro 14028
mp 298 14029 13358
intro 14030
mp 1354 14031 2813
mp 89 2813 14032
intro 14033
gen 14034
mp 1356 13329 14035
intro 14036
dne 14037
intro 14038
dne 14039
intro 14040
mp 1386 2813 2813
intro 14042
intro 14043
mp 1388 2813 14044
intro 14045
dne 14046
mp 1386 14041 14047
intro 14048
mp 1388 2813 13174
intro 14050
dne 14051
mp 1120 14049 14052
intro 14053
mp 1389 14054 2813
intro 14055
mp 1391 13759 14056
intro 14057
gen 14058
mp 1395 13705 14059
intro 14060
spec 1162 1 2813
spec 1161 5 14062
= 695 127
imp 14064 89
all 14065
imp 14066 89
spec 196 17 2813
+ 1243 1
= 14069 127
imp 14070 89
all 14071
imp 14072 89
= 592 13570
imp 14074 89
all 14075
imp 14076 89
+ 13570 1
= 14078 5
imp 14079 89
all 14080
imp 14081 89
imp 14082 6607
imp 14077 14083
* 208 208
spec 13650 14085 13651
spec 14084 17 14086
mp 1374 2813 2813
intro 14088
intro 14089
mp 1376 2813 14090
intro 14091
dne 14092
mp 1374 14087 14093
= 14069 1361
imp 14095 89
all 14096
imp 14097 89
= 14078 13808
imp 14099 89
all 14100
imp 14101 89
imp 13853 14082
imp 14102 14103
= 13538 17
imp 14105 89
all 14106
imp 14107 89
= 13538 5
imp 14109 89
all 14110
imp 14111 89
imp 123 14112
imp 14108 14113
all 14114
spec 140 14085 2813
spec 14115 369 14116
spec 14104 17 14117
= 14078 163
imp 14119 89
all 14120
imp 14121 89
imp 201 14122
imp 2029 14123
* 313 17
+ 14125 1
= 14126 761
imp 14127 89
all 14128
imp 14129 89
imp 123 14130
imp 8090 14131
all 14132
* 591 17
+ 14134 1
= 14135 163
imp 14136 89
all 14137
imp 14138 89
imp 123 14139
imp 1294 14140
all 14141
all 14142
spec 172 208 2813
spec 14143 5 14144
spec 14133 208 14145
spec 14124 5 14146
mp 409 14147 2813
mp 409 14148 2813
mp 14098 14118 14149
mp 1366 14150 2813
mp 14073 14094 14151
mp 14067 14068 14152
intro 14153
mp 1349 14063 14154
intro 14155
intro 14156
gen 14157
gen 14158
gen 14159
mp 1382 14061 14160
intro 14161
spec 1332 1 2813
mp 1120 14163 2813
mp 1212 14164 2813
imp 453 89
imp 1120 14166
imp 14167 89
imp 14168 89
imp 446 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
spec 14172 1 2813
spec 1342 5 13769
mp 298 14176 2813
= 0 5
spec 8341 5 8342
spec 13442 5 13443
mp 13440 14180 13445
mp 1221 14181 2813
mp 255 14179 14182
mp 14178 14183 4249
intro 14184
mp 1340 14177 14185
mp 206 14186 11156
intro 14187
mp 8340 11155 14188
mp 259 13768 14189
mp 1203 2813 13799
intro 14191
mp 9394 14190 14192
mp 1120 2813 14193
spec 225 1 2813
spec 224 5 14195
mp 1340 13211 14185
mp 219 14196 14197
mp 1321 14198 2813
mp 409 14194 14199
intro 14200
mp 1351 12892 14201
intro 14202
mp 1354 14175 14203
intro 14204
intro 14205
mp 1321 2813 2813
intro 14207
intro 14208
mp 1323 2813 14209
intro 14210
dne 14211
mp 1321 14206 14212
intro 14213
mp 1204 2813 2813
intro 14215
intro 14216
mp 1323 2813 14217
intro 14218
dne 14219
mp 1204 14214 14220
intro 14221
mp 1324 2813 2813
intro 14223
intro 14224
mp 1326 2813 14225
intro 14226
dne 14227
mp 1324 14222 14228
intro 14229
mp 1326 2813 12894
intro 14231
dne 14232
mp 298 14230 14233
intro 14234
mp 1327 14235 2813
mp 14174 2813 14236
intro 14237
gen 14238
mp 1329 14165 14239
intro 14240
dne 14241
intro 14242
intro 14243
gen 14244
mp 1360 14162 14245
intro 14246
all 829
imp 14248 89
= 128 163
imp 14250 89
all 14251
imp 14252 89
= 143 161
imp 14254 89
all 14255
imp 14256 89
= 162 5
imp 14258 89
all 14259
imp 14260 89
imp 14261 665
imp 14257 14262
imp 123 2856
imp 3464 14264
all 14265
spec 140 17 2813
spec 14266 70 14267
spec 14263 5 14268
= 143 761
imp 14270 89
all 14271
imp 14272 89
imp 259 14273
spec 289 17 2813
spec 14274 1 14275
mp 259 14276 11159
mp 14253 14269 14277
imp 11591 14261
spec 125 70 2813
spec 14279 5 14280
mp 839 14281 2813
mp 14249 14278 14282
intro 14283
= 163 268
subst 14285 1 0 2813 9677
subst 11591 10698 0 10713 14286
subst 768 70 0 14287 11604
mp 781 2813 14288
intro 14289
mp 207 14284 14290
mp 132 2813 14291
intro 14292
gen 14293
mp 943 2813 14294
intro 14295
dne 14296
intro 14297
intro 14298
gen 14299
gen 14300
mp 1348 14247 14301
intro 14302
mp 206 2813 13238
intro 14304
intro 14305
intro 14306
gen 14307
gen 14308
mp 1344 14303 14309
intro 14310
spec 49 1 2813
= 1 10910
refl 48
law 14314
subst 14313 48 5 2813 14315
subst 768 48 0 14312 14316
mp 781 2813 14317
intro 14318
gen 14319
mp 1336 2813 14320
intro 14321
dne 14322
intro 14323
gen 14324
mp 1339 14311 14325
intro 14326
imp 1399 89
imp 14328 89
imp 1204 14329
imp 14330 89
imp 14331 89
imp 446 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
spec 14335 1 2813
mp 1321 14215 2813
intro 14339
mp 1324 12892 14340
intro 14341
mp 1327 14338 14342
intro 14343
mp 14337 2813 14344
intro 14345
dne 14346
intro 14347
intro 14348
gen 14349
mp 1208 13172 14350
intro 14351
mp 1211 2813 14352
intro 14353
dne 14354
intro 14355
intro 14356
gen 14357
mp 1333 14327 14358
intro 14359
imp 1377 453
imp 1861 14361
spec 1316 5 2813
spec 14362 1 14363
mp 1221 14364 2813
mp 1268 14365 2813
intro 14366
gen 14367
intro 14368
gen 14369
mp 1320 14360 14370
intro 14371
imp 302 453
spec 589 5 2813
spec 14373 1 14374
= 1362 17
imp 14376 89
all 14377
imp 14378 89
= 184 1361
imp 14380 89
all 14381
imp 14382 89
= 695 13808
imp 14384 89
all 14385
imp 14386 89
imp 13853 6597
imp 14387 14388
spec 6610 369 6611
spec 14389 5 14390
spec 1312 5 2813
mp 1221 14392 2813
mp 14383 14391 14393
= 1362 369
imp 14395 89
all 14396
imp 14397 89
= 13809 1361
imp 14399 89
all 14400
imp 14401 89
imp 13586 13853
imp 14402 14403
spec 13868 13602 13869
spec 14404 5 14405
= 13809 69
imp 14407 89
all 14408
imp 14409 89
imp 136 14410
imp 132 14411
spec 13900 1 13901
spec 170 5 14413
spec 14412 1 14414
mp 123 14415 2813
mp 123 14416 2813
mp 14398 14406 14417
mp 1261 2813 2813
intro 14419
intro 14420
mp 1267 2813 14421
intro 14422
dne 14423
mp 1261 14418 14424
mp 14379 14394 14425
mp 8298 8299 14426
intro 14427
mp 215 14375 14428
intro 14429
intro 14430
gen 14431
gen 14432
mp 1317 14372 14433
intro 14434
+ 1953 1
= 14436 369
imp 14437 89
all 14438
imp 14439 89
= 7 1953
imp 14441 89
all 14442
imp 14443 89
= 184 6488
imp 14445 89
all 14446
imp 14447 89
+ 6488 1
= 14449 5
imp 14450 89
all 14451
imp 14452 89
imp 14453 201
imp 14448 14454
s 55
spec 9244 14456 9245
spec 14455 13602 14457
= 208 14456
= 6 1
imp 14460 201
spec 125 208 2813
spec 14461 14456 14462
= 1 1953
= 1953 1
spec 15 1 2813
spec 14 51 14466
+ 5 51
= 1 14468
= 14468 1
s 8257
s 11606
= 14472 208
add0 1
law 14474
refl 14471
law 14476
subst 14473 8257 1 14475 14477
addS 1 0
law 14479
subst 14470 14471 208 14478 14480
refl 8275
law 14482
subst 14469 8275 208 14481 14483
= 1953 208
spec 56 1 2813
refl 14456
law 14487
subst 14485 55 1 14486 14488
subst 14465 208 8275 14484 14489
subst 14465 8275 246 14467 14490
subst 14464 14456 246 14491 14488
subst 14460 8275 246 14467 14484
subst 14460 246 14456 14492 14493
mp 14459 14463 14494
mp 14444 14458 14495
= 14449 1361
imp 14497 89
all 14498
imp 14499 89
imp 13586 14453
imp 14500 14501
+ 6896 1
= 14503 17
imp 14504 89
all 14505
imp 14506 89
= 14503 5
imp 14508 89
all 14509
imp 14510 89
imp 123 14511
imp 14507 14512
all 14513
spec 140 14456 2813
spec 14514 13602 14515
spec 14502 13602 14516
= 14449 69
imp 14518 89
all 14519
imp 14520 89
imp 123 14521
imp 255 14522
imp 1221 14523
= 14449 163
imp 14525 89
all 14526
imp 14527 89
imp 123 14528
imp 255 14529
imp 1861 14530
all 14531
all 14532
spec 1306 51 2813
spec 14533 1 14534
spec 14532 1 14535
spec 14524 1 14536
mp 1120 14537 2813
mp 259 14538 13447
spec 107 1 2813
mp 107 14539 14540
mp 14440 14517 14541
= 13602 13602
= 369 1
imp 14544 13586
spec 125 13602 2813
spec 14545 13602 14546
refl 13602
law 14548
mp 14543 14547 14549
mp 1253 14542 14550
mp 14440 14496 14551
intro 14552
gen 14553
mp 1313 14435 14554
intro 14555
= 1296 14134
imp 14557 89
all 14558
imp 14559 89
* 593 127
= 2328 14561
imp 14562 89
all 14563
imp 14564 89
+ 14561 1
= 14566 5
imp 14567 89
all 14568
imp 14569 89
= 2328 5
imp 14571 89
all 14572
imp 14573 89
imp 14570 14574
imp 14565 14575
= 5558 17
imp 14577 89
all 14578
imp 14579 89
= 5558 5
imp 14581 89
all 14582
imp 14583 89
imp 123 14584
imp 14580 14585
all 14586
s 163
spec 140 14588 2813
spec 14587 4992 14589
spec 14576 70 14590
+ 161 51
+ 14592 1
= 14593 14134
imp 14594 89
all 14595
imp 14596 89
= 1296 14592
imp 14598 89
all 14599
imp 14600 89
+ 2326 51
= 2328 14602
imp 14603 89
all 14604
imp 14605 89
+ 14602 1
= 14607 5
imp 14608 89
all 14609
imp 14610 89
imp 14611 14574
imp 14606 14612
+ 163 51
spec 14587 14614 14589
spec 14613 4992 14615
= 14588 14614
= 1295 1
imp 14618 14574
spec 125 14588 2813
spec 14619 14614 14620
+ 51 8195
= 1 14592
= 14592 1
+ 8195 51
+ 945 1
+ 1 945
= 14626 14627
spec 15 8195 2813
spec 14628 51 14629
= 14592 8275
refl 14614
law 14632
subst 14631 163 8195 8364 14633
subst 14624 14625 14622 14630 14634
subst 14623 14614 14622 14635 14633
+ 945 51
= 1 14637
= 14637 1
+ 8195 0
s 14640
+ 945 0
s 14642
= 14643 208
add0 8195
law 14645
refl 14641
law 14647
subst 14644 14640 8195 14646 14648
addS 8195 0
law 14650
subst 14639 14641 8196 14649 14651
refl 14625
law 14653
subst 14638 14625 8196 14652 14654
= 1295 208
refl 14588
law 14657
subst 14656 163 8195 8364 14658
subst 14618 8196 14625 14655 14659
subst 14618 14625 14622 14630 14660
subst 14618 14622 14614 14636 14661
mp 14617 14621 14662
mp 14601 14616 14663
+ 161 17
+ 14665 1
= 14666 14134
imp 14667 89
all 14668
imp 14669 89
= 14593 14665
imp 14671 89
all 14672
imp 14673 89
+ 2326 127
= 14607 14675
imp 14676 89
all 14677
imp 14678 89
+ 14675 1
= 14680 5
imp 14681 89
all 14682
imp 14683 89
imp 14684 14611
imp 14679 14685
+ 5556 51
+ 14687 1
= 14688 17
imp 14689 89
all 14690
imp 14691 89
= 14688 5
imp 14693 89
all 14694
imp 14695 89
imp 123 14696
imp 14692 14697
all 14698
+ 163 5
spec 140 14614 2813
spec 14699 14700 14701
spec 14686 4992 14702
= 162 161
imp 14704 89
all 14705
imp 14706 89
+ 2326 1
= 14708 2326
imp 14709 89
all 14710
imp 14711 89
+ 2326 5
= 14607 14713
imp 14714 89
all 14715
imp 14716 89
imp 259 14717
imp 14712 14718
+ 5556 1
= 14720 5556
imp 14721 89
all 14722
imp 14723 89
+ 5556 17
+ 14725 1
+ 5556 5
= 14726 14727
imp 14728 89
all 14729
imp 14730 89
imp 123 14731
imp 14724 14732
all 14733
* 549 394
+ 14735 1
= 14736 127
imp 14737 89
all 14738
imp 14739 89
+ 14735 17
+ 14741 1
= 14742 150
imp 14743 89
all 14744
imp 14745 89
imp 123 14746
imp 14740 14747
all 14748
all 14749
spec 159 163 2813
spec 14750 163 14751
spec 14734 51 14752
spec 14719 5 14753
spec 107 163 2813
mp 14707 14754 14755
mp 255 14756 2813
mp 14674 14703 14757
= 14700 4992
= 14665 1
imp 14760 14684
spec 125 14700 2813
spec 14761 4992 14762
+ 5 8195
= 1 14134
= 14134 1
* 5712 5
* 5768 17
= 14768 1
+ 1952 163
+ 6487 161
= 14771 1
+ 5 163
+ 17 161
= 14774 25
refl 14773
law 14776
subst 14775 163 8195 8364 14777
+ 1 161
= 14771 14779
spec 56 5 2813
refl 14770
law 14782
subst 14780 1952 5 14781 14783
subst 14772 14773 14764 14778 14784
* 5768 1
+ 55 1620
= 14786 14787
+ 51 5
* 14789 1
+ 55 59
= 14790 14791
all 14792
spec 80 51 2813
spec 14793 127 14794
spec 14788 5 14795
subst 14769 14770 14764 14785 14796
= 14134 2552
= 591 1
spec 11689 51 11690
= 1 5780
= 5780 1
+ 142 0
s 14803
= 14804 208
refl 5747
law 14806
subst 14805 5458 127 10710 14807
addS 127 0
law 14809
subst 14802 5747 313 14808 14810
refl 5743
law 14812
subst 14801 5743 313 14811 14813
subst 14799 5743 5712 14800 14814
refl 4992
law 14816
subst 14798 313 5712 14815 14817
subst 14766 14767 14764 14797 14818
subst 14765 4992 14764 14819 14817
+ 8195 5
spec 14628 5 14629
= 14665 42
refl 14700
law 14824
subst 14823 163 8195 8364 14825
subst 14760 14821 14764 14822 14826
subst 14760 14764 4992 14820 14827
mp 14759 14763 14828
mp 14670 14758 14829
mp 14597 14664 14830
mp 14560 14591 14831
= 4335 142
imp 14833 89
all 14834
imp 14835 89
= 14566 761
imp 14837 89
all 14838
imp 14839 89
imp 136 14840
imp 14836 14841
= 4395 394
imp 14843 89
all 14844
imp 14845 89
= 13629 1586
imp 14847 89
all 14848
imp 14849 89
imp 123 14850
imp 14846 14851
all 14852
* 2470 17
+ 14854 1
= 14855 163
imp 14856 89
all 14857
imp 14858 89
imp 123 14859
imp 4457 14860
all 14861
all 14862
spec 172 313 2813
spec 14863 17 14864
spec 14853 5 14865
spec 14842 1 14866
mp 1294 14867 2813
mp 123 14868 2813
mp 14139 14832 14869
intro 14870
intro 14871
intro 14872
gen 14873
gen 14874
gen 14875
gen 14876
mp 1307 14556 14877
intro 14878
= 1249 183
imp 14880 89
all 14881
imp 14882 89
= 7347 1243
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14883 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 1289 14893
all 14894
= 1249 0
imp 14896 89
all 14897
imp 14898 89
= 246 1243
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14899 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
ind 1289
spec 14907 0 2813
mp 1240 14911 2813
intro 14912
mp 14909 14910 14913
= 1249 591
imp 14915 89
all 14916
imp 14917 89
+ 2089 1
= 14919 1243
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14918 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 1377 14929
spec 1285 5 2813
spec 14930 1 14931
mp 1268 14932 2813
mp 1283 2813 14933
intro 14934
gen 14935
mp 1288 2813 14936
intro 14937
dne 14938
intro 14939
gen 14940
mp 14895 14914 14941
mp 1290 14879 14942
intro 14943
= 14069 183
imp 14945 89
all 14946
imp 14947 89
* 7633 7633
= 7347 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
spec 1281 208 2813
* 1974 1974
= 7 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14082 14963
imp 14964 89
= 8 13570
imp 14966 89
all 14967
imp 14968 89
= 1243 1
imp 14969 14970
imp 14082 14971
spec 229 14085 2813
spec 14972 6 14973
= 1273 5
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
= 8 313
imp 14980 89
all 14981
imp 14982 89
imp 14979 14983
spec 1162 6 2813
spec 14984 14085 14985
mp 14888 14986 2813
mp 14948 14974 14987
mp 1265 2813 2813
intro 14989
intro 14990
mp 1267 2813 14991
intro 14992
dne 14993
mp 1265 14988 14994
spec 1256 208 2813
subst 14965 14085 6 14995 14996
mp 14956 14957 14997
intro 14998
mp 1283 2813 14999
intro 15000
spec 1281 1 2813
= 25 183
imp 15003 89
all 15004
imp 15005 89
imp 136 13586
imp 1366 15007
= 13809 17
imp 15009 89
all 15010
imp 15011 89
imp 123 13853
imp 15012 15013
all 15014
spec 140 13602 2813
spec 15015 5 15016
spec 15008 6 15017
mp 1261 15018 14424
spec 117 5 2813
mp 15006 15019 15020
mp 14883 2813 15021
mp 14887 15022 2813
intro 15023
mp 14890 15002 15024
intro 15025
mp 1283 2813 15026
intro 15027
mp 14888 15001 15028
intro 15029
dne 15030
intro 15031
gen 15032
gen 15033
mp 1286 14944 15034
intro 15035
spec 107 13602 2813
mp 1253 2813 15037
spec 1247 1 2813
mp 1247 15038 15039
intro 15040
gen 15041
mp 1257 15036 15042
intro 15043
s 13602
+ 1 1
+ 15045 15046
= 15047 14085
spec 1245 15046 2813
+ 5 5
+ 1241 15050
= 15051 1
+ 1 13602
+ 1 15053
+ 51 15054
= 1 1243
* 246 246
* 14789 14789
= 15058 1
+ 246 15053
+ 14789 1
+ 51 8
= 15061 15062
all 15063
spec 23 51 2813
spec 15064 1 15065
spec 15063 15053 15066
* 51 246
* 1 246
+ 15068 15069
* 51 14789
* 5 14789
+ 15071 15072
= 15073 1
+ 246 15069
+ 14789 15072
= 15076 15061
= 15072 1
+ 52 13602
* 5 51
+ 15080 369
+ 1 369
= 15081 15082
spec 53 1 2813
refl 15079
law 15085
subst 15083 52 1 15084 15086
* 5 246
+ 15080 59
= 15088 15089
spec 74 1 2813
spec 73 51 15091
spec 15090 1 15092
subst 15078 15079 15053 15087 15093
refl 15075
law 15095
subst 15077 15069 15053 15094 15096
+ 1 15072
= 15073 15098
= 15071 1
+ 1233 55
+ 1233 1952
= 15102 1
+ 51 55
+ 51 1952
= 15105 246
refl 15104
law 15107
subst 15106 55 1 14486 15108
+ 1 1952
= 15102 15110
refl 15101
law 15112
subst 15111 1233 51 8248 15113
subst 15103 15104 246 15109 15114
= 15068 15101
* 51 8
+ 1952 55
= 15117 15118
all 15119
spec 74 51 2813
spec 15120 51 15121
spec 15116 1 15122
subst 15100 15101 246 15115 15123
refl 15070
law 15125
subst 15099 15068 246 15124 15126
subst 15074 15075 15060 15097 15127
spec 14793 1 14794
spec 14792 246 15129
subst 15059 15070 15060 15128 15130
subst 15059 15060 15055 15067 15131
* 246 208
* 14789 6
= 15134 14790
refl 15133
law 15136
subst 15135 208 246 14493 15137
* 1 6
= 1243 15139
refl 14085
law 15141
subst 15140 208 246 14493 15142
subst 14970 15133 15057 15138 15143
subst 14970 15057 15055 15132 15144
subst 15056 14085 15055 15145 15142
+ 51 13602
+ 15147 15046
+ 51 369
+ 15149 15050
= 15150 1
+ 13602 15046
+ 51 15152
+ 369 15050
+ 51 15154
= 15155 246
= 15154 1
+ 13602 1
+ 1 15158
+ 369 5
+ 5 15160
= 15161 8
= 1249 15082
spec 15 13602 2813
spec 15163 1 15164
refl 15159
law 15166
subst 15162 15158 15053 15165 15167
+ 369 8
+ 5 1249
= 15169 15170
+ 1361 8
+ 5 1362
= 15172 15173
all 15174
spec 34 13602 2813
spec 15175 1 15176
spec 15171 1 15177
subst 15157 15159 15054 15168 15178
refl 15153
law 15180
subst 15156 15152 15054 15179 15181
+ 15149 1
+ 51 1249
= 15183 15184
spec 15064 13602 15065
spec 15185 15046 15186
subst 15151 15153 15055 15182 15187
+ 1 15050
= 15051 15189
= 1241 1
+ 13602 51
spec 15163 51 15164
+ 369 51
= 1 15194
= 15194 1
+ 13602 0
s 15197
+ 369 0
s 15199
= 15200 208
add0 13602
law 15202
refl 15198
law 15204
subst 15201 15197 13602 15203 15205
addS 13602 0
law 15207
subst 15196 15198 15045 15206 15208
refl 15192
law 15210
subst 15195 15192 15045 15209 15211
subst 15191 15192 15147 15193 15212
refl 15047
law 15214
subst 15190 15045 15147 15213 15215
subst 15052 15148 15055 15188 15216
subst 15052 15055 14085 15146 15217
mp 15048 15049 15218
intro 15219
gen 15220
mp 1248 15044 15221
intro 15222
+ 1227 0
= 15224 0
spec 1230 0 2813
= 15224 1
+ 0 0
add0 0
law 15229
= 15224 8257
mul0 0
law 15232
refl 15224
law 15234
subst 15231 1227 0 15233 15235
subst 15227 15228 0 15230 15236
mp 15225 15226 15237
intro 15238
mp 1232 2813 15239
= 8233 1233
spec 1235 0 2813
= 8233 1
= 1 1233
refl 1233
law 15245
subst 15244 1233 51 8248 15246
subst 15243 51 1233 15247 8237
mp 15241 15242 15248
intro 15249
mp 1237 15240 15250
intro 15251
mp 1240 15223 15252
intro 15253
imp 6867 89
imp 769 1212
imp 15255 15256
imp 1154 15257
spec 1216 5 2813
spec 15258 1 15259
mp 944 15260 2813
mp 1221 9397 2813
mp 9392 15262 9405
intro 15263
mp 1202 15261 15264
spec 13788 1 13789
mp 201 15266 2813
mp 202 15265 15267
intro 15268
intro 15269
intro 15270
gen 15271
gen 15272
mp 1226 15254 15273
intro 15274
mp 1202 9391 2813
mp 119 2813 15276
intro 15277
intro 15278
intro 15279
intro 15280
gen 15281
gen 15282
mp 1217 15275 15283
intro 15284
imp 1169 89
= 1 1175
imp 15287 89
= 1111 127
imp 15289 89
all 15290
imp 15291 89
imp 944 1115
imp 1185 15293
all 15294
spec 1158 845 2813
spec 15295 1 15296
spec 15294 17 15297
* 845 6
= 15299 1
spec 1113 6 2813
* 845 183
= 15302 1
s 1175
+ 1187 1
= 15305 5
imp 15306 89
all 15307
imp 15308 89
= 8 1187
imp 15310 89
all 15311
imp 15312 89
spec 228 15304 13163
spec 281 15304 10322
mp 1192 15315 2813
mp 15313 15314 15316
= 1175 1
imp 15318 89
+ 1165 1
= 15320 5
imp 15321 89
all 15322
imp 15323 89
* 845 127
+ 15325 51
+ 15326 1
= 15327 5
imp 15328 89
all 15329
imp 15330 89
= 1165 1
imp 15332 89
s 15326
+ 15334 1
= 15335 5
imp 15336 89
all 15337
imp 15338 89
imp 15333 15339
imp 15331 15340
spec 225 1175 2813
spec 15341 1 15342
spec 1161 1175 14062
mp 15286 15344 2813
mp 15324 15343 15345
= 1 1165
refl 1175
law 15348
subst 15347 1175 1 2813 15349
mp 15287 2813 15350
intro 15351
mp 15319 15346 15352
mp 15309 15317 15353
subst 1205 1 15304 15354 5423
+ 51 15050
+ 51 15356
= 1 1187
= 1187 1
+ 15356 51
+ 17 17
+ 51 15361
+ 15362 51
= 15363 1
+ 15050 51
+ 51 15365
+ 15361 51
+ 51 15367
= 15368 246
= 15367 1
+ 5 14789
+ 17 246
+ 51 25
= 15372 15373
+ 127 8
+ 5 128
= 15375 15376
all 15377
spec 34 5 2813
spec 15378 51 15379
spec 15374 5 15380
+ 5 14468
+ 17 5738
= 15383 25
spec 10831 51 10832
refl 15382
law 15386
subst 15384 14468 14789 15385 15387
+ 15361 1
+ 17 25
= 15389 15390
= 174 15375
all 15392
spec 23 5 2813
spec 15393 5 15394
spec 15391 51 15395
subst 15370 15382 15371 15388 15396
subst 15370 15371 15356 15381 15397
refl 15366
law 15399
subst 15369 15365 15356 15398 15400
+ 15362 1
+ 51 15389
= 15402 15403
spec 15064 15050 15065
spec 15404 51 15405
subst 15364 15366 15357 15401 15406
s 15356
= 1 15363
+ 15356 0
s 15410
+ 15362 0
s 15412
= 15413 208
add0 15356
law 15415
refl 15411
law 15417
subst 15414 15410 15356 15416 15418
addS 15356 0
law 15420
subst 15364 15411 15408 15419 15421
refl 15360
law 15423
subst 15409 15360 15408 15422 15424
= 1187 208
= 1165 8275
= 1164 1
* 8228 5
* 8228 17
= 15430 1
+ 1952 1952
+ 6487 6487
= 15433 1
+ 5 1952
+ 17 6487
= 15436 25
refl 15435
law 15438
subst 15437 1952 5 14781 15439
+ 1 6487
= 15433 15441
refl 15432
law 15443
subst 15442 1952 5 14781 15444
subst 15434 15435 15050 15440 15445
* 8228 1
+ 55 55
= 15447 15448
spec 14793 51 14794
spec 15449 5 15450
subst 15431 15432 15050 15446 15451
= 1164 2552
refl 1174
law 15454
subst 15453 845 8228 8246 15455
subst 15428 15429 15050 15452 15456
subst 15427 1174 15050 15457 15349
subst 15332 15365 15356 15398 15458
refl 15304
law 15460
subst 15426 1175 15356 15459 15461
subst 15359 15408 15360 15425 15462
subst 15359 15360 15357 15407 15463
subst 15358 15304 15357 15464 15461
* 8228 14789
* 8228 5710
= 15467 1
+ 14789 14789
+ 5710 5710
= 15470 1
+ 51 15371
+ 17 5710
+ 51 15473
= 15474 246
refl 15472
law 15476
subst 15475 15371 15356 15381 15477
+ 5710 1
= 15479 15373
spec 15064 5 15065
spec 15480 14789 15481
subst 15471 15472 15357 15478 15482
+ 15071 15071
* 51 5710
+ 15485 15485
= 15486 1
+ 14789 15071
+ 5710 15485
= 15489 15479
= 15485 1
+ 1233 6487
= 15492 1
+ 51 6487
= 15494 246
refl 15105
law 15496
subst 15495 1952 5 14781 15497
= 15492 15441
refl 15102
law 15500
subst 15499 1233 51 8248 15501
subst 15493 15105 14789 15498 15502
spec 15116 5 15122
subst 15491 15102 14789 15503 15504
refl 15488
law 15506
subst 15490 15071 14789 15505 15507
+ 1 15485
= 15486 15509
refl 15484
law 15511
subst 15510 15071 14789 15505 15512
subst 15487 15488 15469 15508 15513
spec 15449 14789 15450
subst 15468 15484 15469 15514 15515
subst 15468 15469 15357 15483 15516
* 8228 6
* 8228 183
= 15519 15447
= 183 1
= 1 5738
= 5738 1
= 5746 208
refl 14472
law 15525
subst 15524 11606 5 11608 15526
addS 5 0
law 15528
subst 15523 14472 6 15527 15529
refl 14468
law 15531
subst 15522 14468 6 15530 15532
subst 15521 14468 14789 15385 15533
refl 15518
law 15535
subst 15520 6 14789 15534 15536
* 1 183
= 15302 15538
refl 15299
law 15540
subst 15539 845 8228 8246 15541
subst 15303 15518 15466 15537 15542
subst 15303 15466 15357 15517 15543
subst 15303 15357 15304 15465 15544
subst 15303 15304 1 15355 15545
mp 15300 15301 15546
intro 15547
mp 1115 15298 15548
mp 446 15549 2813
mp 15292 2813 15550
intro 15551
mp 1170 2813 15552
intro 15553
subst 1205 1 1175 2813 5423
subst 13258 1175 1 15555 2813
mp 1170 2813 15556
intro 15557
mp 15288 15554 15558
intro 15559
dne 15560
mp 1170 2813 15561
intro 15562
= 7 15326
imp 15564 89
all 15565
imp 15566 89
imp 15567 13258
imp 1120 15568
spec 15569 1 2813
mp 1120 15570 2813
mp 1169 15571 2813
mp 1170 2813 15572
intro 15573
mp 15286 15563 15574
intro 15575
dne 15576
intro 15577
intro 15578
gen 15579
intro 15580
intro 15581
intro 15582
gen 15583
gen 15584
mp 1200 15285 15585
intro 15586
imp 219 89
spec 589 1 2813
spec 588 5 15589
mp 15588 15590 2813
mp 201 2813 15591
intro 15592
dne 15593
intro 15594
gen 15595
gen 15596
mp 1163 15587 15597
intro 15598
= 5654 17
spec 12530 59 2813
* 394 69
= 15602 1
* 9884 5
= 15604 1
= 15604 64
refl 5653
law 15607
subst 15606 761 127 2813 15608
subst 15605 268 17 2813 15609
= 1 15604
* 394 70
= 9885 15612
* 9893 1
* 542 59
= 15614 15615
all 15616
spec 86 142 2813
spec 15617 5 15618
spec 15613 1 15619
subst 15611 5653 5654 15620 15608
subst 15603 5653 17 15610 15621
mp 15600 15601 15622
intro 15623
mp 12532 2813 15624
intro 15625
gen 15626
mp 271 2813 15627
intro 15628
dne 15629
mp 4688 2813 15630
intro 15631
gen 15632
mp 271 2813 15633
intro 15634
dne 15635
intro 15636
intro 15637
gen 15638
gen 15639
gen 15640
mp 1159 15599 15641
intro 15642
spec 107 845 2813
mp 1135 2813 15644
mp 1115 2813 2813
spec 196 1 2813
= 184 845
imp 15648 89
all 15649
imp 15650 89
imp 1120 201
imp 15651 15652
spec 9244 845 9245
spec 15653 1 15654
mp 1139 15655 2813
mp 1120 15656 2813
mp 195 15647 15657
intro 15658
dne 15659
intro 15660
intro 15661
gen 15662
mp 1142 15646 15663
intro 15664
mp 1145 15645 15665
intro 15666
intro 15667
gen 15668
mp 1150 15643 15669
intro 15670
= 8 845
imp 15672 89
all 15673
imp 15674 89
spec 228 845 13163
spec 281 845 10322
mp 1125 15677 2813
mp 15675 15676 15678
mp 1120 15679 2813
subst 1205 1 845 15680 5423
subst 1170 845 1 15681 2813
intro 15682
intro 15683
gen 15684
intro 15685
gen 15686
mp 1131 15671 15687
intro 15688
imp 729 446
imp 1097 15690
all 15691
all 15692
imp 729 15693
all 15694
imp 294 15695
all 15696
imp 558 446
imp 541 15698
all 15699
all 15700
imp 1068 15701
spec 15696 5 2813
mp 10218 15703 10236
spec 15702 1 15704
mp 1041 15705 2813
intro 15706
= 7 7422
imp 15708 89
all 15709
imp 15710 89
+ 7427 5
= 720 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15711 15717
imp 15718 89
= 184 591
imp 15720 89
all 15721
imp 15722 89
imp 15723 15690
all 15724
all 15725
imp 15719 15726
all 15727
imp 453 15728
imp 15696 15729
all 15730
= 7 848
imp 15732 89
all 15733
imp 15734 89
+ 853 5
= 549 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15735 15741
imp 15742 89
imp 1970 15698
all 15744
all 15745
imp 15743 15746
all 15747
imp 8303 15748
ind 15696
intro 8321
gen 15751
intro 15752
mp 15749 15750 15753
* 593 903
s 15755
= 7 15756
imp 15757 89
all 15758
imp 15759 89
* 1 15756
+ 15761 5
= 949 15762
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 15760 15767
imp 15768 89
imp 15769 89
all 15770
imp 7519 89
all 15772
imp 15773 89
= 2979 348
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 337 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
all 15784
spec 365 896 2813
spec 15785 720 15786
spec 15774 127 15787
* 2078 896
s 15789
= 7 15790
imp 15791 89
all 15792
imp 15793 89
* 1 15790
+ 15795 5
= 903 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
imp 15794 15801
imp 15802 89
imp 15803 89
all 15804
spec 8680 142 8693
= 127 394
imp 15807 89
* 4303 949
s 15809
= 4335 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 394
= 956 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
= 1071 15810
imp 15824 89
all 15825
imp 15826 89
+ 15815 1069
= 956 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
* 4350 956
s 15836
= 8963 15837
imp 15838 89
all 15839
imp 15840 89
* 1 15837
+ 15842 929
= 2979 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15841 15848
imp 15849 89
= 7 15837
imp 15851 89
all 15852
imp 15853 89
+ 15842 5
= 2979 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 15854 15860
imp 15861 89
imp 15862 8988
imp 15850 15863
* 4407 2979
s 15865
= 184 15866
imp 15867 89
all 15868
imp 15869 89
* 1 15866
+ 15871 17
= 3078 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15870 15877
imp 15878 89
= 7 15866
imp 15880 89
all 15881
imp 15882 89
+ 15871 5
= 3078 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
imp 15891 119
imp 15879 15892
all 15893
* 313 3078
s 15895
= 184 15896
imp 15897 89
all 15898
imp 15899 89
* 1 15896
+ 15901 17
= 3174 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15900 15907
imp 15908 89
= 7 15896
imp 15910 89
all 15911
imp 15912 89
+ 15901 5
= 3174 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15913 15919
imp 15920 89
imp 15921 119
imp 15909 15922
all 15923
all 15924
v n16
= 15926 492
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 490 15931
imp 15932 89
= 15926 647
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 646 15938
imp 15939 89
imp 15940 119
imp 15933 15941
all 15942
all 15943
all 15944
spec 660 949 2813
spec 15945 903 15946
spec 15925 593 15947
spec 15894 64 15948
spec 15864 142 15949
* 2078 949
s 15951
= 184 15952
imp 15953 89
all 15954
imp 15955 89
* 1 15952
+ 15957 17
= 956 15958
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15956 15963
imp 15964 89
= 4453 896
imp 15966 89
all 15967
imp 15968 89
* 2470 956
s 15970
= 695 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 127
= 2979 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
* 2470 903
s 15985
= 7 15986
imp 15987 89
all 15988
imp 15989 89
* 1 15986
+ 15991 5
= 949 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15990 15997
imp 15998 89
= 8197 15837
imp 16000 89
all 16001
imp 16002 89
+ 15842 8195
= 2979 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16003 16009
imp 16010 89
imp 15999 16011
imp 15984 16012
imp 15969 16013
= 7692 903
imp 16015 89
all 16016
imp 16017 89
* 2926 2979
s 16019
= 184 16020
imp 16021 89
all 16022
imp 16023 89
* 1 16020
+ 16025 17
= 3078 16026
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 16024 16031
imp 16032 89
* 2926 949
s 16034
= 7 16035
imp 16036 89
all 16037
imp 16038 89
* 1 16035
+ 16040 5
= 956 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16039 16046
imp 16047 89
= 1071 15866
imp 16049 89
all 16050
imp 16051 89
+ 15871 1069
= 3078 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16052 16058
imp 16059 89
imp 16048 16060
imp 16033 16061
imp 16018 16062
all 16063
= 695 949
imp 16065 89
all 16066
imp 16067 89
* 313 956
s 16069
= 7 16070
imp 16071 89
all 16072
imp 16073 89
* 1 16070
+ 16075 5
= 2979 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 16074 16081
imp 16082 89
* 1072 3078
s 16084
= 1071 16085
imp 16086 89
all 16087
imp 16088 89
* 1 16085
+ 16090 1069
= 3174 16091
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 16089 16096
imp 16097 89
imp 16083 16098
imp 15909 16099
imp 16068 16100
all 16101
all 16102
spec 16103 394 2813
spec 16064 5 16104
spec 16014 1 16105
mp 4399 16106 2813
mp 15965 16107 2813
mp 15803 16108 2813
mp 15835 15950 16109
mp 15823 16110 2813
* 591 896
s 16112
= 695 16113
imp 16114 89
all 16115
imp 16116 89
* 1 16113
+ 16118 127
= 903 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16117 16124
imp 16125 89
imp 15769 446
imp 4339 16127
imp 7519 527
imp 2368 16129
all 16130
= 7 15971
imp 16132 89
all 16133
imp 16134 89
+ 15976 5
= 2979 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 16135 16141
imp 16142 89
imp 7558 446
imp 2466 16144
all 16145
all 16146
imp 16143 16147
= 2669 720
imp 16149 89
all 16150
imp 16151 89
= 2669 2078
imp 16153 89
all 16154
imp 16155 89
= 4453 5
imp 16157 89
all 16158
imp 16159 89
imp 16160 3249
imp 6585 16161
= 3285 17
imp 16163 89
all 16164
imp 16165 89
imp 123 6593
imp 16166 16167
all 16168
spec 140 394 2813
spec 16169 593 16170
spec 16162 549 16171
spec 117 394 2813
mp 16156 16172 16173
mp 4399 16174 2813
mp 16152 2813 16175
spec 16148 5 16176
mp 15965 16177 2813
spec 16131 127 16178
spec 16128 17 16179
= 143 542
imp 16181 89
all 16182
imp 16183 89
imp 2861 89
imp 16185 8848
imp 2856 16186
spec 225 127 2813
spec 16187 394 16188
= 592 2078
imp 16190 89
all 16191
imp 16192 89
= 4335 6
imp 16194 89
all 16195
imp 16196 89
imp 16197 2856
spec 282 127 2813
spec 16198 394 16199
mp 16193 16200 2813
mp 16184 16189 16201
mp 15808 16202 2813
mp 4334 16180 16203
mp 16126 16204 2813
mp 272 9507 16205
subst 2602 59 64 9480 16206
subst 2602 64 142 16111 16207
mp 1769 2813 16208
intro 16209
= 695 15790
imp 16211 89
all 16212
imp 16213 89
+ 15795 127
= 903 16215
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16214 16220
imp 16221 89
= 592 15986
imp 16223 89
all 16224
imp 16225 89
+ 15991 142
= 949 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16226 16232
imp 16233 89
imp 15999 6892
imp 16234 16235
= 184 16035
imp 16237 89
all 16238
imp 16239 89
+ 16040 17
= 956 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16048 119
imp 16248 16249
all 16250
= 184 16070
imp 16252 89
all 16253
imp 16254 89
+ 16075 17
= 2979 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16255 16261
imp 16262 89
imp 16083 119
imp 16263 16264
all 16265
all 16266
= 3078 492
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 490 16272
imp 16273 89
= 3078 647
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 646 16279
imp 16280 89
imp 16281 119
imp 16274 16282
all 16283
all 16284
all 16285
spec 660 896 2813
spec 16286 720 16287
spec 16267 394 16288
spec 16251 17 16289
spec 16236 1 16290
= 592 8807
imp 16292 89
all 16293
imp 16294 89
+ 8812 142
= 949 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
subst 16303 127 394 2813 2813
mp 16222 16291 16304
mp 15803 16305 2813
subst 1501 17 1 16306 6287
= 64 64
= 59 1069
imp 16309 89
spec 16310 5 2813
mp 16308 16311 9220
intro 16312
subst 944 64 142 16111 16313
subst 1777 1 17 16307 16314
mp 1769 2813 16315
intro 16316
mp 15808 16210 16317
intro 16318
dne 16319
mp 1769 2813 16320
intro 16321
gen 16322
mp 15805 15806 16323
intro 16324
dne 16325
mp 9689 2813 16326
intro 16327
gen 16328
mp 15771 15788 16329
intro 16330
dne 16331
intro 16332
intro 16333
gen 16334
gen 16335
intro 16336
gen 16337
intro 16338
intro 16339
gen 16340
mp 15731 15754 16341
mp 15697 15707 16342
intro 16343
intro 16344
intro 16345
gen 16346
gen 16347
gen 16348
gen 16349
gen 16350
gen 16351
mp 1110 15689 16352
intro 16353
imp 927 119
imp 912 16355
all 16356
all 16357
imp 393 16358
all 16359
= 695 8414
imp 16361 89
all 16362
imp 16363 89
+ 8419 127
= 720 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16364 16370
imp 16371 89
* 591 394
s 16373
= 7 16374
imp 16375 89
all 16376
imp 16377 89
* 1 16374
+ 16379 5
= 542 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16378 16385
imp 16386 89
imp 16387 768
imp 16372 16388
* 593 720
s 16390
= 184 16391
imp 16392 89
all 16393
imp 16394 89
* 1 16391
+ 16396 17
= 896 16397
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 16395 16402
imp 16403 89
* 593 542
s 16405
= 7 16406
imp 16407 89
all 16408
imp 16409 89
* 1 16406
+ 16411 5
= 549 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16410 16417
imp 16418 89
imp 16419 119
imp 16404 16420
all 16421
spec 16359 17 2813
mp 8454 16423 8456
spec 16422 5 16424
spec 16389 1 16425
mp 891 16426 2813
mp 654 16427 2813
intro 16428
= 184 1888
imp 16430 89
all 16431
imp 16432 89
+ 1893 17
= 903 16434
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 16433 16439
imp 16440 89
* 1072 549
s 16442
= 7 16443
imp 16444 89
all 16445
imp 16446 89
* 1 16443
+ 16448 5
= 720 16449
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 16447 16454
imp 16455 89
imp 16456 119
imp 16441 16457
all 16458
all 16459
imp 786 16460
imp 16359 16461
all 16462
imp 15743 119
imp 8553 16464
all 16465
all 16466
imp 8491 16467
ind 16359
= 184 8493
imp 16470 89
all 16471
imp 16472 89
+ 8498 17
= 720 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16473 16479
imp 16480 89
imp 8506 119
imp 16481 16482
all 8567
imp 8675 119
imp 912 16485
all 16486
all 16487
= 949 492
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 490 16493
imp 16494 89
= 949 647
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 646 16500
imp 16501 89
imp 16502 119
imp 16495 16503
all 16504
all 16505
all 16506
spec 660 542 2813
spec 16507 394 16508
spec 16488 0 16509
spec 16484 1 16510
spec 16483 51 16511
mp 15743 16512 2813
mp 861 16513 2813
subst 1205 1 51 16514 5423
= 846 8540
imp 16516 89
all 16517
imp 16518 89
+ 8545 51
= 896 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16519 16525
imp 16526 89
= 695 8569
imp 16528 89
all 16529
imp 16530 89
+ 8574 127
= 903 16532
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 16531 16537
imp 16538 89
imp 8594 768
imp 16539 16540
* 51 903
s 16542
= 184 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 17
= 949 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
= 7 16543
imp 16557 89
all 16558
imp 16559 89
+ 16548 5
= 949 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16560 16566
imp 16567 89
imp 16568 119
imp 16556 16569
all 16570
= 184 9177
imp 16572 89
all 16573
imp 16574 89
+ 9182 17
= 956 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16575 16581
imp 16582 89
imp 9190 119
imp 16583 16584
all 16585
all 16586
= 2979 492
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 490 16592
imp 16593 89
= 2979 647
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 646 16599
imp 16600 89
imp 16601 119
imp 16594 16602
all 16603
all 16604
all 16605
spec 660 720 2813
spec 16606 549 16607
spec 16587 0 16608
spec 16571 5 16609
spec 16541 51 16610
mp 8553 16611 2813
mp 16527 16612 2813
subst 768 51 1 16515 16613
intro 16614
intro 16615
gen 16616
gen 16617
intro 16618
mp 16468 16469 16619
= 7 8773
imp 16621 89
all 16622
imp 16623 89
+ 8778 5
= 949 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16624 16630
imp 16631 89
imp 16632 89
all 16633
spec 15774 17 15787
imp 9106 89
all 16636
spec 8680 127 8693
* 4350 2979
s 16639
= 947 16640
imp 16641 89
all 16642
imp 16643 89
* 1 16640
+ 16645 945
= 3078 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16644 16651
imp 16652 89
* 4350 949
s 16654
= 7 16655
imp 16656 89
all 16657
imp 16658 89
* 1 16655
+ 16660 5
= 956 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16659 16666
imp 16667 89
imp 16668 89
imp 16653 16669
imp 16670 89
imp 16671 89
imp 944 16672
imp 16673 89
imp 16674 89
imp 941 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
= 184 8788
imp 16683 89
all 16684
imp 16685 89
+ 8793 17
= 956 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16686 16692
imp 16693 89
= 695 9127
imp 16695 89
all 16696
imp 16697 89
+ 9132 127
= 2979 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
s 1787
+ 16707 1
* 4407 3078
s 16709
= 16708 16710
imp 16711 89
all 16712
imp 16713 89
* 1 16710
+ 16715 1787
= 3174 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16714 16721
imp 16722 89
* 4407 956
s 16724
= 7 16725
imp 16726 89
all 16727
imp 16728 89
* 1 16725
+ 16730 5
= 2979 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16729 16736
imp 16737 89
imp 16738 89
imp 16723 16739
imp 16740 89
imp 16741 89
imp 944 16742
imp 16743 89
imp 16744 89
imp 941 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 9155 16753
imp 16706 16754
imp 9125 16755
= 4453 903
imp 16757 89
all 16758
imp 16759 89
* 2470 2979
s 16761
= 184 16762
imp 16763 89
all 16764
imp 16765 89
* 1 16762
+ 16767 17
= 3078 16768
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 16766 16773
imp 16774 89
* 2470 949
s 16776
= 7 16777
imp 16778 89
all 16779
imp 16780 89
* 1 16777
+ 16782 5
= 956 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16781 16788
imp 16789 89
* 4466 3174
s 16791
= 947 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 945
= 15926 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
* 4466 2979
s 16806
= 7 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 5
= 3078 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16820 89
imp 16805 16821
imp 16822 89
imp 16823 89
imp 944 16824
imp 16825 89
imp 16826 89
imp 941 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16790 16835
imp 16775 16836
imp 16760 16837
all 16838
* 948 15926
s 16840
= 947 16841
imp 16842 89
all 16843
imp 16844 89
v n17
* 1 16841
+ 16847 945
= 16846 16848
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16845 16853
imp 16854 89
* 948 3078
s 16856
= 7 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 5
= 3174 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
imp 16870 89
imp 16855 16871
imp 16872 89
imp 16873 89
imp 944 16874
imp 16875 89
imp 16876 89
imp 941 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16083 16885
imp 15909 16886
imp 16068 16887
all 16888
all 16889
spec 16890 142 2813
spec 16839 5 16891
spec 16756 1 16892
mp 9079 16893 2813
mp 16694 16894 2813
mp 9106 16895 2813
= 142 127
= 394 142
= 945 1
= 929 1
= 4335 16655
imp 16901 89
all 16902
imp 16903 89
+ 16660 394
= 956 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
imp 16904 16910
imp 16911 89
= 184 16725
imp 16913 89
all 16914
imp 16915 89
+ 16730 17
= 2979 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 16916 16922
imp 16923 89
imp 16738 119
imp 16924 16925
= 184 16807
imp 16927 89
all 16928
imp 16929 89
+ 16812 17
= 3078 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16930 16936
imp 16937 89
imp 16820 119
imp 16938 16939
all 16940
spec 15925 2078 15947
spec 16941 1 16942
spec 16926 142 16943
mp 16668 16944 2813
mp 16912 16945 2813
= 762 17
imp 16947 89
imp 760 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 389 16953
imp 16954 89
imp 11162 16955
imp 16956 89
imp 16957 1151
imp 4688 16958
all 16959
spec 843 5 2813
spec 16960 1 16961
spec 841 17 16962
mp 944 16963 2813
mp 941 16964 2813
subst 16900 1 142 16946 16965
= 70 929
= 695 16777
imp 16968 89
all 16969
imp 16970 89
+ 16782 127
= 956 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
= 592 16762
imp 16980 89
all 16981
imp 16982 89
+ 16767 142
= 3078 16984
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 16983 16989
imp 16990 89
* 2926 3078
s 16992
= 4335 16993
imp 16994 89
all 16995
imp 16996 89
* 1 16993
+ 16998 394
= 3174 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16997 17004
imp 17005 89
* 2926 956
s 17007
= 7 17008
imp 17009 89
all 17010
imp 17011 89
* 1 17008
+ 17013 5
= 2979 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17012 17019
imp 17020 89
imp 17021 2861
imp 17006 17022
* 3026 3174
s 17024
= 184 17025
imp 17026 89
all 17027
imp 17028 89
* 1 17025
+ 17030 17
= 15926 17031
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 17029 17036
imp 17037 89
* 3026 2979
s 17039
= 7 17040
imp 17041 89
all 17042
imp 17043 89
* 1 17040
+ 17045 5
= 3078 17046
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 17044 17051
imp 17052 89
imp 17053 119
imp 17038 17054
all 17055
= 3154 903
imp 17057 89
all 17058
imp 17059 89
= 3285 2926
imp 17061 89
all 17062
imp 17063 89
= 7692 5
imp 17065 89
all 17066
imp 17067 89
imp 17068 6593
imp 17064 17069
= 3311 17
imp 17071 89
all 17072
imp 17073 89
= 3311 5
imp 17075 89
all 17076
imp 17077 89
imp 123 17078
imp 17074 17079
all 17080
spec 140 542 2813
spec 17081 2078 17082
spec 17070 896 17083
mp 6585 17084 6615
mp 16760 17085 2813
mp 17060 2813 17086
spec 17056 127 17087
spec 17023 17 17088
mp 16991 17089 2813
mp 16979 17090 2813
refl 127
law 17092
subst 9445 127 17 17091 17093
subst 16967 17 127 17094 4254
subst 16899 1069 142 16966 17095
= 4395 16640
imp 17097 89
all 17098
imp 17099 89
+ 16645 542
= 3078 17101
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 17100 17106
imp 17107 89
= 4453 16710
imp 17109 89
all 17110
imp 17111 89
+ 16715 549
= 3174 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17112 17118
imp 17119 89
= 7 16710
imp 17121 89
all 17122
imp 17123 89
+ 16715 5
= 3174 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 17124 17130
imp 17131 89
imp 17132 9308
imp 17120 17133
= 184 16792
imp 17135 89
all 17136
imp 17137 89
+ 16797 17
= 15926 17139
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17138 17144
imp 17145 89
= 7 16792
imp 17147 89
all 17148
imp 17149 89
+ 16797 5
= 15926 17151
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 17150 17156
imp 17157 89
imp 17158 119
imp 17146 17159
all 17160
* 313 15926
s 17162
= 184 17163
imp 17164 89
all 17165
imp 17166 89
* 1 17163
+ 17168 17
= 16846 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17167 17174
imp 17175 89
= 7 17163
imp 17177 89
all 17178
imp 17179 89
+ 17168 5
= 16846 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 17180 17186
imp 17187 89
imp 17188 119
imp 17176 17189
all 17190
all 17191
v n18
= 17193 492
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
imp 490 17198
imp 17199 89
= 17193 647
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
imp 646 17205
imp 17206 89
imp 17207 119
imp 17200 17208
all 17209
all 17210
all 17211
spec 660 2979 2813
spec 17212 956 17213
spec 17192 2078 17214
spec 17161 394 17215
spec 17134 8195 17216
mp 17108 17217 2813
mp 16653 17218 2813
subst 9308 8195 142 17096 17219
intro 17220
mp 16668 2813 2813
intro 17222
intro 17223
mp 16670 2813 17224
intro 17225
dne 17226
mp 16668 17221 17227
intro 17228
mp 16653 2813 2813
intro 17230
intro 17231
mp 16670 2813 17232
intro 17233
dne 17234
mp 16653 17229 17235
intro 17236
mp 16671 2813 2813
intro 17238
intro 17239
mp 16673 2813 17240
intro 17241
dne 17242
mp 16671 17237 17243
intro 17244
mp 944 2813 2813
intro 17246
intro 17247
mp 16673 2813 17248
intro 17249
dne 17250
mp 944 17245 17251
intro 17252
mp 16674 2813 2813
intro 17254
intro 17255
mp 16676 2813 17256
intro 17257
dne 17258
mp 16674 17253 17259
intro 17260
mp 941 2813 2813
intro 17262
intro 17263
mp 16676 2813 17264
intro 17265
dne 17266
mp 941 17261 17267
intro 17268
mp 16677 17269 2813
mp 16898 2813 17270
intro 17271
gen 17272
mp 16679 2813 17273
intro 17274
dne 17275
mp 16897 2813 17276
intro 17277
gen 17278
mp 16682 16896 17279
intro 17280
dne 17281
mp 6277 2813 17282
intro 17283
gen 17284
mp 16637 16638 17285
intro 17286
dne 17287
mp 37 2813 17288
intro 17289
gen 17290
mp 16634 16635 17291
intro 17292
dne 17293
intro 17294
intro 17295
gen 17296
gen 17297
intro 17298
intro 17299
gen 17300
mp 16463 16620 17301
mp 16360 16429 17302
intro 17303
intro 17304
intro 17305
intro 17306
intro 17307
gen 17308
gen 17309
gen 17310
gen 17311
gen 17312
gen 17313
gen 17314
mp 1013 16354 17315
intro 17316
= 161 1
= 161 1620
= 762 127
imp 17320 89
imp 760 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 389 17326
imp 17327 89
imp 11162 17328
imp 17329 89
= 162 127
imp 17331 89
imp 760 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 389 17337
imp 17338 89
imp 10733 17339
imp 17340 89
imp 2675 780
= 14708 142
imp 17343 89
imp 8805 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 10377 17349
imp 17350 89
imp 17342 17351
imp 17352 89
imp 2675 206
imp 8805 12674
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 10377 17359
imp 17360 89
imp 17354 17361
imp 17362 89
imp 17363 768
imp 17353 17364
imp 2878 781
= 12685 394
imp 17367 89
imp 3254 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 10406 17373
imp 17374 89
imp 17366 17375
imp 17376 89
imp 2878 206
= 10985 394
imp 17379 89
imp 3254 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 10406 17385
imp 17386 89
imp 17378 17387
imp 17388 89
imp 17389 119
imp 17377 17390
all 17391
= 787 542
imp 17393 89
imp 786 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 523 17399
imp 17400 89
imp 782 17401
imp 17402 89
= 800 542
imp 17404 89
imp 786 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 523 17410
imp 17411 89
imp 799 17412
imp 17413 89
imp 17414 119
imp 17403 17415
all 17416
all 17417
spec 816 17 2813
spec 17418 127 17419
spec 17392 5 17420
spec 17365 1 17421
mp 17341 17422 2813
+ 268 0
= 17424 17
imp 17425 89
imp 389 17426
imp 17427 89
imp 8805 12706
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 10377 17433
imp 17434 89
imp 2737 17435
imp 17436 89
imp 17323 17437
imp 17356 17377
all 17439
imp 10675 17403
all 17441
all 17442
spec 826 17 2813
spec 17443 127 17444
spec 17440 1 17445
spec 17438 0 17446
= 0 127
imp 17448 89
= 2 142
imp 17450 89
all 17451
imp 17452 89
spec 10340 127 10341
spec 112 127 2813
mp 17453 17454 17455
subst 206 0 127 2813 3757
mp 1713 2813 17457
intro 17458
mp 17449 17456 17459
mp 389 2813 17460
+ 761 0
= 17462 1
subst 9945 268 2246 5648 5229
+ 2246 0
add0 2246
law 17466
= 17462 8257
refl 17424
law 17469
subst 17468 268 2246 5648 17470
subst 17463 17465 2246 17467 17471
subst 17463 2246 268 17464 17472
subst 17463 268 17 2813 17473
mp 17425 17461 17474
intro 17475
mp 17428 17447 17476
mp 17330 17423 17477
subst 17319 5 1 17478 12450
subst 17318 268 17 2813 17479
mp 10012 2813 17480
intro 17481
* 0 17
= 17483 1
= 10910 1
= 10910 64
subst 9445 127 0 2813 17093
subst 17486 0 127 17487 14315
subst 17485 268 17 2813 17488
subst 14313 48 0 14312 14315
subst 17484 0 48 17490 10911
subst 17484 48 17 17489 17491
= 161 2552
subst 17493 127 0 2813 12450
subst 17318 10910 17 17492 17494
mp 10012 2813 17495
intro 17496
mp 2560 17482 17497
intro 17498
dne 17499
mp 10012 2813 17500
intro 17501
gen 17502
mp 271 2813 17503
intro 17504
dne 17505
intro 17506
intro 17507
gen 17508
gen 17509
gen 17510
mp 844 17317 17511
intro 17512
mp 782 2813 13028
spec 792 1 2813
mp 822 17515 2813
intro 17516
intro 17517
mp 795 17514 17518
intro 17519
intro 17520
gen 17521
gen 17522
gen 17523
gen 17524
mp 827 17513 17525
intro 17526
mp 523 10938 10348
mp 10741 2813 2813
intro 17529
intro 17530
mp 10743 2813 17531
intro 17532
dne 17533
mp 389 17534 17460
imp 6277 202
= 14708 542
imp 17537 89
imp 8805 17538
imp 17539 89
imp 16897 769
imp 17541 89
imp 17540 17542
imp 10969 17543
spec 10996 17 11055
spec 17544 1 17545
mp 10964 17546 2813
mp 10737 17547 2813
mp 6277 2813 2813
intro 17549
intro 17550
mp 17536 17548 17551
intro 17552
dne 17553
intro 17554
mp 10734 2813 2813
intro 17556
intro 17557
mp 10736 2813 17558
intro 17559
dne 17560
mp 10734 17555 17561
intro 17562
mp 10736 2813 9267
intro 17564
dne 17565
mp 760 17563 17566
intro 17567
mp 10737 17568 2813
mp 6277 2813 17569
intro 17570
gen 17571
mp 10739 17535 17572
intro 17573
dne 17574
intro 17575
mp 788 17576 11113
intro 17577
mp 786 17578 11121
intro 17579
mp 791 17580 2813
mp 37 2813 17581
intro 17582
gen 17583
mp 793 17528 17584
intro 17585
dne 17586
mp 119 2813 17587
intro 17588
mp 799 2813 2813
intro 17590
intro 17591
mp 810 2813 17592
intro 17593
dne 17594
mp 780 17595 2813
subst 1205 1 0 17596 5423
mp 797 2813 3725
intro 17598
dne 17599
mp 780 17600 2813
subst 768 0 1 17597 17601
mp 119 2813 17602
intro 17603
mp 1760 17589 17604
intro 17605
dne 17606
intro 17607
intro 17608
gen 17609
gen 17610
gen 17611
gen 17612
mp 817 17527 17613
intro 17614
= 394 208
imp 17616 89
all 17617
spec 367 142 2813
= 246 313
imp 17620 89
all 17621
imp 17622 89
= 246 591
imp 17624 89
all 17625
imp 17626 89
imp 6607 259
imp 17627 17628
spec 13011 183 13012
spec 17629 142 17630
spec 13015 17 13016
mp 8491 17632 10343
mp 17623 17631 17633
intro 11068
intro 17635
mp 755 2813 17636
intro 17637
dne 17638
mp 750 17634 17639
mp 10377 17619 17640
= 142 17
imp 767 89
imp 17642 17643
imp 17644 89
= 592 6
imp 17646 89
all 17647
imp 17648 89
* 208 142
+ 17650 127
= 17651 542
imp 17652 89
imp 17649 17653
imp 17654 89
* 208 17
+ 17656 5
= 17657 542
imp 17658 89
imp 188 17659
imp 17660 89
= 8 542
imp 17662 89
all 17663
imp 17664 89
imp 17665 4248
imp 8854 17666
spec 229 142 2813
spec 17667 17 17668
* 6 127
+ 17670 17
= 17671 549
+ 58 142
= 17673 549
imp 17674 393
imp 17672 17675
imp 13719 17676
= 592 313
imp 17678 89
all 17679
imp 17680 89
* 183 5
+ 17682 127
= 17683 720
+ 13062 394
= 17685 720
imp 17686 219
imp 17684 17687
imp 17681 17688
all 17689
= 4335 591
imp 17691 89
all 17692
imp 17693 89
+ 4992 142
= 17695 896
= 617 896
imp 17697 219
imp 17696 17698
imp 17694 17699
all 17700
all 17701
= 599 903
= 602 903
imp 17704 219
imp 17703 17705
imp 597 17706
all 17707
all 17708
all 17709
= 599 949
= 602 949
imp 17712 219
imp 17711 17713
imp 597 17714
all 17715
all 17716
all 17717
all 17718
spec 611 542 2813
spec 17719 1 17720
spec 17710 5 17721
spec 17702 127 17722
spec 17690 17 17723
spec 17677 142 17724
mp 188 17725 2813
mp 17658 17726 2813
mp 17652 17727 2813
mp 2963 17669 17728
= 4335 183
imp 17730 89
all 17731
imp 17732 89
+ 1912 142
= 17734 549
+ 58 17
= 17736 549
imp 17737 17665
imp 17735 17738
imp 17733 17739
= 4395 313
imp 17741 89
all 17742
imp 17743 89
+ 17682 394
= 17745 720
+ 13062 127
= 17747 720
imp 17748 219
imp 17746 17749
imp 17744 17750
all 17751
= 4453 591
imp 17753 89
all 17754
imp 17755 89
+ 4992 542
= 17757 896
imp 17758 17698
imp 17756 17759
all 17760
all 17761
spec 17710 127 17721
spec 17762 5 17763
spec 17752 142 17764
spec 17740 17 17765
mp 17649 17766 2813
mp 17652 17767 2813
mp 17658 17768 2813
mp 3409 17729 17769
mp 17642 2813 17770
+ 17650 5
= 17651 17772
= 11688 42
imp 17774 17642
= 5718 13
imp 17776 10990
all 17777
spec 46 127 2813
spec 17778 5 17779
spec 17775 17650 17780
= 17734 1
= 17671 17736
refl 142
law 17784
subst 10772 142 17 17770 17785
refl 17657
law 17787
subst 17783 17 142 17786 17788
= 1 17671
subst 17790 17657 542 2813 17788
subst 7720 17657 17772 17789 17791
subst 17782 542 17772 17792 2813
mp 17773 17781 17793
mp 767 17771 17794
intro 17795
intro 17796
mp 17658 2813 2813
intro 17798
intro 17799
mp 17660 2813 17800
intro 17801
dne 17802
mp 17658 17797 17803
intro 17804
mp 188 2813 2813
intro 17806
intro 17807
mp 17660 2813 17808
intro 17809
dne 17810
mp 188 17805 17811
intro 17812
+ 2246 17
= 17814 549
imp 17815 89
imp 6597 17816
imp 17817 89
subst 17818 394 208 2813 2813
mp 17661 17813 17819
intro 17820
mp 17652 2813 2813
intro 17822
intro 17823
mp 17654 2813 17824
intro 17825
dne 17826
mp 17652 17821 17827
intro 17828
mp 17649 2813 2813
intro 17830
intro 17831
mp 17654 2813 17832
intro 17833
dne 17834
mp 17649 17829 17835
intro 17836
+ 5470 142
= 17838 549
imp 17839 89
imp 8848 17840
imp 17841 89
subst 17842 394 208 2813 2813
mp 17655 17837 17843
mp 17645 2813 17844
intro 17845
gen 17846
mp 17618 17641 17847
intro 17848
dne 17849
intro 17850
intro 17851
gen 17852
gen 17853
gen 17854
gen 17855
gen 17856
gen 17857
mp 779 17615 17858
intro 17859
imp 393 298
imp 259 17861
all 17862
+ 394 17
+ 17864 1
= 17865 5
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17863 17870
imp 17871 89
imp 17872 89
imp 259 17873
imp 17874 89
imp 17875 89
all 17876
+ 542 127
+ 17878 1
= 17879 5
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
imp 301 17884
imp 17885 89
imp 17886 89
imp 259 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
spec 311 128 2813
spec 17892 5 17893
imp 2021 355
imp 2199 17895
all 17896
all 17897
imp 17898 89
imp 2269 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 729 680
imp 713 17908
all 17909
all 17910
imp 17911 89
all 17912
imp 2860 298
imp 259 17914
all 17915
imp 2021 680
imp 2199 17917
all 17918
all 17919
imp 17920 89
all 17921
imp 17922 89
imp 8854 17923
imp 17916 17924
imp 259 17925
imp 7472 680
imp 541 17927
all 17928
all 17929
imp 17930 89
all 17931
imp 17932 89
imp 3249 17933
imp 301 17934
imp 259 17935
all 17936
= 949 551
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 548 17942
imp 17943 89
imp 17944 680
imp 541 17945
all 17946
all 17947
imp 17948 89
all 17949
imp 17950 89
imp 6593 17951
imp 301 17952
imp 259 17953
all 17954
all 17955
spec 693 142 2813
spec 17956 127 17957
spec 17937 17 17958
spec 17926 1 17959
mp 259 17960 2813
mp 17863 17961 2813
= 2518 17864
imp 17963 89
all 17964
imp 17965 89
= 2669 17878
imp 17967 89
all 17968
imp 17969 89
imp 17883 8854
imp 17970 17971
imp 123 3249
imp 3158 17973
all 17974
spec 140 142 2813
spec 17975 5792 17976
spec 17972 1 17977
= 5792 5792
spec 17964 5 2813
refl 5792
law 17981
mp 17979 17980 17982
intro 17983
mp 17966 17978 17984
mp 17869 17985 2813
mp 2856 17962 17986
= 4335 2373
imp 17988 89
all 17989
imp 17990 89
+ 2378 394
= 17 17992
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
imp 17991 17997
imp 17998 89
imp 7472 355
imp 2368 18000
all 18001
all 18002
imp 18003 89
imp 17999 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
s 14561
= 592 18013
imp 18014 89
all 18015
imp 18016 89
* 1 18013
+ 18018 142
= 5 18019
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
imp 18017 18024
imp 18025 89
= 142 1034
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 1032 18031
imp 18032 89
= 127 1034
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 1032 18038
imp 18039 89
imp 18033 18040
imp 2199 18041
all 18042
all 18043
imp 18044 89
imp 18026 18045
imp 18046 89
imp 18047 89
all 18048
imp 2860 446
imp 259 18050
all 18051
imp 17665 527
imp 259 18053
all 18054
* 2078 142
s 18056
= 184 18057
imp 18058 89
all 18059
imp 18060 89
* 1 18057
+ 18062 17
= 5 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 18061 18068
imp 18069 89
= 394 551
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 548 18075
imp 18076 89
imp 18077 565
imp 2368 18078
all 18079
all 18080
imp 18081 89
imp 18070 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 294 18087
imp 18055 18088
imp 523 18089
imp 294 398
imp 259 18091
all 18092
= 5 6723
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 6722 18098
imp 18099 89
= 542 722
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 719 18105
imp 18106 89
= 127 722
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 719 18112
imp 18113 89
imp 18107 18114
imp 541 18115
all 18116
all 18117
imp 18118 89
imp 18100 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 393 18124
imp 18093 18125
imp 389 18126
all 18127
spec 581 1 2813
spec 580 5 18129
spec 18128 127 18130
spec 18090 17 18131
mp 255 18132 2813
mp 18052 18133 2813
= 17879 17
imp 18135 89
all 18136
imp 18137 89
= 128 17878
imp 18139 89
all 18140
imp 18141 89
+ 549 142
= 143 18143
imp 18144 89
all 18145
imp 18146 89
+ 18143 1
= 18148 5
imp 18149 89
all 18150
imp 18151 89
imp 18152 665
imp 18147 18153
spec 14266 17864 14267
spec 18154 5 18155
+ 17 394
= 18157 17864
spec 18140 394 2813
spec 5740 394 5741
mp 18158 18159 18160
intro 18161
mp 18142 18156 18162
mp 18138 18163 2813
mp 132 18134 18164
= 4395 2472
imp 18166 89
all 18167
imp 18168 89
+ 2477 542
= 17 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18169 18175
imp 18176 89
imp 7495 355
imp 2466 18178
all 18179
all 18180
imp 18181 89
imp 18177 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
spec 18188 1 2813
imp 2021 18040
imp 2199 18192
all 18193
all 18194
imp 18195 89
imp 18026 18196
imp 18197 89
spec 18007 17 2813
mp 18026 2813 2813
= 394 1061
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 1060 18205
imp 18206 89
= 142 1061
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 1060 18212
imp 18213 89
imp 18207 18214
imp 6589 18215
= 394 722
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
imp 719 18221
imp 18222 89
imp 18107 18223
imp 2466 18224
all 18225
spec 18226 5 2813
spec 18216 1 18227
mp 2199 18228 2813
imp 8675 18207
imp 6589 18230
imp 7495 18107
imp 2466 18232
all 18233
spec 18234 5 2813
spec 18231 1 18235
mp 2199 18236 2813
mp 2021 18237 2813
mp 18033 18229 18238
intro 18239
intro 18240
gen 18241
gen 18242
mp 18195 18200 18243
intro 18244
mp 18198 18199 18245
intro 18246
mp 18009 18191 18247
intro 18248
intro 18249
mp 18044 2813 2813
intro 18251
intro 18252
mp 18046 2813 18253
intro 18254
dne 18255
mp 18044 18250 18256
intro 18257
intro 18200
intro 18259
mp 18046 2813 18260
intro 18261
dne 18262
mp 18026 18258 18263
intro 18264
mp 18047 18265 2813
mp 18190 2813 18266
intro 18267
gen 18268
mp 18049 18165 18269
intro 18270
dne 18271
mp 18012 2813 18272
intro 18273
gen 18274
mp 17913 17987 18275
intro 18276
dne 18277
intro 18278
mp 17869 2813 2813
intro 18280
intro 18281
mp 17871 2813 18282
intro 18283
dne 18284
mp 17869 18279 18285
intro 18286
mp 17863 2813 2813
intro 18288
intro 18289
mp 17871 2813 18290
intro 18291
dne 18292
mp 17863 18287 18293
intro 18294
mp 17872 2813 2813
intro 18296
intro 18297
mp 17874 2813 18298
intro 18299
dne 18300
mp 17872 18295 18301
intro 18302
mp 259 2813 2813
intro 18304
intro 18305
mp 17874 2813 18306
intro 18307
dne 18308
mp 259 18303 18309
intro 18310
mp 17875 18311 2813
mp 17907 2813 18312
intro 18313
gen 18314
mp 17877 17894 18315
intro 18316
dne 18317
gen 18318
gen 18319
gen 18320
gen 18321
mp 746 17860 18322
intro 18323
imp 729 18040
imp 1097 18325
all 18326
all 18327
imp 18328 89
all 18329
imp 18330 89
imp 294 18331
all 18332
spec 18332 5 2813
mp 10218 18334 10236
intro 18335
imp 15723 18325
all 18337
all 18338
imp 18339 89
all 18340
imp 18341 89
imp 453 18342
imp 18332 18343
all 18344
imp 1970 681
all 18346
all 18347
imp 18348 89
all 18349
imp 18350 89
imp 8303 18351
ind 18332
= 0 348
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
imp 337 18358
imp 18359 89
imp 1041 18360
imp 1970 18361
all 18362
all 18363
spec 18349 0 2813
mp 18364 18365 8321
intro 18366
intro 18367
mp 18352 18353 18368
mp 294 2813 2813
= 184 593
imp 18371 89
all 18372
imp 18373 89
imp 2021 565
imp 18374 18375
all 18376
all 18377
imp 18378 89
all 18379
imp 18380 89
imp 1068 89
all 18382
imp 729 89
all 18384
imp 18385 89
= 896 348
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 337 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
all 18396
spec 365 394 2813
spec 18397 142 18398
spec 18386 5 18399
imp 7472 18114
imp 2082 18401
all 18402
all 18403
imp 18404 89
all 18405
imp 18406 89
= 184 16374
imp 18408 89
all 18409
imp 18410 89
+ 16379 17
= 5 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18411 18417
imp 18418 89
imp 18223 18114
imp 713 18420
all 18421
all 18422
imp 18423 89
imp 18419 18424
imp 18425 89
imp 18426 89
all 18427
imp 2860 1777
imp 259 18429
all 18430
= 184 16406
imp 18432 89
all 18433
imp 18434 89
+ 16411 17
= 5 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 18435 18441
imp 18442 89
= 542 2014
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
imp 2012 18448
imp 18449 89
= 127 2014
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 2012 18455
imp 18456 89
imp 18450 18457
imp 2199 18458
all 18459
all 18460
imp 18461 89
imp 18443 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 2860 18467
imp 18431 18468
imp 10377 18469
imp 294 2957
imp 259 18471
all 18472
= 5 7965
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 7964 18478
imp 18479 89
= 549 7465
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 7463 18485
imp 18486 89
= 127 7465
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
imp 7463 18492
imp 18493 89
imp 18487 18494
imp 541 18495
all 18496
all 18497
imp 18498 89
imp 18480 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 17665 18504
imp 18473 18505
imp 10406 18506
all 18507
= 720 551
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
imp 548 18513
imp 18514 89
imp 18515 565
imp 541 18516
all 18517
all 18518
imp 18519 89
imp 537 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 294 18525
imp 530 18526
imp 523 18527
all 18528
all 18529
spec 581 5 2813
spec 18530 127 18531
spec 18508 17 18532
spec 18470 1 18533
mp 389 18534 2813
= 8 549
imp 18536 89
all 18537
imp 18538 89
imp 18539 1777
imp 259 18540
spec 18541 1 2813
mp 259 18542 2813
imp 2856 123
imp 10312 18544
spec 140 1 2813
spec 139 127 18546
spec 18545 394 18547
mp 393 18548 2813
mp 16184 18549 2813
mp 17665 18543 18550
intro 18551
intro 18552
gen 18553
mp 401 18535 18554
= 3154 142
imp 18556 89
all 18557
imp 18558 89
imp 6593 123
imp 7612 18560
spec 139 542 18546
spec 18561 127 18562
= 8 720
imp 18564 89
all 18565
imp 18566 89
imp 8427 18567
= 8 896
imp 18569 89
all 18570
imp 18571 89
imp 2021 18572
all 18573
= 8 903
imp 18575 89
all 18576
imp 18577 89
imp 7953 18578
all 18579
all 18580
spec 586 542 2813
spec 18581 394 18582
spec 18574 17 18583
spec 18568 1 18584
mp 1068 18585 2813
mp 18539 18563 18586
mp 18559 18587 2813
mp 393 18555 18588
imp 7495 18457
imp 5480 18590
all 18591
all 18592
imp 18593 89
all 18594
imp 18595 89
spec 18594 1 2813
= 5 394
imp 18598 89
= 695 549
imp 18600 89
all 18601
imp 18602 89
= 542 8051
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 8050 18608
imp 18609 89
= 142 8051
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 8050 18615
imp 18616 89
imp 18610 18617
imp 18603 18618
= 394 7465
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 7463 18624
imp 18625 89
imp 18487 18626
imp 2368 18627
all 18628
spec 18629 5 2813
spec 18619 1 18630
mp 713 18631 2813
imp 8624 18610
imp 18603 18633
imp 7519 18487
imp 2368 18635
all 18636
spec 18637 5 2813
spec 18634 1 18638
mp 713 18639 2813
mp 7472 18640 2813
mp 18223 18632 18641
intro 18642
spec 7614 394 7615
spec 7621 394 7622
mp 2082 18645 2813
mp 10317 18644 18646
mp 18599 18647 2813
mp 713 18643 18648
mp 18114 2813 18649
intro 18650
= 184 8700
imp 18652 89
all 18653
imp 18654 89
+ 8705 17
= 142 18656
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18655 18661
imp 18662 89
subst 1399 5 394 2813 3590
* 2470 720
s 18665
= 7 18666
imp 18667 89
all 18668
imp 18669 89
* 1 18666
+ 18671 5
= 142 18672
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
imp 18670 18677
imp 18678 89
= 592 15790
imp 18680 89
all 18681
imp 18682 89
+ 15795 142
= 903 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 18683 18689
imp 18690 89
= 4335 15986
imp 18692 89
all 18693
imp 18694 89
+ 15991 394
= 949 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18695 18701
imp 18702 89
imp 15999 2861
imp 18703 18704
spec 16251 127 16289
spec 18705 1 18706
mp 18691 18707 2813
mp 15803 18708 2813
subst 18679 127 1 18709 2813
intro 18710
= 184 8807
imp 18712 89
all 18713
imp 18714 89
+ 8812 17
= 949 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 18715 18721
imp 18722 89
subst 8876 394 5 18664 9337
subst 18723 5 394 18724 2813
mp 15803 18711 18725
subst 18663 394 5 18664 18726
mp 18114 2813 18727
intro 18728
mp 18599 18651 18729
intro 18730
dne 18731
intro 18732
intro 18733
gen 18734
gen 18735
mp 18404 18597 18736
intro 18737
intro 18738
mp 18423 2813 2813
intro 18740
intro 18741
mp 18425 2813 18742
intro 18743
dne 18744
mp 18423 18739 18745
intro 18746
mp 18419 2813 2813
intro 18748
intro 18749
mp 18425 2813 18750
intro 18751
dne 18752
mp 18419 18747 18753
intro 18754
mp 18426 18755 2813
mp 18596 2813 18756
intro 18757
gen 18758
mp 18428 18589 18759
intro 18760
dne 18761
mp 18407 2813 18762
intro 18763
gen 18764
mp 18383 18400 18765
intro 18766
dne 18767
mp 18381 2813 18768
intro 18769
gen 18770
mp 18330 18370 18771
intro 18772
dne 18773
intro 18774
imp 201 123
imp 15006 18776
spec 139 208 18546
spec 18777 17 18778
spec 117 1 2813
mp 117 18779 18780
mp 453 18781 2813
mp 294 18775 18782
intro 18783
intro 18784
gen 18785
mp 18345 18369 18786
mp 18333 18336 18787
intro 18788
intro 18789
intro 18790
gen 18791
gen 18792
gen 18793
gen 18794
mp 694 18324 18795
intro 18796
+ 500 5
= 18798 394
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 646 18803
imp 18804 89
+ 500 17
= 18806 394
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
imp 490 18811
imp 18812 89
= 695 16374
imp 18814 89
all 18815
imp 18816 89
* 16374 1
+ 18818 127
= 18819 542
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18817 18824
imp 18825 89
+ 18818 5
= 18827 542
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 16378 18832
imp 18833 89
imp 18834 768
imp 18826 18835
* 16406 1
+ 18837 17
= 18838 549
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18435 18843
imp 18844 89
+ 18837 5
= 18846 549
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
imp 16410 18851
imp 18852 89
imp 18853 119
imp 18845 18854
all 18855
= 617 720
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 616 18861
imp 18862 89
= 319 720
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 317 18868
imp 18869 89
imp 18870 119
imp 18863 18871
all 18872
all 18873
spec 636 142 2813
spec 18874 332 18875
spec 18856 5 18876
spec 18836 1 18877
imp 16387 18834
* 544 1
+ 18880 5
= 18881 549
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 548 18886
imp 18887 89
imp 558 18888
all 18889
= 720 348
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 337 18895
imp 18896 89
= 339 720
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 337 18902
imp 18903 89
imp 18897 18904
all 18905
all 18906
spec 641 142 2813
spec 18907 127 18908
spec 18890 17 18909
spec 18879 5 18910
mp 499 18911 2813
mp 18813 18878 18912
spec 18879 1 18910
mp 654 18914 2813
mp 18805 18913 18915
intro 18916
intro 18917
gen 18918
gen 18919
gen 18920
gen 18921
gen 18922
mp 661 18797 18923
intro 18924
mp 337 2813 2813
intro 18926
intro 18927
mp 354 2813 18928
intro 18929
dne 18930
mp 337 2813 18931
mp 352 2813 2813
intro 18933
intro 18934
mp 354 2813 18935
intro 18936
dne 18937
spec 18808 1 2813
* 458 5
+ 18940 17
= 18941 1
subst 10772 142 348 2813 17785
= 18941 42
= 500 491
spec 66 333 2813
spec 18945 1 18946
refl 339
law 18948
subst 18944 338 347 18947 18949
subst 18942 348 142 18943 18950
mp 340 18939 18951
intro 18952
mp 18810 2813 18953
intro 18954
gen 18955
mp 351 18938 18956
intro 18957
dne 18958
mp 343 18932 18959
intro 18960
intro 18961
gen 18962
gen 18963
gen 18964
gen 18965
mp 642 18925 18966
intro 18967
imp 603 89
all 18969
+ 598 17
= 599 18971
= 11688 5739
imp 18973 16897
spec 17778 17 17779
spec 18974 598 18975
+ 6401 142
= 18977 1
* 593 1
+ 18979 127
+ 6401 127
= 18980 18981
= 695 593
imp 18983 89
all 18984
imp 18985 89
+ 2219 127
= 18987 542
+ 18979 142
= 18989 542
imp 18990 219
imp 18988 18991
imp 16193 18992
= 4335 2470
imp 18994 89
all 18995
imp 18996 89
+ 2372 142
= 18998 549
* 2078 1
+ 19000 394
= 19001 549
imp 19002 219
imp 18999 19003
imp 18997 19004
all 19005
= 4395 2926
imp 19007 89
all 19008
imp 19009 89
+ 2471 394
= 19011 720
* 2470 1
+ 19013 17
= 19014 720
imp 19015 219
imp 19012 19016
imp 19010 19017
all 19018
all 19019
= 592 3026
imp 19021 89
all 19022
imp 19023 89
+ 2927 127
= 19025 896
* 2926 1
+ 19027 17
= 19028 896
imp 19029 219
imp 19026 19030
imp 19024 19031
all 19032
all 19033
all 19034
all 17710
spec 611 394 2813
spec 19036 142 19037
spec 19035 17 19038
spec 19020 127 19039
spec 19006 1 19040
spec 18993 5 19041
mp 18986 19042 2813
mp 603 19043 2813
mp 600 19044 2813
mp 123 13201 19045
= 4335 2078
imp 19047 89
all 19048
imp 19049 89
= 18977 542
= 18980 542
imp 19052 294
imp 19051 19053
imp 19050 19054
= 4395 2470
imp 19056 89
all 19057
imp 19058 89
+ 2372 394
= 19060 549
+ 19000 142
= 19062 549
imp 19063 219
imp 19061 19064
imp 19059 19065
all 19066
= 4453 2926
imp 19068 89
all 19069
imp 19070 89
+ 2471 542
= 19072 720
imp 19073 19016
imp 19071 19074
all 19075
all 19076
spec 19035 127 19038
spec 19077 17 19078
spec 19067 5 19079
spec 19055 1 19080
mp 597 19081 2813
mp 600 19082 2813
mp 603 19083 2813
mp 219 19046 19084
subst 1399 5 1 19085 3590
subst 1205 1 5 19086 5423
refl 18971
law 19088
subst 18982 5 1 19087 19089
= 1 18987
refl 602
law 19092
subst 19091 602 394 2813 19093
subst 9308 602 18971 19090 19094
subst 18978 394 18971 19095 2813
mp 18972 18976 19096
mp 6277 2813 19097
intro 19098
gen 19099
mp 18970 2813 19100
intro 19101
dne 19102
mp 37 2813 19103
intro 19104
gen 19105
mp 620 2813 19106
intro 19107
dne 19108
intro 19109
mp 628 2813 2813
intro 19111
intro 19112
mp 630 2813 19113
intro 19114
dne 19115
mp 628 19110 19116
intro 19117
mp 317 2813 2813
intro 19119
intro 19120
mp 630 2813 19121
intro 19122
dne 19123
mp 317 19118 19124
intro 19125
mp 631 19126 2813
intro 19127
mp 621 2813 2813
intro 19129
intro 19130
mp 623 2813 19131
intro 19132
dne 19133
mp 621 19128 19134
intro 19135
intro 13101
intro 19137
mp 623 2813 19138
intro 19139
dne 19140
mp 616 19136 19141
intro 19142
mp 624 19143 2813
intro 19144
intro 19145
gen 19146
gen 19147
gen 19148
gen 19149
mp 637 18968 19150
intro 19151
s 18977
+ 19153 1
= 19154 18977
imp 19155 89
all 19156
imp 19157 89
spec 196 599 2813
+ 18987 1
= 19160 18977
imp 19161 89
all 19162
imp 19163 89
= 19154 18987
imp 19165 89
all 19166
imp 19167 89
+ 6768 394
s 19169
+ 19170 1
+ 13628 142
= 19171 19172
imp 19173 89
all 19174
imp 19175 89
+ 19172 1
= 19177 5
imp 19178 89
all 19179
imp 19180 89
= 19171 5
imp 19182 89
all 19183
imp 19184 89
imp 19181 19185
imp 19176 19186
* 2470 142
+ 19188 542
s 19189
+ 19190 1
= 19191 17
imp 19192 89
all 19193
imp 19194 89
= 19191 5
imp 19196 89
all 19197
imp 19198 89
imp 123 19199
imp 19195 19200
all 19201
s 599
spec 140 19203 2813
spec 19202 602 19204
spec 19187 599 19205
+ 6401 593
+ 19207 1
= 19208 18987
imp 19209 89
all 19210
imp 19211 89
= 19154 19207
imp 19213 89
all 19214
imp 19215 89
+ 6768 2078
= 19171 19217
imp 19218 89
all 19219
imp 19220 89
+ 19217 1
= 19222 5
imp 19223 89
all 19224
imp 19225 89
imp 19226 19185
imp 19221 19227
+ 598 591
spec 19202 19229 19204
spec 19228 602 19230
+ 6401 591
+ 19232 1
= 19233 19207
imp 19234 89
all 19235
imp 19236 89
= 19154 19232
imp 19238 89
all 19239
imp 19240 89
+ 6768 593
= 19171 19242
imp 19243 89
all 19244
imp 19245 89
+ 19242 1
= 19247 5
imp 19248 89
all 19249
imp 19250 89
imp 19251 19185
imp 19246 19252
+ 598 313
spec 19202 19254 19204
spec 19253 19229 19255
= 19203 19254
= 19153 1
imp 19258 19185
spec 125 19203 2813
spec 19259 19254 19260
= 1 19232
addS 598 127
law 19263
refl 19254
law 19265
subst 19262 19254 19203 19264 19266
mp 19257 19261 19267
mp 19241 19256 19268
= 13616 6401
imp 19270 89
all 19271
imp 19272 89
+ 6768 1
= 19274 6768
imp 19275 89
all 19276
imp 19277 89
+ 6768 5
= 19247 19279
imp 19280 89
all 19281
imp 19282 89
imp 8848 19283
imp 19278 19284
+ 19188 1
= 19286 19188
imp 19287 89
all 19288
imp 19289 89
+ 19188 17
+ 19291 1
+ 19188 5
= 19292 19293
imp 19294 89
all 19295
imp 19296 89
imp 123 19297
imp 19290 19298
all 19299
+ 7781 1
= 19301 127
imp 19302 89
all 19303
imp 19304 89
+ 7781 17
+ 19306 1
= 19307 150
imp 19308 89
all 19309
imp 19310 89
imp 123 19311
imp 19305 19312
all 19313
all 19314
spec 159 598 2813
spec 19315 598 19316
spec 19300 313 19317
spec 19285 591 19318
spec 107 598 2813
mp 19273 19319 19320
mp 597 19321 2813
mp 19237 19269 19322
mp 19216 19231 19323
+ 2219 1
= 19325 18987
imp 19326 89
all 19327
imp 19328 89
= 19208 2219
imp 19330 89
all 19331
imp 19332 89
= 19222 13628
imp 19334 89
all 19335
imp 19336 89
= 13629 5
imp 19338 89
all 19339
imp 19340 89
imp 19341 19226
imp 19337 19342
+ 19188 2470
+ 19344 1
= 19345 17
imp 19346 89
all 19347
imp 19348 89
= 19345 5
imp 19350 89
all 19351
imp 19352 89
imp 123 19353
imp 19349 19354
all 19355
spec 140 19229 2813
spec 19356 601 19357
spec 19343 602 19358
* 593 183
+ 19360 1
= 19361 2219
imp 19362 89
all 19363
imp 19364 89
= 19208 19360
imp 19366 89
all 19367
imp 19368 89
* 2078 313
= 19222 19370
imp 19371 89
all 19372
imp 19373 89
+ 19370 1
= 19375 5
imp 19376 89
all 19377
imp 19378 89
imp 19379 19226
imp 19374 19380
* 591 6
spec 19356 19382 19357
spec 19381 601 19383
= 19229 19382
= 19207 1
imp 19386 19226
spec 125 19229 2813
spec 19387 19382 19388
= 1 19360
mulS 591 5
law 19391
refl 19382
law 19393
subst 19390 19382 19229 19392 19394
mp 19385 19389 19395
mp 19369 19384 19396
= 19375 2372
imp 19398 89
all 19399
imp 19400 89
imp 6597 19401
imp 6767 19402
= 4453 2470
imp 19404 89
all 19405
imp 19406 89
= 14855 2471
imp 19408 89
all 19409
imp 19410 89
imp 123 19411
imp 19407 19412
all 19413
= 7692 127
imp 19415 89
all 19416
imp 19417 89
* 2926 17
+ 19419 1
= 19420 163
imp 19421 89
all 19422
imp 19423 89
imp 123 19424
imp 19418 19425
all 19426
all 19427
spec 172 591 2813
spec 19428 591 19429
spec 19414 6 19430
spec 19403 1 19431
mp 6763 19432 6801
mp 201 19433 2813
mp 19365 19397 19434
mp 19333 19359 19435
= 602 602
spec 19327 17 2813
mp 19437 19438 19093
intro 19439
mp 19329 19436 19440
mp 19212 19324 19441
mp 19168 19206 19442
= 602 599
= 18987 1
imp 19445 19181
spec 125 602 2813
spec 19446 599 19447
= 1 18977
refl 599
law 19450
subst 19449 599 394 2813 19451
subst 19445 394 599 19452 2813
mp 19444 19448 19453
mp 19164 19443 19454
mp 19158 19159 19455
intro 19456
mp 201 19457 15591
intro 19458
dne 19459
intro 19460
intro 19461
intro 19462
gen 19463
gen 19464
gen 19465
gen 19466
gen 19467
gen 19468
mp 612 19152 19469
intro 19470
mp 219 14196 12787
imp 768 136
spec 125 5 2813
spec 19473 1 19474
subst 1205 1 5 2813 5423
mp 119 19475 19476
mp 123 2813 19477
intro 19478
mp 1321 19472 19479
intro 19480
gen 19481
gen 19482
mp 590 19471 19483
intro 19484
+ 5 347
= 19486 142
spec 10310 347 2813
* 5 458
+ 17 19489
= 19490 1
spec 10831 347 10832
subst 19491 348 142 18943 19492
mp 19487 19488 19493
intro 19494
mp 10312 2813 19495
intro 19496
gen 19497
mp 351 18938 19498
intro 19499
dne 19500
intro 19501
gen 19502
gen 19503
gen 19504
gen 19505
mp 587 19485 19506
intro 19507
* 1913 1
* 16374 17
s 19510
= 19509 19511
imp 19512 89
all 19513
imp 19514 89
imp 786 19515
all 19516
imp 19517 89
all 19518
imp 219 398
imp 259 19520
all 19521
* 8429 1
* 878 17
s 19524
= 19523 19525
imp 19526 89
all 19527
imp 19528 89
imp 453 19529
all 19530
imp 19531 89
all 19532
imp 19533 89
imp 19522 19534
imp 389 19535
spec 472 17 2813
spec 19536 5 19537
mp 523 19538 2813
mp 530 19539 2813
+ 16379 127
= 5 19541
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
imp 18817 19546
imp 19547 89
imp 729 18114
imp 713 19549
all 19550
all 19551
imp 19552 89
imp 19548 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
s 18940
* 457 394
+ 19560 17
* 19559 19561
+ 394 19562
= 19563 492
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 490 19568
imp 19569 89
* 16406 127
s 19571
* 16405 549
+ 19573 142
* 19572 19574
+ 549 19575
= 19576 551
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 548 19581
imp 19582 89
imp 558 19583
imp 541 19584
all 19585
all 19586
imp 19587 89
imp 19570 19588
imp 19589 89
s 338
* 332 142
+ 19592 5
* 19591 19593
+ 142 19594
spec 19556 19595 2813
= 25 457
imp 19597 89
all 19598
imp 19599 89
spec 13724 332 13725
= 143 457
imp 19602 89
all 19603
imp 19604 89
imp 2856 136
imp 3409 19606
imp 123 665
imp 2503 19608
all 19609
spec 140 5 2813
spec 19610 127 19611
spec 19607 332 19612
mp 2852 19613 2813
+ 862 1
= 19615 457
imp 19616 89
all 19617
imp 19618 89
= 143 862
imp 19620 89
all 19621
imp 19622 89
= 2518 1014
imp 19624 89
all 19625
imp 19626 89
+ 1014 1
= 19628 5
imp 19629 89
all 19630
imp 19631 89
imp 19632 2856
imp 19627 19633
spec 8857 6895 8858
spec 19634 332 19635
= 127 6895
spec 12658 6895 12659
= 1 862
spec 56 127 2813
refl 6895
law 19641
subst 19639 6895 127 19640 19642
mp 19637 19638 19643
mp 19623 19636 19644
= 19628 598
imp 19646 89
all 19647
imp 19648 89
imp 2856 19649
imp 17627 19650
= 246 593
imp 19652 89
all 19653
imp 19654 89
+ 6487 1
= 19656 2219
imp 19657 89
all 19658
imp 19659 89
imp 123 19660
imp 19655 19661
all 19662
= 19656 163
imp 19664 89
all 19665
imp 19666 89
imp 123 19667
imp 523 19668
all 19669
all 19670
spec 172 51 2813
spec 19671 183 19672
spec 19663 127 19673
spec 19651 127 19674
spec 250 17 2813
mp 17623 19675 19676
spec 107 127 2813
mp 13972 19677 19678
mp 19619 19645 19679
mp 19605 19614 19680
mp 19600 19601 19681
mp 490 2813 19682
* 1 19593
+ 19684 142
* 19685 333
+ 19686 5
= 19595 19687
spec 19565 19685 2813
s 500
* 19690 19561
+ 394 19691
* 1 19561
+ 19693 394
* 19694 458
+ 19695 17
= 19692 19696
s 18818
* 16373 542
+ 19699 5
* 19698 19700
+ 542 19701
* 1 19700
+ 19703 542
* 19704 16374
+ 19705 5
= 19702 19706
all 19707
s 18837
* 16405 17
+ 19710 5
* 19709 19711
+ 17 19712
* 1 19711
+ 19714 17
* 19715 16406
+ 19716 5
= 19713 19717
all 19718
all 19719
spec 485 332 2813
spec 19720 142 19721
spec 19708 5 19722
spec 19697 1 19723
mp 19688 19689 19724
intro 19725
mp 19567 19683 19726
intro 19727
mp 19570 2813 19728
= 18880 19575
imp 19730 89
all 19731
imp 19732 89
* 914 1
= 19734 5
imp 19735 89
all 19736
imp 19737 89
+ 720 5
= 19739 7965
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 7964 19744
imp 19745 89
imp 19738 19746
imp 7972 19747
+ 19699 127
* 19511 19749
= 184 7974
imp 19751 89
all 19752
imp 19753 89
+ 7979 17
= 896 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
* 7974 1
= 19763 5
imp 19764 89
all 19765
imp 19766 89
+ 896 5
= 19768 19755
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 19754 19773
imp 19774 89
imp 19767 19775
imp 19762 19776
all 19777
* 898 1
= 19779 5
imp 19780 89
all 19781
imp 19782 89
+ 903 5
= 19784 905
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
imp 902 19789
imp 19790 89
imp 19783 19791
imp 912 19792
all 19793
all 19794
+ 949 5
= 19796 492
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 490 19801
imp 19802 89
imp 504 19803
imp 16495 19804
all 19805
all 19806
all 19807
spec 518 542 2813
spec 19808 394 19809
spec 19795 5 19810
spec 19778 1 19811
spec 19748 19750 19812
mp 558 19813 2813
= 18880 19572
imp 19815 89
all 19816
imp 19817 89
* 2078 549
s 19819
* 19820 142
s 19821
= 19734 19822
imp 19823 89
all 19824
imp 19825 89
* 19822 5
= 19734 19827
imp 19828 89
all 19829
imp 19830 89
imp 19826 19831
= 19763 17
imp 19833 89
all 19834
imp 19835 89
= 19763 69
imp 19837 89
all 19838
imp 19839 89
imp 19836 19840
all 19841
spec 279 1913 2813
spec 19842 19511 19843
spec 19832 19749 19844
* 8388 1
= 19846 19822
imp 19847 89
all 19848
imp 19849 89
imp 8805 19850
spec 19851 5 2813
mp 541 19852 2813
mp 19818 19845 19853
mp 19733 19814 19854
intro 19855
intro 19856
gen 19857
gen 19858
mp 19587 19729 19859
intro 19860
mp 19590 19596 19861
intro 19862
mp 19558 2813 19863
intro 19864
gen 19865
mp 19519 19540 19866
intro 19867
dne 19868
intro 19869
intro 19870
intro 19871
gen 19872
gen 19873
gen 19874
gen 19875
mp 582 19508 19876
intro 19877
mp 490 2813 2813
intro 19879
intro 19880
mp 498 2813 19881
intro 19882
dne 19883
mp 490 2813 19884
mp 496 2813 2813
intro 19886
intro 19887
mp 498 2813 19888
intro 19889
dne 19890
+ 542 17
= 19892 19541
imp 19893 89
all 19894
imp 19895 89
= 18818 17
imp 19897 89
all 19898
+ 549 127
+ 16411 142
= 19900 19901
imp 19902 89
all 19903
imp 19904 89
* 8 16374
+ 19906 127
= 19892 19907
spec 19903 8 2813
* 18 16406
+ 19910 142
= 5739 19911
* 5 16374
+ 19913 127
refl 542
law 19915
subst 8883 542 19914 2813 19916
* 17 16406
+ 19918 142
+ 19919 1
= 19920 19911
* 16406 5
= 1 19922
refl 18818
law 19924
subst 19923 18818 17 2813 19925
subst 1501 17 18818 19926 6287
+ 19919 19922
= 19928 1
* 1 9818
* 5 9818
+ 1971 127
+ 19931 19932
+ 5 19933
+ 5470 19934
+ 19930 19935
+ 1 19936
= 1 19911
= 19911 1
+ 19931 1971
+ 5 19940
+ 5470 19941
+ 19930 19942
+ 1 19943
+ 19944 127
* 5 9879
* 17 9879
+ 19947 6278
+ 17 19948
+ 2126 19949
+ 19946 19950
+ 5 19951
+ 19952 142
= 19953 1
+ 19943 127
+ 1 19955
+ 19951 142
+ 5 19957
= 19958 8
= 19957 1
+ 19942 127
+ 19930 19961
+ 19950 142
+ 19946 19963
+ 19946 1
= 19964 19965
= 19963 1
+ 19941 127
+ 5470 19968
+ 19949 142
+ 2126 19970
+ 2126 1
= 19971 19972
= 19970 1
+ 19940 127
+ 5 19975
+ 19948 142
+ 17 19977
= 19978 25
+ 19948 1
+ 6278 1
+ 19947 19981
= 19980 19982
* 542 549
* 127 19984
+ 19985 5
+ 19986 1
+ 19985 8
= 19987 19988
all 19989
spec 23 19931 2813
spec 19990 1971 19991
spec 19983 127 19992
refl 19976
law 19994
subst 19979 19975 19933 19993 19995
+ 19949 1
+ 17 19980
= 19997 19998
spec 15393 19940 15394
spec 19999 127 20000
subst 19974 19976 19934 19996 20001
refl 19969
law 20003
subst 19973 19968 19934 20002 20004
+ 19950 1
+ 2126 19997
= 20006 20007
+ 4215 5
+ 20009 1
+ 4215 8
= 20010 20011
all 20012
spec 23 5470 2813
spec 20013 19941 20014
spec 20008 127 20015
subst 19967 19969 19935 20005 20016
refl 19962
law 20018
subst 19966 19961 19935 20017 20019
+ 19951 1
+ 19946 20006
= 20021 20022
* 17 19984
+ 20024 5
+ 20025 1
+ 20024 8
= 20026 20027
all 20028
spec 23 19930 2813
spec 20029 19942 20030
spec 20023 127 20031
subst 19960 19962 19936 20020 20032
refl 19956
law 20034
subst 19959 19955 19936 20033 20035
+ 19952 1
+ 5 20021
= 20037 20038
spec 23 1 2813
spec 22 19943 20040
spec 20039 127 20041
subst 19954 19956 19937 20036 20042
= 19911 11688
= 19910 1
+ 9818 394
+ 51 20046
* 13 20047
+ 9879 542
+ 51 20049
* 12493 20050
= 20051 1
+ 19930 5470
+ 1 20053
+ 20054 19941
+ 19946 2126
+ 5 20056
+ 20057 19949
= 20058 1
+ 20053 19941
+ 1 20060
+ 20056 19949
+ 5 20062
= 20063 8
+ 20056 1
+ 19946 19972
= 20065 20066
spec 20029 5470 20030
spec 20067 19941 20068
refl 20061
law 20070
subst 20064 20060 19943 20069 20071
+ 20057 1
+ 5 20065
= 20073 20074
spec 22 20053 20040
spec 20075 19941 20076
subst 20059 20061 19944 20072 20077
* 1 20047
* 5 20047
+ 20079 20080
* 5 20050
* 17 20050
+ 20082 20083
= 20084 1
+ 20054 20080
+ 20057 20083
= 20087 20073
= 20083 1
* 5 20046
+ 15080 20090
* 17 20049
+ 9588 20092
= 20093 1
+ 5 20090
+ 17 20092
= 20096 25
+ 9879 1
* 17 20098
+ 19947 70
= 20099 20100
* 127 8
+ 163 268
= 20102 20103
all 20104
spec 74 5 2813
spec 20105 9818 20106
spec 20101 394 20107
refl 20095
law 20109
subst 20097 20090 19940 20108 20110
+ 1 20092
= 20093 20112
refl 20091
law 20114
subst 20113 15080 5 5425 20115
subst 20094 20095 19941 20111 20116
* 17 246
+ 9588 70
= 20118 20119
spec 20105 51 20106
spec 20120 20046 20121
subst 20089 20091 19941 20117 20122
refl 20086
law 20124
subst 20088 20080 19941 20123 20125
+ 1 20083
= 20084 20127
= 20082 1
* 1 20046
+ 52 20130
* 5 20049
+ 15080 20132
= 20133 1
+ 1 20130
+ 5 20132
= 20136 8
* 5 20098
+ 19946 59
= 20138 20139
spec 73 9818 15091
spec 20140 394 20141
refl 20135
law 20143
subst 20137 20130 20053 20142 20144
+ 1 20132
= 20133 20146
refl 20131
law 20148
subst 20147 52 1 15084 20149
subst 20134 20135 20054 20145 20150
spec 15090 20046 15092
subst 20129 20131 20054 20151 20152
refl 20081
law 20154
subst 20128 20079 20054 20153 20155
subst 20085 20086 20055 20126 20156
* 12493 1
+ 59 70
= 20158 20159
spec 80 1 2813
spec 79 5 20161
spec 20160 20047 20162
subst 20052 20081 20055 20157 20163
subst 20052 20055 19944 20078 20164
* 13 16374
* 12493 16406
= 20167 20158
= 16406 1
+ 20046 51
+ 20049 51
= 20171 1
+ 51 394
+ 9818 20173
+ 9879 246
+ 51 20098
= 20175 20176
+ 19984 8
+ 19984 1
+ 5 20179
= 20178 20180
all 20181
spec 34 9818 2813
spec 20182 51 20183
spec 20177 394 20184
+ 9818 5782
+ 542 51
+ 9879 20187
= 20188 20098
spec 12156 51 12157
refl 20186
law 20191
subst 20189 5782 20173 20190 20192
+ 20049 1
+ 9879 2669
= 20194 20195
+ 19984 5
+ 20197 1
= 20198 20178
all 20199
spec 23 9818 2813
spec 20200 394 20201
spec 20196 51 20202
subst 20172 20186 20174 20193 20203
subst 20172 20174 20047 20185 20204
s 20046
= 1 20171
+ 20046 0
s 20208
+ 20049 0
s 20210
= 20211 208
add0 20046
law 20213
refl 20209
law 20215
subst 20212 20208 20046 20214 20216
addS 20046 0
law 20218
subst 20172 20209 20206 20217 20219
refl 20170
law 20221
subst 20207 20170 20206 20220 20222
= 16406 208
= 16405 1
* 5768 394
* 20173 542
= 20227 1
+ 394 9818
spec 12156 9818 12157
+ 1014 9818
+ 847 9879
+ 1 9879
= 20232 20233
spec 56 394 2813
refl 20231
law 20236
subst 20234 1014 394 20235 20237
* 20173 1
+ 55 1588
= 20239 20240
spec 14793 142 14794
spec 20241 394 20242
subst 20228 20231 20229 20238 20243
subst 20228 20229 20046 20230 20244
= 16405 5511
= 593 1
= 1 5782
= 5782 1
= 5335 208
add0 142
law 20251
refl 14804
law 20253
subst 20250 14803 142 20252 20254
addS 142 0
law 20256
subst 20249 14804 591 20255 20257
refl 5780
law 20259
subst 20248 5780 591 20258 20260
subst 20247 5780 5768 5785 20261
refl 16373
law 20263
subst 20246 591 5768 20262 20264
subst 20225 20226 20046 20245 20265
refl 16374
law 20267
subst 20224 16373 20046 20266 20268
subst 20169 20206 20170 20223 20269
subst 20169 20170 20047 20205 20270
refl 20166
law 20272
subst 20168 16374 20047 20271 20273
= 19910 16411
refl 19906
law 20276
subst 20275 8 13 12515 20277
subst 20045 20166 20048 20274 20278
subst 20045 20048 19944 20165 20279
refl 19907
law 20281
subst 20044 19906 19944 20280 20282
subst 19939 19945 19937 20043 20283
subst 19938 19907 19937 20284 20282
+ 19934 20054
+ 6278 142
+ 19947 20287
+ 17 20288
+ 20289 20057
= 20290 1
+ 5470 19933
+ 19930 20292
+ 1 20293
+ 5 20294
+ 2126 20288
+ 19946 20296
+ 5 20297
+ 17 20298
= 20299 1
+ 5 20293
+ 1 20301
+ 17 20297
+ 5 20303
= 20304 8
= 20303 1
+ 5 20292
+ 19930 20307
+ 17 20296
+ 19946 20309
= 20310 19965
+ 17 19972
+ 2126 25
= 20312 20313
spec 15378 5470 15379
spec 20314 19933 20315
refl 20308
law 20317
subst 20311 20307 19935 20316 20318
+ 17 19965
+ 19946 25
= 20320 20321
spec 15378 19930 15379
spec 20322 20292 20323
subst 20306 20308 19936 20319 20324
refl 20302
law 20326
subst 20305 20301 19936 20325 20327
spec 15378 1 15379
spec 32 20293 20329
subst 20300 20302 19937 20328 20330
+ 19933 20054
+ 5 20332
+ 20288 20057
+ 17 20334
= 20335 25
= 20334 1
+ 5470 19932
+ 19930 20338
+ 1 20339
+ 19931 20340
+ 2126 20287
+ 19946 20342
+ 5 20343
+ 19947 20344
= 20345 1
+ 19931 20339
+ 1 20347
+ 19947 20343
+ 5 20349
= 20350 8
= 20349 1
+ 19931 20338
+ 19930 20353
+ 19947 20342
+ 19946 20355
= 20356 19965
+ 19947 19972
+ 19947 1
+ 2126 20359
= 20358 20360
+ 19985 1
+ 5 20362
= 19988 20363
all 20364
spec 34 19931 2813
spec 20365 5470 20366
spec 20361 19932 20367
refl 20354
law 20369
subst 20357 20353 20292 20368 20370
+ 19947 19965
+ 19946 20359
= 20372 20373
spec 20365 19930 20366
spec 20374 20338 20375
subst 20352 20354 20293 20371 20376
refl 20348
law 20378
subst 20351 20347 20293 20377 20379
+ 19947 8
+ 5 20359
= 20381 20382
spec 20365 1 20366
spec 20383 20339 20384
subst 20346 20348 20294 20380 20385
+ 19932 20054
+ 19931 20387
+ 20287 20057
+ 19947 20389
= 20390 20359
= 20389 1
+ 5470 127
+ 19930 20393
+ 1 20394
+ 1971 20395
+ 2126 142
+ 19946 20397
+ 5 20398
+ 6278 20399
= 20400 1
+ 1971 20394
+ 1 20402
+ 6278 20398
+ 5 20404
= 20405 8
= 20404 1
+ 1971 20393
+ 19930 20408
+ 6278 20397
+ 19946 20410
= 20411 19965
+ 6278 19972
+ 2126 19981
= 20413 20414
+ 7045 8
+ 7045 1
+ 5 20417
= 20416 20418
all 20419
spec 34 1971 2813
spec 20420 5470 20421
spec 20415 127 20422
refl 20409
law 20424
subst 20412 20408 20338 20423 20425
+ 6278 19965
+ 19946 19981
= 20427 20428
spec 20420 19930 20421
spec 20429 20393 20430
subst 20407 20409 20339 20426 20431
refl 20403
law 20433
subst 20406 20402 20339 20432 20434
+ 6278 8
+ 5 19981
= 20436 20437
spec 20420 1 20421
spec 20438 20394 20439
subst 20401 20403 20340 20435 20440
+ 127 20054
+ 1971 20442
+ 142 20057
+ 6278 20444
= 20445 19981
= 20444 1
+ 127 20053
+ 1 20448
+ 142 20056
+ 5 20450
= 20451 8
= 20450 1
+ 127 5470
+ 19930 20454
+ 142 2126
+ 19946 20456
= 20457 19965
spec 11689 5470 11690
refl 20455
law 20460
subst 20458 20454 20393 20459 20461
+ 142 19965
+ 19946 143
= 20463 20464
+ 394 8
+ 5 2518
= 20466 20467
all 20468
spec 34 127 2813
spec 20469 19930 20470
spec 20465 5470 20471
subst 20453 20455 20394 20462 20472
refl 20449
law 20474
subst 20452 20448 20394 20473 20475
spec 20469 1 20470
spec 5775 20053 20477
subst 20447 20449 20395 20476 20478
refl 20443
law 20480
subst 20446 20442 20395 20479 20481
+ 20287 1
+ 6278 143
= 20483 20484
+ 7045 5
+ 20486 1
= 20487 20416
all 20488
spec 23 1971 2813
spec 20489 127 20490
spec 20485 20054 20491
subst 20392 20443 20396 20482 20492
subst 20392 20396 20340 20441 20493
refl 20388
law 20495
subst 20391 20387 20340 20494 20496
+ 20288 1
+ 19947 20483
= 20498 20499
spec 19990 19932 19991
spec 20500 20054 20501
subst 20337 20388 20341 20497 20502
subst 20337 20341 20294 20386 20503
refl 20333
law 20505
subst 20336 20332 20294 20504 20506
+ 20289 1
+ 17 20498
= 20508 20509
spec 15393 19933 15394
spec 20510 20054 20511
subst 20291 20333 20295 20507 20512
subst 20291 20295 19937 20331 20513
+ 19934 18818
+ 20289 19922
= 20516 20508
= 19922 1
* 20047 1
* 20050 5
= 20520 1
* 20046 1
+ 55 20522
* 20049 5
+ 1952 20524
= 20525 1
+ 1 20522
+ 5 20524
= 20528 8
= 20524 1
+ 10077 1588
* 9879 5
+ 20532 9893
= 20533 1
+ 19930 1588
+ 19946 9893
= 20536 19965
= 2719 5511
spec 66 394 2813
spec 20538 1 20539
refl 20535
law 20541
subst 20537 1588 5470 20540 20542
= 20533 12807
= 20532 1
* 142 5470
* 394 2126
= 20547 1
* 3629 394
* 1971 1
* 5 1588
= 20550 20551
spec 85 142 5642
spec 20552 394 20553
* 1620 394
* 1586 542
= 20556 5511
spec 10034 1 10035
refl 20555
law 20559
subst 20557 1620 3629 20558 20560
= 1 20556
spec 15617 1 15618
spec 5658 394 20563
subst 20562 20555 20546 20564 20560
subst 20548 20555 20549 20561 20565
subst 20548 20549 19930 20554 20566
* 394 9893
= 20568 1588
refl 10078
law 20570
subst 20569 1588 5470 20540 20571
* 9879 1
* 394 2719
= 20573 20574
spec 15617 394 15618
spec 20575 1 20576
subst 20545 10078 20546 20572 20577
subst 20545 20546 19930 20567 20578
refl 20531
law 20580
subst 20544 10077 19930 20579 20581
subst 20534 20535 20053 20543 20582
* 20049 1
+ 20573 2719
= 20584 20585
* 20197 1
* 19984 1
+ 20588 59
= 20587 20589
all 20590
spec 80 9818 2813
spec 20591 394 20592
spec 20586 1 20593
subst 20530 20531 20053 20583 20594
refl 20527
law 20596
subst 20529 20522 20053 20595 20597
+ 1 20524
= 20525 20599
refl 20523
law 20601
subst 20600 55 1 14486 20602
subst 20526 20527 20054 20598 20603
* 20050 1
+ 55 20584
= 20605 20606
spec 14793 20046 14794
spec 20607 1 20608
subst 20521 20523 20054 20604 20609
= 19922 64
subst 20611 16374 20047 20271 19925
subst 20518 20519 20054 20610 20612
refl 20515
law 20614
subst 20517 18818 20054 20613 20615
+ 1 19922
= 19928 20617
= 19919 1
= 19919 11688
= 19918 1
= 19918 70
refl 19913
law 20623
subst 20622 16374 20047 20271 20624
subst 20621 20080 19941 20123 20625
refl 19914
law 20627
subst 20620 19913 19941 20626 20628
subst 20619 19968 19934 20002 20629
+ 19914 18818
refl 20631
law 20632
subst 20618 19914 19934 20630 20633
subst 19929 20515 20286 20616 20634
subst 19929 20286 19937 20514 20635
subst 19929 19937 19907 20285 20636
subst 19921 18818 17 19927 20637
subst 19912 19914 542 19917 20638
mp 19908 19909 20639
intro 20640
mp 19905 2813 20641
intro 20642
gen 20643
mp 19899 2813 20644
intro 20645
dne 20646
mp 19896 2813 20647
intro 20648
gen 20649
mp 495 19891 20650
intro 20651
dne 20652
mp 509 19885 20653
intro 20654
intro 20655
intro 20656
gen 20657
gen 20658
gen 20659
gen 20660
gen 20661
mp 519 19878 20662
intro 20663
* 696 752
+ 127 20665
= 20666 1
* 1 8195
* 17 13808
* 1 20669
+ 17 929
+ 5 20671
+ 20670 20672
+ 10130 20673
+ 20668 20674
+ 64 20675
* 5 752
+ 20677 127
* 20678 591
+ 20679 17
= 1 20680
= 20680 1
+ 20670 20671
+ 10130 20683
+ 20668 20684
+ 64 20685
+ 20686 5
* 5 945
* 127 13856
* 5 20689
+ 127 8361
+ 20690 20691
+ 10038 20692
+ 20688 20693
+ 1069 20694
+ 20695 17
= 20696 1
+ 20685 5
+ 64 20698
+ 20694 17
+ 1069 20700
+ 1069 1
= 20701 20702
= 20700 1
+ 20684 5
+ 20668 20705
+ 20693 17
+ 20688 20707
+ 20688 1
= 20708 20709
= 20707 1
+ 20683 5
+ 10130 20712
+ 20692 17
+ 10038 20714
+ 10038 1
= 20715 20716
= 20714 1
+ 20671 5
+ 20670 20719
+ 20691 17
+ 20690 20721
+ 20690 1
= 20722 20723
= 20721 1
+ 5 929
+ 17 20726
+ 127 25
+ 17 128
= 20728 20729
spec 5776 5 5777
spec 20730 929 20731
+ 929 5
+ 17 20733
+ 8361 17
+ 127 20735
= 20736 128
+ 8361 1
+ 1 8361
= 20738 20739
spec 15 929 2813
spec 20740 5 20741
refl 20734
law 20743
subst 20737 20733 20726 20742 20744
+ 20691 1
+ 127 20738
= 20746 20747
spec 5795 929 5796
spec 20748 5 20749
subst 20725 20734 20727 20745 20750
subst 20725 20727 20672 20732 20751
refl 20720
law 20753
subst 20724 20719 20672 20752 20754
+ 20692 1
+ 20690 20746
= 20756 20757
* 142 13953
* 17 20759
+ 20760 5
+ 20761 1
+ 20760 8
= 20762 20763
all 20764
spec 23 20670 2813
spec 20765 20671 20766
spec 20758 5 20767
subst 20718 20720 20673 20755 20768
refl 20713
law 20770
subst 20717 20712 20673 20769 20771
+ 20693 1
+ 10038 20756
= 20773 20774
* 17 9818
+ 20776 5
+ 20777 1
+ 20776 8
= 20778 20779
all 20780
spec 23 10130 2813
spec 20781 20683 20782
spec 20775 5 20783
subst 20711 20713 20674 20772 20784
refl 20706
law 20786
subst 20710 20705 20674 20785 20787
+ 20694 1
+ 20688 20773
= 20789 20790
* 17 2086
+ 20792 5
+ 20793 1
+ 20792 8
= 20794 20795
all 20796
spec 23 20668 2813
spec 20797 20684 20798
spec 20791 5 20799
subst 20704 20706 20675 20788 20800
refl 20699
law 20802
subst 20703 20698 20675 20801 20803
+ 20695 1
+ 1069 20789
= 20805 20806
+ 20733 1
+ 929 8
= 20808 20809
all 20810
spec 23 64 2813
spec 20811 20685 20812
spec 20807 5 20813
subst 20697 20699 20676 20804 20814
= 20680 42
= 20679 1
+ 10130 17
+ 64 20818
* 20819 5712
+ 10038 127
+ 1069 20821
* 20822 5768
= 20823 1
+ 64 20668
+ 20825 20684
+ 1069 20688
+ 20827 1
+ 1069 20709
= 20828 20829
spec 20811 20668 20812
spec 20830 20684 20831
* 64 5712
* 20818 5712
+ 20833 20834
* 1069 5768
* 20821 5768
+ 20836 20837
= 20838 1
+ 20825 20834
+ 20827 20837
= 20841 20828
= 20837 1
+ 10130 20670
+ 20844 20671
+ 10038 20690
+ 20846 1
+ 10038 20723
= 20847 20848
spec 20781 20670 20782
spec 20849 20671 20850
* 10130 5712
* 17 5712
+ 20852 20853
* 10038 5768
* 127 5768
+ 20855 20856
= 20857 1
+ 20844 20853
+ 20846 20856
= 20860 20847
= 20856 1
+ 9588 929
* 127 51
+ 20864 8361
= 20865 20739
refl 20863
law 20867
subst 20866 9588 17 9589 20868
* 127 246
+ 20864 268
= 20870 20871
* 142 8
+ 761 1620
= 20873 20874
all 20875
spec 74 17 2813
spec 20876 51 20877
spec 20872 127 20878
subst 20862 20863 20671 20869 20879
refl 20859
law 20881
subst 20861 20853 20671 20880 20882
+ 1 20856
= 20857 20884
= 20855 1
* 10130 51
* 10130 127
+ 20887 20888
* 10038 51
* 10038 142
+ 20890 20891
= 20892 1
+ 10130 20888
+ 10038 20891
= 20895 20716
= 20891 1
* 929 127
* 1 20898
* 8361 142
* 5 20900
= 20901 59
spec 10189 127 10190
refl 20899
law 20904
subst 20902 20898 20669 20903 20905
* 10038 1
* 5 10187
= 20907 20908
spec 85 929 5642
spec 20909 127 20910
subst 20897 20899 20670 20906 20911
refl 20894
law 20913
subst 20896 20888 20670 20912 20914
+ 1 20891
= 20892 20916
spec 53 10130 2813
refl 20889
law 20919
subst 20917 20887 10130 20918 20920
subst 20893 20894 20844 20915 20921
* 10038 246
+ 20890 20907
= 20923 20924
* 20776 8
* 20776 5
* 20776 1
+ 20927 20928
= 20926 20929
all 20930
spec 74 10130 2813
spec 20931 51 20932
spec 20925 127 20933
subst 20886 20889 20844 20922 20934
refl 20854
law 20936
subst 20885 20852 20844 20935 20937
subst 20858 20859 20845 20883 20938
* 20821 1
+ 20907 268
= 20940 20941
* 20777 1
+ 20928 59
= 20943 20944
all 20945
spec 80 10130 2813
spec 20946 17 20947
spec 20942 5712 20948
subst 20843 20854 20845 20939 20949
subst 20843 20845 20684 20851 20950
refl 20840
law 20952
subst 20842 20834 20684 20951 20953
+ 1 20837
= 20838 20955
= 20836 1
* 64 51
* 64 127
+ 20958 20959
* 1069 51
* 1069 142
+ 20961 20962
= 20963 1
+ 64 20959
+ 1069 20962
= 20966 20702
* 1069 1
* 5 70
= 20968 20969
spec 85 5 5642
spec 20970 127 20971
refl 20965
law 20973
subst 20967 20959 20668 20972 20974
+ 1 20962
= 20963 20976
spec 53 64 2813
refl 20960
law 20979
subst 20977 20958 64 20978 20980
subst 20964 20965 20825 20975 20981
* 1069 246
+ 20961 20968
= 20983 20984
* 929 8
* 929 5
+ 20987 10159
= 20986 20988
all 20989
spec 74 64 2813
spec 20990 51 20991
spec 20985 127 20992
subst 20957 20960 20825 20982 20993
refl 20835
law 20995
subst 20956 20833 20825 20994 20996
subst 20839 20840 20826 20954 20997
* 20822 1
+ 20968 20940
= 20999 21000
* 20733 1
+ 10159 59
= 21002 21003
all 21004
spec 80 64 2813
spec 21005 20818 21006
spec 21001 5712 21007
subst 20824 20835 20826 20998 21008
subst 20824 20826 20686 20832 21009
* 20819 313
* 20822 591
= 21012 20999
refl 21011
law 21014
subst 21013 313 5712 14815 21015
* 1 591
= 20679 21017
= 20678 1
+ 64 10130
+ 21020 17
+ 1069 10038
+ 21022 1
+ 1069 20716
= 21023 21024
spec 20811 10130 20812
spec 21025 17 21026
= 20678 5739
= 20677 1
* 1 20726
* 5 25
+ 1069 59
= 21031 21032
spec 73 5 15091
spec 21033 929 21034
= 20677 59
= 752 1
= 752 42
refl 475
law 21039
subst 21038 378 929 8367 21040
subst 21037 20733 20726 20742 21041
refl 478
law 21043
subst 21036 475 20726 21042 21044
subst 21029 21030 21020 21035 21045
refl 479
law 21047
subst 21028 478 21020 21046 21048
subst 21019 21021 20819 21027 21049
refl 480
law 21051
subst 21018 479 20819 21050 21052
subst 20817 21011 20820 21016 21053
subst 20817 20820 20686 21010 21054
refl 481
law 21056
subst 20816 480 20686 21055 21057
subst 20682 20687 20676 20815 21058
subst 20681 481 20676 21059 21057
+ 20670 20726
+ 10130 21061
+ 20668 21062
+ 64 21063
+ 17 21064
+ 17 8361
+ 20690 21066
+ 10038 21067
+ 20688 21068
+ 1069 21069
+ 127 21070
= 21071 1
+ 17 21063
+ 64 21073
+ 127 21069
+ 1069 21075
= 21076 20702
= 21075 1
+ 17 21062
+ 20668 21079
+ 127 21068
+ 20688 21081
= 21082 20709
= 21081 1
+ 17 21061
+ 10130 21085
+ 127 21067
+ 10038 21087
= 21088 20716
= 21087 1
+ 20670 20727
+ 127 21066
+ 20690 21092
= 21093 20723
refl 21091
law 21095
subst 21094 20727 20672 20732 21096
+ 127 20723
+ 20690 128
= 21098 21099
spec 5776 20670 5777
spec 21100 20726 21101
subst 21090 21091 20673 21097 21102
refl 21086
law 21104
subst 21089 21085 20673 21103 21105
+ 127 20716
+ 10038 128
= 21107 21108
spec 5776 10130 5777
spec 21109 21061 21110
subst 21084 21086 20674 21106 21111
refl 21080
law 21113
subst 21083 21079 20674 21112 21114
+ 127 20709
+ 20688 128
= 21116 21117
spec 5776 20668 5777
spec 21118 21062 21119
subst 21078 21080 20675 21115 21120
refl 21074
law 21122
subst 21077 21073 20675 21121 21123
+ 127 20702
+ 1069 128
= 21125 21126
spec 5776 64 5777
spec 21127 21063 21128
subst 21072 21074 20676 21124 21129
= 20666 128
= 20665 1
+ 1 2246
+ 51 21133
* 21134 20726
+ 5 5638
+ 51 21136
* 21137 21066
= 21138 1
+ 20668 20844
+ 64 21140
+ 20726 21141
+ 20688 20846
+ 1069 21143
+ 21066 21144
= 21145 1
+ 20670 929
+ 10130 21147
+ 20668 21148
+ 64 21149
+ 5 21150
+ 20690 8361
+ 10038 21152
+ 20688 21153
+ 1069 21154
+ 17 21155
= 21156 1
+ 5 21149
+ 64 21158
+ 17 21154
+ 1069 21160
= 21161 20702
= 21160 1
+ 5 21148
+ 20668 21164
+ 17 21153
+ 20688 21166
= 21167 20709
= 21166 1
+ 5 21147
+ 10130 21170
+ 17 21152
+ 10038 21172
= 21173 20716
+ 17 20723
+ 20690 25
= 21175 21176
spec 15378 20670 15379
spec 21177 929 21178
refl 21171
law 21180
subst 21174 21170 21061 21179 21181
+ 17 20716
+ 10038 25
= 21183 21184
spec 15378 10130 15379
spec 21185 21147 21186
subst 21169 21171 21062 21182 21187
refl 21165
law 21189
subst 21168 21164 21062 21188 21190
+ 17 20709
+ 20688 25
= 21192 21193
spec 15378 20668 15379
spec 21194 21148 21195
subst 21163 21165 21063 21191 21196
refl 21159
law 21198
subst 21162 21158 21063 21197 21199
+ 17 20702
+ 1069 25
= 21201 21202
spec 15378 64 15379
spec 21203 21149 21204
subst 21157 21159 21064 21200 21205
+ 929 21141
+ 5 21207
+ 8361 21144
+ 17 21209
= 21210 25
= 21209 1
+ 929 21140
+ 64 21213
+ 8361 21143
+ 1069 21215
= 21216 20702
= 21215 1
+ 929 20844
+ 20668 21219
+ 8361 20846
+ 20688 21221
= 21222 20709
= 21221 1
+ 929 20670
+ 10130 21225
+ 8361 20690
+ 10038 21227
= 21228 20716
spec 20740 20670 20741
refl 21226
law 21231
subst 21229 21225 21147 21230 21232
+ 8361 20716
+ 10038 20738
= 21234 21235
+ 9818 8
+ 9818 1
+ 5 21238
= 21237 21239
all 21240
spec 34 929 2813
spec 21241 10130 21242
spec 21236 20670 21243
subst 21224 21226 21148 21233 21244
refl 21220
law 21246
subst 21223 21219 21148 21245 21247
+ 8361 20709
+ 20688 20738
= 21249 21250
spec 21241 20668 21242
spec 21251 20844 21252
subst 21218 21220 21149 21248 21253
refl 21214
law 21255
subst 21217 21213 21149 21254 21256
+ 8361 20702
+ 1069 20738
= 21258 21259
spec 21241 64 21242
spec 21260 21140 21261
subst 21212 21214 21150 21257 21262
refl 21208
law 21264
subst 21211 21207 21150 21263 21265
+ 21066 1
+ 17 20738
= 21267 21268
spec 15393 929 15394
spec 21269 21141 21270
subst 21146 21208 21151 21266 21271
subst 21146 21151 21064 21206 21272
* 51 20726
* 21133 20726
+ 21274 21275
* 51 21066
* 21136 21066
+ 21277 21278
= 21279 1
+ 20726 21275
+ 21066 21278
= 21282 21267
= 21278 1
+ 20668 20670
+ 21020 21285
+ 20688 20690
+ 21022 21287
= 21288 1
+ 10130 21285
+ 64 21290
+ 10038 21287
+ 1069 21292
= 21293 20702
+ 10038 20709
+ 20688 20716
= 21295 21296
+ 20776 1
+ 5 21298
= 20779 21299
all 21300
spec 34 10130 2813
spec 21301 20668 21302
spec 21297 20670 21303
refl 21291
law 21305
subst 21294 21290 21140 21304 21306
spec 21025 21285 21026
subst 21289 21291 21141 21307 21308
* 2246 20726
+ 21030 21310
* 5 21066
* 5638 21066
+ 21312 21313
= 21314 1
+ 21020 21310
+ 21022 21313
= 21317 21023
= 21313 1
* 2246 5
* 2246 929
+ 21320 21321
* 5638 17
* 5638 8361
+ 21323 21324
= 21325 1
+ 20668 21321
+ 20688 21324
= 21328 20709
= 21324 1
* 127 929
* 1 21331
* 142 8361
* 5 21333
= 21334 59
= 21333 1
* 378 127
* 751 142
= 21338 3629
refl 21337
law 21340
subst 21339 378 929 8367 21341
= 1 21338
* 142 268
= 10117 21344
spec 5659 17 5660
spec 21345 127 21346
subst 21343 21337 21331 21347 21341
subst 21336 21337 20898 21342 21348
subst 21336 20898 20669 20903 21349
refl 21332
law 21351
subst 21335 21331 20669 21350 21352
spec 5641 929 5643
subst 21330 21332 20670 21353 21354
refl 21327
law 21356
subst 21329 21321 20670 21355 21357
+ 1 21324
= 21325 21359
= 21323 1
* 1 163
* 5 161
= 21363 59
refl 21362
law 21365
subst 21364 163 8195 8364 21366
spec 5641 5 5643
subst 21361 21362 20668 21367 21368
refl 21322
law 21370
subst 21360 21320 20668 21369 21371
subst 21326 21327 21285 21358 21372
* 5638 25
+ 21323 5639
= 21374 21375
* 1787 8
* 1787 5
* 1787 1
+ 21378 21379
= 21377 21380
all 21381
spec 74 2246 2813
spec 21382 5 21383
spec 21376 929 21384
subst 21319 21322 21285 21373 21385
refl 21316
law 21387
subst 21318 21310 21285 21386 21388
+ 1 21313
= 21314 21390
refl 21311
law 21392
subst 21391 21030 21020 21035 21393
subst 21315 21316 21286 21389 21394
* 21136 1
+ 59 5639
= 21396 21397
spec 79 2246 20161
spec 21398 20726 21399
subst 21284 21311 21286 21395 21400
subst 21284 21286 21141 21309 21401
refl 21281
law 21403
subst 21283 21275 21141 21402 21404
+ 1 21278
= 21279 21406
= 21277 1
* 51 929
+ 1952 21409
* 51 8361
+ 6487 21411
= 21412 1
+ 5 21409
+ 17 21411
= 21415 25
spec 56 929 2813
refl 21414
law 21418
subst 21416 21409 929 21417 21419
+ 1 21411
= 21412 21421
refl 21410
law 21423
subst 21422 1952 5 14781 21424
subst 21413 21414 20726 21420 21425
* 51 25
+ 6487 55
= 21427 21428
spec 15120 5 15121
spec 21429 929 21430
subst 21408 21410 20726 21426 21431
refl 21276
law 21433
subst 21407 21274 20726 21432 21434
subst 21280 21281 21142 21405 21435
* 21137 1
+ 55 21396
= 21437 21438
spec 14793 21133 14794
spec 21439 20726 21440
subst 21139 21276 21142 21436 21441
subst 21139 21142 21064 21273 21442
* 21134 475
* 21137 752
= 21445 21437
refl 21444
law 21447
subst 21446 475 20726 21042 21448
* 1 752
= 20665 21450
= 696 1
+ 21133 51
+ 21136 51
= 21454 1
+ 51 2246
+ 1 21456
+ 5 246
= 21458 15062
spec 34 1 2813
spec 33 51 21460
spec 21459 2246 21461
+ 2246 51
+ 1 21463
+ 5638 51
+ 5 21465
= 21466 8
+ 5638 1
+ 1 5638
= 21468 21469
spec 15 2246 2813
spec 21470 51 21471
refl 21464
law 21473
subst 21467 21463 21456 21472 21474
+ 21136 1
+ 5 21468
= 21476 21477
spec 22 2246 20040
spec 21478 51 21479
subst 21455 21464 21457 21475 21480
subst 21455 21457 21134 21462 21481
s 21133
= 1 21454
+ 21133 0
s 21485
+ 21136 0
s 21487
= 21488 208
add0 21133
law 21490
refl 21486
law 21492
subst 21489 21485 21133 21491 21493
addS 21133 0
law 21495
subst 21455 21486 21483 21494 21496
refl 21453
law 21498
subst 21484 21453 21483 21497 21499
= 696 208
= 598 1
* 5712 1
* 5768 5
= 21504 1
+ 55 268
+ 1952 761
= 21507 1
+ 1 268
+ 5 761
= 21510 8
refl 21509
law 21512
subst 21511 268 2246 5648 21513
+ 1 761
= 21507 21515
refl 21506
law 21517
subst 21516 55 1 14486 21518
subst 21508 21509 21133 21514 21519
spec 14788 1 14795
subst 21505 21506 21133 21520 21521
= 598 64
refl 318
law 21524
subst 21523 313 5712 14815 21525
subst 21502 21503 21133 21522 21526
refl 474
law 21528
subst 21501 318 21133 21527 21529
subst 21452 21483 21453 21500 21530
subst 21452 21453 21134 21482 21531
refl 476
law 21533
subst 21451 474 21134 21532 21534
subst 21132 21444 21135 21449 21535
subst 21132 21135 21064 21443 21536
refl 477
law 21538
subst 21131 476 21064 21537 21539
subst 20667 21065 20676 21130 21540
subst 20667 20676 481 21060 21541
gen 21542
gen 21543
gen 21544
gen 21545
mp 486 20664 21546
intro 21547
imp 453 19515
all 21549
imp 21550 89
all 21551
imp 21552 89
imp 219 21553
all 21554
spec 21554 1 2813
mp 107 21556 14540
intro 21557
imp 317 19515
all 21559
imp 21560 89
all 21561
imp 21562 89
imp 409 21563
imp 21554 21564
all 21565
imp 8510 464
all 21567
imp 21568 89
all 21569
imp 21570 89
imp 112 21571
ind 21554
s 17670
* 21574 1
* 333 0
s 21576
= 21575 21577
imp 21578 89
all 21579
imp 21580 89
imp 8510 21581
all 21582
spec 21569 0 2813
imp 112 201
imp 1970 21585
spec 9244 0 9245
spec 21586 1 21587
mp 8510 21588 2813
mp 112 21589 11154
mp 195 15647 21590
intro 21591
dne 21592
intro 21593
gen 21594
mp 21583 21584 21595
intro 21596
intro 21597
mp 21572 21573 21598
spec 18777 5 18778
mp 117 21600 18780
mp 409 21601 2813
mp 219 2813 21602
* 16406 17
s 21604
= 19523 21605
imp 21606 89
all 21607
imp 21608 89
imp 8698 21609
all 21610
imp 21611 89
all 21612
imp 21613 89
* 414 5
= 21615 19698
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
* 544 5
= 21622 19709
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 786 21629
imp 13972 21630
imp 18431 21631
imp 10377 21632
imp 17665 2957
imp 259 21634
all 21635
* 715 5
s 19734
= 21637 21638
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 409 21645
imp 10312 21646
imp 21636 21647
imp 10406 21648
all 21649
imp 393 3057
imp 259 21651
all 21652
* 2008 5
* 1043 1
s 21655
= 21654 21656
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 409 21663
imp 405 21664
imp 21653 21665
imp 10443 21666
all 21667
all 21668
spec 430 127 2813
spec 21669 17 21670
spec 21650 17 21671
spec 21633 5 21672
mp 389 21673 2813
mp 401 21674 2813
mp 8454 21675 8456
mp 2029 21676 2813
* 19820 17
s 21678
= 19846 21679
imp 21680 89
all 21681
imp 21682 89
imp 8742 21683
all 21684
imp 21685 89
all 21686
imp 21687 89
* 8700 1
* 18666 17
s 21690
= 21689 21691
imp 21692 89
all 21693
imp 21694 89
imp 9229 21695
all 21696
imp 21697 89
all 21698
imp 21699 89
* 142 21679
+ 21701 17
* 19820 21702
s 21703
= 19846 21704
imp 21705 89
all 21706
imp 21707 89
imp 8742 21708
all 21709
* 17 19698
+ 21711 1
spec 21698 21712 2813
* 2008 1
= 21714 5
imp 21715 89
all 21716
imp 21717 89
s 19922
* 19572 21719
* 127 21719
+ 21721 5
* 16406 21722
s 21723
= 1 21704
* 19820 1
s 21726
* 142 21727
+ 21728 1
* 19820 21729
s 21730
* 19822 21727
= 21731 21732
* 18666 1
s 21734
* 5 21735
+ 21736 1
* 18666 21737
s 21738
* 18666 5
s 21740
* 21741 21735
= 21739 21742
all 21743
spec 441 16406 2813
spec 21744 127 21745
spec 21733 5 21746
refl 21724
law 21748
subst 21725 21724 21720 21747 21749
imp 9445 89
* 19822 21679
= 19846 21752
imp 21753 89
all 21754
imp 21755 89
* 18666 394
s 21757
= 21714 21758
imp 21759 89
all 21760
imp 21761 89
* 21758 5
= 21714 21763
imp 21764 89
all 21765
imp 21766 89
imp 21762 21767
= 19779 17
imp 21769 89
all 21770
imp 21771 89
= 19779 69
imp 21773 89
all 21774
imp 21775 89
imp 21772 21776
all 21777
* 208 542
s 21779
spec 279 21780 2813
spec 21778 19572 21781
spec 21768 21719 21782
= 21689 21758
imp 21784 89
all 21785
imp 21786 89
imp 8805 21787
spec 21788 1 2813
spec 224 142 14195
spec 281 142 10322
mp 8742 21791 2813
mp 2860 21790 21792
mp 21751 21793 2813
mp 760 21789 21794
mp 19850 21783 21795
mp 21756 2813 21796
intro 21797
* 18666 127
s 21799
* 21758 21800
= 21689 21801
imp 21802 89
all 21803
imp 21804 89
subst 1205 1 142 2813 5423
* 2078 720
s 21807
* 21808 1
= 21809 5
imp 21810 89
all 21811
imp 21812 89
* 21719 19572
= 1 21752
* 19822 1
* 1 19822
= 21816 21817
spec 66 19572 2813
spec 21818 21719 21819
refl 21720
law 21821
subst 21815 21720 21814 21820 21822
* 8018 1
= 21824 21679
imp 21825 89
all 21826
imp 21827 89
= 21809 21800
imp 21829 89
all 21830
imp 21831 89
* 21800 5
= 21809 21833
imp 21834 89
all 21835
imp 21836 89
imp 21832 21837
* 2470 896
s 21839
* 21840 1
= 21841 17
imp 21842 89
all 21843
imp 21844 89
= 21841 69
imp 21846 89
all 21847
imp 21848 89
imp 21845 21849
all 21850
spec 279 7989 2813
spec 21851 21719 21852
spec 21838 19572 21853
* 7989 17
= 21855 21719
spec 21826 17 2813
mp 21856 21857 2813
intro 21858
mp 21828 21854 21859
subst 21813 21814 21720 21823 21860
subst 21805 142 1 21806 21861
mp 21756 2813 21862
intro 21863
mp 21751 21798 21864
intro 21865
dne 21866
subst 21718 21720 21724 21750 21867
intro 21868
gen 21869
mp 21710 21713 21870
intro 21871
mp 21700 2813 21872
intro 21873
gen 21874
mp 21618 2813 21875
intro 21876
dne 21877
mp 21688 2813 21878
intro 21879
gen 21880
mp 21621 21677 21881
intro 21882
dne 21883
mp 21614 2813 21884
intro 21885
gen 21886
mp 21552 21603 21887
intro 21888
dne 21889
intro 21890
intro 21891
gen 21892
mp 21566 21599 21893
mp 21555 21558 21894
intro 21895
intro 21896
gen 21897
gen 21898
mp 473 21548 21899
intro 21900
* 17 14588
+ 21902 5
* 127 21903
s 21904
= 21905 1
* 5 1361
* 1 21907
+ 2552 1069
+ 21908 21909
+ 51 21910
s 378
* 21912 14588
= 1 21913
= 21913 1
+ 51 1069
+ 51 2552
* 21916 21917
+ 51 929
* 21919 14622
= 21920 1
+ 21908 1069
+ 21917 21922
* 5 20669
+ 21924 929
+ 14622 21925
= 21926 1
+ 2552 21922
+ 51 21928
+ 8195 21925
+ 51 21930
= 21931 246
+ 21924 1
+ 8195 21933
+ 8195 1
+ 21924 21935
= 21934 21936
+ 945 8
+ 5 14626
= 21938 21939
all 21940
spec 34 2552 2813
spec 21941 21908 21942
spec 21937 1069 21943
refl 21929
law 21945
subst 21932 21928 21910 21944 21946
+ 14622 1
+ 51 21935
= 21948 21949
spec 15064 2552 15065
spec 21950 21922 21951
subst 21927 21929 21911 21947 21952
* 51 21917
* 1069 21917
+ 21954 21955
* 51 14622
* 929 14622
+ 21957 21958
= 21959 1
+ 21917 21955
+ 14622 21958
= 21962 21948
= 21958 1
+ 1069 21908
+ 1 929
= 930 21966
spec 15 1069 2813
spec 21967 21908 21968
* 1069 2552
+ 20961 21970
* 929 51
* 929 8195
+ 21972 21973
= 21974 1
+ 1069 21970
+ 929 21973
= 21977 930
= 21973 1
* 1 1361
* 5 21980
* 5 13808
* 17 21982
= 21983 1
* 64 1361
spec 20970 1361 20971
* 59 1361
* 69 13808
* 1 13808
= 21988 21989
refl 21987
law 21991
subst 21990 59 64 9480 21992
= 1 21988
spec 10053 1 10054
spec 84 1361 21995
subst 21994 21987 21981 21996 21992
subst 21984 21987 21985 21993 21997
subst 21984 21985 21908 21986 21998
* 17 2552
* 5 22000
* 127 8195
* 17 22002
= 22003 70
= 22002 1
* 2552 17
spec 10166 17 10167
* 70 17
* 163 127
= 22009 2246
refl 22008
law 22011
subst 22010 70 2552 9675 22012
= 1 22009
spec 10052 17 10177
subst 22014 22008 22000 22015 22012
subst 22005 22008 22006 22013 22016
subst 22005 22006 21980 22007 22017
refl 22001
law 22019
subst 22004 22000 21980 22018 22020
spec 11819 2552 11820
subst 21979 22001 21981 22021 22022
subst 21979 21981 21908 21999 22023
refl 21976
law 22025
subst 21978 21970 21908 22024 22026
+ 1 21973
= 21974 22028
spec 53 1069 2813
refl 21971
law 22031
subst 22029 20961 1069 22030 22032
subst 21975 21976 21965 22027 22033
* 929 246
+ 21972 10159
= 22035 22036
* 8361 8
+ 10040 10187
= 22038 22039
all 22040
spec 74 1069 2813
spec 22041 51 22042
spec 22037 2552 22043
subst 21964 21971 21965 22034 22044
subst 21964 21965 21922 21969 22045
refl 21961
law 22047
subst 21963 21955 21922 22046 22048
+ 1 21958
= 21959 22050
= 21957 1
* 51 2552
+ 1233 22053
* 51 8195
+ 1233 22055
= 22056 1
+ 51 22053
+ 51 22055
= 22059 246
spec 56 2552 2813
refl 22058
law 22062
subst 22060 22053 2552 22061 22063
+ 1 22055
= 22056 22065
refl 22054
law 22067
subst 22066 1233 51 8248 22068
subst 22057 22058 21917 22064 22069
spec 15116 2552 15122
subst 22052 22054 21917 22070 22071
refl 21956
law 22073
subst 22051 21954 21917 22072 22074
subst 21960 21961 21923 22049 22075
* 21919 1
+ 55 10159
= 22077 22078
spec 14793 1069 14794
spec 22079 21917 22080
subst 21921 21956 21923 22076 22081
subst 21921 21923 21911 21953 22082
* 21916 432
* 21919 14588
= 22085 22077
= 14588 1
+ 2552 51
+ 1 8195
= 21935 22089
spec 15 2552 2813
spec 22090 51 22091
s 2552
= 1 14625
= 14625 1
+ 2552 0
s 22096
= 14641 208
add0 2552
law 22099
refl 22097
law 22101
subst 22098 22096 2552 22100 22102
addS 2552 0
law 22104
subst 22095 22097 22093 22103 22105
refl 22088
law 22107
subst 22094 22088 22093 22106 22108
= 14588 208
refl 432
law 22111
subst 22110 70 2552 9675 22112
subst 22087 22093 22088 22109 22113
subst 22087 22088 21917 22092 22114
refl 22084
law 22116
subst 22086 432 21917 22115 22117
* 1 14588
= 21913 22119
= 21912 1
+ 1069 51
spec 21967 51 21968
+ 929 51
= 1 22124
= 22124 1
+ 1069 0
s 22127
+ 929 0
s 22129
= 22130 208
add0 1069
law 22132
refl 22128
law 22134
subst 22131 22127 1069 22133 22135
addS 1069 0
law 22137
subst 22126 22128 1070 22136 22138
refl 22122
law 22140
subst 22125 22122 1070 22139 22141
= 21912 208
refl 437
law 22144
subst 22143 69 1069 9556 22145
subst 22121 1070 22122 22142 22146
subst 22121 22122 21916 22123 22147
refl 438
law 22149
subst 22120 437 21916 22148 22150
subst 21915 22084 21918 22118 22151
subst 21915 21918 21911 22083 22152
subst 21914 438 21911 22153 22150
+ 21910 51
+ 8195 929
+ 21924 22156
+ 22157 51
= 22158 1
+ 51 21909
+ 21908 22160
+ 21924 246
+ 51 21933
= 22162 22163
* 17 20689
+ 22165 8
+ 22165 1
+ 5 22167
= 22166 22168
all 22169
spec 34 21908 2813
spec 22170 51 22171
spec 22164 21909 22172
+ 21909 51
+ 21908 22174
+ 22156 51
+ 21924 22176
= 22177 21933
= 22176 1
+ 2552 21916
+ 8195 246
= 22181 21949
spec 21941 51 21942
spec 22182 1069 22183
+ 2552 22122
+ 8195 22124
= 22186 21935
refl 22185
law 22188
subst 22187 22122 21916 22123 22189
+ 22156 1
+ 8195 930
= 22191 22192
+ 945 5
+ 22194 1
= 22195 21938
all 22196
spec 23 2552 2813
spec 22197 1069 22198
spec 22193 51 22199
subst 22179 22185 22180 22190 22200
subst 22179 22180 22160 22184 22201
refl 22175
law 22203
subst 22178 22174 22160 22202 22204
+ 22157 1
+ 21924 22191
= 22206 22207
+ 22165 5
+ 22209 1
= 22210 22166
all 22211
spec 23 21908 2813
spec 22212 21909 22213
spec 22208 51 22214
subst 22159 22175 22161 22205 22215
subst 22159 22161 21911 22173 22216
s 21910
= 1 22158
+ 21910 0
s 22220
+ 22157 0
s 22222
= 22223 208
add0 21910
law 22225
refl 22221
law 22227
subst 22224 22220 21910 22226 22228
addS 21910 0
law 22230
subst 22159 22221 22218 22229 22231
refl 22155
law 22233
subst 22219 22155 22218 22232 22234
= 21905 208
= 21904 1
* 1 1069
+ 22238 5
+ 1 22239
* 17 22240
* 5 929
+ 22242 17
+ 5 22243
* 127 22244
= 22245 1
* 17 22239
+ 70 22247
* 127 22243
+ 163 22249
= 22250 1
+ 2552 22247
+ 8195 22249
= 22253 21935
= 22249 1
* 17 22238
+ 22256 69
* 127 22242
+ 22258 378
= 22259 1
+ 21908 69
+ 21924 378
= 22262 21933
refl 22261
law 22264
subst 22263 69 1069 9556 22265
+ 1 378
= 22259 22267
= 22258 1
* 17 1069
* 1 22270
* 5 21331
= 22272 59
= 21331 1
* 1069 17
spec 11819 17 11820
* 69 17
= 21337 2246
refl 22277
law 22279
subst 22278 69 1069 9556 22280
= 1 21337
spec 11829 17 11830
subst 22282 22277 22270 22283 22280
subst 22274 22277 22275 22281 22284
subst 22274 22275 21907 22276 22285
refl 22271
law 22287
subst 22273 22270 21907 22286 22288
* 2552 1069
spec 10166 1069 10167
* 70 1069
* 163 929
= 22293 10130
refl 22292
law 22295
subst 22294 70 2552 9675 22296
= 1 22293
spec 10052 1069 10177
subst 22298 22292 22256 22299 22296
subst 22269 22292 22290 22297 22300
subst 22269 22290 22271 22291 22301
subst 22269 22271 21908 22289 22302
refl 22257
law 22304
subst 22268 22256 21908 22303 22305
subst 22260 22261 21922 22266 22306
+ 22242 1
* 127 22308
+ 22258 268
= 22309 22310
spec 20876 22238 20877
spec 22311 5 22312
subst 22255 22257 21922 22307 22313
refl 22252
law 22315
subst 22254 22247 21922 22314 22316
+ 1 22249
= 22250 22318
refl 22248
law 22320
subst 22319 70 2552 9675 22321
subst 22251 22252 21928 22317 22322
spec 20876 1 20877
spec 20104 22239 22324
subst 22246 22248 21928 22323 22325
subst 22246 21928 21910 21944 22326
= 21904 268
= 21903 1
+ 22239 1
+ 22243 5
= 22331 1
+ 22238 13
+ 22242 8
+ 5 22308
= 22334 22335
* 17 8361
+ 22337 8
+ 22337 1
+ 5 22339
= 22338 22340
all 22341
spec 34 22238 2813
spec 22342 1 22343
spec 22336 5 22344
+ 22238 8
+ 22242 18
= 22347 22308
refl 22346
law 22349
subst 22348 8 13 12515 22350
+ 22243 1
+ 22242 25
= 22352 22353
+ 22337 5
+ 22355 1
= 22356 22338
all 22357
spec 23 22238 2813
spec 22358 5 22359
spec 22354 1 22360
subst 22332 22346 22333 22351 22361
subst 22332 22333 22240 22345 22362
= 21903 13
= 21902 1
* 5 21917
* 17 14622
= 22367 1
+ 5 22238
spec 10831 22238 10832
* 5 2552
+ 15080 22371
* 17 8195
+ 9588 22373
= 22374 1
+ 5 22371
+ 17 22373
= 22377 25
= 22373 1
* 64 17
spec 20970 17 20971
* 59 17
* 69 127
= 22383 2246
refl 22382
law 22385
subst 22384 59 64 9480 22386
= 1 22383
spec 84 17 21995
subst 22388 22382 22371 22389 22386
subst 22379 22382 22380 22387 22390
subst 22379 22380 22238 22381 22391
refl 22376
law 22393
subst 22378 22371 22238 22392 22394
+ 1 22373
= 22374 22396
refl 22372
law 22398
subst 22397 15080 5 5425 22399
subst 22375 22376 22369 22395 22400
spec 20120 2552 20121
subst 22368 22372 22369 22401 22402
subst 22368 22369 22239 22370 22403
= 21902 70
refl 433
law 22406
subst 22405 432 21917 22115 22407
subst 22365 22366 22239 22404 22408
refl 434
law 22410
subst 22364 433 22239 22409 22411
subst 22329 22330 22240 22363 22412
refl 435
law 22414
subst 22328 434 22240 22413 22415
subst 22237 22241 21910 22327 22416
refl 436
law 22418
subst 22236 435 21910 22417 22419
subst 21906 22218 22155 22235 22420
subst 21906 22155 21911 22217 22421
subst 21906 21911 438 22154 22422
gen 22423
gen 22424
gen 22425
mp 442 21901 22426
intro 22427
* 878 5
* 7989 1
s 22430
= 22429 22431
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
= 58 394
imp 22439 89
all 22440
spec 18430 208 2813
spec 250 1 2813
mp 250 22442 22443
spec 10329 127 10330
+ 208 5
= 22446 17
spec 451 5 2813
+ 6 17
= 22449 1
+ 51 13
+ 183 5
= 1 22452
= 22452 1
+ 5710 5
= 22455 1
+ 51 18
= 22457 246
refl 15062
law 22459
subst 22458 8 13 12515 22460
spec 15480 1 15481
subst 22456 15062 22451 22461 22462
= 22452 13
refl 7
law 22465
subst 22464 6 14789 15534 22466
subst 22454 15061 22451 22463 22467
subst 22453 7 22451 22468 22466
+ 246 5
spec 15063 5 15066
= 22449 42
refl 22446
law 22473
subst 22472 208 246 14493 22474
subst 22450 22470 22451 22471 22475
subst 22450 22451 7 22469 22476
subst 22450 7 17 2813 22477
mp 22447 22448 22478
intro 22479
mp 453 22445 22480
mp 13875 22481 2813
mp 786 22444 22482
* 8414 5
s 21824
= 22484 22485
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
all 22490
imp 22491 89
* 878 1
* 877 877
* 877 22494
s 22495
= 22493 22496
imp 22497 89
all 22498
= 246 877
imp 22500 89
all 22501
imp 22502 89
spec 376 410 2813
= 246 598
imp 22505 89
all 22506
imp 22507 89
imp 259 22508
imp 17627 22509
spec 266 183 2813
spec 22510 394 22511
mp 17623 22512 19676
mp 10406 22513 2813
mp 22503 22504 22514
* 16391 5
s 21809
= 22516 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
* 591 8413
* 14134 22525
+ 22526 5
* 8414 22527
= 22528 22485
imp 22529 89
all 22530
imp 22531 89
* 313 877
* 4992 22533
+ 22534 1
spec 22522 22535 2813
* 878 22535
* 7989 22534
s 22538
= 22537 22539
spec 22530 22534 2813
= 22528 1
* 878 22534
+ 22543 22493
* 8414 22526
+ 22545 22484
= 22546 1
+ 22543 22496
* 8413 8413
* 8413 22549
s 22550
+ 22545 22551
= 22552 1
* 543 22534
s 22554
+ 22543 22555
* 913 22526
s 22557
+ 22545 22558
= 22559 1
+ 878 543
* 22561 22534
s 22562
+ 8414 913
* 22564 22526
s 22565
* 1 22526
s 22567
= 22566 22568
= 1 8018
= 8018 1
+ 313 183
* 22572 542
s 22573
+ 591 313
* 22575 549
s 22576
= 22577 1
+ 877 543
s 22579
= 1 22564
+ 8414 1
+ 8413 1
s 22583
= 22582 22584
spec 11 877 2813
spec 22585 543 22586
refl 22561
law 22588
subst 22581 22561 22580 22587 22589
= 22577 208
* 22575 1
+ 601 318
= 22592 22593
+ 593 5
* 22595 1
+ 18979 59
= 22596 22597
all 22598
spec 80 313 2813
spec 22599 183 22600
spec 22594 542 22601
refl 22574
law 22603
subst 22591 22573 22579 22602 22604
subst 22578 22580 22561 22590 22605
s 5534
= 8018 22607
+ 313 17
s 22609
= 1 22575
addS 313 17
law 22612
refl 22572
law 22614
subst 22611 22572 22610 22613 22615
= 593 208
+ 591 127
= 1 22618
refl 22609
law 22620
subst 22619 22609 142 2813 22621
refl 591
law 22623
subst 22617 142 22609 22622 22624
subst 20247 22610 22572 22616 22625
refl 7989
law 22627
subst 22608 591 22572 22626 22628
subst 22571 22574 22561 22606 22629
subst 22570 7989 22561 22630 22628
refl 22563
law 22632
subst 22569 22561 7989 22631 22633
+ 22543 22554
s 22635
+ 22545 22557
s 22637
= 22638 208
= 1 22565
* 22564 1
* 8414 1
* 913 1
+ 22642 22643
= 22641 22644
+ 16391 5
* 22646 1
* 16391 1
+ 22648 59
= 22647 22649
all 22650
spec 80 878 2813
spec 22651 543 22652
spec 22645 22534 22653
refl 22562
law 22655
subst 22640 22562 22635 22654 22656
refl 22636
law 22658
subst 22639 22635 22562 22657 22659
addS 22543 22554
law 22661
subst 22560 22636 22563 22660 22662
subst 22560 22563 22539 22634 22663
+ 22545 208
= 22552 22665
= 1 22557
= 22557 1
* 183 4992
* 542 22533
* 22669 22670
* 549 22525
* 1 22672
= 22673 22550
* 313 14134
= 1 22675
= 22675 1
* 313 17682
* 591 14125
= 22679 601
refl 22678
law 22681
subst 22680 17682 542 2813 22682
+ 22242 8195
+ 1069 22684
+ 5 22685
= 1 22679
= 22679 1
+ 5 1069
* 5712 22689
* 5768 20671
= 22691 1
+ 22689 22684
+ 20671 1
+ 17 930
= 22694 22695
spec 15393 1069 15394
spec 22696 22684 22697
* 51 22689
* 127 22689
+ 22699 22700
* 51 20671
* 142 20671
+ 22702 22703
= 22704 1
+ 22689 22700
+ 20671 22703
= 22707 22694
= 22703 1
+ 8195 22242
spec 14628 22242 14629
* 127 1069
+ 163 22712
* 142 929
+ 161 22714
= 22715 1
+ 8195 22712
+ 945 22714
= 22718 14626
= 22714 1
* 5 378
* 17 751
= 22722 70
refl 22721
law 22724
subst 22723 378 929 8367 22725
* 8195 17
spec 10049 17 10055
* 163 17
* 161 127
= 22730 2246
refl 22729
law 22732
subst 22731 163 8195 8364 22733
= 1 22730
spec 10064 17 10065
subst 22735 22729 22712 22736 22733
subst 22720 22729 22727 22734 22737
subst 22720 22727 22721 22728 22738
subst 22720 22721 22242 22726 22739
refl 22717
law 22741
subst 22719 22712 22242 22740 22742
+ 1 22714
= 22715 22744
refl 22713
law 22746
subst 22745 163 8195 8364 22747
subst 22716 22717 22710 22743 22748
* 142 25
+ 161 1620
= 22750 22751
* 394 8
+ 1586 1588
= 22753 22754
all 22755
spec 74 127 2813
spec 22756 5 22757
spec 22752 1069 22758
subst 22709 22713 22710 22749 22759
subst 22709 22710 22684 22711 22760
refl 22706
law 22762
subst 22708 22700 22684 22761 22763
+ 1 22703
= 22704 22765
= 22702 1
* 51 1069
+ 1952 22768
+ 6487 21409
= 22770 1
+ 5 22768
+ 17 21409
= 22773 25
spec 56 1069 2813
refl 22772
law 22776
subst 22774 22768 1069 22775 22777
+ 1 21409
= 22770 22779
refl 22769
law 22781
subst 22780 1952 5 14781 22782
subst 22771 22772 22689 22778 22783
spec 21429 1069 21430
subst 22767 22769 22689 22784 22785
refl 22701
law 22787
subst 22766 22699 22689 22786 22788
subst 22705 22706 22693 22764 22789
spec 14788 22689 14795
subst 22692 22701 22693 22790 22791
subst 22692 22693 22686 22698 22792
* 5712 17682
* 5768 14125
= 22795 14786
= 14125 1
* 5710 5
* 5712 17
= 22799 1
+ 1952 69
+ 6487 378
= 22802 1
+ 5 69
+ 17 378
= 22805 25
refl 22804
law 22807
subst 22806 69 1069 9556 22808
= 22802 22267
refl 22801
law 22811
subst 22810 1952 5 14781 22812
subst 22803 22804 22689 22809 22813
= 21503 21506
spec 14793 17 14794
spec 22815 5 22816
subst 22800 22801 22689 22814 22817
= 14125 2552
refl 17682
law 22820
subst 22819 183 5710 5758 22821
subst 22797 22798 22689 22818 22822
refl 22794
law 22824
subst 22796 17682 22689 22823 22825
* 1 14125
= 22679 22827
subst 22828 313 5712 14815 22682
subst 22688 22794 22690 22826 22829
subst 22688 22690 22686 22793 22830
subst 22687 22678 22686 22831 22682
* 5710 14764
+ 17 945
* 5712 22834
= 22835 1
+ 1069 22242
+ 14764 22837
+ 929 22337
+ 22834 22839
= 22840 1
+ 8195 22837
+ 5 22842
+ 945 22839
+ 17 22844
= 22845 25
= 22844 1
+ 1069 22710
+ 945 22337
+ 929 22849
= 22850 930
refl 22848
law 22852
subst 22851 22710 22684 22711 22853
+ 945 930
+ 929 14626
= 22855 22856
+ 2086 8
+ 2086 1
+ 5 22859
= 22858 22860
all 22861
spec 34 8195 2813
spec 22862 1069 22863
spec 22857 22242 22864
subst 22847 22848 22685 22854 22865
refl 22843
law 22867
subst 22846 22842 22685 22866 22868
+ 22834 1
+ 17 14626
= 22870 22871
spec 15393 8195 15394
spec 22872 22837 22873
subst 22841 22843 22686 22869 22874
* 51 14764
* 17 14764
+ 22876 22877
* 51 22834
* 127 22834
+ 22879 22880
= 22881 1
+ 14764 22877
+ 22834 22880
= 22884 22870
= 22880 1
+ 69 22373
* 127 945
+ 378 22888
= 22889 1
+ 1069 22373
+ 929 22888
= 22892 930
= 22888 1
* 1069 127
spec 11819 127 11820
* 378 142
= 22897 3629
refl 22383
law 22899
subst 22898 69 1069 9556 22900
= 1 22897
spec 11829 127 11830
subst 22902 22383 22373 22903 22900
subst 22894 22383 22895 22901 22904
subst 22894 22895 22242 22896 22905
refl 22891
law 22907
subst 22893 22373 22242 22906 22908
+ 1 22888
= 22889 22910
refl 22887
law 22912
subst 22911 69 1069 9556 22913
subst 22890 22891 22837 22909 22914
* 127 25
+ 378 268
= 22916 22917
spec 20876 5 20877
spec 22918 8195 22919
subst 22886 22887 22837 22915 22920
refl 22883
law 22922
subst 22885 22877 22837 22921 22923
+ 1 22880
= 22881 22925
= 22879 1
+ 1952 22055
* 51 945
+ 6487 22929
= 22930 1
+ 5 22055
+ 17 22929
= 22933 25
spec 56 8195 2813
refl 22932
law 22936
subst 22934 22055 8195 22935 22937
+ 1 22929
= 22930 22939
refl 22928
law 22941
subst 22940 1952 5 14781 22942
subst 22931 22932 14764 22938 22943
spec 21429 8195 21430
subst 22927 22928 14764 22944 22945
refl 22878
law 22947
subst 22926 22876 14764 22946 22948
subst 22882 22883 22838 22924 22949
spec 22815 14764 22816
subst 22836 22878 22838 22950 22951
subst 22836 22838 22686 22875 22952
* 5710 4992
* 5712 14134
= 22955 21503
refl 22954
law 22957
subst 22956 4992 14764 14819 22958
* 1 14134
= 22675 22960
refl 22669
law 22962
subst 22961 183 5710 5758 22963
subst 22677 22954 22833 22959 22964
subst 22677 22833 22686 22953 22965
subst 22677 22686 22678 22832 22966
subst 22677 22678 877 22683 22967
subst 22676 22669 877 22968 22963
* 8413 1
= 22970 22550
= 1 22672
= 22672 1
* 542 313
* 22974 877
* 549 591
* 22976 8413
* 1 8413
= 22977 22978
spec 11700 313 11701
refl 22975
law 22981
subst 22979 22974 877 22980 22982
= 1 22977
* 22976 1
* 549 601
= 22985 22986
spec 11726 313 11727
spec 22987 877 22988
subst 22984 22975 22670 22989 22982
subst 22973 22975 22494 22983 22990
refl 22670
law 22992
subst 22972 22670 22494 22991 22993
refl 22495
law 22995
subst 22971 22494 22670 22994 22996
subst 22674 877 22669 22969 22997
* 14134 1
* 913 22999
* 22675 2913
= 23000 23001
* 7973 59
* 598 3013
= 23003 23004
all 23005
* 6401 59
* 2219 70
= 23007 23008
all 23009
all 23010
spec 384 183 2813
spec 23011 542 23012
spec 23006 4992 23013
spec 23002 22533 23014
subst 22668 22671 22495 22998 23015
refl 22554
law 23017
subst 22667 22554 22495 23016 23018
refl 22548
law 23020
subst 22666 22495 22554 23019 23021
subst 22553 22556 22539 22664 23022
+ 22545 1
= 22546 23024
refl 22544
law 23026
subst 23025 22493 22496 2813 23027
subst 22547 22548 22539 23023 23028
+ 22526 1
* 8414 23030
+ 22545 22642
= 23031 23032
* 16391 8
+ 22516 22648
= 23034 23035
all 23036
spec 74 878 2813
spec 23037 22534 23038
spec 23033 1 23039
subst 22542 22544 22539 23029 23040
mp 22540 22541 23041
intro 23042
mp 22532 22536 23043
intro 23044
mp 22524 2813 23045
intro 23046
gen 23047
mp 22499 22515 23048
intro 23049
dne 23050
mp 22492 2813 23051
intro 23052
gen 23053
mp 22441 22483 23054
intro 23055
dne 23056
mp 22438 2813 23057
intro 23058
gen 23059
mp 408 2813 23060
intro 23061
dne 23062
intro 23063
intro 23064
intro 23065
intro 23066
gen 23067
gen 23068
gen 23069
gen 23070
mp 431 22428 23071
intro 23072
* 751 69
= 23074 1
* 127 83
* 127 69
* 142 23077
= 23078 1
* 127 20969
* 161 163
= 1 23081
spec 10064 70 10065
refl 380
law 23084
subst 23082 380 23080 23083 23085
= 23078 1620
= 23077 1
* 17 163
= 1 23089
= 23089 1
= 23089 70
refl 20969
law 23093
subst 23092 70 2552 9675 23094
subst 23091 22371 22238 22392 23095
subst 23090 20969 22238 23096 23094
* 17 64
= 22712 1
* 1 69
= 22721 59
refl 23100
law 23102
subst 23101 69 1069 9556 23103
* 2552 5
spec 10166 5 10167
* 70 5
= 22729 2552
refl 23107
law 23109
subst 23108 70 2552 9675 23110
= 1 22729
spec 10052 5 10177
subst 23112 23107 23098 23113 23110
subst 23099 23107 23105 23111 23114
subst 23099 23105 23100 23106 23115
subst 23099 23100 22238 23104 23116
= 23077 268
refl 83
law 23119
subst 23118 59 64 9480 23120
subst 23088 23098 22238 23117 23121
subst 23088 22238 20969 23097 23122
refl 23076
law 23124
subst 23087 83 20969 23123 23125
subst 23079 23080 380 23086 23126
spec 21345 59 21346
subst 23075 23076 380 23127 23128
gen 23129
gen 23130
gen 23131
gen 23132
mp 385 23073 23133
intro 23134
* 17 1361
s 23136
= 13062 23137
imp 23138 89
all 23139
imp 23140 89
s 59
* 6 23142
= 23143 371
spec 23139 23142 2813
s 64
* 208 23146
* 1 13602
s 23148
= 23147 23149
* 6 5
s 23151
* 7633 23152
= 23153 1
+ 13602 23148
+ 13602 23155
+ 13602 23156
+ 1 23157
+ 1 23158
+ 1 23159
+ 51 23160
+ 51 23161
* 208 14085
s 23163
* 6 1243
s 23165
= 1 23166
= 23166 1
+ 23161 51
+ 369 370
+ 369 23170
+ 369 23171
+ 5 23172
+ 5 23173
+ 5 23174
+ 51 23175
+ 23176 51
= 23177 1
+ 23160 51
+ 51 23179
+ 23175 51
+ 51 23181
= 23182 246
= 23181 1
+ 51 23159
+ 1 23185
spec 21459 23159 21461
+ 23159 51
+ 1 23188
+ 23174 51
+ 5 23190
= 23191 8
= 23190 1
+ 51 23158
+ 1 23194
spec 21459 23158 21461
+ 23158 51
+ 1 23197
+ 23173 51
+ 5 23199
= 23200 8
= 23199 1
+ 51 23157
+ 1 23203
spec 21459 23157 21461
+ 23157 51
+ 1 23206
+ 23172 51
+ 5 23208
= 23209 8
= 23208 1
+ 51 23156
+ 13602 23212
+ 369 246
= 23214 15184
spec 15175 51 15176
spec 23215 23156 23216
+ 23156 51
+ 13602 23218
+ 23171 51
+ 369 23220
= 23221 1249
= 23220 1
+ 51 23155
+ 13602 23224
spec 23215 23155 23216
+ 23155 51
+ 13602 23227
+ 23170 51
+ 369 23229
= 23230 1249
= 23229 1
+ 51 23148
+ 13602 23233
spec 23215 23148 23216
+ 23148 51
+ 13602 23236
+ 370 51
+ 369 23238
= 23239 1249
+ 370 1
+ 1 370
= 23241 23242
spec 15 23148 2813
spec 23243 51 23244
refl 23237
law 23246
subst 23240 23236 23233 23245 23247
+ 23170 1
+ 369 23241
= 23249 23250
+ 1361 5
+ 23252 1
= 23253 15172
all 23254
spec 23 13602 2813
spec 23255 23148 23256
spec 23251 51 23257
subst 23232 23237 23234 23248 23258
subst 23232 23234 23224 23235 23259
refl 23228
law 23261
subst 23231 23227 23224 23260 23262
+ 23171 1
+ 369 23249
= 23264 23265
spec 23255 23155 23256
spec 23266 51 23267
subst 23223 23228 23225 23263 23268
subst 23223 23225 23212 23226 23269
refl 23219
law 23271
subst 23222 23218 23212 23270 23272
+ 23172 1
+ 369 23264
= 23274 23275
spec 23255 23156 23256
spec 23276 51 23277
subst 23211 23219 23213 23273 23278
subst 23211 23213 23203 23217 23279
refl 23207
law 23281
subst 23210 23206 23203 23280 23282
+ 23173 1
+ 5 23274
= 23284 23285
spec 22 23157 20040
spec 23286 51 23287
subst 23202 23207 23204 23283 23288
subst 23202 23204 23194 23205 23289
refl 23198
law 23291
subst 23201 23197 23194 23290 23292
+ 23174 1
+ 5 23284
= 23294 23295
spec 22 23158 20040
spec 23296 51 23297
subst 23193 23198 23195 23293 23298
subst 23193 23195 23185 23196 23299
refl 23189
law 23301
subst 23192 23188 23185 23300 23302
+ 23175 1
+ 5 23294
= 23304 23305
spec 22 23159 20040
spec 23306 51 23307
subst 23184 23189 23186 23303 23308
subst 23184 23186 23161 23187 23309
refl 23180
law 23311
subst 23183 23179 23161 23310 23312
+ 23176 1
+ 51 23304
= 23314 23315
spec 15064 23160 15065
spec 23316 51 23317
subst 23178 23180 23162 23313 23318
s 23161
= 1 23177
+ 23161 0
s 23322
+ 23176 0
s 23324
= 23325 208
add0 23161
law 23327
refl 23323
law 23329
subst 23326 23322 23161 23328 23330
addS 23161 0
law 23332
subst 23178 23323 23320 23331 23333
refl 23169
law 23335
subst 23321 23169 23320 23334 23336
= 23166 208
= 23165 1
* 246 15055
+ 5 369
+ 5 23341
+ 51 23342
* 14789 23343
= 23344 1
+ 1 23156
+ 15055 23346
+ 5 23171
+ 23343 23348
= 23349 1
+ 15054 23346
+ 51 23351
+ 23342 23348
+ 51 23353
= 23354 246
= 23353 1
+ 15053 23346
+ 1 23357
+ 23341 23348
+ 5 23359
= 23360 8
= 23359 1
+ 13602 23346
+ 1 23363
+ 369 23348
+ 5 23365
= 23366 8
spec 15171 23156 15177
refl 23364
law 23369
subst 23367 23363 23158 23368 23370
+ 23341 1
= 23372 15170
spec 22 13602 20040
spec 23373 23346 23374
subst 23362 23364 23159 23371 23375
refl 23358
law 23377
subst 23361 23357 23159 23376 23378
+ 23342 1
+ 5 23372
= 23380 23381
spec 22 15053 20040
spec 23382 23346 23383
subst 23356 23358 23160 23379 23384
refl 23352
law 23386
subst 23355 23351 23160 23385 23387
+ 23343 1
+ 51 23380
= 23389 23390
spec 15064 15054 15065
spec 23391 23346 23392
subst 23350 23352 23161 23388 23393
* 51 15055
* 1 15055
+ 23395 23396
* 51 23343
* 5 23343
+ 23398 23399
= 23400 1
+ 15055 23396
+ 23343 23399
= 23403 23389
= 23399 1
* 1 15054
+ 52 23406
* 5 23342
+ 15080 23408
= 23409 1
+ 1 23406
+ 5 23408
= 23412 8
= 23408 1
* 1 15053
+ 13602 23415
* 5 23341
+ 369 23417
= 23418 1249
* 5 8
+ 369 59
= 23420 23421
spec 73 1 15091
spec 23422 13602 23423
refl 23416
law 23425
subst 23419 23415 23155 23424 23426
spec 23422 15053 23423
subst 23414 23416 23156 23427 23428
refl 23411
law 23430
subst 23413 23406 23156 23429 23431
+ 1 23408
= 23409 23433
refl 23407
law 23435
subst 23434 52 1 15084 23436
subst 23410 23411 23346 23432 23437
spec 15090 15054 15092
subst 23405 23407 23346 23438 23439
refl 23402
law 23441
subst 23404 23396 23346 23440 23442
+ 1 23399
= 23400 23444
= 23398 1
* 51 15054
+ 1233 23447
* 51 23342
+ 1233 23449
= 23450 1
+ 51 23447
+ 51 23449
= 23453 246
= 23449 1
* 51 15053
+ 55 23456
* 51 23341
+ 1952 23458
= 23459 1
+ 1 23456
+ 5 23458
= 23462 8
= 23458 1
* 51 13602
+ 55 23465
* 51 369
+ 1952 23467
= 23468 1
+ 1 23465
+ 5 23467
= 23471 8
spec 56 13602 2813
refl 23470
law 23474
subst 23472 23465 13602 23473 23475
+ 1 23467
= 23468 23477
refl 23466
law 23479
subst 23478 55 1 14486 23480
subst 23469 23470 15053 23476 23481
spec 15120 1 15121
spec 15119 13602 23483
subst 23464 23466 15053 23482 23484
refl 23461
law 23486
subst 23463 23456 15053 23485 23487
+ 1 23458
= 23459 23489
refl 23457
law 23491
subst 23490 55 1 14486 23492
subst 23460 23461 15054 23488 23493
spec 15119 15053 23483
subst 23455 23457 15054 23494 23495
refl 23452
law 23497
subst 23454 23447 15054 23496 23498
+ 1 23449
= 23450 23500
refl 23448
law 23502
subst 23501 1233 51 8248 23503
subst 23451 23452 15055 23499 23504
spec 15116 15054 15122
subst 23446 23448 15055 23505 23506
refl 23397
law 23508
subst 23445 23395 15055 23507 23509
subst 23401 23402 23347 23443 23510
spec 14792 15055 15129
subst 23345 23397 23347 23511 23512
subst 23345 23347 23161 23394 23513
* 246 14085
* 14789 1243
= 23516 14790
refl 23515
law 23518
subst 23517 14085 15055 15145 23519
* 1 1243
= 23165 23521
refl 23163
law 23523
subst 23522 208 246 14493 23524
subst 23339 23515 23340 23520 23525
subst 23339 23340 23161 23514 23526
refl 23164
law 23528
subst 23338 23163 23161 23527 23529
subst 23168 23320 23169 23337 23530
subst 23168 23169 23162 23319 23531
subst 23167 23164 23162 23532 23529
+ 51 246
+ 51 15053
* 23534 23535
+ 51 14789
+ 51 23341
* 23537 23538
= 23539 1
+ 1 23346
+ 51 23541
+ 23535 23542
+ 5 23348
+ 51 23544
+ 23538 23545
= 23546 1
+ 15053 23542
+ 51 23548
+ 23341 23545
+ 51 23550
= 23551 246
= 23550 1
+ 13602 23542
+ 1 23554
+ 369 23545
+ 5 23556
= 23557 8
= 23556 1
+ 13602 23541
+ 51 23560
+ 369 23544
+ 51 23562
= 23563 246
= 23562 1
spec 15171 23346 15177
subst 23565 23364 23159 23371 23566
refl 23561
law 23568
subst 23564 23560 23159 23567 23569
spec 23215 23541 23216
subst 23559 23561 23185 23570 23571
refl 23555
law 23573
subst 23558 23554 23185 23572 23574
spec 23373 23542 23374
subst 23553 23555 23186 23575 23576
subst 23553 23186 23161 23187 23577
refl 23549
law 23579
subst 23552 23548 23161 23578 23580
+ 23538 1
+ 51 23372
= 23582 23583
spec 15064 15053 15065
spec 23584 23542 23585
subst 23547 23549 23162 23581 23586
* 51 23535
* 246 23535
+ 23588 23589
* 51 23538
* 14789 23538
+ 23591 23592
= 23593 1
+ 23535 23589
+ 23538 23592
= 23596 23582
= 23592 1
+ 1 23155
+ 23535 23599
+ 5 23170
+ 23538 23601
= 23602 1
+ 15053 23599
+ 51 23604
+ 23341 23601
+ 51 23606
= 23607 246
= 23606 1
+ 13602 23599
+ 1 23610
+ 369 23601
+ 5 23612
= 23613 8
spec 15171 23155 15177
refl 23611
law 23616
subst 23614 23610 23346 23615 23617
spec 23373 23599 23374
subst 23609 23611 23541 23618 23619
refl 23605
law 23621
subst 23608 23604 23541 23620 23622
spec 23584 23599 23585
subst 23603 23605 23542 23623 23624
* 1 23535
+ 23588 23626
* 5 23538
+ 23591 23628
= 23629 1
+ 23535 23626
+ 23538 23628
= 23632 23582
= 23628 1
+ 52 23415
+ 15080 23417
= 23636 1
+ 1 23415
+ 5 23417
= 23639 8
refl 23638
law 23641
subst 23640 23415 23155 23424 23642
+ 1 23417
= 23636 23644
refl 23635
law 23646
subst 23645 52 1 15084 23647
subst 23637 23638 23599 23643 23648
spec 15090 15053 15092
subst 23634 23635 23599 23649 23650
refl 23631
law 23652
subst 23633 23626 23599 23651 23653
+ 1 23628
= 23629 23655
= 23591 1
+ 1233 23456
+ 1233 23458
= 23659 1
+ 51 23456
+ 51 23458
= 23662 246
refl 23661
law 23664
subst 23663 23456 15053 23485 23665
= 23659 23489
refl 23658
law 23668
subst 23667 1233 51 8248 23669
subst 23660 23661 23535 23666 23670
spec 15116 15053 15122
subst 23657 23658 23535 23671 23672
refl 23627
law 23674
subst 23656 23588 23535 23673 23675
subst 23630 23631 23600 23654 23676
spec 14792 23535 15129
subst 23598 23627 23600 23677 23678
subst 23598 23600 23542 23625 23679
refl 23595
law 23681
subst 23597 23589 23542 23680 23682
+ 1 23592
= 23593 23684
refl 23590
law 23686
subst 23685 23588 23535 23673 23687
subst 23594 23595 23543 23683 23688
* 23537 1
+ 55 14790
= 23690 23691
spec 14793 246 14794
spec 23692 23535 23693
subst 23540 23590 23543 23689 23694
subst 23540 23543 23162 23587 23695
* 208 1
s 23697
* 23534 23698
* 23537 23152
= 23700 23690
= 23152 1
+ 15053 51
+ 23341 51
= 23704 1
+ 1 15147
spec 21459 13602 21461
+ 1 15192
+ 5 15194
= 23709 8
refl 23708
law 23711
subst 23710 15192 15147 15193 23712
spec 23373 51 23374
subst 23705 23708 23706 23713 23714
subst 23705 23706 23535 23707 23715
s 15053
= 1 23704
+ 15053 0
s 23719
+ 23341 0
s 23721
= 23722 208
add0 15053
law 23724
refl 23720
law 23726
subst 23723 23719 15053 23725 23727
addS 15053 0
law 23729
subst 23705 23720 23717 23728 23730
refl 23703
law 23732
subst 23718 23703 23717 23731 23733
= 23152 208
= 23151 1
* 246 1
* 14789 5
= 23738 1
+ 55 13602
+ 1952 369
= 23741 15082
refl 23740
law 23743
subst 23742 55 1 14486 23744
spec 14792 1 15129
subst 23739 23740 15053 23745 23746
= 23151 64
refl 23697
law 23749
subst 23748 208 246 14493 23750
subst 23736 23737 15053 23747 23751
refl 23698
law 23753
subst 23735 23697 15053 23752 23754
subst 23702 23717 23703 23734 23755
subst 23702 23703 23535 23716 23756
refl 23699
law 23758
subst 23701 23698 23535 23757 23759
* 1 23152
= 23153 23761
s 208
= 7633 1
+ 246 51
+ 14789 51
= 23766 1
+ 51 8275
+ 51 14468
= 23769 246
refl 23768
law 23771
subst 23770 8275 246 14467 23772
spec 15063 51 15066
subst 23767 23768 23534 23773 23774
s 246
= 1 23766
+ 246 0
s 23778
+ 14789 0
s 23780
= 23781 208
add0 246
law 23783
refl 23779
law 23785
subst 23782 23778 246 23784 23786
addS 246 0
law 23788
subst 23767 23779 23776 23787 23789
refl 23765
law 23791
subst 23777 23765 23776 23790 23792
= 7633 208
refl 23763
law 23795
subst 23794 208 246 14493 23796
subst 23764 23776 23765 23793 23797
subst 23764 23765 23534 23775 23798
* 23763 23698
refl 23800
law 23801
subst 23762 23763 23534 23799 23802
subst 23154 23699 23536 23760 23803
subst 23154 23536 23162 23696 23804
subst 23154 23162 23164 23533 23805
subst 23150 208 5 13057 23806
mp 23144 23145 23807
intro 23808
mp 23141 2813 23809
intro 23810
gen 23811
mp 211 13050 23812
intro 23813
dne 23814
intro 23815
gen 23816
mp 377 23135 23817
intro 23818
spec 213 1 2813
mp 207 23820 11222
intro 23821
gen 23822
mp 368 23819 23823
intro 23824
imp 346 89
all 23826
= 18798 17
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
imp 646 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
* 208 5
spec 330 23838 2813
spec 23837 17 23839
imp 654 89
all 23841
imp 23842 89
spec 23841 1 2813
imp 18805 654
* 411 1
+ 23846 5
= 23847 542
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 1032 23852
imp 23853 89
imp 23854 1041
all 23855
= 339 549
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 337 23861
imp 23862 89
= 549 348
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 337 23868
imp 23869 89
imp 23863 23870
all 23871
all 23872
spec 359 127 2813
spec 23873 17 23874
spec 23856 5 23875
spec 23845 1 23876
mp 346 23877 2813
mp 355 23844 23878
intro 23879
mp 23843 2813 23880
intro 23881
gen 23882
mp 23827 23840 23883
intro 23884
dne 23885
gen 23886
gen 23887
gen 23888
mp 366 23825 23889
intro 23890
mp 345 2813 18928
intro 23892
dne 23893
mp 337 2813 23894
mp 343 2813 2813
intro 23896
intro 23897
mp 345 2813 23898
intro 23899
dne 23900
spec 494 1 2813
= 1 18941
subst 23903 339 142 2813 18949
subst 4248 339 348 18950 23904
mp 349 23902 23905
intro 23906
mp 496 2813 23907
intro 23908
gen 23909
mp 342 23901 23910
intro 23911
dne 23912
mp 352 23895 23913
intro 23914
intro 23915
gen 23916
gen 23917
gen 23918
gen 23919
mp 360 23891 23920
intro 23921
= 319 183
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 317 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
imp 329 23932
all 23933
= 13063 0
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 13061 23939
imp 23940 89
imp 23941 89
all 23942
imp 23943 89
ind 329
+ 58 0
= 23946 0
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 250 23951
imp 23952 89
spec 23942 0 2813
mp 250 2813 22443
* 208 0
+ 23956 0
= 23957 0
spec 23948 0 2813
* 6 0
+ 23960 0
= 23961 1
mul0 208
law 23963
add0 23956
law 23965
subst 23962 23956 0 23964 23966
mp 23958 23959 23967
intro 23968
mp 23950 23955 23969
intro 23970
mp 23953 23954 23971
intro 23972
mp 23944 23945 23973
+ 601 5
= 23975 313
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 8698 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
mp 323 2813 2813
intro 23986
intro 23987
mp 325 2813 23988
intro 23989
dne 23990
+ 18979 5
= 23992 591
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
imp 8742 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
= 6 313
imp 24003 89
= 7347 591
imp 24005 89
all 24006
imp 24007 89
+ 601 183
= 24009 313
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
imp 24008 24014
imp 24015 89
spec 24000 6 2813
imp 15521 89
imp 24018 14978
imp 6597 24019
spec 225 6 2813
spec 24020 313 24021
mp 15723 24022 2813
mp 24004 24023 2813
mp 24008 2813 24024
+ 318 6
= 24026 183
spec 24011 1 2813
+ 598 183
= 24029 1
s 319
s 18971
= 24032 208
refl 24031
law 24034
subst 24033 319 17 2813 24035
addS 318 5
law 24037
subst 24030 24031 183 24036 24038
mp 24027 24028 24039
intro 24040
mp 24013 24025 24041
intro 24042
mp 24016 24017 24043
intro 24044
mp 24002 2813 24045
intro 24046
+ 601 0
= 24048 313
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 17627 24053
imp 24054 89
spec 24000 0 2813
spec 250 127 2813
mp 17627 2813 24057
* 313 208
+ 24059 0
= 24060 183
spec 24050 208 2813
+ 19382 0
= 24063 1
+ 318 313
= 19229 1
+ 64 1
+ 64 183
= 24067 24068
= 1 591
= 1 183
refl 6
law 24072
subst 24071 6 313 2813 24073
refl 313
law 24075
subst 24070 313 6 24074 24076
+ 58 6
refl 24078
law 24079
subst 24069 6 313 24077 24080
subst 24066 24026 183 24039 24081
mulS 313 1
law 24083
add0 24059
law 24085
subst 24064 24059 24065 24084 24086
subst 24064 24065 183 24082 24087
mp 24061 24062 24088
intro 24089
mp 24052 24058 24090
intro 24091
mp 24055 24056 24092
intro 24093
mp 24002 2813 24094
intro 24095
mp 24004 24047 24096
intro 24097
dne 24098
mp 24002 2813 24099
intro 24100
gen 24101
mp 322 23991 24102
intro 24103
dne 24104
intro 24105
mp 325 2813 19121
intro 24107
dne 24108
mp 317 24106 24109
mp 23985 2813 24110
intro 24111
gen 24112
mp 328 2813 24113
intro 24114
dne 24115
intro 24116
gen 24117
mp 23934 23974 24118
gen 24119
mp 331 23922 24120
intro 24121
imp 14983 298
imp 259 24123
all 24124
imp 24125 302
imp 24126 89
imp 24127 89
imp 259 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 310 24133
all 24134
imp 1479 298
imp 259 24136
all 24137
imp 24138 215
imp 24139 89
imp 24140 89
imp 259 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
ind 310
= 59 183
imp 24148 89
all 24149
imp 24150 89
imp 1479 24151
imp 259 24152
all 24153
imp 117 89
imp 24154 24155
imp 24156 89
imp 24157 89
imp 250 24158
imp 24159 89
spec 24144 208 2813
= 246 0
imp 24162 89
all 24163
imp 24164 89
spec 196 0 2813
spec 13011 1 13012
spec 13010 0 24167
mp 259 24168 2813
mp 1479 24169 2813
mp 24165 24166 24170
intro 24171
dne 24172
intro 24173
intro 24174
gen 24175
mp 24154 2813 24176
mp 117 24177 18780
intro 24178
mp 24157 23955 24179
intro 24180
mp 24160 24161 24181
intro 24182
mp 24146 24147 24183
= 8 591
imp 24185 89
all 24186
imp 24187 89
imp 24188 298
imp 259 24189
all 24190
imp 24191 13906
imp 24192 89
imp 24193 89
imp 259 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
* 5 183
= 246 24200
imp 24201 89
all 24202
imp 24203 89
* 17 313
= 59 24205
imp 24206 89
all 24207
imp 24208 89
imp 14983 24209
imp 259 24210
all 24211
= 128 24200
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
imp 24212 24217
imp 24218 89
imp 24219 89
imp 24204 24220
imp 24221 89
spec 24197 15139 2813
spec 266 1 2813
spec 265 6 24224
mp 259 24225 2813
spec 250 5 2813
mp 13006 24226 24227
mp 24204 2813 24228
imp 24071 89
spec 9573 183 9575
imp 393 446
imp 259 24232
spec 24233 1 2813
mp 259 24234 2813
spec 281 17 10322
spec 224 183 14195
mp 14983 24237 2813
mp 24230 24238 2813
mp 317 24236 24239
mp 294 24235 24240
mp 298 24231 24241
mp 24209 2813 24242
intro 24243
= 64 24200
spec 24207 5 2813
= 2552 24205
subst 1205 1 183 2813 5423
* 1 313
= 318 24249
spec 66 183 2813
spec 24250 5 24251
subst 24247 183 1 24248 24252
mp 24245 24246 24253
intro 24254
mp 24209 2813 24255
intro 24256
mp 24230 24244 24257
intro 24258
dne 24259
intro 24260
intro 24261
gen 24262
mp 24212 2813 24263
= 8 24200
imp 24265 89
all 24266
imp 24267 89
spec 14266 1 14267
spec 19609 15139 24269
mp 136 24270 2813
spec 289 1 2813
spec 288 6 24272
mp 13006 24273 24227
mp 24268 24271 24274
mp 24216 24264 24275
intro 24276
mp 24219 24229 24277
intro 24278
mp 24222 24223 24279
intro 24280
intro 24281
mp 136 2813 2813
intro 24283
intro 24284
mp 303 2813 24285
intro 24286
dne 24287
mp 136 24282 24288
intro 24289
mp 301 2813 2813
intro 24291
intro 24292
mp 303 2813 24293
intro 24294
dne 24295
mp 301 24290 24296
intro 24297
mp 304 2813 2813
intro 24299
intro 24300
mp 306 2813 24301
intro 24302
dne 24303
mp 304 24298 24304
intro 24305
mp 306 2813 18306
intro 24307
dne 24308
mp 259 24306 24309
intro 24310
mp 307 24311 2813
mp 24199 2813 24312
intro 24313
gen 24314
mp 309 2813 24315
intro 24316
dne 24317
intro 24318
gen 24319
mp 24135 24184 24320
gen 24321
mp 312 24122 24322
intro 24323
+ 9588 1
= 24325 69
imp 24326 89
all 24327
imp 24328 89
= 25 9588
imp 24330 89
all 24331
imp 24332 89
= 128 20864
imp 24334 89
all 24335
imp 24336 89
+ 20864 1
= 24338 5
imp 24339 89
all 24340
imp 24341 89
imp 24342 136
imp 24337 24343
spec 19610 15080 19611
spec 24344 59 24345
= 5 15080
spec 19473 15080 19474
= 1 9588
refl 15080
law 24350
subst 24349 15080 5 5425 24351
mp 24347 24348 24352
mp 24333 24346 24353
= 24338 163
imp 24355 89
all 24356
imp 24357 89
imp 259 24358
imp 8454 24359
= 162 761
imp 24361 89
all 24362
imp 24363 89
imp 123 24364
imp 13972 24365
all 24366
spec 13900 5 13901
spec 24367 51 24368
spec 24360 1 24369
mp 10218 24370 10236
mp 259 24371 2813
mp 24329 24354 24372
intro 24373
gen 24374
gen 24375
mp 290 24324 24376
intro 24377
+ 5738 1
= 24379 14468
imp 24380 89
all 24381
imp 24382 89
= 5793 18
imp 24384 89
all 24385
imp 24386 89
imp 24387 2503
all 24388
spec 181 5 2813
spec 24389 1 24390
spec 179 51 24391
= 184 14468
imp 24393 89
all 24394
imp 24395 89
= 24379 183
imp 24397 89
all 24398
imp 24399 89
+ 5743 1
= 24401 313
imp 24402 89
all 24403
imp 24404 89
= 24401 5
imp 24406 89
all 24407
imp 24408 89
imp 6597 24409
imp 24405 24410
+ 5780 1
= 24412 17
imp 24413 89
all 24414
imp 24415 89
= 24412 5
imp 24417 89
all 24418
imp 24419 89
imp 123 24420
imp 24416 24421
all 24422
spec 140 14468 2813
spec 24423 6 24424
spec 24411 8275 24425
= 14468 6
imp 15523 24409
spec 125 14468 2813
spec 24428 6 24429
subst 24071 6 14789 15534 24073
subst 15523 14789 6 24431 15385
mp 24427 24430 24432
mp 24400 24426 24433
= 7 14468
imp 24435 89
all 24436
imp 24437 89
spec 13721 8275 13722
mp 188 24439 2813
= 208 8275
spec 14461 8275 14462
subst 14469 8275 246 14467 14483
subst 14460 246 8275 24443 14493
mp 24441 24442 24444
mp 24438 24440 24445
mp 24396 24434 24446
mp 24383 24392 24447
intro 24448
gen 24449
gen 24450
mp 283 24378 24451
intro 24452
= 1620 378
imp 24454 89
all 24455
imp 24456 89
* 127 64
= 24458 69
spec 24455 64 2813
* 142 1069
= 24461 1
* 268 5
* 761 17
= 24464 2552
refl 24463
law 24466
subst 24465 268 17 2813 24467
= 1 24464
spec 5655 5 5661
subst 24469 24463 24458 24470 24467
subst 24462 24463 69 24468 24471
mp 24459 24460 24472
intro 24473
mp 24457 2813 24474
intro 24475
gen 24476
mp 271 2813 24477
intro 24478
dne 24479
intro 24480
gen 24481
gen 24482
gen 24483
mp 280 24453 24484
intro 24485
+ 1233 1
= 24487 69
imp 24488 89
all 24489
imp 24490 89
= 24487 5
imp 24492 89
all 24493
imp 24494 89
imp 24495 259
imp 1237 24496
spec 13011 1233 13012
spec 24497 59 24498
= 51 1233
imp 9393 259
spec 125 51 2813
spec 24501 1233 24502
mp 24500 24503 15247
mp 1237 24499 24504
= 24487 163
imp 24506 89
all 24507
imp 24508 89
imp 259 24509
imp 523 24510
= 19656 761
imp 24512 89
all 24513
imp 24514 89
imp 123 24515
imp 389 24516
all 24517
spec 19671 5 19672
spec 24518 51 24519
spec 24511 1 24520
mp 255 24521 2813
mp 259 24522 2813
mp 24491 24505 24523
intro 24524
intro 24525
gen 24526
gen 24527
mp 267 24486 24528
intro 24529
gen 13018
mp 251 24530 24531
intro 24532
= 236 235
= 235 8349
imp 24535 10372
imp 13875 24536
= 8349 236
imp 24538 767
imp 2503 24539
all 24540
spec 241 5 2813
spec 24541 17 24542
spec 24537 1 24543
mp 405 24544 13910
* 127 6
= 1 24546
refl 235
law 24548
subst 24547 235 236 2813 24549
mp 24534 24545 24550
subst 1399 5 17 24551 3590
mp 37 2813 24552
intro 24553
imp 147 8351
imp 3464 8355
all 24556
spec 241 17 2813
spec 24557 5 24558
spec 24555 1 24559
mp 132 24560 2813
mp 237 24561 2813
mp 37 2813 24562
intro 24563
mp 13905 24554 24564
intro 24565
dne 24566
intro 24567
gen 24568
gen 24569
gen 24570
mp 245 24533 24571
intro 24572
= 15139 0
= 142 143
= 1 14803
refl 5458
law 24577
subst 24576 5458 127 10710 24578
subst 24575 0 1 11220 24579
subst 2861 128 17 2813 24580
intro 24581
= 24067 0
= 20702 0
imp 24584 206
spec 233 64 2813
spec 24585 1 24586
+ 1069 5
= 24588 1
= 1 24200
mulS 1 5
law 24591
refl 15139
law 24593
subst 24590 15139 24067 24592 24594
subst 24589 15139 0 2813 24595
mp 24583 24587 24596
mp 206 24582 24597
intro 24598
+ 24546 15139
+ 24546 0
= 24600 24601
+ 1 24200
= 24603 8257
= 24200 0
imp 24604 24605
+ 1 24205
= 24607 13
= 24205 5
imp 24608 24609
all 24610
spec 46 15139 2813
spec 24611 0 24612
spec 24606 24546 24613
* 142 183
+ 24615 24200
= 24616 1
* 128 6
* 5792 183
= 24619 1
* 17 6
* 127 183
= 24622 1
+ 24615 0
= 1 24624
add0 24546
law 24626
refl 24601
law 24628
subst 24625 24601 24546 24627 24629
= 1 24615
refl 24546
law 24632
subst 24631 24546 24621 2813 24633
subst 24623 24546 24601 24630 24634
= 24619 15538
refl 24618
law 24637
subst 24636 128 17 2813 24638
subst 24620 24621 24601 24635 24639
+ 8195 127
+ 64 24641
+ 1 24642
= 1 24619
* 5739 14789
+ 5 142
* 24646 5710
= 24647 1
+ 1 64
+ 24649 24641
+ 22689 1
+ 5 20702
= 24651 24652
spec 22 64 20040
spec 24653 24641 24654
* 1 14789
* 127 14789
+ 24656 24657
* 5 5710
* 142 5710
+ 24659 24660
= 24661 1
+ 24649 24657
+ 22689 24660
= 24664 24651
= 24660 1
+ 127 8195
spec 11689 8195 11690
+ 20864 163
+ 9620 161
= 24670 1
+ 127 163
+ 142 161
= 24673 143
refl 24672
law 24675
subst 24674 163 8195 8364 24676
= 24670 14779
spec 53 127 2813
refl 24669
law 24680
subst 24678 20864 127 24679 24681
subst 24671 24672 24667 24677 24682
* 142 246
+ 9620 1620
= 24684 24685
spec 22756 51 22757
spec 24686 5 24687
subst 24666 24669 24667 24683 24688
subst 24666 24667 24641 24668 24689
refl 24663
law 24691
subst 24665 24657 24641 24690 24692
+ 1 24660
= 24661 24694
= 24659 1
+ 52 64
+ 15080 1069
+ 1 1069
= 24698 24699
refl 24697
law 24701
subst 24700 52 1 15084 24702
spec 15090 5 15092
subst 24696 24697 24649 24703 24704
refl 24658
law 24706
subst 24695 24656 24649 24705 24707
subst 24662 24663 24650 24693 24708
* 24646 1
+ 59 1620
= 24710 24711
spec 79 127 20161
spec 24712 14789 24713
subst 24648 24658 24650 24709 24714
subst 24648 24650 24643 24655 24715
* 5739 6
* 24646 183
= 24718 24710
refl 24717
law 24720
subst 24719 6 14789 15534 24721
spec 11689 1 11690
subst 24636 128 5739 24723 24638
subst 24620 24717 24645 24722 24724
subst 24620 24645 24643 24716 24725
subst 24644 24618 24643 24726 24638
+ 24641 24649
+ 945 142
+ 24729 22689
= 24730 1
+ 64 127
+ 1 24732
+ 8195 24733
+ 1069 142
+ 5 24735
+ 945 24736
= 24737 1
+ 8195 24732
+ 1 24739
+ 945 24735
+ 5 24741
= 24742 8
+ 945 20702
+ 1069 14626
= 24744 24745
spec 22862 64 22863
spec 24746 127 24747
refl 24740
law 24749
subst 24743 24739 24642 24748 24750
spec 22862 1 22863
spec 21940 24732 24752
subst 24738 24740 24643 24751 24753
+ 127 24649
+ 8195 24755
+ 142 22689
+ 945 24757
= 24758 14626
= 24757 1
+ 127 64
+ 1 24761
+ 142 1069
+ 5 24763
= 24764 8
spec 11689 64 11690
refl 24762
law 24767
subst 24765 24761 24732 24766 24768
spec 5775 64 20477
subst 24760 24762 24733 24769 24770
refl 24756
law 24772
subst 24759 24755 24733 24771 24773
+ 24729 1
+ 945 143
= 24775 24776
+ 2086 5
+ 24778 1
= 24779 22858
all 24780
spec 23 8195 2813
spec 24781 127 24782
spec 24777 24649 24783
subst 24731 24756 24734 24774 24784
subst 24731 24734 24643 24754 24785
+ 24641 15139
+ 24729 24200
= 24788 24775
= 24200 1
= 24200 59
subst 24791 6 14789 15534 24594
subst 24790 24656 24649 24705 24792
refl 24787
law 24794
subst 24789 15139 24649 24793 24795
= 24616 24603
= 24615 1
= 24615 1620
subst 24799 6 14789 15534 24633
subst 24798 24657 24641 24690 24800
refl 24600
law 24802
subst 24797 24546 24641 24801 24803
subst 24617 24787 24728 24796 24804
subst 24617 24728 24643 24786 24805
subst 24617 24643 24618 24727 24806
subst 24617 24618 24601 24640 24807
mp 24602 24614 24808
mp 24574 24599 24809
mp 6277 2813 24810
intro 24811
gen 24812
mp 131 2813 24813
intro 24814
dne 24815
intro 24816
intro 24817
gen 24818
gen 24819
gen 24820
mp 242 24573 24821
intro 24822
+ 5 208
= 24824 0
= 208 0
imp 24825 24826
imp 232 24827
all 24828
= 8257 0
imp 24830 2638
ind 232
mp 24831 24832 11216
= 9 0
nz 8
law 24835
s 18
= 24837 1
+ 17 6
= 1 24839
addS 5 1
law 24841
refl 24824
law 24843
subst 24840 24824 9 24842 24844
subst 24838 24824 0 2813 24845
mp 24834 24836 24846
intro 24847
dne 24848
intro 24849
intro 24850
gen 24851
mp 24829 24833 24852
gen 24853
mp 234 24823 24854
intro 24855
spec 6610 1 6611
spec 9243 5 24857
spec 7614 1 7615
mp 123 24859 2813
mp 202 24860 2813
mp 201 24858 24861
mp 219 24862 2813
mp 8298 8299 24863
intro 24864
dne 24865
intro 24866
intro 24867
gen 24868
gen 24869
mp 230 24856 24870
intro 24871
mp 207 23820 2813
spec 1292 1 2813
+ 591 5
= 24875 1
= 1 148
refl 150
law 24878
subst 24877 150 17 2813 24879
subst 1501 17 150 24880 6287
= 24875 143
+ 51 5739
+ 127 208
+ 142 6
= 1 24885
= 24885 1
+ 142 14789
= 24888 1
+ 51 5792
= 24890 246
refl 5771
law 24892
subst 24891 128 5739 24723 24893
+ 142 246
+ 51 143
= 24895 24896
spec 20469 51 20470
spec 24897 1 24898
subst 24889 5771 24883 24894 24899
= 24885 143
refl 24884
law 24902
subst 24901 208 246 14493 24903
subst 24887 5770 24883 24900 24904
subst 24886 24884 24883 24905 24903
+ 5712 1
+ 5768 5
= 24908 1
+ 5768 1
= 24910 24896
spec 15064 127 15065
spec 24911 1 24912
subst 24909 5771 24883 24894 24913
= 24875 13
refl 695
law 24916
subst 24915 313 5712 14815 24917
subst 24876 24907 24883 24914 24918
subst 24876 24883 24884 24906 24919
subst 24882 208 5 13057 24920
subst 24876 150 17 24881 24921
mp 9238 24874 24922
intro 24923
mp 1294 2813 24924
intro 24925
gen 24926
mp 211 24873 24927
intro 24928
dne 24929
mp 9241 2813 24930
intro 24931
= 127 128
subst 24933 0 1 11220 5464
subst 6892 25 5 2813 24934
mp 37 2813 24935
intro 24936
dne 24937
mp 9241 2813 24938
intro 24939
mp 207 24932 24940
intro 24941
dne 24942
mp 9241 2813 24943
intro 24944
gen 24945
mp 122 2813 24946
intro 24947
dne 24948
intro 24949
intro 24950
gen 24951
gen 24952
mp 226 24872 24953
intro 24954
= 8 183
imp 24956 89
all 24957
imp 24958 89
imp 1160 24959
all 24960
imp 221 24961
all 24962
imp 112 89
imp 24964 1479
all 24965
ind 221
mp 112 2813 11154
intro 24968
dne 24969
intro 24970
gen 24971
mp 24966 24967 24972
spec 189 17 13472
spec 13907 1 2813
imp 665 17649
spec 190 17 2813
spec 24976 1 24977
mp 136 24978 2813
subst 6607 208 5 13057 24979
mp 9241 2813 24980
intro 24981
mp 302 24975 24982
mp 294 24974 24983
subst 24188 208 5 13057 24984
mp 10245 2813 24985
intro 24986
gen 24987
mp 211 24873 24988
intro 24989
dne 24990
mp 24959 2813 24991
intro 24992
spec 112 6 2813
subst 14983 0 1 11220 24994
mp 24959 2813 24995
intro 24996
mp 207 24993 24997
intro 24998
dne 24999
intro 25000
gen 25001
intro 25002
gen 25003
mp 24963 24973 25004
mp 222 24955 25005
intro 25006
imp 24826 89
= 6 208
imp 25009 89
all 25010
imp 25011 89
imp 25008 25012
imp 213 25013
all 25014
= 0 208
imp 25016 89
all 25017
imp 25018 89
imp 2647 25019
ind 213
dne 3759
intro 25022
mp 25020 25021 25023
= 208 208
spec 25010 1 2813
refl 208
law 25027
mp 25025 25026 25028
intro 25029
intro 25030
intro 25031
gen 25032
mp 25015 25024 25033
mp 214 25007 25034
intro 25035
mp 201 24858 2813
spec 125 1 2813
spec 124 5 25038
subst 1399 5 1 2813 3590
mp 1205 25039 25040
mp 219 25037 25041
mp 8298 8299 25042
intro 25043
intro 25044
gen 25045
gen 25046
mp 205 25036 25047
intro 25048
nz 1
law 25050
= 24824 11606
+ 1 6
= 25053 8257
= 6 0
imp 25054 25055
+ 1 183
= 25057 13
= 183 5
imp 25058 25059
all 25060
spec 46 208 2813
spec 25061 0 25062
spec 25056 5 25063
= 24839 1
= 1 5457
refl 11606
law 25067
subst 25066 11606 5 11608 25068
subst 22454 5 11606 25069 2813
+ 17 14789
= 25071 1
spec 15374 1 15380
subst 25072 15062 22451 22461 25073
= 24839 25
subst 25075 208 246 14493 24844
subst 25065 21458 22451 25074 25076
subst 25065 22451 7 22469 25077
subst 25065 7 11606 25070 25078
mp 25052 25064 25079
mp 24826 25051 25080
mp 89 2813 25081
intro 25082
gen 25083
mp 194 2813 25084
intro 25085
dne 25086
intro 25087
gen 25088
mp 197 25049 25089
intro 25090
spec 13717 1 2813
+ 313 5
= 25093 208
= 1 150
refl 25
law 25096
subst 25095 25 5 2813 25097
subst 1399 5 25 25098 3590
= 25093 1
+ 51 42
s 25
s 150
= 1 25103
= 25103 1
+ 42 51
+ 12053 51
= 25107 1
+ 1 5710
spec 21459 17 21461
+ 1 5738
+ 5 5743
= 25112 8
refl 25111
law 25114
subst 25113 5738 5710 5742 25115
+ 12053 1
= 25117 15376
spec 22 17 20040
spec 25118 51 25119
subst 25108 25111 25109 25116 25120
subst 25108 25109 25101 25110 25121
s 42
= 1 25107
+ 42 0
s 25125
+ 12053 0
s 25127
= 25128 208
add0 42
law 25130
refl 25126
law 25132
subst 25129 25125 42 25131 25133
addS 42 0
law 25135
subst 25108 25126 25123 25134 25136
refl 25106
law 25138
subst 25124 25106 25123 25137 25139
= 25103 208
refl 25102
law 25142
subst 25141 25 42 12087 25143
subst 25105 25123 25106 25140 25144
subst 25105 25106 25101 25122 25145
subst 25104 25102 25101 25146 25143
+ 5712 5
= 25148 1
+ 51 150
= 25150 246
refl 15373
law 25152
subst 25151 25 42 12087 25153
= 24907 5771
spec 15064 17 15065
spec 25155 1 25156
subst 25149 15373 25101 25154 25157
= 25093 13
refl 184
law 25160
subst 25159 183 5710 5758 25161
subst 25100 15479 25101 25158 25162
subst 25100 25101 25102 25147 25163
subst 25094 25 5 25099 25164
mp 185 25092 25165
intro 25166
mp 13719 2813 25167
intro 25168
gen 25169
mp 122 2813 25170
intro 25171
dne 25172
intro 25173
gen 25174
gen 25175
mp 191 25091 25176
intro 25177
spec 145 1 2813
+ 128 5
= 25180 18
= 5793 128
= 5792 127
imp 25182 25183
= 17865 8
= 17864 5
imp 25185 25186
all 25187
spec 40 128 2813
spec 25188 17 25189
spec 25184 5 25190
+ 5792 17
= 25192 1
+ 1 12053
+ 148 5
= 1 25195
= 25195 1
+ 5705 5
= 25198 1
+ 5 5739
spec 32 127 20329
+ 17 5792
= 25202 25
refl 15376
law 25204
subst 25203 128 5739 24723 25205
+ 5705 1
+ 17 143
= 25207 25208
spec 15393 127 15394
spec 25209 1 25210
subst 25199 15376 25200 25206 25211
subst 25199 25200 25194 25201 25212
= 25195 13
refl 174
law 25215
subst 25214 150 12053 12371 25216
subst 25197 25117 25194 25213 25217
subst 25196 174 25194 25218 25216
+ 5739 5
+ 24646 17
= 25221 1
+ 1 150
+ 5 148
= 25224 8
refl 25223
law 25226
subst 25225 150 12053 12371 25227
+ 24646 1
= 25229 5774
spec 22 127 20040
spec 25230 5 25231
subst 25222 25223 25194 25228 25232
= 25192 42
refl 25180
law 25235
subst 25234 128 5739 24723 25236
subst 25193 25220 25194 25233 25237
subst 25193 25194 174 25219 25238
subst 25193 174 18 2813 25239
mp 25181 25191 25240
mp 129 25179 25241
intro 25242
mp 147 2813 25243
intro 25244
gen 25245
mp 177 2813 25246
intro 25247
dne 25248
intro 25249
gen 25250
gen 25251
gen 25252
mp 182 25178 25253
intro 25254
= 14708 161
imp 25256 89
all 25257
imp 25258 89
= 14720 2326
imp 25260 89
all 25261
imp 25262 89
+ 8195 1620
+ 2326 25264
= 25265 161
spec 25261 25264 2813
+ 945 64
+ 5556 25268
= 25269 2246
= 1 19892
refl 505
law 25272
subst 25271 505 142 2813 25273
subst 10772 142 505 25274 17785
* 19892 5
+ 945 25276
+ 5556 25277
* 19892 1
= 25278 25279
= 1 5792
refl 128
law 25282
subst 25281 128 17 2813 25283
subst 1501 17 128 25284 6287
= 25278 1
+ 8195 2086
+ 5470 25287
+ 64 25288
* 505 128
* 19892 5792
= 1 25291
= 25291 1
+ 5 394
* 25294 5739
+ 17 542
* 25296 24646
= 25297 1
+ 64 8195
+ 5470 2086
+ 25299 25300
+ 1069 945
+ 2126 7092
+ 25302 25303
= 25304 1
+ 8195 25300
+ 64 25306
+ 945 25303
+ 1069 25308
= 25309 20702
+ 945 19972
+ 2126 14626
= 25311 25312
spec 22862 5470 22863
spec 25313 2086 25314
refl 25307
law 25316
subst 25310 25306 25288 25315 25317
+ 25302 1
= 25319 24745
spec 20811 8195 20812
spec 25320 25300 25321
subst 25305 25307 25289 25318 25322
* 5 5739
* 394 5739
+ 25324 25325
* 17 24646
* 542 24646
+ 25327 25328
= 25329 1
+ 25299 25325
+ 25302 25328
= 25332 25319
= 25328 1
+ 1588 2326
+ 9893 5556
= 25336 1
+ 5470 2326
+ 2126 5556
= 25339 19972
spec 20538 127 20539
refl 25338
law 25342
subst 25340 2326 2086 25341 25343
+ 1 5556
= 25336 25345
refl 25335
law 25347
subst 25346 1588 5470 20540 25348
subst 25337 25338 25300 25344 25349
* 542 8
+ 9893 2719
= 25351 25352
spec 12838 1 12839
spec 25353 127 25354
subst 25334 25335 25300 25350 25355
refl 25331
law 25357
subst 25333 25325 25300 25356 25358
+ 1 25328
= 25329 25360
= 25327 1
+ 59 8195
+ 69 945
= 25364 14627
refl 25363
law 25366
subst 25365 59 64 9480 25367
spec 20105 1 20106
spec 72 127 25369
subst 25362 25363 25299 25368 25370
refl 25326
law 25372
subst 25361 25324 25299 25371 25373
subst 25330 25331 25301 25359 25374
* 25296 1
+ 70 2719
= 25376 25377
* 150 1
+ 268 59
= 25379 25380
all 25381
spec 80 5 2813
spec 25382 394 25383
spec 25378 5739 25384
subst 25298 25326 25301 25375 25385
subst 25298 25301 25289 25323 25386
* 25294 128
* 25296 5792
= 25389 25376
refl 25388
law 25391
subst 25390 128 5739 24723 25392
* 1 5792
= 25291 25394
spec 12156 5 12157
refl 25290
law 25397
subst 25395 505 25294 25396 25398
subst 25293 25388 25295 25393 25399
subst 25293 25295 25289 25387 25400
subst 25292 25290 25289 25401 25398
+ 5470 8195
+ 64 25403
+ 2086 25404
+ 2126 945
+ 1069 25406
+ 7092 25407
= 25408 1
+ 2086 25403
+ 64 25410
+ 7092 25406
+ 1069 25412
= 25413 20702
= 25412 1
+ 2086 8195
+ 5470 25416
+ 7092 945
+ 2126 25418
= 25419 19972
+ 7092 1
+ 1 7092
= 25421 25422
spec 15 2086 2813
spec 25423 8195 25424
refl 25417
law 25426
subst 25420 25416 25287 25425 25427
+ 7092 19972
+ 2126 25421
= 25429 25430
+ 7119 8
+ 7119 1
+ 5 25433
= 25432 25434
all 25435
spec 34 2086 2813
spec 25436 5470 25437
spec 25431 8195 25438
subst 25415 25417 25288 25428 25439
refl 25411
law 25441
subst 25414 25410 25288 25440 25442
+ 7092 20702
+ 1069 25421
= 25444 25445
spec 25436 64 25437
spec 25446 25403 25447
subst 25409 25411 25289 25443 25448
* 505 1
+ 8195 25450
+ 2086 25451
+ 7092 25277
= 25453 25421
= 25277 1
+ 64 5470
+ 8195 25456
+ 1069 2126
+ 945 25458
= 25459 1
+ 8195 5470
+ 64 25461
+ 945 2126
+ 1069 25463
= 25464 20702
spec 14628 5470 14629
refl 25462
law 25467
subst 25465 25461 25403 25466 25468
spec 24746 5470 24747
subst 25460 25462 25404 25469 25470
= 25277 14626
= 25276 1
* 25294 1
* 25296 5
= 25475 1
+ 59 1588
+ 69 9893
= 25478 1
+ 64 1588
+ 1069 9893
= 25481 20702
refl 25480
law 25483
subst 25482 1588 5470 20540 25484
= 25478 12807
refl 25477
law 25487
subst 25486 59 64 9480 25488
subst 25479 25480 25456 25485 25489
spec 25378 1 25384
subst 25476 25477 25456 25490 25491
= 25276 64
refl 25450
law 25494
subst 25493 505 25294 25396 25495
subst 25473 25474 25456 25492 25496
refl 25451
law 25498
subst 25472 25450 25456 25497 25499
subst 25455 25457 25404 25471 25500
refl 25452
law 25502
subst 25454 25451 25404 25501 25503
+ 1 25277
= 25278 25505
+ 2326 25451
refl 25507
law 25508
subst 25506 2326 2086 25341 25509
subst 25286 25452 25405 25504 25510
subst 25286 25405 25289 25449 25511
subst 25286 25289 25290 25402 25512
subst 25280 128 17 25285 25513
subst 25270 505 142 25275 25514
mp 25266 25267 25515
intro 25516
mp 25263 2813 25517
intro 25518
gen 25519
mp 131 2813 25520
intro 25521
dne 25522
mp 25259 2813 25523
intro 25524
gen 25525
mp 146 2813 25526
intro 25527
dne 25528
intro 25529
intro 25530
gen 25531
gen 25532
gen 25533
gen 25534
mp 173 25255 25535
intro 25536
+ 5702 1
= 25538 148
imp 25539 89
all 25540
imp 25541 89
+ 2329 1
= 25543 5702
imp 25544 89
all 25545
imp 25546 89
+ 5702 8
= 25548 148
spec 25545 8 2813
+ 2329 18
= 25551 5739
+ 19892 1
= 25551 25553
= 25551 1
+ 5 5765
+ 1 25556
+ 505 128
+ 19892 5792
= 1 25559
= 25559 1
+ 25294 5739
+ 25296 24646
= 25563 1
+ 1 5765
+ 5 25565
spec 32 5765 20329
+ 394 5739
+ 5 25568
+ 542 24646
+ 17 25570
= 25571 25
= 25570 1
+ 1 5702
+ 5 2329
= 25575 8
spec 12156 127 12157
refl 25574
law 25578
subst 25576 5702 5765 25577 25579
+ 549 8
+ 5 3154
= 25581 25582
all 25583
spec 34 394 2813
spec 25584 1 25585
spec 5730 127 25586
subst 25573 25574 25565 25580 25587
refl 25569
law 25589
subst 25572 25568 25565 25588 25590
+ 25296 1
+ 17 2669
= 25592 25593
spec 15393 394 15394
spec 25594 5739 25595
subst 25564 25569 25566 25591 25596
subst 25564 25566 25557 25567 25597
+ 25294 128
+ 25296 5792
= 25600 25592
refl 25599
law 25602
subst 25601 128 5739 24723 25603
+ 1 5792
= 25559 25605
refl 25558
law 25607
subst 25606 505 25294 25396 25608
subst 25561 25599 25562 25604 25609
subst 25561 25562 25557 25598 25610
subst 25560 25558 25557 25611 25608
+ 5765 13
+ 142 542
+ 25614 12493
= 25615 1
+ 1 25294
+ 127 25617
+ 5 25296
+ 142 25619
= 25620 1
+ 127 25294
+ 1 25622
+ 142 25296
+ 5 25624
= 25625 8
+ 142 25
= 25627 25208
spec 20469 5 20470
spec 25628 394 25629
refl 25623
law 25631
subst 25626 25622 25556 25630 25632
spec 5775 25294 20477
subst 25621 25623 25557 25633 25634
+ 394 13
+ 127 25636
+ 542 12493
+ 142 25638
= 25639 143
= 25638 1
+ 1 505
+ 5 19892
= 25643 8
refl 25642
law 25645
subst 25644 505 25294 25396 25646
spec 5730 5 25586
subst 25641 25642 25617 25647 25648
refl 25637
law 25650
subst 25640 25636 25617 25649 25651
+ 25614 1
+ 142 2669
= 25653 25654
= 12564 20466
all 25656
spec 23 127 2813
spec 25657 394 25658
spec 25655 13 25659
subst 25616 25637 25618 25652 25660
subst 25616 25618 25557 25635 25661
+ 5765 8
+ 25614 18
= 25664 25653
refl 25663
law 25666
subst 25665 8 13 12515 25667
+ 1 18
= 25551 25669
refl 25548
law 25671
subst 25670 5702 5765 25577 25672
subst 25555 25663 25613 25668 25673
subst 25555 25613 25557 25662 25674
subst 25555 25557 25558 25612 25675
subst 25554 128 17 25285 25676
subst 25552 505 142 25275 25677
mp 25549 25550 25678
intro 25679
mp 25547 2813 25680
intro 25681
gen 25682
mp 131 2813 25683
intro 25684
dne 25685
mp 25542 2813 25686
intro 25687
gen 25688
mp 146 2813 25689
intro 25690
dne 25691
intro 25692
intro 25693
gen 25694
gen 25695
gen 25696
gen 25697
mp 160 25537 25698
intro 25699
= 5773 17
spec 2961 8 2813
+ 394 18
= 25703 1
= 25703 13
= 1 17864
subst 25706 5792 127 2813 17982
subst 9445 127 5792 25707 17093
+ 1 24646
+ 17864 5
= 1 25710
= 25710 1
+ 18157 5
= 25713 1
+ 5 11688
spec 32 142 20329
+ 17 505
= 25717 25
spec 5719 1 5720
refl 5774
law 25720
subst 25718 143 11688 25719 25721
+ 18157 1
+ 17 2518
= 25723 25724
spec 15393 142 15394
spec 25725 1 25726
subst 25714 5774 25715 25722 25727
subst 25714 25715 25709 25716 25728
= 25710 13
spec 5719 5 5720
refl 5793
law 25732
subst 25730 5792 24646 25731 25733
subst 25712 25229 25709 25729 25734
subst 25711 5793 25709 25735 25733
+ 142 13
+ 394 12493
= 25738 1
+ 5 17864
= 25740 8
refl 25605
law 25742
subst 25741 5792 24646 25731 25743
spec 5731 1 5732
spec 20468 5 25745
subst 25739 25605 25709 25744 25746
= 25703 2518
refl 5773
law 25749
subst 25748 8 13 12515 25750
subst 25704 25737 25709 25747 25751
subst 25704 25709 5793 25736 25752
subst 25705 5792 127 25708 25753
subst 25704 128 17 25285 25754
mp 25701 25702 25755
intro 25756
mp 2963 2813 25757
intro 25758
gen 25759
mp 131 2813 25760
intro 25761
dne 25762
mp 2503 2813 25763
intro 25764
gen 25765
mp 131 2813 25766
intro 25767
dne 25768
intro 25769
intro 25770
gen 25771
gen 25772
gen 25773
mp 141 25700 25774
intro 25775
= 11606 1
spec 121 0 2813
= 5457 1
subst 25779 5 1 2813 11608
mp 25777 25778 25780
intro 25781
intro 25782
gen 25783
gen 25784
mp 126 25776 25785
intro 25786
= 8275 208
spec 115 51 2813
= 1 6
subst 25790 208 246 14493 25028
subst 14470 246 208 25791 14467
mp 25788 25789 25792
intro 25793
gen 25794
mp 118 25787 25795
intro 25796
spec 110 1 2813
mp 3 25798 10907
intro 25799
gen 25800
mp 113 25797 25801
intro 25802
= 8257 1
spec 105 0 2813
mp 25804 25805 14475
intro 25806
gen 25807
mp 108 25803 25808
intro 25809
* 1 0
= 25811 0
spec 100 0 2813
mul0 1
law 25814
mp 25812 25813 25815
intro 25816
gen 25817
mp 103 25810 25818
intro 25819
spec 95 1 2813
mp 56 25821 14486
intro 25822
gen 25823
mp 98 25820 25824
intro 25825
spec 90 51 2813
mp 53 25827 15084
intro 25828
gen 25829
mp 93 25826 25830
intro 25831
* 69 208
* 17 236
= 25833 25834
imp 84 25835
all 25836
* 59 0
* 5 25811
= 25838 25839
ind 84
* 69 0
= 25842 1
= 10698 70
= 1 11202
refl 25811
law 25846
subst 25845 25811 0 25815 25847
refl 11202
law 25849
subst 25844 0 25811 25848 25850
= 1 10698
mul0 5
law 25853
subst 25852 11202 0 25854 25850
subst 8339 11202 25839 25851 25855
mul0 59
law 25857
subst 25843 0 25839 25856 25858
mp 25840 25841 25859
* 378 6
= 25861 1
+ 82 69
* 378 5
+ 25864 378
= 25865 1
+ 83 69
+ 23077 378
= 25868 1
+ 59 5
* 17 25870
+ 69 17
* 127 25872
= 25873 268
= 1 24621
mulS 5 1
law 25876
refl 236
law 25878
subst 25875 236 25870 25877 25879
refl 25871
law 25881
subst 25874 25870 236 25880 25882
= 1 25873
* 127 818
+ 23077 268
= 25885 25886
spec 20876 59 20877
spec 25887 5 25888
subst 25884 25871 25867 25889 25882
subst 25869 25871 25834 25883 25890
= 25865 22267
refl 25863
law 25893
subst 25892 82 83 2813 25894
subst 25866 25867 25834 25891 25895
mulS 69 1
law 25897
subst 25862 25863 25834 25896 25898
intro 25899
gen 25900
mp 25837 25860 25901
gen 25902
gen 25903
mp 87 25832 25904
intro 25905
* 12525 5
= 25907 1
* 1 18
* 5 12525
= 25910 1
+ 2552 64
+ 8195 1069
= 25913 1
+ 70 64
+ 163 1069
= 25916 800
spec 66 1 2813
spec 65 5 25918
refl 25915
law 25920
subst 25917 64 59 25919 25921
= 25913 24699
spec 65 17 25918
refl 25912
law 25925
subst 25923 2552 70 25924 25926
subst 25914 25915 77 25922 25927
* 5 128
+ 8195 59
= 25929 25930
spec 73 17 15091
spec 25931 5 25932
subst 25911 25912 77 25928 25933
* 12525 1
* 1 12525
= 25935 25936
spec 66 18 2813
spec 25937 1 25938
subst 25908 25909 77 25934 25939
gen 25940
gen 25941
gen 25942
mp 81 25906 25943
intro 25944
* 17 24824
+ 69 235
= 25946 25947
imp 72 25948
all 25949
* 5 8257
+ 59 11202
= 25951 25952
ind 72
* 17 11606
= 25955 1
= 69 1
+ 59 0
+ 69 0
= 25959 818
refl 25958
law 25961
subst 25960 0 11202 25855 25962
= 1 25959
add0 59
law 25965
subst 25964 25958 59 25966 25962
subst 25957 25958 25952 25963 25967
= 25955 70
refl 25951
law 25970
subst 25969 8257 1 14475 25971
subst 25956 59 25952 25968 25972
mp 25953 25954 25973
* 127 24839
= 25975 1
* 17 9
* 127 24837
= 25978 1
+ 68 17
* 127 18
+ 25981 127
= 25982 1
+ 71 17
+ 378 163
+ 25985 127
= 25986 1
+ 70 17
+ 69 25988
+ 163 127
+ 378 25990
= 25991 787
mulS 17 1
law 25993
subst 24547 235 25988 25994 24549
refl 25989
law 25996
subst 25992 25988 235 25995 25997
+ 25985 1
+ 378 800
= 25999 26000
+ 10960 1
+ 751 8
= 26002 26003
all 26004
spec 23 69 2813
spec 26005 70 26006
spec 26001 17 26007
subst 25987 25989 25947 25998 26008
= 25982 5739
refl 25980
law 26011
subst 26010 68 71 2813 26012
subst 25983 25984 25947 26009 26013
mulS 17 8
law 26015
subst 25979 25980 25947 26014 26016
= 25975 268
refl 25946
law 26019
subst 26018 24824 9 24842 26020
subst 25976 25977 25947 26017 26021
intro 26022
gen 26023
mp 25950 25974 26024
gen 26025
gen 26026
mp 75 25945 26027
intro 26028
= 236 23838
imp 65 26030
all 26031
= 25811 48
ind 65
= 11202 1
subst 26035 0 48 17490 25815
mp 26033 26034 26036
= 24621 1
= 25872 1
+ 64 5
* 6 17
= 1 26041
spec 62 1 2813
spec 61 5 26043
refl 23838
law 26045
subst 26042 23838 26040 26044 26046
= 25872 42
refl 25870
law 26049
subst 26048 59 64 2813 26050
subst 26039 26040 23838 26047 26051
subst 26038 25870 23838 26052 25877
intro 26053
gen 26054
mp 26032 26037 26055
gen 26056
mp 67 26029 26057
intro 26058
* 6 208
+ 236 208
= 26060 26061
imp 61 26062
all 26063
+ 25811 0
= 23956 26065
ind 61
= 23960 1
+ 11202 0
= 1 26069
add0 25811
law 26071
refl 26065
law 26073
subst 26070 26065 25811 26072 26074
subst 8339 25811 26065 26075 25848
subst 26068 0 26065 26076 23964
mp 26066 26067 26077
* 183 6
= 26079 1
+ 17682 183
= 26081 1
+ 60 6
+ 69 5
+ 26084 183
= 26085 1
+ 60 5
s 26087
+ 26084 17
s 26089
= 26090 1
+ 25870 1
s 26092
+ 25872 5
s 26094
= 26095 1
+ 25870 208
+ 25872 6
= 26098 25053
refl 26097
law 26100
subst 26099 25870 236 25880 26101
= 1 26098
addS 25870 1
law 26104
subst 26103 26097 26093 26105 26101
subst 26096 26097 26061 26102 26106
= 26090 208
+ 26084 1
+ 818 5
= 26109 26110
+ 475 1
+ 787 5
= 26112 26113
all 26114
spec 29 59 2813
spec 26115 1 26116
spec 26111 5 26117
refl 26088
law 26119
subst 26108 26087 26092 26118 26120
subst 26091 26093 26061 26107 26121
addS 60 5
law 26123
subst 26086 26088 26061 26122 26124
= 26081 25057
subst 26126 58 60 2813 24080
subst 26082 26083 26061 26125 26127
mulS 6 1
law 26129
subst 26080 24078 26061 26128 26130
intro 26131
gen 26132
mp 26064 26078 26133
gen 26134
mp 63 26059 26135
intro 26136
* 51 208
= 26138 208
imp 56 26139
all 26140
* 51 0
= 26142 0
ind 56
mul0 51
law 26145
mp 26143 26144 26146
* 51 6
= 26148 1
+ 55 51
+ 1952 51
= 26151 1
+ 55 0
s 26153
+ 1952 0
s 26155
= 26156 1
subst 14485 55 1 2813 14488
= 26156 208
add0 55
law 26160
refl 26154
law 26162
subst 26159 26153 55 26161 26163
subst 26157 14456 208 26158 26164
addS 55 0
law 26166
subst 26152 26154 208 26165 26167
mulS 51 1
law 26169
subst 26149 26150 208 26168 26170
intro 26171
gen 26172
mp 26141 26147 26173
mp 57 26137 26174
intro 26175
= 15080 1
+ 25811 1
+ 11202 5
= 26179 1
= 26179 13
refl 26178
law 26182
subst 26181 25811 0 25815 26183
subst 26180 2 1 10907 26184
mulS 1 0
law 26186
subst 26177 26178 1 26185 26187
gen 26188
mp 54 26176 26189
intro 26190
* 0 208
= 26192 0
imp 49 26193
all 26194
= 1227 0
ind 49
mp 26196 26197 15233
* 0 6
= 26199 1
+ 48 0
+ 10910 0
= 26202 1
add0 48
law 26204
subst 26203 48 0 2813 26205
mulS 0 1
law 26207
subst 26200 26201 0 26206 26208
intro 26209
gen 26210
mp 26195 26198 26211
mp 50 26191 26212
intro 26213
= 128 25
imp 26215 6277
= 143 8
imp 26217 8354
all 26218
spec 40 17 2813
spec 26219 5 26220
spec 26216 1 26221
= 150 1
= 12053 1
spec 14 5 14466
subst 26224 13 8 26225 2813
subst 26223 42 8 26226 12087
mp 36 26222 26227
intro 26228
gen 26229
gen 26230
gen 26231
mp 47 26214 26232
intro 26233
+ 17 208
= 26235 24824
imp 26236 37
imp 38 26237
all 26238
= 11606 8257
imp 26240 119
ind 38
subst 25779 8257 1 14475 2813
subst 768 11606 1 26243 25069
intro 26244
mp 26241 26242 26245
= 25102 9
inj 25 8
law 26248
+ 127 6
= 26250 1
subst 26251 24824 9 24842 2813
= 1 26250
addS 17 1
law 26254
refl 26235
law 26256
subst 26253 26235 25102 26255 26257
subst 25105 26235 9 26252 26258
mp 26247 26249 26259
mp 36 2813 26260
intro 26261
intro 26262
gen 26263
mp 26239 26246 26264
gen 26265
gen 26266
mp 41 26234 26267
intro 26268
+ 127 18
= 26270 1
+ 12525 5
= 26272 1
+ 12493 1
+ 12614 1
= 26275 20729
spec 15393 17 15394
spec 26276 1 26277
= 26272 13
spec 5740 5 5741
refl 19
law 26281
subst 26279 18 12493 26280 26282
subst 26273 26274 31 26278 26283
= 1 26272
+ 12525 1
= 26286 20728
spec 5795 5 5796
spec 26287 1 26288
subst 26285 19 20 26289 26282
subst 26271 19 31 26284 26290
gen 26291
gen 26292
gen 26293
mp 35 26269 26294
intro 26295
+ 17 13
+ 150 17
= 1 26298
spec 5795 1 5796
spec 15392 5 26300
refl 26
law 26302
subst 26299 26 26297 26301 26303
= 26270 128
refl 20
law 26306
subst 26305 8 13 12515 26307
subst 26271 26297 26 26304 26308
subst 26273 20 26 26309 26289
gen 26310
gen 26311
gen 26312
mp 30 26296 26313
intro 26314
+ 18 208
+ 17 24824
= 26316 26317
imp 21 26318
all 26319
+ 8 0
+ 5 8257
= 26321 26322
ind 21
+ 18 0
= 26325 1
= 18 25
= 1 11606
refl 8257
law 26329
subst 26328 8257 1 14475 26330
refl 8
law 26332
subst 26327 1 8257 26331 26333
add0 8
law 26335
subst 26326 8 26322 26334 26336
mp 26323 26324 26337
+ 12525 6
= 26339 1
s 19
s 26272
= 26342 1
s 20
s 26270
= 26345 1
+ 17 9
+ 127 24837
= 26348 128
refl 26347
law 26350
subst 26349 9 24824 24845 26351
= 1 26348
addS 17 8
law 26354
subst 26353 26347 26344 26355 26351
subst 26346 26347 26317 26352 26356
= 26342 208
refl 26341
law 26359
subst 26358 19 20 2813 26360
subst 26343 26344 26317 26357 26361
addS 18 1
law 26363
subst 26340 26341 26317 26362 26364
intro 26365
gen 26366
mp 26320 26338 26367
gen 26368
gen 26369
mp 24 26315 26370
intro 26371
= 24824 22446
imp 14 26373
all 26374
= 8257 2
ind 14
= 1 12554
refl 2
law 26379
subst 26378 2 1 10907 26380
subst 25777 1 2 26381 14475
mp 26376 26377 26382
s 13
= 1 22449
spec 11 1 2813
spec 10 5 26386
subst 26385 22446 26384 26387 22474
= 24837 208
refl 9
law 26390
subst 26389 8 13 2813 26391
subst 24838 26384 22446 26388 26392
subst 25065 9 22446 26393 24842
intro 26394
gen 26395
mp 26375 26383 26396
gen 26397
mp 16 26372 26398
intro 26399
+ 6 208
s 24824
= 26401 26402
imp 10 26403
all 26404
+ 208 0
= 26406 14471
ind 10
+ 6 0
= 26409 1
subst 25009 1 8257 26331 25028
add0 208
law 26412
subst 26410 208 14471 26411 26413
mp 26407 26408 26414
+ 183 6
= 26416 1
s 7
s 22452
= 26419 1
s 9
s 24837
= 26422 208
refl 26421
law 26424
subst 26423 9 24824 24845 26425
= 26419 208
refl 26418
law 26428
subst 26427 7 9 2813 26429
subst 26420 26421 26402 26426 26430
addS 6 1
law 26432
subst 26417 26418 26402 26431 26433
intro 26434
gen 26435
mp 26405 26415 26436
gen 26437
mp 12 26400 26438
intro 26439
+ 0 208
= 26441 208
imp 3 26442
all 26443
= 15228 0
ind 3
mp 26445 26446 15230
+ 0 6
= 26448 1
s 2
s 12554
= 26451 208
refl 26450
law 26453
subst 26452 2 1 2813 26454
addS 0 1
law 26456
subst 26449 26450 208 26455 26457
intro 26458
gen 26459
mp 26444 26447 26460
mp 4 26440 26461"
open FactorCountKernel.ReplayBlock
theorem goalOk : allowed FactorCountKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorCountKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorCountKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorCountKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorCountKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorCountKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorCountKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorCountKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorCountKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorCountKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FactorCountKernel.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FactorCountKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FactorCountKernel.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take FactorCountKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take FactorCountKernel.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take FactorCountKernel.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take FactorCountKernel.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take FactorCountKernel.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take FactorCountKernel.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done FactorCountKernel.Theory.pa target part17.rest := by decide +kernel
theorem verified : FactorCountKernel.accept FactorCountKernel.Theory.pa target certificate := 
  finish FactorCountKernel.Theory.pa target certificate goalOk
    (link FactorCountKernel.Theory.pa target (start certificate) 24 result0
    (link FactorCountKernel.Theory.pa target part0.rest 11 result1
    (link FactorCountKernel.Theory.pa target part1.rest 12 result2
    (link FactorCountKernel.Theory.pa target part2.rest 2 result3
    (link FactorCountKernel.Theory.pa target part3.rest 2 result4
    (link FactorCountKernel.Theory.pa target part4.rest 2 result5
    (link FactorCountKernel.Theory.pa target part5.rest 5 result6
    (link FactorCountKernel.Theory.pa target part6.rest 6 result7
    (link FactorCountKernel.Theory.pa target part7.rest 7 result8
    (link FactorCountKernel.Theory.pa target part8.rest 13 result9
    (link FactorCountKernel.Theory.pa target part9.rest 9 result10
    (link FactorCountKernel.Theory.pa target part10.rest 13 result11
    (link FactorCountKernel.Theory.pa target part11.rest 7 result12
    (link FactorCountKernel.Theory.pa target part12.rest 10 result13
    (link FactorCountKernel.Theory.pa target part13.rest 9 result14
    (link FactorCountKernel.Theory.pa target part14.rest 7 result15
    (link FactorCountKernel.Theory.pa target part15.rest 9 result16
    (link FactorCountKernel.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  FactorCountKernel.export_negative verified FactorCountKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4)))))))))))))))))))) :=
  FactorCountKernel.export_correct verified FactorCountKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorCountReplay

-- FactorCountPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorCountReplay
open FactorCountKernel

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end FactorCountReplay
