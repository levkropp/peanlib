-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdNonsquareReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdNonsquarePA.Peanis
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

end ZsqrtdNonsquarePA.Peanis



namespace ZsqrtdNonsquarePA.Peanis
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

end ZsqrtdNonsquarePA.Peanis



namespace ZsqrtdNonsquarePA.Peanis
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

end ZsqrtdNonsquarePA.Peanis



namespace ZsqrtdNonsquarePA.Peanis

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

end ZsqrtdNonsquarePA.Peanis



namespace ZsqrtdNonsquarePA.Peanis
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

end ZsqrtdNonsquarePA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdNonsquarePA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdNonsquarePA.Peanis.Term.var
  | "z" => some ``ZsqrtdNonsquarePA.Peanis.Term.zero
  | "s" => some ``ZsqrtdNonsquarePA.Peanis.Term.succ
  | "+" => some ``ZsqrtdNonsquarePA.Peanis.Term.add
  | "*" => some ``ZsqrtdNonsquarePA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdNonsquarePA.Peanis.Form.bot
  | "=" => some ``ZsqrtdNonsquarePA.Peanis.Form.eq
  | "in" => some ``ZsqrtdNonsquarePA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdNonsquarePA.Peanis.Form.imp
  | "all" => some ``ZsqrtdNonsquarePA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdNonsquarePA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdNonsquarePA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdNonsquarePA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdNonsquarePA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdNonsquarePA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdNonsquarePA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdNonsquarePA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdNonsquarePA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdNonsquarePA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdNonsquarePA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdNonsquarePA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdNonsquarePA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdNonsquarePA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdNonsquarePA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdNonsquarePA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdNonsquarePA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdNonsquarePA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdNonsquarePA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdNonsquarePA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdNonsquarePA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdNonsquarePA.Peanis.Proof.comp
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

elab "zsqrtd_nonsquare_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdNonsquarePA.Peanis.Export



namespace ZsqrtdNonsquarePA.PeanisMeta.Direct
open ZsqrtdNonsquarePA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : ZsqrtdNonsquarePA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : ZsqrtdNonsquarePA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdNonsquarePA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdNonsquarePA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdNonsquarePA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdNonsquarePA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdNonsquarePA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end ZsqrtdNonsquarePA.PeanisMeta.Direct

open ZsqrtdNonsquarePA.Peanis Lean
namespace ZsqrtdNonsquarePA.PeanisMeta.Checked
open ZsqrtdNonsquarePA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdNonsquarePA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdNonsquarePA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdNonsquarePA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdNonsquarePA.PeanisMeta.Checked

namespace ZsqrtdNonsquarePA.PeanisMeta.Checked
open ZsqrtdNonsquarePA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end ZsqrtdNonsquarePA.PeanisMeta.Checked



namespace ZsqrtdNonsquareReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdNonsquarePA.Peanis.Form :=
  zsqrtd_nonsquare_pa_table% "v n3
v n2
* 0 1
z
= 2 3
v n4
v n0
* 6 6
+ 0 7
= 5 8
bot
imp 9 10
all 11
v n1
* 13 13
* 1 7
+ 14 15
* 0 7
= 16 17
= 13 3
= 6 3
imp 20 10
imp 19 21
imp 22 10
imp 18 23
imp 23 18
imp 25 10
imp 24 26
imp 27 10
imp 12 28
imp 4 29
all 30
all 31
all 32
all 33
= 0 7
imp 35 10
all 36
= 14 15
imp 38 23
imp 37 39
all 40
all 41
all 42
s 13
* 44 44
s 6
* 46 46
* 1 47
= 45 48
imp 49 10
imp 37 50
all 51
all 52
all 53
= 13 7
imp 55 10
all 56
s 3
+ 58 6
= 59 13
imp 60 10
all 61
imp 62 10
imp 57 63
all 64
imp 65 10
imp 54 66
imp 67 10
imp 68 10
imp 43 69
imp 70 10
imp 71 10
imp 34 72
imp 73 10"
noncomputable def certificate : ZsqrtdNonsquarePA.Peanis.Proof :=
  zsqrtd_nonsquare_pa_table% "z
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
= 246 17
imp 247 89
all 248
imp 249 89
= 246 5
imp 251 89
all 252
imp 253 89
= 246 69
imp 255 89
all 256
imp 257 89
imp 254 258
imp 250 259
all 260
all 261
imp 188 123
all 263
all 264
s 51
+ 266 1
= 267 5
imp 268 89
all 269
imp 270 89
= 59 17
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 5
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
imp 284 89
imp 278 89
imp 286 89
imp 277 287
imp 288 89
imp 289 89
imp 275 290
imp 291 89
imp 292 89
all 293
imp 294 89
imp 285 295
imp 271 296
all 297
= 48 5
imp 299 89
all 300
imp 301 89
imp 302 206
all 303
= 70 5
imp 305 89
all 306
imp 307 89
= 5 0
imp 309 89
imp 207 310
imp 308 311
all 312
all 313
= 25 69
imp 315 89
all 316
imp 317 89
imp 254 318
all 319
all 320
imp 207 123
imp 308 322
all 323
all 324
= 7 17
imp 326 89
all 327
imp 328 89
imp 329 89
imp 271 330
imp 331 89
imp 332 89
imp 275 333
imp 334 89
imp 335 89
all 336
imp 337 89
imp 285 338
imp 271 339
all 340
* 127 1
= 342 17
imp 343 89
all 344
imp 345 89
= 342 5
imp 347 89
all 348
imp 349 89
imp 308 350
imp 346 351
all 352
all 353
all 354
* 0 0
+ 356 1
= 357 0
imp 358 89
all 359
imp 360 89
* 51 51
= 246 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 215 329
all 370
all 371
imp 201 89
imp 373 219
all 374
all 375
* 5 5
s 377
+ 378 1
* 6 6
= 379 380
imp 381 89
all 382
imp 383 89
all 384
+ 377 1
= 386 377
imp 387 89
all 388
imp 389 89
imp 384 89
imp 390 391
imp 392 89
all 393
= 386 17
imp 395 89
all 396
imp 397 89
= 184 380
imp 399 89
all 400
imp 401 89
imp 402 89
imp 398 403
imp 404 89
s 127
= 386 406
imp 407 89
all 408
imp 409 89
s 406
+ 411 1
= 412 380
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 405 422
all 423
all 424
imp 405 89
all 426
imp 427 89
all 428
= 5 51
imp 430 89
imp 202 285
imp 431 432
imp 308 433
all 434
all 435
= 267 17
imp 437 89
all 438
imp 439 89
imp 201 285
imp 440 441
imp 308 442
all 443
all 444
s 142
+ 446 1
= 447 127
imp 448 89
all 449
imp 450 89
s 161
+ 452 1
= 453 163
imp 454 89
all 455
imp 456 89
imp 123 457
imp 250 458
imp 451 459
all 460
all 461
all 462
all 463
= 7 377
imp 465 89
all 466
imp 467 89
imp 271 468
all 469
imp 405 329
imp 440 471
all 472
all 473
all 471
imp 271 475
all 476
* 17 17
+ 478 1
= 479 127
imp 480 89
all 481
imp 482 89
= 386 127
imp 484 89
all 485
imp 486 89
+ 406 1
= 488 380
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 123
imp 483 496
all 497
all 498
all 499
all 496
imp 275 89
imp 501 502
imp 271 503
all 504
imp 505 89
imp 271 506
imp 507 89
imp 284 508
imp 508 284
imp 510 89
imp 509 511
imp 512 89
all 513
= 59 127
imp 515 89
all 516
imp 517 89
imp 518 89
imp 219 519
imp 271 520
all 521
= 1 17
imp 277 523
imp 518 524
all 525
imp 526 89
imp 440 527
imp 528 89
imp 522 529
imp 402 530
imp 440 531
all 532
all 533
= 267 266
imp 535 89
all 536
imp 537 89
= 59 266
imp 539 89
all 540
imp 541 89
= 1 266
imp 277 543
imp 542 544
all 545
imp 546 89
imp 538 547
imp 548 89
imp 284 502
imp 550 89
imp 551 89
all 552
imp 553 89
imp 277 554
all 555
= 342 69
imp 557 89
all 558
imp 559 89
imp 346 560
all 561
all 562
all 563
imp 231 89
all 565
imp 566 89
imp 567 206
all 568
imp 275 275
imp 102 570
all 571
imp 572 89
imp 92 573
imp 574 89
imp 575 89
imp 102 576
imp 577 89
all 578
imp 254 212
all 580
= 246 6
imp 582 89
all 583
imp 584 89
all 585
= 7 406
imp 587 89
all 588
imp 589 89
* 406 1
+ 591 5
= 592 17
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 599 89
all 600
imp 601 89
all 602
all 603
= 7 127
imp 605 89
all 606
imp 607 89
+ 69 1
= 609 127
imp 610 89
imp 608 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 254 619
all 620
all 621
= 17 0
= 1 127
imp 623 624
= 246 127
imp 626 89
all 627
imp 628 89
+ 342 5
= 630 142
imp 631 89
all 632
imp 633 89
imp 634 89
imp 608 635
imp 636 89
imp 629 637
imp 638 89
imp 625 639
imp 640 89
imp 613 641
all 642
all 643
all 644
all 645
imp 309 523
+ 70 5
= 648 127
imp 649 89
all 650
imp 651 89
imp 652 89
imp 329 653
imp 654 89
imp 250 655
imp 656 89
imp 647 657
imp 658 89
imp 659 89
all 660
imp 661 89
all 662
all 663
= 59 142
imp 665 89
all 666
imp 667 89
imp 518 275
imp 668 669
all 670
imp 671 89
imp 275 672
imp 673 89
imp 674 89
imp 518 675
imp 676 89
imp 668 275
imp 518 678
all 679
imp 680 89
imp 518 681
imp 682 89
imp 683 89
imp 275 684
imp 685 89
imp 677 686
all 687
all 688
all 689
= 342 18
imp 691 89
all 692
imp 693 89
imp 694 350
imp 346 695
all 696
all 697
all 698
imp 694 346
imp 350 700
all 701
all 702
all 703
+ 17 163
+ 0 342
= 705 706
imp 707 89
all 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 308
all 714
all 715
v n5
* 717 5
+ 142 718
* 717 1
+ 127 720
= 719 721
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
+ 127 718
+ 17 720
= 729 730
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
= 719 730
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 737 744
imp 728 745
all 746
all 747
all 748
all 749
* 142 5
+ 127 751
* 142 1
+ 17 753
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
+ 17 751
+ 127 753
= 762 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 761 770
all 771
all 772
all 773
= 753 127
imp 775 89
all 776
imp 777 89
imp 761 737
imp 778 779
all 780
all 781
all 782
all 783
imp 308 713
all 785
all 786
= 59 717
imp 788 89
all 789
imp 790 89
imp 791 275
imp 668 792
all 793
imp 794 89
imp 668 795
imp 796 89
imp 797 89
imp 518 798
imp 799 89
imp 518 792
all 801
imp 802 89
imp 668 803
imp 804 89
imp 805 89
imp 275 806
imp 807 89
imp 800 808
imp 728 809
all 810
all 811
all 812
all 813
imp 623 309
= 7 142
imp 816 89
all 817
imp 818 89
* 127 17
+ 820 1
= 821 142
imp 822 89
imp 819 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 629 828
imp 829 89
imp 815 830
imp 831 89
imp 613 832
all 833
all 834
all 835
all 836
imp 309 206
imp 250 616
imp 839 89
imp 838 840
imp 841 89
imp 842 89
all 843
imp 844 89
all 845
all 846
s 717
= 447 848
imp 849 89
all 850
imp 851 89
* 446 5
+ 853 127
= 854 717
* 446 1
+ 856 17
= 857 717
imp 858 219
imp 855 859
imp 852 860
all 861
all 862
all 863
all 864
all 865
all 866
= 488 717
imp 868 89
all 869
imp 870 89
* 142 127
+ 872 17
= 873 717
imp 874 89
imp 871 875
imp 876 89
= 7 717
imp 878 89
all 879
imp 880 89
+ 751 1
= 882 717
imp 883 89
imp 881 884
imp 885 89
= 127 5
= 17 1
imp 888 89
imp 887 889
imp 890 89
imp 886 891
imp 877 892
all 893
all 894
all 895
all 896
all 897
all 898
imp 641 613
imp 832 900
imp 629 901
all 902
all 903
all 904
all 905
imp 641 610
imp 832 907
all 908
all 909
all 910
all 911
+ 142 342
= 705 913
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 659 920
all 921
all 922
all 923
= 127 0
= 5 17
imp 925 926
= 246 142
imp 928 89
all 929
imp 930 89
= 184 142
imp 932 89
all 933
imp 934 89
+ 753 17
= 936 127
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 931 943
imp 944 89
imp 927 945
imp 946 89
imp 791 678
all 948
imp 949 89
imp 518 950
imp 951 89
imp 952 89
imp 668 953
imp 954 89
imp 808 955
imp 947 956
all 957
all 958
all 959
all 960
= 25 127
imp 962 89
all 963
imp 964 89
imp 677 89
all 966
imp 967 89
imp 965 968
all 969
all 970
all 971
all 968
all 973
* 820 1
= 975 163
imp 976 89
all 977
imp 978 89
imp 308 979
all 980
all 981
all 982
imp 623 89
imp 979 308
imp 984 985
all 986
all 987
all 988
= 342 717
imp 990 89
all 991
imp 992 89
= 342 142
imp 994 89
all 995
imp 996 89
v n6
= 59 998
imp 999 89
all 1000
imp 1001 89
imp 791 668
imp 1002 1003
all 1004
imp 1005 89
imp 997 1006
imp 1007 89
imp 1008 89
imp 993 1009
imp 1010 89
* 17 717
= 59 1012
imp 1013 89
all 1014
imp 1015 89
* 17 142
= 59 1017
imp 1018 89
all 1019
imp 1020 89
* 17 127
= 59 1022
imp 1023 89
all 1024
imp 1025 89
imp 1021 1026
imp 1016 1027
imp 1011 1028
all 1029
all 1030
all 1031
all 1032
all 1033
imp 119 308
all 1035
all 1036
imp 275 276
imp 518 1038
all 1039
= 55 17
imp 1041 89
all 1042
imp 1043 89
= 59 51
imp 1045 89
all 1046
imp 1047 89
imp 275 1048
imp 518 1049
all 1050
imp 1051 89
imp 97 1052
imp 1053 89
imp 1054 89
imp 1044 1055
imp 1056 89
imp 1040 1057
all 1058
all 1059
imp 518 276
imp 275 1061
all 1062
= 59 820
imp 1064 89
all 1065
imp 1066 89
imp 1067 518
imp 518 1067
imp 1069 89
imp 1068 1070
imp 1071 89
imp 1063 1072
all 1073
all 1074
all 1075
imp 668 276
imp 275 1077
all 1078
imp 1067 275
imp 275 1067
imp 1081 89
imp 1080 1082
imp 1083 89
imp 1079 1084
all 1085
all 1086
all 1087
* 1 1
= 1089 0
imp 1090 89
imp 207 1091
all 1092
imp 1090 206
all 1094
* 478 1
= 1096 377
imp 1097 89
all 1098
imp 1099 89
imp 1100 308
all 1101
all 1102
= 820 0
+ 127 1089
= 142 1105
imp 1106 89
all 1107
* 17 1089
+ 377 1109
* 127 1089
= 1110 1111
imp 309 207
imp 1113 89
imp 1112 1114
imp 1108 1115
imp 1104 1116
all 1117
all 1118
all 1119
all 1120
imp 1114 1112
imp 1122 89
imp 1115 1123
imp 1124 89
imp 1108 1125
imp 1104 1126
all 1127
all 1128
all 1129
all 1130
= 127 1089
imp 1132 89
all 1133
= 377 1109
imp 1135 1114
imp 1134 1136
all 1137
all 1138
all 1139
* 208 208
* 17 1141
= 380 1142
imp 1143 89
imp 1134 1144
all 1145
all 1146
all 1147
= 5 1089
imp 1149 89
all 1150
imp 1151 254
all 1152
imp 1153 89
imp 1148 1154
imp 1155 89
imp 1156 89
imp 1140 1157
imp 1158 89
hyp
mp 1131 1160 1160
mp 1140 1160 1160
mp 1148 1160 1160
mp 1153 1163 1160
intro 1164
mp 1156 1162 1165
intro 1166
mp 1159 1161 1167
intro 1168
intro 1169
= 0 1
imp 1171 89
imp 1172 254
imp 112 1173
spec 225 0 1160
spec 1174 1 1175
spec 112 1 1160
mp 112 1176 1177
= 1 356
spec 1150 0 1160
mul0 0
law 1181
refl 356
law 1183
subst 1179 356 0 1182 1184
subst 119 0 356 1185 1160
mp 1179 1180 1186
intro 1187
refl 0
law 1189
subst 206 0 1 1160 1190
mp 206 1188 1191
intro 1192
mp 1172 1178 1193
intro 1194
gen 1195
mp 1153 1170 1196
intro 1197
= 6 0
= 246 0
imp 1200 89
all 1201
imp 1202 89
spec 196 0 1160
= 184 0
imp 1205 89
all 1206
imp 1207 89
= 246 183
imp 1209 89
all 1210
imp 1211 89
= 246 406
imp 1213 89
all 1214
imp 1215 89
= 488 5
imp 1217 89
all 1218
imp 1219 89
imp 1220 254
imp 1216 1221
imp 123 254
imp 250 1223
all 1224
spec 140 51 1160
spec 1225 6 1226
spec 1222 0 1227
spec 585 5 1160
mp 1212 1228 1229
= 183 1
imp 1231 1220
spec 125 6 1160
spec 1232 0 1233
mp 1199 1234 1160
mp 1208 1230 1235
mp 1203 1204 1236
intro 1237
= 208 0
imp 1239 89
imp 1199 1240
= 142 1089
imp 1242 89
all 1243
* 183 183
= 1245 1111
= 183 0
imp 1247 207
imp 1248 89
imp 1246 1249
imp 1244 1250
= 717 1089
imp 1252 89
all 1253
* 142 1089
= 377 1255
imp 1256 1114
imp 1254 1257
all 1258
spec 1139 17 1160
spec 1259 6 1260
spec 1251 208 1261
mp 1134 1262 1160
mp 1143 1263 1160
mp 1199 1160 1160
intro 1265
intro 1266
mp 1241 1264 1267
intro 1268
dne 1269
mp 1199 1238 1270
intro 1271
intro 1272
gen 1273
gen 1274
gen 1275
mp 1148 1198 1276
intro 1277
* 0 1089
+ 377 1279
= 1280 1109
+ 0 1089
= 127 1282
imp 1283 89
all 1284
* 17 0
= 1286 0
* 127 0
= 1288 0
= 142 1282
imp 1290 89
all 1291
+ 478 1279
= 1293 1111
imp 623 207
imp 1295 89
imp 1294 1296
imp 1292 1297
imp 1289 1298
* 142 0
= 1300 0
= 717 1282
imp 1302 89
all 1303
= 1280 1255
imp 1305 1114
imp 1304 1306
imp 1301 1307
all 1308
* 717 17
= 1310 0
= 998 1105
imp 1312 89
all 1313
* 717 1089
= 1110 1315
imp 1316 1114
imp 1314 1317
imp 1311 1318
all 1319
all 1320
spec 1120 17 1160
spec 1321 0 1322
spec 1309 5 1323
spec 1299 1 1324
mul0 17
law 1326
mp 1287 1325 1327
spec 1243 1 1160
= 142 1
spec 3 1089 1160
subst 1330 1282 1089 1331 1160
mp 1132 1329 1332
intro 1333
gen 1334
mp 1285 1328 1335
* 0 377
+ 478 1337
= 1338 1
+ 377 0
add0 377
law 1341
= 1338 479
spec 49 1089 1160
refl 1280
law 1345
subst 1343 1279 0 1344 1346
subst 1339 1340 377 1342 1347
subst 1339 377 1109 1160 1348
mp 1281 1336 1349
intro 1350
intro 1351
gen 1352
gen 1353
gen 1354
mp 1140 1278 1355
intro 1356
= 872 0
+ 142 1089
= 717 1359
imp 1360 89
all 1361
+ 478 1111
= 1363 1255
imp 1364 1296
imp 1362 1365
imp 1358 1366
* 717 142
= 1368 0
+ 717 1089
= 998 1370
imp 1371 89
all 1372
+ 377 1255
= 1374 1315
imp 1375 1114
imp 1373 1376
imp 1369 1377
all 1378
* 998 17
= 1380 0
v n7
= 1382 1105
imp 1383 89
all 1384
* 998 1089
= 1110 1386
imp 1387 1114
imp 1385 1388
imp 1381 1389
all 1390
all 1391
spec 1120 127 1160
spec 1392 17 1393
spec 1379 5 1394
spec 1367 1 1395
mp 1104 1396 1160
mp 1108 1397 1160
mp 1112 1398 1160
intro 1399
mp 1115 1160 1400
* 127 377
+ 1089 1402
* 142 377
= 1403 1404
refl 5
law 1406
subst 523 5 0 1160 1407
+ 356 1111
= 1409 1255
refl 1
law 1411
subst 278 1 0 1160 1412
* 127 356
+ 356 1414
= 1415 1
* 142 356
= 1 1417
= 1417 1
mul0 127
law 1420
= 1417 753
refl 1414
law 1423
subst 1422 356 0 1182 1424
subst 1419 1288 0 1421 1425
subst 1418 1414 0 1426 1424
+ 0 0
add0 0
law 1429
* 17 356
+ 0 1431
+ 0 1414
= 1433 2
= 1414 1
= 1414 342
refl 1431
law 1437
subst 1436 356 0 1182 1438
subst 1435 1286 0 1327 1439
refl 1432
law 1441
subst 1434 1431 0 1440 1442
+ 1 1414
= 1415 1444
+ 356 1431
refl 1446
law 1447
subst 1445 356 0 1182 1448
subst 1416 1432 1428 1443 1449
subst 1416 1428 0 1430 1450
subst 1416 0 1414 1427 1451
subst 1410 0 1 1413 1452
subst 1405 0 5 1408 1453
intro 1454
mp 206 1160 1160
intro 1456
intro 1457
mp 1113 1160 1458
intro 1459
dne 1460
mp 206 1455 1461
intro 1462
mp 309 1160 1160
intro 1464
intro 1465
mp 1113 1160 1466
intro 1467
dne 1468
mp 309 1463 1469
intro 1470
mp 1114 1471 1160
intro 1472
mp 1122 1401 1473
intro 1474
intro 1475
intro 1476
gen 1477
gen 1478
gen 1479
gen 1480
mp 1131 1357 1481
intro 1482
imp 925 89
= 377 1111
* 377 1
= 1486 478
imp 1487 89
all 1488
imp 1489 89
spec 1102 1 1160
spec 1101 5 1491
* 1089 127
= 1493 377
spec 1488 127 1160
* 377 142
= 1496 1
= 1 478
refl 377
law 1499
subst 1498 377 1111 1160 1500
* 1 127
* 1 1502
= 1 1404
= 1404 1
* 1 342
* 5 751
= 1507 59
* 1 142
= 753 1509
spec 66 127 1160
spec 1510 1 1511
refl 1506
law 1513
subst 1508 342 1502 1512 1514
* 1502 1
* 5 142
* 1517 1
* 5 753
= 1518 1519
spec 86 1 1160
spec 85 127 1521
spec 1520 1 1522
* 342 1
* 751 5
= 1525 64
refl 1524
law 1527
subst 1526 342 1502 1512 1528
= 1 1525
* 751 1
* 142 59
= 1531 1532
* 718 1
* 717 59
= 1534 1535
all 1536
spec 86 127 1160
spec 1537 1 1538
spec 1533 1 1539
subst 1530 1524 1111 1540 1528
subst 1505 1524 1516 1529 1541
subst 1505 1516 1506 1523 1542
subst 1505 1506 1503 1515 1543
refl 1111
law 1545
subst 1504 1111 1503 1544 1546
* 5 59
= 1486 1548
spec 85 1 1521
spec 1549 127 1550
subst 1497 1503 1111 1547 1551
subst 1497 1111 377 1501 1552
mp 1494 1495 1553
intro 1554
mp 1490 1492 1555
imp 623 310
imp 1557 89
spec 1361 1 1160
= 717 1
+ 1 377
= 377 1561
= 1 142
refl 127
law 1564
subst 1563 127 0 1160 1565
+ 0 377
= 1 1567
refl 1282
law 1569
subst 1568 1282 1089 1331 1570
subst 1562 0 127 1566 1571
subst 1560 1089 1105 1572 1160
mp 1106 1559 1573
intro 1574
dne 1575
intro 1576
= 478 208
imp 1578 89
all 1579
= 377 0
imp 1581 89
spec 213 377 1160
spec 1092 5 1160
mp 310 1584 1160
mp 1582 1583 1585
= 717 377
* 717 208
* 377 208
= 1588 1589
* 998 208
* 478 208
= 1591 1592
= 998 478
imp 1593 1594
* 1382 208
= 1596 236
= 1382 5
imp 1597 1598
all 1599
spec 244 717 1160
spec 1600 377 1601
spec 1595 1 1602
* 998 1
= 1604 1096
* 127 127
* 998 1606
= 1607 1
* 377 478
* 142 142
= 1610 1
* 69 69
* 820 820
= 1613 1
* 5 478
* 5 1615
* 478 1606
= 1 1617
* 17 70
= 1096 1619
* 163 1
* 127 59
= 1621 1622
all 1623
spec 86 5 1160
spec 1624 5 1625
spec 1620 478 1626
refl 1609
law 1628
subst 1618 1609 1616 1627 1629
* 5 17
* 1631 1631
* 1022 1022
= 1633 1
* 17 1631
* 5 1635
* 127 1022
* 17 1637
= 1638 70
= 1637 1
* 1631 17
* 1022 1
* 17 342
= 1642 1643
spec 1624 17 1625
spec 1644 17 1645
* 69 17
* 820 127
= 1648 1502
= 342 1502
spec 66 17 1160
spec 1650 5 1651
refl 1647
law 1653
subst 1649 69 1631 1652 1654
= 1 1648
* 127 70
= 975 1657
all 1533
spec 86 17 1160
spec 1659 5 1660
spec 1658 17 1661
subst 1656 1647 1635 1662 1654
subst 1640 1647 1641 1655 1663
subst 1640 1641 1615 1646 1664
refl 1636
law 1666
subst 1639 1635 1615 1665 1667
spec 1644 1631 1645
subst 1634 1636 1616 1668 1669
* 1631 69
* 1022 820
= 1672 1642
refl 1671
law 1674
subst 1673 69 1631 1652 1675
* 1 820
= 1613 1677
refl 1612
law 1679
subst 1678 69 1631 1652 1680
subst 1614 1671 1632 1676 1681
subst 1614 1632 1616 1670 1682
subst 1614 1616 1609 1630 1683
= 1089 1613
= 1 820
refl 69
law 1687
subst 1686 69 127 1160 1688
subst 1563 127 69 1689 1565
subst 1685 69 127 1690 1680
subst 1611 1612 1609 1684 1691
= 1 1610
* 717 478
refl 1606
law 1695
subst 1693 1606 1694 1160 1696
subst 1608 1606 1609 1692 1697
subst 1605 478 208 1160 1698
mp 1590 1603 1699
mp 1587 1160 1700
intro 1701
gen 1702
mp 1580 1586 1703
intro 1704
dne 1705
mp 1242 1577 1706
mp 1558 1160 1707
intro 1708
gen 1709
mp 274 1556 1710
intro 1711
dne 1712
intro 1713
= 478 1
* 1 377
+ 478 1716
= 478 1717
refl 17
law 1719
subst 624 17 0 1160 1720
= 1 1338
subst 1722 1280 377 1348 1346
subst 1718 0 17 1721 1723
subst 1715 1110 1111 1160 1724
mp 1485 1714 1725
intro 1726
= 0 820
= 246 872
imp 1729 89
all 1730
imp 1731 89
imp 254 1172
spec 204 0 1160
spec 1733 820 1734
= 246 717
imp 1736 89
all 1737
imp 1738 89
= 246 718
imp 1740 89
all 1741
imp 1742 89
imp 254 1743
imp 1739 1744
spec 261 127 1160
spec 1745 17 1746
= 0 127
imp 1748 89
= 2 142
imp 1750 89
all 1751
imp 1752 89
spec 1174 127 1175
spec 112 127 1160
mp 1753 1754 1755
subst 206 0 127 1160 1190
mp 925 1160 1757
intro 1758
mp 1749 1756 1759
mp 931 1747 1760
= 0 17
imp 1762 89
= 2 127
imp 1764 89
all 1765
imp 1766 89
spec 1174 17 1175
spec 112 17 1160
mp 1767 1768 1769
subst 206 0 17 1160 1190
mp 623 1160 1771
intro 1772
mp 1763 1770 1773
mp 629 1761 1774
mp 1732 1735 1775
= 1 872
refl 820
law 1778
subst 1777 820 0 1160 1779
mp 1728 1776 1780
intro 1781
dne 1782
mp 623 1727 1783
mp 1114 1160 1784
intro 1785
= 1110 0
= 1109 0
+ 17 356
= 127 1789
spec 1107 0 1160
+ 1 356
= 0 1792
+ 0 356
= 1 1794
= 1794 1
= 1794 2
refl 1794
law 1798
subst 1797 356 0 1182 1799
subst 1796 1428 0 1430 1800
subst 1795 1794 0 1801 1799
subst 1793 0 17 1721 1802
subst 1330 0 1789 1803 1160
mp 1790 1791 1804
intro 1805
dne 1806
intro 1807
= 0 1109
= 246 1402
imp 1810 89
all 1811
imp 1812 89
spec 1733 1109 1734
= 246 377
imp 1815 89
all 1816
imp 1817 89
= 246 751
imp 1819 89
all 1820
imp 1821 89
imp 254 1822
imp 931 1823
spec 261 17 1160
spec 1824 1089 1825
mp 629 1826 1774
spec 261 1 1160
spec 260 1 1828
mp 206 1160 1191
intro 1830
mp 1172 1178 1831
mp 254 1829 1832
mp 254 1833 1832
mp 1818 1827 1834
mp 1813 1814 1835
= 1 1402
refl 1109
law 1838
subst 1837 1109 0 1160 1839
mp 1809 1836 1840
intro 1841
dne 1842
mp 623 1808 1843
intro 1844
= 2 1402
imp 1846 89
all 1847
imp 1848 89
+ 1402 1
= 1850 0
imp 1851 89
all 1852
imp 1853 89
* 142 478
+ 1855 1
= 1856 5
imp 1857 89
all 1858
imp 1859 89
= 8 1855
imp 1861 89
all 1862
imp 1863 89
= 1402 1
imp 1864 1865
imp 1860 1866
spec 229 1109 1160
spec 1867 0 1868
+ 478 1402
+ 1870 1
= 1871 0
imp 1872 89
all 1873
imp 1874 89
= 1850 1870
imp 1876 89
all 1877
imp 1878 89
+ 1606 1855
= 1856 1880
imp 1881 89
all 1882
imp 1883 89
+ 1880 1
= 1885 5
imp 1886 89
all 1887
imp 1888 89
imp 1889 1860
imp 1884 1890
* 717 1606
+ 1892 1
= 1893 17
imp 1894 89
all 1895
imp 1896 89
= 1893 5
imp 1898 89
all 1899
imp 1900 89
imp 123 1901
imp 1897 1902
all 1903
spec 140 1109 1160
spec 1904 1110 1905
spec 1891 0 1906
+ 1109 377
= 1908 1110
spec 1877 377 1160
+ 1402 478
= 1911 1
* 1 17
* 1 1913
+ 1914 377
= 1 1870
= 1870 1
+ 377 1914
+ 1 478
= 479 1919
spec 15 377 1160
spec 1920 1914 1921
= 1870 479
* 1 70
* 5 163
= 1925 59
spec 1650 1 1651
refl 1924
law 1928
subst 1926 70 1913 1927 1929
* 1913 1
* 5 127
* 1932 1
* 5 342
= 1933 1934
spec 85 17 1521
spec 1935 1 1936
* 70 1
* 163 5
= 1939 64
refl 1938
law 1941
subst 1940 70 1913 1927 1942
= 1 1939
spec 1659 1 1660
spec 1623 1 1945
subst 1944 1938 1109 1946 1942
subst 1865 1938 1931 1943 1947
subst 1865 1931 1924 1937 1948
subst 1865 1924 1914 1930 1949
refl 1110
law 1951
subst 1923 1109 1914 1950 1952
subst 1917 1918 1915 1922 1953
subst 1916 1110 1915 1954 1952
= 1911 1919
refl 1908
law 1957
subst 1956 1109 1914 1950 1958
subst 1912 1915 1110 1955 1959
mp 1909 1910 1960
intro 1961
mp 1879 1907 1962
imp 1917 1889
spec 125 1110 1160
spec 1964 0 1965
mp 1787 1966 1160
mp 1875 1963 1967
mp 1854 1869 1968
spec 112 1109 1160
mp 1849 1969 1970
mp 1788 1845 1971
intro 1972
= 1716 0
subst 1974 0 127 1566 1344
subst 1917 1111 0 1975 1160
mp 1787 1973 1976
mp 1114 1160 1977
intro 1978
mp 1484 1786 1979
intro 1980
dne 1981
mp 1114 1160 1982
intro 1983
spec 1094 5 1160
= 1255 0
subst 1986 0 1 1413 1426
subst 1917 1111 0 1987 1160
= 478 1363
+ 478 1414
= 1 1990
+ 377 1431
= 1990 1
= 1990 479
refl 1992
law 1995
subst 1994 1431 0 1440 1996
subst 1993 1340 377 1342 1997
subst 1991 1992 377 1998 1996
subst 1989 0 1 1413 1999
subst 1715 1110 0 1988 2000
mp 1581 1985 2001
mp 309 1160 2002
mp 206 2003 1160
intro 2004
mp 1114 1160 2005
intro 2006
mp 207 1984 2007
intro 2008
dne 2009
intro 2010
intro 2011
intro 2012
gen 2013
gen 2014
gen 2015
gen 2016
mp 1121 1483 2017
intro 2018
imp 329 1102
all 2020
all 2021
= 7 6
imp 2023 89
all 2024
imp 2025 89
= 7 183
imp 2027 89
all 2028
imp 2029 89
imp 2030 1102
spec 2021 208 1160
spec 2031 1 2032
spec 107 208 1160
mp 2026 2033 2034
gen 2035
intro 2036
all 2031
imp 2021 2038
all 2039
= 7 0
imp 2041 89
all 2042
imp 2043 89
imp 2044 1102
all 2045
ind 2021
spec 196 1 1160
imp 112 201
imp 1208 2049
= 488 17
imp 2051 89
all 2052
imp 2053 89
imp 123 1220
imp 2054 2055
all 2056
spec 140 208 1160
spec 2057 0 2058
spec 2050 1 2059
mp 2044 2060 1160
mp 112 2061 1177
mp 195 2048 2062
intro 2063
dne 2064
intro 2065
gen 2066
mp 2046 2047 2067
imp 284 519
imp 2069 89
imp 2070 89
all 2071
spec 555 5 1160
mp 431 2073 1160
= 70 127
imp 2075 89
all 2076
imp 2077 89
= 720 142
imp 2079 89
all 2080
imp 2081 89
= 1604 5
imp 2083 89
all 2084
imp 2085 89
= 59 161
imp 2087 89
all 2088
imp 2089 89
* 872 1
= 2091 751
imp 2092 89
all 2093
imp 2094 89
imp 350 2095
* 1310 1
= 2097 718
imp 2098 89
all 2099
imp 2100 89
imp 308 2101
all 2102
spec 982 17 1160
spec 2103 5 2104
spec 2096 1 2105
* 1606 1
= 2107 377
imp 2108 89
all 2109
imp 2110 89
imp 2111 350
= 184 717
imp 2113 89
all 2114
imp 2115 89
= 7 998
imp 2117 89
all 2118
imp 2119 89
imp 2120 1102
spec 2121 5 1160
= 7 872
imp 2123 89
all 2124
imp 2125 89
* 51 5
spec 56 5 1160
= 25 17
imp 2129 89
all 2130
imp 2131 89
= 267 127
imp 2133 89
all 2134
imp 2135 89
= 267 142
imp 2137 89
all 2138
imp 2139 89
* 51 127
s 2141
+ 2142 1
= 2143 751
imp 2144 89
all 2145
imp 2146 89
imp 136 2147
imp 629 2148
imp 2140 2149
= 267 717
imp 2151 89
all 2152
imp 2153 89
* 51 17
s 2155
+ 2156 1
= 2157 718
imp 2158 89
all 2159
imp 2160 89
imp 123 2161
imp 250 2162
imp 2154 2163
all 2164
= 2157 163
imp 2166 89
all 2167
imp 2168 89
imp 123 2169
imp 250 2170
imp 2136 2171
all 2172
all 2173
spec 463 51 1160
spec 2174 17 2175
spec 2165 5 2176
spec 2150 5 2177
imp 277 624
imp 668 2179
all 2180
imp 2181 89
imp 2136 2182
mp 2136 1160 1160
intro 2184
intro 2185
mp 2183 1160 2186
intro 2187
dne 2188
mp 2136 2178 2189
= 0 5
imp 2191 89
= 2 17
imp 2193 89
all 2194
imp 2195 89
spec 1174 5 1175
spec 112 5 1160
mp 2196 2197 2198
= 142 0
= 820 1
= 342 1288
refl 1286
law 2203
subst 2202 0 5 1408 2204
subst 2201 1286 0 1327 2205
subst 1686 69 142 1160 1688
subst 1560 69 0 2206 2207
mp 2200 1160 2208
intro 2209
subst 206 0 5 1160 1190
mp 309 2210 2211
intro 2212
mp 2192 2199 2213
mp 250 2190 2214
spec 107 5 1160
mp 2132 2215 2216
subst 2126 2127 5 2128 2217
subst 1220 69 142 1160 2218
mp 2116 2122 2219
spec 2112 1 2220
* 1606 478
* 2222 1
* 1606 377
= 2223 2224
imp 2225 89
all 2226
imp 2227 89
= 478 0
imp 2229 89
= 1606 0
imp 2231 89
* 1610 1606
* 2233 1
* 1610 5
= 2234 2235
imp 2236 89
all 2237
imp 2238 89
= 2107 5
imp 2240 89
all 2241
imp 2242 89
imp 2239 2243
imp 2232 2244
= 1610 0
imp 2246 89
* 717 717
* 2248 17
* 2249 1
* 2248 5
= 2250 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 308
imp 2247 2256
all 2257
spec 988 478 1160
spec 2258 377 2259
spec 2245 1089 2260
spec 1092 17 1160
spec 1733 17 1734
= 246 51
imp 2264 89
all 2265
imp 2266 89
imp 254 254
imp 2267 2268
spec 1225 51 1226
spec 2269 17 2270
+ 51 0
= 2272 51
spec 2265 0 1160
add0 51
law 2275
mp 2273 2274 2276
intro 2277
mp 2267 2271 2278
= 246 266
imp 2280 89
all 2281
imp 2282 89
imp 271 254
imp 2283 2284
spec 1225 266 1226
spec 2285 17 2286
spec 117 51 1160
mp 2283 2287 2288
mp 2136 2289 2189
mp 629 2279 2290
mp 629 2263 2291
mp 1762 2292 1721
intro 2293
mp 984 2262 2294
mp 2230 2261 2295
= 2234 5
imp 2297 89
all 2298
imp 2299 89
* 478 1089
* 70 70
* 163 163
= 2303 1
* 1 478
* 1 2305
= 1 2224
= 2224 1
* 17 1914
* 5 1932
* 127 2310
= 2311 1
* 17 1913
* 1 2313
* 127 1932
* 5 2315
= 2316 59
= 2315 1
* 1913 17
spec 1935 17 1936
* 70 17
* 163 127
= 2322 1502
refl 2321
law 2324
subst 2323 70 1913 1927 2325
= 1 2322
spec 1623 17 1945
subst 2327 2321 2313 2328 2325
subst 2318 2321 2319 2326 2329
subst 2318 2319 2305 2320 2330
refl 2314
law 2332
subst 2317 2313 2305 2331 2333
* 1913 1913
spec 1935 1913 1936
* 70 1913
* 163 1932
* 1 1932
= 2338 2339
refl 2337
law 2341
subst 2340 70 1913 1927 2342
= 1 2338
spec 1623 1913 1945
subst 2344 2337 2309 2345 2342
subst 2312 2337 2335 2343 2346
subst 2312 2335 2314 2336 2347
subst 2312 2314 2306 2334 2348
* 17 1109
* 127 1402
= 2351 342
refl 2350
law 2353
subst 2352 1109 1914 1950 2354
* 127 342
= 2107 2356
spec 1659 17 1660
spec 2357 1089 2358
subst 2308 2350 2309 2355 2359
subst 2308 2309 2306 2349 2360
refl 2301
law 2362
subst 2307 2301 2306 2361 2363
* 1932 1932
= 2365 1
subst 2366 2314 2306 2334 2336
* 1913 70
* 1932 163
= 2369 1933
refl 2368
law 2371
subst 2370 70 1913 1927 2372
* 1 163
= 2303 2374
refl 2302
law 2376
subst 2375 70 1913 1927 2377
subst 2304 2368 2335 2373 2378
subst 2304 2335 2306 2367 2379
subst 2304 2306 2301 2364 2380
= 1089 2303
= 1 163
refl 70
law 2384
subst 2383 70 127 1160 2385
subst 1563 127 70 2386 1565
subst 2382 70 127 2387 2377
subst 1611 2302 2301 2381 2388
= 59 2248
imp 2390 89
all 2391
imp 2392 89
* 478 377
= 2248 1
= 1 2222
= 2222 1
* 5 1631
* 17 2398
* 17 1022
* 127 2400
= 2401 1
* 69 1631
* 820 1022
* 1 1022
= 2404 2405
refl 2403
law 2407
subst 2406 69 1631 1652 2408
= 1 2404
spec 1658 1631 1661
subst 2410 2403 2399 2411 2408
subst 2402 2403 1632 2409 2412
subst 2402 1632 1636 1669 2413
subst 2402 1636 1616 1668 2414
* 17 377
* 17 2416
* 127 478
* 127 2418
= 2419 342
= 2418 1
* 5 69
* 17 820
= 2423 70
refl 2422
law 2425
subst 2424 69 1631 1652 2426
* 1631 5
spec 1644 5 1645
* 69 5
* 820 17
= 2431 1913
refl 2430
law 2433
subst 2432 69 1631 1652 2434
= 1 2431
spec 1658 5 1661
subst 2436 2430 2416 2437 2434
subst 2421 2430 2428 2435 2438
subst 2421 2428 2422 2429 2439
subst 2421 2422 2398 2427 2440
refl 2417
law 2442
subst 2420 2416 2398 2441 2443
spec 2357 377 2358
subst 2397 2417 2399 2444 2445
subst 2397 2399 1616 2415 2446
refl 2394
law 2448
subst 2396 2394 1616 2447 2449
subst 1614 1616 2394 2450 1683
= 1 717
refl 142
law 2453
subst 2452 142 69 2207 2454
subst 1685 69 142 2455 1680
subst 2395 1612 2394 2451 2456
subst 2393 1610 2394 2457 1160
subst 2300 1606 2301 2389 2458
mp 2228 2296 2459
mp 1100 2221 2460
mp 308 2106 2461
subst 2090 69 142 1160 2462
subst 2086 70 127 1160 2463
mp 2082 1160 2464
intro 2465
gen 2466
mp 2077 1160 2467
intro 2468
dne 2469
intro 2470
= 70 1606
imp 2472 89
all 2473
imp 2474 89
imp 2078 89
imp 2475 2078
imp 2078 2475
imp 2478 89
imp 2477 2479
imp 518 1077
all 2481
imp 791 276
imp 275 2483
all 2484
= 59 1610
imp 2486 89
all 2487
imp 2488 89
imp 2489 668
imp 668 2489
imp 2491 89
imp 2490 2492
imp 2493 89
imp 2485 2494
imp 1002 276
imp 275 2496
all 2497
= 59 1310
imp 2499 89
all 2500
imp 2501 89
imp 2502 275
imp 275 2502
imp 2504 89
imp 2503 2505
imp 2506 89
imp 2498 2507
all 2508
spec 1087 17 1160
spec 2509 17 2510
spec 2495 5 2511
mp 2181 1160 1160
intro 2513
intro 2514
mp 2183 1160 2515
intro 2516
dne 2517
spec 2180 1 2518
mp 518 2519 1160
mp 277 2520 1160
subst 791 1 17 2521 1160
mp 997 1160 2522
intro 2523
dne 2524
intro 2525
intro 2526
gen 2527
mp 2482 2512 2528
mp 2477 1160 1160
intro 2530
intro 2531
mp 2480 2529 2532
intro 2533
dne 2534
mp 2475 2535 1160
mp 2078 1160 2536
intro 2537
mp 2078 1160 1160
intro 2539
mp 2476 2538 2540
intro 2541
dne 2542
intro 2543
* 1610 1
= 2545 1606
imp 2546 89
all 2547
imp 2548 89
= 70 1610
imp 2550 89
all 2551
imp 2552 89
= 342 2248
imp 2554 89
all 2555
imp 2556 89
* 2248 1
= 2558 5
imp 2559 89
all 2560
imp 2561 89
imp 2562 350
imp 2557 2563
= 753 17
imp 2565 89
all 2566
imp 2567 89
= 753 5
imp 2569 89
all 2570
imp 2571 89
imp 308 2572
imp 2568 2573
all 2574
spec 354 5 1160
spec 2575 1606 2576
spec 2564 478 2577
= 70 142
imp 2579 89
all 2580
imp 2581 89
= 342 718
imp 2583 89
all 2584
imp 2585 89
imp 993 2586
= 753 69
imp 2588 89
all 2589
imp 2590 89
imp 2568 2591
all 2592
spec 563 5 1160
spec 2593 127 2594
spec 2587 127 2595
mp 2582 2596 1160
mp 2553 2578 2597
mp 2549 2598 1160
mp 2475 2544 2599
mp 2078 2471 2600
mp 778 1160 2601
intro 2602
gen 2603
mp 517 1160 2604
intro 2605
dne 2606
intro 2607
mp 518 1160 1160
intro 2609
intro 2610
mp 2069 1160 2611
intro 2612
dne 2613
mp 518 2608 2614
intro 2615
mp 284 1160 1160
intro 2617
intro 2618
mp 2069 1160 2619
intro 2620
dne 2621
mp 284 2616 2622
intro 2623
mp 2070 2624 1160
mp 346 1160 2625
intro 2626
gen 2627
mp 2072 2074 2628
intro 2629
dne 2630
mp 308 1160 2631
intro 2632
subst 523 5 51 1160 1407
spec 97 1 1160
subst 275 51 5 2634 2635
mp 308 1160 2636
intro 2637
mp 431 2633 2638
intro 2639
dne 2640
mp 308 1160 2641
intro 2642
= 48 377
imp 2644 89
all 2645
imp 2646 89
* 5 0
= 2648 1
spec 306 0 1160
= 1286 1
spec 1094 1 1160
mp 1090 2652 1160
subst 278 1 0 2653 1412
mul0 5
law 2655
subst 2651 0 1 2654 2656
mp 2649 2650 2657
intro 2658
intro 2659
spec 303 1089 1160
mp 2647 2661 1160
mp 1090 2660 2662
intro 2663
= 59 478
imp 2665 89
all 2666
imp 2667 89
= 1089 356
subst 2669 0 5 1408 1184
subst 1715 356 0 1182 2670
subst 2668 377 0 2671 1160
mp 2647 2664 2672
mp 308 1160 2673
intro 2674
mp 310 2643 2675
intro 2676
dne 2677
intro 2678
gen 2679
intro 2680
imp 819 1102
spec 2682 1 1160
= 184 127
imp 2684 89
all 2685
imp 2686 89
imp 136 201
imp 2687 2688
spec 2057 5 2058
spec 2689 17 2690
mp 329 2691 1160
= 184 406
imp 2693 89
all 2694
imp 2695 89
= 488 6
imp 2697 89
all 2698
imp 2699 89
imp 2700 136
spec 264 5 1160
spec 2701 17 2702
mp 2696 2703 1160
mp 965 2692 2704
mp 608 2683 2705
intro 2706
gen 2707
mp 2021 2681 2708
intro 2709
gen 2710
intro 2711
gen 2712
mp 2040 2068 2713
mp 2022 2037 2714
mp 1103 2019 2715
intro 2716
spec 1092 1 1160
mp 207 2718 1160
mp 1090 2719 1160
intro 2720
dne 2721
mp 206 1160 2722
intro 2723
mp 207 2724 1457
intro 2725
dne 2726
intro 2727
gen 2728
mp 1095 2717 2729
intro 2730
= 0 1089
spec 1733 1089 1734
mp 1818 2733 1834
= 1 377
refl 1089
law 2736
subst 2735 1089 0 1160 2737
mp 2732 2734 2738
intro 2739
intro 2740
gen 2741
mp 1093 2731 2742
intro 2743
imp 1026 275
imp 275 1026
imp 2746 89
imp 2745 2747
* 127 142
= 59 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 518
imp 518 2753
imp 2755 89
imp 2754 2756
imp 2757 89
imp 2485 2758
imp 2090 668
imp 668 2090
imp 2761 89
imp 2760 2762
imp 2763 89
imp 1063 2764
all 2765
spec 1075 5 1160
spec 2766 17 2767
spec 2759 1 2768
mp 1079 2769 1160
mp 2745 1160 1160
intro 2771
intro 2772
mp 2748 2770 2773
intro 2774
dne 2775
subst 308 69 1631 1652 1160
mp 1026 2776 2777
intro 2778
mp 1080 1160 2779
subst 1686 69 1631 1652 1688
= 70 163
imp 2782 89
all 2783
imp 2784 89
imp 2078 2785
spec 563 1 1160
spec 562 5 2787
spec 2786 17 2788
mp 275 2789 1160
subst 308 1631 69 2781 2790
intro 2791
mp 1081 2780 2792
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
mp 1088 2744 2798
intro 2799
* 17 51
spec 53 17 1160
= 59 163
imp 2803 89
all 2804
imp 2805 89
imp 518 1048
imp 275 2807
all 2808
imp 2809 89
imp 1044 2810
imp 2811 89
imp 2812 89
imp 97 2813
imp 2814 89
= 55 127
imp 2816 89
all 2817
imp 2818 89
imp 668 1048
imp 518 2820
all 2821
imp 2822 89
imp 2819 2823
imp 2824 89
imp 2825 89
imp 1044 2826
imp 2827 89
= 59 872
imp 2829 89
all 2830
imp 2831 89
* 142 51
= 59 2833
imp 2834 89
all 2835
imp 2836 89
imp 2832 2837
imp 2090 2838
imp 2828 2839
= 55 142
imp 2841 89
all 2842
imp 2843 89
imp 791 1048
imp 668 2845
all 2846
imp 2847 89
imp 2844 2848
imp 2849 89
imp 2850 89
imp 2819 2851
imp 2852 89
= 59 2801
imp 2854 89
all 2855
imp 2856 89
imp 1021 2857
imp 1026 2858
imp 2853 2859
all 2860
imp 1002 668
imp 791 2862
all 2863
imp 2864 89
imp 993 2865
imp 2866 89
imp 2867 89
imp 997 2868
imp 2869 89
imp 1016 1026
imp 1021 2871
imp 2870 2872
all 2873
all 2874
spec 1033 1 1160
spec 1032 5 2876
spec 2875 51 2877
spec 2861 17 2878
spec 2840 1 2879
spec 1059 1 1160
spec 1058 5 2881
mp 1063 2882 1160
mp 2815 2880 2883
= 1913 70
spec 2804 17 1160
subst 2383 70 1913 1927 2385
mp 2885 2886 2887
intro 2888
mp 2806 2884 2889
mp 1067 2890 1160
subst 308 2801 17 2802 2891
intro 2892
mp 1068 1160 2893
= 70 751
imp 2895 89
all 2896
imp 2897 89
imp 2582 2898
spec 562 17 2787
spec 2899 5 2900
mp 518 2901 1160
intro 2902
mp 1069 2894 2903
intro 2904
intro 2905
gen 2906
gen 2907
gen 2908
mp 1076 2800 2909
intro 2910
spec 97 5 1160
mp 1044 1160 2912
mp 97 1160 2635
spec 1036 1 1160
spec 1035 51 2915
imp 668 1061
spec 2917 1 1160
mp 518 2918 1160
mp 275 2919 1160
mp 276 2916 2920
intro 2921
intro 2922
gen 2923
mp 1051 2914 2924
intro 2925
mp 1054 2913 2926
intro 2927
intro 2928
gen 2929
gen 2930
mp 1060 2911 2931
intro 2932
spec 92 5 1160
subst 350 5 1 1160 2934
intro 2935
gen 2936
gen 2937
mp 1037 2933 2938
intro 2939
* 127 998
= 59 2941
imp 2942 89
all 2943
imp 2944 89
* 127 717
= 59 2946
imp 2947 89
all 2948
imp 2949 89
* 142 1382
= 59 2951
imp 2952 89
all 2953
imp 2954 89
* 142 998
= 59 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 275
imp 2955 2961
all 2962
imp 2963 89
imp 2950 2964
imp 2965 89
imp 2966 89
imp 2945 2967
imp 2968 89
imp 2969 89
all 2970
v n8
* 717 2972
= 59 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 669
all 2978
imp 2979 89
imp 275 2980
imp 2981 89
imp 2982 89
imp 2955 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
spec 973 1517 1160
spec 2988 1932 2989
= 70 2749
imp 2991 89
all 2992
imp 2993 89
= 342 2946
imp 2995 89
all 2996
imp 2997 89
= 342 2941
imp 2999 89
all 3000
imp 3001 89
mp 2966 1160 1160
intro 3003
intro 3004
mp 2968 1160 3005
intro 3006
dne 3007
mp 2963 1160 1160
intro 3009
intro 3010
mp 2965 3008 3011
intro 3012
dne 3013
spec 2962 17 3014
= 1012 1012
spec 3000 717 1160
refl 1012
law 3018
mp 3016 3017 3019
intro 3020
mp 3002 3015 3021
= 1017 1017
spec 2996 142 1160
refl 1017
law 3025
mp 3023 3024 3026
intro 3027
mp 2998 3022 3028
* 142 717
= 342 3030
imp 3031 89
all 3032
imp 3033 89
= 70 3030
imp 3035 89
all 3036
imp 3037 89
imp 350 2572
imp 778 3039
= 720 17
imp 3041 89
all 3042
imp 3043 89
= 720 5
imp 3045 89
all 3046
imp 3047 89
imp 308 3048
imp 3044 3049
all 3050
spec 354 17 1160
spec 3051 5 3052
spec 3040 2749 3053
= 342 2956
imp 3055 89
all 3056
imp 3057 89
= 342 2951
imp 3059 89
all 3060
imp 3061 89
* 717 1382
= 59 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 518
imp 2977 3068
= 70 2956
imp 3070 89
all 3071
imp 3072 89
all 3069
imp 3074 89
imp 3073 3075
= 70 2951
imp 3077 89
all 3078
imp 3079 89
imp 3076 89
imp 3081 89
imp 3080 3082
mp 3081 1160 1160
intro 3084
intro 3085
mp 3083 1160 3086
intro 3087
dne 3088
mp 3074 1160 1160
intro 3090
intro 3091
mp 3076 3089 3092
intro 3093
dne 3094
spec 3069 17 3095
mp 3062 3096 1160
mp 3058 3097 1160
mp 346 3054 3098
* 717 998
= 59 3100
imp 3101 89
all 3102
imp 3103 89
* 1380 1
* 998 5
= 3105 3106
imp 3107 89
all 3108
imp 3109 89
imp 308 3110
all 3111
spec 982 127 1160
spec 3112 1 3113
spec 2102 142 3114
= 59 1382
imp 3116 89
all 3117
imp 3118 89
= 59 2972
imp 3120 89
all 3121
imp 3122 89
imp 3119 1002
imp 3123 3124
= 720 998
imp 3126 89
all 3127
imp 3128 89
all 3125
imp 3130 89
imp 3129 3131
= 720 1382
imp 3133 89
all 3134
imp 3135 89
imp 3132 89
imp 3137 89
imp 3136 3138
mp 3137 1160 1160
intro 3140
intro 3141
mp 3139 1160 3142
intro 3143
dne 3144
mp 3130 1160 1160
intro 3146
intro 3147
mp 3132 3145 3148
intro 3149
dne 3150
spec 3125 1 3151
= 1531 2951
imp 3153 89
all 3154
imp 3155 89
imp 2200 89
imp 2101 308
imp 3157 3158
= 717 0
imp 3160 89
imp 3110 308
imp 3161 3162
all 3163
spec 988 127 1160
spec 3164 1 3165
spec 3159 998 3166
mp 1484 3167 1160
= 1 751
refl 342
law 3170
subst 3169 342 5 1160 3171
mp 3080 1160 1160
intro 3173
intro 3174
mp 3083 1160 3175
intro 3176
dne 3177
subst 2977 5 342 3172 3178
mp 3156 3168 3179
mp 3119 3152 3180
= 1531 2956
imp 3182 89
all 3183
imp 3184 89
spec 3159 717 3166
mp 1484 3186 1160
mp 3073 1160 1160
intro 3188
intro 3189
mp 3076 3089 3190
intro 3191
dne 3192
subst 3067 5 342 3172 3193
mp 3185 3187 3194
mp 1002 3181 3195
mp 791 3115 3196
subst 3104 342 5 1160 3197
mp 3038 3099 3198
mp 3034 1160 3199
intro 3200
gen 3201
mp 349 3029 3202
intro 3203
dne 3204
mp 2994 1160 3205
intro 3206
gen 3207
mp 2971 2990 3208
intro 3209
dne 3210
mp 1026 1160 3211
intro 3212
= 1 1022
= 1502 0
spec 49 17 1160
subst 3215 0 5 1408 3216
refl 1631
law 3218
subst 3214 1631 0 3217 3219
spec 102 1 1160
subst 308 0 1631 3220 3221
mp 1026 1160 3222
intro 3223
mp 310 3213 3224
intro 3225
dne 3226
intro 3227
intro 3228
intro 3229
gen 3230
gen 3231
gen 3232
gen 3233
gen 3234
mp 1034 2940 3235
intro 3236
spec 344 1 1160
= 142 208
imp 3239 89
all 3240
spec 213 127 1160
mp 1484 3242 1160
= 163 17
* 163 208
= 3245 235
* 161 208
* 127 208
= 3247 3248
= 161 127
imp 3249 3250
* 717 127
* 3252 208
= 3253 236
= 3252 5
imp 3254 3255
all 3256
spec 244 163 1160
spec 3257 17 3258
spec 3251 1 3259
* 161 1
= 3261 342
* 161 717
= 3263 1
* 872 5
* 1368 17
= 3266 1
* 1 717
= 720 3268
spec 66 142 1160
spec 3269 17 3270
subst 3267 161 1017 3271 1160
* 5 2749
= 1 3266
* 2749 5
* 3030 17
= 3276 1
* 127 1517
* 142 1012
= 3279 1
* 1932 142
* 1017 1
* 17 753
= 3282 3283
spec 1624 127 1625
spec 3284 142 3285
* 163 142
= 3263 3268
spec 1510 5 1511
refl 3287
law 3290
subst 3288 163 1932 3289 3291
= 1 3263
* 142 70
= 3261 3294
spec 1537 5 1538
spec 3295 142 3296
subst 3293 3287 3278 3297 3291
subst 3280 3287 3281 3292 3298
subst 3280 3281 3273 3286 3299
* 127 751
* 142 1310
= 3302 753
spec 3269 5 3270
refl 3301
law 3305
subst 3303 751 1517 3304 3306
* 3030 1
* 142 720
= 3308 3309
spec 1537 142 1538
spec 3310 5 3311
subst 3277 3301 3278 3307 3312
subst 3277 3278 3273 3300 3313
= 3266 1913
spec 3269 127 3270
refl 3265
law 3317
subst 3315 872 2749 3316 3318
subst 3267 3275 3273 3314 3319
subst 3274 3265 3273 3320 3318
subst 3264 3281 3273 3286 3292
subst 3264 3273 3265 3321 3322
subst 3264 3265 1017 3272 3323
subst 3262 142 208 1160 3324
mp 3246 3260 3325
mp 3244 1160 3326
intro 3327
gen 3328
mp 3241 3243 3329
intro 3330
dne 3331
mp 305 3238 3332
intro 3333
mp 346 1160 3334
intro 3335
gen 3336
mp 978 1160 3337
intro 3338
dne 3339
intro 3340
intro 3341
gen 3342
gen 3343
gen 3344
mp 989 3237 3345
intro 3346
= 2091 161
imp 3348 89
all 3349
imp 3350 89
spec 3349 1 1160
= 3265 1
* 142 163
= 3354 753
refl 1657
law 3356
subst 3355 70 5 1160 3357
= 1 3354
= 3354 1
* 127 1913
* 142 1932
= 3362 1
* 5 872
= 3364 59
spec 1510 17 1511
refl 1677
law 3367
subst 3365 820 1022 3366 3368
* 1502 17
spec 1520 17 1522
* 342 17
* 751 127
= 3373 1502
refl 3372
law 3375
subst 3374 342 1502 1512 3376
= 1 3373
spec 1533 17 1539
subst 3378 3372 3361 3379 3376
subst 3363 3372 3370 3377 3380
subst 3363 3370 1677 3371 3381
subst 3363 1677 2405 3369 3382
subst 3355 70 1913 1927 3357
subst 3360 3361 2405 3383 3384
subst 3359 1657 2405 3385 3357
= 3275 1
* 17 1502
= 3278 1
* 1913 127
spec 1935 127 1936
* 70 127
= 3287 1509
refl 3392
law 3394
subst 3393 70 1913 1927 3395
= 1 3287
spec 1623 127 1945
subst 3397 3392 3388 3398 3395
subst 3389 3392 3390 3396 3399
subst 3389 3390 2405 3391 3400
= 3301 342
refl 1643
law 3403
subst 3402 342 1502 1512 3404
* 2749 1
* 127 753
= 3406 3407
spec 1659 127 1660
spec 3408 1 3409
subst 3387 1643 3388 3405 3410
subst 3387 3388 2405 3401 3411
= 3265 64
refl 975
law 3414
subst 3413 820 1022 3366 3415
subst 3353 1642 2405 3412 3416
subst 3353 2405 1657 3386 3417
subst 3353 1657 163 3358 3418
mp 976 3352 3419
intro 3420
mp 3351 1160 3421
intro 3422
gen 3423
mp 307 1160 3424
intro 3425
dne 3426
intro 3427
gen 3428
gen 3429
gen 3430
mp 983 3347 3431
intro 3432
= 128 127
imp 3434 89
all 3435
imp 3436 89
imp 791 669
all 3438
imp 3439 89
imp 275 3440
imp 3441 89
imp 3442 89
imp 668 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3437 3448
= 25 142
imp 3450 89
all 3451
imp 3452 89
imp 3453 968
all 3454
spec 971 5 1160
spec 3455 5 3456
spec 3449 1 3457
mp 2132 3458 2216
gen 3459
gen 3460
mp 974 3433 3461
intro 3462
= 25 406
imp 3464 89
all 3465
imp 3466 89
imp 3467 968
all 3468
all 3469
imp 971 3470
all 3471
= 25 0
imp 3473 89
all 3474
imp 3475 89
imp 3476 968
all 3477
all 3478
ind 971
imp 518 570
all 3481
imp 3482 89
imp 92 3483
imp 3484 89
imp 3485 89
imp 275 3486
imp 3487 89
spec 966 1 1160
= 70 17
imp 3490 89
all 3491
imp 3492 89
imp 518 518
imp 275 3494
all 3495
imp 3496 89
imp 3493 3497
imp 3498 89
imp 3499 89
imp 308 3500
imp 3501 89
spec 568 5 1160
mp 3476 3503 1160
subst 523 5 0 3504 1407
spec 578 1 1160
subst 3502 0 5 3505 3506
mp 3488 3489 3507
intro 3508
intro 3509
gen 3510
gen 3511
mp 3479 3480 3512
imp 623 278
= 630 17
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 608 3519
imp 3520 89
imp 629 3521
imp 3522 89
imp 3514 3523
imp 3524 89
imp 3525 89
all 3526
spec 663 1 1160
spec 662 5 3528
imp 955 89
all 3530
imp 3531 89
imp 808 89
all 3533
= 8 142
imp 3535 89
all 3536
imp 3537 89
= 25 717
imp 3539 89
all 3540
imp 3541 89
imp 3542 968
= 25 998
imp 3544 89
all 3545
imp 3546 89
imp 3547 968
all 3548
spec 3549 1 1160
spec 3543 17 3550
= 7 446
imp 3552 89
all 3553
imp 3554 89
spec 264 1 1160
spec 263 127 3556
= 128 446
imp 3558 89
all 3559
imp 3560 89
= 143 5
imp 3562 89
all 3563
imp 3564 89
imp 3565 201
imp 935 3566
spec 2057 17 2058
spec 3567 406 3568
mp 3522 1160 1160
intro 3570
intro 3571
mp 3524 1160 3572
intro 3573
dne 3574
mp 629 3575 1774
mp 608 1160 1160
intro 3577
intro 3578
mp 3520 3576 3579
intro 3580
dne 3581
mp 608 3569 3582
mp 3561 3583 1160
mp 3555 3557 3584
mp 3538 3551 3585
imp 1002 792
all 3587
imp 3588 89
imp 668 3589
imp 3590 89
imp 3591 89
imp 791 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
spec 3595 1 1160
= 17 127
imp 2200 3599
+ 720 127
= 3601 142
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 871 3606
imp 3607 89
imp 1739 3608
imp 3609 89
imp 3600 3610
imp 3611 89
imp 1002 275
imp 668 3613
all 3614
imp 3615 89
imp 791 3616
imp 3617 89
imp 3618 89
imp 518 3619
imp 3620 89
imp 3621 3594
imp 3612 3622
= 5 142
imp 3160 3624
= 246 998
imp 3626 89
all 3627
imp 3628 89
= 184 998
imp 3630 89
all 3631
imp 3632 89
+ 1604 17
= 3634 717
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3633 3639
imp 3640 89
imp 3629 3641
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3119 275
imp 518 3646
all 3647
imp 3648 89
imp 1002 3649
imp 3650 89
imp 3651 89
imp 275 3652
imp 3653 89
imp 3119 3613
all 3655
imp 3656 89
imp 791 3657
imp 3658 89
imp 3659 89
imp 1002 3660
imp 3661 89
imp 3654 3662
imp 3645 3663
all 3664
= 998 0
imp 3666 926
= 246 1382
imp 3668 89
all 3669
imp 3670 89
= 184 1382
imp 3672 89
all 3673
imp 3674 89
* 1382 1
+ 3676 17
= 3677 127
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3671 3684
imp 3685 89
imp 3667 3686
imp 3687 89
imp 3123 275
imp 518 3689
all 3690
imp 3691 89
imp 3119 3692
imp 3693 89
imp 3694 89
imp 275 3695
imp 3696 89
imp 3123 678
all 3698
imp 3699 89
imp 518 3700
imp 3701 89
imp 3702 89
imp 3119 3703
imp 3704 89
imp 3697 3705
imp 3688 3706
all 3707
all 3708
spec 960 127 1160
spec 3709 17 3710
spec 3665 5 3711
spec 3623 1 3712
mp 947 3713 1160
mp 808 3714 1160
mp 955 3598 3715
intro 3716
mp 3597 1160 3717
intro 3718
gen 3719
mp 3534 3586 3720
intro 3721
dne 3722
mp 3532 1160 3723
intro 3724
gen 3725
mp 3527 3529 3726
intro 3727
dne 3728
mp 968 1160 3729
intro 3730
subst 3502 0 5 1408 3506
mp 3488 3489 3732
intro 3733
mp 968 1160 3734
intro 3735
mp 310 3731 3736
intro 3737
dne 3738
intro 3739
gen 3740
gen 3741
intro 3742
gen 3743
mp 3472 3513 3744
mp 972 3463 3745
intro 3746
imp 791 3613
all 3748
imp 3749 89
imp 791 3750
imp 3751 89
imp 3752 89
imp 668 3753
imp 3754 89
imp 3755 3594
imp 1002 669
all 3757
imp 3758 89
imp 275 3759
imp 3760 89
imp 3761 89
imp 791 3762
imp 3763 89
imp 518 3613
all 3765
imp 3766 89
imp 791 3767
imp 3768 89
imp 3769 89
imp 275 3770
imp 3771 89
imp 3764 3772
all 3773
spec 689 17 1160
spec 3774 127 3775
spec 3756 1 3776
+ 142 720
= 729 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
+ 142 3106
+ 717 1604
= 3786 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3621 3755
imp 3794 3795
* 1382 5
+ 717 3797
+ 127 3676
= 3798 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 791 3646
all 3807
imp 3808 89
imp 1002 3809
imp 3810 89
imp 3811 89
imp 668 3812
imp 3813 89
imp 3814 3654
imp 3806 3815
all 3816
* 2972 5
+ 142 3818
* 2972 1
+ 127 3820
= 3819 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 668 3689
all 3829
imp 3830 89
imp 3119 3831
imp 3832 89
imp 3833 89
imp 518 3834
imp 3835 89
imp 3836 3697
imp 3828 3837
all 3838
all 3839
spec 813 127 1160
spec 3840 5 3841
spec 3817 17 3842
spec 3796 1 3843
imp 2200 624
+ 720 5
= 3846 142
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 881 3851
imp 3852 89
imp 1739 3853
imp 3854 89
imp 3845 3855
imp 3856 89
+ 17 3106
= 3858 3787
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3857 3865
imp 309 1563
= 648 717
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 329 3872
imp 3873 89
imp 250 3874
imp 3875 89
imp 3867 3876
imp 3877 89
+ 998 342
= 705 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3878 3886
all 3887
spec 923 17 1160
spec 3888 127 3889
spec 3866 5 3890
mp 947 3891 1160
mp 3785 3844 3892
mp 808 3893 1160
mp 800 3777 3894
intro 3895
intro 3896
gen 3897
gen 3898
gen 3899
gen 3900
mp 961 3747 3901
intro 3902
imp 623 206
+ 163 1
= 3905 142
imp 3906 89
imp 819 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 629 3912
imp 3913 89
imp 3904 3914
imp 3915 89
imp 3916 89
all 3917
= 609 717
imp 3919 89
imp 608 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 250 3925
imp 3926 89
imp 838 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
spec 846 17 1160
spec 3932 5 3933
+ 717 753
= 752 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
spec 3940 1 1160
+ 5 70
+ 127 1286
= 3944 3945
spec 915 0 1160
= 705 1
+ 163 17
= 3949 1
+ 142 1288
= 1 3951
= 3951 1
+ 127 0
add0 127
law 3955
= 3951 143
refl 3945
law 3958
subst 3957 1286 0 1327 3959
subst 3953 3954 127 3956 3960
subst 3952 3945 127 3961 3959
= 5 127
imp 623 3963
+ 342 17
= 3965 142
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 2687 3970
imp 3971 89
imp 629 3972
imp 3973 89
imp 3964 3974
imp 3975 89
imp 925 309
= 162 717
imp 3978 89
imp 881 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 931 3984
imp 3985 89
imp 3977 3986
imp 3987 89
imp 925 1563
+ 753 5
= 3990 717
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 819 3995
imp 3996 89
imp 931 3997
imp 3998 89
imp 3989 3999
imp 4000 89
imp 4001 3906
imp 3988 4002
imp 2200 309
+ 1310 1
= 4005 998
imp 4006 89
imp 2120 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 1739 4012
imp 4013 89
imp 4004 4014
imp 4015 89
imp 2200 2452
= 3846 998
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 881 4022
imp 4023 89
imp 1739 4024
imp 4025 89
imp 4017 4026
imp 4027 89
imp 4028 883
imp 4016 4029
all 4030
= 821 1382
imp 4032 89
imp 819 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 629 4038
imp 4039 89
imp 815 4040
imp 4041 89
= 1 998
imp 623 4043
= 630 1382
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 608 4049
imp 4050 89
imp 629 4051
imp 4052 89
imp 4044 4053
imp 4054 89
= 609 998
imp 4055 4056
imp 4042 4057
all 4058
all 4059
spec 911 127 1160
spec 4060 17 4061
spec 4031 1 4062
spec 4003 5 4063
mp 3916 4064 1160
mp 3976 4065 1160
subst 3950 127 3945 3962 4066
+ 1913 5
= 1 3949
= 3949 42
refl 648
law 4071
subst 4070 70 1913 1927 4072
subst 4069 648 4068 4073 4072
+ 5 1913
= 25 42
spec 15 5 1160
spec 4076 1913 4077
= 705 25
refl 3944
law 4080
subst 4079 70 1913 1927 4081
subst 3948 4075 4068 4078 4082
subst 3948 4068 648 4074 4083
subst 3948 648 3945 4067 4084
mp 3946 3947 4085
intro 4086
mp 917 3943 4087
intro 4088
mp 3942 1160 4089
intro 4090
gen 4091
mp 3918 3934 4092
intro 4093
dne 4094
intro 4095
gen 4096
gen 4097
gen 4098
mp 924 3903 4099
intro 4100
imp 925 623
+ 872 1
= 4103 717
imp 4104 89
imp 881 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 931 4110
imp 4111 89
imp 4102 4112
imp 4113 89
imp 4001 825
imp 4114 4115
imp 931 4116
imp 4028 886
imp 4016 4118
imp 1739 4119
all 4120
imp 4056 89
imp 608 4122
imp 4123 89
imp 4055 4124
imp 4042 4125
imp 629 4126
all 4127
all 4128
spec 905 127 1160
spec 4129 17 4130
spec 4121 5 4131
spec 4117 1 4132
mp 629 4133 1774
mp 832 4134 1160
mp 641 4135 1160
mp 610 1160 1160
intro 4137
intro 4138
mp 612 4136 4139
intro 4140
dne 4141
mp 610 1160 4142
intro 4143
+ 820 5
= 4145 1
mp 625 1160 1160
intro 4147
intro 4148
mp 640 1160 4149
intro 4150
dne 4151
mp 623 4152 1160
spec 3 1 1160
= 4145 13
* 0 5
spec 49 5 1160
= 820 1913
subst 4158 17 0 1160 1688
subst 2201 4156 0 4157 4159
refl 609
law 4161
subst 4155 69 0 4160 4162
subst 4146 2 1 4154 4163
subst 4146 1 127 4153 4164
mp 610 1160 4165
intro 4166
mp 984 4144 4167
intro 4168
dne 4169
intro 4170
intro 4171
gen 4172
gen 4173
gen 4174
gen 4175
mp 912 4101 4176
intro 4177
mp 829 1160 1160
intro 4179
intro 4180
mp 831 1160 4181
intro 4182
dne 4183
mp 629 4184 1160
= 4145 142
imp 4186 89
imp 935 4187
imp 4188 89
= 936 717
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 935 4194
imp 4195 89
imp 871 4191
imp 4197 89
+ 1368 1
= 4199 998
imp 4200 89
imp 2120 4201
imp 4202 89
= 127 1
imp 926 89
imp 4204 4205
+ 872 5
= 4207 717
imp 4208 89
imp 2116 4209
imp 4210 89
= 488 998
imp 4212 89
all 4213
imp 4214 89
+ 1368 17
= 4216 998
imp 4217 89
imp 4215 4218
imp 4219 89
+ 718 1
= 4221 998
imp 4222 89
imp 2120 4223
imp 4224 89
= 142 5
imp 4226 889
imp 4227 89
imp 4225 4228
imp 4220 4229
= 447 1382
imp 4231 89
all 4232
imp 4233 89
* 998 717
+ 4235 127
= 4236 1382
imp 4237 89
imp 4234 4238
imp 4239 89
= 7 1382
imp 4241 89
all 4242
imp 4243 89
+ 3106 1
= 4245 1382
imp 4246 89
imp 4244 4247
imp 4248 89
= 717 5
imp 4204 89
imp 4250 4251
imp 4252 89
imp 4249 4253
imp 4240 4254
all 4255
= 488 2972
imp 4257 89
all 4258
imp 4259 89
* 1382 998
+ 4261 17
= 4262 2972
imp 4263 89
imp 4260 4264
imp 4265 89
= 7 2972
imp 4267 89
all 4268
imp 4269 89
+ 3797 1
= 4271 2972
imp 4272 89
imp 4270 4273
imp 4274 89
= 998 5
imp 4276 889
imp 4277 89
imp 4275 4278
imp 4266 4279
all 4280
all 4281
v n9
= 488 4283
imp 4284 89
all 4285
imp 4286 89
* 2972 127
+ 4288 17
= 4289 4283
imp 4290 89
imp 4287 4291
imp 4292 89
= 7 4283
imp 4294 89
all 4295
imp 4296 89
+ 3818 1
= 4298 4283
imp 4299 89
imp 4297 4300
imp 4301 89
imp 4302 891
imp 4293 4303
all 4304
all 4305
all 4306
v n10
= 873 4308
imp 4309 89
imp 871 4310
imp 4311 89
= 882 4308
imp 4313 89
imp 881 4314
imp 4315 89
imp 4316 891
imp 4312 4317
all 4318
all 4319
all 4320
all 4321
spec 898 717 1160
spec 4322 142 4323
spec 4307 127 4324
spec 4282 5 4325
spec 4256 1 4326
spec 4230 17 4327
mp 4211 4328 1160
mp 4198 4329 1160
mp 926 1160 1160
intro 4331
intro 4332
mp 4206 4330 4333
intro 4334
dne 4335
subst 4203 5 17 4336 1160
intro 4337
mp 871 1160 1160
mp 4190 4339 1160
intro 4340
mp 4198 4338 4341
mp 877 1160 4342
intro 4343
gen 4344
mp 4192 1160 4345
intro 4346
dne 4347
intro 4348
mp 4193 1160 1160
intro 4350
intro 4351
mp 4195 1160 4352
intro 4353
dne 4354
mp 4193 4349 4355
intro 4356
mp 935 1160 1160
intro 4358
intro 4359
mp 4195 1160 4360
intro 4361
dne 4362
mp 935 4357 4363
intro 4364
imp 925 3624
imp 931 4196
imp 4367 89
imp 4366 4368
mp 4367 1160 1160
intro 4370
intro 4371
mp 4369 1160 4372
intro 4373
dne 4374
mp 931 4375 1160
mp 4196 4365 4376
intro 4377
mp 822 1160 1160
intro 4379
intro 4380
mp 824 1160 4381
intro 4382
dne 4383
mp 822 4378 4384
intro 4385
mp 819 1160 1160
intro 4387
intro 4388
mp 824 1160 4389
intro 4390
dne 4391
mp 819 4386 4392
intro 4393
mp 825 4394 1160
mp 4189 1160 4395
intro 4396
gen 4397
mp 827 4185 4398
intro 4399
dne 4400
intro 4401
intro 4402
intro 4403
gen 4404
gen 4405
gen 4406
gen 4407
mp 906 4178 4408
intro 4409
= 717 208
imp 4411 89
all 4412
spec 580 142 1160
= 246 446
imp 4415 89
all 4416
imp 4417 89
= 447 5
imp 4419 89
all 4420
imp 4421 89
imp 4422 254
imp 4418 4423
spec 1225 183 1226
spec 4424 142 4425
imp 112 585
spec 190 0 1160
spec 4427 17 4428
mp 1767 4429 1769
mp 1216 4426 4430
intro 4339
intro 4432
mp 876 1160 4433
intro 4434
dne 4435
mp 871 4431 4436
mp 1739 4414 4437
= 142 17
imp 887 89
imp 4439 4440
imp 4441 89
= 447 6
imp 4443 89
all 4444
imp 4445 89
* 208 142
+ 4447 127
= 4448 998
imp 4449 89
imp 4446 4450
imp 4451 89
* 208 17
+ 4453 5
= 4454 998
imp 4455 89
imp 188 4456
imp 4457 89
= 128 717
imp 4459 89
all 4460
imp 4461 89
+ 717 1
= 4463 127
imp 4464 89
all 4465
imp 4466 89
+ 998 1
= 4468 5
imp 4469 89
all 4470
imp 4471 89
= 8 998
imp 4473 89
all 4474
imp 4475 89
imp 4476 1560
imp 4472 4477
spec 229 142 1160
spec 4478 17 4479
= 488 183
imp 4481 89
all 4482
imp 4483 89
* 6 127
+ 4485 17
= 4486 1382
+ 58 142
= 4488 1382
imp 4489 3538
imp 4487 4490
imp 4484 4491
= 447 406
imp 4493 89
all 4494
imp 4495 89
* 183 5
+ 4497 127
= 4498 2972
* 183 1
+ 4500 717
= 4501 2972
imp 4502 219
imp 4499 4503
imp 4496 4504
all 4505
+ 848 1
= 4507 446
imp 4508 89
all 4509
imp 4510 89
* 406 5
+ 4512 142
= 4513 4283
+ 591 17
= 4515 4283
imp 4516 219
imp 4514 4517
imp 4511 4518
all 4519
all 4520
= 854 4308
= 857 4308
imp 4523 219
imp 4522 4524
imp 852 4525
all 4526
all 4527
all 4528
v n11
= 854 4530
= 857 4530
imp 4532 219
imp 4531 4533
imp 852 4534
all 4535
all 4536
all 4537
all 4538
spec 866 998 1160
spec 4539 1 4540
spec 4529 5 4541
spec 4521 127 4542
spec 4506 17 4543
spec 4492 142 4544
mp 188 4545 1160
mp 4455 4546 1160
mp 4449 4547 1160
mp 4467 4480 4548
= 4507 183
imp 4550 89
all 4551
imp 4552 89
* 6 717
+ 4554 142
= 4555 1382
+ 58 17
= 4557 1382
imp 4558 4476
imp 4556 4559
imp 4553 4560
s 998
+ 4562 1
= 4563 406
imp 4564 89
all 4565
imp 4566 89
+ 4497 717
= 4568 2972
+ 4500 127
= 4570 2972
imp 4571 219
imp 4569 4572
imp 4567 4573
all 4574
s 1382
+ 4576 1
= 4577 446
imp 4578 89
all 4579
imp 4580 89
+ 4512 998
= 4582 4283
imp 4583 4517
imp 4581 4584
all 4585
all 4586
spec 4529 127 4541
spec 4587 5 4588
spec 4575 142 4589
spec 4561 17 4590
mp 4446 4591 1160
mp 4449 4592 1160
mp 4455 4593 1160
mp 4462 4549 4594
mp 4439 1160 4595
+ 4447 5
= 4448 4597
+ 1 142
= 4599 42
imp 4600 4439
+ 1 717
= 4602 13
imp 4603 4250
all 4604
spec 46 127 1160
spec 4605 5 4606
spec 4601 4447 4607
= 4555 1
= 1382 1
= 4486 4557
subst 2452 142 17 4595 2454
refl 4454
law 4613
subst 4611 17 142 4612 4614
= 1 4486
subst 4616 4454 998 1160 4614
subst 4610 4454 4597 4615 4617
subst 4609 998 4597 4618 1160
mp 4598 4608 4619
mp 887 4596 4620
intro 4621
intro 4622
mp 4455 1160 1160
intro 4624
intro 4625
mp 4457 1160 4626
intro 4627
dne 4628
mp 4455 4623 4629
intro 4630
mp 188 1160 1160
intro 4632
intro 4633
mp 4457 1160 4634
intro 4635
dne 4636
mp 188 4631 4637
intro 4638
+ 1502 17
= 4640 1382
imp 4641 89
imp 1220 4642
imp 4643 89
subst 4644 717 208 1160 1160
mp 4458 4639 4645
intro 4646
mp 4449 1160 1160
intro 4648
intro 4649
mp 4451 1160 4650
intro 4651
dne 4652
mp 4449 4647 4653
intro 4654
mp 4446 1160 1160
intro 4656
intro 4657
mp 4451 1160 4658
intro 4659
dne 4660
mp 4446 4655 4661
intro 4662
= 4507 5
imp 4664 89
all 4665
imp 4666 89
+ 3268 142
= 4668 1382
imp 4669 89
imp 4667 4670
imp 4671 89
subst 4672 717 208 1160 1160
mp 4452 4663 4673
mp 4442 1160 4674
intro 4675
gen 4676
mp 4413 4438 4677
intro 4678
dne 4679
intro 4680
intro 4681
gen 4682
gen 4683
gen 4684
gen 4685
gen 4686
gen 4687
mp 899 4410 4688
intro 4689
* 848 17
+ 4691 142
s 4692
+ 4693 1
= 4694 4692
imp 4695 89
all 4696
imp 4697 89
spec 196 854 1160
* 848 5
+ 4700 127
+ 4701 1
= 4702 4692
imp 4703 89
all 4704
imp 4705 89
= 4694 4701
imp 4707 89
all 4708
imp 4709 89
* 4562 127
+ 4711 717
s 4712
+ 4713 1
* 4562 17
+ 4715 142
= 4714 4716
imp 4717 89
all 4718
imp 4719 89
+ 4716 1
= 4721 5
imp 4722 89
all 4723
imp 4724 89
= 4714 5
imp 4726 89
all 4727
imp 4728 89
imp 4725 4729
imp 4720 4730
* 4576 142
+ 4732 998
s 4733
+ 4734 1
= 4735 17
imp 4736 89
all 4737
imp 4738 89
= 4735 5
imp 4740 89
all 4741
imp 4742 89
imp 123 4743
imp 4739 4744
all 4745
s 854
spec 140 4747 1160
spec 4746 857 4748
spec 4731 854 4749
+ 4691 848
+ 4751 1
= 4752 4701
imp 4753 89
all 4754
imp 4755 89
= 4694 4751
imp 4757 89
all 4758
imp 4759 89
+ 4711 4562
= 4714 4761
imp 4762 89
all 4763
imp 4764 89
+ 4761 1
= 4766 5
imp 4767 89
all 4768
imp 4769 89
imp 4770 4729
imp 4765 4771
+ 853 446
spec 4746 4773 4748
spec 4772 857 4774
+ 4691 446
+ 4776 1
= 4777 4751
imp 4778 89
all 4779
imp 4780 89
= 4694 4776
imp 4782 89
all 4783
imp 4784 89
+ 4711 848
= 4714 4786
imp 4787 89
all 4788
imp 4789 89
+ 4786 1
= 4791 5
imp 4792 89
all 4793
imp 4794 89
imp 4795 4729
imp 4790 4796
+ 853 406
spec 4746 4798 4748
spec 4797 4773 4799
= 4747 4798
= 4693 1
imp 4802 4729
spec 125 4747 1160
spec 4803 4798 4804
= 1 4776
addS 853 127
law 4807
refl 4798
law 4809
subst 4806 4798 4747 4808 4810
mp 4801 4805 4811
mp 4785 4800 4812
+ 4691 1
= 4814 4691
imp 4815 89
all 4816
imp 4817 89
+ 4711 1
= 4819 4711
imp 4820 89
all 4821
imp 4822 89
+ 4711 5
= 4791 4824
imp 4825 89
all 4826
imp 4827 89
imp 4667 4828
imp 4823 4829
+ 4732 1
= 4831 4732
imp 4832 89
all 4833
imp 4834 89
+ 4732 17
+ 4836 1
+ 4732 5
= 4837 4838
imp 4839 89
all 4840
imp 4841 89
imp 123 4842
imp 4835 4843
all 4844
s 2972
* 4846 717
+ 4847 1
= 4848 127
imp 4849 89
all 4850
imp 4851 89
+ 4847 17
+ 4853 1
= 4854 150
imp 4855 89
all 4856
imp 4857 89
imp 123 4858
imp 4852 4859
all 4860
all 4861
spec 159 853 1160
spec 4862 853 4863
spec 4845 406 4864
spec 4830 446 4865
spec 107 853 1160
mp 4818 4866 4867
mp 852 4868 1160
mp 4781 4813 4869
mp 4760 4775 4870
+ 4700 1
= 4872 4701
imp 4873 89
all 4874
imp 4875 89
= 4752 4700
imp 4877 89
all 4878
imp 4879 89
= 4766 4715
imp 4881 89
all 4882
imp 4883 89
+ 4715 1
= 4885 5
imp 4886 89
all 4887
imp 4888 89
imp 4889 4770
imp 4884 4890
+ 4732 4576
+ 4892 1
= 4893 17
imp 4894 89
all 4895
imp 4896 89
= 4893 5
imp 4898 89
all 4899
imp 4900 89
imp 123 4901
imp 4897 4902
all 4903
spec 140 4773 1160
spec 4904 856 4905
spec 4891 857 4906
* 848 183
+ 4908 1
= 4909 4700
imp 4910 89
all 4911
imp 4912 89
= 4752 4908
imp 4914 89
all 4915
imp 4916 89
* 4562 406
= 4766 4918
imp 4919 89
all 4920
imp 4921 89
+ 4918 1
= 4923 5
imp 4924 89
all 4925
imp 4926 89
imp 4927 4770
imp 4922 4928
* 446 6
spec 4904 4930 4905
spec 4929 856 4931
= 4773 4930
= 4751 1
imp 4934 4770
spec 125 4773 1160
spec 4935 4930 4936
= 1 4908
mulS 446 5
law 4939
refl 4930
law 4941
subst 4938 4930 4773 4940 4942
mp 4933 4937 4943
mp 4917 4932 4944
= 4507 848
imp 4946 89
all 4947
imp 4948 89
= 4563 4562
imp 4950 89
all 4951
imp 4952 89
* 4562 5
= 4923 4954
imp 4955 89
all 4956
imp 4957 89
imp 1220 4958
imp 4953 4959
= 4577 4576
imp 4961 89
all 4962
imp 4963 89
* 4576 17
+ 4965 1
* 4576 5
= 4966 4967
imp 4968 89
all 4969
imp 4970 89
imp 123 4971
imp 4964 4972
all 4973
+ 4846 1
= 4975 127
imp 4976 89
all 4977
imp 4978 89
* 4846 17
+ 4980 1
= 4981 163
imp 4982 89
all 4983
imp 4984 89
imp 123 4985
imp 4979 4986
all 4987
all 4988
spec 172 446 1160
spec 4989 446 4990
spec 4974 6 4991
spec 4960 1 4992
spec 107 446 1160
mp 4949 4993 4994
mp 201 4995 1160
mp 4913 4945 4996
mp 4880 4907 4997
= 857 857
spec 4874 17 1160
refl 857
law 5001
mp 4999 5000 5002
intro 5003
mp 4876 4998 5004
mp 4756 4871 5005
mp 4710 4750 5006
= 857 854
= 4701 1
imp 5009 4725
spec 125 857 1160
spec 5010 854 5011
= 1 4692
refl 854
law 5014
subst 5013 854 717 1160 5015
subst 5009 717 854 5016 1160
mp 5008 5012 5017
mp 4706 5007 5018
mp 4698 4699 5019
intro 5020
imp 219 89
spec 371 1 1160
spec 370 5 5023
mp 5022 5024 1160
mp 201 5021 5025
intro 5026
dne 5027
intro 5028
intro 5029
intro 5030
gen 5031
gen 5032
gen 5033
gen 5034
gen 5035
gen 5036
mp 867 4690 5037
intro 5038
= 609 142
imp 5040 89
imp 608 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 254 5049
spec 621 5 1160
spec 5050 1 5051
mp 254 5052 1832
imp 3918 89
imp 925 206
imp 886 89
all 5056
imp 5057 89
imp 931 5058
imp 5059 89
imp 5055 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
spec 5063 5 1160
imp 825 4114
imp 886 4016
all 5068
imp 4124 4042
all 5070
all 5071
spec 836 127 1160
spec 5072 17 5073
spec 5069 5 5074
spec 5067 1 5075
mp 613 5076 1160
mp 832 5066 5077
intro 5078
mp 5065 1160 5079
intro 5080
gen 5081
mp 615 1160 5082
intro 5083
dne 5084
mp 5054 1160 5085
intro 5086
gen 5087
mp 618 5053 5088
intro 5089
dne 5090
mp 845 1160 5091
intro 5092
= 0 0
imp 206 5094
+ 2648 1
= 5096 17
imp 5097 89
imp 329 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 254 5103
imp 5104 89
imp 5095 5105
imp 5106 89
spec 843 0 1160
intro 1190
mp 5095 1160 5109
spec 1733 1 1734
mp 254 5111 1160
mp 1171 5112 1413
intro 5113
dne 5114
intro 5115
mp 5104 5110 5116
intro 5117
mp 5107 5108 5118
intro 5119
mp 845 1160 5120
intro 5121
mp 207 5093 5122
intro 5123
dne 5124
gen 5125
gen 5126
mp 847 5039 5127
intro 5128
imp 201 254
imp 1212 5130
spec 1225 208 1226
spec 5131 17 5132
spec 4427 1 4428
mp 112 5134 1177
mp 585 5133 5135
mp 612 1160 3579
intro 5137
dne 5138
mp 608 5136 5139
mp 629 2263 5140
mp 1762 5141 1721
intro 5142
dne 5143
intro 5144
mp 815 1160 5145
spec 826 1 1160
mp 613 5147 1160
intro 5148
intro 5149
mp 829 5146 5150
intro 5151
intro 5152
gen 5153
gen 5154
gen 5155
gen 5156
mp 837 5129 5157
intro 5158
+ 127 69
+ 0 70
= 5160 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
spec 715 1 1160
spec 714 5 5169
+ 142 69
= 5171 5161
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
+ 142 70
= 5160 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
+ 142 163
+ 717 342
= 5187 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
+ 717 163
+ 17 342
= 5196 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
= 5187 5197
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5204 5211
imp 5195 5212
+ 717 751
= 5214 763
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 5214 754
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 761 5228
imp 5221 5229
all 5230
spec 749 1 1160
spec 748 5 5232
spec 5231 17 5233
spec 5213 0 5234
+ 127 70
= 5171 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 705 5188
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5204 5250
spec 773 1 1160
spec 772 17 5252
spec 5251 5 5253
= 70 717
imp 5255 89
all 5256
imp 5257 89
+ 717 3106
+ 17 1604
= 5259 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 5204
imp 5258 5268
= 342 998
imp 5270 89
all 5271
imp 5272 89
+ 127 3797
+ 17 3676
= 5274 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 761
imp 5273 5283
all 5284
spec 783 1 1160
spec 782 127 5286
spec 5285 17 5287
spec 5269 5 5288
mp 797 1160 1160
intro 5290
intro 5291
mp 799 1160 5292
intro 5293
dne 5294
mp 668 1160 1160
intro 5296
intro 5297
mp 796 5295 5298
intro 5299
dne 5300
mp 668 5289 5301
mp 728 5302 1160
mp 5243 5254 5303
mp 5186 5235 5304
spec 786 1 1160
spec 785 17 5306
mp 799 1160 2611
intro 5308
dne 5309
mp 518 5307 5310
mp 5178 5305 5311
mp 5168 5170 5312
mp 275 1160 5313
mp 668 1160 5301
imp 1002 518
imp 791 5316
all 5317
imp 5318 89
imp 5258 5319
imp 5320 89
imp 5321 89
imp 2582 5322
mp 5321 1160 1160
intro 5324
intro 5325
mp 5323 1160 5326
intro 5327
dne 5328
mp 5318 1160 1160
intro 5330
intro 5331
mp 5320 5329 5332
intro 5333
dne 5334
spec 5317 1 5335
+ 717 69
= 5337 5161
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
spec 714 127 5169
= 5337 5179
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
+ 998 163
= 5353 5188
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
= 5353 5197
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5204 5367
imp 5360 5368
+ 1382 751
= 5370 763
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
= 5370 754
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 761 5384
imp 5377 5385
all 5386
spec 748 127 5232
spec 5387 17 5388
spec 5369 0 5389
+ 717 70
= 5171 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
spec 5251 127 5253
= 70 998
imp 5400 89
all 5401
imp 5402 89
= 3798 5275
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 5204
imp 5403 5411
= 342 1382
imp 5413 89
all 5414
imp 5415 89
+ 127 3818
+ 17 3820
= 5417 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 761
imp 5416 5426
all 5427
spec 782 142 5286
spec 5428 17 5429
spec 5412 127 5430
mp 791 5431 1160
+ 142 1604
= 5259 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
+ 998 3797
= 5441 5275
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
+ 17 3797
+ 998 3676
= 5449 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5448 5457
+ 17 3818
= 5459 3821
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5425 5466
all 5467
spec 773 142 1160
spec 5468 127 5469
spec 5458 17 5470
mp 5440 5471 1160
mp 3794 5432 5472
mp 5398 5399 5473
mp 5352 5390 5474
mp 518 5307 1160
mp 5178 5475 5476
mp 5344 5345 5477
mp 668 5336 5478
mp 791 5479 1160
intro 5480
intro 5481
gen 5482
mp 802 5315 5483
intro 5484
mp 805 5314 5485
intro 5486
intro 5487
intro 5488
gen 5489
gen 5490
gen 5491
gen 5492
mp 814 5159 5493
intro 5494
+ 0 753
= 752 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
+ 17 1288
= 5504 706
imp 5505 89
all 5506
imp 5507 89
spec 5501 0 1160
+ 5 1286
= 5510 5161
spec 5506 1 1160
= 5504 1
= 163 1
+ 0 163
= 1 5515
= 5515 1
+ 0 1913
spec 3 1913 1160
= 5515 2
refl 5161
law 5521
subst 5520 70 1913 1927 5522
subst 5517 5518 1913 5519 5523
subst 5516 5161 1913 5524 5522
subst 5514 1913 5161 5525 1927
subst 2383 70 5 1160 2385
subst 888 70 5161 5526 5527
+ 5 0
add0 5
law 5530
= 5504 25
refl 5510
law 5533
subst 5532 1286 0 1327 5534
subst 5513 5529 5 5531 5535
subst 5513 5 5161 5528 5536
mp 5511 5512 5537
intro 5538
mp 5508 5509 5539
intro 5540
mp 5503 1160 5541
intro 5542
gen 5543
mp 307 1160 5544
intro 5545
dne 5546
intro 5547
gen 5548
gen 5549
mp 787 5495 5550
intro 5551
+ 127 1604
= 3786 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
+ 142 3676
= 3798 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
+ 998 3818
+ 717 3820
= 5569 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
* 1382 820
+ 717 5578
= 5579 5561
imp 5580 89
all 5581
imp 5582 89
spec 5575 69 1160
* 998 69
+ 142 5585
* 998 70
+ 127 5587
= 5586 5588
spec 5581 70 1160
= 5579 1
* 1380 5
+ 142 5592
* 1382 127
* 5594 17
+ 717 5595
= 5596 1
+ 717 1380
= 5598 1
= 3786 1
+ 127 3105
* 5594 5
+ 142 5602
= 5603 1
* 17 998
* 1 5605
+ 5606 127
* 1382 163
+ 142 5608
= 1 5609
= 5609 1
+ 127 5606
= 143 4599
spec 15 127 1160
spec 5613 5606 5614
= 5609 143
= 5608 1
* 998 1913
* 1382 1932
= 5619 1
* 1 1380
* 5 5594
= 5622 59
* 1 1382
= 3676 5624
spec 66 998 1160
spec 5625 17 5626
refl 5621
law 5628
subst 5623 1380 5605 5627 5629
* 1 998
* 5631 17
* 5 1382
* 5633 1
* 5 3676
= 5634 5635
spec 85 998 1521
spec 5636 17 5637
* 1604 17
* 3797 127
= 5640 1502
spec 5625 1 5626
refl 5639
law 5643
subst 5641 1604 5631 5642 5644
= 1 5640
* 3797 1
* 1382 59
= 5647 5648
* 3818 1
* 2972 59
= 5650 5651
all 5652
spec 86 998 1160
spec 5653 1 5654
spec 5649 17 5655
subst 5646 5639 5618 5656 5644
subst 5620 5639 5632 5645 5657
subst 5620 5632 5621 5638 5658
subst 5620 5621 5606 5630 5659
= 5608 3676
refl 5587
law 5662
subst 5661 70 1913 1927 5663
subst 5617 5618 5606 5660 5664
refl 5588
law 5666
subst 5616 5587 5606 5665 5667
subst 5611 5612 5607 5615 5668
subst 5610 5588 5607 5669 5667
= 5603 143
= 5602 1
* 5605 1
* 127 1382
* 5674 5
= 5675 1
* 17 5631
* 127 5633
= 5678 1
* 1913 998
spec 1935 998 1936
* 70 998
* 163 1382
= 5683 5624
refl 5682
law 5685
subst 5684 70 1913 1927 5686
= 1 5683
spec 1623 998 1945
subst 5688 5682 5677 5689 5686
subst 5679 5682 5680 5687 5690
subst 5679 5680 5606 5681 5691
* 17 1604
* 127 3797
= 5694 342
refl 5693
law 5696
subst 5695 1604 5631 5642 5697
* 5674 1
* 127 3676
= 5699 5700
spec 1659 998 1660
spec 5701 1 5702
subst 5676 5693 5677 5698 5703
subst 5676 5677 5606 5692 5704
= 5602 64
refl 3105
law 5707
subst 5706 1380 5605 5627 5708
subst 5672 5673 5606 5705 5709
refl 5601
law 5711
subst 5671 3105 5606 5710 5712
subst 5604 5612 5607 5615 5713
subst 5604 5607 5588 5670 5714
+ 142 64
= 3786 5716
= 1 5594
refl 1380
law 5719
subst 5718 1380 717 1160 5720
refl 721
law 5722
subst 5717 717 1380 5721 5723
subst 5600 5601 5588 5715 5724
subst 5599 721 5588 5725 1160
+ 717 1913
= 5596 5727
refl 5593
law 5729
subst 5728 1380 717 1160 5730
subst 5597 719 5588 5726 5731
* 5 5605
+ 5733 142
= 1 5596
+ 142 5733
= 4463 4602
spec 15 142 1160
spec 5737 5733 5738
= 5596 4463
= 5595 1
* 5605 5
* 5674 17
= 5743 1
* 5 998
* 17 5745
* 17 1382
* 127 5747
= 5748 1
* 1631 998
spec 1644 998 1645
* 69 998
* 820 1382
= 5753 5624
refl 5752
law 5755
subst 5754 69 1631 1652 5756
= 1 5753
spec 1658 998 1661
subst 5758 5752 5746 5759 5756
subst 5749 5752 5750 5757 5760
subst 5749 5750 5733 5751 5761
* 17 3106
* 1382 17
* 127 5764
= 5765 342
spec 5625 5 5626
refl 5763
law 5768
subst 5766 3106 5745 5767 5769
spec 5701 5 5702
subst 5744 5763 5746 5770 5771
subst 5744 5746 5733 5762 5772
= 5595 1913
refl 5592
law 5775
subst 5774 1380 5605 5627 5776
subst 5741 5742 5733 5773 5777
subst 5740 5592 5733 5778 5730
subst 5597 5736 5734 5739 5779
subst 5735 5593 5734 5780 5730
= 5579 4463
= 5578 1
* 998 1631
* 1382 1022
= 5785 1
* 5 1380
* 17 5594
= 5788 70
refl 5787
law 5790
subst 5789 1380 5605 5627 5791
* 5745 17
* 5747 1
* 17 3676
= 5794 5795
spec 1624 998 1625
spec 5796 17 5797
* 3106 17
* 5764 127
= 5800 1502
refl 5799
law 5802
subst 5801 3106 5745 5767 5803
= 1 5800
* 5764 1
* 1382 70
= 5806 5807
spec 5653 5 5654
spec 5808 17 5809
subst 5805 5799 5784 5810 5803
subst 5786 5799 5793 5804 5811
subst 5786 5793 5787 5798 5812
subst 5786 5787 5733 5792 5813
= 5578 3676
refl 5585
law 5816
subst 5815 69 1631 1652 5817
subst 5783 5784 5733 5814 5818
refl 5586
law 5820
subst 5782 5585 5733 5819 5821
subst 5591 5736 5734 5739 5822
subst 5591 5734 5593 5781 5823
subst 5591 5593 5588 5732 5824
mp 5589 5590 5825
intro 5826
mp 5583 5584 5827
intro 5828
mp 5577 1160 5829
intro 5830
gen 5831
mp 724 1160 5832
intro 5833
dne 5834
mp 5568 1160 5835
intro 5836
gen 5837
mp 727 1160 5838
intro 5839
dne 5840
mp 5560 1160 5841
intro 5842
gen 5843
mp 777 1160 5844
intro 5845
dne 5846
intro 5847
intro 5848
gen 5849
gen 5850
gen 5851
gen 5852
mp 784 5552 5853
intro 5854
spec 3792 1 1160
= 754 752
spec 3780 5 1160
+ 142 1310
= 1 5859
refl 752
law 5861
subst 5860 752 754 1160 5862
mp 5857 5858 5863
intro 5864
mp 3782 5856 5865
intro 5866
mp 3794 1160 5867
intro 5868
gen 5869
mp 757 1160 5870
intro 5871
dne 5872
mp 3785 1160 5873
intro 5874
gen 5875
mp 760 1160 5876
intro 5877
dne 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 774 5855 5883
intro 5884
= 5259 5553
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
= 5441 5561
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
+ 1382 3818
= 5900 5570
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
* 4283 5
+ 2972 5908
* 4283 1
+ 998 5910
= 5909 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
* 2972 148
+ 1382 5919
= 5920 5570
imp 5921 89
all 5922
imp 5923 89
spec 5916 150 1160
* 1382 150
+ 998 5926
* 1382 25
+ 142 5928
= 5927 5929
spec 5922 25 1160
= 5920 1
+ 998 5594
+ 5933 3797
* 2972 142
+ 1382 5935
* 2972 17
+ 5936 5937
= 5938 1
+ 717 5764
+ 5940 3797
+ 998 4288
+ 5942 5937
= 5943 1
+ 3798 5764
+ 998 5937
+ 5946 4288
= 5947 1
+ 5561 5764
+ 717 3818
+ 5950 4288
= 5951 1
+ 5747 142
+ 5624 5953
* 2972 150
+ 717 5955
= 1 5956
= 5956 1
+ 5624 5747
+ 142 5959
* 5 2972
* 127 2972
+ 5961 5962
+ 717 5963
= 5964 1
+ 142 5747
+ 5624 5966
+ 717 5962
+ 5961 5968
+ 5961 1
= 5969 5970
spec 5737 5747 5738
refl 5967
law 5973
subst 5971 5966 5953 5972 5974
+ 717 5970
+ 5961 4463
= 5976 5977
+ 998 8
+ 5 4468
= 5979 5980
all 5981
spec 34 142 1160
spec 5982 5624 5983
spec 5978 5747 5984
subst 5965 5967 5954 5975 5985
= 5956 4463
= 5955 1
* 1382 42
+ 5 127
* 2972 5990
= 5991 1
+ 3676 5764
+ 3818 4288
= 5994 1
+ 5624 5764
+ 5961 4288
= 5997 5970
* 1 2972
= 3820 5999
spec 66 1382 1160
spec 6000 17 6001
refl 5996
law 6003
subst 5998 5764 5747 6002 6004
+ 1 4288
= 5994 6006
spec 6000 1 6001
refl 5993
law 6009
subst 6007 3676 5624 6008 6010
subst 5995 5996 5959 6005 6011
* 2972 8
+ 3818 3820
= 6013 6014
* 4283 8
+ 5908 5910
= 6016 6017
all 6018
spec 74 1382 1160
spec 6019 1 6020
spec 6015 17 6021
subst 5992 5993 5959 6012 6022
= 5955 3820
+ 1 127
= 128 6025
spec 15 17 1160
spec 6026 1 6027
refl 5928
law 6029
subst 6024 25 42 6028 6030
subst 5988 5989 5959 6023 6031
refl 5929
law 6033
subst 5987 5928 5959 6032 6034
subst 5958 5960 5954 5986 6035
subst 5957 5929 5954 6036 6034
+ 5624 142
+ 6038 5747
+ 5961 717
+ 6040 5962
= 6041 1
+ 6040 1
= 6043 5977
* 17 4283
+ 6045 5
+ 6046 1
+ 6045 8
= 6047 6048
all 6049
spec 23 5624 1160
spec 6050 142 6051
spec 6044 5747 6052
subst 6042 5967 5954 5975 6053
+ 6038 5764
+ 6040 4288
= 6056 6043
refl 6055
law 6058
subst 6057 5764 5747 6002 6059
= 5951 6006
= 5950 1
+ 142 5624
spec 5737 5624 5738
= 5950 4463
refl 5561
law 6066
subst 6065 3676 5624 6008 6067
subst 6062 6063 6038 6064 6068
refl 5949
law 6070
subst 6061 5561 6038 6069 6071
subst 5952 6055 6039 6060 6072
subst 5952 6039 5954 6054 6073
subst 5952 5954 5929 6037 6074
= 5947 6006
refl 5945
law 6077
subst 6076 3798 5561 1160 6078
subst 5948 5949 5929 6075 6079
+ 5747 717
+ 5633 6081
= 1 5947
+ 5633 717
+ 6084 5747
* 17 2972
+ 6086 998
+ 6087 5962
= 6088 1
+ 717 5747
+ 5633 6090
+ 998 5962
+ 6086 6092
+ 6086 1
= 6093 6094
+ 1 998
= 4468 6096
spec 15 717 1160
spec 6097 5747 6098
refl 6091
law 6100
subst 6095 6090 6081 6099 6101
+ 6087 1
+ 6086 4468
= 6103 6104
* 127 4283
+ 6106 5
+ 6107 1
+ 6106 8
= 6108 6109
all 6110
spec 23 5633 1160
spec 6111 717 6112
spec 6105 5747 6113
subst 6089 6091 6082 6102 6114
+ 6084 5764
+ 6087 4288
= 6117 6103
refl 6116
law 6119
subst 6118 5764 5747 6002 6120
= 5946 1
+ 717 5633
spec 6097 5633 6098
= 5946 4468
spec 6000 5 6001
refl 3798
law 6127
subst 6125 3797 5633 6126 6128
subst 6122 6123 6084 6124 6129
subst 6076 3798 6084 6130 6078
subst 5948 6116 6085 6121 6131
subst 5948 6085 6082 6115 6132
subst 6083 5945 6082 6133 6078
+ 6081 5633
+ 5962 998
+ 6136 6086
= 6137 1
+ 5747 6084
+ 5962 6094
+ 5962 1
+ 6086 6141
= 6140 6142
* 142 4283
+ 6144 8
+ 6144 1
+ 5 6146
= 6145 6147
all 6148
spec 34 5747 1160
spec 6149 5633 6150
spec 6143 717 6151
+ 5747 6123
+ 998 6086
+ 5962 6154
= 6155 6141
refl 6153
law 6157
subst 6156 6123 6084 6124 6158
+ 6136 1
+ 5962 4468
= 6160 6161
+ 6144 5
+ 6163 1
= 6164 6145
all 6165
spec 23 5747 1160
spec 6166 717 6167
spec 6162 5633 6168
subst 6138 6153 6139 6159 6169
subst 6138 6139 6082 6152 6170
+ 6081 3797
+ 6136 5937
= 6173 6160
refl 6172
law 6175
subst 6174 3797 5633 6126 6176
+ 1 5937
= 5943 6178
= 5942 1
= 5942 4468
refl 5940
law 6182
subst 6181 5764 5747 6002 6183
subst 6180 6090 6081 6099 6184
refl 5941
law 6186
subst 6179 5940 6081 6185 6187
subst 5944 6172 6135 6177 6188
subst 5944 6135 6082 6171 6189
subst 5944 6082 5945 6134 6190
subst 5944 5945 5929 6080 6191
= 5938 6178
refl 5934
law 6194
subst 6193 5933 5940 1160 6195
subst 5939 5941 5929 6192 6196
+ 5674 998
+ 5633 6198
= 1 5938
+ 6198 5633
* 142 2972
+ 6202 1382
+ 6203 6086
= 6204 1
+ 5633 998
+ 5674 6206
+ 6202 6094
+ 6202 1
+ 6086 6209
= 6208 6210
* 717 4283
+ 6212 8
+ 6212 1
+ 5 6214
= 6213 6215
all 6216
spec 34 5674 1160
spec 6217 5633 6218
spec 6211 998 6219
+ 998 5633
+ 5674 6221
+ 1382 6086
+ 6202 6223
= 6224 6209
+ 1382 1
+ 1 1382
= 6226 6227
spec 15 998 1160
spec 6228 5633 6229
refl 6222
law 6231
subst 6225 6221 6206 6230 6232
+ 6203 1
+ 6202 6226
= 6234 6235
+ 6212 5
+ 6237 1
= 6238 6213
all 6239
spec 23 5674 1160
spec 6240 998 6241
spec 6236 5633 6242
subst 6205 6222 6207 6233 6243
subst 6205 6207 6199 6220 6244
+ 6198 3797
+ 6203 5937
= 6247 6234
refl 6246
law 6249
subst 6248 3797 5633 6126 6250
= 5936 1
+ 998 5674
spec 6228 5674 6229
= 5936 6226
spec 6000 127 6001
refl 5933
law 6257
subst 6255 5594 5674 6256 6258
subst 6252 6253 6198 6254 6259
subst 6193 5933 6198 6260 6195
subst 5939 6246 6201 6251 6261
subst 5939 6201 6199 6245 6262
subst 6200 5934 6199 6263 6195
+ 5633 5674
+ 998 6265
+ 6086 6202
+ 1382 6267
= 6268 1
+ 5633 6253
+ 1382 6202
+ 6086 6271
= 6272 6094
refl 6270
law 6274
subst 6273 6253 6198 6254 6275
+ 1382 6094
+ 6086 6226
= 6277 6278
+ 2972 8
+ 2972 1
+ 5 6281
= 6280 6282
all 6283
spec 34 998 1160
spec 6284 5633 6285
spec 6279 5674 6286
subst 6269 6270 6199 6276 6287
= 5920 6226
= 5919 1
* 1382 5990
+ 17 142
* 2972 6292
= 6293 1
+ 3797 5594
+ 5937 5935
= 6296 1
+ 5633 5594
+ 6086 5935
= 6299 6094
refl 6298
law 6301
subst 6300 5594 5674 6256 6302
+ 1 5935
= 6296 6304
refl 6295
law 6306
subst 6305 3797 5633 6126 6307
subst 6297 6298 6265 6303 6308
* 2972 25
+ 5937 3820
= 6310 6311
spec 6019 5 6020
spec 6312 127 6313
subst 6294 6295 6265 6309 6314
= 5919 3820
spec 5613 5 5614
refl 5926
law 6318
subst 6316 150 5990 6317 6319
subst 6290 6291 6265 6315 6320
refl 5927
law 6322
subst 6289 5926 6265 6321 6323
subst 5932 6266 6199 6288 6324
subst 5932 6199 5934 6264 6325
subst 5932 5934 5929 6197 6326
mp 5930 5931 6327
intro 6328
mp 5924 5925 6329
intro 6330
mp 5918 1160 6331
intro 6332
gen 6333
mp 5564 1160 6334
intro 6335
dne 6336
mp 5907 1160 6337
intro 6338
gen 6339
mp 5567 1160 6340
intro 6341
dne 6342
mp 5899 1160 6343
intro 6344
gen 6345
mp 724 1160 6346
intro 6347
dne 6348
mp 5892 1160 6349
intro 6350
gen 6351
mp 727 1160 6352
intro 6353
dne 6354
intro 6355
intro 6356
gen 6357
gen 6358
gen 6359
gen 6360
mp 750 5885 6361
intro 6362
+ 127 161
= 753 6364
imp 6365 89
all 6366
imp 6367 89
= 753 161
imp 6369 89
all 6370
imp 6371 89
+ 142 5
= 720 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 2082
imp 3048 6378
= 1604 18
imp 6380 89
all 6381
imp 6382 89
= 1604 17
imp 6384 89
all 6385
imp 6386 89
imp 6383 6387
imp 2086 6388
all 6389
spec 703 127 1160
spec 6390 17 6391
spec 6379 163 6392
= 163 163
spec 6370 5 1160
refl 163
law 6396
mp 6394 6395 6397
intro 6398
mp 6372 6393 6399
= 342 705
spec 6366 1 1160
= 751 1
= 1 6364
refl 705
law 6405
subst 6404 705 706 1160 6406
+ 0 751
= 1 6408
= 6408 1
+ 0 1502
spec 3 1502 1160
= 6408 2
refl 706
law 6414
subst 6413 342 1502 1512 6415
subst 6410 6411 1502 6412 6416
subst 6409 706 1502 6417 6415
subst 6403 1502 706 6418 1512
subst 6403 706 705 6407 6419
mp 6401 6402 6420
intro 6421
mp 6368 6400 6422
mp 778 1160 6423
intro 6424
gen 6425
mp 709 1160 6426
intro 6427
dne 6428
mp 346 1160 6429
intro 6430
gen 6431
mp 712 1160 6432
intro 6433
dne 6434
intro 6435
gen 6436
gen 6437
mp 716 6363 6438
intro 6439
+ 5 17
= 342 6441
imp 6442 89
all 6443
imp 6444 89
= 753 18
imp 6446 89
all 6447
imp 6448 89
imp 6449 2572
imp 2568 6450
= 720 18
imp 6452 89
all 6453
imp 6454 89
imp 6455 3048
imp 3044 6456
all 6457
spec 698 17 1160
spec 6458 1 6459
spec 6451 5 6460
mp 350 6461 1160
spec 4076 1 4077
subst 2572 8 13 6463 1160
mp 6445 6462 6464
intro 6465
intro 6466
gen 6467
gen 6468
gen 6469
mp 704 6440 6470
intro 6471
+ 127 17
= 753 6473
imp 6474 89
all 6475
= 720 127
imp 6477 89
all 6478
imp 6479 89
+ 142 127
+ 6481 1
= 6482 142
imp 6483 89
all 6484
imp 6485 89
spec 102 142 1160
subst 2086 0 17 1721 6487
intro 6488
= 128 0
imp 6490 89
all 6491
imp 6492 89
spec 568 17 1160
+ 127 142
+ 6495 1
+ 0 142
= 6496 6497
imp 6498 89
all 6499
imp 6500 89
+ 6373 1
+ 0 5
= 6502 6503
imp 6504 89
all 6505
imp 6506 89
= 143 0
imp 6508 89
all 6509
imp 6510 89
imp 6507 6511
+ 717 5
+ 6513 1
= 6514 18
imp 6515 89
all 6516
imp 6517 89
= 4463 17
imp 6519 89
all 6520
imp 6521 89
imp 6518 6522
all 6523
spec 181 17 1160
spec 6524 0 6525
spec 6512 127 6526
= 6482 6497
imp 6528 89
all 6529
imp 6530 89
= 6496 6481
imp 6532 89
all 6533
imp 6534 89
+ 142 717
+ 6536 1
+ 717 142
= 6537 6538
imp 6539 89
all 6540
imp 6541 89
+ 6538 1
= 6543 5
imp 6544 89
all 6545
imp 6546 89
= 6537 5
imp 6548 89
all 6549
imp 6550 89
imp 6547 6551
imp 6542 6552
+ 0 127
+ 717 998
+ 6555 1
= 6556 17
imp 6557 89
all 6558
imp 6559 89
= 6556 5
imp 6561 89
all 6562
imp 6563 89
imp 123 6564
imp 6560 6565
all 6566
+ 17 127
spec 140 6568 1160
spec 6567 6473 6569
spec 6553 6554 6570
= 6568 6473
= 6495 1
imp 6573 6551
spec 125 6568 1160
spec 6574 6473 6575
= 1 6481
spec 5613 17 5614
refl 6473
law 6579
subst 6577 6473 6568 6578 6580
mp 6572 6576 6581
mp 6535 6571 6582
= 143 6497
imp 6584 89
all 6585
imp 6586 89
= 6543 717
imp 6588 89
all 6589
imp 6590 89
= 4463 5
imp 6592 89
all 6593
imp 6594 89
imp 6595 6547
imp 6591 6596
+ 998 717
+ 6598 1
= 6599 17
imp 6600 89
all 6601
imp 6602 89
= 6599 5
imp 6604 89
all 6605
imp 6606 89
imp 123 6607
imp 6603 6608
all 6609
spec 140 6473 1160
spec 6610 127 6611
spec 6597 6554 6612
mp 6486 6613 1160
= 127 6554
imp 1330 6595
spec 125 127 1160
spec 6616 6554 6617
= 1 6497
spec 3 127 1160
refl 6554
law 6621
subst 6619 6554 127 6620 6622
mp 6615 6618 6623
mp 6587 6614 6624
mp 6531 6583 6625
mp 6501 6527 6626
mp 6493 6494 6627
mp 623 6489 6628
intro 6629
= 4221 142
imp 6631 89
all 6632
imp 6633 89
= 6482 718
imp 6635 89
all 6636
imp 6637 89
= 6543 1380
imp 6639 89
all 6640
imp 6641 89
+ 1380 1
= 6643 5
imp 6644 89
all 6645
imp 6646 89
imp 6647 6547
imp 6642 6648
spec 6610 753 6611
spec 6649 127 6650
= 6473 753
= 6481 1
imp 6653 6547
spec 125 6473 1160
spec 6654 753 6655
= 1 718
refl 753
law 6658
subst 6657 753 6473 1160 6659
mp 6652 6656 6660
mp 6638 6651 6661
= 4005 142
imp 6663 89
all 6664
imp 6665 89
= 4221 1310
imp 6667 89
all 6668
imp 6669 89
* 998 127
= 6643 6671
imp 6672 89
all 6673
imp 6674 89
+ 6671 1
= 6676 5
imp 6677 89
all 6678
imp 6679 89
imp 6680 6647
imp 6675 6681
+ 5594 1
= 6683 17
imp 6684 89
all 6685
imp 6686 89
= 6683 5
imp 6688 89
all 6689
imp 6690 89
imp 123 6691
imp 6687 6692
all 6693
spec 140 753 1160
spec 6694 751 6695
spec 6682 127 6696
= 4463 717
imp 6698 89
all 6699
imp 6700 89
= 4468 998
imp 6702 89
all 6703
imp 6704 89
= 6643 3106
imp 6706 89
all 6707
imp 6708 89
imp 123 6709
imp 6705 6710
= 6226 1382
imp 6712 89
all 6713
imp 6714 89
+ 5764 1
= 6716 3797
imp 6717 89
all 6718
imp 6719 89
imp 123 6720
imp 6715 6721
all 6722
= 6281 127
imp 6724 89
all 6725
imp 6726 89
+ 5937 1
= 6728 163
imp 6729 89
all 6730
imp 6731 89
imp 123 6732
imp 6727 6733
all 6734
all 6735
spec 172 142 1160
spec 6736 142 6737
spec 6723 1 6738
spec 6711 5 6739
spec 107 142 1160
mp 6701 6740 6741
imp 136 89
= 8 127
imp 6744 89
all 6745
imp 6746 89
imp 6743 6747
spec 221 5 1160
spec 6748 1 6749
mp 215 6750 1160
mp 219 6742 6751
mp 6670 6697 6752
= 751 127
= 1310 1
imp 6755 6680
spec 125 751 1160
spec 6756 127 6757
mp 6754 6758 1160
mp 6666 6753 6759
mp 6634 6662 6760
mp 6486 6630 6761
mp 6480 1160 6762
intro 6763
= 1604 142
imp 6765 89
all 6766
imp 6767 89
spec 6766 1 1160
= 3778 6481
+ 1 3106
= 6771 4599
= 3106 142
imp 6772 6773
+ 1 5764
= 6775 13
= 5764 5
imp 6776 6777
all 6778
spec 46 720 1160
spec 6779 127 6780
spec 6774 142 6781
= 5259 1
+ 1310 720
+ 6671 3106
= 6785 1
* 717 25
* 998 150
= 6788 1
= 6788 1604
refl 6787
law 6791
subst 6790 25 5 1160 6792
subst 6789 718 6481 1160 6793
= 1 6788
* 998 128
+ 6671 1604
= 6796 6797
* 1382 8
+ 3797 3676
= 6799 6800
all 6801
spec 74 717 1160
spec 6802 17 6803
spec 6798 1 6804
subst 6795 6787 6784 6805 6792
subst 6786 6787 6481 6794 6806
= 5259 6771
= 1 6671
refl 1310
law 6810
subst 6809 1310 142 1160 6811
refl 3778
law 6813
subst 6808 142 1310 6812 6814
subst 6783 6784 6481 6807 6815
mp 6770 6782 6816
mp 6477 6769 6817
intro 6818
mp 6768 1160 6819
intro 6820
gen 6821
mp 122 1160 6822
intro 6823
dne 6824
mp 6480 1160 6825
intro 6826
mp 215 6764 6827
intro 6828
dne 6829
mp 6480 1160 6830
intro 6831
gen 6832
mp 6476 1160 6833
intro 6834
dne 6835
mp 2568 1160 6836
intro 6837
gen 6838
mp 345 1160 6839
intro 6840
dne 6841
intro 6842
intro 6843
gen 6844
gen 6845
gen 6846
mp 699 6472 6847
intro 6848
mp 674 1160 1160
intro 6850
intro 6851
mp 676 1160 6852
intro 6853
dne 6854
mp 275 1160 1160
intro 6856
intro 6857
mp 673 6855 6858
intro 6859
dne 6860
mp 275 1160 6861
mp 676 1160 2611
intro 6863
dne 6864
mp 518 1160 6865
imp 668 518
imp 791 6867
all 6868
imp 6869 89
imp 2078 6870
imp 6871 89
imp 6872 89
imp 2582 6873
mp 6872 1160 1160
intro 6875
intro 6876
mp 6874 1160 6877
intro 6878
dne 6879
mp 6869 1160 1160
intro 6881
intro 6882
mp 6871 6880 6883
intro 6884
dne 6885
spec 6868 1 6886
mp 668 6887 1160
mp 518 6888 1160
intro 6889
intro 6890
gen 6891
mp 680 6866 6892
intro 6893
mp 683 6862 6894
intro 6895
intro 6896
gen 6897
gen 6898
gen 6899
mp 690 6849 6900
intro 6901
imp 641 89
all 6903
imp 6904 89
imp 4001 89
all 6906
imp 6907 89
spec 6906 1 1160
imp 825 4001
imp 886 4028
all 6911
imp 4124 4055
all 6913
all 6914
spec 645 127 1160
spec 6915 17 6916
spec 6912 5 6917
spec 6910 1 6918
mp 613 6919 1160
mp 641 6909 6920
intro 6921
mp 6908 1160 6922
intro 6923
gen 6924
mp 615 1160 6925
intro 6926
dne 6927
mp 6905 1160 6928
intro 6929
gen 6930
mp 618 5053 6931
intro 6932
dne 6933
mp 662 1160 6934
intro 6935
= 5 5
imp 206 6937
+ 59 17
= 6939 17
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 201 6944
imp 6945 89
imp 254 6946
imp 6947 89
imp 6938 6948
imp 6949 89
spec 660 5 1160
intro 1407
mp 6938 1160 6952
mp 6947 6953 5116
intro 6954
mp 6950 6951 6955
intro 6956
mp 662 1160 6957
intro 6958
mp 207 6936 6959
intro 6960
dne 6961
gen 6962
gen 6963
mp 664 6902 6964
intro 6965
mp 625 1160 5145
mp 608 1160 5139
spec 632 5 1160
mp 612 1160 4139
intro 6970
dne 6971
mp 610 6969 6972
intro 6973
mp 634 6968 6974
intro 6975
intro 6976
mp 638 6967 6977
intro 6978
intro 6979
gen 6980
gen 6981
gen 6982
gen 6983
mp 646 6966 6984
intro 6985
spec 580 1 1160
mp 254 6987 1160
imp 3912 89
all 6989
imp 6990 89
imp 3925 89
all 6992
imp 6993 89
subst 523 5 208 1160 1407
+ 4500 5
= 6996 142
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 2030 7001
imp 7002 89
imp 7003 89
all 7004
spec 603 1 1160
spec 602 17 7006
+ 4512 1
= 7008 717
imp 7009 89
imp 3555 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
= 7 848
imp 7019 89
all 7020
imp 7021 89
+ 853 1
= 7023 998
imp 7024 89
imp 7022 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
spec 7031 1 1160
imp 2696 6998
imp 7035 89
spec 7013 5 1160
mp 2696 1160 1160
mp 6997 7038 1160
intro 7039
mp 7036 7037 7040
intro 7041
mp 7015 7034 7042
intro 7043
mp 7033 1160 7044
intro 7045
gen 7046
mp 6999 1160 7047
intro 7048
dne 7049
intro 7050
mp 7000 1160 1160
intro 7052
intro 7053
mp 7002 1160 7054
intro 7055
dne 7056
mp 7000 7051 7057
intro 7058
mp 2030 1160 1160
intro 7060
intro 7061
mp 7002 1160 7062
intro 7063
dne 7064
mp 2030 7059 7065
intro 7066
mp 7003 7067 1160
mp 7018 1160 7068
intro 7069
gen 7070
mp 7005 7007 7071
intro 7072
dne 7073
subst 6994 208 5 6995 7074
mp 6991 1160 7075
intro 7076
gen 7077
mp 211 6988 7078
intro 7079
dne 7080
intro 7081
gen 7082
gen 7083
mp 622 6986 7084
intro 7085
= 592 183
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 590 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 602 7096
all 7097
= 6996 0
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 2030 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
ind 602
+ 58 0
= 7110 0
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 585 7115
imp 7116 89
spec 7106 0 1160
spec 585 1 1160
mp 585 1160 7119
* 208 0
+ 7121 0
= 7122 0
spec 7112 0 1160
* 6 0
+ 7125 0
= 7126 1
mul0 208
law 7128
add0 7121
law 7130
subst 7127 7121 0 7129 7131
mp 7123 7124 7132
intro 7133
mp 7114 7120 7134
intro 7135
mp 7117 7118 7136
intro 7137
mp 7108 7109 7138
+ 856 5
= 7140 406
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 3555 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
mp 596 1160 1160
intro 7151
intro 7152
mp 598 1160 7153
intro 7154
dne 7155
* 848 1
+ 7157 5
= 7158 446
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7022 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
= 6 406
imp 7169 89
s 183
+ 7171 1
= 7172 446
imp 7173 89
all 7174
imp 7175 89
+ 856 183
= 7177 406
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
spec 7166 6 1160
= 184 446
imp 7186 89
all 7187
imp 7188 89
imp 1231 89
= 412 5
imp 7191 89
all 7192
imp 7193 89
imp 7190 7194
imp 1220 7195
spec 225 6 1160
spec 7196 406 7197
mp 7189 7198 1160
mp 7170 7199 1160
mp 7176 1160 7200
+ 591 6
= 7202 183
spec 7179 1 1160
+ 853 183
= 7205 1
s 592
+ 853 17
s 7208
= 7209 208
refl 7207
law 7211
subst 7210 592 17 1160 7212
addS 591 5
law 7214
subst 7206 7207 183 7213 7215
mp 7203 7204 7216
intro 7217
mp 7181 7201 7218
intro 7219
mp 7184 7185 7220
intro 7221
mp 7168 1160 7222
intro 7223
+ 856 0
= 7225 406
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 4418 7230
imp 7231 89
spec 7166 0 1160
spec 585 127 1160
mp 4418 1160 7234
* 406 208
+ 7236 0
= 7237 183
spec 7227 208 1160
+ 4930 0
= 7240 1
+ 591 406
= 4773 1
+ 64 1
+ 64 183
= 7244 7245
= 1 446
= 1 183
refl 6
law 7249
subst 7248 6 406 1160 7250
refl 406
law 7252
subst 7247 406 6 7251 7253
+ 58 6
refl 7255
law 7256
subst 7246 6 406 7254 7257
subst 7243 7202 183 7216 7258
mulS 406 1
law 7260
add0 7236
law 7262
subst 7241 7236 7242 7261 7263
subst 7241 7242 183 7259 7264
mp 7238 7239 7265
intro 7266
mp 7229 7235 7267
intro 7268
mp 7232 7233 7269
intro 7270
mp 7168 1160 7271
intro 7272
mp 7170 7224 7273
intro 7274
dne 7275
mp 7168 1160 7276
intro 7277
gen 7278
mp 595 7156 7279
intro 7280
dne 7281
intro 7282
mp 590 1160 1160
intro 7284
intro 7285
mp 598 1160 7286
intro 7287
dne 7288
mp 590 7283 7289
mp 7150 1160 7290
intro 7291
gen 7292
mp 601 1160 7293
intro 7294
dne 7295
intro 7296
gen 7297
mp 7098 7139 7298
gen 7299
mp 604 7086 7300
intro 7301
gen 5135
mp 586 7302 7303
intro 7304
spec 213 1 1160
mp 207 7306 5114
intro 7307
gen 7308
mp 581 7305 7309
intro 7310
mp 102 1160 3221
spec 92 1 1160
mp 92 1160 7313
intro 1160
intro 7315
gen 7316
mp 572 7314 7317
intro 7318
mp 575 7312 7319
intro 7320
gen 7321
mp 579 7311 7322
intro 7323
spec 229 1 1160
spec 228 0 7325
mp 567 7326 1160
mp 112 7327 1177
intro 7328
gen 7329
mp 569 7324 7330
intro 7331
= 753 820
imp 7333 89
all 7334
imp 7335 89
* 127 64
= 7337 69
spec 7334 64 1160
* 142 1631
= 7340 1
* 342 5
* 751 17
= 7343 1913
refl 7342
law 7345
subst 7344 342 17 1160 7346
= 1 7343
spec 1533 5 1539
subst 7348 7342 7337 7349 7346
subst 7341 7342 69 7347 7350
mp 7338 7339 7351
intro 7352
mp 7336 1160 7353
intro 7354
gen 7355
mp 345 1160 7356
intro 7357
dne 7358
intro 7359
gen 7360
gen 7361
gen 7362
mp 564 7332 7363
intro 7364
imp 329 555
all 7366
all 7367
imp 2030 555
spec 7367 208 1160
spec 7369 1 7370
mp 2026 7371 2034
gen 7372
intro 7373
all 7369
imp 7367 7375
all 7376
imp 2044 555
all 7378
ind 7367
mp 7379 7380 2067
spec 340 1 1160
= 51 1
imp 7383 89
imp 7384 271
imp 254 7385
spec 225 51 1160
spec 7386 1 7387
mp 254 7388 1832
refl 51
law 7390
subst 276 51 1 1160 7391
mp 276 1160 7392
intro 7393
mp 7384 7389 7394
mp 271 7382 7395
mp 285 7396 1160
imp 2072 89
imp 608 555
spec 7399 1 1160
mp 329 7400 1160
imp 271 7384
spec 204 51 1160
spec 7402 1 7403
mp 271 7404 1160
subst 278 1 51 1160 1412
mp 7383 7405 7406
intro 7407
mp 277 7401 7408
imp 668 89
imp 284 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
spec 7413 1 1160
imp 350 308
imp 2078 7417
spec 354 1 1160
spec 353 5 7419
spec 7418 17 7420
mp 275 7421 1160
mp 2078 7422 1160
mp 518 2617 7423
intro 7424
mp 2070 7416 7425
intro 7426
intro 7427
mp 550 1160 6858
intro 7429
dne 7430
mp 275 7428 7431
intro 7432
mp 550 1160 2619
intro 7434
dne 7435
mp 284 7433 7436
intro 7437
mp 551 7438 1160
mp 7415 1160 7439
intro 7440
gen 7441
mp 553 7409 7442
intro 7443
dne 7444
intro 7445
mp 329 1160 1160
intro 7447
intro 7448
mp 331 1160 7449
intro 7450
dne 7451
mp 329 7446 7452
intro 7453
mp 271 1160 1160
intro 7455
intro 7456
mp 331 1160 7457
intro 7458
dne 7459
mp 271 7454 7460
intro 7461
mp 332 1160 1160
intro 7463
intro 7464
mp 334 1160 7465
intro 7466
dne 7467
mp 332 7462 7468
intro 7469
mp 334 1160 6858
intro 7471
dne 7472
mp 275 7470 7473
intro 7474
mp 335 7475 1160
mp 7398 1160 7476
intro 7477
gen 7478
mp 337 7397 7479
intro 7480
dne 7481
mp 554 1160 7482
intro 7483
imp 92 89
imp 284 7485
imp 7486 89
spec 552 1 1160
mp 92 2617 7313
intro 7489
mp 7487 7488 7490
intro 7491
mp 554 1160 7492
intro 7493
mp 285 7484 7494
intro 7495
dne 7496
mp 554 1160 7497
intro 7498
* 266 1
= 7500 5
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 549 7505
imp 7506 89
spec 552 266 1160
mp 549 1160 1160
spec 102 266 1160
subst 7504 0 1 1413 7510
mp 7504 7509 7511
intro 7512
mp 7507 7508 7513
intro 7514
mp 554 1160 7515
intro 7516
mp 207 7499 7517
intro 7518
dne 7519
intro 7520
intro 7521
imp 819 555
spec 7523 1 1160
mp 608 7524 2705
intro 7525
gen 7526
mp 7367 7522 7527
intro 7528
gen 7529
intro 7530
gen 7531
mp 7377 7381 7532
mp 7368 7374 7533
mp 556 7365 7534
intro 7535
= 8 51
imp 7537 89
all 7538
imp 7539 89
imp 542 89
imp 7540 7541
imp 271 7542
all 7543
s 266
+ 7545 1
* 266 266
= 7546 7547
imp 7548 89
all 7549
imp 7550 89
= 7546 380
imp 7552 89
all 7553
imp 7554 89
imp 219 7541
imp 271 7556
all 7557
imp 7558 549
imp 7555 7559
imp 538 7560
spec 533 266 1160
spec 7561 51 7562
+ 266 0
= 7564 266
spec 536 0 1160
= 7564 1
+ 51 51
= 1 7568
= 7568 1
s 2272
= 7571 208
refl 7571
law 7573
subst 7572 2272 51 2276 7574
addS 51 0
law 7576
subst 7570 7571 266 7575 7577
refl 7568
law 7579
subst 7569 7568 266 7578 7580
refl 266
law 7582
subst 543 266 7568 7581 7583
+ 7568 0
add0 7568
law 7586
+ 1 0
= 7564 7588
refl 7564
law 7590
subst 7589 266 7568 7581 7591
subst 7567 7585 7568 7587 7592
subst 7567 7568 266 7584 7593
mp 7565 7566 7594
intro 7595
mp 538 7563 7596
+ 7545 51
= 7598 7547
spec 7549 51 1160
= 7598 1
+ 51 7568
+ 51 7602
= 1 7547
= 7547 1
* 7568 7568
= 7606 1
+ 7568 7568
+ 7568 1
+ 51 246
= 7609 7610
+ 51 5
+ 7612 1
+ 51 8
= 7613 7614
all 7615
spec 23 51 1160
spec 7616 51 7617
spec 7611 7568 7618
* 51 7568
+ 7620 7620
= 7621 1
+ 7568 7620
= 7623 7609
= 7620 1
+ 362 362
= 7626 1
+ 51 362
= 7628 246
spec 56 51 1160
refl 7628
law 7631
subst 7629 362 51 7630 7632
+ 1 362
= 7626 7634
refl 7626
law 7636
subst 7635 362 51 7630 7637
subst 7627 7628 7568 7633 7638
* 51 246
+ 362 55
= 7640 7641
* 51 8
+ 2127 55
= 7643 7644
all 7645
spec 74 51 1160
spec 7646 51 7647
spec 7642 51 7648
subst 7625 7626 7568 7639 7649
refl 7623
law 7651
subst 7624 7620 7568 7650 7652
+ 1 7620
= 7621 7654
refl 7621
law 7656
subst 7655 7620 7568 7650 7657
subst 7622 7623 7608 7653 7658
* 7568 1
+ 55 55
= 7660 7661
* 7612 1
+ 55 59
= 7663 7664
all 7665
spec 80 51 1160
spec 7666 51 7667
spec 7662 7568 7668
subst 7607 7621 7608 7659 7669
subst 7607 7608 7603 7619 7670
* 7568 266
= 7672 7660
refl 7672
law 7674
subst 7673 266 7568 7581 7675
* 1 266
= 7547 7677
refl 7547
law 7679
subst 7678 266 7568 7581 7680
subst 7605 7672 7606 7676 7681
subst 7605 7606 7603 7671 7682
subst 7604 7547 7603 7683 7680
+ 7602 51
= 7685 1
+ 7568 51
+ 51 7687
= 7688 246
spec 7611 51 7618
refl 7688
law 7691
subst 7689 7687 7602 7690 7692
+ 7602 1
+ 51 7609
= 7694 7695
spec 7616 7568 7617
spec 7696 51 7697
subst 7686 7688 7603 7693 7698
+ 1 51
= 7598 7700
= 7545 1
s 7568
= 1 7687
= 7687 1
s 7585
= 7706 208
refl 7706
law 7708
subst 7707 7585 7568 7587 7709
addS 7568 0
law 7711
subst 7705 7706 7703 7710 7712
refl 7687
law 7714
subst 7704 7687 7703 7713 7715
= 7545 208
refl 7545
law 7718
subst 7717 266 7568 7581 7719
subst 7702 7703 7687 7716 7720
subst 7702 7687 7602 7690 7721
refl 7598
law 7723
subst 7701 7545 7602 7722 7724
subst 7601 7685 7603 7699 7725
subst 7601 7603 7547 7684 7726
mp 7599 7600 7727
intro 7728
mp 7551 7597 7729
= 267 51
imp 7731 89
all 7732
imp 7733 89
spec 196 51 1160
imp 123 271
imp 440 7736
all 7737
spec 140 266 1160
spec 7738 1 7739
spec 7737 51 7740
mp 271 7741 1160
mp 7540 7742 1160
mp 7734 7735 7743
intro 7744
intro 7745
intro 7746
gen 7747
mp 7544 7730 7748
mp 549 7536 7749
intro 7750
= 386 142
imp 7752 89
all 7753
imp 7754 89
= 447 380
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7755 7760
imp 7761 89
imp 7762 123
all 7763
imp 7764 519
imp 271 7765
all 7766
imp 7767 89
imp 440 7768
imp 7769 89
imp 529 7770
imp 7770 529
imp 7772 89
imp 7771 7773
spec 513 5 1160
mp 7772 1160 1160
intro 7776
intro 7777
mp 7774 7775 7778
intro 7779
dne 7780
mp 440 1160 1160
imp 6747 7410
imp 271 7783
spec 7784 1 1160
mp 271 7785 1160
imp 1220 89
imp 7787 6747
spec 375 5 1160
spec 7788 1 7789
imp 7762 89
all 7791
spec 428 17 1160
= 447 142
imp 7794 89
all 7795
imp 7796 89
spec 196 127 1160
* 406 406
+ 7799 1
= 7800 142
imp 7801 89
all 7802
imp 7803 89
= 447 7799
imp 7805 89
all 7806
imp 7807 89
* 446 446
= 4507 7809
imp 7810 89
all 7811
imp 7812 89
+ 7809 1
= 7814 5
imp 7815 89
all 7816
imp 7817 89
imp 7818 4667
imp 7813 7819
= 4563 17
imp 7821 89
all 7822
imp 7823 89
= 4563 5
imp 7825 89
all 7826
imp 7827 89
imp 123 7828
imp 7824 7829
all 7830
spec 140 406 1160
spec 7831 1245 7832
spec 7820 127 7833
mp 7808 7834 1160
= 7800 377
imp 7836 89
all 7837
imp 7838 89
= 7814 478
imp 7840 89
all 7841
imp 7842 89
= 479 5
imp 7844 89
all 7845
imp 7846 89
imp 7847 7818
imp 7843 7848
* 848 848
+ 7850 1
= 7851 17
imp 7852 89
all 7853
imp 7854 89
= 7851 5
imp 7856 89
all 7857
imp 7858 89
imp 123 7859
imp 7855 7860
all 7861
spec 140 1245 1160
spec 7862 1089 7863
spec 7849 127 7864
= 447 17
imp 7866 89
all 7867
imp 7868 89
= 7814 69
imp 7870 89
all 7871
imp 7872 89
imp 4422 7873
imp 7869 7874
= 4507 127
imp 7876 89
all 7877
imp 7878 89
= 4814 163
imp 7880 89
all 7881
imp 7882 89
imp 123 7883
imp 7879 7884
all 7885
= 4563 127
imp 7887 89
all 7888
imp 7889 89
= 4885 163
imp 7891 89
all 7892
imp 7893 89
imp 123 7894
imp 7890 7895
all 7896
all 7897
spec 172 183 1160
spec 7898 1 7899
spec 7886 183 7900
spec 7875 1 7901
imp 136 4422
imp 451 7903
= 4507 17
imp 7905 89
all 7906
imp 7907 89
imp 123 4667
imp 7908 7909
all 7910
spec 140 183 1160
spec 7911 5 7912
spec 7904 1 7913
mp 2054 7914 1160
= 386 717
imp 7916 89
all 7917
imp 7918 89
= 4507 380
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7919 7924
imp 7925 89
imp 7926 136
spec 7927 1 1160
mp 7762 7928 1160
mp 123 7915 7929
mp 1220 7902 7930
mp 1220 7931 7930
mp 7839 7865 7932
mp 7755 1160 1160
intro 7934
intro 7935
mp 7761 1160 7936
intro 7937
dne 7938
mp 7755 7933 7939
mp 7804 7835 7940
mp 7797 7798 7941
mp 89 1160 7942
intro 7943
gen 7944
mp 7792 7793 7945
intro 7946
dne 7947
intro 7948
mp 373 7790 7949
mp 219 7786 7950
mp 518 7951 1160
intro 7952
intro 7953
intro 7954
gen 7955
mp 7767 7782 7956
intro 7957
mp 7770 7781 7958
intro 7959
intro 7960
intro 7961
gen 7962
gen 7963
mp 534 7751 7964
intro 7965
mp 283 1160 7457
intro 7967
dne 7968
mp 271 1160 7969
imp 495 89
all 7971
spec 428 5 1160
imp 2183 89
imp 1220 285
imp 2136 7975
imp 350 7976
spec 444 5 1160
spec 7977 17 7978
mp 2078 7979 1160
mp 440 7980 1160
imp 201 1220
imp 4484 7982
imp 123 4422
imp 7869 7984
all 7985
spec 140 6 1160
spec 7986 208 7987
spec 7983 17 7988
imp 136 2700
spec 190 5 1160
spec 7990 1 7991
imp 7762 136
spec 7993 1 1160
mp 495 7994 1160
mp 123 7992 7995
mp 188 7989 7996
imp 7762 819
spec 476 17 1160
mp 2136 7999 2189
spec 7998 1 8000
mp 495 8001 1160
mp 608 7997 8002
mp 2687 7981 8003
mp 7974 8004 1160
mp 89 1160 8005
intro 8006
gen 8007
mp 7972 7973 8008
intro 8009
dne 8010
intro 8011
intro 8012
intro 8013
gen 8014
mp 505 7970 8015
intro 8016
intro 8017
mp 509 1160 8018
mp 271 7382 1160
mp 285 8020 1160
imp 7926 123
all 8022
imp 8023 7410
imp 271 8024
spec 8025 1 1160
spec 313 1 1160
spec 312 17 8027
= 64 17
spec 516 5 1160
= 1631 1
= 1 69
= 70 1913
spec 66 5 1160
spec 8033 1 8034
refl 59
law 8036
subst 8032 59 64 8035 8037
subst 8031 59 17 1160 8038
mp 8029 8030 8039
intro 8040
mp 518 8028 8041
mp 2136 2289 1160
mp 629 2263 8043
mp 1762 8044 1721
intro 8045
mp 984 8042 8046
mp 206 8047 1191
intro 8048
mp 1172 1178 8049
mp 254 7388 8050
imp 1220 889
spec 204 5 1160
spec 8052 17 8053
mp 2687 8054 1160
spec 53 5 1160
subst 3490 51 1 7406 8056
subst 8032 59 5 8057 8037
subst 888 59 17 1160 8058
mp 926 8055 8059
intro 8060
mp 276 8061 7392
intro 8062
mp 7384 8051 8063
mp 271 8026 8064
= 479 142
imp 8066 89
all 8067
imp 8068 89
+ 1606 1
= 8070 717
imp 8071 89
all 8072
imp 8073 89
imp 8074 7927
= 479 998
imp 8076 89
all 8077
imp 8078 89
= 386 998
imp 8080 89
all 8081
imp 8082 89
= 4563 380
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8083 8088
imp 8089 89
imp 8090 123
imp 8079 8091
all 8092
spec 499 127 1160
spec 8093 5 8094
spec 8075 1 8095
all 823
imp 8097 89
= 479 820
imp 8099 89
all 8100
imp 8101 89
= 8070 872
imp 8103 89
all 8104
imp 8105 89
= 4103 5
imp 8107 89
all 8108
imp 8109 89
= 8070 5
imp 8111 89
all 8112
imp 8113 89
imp 8110 8114
imp 8106 8115
+ 1610 1
= 8117 17
imp 8118 89
all 8119
imp 8120 89
= 8117 5
imp 8122 89
all 8123
imp 8124 89
imp 123 8125
imp 8121 8126
all 8127
spec 140 377 1160
spec 8128 69 8129
spec 8116 127 8130
= 128 142
imp 8132 89
all 8133
imp 8134 89
= 8070 751
imp 8136 89
all 8137
imp 8138 89
imp 136 8139
imp 8135 8140
= 143 717
imp 8142 89
all 8143
imp 8144 89
= 162 718
imp 8146 89
all 8147
imp 8148 89
imp 123 8149
imp 8145 8150
all 8151
= 4005 163
imp 8153 89
all 8154
imp 8155 89
imp 123 8156
imp 4467 8157
all 8158
all 8159
spec 172 5 1160
spec 8160 17 8161
spec 8152 5 8162
spec 8141 5 8163
imp 132 89
imp 3565 89
imp 8166 3538
spec 221 17 1160
spec 8167 5 8168
mp 8165 8169 1160
mp 965 8164 8170
mp 2132 8171 2216
mp 8102 8131 8172
= 69 127
imp 2201 8110
spec 125 69 1160
spec 8175 127 8176
mp 8174 8177 1160
mp 8098 8173 8178
mp 8069 8096 8179
mp 7762 8180 1160
intro 8181
gen 8182
mp 7764 8065 8183
mp 518 8184 8041
mp 89 1160 8185
intro 8186
all 7993
spec 8025 5 1160
mp 440 8189 1160
= 8070 142
imp 8191 89
all 8192
imp 8193 89
= 8117 717
imp 8195 89
all 8196
imp 8197 89
imp 7926 3565
imp 8198 8199
spec 8093 17 8094
spec 8200 1 8201
= 8070 820
imp 8203 89
all 8204
imp 8205 89
= 8117 872
imp 8207 89
all 8208
imp 8209 89
imp 8110 8125
imp 8210 8211
+ 2248 1
= 8213 17
imp 8214 89
all 8215
imp 8216 89
= 8213 5
imp 8218 89
all 8219
imp 8220 89
imp 123 8221
imp 8217 8222
all 8223
spec 140 478 1160
spec 8224 69 8225
spec 8212 127 8226
= 143 142
imp 8228 89
all 8229
imp 8230 89
= 8117 751
imp 8232 89
all 8233
imp 8234 89
imp 3565 8235
imp 8231 8236
= 4005 718
imp 8238 89
all 8239
imp 8240 89
imp 123 8241
imp 6701 8242
all 8243
= 4468 127
imp 8245 89
all 8246
imp 8247 89
= 6643 163
imp 8249 89
all 8250
imp 8251 89
imp 123 8252
imp 8248 8253
all 8254
all 8255
spec 172 17 1160
spec 8256 17 8257
spec 8244 17 8258
spec 8237 5 8259
spec 107 17 1160
mp 3437 8260 8261
mp 132 8262 1160
mp 8206 8227 8263
mp 8098 8264 8178
mp 8194 8202 8265
mp 7762 8266 1160
intro 8267
gen 8268
mp 8188 8190 8269
mp 2078 8270 1160
mp 89 1160 8271
intro 8272
mp 215 8187 8273
intro 8274
dne 8275
mp 89 1160 8276
intro 8277
gen 8278
mp 274 1160 8279
intro 8280
dne 8281
intro 8282
mp 329 8283 7452
intro 8284
mp 271 8285 7460
intro 8286
mp 332 8287 7468
intro 8288
mp 275 8289 7473
intro 8290
mp 335 8291 1160
mp 89 1160 8292
intro 8293
gen 8294
mp 337 8021 8295
intro 8296
dne 8297
intro 8298
dne 8299
intro 8300
mp 505 1160 1160
intro 8302
intro 8303
mp 507 1160 8304
intro 8305
dne 8306
mp 505 8301 8307
intro 8308
mp 507 1160 7457
intro 8310
dne 8311
mp 271 8309 8312
intro 8313
mp 508 8314 1160
intro 8315
mp 510 8019 8316
intro 8317
gen 8318
mp 514 7966 8319
intro 8320
spec 375 1 1160
spec 374 5 8322
= 488 127
imp 8324 89
all 8325
imp 8326 89
spec 196 17 1160
+ 380 1
= 8329 127
imp 8330 89
all 8331
imp 8332 89
= 447 1245
imp 8334 89
all 8335
imp 8336 89
+ 1245 1
= 8338 5
imp 8339 89
all 8340
imp 8341 89
imp 8342 4422
imp 8337 8343
spec 7911 1141 7912
spec 8344 17 8345
mp 492 1160 1160
intro 8347
intro 8348
mp 494 1160 8349
intro 8350
dne 8351
mp 492 8346 8352
= 8329 478
imp 8354 89
all 8355
imp 8356 89
= 8338 1606
imp 8358 89
all 8359
imp 8360 89
imp 8114 8342
imp 8361 8362
= 7800 17
imp 8364 89
all 8365
imp 8366 89
= 7800 5
imp 8368 89
all 8369
imp 8370 89
imp 123 8371
imp 8367 8372
all 8373
spec 140 1141 1160
spec 8374 377 8375
spec 8363 17 8376
= 8338 163
imp 8378 89
all 8379
imp 8380 89
imp 201 8381
imp 2687 8382
= 488 142
imp 8384 89
all 8385
imp 8386 89
* 406 17
+ 8388 1
= 8389 751
imp 8390 89
all 8391
imp 8392 89
imp 123 8393
imp 8387 8394
all 8395
* 446 17
+ 8397 1
= 8398 163
imp 8399 89
all 8400
imp 8401 89
imp 123 8402
imp 451 8403
all 8404
all 8405
spec 172 208 1160
spec 8406 5 8407
spec 8396 208 8408
spec 8383 5 8409
mp 329 8410 1160
mp 329 8411 1160
mp 8357 8377 8412
mp 483 8413 1160
mp 8333 8353 8414
mp 8327 8328 8415
intro 8416
mp 330 8323 8417
intro 8418
intro 8419
gen 8420
gen 8421
gen 8422
mp 500 8321 8423
intro 8424
imp 495 608
imp 2136 8426
spec 473 5 1160
spec 8427 1 8428
mp 440 8429 1160
mp 405 8430 1160
intro 8431
gen 8432
intro 8433
gen 8434
mp 477 8425 8435
intro 8436
imp 6743 608
spec 371 5 1160
spec 8438 1 8439
= 184 17
imp 8441 89
all 8442
imp 8443 89
spec 196 5 1160
= 479 17
imp 8446 89
all 8447
imp 8448 89
= 184 478
imp 8450 89
all 8451
imp 8452 89
= 488 1606
imp 8454 89
all 8455
imp 8456 89
imp 8114 1220
imp 8457 8458
spec 7986 377 7987
spec 8459 5 8460
spec 469 5 1160
mp 440 8462 1160
mp 8453 8461 8463
= 479 377
imp 8465 89
all 8466
imp 8467 89
= 8070 478
imp 8469 89
all 8470
imp 8471 89
imp 7847 8114
imp 8472 8473
spec 8128 1089 8129
spec 8474 5 8475
= 8070 69
imp 8477 89
all 8478
imp 8479 89
imp 136 8480
imp 132 8481
spec 8160 1 8161
spec 170 5 8483
spec 8482 1 8484
mp 123 8485 1160
mp 123 8486 1160
mp 8468 8476 8487
mp 398 1160 1160
intro 8489
intro 8490
mp 404 1160 8491
intro 8492
dne 8493
mp 398 8488 8494
mp 8449 8464 8495
mp 8444 8445 8496
intro 8497
mp 215 8440 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 474 8437 8503
intro 8504
s 2127
+ 8506 1
= 8507 377
imp 8508 89
all 8509
imp 8510 89
= 7 8506
imp 8512 89
all 8513
imp 8514 89
= 184 2156
imp 8516 89
all 8517
imp 8518 89
= 2157 5
imp 8520 89
all 8521
imp 8522 89
imp 8523 201
imp 8519 8524
s 55
spec 2057 8526 2058
spec 8525 1089 8527
= 208 8526
= 6 1
imp 8530 201
spec 125 208 1160
spec 8531 8526 8532
= 1 8506
= 8506 1
spec 15 1 1160
spec 14 51 8536
+ 5 51
= 1 8538
= 8538 1
s 7588
s 5529
= 8542 208
add0 1
law 8544
refl 8541
law 8546
subst 8543 7588 1 8545 8547
addS 1 0
law 8549
subst 8540 8541 208 8548 8550
refl 7700
law 8552
subst 8539 7700 208 8551 8553
= 8506 208
spec 56 1 1160
refl 8526
law 8557
subst 8555 55 1 8556 8558
subst 8535 208 7700 8554 8559
subst 8535 7700 246 8537 8560
subst 8534 8526 246 8561 8558
subst 8530 7700 246 8537 8554
subst 8530 246 8526 8562 8563
mp 8529 8533 8564
mp 8515 8528 8565
= 2157 478
imp 8567 89
all 8568
imp 8569 89
imp 7847 8523
imp 8570 8571
= 2143 17
imp 8573 89
all 8574
imp 8575 89
= 2143 5
imp 8577 89
all 8578
imp 8579 89
imp 123 8580
imp 8576 8581
all 8582
spec 140 8526 1160
spec 8583 1089 8584
spec 8572 1089 8585
= 2157 69
imp 8587 89
all 8588
imp 8589 89
imp 123 8590
imp 250 8591
imp 440 8592
spec 2174 1 2175
spec 2173 1 8594
spec 8593 1 8595
mp 271 8596 1160
spec 2285 1 2286
mp 2283 8598 2288
mp 271 8599 1160
mp 254 8597 8600
spec 107 1 1160
mp 107 8601 8602
mp 8511 8586 8603
= 1089 1089
= 377 1
imp 8606 7847
spec 125 1089 1160
spec 8607 1089 8608
mp 8605 8609 2737
mp 390 8604 8610
mp 8511 8566 8611
intro 8612
gen 8613
mp 470 8505 8614
intro 8615
= 453 8397
imp 8617 89
all 8618
imp 8619 89
s 3252
+ 8621 1
* 848 127
= 8622 8623
imp 8624 89
all 8625
imp 8626 89
+ 8623 1
= 8628 5
imp 8629 89
all 8630
imp 8631 89
= 8622 5
imp 8633 89
all 8634
imp 8635 89
imp 8632 8636
imp 8627 8637
* 998 142
s 8639
+ 8640 1
= 8641 17
imp 8642 89
all 8643
imp 8644 89
= 8641 5
imp 8646 89
all 8647
imp 8648 89
imp 123 8649
imp 8645 8650
all 8651
s 163
spec 140 8653 1160
spec 8652 4512 8654
spec 8638 70 8655
+ 161 51
+ 8657 1
= 8658 8397
imp 8659 89
all 8660
imp 8661 89
= 453 8657
imp 8663 89
all 8664
imp 8665 89
+ 3252 51
= 8622 8667
imp 8668 89
all 8669
imp 8670 89
+ 8667 1
= 8672 5
imp 8673 89
all 8674
imp 8675 89
imp 8676 8636
imp 8671 8677
+ 163 51
spec 8652 8679 8654
spec 8678 4512 8680
= 8653 8679
= 452 1
imp 8683 8636
spec 125 8653 1160
spec 8684 8679 8685
+ 51 1932
= 1 8657
= 8657 1
+ 1932 51
+ 1017 1
+ 1 1017
= 8691 8692
spec 15 1932 1160
spec 8693 51 8694
= 8657 7700
refl 8679
law 8697
subst 8696 163 1932 3289 8698
subst 8689 8690 8687 8695 8699
subst 8688 8679 8687 8700 8698
s 1932
+ 1017 51
= 1 8703
= 8703 1
+ 1932 0
s 8706
+ 1017 0
s 8708
= 8709 208
add0 1932
law 8711
refl 8707
law 8713
subst 8710 8706 1932 8712 8714
addS 1932 0
law 8716
subst 8705 8707 8702 8715 8717
refl 8690
law 8719
subst 8704 8690 8702 8718 8720
= 452 208
refl 8653
law 8723
subst 8722 163 1932 3289 8724
subst 8683 8702 8690 8721 8725
subst 8683 8690 8687 8695 8726
subst 8683 8687 8679 8701 8727
mp 8682 8686 8728
mp 8666 8681 8729
+ 161 17
+ 8731 1
= 8732 8397
imp 8733 89
all 8734
imp 8735 89
= 8658 8731
imp 8737 89
all 8738
imp 8739 89
+ 3252 127
= 8672 8741
imp 8742 89
all 8743
imp 8744 89
+ 8741 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 8676
imp 8745 8751
+ 8639 51
+ 8753 1
= 8754 17
imp 8755 89
all 8756
imp 8757 89
= 8754 5
imp 8759 89
all 8760
imp 8761 89
imp 123 8762
imp 8758 8763
all 8764
+ 163 5
spec 140 8679 1160
spec 8765 8766 8767
spec 8752 4512 8768
= 162 161
imp 8770 89
all 8771
imp 8772 89
+ 3252 1
= 8774 3252
imp 8775 89
all 8776
imp 8777 89
+ 3252 5
= 8672 8779
imp 8780 89
all 8781
imp 8782 89
imp 254 8783
imp 8778 8784
+ 8639 1
= 8786 8639
imp 8787 89
all 8788
imp 8789 89
+ 8639 17
+ 8791 1
+ 8639 5
= 8792 8793
imp 8794 89
all 8795
imp 8796 89
imp 123 8797
imp 8790 8798
all 8799
* 1382 717
+ 8801 1
= 8802 127
imp 8803 89
all 8804
imp 8805 89
+ 8801 17
+ 8807 1
= 8808 150
imp 8809 89
all 8810
imp 8811 89
imp 123 8812
imp 8806 8813
all 8814
all 8815
spec 159 163 1160
spec 8816 163 8817
spec 8800 51 8818
spec 8785 5 8819
spec 107 163 1160
mp 8773 8820 8821
mp 250 8822 1160
mp 8740 8769 8823
= 8766 4512
= 8731 1
imp 8826 8750
spec 125 8766 1160
spec 8827 4512 8828
+ 5 1932
= 1 8397
= 8397 1
+ 51 127
* 8833 5
+ 51 142
* 8835 17
= 8836 1
+ 2127 163
+ 2155 161
= 8839 1
+ 5 163
+ 17 161
= 8842 25
refl 8841
law 8844
subst 8843 163 1932 3289 8845
+ 1 161
= 8839 8847
refl 8838
law 8849
subst 8848 2127 5 2128 8850
subst 8840 8841 8830 8846 8851
* 8835 1
+ 55 753
= 8853 8854
spec 7666 127 7667
spec 8855 5 8856
subst 8837 8838 8830 8852 8857
= 8397 1913
= 446 1
+ 127 51
spec 5613 51 5614
+ 142 51
= 1 8863
= 8863 1
s 3954
+ 142 0
s 8867
= 8868 208
refl 8866
law 8870
subst 8869 3954 127 3956 8871
addS 127 0
law 8873
subst 8865 8866 406 8872 8874
refl 8861
law 8876
subst 8864 8861 406 8875 8877
subst 8860 8861 8833 8862 8878
refl 4512
law 8880
subst 8859 406 8833 8879 8881
subst 8832 8834 8830 8858 8882
subst 8831 4512 8830 8883 8881
+ 1932 5
spec 8693 5 8694
= 8731 42
refl 8766
law 8888
subst 8887 163 1932 3289 8889
subst 8826 8885 8830 8886 8890
subst 8826 8830 4512 8884 8891
mp 8825 8829 8892
mp 8736 8824 8893
mp 8662 8730 8894
mp 8620 8656 8895
= 4507 142
imp 8897 89
all 8898
imp 8899 89
= 8628 751
imp 8901 89
all 8902
imp 8903 89
imp 136 8904
imp 8900 8905
= 4563 717
imp 8907 89
all 8908
imp 8909 89
= 4885 718
imp 8911 89
all 8912
imp 8913 89
imp 123 8914
imp 8910 8915
all 8916
= 4577 127
imp 8918 89
all 8919
imp 8920 89
= 4966 163
imp 8922 89
all 8923
imp 8924 89
imp 123 8925
imp 8921 8926
all 8927
all 8928
spec 172 406 1160
spec 8929 17 8930
spec 8917 5 8931
spec 8906 1 8932
mp 451 8933 1160
mp 123 8934 1160
mp 8402 8896 8935
intro 8936
intro 8937
intro 8938
gen 8939
gen 8940
gen 8941
gen 8942
mp 464 8616 8943
intro 8944
= 17 51
imp 8946 89
imp 889 285
imp 8947 8948
imp 350 8949
spec 435 5 1160
spec 8950 1 8951
mp 308 8952 1160
= 51 5
spec 7402 5 7403
mp 440 8955 1160
mp 8954 8956 2634
intro 8957
mp 431 8953 8958
spec 8052 1 8053
mp 201 8960 1160
mp 202 8959 8961
intro 8962
intro 8963
intro 8964
gen 8965
gen 8966
mp 445 8945 8967
intro 8968
mp 281 1160 1160
intro 8970
intro 8971
mp 283 1160 8972
intro 8973
dne 8974
spec 280 5 8975
mp 308 8976 1160
mp 431 8977 1160
mp 119 1160 8978
intro 8979
intro 8980
intro 8981
intro 8982
gen 8983
gen 8984
mp 436 8969 8985
intro 8986
= 386 183
imp 8988 89
all 8989
imp 8990 89
= 7172 380
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8991 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 428 9001
all 9002
= 386 0
imp 9004 89
all 9005
imp 9006 89
= 246 380
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9007 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
ind 428
spec 9015 0 1160
mp 369 9019 1160
intro 9020
mp 9017 9018 9021
= 386 446
imp 9023 89
all 9024
imp 9025 89
s 446
+ 9027 1
= 9028 380
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 495 9038
spec 424 5 1160
spec 9039 1 9040
mp 405 9041 1160
mp 422 1160 9042
intro 9043
gen 9044
mp 427 1160 9045
intro 9046
dne 9047
intro 9048
gen 9049
mp 9003 9022 9050
mp 429 8987 9051
intro 9052
= 8329 183
imp 9054 89
all 9055
imp 9056 89
s 6
* 9058 9058
= 7172 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9057 9064
imp 9065 89
spec 420 208 1160
* 7171 7171
= 7 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 8342 9073
imp 9074 89
= 8 1245
imp 9076 89
all 9077
imp 9078 89
= 380 1
imp 9079 9080
imp 8342 9081
spec 229 1141 1160
spec 9082 6 9083
imp 7194 89
= 8 406
imp 9086 89
all 9087
imp 9088 89
imp 9085 9089
spec 375 6 1160
spec 9090 1141 9091
mp 8996 9092 1160
mp 9057 9084 9093
mp 402 1160 1160
intro 9095
intro 9096
mp 404 1160 9097
intro 9098
dne 9099
mp 402 9094 9100
spec 393 208 1160
subst 9075 1141 6 9101 9102
mp 9066 9067 9103
intro 9104
mp 422 1160 9105
intro 9106
spec 420 1 1160
= 25 183
imp 9109 89
all 9110
imp 9111 89
imp 136 7847
imp 483 9113
= 8070 17
imp 9115 89
all 9116
imp 9117 89
imp 123 8114
imp 9118 9119
all 9120
spec 140 1089 1160
spec 9121 5 9122
spec 9114 6 9123
mp 398 9124 8494
spec 117 5 1160
mp 9112 9125 9126
mp 8991 1160 9127
mp 8995 9128 1160
intro 9129
mp 8998 9108 9130
intro 9131
mp 422 1160 9132
intro 9133
mp 8996 9107 9134
intro 9135
dne 9136
intro 9137
gen 9138
gen 9139
mp 425 9053 9140
intro 9141
spec 107 1089 1160
mp 390 1160 9143
spec 384 1 1160
mp 384 9144 9145
intro 9146
gen 9147
mp 394 9142 9148
intro 9149
s 1089
+ 1 1
+ 9151 9152
= 9153 1141
spec 382 9152 1160
+ 5 5
+ 378 9156
= 9157 1
+ 1 1089
+ 1 9159
+ 51 9160
= 1 380
* 246 246
* 7612 7612
= 9164 1
+ 246 9159
spec 7616 1 7617
spec 7615 9159 9167
* 1 246
+ 7640 9169
* 51 7612
* 5 7612
+ 9171 9172
= 9173 1
+ 246 9169
+ 7612 9172
= 9176 7613
= 9172 1
+ 52 1089
* 5 51
+ 9180 377
= 9181 1561
spec 53 1 1160
refl 9179
law 9184
subst 9182 52 1 9183 9185
* 5 246
+ 9180 59
= 9187 9188
spec 74 1 1160
spec 73 51 9190
spec 9189 1 9191
subst 9178 9179 9159 9186 9192
refl 9175
law 9194
subst 9177 9169 9159 9193 9195
+ 1 9172
= 9173 9197
= 9171 1
+ 362 2127
= 9200 1
+ 51 55
+ 51 2127
= 9203 246
refl 9202
law 9205
subst 9204 55 1 8556 9206
+ 1 2127
= 9200 9208
refl 7641
law 9210
subst 9209 362 51 7630 9211
subst 9201 9202 246 9207 9212
spec 7642 1 7648
subst 9199 7641 246 9213 9214
refl 9170
law 9216
subst 9198 7640 246 9215 9217
subst 9174 9175 9166 9196 9218
spec 7666 1 7667
spec 7665 246 9220
subst 9165 9170 9166 9219 9221
subst 9165 9166 9161 9168 9222
* 246 208
* 7612 6
= 9225 7663
refl 9224
law 9227
subst 9226 208 246 8563 9228
* 1 6
= 380 9230
refl 1141
law 9232
subst 9231 208 246 8563 9233
subst 9080 9224 9163 9229 9234
subst 9080 9163 9161 9223 9235
subst 9162 1141 9161 9236 9233
+ 51 1089
+ 9238 9152
+ 51 377
+ 9240 9156
= 9241 1
+ 1089 9152
+ 51 9243
+ 377 9156
+ 51 9245
= 9246 246
= 9245 1
+ 1089 1
+ 1 9249
+ 377 5
+ 5 9251
= 9252 8
= 386 1561
spec 15 1089 1160
spec 9254 1 9255
refl 9250
law 9257
subst 9253 9249 9159 9256 9258
+ 377 8
+ 5 386
= 9260 9261
+ 478 8
+ 5 479
= 9263 9264
all 9265
spec 34 1089 1160
spec 9266 1 9267
spec 9262 1 9268
subst 9248 9250 9160 9259 9269
refl 9244
law 9271
subst 9247 9243 9160 9270 9272
+ 9240 1
+ 51 386
= 9274 9275
spec 7616 1089 7617
spec 9276 9152 9277
subst 9242 9244 9161 9273 9278
+ 1 9156
= 9157 9280
= 378 1
+ 1089 51
spec 9254 51 9255
+ 377 51
= 1 9285
= 9285 1
+ 1089 0
s 9288
s 1340
= 9290 208
add0 1089
law 9292
refl 9289
law 9294
subst 9291 9288 1089 9293 9295
addS 1089 0
law 9297
subst 9287 9289 9151 9296 9298
refl 9283
law 9300
subst 9286 9283 9151 9299 9301
subst 9282 9283 9238 9284 9302
refl 9153
law 9304
subst 9281 9151 9238 9303 9305
subst 9158 9239 9161 9279 9306
subst 9158 9161 1141 9237 9307
mp 9154 9155 9308
intro 9309
gen 9310
mp 385 9150 9311
intro 9312
mp 201 1160 5025
intro 9314
dne 9315
intro 9316
gen 9317
gen 9318
mp 376 9313 9319
intro 9320
spec 225 1 1160
spec 224 5 9322
mp 219 9323 6751
imp 888 136
spec 125 5 1160
spec 9325 1 9326
subst 278 1 5 1160 1412
mp 119 9327 9328
mp 123 1160 9329
intro 9330
mp 286 9324 9331
intro 9332
gen 9333
gen 9334
mp 372 9321 9335
intro 9336
+ 356 0
= 9338 0
spec 359 0 1160
= 9338 1
= 9338 7588
refl 9338
law 9343
subst 9342 356 0 1182 9344
subst 9341 1428 0 1430 9345
mp 9339 9340 9346
intro 9347
mp 361 1160 9348
= 2272 362
spec 364 0 1160
= 2272 1
= 1 362
refl 362
law 9354
subst 9353 362 51 7630 9355
subst 9352 51 362 9356 2276
mp 9350 9351 9357
intro 9358
mp 366 9349 9359
intro 9360
mp 369 9337 9361
intro 9362
= 1532 17
spec 6478 59 1160
* 717 69
= 9366 1
* 1310 5
= 9368 1
= 9368 64
refl 1531
law 9371
subst 9370 751 127 1160 9372
subst 9369 342 17 1160 9373
= 1 9368
* 717 70
= 2097 9376
* 3106 1
* 998 59
= 9378 9379
all 9380
spec 86 142 1160
spec 9381 5 9382
spec 9377 1 9383
subst 9375 1531 1532 9384 9372
subst 9367 1531 17 9374 9385
mp 9364 9365 9386
intro 9387
mp 6480 1160 9388
intro 9389
gen 9390
mp 345 1160 9391
intro 9392
dne 9393
mp 2568 1160 9394
intro 9395
gen 9396
mp 345 1160 9397
intro 9398
dne 9399
intro 9400
intro 9401
gen 9402
gen 9403
gen 9404
mp 355 9363 9405
intro 9406
spec 297 1 1160
mp 271 9408 1160
mp 285 9409 1160
imp 608 89
imp 271 9411
imp 9412 89
imp 9413 89
imp 518 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
spec 9417 1 1160
spec 312 5 8027
mp 275 9421 1160
spec 1733 5 1734
spec 2285 5 2286
mp 2283 9424 2288
mp 440 9425 1160
mp 250 9423 9426
mp 2191 9427 1408
intro 9428
mp 310 9422 9429
mp 206 9430 1191
intro 9431
mp 1172 1178 9432
mp 254 7388 9433
mp 7384 9434 7394
mp 271 1160 9435
spec 324 1 1160
spec 323 5 9437
mp 275 9438 1160
mp 310 9439 9429
mp 219 9323 9440
mp 286 9441 1160
mp 329 9436 9442
intro 9443
mp 332 6856 9444
intro 9445
mp 335 9420 9446
intro 9447
intro 9448
mp 286 1160 1160
intro 9450
intro 9451
mp 288 1160 9452
intro 9453
dne 9454
mp 286 9449 9455
intro 9456
mp 277 1160 1160
intro 9458
intro 9459
mp 288 1160 9460
intro 9461
dne 9462
mp 277 9457 9463
intro 9464
mp 289 1160 1160
intro 9466
intro 9467
mp 291 1160 9468
intro 9469
dne 9470
mp 289 9465 9471
intro 9472
mp 291 1160 6858
intro 9474
dne 9475
mp 275 9473 9476
intro 9477
mp 292 9478 1160
mp 9419 1160 9479
intro 9480
gen 9481
mp 294 9410 9482
intro 9483
dne 9484
intro 9485
intro 9486
gen 9487
mp 341 9407 9488
intro 9489
= 3905 17
imp 9491 89
all 9492
imp 9493 89
= 128 163
imp 9495 89
all 9496
imp 9497 89
= 143 161
imp 9499 89
all 9500
imp 9501 89
= 162 5
imp 9503 89
all 9504
imp 9505 89
imp 9506 3565
imp 9502 9507
imp 123 6595
imp 6522 9509
all 9510
spec 140 17 1160
spec 9511 70 9512
spec 9508 5 9513
= 143 751
imp 9515 89
all 9516
imp 9517 89
imp 254 9518
spec 320 17 1160
spec 9519 1 9520
mp 254 9521 1832
mp 9498 9514 9522
imp 5514 9506
spec 125 70 1160
spec 9524 5 9525
mp 305 9526 1160
mp 9494 9523 9527
intro 9528
= 163 342
subst 9530 1 0 1160 2385
subst 5514 1286 0 1327 9531
subst 888 70 0 9532 5527
mp 309 1160 9533
intro 9534
mp 207 9529 9535
mp 132 1160 9536
intro 9537
gen 9538
mp 307 1160 9539
intro 9540
dne 9541
intro 9542
intro 9543
gen 9544
gen 9545
mp 325 9490 9546
intro 9547
+ 2801 1
= 9549 69
imp 9550 89
all 9551
imp 9552 89
= 25 2801
imp 9554 89
all 9555
imp 9556 89
* 127 51
= 128 9558
imp 9559 89
all 9560
imp 9561 89
+ 9558 1
= 9563 5
imp 9564 89
all 9565
imp 9566 89
imp 9567 136
imp 9562 9568
= 143 17
imp 9570 89
all 9571
imp 9572 89
imp 123 3565
imp 9573 9574
all 9575
spec 140 5 1160
spec 9576 9180 9577
spec 9569 59 9578
= 5 9180
spec 9325 9180 9326
= 1 2801
refl 9180
law 9583
subst 9582 9180 5 8056 9584
mp 9580 9581 9585
mp 9557 9579 9586
= 9563 163
imp 9588 89
all 9589
imp 9590 89
imp 254 9591
imp 3437 9592
= 162 751
imp 9594 89
all 9595
imp 9596 89
imp 123 9597
imp 8231 9598
all 9599
spec 8160 5 8161
spec 9600 51 9601
spec 9593 1 9602
mp 2132 9603 2216
mp 254 9604 1160
mp 9553 9587 9605
intro 9606
gen 9607
gen 9608
mp 321 9548 9609
intro 9610
spec 303 1 1160
subst 275 5 0 1160 1160
mp 302 9612 9613
mp 206 1160 9614
intro 9615
intro 9616
intro 9617
gen 9618
gen 9619
mp 314 9611 9620
intro 9621
spec 49 1 1160
= 1 4156
refl 48
law 9625
subst 9624 48 5 1160 9626
subst 888 48 0 9623 9627
mp 309 1160 9628
intro 9629
gen 9630
mp 301 1160 9631
intro 9632
dne 9633
intro 9634
gen 9635
mp 304 9622 9636
intro 9637
imp 523 89
imp 9639 89
imp 277 9640
imp 9641 89
imp 9642 89
imp 518 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
spec 9646 1 1160
mp 286 9458 1160
intro 9650
mp 289 6856 9651
intro 9652
mp 292 9649 9653
intro 9654
mp 9648 1160 9655
intro 9656
dne 9657
intro 9658
intro 9659
gen 9660
mp 281 7455 9661
intro 9662
mp 284 1160 9663
intro 9664
dne 9665
intro 9666
intro 9667
gen 9668
mp 298 9638 9669
intro 9670
+ 17 51
+ 9672 1
= 9673 8538
imp 9674 89
all 9675
imp 9676 89
= 6502 18
imp 9678 89
all 9679
imp 9680 89
imp 9681 9573
all 9682
spec 181 5 1160
spec 9683 1 9684
spec 179 51 9685
= 184 8538
imp 9687 89
all 9688
imp 9689 89
= 9673 183
imp 9691 89
all 9692
imp 9693 89
+ 8861 1
= 9695 406
imp 9696 89
all 9697
imp 9698 89
= 9695 5
imp 9700 89
all 9701
imp 9702 89
imp 1220 9703
imp 9699 9704
+ 8863 1
= 9706 17
imp 9707 89
all 9708
imp 9709 89
= 9706 5
imp 9711 89
all 9712
imp 9713 89
imp 123 9714
imp 9710 9715
all 9716
spec 140 8538 1160
spec 9717 6 9718
spec 9705 7700 9719
= 8538 6
= 9672 1
imp 9722 9703
spec 125 8538 1160
spec 9723 6 9724
spec 4076 51 4077
= 1 9672
+ 17 0
s 9728
= 9729 208
refl 8542
law 9731
subst 9730 5529 5 5531 9732
addS 5 0
law 9734
subst 9722 8542 6 9733 9735
refl 8538
law 9737
subst 9727 8538 6 9736 9738
subst 1231 8538 7612 9726 9739
subst 7248 6 7612 9740 7250
subst 9722 7612 6 9741 9726
mp 9721 9725 9742
mp 9694 9720 9743
= 7 8538
imp 9745 89
all 9746
imp 9747 89
spec 7983 7700 7988
mp 188 9749 1160
= 208 7700
spec 8531 7700 8532
subst 8539 7700 246 8537 8553
subst 8530 246 7700 9753 8563
mp 9751 9752 9754
mp 9748 9750 9755
mp 9690 9744 9756
mp 9677 9686 9757
intro 9758
gen 9759
gen 9760
mp 265 9671 9761
intro 9762
+ 362 1
= 9764 69
imp 9765 89
all 9766
imp 9767 89
= 9764 5
imp 9769 89
all 9770
imp 9771 89
imp 9772 254
imp 366 9773
spec 1225 362 1226
spec 9774 59 9775
= 51 362
imp 7383 254
spec 125 51 1160
spec 9778 362 9779
mp 9777 9780 9356
mp 366 9776 9781
= 9764 163
imp 9783 89
all 9784
imp 9785 89
imp 254 9786
imp 629 9787
+ 2155 1
= 9789 751
imp 9790 89
all 9791
imp 9792 89
imp 123 9793
imp 931 9794
all 9795
= 9789 163
imp 9797 89
all 9798
imp 9799 89
imp 123 9800
imp 629 9801
all 9802
all 9803
spec 172 51 1160
spec 9804 5 9805
spec 9796 51 9806
spec 9788 1 9807
mp 250 9808 1160
mp 254 9809 1160
mp 9768 9782 9810
intro 9811
intro 9812
gen 9813
gen 9814
mp 262 9763 9815
intro 9816
= 236 235
= 235 3248
imp 9819 3599
imp 8135 9820
= 3248 236
imp 9822 887
imp 9573 9823
all 9824
spec 241 5 1160
spec 9825 17 9826
spec 9821 1 9827
mp 965 9828 8170
* 127 6
= 1 9830
refl 235
law 9832
subst 9831 235 236 1160 9833
mp 9818 9829 9834
subst 523 5 17 9835 1407
mp 37 1160 9836
intro 9837
= 3248 235
= 127 17
imp 9839 9840
imp 147 9841
* 142 208
= 9843 236
imp 9844 4226
imp 6522 9845
all 9846
spec 241 17 1160
spec 9847 5 9848
spec 9842 1 9849
mp 132 9850 1160
mp 237 9851 1160
mp 37 1160 9852
intro 9853
mp 8165 9838 9854
intro 9855
dne 9856
intro 9857
gen 9858
gen 9859
gen 9860
mp 245 9817 9861
intro 9862
= 9230 0
= 142 143
= 1 8867
refl 3954
law 9867
subst 9866 3954 127 3956 9868
subst 9865 0 1 1413 9869
subst 1330 128 17 1160 9870
intro 9871
= 7244 0
+ 1631 1
= 9874 0
imp 9875 206
spec 233 64 1160
spec 9876 1 9877
+ 1631 5
= 9879 1
* 5 183
= 1 9881
mulS 1 5
law 9883
refl 9230
law 9885
subst 9882 9230 7244 9884 9886
subst 9880 9230 0 1160 9887
mp 9873 9878 9888
mp 206 9872 9889
intro 9890
+ 9830 9230
+ 9830 0
= 9892 9893
+ 1 9881
= 9895 7588
= 9881 0
imp 9896 9897
* 17 406
+ 1 9899
= 9900 13
= 9899 5
imp 9901 9902
all 9903
spec 46 9230 1160
spec 9904 0 9905
spec 9898 9830 9906
* 142 183
+ 9908 9881
= 9909 1
* 128 6
* 6373 183
= 9912 1
* 17 6
* 127 183
= 9915 1
+ 9908 0
= 1 9917
add0 9830
law 9919
refl 9893
law 9921
subst 9918 9893 9830 9920 9922
= 1 9908
refl 9830
law 9925
subst 9924 9830 9914 1160 9926
subst 9916 9830 9893 9923 9927
* 1 183
= 9912 9929
refl 9911
law 9931
subst 9930 128 17 1160 9932
subst 9913 9914 9893 9928 9933
+ 1932 127
+ 64 9935
+ 1 9936
= 1 9912
* 6025 7612
+ 5 142
+ 51 17
* 9940 9941
= 9942 1
+ 1 64
+ 9944 9935
+ 5 1631
+ 9946 1
+ 5 9874
= 9947 9948
spec 23 1 1160
spec 22 64 9950
spec 9949 9935 9951
* 1 7612
* 127 7612
+ 9953 9954
* 5 9941
* 142 9941
+ 9956 9957
= 9958 1
+ 9944 9954
+ 9946 9957
= 9961 9947
= 9957 1
+ 127 1932
spec 5613 1932 5614
+ 9558 163
+ 2833 161
= 9967 1
+ 127 163
+ 142 161
= 9970 143
refl 9969
law 9972
subst 9971 163 1932 3289 9973
= 9967 8847
spec 53 127 1160
refl 9966
law 9977
subst 9975 9558 127 9976 9978
subst 9968 9969 9964 9974 9979
* 142 246
+ 2833 753
= 9981 9982
* 717 8
+ 718 720
= 9984 9985
all 9986
spec 74 127 1160
spec 9987 51 9988
spec 9983 5 9989
subst 9963 9966 9964 9980 9990
subst 9963 9964 9935 9965 9991
refl 9960
law 9993
subst 9962 9954 9935 9992 9994
+ 1 9957
= 9958 9996
= 9956 1
+ 52 64
+ 9180 1631
+ 1 1631
= 10000 10001
refl 9999
law 10003
subst 10002 52 1 9183 10004
spec 9189 5 9191
subst 9998 9999 9944 10005 10006
refl 9955
law 10008
subst 9997 9953 9944 10007 10009
subst 9959 9960 9945 9995 10010
* 9940 1
+ 59 753
= 10012 10013
spec 80 1 1160
spec 79 127 10015
spec 10014 7612 10016
subst 9943 9955 9945 10011 10017
subst 9943 9945 9937 9952 10018
* 6025 6
* 9940 183
= 10021 10012
refl 10020
law 10023
subst 10022 6 7612 9740 10024
spec 5613 1 5614
subst 9930 128 6025 10026 9932
subst 9913 10020 9939 10025 10027
subst 9913 9939 9937 10019 10028
subst 9938 9911 9937 10029 9932
+ 9935 9944
+ 1017 142
+ 10032 9946
= 10033 1
+ 64 127
+ 1 10035
+ 1932 10036
+ 1631 142
+ 5 10038
+ 1017 10039
= 10040 1
+ 1932 10035
+ 1 10042
+ 1017 10038
+ 5 10044
= 10045 8
+ 1017 9874
+ 1631 8691
= 10047 10048
+ 2946 8
+ 2946 1
+ 5 10051
= 10050 10052
all 10053
spec 34 1932 1160
spec 10054 64 10055
spec 10049 127 10056
refl 10043
law 10058
subst 10046 10042 9936 10057 10059
+ 1017 8
+ 5 8691
= 10061 10062
spec 10054 1 10055
spec 10063 10035 10064
subst 10041 10043 9937 10060 10065
+ 127 9944
+ 1932 10067
+ 142 9946
+ 1017 10069
= 10070 8691
= 10069 1
+ 127 64
+ 1 10073
+ 142 1631
+ 5 10075
= 10076 8
spec 5613 64 5614
refl 10074
law 10079
subst 10077 10073 10035 10078 10080
+ 142 8
+ 5 143
= 10082 10083
+ 717 8
+ 5 4463
= 10085 10086
all 10087
spec 34 127 1160
spec 10088 1 10089
spec 10084 64 10090
subst 10072 10074 10036 10081 10091
refl 10068
law 10093
subst 10071 10067 10036 10092 10094
+ 10032 1
+ 1017 143
= 10096 10097
+ 2946 5
+ 10099 1
= 10100 10050
all 10101
spec 23 1932 1160
spec 10102 127 10103
spec 10098 9944 10104
subst 10034 10068 10037 10095 10105
subst 10034 10037 9937 10066 10106
+ 9935 9230
+ 10032 9881
= 10109 10096
= 9881 1
= 9881 59
subst 10112 6 7612 9740 9886
subst 10111 9953 9944 10007 10113
refl 10108
law 10115
subst 10110 9230 9944 10114 10116
= 9909 9895
= 9908 1
= 9908 753
subst 10120 6 7612 9740 9926
subst 10119 9954 9935 9992 10121
refl 9892
law 10123
subst 10118 9830 9935 10122 10124
subst 9910 10108 10031 10117 10125
subst 9910 10031 9937 10107 10126
subst 9910 9937 9911 10030 10127
subst 9910 9911 9893 9934 10128
mp 9894 9907 10129
mp 9864 9891 10130
mp 9840 1160 10131
intro 10132
gen 10133
mp 131 1160 10134
intro 10135
dne 10136
intro 10137
intro 10138
gen 10139
gen 10140
gen 10141
mp 242 9863 10142
intro 10143
+ 5 208
= 10145 0
imp 10146 1239
imp 232 10147
all 10148
= 7588 0
imp 10150 5094
ind 232
mp 10151 10152 5109
= 9 0
nz 8
law 10155
s 18
= 10157 1
+ 17 6
= 1 10159
addS 5 1
law 10161
refl 10145
law 10163
subst 10160 10145 9 10162 10164
subst 10158 10145 0 1160 10165
mp 10154 10156 10166
intro 10167
dne 10168
intro 10169
intro 10170
gen 10171
mp 10149 10153 10172
gen 10173
mp 234 10144 10174
intro 10175
spec 7986 1 7987
spec 2056 5 10177
imp 889 1220
imp 136 10179
spec 225 5 1160
spec 10180 1 10181
mp 123 10182 1160
mp 202 10183 1160
mp 201 10178 10184
mp 219 10185 1160
mp 8444 8445 10186
intro 10187
dne 10188
intro 10189
intro 10190
gen 10191
gen 10192
mp 230 10176 10193
intro 10194
mp 207 7306 1160
spec 449 1 1160
+ 446 5
= 10198 1
= 1 148
refl 150
law 10201
subst 10200 150 17 1160 10202
subst 624 17 150 10203 1720
= 10198 143
+ 51 6025
+ 127 208
+ 142 6
= 1 10208
= 10208 1
+ 127 246
+ 142 7612
= 10212 1
+ 51 128
+ 51 6373
= 10215 246
refl 10214
law 10217
subst 10216 128 6025 10026 10218
+ 142 246
+ 51 143
= 10220 10221
spec 10088 51 10089
spec 10222 1 10223
subst 10213 10214 10206 10219 10224
= 10208 143
refl 10207
law 10227
subst 10226 208 246 8563 10228
subst 10210 10211 10206 10225 10229
subst 10209 10207 10206 10230 10228
+ 8833 1
+ 8835 5
= 10233 1
+ 8835 1
= 10235 10221
spec 7616 127 7617
spec 10236 1 10237
subst 10234 10214 10206 10219 10238
= 10198 13
refl 488
law 10241
subst 10240 406 8833 8879 10242
subst 10199 10232 10206 10239 10243
subst 10199 10206 10207 10231 10244
subst 10205 208 5 6995 10245
subst 10199 150 17 10204 10246
mp 2051 10197 10247
intro 10248
mp 451 1160 10249
intro 10250
gen 10251
mp 211 10196 10252
intro 10253
dne 10254
mp 2054 1160 10255
intro 10256
= 127 128
= 1 3954
add0 17
law 10260
refl 9728
law 10262
subst 10259 9728 17 10261 10263
subst 10258 0 1 1413 10264
subst 4204 25 5 1160 10265
mp 37 1160 10266
intro 10267
dne 10268
mp 2054 1160 10269
intro 10270
mp 207 10257 10271
intro 10272
dne 10273
mp 2054 1160 10274
intro 10275
gen 10276
mp 122 1160 10277
intro 10278
dne 10279
intro 10280
intro 10281
gen 10282
gen 10283
mp 226 10195 10284
intro 10285
= 8 183
imp 10287 89
all 10288
imp 10289 89
imp 373 10290
all 10291
imp 221 10292
all 10293
imp 112 89
imp 10295 567
all 10296
ind 221
mp 112 1160 1177
intro 10299
dne 10300
intro 10301
gen 10302
mp 10297 10298 10303
= 8 446
imp 10305 89
all 10306
imp 10307 89
spec 190 1 1160
spec 189 17 10309
spec 8167 1 1160
imp 3565 4446
spec 190 17 1160
spec 10312 1 10313
mp 136 10314 1160
subst 4422 208 5 6995 10315
mp 2054 1160 10316
intro 10317
mp 6743 10311 10318
mp 6747 10310 10319
subst 10308 208 5 6995 10320
mp 3467 1160 10321
intro 10322
gen 10323
mp 211 10196 10324
intro 10325
dne 10326
mp 10290 1160 10327
intro 10328
spec 112 6 1160
subst 9089 0 1 1413 10330
mp 10290 1160 10331
intro 10332
mp 207 10329 10333
intro 10334
dne 10335
intro 10336
gen 10337
intro 10338
gen 10339
mp 10294 10304 10340
mp 222 10286 10341
intro 10342
= 6 208
imp 10344 89
all 10345
imp 10346 89
imp 1240 10347
imp 213 10348
all 10349
imp 5094 89
= 0 208
imp 10352 89
all 10353
imp 10354 89
imp 10351 10355
ind 213
mp 5094 1160 1190
intro 10358
dne 10359
intro 10360
mp 10356 10357 10361
= 208 208
spec 10345 1 1160
refl 208
law 10365
mp 10363 10364 10366
intro 10367
intro 10368
intro 10369
gen 10370
mp 10350 10362 10371
mp 214 10343 10372
intro 10373
mp 201 10178 1160
spec 125 1 1160
spec 124 5 10376
subst 523 5 1 1160 1407
mp 278 10377 10378
mp 219 10375 10379
mp 8444 8445 10380
intro 10381
intro 10382
gen 10383
gen 10384
mp 205 10374 10385
intro 10386
nz 1
law 10388
= 10145 5529
+ 1 6
= 10391 7588
imp 10392 1199
+ 1 183
= 10394 13
= 183 5
imp 10395 10396
all 10397
spec 46 208 1160
spec 10398 0 10399
spec 10393 5 10400
= 10159 1
+ 183 5
= 10403 1
= 1 9728
refl 5529
law 10406
subst 10405 5529 5 5531 10407
subst 10404 5 5529 10408 1160
+ 51 13
= 1 10403
+ 9941 5
= 10412 1
+ 51 18
= 10414 246
refl 7614
law 10416
subst 10415 8 13 6463 10417
+ 9941 1
+ 51 25
= 10419 10420
spec 7616 5 7617
spec 10421 1 10422
subst 10413 7614 10410 10418 10423
= 10403 13
refl 7
law 10426
subst 10425 6 7612 9740 10427
subst 10404 7613 10410 10424 10428
subst 10411 7 10410 10429 10427
+ 5 246
+ 17 7612
= 10432 1
+ 17 246
= 10434 10420
+ 127 8
+ 5 128
= 10436 10437
all 10438
spec 34 5 1160
spec 10439 51 10440
spec 10435 1 10441
subst 10433 7614 10410 10418 10442
= 10159 25
subst 10444 208 246 8563 10164
subst 10402 10431 10410 10443 10445
subst 10402 10410 7 10430 10446
subst 10402 7 5529 10409 10447
mp 10390 10401 10448
mp 1239 10389 10449
mp 89 1160 10450
intro 10451
gen 10452
mp 194 1160 10453
intro 10454
dne 10455
intro 10456
gen 10457
mp 197 10387 10458
intro 10459
spec 4482 1 1160
+ 406 5
= 10462 208
= 1 150
refl 25
law 10465
subst 10464 25 5 1160 10466
subst 523 5 25 10467 1407
= 10462 1
+ 51 42
s 25
s 150
= 1 10472
= 10472 1
+ 42 51
+ 5990 51
= 10476 1
+ 1 9941
= 10431 7614
spec 34 1 1160
spec 33 51 10480
spec 10479 17 10481
+ 1 9672
+ 5 8861
= 10484 8
spec 6026 51 6027
refl 10483
law 10487
subst 10485 9672 9941 10486 10488
+ 5990 1
= 10490 10437
spec 22 17 9950
spec 10491 51 10492
subst 10477 10483 10478 10489 10493
subst 10477 10478 10470 10482 10494
s 42
= 1 10476
+ 42 0
s 10498
+ 5990 0
s 10500
= 10501 208
add0 42
law 10503
refl 10499
law 10505
subst 10502 10498 42 10504 10506
addS 42 0
law 10508
subst 10477 10499 10496 10507 10509
refl 10475
law 10511
subst 10497 10475 10496 10510 10512
= 10472 208
refl 10471
law 10515
subst 10514 25 42 6028 10516
subst 10474 10496 10475 10513 10517
subst 10474 10475 10470 10495 10518
subst 10473 10471 10470 10519 10516
+ 8833 5
= 10521 1
+ 51 150
= 10523 246
refl 10420
law 10525
subst 10524 25 42 6028 10526
= 10232 10214
spec 7616 17 7617
spec 10528 1 10529
subst 10522 10420 10470 10527 10530
= 10462 13
= 406 1
= 1 8861
= 8861 1
= 8866 208
refl 9729
law 10537
subst 10536 9728 17 10261 10538
addS 17 0
law 10540
subst 10535 9729 183 10539 10541
refl 9672
law 10543
subst 10534 9672 183 10542 10544
subst 10533 9672 9941 10486 10545
refl 184
law 10547
subst 10532 183 9941 10546 10548
subst 10469 10419 10470 10531 10549
subst 10469 10470 10471 10520 10550
subst 10463 25 5 10468 10551
mp 185 10461 10552
intro 10553
mp 4484 1160 10554
intro 10555
gen 10556
mp 122 1160 10557
intro 10558
dne 10559
intro 10560
gen 10561
gen 10562
mp 191 10460 10563
intro 10564
spec 145 1 1160
+ 128 5
= 10567 18
= 6502 128
= 6373 127
imp 10569 10570
+ 717 17
+ 10572 1
= 10573 8
= 10572 5
imp 10574 10575
all 10576
spec 40 128 1160
spec 10577 17 10578
spec 10571 5 10579
+ 6373 17
= 10581 1
+ 1 5990
+ 148 5
= 1 10584
= 10584 1
+ 6292 5
= 10587 1
+ 5 6025
spec 10439 1 10440
spec 32 127 10590
+ 17 6373
= 10592 25
refl 10437
law 10594
subst 10593 128 6025 10026 10595
+ 6292 1
+ 17 143
= 10597 10598
= 174 10436
all 10600
spec 23 5 1160
spec 10601 127 10602
spec 10599 1 10603
subst 10588 10437 10589 10596 10604
subst 10588 10589 10583 10591 10605
= 10584 13
refl 174
law 10608
subst 10607 150 5990 6317 10609
subst 10586 10490 10583 10606 10610
subst 10585 174 10583 10611 10609
+ 6025 5
+ 9940 17
= 10614 1
+ 1 150
+ 5 148
= 10617 8
refl 10616
law 10619
subst 10618 150 5990 6317 10620
+ 9940 1
= 10622 10083
spec 22 127 9950
spec 10623 5 10624
subst 10615 10616 10583 10621 10625
= 10581 42
refl 10567
law 10628
subst 10627 128 6025 10026 10629
subst 10582 10613 10583 10626 10630
subst 10582 10583 174 10612 10631
subst 10582 174 18 1160 10632
mp 10568 10580 10633
mp 129 10566 10634
intro 10635
mp 147 1160 10636
intro 10637
gen 10638
mp 177 1160 10639
intro 10640
dne 10641
intro 10642
gen 10643
gen 10644
gen 10645
mp 182 10565 10646
intro 10647
= 8774 161
imp 10649 89
all 10650
imp 10651 89
= 8786 3252
imp 10653 89
all 10654
imp 10655 89
+ 1932 753
+ 3252 10657
= 10658 161
spec 10654 10657 1160
+ 1017 64
+ 8639 10661
= 10662 1502
+ 998 17
= 1 10664
refl 6513
law 10666
subst 10665 6513 142 1160 10667
subst 2452 142 6513 10668 2454
* 10664 5
+ 1017 10670
+ 8639 10671
* 10664 1
= 10672 10673
= 1 6373
refl 128
law 10676
subst 10675 128 17 1160 10677
subst 624 17 128 10678 1720
= 10672 1
+ 1932 2946
+ 3268 10681
+ 64 10682
* 6513 128
* 10664 6373
= 1 10685
= 10685 1
+ 5 717
* 10688 6025
+ 17 998
* 10690 9940
= 10691 1
+ 64 1932
+ 3268 2946
+ 10693 10694
+ 1631 1017
+ 5745 2956
+ 10696 10697
= 10698 1
+ 1932 10694
+ 64 10700
+ 1017 10697
+ 1631 10702
= 10703 9874
+ 5745 1
+ 1017 10705
+ 5745 8691
= 10706 10707
spec 10054 3268 10055
spec 10708 2946 10709
refl 10701
law 10711
subst 10704 10700 10682 10710 10712
+ 10696 1
= 10714 10048
+ 1022 5
+ 10716 1
+ 1022 8
= 10717 10718
all 10719
spec 23 64 1160
spec 10720 1932 10721
spec 10715 10694 10722
subst 10699 10701 10683 10713 10723
* 5 6025
* 717 6025
+ 10725 10726
* 17 9940
* 998 9940
+ 10728 10729
= 10730 1
+ 10693 10726
+ 10696 10729
= 10733 10714
= 10729 1
+ 720 3252
+ 3106 8639
= 10737 1
+ 3268 3252
+ 5745 8639
= 10740 10705
= 1604 5631
spec 66 717 1160
spec 10742 127 10743
refl 10739
law 10745
subst 10741 3252 2946 10744 10746
+ 1 8639
= 10737 10748
spec 10742 1 10743
refl 10736
law 10751
subst 10749 720 3268 10750 10752
subst 10738 10739 10694 10747 10753
* 998 8
+ 3106 1604
= 10755 10756
spec 6802 1 6803
spec 10757 127 10758
subst 10735 10736 10694 10754 10759
refl 10732
law 10761
subst 10734 10726 10694 10760 10762
+ 1 10729
= 10730 10764
= 10728 1
+ 59 1932
+ 69 1017
= 10768 8692
refl 10767
law 10770
subst 10769 59 64 8035 10771
* 127 8
+ 163 342
= 10773 10774
all 10775
spec 74 5 1160
spec 10776 1 10777
spec 72 127 10778
subst 10766 10767 10693 10772 10779
refl 10727
law 10781
subst 10765 10725 10693 10780 10782
subst 10731 10732 10695 10763 10783
* 10690 1
+ 70 1604
= 10785 10786
* 150 1
+ 342 59
= 10788 10789
all 10790
spec 80 5 1160
spec 10791 717 10792
spec 10787 6025 10793
subst 10692 10727 10695 10784 10794
subst 10692 10695 10683 10724 10795
* 10688 128
* 10690 6373
= 10798 10785
refl 10797
law 10800
subst 10799 128 6025 10026 10801
* 1 6373
= 10685 10803
spec 6097 5 6098
refl 10684
law 10806
subst 10804 6513 10688 10805 10807
subst 10687 10797 10689 10802 10808
subst 10687 10689 10683 10796 10809
subst 10686 10684 10683 10810 10807
+ 3268 1932
+ 64 10812
+ 2946 10813
+ 5745 1017
+ 1631 10815
+ 2956 10816
= 10817 1
+ 2946 10812
+ 64 10819
+ 2956 10815
+ 1631 10821
= 10822 9874
= 10821 1
+ 2946 1932
+ 3268 10825
+ 2956 1017
+ 5745 10827
= 10828 10705
+ 2956 1
+ 1 2956
= 10830 10831
spec 15 2946 1160
spec 10832 1932 10833
refl 10826
law 10835
subst 10829 10825 10681 10834 10836
+ 2956 10705
+ 5745 10830
= 10838 10839
+ 3063 8
+ 3063 1
+ 5 10842
= 10841 10843
all 10844
spec 34 2946 1160
spec 10845 3268 10846
spec 10840 1932 10847
subst 10824 10826 10682 10837 10848
refl 10820
law 10850
subst 10823 10819 10682 10849 10851
+ 2956 9874
+ 1631 10830
= 10853 10854
spec 10845 64 10846
spec 10855 10812 10856
subst 10818 10820 10683 10852 10857
* 6513 1
+ 1932 10859
+ 2946 10860
+ 2956 10671
= 10862 10830
= 10671 1
+ 64 3268
+ 1932 10865
+ 1631 5745
+ 1017 10867
= 10868 1
+ 1932 3268
+ 64 10870
+ 1017 5745
+ 1631 10872
= 10873 9874
spec 8693 3268 8694
refl 10871
law 10876
subst 10874 10870 10812 10875 10877
spec 10049 3268 10056
subst 10869 10871 10813 10878 10879
= 10671 8691
= 10670 1
* 10688 1
* 10690 5
= 10884 1
+ 59 720
+ 69 3106
= 10887 1
+ 64 720
+ 1631 3106
= 10890 9874
refl 10889
law 10892
subst 10891 720 3268 10750 10893
= 10887 6771
refl 10886
law 10896
subst 10895 59 64 8035 10897
subst 10888 10889 10865 10894 10898
spec 10787 1 10793
subst 10885 10886 10865 10899 10900
= 10670 64
refl 10859
law 10903
subst 10902 6513 10688 10805 10904
subst 10882 10883 10865 10901 10905
refl 10860
law 10907
subst 10881 10859 10865 10906 10908
subst 10864 10866 10813 10880 10909
refl 10861
law 10911
subst 10863 10860 10813 10910 10912
+ 1 10671
= 10672 10914
+ 3252 10860
refl 10916
law 10917
subst 10915 3252 2946 10744 10918
subst 10680 10861 10814 10913 10919
subst 10680 10814 10683 10858 10920
subst 10680 10683 10684 10811 10921
subst 10674 128 17 10679 10922
subst 10663 6513 142 10669 10923
mp 10659 10660 10924
intro 10925
mp 10656 1160 10926
intro 10927
gen 10928
mp 131 1160 10929
intro 10930
dne 10931
mp 10652 1160 10932
intro 10933
gen 10934
mp 146 1160 10935
intro 10936
dne 10937
intro 10938
intro 10939
gen 10940
gen 10941
gen 10942
gen 10943
mp 173 10648 10944
intro 10945
+ 717 127
+ 10947 1
= 10948 148
imp 10949 89
all 10950
imp 10951 89
+ 998 142
+ 10953 1
= 10954 10947
imp 10955 89
all 10956
imp 10957 89
+ 10947 8
= 10959 148
spec 10956 8 1160
+ 10953 18
= 10962 6025
+ 10664 1
= 10962 10964
= 10962 1
+ 127 717
+ 5 10967
+ 1 10968
+ 6513 128
+ 10664 6373
= 1 10971
= 10971 1
+ 10688 6025
+ 10690 9940
= 10975 1
+ 1 10967
+ 5 10977
spec 32 10967 10590
+ 717 6025
+ 5 10980
+ 998 9940
+ 17 10982
= 10983 25
= 10982 1
+ 1 10947
+ 5 10953
= 10987 8
spec 6097 127 6098
refl 10986
law 10990
subst 10988 10947 10967 10989 10991
+ 1382 8
+ 5 6226
= 10993 10994
all 10995
spec 34 717 1160
spec 10996 1 10997
spec 5981 127 10998
subst 10985 10986 10977 10992 10999
refl 10981
law 11001
subst 10984 10980 10977 11000 11002
+ 10690 1
+ 17 4468
= 11004 11005
spec 10601 717 10602
spec 11006 6025 11007
subst 10976 10981 10978 11003 11008
subst 10976 10978 10969 10979 11009
+ 10688 128
+ 10690 6373
= 11012 11004
refl 11011
law 11014
subst 11013 128 6025 10026 11015
+ 1 6373
= 10971 11017
refl 10970
law 11019
subst 11018 6513 10688 10805 11020
subst 10973 11011 10974 11016 11021
subst 10973 10974 10969 11010 11022
subst 10972 10970 10969 11023 11020
+ 10967 13
+ 142 998
+ 11026 6441
= 11027 1
+ 1 10688
+ 127 11029
+ 5 10690
+ 142 11031
= 11032 1
+ 127 10688
+ 1 11034
+ 142 10690
+ 5 11036
= 11037 8
+ 142 25
= 11039 10598
spec 10088 5 10089
spec 11040 717 11041
refl 11035
law 11043
subst 11038 11034 10968 11042 11044
spec 10084 10688 10090
subst 11033 11035 10969 11045 11046
+ 717 13
+ 127 11048
+ 998 6441
+ 142 11050
= 11051 143
= 11050 1
+ 1 6513
+ 5 10664
= 11055 8
refl 11054
law 11057
subst 11056 6513 10688 10805 11058
spec 5981 5 10998
subst 11053 11054 11029 11059 11060
refl 11049
law 11062
subst 11052 11048 11029 11061 11063
+ 11026 1
+ 142 4468
= 11065 11066
= 6514 10085
all 11068
spec 23 127 1160
spec 11069 717 11070
spec 11067 13 11071
subst 11028 11049 11030 11064 11072
subst 11028 11030 10969 11047 11073
+ 10967 8
+ 11026 18
= 11076 11065
refl 11075
law 11078
subst 11077 8 13 6463 11079
+ 1 18
= 10962 11081
refl 10959
law 11083
subst 11082 10947 10967 10989 11084
subst 10966 11075 11025 11080 11085
subst 10966 11025 10969 11074 11086
subst 10966 10969 10970 11024 11087
subst 10965 128 17 10679 11088
subst 10963 6513 142 10669 11089
mp 10960 10961 11090
intro 11091
mp 10958 1160 11092
intro 11093
gen 11094
mp 131 1160 11095
intro 11096
dne 11097
mp 10952 1160 11098
intro 11099
gen 11100
mp 146 1160 11101
intro 11102
dne 11103
intro 11104
intro 11105
gen 11106
gen 11107
gen 11108
gen 11109
mp 160 10946 11110
intro 11111
= 10082 17
spec 4465 8 1160
+ 717 18
= 11115 1
= 11115 13
= 1 10572
refl 6373
law 11119
subst 11118 6373 127 1160 11120
subst 1563 127 6373 11121 1565
+ 1 9940
+ 10572 5
= 1 11124
= 11124 1
+ 17 717
+ 11127 5
= 11128 1
+ 5 4599
spec 32 142 10590
+ 17 6513
= 11132 25
spec 5737 1 5738
refl 10083
law 11135
subst 11133 143 4599 11134 11136
+ 11127 1
+ 17 4463
= 11138 11139
spec 10601 142 10602
spec 11140 1 11141
subst 11129 10083 11130 11137 11142
subst 11129 11130 11123 11131 11143
= 11124 13
spec 5737 5 5738
refl 6502
law 11147
subst 11145 6373 9940 11146 11148
subst 11126 10622 11123 11144 11149
subst 11125 6502 11123 11150 11148
+ 142 13
+ 717 6441
= 11153 1
+ 5 10572
= 11155 8
refl 11017
law 11157
subst 11156 6373 9940 11146 11158
spec 5982 1 5983
spec 10087 5 11160
subst 11154 11017 11123 11159 11161
= 11115 4463
refl 10082
law 11164
subst 11163 8 13 6463 11165
subst 11116 11152 11123 11162 11166
subst 11116 11123 6502 11151 11167
subst 11117 6373 127 11122 11168
subst 11116 128 17 10679 11169
mp 11113 11114 11170
intro 11171
mp 4467 1160 11172
intro 11173
gen 11174
mp 131 1160 11175
intro 11176
dne 11177
mp 9573 1160 11178
intro 11179
gen 11180
mp 131 1160 11181
intro 11182
dne 11183
intro 11184
intro 11185
gen 11186
gen 11187
gen 11188
mp 141 11112 11189
intro 11190
= 5529 1
spec 121 0 1160
= 9728 1
subst 11194 5 1 1160 5531
mp 11192 11193 11195
intro 11196
intro 11197
gen 11198
gen 11199
mp 126 11191 11200
intro 11201
= 7700 208
spec 115 51 1160
= 1 6
subst 11205 208 246 8563 10366
subst 8540 246 208 11206 8537
mp 11203 11204 11207
intro 11208
gen 11209
mp 118 11202 11210
intro 11211
spec 110 1 1160
mp 3 11213 4154
intro 11214
gen 11215
mp 113 11212 11216
intro 11217
= 7588 1
spec 105 0 1160
mp 11219 11220 8545
intro 11221
gen 11222
mp 108 11218 11223
intro 11224
* 1 0
= 11226 0
spec 100 0 1160
mul0 1
law 11229
mp 11227 11228 11230
intro 11231
gen 11232
mp 103 11225 11233
intro 11234
spec 95 1 1160
mp 56 11236 8556
intro 11237
gen 11238
mp 98 11235 11239
intro 11240
spec 90 51 1160
mp 53 11242 9183
intro 11243
gen 11244
mp 93 11241 11245
intro 11246
* 69 208
* 17 236
= 11248 11249
imp 84 11250
all 11251
* 59 0
* 5 11226
= 11253 11254
ind 84
* 69 0
= 11257 1
= 1286 70
= 1 2648
refl 11226
law 11261
subst 11260 11226 0 11230 11262
refl 2648
law 11264
subst 11259 0 11226 11263 11265
= 1 1286
subst 11267 2648 0 2656 11265
subst 1171 2648 11254 11266 11268
mul0 59
law 11270
subst 11258 0 11254 11269 11271
mp 11255 11256 11272
* 820 6
= 11274 1
+ 82 69
* 820 5
+ 11277 820
= 11278 1
+ 83 69
* 127 69
+ 11281 820
= 11282 1
+ 59 5
* 17 11284
+ 69 17
* 127 11286
= 11287 342
= 1 9914
mulS 5 1
law 11290
refl 236
law 11292
subst 11289 236 11284 11291 11293
refl 11285
law 11295
subst 11288 11284 236 11294 11296
= 1 11287
* 127 609
+ 11281 342
= 11299 11300
* 142 8
+ 751 753
= 11302 11303
all 11304
spec 74 17 1160
spec 11305 59 11306
spec 11301 5 11307
subst 11298 11285 11280 11308 11296
subst 11283 11285 11249 11297 11309
+ 1 820
= 11278 11311
refl 11276
law 11313
subst 11312 82 83 1160 11314
subst 11279 11280 11249 11310 11315
mulS 69 1
law 11317
subst 11275 11276 11249 11316 11318
intro 11319
gen 11320
mp 11252 11273 11321
gen 11322
gen 11323
mp 87 11247 11324
intro 11325
* 6473 5
= 11327 1
* 1 18
* 5 6473
= 11330 1
+ 1913 64
+ 1932 1631
= 11333 1
+ 70 64
+ 163 1631
= 11336 3905
spec 66 1 1160
spec 65 5 11338
refl 11335
law 11340
subst 11337 64 59 11339 11341
= 11333 10001
spec 65 17 11338
refl 11332
law 11345
subst 11343 1913 70 11344 11346
subst 11334 11335 77 11342 11347
* 5 128
+ 1932 59
= 11349 11350
spec 73 17 9190
spec 11351 5 11352
subst 11331 11332 77 11348 11353
* 6473 1
* 1 6473
= 11355 11356
spec 66 18 1160
spec 11357 1 11358
subst 11328 11329 77 11354 11359
gen 11360
gen 11361
gen 11362
mp 81 11326 11363
intro 11364
* 17 10145
+ 69 235
= 11366 11367
imp 72 11368
all 11369
* 5 7588
+ 59 2648
= 11371 11372
ind 72
* 17 5529
= 11375 1
= 69 1
+ 59 0
+ 69 0
= 11379 609
refl 11378
law 11381
subst 11380 0 2648 11268 11382
= 1 11379
add0 59
law 11385
subst 11384 11378 59 11386 11382
subst 11377 11378 11372 11383 11387
= 11375 70
refl 11371
law 11390
subst 11389 7588 1 8545 11391
subst 11376 59 11372 11388 11392
mp 11373 11374 11393
* 127 10159
= 11395 1
* 17 9
* 127 10157
= 11398 1
+ 68 17
* 127 18
+ 11401 127
= 11402 1
+ 71 17
+ 820 163
+ 11405 127
= 11406 1
+ 70 17
+ 69 11408
+ 163 127
+ 820 11410
= 11411 821
mulS 17 1
law 11413
subst 9831 235 11408 11414 9833
refl 11409
law 11416
subst 11412 11408 235 11415 11417
+ 11405 1
+ 820 3905
= 11419 11420
+ 4207 1
+ 872 8
= 11422 11423
all 11424
spec 23 69 1160
spec 11425 70 11426
spec 11421 17 11427
subst 11407 11409 11367 11418 11428
= 11402 6025
refl 11400
law 11431
subst 11430 68 71 1160 11432
subst 11403 11404 11367 11429 11433
mulS 17 8
law 11435
subst 11399 11400 11367 11434 11436
= 11395 342
refl 11366
law 11439
subst 11438 10145 9 10162 11440
subst 11396 11397 11367 11437 11441
intro 11442
gen 11443
mp 11370 11394 11444
gen 11445
gen 11446
mp 75 11365 11447
intro 11448
* 208 5
= 236 11450
imp 65 11451
all 11452
= 11226 48
ind 65
subst 9624 48 0 9623 9626
subst 2649 0 48 11456 11230
mp 11454 11455 11457
= 9914 1
= 11286 1
+ 64 5
* 6 17
= 1 11462
spec 62 1 1160
spec 61 5 11464
refl 11450
law 11466
subst 11463 11450 11461 11465 11467
= 11286 42
refl 11284
law 11470
subst 11469 59 64 1160 11471
subst 11460 11461 11450 11468 11472
subst 11459 11284 11450 11473 11291
intro 11474
gen 11475
mp 11453 11458 11476
gen 11477
mp 67 11449 11478
intro 11479
* 6 208
+ 236 208
= 11481 11482
imp 61 11483
all 11484
+ 11226 0
= 7121 11486
ind 61
= 7125 1
+ 2648 0
= 1 11490
add0 11226
law 11492
refl 11486
law 11494
subst 11491 11486 11226 11493 11495
subst 1171 11226 11486 11496 11263
subst 11489 0 11486 11497 7129
mp 11487 11488 11498
* 183 6
= 11500 1
+ 4497 183
= 11502 1
+ 60 6
+ 69 5
+ 11505 183
= 11506 1
+ 60 5
s 11508
+ 11505 17
s 11510
= 11511 1
+ 11284 1
s 11513
+ 11286 5
s 11515
= 11516 1
+ 11284 208
+ 11286 6
= 11519 10391
refl 11518
law 11521
subst 11520 11284 236 11294 11522
= 1 11519
addS 11284 1
law 11525
subst 11524 11518 11514 11526 11522
subst 11517 11518 11482 11523 11527
= 11511 208
+ 11505 1
+ 609 5
= 11530 11531
+ 4145 1
+ 821 5
= 11533 11534
all 11535
spec 29 59 1160
spec 11536 1 11537
spec 11532 5 11538
refl 11509
law 11540
subst 11529 11508 11513 11539 11541
subst 11512 11514 11482 11528 11542
addS 60 5
law 11544
subst 11507 11509 11482 11543 11545
= 11502 10394
subst 11547 58 60 1160 7257
subst 11503 11504 11482 11546 11548
mulS 6 1
law 11550
subst 11501 7255 11482 11549 11551
intro 11552
gen 11553
mp 11485 11499 11554
gen 11555
mp 63 11480 11556
intro 11557
* 51 208
= 11559 208
imp 56 11560
all 11561
* 51 0
= 11563 0
ind 56
mul0 51
law 11566
mp 11564 11565 11567
* 51 6
= 11569 1
+ 55 51
+ 2127 51
= 11572 1
+ 55 0
s 11574
+ 2127 0
s 11576
= 11577 1
subst 8555 55 1 1160 8558
= 11577 208
add0 55
law 11581
refl 11575
law 11583
subst 11580 11574 55 11582 11584
subst 11578 8526 208 11579 11585
addS 55 0
law 11587
subst 11573 11575 208 11586 11588
mulS 51 1
law 11590
subst 11570 11571 208 11589 11591
intro 11592
gen 11593
mp 11562 11568 11594
mp 57 11558 11595
intro 11596
= 9180 1
+ 11226 1
+ 2648 5
= 11600 1
= 11600 13
refl 11599
law 11603
subst 11602 11226 0 11230 11604
subst 11601 2 1 4154 11605
mulS 1 0
law 11607
subst 11598 11599 1 11606 11608
gen 11609
mp 54 11597 11610
intro 11611
* 0 208
= 11613 0
imp 49 11614
all 11615
= 356 0
ind 49
mp 11617 11618 1182
* 0 6
= 11620 1
+ 48 0
+ 4156 0
= 11623 1
add0 48
law 11625
subst 11624 48 0 1160 11626
mulS 0 1
law 11628
subst 11621 11622 0 11627 11629
intro 11630
gen 11631
mp 11616 11619 11632
mp 50 11612 11633
intro 11634
= 128 25
imp 11636 9840
= 143 8
imp 11638 4226
all 11639
spec 40 17 1160
spec 11640 5 11641
spec 11637 1 11642
= 150 1
= 5990 1
spec 14 5 8536
subst 11645 13 8 11646 1160
subst 11644 42 8 11647 6028
mp 36 11643 11648
intro 11649
gen 11650
gen 11651
gen 11652
mp 47 11635 11653
intro 11654
+ 17 208
= 11656 10145
imp 11657 37
imp 38 11658
all 11659
= 5529 7588
imp 11661 119
ind 38
subst 11194 7588 1 8545 1160
subst 888 5529 1 11664 10408
intro 11665
mp 11662 11663 11666
= 10471 9
inj 25 8
law 11669
+ 127 6
= 11671 1
subst 11672 10145 9 10162 1160
= 1 11671
addS 17 1
law 11675
refl 11656
law 11677
subst 11674 11656 10471 11676 11678
subst 10474 11656 9 11673 11679
mp 11668 11670 11680
mp 36 1160 11681
intro 11682
intro 11683
gen 11684
mp 11660 11667 11685
gen 11686
gen 11687
mp 41 11655 11688
intro 11689
+ 127 18
= 11691 1
+ 6473 5
= 11693 1
+ 6441 1
+ 6568 1
+ 17 128
= 11696 11697
spec 10601 17 10602
spec 11698 1 11699
= 11693 13
spec 6026 5 6027
refl 19
law 11703
subst 11701 18 6441 11702 11704
subst 11694 11695 31 11700 11705
= 1 11693
+ 6473 1
+ 127 25
= 11708 11709
= 6502 10082
all 11711
spec 23 17 1160
spec 11712 5 11713
spec 11710 1 11714
subst 11707 19 20 11715 11704
subst 11692 19 31 11706 11716
gen 11717
gen 11718
gen 11719
mp 35 11690 11720
intro 11721
+ 17 13
+ 150 17
= 1 11724
spec 11712 1 11713
spec 10600 5 11726
refl 26
law 11728
subst 11725 26 11723 11727 11729
= 11691 128
refl 20
law 11732
subst 11731 8 13 6463 11733
subst 11692 11723 26 11730 11734
subst 11694 20 26 11735 11715
gen 11736
gen 11737
gen 11738
mp 30 11722 11739
intro 11740
+ 18 208
+ 17 10145
= 11742 11743
imp 21 11744
all 11745
+ 8 0
+ 5 7588
= 11747 11748
ind 21
+ 18 0
= 11751 1
= 18 25
= 1 5529
refl 7588
law 11755
subst 11754 7588 1 8545 11756
refl 8
law 11758
subst 11753 1 7588 11757 11759
add0 8
law 11761
subst 11752 8 11748 11760 11762
mp 11749 11750 11763
+ 6473 6
= 11765 1
s 19
s 11693
= 11768 1
s 20
s 11691
= 11771 1
+ 17 9
+ 127 10157
= 11774 128
refl 11773
law 11776
subst 11775 9 10145 10165 11777
= 1 11774
addS 17 8
law 11780
subst 11779 11773 11770 11781 11777
subst 11772 11773 11743 11778 11782
= 11768 208
refl 11767
law 11785
subst 11784 19 20 1160 11786
subst 11769 11770 11743 11783 11787
addS 18 1
law 11789
subst 11766 11767 11743 11788 11790
intro 11791
gen 11792
mp 11746 11764 11793
gen 11794
gen 11795
mp 24 11741 11796
intro 11797
+ 208 5
= 10145 11799
imp 14 11800
all 11801
= 7588 2
ind 14
= 1 6503
refl 2
law 11806
subst 11805 2 1 4154 11807
subst 11192 1 2 11808 8545
mp 11803 11804 11809
s 13
+ 6 17
= 1 11812
spec 11 1 1160
spec 10 5 11814
refl 11799
law 11816
subst 11813 11799 11811 11815 11817
= 10157 208
refl 9
law 11820
subst 11819 8 13 1160 11821
subst 10158 11811 11799 11818 11822
subst 10402 9 11799 11823 10162
intro 11824
gen 11825
mp 11802 11810 11826
gen 11827
mp 16 11798 11828
intro 11829
+ 6 208
s 10145
= 11831 11832
imp 10 11833
all 11834
+ 208 0
= 11836 8541
ind 10
+ 6 0
= 11839 1
subst 10344 1 7588 11757 10366
add0 208
law 11842
subst 11840 208 8541 11841 11843
mp 11837 11838 11844
+ 183 6
= 11846 1
s 7
s 10403
= 11849 1
s 9
s 10157
= 11852 208
refl 11851
law 11854
subst 11853 9 10145 10165 11855
= 11849 208
refl 11848
law 11858
subst 11857 7 9 1160 11859
subst 11850 11851 11832 11856 11860
addS 6 1
law 11862
subst 11847 11848 11832 11861 11863
intro 11864
gen 11865
mp 11835 11845 11866
gen 11867
mp 12 11830 11868
intro 11869
+ 0 208
= 11871 208
imp 3 11872
all 11873
= 1428 0
ind 3
mp 11875 11876 1430
+ 0 6
= 11878 1
s 2
s 6503
= 11881 208
refl 11880
law 11883
subst 11882 2 1 1160 11884
addS 0 1
law 11886
subst 11879 11880 208 11885 11887
intro 11888
gen 11889
mp 11874 11877 11890
mp 4 11870 11891"
run_cmd ZsqrtdNonsquarePA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdNonsquareReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdNonsquarePA.Peanis.Derives .pa [] target :=
  (ZsqrtdNonsquarePA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdNonsquarePA.Peanis.Env) : ZsqrtdNonsquarePA.Peanis.Holds ρ target :=
  ZsqrtdNonsquarePA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdNonsquarePA.Peanis.Derives .pa [] .bot := ZsqrtdNonsquarePA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → ((∀ n4 : Nat, ((n0 = (n1 + (n4 * n4))) → False)) → ((((((n2 * n2) + (n1 * (n3 * n3))) = (n0 * (n3 * n3))) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → (((((n2 = 0) → ((n3 = 0) → False)) → False) → (((n2 * n2) + (n1 * (n3 * n3))) = (n0 * (n3 * n3)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → (((n1 * n1) = (n0 * (n2 * n2))) → (((n1 = 0) → ((n2 = 0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → ((((Nat.succ n1) * (Nat.succ n1)) = (n0 * ((Nat.succ n2) * (Nat.succ n2)))) → False))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) :=
  ZsqrtdNonsquarePA.Peanis.export_negative verified ZsqrtdNonsquarePA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → ((∀ n4 : Nat, ((n0 = (n1 + (n4 * n4))) → False)) → (((((n2 * n2) + (n1 * (n3 * n3))) = (n0 * (n3 * n3))) → ((n2 = 0) ∧ (n3 = 0))) ∧ (((n2 = 0) ∧ (n3 = 0)) → (((n2 * n2) + (n1 * (n3 * n3))) = (n0 * (n3 * n3))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → (((n1 * n1) = (n0 * (n2 * n2))) → ((n1 = 0) ∧ (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → ((((Nat.succ n1) * (Nat.succ n1)) = (n0 * ((Nat.succ n2) * (Nat.succ n2)))) → False))))) ∧ (∀ n0 : Nat, ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))))))) :=
  ZsqrtdNonsquarePA.Peanis.export_correct verified ZsqrtdNonsquarePA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ZsqrtdNonsquareReplay
