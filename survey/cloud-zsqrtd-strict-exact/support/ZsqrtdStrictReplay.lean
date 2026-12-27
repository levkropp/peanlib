-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdStrictReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdStrictPA.Peanis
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

end ZsqrtdStrictPA.Peanis



namespace ZsqrtdStrictPA.Peanis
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

end ZsqrtdStrictPA.Peanis



namespace ZsqrtdStrictPA.Peanis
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

end ZsqrtdStrictPA.Peanis



namespace ZsqrtdStrictPA.Peanis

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

end ZsqrtdStrictPA.Peanis



namespace ZsqrtdStrictPA.Peanis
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

end ZsqrtdStrictPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdStrictPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdStrictPA.Peanis.Term.var
  | "z" => some ``ZsqrtdStrictPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdStrictPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdStrictPA.Peanis.Term.add
  | "*" => some ``ZsqrtdStrictPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdStrictPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdStrictPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdStrictPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdStrictPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdStrictPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdStrictPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdStrictPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdStrictPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdStrictPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdStrictPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdStrictPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdStrictPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdStrictPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdStrictPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdStrictPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdStrictPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdStrictPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdStrictPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdStrictPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdStrictPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdStrictPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdStrictPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdStrictPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdStrictPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdStrictPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdStrictPA.Peanis.Proof.comp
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

elab "zsqrtd_strict_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdStrictPA.Peanis.Export



namespace ZsqrtdStrictPA.PeanisMeta.Direct
open ZsqrtdStrictPA.Peanis Lean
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
  | term (t : ZsqrtdStrictPA.Peanis.Term)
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

def termM : ZsqrtdStrictPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdStrictPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdStrictPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdStrictPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdStrictPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdStrictPA.Peanis.Term.mul #[← termM x,← termM y]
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

end ZsqrtdStrictPA.PeanisMeta.Direct

open ZsqrtdStrictPA.Peanis Lean
namespace ZsqrtdStrictPA.PeanisMeta.Checked
open ZsqrtdStrictPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdStrictPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdStrictPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdStrictPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdStrictPA.PeanisMeta.Checked

namespace ZsqrtdStrictPA.PeanisMeta.Checked
open ZsqrtdStrictPA.Peanis Lean Direct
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
end ZsqrtdStrictPA.PeanisMeta.Checked



namespace ZsqrtdStrictReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdStrictPA.Peanis.Form :=
  zsqrtd_strict_pa_table% "v n13
v n0
* 1 1
= 0 2
bot
imp 3 4
all 5
v n11
v n10
* 7 8
z
= 9 10
v n9
v n8
* 12 13
= 14 10
v n7
v n6
* 16 17
= 18 10
v n5
v n4
* 20 21
= 22 10
v n3
v n2
* 24 25
= 26 10
v n1
* 28 1
= 29 10
= 7 10
imp 31 4
= 12 10
imp 32 33
s 10
v n12
* 35 36
* 37 36
+ 38 1
* 0 12
* 40 12
= 39 41
imp 42 4
all 43
imp 44 4
imp 32 45
imp 33 4
* 0 8
* 48 8
+ 49 1
* 35 7
* 51 7
= 50 52
imp 53 4
all 54
imp 55 4
imp 47 56
imp 57 4
imp 46 58
imp 59 4
imp 60 4
imp 34 61
imp 62 4
imp 63 4
= 16 10
imp 65 4
= 20 10
imp 66 67
* 35 13
* 69 13
+ 70 1
* 0 20
* 72 20
= 71 73
imp 74 4
all 75
imp 76 4
imp 66 77
imp 67 4
* 0 17
* 80 17
+ 81 1
* 35 16
* 83 16
= 82 84
imp 85 4
all 86
imp 87 4
imp 79 88
imp 89 4
imp 78 90
imp 91 4
imp 92 4
imp 68 93
imp 94 4
imp 95 4
* 7 16
* 8 17
+ 97 98
* 36 12
* 10 13
+ 100 101
* 102 20
* 10 12
* 36 13
+ 104 105
* 106 21
+ 103 107
+ 99 108
+ 109 25
* 8 16
* 7 17
+ 111 112
* 106 20
* 102 21
+ 114 115
+ 113 116
+ 117 24
= 110 118
* 7 20
* 8 21
+ 120 121
* 12 16
* 13 17
+ 123 124
+ 122 125
+ 126 1
* 8 20
* 7 21
+ 128 129
* 13 16
* 12 17
+ 131 132
+ 130 133
+ 134 28
= 127 135
= 24 10
imp 137 4
= 28 10
imp 138 139
* 35 21
* 141 21
+ 142 1
* 0 28
* 144 28
= 143 145
imp 146 4
all 147
imp 148 4
imp 138 149
imp 139 4
* 0 25
* 152 25
+ 153 1
* 35 24
* 155 24
= 154 156
imp 157 4
all 158
imp 159 4
imp 151 160
imp 161 4
imp 150 162
imp 163 4
imp 164 4
imp 140 165
imp 166 4
imp 167 4
imp 136 168
imp 119 169
imp 96 170
imp 64 171
imp 30 172
imp 27 173
imp 23 174
imp 19 175
imp 15 176
imp 11 177
imp 6 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191"
noncomputable def certificate : ZsqrtdStrictPA.Peanis.Proof :=
  zsqrtd_strict_pa_table% "z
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
= 127 1089
imp 1122 89
all 1123
= 377 1109
imp 1125 1114
imp 1124 1126
all 1127
all 1128
all 1129
= 717 1089
imp 1131 89
all 1132
imp 984 206
* 51 127
* 1135 127
+ 1136 1
* 717 17
* 1138 17
= 1137 1139
imp 1140 89
all 1141
imp 1142 89
imp 984 1143
* 718 5
+ 1145 1
* 51 142
* 1147 142
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 207 1152
imp 1153 89
imp 1144 1154
imp 1155 89
imp 1156 89
imp 1134 1157
imp 1158 89
imp 925 89
imp 1160 309
+ 1148 1
= 1162 1145
imp 1163 89
all 1164
imp 1165 89
imp 1160 1166
+ 1139 1
= 1168 1136
imp 1169 89
all 1170
imp 1171 89
imp 310 1172
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1161 1177
imp 1178 89
imp 1114 89
imp 623 1180
imp 1181 89
imp 1182 89
imp 925 1183
imp 1184 89
imp 1179 1185
imp 1159 1186
imp 1133 1187
all 1188
all 1189
all 1190
all 1191
all 1192
imp 310 206
imp 99 1194
all 1195
all 1196
imp 207 309
imp 99 1198
all 1199
all 1200
= 128 18
= 17 128
imp 309 1203
imp 1202 1204
all 1205
all 1206
all 1207
all 1208
= 127 18
imp 206 1210
imp 1202 1211
all 1212
all 1213
all 1214
all 1215
+ 0 5
= 25 1217
imp 926 89
imp 206 1219
imp 1220 89
imp 1218 1221
imp 99 1222
all 1223
all 1224
all 1225
= 25 142
imp 1227 89
all 1228
imp 1229 89
* 998 142
* 1231 142
+ 1232 1
* 717 127
* 1234 127
= 1233 1235
imp 1236 89
all 1237
imp 1238 89
* 998 17
* 1240 17
+ 1241 1
= 1242 1145
imp 1243 89
all 1244
imp 1245 89
imp 1239 1246
imp 136 1247
imp 1230 1248
all 1249
all 1250
all 1251
all 1252
all 1253
all 1254
+ 998 17
+ 0 127
= 1256 1257
+ 717 5
= 143 1259
v n8
* 1261 998
* 1262 998
+ 1263 1
v n7
* 51 1265
* 1266 1265
= 1264 1267
imp 1268 89
all 1269
imp 1270 89
* 1261 17
* 1272 17
= 1137 1273
imp 1274 89
all 1275
imp 1276 89
imp 984 1277
* 1261 5
* 1279 5
+ 1280 1
= 1281 1148
imp 1282 89
all 1283
imp 1284 89
imp 207 1285
imp 1286 89
imp 1278 1287
imp 1288 89
imp 1289 89
imp 1134 1290
imp 1291 89
imp 1271 1292
imp 1260 1293
imp 1258 1294
imp 99 1295
imp 1104 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
+ 751 820
+ 1306 1
+ 161 163
= 1307 1308
imp 1309 89
all 1310
imp 1311 89
imp 123 1312
imp 147 1313
all 1314
all 1315
all 1316
all 1317
= 1162 1235
imp 1319 89
all 1320
imp 1321 89
* 51 17
* 1323 17
+ 1324 1
= 1325 1145
imp 1326 89
all 1327
imp 1328 89
* 717 1306
* 1330 1306
+ 1331 1
* 1234 5
+ 161 1333
* 51 1334
* 1335 1334
= 1332 1336
imp 1337 89
all 1338
imp 1339 89
imp 1329 1340
imp 1322 1341
all 1342
all 1343
all 1344
all 1345
all 1346
= 0 0
imp 310 1348
* 163 5
= 1325 1350
imp 1351 89
all 1352
imp 1353 89
imp 310 1354
imp 1348 89
* 127 0
* 1357 0
+ 1358 1
* 51 0
* 1360 0
= 1359 1361
imp 1362 89
all 1363
imp 1364 89
imp 1356 1365
imp 1366 89
imp 1355 1367
imp 1368 89
imp 1369 89
imp 1349 1370
imp 1371 89
imp 1372 1354
all 1373
all 1374
all 1375
= 1265 0
imp 1377 89
imp 1378 1348
* 51 1261
* 1380 1261
+ 1381 1
v n9
* 1383 1265
* 1384 1265
= 1382 1385
imp 1386 89
all 1387
imp 1388 89
imp 1378 1389
* 1383 0
* 1391 0
+ 1392 1
= 1393 1361
imp 1394 89
all 1395
imp 1396 89
imp 1356 1397
imp 1398 89
imp 1390 1399
imp 1400 89
imp 1401 89
imp 1379 1402
imp 1403 89
= 717 0
imp 1405 89
imp 1406 1348
* 51 998
* 1408 998
+ 1409 1
* 1383 717
* 1411 717
= 1410 1412
imp 1413 89
all 1414
imp 1415 89
imp 1406 1416
imp 1417 1399
imp 1418 89
imp 1419 89
imp 1407 1420
imp 1421 89
* 1265 717
+ 356 1423
+ 1262 356
* 1425 142
* 0 998
* 1261 0
+ 1427 1428
* 1429 0
+ 1426 1430
+ 1424 1431
+ 1432 17
* 1265 0
* 0 717
+ 1434 1435
* 1429 142
* 1425 0
+ 1437 1438
+ 1436 1439
+ 1440 127
= 1433 1441
* 0 142
+ 1443 1434
* 998 0
+ 1445 1435
+ 1444 1446
+ 1447 1
* 1265 142
+ 1449 356
* 998 717
+ 356 1451
+ 1450 1452
+ 1453 5
= 1448 1454
* 1383 17
* 1456 17
= 1137 1457
imp 1458 89
all 1459
imp 1460 89
imp 984 1461
* 1383 5
* 1463 5
+ 1464 1
= 1465 1148
imp 1466 89
all 1467
imp 1468 89
imp 207 1469
imp 1470 89
imp 1462 1471
imp 1472 89
imp 1473 89
imp 1134 1474
imp 1475 89
imp 1455 1476
imp 1442 1477
imp 99 1478
imp 1104 1479
imp 1422 1480
imp 1404 1481
all 1482
all 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
+ 717 127
= 1256 1492
= 143 1217
* 1261 717
* 1495 717
= 1410 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 1292
imp 1494 1501
imp 1493 1502
imp 99 1503
imp 1104 1504
all 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
= 1146 1324
imp 1514 89
all 1515
imp 1516 89
+ 1336 1
= 1518 1331
imp 1519 89
all 1520
imp 1521 89
imp 1517 1522
imp 1322 1523
all 1524
all 1525
all 1526
all 1527
all 1528
imp 1356 206
+ 1361 1
= 1531 1358
imp 1532 89
all 1533
imp 1534 89
imp 1356 1535
+ 1350 1
= 1537 1324
imp 1538 89
all 1539
imp 1540 89
imp 207 1541
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 89
imp 1530 1546
imp 1547 89
imp 1548 1541
all 1549
all 1550
all 1551
= 142 0
imp 1356 1553
= 1531 1392
imp 1555 89
all 1556
imp 1557 89
imp 1356 1558
imp 1553 89
+ 1412 1
= 1561 1409
imp 1562 89
all 1563
imp 1564 89
imp 1560 1565
imp 1566 89
imp 1559 1567
imp 1568 89
imp 1569 89
imp 1554 1570
imp 1571 89
+ 1435 1434
+ 1438 1437
+ 1573 1574
+ 1575 17
+ 1423 356
+ 1430 1426
+ 1577 1578
+ 1579 127
= 1576 1580
+ 356 1449
+ 1451 356
+ 1582 1583
+ 1584 1
+ 1434 1443
+ 1435 1445
+ 1586 1587
+ 1588 5
= 1585 1589
imp 1590 1476
imp 1581 1591
imp 99 1592
imp 1104 1593
imp 1572 1594
imp 1404 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
= 479 377
imp 1606 89
all 1607
imp 1608 89
imp 1609 123
all 1610
all 1611
* 998 161
+ 1613 1
* 717 163
= 1614 1615
imp 1616 89
all 1617
imp 1618 89
imp 1246 1619
imp 1239 1620
all 1621
all 1622
all 1623
all 1624
all 1625
all 1626
* 998 148
* 1628 148
+ 1629 1
* 717 150
* 1631 150
= 1630 1632
imp 1633 89
all 1634
imp 1635 89
imp 1246 1636
imp 1239 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
+ 0 0
+ 1645 17
+ 1265 717
+ 1647 127
= 1646 1648
+ 998 142
+ 1650 1
+ 1645 5
= 1651 1652
imp 1653 1476
imp 1649 1654
imp 99 1655
imp 1104 1656
imp 1422 1657
imp 1404 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
* 1423 717
+ 1669 1
= 1670 1409
imp 1671 89
all 1672
imp 1673 89
* 1265 127
* 1675 127
= 1162 1676
imp 1677 89
all 1678
imp 1679 89
= 127 1259
= 142 25
imp 310 89
imp 1682 1683
imp 1681 1684
imp 1680 1685
imp 1674 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
+ 1385 1
= 1695 1381
imp 1696 89
all 1697
imp 1698 89
+ 1265 17
= 1700 1492
+ 998 5
= 143 1702
imp 1703 1134
imp 1701 1704
imp 99 1705
imp 1104 1706
imp 1416 1707
imp 1699 1708
all 1709
all 1710
all 1711
all 1712
all 1713
all 1714
all 1715
all 1716
all 1717
s 148
+ 1719 1
= 1720 150
imp 1721 89
all 1722
imp 1723 89
imp 123 1724
imp 451 1725
all 1726
all 1727
all 1728
all 1729
+ 1235 1
= 1731 1232
imp 1732 89
all 1733
imp 1734 89
imp 1636 1246
imp 1735 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
imp 1703 1476
imp 1701 1744
imp 99 1745
imp 1104 1746
imp 1416 1747
imp 1699 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
+ 0 717
+ 1759 17
+ 1265 0
+ 1761 127
= 1760 1762
+ 998 0
+ 1764 1
+ 0 142
+ 1766 5
= 1765 1767
imp 1768 1476
imp 1763 1769
imp 99 1770
imp 1104 1771
imp 1572 1772
imp 1404 1773
all 1774
all 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
all 1782
imp 1356 1348
= 1531 1412
imp 1785 89
all 1786
imp 1787 89
imp 1356 1788
= 1393 1409
imp 1790 89
all 1791
imp 1792 89
imp 1356 1793
imp 1794 89
imp 1789 1795
imp 1796 89
imp 1797 89
imp 1784 1798
imp 1799 89
imp 1763 1654
imp 99 1801
imp 1104 1802
imp 1800 1803
imp 1404 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
= 998 0
imp 1356 1815
imp 1815 89
imp 1817 1699
imp 1818 89
imp 1559 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
+ 1761 17
+ 1759 127
= 1825 1826
+ 1766 1
+ 1764 5
= 1828 1829
imp 1830 1476
imp 1827 1831
imp 99 1832
imp 1104 1833
imp 1422 1834
imp 1824 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
all 1843
all 1844
+ 1647 17
+ 1645 127
= 1846 1847
+ 1645 1
+ 1650 5
= 1849 1850
imp 1851 1476
imp 1848 1852
imp 99 1853
imp 1104 1854
imp 1572 1855
imp 1824 1856
all 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
all 1865
imp 1848 1831
imp 99 1867
imp 1104 1868
imp 1800 1869
imp 1824 1870
all 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
= 1531 1385
imp 1881 89
all 1882
imp 1883 89
imp 1356 1884
= 1393 1381
imp 1886 89
all 1887
imp 1888 89
imp 1356 1889
imp 1890 89
imp 1885 1891
imp 1892 89
imp 1893 89
imp 1784 1894
imp 1895 89
imp 1827 1654
imp 99 1897
imp 1104 1898
imp 1422 1899
imp 1896 1900
all 1901
all 1902
all 1903
all 1904
all 1905
all 1906
all 1907
all 1908
all 1909
imp 1848 1769
imp 99 1911
imp 1104 1912
imp 1572 1913
imp 1896 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
+ 717 17
= 1925 1257
* 1265 17
* 1927 17
= 1137 1928
imp 1929 89
all 1930
imp 1931 89
imp 984 1932
* 1265 5
* 1934 5
+ 1935 1
= 1936 1148
imp 1937 89
all 1938
imp 1939 89
imp 207 1940
imp 1941 89
imp 1933 1942
imp 1943 89
imp 1944 89
imp 1134 1945
imp 1946 89
imp 1494 1947
imp 1926 1948
imp 99 1949
imp 1104 1950
all 1951
all 1952
all 1953
all 1954
all 1955
all 1956
all 1957
imp 1848 1654
imp 99 1959
imp 1104 1960
imp 1800 1961
imp 1896 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
v n11
v n10
* 1973 1974
= 1975 0
* 1383 1261
= 1977 0
* 1265 998
= 1979 0
* 717 142
= 1981 0
= 1974 0
imp 1983 89
= 1261 0
imp 1984 1985
* 51 1973
* 1987 1973
+ 1988 1
v n13
* 1990 1974
* 1991 1974
= 1989 1992
imp 1993 89
all 1994
imp 1995 89
imp 1984 1996
imp 1985 89
* 1990 1383
* 1999 1383
+ 2000 1
v n12
* 51 2002
* 2003 2002
= 2001 2004
imp 2005 89
all 2006
imp 2007 89
imp 1998 2008
imp 2009 89
imp 1997 2010
imp 2011 89
imp 2012 89
imp 1986 2013
imp 2014 89
imp 1817 1553
+ 1267 1
* 1990 998
* 2018 998
= 2017 2019
imp 2020 89
all 2021
imp 2022 89
imp 1817 2023
* 1990 717
* 2025 717
+ 2026 1
= 2027 1381
imp 2028 89
all 2029
imp 2030 89
imp 1560 2031
imp 2032 89
imp 2024 2033
imp 2034 89
imp 2035 89
imp 2016 2036
imp 2037 89
+ 1973 1265
+ 2039 17
+ 1974 998
+ 2041 127
= 2040 2042
+ 1383 717
+ 2044 1
+ 1261 142
+ 2046 5
= 2045 2047
* 1990 17
* 2049 17
= 1137 2050
imp 2051 89
all 2052
imp 2053 89
imp 984 2054
* 1990 5
* 2056 5
+ 2057 1
= 2058 1148
imp 2059 89
all 2060
imp 2061 89
imp 207 2062
imp 2063 89
imp 2055 2064
imp 2065 89
imp 2066 89
imp 1134 2067
imp 2068 89
imp 2048 2069
imp 2043 2070
imp 99 2071
imp 1104 2072
imp 2038 2073
imp 2015 2074
imp 1982 2075
imp 1980 2076
imp 1978 2077
imp 1976 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
* 69 70
= 2093 0
imp 99 2094
all 2095
all 2096
all 2097
* 161 17
= 1731 2099
imp 2100 89
all 2101
imp 2102 89
* 5 127
* 717 2104
* 2105 2104
+ 2106 1
* 5 17
* 142 2108
* 2109 2108
= 2107 2110
imp 2111 89
all 2112
imp 2113 89
imp 2103 2114
all 2115
all 2116
all 2117
all 2118
all 2119
= 1137 1241
imp 2121 89
all 2122
imp 2123 89
imp 984 2124
* 998 5
* 2126 5
+ 2127 1
= 2128 1148
imp 2129 89
all 2130
imp 2131 89
imp 207 2132
imp 2133 89
imp 2125 2134
imp 2135 89
imp 2136 89
imp 1134 2137
imp 2138 89
= 161 0
imp 2140 89
= 753 0
imp 2141 2142
* 51 1234
* 2144 1234
+ 2145 1
* 998 1138
* 2147 1138
= 2146 2148
imp 2149 89
all 2150
imp 2151 89
imp 2141 2152
imp 2142 89
* 998 718
* 2155 718
+ 2156 1
* 51 1981
* 2158 1981
= 2157 2159
imp 2160 89
all 2161
imp 2162 89
imp 2154 2163
imp 2164 89
imp 2153 2165
imp 2166 89
imp 2167 89
imp 2143 2168
imp 2169 89
imp 2139 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
imp 2154 623
* 51 718
* 2179 718
+ 2180 1
* 1981 142
= 2181 2182
imp 2183 89
all 2184
imp 2185 89
imp 2154 2186
* 51 1138
* 2188 1138
= 1731 2189
imp 2190 89
all 2191
imp 2192 89
imp 984 2193
imp 2194 89
imp 2187 2195
imp 2196 89
imp 2197 89
imp 2178 2198
imp 2199 89
imp 1159 2200
all 2201
all 2202
all 2203
all 2204
all 2205
* 1973 998
* 2207 998
= 2017 2208
imp 2209 89
all 2210
imp 2211 89
imp 1817 2212
* 1973 717
* 2214 717
+ 2215 1
= 2216 1381
imp 2217 89
all 2218
imp 2219 89
imp 1560 2220
imp 2221 89
imp 2213 2222
imp 2223 89
imp 2224 89
imp 2016 2225
imp 2226 89
+ 1384 1427
* 1974 1261
+ 2229 356
* 2230 717
* 0 1261
* 1974 0
+ 2232 2233
* 2234 142
+ 2231 2235
+ 2228 2236
+ 2237 17
* 0 1265
* 1383 998
+ 2239 2240
* 2234 717
* 2230 142
+ 2242 2243
+ 2241 2244
+ 2245 127
= 2238 2246
+ 1411 1443
* 1261 1265
+ 2249 1427
+ 2248 2250
+ 2251 1
* 1383 142
+ 1435 2253
+ 2239 1262
+ 2254 2255
+ 2256 5
= 2252 2257
* 1973 17
* 2259 17
= 1137 2260
imp 2261 89
all 2262
imp 2263 89
imp 984 2264
* 1973 5
* 2266 5
+ 2267 1
= 2268 1148
imp 2269 89
all 2270
imp 2271 89
imp 207 2272
imp 2273 89
imp 2265 2274
imp 2275 89
imp 2276 89
imp 1134 2277
imp 2278 89
imp 2258 2279
imp 2247 2280
imp 99 2281
imp 1104 2282
imp 2227 2283
imp 1982 2284
imp 1980 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
all 2292
all 2293
all 2294
all 2295
all 2296
= 1731 1148
imp 2298 89
all 2299
imp 2300 89
imp 1329 1522
imp 2301 2302
all 2303
all 2304
all 2305
all 2306
all 2307
+ 1428 1427
* 2309 142
+ 356 1262
* 2311 0
+ 2310 2312
+ 1436 2313
+ 2314 17
* 2311 142
* 2309 0
+ 2316 2317
+ 1424 2318
+ 2319 127
= 2315 2320
+ 1453 1
+ 1447 5
= 2322 2323
imp 2324 1476
imp 2321 2325
imp 99 2326
imp 1104 2327
imp 1422 2328
imp 1824 2329
all 2330
all 2331
all 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
imp 1517 1340
imp 2301 2340
all 2341
all 2342
all 2343
all 2344
all 2345
+ 2317 2316
+ 1577 2347
+ 2348 17
+ 2312 2310
+ 1573 2350
+ 2351 127
= 2349 2352
+ 1588 1
+ 1584 5
= 2354 2355
imp 2356 1476
imp 2353 2357
imp 99 2358
imp 1104 2359
imp 1572 2360
imp 1824 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
all 2370
* 1973 1265
* 1974 998
+ 2372 2373
* 2002 1383
+ 2375 2232
* 2376 717
* 0 1383
* 2002 1261
+ 2378 2379
* 2380 142
+ 2377 2381
+ 2374 2382
+ 2383 17
* 1974 1265
+ 2385 2207
* 2380 717
* 2376 142
+ 2387 2388
+ 2386 2389
+ 2390 127
= 2384 2391
* 1974 142
+ 2214 2393
+ 1384 1262
+ 2394 2395
+ 2396 1
* 1974 717
* 1973 142
+ 2398 2399
+ 2249 2240
+ 2400 2401
+ 2402 5
= 2397 2403
imp 2404 2069
imp 2392 2405
imp 99 2406
imp 1104 2407
imp 2038 2408
imp 2015 2409
imp 1982 2410
imp 1980 2411
imp 1978 2412
imp 1976 2413
all 2414
all 2415
all 2416
all 2417
all 2418
all 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
all 2426
* 751 5
= 1359 2428
imp 2429 89
all 2430
imp 2431 89
imp 1356 2432
* 142 0
* 2434 0
+ 2435 1
* 820 17
= 2436 2437
imp 2438 89
all 2439
imp 2440 89
imp 1356 2441
imp 2442 89
imp 2433 2443
imp 2444 89
imp 2445 89
imp 1784 2446
imp 2447 89
all 2448
all 2449
all 2450
all 2451
+ 2437 1
= 2453 2428
imp 2454 89
all 2455
imp 2456 89
imp 310 2457
= 2436 1358
imp 2459 89
all 2460
imp 2461 89
imp 1356 2462
imp 2463 89
imp 2458 2464
imp 2465 89
imp 2466 89
imp 1349 2467
imp 2468 89
imp 2469 2457
imp 2457 2469
imp 2471 89
imp 2470 2472
imp 2473 89
all 2474
all 2475
all 2476
all 2477
= 1731 1241
imp 2479 89
all 2480
imp 2481 89
imp 984 2482
= 2128 2182
imp 2484 89
all 2485
imp 2486 89
imp 207 2487
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 89
imp 1134 2492
imp 2493 89
imp 207 623
imp 2483 89
imp 2488 2496
imp 2497 89
imp 2498 89
imp 2495 2499
imp 2500 89
imp 2494 2501
imp 2501 2494
imp 2503 89
imp 2502 2504
imp 2505 89
all 2506
all 2507
all 2508
all 2509
all 2510
all 2511
= 1359 2435
imp 2513 89
all 2514
imp 2515 89
imp 1356 2516
+ 2428 1
= 2518 2437
imp 2519 89
all 2520
imp 2521 89
imp 207 2522
imp 2523 89
imp 2517 2524
imp 2525 89
imp 2526 89
imp 1530 2527
imp 2528 89
imp 2529 2522
imp 2522 2529
imp 2531 89
imp 2530 2532
imp 2533 89
all 2534
all 2535
all 2536
all 2537
imp 2469 89
imp 2539 2529
all 2540
all 2541
all 2542
all 2543
imp 2494 89
+ 2182 1
= 2546 2127
imp 2547 89
all 2548
imp 2549 89
imp 1160 2550
= 1242 1235
imp 2552 89
all 2553
imp 2554 89
imp 310 2555
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 89
imp 1161 2560
imp 2561 89
imp 2545 2562
imp 99 2563
imp 1104 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
imp 231 1114
all 2572
all 2573
= 150 25
+ 127 17
= 2576 8
imp 2575 2577
imp 99 2578
imp 1104 2579
all 2580
all 2581
all 2582
all 2583
+ 163 70
+ 69 342
* 2585 2586
= 2587 0
imp 99 2588
imp 1104 2589
all 2590
all 2591
all 2592
all 2593
+ 1675 1240
+ 1495 1443
* 2596 5
* 1261 142
+ 1435 2598
* 2599 1
+ 2597 2600
+ 2595 2601
* 998 127
+ 2603 1927
* 2599 5
* 2596 1
+ 2605 2606
+ 2604 2607
= 2602 2608
* 998 1
+ 1934 2610
+ 1234 161
+ 2611 2612
* 1265 1
+ 2126 2614
+ 872 1138
+ 2615 2616
= 2613 2617
+ 1265 998
* 2619 2576
+ 717 142
* 1261 2621
* 2622 8
= 2620 2623
* 2619 8
* 2621 2576
= 2625 2626
imp 2627 89
imp 2624 2628
imp 2629 89
imp 2618 2630
imp 2609 2631
imp 99 2632
imp 1104 2633
imp 1982 2634
imp 1980 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
* 161 1
= 163 2646
imp 925 984
imp 2648 89
imp 2649 89
imp 2650 1114
imp 557 2651
imp 2647 2652
imp 1133 2653
all 2654
all 2655
all 2656
all 2657
all 2658
= 1383 1089
imp 2660 89
all 2661
= 2619 0
= 2621 0
imp 2664 89
imp 2663 2665
imp 2666 89
imp 2667 89
= 2576 0
imp 2669 565
imp 2670 89
imp 2668 2671
imp 2618 2672
imp 2609 2673
imp 99 2674
imp 1104 2675
imp 1982 2676
imp 1980 2677
imp 2662 2678
all 2679
all 2680
all 2681
all 2682
all 2683
all 2684
all 2685
all 2686
all 2687
imp 1377 1817
imp 2689 89
imp 1405 1560
imp 2691 89
imp 1378 1405
= 1382 2026
imp 2694 89
all 2695
imp 2696 89
imp 1378 2697
+ 2019 1
= 2699 1267
imp 2700 89
all 2701
imp 2702 89
imp 1406 2703
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2693 2708
imp 2709 89
hyp
imp 207 1815
* 51 5
* 2713 5
+ 2714 1
v n14
* 2716 998
* 2717 998
= 2715 2718
imp 2719 89
all 2720
imp 2721 89
imp 207 2722
* 2716 1265
* 2724 1265
+ 2725 1
= 2726 1381
imp 2727 89
all 2728
imp 2729 89
imp 1817 2730
imp 2731 89
imp 2723 2732
imp 2733 89
imp 2734 89
imp 2712 2735
imp 2736 89
= 1 1261
refl 1265
law 2739
subst 2738 1265 0 2711 2740
= 1531 2718
imp 2742 89
all 2743
imp 2744 89
imp 1356 2745
= 2726 2714
imp 2747 89
all 2748
imp 2749 89
imp 1817 2750
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 89
imp 1816 2755
imp 2756 89
= 1 1265
refl 998
law 2759
subst 2758 998 0 2711 2760
* 2716 5
* 2762 5
+ 2763 1
= 2764 1361
imp 2765 89
all 2766
imp 2767 89
imp 207 2768
imp 2769 89
imp 2746 2770
imp 2771 89
imp 2772 89
imp 1530 2773
imp 2774 89
= 1 998
refl 717
law 2777
subst 2776 717 0 2711 2778
= 1531 2763
imp 2780 89
all 2781
imp 2782 89
imp 1356 2783
* 2716 0
* 2785 0
+ 2786 1
= 2787 1361
imp 2788 89
all 2789
imp 2790 89
imp 1356 2791
imp 2792 89
imp 2784 2793
imp 2794 89
imp 2795 89
imp 1784 2796
imp 2797 89
= 1 717
refl 142
law 2800
subst 2799 142 0 2711 2801
v n15
* 2803 5
* 2804 5
= 1531 2805
imp 2806 89
all 2807
imp 2808 89
imp 1356 2809
* 2803 0
* 2811 0
+ 2812 1
= 2813 1324
imp 2814 89
all 2815
imp 2816 89
imp 1356 2817
imp 2818 89
imp 2810 2819
imp 2820 89
imp 2821 89
imp 1784 2822
imp 2823 89
all 2824
v n16
* 2826 5
* 2827 5
= 1359 2828
imp 2829 89
all 2830
imp 2831 89
imp 1356 2832
* 2826 0
* 2834 0
+ 2835 1
= 2836 2437
imp 2837 89
all 2838
imp 2839 89
imp 1356 2840
imp 2841 89
imp 2833 2842
imp 2843 89
imp 2844 89
imp 1784 2845
imp 2846 89
all 2847
all 2848
spec 2451 2002 2711
spec 2849 51 2850
spec 2825 0 2851
spec 2798 0 2852
subst 2798 0 142 2802 2853
subst 2775 0 717 2779 2854
subst 2757 0 998 2761 2855
subst 2737 0 1265 2741 2856
mp 2710 2711 2857
intro 2858
mp 1553 2711 2711
intro 2860
intro 2861
mp 2691 2711 2862
intro 2863
dne 2864
mp 1553 2859 2865
intro 2866
mp 1405 2711 2711
intro 2868
intro 2869
mp 2691 2711 2870
intro 2871
dne 2872
mp 1405 2867 2873
intro 2874
+ 998 1
= 2876 0
imp 1815 207
imp 2878 89
imp 2877 2879
spec 2573 717 2711
spec 2880 142 2881
mp 2664 2882 2711
mp 2692 2875 2883
intro 2884
mp 1815 2711 2711
intro 2886
intro 2887
mp 2689 2711 2888
intro 2889
dne 2890
mp 1815 2885 2891
intro 2892
mp 1377 2711 2711
intro 2894
intro 2895
mp 2689 2711 2896
intro 2897
dne 2898
mp 1377 2893 2899
intro 2900
+ 1261 1
= 2902 0
imp 1985 207
imp 2904 89
imp 2903 2905
spec 2573 1265 2711
spec 2906 998 2907
mp 2663 2908 2711
mp 2690 2901 2909
intro 2910
mp 2664 2711 2711
intro 2912
intro 2913
mp 2666 2711 2914
intro 2915
dne 2916
mp 2664 2911 2917
intro 2918
mp 2663 2711 2711
intro 2920
intro 2921
mp 2666 2711 2922
intro 2923
dne 2924
mp 2663 2919 2925
intro 2926
mp 2667 2927 2711
intro 2928
+ 1973 1974
= 2930 0
+ 1383 1261
= 2932 0
imp 2933 89
imp 2931 2934
imp 2935 89
imp 2936 89
= 2396 2402
= 2383 2390
= 1990 1089
imp 2940 89
all 2941
= 2716 1089
imp 2943 89
all 2944
* 2002 1973
= 2946 0
* 1974 1383
= 2948 0
= 2249 0
= 2610 0
+ 2379 2372
+ 1991 2378
* 2953 998
* 0 1974
+ 2955 1999
* 2956 1
+ 2954 2957
+ 2952 2958
* 1973 1261
* 2002 1265
+ 2960 2961
* 2956 998
* 2953 1
+ 2963 2964
+ 2962 2965
= 2959 2966
* 2002 998
* 1973 1
+ 2968 2969
+ 2229 1384
+ 2970 2971
* 2002 1
+ 2207 2973
+ 1977 2385
+ 2974 2975
= 2972 2976
+ 2002 1973
= 2978 0
+ 1974 1383
= 2980 0
imp 2981 89
imp 2979 2982
imp 2983 89
imp 2984 89
+ 1261 1265
= 2986 0
imp 2877 89
imp 2987 2988
imp 2989 89
imp 2985 2990
imp 2977 2991
imp 2967 2992
imp 2951 2993
imp 2950 2994
imp 2949 2995
imp 2947 2996
imp 2945 2997
= 2803 1089
imp 2999 89
all 3000
* 1990 2002
= 3002 0
+ 1999 2379
* 2716 1973
+ 3005 2955
* 3006 5
* 0 1973
* 2716 1974
+ 3008 3009
* 3010 1
+ 3007 3011
+ 3004 3012
* 1990 1261
+ 2375 3014
* 3010 5
* 3006 1
+ 3016 3017
+ 3015 3018
= 3013 3019
+ 2056 2973
* 1973 1383
+ 3022 2229
+ 3021 3023
* 2002 5
* 1990 1
+ 3025 3026
+ 2948 2960
+ 3027 3028
= 3024 3029
+ 1990 2002
= 3031 0
imp 2931 89
imp 3032 3033
imp 3034 89
imp 3035 89
imp 2933 565
imp 3037 89
imp 3036 3038
imp 3030 3039
imp 3020 3040
imp 99 3041
imp 1978 3042
imp 1976 3043
imp 3003 3044
imp 3001 3045
all 3046
= 2826 1089
imp 3048 89
all 3049
* 2716 1990
= 3051 0
* 1974 17
= 3053 0
+ 3009 2049
* 2803 2002
+ 3056 3008
* 3057 5
* 0 2002
* 2803 1973
+ 3059 3060
* 3061 1
+ 3058 3062
+ 3055 3063
* 2716 17
+ 1991 3065
* 3061 5
* 3057 1
+ 3067 3068
+ 3066 3069
= 3064 3070
+ 2762 3026
* 2002 1974
+ 3073 2259
+ 3072 3074
* 2716 1
+ 2056 3076
* 2002 17
+ 1975 3078
+ 3077 3079
= 3075 3080
+ 2716 1990
= 3082 0
imp 2979 89
imp 3083 3084
imp 3085 89
imp 3086 89
+ 1974 17
= 3088 0
imp 3089 565
imp 3090 89
imp 3087 3091
imp 3081 3092
imp 3071 3093
imp 99 3094
imp 3054 3095
imp 2947 3096
imp 3052 3097
imp 3050 3098
all 3099
all 3100
v n17
= 3102 1089
imp 3103 89
all 3104
* 2803 2716
= 3106 0
* 2803 127
+ 3108 3065
* 2826 1990
+ 3110 3059
* 3111 5
* 0 1990
* 2826 2002
+ 3113 3114
* 3115 1
+ 3112 3116
+ 3109 3117
* 2716 127
* 2803 17
+ 3119 3120
* 3115 5
* 3111 1
+ 3122 3123
+ 3121 3124
= 3118 3125
+ 2804 3076
* 1990 127
+ 3128 3078
+ 3127 3129
* 2803 1
+ 2762 3131
* 2002 127
+ 3133 2049
+ 3132 3134
= 3130 3135
+ 2803 2716
= 3137 0
imp 3032 89
imp 3138 3139
imp 3140 89
imp 3141 89
imp 3142 2671
imp 3136 3143
imp 3126 3144
imp 99 3145
imp 1104 3146
imp 3003 3147
imp 3107 3148
imp 3105 3149
all 3150
all 3151
all 3152
v n18
= 3154 1089
imp 3155 89
all 3156
* 2826 2803
= 3158 0
* 2716 142
= 3160 0
* 2826 127
+ 3162 3120
* 3102 2716
+ 3164 1443
* 3165 5
* 0 2716
* 3102 142
+ 3167 3168
* 3169 1
+ 3166 3170
+ 3163 3171
* 2826 17
+ 3108 3173
* 3169 5
* 3165 1
+ 3175 3176
+ 3174 3177
= 3172 3178
+ 2827 3131
+ 3119 161
+ 3180 3181
* 2826 1
+ 2804 3183
+ 872 3065
+ 3184 3185
= 3182 3186
+ 2826 2803
= 3188 0
+ 2716 142
= 3190 0
imp 3191 89
imp 3189 3192
imp 3193 89
imp 3194 89
imp 3195 2671
imp 3187 3196
imp 3179 3197
imp 99 3198
imp 1104 3199
imp 3161 3200
imp 3159 3201
imp 3157 3202
all 3203
all 3204
all 3205
all 3206
v n19
= 3208 1089
imp 3209 89
all 3210
* 3102 2826
= 3212 0
* 3102 127
+ 3214 3173
* 3154 717
+ 3216 1443
* 3217 5
* 3154 142
+ 1435 3219
* 3220 1
+ 3218 3221
+ 3215 3222
* 3102 17
+ 3162 3224
* 3220 5
* 3217 1
+ 3226 3227
+ 3225 3228
= 3223 3229
* 3102 5
+ 3231 3183
+ 3232 2612
* 3102 1
+ 2827 3234
+ 3235 2616
= 3233 3236
+ 3102 2826
= 3238 0
imp 3239 2665
imp 3240 89
imp 3241 89
imp 3242 2671
imp 3237 3243
imp 3230 3244
imp 99 3245
imp 1104 3246
imp 1982 3247
imp 3213 3248
imp 3211 3249
all 3250
all 3251
all 3252
all 3253
all 3254
v n20
= 3256 1089
imp 3257 89
all 3258
* 3154 998
= 3260 0
* 3154 127
+ 3262 1240
* 3208 717
+ 3264 1443
* 3265 5
* 3208 142
+ 1435 3267
* 3268 1
+ 3266 3269
+ 3263 3270
* 3154 17
+ 2603 3272
* 3268 5
* 3265 1
+ 3274 3275
+ 3273 3276
= 3271 3277
* 3154 5
+ 3279 2610
+ 3280 2612
* 3154 1
+ 2126 3282
+ 3283 2616
= 3281 3284
+ 3154 998
= 3286 0
imp 3287 2665
imp 3288 89
imp 3289 89
imp 3290 2671
imp 3285 3291
imp 3278 3292
imp 99 3293
imp 1104 3294
imp 1982 3295
imp 3261 3296
imp 3259 3297
all 3298
all 3299
all 3300
all 3301
all 3302
all 3303
v n21
= 3305 1089
imp 3306 89
all 3307
* 3256 717
+ 3309 1443
* 3310 5
* 3256 142
+ 1435 3312
* 3313 1
+ 3311 3314
+ 2595 3315
* 3313 5
* 3310 1
+ 3317 3318
+ 2604 3319
= 3316 3320
imp 3321 2673
imp 99 3322
imp 1104 3323
imp 1982 3324
imp 1980 3325
imp 3308 3326
all 3327
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
spec 2687 2002 2711
spec 3334 1973 3335
spec 3304 1974 3336
spec 3255 1383 3337
spec 3207 1261 3338
spec 3153 1265 3339
spec 3101 998 3340
spec 3047 717 3341
spec 2998 142 3342
mp 2942 3343 2711
mp 1976 3344 2711
mp 1978 3345 2711
mp 1980 3346 2711
mp 1982 3347 2711
* 2956 717
+ 2954 3349
+ 2952 3350
= 3351 1
+ 2383 0
+ 3351 0
= 3354 1
+ 2390 0
* 2953 717
+ 2963 3357
+ 2962 3358
+ 3359 0
= 3360 1
* 1383 2002
* 142 3362
* 1261 2002
* 717 3364
* 998 1973
* 1265 1974
+ 3366 3367
+ 3365 3368
+ 3363 3369
= 1 3359
= 3359 1
+ 3363 3365
+ 3368 3373
* 1265 2002
* 1261 1973
+ 3375 3376
* 1974 1990
* 717 3378
* 1383 1990
* 998 3380
+ 3379 3381
+ 3377 3382
= 3383 1
+ 3365 3367
+ 3363 3385
+ 3366 3386
+ 3381 3376
+ 3379 3388
+ 3375 3389
= 3390 1
+ 3366 3385
+ 3363 3392
+ 3375 3388
+ 3379 3394
+ 3379 1
= 3395 3396
+ 3381 1
+ 3375 3398
+ 3375 1
+ 3381 3400
= 3399 3401
* 1261 1990
+ 3403 8
+ 3403 1
+ 5 3405
= 3404 3406
all 3407
spec 34 3366 2711
spec 3408 3365 3409
spec 3402 3367 3410
refl 3393
law 3412
subst 3397 3392 3369 3411 3413
+ 3375 3396
+ 3379 3400
= 3415 3416
spec 3408 3363 3409
spec 3417 3385 3418
subst 3391 3393 3370 3414 3419
+ 3367 3373
+ 3366 3421
+ 3376 3382
+ 3375 3423
= 3424 3400
= 3423 1
+ 3367 3365
+ 3363 3427
+ 3376 3381
+ 3379 3429
= 3430 3396
+ 3376 1
+ 1 3376
= 3432 3433
spec 15 3367 2711
spec 3434 3365 3435
refl 3428
law 3437
subst 3431 3427 3385 3436 3438
+ 3376 3396
+ 3379 3432
= 3440 3441
+ 3362 8
+ 3362 1
+ 5 3444
= 3443 3445
all 3446
spec 34 3367 2711
spec 3447 3363 3448
spec 3442 3365 3449
subst 3426 3428 3386 3439 3450
refl 3422
law 3452
subst 3425 3421 3386 3451 3453
+ 3377 1
+ 3375 3432
= 3455 3456
+ 3403 5
+ 3458 1
= 3459 3404
all 3460
spec 23 3366 2711
spec 3461 3367 3462
spec 3457 3373 3463
subst 3384 3422 3387 3454 3464
subst 3384 3387 3370 3420 3465
+ 3368 2389
+ 3377 3358
= 3468 3455
= 3358 1
+ 3365 3363
+ 1 3381
= 3398 3472
spec 15 3365 2711
spec 3473 3363 3474
+ 3365 2388
+ 3381 3357
= 3477 3398
= 3357 1
* 3362 142
* 3378 717
= 3481 1
* 142 2002
* 1383 3483
* 717 1990
* 1974 3485
= 3486 1
* 142 1383
* 3488 2002
* 717 1974
* 3490 1
* 1974 1
* 717 3492
= 3491 3493
* 2126 1
* 998 59
= 3495 3496
all 3497
spec 86 142 2711
spec 3498 1383 3499
spec 3494 2002 3500
* 2253 2002
* 2398 1990
* 1 1990
= 3503 3504
* 1 1974
= 3492 3506
spec 66 1383 2711
spec 3507 142 3508
refl 3502
law 3510
subst 3505 2253 3488 3509 3511
= 1 3503
* 2398 1
* 1974 720
= 3514 3515
* 2266 1
* 1973 59
= 3517 3518
all 3519
spec 86 1383 2711
spec 3520 142 3521
spec 3516 2002 3522
subst 3513 3502 3484 3523 3511
subst 3487 3502 3489 3512 3524
subst 3487 3489 3363 3501 3525
* 2002 142
* 1383 3527
* 1974 2025
= 3529 3492
= 3026 3504
spec 66 2002 2711
spec 3531 142 3532
refl 3528
law 3534
subst 3530 3527 3483 3533 3535
* 3378 1
* 1974 3026
= 3537 3538
spec 3520 2002 3521
spec 3539 142 3540
subst 3482 3528 3484 3536 3541
subst 3482 3484 3363 3526 3542
* 1 717
= 3357 3544
= 2953 1
+ 3362 0
add0 3362
law 3548
+ 3362 2232
+ 3378 2378
+ 3378 1
= 3551 3552
spec 49 1261 2711
refl 3550
law 3555
subst 3553 2232 0 3554 3556
+ 1 2378
= 2953 3558
spec 3531 1383 3532
refl 2376
law 3561
subst 3559 2375 3362 3560 3562
subst 3546 3550 3547 3557 3563
subst 3546 3547 3362 3549 3564
refl 2388
law 3566
subst 3545 2376 3362 3565 3567
subst 3479 3480 3363 3543 3568
refl 3476
law 3570
subst 3478 2388 3363 3569 3571
+ 1 3357
= 3358 3573
= 2963 1
* 3364 717
* 3380 998
= 3577 1
* 717 2002
* 1261 3579
* 998 1990
* 1383 3581
= 3582 1
* 717 1261
* 3584 2002
* 998 1383
* 3586 1
* 1383 1
* 998 3588
= 3587 3589
* 1934 1
* 1265 59
= 3591 3592
all 3593
spec 86 717 2711
spec 3594 1261 3595
spec 3590 2002 3596
* 1495 2002
* 2240 1990
= 3599 3504
* 1 1383
= 3588 3601
spec 66 1261 2711
spec 3602 717 3603
refl 3598
law 3605
subst 3600 1495 3584 3604 3606
= 1 3599
* 2240 1
* 1383 2610
= 3609 3610
* 1974 5
* 3612 1
* 1974 59
= 3613 3614
all 3615
spec 86 1261 2711
spec 3616 717 3617
spec 3611 2002 3618
subst 3608 3598 3580 3619 3606
subst 3583 3598 3585 3607 3620
subst 3583 3585 3365 3597 3621
* 2002 717
* 1261 3623
* 1383 2018
= 3625 3588
spec 3531 717 3532
refl 3624
law 3628
subst 3626 3623 3579 3627 3629
* 3380 1
* 1383 3026
= 3631 3632
spec 3616 2002 3617
spec 3633 717 3634
subst 3578 3624 3580 3630 3635
subst 3578 3580 3365 3622 3636
* 1 998
= 2963 3638
= 2956 1
+ 0 3364
spec 3 3364 2711
+ 0 2379
+ 0 1999
= 3644 2
spec 3531 1261 3532
refl 3643
law 3647
subst 3645 2379 3364 3646 3648
+ 1 1999
= 2956 3650
spec 49 1383 2711
refl 2380
law 3653
subst 3651 2378 0 3652 3654
subst 3640 3643 3641 3649 3655
subst 3640 3641 3364 3642 3656
refl 2387
law 3658
subst 3639 2380 3364 3657 3659
subst 3575 3576 3365 3637 3660
refl 2389
law 3662
subst 3574 2387 3365 3661 3663
subst 3470 3476 3471 3572 3664
subst 3470 3471 3373 3475 3665
refl 3467
law 3667
subst 3469 2389 3373 3666 3668
+ 1 3358
= 3359 3670
= 2962 1
+ 3367 3366
spec 3434 3366 3435
+ 3367 2207
+ 3376 2961
= 3676 3432
* 1 2002
= 2973 3678
spec 66 1973 2711
spec 3679 998 3680
refl 3675
law 3682
subst 3677 2207 3366 3681 3683
+ 1 2961
= 2962 3685
* 1 1973
= 2969 3687
spec 66 1974 2711
spec 3688 1265 3689
refl 2386
law 3691
subst 3686 2385 3367 3690 3692
subst 3672 3675 3673 3684 3693
subst 3672 3673 3368 3674 3694
refl 2390
law 3696
subst 3671 2386 3368 3695 3697
subst 3372 3467 3374 3669 3698
subst 3372 3374 3370 3466 3699
subst 3371 2390 3370 3700 3697
+ 3370 0
add0 3370
law 3703
+ 1 0
= 3360 3705
refl 3356
law 3707
subst 3706 2390 3370 3700 3708
subst 3361 3702 3370 3704 3709
subst 3361 3370 2390 3701 3710
+ 3359 1
= 3354 3712
+ 3351 1
+ 3359 142
= 3714 3715
subst 3716 17 0 2711 2711
subst 3713 127 0 2711 3717
subst 3355 3356 2390 3711 3718
* 142 3364
* 717 3362
* 998 1974
* 1265 1973
+ 3722 3723
+ 3721 3724
+ 3720 3725
= 1 3354
+ 3726 0
add0 3726
law 3729
= 3354 3705
+ 3720 3721
+ 3724 3732
+ 3723 3364
* 717 3380
* 998 3378
+ 3735 3736
+ 3734 3737
= 3738 1
+ 3721 3723
+ 3720 3740
+ 3722 3741
+ 3736 3364
+ 3735 3743
+ 3723 3744
= 3745 1
+ 3722 3740
+ 3720 3747
+ 3723 3743
+ 3735 3749
+ 3735 1
= 3750 3751
+ 3736 1
+ 3723 3753
+ 3723 1
+ 3736 3755
= 3754 3756
+ 3364 8
+ 3364 1
+ 5 3759
= 3758 3760
all 3761
spec 34 3722 2711
spec 3762 3721 3763
spec 3757 3723 3764
refl 3748
law 3766
subst 3752 3747 3725 3765 3767
+ 3723 3751
+ 3735 3755
= 3769 3770
spec 3762 3720 3763
spec 3771 3740 3772
subst 3746 3748 3726 3768 3773
+ 3723 3732
+ 3722 3775
+ 3364 3737
+ 3723 3777
= 3778 3755
= 3777 1
+ 3723 3721
+ 3720 3781
+ 3364 3736
+ 3735 3783
= 3784 3751
+ 1 3364
= 3759 3786
spec 15 3723 2711
spec 3787 3721 3788
refl 3782
law 3790
subst 3785 3781 3740 3789 3791
+ 3364 3751
+ 3735 3759
= 3793 3794
+ 3380 8
+ 3380 1
+ 5 3797
= 3796 3798
all 3799
spec 34 3723 2711
spec 3800 3720 3801
spec 3795 3721 3802
subst 3780 3782 3741 3792 3803
refl 3776
law 3805
subst 3779 3775 3741 3804 3806
+ 3734 1
+ 3723 3759
= 3808 3809
+ 3364 5
+ 3811 1
= 3812 3758
all 3813
spec 23 3722 2711
spec 3814 3723 3815
spec 3810 3732 3816
subst 3739 3776 3742 3807 3817
subst 3739 3742 3726 3774 3818
+ 3724 2382
+ 3734 3350
= 3821 3808
= 3350 1
+ 3721 3720
+ 1 3736
= 3753 3825
spec 15 3721 2711
spec 3826 3720 3827
+ 3721 2381
+ 3736 3349
= 3830 3753
= 3349 1
* 3364 142
* 3380 717
= 3834 1
* 1261 3483
* 1383 3485
= 3837 1
* 142 1261
* 3839 2002
* 717 1383
* 3841 1
* 717 3588
= 3842 3843
spec 3498 1261 3499
spec 3844 2002 3845
* 2598 2002
* 1411 1990
= 3848 3504
spec 3602 142 3603
refl 3847
law 3851
subst 3849 2598 3839 3850 3852
= 1 3848
* 1411 1
* 1383 720
= 3855 3856
spec 3616 142 3617
spec 3857 2002 3858
subst 3854 3847 3836 3859 3852
subst 3838 3847 3840 3853 3860
subst 3838 3840 3720 3846 3861
* 1261 3527
* 1383 2025
= 3864 3588
refl 3863
law 3866
subst 3865 3527 3483 3533 3867
spec 3633 142 3634
subst 3835 3863 3836 3868 3869
subst 3835 3836 3720 3862 3870
= 3349 3544
refl 2381
law 3873
subst 3872 2380 3364 3657 3874
subst 3832 3833 3720 3871 3875
refl 3829
law 3877
subst 3831 2381 3720 3876 3878
+ 1 3349
= 3350 3880
= 2954 1
* 3362 717
* 3378 998
= 3884 1
* 1383 3579
* 1974 3581
= 3887 1
* 3841 2002
* 3722 1
* 998 3492
= 3890 3891
spec 3594 1383 3595
spec 3892 2002 3893
* 1411 2002
* 2373 1990
= 3896 3504
spec 3507 717 3508
refl 3895
law 3899
subst 3897 1411 3841 3898 3900
= 1 3896
* 2373 1
* 1974 2610
= 3903 3904
spec 3520 717 3521
spec 3905 2002 3906
subst 3902 3895 3886 3907 3900
subst 3888 3895 3889 3901 3908
subst 3888 3889 3721 3894 3909
* 1383 3623
* 1974 2018
= 3912 3492
refl 3911
law 3914
subst 3913 3623 3579 3627 3915
spec 3539 717 3540
subst 3885 3911 3886 3916 3917
subst 3885 3886 3721 3910 3918
= 2954 3638
refl 2377
law 3921
subst 3920 2376 3362 3565 3922
subst 3882 3883 3721 3919 3923
refl 2382
law 3925
subst 3881 2377 3721 3924 3926
subst 3823 3829 3824 3879 3927
subst 3823 3824 3732 3828 3928
refl 3820
law 3930
subst 3822 2382 3732 3929 3931
+ 1 3350
= 3351 3933
= 2952 1
+ 3723 3722
spec 3787 3722 3788
+ 3723 2373
+ 3364 2372
= 3939 3759
spec 3688 998 3689
refl 3938
law 3942
subst 3940 2373 3722 3941 3943
+ 1 2372
= 2952 3945
spec 3679 1265 3680
refl 2374
law 3948
subst 3946 2372 3723 3947 3949
subst 3935 3938 3936 3944 3950
subst 3935 3936 3724 3937 3951
refl 2383
law 3953
subst 3934 2374 3724 3952 3954
subst 3352 3820 3733 3932 3955
subst 3352 3733 3726 3819 3956
refl 3353
law 3958
subst 3731 2383 3726 3957 3959
subst 3355 3728 3726 3730 3960
subst 3727 3353 3726 3961 3959
subst 3352 3726 3353 3962 3957
subst 3352 3353 2390 3719 3963
mp 2939 3348 3964
+ 2968 2214
+ 3966 2971
= 3967 1
+ 2396 0
+ 3967 0
= 3970 1
+ 2402 0
+ 2207 3623
+ 3973 2975
+ 3974 0
= 3975 1
* 142 1973
* 1265 1261
+ 3586 3978
+ 3490 3979
+ 3977 3980
= 1 3974
= 3974 1
+ 3977 3490
+ 3984 3979
+ 3579 3366
+ 3986 1
+ 3366 1
+ 3579 3988
= 3987 3989
+ 3581 5
+ 3991 1
+ 3581 8
= 3992 3993
all 3994
spec 23 3977 2711
spec 3995 3490 3996
spec 3990 3979 3997
+ 3984 2401
+ 3986 2975
= 4000 3987
= 2975 1
+ 3978 3586
* 1261 1383
+ 4004 1
+ 1 4004
= 4005 4006
spec 15 3978 2711
spec 4007 3586 4008
+ 3978 2240
+ 4004 2385
= 4011 4005
spec 3507 998 3508
refl 4010
law 4014
subst 4012 2240 3586 4013 4015
+ 1 2385
= 2975 4017
spec 3602 1265 3603
refl 2401
law 4020
subst 4018 2249 3978 4019 4021
subst 4002 4010 4003 4016 4022
subst 4002 4003 3979 4009 4023
refl 3999
law 4025
subst 4001 2401 3979 4024 4026
+ 1 2975
= 3974 4028
= 3973 1
+ 3490 3977
+ 1 3366
= 3988 4032
spec 15 3490 2711
spec 4033 3977 4034
+ 3490 2399
+ 3366 3623
= 4037 3988
spec 3679 142 3680
refl 4036
law 4040
subst 4038 2399 3977 4039 4041
+ 1 3623
= 3973 4043
spec 3688 717 3689
refl 2400
law 4046
subst 4044 2398 3490 4045 4047
subst 4030 4036 4031 4042 4048
subst 4030 4031 3984 4035 4049
refl 2402
law 4051
subst 4029 2400 3984 4050 4052
subst 3983 3999 3985 4027 4053
subst 3983 3985 3981 3998 4054
subst 3982 2402 3981 4055 4052
+ 3981 0
add0 3981
law 4058
= 3975 3705
refl 3972
law 4061
subst 4060 2402 3981 4055 4062
subst 3976 4057 3981 4059 4063
subst 3976 3981 2402 4056 4064
+ 3974 1
= 3970 4066
+ 3967 1
+ 3974 17
= 4068 4069
subst 4070 1 0 2711 2711
subst 4067 5 0 2711 4071
subst 3971 3972 2402 4065 4072
* 142 1974
* 717 1973
* 998 1261
* 1265 1383
+ 4076 4077
+ 4075 4078
+ 4074 4079
= 1 3970
+ 4080 0
add0 4080
law 4083
= 3970 3705
+ 4074 4075
+ 4086 4078
* 998 2002
+ 4075 4088
+ 4089 1
+ 4088 1
+ 4075 4091
= 4090 4092
+ 4088 5
+ 4094 1
+ 4088 8
= 4095 4096
all 4097
spec 23 4074 2711
spec 4098 4075 4099
spec 4093 4078 4100
+ 4086 2395
+ 4089 2971
= 4103 4090
= 2971 1
+ 4077 4076
* 1261 1974
+ 4107 1
+ 1 4107
= 4108 4109
spec 15 4077 2711
spec 4110 4076 4111
+ 4077 1262
+ 4107 1384
= 4114 4108
spec 3602 998 3603
refl 4113
law 4117
subst 4115 1262 4076 4116 4118
+ 1 1384
= 2971 4120
spec 3507 1265 3508
refl 2395
law 4123
subst 4121 1384 4077 4122 4124
subst 4105 4113 4106 4119 4125
subst 4105 4106 4078 4112 4126
refl 4102
law 4128
subst 4104 2395 4078 4127 4129
+ 1 2971
= 3967 4131
= 3966 1
+ 4075 4074
+ 1 4088
= 4091 4135
spec 15 4075 2711
spec 4136 4074 4137
+ 4075 2393
+ 4088 2214
= 4140 4091
spec 3688 142 3689
refl 4139
law 4143
subst 4141 2393 4074 4142 4144
+ 1 2214
= 3966 4146
spec 3679 717 3680
refl 2394
law 4149
subst 4147 2214 4075 4148 4150
subst 4133 4139 4134 4145 4151
subst 4133 4134 4086 4138 4152
refl 2396
law 4154
subst 4132 2394 4086 4153 4155
subst 3968 4102 4087 4130 4156
subst 3968 4087 4080 4101 4157
refl 3969
law 4159
subst 4085 2396 4080 4158 4160
subst 3971 4082 4080 4084 4161
subst 4081 3969 4080 4162 4160
subst 3968 4080 3969 4163 4158
subst 3968 3969 2402 4073 4164
mp 2938 3965 4165
= 1973 0
imp 4167 1984
imp 4168 89
= 1383 0
imp 4170 1998
imp 4171 89
imp 4167 89
imp 4173 4170
+ 2004 1
= 4175 2000
imp 4176 89
all 4177
imp 4178 89
imp 4173 4179
imp 4170 89
+ 1992 1
= 4182 1988
imp 4183 89
all 4184
imp 4185 89
imp 4181 4186
imp 4187 89
imp 4180 4188
imp 4189 89
imp 4190 89
imp 4174 4191
imp 4192 89
imp 207 1983
* 3009 1974
= 2715 4195
imp 4196 89
all 4197
imp 4198 89
imp 207 4199
* 3005 1973
+ 4201 1
= 4202 2004
imp 4203 89
all 4204
imp 4205 89
imp 1984 4206
imp 4207 89
imp 4200 4208
imp 4209 89
imp 4210 89
imp 4194 4211
imp 4212 89
= 1 2002
refl 1973
law 4215
subst 4214 1973 0 2711 4216
imp 1356 1983
= 1531 4195
imp 4219 89
all 4220
imp 4221 89
imp 1356 4222
= 4202 2714
imp 4224 89
all 4225
imp 4226 89
imp 1984 4227
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
imp 4218 4232
imp 4233 89
= 1 1973
refl 1974
law 4236
subst 4235 1974 0 2711 4237
imp 4223 2770
imp 4239 89
imp 4240 89
imp 1530 4241
imp 4242 89
= 1 1974
refl 1383
law 4245
subst 4244 1383 0 2711 4246
= 1 1383
refl 1261
law 4249
subst 4248 1261 0 2711 4250
subst 2798 0 1261 4251 2853
subst 4243 0 1383 4247 4252
subst 4234 0 1974 4238 4253
subst 4213 0 1973 4217 4254
mp 4193 2711 4255
intro 4256
mp 1985 2711 2711
intro 4258
intro 4259
mp 4171 2711 4260
intro 4261
dne 4262
mp 1985 4257 4263
intro 4264
mp 4170 2711 2711
intro 4266
intro 4267
mp 4171 2711 4268
intro 4269
dne 4270
mp 4170 4265 4271
intro 4272
+ 1974 1
= 4274 0
imp 1983 207
imp 4276 89
imp 4275 4277
spec 2573 1383 2711
spec 4278 1261 4279
mp 2933 4280 2711
mp 4172 4273 4281
intro 4282
mp 1983 2711 2711
intro 4284
intro 4285
mp 4168 2711 4286
intro 4287
dne 4288
mp 1983 4283 4289
intro 4290
mp 4167 2711 2711
intro 4292
intro 4293
mp 4168 2711 4294
intro 4295
dne 4296
mp 4167 4291 4297
intro 4298
+ 2002 1
= 4300 0
= 2002 0
imp 4302 207
imp 4303 89
imp 4301 4304
spec 2573 1973 2711
spec 4305 1974 4306
mp 2931 4307 2711
mp 4169 4299 4308
intro 4309
mp 2933 2711 2711
intro 4311
intro 4312
mp 2935 2711 4313
intro 4314
dne 4315
mp 2933 4310 4316
intro 4317
mp 2931 2711 2711
intro 4319
intro 4320
mp 2935 2711 4321
intro 4322
dne 4323
mp 2931 4318 4324
intro 4325
mp 2936 4326 2711
intro 4327
mp 2937 4166 4328
mp 2667 2929 4329
intro 4330
mp 206 2711 2711
intro 4332
intro 4333
mp 1113 2711 4334
intro 4335
dne 4336
mp 206 4331 4337
intro 4338
mp 309 2711 2711
intro 4340
intro 4341
mp 1113 2711 4342
intro 4343
dne 4344
mp 309 4339 4345
intro 4346
mp 1114 2711 2711
intro 4348
intro 4349
mp 1181 2711 4350
intro 4351
dne 4352
mp 1114 4347 4353
intro 4354
mp 623 2711 2711
intro 4356
intro 4357
mp 1181 2711 4358
intro 4359
dne 4360
mp 623 4355 4361
intro 4362
mp 1182 2711 2711
intro 4364
intro 4365
mp 1184 2711 4366
intro 4367
dne 4368
mp 1182 4363 4369
intro 4370
mp 925 2711 2711
intro 4372
intro 4373
mp 1184 2711 4374
intro 4375
dne 4376
mp 925 4371 4377
intro 4378
= 1162 2057
imp 4380 89
all 4381
imp 4382 89
imp 1160 4383
+ 2050 1
= 4385 1136
imp 4386 89
all 4387
imp 4388 89
imp 310 4389
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 1161 4394
imp 4395 89
imp 1160 206
* 3119 127
= 1162 4398
imp 4399 89
all 4400
imp 4401 89
imp 1160 4402
* 51 717
* 4404 717
= 2764 4405
imp 4406 89
all 4407
imp 4408 89
imp 207 4409
imp 4410 89
imp 4403 4411
imp 4412 89
imp 4413 89
imp 4397 4414
imp 4415 89
imp 1560 623
+ 4405 1
= 4418 2763
imp 4419 89
all 4420
imp 4421 89
imp 1560 4422
+ 4398 1
= 4424 1148
imp 4425 89
all 4426
imp 4427 89
imp 984 4428
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4432 89
imp 4417 4433
imp 4434 89
imp 623 207
imp 4436 89
imp 4437 89
imp 925 4438
imp 4439 89
imp 4440 89
imp 1553 4441
imp 4442 89
imp 4435 4443
imp 4416 4444
imp 2945 4445
imp 1560 206
* 3120 17
= 4418 4448
imp 4449 89
all 4450
imp 4451 89
imp 1560 4452
+ 2805 1
= 4454 1409
imp 4455 89
all 4456
imp 4457 89
imp 207 4458
imp 4459 89
imp 4453 4460
imp 4461 89
imp 4462 89
imp 4447 4463
imp 4464 89
imp 1406 309
= 1410 2805
imp 4467 89
all 4468
imp 4469 89
imp 1406 4470
+ 4448 1
= 4472 4405
imp 4473 89
all 4474
imp 4475 89
imp 310 4476
imp 4477 89
imp 4471 4478
imp 4479 89
imp 4480 89
imp 4466 4481
imp 4482 89
imp 1553 1180
imp 4484 89
imp 4485 89
imp 1405 4486
imp 4487 89
imp 4483 4488
imp 4465 4489
imp 3001 4490
all 4491
* 3173 17
= 1137 4493
imp 4494 89
all 4495
imp 4496 89
imp 984 4497
+ 2828 1
= 4499 1267
imp 4500 89
all 4501
imp 4502 89
imp 207 4503
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4507 89
imp 1134 4508
imp 4509 89
imp 1817 309
= 2017 2828
imp 4512 89
all 4513
imp 4514 89
imp 1817 4515
+ 4493 1
= 4517 1136
imp 4518 89
all 4519
imp 4520 89
imp 310 4521
imp 4522 89
imp 4516 4523
imp 4524 89
imp 4525 89
imp 4511 4526
imp 4527 89
imp 1815 1183
imp 4529 89
imp 4528 4530
imp 4510 4531
imp 3050 4532
all 4533
all 4534
* 3224 17
= 1137 4536
imp 4537 89
all 4538
imp 4539 89
imp 984 4540
* 3231 5
+ 4542 1
= 4543 1148
imp 4544 89
all 4545
imp 4546 89
imp 207 4547
imp 4548 89
imp 4541 4549
imp 4550 89
imp 4551 89
imp 1134 4552
imp 4553 89
= 1162 4542
imp 4555 89
all 4556
imp 4557 89
imp 1160 4558
+ 4536 1
= 4560 1136
imp 4561 89
all 4562
imp 4563 89
imp 310 4564
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 1161 4569
imp 4570 89
imp 4571 1185
imp 4554 4572
imp 3105 4573
all 4574
all 4575
all 4576
spec 1192 2002 2711
spec 4577 127 4578
spec 4535 17 4579
spec 4492 5 4580
spec 4446 1 4581
mp 2942 4582 2711
= 1451 0
= 4175 4201
imp 4585 89
all 4586
imp 4587 89
imp 4173 4588
+ 4195 1
* 51 1990
* 4591 1990
= 4590 4592
imp 4593 89
all 4594
imp 4595 89
imp 4181 4596
imp 4597 89
imp 4589 4598
imp 4599 89
imp 4600 89
imp 4174 4601
imp 4602 89
= 1382 2725
imp 4604 89
all 4605
imp 4606 89
imp 1378 4607
+ 2718 1
* 51 1383
* 4610 1383
= 4609 4611
imp 4612 89
all 4613
imp 4614 89
imp 1406 4615
imp 4616 89
imp 4608 4617
imp 4618 89
imp 4619 89
imp 2693 4620
imp 4621 89
= 872 0
= 70 0
+ 3351 127
= 4625 3715
imp 4070 4416
imp 4626 4627
imp 4624 4628
imp 4623 4629
imp 4622 4630
imp 4603 4631
imp 4584 4632
imp 2950 4633
imp 2949 4634
imp 2947 4635
imp 4302 89
imp 4637 1983
+ 4592 1
* 3056 2002
= 4639 4640
imp 4641 89
all 4642
imp 4643 89
imp 4637 4644
* 3060 1973
+ 4646 1
* 51 2716
* 4648 2716
= 4647 4649
imp 4650 89
all 4651
imp 4652 89
imp 1984 4653
imp 4654 89
imp 4645 4655
imp 4656 89
imp 4657 89
imp 4638 4658
imp 4659 89
imp 1998 1815
+ 4611 1
* 2803 1261
* 4663 1261
= 4662 4664
imp 4665 89
all 4666
imp 4667 89
imp 1998 4668
* 2803 1265
* 4670 1265
+ 4671 1
* 51 1974
* 4673 1974
= 4672 4674
imp 4675 89
all 4676
imp 4677 89
imp 1817 4678
imp 4679 89
imp 4669 4680
imp 4681 89
imp 4682 89
imp 4661 4683
imp 4684 89
* 3006 1265
* 3010 998
+ 4686 4687
+ 3004 4688
+ 4689 142
* 3010 1265
* 3006 998
+ 4691 4692
+ 3015 4693
+ 4694 717
= 4690 4695
* 1990 1265
+ 4697 2968
+ 4698 3023
+ 4699 1
+ 2961 2018
+ 4701 3028
+ 4702 5
= 4700 4703
imp 4704 4465
imp 4696 4705
imp 99 4706
imp 1982 4707
imp 4685 4708
imp 4660 4709
imp 1980 4710
imp 1978 4711
imp 1976 4712
imp 3003 4713
all 4714
= 1990 0
imp 4716 89
imp 4717 4167
+ 4649 1
* 3110 1990
= 4719 4720
imp 4721 89
all 4722
imp 4723 89
imp 4717 4724
* 3114 2002
+ 4726 1
* 51 2803
* 4728 2803
= 4727 4729
imp 4730 89
all 4731
imp 4732 89
imp 4173 4733
imp 4734 89
imp 4725 4735
imp 4736 89
imp 4737 89
imp 4718 4738
imp 4739 89
imp 4181 1377
+ 4674 1
* 2826 1383
* 4743 1383
= 4742 4744
imp 4745 89
all 4746
imp 4747 89
imp 4181 4748
* 2826 1261
* 4750 1261
+ 4751 1
= 4752 1988
imp 4753 89
all 4754
imp 4755 89
imp 1378 4756
imp 4757 89
imp 4749 4758
imp 4759 89
imp 4760 89
imp 4741 4761
imp 4762 89
= 1240 0
+ 3009 1999
* 3057 1261
* 3061 1265
+ 4766 4767
+ 4765 4768
+ 4769 17
* 2716 1383
+ 1991 4771
* 3061 1261
* 3057 1265
+ 4773 4774
+ 4772 4775
+ 4776 998
= 4770 4777
* 2716 1261
+ 4779 4697
+ 3073 3022
+ 4780 4781
+ 4782 1
+ 3014 2724
+ 1975 2375
+ 4784 4785
+ 4786 5
= 4783 4787
imp 4788 4510
imp 4778 4789
imp 99 4790
imp 4764 4791
imp 4763 4792
imp 4740 4793
imp 2950 4794
imp 2949 4795
imp 2947 4796
imp 3052 4797
all 4798
all 4799
= 2716 0
imp 4801 89
imp 4802 4302
+ 4729 1
* 3164 2716
= 4804 4805
imp 4806 89
all 4807
imp 4808 89
imp 4802 4809
* 3102 1990
* 4811 1990
+ 4812 1
* 51 2826
* 4814 2826
= 4813 4815
imp 4816 89
all 4817
imp 4818 89
imp 4637 4819
imp 4820 89
imp 4810 4821
imp 4822 89
imp 4823 89
imp 4803 4824
imp 4825 89
* 3102 1974
* 4827 1974
= 1989 4828
imp 4829 89
all 4830
imp 4831 89
imp 1984 4832
* 3102 1383
* 4834 1383
+ 4835 1
= 4836 2004
imp 4837 89
all 4838
imp 4839 89
imp 1998 4840
imp 4841 89
imp 4833 4842
imp 4843 89
imp 4844 89
imp 1986 4845
imp 4846 89
+ 3060 3009
* 3111 1383
* 3115 1261
+ 4849 4850
+ 4848 4851
+ 4852 17
* 2803 1974
+ 3005 4854
* 3115 1383
* 3111 1261
+ 4856 4857
+ 4855 4858
+ 4859 127
= 4853 4860
* 2803 1383
+ 4862 4779
* 1990 1973
+ 4864 3073
+ 4863 4865
+ 4866 1
+ 4771 4663
+ 2946 1991
+ 4868 4869
+ 4870 5
= 4867 4871
imp 4872 4554
imp 4861 4873
imp 99 4874
imp 1104 4875
imp 4847 4876
imp 4826 4877
imp 1978 4878
imp 1976 4879
imp 3003 4880
imp 3107 4881
all 4882
all 4883
all 4884
= 2393 0
= 2803 0
imp 4887 89
imp 4888 4716
+ 4815 1
* 3154 2803
* 4891 2803
= 4890 4892
imp 4893 89
all 4894
imp 4895 89
imp 4888 4896
* 3154 2716
* 4898 2716
+ 4899 1
* 51 3102
* 4901 3102
= 4900 4902
imp 4903 89
all 4904
imp 4905 89
imp 4717 4906
imp 4907 89
imp 4897 4908
imp 4909 89
imp 4910 89
imp 4889 4911
imp 4912 89
imp 4173 1553
* 3154 1973
* 4915 1973
= 4175 4916
imp 4917 89
all 4918
imp 4919 89
imp 4173 4920
* 3216 717
+ 4922 1
= 4923 4592
imp 4924 89
all 4925
imp 4926 89
imp 1560 4927
imp 4928 89
imp 4921 4929
imp 4930 89
imp 4931 89
imp 4914 4932
imp 4933 89
+ 3114 3060
+ 3164 3113
* 4936 1974
+ 3167 4811
* 4938 142
+ 4937 4939
+ 4935 4940
+ 4941 17
* 2826 1973
+ 3056 4943
* 4938 1974
* 4936 142
+ 4945 4946
+ 4944 4947
+ 4948 127
= 4942 4949
* 2826 1974
* 2803 142
+ 4951 4952
* 2716 2002
+ 4954 4864
+ 4953 4955
+ 4956 1
* 2826 142
+ 4854 4958
+ 3002 3005
+ 4959 4960
+ 4961 5
= 4957 4962
* 3272 17
= 1137 4964
imp 4965 89
all 4966
imp 4967 89
imp 984 4968
* 3279 5
+ 4970 1
= 4971 1148
imp 4972 89
all 4973
imp 4974 89
imp 207 4975
imp 4976 89
imp 4969 4977
imp 4978 89
imp 4979 89
imp 1134 4980
imp 4981 89
imp 4963 4982
imp 4950 4983
imp 99 4984
imp 1104 4985
imp 4934 4986
imp 4913 4987
imp 4886 4988
imp 2947 4989
imp 3052 4990
imp 3159 4991
all 4992
all 4993
all 4994
all 4995
= 2826 0
imp 4997 89
imp 4998 4801
+ 4902 1
* 3208 2826
* 5001 2826
= 5000 5002
imp 5003 89
all 5004
imp 5005 89
imp 4998 5006
* 3208 2803
* 5008 2803
+ 5009 1
* 51 3154
* 5011 3154
= 5010 5012
imp 5013 89
all 5014
imp 5015 89
imp 4802 5016
imp 5017 89
imp 5007 5018
imp 5019 89
imp 5020 89
imp 4999 5021
imp 5022 89
imp 4637 1553
* 3208 998
* 5025 998
= 4639 5026
imp 5027 89
all 5028
imp 5029 89
imp 4637 5030
* 3264 717
+ 5032 1
= 5033 4649
imp 5034 89
all 5035
imp 5036 89
imp 1560 5037
imp 5038 89
imp 5031 5039
imp 5040 89
imp 5041 89
imp 5024 5042
imp 5043 89
+ 4811 3114
+ 4891 3167
* 5046 717
* 0 2803
+ 5048 4898
* 5049 142
+ 5047 5050
+ 5045 5051
+ 5052 17
* 3102 2002
+ 3110 5054
* 5049 717
* 5046 142
+ 5056 5057
+ 5055 5058
+ 5059 127
= 5053 5060
* 3102 717
+ 5062 4958
* 2803 1990
+ 5064 4954
+ 5063 5065
+ 5066 1
* 2826 717
+ 5068 3168
+ 3051 3056
+ 5069 5070
+ 5071 5
= 5067 5072
* 3208 17
* 5074 17
= 1137 5075
imp 5076 89
all 5077
imp 5078 89
imp 984 5079
* 3208 5
* 5081 5
+ 5082 1
= 5083 1148
imp 5084 89
all 5085
imp 5086 89
imp 207 5087
imp 5088 89
imp 5080 5089
imp 5090 89
imp 5091 89
imp 1134 5092
imp 5093 89
imp 5073 5094
imp 5061 5095
imp 99 5096
imp 1104 5097
imp 5044 5098
imp 5023 5099
imp 1982 5100
imp 3003 5101
imp 3107 5102
imp 3213 5103
all 5104
all 5105
all 5106
all 5107
all 5108
* 3154 3102
= 5110 0
= 2717 0
= 3102 0
imp 5113 89
imp 5114 4887
+ 5012 1
* 3256 3102
* 5117 3102
= 5116 5118
imp 5119 89
all 5120
imp 5121 89
imp 5114 5122
* 3256 2826
* 5124 2826
+ 5125 1
* 51 3208
* 5127 3208
= 5126 5128
imp 5129 89
all 5130
imp 5131 89
imp 4888 5132
imp 5133 89
imp 5123 5134
imp 5135 89
imp 5136 89
imp 5115 5137
imp 5138 89
* 3256 998
* 5140 998
= 2017 5141
imp 5142 89
all 5143
imp 5144 89
imp 1817 5145
* 3309 717
+ 5147 1
= 5148 4729
imp 5149 89
all 5150
imp 5151 89
imp 1560 5152
imp 5153 89
imp 5146 5154
imp 5155 89
imp 5156 89
imp 2016 5157
imp 5158 89
* 3102 998
+ 4898 5160
+ 5001 5048
* 5162 717
* 0 2826
+ 5164 5008
* 5165 142
+ 5163 5166
+ 5161 5167
+ 5168 17
+ 3164 3260
* 5165 717
* 5162 142
+ 5171 5172
+ 5170 5173
+ 5174 127
= 5169 5175
+ 3216 3168
* 2826 2716
* 2803 998
+ 5178 5179
+ 5177 5180
+ 5181 1
+ 5062 3219
* 2826 998
+ 3106 5184
+ 5183 5185
+ 5186 5
= 5182 5187
* 3256 17
* 5189 17
= 1137 5190
imp 5191 89
all 5192
imp 5193 89
imp 984 5194
* 3256 5
* 5196 5
+ 5197 1
= 5198 1148
imp 5199 89
all 5200
imp 5201 89
imp 207 5202
imp 5203 89
imp 5195 5204
imp 5205 89
imp 5206 89
imp 1134 5207
imp 5208 89
imp 5188 5209
imp 5176 5210
imp 99 5211
imp 1104 5212
imp 5159 5213
imp 5139 5214
imp 1982 5215
imp 5112 5216
imp 3159 5217
imp 5111 5218
all 5219
all 5220
all 5221
all 5222
all 5223
all 5224
* 3208 3154
= 5226 0
= 3154 0
imp 5228 89
imp 5229 4997
+ 5128 1
* 3305 3154
* 5232 3154
= 5231 5233
imp 5234 89
all 5235
imp 5236 89
imp 5229 5237
* 3305 3102
* 5239 3102
+ 5240 1
* 51 3256
* 5242 3256
= 5241 5243
imp 5244 89
all 5245
imp 5246 89
imp 4998 5247
imp 5248 89
imp 5238 5249
imp 5250 89
imp 5251 89
imp 5230 5252
imp 5253 89
* 3305 998
* 5255 998
= 2017 5256
imp 5257 89
all 5258
imp 5259 89
imp 1817 5260
* 3305 717
* 5262 717
+ 5263 1
= 5264 1381
imp 5265 89
all 5266
imp 5267 89
imp 1560 5268
imp 5269 89
imp 5261 5270
imp 5271 89
imp 5272 89
imp 2016 5273
imp 5274 89
* 3208 1265
+ 5276 3260
+ 5117 5164
* 5278 717
* 0 3102
+ 5280 5124
* 5281 142
+ 5279 5282
+ 5277 5283
+ 5284 17
* 3154 1265
+ 5286 5025
* 5281 717
* 5278 142
+ 5288 5289
+ 5287 5290
+ 5291 127
= 5285 5292
+ 3264 3219
* 3102 1265
+ 5295 5184
+ 5294 5296
+ 5297 1
+ 3216 3267
* 2826 1265
+ 5300 5160
+ 5299 5301
+ 5302 5
= 5298 5303
* 3305 17
* 5305 17
= 1137 5306
imp 5307 89
all 5308
imp 5309 89
imp 984 5310
* 3305 5
* 5312 5
+ 5313 1
= 5314 1148
imp 5315 89
all 5316
imp 5317 89
imp 207 5318
imp 5319 89
imp 5311 5320
imp 5321 89
imp 5322 89
imp 1134 5323
imp 5324 89
imp 5304 5325
imp 5293 5326
imp 99 5327
imp 1104 5328
imp 5275 5329
imp 5254 5330
imp 1982 5331
imp 1980 5332
imp 3213 5333
imp 5227 5334
all 5335
all 5336
all 5337
all 5338
all 5339
all 5340
all 5341
* 3256 3208
= 5343 0
* 3154 1261
= 5345 0
= 3208 0
imp 5347 89
imp 5348 1985
+ 5243 1
v n22
* 5351 3208
* 5352 3208
= 5350 5353
imp 5354 89
all 5355
imp 5356 89
imp 5348 5357
* 5351 1383
* 5359 1383
+ 5360 1
* 51 3305
* 5362 3305
= 5361 5363
imp 5364 89
all 5365
imp 5366 89
imp 1998 5367
imp 5368 89
imp 5358 5369
imp 5370 89
imp 5371 89
imp 5349 5372
imp 5373 89
* 5351 998
* 5375 998
= 2017 5376
imp 5377 89
all 5378
imp 5379 89
imp 1817 5380
* 5351 717
* 5382 717
+ 5383 1
= 5384 1381
imp 5385 89
all 5386
imp 5387 89
imp 1560 5388
imp 5389 89
imp 5381 5390
imp 5391 89
imp 5392 89
imp 2016 5393
imp 5394 89
* 3256 1265
+ 5396 5025
+ 5232 2232
* 5398 717
* 0 3154
* 3305 1261
+ 5400 5401
* 5402 142
+ 5399 5403
+ 5397 5404
+ 5405 17
+ 5276 5140
* 5402 717
* 5398 142
+ 5408 5409
+ 5407 5410
+ 5411 127
= 5406 5412
+ 3309 3267
+ 5286 1262
+ 5414 5415
+ 5416 1
+ 3264 3312
+ 2249 3260
+ 5418 5419
+ 5420 5
= 5417 5421
* 5351 17
* 5423 17
= 1137 5424
imp 5425 89
all 5426
imp 5427 89
imp 984 5428
* 5351 5
* 5430 5
+ 5431 1
= 5432 1148
imp 5433 89
all 5434
imp 5435 89
imp 207 5436
imp 5437 89
imp 5429 5438
imp 5439 89
imp 5440 89
imp 1134 5441
imp 5442 89
imp 5422 5443
imp 5413 5444
imp 99 5445
imp 1104 5446
imp 5395 5447
imp 5374 5448
imp 1982 5449
imp 1980 5450
imp 5346 5451
imp 5344 5452
all 5453
all 5454
all 5455
all 5456
all 5457
all 5458
all 5459
all 5460
* 3305 3256
= 5462 0
= 3256 0
imp 5464 89
imp 5465 1985
+ 5363 1
v n23
* 5468 1974
* 5469 1974
= 5467 5470
imp 5471 89
all 5472
imp 5473 89
imp 5465 5474
* 5468 1383
* 5476 1383
+ 5477 1
* 51 5351
* 5479 5351
= 5478 5480
imp 5481 89
all 5482
imp 5483 89
imp 1998 5484
imp 5485 89
imp 5475 5486
imp 5487 89
imp 5488 89
imp 5466 5489
imp 5490 89
* 5468 998
* 5492 998
= 2017 5493
imp 5494 89
all 5495
imp 5496 89
imp 1817 5497
* 5468 717
* 5499 717
+ 5500 1
= 5501 1381
imp 5502 89
all 5503
imp 5504 89
imp 1560 5505
imp 5506 89
imp 5498 5507
imp 5508 89
imp 5509 89
imp 2016 5510
imp 5511 89
* 3305 1265
+ 5513 5140
+ 5359 2232
* 5515 717
* 5351 1261
+ 2378 5517
* 5518 142
+ 5516 5519
+ 5514 5520
+ 5521 17
+ 5396 5255
* 5518 717
* 5515 142
+ 5524 5525
+ 5523 5526
+ 5527 127
= 5522 5528
+ 5262 3312
+ 5530 2395
+ 5531 1
* 3305 142
+ 3309 5533
+ 5534 2401
+ 5535 5
= 5532 5536
* 5468 17
* 5538 17
= 1137 5539
imp 5540 89
all 5541
imp 5542 89
imp 984 5543
* 5468 5
* 5545 5
+ 5546 1
= 5547 1148
imp 5548 89
all 5549
imp 5550 89
imp 207 5551
imp 5552 89
imp 5544 5553
imp 5554 89
imp 5555 89
imp 1134 5556
imp 5557 89
imp 5537 5558
imp 5529 5559
imp 99 5560
imp 1104 5561
imp 5512 5562
imp 5491 5563
imp 1982 5564
imp 1980 5565
imp 1978 5566
imp 5463 5567
all 5568
all 5569
all 5570
all 5571
all 5572
all 5573
all 5574
all 5575
all 5576
* 5351 1974
= 5578 0
v n24
* 5580 1974
* 5581 1974
= 1989 5582
imp 5583 89
all 5584
imp 5585 89
imp 1984 5586
* 5580 1383
* 5588 1383
+ 5589 1
* 51 5468
* 5591 5468
= 5590 5592
imp 5593 89
all 5594
imp 5595 89
imp 1998 5596
imp 5597 89
imp 5587 5598
imp 5599 89
imp 5600 89
imp 1986 5601
imp 5602 89
* 5580 998
* 5604 998
= 2017 5605
imp 5606 89
all 5607
imp 5608 89
imp 1817 5609
* 5580 717
* 5611 717
+ 5612 1
= 5613 1381
imp 5614 89
all 5615
imp 5616 89
imp 1560 5617
imp 5618 89
imp 5610 5619
imp 5620 89
imp 5621 89
imp 2016 5622
imp 5623 89
* 5351 1265
+ 5625 2373
+ 5476 2232
* 5627 717
* 5468 1261
+ 2378 5629
* 5630 142
+ 5628 5631
+ 5626 5632
+ 5633 17
+ 2385 5375
* 5630 717
* 5627 142
+ 5636 5637
+ 5635 5638
+ 5639 127
= 5634 5640
+ 5382 2393
+ 5642 2395
+ 5643 1
* 5351 142
+ 2398 5645
+ 5646 2401
+ 5647 5
= 5644 5648
* 5580 17
* 5650 17
= 1137 5651
imp 5652 89
all 5653
imp 5654 89
imp 984 5655
* 5580 5
* 5657 5
+ 5658 1
= 5659 1148
imp 5660 89
all 5661
imp 5662 89
imp 207 5663
imp 5664 89
imp 5656 5665
imp 5666 89
imp 5667 89
imp 1134 5668
imp 5669 89
imp 5649 5670
imp 5641 5671
imp 99 5672
imp 1104 5673
imp 5624 5674
imp 5603 5675
imp 1982 5676
imp 1980 5677
imp 1978 5678
imp 5579 5679
all 5680
all 5681
all 5682
all 5683
all 5684
all 5685
all 5686
all 5687
all 5688
all 5689
v n25
* 5691 1974
* 5692 1974
= 1989 5693
imp 5694 89
all 5695
imp 5696 89
imp 1984 5697
* 5691 1383
* 5699 1383
+ 5700 1
= 5701 2004
imp 5702 89
all 5703
imp 5704 89
imp 1998 5705
imp 5706 89
imp 5698 5707
imp 5708 89
imp 5709 89
imp 1986 5710
imp 5711 89
* 5691 998
* 5713 998
= 2017 5714
imp 5715 89
all 5716
imp 5717 89
imp 1817 5718
* 5691 717
* 5720 717
+ 5721 1
= 5722 1381
imp 5723 89
all 5724
imp 5725 89
imp 1560 5726
imp 5727 89
imp 5719 5728
imp 5729 89
imp 5730 89
imp 2016 5731
imp 5732 89
+ 5588 2232
* 5734 717
* 5580 1261
+ 2378 5736
* 5737 142
+ 5735 5738
+ 2374 5739
+ 5740 17
* 5737 717
* 5734 142
+ 5742 5743
+ 2386 5744
+ 5745 127
= 5741 5746
* 5691 17
* 5748 17
= 1137 5749
imp 5750 89
all 5751
imp 5752 89
imp 984 5753
* 5691 5
* 5755 5
+ 5756 1
= 5757 1148
imp 5758 89
all 5759
imp 5760 89
imp 207 5761
imp 5762 89
imp 5754 5763
imp 5764 89
imp 5765 89
imp 1134 5766
imp 5767 89
imp 2404 5768
imp 5747 5769
imp 99 5770
imp 1104 5771
imp 5733 5772
imp 5712 5773
imp 1982 5774
imp 1980 5775
imp 1978 5776
imp 1976 5777
all 5778
all 5779
all 5780
all 5781
all 5782
all 5783
all 5784
all 5785
all 5786
all 5787
all 5788
spec 2426 2002 2711
spec 5789 1973 5790
spec 5690 1974 5791
spec 5577 1383 5792
spec 5461 1261 5793
spec 5342 1265 5794
spec 5225 998 5795
spec 5109 717 5796
spec 4996 142 5797
spec 4885 127 5798
spec 4800 17 5799
spec 4715 5 5800
spec 4636 1 5801
mp 1976 5802 2711
mp 1978 5803 2711
mp 1980 5804 2711
mp 1982 5805 2711
imp 4193 89
= 4004 0
* 1974 1973
= 5809 0
* 1973 2002
= 5811 0
= 3588 0
imp 4637 206
= 4639 4195
imp 5815 89
all 5816
imp 5817 89
imp 4637 5818
= 2764 2004
imp 5820 89
all 5821
imp 5822 89
imp 207 5823
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5827 89
imp 5814 5828
imp 5829 89
imp 5830 89
= 4175 2763
imp 5832 89
all 5833
imp 5834 89
imp 4173 5835
imp 5836 4598
imp 5837 89
imp 5838 89
imp 4174 5839
imp 5840 89
imp 5831 5841
imp 5813 5842
imp 5812 5843
* 2002 1990
= 5845 0
imp 4717 206
= 4719 4448
imp 5848 89
all 5849
imp 5850 89
imp 4717 5851
= 4454 4592
imp 5853 89
all 5854
imp 5855 89
imp 207 5856
imp 5857 89
imp 5852 5858
imp 5859 89
imp 5860 89
imp 5847 5861
imp 5862 89
imp 5863 89
imp 4637 309
= 4639 2805
imp 5866 89
all 5867
imp 5868 89
imp 4637 5869
= 4472 4649
imp 5871 89
all 5872
imp 5873 89
imp 310 5874
imp 5875 89
imp 5870 5876
imp 5877 89
imp 5878 89
imp 5865 5879
imp 5880 89
imp 5864 5881
imp 99 5882
imp 5846 5883
all 5884
= 2049 0
= 4499 4649
imp 5887 89
all 5888
imp 5889 89
imp 207 5890
imp 5891 89
imp 4498 5892
imp 5893 89
imp 5894 89
imp 1134 5895
imp 5896 89
imp 5897 89
imp 4717 309
= 4719 2828
imp 5900 89
all 5901
imp 5902 89
imp 4717 5903
imp 5904 4523
imp 5905 89
imp 5906 89
imp 5899 5907
imp 5908 89
imp 5898 5909
imp 99 5910
imp 5886 5911
all 5912
all 5913
imp 4554 89
imp 5915 4571
imp 99 5916
imp 1104 5917
all 5918
all 5919
all 5920
= 1731 4964
imp 5922 89
all 5923
imp 5924 89
imp 984 5925
= 4971 2182
imp 5927 89
all 5928
imp 5929 89
imp 207 5930
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 89
imp 1134 5935
imp 5936 89
imp 5937 89
= 2546 4970
imp 5939 89
all 5940
imp 5941 89
imp 1160 5942
+ 4964 1
= 5944 1235
imp 5945 89
all 5946
imp 5947 89
imp 310 5948
imp 5949 89
imp 5943 5950
imp 5951 89
imp 5952 89
imp 1161 5953
imp 5954 89
imp 5938 5955
imp 99 5956
imp 1104 5957
all 5958
all 5959
all 5960
all 5961
spec 2570 2002 2711
spec 5962 51 5963
spec 5921 1974 5964
spec 5914 1973 5965
spec 5885 1261 5966
spec 5844 1383 5967
= 5811 1
= 1 2946
spec 3679 1974 3680
refl 1975
law 5972
subst 5970 1975 5809 5971 5973
subst 5969 1975 0 2711 5974
mp 5810 5968 5975
* 1383 1974
= 5977 1
= 1 2948
spec 3507 1261 3508
refl 1977
law 5981
subst 5979 1977 4004 5980 5982
subst 5978 1977 0 2711 5983
mp 5808 5976 5984
mp 5807 5985 2711
mp 2015 5806 5986
imp 2710 89
* 142 717
= 5989 0
* 998 1265
= 5991 0
= 3978 0
= 720 0
imp 1998 206
= 4662 2718
imp 5996 89
all 5997
imp 5998 89
imp 1998 5999
= 2764 1381
imp 6001 89
all 6002
imp 6003 89
imp 207 6004
imp 6005 89
imp 6000 6006
imp 6007 89
imp 6008 89
imp 5995 6009
imp 6010 89
imp 6011 89
= 1382 2763
imp 6013 89
all 6014
imp 6015 89
imp 1378 6016
imp 6017 4617
imp 6018 89
imp 6019 89
imp 2693 6020
imp 6021 89
imp 6012 6022
imp 5994 6023
imp 5993 6024
imp 4181 206
= 4742 4448
imp 6027 89
all 6028
imp 6029 89
imp 4181 6030
= 4454 4611
imp 6032 89
all 6033
imp 6034 89
imp 207 6035
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 89
imp 6026 6040
imp 6041 89
imp 6042 89
imp 1998 309
= 4662 2805
imp 6045 89
all 6046
imp 6047 89
imp 1998 6048
= 4472 4674
imp 6050 89
all 6051
imp 6052 89
imp 310 6053
imp 6054 89
imp 6049 6055
imp 6056 89
imp 6057 89
imp 6044 6058
imp 6059 89
imp 6043 6060
imp 99 6061
imp 5808 6062
all 6063
= 1456 0
= 4499 4674
imp 6066 89
all 6067
imp 6068 89
imp 207 6069
imp 6070 89
imp 4498 6071
imp 6072 89
imp 6073 89
imp 1134 6074
imp 6075 89
imp 6076 89
imp 4181 309
= 4742 2828
imp 6079 89
all 6080
imp 6081 89
imp 4181 6082
imp 6083 4523
imp 6084 89
imp 6085 89
imp 6078 6086
imp 6087 89
imp 6077 6088
imp 99 6089
imp 6065 6090
all 6091
all 6092
spec 5921 998 5964
spec 6093 1265 6094
spec 6064 142 6095
spec 6025 717 6096
= 3978 1
= 1 2249
* 1261 1
* 1 1261
= 6100 6101
spec 66 1265 2711
spec 6102 998 6103
refl 1979
law 6105
subst 6099 1979 5991 6104 6106
subst 6098 1979 0 2711 6107
mp 5992 6097 6108
* 717 998
= 6110 1
= 1 1451
= 2610 3638
spec 66 717 2711
spec 6113 142 6114
refl 1981
law 6116
subst 6112 1981 5989 6115 6117
subst 6111 1981 0 2711 6118
mp 5990 6109 6119
mp 5988 6120 2711
mp 2038 5987 6121
mp 1104 6122 2711
mp 99 6123 2711
mp 2392 6124 2711
mp 2404 6125 2711
mp 2069 4583 6126
mp 4396 6127 2711
mp 1185 4379 6128
intro 6129
intro 6130
intro 6131
intro 6132
intro 6133
intro 6134
intro 6135
intro 6136
intro 6137
intro 6138
intro 6139
intro 6140
gen 6141
gen 6142
gen 6143
gen 6144
gen 6145
gen 6146
gen 6147
gen 6148
gen 6149
gen 6150
gen 6151
gen 6152
gen 6153
intro 6154
= 1974 1089
imp 6156 89
all 6157
+ 142 127
* 2986 6159
+ 998 717
* 1383 6161
* 6162 1
= 6160 6163
* 2986 1
* 6161 6159
= 6165 6166
= 6161 0
imp 6168 89
imp 2987 6169
imp 6170 89
imp 6171 89
= 6159 0
imp 6173 207
imp 6174 89
imp 6172 6175
imp 6167 6176
imp 6164 6177
imp 6158 6178
= 1973 1089
imp 6180 89
all 6181
* 2932 5
* 1974 2619
* 6184 1
= 6183 6185
* 2932 1
* 2619 5
= 6187 6188
imp 2663 89
imp 2933 6190
imp 6191 89
imp 6192 89
imp 6193 1114
imp 6189 6194
imp 6186 6195
imp 6182 6196
all 6197
= 2002 1089
imp 6199 89
all 6200
* 2980 5
* 2259 1
= 6202 6203
* 2980 1
= 6205 69
imp 2981 984
imp 6207 89
imp 6208 89
imp 6209 1114
imp 6206 6210
imp 6204 6211
imp 6201 6212
all 6213
all 6214
* 3078 1
= 163 6216
imp 6217 2652
imp 2942 6218
all 6219
all 6220
all 6221
spec 2658 1261 2711
spec 6222 2619 6223
spec 6215 2621 6224
spec 6198 2576 6225
spec 6179 8 6226
mp 2662 6227 2711
mp 2624 6228 2711
mp 2627 6229 2711
intro 6230
mp 2627 2711 2711
intro 6232
intro 6233
mp 2629 2711 6234
intro 6235
dne 6236
mp 2627 6231 6237
intro 6238
mp 2624 2711 2711
intro 6240
intro 6241
mp 2629 2711 6242
intro 6243
dne 6244
mp 2624 6239 6245
intro 6246
+ 2598 1675
+ 2240 1435
* 6249 17
+ 1427 1411
* 6251 1
+ 6250 6252
+ 6248 6253
* 1261 127
+ 1449 6255
* 6251 17
* 6249 1
+ 6257 6258
+ 6256 6259
= 6254 6260
+ 1272 2614
+ 1231 1234
+ 6262 6263
+ 1927 6100
+ 1981 2603
+ 6265 6266
= 6264 6267
* 6162 25
= 6160 6269
* 2986 25
= 6271 6166
imp 6272 89
imp 6270 6273
imp 6274 89
imp 6268 6275
imp 6261 6276
imp 4624 6277
imp 4623 6278
imp 4584 6279
imp 2950 6280
+ 1411 2598
+ 2385 1427
* 6283 5
+ 2239 2373
* 6285 1
+ 6284 6286
+ 6282 6287
+ 1495 2253
* 6285 5
* 6283 1
+ 6290 6291
+ 6289 6292
= 6288 6293
+ 1463 6100
+ 1423 1231
+ 6295 6296
+ 1279 3588
+ 1451 1449
+ 6298 6299
= 6297 6300
* 2932 2621
* 6184 8
= 6302 6303
* 2932 8
* 2619 2621
= 6305 6306
imp 6307 89
imp 6304 6308
imp 6309 89
imp 6301 6310
imp 6294 6311
imp 99 6312
imp 1982 6313
imp 1980 6314
imp 1978 6315
all 6316
+ 2373 1456
+ 2960 2239
* 6319 5
+ 2232 2372
* 6321 1
+ 6320 6322
+ 6318 6323
+ 2240 3053
* 6321 5
* 6319 1
+ 6326 6327
+ 6325 6328
= 6324 6329
+ 3612 3588
+ 1262 1927
+ 6331 6332
+ 1463 3492
+ 1979 1272
+ 6334 6335
= 6333 6336
* 2980 1256
* 1973 2986
* 6339 8
= 6338 6340
* 2980 8
* 2986 1256
= 6342 6343
imp 6344 89
imp 6341 6345
imp 6346 89
imp 6337 6347
imp 6330 6348
imp 99 6349
imp 4764 6350
imp 2950 6351
imp 2949 6352
all 6353
all 6354
* 1973 127
+ 6356 3053
* 2376 5
* 2380 1
+ 6358 6359
+ 6357 6360
* 1974 127
+ 6362 2259
* 2380 5
* 2376 1
+ 6364 6365
+ 6363 6366
= 6361 6367
+ 2266 3492
* 1383 127
+ 6370 1272
+ 6369 6371
+ 3612 2969
+ 6255 1456
+ 6373 6374
= 6372 6375
* 2930 2576
* 2002 2932
* 6378 8
= 6377 6379
* 2930 8
* 2932 2576
= 6381 6382
imp 6383 89
imp 6380 6384
imp 6385 89
imp 6376 6386
imp 6368 6387
imp 99 6388
imp 1104 6389
imp 1978 6390
imp 1976 6391
all 6392
all 6393
all 6394
+ 3133 2259
+ 1991 1443
* 6397 5
* 1990 142
+ 2955 6399
* 6400 1
+ 6398 6401
+ 6396 6402
+ 6356 3078
* 6400 5
* 6397 1
+ 6405 6406
+ 6404 6407
= 6403 6408
+ 3025 2969
+ 6362 161
+ 6410 6411
+ 2266 2973
+ 872 3053
+ 6413 6414
= 6412 6415
* 2978 2576
+ 1974 142
* 1990 6418
* 6419 8
= 6417 6420
* 2978 8
* 6418 2576
= 6422 6423
imp 6424 89
imp 6421 6425
imp 6426 89
imp 6416 6427
imp 6409 6428
imp 99 6429
imp 1104 6430
imp 4886 6431
imp 2947 6432
all 6433
all 6434
all 6435
all 6436
* 2716 717
+ 6438 1443
* 6439 5
+ 1435 3160
* 6441 1
+ 6440 6442
+ 3129 6443
* 6441 5
* 6439 1
+ 6445 6446
+ 3134 6447
= 6444 6448
+ 3021 2612
+ 3027 2616
= 6450 6451
* 3031 2576
* 2716 2621
* 6454 8
= 6453 6455
* 3031 8
= 6457 2626
imp 6458 89
imp 6456 6459
imp 6460 89
imp 6452 6461
imp 6449 6462
imp 99 6463
imp 1104 6464
imp 1982 6465
imp 3003 6466
all 6467
all 6468
all 6469
all 6470
all 6471
+ 3119 1240
* 2803 717
+ 6474 1443
* 6475 5
+ 1435 4952
* 6477 1
+ 6476 6478
+ 6473 6479
+ 2603 3065
* 6477 5
* 6475 1
+ 6482 6483
+ 6481 6484
= 6480 6485
+ 2762 2610
+ 6487 2612
+ 2126 3076
+ 6489 2616
= 6488 6490
+ 2716 998
* 6492 2576
* 2803 2621
* 6494 8
= 6493 6495
* 6492 8
= 6497 2626
imp 6498 89
imp 6496 6499
imp 6500 89
imp 6491 6501
imp 6486 6502
imp 99 6503
imp 1104 6504
imp 1982 6505
imp 5112 6506
all 6507
all 6508
all 6509
all 6510
all 6511
all 6512
+ 5068 1443
* 6514 5
+ 1435 4958
* 6516 1
+ 6515 6517
+ 2595 6518
* 6516 5
* 6514 1
+ 6520 6521
+ 2604 6522
= 6519 6523
* 2826 2621
* 6525 8
= 2620 6526
imp 6527 2628
imp 6528 89
imp 2618 6529
imp 6524 6530
imp 99 6531
imp 1104 6532
imp 1982 6533
imp 1980 6534
all 6535
all 6536
all 6537
all 6538
all 6539
all 6540
all 6541
spec 2644 1261 2711
spec 6542 1265 6543
spec 6513 998 6544
spec 6472 717 6545
spec 6437 142 6546
spec 6395 127 6547
spec 6355 17 6548
spec 6317 5 6549
spec 6281 1 6550
mp 1980 6551 2711
mp 1982 6552 2711
mp 1104 6553 2711
mp 99 6554 2711
mp 2609 6555 2711
mp 2618 6556 2711
mp 2630 6247 6557
intro 6558
intro 6559
intro 6560
intro 6561
intro 6562
intro 6563
intro 6564
gen 6565
gen 6566
gen 6567
gen 6568
gen 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 2688 6155 6574
intro 6575
* 127 127
* 142 478
= 6577 6578
= 998 1089
imp 6580 89
all 6581
* 142 142
* 717 1089
= 6583 6584
imp 1553 207
imp 6586 89
imp 6585 6587
imp 6582 6588
= 1265 1089
imp 6590 89
all 6591
* 998 1089
= 377 6593
imp 6594 1114
imp 6592 6595
all 6596
spec 1129 142 2711
spec 6597 127 6598
spec 6589 17 6599
mp 1133 6600 2711
= 17 208
imp 6602 89
all 6603
spec 213 5 2711
mp 310 6605 2711
* 717 6577
= 6583 6607
* 6583 208
* 6607 208
= 6609 6610
* 717 717
* 6612 208
* 998 6583
* 6614 208
= 6613 6615
= 6612 6614
imp 6616 6617
* 998 998
* 6619 208
= 6620 236
= 6619 5
imp 6621 6622
all 6623
spec 244 6583 2711
spec 6624 6607 6625
spec 6618 1 6626
* 6612 1
* 6614 1
= 6628 6629
* 6612 127
= 6631 1
* 142 161
* 6607 17
* 717 1234
= 6635 1
* 142 1333
* 1231 17
* 717 6638
= 6639 1
* 1234 751
* 1231 1138
= 6642 1
* 1234 820
* 1231 872
= 6645 1
* 127 717
* 127 6647
* 17 6648
* 6614 127
= 1 6650
= 6650 1
* 6648 17
* 142 998
* 142 6654
* 6655 127
= 6656 1
* 17 6647
* 127 6658
* 127 6654
* 142 6660
= 6661 1
* 1022 6647
* 127 142
* 6664 1
* 127 753
= 6665 6666
* 751 1
* 142 59
= 6668 6669
all 6670
spec 86 17 2711
spec 6671 127 6672
spec 6667 6647 6673
* 820 6647
* 872 6654
* 1 6654
= 6676 6677
* 1 142
= 753 6679
spec 66 127 2711
spec 6680 17 6681
refl 6675
law 6683
subst 6678 820 1022 6682 6684
= 1 6676
* 872 1
* 142 342
= 6687 6688
* 718 1
* 717 59
= 6690 6691
all 6692
spec 86 127 2711
spec 6693 17 6694
spec 6689 6647 6695
subst 6686 6675 6659 6696 6684
subst 6662 6675 6663 6685 6697
subst 6662 6663 6649 6674 6698
* 6647 17
* 127 6700
* 6654 127
* 142 6702
= 6703 753
= 6702 1
* 127 1012
* 127 998
* 142 6707
= 6708 1
* 1022 717
spec 6667 717 6673
* 820 717
* 872 998
= 6713 3638
refl 6712
law 6715
subst 6714 820 1022 6682 6716
= 1 6713
spec 6689 717 6695
subst 6718 6712 6706 6719 6716
subst 6709 6712 6710 6717 6720
subst 6709 6710 6658 6711 6721
* 127 1138
* 142 2603
= 6724 753
spec 6113 17 6114
refl 6723
law 6727
subst 6725 1138 1012 6726 6728
* 6654 1
* 142 2610
= 6730 6731
spec 6693 717 6694
spec 6732 17 6733
subst 6705 6723 6706 6729 6734
subst 6705 6706 6658 6722 6735
refl 6701
law 6737
subst 6704 6700 6658 6736 6738
* 6655 1
* 142 6730
= 6740 6741
spec 6693 6647 6694
spec 6742 17 6743
subst 6657 6701 6659 6739 6744
subst 6657 6659 6649 6699 6745
* 1 127
= 6650 6747
= 6614 1
* 127 1234
* 142 1231
= 6751 753
spec 6113 127 6114
refl 6750
law 6754
subst 6752 1234 6647 6753 6755
* 6647 127
spec 6732 127 6733
= 1232 6679
refl 1235
law 6760
subst 6759 1234 6647 6753 6761
= 1 1232
* 1231 1
* 998 753
= 6764 6765
spec 3594 127 3595
spec 6766 127 6767
subst 6763 1235 6607 6768 6761
subst 6749 1235 6757 6762 6769
subst 6749 6757 6750 6758 6770
subst 6749 6750 6648 6756 6771
refl 6634
law 6773
subst 6748 6607 6648 6772 6774
subst 6652 6653 6649 6746 6775
subst 6651 6634 6649 6776 6774
* 6647 1022
* 6654 6664
= 6779 1
* 717 1022
* 127 6781
* 998 6664
* 142 6783
= 6784 753
= 6783 1
* 17 1234
* 127 1231
= 6788 342
refl 6787
law 6790
subst 6789 1234 6647 6753 6791
* 1012 127
* 6707 1
* 127 2610
= 6794 6795
spec 6671 717 6672
spec 6796 127 6797
* 1138 127
* 2603 142
= 6800 6679
refl 6799
law 6802
subst 6801 1138 1012 6726 6803
= 1 6800
* 2603 1
* 998 342
= 6806 6807
spec 3594 17 3595
spec 6808 127 6809
subst 6805 6799 6781 6810 6803
subst 6786 6799 6793 6804 6811
subst 6786 6793 6787 6798 6812
subst 6786 6787 6658 6792 6813
refl 6782
law 6815
subst 6785 6781 6658 6814 6816
spec 6732 1022 6733
subst 6780 6782 6659 6817 6818
subst 6780 6659 6649 6699 6819
* 6647 820
* 6654 872
= 6822 6730
refl 6821
law 6824
subst 6823 820 1022 6682 6825
* 1 872
= 6645 6827
refl 6644
law 6829
subst 6828 1234 6647 6753 6830
subst 6646 6821 6778 6826 6831
subst 6646 6778 6649 6820 6832
subst 6646 6649 6634 6777 6833
= 6764 6645
= 1 1138
refl 751
law 6837
subst 6836 751 820 2711 6838
subst 6835 820 751 6839 6830
subst 6643 6644 6634 6834 6840
* 127 5989
* 5 6842
= 1 6642
* 5 142
* 6647 6845
* 6654 1012
= 6847 1
* 5 5989
* 127 6849
* 17 6110
* 142 6851
= 6852 1
* 2104 5989
* 1017 1
* 17 753
= 6855 6856
* 163 1
* 127 59
= 6858 6859
all 6860
spec 86 5 2711
spec 6861 127 6862
spec 6857 5989 6863
* 163 5989
* 161 6110
* 1 6110
= 6866 6867
spec 6680 5 6681
refl 6865
law 6870
subst 6868 163 2104 6869 6871
= 1 6866
* 142 70
= 2646 6874
spec 6693 5 6694
spec 6875 5989 6876
subst 6873 6865 6850 6877 6871
subst 6853 6865 6854 6872 6878
subst 6853 6854 6843 6864 6879
* 717 6845
* 127 6881
* 998 1012
* 142 6883
= 6884 753
= 6883 1
* 5 1981
* 17 1451
= 6888 70
refl 6887
law 6890
subst 6889 1981 5989 6115 6891
* 5 717
* 6893 142
* 17 998
* 6895 1
* 17 2610
= 6896 6897
spec 6861 717 6862
spec 6898 142 6899
* 718 142
* 1240 717
= 6902 3544
spec 6113 5 6114
refl 6901
law 6905
subst 6903 718 6893 6904 6906
= 1 6902
* 1240 1
* 998 70
= 6909 6910
spec 3594 5 3595
spec 6911 142 6912
subst 6908 6901 6881 6913 6906
subst 6886 6901 6894 6907 6914
subst 6886 6894 6887 6900 6915
subst 6886 6887 6849 6892 6916
refl 6882
law 6918
subst 6885 6881 6849 6917 6919
spec 6732 6845 6733
subst 6848 6882 6850 6920 6921
subst 6848 6850 6843 6880 6922
* 6647 751
* 6654 1138
= 6925 6730
= 720 3544
spec 66 142 2711
spec 6927 5 6928
refl 6924
law 6930
subst 6926 751 6845 6929 6931
* 1 1138
= 6642 6933
refl 6641
law 6935
subst 6934 1234 6647 6753 6936
subst 6643 6924 6846 6932 6937
subst 6643 6846 6843 6923 6938
subst 6844 6641 6843 6939 6936
* 5 6647
* 142 6941
* 17 6654
* 717 6943
= 6944 1
* 142 6647
* 5 6946
* 717 6654
* 17 6948
= 6949 70
= 6948 1
* 6664 717
* 5989 1
* 142 720
= 6953 6954
spec 6693 142 6694
spec 6955 717 6956
* 872 717
* 1981 998
= 6959 3638
spec 6927 127 6928
refl 6958
law 6962
subst 6960 872 6664 6961 6963
= 1 6959
* 1981 1
* 717 753
= 6966 6967
spec 3498 127 3499
spec 6968 717 6969
subst 6965 6958 6946 6970 6963
subst 6951 6958 6952 6964 6971
subst 6951 6952 6842 6957 6972
refl 6947
law 6974
subst 6950 6946 6842 6973 6975
* 6845 6647
* 1012 1
* 17 720
= 6978 6979
spec 6861 142 6862
spec 6980 6647 6981
* 751 6647
* 1138 6654
= 6984 6677
refl 6983
law 6986
subst 6985 751 6845 6929 6987
= 1 6984
* 1138 1
* 717 70
= 6990 6991
spec 3498 5 3499
spec 6992 6647 6993
subst 6989 6983 6942 6994 6987
subst 6945 6983 6977 6988 6995
subst 6945 6977 6947 6982 6996
subst 6945 6947 6843 6976 6997
= 6639 720
= 6638 1
* 6647 5
* 6654 17
= 7002 1
* 127 6893
* 142 6895
= 7005 1
* 2104 717
spec 6857 717 6863
* 163 717
* 161 998
= 7010 3638
refl 7009
law 7012
subst 7011 163 2104 6869 7013
= 1 7010
spec 6875 717 6876
subst 7015 7009 7004 7016 7013
subst 7006 7009 7007 7014 7017
subst 7006 7007 6941 7008 7018
* 127 718
* 142 1240
= 7021 753
refl 7020
law 7023
subst 7022 718 6893 6904 7024
spec 6732 5 6733
subst 7003 7020 7004 7025 7026
subst 7003 7004 6941 7019 7027
* 1 17
= 6638 7029
refl 1333
law 7031
subst 7030 1234 6647 6753 7032
subst 7000 7001 6941 7028 7033
refl 6637
law 7035
subst 6999 1333 6941 7034 7036
subst 6640 6942 6843 6998 7037
subst 6640 6843 6641 6940 7038
subst 6640 6641 6634 6841 7039
= 720 6639
= 1 1234
refl 161
law 7043
subst 7042 161 1333 2711 7044
subst 7041 1333 161 7045 7036
subst 6636 6637 6634 7040 7046
* 17 6583
= 1 6635
* 142 1017
* 717 6647
= 7051 1
* 1017 142
* 6647 1
* 127 720
= 7054 7055
spec 6671 142 6672
spec 7056 142 7057
* 161 142
* 1234 717
= 7060 3544
spec 6927 17 6928
refl 7059
law 7063
subst 7061 161 1017 7062 7064
= 1 7060
* 1234 1
* 717 342
= 7067 7068
spec 3498 17 3499
spec 7069 142 7070
subst 7066 7059 7050 7071 7064
subst 7052 7059 7053 7065 7072
subst 7052 7053 7048 7058 7073
= 6635 720
refl 6633
law 7076
subst 7075 161 1017 7062 7077
subst 6636 7050 7048 7074 7078
subst 7049 6633 7048 7079 7077
* 717 720
= 6628 7081
spec 3498 142 3499
spec 7082 17 7083
subst 6632 6633 7050 7078 7084
subst 6632 7050 7048 7074 7085
subst 6632 7048 6633 7080 7086
subst 6632 6633 6634 7047 7087
subst 6630 17 208 2711 7088
mp 6611 6627 7089
mp 6608 2711 7090
intro 7091
gen 7092
mp 6604 6606 7093
intro 7094
dne 7095
mp 6579 6601 7096
mp 2649 2711 7097
intro 7098
dne 7099
mp 309 2711 7100
spec 213 1 2711
mp 207 7102 2711
* 6612 17
= 7104 1
* 142 751
* 6607 5
* 717 1138
= 7108 1
* 142 820
* 717 872
= 7111 1
* 127 161
* 142 1234
= 7114 1
* 127 1333
* 142 6638
= 7117 1
* 5 6648
* 6614 17
= 1 7120
= 7120 1
* 6648 5
* 6655 17
= 7124 1
* 127 6941
* 142 6943
= 7127 1
* 2104 6647
spec 6857 6647 6863
* 163 6647
* 161 6654
= 7132 6677
refl 7131
law 7134
subst 7133 163 2104 6869 7135
= 1 7132
spec 6875 6647 6876
subst 7137 7131 7126 7138 7135
subst 7128 7131 7129 7136 7139
subst 7128 7129 7119 7130 7140
* 127 7001
* 142 7002
= 7143 753
refl 7142
law 7145
subst 7144 7001 6941 7028 7146
spec 6742 5 6743
subst 7125 7142 7126 7147 7148
subst 7125 7126 7119 7141 7149
= 7120 7029
refl 7107
law 7152
subst 7151 6607 6648 6772 7153
subst 7122 7123 7119 7150 7154
subst 7121 7107 7119 7155 7153
= 7117 753
refl 7116
law 7158
subst 7157 1333 6941 7034 7159
subst 7118 7126 7119 7141 7160
subst 7118 7119 7107 7156 7161
= 753 7117
subst 7163 1333 161 7045 7159
subst 7115 7116 7107 7162 7164
* 17 6664
= 1 7114
* 127 1017
= 6946 1
* 1022 142
spec 6667 142 6673
* 820 142
= 6958 3544
refl 7172
law 7174
subst 7173 820 1022 6682 7175
= 1 6958
spec 6689 142 6695
subst 7177 7172 7168 7178 7175
subst 7169 7172 7170 7176 7179
subst 7169 7170 7166 7171 7180
= 7114 753
refl 7113
law 7183
subst 7182 161 1017 7062 7184
subst 7115 7168 7166 7181 7185
subst 7167 7113 7166 7186 7184
* 142 1022
* 717 6664
= 7189 1
* 17 872
* 127 1981
= 7192 342
refl 7191
law 7194
subst 7193 872 6664 6961 7195
* 1017 127
spec 7056 127 7057
* 161 127
* 1234 142
= 7200 6679
refl 7199
law 7202
subst 7201 161 1017 7062 7203
= 1 7200
spec 7069 127 7070
subst 7205 7199 7188 7206 7203
subst 7190 7199 7197 7204 7207
subst 7190 7197 7191 7198 7208
subst 7190 7191 7166 7196 7209
= 7111 720
refl 7110
law 7212
subst 7211 820 1022 6682 7213
subst 7112 7188 7166 7210 7214
subst 7112 7166 7113 7187 7215
subst 7112 7113 7107 7165 7216
= 720 7111
subst 7218 820 751 6839 7213
subst 7109 7110 7107 7217 7219
* 5 6583
= 1 7108
* 142 6845
* 717 1012
= 7224 1
* 6845 142
spec 6980 142 6981
* 751 142
* 1138 717
= 7229 3544
refl 7228
law 7231
subst 7230 751 6845 6929 7232
= 1 7229
spec 6992 142 6993
subst 7234 7228 7223 7235 7232
subst 7225 7228 7226 7233 7236
subst 7225 7226 7221 7227 7237
= 7108 720
refl 7106
law 7240
subst 7239 751 6845 6929 7241
subst 7109 7223 7221 7238 7242
subst 7222 7106 7221 7243 7241
spec 7082 5 7083
subst 7105 7106 7223 7242 7245
subst 7105 7223 7221 7238 7246
subst 7105 7221 7106 7244 7247
subst 7105 7106 7107 7220 7248
subst 6630 5 208 2711 7249
mp 6611 6627 7250
mp 6608 2711 7251
intro 7252
gen 7253
mp 211 7103 7254
intro 7255
dne 7256
mp 6579 6601 7257
mp 2649 2711 7258
intro 7259
dne 7260
mp 206 7101 7261
intro 7262
intro 7263
intro 7264
intro 7265
intro 7266
gen 7267
gen 7268
gen 7269
gen 7270
gen 7271
mp 2659 6576 7272
intro 7273
= 6160 1
+ 2595 2604
+ 6248 6256
= 7277 1
+ 2601 2607
* 6251 5
+ 6250 7280
* 6249 5
+ 6257 7282
+ 7281 7283
= 7284 1
* 1 3839
* 1 3584
* 5 3839
* 5 3584
+ 7288 7289
+ 7287 7290
+ 7286 7291
* 6162 18
= 1 7293
= 7293 1
+ 3839 3584
* 7296 13
+ 3841 3586
+ 5 17
* 7298 7299
= 7300 1
+ 7286 7288
+ 7287 7289
+ 7302 7303
* 5 3841
* 17 3841
+ 7305 7306
* 5 3586
* 17 3586
+ 7308 7309
+ 7307 7310
= 7311 1
+ 7288 7303
+ 7286 7313
+ 7306 7310
+ 7305 7315
+ 7305 1
= 7316 7317
+ 7308 1
+ 7306 7319
+ 7306 1
+ 7308 7321
= 7320 7322
* 127 3722
+ 7324 8
+ 7324 1
+ 5 7326
= 7325 7327
all 7328
spec 34 7288 2711
spec 7329 7287 7330
spec 7323 7289 7331
refl 7314
law 7333
subst 7318 7313 7291 7332 7334
+ 7307 1
+ 7305 7321
= 7336 7337
* 17 3722
+ 7339 5
+ 7340 1
+ 7339 8
= 7341 7342
all 7343
spec 23 7286 2711
spec 7344 7288 7345
spec 7338 7303 7346
subst 7312 7314 7292 7335 7347
* 3839 13
* 3584 13
+ 7349 7350
* 3841 7299
* 3586 7299
+ 7352 7353
= 7354 1
+ 7302 7350
+ 7307 7353
= 7357 7336
= 7353 1
* 3584 1
* 3584 5
+ 7360 7361
* 3586 5
* 3586 17
+ 7363 7364
= 7365 1
+ 7287 7361
+ 7308 7364
= 7368 7319
= 7364 1
* 5 1261
* 717 7371
* 17 1383
* 998 7373
= 7374 1
* 6893 1261
spec 6898 1261 6899
* 718 1261
* 1240 1383
= 7379 3601
refl 7378
law 7381
subst 7380 718 6893 6904 7382
= 1 7379
spec 6911 1261 6912
subst 7384 7378 7372 7385 7382
subst 7375 7378 7376 7383 7386
subst 7375 7376 7289 7377 7387
* 717 1279
* 998 1456
= 7390 2610
spec 3602 5 3603
refl 7389
law 7393
subst 7391 1279 7371 7392 7394
spec 3590 5 3596
subst 7370 7389 7372 7395 7396
subst 7370 7372 7289 7388 7397
refl 7367
law 7399
subst 7369 7361 7289 7398 7400
+ 1 7364
= 7365 7402
= 7363 1
* 717 6101
* 5 1383
* 998 7406
= 7407 1
* 3544 1261
* 5 998
* 7410 1
* 5 2610
= 7411 7412
spec 86 1 2711
spec 85 717 7414
spec 7413 1261 7415
* 720 1261
* 2126 1383
= 7418 3601
spec 6113 1 6114
refl 7417
law 7421
subst 7419 720 3544 7420 7422
= 1 7418
spec 3594 1 3595
spec 3497 1261 7425
subst 7424 7417 7405 7426 7422
subst 7408 7417 7409 7423 7427
subst 7408 7409 7287 7416 7428
* 717 6100
* 998 1463
= 7431 2610
spec 3602 1 3603
refl 7430
law 7434
subst 7432 6100 6101 7433 7435
spec 3590 1 3596
subst 7404 7430 7405 7436 7437
subst 7404 7405 7287 7429 7438
refl 7362
law 7440
subst 7403 7360 7287 7439 7441
subst 7366 7367 7303 7401 7442
* 3586 8
+ 7363 3587
= 7444 7445
* 3367 8
* 3367 5
* 3367 1
+ 7448 7449
= 7447 7450
all 7451
spec 74 3584 2711
spec 7452 1 7453
spec 7446 5 7454
subst 7359 7362 7303 7443 7455
refl 7356
law 7457
subst 7358 7350 7303 7456 7458
+ 1 7353
= 7354 7460
= 7352 1
* 3839 1
* 3839 5
+ 7463 7464
* 3841 5
* 3841 17
+ 7466 7467
= 7468 1
+ 7286 7464
+ 7305 7467
= 7471 7317
= 7467 1
* 142 7371
* 717 7373
= 7475 1
* 6845 1261
spec 6980 1261 6981
* 751 1261
* 1138 1383
= 7480 3601
refl 7479
law 7482
subst 7481 751 6845 6929 7483
= 1 7480
spec 6992 1261 6993
subst 7485 7479 7474 7486 7483
subst 7476 7479 7477 7484 7487
subst 7476 7477 7288 7478 7488
* 142 1279
* 717 1456
= 7491 720
refl 7490
law 7493
subst 7492 1279 7371 7392 7494
spec 3844 5 3845
subst 7473 7490 7474 7495 7496
subst 7473 7474 7288 7489 7497
refl 7470
law 7499
subst 7472 7464 7288 7498 7500
+ 1 7467
= 7468 7502
= 7466 1
* 142 6101
* 717 7406
= 7506 1
* 6679 1261
* 6893 1
* 5 720
= 7509 7510
spec 85 142 7414
spec 7511 1261 7512
* 753 1261
* 718 1383
= 7515 3601
spec 6927 1 6928
refl 7514
law 7518
subst 7516 753 6679 7517 7519
= 1 7515
spec 3498 1 3499
spec 6692 1261 7522
subst 7521 7514 7505 7523 7519
subst 7507 7514 7508 7520 7524
subst 7507 7508 7286 7513 7525
* 142 6100
* 717 1463
= 7528 720
refl 7527
law 7530
subst 7529 6100 6101 7433 7531
spec 3844 1 3845
subst 7504 7527 7505 7532 7533
subst 7504 7505 7286 7526 7534
refl 7465
law 7536
subst 7503 7463 7286 7535 7537
subst 7469 7470 7302 7501 7538
* 3841 8
+ 7466 3842
= 7540 7541
* 3722 8
* 3722 5
+ 7544 3890
= 7543 7545
all 7546
spec 74 3839 2711
spec 7547 1 7548
spec 7542 5 7549
subst 7462 7465 7302 7539 7550
refl 7351
law 7552
subst 7461 7349 7302 7551 7553
subst 7355 7356 7304 7459 7554
* 7298 1
+ 3842 3587
= 7556 7557
+ 3722 5
* 7559 1
+ 3890 59
= 7560 7561
all 7562
spec 80 3839 2711
spec 7563 3584 7564
spec 7558 13 7565
subst 7301 7351 7304 7555 7566
subst 7301 7304 7292 7348 7567
* 7296 8
* 7298 18
= 7570 7556
= 25 42
spec 15 5 2711
spec 7572 1 7573
refl 7569
law 7575
subst 7571 8 13 7574 7576
* 1 18
= 7293 7578
= 6162 1
+ 142 717
* 1261 7581
+ 717 998
* 1383 7583
= 7584 1
+ 2598 1495
+ 1411 2240
= 7587 1
+ 3839 1495
+ 3841 2240
+ 3841 1
= 7590 7591
refl 7589
law 7593
subst 7592 1495 3584 3604 7594
+ 1 2240
= 7587 7596
refl 7586
law 7598
subst 7597 2598 3839 3850 7599
subst 7588 7589 7296 7595 7600
+ 717 1
* 1383 7602
+ 1411 3588
= 7603 7604
* 1974 8
+ 3612 3492
= 7606 7607
all 7608
spec 74 1261 2711
spec 7609 142 7610
spec 7605 717 7611
subst 7585 7586 7296 7601 7612
= 6162 3588
+ 1 998
= 2876 7615
spec 15 717 2711
spec 7616 142 7617
refl 2622
law 7619
subst 7614 2621 7581 7618 7620
subst 7580 7582 7296 7613 7621
refl 2623
law 7623
subst 7579 2622 7296 7622 7624
subst 7295 7569 7297 7577 7625
subst 7295 7297 7292 7568 7626
subst 7294 2623 7292 7627 7624
+ 7286 7289
+ 7287 7288
+ 7629 7630
+ 7305 7309
+ 7308 7306
+ 7632 7633
= 7634 1
+ 7289 7630
+ 7286 7636
+ 7309 7633
+ 7305 7638
= 7639 7317
= 7638 1
+ 7289 7288
+ 7287 7642
+ 7309 7306
+ 7308 7644
= 7645 7319
+ 7309 1
+ 1 7309
= 7647 7648
spec 15 7289 2711
spec 7649 7288 7650
refl 7643
law 7652
subst 7646 7642 7290 7651 7653
+ 7309 7319
+ 7308 7647
= 7655 7656
* 127 3367
+ 7658 8
+ 7658 1
+ 5 7660
= 7659 7661
all 7662
spec 34 7289 2711
spec 7663 7287 7664
spec 7657 7288 7665
subst 7641 7643 7291 7654 7666
refl 7637
law 7668
subst 7640 7636 7291 7667 7669
+ 7632 1
+ 7305 7647
= 7671 7672
spec 7344 7289 7345
spec 7673 7630 7674
subst 7635 7637 7292 7670 7675
+ 7629 2607
+ 7632 7283
= 7678 7671
= 7283 1
+ 7288 7287
+ 1 7306
= 7321 7682
spec 15 7288 2711
spec 7683 7287 7684
+ 7288 2606
+ 7306 7282
= 7687 7321
= 7282 1
= 7282 64
= 6249 1
+ 3584 0
add0 3584
law 7693
+ 3584 1443
+ 3586 1435
+ 3586 1
= 7696 7697
spec 49 142 2711
refl 7695
law 7700
subst 7698 1443 0 7699 7701
+ 1 1435
= 6249 7703
refl 2596
law 7705
subst 7704 1495 3584 3604 7706
subst 7691 7695 7692 7702 7707
subst 7691 7692 3584 7694 7708
refl 2606
law 7710
subst 7690 2596 3584 7709 7711
subst 7689 7360 7287 7439 7712
refl 7686
law 7714
subst 7688 2606 7287 7713 7715
+ 1 7282
= 7283 7717
= 6257 1
= 6257 7029
= 6251 1
+ 0 3839
spec 3 3839 2711
+ 0 2598
+ 0 1411
= 7725 2
refl 7724
law 7727
subst 7726 2598 3839 3850 7728
+ 1 1411
= 6251 7730
spec 49 717 2711
refl 2599
law 7733
subst 7731 1435 0 7732 7734
subst 7721 7724 7722 7729 7735
subst 7721 7722 3839 7723 7736
refl 2605
law 7738
subst 7720 2599 3839 7737 7739
subst 7719 7464 7288 7498 7740
refl 2607
law 7742
subst 7718 2605 7288 7741 7743
subst 7680 7686 7681 7716 7744
subst 7680 7681 7630 7685 7745
refl 7677
law 7747
subst 7679 2607 7630 7746 7748
+ 1 7283
= 7284 7750
= 7281 1
+ 7289 7286
spec 7649 7286 7650
+ 7289 2600
+ 7309 7280
= 7756 7647
= 7280 1
= 7280 64
refl 2600
law 7760
subst 7759 2599 3839 7737 7761
subst 7758 7463 7286 7535 7762
refl 7755
law 7764
subst 7757 2600 7286 7763 7765
+ 1 7280
= 7281 7767
= 6250 1
= 6250 7029
refl 2597
law 7771
subst 7770 2596 3584 7709 7772
subst 7769 7361 7289 7398 7773
refl 2601
law 7775
subst 7768 2597 7289 7774 7776
subst 7752 7755 7753 7766 7777
subst 7752 7753 7629 7754 7778
refl 7279
law 7780
subst 7751 2601 7629 7779 7781
subst 7285 7677 7631 7749 7782
subst 7285 7631 7292 7676 7783
subst 7285 7292 2623 7628 7784
* 2601 2607
= 7786 0
* 2595 2604
= 7788 0
* 6248 6256
= 7790 0
* 7281 1
= 7792 0
+ 6248 7281
+ 6256 1
= 7794 7795
+ 7281 1
= 7277 7797
imp 7796 7798
imp 7793 7799
imp 7791 7800
* 6282 6289
= 7802 0
+ 6282 5
+ 6289 1
= 7804 7805
+ 6282 6289
= 7807 8
imp 7806 7808
imp 99 7809
imp 7803 7810
all 7811
+ 2373 1411
* 7813 17
= 7814 0
+ 7813 5
= 7816 25
+ 7813 17
= 7818 8
imp 7817 7819
imp 99 7820
imp 7815 7821
all 7822
all 7823
spec 2583 2595 2711
spec 7824 2604 7825
spec 7812 2601 7826
spec 7801 2607 7827
+ 2598 2614
+ 1449 6100
* 7829 7830
= 7831 0
imp 2142 7832
imp 2950 7833
* 6295 6298
= 7835 0
imp 99 7836
imp 1978 7837
all 7838
+ 3612 70
+ 69 3492
* 7840 7841
= 7842 0
imp 99 7843
imp 3054 7844
all 7845
all 7846
spec 2593 1265 2711
spec 7847 998 7848
spec 7839 127 7849
spec 7834 17 7850
mp 1980 7851 2711
mp 1104 7852 2711
mp 7789 7828 7853
* 2596 2599
= 7855 0
* 6249 6251
= 7857 0
* 6253 6259
= 7859 0
imp 4624 7860
imp 7858 7861
* 6283 6285
= 7863 0
* 6287 6292
= 7865 0
imp 99 7866
imp 7864 7867
all 7868
* 6319 17
= 7870 0
+ 6320 70
+ 69 6327
* 7872 7873
= 7874 0
imp 99 7875
imp 7871 7876
all 7877
all 7878
spec 2593 2596 2711
spec 7879 2599 7880
spec 7869 5 7881
spec 7862 1 7882
= 1428 0
= 1391 0
+ 2240 48
+ 1427 3588
* 7886 7887
= 7888 0
imp 2951 7889
imp 7885 7890
= 2233 0
+ 3612 48
* 0 5
+ 7894 3492
* 7893 7895
= 7896 0
imp 99 7897
imp 7892 7898
all 7899
= 2259 0
+ 2266 70
+ 69 2969
* 7902 7903
= 7904 0
imp 99 7905
imp 7901 7906
all 7907
all 7908
spec 2593 1261 2711
spec 7909 0 7910
spec 7900 717 7911
spec 7891 142 7912
mul0 1261
law 7914
mp 7884 7913 7915
mp 1982 7916 2711
mp 7856 7883 7917
mp 99 7918 2711
mp 7787 7854 7919
mp 2609 7920 2711
subst 7278 7279 2623 7785 7921
* 17 1265
* 127 1265
+ 6707 7924
+ 7923 7925
+ 6895 7926
= 1 7277
+ 6895 7924
+ 7923 6707
+ 7929 7930
+ 7924 3839
* 127 1261
* 142 1265
+ 7933 7934
+ 7932 7935
= 7936 1
+ 7924 7930
+ 6895 7938
+ 3839 7935
+ 7924 7940
+ 7924 1
= 7941 7942
= 7940 1
+ 7924 6707
+ 7923 7945
+ 3839 7934
+ 7933 7947
+ 7933 1
= 7948 7949
+ 3839 1
+ 1 3839
= 7951 7952
spec 15 7924 2711
spec 7953 6707 7954
refl 7946
law 7956
subst 7950 7945 7925 7955 7957
+ 3839 7949
+ 7933 7951
= 7959 7960
+ 3841 8
+ 5 7591
= 7962 7963
all 7964
spec 34 7924 2711
spec 7965 7923 7966
spec 7961 6707 7967
subst 7944 7946 7926 7958 7968
refl 7939
law 7970
subst 7943 7938 7926 7969 7971
+ 7932 1
+ 7924 7951
= 7973 7974
+ 3839 5
+ 7976 1
+ 3839 8
= 7977 7978
all 7979
spec 23 6895 2711
spec 7980 7924 7981
spec 7975 7930 7982
subst 7937 7939 7927 7972 7983
+ 7929 2604
+ 7932 6256
= 7986 7973
= 6256 1
+ 6707 7923
+ 7934 1
+ 1 7934
= 7990 7991
spec 15 6707 2711
spec 7992 7923 7993
+ 6707 1927
+ 7934 6255
= 7996 7990
spec 6102 17 6103
refl 7995
law 7999
subst 7997 1927 7923 7998 8000
+ 1 6255
= 6256 8002
* 1 1265
= 2614 8004
spec 66 998 2711
spec 8005 127 8006
refl 2604
law 8008
subst 8003 2603 6707 8007 8009
subst 7988 7995 7989 8001 8010
subst 7988 7989 7930 7994 8011
refl 7985
law 8013
subst 7987 2604 7930 8012 8014
+ 1 6256
= 7277 8016
= 6248 1
+ 7924 6895
spec 7953 6895 7954
+ 7924 1240
+ 3839 1675
= 8022 7951
spec 8005 17 8006
refl 8021
law 8025
subst 8023 1240 6895 8024 8026
+ 1 1675
= 6248 8028
spec 6102 127 6103
refl 2595
law 8031
subst 8029 1675 7924 8030 8032
subst 8018 8021 8019 8027 8033
subst 8018 8019 7929 8020 8034
refl 7276
law 8036
subst 8017 2595 7929 8035 8037
subst 7278 7985 7931 8015 8038
subst 7278 7931 7927 7984 8039
subst 7928 7276 7927 8040 8037
+ 998 1265
+ 17 127
* 8042 8043
+ 1265 1261
+ 127 142
* 8045 8046
= 8047 1
+ 6895 6707
+ 7923 7924
+ 8049 8050
+ 7924 7934
+ 7933 3839
+ 8052 8053
= 8054 1
+ 6707 8050
+ 6895 8056
+ 7934 8053
+ 7924 8058
= 8059 7942
+ 7934 7949
+ 7933 7990
= 8061 8062
+ 3584 8
+ 3584 1
+ 5 8065
= 8064 8066
all 8067
spec 34 6707 2711
spec 8068 7923 8069
spec 8063 7924 8070
refl 8057
law 8072
subst 8060 8056 7926 8071 8073
+ 8052 1
+ 7924 7990
= 8075 8076
spec 7980 6707 7981
spec 8077 8050 8078
subst 8055 8057 7927 8074 8079
* 998 8043
* 1265 8043
+ 8081 8082
* 1265 8046
* 1261 8046
+ 8084 8085
= 8086 1
+ 8049 8082
+ 8052 8085
= 8089 8075
= 8085 1
+ 1927 1675
+ 6255 2598
= 8093 1
+ 7923 1675
+ 7933 2598
= 8096 7949
refl 8095
law 8098
subst 8097 1675 7924 8030 8099
+ 1 2598
= 8093 8101
refl 8092
law 8103
subst 8102 1927 7923 7998 8104
subst 8094 8095 8050 8100 8105
* 1261 128
+ 6255 6100
= 8107 8108
* 1383 8
+ 1463 3588
= 8110 8111
all 8112
spec 74 1265 2711
spec 8113 17 8114
spec 8109 127 8115
subst 8091 8092 8050 8106 8116
refl 8088
law 8118
subst 8090 8082 8050 8117 8119
+ 1 8085
= 8086 8121
= 8084 1
+ 1240 2603
+ 1675 1449
= 8125 1
+ 6895 2603
+ 7924 1449
= 8128 7942
refl 8127
law 8130
subst 8129 2603 6707 8007 8131
+ 1 1449
= 8125 8133
refl 8124
law 8135
subst 8134 1240 6895 8024 8136
subst 8126 8127 8049 8132 8137
* 1265 128
+ 1675 2614
= 8139 8140
* 1261 8
+ 1279 6100
= 8142 8143
all 8144
spec 74 998 2711
spec 8145 17 8146
spec 8141 127 8147
subst 8123 8124 8049 8138 8148
refl 8083
law 8150
subst 8122 8081 8049 8149 8151
subst 8087 8088 8051 8120 8152
* 8045 1
+ 2614 6100
= 8154 8155
+ 1261 5
* 8157 1
+ 6100 59
= 8158 8159
all 8160
spec 80 998 2711
spec 8161 1265 8162
spec 8156 8043 8163
subst 8048 8083 8051 8153 8164
subst 8048 8051 7927 8080 8165
* 8042 2576
* 8045 6159
= 8168 8154
+ 1 142
= 143 8170
spec 15 127 2711
spec 8171 17 8172
refl 8167
law 8174
subst 8169 2576 8043 8173 8175
* 1 6159
= 6160 8177
+ 1 1261
= 2902 8179
spec 15 1265 2711
spec 8180 998 8181
refl 2620
law 8183
subst 8178 2619 8042 8182 8184
subst 7275 8167 8044 8176 8185
subst 7275 8044 7927 8166 8186
subst 7275 7927 7276 8041 8187
subst 7275 7276 2623 7922 8188
mp 2624 2711 8189
* 2986 18
= 8191 1
+ 2611 2615
+ 1272 1934
+ 1927 1279
+ 8194 8195
= 8196 1
+ 2612 2616
+ 6263 6266
= 8199 1
+ 6664 6647
+ 1012 8201
+ 1017 8202
= 1 6166
= 6166 1
* 7581 8043
* 7583 8046
= 8207 1
+ 1017 6664
+ 1012 6647
+ 8209 8210
+ 6647 5989
+ 6707 6654
+ 8212 8213
= 8214 1
+ 6664 8210
+ 1017 8216
+ 5989 8213
+ 6647 8218
+ 6647 1
= 8219 8220
+ 6707 1
+ 5989 8222
+ 5989 1
+ 6707 8224
= 8223 8225
+ 6110 8
+ 6110 1
+ 5 8228
= 8227 8229
all 8230
spec 34 6664 2711
spec 8231 1012 8232
spec 8226 6647 8233
refl 8217
law 8235
subst 8221 8216 8202 8234 8236
+ 8212 1
+ 6647 8224
= 8238 8239
+ 6654 5
+ 8241 1
+ 6654 8
= 8242 8243
all 8244
spec 23 1017 2711
spec 8245 6664 8246
spec 8240 8210 8247
subst 8215 8217 8203 8237 8248
* 142 8043
* 717 8043
+ 8250 8251
* 717 8046
* 998 8046
+ 8253 8254
= 8255 1
+ 8209 8251
+ 8212 8254
= 8258 8238
= 8254 1
+ 1138 1234
+ 2603 1231
= 8262 1
+ 1012 1234
+ 6707 1231
= 8265 8222
refl 8264
law 8267
subst 8266 1234 6647 6753 8268
+ 1 1231
= 8262 8270
refl 8261
law 8272
subst 8271 1138 1012 6726 8273
subst 8263 8264 8210 8269 8274
* 998 128
+ 2603 2610
= 8276 8277
* 1265 8
+ 1934 2614
= 8279 8280
all 8281
spec 74 717 2711
spec 8282 17 8283
spec 8278 127 8284
subst 8260 8261 8210 8275 8285
refl 8257
law 8287
subst 8259 8251 8210 8286 8288
+ 1 8254
= 8255 8290
= 8253 1
+ 161 872
+ 1234 1981
= 8294 1
+ 1017 872
+ 6647 1981
= 8297 8220
refl 8296
law 8299
subst 8298 872 6664 6961 8300
+ 1 1981
= 8294 8302
refl 8293
law 8304
subst 8303 161 1017 7062 8305
subst 8295 8296 8209 8301 8306
* 717 128
+ 1234 720
= 8308 8309
* 998 8
+ 2126 2610
= 8311 8312
all 8313
spec 74 142 2711
spec 8314 17 8315
spec 8310 127 8316
subst 8292 8293 8209 8307 8317
refl 8252
law 8319
subst 8291 8250 8209 8318 8320
subst 8256 8257 8211 8289 8321
* 7583 1
+ 720 2610
= 8323 8324
* 1702 1
+ 2610 59
= 8326 8327
all 8328
spec 80 142 2711
spec 8329 717 8330
spec 8325 8043 8331
subst 8208 8252 8211 8322 8332
subst 8208 8211 8203 8249 8333
* 7581 2576
* 7583 6159
= 8336 8323
refl 8335
law 8338
subst 8337 2576 8043 8173 8339
= 6166 8177
refl 2626
law 8342
subst 8341 2621 7581 7618 8343
subst 8205 8335 8206 8340 8344
subst 8205 8206 8203 8334 8345
subst 8204 2626 8203 8346 8343
+ 1017 6647
+ 1012 6664
+ 8348 8349
+ 6647 6654
+ 6707 5989
+ 8351 8352
= 8353 1
+ 6647 8349
+ 1017 8355
+ 6654 8352
+ 6647 8357
= 8358 8220
= 8357 1
+ 6647 6664
+ 1012 8361
+ 6654 5989
+ 6707 8363
= 8364 8222
+ 6654 1
+ 1 6654
= 8366 8367
spec 15 6647 2711
spec 8368 6664 8369
refl 8362
law 8371
subst 8365 8361 8201 8370 8372
+ 6654 8222
+ 6707 8366
= 8374 8375
* 717 1265
+ 8377 8
+ 8377 1
+ 5 8379
= 8378 8380
all 8381
spec 34 6647 2711
spec 8382 1012 8383
spec 8376 6664 8384
subst 8360 8362 8202 8373 8385
refl 8356
law 8387
subst 8359 8355 8202 8386 8388
+ 8351 1
+ 6647 8366
= 8390 8391
spec 8245 6647 8246
spec 8392 8349 8393
subst 8354 8356 8203 8389 8394
+ 8348 2616
+ 8351 6266
= 8397 8390
= 6266 1
+ 6664 1012
+ 1 5989
= 8224 8401
spec 15 6664 2711
spec 8402 1012 8403
+ 6664 1138
+ 5989 2603
= 8406 8224
refl 8405
law 8408
subst 8407 1138 1012 6726 8409
+ 1 2603
= 6266 8411
refl 2616
law 8413
subst 8412 872 6664 6961 8414
subst 8399 8405 8400 8410 8415
subst 8399 8400 8349 8404 8416
refl 8396
law 8418
subst 8398 2616 8349 8417 8419
+ 1 6266
= 8199 8421
= 6263 1
+ 6647 1017
spec 8368 1017 8369
+ 6647 161
+ 6654 1234
= 8427 8366
refl 8426
law 8429
subst 8428 161 1017 7062 8430
+ 1 1234
= 6263 8432
refl 2612
law 8434
subst 8433 1234 6647 6753 8435
subst 8423 8426 8424 8431 8436
subst 8423 8424 8348 8425 8437
refl 8198
law 8439
subst 8422 2612 8348 8438 8440
subst 8200 8396 8350 8420 8441
subst 8200 8350 8203 8395 8442
subst 8200 8203 2626 8347 8443
* 2612 2616
= 8445 0
* 2611 2615
= 8447 0
* 8194 8195
= 8449 0
* 6263 1
= 8451 0
+ 8194 6263
+ 8195 1
= 8453 8454
+ 6263 1
= 8196 8456
imp 8455 8457
imp 8452 8458
imp 8450 8459
* 6371 6374
= 8461 0
+ 6371 5
+ 6374 1
= 8463 8464
+ 6371 6374
= 8466 8
imp 8465 8467
imp 99 8468
imp 8462 8469
all 8470
+ 2393 6370
* 8472 17
= 8473 0
+ 8472 5
= 8475 25
+ 8472 17
= 8477 8
imp 8476 8478
imp 99 8479
imp 8474 8480
all 8481
all 8482
spec 2583 2611 2711
spec 8483 2615 8484
spec 8471 2612 8485
spec 8460 2616 8486
* 6262 6265
= 8488 0
imp 4624 8489
imp 2950 8490
spec 7839 5 7849
spec 8491 1 8492
mp 1980 8493 2711
mp 99 8494 2711
mp 8448 8487 8495
+ 1231 720
+ 1981 2610
* 8497 8498
= 8499 0
imp 2142 8500
imp 4584 8501
imp 99 8448
imp 1980 8503
all 8504
= 1272 0
+ 1279 70
+ 69 6100
* 8507 8508
= 8509 0
imp 99 8510
imp 8506 8511
all 8512
all 8513
spec 2593 717 2711
spec 8514 142 8515
spec 8505 127 8516
spec 8502 17 8517
mp 1982 8518 2711
mp 1104 8519 2711
mp 8446 8496 8520
mp 2618 8521 2711
subst 8197 8198 2626 8444 8522
* 5 1265
+ 7410 8524
+ 8004 8525
+ 3638 8526
= 1 8196
+ 3638 8524
+ 8004 7410
+ 8529 8530
* 17 1261
+ 8524 8532
+ 7371 7923
+ 8533 8534
= 8535 1
+ 8524 8530
+ 3638 8537
+ 8532 8534
+ 8524 8539
+ 8524 1
= 8540 8541
= 8539 1
+ 8524 7410
+ 8004 8544
+ 8532 7923
+ 7371 8546
+ 7371 1
= 8547 8548
+ 8532 1
+ 1 8532
= 8550 8551
spec 15 8524 2711
spec 8552 7410 8553
refl 8545
law 8555
subst 8549 8544 8525 8554 8556
+ 8532 8548
+ 7371 8550
= 8558 8559
* 127 1383
+ 8561 8
+ 8561 1
+ 5 8563
= 8562 8564
all 8565
spec 34 8524 2711
spec 8566 8004 8567
spec 8560 7410 8568
subst 8543 8545 8526 8557 8569
refl 8538
law 8571
subst 8542 8537 8526 8570 8572
+ 8533 1
+ 8524 8550
= 8574 8575
+ 8532 5
+ 8577 1
+ 8532 8
= 8578 8579
all 8580
spec 23 3638 2711
spec 8581 8524 8582
spec 8576 8530 8583
subst 8536 8538 8527 8573 8584
+ 8529 2615
+ 8533 8195
= 8587 8574
= 8195 1
+ 7410 8004
+ 7923 1
+ 1 7923
= 8591 8592
spec 15 7410 2711
spec 8593 8004 8594
+ 7410 2614
+ 7923 1279
= 8597 8591
spec 6102 1 6103
refl 8596
law 8600
subst 8598 2614 8004 8599 8601
+ 1 1279
= 8195 8603
spec 8005 5 8006
refl 2615
law 8606
subst 8604 2126 7410 8605 8607
subst 8589 8596 8590 8602 8608
subst 8589 8590 8530 8595 8609
refl 8586
law 8611
subst 8588 2615 8530 8610 8612
+ 1 8195
= 8196 8614
= 8194 1
+ 8524 3638
spec 8552 3638 8553
+ 8524 2610
+ 8532 1934
= 8620 8550
spec 8005 1 8006
refl 8619
law 8623
subst 8621 2610 3638 8622 8624
+ 1 1934
= 8194 8626
spec 6102 5 6103
refl 2611
law 8629
subst 8627 1934 8524 8628 8630
subst 8616 8619 8617 8625 8631
subst 8616 8617 8529 8618 8632
refl 8193
law 8634
subst 8615 2611 8529 8633 8635
subst 8197 8586 8531 8613 8636
subst 8197 8531 8527 8585 8637
subst 8528 8193 8527 8638 8635
* 8042 13
* 8045 7299
= 8641 1
+ 3638 7410
+ 8004 8524
+ 8643 8644
+ 8524 7923
+ 7371 8532
+ 8646 8647
= 8648 1
+ 7410 8644
+ 3638 8650
+ 7923 8647
+ 8524 8652
= 8653 8541
+ 7923 8548
+ 7371 8591
= 8655 8656
+ 7933 8
+ 5 7949
= 8658 8659
all 8660
spec 34 7410 2711
spec 8661 8004 8662
spec 8657 8524 8663
refl 8651
law 8665
subst 8654 8650 8526 8664 8666
+ 8646 1
+ 8524 8591
= 8668 8669
spec 8581 7410 8582
spec 8670 8644 8671
subst 8649 8651 8527 8667 8672
* 998 13
* 1265 13
+ 8674 8675
* 1265 7299
* 1261 7299
+ 8677 8678
= 8679 1
+ 8643 8675
+ 8646 8678
= 8682 8668
= 8678 1
+ 2614 1934
+ 1279 1272
= 8686 1
+ 8004 1934
+ 7371 1272
= 8689 8548
refl 8688
law 8691
subst 8690 1934 8524 8628 8692
+ 1 1272
= 8686 8694
refl 8685
law 8696
subst 8695 2614 8004 8599 8697
subst 8687 8688 8644 8693 8698
spec 8113 1 8114
spec 8144 5 8700
subst 8684 8685 8644 8699 8701
refl 8681
law 8703
subst 8683 8675 8644 8702 8704
+ 1 8678
= 8679 8706
= 8677 1
+ 2610 2126
+ 1934 1927
= 8710 1
+ 3638 2126
+ 8524 1927
= 8713 8541
refl 8712
law 8715
subst 8714 2126 7410 8605 8716
+ 1 1927
= 8710 8718
refl 8709
law 8720
subst 8719 2610 3638 8622 8721
subst 8711 8712 8643 8717 8722
spec 8145 1 8146
spec 8281 5 8724
subst 8708 8709 8643 8723 8725
refl 8676
law 8727
subst 8707 8674 8643 8726 8728
subst 8680 8681 8645 8705 8729
spec 8156 13 8163
subst 8642 8676 8645 8730 8731
subst 8642 8645 8527 8673 8732
* 8042 8
* 8045 18
= 8735 8154
refl 8734
law 8737
subst 8736 8 13 7574 8738
= 8191 7578
refl 2625
law 8741
subst 8740 2619 8042 8182 8742
subst 8192 8734 8640 8739 8743
subst 8192 8640 8527 8733 8744
subst 8192 8527 8193 8639 8745
subst 8192 8193 2626 8523 8746
mp 2627 8190 8747
intro 8748
intro 8749
intro 8750
intro 8751
intro 8752
intro 8753
intro 8754
gen 8755
gen 8756
gen 8757
gen 8758
gen 8759
gen 8760
gen 8761
gen 8762
gen 8763
mp 2645 7274 8764
intro 8765
+ 820 751
* 1308 8767
= 8768 1
+ 377 1089
* 820 8770
+ 6577 478
* 59 8772
+ 8771 8773
+ 478 377
* 1 8775
+ 6583 6577
* 69 8777
+ 8776 8778
= 8779 0
= 1 872
refl 820
law 8782
subst 8781 820 0 2711 8783
* 0 8775
* 1 8777
+ 8785 8786
= 8787 0
= 1 69
refl 59
law 8790
subst 8789 59 0 2711 8791
* 0 8777
+ 8785 8793
= 8794 1
add0 0
law 8796
* 0 8772
+ 0 8798
+ 0 8793
= 8800 2
= 8793 1
+ 478 6577
* 0 8803
spec 49 8803 2711
= 8793 48
+ 6583 1
+ 1 6583
= 8807 8808
spec 15 6577 2711
spec 8809 478 8810
refl 8798
law 8812
subst 8806 8772 8803 8811 8813
subst 8802 8804 0 8805 8814
refl 8799
law 8816
subst 8801 8798 0 8815 8817
+ 1 8793
= 8794 8819
* 0 8770
= 8785 1
+ 1089 377
* 0 8823
spec 49 8823 2711
= 8785 48
+ 1 478
= 479 8827
spec 15 377 2711
spec 8828 1089 8829
refl 8821
law 8831
subst 8826 8770 8823 8830 8832
subst 8822 8824 0 8825 8833
+ 8821 8798
refl 8835
law 8836
subst 8820 8821 0 8834 8837
subst 8795 8799 1645 8818 8838
subst 8795 1645 0 8797 8839
subst 8788 0 59 8792 8840
subst 8780 0 820 8784 8841
* 1 1022
* 1 8843
* 5 478
* 1 8845
* 5 6577
* 1 8847
* 5 1022
* 5 8849
+ 8848 8850
+ 8846 8851
+ 8844 8852
* 872 8775
+ 8854 8778
= 1 8855
= 8855 1
+ 8844 8850
+ 8846 8848
+ 8858 8859
* 5 6664
* 5 8861
* 17 7166
+ 8862 8863
* 17 6577
* 5 8865
* 5 7048
+ 8866 8867
+ 8864 8868
= 8869 1
+ 8850 8859
+ 8844 8871
+ 8863 8868
+ 8862 8873
+ 8862 1
= 8874 8875
= 8873 1
+ 8850 8848
+ 8846 8878
+ 8863 8867
+ 8866 8880
+ 8866 1
= 8881 8882
+ 8863 1
+ 1 8863
= 8884 8885
spec 15 8850 2711
spec 8886 8848 8887
refl 8879
law 8889
subst 8883 8878 8851 8888 8890
+ 8863 8882
+ 8866 8884
= 8892 8893
* 127 6842
+ 8895 8
+ 8895 1
+ 5 8897
= 8896 8898
all 8899
spec 34 8850 2711
spec 8900 8846 8901
spec 8894 8848 8902
subst 8877 8879 8852 8891 8903
refl 8872
law 8905
subst 8876 8871 8852 8904 8906
+ 8864 1
+ 8862 8884
= 8908 8909
* 17 5989
* 17 8911
+ 8912 5
+ 8913 1
+ 8912 8
= 8914 8915
all 8916
spec 23 8844 2711
spec 8917 8850 8918
spec 8910 8859 8919
subst 8870 8872 8853 8907 8920
+ 8858 8773
+ 8864 8778
= 8923 8908
= 8778 1
* 64 8803
+ 6577 6583
* 2108 8927
= 8928 1
* 64 478
* 64 6577
+ 8930 8931
* 2108 6577
* 2108 6583
+ 8933 8934
= 8935 1
+ 8846 8931
+ 8866 8934
= 8938 8882
* 2108 1
* 5 70
= 8940 8941
spec 85 5 7414
spec 8942 6577 8943
refl 8937
law 8945
subst 8939 8931 8848 8944 8946
+ 1 8934
= 8935 8948
spec 8942 478 8943
refl 8932
law 8951
subst 8949 8930 8846 8950 8952
subst 8936 8937 8859 8947 8953
+ 6577 1
* 2108 8955
+ 8933 8940
= 8956 8957
* 1022 8
* 1022 5
* 1022 1
+ 8960 8961
= 8959 8962
all 8963
spec 74 64 2711
spec 8964 478 8965
spec 8958 6577 8966
subst 8929 8932 8859 8954 8967
* 64 8772
* 2108 8777
= 8970 8940
refl 8969
law 8972
subst 8971 8772 8803 8811 8973
= 8778 8786
= 70 7029
spec 66 5 2711
spec 8976 1 8977
refl 8773
law 8979
subst 8975 59 64 8978 8980
subst 8925 8969 8926 8974 8981
subst 8925 8926 8859 8968 8982
refl 8922
law 8984
subst 8924 8773 8859 8983 8985
+ 1 8778
= 8855 8987
= 8854 1
* 1022 8823
+ 377 478
* 6664 8991
= 8992 1
* 1022 1089
* 1022 377
+ 8994 8995
* 6664 377
* 6664 478
+ 8997 8998
= 8999 1
+ 8844 8995
+ 8862 8998
= 9002 8875
= 8998 1
* 5 2104
* 17 9005
* 17 1017
* 127 9007
= 9008 1
* 17 2104
* 5 9010
* 17 7168
= 9012 70
= 7168 1
* 2108 127
* 17 342
= 8961 9016
spec 6861 17 6862
spec 9017 127 9018
* 69 127
= 7172 6679
= 342 6747
spec 66 17 2711
spec 9022 5 9023
refl 9020
law 9025
subst 9021 69 2108 9024 9026
= 1 7172
* 127 70
= 975 9029
spec 6671 5 6672
spec 9030 127 9031
subst 9028 9020 9010 9032 9026
subst 9014 9020 9015 9027 9033
subst 9014 9015 8849 9019 9034
refl 9011
law 9036
subst 9013 9010 8849 9035 9037
* 2108 2104
spec 9017 2104 9018
* 69 2104
* 820 1017
* 1 1017
= 9042 9043
refl 9041
law 9045
subst 9044 69 2108 9024 9046
= 1 9042
spec 9030 2104 9031
subst 9048 9041 9006 9049 9046
subst 9009 9041 9039 9047 9050
subst 9009 9039 9011 9040 9051
subst 9009 9011 8850 9038 9052
* 127 377
* 17 9054
* 127 6578
= 9056 342
= 6578 1
* 5 163
* 17 161
= 9060 70
refl 9059
law 9062
subst 9061 163 2104 6869 9063
* 2104 5
spec 6857 5 6863
= 2099 7029
refl 1350
law 9068
subst 9067 163 2104 6869 9069
= 1 2099
spec 6875 5 6876
subst 9071 1350 9054 9072 9069
subst 9058 1350 9065 9070 9073
subst 9058 9065 9059 9066 9074
subst 9058 9059 9005 9064 9075
refl 9055
law 9077
subst 9057 9054 9005 9076 9078
spec 6667 377 6673
subst 9004 9055 9006 9079 9080
subst 9004 9006 8850 9053 9081
refl 9001
law 9083
subst 9003 8995 8850 9082 9084
+ 1 8998
= 8999 9086
= 8997 1
* 1 6747
* 17 9089
* 5 6845
* 127 9091
= 9092 1
* 17 6747
* 1 9094
* 127 6845
* 5 9096
= 9097 59
= 9096 1
* 7029 127
* 2104 1
* 5 342
= 9101 9102
spec 85 17 7414
spec 9103 127 9104
* 70 127
* 163 142
= 9107 6679
spec 9022 1 9023
refl 9106
law 9110
subst 9108 70 7029 9109 9111
= 1 9107
spec 6671 1 6672
spec 6860 127 9114
subst 9113 9106 9094 9115 9111
subst 9099 9106 9100 9112 9116
subst 9099 9100 8843 9105 9117
refl 9095
law 9119
subst 9098 9094 8843 9118 9120
* 7029 6747
spec 9103 6747 9104
* 70 6747
* 163 6845
* 1 6845
= 9125 9126
refl 9124
law 9128
subst 9127 70 7029 9109 9129
= 1 9125
spec 6860 6747 9114
subst 9131 9124 9090 9132 9129
subst 9093 9124 9122 9130 9133
subst 9093 9122 9095 9123 9134
subst 9093 9095 8844 9121 9135
* 17 1111
* 142 377
* 127 9138
= 9139 342
= 9138 1
* 1 342
* 5 751
= 9143 59
spec 6680 1 6681
refl 9142
law 9146
subst 9144 342 6747 9145 9147
* 6747 1
* 6845 1
* 5 753
= 9150 9151
spec 85 127 7414
spec 9152 1 9153
* 342 1
= 2428 64
refl 9155
law 9157
subst 9156 342 6747 9145 9158
= 1 2428
spec 6693 1 6694
spec 6670 1 9161
subst 9160 9155 1111 9162 9158
subst 9141 9155 9149 9159 9163
subst 9141 9149 9142 9154 9164
subst 9141 9142 9089 9148 9165
refl 9137
law 9167
subst 9140 1111 9089 9166 9168
spec 6667 1089 6673
subst 9088 9137 9090 9169 9170
subst 9088 9090 8844 9136 9171
refl 8996
law 9173
subst 9087 8994 8844 9172 9174
subst 9000 9001 8858 9085 9175
* 6664 386
+ 8997 6665
= 9177 9178
* 5989 8
* 5989 5
+ 9181 6953
= 9180 9182
all 9183
spec 74 1022 2711
spec 9184 1089 9185
spec 9179 377 9186
subst 8993 8996 8858 9176 9187
* 1022 8770
* 6664 8775
= 9190 6665
refl 9189
law 9192
subst 9191 8770 8823 8830 9193
= 8854 8776
refl 8771
law 9196
subst 9195 820 1022 6682 9197
subst 8989 9189 8990 9194 9198
subst 8989 8990 8858 9188 9199
refl 8774
law 9201
subst 8988 8771 8858 9200 9202
subst 8857 8922 8860 8986 9203
subst 8857 8860 8853 8921 9204
subst 8856 8774 8853 9205 9202
+ 7029 2104
+ 6747 2108
* 9207 9208
+ 2104 1017
+ 6845 1022
* 9210 9211
= 9212 1
+ 8844 8846
+ 9214 8851
+ 8862 8866
+ 9216 1
+ 8862 8882
= 9217 9218
spec 8917 8846 8918
spec 9219 8851 9220
* 7029 9208
* 2104 9208
+ 9222 9223
* 2104 9211
* 1017 9211
+ 9225 9226
= 9227 1
+ 9214 9223
+ 9216 9226
= 9230 9217
= 9226 1
* 2104 6747
* 2104 2108
+ 9233 9234
* 1017 6845
* 1017 1022
+ 9236 9237
= 9238 1
+ 8848 9234
+ 8867 9237
+ 8867 1
= 9241 9242
= 9237 1
* 127 2108
* 5 9245
* 17 7188
= 9247 70
= 7188 1
* 5 820
= 7191 70
refl 9250
law 9252
subst 9251 820 1022 6682 9253
* 2104 17
spec 6857 17 6863
* 163 17
= 7199 6747
refl 9257
law 9259
subst 9258 163 2104 6869 9260
= 1 7199
spec 6875 17 6876
subst 9262 9257 9245 9263 9260
subst 9249 9257 9255 9261 9264
subst 9249 9255 9250 9256 9265
subst 9249 9250 8849 9254 9266
refl 9246
law 9268
subst 9248 9245 8849 9267 9269
spec 6857 2108 6863
subst 9244 9246 8850 9270 9271
refl 9240
law 9273
subst 9243 9234 8850 9272 9274
+ 1 9237
= 9238 9276
= 9236 1
* 1 6577
* 5 9279
* 17 7221
= 9281 1
* 59 6577
* 69 6583
* 1 6583
= 9284 9285
refl 9283
law 9287
subst 9286 59 64 8978 9288
= 1 9284
spec 6861 1 6862
spec 84 6577 9291
subst 9290 9283 9280 9292 9288
subst 9282 9283 8931 9289 9293
subst 9282 8931 8848 8944 9294
* 127 6747
* 5 9296
* 17 7223
= 9298 70
= 7223 1
* 6747 127
spec 9152 127 9153
* 342 127
= 7228 6679
refl 9303
law 9305
subst 9304 342 6747 9145 9306
= 1 7228
spec 6670 127 9161
subst 9308 9303 9296 9309 9306
subst 9300 9303 9301 9307 9310
subst 9300 9301 9279 9302 9311
refl 9297
law 9313
subst 9299 9296 9279 9312 9314
spec 6857 6747 6863
subst 9278 9297 9280 9315 9316
subst 9278 9280 8848 9295 9317
refl 9235
law 9319
subst 9277 9233 8848 9318 9320
subst 9239 9240 8851 9275 9321
+ 6845 1
* 1017 9323
+ 9236 6855
= 9324 9325
* 6647 8
+ 7001 7054
= 9327 9328
all 9329
spec 74 2104 2711
spec 9330 6747 9331
spec 9326 2108 9332
subst 9232 9235 8851 9322 9333
refl 9229
law 9335
subst 9231 9223 8851 9334 9336
+ 1 9226
= 9227 9338
= 9225 1
* 7029 2108
+ 9122 9341
* 2104 6845
* 2104 1022
+ 9343 9344
= 9345 1
+ 8844 9341
+ 8862 9344
= 9348 8875
= 9344 1
* 17 2108
* 1 9351
* 127 1022
* 5 9353
= 9354 59
= 9353 1
* 2108 17
spec 9017 17 9018
* 69 17
* 820 127
= 9360 6747
refl 9359
law 9362
subst 9361 69 2108 9024 9363
= 1 9360
spec 9030 17 9031
subst 9365 9359 9351 9366 9363
subst 9356 9359 9357 9364 9367
subst 9356 9357 8845 9358 9368
refl 9352
law 9370
subst 9355 9351 8845 9369 9371
spec 9103 2108 9104
subst 9350 9352 8846 9372 9373
refl 9347
law 9375
subst 9349 9341 8846 9374 9376
+ 1 9344
= 9345 9378
= 9343 1
subst 9380 9095 8844 9121 9123
refl 9342
law 9382
subst 9379 9122 8844 9381 9383
subst 9346 9347 9214 9377 9384
* 2104 9323
+ 9343 9101
= 9386 9387
* 1017 8
* 1017 5
+ 9390 6855
= 9389 9391
all 9392
spec 74 7029 2711
spec 9393 6747 9394
spec 9388 2108 9395
subst 9340 9342 9214 9385 9396
refl 9224
law 9398
subst 9339 9222 9214 9397 9399
subst 9228 9229 9215 9337 9400
* 9210 1
+ 9101 6855
= 9402 9403
+ 1017 5
* 9405 1
+ 6855 59
= 9406 9407
all 9408
spec 80 7029 2711
spec 9409 2104 9410
spec 9404 9208 9411
subst 9213 9224 9215 9401 9412
subst 9213 9215 8853 9221 9413
* 9207 2586
* 9210 8767
= 9416 9402
= 8767 1
+ 2108 6747
+ 1022 1
+ 1 1022
= 9420 9421
spec 15 2108 2711
spec 9422 6747 9423
+ 2108 342
+ 1022 751
= 9426 9420
refl 9425
law 9428
subst 9427 342 6747 9145 9429
+ 1 751
= 8767 9431
refl 2586
law 9433
subst 9432 69 2108 9024 9434
subst 9418 9425 9419 9430 9435
subst 9418 9419 9208 9424 9436
refl 9415
law 9438
subst 9417 2586 9208 9437 9439
* 1 8767
= 8768 9441
= 1308 1
+ 2104 7029
+ 1017 1
+ 1 1017
= 9445 9446
spec 15 2104 2711
spec 9447 7029 9448
+ 2104 70
+ 1017 163
= 9451 9445
refl 9450
law 9453
subst 9452 70 7029 9109 9454
+ 1 163
= 1308 9456
refl 2585
law 9458
subst 9457 163 2104 6869 9459
subst 9443 9450 9444 9455 9460
subst 9443 9444 9207 9449 9461
refl 2587
law 9463
subst 9442 2585 9207 9462 9464
subst 8769 9415 9209 9440 9465
subst 8769 9209 8853 9414 9466
subst 8769 8853 8774 9206 9467
subst 8769 8774 0 8842 9468
intro 9469
intro 9470
gen 9471
gen 9472
gen 9473
gen 9474
mp 2594 8766 9475
intro 9476
imp 1160 623
= 150 1645
= 143 18
refl 17
law 9481
subst 624 17 0 2711 9482
+ 142 0
= 9484 25
refl 1
law 9486
subst 278 1 0 2711 9487
= 150 0
imp 925 310
imp 9490 89
+ 17 0
= 3705 9492
= 1 142
refl 127
law 9495
subst 9494 127 0 2711 9496
= 1645 3705
refl 5
law 9499
subst 523 5 0 2711 9500
refl 1645
law 9502
subst 9498 0 5 9501 9503
subst 9493 0 127 9497 9504
intro 9505
mp 9490 2711 4342
intro 9507
dne 9508
mp 309 9506 9509
intro 9510
mp 9490 2711 4374
intro 9512
dne 9513
mp 925 9511 9514
intro 9515
= 143 0
imp 9517 6587
spec 2573 127 2711
spec 9518 5 9519
mp 9489 9520 2711
mp 9491 9516 9521
intro 9522
= 148 1
subst 9524 1645 0 8797 2711
mp 9489 9523 9525
subst 9485 0 1 9488 9526
subst 9480 0 17 9483 9527
intro 9528
= 148 2
= 148 13
subst 9531 17 0 2711 2711
subst 9530 1 0 2711 9532
mp 9479 9529 9533
intro 9534
mp 310 2711 2711
mp 206 9535 9536
mp 2577 2711 9537
intro 9538
+ 127 0
= 9540 2
= 9484 13
= 9484 1
refl 2
law 9544
subst 9543 2 2 9545 2711
refl 9540
law 9547
subst 9543 9540 2 9546 9548
subst 9542 0 5 9501 9549
subst 9480 0 17 9483 9550
intro 9551
subst 1494 5 0 2711 9532
mp 9541 9552 9553
mp 2577 2711 9554
intro 9555
mp 310 9539 9556
intro 9557
dne 9558
intro 9559
imp 4624 1134
spec 1196 5 2711
spec 9561 1 9562
mp 99 9563 2711
mp 1194 9560 9564
intro 9565
mp 1160 2711 2711
mp 623 9566 9567
mp 2577 2711 9568
intro 9569
= 1217 9492
+ 1 127
= 9572 18
= 1257 25
= 1257 1
+ 5 0
= 9540 1
+ 0 17
= 9578 1
= 1 9492
add0 5
law 9581
refl 9576
law 9583
subst 9580 9576 5 9582 9584
spec 3 5 2711
subst 9579 5 9576 9585 9586
= 1 9578
refl 1217
law 9589
subst 9588 1217 9492 2711 9590
subst 9577 1217 9576 9587 9591
= 1 9540
add0 17
law 9594
refl 9492
law 9596
subst 9593 9492 17 9595 9597
spec 3 17 2711
subst 9575 17 9492 9598 9599
subst 9575 9492 9576 9592 9600
subst 9574 0 1 9488 9601
subst 9573 0 127 9497 9602
intro 9603
= 9578 128
= 42 150
subst 9606 127 0 2711 2711
subst 9605 1 0 2711 9607
mp 9571 9604 9608
intro 9609
mp 206 9610 9536
mp 2577 2711 9611
intro 9612
= 1645 25
= 1257 13
= 25 0
= 2 1217
= 1645 2
subst 9618 0 1 9488 9503
subst 9617 0 17 9483 9619
intro 9620
mp 4436 2711 4334
intro 9622
dne 9623
mp 206 9621 9624
intro 9625
mp 4436 2711 4358
intro 9627
dne 9628
mp 623 9626 9629
intro 9630
= 128 0
imp 925 207
imp 9633 89
imp 9632 9634
spec 2573 17 2711
spec 9635 1 9636
mp 9616 9637 2711
mp 4437 9631 9638
intro 9639
= 0 1
= 1 1645
subst 9642 1645 0 8797 9503
subst 9641 1645 25 2711 9643
refl 0
law 9645
subst 206 0 25 9644 9646
mp 9616 9640 9647
subst 9615 0 5 9501 9648
subst 9573 0 127 9497 9649
intro 9650
= 2 150
subst 9652 5 0 2711 9607
mp 9614 9651 9653
mp 2577 2711 9654
intro 9655
mp 310 9613 9656
intro 9657
dne 9658
intro 9659
mp 1194 9660 9564
mp 2577 2711 9661
intro 9662
mp 1160 9570 9663
intro 9664
dne 9665
intro 9666
imp 2142 4447
spec 1196 127 2711
spec 9668 17 9669
mp 1104 9670 2711
mp 9478 9667 9671
intro 9672
intro 9673
intro 9674
gen 9675
gen 9676
gen 9677
gen 9678
mp 2584 9477 9679
intro 9680
= 2 17
imp 9682 89
all 9683
imp 9684 89
imp 9616 89
all 9686
imp 9687 89
= 8 127
imp 9689 89
all 9690
imp 9691 89
imp 9692 888
imp 136 9693
spec 229 5 2711
spec 9694 0 9695
+ 9492 1
= 9697 0
imp 9698 89
all 9699
imp 9700 89
= 25 9492
imp 9702 89
all 9703
imp 9704 89
= 128 9540
imp 9706 89
all 9707
imp 9708 89
+ 9540 1
= 9710 5
imp 9711 89
all 9712
imp 9713 89
imp 9714 136
imp 9709 9715
= 143 17
imp 9717 89
all 9718
imp 9719 89
= 143 5
imp 9721 89
all 9722
imp 9723 89
imp 123 9724
imp 9720 9725
all 9726
spec 140 5 2711
spec 9727 9576 9728
spec 9716 0 9729
= 5 9576
imp 888 136
spec 125 5 2711
spec 9732 9576 9733
mp 9731 9734 9585
mp 9705 9730 9735
= 19 0
imp 9737 89
all 9738
imp 9739 89
= 9697 18
imp 9741 89
all 9742
imp 9743 89
= 9710 2576
imp 9745 89
all 9746
imp 9747 89
+ 2576 1
= 9749 5
imp 9750 89
all 9751
imp 9752 89
imp 9753 9714
imp 9748 9754
+ 9484 1
= 9756 17
imp 9757 89
all 9758
imp 9759 89
= 9756 5
imp 9761 89
all 9762
imp 9763 89
imp 123 9764
imp 9760 9765
all 9766
spec 140 9576 2711
spec 9767 8 9768
spec 9755 0 9769
= 25 17
imp 9771 89
all 9772
imp 9773 89
= 128 127
imp 9775 89
all 9776
imp 9777 89
= 9710 150
imp 9779 89
all 9780
imp 9781 89
imp 112 9782
imp 9778 9783
= 143 142
imp 9785 89
all 9786
imp 9787 89
+ 142 5
= 149 9789
imp 9790 89
all 9791
imp 9792 89
imp 123 9793
imp 9788 9794
all 9795
= 7602 127
imp 9797 89
all 9798
imp 9799 89
+ 1925 1
= 9801 150
imp 9802 89
all 9803
imp 9804 89
imp 123 9805
imp 9800 9806
all 9807
all 9808
spec 159 5 2711
spec 9809 5 9810
spec 9796 0 9811
spec 9784 1 9812
spec 107 5 2711
mp 9774 9813 9814
spec 112 1 2711
mp 112 9815 9816
mp 9744 9770 9817
= 18 1
imp 9819 9753
spec 125 8 2711
spec 9820 0 9821
mp 231 9822 2711
mp 9740 9818 9823
mp 9701 9736 9824
mp 9688 9696 9825
spec 112 5 2711
mp 9685 9826 9827
mp 309 2711 9828
spec 229 1 2711
spec 228 0 9830
+ 1217 1
= 9832 0
imp 9833 89
all 9834
imp 9835 89
= 8 1217
imp 9837 89
all 9838
imp 9839 89
= 25 9578
imp 9841 89
all 9842
imp 9843 89
+ 9578 1
= 9845 5
imp 9846 89
all 9847
imp 9848 89
imp 9849 123
imp 9844 9850
spec 140 1 2711
spec 139 2 9852
spec 9851 0 9853
= 1 2
spec 125 1 2711
spec 124 2 9856
= 1 1217
spec 3 1 2711
subst 9858 2 1 9859 9545
mp 9855 9857 9860
mp 9840 9854 9861
= 9832 18
imp 9863 89
all 9864
imp 9865 89
= 9845 2576
imp 9867 89
all 9868
imp 9869 89
imp 9753 9849
imp 9870 9871
+ 1257 1
= 9873 17
imp 9874 89
all 9875
imp 9876 89
= 9873 5
imp 9878 89
all 9879
imp 9880 89
imp 123 9881
imp 9877 9882
all 9883
spec 140 2 2711
spec 9884 8 9885
spec 9872 0 9886
= 2 127
imp 9888 89
all 9889
imp 9890 89
= 9845 150
imp 9892 89
all 9893
imp 9894 89
imp 123 9895
imp 9891 9896
= 2 142
imp 9898 89
all 9899
imp 9900 89
= 9845 9789
imp 9902 89
all 9903
imp 9904 89
imp 123 9905
imp 9901 9906
all 9907
all 9897
all 9909
spec 159 0 2711
spec 9910 5 9911
spec 9908 1 9912
spec 9897 1 9913
mp 9685 9914 9827
spec 107 1 2711
mp 107 9915 9916
mp 9866 9887 9917
mp 9740 9918 9823
mp 9836 9862 9919
mp 567 9831 9920
mp 112 9921 9816
mp 206 9829 9922
intro 9923
intro 9924
gen 9925
gen 9926
mp 2574 9681 9927
intro 9928
= 0 59
imp 9641 89
imp 254 9931
spec 204 0 2711
spec 9932 59 9933
= 246 163
imp 9935 89
all 9936
imp 9937 89
imp 254 9938
imp 629 9939
spec 261 5 2711
spec 9940 1 9941
= 0 5
imp 9943 89
imp 9931 254
imp 112 9945
spec 225 0 2711
spec 9946 5 9947
mp 9685 9948 9827
subst 206 0 5 2711 9646
mp 309 2711 9950
intro 9951
mp 9944 9949 9952
mp 250 9942 9953
spec 9946 1 9947
mp 112 9955 9816
subst 206 0 1 2711 9646
mp 206 2711 9957
intro 9958
mp 9931 9956 9959
mp 254 9954 9960
mp 258 9934 9961
mp 9930 9962 8792
intro 9963
dne 9964
mp 206 2711 9965
intro 9966
dne 4341
mp 206 2711 9968
intro 9969
mp 310 9967 9970
intro 9971
dne 9972
intro 9973
intro 9974
gen 9975
gen 9976
mp 1197 9929 9977
intro 9978
* 717 0
* 9980 0
+ 9981 1
= 9982 1241
imp 9983 89
all 9984
imp 9985 89
imp 1356 9986
* 1445 0
+ 9988 1
= 9989 2182
imp 9990 89
all 9991
imp 9992 89
imp 1356 9993
imp 9994 89
imp 9987 9995
imp 9996 89
imp 9997 89
imp 1784 9998
imp 9999 89
imp 10000 89
* 1451 717
+ 10002 1
= 10003 1928
imp 10004 89
all 10005
imp 10006 89
imp 1560 10007
+ 1676 1
= 10009 2127
imp 10010 89
all 10011
imp 10012 89
imp 984 10013
imp 10014 89
imp 10008 10015
imp 10016 89
imp 10017 89
imp 4417 10018
imp 10019 89
= 10003 1935
imp 10021 89
all 10022
imp 10023 89
imp 1560 10024
= 10009 9988
imp 10026 89
all 10027
imp 10028 89
imp 984 10029
imp 10030 89
imp 10025 10031
imp 10032 89
imp 10033 89
imp 4417 10034
imp 10035 89
= 9989 1935
imp 10037 89
all 10038
imp 10039 89
imp 1356 10040
* 1434 0
+ 10042 1
= 10043 10002
imp 10044 89
all 10045
imp 10046 89
imp 1356 10047
imp 10048 89
imp 10041 10049
imp 10050 89
imp 10051 89
imp 1784 10052
imp 10053 89
= 10043 1280
imp 10055 89
all 10056
imp 10057 89
imp 1356 10058
* 1428 0
+ 10060 1
= 10061 1928
imp 10062 89
all 10063
imp 10064 89
imp 1356 10065
imp 10066 89
imp 10059 10067
imp 10068 89
imp 10069 89
imp 1784 10070
imp 10071 89
all 10072
= 1359 1464
imp 10074 89
all 10075
imp 10076 89
imp 1356 10077
= 1393 2437
imp 10079 89
all 10080
imp 10081 89
imp 1356 10082
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 1784 10087
imp 10088 89
all 10089
all 10090
spec 2451 717 2711
spec 10091 142 10092
spec 10073 127 10093
spec 10054 5 10094
mp 10000 2711 10095
intro 10096
dne 10097
subst 10036 0 1 9488 10098
subst 10020 0 17 9483 10099
intro 10100
= 9989 1676
imp 10102 89
all 10103
imp 10104 89
imp 1356 10105
= 1936 10002
imp 10107 89
all 10108
imp 10109 89
imp 207 10110
imp 10111 89
imp 10106 10112
imp 10113 89
imp 10114 89
imp 1530 10115
imp 10116 89
imp 10117 89
= 2128 1676
imp 10119 89
all 10120
imp 10121 89
imp 207 10122
+ 1928 1
= 10124 10002
imp 10125 89
all 10126
imp 10127 89
imp 310 10128
imp 10129 89
imp 10123 10130
imp 10131 89
imp 10132 89
imp 1198 10133
imp 10134 89
imp 10135 89
subst 10136 17 0 2711 2711
subst 10118 1 0 2711 10137
mp 10001 10101 10138
intro 10139
mp 206 10140 9536
mp 2562 2711 10141
intro 10142
= 9982 9988
imp 10144 89
all 10145
imp 10146 89
imp 1356 10147
imp 10148 2489
imp 10149 89
imp 10150 89
imp 1530 10151
imp 10152 89
imp 10153 89
= 1936 9988
imp 10155 89
all 10156
imp 10157 89
imp 207 10158
imp 10159 89
imp 10008 10160
imp 10161 89
imp 10162 89
imp 4447 10163
imp 10164 89
imp 1160 1348
= 9989 9981
imp 10167 89
all 10168
imp 10169 89
imp 1356 10170
imp 10171 89
imp 2551 10172
imp 10173 89
imp 10174 89
imp 10166 10175
imp 10176 89
imp 10177 2550
imp 2550 10177
imp 10179 89
imp 10178 10180
imp 1560 1348
= 10043 9988
imp 10183 89
all 10184
imp 10185 89
imp 1356 10186
imp 10187 89
imp 10025 10188
imp 10189 89
imp 10190 89
imp 10182 10191
imp 10192 89
imp 10193 10024
imp 10024 10193
imp 10195 89
imp 10194 10196
imp 10197 89
= 10124 1280
imp 10199 89
all 10200
imp 10201 89
imp 310 10202
= 10061 10042
imp 10204 89
all 10205
imp 10206 89
imp 1356 10207
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
imp 1349 10212
imp 10213 89
imp 10214 10202
imp 10202 10214
imp 10216 89
imp 10215 10217
imp 10218 89
all 10219
= 2453 1464
imp 10221 89
all 10222
imp 10223 89
imp 310 10224
= 1393 1358
imp 10226 89
all 10227
imp 10228 89
imp 1356 10229
imp 10230 89
imp 10225 10231
imp 10232 89
imp 10233 89
imp 1349 10234
imp 10235 89
imp 10236 10224
imp 10224 10236
imp 10238 89
imp 10237 10239
imp 10240 89
all 10241
all 10242
spec 2477 717 2711
spec 10243 142 10244
spec 10220 127 10245
spec 10198 1 10246
mp 10179 2711 2711
intro 10248
intro 10249
mp 10181 10247 10250
intro 10251
dne 10252
imp 2487 89
= 10124 5
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
= 8 1928
imp 10260 89
all 10261
imp 10262 89
imp 10259 10263
* 872 127
* 720 1
spec 221 10266 2711
spec 10264 10265 10267
imp 10153 2487
imp 2487 10153
imp 10270 89
imp 10269 10271
= 9989 10042
imp 10273 89
all 10274
imp 10275 89
imp 1356 10276
imp 10277 10112
imp 10278 89
imp 10279 89
imp 1530 10280
imp 10281 89
imp 10282 10110
imp 10110 10282
imp 10284 89
imp 10283 10285
imp 10286 89
= 10043 10060
imp 10288 89
all 10289
imp 10290 89
imp 1356 10291
= 1281 1928
imp 10293 89
all 10294
imp 10295 89
imp 207 10296
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 1530 10301
imp 10302 89
imp 10303 10296
imp 10296 10303
imp 10305 89
imp 10304 10306
imp 10307 89
all 10308
= 1359 1392
imp 10310 89
all 10311
imp 10312 89
imp 1356 10313
= 1465 2437
imp 10315 89
all 10316
imp 10317 89
imp 207 10318
imp 10319 89
imp 10314 10320
imp 10321 89
imp 10322 89
imp 1530 10323
imp 10324 89
imp 10325 10318
imp 10318 10325
imp 10327 89
imp 10326 10328
imp 10329 89
all 10330
all 10331
spec 2537 717 2711
spec 10332 142 10333
spec 10309 127 10334
spec 10287 1 10335
mp 10270 2711 2711
intro 10337
intro 10338
mp 10272 10336 10339
intro 10340
dne 10341
mp 2487 10342 2711
mp 10153 2711 10343
intro 10344
mp 10254 10268 10345
mp 2550 10253 10346
subst 10165 0 5 9501 10347
subst 10020 0 17 9483 10348
intro 10349
imp 1356 309
imp 10041 10130
imp 10352 89
imp 10353 89
imp 10351 10354
imp 10355 89
imp 10356 89
subst 10357 5 0 2711 10137
mp 10154 10350 10358
mp 2562 2711 10359
intro 10360
mp 310 10143 10361
intro 10362
dne 10363
intro 10364
mp 1194 10365 9564
intro 10366
mp 623 10367 9567
mp 2562 2711 10368
intro 10369
imp 984 1348
imp 2483 10172
imp 10372 89
imp 10373 89
imp 10371 10374
imp 10375 89
imp 10376 89
= 2128 1928
imp 10378 89
all 10379
imp 10380 89
imp 207 10381
= 10009 1232
imp 10383 89
all 10384
imp 10385 89
imp 984 10386
imp 10387 89
imp 10382 10388
imp 10389 89
imp 10390 89
imp 2495 10391
imp 10392 89
imp 1356 623
imp 10041 10388
imp 10395 89
imp 10396 89
imp 10394 10397
imp 10398 89
= 1233 1935
imp 10400 89
all 10401
imp 10402 89
imp 1160 10403
imp 10404 10188
imp 10405 89
imp 10406 89
imp 10166 10407
imp 10408 89
imp 10409 89
= 1936 1232
imp 10411 89
all 10412
imp 10413 89
imp 207 10414
imp 10415 89
imp 10277 10416
imp 10417 89
imp 10418 89
imp 1530 10419
imp 10420 89
imp 10410 10421
imp 10214 89
imp 10423 10303
all 10424
imp 10236 89
imp 10426 10325
all 10427
all 10428
spec 2543 717 2711
spec 10429 142 10430
spec 10425 17 10431
spec 10422 5 10432
mp 10377 10433 2711
subst 10399 0 1 9488 10434
subst 10393 0 127 9497 10435
intro 10436
= 1233 1676
imp 10438 89
all 10439
imp 10440 89
imp 1160 10441
imp 10442 10160
imp 10443 89
imp 10444 89
imp 4397 10445
imp 10446 89
imp 10447 89
= 10124 2127
imp 10449 89
all 10450
imp 10451 89
imp 310 10452
imp 10453 89
imp 10442 10454
imp 10455 89
imp 10456 89
imp 1161 10457
imp 10458 89
imp 10459 89
subst 10460 127 0 2711 2711
subst 10448 1 0 2711 10461
mp 10377 10437 10462
intro 10463
mp 206 10464 9536
mp 2562 2711 10465
intro 10466
= 1731 9988
imp 10468 89
all 10469
imp 10470 89
imp 984 10471
= 2128 9981
imp 10473 89
all 10474
imp 10475 89
imp 207 10476
imp 10477 89
imp 10472 10478
imp 10479 89
imp 10480 89
imp 1134 10481
imp 10482 89
imp 10483 89
= 9989 1928
imp 10485 89
all 10486
imp 10487 89
imp 1356 10488
imp 10489 10416
imp 10490 89
imp 10491 89
imp 1530 10492
imp 10493 89
= 10043 1232
imp 10495 89
all 10496
imp 10497 89
imp 1356 10498
imp 10499 89
imp 10041 10500
imp 10501 89
imp 10502 89
imp 1784 10503
imp 10504 89
spec 10073 17 10093
spec 10505 1 10506
subst 10494 0 5 9501 10507
subst 10393 0 127 9497 10508
intro 10509
= 10124 9988
imp 10511 89
all 10512
imp 10513 89
imp 310 10514
imp 10515 89
imp 10404 10516
imp 10517 89
imp 10518 89
imp 1161 10519
imp 10520 89
imp 10521 89
subst 10522 5 0 2711 10461
mp 10484 10510 10523
mp 2562 2711 10524
intro 10525
mp 310 10467 10526
intro 10527
dne 10528
intro 10529
mp 1194 10530 9564
mp 2562 2711 10531
intro 10532
mp 1160 10370 10533
intro 10534
dne 10535
intro 10536
mp 9478 10537 9671
intro 10538
intro 10539
intro 10540
gen 10541
gen 10542
gen 10543
gen 10544
gen 10545
gen 10546
mp 2571 9979 10547
intro 10548
= 2436 9981
imp 10550 89
all 10551
imp 10552 89
imp 1356 10553
= 1146 10265
imp 10555 89
all 10556
imp 10557 89
imp 207 10558
imp 10559 89
imp 10554 10560
imp 10561 89
imp 10562 89
imp 1530 10563
imp 10564 89
imp 10565 10558
imp 10558 10565
imp 10567 89
imp 10566 10568
imp 10569 89
= 2128 1139
imp 10571 89
all 10572
imp 10573 89
imp 207 10574
imp 10575 89
imp 10148 10576
imp 10577 89
imp 10578 89
imp 1530 10579
imp 10580 89
imp 10581 10574
imp 10574 10581
imp 10583 89
imp 10582 10584
imp 10585 89
all 10586
= 1359 10042
imp 10588 89
all 10589
imp 10590 89
imp 1356 10591
= 1936 2437
imp 10593 89
all 10594
imp 10595 89
imp 207 10596
imp 10597 89
imp 10592 10598
imp 10599 89
imp 10600 89
imp 1530 10601
imp 10602 89
imp 10603 10596
imp 10596 10603
imp 10605 89
imp 10604 10606
imp 10607 89
all 10608
all 10609
spec 2537 127 2711
spec 10610 17 10611
spec 10587 5 10612
spec 10570 1 10613
mp 2531 2711 2711
intro 10615
intro 10616
mp 2533 10614 10617
intro 10618
dne 10619
imp 2457 89
+ 10265 1
= 10622 5
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
= 8 10265
imp 10628 89
all 10629
imp 10630 89
imp 10627 10631
* 69 5
spec 221 10633 2711
spec 10632 9155 10634
= 10622 1145
imp 10636 89
all 10637
imp 10638 89
imp 984 10639
= 9982 2435
imp 10641 89
all 10642
imp 10643 89
imp 1356 10644
imp 10645 89
imp 10640 10646
imp 10647 89
imp 10648 89
imp 10371 10649
imp 10650 89
imp 10651 10639
imp 10639 10651
imp 10653 89
imp 10652 10654
imp 10655 89
= 1168 2127
imp 10657 89
all 10658
imp 10659 89
imp 310 10660
imp 10661 10172
imp 10662 89
imp 10663 89
imp 1349 10664
imp 10665 89
imp 10666 10660
imp 10660 10666
imp 10668 89
imp 10667 10669
imp 10670 89
all 10671
= 2453 1935
imp 10673 89
all 10674
imp 10675 89
imp 310 10676
= 10043 1358
imp 10678 89
all 10679
imp 10680 89
imp 1356 10681
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10685 89
imp 1349 10686
imp 10687 89
imp 10688 10676
imp 10676 10688
imp 10690 89
imp 10689 10691
imp 10692 89
all 10693
all 10694
spec 2477 127 2711
spec 10695 17 10696
spec 10672 5 10697
spec 10656 1 10698
mp 2471 2711 2711
intro 10700
intro 10701
mp 2473 10699 10702
intro 10703
dne 10704
mp 2457 10705 2711
mp 2469 2711 10706
intro 10707
mp 10621 10635 10708
mp 2522 10620 10709
intro 10710
gen 10711
gen 10712
gen 10713
gen 10714
mp 2544 10549 10715
intro 10716
imp 207 1348
imp 2517 89
imp 2523 10719
imp 10720 89
imp 10721 89
imp 10718 10722
imp 10723 89
imp 10724 2522
imp 2522 10724
imp 10726 89
imp 10725 10727
= 1168 2428
imp 10729 89
all 10730
imp 10731 89
imp 310 10732
imp 10554 89
imp 10733 10734
imp 10735 89
imp 10736 89
imp 1349 10737
imp 10738 89
imp 10739 10732
imp 10732 10739
imp 10741 89
imp 10740 10742
imp 10743 89
imp 310 1246
imp 10148 89
imp 10745 10746
imp 10747 89
imp 10748 89
imp 1349 10749
imp 10750 89
imp 10751 1246
imp 1246 10751
imp 10753 89
imp 10752 10754
imp 10755 89
all 10756
= 2453 2127
imp 10758 89
all 10759
imp 10760 89
imp 310 10761
= 9989 1358
imp 10763 89
all 10764
imp 10765 89
imp 1356 10766
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 89
imp 1349 10771
imp 10772 89
imp 10773 10761
imp 10761 10773
imp 10775 89
imp 10774 10776
imp 10777 89
all 10778
all 10779
spec 2477 17 2711
spec 10780 127 10781
spec 10757 1 10782
spec 10744 5 10783
mp 10725 2711 2711
intro 10785
intro 10786
mp 10728 10784 10787
intro 10788
dne 10789
imp 2529 10724
imp 10724 2529
imp 10792 89
imp 10791 10793
imp 10559 10734
imp 10795 89
imp 10796 89
imp 10718 10797
imp 10798 89
imp 10565 10799
imp 10799 10565
imp 10801 89
imp 10800 10802
imp 10803 89
imp 9987 2489
imp 10805 89
imp 10806 89
imp 1530 10807
imp 10808 89
imp 9987 89
imp 2488 10810
imp 10811 89
imp 10812 89
imp 10718 10813
imp 10814 89
imp 10809 10815
imp 10815 10809
imp 10817 89
imp 10816 10818
imp 10819 89
all 10820
* 2603 127
+ 10822 1
= 10823 1928
imp 10824 89
all 10825
imp 10826 89
imp 984 10827
imp 10828 10112
imp 10829 89
imp 10830 89
imp 1134 10831
imp 10832 89
imp 10828 89
imp 10111 10834
imp 10835 89
imp 10836 89
imp 2495 10837
imp 10838 89
imp 10833 10839
imp 10839 10833
imp 10841 89
imp 10840 10842
imp 10843 89
all 10844
all 10845
= 10009 1273
imp 10847 89
all 10848
imp 10849 89
imp 984 10850
* 1449 142
= 1281 10852
imp 10853 89
all 10854
imp 10855 89
imp 207 10856
imp 10857 89
imp 10851 10858
imp 10859 89
imp 10860 89
imp 1134 10861
imp 10862 89
imp 10851 89
imp 10857 10864
imp 10865 89
imp 10866 89
imp 2495 10867
imp 10868 89
imp 10863 10869
imp 10869 10863
imp 10871 89
imp 10870 10872
imp 10873 89
all 10874
all 10875
all 10876
= 1731 1457
imp 10878 89
all 10879
imp 10880 89
imp 984 10881
= 1465 2182
imp 10883 89
all 10884
imp 10885 89
imp 207 10886
imp 10887 89
imp 10882 10888
imp 10889 89
imp 10890 89
imp 1134 10891
imp 10892 89
imp 10882 89
imp 10887 10894
imp 10895 89
imp 10896 89
imp 2495 10897
imp 10898 89
imp 10893 10899
imp 10899 10893
imp 10901 89
imp 10900 10902
imp 10903 89
all 10904
all 10905
all 10906
all 10907
spec 2511 127 2711
spec 10908 17 10909
spec 10877 5 10910
spec 10846 0 10911
spec 10821 0 10912
spec 10804 1 10913
mp 10791 2711 2711
intro 10915
intro 10916
mp 10794 10914 10917
intro 10918
dne 10919
mp 2529 10920 2711
mp 10724 10790 10921
intro 10922
mp 2530 2711 10923
mp 10792 2711 2711
intro 10925
intro 10926
mp 10794 10914 10927
intro 10928
dne 10929
mp 10726 2711 2711
intro 10931
intro 10932
mp 10728 10784 10933
intro 10934
dne 10935
mp 2522 10936 2711
mp 10724 10930 10937
intro 10938
mp 2531 10924 10939
intro 10940
gen 10941
gen 10942
gen 10943
gen 10944
mp 2538 10717 10945
intro 10946
mp 984 2711 2711
mp 206 2711 10948
intro 10949
dne 10950
intro 10951
mp 2495 2711 10952
mp 2488 2711 2711
mp 2483 10954 2711
intro 10955
mp 2498 10953 10956
intro 10957
intro 10958
intro 10954
intro 10960
mp 2490 2711 10961
intro 10962
dne 10963
mp 2488 10959 10964
intro 10965
mp 2483 2711 2711
intro 10967
intro 10968
mp 2490 2711 10969
intro 10970
dne 10971
mp 2483 10966 10972
intro 10973
mp 2491 2711 2711
intro 10975
intro 10976
mp 2493 2711 10977
intro 10978
dne 10979
mp 2491 10974 10980
intro 10981
mp 1134 2711 2711
intro 10983
intro 10984
mp 2493 2711 10985
intro 10986
dne 10987
mp 1134 10982 10988
intro 10989
mp 2494 10990 2711
intro 10991
mp 2502 2711 10992
mp 207 2711 2711
mp 623 2711 10994
intro 10995
dne 10996
intro 10997
mp 1134 2711 10998
mp 2488 10967 2711
intro 11000
mp 2491 10999 11001
intro 11002
intro 11003
mp 2497 2711 10969
intro 11005
dne 11006
mp 2483 11004 11007
intro 11008
mp 2497 2711 10961
intro 11010
dne 11011
mp 2488 11009 11012
intro 11013
mp 2498 2711 2711
intro 11015
intro 11016
mp 2500 2711 11017
intro 11018
dne 11019
mp 2498 11014 11020
intro 11021
mp 2495 2711 2711
intro 11023
intro 11024
mp 2500 2711 11025
intro 11026
dne 11027
mp 2495 11022 11028
intro 11029
mp 2501 11030 2711
intro 11031
mp 2503 10993 11032
intro 11033
gen 11034
gen 11035
gen 11036
gen 11037
gen 11038
gen 11039
mp 2512 10947 11040
intro 11041
mp 2457 2711 9536
intro 11043
= 2518 1139
imp 11045 89
all 11046
imp 11047 89
= 8 1139
imp 11049 89
all 11050
imp 11051 89
* 17 0
* 11053 0
= 1 1358
= 1358 1
mul0 0
law 11057
* 1 0
= 1358 11059
mul0 17
law 11061
refl 11054
law 11063
subst 11060 11053 0 11062 11064
subst 11056 356 0 11058 11065
subst 11055 11054 0 11066 11064
spec 112 9155 2711
subst 11052 0 11054 11067 11068
subst 11048 0 5 9501 11069
mp 2457 2711 11070
intro 11071
mp 310 11044 11072
intro 11073
dne 11074
intro 11075
mp 2463 2711 2711
intro 11077
intro 11078
mp 2465 2711 11079
intro 11080
dne 11081
mp 2463 11076 11082
intro 11083
mp 2458 2711 2711
intro 11085
intro 11086
mp 2465 2711 11087
intro 11088
dne 11089
mp 2458 11084 11090
intro 11091
mp 2466 2711 2711
intro 11093
intro 11094
mp 2468 2711 11095
intro 11096
dne 11097
mp 2466 11092 11098
intro 11099
mp 1349 2711 2711
intro 11101
intro 11102
mp 2468 2711 11103
intro 11104
dne 11105
mp 1349 11100 11106
intro 11107
mp 2469 11108 2711
intro 11109
mp 2470 2711 11110
intro 9646
mp 1349 2711 11112
intro 2711
mp 2458 2711 11114
mp 1348 2711 9646
intro 11116
dne 11117
intro 11118
mp 2463 11115 11119
intro 11120
mp 2466 11113 11121
intro 11122
intro 11123
mp 2471 11111 11124
intro 11125
gen 11126
gen 11127
gen 11128
gen 11129
mp 2478 11042 11130
intro 11131
mp 1784 2711 11119
mp 2433 2711 11119
mp 2442 11134 11119
intro 11135
mp 2445 11133 11136
intro 11137
gen 11138
gen 11139
gen 11140
gen 11141
mp 2452 11132 11142
intro 11143
mp 1197 11144 9977
intro 11145
= 2955 0
= 1427 0
= 9980 0
imp 1984 1348
* 1990 0
* 11151 0
+ 11152 1
= 11153 1361
imp 11154 89
all 11155
imp 11156 89
imp 1356 11157
imp 11158 89
imp 1997 11159
imp 11160 89
imp 11161 89
imp 11150 11162
imp 11163 89
imp 1817 1348
imp 2024 11159
imp 11166 89
imp 11167 89
imp 11165 11168
imp 11169 89
+ 356 2373
+ 2375 356
* 11172 717
* 2002 0
+ 2378 11174
* 11175 0
+ 11173 11176
+ 11171 11177
+ 11178 17
+ 2233 1427
* 11175 717
* 11172 0
+ 11181 11182
+ 11180 11183
+ 11184 127
= 11179 11185
+ 1435 2233
+ 1391 1427
+ 11187 11188
+ 11189 1
+ 2398 356
+ 356 2240
+ 11191 11192
+ 11193 5
= 11190 11194
imp 4173 1348
imp 4589 2793
imp 11197 89
imp 11198 89
imp 11196 11199
imp 11200 89
imp 4608 2793
imp 11202 89
imp 11203 89
imp 1379 11204
imp 11205 89
+ 356 2372
+ 1991 356
* 11208 998
+ 2955 11151
* 11210 0
+ 11209 11211
+ 11207 11212
+ 11213 127
* 1973 0
+ 11215 2239
* 11210 998
* 11208 0
+ 11217 11218
+ 11216 11219
+ 11220 142
= 11214 11221
+ 1427 11215
+ 2233 2239
+ 11223 11224
+ 11225 1
+ 2207 356
+ 356 2385
+ 11227 11228
+ 11229 17
= 11226 11230
imp 11231 4416
imp 11222 11232
imp 4624 11233
imp 4623 11234
imp 11206 11235
imp 11201 11236
imp 4637 1348
= 2813 1361
imp 11239 89
all 11240
imp 11241 89
imp 1356 11242
imp 11243 89
imp 4645 11244
imp 11245 89
imp 11246 89
imp 11238 11247
imp 11248 89
imp 1998 1348
imp 4669 11244
imp 11251 89
imp 11252 89
imp 11250 11253
imp 11254 89
+ 356 2379
+ 3005 356
* 11257 1265
+ 3008 2785
* 11259 0
+ 11258 11260
+ 11256 11261
+ 11262 142
+ 11174 2232
* 11259 1265
* 11257 0
+ 11265 11266
+ 11264 11267
+ 11268 717
= 11263 11269
+ 2239 11174
+ 11215 2232
+ 11271 11272
+ 11273 1
+ 2961 356
+ 356 2960
+ 11275 11276
+ 11277 5
= 11274 11278
imp 11279 4465
imp 11270 11280
imp 99 11281
imp 1982 11282
imp 11255 11283
imp 11249 11284
all 11285
imp 4717 1348
= 2836 1361
imp 11288 89
all 11289
imp 11290 89
imp 1356 11291
imp 11292 89
imp 4725 11293
imp 11294 89
imp 11295 89
imp 11287 11296
imp 11297 89
imp 4181 1348
imp 4749 11293
imp 11300 89
imp 11301 89
imp 11299 11302
imp 11303 89
+ 356 1999
+ 3056 356
* 11306 1261
+ 3059 2811
* 11308 0
+ 11307 11309
+ 11305 11310
+ 11311 17
+ 11151 2378
* 11308 1261
* 11306 0
+ 11314 11315
+ 11313 11316
+ 11317 998
= 11312 11318
+ 2232 11151
+ 11174 2378
+ 11320 11321
+ 11322 1
+ 3014 356
+ 356 2375
+ 11324 11325
+ 11326 5
= 11323 11327
imp 11328 4510
imp 11319 11329
imp 99 11330
imp 4764 11331
imp 11304 11332
imp 11298 11333
all 11334
all 11335
imp 4802 1348
* 3102 0
* 11338 0
+ 11339 1
= 11340 1361
imp 11341 89
all 11342
imp 11343 89
imp 1356 11344
imp 11345 89
imp 4810 11346
imp 11347 89
imp 11348 89
imp 11337 11349
imp 11350 89
imp 4833 11346
imp 11352 89
imp 11353 89
imp 11150 11354
imp 11355 89
+ 356 3009
+ 3110 356
* 11358 1383
+ 3113 2834
* 11360 0
+ 11359 11361
+ 11357 11362
+ 11363 17
+ 2785 2955
* 11360 1383
* 11358 0
+ 11366 11367
+ 11365 11368
+ 11369 127
= 11364 11370
+ 2378 2785
+ 11151 2955
+ 11372 11373
+ 11374 1
+ 4771 356
+ 356 1991
+ 11376 11377
+ 11378 5
= 11375 11379
imp 11380 4554
imp 11371 11381
imp 99 11382
imp 1104 11383
imp 11356 11384
imp 11351 11385
all 11386
all 11387
all 11388
imp 4888 1348
* 3154 0
* 11391 0
+ 11392 1
= 11393 1361
imp 11394 89
all 11395
imp 11396 89
imp 1356 11397
imp 11398 89
imp 4897 11399
imp 11400 89
imp 11401 89
imp 11390 11402
imp 11403 89
= 4175 4922
imp 11405 89
all 11406
imp 11407 89
imp 4173 11408
imp 11409 11399
imp 11410 89
imp 11411 89
imp 11196 11412
imp 11413 89
+ 356 3060
+ 3164 356
* 11416 142
+ 3167 11338
* 11418 0
+ 11417 11419
+ 11415 11420
+ 11421 17
+ 2811 3008
* 11418 142
* 11416 0
+ 11424 11425
+ 11423 11426
+ 11427 127
= 11422 11428
+ 1443 2811
+ 2785 3008
+ 11430 11431
+ 11432 1
+ 4952 356
+ 356 3005
+ 11434 11435
+ 11436 5
= 11433 11437
imp 11438 4982
imp 11429 11439
imp 99 11440
imp 1104 11441
imp 11414 11442
imp 11404 11443
all 11444
all 11445
all 11446
all 11447
imp 4998 1348
* 3208 0
* 11450 0
+ 11451 1
= 11452 1361
imp 11453 89
all 11454
imp 11455 89
imp 1356 11456
imp 11457 89
imp 5007 11458
imp 11459 89
imp 11460 89
imp 11449 11461
imp 11462 89
= 1410 5032
imp 11464 89
all 11465
imp 11466 89
imp 1406 11467
imp 11468 11458
imp 11469 89
imp 11470 89
imp 1407 11471
imp 11472 89
+ 356 5068
+ 4891 356
* 11475 142
+ 5048 11391
* 11477 0
+ 11476 11478
+ 11474 11479
+ 11480 17
+ 2834 1435
* 11477 142
* 11475 0
+ 11483 11484
+ 11482 11485
+ 11486 127
= 11481 11487
+ 1443 2834
+ 2811 1435
+ 11489 11490
+ 11491 1
+ 4958 356
+ 356 6474
+ 11493 11494
+ 11495 5
= 11492 11496
imp 11497 5094
imp 11488 11498
imp 99 11499
imp 1104 11500
imp 11473 11501
imp 11463 11502
all 11503
all 11504
all 11505
all 11506
all 11507
imp 5114 1348
* 5396 1265
= 5116 11510
imp 11511 89
all 11512
imp 11513 89
imp 5114 11514
* 3256 0
* 11516 0
+ 11517 1
= 11518 1361
imp 11519 89
all 11520
imp 11521 89
imp 1356 11522
imp 11523 89
imp 11515 11524
imp 11525 89
imp 11526 89
imp 11509 11527
imp 11528 89
= 1410 5147
imp 11530 89
all 11531
imp 11532 89
imp 1406 11533
imp 11534 11524
imp 11535 89
imp 11536 89
imp 1407 11537
imp 11538 89
+ 356 5062
+ 5025 356
* 11541 142
+ 1427 11450
* 11543 0
+ 11542 11544
+ 11540 11545
+ 11546 17
+ 11338 1435
* 11543 142
* 11541 0
+ 11549 11550
+ 11548 11551
+ 11552 127
= 11547 11553
+ 1443 11338
+ 11555 1446
+ 11556 1
+ 3168 356
+ 11558 1452
+ 11559 5
= 11557 11560
imp 11561 5209
imp 11554 11562
imp 99 11563
imp 1104 11564
imp 11539 11565
imp 11529 11566
all 11567
all 11568
all 11569
all 11570
all 11571
all 11572
* 5513 1265
= 1382 11574
imp 11575 89
all 11576
imp 11577 89
imp 1378 11578
* 3305 0
* 11580 0
+ 11581 1
= 11582 1361
imp 11583 89
all 11584
imp 11585 89
imp 1356 11586
imp 11587 89
imp 11579 11588
imp 11589 89
imp 11590 89
imp 1379 11591
imp 11592 89
= 1410 5263
imp 11594 89
all 11595
imp 11596 89
imp 1406 11597
imp 11598 11588
imp 11599 89
imp 11600 89
imp 1407 11601
imp 11602 89
+ 5140 356
* 11604 142
+ 1427 11516
* 11606 0
+ 11605 11607
+ 1424 11608
+ 11609 17
* 11606 142
* 11604 0
+ 11611 11612
+ 1436 11613
+ 11614 127
= 11610 11615
imp 1455 5325
imp 11616 11617
imp 99 11618
imp 1104 11619
imp 11603 11620
imp 11593 11621
all 11622
all 11623
all 11624
all 11625
all 11626
all 11627
all 11628
spec 1490 2002 2711
spec 11629 1974 11630
spec 11573 1383 11631
spec 11508 998 11632
spec 11448 717 11633
spec 11389 127 11634
spec 11336 17 11635
spec 11286 5 11636
spec 11237 1 11637
mp 11164 11638 2711
mp 11170 11639 2711
mp 1104 11640 2711
mp 99 11641 2711
mp 11186 11642 2711
mp 11195 11643 2711
intro 11644
+ 1427 2969
+ 11646 11224
+ 11647 5
+ 2207 48
+ 11649 11228
+ 11650 17
= 11648 11651
+ 1427 2214
+ 3492 2239
+ 11653 11654
+ 11655 5
+ 2207 1435
+ 48 2385
+ 11657 11658
+ 11659 17
= 11656 11660
+ 2229 8004
+ 11653 11662
+ 11663 5
+ 6101 2385
+ 11657 11665
+ 11666 17
= 11664 11667
+ 3638 2214
+ 11669 2971
+ 11670 5
+ 2207 3544
+ 11672 2975
+ 11673 17
= 11671 11674
subst 11675 1973 0 2711 2711
subst 11668 1261 0 2711 11676
subst 11661 1265 0 2711 11677
subst 11652 142 0 2711 11678
mp 11195 11645 11679
intro 11680
* 11210 1
+ 11209 11682
+ 11207 11683
+ 11684 127
* 11208 1
+ 11217 11686
+ 11216 11687
+ 11688 142
= 11685 11689
+ 48 2372
* 11210 717
+ 11209 11692
+ 11691 11693
+ 11694 127
+ 2969 2239
* 11208 717
+ 11217 11697
+ 11696 11698
+ 11699 142
= 11695 11700
+ 1991 48
* 11702 998
+ 2955 3026
* 11704 717
+ 11703 11705
+ 6321 11706
+ 11707 127
* 11704 998
* 11702 717
+ 11709 11710
+ 6319 11711
+ 11712 142
= 11708 11713
+ 6101 2372
+ 11715 3350
+ 11716 127
+ 2960 8004
+ 11718 3358
+ 11719 142
= 11717 11720
subst 11721 1973 0 2711 2711
subst 11714 1261 0 2711 11722
subst 11701 1265 0 2711 11723
subst 11690 142 0 2711 11724
mp 11186 11681 11725
intro 11726
imp 1378 206
imp 4608 2770
imp 11729 89
imp 11730 89
imp 11728 11731
imp 11732 89
= 4609 2714
imp 11734 89
all 11735
imp 11736 89
imp 1406 11737
imp 11738 89
imp 4608 11739
imp 11740 89
imp 11741 89
imp 2693 11742
imp 11743 89
subst 4622 1973 0 2711 2711
subst 4622 1261 0 2711 11745
subst 11744 1265 0 2711 11746
subst 11733 142 0 2711 11747
mp 11170 11727 11748
intro 11749
imp 4173 206
imp 4589 2770
imp 11752 89
imp 11753 89
imp 11751 11754
imp 11755 89
= 4590 2714
imp 11757 89
all 11758
imp 11759 89
imp 4181 11760
imp 11761 89
imp 4589 11762
imp 11763 89
imp 11764 89
imp 4174 11765
imp 11766 89
subst 11767 1973 0 2711 2711
subst 11756 1261 0 2711 11768
subst 11201 1265 0 2711 11769
subst 11201 142 0 2711 11770
mp 11164 11750 11771
intro 11772
subst 4584 1973 0 2711 2711
subst 4584 1261 0 2711 11774
subst 4584 1265 0 2711 11775
subst 2951 142 0 2711 11776
mp 11149 11773 11777
intro 11778
= 2239 0
= 8004 0
subst 2950 1973 0 2711 2711
subst 2950 1261 0 2711 11782
subst 11781 1265 0 2711 11783
subst 11780 142 0 2711 11784
mp 11148 11779 11785
intro 11786
= 3492 0
subst 2949 1973 0 2711 2711
subst 11788 1261 0 2711 11789
subst 7892 1265 0 2711 11790
subst 7892 142 0 2711 11791
mp 7885 11787 11792
intro 11793
= 3008 0
= 3687 0
subst 11796 1973 0 2711 2711
subst 11795 1261 0 2711 11797
subst 11795 1265 0 2711 11798
subst 11795 142 0 2711 11799
mp 11147 11794 11800
intro 11801
= 6100 0
imp 207 1985
imp 11803 11804
spec 1200 1265 2711
spec 11805 998 11806
mp 1980 11807 2711
mp 1817 11808 2711
mp 1377 11802 11809
intro 11810
mp 2016 2711 2711
intro 11812
intro 11813
mp 2037 2711 11814
intro 11815
dne 11816
mp 1817 11817 2711
mp 1553 11811 11818
mp 2069 2711 11819
intro 11820
= 1434 0
= 1443 0
= 1531 11152
imp 11824 89
all 11825
imp 11826 89
imp 1356 11827
imp 11828 2033
imp 11829 89
imp 11830 89
imp 1554 11831
imp 11832 89
+ 2239 2233
* 11175 142
+ 11182 11835
+ 11834 11836
+ 11837 17
+ 2385 356
* 11172 142
+ 11176 11840
+ 11839 11841
+ 11842 127
= 11838 11843
+ 356 2393
+ 1384 356
+ 11845 11846
+ 11847 1
+ 2233 1443
+ 2239 1391
+ 11849 11850
+ 11851 5
= 11848 11852
imp 1356 1405
= 1531 2786
imp 11855 89
all 11856
imp 11857 89
imp 1356 11858
imp 11859 4617
imp 11860 89
imp 11861 89
imp 11854 11862
imp 11863 89
+ 2232 11215
+ 11218 11692
+ 11865 11866
+ 11867 127
+ 2960 356
+ 11211 11697
+ 11869 11870
+ 11871 142
= 11868 11872
+ 356 2214
+ 11874 2230
+ 11875 1
+ 11215 1435
+ 11877 2234
+ 11878 17
= 11876 11879
imp 11880 4416
imp 11873 11881
imp 4624 11882
imp 4623 11883
imp 11864 11884
imp 11201 11885
= 1531 2812
imp 11887 89
all 11888
imp 11889 89
imp 1356 11890
imp 11891 4680
imp 11892 89
imp 11893 89
imp 1816 11894
imp 11895 89
* 11259 998
+ 11266 11897
+ 11175 11898
+ 11899 142
* 11257 998
+ 11260 11901
+ 11172 11902
+ 11903 717
= 11900 11904
+ 356 2968
+ 3022 356
+ 11906 11907
+ 11908 1
+ 11174 1427
+ 2378 11215
+ 11910 11911
+ 11912 5
= 11909 11913
imp 11914 4465
imp 11905 11915
imp 99 11916
imp 1982 11917
imp 11896 11918
imp 11249 11919
all 11920
imp 1356 1377
= 1531 2835
imp 11923 89
all 11924
imp 11925 89
imp 1356 11926
imp 11927 4758
imp 11928 89
imp 11929 89
imp 11922 11930
imp 11931 89
* 11308 1265
+ 11315 11933
+ 11210 11934
+ 11935 17
* 11306 1265
+ 11309 11937
+ 11208 11938
+ 11939 998
= 11936 11940
+ 356 4697
+ 3073 356
+ 11942 11943
+ 11944 1
+ 11151 2239
+ 2955 11174
+ 11946 11947
+ 11948 5
= 11945 11949
imp 11950 4510
imp 11941 11951
imp 99 11952
imp 4764 11953
imp 11932 11954
imp 11298 11955
all 11956
all 11957
imp 1356 1985
= 1531 11339
imp 11960 89
all 11961
imp 11962 89
imp 1356 11963
imp 11964 4842
imp 11965 89
imp 11966 89
imp 11959 11967
imp 11968 89
* 11360 1261
+ 11367 11970
+ 11259 11971
+ 11972 17
* 11358 1261
+ 11361 11974
+ 11257 11975
+ 11976 127
= 11973 11977
+ 356 4779
+ 4864 356
+ 11979 11980
+ 11981 1
+ 2785 2232
+ 3008 11151
+ 11983 11984
+ 11985 5
= 11982 11986
imp 11987 4554
imp 11978 11988
imp 99 11989
imp 1104 11990
imp 11969 11991
imp 11351 11992
all 11993
all 11994
all 11995
= 1531 11392
imp 11997 89
all 11998
imp 11999 89
imp 1356 12000
imp 12001 4929
imp 12002 89
imp 12003 89
imp 1554 12004
imp 12005 89
+ 11425 11424
+ 11308 12007
+ 12008 17
+ 11419 11417
+ 11306 12010
+ 12011 127
= 12009 12012
+ 356 4952
+ 4954 356
+ 12014 12015
+ 12016 1
+ 2811 1443
+ 3059 2785
+ 12018 12019
+ 12020 5
= 12017 12021
imp 12022 4982
imp 12013 12023
imp 99 12024
imp 1104 12025
imp 12006 12026
imp 11404 12027
all 12028
all 12029
all 12030
all 12031
= 1531 11451
imp 12033 89
all 12034
imp 12035 89
imp 1356 12036
= 5033 1409
imp 12038 89
all 12039
imp 12040 89
imp 1560 12041
imp 12042 89
imp 12037 12043
imp 12044 89
imp 12045 89
imp 1554 12046
imp 12047 89
+ 1435 2834
+ 11484 11483
+ 12049 12050
+ 12051 17
+ 5068 356
+ 11478 11476
+ 12053 12054
+ 12055 127
= 12052 12056
+ 356 4958
+ 6474 356
+ 12058 12059
+ 12060 1
+ 2834 1443
+ 1435 2811
+ 12062 12063
+ 12064 5
= 12061 12065
imp 12066 5094
imp 12057 12067
imp 99 12068
imp 1104 12069
imp 12048 12070
imp 11463 12071
all 12072
all 12073
all 12074
all 12075
all 12076
= 1531 11517
imp 12078 89
all 12079
imp 12080 89
imp 1356 12081
= 5148 1409
imp 12083 89
all 12084
imp 12085 89
imp 1560 12086
imp 12087 89
imp 12082 12088
imp 12089 89
imp 12090 89
imp 1554 12091
imp 12092 89
+ 1435 11338
+ 11550 11549
+ 12094 12095
+ 12096 17
+ 5062 356
+ 11544 11542
+ 12098 12099
+ 12100 127
= 12097 12101
+ 356 3168
+ 12103 1583
+ 12104 1
+ 11338 1443
+ 12106 1587
+ 12107 5
= 12105 12108
imp 12109 5209
imp 12102 12110
imp 99 12111
imp 1104 12112
imp 12093 12113
imp 11529 12114
all 12115
all 12116
all 12117
all 12118
all 12119
all 12120
= 1531 11581
imp 12122 89
all 12123
imp 12124 89
imp 1356 12125
= 5264 1409
imp 12127 89
all 12128
imp 12129 89
imp 1560 12130
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 1554 12135
imp 12136 89
+ 11612 11611
+ 1573 12138
+ 12139 17
+ 11607 11605
+ 1577 12141
+ 12142 127
= 12140 12143
imp 1590 5325
imp 12144 12145
imp 99 12146
imp 1104 12147
imp 12137 12148
imp 11593 12149
all 12150
all 12151
all 12152
all 12153
all 12154
all 12155
all 12156
spec 1604 2002 2711
spec 12157 1974 12158
spec 12121 1383 12159
spec 12077 1265 12160
spec 12032 142 12161
spec 11996 127 12162
spec 11958 17 12163
spec 11921 5 12164
spec 11886 1 12165
mp 11164 12166 2711
mp 11833 12167 2711
mp 1104 12168 2711
mp 99 12169 2711
mp 11844 12170 2711
mp 11853 12171 2711
intro 12172
+ 48 2214
+ 12174 2230
+ 12175 5
+ 2969 1435
+ 12177 2234
+ 12178 17
= 12176 12179
+ 2229 48
+ 11653 12181
+ 12182 5
+ 2232 3492
+ 11657 12184
+ 12185 17
= 12183 12186
subst 12187 998 0 2711 11677
subst 12180 717 0 2711 12188
mp 11853 12173 12189
intro 12190
+ 11686 11692
+ 11865 12192
+ 12193 127
+ 11682 11697
+ 11869 12195
+ 12196 142
= 12194 12197
+ 2232 2969
+ 12199 11693
+ 12200 127
+ 2960 48
+ 12202 11698
+ 12203 142
= 12201 12204
subst 12205 998 0 2711 11723
subst 12198 717 0 2711 12206
mp 11844 12191 12207
intro 12208
imp 2784 4617
imp 12210 89
imp 12211 89
imp 11854 12212
imp 12213 89
imp 207 1405
= 2715 2725
imp 12216 89
all 12217
imp 12218 89
imp 207 12219
imp 12220 4617
imp 12221 89
imp 12222 89
imp 12215 12223
imp 12224 89
subst 12225 998 0 2711 11746
subst 12214 717 0 2711 12226
mp 11833 12209 12227
intro 12228
subst 11201 998 0 2711 11769
subst 11201 717 0 2711 12230
mp 11164 12229 12231
intro 12232
= 3544 0
subst 4584 998 0 2711 11775
subst 12234 717 0 2711 12235
mp 11823 12233 12236
intro 12237
subst 11803 998 0 2711 11783
subst 7884 717 0 2711 12239
mp 11822 12238 12240
intro 12241
subst 7892 998 0 2711 11790
subst 7892 717 0 2711 12243
mp 7885 12242 12244
intro 12245
subst 11795 998 0 2711 11798
subst 11795 717 0 2711 12247
mp 11147 12246 12248
intro 12249
imp 2951 2712
spec 1200 717 2711
spec 12251 142 12252
mp 1982 12253 2711
mp 1560 12254 2711
mp 1405 12250 12255
mp 2069 2711 12256
intro 12257
= 1531 2019
imp 12259 89
all 12260
imp 12261 89
imp 1356 12262
= 11153 1381
imp 12264 89
all 12265
imp 12266 89
imp 1356 12267
imp 12268 89
imp 12263 12269
imp 12270 89
imp 12271 89
imp 1784 12272
imp 12273 89
+ 11834 11177
+ 12275 17
+ 11839 11183
+ 12277 127
= 12276 12278
+ 11187 11846
+ 12280 1
+ 11191 11850
+ 12282 5
= 12281 12283
+ 4077 356
+ 9980 2955
+ 12285 12286
+ 12287 1
+ 2378 1434
+ 356 3490
+ 12289 12290
+ 12291 5
= 12288 12292
+ 1434 2955
+ 3623 356
* 12295 1383
+ 1435 11174
* 12297 0
+ 12296 12298
+ 12294 12299
+ 12300 17
+ 356 3367
* 12297 1383
* 12295 0
+ 12303 12304
+ 12302 12305
+ 12306 127
= 12301 12307
+ 1428 3008
+ 2018 356
* 12310 1974
+ 1427 11151
* 12312 0
+ 12311 12313
+ 12309 12314
+ 12315 127
+ 356 3376
* 12312 1974
* 12310 0
+ 12318 12319
+ 12317 12320
+ 12321 142
= 12316 12322
+ 4107 356
+ 1445 3008
+ 12324 12325
+ 12326 1
+ 2955 1428
+ 356 3366
+ 12328 12329
+ 12330 17
= 12327 12331
imp 12332 4416
imp 12323 12333
imp 4624 12334
imp 4623 12335
imp 11201 12336
imp 7892 12337
imp 11795 12338
= 3059 0
= 11215 0
+ 1391 3059
+ 2724 356
* 12343 1973
+ 2239 2785
* 12345 0
+ 12344 12346
+ 12342 12347
+ 12348 142
+ 356 3362
* 12345 1973
* 12343 0
+ 12351 12352
+ 12350 12353
+ 12354 717
= 12349 12355
* 1383 1973
+ 12357 356
+ 1434 3059
+ 12358 12359
+ 12360 1
+ 3008 1391
+ 356 3375
+ 12362 12363
+ 12364 5
= 12361 12365
imp 12366 4465
imp 12356 12367
imp 99 12368
imp 1982 12369
imp 11249 12370
imp 12341 12371
imp 12340 12372
all 12373
= 3113 0
= 11174 0
+ 2233 3113
+ 4663 356
* 12378 2002
+ 2232 2811
* 12380 0
+ 12379 12381
+ 12377 12382
+ 12383 17
+ 356 3378
* 12380 2002
* 12378 0
+ 12386 12387
+ 12385 12388
+ 12389 998
= 12384 12390
* 1974 2002
+ 12392 356
+ 1428 3113
+ 12393 12394
+ 12395 1
+ 3059 2233
+ 356 3403
+ 12397 12398
+ 12399 5
= 12396 12400
imp 12401 4510
imp 12391 12402
imp 99 12403
imp 4764 12404
imp 11298 12405
imp 12376 12406
imp 12375 12407
all 12408
all 12409
= 3167 0
= 11151 0
+ 11215 3167
+ 4743 356
* 12414 1990
+ 2378 2834
* 12416 0
+ 12415 12417
+ 12413 12418
+ 12419 17
* 1973 2716
+ 356 12421
* 12416 1990
* 12414 0
+ 12423 12424
+ 12422 12425
+ 12426 127
= 12420 12427
* 1973 1990
+ 12429 356
+ 1391 3167
+ 12430 12431
+ 12432 1
+ 3113 11215
* 1383 2716
+ 356 12435
+ 12434 12436
+ 12437 5
= 12433 12438
imp 12439 4554
imp 12428 12440
imp 99 12441
imp 1104 12442
imp 11351 12443
imp 12412 12444
imp 12411 12445
all 12446
all 12447
all 12448
= 5048 0
imp 4888 1553
= 4923 1361
imp 12452 89
all 12453
imp 12454 89
imp 1560 12455
imp 12456 89
imp 4897 12457
imp 12458 89
imp 12459 89
imp 12451 12460
imp 12461 89
+ 11174 5048
+ 4827 356
* 12464 2716
+ 2955 11338
* 12466 142
+ 12465 12467
+ 12463 12468
+ 12469 17
* 2002 2803
+ 356 12471
* 12466 2716
* 12464 142
+ 12473 12474
+ 12472 12475
+ 12476 127
= 12470 12477
* 2002 2716
+ 12479 1443
+ 2233 5048
+ 12480 12481
+ 12482 1
+ 3167 3527
* 1974 2803
+ 356 12485
+ 12484 12486
+ 12487 5
= 12483 12488
imp 12489 4982
imp 12478 12490
imp 99 12491
imp 1104 12492
imp 12462 12493
imp 3161 12494
imp 12450 12495
all 12496
all 12497
all 12498
all 12499
= 5164 0
imp 4998 1553
= 5000 5026
imp 12503 89
all 12504
imp 12505 89
imp 4998 12506
= 5033 1361
imp 12508 89
all 12509
imp 12510 89
imp 1560 12511
imp 12512 89
imp 12507 12513
imp 12514 89
imp 12515 89
imp 12502 12516
imp 12517 89
+ 11151 5164
+ 4915 356
* 12520 717
+ 3008 11391
* 12522 142
+ 12521 12523
+ 12519 12524
+ 12525 17
* 1990 2826
+ 356 12527
* 12522 717
* 12520 142
+ 12529 12530
+ 12528 12531
+ 12532 127
= 12526 12533
+ 2025 1443
+ 11215 5164
+ 12535 12536
+ 12537 1
+ 1435 6399
* 1973 2826
+ 356 12540
+ 12539 12541
+ 12542 5
= 12538 12543
imp 12544 5094
imp 12534 12545
imp 99 12546
imp 1104 12547
imp 12518 12548
imp 1982 12549
imp 12501 12550
all 12551
all 12552
all 12553
all 12554
all 12555
= 5148 1361
imp 12557 89
all 12558
imp 12559 89
imp 1560 12560
imp 12561 89
imp 5146 12562
imp 12563 89
imp 12564 89
imp 2016 12565
imp 12566 89
+ 2785 1427
* 3208 2002
+ 12569 356
* 12570 717
+ 3059 11450
* 12572 142
+ 12571 12573
+ 12568 12574
+ 12575 17
+ 356 2717
* 12572 717
* 12570 142
+ 12578 12579
+ 12577 12580
+ 12581 127
= 12576 12582
+ 6439 11910
+ 12584 1
+ 6441 11906
+ 12586 5
= 12585 12587
imp 12588 5209
imp 12583 12589
imp 99 12590
imp 1104 12591
imp 12567 12592
imp 1982 12593
imp 11148 12594
all 12595
all 12596
all 12597
all 12598
all 12599
all 12600
+ 4670 1427
* 3256 1990
+ 12603 356
* 12604 717
+ 3113 11516
* 12606 142
+ 12605 12607
+ 12602 12608
+ 12609 17
+ 2239 5179
* 12606 717
* 12604 142
+ 12612 12613
+ 12611 12614
+ 12615 127
= 12610 12616
+ 4697 1427
+ 6475 12618
+ 12619 1
+ 2239 2018
+ 6477 12621
+ 12622 5
= 12620 12623
imp 12624 5325
imp 12617 12625
imp 99 12626
imp 1104 12627
imp 5275 12628
imp 1982 12629
imp 1980 12630
all 12631
all 12632
all 12633
all 12634
all 12635
all 12636
all 12637
+ 5300 1427
+ 5401 356
* 12640 717
+ 2232 11580
* 12642 142
+ 12641 12643
+ 12639 12644
+ 12645 17
+ 2239 5184
* 12642 717
* 12640 142
+ 12648 12649
+ 12647 12650
+ 12651 127
= 12646 12652
+ 6514 2250
+ 12654 1
+ 6516 2255
+ 12656 5
= 12655 12657
imp 12658 5443
imp 12653 12659
imp 99 12660
imp 1104 12661
imp 5395 12662
imp 1982 12663
imp 1980 12664
all 12665
all 12666
all 12667
all 12668
all 12669
all 12670
all 12671
all 12672
+ 5517 356
* 12674 717
* 5351 0
+ 2232 12676
* 12677 142
+ 12675 12678
+ 2228 12679
+ 12680 17
* 12677 717
* 12674 142
+ 12682 12683
+ 2241 12684
+ 12685 127
= 12681 12686
imp 2258 5558
imp 12687 12688
imp 99 12689
imp 1104 12690
imp 5512 12691
imp 1982 12692
imp 1980 12693
all 12694
all 12695
all 12696
all 12697
all 12698
all 12699
all 12700
all 12701
all 12702
spec 2296 2002 2711
spec 12703 1265 12704
spec 12673 717 12705
spec 12638 0 12706
spec 12601 1974 12707
spec 12556 1383 12708
spec 12500 0 12709
spec 12449 127 12710
spec 12410 17 12711
spec 12374 5 12712
spec 12339 1 12713
mp 11147 12714 2711
mp 7885 12715 2711
mp 11164 12716 2711
mp 1104 12717 2711
mp 99 12718 2711
= 12316 8170
+ 11869 11219
= 12721 1
= 1 12321
= 12321 1
+ 3367 0
add0 3367
law 12726
+ 3367 12305
+ 3376 12320
= 12729 3432
= 12320 1
+ 0 12304
+ 0 12319
= 12733 2
= 12319 1
* 3579 0
mul0 3579
law 12737
= 12319 11059
= 12310 1
+ 3579 0
add0 3579
law 12742
+ 3579 356
+ 3581 356
+ 3581 1
= 12745 12746
refl 12744
law 12748
subst 12747 356 0 11058 12749
+ 1 356
= 12310 12751
refl 12295
law 12753
subst 12752 3623 3579 3627 12754
subst 12740 12744 12741 12750 12755
subst 12740 12741 3579 12743 12756
refl 12304
law 12758
subst 12739 12295 3579 12757 12759
subst 12735 12736 0 12738 12760
refl 12732
law 12762
subst 12734 12304 0 12761 12763
+ 1 12319
= 12320 12765
= 12318 1
= 12318 3506
= 12312 1
+ 0 11174
+ 0 11151
= 12771 2
mul0 2002
law 12773
refl 12770
law 12775
subst 12772 11174 0 12774 12776
+ 1 11151
= 12312 12778
refl 12297
law 12780
subst 12779 1435 0 7732 12781
subst 12769 12770 1645 12777 12782
subst 12769 1645 0 8797 12783
refl 12303
law 12785
subst 12768 12297 0 12784 12786
subst 12767 2378 0 3652 12787
refl 12305
law 12789
subst 12766 12303 0 12788 12790
subst 12731 12732 1645 12764 12791
subst 12731 1645 0 8797 12792
refl 12728
law 12794
subst 12730 12305 0 12793 12795
+ 1 12320
= 12321 12797
= 12317 1
+ 0 3367
spec 3 3367 2711
= 12317 3433
refl 12302
law 12803
subst 12802 356 0 11058 12804
subst 12799 12800 3367 12801 12805
refl 12306
law 12807
subst 12798 12302 3367 12806 12808
subst 12724 12728 12725 12796 12809
subst 12724 12725 3367 12727 12810
subst 12723 12306 3367 12811 12808
+ 3367 11183
+ 3376 11219
= 12814 3432
= 11219 1
+ 0 11182
+ 0 11218
= 12818 2
= 11218 1
* 3362 0
mul0 3362
law 12822
= 11218 11059
= 11208 1
+ 3362 356
+ 3378 356
= 12827 3552
refl 12826
law 12829
subst 12828 356 0 11058 12830
= 11208 12751
refl 11172
law 12833
subst 12832 2375 3362 3560 12834
subst 12825 12826 3547 12831 12835
subst 12825 3547 3362 3549 12836
refl 11182
law 12838
subst 12824 11172 3362 12837 12839
subst 12820 12821 0 12823 12840
refl 12817
law 12842
subst 12819 11182 0 12841 12843
+ 1 11218
= 11219 12845
= 11217 1
= 11217 3638
= 11210 1
= 11210 12778
refl 11175
law 12851
subst 12850 2378 0 3652 12852
subst 12849 12770 1645 12777 12853
subst 12849 1645 0 8797 12854
refl 11181
law 12856
subst 12848 11175 0 12855 12857
subst 12847 1435 0 7732 12858
refl 11183
law 12860
subst 12846 11181 0 12859 12861
subst 12816 12817 1645 12844 12862
subst 12816 1645 0 8797 12863
refl 12813
law 12865
subst 12815 11183 0 12864 12866
+ 1 11219
= 12721 12868
= 11869 1
+ 3367 356
+ 3376 356
= 12872 3432
refl 12871
law 12874
subst 12873 356 0 11058 12875
= 11869 12751
refl 11839
law 12878
subst 12877 2385 3367 3690 12879
subst 12870 12871 12725 12876 12880
subst 12870 12725 3367 12727 12881
refl 12277
law 12883
subst 12869 11839 3367 12882 12884
subst 12722 12813 12725 12867 12885
subst 12722 12725 3367 12727 12886
subst 12722 3367 12306 12812 12887
+ 12721 142
= 9572 12889
+ 11865 11212
= 12891 1
= 1 12315
= 12315 1
+ 0 3721
spec 3 3721 2711
+ 0 12299
+ 0 12314
= 12898 2
= 12314 1
+ 3721 0
add0 3721
law 12902
+ 3721 12298
+ 3736 12313
= 12905 3753
= 12313 1
= 12313 11059
refl 12298
law 12909
subst 12908 12297 0 12784 12910
subst 12907 356 0 11058 12911
refl 12904
law 12913
subst 12906 12298 0 12912 12914
+ 1 12313
= 12314 12916
= 12311 1
* 3579 1383
* 3581 1974
= 12920 1
* 717 2375
* 998 1991
= 12923 2610
refl 12922
law 12925
subst 12924 2375 3362 3560 12926
* 3581 1
* 998 3026
= 12928 12929
spec 3594 2002 3595
spec 12930 1383 12931
subst 12921 12922 3721 12927 12932
= 12311 3506
refl 12296
law 12935
subst 12934 12295 3579 12757 12936
subst 12918 12919 3721 12933 12937
refl 12299
law 12939
subst 12917 12296 3721 12938 12940
subst 12900 12904 12901 12915 12941
subst 12900 12901 3721 12903 12942
refl 12897
law 12944
subst 12899 12299 3721 12943 12945
+ 1 12314
= 12315 12947
= 12309 1
+ 0 2955
+ 0 3008
= 12951 2
spec 49 1974 2711
refl 12950
law 12954
subst 12952 2955 0 12953 12955
+ 1 3008
= 12309 12957
mul0 1265
law 12959
refl 12294
law 12961
subst 12958 1434 0 12960 12962
subst 12949 12950 1645 12956 12963
subst 12949 1645 0 8797 12964
refl 12300
law 12966
subst 12948 12294 0 12965 12967
subst 12894 12897 12895 12946 12968
subst 12894 12895 3721 12896 12969
subst 12893 12300 3721 12970 12967
+ 0 11177
+ 0 11212
= 12973 2
= 11212 1
+ 3721 11176
+ 3736 11211
= 12977 3753
= 11211 1
= 11211 11059
refl 11176
law 12981
subst 12980 11175 0 12855 12982
subst 12979 356 0 11058 12983
refl 12976
law 12985
subst 12978 11176 0 12984 12986
+ 1 11211
= 11212 12988
= 11209 1
= 11209 3638
refl 11173
law 12992
subst 12991 11172 3362 12837 12993
subst 12990 3883 3721 3919 12994
refl 11177
law 12996
subst 12989 11173 3721 12995 12997
subst 12975 12976 12901 12987 12998
subst 12975 12901 3721 12903 12999
refl 12972
law 13001
subst 12974 11177 3721 13000 13002
+ 1 11212
= 12891 13004
= 11865 1
+ 0 2233
+ 0 11215
= 13008 2
mul0 1974
law 13010
refl 13007
law 13012
subst 13009 2233 0 13011 13013
+ 1 11215
= 11865 13015
spec 49 1265 2711
refl 11834
law 13018
subst 13016 2239 0 13017 13019
subst 13006 13007 1645 13014 13020
subst 13006 1645 0 8797 13021
refl 12275
law 13023
subst 13005 11834 0 13022 13024
subst 12892 12972 12895 13003 13025
subst 12892 12895 3721 12896 13026
subst 12892 3721 12300 12971 13027
subst 12890 12275 12300 13028 2711
subst 12720 12277 12306 12888 13029
mp 12308 12719 13030
+ 12326 5
= 13032 42
+ 11227 2234
= 13034 1
= 1 12330
= 12330 1
+ 0 3490
spec 3 3490 2711
+ 0 12290
+ 0 12329
= 13041 2
= 12329 1
= 12329 4032
refl 12290
law 13045
subst 13044 356 0 11058 13046
subst 13043 13038 3490 13039 13047
refl 13040
law 13049
subst 13042 12290 3490 13048 13050
+ 1 12329
= 12330 13052
= 12328 1
+ 0 1434
+ 0 1428
= 13056 2
refl 13055
law 13058
subst 13057 1434 0 12960 13059
+ 1 1428
= 12328 13061
refl 12289
law 13063
subst 13062 2378 0 3652 13064
subst 13054 13055 1645 13060 13065
subst 13054 1645 0 8797 13066
refl 12291
law 13068
subst 13053 12289 0 13067 13069
subst 13037 13040 13038 13051 13070
subst 13037 13038 3490 13039 13071
subst 13036 12291 3490 13072 13069
+ 3490 0
add0 3490
law 13075
+ 3490 11850
+ 3366 2234
= 13078 3988
= 2234 1
+ 0 1391
= 13007 2
mul0 1383
law 13083
refl 13081
law 13085
subst 13082 1391 0 13084 13086
+ 1 2233
= 2234 13088
refl 11850
law 13090
subst 13089 2239 0 13017 13091
subst 13080 13081 1645 13087 13092
subst 13080 1645 0 8797 13093
refl 13077
law 13095
subst 13079 11850 0 13094 13096
+ 1 2234
= 13034 13098
= 11227 1
+ 3490 356
+ 3366 356
= 13102 3988
refl 13101
law 13104
subst 13103 356 0 11058 13105
= 11227 12751
refl 11191
law 13108
subst 13107 2398 3490 4045 13109
subst 13100 13101 13074 13106 13110
subst 13100 13074 3490 13076 13111
refl 12282
law 13113
subst 13099 11191 3490 13112 13114
subst 13035 13077 13074 13097 13115
subst 13035 13074 3490 13076 13116
subst 13035 3490 12291 13073 13117
+ 13034 17
= 13 13119
+ 11223 2230
= 13121 1
= 1 12326
= 12326 1
+ 4077 0
add0 4077
law 13126
+ 4077 12286
+ 4107 12325
= 13129 4108
= 12325 1
= 12325 12957
mul0 717
law 13133
refl 12286
law 13135
subst 13132 9980 0 13134 13136
subst 13131 12950 1645 12956 13137
subst 13131 1645 0 8797 13138
refl 13128
law 13140
subst 13130 12286 0 13139 13141
+ 1 12325
= 12326 13143
= 12324 1
= 12324 4108
refl 12285
law 13147
subst 13146 356 0 11058 13148
subst 13145 13125 4077 13127 13149
refl 12287
law 13151
subst 13144 12285 4077 13150 13152
subst 13124 13128 13125 13142 13153
subst 13124 13125 4077 13127 13154
subst 13123 12287 4077 13155 13152
+ 0 4077
spec 3 4077 2711
+ 0 11846
+ 0 2230
= 13160 2
= 2230 1
= 2230 12751
refl 11846
law 13164
subst 13163 1384 4077 4122 13165
subst 13162 12285 13125 13149 13166
subst 13162 13125 4077 13127 13167
refl 13159
law 13169
subst 13161 11846 4077 13168 13170
+ 1 2230
= 13121 13172
= 11223 1
= 11223 13015
refl 11187
law 13176
subst 13175 1435 0 7732 13177
subst 13174 13007 1645 13014 13178
subst 13174 1645 0 8797 13179
refl 12280
law 13181
subst 13173 11187 0 13180 13182
subst 13122 13159 13157 13171 13183
subst 13122 13157 4077 13158 13184
subst 13122 4077 12287 13156 13185
subst 13120 12280 12287 13186 2711
subst 13033 12282 12291 13118 13187
mp 12293 13031 13188
intro 13189
+ 11646 2230
+ 13191 5
+ 11649 2234
+ 13193 17
= 13192 13194
subst 13195 142 0 2711 12188
mp 12284 13190 13196
intro 13197
+ 11865 11683
+ 13199 127
+ 11869 11687
+ 13201 142
= 13200 13202
subst 13203 142 0 2711 12206
mp 12279 13198 13204
intro 13205
= 1531 2725
imp 13207 89
all 13208
imp 13209 89
imp 1356 13210
= 2764 4611
imp 13212 89
all 13213
imp 13214 89
imp 207 13215
imp 13216 89
imp 13211 13217
imp 13218 89
imp 13219 89
imp 1530 13220
imp 13221 89
subst 13222 142 0 2711 12226
mp 12274 13206 13223
intro 13224
subst 11201 142 0 2711 12230
mp 11164 13225 13226
intro 13227
subst 2951 142 0 2711 12235
mp 11149 13228 13229
intro 13230
subst 7884 142 0 2711 12239
mp 11822 13231 13232
intro 13233
subst 7892 142 0 2711 12243
mp 7885 13234 13235
intro 13236
subst 11795 142 0 2711 12247
mp 11147 13237 13238
mp 2069 2711 13239
intro 13240
mp 1560 12258 13241
intro 13242
dne 13243
mp 2069 2711 13244
intro 13245
mp 1817 11821 13246
intro 13247
dne 13248
intro 13249
= 2973 0
imp 207 4302
imp 13251 13252
spec 1200 1973 2711
spec 13253 1974 13254
mp 1976 13255 2711
mp 1984 13256 2711
mp 4167 13250 13257
intro 13258
mp 1986 2711 2711
intro 13260
intro 13261
mp 2014 2711 13262
intro 13263
dne 13264
mp 1984 13265 2711
mp 1985 13259 13266
mp 2069 2711 13267
intro 13268
= 2232 0
imp 11828 2010
imp 13271 89
imp 13272 89
imp 11959 13273
imp 13274 89
+ 11215 1427
* 11264 717
* 11256 0
+ 13277 13278
+ 13276 13279
+ 13280 17
+ 356 2207
* 11256 717
* 11264 0
+ 13283 13284
+ 13282 13285
+ 13286 127
= 13281 13287
+ 2214 356
+ 13289 2311
+ 13290 1
+ 1435 11215
+ 13292 2309
+ 13293 5
= 13291 13294
imp 1356 4170
imp 11859 4598
imp 13297 89
imp 13298 89
imp 13296 13299
imp 13300 89
+ 11174 2239
* 11313 998
* 11305 0
+ 13303 13304
+ 13302 13305
+ 13306 127
+ 356 2961
* 11305 998
* 11313 0
+ 13309 13310
+ 13308 13311
+ 13312 142
= 13307 13313
+ 2968 356
+ 356 1384
+ 13315 13316
+ 13317 1
+ 1427 11174
+ 1391 2239
+ 13319 13320
+ 13321 17
= 13318 13322
imp 13323 4416
imp 13314 13324
imp 4624 13325
imp 4623 13326
imp 11206 13327
imp 13301 13328
imp 11891 4655
imp 13330 89
imp 13331 89
imp 4218 13332
imp 13333 89
+ 11151 2232
* 11365 1265
* 11357 0
+ 13336 13337
+ 13335 13338
+ 13339 142
+ 356 3014
* 11357 1265
* 11365 0
+ 13342 13343
+ 13341 13344
+ 13345 717
= 13340 13346
+ 4697 356
+ 356 2229
+ 13348 13349
+ 13350 1
+ 2239 11151
+ 2233 2232
+ 13352 13353
+ 13354 5
= 13351 13355
imp 13356 4465
imp 13347 13357
imp 99 13358
imp 1982 13359
imp 11255 13360
imp 13334 13361
all 13362
imp 1356 4167
imp 11927 4735
imp 13365 89
imp 13366 89
imp 13364 13367
imp 13368 89
+ 2785 2378
* 11423 1261
* 11415 0
+ 13371 13372
+ 13370 13373
+ 13374 17
+ 356 4771
* 11415 1261
* 11423 0
+ 13377 13378
+ 13376 13379
+ 13380 998
= 13375 13381
+ 4779 356
+ 356 3022
+ 13383 13384
+ 13385 1
+ 2232 2785
+ 11215 2378
+ 13387 13388
+ 13389 5
= 13386 13390
imp 13391 4510
imp 13382 13392
imp 99 13393
imp 4764 13394
imp 11304 13395
imp 13369 13396
all 13397
all 13398
imp 1356 4302
imp 11964 4821
imp 13401 89
imp 13402 89
imp 13400 13403
imp 13404 89
+ 2811 2955
+ 2834 3059
* 13407 1383
+ 356 3114
* 13409 0
+ 13408 13410
+ 13406 13411
+ 13412 17
+ 356 4854
* 13409 1383
* 13407 0
+ 13415 13416
+ 13414 13417
+ 13418 127
= 13413 13419
+ 4862 356
+ 356 3073
+ 13421 13422
+ 13423 1
+ 2378 2811
+ 11174 2955
+ 13425 13426
+ 13427 5
= 13424 13428
imp 13429 4554
imp 13420 13430
imp 99 13431
imp 1104 13432
imp 11356 13433
imp 13405 13434
all 13435
all 13436
all 13437
imp 1356 4716
imp 12001 4908
imp 13440 89
imp 13441 89
imp 13439 13442
imp 13443 89
+ 2834 3008
+ 11338 3113
* 13446 142
+ 356 4811
* 13448 0
+ 13447 13449
+ 13445 13450
+ 13451 17
+ 356 4943
* 13448 142
* 13446 0
+ 13454 13455
+ 13453 13456
+ 13457 127
= 13452 13458
+ 356 4864
+ 11493 13460
+ 13461 1
+ 11151 3008
+ 11489 13463
+ 13464 5
= 13462 13465
imp 13466 4982
imp 13459 13467
imp 99 13468
imp 1104 13469
imp 11414 13470
imp 13444 13471
all 13472
all 13473
all 13474
all 13475
imp 1356 4801
imp 12037 5018
imp 13478 89
imp 13479 89
imp 13477 13480
imp 13481 89
+ 11391 3167
* 13483 142
+ 356 4898
* 13485 0
+ 13484 13486
+ 11548 13487
+ 13488 17
* 13485 142
* 13483 0
+ 13490 13491
+ 11540 13492
+ 13493 127
= 13489 13494
+ 356 6438
+ 11558 13496
+ 13497 1
+ 2785 1435
+ 11555 13499
+ 13500 5
= 13498 13501
imp 13502 5094
imp 13495 13503
imp 99 13504
imp 1104 13505
imp 11473 13506
imp 13482 13507
all 13508
all 13509
all 13510
all 13511
all 13512
+ 11510 1
= 13514 5128
imp 13515 89
all 13516
imp 13517 89
imp 1817 13518
imp 13519 89
imp 12082 13520
imp 13521 89
imp 13522 89
imp 1816 13523
imp 13524 89
+ 11391 1435
+ 11450 1427
* 13527 142
+ 356 5025
* 13529 0
+ 13528 13530
+ 13526 13531
+ 13532 17
+ 356 3216
* 13529 142
* 13527 0
+ 13535 13536
+ 13534 13537
+ 13538 127
= 13533 13539
+ 3219 356
+ 13541 1452
+ 13542 1
+ 1443 11391
+ 13544 1446
+ 13545 5
= 13543 13546
imp 13547 5209
imp 13540 13548
imp 99 13549
imp 1104 13550
imp 11539 13551
imp 13525 13552
all 13553
all 13554
all 13555
all 13556
all 13557
all 13558
+ 11574 1
= 13560 1381
imp 13561 89
all 13562
imp 13563 89
imp 1817 13564
imp 13565 89
imp 12126 13566
imp 13567 89
imp 13568 89
imp 1816 13569
imp 13570 89
+ 11516 1427
* 13572 142
+ 356 5140
* 13574 0
+ 13573 13575
+ 1436 13576
+ 13577 17
* 13574 142
* 13572 0
+ 13579 13580
+ 1424 13581
+ 13582 127
= 13578 13583
imp 2324 5325
imp 13584 13585
imp 99 13586
imp 1104 13587
imp 11603 13588
imp 13571 13589
all 13590
all 13591
all 13592
all 13593
all 13594
all 13595
all 13596
spec 2338 2002 2711
spec 13597 1973 13598
spec 13559 1261 13599
spec 13513 998 13600
spec 13476 717 13601
spec 13438 127 13602
spec 13399 17 13603
spec 13363 5 13604
spec 13329 1 13605
mp 13275 13606 2711
mp 11170 13607 2711
mp 1104 13608 2711
mp 99 13609 2711
mp 13288 13610 2711
mp 13295 13611 2711
intro 13612
+ 2968 48
+ 13614 13316
+ 13615 5
+ 1427 2973
+ 13617 13320
+ 13618 17
= 13616 13619
+ 2968 1435
+ 48 1384
+ 13621 13622
+ 13623 5
+ 1427 3623
+ 3588 2239
+ 13625 13626
+ 13627 17
= 13624 13628
+ 6101 1384
+ 13621 13630
+ 13631 5
+ 1977 8004
+ 13625 13633
+ 13634 17
= 13632 13635
+ 2968 3544
+ 13637 2971
+ 13638 5
+ 3638 3623
+ 13640 2975
+ 13641 17
= 13639 13642
subst 13643 1974 0 2711 2711
subst 13636 1383 0 2711 13644
subst 13629 1265 0 2711 13645
subst 13620 142 0 2711 13646
mp 13295 13613 13647
intro 13648
* 11305 1
+ 13303 13650
+ 13302 13651
+ 13652 127
* 11313 1
+ 13309 13654
+ 13308 13655
+ 13656 142
= 13653 13657
+ 2973 2239
* 11305 717
+ 13303 13660
+ 13659 13661
+ 13662 127
+ 48 2961
* 11313 717
+ 13309 13665
+ 13664 13666
+ 13667 142
= 13663 13668
+ 2379 2239
+ 3026 2378
* 13671 998
+ 48 1999
* 13673 717
+ 13672 13674
+ 13670 13675
+ 13676 127
+ 2232 2961
* 13673 998
* 13671 717
+ 13679 13680
+ 13678 13681
+ 13682 142
= 13677 13683
+ 2379 8004
+ 13685 3350
+ 13686 127
+ 6101 2961
+ 13688 3358
+ 13689 142
= 13687 13690
subst 13691 1974 0 2711 2711
subst 13684 1383 0 2711 13692
subst 13669 1265 0 2711 13693
subst 13658 142 0 2711 13694
mp 13288 13649 13695
intro 13696
subst 4622 1974 0 2711 2711
subst 4622 1383 0 2711 13698
subst 11744 1265 0 2711 13699
subst 11733 142 0 2711 13700
mp 11170 13697 13701
intro 13702
imp 2784 4598
imp 13704 89
imp 13705 89
imp 13296 13706
imp 13707 89
imp 207 4170
= 2715 4201
imp 13710 89
all 13711
imp 13712 89
imp 207 13713
imp 13714 4598
imp 13715 89
imp 13716 89
imp 13709 13717
imp 13718 89
subst 13719 1974 0 2711 2711
subst 13708 1383 0 2711 13720
subst 13301 1265 0 2711 13721
subst 13301 142 0 2711 13722
mp 13275 13703 13723
intro 13724
subst 4584 1974 0 2711 2711
subst 4584 1383 0 2711 13726
subst 4584 1265 0 2711 13727
subst 2951 142 0 2711 13728
mp 11149 13725 13729
intro 13730
subst 2950 1974 0 2711 2711
subst 2950 1383 0 2711 13732
subst 11781 1265 0 2711 13733
subst 11780 142 0 2711 13734
mp 11148 13731 13735
intro 13736
= 2378 0
= 3601 0
subst 2949 1974 0 2711 2711
subst 13739 1383 0 2711 13740
subst 13738 1265 0 2711 13741
subst 13738 142 0 2711 13742
mp 13270 13737 13743
intro 13744
subst 13251 1974 0 2711 2711
subst 12376 1383 0 2711 13746
subst 12376 1265 0 2711 13747
subst 12376 142 0 2711 13748
mp 12341 13745 13749
intro 13750
mp 1377 13751 11809
intro 13752
mp 1553 13753 11818
mp 2069 2711 13754
intro 13755
+ 2372 356
* 11256 142
+ 13284 13758
+ 13757 13759
+ 13760 17
+ 2239 11215
* 11264 142
+ 13278 13763
+ 13762 13764
+ 13765 127
= 13761 13766
+ 11215 1443
+ 2239 1428
+ 13768 13769
+ 13770 1
+ 356 2399
+ 2249 356
+ 13772 13773
+ 13774 5
= 13771 13775
+ 2379 356
+ 13310 13660
+ 13777 13778
+ 13779 127
+ 2232 11174
+ 13304 13665
+ 13781 13782
+ 13783 142
= 13780 13784
+ 11174 1435
+ 2232 1391
+ 13786 13787
+ 13788 1
+ 356 3623
+ 1977 356
+ 13790 13791
+ 13792 17
= 13789 13793
imp 13794 4416
imp 13785 13795
imp 4624 13796
imp 4623 13797
imp 11864 13798
imp 13301 13799
+ 1999 356
* 11357 998
+ 13343 13802
+ 13801 13803
+ 13804 142
+ 2378 11151
* 11365 998
+ 13337 13807
+ 13806 13808
+ 13809 717
= 13805 13810
+ 11151 1427
+ 2378 2233
+ 13812 13813
+ 13814 1
+ 356 2018
+ 2948 356
+ 13816 13817
+ 13818 5
= 13815 13819
imp 13820 4465
imp 13811 13821
imp 99 13822
imp 1982 13823
imp 11896 13824
imp 13334 13825
all 13826
+ 3009 356
* 11415 1265
+ 13378 13829
+ 13828 13830
+ 13831 17
+ 2955 2785
* 11423 1265
+ 13372 13834
+ 13833 13835
+ 13836 998
= 13832 13837
+ 2785 2239
+ 2955 11215
+ 13839 13840
+ 13841 1
+ 356 2724
+ 1975 356
+ 13843 13844
+ 13845 5
= 13842 13846
imp 13847 4510
imp 13838 13848
imp 99 13849
imp 4764 13850
imp 11932 13851
imp 13369 13852
all 13853
all 13854
+ 3060 356
* 13409 1261
+ 13416 13857
+ 13856 13858
+ 13859 17
+ 3008 2811
* 13407 1261
+ 13410 13862
+ 13861 13863
+ 13864 127
= 13860 13865
+ 2811 2232
+ 3008 11174
+ 13867 13868
+ 13869 1
+ 356 4663
+ 2946 356
+ 13871 13872
+ 13873 5
= 13870 13874
imp 13875 4554
imp 13866 13876
imp 99 13877
imp 1104 13878
imp 11969 13879
imp 13405 13880
all 13881
all 13882
all 13883
+ 3114 356
+ 13455 13454
+ 13885 13886
+ 13887 17
+ 3059 2834
+ 13449 13447
+ 13889 13890
+ 13891 127
= 13888 13892
+ 3059 11151
+ 12062 13894
+ 13895 1
+ 3002 356
+ 12058 13897
+ 13898 5
= 13896 13899
imp 13900 4982
imp 13893 13901
imp 99 13902
imp 1104 13903
imp 12006 13904
imp 13444 13905
all 13906
all 13907
all 13908
all 13909
+ 13491 13490
+ 12098 13911
+ 13912 17
+ 13486 13484
+ 12094 13914
+ 13915 127
= 13913 13916
+ 1435 2785
+ 12106 13918
+ 13919 1
+ 6438 356
+ 12103 13921
+ 13922 5
= 13920 13923
imp 13924 5094
imp 13917 13925
imp 99 13926
imp 1104 13927
imp 12048 13928
imp 13482 13929
all 13930
all 13931
all 13932
all 13933
all 13934
+ 3216 356
+ 13536 13535
+ 13936 13937
+ 13938 17
+ 1435 11391
+ 13530 13528
+ 13940 13941
+ 13942 127
= 13939 13943
+ 11391 1443
+ 13945 1587
+ 13946 1
+ 356 3219
+ 13948 1583
+ 13949 5
= 13947 13950
imp 13951 5209
imp 13944 13952
imp 99 13953
imp 1104 13954
imp 12093 13955
imp 13525 13956
all 13957
all 13958
all 13959
all 13960
all 13961
all 13962
+ 13580 13579
+ 1577 13964
+ 13965 17
+ 13575 13573
+ 1573 13967
+ 13968 127
= 13966 13969
imp 2356 5325
imp 13970 13971
imp 99 13972
imp 1104 13973
imp 12137 13974
imp 13571 13975
all 13976
all 13977
all 13978
all 13979
all 13980
all 13981
all 13982
spec 2370 2002 2711
spec 13983 1973 13984
spec 13963 1261 13985
spec 13935 1265 13986
spec 13910 142 13987
spec 13884 127 13988
spec 13855 17 13989
spec 13827 5 13990
spec 13800 1 13991
mp 13275 13992 2711
mp 11833 13993 2711
mp 1104 13994 2711
mp 99 13995 2711
mp 13767 13996 2711
mp 13776 13997 2711
intro 13998
+ 2973 1435
+ 14000 13787
+ 14001 5
+ 48 3623
+ 14003 13791
+ 14004 17
= 14002 14005
+ 2232 3588
+ 13621 14007
+ 14008 5
+ 1977 48
+ 13625 14010
+ 14011 17
= 14009 14012
subst 14013 998 0 2711 13645
subst 14006 717 0 2711 14014
mp 13776 13999 14015
intro 14016
+ 13654 13660
+ 13777 14018
+ 14019 127
+ 13650 13665
+ 13781 14021
+ 14022 142
= 14020 14023
+ 2379 48
+ 14025 13661
+ 14026 127
+ 2232 2973
+ 14028 13666
+ 14029 142
= 14027 14030
subst 14031 998 0 2711 13693
subst 14024 717 0 2711 14032
mp 13767 14017 14033
intro 14034
subst 12225 998 0 2711 13699
subst 12214 717 0 2711 14036
mp 11833 14035 14037
intro 14038
subst 13301 998 0 2711 13721
subst 13301 717 0 2711 14040
mp 13275 14039 14041
intro 14042
subst 4584 998 0 2711 13727
subst 12234 717 0 2711 14044
mp 11823 14043 14045
intro 14046
subst 11803 998 0 2711 13733
subst 7884 717 0 2711 14048
mp 11822 14047 14049
intro 14050
subst 13738 998 0 2711 13741
subst 13738 717 0 2711 14052
mp 13270 14051 14053
intro 14054
subst 12376 998 0 2711 13747
subst 12376 717 0 2711 14056
mp 12341 14055 14057
intro 14058
mp 1405 14059 12255
mp 2069 2711 14060
intro 14061
+ 13757 13279
+ 14063 17
+ 13762 13285
+ 14065 127
= 14064 14066
+ 13289 13769
+ 14068 1
+ 13292 13773
+ 14070 5
= 14069 14071
+ 1434 2232
+ 4075 356
+ 14073 14074
+ 14075 1
+ 356 3978
+ 3008 9980
+ 14077 14078
+ 14079 5
= 14076 14080
+ 3723 356
* 12297 1261
+ 12304 14083
+ 14082 14084
+ 14085 17
+ 3008 1434
* 12295 1261
+ 12298 14088
+ 14087 14089
+ 14090 127
= 14086 14091
+ 3364 356
* 12312 1383
+ 12319 14094
+ 14093 14095
+ 14096 127
+ 3059 1428
* 12310 1383
+ 12313 14099
+ 14098 14100
+ 14101 142
= 14097 14102
+ 1428 2378
+ 4088 356
+ 14104 14105
+ 14106 1
+ 356 4004
+ 3059 1445
+ 14108 14109
+ 14110 17
= 14107 14111
imp 14112 4416
imp 14103 14113
imp 4624 14114
imp 4623 14115
imp 13301 14116
imp 13738 14117
imp 12376 14118
+ 3380 356
* 12345 1974
+ 12352 14121
+ 14120 14122
+ 14123 142
+ 3113 1391
* 12343 1974
+ 12346 14126
+ 14125 14127
+ 14128 717
= 14124 14129
+ 1391 2955
* 1265 1990
+ 14132 356
+ 14131 14133
+ 14134 1
+ 356 5977
+ 3113 1434
+ 14136 14137
+ 14138 5
= 14135 14139
imp 14140 4465
imp 14130 14141
imp 99 14142
imp 1982 14143
imp 13334 14144
imp 11147 14145
imp 12412 14146
all 14147
= 2785 0
* 1974 2716
+ 14150 356
* 12380 1973
+ 12387 14152
+ 14151 14153
+ 14154 17
+ 3167 2233
* 12378 1973
+ 12381 14157
+ 14156 14158
+ 14159 998
= 14155 14160
+ 2233 3008
* 1261 2716
+ 14163 356
+ 14162 14164
+ 14165 1
+ 356 5809
+ 3167 1428
+ 14167 14168
+ 14169 5
= 14166 14170
imp 14171 4510
imp 14161 14172
imp 99 14173
imp 4764 14174
imp 13369 14175
imp 11795 14176
imp 14149 14177
all 14178
all 14179
= 2811 0
* 1973 2803
+ 14182 356
* 12416 2002
+ 12424 14184
+ 14183 14185
+ 14186 17
+ 5048 11215
* 12414 2002
+ 12417 14189
+ 14188 14190
+ 14191 127
= 14187 14192
+ 11215 3059
* 1383 2803
+ 14195 356
+ 14194 14196
+ 14197 1
+ 356 5811
+ 5048 1391
+ 14199 14200
+ 14201 5
= 14198 14202
imp 14203 4554
imp 14193 14204
imp 99 14205
imp 1104 14206
imp 13405 14207
imp 12340 14208
imp 14181 14209
all 14210
all 14211
all 14212
= 2834 0
= 4923 4902
imp 14215 89
all 14216
imp 14217 89
imp 1560 14218
imp 14219 89
imp 12001 14220
imp 14221 89
imp 14222 89
imp 1554 14223
imp 14224 89
* 2002 2826
+ 14226 356
* 12464 0
+ 14228 12467
+ 14227 14229
+ 14230 17
+ 5164 11174
* 12466 0
+ 14233 12474
+ 14232 14234
+ 14235 127
= 14231 14236
+ 11174 1443
* 1974 2826
+ 14239 356
+ 14238 14240
+ 14241 1
+ 356 3527
+ 5164 2233
+ 14243 14244
+ 14245 5
= 14242 14246
imp 14247 4982
imp 14237 14248
imp 99 14249
imp 1104 14250
imp 14225 14251
imp 11823 14252
imp 14214 14253
all 14254
all 14255
all 14256
all 14257
= 11338 0
= 1531 5026
imp 14260 89
all 14261
imp 14262 89
imp 1356 14263
= 5033 5012
imp 14265 89
all 14266
imp 14267 89
imp 1560 14268
imp 14269 89
imp 14264 14270
imp 14271 89
imp 14272 89
imp 1554 14273
imp 14274 89
* 1990 3102
+ 14276 356
+ 14277 12524
+ 14278 17
+ 5280 11151
+ 14280 12531
+ 14281 127
= 14279 14282
* 1973 3102
+ 14284 356
+ 12535 14285
+ 14286 1
+ 5280 11215
+ 12539 14288
+ 14289 5
= 14287 14290
imp 14291 5094
imp 14283 14292
imp 99 14293
imp 1104 14294
imp 14275 14295
imp 1982 14296
imp 14259 14297
all 14298
all 14299
all 14300
all 14301
all 14302
= 5148 5128
imp 14304 89
all 14305
imp 14306 89
imp 1560 14307
imp 14308 89
imp 5146 14309
imp 14310 89
imp 14311 89
imp 2016 14312
imp 14313 89
* 2716 3154
+ 14315 1427
+ 14316 12574
+ 14317 17
+ 5400 2717
+ 14319 12580
+ 14320 127
= 14318 14321
* 2002 3154
+ 14323 1427
+ 6439 14324
+ 14325 1
+ 5400 2968
+ 6441 14327
+ 14328 5
= 14326 14329
imp 14330 5209
imp 14322 14331
imp 99 14332
imp 1104 14333
imp 14314 14334
imp 1982 14335
imp 3261 14336
all 14337
all 14338
all 14339
all 14340
all 14341
all 14342
spec 12638 1973 12706
spec 14343 0 14344
spec 14303 0 14345
spec 14258 1261 14346
spec 14213 127 14347
spec 14180 17 14348
spec 14148 5 14349
spec 14119 1 14350
mp 12341 14351 2711
mp 13270 14352 2711
mp 13275 14353 2711
mp 1104 14354 2711
mp 99 14355 2711
= 14097 8170
+ 13781 13311
= 14358 1
= 1 14101
= 14101 1
+ 0 3365
spec 3 3365 2711
+ 0 14089
+ 0 14100
= 14365 2
= 14100 1
+ 0 14088
+ 0 14099
= 14369 2
= 14099 1
* 3579 1261
* 3581 1383
= 14373 1
* 717 2379
* 998 1999
= 14376 2610
refl 14375
law 14378
subst 14377 2379 3364 3646 14379
spec 12930 1261 12931
subst 14374 14375 3365 14380 14381
= 14099 3601
refl 14088
law 14384
subst 14383 12295 3579 12757 14385
subst 14371 14372 3365 14382 14386
refl 14368
law 14388
subst 14370 14088 3365 14387 14389
+ 1 14099
= 14100 14391
refl 14089
law 14393
subst 14392 12298 0 12912 14394
subst 14367 14368 14362 14390 14395
subst 14367 14362 3365 14363 14396
refl 14364
law 14398
subst 14366 14089 3365 14397 14399
+ 1 14100
= 14101 14401
= 14098 1
= 14098 13061
spec 49 1973 2711
refl 14087
law 14406
subst 14404 3008 0 14405 14407
subst 14403 13055 1645 13060 14408
subst 14403 1645 0 8797 14409
refl 14090
law 14411
subst 14402 14087 0 14410 14412
subst 14361 14364 14362 14400 14413
subst 14361 14362 3365 14363 14414
subst 14360 14090 3365 14415 14412
+ 0 13285
+ 0 13311
= 14418 2
= 13311 1
+ 3365 0
add0 3365
law 14422
+ 3365 13284
+ 3381 13310
= 14425 3398
= 13310 1
= 13310 11059
= 11313 1
+ 0 2232
+ 0 2378
= 14431 2
refl 14430
law 14433
subst 14432 2232 0 3554 14434
= 11313 3558
refl 11264
law 14437
subst 14436 11174 0 12774 14438
subst 14429 14430 1645 14435 14439
subst 14429 1645 0 8797 14440
refl 13284
law 14442
subst 14428 11264 0 14441 14443
subst 14427 356 0 11058 14444
refl 14424
law 14446
subst 14426 13284 0 14445 14447
+ 1 13310
= 13311 14449
= 13309 1
= 13309 3638
= 11305 1
= 11305 3650
refl 11256
law 14455
subst 14454 356 0 11058 14456
subst 14453 3643 3641 3649 14457
subst 14453 3641 3364 3642 14458
refl 13283
law 14460
subst 14452 11256 3364 14459 14461
subst 14451 3576 3365 3637 14462
refl 13285
law 14464
subst 14450 13283 3365 14463 14465
subst 14420 14424 14421 14448 14466
subst 14420 14421 3365 14423 14467
refl 14417
law 14469
subst 14419 13285 3365 14468 14470
+ 1 13311
= 14358 14472
= 13781 1
= 12770 2
mul0 1973
law 14476
refl 13008
law 14478
subst 14475 11215 0 14477 14479
+ 1 11174
= 13781 14481
refl 13762
law 14483
subst 14482 2239 0 13017 14484
subst 14474 13008 1645 14480 14485
subst 14474 1645 0 8797 14486
refl 14065
law 14488
subst 14473 13762 0 14487 14489
subst 14359 14417 14362 14471 14490
subst 14359 14362 3365 14363 14491
subst 14359 3365 14090 14416 14492
+ 14358 142
= 9572 14494
+ 13777 13305
= 14496 1
= 1 14096
= 14096 1
+ 3723 0
add0 3723
law 14501
+ 3723 14084
+ 3364 14095
= 14504 3759
= 14095 1
+ 0 14083
+ 0 14094
= 14508 2
= 14094 1
= 14094 3601
refl 14083
law 14512
subst 14511 12297 0 12784 14513
subst 14510 2232 0 3554 14514
refl 14507
law 14516
subst 14509 14083 0 14515 14517
+ 1 14094
= 14095 14519
refl 14084
law 14521
subst 14520 12304 0 12761 14522
subst 14506 14507 1645 14518 14523
subst 14506 1645 0 8797 14524
refl 14503
law 14526
subst 14505 14084 0 14525 14527
+ 1 14095
= 14096 14529
= 14093 1
= 14093 3759
refl 14082
law 14533
subst 14532 356 0 11058 14534
subst 14531 14500 3723 14502 14535
refl 14085
law 14537
subst 14530 14082 3723 14536 14538
subst 14499 14503 14500 14528 14539
subst 14499 14500 3723 14502 14540
subst 14498 14085 3723 14541 14538
+ 3723 13279
+ 3364 13305
= 14544 3759
= 13305 1
+ 0 13278
+ 0 13304
= 14548 2
= 13304 1
* 3364 0
mul0 3364
law 14552
= 13304 11059
refl 13278
law 14555
subst 14554 11256 3364 14459 14556
subst 14550 14551 0 14553 14557
refl 14547
law 14559
subst 14549 13278 0 14558 14560
+ 1 13304
= 13305 14562
= 13303 1
= 13303 3638
refl 13277
law 14566
subst 14565 11264 0 14441 14567
subst 14564 1435 0 7732 14568
refl 13279
law 14570
subst 14563 13277 0 14569 14571
subst 14546 14547 1645 14561 14572
subst 14546 1645 0 8797 14573
refl 14543
law 14575
subst 14545 13279 0 14574 14576
+ 1 13305
= 14496 14578
= 13777 1
= 13777 12751
refl 13757
law 14582
subst 14581 2372 3723 3947 14583
subst 14580 14082 14500 14535 14584
subst 14580 14500 3723 14502 14585
refl 14063
law 14587
subst 14579 13757 3723 14586 14588
subst 14497 14543 14500 14577 14589
subst 14497 14500 3723 14502 14590
subst 14497 3723 14085 14542 14591
subst 14495 14063 14085 14592 2711
subst 14357 14065 14090 14493 14593
mp 14092 14356 14594
+ 14106 5
= 14596 42
+ 13319 13791
= 14598 1
= 1 14110
= 14110 1
+ 3978 0
add0 3978
law 14603
+ 3978 14078
+ 4004 14109
= 14606 4005
= 14109 1
+ 0 9980
+ 0 1445
= 14610 2
refl 14609
law 14612
subst 14611 9980 0 13134 14613
+ 1 1445
= 14109 14615
refl 14078
law 14617
subst 14616 3008 0 14405 14618
subst 14608 14609 1645 14614 14619
subst 14608 1645 0 8797 14620
refl 14605
law 14622
subst 14607 14078 0 14621 14623
+ 1 14109
= 14110 14625
= 14108 1
+ 0 3978
spec 3 3978 2711
= 14108 4006
refl 14077
law 14631
subst 14630 356 0 11058 14632
subst 14627 14628 3978 14629 14633
refl 14079
law 14635
subst 14626 14077 3978 14634 14636
subst 14601 14605 14602 14624 14637
subst 14601 14602 3978 14604 14638
subst 14600 14079 3978 14639 14636
+ 0 13773
+ 0 13791
= 14642 2
= 13791 1
+ 3978 356
+ 4004 356
= 14646 4005
refl 14645
law 14648
subst 14647 356 0 11058 14649
= 13791 12751
refl 13773
law 14652
subst 14651 2249 3978 4019 14653
subst 14644 14645 14602 14650 14654
subst 14644 14602 3978 14604 14655
refl 14641
law 14657
subst 14643 13773 3978 14656 14658
+ 1 13791
= 14598 14660
= 13319 1
= 13319 14481
refl 13292
law 14664
subst 14663 1435 0 7732 14665
subst 14662 13008 1645 14480 14666
subst 14662 1645 0 8797 14667
refl 14070
law 14669
subst 14661 13292 0 14668 14670
subst 14599 14641 14628 14659 14671
subst 14599 14628 3978 14629 14672
subst 14599 3978 14079 14640 14673
+ 14598 17
= 13 14675
+ 13315 13787
= 14677 1
= 1 14106
= 14106 1
+ 0 4075
spec 3 4075 2711
+ 0 14074
+ 0 14105
= 14684 2
= 14105 1
+ 4075 0
add0 4075
law 14688
= 14105 4091
refl 14074
law 14691
subst 14690 356 0 11058 14692
subst 14686 14687 4075 14689 14693
refl 14683
law 14695
subst 14685 14074 4075 14694 14696
+ 1 14105
= 14106 14698
= 14104 1
= 14104 3558
refl 14073
law 14702
subst 14701 1434 0 12960 14703
subst 14700 14430 1645 14435 14704
subst 14700 1645 0 8797 14705
refl 14075
law 14707
subst 14699 14073 0 14706 14708
subst 14680 14683 14681 14697 14709
subst 14680 14681 4075 14682 14710
subst 14679 14075 4075 14711 14708
+ 4075 13769
+ 4088 13787
= 14714 4091
= 13787 1
= 13081 2
refl 13056
law 14718
subst 14717 1428 0 7915 14719
+ 1 1391
= 13787 14721
refl 13769
law 14723
subst 14722 2239 0 13017 14724
subst 14716 13056 1645 14720 14725
subst 14716 1645 0 8797 14726
refl 14713
law 14728
subst 14715 13769 0 14727 14729
+ 1 13787
= 14677 14731
= 13315 1
= 13315 12751
refl 13289
law 14735
subst 14734 2214 4075 4148 14736
subst 14733 14074 14687 14693 14737
subst 14733 14687 4075 14689 14738
refl 14068
law 14740
subst 14732 13289 4075 14739 14741
subst 14678 14713 14687 14730 14742
subst 14678 14687 4075 14689 14743
subst 14678 4075 14075 14712 14744
subst 14676 14068 14075 14745 2711
subst 14597 14070 14079 14674 14746
mp 14081 14595 14747
intro 14748
+ 13614 13787
+ 14750 5
+ 13617 13791
+ 14752 17
= 14751 14753
subst 14754 142 0 2711 14014
mp 14072 14749 14755
intro 14756
+ 13777 13651
+ 14758 127
+ 13781 13655
+ 14760 142
= 14759 14761
subst 14762 142 0 2711 14032
mp 14067 14757 14763
intro 14764
subst 13222 142 0 2711 14036
mp 12274 14765 14766
intro 14767
subst 13301 142 0 2711 14040
mp 13275 14768 14769
intro 14770
subst 2951 142 0 2711 14044
mp 11149 14771 14772
intro 14773
subst 7884 142 0 2711 14048
mp 11822 14774 14775
intro 14776
subst 13738 142 0 2711 14052
mp 13270 14777 14778
intro 14779
subst 12376 142 0 2711 14056
mp 12341 14780 14781
mp 2069 2711 14782
intro 14783
mp 1560 14062 14784
intro 14785
dne 14786
mp 2069 2711 14787
intro 14788
mp 1817 13756 14789
intro 14790
dne 14791
intro 14792
imp 11788 4194
spec 1200 1383 2711
spec 14794 1261 14795
mp 1978 14796 2711
mp 1998 14797 2711
mp 4170 14793 14798
mp 2069 2711 14799
intro 14800
= 1531 1992
imp 14802 89
all 14803
imp 14804 89
imp 1356 14805
= 11153 2004
imp 14807 89
all 14808
imp 14809 89
imp 1356 14810
imp 14811 89
imp 14806 14812
imp 14813 89
imp 14814 89
imp 1784 14815
imp 14816 89
+ 13276 11177
+ 14818 17
+ 13282 11183
+ 14820 127
= 14819 14821
+ 13289 11188
+ 14823 1
+ 13292 11192
+ 14825 5
= 14824 14826
= 1445 0
+ 13302 11212
+ 14829 127
+ 13308 11219
+ 14831 142
= 14830 14832
+ 13315 11224
+ 14834 1
+ 13319 11228
+ 14836 17
= 14835 14837
imp 14838 4416
imp 14833 14839
imp 4624 14840
imp 4623 14841
imp 11206 14842
imp 14828 14843
imp 11780 14844
+ 13335 11261
+ 14846 142
+ 13341 11267
+ 14848 717
= 14847 14849
+ 13348 11272
+ 14851 1
+ 13352 11276
+ 14853 5
= 14852 14854
imp 14855 4465
imp 14850 14856
imp 99 14857
imp 1982 14858
imp 11255 14859
imp 11822 14860
imp 13270 14861
all 14862
+ 13370 11310
+ 14864 17
+ 13376 11316
+ 14866 998
= 14865 14867
+ 13383 11321
+ 14869 1
+ 13387 11325
+ 14871 5
= 14870 14872
imp 14873 4510
imp 14868 14874
imp 99 14875
imp 4764 14876
imp 11304 14877
imp 7884 14878
imp 13738 14879
all 14880
all 14881
+ 13406 11362
+ 14883 17
+ 13414 11368
+ 14885 127
= 14884 14886
+ 13421 11373
+ 14888 1
+ 13425 11377
+ 14890 5
= 14889 14891
imp 14892 4554
imp 14887 14893
imp 99 14894
imp 1104 14895
imp 11356 14896
imp 7885 14897
imp 11147 14898
all 14899
all 14900
all 14901
imp 4921 12457
imp 14903 89
imp 14904 89
imp 4914 14905
imp 14906 89
* 11416 1974
+ 14908 11424
+ 13445 14909
+ 14910 17
* 11418 1974
+ 14912 11417
+ 13453 14913
+ 14914 127
= 14911 14915
+ 4951 1443
+ 14917 11431
+ 14918 1
+ 2955 4958
+ 14920 11435
+ 14921 5
= 14919 14922
imp 14923 4982
imp 14916 14924
imp 99 14925
imp 1104 14926
imp 14907 14927
imp 4886 14928
imp 11795 14929
all 14930
all 14931
all 14932
all 14933
imp 5031 12513
imp 14935 89
imp 14936 89
imp 5024 14937
imp 14938 89
+ 11338 3059
* 11475 717
+ 14941 11483
+ 14940 14942
+ 14943 17
+ 356 5054
* 11477 717
+ 14946 11476
+ 14945 14947
+ 14948 127
= 14944 14949
+ 5062 1443
+ 2811 3059
+ 14951 14952
+ 14953 1
+ 1435 3168
+ 356 3056
+ 14955 14956
+ 14957 5
= 14954 14958
imp 14959 5094
imp 14950 14960
imp 99 14961
imp 1104 14962
imp 14939 14963
imp 1982 14964
imp 12340 14965
all 14966
all 14967
all 14968
all 14969
all 14970
+ 11391 1427
+ 5001 356
* 14973 717
+ 5164 11450
* 14975 142
+ 14974 14976
+ 14972 14977
+ 14978 17
+ 356 3260
* 14975 717
* 14973 142
+ 14981 14982
+ 14980 14983
+ 14984 127
= 14979 14985
+ 2834 1427
+ 3217 14987
+ 14988 1
+ 356 5184
+ 3220 14990
+ 14991 5
= 14989 14992
imp 14993 5209
imp 14986 14994
imp 99 14995
imp 1104 14996
imp 12567 14997
imp 1982 14998
imp 11148 14999
all 15000
all 15001
all 15002
all 15003
all 15004
all 15005
+ 5276 1427
+ 5117 356
* 15008 717
+ 5280 11516
* 15010 142
+ 15009 15011
+ 15007 15012
+ 15013 17
+ 2239 5025
* 15010 717
* 15008 142
+ 15016 15017
+ 15015 15018
+ 15019 127
= 15014 15020
+ 5295 1427
+ 3265 15022
+ 15023 1
+ 2239 5160
+ 3268 15025
+ 15026 5
= 15024 15027
imp 15028 5325
imp 15021 15029
imp 99 15030
imp 1104 15031
imp 5275 15032
imp 1982 15033
imp 1980 15034
all 15035
all 15036
all 15037
all 15038
all 15039
all 15040
all 15041
+ 5396 1427
+ 15043 12644
+ 15044 17
+ 2239 5140
+ 15046 12650
+ 15047 127
= 15045 15048
+ 3310 2250
+ 15050 1
+ 3313 2255
+ 15052 5
= 15051 15053
imp 15054 5443
imp 15049 15055
imp 99 15056
imp 1104 15057
imp 5395 15058
imp 1982 15059
imp 1980 15060
all 15061
all 15062
all 15063
all 15064
all 15065
all 15066
all 15067
all 15068
spec 12703 1973 12704
spec 15069 1383 15070
spec 15042 0 15071
spec 15006 998 15072
spec 14971 717 15073
spec 14934 0 15074
spec 14902 127 15075
spec 14882 17 15076
spec 14863 5 15077
spec 14845 1 15078
mp 11148 15079 2711
mp 11149 15080 2711
mp 11170 15081 2711
mp 1104 15082 2711
mp 99 15083 2711
mp 14822 15084 2711
mp 14827 15085 2711
intro 15086
+ 13614 11224
+ 15088 5
+ 13617 11228
+ 15090 17
= 15089 15091
+ 13621 11654
+ 15093 5
+ 13625 11658
+ 15095 17
= 15094 15096
+ 13621 11662
+ 15098 5
+ 13625 11665
+ 15100 17
= 15099 15101
subst 15102 1261 0 2711 13644
subst 15097 1265 0 2711 15103
subst 15092 142 0 2711 15104
mp 14827 15087 15105
intro 15106
+ 13302 11683
+ 15108 127
+ 13308 11687
+ 15110 142
= 15109 15111
+ 13659 11693
+ 15113 127
+ 13664 11698
+ 15115 142
= 15114 15116
+ 13670 11706
+ 15118 127
+ 13678 11711
+ 15120 142
= 15119 15121
subst 15122 1261 0 2711 13692
subst 15117 1265 0 2711 15123
subst 15112 142 0 2711 15124
mp 14822 15107 15125
intro 15126
subst 4622 1261 0 2711 13698
subst 11744 1265 0 2711 15128
subst 11733 142 0 2711 15129
mp 11170 15127 15130
intro 15131
= 1531 4201
imp 15133 89
all 15134
imp 15135 89
imp 1356 15136
= 2787 4592
imp 15138 89
all 15139
imp 15140 89
imp 1356 15141
imp 15142 89
imp 15137 15143
imp 15144 89
imp 15145 89
imp 1784 15146
imp 15147 89
= 2764 4592
imp 15149 89
all 15150
imp 15151 89
imp 207 15152
imp 15153 89
imp 15137 15154
imp 15155 89
imp 15156 89
imp 1530 15157
imp 15158 89
subst 15159 1261 0 2711 13720
subst 15148 1265 0 2711 15160
subst 15148 142 0 2711 15161
mp 14817 15132 15162
intro 15163
subst 4584 1261 0 2711 13726
subst 4584 1265 0 2711 15165
subst 2951 142 0 2711 15166
mp 11149 15164 15167
intro 15168
subst 2950 1261 0 2711 13732
subst 11781 1265 0 2711 15170
subst 11780 142 0 2711 15171
mp 11148 15169 15172
intro 15173
subst 11788 1261 0 2711 13740
subst 7892 1265 0 2711 15175
subst 7892 142 0 2711 15176
mp 7885 15174 15177
intro 15178
subst 12376 1261 0 2711 13746
subst 12376 1265 0 2711 15180
subst 12376 142 0 2711 15181
mp 12341 15179 15182
intro 15183
mp 1377 15184 11809
intro 15185
mp 1553 15186 11818
mp 2069 2711 15187
intro 15188
+ 13757 11836
+ 15190 17
+ 13762 11841
+ 15192 127
= 15191 15193
+ 13768 11846
+ 15195 1
+ 13772 11850
+ 15197 5
= 15196 15198
= 1435 0
+ 13777 11866
+ 15201 127
+ 13781 11870
+ 15203 142
= 15202 15204
+ 13786 2230
+ 15206 1
+ 13790 2234
+ 15208 17
= 15207 15209
imp 15210 4416
imp 15205 15211
imp 4624 15212
imp 4623 15213
imp 11864 15214
imp 15200 15215
imp 7884 15216
+ 13801 11898
+ 15218 142
+ 13806 11902
+ 15220 717
= 15219 15221
+ 13812 11907
+ 15223 1
+ 13816 11911
+ 15225 5
= 15224 15226
imp 15227 4465
imp 15222 15228
imp 99 15229
imp 1982 15230
imp 11896 15231
imp 11148 15232
imp 7885 15233
all 15234
+ 13828 11934
+ 15236 17
+ 13833 11938
+ 15238 998
= 15237 15239
+ 13839 11943
+ 15241 1
+ 13843 11947
+ 15243 5
= 15242 15244
imp 15245 4510
imp 15240 15246
imp 99 15247
imp 4764 15248
imp 11932 15249
imp 11780 15250
imp 7892 15251
all 15252
all 15253
+ 13856 11971
+ 15255 17
+ 13861 11975
+ 15257 127
= 15256 15258
+ 13867 11980
+ 15260 1
+ 13871 11984
+ 15262 5
= 15261 15263
imp 15264 4554
imp 15259 15265
imp 99 15266
imp 1104 15267
imp 11969 15268
imp 13270 15269
imp 12341 15270
all 15271
all 15272
all 15273
+ 13885 12007
+ 15275 17
+ 13889 12010
+ 15277 127
= 15276 15278
+ 12062 12015
+ 15280 1
+ 12058 12019
+ 15282 5
= 15281 15283
imp 15284 4982
imp 15279 15285
imp 99 15286
imp 1104 15287
imp 12006 15288
imp 11823 15289
imp 12376 15290
all 15291
all 15292
all 15293
all 15294
imp 14264 5039
imp 15296 89
imp 15297 89
imp 1554 15298
imp 15299 89
+ 4811 356
+ 15301 14942
+ 15302 17
+ 3113 11338
+ 15304 14947
+ 15305 127
= 15303 15306
+ 5064 356
+ 14951 15308
+ 15309 1
+ 3113 2811
+ 14955 15311
+ 15312 5
= 15310 15313
imp 15314 5094
imp 15307 15315
imp 99 15316
imp 1104 15317
imp 15300 15318
imp 1982 15319
imp 12412 15320
all 15321
all 15322
all 15323
all 15324
all 15325
+ 4898 1427
+ 15327 14977
+ 15328 17
+ 3167 3260
+ 15330 14983
+ 15331 127
= 15329 15332
+ 5178 1427
+ 3217 15334
+ 15335 1
+ 3167 5184
+ 3220 15337
+ 15338 5
= 15336 15339
imp 15340 5209
imp 15333 15341
imp 99 15342
imp 1104 15343
imp 5159 15344
imp 1982 15345
imp 5112 15346
all 15347
all 15348
all 15349
all 15350
all 15351
all 15352
spec 15042 1265 15071
spec 15353 0 15354
spec 15326 0 15355
spec 15295 142 15356
spec 15274 127 15357
spec 15254 17 15358
spec 15235 5 15359
spec 15217 1 15360
mp 11822 15361 2711
mp 11823 15362 2711
mp 11833 15363 2711
mp 1104 15364 2711
mp 99 15365 2711
mp 15194 15366 2711
mp 15199 15367 2711
intro 15368
+ 14000 2230
+ 15370 5
+ 14003 2234
+ 15372 17
= 15371 15373
+ 13621 12181
+ 15375 5
+ 13625 12184
+ 15377 17
= 15376 15378
subst 15379 998 0 2711 15103
subst 15374 717 0 2711 15380
mp 15199 15369 15381
intro 15382
+ 13777 12192
+ 15384 127
+ 13781 12195
+ 15386 142
= 15385 15387
+ 14025 11693
+ 15389 127
+ 14028 11698
+ 15391 142
= 15390 15392
subst 15393 998 0 2711 15123
subst 15388 717 0 2711 15394
mp 15194 15383 15395
intro 15396
subst 12225 998 0 2711 15128
subst 12214 717 0 2711 15398
mp 11833 15397 15399
intro 15400
subst 15148 998 0 2711 15160
subst 15148 717 0 2711 15402
mp 14817 15401 15403
intro 15404
subst 4584 998 0 2711 15165
subst 12234 717 0 2711 15406
mp 11823 15405 15407
intro 15408
subst 11803 998 0 2711 15170
subst 7884 717 0 2711 15410
mp 11822 15409 15411
intro 15412
subst 7892 998 0 2711 15175
subst 7892 717 0 2711 15414
mp 7885 15413 15415
intro 15416
subst 12376 998 0 2711 15180
subst 12376 717 0 2711 15418
mp 12341 15417 15419
intro 15420
mp 1405 15421 12255
mp 2069 2711 15422
intro 15423
+ 13757 11177
+ 15425 17
+ 13762 11183
+ 15427 127
= 15426 15428
+ 13289 11846
+ 15430 1
+ 13292 11850
+ 15432 5
= 15431 15433
= 2787 4611
imp 15435 89
all 15436
imp 15437 89
imp 1356 15438
imp 15439 89
imp 13211 15440
imp 15441 89
imp 15442 89
imp 1784 15443
imp 15444 89
+ 13777 11212
+ 15446 127
+ 13781 11219
+ 15448 142
= 15447 15449
+ 13315 2230
+ 15451 1
+ 13319 2234
+ 15453 17
= 15452 15454
imp 15455 4416
imp 15450 15456
imp 4624 15457
imp 4623 15458
imp 15445 15459
imp 14828 15460
imp 7884 15461
= 1531 4664
imp 15463 89
all 15464
imp 15465 89
imp 1356 15466
= 2813 4674
imp 15468 89
all 15469
imp 15470 89
imp 1356 15471
imp 15472 89
imp 15467 15473
imp 15474 89
imp 15475 89
imp 1784 15476
imp 15477 89
+ 13801 11261
+ 15479 142
+ 13806 11267
+ 15481 717
= 15480 15482
+ 13348 11907
+ 15484 1
+ 13352 11911
+ 15486 5
= 15485 15487
imp 15488 4465
imp 15483 15489
imp 99 15490
imp 1982 15491
imp 15478 15492
imp 11822 15493
imp 7885 15494
all 15495
= 1531 4744
imp 15497 89
all 15498
imp 15499 89
imp 1356 15500
= 2836 1988
imp 15502 89
all 15503
imp 15504 89
imp 1356 15505
imp 15506 89
imp 15501 15507
imp 15508 89
imp 15509 89
imp 1784 15510
imp 15511 89
+ 13828 11310
+ 15513 17
+ 13833 11316
+ 15515 998
= 15514 15516
+ 13383 11943
+ 15518 1
+ 13387 11947
+ 15520 5
= 15519 15521
imp 15522 4510
imp 15517 15523
imp 99 15524
imp 4764 15525
imp 15512 15526
imp 7884 15527
imp 7892 15528
all 15529
all 15530
= 1531 4828
imp 15532 89
all 15533
imp 15534 89
imp 1356 15535
= 11340 2004
imp 15537 89
all 15538
imp 15539 89
imp 1356 15540
imp 15541 89
imp 15536 15542
imp 15543 89
imp 15544 89
imp 1784 15545
imp 15546 89
+ 13856 11362
+ 15548 17
+ 13861 11368
+ 15550 127
= 15549 15551
+ 13421 11980
+ 15553 1
+ 13425 11984
+ 15555 5
= 15554 15556
imp 15557 4554
imp 15552 15558
imp 99 15559
imp 1104 15560
imp 15547 15561
imp 7885 15562
imp 12341 15563
all 15564
all 15565
all 15566
= 1531 4916
imp 15568 89
all 15569
imp 15570 89
imp 1356 15571
imp 15572 4929
imp 15573 89
imp 15574 89
imp 1554 15575
imp 15576 89
+ 13885 14909
+ 15578 17
+ 13889 14913
+ 15580 127
= 15579 15581
+ 14917 12015
+ 15583 1
+ 14920 12019
+ 15585 5
= 15584 15586
imp 15587 4982
imp 15582 15588
imp 99 15589
imp 1104 15590
imp 15577 15591
imp 4886 15592
imp 12376 15593
all 15594
all 15595
all 15596
all 15597
spec 15326 717 15355
spec 15598 0 15599
spec 15567 127 15600
spec 15531 17 15601
spec 15496 5 15602
spec 15462 1 15603
mp 11822 15604 2711
mp 11149 15605 2711
mp 12274 15606 2711
mp 1104 15607 2711
mp 99 15608 2711
mp 15429 15609 2711
mp 15434 15610 2711
intro 15611
+ 13614 2230
+ 15613 5
+ 13617 2234
+ 15615 17
= 15614 15616
subst 15617 142 0 2711 15380
mp 15434 15612 15618
intro 15619
+ 13777 11683
+ 15621 127
+ 13781 11687
+ 15623 142
= 15622 15624
subst 15625 142 0 2711 15394
mp 15429 15620 15626
intro 15627
subst 13222 142 0 2711 15398
mp 12274 15628 15629
intro 15630
subst 15148 142 0 2711 15402
mp 14817 15631 15632
intro 15633
subst 2951 142 0 2711 15406
mp 11149 15634 15635
intro 15636
subst 7884 142 0 2711 15410
mp 11822 15637 15638
intro 15639
subst 7892 142 0 2711 15414
mp 7885 15640 15641
intro 15642
subst 12376 142 0 2711 15418
mp 12341 15643 15644
mp 2069 2711 15645
intro 15646
mp 1560 15424 15647
intro 15648
dne 15649
mp 2069 2711 15650
intro 15651
mp 1817 15189 15652
intro 15653
dne 15654
mp 2069 2711 15655
intro 15656
mp 1998 14801 15657
intro 15658
dne 15659
mp 2069 2711 15660
intro 15661
mp 1984 13269 15662
intro 15663
dne 15664
intro 15665
intro 15666
intro 15667
intro 15668
intro 15669
intro 15670
intro 15671
intro 15672
intro 15673
intro 15674
gen 15675
gen 15676
gen 15677
gen 15678
gen 15679
gen 15680
gen 15681
gen 15682
gen 15683
gen 15684
gen 15685
gen 15686
gen 15687
mp 2427 11146 15688
intro 15689
+ 1495 1979
* 1383 15691
* 15692 15691
+ 15693 1
* 1384 717
+ 1262 15695
* 51 15696
* 15697 15696
= 15694 15698
imp 15699 89
all 15700
imp 15701 89
+ 1449 1451
+ 15703 5
= 2 15704
* 1262 142
+ 1423 15706
+ 15707 17
= 15708 1257
+ 15696 127
= 15710 1766
+ 15691 17
= 2 15712
+ 2240 2249
* 1974 15714
* 15715 15714
+ 15716 1
* 2229 998
+ 1384 15718
* 51 15719
* 15720 15719
= 15717 15721
imp 15722 89
all 15723
imp 15724 89
* 6362 127
= 1162 15726
imp 15727 89
all 15728
imp 15729 89
imp 1160 15730
* 3612 5
+ 15732 1
= 15733 4405
imp 15734 89
all 15735
imp 15736 89
imp 207 15737
imp 15738 89
imp 15731 15739
imp 15740 89
imp 15741 89
imp 4397 15742
imp 15743 89
imp 15725 15744
imp 15713 15745
imp 15711 15746
imp 4624 15747
imp 4623 15748
+ 15719 142
= 15750 1759
+ 15714 5
= 2 15752
+ 2385 1977
* 1973 15754
* 15755 15754
+ 15756 1
* 3022 1265
+ 2229 15758
* 51 15759
* 15760 15759
= 15757 15761
imp 15762 89
all 15763
imp 15764 89
= 4418 2260
imp 15766 89
all 15767
imp 15768 89
imp 1560 15769
= 2268 1409
imp 15771 89
all 15772
imp 15773 89
imp 207 15774
imp 15775 89
imp 15770 15776
imp 15777 89
imp 15778 89
imp 4447 15779
imp 15780 89
imp 15765 15781
imp 15753 15782
imp 15751 15783
imp 99 15784
imp 1982 15785
all 15786
+ 15759 17
+ 0 998
= 15788 15789
+ 15754 5
= 2 15791
+ 2960 2948
* 2002 15793
* 15794 15793
+ 15795 1
* 3073 1261
+ 3022 15797
* 51 15798
* 15799 15798
= 15796 15800
imp 15801 89
all 15802
imp 15803 89
* 3078 17
= 1137 15805
imp 15806 89
all 15807
imp 15808 89
imp 984 15809
* 3025 5
+ 15811 1
= 15812 1267
imp 15813 89
all 15814
imp 15815 89
imp 207 15816
imp 15817 89
imp 15810 15818
imp 15819 89
imp 15820 89
imp 1134 15821
imp 15822 89
imp 15804 15823
imp 15792 15824
imp 15790 15825
imp 99 15826
imp 4764 15827
all 15828
all 15829
+ 15798 17
= 15831 1257
+ 15793 5
= 2 15833
+ 2375 1975
* 1990 15835
* 15836 15835
+ 15837 1
* 4864 1383
+ 3073 15839
* 51 15840
* 15841 15840
= 15838 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 2069
imp 15834 15847
imp 15832 15848
imp 99 15849
imp 1104 15850
all 15851
all 15852
all 15853
+ 15840 17
= 15855 1257
+ 15835 5
= 143 15857
+ 1991 2946
* 2716 15859
* 15860 15859
+ 15861 1
* 4954 1974
+ 4864 15863
* 51 15864
* 15865 15864
= 15862 15866
imp 15867 89
all 15868
imp 15869 89
* 3065 17
= 1137 15871
imp 15872 89
all 15873
imp 15874 89
imp 984 15875
= 2764 1148
imp 15877 89
all 15878
imp 15879 89
imp 207 15880
imp 15881 89
imp 15876 15882
imp 15883 89
imp 15884 89
imp 1134 15885
imp 15886 89
imp 15870 15887
imp 15858 15888
imp 15856 15889
imp 99 15890
imp 1104 15891
all 15892
all 15893
all 15894
all 15895
+ 15864 17
= 15897 1257
* 5179 998
+ 15899 1
* 5064 1973
+ 4954 15901
* 51 15902
* 15903 15902
= 15900 15904
imp 15905 89
all 15906
imp 15907 89
= 1137 4448
imp 15909 89
all 15910
imp 15911 89
imp 984 15912
= 4454 1148
imp 15914 89
all 15915
imp 15916 89
imp 207 15917
imp 15918 89
imp 15913 15919
imp 15920 89
imp 15921 89
imp 1134 15922
imp 15923 89
imp 15908 15924
imp 1260 15925
imp 15898 15926
imp 99 15927
imp 1104 15928
all 15929
all 15930
all 15931
all 15932
all 15933
* 5184 998
+ 15935 1
= 15936 1267
imp 15937 89
all 15938
imp 15939 89
= 4499 1148
imp 15941 89
all 15942
imp 15943 89
imp 207 15944
imp 15945 89
imp 4498 15946
imp 15947 89
imp 15948 89
imp 1134 15949
imp 15950 89
imp 15940 15951
imp 1260 15952
imp 1258 15953
imp 99 15954
imp 1104 15955
all 15956
all 15957
all 15958
all 15959
all 15960
all 15961
spec 1304 1261 2711
spec 15962 15707 15963
spec 15934 15703 15964
spec 15896 0 15965
spec 15854 127 15966
spec 15830 17 15967
spec 15787 5 15968
spec 15749 1 15969
mp 1104 15970 2711
mp 99 15971 2711
= 15710 8170
* 13316 0
* 13320 717
+ 15974 15975
+ 1429 15976
= 15977 1
+ 0 2350
+ 0 15976
= 15980 2
= 15976 1
+ 0 2310
+ 0 15975
= 15984 2
= 15975 1
= 15975 3544
= 13320 1
+ 0 1427
+ 0 2239
= 15990 2
spec 49 998 2711
refl 15989
law 15993
subst 15991 1427 0 15992 15994
+ 1 2239
= 13320 15996
refl 2309
law 15998
subst 15997 1428 0 7915 15999
subst 15988 15989 1645 15995 16000
subst 15988 1645 0 8797 16001
refl 2310
law 16003
subst 15987 2309 0 16002 16004
subst 15986 1443 0 7699 16005
refl 15983
law 16007
subst 15985 2310 0 16006 16008
+ 1 15975
= 15976 16010
= 15974 1
* 4076 0
mul0 4076
law 16014
= 15974 11059
= 13316 1
+ 0 4076
spec 3 4076 2711
+ 0 1262
+ 0 1384
= 16021 2
refl 16020
law 16023
subst 16022 1262 4076 4116 16024
= 13316 4120
refl 2311
law 16027
subst 16026 356 0 11058 16028
subst 16017 16020 16018 16025 16029
subst 16017 16018 4076 16019 16030
refl 2312
law 16032
subst 16016 2311 4076 16031 16033
subst 16012 16013 0 16015 16034
refl 2350
law 16036
subst 16011 2312 0 16035 16037
subst 15982 15983 1645 16009 16038
subst 15982 1645 0 8797 16039
refl 15979
law 16041
subst 15981 2350 0 16040 16042
+ 1 15976
= 15977 16044
= 1429 1
= 1429 13061
refl 1573
law 16048
subst 16047 1435 0 7732 16049
subst 16046 13055 1645 13060 16050
subst 16046 1645 0 8797 16051
refl 2351
law 16053
subst 16045 1573 0 16052 16054
subst 15978 15979 1645 16043 16055
subst 15978 1645 0 8797 16056
+ 15977 142
= 9572 16058
* 13320 0
* 13316 717
+ 16060 16061
+ 1425 16062
= 16063 1
* 142 4076
+ 16065 8377
= 1 15696
= 15696 1
+ 8377 16065
+ 4076 1
+ 1 4076
= 16070 16071
spec 15 8377 2711
spec 16072 16065 16073
+ 8377 15706
+ 4076 15695
= 16076 16070
= 15695 1
* 4076 142
* 4077 717
= 16080 1
* 998 3839
* 1265 3841
= 16083 1
* 6654 1261
* 8377 1
* 717 2614
= 16086 16087
spec 3498 998 3499
spec 16088 1261 16089
* 1231 1261
* 1423 1383
= 16092 3601
spec 8005 142 8006
refl 16091
law 16095
subst 16093 1231 6654 16094 16096
= 1 16092
* 1423 1
* 1265 720
= 16099 16100
* 1279 1
* 1261 59
= 16102 16103
all 16104
spec 86 998 2711
spec 16105 142 16106
spec 16101 1261 16107
subst 16098 16091 16082 16108 16096
subst 16084 16091 16085 16097 16109
subst 16084 16085 16065 16090 16110
* 998 2598
* 1265 1411
= 16113 2614
refl 16112
law 16115
subst 16114 2598 3839 3850 16116
* 4077 1
* 1265 3588
= 16118 16119
spec 16105 1261 16106
spec 16120 142 16121
subst 16081 16112 16082 16117 16122
subst 16081 16082 16065 16111 16123
= 15695 3544
refl 15706
law 16126
subst 16125 1262 4076 4116 16127
subst 16078 16079 16065 16124 16128
refl 16075
law 16130
subst 16077 15706 16065 16129 16131
+ 1 15695
= 15696 16133
spec 6102 717 6103
refl 15707
law 16136
subst 16134 1423 8377 16135 16137
subst 16068 16075 16069 16132 16138
subst 16068 16069 16066 16074 16139
subst 16067 15707 16066 16140 16137
+ 8377 2347
+ 4076 16062
= 16143 16070
= 16062 1
+ 0 16065
spec 3 16065 2711
+ 0 2316
+ 0 16061
= 16149 2
= 16061 1
= 16061 3544
refl 2316
law 16153
subst 16152 2311 4076 16031 16154
subst 16151 16079 16065 16124 16155
refl 16148
law 16157
subst 16150 2316 16065 16156 16158
+ 1 16061
= 16062 16160
= 16060 1
= 16060 11059
refl 2317
law 16164
subst 16163 2309 0 16002 16165
subst 16162 356 0 11058 16166
refl 2347
law 16168
subst 16161 2317 0 16167 16169
subst 16145 16148 16146 16159 16170
subst 16145 16146 16065 16147 16171
refl 16142
law 16173
subst 16144 2347 16065 16172 16174
+ 1 16062
= 16063 16176
= 1425 1
+ 8377 0
add0 8377
law 16180
+ 8377 356
+ 4076 356
= 16183 16070
refl 16182
law 16185
subst 16184 356 0 11058 16186
= 1425 12751
refl 1577
law 16189
subst 16188 1423 8377 16135 16190
subst 16178 16182 16179 16187 16191
subst 16178 16179 8377 16181 16192
refl 2348
law 16194
subst 16177 1577 8377 16193 16195
subst 16064 16142 16069 16175 16196
subst 16064 16069 16066 16074 16197
subst 16064 16066 15707 16141 16198
subst 16059 2348 15707 16199 2711
subst 15973 2351 0 16057 16200
mp 15709 15972 16201
= 1217 42
+ 356 1495
+ 1979 356
+ 16204 16205
= 16206 1
+ 7934 6110
= 1 15691
= 15691 1
+ 7934 1451
+ 3584 1979
= 16212 8065
spec 8005 717 8006
refl 16211
law 16215
subst 16213 1451 6110 16214 16216
+ 1 1979
= 15691 16218
spec 6102 142 6103
refl 15703
law 16221
subst 16219 1449 7934 16220 16222
subst 16210 16211 16208 16217 16223
subst 16209 15703 16208 16224 16222
+ 7934 1583
+ 3584 16205
= 16227 8065
= 16205 1
+ 6110 0
add0 6110
law 16231
+ 6110 356
+ 5991 356
+ 5991 1
= 16234 16235
refl 16233
law 16237
subst 16236 356 0 11058 16238
= 16205 12751
refl 1583
law 16241
subst 16240 1451 6110 16214 16242
subst 16229 16233 16230 16239 16243
subst 16229 16230 6110 16232 16244
refl 16226
law 16246
subst 16228 1583 6110 16245 16247
+ 1 16205
= 16206 16249
= 16204 1
+ 0 7934
spec 3 7934 2711
+ 0 1449
+ 0 1495
= 16255 2
refl 16254
law 16257
subst 16256 1449 7934 16220 16258
+ 1 1495
= 16204 16260
refl 1582
law 16262
subst 16261 356 0 11058 16263
subst 16251 16254 16252 16259 16264
subst 16251 16252 7934 16253 16265
refl 1584
law 16267
subst 16250 1582 7934 16266 16268
subst 16207 16226 16208 16248 16269
subst 16207 16208 15703 16225 16270
+ 16206 17
= 13 16272
+ 1428 1435
+ 1427 1434
+ 16274 16275
= 16276 1
+ 0 1587
+ 0 16275
= 16279 2
= 16275 1
= 13055 2
mul0 998
law 16283
refl 14610
law 16285
subst 16282 1445 0 16284 16286
+ 1 1434
= 16275 16288
refl 1587
law 16290
subst 16289 1435 0 7732 16291
subst 16281 14610 1645 16287 16292
subst 16281 1645 0 8797 16293
refl 16278
law 16295
subst 16280 1587 0 16294 16296
+ 1 16275
= 16276 16298
= 16274 1
+ 0 1443
+ 0 1435
= 16302 2
refl 16301
law 16304
subst 16303 1443 0 7699 16305
= 16274 7703
refl 1586
law 16308
subst 16307 1434 0 12960 16309
subst 16300 16301 1645 16306 16310
subst 16300 1645 0 8797 16311
refl 1588
law 16313
subst 16299 1586 0 16312 16314
subst 16277 16278 1645 16297 16315
subst 16277 1645 0 8797 16316
subst 16273 1588 0 16317 2711
subst 16203 1584 15703 16271 16318
mp 15705 16202 16319
* 2229 1261
+ 16321 1
= 16322 4611
imp 16323 89
all 16324
imp 16325 89
= 15733 1267
imp 16327 89
all 16328
imp 16329 89
+ 1463 2249
* 1974 16331
* 16332 16331
+ 16333 1
* 2229 5
+ 1384 16335
* 51 16336
* 16337 16336
= 16334 16338
imp 16339 89
all 16340
imp 16341 89
imp 16330 16342
imp 16326 16343
* 3022 1383
+ 16345 1
= 16346 4674
imp 16347 89
all 16348
imp 16349 89
= 2268 1324
imp 16351 89
all 16352
imp 16353 89
+ 3612 1456
* 1973 16355
* 16356 16355
+ 16357 1
* 3022 5
+ 3053 16359
* 51 16360
* 16361 16360
= 16358 16362
imp 16363 89
all 16364
imp 16365 89
imp 16354 16366
imp 16350 16367
all 16368
* 3133 127
+ 16370 1
= 16371 1988
imp 16372 89
all 16373
imp 16374 89
= 15812 1324
imp 16376 89
all 16377
imp 16378 89
+ 2266 820
* 2002 16380
* 16381 16380
+ 16382 1
* 3133 5
+ 2259 16384
* 51 16385
* 16386 16385
= 16383 16387
imp 16388 89
all 16389
imp 16390 89
imp 16379 16391
imp 16375 16392
all 16393
all 16394
* 3128 127
+ 16396 1
= 16397 1148
imp 16398 89
all 16399
imp 16400 89
= 2058 1324
imp 16402 89
all 16403
imp 16404 89
* 1990 1306
* 16406 1306
+ 16407 1
* 3128 5
+ 161 16409
* 51 16410
* 16411 16410
= 16408 16412
imp 16413 89
all 16414
imp 16415 89
imp 16405 16416
imp 16401 16417
all 16418
all 16419
all 16420
spec 2345 1261 2711
spec 16421 1265 16422
spec 16395 998 16423
spec 16369 717 16424
spec 16344 142 16425
* 2233 0
= 1531 16427
imp 16428 89
all 16429
imp 16430 89
imp 1356 16431
= 15733 4611
imp 16433 89
all 16434
imp 16435 89
imp 207 16436
imp 16437 89
imp 16432 16438
imp 16439 89
imp 16440 89
imp 1530 16441
imp 16442 89
imp 16443 16436
* 11215 0
= 1531 16445
imp 16446 89
all 16447
imp 16448 89
imp 1356 16449
imp 207 16354
imp 16451 89
imp 16450 16452
imp 16453 89
imp 16454 89
imp 1530 16455
imp 16456 89
imp 16457 16354
all 16458
spec 1551 1261 2711
spec 16459 1265 16460
spec 16444 998 16461
mp 1824 16462 2711
mp 1699 16426 16463
imp 207 16330
imp 16465 89
imp 16432 16466
imp 16467 89
imp 16468 89
imp 1530 16469
imp 16470 89
imp 16471 16330
spec 16459 717 16460
spec 16472 142 16473
mp 1572 16474 2711
mp 1565 16464 16475
mp 15702 16320 16476
intro 16477
intro 16478
intro 16479
intro 16480
intro 16481
intro 16482
gen 16483
gen 16484
gen 16485
gen 16486
gen 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 2371 15690 16492
intro 16493
* 1148 1145
* 1235 1324
+ 16495 16496
+ 1331 16497
+ 16498 1
+ 1336 16497
= 16499 16500
imp 16501 89
all 16502
imp 16503 89
+ 1138 872
* 998 16505
* 16506 16505
+ 16507 5
+ 16508 1
+ 1234 6638
* 51 16510
* 16511 16510
+ 16512 5
= 16509 16513
imp 16514 89
all 16515
imp 16516 89
+ 16507 1
= 16518 16512
imp 16519 89
all 16520
imp 16521 89
imp 16517 16522
* 753 1
* 1136 16524
* 2099 2714
+ 16525 16526
+ 2603 1981
* 1265 16528
* 16529 16528
+ 16530 5
+ 16531 1
= 16532 18
imp 16533 89
all 16534
imp 16535 89
+ 16530 1
= 16537 17
imp 16538 89
all 16539
imp 16540 89
imp 16536 16541
all 16542
+ 163 2646
* 51 16544
* 16545 16544
+ 342 69
* 142 16547
* 16548 16547
spec 181 16549 2711
spec 16543 16546 16550
spec 16523 16527 16551
+ 16496 16495
+ 16553 1331
+ 16554 1
= 16555 16500
imp 16556 89
all 16557
imp 16558 89
= 16499 16554
imp 16560 89
all 16561
imp 16562 89
* 4405 1241
* 1232 1136
+ 16564 16565
+ 16507 16566
+ 16567 1
+ 16565 16564
+ 16569 16507
= 16568 16570
imp 16571 89
all 16572
imp 16573 89
+ 16570 1
= 16575 5
imp 16576 89
all 16577
imp 16578 89
= 16568 5
imp 16580 89
all 16581
imp 16582 89
imp 16579 16583
imp 16574 16584
+ 16546 16527
* 1409 1676
* 1669 1148
+ 16587 16588
+ 16530 16589
+ 16590 1
= 16591 17
imp 16592 89
all 16593
imp 16594 89
= 16591 5
imp 16596 89
all 16597
imp 16598 89
imp 123 16599
imp 16595 16600
all 16601
+ 16526 16525
+ 16603 16549
+ 16549 16527
spec 140 16605 2711
spec 16602 16604 16606
spec 16585 16586 16607
= 16605 16604
= 16498 1
imp 16610 16583
spec 125 16605 2711
spec 16611 16604 16612
* 127 6664
* 1 16614
* 1 16615
* 5 7166
* 1 16617
* 5 9007
* 5 16619
+ 16620 16620
+ 16618 16621
+ 16618 16622
+ 16616 16623
+ 16616 16624
= 1 16554
= 16554 1
+ 16616 16620
+ 16618 16620
+ 16618 16629
+ 16616 16630
+ 16628 16631
* 142 5989
* 5 16633
* 5 16634
* 17 6649
+ 16635 16636
* 17 6842
* 5 16638
+ 16639 16636
+ 16639 16640
+ 16635 16641
+ 16637 16642
= 16643 1
+ 16620 16631
+ 16616 16645
+ 16636 16642
+ 16635 16647
+ 16635 1
= 16648 16649
= 16647 1
+ 16620 16630
+ 16616 16652
+ 16636 16641
+ 16635 16654
= 16655 16649
= 16654 1
+ 16620 16629
+ 16618 16658
+ 16636 16640
+ 16639 16660
+ 16639 1
= 16661 16662
+ 16636 16662
+ 16636 1
+ 16639 16665
= 16664 16666
* 127 6655
* 127 16668
+ 16669 8
+ 16669 1
+ 5 16671
= 16670 16672
all 16673
spec 34 16620 2711
spec 16674 16618 16675
spec 16667 16620 16676
refl 16659
law 16678
subst 16663 16658 16622 16677 16679
spec 16667 16629 16676
subst 16657 16659 16623 16680 16681
refl 16653
law 16683
subst 16656 16652 16623 16682 16684
+ 16636 16649
+ 16635 16665
= 16686 16687
spec 16674 16616 16675
spec 16688 16630 16689
subst 16651 16653 16624 16685 16690
refl 16646
law 16692
subst 16650 16645 16624 16691 16693
+ 16637 1
= 16695 16687
* 717 6110
* 17 16697
* 17 16698
+ 16699 5
+ 16700 1
+ 16699 8
= 16701 16702
all 16703
spec 23 16616 2711
spec 16704 16620 16705
spec 16696 16631 16706
subst 16644 16646 16625 16694 16707
+ 16628 16549
+ 16637 1331
= 16710 16695
= 1331 1
* 1 6664
* 5 1017
+ 16713 16714
* 16715 9208
+ 6849 6658
* 16717 9211
= 16718 1
+ 16616 16618
+ 16720 16629
+ 16635 16639
+ 16722 1
+ 16635 16662
= 16723 16724
spec 16704 16618 16705
spec 16725 16629 16726
* 16713 9208
* 16714 9208
+ 16728 16729
* 6849 9211
* 6658 9211
+ 16731 16732
= 16733 1
+ 16720 16729
+ 16722 16732
= 16736 16723
= 16732 1
* 16714 6747
* 16714 2108
+ 16739 16740
* 6658 6845
* 6658 1022
+ 16742 16743
= 16744 1
+ 16618 16740
+ 16639 16743
= 16747 16662
= 16743 1
* 1017 2108
* 5 16750
* 17 6778
= 16752 70
= 6778 1
* 17 16714
= 6659 1
* 2108 1017
spec 9017 1017 9018
* 69 1017
* 1 6647
= 6675 16760
refl 16759
law 16762
subst 16761 69 2108 9024 16763
= 1 6675
spec 9030 1017 9031
subst 16765 16759 16755 16766 16763
subst 16756 16759 16757 16764 16767
subst 16756 16757 16619 16758 16768
* 17 2109
= 6782 342
= 6781 1
* 5 161
= 6787 70
refl 16773
law 16775
subst 16774 161 1017 7062 16776
* 6845 17
spec 6980 17 6981
* 751 17
= 6799 6747
refl 16780
law 16782
subst 16781 751 6845 6929 16783
= 1 6799
spec 6992 17 6993
subst 16785 16780 2109 16786 16783
subst 16772 16780 16778 16784 16787
subst 16772 16778 16773 16779 16788
subst 16772 16773 16714 16777 16789
refl 16770
law 16791
subst 16771 2109 16714 16790 16792
spec 7056 2108 7057
subst 16754 16770 16755 16793 16794
subst 16754 16755 16619 16769 16795
refl 16751
law 16797
subst 16753 16750 16619 16796 16798
* 6658 1
* 17 7054
= 16800 16801
spec 6861 1017 6862
spec 16802 2108 16803
subst 16749 16751 16620 16799 16804
refl 16746
law 16806
subst 16748 16740 16620 16805 16807
+ 1 16743
= 16744 16809
= 16742 1
* 1 7166
* 5 16812
* 17 6843
= 16814 1
* 64 7166
spec 8942 7166 8943
* 59 7166
* 69 6842
* 1 6842
= 16819 16820
refl 16818
law 16822
subst 16821 59 64 8978 16823
= 1 16819
spec 84 7166 9291
subst 16825 16818 16813 16826 16823
subst 16815 16818 16816 16824 16827
subst 16815 16816 16618 16817 16828
* 1017 6747
* 5 16830
* 17 6846
= 16832 70
= 6846 1
* 17 16713
= 6850 1
* 7029 6664
spec 9103 6664 9104
* 70 6664
* 1 5989
= 6865 16840
refl 16839
law 16842
subst 16841 70 7029 9109 16843
= 1 6865
spec 6860 6664 9114
subst 16845 16839 16835 16846 16843
subst 16836 16839 16837 16844 16847
subst 16836 16837 16812 16838 16848
* 142 6747
* 17 16850
= 6882 342
= 6881 1
= 6887 59
refl 6827
law 16855
subst 16854 872 6664 6961 16856
* 6679 127
spec 7511 127 7512
* 753 127
= 6901 6679
refl 16860
law 16862
subst 16861 753 6679 7517 16863
= 1 6901
spec 6692 127 7522
subst 16865 16860 16850 16866 16863
subst 16853 16860 16858 16864 16867
subst 16853 16858 6827 16859 16868
subst 16853 6827 16713 16857 16869
refl 16851
law 16871
subst 16852 16850 16713 16870 16872
spec 7056 6747 7057
subst 16834 16851 16835 16873 16874
subst 16834 16835 16812 16849 16875
refl 16831
law 16877
subst 16833 16830 16812 16876 16878
spec 16802 6747 16803
subst 16811 16831 16813 16879 16880
subst 16811 16813 16618 16829 16881
refl 16741
law 16883
subst 16810 16739 16618 16882 16884
subst 16745 16746 16629 16808 16885
* 6658 9323
+ 16742 16800
= 16887 16888
* 6660 8
* 6660 5
* 6660 1
+ 16891 16892
= 16890 16893
all 16894
spec 74 16714 2711
spec 16895 6747 16896
spec 16889 2108 16897
subst 16738 16741 16629 16886 16898
refl 16735
law 16900
subst 16737 16729 16629 16899 16901
+ 1 16732
= 16733 16903
= 16731 1
* 16713 6747
* 16713 2108
+ 16906 16907
* 6849 6845
* 6849 1022
+ 16909 16910
= 16911 1
+ 16616 16907
+ 16635 16910
= 16914 16649
= 16910 1
* 6664 2108
* 1 16917
* 5989 1022
* 5 16919
= 16920 59
= 16919 1
* 127 16714
* 142 6658
= 16924 1
* 5 7168
* 17 6946
= 16927 70
refl 16926
law 16929
subst 16928 7168 7166 7181 16930
* 2104 1017
spec 6857 1017 6863
* 163 1017
* 161 6647
= 16935 16760
refl 16934
law 16937
subst 16936 163 2104 6869 16938
= 1 16935
spec 6875 1017 6876
subst 16940 16934 16923 16941 16938
subst 16925 16934 16932 16939 16942
subst 16925 16932 16926 16933 16943
subst 16925 16926 16617 16931 16944
* 127 2109
* 142 6781
= 16947 753
refl 16946
law 16949
subst 16948 2109 16714 16790 16950
spec 6955 2108 6956
subst 16922 16946 16923 16951 16952
subst 16922 16923 16617 16945 16953
refl 16918
law 16955
subst 16921 16917 16617 16954 16956
* 6849 1
* 5 6953
= 16958 16959
spec 85 6664 7414
spec 16960 2108 16961
subst 16916 16918 16618 16957 16962
refl 16913
law 16964
subst 16915 16907 16618 16963 16965
+ 1 16910
= 16911 16967
= 16909 1
* 6664 6747
* 1 16970
* 5989 6845
* 5 16972
= 16973 59
= 16972 1
* 127 16713
* 142 6849
= 16977 1
* 6747 6664
spec 9152 6664 9153
* 342 6664
* 751 5989
= 16982 16840
refl 16981
law 16984
subst 16983 342 6747 9145 16985
= 1 16982
spec 6670 6664 9161
subst 16987 16981 16976 16988 16985
subst 16978 16981 16979 16986 16989
subst 16978 16979 16615 16980 16990
* 127 16850
* 142 6881
= 16993 753
refl 16992
law 16995
subst 16994 16850 16713 16870 16996
spec 6955 6747 6956
subst 16975 16992 16976 16997 16998
subst 16975 16976 16615 16991 16999
refl 16971
law 17001
subst 16974 16970 16615 17000 17002
spec 16960 6747 16961
subst 16969 16971 16616 17003 17004
refl 16908
law 17006
subst 16968 16906 16616 17005 17007
subst 16912 16913 16720 16966 17008
* 6849 9323
+ 16909 16958
= 17010 17011
* 6851 8
* 6851 5
* 6851 1
+ 17014 17015
= 17013 17016
all 17017
spec 74 16713 2711
spec 17018 6747 17019
spec 17012 2108 17020
subst 16905 16908 16720 17009 17021
refl 16730
law 17023
subst 16904 16728 16720 17022 17024
subst 16734 16735 16721 16902 17025
* 16717 1
+ 16958 16800
= 17027 17028
+ 6851 5
* 17030 1
+ 17015 59
= 17031 17032
all 17033
spec 80 16713 2711
spec 17034 16714 17035
spec 17029 9208 17036
subst 16719 16730 16721 17026 17037
subst 16719 16721 16631 16727 17038
* 16715 16547
* 16717 1306
= 17041 17027
= 1306 1
+ 6747 69
+ 6845 820
= 17045 9323
refl 17044
law 17047
subst 17046 69 2108 9024 17048
+ 1 820
= 1306 17050
refl 16547
law 17052
subst 17051 342 6747 9145 17053
subst 17043 17044 9208 17049 17054
refl 17040
law 17056
subst 17042 16547 9208 17055 17057
* 1 1306
= 1331 17059
= 1330 1
* 142 9208
* 717 9211
= 17063 1
+ 16850 2109
+ 6881 6781
= 17066 1
+ 16713 2109
+ 6849 6781
+ 6849 1
= 17069 17070
refl 17068
law 17072
subst 17071 2109 16714 16790 17073
+ 1 6781
= 17066 17075
refl 17065
law 17077
subst 17076 16850 16713 16870 17078
subst 17067 17068 16715 17074 17079
* 717 9323
+ 6881 720
= 17081 17082
spec 8314 6747 8315
spec 17083 2108 17084
subst 17064 17065 16715 17080 17085
= 1330 720
refl 16548
law 17088
subst 17087 16547 9208 17055 17089
subst 17061 17062 16715 17086 17090
refl 16549
law 17092
subst 17060 16548 16715 17091 17093
subst 16712 17040 16716 17058 17094
subst 16712 16716 16631 17039 17095
refl 16709
law 17097
subst 16711 16549 16631 17096 17098
+ 1 1331
= 16554 17100
= 16553 1
+ 16620 16616
+ 1 16636
= 16665 17104
spec 15 16620 2711
spec 17105 16616 17106
+ 16620 16525
+ 16636 16495
= 17109 16665
= 16495 1
* 1 6679
* 6577 17112
* 5 6893
* 6583 17114
= 17115 1
* 1 16713
* 127 17117
* 5 6849
* 142 17119
= 17120 1
* 1 16976
* 5 16977
= 17123 59
refl 17122
law 17125
subst 17124 16976 16615 16991 17126
* 6747 16713
spec 9152 16713 9153
* 342 16713
* 751 6849
* 1 6849
= 17131 17132
refl 17130
law 17134
subst 17133 342 6747 9145 17135
= 1 17131
spec 6670 16713 9161
subst 17137 17130 17118 17138 17135
subst 17121 17130 17128 17136 17139
subst 17121 17128 17122 17129 17140
subst 17121 17122 16616 17127 17141
* 127 17112
* 127 17143
* 142 17114
* 142 17145
= 17146 753
= 17145 1
* 127 6679
* 1 17149
* 142 6893
* 5 17151
= 17152 59
= 17151 1
* 6747 142
spec 9152 142 9153
* 342 142
* 751 717
= 17158 3544
refl 17157
law 17160
subst 17159 342 6747 9145 17161
= 1 17158
spec 6670 142 9161
subst 17163 17157 17149 17164 17161
subst 17154 17157 17155 17162 17165
subst 17154 17155 16713 17156 17166
refl 17150
law 17168
subst 17153 17149 16713 17167 17169
* 6747 6679
spec 9152 6679 9153
* 342 6679
* 751 6893
* 1 6893
= 17174 17175
refl 17173
law 17177
subst 17176 342 6747 9145 17178
= 1 17174
spec 6670 6679 9161
subst 17180 17173 17143 17181 17178
subst 17148 17173 17171 17179 17182
subst 17148 17171 17150 17172 17183
subst 17148 17150 17117 17170 17184
refl 17144
law 17186
subst 17147 17143 17117 17185 17187
* 6583 1
* 142 753
= 17189 17190
spec 6693 127 6694
spec 17191 17112 17192
subst 17116 17144 17118 17188 17193
subst 17116 17118 16616 17142 17194
* 6577 16524
* 6583 1145
= 17197 17189
= 1145 1
* 6679 1
* 6893 5
= 17201 1
* 1 753
* 5 718
= 17204 59
refl 17203
law 17206
subst 17205 753 6679 7517 17207
spec 7511 1 7512
subst 17202 17203 17112 17208 17209
= 1145 64
refl 16524
law 17212
subst 17211 753 6679 7517 17213
subst 17199 17200 17112 17210 17214
refl 17196
law 17216
subst 17198 16524 17112 17215 17217
* 1 1145
= 16495 17219
= 1148 6679
spec 56 127 2711
refl 1136
law 17223
subst 17221 1135 127 17222 17224
refl 16525
law 17226
subst 17220 1136 6577 17225 17227
subst 17111 17196 17113 17218 17228
subst 17111 17113 16616 17195 17229
refl 17108
law 17231
subst 17110 16525 16616 17230 17232
+ 1 16495
= 16553 17234
= 16496 1
* 9007 377
* 6648 478
= 17238 1
* 5 16714
* 17 17240
* 17 6658
* 127 17242
= 17243 1
* 5 16755
* 17 6659
= 17246 70
refl 17245
law 17248
subst 17247 16755 16619 16769 17249
* 2108 16714
spec 9017 16714 9018
* 69 16714
* 820 6658
* 1 6658
= 17254 17255
refl 17253
law 17257
subst 17256 69 2108 9024 17258
= 1 17254
spec 9030 16714 9031
subst 17260 17253 17241 17261 17258
subst 17244 17253 17251 17259 17262
subst 17244 17251 17245 17252 17263
subst 17244 17245 16620 17250 17264
* 1017 377
* 17 17266
* 6647 478
* 127 17268
= 17269 342
= 17268 1
* 17 9091
* 17 1012
* 127 17273
= 17274 1
* 17 6845
* 5 17276
* 17 6706
= 17278 70
= 6706 1
* 2108 142
spec 9017 142 9018
* 69 142
= 6712 3544
refl 17283
law 17285
subst 17284 69 2108 9024 17286
= 1 6712
spec 9030 142 9031
subst 17288 17283 17276 17289 17286
subst 17280 17283 17281 17287 17290
subst 17280 17281 16714 17282 17291
refl 17277
law 17293
subst 17279 17276 16714 17292 17294
* 2108 6845
spec 9017 6845 9018
* 69 6845
* 820 1012
* 1 1012
= 17299 17300
refl 17298
law 17302
subst 17301 69 2108 9024 17303
= 1 17299
spec 9030 6845 9031
subst 17305 17298 17272 17306 17303
subst 17275 17298 17296 17304 17307
subst 17275 17296 17277 17297 17308
subst 17275 17277 17240 17295 17309
* 17 9138
* 717 478
* 127 17312
= 17313 342
= 17312 1
* 17 1138
= 17316 70
refl 9143
law 17318
subst 17317 751 6845 6929 17319
* 6845 5
spec 6980 5 6981
= 1139 7029
refl 2428
law 17324
subst 17323 751 6845 6929 17325
= 1 1139
spec 6992 5 6993
subst 17327 2428 9138 17328 17325
subst 17315 2428 17321 17326 17329
subst 17315 17321 9143 17322 17330
subst 17315 9143 9091 17320 17331
refl 17311
law 17333
subst 17314 9138 9091 17332 17334
spec 7056 377 7057
subst 17271 17311 17272 17335 17336
subst 17271 17272 17240 17310 17337
refl 17267
law 17339
subst 17270 17266 17240 17338 17340
* 6648 1
* 127 7054
= 17342 17343
spec 6671 1017 6672
spec 17344 377 17345
subst 17239 17267 17241 17341 17346
subst 17239 17241 16620 17265 17347
* 9007 2714
* 6648 1324
= 17350 17342
= 1324 7029
spec 56 5 2711
refl 2714
law 17354
subst 17352 2713 5 17353 17355
refl 17349
law 17357
subst 17351 2714 377 17356 17358
* 1 1324
= 16496 17360
= 1235 1
* 1017 17
= 6757 1
= 6750 342
refl 9060
law 17366
subst 17365 161 1017 7062 17367
spec 7056 17 7057
subst 17364 9060 9007 17368 17369
= 1235 6747
refl 2099
law 17372
subst 17371 161 1017 7062 17373
subst 17362 17363 9007 17370 17374
refl 16526
law 17376
subst 17361 2099 9007 17375 17377
subst 17236 17349 17237 17359 17378
subst 17236 17237 16620 17348 17379
refl 16603
law 17381
subst 17235 16526 16620 17380 17382
subst 17102 17108 17103 17233 17383
subst 17102 17103 16628 17107 17384
refl 16604
law 17386
subst 17101 16603 16628 17385 17387
subst 16627 16709 16632 17099 17388
subst 16627 16632 16625 16708 17389
subst 16626 16604 16625 17390 17387
+ 16631 16628
+ 16642 16637
= 17393 1
+ 16630 16628
+ 16616 17395
+ 16641 16637
+ 16635 17397
= 17398 16649
= 17397 1
+ 16616 16622
+ 16618 17401
+ 16639 16649
= 17403 16724
* 142 6110
* 127 17405
* 17 17406
+ 17407 8
+ 17407 1
+ 5 17409
= 17408 17410
all 17411
spec 34 16618 2711
spec 17412 16616 17413
spec 17404 16622 17414
+ 16629 16628
+ 16618 17416
+ 16640 16637
+ 16639 17418
= 17419 16662
= 17418 1
+ 16616 16621
+ 16618 17422
spec 17404 16621 17414
+ 16620 16628
+ 16618 17425
+ 16636 16637
+ 16639 17427
= 17428 16662
spec 16688 16620 16689
refl 17426
law 17431
subst 17429 17425 17422 17430 17432
+ 16640 1
= 17434 16666
+ 17407 5
+ 17436 1
= 17437 17408
all 17438
spec 23 16618 2711
spec 17439 16620 17440
spec 17435 16628 17441
subst 17421 17426 17423 17433 17442
subst 17421 17423 17401 17424 17443
refl 17417
law 17445
subst 17420 17416 17401 17444 17446
+ 16641 1
+ 16639 17434
= 17448 17449
spec 17439 16629 17440
spec 17450 16628 17451
subst 17400 17417 17402 17447 17452
subst 17400 17402 16624 17415 17453
refl 17396
law 17455
subst 17399 17395 16624 17454 17456
+ 16642 1
+ 16635 17448
= 17458 17459
spec 16704 16630 16705
spec 17460 16628 17461
subst 17394 17396 16625 17457 17462
+ 16631 16527
+ 16642 16497
= 17465 17458
= 16497 1
+ 16616 16526
+ 16635 16496
= 17469 16649
refl 17468
law 17471
subst 17470 16526 16620 17380 17472
+ 1 16496
= 16497 17474
refl 16527
law 17476
subst 17475 16525 16616 17230 17477
subst 17467 17468 16628 17473 17478
refl 17464
law 17480
subst 17466 16527 16628 17479 17481
+ 1 16497
= 16498 17483
refl 16605
law 17485
subst 17484 16549 16631 17096 17486
subst 16610 17464 17392 17482 17487
subst 16610 17392 16625 17463 17488
subst 16610 16625 16604 17391 17489
mp 16609 16613 17490
mp 16563 16608 17491
* 1235 1145
* 1148 1324
+ 17493 17494
+ 17495 1331
+ 17496 1
= 17497 16500
imp 17498 89
all 17499
imp 17500 89
= 16555 17496
imp 17502 89
all 17503
imp 17504 89
* 1232 1241
* 4405 1136
+ 17506 17507
+ 17508 16507
= 16575 17509
imp 17510 89
all 17511
imp 17512 89
+ 17509 1
= 17514 5
imp 17515 89
all 17516
imp 17517 89
imp 17518 16579
imp 17513 17519
+ 16588 16587
+ 17521 16530
+ 17522 1
= 17523 17
imp 17524 89
all 17525
imp 17526 89
= 17523 5
imp 17528 89
all 17529
imp 17530 89
imp 123 17531
imp 17527 17532
all 17533
* 2099 16524
* 1136 2714
+ 17535 17536
+ 17537 16549
spec 140 16604 2711
spec 17534 17538 17539
spec 17520 16586 17540
= 1332 1331
imp 17542 89
all 17543
imp 17544 89
+ 16553 1
= 17546 17495
imp 17547 89
all 17548
imp 17549 89
+ 16569 1
= 17551 17508
imp 17552 89
all 17553
imp 17554 89
= 16518 5
imp 17556 89
all 17557
imp 17558 89
+ 17508 5
= 16575 17560
imp 17561 89
all 17562
imp 17563 89
imp 17559 17564
imp 17555 17565
+ 17521 1
* 1669 1676
* 1409 1148
+ 17568 17569
= 17567 17570
imp 17571 89
all 17572
imp 17573 89
+ 17521 17
+ 17575 1
+ 17570 5
= 17576 17577
imp 17578 89
all 17579
imp 17580 89
imp 123 17581
imp 17574 17582
all 17583
* 1263 4405
* 2598 142
* 1267 17586
+ 17585 17587
+ 17588 1
= 17589 127
imp 17590 89
all 17591
imp 17592 89
+ 17588 17
+ 17594 1
= 17595 150
imp 17596 89
all 17597
imp 17598 89
imp 123 17599
imp 17593 17600
all 17601
all 17602
spec 159 16603 2711
spec 17603 17537 17604
spec 17584 16549 17605
spec 17566 16549 17606
= 1233 4405
imp 17608 89
all 17609
imp 17610 89
= 1242 5
imp 17612 89
all 17613
imp 17614 89
* 1232 5
+ 17616 16564
+ 17617 1
* 4405 5
+ 17506 17619
= 17618 17620
imp 17621 89
all 17622
imp 17623 89
imp 17615 17624
imp 17611 17625
* 1669 5
* 1409 17
+ 17627 17628
+ 17629 1
* 1669 17
* 1409 5
+ 17631 17632
= 17630 17633
imp 17634 89
all 17635
imp 17636 89
imp 123 17637
imp 1674 17638
all 17639
= 1264 127
imp 17641 89
all 17642
imp 17643 89
* 1263 5
+ 17645 820
+ 17646 1
* 1263 17
+ 17648 163
= 17647 17649
imp 17650 89
all 17651
imp 17652 89
imp 123 17653
imp 17644 17654
all 17655
all 17656
spec 1317 2099 2711
spec 17657 1136 17658
spec 17640 16524 17659
spec 17626 2714 17660
mp 2301 17661 2711
mp 1517 17662 2711
mp 17550 17607 17663
spec 107 16549 2711
mp 17545 17664 17665
mp 17505 17541 17666
= 17538 16586
= 17496 1
imp 17669 17518
spec 125 17538 2711
spec 17670 16586 17671
* 17 7048
* 1 17673
* 1 17674
* 5 8847
+ 16620 17676
+ 16618 17677
+ 16618 17678
+ 16616 17679
+ 17675 17680
= 1 16500
= 16500 1
+ 16618 17676
+ 16618 17684
+ 17675 17685
+ 17686 16628
* 127 6612
* 127 17688
* 5 17689
* 5 17690
+ 16639 17673
+ 16639 17692
+ 17691 17693
+ 17694 16637
= 17695 1
+ 17685 16628
+ 17675 17697
+ 17693 16637
+ 17691 17699
+ 17691 1
= 17700 17701
= 17699 1
+ 16616 17678
+ 16618 17704
spec 17404 17678 17414
+ 17684 16628
+ 16618 17707
+ 17692 16637
+ 16639 17709
= 17710 16662
= 17709 1
+ 16616 17677
+ 16618 17713
spec 17404 17677 17414
+ 17676 16628
+ 16618 17716
+ 17673 16637
+ 16639 17718
= 17719 16662
= 17718 1
+ 17676 16620
+ 16616 17722
+ 17673 16636
+ 16635 17724
= 17725 16649
+ 17673 1
+ 1 17673
= 17727 17728
spec 15 17676 2711
spec 17729 16620 17730
refl 17723
law 17732
subst 17726 17722 17677 17731 17733
+ 17673 16649
+ 16635 17727
= 17735 17736
+ 17689 8
+ 17689 1
+ 5 17739
= 17738 17740
all 17741
spec 34 17676 2711
spec 17742 16616 17743
spec 17737 16620 17744
subst 17721 17723 17713 17734 17745
refl 17717
law 17747
subst 17720 17716 17713 17746 17748
+ 17692 1
+ 16639 17727
= 17750 17751
spec 17439 17676 17440
spec 17752 16628 17753
subst 17712 17717 17714 17749 17754
subst 17712 17714 17704 17715 17755
refl 17708
law 17757
subst 17711 17707 17704 17756 17758
+ 17693 1
+ 16639 17750
= 17760 17761
spec 17439 17684 17440
spec 17762 16628 17763
subst 17703 17708 17705 17759 17764
subst 17703 17705 17680 17706 17765
refl 17698
law 17767
subst 17702 17697 17680 17766 17768
+ 17694 1
+ 17691 17760
= 17770 17771
* 142 6619
* 142 17773
* 17 17774
* 17 17775
+ 17776 5
+ 17777 1
+ 17776 8
= 17778 17779
all 17780
spec 23 17675 2711
spec 17781 17685 17782
spec 17772 16628 17783
subst 17696 17698 17681 17769 17784
+ 17686 16527
+ 17694 16497
= 17787 17770
refl 17786
law 17789
subst 17788 16527 16628 17479 17790
= 16500 17483
= 1336 1
+ 9043 2104
* 17794 17794
+ 6941 1017
* 17796 17796
= 17797 1
+ 17675 16618
+ 17799 17684
+ 17691 16639
+ 17801 1
+ 17691 16662
= 17802 17803
spec 17781 16618 17782
spec 17804 17684 17805
* 9043 17794
* 2104 17794
+ 17807 17808
* 6941 17796
* 1017 17796
+ 17810 17811
= 17812 1
+ 17799 17808
+ 17801 17811
= 17815 17802
= 17811 1
* 2104 9043
* 2104 2104
+ 17818 17819
* 1017 6941
* 1017 1017
+ 17821 17822
= 17823 1
+ 16618 17819
+ 16639 17822
= 17826 16662
= 17822 1
* 127 2104
* 5 17829
* 17 7050
= 17831 70
= 7050 1
* 2104 127
spec 6857 127 6863
* 163 127
= 7059 6679
refl 17836
law 17838
subst 17837 163 2104 6869 17839
= 1 7059
spec 6875 127 6876
subst 17841 17836 17829 17842 17839
subst 17833 17836 17834 17840 17843
subst 17833 17834 8847 17835 17844
refl 17830
law 17846
subst 17832 17829 8847 17845 17847
spec 6857 2104 6863
subst 17828 17830 17676 17848 17849
refl 17825
law 17851
subst 17827 17819 17676 17850 17852
+ 1 17822
= 17823 17854
= 17821 1
* 127 9043
* 5 17857
* 17 6942
= 17859 70
= 6942 1
* 1 7168
= 6947 59
refl 17862
law 17864
subst 17863 7168 7166 7181 17865
* 6747 1017
spec 9152 1017 9153
* 342 1017
= 6983 16760
refl 17869
law 17871
subst 17870 342 6747 9145 17872
= 1 6983
spec 6670 1017 9161
subst 17874 17869 17857 17875 17872
subst 17861 17869 17867 17873 17876
subst 17861 17867 17862 17868 17877
subst 17861 17862 16812 17866 17878
refl 17858
law 17880
subst 17860 17857 16812 17879 17881
spec 6857 9043 6863
subst 17856 17858 16813 17882 17883
subst 17856 16813 16618 16829 17884
refl 17820
law 17886
subst 17855 17818 16618 17885 17887
subst 17824 17825 17684 17853 17888
+ 6941 1
* 1017 17890
+ 17821 6855
= 17891 17892
spec 9330 9043 9331
spec 17893 2104 17894
subst 17817 17820 17684 17889 17895
refl 17814
law 17897
subst 17816 17808 17684 17896 17898
+ 1 17811
= 17812 17900
= 17810 1
* 9043 9043
* 9043 2104
+ 17903 17904
* 6941 6941
* 6941 1017
+ 17906 17907
= 17908 1
+ 17675 17904
+ 17691 17907
= 17911 17701
= 17907 1
* 1017 2104
* 1 17914
* 6647 1017
* 5 17916
= 17917 59
= 17916 1
* 17 8861
* 127 8911
= 17921 1
* 2108 6664
spec 9017 6664 9018
* 69 6664
* 820 5989
= 17926 16840
refl 17925
law 17928
subst 17927 69 2108 9024 17929
= 1 17926
spec 9030 6664 9031
subst 17931 17925 17920 17932 17929
subst 17922 17925 17923 17930 17933
subst 17922 17923 16617 17924 17934
* 142 2104
* 17 17936
* 717 1017
* 127 17938
= 17939 342
= 17938 1
* 5 872
* 17 1981
= 17943 70
refl 17942
law 17945
subst 17944 872 6664 6961 17946
* 6845 127
spec 6980 127 6981
* 751 127
* 1138 142
= 17951 6679
refl 17950
law 17953
subst 17952 751 6845 6929 17954
= 1 17951
spec 6992 127 6993
subst 17956 17950 17936 17957 17954
subst 17941 17950 17948 17955 17958
subst 17941 17948 17942 17949 17959
subst 17941 17942 8861 17947 17960
refl 17937
law 17962
subst 17940 17936 8861 17961 17963
spec 7056 2104 7057
subst 17919 17937 17920 17964 17965
subst 17919 17920 16617 17935 17966
refl 17915
law 17968
subst 17918 17914 16617 17967 17969
* 6941 1
* 5 7054
= 17971 17972
spec 85 1017 7414
spec 17973 2104 17974
subst 17913 17915 16618 17970 17975
refl 17910
law 17977
subst 17912 17904 16618 17976 17978
+ 1 17907
= 17908 17980
= 17906 1
* 1017 9043
* 1 17983
* 6647 6941
* 5 17985
= 17986 59
= 17985 1
* 1 7048
* 17 17989
* 5 17688
* 127 17991
= 17992 1
* 7029 7048
spec 9103 7048 9104
* 70 7048
* 163 17688
* 1 17688
= 17997 17998
refl 17996
law 18000
subst 17999 70 7029 9109 18001
= 1 17997
spec 6860 7048 9114
subst 18003 17996 17990 18004 18001
subst 17993 17996 17994 18002 18005
subst 17993 17994 17674 17995 18006
* 142 9043
* 17 18008
* 717 6941
* 127 18010
= 18011 342
= 18010 1
* 1 7050
* 5 7051
= 18015 59
refl 18014
law 18017
subst 18016 7050 7048 7074 18018
* 6679 1017
spec 7511 1017 7512
* 753 1017
* 718 6647
= 18023 16760
refl 18022
law 18025
subst 18024 753 6679 7517 18026
= 1 18023
spec 6692 1017 7522
subst 18028 18022 18008 18029 18026
subst 18013 18022 18020 18027 18030
subst 18013 18020 18014 18021 18031
subst 18013 18014 17989 18019 18032
refl 18009
law 18034
subst 18012 18008 17989 18033 18035
spec 7056 9043 7057
subst 17988 18009 17990 18036 18037
subst 17988 17990 17674 18007 18038
refl 17984
law 18040
subst 17987 17983 17674 18039 18041
spec 17973 9043 17974
subst 17982 17984 17675 18042 18043
refl 17905
law 18045
subst 17981 17903 17675 18044 18046
subst 17909 17910 17799 17979 18047
* 6941 17890
+ 17906 17971
= 18049 18050
* 6943 8
* 6943 5
* 6943 1
+ 18053 18054
= 18052 18055
all 18056
spec 74 9043 2711
spec 18057 9043 18058
spec 18051 2104 18059
subst 17902 17905 17799 18048 18060
refl 17809
law 18062
subst 17901 17807 17799 18061 18063
subst 17813 17814 17800 17899 18064
* 17796 1
+ 17971 6855
= 18066 18067
+ 6943 5
* 18069 1
+ 18054 59
= 18070 18071
all 18072
spec 80 9043 2711
spec 18073 2104 18074
spec 18068 17794 18075
subst 17798 17809 17800 18065 18076
subst 17798 17800 17686 17806 18077
* 17794 16544
* 17796 1334
= 18080 18066
= 1334 1
+ 2104 9043
spec 9447 9043 9448
+ 2104 2646
+ 1017 1333
= 18086 9445
= 1333 1
= 7001 1
* 17 6679
= 7004 1
* 7029 142
spec 9103 142 9104
* 70 142
= 7009 3544
refl 18094
law 18096
subst 18095 70 7029 9109 18097
= 1 7009
spec 6860 142 9114
subst 18099 18094 18090 18100 18097
subst 18091 18094 18092 18098 18101
subst 18091 18092 9043 18093 18102
= 7020 342
refl 6856
law 18105
subst 18104 753 6679 7517 18106
spec 7056 1 7057
subst 18089 6856 18090 18107 18108
subst 18089 18090 9043 18103 18109
= 1333 64
refl 2646
law 18112
subst 18111 161 1017 7062 18113
subst 18088 6855 9043 18110 18114
refl 18085
law 18116
subst 18087 2646 9043 18115 18117
+ 1 1333
= 1334 18119
refl 16544
law 18121
subst 18120 163 2104 6869 18122
subst 18082 18085 18083 18118 18123
subst 18082 18083 17794 18084 18124
refl 18079
law 18126
subst 18081 16544 17794 18125 18127
* 1 1334
= 1336 18129
= 1335 1
* 51 17794
* 51 17796
= 18133 1
* 51 9043
* 51 2104
+ 18135 18136
* 51 6941
* 51 1017
+ 18138 18139
= 18140 1
+ 9043 18136
+ 6941 18139
= 18143 17890
spec 56 2104 2711
refl 18142
law 18146
subst 18144 18136 2104 18145 18147
+ 1 18139
= 18140 18149
spec 56 9043 2711
refl 18137
law 18152
subst 18150 18135 9043 18151 18153
subst 18141 18142 17794 18148 18154
* 51 17890
+ 18138 55
= 18156 18157
* 51 8
+ 2713 55
= 18159 18160
all 18161
spec 74 51 2711
spec 18162 9043 18163
spec 18158 2104 18164
subst 18134 18137 17794 18155 18165
= 1335 55
refl 16545
law 18168
subst 18167 16544 17794 18125 18169
subst 18131 18132 17794 18166 18170
refl 16546
law 18172
subst 18130 16545 17794 18171 18173
subst 17793 18079 17795 18128 18174
subst 17793 17795 17686 18078 18175
refl 16586
law 18177
subst 17792 16546 17686 18176 18178
subst 17683 17786 17687 17791 18179
subst 17683 17687 17681 17785 18180
subst 17682 16586 17681 18181 18178
+ 17675 17676
+ 18183 16631
+ 17691 17673
+ 18185 16642
= 18186 1
+ 17676 16631
+ 17675 18188
+ 17673 16642
+ 17691 18190
= 18191 17701
= 18190 1
+ 17676 16630
+ 16616 18194
+ 17673 16641
+ 16635 18196
= 18197 16649
= 18196 1
+ 17676 16629
+ 16618 18200
+ 17673 16640
+ 16639 18202
= 18203 16662
= 18202 1
+ 16618 17722
+ 16639 17724
= 18207 16662
refl 18206
law 18209
subst 18208 17722 17677 17731 18210
+ 17673 16662
= 18212 17751
spec 17742 16618 17743
spec 18213 16620 18214
subst 18205 18206 17678 18211 18215
refl 18201
law 18217
subst 18204 18200 17678 18216 18218
spec 18213 16629 18214
subst 18199 18201 17679 18219 18220
refl 18195
law 18222
subst 18198 18194 17679 18221 18223
spec 17737 16630 17744
subst 18193 18195 17680 18224 18225
refl 18189
law 18227
subst 18192 18188 17680 18226 18228
+ 18185 1
+ 17691 17727
= 18230 18231
spec 17781 17676 17782
spec 18232 16631 18233
subst 18187 18189 17681 18229 18234
+ 18183 16549
+ 18185 1331
= 18237 18230
refl 18236
law 18239
subst 18238 16549 16631 17096 18240
= 17496 17100
= 17495 1
+ 17675 17536
+ 17691 17494
= 18245 17701
= 17494 1
* 6577 377
* 6583 478
= 18249 1
* 127 9005
* 142 9007
= 18252 1
* 163 2104
* 161 1017
= 18255 9043
refl 18254
law 18257
subst 18256 163 2104 6869 18258
= 1 18255
spec 6875 2104 6876
subst 18260 18254 18251 18261 18258
subst 18253 18254 17819 18259 18262
subst 18253 17819 17830 17849 18263
subst 18253 17830 17676 17848 18264
* 127 9054
* 142 6578
= 18267 753
refl 18266
law 18269
subst 18268 9054 9005 9076 18270
spec 17191 377 17192
subst 18250 18266 18251 18271 18272
subst 18250 18251 17676 18265 18273
* 6577 2714
* 6583 1324
= 18276 17189
refl 18275
law 18278
subst 18277 2714 377 17356 18279
= 17494 17360
refl 17536
law 18282
subst 18281 1136 6577 17225 18283
subst 18247 18275 18248 18280 18284
subst 18247 18248 17676 18274 18285
refl 18244
law 18287
subst 18246 17536 17676 18286 18288
+ 1 17494
= 17495 18290
= 17493 1
* 9007 17112
* 6648 17114
= 18294 1
* 1 17989
* 17 18296
* 5 17991
* 127 18298
= 18299 1
* 1 17990
* 5 17992
= 18302 59
refl 18301
law 18304
subst 18303 17990 17674 18007 18305
* 7029 17989
spec 9103 17989 9104
* 70 17989
* 163 17991
* 1 17991
= 18310 18311
refl 18309
law 18313
subst 18312 70 7029 9109 18314
= 1 18310
spec 6860 17989 9114
subst 18316 18309 18297 18317 18314
subst 18300 18309 18307 18315 18318
subst 18300 18307 18301 18308 18319
subst 18300 18301 17675 18306 18320
* 1017 17112
* 17 18322
* 6647 17114
* 127 18324
= 18325 342
= 18324 1
* 1 9285
* 17 18328
* 5 6612
* 5 18330
* 127 18331
= 18332 1
* 17 9285
* 1 18334
* 127 18330
* 5 18336
= 18337 59
= 18336 1
* 7029 6583
spec 9103 6583 9104
* 70 6583
* 163 6612
* 1 6612
= 18343 18344
refl 18342
law 18346
subst 18345 70 7029 9109 18347
= 1 18343
spec 6860 6583 9114
subst 18349 18342 18334 18350 18347
subst 18339 18342 18340 18348 18351
subst 18339 18340 17989 18341 18352
refl 18335
law 18354
subst 18338 18334 17989 18353 18355
* 7029 9285
spec 9103 9285 9104
* 70 9285
* 163 18330
* 1 18330
= 18360 18361
refl 18359
law 18363
subst 18362 70 7029 9109 18364
= 1 18360
spec 6860 9285 9114
subst 18366 18359 18329 18367 18364
subst 18333 18359 18357 18365 18368
subst 18333 18357 18335 18358 18369
subst 18333 18335 18296 18356 18370
* 142 17112
* 17 18372
* 717 17114
* 127 18374
= 18375 342
= 18374 1
* 142 6679
* 1 18378
* 717 6893
* 5 18380
= 18381 59
= 18380 1
* 6679 142
spec 7511 142 7512
* 753 142
* 718 717
= 18387 3544
refl 18386
law 18389
subst 18388 753 6679 7517 18390
= 1 18387
spec 6692 142 7522
subst 18392 18386 18378 18393 18390
subst 18383 18386 18384 18391 18394
subst 18383 18384 9285 18385 18395
refl 18379
law 18397
subst 18382 18378 9285 18396 18398
* 6679 6679
spec 7511 6679 7512
* 753 6679
* 718 6893
= 18403 17175
refl 18402
law 18405
subst 18404 753 6679 7517 18406
= 1 18403
spec 6692 6679 7522
subst 18408 18402 18372 18409 18406
subst 18377 18402 18400 18407 18410
subst 18377 18400 18379 18401 18411
subst 18377 18379 18328 18399 18412
refl 18373
law 18414
subst 18376 18372 18328 18413 18415
spec 7056 17112 7057
subst 18327 18373 18329 18416 18417
subst 18327 18329 18296 18371 18418
refl 18323
law 18420
subst 18326 18322 18296 18419 18421
spec 17344 17112 17345
subst 18295 18323 18297 18422 18423
subst 18295 18297 17675 18321 18424
* 9007 16524
* 6648 1145
= 18427 17342
refl 18426
law 18429
subst 18428 16524 17112 17215 18430
= 17493 17219
refl 17535
law 18433
subst 18432 2099 9007 17375 18434
subst 18292 18426 18293 18431 18435
subst 18292 18293 17675 18425 18436
refl 17537
law 18438
subst 18291 17535 17675 18437 18439
subst 18243 18244 18183 18289 18440
refl 17538
law 18442
subst 18242 17537 18183 18441 18443
subst 17669 18236 18184 18241 18444
subst 17669 18184 17681 18235 18445
subst 17669 17681 16586 18182 18446
mp 17668 17672 18447
mp 17501 17667 18448
mp 16559 17492 18449
mp 16504 16552 18450
intro 18451
intro 18452
gen 18453
gen 18454
gen 18455
gen 18456
gen 18457
mp 2346 16494 18458
intro 18459
+ 15698 1
= 18461 15693
imp 18462 89
all 18463
imp 18464 89
+ 15703 1
= 18466 1217
+ 15707 127
= 9578 18468
+ 15696 142
= 1257 18470
+ 15691 1
= 18472 9578
+ 15721 1
= 18474 15716
imp 18475 89
all 18476
imp 18477 89
imp 18478 15744
imp 18473 18479
imp 18471 18480
imp 4624 18481
imp 4623 18482
+ 15719 717
= 1766 18484
+ 15714 1
= 18486 1217
+ 15761 1
= 18488 15756
imp 18489 89
all 18490
imp 18491 89
imp 18492 15781
imp 18487 18493
imp 18485 18494
imp 99 18495
imp 1982 18496
all 18497
+ 15759 998
= 9578 18499
+ 15754 1
= 18501 1217
+ 15800 1
= 18503 15795
imp 18504 89
all 18505
imp 18506 89
imp 18507 15823
imp 18502 18508
imp 18500 18509
imp 99 18510
imp 4764 18511
all 18512
all 18513
+ 15798 127
= 9578 18515
+ 15793 1
= 18517 1217
+ 15842 1
= 18519 15837
imp 18520 89
all 18521
imp 18522 89
imp 18523 2069
imp 18518 18524
imp 18516 18525
imp 99 18526
imp 1104 18527
all 18528
all 18529
all 18530
+ 15840 127
= 9578 18532
+ 15866 1
* 6438 717
= 18534 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 15887
imp 1494 18540
imp 18533 18541
imp 99 18542
imp 1104 18543
all 18544
all 18545
all 18546
all 18547
= 9578 1492
* 6474 717
= 1410 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 15924
imp 1494 18555
imp 18549 18556
imp 99 18557
imp 1104 18558
all 18559
all 18560
all 18561
all 18562
all 18563
* 5068 717
= 1410 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 15951
imp 1494 18570
imp 1493 18571
imp 99 18572
imp 1104 18573
all 18574
all 18575
all 18576
all 18577
all 18578
all 18579
spec 1512 1261 2711
spec 18580 0 18581
spec 18564 15707 18582
spec 18548 15703 18583
spec 18531 127 18584
spec 18514 17 18585
spec 18498 5 18586
spec 18483 1 18587
mp 1104 18588 2711
mp 99 18589 2711
= 1257 8170
+ 16061 16060
+ 2311 18592
= 18593 1
+ 8377 2318
+ 4076 18592
= 18596 16070
= 18592 1
+ 16065 0
add0 16065
law 18600
+ 16065 2317
* 717 4077
+ 18603 16060
+ 18603 1
= 18604 18605
refl 18602
law 18607
subst 18606 2317 0 16167 18608
+ 1 16060
= 18592 18610
refl 2318
law 18612
subst 18611 2316 16065 16156 18613
subst 18598 18602 18599 18609 18614
subst 18598 18599 16065 18601 18615
refl 18595
law 18617
subst 18597 2318 16065 18616 18618
+ 1 18592
= 18593 18620
= 2311 1
+ 0 8377
spec 3 8377 2711
+ 0 1423
= 16020 2
refl 18625
law 18627
subst 18626 1423 8377 16135 18628
+ 1 1262
= 2311 18630
refl 1424
law 18632
subst 18631 356 0 11058 18633
subst 18622 18625 18623 18629 18634
subst 18622 18623 8377 18624 18635
refl 2319
law 18637
subst 18621 1424 8377 18636 18638
subst 18594 18595 16069 18619 18639
subst 18594 16069 16066 16074 18640
subst 18594 16066 15707 16141 18641
+ 18593 142
= 9572 18643
+ 15975 15974
+ 2309 18645
= 18646 1
+ 0 2313
+ 0 18645
= 18649 2
= 18645 1
+ 0 2312
+ 0 15974
= 18653 2
refl 18652
law 18655
subst 18654 2312 0 16035 18656
+ 1 15974
= 18645 18658
refl 2313
law 18660
subst 18659 2310 0 16006 18661
subst 18651 18652 1645 18657 18662
subst 18651 1645 0 8797 18663
refl 18648
law 18665
subst 18650 2313 0 18664 18666
+ 1 18645
= 18646 18668
= 2309 1
= 15989 2
refl 16302
law 18672
subst 18671 1435 0 7732 18673
+ 1 1427
= 2309 18675
refl 1436
law 18677
subst 18676 1434 0 12960 18678
subst 18670 16302 1645 18674 18679
subst 18670 1645 0 8797 18680
refl 2314
law 18682
subst 18669 1436 0 18681 18683
subst 18647 18648 1645 18667 18684
subst 18647 1645 0 8797 18685
subst 18644 2314 0 18686 2711
subst 18591 2319 15707 18642 18687
mp 18469 18590 18688
+ 15691 5
= 18690 42
+ 1435 1428
+ 1434 1427
+ 18692 18693
= 18694 1
+ 0 1446
+ 0 18693
= 18697 2
= 18693 1
= 18693 18675
refl 1446
law 18701
subst 18700 1445 0 16284 18702
subst 18699 16302 1645 18674 18703
subst 18699 1645 0 8797 18704
refl 18696
law 18706
subst 18698 1446 0 18705 18707
+ 1 18693
= 18694 18709
= 18692 1
= 18692 13061
refl 1444
law 18713
subst 18712 1443 0 7699 18714
subst 18711 13055 1645 13060 18715
subst 18711 1645 0 8797 18716
refl 1447
law 18718
subst 18710 1444 0 18717 18719
subst 18695 18696 1645 18708 18720
subst 18695 1645 0 8797 18721
+ 18694 17
= 13 18723
+ 1495 356
+ 356 1979
+ 18725 18726
= 18727 1
+ 7934 1452
+ 3584 18726
= 18730 8065
= 18726 1
+ 0 6110
spec 3 6110 2711
+ 0 1451
+ 0 1979
= 18736 2
refl 18735
law 18738
subst 18737 1451 6110 16214 18739
= 18726 16218
refl 1452
law 18742
subst 18741 356 0 11058 18743
subst 18732 18735 18733 18740 18744
subst 18732 18733 6110 18734 18745
refl 18729
law 18747
subst 18731 1452 6110 18746 18748
+ 1 18726
= 18727 18750
= 18725 1
+ 7934 0
add0 7934
law 18754
+ 7934 356
+ 3584 356
= 18757 8065
refl 18756
law 18759
subst 18758 356 0 11058 18760
= 18725 12751
refl 1450
law 18763
subst 18762 1449 7934 16220 18764
subst 18752 18756 18753 18761 18765
subst 18752 18753 7934 18755 18766
refl 1453
law 18768
subst 18751 1450 7934 18767 18769
subst 18728 18729 16208 18749 18770
subst 18728 16208 15703 16225 18771
subst 18724 1453 15703 18772 2711
subst 18691 1447 0 18722 18773
mp 18467 18689 18774
= 2017 15732
imp 18776 89
all 18777
imp 18778 89
+ 16338 1
= 18780 16333
imp 18781 89
all 18782
imp 18783 89
imp 18779 18784
imp 16326 18785
= 1325 2267
imp 18787 89
all 18788
imp 18789 89
+ 16362 1
= 18791 16357
imp 18792 89
all 18793
imp 18794 89
imp 18790 18795
imp 16350 18796
all 18797
= 1325 15811
imp 18799 89
all 18800
imp 18801 89
+ 16387 1
= 18803 16382
imp 18804 89
all 18805
imp 18806 89
imp 18802 18807
imp 16375 18808
all 18809
all 18810
= 1325 2057
imp 18812 89
all 18813
imp 18814 89
+ 16412 1
= 18816 16407
imp 18817 89
all 18818
imp 18819 89
imp 18815 18820
imp 16401 18821
all 18822
all 18823
all 18824
spec 2307 1261 2711
spec 18825 1265 18826
spec 18811 998 18827
spec 18798 717 18828
spec 18786 142 18829
mp 1699 18830 16463
imp 1817 18779
+ 16427 1
= 18833 1361
imp 18834 89
all 18835
imp 18836 89
imp 1356 18837
imp 18838 89
imp 18832 18839
imp 18840 89
imp 18841 89
imp 11165 18842
imp 18843 89
imp 18844 18779
imp 310 18790
+ 16445 1
= 18847 1361
imp 18848 89
all 18849
imp 18850 89
imp 1356 18851
imp 18852 89
imp 18846 18853
imp 18854 89
imp 18855 89
imp 1349 18856
imp 18857 89
imp 18858 18790
all 18859
spec 1375 1261 2711
spec 18860 717 18861
spec 18845 142 18862
mp 1422 18863 2711
mp 1416 18831 18864
mp 18465 18775 18865
intro 18866
intro 18867
intro 18868
intro 18869
intro 18870
intro 18871
gen 18872
gen 18873
gen 18874
gen 18875
gen 18876
gen 18877
gen 18878
gen 18879
gen 18880
mp 2339 18460 18881
intro 18882
+ 17494 17493
+ 1336 18884
+ 18885 1
+ 1331 18884
= 18886 18887
imp 18888 89
all 18889
imp 18890 89
+ 16513 1
= 18892 16508
imp 18893 89
all 18894
imp 18895 89
+ 16512 1
= 18897 16507
imp 18898 89
all 18899
imp 18900 89
imp 18896 18901
+ 17536 17535
* 1423 127
+ 1231 18904
* 51 18905
* 18906 18905
+ 18907 5
+ 18908 1
= 18909 18
imp 18910 89
all 18911
imp 18912 89
+ 18907 1
= 18914 17
imp 18915 89
all 18916
imp 18917 89
imp 18913 18918
all 18919
spec 181 16546 2711
spec 18920 16549 18921
spec 18902 18903 18922
+ 17495 1336
+ 18924 1
= 18925 18887
imp 18926 89
all 18927
imp 18928 89
= 18886 18924
imp 18930 89
all 18931
imp 18932 89
+ 17507 17506
+ 16512 18934
+ 18935 1
+ 17508 16512
= 18936 18937
imp 18938 89
all 18939
imp 18940 89
+ 18937 1
= 18942 5
imp 18943 89
all 18944
imp 18945 89
= 18936 5
imp 18947 89
all 18948
imp 18949 89
imp 18946 18950
imp 18941 18951
+ 16549 18903
+ 17569 17568
+ 18907 18954
+ 18955 1
= 18956 17
imp 18957 89
all 18958
imp 18959 89
= 18956 5
imp 18961 89
all 18962
imp 18963 89
imp 123 18964
imp 18960 18965
all 18966
+ 17537 16546
+ 16546 18903
spec 140 18969 2711
spec 18967 18968 18970
spec 18952 18953 18971
= 18969 18968
= 18885 1
imp 18974 18950
spec 125 18969 2711
spec 18975 18968 18976
+ 17676 17676
+ 16618 18978
+ 16618 18979
+ 17675 18980
+ 17675 18981
= 1 18924
= 18924 1
+ 18183 17686
+ 18185 17694
= 18986 1
+ 17676 17686
+ 17675 18988
+ 17673 17694
+ 17691 18990
= 18991 17701
= 18990 1
+ 17676 17685
+ 17675 18994
+ 17673 17693
+ 17691 18996
= 18997 17701
= 18996 1
+ 17676 17684
+ 16618 19000
+ 17673 17692
+ 16639 19002
= 19003 16662
spec 18213 17676 18214
refl 19001
law 19006
subst 19004 19000 18979 19005 19007
spec 18213 17684 18214
subst 18999 19001 18980 19008 19009
refl 18995
law 19011
subst 18998 18994 18980 19010 19012
+ 17673 17701
= 19014 18231
spec 17742 17675 17743
spec 19015 17685 19016
subst 18993 18995 18981 19013 19017
refl 18989
law 19019
subst 18992 18988 18981 19018 19020
spec 18232 17686 18233
subst 18987 18989 18982 19021 19022
+ 18183 16546
+ 18185 1336
= 19025 18230
refl 19024
law 19027
subst 19026 16546 17686 18176 19028
+ 1 1336
= 18924 19030
refl 18968
law 19032
subst 19031 17537 18183 18441 19033
subst 18984 19024 18985 19029 19034
subst 18984 18985 18982 19023 19035
subst 18983 18968 18982 19036 19033
+ 17686 18183
+ 17694 18185
= 19039 1
+ 17685 18183
+ 17675 19041
+ 17693 18185
+ 17691 19043
= 19044 17701
= 19043 1
+ 17675 18979
+ 16618 19047
+ 16639 17701
= 19049 17803
spec 17412 17675 17413
spec 19050 18979 19051
+ 17684 18183
+ 16618 19053
+ 17692 18185
+ 16639 19055
= 19056 16662
= 19055 1
+ 17675 18978
+ 16618 19059
spec 19050 18978 19051
+ 17676 18183
+ 16618 19062
+ 17673 18185
+ 16639 19064
= 19065 16662
spec 19015 17676 19016
refl 19063
law 19068
subst 19066 19062 19059 19067 19069
spec 17752 18183 17753
subst 19058 19063 19060 19070 19071
subst 19058 19060 19047 19061 19072
refl 19054
law 19074
subst 19057 19053 19047 19073 19075
spec 17762 18183 17763
subst 19046 19054 19048 19076 19077
subst 19046 19048 18981 19052 19078
refl 19042
law 19080
subst 19045 19041 18981 19079 19081
spec 17772 18183 17783
subst 19040 19042 18982 19082 19083
+ 17686 18903
+ 17694 18884
= 19086 17770
= 18884 1
+ 17676 17675
spec 17729 17675 17730
+ 17676 17535
+ 17673 17493
= 19092 17727
refl 19091
law 19094
subst 19093 17535 17675 18437 19095
+ 1 17493
= 18884 19097
refl 18903
law 19099
subst 19098 17536 17676 18286 19100
subst 19088 19091 19089 19096 19101
subst 19088 19089 18183 19090 19102
refl 19085
law 19104
subst 19087 18903 18183 19103 19105
+ 1 18884
= 18885 19107
refl 18969
law 19109
subst 19108 16546 17686 18176 19110
subst 18974 19085 19038 19106 19111
subst 18974 19038 18982 19084 19112
subst 18974 18982 18968 19037 19113
mp 18973 18977 19114
mp 18933 18972 19115
+ 16553 1336
+ 19117 1
= 19118 18887
imp 19119 89
all 19120
imp 19121 89
= 18925 19117
imp 19123 89
all 19124
imp 19125 89
+ 16569 16512
= 18942 19127
imp 19128 89
all 19129
imp 19130 89
+ 19127 1
= 19132 5
imp 19133 89
all 19134
imp 19135 89
imp 19136 18946
imp 19131 19137
+ 17570 18907
+ 19139 1
= 19140 17
imp 19141 89
all 19142
imp 19143 89
= 19140 5
imp 19145 89
all 19146
imp 19147 89
imp 123 19148
imp 19144 19149
all 19150
+ 16603 16546
spec 140 18968 2711
spec 19151 19152 19153
spec 19138 18953 19154
= 1518 1336
imp 19156 89
all 19157
imp 19158 89
+ 17495 1
= 19160 16553
imp 19161 89
all 19162
imp 19163 89
+ 17508 1
= 19165 16569
imp 19166 89
all 19167
imp 19168 89
= 18897 5
imp 19170 89
all 19171
imp 19172 89
+ 16569 5
= 18942 19174
imp 19175 89
all 19176
imp 19177 89
imp 19173 19178
imp 19169 19179
+ 17570 1
= 19181 17521
imp 19182 89
all 19183
imp 19184 89
+ 17570 17
+ 19186 1
+ 17521 5
= 19187 19188
imp 19189 89
all 19190
imp 19191 89
imp 123 19192
imp 19185 19193
all 19194
* 1263 17586
* 1267 4405
+ 19196 19197
+ 19198 1
= 19199 127
imp 19200 89
all 19201
imp 19202 89
+ 19198 17
+ 19204 1
= 19205 150
imp 19206 89
all 19207
imp 19208 89
imp 123 19209
imp 19203 19210
all 19211
all 19212
spec 159 17537 2711
spec 19213 16603 19214
spec 19195 16546 19215
spec 19180 16546 19216
= 1137 5
imp 19218 89
all 19219
imp 19220 89
+ 17616 17507
+ 19222 1
+ 16565 17619
= 19223 19224
imp 19225 89
all 19226
imp 19227 89
imp 19221 19228
imp 17611 19229
spec 17640 2714 17659
spec 19230 16524 19231
mp 2301 19232 2711
mp 1329 19233 2711
mp 19164 19217 19234
spec 107 16546 2711
mp 19159 19235 19236
mp 19126 19155 19237
= 19152 18953
= 19117 1
imp 19240 19136
spec 125 19152 2711
spec 19241 18953 19242
= 1 18887
= 18887 1
+ 16631 18183
+ 16642 18185
= 19247 1
+ 17675 17679
+ 16616 19249
+ 16635 17701
+ 17691 16649
= 19251 19252
+ 16699 1
+ 5 19254
= 16702 19255
all 19256
spec 34 16616 2711
spec 19257 17675 19258
spec 19253 17679 19259
+ 16630 18183
+ 16616 19261
+ 16641 18185
+ 16635 19263
= 19264 16649
= 19263 1
+ 17675 17678
+ 16618 19267
spec 19050 17678 19051
+ 16629 18183
+ 16618 19270
+ 16640 18185
+ 16639 19272
= 19273 16662
= 19272 1
+ 17675 17677
+ 16618 19276
spec 19050 17677 19051
+ 16620 18183
+ 16618 19279
+ 16636 18185
+ 16639 19281
= 19282 16662
+ 16636 17701
+ 17691 16665
= 19284 19285
spec 16674 17675 16675
spec 19286 17676 19287
refl 19280
law 19289
subst 19283 19279 19276 19288 19290
spec 17435 18183 17441
subst 19275 19280 19277 19291 19292
subst 19275 19277 19267 19278 19293
refl 19271
law 19295
subst 19274 19270 19267 19294 19296
spec 17450 18183 17451
subst 19266 19271 19268 19297 19298
subst 19266 19268 19249 19269 19299
refl 19262
law 19301
subst 19265 19261 19249 19300 19302
spec 17460 18183 17461
subst 19248 19262 19250 19303 19304
subst 19248 19250 17681 19260 19305
+ 16631 18903
+ 16642 18884
= 19308 17458
refl 19307
law 19310
subst 19309 18903 18183 19103 19311
= 18887 19107
refl 18953
law 19314
subst 19313 16549 16631 17096 19315
subst 19245 19307 19246 19312 19316
subst 19245 19246 17681 19306 19317
subst 19244 18953 17681 19318 19315
+ 16628 17686
+ 16637 17694
= 19321 1
+ 16620 17686
+ 16616 19323
+ 16636 17694
+ 16635 19325
= 19326 16649
= 19325 1
+ 16620 17685
+ 17675 19329
+ 16636 17693
+ 17691 19331
= 19332 17701
= 19331 1
+ 16620 17684
+ 16618 19335
+ 16636 17692
+ 16639 19337
= 19338 16662
spec 16667 17676 16676
refl 19336
law 19341
subst 19339 19335 17678 19340 19342
spec 16667 17684 16676
subst 19334 19336 17679 19343 19344
refl 19330
law 19346
subst 19333 19329 17679 19345 19347
spec 19286 17685 19287
subst 19328 19330 19249 19348 19349
refl 19324
law 19351
subst 19327 19323 19249 19350 19352
spec 16696 17686 16706
subst 19322 19324 19250 19353 19354
subst 19322 19250 17681 19260 19355
+ 16628 16546
+ 16637 1336
= 19358 16695
refl 19357
law 19360
subst 19359 16546 17686 18176 19361
= 19117 19030
refl 19152
law 19364
subst 19363 16603 16628 17385 19365
subst 19240 19357 19320 19362 19366
subst 19240 19320 17681 19356 19367
subst 19240 17681 18953 19319 19368
mp 19239 19243 19369
mp 19122 19238 19370
mp 18929 19116 19371
mp 18891 18923 19372
intro 19373
intro 19374
gen 19375
gen 19376
gen 19377
gen 19378
gen 19379
mp 2308 18883 19380
intro 19381
+ 1411 2249
+ 19383 1
+ 2253 1262
+ 19385 5
= 19384 19386
* 1261 2398
+ 1384 19388
+ 19389 17
* 1261 2393
+ 2240 19391
+ 19392 127
= 19390 19393
= 19391 0
imp 19395 89
= 1262 0
imp 19396 19397
* 1383 2214
* 51 19399
* 19400 19399
+ 19401 1
* 1973 1977
* 19403 1977
= 19402 19404
imp 19405 89
all 19406
imp 19407 89
imp 19396 19408
imp 19397 89
* 1973 1384
* 19411 1384
+ 19412 1
* 1383 2207
* 51 19414
* 19415 19414
= 19413 19416
imp 19417 89
all 19418
imp 19419 89
imp 19410 19420
imp 19421 89
imp 19409 19422
imp 19423 89
imp 19424 89
imp 19398 19425
imp 19426 89
= 2240 0
imp 19428 89
= 2253 0
imp 19429 19430
* 51 2385
* 19432 2385
+ 19433 1
* 1973 2373
* 19435 2373
= 19434 19436
imp 19437 89
all 19438
imp 19439 89
imp 19429 19440
imp 19430 89
* 1973 2398
* 19443 2398
+ 19444 1
* 51 2229
* 19446 2229
= 19445 19447
imp 19448 89
all 19449
imp 19450 89
imp 19442 19451
imp 19452 89
imp 19441 19453
imp 19454 89
imp 19455 89
imp 19431 19456
imp 19457 89
* 2249 1262
= 19459 0
* 19388 19391
= 19461 0
* 1411 2253
= 19463 0
* 1384 2240
= 19465 0
* 2229 2385
= 19467 0
* 2373 2398
= 19469 0
* 19414 19399
= 19471 0
* 1977 1384
= 19473 0
= 2385 0
imp 19475 89
= 2398 0
imp 19476 19477
* 51 2960
* 19479 2960
+ 19480 1
* 2002 2372
* 19482 2372
= 19481 19483
imp 19484 89
all 19485
imp 19486 89
imp 19476 19487
imp 19477 89
* 2002 2207
* 19490 2207
+ 19491 1
* 51 3022
* 19493 3022
= 19492 19494
imp 19495 89
all 19496
imp 19497 89
imp 19489 19498
imp 19499 89
imp 19488 19500
imp 19501 89
imp 19502 89
imp 19478 19503
imp 19504 89
= 19399 0
imp 19506 89
= 1384 0
imp 19507 19508
* 1974 2968
* 51 19510
* 19511 19510
+ 19512 1
* 2002 2948
* 19514 2948
= 19513 19515
imp 19516 89
all 19517
imp 19518 89
imp 19507 19519
imp 19508 89
* 2002 2229
* 19522 2229
+ 19523 1
* 1974 2961
* 51 19525
* 19526 19525
= 19524 19527
imp 19528 89
all 19529
imp 19530 89
imp 19521 19531
imp 19532 89
imp 19520 19533
imp 19534 89
imp 19535 89
imp 19509 19536
imp 19537 89
+ 2229 19414
+ 19539 127
+ 2385 19399
+ 19541 142
= 19540 19542
+ 2373 1977
+ 19544 1
+ 2398 1384
+ 19546 17
= 19545 19547
= 1162 16370
imp 19549 89
all 19550
imp 19551 89
imp 1160 19552
= 15812 4405
imp 19554 89
all 19555
imp 19556 89
imp 207 19557
imp 19558 89
imp 19553 19559
imp 19560 89
imp 19561 89
imp 4397 19562
imp 19563 89
imp 19548 19564
imp 19543 19565
imp 4624 19566
imp 4623 19567
imp 19538 19568
imp 19505 19569
imp 19474 19570
imp 19472 19571
imp 19470 19572
imp 19468 19573
* 3022 2960
= 19575 0
* 2372 2207
= 19577 0
* 19525 19510
= 19579 0
* 2948 2229
= 19581 0
= 2960 0
imp 19583 89
= 2207 0
imp 19584 19585
* 51 2375
* 19587 2375
+ 19588 1
* 1990 2379
* 19590 2379
= 19589 19591
imp 19592 89
all 19593
imp 19594 89
imp 19584 19595
imp 19585 89
* 1990 2961
* 19598 2961
+ 19599 1
* 51 3073
* 19601 3073
= 19600 19602
imp 19603 89
all 19604
imp 19605 89
imp 19597 19606
imp 19607 89
imp 19596 19608
imp 19609 89
imp 19610 89
imp 19586 19611
imp 19612 89
= 19510 0
imp 19614 89
= 2229 0
imp 19615 19616
* 1973 4697
* 51 19618
* 19619 19618
+ 19620 1
* 1990 1975
* 19622 1975
= 19621 19623
imp 19624 89
all 19625
imp 19626 89
imp 19615 19627
imp 19616 89
* 1990 3022
* 19630 3022
+ 19631 1
* 1973 3014
* 51 19633
* 19634 19633
= 19632 19635
imp 19636 89
all 19637
imp 19638 89
imp 19629 19639
imp 19640 89
imp 19628 19641
imp 19642 89
imp 19643 89
imp 19617 19644
imp 19645 89
+ 3022 19525
+ 19647 142
+ 2960 19510
+ 19649 717
= 19648 19650
+ 2372 2948
+ 19652 1
+ 2207 2229
+ 19654 5
= 19653 19655
= 4418 2050
imp 19657 89
all 19658
imp 19659 89
imp 1560 19660
= 2058 1409
imp 19662 89
all 19663
imp 19664 89
imp 207 19665
imp 19666 89
imp 19661 19667
imp 19668 89
imp 19669 89
imp 4447 19670
imp 19671 89
imp 19656 19672
imp 19651 19673
imp 99 19674
imp 1982 19675
imp 19646 19676
imp 19613 19677
imp 19582 19678
imp 19580 19679
imp 19578 19680
imp 19576 19681
all 19682
* 3073 2375
= 19684 0
* 2379 2961
= 19686 0
* 19633 19618
= 19688 0
* 1975 3022
= 19690 0
= 2375 0
imp 19692 89
= 2961 0
imp 19693 19694
* 51 1991
* 19696 1991
+ 19697 1
* 2716 1999
* 19699 1999
= 19698 19700
imp 19701 89
all 19702
imp 19703 89
imp 19693 19704
imp 19694 89
* 2716 3014
* 19707 3014
+ 19708 1
* 51 4864
* 19710 4864
= 19709 19711
imp 19712 89
all 19713
imp 19714 89
imp 19706 19715
imp 19716 89
imp 19705 19717
imp 19718 89
imp 19719 89
imp 19695 19720
imp 19721 89
= 19618 0
imp 19723 89
= 3022 0
imp 19724 19725
* 2002 4779
* 51 19727
* 19728 19727
+ 19729 1
* 2716 2946
* 19731 2946
= 19730 19732
imp 19733 89
all 19734
imp 19735 89
imp 19724 19736
imp 19725 89
* 2716 3073
* 19739 3073
+ 19740 1
* 2002 4771
* 51 19742
* 19743 19742
= 19741 19744
imp 19745 89
all 19746
imp 19747 89
imp 19738 19748
imp 19749 89
imp 19737 19750
imp 19751 89
imp 19752 89
imp 19726 19753
imp 19754 89
+ 3073 19633
+ 19756 17
+ 2375 19618
+ 19758 998
= 19757 19759
+ 2379 1975
+ 19761 1
+ 2961 3022
+ 19763 5
= 19762 19764
= 2764 1267
imp 19766 89
all 19767
imp 19768 89
imp 207 19769
imp 19770 89
imp 15876 19771
imp 19772 89
imp 19773 89
imp 1134 19774
imp 19775 89
imp 19765 19776
imp 19760 19777
imp 99 19778
imp 4764 19779
imp 19755 19780
imp 19722 19781
imp 19691 19782
imp 19689 19783
imp 19687 19784
imp 19685 19785
all 19786
all 19787
* 4864 1991
= 19789 0
* 1999 3014
= 19791 0
* 19742 19727
= 19793 0
* 2946 3073
= 19795 0
= 1991 0
imp 19797 89
= 3014 0
imp 19798 19799
* 51 3005
* 19801 3005
+ 19802 1
* 2803 3009
* 19804 3009
= 19803 19805
imp 19806 89
all 19807
imp 19808 89
imp 19798 19809
imp 19799 89
* 2803 4771
* 19812 4771
+ 19813 1
* 51 4954
* 19815 4954
= 19814 19816
imp 19817 89
all 19818
imp 19819 89
imp 19811 19820
imp 19821 89
imp 19810 19822
imp 19823 89
imp 19824 89
imp 19800 19825
imp 19826 89
= 19727 0
imp 19828 89
= 3073 0
imp 19829 19830
* 1990 4862
* 51 19832
* 19833 19832
+ 19834 1
* 2803 3002
* 19836 3002
= 19835 19837
imp 19838 89
all 19839
imp 19840 89
imp 19829 19841
imp 19830 89
* 2803 4864
* 19844 4864
+ 19845 1
* 1990 4854
* 51 19847
* 19848 19847
= 19846 19849
imp 19850 89
all 19851
imp 19852 89
imp 19843 19853
imp 19854 89
imp 19842 19855
imp 19856 89
imp 19857 89
imp 19831 19858
imp 19859 89
+ 4864 19742
+ 19861 17
+ 1991 19727
+ 19863 127
= 19862 19864
+ 1999 2946
+ 19866 1
+ 3014 3073
+ 19868 5
= 19867 19869
imp 19870 15924
imp 19865 19871
imp 99 19872
imp 1104 19873
imp 19860 19874
imp 19827 19875
imp 19796 19876
imp 19794 19877
imp 19792 19878
imp 19790 19879
all 19880
all 19881
all 19882
* 4954 3005
= 19884 0
* 3009 4771
= 19886 0
* 19847 19832
= 19888 0
* 3002 142
= 19890 0
= 3005 0
imp 19892 89
= 4771 0
imp 19893 19894
* 51 3056
* 19896 3056
+ 19897 1
* 2826 3060
* 19899 3060
= 19898 19900
imp 19901 89
all 19902
imp 19903 89
imp 19893 19904
imp 19894 89
* 2826 4854
* 19907 4854
+ 19908 1
* 51 5064
* 19910 5064
= 19909 19911
imp 19912 89
all 19913
imp 19914 89
imp 19906 19915
imp 19916 89
imp 19905 19917
imp 19918 89
imp 19919 89
imp 19895 19920
imp 19921 89
= 19832 0
imp 19923 89
imp 19924 1553
* 2716 4951
* 51 19926
* 19927 19926
+ 19928 1
* 2826 3051
* 19930 3051
= 19929 19931
imp 19932 89
all 19933
imp 19934 89
imp 19924 19935
+ 18565 1
* 2716 4943
* 51 19938
* 19939 19938
= 19937 19940
imp 19941 89
all 19942
imp 19943 89
imp 1560 19944
imp 19945 89
imp 19936 19946
imp 19947 89
imp 19948 89
imp 19925 19949
imp 19950 89
+ 4954 19847
+ 19952 17
+ 3005 19832
+ 19954 127
= 19953 19955
+ 3009 3002
+ 19957 1
+ 4771 142
+ 19959 5
= 19958 19960
imp 19961 15951
imp 19956 19962
imp 99 19963
imp 1104 19964
imp 19951 19965
imp 19922 19966
imp 19891 19967
imp 19889 19968
imp 19887 19969
imp 19885 19970
all 19971
all 19972
all 19973
all 19974
* 5064 3056
= 19976 0
* 3060 4854
= 19978 0
* 19938 19926
= 19980 0
= 3056 0
imp 19982 89
= 4854 0
imp 19983 19984
* 51 3110
* 19986 3110
+ 19987 1
* 3102 3114
* 19989 3114
= 19988 19990
imp 19991 89
all 19992
imp 19993 89
imp 19983 19994
imp 19984 89
* 3102 4943
* 19997 4943
+ 19998 1
* 51 5178
* 20000 5178
= 19999 20001
imp 20002 89
all 20003
imp 20004 89
imp 19996 20005
imp 20006 89
imp 19995 20007
imp 20008 89
imp 20009 89
imp 19985 20010
imp 20011 89
= 19926 0
imp 20013 89
imp 20014 1553
* 3102 1973
* 2803 20016
* 51 20017
* 20018 20017
+ 20019 1
* 5160 998
= 20020 20021
imp 20022 89
all 20023
imp 20024 89
imp 20014 20025
* 5062 717
+ 20027 1
* 2803 5054
* 51 20029
* 20030 20029
= 20028 20031
imp 20032 89
all 20033
imp 20034 89
imp 1560 20035
imp 20036 89
imp 20026 20037
imp 20038 89
imp 20039 89
imp 20015 20040
imp 20041 89
+ 5064 19938
+ 20043 17
+ 3056 19926
+ 20045 127
= 20044 20046
+ 3060 717
+ 20048 1
+ 4854 142
+ 20050 5
= 20049 20051
imp 20052 4554
imp 20047 20053
imp 99 20054
imp 1104 20055
imp 20042 20056
imp 20012 20057
imp 1982 20058
imp 19981 20059
imp 19979 20060
imp 19977 20061
all 20062
all 20063
all 20064
all 20065
all 20066
* 5178 3110
= 20068 0
* 3114 4943
= 20070 0
* 20029 998
= 20072 0
= 3110 0
imp 20074 89
= 4943 0
imp 20075 20076
* 51 3164
* 20078 3164
+ 20079 1
* 3154 4811
* 20081 4811
= 20080 20082
imp 20083 89
all 20084
imp 20085 89
imp 20075 20086
imp 20076 89
* 3154 5054
* 20089 5054
+ 20090 1
* 3102 2803
* 51 20092
* 20093 20092
= 20091 20094
imp 20095 89
all 20096
imp 20097 89
imp 20088 20098
imp 20099 89
imp 20087 20100
imp 20101 89
imp 20102 89
imp 20077 20103
imp 20104 89
* 3260 998
= 2017 20106
imp 20107 89
all 20108
imp 20109 89
imp 1817 20110
* 3154 1990
* 2826 20112
* 51 20113
* 20114 20113
= 4923 20115
imp 20116 89
all 20117
imp 20118 89
imp 1560 20119
imp 20120 89
imp 20111 20121
imp 20122 89
imp 20123 89
imp 2016 20124
imp 20125 89
+ 5178 20029
+ 20127 17
+ 3110 998
+ 20129 127
= 20128 20130
+ 3114 717
+ 20132 1
+ 4943 142
+ 20134 5
= 20133 20135
imp 20136 4982
imp 20131 20137
imp 99 20138
imp 1104 20139
imp 20126 20140
imp 20105 20141
imp 1982 20142
imp 20073 20143
imp 20071 20144
imp 20069 20145
all 20146
all 20147
all 20148
all 20149
all 20150
all 20151
* 20092 3164
= 20153 0
* 4811 5054
= 20155 0
= 3164 0
imp 20157 89
= 5054 0
imp 20158 20159
* 51 4891
* 20161 4891
+ 20162 1
* 3208 4898
* 20164 4898
= 20163 20165
imp 20166 89
all 20167
imp 20168 89
imp 20158 20169
imp 20159 89
* 3208 20112
* 20172 20112
+ 20173 1
* 3154 2826
* 51 20175
* 20176 20175
= 20174 20177
imp 20178 89
all 20179
imp 20180 89
imp 20171 20181
imp 20182 89
imp 20170 20183
imp 20184 89
imp 20185 89
imp 20160 20186
imp 20187 89
= 2017 5026
imp 20189 89
all 20190
imp 20191 89
imp 1817 20192
= 5033 1381
imp 20194 89
all 20195
imp 20196 89
imp 1560 20197
imp 20198 89
imp 20193 20199
imp 20200 89
imp 20201 89
imp 2016 20202
imp 20203 89
+ 20092 1265
+ 20205 17
+ 3164 998
+ 20207 127
= 20206 20208
+ 4811 717
+ 20210 1
+ 5054 142
+ 20212 5
= 20211 20213
imp 20214 5094
imp 20209 20215
imp 99 20216
imp 1104 20217
imp 20204 20218
imp 20188 20219
imp 1982 20220
imp 1980 20221
imp 20156 20222
imp 20154 20223
all 20224
all 20225
all 20226
all 20227
all 20228
all 20229
all 20230
* 20175 4891
= 20232 0
* 4898 1261
= 20234 0
= 4891 0
imp 20236 89
imp 20237 1985
* 51 5001
* 20239 5001
+ 20240 1
* 3256 5008
* 20242 5008
= 20241 20243
imp 20244 89
all 20245
imp 20246 89
imp 20237 20247
* 3256 1383
* 20249 1383
+ 20250 1
* 3208 3102
* 51 20252
* 20253 20252
= 20251 20254
imp 20255 89
all 20256
imp 20257 89
imp 1998 20258
imp 20259 89
imp 20248 20260
imp 20261 89
imp 20262 89
imp 20238 20263
imp 20264 89
= 5148 1381
imp 20266 89
all 20267
imp 20268 89
imp 1560 20269
imp 20270 89
imp 5146 20271
imp 20272 89
imp 20273 89
imp 2016 20274
imp 20275 89
+ 20175 1265
+ 20277 17
+ 4891 998
+ 20279 127
= 20278 20280
+ 4898 717
+ 20282 1
= 20283 2047
imp 20284 5209
imp 20281 20285
imp 99 20286
imp 1104 20287
imp 20276 20288
imp 20265 20289
imp 1982 20290
imp 1980 20291
imp 20235 20292
imp 20233 20293
all 20294
all 20295
all 20296
all 20297
all 20298
all 20299
all 20300
all 20301
* 20252 5001
= 20303 0
= 5001 0
imp 20305 89
imp 20306 1985
* 51 5117
* 20308 5117
+ 20309 1
* 3305 1974
* 20311 1974
= 20310 20312
imp 20313 89
all 20314
imp 20315 89
imp 20306 20316
* 3305 1383
* 20318 1383
+ 20319 1
* 3256 3154
* 51 20321
* 20322 20321
= 20320 20323
imp 20324 89
all 20325
imp 20326 89
imp 1998 20327
imp 20328 89
imp 20317 20329
imp 20330 89
imp 20331 89
imp 20307 20332
imp 20333 89
+ 20252 1265
+ 20335 17
+ 5001 998
+ 20337 127
= 20336 20338
imp 2048 5325
imp 20339 20340
imp 99 20341
imp 1104 20342
imp 5275 20343
imp 20334 20344
imp 1982 20345
imp 1980 20346
imp 1978 20347
imp 20304 20348
all 20349
all 20350
all 20351
all 20352
all 20353
all 20354
all 20355
all 20356
all 20357
* 20321 1974
= 20359 0
* 5578 1974
= 1989 20361
imp 20362 89
all 20363
imp 20364 89
imp 1984 20365
* 3305 3208
* 51 20367
* 20368 20367
= 5361 20369
imp 20370 89
all 20371
imp 20372 89
imp 1998 20373
imp 20374 89
imp 20366 20375
imp 20376 89
imp 20377 89
imp 1986 20378
imp 20379 89
+ 20321 1265
+ 20381 17
= 20382 2042
imp 2048 5443
imp 20383 20384
imp 99 20385
imp 1104 20386
imp 5395 20387
imp 20380 20388
imp 1982 20389
imp 1980 20390
imp 1978 20391
imp 20360 20392
all 20393
all 20394
all 20395
all 20396
all 20397
all 20398
all 20399
all 20400
all 20401
all 20402
= 1989 5470
imp 20404 89
all 20405
imp 20406 89
imp 1984 20407
= 5478 2004
imp 20409 89
all 20410
imp 20411 89
imp 1998 20412
imp 20413 89
imp 20408 20414
imp 20415 89
imp 20416 89
imp 1986 20417
imp 20418 89
imp 2048 5558
imp 2043 20420
imp 99 20421
imp 1104 20422
imp 5512 20423
imp 20419 20424
imp 1982 20425
imp 1980 20426
imp 1978 20427
imp 1976 20428
all 20429
all 20430
all 20431
all 20432
all 20433
all 20434
all 20435
all 20436
all 20437
all 20438
all 20439
spec 2091 1974 2711
spec 20440 1384 20441
spec 20403 2240 20442
spec 20358 1411 20443
spec 20302 2253 20444
spec 20231 19388 20445
spec 20152 19391 20446
spec 20067 2249 20447
spec 19975 1262 20448
spec 19883 127 20449
spec 19788 17 20450
spec 19683 5 20451
spec 19574 1 20452
* 2229 3492
= 20454 0
imp 11803 20455
* 2266 2969
= 20457 0
imp 99 20458
all 20459
spec 2097 1383 2711
spec 20460 1265 20461
spec 20456 998 20462
mp 1980 20463 2711
mp 19466 20453 20464
* 2373 3492
= 20466 0
imp 2951 20467
spec 20460 717 20461
spec 20468 142 20469
mp 1982 20470 2711
mp 19464 20465 20471
* 2398 2393
= 20473 0
* 2207 1
= 20475 0
* 19414 3588
= 20477 0
imp 20476 20478
* 3612 3492
= 20480 0
imp 99 20481
all 20482
spec 2097 1261 2711
spec 20483 2398 20484
spec 20479 2393 20485
* 2207 2969
= 20487 0
imp 2951 20488
* 3025 2973
= 20490 0
imp 99 20491
all 20492
spec 2097 1974 2711
spec 20493 717 20494
spec 20489 142 20495
mp 1982 20496 2711
mp 20474 20486 20497
mp 19462 20472 20498
* 1977 3588
= 20500 0
imp 11803 20501
spec 20483 1265 20484
spec 20502 998 20503
mp 1980 20504 2711
mp 19460 20499 20505
* 2961 1265
= 1382 20507
imp 20508 89
all 20509
imp 20510 89
imp 1378 20511
= 15812 4611
imp 20513 89
all 20514
imp 20515 89
imp 207 20516
imp 20517 89
imp 20512 20518
imp 20519 89
imp 20520 89
imp 11728 20521
imp 20522 89
imp 19476 11788
imp 11788 89
* 2002 2266
* 20526 2266
+ 20527 1
= 20528 19494
imp 20529 89
all 20530
imp 20531 89
imp 20525 20532
imp 20533 89
imp 19488 20534
imp 20535 89
imp 20536 89
imp 20524 20537
imp 20538 89
imp 20523 20539
= 4662 2050
imp 20541 89
all 20542
imp 20543 89
imp 1998 20544
= 2058 4674
imp 20546 89
all 20547
imp 20548 89
imp 207 20549
imp 20550 89
imp 20545 20551
imp 20552 89
imp 20553 89
imp 5995 20554
imp 20555 89
= 2969 0
imp 19584 20557
* 1990 3078
* 20559 3078
= 19589 20560
imp 20561 89
all 20562
imp 20563 89
imp 19584 20564
imp 20557 89
* 1990 3025
* 20567 3025
+ 20568 1
= 20569 19602
imp 20570 89
all 20571
imp 20572 89
imp 20566 20573
imp 20574 89
imp 20565 20575
imp 20576 89
imp 20577 89
imp 20558 20578
imp 20579 89
imp 20556 20580
all 20581
= 2764 1988
imp 20583 89
all 20584
imp 20585 89
imp 207 20586
imp 20587 89
imp 15876 20588
imp 20589 89
imp 20590 89
imp 1134 20591
imp 20592 89
= 3078 0
imp 20594 89
imp 20595 13251
* 51 3128
* 20597 3128
+ 20598 1
* 2716 2049
* 20600 2049
= 20599 20601
imp 20602 89
all 20603
imp 20604 89
imp 20595 20605
imp 13251 89
* 2716 2056
* 20608 2056
+ 20609 1
= 20610 19711
imp 20611 89
all 20612
imp 20613 89
imp 20607 20614
imp 20615 89
imp 20606 20616
imp 20617 89
imp 20618 89
imp 20596 20619
imp 20620 89
imp 20593 20621
all 20622
all 20623
imp 5886 89
= 3026 0
imp 20625 20626
* 51 3119
* 20628 3119
+ 20629 1
* 2803 3065
* 20631 3065
= 20630 20632
imp 20633 89
all 20634
imp 20635 89
imp 20625 20636
imp 20626 89
* 2803 2762
* 20639 2762
+ 20640 1
* 51 3160
* 20642 3160
= 20641 20643
imp 20644 89
all 20645
imp 20646 89
imp 20638 20647
imp 20648 89
imp 20637 20649
imp 20650 89
imp 20651 89
imp 20627 20652
imp 20653 89
imp 15924 20654
all 20655
all 20656
all 20657
* 2826 1138
* 20659 1138
= 2146 20660
imp 20661 89
all 20662
imp 20663 89
imp 2141 20664
* 2826 718
* 20666 718
+ 20667 1
= 20668 2159
imp 20669 89
all 20670
imp 20671 89
imp 2154 20672
imp 20673 89
imp 20665 20674
imp 20675 89
imp 20676 89
imp 2143 20677
imp 20678 89
imp 15951 20679
all 20680
all 20681
all 20682
all 20683
spec 2176 1974 2711
spec 20684 1383 20685
spec 20658 1265 20686
spec 20624 998 20687
spec 20582 717 20688
spec 20540 142 20689
mp 2227 20690 2711
mp 19458 20506 20691
imp 4886 89
imp 20693 1815
* 51 2214
* 20695 2214
+ 20696 1
* 2960 1261
= 20697 20698
imp 20699 89
all 20700
imp 20701 89
imp 20693 20702
* 2372 1265
+ 20704 1
* 51 2207
* 20706 2207
= 20705 20707
imp 20708 89
all 20709
imp 20710 89
imp 1817 20711
imp 20712 89
imp 20703 20713
imp 20714 89
imp 20715 89
imp 20694 20716
imp 20717 89
= 2214 0
imp 20719 89
imp 20720 206
* 51 2968
* 20722 2968
+ 20723 1
* 2375 1383
= 20724 20725
imp 20726 89
all 20727
imp 20728 89
imp 20720 20729
* 51 2961
* 20731 2961
= 15812 20732
imp 20733 89
all 20734
imp 20735 89
imp 207 20736
imp 20737 89
imp 20730 20738
imp 20739 89
imp 20740 89
imp 20721 20741
imp 20742 89
imp 19507 5813
imp 5813 89
* 2002 3612
* 20746 3612
+ 20747 1
= 20748 19527
imp 20749 89
all 20750
imp 20751 89
imp 20745 20752
imp 20753 89
imp 19520 20754
imp 20755 89
imp 20756 89
imp 20744 20757
imp 20758 89
imp 20743 20759
= 2968 0
imp 20761 89
imp 20762 206
* 51 4697
* 20764 4697
+ 20765 1
= 20766 2050
imp 20767 89
all 20768
imp 20769 89
imp 20762 20770
* 51 3014
* 20772 3014
= 2058 20773
imp 20774 89
all 20775
imp 20776 89
imp 207 20777
imp 20778 89
imp 20771 20779
imp 20780 89
imp 20781 89
imp 20763 20782
imp 20783 89
imp 19615 11788
* 1990 2259
* 20786 2259
= 19621 20787
imp 20788 89
all 20789
imp 20790 89
imp 19615 20791
* 1990 2266
* 20793 2266
+ 20794 1
= 20795 19635
imp 20796 89
all 20797
imp 20798 89
imp 20525 20799
imp 20800 89
imp 20792 20801
imp 20802 89
imp 20803 89
imp 20785 20804
imp 20805 89
imp 20784 20806
all 20807
* 51 4771
* 20809 4771
= 2764 20810
imp 20811 89
all 20812
imp 20813 89
imp 207 20814
imp 20815 89
imp 15876 20816
imp 20817 89
imp 20818 89
imp 1134 20819
imp 20820 89
imp 7901 89
imp 20822 20557
* 51 3133
* 20824 3133
+ 20825 1
* 2716 3078
* 20827 3078
= 20826 20828
imp 20829 89
all 20830
imp 20831 89
imp 20822 20832
* 2716 3025
* 20834 3025
+ 20835 1
= 20836 19744
imp 20837 89
all 20838
imp 20839 89
imp 20566 20840
imp 20841 89
imp 20833 20842
imp 20843 89
imp 20844 89
imp 20823 20845
imp 20846 89
imp 20821 20847
all 20848
all 20849
* 2803 2049
* 20851 2049
= 20599 20852
imp 20853 89
all 20854
imp 20855 89
imp 20595 20856
* 2803 2056
* 20858 2056
+ 20859 1
* 51 6399
* 20861 6399
= 20860 20862
imp 20863 89
all 20864
imp 20865 89
imp 20607 20866
imp 20867 89
imp 20857 20868
imp 20869 89
imp 20870 89
imp 20596 20871
imp 20872 89
imp 15924 20873
all 20874
all 20875
all 20876
spec 20684 1261 20685
spec 20877 2398 20878
spec 20850 2393 20879
spec 20808 1265 20880
spec 20760 998 20881
imp 20566 1377
* 51 3025
* 20884 3025
+ 20885 1
= 20886 20725
imp 20887 89
all 20888
imp 20889 89
imp 20566 20890
* 2379 1261
+ 20892 1
= 20893 20732
imp 20894 89
all 20895
imp 20896 89
imp 1378 20897
imp 20898 89
imp 20891 20899
imp 20900 89
imp 20901 89
imp 20883 20902
imp 20903 89
imp 20523 20904
imp 20607 1985
* 51 2056
* 20907 2056
+ 20908 1
= 20909 1992
imp 20910 89
all 20911
imp 20912 89
imp 20607 20913
* 51 2049
* 20915 2049
= 2001 20916
imp 20917 89
all 20918
imp 20919 89
imp 1998 20920
imp 20921 89
imp 20914 20922
imp 20923 89
imp 20924 89
imp 20906 20925
imp 20926 89
imp 20556 20927
all 20928
imp 20638 623
* 51 2762
* 20931 2762
+ 20932 1
= 20933 4201
imp 20934 89
all 20935
imp 20936 89
imp 20638 20937
* 51 3065
* 20939 3065
= 4424 20940
imp 20941 89
all 20942
imp 20943 89
imp 984 20944
imp 20945 89
imp 20938 20946
imp 20947 89
imp 20948 89
imp 20930 20949
imp 20950 89
imp 20593 20951
all 20952
all 20953
= 3076 0
imp 20955 89
imp 20956 623
* 51 2804
* 20958 2804
+ 20959 1
* 4952 142
= 20960 20961
imp 20962 89
all 20963
imp 20964 89
imp 20956 20965
* 3108 127
+ 20967 1
* 51 3120
* 20969 3120
= 20968 20970
imp 20971 89
all 20972
imp 20973 89
imp 984 20974
imp 20975 89
imp 20966 20976
imp 20977 89
imp 20978 89
imp 20957 20979
imp 20980 89
imp 15924 20981
all 20982
all 20983
all 20984
spec 2205 1974 2711
spec 20985 1265 20986
spec 20954 998 20987
spec 20929 717 20988
spec 20905 142 20989
mp 2227 20990 2711
mp 20718 20882 20991
mp 19427 20692 20992
mp 1104 20993 2711
mp 99 20994 2711
= 19540 8170
+ 2232 2385
* 11911 998
* 11907 717
+ 20998 20999
+ 20997 21000
= 21001 1
* 142 4107
+ 21003 3586
= 1 19541
= 19541 1
+ 3586 21003
+ 3367 1
+ 1 3367
= 21008 21009
spec 15 3586 2711
spec 21010 21003 21011
+ 3586 19391
+ 3367 19399
= 21014 21008
= 19399 1
* 1261 4074
* 1383 4075
= 21018 1
* 3839 1974
spec 3844 1974 3845
* 2598 1974
* 1411 1973
= 21023 3687
refl 21022
law 21025
subst 21024 2598 3839 3850 21026
= 1 21023
spec 3857 1974 3858
subst 21028 21022 21017 21029 21026
subst 21019 21022 21020 21027 21030
subst 21019 21020 21003 21021 21031
= 19399 3588
refl 19391
law 21034
subst 21033 2393 4074 4142 21035
subst 21016 21017 21003 21032 21036
refl 21013
law 21038
subst 21015 19391 21003 21037 21039
+ 1 19399
= 19541 21041
refl 19392
law 21043
subst 21042 2240 3586 4013 21044
subst 21006 21013 21007 21040 21045
subst 21006 21007 21004 21012 21046
subst 21005 19392 21004 21047 21044
+ 3586 2244
+ 3367 21000
= 21050 21008
= 21000 1
+ 0 21003
spec 3 21003 2711
+ 0 2243
+ 0 20999
= 21056 2
= 20999 1
* 4107 142
* 12357 717
= 21060 1
* 12357 1
* 1383 2969
= 21062 21063
spec 3616 1974 3617
spec 21064 142 21065
subst 21061 19391 21017 21036 21066
subst 21061 21017 21003 21032 21067
= 20999 3544
= 11907 1
+ 4107 0
add0 4107
law 21072
+ 12357 1
= 12358 21074
refl 12324
law 21076
subst 21075 356 0 11058 21077
= 11907 12751
spec 3688 1261 3689
refl 2230
law 21081
subst 21079 2229 4107 21080 21082
subst 21070 12324 21071 21078 21083
subst 21070 21071 4107 21073 21084
refl 2243
law 21086
subst 21069 2230 4107 21085 21087
subst 21058 21059 21003 21068 21088
refl 21055
law 21090
subst 21057 2243 21003 21089 21091
+ 1 20999
= 21000 21093
= 20998 1
= 20998 3638
= 11911 1
= 11911 13015
refl 2234
law 21099
subst 21098 2232 0 3554 21100
subst 21097 13007 1645 13014 21101
subst 21097 1645 0 8797 21102
refl 2242
law 21104
subst 21096 2234 0 21103 21105
subst 21095 1435 0 7732 21106
refl 2244
law 21108
subst 21094 2242 0 21107 21109
subst 21052 21055 21053 21092 21110
subst 21052 21053 21003 21054 21111
refl 21049
law 21113
subst 21051 2244 21003 21112 21114
+ 1 21000
= 21001 21116
= 20997 1
+ 0 3586
spec 3 3586 2711
+ 0 2240
+ 0 2385
= 21122 2
refl 21121
law 21124
subst 21123 2240 3586 4013 21125
= 20997 4017
refl 2241
law 21128
subst 21127 2239 0 13017 21129
subst 21118 21121 21119 21126 21130
subst 21118 21119 3586 21120 21131
refl 2245
law 21133
subst 21117 2241 3586 21132 21134
subst 21002 21049 21007 21115 21135
subst 21002 21007 21004 21012 21136
subst 21002 21004 19392 21048 21137
+ 21001 142
= 9572 21139
+ 2229 2239
* 11907 998
* 11911 717
+ 21142 21143
+ 21141 21144
= 21145 1
* 717 4107
+ 21147 4077
= 1 19539
= 19539 1
+ 4077 21147
spec 4110 21147 4111
+ 4077 19388
+ 4107 19414
= 21154 4108
= 19414 1
* 1261 3490
* 1383 3366
= 21158 1
* 3584 1974
spec 3590 1974 3596
* 1495 1974
* 2240 1973
= 21163 3687
refl 21162
law 21165
subst 21164 1495 3584 3604 21166
= 1 21163
spec 3611 1974 3618
subst 21168 21162 21157 21169 21166
subst 21159 21162 21160 21167 21170
subst 21159 21160 21147 21161 21171
= 19414 3588
refl 19388
law 21174
subst 21173 2398 3490 4045 21175
subst 21156 21157 21147 21172 21176
refl 21153
law 21178
subst 21155 19388 21147 21177 21179
+ 1 19414
= 19539 21181
refl 19389
law 21183
subst 21182 1384 4077 4122 21184
subst 21150 21153 21151 21180 21185
subst 21150 21151 21148 21152 21186
subst 21149 19389 21148 21187 21184
+ 4077 2236
+ 4107 21144
= 21190 4108
= 21144 1
+ 21147 0
add0 21147
law 21194
+ 21147 2235
* 998 12357
+ 21197 21143
+ 21197 1
= 21198 21199
= 21143 1
= 21143 3544
refl 2235
law 21203
subst 21202 2234 0 21103 21204
subst 21201 1443 0 7699 21205
refl 21196
law 21207
subst 21200 2235 0 21206 21208
+ 1 21143
= 21144 21210
= 21142 1
* 4107 717
* 12357 998
= 21214 1
spec 21064 717 21065
subst 21215 19388 21157 21176 21216
subst 21215 21157 21147 21172 21217
= 21142 3638
refl 2231
law 21220
subst 21219 2230 4107 21085 21221
subst 21212 21213 21147 21218 21222
refl 2236
law 21224
subst 21211 2231 21147 21223 21225
subst 21192 21196 21193 21209 21226
subst 21192 21193 21147 21195 21227
refl 21189
law 21229
subst 21191 2236 21147 21228 21230
+ 1 21144
= 21145 21232
= 21141 1
+ 4077 1427
+ 4107 2239
= 21236 4108
refl 21235
law 21238
subst 21237 1427 0 15992 21239
= 21141 15996
refl 2228
law 21242
subst 21241 1384 4077 4122 21243
subst 21234 21235 13125 21240 21244
subst 21234 13125 4077 13127 21245
refl 2237
law 21247
subst 21233 2228 4077 21246 21248
subst 21146 21189 21151 21231 21249
subst 21146 21151 21148 21152 21250
subst 21146 21148 19389 21188 21251
subst 21140 2237 19389 21252 2711
subst 20996 2245 19392 21138 21253
mp 19394 20995 21254
+ 19544 5
= 21256 42
+ 1427 2398
+ 2232 1384
+ 21258 21259
= 21260 1
+ 3488 4076
= 1 19546
= 19546 1
+ 3488 1262
+ 3490 1384
+ 3490 1
= 21266 21267
refl 21265
law 21269
subst 21268 1262 4076 4116 21270
= 19546 4120
refl 19385
law 21273
subst 21272 2253 3488 3509 21274
subst 21264 21265 21262 21271 21275
subst 21263 19385 21262 21276 21274
+ 3488 2255
+ 3490 21259
= 21279 21267
= 21259 1
= 21259 4120
refl 2255
law 21283
subst 21282 2239 0 13017 21284
subst 21281 16020 16018 16025 21285
subst 21281 16018 4076 16019 21286
refl 21278
law 21288
subst 21280 2255 4076 21287 21289
+ 1 21259
= 21260 21291
= 21258 1
+ 0 3488
spec 3 3488 2711
+ 0 2253
+ 0 2398
= 21297 2
refl 21296
law 21299
subst 21298 2253 3488 3509 21300
+ 1 2398
= 21258 21302
refl 2254
law 21304
subst 21303 1435 0 7732 21305
subst 21293 21296 21294 21301 21306
subst 21293 21294 3488 21295 21307
refl 2256
law 21309
subst 21292 2254 3488 21308 21310
subst 21261 21278 21262 21290 21311
subst 21261 21262 19385 21277 21312
+ 21260 17
= 13 21314
+ 2373 1435
+ 1977 2239
+ 21316 21317
= 21318 1
+ 3841 3978
= 1 19544
= 19544 1
+ 3841 2249
+ 3722 1977
+ 3722 1
= 21324 21325
refl 21323
law 21327
subst 21326 2249 3978 4019 21328
+ 1 1977
= 19544 21330
refl 19383
law 21332
subst 21331 1411 3841 3898 21333
subst 21322 21323 21320 21329 21334
subst 21321 19383 21320 21335 21333
+ 3841 2250
+ 3722 21317
= 21338 21325
= 21317 1
+ 3978 1427
+ 4004 2239
= 21342 4005
refl 21341
law 21344
subst 21343 1427 0 15992 21345
= 21317 15996
refl 2250
law 21348
subst 21347 2249 3978 4019 21349
subst 21340 21341 14602 21346 21350
subst 21340 14602 3978 14604 21351
refl 21337
law 21353
subst 21339 2250 3978 21352 21354
+ 1 21317
= 21318 21356
= 21316 1
+ 3841 0
add0 3841
law 21360
+ 3841 1443
+ 3722 1435
= 21363 21325
refl 21362
law 21365
subst 21364 1443 0 7699 21366
= 21316 7703
refl 2248
law 21369
subst 21368 1411 3841 3898 21370
subst 21358 21362 21359 21367 21371
subst 21358 21359 3841 21361 21372
refl 2251
law 21374
subst 21357 2248 3841 21373 21375
subst 21319 21337 21320 21355 21376
subst 21319 21320 19383 21336 21377
subst 21315 2251 19383 21378 2711
subst 21257 2256 19385 21313 21379
mp 19387 21255 21380
intro 21381
intro 21382
intro 21383
intro 21384
intro 21385
intro 21386
intro 21387
gen 21388
gen 21389
gen 21390
gen 21391
gen 21392
gen 21393
gen 21394
gen 21395
gen 21396
gen 21397
gen 21398
mp 2297 19382 21399
intro 21400
mul0 142
law 21402
subst 5994 0 1 9488 21403
mp 2142 2711 21404
intro 21405
mp 207 10952 21406
intro 21407
mp 2178 2711 21408
* 717 1145
+ 21410 1
= 21411 2182
imp 21412 89
all 21413
imp 21414 89
= 2181 21410
imp 21416 89
all 21417
imp 21418 89
* 51 1240
* 21420 1240
+ 21421 1
* 998 1241
= 21422 21423
imp 21424 89
all 21425
imp 21426 89
+ 21423 1
= 21428 5
imp 21429 89
all 21430
imp 21431 89
= 21422 5
imp 21433 89
all 21434
imp 21435 89
imp 21432 21436
imp 21427 21437
* 51 1675
* 21439 1675
+ 21440 1
= 21441 17
imp 21442 89
all 21443
imp 21444 89
= 21441 5
imp 21446 89
all 21447
imp 21448 89
imp 123 21449
imp 21445 21450
all 21451
* 142 16524
* 51 753
* 21454 753
spec 140 21455 2711
spec 21452 21453 21456
spec 21438 10265 21457
= 21455 21453
= 2180 1
imp 21460 21436
spec 125 21455 2711
spec 21461 21453 21462
= 1 21410
= 21410 1
= 21410 720
refl 21453
law 21467
subst 21466 16524 17112 17215 21468
subst 21465 18372 18328 18413 21469
subst 21464 21453 18328 21470 21468
* 6893 6893
= 21472 1
subst 21473 18379 18328 18399 18401
* 6679 753
* 6893 718
= 21476 7509
refl 21475
law 21478
subst 21477 753 6679 7517 21479
* 1 718
= 2180 21481
= 2179 1
* 51 6679
spec 56 6679 2711
= 2179 55
refl 21454
law 21487
subst 21486 753 6679 7517 21488
subst 21483 21484 6679 21485 21489
refl 21455
law 21491
subst 21482 21454 6679 21490 21492
subst 21460 21475 18400 21480 21493
subst 21460 18400 18328 21474 21494
subst 21460 18328 21453 21471 21495
mp 21459 21463 21496
mp 21419 21458 21497
* 717 1148
+ 21499 1
= 21500 2182
imp 21501 89
all 21502
imp 21503 89
= 21411 21499
imp 21505 89
all 21506
imp 21507 89
* 998 4405
= 21428 21509
imp 21510 89
all 21511
imp 21512 89
+ 21509 1
= 21514 5
imp 21515 89
all 21516
imp 21517 89
imp 21518 21432
imp 21513 21519
* 1265 1676
+ 21521 1
= 21522 17
imp 21523 89
all 21524
imp 21525 89
= 21522 5
imp 21527 89
all 21528
imp 21529 89
imp 123 21530
imp 21526 21531
all 21532
* 142 1136
spec 140 21453 2711
spec 21533 21534 21535
spec 21520 10265 21536
= 7602 717
imp 21538 89
all 21539
imp 21540 89
= 2876 998
imp 21542 89
all 21543
imp 21544 89
= 21428 2126
imp 21546 89
all 21547
imp 21548 89
imp 17615 21549
imp 21545 21550
+ 1265 1
= 21552 1265
imp 21553 89
all 21554
imp 21555 89
+ 1927 1
= 21557 1934
imp 21558 89
all 21559
imp 21560 89
imp 123 21561
imp 21556 21562
all 21563
= 2902 127
imp 21565 89
all 21566
imp 21567 89
+ 1272 1
= 21569 163
imp 21570 89
all 21571
imp 21572 89
imp 123 21573
imp 21568 21574
all 21575
all 21576
spec 172 142 2711
spec 21577 142 21578
spec 21564 16524 21579
spec 21551 1136 21580
spec 107 142 2711
mp 21541 21581 21582
mp 1152 21583 10994
mp 21508 21537 21584
= 21534 10265
= 21499 1
imp 21587 21518
spec 125 21534 2711
spec 21588 10265 21589
= 1 2182
= 2182 1
* 6664 127
* 5989 142
= 21594 1
* 127 872
* 142 1981
= 21597 753
refl 21596
law 21599
subst 21598 872 6664 6961 21600
spec 6955 127 6956
subst 21595 21596 16614 21601 21602
= 2182 6679
refl 10265
law 21605
subst 21604 872 6664 6961 21606
subst 21592 21593 16614 21603 21607
subst 21591 10265 16614 21608 21606
* 142 6577
* 717 6583
= 21611 1
spec 6968 127 6969
subst 21591 10265 21610 21613 21606
subst 21612 10265 21593 21607 21614
subst 21612 21593 21596 21602 21615
subst 21612 21596 16614 21601 21616
= 21499 720
refl 21534
law 21619
subst 21618 1136 6577 17225 21620
subst 21587 21610 16614 21617 21621
subst 21587 16614 10265 21609 21622
mp 21586 21590 21623
mp 21504 21585 21624
mp 21415 21498 21625
intro 21626
mp 207 21627 21406
intro 21628
mp 2187 2711 21629
* 717 1136
+ 21631 1
= 21632 2189
imp 21633 89
all 21634
imp 21635 89
= 1731 21631
imp 21637 89
all 21638
imp 21639 89
* 998 1148
= 1233 21641
imp 21642 89
all 21643
imp 21644 89
+ 21641 1
= 21646 5
imp 21647 89
all 21648
imp 21649 89
= 1233 5
imp 21651 89
all 21652
imp 21653 89
imp 21650 21654
imp 21645 21655
* 51 751
* 21657 751
= 1670 17
imp 21659 89
all 21660
imp 21661 89
= 1670 5
imp 21663 89
all 21664
imp 21665 89
imp 123 21666
imp 21662 21667
all 21668
* 142 1324
spec 140 2099 2711
spec 21669 21670 21671
spec 21656 21658 21672
= 2099 21670
imp 17362 21654
spec 125 2099 2711
spec 21675 21670 21676
= 1 21631
= 21631 1
= 6607 1
= 1 1235
spec 7069 17 7070
subst 21681 2099 6578 21682 17373
subst 21680 2099 17363 17374 21683
subst 21680 17363 9060 17369 21684
subst 21680 9060 9007 17368 21685
= 21631 720
= 1136 6747
spec 56 17 2711
refl 1324
law 21690
subst 21688 1323 17 21689 21691
refl 21670
law 21693
subst 21687 1324 478 21692 21694
subst 21679 6578 9007 21686 21695
subst 21678 21670 9007 21696 21694
subst 17362 9007 21670 21697 17375
mp 21674 21677 21698
mp 21640 21673 21699
* 717 1139
+ 21701 1
= 21702 2189
imp 21703 89
all 21704
imp 21705 89
= 21632 21701
imp 21707 89
all 21708
imp 21709 89
* 998 10822
= 21646 21711
imp 21712 89
all 21713
imp 21714 89
+ 21711 1
= 21716 5
imp 21717 89
all 21718
imp 21719 89
imp 21720 21650
imp 21715 21721
* 1265 4405
+ 21723 1
= 21724 17
imp 21725 89
all 21726
imp 21727 89
= 21724 5
imp 21729 89
all 21730
imp 21731 89
imp 123 21732
imp 21728 21733
all 21734
* 142 2428
spec 140 21670 2711
spec 21735 21736 21737
spec 21722 21658 21738
= 1162 5
imp 21740 89
all 21741
imp 21742 89
= 21646 2126
imp 21744 89
all 21745
imp 21746 89
imp 21743 21747
imp 21545 21748
spec 21564 1324 21579
spec 21749 2428 21750
mp 21541 21751 21582
mp 1143 21752 10948
mp 21710 21739 21753
= 21736 21658
= 21701 1
imp 21756 21720
spec 125 21736 2711
spec 21757 21658 21758
* 5 7221
= 1 2189
= 2189 1
* 6845 6845
* 1012 1012
= 21764 1
* 5 7223
* 17 7224
= 21767 70
refl 21766
law 21769
subst 21768 7223 7221 7238 21770
spec 6980 6845 6981
subst 21765 21766 21760 21771 21772
* 6845 751
* 1012 1138
= 21775 6978
refl 21774
law 21777
subst 21776 751 6845 6929 21778
= 2189 6933
= 2188 1
* 51 6845
spec 56 6845 2711
= 2188 55
refl 21657
law 21785
subst 21784 751 6845 6929 21786
subst 21781 21782 6845 21783 21787
refl 21658
law 21789
subst 21780 21657 6845 21788 21790
subst 21762 21774 21763 21779 21791
subst 21762 21763 21760 21773 21792
subst 21761 21658 21760 21793 21790
* 142 9091
* 717 17273
= 21796 1
* 751 6845
* 1138 1012
= 21799 17300
refl 21798
law 21801
subst 21800 751 6845 6929 21802
= 1 21799
spec 6992 6845 6993
subst 21804 21798 21795 21805 21802
subst 21797 21798 21763 21803 21806
subst 21797 21763 21766 21772 21807
subst 21797 21766 21760 21771 21808
= 21701 720
= 1139 1
* 1012 17
= 21812 1
subst 21813 9143 9091 17320 17322
subst 21811 17321 9091 21814 17326
refl 21736
law 21816
subst 21810 2428 9091 21815 21817
subst 21756 21795 21760 21809 21818
subst 21756 21760 21658 21794 21819
mp 21755 21759 21820
mp 21706 21754 21821
mp 21636 21700 21822
intro 21823
mp 2194 21630 21824
intro 21825
mp 2197 21409 21826
intro 21827
intro 21828
mp 1153 2711 2711
intro 21830
intro 21831
mp 1155 2711 21832
intro 21833
dne 21834
mp 1153 21829 21835
intro 21836
mp 1144 2711 2711
intro 21838
intro 21839
mp 1155 2711 21840
intro 21841
dne 21842
mp 1144 21837 21843
intro 21844
mp 1156 2711 2711
intro 21846
intro 21847
mp 1158 2711 21848
intro 21849
dne 21850
mp 1156 21845 21851
intro 21852
mp 1158 2711 10985
intro 21854
dne 21855
mp 1134 21853 21856
intro 21857
mp 1159 21858 2711
intro 21859
gen 21860
gen 21861
gen 21862
gen 21863
gen 21864
mp 2206 21401 21865
intro 21866
subst 278 1 0 10948 9487
subst 5994 0 1 21868 21403
intro 21869
subst 5994 0 17 9483 21403
mp 2140 2711 21871
intro 21872
mp 984 21870 21873
intro 21874
mp 2143 2711 21875
* 21782 6845
+ 21877 1
* 1265 2104
* 21879 2104
= 21878 21880
imp 21881 89
all 21882
imp 21883 89
imp 1680 21884
= 4418 1273
imp 21886 89
all 21887
imp 21888 89
* 51 6893
* 21890 6893
+ 21891 1
* 1261 2108
* 21893 2108
= 21892 21894
imp 21895 89
all 21896
imp 21897 89
imp 21889 21898
all 21899
* 18136 2104
+ 21901 1
* 1383 2108
* 21903 2108
= 21902 21904
imp 21905 89
all 21906
imp 21907 89
imp 1461 21908
all 21909
all 21910
= 1137 2099
imp 21912 89
all 21913
imp 21914 89
= 21902 2110
imp 21916 89
all 21917
imp 21918 89
imp 21915 21919
all 21920
all 21921
all 21922
spec 2119 51 2711
spec 21923 717 21924
spec 21911 17 21925
spec 21900 5 21926
spec 21885 142 21927
mp 2124 21928 10948
intro 21929
mp 984 21930 21873
intro 21931
mp 2153 2711 21932
= 10124 4405
imp 21934 89
all 21935
imp 21936 89
* 1265 2108
* 21938 2108
+ 21939 1
= 21940 21891
imp 21941 89
all 21942
imp 21943 89
imp 21937 21944
* 6255 127
+ 21946 1
= 21947 1324
imp 21948 89
all 21949
imp 21950 89
* 1261 2104
* 21952 2104
+ 21953 1
* 51 2108
* 21955 2108
= 21954 21956
imp 21957 89
all 21958
imp 21959 89
imp 21951 21960
all 21961
* 6370 127
+ 21963 1
= 21964 1324
imp 21965 89
all 21966
imp 21967 89
* 1383 2104
* 21969 2104
+ 21970 1
= 21971 21956
imp 21972 89
all 21973
imp 21974 89
imp 21968 21975
all 21976
all 21977
+ 15726 1
= 21979 2099
imp 21980 89
all 21981
imp 21982 89
* 1974 2104
* 21984 2104
+ 21985 1
= 21986 2110
imp 21987 89
all 21988
imp 21989 89
imp 21983 21990
all 21991
all 21992
all 21993
spec 2119 717 2711
spec 21994 51 21995
spec 21978 1 21996
spec 21962 127 21997
spec 21945 142 21998
mp 2132 21999 10994
intro 22000
mp 207 22001 21406
intro 22002
mp 2164 21933 22003
intro 22004
mp 2167 21876 22005
intro 22006
intro 22007
mp 2133 2711 2711
intro 22009
intro 22010
mp 2135 2711 22011
intro 22012
dne 22013
mp 2133 22008 22014
intro 22015
mp 2125 2711 2711
intro 22017
intro 22018
mp 2135 2711 22019
intro 22020
dne 22021
mp 2125 22016 22022
intro 22023
mp 2136 2711 2711
intro 22025
intro 22026
mp 2138 2711 22027
intro 22028
dne 22029
mp 2136 22024 22030
intro 22031
mp 2138 2711 10985
intro 22033
dne 22034
mp 1134 22032 22035
intro 22036
mp 2139 22037 2711
intro 22038
gen 22039
gen 22040
gen 22041
gen 22042
gen 22043
gen 22044
mp 2177 21867 22045
intro 22046
* 377 1235
+ 22048 1
= 22049 2110
imp 22050 89
all 22051
imp 22052 89
= 2107 22048
imp 22054 89
all 22055
imp 22056 89
* 998 1017
* 22058 1017
+ 22059 1
* 478 1232
= 22060 22061
imp 22062 89
all 22063
imp 22064 89
+ 22061 1
= 22066 5
imp 22067 89
all 22068
imp 22069 89
= 22060 5
imp 22071 89
all 22072
imp 22073 89
imp 22070 22074
imp 22065 22075
* 127 64
* 22077 64
* 1265 6647
* 22079 6647
+ 22080 1
= 22081 17
imp 22082 89
all 22083
imp 22084 89
= 22081 5
imp 22086 89
all 22087
imp 22088 89
imp 123 22089
imp 22085 22090
all 22091
* 1089 2099
* 142 7029
* 22094 7029
spec 140 22095 2711
spec 22092 22093 22096
spec 22076 22078 22097
= 22095 22093
= 2106 1
imp 22100 22074
spec 125 22095 2711
spec 22101 22093 22102
* 1 9007
* 1 22104
= 1 22048
= 22048 1
* 1089 9007
* 377 1
* 5 59
= 22109 22110
spec 85 1 7414
spec 22111 9007 22112
= 22048 22109
refl 22093
law 22115
subst 22114 2099 9007 17375 22116
subst 22107 22108 22105 22113 22117
subst 22106 22093 22105 22118 22116
* 9043 7029
* 6941 2104
= 22121 1
* 1017 7029
* 1 22123
* 6647 2104
* 5 22125
= 22126 59
= 22125 1
* 17 9043
= 7126 1
* 7029 1017
spec 9103 1017 9104
* 70 1017
= 7131 16760
refl 22133
law 22135
subst 22134 70 7029 9109 22136
= 1 7131
spec 6860 1017 9114
subst 22138 22133 22129 22139 22136
subst 22130 22133 22131 22137 22140
subst 22130 22131 22104 22132 22141
* 17 22094
* 127 2105
= 22144 342
= 2105 1
* 1 161
* 5 1234
= 22148 59
refl 22147
law 22150
subst 22149 161 1017 7062 22151
* 6679 17
spec 7511 17 7512
* 753 17
* 718 127
= 22156 6747
refl 22155
law 22158
subst 22157 753 6679 7517 22159
= 1 22156
spec 6692 17 7522
subst 22161 22155 22094 22162 22159
subst 22146 22155 22153 22160 22163
subst 22146 22153 22147 22154 22164
subst 22146 22147 9043 22152 22165
refl 22143
law 22167
subst 22145 22094 9043 22166 22168
spec 7056 7029 7057
subst 22128 22143 22129 22169 22170
subst 22128 22129 22104 22142 22171
refl 22124
law 22173
subst 22127 22123 22104 22172 22174
spec 17973 7029 17974
subst 22122 22124 22105 22175 22176
* 1 2104
= 2106 22178
refl 22095
law 22180
subst 22179 22094 9043 22166 22181
subst 22100 22120 22105 22177 22182
subst 22100 22105 22093 22119 22183
mp 22099 22103 22184
mp 22057 22098 22185
* 377 2099
+ 22187 1
= 22188 2110
imp 22189 89
all 22190
imp 22191 89
= 22049 22187
imp 22193 89
all 22194
imp 22195 89
* 478 1235
= 22066 22197
imp 22198 89
all 22199
imp 22200 89
+ 22197 1
= 22202 5
imp 22203 89
all 22204
imp 22205 89
imp 22206 22070
imp 22201 22207
* 6577 1669
+ 22209 1
= 22210 17
imp 22211 89
all 22212
imp 22213 89
= 22210 5
imp 22215 89
all 22216
imp 22217 89
imp 123 22218
imp 22214 22219
all 22220
* 1089 1350
spec 140 22093 2711
spec 22221 22222 22223
spec 22208 22078 22224
= 479 478
imp 22226 89
all 22227
imp 22228 89
* 478 5
= 22066 22230
imp 22231 89
all 22232
imp 22233 89
imp 21654 22234
imp 22229 22235
= 8955 6577
imp 22237 89
all 22238
imp 22239 89
* 6577 17
+ 22241 1
* 6577 5
= 22242 22243
imp 22244 89
all 22245
imp 22246 89
imp 123 22247
imp 22240 22248
all 22249
= 8807 127
imp 22251 89
all 22252
imp 22253 89
* 6583 17
+ 22255 1
= 22256 163
imp 22257 89
all 22258
imp 22259 89
imp 123 22260
imp 22254 22261
all 22262
all 22263
spec 172 1089 2711
spec 22264 1089 22265
spec 22250 2099 22266
spec 22236 1350 22267
spec 107 1089 2711
mp 390 22268 22269
mp 2103 22270 2711
mp 22196 22225 22271
= 22222 22078
= 22187 1
imp 22274 22206
spec 125 22222 2711
spec 22275 22078 22276
* 1 9005
* 1 22278
= 1 2110
= 2110 1
* 22178 64
= 16740 1
* 2104 64
* 1 22284
= 16751 59
= 16750 1
* 5 22178
= 16755 1
* 64 2104
spec 8942 2104 8943
* 59 2104
= 16759 9043
refl 22292
law 22294
subst 22293 59 64 8978 22295
= 1 16759
spec 84 2104 9291
subst 22297 22292 22288 22298 22295
subst 22289 22292 22290 22296 22299
subst 22289 22290 22278 22291 22300
* 5 22077
= 16770 70
= 2109 1
* 1 163
= 16773 59
refl 22305
law 22307
subst 22306 163 2104 6869 22308
* 6747 5
spec 9152 5 9153
* 342 5
= 16780 7029
refl 22312
law 22314
subst 22313 342 6747 9145 22315
= 1 16780
spec 6670 5 9161
subst 22317 22312 22077 22318 22315
subst 22304 22312 22310 22316 22319
subst 22304 22310 22305 22311 22320
subst 22304 22305 22178 22309 22321
refl 22302
law 22323
subst 22303 22077 22178 22322 22324
spec 6857 64 6863
subst 22287 22302 22288 22325 22326
subst 22287 22288 22278 22301 22327
refl 22285
law 22329
subst 22286 22284 22278 22328 22330
* 16714 1
* 5 6855
= 22332 22333
spec 85 2104 7414
spec 22334 64 22335
subst 22283 22285 22279 22331 22336
* 1 2108
= 2110 22338
refl 22078
law 22340
subst 22339 22077 22178 22322 22341
subst 22281 22282 22279 22337 22342
subst 22280 22078 22279 22343 22341
* 1089 9005
spec 22111 9005 22112
= 22187 22109
= 2099 1
= 17363 1
subst 22349 9059 9005 9064 9066
subst 22348 9065 9005 22350 9070
refl 22222
law 22352
subst 22347 1350 9005 22351 22353
subst 22274 22345 22279 22346 22354
subst 22274 22279 22078 22344 22355
mp 22273 22277 22356
mp 22192 22272 22357
mp 22053 22186 22358
intro 22359
gen 22360
gen 22361
gen 22362
gen 22363
gen 22364
mp 2120 22047 22365
intro 22366
* 820 163
= 22368 1
* 478 59
* 6577 1
= 22371 0
mul0 478
law 22373
subst 22372 0 59 8792 22374
* 6577 69
= 1 22376
= 22376 1
* 478 64
* 6577 2108
= 22380 1
* 17 22338
* 127 8849
= 22383 1
* 70 2108
* 163 1022
= 22386 8843
refl 22385
law 22388
subst 22387 70 7029 9109 22389
= 1 22386
spec 6860 2108 9114
subst 22391 22385 22382 22392 22389
subst 22384 22385 9341 22390 22393
subst 22384 9341 9352 9373 22394
subst 22384 9352 8846 9372 22395
* 17 64
* 17 22397
* 127 9245
= 22399 342
= 9245 1
* 1 69
= 9250 59
refl 22402
law 22404
subst 22403 69 2108 9024 22405
* 7029 5
spec 9103 5 9104
* 70 5
= 9257 7029
refl 22409
law 22411
subst 22410 70 7029 9109 22412
= 1 9257
spec 6860 5 9114
subst 22414 22409 22397 22415 22412
subst 22401 22409 22407 22413 22416
subst 22401 22407 22402 22408 22417
subst 22401 22402 22338 22406 22418
refl 22398
law 22420
subst 22400 22397 22338 22419 22421
* 127 342
= 22371 22423
spec 6671 17 6672
spec 22424 64 22425
subst 22381 22398 22382 22422 22426
subst 22381 22382 8846 22396 22427
= 22376 22371
refl 22370
law 22430
subst 22429 59 64 8978 22431
subst 22378 22379 8846 22428 22432
subst 22377 22370 8846 22433 22431
* 2108 7029
* 1022 2104
= 22436 1
* 1 478
* 5 22438
* 17 8847
= 22440 1
* 59 478
* 69 6577
= 22443 9279
refl 22442
law 22445
subst 22444 59 64 8978 22446
= 1 22443
spec 84 478 9291
subst 22448 22442 22439 22449 22446
subst 22441 22442 8930 22447 22450
subst 22441 8930 8846 8950 22451
* 17 7029
* 5 22453
* 17 17829
= 22455 70
= 17829 1
* 7029 17
spec 9103 17 9104
* 70 17
= 17836 6747
refl 22460
law 22462
subst 22461 70 7029 9109 22463
= 1 17836
spec 6860 17 9114
subst 22465 22460 22453 22466 22463
subst 22457 22460 22458 22464 22467
subst 22457 22458 22438 22459 22468
refl 22454
law 22470
subst 22456 22453 22438 22469 22471
spec 9017 7029 9018
subst 22437 22454 22439 22472 22473
subst 22437 22439 8846 22452 22474
* 2108 70
* 1022 163
= 22477 8961
refl 22476
law 22479
subst 22478 70 7029 9109 22480
= 22368 22305
refl 2093
law 22483
subst 22482 69 2108 9024 22484
subst 22369 22476 22435 22481 22485
subst 22369 22435 8846 22475 22486
subst 22369 8846 22370 22434 22487
subst 22369 22370 0 22375 22488
intro 22489
gen 22490
gen 22491
gen 22492
mp 2098 22367 22493
intro 22494
= 1646 2042
= 2045 1652
+ 2039 142
= 1847 22498
+ 2041 1
= 22500 1646
imp 22501 4416
imp 22499 22502
imp 4624 22503
imp 4623 22504
imp 11206 22505
imp 11201 22506
+ 1645 142
+ 2002 1261
+ 22509 717
= 22508 22510
+ 2039 1
= 22512 1652
imp 22513 4465
imp 22511 22514
imp 99 22515
imp 1982 22516
imp 11255 22517
imp 11249 22518
all 22519
+ 1990 1383
+ 22521 998
= 1646 22522
+ 22509 1
= 22524 1652
imp 22525 4510
imp 22523 22526
imp 99 22527
imp 4764 22528
imp 11304 22529
imp 11298 22530
all 22531
all 22532
+ 2716 1974
+ 22534 127
= 1646 22535
+ 22521 1
= 22537 1652
imp 22538 4554
imp 22536 22539
imp 99 22540
imp 1104 22541
imp 11356 22542
imp 11351 22543
all 22544
all 22545
all 22546
+ 2803 1973
+ 22548 127
= 1646 22549
+ 3190 1
= 22551 1652
imp 22552 4982
imp 22550 22553
imp 99 22554
imp 1104 22555
imp 11414 22556
imp 11404 22557
all 22558
all 22559
all 22560
all 22561
+ 2826 717
+ 22563 127
= 1646 22564
+ 2803 142
+ 22566 1
= 22567 1652
imp 22568 5094
imp 22565 22569
imp 99 22570
imp 1104 22571
imp 11473 22572
imp 11463 22573
all 22574
all 22575
all 22576
all 22577
all 22578
+ 3102 717
+ 22580 127
= 1646 22581
imp 1653 5209
imp 22582 22583
imp 99 22584
imp 1104 22585
imp 11539 22586
imp 11529 22587
all 22588
all 22589
all 22590
all 22591
all 22592
all 22593
imp 1653 5325
imp 1649 22595
imp 99 22596
imp 1104 22597
imp 11603 22598
imp 11593 22599
all 22600
all 22601
all 22602
all 22603
all 22604
all 22605
all 22606
spec 1667 2002 2711
spec 22607 1974 22608
spec 22594 1383 22609
spec 22579 998 22610
spec 22562 717 22611
spec 22547 127 22612
spec 22533 17 22613
spec 22520 5 22614
spec 22507 1 22615
mp 11164 22616 2711
mp 11170 22617 2711
mp 1104 22618 2711
mp 99 22619 2711
mp 22496 22620 2711
mp 22497 22621 2711
intro 22622
+ 2041 5
+ 2 17
= 22624 22625
= 22624 1760
+ 1 717
+ 22628 17
= 22624 22629
+ 2044 17
= 22624 22631
subst 22632 1973 0 2711 2711
subst 22630 1261 0 2711 22633
subst 22627 1265 0 2711 22634
subst 22626 142 0 2711 22635
mp 22497 22623 22636
intro 22637
+ 2 127
= 22639 22498
+ 0 1261
+ 22641 127
= 22642 22498
+ 8179 127
= 22644 22498
subst 22645 1973 0 2711 2711
subst 22643 1261 0 2711 22646
subst 22640 1265 0 2711 22647
subst 22499 142 0 2711 22648
mp 22496 22638 22649
intro 22650
mp 11170 22651 11748
intro 22652
mp 11164 22653 11771
intro 22654
mp 1377 22655 11809
intro 22656
mp 1553 22657 11818
mp 2069 2711 22658
intro 22659
+ 0 1265
+ 22661 17
+ 1974 0
+ 22663 127
= 22662 22664
+ 1383 0
+ 22666 1
= 22667 1767
+ 1973 0
+ 22669 142
= 22642 22670
+ 22663 1
= 22672 1760
imp 22673 4416
imp 22671 22674
imp 4624 22675
imp 4623 22676
imp 11864 22677
imp 11201 22678
+ 0 1383
+ 22680 142
+ 2002 0
+ 22682 717
= 22681 22683
+ 22669 1
+ 15789 5
= 22685 22686
imp 22687 4465
imp 22684 22688
imp 99 22689
imp 1982 22690
imp 11896 22691
imp 11249 22692
all 22693
+ 0 1974
+ 22695 17
+ 1990 0
+ 22697 998
= 22696 22698
+ 22682 1
+ 22661 5
= 22700 22701
imp 22702 4510
imp 22699 22703
imp 99 22704
imp 4764 22705
imp 11932 22706
imp 11298 22707
all 22708
all 22709
+ 0 1973
+ 22711 17
+ 2716 0
+ 22713 127
= 22712 22714
+ 22697 1
+ 22641 5
= 22716 22717
imp 22718 4554
imp 22715 22719
imp 99 22720
imp 1104 22721
imp 11969 22722
imp 11351 22723
all 22724
all 22725
all 22726
+ 0 2002
+ 22728 17
+ 2803 0
+ 22730 127
= 22729 22731
+ 22713 1
= 22733 1767
imp 22734 4982
imp 22732 22735
imp 99 22736
imp 1104 22737
imp 12006 22738
imp 11404 22739
all 22740
all 22741
all 22742
all 22743
+ 2826 0
+ 22745 127
= 1760 22746
+ 22730 1
= 22748 1767
imp 22749 5094
imp 22747 22750
imp 99 22751
imp 1104 22752
imp 12048 22753
imp 11463 22754
all 22755
all 22756
all 22757
all 22758
all 22759
+ 3102 0
+ 22761 127
= 1760 22762
imp 1768 5209
imp 22763 22764
imp 99 22765
imp 1104 22766
imp 12093 22767
imp 11529 22768
all 22769
all 22770
all 22771
all 22772
all 22773
all 22774
imp 1768 5325
imp 1763 22776
imp 99 22777
imp 1104 22778
imp 12137 22779
imp 11593 22780
all 22781
all 22782
all 22783
all 22784
all 22785
all 22786
all 22787
spec 1782 2002 2711
spec 22788 1974 22789
spec 22775 1383 22790
spec 22760 1265 22791
spec 22744 142 22792
spec 22727 127 22793
spec 22710 17 22794
spec 22694 5 22795
spec 22679 1 22796
mp 11164 22797 2711
mp 11833 22798 2711
mp 1104 22799 2711
mp 99 22800 2711
mp 22665 22801 2711
mp 22668 22802 2711
intro 22803
+ 4274 5
= 22805 1760
subst 22627 998 0 2711 22634
subst 22806 717 0 2711 22807
mp 22668 22804 22808
intro 22809
+ 1973 1
+ 22811 142
= 22642 22812
subst 22813 998 0 2711 22647
subst 22671 717 0 2711 22814
mp 22665 22810 22815
intro 22816
mp 11833 22817 12227
intro 22818
mp 11164 22819 12231
intro 22820
mp 1405 22821 12255
mp 2069 2711 22822
intro 22823
imp 22671 22502
imp 4624 22825
imp 4623 22826
imp 15445 22827
imp 11201 22828
imp 22684 22514
imp 99 22830
imp 1982 22831
imp 15478 22832
imp 11249 22833
all 22834
imp 22699 22526
imp 99 22836
imp 4764 22837
imp 15512 22838
imp 11298 22839
all 22840
all 22841
imp 22715 22539
imp 99 22843
imp 1104 22844
imp 15547 22845
imp 11351 22846
all 22847
all 22848
all 22849
= 1531 4922
imp 22851 89
all 22852
imp 22853 89
imp 1356 22854
= 11393 4592
imp 22856 89
all 22857
imp 22858 89
imp 1356 22859
imp 22860 89
imp 22855 22861
imp 22862 89
imp 22863 89
imp 1784 22864
imp 22865 89
imp 22732 22553
imp 99 22867
imp 1104 22868
imp 22866 22869
imp 11404 22870
all 22871
all 22872
all 22873
all 22874
= 1531 5032
imp 22876 89
all 22877
imp 22878 89
imp 1356 22879
= 11452 1409
imp 22881 89
all 22882
imp 22883 89
imp 1356 22884
imp 22885 89
imp 22880 22886
imp 22887 89
imp 22888 89
imp 1784 22889
imp 22890 89
imp 22747 22569
imp 99 22892
imp 1104 22893
imp 22891 22894
imp 11463 22895
all 22896
all 22897
all 22898
all 22899
all 22900
= 1531 5147
imp 22902 89
all 22903
imp 22904 89
imp 1356 22905
= 11518 1409
imp 22907 89
all 22908
imp 22909 89
imp 1356 22910
imp 22911 89
imp 22906 22912
imp 22913 89
imp 22914 89
imp 1784 22915
imp 22916 89
imp 22763 22583
imp 99 22918
imp 1104 22919
imp 22917 22920
imp 11529 22921
all 22922
all 22923
all 22924
all 22925
all 22926
all 22927
= 1531 5263
imp 22929 89
all 22930
imp 22931 89
imp 1356 22932
= 11582 1409
imp 22934 89
all 22935
imp 22936 89
imp 1356 22937
imp 22938 89
imp 22933 22939
imp 22940 89
imp 22941 89
imp 1784 22942
imp 22943 89
imp 1763 22595
imp 99 22945
imp 1104 22946
imp 22944 22947
imp 11593 22948
all 22949
all 22950
all 22951
all 22952
all 22953
all 22954
all 22955
spec 1813 2002 2711
spec 22956 1974 22957
spec 22928 1383 22958
spec 22901 1265 22959
spec 22875 717 22960
spec 22850 127 22961
spec 22842 17 22962
spec 22835 5 22963
spec 22829 1 22964
mp 11164 22965 2711
mp 12274 22966 2711
mp 1104 22967 2711
mp 99 22968 2711
mp 22665 22969 2711
mp 22497 22970 2711
intro 22971
subst 22626 142 0 2711 22807
mp 22497 22972 22973
intro 22974
subst 22671 142 0 2711 22814
mp 22665 22975 22976
intro 22977
mp 12274 22978 13223
intro 22979
mp 11164 22980 13226
mp 2069 2711 22981
intro 22982
mp 1560 22824 22983
intro 22984
dne 22985
mp 2069 2711 22986
intro 22987
mp 1817 22660 22988
intro 22989
dne 22990
intro 22991
mp 4167 22992 13257
intro 22993
mp 1985 22994 13266
mp 2069 2711 22995
intro 22996
+ 22669 17
+ 15789 127
= 22998 22999
+ 1759 1
+ 1261 0
+ 23002 5
= 23001 23003
+ 22682 127
+ 22661 142
= 23005 23006
+ 15789 1
+ 22666 17
= 23008 23009
imp 23010 4416
imp 23007 23011
imp 4624 23012
imp 4623 23013
imp 11206 23014
imp 13301 23015
+ 22697 142
+ 22641 717
= 23017 23018
+ 22661 1
+ 22663 5
= 23020 23021
imp 23022 4465
imp 23019 23023
imp 99 23024
imp 1982 23025
imp 11255 23026
imp 13334 23027
all 23028
+ 22713 17
+ 22680 998
= 23030 23031
+ 22641 1
+ 22669 5
= 23033 23034
imp 23035 4510
imp 23032 23036
imp 99 23037
imp 4764 23038
imp 11304 23039
imp 13369 23040
all 23041
all 23042
+ 22730 17
+ 22695 127
= 23044 23045
+ 22680 1
+ 22682 5
= 23047 23048
imp 23049 4554
imp 23046 23050
imp 99 23051
imp 1104 23052
imp 11356 23053
imp 13405 23054
all 23055
all 23056
all 23057
+ 22745 17
+ 22711 127
= 23059 23060
+ 22697 5
= 1828 23062
imp 23063 4982
imp 23061 23064
imp 99 23065
imp 1104 23066
imp 11414 23067
imp 13444 23068
all 23069
all 23070
all 23071
all 23072
+ 22761 17
= 23074 1826
+ 22713 5
= 1828 23076
imp 23077 5094
imp 23075 23078
imp 99 23079
imp 1104 23080
imp 11473 23081
imp 13482 23082
all 23083
all 23084
all 23085
all 23086
all 23087
+ 3154 0
+ 23089 17
= 23090 1826
imp 1830 5209
imp 23091 23092
imp 99 23093
imp 1104 23094
imp 11539 23095
imp 13525 23096
all 23097
all 23098
all 23099
all 23100
all 23101
all 23102
imp 1830 5325
imp 1827 23104
imp 99 23105
imp 1104 23106
imp 11603 23107
imp 13571 23108
all 23109
all 23110
all 23111
all 23112
all 23113
all 23114
all 23115
spec 1844 2002 2711
spec 23116 1973 23117
spec 23103 1261 23118
spec 23088 998 23119
spec 23073 717 23120
spec 23058 127 23121
spec 23043 17 23122
spec 23029 5 23123
spec 23016 1 23124
mp 13275 23125 2711
mp 11170 23126 2711
mp 1104 23127 2711
mp 99 23128 2711
mp 23000 23129 2711
mp 23004 23130 2711
intro 23131
+ 1383 1
+ 23133 17
= 22686 23134
= 22686 22631
+ 7615 5
= 23137 22631
subst 22632 1974 0 2711 2711
subst 23138 1383 0 2711 23139
subst 23136 1265 0 2711 23140
subst 23135 142 0 2711 23141
mp 23004 23132 23142
intro 23143
+ 4300 127
= 23145 23006
+ 22509 127
= 23147 23006
+ 1 1265
+ 23149 142
= 23147 23150
subst 23151 1974 0 2711 2711
subst 23148 1383 0 2711 23152
subst 23146 1265 0 2711 23153
subst 23007 142 0 2711 23154
mp 23000 23144 23155
intro 23156
mp 11170 23157 13701
intro 23158
mp 13275 23159 13723
intro 23160
mp 1377 23161 11809
intro 23162
mp 1553 23163 11818
mp 2069 2711 23164
intro 23165
= 2040 1847
= 1849 2047
= 23147 22508
= 1849 22631
imp 23170 4416
imp 23169 23171
imp 4624 23172
imp 4623 23173
imp 11864 23174
imp 13301 23175
+ 22521 142
+ 1645 717
= 23177 23178
= 1849 22624
imp 23180 4465
imp 23179 23181
imp 99 23182
imp 1982 23183
imp 11896 23184
imp 13334 23185
all 23186
+ 22534 17
+ 1645 998
= 23188 23189
+ 2039 5
= 1849 23191
imp 23192 4510
imp 23190 23193
imp 99 23194
imp 4764 23195
imp 11932 23196
imp 13369 23197
all 23198
all 23199
+ 22548 17
= 23201 1847
+ 22509 5
= 1849 23203
imp 23204 4554
imp 23202 23205
imp 99 23206
imp 1104 23207
imp 11969 23208
imp 13405 23209
all 23210
all 23211
all 23212
+ 2826 2002
+ 23214 17
= 23215 1847
+ 1990 142
+ 23217 5
= 1849 23218
imp 23219 4982
imp 23216 23220
imp 99 23221
imp 1104 23222
imp 12006 23223
imp 13444 23224
all 23225
all 23226
all 23227
all 23228
+ 22580 17
= 23230 1847
+ 3190 5
= 1849 23232
imp 23233 5094
imp 23231 23234
imp 99 23235
imp 1104 23236
imp 12048 23237
imp 13482 23238
all 23239
all 23240
all 23241
all 23242
all 23243
+ 3154 717
+ 23245 17
= 23246 1847
imp 1851 5209
imp 23247 23248
imp 99 23249
imp 1104 23250
imp 12093 23251
imp 13525 23252
all 23253
all 23254
all 23255
all 23256
all 23257
all 23258
imp 1851 5325
imp 1848 23260
imp 99 23261
imp 1104 23262
imp 12137 23263
imp 13571 23264
all 23265
all 23266
all 23267
all 23268
all 23269
all 23270
all 23271
spec 1865 2002 2711
spec 23272 1973 23273
spec 23259 1261 23274
spec 23244 1265 23275
spec 23229 142 23276
spec 23213 127 23277
spec 23200 17 23278
spec 23187 5 23279
spec 23176 1 23280
mp 13275 23281 2711
mp 11833 23282 2711
mp 1104 23283 2711
mp 99 23284 2711
mp 23167 23285 2711
mp 23168 23286 2711
intro 23287
+ 2 5
= 23289 22631
subst 23136 998 0 2711 23140
subst 23290 717 0 2711 23291
mp 23168 23288 23292
intro 23293
+ 2 142
= 23147 23295
subst 23296 998 0 2711 23153
subst 23169 717 0 2711 23297
mp 23167 23294 23298
intro 23299
mp 11833 23300 14037
intro 23301
mp 13275 23302 14041
intro 23303
mp 1405 23304 12255
mp 2069 2711 23305
intro 23306
imp 23169 23011
imp 4624 23308
imp 4623 23309
imp 15445 23310
imp 13301 23311
imp 23179 23023
imp 99 23313
imp 1982 23314
imp 15478 23315
imp 13334 23316
all 23317
imp 23190 23036
imp 99 23319
imp 4764 23320
imp 15512 23321
imp 13369 23322
all 23323
all 23324
imp 23202 23050
imp 99 23326
imp 1104 23327
imp 15547 23328
imp 13405 23329
all 23330
all 23331
all 23332
imp 23216 23064
imp 99 23334
imp 1104 23335
imp 22866 23336
imp 13444 23337
all 23338
all 23339
all 23340
all 23341
imp 23231 23078
imp 99 23343
imp 1104 23344
imp 22891 23345
imp 13482 23346
all 23347
all 23348
all 23349
all 23350
all 23351
imp 23247 23092
imp 99 23353
imp 1104 23354
imp 22917 23355
imp 13525 23356
all 23357
all 23358
all 23359
all 23360
all 23361
all 23362
imp 1848 23104
imp 99 23364
imp 1104 23365
imp 22944 23366
imp 13571 23367
all 23368
all 23369
all 23370
all 23371
all 23372
all 23373
all 23374
spec 1879 2002 2711
spec 23375 1973 23376
spec 23363 1261 23377
spec 23352 1265 23378
spec 23342 717 23379
spec 23333 127 23380
spec 23325 17 23381
spec 23318 5 23382
spec 23312 1 23383
mp 13275 23384 2711
mp 12274 23385 2711
mp 1104 23386 2711
mp 99 23387 2711
mp 23167 23388 2711
mp 23004 23389 2711
intro 23390
subst 23135 142 0 2711 23291
mp 23004 23391 23392
intro 23393
subst 23169 142 0 2711 23297
mp 23167 23394 23395
intro 23396
mp 12274 23397 14766
intro 23398
mp 13275 23399 14769
mp 2069 2711 23400
intro 23401
mp 1560 23307 23402
intro 23403
dne 23404
mp 2069 2711 23405
intro 23406
mp 1817 23166 23407
intro 23408
dne 23409
intro 23410
mp 4170 23411 14798
mp 2069 2711 23412
intro 23413
imp 23007 22502
imp 4624 23415
imp 4623 23416
imp 11206 23417
imp 15148 23418
= 1531 4640
imp 23420 89
all 23421
imp 23422 89
imp 1356 23423
= 2813 4649
imp 23425 89
all 23426
imp 23427 89
imp 1356 23428
imp 23429 89
imp 23424 23430
imp 23431 89
imp 23432 89
imp 1784 23433
imp 23434 89
imp 23019 22514
imp 99 23436
imp 1982 23437
imp 11255 23438
imp 23435 23439
all 23440
= 1531 4720
imp 23442 89
all 23443
imp 23444 89
imp 1356 23445
= 2836 4729
imp 23447 89
all 23448
imp 23449 89
imp 1356 23450
imp 23451 89
imp 23446 23452
imp 23453 89
imp 23454 89
imp 1784 23455
imp 23456 89
imp 23032 22526
imp 99 23458
imp 4764 23459
imp 11304 23460
imp 23457 23461
all 23462
all 23463
= 1531 4805
imp 23465 89
all 23466
imp 23467 89
imp 1356 23468
= 11340 4815
imp 23470 89
all 23471
imp 23472 89
imp 1356 23473
imp 23474 89
imp 23469 23475
imp 23476 89
imp 23477 89
imp 1784 23478
imp 23479 89
imp 23046 22539
imp 99 23481
imp 1104 23482
imp 11356 23483
imp 23480 23484
all 23485
all 23486
all 23487
= 1531 4892
imp 23489 89
all 23490
imp 23491 89
imp 1356 23492
= 11393 4902
imp 23494 89
all 23495
imp 23496 89
imp 1356 23497
imp 23498 89
imp 23493 23499
imp 23500 89
imp 23501 89
imp 1784 23502
imp 23503 89
imp 23061 22553
imp 99 23505
imp 1104 23506
imp 11414 23507
imp 23504 23508
all 23509
all 23510
all 23511
all 23512
= 1531 5002
imp 23514 89
all 23515
imp 23516 89
imp 1356 23517
= 11452 5012
imp 23519 89
all 23520
imp 23521 89
imp 1356 23522
imp 23523 89
imp 23518 23524
imp 23525 89
imp 23526 89
imp 1784 23527
imp 23528 89
imp 23075 22569
imp 99 23530
imp 1104 23531
imp 11473 23532
imp 23529 23533
all 23534
all 23535
all 23536
all 23537
all 23538
= 1531 11510
imp 23540 89
all 23541
imp 23542 89
imp 1356 23543
= 11518 5128
imp 23545 89
all 23546
imp 23547 89
imp 1356 23548
imp 23549 89
imp 23544 23550
imp 23551 89
imp 23552 89
imp 1784 23553
imp 23554 89
imp 23091 22583
imp 99 23556
imp 1104 23557
imp 11539 23558
imp 23555 23559
all 23560
all 23561
all 23562
all 23563
all 23564
all 23565
= 1531 11574
imp 23567 89
all 23568
imp 23569 89
imp 1356 23570
= 11582 1381
imp 23572 89
all 23573
imp 23574 89
imp 1356 23575
imp 23576 89
imp 23571 23577
imp 23578 89
imp 23579 89
imp 1784 23580
imp 23581 89
imp 1827 22595
imp 99 23583
imp 1104 23584
imp 11603 23585
imp 23582 23586
all 23587
all 23588
all 23589
all 23590
all 23591
all 23592
all 23593
spec 1909 2002 2711
spec 23594 1973 23595
spec 23566 1383 23596
spec 23539 998 23597
spec 23513 717 23598
spec 23488 127 23599
spec 23464 17 23600
spec 23441 5 23601
spec 23419 1 23602
mp 14817 23603 2711
mp 11170 23604 2711
mp 1104 23605 2711
mp 99 23606 2711
mp 23000 23607 2711
mp 22497 23608 2711
intro 23609
subst 22630 1261 0 2711 23139
subst 22627 1265 0 2711 23611
subst 22626 142 0 2711 23612
mp 22497 23610 23613
intro 23614
subst 23148 1261 0 2711 23152
subst 23146 1265 0 2711 23616
subst 23007 142 0 2711 23617
mp 23000 23615 23618
intro 23619
mp 11170 23620 15130
intro 23621
mp 14817 23622 15162
intro 23623
mp 1377 23624 11809
intro 23625
mp 1553 23626 11818
mp 2069 2711 23627
intro 23628
imp 23169 22674
imp 4624 23630
imp 4623 23631
imp 11864 23632
imp 15148 23633
imp 23179 22688
imp 99 23635
imp 1982 23636
imp 11896 23637
imp 23435 23638
all 23639
imp 23190 22703
imp 99 23641
imp 4764 23642
imp 11932 23643
imp 23457 23644
all 23645
all 23646
imp 23202 22719
imp 99 23648
imp 1104 23649
imp 11969 23650
imp 23480 23651
all 23652
all 23653
all 23654
imp 23216 22735
imp 99 23656
imp 1104 23657
imp 12006 23658
imp 23504 23659
all 23660
all 23661
all 23662
all 23663
imp 23231 22750
imp 99 23665
imp 1104 23666
imp 12048 23667
imp 23529 23668
all 23669
all 23670
all 23671
all 23672
all 23673
imp 23247 22764
imp 99 23675
imp 1104 23676
imp 12093 23677
imp 23555 23678
all 23679
all 23680
all 23681
all 23682
all 23683
all 23684
imp 1848 22776
imp 99 23686
imp 1104 23687
imp 12137 23688
imp 23582 23689
all 23690
all 23691
all 23692
all 23693
all 23694
all 23695
all 23696
spec 1923 2002 2711
spec 23697 1973 23698
spec 23685 1383 23699
spec 23674 1265 23700
spec 23664 142 23701
spec 23655 127 23702
spec 23647 17 23703
spec 23640 5 23704
spec 23634 1 23705
mp 14817 23706 2711
mp 11833 23707 2711
mp 1104 23708 2711
mp 99 23709 2711
mp 23167 23710 2711
mp 22668 23711 2711
intro 23712
subst 22627 998 0 2711 23611
subst 22806 717 0 2711 23714
mp 22668 23713 23715
intro 23716
subst 23296 998 0 2711 23616
subst 23169 717 0 2711 23718
mp 23167 23717 23719
intro 23720
mp 11833 23721 15399
intro 23722
mp 14817 23723 15403
intro 23724
mp 1405 23725 12255
mp 2069 2711 23726
intro 23727
imp 23169 22502
imp 4624 23729
imp 4623 23730
imp 15445 23731
imp 15148 23732
imp 23179 22514
imp 99 23734
imp 1982 23735
imp 15478 23736
imp 23435 23737
all 23738
imp 23190 22526
imp 99 23740
imp 4764 23741
imp 15512 23742
imp 23457 23743
all 23744
all 23745
imp 23202 22539
imp 99 23747
imp 1104 23748
imp 15547 23749
imp 23480 23750
all 23751
all 23752
all 23753
imp 23216 22553
imp 99 23755
imp 1104 23756
imp 22866 23757
imp 23504 23758
all 23759
all 23760
all 23761
all 23762
imp 23231 22569
imp 99 23764
imp 1104 23765
imp 22891 23766
imp 23529 23767
all 23768
all 23769
all 23770
all 23771
all 23772
imp 23247 22583
imp 99 23774
imp 1104 23775
imp 22917 23776
imp 23555 23777
all 23778
all 23779
all 23780
all 23781
all 23782
all 23783
imp 1848 22595
imp 99 23785
imp 1104 23786
imp 22944 23787
imp 23582 23788
all 23789
all 23790
all 23791
all 23792
all 23793
all 23794
all 23795
spec 1971 2002 2711
spec 23796 1973 23797
spec 23784 1383 23798
spec 23773 1265 23799
spec 23763 717 23800
spec 23754 127 23801
spec 23746 17 23802
spec 23739 5 23803
spec 23733 1 23804
mp 14817 23805 2711
mp 12274 23806 2711
mp 1104 23807 2711
mp 99 23808 2711
mp 23167 23809 2711
mp 22497 23810 2711
intro 23811
subst 22626 142 0 2711 23714
mp 22497 23812 23813
intro 23814
subst 23169 142 0 2711 23718
mp 23167 23815 23816
intro 23817
mp 12274 23818 15629
intro 23819
mp 14817 23820 15632
mp 2069 2711 23821
intro 23822
mp 1560 23728 23823
intro 23824
dne 23825
mp 2069 2711 23826
intro 23827
mp 1817 23629 23828
intro 23829
dne 23830
mp 2069 2711 23831
intro 23832
mp 1998 23414 23833
intro 23834
dne 23835
mp 2069 2711 23836
intro 23837
mp 1984 22997 23838
intro 23839
dne 23840
intro 23841
intro 23842
intro 23843
intro 23844
intro 23845
intro 23846
intro 23847
intro 23848
intro 23849
intro 23850
gen 23851
gen 23852
gen 23853
gen 23854
gen 23855
gen 23856
gen 23857
gen 23858
gen 23859
gen 23860
gen 23861
gen 23862
gen 23863
mp 2092 22495 23864
intro 23865
= 1651 1217
= 1846 1257
+ 1261 998
+ 23869 127
= 23870 1766
+ 1647 1
= 23872 9578
imp 23873 15744
imp 23871 23874
imp 4624 23875
imp 4623 23876
+ 1383 1265
+ 23878 142
= 23879 1759
+ 23869 1
= 23881 1217
imp 23882 15781
imp 23880 23883
imp 99 23884
imp 1982 23885
all 23886
+ 1974 1261
+ 23888 17
= 23889 15789
+ 23878 1
= 23891 1217
imp 23892 15823
imp 23890 23893
imp 99 23894
imp 4764 23895
all 23896
all 23897
+ 1973 1383
+ 23899 17
= 23900 1257
+ 23888 1
= 23902 1217
imp 23903 2069
imp 23901 23904
imp 99 23905
imp 1104 23906
all 23907
all 23908
all 23909
+ 2002 1974
+ 23911 17
= 23912 1257
imp 1494 15887
imp 23913 23914
imp 99 23915
imp 1104 23916
all 23917
all 23918
all 23919
all 23920
imp 1494 15924
imp 1926 23922
imp 99 23923
imp 1104 23924
all 23925
all 23926
all 23927
all 23928
all 23929
spec 1957 1261 2711
spec 23930 1647 23931
spec 23921 1650 23932
spec 23910 127 23933
spec 23898 17 23934
spec 23887 5 23935
spec 23877 1 23936
mp 1104 23937 2711
mp 99 23938 2711
= 23870 8170
= 9572 22508
refl 1647
law 23942
subst 23941 1647 1647 23943 2711
subst 23940 1645 0 8797 23944
mp 23868 23939 23945
+ 1647 5
= 23947 42
= 13 1646
refl 1650
law 23950
subst 23949 1650 1650 23951 2711
subst 23948 1645 0 8797 23952
mp 23867 23946 23953
intro 23954
intro 23955
intro 23956
intro 23957
intro 23958
intro 23959
gen 23960
gen 23961
gen 23962
gen 23963
gen 23964
gen 23965
gen 23966
gen 23967
gen 23968
mp 1972 23866 23969
intro 23970
= 127 717
imp 23972 89
imp 623 23973
imp 23974 89
= 5 142
imp 23976 89
imp 206 23977
imp 23978 89
mp 1134 2711 11114
dne 4357
intro 23981
mp 1933 2711 23982
dne 4333
intro 23984
mp 1941 23983 23985
intro 23986
mp 1944 23980 23987
intro 23988
intro 23989
mp 23976 2711 2711
intro 23991
intro 23992
mp 23978 2711 23993
intro 23994
dne 23995
mp 23976 23990 23996
intro 23997
mp 23978 2711 4334
intro 23999
dne 24000
mp 206 23998 24001
intro 24002
= 7602 9578
= 17 717
imp 24005 89
imp 206 24006
imp 24007 89
imp 24004 24008
imp 4624 24009
= 2876 1217
= 5 998
imp 24012 89
imp 206 24013
imp 24014 89
imp 24011 24015
imp 99 24016
all 24017
spec 1225 142 2711
spec 24018 5 24019
spec 24010 1 24020
mp 99 24021 2711
mp 1494 24022 2711
mp 23979 24003 24023
intro 24024
mp 23972 2711 2711
intro 24026
intro 24027
mp 23974 2711 24028
intro 24029
dne 24030
mp 23972 24025 24031
intro 24032
mp 23974 2711 4358
intro 24034
dne 24035
mp 623 24033 24036
intro 24037
= 2876 1766
= 142 998
imp 24040 89
imp 206 24041
imp 24042 89
imp 24039 24043
imp 2142 24044
= 21552 1217
= 5 1265
imp 24047 89
imp 206 24048
imp 24049 89
imp 24046 24050
imp 99 24051
all 24052
spec 1225 717 2711
spec 24053 127 24054
spec 24045 17 24055
mp 1104 24056 2711
mp 1926 24057 2711
mp 23975 24038 24058
intro 24059
intro 24060
intro 24061
intro 24062
gen 24063
gen 24064
gen 24065
gen 24066
gen 24067
gen 24068
gen 24069
mp 1958 23971 24070
intro 24071
* 51 23869
* 24073 23869
= 1561 24074
imp 24075 89
all 24076
imp 24077 89
= 2876 9789
= 21552 1925
* 2373 998
+ 24081 1
* 51 23878
* 24083 23878
= 24082 24084
imp 24085 89
all 24086
imp 24087 89
imp 24088 15744
imp 24080 24089
imp 23871 24090
imp 4624 24091
imp 4623 24092
= 2902 1702
* 51 23888
* 24095 23888
= 20705 24096
imp 24097 89
all 24098
imp 24099 89
imp 24100 15781
imp 24094 24101
imp 23880 24102
imp 99 24103
imp 1982 24104
all 24105
+ 1265 5
= 23133 24107
* 51 23899
* 24109 23899
= 20893 24110
imp 24111 89
all 24112
imp 24113 89
imp 24114 15823
imp 24108 24115
imp 23890 24116
imp 99 24117
imp 4764 24118
all 24119
all 24120
= 4274 8157
* 51 23911
* 24123 23911
= 2001 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 2069
imp 24122 24129
imp 23901 24130
imp 99 24131
imp 1104 24132
all 24133
all 24134
all 24135
+ 1383 5
= 143 24137
+ 1990 1973
* 51 24139
* 24140 24139
= 4590 24141
imp 24142 89
all 24143
imp 24144 89
imp 24145 15887
imp 24138 24146
imp 23913 24147
imp 99 24148
imp 1104 24149
all 24150
all 24151
all 24152
all 24153
+ 24139 17
= 24155 1257
+ 2716 2002
* 51 24157
* 24158 24157
= 15900 24159
imp 24160 89
all 24161
imp 24162 89
imp 24163 15924
imp 1260 24164
imp 24156 24165
imp 99 24166
imp 1104 24167
all 24168
all 24169
all 24170
all 24171
all 24172
spec 15962 1647 15963
spec 24173 142 24174
spec 24154 998 24175
spec 24136 127 24176
spec 24121 17 24177
spec 24106 5 24178
spec 24093 1 24179
mp 1104 24180 2711
mp 99 24181 2711
mp 23868 24182 23945
= 24107 42
spec 3 142 2711
= 13 1760
add0 998
law 24187
subst 24186 1764 998 24188 2711
subst 24184 1766 142 24185 24189
mp 24079 24183 24190
= 2876 23869
imp 24192 89
all 24193
imp 24194 89
= 21552 5
imp 24196 89
all 24197
imp 24198 89
= 24082 1267
imp 24200 89
all 24201
imp 24202 89
= 24082 2714
imp 24204 89
all 24205
imp 24206 89
imp 24203 24207
imp 24199 24208
imp 21545 24209
= 25 1265
imp 24211 89
all 24212
imp 24213 89
= 2902 5
imp 24215 89
all 24216
imp 24217 89
= 20705 1381
imp 24219 89
all 24220
imp 24221 89
+ 2260 1
= 24223 2714
imp 24224 89
all 24225
imp 24226 89
imp 24222 24227
imp 24218 24228
imp 24214 24229
all 24230
= 25 1261
imp 24232 89
all 24233
imp 24234 89
= 20893 1136
imp 24236 89
all 24237
imp 24238 89
+ 15805 1
= 24240 2714
imp 24241 89
all 24242
imp 24243 89
imp 24239 24244
imp 136 24245
imp 24235 24246
all 24247
all 24248
* 6399 142
+ 24250 1
= 24251 1136
imp 24252 89
all 24253
imp 24254 89
= 4385 2714
imp 24256 89
all 24257
imp 24258 89
imp 24255 24259
imp 136 24260
imp 1230 24261
all 24262
all 24263
all 24264
* 3160 142
+ 24266 1
= 24267 1235
imp 24268 89
all 24269
imp 24270 89
+ 15871 1
= 24272 1145
imp 24273 89
all 24274
imp 24275 89
imp 24271 24276
imp 136 24277
imp 1230 24278
all 24279
all 24280
all 24281
all 24282
spec 1254 1261 2711
spec 24283 51 24284
spec 24265 142 24285
spec 24249 717 24286
spec 24231 142 24287
spec 24210 1647 24288
mp 21541 24289 21582
= 23008 23869
imp 24291 89
all 24292
imp 24293 89
= 2876 15789
imp 24295 89
all 24296
imp 24297 89
= 21552 22661
imp 24299 89
all 24300
imp 24301 89
= 23020 5
imp 24303 89
all 24304
imp 24305 89
imp 24306 24199
imp 24302 24307
= 2902 17
imp 24309 89
all 24310
imp 24311 89
imp 123 24218
imp 24312 24313
all 24314
spec 140 717 2711
spec 24315 1759 24316
spec 24308 1647 24317
= 717 1759
= 998 1
imp 24320 24199
spec 125 717 2711
spec 24321 1759 24322
= 1 15789
spec 3 717 2711
refl 1759
law 24326
subst 24324 1759 717 24325 24327
mp 24319 24323 24328
mp 24298 24318 24329
= 23881 23869
imp 24331 89
all 24332
imp 24333 89
= 23020 23878
imp 24335 89
all 24336
imp 24337 89
= 23891 5
imp 24339 89
all 24340
imp 24341 89
imp 24342 24306
imp 24338 24343
= 23033 17
imp 24345 89
all 24346
imp 24347 89
= 23033 5
imp 24349 89
all 24350
imp 24351 89
imp 123 24352
imp 24348 24353
all 24354
spec 140 1759 2711
spec 24355 1647 24356
spec 24344 1647 24357
= 2 1261
imp 24359 89
all 24360
imp 24361 89
= 2 1383
imp 24363 89
all 24364
imp 24365 89
= 23020 24137
imp 24367 89
all 24368
imp 24369 89
imp 24199 24370
imp 24366 24371
= 2 1974
imp 24373 89
all 24374
imp 24375 89
+ 1974 5
= 9845 24377
imp 24378 89
all 24379
imp 24380 89
imp 123 24381
imp 24376 24382
all 24383
spec 9910 1265 9911
spec 24384 717 24385
spec 24372 717 24386
spec 112 1265 2711
mp 24362 24387 24388
spec 107 717 2711
mp 21545 24389 24390
mp 24294 24358 24391
= 1647 1647
= 23869 1
imp 24394 24342
spec 125 1647 2711
spec 24395 1647 24396
mp 24393 24397 23943
mp 24334 24392 24398
mp 24294 24330 24399
mp 24195 24290 24400
mp 1565 24401 16475
mp 24078 24191 24402
intro 24403
intro 24404
intro 24405
intro 24406
intro 24407
intro 24408
gen 24409
gen 24410
gen 24411
gen 24412
gen 24413
gen 24414
gen 24415
gen 24416
gen 24417
mp 1924 24072 24418
intro 24419
* 1383 1647
* 24421 1647
= 1410 24422
imp 24423 89
all 24424
imp 24425 89
+ 1261 127
= 24427 1650
* 1974 23869
* 24429 23869
= 2017 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 15744
imp 23873 24435
imp 24428 24436
imp 4624 24437
imp 4623 24438
+ 1383 142
= 24440 1647
* 1973 23878
* 24442 23878
= 1382 24443
imp 24444 89
all 24445
imp 24446 89
imp 24447 15781
imp 23882 24448
imp 24441 24449
imp 99 24450
imp 1982 24451
all 24452
= 3088 23869
* 2002 23888
* 24455 23888
= 4662 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 15823
imp 23892 24461
imp 24454 24462
imp 99 24463
imp 4764 24464
all 24465
all 24466
+ 1973 17
+ 1383 127
= 24468 24469
* 1990 23899
* 24471 23899
= 4742 24472
imp 24473 89
all 24474
imp 24475 89
imp 24476 2069
imp 23903 24477
imp 24470 24478
imp 99 24479
imp 1104 24480
all 24481
all 24482
all 24483
+ 2002 17
+ 1974 127
= 24485 24486
= 1989 18535
imp 24488 89
all 24489
imp 24490 89
imp 24491 15887
imp 1494 24492
imp 24487 24493
imp 99 24494
imp 1104 24495
all 24496
all 24497
all 24498
all 24499
+ 1990 17
= 24501 1492
imp 24502 18556
imp 99 24503
imp 1104 24504
all 24505
all 24506
all 24507
all 24508
all 24509
spec 18580 1265 18581
spec 24510 717 24511
spec 24500 1650 24512
spec 24484 127 24513
spec 24467 17 24514
spec 24453 5 24515
spec 24439 1 24516
mp 1104 24517 2711
mp 99 24518 2711
= 24427 8170
+ 15789 142
= 9572 24521
add0 1265
law 24523
subst 24522 1761 1265 24524 2711
subst 24520 1759 717 24325 24525
mp 1701 24519 24526
mp 23867 24527 23953
= 7602 1647
imp 24529 89
all 24530
imp 24531 89
= 2876 5
imp 24533 89
all 24534
imp 24535 89
= 2017 24081
imp 24537 89
all 24538
imp 24539 89
imp 24540 18779
imp 24536 24541
imp 21556 24542
= 1382 20704
imp 24544 89
all 24545
imp 24546 89
imp 24547 18790
imp 24199 24548
imp 24235 24549
all 24550
= 25 1383
imp 24552 89
all 24553
imp 24554 89
= 4662 16370
imp 24556 89
all 24557
imp 24558 89
imp 24559 18802
imp 136 24560
imp 24555 24561
all 24562
all 24563
= 1162 16396
imp 24565 89
all 24566
imp 24567 89
imp 24568 18815
imp 136 24569
imp 1230 24570
all 24571
all 24572
all 24573
imp 1322 1329
imp 136 24575
imp 1230 24576
all 24577
all 24578
all 24579
all 24580
spec 1254 51 2711
spec 24581 1261 24582
spec 24574 717 24583
spec 24564 142 24584
spec 24551 717 24585
spec 24543 1650 24586
mp 21545 24587 24390
= 23001 1647
imp 24589 89
all 24590
imp 24591 89
= 7602 1759
imp 24593 89
all 24594
imp 24595 89
= 23008 5
imp 24597 89
all 24598
imp 24599 89
imp 24600 24536
imp 24298 24601
= 21552 17
imp 24603 89
all 24604
imp 24605 89
imp 123 24199
imp 24606 24607
all 24608
spec 140 142 2711
spec 24609 1766 24610
spec 24602 1650 24611
= 142 1766
= 717 1
imp 24614 24536
spec 125 142 2711
spec 24615 1766 24616
= 1 1759
refl 1766
law 24619
subst 24618 1766 142 24185 24620
mp 24613 24617 24621
mp 24596 24612 24622
= 23872 1647
imp 24624 89
all 24625
imp 24626 89
= 23881 5
imp 24628 89
all 24629
imp 24630 89
imp 24631 24600
imp 24294 24632
= 23020 17
imp 24634 89
all 24635
imp 24636 89
imp 123 24306
imp 24637 24638
all 24639
spec 140 1766 2711
spec 24640 1650 24641
spec 24633 1650 24642
= 2 1265
imp 24644 89
all 24645
imp 24646 89
= 23008 8157
imp 24648 89
all 24649
imp 24650 89
imp 24536 24651
imp 24362 24652
= 9845 24137
imp 24654 89
all 24655
imp 24656 89
imp 123 24657
imp 24366 24658
all 24659
spec 9910 998 9911
spec 24660 142 24661
spec 24653 142 24662
spec 112 998 2711
mp 24647 24663 24664
mp 21541 24665 21582
mp 24592 24643 24666
= 1650 1650
= 1647 1
imp 24669 24631
spec 125 1650 2711
spec 24670 1650 24671
mp 24668 24672 23951
mp 24627 24667 24673
mp 24592 24623 24674
mp 24532 24588 24675
mp 1416 24676 18864
mp 24426 24528 24677
intro 24678
intro 24679
intro 24680
intro 24681
intro 24682
intro 24683
gen 24684
gen 24685
gen 24686
gen 24687
gen 24688
gen 24689
gen 24690
gen 24691
gen 24692
mp 1910 24420 24693
intro 24694
= 1695 24074
imp 24696 89
all 24697
imp 24698 89
= 7602 1700
= 16322 24084
imp 24701 89
all 24702
imp 24703 89
imp 24704 15744
imp 24700 24705
imp 23871 24706
imp 4624 24707
imp 4623 24708
= 2876 8157
= 16346 24096
imp 24711 89
all 24712
imp 24713 89
imp 24714 15781
imp 24710 24715
imp 23880 24716
imp 99 24717
imp 1982 24718
all 24719
= 21552 24137
* 3073 1974
+ 24722 1
= 24723 24110
imp 24724 89
all 24725
imp 24726 89
imp 24727 15823
imp 24721 24728
imp 23890 24729
imp 99 24730
imp 4764 24731
all 24732
all 24733
= 2902 24377
* 4864 1973
+ 24736 1
= 24737 24124
imp 24738 89
all 24739
imp 24740 89
imp 24741 2069
imp 24735 24742
imp 23901 24743
imp 99 24744
imp 1104 24745
all 24746
all 24747
all 24748
+ 1973 5
= 143 24750
* 4954 2002
+ 24752 1
= 24753 24141
imp 24754 89
all 24755
imp 24756 89
imp 24757 15887
imp 24751 24758
imp 23913 24759
imp 99 24760
imp 1104 24761
all 24762
all 24763
all 24764
all 24765
spec 24173 998 24174
spec 24766 142 24767
spec 24749 127 24768
spec 24734 17 24769
spec 24720 5 24770
spec 24709 1 24771
mp 1104 24772 2711
mp 99 24773 2711
mp 23868 24774 23945
= 1259 42
= 13 1825
subst 24777 1766 142 24185 2711
subst 24776 1764 998 24188 24778
mp 1703 24775 24779
= 2902 23869
imp 24781 89
all 24782
imp 24783 89
= 2902 1261
imp 24785 89
all 24786
imp 24787 89
= 23133 5
imp 24789 89
all 24790
imp 24791 89
= 16322 2714
imp 24793 89
all 24794
imp 24795 89
imp 16326 24796
imp 24792 24797
imp 24788 24798
= 4274 5
imp 24800 89
all 24801
imp 24802 89
imp 16350 24227
imp 24803 24804
imp 24555 24805
all 24806
= 25 1974
imp 24808 89
all 24809
imp 24810 89
= 24723 1136
imp 24812 89
all 24813
imp 24814 89
imp 24815 24244
imp 136 24816
imp 24811 24817
all 24818
all 24819
spec 24265 998 24285
spec 24820 1265 24821
spec 24807 998 24822
spec 24799 1647 24823
spec 107 998 2711
mp 21556 24824 24825
+ 23002 1
= 24827 23869
imp 24828 89
all 24829
imp 24830 89
= 2902 23002
imp 24832 89
all 24833
imp 24834 89
= 23133 22666
imp 24836 89
all 24837
imp 24838 89
= 22667 5
imp 24840 89
all 24841
imp 24842 89
imp 24843 24792
imp 24839 24844
= 4274 17
imp 24846 89
all 24847
imp 24848 89
imp 123 24803
imp 24849 24850
all 24851
spec 140 1265 2711
spec 24852 1761 24853
spec 24845 1647 24854
= 1265 1761
= 1261 1
imp 24857 24792
spec 125 1265 2711
spec 24858 1761 24859
= 1 23002
refl 1761
law 24862
subst 24861 1761 1265 24524 24863
mp 24856 24860 24864
mp 24835 24855 24865
= 22667 23878
imp 24867 89
all 24868
imp 24869 89
imp 24342 24843
imp 24870 24871
= 22672 17
imp 24873 89
all 24874
imp 24875 89
= 22672 5
imp 24877 89
all 24878
imp 24879 89
imp 123 24880
imp 24876 24881
all 24882
spec 140 1761 2711
spec 24883 1647 24884
spec 24872 1647 24885
= 2 998
imp 24887 89
all 24888
imp 24889 89
= 23133 1383
imp 24891 89
all 24892
imp 24893 89
= 22667 24137
imp 24895 89
all 24896
imp 24897 89
imp 112 24898
imp 24894 24899
= 4274 1974
imp 24901 89
all 24902
imp 24903 89
+ 3088 1
= 24905 24377
imp 24906 89
all 24907
imp 24908 89
imp 123 24909
imp 24904 24910
all 24911
= 22811 127
imp 24913 89
all 24914
imp 24915 89
+ 24468 1
= 24917 150
imp 24918 89
all 24919
imp 24920 89
imp 123 24921
imp 24916 24922
all 24923
all 24924
spec 159 1265 2711
spec 24925 1265 24926
spec 24912 0 24927
spec 24900 717 24928
spec 107 1265 2711
mp 24788 24929 24930
spec 112 717 2711
mp 24890 24931 24932
mp 24831 24886 24933
mp 24334 24934 24398
mp 24831 24866 24935
mp 24784 24826 24936
mp 1699 24937 16463
mp 24699 24780 24938
intro 24939
intro 24940
intro 24941
intro 24942
intro 24943
intro 24944
gen 24945
gen 24946
gen 24947
gen 24948
gen 24949
gen 24950
gen 24951
gen 24952
gen 24953
mp 1880 24695 24954
intro 24955
+ 24422 1
= 24957 24074
imp 24958 89
all 24959
imp 24960 89
= 2 1850
= 2 1846
+ 24430 1
= 24964 24084
imp 24965 89
all 24966
imp 24967 89
imp 24968 15744
imp 24963 24969
imp 23871 24970
imp 4624 24971
imp 4623 24972
+ 23869 5
= 2 24974
+ 24443 1
= 24976 24096
imp 24977 89
all 24978
imp 24979 89
imp 24980 15781
imp 24975 24981
imp 23880 24982
imp 99 24983
imp 1982 24984
all 24985
+ 23878 5
= 2 24987
+ 24456 1
= 24989 24110
imp 24990 89
all 24991
imp 24992 89
imp 24993 15823
imp 24988 24994
imp 23890 24995
imp 99 24996
imp 4764 24997
all 24998
all 24999
+ 23888 5
= 2 25001
+ 24472 1
= 25003 24124
imp 25004 89
all 25005
imp 25006 89
imp 25007 2069
imp 25002 25008
imp 23901 25009
imp 99 25010
imp 1104 25011
all 25012
all 25013
all 25014
+ 23899 5
= 143 25016
* 2716 23911
* 25018 23911
+ 25019 1
= 25020 24141
imp 25021 89
all 25022
imp 25023 89
imp 25024 15887
imp 25017 25025
imp 23913 25026
imp 99 25027
imp 1104 25028
all 25029
all 25030
all 25031
all 25032
spec 24173 1650 24174
spec 25033 0 25034
spec 25015 127 25035
spec 25000 17 25036
spec 24986 5 25037
spec 24973 1 25038
mp 1104 25039 2711
mp 99 25040 2711
mp 23868 25041 23945
= 13 1846
subst 25043 1645 0 8797 2711
subst 16203 1650 1650 23951 25044
mp 24962 25042 25045
* 51 24137
* 25047 24137
= 24964 25048
imp 25049 89
all 25050
imp 25051 89
imp 24207 25052
imp 16326 25053
+ 1383 17
* 1973 25055
* 25056 25055
+ 25057 1
* 51 24377
* 25059 24377
= 25058 25060
imp 25061 89
all 25062
imp 25063 89
imp 24227 25064
imp 16350 25065
all 25066
* 2002 3088
* 25068 3088
+ 25069 1
* 51 150
* 25071 150
= 25070 25072
imp 25073 89
all 25074
imp 25075 89
imp 24244 25076
imp 24815 25077
all 25078
all 25079
* 1990 148
* 25081 148
+ 25082 1
= 25083 25072
imp 25084 89
all 25085
imp 25086 89
imp 24259 25087
imp 24255 25088
all 25089
all 25090
all 25091
* 2716 148
* 25093 148
+ 25094 1
= 25095 1632
imp 25096 89
all 25097
imp 25098 89
imp 24276 25099
imp 24271 25100
all 25101
all 25102
all 25103
all 25104
spec 1643 1261 2711
spec 25105 51 25106
spec 25092 998 25107
spec 25080 1265 25108
spec 25067 142 25109
spec 25054 717 25110
mp 1699 25111 16463
mp 1565 25112 16475
mp 24961 25046 25113
intro 25114
intro 25115
intro 25116
intro 25117
intro 25118
intro 25119
gen 25120
gen 25121
gen 25122
gen 25123
gen 25124
gen 25125
gen 25126
gen 25127
gen 25128
mp 1866 24956 25129
intro 25130
imp 24700 15744
imp 24428 25132
imp 4624 25133
imp 4623 25134
imp 24540 25135
imp 16326 25136
imp 24710 15781
imp 24441 25138
imp 99 25139
imp 1982 25140
imp 24547 25141
imp 16350 25142
all 25143
= 24723 1988
imp 25145 89
all 25146
imp 25147 89
= 4662 20892
imp 25149 89
all 25150
imp 25151 89
imp 24721 15823
imp 24454 25153
imp 99 25154
imp 4764 25155
imp 25152 25156
imp 25148 25157
all 25158
all 25159
= 24737 2004
imp 25161 89
all 25162
imp 25163 89
= 4742 2000
imp 25165 89
all 25166
imp 25167 89
imp 24735 2069
imp 24470 25169
imp 99 25170
imp 1104 25171
imp 25168 25172
imp 25164 25173
all 25174
all 25175
all 25176
= 24753 4592
imp 25178 89
all 25179
imp 25180 89
imp 24751 15887
imp 24487 25182
imp 99 25183
imp 1104 25184
imp 24491 25185
imp 25181 25186
all 25187
all 25188
all 25189
all 25190
* 5064 1990
+ 25192 1
= 25193 4649
imp 25194 89
all 25195
imp 25196 89
+ 2002 5
= 143 25198
imp 25199 15924
imp 24502 25200
imp 99 25201
imp 1104 25202
imp 18554 25203
imp 25197 25204
all 25205
all 25206
all 25207
all 25208
all 25209
* 5300 1265
+ 25211 1
= 25212 4729
imp 25213 89
all 25214
imp 25215 89
+ 2716 17
= 25217 1492
imp 1703 15951
imp 25218 25219
imp 99 25220
imp 1104 25221
imp 18569 25222
imp 25216 25223
all 25224
all 25225
all 25226
all 25227
all 25228
all 25229
* 5295 1265
+ 25231 1
= 25232 1381
imp 25233 89
all 25234
imp 25235 89
= 1410 20027
imp 25237 89
all 25238
imp 25239 89
imp 1703 4554
imp 1701 25241
imp 99 25242
imp 1104 25243
imp 25240 25244
imp 25236 25245
all 25246
all 25247
all 25248
all 25249
all 25250
all 25251
all 25252
spec 1757 1261 2711
spec 25253 1265 25254
spec 25230 998 25255
spec 25210 717 25256
spec 25191 142 25257
spec 25177 127 25258
spec 25160 17 25259
spec 25144 5 25260
spec 25137 1 25261
mp 1699 25262 16463
mp 1416 25263 18864
mp 1104 25264 2711
mp 99 25265 2711
mp 1701 25266 24526
mp 1703 25267 24779
intro 25268
intro 25269
intro 25270
intro 25271
intro 25272
intro 25273
gen 25274
gen 25275
gen 25276
gen 25277
gen 25278
gen 25279
gen 25280
gen 25281
gen 25282
mp 1845 25131 25283
intro 25284
= 1382 24422
imp 25286 89
all 25287
imp 25288 89
+ 1265 127
= 1925 25290
+ 998 127
= 25292 2046
= 4662 24430
imp 25294 89
all 25295
imp 25296 89
imp 25297 15744
imp 23873 25298
imp 25293 25299
imp 4624 25300
imp 4623 25301
+ 1265 142
= 25303 2044
= 4742 24443
imp 25305 89
all 25306
imp 25307 89
imp 25308 15781
imp 23882 25309
imp 25304 25310
imp 99 25311
imp 1982 25312
all 25313
+ 1261 17
= 25315 2041
= 1989 24456
imp 25317 89
all 25318
imp 25319 89
imp 25320 15823
imp 23892 25321
imp 25316 25322
imp 99 25323
imp 4764 25324
all 25325
all 25326
+ 1973 127
= 25055 25328
= 4175 24472
imp 25330 89
all 25331
imp 25332 89
imp 25333 2069
imp 23903 25334
imp 25329 25335
imp 99 25336
imp 1104 25337
all 25338
all 25339
all 25340
+ 2002 127
= 3088 25342
= 4639 18535
imp 25344 89
all 25345
imp 25346 89
imp 25347 15887
imp 1494 25348
imp 25343 25349
imp 99 25350
imp 1104 25351
all 25352
all 25353
all 25354
all 25355
= 24468 1492
imp 25357 18556
imp 99 25358
imp 1104 25359
all 25360
all 25361
all 25362
all 25363
all 25364
spec 18580 717 18581
spec 25365 1265 25366
spec 25356 1650 25367
spec 25341 127 25368
spec 25327 17 25369
spec 25314 5 25370
spec 25302 1 25371
mp 1104 25372 2711
mp 99 25373 2711
= 25292 8170
+ 23002 142
= 9572 25376
subst 25377 1759 717 24325 2711
subst 25375 1761 1265 24524 25378
mp 25291 25374 25379
mp 23867 25380 23953
= 21552 1647
imp 25382 89
all 25383
imp 25384 89
= 4662 16321
imp 25386 89
all 25387
imp 25388 89
= 4662 15732
imp 25390 89
all 25391
imp 25392 89
imp 25389 25393
imp 24218 25394
imp 24894 25395
= 4742 16345
imp 25397 89
all 25398
imp 25399 89
imp 25400 18790
imp 24792 25401
imp 24811 25402
all 25403
= 25 1973
imp 25405 89
all 25406
imp 25407 89
= 1989 16370
imp 25409 89
all 25410
imp 25411 89
imp 25412 18802
imp 136 25413
imp 25408 25414
all 25415
all 25416
spec 24574 1265 24583
spec 25417 998 25418
spec 25404 1265 25419
spec 25396 1650 25420
mp 24788 25421 24930
+ 1761 1
= 25423 1647
imp 25424 89
all 25425
imp 25426 89
= 21552 1761
imp 25428 89
all 25429
imp 25430 89
= 24827 5
imp 25432 89
all 25433
imp 25434 89
imp 25435 24218
imp 24835 25436
= 23133 17
imp 25438 89
all 25439
imp 25440 89
imp 123 24792
imp 25441 25442
all 25443
spec 140 998 2711
spec 25444 1764 25445
spec 25437 1650 25446
= 998 1764
= 1265 1
imp 25449 24218
spec 125 998 2711
spec 25450 1764 25451
= 1 1761
refl 1764
law 25454
subst 25453 1764 998 24188 25455
mp 25448 25452 25456
mp 25431 25447 25457
imp 24631 25435
imp 24831 25459
= 22667 17
imp 25461 89
all 25462
imp 25463 89
imp 123 24843
imp 25464 25465
all 25466
spec 140 1764 2711
spec 25467 1650 25468
spec 25460 1650 25469
= 2 717
imp 25471 89
all 25472
imp 25473 89
= 24827 8157
imp 25475 89
all 25476
imp 25477 89
imp 112 25478
imp 24788 25479
+ 25055 1
= 25481 24137
imp 25482 89
all 25483
imp 25484 89
imp 123 25485
imp 24894 25486
all 25487
= 4274 127
imp 25489 89
all 25490
imp 25491 89
= 24905 150
imp 25493 89
all 25494
imp 25495 89
imp 123 25496
imp 25492 25497
all 25498
all 25499
spec 159 998 2711
spec 25500 998 25501
spec 25488 0 25502
spec 25480 142 25503
mp 21556 25504 24825
spec 112 142 2711
mp 25474 25505 25506
mp 25427 25470 25507
mp 24627 25508 24673
mp 25427 25458 25509
mp 25385 25422 25510
imp 1998 25393
imp 25512 18839
imp 25513 89
imp 25514 89
imp 11250 25515
imp 25516 89
imp 25517 25393
spec 18860 1265 18861
spec 25518 998 25519
mp 1404 25520 2711
mp 1389 25511 25521
mp 25289 25381 25522
intro 25523
intro 25524
intro 25525
intro 25526
intro 25527
intro 25528
gen 25529
gen 25530
gen 25531
gen 25532
gen 25533
gen 25534
gen 25535
gen 25536
gen 25537
mp 1814 25285 25538
intro 25539
imp 24080 15744
imp 25293 25541
imp 4624 25542
imp 4623 25543
imp 25389 25544
imp 24203 25545
imp 24094 15781
imp 25304 25547
imp 99 25548
imp 1982 25549
imp 25400 25550
imp 24222 25551
all 25552
= 20893 4611
imp 25554 89
all 25555
imp 25556 89
= 1989 24722
imp 25558 89
all 25559
imp 25560 89
imp 24108 15823
imp 25316 25562
imp 99 25563
imp 4764 25564
imp 25561 25565
imp 25557 25566
all 25567
all 25568
= 2001 4674
imp 25570 89
all 25571
imp 25572 89
= 4175 24736
imp 25574 89
all 25575
imp 25576 89
imp 24122 2069
imp 25329 25578
imp 99 25579
imp 1104 25580
imp 25577 25581
imp 25573 25582
all 25583
all 25584
all 25585
= 4590 1988
imp 25587 89
all 25588
imp 25589 89
imp 24138 15887
imp 25343 25591
imp 99 25592
imp 1104 25593
imp 25347 25594
imp 25590 25595
all 25596
all 25597
all 25598
all 25599
= 4647 2004
imp 25601 89
all 25602
imp 25603 89
= 143 24377
imp 25605 15924
imp 25357 25606
imp 99 25607
imp 1104 25608
imp 18554 25609
imp 25604 25610
all 25611
all 25612
all 25613
all 25614
all 25615
= 25212 4592
imp 25617 89
all 25618
imp 25619 89
= 24485 1492
imp 25621 25219
imp 99 25622
imp 1104 25623
imp 18569 25624
imp 25620 25625
all 25626
all 25627
all 25628
all 25629
all 25630
all 25631
spec 25253 717 25254
spec 25632 142 25633
spec 25616 1265 25634
spec 25600 998 25635
spec 25586 127 25636
spec 25569 17 25637
spec 25553 5 25638
spec 25546 1 25639
mp 1565 25640 16475
mp 1389 25641 25521
mp 1104 25642 2711
mp 99 25643 2711
mp 25291 25644 25379
mp 24079 25645 24190
intro 25646
intro 25647
intro 25648
intro 25649
intro 25650
intro 25651
gen 25652
gen 25653
gen 25654
gen 25655
gen 25656
gen 25657
gen 25658
gen 25659
gen 25660
mp 1783 25540 25661
intro 25662
imp 24700 4397
imp 24428 25664
imp 4624 25665
imp 4623 25666
imp 24540 25667
imp 16326 25668
imp 24710 4447
imp 24441 25670
imp 99 25671
imp 1982 25672
imp 24547 25673
imp 16350 25674
all 25675
imp 24721 1134
imp 24454 25677
imp 99 25678
imp 4764 25679
imp 25152 25680
imp 25148 25681
all 25682
all 25683
imp 24735 1134
imp 24470 25685
imp 99 25686
imp 1104 25687
imp 25168 25688
imp 25164 25689
all 25690
all 25691
all 25692
imp 24751 1134
imp 24487 25694
imp 99 25695
imp 1104 25696
imp 24491 25697
imp 25181 25698
all 25699
all 25700
all 25701
all 25702
imp 25199 1134
imp 24502 25704
imp 99 25705
imp 1104 25706
imp 18554 25707
imp 25197 25708
all 25709
all 25710
all 25711
all 25712
all 25713
imp 25218 1704
imp 99 25715
imp 1104 25716
imp 18569 25717
imp 25216 25718
all 25719
all 25720
all 25721
all 25722
all 25723
all 25724
imp 25240 1707
imp 25236 25726
all 25727
all 25728
all 25729
all 25730
all 25731
all 25732
all 25733
spec 1717 1261 2711
spec 25734 1265 25735
spec 25725 998 25736
spec 25714 717 25737
spec 25703 142 25738
spec 25693 127 25739
spec 25684 17 25740
spec 25676 5 25741
spec 25669 1 25742
mp 1699 25743 2711
mp 1416 25744 2711
mp 1104 25745 2711
mp 99 25746 2711
mp 1701 25747 2711
mp 1703 25748 2711
mp 984 25749 2711
intro 25750
mp 1134 2711 25751
= 717 1700
= 142 1702
* 51 24427
* 25755 24427
+ 25756 1
* 1383 1700
* 25758 1700
= 25757 25759
imp 25760 89
all 25761
imp 25762 89
* 51 24440
* 25764 24440
+ 25765 1
* 1974 8157
* 25767 8157
= 25766 25768
imp 25769 89
all 25770
imp 25771 89
= 1162 15732
imp 25773 89
all 25774
imp 25775 89
imp 25772 25776
imp 16326 25777
* 51 3088
* 25779 3088
+ 25780 1
* 1973 24137
* 25782 24137
= 25781 25783
imp 25784 89
all 25785
imp 25786 89
imp 25787 18790
imp 16350 25788
all 25789
* 51 24468
* 25791 24468
+ 25792 1
* 2002 150
* 25794 150
= 25793 25795
imp 25796 89
all 25797
imp 25798 89
imp 25799 18802
imp 16375 25800
all 25801
all 25802
* 51 148
* 25804 148
+ 25805 1
* 1990 150
* 25807 150
= 25806 25808
imp 25809 89
all 25810
imp 25811 89
imp 25812 18815
imp 16401 25813
all 25814
all 25815
all 25816
= 25806 1632
imp 25818 89
all 25819
imp 25820 89
imp 25821 1329
imp 2301 25822
all 25823
all 25824
all 25825
all 25826
spec 1742 51 2711
spec 25827 1261 25828
spec 25817 1265 25829
spec 25803 998 25830
spec 25790 17 25831
spec 25778 5 25832
mp 1699 25833 2711
= 25766 15732
imp 25835 89
all 25836
imp 25837 89
= 2715 24081
imp 25839 89
all 25840
imp 25841 89
subst 25842 717 1700 2711 2711
subst 25838 142 1702 2711 25843
mp 25763 25834 25844
intro 25845
imp 206 25753
imp 24700 25847
= 998 8157
imp 206 25849
imp 24710 25850
all 25851
= 21552 18
= 1265 18
imp 206 25854
imp 25853 25855
all 25856
all 25857
spec 1215 142 2711
spec 25858 998 25859
spec 25852 5 25860
spec 25848 1 25861
mp 1703 25862 2711
mp 206 25863 2711
mp 25754 25846 25864
intro 25865
= 2902 1650
= 998 2902
imp 1553 25868
imp 25867 25869
= 1265 23133
imp 309 25871
imp 24108 25872
all 25873
= 4274 18
= 17 4274
imp 309 25876
imp 25875 25877
all 25878
all 25879
spec 1208 1265 2711
spec 25880 717 25881
spec 25874 127 25882
spec 25870 17 25883
mp 1701 25884 2711
mp 925 25885 2711
mp 25753 25866 25886
intro 25887
mp 206 25888 25750
intro 25889
imp 207 1553
imp 2142 25891
spec 1200 127 2711
spec 25892 17 25893
mp 1104 25894 2711
mp 984 25895 2711
mp 925 25890 25896
intro 25897
mp 1462 2711 25898
= 1265 1492
= 998 143
* 1383 1259
* 25902 1259
+ 25903 1
* 51 1650
* 25905 1650
= 25904 25906
imp 25907 89
all 25908
imp 25909 89
* 1974 1256
* 25911 1256
+ 25912 1
* 51 24107
* 25914 24107
= 25913 25915
imp 25916 89
all 25917
imp 25918 89
* 3053 17
+ 25920 1
= 25921 2714
imp 25922 89
all 25923
imp 25924 89
imp 25919 25925
imp 24540 25926
* 1973 1700
* 25928 1700
+ 25929 1
* 51 8157
* 25931 8157
= 25930 25932
imp 25933 89
all 25934
imp 25935 89
imp 25936 24227
imp 24547 25937
all 25938
= 1137 20892
imp 25940 89
all 25941
imp 25942 89
* 2002 25315
* 25944 25315
+ 25945 1
= 25946 25072
imp 25947 89
all 25948
imp 25949 89
imp 25950 24244
imp 25943 25951
all 25952
all 25953
= 1137 24250
imp 25955 89
all 25956
imp 25957 89
imp 25087 24259
imp 25958 25959
all 25960
all 25961
all 25962
= 1731 24266
imp 25964 89
all 25965
imp 25966 89
imp 25099 24276
imp 25967 25968
all 25969
all 25970
all 25971
all 25972
spec 1742 1261 2711
spec 25973 51 25974
spec 25963 142 25975
spec 25954 717 25976
spec 25939 1 25977
spec 25927 127 25978
mp 1416 25979 2711
= 25913 2714
imp 25981 89
all 25982
imp 25983 89
subst 16436 998 143 2711 2711
subst 25984 1265 1492 2711 25985
mp 25910 25980 25986
intro 25987
= 1265 7602
imp 623 25989
imp 24700 25990
= 1261 2876
imp 309 25992
imp 24710 25993
all 25994
= 17 21552
imp 309 25996
imp 25853 25997
all 25998
all 25999
spec 1208 142 2711
spec 26000 998 26001
spec 25995 5 26002
spec 25991 1 26003
mp 1703 26004 2711
mp 309 26005 2711
mp 25901 25988 26006
intro 26007
= 1261 1650
imp 206 26009
imp 25867 26010
= 1383 24107
imp 206 26012
imp 24108 26013
all 26014
= 1974 18
imp 206 26016
imp 25875 26017
all 26018
all 26019
spec 1215 1265 2711
spec 26020 717 26021
spec 26015 127 26022
spec 26011 17 26023
mp 1701 26024 2711
mp 623 26025 2711
mp 25900 26008 26026
intro 26027
mp 206 2711 25750
intro 26029
dne 26030
mp 623 26028 26031
intro 26032
imp 4624 2495
spec 1200 5 2711
spec 26034 1 26035
mp 99 26036 2711
mp 207 26037 2711
mp 309 26033 26038
intro 26039
mp 1470 25899 26040
intro 26041
mp 1473 25752 26042
intro 26043
intro 26044
intro 26045
intro 26046
intro 26047
intro 26048
intro 26049
gen 26050
gen 26051
gen 26052
gen 26053
gen 26054
gen 26055
gen 26056
gen 26057
gen 26058
mp 1758 25663 26059
intro 26060
s 1145
+ 26062 1
= 26063 1241
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
s 1241
+ 26069 1
= 26070 5
imp 26071 89
all 26072
imp 26073 89
imp 26074 89
= 8 1241
imp 26076 89
all 26077
imp 26078 89
imp 26075 26079
spec 375 16524 2711
spec 26080 1145 26081
s 1632
+ 26083 1
= 26084 1632
imp 26085 89
all 26086
imp 26087 89
* 142 25
* 26089 25
spec 196 26090 2711
= 26084 1629
imp 26092 89
all 26093
imp 26094 89
s 1629
+ 26096 1
* 1265 1492
* 26098 1492
= 26097 26099
imp 26100 89
all 26101
imp 26102 89
+ 26099 1
= 26104 5
imp 26105 89
all 26106
imp 26107 89
= 26097 5
imp 26109 89
all 26110
imp 26111 89
imp 26108 26112
imp 26103 26113
s 26099
+ 26115 1
= 26116 17
imp 26117 89
all 26118
imp 26119 89
= 26116 5
imp 26121 89
all 26122
imp 26123 89
imp 123 26124
imp 26120 26125
all 26126
s 26090
spec 140 26128 2711
spec 26127 1632 26129
spec 26114 26090 26130
+ 1145 1235
* 266 1615
+ 26132 26133
s 26134
+ 26135 1
= 26136 1629
imp 26137 89
all 26138
imp 26139 89
= 26084 26135
imp 26141 89
all 26142
imp 26143 89
+ 1241 1232
* 266 1613
+ 26145 26146
s 26147
= 26097 26148
imp 26149 89
all 26150
imp 26151 89
+ 26148 1
= 26153 5
imp 26154 89
all 26155
imp 26156 89
imp 26157 26112
imp 26152 26158
+ 16524 2099
* 266 6874
+ 26160 26161
s 26162
spec 26127 26163 26129
spec 26159 1632 26164
= 26128 26163
= 26083 1
imp 26167 26112
spec 125 26128 2711
spec 26168 26163 26169
+ 9043 9007
+ 9043 26171
+ 17112 26172
+ 51 26173
= 1 26135
= 26135 1
+ 26173 51
+ 6941 6648
+ 6941 26178
+ 17114 26179
+ 26180 51
= 26181 1
+ 51 26172
+ 17112 26183
+ 17114 246
+ 17114 1
+ 51 26186
= 26185 26187
* 17 6895
+ 26189 8
+ 26189 1
+ 5 26191
= 26190 26192
all 26193
spec 34 17112 2711
spec 26194 51 26195
spec 26188 26172 26196
+ 26172 51
+ 17112 26198
+ 26179 51
+ 17114 26200
= 26201 26186
= 26200 1
+ 51 26171
+ 9043 26204
+ 6941 246
+ 51 17890
= 26206 26207
+ 6943 8
+ 6943 1
+ 5 26210
= 26209 26211
all 26212
spec 34 9043 2711
spec 26213 51 26214
spec 26208 26171 26215
+ 26171 51
+ 9043 26217
+ 26178 51
+ 6941 26219
= 26220 17890
= 26219 1
+ 51 9007
+ 9043 26223
spec 26208 9007 26215
+ 9007 51
+ 9043 26226
+ 6648 51
+ 6941 26228
= 26229 17890
+ 6648 1
+ 1 6648
= 26231 26232
spec 15 9007 2711
spec 26233 51 26234
refl 26227
law 26236
subst 26230 26226 26223 26235 26237
+ 26178 1
+ 6941 26231
= 26239 26240
+ 18069 1
= 26242 26209
all 26243
spec 23 9043 2711
spec 26244 9007 26245
spec 26241 51 26246
subst 26222 26227 26224 26238 26247
subst 26222 26224 26204 26225 26248
refl 26218
law 26250
subst 26221 26217 26204 26249 26251
+ 26179 1
+ 6941 26239
= 26253 26254
spec 26244 26171 26245
spec 26255 51 26256
subst 26203 26218 26205 26252 26257
subst 26203 26205 26183 26216 26258
refl 26199
law 26260
subst 26202 26198 26183 26259 26261
+ 26180 1
+ 17114 26253
= 26263 26264
+ 26189 5
+ 26266 1
= 26267 26190
all 26268
spec 23 17112 2711
spec 26269 26172 26270
spec 26265 51 26271
subst 26182 26199 26184 26262 26272
subst 26182 26184 26174 26197 26273
s 26173
= 1 26181
+ 26173 0
s 26277
+ 26180 0
s 26279
= 26280 208
add0 26173
law 26282
refl 26278
law 26284
subst 26281 26277 26173 26283 26285
addS 26173 0
law 26287
subst 26182 26278 26275 26286 26288
refl 26177
law 26290
subst 26276 26177 26275 26289 26291
= 26135 208
= 26134 1
+ 17112 9007
+ 9043 9043
+ 26295 26296
+ 17114 6648
+ 6941 6941
+ 26298 26299
= 26300 1
+ 9007 26296
+ 17112 26302
+ 6648 26299
+ 17114 26304
= 26305 26186
= 26304 1
+ 9007 9043
+ 9043 26308
+ 6648 6941
+ 6941 26310
= 26311 17890
spec 26233 9043 26234
refl 26309
law 26314
subst 26312 26308 26171 26313 26315
+ 6648 17890
= 26317 26240
+ 6655 8
+ 6655 1
+ 5 26320
= 26319 26321
all 26322
spec 34 9007 2711
spec 26323 9043 26324
spec 26318 9043 26325
subst 26307 26309 26172 26316 26326
refl 26303
law 26328
subst 26306 26302 26172 26327 26329
+ 26298 1
+ 17114 26231
= 26331 26332
spec 26269 9007 26270
spec 26333 26296 26334
subst 26301 26303 26173 26330 26335
+ 26295 26161
+ 26298 26133
= 26338 26331
= 26133 1
+ 51 51
* 26341 9043
* 26341 6941
= 26343 1
+ 18135 18135
+ 18138 18138
= 26346 1
+ 9043 18135
+ 6941 18138
= 26349 17890
refl 26348
law 26351
subst 26350 18135 9043 18151 26352
+ 1 18138
= 26346 26354
refl 26345
law 26356
subst 26355 18135 9043 18151 26357
subst 26347 26348 26296 26353 26358
* 26341 1
+ 55 55
= 26360 26361
+ 51 5
* 26363 1
+ 55 59
= 26364 26365
all 26366
spec 80 51 2711
spec 26367 51 26368
spec 26362 9043 26369
subst 26344 26345 26296 26359 26370
* 26341 6874
* 26341 1615
= 26373 26360
= 1615 1
= 1615 720
refl 6874
law 26377
subst 26376 70 7029 9109 26378
subst 26375 22094 9043 22166 26379
refl 26372
law 26381
subst 26374 6874 9043 26380 26382
* 1 1615
= 26133 26384
= 1 26341
= 26341 1
+ 51 0
s 26388
= 26389 208
add0 51
law 26391
refl 26389
law 26393
subst 26390 26388 51 26392 26394
addS 51 0
law 26396
subst 26387 26389 266 26395 26397
refl 26341
law 26399
subst 26386 26341 266 26398 26400
refl 26161
law 26402
subst 26385 266 26341 26401 26403
subst 26340 26372 26342 26383 26404
subst 26340 26342 26296 26371 26405
refl 26337
law 26407
subst 26339 26161 26296 26406 26408
+ 1 26133
= 26134 26410
= 26132 1
+ 17112 2099
+ 17114 1235
= 26414 26186
refl 26413
law 26416
subst 26415 2099 9007 17375 26417
+ 1 1235
= 26132 26419
refl 26160
law 26421
subst 26420 16524 17112 17215 26422
subst 26412 26413 26295 26418 26423
refl 26162
law 26425
subst 26411 26160 26295 26424 26426
subst 26294 26337 26297 26409 26427
subst 26294 26297 26173 26336 26428
refl 26163
law 26430
subst 26293 26162 26173 26429 26431
subst 26176 26275 26177 26292 26432
subst 26176 26177 26174 26274 26433
subst 26175 26163 26174 26434 26431
= 26083 208
= 1632 1
+ 6679 1017
* 26438 42
+ 6893 6647
+ 5 127
* 26440 26441
= 26442 1
+ 17112 9043
+ 26444 26171
+ 17114 6941
+ 26446 1
+ 17114 17890
= 26447 26448
spec 26269 9043 26270
spec 26449 26171 26450
* 6679 42
* 1017 42
+ 26452 26453
* 6893 26441
* 6647 26441
+ 26455 26456
= 26457 1
+ 26444 26453
+ 26446 26456
= 26460 26447
= 26456 1
+ 6855 17363
+ 7001 6757
= 26464 1
+ 9043 17363
+ 6941 6757
= 26467 17890
refl 26466
law 26469
subst 26468 17363 9007 17370 26470
+ 1 6757
= 26464 26472
refl 26463
law 26474
subst 26473 6855 9043 18110 26475
subst 26465 26466 26171 26471 26476
* 6654 8
* 6654 5
+ 26479 6730
= 26478 26480
all 26481
spec 74 1017 2711
spec 26482 1 26483
spec 9329 17 26484
subst 26462 26463 26171 26477 26485
refl 26459
law 26487
subst 26461 26453 26171 26486 26488
+ 1 26456
= 26457 26490
= 26455 1
+ 17200 22153
* 6893 127
+ 17201 26494
= 26495 1
+ 17112 22153
+ 17114 26494
= 26498 26186
= 26494 1
subst 26500 22147 9043 22152 22154
refl 26497
law 26502
subst 26499 22153 9043 26501 26503
+ 1 26494
= 26495 26505
refl 26493
law 26507
subst 26506 17200 17112 17210 26508
subst 26496 26497 26444 26504 26509
* 6893 8
+ 17201 7509
= 26511 26512
* 6895 8
* 6895 5
+ 26515 6896
= 26514 26516
all 26517
spec 74 6679 2711
spec 26518 1 26519
spec 26513 17 26520
subst 26492 26493 26444 26510 26521
refl 26454
law 26523
subst 26491 26452 26444 26522 26524
subst 26458 26459 26445 26489 26525
* 26440 1
+ 7509 7054
= 26527 26528
+ 6895 5
* 26530 1
+ 6896 59
= 26531 26532
all 26533
spec 80 6679 2711
spec 26534 1017 26535
spec 26529 42 26536
subst 26443 26454 26445 26526 26537
subst 26443 26445 26173 26451 26538
* 26438 25
* 26440 150
= 26541 26527
= 128 9572
spec 15 17 2711
spec 26543 1 26544
refl 26540
law 26546
subst 26542 25 42 26545 26547
* 1 150
= 1632 26549
= 1631 1
* 142 42
* 717 26441
= 26553 1
+ 753 161
+ 718 1234
= 26556 1
+ 6679 161
+ 6893 1234
+ 6893 1
= 26559 26560
refl 26558
law 26562
subst 26561 161 1017 7062 26563
= 26556 8432
refl 26555
law 26566
subst 26565 753 6679 7517 26567
subst 26557 26558 26438 26564 26568
* 717 8
+ 718 720
= 26570 26571
spec 8314 1 8315
spec 26572 17 26573
subst 26554 26555 26438 26569 26574
= 1631 720
refl 26089
law 26577
subst 26576 25 42 26545 26578
subst 26551 26552 26438 26575 26579
refl 26090
law 26581
subst 26550 26089 26438 26580 26582
subst 26437 26540 26439 26548 26583
subst 26437 26439 26173 26539 26584
refl 26128
law 26586
subst 26436 26090 26173 26585 26587
subst 26167 26275 26177 26292 26588
subst 26167 26177 26174 26274 26589
subst 26167 26174 26163 26435 26590
mp 26166 26170 26591
mp 26144 26165 26592
+ 26147 1
= 26594 1629
imp 26595 89
all 26596
imp 26597 89
= 26136 26147
imp 26599 89
all 26600
imp 26601 89
+ 1676 1669
* 1265 1234
* 266 26604
+ 26603 26605
= 26153 26606
imp 26607 89
all 26608
imp 26609 89
+ 26606 1
= 26611 5
imp 26612 89
all 26613
imp 26614 89
imp 26615 26157
imp 26610 26616
s 26606
+ 26618 1
= 26619 17
imp 26620 89
all 26621
imp 26622 89
= 26619 5
imp 26624 89
all 26625
imp 26626 89
imp 123 26627
imp 26623 26628
all 26629
spec 140 26163 2711
spec 26630 26134 26631
spec 26617 1632 26632
+ 26133 1
= 26634 26146
imp 26635 89
all 26636
imp 26637 89
s 26132
+ 26639 1
= 26640 26145
imp 26641 89
all 26642
imp 26643 89
s 26145
+ 26645 1
= 26646 26603
imp 26647 89
all 26648
imp 26649 89
+ 26146 1
= 26651 5
imp 26652 89
all 26653
imp 26654 89
+ 26603 5
= 26153 26656
imp 26657 89
all 26658
imp 26659 89
imp 26655 26660
imp 26650 26661
s 26603
+ 26663 1
+ 17586 1263
= 26664 26665
imp 26666 89
all 26667
imp 26668 89
+ 26603 17
s 26670
+ 26671 1
+ 26665 5
= 26672 26673
imp 26674 89
all 26675
imp 26676 89
imp 123 26677
imp 26669 26678
all 26679
s 26665
+ 26681 1
= 26682 127
imp 26683 89
all 26684
imp 26685 89
+ 26665 17
s 26687
+ 26688 1
= 26689 150
imp 26690 89
all 26691
imp 26692 89
imp 123 26693
imp 26686 26694
all 26695
all 26696
spec 1729 26160 2711
spec 26697 26132 26698
spec 26680 26161 26699
spec 26662 26133 26700
= 26070 1676
imp 26702 89
all 26703
imp 26704 89
+ 1676 5
= 26646 26706
imp 26707 89
all 26708
imp 26709 89
imp 21654 26710
imp 26705 26711
s 1676
+ 26713 1
= 26714 17586
imp 26715 89
all 26716
imp 26717 89
+ 1676 17
s 26719
+ 26720 1
+ 17586 5
= 26721 26722
imp 26723 89
all 26724
imp 26725 89
imp 123 26726
imp 26718 26727
all 26728
s 17586
+ 26730 1
= 26731 127
imp 26732 89
all 26733
imp 26734 89
+ 17586 17
s 26736
+ 26737 1
= 26738 150
imp 26739 89
all 26740
imp 26741 89
imp 123 26742
imp 26735 26743
all 26744
all 26745
spec 1729 16524 2711
spec 26746 1145 26747
spec 26729 2099 26748
spec 26712 1235 26749
mp 26067 26750 2711
mp 1735 26751 2711
mp 26644 26701 26752
+ 1615 1
= 26754 1613
imp 26755 89
all 26756
imp 26757 89
= 1614 5
imp 26759 89
all 26760
imp 26761 89
* 266 5
= 26651 26763
imp 26764 89
all 26765
imp 26766 89
imp 26762 26767
imp 538 26768
* 266 17
+ 26770 1
= 26771 26763
imp 26772 89
all 26773
imp 26774 89
imp 123 26775
imp 538 26776
all 26777
= 267 127
imp 26779 89
all 26780
imp 26781 89
= 26771 163
imp 26783 89
all 26784
imp 26785 89
imp 123 26786
imp 26782 26787
all 26788
all 26789
spec 172 266 2711
spec 26790 266 26791
spec 26778 6874 26792
spec 26769 1615 26793
spec 107 266 2711
mp 538 26794 26795
= 1146 1241
imp 26797 89
all 26798
imp 26799 89
= 1233 1669
imp 26801 89
all 26802
imp 26803 89
= 1242 1935
imp 26805 89
all 26806
imp 26807 89
* 1265 718
= 1614 26809
imp 26810 89
all 26811
imp 26812 89
imp 26808 26813
imp 26804 26814
= 1670 1263
imp 26816 89
all 26817
imp 26818 89
* 1265 1138
+ 26820 1
* 1261 2126
= 26821 26822
imp 26823 89
all 26824
imp 26825 89
imp 10202 26826
imp 26819 26827
all 26828
= 1264 21963
imp 26830 89
all 26831
imp 26832 89
+ 1273 1
= 26834 1464
imp 26835 89
all 26836
imp 26837 89
* 1261 1240
+ 26839 1
* 1383 163
= 26840 26841
imp 26842 89
all 26843
imp 26844 89
imp 26838 26845
imp 26833 26846
all 26847
all 26848
* 2253 142
+ 26850 1
= 26851 15726
imp 26852 89
all 26853
imp 26854 89
+ 1457 1
= 26856 15732
imp 26857 89
all 26858
imp 26859 89
* 1383 161
+ 26861 1
* 1974 163
= 26862 26863
imp 26864 89
all 26865
imp 26866 89
imp 26860 26867
imp 26855 26868
all 26869
all 26870
all 26871
* 2393 142
+ 26873 1
= 26874 1235
imp 26875 89
all 26876
imp 26877 89
= 25921 1145
imp 26879 89
all 26880
imp 26881 89
* 1974 161
+ 26883 1
= 26884 1615
imp 26885 89
all 26886
imp 26887 89
imp 26882 26888
imp 26878 26889
all 26890
all 26891
all 26892
all 26893
spec 1626 142 2711
spec 26894 717 26895
spec 26872 17 26896
spec 26849 127 26897
spec 26829 1 26898
spec 26815 5 26899
mp 1735 26900 2711
= 1146 26062
imp 26902 89
all 26903
imp 26904 89
= 1242 26069
imp 26906 89
all 26907
imp 26908 89
imp 26074 17615
imp 26909 26910
= 10009 17
imp 26912 89
all 26913
imp 26914 89
= 10009 5
imp 26916 89
all 26917
imp 26918 89
imp 123 26919
imp 26915 26920
all 26921
s 16524
spec 140 16524 2711
spec 26922 26923 26924
spec 26911 1145 26925
spec 117 16524 2711
mp 26905 26926 26927
mp 26067 26928 2711
mp 26800 26901 26929
mp 26758 26796 26930
mp 26638 26753 26931
mp 26602 26633 26932
= 26134 1632
= 26147 1
imp 26935 26615
spec 125 26134 2711
spec 26936 1632 26937
= 1 1629
= 1629 1
+ 6895 6654
+ 17 142
* 26941 26942
= 26943 1
+ 26446 26178
+ 26189 6943
+ 26946 1
+ 26189 26210
= 26947 26948
* 127 7924
+ 26950 5
+ 26951 1
+ 26950 8
= 26952 26953
all 26954
spec 23 17114 2711
spec 26955 6941 26956
spec 26949 26178 26957
* 6895 26942
* 6654 26942
+ 26959 26960
= 26961 1
+ 26946 26960
= 26963 26947
= 26960 1
* 6654 142
+ 7002 26966
= 26967 1
+ 6943 26966
= 26969 26210
= 26966 1
subst 26971 6750 6648 6756 6758
refl 26467
law 26973
subst 26970 6757 6648 26972 26974
+ 1 26966
= 26967 26976
refl 26464
law 26978
subst 26977 7001 6941 7028 26979
subst 26968 26467 26178 26975 26980
* 6654 25
+ 7002 6730
= 26982 26983
* 8377 8
* 8377 5
+ 26986 16086
= 26985 26987
all 26988
spec 74 6647 2711
spec 26989 5 26990
spec 26984 127 26991
subst 26965 26464 26178 26981 26992
refl 26460
law 26994
subst 26964 26456 26178 26993 26995
+ 1 26960
= 26961 26997
= 26959 1
* 6895 17
* 6895 142
+ 27000 27001
= 27002 1
+ 26189 27001
= 27004 26191
= 27001 1
* 17 1231
= 27007 70
refl 22148
law 27009
subst 27008 1234 6647 6753 27010
spec 6898 127 6899
subst 27006 22148 6941 27011 27012
refl 26498
law 27014
subst 27005 26494 6941 27013 27015
+ 1 27001
= 27002 27017
= 27000 1
* 17 1240
= 27020 70
refl 17204
law 27022
subst 27021 718 6893 6904 27023
spec 6898 5 6899
subst 27019 17204 17114 27024 27025
refl 26495
law 27027
subst 27018 17201 17114 27026 27028
subst 27003 26498 26446 27016 27029
* 6895 25
+ 27000 6896
= 27031 27032
* 7924 8
* 7924 5
* 7924 1
+ 27035 27036
= 27034 27037
all 27038
spec 74 6893 2711
spec 27039 5 27040
spec 27033 127 27041
subst 26999 26495 26446 27030 27042
refl 26457
law 27044
subst 26998 26455 26446 27043 27045
subst 26962 26460 26945 26996 27046
* 26941 1
+ 6896 6730
= 27048 27049
+ 7924 5
* 27051 1
+ 27036 59
= 27052 27053
all 27054
spec 80 6893 2711
spec 27055 6647 27056
spec 27050 26441 27057
subst 26944 26457 26945 27047 27058
subst 26944 26945 26180 26958 27059
* 26941 148
= 27061 27048
spec 8171 5 8172
refl 26541
law 27064
subst 27062 150 26441 27063 27065
* 1 148
= 1629 27067
= 1628 1
* 998 26942
= 27070 1
+ 1240 1231
= 27072 1
+ 6895 1231
+ 6895 1
= 27074 27075
refl 26559
law 27077
subst 27076 1234 6647 6753 27078
= 27072 8270
refl 26556
law 27081
subst 27080 718 6893 6904 27082
subst 27073 26559 26440 27079 27083
* 998 25
+ 1240 2610
= 27085 27086
spec 8282 5 8283
spec 27087 127 27088
subst 27071 26556 26440 27084 27089
= 1628 2610
refl 1631
law 27092
subst 27091 150 26441 27063 27093
subst 27069 26553 26440 27090 27094
refl 1632
law 27096
subst 27068 1631 26440 27095 27097
subst 26940 26541 26442 27066 27098
subst 26940 26442 26180 27060 27099
subst 26939 1632 26180 27100 27097
+ 26189 6655
+ 6943 6943
+ 27102 27103
= 27104 1
+ 6655 27103
+ 26189 27106
= 27107 26191
= 27106 1
+ 6655 6943
+ 6943 27110
= 27111 26210
+ 1 6655
= 26320 27113
spec 15 6648 2711
spec 27114 6941 27115
refl 26311
law 27117
subst 27112 26310 26178 27116 27118
+ 6655 26210
+ 6943 26320
= 27120 27121
* 717 8377
+ 27123 8
+ 27123 1
+ 5 27125
= 27124 27126
all 27127
spec 34 6648 2711
spec 27128 6941 27129
spec 27122 6941 27130
subst 27109 26311 26179 27119 27131
refl 26305
law 27133
subst 27108 26304 26179 27132 27134
+ 27102 1
+ 26189 26320
= 27136 27137
spec 26955 6648 26956
spec 27138 26299 27139
subst 27105 26305 26180 27135 27140
+ 27102 26146
= 27142 27136
= 26146 1
* 26341 6943
= 27145 1
* 51 6943
+ 27147 27147
= 27148 1
+ 6943 27147
= 27150 26210
spec 56 6941 2711
refl 26349
law 27153
subst 27151 18138 6941 27152 27154
+ 1 27147
= 27148 27156
refl 26346
law 27158
subst 27157 18138 6941 27152 27159
subst 27149 26349 26299 27155 27160
spec 26362 6941 26369
subst 27146 26346 26299 27161 27162
* 26341 1613
= 27164 26360
= 1613 1
= 22058 1
* 1240 142
= 27168 6679
refl 22156
law 27170
subst 27169 718 6893 6904 27171
= 1 27168
spec 6911 127 6912
subst 27173 22156 2105 27174 27171
subst 27167 22156 26494 27172 27175
subst 27167 26494 22148 27012 27176
subst 27167 22148 6941 27011 27177
= 1613 2610
refl 1615
law 27180
subst 27179 163 2104 6869 27181
subst 27166 2105 6941 27178 27182
refl 26373
law 27184
subst 27165 1615 6941 27183 27185
* 1 1613
= 26146 27187
refl 26133
law 27189
subst 27188 266 26341 26401 27190
subst 27144 26373 26343 27186 27191
subst 27144 26343 26299 27163 27192
refl 26338
law 27194
subst 27143 26133 26299 27193 27195
+ 1 26146
= 26147 27197
= 26145 1
+ 26189 1232
= 27200 26191
= 1232 1
subst 27202 6757 6648 26972 6762
refl 26414
law 27204
subst 27201 1235 6648 27203 27205
+ 1 1232
= 26145 27207
= 1241 1
= 1241 7029
refl 1145
law 27211
subst 27210 718 6893 6904 27212
subst 27209 17201 17114 27026 27213
refl 26132
law 27215
subst 27208 1145 17114 27214 27216
subst 27199 26414 26298 27206 27217
refl 26134
law 27219
subst 27198 26132 26298 27218 27220
subst 26935 26338 26300 27196 27221
subst 26935 26300 26180 27141 27222
subst 26935 26180 1632 27101 27223
mp 26934 26938 27224
mp 26598 26933 27225
mp 26140 26593 27226
mp 26095 26131 27227
mp 1636 27228 2711
mp 26088 26091 27229
intro 27230
mp 26068 26082 27231
intro 27232
intro 27233
gen 27234
gen 27235
gen 27236
gen 27237
gen 27238
gen 27239
mp 1743 26061 27240
intro 27241
+ 446 17
+ 27243 1
= 27244 150
imp 27245 89
all 27246
imp 27247 89
= 1720 27243
imp 27249 89
all 27250
imp 27251 89
s 1492
+ 27253 1
+ 848 127
= 27254 27255
imp 27256 89
all 27257
imp 27258 89
+ 27255 1
= 27260 5
imp 27261 89
all 27262
imp 27263 89
= 27254 5
imp 27265 89
all 27266
imp 27267 89
imp 27264 27268
imp 27259 27269
s 1650
+ 27271 1
= 27272 17
imp 27273 89
all 27274
imp 27275 89
= 27272 5
imp 27277 89
all 27278
imp 27279 89
imp 123 27280
imp 27276 27281
all 27282
+ 406 5
s 150
spec 140 27285 2711
spec 27283 27284 27286
spec 27270 25 27287
= 27285 27284
= 1719 1
imp 27290 27268
spec 125 27285 2711
spec 27291 27284 27292
= 1 27243
s 143
= 447 27295
spec 11 127 2711
spec 27296 5 27297
refl 27284
law 27299
subst 27294 27284 27285 27298 27300
mp 27289 27293 27301
mp 27252 27288 27302
+ 848 1
= 27304 142
imp 27305 89
all 27306
imp 27307 89
= 27260 9789
imp 27309 89
all 27310
imp 27311 89
imp 136 27312
imp 27308 27313
s 998
+ 27315 1
= 27316 717
imp 27317 89
all 27318
imp 27319 89
+ 27315 17
+ 27321 1
= 27322 1259
imp 27323 89
all 27324
imp 27325 89
imp 123 27326
imp 27320 27327
all 27328
s 1265
+ 27330 1
= 27331 127
imp 27332 89
all 27333
imp 27334 89
+ 27330 17
+ 27336 1
= 27337 150
imp 27338 89
all 27339
imp 27340 89
imp 123 27341
imp 27335 27342
all 27343
all 27344
spec 159 406 2711
spec 27345 17 27346
spec 27329 5 27347
spec 27314 1 27348
mp 451 27349 2711
mp 123 27350 2711
mp 27248 27303 27351
intro 27352
intro 27353
gen 27354
gen 27355
gen 27356
gen 27357
mp 1730 27242 27358
intro 27359
= 998 24427
imp 1160 89
imp 25989 27362
imp 27361 27363
imp 24540 27364
imp 16326 27365
= 1265 24137
imp 25992 1683
imp 27367 27368
imp 24547 27369
imp 16350 27370
all 27371
= 1261 24377
= 1383 25
imp 27374 1683
imp 27373 27375
imp 24559 27376
imp 25148 27377
all 27378
all 27379
= 127 24750
= 1974 25
imp 27382 1683
imp 27381 27383
imp 24568 27384
imp 25164 27385
all 27386
all 27387
all 27388
+ 18535 1
= 27390 4592
imp 27391 89
all 27392
imp 27393 89
= 127 25198
imp 27395 1684
imp 4402 27396
imp 27394 27397
all 27398
all 27399
all 27400
all 27401
+ 18550 1
= 27403 1409
imp 27404 89
all 27405
imp 27406 89
= 1162 20967
imp 27408 89
all 27409
imp 27410 89
imp 27411 1685
imp 27407 27412
all 27413
all 27414
all 27415
all 27416
all 27417
spec 1693 1261 2711
spec 27418 1265 27419
spec 27402 998 27420
spec 27389 717 27421
spec 27380 142 27422
spec 27372 17 27423
spec 27366 1 27424
mp 1699 27425 2711
mp 1416 27426 2711
mp 25753 27427 2711
mp 25901 27428 2711
mp 984 27429 2711
intro 27430
mp 25901 27431 26006
intro 27432
mp 25753 27433 25886
intro 27434
mp 309 27435 26038
intro 27436
mp 925 27437 25896
intro 27438
dne 27439
intro 27440
intro 27441
intro 27442
intro 27443
intro 27444
intro 27445
intro 27446
gen 27447
gen 27448
gen 27449
gen 27450
gen 27451
gen 27452
gen 27453
gen 27454
gen 27455
mp 1718 27360 27456
intro 27457
s 6619
+ 27459 1
= 27460 6619
imp 27461 89
all 27462
imp 27463 89
spec 196 6612 2711
= 8807 6619
imp 27466 89
all 27467
imp 27468 89
= 27460 6583
imp 27470 89
all 27471
imp 27472 89
* 1265 1265
s 27474
+ 27475 1
= 27476 6612
imp 27477 89
all 27478
imp 27479 89
+ 6612 1
= 27481 5
imp 27482 89
all 27483
imp 27484 89
= 27476 5
imp 27486 89
all 27487
imp 27488 89
imp 27485 27489
imp 27480 27490
* 1261 1261
s 27492
+ 27493 1
= 27494 17
imp 27495 89
all 27496
imp 27497 89
= 27494 5
imp 27499 89
all 27500
imp 27501 89
imp 123 27502
imp 27498 27503
all 27504
s 6612
spec 140 27506 2711
spec 27505 6577 27507
spec 27491 6612 27508
* 27315 27315
+ 27510 1
= 27511 6583
imp 27512 89
all 27513
imp 27514 89
= 27460 27510
imp 27516 89
all 27517
imp 27518 89
* 27330 27330
= 27476 27520
imp 27521 89
all 27522
imp 27523 89
+ 27520 1
= 27525 5
imp 27526 89
all 27527
imp 27528 89
imp 27529 27489
imp 27524 27530
* 848 848
spec 27505 27532 27507
spec 27531 6577 27533
spec 384 717 2711
mp 27519 27534 27535
= 27316 142
imp 27537 89
all 27538
imp 27539 89
= 27331 717
imp 27541 89
all 27542
imp 27543 89
= 27331 5
imp 27545 89
all 27546
imp 27547 89
= 27525 718
imp 27549 89
all 27550
imp 27551 89
imp 27548 27552
imp 27544 27553
s 1261
+ 27555 1
= 27556 998
imp 27557 89
all 27558
imp 27559 89
* 27555 17
+ 27561 1
= 27562 2126
imp 27563 89
all 27564
imp 27565 89
imp 123 27566
imp 27560 27567
all 27568
s 1383
+ 27570 1
= 27571 127
imp 27572 89
all 27573
imp 27574 89
* 27570 17
+ 27576 1
= 27577 163
imp 27578 89
all 27579
imp 27580 89
imp 123 27581
imp 27575 27582
all 27583
all 27584
spec 172 848 2711
spec 27585 127 27586
spec 27569 848 27587
spec 27554 127 27588
+ 998 51
+ 27590 1
= 27591 142
imp 27592 89
all 27593
imp 27594 89
= 27316 27590
imp 27596 89
all 27597
imp 27598 89
+ 1265 51
= 27331 27600
imp 27601 89
all 27602
imp 27603 89
+ 27600 1
= 27605 5
imp 27606 89
all 27607
imp 27608 89
imp 27609 27548
imp 27604 27610
= 27556 17
imp 27612 89
all 27613
imp 27614 89
= 27556 5
imp 27616 89
all 27617
imp 27618 89
imp 123 27619
imp 27615 27620
all 27621
+ 717 51
spec 140 848 2711
spec 27622 27623 27624
spec 27611 127 27625
= 848 27623
= 27315 1
imp 27628 27548
spec 125 848 2711
spec 27629 27623 27630
+ 51 717
= 1 27590
spec 7616 51 7617
refl 27623
law 27635
subst 27633 27623 27632 27634 27636
= 27590 1
+ 717 0
s 27639
s 1764
= 27641 208
add0 717
law 27643
refl 27640
law 27645
subst 27642 27639 717 27644 27646
addS 717 0
law 27648
subst 27638 27640 848 27647 27649
subst 27633 27623 848 27650 27636
subst 27628 27623 27632 27634 27651
subst 27628 27632 27623 27637 27652
mp 27627 27631 27653
mp 27599 27626 27654
+ 1256 1
= 27656 142
imp 27657 89
all 27658
imp 27659 89
= 27591 1256
imp 27661 89
all 27662
imp 27663 89
= 27605 25290
imp 27665 89
all 27666
imp 27667 89
+ 25290 1
= 27669 5
imp 27670 89
all 27671
imp 27672 89
imp 27673 27609
imp 27668 27674
+ 1261 51
+ 27676 1
= 27677 17
imp 27678 89
all 27679
imp 27680 89
= 27677 5
imp 27682 89
all 27683
imp 27684 89
imp 123 27685
imp 27681 27686
all 27687
spec 140 27623 2711
spec 27688 1259 27689
spec 27675 127 27690
= 27605 24107
imp 27692 89
all 27693
imp 27694 89
imp 254 27695
imp 21556 27696
+ 25315 1
= 27698 8157
imp 27699 89
all 27700
imp 27701 89
imp 123 27702
imp 24788 27703
all 27704
= 23133 127
imp 27706 89
all 27707
imp 27708 89
= 25481 150
imp 27710 89
all 27711
imp 27712 89
imp 123 27713
imp 27709 27714
all 27715
all 27716
spec 159 717 2711
spec 27717 717 27718
spec 27705 51 27719
spec 27697 5 27720
mp 21545 27721 24390
mp 250 27722 9953
mp 27664 27691 27723
= 1259 127
= 1256 1
imp 27726 27673
spec 125 1259 2711
spec 27727 127 27728
subst 9494 127 1259 2711 9496
mp 27725 27729 27730
mp 27660 27724 27731
mp 27595 27655 27732
mp 27540 27589 27733
mp 27540 27734 27733
mp 27515 27536 27735
mp 27473 27509 27736
= 10009 6619
imp 27738 89
all 27739
imp 27740 89
= 8807 1676
imp 27742 89
all 27743
imp 27744 89
= 27481 17586
imp 27746 89
all 27747
imp 27748 89
+ 17586 1
= 27750 5
imp 27751 89
all 27752
imp 27753 89
imp 27754 27485
imp 27749 27755
+ 6619 1
= 27757 17
imp 27758 89
all 27759
imp 27760 89
= 27757 5
imp 27762 89
all 27763
imp 27764 89
imp 123 27765
imp 27761 27766
all 27767
spec 140 6577 2711
spec 27768 1241 27769
spec 27756 6612 27770
= 8807 1148
imp 27772 89
all 27773
imp 27774 89
= 27481 4405
imp 27776 89
all 27777
imp 27778 89
= 4418 5
imp 27780 89
all 27781
imp 27782 89
imp 27783 27485
imp 27779 27784
spec 27768 1136 27769
spec 27785 1241 27786
= 6577 1136
= 6583 1
imp 27789 27485
spec 125 6577 2711
spec 27790 1136 27791
= 1 1148
subst 27793 1136 6577 17225 17224
mp 27788 27792 27794
mp 27775 27787 27795
= 10009 1676
imp 27797 89
all 27798
imp 27799 89
= 4418 17586
imp 27801 89
all 27802
imp 27803 89
imp 27754 27783
imp 27804 27805
= 1410 17
imp 27807 89
all 27808
imp 27809 89
= 1410 5
imp 27811 89
all 27812
imp 27813 89
imp 123 27814
imp 27810 27815
all 27816
spec 140 1136 2711
spec 27817 1241 27818
spec 27806 1241 27819
mp 1680 27820 2711
= 1241 1241
= 1676 1
imp 27823 27754
spec 125 1241 2711
spec 27824 1241 27825
refl 1241
law 27827
mp 27822 27826 27828
mp 27800 27821 27829
mp 1680 27796 27830
mp 27745 27771 27831
= 1670 6619
imp 27833 89
all 27834
imp 27835 89
= 10009 1669
imp 27837 89
all 27838
imp 27839 89
= 27750 1263
imp 27841 89
all 27842
imp 27843 89
= 1264 5
imp 27845 89
all 27846
imp 27847 89
imp 27848 27754
imp 27844 27849
= 1561 17
imp 27851 89
all 27852
imp 27853 89
= 1561 5
imp 27855 89
all 27856
imp 27857 89
imp 123 27858
imp 27854 27859
all 27860
spec 140 1241 2711
spec 27861 1232 27862
spec 27850 6612 27863
= 128 717
imp 27865 89
all 27866
imp 27867 89
+ 1675 1
= 27869 1423
imp 27870 89
all 27871
imp 27872 89
+ 2598 1
= 27874 1262
imp 27875 89
all 27876
imp 27877 89
* 1262 5
= 27750 27879
imp 27880 89
all 27881
imp 27882 89
imp 9724 27883
imp 27878 27884
+ 1411 1
= 27886 1384
imp 27887 89
all 27888
imp 27889 89
* 1411 17
+ 27891 1
* 1384 5
= 27892 27893
imp 27894 89
all 27895
imp 27896 89
imp 123 27897
imp 27890 27898
all 27899
+ 2373 1
= 27901 127
imp 27902 89
all 27903
imp 27904 89
* 2373 17
+ 27906 1
= 27907 163
imp 27908 89
all 27909
imp 27910 89
imp 123 27911
imp 27905 27912
all 27913
all 27914
spec 172 1240 2711
spec 27915 1231 27916
spec 27900 17 27917
spec 27885 142 27918
= 27874 1279
imp 27920 89
all 27921
imp 27922 89
imp 9724 27923
imp 24788 27924
+ 1456 1
= 27926 1463
imp 27927 89
all 27928
imp 27929 89
imp 123 27930
imp 24894 27931
all 27932
+ 3053 1
= 27934 163
imp 27935 89
all 27936
imp 27937 89
imp 123 27938
imp 25492 27939
all 27940
all 27941
spec 172 998 2711
spec 27942 998 27943
spec 27933 17 27944
spec 27925 142 27945
mp 21556 27946 24825
= 9710 717
imp 27948 89
all 27949
imp 27950 89
= 143 9484
imp 27952 89
all 27953
imp 27954 89
imp 9764 9724
imp 27955 27956
= 7602 17
imp 27958 89
all 27959
imp 27960 89
= 7602 5
imp 27962 89
all 27963
imp 27964 89
imp 123 27965
imp 27961 27966
all 27967
spec 140 17 2711
spec 27968 9492 27969
spec 27957 142 27970
= 17 9492
= 127 1
imp 27973 9724
spec 125 17 2711
spec 27974 9492 27975
mp 27972 27976 9598
mp 9709 27971 27977
= 174 717
imp 27979 89
all 27980
imp 27981 89
= 9756 148
imp 27983 89
all 27984
imp 27985 89
= 149 5
imp 27987 89
all 27988
imp 27989 89
imp 27990 9764
imp 27986 27991
+ 27639 1
= 27993 17
imp 27994 89
all 27995
imp 27996 89
= 27993 5
imp 27998 89
all 27999
imp 28000 89
imp 123 28001
imp 27997 28002
all 28003
spec 140 9492 2711
spec 28004 25 28005
spec 27992 142 28006
= 9756 9789
imp 28008 89
all 28009
imp 28010 89
imp 112 28011
imp 9788 28012
= 9801 1259
imp 28014 89
all 28015
imp 28016 89
imp 123 28017
imp 21541 28018
all 28019
= 2876 127
imp 28021 89
all 28022
imp 28023 89
= 27656 150
imp 28025 89
all 28026
imp 28027 89
imp 123 28028
imp 28024 28029
all 28030
all 28031
spec 159 17 2711
spec 28032 17 28033
spec 28020 0 28034
spec 28013 1 28035
spec 107 17 2711
mp 9778 28036 28037
mp 112 28038 9816
mp 9782 28007 28039
= 150 1
imp 28041 27990
spec 125 25 2711
spec 28042 142 28043
subst 2799 142 25 2711 2801
mp 1227 28044 28045
mp 27982 28040 28046
mp 27951 27978 28047
mp 27868 27947 28048
mp 27873 27919 28049
mp 27868 28050 28048
mp 27840 27864 28051
= 1670 1669
imp 28053 89
all 28054
imp 28055 89
= 1264 1263
imp 28057 89
all 28058
imp 28059 89
imp 27848 27848
imp 28060 28061
= 1695 17
imp 28063 89
all 28064
imp 28065 89
= 1695 5
imp 28067 89
all 28068
imp 28069 89
imp 123 28070
imp 28066 28071
all 28072
spec 140 1232 2711
spec 28073 1232 28074
spec 28062 6612 28075
= 1232 1232
= 1669 1
imp 28078 27848
spec 125 1232 2711
spec 28079 1232 28080
refl 1232
law 28082
mp 28077 28081 28083
mp 28056 28076 28084
= 1410 6619
imp 28086 89
all 28087
imp 28088 89
= 2017 5
imp 28090 89
all 28091
imp 28092 89
imp 28093 27848
imp 1271 28094
spec 28073 4405 28074
spec 28095 6612 28096
mp 1674 28097 2711
= 4405 6612
= 1409 1
imp 28100 28093
spec 125 4405 2711
spec 28101 6612 28102
= 1409 3638
spec 56 717 2711
refl 4405
law 28106
subst 28104 4404 717 28105 28107
mp 28099 28103 28108
mp 28089 28098 28109
mp 27836 28085 28110
mp 27836 28052 28111
mp 27741 27832 28112
mp 27469 27737 28113
mp 27464 27465 28114
intro 28115
intro 28116
intro 28117
intro 28118
intro 28119
gen 28120
gen 28121
gen 28122
gen 28123
gen 28124
gen 28125
gen 28126
mp 1694 27458 28127
intro 28128
+ 24074 1
= 28130 24422
imp 28131 89
all 28132
imp 28133 89
= 9578 1648
+ 23869 142
= 1257 28136
+ 24084 1
= 28138 24430
imp 28139 89
all 28140
imp 28141 89
imp 28142 15744
imp 23873 28143
imp 28137 28144
imp 4624 28145
imp 4623 28146
+ 23878 717
= 1766 28148
+ 24096 1
= 28150 24443
imp 28151 89
all 28152
imp 28153 89
imp 28154 15781
imp 23882 28155
imp 28149 28156
imp 99 28157
imp 1982 28158
all 28159
+ 23888 998
= 9578 28161
+ 24110 1
= 28163 24456
imp 28164 89
all 28165
imp 28166 89
imp 28167 15823
imp 23892 28168
imp 28162 28169
imp 99 28170
imp 4764 28171
all 28172
all 28173
+ 23899 127
= 9578 28175
+ 24124 1
= 28177 24472
imp 28178 89
all 28179
imp 28180 89
imp 28181 2069
imp 23903 28182
imp 28176 28183
imp 99 28184
imp 1104 28185
all 28186
all 28187
all 28188
+ 23911 127
= 9578 28190
+ 24141 1
= 28192 18535
imp 28193 89
all 28194
imp 28195 89
imp 28196 15887
imp 1494 28197
imp 28191 28198
imp 99 28199
imp 1104 28200
all 28201
all 28202
all 28203
all 28204
spec 18564 1647 18582
spec 28205 1650 28206
spec 28189 127 28207
spec 28174 17 28208
spec 28160 5 28209
spec 28147 1 28210
mp 1104 28211 2711
mp 99 28212 2711
= 9572 28136
subst 28214 1645 0 8797 2711
subst 18591 1647 1647 23943 28215
mp 28135 28213 28216
mp 23867 28217 23953
= 28138 25768
imp 28219 89
all 28220
imp 28221 89
imp 18779 28222
imp 25389 28223
imp 18790 25787
imp 25400 28225
all 28226
imp 18802 25799
imp 25412 28228
all 28229
all 28230
imp 18815 25812
imp 24568 28232
all 28233
all 28234
all 28235
imp 1329 25821
imp 1322 28237
all 28238
all 28239
all 28240
all 28241
spec 1643 51 2711
spec 28242 1261 28243
spec 28236 1265 28244
spec 28231 998 28245
spec 28227 717 28246
spec 28224 142 28247
mp 1389 28248 25521
mp 1416 28249 18864
mp 28134 28218 28250
intro 28251
intro 28252
intro 28253
intro 28254
intro 28255
intro 28256
gen 28257
gen 28258
gen 28259
gen 28260
gen 28261
gen 28262
gen 28263
gen 28264
gen 28265
mp 1668 28129 28266
intro 28267
+ 1232 1241
+ 28269 26146
+ 28270 1
= 28271 1632
imp 28272 89
all 28273
imp 28274 89
= 1630 28270
imp 28276 89
all 28277
imp 28278 89
+ 1669 1676
+ 28280 26605
= 26104 28281
imp 28282 89
all 28283
imp 28284 89
+ 28281 1
= 28286 5
imp 28287 89
all 28288
imp 28289 89
imp 28290 26108
imp 28285 28291
* 1261 1650
* 28293 1650
+ 28294 1
= 28295 17
imp 28296 89
all 28297
imp 28298 89
= 28295 5
imp 28300 89
all 28301
imp 28302 89
imp 123 28303
imp 28299 28304
all 28305
+ 1235 1145
+ 28307 26133
spec 140 1632 2711
spec 28306 28308 28309
spec 28292 26090 28310
= 1632 28308
imp 26940 26108
spec 125 1632 2711
spec 28313 28308 28314
= 1 28270
= 28270 1
= 28270 27197
= 28269 1
+ 6648 17114
spec 27114 17114 27115
+ 6648 1145
+ 6655 1241
= 28323 26320
refl 28322
law 28325
subst 28324 1145 17114 27214 28326
+ 1 1241
= 28269 28328
refl 28307
law 28330
subst 28329 1235 6648 27203 28331
subst 28319 28322 28320 28327 28332
subst 28319 28320 26298 28321 28333
refl 28308
law 28335
subst 28318 28307 26298 28334 28336
subst 28317 26338 26300 27196 28337
subst 28317 26300 26180 27141 28338
subst 28316 28308 26180 28339 28336
subst 26940 26180 28308 28340 27100
mp 28312 28315 28341
mp 28279 28311 28342
+ 28308 1
= 28344 1632
imp 28345 89
all 28346
imp 28347 89
= 28271 28308
imp 28349 89
all 28350
imp 28351 89
= 28286 28270
imp 28353 89
all 28354
imp 28355 89
= 28271 5
imp 28357 89
all 28358
imp 28359 89
imp 28360 28290
imp 28356 28361
+ 1263 17586
* 1261 1231
* 266 28364
+ 28363 28365
+ 28366 1
= 28367 17
imp 28368 89
all 28369
imp 28370 89
= 28367 5
imp 28372 89
all 28373
imp 28374 89
imp 123 28375
imp 28371 28376
all 28377
+ 2099 16524
+ 28379 26161
spec 140 28308 2711
spec 28378 28380 28381
spec 28362 26090 28382
= 26651 26133
imp 28384 89
all 28385
imp 28386 89
+ 28269 1
= 28388 28307
imp 28389 89
all 28390
imp 28391 89
+ 28280 1
= 28393 28269
imp 28394 89
all 28395
imp 28396 89
+ 26605 1
= 28398 5
imp 28399 89
all 28400
imp 28401 89
+ 28269 5
= 28286 28403
imp 28404 89
all 28405
imp 28406 89
imp 28402 28407
imp 28397 28408
+ 28363 1
= 28410 28280
imp 28411 89
all 28412
imp 28413 89
+ 28363 17
+ 28415 1
+ 28280 5
= 28416 28417
imp 28418 89
all 28419
imp 28420 89
imp 123 28421
imp 28414 28422
all 28423
+ 1385 1412
+ 28425 1
= 28426 127
imp 28427 89
all 28428
imp 28429 89
+ 28425 17
+ 28431 1
= 28432 150
imp 28433 89
all 28434
imp 28435 89
imp 123 28436
imp 28430 28437
all 28438
all 28439
spec 159 28307 2711
spec 28440 28379 28441
spec 28424 26133 28442
spec 28409 26161 28443
= 1670 1232
imp 28445 89
all 28446
imp 28447 89
+ 1232 5
= 28393 28449
imp 28450 89
all 28451
imp 28452 89
imp 26919 28453
imp 28448 28454
= 1264 1669
imp 28456 89
all 28457
imp 28458 89
+ 1263 17
+ 28460 1
+ 1669 5
= 28461 28462
imp 28463 89
all 28464
imp 28465 89
imp 123 28466
imp 28459 28467
all 28468
= 1695 127
imp 28470 89
all 28471
imp 28472 89
+ 1385 17
+ 28474 1
= 28475 150
imp 28476 89
all 28477
imp 28478 89
imp 123 28479
imp 28473 28480
all 28481
all 28482
spec 159 1235 2711
spec 28483 2099 28484
spec 28469 1145 28485
spec 28455 16524 28486
mp 1239 28487 2711
mp 1246 28488 2711
mp 28392 28444 28489
+ 26604 1
= 28491 5
imp 28492 89
all 28493
imp 28494 89
= 28398 26763
imp 28496 89
all 28497
imp 28498 89
imp 28495 28499
imp 538 28500
spec 26778 1615 26792
spec 28501 6874 28502
mp 538 28503 26795
* 998 751
= 28491 28505
imp 28506 89
all 28507
imp 28508 89
imp 10013 28509
imp 28448 28510
= 26834 1935
imp 28512 89
all 28513
imp 28514 89
= 26840 26809
imp 28516 89
all 28517
imp 28518 89
imp 28515 28519
imp 28459 28520
all 28521
= 1695 21946
imp 28523 89
all 28524
imp 28525 89
= 26856 1280
imp 28527 89
all 28528
imp 28529 89
* 1383 1927
+ 28531 1
* 1261 163
= 28532 28533
imp 28534 89
all 28535
imp 28536 89
imp 28530 28537
imp 28526 28538
all 28539
all 28540
= 26874 21963
imp 28542 89
all 28543
imp 28544 89
= 25921 1464
imp 28546 89
all 28547
imp 28548 89
= 26884 26841
imp 28550 89
all 28551
imp 28552 89
imp 28549 28553
imp 28545 28554
all 28555
all 28556
all 28557
* 2399 142
+ 28559 1
= 28560 1235
imp 28561 89
all 28562
imp 28563 89
= 24223 1145
imp 28565 89
all 28566
imp 28567 89
* 1973 161
+ 28569 1
= 28570 1615
imp 28571 89
all 28572
imp 28573 89
imp 28568 28574
imp 28564 28575
all 28576
all 28577
all 28578
all 28579
spec 1626 717 2711
spec 28580 142 28581
spec 28558 127 28582
spec 28541 17 28583
spec 28522 5 28584
spec 28511 1 28585
mp 1239 28586 2711
mp 1246 28587 2711
mp 1619 28504 28588
mp 28387 28490 28589
mp 28352 28383 28590
= 28380 26090
= 28308 1
imp 28593 28360
spec 125 28380 2711
spec 28594 26090 28595
= 1 1632
subst 28597 26090 26173 26585 26582
= 28308 26410
= 28307 1
+ 9007 17112
spec 26233 17112 26234
+ 9007 16524
= 28322 26231
refl 28603
law 28605
subst 28604 16524 17112 17215 28606
+ 1 1145
= 28307 28608
refl 28379
law 28610
subst 28609 2099 9007 17375 28611
subst 28600 28603 28601 28607 28612
subst 28600 28601 26295 28602 28613
refl 28380
law 28615
subst 28599 28379 26295 28614 28616
subst 28593 26337 26297 26409 28617
subst 28593 26297 26173 26336 28618
subst 28593 26173 26090 28598 28619
mp 28592 28596 28620
mp 28348 28591 28621
mp 28275 28343 28622
intro 28623
intro 28624
gen 28625
gen 28626
gen 28627
gen 28628
gen 28629
gen 28630
mp 1644 28268 28631
intro 28632
* 1613 1613
+ 28634 1
* 1615 1615
= 28635 28636
imp 28637 89
all 28638
imp 28639 89
* 26604 26604
+ 28641 1
= 28642 377
imp 28643 89
all 28644
imp 28645 89
imp 28646 28495
spec 1611 1615 2711
spec 28647 6874 28648
+ 17506 1
= 28650 28636
imp 28651 89
all 28652
imp 28653 89
= 28635 17506
imp 28655 89
all 28656
imp 28657 89
= 28642 17568
imp 28659 89
all 28660
imp 28661 89
+ 17568 1
= 28663 5
imp 28664 89
all 28665
imp 28666 89
= 28642 5
imp 28668 89
all 28669
imp 28670 89
imp 28667 28671
imp 28662 28672
* 6874 6874
* 28364 28364
+ 28675 1
= 28676 17
imp 28677 89
all 28678
imp 28679 89
= 28676 5
imp 28681 89
all 28682
imp 28683 89
imp 123 28684
imp 28680 28685
all 28686
spec 140 28636 2711
spec 28687 17493 28688
spec 28673 28674 28689
= 28636 17493
= 28634 1
imp 28692 28671
spec 125 28636 2711
spec 28693 17493 28694
= 1 17506
= 17506 1
* 6655 26189
= 28698 1
* 17 17773
* 17 28700
* 142 28701
= 28702 1
* 142 28700
* 17 28704
= 28705 70
= 28704 1
* 2104 17688
spec 6857 17688 6863
* 161 17773
* 1 17773
= 28710 28711
refl 17997
law 28713
subst 28712 163 2104 6869 28714
= 1 28710
spec 6875 17688 6876
subst 28716 17997 17992 28717 28714
subst 28707 17997 28708 28715 28718
subst 28707 28708 17690 28709 28719
refl 18302
law 28721
subst 28706 17992 17690 28720 28722
* 2104 17991
spec 6857 17991 6863
* 161 28700
* 1 28700
= 28726 28727
refl 18310
law 28729
subst 28728 163 2104 6869 28730
= 1 28726
spec 6875 17991 6876
subst 28732 18310 18299 28733 28730
subst 28703 18310 28724 28731 28734
subst 28703 28724 18302 28725 28735
subst 28703 18302 17691 28723 28736
* 6654 26189
* 142 28738
= 28739 753
= 28738 1
* 17 6619
* 17 28742
* 142 28743
= 28744 1
* 142 28742
* 17 28746
= 28747 70
= 28746 1
* 2104 6612
spec 6857 6612 6863
* 161 6619
* 1 6619
= 28752 28753
refl 18343
law 28755
subst 28754 163 2104 6869 28756
= 1 28752
spec 6875 6612 6876
subst 28758 18343 18336 28759 28756
subst 28749 18343 28750 28757 28760
subst 28749 28750 17991 28751 28761
refl 18337
law 28763
subst 28748 18336 17991 28762 28764
* 2104 18330
spec 6857 18330 6863
* 161 28742
* 1 28742
= 28768 28769
refl 18360
law 28771
subst 28770 163 2104 6869 28772
= 1 28768
spec 6875 18330 6876
subst 28774 18360 18332 28775 28772
subst 28745 18360 28766 28773 28776
subst 28745 28766 18337 28767 28777
subst 28745 18337 18298 28765 28778
* 998 26189
* 142 28780
= 28781 753
= 28780 1
* 998 6895
* 17 28784
= 28785 70
= 28784 1
* 6893 717
spec 6898 717 6899
* 1240 998
= 28790 3638
refl 18387
law 28792
subst 28791 718 6893 6904 28793
= 1 28790
spec 6911 717 6912
subst 28795 18387 18380 28796 28793
subst 28787 18387 28788 28794 28797
subst 28787 28788 18330 28789 28798
refl 18381
law 28800
subst 28786 18380 18330 28799 28801
spec 6898 6893 6899
* 1240 6895
* 1 6895
= 28804 28805
refl 18403
law 28807
subst 28806 718 6893 6904 28808
= 1 28804
spec 6911 6893 6912
subst 28810 18403 18374 28811 28808
subst 28783 18403 21472 28809 28812
subst 28783 21472 18381 28803 28813
subst 28783 18381 18331 28802 28814
refl 18375
law 28816
subst 28782 18374 18331 28815 28817
spec 6732 17114 6733
subst 28741 18375 18332 28818 28819
subst 28741 18332 18298 28779 28820
refl 18325
law 28822
subst 28740 18324 18298 28821 28823
spec 6742 17114 6743
subst 28699 18325 18299 28824 28825
subst 28699 18299 17691 28737 28826
* 6655 1241
= 28828 6740
refl 18427
law 28830
subst 28829 1145 17114 27214 28831
* 1 1241
= 17506 28833
refl 17493
law 28835
subst 28834 1235 6648 27203 28836
subst 28697 18427 18294 28832 28837
subst 28697 18294 17691 28827 28838
subst 28696 17493 17691 28839 28836
* 6943 6943
= 28841 1
* 6654 6943
* 17 28843
= 28844 70
= 28843 1
* 998 6943
* 142 28847
= 28848 753
= 28847 1
* 998 6654
* 17 28851
= 28852 70
= 28851 1
* 6647 717
spec 6732 717 6733
* 1231 998
= 28857 3638
refl 7060
law 28859
subst 28858 1234 6647 6753 28860
= 1 28857
spec 6766 717 6767
subst 28862 7060 7051 28863 28860
subst 28854 7060 28855 28861 28864
subst 28854 28855 17688 28856 28865
refl 18015
law 28867
subst 28853 7051 17688 28866 28868
* 6893 6647
spec 6898 6647 6899
* 1240 6654
= 28872 6677
refl 18023
law 28874
subst 28873 718 6893 6904 28875
= 1 28872
spec 6911 6647 6912
subst 28877 18023 18010 28878 28875
subst 28850 18023 28870 28876 28879
subst 28850 28870 18015 28871 28880
subst 28850 18015 17991 28869 28881
refl 18011
law 28883
subst 28849 18010 17991 28882 28884
spec 6732 6941 6733
subst 28846 18011 17992 28885 28886
subst 28846 17992 17690 28720 28887
refl 17986
law 28889
subst 28845 17985 17690 28888 28890
* 17 6730
= 18054 28892
spec 6861 6647 6862
spec 28893 6941 28894
subst 28842 17986 17691 28891 28895
* 6941 1615
* 6943 1613
= 28898 18054
refl 28897
law 28900
subst 28899 1615 6941 27183 28901
= 28634 27187
refl 28636
law 28904
subst 28903 1615 6941 27183 28905
subst 28692 28897 17906 28902 28906
subst 28692 17906 17691 28896 28907
subst 28692 17691 17493 28840 28908
mp 28691 28695 28909
mp 28658 28690 28910
+ 17493 1
= 28912 28636
imp 28913 89
all 28914
imp 28915 89
= 28650 17493
imp 28917 89
all 28918
imp 28919 89
= 28663 17506
imp 28921 89
all 28922
imp 28923 89
= 28650 5
imp 28925 89
all 28926
imp 28927 89
imp 28928 28667
imp 28924 28929
+ 19196 1
= 28931 17
imp 28932 89
all 28933
imp 28934 89
= 28931 5
imp 28936 89
all 28937
imp 28938 89
imp 123 28939
imp 28935 28940
all 28941
spec 140 17493 2711
spec 28942 17535 28943
spec 28930 28674 28944
= 28663 17616
imp 28946 89
all 28947
imp 28948 89
imp 26919 28949
imp 28448 28950
+ 17648 1
= 28952 17627
imp 28953 89
all 28954
imp 28955 89
imp 123 28956
imp 28459 28957
all 28958
* 1385 17
+ 28960 1
= 28961 163
imp 28962 89
all 28963
imp 28964 89
imp 123 28965
imp 28473 28966
all 28967
all 28968
spec 172 1235 2711
spec 28969 2099 28970
spec 28959 1145 28971
spec 28951 16524 28972
mp 1239 28973 2711
mp 1246 28974 2711
mp 28920 28945 28975
= 17535 28674
imp 18292 28928
spec 125 17535 2711
spec 28978 28674 28979
= 1 28636
= 28636 1
* 9043 6874
= 28897 17971
refl 28983
law 28985
subst 28984 6874 9043 26380 28986
= 28636 26384
refl 28674
law 28989
subst 28988 6874 9043 26380 28990
subst 28982 28983 17903 28987 28991
subst 28982 17903 17675 18044 28992
subst 28981 28674 17675 28993 28990
subst 18292 17675 28674 28994 18437
mp 28977 28980 28995
mp 28916 28976 28996
mp 28654 28911 28997
mp 28640 28649 28998
intro 28999
intro 29000
gen 29001
gen 29002
gen 29003
gen 29004
gen 29005
gen 29006
mp 1627 28633 29007
intro 29008
spec 375 1 2711
spec 374 5 29010
= 379 377
imp 29012 89
all 29013
imp 29014 89
spec 196 1089 2711
= 379 478
imp 29017 89
all 29018
imp 29019 89
s 478
+ 29021 1
= 29022 6577
imp 29023 89
all 29024
imp 29025 89
= 8955 5
imp 29027 89
all 29028
imp 29029 89
= 29022 5
imp 29031 89
all 29032
imp 29033 89
imp 29030 29034
imp 29026 29035
s 6577
+ 29037 1
= 29038 17
imp 29039 89
all 29040
imp 29041 89
= 29038 5
imp 29043 89
all 29044
imp 29045 89
imp 123 29046
imp 29042 29047
all 29048
s 1089
spec 140 29050 2711
spec 29049 377 29051
spec 29036 1089 29052
+ 380 1
= 29054 478
imp 29055 89
all 29056
imp 29057 89
* 183 183
= 29022 29059
imp 29060 89
all 29061
imp 29062 89
+ 29059 1
= 29064 5
imp 29065 89
all 29066
imp 29067 89
imp 29068 29034
imp 29063 29069
* 208 208
spec 29049 29071 29051
spec 29070 377 29072
spec 384 1 2711
mp 384 29073 29074
= 184 127
imp 29076 89
all 29077
imp 29078 89
= 29064 163
imp 29080 89
all 29081
imp 29082 89
imp 201 29083
imp 29079 29084
= 488 142
imp 29086 89
all 29087
imp 29088 89
* 406 17
+ 29090 1
= 29091 751
imp 29092 89
all 29093
imp 29094 89
imp 123 29095
imp 29089 29096
all 29097
* 446 17
+ 29099 1
= 29100 163
imp 29101 89
all 29102
imp 29103 89
imp 123 29104
imp 451 29105
all 29106
all 29107
spec 172 208 2711
spec 29108 5 29109
spec 29098 208 29110
spec 29085 5 29111
mp 329 29112 2711
mp 329 29113 2711
mp 29058 29075 29114
mp 29020 29053 29115
mp 1609 29116 2711
mp 29015 29016 29117
intro 29118
mp 330 29011 29119
intro 29120
gen 29121
gen 29122
mp 1612 29009 29123
intro 29124
* 11850 0
* 11846 717
+ 29126 29127
+ 1425 29128
= 29129 1
+ 8377 1578
+ 4076 29128
= 29132 16070
= 29128 1
+ 0 1426
+ 0 29127
= 29136 2
= 29127 1
= 29127 3544
= 11846 1
+ 4076 0
add0 4076
law 29142
+ 4077 1
= 12285 29144
refl 16183
law 29146
subst 29145 356 0 11058 29147
= 11846 12751
refl 1425
law 29150
subst 29149 1262 4076 4116 29151
subst 29140 16183 29141 29148 29152
subst 29140 29141 4076 29143 29153
refl 1426
law 29155
subst 29139 1425 4076 29154 29156
subst 29138 16079 16065 16124 29157
refl 29135
law 29159
subst 29137 1426 16065 29158 29160
+ 1 29127
= 29128 29162
= 29126 1
= 29126 11059
= 11850 1
= 11850 14721
refl 1429
law 29168
subst 29167 1427 0 15992 29169
subst 29166 13056 1645 14720 29170
subst 29166 1645 0 8797 29171
refl 1430
law 29173
subst 29165 1429 0 29172 29174
subst 29164 356 0 11058 29175
refl 1578
law 29177
subst 29163 1430 0 29176 29178
subst 29134 29135 16146 29161 29179
subst 29134 16146 16065 16147 29180
refl 29131
law 29182
subst 29133 1578 16065 29181 29183
+ 1 29128
= 29129 29185
refl 1579
law 29187
subst 29186 1577 8377 16193 29188
subst 29130 29131 16069 29184 29189
subst 29130 16069 16066 16074 29190
subst 29130 16066 15707 16141 29191
+ 29129 142
= 9572 29193
* 11846 0
* 11850 717
+ 29195 29196
+ 1429 29197
= 29198 1
+ 0 1574
+ 0 29197
= 29201 2
= 29197 1
+ 0 1437
+ 0 29196
= 29205 2
= 29196 1
= 29196 3544
refl 1437
law 29209
subst 29208 1429 0 29172 29210
subst 29207 1443 0 7699 29211
refl 29204
law 29213
subst 29206 1437 0 29212 29214
+ 1 29196
= 29197 29216
= 29195 1
= 29195 11059
refl 1438
law 29220
subst 29219 1425 4076 29154 29221
subst 29218 16013 0 16015 29222
refl 1574
law 29224
subst 29217 1438 0 29223 29225
subst 29203 29204 1645 29215 29226
subst 29203 1645 0 8797 29227
refl 29200
law 29229
subst 29202 1574 0 29228 29230
+ 1 29197
= 29198 29232
refl 1575
law 29234
subst 29233 1573 0 16052 29235
subst 29199 29200 1645 29231 29236
subst 29199 1645 0 8797 29237
subst 29194 1575 0 29238 2711
subst 18591 1579 15707 29192 29239
mp 18469 18590 29240
+ 16276 17
= 13 29242
subst 29243 1584 15703 16271 2711
subst 18691 1588 0 16317 29244
mp 18467 29241 29245
imp 16330 18784
imp 25389 29247
imp 16354 18795
imp 25400 29249
all 29250
imp 16379 18807
imp 25412 29252
all 29253
all 29254
imp 16405 18820
imp 24568 29256
all 29257
all 29258
all 29259
spec 1528 1261 2711
spec 29260 1265 29261
spec 29255 998 29262
spec 29251 717 29263
spec 29248 142 29264
mp 1389 29265 25521
mp 1565 29266 16475
mp 18465 29246 29267
intro 29268
intro 29269
intro 29270
intro 29271
intro 29272
intro 29273
gen 29274
gen 29275
gen 29276
gen 29277
gen 29278
gen 29279
gen 29280
gen 29281
gen 29282
mp 1605 29125 29283
intro 29284
mp 1541 2711 10994
intro 29286
= 2518 1136
imp 29288 89
all 29289
imp 29290 89
= 8 1136
imp 29292 89
all 29293
imp 29294 89
spec 112 2714 2711
subst 29295 0 11054 11067 29296
subst 29291 0 1 9488 29297
mp 1541 2711 29298
intro 29299
mp 207 29287 29300
intro 29301
dne 29302
intro 29303
mp 1542 2711 2711
intro 29305
intro 29306
mp 1544 2711 29307
intro 29308
dne 29309
mp 1542 29304 29310
intro 29311
mp 1536 2711 2711
intro 29313
intro 29314
mp 1544 2711 29315
intro 29316
dne 29317
mp 1536 29312 29318
intro 29319
mp 1545 2711 2711
intro 29321
intro 29322
mp 1547 2711 29323
intro 29324
dne 29325
mp 1545 29320 29326
intro 29327
mp 1530 2711 2711
intro 29329
intro 29330
mp 1547 2711 29331
intro 29332
dne 29333
mp 1530 29328 29334
intro 29335
mp 1548 29336 2711
intro 29337
gen 29338
gen 29339
gen 29340
mp 1552 29285 29341
intro 29342
+ 18884 1336
+ 29344 1
= 29345 18887
imp 29346 89
all 29347
imp 29348 89
= 18886 29344
imp 29350 89
all 29351
imp 29352 89
+ 18934 16512
= 18936 29354
imp 29355 89
all 29356
imp 29357 89
+ 29354 1
= 29359 5
imp 29360 89
all 29361
imp 29362 89
imp 29363 18950
imp 29358 29364
+ 18903 16546
spec 18967 29366 18970
spec 29365 18953 29367
= 18969 29366
spec 18975 29366 18976
= 1 29344
= 29344 1
= 29344 19030
refl 29366
law 29374
subst 29373 18903 18183 19103 29375
subst 29372 19024 18985 19029 29376
subst 29372 18985 18982 19023 29377
subst 29371 29366 18982 29378 29375
subst 18974 18982 29366 29379 19113
mp 29369 29370 29380
mp 29353 29368 29381
+ 16497 1336
+ 29383 1
= 29384 18887
imp 29385 89
all 29386
imp 29387 89
= 29345 29383
imp 29389 89
all 29390
imp 29391 89
+ 16566 16512
= 29359 29393
imp 29394 89
all 29395
imp 29396 89
+ 29393 1
= 29398 5
imp 29399 89
all 29400
imp 29401 89
imp 29402 29363
imp 29397 29403
+ 18954 18907
+ 29405 1
= 29406 17
imp 29407 89
all 29408
imp 29409 89
= 29406 5
imp 29411 89
all 29412
imp 29413 89
imp 123 29414
imp 29410 29415
all 29416
+ 16527 16546
spec 140 29366 2711
spec 29417 29418 29419
spec 29404 18953 29420
+ 18884 1
= 29422 16497
imp 29423 89
all 29424
imp 29425 89
+ 18934 1
= 29427 16566
imp 29428 89
all 29429
imp 29430 89
+ 16566 5
= 29359 29432
imp 29433 89
all 29434
imp 29435 89
imp 19173 29436
imp 29431 29437
+ 18954 1
= 29439 16589
imp 29440 89
all 29441
imp 29442 89
+ 18954 17
+ 29444 1
+ 16589 5
= 29445 29446
imp 29447 89
all 29448
imp 29449 89
imp 123 29450
imp 29443 29451
all 29452
+ 19197 19196
+ 29454 1
= 29455 127
imp 29456 89
all 29457
imp 29458 89
+ 29454 17
+ 29460 1
= 29461 150
imp 29462 89
all 29463
imp 29464 89
imp 123 29465
imp 29459 29466
all 29467
all 29468
spec 159 18903 2711
spec 29469 16527 29470
spec 29453 16546 29471
spec 29438 16546 29472
= 4418 1232
imp 29474 89
all 29475
imp 29476 89
+ 17619 17506
+ 29478 1
+ 16564 17616
= 29479 29480
imp 29481 89
all 29482
imp 29483 89
imp 17615 29484
imp 29477 29485
= 1410 1669
imp 29487 89
all 29488
imp 29489 89
+ 17632 17631
+ 29491 1
+ 17628 17627
= 29492 29493
imp 29494 89
all 29495
imp 29496 89
imp 123 29497
imp 29490 29498
all 29499
= 2017 127
imp 29501 89
all 29502
imp 29503 89
* 1267 5
+ 29505 820
+ 29506 1
* 1267 17
+ 29508 163
= 29507 29509
imp 29510 89
all 29511
imp 29512 89
imp 123 29513
imp 29504 29514
all 29515
all 29516
spec 1317 1136 2711
spec 29517 2099 29518
spec 29500 16524 29519
spec 29486 2714 29520
mp 1322 29521 2711
mp 1517 29522 2711
mp 29426 29473 29523
mp 19159 29524 19236
mp 29392 29421 29525
= 29418 18953
= 29383 1
imp 29528 29402
spec 125 29418 2711
spec 29529 18953 29530
= 29383 19030
refl 29418
law 29533
subst 29532 16527 16628 17479 29534
subst 29528 19357 19320 19362 29535
subst 29528 19320 17681 19356 29536
subst 29528 17681 18953 19319 29537
mp 29527 29531 29538
mp 29388 29526 29539
mp 29349 29382 29540
mp 18891 18923 29541
intro 29542
intro 29543
gen 29544
gen 29545
gen 29546
gen 29547
gen 29548
mp 1529 29343 29549
intro 29550
= 717 1256
= 128 998
imp 29553 89
all 29554
imp 29555 89
= 143 1265
imp 29557 89
all 29558
imp 29559 89
* 2240 998
= 2017 29561
imp 29562 89
all 29563
imp 29564 89
= 1162 1464
imp 29566 89
all 29567
imp 29568 89
imp 29565 29569
imp 24536 29570
imp 29560 29571
* 2385 1265
= 1382 29573
imp 29574 89
all 29575
imp 29576 89
= 1325 15732
imp 29578 89
all 29579
imp 29580 89
imp 29577 29581
imp 24199 29582
imp 24235 29583
all 29584
* 6356 127
= 4662 29586
imp 29587 89
all 29588
imp 29589 89
imp 29590 18790
imp 136 29591
imp 24555 29592
all 29593
all 29594
imp 19552 18802
imp 136 29596
imp 1230 29597
all 29598
all 29599
all 29600
spec 24581 1265 24582
spec 29601 717 29602
spec 29595 142 29603
spec 29585 17 29604
spec 29572 5 29605
= 9873 998
imp 29607 89
all 29608
imp 29609 89
= 128 1257
imp 29611 89
all 29612
imp 29613 89
= 143 1766
imp 29615 89
all 29616
imp 29617 89
= 1828 5
imp 29619 89
all 29620
imp 29621 89
imp 29622 9724
imp 29618 29623
spec 27968 9578 27969
spec 29624 717 29625
= 17 9578
spec 27974 9578 27975
= 1 1257
refl 9578
law 29630
subst 29629 9578 17 9599 29631
mp 29627 29628 29632
mp 29614 29626 29633
= 27669 998
imp 29635 89
all 29636
imp 29637 89
= 9873 25290
imp 29639 89
all 29640
imp 29641 89
= 1828 2046
imp 29643 89
all 29644
imp 29645 89
+ 2046 1
= 29647 5
imp 29648 89
all 29649
imp 29650 89
imp 29651 29622
imp 29646 29652
= 23001 17
imp 29654 89
all 29655
imp 29656 89
= 23001 5
imp 29658 89
all 29659
imp 29660 89
imp 123 29661
imp 29657 29662
all 29663
spec 140 9578 2711
spec 29664 1256 29665
spec 29653 717 29666
= 1828 8157
imp 29668 89
all 29669
imp 29670 89
imp 9724 29671
imp 24362 29672
spec 24660 17 24661
spec 29673 17 29674
mp 24647 29675 24664
mp 9778 29676 28037
mp 29642 29667 29677
= 1256 717
= 25290 1
imp 29680 29651
spec 125 1256 2711
spec 29681 717 29682
subst 2776 717 1256 2711 2778
mp 29679 29683 29684
mp 29638 29678 29685
mp 29610 29634 29686
mp 29556 29606 29687
= 142 5
spec 24615 5 24616
subst 523 5 142 2711 9500
mp 29689 29690 29691
mp 27961 29688 29692
mp 1500 29693 2711
intro 29694
= 21552 1650
= 998 21552
imp 1553 29697
imp 29696 29698
= 2902 24107
= 1265 2902
imp 309 29701
imp 29700 29702
all 29703
= 23133 18
= 17 23133
imp 309 29706
imp 29705 29707
all 29708
all 29709
spec 1208 998 2711
spec 29710 717 29711
spec 29704 127 29712
spec 29699 17 29713
mp 1493 29714 2711
mp 925 29715 2711
mp 29552 29695 29716
intro 29717
mp 925 29718 25896
intro 29719
mp 1278 2711 29720
mp 1286 29721 23985
intro 29722
mp 1289 23980 29723
intro 29724
intro 29725
mp 23976 29726 23996
intro 29727
mp 206 29728 24001
intro 29729
mp 23979 29730 24023
intro 29731
intro 29732
intro 29733
intro 29734
intro 29735
gen 29736
gen 29737
gen 29738
gen 29739
gen 29740
gen 29741
gen 29742
gen 29743
mp 1513 29551 29744
intro 29745
+ 29196 29195
+ 2309 29747
= 29748 1
+ 0 1439
+ 0 29747
= 29751 2
= 29747 1
+ 0 1438
+ 0 29195
= 29755 2
refl 29754
law 29757
subst 29756 1438 0 29223 29758
+ 1 29195
= 29747 29760
refl 1439
law 29762
subst 29761 1437 0 29212 29763
subst 29753 29754 1645 29759 29764
subst 29753 1645 0 8797 29765
refl 29750
law 29767
subst 29752 1439 0 29766 29768
+ 1 29747
= 29748 29770
refl 1440
law 29772
subst 29771 1436 0 18681 29773
subst 29749 29750 1645 29769 29774
subst 29749 1645 0 8797 29775
+ 29748 142
= 9572 29777
+ 29127 29126
+ 2311 29779
= 29780 1
+ 8377 1431
+ 4076 29779
= 29783 16070
= 29779 1
+ 16065 1430
+ 18603 29126
= 29787 18605
refl 29786
law 29789
subst 29788 1430 0 29176 29790
+ 1 29126
= 29779 29792
refl 1431
law 29794
subst 29793 1426 16065 29158 29795
subst 29785 29786 18599 29791 29796
subst 29785 18599 16065 18601 29797
refl 29782
law 29799
subst 29784 1431 16065 29798 29800
+ 1 29779
= 29780 29802
refl 1432
law 29804
subst 29803 1424 8377 18636 29805
subst 29781 29782 16069 29801 29806
subst 29781 16069 16066 16074 29807
subst 29781 16066 15707 16141 29808
subst 29778 1432 15707 29809 2711
subst 15973 1440 0 29776 29810
mp 15709 15972 29811
+ 18727 17
= 13 29813
subst 29814 1447 0 18722 2711
subst 16203 1453 15703 18772 29815
mp 15705 29812 29816
imp 18779 16342
imp 25389 29818
imp 18790 16366
imp 25400 29820
all 29821
imp 18802 16391
imp 25412 29823
all 29824
all 29825
imp 18815 16416
imp 24568 29827
all 29828
all 29829
all 29830
spec 1346 1261 2711
spec 29831 1265 29832
spec 29826 998 29833
spec 29822 717 29834
spec 29819 142 29835
mp 1389 29836 25521
mp 1416 29837 18864
mp 15702 29817 29838
intro 29839
intro 29840
intro 29841
intro 29842
intro 29843
intro 29844
gen 29845
gen 29846
gen 29847
gen 29848
gen 29849
gen 29850
gen 29851
gen 29852
gen 29853
mp 1491 29746 29854
intro 29855
mp 1354 2711 9536
intro 29857
= 2715 2099
imp 29859 89
all 29860
imp 29861 89
= 8 2099
imp 29863 89
all 29864
imp 29865 89
= 1 1361
= 1361 1
= 1361 11059
mul0 51
law 29870
refl 1361
law 29872
subst 29869 1360 0 29871 29873
subst 29868 356 0 11058 29874
subst 29867 1361 0 29875 29873
* 70 1
spec 112 29877 2711
subst 29866 0 1361 29876 29878
subst 29862 0 5 9501 29879
mp 1354 2711 29880
intro 29881
mp 310 29858 29882
intro 29883
dne 29884
intro 29885
mp 1366 2711 2711
intro 29887
intro 29888
mp 1368 2711 29889
intro 29890
dne 29891
mp 1366 29886 29892
intro 29893
mp 1355 2711 2711
intro 29895
intro 29896
mp 1368 2711 29897
intro 29898
dne 29899
mp 1355 29894 29900
intro 29901
mp 1369 2711 2711
intro 29903
intro 29904
mp 1371 2711 29905
intro 29906
dne 29907
mp 1369 29902 29908
intro 29909
mp 1371 2711 11103
intro 29911
dne 29912
mp 1349 29910 29913
intro 29914
mp 1372 29915 2711
intro 29916
gen 29917
gen 29918
gen 29919
mp 1376 29856 29920
intro 29921
+ 16497 1331
+ 29923 1
= 29924 16500
imp 29925 89
all 29926
imp 29927 89
= 16499 29923
imp 29929 89
all 29930
imp 29931 89
+ 16566 16507
= 16568 29933
imp 29934 89
all 29935
imp 29936 89
+ 29933 1
= 29938 5
imp 29939 89
all 29940
imp 29941 89
imp 29942 16583
imp 29937 29943
+ 16527 16549
spec 16602 29945 16606
spec 29944 16586 29946
= 16605 29945
spec 16611 29945 16612
= 1 29923
= 29923 1
= 29923 17100
refl 29945
law 29953
subst 29952 16527 16628 17479 29954
subst 29951 16709 16632 17099 29955
subst 29951 16632 16625 16708 29956
subst 29950 29945 16625 29957 29954
subst 16610 16625 29945 29958 17489
mp 29948 29949 29959
mp 29932 29947 29960
+ 18884 1331
+ 29962 1
= 29963 16500
imp 29964 89
all 29965
imp 29966 89
= 29924 29962
imp 29968 89
all 29969
imp 29970 89
+ 18934 16507
= 29938 29972
imp 29973 89
all 29974
imp 29975 89
+ 29972 1
= 29977 5
imp 29978 89
all 29979
imp 29980 89
imp 29981 29942
imp 29976 29982
+ 16589 16530
+ 29984 1
= 29985 17
imp 29986 89
all 29987
imp 29988 89
= 29985 5
imp 29990 89
all 29991
imp 29992 89
imp 123 29993
imp 29989 29994
all 29995
+ 18903 16549
spec 140 29945 2711
spec 29996 29997 29998
spec 29983 16586 29999
+ 16497 1
= 30001 18884
imp 30002 89
all 30003
imp 30004 89
+ 16566 1
= 30006 18934
imp 30007 89
all 30008
imp 30009 89
+ 18934 5
= 29938 30011
imp 30012 89
all 30013
imp 30014 89
imp 17559 30015
imp 30010 30016
+ 16589 1
= 30018 18954
imp 30019 89
all 30020
imp 30021 89
+ 16589 17
+ 30023 1
+ 18954 5
= 30024 30025
imp 30026 89
all 30027
imp 30028 89
imp 123 30029
imp 30022 30030
all 30031
+ 17587 17585
+ 30033 1
= 30034 127
imp 30035 89
all 30036
imp 30037 89
+ 30033 17
+ 30039 1
= 30040 150
imp 30041 89
all 30042
imp 30043 89
imp 123 30044
imp 30038 30045
all 30046
all 30047
spec 159 16527 2711
spec 30048 18903 30049
spec 30032 16549 30050
spec 30017 16549 30051
+ 17619 16565
+ 30053 1
+ 17507 17616
= 30054 30055
imp 30056 89
all 30057
imp 30058 89
imp 19221 30059
imp 29477 30060
spec 29500 2714 29519
spec 30061 16524 30062
mp 1322 30063 2711
mp 1329 30064 2711
mp 30005 30052 30065
mp 17545 30066 17665
mp 29971 30000 30067
= 29997 16586
= 29962 1
imp 30070 29981
spec 125 29997 2711
spec 30071 16586 30072
= 29962 17100
refl 29997
law 30075
subst 30074 18903 18183 19103 30076
subst 30070 18236 18184 18241 30077
subst 30070 18184 17681 18235 30078
subst 30070 17681 16586 18182 30079
mp 30069 30073 30080
mp 29967 30068 30081
mp 29928 29961 30082
mp 16504 16552 30083
intro 30084
intro 30085
gen 30086
gen 30087
gen 30088
gen 30089
gen 30090
mp 1347 29922 30091
intro 30092
+ 16505 1
= 30094 2612
imp 30095 89
all 30096
imp 30097 89
+ 16528 1
= 30099 6263
imp 30100 89
all 30101
imp 30102 89
+ 16505 59
= 30104 2612
spec 30101 59 2711
+ 2603 6679
+ 30107 69
+ 1231 6747
= 30108 30109
= 1 1256
refl 1259
law 30112
subst 30111 1259 142 2711 30113
subst 2799 142 1259 30114 2801
* 1256 142
+ 2610 30116
+ 30117 69
* 1256 1
+ 1231 30119
= 30118 30120
= 1 9789
refl 128
law 30123
subst 30122 128 17 2711 30124
subst 624 17 128 30125 9482
* 998 9789
+ 30127 30116
+ 30128 69
= 30129 1
+ 6647 6647
+ 2104 30131
+ 3544 30132
+ 64 30133
* 1259 128
+ 1234 30135
* 1256 9789
+ 1231 30137
= 1 30138
= 30138 1
+ 2104 6647
+ 3544 30141
+ 64 30142
+ 6647 30143
+ 1017 6654
+ 7410 30145
+ 2108 30146
+ 6654 30147
= 30148 1
+ 6647 30142
+ 64 30150
+ 6654 30146
+ 2108 30152
+ 2108 1
= 30153 30154
= 30152 1
+ 6647 30141
+ 3544 30157
+ 6654 30145
+ 7410 30159
+ 7410 1
= 30160 30161
+ 6654 9445
+ 1017 8366
= 30163 30164
spec 8382 2104 8383
spec 30165 6647 30166
refl 30158
law 30168
subst 30162 30157 30132 30167 30169
+ 6654 30161
+ 7410 8366
= 30171 30172
spec 8382 3544 8383
spec 30173 30141 30174
subst 30156 30158 30133 30170 30175
refl 30151
law 30177
subst 30155 30150 30133 30176 30178
+ 6654 30154
+ 2108 8366
= 30180 30181
spec 8382 64 8383
spec 30182 30142 30183
subst 30149 30151 30134 30179 30184
+ 6647 30135
+ 6654 30137
= 30187 8366
= 30137 1
+ 5 717
* 30190 9572
+ 17 998
+ 5 142
* 30192 30193
= 30194 1
+ 64 2104
+ 3544 6647
+ 30196 30197
+ 2108 1017
+ 7410 6654
+ 30199 30200
= 30201 1
+ 2104 30197
+ 64 30203
+ 1017 30200
+ 2108 30205
= 30206 30154
+ 1017 30161
+ 7410 9445
= 30208 30209
+ 6647 8
+ 5 8220
= 30211 30212
all 30213
spec 34 2104 2711
spec 30214 3544 30215
spec 30210 6647 30216
refl 30204
law 30218
subst 30207 30203 30142 30217 30219
+ 30199 1
+ 2108 9445
= 30221 30222
+ 1022 5
+ 30224 1
+ 1022 8
= 30225 30226
all 30227
spec 23 64 2711
spec 30228 2104 30229
spec 30223 30197 30230
subst 30202 30204 30143 30220 30231
* 5 9572
* 717 9572
+ 30233 30234
* 17 30193
* 998 30193
+ 30236 30237
= 30238 1
+ 30196 30234
+ 30199 30237
= 30241 30221
= 30237 1
+ 720 1234
+ 2126 1231
= 30245 1
+ 3544 1234
+ 7410 1231
= 30248 30161
refl 30247
law 30250
subst 30249 1234 6647 6753 30251
= 30245 8270
refl 30244
law 30254
subst 30253 720 3544 7420 30255
subst 30246 30247 30197 30252 30256
spec 8282 1 8283
spec 8313 127 30258
subst 30243 30244 30197 30257 30259
refl 30240
law 30261
subst 30242 30234 30197 30260 30262
+ 1 30237
= 30238 30264
= 30236 1
+ 59 2104
+ 69 1017
= 30268 9446
refl 30267
law 30270
subst 30269 59 64 8978 30271
* 127 8
+ 163 342
= 30273 30274
all 30275
spec 74 5 2711
spec 30276 1 30277
spec 72 127 30278
subst 30266 30267 30196 30272 30279
refl 30235
law 30281
subst 30265 30233 30196 30280 30282
subst 30239 30240 30198 30263 30283
* 30192 1
+ 70 2610
= 30285 30286
* 150 1
+ 342 59
= 30288 30289
all 30290
spec 80 5 2711
spec 30291 717 30292
spec 30287 9572 30293
subst 30195 30235 30198 30284 30294
subst 30195 30198 30143 30232 30295
* 30190 128
* 30192 9789
= 30298 30285
spec 8171 1 8172
refl 30297
law 30301
subst 30299 128 9572 30300 30302
* 1 9789
= 30137 30304
spec 7616 5 7617
refl 30135
law 30307
subst 30305 1259 30190 30306 30308
subst 30189 30297 30191 30303 30309
subst 30189 30191 30143 30296 30310
refl 30186
law 30312
subst 30188 30135 30143 30311 30313
+ 1 30137
= 30138 30315
refl 30136
law 30317
subst 30316 1234 6647 6753 30318
subst 30140 30186 30144 30314 30319
subst 30140 30144 30134 30185 30320
subst 30139 30136 30134 30321 30318
+ 30133 64
+ 6654 6654
+ 1017 30324
+ 7410 30325
+ 30326 2108
= 30327 1
+ 64 30132
+ 3544 30329
+ 7410 30154
+ 2108 30161
= 30331 30332
+ 7923 8
+ 5 8591
= 30334 30335
all 30336
spec 34 3544 2711
spec 30337 64 30338
spec 30333 30132 30339
+ 30132 64
+ 3544 30341
+ 30325 2108
+ 7410 30343
= 30344 30161
= 30343 1
+ 64 30131
+ 2104 30347
+ 1017 30154
= 30349 30222
spec 30214 64 30215
spec 30350 30131 30351
+ 30131 64
+ 2104 30353
+ 30324 2108
+ 1017 30355
= 30356 9445
= 30355 1
+ 64 6647
+ 6647 30359
spec 30182 6647 30183
+ 6647 64
+ 6647 30362
+ 6654 2108
+ 6654 30364
= 30365 8366
spec 8368 64 8369
refl 30363
law 30368
subst 30366 30362 30359 30367 30369
+ 30324 1
+ 6654 8366
= 30371 30372
+ 8377 5
+ 30374 1
= 30375 8378
all 30376
spec 23 6647 2711
spec 30377 6647 30378
spec 30373 64 30379
subst 30358 30363 30360 30370 30380
subst 30358 30360 30347 30361 30381
refl 30354
law 30383
subst 30357 30353 30347 30382 30384
+ 30325 1
+ 1017 30371
= 30386 30387
+ 6647 5
+ 30389 1
= 30390 30211
all 30391
spec 23 2104 2711
spec 30392 30131 30393
spec 30388 64 30394
subst 30346 30354 30348 30385 30395
subst 30346 30348 30329 30352 30396
refl 30342
law 30398
subst 30345 30341 30329 30397 30399
+ 30326 1
+ 7410 30386
= 30401 30402
+ 7923 5
+ 30404 1
= 30405 30334
all 30406
spec 23 3544 2711
spec 30407 30132 30408
spec 30403 64 30409
subst 30328 30342 30330 30400 30410
subst 30328 30330 30134 30340 30411
+ 30133 59
+ 30326 69
= 30414 30401
refl 30413
law 30416
subst 30415 59 64 8978 30417
+ 1 69
= 30129 30419
* 1259 127
+ 8308 30421
= 30128 1
+ 30197 30141
+ 30200 30145
= 30425 1
+ 30200 1
= 30427 30172
spec 30407 6647 30408
spec 30428 30141 30429
subst 30426 30158 30133 30170 30430
+ 30197 30421
+ 30200 30116
= 30433 30427
= 30116 1
* 30190 127
* 30192 142
= 30437 1
+ 2104 1234
+ 1017 1231
= 30440 9445
refl 30439
law 30442
subst 30441 1234 6647 6753 30443
spec 30287 127 30293
subst 30438 30439 30141 30444 30445
= 30116 6679
refl 30421
law 30448
subst 30447 1259 30190 30306 30449
subst 30435 30436 30141 30446 30450
refl 30432
law 30452
subst 30434 30421 30141 30451 30453
+ 1 30116
= 30128 30455
= 30127 1
= 30127 2610
refl 8308
law 30459
subst 30458 128 9572 30300 30460
subst 30457 30234 30197 30260 30461
refl 30422
law 30463
subst 30456 8308 30197 30462 30464
subst 30423 30432 30424 30454 30465
subst 30423 30424 30133 30431 30466
+ 30422 59
refl 30468
law 30469
subst 30420 30422 30133 30467 30470
subst 30130 30413 30323 30418 30471
subst 30130 30323 30134 30412 30472
subst 30130 30134 30136 30322 30473
subst 30121 128 17 30126 30474
subst 30110 1259 142 30115 30475
mp 30105 30106 30476
intro 30477
mp 30103 2711 30478
intro 30479
gen 30480
mp 131 2711 30481
intro 30482
dne 30483
mp 30098 2711 30484
intro 30485
gen 30486
mp 146 2711 30487
intro 30488
dne 30489
intro 30490
intro 30491
gen 30492
gen 30493
gen 30494
gen 30495
mp 1318 30093 30496
intro 30497
= 127 998
imp 30499 89
imp 623 30500
imp 30501 89
mp 1134 2711 23982
mp 1278 2711 23982
= 717 143
= 21552 142
imp 30506 89
all 30507
imp 30508 89
= 8 998
imp 30510 89
all 30511
imp 30512 89
= 26856 2714
imp 30514 89
all 30515
imp 30516 89
imp 1699 30517
imp 24218 30518
imp 24214 30519
imp 16326 25925
imp 24792 30521
imp 24235 30522
all 30523
= 16346 1136
imp 30525 89
all 30526
imp 30527 89
imp 30528 24227
imp 136 30529
imp 24555 30530
all 30531
all 30532
* 3527 142
+ 30534 1
= 30535 1136
imp 30536 89
all 30537
imp 30538 89
imp 30539 24244
imp 136 30540
imp 1230 30541
all 30542
all 30543
all 30544
= 24251 1235
imp 30546 89
all 30547
imp 30548 89
= 4385 1145
imp 30550 89
all 30551
imp 30552 89
imp 30549 30553
imp 136 30554
imp 1230 30555
all 30556
all 30557
all 30558
all 30559
spec 1254 1265 2711
spec 30560 51 30561
spec 30545 717 30562
spec 30533 998 30563
spec 30524 1 30564
spec 30520 127 30565
= 9832 998
imp 30567 89
all 30568
imp 30569 89
spec 9851 717 9853
mp 9840 30571 9861
+ 1259 1
= 30573 998
imp 30574 89
all 30575
imp 30576 89
= 9832 1259
imp 30578 89
all 30579
imp 30580 89
= 9845 1256
imp 30582 89
all 30583
imp 30584 89
= 27656 5
imp 30586 89
all 30587
imp 30588 89
imp 30589 9849
imp 30585 30590
spec 9884 143 9885
spec 30591 717 30592
= 9845 1702
imp 30594 89
all 30595
imp 30596 89
imp 123 30597
imp 24890 30598
= 9845 24107
imp 30600 89
all 30601
imp 30602 89
imp 123 30603
imp 24647 30604
all 30605
spec 9910 142 9911
spec 30606 1 30607
spec 30599 1 30608
mp 25474 30609 25506
mp 107 30610 9916
mp 30581 30593 30611
= 143 717
= 1259 1
imp 30614 30589
spec 125 143 2711
spec 30615 717 30616
subst 2776 717 143 2711 2778
mp 30613 30617 30618
mp 30577 30612 30619
mp 30570 30572 30620
mp 30513 30566 30621
= 998 127
spec 25450 127 25451
subst 9494 127 998 2711 9496
mp 30623 30624 30625
mp 30509 30622 30626
mp 1271 30627 2711
intro 30628
= 7602 1256
= 998 7602
imp 623 30631
imp 30630 30632
= 2876 24107
= 1265 2876
imp 309 30635
imp 30634 30636
all 30637
spec 26000 717 26001
spec 30638 5 30639
spec 30633 1 30640
mp 1260 30641 2711
mp 309 30642 2711
mp 30505 30629 30643
intro 30644
mp 309 30645 26038
intro 30646
mp 1286 30504 30647
intro 30648
mp 1289 30503 30649
intro 30650
intro 30651
mp 30499 2711 2711
intro 30653
intro 30654
mp 30501 2711 30655
intro 30656
dne 30657
mp 30499 30652 30658
intro 30659
mp 30501 2711 4358
intro 30661
dne 30662
mp 623 30660 30663
intro 30664
= 21552 1766
= 142 1265
imp 30667 89
imp 206 30668
imp 30669 89
imp 30666 30670
imp 2142 30671
= 2902 1217
= 5 1261
imp 30674 89
imp 206 30675
imp 30676 89
imp 30673 30677
imp 99 30678
all 30679
spec 1225 998 2711
spec 30680 127 30681
spec 30672 17 30682
mp 1104 30683 2711
mp 1258 30684 2711
mp 30502 30665 30685
intro 30686
intro 30687
intro 30688
intro 30689
intro 30690
gen 30691
gen 30692
gen 30693
gen 30694
gen 30695
gen 30696
gen 30697
gen 30698
mp 1305 30498 30699
intro 30700
= 1233 1145
imp 30702 89
all 30703
imp 30704 89
= 1242 1232
imp 30706 89
all 30707
imp 30708 89
imp 21666 26919
imp 27840 30710
= 27750 17
imp 30712 89
all 30713
imp 30714 89
imp 123 27754
imp 30715 30716
all 30717
spec 140 1145 2711
spec 30718 1235 30719
spec 30711 16524 30720
+ 1240 1
= 30722 1231
imp 30723 89
all 30724
imp 30725 89
* 1423 5
= 10009 30727
imp 30728 89
all 30729
imp 30730 89
imp 136 30731
imp 27873 30732
* 2598 17
+ 30734 1
= 30735 27879
imp 30736 89
all 30737
imp 30738 89
imp 123 30739
imp 27878 30740
all 30741
= 27886 127
imp 30743 89
all 30744
imp 30745 89
= 27892 163
imp 30747 89
all 30748
imp 30749 89
imp 123 30750
imp 30746 30751
all 30752
all 30753
spec 172 718 2711
spec 30754 1234 30755
spec 30742 5 30756
spec 30733 127 30757
= 27869 1934
imp 30759 89
all 30760
imp 30761 89
imp 136 30762
imp 21556 30763
= 21569 1279
imp 30765 89
all 30766
imp 30767 89
imp 123 30768
imp 24788 30769
all 30770
= 27926 163
imp 30772 89
all 30773
imp 30774 89
imp 123 30775
imp 27709 30776
all 30777
all 30778
spec 172 717 2711
spec 30779 717 30780
spec 30771 5 30781
spec 30764 127 30782
mp 21545 30783 24390
mp 1230 30784 2711
mp 30726 30758 30785
mp 1230 30786 2711
mp 30709 30721 30787
= 1731 1145
imp 30789 89
all 30790
imp 30791 89
imp 21654 21666
imp 28448 30793
= 1264 17
imp 30795 89
all 30796
imp 30797 89
imp 123 27848
imp 30798 30799
all 30800
spec 140 1235 2711
spec 30801 2099 30802
spec 30794 16524 30803
mp 1239 30804 2711
+ 1234 1
= 30806 718
imp 30807 89
all 30808
imp 30809 89
+ 1231 1
= 30811 1240
imp 30812 89
all 30813
imp 30814 89
* 1240 5
= 1233 30816
imp 30817 89
all 30818
imp 30819 89
imp 9724 30820
imp 30815 30821
+ 1423 1
= 30823 1675
imp 30824 89
all 30825
imp 30826 89
* 1423 17
+ 30828 1
* 1675 5
= 30829 30830
imp 30831 89
all 30832
imp 30833 89
imp 123 30834
imp 30827 30835
all 30836
+ 1262 1
= 30838 127
imp 30839 89
all 30840
imp 30841 89
* 1262 17
+ 30843 1
= 30844 163
imp 30845 89
all 30846
imp 30847 89
imp 123 30848
imp 30842 30849
all 30850
all 30851
spec 172 161 2711
spec 30852 753 30853
spec 30837 17 30854
spec 30822 1 30855
= 30811 2126
imp 30857 89
all 30858
imp 30859 89
imp 9724 30860
imp 21545 30861
spec 21564 17 21579
spec 30862 1 30863
mp 21541 30864 21582
mp 136 30865 2711
mp 30810 30856 30866
mp 136 30867 2711
mp 30792 30805 30868
mp 30705 30788 30869
intro 30870
intro 30871
intro 30872
gen 30873
gen 30874
gen 30875
gen 30876
gen 30877
gen 30878
mp 1255 30701 30879
intro 30880
= 128 9578
= 127 9578
imp 206 30883
imp 30882 30884
= 142 1217
imp 206 30886
imp 1494 30887
all 30888
= 7602 18
= 717 18
imp 206 30891
imp 30890 30892
all 30893
all 30894
spec 1215 17 2711
spec 30895 0 30896
spec 30889 5 30897
spec 30885 1 30898
mp 1218 30899 2711
mp 206 30900 2711
subst 624 17 1217 30901 9482
subst 9588 1217 5 9586 9590
subst 888 1217 17 30902 30903
mp 926 4332 30904
intro 30905
intro 30906
= 0 25
= 246 0
imp 30909 89
all 30910
imp 30911 89
spec 196 0 2711
imp 123 254
imp 250 30914
all 30915
spec 140 51 2711
spec 30916 1 30917
spec 30915 0 30918
mp 254 30919 9960
= 174 0
imp 30921 89
all 30922
imp 30923 89
= 9832 150
imp 30925 89
all 30926
imp 30927 89
= 9845 148
imp 30929 89
all 30930
imp 30931 89
imp 27990 9849
imp 30932 30933
spec 9884 25 9885
spec 30934 0 30935
= 9845 1259
imp 30937 89
all 30938
imp 30939 89
imp 123 30940
imp 25474 30941
all 30942
spec 9910 17 9911
spec 30943 1 30944
spec 9907 1 30945
spec 112 17 2711
mp 9891 30946 30947
mp 107 30948 9916
mp 30928 30936 30949
spec 28042 0 28043
subst 206 0 25 2711 9646
mp 9616 30951 30952
mp 30924 30950 30953
mp 9836 9862 30954
mp 567 30920 30955
mp 30912 30913 30956
intro 30957
= 0 128
imp 623 30959
imp 30882 30960
= 0 143
imp 309 30962
imp 1494 30963
all 30964
= 17 7602
imp 309 30966
imp 30890 30967
all 30968
all 30969
spec 1208 17 2711
spec 30970 0 30971
spec 30965 5 30972
spec 30961 1 30973
mp 1218 30974 2711
mp 309 30975 2711
mp 30908 30958 30976
intro 30977
mp 309 30978 26038
intro 30979
dne 30980
mp 206 30907 30981
intro 30982
intro 30983
gen 30984
gen 30985
gen 30986
mp 1226 30881 30987
intro 30988
= 142 1
= 143 2576
subst 30991 1 0 2711 2711
= 1 9484
add0 127
law 30994
subst 30993 9540 127 30995 9548
subst 30990 9540 18 30992 30996
intro 30997
intro 30998
gen 30999
gen 31000
gen 31001
gen 31002
mp 1216 30989 31003
intro 31004
= 9789 128
subst 31006 5 0 2711 2711
subst 30122 128 9492 31007 30124
subst 27973 9492 128 31008 9598
intro 31009
intro 31010
gen 31011
gen 31012
gen 31013
gen 31014
mp 1209 31005 31015
intro 31016
mp 310 9564 2711
mp 206 2711 31018
intro 31019
dne 31020
intro 31021
intro 31022
gen 31023
gen 31024
mp 1201 31017 31025
intro 31026
mp 1197 31027 9977
intro 31028
imp 623 310
imp 31030 89
mp 206 4340 2711
intro 31032
mp 1114 4356 31033
intro 31034
mp 1182 4372 31035
intro 31036
intro 31037
mp 31030 2711 4342
intro 31039
dne 31040
mp 309 31038 31041
intro 31042
mp 31030 2711 4358
intro 31044
dne 31045
mp 623 31043 31046
intro 31047
= 478 9138
= 6577 6584
imp 31050 9634
imp 6582 31051
spec 6597 17 6598
spec 31052 5 31053
mp 1133 31054 2711
+ 17312 1
= 31056 6577
imp 31057 89
all 31058
imp 31059 89
= 8955 17312
imp 31061 89
all 31062
imp 31063 89
= 8807 5
imp 31065 89
all 31066
imp 31067 89
= 8 6583
imp 31069 89
all 31070
imp 31071 89
= 6577 1
imp 31072 31073
imp 31068 31074
spec 229 478 2711
spec 31075 9138 31076
= 1137 17312
imp 31078 89
all 31079
imp 31080 89
= 8955 1136
imp 31082 89
all 31083
imp 31084 89
imp 21743 31068
imp 27775 31086
= 27481 17
imp 31088 89
all 31089
imp 31090 89
imp 123 27485
imp 31091 31092
all 31093
spec 140 478 2711
spec 31094 1324 31095
spec 31087 9138 31096
= 478 1324
imp 31073 31068
spec 125 478 2711
spec 31099 1324 31100
= 1 1136
subst 31102 1324 478 21692 21691
mp 31098 31101 31103
mp 31085 31097 31104
= 1168 17312
imp 31106 89
all 31107
imp 31108 89
= 1162 10822
imp 31110 89
all 31111
imp 31112 89
= 10823 5
imp 31114 89
all 31115
imp 31116 89
imp 31117 21743
imp 31113 31118
= 4418 17
imp 31120 89
all 31121
imp 31122 89
imp 123 27783
imp 31123 31124
all 31125
spec 140 1324 2711
spec 31126 2428 31127
spec 31119 9138 31128
mp 1143 31129 10948
= 2428 9138
imp 21811 31117
spec 125 2428 2711
spec 31132 9138 31133
= 1 17312
refl 9138
law 31136
subst 31135 9138 9091 17332 31137
subst 21811 9091 9138 31138 21815
mp 31131 31134 31139
mp 31109 31130 31140
mp 31081 31105 31141
mp 31064 2711 31142
intro 31143
* 998 6577
= 386 31145
imp 31146 89
all 31147
imp 31148 89
= 8 31145
imp 31150 89
all 31151
imp 31152 89
= 1 356
refl 356
law 31155
subst 31154 356 0 11058 31156
spec 112 9138 2711
subst 31153 0 356 31157 31158
subst 31149 0 17 9483 31159
mp 31064 2711 31160
intro 31161
mp 984 31144 31162
intro 31163
dne 31164
mp 31064 31077 31165
= 1168 6577
imp 31167 89
all 31168
imp 31169 89
= 31056 1139
imp 31171 89
all 31172
imp 31173 89
+ 31145 1
= 31175 10822
imp 31176 89
all 31177
imp 31178 89
= 31175 5
imp 31180 89
all 31181
imp 31182 89
imp 31117 31183
imp 31179 31184
* 1265 6583
+ 31186 1
= 31187 17
imp 31188 89
all 31189
imp 31190 89
= 31187 5
imp 31192 89
all 31193
imp 31194 89
imp 123 31195
imp 31191 31196
all 31197
spec 140 9138 2711
spec 31198 2428 31199
spec 31185 478 31200
= 9138 2428
imp 17315 31183
spec 125 9138 2711
spec 31203 2428 31204
subst 17327 2428 9091 21815 17325
subst 17315 9091 2428 31206 17332
mp 31202 31205 31207
mp 31174 31201 31208
= 1137 6577
imp 31210 89
all 31211
imp 31212 89
= 10823 1148
imp 31214 89
all 31215
imp 31216 89
imp 21743 31117
imp 31217 31218
+ 10852 1
= 31220 17
imp 31221 89
all 31222
imp 31223 89
= 31220 5
imp 31225 89
all 31226
imp 31227 89
imp 123 31228
imp 31224 31229
all 31230
spec 140 2428 2711
spec 31231 1324 31232
spec 31219 478 31233
mp 1172 31234 9536
= 1324 478
= 1136 1
imp 31237 21743
spec 125 1324 2711
spec 31238 478 31239
mp 31236 31240 21692
mp 31213 31235 31241
mp 31170 31209 31242
mp 31060 2711 31243
intro 31244
* 998 377
+ 31246 1
= 31247 6583
imp 31248 89
all 31249
imp 31250 89
* 142 356
* 717 356
= 1 31253
= 31253 1
= 31253 720
refl 31252
law 31257
subst 31256 356 0 11058 31258
subst 31255 2434 0 21403 31259
subst 31254 31252 0 31260 31258
spec 112 478 2711
subst 31072 0 31252 31261 31262
subst 31251 0 5 9501 31263
mp 31060 2711 31264
intro 31265
mp 310 31245 31266
intro 31267
dne 31268
mp 31060 31166 31269
mp 31049 31055 31270
mp 31031 31048 31271
intro 31272
mp 9633 2711 4334
intro 31274
dne 31275
mp 206 31273 31276
intro 31277
mp 9633 2711 4374
intro 31279
dne 31280
mp 925 31278 31281
intro 31282
* 142 1089
= 6577 31284
spec 6589 1 6599
mp 1133 31286 2711
* 717 377
+ 31288 1
= 31289 6583
imp 31290 89
all 31291
imp 31292 89
= 8807 31288
imp 31294 89
all 31295
imp 31296 89
= 8 6612
imp 31298 89
all 31299
imp 31300 89
imp 31301 27789
imp 27485 31302
spec 229 6577 2711
spec 31303 31284 31304
= 1162 31288
imp 31306 89
all 31307
imp 31308 89
spec 27785 31284 27786
mp 27775 31310 27795
= 1146 31288
imp 31312 89
all 31313
imp 31314 89
= 4418 1241
imp 31316 89
all 31317
imp 31318 89
imp 17615 27783
imp 31319 31320
spec 27817 16524 27818
spec 31321 31284 31322
mp 1166 31323 9567
= 16524 31284
imp 17199 17615
spec 125 16524 2711
spec 31326 31284 31327
= 1 31288
= 31288 1
= 1 1145
spec 6692 1 7522
subst 31331 16524 31284 31332 17213
subst 31330 16524 17200 17214 31333
subst 31330 17200 17203 17209 31334
subst 31330 17203 17112 17208 31335
refl 31284
law 31337
subst 31329 31284 17112 31336 31338
subst 17199 17112 31284 31339 17215
mp 31325 31328 31340
mp 31315 31324 31341
mp 31309 31311 31342
mp 31297 2711 31343
intro 31344
* 998 478
= 386 31346
imp 31347 89
all 31348
imp 31349 89
= 8 31346
imp 31351 89
all 31352
imp 31353 89
spec 112 31284 2711
subst 31354 0 356 31157 31355
subst 31350 0 127 9497 31356
mp 31297 2711 31357
intro 31358
mp 1160 31345 31359
intro 31360
dne 31361
mp 31297 31305 31362
= 1146 6583
imp 31364 89
all 31365
imp 31366 89
= 31289 1145
imp 31368 89
all 31369
imp 31370 89
+ 31346 1
= 31372 1241
imp 31373 89
all 31374
imp 31375 89
= 31372 5
imp 31377 89
all 31378
imp 31379 89
imp 17615 31380
imp 31376 31381
* 1265 6577
+ 31383 1
= 31384 17
imp 31385 89
all 31386
imp 31387 89
= 31384 5
imp 31389 89
all 31390
imp 31391 89
imp 123 31392
imp 31388 31393
all 31394
spec 140 31284 2711
spec 31395 16524 31396
spec 31382 6577 31397
= 31284 16524
imp 31330 31380
spec 125 31284 2711
spec 31400 16524 31401
subst 31331 16524 17112 17215 17213
subst 31330 17112 16524 31403 31336
mp 31399 31402 31404
mp 31371 31398 31405
= 1162 6583
imp 31407 89
all 31408
imp 31409 89
= 1242 4405
imp 31411 89
all 31412
imp 31413 89
imp 27783 17615
imp 31414 31415
spec 26922 1136 26924
spec 31416 6577 31417
mp 1152 31418 10994
= 1136 6577
= 1148 1
imp 31421 27783
spec 125 1136 2711
spec 31422 6577 31423
mp 31420 31424 17225
mp 31410 31419 31425
mp 31367 31406 31426
mp 31293 2711 31427
intro 31428
= 31247 6612
imp 31430 89
all 31431
imp 31432 89
spec 112 6577 2711
subst 31301 0 31252 31261 31434
subst 31433 0 1 9488 31435
mp 31293 2711 31436
intro 31437
mp 207 31429 31438
intro 31439
dne 31440
mp 31293 31363 31441
mp 31285 31287 31442
mp 9634 31283 31443
intro 31444
mp 1173 2711 2711
intro 31446
intro 31447
mp 1175 2711 31448
intro 31449
dne 31450
mp 1173 31445 31451
intro 31452
mp 1167 2711 2711
intro 31454
intro 31455
mp 1175 2711 31456
intro 31457
dne 31458
mp 1167 31453 31459
intro 31460
mp 1176 2711 2711
intro 31462
intro 31463
mp 1178 2711 31464
intro 31465
dne 31466
mp 1176 31461 31467
intro 31468
mp 1161 2711 2711
intro 31470
intro 31471
mp 1178 2711 31472
intro 31473
dne 31474
mp 1161 31469 31475
intro 31476
mp 1179 31477 2711
intro 31478
mp 1153 31479 21835
intro 31480
mp 1144 31481 21843
intro 31482
mp 1156 31483 21851
intro 31484
mp 1134 31485 21856
intro 31486
mp 1159 31487 2711
intro 31488
intro 31489
intro 31490
gen 31491
gen 31492
gen 31493
gen 31494
gen 31495
mp 1193 31029 31496
intro 31497
* 0 1089
+ 377 31499
= 31500 1109
+ 0 1089
= 127 31502
imp 31503 89
all 31504
= 11053 0
= 1357 0
= 142 31502
imp 31508 89
all 31509
+ 478 31499
= 31511 1111
imp 31512 4437
imp 31510 31513
imp 31507 31514
= 2434 0
= 717 31502
imp 31517 89
all 31518
= 31500 31284
imp 31520 1114
imp 31519 31521
imp 31516 31522
all 31523
= 1138 0
= 998 1105
imp 31526 89
all 31527
= 1110 6584
imp 31529 1114
imp 31528 31530
imp 31525 31531
all 31532
all 31533
spec 1120 17 2711
spec 31534 0 31535
spec 31524 5 31536
spec 31515 1 31537
mp 31506 31538 11062
= 142 1089
imp 31540 89
spec 31541 1 2711
spec 3 1089 2711
subst 30990 31502 1089 31543 2711
mp 1122 31542 31544
intro 31545
gen 31546
mp 31505 31539 31547
* 0 377
+ 478 31549
= 31550 1
+ 377 0
add0 377
law 31553
= 31550 479
spec 49 1089 2711
refl 31500
law 31557
subst 31555 31499 0 31556 31558
subst 31551 31552 377 31554 31559
subst 31551 377 1109 2711 31560
mp 31501 31548 31561
intro 31562
intro 31563
gen 31564
gen 31565
gen 31566
mp 1130 31498 31567
intro 31568
= 377 1111
= 22109 478
imp 31571 89
all 31572
imp 31573 89
spec 1102 1 2711
spec 1101 5 31575
* 1089 127
= 31577 377
spec 31572 127 2711
* 377 142
= 31580 1
= 1 478
refl 377
law 31583
subst 31582 377 1111 2711 31584
= 1 9138
refl 1111
law 31587
subst 31586 1111 9089 9166 31588
spec 22111 127 22112
subst 31581 9089 1111 31589 31590
subst 31581 1111 377 31585 31591
mp 31578 31579 31592
intro 31593
mp 31574 31576 31594
+ 142 1089
= 717 31596
imp 31597 89
spec 31598 1 2711
+ 1 377
= 377 31600
+ 0 377
= 1 31602
refl 31502
law 31604
subst 31603 31502 1089 31543 31605
subst 31601 0 127 9497 31606
subst 24614 1089 1105 31607 2711
mp 1106 31599 31608
intro 31609
dne 31610
intro 31611
= 478 208
imp 31613 89
all 31614
= 377 0
imp 31616 89
spec 213 377 2711
spec 1092 5 2711
mp 310 31619 2711
mp 31617 31618 31620
= 717 377
* 717 208
* 377 208
= 31623 31624
* 998 208
* 478 208
= 31626 31627
= 998 478
imp 31628 31629
* 1265 208
= 31631 236
= 1265 5
imp 31632 31633
all 31634
spec 244 717 2711
spec 31635 377 31636
spec 31630 1 31637
= 2610 1096
= 31145 1
* 377 478
* 69 69
* 820 820
= 31643 1
* 5 8845
* 478 6577
= 1 31646
* 17 70
= 1096 31648
spec 6861 5 6862
spec 31649 478 31650
refl 31641
law 31652
subst 31647 31641 31645 31651 31653
* 2108 2108
* 1022 1022
= 31656 1
* 5 9351
* 17 9353
= 31659 70
refl 31658
law 31661
subst 31660 9351 8845 9369 31662
spec 9017 2108 9018
subst 31657 31658 31645 31663 31664
* 2108 69
* 1022 820
= 31667 8961
refl 31666
law 31669
subst 31668 69 2108 9024 31670
* 1 820
= 31643 31672
refl 31642
law 31674
subst 31673 69 2108 9024 31675
subst 31644 31666 31655 31671 31676
subst 31644 31655 31645 31665 31677
subst 31644 31645 31641 31654 31678
= 1089 31643
= 1 820
refl 69
law 31682
subst 31681 69 127 2711 31683
subst 9494 127 69 31684 9496
subst 31680 69 127 31685 31675
subst 27789 31642 31641 31679 31686
= 1 6583
refl 6577
law 31689
subst 31688 6577 17312 2711 31690
subst 31640 6577 31641 31687 31691
subst 31639 478 208 2711 31692
mp 31625 31638 31693
mp 31622 2711 31694
intro 31695
gen 31696
mp 31615 31621 31697
intro 31698
dne 31699
mp 31540 31612 31700
mp 31031 2711 31701
intro 31702
gen 31703
mp 274 31595 31704
intro 31705
dne 31706
intro 31707
= 478 1
* 1 377
+ 478 31710
= 478 31711
= 1 31550
subst 31713 31500 377 31560 31558
subst 31712 0 17 9483 31714
subst 31709 1110 1111 2711 31715
mp 31570 31708 31716
intro 31717
= 0 820
= 246 872
imp 31720 89
all 31721
imp 31722 89
spec 9932 820 9933
= 246 717
imp 31725 89
all 31726
imp 31727 89
= 246 718
imp 31729 89
all 31730
imp 31731 89
imp 254 31732
imp 31728 31733
spec 261 127 2711
spec 31734 17 31735
= 0 127
imp 31737 89
spec 9946 127 9947
spec 112 127 2711
mp 9901 31739 31740
subst 206 0 127 2711 9646
mp 925 2711 31742
intro 31743
mp 31738 31741 31744
mp 931 31736 31745
= 0 17
imp 31747 89
spec 9946 17 9947
mp 9891 31749 30947
subst 206 0 17 2711 9646
mp 623 2711 31751
intro 31752
mp 31748 31750 31753
mp 629 31746 31754
mp 31723 31724 31755
mp 31719 31756 8784
intro 31757
dne 31758
mp 623 31718 31759
mp 1114 2711 31760
intro 31761
= 1110 0
= 1109 0
+ 17 356
= 127 31765
spec 1107 0 2711
= 0 12751
+ 0 356
= 1 31769
= 31769 1
= 31769 2
refl 31769
law 31773
subst 31772 356 0 11058 31774
subst 31771 1645 0 8797 31775
subst 31770 31769 0 31776 31774
subst 31768 0 17 9483 31777
subst 30990 0 31765 31778 2711
mp 31766 31767 31779
intro 31780
dne 31781
intro 31782
= 0 1109
= 246 9054
imp 31785 89
all 31786
imp 31787 89
spec 9932 1109 9933
= 246 377
imp 31790 89
all 31791
imp 31792 89
= 246 751
imp 31794 89
all 31795
imp 31796 89
imp 254 31797
imp 931 31798
spec 261 17 2711
spec 31799 1089 31800
mp 629 31801 31754
spec 261 1 2711
spec 260 1 31803
mp 254 31804 9960
mp 254 31805 9960
mp 31793 31802 31806
mp 31788 31789 31807
= 1 9054
refl 1109
law 31810
subst 31809 1109 0 2711 31811
mp 31784 31808 31812
intro 31813
dne 31814
mp 623 31783 31815
intro 31816
= 2 9054
imp 31818 89
all 31819
imp 31820 89
+ 9054 1
= 31822 0
imp 31823 89
all 31824
imp 31825 89
+ 6578 1
= 31827 5
imp 31828 89
all 31829
imp 31830 89
= 8 6578
imp 31832 89
all 31833
imp 31834 89
= 9054 1
imp 31835 31836
imp 31831 31837
spec 229 1109 2711
spec 31838 0 31839
+ 478 9054
+ 31841 1
= 31842 0
imp 31843 89
all 31844
imp 31845 89
= 31822 31841
imp 31847 89
all 31848
imp 31849 89
+ 6577 6578
= 31827 31851
imp 31852 89
all 31853
imp 31854 89
+ 31851 1
= 31856 5
imp 31857 89
all 31858
imp 31859 89
imp 31860 31831
imp 31855 31861
+ 6607 1
= 31863 17
imp 31864 89
all 31865
imp 31866 89
= 31863 5
imp 31868 89
all 31869
imp 31870 89
imp 123 31871
imp 31867 31872
all 31873
spec 140 1109 2711
spec 31874 1110 31875
spec 31862 0 31876
+ 1109 377
= 31878 1110
spec 31848 377 2711
+ 9054 478
= 31881 1
* 1 7029
+ 31883 377
= 1 31841
= 31841 1
+ 377 31883
spec 8828 31883 8829
= 31841 479
* 1 70
= 9059 59
refl 31890
law 31892
subst 31891 70 7029 9109 31893
* 7029 1
spec 9103 1 9104
= 1350 64
refl 29877
law 31898
subst 31897 70 7029 9109 31899
= 1 1350
spec 6860 1 9114
subst 31901 29877 1109 31902 31899
subst 31836 29877 31895 31900 31903
subst 31836 31895 31890 31896 31904
subst 31836 31890 31883 31894 31905
refl 1110
law 31907
subst 31889 1109 31883 31906 31908
subst 31886 31887 31884 31888 31909
subst 31885 1110 31884 31910 31908
= 31881 8827
refl 31878
law 31913
subst 31912 1109 31883 31906 31914
subst 31882 31884 1110 31911 31915
mp 31879 31880 31916
intro 31917
mp 31850 31877 31918
imp 31886 31860
spec 125 1110 2711
spec 31920 0 31921
mp 31763 31922 2711
mp 31846 31919 31923
mp 31826 31840 31924
spec 112 1109 2711
mp 31821 31925 31926
mp 31764 31817 31927
intro 31928
= 31710 0
subst 31930 0 127 9497 31556
subst 31886 1111 0 31931 2711
mp 31763 31929 31932
mp 1114 2711 31933
intro 31934
mp 1160 31762 31935
intro 31936
dne 31937
mp 1114 2711 31938
intro 31939
spec 1094 5 2711
= 31284 0
= 31252 1
mul0 127
law 31944
= 31252 753
* 127 356
refl 31947
law 31948
subst 31946 356 0 11058 31949
subst 31943 1357 0 31945 31950
subst 31942 0 1 9488 31951
subst 31886 1111 0 31952 2711
+ 478 1111
= 478 31954
+ 478 31947
= 1 31956
* 17 356
+ 377 31958
= 31956 1
= 31956 479
= 31947 1
= 31947 342
refl 31958
law 31964
subst 31963 356 0 11058 31965
subst 31962 11053 0 11062 31966
refl 31959
law 31968
subst 31961 31958 0 31967 31969
subst 31960 31552 377 31554 31970
subst 31957 31959 377 31971 31969
subst 31955 0 1 9488 31972
subst 31709 1110 0 31953 31973
mp 31616 31941 31974
mp 309 2711 31975
mp 206 31976 2711
intro 31977
mp 1114 2711 31978
intro 31979
mp 207 31940 31980
intro 31981
dne 31982
intro 31983
intro 31984
intro 31985
gen 31986
gen 31987
gen 31988
gen 31989
mp 1121 31569 31990
intro 31991
imp 329 1102
all 31993
all 31994
= 7 6
imp 31996 89
all 31997
imp 31998 89
= 7 183
imp 32000 89
all 32001
imp 32002 89
imp 32003 1102
spec 31994 208 2711
spec 32004 1 32005
spec 107 208 2711
mp 31999 32006 32007
gen 32008
intro 32009
all 32004
imp 31994 32011
all 32012
= 7 0
imp 32014 89
all 32015
imp 32016 89
imp 32017 1102
all 32018
ind 31994
spec 196 1 2711
= 184 0
imp 32022 89
all 32023
imp 32024 89
imp 112 201
imp 32025 32026
= 488 17
imp 32028 89
all 32029
imp 32030 89
= 488 5
imp 32032 89
all 32033
imp 32034 89
imp 123 32035
imp 32031 32036
all 32037
spec 140 208 2711
spec 32038 0 32039
spec 32027 1 32040
mp 32017 32041 2711
mp 112 32042 9816
mp 195 32021 32043
intro 32044
dne 32045
intro 32046
gen 32047
mp 32019 32020 32048
imp 284 519
imp 32050 89
imp 32051 89
all 32052
spec 555 5 2711
mp 431 32054 2711
= 70 127
imp 32056 89
all 32057
imp 32058 89
= 720 142
imp 32060 89
all 32061
imp 32062 89
= 2610 5
imp 32064 89
all 32065
imp 32066 89
= 59 161
imp 32068 89
all 32069
imp 32070 89
= 6687 751
imp 32072 89
all 32073
imp 32074 89
imp 350 32075
= 6990 718
imp 32077 89
all 32078
imp 32079 89
imp 308 32080
all 32081
spec 982 17 2711
spec 32082 5 32083
spec 32076 1 32084
= 22371 377
imp 32086 89
all 32087
imp 32088 89
imp 32089 350
= 184 717
imp 32091 89
all 32092
imp 32093 89
= 7 998
imp 32095 89
all 32096
imp 32097 89
imp 32098 1102
spec 32099 5 2711
= 7 872
imp 32101 89
all 32102
imp 32103 89
= 267 142
imp 32105 89
all 32106
imp 32107 89
s 1135
+ 32109 1
= 32110 751
imp 32111 89
all 32112
imp 32113 89
imp 136 32114
imp 629 32115
imp 32108 32116
= 267 717
imp 32118 89
all 32119
imp 32120 89
s 1323
+ 32122 1
= 32123 718
imp 32124 89
all 32125
imp 32126 89
imp 123 32127
imp 250 32128
imp 32121 32129
all 32130
= 32123 163
imp 32132 89
all 32133
imp 32134 89
imp 123 32135
imp 250 32136
imp 26782 32137
all 32138
all 32139
spec 463 51 2711
spec 32140 17 32141
spec 32131 5 32142
spec 32117 5 32143
imp 277 624
imp 668 32145
all 32146
imp 32147 89
imp 26782 32148
mp 26782 2711 2711
intro 32150
intro 32151
mp 32149 2711 32152
intro 32153
dne 32154
mp 26782 32144 32155
= 820 1
= 342 1357
refl 11053
law 32159
subst 32158 0 5 9501 32160
subst 32157 11053 0 11062 32161
subst 31681 69 142 2711 31683
subst 24614 69 0 32162 32163
mp 1553 2711 32164
intro 32165
mp 309 32166 9950
intro 32167
mp 9944 9949 32168
mp 250 32156 32169
mp 9774 32170 9814
subst 32104 2713 5 17353 32171
subst 32035 69 142 2711 32172
mp 32094 32100 32173
spec 32090 1 32174
* 6577 478
* 32176 1
= 32177 18248
imp 32178 89
all 32179
imp 32180 89
= 478 0
imp 32182 89
= 6577 0
imp 32184 89
* 6583 6577
* 32186 1
* 6583 5
= 32187 32188
imp 32189 89
all 32190
imp 32191 89
= 22371 5
imp 32193 89
all 32194
imp 32195 89
imp 32192 32196
imp 32185 32197
= 6583 0
imp 32199 89
* 7104 1
* 6612 5
= 32201 32202
imp 32203 89
all 32204
imp 32205 89
imp 32206 308
imp 32200 32207
all 32208
spec 988 478 2711
spec 32209 377 32210
spec 32198 1089 32211
spec 1092 17 2711
spec 9932 17 9933
= 246 51
imp 32215 89
all 32216
imp 32217 89
imp 254 254
imp 32218 32219
spec 30916 51 30917
spec 32220 17 32221
= 26388 51
spec 32216 0 2711
mp 32223 32224 26392
intro 32225
mp 32218 32222 32226
= 246 266
imp 32228 89
all 32229
imp 32230 89
imp 271 254
imp 32231 32232
spec 30916 266 30917
spec 32233 17 32234
spec 117 51 2711
mp 32231 32235 32236
mp 26782 32237 32155
mp 629 32227 32238
mp 629 32214 32239
mp 31747 32240 9483
intro 32241
mp 984 32213 32242
mp 32183 32212 32243
= 32187 5
imp 32245 89
all 32246
imp 32247 89
* 478 1089
* 70 70
* 163 163
= 32251 1
* 1 22438
= 1 18248
= 18248 1
* 17 31883
= 18251 1
* 1 22453
= 17830 59
refl 32258
law 32260
subst 32259 22453 22438 22469 32261
* 7029 7029
spec 9103 7029 9104
* 70 7029
= 18254 22178
refl 32265
law 32267
subst 32266 70 7029 9109 32268
= 1 18254
spec 6860 7029 9114
subst 32270 32265 32256 32271 32268
subst 32257 32265 32263 32269 32272
subst 32257 32263 32258 32264 32273
subst 32257 32258 32253 32262 32274
* 17 1109
= 18266 342
refl 32276
law 32278
subst 32277 1109 31883 31906 32279
spec 22424 1089 22425
subst 32255 32276 32256 32280 32281
subst 32255 32256 32253 32275 32282
refl 32249
law 32284
subst 32254 32249 32253 32283 32285
= 17819 1
subst 32287 32258 32253 32262 32264
* 7029 70
* 2104 163
= 32290 9101
refl 32289
law 32292
subst 32291 70 7029 9109 32293
= 32251 22305
refl 32250
law 32296
subst 32295 70 7029 9109 32297
subst 32252 32289 32263 32294 32298
subst 32252 32263 32253 32288 32299
subst 32252 32253 32249 32286 32300
= 1089 32251
= 1 163
refl 70
law 32304
subst 32303 70 127 2711 32305
subst 9494 127 70 32306 9496
subst 32302 70 127 32307 32297
subst 27789 32250 32249 32301 32308
= 59 6612
imp 32310 89
all 32311
imp 32312 89
* 478 377
= 6612 1
= 1 32176
= 32176 1
* 5 2108
* 17 32318
* 17 1022
* 127 32320
= 32321 1
* 69 2108
* 820 1022
= 32324 8843
refl 32323
law 32326
subst 32325 69 2108 9024 32327
= 1 32324
spec 9030 2108 9031
subst 32329 32323 32319 32330 32327
subst 32322 32323 31655 32328 32331
subst 32322 31655 31658 31664 32332
subst 32322 31658 31645 31663 32333
* 17 377
* 17 32335
* 127 478
* 127 32337
= 32338 342
= 32337 1
* 5 69
* 17 820
= 32342 70
refl 32341
law 32344
subst 32343 69 2108 9024 32345
* 2108 5
spec 9017 5 9018
= 2437 7029
refl 10633
law 32350
subst 32349 69 2108 9024 32351
= 1 2437
spec 9030 5 9031
subst 32353 10633 32335 32354 32351
subst 32340 10633 32347 32352 32355
subst 32340 32347 32341 32348 32356
subst 32340 32341 32318 32346 32357
refl 32336
law 32359
subst 32339 32335 32318 32358 32360
spec 22424 377 22425
subst 32317 32336 32319 32361 32362
subst 32317 32319 31645 32334 32363
refl 32314
law 32365
subst 32316 32314 31645 32364 32366
subst 31644 31645 32314 32367 31678
subst 2799 142 69 32163 2801
subst 31680 69 142 32369 31675
subst 32315 31642 32314 32368 32370
subst 32313 6583 32314 32371 2711
subst 32248 6577 32249 32309 32372
mp 32181 32244 32373
mp 1100 32175 32374
mp 308 32085 32375
subst 32071 69 142 2711 32376
subst 32067 70 127 2711 32377
mp 32063 2711 32378
intro 32379
gen 32380
mp 32058 2711 32381
intro 32382
dne 32383
intro 32384
= 70 6577
imp 32386 89
all 32387
imp 32388 89
imp 32059 89
imp 32389 32059
imp 32059 32389
imp 32392 89
imp 32391 32393
imp 518 1077
all 32395
imp 791 276
imp 275 32397
all 32398
= 59 6583
imp 32400 89
all 32401
imp 32402 89
imp 32403 668
imp 668 32403
imp 32405 89
imp 32404 32406
imp 32407 89
imp 32399 32408
imp 1002 276
imp 275 32410
all 32411
= 59 1138
imp 32413 89
all 32414
imp 32415 89
imp 32416 275
imp 275 32416
imp 32418 89
imp 32417 32419
imp 32420 89
imp 32412 32421
all 32422
spec 1087 17 2711
spec 32423 17 32424
spec 32409 5 32425
mp 32147 2711 2711
intro 32427
intro 32428
mp 32149 2711 32429
intro 32430
dne 32431
spec 32146 1 32432
mp 518 32433 2711
mp 277 32434 2711
subst 791 1 17 32435 2711
mp 997 2711 32436
intro 32437
dne 32438
intro 32439
intro 32440
gen 32441
mp 32396 32426 32442
mp 32391 2711 2711
intro 32444
intro 32445
mp 32394 32443 32446
intro 32447
dne 32448
mp 32389 32449 2711
mp 32059 2711 32450
intro 32451
mp 32059 2711 2711
intro 32453
mp 32390 32452 32454
intro 32455
dne 32456
intro 32457
= 17189 6577
imp 32459 89
all 32460
imp 32461 89
= 70 6583
imp 32463 89
all 32464
imp 32465 89
= 342 6612
imp 32467 89
all 32468
imp 32469 89
= 6628 5
imp 32471 89
all 32472
imp 32473 89
imp 32474 350
imp 32470 32475
= 753 17
imp 32477 89
all 32478
imp 32479 89
= 753 5
imp 32481 89
all 32482
imp 32483 89
imp 308 32484
imp 32480 32485
all 32486
spec 354 5 2711
spec 32487 6577 32488
spec 32476 478 32489
= 70 142
imp 32491 89
all 32492
imp 32493 89
= 342 718
imp 32495 89
all 32496
imp 32497 89
imp 993 32498
= 753 69
imp 32500 89
all 32501
imp 32502 89
imp 32480 32503
all 32504
spec 563 5 2711
spec 32505 127 32506
spec 32499 127 32507
mp 32494 32508 2711
mp 32466 32490 32509
mp 32462 32510 2711
mp 32389 32458 32511
mp 32059 32385 32512
mp 778 2711 32513
intro 32514
gen 32515
mp 517 2711 32516
intro 32517
dne 32518
intro 32519
mp 518 2711 2711
intro 32521
intro 32522
mp 32050 2711 32523
intro 32524
dne 32525
mp 518 32520 32526
intro 32527
mp 284 2711 2711
intro 32529
intro 32530
mp 32050 2711 32531
intro 32532
dne 32533
mp 284 32528 32534
intro 32535
mp 32051 32536 2711
mp 346 2711 32537
intro 32538
gen 32539
mp 32053 32055 32540
intro 32541
dne 32542
mp 308 2711 32543
intro 32544
subst 523 5 51 2711 9500
spec 97 1 2711
subst 275 51 5 32546 32547
mp 308 2711 32548
intro 32549
mp 431 32545 32550
intro 32551
dne 32552
mp 308 2711 32553
intro 32554
= 48 377
imp 32556 89
all 32557
imp 32558 89
* 5 0
= 32560 1
spec 306 0 2711
= 11053 1
spec 1094 1 2711
mp 1090 32564 2711
subst 278 1 0 32565 9487
mul0 5
law 32567
subst 32563 0 1 32566 32568
mp 32561 32562 32569
intro 32570
intro 32571
spec 303 1089 2711
mp 32559 32573 2711
mp 1090 32572 32574
intro 32575
= 59 478
imp 32577 89
all 32578
imp 32579 89
= 1089 356
subst 32581 0 5 9501 31156
subst 31709 356 0 11058 32582
subst 32580 377 0 32583 2711
mp 32559 32576 32584
mp 308 2711 32585
intro 32586
mp 310 32555 32587
intro 32588
dne 32589
intro 32590
gen 32591
intro 32592
imp 819 1102
spec 32594 1 2711
imp 136 201
imp 29079 32596
spec 32038 5 32039
spec 32597 17 32598
mp 329 32599 2711
= 184 406
imp 32601 89
all 32602
imp 32603 89
= 488 6
imp 32605 89
all 32606
imp 32607 89
imp 32608 136
spec 264 5 2711
spec 32609 17 32610
mp 32604 32611 2711
mp 965 32600 32612
mp 608 32595 32613
intro 32614
gen 32615
mp 31994 32593 32616
intro 32617
gen 32618
intro 32619
gen 32620
mp 32013 32049 32621
mp 31995 32010 32622
mp 1103 31992 32623
intro 32624
spec 1092 1 2711
mp 207 32626 2711
mp 1090 32627 2711
intro 32628
dne 32629
mp 206 2711 32630
intro 32631
mp 207 32632 4333
intro 32633
dne 32634
intro 32635
gen 32636
mp 1095 32625 32637
intro 32638
= 0 1089
spec 9932 1089 9933
mp 31793 32641 31806
= 1 377
refl 1089
law 32644
subst 32643 1089 0 2711 32645
mp 32640 32642 32646
intro 32647
intro 32648
gen 32649
mp 1093 32639 32650
intro 32651
imp 1026 275
imp 275 1026
imp 32654 89
imp 32653 32655
= 59 6664
imp 32657 89
all 32658
imp 32659 89
imp 32660 518
imp 518 32660
imp 32662 89
imp 32661 32663
imp 32664 89
imp 32399 32665
imp 32071 668
imp 668 32071
imp 32668 89
imp 32667 32669
imp 32670 89
imp 1063 32671
all 32672
spec 1075 5 2711
spec 32673 17 32674
spec 32666 1 32675
mp 1079 32676 2711
mp 32653 2711 2711
intro 32678
intro 32679
mp 32656 32677 32680
intro 32681
dne 32682
subst 308 69 2108 9024 2711
mp 1026 32683 32684
intro 32685
mp 1080 2711 32686
subst 31681 69 2108 9024 31683
= 70 163
imp 32689 89
all 32690
imp 32691 89
imp 32059 32692
spec 563 1 2711
spec 562 5 32694
spec 32693 17 32695
mp 275 32696 2711
subst 308 2108 69 32688 32697
intro 32698
mp 1081 32687 32699
intro 32700
intro 32701
gen 32702
gen 32703
gen 32704
mp 1088 32652 32705
intro 32706
* 17 51
spec 53 17 2711
= 59 163
imp 32710 89
all 32711
imp 32712 89
imp 518 1048
imp 275 32714
all 32715
imp 32716 89
imp 1044 32717
imp 32718 89
imp 32719 89
imp 97 32720
imp 32721 89
= 55 127
imp 32723 89
all 32724
imp 32725 89
imp 668 1048
imp 518 32727
all 32728
imp 32729 89
imp 32726 32730
imp 32731 89
imp 32732 89
imp 1044 32733
imp 32734 89
= 59 872
imp 32736 89
all 32737
imp 32738 89
* 142 51
= 59 32740
imp 32741 89
all 32742
imp 32743 89
imp 32739 32744
imp 32071 32745
imp 32735 32746
= 55 142
imp 32748 89
all 32749
imp 32750 89
imp 791 1048
imp 668 32752
all 32753
imp 32754 89
imp 32751 32755
imp 32756 89
imp 32757 89
imp 32726 32758
imp 32759 89
= 59 32708
imp 32761 89
all 32762
imp 32763 89
imp 1021 32764
imp 1026 32765
imp 32760 32766
all 32767
imp 1002 668
imp 791 32769
all 32770
imp 32771 89
imp 993 32772
imp 32773 89
imp 32774 89
imp 997 32775
imp 32776 89
imp 1016 1026
imp 1021 32778
imp 32777 32779
all 32780
all 32781
spec 1033 1 2711
spec 1032 5 32783
spec 32782 51 32784
spec 32768 17 32785
spec 32747 1 32786
spec 1059 1 2711
spec 1058 5 32788
mp 1063 32789 2711
mp 32722 32787 32790
= 7029 70
spec 32711 17 2711
subst 32303 70 7029 9109 32305
mp 32792 32793 32794
intro 32795
mp 32713 32791 32796
mp 1067 32797 2711
subst 308 32708 17 32709 32798
intro 32799
mp 1068 2711 32800
= 70 751
imp 32802 89
all 32803
imp 32804 89
imp 32494 32805
spec 562 17 32694
spec 32806 5 32807
mp 518 32808 2711
intro 32809
mp 1069 32801 32810
intro 32811
intro 32812
gen 32813
gen 32814
gen 32815
mp 1076 32707 32816
intro 32817
spec 97 5 2711
mp 1044 2711 32819
mp 97 2711 32547
spec 1036 1 2711
spec 1035 51 32822
imp 668 1061
spec 32824 1 2711
mp 518 32825 2711
mp 275 32826 2711
mp 276 32823 32827
intro 32828
intro 32829
gen 32830
mp 1051 32821 32831
intro 32832
mp 1054 32820 32833
intro 32834
intro 32835
gen 32836
gen 32837
mp 1060 32818 32838
intro 32839
spec 92 5 2711
subst 350 5 1 2711 32841
intro 32842
gen 32843
gen 32844
mp 1037 32840 32845
intro 32846
= 59 6707
imp 32848 89
all 32849
imp 32850 89
= 59 6647
imp 32852 89
all 32853
imp 32854 89
= 59 7934
imp 32856 89
all 32857
imp 32858 89
= 59 6654
imp 32860 89
all 32861
imp 32862 89
imp 32863 275
imp 32859 32864
all 32865
imp 32866 89
imp 32855 32867
imp 32868 89
imp 32869 89
imp 32851 32870
imp 32871 89
imp 32872 89
all 32873
= 59 3584
imp 32875 89
all 32876
imp 32877 89
imp 32878 669
all 32879
imp 32880 89
imp 275 32881
imp 32882 89
imp 32883 89
imp 32859 32884
imp 32885 89
imp 32886 89
all 32887
imp 32888 89
spec 973 6845 2711
spec 32889 2104 32890
= 70 6664
imp 32892 89
all 32893
imp 32894 89
= 342 6647
imp 32896 89
all 32897
imp 32898 89
= 342 6707
imp 32900 89
all 32901
imp 32902 89
mp 32869 2711 2711
intro 32904
intro 32905
mp 32871 2711 32906
intro 32907
dne 32908
mp 32866 2711 2711
intro 32910
intro 32911
mp 32868 32909 32912
intro 32913
dne 32914
spec 32865 17 32915
= 1012 1012
spec 32901 717 2711
refl 1012
law 32919
mp 32917 32918 32920
intro 32921
mp 32903 32916 32922
= 1017 1017
spec 32897 142 2711
refl 1017
law 32926
mp 32924 32925 32927
intro 32928
mp 32899 32923 32929
= 342 5989
imp 32931 89
all 32932
imp 32933 89
= 70 5989
imp 32935 89
all 32936
imp 32937 89
imp 350 32484
imp 778 32939
= 720 17
imp 32941 89
all 32942
imp 32943 89
= 720 5
imp 32945 89
all 32946
imp 32947 89
imp 308 32948
imp 32944 32949
all 32950
spec 354 17 2711
spec 32951 5 32952
spec 32940 6664 32953
= 342 6654
imp 32955 89
all 32956
imp 32957 89
= 342 7934
imp 32959 89
all 32960
imp 32961 89
= 59 8377
imp 32963 89
all 32964
imp 32965 89
imp 32966 518
imp 32878 32967
= 70 6654
imp 32969 89
all 32970
imp 32971 89
all 32968
imp 32973 89
imp 32972 32974
= 70 7934
imp 32976 89
all 32977
imp 32978 89
imp 32975 89
imp 32980 89
imp 32979 32981
mp 32980 2711 2711
intro 32983
intro 32984
mp 32982 2711 32985
intro 32986
dne 32987
mp 32973 2711 2711
intro 32989
intro 32990
mp 32975 32988 32991
intro 32992
dne 32993
spec 32968 17 32994
mp 32962 32995 2711
mp 32958 32996 2711
mp 346 32954 32997
= 59 6110
imp 32999 89
all 33000
imp 33001 89
= 6909 2126
imp 33003 89
all 33004
imp 33005 89
imp 308 33006
all 33007
spec 982 127 2711
spec 33008 1 33009
spec 32081 142 33010
= 59 1265
imp 33012 89
all 33013
imp 33014 89
= 59 1261
imp 33016 89
all 33017
imp 33018 89
imp 33015 1002
imp 33019 33020
= 720 998
imp 33022 89
all 33023
imp 33024 89
all 33021
imp 33026 89
imp 33025 33027
= 720 1265
imp 33029 89
all 33030
imp 33031 89
imp 33028 89
imp 33033 89
imp 33032 33034
mp 33033 2711 2711
intro 33036
intro 33037
mp 33035 2711 33038
intro 33039
dne 33040
mp 33026 2711 2711
intro 33042
intro 33043
mp 33028 33041 33044
intro 33045
dne 33046
spec 33021 1 33047
= 6668 7934
imp 33049 89
all 33050
imp 33051 89
imp 32080 308
imp 1560 33053
imp 33006 308
imp 1406 33055
all 33056
spec 988 127 2711
spec 33057 1 33058
spec 33054 998 33059
mp 1160 33060 2711
= 1 751
refl 342
law 33063
subst 33062 342 5 2711 33064
mp 32979 2711 2711
intro 33066
intro 33067
mp 32982 2711 33068
intro 33069
dne 33070
subst 32878 5 342 33065 33071
mp 33052 33061 33072
mp 33015 33048 33073
= 6668 6654
imp 33075 89
all 33076
imp 33077 89
spec 33054 717 33059
mp 1160 33079 2711
mp 32972 2711 2711
intro 33081
intro 33082
mp 32975 32988 33083
intro 33084
dne 33085
subst 32966 5 342 33065 33086
mp 33078 33080 33087
mp 1002 33074 33088
mp 791 33011 33089
subst 33002 342 5 2711 33090
mp 32938 32998 33091
mp 32934 2711 33092
intro 33093
gen 33094
mp 349 32930 33095
intro 33096
dne 33097
mp 32895 2711 33098
intro 33099
gen 33100
mp 32874 32891 33101
intro 33102
dne 33103
mp 1026 2711 33104
intro 33105
= 1 1022
= 6747 0
spec 49 17 2711
subst 33108 0 5 9501 33109
refl 2108
law 33111
subst 33107 2108 0 33110 33112
spec 102 1 2711
subst 308 0 2108 33113 33114
mp 1026 2711 33115
intro 33116
mp 310 33106 33117
intro 33118
dne 33119
intro 33120
intro 33121
intro 33122
gen 33123
gen 33124
gen 33125
gen 33126
gen 33127
mp 1034 32847 33128
intro 33129
spec 344 1 2711
= 142 208
imp 33132 89
all 33133
spec 213 127 2711
mp 1160 33135 2711
= 163 17
* 163 208
= 33138 235
* 161 208
* 127 208
= 33140 33141
= 161 127
imp 33142 33143
* 1234 208
= 33145 236
= 1234 5
imp 33146 33147
all 33148
spec 244 163 2711
spec 33149 17 33150
spec 33144 1 33151
= 2646 342
* 161 717
= 33154 1
* 872 5
* 1981 17
= 33157 1
subst 33158 161 1017 7062 2711
= 1 33157
* 6664 5
* 5989 17
= 33162 1
* 142 1012
= 33164 1
* 2104 142
spec 6857 142 6863
= 33154 3544
refl 9107
law 33169
subst 33168 163 2104 6869 33170
= 1 33154
spec 6875 142 6876
subst 33172 9107 9096 33173 33170
subst 33165 9107 33166 33171 33174
subst 33165 33166 8861 33167 33175
* 127 751
* 142 1138
= 33178 753
refl 33177
law 33180
subst 33179 751 6845 6929 33181
spec 6955 5 6956
subst 33163 33177 9096 33182 33183
subst 33163 9096 8861 33176 33184
= 33157 7029
refl 33156
law 33187
subst 33186 872 6664 6961 33188
subst 33158 33161 8861 33185 33189
subst 33160 33156 8861 33190 33188
subst 33155 33166 8861 33167 33171
subst 33155 8861 33156 33191 33192
subst 33155 33156 1017 33159 33193
subst 33153 142 208 2711 33194
mp 33139 33152 33195
mp 33137 2711 33196
intro 33197
gen 33198
mp 33134 33136 33199
intro 33200
dne 33201
mp 305 33131 33202
intro 33203
mp 346 2711 33204
intro 33205
gen 33206
mp 978 2711 33207
intro 33208
dne 33209
intro 33210
intro 33211
gen 33212
gen 33213
gen 33214
mp 989 33130 33215
intro 33216
= 6687 161
imp 33218 89
all 33219
imp 33220 89
spec 33219 1 2711
= 33156 1
* 142 163
= 33224 753
refl 9029
law 33226
subst 33225 70 5 2711 33227
= 1 33224
= 33224 1
* 127 7029
= 17936 1
= 17942 59
refl 31672
law 33234
subst 33233 820 1022 6682 33235
* 6747 17
spec 9152 17 9153
* 342 17
= 17950 6747
refl 33239
law 33241
subst 33240 342 6747 9145 33242
= 1 17950
spec 6670 17 9161
subst 33244 33239 33231 33245 33242
subst 33232 33239 33237 33243 33246
subst 33232 33237 31672 33238 33247
subst 33232 31672 8843 33236 33248
subst 33225 70 7029 9109 33227
subst 33230 33231 8843 33249 33250
subst 33229 9029 8843 33251 33227
= 33161 1
= 33177 342
refl 9016
law 33255
subst 33254 342 6747 9145 33256
spec 6667 1 6673
subst 33253 9016 9094 33257 33258
subst 33253 9094 8843 9118 33259
= 33156 64
refl 975
law 33262
subst 33261 820 1022 6682 33263
subst 33223 8961 8843 33260 33264
subst 33223 8843 9029 33252 33265
subst 33223 9029 163 33228 33266
mp 976 33222 33267
intro 33268
mp 33221 2711 33269
intro 33270
gen 33271
mp 307 2711 33272
intro 33273
dne 33274
intro 33275
gen 33276
gen 33277
gen 33278
mp 983 33217 33279
intro 33280
imp 791 669
all 33282
imp 33283 89
imp 275 33284
imp 33285 89
imp 33286 89
imp 668 33287
imp 33288 89
imp 33289 89
all 33290
imp 33291 89
imp 9778 33292
imp 1230 968
all 33294
spec 971 5 2711
spec 33295 5 33296
spec 33293 1 33297
mp 9774 33298 9814
gen 33299
gen 33300
mp 974 33281 33301
intro 33302
= 25 406
imp 33304 89
all 33305
imp 33306 89
imp 33307 968
all 33308
all 33309
imp 971 33310
all 33311
imp 9688 968
all 33313
all 33314
ind 971
imp 518 570
all 33317
imp 33318 89
imp 92 33319
imp 33320 89
imp 33321 89
imp 275 33322
imp 33323 89
spec 966 1 2711
= 70 17
imp 33326 89
all 33327
imp 33328 89
imp 518 518
imp 275 33330
all 33331
imp 33332 89
imp 33329 33333
imp 33334 89
imp 33335 89
imp 308 33336
imp 33337 89
spec 568 5 2711
mp 9688 33339 2711
subst 523 5 0 33340 9500
spec 578 1 2711
subst 33338 0 5 33341 33342
mp 33324 33325 33343
intro 33344
intro 33345
gen 33346
gen 33347
mp 33315 33316 33348
imp 623 278
= 630 17
imp 33351 89
all 33352
imp 33353 89
imp 33354 89
imp 608 33355
imp 33356 89
imp 629 33357
imp 33358 89
imp 33350 33359
imp 33360 89
imp 33361 89
all 33362
spec 663 1 2711
spec 662 5 33364
imp 955 89
all 33366
imp 33367 89
imp 808 89
all 33369
= 8 142
imp 33371 89
all 33372
imp 33373 89
= 25 717
imp 33375 89
all 33376
imp 33377 89
imp 33378 968
= 25 998
imp 33380 89
all 33381
imp 33382 89
imp 33383 968
all 33384
spec 33385 1 2711
spec 33379 17 33386
= 7 446
imp 33388 89
all 33389
imp 33390 89
spec 264 1 2711
spec 263 127 33392
= 128 446
imp 33394 89
all 33395
imp 33396 89
imp 9724 201
imp 935 33398
spec 32038 17 32039
spec 33399 406 33400
mp 33358 2711 2711
intro 33402
intro 33403
mp 33360 2711 33404
intro 33405
dne 33406
mp 629 33407 31754
mp 608 2711 2711
intro 33409
intro 33410
mp 33356 33408 33411
intro 33412
dne 33413
mp 608 33401 33414
mp 33397 33415 2711
mp 33391 33393 33416
mp 33374 33387 33417
imp 1002 792
all 33419
imp 33420 89
imp 668 33421
imp 33422 89
imp 33423 89
imp 791 33424
imp 33425 89
imp 33426 89
all 33427
imp 33428 89
spec 33427 1 2711
= 17 127
imp 1553 33431
+ 720 127
= 33433 142
imp 33434 89
all 33435
imp 33436 89
imp 33437 89
imp 871 33438
imp 33439 89
imp 31728 33440
imp 33441 89
imp 33432 33442
imp 33443 89
imp 1002 275
imp 668 33445
all 33446
imp 33447 89
imp 791 33448
imp 33449 89
imp 33450 89
imp 518 33451
imp 33452 89
imp 33453 33426
imp 33444 33454
imp 1405 23976
= 246 998
imp 33457 89
all 33458
imp 33459 89
= 184 998
imp 33461 89
all 33462
imp 33463 89
+ 2610 17
= 33465 717
imp 33466 89
all 33467
imp 33468 89
imp 33469 89
imp 33464 33470
imp 33471 89
imp 33460 33472
imp 33473 89
imp 33456 33474
imp 33475 89
imp 33015 275
imp 518 33477
all 33478
imp 33479 89
imp 1002 33480
imp 33481 89
imp 33482 89
imp 275 33483
imp 33484 89
imp 33015 33445
all 33486
imp 33487 89
imp 791 33488
imp 33489 89
imp 33490 89
imp 1002 33491
imp 33492 89
imp 33485 33493
imp 33476 33494
all 33495
imp 1815 926
= 246 1265
imp 33498 89
all 33499
imp 33500 89
= 184 1265
imp 33502 89
all 33503
imp 33504 89
+ 2614 17
= 33506 127
imp 33507 89
all 33508
imp 33509 89
imp 33510 89
imp 33505 33511
imp 33512 89
imp 33501 33513
imp 33514 89
imp 33497 33515
imp 33516 89
imp 33019 275
imp 518 33518
all 33519
imp 33520 89
imp 33015 33521
imp 33522 89
imp 33523 89
imp 275 33524
imp 33525 89
imp 33019 678
all 33527
imp 33528 89
imp 518 33529
imp 33530 89
imp 33531 89
imp 33015 33532
imp 33533 89
imp 33526 33534
imp 33517 33535
all 33536
all 33537
spec 960 127 2711
spec 33538 17 33539
spec 33496 5 33540
spec 33455 1 33541
mp 947 33542 2711
mp 808 33543 2711
mp 955 33430 33544
intro 33545
mp 33429 2711 33546
intro 33547
gen 33548
mp 33370 33418 33549
intro 33550
dne 33551
mp 33368 2711 33552
intro 33553
gen 33554
mp 33363 33365 33555
intro 33556
dne 33557
mp 968 2711 33558
intro 33559
subst 33338 0 5 9501 33342
mp 33324 33325 33561
intro 33562
mp 968 2711 33563
intro 33564
mp 310 33560 33565
intro 33566
dne 33567
intro 33568
gen 33569
gen 33570
intro 33571
gen 33572
mp 33312 33349 33573
mp 972 33303 33574
intro 33575
imp 791 33445
all 33577
imp 33578 89
imp 791 33579
imp 33580 89
imp 33581 89
imp 668 33582
imp 33583 89
imp 33584 33426
imp 1002 669
all 33586
imp 33587 89
imp 275 33588
imp 33589 89
imp 33590 89
imp 791 33591
imp 33592 89
imp 518 33445
all 33594
imp 33595 89
imp 791 33596
imp 33597 89
imp 33598 89
imp 275 33599
imp 33600 89
imp 33593 33601
all 33602
spec 689 17 2711
spec 33603 127 33604
spec 33585 1 33605
+ 142 720
= 729 33607
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
all 33612
imp 33613 89
+ 142 2126
+ 717 2610
= 33615 33616
imp 33617 89
all 33618
imp 33619 89
imp 33620 89
all 33621
imp 33622 89
imp 33453 33584
imp 33623 33624
+ 717 1934
+ 127 2614
= 33626 33627
imp 33628 89
all 33629
imp 33630 89
imp 33631 89
all 33632
imp 33633 89
imp 791 33477
all 33635
imp 33636 89
imp 1002 33637
imp 33638 89
imp 33639 89
imp 668 33640
imp 33641 89
imp 33642 33485
imp 33634 33643
all 33644
+ 142 1279
+ 127 6100
= 33646 33647
imp 33648 89
all 33649
imp 33650 89
imp 33651 89
all 33652
imp 33653 89
imp 668 33518
all 33655
imp 33656 89
imp 33015 33657
imp 33658 89
imp 33659 89
imp 518 33660
imp 33661 89
imp 33662 33526
imp 33654 33663
all 33664
all 33665
spec 813 127 2711
spec 33666 5 33667
spec 33645 17 33668
spec 33625 1 33669
imp 1553 624
+ 720 5
= 33672 142
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
imp 881 33677
imp 33678 89
imp 31728 33679
imp 33680 89
imp 33671 33681
imp 33682 89
+ 17 2126
= 33684 33616
imp 33685 89
all 33686
imp 33687 89
imp 33688 89
all 33689
imp 33690 89
imp 33683 33691
imp 309 9494
= 648 717
imp 33694 89
all 33695
imp 33696 89
imp 33697 89
imp 329 33698
imp 33699 89
imp 250 33700
imp 33701 89
imp 33693 33702
imp 33703 89
+ 998 342
= 705 33705
imp 33706 89
all 33707
imp 33708 89
imp 33709 89
all 33710
imp 33711 89
imp 33704 33712
all 33713
spec 923 17 2711
spec 33714 127 33715
spec 33692 5 33716
mp 947 33717 2711
mp 33614 33670 33718
mp 808 33719 2711
mp 800 33606 33720
intro 33721
intro 33722
gen 33723
gen 33724
gen 33725
gen 33726
mp 961 33576 33727
intro 33728
imp 623 206
+ 163 1
= 33731 142
imp 33732 89
imp 819 33733
imp 33734 89
imp 33735 89
all 33736
imp 33737 89
imp 629 33738
imp 33739 89
imp 33730 33740
imp 33741 89
imp 33742 89
all 33743
= 609 717
imp 33745 89
imp 608 33746
imp 33747 89
imp 33748 89
all 33749
imp 33750 89
imp 250 33751
imp 33752 89
imp 838 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
spec 846 17 2711
spec 33758 5 33759
+ 717 753
= 752 33761
imp 33762 89
all 33763
imp 33764 89
imp 33765 89
all 33766
imp 33767 89
spec 33766 1 2711
+ 5 70
+ 127 11053
= 33770 33771
spec 915 0 2711
= 705 1
+ 163 17
= 33775 1
+ 142 1357
= 1 33777
= 33777 1
= 33777 143
refl 33771
law 33781
subst 33780 11053 0 11062 33782
subst 33779 9540 127 30995 33783
subst 33778 33771 127 33784 33782
= 5 127
imp 623 33786
+ 342 17
= 33788 142
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
imp 29079 33793
imp 33794 89
imp 629 33795
imp 33796 89
imp 33787 33797
imp 33798 89
imp 925 309
= 162 717
imp 33801 89
imp 881 33802
imp 33803 89
imp 33804 89
all 33805
imp 33806 89
imp 931 33807
imp 33808 89
imp 33800 33809
imp 33810 89
imp 925 9494
+ 753 5
= 33813 717
imp 33814 89
all 33815
imp 33816 89
imp 33817 89
imp 819 33818
imp 33819 89
imp 931 33820
imp 33821 89
imp 33812 33822
imp 33823 89
imp 33824 33732
imp 33811 33825
imp 1553 309
+ 1138 1
= 33828 998
imp 33829 89
imp 32098 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 31728 33835
imp 33836 89
imp 33827 33837
imp 33838 89
imp 1553 2799
= 33672 998
imp 33841 89
all 33842
imp 33843 89
imp 33844 89
imp 881 33845
imp 33846 89
imp 31728 33847
imp 33848 89
imp 33840 33849
imp 33850 89
imp 33851 883
imp 33839 33852
all 33853
= 821 1265
imp 33855 89
imp 819 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 629 33861
imp 33862 89
imp 815 33863
imp 33864 89
imp 623 2776
= 630 1265
imp 33867 89
all 33868
imp 33869 89
imp 33870 89
imp 608 33871
imp 33872 89
imp 629 33873
imp 33874 89
imp 33866 33875
imp 33876 89
= 609 998
imp 33877 33878
imp 33865 33879
all 33880
all 33881
spec 911 127 2711
spec 33882 17 33883
spec 33854 1 33884
spec 33826 5 33885
mp 33742 33886 2711
mp 33799 33887 2711
subst 33776 127 33771 33785 33888
+ 7029 5
= 1 33775
= 33775 42
refl 648
law 33893
subst 33892 70 7029 9109 33894
subst 33891 648 33890 33895 33894
+ 5 7029
spec 7572 7029 7573
= 705 25
refl 33770
law 33900
subst 33899 70 7029 9109 33901
subst 33774 33897 33890 33898 33902
subst 33774 33890 648 33896 33903
subst 33774 648 33771 33889 33904
mp 33772 33773 33905
intro 33906
mp 917 33769 33907
intro 33908
mp 33768 2711 33909
intro 33910
gen 33911
mp 33744 33760 33912
intro 33913
dne 33914
intro 33915
gen 33916
gen 33917
gen 33918
mp 924 33729 33919
intro 33920
imp 925 623
+ 872 1
= 33923 717
imp 33924 89
imp 881 33925
imp 33926 89
imp 33927 89
all 33928
imp 33929 89
imp 931 33930
imp 33931 89
imp 33922 33932
imp 33933 89
imp 33824 825
imp 33934 33935
imp 931 33936
imp 33851 886
imp 33839 33938
imp 31728 33939
all 33940
imp 33878 89
imp 608 33942
imp 33943 89
imp 33877 33944
imp 33865 33945
imp 629 33946
all 33947
all 33948
spec 905 127 2711
spec 33949 17 33950
spec 33941 5 33951
spec 33937 1 33952
mp 629 33953 31754
mp 832 33954 2711
mp 641 33955 2711
mp 610 2711 2711
intro 33957
intro 33958
mp 612 33956 33959
intro 33960
dne 33961
mp 610 2711 33962
intro 33963
+ 820 5
= 33965 1
mp 625 2711 2711
intro 33967
intro 33968
mp 640 2711 33969
intro 33970
dne 33971
mp 623 33972 2711
= 33965 13
spec 49 5 2711
= 820 7029
subst 33976 17 0 2711 31683
subst 32157 7894 0 33975 33977
refl 609
law 33979
subst 33974 69 0 33978 33980
subst 33966 2 1 9859 33981
subst 33966 1 127 33973 33982
mp 610 2711 33983
intro 33984
mp 984 33964 33985
intro 33986
dne 33987
intro 33988
intro 33989
gen 33990
gen 33991
gen 33992
gen 33993
mp 912 33921 33994
intro 33995
mp 829 2711 2711
intro 33997
intro 33998
mp 831 2711 33999
intro 34000
dne 34001
mp 629 34002 2711
= 33965 142
imp 34004 89
imp 935 34005
imp 34006 89
= 936 717
imp 34008 89
all 34009
imp 34010 89
imp 34011 89
imp 935 34012
imp 34013 89
imp 871 34009
imp 34015 89
+ 1981 1
= 34017 998
imp 34018 89
imp 32098 34019
imp 34020 89
imp 27973 1219
+ 872 5
= 34023 717
imp 34024 89
imp 32094 34025
imp 34026 89
= 488 998
imp 34028 89
all 34029
imp 34030 89
+ 1981 17
= 34032 998
imp 34033 89
imp 34031 34034
imp 34035 89
+ 718 1
= 34037 998
imp 34038 89
imp 32098 34039
imp 34040 89
imp 29689 889
imp 34042 89
imp 34041 34043
imp 34036 34044
= 447 1265
imp 34046 89
all 34047
imp 34048 89
+ 1451 127
= 34050 1265
imp 34051 89
imp 34049 34052
imp 34053 89
= 7 1265
imp 34055 89
all 34056
imp 34057 89
+ 2126 1
= 34059 1265
imp 34060 89
imp 34058 34061
imp 34062 89
= 717 5
imp 27973 89
imp 34064 34065
imp 34066 89
imp 34063 34067
imp 34054 34068
all 34069
= 488 1261
imp 34071 89
all 34072
imp 34073 89
+ 1979 17
= 34075 1261
imp 34076 89
imp 34074 34077
imp 34078 89
= 7 1261
imp 34080 89
all 34081
imp 34082 89
+ 1934 1
= 34084 1261
imp 34085 89
imp 34083 34086
imp 34087 89
= 998 5
imp 34089 889
imp 34090 89
imp 34088 34091
imp 34079 34092
all 34093
all 34094
= 488 1383
imp 34096 89
all 34097
imp 34098 89
+ 6255 17
= 34100 1383
imp 34101 89
imp 34099 34102
imp 34103 89
= 7 1383
imp 34105 89
all 34106
imp 34107 89
+ 1279 1
= 34109 1383
imp 34110 89
imp 34108 34111
imp 34112 89
imp 34113 891
imp 34104 34114
all 34115
all 34116
all 34117
= 873 1974
imp 34119 89
imp 871 34120
imp 34121 89
= 882 1974
imp 34123 89
imp 881 34124
imp 34125 89
imp 34126 891
imp 34122 34127
all 34128
all 34129
all 34130
all 34131
spec 898 717 2711
spec 34132 142 34133
spec 34118 127 34134
spec 34095 5 34135
spec 34070 1 34136
spec 34045 17 34137
mp 34027 34138 2711
mp 34016 34139 2711
mp 926 2711 2711
intro 34141
intro 34142
mp 34022 34140 34143
intro 34144
dne 34145
subst 34021 5 17 34146 2711
intro 34147
mp 871 2711 2711
mp 34008 34149 2711
intro 34150
mp 34016 34148 34151
mp 877 2711 34152
intro 34153
gen 34154
mp 34010 2711 34155
intro 34156
dne 34157
intro 34158
mp 34011 2711 2711
intro 34160
intro 34161
mp 34013 2711 34162
intro 34163
dne 34164
mp 34011 34159 34165
intro 34166
mp 935 2711 2711
intro 34168
intro 34169
mp 34013 2711 34170
intro 34171
dne 34172
mp 935 34167 34173
intro 34174
imp 925 23976
imp 931 34014
imp 34177 89
imp 34176 34178
mp 34177 2711 2711
intro 34180
intro 34181
mp 34179 2711 34182
intro 34183
dne 34184
mp 931 34185 2711
mp 34014 34175 34186
intro 34187
mp 822 2711 2711
intro 34189
intro 34190
mp 824 2711 34191
intro 34192
dne 34193
mp 822 34188 34194
intro 34195
mp 819 2711 2711
intro 34197
intro 34198
mp 824 2711 34199
intro 34200
dne 34201
mp 819 34196 34202
intro 34203
mp 825 34204 2711
mp 34007 2711 34205
intro 34206
gen 34207
mp 827 34003 34208
intro 34209
dne 34210
intro 34211
intro 34212
intro 34213
gen 34214
gen 34215
gen 34216
gen 34217
mp 906 33996 34218
intro 34219
= 717 208
imp 34221 89
all 34222
spec 580 142 2711
= 246 406
imp 34225 89
all 34226
imp 34227 89
= 246 446
imp 34229 89
all 34230
imp 34231 89
= 447 5
imp 34233 89
all 34234
imp 34235 89
imp 34236 254
imp 34232 34237
spec 30916 183 30917
spec 34238 142 34239
imp 112 585
spec 190 0 2711
spec 34241 17 34242
mp 9891 34243 30947
mp 34228 34240 34244
intro 34149
intro 34246
mp 876 2711 34247
intro 34248
dne 34249
mp 871 34245 34250
mp 31728 34224 34251
= 142 17
imp 887 89
imp 34253 34254
imp 34255 89
= 447 6
imp 34257 89
all 34258
imp 34259 89
* 208 142
+ 34261 127
= 34262 998
imp 34263 89
imp 34260 34264
imp 34265 89
* 208 17
+ 34267 5
= 34268 998
imp 34269 89
imp 188 34270
imp 34271 89
imp 30513 24614
imp 24536 34273
spec 229 142 2711
spec 34274 17 34275
= 488 183
imp 34277 89
all 34278
imp 34279 89
* 6 127
+ 34281 17
= 34282 1265
+ 58 142
= 34284 1265
imp 34285 33374
imp 34283 34286
imp 34280 34287
= 447 406
imp 34289 89
all 34290
imp 34291 89
* 183 5
+ 34293 127
= 34294 1261
* 183 1
+ 34296 717
= 34297 1261
imp 34298 219
imp 34295 34299
imp 34292 34300
all 34301
= 27304 446
imp 34303 89
all 34304
imp 34305 89
* 406 5
+ 34307 142
= 34308 1383
+ 591 17
= 34310 1383
imp 34311 219
imp 34309 34312
imp 34306 34313
all 34314
all 34315
= 854 1974
= 857 1974
imp 34318 219
imp 34317 34319
imp 852 34320
all 34321
all 34322
all 34323
= 854 1973
= 857 1973
imp 34326 219
imp 34325 34327
imp 852 34328
all 34329
all 34330
all 34331
all 34332
spec 866 998 2711
spec 34333 1 34334
spec 34324 5 34335
spec 34316 127 34336
spec 34302 17 34337
spec 34288 142 34338
mp 188 34339 2711
mp 34269 34340 2711
mp 34263 34341 2711
mp 9800 34276 34342
= 27304 183
imp 34344 89
all 34345
imp 34346 89
* 6 717
+ 34348 142
= 34349 1265
+ 58 17
= 34351 1265
imp 34352 30513
imp 34350 34353
imp 34347 34354
= 27316 406
imp 34356 89
all 34357
imp 34358 89
+ 34293 717
= 34360 1261
+ 34296 127
= 34362 1261
imp 34363 219
imp 34361 34364
imp 34359 34365
all 34366
= 27331 446
imp 34368 89
all 34369
imp 34370 89
+ 34307 998
= 34372 1383
imp 34373 34312
imp 34371 34374
all 34375
all 34376
spec 34324 127 34335
spec 34377 5 34378
spec 34367 142 34379
spec 34355 17 34380
mp 34260 34381 2711
mp 34263 34382 2711
mp 34269 34383 2711
mp 27868 34343 34384
mp 34253 2711 34385
+ 34261 5
= 34262 34387
= 8170 42
imp 34389 34253
= 22628 13
imp 34391 34064
all 34392
spec 46 127 2711
spec 34393 5 34394
spec 34390 34261 34395
= 34349 1
= 34282 34351
subst 2799 142 17 34385 2801
refl 34268
law 34400
subst 34398 17 142 34399 34401
= 1 34282
subst 34403 34268 998 2711 34401
subst 25449 34268 34387 34402 34404
subst 34397 998 34387 34405 2711
mp 34388 34396 34406
mp 887 34386 34407
intro 34408
intro 34409
mp 34269 2711 2711
intro 34411
intro 34412
mp 34271 2711 34413
intro 34414
dne 34415
mp 34269 34410 34416
intro 34417
mp 188 2711 2711
intro 34419
intro 34420
mp 34271 2711 34421
intro 34422
dne 34423
mp 188 34418 34424
intro 34425
+ 6747 17
= 34427 1265
imp 34428 89
imp 32035 34429
imp 34430 89
subst 34431 717 208 2711 2711
mp 34272 34426 34432
intro 34433
mp 34263 2711 2711
intro 34435
intro 34436
mp 34265 2711 34437
intro 34438
dne 34439
mp 34263 34434 34440
intro 34441
mp 34260 2711 2711
intro 34443
intro 34444
mp 34265 2711 34445
intro 34446
dne 34447
mp 34260 34442 34448
intro 34449
= 27304 5
imp 34451 89
all 34452
imp 34453 89
+ 3544 142
= 34455 1265
imp 34456 89
imp 34454 34457
imp 34458 89
subst 34459 717 208 2711 2711
mp 34266 34450 34460
mp 34256 2711 34461
intro 34462
gen 34463
mp 34223 34252 34464
intro 34465
dne 34466
intro 34467
intro 34468
gen 34469
gen 34470
gen 34471
gen 34472
gen 34473
gen 34474
mp 899 34220 34475
intro 34476
* 848 17
+ 34478 142
s 34479
+ 34480 1
= 34481 34479
imp 34482 89
all 34483
imp 34484 89
spec 196 854 2711
* 848 5
+ 34487 127
+ 34488 1
= 34489 34479
imp 34490 89
all 34491
imp 34492 89
= 34481 34488
imp 34494 89
all 34495
imp 34496 89
* 27315 127
+ 34498 717
s 34499
+ 34500 1
* 27315 17
+ 34502 142
= 34501 34503
imp 34504 89
all 34505
imp 34506 89
+ 34503 1
= 34508 5
imp 34509 89
all 34510
imp 34511 89
= 34501 5
imp 34513 89
all 34514
imp 34515 89
imp 34512 34516
imp 34507 34517
* 27330 142
+ 34519 998
s 34520
+ 34521 1
= 34522 17
imp 34523 89
all 34524
imp 34525 89
= 34522 5
imp 34527 89
all 34528
imp 34529 89
imp 123 34530
imp 34526 34531
all 34532
s 854
spec 140 34534 2711
spec 34533 857 34535
spec 34518 854 34536
+ 34478 848
+ 34538 1
= 34539 34488
imp 34540 89
all 34541
imp 34542 89
= 34481 34538
imp 34544 89
all 34545
imp 34546 89
+ 34498 27315
= 34501 34548
imp 34549 89
all 34550
imp 34551 89
+ 34548 1
= 34553 5
imp 34554 89
all 34555
imp 34556 89
imp 34557 34516
imp 34552 34558
+ 853 446
spec 34533 34560 34535
spec 34559 857 34561
+ 34478 446
+ 34563 1
= 34564 34538
imp 34565 89
all 34566
imp 34567 89
= 34481 34563
imp 34569 89
all 34570
imp 34571 89
+ 34498 848
= 34501 34573
imp 34574 89
all 34575
imp 34576 89
+ 34573 1
= 34578 5
imp 34579 89
all 34580
imp 34581 89
imp 34582 34516
imp 34577 34583
+ 853 406
spec 34533 34585 34535
spec 34584 34560 34586
= 34534 34585
= 34480 1
imp 34589 34516
spec 125 34534 2711
spec 34590 34585 34591
= 1 34563
addS 853 127
law 34594
refl 34585
law 34596
subst 34593 34585 34534 34595 34597
mp 34588 34592 34598
mp 34572 34587 34599
+ 34478 1
= 34601 34478
imp 34602 89
all 34603
imp 34604 89
+ 34498 1
= 34606 34498
imp 34607 89
all 34608
imp 34609 89
+ 34498 5
= 34578 34611
imp 34612 89
all 34613
imp 34614 89
imp 34454 34615
imp 34610 34616
+ 34519 1
= 34618 34519
imp 34619 89
all 34620
imp 34621 89
+ 34519 17
+ 34623 1
+ 34519 5
= 34624 34625
imp 34626 89
all 34627
imp 34628 89
imp 123 34629
imp 34622 34630
all 34631
* 27555 717
+ 34633 1
= 34634 127
imp 34635 89
all 34636
imp 34637 89
+ 34633 17
+ 34639 1
= 34640 150
imp 34641 89
all 34642
imp 34643 89
imp 123 34644
imp 34638 34645
all 34646
all 34647
spec 159 853 2711
spec 34648 853 34649
spec 34632 406 34650
spec 34617 446 34651
spec 107 853 2711
mp 34605 34652 34653
mp 852 34654 2711
mp 34568 34600 34655
mp 34547 34562 34656
+ 34487 1
= 34658 34488
imp 34659 89
all 34660
imp 34661 89
= 34539 34487
imp 34663 89
all 34664
imp 34665 89
= 34553 34502
imp 34667 89
all 34668
imp 34669 89
+ 34502 1
= 34671 5
imp 34672 89
all 34673
imp 34674 89
imp 34675 34557
imp 34670 34676
+ 34519 27330
+ 34678 1
= 34679 17
imp 34680 89
all 34681
imp 34682 89
= 34679 5
imp 34684 89
all 34685
imp 34686 89
imp 123 34687
imp 34683 34688
all 34689
spec 140 34560 2711
spec 34690 856 34691
spec 34677 857 34692
* 848 183
+ 34694 1
= 34695 34487
imp 34696 89
all 34697
imp 34698 89
= 34539 34694
imp 34700 89
all 34701
imp 34702 89
* 27315 406
= 34553 34704
imp 34705 89
all 34706
imp 34707 89
+ 34704 1
= 34709 5
imp 34710 89
all 34711
imp 34712 89
imp 34713 34557
imp 34708 34714
* 446 6
spec 34690 34716 34691
spec 34715 856 34717
= 34560 34716
= 34538 1
imp 34720 34557
spec 125 34560 2711
spec 34721 34716 34722
= 1 34694
mulS 446 5
law 34725
refl 34716
law 34727
subst 34724 34716 34560 34726 34728
mp 34719 34723 34729
mp 34703 34718 34730
= 27304 848
imp 34732 89
all 34733
imp 34734 89
= 27316 27315
imp 34736 89
all 34737
imp 34738 89
* 27315 5
= 34709 34740
imp 34741 89
all 34742
imp 34743 89
imp 32035 34744
imp 34739 34745
= 27331 27330
imp 34747 89
all 34748
imp 34749 89
* 27330 17
+ 34751 1
* 27330 5
= 34752 34753
imp 34754 89
all 34755
imp 34756 89
imp 123 34757
imp 34750 34758
all 34759
= 27556 127
imp 34761 89
all 34762
imp 34763 89
= 27562 163
imp 34765 89
all 34766
imp 34767 89
imp 123 34768
imp 34764 34769
all 34770
all 34771
spec 172 446 2711
spec 34772 446 34773
spec 34760 6 34774
spec 34746 1 34775
spec 107 446 2711
mp 34735 34776 34777
mp 201 34778 2711
mp 34699 34731 34779
mp 34666 34693 34780
= 857 857
spec 34660 17 2711
refl 857
law 34784
mp 34782 34783 34785
intro 34786
mp 34662 34781 34787
mp 34543 34657 34788
mp 34497 34537 34789
= 857 854
= 34488 1
imp 34792 34512
spec 125 857 2711
spec 34793 854 34794
= 1 34479
refl 854
law 34797
subst 34796 854 717 2711 34798
subst 34792 717 854 34799 2711
mp 34791 34795 34800
mp 34493 34790 34801
mp 34485 34486 34802
intro 34803
imp 219 89
spec 371 1 2711
spec 370 5 34806
mp 34805 34807 2711
mp 201 34804 34808
intro 34809
dne 34810
intro 34811
intro 34812
intro 34813
gen 34814
gen 34815
gen 34816
gen 34817
gen 34818
gen 34819
mp 867 34477 34820
intro 34821
= 609 142
imp 34823 89
imp 608 34824
imp 34825 89
imp 34826 89
all 34827
imp 34828 89
imp 34829 89
all 34830
imp 34831 89
imp 254 34832
spec 621 5 2711
spec 34833 1 34834
mp 254 34835 9960
imp 33744 89
imp 925 206
imp 886 89
all 34839
imp 34840 89
imp 931 34841
imp 34842 89
imp 34838 34843
imp 34844 89
imp 34845 89
all 34846
imp 34847 89
spec 34846 5 2711
imp 825 33934
imp 886 33839
all 34851
imp 33944 33865
all 34853
all 34854
spec 836 127 2711
spec 34855 17 34856
spec 34852 5 34857
spec 34850 1 34858
mp 613 34859 2711
mp 832 34849 34860
intro 34861
mp 34848 2711 34862
intro 34863
gen 34864
mp 615 2711 34865
intro 34866
dne 34867
mp 34837 2711 34868
intro 34869
gen 34870
mp 618 34836 34871
intro 34872
dne 34873
mp 845 2711 34874
intro 34875
imp 206 1348
+ 32560 1
= 34878 17
imp 34879 89
imp 329 34880
imp 34881 89
imp 34882 89
all 34883
imp 34884 89
imp 254 34885
imp 34886 89
imp 34877 34887
imp 34888 89
spec 843 0 2711
mp 34877 2711 11112
spec 9932 1 9933
mp 254 34892 2711
mp 9641 34893 9488
intro 34894
dne 34895
intro 34896
mp 34886 34891 34897
intro 34898
mp 34889 34890 34899
intro 34900
mp 845 2711 34901
intro 34902
mp 207 34876 34903
intro 34904
dne 34905
gen 34906
gen 34907
mp 847 34822 34908
intro 34909
= 246 183
imp 34911 89
all 34912
imp 34913 89
imp 201 254
imp 34914 34915
spec 30916 208 30917
spec 34916 17 34917
spec 34241 1 34242
mp 112 34919 9816
mp 585 34918 34920
mp 612 2711 33411
intro 34922
dne 34923
mp 608 34921 34924
mp 629 32214 34925
mp 31747 34926 9483
intro 34927
dne 34928
intro 34929
mp 815 2711 34930
spec 826 1 2711
mp 613 34932 2711
intro 34933
intro 34934
mp 829 34931 34935
intro 34936
intro 34937
gen 34938
gen 34939
gen 34940
gen 34941
mp 837 34910 34942
intro 34943
+ 127 69
+ 0 70
= 34945 34946
imp 34947 89
all 34948
imp 34949 89
imp 34950 89
all 34951
imp 34952 89
spec 715 1 2711
spec 714 5 34954
+ 142 69
= 34956 34946
imp 34957 89
all 34958
imp 34959 89
imp 34960 89
all 34961
imp 34962 89
+ 142 70
= 34945 34964
imp 34965 89
all 34966
imp 34967 89
imp 34968 89
all 34969
imp 34970 89
+ 142 163
+ 717 342
= 34972 34973
imp 34974 89
all 34975
imp 34976 89
imp 34977 89
all 34978
imp 34979 89
+ 717 163
+ 17 342
= 34981 34982
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
= 34972 34982
imp 34990 89
all 34991
imp 34992 89
imp 34993 89
all 34994
imp 34995 89
imp 34989 34996
imp 34980 34997
+ 717 751
= 34999 763
imp 35000 89
all 35001
imp 35002 89
imp 35003 89
all 35004
imp 35005 89
= 34999 754
imp 35007 89
all 35008
imp 35009 89
imp 35010 89
all 35011
imp 35012 89
imp 761 35013
imp 35006 35014
all 35015
spec 749 1 2711
spec 748 5 35017
spec 35016 17 35018
spec 34998 0 35019
+ 127 70
= 34956 35021
imp 35022 89
all 35023
imp 35024 89
imp 35025 89
all 35026
imp 35027 89
= 705 34973
imp 35029 89
all 35030
imp 35031 89
imp 35032 89
all 35033
imp 35034 89
imp 34989 35035
spec 773 1 2711
spec 772 17 35037
spec 35036 5 35038
= 70 717
imp 35040 89
all 35041
imp 35042 89
+ 717 2126
+ 17 2610
= 35044 35045
imp 35046 89
all 35047
imp 35048 89
imp 35049 89
all 35050
imp 35051 89
imp 35052 34989
imp 35043 35053
= 342 998
imp 35055 89
all 35056
imp 35057 89
+ 127 1934
+ 17 2614
= 35059 35060
imp 35061 89
all 35062
imp 35063 89
imp 35064 89
all 35065
imp 35066 89
imp 35067 761
imp 35058 35068
all 35069
spec 783 1 2711
spec 782 127 35071
spec 35070 17 35072
spec 35054 5 35073
mp 797 2711 2711
intro 35075
intro 35076
mp 799 2711 35077
intro 35078
dne 35079
mp 668 2711 2711
intro 35081
intro 35082
mp 796 35080 35083
intro 35084
dne 35085
mp 668 35074 35086
mp 728 35087 2711
mp 35028 35039 35088
mp 34971 35020 35089
spec 786 1 2711
spec 785 17 35091
mp 799 2711 32523
intro 35093
dne 35094
mp 518 35092 35095
mp 34963 35090 35096
mp 34953 34955 35097
mp 275 2711 35098
mp 668 2711 35086
imp 1002 518
imp 791 35101
all 35102
imp 35103 89
imp 35043 35104
imp 35105 89
imp 35106 89
imp 32494 35107
mp 35106 2711 2711
intro 35109
intro 35110
mp 35108 2711 35111
intro 35112
dne 35113
mp 35103 2711 2711
intro 35115
intro 35116
mp 35105 35114 35117
intro 35118
dne 35119
spec 35102 1 35120
+ 717 69
= 35122 34946
imp 35123 89
all 35124
imp 35125 89
imp 35126 89
all 35127
imp 35128 89
spec 714 127 34954
= 35122 34964
imp 35131 89
all 35132
imp 35133 89
imp 35134 89
all 35135
imp 35136 89
+ 998 163
= 35138 34973
imp 35139 89
all 35140
imp 35141 89
imp 35142 89
all 35143
imp 35144 89
= 35138 34982
imp 35146 89
all 35147
imp 35148 89
imp 35149 89
all 35150
imp 35151 89
imp 34989 35152
imp 35145 35153
+ 1265 751
= 35155 763
imp 35156 89
all 35157
imp 35158 89
imp 35159 89
all 35160
imp 35161 89
= 35155 754
imp 35163 89
all 35164
imp 35165 89
imp 35166 89
all 35167
imp 35168 89
imp 761 35169
imp 35162 35170
all 35171
spec 748 127 35017
spec 35172 17 35173
spec 35154 0 35174
+ 717 70
= 34956 35176
imp 35177 89
all 35178
imp 35179 89
imp 35180 89
all 35181
imp 35182 89
spec 35036 127 35038
= 70 998
imp 35185 89
all 35186
imp 35187 89
= 33626 35060
imp 35189 89
all 35190
imp 35191 89
imp 35192 89
all 35193
imp 35194 89
imp 35195 34989
imp 35188 35196
= 342 1265
imp 35198 89
all 35199
imp 35200 89
+ 127 1279
+ 17 6100
= 35202 35203
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 35210 761
imp 35201 35211
all 35212
spec 782 142 35071
spec 35213 17 35214
spec 35197 127 35215
mp 791 35216 2711
+ 142 2610
= 35044 35218
imp 35219 89
all 35220
imp 35221 89
imp 35222 89
all 35223
imp 35224 89
+ 998 1934
= 35226 35060
imp 35227 89
all 35228
imp 35229 89
imp 35230 89
all 35231
imp 35232 89
+ 17 1934
+ 998 2614
= 35234 35235
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
all 35240
imp 35241 89
imp 35233 35242
+ 17 1279
= 35244 33647
imp 35245 89
all 35246
imp 35247 89
imp 35248 89
all 35249
imp 35250 89
imp 35210 35251
all 35252
spec 773 142 2711
spec 35253 127 35254
spec 35243 17 35255
mp 35225 35256 2711
mp 33623 35217 35257
mp 35183 35184 35258
mp 35137 35175 35259
mp 518 35092 2711
mp 34963 35260 35261
mp 35129 35130 35262
mp 668 35121 35263
mp 791 35264 2711
intro 35265
intro 35266
gen 35267
mp 802 35100 35268
intro 35269
mp 805 35099 35270
intro 35271
intro 35272
intro 35273
gen 35274
gen 35275
gen 35276
gen 35277
mp 814 34944 35278
intro 35279
+ 0 753
= 752 35281
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
all 35286
imp 35287 89
+ 17 1357
= 35289 706
imp 35290 89
all 35291
imp 35292 89
spec 35286 0 2711
+ 5 11053
= 35295 34946
spec 35291 1 2711
= 35289 1
= 163 1
+ 0 163
= 1 35300
= 35300 1
+ 0 7029
spec 3 7029 2711
= 35300 2
refl 34946
law 35306
subst 35305 70 7029 9109 35307
subst 35302 35303 7029 35304 35308
subst 35301 34946 7029 35309 35307
subst 35299 7029 34946 35310 9109
subst 32303 70 5 2711 32305
subst 888 70 34946 35311 35312
= 35289 25
refl 35295
law 35315
subst 35314 11053 0 11062 35316
subst 35298 9576 5 9582 35317
subst 35298 5 34946 35313 35318
mp 35296 35297 35319
intro 35320
mp 35293 35294 35321
intro 35322
mp 35288 2711 35323
intro 35324
gen 35325
mp 307 2711 35326
intro 35327
dne 35328
intro 35329
gen 35330
gen 35331
mp 787 35280 35332
intro 35333
+ 127 2610
= 33615 35335
imp 35336 89
all 35337
imp 35338 89
imp 35339 89
all 35340
imp 35341 89
+ 142 2614
= 33626 35343
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
all 35348
imp 35349 89
+ 998 1279
+ 717 6100
= 35351 35352
imp 35353 89
all 35354
imp 35355 89
imp 35356 89
all 35357
imp 35358 89
* 1265 820
+ 717 35360
= 35361 35343
imp 35362 89
all 35363
imp 35364 89
spec 35357 69 2711
* 998 69
+ 142 35367
+ 127 6910
= 35368 35369
spec 35363 70 2711
= 35361 1
+ 142 30816
* 1675 17
+ 717 35374
= 35375 1
+ 717 1240
= 35377 1
= 33615 1
+ 127 6909
+ 142 30830
= 35381 1
+ 28805 127
* 1265 163
+ 142 35384
= 1 35385
= 35385 1
+ 127 28805
spec 8171 28805 8172
= 35385 143
= 35384 1
* 998 7029
= 21879 1
* 1 1240
* 5 1675
= 35395 59
refl 35394
law 35397
subst 35396 1240 6895 8024 35398
* 3638 17
* 8524 1
* 5 2614
= 35401 35402
spec 85 998 7414
spec 35403 17 35404
* 2610 17
* 1934 127
= 35407 6747
refl 35406
law 35409
subst 35408 2610 3638 8622 35410
= 1 35407
spec 16105 1 16106
spec 3593 17 35413
subst 35412 35406 35392 35414 35410
subst 35393 35406 35400 35411 35415
subst 35393 35400 35394 35405 35416
subst 35393 35394 28805 35399 35417
= 35384 2614
refl 6910
law 35420
subst 35419 70 7029 9109 35421
subst 35391 35392 28805 35418 35422
refl 35369
law 35424
subst 35390 6910 28805 35423 35425
subst 35387 35388 35383 35389 35426
subst 35386 35369 35383 35427 35425
= 35381 143
= 30830 1
= 27035 1
* 17 3638
* 127 8524
= 35433 1
* 7029 998
spec 9103 998 9104
* 70 998
* 163 1265
= 35438 8004
refl 35437
law 35440
subst 35439 70 7029 9109 35441
= 1 35438
spec 6860 998 9114
subst 35443 35437 35432 35444 35441
subst 35434 35437 35435 35442 35445
subst 35434 35435 28805 35436 35446
* 127 1934
= 35448 342
refl 6897
law 35450
subst 35449 2610 3638 8622 35451
* 127 2614
= 27036 35453
spec 6671 998 6672
spec 35454 1 35455
subst 35431 6897 35432 35452 35456
subst 35431 35432 28805 35447 35457
= 30830 64
refl 6909
law 35460
subst 35459 1240 6895 8024 35461
subst 35430 6896 28805 35458 35462
refl 35380
law 35464
subst 35429 6909 28805 35463 35465
subst 35382 35388 35383 35389 35466
subst 35382 35383 35369 35428 35467
+ 142 64
= 33615 35469
= 1 1675
refl 1240
law 35472
subst 35471 1240 717 2711 35473
refl 721
law 35475
subst 35470 717 1240 35474 35476
subst 35379 35380 35369 35468 35477
subst 35378 721 35369 35478 2711
+ 717 7029
= 35375 35480
refl 35373
law 35482
subst 35481 1240 717 2711 35483
subst 35376 719 35369 35479 35484
* 5 6895
+ 35486 142
= 1 35375
+ 142 35486
= 7602 22628
spec 15 142 2711
spec 35490 35486 35491
= 35375 7602
= 35374 1
* 7924 17
= 35495 1
* 17 7410
* 127 7923
= 35498 1
* 2108 998
spec 9017 998 9018
* 69 998
* 820 1265
= 35503 8004
refl 35502
law 35505
subst 35504 69 2108 9024 35506
= 1 35503
spec 9030 998 9031
subst 35508 35502 35497 35509 35506
subst 35499 35502 35500 35507 35510
subst 35499 35500 35486 35501 35511
* 17 2126
* 127 1927
= 35514 342
refl 35513
law 35516
subst 35515 2126 7410 8605 35517
spec 35454 5 35455
subst 35496 35513 35497 35518 35519
subst 35496 35497 35486 35512 35520
= 35374 7029
refl 30816
law 35523
subst 35522 1240 6895 8024 35524
subst 35494 26515 35486 35521 35525
subst 35493 30816 35486 35526 35483
subst 35376 35489 35487 35492 35527
subst 35488 35373 35487 35528 35483
= 35361 7602
= 35360 1
* 998 2108
* 1265 1022
= 35533 1
* 5 1240
* 17 1675
= 35536 70
refl 35535
law 35538
subst 35537 1240 6895 8024 35539
* 7410 17
* 7923 1
* 17 2614
= 35542 35543
spec 6861 998 6862
spec 35544 17 35545
* 2126 17
* 1927 127
= 35548 6747
refl 35547
law 35550
subst 35549 2126 7410 8605 35551
= 1 35548
* 1927 1
* 1265 70
= 35554 35555
spec 16105 5 16106
spec 35556 17 35557
subst 35553 35547 35532 35558 35551
subst 35534 35547 35541 35552 35559
subst 35534 35541 35535 35546 35560
subst 35534 35535 35486 35540 35561
= 35360 2614
refl 35367
law 35564
subst 35563 69 2108 9024 35565
subst 35531 35532 35486 35562 35566
refl 35368
law 35568
subst 35530 35367 35486 35567 35569
subst 35372 35489 35487 35492 35570
subst 35372 35487 35373 35529 35571
subst 35372 35373 35369 35485 35572
mp 35370 35371 35573
intro 35574
mp 35365 35366 35575
intro 35576
mp 35359 2711 35577
intro 35578
gen 35579
mp 724 2711 35580
intro 35581
dne 35582
mp 35350 2711 35583
intro 35584
gen 35585
mp 727 2711 35586
intro 35587
dne 35588
mp 35342 2711 35589
intro 35590
gen 35591
mp 777 2711 35592
intro 35593
dne 35594
intro 35595
intro 35596
gen 35597
gen 35598
gen 35599
gen 35600
mp 784 35334 35601
intro 35602
spec 33621 1 2711
= 754 752
spec 33609 5 2711
+ 142 1138
= 1 35607
refl 752
law 35609
subst 35608 752 754 2711 35610
mp 35605 35606 35611
intro 35612
mp 33611 35604 35613
intro 35614
mp 33623 2711 35615
intro 35616
gen 35617
mp 757 2711 35618
intro 35619
dne 35620
mp 33614 2711 35621
intro 35622
gen 35623
mp 760 2711 35624
intro 35625
dne 35626
intro 35627
gen 35628
gen 35629
gen 35630
mp 774 35603 35631
intro 35632
= 35044 35335
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
= 35226 35343
imp 35641 89
all 35642
imp 35643 89
imp 35644 89
all 35645
imp 35646 89
+ 1265 1279
= 35648 35352
imp 35649 89
all 35650
imp 35651 89
imp 35652 89
all 35653
imp 35654 89
+ 1261 1463
+ 998 3588
= 35656 35657
imp 35658 89
all 35659
imp 35660 89
imp 35661 89
all 35662
imp 35663 89
* 1261 148
+ 1265 35665
= 35666 35352
imp 35667 89
all 35668
imp 35669 89
spec 35662 150 2711
* 1265 150
+ 998 35672
* 1265 25
+ 142 35674
= 35673 35675
spec 35668 25 2711
= 35666 1
+ 998 1675
+ 35679 1934
+ 1265 2598
+ 35681 1272
= 35682 1
+ 717 1927
+ 35684 1934
+ 998 6255
+ 35686 1272
= 35687 1
+ 33626 1927
+ 998 1272
+ 35690 6255
= 35691 1
+ 35343 1927
+ 717 1279
+ 35694 6255
= 35695 1
+ 7923 142
+ 8004 35697
* 1261 150
+ 717 35699
= 1 35700
= 35700 1
+ 8004 7923
+ 142 35703
+ 7371 7933
+ 717 35705
= 35706 1
+ 142 7923
+ 8004 35708
+ 717 7933
+ 7371 35710
= 35711 8548
spec 35490 7923 35491
refl 35709
law 35714
subst 35712 35708 35697 35713 35715
+ 717 8548
+ 7371 7602
= 35717 35718
+ 998 8
+ 5 2876
= 35720 35721
all 35722
spec 34 142 2711
spec 35723 8004 35724
spec 35719 7923 35725
subst 35707 35709 35698 35716 35726
= 35700 7602
= 35699 1
* 1265 42
* 1261 26441
= 35731 1
+ 2614 1927
+ 1279 6255
= 35734 1
+ 8004 1927
+ 7371 6255
= 35737 8548
refl 35736
law 35739
subst 35738 1927 7923 7998 35740
= 35734 8002
refl 35733
law 35743
subst 35742 2614 8004 8599 35744
subst 35735 35736 35703 35741 35745
spec 8144 17 8700
subst 35732 35733 35703 35746 35747
= 35699 6100
refl 35674
law 35750
subst 35749 25 42 26545 35751
subst 35729 35730 35703 35748 35752
refl 35675
law 35754
subst 35728 35674 35703 35753 35755
subst 35702 35704 35698 35727 35756
subst 35701 35675 35698 35757 35755
+ 8004 142
+ 35759 7923
+ 7371 717
+ 35761 7933
= 35762 1
+ 35761 1
= 35764 35718
+ 7373 5
+ 35766 1
+ 7373 8
= 35767 35768
all 35769
spec 23 8004 2711
spec 35770 142 35771
spec 35765 7923 35772
subst 35763 35709 35698 35716 35773
+ 35759 1927
+ 35761 6255
= 35776 35764
refl 35775
law 35778
subst 35777 1927 7923 7998 35779
= 35695 8002
= 35694 1
+ 142 8004
spec 35490 8004 35491
= 35694 7602
refl 35343
law 35786
subst 35785 2614 8004 8599 35787
subst 35782 35783 35759 35784 35788
refl 35693
law 35790
subst 35781 35343 35759 35789 35791
subst 35696 35775 35760 35780 35792
subst 35696 35760 35698 35774 35793
subst 35696 35698 35675 35758 35794
= 35691 8002
refl 35689
law 35797
subst 35796 33626 35343 2711 35798
subst 35692 35693 35675 35795 35799
+ 7923 717
+ 8524 35801
= 1 35691
+ 8524 717
+ 35804 7923
+ 8532 998
+ 35806 7933
= 35807 1
+ 717 7923
+ 8524 35809
+ 998 7933
+ 8532 35811
= 35812 8550
spec 7616 7923 7617
refl 35810
law 35815
subst 35813 35809 35801 35814 35816
+ 35806 1
+ 8532 2876
= 35818 35819
+ 8561 5
+ 35821 1
= 35822 8562
all 35823
spec 23 8524 2711
spec 35824 717 35825
spec 35820 7923 35826
subst 35808 35810 35802 35817 35827
+ 35804 1927
+ 35806 6255
= 35830 35818
refl 35829
law 35832
subst 35831 1927 7923 7998 35833
= 35690 1
+ 717 8524
spec 7616 8524 7617
= 35690 2876
refl 33626
law 35839
subst 35838 1934 8524 8628 35840
subst 35835 35836 35804 35837 35841
subst 35796 33626 35804 35842 35798
subst 35692 35829 35805 35834 35843
subst 35692 35805 35802 35828 35844
subst 35803 35689 35802 35845 35798
+ 35801 8524
+ 7933 998
+ 35848 8532
= 35849 1
+ 7923 35804
+ 7933 8550
+ 8532 7949
= 35852 35853
+ 3488 8
+ 3488 1
+ 5 35856
= 35855 35857
all 35858
spec 34 7923 2711
spec 35859 8524 35860
spec 35854 717 35861
+ 7923 35836
+ 998 8532
+ 7933 35864
= 35865 7949
refl 35863
law 35867
subst 35866 35836 35804 35837 35868
+ 35848 1
+ 7933 2876
= 35870 35871
+ 3488 5
+ 35873 1
= 35874 35855
all 35875
spec 23 7923 2711
spec 35876 717 35877
spec 35872 8524 35878
subst 35850 35863 35851 35869 35879
subst 35850 35851 35802 35862 35880
+ 35801 1934
+ 35848 1272
= 35883 35870
refl 35882
law 35885
subst 35884 1934 8524 8628 35886
= 35687 8694
= 35686 1
= 35686 2876
refl 35684
law 35891
subst 35890 1927 7923 7998 35892
subst 35889 35809 35801 35814 35893
refl 35685
law 35895
subst 35888 35684 35801 35894 35896
subst 35688 35882 35847 35887 35897
subst 35688 35847 35802 35881 35898
subst 35688 35802 35689 35846 35899
subst 35688 35689 35675 35800 35900
= 35682 8694
refl 35680
law 35903
subst 35902 35679 35684 2711 35904
subst 35683 35685 35675 35901 35905
+ 7924 998
+ 8524 35907
= 1 35682
+ 35907 8524
+ 3839 1265
+ 35911 8532
= 35912 1
+ 8524 998
+ 7924 35914
+ 3839 8550
+ 8532 7951
= 35916 35917
spec 7965 8524 7966
spec 35918 998 35919
+ 998 8524
+ 7924 35921
+ 1265 8532
+ 3839 35923
= 35924 7951
= 21552 23149
spec 15 998 2711
spec 35926 8524 35927
refl 35922
law 35929
subst 35925 35921 35914 35928 35930
+ 35911 1
+ 3839 21552
= 35932 35933
+ 3841 5
+ 35935 1
= 35936 7962
all 35937
spec 23 7924 2711
spec 35938 998 35939
spec 35934 8524 35940
subst 35913 35922 35915 35931 35941
subst 35913 35915 35908 35920 35942
+ 35907 1934
+ 35911 1272
= 35945 35932
refl 35944
law 35947
subst 35946 1934 8524 8628 35948
= 35681 1
+ 998 7924
spec 35926 7924 35927
= 35681 21552
refl 35679
law 35954
subst 35953 1675 7924 8030 35955
subst 35950 35951 35907 35952 35956
subst 35902 35679 35907 35957 35904
subst 35683 35944 35910 35949 35958
subst 35683 35910 35908 35943 35959
subst 35909 35680 35908 35960 35904
+ 8524 7924
+ 998 35962
+ 8532 3839
+ 1265 35964
= 35965 1
+ 8524 35951
+ 1265 3839
+ 8532 35968
= 35969 8550
refl 35967
law 35971
subst 35970 35951 35907 35952 35972
+ 1265 8550
+ 8532 21552
= 35974 35975
+ 1261 8
+ 5 2902
= 35977 35978
all 35979
spec 34 998 2711
spec 35980 8524 35981
spec 35976 7924 35982
subst 35966 35967 35908 35973 35983
= 35666 21552
= 35665 1
* 1265 26441
* 1261 26942
= 35988 1
+ 1934 1675
+ 1272 2598
= 35991 1
+ 8524 1675
+ 8532 2598
= 35994 8550
refl 35993
law 35996
subst 35995 1675 7924 8030 35997
= 35991 8101
refl 35990
law 36000
subst 35999 1934 8524 8628 36001
subst 35992 35993 35962 35998 36002
* 1261 25
+ 1272 6100
= 36004 36005
spec 8113 5 8114
spec 36006 127 36007
subst 35989 35990 35962 36003 36008
= 35665 6100
refl 35672
law 36011
subst 36010 150 26441 27063 36012
subst 35986 35987 35962 36009 36013
refl 35673
law 36015
subst 35985 35672 35962 36014 36016
subst 35678 35963 35908 35984 36017
subst 35678 35908 35680 35961 36018
subst 35678 35680 35675 35906 36019
mp 35676 35677 36020
intro 36021
mp 35670 35671 36022
intro 36023
mp 35664 2711 36024
intro 36025
gen 36026
mp 35346 2711 36027
intro 36028
dne 36029
mp 35655 2711 36030
intro 36031
gen 36032
mp 35349 2711 36033
intro 36034
dne 36035
mp 35647 2711 36036
intro 36037
gen 36038
mp 724 2711 36039
intro 36040
dne 36041
mp 35640 2711 36042
intro 36043
gen 36044
mp 727 2711 36045
intro 36046
dne 36047
intro 36048
intro 36049
gen 36050
gen 36051
gen 36052
gen 36053
mp 750 35633 36054
intro 36055
+ 127 161
= 753 36057
imp 36058 89
all 36059
imp 36060 89
= 753 161
imp 36062 89
all 36063
imp 36064 89
= 720 9789
imp 36066 89
all 36067
imp 36068 89
imp 36069 32063
imp 32948 36070
= 2610 18
imp 36072 89
all 36073
imp 36074 89
= 2610 17
imp 36076 89
all 36077
imp 36078 89
imp 36075 36079
imp 32067 36080
all 36081
spec 703 127 2711
spec 36082 17 36083
spec 36071 163 36084
= 163 163
spec 36063 5 2711
refl 163
law 36088
mp 36086 36087 36089
intro 36090
mp 36065 36085 36091
= 342 705
spec 36059 1 2711
= 751 1
= 1 36057
refl 705
law 36097
subst 36096 705 706 2711 36098
+ 0 751
= 1 36100
= 36100 1
+ 0 6747
spec 3 6747 2711
= 36100 2
refl 706
law 36106
subst 36105 342 6747 9145 36107
subst 36102 36103 6747 36104 36108
subst 36101 706 6747 36109 36107
subst 36095 6747 706 36110 9145
subst 36095 706 705 36099 36111
mp 36093 36094 36112
intro 36113
mp 36061 36092 36114
mp 778 2711 36115
intro 36116
gen 36117
mp 709 2711 36118
intro 36119
dne 36120
mp 346 2711 36121
intro 36122
gen 36123
mp 712 2711 36124
intro 36125
dne 36126
intro 36127
gen 36128
gen 36129
mp 716 36056 36130
intro 36131
= 342 7299
imp 36133 89
all 36134
imp 36135 89
= 753 18
imp 36137 89
all 36138
imp 36139 89
imp 36140 32484
imp 32480 36141
= 720 18
imp 36143 89
all 36144
imp 36145 89
imp 36146 32948
imp 32944 36147
all 36148
spec 698 17 2711
spec 36149 1 36150
spec 36142 5 36151
mp 350 36152 2711
subst 32484 8 13 7574 2711
mp 36136 36153 36154
intro 36155
intro 36156
gen 36157
gen 36158
gen 36159
mp 704 36132 36160
intro 36161
= 753 2576
imp 36163 89
all 36164
= 720 127
imp 36166 89
all 36167
imp 36168 89
+ 6159 1
= 36170 142
imp 36171 89
all 36172
imp 36173 89
spec 102 142 2711
subst 32067 0 17 9483 36175
intro 36176
imp 9632 89
all 36178
imp 36179 89
spec 568 17 2711
+ 8046 1
= 36182 1766
imp 36183 89
all 36184
imp 36185 89
+ 9789 1
= 36187 1217
imp 36188 89
all 36189
imp 36190 89
imp 9517 89
all 36192
imp 36193 89
imp 36191 36194
= 30573 18
imp 36196 89
all 36197
imp 36198 89
imp 36199 27961
all 36200
spec 181 17 2711
spec 36201 0 36202
spec 36195 127 36203
= 36170 1766
imp 36205 89
all 36206
imp 36207 89
= 36182 6159
imp 36209 89
all 36210
imp 36211 89
+ 7581 1
= 36213 2621
imp 36214 89
all 36215
imp 36216 89
+ 2621 1
= 36218 5
imp 36219 89
all 36220
imp 36221 89
= 36213 5
imp 36223 89
all 36224
imp 36225 89
imp 36222 36226
imp 36217 36227
+ 7583 1
= 36229 17
imp 36230 89
all 36231
imp 36232 89
= 36229 5
imp 36234 89
all 36235
imp 36236 89
imp 123 36237
imp 36233 36238
all 36239
spec 140 8043 2711
spec 36240 2576 36241
spec 36228 1257 36242
= 8043 2576
= 8046 1
imp 36245 36226
spec 125 8043 2711
spec 36246 2576 36247
= 1 6159
refl 2576
law 36250
subst 36249 2576 8043 8173 36251
mp 36244 36248 36252
mp 36212 36243 36253
= 36218 717
imp 36255 89
all 36256
imp 36257 89
imp 27965 36222
imp 36258 36259
+ 6161 1
= 36261 17
imp 36262 89
all 36263
imp 36264 89
= 36261 5
imp 36266 89
all 36267
imp 36268 89
imp 123 36269
imp 36265 36270
all 36271
spec 140 2576 2711
spec 36272 127 36273
spec 36260 1257 36274
mp 36174 36275 2711
= 127 1257
imp 30990 27965
spec 125 127 2711
spec 36278 1257 36279
= 1 1766
spec 3 127 2711
refl 1257
law 36283
subst 36281 1257 127 36282 36284
mp 36277 36280 36285
mp 29618 36276 36286
mp 36208 36254 36287
mp 36186 36204 36288
mp 36180 36181 36289
mp 623 36177 36290
intro 36291
= 34037 142
imp 36293 89
all 36294
imp 36295 89
= 36170 718
imp 36297 89
all 36298
imp 36299 89
= 36218 1240
imp 36301 89
all 36302
imp 36303 89
= 30722 5
imp 36305 89
all 36306
imp 36307 89
imp 36308 36222
imp 36304 36309
spec 36272 753 36273
spec 36310 127 36311
= 2576 753
= 6159 1
imp 36314 36222
spec 125 2576 2711
spec 36315 753 36316
= 1 718
refl 753
law 36319
subst 36318 753 2576 2711 36320
mp 36313 36317 36321
mp 36300 36312 36322
= 33828 142
imp 36324 89
all 36325
imp 36326 89
= 34037 1138
imp 36328 89
all 36329
imp 36330 89
= 30722 2603
imp 36332 89
all 36333
imp 36334 89
+ 2603 1
= 36336 5
imp 36337 89
all 36338
imp 36339 89
imp 36340 36308
imp 36335 36341
= 27869 17
imp 36343 89
all 36344
imp 36345 89
= 27869 5
imp 36347 89
all 36348
imp 36349 89
imp 123 36350
imp 36346 36351
all 36352
spec 140 753 2711
spec 36353 751 36354
spec 36342 127 36355
= 30722 2126
imp 36357 89
all 36358
imp 36359 89
imp 123 36360
imp 21545 36361
spec 21564 1 21579
spec 36362 5 36363
mp 21541 36364 21582
imp 136 89
imp 36366 9692
spec 221 5 2711
spec 36367 1 36368
mp 215 36369 2711
mp 219 36365 36370
mp 36331 36356 36371
= 751 127
= 1138 1
imp 36374 36340
spec 125 751 2711
spec 36375 127 36376
mp 36373 36377 2711
mp 36327 36372 36378
mp 36296 36323 36379
mp 36174 36292 36380
mp 36169 2711 36381
intro 36382
= 2610 142
imp 36384 89
all 36385
imp 36386 89
spec 36385 1 2711
= 33607 6159
+ 1 2126
= 36390 8170
= 2126 142
imp 36391 36392
= 8718 13
= 1927 5
imp 36394 36395
all 36396
spec 46 720 2711
spec 36397 127 36398
spec 36393 142 36399
= 35044 1
+ 1138 720
+ 2603 2126
= 36403 1
* 717 25
* 998 150
= 36406 1
= 36406 2610
refl 36405
law 36409
subst 36408 25 5 2711 36410
subst 36407 718 6159 2711 36411
= 1 36406
spec 8278 1 8284
subst 36413 36405 36402 36414 36410
subst 36404 36405 6159 36412 36415
= 35044 36390
= 1 2603
refl 1138
law 36419
subst 36418 1138 142 2711 36420
refl 33607
law 36422
subst 36417 142 1138 36421 36423
subst 36401 36402 6159 36416 36424
mp 36389 36400 36425
mp 36166 36388 36426
intro 36427
mp 36387 2711 36428
intro 36429
gen 36430
mp 122 2711 36431
intro 36432
dne 36433
mp 36169 2711 36434
intro 36435
mp 215 36383 36436
intro 36437
dne 36438
mp 36169 2711 36439
intro 36440
gen 36441
mp 36165 2711 36442
intro 36443
dne 36444
mp 32480 2711 36445
intro 36446
gen 36447
mp 345 2711 36448
intro 36449
dne 36450
intro 36451
intro 36452
gen 36453
gen 36454
gen 36455
mp 699 36162 36456
intro 36457
mp 674 2711 2711
intro 36459
intro 36460
mp 676 2711 36461
intro 36462
dne 36463
mp 275 2711 2711
intro 36465
intro 36466
mp 673 36464 36467
intro 36468
dne 36469
mp 275 2711 36470
mp 676 2711 32523
intro 36472
dne 36473
mp 518 2711 36474
imp 668 518
imp 791 36476
all 36477
imp 36478 89
imp 32059 36479
imp 36480 89
imp 36481 89
imp 32494 36482
mp 36481 2711 2711
intro 36484
intro 36485
mp 36483 2711 36486
intro 36487
dne 36488
mp 36478 2711 2711
intro 36490
intro 36491
mp 36480 36489 36492
intro 36493
dne 36494
spec 36477 1 36495
mp 668 36496 2711
mp 518 36497 2711
intro 36498
intro 36499
gen 36500
mp 680 36475 36501
intro 36502
mp 683 36471 36503
intro 36504
intro 36505
gen 36506
gen 36507
gen 36508
mp 690 36458 36509
intro 36510
imp 641 89
all 36512
imp 36513 89
imp 33824 89
all 36515
imp 36516 89
spec 36515 1 2711
imp 825 33824
imp 886 33851
all 36520
imp 33944 33877
all 36522
all 36523
spec 645 127 2711
spec 36524 17 36525
spec 36521 5 36526
spec 36519 1 36527
mp 613 36528 2711
mp 641 36518 36529
intro 36530
mp 36517 2711 36531
intro 36532
gen 36533
mp 615 2711 36534
intro 36535
dne 36536
mp 36514 2711 36537
intro 36538
gen 36539
mp 618 34836 36540
intro 36541
dne 36542
mp 662 2711 36543
intro 36544
= 5 5
imp 206 36546
+ 59 17
= 36548 17
imp 36549 89
all 36550
imp 36551 89
imp 36552 89
imp 201 36553
imp 36554 89
imp 254 36555
imp 36556 89
imp 36547 36557
imp 36558 89
spec 660 5 2711
intro 9500
mp 36547 2711 36561
mp 36556 36562 34897
intro 36563
mp 36559 36560 36564
intro 36565
mp 662 2711 36566
intro 36567
mp 207 36545 36568
intro 36569
dne 36570
gen 36571
gen 36572
mp 664 36511 36573
intro 36574
mp 625 2711 34930
mp 608 2711 34924
spec 632 5 2711
mp 612 2711 33959
intro 36579
dne 36580
mp 610 36578 36581
intro 36582
mp 634 36577 36583
intro 36584
intro 36585
mp 638 36576 36586
intro 36587
intro 36588
gen 36589
gen 36590
gen 36591
gen 36592
mp 646 36575 36593
intro 36594
spec 580 1 2711
mp 254 36596 2711
imp 33738 89
all 36598
imp 36599 89
imp 33751 89
all 36601
imp 36602 89
subst 523 5 208 2711 9500
+ 34296 5
= 36605 142
imp 36606 89
all 36607
imp 36608 89
imp 36609 89
imp 32003 36610
imp 36611 89
imp 36612 89
all 36613
spec 603 1 2711
spec 602 17 36615
+ 34307 1
= 36617 717
imp 36618 89
imp 33391 36619
imp 36620 89
imp 36621 89
all 36622
imp 36623 89
imp 36624 89
all 36625
imp 36626 89
= 7 848
imp 36628 89
all 36629
imp 36630 89
+ 853 1
= 36632 998
imp 36633 89
imp 36631 36634
imp 36635 89
imp 36636 89
all 36637
imp 36638 89
imp 36639 89
all 36640
imp 36641 89
spec 36640 1 2711
imp 32604 36607
imp 36644 89
spec 36622 5 2711
mp 32604 2711 2711
mp 36606 36647 2711
intro 36648
mp 36645 36646 36649
intro 36650
mp 36624 36643 36651
intro 36652
mp 36642 2711 36653
intro 36654
gen 36655
mp 36608 2711 36656
intro 36657
dne 36658
intro 36659
mp 36609 2711 2711
intro 36661
intro 36662
mp 36611 2711 36663
intro 36664
dne 36665
mp 36609 36660 36666
intro 36667
mp 32003 2711 2711
intro 36669
intro 36670
mp 36611 2711 36671
intro 36672
dne 36673
mp 32003 36668 36674
intro 36675
mp 36612 36676 2711
mp 36627 2711 36677
intro 36678
gen 36679
mp 36614 36616 36680
intro 36681
dne 36682
subst 36603 208 5 36604 36683
mp 36600 2711 36684
intro 36685
gen 36686
mp 211 36597 36687
intro 36688
dne 36689
intro 36690
gen 36691
gen 36692
mp 622 36595 36693
intro 36694
= 592 183
imp 36696 89
all 36697
imp 36698 89
imp 36699 89
imp 590 36700
imp 36701 89
imp 36702 89
all 36703
imp 36704 89
imp 602 36705
all 36706
= 36605 0
imp 36708 89
all 36709
imp 36710 89
imp 36711 89
imp 32003 36712
imp 36713 89
imp 36714 89
all 36715
imp 36716 89
ind 602
+ 58 0
= 36719 0
imp 36720 89
all 36721
imp 36722 89
imp 36723 89
imp 585 36724
imp 36725 89
spec 36715 0 2711
spec 585 1 2711
mp 585 2711 36728
* 208 0
+ 36730 0
= 36731 0
spec 36721 0 2711
* 6 0
+ 36734 0
= 36735 1
mul0 208
law 36737
add0 36730
law 36739
subst 36736 36730 0 36738 36740
mp 36732 36733 36741
intro 36742
mp 36723 36729 36743
intro 36744
mp 36726 36727 36745
intro 36746
mp 36717 36718 36747
+ 856 5
= 36749 406
imp 36750 89
all 36751
imp 36752 89
imp 36753 89
imp 33391 36754
imp 36755 89
imp 36756 89
all 36757
imp 36758 89
mp 596 2711 2711
intro 36760
intro 36761
mp 598 2711 36762
intro 36763
dne 36764
* 848 1
+ 36766 5
= 36767 446
imp 36768 89
all 36769
imp 36770 89
imp 36771 89
imp 36631 36772
imp 36773 89
imp 36774 89
all 36775
imp 36776 89
= 6 406
imp 36778 89
s 183
+ 36780 1
= 36781 446
imp 36782 89
all 36783
imp 36784 89
+ 856 183
= 36786 406
imp 36787 89
all 36788
imp 36789 89
imp 36790 89
imp 36785 36791
imp 36792 89
spec 36775 6 2711
= 184 446
imp 36795 89
all 36796
imp 36797 89
= 183 1
imp 36799 89
= 412 5
imp 36801 89
all 36802
imp 36803 89
imp 36800 36804
imp 32035 36805
spec 225 6 2711
spec 36806 406 36807
mp 36798 36808 2711
mp 36779 36809 2711
mp 36785 2711 36810
+ 591 6
= 36812 183
spec 36788 1 2711
+ 853 183
= 36815 1
s 592
+ 853 17
s 36818
= 36819 208
refl 36817
law 36821
subst 36820 592 17 2711 36822
addS 591 5
law 36824
subst 36816 36817 183 36823 36825
mp 36813 36814 36826
intro 36827
mp 36790 36811 36828
intro 36829
mp 36793 36794 36830
intro 36831
mp 36777 2711 36832
intro 36833
+ 856 0
= 36835 406
imp 36836 89
all 36837
imp 36838 89
imp 36839 89
imp 34232 36840
imp 36841 89
spec 36775 0 2711
spec 585 127 2711
mp 34232 2711 36844
* 406 208
+ 36846 0
= 36847 183
spec 36837 208 2711
+ 34716 0
= 36850 1
+ 591 406
= 34560 1
+ 64 1
+ 64 183
= 36854 36855
= 1 446
= 1 183
refl 6
law 36859
subst 36858 6 406 2711 36860
refl 406
law 36862
subst 36857 406 6 36861 36863
+ 58 6
refl 36865
law 36866
subst 36856 6 406 36864 36867
subst 36853 36812 183 36826 36868
mulS 406 1
law 36870
add0 36846
law 36872
subst 36851 36846 36852 36871 36873
subst 36851 36852 183 36869 36874
mp 36848 36849 36875
intro 36876
mp 36839 36845 36877
intro 36878
mp 36842 36843 36879
intro 36880
mp 36777 2711 36881
intro 36882
mp 36779 36834 36883
intro 36884
dne 36885
mp 36777 2711 36886
intro 36887
gen 36888
mp 595 36765 36889
intro 36890
dne 36891
intro 36892
mp 590 2711 2711
intro 36894
intro 36895
mp 598 2711 36896
intro 36897
dne 36898
mp 590 36893 36899
mp 36759 2711 36900
intro 36901
gen 36902
mp 601 2711 36903
intro 36904
dne 36905
intro 36906
gen 36907
mp 36707 36748 36908
gen 36909
mp 604 36695 36910
intro 36911
gen 34920
mp 586 36912 36913
intro 36914
mp 207 7102 34895
intro 36916
gen 36917
mp 581 36915 36918
intro 36919
mp 102 2711 33114
spec 92 1 2711
mp 92 2711 36922
intro 11114
gen 36924
mp 572 36923 36925
intro 36926
mp 575 36921 36927
intro 36928
gen 36929
mp 579 36920 36930
intro 36931
mp 567 9831 2711
mp 112 36933 9816
intro 36934
gen 36935
mp 569 36932 36936
intro 36937
= 753 820
imp 36939 89
all 36940
imp 36941 89
= 22077 69
spec 36940 64 2711
subst 22313 342 17 2711 22315
subst 22304 22312 69 36945 22319
mp 36943 36944 36946
intro 36947
mp 36942 2711 36948
intro 36949
gen 36950
mp 345 2711 36951
intro 36952
dne 36953
intro 36954
gen 36955
gen 36956
gen 36957
mp 564 36938 36958
intro 36959
imp 329 555
all 36961
all 36962
imp 32003 555
spec 36962 208 2711
spec 36964 1 36965
mp 31999 36966 32007
gen 36967
intro 36968
all 36964
imp 36962 36970
all 36971
imp 32017 555
all 36973
ind 36962
mp 36974 36975 32048
spec 340 1 2711
= 51 1
imp 36978 89
imp 36979 271
imp 254 36980
spec 225 51 2711
spec 36981 1 36982
mp 254 36983 9960
refl 51
law 36985
subst 276 51 1 2711 36986
mp 276 2711 36987
intro 36988
mp 36979 36984 36989
mp 271 36977 36990
mp 285 36991 2711
imp 32053 89
imp 608 555
spec 36994 1 2711
mp 329 36995 2711
imp 271 36979
spec 204 51 2711
spec 36997 1 36998
mp 271 36999 2711
subst 278 1 51 2711 9487
mp 36978 37000 37001
intro 37002
mp 277 36996 37003
imp 668 89
imp 284 37005
imp 37006 89
imp 37007 89
all 37008
imp 37009 89
spec 37008 1 2711
imp 350 308
imp 32059 37012
spec 354 1 2711
spec 353 5 37014
spec 37013 17 37015
mp 275 37016 2711
mp 32059 37017 2711
mp 518 32529 37018
intro 37019
mp 32051 37011 37020
intro 37021
intro 37022
mp 550 2711 36467
intro 37024
dne 37025
mp 275 37023 37026
intro 37027
mp 550 2711 32531
intro 37029
dne 37030
mp 284 37028 37031
intro 37032
mp 551 37033 2711
mp 37010 2711 37034
intro 37035
gen 37036
mp 553 37004 37037
intro 37038
dne 37039
intro 37040
mp 329 2711 2711
intro 37042
intro 37043
mp 331 2711 37044
intro 37045
dne 37046
mp 329 37041 37047
intro 37048
mp 271 2711 2711
intro 37050
intro 37051
mp 331 2711 37052
intro 37053
dne 37054
mp 271 37049 37055
intro 37056
mp 332 2711 2711
intro 37058
intro 37059
mp 334 2711 37060
intro 37061
dne 37062
mp 332 37057 37063
intro 37064
mp 334 2711 36467
intro 37066
dne 37067
mp 275 37065 37068
intro 37069
mp 335 37070 2711
mp 36993 2711 37071
intro 37072
gen 37073
mp 337 36992 37074
intro 37075
dne 37076
mp 554 2711 37077
intro 37078
imp 92 89
imp 284 37080
imp 37081 89
spec 552 1 2711
mp 92 32529 36922
intro 37084
mp 37082 37083 37085
intro 37086
mp 554 2711 37087
intro 37088
mp 285 37079 37089
intro 37090
dne 37091
mp 554 2711 37092
intro 37093
* 266 1
= 37095 5
imp 37096 89
all 37097
imp 37098 89
imp 37099 89
imp 549 37100
imp 37101 89
spec 552 266 2711
mp 549 2711 2711
spec 102 266 2711
subst 37099 0 1 9488 37105
mp 37099 37104 37106
intro 37107
mp 37102 37103 37108
intro 37109
mp 554 2711 37110
intro 37111
mp 207 37094 37112
intro 37113
dne 37114
intro 37115
intro 37116
imp 819 555
spec 37118 1 2711
mp 608 37119 32613
intro 37120
gen 37121
mp 36962 37117 37122
intro 37123
gen 37124
intro 37125
gen 37126
mp 36972 36976 37127
mp 36963 36969 37128
mp 556 36960 37129
intro 37130
= 8 51
imp 37132 89
all 37133
imp 37134 89
imp 542 89
imp 37135 37136
imp 271 37137
all 37138
s 266
+ 37140 1
* 266 266
= 37141 37142
imp 37143 89
all 37144
imp 37145 89
= 37141 380
imp 37147 89
all 37148
imp 37149 89
imp 219 37136
imp 271 37151
all 37152
imp 37153 549
imp 37150 37154
imp 538 37155
spec 533 266 2711
spec 37156 51 37157
+ 266 0
= 37159 266
spec 536 0 2711
= 37159 1
refl 266
law 37163
subst 543 266 26341 26401 37164
+ 26341 0
add0 26341
law 37167
= 37159 3705
refl 37159
law 37170
subst 37169 266 26341 26401 37171
subst 37162 37166 26341 37168 37172
subst 37162 26341 266 37165 37173
mp 37160 37161 37174
intro 37175
mp 538 37158 37176
+ 37140 51
= 37178 37142
spec 37144 51 2711
= 37178 1
+ 51 26341
+ 51 37182
= 1 37142
= 37142 1
* 26341 26341
= 37186 1
+ 26341 26341
+ 26341 1
+ 51 246
= 37189 37190
+ 26363 1
+ 51 8
= 37192 37193
all 37194
spec 23 51 2711
spec 37195 51 37196
spec 37191 26341 37197
* 51 26341
+ 37199 37199
= 37200 1
+ 26341 37199
= 37202 37189
= 37199 1
+ 362 362
= 37205 1
+ 51 362
= 37207 246
spec 56 51 2711
refl 37207
law 37210
subst 37208 362 51 37209 37211
+ 1 362
= 37205 37213
refl 37205
law 37215
subst 37214 362 51 37209 37216
subst 37206 37207 26341 37212 37217
* 51 246
+ 362 55
= 37219 37220
spec 18162 51 18163
spec 37221 51 37222
subst 37204 37205 26341 37218 37223
refl 37202
law 37225
subst 37203 37199 26341 37224 37226
+ 1 37199
= 37200 37228
refl 37200
law 37230
subst 37229 37199 26341 37224 37231
subst 37201 37202 37188 37227 37232
spec 26362 26341 26369
subst 37187 37200 37188 37233 37234
subst 37187 37188 37183 37198 37235
* 26341 266
= 37237 26360
refl 37237
law 37239
subst 37238 266 26341 26401 37240
* 1 266
= 37142 37242
refl 37142
law 37244
subst 37243 266 26341 26401 37245
subst 37185 37237 37186 37241 37246
subst 37185 37186 37183 37236 37247
subst 37184 37142 37183 37248 37245
+ 37182 51
= 37250 1
+ 26341 51
+ 51 37252
= 37253 246
spec 37191 51 37197
refl 37253
law 37256
subst 37254 37252 37182 37255 37257
+ 37182 1
+ 51 37189
= 37259 37260
spec 37195 26341 37196
spec 37261 51 37262
subst 37251 37253 37183 37258 37263
+ 1 51
= 37178 37265
= 37140 1
s 26341
= 1 37252
= 37252 1
s 37166
= 37271 208
refl 37271
law 37273
subst 37272 37166 26341 37168 37274
addS 26341 0
law 37276
subst 37270 37271 37268 37275 37277
refl 37252
law 37279
subst 37269 37252 37268 37278 37280
= 37140 208
refl 37140
law 37283
subst 37282 266 26341 26401 37284
subst 37267 37268 37252 37281 37285
subst 37267 37252 37182 37255 37286
refl 37178
law 37288
subst 37266 37140 37182 37287 37289
subst 37181 37250 37183 37264 37290
subst 37181 37183 37142 37249 37291
mp 37179 37180 37292
intro 37293
mp 37146 37177 37294
= 267 51
imp 37296 89
all 37297
imp 37298 89
spec 196 51 2711
imp 123 271
imp 440 37301
all 37302
spec 140 266 2711
spec 37303 1 37304
spec 37302 51 37305
mp 271 37306 2711
mp 37135 37307 2711
mp 37299 37300 37308
intro 37309
intro 37310
intro 37311
gen 37312
mp 37139 37295 37313
mp 549 37131 37314
intro 37315
= 386 142
imp 37317 89
all 37318
imp 37319 89
= 447 380
imp 37321 89
all 37322
imp 37323 89
imp 37324 89
imp 37320 37325
imp 37326 89
imp 37327 123
all 37328
imp 37329 519
imp 271 37330
all 37331
imp 37332 89
imp 440 37333
imp 37334 89
imp 529 37335
imp 37335 529
imp 37337 89
imp 37336 37338
spec 513 5 2711
mp 37337 2711 2711
intro 37341
intro 37342
mp 37339 37340 37343
intro 37344
dne 37345
mp 440 2711 2711
imp 9692 37005
imp 271 37348
spec 37349 1 2711
mp 271 37350 2711
imp 32035 89
imp 37352 9692
spec 375 5 2711
spec 37353 1 37354
imp 37327 89
all 37356
spec 428 17 2711
= 447 142
imp 37359 89
all 37360
imp 37361 89
spec 196 127 2711
* 406 406
+ 37364 1
= 37365 142
imp 37366 89
all 37367
imp 37368 89
= 447 37364
imp 37370 89
all 37371
imp 37372 89
* 446 446
= 27304 37374
imp 37375 89
all 37376
imp 37377 89
+ 37374 1
= 37379 5
imp 37380 89
all 37381
imp 37382 89
imp 37383 34454
imp 37378 37384
= 27316 17
imp 37386 89
all 37387
imp 37388 89
= 27316 5
imp 37390 89
all 37391
imp 37392 89
imp 123 37393
imp 37389 37394
all 37395
spec 140 406 2711
spec 37396 29059 37397
spec 37385 127 37398
mp 37373 37399 2711
= 37365 377
imp 37401 89
all 37402
imp 37403 89
= 37379 478
imp 37405 89
all 37406
imp 37407 89
= 479 5
imp 37409 89
all 37410
imp 37411 89
imp 37412 37383
imp 37408 37413
+ 27532 1
= 37415 17
imp 37416 89
all 37417
imp 37418 89
= 37415 5
imp 37420 89
all 37421
imp 37422 89
imp 123 37423
imp 37419 37424
all 37425
spec 140 29059 2711
spec 37426 1089 37427
spec 37414 127 37428
= 447 17
imp 37430 89
all 37431
imp 37432 89
= 37379 69
imp 37434 89
all 37435
imp 37436 89
imp 34236 37437
imp 37433 37438
= 27304 127
imp 37440 89
all 37441
imp 37442 89
= 34601 163
imp 37444 89
all 37445
imp 37446 89
imp 123 37447
imp 37443 37448
all 37449
= 27316 127
imp 37451 89
all 37452
imp 37453 89
= 34671 163
imp 37455 89
all 37456
imp 37457 89
imp 123 37458
imp 37454 37459
all 37460
all 37461
spec 172 183 2711
spec 37462 1 37463
spec 37450 183 37464
spec 37439 1 37465
imp 136 34236
imp 451 37467
= 27304 17
imp 37469 89
all 37470
imp 37471 89
imp 123 34454
imp 37472 37473
all 37474
spec 140 183 2711
spec 37475 5 37476
spec 37468 1 37477
mp 32031 37478 2711
= 386 717
imp 37480 89
all 37481
imp 37482 89
= 27304 380
imp 37484 89
all 37485
imp 37486 89
imp 37487 89
imp 37483 37488
imp 37489 89
imp 37490 136
spec 37491 1 2711
mp 37327 37492 2711
mp 123 37479 37493
mp 32035 37466 37494
mp 32035 37495 37494
mp 37404 37429 37496
mp 37320 2711 2711
intro 37498
intro 37499
mp 37326 2711 37500
intro 37501
dne 37502
mp 37320 37497 37503
mp 37369 37400 37504
mp 37362 37363 37505
mp 89 2711 37506
intro 37507
gen 37508
mp 37357 37358 37509
intro 37510
dne 37511
intro 37512
mp 373 37355 37513
mp 219 37351 37514
mp 518 37515 2711
intro 37516
intro 37517
intro 37518
gen 37519
mp 37332 37347 37520
intro 37521
mp 37335 37346 37522
intro 37523
intro 37524
intro 37525
gen 37526
gen 37527
mp 534 37316 37528
intro 37529
mp 283 2711 37052
intro 37531
dne 37532
mp 271 2711 37533
imp 495 89
all 37535
spec 428 5 2711
imp 32149 89
imp 32035 285
imp 26782 37539
imp 350 37540
spec 444 5 2711
spec 37541 17 37542
mp 32059 37543 2711
mp 440 37544 2711
imp 201 32035
imp 34280 37546
imp 123 34236
imp 37433 37548
all 37549
spec 140 6 2711
spec 37550 208 37551
spec 37547 17 37552
imp 136 32608
spec 190 5 2711
spec 37554 1 37555
imp 37327 136
spec 37557 1 2711
mp 495 37558 2711
mp 123 37556 37559
mp 188 37553 37560
imp 37327 819
spec 476 17 2711
mp 26782 37563 32155
spec 37562 1 37564
mp 495 37565 2711
mp 608 37561 37566
mp 29079 37545 37567
mp 37538 37568 2711
mp 89 2711 37569
intro 37570
gen 37571
mp 37536 37537 37572
intro 37573
dne 37574
intro 37575
intro 37576
intro 37577
gen 37578
mp 505 37534 37579
intro 37580
intro 37581
mp 509 2711 37582
mp 271 36977 2711
mp 285 37584 2711
imp 37490 123
all 37586
imp 37587 37005
imp 271 37588
spec 37589 1 2711
spec 313 1 2711
spec 312 17 37591
= 64 17
spec 516 5 2711
= 2108 1
subst 8789 59 64 8978 8791
subst 37595 59 17 2711 37596
mp 37593 37594 37597
intro 37598
mp 518 37592 37599
mp 26782 32237 2711
mp 629 32214 37601
mp 31747 37602 9483
intro 37603
mp 984 37600 37604
mp 206 37605 9957
intro 37606
mp 9931 9956 37607
mp 254 36983 37608
imp 32035 889
spec 204 5 2711
spec 37610 17 37611
mp 29079 37612 2711
spec 53 5 2711
subst 33326 51 1 37001 37614
subst 8789 59 5 37615 8791
subst 888 59 17 2711 37616
mp 926 37613 37617
intro 37618
mp 276 37619 36987
intro 37620
mp 36979 37609 37621
mp 271 37590 37622
= 479 142
imp 37624 89
all 37625
imp 37626 89
= 8955 717
imp 37628 89
all 37629
imp 37630 89
imp 37631 37491
= 479 998
imp 37633 89
all 37634
imp 37635 89
= 386 998
imp 37637 89
all 37638
imp 37639 89
= 27316 380
imp 37641 89
all 37642
imp 37643 89
imp 37644 89
imp 37640 37645
imp 37646 89
imp 37647 123
imp 37636 37648
all 37649
spec 499 127 2711
spec 37650 5 37651
spec 37632 1 37652
all 823
imp 37654 89
= 479 820
imp 37656 89
all 37657
imp 37658 89
= 8955 872
imp 37660 89
all 37661
imp 37662 89
= 33923 5
imp 37664 89
all 37665
imp 37666 89
imp 37667 29030
imp 37663 37668
= 8807 17
imp 37670 89
all 37671
imp 37672 89
imp 123 31068
imp 37673 37674
all 37675
spec 140 377 2711
spec 37676 69 37677
spec 37669 127 37678
= 128 142
imp 37680 89
all 37681
imp 37682 89
= 8955 751
imp 37684 89
all 37685
imp 37686 89
imp 136 37687
imp 37683 37688
imp 30613 89
all 37690
imp 37691 89
= 162 718
imp 37693 89
all 37694
imp 37695 89
imp 123 37696
imp 37692 37697
all 37698
= 33828 163
imp 37700 89
all 37701
imp 37702 89
imp 123 37703
imp 9800 37704
all 37705
all 37706
spec 172 5 2711
spec 37707 17 37708
spec 37699 5 37709
spec 37689 5 37710
imp 132 89
imp 9724 89
imp 37713 33374
spec 221 17 2711
spec 37714 5 37715
mp 37712 37716 2711
mp 965 37711 37717
mp 9774 37718 9814
mp 37659 37679 37719
= 69 127
imp 32157 37667
spec 125 69 2711
spec 37722 127 37723
mp 37721 37724 2711
mp 37655 37720 37725
mp 37627 37653 37726
mp 37327 37727 2711
intro 37728
gen 37729
mp 37329 37623 37730
mp 518 37731 37599
mp 89 2711 37732
intro 37733
all 37557
spec 37589 5 2711
mp 440 37736 2711
= 8955 142
imp 37738 89
all 37739
imp 37740 89
= 8807 717
imp 37742 89
all 37743
imp 37744 89
imp 37490 9724
imp 37745 37746
spec 37650 17 37651
spec 37747 1 37748
= 8955 820
imp 37750 89
all 37751
imp 37752 89
= 8807 872
imp 37754 89
all 37755
imp 37756 89
imp 37667 31068
imp 37757 37758
spec 31094 69 31095
spec 37759 127 37760
= 8807 751
imp 37762 89
all 37763
imp 37764 89
imp 9724 37765
imp 9788 37766
= 33828 718
imp 37768 89
all 37769
imp 37770 89
imp 123 37771
imp 21541 37772
all 37773
= 30722 163
imp 37775 89
all 37776
imp 37777 89
imp 123 37778
imp 28024 37779
all 37780
all 37781
spec 172 17 2711
spec 37782 17 37783
spec 37774 17 37784
spec 37767 5 37785
mp 9778 37786 28037
mp 132 37787 2711
mp 37753 37761 37788
mp 37655 37789 37725
mp 37741 37749 37790
mp 37327 37791 2711
intro 37792
gen 37793
mp 37735 37737 37794
mp 32059 37795 2711
mp 89 2711 37796
intro 37797
mp 215 37734 37798
intro 37799
dne 37800
mp 89 2711 37801
intro 37802
gen 37803
mp 274 2711 37804
intro 37805
dne 37806
intro 37807
mp 329 37808 37047
intro 37809
mp 271 37810 37055
intro 37811
mp 332 37812 37063
intro 37813
mp 275 37814 37068
intro 37815
mp 335 37816 2711
mp 89 2711 37817
intro 37818
gen 37819
mp 337 37585 37820
intro 37821
dne 37822
intro 37823
dne 37824
intro 37825
mp 505 2711 2711
intro 37827
intro 37828
mp 507 2711 37829
intro 37830
dne 37831
mp 505 37826 37832
intro 37833
mp 507 2711 37052
intro 37835
dne 37836
mp 271 37834 37837
intro 37838
mp 508 37839 2711
intro 37840
mp 510 37583 37841
intro 37842
gen 37843
mp 514 37530 37844
intro 37845
= 488 127
imp 37847 89
all 37848
imp 37849 89
spec 196 17 2711
= 29054 127
imp 37852 89
all 37853
imp 37854 89
= 447 29059
imp 37856 89
all 37857
imp 37858 89
imp 29068 34236
imp 37859 37860
spec 37475 29071 37476
spec 37861 17 37862
mp 492 2711 2711
intro 37864
intro 37865
mp 494 2711 37866
intro 37867
dne 37868
mp 492 37863 37869
= 29064 6577
imp 37871 89
all 37872
imp 37873 89
imp 29030 29068
imp 37874 37875
= 37365 17
imp 37877 89
all 37878
imp 37879 89
= 37365 5
imp 37881 89
all 37882
imp 37883 89
imp 123 37884
imp 37880 37885
all 37886
spec 140 29071 2711
spec 37887 377 37888
spec 37876 17 37889
mp 29058 37890 29114
mp 483 37891 2711
mp 37855 37870 37892
mp 37850 37851 37893
intro 37894
mp 330 29011 37895
intro 37896
intro 37897
gen 37898
gen 37899
gen 37900
mp 500 37846 37901
intro 37902
imp 495 608
imp 26782 37904
spec 473 5 2711
spec 37905 1 37906
mp 440 37907 2711
mp 405 37908 2711
intro 37909
gen 37910
intro 37911
gen 37912
mp 477 37903 37913
intro 37914
imp 36366 608
spec 371 5 2711
spec 37916 1 37917
= 184 17
imp 37919 89
all 37920
imp 37921 89
spec 196 5 2711
= 479 17
imp 37924 89
all 37925
imp 37926 89
= 184 478
imp 37928 89
all 37929
imp 37930 89
= 488 6577
imp 37932 89
all 37933
imp 37934 89
imp 29030 32035
imp 37935 37936
spec 37550 377 37551
spec 37937 5 37938
spec 469 5 2711
mp 440 37940 2711
mp 37931 37939 37941
= 8955 478
imp 37943 89
all 37944
imp 37945 89
imp 37412 29030
imp 37946 37947
spec 37676 1089 37677
spec 37948 5 37949
= 8955 69
imp 37951 89
all 37952
imp 37953 89
imp 136 37954
imp 132 37955
spec 37707 1 37708
spec 170 5 37957
spec 37956 1 37958
mp 123 37959 2711
mp 123 37960 2711
mp 1609 37950 37961
mp 398 2711 2711
intro 37963
intro 37964
mp 404 2711 37965
intro 37966
dne 37967
mp 398 37962 37968
mp 37927 37942 37969
mp 37922 37923 37970
intro 37971
mp 215 37918 37972
intro 37973
intro 37974
gen 37975
gen 37976
mp 474 37915 37977
intro 37978
s 2713
+ 37980 1
= 37981 377
imp 37982 89
all 37983
imp 37984 89
= 7 37980
imp 37986 89
all 37987
imp 37988 89
= 184 32122
imp 37990 89
all 37991
imp 37992 89
= 32123 5
imp 37994 89
all 37995
imp 37996 89
imp 37997 201
imp 37993 37998
s 55
spec 32038 38000 32039
spec 37999 1089 38001
= 208 38000
= 6 1
imp 38004 201
spec 125 208 2711
spec 38005 38000 38006
= 1 37980
= 37980 1
spec 15 1 2711
spec 14 51 38010
+ 5 51
= 1 38012
= 38012 1
s 3705
s 9576
= 38016 208
add0 1
law 38018
refl 38015
law 38020
subst 38017 3705 1 38019 38021
addS 1 0
law 38023
subst 38014 38015 208 38022 38024
refl 37265
law 38026
subst 38013 37265 208 38025 38027
= 37980 208
spec 56 1 2711
refl 38000
law 38031
subst 38029 55 1 38030 38032
subst 38009 208 37265 38028 38033
subst 38009 37265 246 38011 38034
subst 38008 38000 246 38035 38032
subst 38004 37265 246 38011 38028
subst 38004 246 38000 38036 38037
mp 38003 38007 38038
mp 37989 38002 38039
= 32123 478
imp 38041 89
all 38042
imp 38043 89
imp 37412 37997
imp 38044 38045
= 32110 17
imp 38047 89
all 38048
imp 38049 89
= 32110 5
imp 38051 89
all 38052
imp 38053 89
imp 123 38054
imp 38050 38055
all 38056
spec 140 38000 2711
spec 38057 1089 38058
spec 38046 1089 38059
= 32123 69
imp 38061 89
all 38062
imp 38063 89
imp 123 38064
imp 250 38065
imp 440 38066
spec 32140 1 32141
spec 32139 1 38068
spec 38067 1 38069
mp 271 38070 2711
spec 32233 1 32234
mp 32231 38072 32236
mp 271 38073 2711
mp 254 38071 38074
mp 107 38075 9916
mp 37985 38060 38076
= 1089 1089
= 377 1
imp 38079 37412
spec 125 1089 2711
spec 38080 1089 38081
mp 38078 38082 32645
mp 390 38077 38083
mp 37985 38040 38084
intro 38085
gen 38086
mp 470 37979 38087
intro 38088
= 453 29099
imp 38090 89
all 38091
imp 38092 89
s 1234
+ 38094 1
* 848 127
= 38095 38096
imp 38097 89
all 38098
imp 38099 89
+ 38096 1
= 38101 5
imp 38102 89
all 38103
imp 38104 89
= 38095 5
imp 38106 89
all 38107
imp 38108 89
imp 38105 38109
imp 38100 38110
s 1231
+ 38112 1
= 38113 17
imp 38114 89
all 38115
imp 38116 89
= 38113 5
imp 38118 89
all 38119
imp 38120 89
imp 123 38121
imp 38117 38122
all 38123
s 163
spec 140 38125 2711
spec 38124 34307 38126
spec 38111 70 38127
+ 161 51
+ 38129 1
= 38130 29099
imp 38131 89
all 38132
imp 38133 89
= 453 38129
imp 38135 89
all 38136
imp 38137 89
+ 1234 51
= 38095 38139
imp 38140 89
all 38141
imp 38142 89
+ 38139 1
= 38144 5
imp 38145 89
all 38146
imp 38147 89
imp 38148 38109
imp 38143 38149
+ 163 51
spec 38124 38151 38126
spec 38150 34307 38152
= 38125 38151
= 452 1
imp 38155 38109
spec 125 38125 2711
spec 38156 38151 38157
+ 51 2104
= 1 38129
= 38129 1
+ 2104 51
spec 9447 51 9448
= 38129 37265
refl 38151
law 38165
subst 38164 163 2104 6869 38166
subst 38161 38162 38159 38163 38167
subst 38160 38151 38159 38168 38166
s 2104
+ 1017 51
= 1 38171
= 38171 1
+ 2104 0
s 38174
+ 1017 0
s 38176
= 38177 208
add0 2104
law 38179
refl 38175
law 38181
subst 38178 38174 2104 38180 38182
addS 2104 0
law 38184
subst 38173 38175 38170 38183 38185
refl 38162
law 38187
subst 38172 38162 38170 38186 38188
= 452 208
refl 38125
law 38191
subst 38190 163 2104 6869 38192
subst 38155 38170 38162 38189 38193
subst 38155 38162 38159 38163 38194
subst 38155 38159 38151 38169 38195
mp 38154 38158 38196
mp 38138 38153 38197
+ 161 17
+ 38199 1
= 38200 29099
imp 38201 89
all 38202
imp 38203 89
= 38130 38199
imp 38205 89
all 38206
imp 38207 89
+ 1234 127
= 38144 38209
imp 38210 89
all 38211
imp 38212 89
+ 38209 1
= 38214 5
imp 38215 89
all 38216
imp 38217 89
imp 38218 38148
imp 38213 38219
+ 1231 51
+ 38221 1
= 38222 17
imp 38223 89
all 38224
imp 38225 89
= 38222 5
imp 38227 89
all 38228
imp 38229 89
imp 123 38230
imp 38226 38231
all 38232
+ 163 5
spec 140 38151 2711
spec 38233 38234 38235
spec 38220 34307 38236
= 162 161
imp 38238 89
all 38239
imp 38240 89
= 30806 1234
imp 38242 89
all 38243
imp 38244 89
+ 1234 5
= 38144 38246
imp 38247 89
all 38248
imp 38249 89
imp 254 38250
imp 38245 38251
= 30811 1231
imp 38253 89
all 38254
imp 38255 89
+ 1231 17
+ 38257 1
+ 1231 5
= 38258 38259
imp 38260 89
all 38261
imp 38262 89
imp 123 38263
imp 38256 38264
all 38265
= 30823 127
imp 38267 89
all 38268
imp 38269 89
+ 1423 17
+ 38271 1
= 38272 150
imp 38273 89
all 38274
imp 38275 89
imp 123 38276
imp 38270 38277
all 38278
all 38279
spec 159 163 2711
spec 38280 163 38281
spec 38266 51 38282
spec 38252 5 38283
spec 107 163 2711
mp 38241 38284 38285
mp 250 38286 2711
mp 38208 38237 38287
= 38234 34307
= 38199 1
imp 38290 38218
spec 125 38234 2711
spec 38291 34307 38292
+ 5 2104
= 1 29099
= 29099 1
+ 51 127
* 38297 5
+ 51 142
* 38299 17
= 38300 1
+ 2713 163
+ 1323 161
= 38303 1
+ 5 163
+ 17 161
= 38306 25
refl 38305
law 38308
subst 38307 163 2104 6869 38309
+ 1 161
= 38303 38311
refl 38302
law 38313
subst 38312 2713 5 17353 38314
subst 38304 38305 38294 38310 38315
* 38299 1
+ 55 753
= 38317 38318
spec 26367 127 26368
spec 38319 5 38320
subst 38301 38302 38294 38316 38321
= 29099 7029
= 446 1
+ 127 51
spec 8171 51 8172
+ 142 51
= 1 38327
= 38327 1
s 9540
s 9484
= 38331 208
refl 38330
law 38333
subst 38332 9540 127 30995 38334
addS 127 0
law 38336
subst 38329 38330 406 38335 38337
refl 38325
law 38339
subst 38328 38325 406 38338 38340
subst 38324 38325 38297 38326 38341
refl 34307
law 38343
subst 38323 406 38297 38342 38344
subst 38296 38298 38294 38322 38345
subst 38295 34307 38294 38346 38344
+ 2104 5
spec 9447 5 9448
= 38199 42
refl 38234
law 38351
subst 38350 163 2104 6869 38352
subst 38290 38348 38294 38349 38353
subst 38290 38294 34307 38347 38354
mp 38289 38293 38355
mp 38204 38288 38356
mp 38134 38198 38357
mp 38093 38128 38358
= 38101 751
imp 38360 89
all 38361
imp 38362 89
imp 136 38363
imp 27308 38364
= 34671 718
imp 38366 89
all 38367
imp 38368 89
imp 123 38369
imp 27320 38370
all 38371
= 34752 163
imp 38373 89
all 38374
imp 38375 89
imp 123 38376
imp 27335 38377
all 38378
all 38379
spec 172 406 2711
spec 38380 17 38381
spec 38372 5 38382
spec 38365 1 38383
mp 451 38384 2711
mp 123 38385 2711
mp 29104 38359 38386
intro 38387
intro 38388
intro 38389
gen 38390
gen 38391
gen 38392
gen 38393
mp 464 38089 38394
intro 38395
= 17 51
imp 38397 89
imp 889 285
imp 38398 38399
imp 350 38400
spec 435 5 2711
spec 38401 1 38402
mp 308 38403 2711
= 51 5
spec 36997 5 36998
mp 440 38406 2711
mp 38405 38407 32546
intro 38408
mp 431 38404 38409
spec 37610 1 37611
mp 201 38411 2711
mp 202 38410 38412
intro 38413
intro 38414
intro 38415
gen 38416
gen 38417
mp 445 38396 38418
intro 38419
mp 281 2711 2711
intro 38421
intro 38422
mp 283 2711 38423
intro 38424
dne 38425
spec 280 5 38426
mp 308 38427 2711
mp 431 38428 2711
mp 119 2711 38429
intro 38430
intro 38431
intro 38432
intro 38433
gen 38434
gen 38435
mp 436 38420 38436
intro 38437
= 386 183
imp 38439 89
all 38440
imp 38441 89
= 36781 380
imp 38443 89
all 38444
imp 38445 89
imp 38446 89
imp 38442 38447
imp 38448 89
imp 38449 89
all 38450
imp 38451 89
imp 428 38452
all 38453
= 386 0
imp 38455 89
all 38456
imp 38457 89
= 246 380
imp 38459 89
all 38460
imp 38461 89
imp 38462 89
imp 38458 38463
imp 38464 89
imp 38465 89
all 38466
imp 38467 89
ind 428
spec 38466 0 2711
mp 369 38470 2711
intro 38471
mp 38468 38469 38472
= 386 446
imp 38474 89
all 38475
imp 38476 89
s 446
+ 38478 1
= 38479 380
imp 38480 89
all 38481
imp 38482 89
imp 38483 89
imp 38477 38484
imp 38485 89
imp 38486 89
all 38487
imp 38488 89
imp 495 38489
spec 424 5 2711
spec 38490 1 38491
mp 405 38492 2711
mp 422 2711 38493
intro 38494
gen 38495
mp 427 2711 38496
intro 38497
dne 38498
intro 38499
gen 38500
mp 38454 38473 38501
mp 429 38438 38502
intro 38503
= 29054 183
imp 38505 89
all 38506
imp 38507 89
s 6
* 38509 38509
= 36781 38510
imp 38511 89
all 38512
imp 38513 89
imp 38514 89
imp 38508 38515
imp 38516 89
spec 420 208 2711
* 36780 36780
= 7 38519
imp 38520 89
all 38521
imp 38522 89
imp 38523 89
imp 29068 38524
imp 38525 89
= 8 29059
imp 38527 89
all 38528
imp 38529 89
= 380 1
imp 38530 38531
imp 29068 38532
spec 229 29071 2711
spec 38533 6 38534
imp 36804 89
= 8 406
imp 38537 89
all 38538
imp 38539 89
imp 38536 38540
spec 375 6 2711
spec 38541 29071 38542
mp 38447 38543 2711
mp 38508 38535 38544
mp 402 2711 2711
intro 38546
intro 38547
mp 404 2711 38548
intro 38549
dne 38550
mp 402 38545 38551
spec 393 208 2711
subst 38526 29071 6 38552 38553
mp 38517 38518 38554
intro 38555
mp 422 2711 38556
intro 38557
spec 420 1 2711
= 25 183
imp 38560 89
all 38561
imp 38562 89
imp 136 37412
imp 483 38564
= 8955 17
imp 38566 89
all 38567
imp 38568 89
imp 123 29030
imp 38569 38570
all 38571
spec 140 1089 2711
spec 38572 5 38573
spec 38565 6 38574
mp 398 38575 37968
spec 117 5 2711
mp 38563 38576 38577
mp 38442 2711 38578
mp 38446 38579 2711
intro 38580
mp 38449 38559 38581
intro 38582
mp 422 2711 38583
intro 38584
mp 38447 38558 38585
intro 38586
dne 38587
intro 38588
gen 38589
gen 38590
mp 425 38504 38591
intro 38592
mp 390 2711 22269
mp 384 38594 29074
intro 38595
gen 38596
mp 394 38593 38597
intro 38598
+ 1 1
+ 29050 38600
= 38601 29071
spec 382 38600 2711
+ 5 5
+ 378 38604
= 38605 1
+ 1 1089
+ 1 38607
+ 51 38608
= 1 380
* 246 246
* 26363 26363
= 38612 1
+ 246 38607
spec 37195 1 37196
spec 37194 38607 38615
* 1 246
+ 37219 38617
* 51 26363
* 5 26363
+ 38619 38620
= 38621 1
+ 246 38617
+ 26363 38620
= 38624 37192
= 38620 1
+ 52 1089
* 5 51
+ 38628 377
= 38629 31600
spec 53 1 2711
refl 38627
law 38632
subst 38630 52 1 38631 38633
* 5 246
+ 38628 59
= 38635 38636
spec 74 1 2711
spec 73 51 38638
spec 38637 1 38639
subst 38626 38627 38607 38634 38640
refl 38623
law 38642
subst 38625 38617 38607 38641 38643
+ 1 38620
= 38621 38645
= 38619 1
+ 362 2713
= 38648 1
+ 51 55
+ 51 2713
= 38651 246
refl 38650
law 38653
subst 38652 55 1 38030 38654
+ 1 2713
= 38648 38656
refl 37220
law 38658
subst 38657 362 51 37209 38659
subst 38649 38650 246 38655 38660
spec 37221 1 37222
subst 38647 37220 246 38661 38662
refl 38618
law 38664
subst 38646 37219 246 38663 38665
subst 38622 38623 38614 38644 38666
spec 26367 1 26368
spec 26366 246 38668
subst 38613 38618 38614 38667 38669
subst 38613 38614 38609 38616 38670
* 246 208
* 26363 6
= 38673 26364
refl 38672
law 38675
subst 38674 208 246 38037 38676
* 1 6
= 380 38678
refl 29071
law 38680
subst 38679 208 246 38037 38681
subst 38531 38672 38611 38677 38682
subst 38531 38611 38609 38671 38683
subst 38610 29071 38609 38684 38681
+ 51 1089
+ 38686 38600
+ 51 377
+ 38688 38604
= 38689 1
+ 1089 38600
+ 51 38691
+ 377 38604
+ 51 38693
= 38694 246
= 38693 1
+ 1089 1
+ 1 38697
+ 377 5
+ 5 38699
= 38700 8
= 386 31600
spec 15 1089 2711
spec 38702 1 38703
refl 38698
law 38705
subst 38701 38697 38607 38704 38706
+ 377 8
+ 5 386
= 38708 38709
+ 478 8
+ 5 479
= 38711 38712
all 38713
spec 34 1089 2711
spec 38714 1 38715
spec 38710 1 38716
subst 38696 38698 38608 38707 38717
refl 38692
law 38719
subst 38695 38691 38608 38718 38720
+ 38688 1
+ 51 386
= 38722 38723
spec 37195 1089 37196
spec 38724 38600 38725
subst 38690 38692 38609 38721 38726
+ 1 38604
= 38605 38728
= 378 1
+ 1089 51
spec 38702 51 38703
+ 377 51
= 1 38733
= 38733 1
+ 1089 0
s 38736
s 31552
= 38738 208
add0 1089
law 38740
refl 38737
law 38742
subst 38739 38736 1089 38741 38743
addS 1089 0
law 38745
subst 38735 38737 29050 38744 38746
refl 38731
law 38748
subst 38734 38731 29050 38747 38749
subst 38730 38731 38686 38732 38750
refl 38601
law 38752
subst 38729 29050 38686 38751 38753
subst 38606 38687 38609 38727 38754
subst 38606 38609 29071 38685 38755
mp 38602 38603 38756
intro 38757
gen 38758
mp 385 38599 38759
intro 38760
mp 201 2711 34808
intro 38762
dne 38763
intro 38764
gen 38765
gen 38766
mp 376 38761 38767
intro 38768
spec 225 1 2711
spec 224 5 38770
mp 219 38771 36370
spec 9732 1 9733
subst 278 1 5 2711 9487
mp 119 38773 38774
mp 123 2711 38775
intro 38776
mp 286 38772 38777
intro 38778
gen 38779
gen 38780
mp 372 38769 38781
intro 38782
+ 356 0
= 38784 0
spec 359 0 2711
= 38784 1
= 38784 3705
refl 38784
law 38789
subst 38788 356 0 11058 38790
subst 38787 1645 0 8797 38791
mp 38785 38786 38792
intro 38793
mp 361 2711 38794
= 26388 362
spec 364 0 2711
= 26388 1
= 1 362
refl 362
law 38800
subst 38799 362 51 37209 38801
subst 38798 51 362 38802 26392
mp 38796 38797 38803
intro 38804
mp 366 38795 38805
intro 38806
mp 369 38783 38807
intro 38808
= 6669 17
spec 36167 59 2711
* 717 69
= 38812 1
* 1138 5
= 38814 1
= 38814 64
refl 6668
law 38817
subst 38816 751 127 2711 38818
subst 38815 342 17 2711 38819
= 1 38814
spec 6992 1 6993
subst 38821 6668 6669 38822 38818
subst 38813 6668 17 38820 38823
mp 38810 38811 38824
intro 38825
mp 36169 2711 38826
intro 38827
gen 38828
mp 345 2711 38829
intro 38830
dne 38831
mp 32480 2711 38832
intro 38833
gen 38834
mp 345 2711 38835
intro 38836
dne 38837
intro 38838
intro 38839
gen 38840
gen 38841
gen 38842
mp 355 38809 38843
intro 38844
spec 297 1 2711
mp 271 38846 2711
mp 285 38847 2711
imp 608 89
imp 271 38849
imp 38850 89
imp 38851 89
imp 518 38852
imp 38853 89
imp 38854 89
all 38855
imp 38856 89
spec 38855 1 2711
spec 312 5 37591
mp 275 38859 2711
spec 9932 5 9933
spec 32233 5 32234
mp 32231 38862 32236
mp 440 38863 2711
mp 250 38861 38864
mp 9943 38865 9501
intro 38866
mp 310 38860 38867
mp 206 38868 9957
intro 38869
mp 9931 9956 38870
mp 254 36983 38871
mp 36979 38872 36989
mp 271 2711 38873
spec 324 1 2711
spec 323 5 38875
mp 275 38876 2711
mp 310 38877 38867
mp 219 38771 38878
mp 286 38879 2711
mp 329 38874 38880
intro 38881
mp 332 36465 38882
intro 38883
mp 335 38858 38884
intro 38885
intro 38886
mp 286 2711 2711
intro 38888
intro 38889
mp 288 2711 38890
intro 38891
dne 38892
mp 286 38887 38893
intro 38894
mp 277 2711 2711
intro 38896
intro 38897
mp 288 2711 38898
intro 38899
dne 38900
mp 277 38895 38901
intro 38902
mp 289 2711 2711
intro 38904
intro 38905
mp 291 2711 38906
intro 38907
dne 38908
mp 289 38903 38909
intro 38910
mp 291 2711 36467
intro 38912
dne 38913
mp 275 38911 38914
intro 38915
mp 292 38916 2711
mp 38857 2711 38917
intro 38918
gen 38919
mp 294 38848 38920
intro 38921
dne 38922
intro 38923
intro 38924
gen 38925
mp 341 38845 38926
intro 38927
= 33731 17
imp 38929 89
all 38930
imp 38931 89
= 128 163
imp 38933 89
all 38934
imp 38935 89
= 143 161
imp 38937 89
all 38938
imp 38939 89
= 162 5
imp 38941 89
all 38942
imp 38943 89
imp 38944 9724
imp 38940 38945
spec 27968 70 27969
spec 38946 5 38947
= 143 751
imp 38949 89
all 38950
imp 38951 89
imp 254 38952
spec 320 17 2711
spec 38953 1 38954
mp 254 38955 9960
mp 38936 38948 38956
imp 35299 38944
spec 125 70 2711
spec 38958 5 38959
mp 305 38960 2711
mp 38932 38957 38961
intro 38962
= 163 342
subst 38964 1 0 2711 32305
subst 35299 11053 0 11062 38965
subst 888 70 0 38966 35312
mp 309 2711 38967
intro 38968
mp 207 38963 38969
mp 132 2711 38970
intro 38971
gen 38972
mp 307 2711 38973
intro 38974
dne 38975
intro 38976
intro 38977
gen 38978
gen 38979
mp 325 38928 38980
intro 38981
+ 32708 1
= 38983 69
imp 38984 89
all 38985
imp 38986 89
= 25 32708
imp 38988 89
all 38989
imp 38990 89
* 127 51
= 128 38992
imp 38993 89
all 38994
imp 38995 89
+ 38992 1
= 38997 5
imp 38998 89
all 38999
imp 39000 89
imp 39001 136
imp 38996 39002
spec 9727 38628 9728
spec 39003 59 39004
= 5 38628
spec 9732 38628 9733
= 1 32708
refl 38628
law 39009
subst 39008 38628 5 37614 39010
mp 39006 39007 39011
mp 38991 39005 39012
= 38997 163
imp 39014 89
all 39015
imp 39016 89
imp 254 39017
imp 9778 39018
= 162 751
imp 39020 89
all 39021
imp 39022 89
imp 123 39023
imp 9788 39024
all 39025
spec 37707 5 37708
spec 39026 51 39027
spec 39019 1 39028
mp 9774 39029 9814
mp 254 39030 2711
mp 38987 39013 39031
intro 39032
gen 39033
gen 39034
mp 321 38982 39035
intro 39036
spec 303 1 2711
subst 275 5 0 2711 2711
mp 302 39038 39039
mp 206 2711 39040
intro 39041
intro 39042
intro 39043
gen 39044
gen 39045
mp 314 39037 39046
intro 39047
spec 49 1 2711
= 1 7894
refl 48
law 39051
subst 39050 48 5 2711 39052
subst 888 48 0 39049 39053
mp 309 2711 39054
intro 39055
gen 39056
mp 301 2711 39057
intro 39058
dne 39059
intro 39060
gen 39061
mp 304 39048 39062
intro 39063
imp 523 89
imp 39065 89
imp 277 39066
imp 39067 89
imp 39068 89
imp 518 39069
imp 39070 89
imp 39071 89
all 39072
imp 39073 89
spec 39072 1 2711
mp 286 38896 2711
intro 39076
mp 289 36465 39077
intro 39078
mp 292 39075 39079
intro 39080
mp 39074 2711 39081
intro 39082
dne 39083
intro 39084
intro 39085
gen 39086
mp 281 37050 39087
intro 39088
mp 284 2711 39089
intro 39090
dne 39091
intro 39092
intro 39093
gen 39094
mp 298 39064 39095
intro 39096
+ 17 51
+ 39098 1
= 39099 38012
imp 39100 89
all 39101
imp 39102 89
= 36187 18
imp 39104 89
all 39105
imp 39106 89
imp 39107 9720
all 39108
spec 181 5 2711
spec 39109 1 39110
spec 179 51 39111
= 184 38012
imp 39113 89
all 39114
imp 39115 89
= 39099 183
imp 39117 89
all 39118
imp 39119 89
+ 38325 1
= 39121 406
imp 39122 89
all 39123
imp 39124 89
= 39121 5
imp 39126 89
all 39127
imp 39128 89
imp 32035 39129
imp 39125 39130
+ 38327 1
= 39132 17
imp 39133 89
all 39134
imp 39135 89
= 39132 5
imp 39137 89
all 39138
imp 39139 89
imp 123 39140
imp 39136 39141
all 39142
spec 140 38012 2711
spec 39143 6 39144
spec 39131 37265 39145
= 38012 6
= 39098 1
imp 39148 39129
spec 125 38012 2711
spec 39149 6 39150
spec 7572 51 7573
= 1 39098
s 9492
= 39154 208
refl 38016
law 39156
subst 39155 9576 5 9582 39157
addS 5 0
law 39159
subst 39148 38016 6 39158 39160
refl 38012
law 39162
subst 39153 38012 6 39161 39163
subst 36799 38012 26363 39152 39164
subst 36858 6 26363 39165 36860
subst 39148 26363 6 39166 39152
mp 39147 39151 39167
mp 39120 39146 39168
= 7 38012
imp 39170 89
all 39171
imp 39172 89
spec 37547 37265 37552
mp 188 39174 2711
= 208 37265
spec 38005 37265 38006
subst 38013 37265 246 38011 38027
subst 38004 246 37265 39178 38037
mp 39176 39177 39179
mp 39173 39175 39180
mp 39116 39169 39181
mp 39103 39112 39182
intro 39183
gen 39184
gen 39185
mp 265 39097 39186
intro 39187
+ 362 1
= 39189 69
imp 39190 89
all 39191
imp 39192 89
= 39189 5
imp 39194 89
all 39195
imp 39196 89
imp 39197 254
imp 366 39198
spec 30916 362 30917
spec 39199 59 39200
= 51 362
imp 36978 254
spec 125 51 2711
spec 39203 362 39204
mp 39202 39205 38802
mp 366 39201 39206
= 39189 163
imp 39208 89
all 39209
imp 39210 89
imp 254 39211
imp 629 39212
+ 1323 1
= 39214 751
imp 39215 89
all 39216
imp 39217 89
imp 123 39218
imp 931 39219
all 39220
= 39214 163
imp 39222 89
all 39223
imp 39224 89
imp 123 39225
imp 629 39226
all 39227
all 39228
spec 172 51 2711
spec 39229 5 39230
spec 39221 51 39231
spec 39213 1 39232
mp 250 39233 2711
mp 254 39234 2711
mp 39193 39207 39235
intro 39236
intro 39237
gen 39238
gen 39239
mp 262 39188 39240
intro 39241
= 236 235
= 235 33141
imp 39244 33431
imp 37683 39245
= 33141 236
imp 39247 887
imp 9720 39248
all 39249
spec 241 5 2711
spec 39250 17 39251
spec 39246 1 39252
mp 965 39253 37717
* 127 6
= 1 39255
refl 235
law 39257
subst 39256 235 236 2711 39258
mp 39243 39254 39259
subst 523 5 17 39260 9500
mp 37 2711 39261
intro 39262
= 33141 235
= 127 17
imp 39264 39265
imp 147 39266
* 142 208
= 39268 236
imp 39269 29689
imp 27961 39270
all 39271
spec 241 17 2711
spec 39272 5 39273
spec 39267 1 39274
mp 132 39275 2711
mp 237 39276 2711
mp 37 2711 39277
intro 39278
mp 37712 39263 39279
intro 39280
dne 39281
intro 39282
gen 39283
gen 39284
gen 39285
mp 245 39242 39286
intro 39287
= 38678 0
= 142 143
subst 39290 0 1 9488 30996
subst 30990 128 17 2711 39291
intro 39292
= 36854 0
= 30154 0
imp 39295 206
spec 233 64 2711
spec 39296 1 39297
+ 2108 5
= 39299 1
* 5 183
= 1 39301
mulS 1 5
law 39303
refl 38678
law 39305
subst 39302 38678 36854 39304 39306
subst 39300 38678 0 2711 39307
mp 39294 39298 39308
mp 206 39293 39309
intro 39310
+ 39255 38678
+ 39255 0
= 39312 39313
+ 1 39301
= 39315 3705
= 39301 0
imp 39316 39317
* 17 406
+ 1 39319
= 39320 13
= 39319 5
imp 39321 39322
all 39323
spec 46 38678 2711
spec 39324 0 39325
spec 39318 39255 39326
* 142 183
+ 39328 39301
= 39329 1
* 128 6
* 9789 183
= 39332 1
* 17 6
* 127 183
= 39335 1
+ 39328 0
= 1 39337
add0 39255
law 39339
refl 39313
law 39341
subst 39338 39313 39255 39340 39342
= 1 39328
refl 39255
law 39345
subst 39344 39255 39334 2711 39346
subst 39336 39255 39313 39343 39347
* 1 183
= 39332 39349
refl 39331
law 39351
subst 39350 128 17 2711 39352
subst 39333 39334 39313 39348 39353
+ 2104 127
+ 64 39355
+ 1 39356
= 1 39332
* 9572 26363
+ 51 17
* 30193 39360
= 39361 1
+ 1 64
+ 39363 39355
+ 5 2108
+ 39365 1
+ 5 30154
= 39366 39367
spec 23 1 2711
spec 22 64 39369
spec 39368 39355 39370
* 1 26363
* 127 26363
+ 39372 39373
* 5 39360
* 142 39360
+ 39375 39376
= 39377 1
+ 39363 39373
+ 39365 39376
= 39380 39366
= 39376 1
+ 127 2104
spec 8171 2104 8172
+ 38992 163
+ 32740 161
= 39386 1
+ 127 163
+ 142 161
= 39389 143
refl 39388
law 39391
subst 39390 163 2104 6869 39392
= 39386 38311
spec 53 127 2711
refl 39385
law 39396
subst 39394 38992 127 39395 39397
subst 39387 39388 39383 39393 39398
* 142 246
+ 32740 753
= 39400 39401
all 26572
spec 74 127 2711
spec 39403 51 39404
spec 39402 5 39405
subst 39382 39385 39383 39399 39406
subst 39382 39383 39355 39384 39407
refl 39379
law 39409
subst 39381 39373 39355 39408 39410
+ 1 39376
= 39377 39412
= 39375 1
+ 52 64
+ 38628 2108
+ 1 2108
= 39416 39417
refl 39415
law 39419
subst 39418 52 1 38631 39420
spec 38637 5 38639
subst 39414 39415 39363 39421 39422
refl 39374
law 39424
subst 39413 39372 39363 39423 39425
subst 39378 39379 39364 39411 39426
* 30193 1
+ 59 753
= 39428 39429
spec 80 1 2711
spec 79 127 39431
spec 39430 26363 39432
subst 39362 39374 39364 39427 39433
subst 39362 39364 39357 39371 39434
* 9572 6
* 30193 183
= 39437 39428
refl 39436
law 39439
subst 39438 6 26363 39165 39440
subst 39350 128 9572 30300 39352
subst 39333 39436 39359 39441 39442
subst 39333 39359 39357 39435 39443
subst 39358 39331 39357 39444 39352
+ 39355 39363
+ 1017 142
+ 39447 39365
= 39448 1
+ 64 127
+ 1 39450
+ 2104 39451
+ 2108 142
+ 5 39453
+ 1017 39454
= 39455 1
+ 2104 39450
+ 1 39457
+ 1017 39453
+ 5 39459
= 39460 8
spec 30350 127 30351
refl 39458
law 39463
subst 39461 39457 39356 39462 39464
+ 1017 8
+ 5 9445
= 39466 39467
spec 30214 1 30215
spec 39468 39450 39469
subst 39456 39458 39357 39465 39470
+ 127 39363
+ 2104 39472
+ 142 39365
+ 1017 39474
= 39475 9445
= 39474 1
+ 127 64
+ 1 39478
+ 142 2108
+ 5 39480
= 39481 8
spec 8171 64 8172
refl 39479
law 39484
subst 39482 39478 39450 39483 39485
+ 142 8
+ 5 143
= 39487 39488
+ 717 8
+ 5 7602
= 39490 39491
all 39492
spec 34 127 2711
spec 39493 1 39494
spec 39489 64 39495
subst 39477 39479 39451 39486 39496
refl 39473
law 39498
subst 39476 39472 39451 39497 39499
+ 39447 1
+ 1017 143
= 39501 39502
spec 30392 127 30393
spec 39503 39363 39504
subst 39449 39473 39452 39500 39505
subst 39449 39452 39357 39471 39506
+ 39355 38678
+ 39447 39301
= 39509 39501
= 39301 1
= 39301 59
subst 39512 6 26363 39165 39306
subst 39511 39372 39363 39423 39513
refl 39508
law 39515
subst 39510 38678 39363 39514 39516
= 39329 39315
= 39328 1
= 39328 753
subst 39520 6 26363 39165 39346
subst 39519 39373 39355 39408 39521
refl 39312
law 39523
subst 39518 39255 39355 39522 39524
subst 39330 39508 39446 39517 39525
subst 39330 39446 39357 39507 39526
subst 39330 39357 39331 39445 39527
subst 39330 39331 39313 39354 39528
mp 39314 39327 39529
mp 39289 39311 39530
mp 39265 2711 39531
intro 39532
gen 39533
mp 131 2711 39534
intro 39535
dne 39536
intro 39537
intro 39538
gen 39539
gen 39540
gen 39541
mp 242 39288 39542
intro 39543
+ 5 208
= 39545 0
= 208 0
imp 39546 39547
imp 232 39548
all 39549
= 3705 0
imp 39551 1348
ind 232
mp 39552 39553 11112
= 9 0
nz 8
law 39556
s 18
= 39558 1
+ 17 6
= 1 39560
addS 5 1
law 39562
refl 39545
law 39564
subst 39561 39545 9 39563 39565
subst 39559 39545 0 2711 39566
mp 39555 39557 39567
intro 39568
dne 39569
intro 39570
intro 39571
gen 39572
mp 39550 39554 39573
gen 39574
mp 234 39544 39575
intro 39576
spec 37550 1 37551
spec 32037 5 39578
imp 889 32035
imp 136 39580
spec 225 5 2711
spec 39581 1 39582
mp 123 39583 2711
mp 202 39584 2711
mp 201 39579 39585
mp 219 39586 2711
mp 37922 37923 39587
intro 39588
dne 39589
intro 39590
intro 39591
gen 39592
gen 39593
mp 230 39577 39594
intro 39595
spec 449 1 2711
+ 446 5
= 39598 1
= 1 148
refl 150
law 39601
subst 39600 150 17 2711 39602
subst 624 17 150 39603 9482
= 39598 143
+ 51 9572
+ 127 208
+ 142 6
= 1 39608
= 39608 1
+ 127 246
+ 142 26363
= 39612 1
+ 51 128
+ 51 9789
= 39615 246
refl 39614
law 39617
subst 39616 128 9572 30300 39618
+ 142 246
+ 51 143
= 39620 39621
spec 39493 51 39494
spec 39622 1 39623
subst 39613 39614 39606 39619 39624
= 39608 143
refl 39607
law 39627
subst 39626 208 246 38037 39628
subst 39610 39611 39606 39625 39629
subst 39609 39607 39606 39630 39628
+ 38297 1
+ 38299 5
= 39633 1
+ 38299 1
= 39635 39621
spec 37195 127 37196
spec 39636 1 39637
subst 39634 39614 39606 39619 39638
= 39598 13
refl 488
law 39641
subst 39640 406 38297 38342 39642
subst 39599 39632 39606 39639 39643
subst 39599 39606 39607 39631 39644
subst 39605 208 5 36604 39645
subst 39599 150 17 39604 39646
mp 32028 39597 39647
intro 39648
mp 451 2711 39649
intro 39650
gen 39651
mp 211 7103 39652
intro 39653
dne 39654
mp 32031 2711 39655
intro 39656
= 127 128
subst 39658 0 1 9488 9598
subst 27973 25 5 2711 39659
mp 37 2711 39660
intro 39661
dne 39662
mp 32031 2711 39663
intro 39664
mp 207 39657 39665
intro 39666
dne 39667
mp 32031 2711 39668
intro 39669
gen 39670
mp 122 2711 39671
intro 39672
dne 39673
intro 39674
intro 39675
gen 39676
gen 39677
mp 226 39596 39678
intro 39679
= 8 183
imp 39681 89
all 39682
imp 39683 89
imp 373 39684
all 39685
imp 221 39686
all 39687
imp 112 89
imp 39689 567
all 39690
ind 221
mp 112 2711 9816
intro 39693
dne 39694
intro 39695
gen 39696
mp 39691 39692 39697
= 8 446
imp 39699 89
all 39700
imp 39701 89
spec 190 1 2711
spec 189 17 39703
spec 37714 1 2711
imp 9724 34260
spec 190 17 2711
spec 39706 1 39707
mp 136 39708 2711
subst 34236 208 5 36604 39709
mp 32031 2711 39710
intro 39711
mp 36366 39705 39712
mp 9692 39704 39713
subst 39702 208 5 36604 39714
mp 33307 2711 39715
intro 39716
gen 39717
mp 211 7103 39718
intro 39719
dne 39720
mp 39684 2711 39721
intro 39722
spec 112 6 2711
subst 38540 0 1 9488 39724
mp 39684 2711 39725
intro 39726
mp 207 39723 39727
intro 39728
dne 39729
intro 39730
gen 39731
intro 39732
gen 39733
mp 39688 39698 39734
mp 222 39680 39735
intro 39736
imp 39547 89
= 6 208
imp 39739 89
all 39740
imp 39741 89
imp 39738 39742
imp 213 39743
all 39744
= 0 208
imp 39746 89
all 39747
imp 39748 89
imp 1356 39749
ind 213
mp 39750 39751 11119
= 208 208
spec 39740 1 2711
refl 208
law 39755
mp 39753 39754 39756
intro 39757
intro 39758
intro 39759
gen 39760
mp 39745 39752 39761
mp 214 39737 39762
intro 39763
mp 201 39579 2711
spec 124 5 9856
subst 523 5 1 2711 9500
mp 278 39766 39767
mp 219 39765 39768
mp 37922 37923 39769
intro 39770
intro 39771
gen 39772
gen 39773
mp 205 39764 39774
intro 39775
nz 1
law 39777
= 39545 9576
+ 1 6
= 39780 3705
= 6 0
imp 39781 39782
+ 1 183
= 39784 13
= 183 5
imp 39785 39786
all 39787
spec 46 208 2711
spec 39788 0 39789
spec 39783 5 39790
= 39560 1
+ 183 5
= 39793 1
subst 39794 5 9576 9585 2711
+ 51 13
= 1 39793
+ 39360 5
= 39798 1
+ 51 18
= 39800 246
refl 37193
law 39802
subst 39801 8 13 7574 39803
+ 39360 1
+ 51 25
= 39805 39806
spec 37195 5 37196
spec 39807 1 39808
subst 39799 37193 39796 39804 39809
= 39793 13
refl 7
law 39812
subst 39811 6 26363 39165 39813
subst 39794 37192 39796 39810 39814
subst 39797 7 39796 39815 39813
+ 5 246
+ 17 26363
= 39818 1
+ 17 246
= 39820 39806
+ 127 8
+ 5 128
= 39822 39823
all 39824
spec 34 5 2711
spec 39825 51 39826
spec 39821 1 39827
subst 39819 37193 39796 39804 39828
= 39560 25
subst 39830 208 246 38037 39565
subst 39792 39817 39796 39829 39831
subst 39792 39796 7 39816 39832
subst 39792 7 9576 39795 39833
mp 39779 39791 39834
mp 39547 39778 39835
mp 89 2711 39836
intro 39837
gen 39838
mp 194 2711 39839
intro 39840
dne 39841
intro 39842
gen 39843
mp 197 39776 39844
intro 39845
spec 34278 1 2711
= 27284 208
= 1 150
refl 25
law 39850
subst 39849 25 5 2711 39851
subst 523 5 25 39852 9500
= 27284 1
+ 51 42
s 25
= 1 27285
= 27285 1
+ 42 51
+ 26441 51
= 39860 1
+ 1 39360
= 39817 37193
spec 34 1 2711
spec 33 51 39864
spec 39863 17 39865
+ 1 39098
+ 5 38325
= 39868 8
spec 26543 51 26544
refl 39867
law 39871
subst 39869 39098 39360 39870 39872
+ 26441 1
= 39874 39823
spec 22 17 39369
spec 39875 51 39876
subst 39861 39867 39862 39873 39877
subst 39861 39862 39855 39866 39878
s 42
= 1 39860
+ 42 0
s 39882
+ 26441 0
s 39884
= 39885 208
add0 42
law 39887
refl 39883
law 39889
subst 39886 39882 42 39888 39890
addS 42 0
law 39892
subst 39861 39883 39880 39891 39893
refl 39859
law 39895
subst 39881 39859 39880 39894 39896
= 27285 208
refl 39856
law 39899
subst 39898 25 42 26545 39900
subst 39858 39880 39859 39897 39901
subst 39858 39859 39855 39879 39902
subst 39857 39856 39855 39903 39900
+ 38297 5
= 39905 1
+ 51 150
= 39907 246
refl 39806
law 39909
subst 39908 25 42 26545 39910
= 39632 39614
spec 37195 17 37196
spec 39912 1 39913
subst 39906 39806 39855 39911 39914
= 27284 13
= 406 1
= 1 38325
= 38325 1
= 38330 208
refl 39154
law 39921
subst 39920 9492 17 9595 39922
addS 17 0
law 39924
subst 39919 39154 183 39923 39925
refl 39098
law 39927
subst 39918 39098 183 39926 39928
subst 39917 39098 39360 39870 39929
refl 184
law 39931
subst 39916 183 39360 39930 39932
subst 39854 39805 39855 39915 39933
subst 39854 39855 39856 39904 39934
subst 39848 25 5 39853 39935
mp 185 39847 39936
intro 39937
mp 34280 2711 39938
intro 39939
gen 39940
mp 122 2711 39941
intro 39942
dne 39943
intro 39944
gen 39945
gen 39946
mp 191 39846 39947
intro 39948
spec 145 1 2711
+ 128 5
= 39951 18
= 36187 128
= 9789 127
imp 39953 39954
= 9801 8
= 1925 5
imp 39956 39957
all 39958
spec 40 128 2711
spec 39959 17 39960
spec 39955 5 39961
+ 9789 17
= 39963 1
+ 1 26441
+ 148 5
= 1 39966
= 39966 1
+ 26942 5
= 39969 1
+ 5 9572
spec 39825 1 39826
spec 32 127 39972
+ 17 9789
= 39974 25
refl 39823
law 39976
subst 39975 128 9572 30300 39977
+ 26942 1
+ 17 143
= 39979 39980
= 174 39822
all 39982
spec 23 5 2711
spec 39983 127 39984
spec 39981 1 39985
subst 39970 39823 39971 39978 39986
subst 39970 39971 39965 39973 39987
= 39966 13
refl 174
law 39990
subst 39989 150 26441 27063 39991
subst 39968 39874 39965 39988 39992
subst 39967 174 39965 39993 39991
+ 9572 5
+ 30193 17
= 39996 1
+ 1 150
+ 5 148
= 39999 8
refl 39998
law 40001
subst 40000 150 26441 27063 40002
+ 30193 1
= 40004 39488
spec 22 127 39369
spec 40005 5 40006
subst 39997 39998 39965 40003 40007
= 39963 42
refl 39951
law 40010
subst 40009 128 9572 30300 40011
subst 39964 39995 39965 40008 40012
subst 39964 39965 174 39994 40013
subst 39964 174 18 2711 40014
mp 39952 39962 40015
mp 129 39950 40016
intro 40017
mp 147 2711 40018
intro 40019
gen 40020
mp 177 2711 40021
intro 40022
dne 40023
intro 40024
gen 40025
gen 40026
gen 40027
mp 182 39949 40028
intro 40029
= 30806 161
imp 40031 89
all 40032
imp 40033 89
= 30811 1234
imp 40035 89
all 40036
imp 40037 89
+ 2104 753
+ 1234 40039
= 40040 161
spec 40036 40039 2711
+ 1017 64
+ 1231 40043
= 40044 6747
* 1256 5
+ 1017 40046
+ 1231 40047
= 40048 30119
= 40048 1
= 1 30137
subst 40051 30135 30143 30311 30308
+ 3544 2104
+ 64 40053
+ 6647 40054
+ 7410 1017
+ 2108 40056
+ 6654 40057
= 40058 1
+ 6647 40053
+ 64 40060
+ 6654 40056
+ 2108 40062
= 40063 30154
= 40062 1
+ 6647 2104
+ 3544 40066
+ 6654 1017
+ 7410 40068
= 40069 30161
spec 8368 2104 8369
refl 40067
law 40072
subst 40070 40066 30141 40071 40073
spec 30173 2104 30174
subst 40065 40067 30142 40074 40075
refl 40061
law 40077
subst 40064 40060 30142 40076 40078
spec 30182 40053 30183
subst 40059 40061 30143 40079 40080
* 1259 1
+ 2104 40082
+ 6647 40083
+ 6654 40047
= 40085 8366
= 40047 1
+ 64 3544
+ 2104 40088
+ 2108 7410
+ 1017 40090
= 40091 1
+ 2104 3544
+ 64 40093
+ 1017 7410
+ 2108 40095
= 40096 30154
spec 9447 3544 9448
refl 40094
law 40099
subst 40097 40093 40053 40098 40100
spec 30350 3544 30351
subst 40092 40094 40054 40101 40102
= 40047 9445
= 40046 1
* 30190 1
* 30192 5
= 40107 1
+ 59 720
+ 69 2126
= 40110 1
+ 64 720
+ 2108 2126
= 40113 30154
refl 40112
law 40115
subst 40114 720 3544 7420 40116
= 40110 36390
refl 40109
law 40119
subst 40118 59 64 8978 40120
subst 40111 40112 40088 40117 40121
spec 30287 1 30293
subst 40108 40109 40088 40122 40123
= 40046 64
refl 40082
law 40126
subst 40125 1259 30190 30306 40127
subst 40105 40106 40088 40124 40128
refl 40083
law 40130
subst 40104 40082 40088 40129 40131
subst 40087 40089 40054 40103 40132
refl 40084
law 40134
subst 40086 40083 40054 40133 40135
+ 1 40047
= 40048 40137
+ 1234 40083
refl 40139
law 40140
subst 40138 1234 6647 6753 40141
subst 40050 40084 40055 40136 40142
subst 40050 40055 30143 40081 40143
subst 40050 30143 30135 40052 40144
subst 40049 128 17 30126 40145
subst 40045 1259 142 30115 40146
mp 40041 40042 40147
intro 40148
mp 40038 2711 40149
intro 40150
gen 40151
mp 131 2711 40152
intro 40153
dne 40154
mp 40034 2711 40155
intro 40156
gen 40157
mp 146 2711 40158
intro 40159
dne 40160
intro 40161
intro 40162
gen 40163
gen 40164
gen 40165
gen 40166
mp 173 40030 40167
intro 40168
+ 1492 1
= 40170 148
imp 40171 89
all 40172
imp 40173 89
= 1651 1492
imp 40175 89
all 40176
imp 40177 89
+ 1492 8
= 40179 148
spec 40176 8 2711
+ 1650 18
= 40182 9572
= 40182 27656
= 40182 1
+ 127 717
+ 5 40186
+ 1 40187
+ 1259 128
+ 1256 9789
= 1 40190
= 40190 1
+ 30190 9572
+ 30192 30193
= 40194 1
+ 1 40186
+ 5 40196
spec 32 40186 39972
+ 717 9572
+ 5 40199
+ 998 30193
+ 17 40201
= 40202 25
= 40201 1
+ 1 1492
+ 5 1650
= 40206 8
spec 7616 127 7617
refl 40205
law 40209
subst 40207 1492 40186 40208 40210
+ 1265 8
+ 5 21552
= 40212 40213
all 40214
spec 34 717 2711
spec 40215 1 40216
spec 35722 127 40217
subst 40204 40205 40196 40211 40218
refl 40200
law 40220
subst 40203 40199 40196 40219 40221
+ 30192 1
+ 17 2876
= 40223 40224
spec 39983 717 39984
spec 40225 9572 40226
subst 40195 40200 40197 40222 40227
subst 40195 40197 40188 40198 40228
+ 30190 128
+ 30192 9789
= 40231 40223
refl 40230
law 40233
subst 40232 128 9572 30300 40234
+ 1 9789
= 40190 40236
refl 40189
law 40238
subst 40237 1259 30190 30306 40239
subst 40192 40230 40193 40235 40240
subst 40192 40193 40188 40229 40241
subst 40191 40189 40188 40242 40239
+ 40186 13
+ 142 998
+ 40245 7299
= 40246 1
+ 1 30190
+ 127 40248
+ 5 30192
+ 142 40250
= 40251 1
+ 127 30190
+ 1 40253
+ 142 30192
+ 5 40255
= 40256 8
+ 142 25
= 40258 39980
spec 39493 5 39494
spec 40259 717 40260
refl 40254
law 40262
subst 40257 40253 40187 40261 40263
spec 39489 30190 39495
subst 40252 40254 40188 40264 40265
+ 717 13
+ 127 40267
+ 998 7299
+ 142 40269
= 40270 143
= 40269 1
+ 1 1259
+ 5 1256
= 40274 8
refl 40273
law 40276
subst 40275 1259 30190 30306 40277
spec 35722 5 40217
subst 40272 40273 40248 40278 40279
refl 40268
law 40281
subst 40271 40267 40248 40280 40282
+ 40245 1
+ 142 2876
= 40284 40285
= 30573 39490
all 40287
spec 23 127 2711
spec 40288 717 40289
spec 40286 13 40290
subst 40247 40268 40249 40283 40291
subst 40247 40249 40188 40266 40292
+ 40186 8
+ 40245 18
= 40295 40284
refl 40294
law 40297
subst 40296 8 13 7574 40298
+ 1 18
= 40182 40300
refl 40179
law 40302
subst 40301 1492 40186 40208 40303
subst 40185 40294 40244 40299 40304
subst 40185 40244 40188 40293 40305
subst 40185 40188 40189 40243 40306
subst 40184 128 17 30126 40307
subst 40183 1259 142 30115 40308
mp 40180 40181 40309
intro 40310
mp 40178 2711 40311
intro 40312
gen 40313
mp 131 2711 40314
intro 40315
dne 40316
mp 40174 2711 40317
intro 40318
gen 40319
mp 146 2711 40320
intro 40321
dne 40322
intro 40323
intro 40324
gen 40325
gen 40326
gen 40327
gen 40328
mp 160 40169 40329
intro 40330
= 39487 17
spec 9798 8 2711
+ 717 18
= 40334 1
= 40334 13
= 1 1925
refl 9789
law 40338
subst 40337 9789 127 2711 40339
subst 9494 127 9789 40340 9496
+ 1 30193
+ 1925 5
= 1 40343
= 40343 1
+ 17 717
+ 40346 5
= 40347 1
+ 5 8170
spec 32 142 39972
+ 17 1259
= 40351 25
spec 35490 1 35491
refl 39488
law 40354
subst 40352 143 8170 40353 40355
+ 40346 1
+ 17 7602
= 40357 40358
spec 39983 142 39984
spec 40359 1 40360
subst 40348 39488 40349 40356 40361
subst 40348 40349 40342 40350 40362
= 40343 13
spec 35490 5 35491
refl 36187
law 40366
subst 40364 9789 30193 40365 40367
subst 40345 40004 40342 40363 40368
subst 40344 36187 40342 40369 40367
+ 142 13
+ 717 7299
= 40372 1
+ 5 1925
= 40374 8
refl 40236
law 40376
subst 40375 9789 30193 40365 40377
spec 35723 1 35724
spec 39492 5 40379
subst 40373 40236 40342 40378 40380
= 40334 7602
refl 39487
law 40383
subst 40382 8 13 7574 40384
subst 40335 40371 40342 40381 40385
subst 40335 40342 36187 40370 40386
subst 40336 9789 127 40341 40387
subst 40335 128 17 30126 40388
mp 40332 40333 40389
intro 40390
mp 9800 2711 40391
intro 40392
gen 40393
mp 131 2711 40394
intro 40395
dne 40396
mp 9720 2711 40397
intro 40398
gen 40399
mp 131 2711 40400
intro 40401
dne 40402
intro 40403
intro 40404
gen 40405
gen 40406
gen 40407
mp 141 40331 40408
intro 40409
= 9576 1
spec 121 0 2711
= 9492 1
subst 40413 5 1 2711 9582
mp 40411 40412 40414
intro 40415
intro 40416
gen 40417
gen 40418
mp 126 40410 40419
intro 40420
= 37265 208
spec 115 51 2711
= 1 6
subst 40424 208 246 38037 39756
subst 38014 246 208 40425 38011
mp 40422 40423 40426
intro 40427
gen 40428
mp 118 40421 40429
intro 40430
spec 110 1 2711
mp 3 40432 9859
intro 40433
gen 40434
mp 113 40431 40435
intro 40436
= 3705 1
spec 105 0 2711
mp 40438 40439 38019
intro 40440
gen 40441
mp 108 40437 40442
intro 40443
= 11059 0
spec 100 0 2711
mul0 1
law 40447
mp 40445 40446 40448
intro 40449
gen 40450
mp 103 40444 40451
intro 40452
spec 95 1 2711
mp 56 40454 38030
intro 40455
gen 40456
mp 98 40453 40457
intro 40458
spec 90 51 2711
mp 53 40460 38631
intro 40461
gen 40462
mp 93 40459 40463
intro 40464
* 69 208
* 17 236
= 40466 40467
imp 84 40468
all 40469
* 59 0
* 5 11059
= 40471 40472
ind 84
* 69 0
= 40475 1
= 11053 70
= 1 32560
refl 11059
law 40479
subst 40478 11059 0 40448 40480
refl 32560
law 40482
subst 40477 0 11059 40481 40483
= 1 11053
subst 40485 32560 0 32568 40483
subst 9641 32560 40472 40484 40486
mul0 59
law 40488
subst 40476 0 40472 40487 40489
mp 40473 40474 40490
* 820 6
= 40492 1
+ 82 69
* 820 5
+ 40495 820
= 40496 1
+ 83 69
* 127 69
+ 40499 820
= 40500 1
+ 59 5
* 17 40502
+ 69 17
* 127 40504
= 40505 342
= 1 39334
mulS 5 1
law 40508
refl 236
law 40510
subst 40507 236 40502 40509 40511
refl 40503
law 40513
subst 40506 40502 236 40512 40514
= 1 40505
* 127 609
+ 40499 342
= 40517 40518
* 142 8
+ 751 753
= 40520 40521
all 40522
spec 74 17 2711
spec 40523 59 40524
spec 40519 5 40525
subst 40516 40503 40498 40526 40514
subst 40501 40503 40467 40515 40527
= 40496 17050
refl 40494
law 40530
subst 40529 82 83 2711 40531
subst 40497 40498 40467 40528 40532
mulS 69 1
law 40534
subst 40493 40494 40467 40533 40535
intro 40536
gen 40537
mp 40470 40491 40538
gen 40539
gen 40540
mp 87 40465 40541
intro 40542
* 2576 5
= 40544 1
* 5 2576
= 40546 1
+ 7029 64
+ 2104 2108
= 40549 1
+ 70 64
+ 163 2108
= 40552 33731
spec 66 1 2711
spec 65 5 40554
refl 40551
law 40556
subst 40553 64 59 40555 40557
= 40549 39417
spec 65 17 40554
refl 40548
law 40561
subst 40559 7029 70 40560 40562
subst 40550 40551 77 40558 40563
* 5 128
+ 2104 59
= 40565 40566
spec 73 17 38638
spec 40567 5 40568
subst 40547 40548 77 40564 40569
* 2576 1
* 1 2576
= 40571 40572
spec 66 18 2711
spec 40573 1 40574
subst 40545 7578 77 40570 40575
gen 40576
gen 40577
gen 40578
mp 81 40543 40579
intro 40580
* 17 39545
+ 69 235
= 40582 40583
imp 72 40584
all 40585
* 5 3705
+ 59 32560
= 40587 40588
ind 72
* 17 9576
= 40591 1
= 69 1
+ 59 0
+ 69 0
= 40595 609
refl 40594
law 40597
subst 40596 0 32560 40486 40598
= 1 40595
add0 59
law 40601
subst 40600 40594 59 40602 40598
subst 40593 40594 40588 40599 40603
= 40591 70
refl 40587
law 40606
subst 40605 3705 1 38019 40607
subst 40592 59 40588 40604 40608
mp 40589 40590 40609
* 127 39560
= 40611 1
* 17 9
* 127 39558
= 40614 1
+ 68 17
* 127 18
+ 40617 127
= 40618 1
+ 71 17
+ 820 163
+ 40621 127
= 40622 1
+ 70 17
+ 69 40624
+ 163 127
+ 820 40626
= 40627 821
mulS 17 1
law 40629
subst 39256 235 40624 40630 39258
refl 40625
law 40632
subst 40628 40624 235 40631 40633
+ 40621 1
+ 820 33731
= 40635 40636
+ 34023 1
+ 872 8
= 40638 40639
all 40640
spec 23 69 2711
spec 40641 70 40642
spec 40637 17 40643
subst 40623 40625 40583 40634 40644
= 40618 9572
refl 40616
law 40647
subst 40646 68 71 2711 40648
subst 40619 40620 40583 40645 40649
mulS 17 8
law 40651
subst 40615 40616 40583 40650 40652
= 40611 342
refl 40582
law 40655
subst 40654 39545 9 39563 40656
subst 40612 40613 40583 40653 40657
intro 40658
gen 40659
mp 40586 40610 40660
gen 40661
gen 40662
mp 75 40581 40663
intro 40664
* 208 5
= 236 40666
imp 65 40667
all 40668
= 11059 48
ind 65
subst 39050 48 0 39049 39052
subst 32561 0 48 40672 40448
mp 40670 40671 40673
= 39334 1
= 40504 1
+ 64 5
* 6 17
= 1 40678
spec 62 1 2711
spec 61 5 40680
refl 40666
law 40682
subst 40679 40666 40677 40681 40683
= 40504 42
refl 40502
law 40686
subst 40685 59 64 2711 40687
subst 40676 40677 40666 40684 40688
subst 40675 40502 40666 40689 40509
intro 40690
gen 40691
mp 40669 40674 40692
gen 40693
mp 67 40665 40694
intro 40695
* 6 208
+ 236 208
= 40697 40698
imp 61 40699
all 40700
+ 11059 0
= 36730 40702
ind 61
= 36734 1
+ 32560 0
= 1 40706
add0 11059
law 40708
refl 40702
law 40710
subst 40707 40702 11059 40709 40711
subst 9641 11059 40702 40712 40481
subst 40705 0 40702 40713 36738
mp 40703 40704 40714
* 183 6
= 40716 1
+ 34293 183
= 40718 1
+ 60 6
+ 69 5
+ 40721 183
= 40722 1
+ 60 5
s 40724
+ 40721 17
s 40726
= 40727 1
+ 40502 1
s 40729
+ 40504 5
s 40731
= 40732 1
+ 40502 208
+ 40504 6
= 40735 39780
refl 40734
law 40737
subst 40736 40502 236 40512 40738
= 1 40735
addS 40502 1
law 40741
subst 40740 40734 40730 40742 40738
subst 40733 40734 40698 40739 40743
= 40727 208
+ 40721 1
+ 609 5
= 40746 40747
+ 33965 1
+ 821 5
= 40749 40750
all 40751
spec 29 59 2711
spec 40752 1 40753
spec 40748 5 40754
refl 40725
law 40756
subst 40745 40724 40729 40755 40757
subst 40728 40730 40698 40744 40758
addS 60 5
law 40760
subst 40723 40725 40698 40759 40761
= 40718 39784
subst 40763 58 60 2711 36867
subst 40719 40720 40698 40762 40764
mulS 6 1
law 40766
subst 40717 36865 40698 40765 40767
intro 40768
gen 40769
mp 40701 40715 40770
gen 40771
mp 63 40696 40772
intro 40773
* 51 208
= 40775 208
imp 56 40776
all 40777
= 1360 0
ind 56
mp 40779 40780 29871
* 51 6
= 40782 1
+ 55 51
+ 2713 51
= 40785 1
+ 55 0
s 40787
+ 2713 0
s 40789
= 40790 1
subst 38029 55 1 2711 38032
= 40790 208
add0 55
law 40794
refl 40788
law 40796
subst 40793 40787 55 40795 40797
subst 40791 38000 208 40792 40798
addS 55 0
law 40800
subst 40786 40788 208 40799 40801
mulS 51 1
law 40803
subst 40783 40784 208 40802 40804
intro 40805
gen 40806
mp 40778 40781 40807
mp 57 40774 40808
intro 40809
= 38628 1
+ 11059 1
+ 32560 5
= 40813 1
= 40813 13
refl 40812
law 40816
subst 40815 11059 0 40448 40817
subst 40814 2 1 9859 40818
mulS 1 0
law 40820
subst 40811 40812 1 40819 40821
gen 40822
mp 54 40810 40823
intro 40824
* 0 208
= 40826 0
imp 49 40827
all 40828
= 356 0
ind 49
mp 40830 40831 11058
* 0 6
= 40833 1
+ 48 0
+ 7894 0
= 40836 1
add0 48
law 40838
subst 40837 48 0 2711 40839
mulS 0 1
law 40841
subst 40834 40835 0 40840 40842
intro 40843
gen 40844
mp 40829 40832 40845
mp 50 40825 40846
intro 40847
= 128 25
imp 40849 39265
= 143 8
imp 40851 29689
all 40852
spec 40 17 2711
spec 40853 5 40854
spec 40850 1 40855
= 26441 1
spec 14 5 38010
subst 40857 13 8 40858 2711
subst 28041 42 8 40859 26545
mp 36 40856 40860
intro 40861
gen 40862
gen 40863
gen 40864
mp 47 40848 40865
intro 40866
+ 17 208
= 40868 39545
imp 40869 37
imp 38 40870
all 40871
= 9576 3705
imp 40873 119
ind 38
subst 40413 3705 1 38019 2711
subst 888 9576 1 40876 9585
intro 40877
mp 40874 40875 40878
= 39856 9
inj 25 8
law 40881
+ 127 6
= 40883 1
subst 40884 39545 9 39563 2711
= 1 40883
addS 17 1
law 40887
refl 40868
law 40889
subst 40886 40868 39856 40888 40890
subst 39858 40868 9 40885 40891
mp 40880 40882 40892
mp 36 2711 40893
intro 40894
intro 40895
gen 40896
mp 40872 40879 40897
gen 40898
gen 40899
mp 41 40867 40900
intro 40901
+ 127 18
= 40903 1
+ 2576 5
= 40905 1
+ 7299 1
+ 8043 1
+ 17 128
= 40908 40909
spec 39983 17 39984
spec 40910 1 40911
= 40905 13
spec 26543 5 26544
refl 19
law 40915
subst 40913 18 7299 40914 40916
subst 40906 40907 31 40912 40917
= 1 40905
+ 127 25
= 9749 40920
= 36187 39487
all 40922
spec 23 17 2711
spec 40923 5 40924
spec 40921 1 40925
subst 40919 19 20 40926 40916
subst 40904 19 31 40918 40927
gen 40928
gen 40929
gen 40930
mp 35 40902 40931
intro 40932
+ 17 13
+ 150 17
= 1 40935
spec 40923 1 40924
spec 39982 5 40937
refl 26
law 40939
subst 40936 26 40934 40938 40940
= 40903 128
refl 20
law 40943
subst 40942 8 13 7574 40944
subst 40904 40934 26 40941 40945
subst 40906 20 26 40946 40926
gen 40947
gen 40948
gen 40949
mp 30 40933 40950
intro 40951
+ 18 208
+ 17 39545
= 40953 40954
imp 21 40955
all 40956
+ 8 0
+ 5 3705
= 40958 40959
ind 21
+ 18 0
= 40962 1
= 18 25
= 1 9576
refl 3705
law 40966
subst 40965 3705 1 38019 40967
refl 8
law 40969
subst 40964 1 3705 40968 40970
add0 8
law 40972
subst 40963 8 40959 40971 40973
mp 40960 40961 40974
+ 2576 6
= 40976 1
s 19
s 40905
= 40979 1
s 20
s 40903
= 40982 1
+ 17 9
+ 127 39558
= 40985 128
refl 40984
law 40987
subst 40986 9 39545 39566 40988
= 1 40985
addS 17 8
law 40991
subst 40990 40984 40981 40992 40988
subst 40983 40984 40954 40989 40993
= 40979 208
refl 40978
law 40996
subst 40995 19 20 2711 40997
subst 40980 40981 40954 40994 40998
addS 18 1
law 41000
subst 40977 40978 40954 40999 41001
intro 41002
gen 41003
mp 40957 40975 41004
gen 41005
gen 41006
mp 24 40952 41007
intro 41008
+ 208 5
= 39545 41010
imp 14 41011
all 41012
= 3705 2
ind 14
subst 40411 1 2 9860 38019
mp 41014 41015 41016
s 13
+ 6 17
= 1 41019
spec 11 1 2711
spec 10 5 41021
refl 41010
law 41023
subst 41020 41010 41018 41022 41024
= 39558 208
refl 9
law 41027
subst 41026 8 13 2711 41028
subst 39559 41018 41010 41025 41029
subst 39792 9 41010 41030 39563
intro 41031
gen 41032
mp 41013 41017 41033
gen 41034
mp 16 41009 41035
intro 41036
+ 6 208
s 39545
= 41038 41039
imp 10 41040
all 41041
+ 208 0
= 41043 38015
ind 10
+ 6 0
= 41046 1
subst 39739 1 3705 40968 39756
add0 208
law 41049
subst 41047 208 38015 41048 41050
mp 41044 41045 41051
+ 183 6
= 41053 1
s 7
s 39793
= 41056 1
s 9
s 39558
= 41059 208
refl 41058
law 41061
subst 41060 9 39545 39566 41062
= 41056 208
refl 41055
law 41065
subst 41064 7 9 2711 41066
subst 41057 41058 41039 41063 41067
addS 6 1
law 41069
subst 41054 41055 41039 41068 41070
intro 41071
gen 41072
mp 41042 41052 41073
gen 41074
mp 12 41037 41075
intro 41076
+ 0 208
= 41078 208
imp 3 41079
all 41080
= 1645 0
ind 3
mp 41082 41083 8797
+ 0 6
= 41085 1
s 2
s 1217
= 41088 208
refl 41087
law 41090
subst 41089 2 1 2711 41091
addS 0 1
law 41093
subst 41086 41087 208 41092 41094
intro 41095
gen 41096
mp 41081 41084 41097
mp 4 41077 41098"
run_cmd ZsqrtdStrictPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdStrictReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdStrictPA.Peanis.Derives .pa [] target :=
  (ZsqrtdStrictPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdStrictPA.Peanis.Env) : ZsqrtdStrictPA.Peanis.Holds ρ target :=
  ZsqrtdStrictPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdStrictPA.Peanis.Derives .pa [] .bot := ZsqrtdStrictPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, ((n0 = (n13 * n13)) → False)) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → (((((((n1 = 0) → False) → (n3 = 0)) → ((((((n1 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n1) * n1) + n13) = ((n0 * n4) * n4)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n3) * n3) + n13) = (((Nat.succ 0) * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → False) → (((((((n5 = 0) → False) → (n7 = 0)) → ((((((n5 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n5) * n5) + n13) = ((n0 * n8) * n8)) → False)) → False)) → ((((n7 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n7) * n7) + n13) = (((Nat.succ 0) * n6) * n6)) → False)) → False)) → False)) → False) → False)) → False) → False) → ((((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) + n10) = ((((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8))) + n9)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + n12) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + n11)) → ((((((n9 = 0) → False) → (n11 = 0)) → ((((((n9 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n9) * n9) + n13) = ((n0 * n12) * n12)) → False)) → False)) → ((((n11 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n11) * n11) + n13) = (((Nat.succ 0) * n10) * n10)) → False)) → False)) → False)) → False) → False)) → False) → False))))))))))))))))))))))))) :=
  ZsqrtdStrictPA.Peanis.export_negative verified ZsqrtdStrictPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, ((n0 = (n13 * n13)) → False)) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((((n1 = 0) → False) → (n3 = 0)) ∧ ((((n1 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n1) * n1) + n13) = ((n0 * n4) * n4)))) ∧ (((n3 = 0) → False) → (∃ n13 : Nat, ((((n0 * n3) * n3) + n13) = (((Nat.succ 0) * n2) * n2)))))) → False) → ((((((n5 = 0) → False) → (n7 = 0)) ∧ ((((n5 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n5) * n5) + n13) = ((n0 * n8) * n8)))) ∧ (((n7 = 0) → False) → (∃ n13 : Nat, ((((n0 * n7) * n7) + n13) = (((Nat.succ 0) * n6) * n6)))))) → False) → ((((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) + n10) = ((((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8))) + n9)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + n12) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + n11)) → (((((n9 = 0) → False) → (n11 = 0)) ∧ ((((n9 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n9) * n9) + n13) = ((n0 * n12) * n12)))) ∧ (((n11 = 0) → False) → (∃ n13 : Nat, ((((n0 * n11) * n11) + n13) = (((Nat.succ 0) * n10) * n10)))))) → False))))))))))))))))))))))))) :=
  ZsqrtdStrictPA.Peanis.export_correct verified ZsqrtdStrictPA.Peanis.emptyEnv em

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
end ZsqrtdStrictReplay
