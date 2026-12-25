-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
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

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
= 3 3
imp 12 10
s 4
+ 14 1
v n1
* 4 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
v n2
* 1 18
+ 24 4
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 22 30
imp 31 6
s 23
+ 33 1
v n6
= 34 35
imp 36 6
all 37
imp 38 6
s 16
+ 40 1
* 33 0
s 42
= 41 43
imp 44 6
all 45
imp 46 6
v n4
* 1 43
+ 49 16
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
v n8
* 16 58
s 59
+ 60 1
s 33
* 62 0
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 48 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 0
+ 82 1
s 48
* 84 16
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 0
= 23 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 81 100
imp 101 6
imp 102 6
imp 32 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 1 23
= 112 3
imp 113 6
imp 111 114
imp 115 6
imp 116 6
all 117
imp 118 6
= 15 0
imp 120 6
all 121
imp 122 6
imp 12 6
* 0 1
= 125 23
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 123 131
imp 132 6
imp 119 133
imp 134 6
imp 135 6
imp 13 136
imp 137 6
imp 138 6
imp 11 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 144 10
all 145
all 146"
noncomputable def certificate : Peanis.Proof :=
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 7 17
imp 195 80
all 196
imp 197 80
imp 174 198
all 199
all 200
s 118
+ 202 1
v n5
s 204
= 203 205
imp 206 80
all 207
imp 208 80
* 202 5
+ 210 103
= 211 204
* 202 1
+ 213 17
= 214 204
imp 215 178
imp 212 216
imp 209 217
all 218
all 219
all 220
all 221
all 222
all 223
s 103
= 151 225
imp 226 80
all 227
imp 228 80
* 225 1
+ 230 17
= 231 118
imp 232 80
all 233
imp 234 80
imp 235 80
imp 229 236
imp 237 80
= 7 225
imp 239 80
all 240
imp 241 80
+ 230 5
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 242 248
imp 249 80
imp 250 95
imp 238 251
all 252
all 253
all 254
all 255
* 150 103
s 257
= 7 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 5
= 118 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
* 258 1
+ 272 5
= 273 118
imp 274 80
all 275
imp 276 80
imp 277 80
imp 262 278
imp 279 80
imp 271 280
all 281
all 282
all 283
all 284
* 225 118
s 286
= 151 287
imp 288 80
all 289
imp 290 80
* 1 287
+ 292 17
= 204 293
imp 294 80
all 295
imp 296 80
imp 297 80
imp 291 298
imp 299 80
= 7 287
imp 301 80
all 302
imp 303 80
+ 292 5
= 204 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 304 310
imp 311 80
imp 312 95
imp 300 313
all 314
all 315
all 316
all 317
all 318
s 51
+ 320 1
* 51 5
s 322
= 321 323
imp 324 80
all 325
imp 326 80
* 1 323
+ 328 51
= 17 329
imp 330 80
all 331
imp 332 80
imp 333 80
imp 327 334
imp 335 80
= 151 0
imp 337 80
all 338
imp 339 80
v n6
* 5 341
s 342
+ 343 1
s 150
* 345 103
s 346
= 344 347
imp 348 80
all 349
imp 350 80
* 1 347
+ 352 342
= 118 353
imp 354 80
all 355
imp 356 80
imp 357 80
imp 351 358
imp 359 80
imp 271 360
imp 340 361
all 362
all 363
+ 225 1
= 365 323
imp 366 80
all 367
imp 368 80
+ 328 103
= 17 370
imp 371 80
all 372
imp 373 80
imp 374 80
imp 369 375
imp 376 80
imp 377 80
imp 364 378
imp 379 80
imp 380 80
imp 336 381
imp 382 80
imp 383 80
all 384
imp 385 80
imp 386 80
all 387
imp 388 80
= 1 51
imp 389 390
all 391
all 392
+ 51 1
= 394 6
imp 395 80
all 396
imp 397 80
all 398
= 243 17
imp 400 80
all 401
imp 402 80
imp 403 80
imp 242 404
imp 405 80
imp 406 80
all 407
imp 408 80
all 409
all 410
imp 280 271
all 412
all 413
all 414
all 415
imp 271 80
all 417
imp 418 80
all 419
all 420
all 421
s 341
= 151 423
imp 424 80
all 425
imp 426 80
v n7
* 5 428
s 429
+ 430 1
= 431 347
imp 432 80
all 433
imp 434 80
+ 352 429
= 118 436
imp 437 80
all 438
imp 439 80
imp 440 80
imp 435 441
imp 442 80
imp 271 443
imp 427 444
all 445
all 446
s 202
* 448 5
s 449
= 365 450
imp 451 80
all 452
imp 453 80
* 1 450
+ 455 103
= 17 456
imp 457 80
all 458
imp 459 80
imp 460 80
imp 454 461
imp 462 80
imp 463 80
imp 447 464
imp 465 80
imp 466 80
imp 336 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 472 80
all 473
imp 474 80
= 151 428
imp 476 80
all 477
imp 478 80
v n8
* 5 480
s 481
+ 482 1
= 483 347
imp 484 80
all 485
imp 486 80
+ 352 481
= 118 488
imp 489 80
all 490
imp 491 80
imp 492 80
imp 487 493
imp 494 80
imp 271 495
imp 479 496
all 497
all 498
* 205 5
s 500
= 365 501
imp 502 80
all 503
imp 504 80
* 1 501
+ 506 103
= 17 507
imp 508 80
all 509
imp 510 80
imp 511 80
imp 505 512
imp 513 80
imp 514 80
imp 499 515
imp 516 80
imp 517 80
imp 336 518
imp 519 80
imp 520 80
all 521
imp 522 80
imp 523 80
all 524
imp 525 80
* 1 103
= 5 527
imp 528 80
imp 526 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 475 534
all 535
all 536
all 537
= 203 501
imp 539 80
all 540
imp 541 80
+ 506 118
= 17 543
imp 544 80
all 545
imp 546 80
imp 547 80
imp 542 548
imp 549 80
imp 550 80
imp 499 551
imp 552 80
imp 553 80
imp 336 554
imp 555 80
imp 556 80
all 557
imp 558 80
imp 559 80
all 560
imp 561 80
imp 526 95
imp 562 563
all 564
all 565
all 566
all 567
+ 204 1
= 569 51
imp 570 80
all 571
imp 572 80
= 17 0
imp 573 574
= 103 0
imp 576 574
= 151 480
imp 578 80
all 579
imp 580 80
v n10
* 5 582
s 583
+ 584 1
= 585 347
imp 586 80
all 587
imp 588 80
+ 352 583
= 118 590
imp 591 80
all 592
imp 593 80
imp 594 80
imp 589 595
imp 596 80
imp 271 597
imp 581 598
all 599
all 600
* 423 5
s 602
= 365 603
imp 604 80
all 605
imp 606 80
* 1 603
+ 608 103
= 17 609
imp 610 80
all 611
imp 612 80
imp 613 80
imp 607 614
imp 615 80
imp 616 80
imp 601 617
imp 618 80
imp 619 80
imp 336 620
imp 621 80
imp 622 80
all 623
imp 624 80
imp 625 80
all 626
imp 627 80
* 1 17
= 629 118
imp 630 80
imp 628 631
imp 632 80
imp 633 80
all 634
imp 635 80
= 321 204
imp 637 80
all 638
imp 639 80
imp 576 80
* 204 1
= 642 17
imp 643 80
all 644
imp 645 80
imp 646 80
imp 641 647
imp 640 648
imp 649 80
imp 636 650
imp 651 80
imp 652 80
imp 577 653
imp 654 80
imp 655 80
imp 575 656
imp 657 80
v n9
* 5 659
s 660
+ 661 1
= 662 347
imp 663 80
all 664
imp 665 80
+ 352 660
= 118 667
imp 668 80
all 669
imp 670 80
imp 671 80
imp 666 672
imp 673 80
imp 271 674
imp 479 675
all 676
all 677
imp 678 515
imp 679 80
imp 680 80
imp 336 681
imp 682 80
imp 683 80
all 684
imp 685 80
imp 686 80
all 687
imp 688 80
= 61 103
imp 689 690
imp 658 691
all 692
all 693
all 694
all 695
all 696
* 5 204
s 698
+ 699 1
= 700 347
imp 701 80
all 702
imp 703 80
+ 352 698
= 118 705
imp 706 80
all 707
imp 708 80
imp 709 80
imp 704 710
imp 711 80
imp 271 712
imp 340 713
all 714
all 715
imp 336 80
imp 716 717
imp 718 80
imp 719 80
imp 336 720
imp 721 80
imp 722 80
all 723
imp 724 80
imp 725 80
all 726
imp 727 80
all 728
= 119 51
imp 730 80
all 731
imp 732 80
= 5 0
imp 733 734
imp 574 734
imp 690 80
imp 689 737
imp 738 80
imp 739 80
all 740
imp 741 80
= 321 118
imp 743 80
all 744
imp 745 80
imp 574 80
* 118 1
= 748 5
imp 749 80
all 750
imp 751 80
imp 752 80
imp 747 753
imp 746 754
imp 755 80
imp 742 756
imp 757 80
imp 758 80
imp 736 759
imp 760 80
imp 761 80
imp 735 762
imp 763 80
= 1 17
imp 734 765
imp 764 766
all 767
all 768
all 769
all 770
= 104 51
imp 772 80
all 773
imp 774 80
imp 775 734
= 0 0
imp 777 734
= 61 0
imp 779 80
imp 526 780
imp 781 80
imp 782 80
all 783
imp 784 80
= 321 103
imp 786 80
all 787
imp 788 80
imp 777 80
* 103 1
= 791 5
imp 792 80
all 793
imp 794 80
imp 795 80
imp 790 796
imp 789 797
imp 798 80
imp 785 799
imp 800 80
imp 801 80
imp 778 802
imp 803 80
imp 804 80
imp 776 805
imp 806 80
imp 807 734
all 808
all 809
all 810
imp 775 165
imp 777 165
= 151 341
imp 814 80
all 815
imp 816 80
imp 817 496
all 818
all 819
s 210
= 365 821
imp 822 80
all 823
imp 824 80
* 1 821
+ 826 103
= 17 827
imp 828 80
all 829
imp 830 80
imp 831 80
imp 825 832
imp 833 80
imp 834 80
imp 820 835
imp 836 80
imp 837 80
imp 336 838
imp 839 80
imp 840 80
all 841
imp 842 80
imp 843 80
all 844
imp 845 80
= 629 0
imp 847 80
imp 846 848
imp 849 80
imp 850 80
all 851
imp 852 80
= 791 17
imp 854 80
all 855
imp 856 80
imp 857 80
imp 790 858
imp 789 859
imp 860 80
imp 853 861
imp 862 80
imp 863 80
imp 813 864
imp 865 80
imp 866 80
imp 812 867
imp 868 80
imp 869 80
all 870
hyp
imp 689 780
imp 873 80
imp 874 80
all 875
imp 876 80
imp 790 753
imp 746 878
imp 879 80
imp 877 880
imp 881 80
imp 882 80
imp 778 883
imp 884 80
imp 885 80
imp 735 886
imp 887 80
imp 734 165
imp 888 889
imp 573 734
imp 479 598
all 892
all 893
imp 894 515
imp 895 80
imp 896 80
imp 336 897
imp 898 80
imp 899 80
all 900
imp 901 80
imp 902 80
all 903
imp 904 80
imp 905 780
imp 906 80
imp 907 80
all 908
imp 909 80
= 642 5
imp 911 80
all 912
imp 913 80
imp 914 80
imp 790 915
imp 640 916
imp 917 80
imp 910 918
imp 919 80
imp 920 80
imp 778 921
imp 922 80
imp 923 80
imp 891 924
imp 925 80
imp 926 889
all 927
+ 341 1
= 929 51
imp 930 80
all 931
imp 932 80
imp 933 734
v n11
* 5 935
s 936
+ 937 1
= 938 347
imp 939 80
all 940
imp 941 80
+ 352 936
= 118 943
imp 944 80
all 945
imp 946 80
imp 947 80
imp 942 948
imp 949 80
imp 271 950
imp 479 951
all 952
all 953
imp 954 515
imp 955 80
imp 956 80
imp 336 957
imp 958 80
imp 959 80
all 960
imp 961 80
imp 962 80
all 963
imp 964 80
imp 965 737
imp 966 80
imp 967 80
all 968
imp 969 80
= 321 341
imp 971 80
all 972
imp 973 80
* 341 1
= 975 5
imp 976 80
all 977
imp 978 80
imp 979 80
imp 747 980
imp 974 981
imp 982 80
imp 970 983
imp 984 80
imp 985 80
imp 736 986
imp 987 80
imp 988 80
imp 934 989
imp 990 80
imp 991 766
all 992
all 993
spec 770 17 872
spec 994 0 995
spec 928 1 996
spec 890 5 997
mp 869 998 872
imp 888 734
imp 926 734
all 1001
spec 810 17 872
spec 1002 1 1003
spec 1000 5 1004
mp 869 1005 872
mp 165 999 1006
mp 734 872 1007
intro 1008
gen 1009
mp 871 872 1010
intro 1011
dne 1012
intro 1013
gen 1014
gen 1015
intro 1016
refl 0
law 1018
mp 777 872 1019
intro 1020
mp 798 872 872
intro 1022
intro 1023
mp 800 872 1024
intro 1025
dne 1026
mp 798 1021 1027
intro 1028
mp 785 872 872
intro 1030
intro 1031
mp 800 872 1032
intro 1033
dne 1034
mp 785 1029 1035
intro 1036
mp 801 872 872
intro 1038
intro 1039
mp 803 872 1040
intro 1041
dne 1042
mp 801 1037 1043
intro 1044
mp 778 872 872
intro 1046
intro 1047
mp 803 872 1048
intro 1049
dne 1050
mp 778 1045 1051
intro 1052
mp 804 872 872
intro 1054
intro 1055
mp 806 872 1056
intro 1057
dne 1058
mp 804 1053 1059
intro 1060
mp 776 872 872
intro 1062
intro 1063
mp 806 872 1064
intro 1065
dne 1066
mp 776 1061 1067
intro 1068
mp 807 1069 872
intro 1070
gen 1071
gen 1072
gen 1073
mp 811 1017 1074
intro 1075
= 321 821
imp 1077 80
all 1078
imp 1079 80
+ 826 51
= 17 1081
imp 1082 80
all 1083
imp 1084 80
imp 1085 80
imp 1080 1086
imp 1087 80
imp 1088 80
imp 820 1089
imp 1090 80
imp 1091 80
imp 336 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 933 576
= 118 0
imp 1102 576
= 151 659
imp 1104 80
all 1105
imp 1106 80
imp 1107 951
all 1108
all 1109
s 428
* 1111 5
s 1112
= 365 1113
imp 1114 80
all 1115
imp 1116 80
* 1 1113
+ 1118 103
= 17 1119
imp 1120 80
all 1121
imp 1122 80
imp 1123 80
imp 1117 1124
imp 1125 80
imp 1126 80
imp 1110 1127
imp 1128 80
imp 1129 80
imp 336 1130
imp 1131 80
imp 1132 80
all 1133
imp 1134 80
imp 1135 80
all 1136
imp 1137 80
= 629 204
imp 1139 80
imp 1138 1140
imp 1141 80
imp 1142 80
all 1143
imp 1144 80
imp 1102 80
= 975 17
imp 1147 80
all 1148
imp 1149 80
imp 1150 80
imp 1146 1151
imp 974 1152
imp 1153 80
imp 1145 1154
imp 1155 80
imp 1156 80
imp 1103 1157
imp 1158 80
imp 1159 80
imp 1101 1160
imp 1161 80
= 61 118
imp 628 1163
imp 1162 1164
all 1165
+ 428 1
= 1167 51
imp 1168 80
all 1169
imp 1170 80
imp 1171 574
= 204 0
imp 1173 574
v n12
* 5 1175
s 1176
+ 1177 1
= 1178 347
imp 1179 80
all 1180
imp 1181 80
+ 352 1176
= 118 1183
imp 1184 80
all 1185
imp 1186 80
imp 1187 80
imp 1182 1188
imp 1189 80
imp 271 1190
imp 581 1191
all 1192
all 1193
imp 1194 617
imp 1195 80
imp 1196 80
imp 336 1197
imp 1198 80
imp 1199 80
all 1200
imp 1201 80
imp 1202 80
all 1203
imp 1204 80
= 629 341
imp 1206 80
imp 1205 1207
imp 1208 80
imp 1209 80
all 1210
imp 1211 80
= 321 428
imp 1213 80
all 1214
imp 1215 80
imp 1173 80
* 428 1
= 1218 17
imp 1219 80
all 1220
imp 1221 80
imp 1222 80
imp 1217 1223
imp 1216 1224
imp 1225 80
imp 1212 1226
imp 1227 80
imp 1228 80
imp 1174 1229
imp 1230 80
imp 1231 80
imp 1172 1232
imp 1233 80
= 61 204
imp 965 1235
imp 1234 1236
all 1237
all 1238
+ 480 1
= 1240 51
imp 1241 80
all 1242
imp 1243 80
imp 1244 574
v n13
* 5 1246
s 1247
+ 1248 1
= 1249 347
imp 1250 80
all 1251
imp 1252 80
+ 352 1247
= 118 1254
imp 1255 80
all 1256
imp 1257 80
imp 1258 80
imp 1253 1259
imp 1260 80
imp 271 1261
imp 581 1262
all 1263
all 1264
imp 1265 617
imp 1266 80
imp 1267 80
imp 336 1268
imp 1269 80
imp 1270 80
all 1271
imp 1272 80
imp 1273 80
all 1274
imp 1275 80
imp 1276 631
imp 1277 80
imp 1278 80
all 1279
imp 1280 80
= 321 480
imp 1282 80
all 1283
imp 1284 80
* 480 1
= 1286 17
imp 1287 80
all 1288
imp 1289 80
imp 1290 80
imp 641 1291
imp 1285 1292
imp 1293 80
imp 1281 1294
imp 1295 80
imp 1296 80
imp 577 1297
imp 1298 80
imp 1299 80
imp 1245 1300
imp 1301 80
imp 479 1191
all 1303
all 1304
imp 1305 515
imp 1306 80
imp 1307 80
imp 336 1308
imp 1309 80
imp 1310 80
all 1311
imp 1312 80
imp 1313 80
all 1314
imp 1315 80
imp 1316 690
imp 1302 1317
all 1318
all 1319
all 1320
spec 696 103 872
spec 1321 17 1322
spec 1239 5 1323
spec 1166 1 1324
spec 692 51 1325
mp 764 1326 872
= 151 204
imp 1328 80
all 1329
imp 1330 80
imp 1331 675
all 1332
all 1333
* 225 5
s 1335
= 321 1336
imp 1337 80
all 1338
imp 1339 80
* 1 1336
+ 1341 51
= 17 1342
imp 1343 80
all 1344
imp 1345 80
imp 1346 80
imp 1340 1347
imp 1348 80
imp 1349 80
imp 1334 1350
imp 1351 80
imp 1352 80
imp 336 1353
imp 1354 80
imp 1355 80
all 1356
imp 1357 80
imp 1358 80
all 1359
imp 1360 80
refl 5
law 1362
subst 765 5 0 872 1363
spec 728 103 872
subst 1361 0 5 1364 1365
mp 1100 1327 1366
= 1 322
spec 53 1 872
refl 52
law 1370
subst 1368 52 1 1369 1371
subst 95 52 17 1367 1372
intro 1373
intro 1374
gen 1375
gen 1376
gen 1377
gen 1378
mp 771 1076 1379
intro 1380
= 51 329
imp 1382 80
all 1383
imp 1384 80
imp 1385 80
imp 327 1386
imp 1387 80
= 51 264
imp 1389 80
all 1390
imp 1391 80
imp 1392 80
imp 262 1393
imp 1394 80
* 5 118
s 1396
+ 1397 1
= 1398 347
imp 1399 80
all 1400
imp 1401 80
+ 352 1396
= 51 1403
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
imp 1402 1408
imp 1409 80
imp 1395 1410
imp 340 1411
all 1412
all 1413
imp 1388 80
imp 1414 1415
imp 1416 80
imp 1417 80
imp 1388 1418
imp 1419 80
imp 1420 80
all 1421
imp 1422 80
spec 726 51 872
* 51 51
s 1425
= 321 1426
imp 1427 80
all 1428
imp 1429 80
* 1 1426
+ 1431 51
= 51 1432
imp 1433 80
all 1434
imp 1435 80
imp 1436 80
imp 1430 1437
imp 1438 80
* 150 51
s 1440
= 7 1441
imp 1442 80
all 1443
imp 1444 80
* 1 1441
+ 1446 5
= 51 1447
imp 1448 80
all 1449
imp 1450 80
imp 1451 80
imp 1445 1452
imp 1453 80
* 5 103
s 1455
+ 1456 1
* 345 51
s 1458
= 1457 1459
imp 1460 80
all 1461
imp 1462 80
* 1 1459
+ 1464 1455
= 51 1465
imp 1466 80
all 1467
imp 1468 80
imp 1469 80
imp 1463 1470
imp 1471 80
imp 1454 1472
imp 340 1473
all 1474
all 1475
imp 1439 80
imp 1476 1477
imp 1478 80
imp 1479 80
imp 1439 1480
imp 1481 80
spec 1421 51 872
+ 320 0
= 1484 1426
spec 1428 0 872
= 1484 1
+ 51 51
= 1 1426
= 1426 1
= 1 1488
= 1488 1
+ 51 0
s 1493
= 1494 167
add0 51
law 1496
refl 1494
law 1498
subst 1495 1493 51 1497 1499
addS 51 0
law 1501
subst 1492 1494 320 1500 1502
refl 1488
law 1504
subst 1491 1488 320 1503 1505
= 1426 167
spec 53 51 872
refl 1426
law 1509
subst 1507 1425 51 1508 1510
subst 1490 320 1488 1506 1511
subst 1489 1426 1488 1512 1510
+ 1488 0
add0 1488
law 1515
+ 1 0
= 1484 1517
refl 1484
law 1519
subst 1518 320 1488 1506 1520
subst 1487 1514 1488 1516 1521
subst 1487 1488 1426 1513 1522
mp 1485 1486 1523
intro 1524
mp 1430 872 1525
* 0 1426
+ 1527 51
= 51 1528
spec 1434 0 872
= 1 1528
= 1528 1
+ 0 51
spec 3 51 872
+ 1 51
= 1528 1535
= 1527 1
* 0 1488
spec 49 1488 872
= 1527 48
refl 1527
law 1541
subst 1540 1426 1488 1512 1542
subst 1537 1538 0 1539 1543
refl 1528
law 1545
subst 1536 1527 0 1544 1546
subst 1532 1533 51 1534 1547
subst 1531 1528 51 1548 1546
mp 1529 1530 1549
intro 1550
mp 1436 1526 1551
intro 1552
mp 1439 872 1553
= 151 17
imp 1555 80
all 1556
imp 1557 80
spec 163 5 872
= 2 17
imp 1560 80
all 1561
imp 1562 80
= 365 0
imp 1564 80
all 1565
imp 1566 80
= 365 5
imp 1568 80
all 1569
imp 1570 80
imp 88 1571
imp 1567 1572
= 203 17
imp 1574 80
all 1575
imp 1576 80
= 203 5
imp 1578 80
all 1579
imp 1580 80
imp 99 1581
imp 1577 1582
all 1583
spec 116 6 872
spec 1584 0 1585
spec 1573 5 1586
mp 340 1587 872
spec 88 5 872
mp 1563 1588 1589
mp 1558 1559 1590
intro 1591
dne 1592
intro 1593
intro 1594
gen 1595
gen 1596
mp 1476 872 1597
mp 1439 1598 1553
intro 1599
mp 1479 1554 1600
intro 1601
mp 1482 1483 1602
intro 1603
mp 1423 1424 1604
intro 1605
gen 1606
mp 729 1381 1607
intro 1608
* 5 17
= 1610 118
= 527 204
= 203 603
imp 1613 80
all 1614
imp 1615 80
+ 608 118
= 17 1617
imp 1618 80
all 1619
imp 1620 80
imp 1621 80
imp 1616 1622
imp 1623 80
imp 1624 80
imp 601 1625
imp 1626 80
imp 1627 80
imp 336 1628
imp 1629 80
imp 1630 80
all 1631
imp 1632 80
imp 1633 80
all 1634
imp 1635 80
= 203 1113
imp 1637 80
all 1638
imp 1639 80
+ 1118 118
= 17 1641
imp 1642 80
all 1643
imp 1644 80
imp 1645 80
imp 1640 1646
imp 1647 80
imp 1648 80
imp 1110 1649
imp 1650 80
imp 1651 80
imp 336 1652
imp 1653 80
imp 1654 80
all 1655
imp 1656 80
imp 1657 80
all 1658
imp 1659 80
imp 1138 95
imp 1660 1661
= 151 582
imp 1663 80
all 1664
imp 1665 80
imp 1666 1191
all 1667
all 1668
s 480
* 1670 5
s 1671
= 203 1672
imp 1673 80
all 1674
imp 1675 80
* 1 1672
+ 1677 118
= 17 1678
imp 1679 80
all 1680
imp 1681 80
imp 1682 80
imp 1676 1683
imp 1684 80
imp 1685 80
imp 1669 1686
imp 1687 80
imp 1688 80
imp 336 1689
imp 1690 80
imp 1691 80
all 1692
imp 1693 80
imp 1694 80
all 1695
imp 1696 80
= 365 1672
imp 1698 80
all 1699
imp 1700 80
+ 1677 103
= 17 1702
imp 1703 80
all 1704
imp 1705 80
imp 1706 80
imp 1701 1707
imp 1708 80
imp 1709 80
imp 1669 1710
imp 1711 80
imp 1712 80
imp 336 1713
imp 1714 80
imp 1715 80
all 1716
imp 1717 80
imp 1718 80
all 1719
imp 1720 80
imp 1721 95
imp 1697 1722
all 1723
imp 479 1262
all 1725
all 1726
imp 1727 551
imp 1728 80
imp 1729 80
imp 336 1730
imp 1731 80
imp 1732 80
all 1733
imp 1734 80
imp 1735 80
all 1736
imp 1737 80
imp 1727 515
imp 1739 80
imp 1740 80
imp 336 1741
imp 1742 80
imp 1743 80
all 1744
imp 1745 80
imp 1746 80
all 1747
imp 1748 80
imp 1749 95
imp 1738 1750
all 1751
all 1752
spec 567 204 872
spec 1753 103 1754
spec 1724 1 1755
spec 1662 5 1756
mp 628 1757 872
mp 1636 1758 872
subst 1612 1 5 1759 872
intro 1760
mp 630 872 872
intro 1762
intro 1763
mp 632 872 1764
intro 1765
dne 1766
mp 630 1761 1767
intro 1768
mp 628 872 872
intro 1770
intro 1771
mp 632 872 1772
intro 1773
dne 1774
mp 628 1769 1775
intro 1776
mp 633 1777 872
mp 1611 872 1778
intro 1779
gen 1780
mp 635 872 1781
intro 1782
dne 1783
intro 1784
mp 649 872 872
intro 1786
intro 1787
mp 651 872 1788
intro 1789
dne 1790
mp 649 1785 1791
intro 1792
mp 636 872 872
intro 1794
intro 1795
mp 651 872 1796
intro 1797
dne 1798
mp 636 1793 1799
intro 1800
mp 652 872 872
intro 1802
intro 1803
mp 654 872 1804
intro 1805
dne 1806
mp 652 1801 1807
intro 1808
mp 577 872 872
intro 1810
intro 1811
mp 654 872 1812
intro 1813
dne 1814
mp 577 1809 1815
intro 1816
mp 655 872 872
intro 1818
intro 1819
mp 657 872 1820
intro 1821
dne 1822
mp 655 1817 1823
intro 1824
mp 575 872 872
intro 1826
intro 1827
mp 657 872 1828
intro 1829
dne 1830
mp 575 1825 1831
intro 1832
mp 658 1833 872
intro 1834
intro 1835
gen 1836
gen 1837
gen 1838
gen 1839
gen 1840
mp 697 1609 1841
intro 1842
= 151 1111
imp 1844 80
all 1845
imp 1846 80
imp 1847 496
all 1848
all 1849
s 205
* 1851 5
s 1852
= 203 1853
imp 1854 80
all 1855
imp 1856 80
* 1 1853
+ 1858 118
= 17 1859
imp 1860 80
all 1861
imp 1862 80
imp 1863 80
imp 1857 1864
imp 1865 80
imp 1866 80
imp 1850 1867
imp 1868 80
imp 1869 80
imp 336 1870
imp 1871 80
imp 1872 80
all 1873
imp 1874 80
imp 1875 80
all 1876
imp 1877 80
= 365 1853
imp 1879 80
all 1880
imp 1881 80
+ 1858 103
= 17 1883
imp 1884 80
all 1885
imp 1886 80
imp 1887 80
imp 1882 1888
imp 1889 80
imp 1890 80
imp 1850 1891
imp 1892 80
imp 1893 80
imp 336 1894
imp 1895 80
imp 1896 80
all 1897
imp 1898 80
imp 1899 80
all 1900
imp 1901 80
imp 1902 95
imp 1878 1903
all 1904
all 1905
imp 566 1906
all 1907
imp 340 444
all 1909
all 1910
= 203 323
imp 1912 80
all 1913
imp 1914 80
+ 328 118
= 17 1916
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
imp 1915 1921
imp 1922 80
imp 1923 80
imp 1911 1924
imp 1925 80
imp 1926 80
imp 336 1927
imp 1928 80
imp 1929 80
all 1930
imp 1931 80
imp 1932 80
all 1933
imp 1934 80
imp 1911 378
imp 1936 80
imp 1937 80
imp 336 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1943 80
all 1944
imp 1945 80
imp 1946 95
imp 1935 1947
all 1948
all 1949
ind 566
= 17 1
= 1 5
imp 340 496
all 1954
all 1955
imp 1956 378
imp 1957 80
imp 1958 80
imp 336 1959
imp 1960 80
imp 1961 80
all 1962
imp 1963 80
imp 1964 80
all 1965
imp 1966 80
imp 1967 390
spec 392 17 872
spec 1968 1 1969
mp 1946 1970 872
refl 1
law 1972
subst 1953 1 51 1971 1973
spec 1968 5 1969
mp 1935 1975 872
subst 1952 51 1 1974 1976
intro 1977
intro 1978
gen 1979
gen 1980
mp 1950 1951 1981
imp 581 675
all 1983
all 1984
imp 1985 617
imp 1986 80
imp 1987 80
imp 336 1988
imp 1989 80
imp 1990 80
all 1991
imp 1992 80
imp 1993 80
all 1994
imp 1995 80
* 1 118
= 17 1997
imp 1998 80
imp 1996 1999
imp 2000 80
imp 2001 80
all 2002
= 151 1670
imp 2004 80
all 2005
imp 2006 80
imp 2007 675
all 2008
all 2009
s 423
* 2011 5
s 2012
= 365 2013
imp 2014 80
all 2015
imp 2016 80
* 1 2013
+ 2018 103
= 17 2019
imp 2020 80
all 2021
imp 2022 80
imp 2023 80
imp 2017 2024
imp 2025 80
imp 2026 80
imp 2010 2027
imp 2028 80
imp 2029 80
imp 336 2030
imp 2031 80
imp 2032 80
all 2033
imp 2034 80
imp 2035 80
all 2036
imp 2037 80
imp 1107 598
all 2039
all 2040
imp 2041 1127
imp 2042 80
imp 2043 80
imp 336 2044
imp 2045 80
imp 2046 80
all 2047
imp 2048 80
imp 2049 80
all 2050
imp 2051 80
* 1 204
= 5 2053
imp 2054 80
imp 2052 2055
imp 2056 80
imp 2057 80
all 2058
imp 2059 80
imp 2038 2060
imp 427 598
all 2062
all 2063
imp 2064 464
imp 2065 80
imp 2066 80
imp 336 2067
imp 2068 80
imp 2069 80
all 2070
imp 2071 80
imp 2072 80
all 2073
imp 2074 80
* 1 341
= 5 2076
imp 2077 80
imp 965 2078
imp 2079 80
imp 2080 80
all 2081
imp 2082 80
imp 2075 2083
all 2084
spec 537 103 872
spec 2085 17 2086
spec 2061 5 2087
mp 1878 2088 872
= 17 2053
imp 2090 80
imp 2052 2091
imp 2092 80
imp 2093 80
all 2094
= 203 2013
imp 2096 80
all 2097
imp 2098 80
+ 2018 118
= 17 2100
imp 2101 80
all 2102
imp 2103 80
imp 2104 80
imp 2099 2105
imp 2106 80
imp 2107 80
imp 2010 2108
imp 2109 80
imp 2110 80
imp 336 2111
imp 2112 80
imp 2113 80
all 2114
imp 2115 80
imp 2116 80
all 2117
imp 2118 80
s 659
= 151 2120
imp 2121 80
all 2122
imp 2123 80
imp 2124 598
all 2125
all 2126
s 1111
* 2128 5
s 2129
= 365 2130
imp 2131 80
all 2132
imp 2133 80
* 1 2130
+ 2135 103
= 17 2136
imp 2137 80
all 2138
imp 2139 80
imp 2140 80
imp 2134 2141
imp 2142 80
imp 2143 80
imp 2127 2144
imp 2145 80
imp 2146 80
imp 336 2147
imp 2148 80
imp 2149 80
all 2150
imp 2151 80
imp 2152 80
all 2153
imp 2154 80
imp 1666 951
all 2156
all 2157
imp 2158 1710
imp 2159 80
imp 2160 80
imp 336 2161
imp 2162 80
imp 2163 80
all 2164
imp 2165 80
imp 2166 80
all 2167
imp 2168 80
imp 2169 2078
imp 2170 80
imp 2171 80
all 2172
imp 2173 80
imp 2155 2174
imp 427 951
all 2176
all 2177
imp 2178 464
imp 2179 80
imp 2180 80
imp 336 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
imp 2186 80
all 2187
imp 2188 80
* 1 428
= 5 2190
imp 2191 80
imp 1316 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2189 2197
all 2198
spec 537 118 872
spec 2199 103 2200
spec 2175 5 2201
mp 2119 2202 872
= 103 17
= 118 1
* 17 341
= 2206 1
= 1 103
mp 2090 872 872
intro 2209
intro 2210
mp 2092 872 2211
intro 2212
dne 2213
refl 17
law 2215
subst 2208 17 2053 2214 2216
= 2206 2076
imp 2041 1649
imp 2219 80
imp 2220 80
imp 336 2221
imp 2222 80
imp 2223 80
all 2224
imp 2225 80
imp 2226 80
all 2227
imp 2228 80
+ 205 1
= 2230 1672
imp 2231 80
all 2232
imp 2233 80
+ 1677 204
= 17 2235
imp 2236 80
all 2237
imp 2238 80
imp 2239 80
imp 2234 2240
imp 2241 80
imp 2242 80
imp 2158 2243
imp 2244 80
imp 2245 80
imp 336 2246
imp 2247 80
imp 2248 80
all 2249
imp 2250 80
imp 2251 80
all 2252
imp 2253 80
imp 2169 1952
imp 2254 2255
= 151 935
imp 2257 80
all 2258
imp 2259 80
imp 2260 1191
all 2261
all 2262
* 2120 5
s 2264
= 203 2265
imp 2266 80
all 2267
imp 2268 80
* 1 2265
+ 2270 118
= 17 2271
imp 2272 80
all 2273
imp 2274 80
imp 2275 80
imp 2269 2276
imp 2277 80
imp 2278 80
imp 2263 2279
imp 2280 80
imp 2281 80
imp 336 2282
imp 2283 80
imp 2284 80
all 2285
imp 2286 80
imp 2287 80
all 2288
imp 2289 80
= 365 2265
imp 2291 80
all 2292
imp 2293 80
+ 2270 103
= 17 2295
imp 2296 80
all 2297
imp 2298 80
imp 2299 80
imp 2294 2300
imp 2301 80
imp 2302 80
imp 2263 2303
imp 2304 80
imp 2305 80
imp 336 2306
imp 2307 80
imp 2308 80
all 2309
imp 2310 80
imp 2311 80
all 2312
imp 2313 80
imp 2314 95
imp 2290 2315
all 2316
spec 2317 5 872
spec 2256 1 2318
= 103 698
imp 2320 80
imp 2229 2321
mp 2229 872 872
intro 2323
intro 2324
mp 2322 872 2325
intro 2326
dne 2327
mp 2229 2319 2328
mp 2052 872 872
intro 2330
intro 2331
mp 2092 872 2332
intro 2333
dne 2334
mp 2052 2329 2335
refl 698
law 2337
subst 2218 5 1 2336 2338
subst 2207 2053 17 2217 2339
mp 2320 872 872
intro 2341
intro 2342
mp 2322 872 2343
intro 2344
dne 2345
subst 2205 698 17 2340 2346
mp 2204 872 2347
intro 2348
gen 2349
mp 2095 2203 2350
intro 2351
dne 2352
mp 37 872 2353
intro 2354
gen 2355
mp 2003 2089 2356
intro 2357
dne 2358
intro 2359
intro 2360
gen 2361
gen 2362
intro 2363
gen 2364
mp 1908 1982 2365
gen 2366
mp 568 1843 2367
intro 2368
imp 2003 80
= 103 2053
imp 2371 80
imp 2052 2372
imp 2373 80
imp 2374 80
all 2375
imp 2376 80
* 205 17
s 2378
= 7 2379
imp 2380 80
all 2381
imp 2382 80
* 1 2379
+ 2384 5
= 103 2385
imp 2386 80
all 2387
imp 2388 80
imp 2389 80
imp 2383 2390
imp 2391 80
imp 2392 80
all 2393
= 204 264
imp 2395 80
all 2396
imp 2397 80
imp 2398 80
imp 262 2399
imp 2400 80
imp 2401 80
all 2402
imp 2403 80
all 2404
spec 421 5 872
spec 2405 1 2406
spec 419 103 2407
= 118 2076
imp 2409 80
imp 2169 2410
imp 2411 80
imp 2412 80
all 2413
imp 2414 80
spec 2413 1 872
= 118 329
imp 2417 80
all 2418
imp 2419 80
imp 2420 80
imp 327 2421
imp 2422 80
= 341 264
imp 2424 80
all 2425
imp 2426 80
imp 2427 80
imp 262 2428
imp 2429 80
= 341 667
imp 2431 80
all 2432
imp 2433 80
imp 2434 80
imp 666 2435
imp 2436 80
imp 2430 2437
imp 581 2438
all 2439
all 2440
= 151 603
imp 2442 80
all 2443
imp 2444 80
+ 608 17
= 118 2446
imp 2447 80
all 2448
imp 2449 80
imp 2450 80
imp 2445 2451
imp 2452 80
imp 2453 80
imp 2441 2454
imp 2455 80
imp 2456 80
imp 2423 2457
imp 2458 80
imp 2459 80
all 2460
imp 2461 80
spec 2050 17 872
* 51 17
s 2464
= 321 2465
imp 2466 80
all 2467
imp 2468 80
* 1 2465
+ 2470 51
= 103 2471
imp 2472 80
all 2473
imp 2474 80
imp 2475 80
imp 2469 2476
imp 2477 80
* 150 118
s 2479
= 7 2480
imp 2481 80
all 2482
imp 2483 80
* 1 2480
+ 2485 5
= 204 2486
imp 2487 80
all 2488
imp 2489 80
imp 2490 80
imp 2484 2491
imp 2492 80
* 345 118
s 2494
= 483 2495
imp 2496 80
all 2497
imp 2498 80
* 1 2495
+ 2500 481
= 204 2501
imp 2502 80
all 2503
imp 2504 80
imp 2505 80
imp 2499 2506
imp 2507 80
imp 2493 2508
imp 479 2509
all 2510
all 2511
imp 2512 2393
imp 2513 80
imp 2514 80
imp 2478 2515
imp 2516 80
spec 2460 5 872
mp 2478 872 872
= 365 1670
imp 2520 80
all 2521
imp 2522 80
* 225 204
s 2524
= 7 2525
imp 2526 80
all 2527
imp 2528 80
* 1 2525
+ 2530 5
= 341 2531
imp 2532 80
all 2533
imp 2534 80
imp 2535 80
imp 2529 2536
imp 2537 80
s 225
* 2539 204
s 2540
= 662 2541
imp 2542 80
all 2543
imp 2544 80
* 1 2541
+ 2546 660
= 341 2547
imp 2548 80
all 2549
imp 2550 80
imp 2551 80
imp 2545 2552
imp 2553 80
imp 2538 2554
imp 2523 2555
* 150 341
s 2557
= 7 2558
imp 2559 80
all 2560
imp 2561 80
* 1 2558
+ 2563 5
= 428 2564
imp 2565 80
all 2566
imp 2567 80
imp 2568 80
imp 2562 2569
imp 2570 80
* 345 341
s 2572
= 585 2573
imp 2574 80
all 2575
imp 2576 80
* 1 2573
+ 2578 583
= 428 2579
imp 2580 80
all 2581
imp 2582 80
imp 2583 80
imp 2577 2584
imp 2585 80
imp 2571 2586
imp 2124 2587
all 2588
spec 2589 5 872
spec 2556 1 2590
= 1167 1111
imp 2592 80
all 2593
imp 2594 80
= 365 480
imp 2596 80
all 2597
imp 2598 80
= 1240 5
imp 2600 80
all 2601
imp 2602 80
imp 2603 1571
imp 2599 2604
spec 1584 341 1585
spec 2605 423 2606
mp 479 2607 872
spec 93 341 872
mp 2595 2608 2609
mp 1847 2591 2610
mp 2493 2611 872
intro 2612
intro 2613
gen 2614
gen 2615
mp 2512 872 2616
mp 2392 2617 872
intro 2618
mp 2514 2519 2619
intro 2620
mp 2517 2518 2621
intro 2622
mp 2462 2463 2623
intro 2624
mp 2052 872 2625
* 1851 17
s 2627
= 344 2628
imp 2629 80
all 2630
imp 2631 80
* 1 2628
+ 2633 342
= 103 2634
imp 2635 80
all 2636
imp 2637 80
imp 2638 80
imp 2632 2639
imp 2640 80
= 203 2628
imp 2642 80
all 2643
imp 2644 80
+ 2633 118
= 103 2646
imp 2647 80
all 2648
imp 2649 80
imp 2650 80
imp 2645 2651
imp 2652 80
* 2011 103
s 2654
= 2230 2655
imp 2656 80
all 2657
imp 2658 80
* 1 2655
+ 2660 204
= 118 2661
imp 2662 80
all 2663
imp 2664 80
imp 2665 80
imp 2659 2666
imp 2667 80
= 7 2655
imp 2669 80
all 2670
imp 2671 80
+ 2660 5
= 118 2673
imp 2674 80
all 2675
imp 2676 80
imp 2677 80
imp 2672 2678
imp 2679 80
imp 2680 2205
imp 2668 2681
* 2128 118
s 2683
= 151 2684
imp 2685 80
all 2686
imp 2687 80
* 1 2684
+ 2689 17
= 204 2690
imp 2691 80
all 2692
imp 2693 80
imp 2694 80
imp 2688 2695
imp 2696 80
= 7 2684
imp 2698 80
all 2699
imp 2700 80
+ 2689 5
= 204 2702
imp 2703 80
all 2704
imp 2705 80
imp 2706 80
imp 2701 2707
imp 2708 80
imp 2709 95
imp 2697 2710
all 2711
= 151 2525
imp 2713 80
all 2714
imp 2715 80
+ 2530 17
= 341 2717
imp 2718 80
all 2719
imp 2720 80
imp 2721 80
imp 2716 2722
imp 2723 80
imp 2538 95
imp 2724 2725
all 2726
all 2727
= 428 293
imp 2729 80
all 2730
imp 2731 80
imp 2732 80
imp 291 2733
imp 2734 80
= 428 305
imp 2736 80
all 2737
imp 2738 80
imp 2739 80
imp 304 2740
imp 2741 80
imp 2742 95
imp 2735 2743
all 2744
all 2745
all 2746
spec 318 17 872
spec 2747 5 2748
spec 2728 202 2749
spec 2712 103 2750
spec 2682 2053 2751
mp 2653 2752 872
= 2230 205
imp 2754 80
all 2755
imp 2756 80
+ 423 1
= 2758 423
imp 2759 80
all 2760
imp 2761 80
* 423 103
s 2763
= 7 2764
imp 2765 80
all 2766
imp 2767 80
* 1 2764
+ 2769 5
= 118 2770
imp 2771 80
all 2772
imp 2773 80
imp 2774 80
imp 2768 2775
imp 2776 80
= 431 2655
imp 2778 80
all 2779
imp 2780 80
+ 2660 429
= 118 2782
imp 2783 80
all 2784
imp 2785 80
imp 2786 80
imp 2781 2787
imp 2788 80
imp 2777 2789
imp 2762 2790
imp 1847 2509
all 2792
spec 2793 118 872
spec 2791 1 2794
spec 83 202 872
mp 2757 2795 2796
mp 2392 2797 872
mp 2641 2753 2798
mp 2371 2626 2799
intro 2800
mp 2374 2416 2801
intro 2802
mp 2415 872 2803
intro 2804
gen 2805
mp 2394 2408 2806
intro 2807
dne 2808
intro 2809
mp 463 872 872
intro 2811
intro 2812
mp 465 872 2813
intro 2814
dne 2815
mp 463 2810 2816
intro 2817
mp 447 872 872
intro 2819
intro 2820
mp 465 872 2821
intro 2822
dne 2823
mp 447 2818 2824
intro 2825
mp 466 872 872
intro 2827
intro 2828
mp 468 872 2829
intro 2830
dne 2831
mp 466 2826 2832
intro 2833
mp 336 872 872
intro 2835
intro 2836
mp 468 872 2837
intro 2838
dne 2839
mp 336 2834 2840
intro 2841
mp 469 2842 872
mp 2377 872 2843
intro 2844
gen 2845
mp 471 872 2846
intro 2847
dne 2848
mp 2370 872 2849
intro 2850
gen 2851
mp 474 872 2852
intro 2853
dne 2854
intro 2855
gen 2856
gen 2857
gen 2858
mp 538 2369 2859
intro 2860
imp 280 80
all 2862
* 287 1
+ 2864 5
= 2865 17
imp 2866 80
all 2867
imp 2868 80
imp 2869 80
imp 304 2870
imp 2871 80
imp 2872 80
all 2873
imp 2874 80
* 167 5
spec 410 2876 872
spec 2875 17 2877
imp 312 80
all 2879
imp 2880 80
spec 2879 1 872
= 2865 204
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
imp 304 2887
imp 2888 80
imp 2889 312
* 150 204
s 2891
= 7 2892
imp 2893 80
all 2894
imp 2895 80
* 2892 1
+ 2897 5
= 2898 341
imp 2899 80
all 2900
imp 2901 80
imp 2902 80
imp 2896 2903
imp 2904 80
* 1 2892
+ 2906 5
= 341 2907
imp 2908 80
all 2909
imp 2910 80
imp 2911 80
imp 2896 2912
imp 2913 80
imp 2905 2914
all 2915
= 273 428
imp 2917 80
all 2918
imp 2919 80
imp 2920 80
imp 262 2921
imp 2922 80
= 428 264
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
imp 262 2928
imp 2929 80
imp 2923 2930
all 2931
all 2932
spec 415 103 872
spec 2933 17 2934
spec 2916 5 2935
spec 2890 1 2936
mp 280 2937 872
mp 271 2882 2938
intro 2939
mp 2881 872 2940
intro 2941
gen 2942
mp 2863 2878 2943
intro 2944
dne 2945
gen 2946
gen 2947
gen 2948
mp 422 2861 2949
intro 2950
mp 262 872 872
intro 2952
intro 2953
mp 279 872 2954
intro 2955
dne 2956
mp 262 872 2957
mp 277 872 872
intro 2959
intro 2960
mp 279 872 2961
intro 2962
dne 2963
spec 295 1 872
= 204 1
* 287 5
+ 2967 17
= 2968 42
= 2864 292
spec 63 258 872
spec 2970 1 2971
refl 273
law 2973
subst 2969 272 263 2972 2974
= 1 2968
subst 2976 273 118 872 2974
subst 2966 273 264 2975 2977
mp 265 2965 2978
intro 2979
mp 297 872 2980
intro 2981
gen 2982
mp 276 2964 2983
intro 2984
dne 2985
mp 268 2958 2986
intro 2987
intro 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 416 2951 2993
intro 2994
= 243 150
imp 2996 80
all 2997
imp 2998 80
imp 2999 80
imp 242 3000
imp 3001 80
imp 3002 80
all 3003
imp 3004 80
imp 409 3005
all 3006
= 7 150
imp 3008 80
all 3009
imp 3010 80
* 150 1
+ 3012 5
= 3013 0
imp 3014 80
all 3015
imp 3016 80
imp 3017 80
imp 3011 3018
imp 3019 80
imp 3020 80
all 3021
imp 3022 80
ind 409
+ 55 0
= 3025 0
imp 3026 80
all 3027
imp 3028 80
imp 3029 80
imp 398 3030
imp 3031 80
spec 3021 0 872
spec 398 1 872
mp 398 872 3034
* 167 0
+ 3036 0
= 3037 0
spec 3027 0 872
* 6 0
+ 3040 0
= 3041 1
mul0 167
law 3043
add0 3036
law 3045
subst 3042 3036 0 3044 3046
mp 3038 3039 3047
intro 3048
mp 3029 3035 3049
intro 3050
mp 3032 3033 3051
intro 3052
mp 3023 3024 3053
= 7 202
imp 3055 80
all 3056
imp 3057 80
+ 213 5
= 3059 225
imp 3060 80
all 3061
imp 3062 80
imp 3063 80
imp 3058 3064
imp 3065 80
imp 3066 80
all 3067
imp 3068 80
mp 403 872 872
intro 3070
intro 3071
mp 405 872 3072
intro 3073
dne 3074
= 7 205
imp 3076 80
all 3077
imp 3078 80
* 205 1
+ 3080 5
= 3081 202
imp 3082 80
all 3083
imp 3084 80
imp 3085 80
imp 3079 3086
imp 3087 80
imp 3088 80
all 3089
imp 3090 80
= 6 225
imp 3092 80
+ 345 1
= 3094 202
imp 3095 80
all 3096
imp 3097 80
+ 213 150
= 3099 225
imp 3100 80
all 3101
imp 3102 80
imp 3103 80
imp 3098 3104
imp 3105 80
spec 3089 6 872
= 151 202
imp 3108 80
all 3109
imp 3110 80
= 150 1
imp 3112 80
+ 2539 1
= 3114 5
imp 3115 80
all 3116
imp 3117 80
imp 3113 3118
imp 1571 3119
spec 189 6 872
spec 3120 225 3121
mp 3111 3122 872
mp 3093 3123 872
mp 3098 872 3124
+ 230 6
= 3126 150
spec 3101 1 872
+ 210 150
= 3129 1
s 243
+ 210 17
s 3132
= 3133 167
refl 3131
law 3135
subst 3134 243 17 872 3136
addS 230 5
law 3138
subst 3130 3131 150 3137 3139
mp 3127 3128 3140
intro 3141
mp 3103 3125 3142
intro 3143
mp 3106 3107 3144
intro 3145
mp 3091 872 3146
intro 3147
= 394 202
imp 3149 80
all 3150
imp 3151 80
+ 213 0
= 3153 225
imp 3154 80
all 3155
imp 3156 80
imp 3157 80
imp 3152 3158
imp 3159 80
spec 3089 0 872
spec 398 103 872
mp 3152 872 3162
* 225 167
+ 3164 0
= 3165 150
spec 3155 167 872
* 202 6
+ 3168 0
= 3169 1
+ 230 225
+ 210 202
= 3172 1
+ 61 1
+ 61 150
= 3174 3175
= 1 202
= 1 150
refl 6
law 3179
subst 3178 6 225 872 3180
refl 225
law 3182
subst 3177 225 6 3181 3183
+ 55 6
refl 3185
law 3186
subst 3176 6 225 3184 3187
subst 3173 3126 150 3140 3188
mulS 225 1
law 3190
add0 3164
law 3192
subst 3170 3164 3171 3191 3193
subst 3170 3171 150 3189 3194
mp 3166 3167 3195
intro 3196
mp 3157 3163 3197
intro 3198
mp 3160 3161 3199
intro 3200
mp 3091 872 3201
intro 3202
mp 3093 3148 3203
intro 3204
dne 3205
mp 3091 872 3206
intro 3207
gen 3208
mp 402 3075 3209
intro 3210
dne 3211
intro 3212
mp 242 872 872
intro 3214
intro 3215
mp 405 872 3216
intro 3217
dne 3218
mp 242 3213 3219
mp 3069 872 3220
intro 3221
gen 3222
mp 408 872 3223
intro 3224
dne 3225
intro 3226
gen 3227
mp 3007 3054 3228
gen 3229
mp 411 2995 3230
intro 3231
imp 88 398
spec 157 0 872
spec 3233 1 3234
spec 88 1 872
mp 88 3235 3236
gen 3237
mp 399 3232 3238
intro 3239
= 5 51
= 17 51
= 203 2465
imp 3243 80
all 3244
imp 3245 80
+ 2470 118
= 103 3247
imp 3248 80
all 3249
imp 3250 80
imp 3251 80
imp 3246 3252
imp 3253 80
= 7 2465
imp 3255 80
all 3256
imp 3257 80
+ 2470 5
= 103 3259
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
imp 3258 3264
imp 3265 80
= 103 1
imp 3266 3267
imp 3254 3268
* 51 103
s 3270
= 151 3271
imp 3272 80
all 3273
imp 3274 80
* 1 3271
+ 3276 17
= 118 3277
imp 3278 80
all 3279
imp 3280 80
imp 3281 80
imp 3275 3282
imp 3283 80
= 7 3271
imp 3285 80
all 3286
imp 3287 80
+ 3276 5
= 118 3289
imp 3290 80
all 3291
imp 3292 80
imp 3293 80
imp 3288 3294
imp 3295 80
imp 3296 95
imp 3284 3297
all 3298
= 341 293
imp 3300 80
all 3301
imp 3302 80
imp 3303 80
imp 291 3304
imp 3305 80
= 341 305
imp 3307 80
all 3308
imp 3309 80
imp 3310 80
imp 304 3311
imp 3312 80
imp 3313 95
imp 3306 3314
all 3315
all 3316
all 3317
spec 318 5 872
spec 3318 1 3319
spec 316 0 3320
spec 3299 17 3321
spec 3269 51 3322
mp 377 3323 872
mp 336 3324 872
intro 3325
mp 377 872 872
intro 3327
intro 3328
mp 379 872 3329
intro 3330
dne 3331
mp 377 3326 3332
intro 3333
mp 364 872 872
intro 3335
intro 3336
mp 379 872 3337
intro 3338
dne 3339
mp 364 3334 3340
intro 3341
mp 380 872 872
intro 3343
intro 3344
mp 382 872 3345
intro 3346
dne 3347
mp 380 3342 3348
intro 3349
mp 382 872 2837
intro 3351
dne 3352
mp 336 3350 3353
intro 3354
mp 383 3355 872
mp 3242 872 3356
intro 3357
gen 3358
mp 385 872 3359
intro 3360
dne 3361
mp 3241 872 3362
intro 3363
gen 3364
mp 388 872 3365
intro 3366
dne 3367
intro 3368
gen 3369
gen 3370
mp 393 3240 3371
intro 3372
+ 2864 17
= 3374 204
imp 3375 80
all 3376
imp 3377 80
imp 3378 80
imp 291 3379
imp 3380 80
* 202 204
s 3382
= 365 3383
imp 3384 80
all 3385
imp 3386 80
* 3383 1
+ 3388 103
= 3389 341
imp 3390 80
all 3391
imp 3392 80
imp 3393 80
imp 3387 3394
imp 3395 80
= 7 3383
imp 3397 80
all 3398
imp 3399 80
+ 3388 5
= 3401 341
imp 3402 80
all 3403
imp 3404 80
imp 3405 80
imp 3400 3406
imp 3407 80
imp 3408 1952
imp 3396 3409
* 205 341
s 3411
= 151 3412
imp 3413 80
all 3414
imp 3415 80
* 3412 1
+ 3417 17
= 3418 428
imp 3419 80
all 3420
imp 3421 80
imp 3422 80
imp 3416 3423
imp 3424 80
= 7 3412
imp 3426 80
all 3427
imp 3428 80
+ 3417 5
= 3430 428
imp 3431 80
all 3432
imp 3433 80
imp 3434 80
imp 3429 3435
imp 3436 80
imp 3437 95
imp 3425 3438
all 3439
= 231 480
imp 3441 80
all 3442
imp 3443 80
imp 3444 80
imp 229 3445
imp 3446 80
= 243 480
imp 3448 80
all 3449
imp 3450 80
imp 3451 80
imp 242 3452
imp 3453 80
imp 3454 95
imp 3447 3455
all 3456
all 3457
spec 255 118 872
spec 3458 257 3459
spec 3440 5 3460
spec 3410 1 3461
* 1 3383
+ 3463 5
= 341 3464
imp 3465 80
all 3466
imp 3467 80
imp 3468 80
imp 3400 3469
imp 3470 80
imp 3471 3408
* 2558 1
+ 3473 5
= 3474 428
imp 3475 80
all 3476
imp 3477 80
imp 3478 80
imp 2562 3479
imp 3480 80
imp 2571 3481
all 3482
= 480 264
imp 3484 80
all 3485
imp 3486 80
imp 3487 80
imp 262 3488
imp 3489 80
= 273 480
imp 3491 80
all 3492
imp 3493 80
imp 3494 80
imp 262 3495
imp 3496 80
imp 3490 3497
all 3498
all 3499
spec 284 118 872
spec 3500 103 3501
spec 3483 17 3502
spec 3472 5 3503
mp 300 3504 872
mp 3381 3462 3505
spec 3472 1 3503
mp 312 3507 872
mp 2889 3506 3508
intro 3509
intro 3510
gen 3511
gen 3512
gen 3513
gen 3514
gen 3515
mp 319 3373 3516
intro 3517
mp 270 872 2954
intro 3519
dne 3520
mp 262 872 3521
mp 268 872 872
intro 3523
intro 3524
mp 270 872 3525
intro 3526
dne 3527
spec 3376 1 872
= 2968 1
= 1 204
refl 118
law 3532
subst 3531 118 264 872 3533
subst 3530 264 118 3534 2975
mp 274 3529 3535
intro 3536
mp 3378 872 3537
intro 3538
gen 3539
mp 267 3528 3540
intro 3541
dne 3542
mp 277 3522 3543
intro 3544
intro 3545
gen 3546
gen 3547
gen 3548
gen 3549
mp 285 3518 3550
intro 3551
imp 215 80
all 3553
= 211 3132
+ 1 118
+ 1 103
= 3556 3557
= 118 103
imp 3558 3559
+ 1 204
= 3561 13
= 204 5
imp 3562 3563
all 3564
spec 46 103 872
spec 3565 17 3566
spec 3560 210 3567
+ 2378 118
= 3569 1
= 341 1
+ 3080 103
+ 2378 103
= 3572 3573
= 8 103
imp 3575 80
all 3576
imp 3577 80
imp 3578 1952
imp 112 3579
spec 193 5 872
spec 3580 1 3581
= 365 205
imp 3583 80
all 3584
imp 3585 80
= 203 423
imp 3587 80
all 3588
imp 3589 80
+ 500 103
= 3591 341
+ 3080 118
= 3593 341
imp 3594 178
imp 3592 3595
imp 3590 3596
= 2230 1111
imp 3598 80
all 3599
imp 3600 80
+ 602 118
= 3602 428
* 423 1
+ 3604 204
= 3605 428
imp 3606 178
imp 3603 3607
imp 3601 3608
all 3609
= 2758 1670
imp 3611 80
all 3612
imp 3613 80
+ 1112 204
= 3615 480
* 1111 1
+ 3617 17
= 3618 480
imp 3619 178
imp 3616 3620
imp 3614 3621
all 3622
all 3623
= 203 2120
imp 3625 80
all 3626
imp 3627 80
+ 1671 103
= 3629 659
* 1670 1
+ 3631 17
= 3632 659
imp 3633 178
imp 3630 3634
imp 3628 3635
all 3636
all 3637
all 3638
= 211 582
= 214 582
imp 3641 178
imp 3640 3642
imp 209 3643
all 3644
all 3645
all 3646
all 3647
spec 223 204 872
spec 3648 118 3649
spec 3639 17 3650
spec 3624 103 3651
spec 3610 1 3652
spec 3597 5 3653
mp 3586 3654 872
mp 215 3655 872
mp 212 3656 872
mp 99 3582 3657
= 2230 423
imp 3659 80
all 3660
imp 3661 80
= 3569 341
= 3572 341
imp 3664 3578
imp 3663 3665
imp 3662 3666
= 2758 1111
imp 3668 80
all 3669
imp 3670 80
+ 602 204
= 3672 428
+ 3604 118
= 3674 428
imp 3675 178
imp 3673 3676
imp 3671 3677
all 3678
+ 1111 1
= 3680 1670
imp 3681 80
all 3682
imp 3683 80
+ 1112 341
= 3685 480
imp 3686 3620
imp 3684 3687
all 3688
all 3689
spec 3639 103 3650
spec 3690 17 3691
spec 3679 5 3692
spec 3667 1 3693
mp 209 3694 872
mp 212 3695 872
mp 215 3696 872
mp 178 3658 3697
subst 765 5 1 3698 1363
subst 1953 1 5 3699 1973
refl 3132
law 3701
subst 3574 5 1 3700 3702
= 1 3591
refl 214
law 3705
subst 3704 214 204 872 3706
subst 3571 214 3132 3703 3707
subst 3570 204 3132 3708 872
mp 3555 3568 3709
mp 2204 872 3710
intro 3711
gen 3712
mp 3554 872 3713
intro 3714
dne 3715
mp 37 872 3716
intro 3717
gen 3718
mp 234 872 3719
intro 3720
dne 3721
intro 3722
mp 247 872 872
intro 3724
intro 3725
mp 249 872 3726
intro 3727
dne 3728
mp 247 3723 3729
intro 3730
mp 249 872 3216
intro 3732
dne 3733
mp 242 3731 3734
intro 3735
mp 250 3736 872
intro 3737
mp 235 872 872
intro 3739
intro 3740
mp 237 872 3741
intro 3742
dne 3743
mp 235 3738 3744
intro 3745
mp 229 872 872
intro 3747
intro 3748
mp 237 872 3749
intro 3750
dne 3751
mp 229 3746 3752
intro 3753
mp 238 3754 872
intro 3755
intro 3756
gen 3757
gen 3758
gen 3759
gen 3760
mp 256 3552 3761
intro 3762
s 3569
+ 3764 1
= 3765 3569
imp 3766 80
all 3767
imp 3768 80
spec 163 211 872
+ 3591 1
= 3771 3569
imp 3772 80
all 3773
imp 3774 80
= 3765 3591
imp 3776 80
all 3777
imp 3778 80
+ 2763 204
s 3780
+ 3781 1
* 423 17
+ 3783 118
= 3782 3784
imp 3785 80
all 3786
imp 3787 80
+ 3784 1
= 3789 5
imp 3790 80
all 3791
imp 3792 80
= 3782 5
imp 3794 80
all 3795
imp 3796 80
imp 3793 3797
imp 3788 3798
* 1111 118
+ 3800 341
s 3801
+ 3802 1
= 3803 17
imp 3804 80
all 3805
imp 3806 80
= 3803 5
imp 3808 80
all 3809
imp 3810 80
imp 99 3811
imp 3807 3812
all 3813
s 211
spec 116 3815 872
spec 3814 214 3816
spec 3799 211 3817
+ 2378 205
+ 3819 1
= 3820 3591
imp 3821 80
all 3822
imp 3823 80
= 3765 3819
imp 3825 80
all 3826
imp 3827 80
+ 2763 423
= 3782 3829
imp 3830 80
all 3831
imp 3832 80
+ 3829 1
= 3834 5
imp 3835 80
all 3836
imp 3837 80
imp 3838 3797
imp 3833 3839
spec 3814 3172 3816
spec 3840 214 3841
+ 2378 202
+ 3843 1
= 3844 3819
imp 3845 80
all 3846
imp 3847 80
= 3765 3843
imp 3849 80
all 3850
imp 3851 80
+ 2763 205
= 3782 3853
imp 3854 80
all 3855
imp 3856 80
+ 3853 1
= 3858 5
imp 3859 80
all 3860
imp 3861 80
imp 3862 3797
imp 3857 3863
+ 210 225
spec 3814 3865 3816
spec 3864 3172 3866
= 3815 3865
= 3764 1
imp 3869 3797
spec 101 3815 872
spec 3870 3865 3871
= 1 3843
addS 210 103
law 3874
refl 3865
law 3876
subst 3873 3865 3815 3875 3877
mp 3868 3872 3878
mp 3852 3867 3879
+ 2378 1
= 3881 2378
imp 3882 80
all 3883
imp 3884 80
+ 2763 1
= 3886 2763
imp 3887 80
all 3888
imp 3889 80
= 2230 5
imp 3891 80
all 3892
imp 3893 80
+ 2763 5
= 3858 3895
imp 3896 80
all 3897
imp 3898 80
imp 3894 3899
imp 3890 3900
+ 3800 1
= 3902 3800
imp 3903 80
all 3904
imp 3905 80
+ 3800 17
+ 3907 1
+ 3800 5
= 3908 3909
imp 3910 80
all 3911
imp 3912 80
imp 99 3913
imp 3906 3914
all 3915
* 1670 204
+ 3917 1
= 3918 103
imp 3919 80
all 3920
imp 3921 80
+ 3917 17
+ 3923 1
= 3924 126
imp 3925 80
all 3926
imp 3927 80
imp 99 3928
imp 3922 3929
all 3930
all 3931
spec 135 210 872
spec 3932 210 3933
spec 3916 225 3934
spec 3901 202 3935
spec 83 210 872
mp 3885 3936 3937
mp 209 3938 872
mp 3848 3880 3939
mp 3828 3842 3940
+ 500 1
= 3942 3591
imp 3943 80
all 3944
imp 3945 80
= 3820 500
imp 3947 80
all 3948
imp 3949 80
= 3834 3783
imp 3951 80
all 3952
imp 3953 80
+ 3783 1
= 3955 5
imp 3956 80
all 3957
imp 3958 80
imp 3959 3838
imp 3954 3960
+ 3800 1111
+ 3962 1
= 3963 17
imp 3964 80
all 3965
imp 3966 80
= 3963 5
imp 3968 80
all 3969
imp 3970 80
imp 99 3971
imp 3967 3972
all 3973
spec 116 3172 872
spec 3974 213 3975
spec 3961 214 3976
* 205 150
+ 3978 1
= 3979 500
imp 3980 80
all 3981
imp 3982 80
= 3820 3978
imp 3984 80
all 3985
imp 3986 80
* 423 225
= 3834 3988
imp 3989 80
all 3990
imp 3991 80
+ 3988 1
= 3993 5
imp 3994 80
all 3995
imp 3996 80
imp 3997 3838
imp 3992 3998
spec 3974 3168 3975
spec 3999 213 4000
= 3172 3168
= 3819 1
imp 4003 3838
spec 101 3172 872
spec 4004 3168 4005
= 1 3978
mulS 202 5
law 4008
refl 3168
law 4010
subst 4007 3168 3172 4009 4011
mp 4002 4006 4012
mp 3987 4001 4013
= 3993 602
imp 4015 80
all 4016
imp 4017 80
imp 1571 4018
imp 2762 4019
= 3680 1111
imp 4021 80
all 4022
imp 4023 80
* 1111 17
+ 4025 1
= 4026 1112
imp 4027 80
all 4028
imp 4029 80
imp 99 4030
imp 4024 4031
all 4032
+ 1670 1
= 4034 103
imp 4035 80
all 4036
imp 4037 80
* 1670 17
+ 4039 1
= 4040 139
imp 4041 80
all 4042
imp 4043 80
imp 99 4044
imp 4038 4045
all 4046
all 4047
spec 148 202 872
spec 4048 202 4049
spec 4033 6 4050
spec 4020 1 4051
mp 2757 4052 2796
mp 186 4053 872
mp 3983 4014 4054
mp 3950 3977 4055
= 214 214
spec 3944 17 872
mp 4057 4058 3706
intro 4059
mp 3946 4056 4060
mp 3824 3941 4061
mp 3779 3818 4062
= 214 211
= 3591 1
imp 4065 3793
spec 101 214 872
spec 4066 211 4067
= 1 3569
refl 211
law 4070
subst 4069 211 204 872 4071
subst 4065 204 211 4072 872
mp 4064 4068 4073
mp 3775 4063 4074
mp 3769 3770 4075
intro 4076
imp 178 80
spec 200 1 872
spec 199 5 4079
mp 4078 4080 872
mp 186 4077 4081
intro 4082
dne 4083
intro 4084
intro 4085
intro 4086
gen 4087
gen 4088
gen 4089
gen 4090
gen 4091
gen 4092
mp 224 3763 4093
intro 4094
imp 1953 80
spec 189 1 872
spec 188 5 4097
imp 112 80
imp 4099 3578
spec 180 5 872
spec 4100 1 4101
mp 174 4102 872
mp 178 4098 4103
imp 1952 112
spec 101 5 872
spec 4105 1 4106
subst 1953 1 5 872 1973
mp 95 4107 4108
mp 99 872 4109
intro 4110
mp 4096 4104 4111
intro 4112
gen 4113
gen 4114
mp 201 4095 4115
intro 4116
= 365 17
imp 4118 80
all 4119
imp 4120 80
imp 99 1571
imp 4121 4122
spec 1584 1 1585
spec 4123 5 4124
imp 1952 80
imp 4126 1571
imp 112 4127
spec 189 5 872
spec 4128 1 4129
mp 99 4130 872
mp 182 4131 872
mp 186 4125 4132
mp 178 4133 872
mp 1558 1559 4134
intro 4135
dne 4136
intro 4137
intro 4138
gen 4139
gen 4140
mp 194 4117 4141
intro 4142
spec 172 1 872
mp 166 4144 872
= 203 103
imp 4146 80
all 4147
imp 4148 80
spec 4147 1 872
+ 202 5
= 4151 1
= 1 124
refl 126
law 4154
subst 4153 126 17 872 4155
subst 2208 17 126 4156 2216
= 4151 119
subst 765 5 167 872 1363
+ 51 3557
+ 103 167
+ 118 6
= 1 4162
= 4162 1
+ 103 394
+ 51 5
+ 118 4166
= 4167 1
+ 51 104
+ 118 5
+ 51 4170
= 4171 394
= 119 3556
spec 15 103 872
spec 4173 1 4174
refl 4169
law 4176
subst 4172 104 3557 4175 4177
+ 118 394
+ 51 119
= 4179 4180
+ 204 8
+ 5 569
= 4182 4183
all 4184
spec 34 103 872
spec 4185 51 4186
spec 4181 1 4187
subst 4168 4169 4160 4178 4188
= 4162 119
= 6 1
spec 15 1 872
spec 14 51 4192
+ 5 51
= 1 4194
= 4194 1
s 1517
+ 5 0
s 4198
= 4199 167
add0 1
law 4201
refl 4197
law 4203
subst 4200 1517 1 4202 4204
addS 1 0
law 4206
subst 4196 4197 167 4205 4207
refl 1535
law 4209
subst 4195 1535 167 4208 4210
subst 4191 1535 394 4193 4211
refl 4161
law 4213
subst 4190 167 394 4212 4214
subst 4164 4165 4160 4189 4215
subst 4163 4161 4160 4216 4214
+ 51 103
+ 4218 1
+ 51 118
+ 4220 5
= 4221 1
+ 4220 1
= 4223 4180
+ 4166 1
+ 51 8
= 4225 4226
all 4227
spec 23 51 872
spec 4228 103 4229
spec 4224 1 4230
subst 4222 4169 4160 4178 4231
= 4151 13
= 202 1
+ 103 51
spec 4173 51 4174
+ 118 51
= 1 4237
= 4237 1
+ 103 0
s 4240
+ 118 0
s 4242
= 4243 167
add0 103
law 4245
refl 4241
law 4247
subst 4244 4240 103 4246 4248
addS 103 0
law 4250
subst 4239 4241 225 4249 4251
refl 4235
law 4253
subst 4238 4235 225 4252 4254
subst 4234 4235 4218 4236 4255
refl 365
law 4257
subst 4233 225 4218 4256 4258
subst 4152 4219 4160 4232 4259
subst 4152 4160 4161 4217 4260
subst 4158 167 5 4159 4261
subst 4152 126 17 4157 4262
mp 4118 4150 4263
intro 4264
mp 4149 872 4265
intro 4266
gen 4267
mp 170 4145 4268
intro 4269
dne 4270
mp 4121 872 4271
intro 4272
= 103 104
subst 1953 1 0 872 1973
= 1 4240
+ 17 0
add0 17
law 4278
refl 4277
law 4280
subst 4276 4277 17 4279 4281
subst 4274 0 1 4275 4282
subst 3267 25 5 872 4283
mp 37 872 4284
intro 4285
dne 4286
mp 4121 872 4287
intro 4288
mp 166 4273 4289
intro 4290
dne 4291
mp 4121 872 4292
intro 4293
gen 4294
mp 98 872 4295
intro 4296
dne 4297
intro 4298
intro 4299
gen 4300
gen 4301
mp 190 4143 4302
intro 4303
imp 186 80
= 8 150
imp 4306 80
all 4307
imp 4308 80
imp 4305 4309
all 4310
imp 180 4311
all 4312
imp 88 80
= 8 0
imp 4315 80
all 4316
imp 4317 80
imp 4314 4318
all 4319
ind 180
mp 88 872 3236
intro 4322
dne 4323
intro 4324
gen 4325
mp 4320 4321 4326
= 25 225
imp 4328 80
all 4329
imp 4330 80
= 8 202
imp 4332 80
all 4333
imp 4334 80
spec 157 1 872
spec 156 17 4336
= 119 5
imp 4338 80
all 4339
imp 4340 80
imp 4341 80
= 8 118
imp 4343 80
all 4344
imp 4345 80
imp 4342 4346
spec 4347 1 872
= 203 6
imp 4349 80
all 4350
imp 4351 80
imp 4341 4352
spec 157 17 872
spec 4353 1 4354
mp 112 4355 872
subst 1581 167 5 4159 4356
mp 4121 872 4357
intro 4358
mp 4099 4348 4359
mp 3578 4337 4360
subst 4335 167 5 4159 4361
mp 4331 872 4362
intro 4363
gen 4364
mp 170 4145 4365
intro 4366
dne 4367
mp 4309 872 4368
intro 4369
= 8 225
imp 4371 80
all 4372
imp 4373 80
spec 88 6 872
subst 4374 0 1 4275 4375
mp 4309 872 4376
intro 4377
mp 166 4370 4378
intro 4379
dne 4380
intro 4381
gen 4382
intro 4383
gen 4384
mp 4313 4327 4385
mp 181 4304 4386
intro 4387
= 167 0
imp 4389 80
= 6 167
imp 4391 80
all 4392
imp 4393 80
imp 4390 4394
imp 172 4395
all 4396
= 0 167
imp 4398 80
all 4399
imp 4400 80
imp 790 4401
ind 172
dne 1021
intro 4404
mp 4402 4403 4405
= 167 167
spec 4392 1 872
refl 167
law 4409
mp 4407 4408 4410
intro 4411
intro 4412
intro 4413
gen 4414
mp 4397 4406 4415
mp 173 4388 4416
intro 4417
nz 1
law 4419
+ 5 167
= 4421 4198
+ 1 6
= 4423 1517
= 6 0
imp 4424 4425
+ 1 150
= 4427 13
= 150 5
imp 4428 4429
all 4430
spec 46 167 872
spec 4431 0 4432
spec 4426 5 4433
+ 17 6
= 4435 1
+ 150 5
= 4437 1
= 1 4277
add0 5
law 4440
refl 4198
law 4442
subst 4439 4198 5 4441 4443
subst 4438 5 4198 4444 872
+ 51 13
= 1 4437
+ 51 17
+ 4448 5
= 4449 1
+ 51 18
= 4451 394
= 25 42
spec 15 5 872
spec 4453 1 4454
refl 4226
law 4456
subst 4452 8 13 4455 4457
+ 4448 1
+ 51 25
= 4459 4460
spec 4228 5 4229
spec 4461 1 4462
subst 4450 4226 4446 4458 4463
= 4437 13
spec 4453 51 4454
+ 17 51
= 1 4467
= 4467 1
s 4277
= 4470 167
refl 4199
law 4472
subst 4471 4198 5 4441 4473
addS 5 0
law 4475
subst 4469 4199 6 4474 4476
refl 4194
law 4478
subst 4468 4194 6 4477 4479
subst 3112 4194 4166 4466 4480
refl 7
law 4482
subst 4465 6 4166 4481 4483
subst 4438 4225 4446 4464 4484
subst 4447 7 4446 4485 4483
+ 5 394
+ 17 4166
= 4488 1
+ 17 394
= 4490 4460
+ 103 8
+ 5 104
= 4492 4493
all 4494
spec 34 5 872
spec 4495 51 4496
spec 4491 1 4497
subst 4489 4226 4446 4458 4498
= 4435 25
refl 4421
law 4501
subst 4500 167 394 4212 4502
subst 4436 4487 4446 4499 4503
subst 4436 4446 7 4486 4504
subst 4436 7 4198 4445 4505
mp 4422 4434 4506
mp 4389 4420 4507
mp 80 872 4508
intro 4509
gen 4510
mp 161 872 4511
intro 4512
dne 4513
intro 4514
gen 4515
mp 164 4418 4516
intro 4517
= 365 150
imp 4519 80
all 4520
imp 4521 80
spec 4520 1 872
+ 225 5
= 4524 167
= 1 126
refl 25
law 4527
subst 4526 25 5 872 4528
subst 765 5 25 4529 1363
= 4524 1
+ 51 42
s 25
s 126
= 1 4534
= 4534 1
+ 42 51
+ 5 103
+ 4538 51
= 4539 1
+ 1 4448
= 4487 4226
spec 34 1 872
spec 33 51 4543
spec 4542 17 4544
+ 1 4467
+ 5 4235
= 4547 8
= 104 3557
spec 15 17 872
spec 4549 51 4550
refl 4546
law 4552
subst 4548 4467 4448 4551 4553
+ 4538 1
= 4555 4493
spec 23 1 872
spec 22 17 4557
spec 4556 51 4558
subst 4540 4546 4541 4554 4559
subst 4540 4541 4532 4545 4560
s 42
= 1 4539
+ 42 0
s 4564
+ 4538 0
s 4566
= 4567 167
add0 42
law 4569
refl 4565
law 4571
subst 4568 4564 42 4570 4572
addS 42 0
law 4574
subst 4540 4565 4562 4573 4575
refl 4537
law 4577
subst 4563 4537 4562 4576 4578
= 4534 167
spec 4549 1 4550
refl 4533
law 4582
subst 4580 25 42 4581 4583
subst 4536 4562 4537 4579 4584
subst 4536 4537 4532 4561 4585
subst 4535 4533 4532 4586 4583
+ 4218 5
= 4588 1
+ 51 126
= 4590 394
refl 4460
law 4592
subst 4591 25 42 4581 4593
= 4219 4169
spec 4228 17 4229
spec 4595 1 4596
subst 4589 4460 4532 4594 4597
= 4524 13
= 225 1
= 1 4235
= 4235 1
= 4241 167
refl 4470
law 4604
subst 4603 4277 17 4279 4605
addS 17 0
law 4607
subst 4602 4470 150 4606 4608
refl 4467
law 4610
subst 4601 4467 150 4609 4611
subst 4600 4467 4448 4551 4612
refl 151
law 4614
subst 4599 150 4448 4613 4615
subst 4531 4459 4532 4598 4616
subst 4531 4532 4533 4587 4617
subst 4525 25 5 4530 4618
mp 152 4523 4619
intro 4620
mp 4522 872 4621
intro 4622
gen 4623
mp 98 872 4624
intro 4625
dne 4626
intro 4627
gen 4628
gen 4629
mp 158 4518 4630
intro 4631
* 204 103
+ 4633 1
= 4634 137
imp 4635 80
all 4636
imp 4637 80
* 341 118
+ 4639 1
= 4640 4633
imp 4641 80
all 4642
imp 4643 80
+ 1455 748
+ 4633 4645
= 4646 137
spec 4642 4645 872
* 17 118
+ 4649 61
+ 4639 4650
= 4651 527
+ 204 5
+ 341 17
= 1 4654
refl 4653
law 4656
subst 4655 4653 118 872 4657
subst 3531 118 4653 4658 3533
* 4654 5
+ 4649 4660
+ 4639 4661
* 4654 1
= 4662 4663
= 1 4170
refl 104
law 4666
subst 4665 104 17 872 4667
subst 2208 17 104 4668 2216
= 4662 1
* 103 204
+ 1455 4671
+ 2053 4672
+ 61 4673
* 4653 104
* 4654 4170
= 1 4676
= 4676 1
+ 5 204
* 4679 3557
+ 17 341
+ 5 118
* 4681 4682
= 4683 1
+ 61 1455
+ 2053 4671
+ 4685 4686
+ 1610 4649
* 118 341
+ 342 4689
+ 4688 4690
= 4691 1
+ 1455 4686
+ 61 4693
+ 4649 4690
+ 1610 4695
+ 1610 1
= 4696 4697
+ 342 1
+ 4649 4699
+ 4649 1
+ 342 4701
= 4700 4702
+ 4671 8
+ 4671 1
+ 5 4705
= 4704 4706
all 4707
spec 34 1455 872
spec 4708 2053 4709
spec 4703 4671 4710
refl 4694
law 4712
subst 4698 4693 4673 4711 4713
+ 4688 1
+ 1610 4701
= 4715 4716
* 17 103
+ 4718 5
+ 4719 1
+ 4718 8
= 4720 4721
all 4722
spec 23 61 872
spec 4723 1455 4724
spec 4717 4686 4725
subst 4692 4694 4674 4714 4726
* 5 3557
* 204 3557
+ 4728 4729
* 17 4682
* 341 4682
+ 4731 4732
= 4733 1
+ 4685 4729
+ 4688 4732
= 4736 4715
= 4732 1
+ 642 4633
* 341 5
+ 4740 4639
= 4741 1
+ 2053 4633
+ 342 4639
= 4744 4699
= 975 2076
spec 63 204 872
spec 4746 103 4747
refl 4743
law 4749
subst 4745 4633 4671 4748 4750
+ 1 4639
= 4741 4752
spec 4746 1 4747
refl 4739
law 4755
subst 4753 642 2053 4754 4756
subst 4742 4743 4686 4751 4757
* 341 8
+ 4740 975
= 4759 4760
* 428 8
* 428 5
+ 4763 1218
= 4762 4764
all 4765
spec 71 204 872
spec 4766 1 4767
spec 4761 103 4768
subst 4738 4739 4686 4758 4769
refl 4735
law 4771
subst 4737 4729 4686 4770 4772
+ 1 4732
= 4733 4774
= 4731 1
+ 56 1455
+ 66 4649
+ 1 4649
= 4778 4779
= 67 629
spec 63 5 872
spec 4781 1 4782
refl 4777
law 4784
subst 4780 56 61 4783 4785
* 103 8
+ 139 791
= 4787 4788
all 4789
spec 71 5 872
spec 4790 1 4791
spec 69 103 4792
subst 4776 4777 4685 4786 4793
refl 4730
law 4795
subst 4775 4728 4685 4794 4796
subst 4734 4735 4687 4773 4797
* 4681 1
+ 67 975
= 4799 4800
* 126 1
+ 791 56
= 4802 4803
all 4804
spec 77 5 872
spec 4805 204 4806
spec 4801 3557 4807
subst 4684 4730 4687 4798 4808
subst 4684 4687 4674 4727 4809
* 4679 104
* 4681 4170
= 4812 4799
refl 4811
law 4814
subst 4813 104 3557 4175 4815
* 1 4170
= 4676 4817
+ 1 341
= 929 4819
spec 15 204 872
spec 4820 5 4821
refl 4675
law 4823
subst 4818 4653 4679 4822 4824
subst 4678 4811 4680 4816 4825
subst 4678 4680 4674 4810 4826
subst 4677 4675 4674 4827 4824
+ 2053 1455
+ 61 4829
+ 4671 4830
+ 342 4649
+ 1610 4832
+ 4689 4833
= 4834 1
+ 4671 4829
+ 61 4836
+ 4689 4832
+ 1610 4838
= 4839 4697
= 4838 1
+ 4671 1455
+ 2053 4842
+ 4689 4649
+ 342 4844
= 4845 4699
+ 4689 1
+ 1 4689
= 4847 4848
spec 15 4671 872
spec 4849 1455 4850
refl 4843
law 4852
subst 4846 4842 4672 4851 4853
+ 4689 4699
+ 342 4847
= 4855 4856
* 204 428
+ 4858 8
+ 4858 1
+ 5 4860
= 4859 4861
all 4862
spec 34 4671 872
spec 4863 2053 4864
spec 4857 1455 4865
subst 4841 4843 4673 4854 4866
refl 4837
law 4868
subst 4840 4836 4673 4867 4869
+ 4689 4697
+ 1610 4847
= 4871 4872
spec 4863 61 4864
spec 4873 4829 4874
subst 4835 4837 4674 4870 4875
* 4653 1
+ 1455 4877
+ 4671 4878
+ 4689 4661
= 4880 4847
= 4661 1
+ 61 2053
+ 1455 4883
+ 1610 342
+ 4649 4885
= 4886 1
+ 1455 2053
+ 61 4888
+ 4649 342
+ 1610 4890
= 4891 4697
= 4701 4779
spec 15 1455 872
spec 4893 2053 4894
refl 4889
law 4896
subst 4892 4888 4829 4895 4897
+ 4649 4697
= 4899 4716
spec 4708 61 4709
spec 4900 2053 4901
subst 4887 4889 4830 4898 4902
= 4661 4701
= 4660 1
* 4679 1
* 4681 5
= 4907 1
+ 56 642
+ 66 4740
= 4910 1
+ 61 642
+ 1610 4740
= 4913 4697
refl 4912
law 4915
subst 4914 642 2053 4754 4916
+ 1 4740
= 4910 4918
refl 4909
law 4920
subst 4919 56 61 4783 4921
subst 4911 4912 4883 4917 4922
spec 4801 1 4807
subst 4908 4909 4883 4923 4924
= 4660 61
refl 4877
law 4927
subst 4926 4653 4679 4822 4928
subst 4905 4906 4883 4925 4929
refl 4878
law 4931
subst 4904 4877 4883 4930 4932
subst 4882 4884 4830 4903 4933
refl 4879
law 4935
subst 4881 4878 4830 4934 4936
+ 1 4661
= 4662 4938
+ 4633 4878
refl 4940
law 4941
subst 4939 4633 4671 4748 4942
subst 4670 4879 4831 4937 4943
subst 4670 4831 4674 4876 4944
subst 4670 4674 4675 4828 4945
subst 4664 104 17 4669 4946
subst 4652 4653 118 4659 4947
mp 4647 4648 4948
intro 4949
mp 4644 872 4950
intro 4951
gen 4952
mp 107 872 4953
intro 4954
dne 4955
mp 4638 872 4956
intro 4957
gen 4958
mp 122 872 4959
intro 4960
dne 4961
intro 4962
intro 4963
gen 4964
gen 4965
gen 4966
gen 4967
mp 149 4632 4968
intro 4969
+ 204 103
+ 4971 1
= 4972 124
imp 4973 80
all 4974
imp 4975 80
+ 341 118
+ 4977 1
= 4978 4971
imp 4979 80
all 4980
imp 4981 80
+ 4971 8
= 4983 124
spec 4980 8 872
+ 4977 18
= 4986 3557
+ 4654 1
= 4986 4988
= 4986 1
+ 103 204
+ 5 4991
+ 1 4992
+ 4653 104
+ 4654 4170
= 1 4995
= 4995 1
+ 4679 3557
+ 4681 4682
= 4999 1
+ 1 4991
+ 5 5001
spec 4495 1 4496
spec 32 4991 5003
+ 204 3557
+ 5 5005
+ 341 4682
+ 17 5007
= 5008 25
= 5007 1
+ 1 4971
+ 5 4977
= 5012 8
spec 4820 103 4821
refl 5011
law 5015
subst 5013 4971 4991 5014 5016
+ 341 8
+ 5 929
= 5018 5019
+ 428 8
+ 5 1167
= 5021 5022
all 5023
spec 34 204 872
spec 5024 1 5025
spec 5020 103 5026
subst 5010 5011 5001 5017 5027
refl 5006
law 5029
subst 5009 5005 5001 5028 5030
+ 4681 1
+ 17 929
= 5032 5033
+ 126 1
= 5035 4492
all 5036
spec 23 5 872
spec 5037 204 5038
spec 5034 3557 5039
subst 5000 5006 5002 5031 5040
subst 5000 5002 4993 5004 5041
+ 4679 104
+ 4681 4170
= 5044 5032
refl 5043
law 5046
subst 5045 104 3557 4175 5047
+ 1 4170
= 4995 5049
refl 4994
law 5051
subst 5050 4653 4679 4822 5052
subst 4997 5043 4998 5048 5053
subst 4997 4998 4993 5042 5054
subst 4996 4994 4993 5055 5052
+ 4991 13
+ 118 341
+ 5 17
+ 5058 5059
= 5060 1
+ 1 4679
+ 103 5062
+ 5 4681
+ 118 5064
= 5065 1
+ 103 4679
+ 1 5067
+ 118 4681
+ 5 5069
= 5070 8
+ 118 25
+ 17 119
= 5072 5073
spec 4185 5 4186
spec 5074 204 5075
refl 5068
law 5077
subst 5071 5067 4992 5076 5078
+ 118 8
+ 5 119
= 5080 5081
spec 4185 1 4186
spec 5082 4679 5083
subst 5066 5068 4993 5079 5084
+ 204 13
+ 103 5086
+ 341 5059
+ 118 5088
= 5089 119
= 5088 1
+ 1 4653
+ 5 4654
= 5093 8
refl 5092
law 5095
subst 5094 4653 4679 4822 5096
spec 5020 5 5026
subst 5091 5092 5062 5097 5098
refl 5087
law 5100
subst 5090 5086 5062 5099 5101
+ 5058 1
+ 118 929
= 5103 5104
+ 4653 1
= 5106 4182
all 5107
spec 23 103 872
spec 5108 204 5109
spec 5105 13 5110
subst 5061 5087 5063 5102 5111
subst 5061 5063 4993 5085 5112
+ 4991 8
+ 5058 18
= 5115 5103
refl 5114
law 5117
subst 5116 8 13 4455 5118
+ 1 18
= 4986 5120
refl 4983
law 5122
subst 5121 4971 4991 5014 5123
subst 4990 5114 5057 5119 5124
subst 4990 5057 4993 5113 5125
subst 4990 4993 4994 5056 5126
subst 4989 104 17 4669 5127
subst 4987 4653 118 4659 5128
mp 4984 4985 5129
intro 5130
mp 4982 872 5131
intro 5132
gen 5133
mp 107 872 5134
intro 5135
dne 5136
mp 4976 872 5137
intro 5138
gen 5139
mp 122 872 5140
intro 5141
dne 5142
intro 5143
intro 5144
gen 5145
gen 5146
gen 5147
gen 5148
mp 136 4970 5149
intro 5150
= 119 17
imp 5152 80
all 5153
imp 5154 80
= 569 103
imp 5156 80
all 5157
imp 5158 80
= 5080 17
spec 5157 8 872
+ 204 18
= 5162 1
= 5162 13
= 1 118
+ 204 17
= 1 5166
refl 4170
law 5168
subst 5167 4170 103 872 5169
refl 103
law 5171
subst 5165 103 4170 5170 5172
+ 1 4682
+ 4170 1
+ 5166 5
= 1 5176
= 5176 1
+ 4682 1
+ 17 204
+ 5180 5
= 5181 1
+ 5 3556
spec 32 118 5003
+ 17 4653
= 5185 25
= 569 3561
spec 15 118 872
spec 5187 1 5188
refl 5081
law 5190
subst 5186 119 3556 5189 5191
+ 5180 1
+ 17 569
= 5193 5194
spec 5037 118 5038
spec 5195 1 5196
subst 5182 5081 5183 5192 5197
subst 5182 5183 5174 5184 5198
= 5176 13
spec 5187 5 5188
refl 5175
law 5202
subst 5200 4170 4682 5201 5203
subst 5178 5179 5174 5199 5204
subst 5177 5175 5174 5205 5203
+ 118 13
+ 204 5059
= 5208 1
+ 5 5166
= 5210 8
refl 5049
law 5212
subst 5211 4170 4682 5201 5213
all 5020
spec 34 118 872
spec 5215 1 5216
spec 4184 5 5217
subst 5209 5049 5174 5214 5218
= 5162 569
refl 5080
law 5221
subst 5220 8 13 4455 5222
subst 5163 5207 5174 5219 5223
subst 5163 5174 5175 5206 5224
subst 5164 4170 103 5173 5225
subst 5163 104 17 4669 5226
mp 5160 5161 5227
intro 5228
mp 5159 872 5229
intro 5230
gen 5231
mp 107 872 5232
intro 5233
dne 5234
mp 5155 872 5235
intro 5236
gen 5237
mp 107 872 5238
intro 5239
dne 5240
intro 5241
intro 5242
gen 5243
gen 5244
gen 5245
mp 117 5151 5246
intro 5247
= 4198 1
spec 97 0 872
= 4277 1
subst 5251 5 1 872 4441
mp 5249 5250 5252
intro 5253
intro 5254
gen 5255
gen 5256
mp 102 5248 5257
intro 5258
= 1535 167
spec 91 51 872
= 1 6
subst 5262 167 394 4212 4410
subst 4196 394 167 5263 4193
mp 5260 5261 5264
intro 5265
gen 5266
mp 94 5259 5267
intro 5268
spec 86 1 872
spec 3 1 872
mp 3 5270 5271
intro 5272
gen 5273
mp 89 5269 5274
intro 5275
= 1517 1
spec 81 0 872
mp 5277 5278 4202
intro 5279
gen 5280
mp 84 5276 5281
intro 5282
+ 103 17
* 5284 5
= 5285 1
* 1 18
* 5 5284
= 5288 1
+ 629 61
+ 1455 1610
= 5291 1
+ 67 61
+ 139 1610
+ 139 1
= 5294 5295
spec 63 1 872
spec 62 5 5297
refl 5293
law 5299
subst 5296 61 56 5298 5300
+ 1 1610
= 5291 5302
spec 62 17 5297
refl 5290
law 5305
subst 5303 629 67 5304 5306
subst 5292 5293 74 5301 5307
* 5 104
+ 1455 56
= 5309 5310
spec 71 1 872
spec 70 17 5312
spec 5311 5 5313
subst 5289 5290 74 5308 5314
* 5284 1
* 1 5284
= 5316 5317
spec 63 18 872
spec 5318 1 5319
subst 5286 5287 74 5315 5320
gen 5321
gen 5322
gen 5323
mp 78 5283 5324
intro 5325
* 17 4421
* 17 167
+ 66 5328
= 5327 5329
imp 69 5330
all 5331
* 5 1517
* 5 0
+ 56 5334
= 5333 5335
ind 69
* 17 4198
= 5338 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5342 5343
* 17 0
= 1 5345
mul0 5
law 5347
refl 5334
law 5349
subst 5346 5334 0 5348 5350
refl 5341
law 5352
subst 5344 0 5334 5351 5353
= 1 5342
add0 56
law 5356
subst 5355 5341 56 5357 5353
subst 5340 5341 5335 5354 5358
= 5338 67
refl 5333
law 5361
subst 5360 1517 1 4202 5362
subst 5339 56 5335 5359 5363
mp 5336 5337 5364
* 103 4435
= 5366 1
* 17 9
s 18
* 103 5369
= 5370 1
+ 65 17
* 103 18
+ 5373 103
= 5374 1
+ 68 17
* 103 17
+ 5377 139
+ 5378 103
= 5379 1
+ 67 17
+ 66 5381
+ 139 103
+ 5377 5383
+ 5377 1
= 5384 5385
* 103 6
= 1 5387
mulS 17 1
law 5389
refl 5328
law 5391
subst 5388 5328 5381 5390 5392
refl 5382
law 5394
subst 5386 5381 5328 5393 5395
+ 5378 1
+ 5377 5295
= 5397 5398
* 118 103
+ 5400 5
+ 5401 1
+ 5400 8
= 5402 5403
all 5404
spec 23 66 872
spec 5405 67 5406
spec 5399 17 5407
subst 5380 5382 5329 5396 5408
= 5374 3557
refl 5372
law 5411
subst 5410 65 68 872 5412
subst 5375 5376 5329 5409 5413
mulS 17 8
law 5415
subst 5371 5372 5329 5414 5416
= 5366 791
addS 5 1
law 5419
refl 5327
law 5421
subst 5418 4421 9 5420 5422
subst 5367 5368 5329 5417 5423
intro 5424
gen 5425
mp 5332 5365 5426
gen 5427
gen 5428
mp 72 5326 5429
intro 5430
* 5 167
= 5432 2876
imp 62 5433
all 5434
* 1 0
= 5436 48
ind 62
= 5334 1
* 0 5
= 1 5440
spec 49 1 872
refl 48
law 5443
subst 5441 48 0 5442 5444
mul0 1
law 5446
subst 5439 0 48 5445 5447
mp 5437 5438 5448
* 17 6
= 5450 1
+ 56 5
+ 66 17
= 5453 1
+ 61 5
* 6 17
= 1 5456
spec 59 1 872
spec 58 5 5458
refl 2876
law 5460
subst 5457 2876 5455 5459 5461
= 5453 42
refl 5452
law 5464
subst 5463 56 61 872 5465
subst 5454 5455 2876 5462 5466
mulS 5 1
law 5468
subst 5451 5452 2876 5467 5469
intro 5470
gen 5471
mp 5435 5449 5472
gen 5473
mp 64 5431 5474
intro 5475
* 6 167
+ 5432 167
= 5477 5478
imp 58 5479
all 5480
+ 5436 0
= 3036 5482
ind 58
= 3040 1
= 0 1
+ 5334 0
= 1 5487
add0 5436
law 5489
refl 5482
law 5491
subst 5488 5482 5436 5490 5492
= 1 5334
refl 5436
law 5495
subst 5494 5436 0 5447 5496
subst 5486 5436 5482 5493 5497
subst 5485 0 5482 5498 3044
mp 5483 5484 5499
* 150 6
= 5501 1
* 150 5
+ 5503 150
= 5504 1
+ 57 6
+ 66 5
+ 5507 150
= 5508 1
+ 57 5
s 5510
+ 5507 17
s 5512
= 5513 1
+ 5452 1
s 5515
+ 5453 5
s 5517
= 5518 1
+ 5452 167
+ 5453 6
= 5521 4423
= 1 5450
refl 5432
law 5524
subst 5523 5432 5452 5469 5525
refl 5520
law 5527
subst 5522 5452 5432 5526 5528
= 1 5521
addS 5452 1
law 5531
subst 5530 5520 5516 5532 5528
subst 5519 5520 5478 5529 5533
= 5513 167
+ 5507 1
+ 5343 5
= 5536 5537
+ 5377 5
+ 5539 1
+ 5385 5
= 5540 5541
all 5542
spec 29 56 872
spec 5543 1 5544
spec 5538 5 5545
refl 5511
law 5547
subst 5535 5510 5515 5546 5548
subst 5514 5516 5478 5534 5549
addS 57 5
law 5551
subst 5509 5511 5478 5550 5552
= 5504 4427
subst 5554 55 57 872 3187
subst 5505 5506 5478 5553 5555
mulS 6 1
law 5557
subst 5502 3185 5478 5556 5558
intro 5559
gen 5560
mp 5481 5500 5561
gen 5562
mp 60 5476 5563
intro 5564
* 51 167
= 5566 167
imp 53 5567
all 5568
* 51 0
= 5570 0
ind 53
mul0 51
law 5573
mp 5571 5572 5574
* 51 6
= 5576 1
+ 52 51
+ 322 51
= 5579 1
+ 52 0
s 5581
+ 322 0
s 5583
= 5584 1
s 52
= 323 167
refl 5586
law 5588
subst 5587 52 1 872 5589
= 5584 167
add0 52
law 5592
refl 5582
law 5594
subst 5591 5581 52 5593 5595
subst 5585 5586 167 5590 5596
addS 52 0
law 5598
subst 5580 5582 167 5597 5599
mulS 51 1
law 5601
subst 5577 5578 167 5600 5602
intro 5603
gen 5604
mp 5569 5575 5605
mp 54 5565 5606
intro 5607
* 0 167
= 5609 0
imp 49 5610
all 5611
* 0 0
= 5613 0
ind 49
mul0 0
law 5616
mp 5614 5615 5617
* 0 6
= 5619 1
+ 48 0
+ 5440 0
= 5622 1
add0 48
law 5624
subst 5623 48 0 872 5625
mulS 0 1
law 5627
subst 5620 5621 0 5626 5628
intro 5629
gen 5630
mp 5612 5618 5631
mp 50 5608 5632
intro 5633
= 104 25
imp 5635 2204
= 119 8
= 118 5
imp 5637 5638
all 5639
spec 40 17 872
spec 5640 5 5641
spec 5636 1 5642
= 126 1
= 4538 1
spec 14 5 4192
subst 5645 13 8 5646 872
subst 5644 42 8 5647 4581
mp 36 5643 5648
intro 5649
gen 5650
gen 5651
gen 5652
mp 47 5634 5653
intro 5654
+ 17 167
= 5656 4421
imp 5657 37
imp 38 5658
all 5659
= 4198 1517
imp 5661 95
ind 38
subst 5251 1517 1 4202 872
subst 1952 4198 1 5664 4444
intro 5665
mp 5662 5663 5666
= 4533 9
inj 25 8
law 5669
+ 103 6
= 5671 1
subst 5672 4421 9 5420 872
= 1 5671
addS 17 1
law 5675
refl 5656
law 5677
subst 5674 5656 4533 5676 5678
subst 4536 5656 9 5673 5679
mp 5668 5670 5680
mp 36 872 5681
intro 5682
intro 5683
gen 5684
mp 5660 5667 5685
gen 5686
gen 5687
mp 41 5655 5688
intro 5689
+ 103 18
= 5691 1
+ 5284 5
= 5693 1
+ 5059 1
+ 17 103
+ 5696 1
+ 17 104
= 5697 5698
spec 5037 17 5038
spec 5699 1 5700
= 5693 13
spec 4549 5 4550
refl 19
law 5704
subst 5702 18 5059 5703 5705
subst 5694 5695 31 5701 5706
= 1 5693
+ 5284 1
+ 103 25
= 5709 5710
= 5175 5080
all 5712
spec 23 17 872
spec 5713 5 5714
spec 5711 1 5715
subst 5708 19 20 5716 5705
subst 5692 19 31 5707 5717
gen 5718
gen 5719
gen 5720
mp 35 5690 5721
intro 5722
+ 17 13
+ 126 17
= 1 5725
spec 5713 1 5714
spec 5036 5 5727
refl 26
law 5729
subst 5726 26 5724 5728 5730
= 5691 104
refl 20
law 5733
subst 5732 8 13 4455 5734
subst 5692 5724 26 5731 5735
subst 5694 20 26 5736 5716
gen 5737
gen 5738
gen 5739
mp 30 5723 5740
intro 5741
+ 18 167
+ 17 4421
= 5743 5744
imp 21 5745
all 5746
+ 8 0
+ 5 1517
= 5748 5749
ind 21
+ 18 0
= 5752 1
= 18 25
= 1 4198
refl 1517
law 5756
subst 5755 1517 1 4202 5757
refl 8
law 5759
subst 5754 1 1517 5758 5760
add0 8
law 5762
subst 5753 8 5749 5761 5763
mp 5750 5751 5764
+ 5284 6
= 5766 1
s 19
s 5693
= 5769 1
s 20
s 5691
= 5772 1
+ 17 9
+ 103 5369
= 5775 104
= 1 4435
subst 5777 4421 9 5420 4502
refl 5774
law 5779
subst 5776 9 4421 5778 5780
= 1 5775
addS 17 8
law 5783
subst 5782 5774 5771 5784 5780
subst 5773 5774 5744 5781 5785
= 5769 167
refl 5768
law 5788
subst 5787 19 20 872 5789
subst 5770 5771 5744 5786 5790
addS 18 1
law 5792
subst 5767 5768 5744 5791 5793
intro 5794
gen 5795
mp 5747 5765 5796
gen 5797
gen 5798
mp 24 5742 5799
intro 5800
+ 167 5
= 4421 5802
imp 14 5803
all 5804
= 1517 2
ind 14
+ 0 5
= 1 5808
refl 2
law 5810
subst 5809 2 1 5271 5811
subst 5249 1 2 5812 4202
mp 5806 5807 5813
= 5369 1
s 13
+ 6 17
= 1 5817
spec 11 1 872
spec 10 5 5819
refl 5802
law 5821
subst 5818 5802 5816 5820 5822
= 5369 167
refl 9
law 5825
subst 5824 8 13 872 5826
subst 5815 5816 5802 5823 5827
subst 4436 9 5802 5828 5420
intro 5829
gen 5830
mp 5805 5814 5831
gen 5832
mp 16 5801 5833
intro 5834
+ 6 167
s 4421
= 5836 5837
imp 10 5838
all 5839
+ 167 0
= 5841 4197
ind 10
+ 6 0
= 5844 1
subst 4391 1 1517 5758 4410
add0 167
law 5847
subst 5845 167 4197 5846 5848
mp 5842 5843 5849
+ 150 6
= 5851 1
s 7
s 4437
= 5854 1
s 9
s 5369
= 5857 167
refl 5856
law 5859
subst 5858 9 4421 5778 5860
= 5854 167
refl 5853
law 5863
subst 5862 7 9 872 5864
subst 5855 5856 5837 5861 5865
addS 6 1
law 5867
subst 5852 5853 5837 5866 5868
intro 5869
gen 5870
mp 5840 5850 5871
gen 5872
mp 12 5835 5873
intro 5874
+ 0 167
= 5876 167
imp 3 5877
all 5878
+ 0 0
= 5880 0
ind 3
add0 0
law 5883
mp 5881 5882 5884
+ 0 6
= 5886 1
s 2
s 5808
= 5889 167
refl 5888
law 5891
subst 5890 2 1 872 5892
addS 0 1
law 5894
subst 5887 5888 167 5893 5895
intro 5896
gen 5897
mp 5879 5885 5898
mp 4 5875 5899"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((0 = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = 0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = 0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = 0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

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

end Replay
