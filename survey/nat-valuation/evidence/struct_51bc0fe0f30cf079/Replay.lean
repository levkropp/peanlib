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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
* 5 0
s 9
= 8 10
imp 11 3
all 12
imp 13 3
v n2
* 7 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 7
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 0
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 0
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n8
* 0 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 41
+ 75 7
v n5
s 77
* 78 0
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 7 80
+ 85 41
= 15 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 74 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
+ 77 7
= 106 5
imp 107 3
all 108
imp 109 3
= 7 1
imp 110 111
= 15 1
imp 113 111
v n6
= 26 115
imp 116 3
all 117
imp 118 3
v n10
* 0 120
s 121
+ 122 7
= 123 57
imp 124 3
all 125
imp 126 3
+ 62 121
= 41 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 127 133
imp 134 3
imp 50 135
imp 119 136
all 137
all 138
s 34
+ 140 7
* 75 0
s 142
= 141 143
imp 144 3
all 145
imp 146 3
* 7 143
+ 148 34
= 15 149
imp 150 3
all 151
imp 152 3
imp 153 3
imp 147 154
imp 155 3
imp 156 3
imp 139 157
imp 158 3
imp 159 3
imp 24 160
imp 161 3
imp 162 3
all 163
imp 164 3
imp 165 3
all 166
imp 167 3
* 7 15
= 169 34
imp 170 3
imp 168 171
imp 172 3
imp 173 3
all 174
imp 175 3
= 8 77
imp 177 3
all 178
imp 179 3
imp 113 3
* 77 7
= 182 15
imp 183 3
all 184
imp 185 3
imp 186 3
imp 181 187
imp 180 188
imp 189 3
imp 176 190
imp 191 3
imp 192 3
imp 114 193
imp 194 3
imp 195 3
imp 112 196
imp 197 3
imp 198 3
all 199
imp 200 3
= 7 5
imp 201 202
imp 105 203
all 204
all 205
imp 4 206
all 207
all 208"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
* 5 589
s 914
+ 915 1
= 916 278
imp 917 89
all 918
imp 919 89
+ 283 914
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 271 928
imp 256 929
all 930
all 931
= 742 239
imp 933 89
all 934
imp 935 89
+ 244 117
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 932 945
imp 946 89
imp 947 89
imp 252 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 1 51
imp 956 957
all 958
all 959
= 742 879
imp 961 89
all 962
imp 963 89
+ 884 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 972 89
imp 873 973
imp 974 89
imp 975 89
imp 252 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 174 596
imp 985 89
all 986
imp 987 89
* 5 767
s 989
+ 990 1
= 991 278
imp 992 89
all 993
imp 994 89
+ 283 989
= 132 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 271 1003
imp 988 1004
all 1005
all 1006
* 640 5
s 1008
= 742 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 117
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 252 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
* 1 117
= 5 1035
imp 1036 89
imp 1034 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 984 1042
all 1043
all 1044
all 1045
imp 865 322
all 1047
all 1048
imp 322 1049
all 1050
= 133 51
imp 1052 89
all 1053
imp 1054 89
= 5 0
imp 1055 1056
= 17 0
imp 1058 1056
* 5 800
s 1060
+ 1061 1
= 1062 278
imp 1063 89
all 1064
imp 1065 89
+ 283 1060
= 132 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 271 1074
imp 988 1075
all 1076
all 1077
imp 1078 1023
imp 1079 89
imp 1080 89
imp 252 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 64 117
imp 1090 89
imp 1089 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
= 237 132
imp 1097 89
all 1098
imp 1099 89
imp 1058 89
* 132 1
= 1102 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1100 1108
imp 1109 89
imp 1096 1110
imp 1111 89
imp 1112 89
imp 1059 1113
imp 1114 89
imp 1115 89
imp 1057 1116
imp 1117 89
imp 1118 1057
all 1119
all 1120
all 1121
all 1122
+ 272 1
= 1124 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1058
= 117 0
imp 1130 1058
= 174 767
imp 1132 89
all 1133
imp 1134 89
v n10
* 5 1136
s 1137
+ 1138 1
= 1139 278
imp 1140 89
all 1141
imp 1142 89
+ 283 1137
= 132 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 271 1151
imp 1135 1152
all 1153
all 1154
* 866 5
s 1156
= 742 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 117
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1155 1171
imp 1172 89
imp 1173 89
imp 252 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
* 1 17
= 1183 132
imp 1184 89
imp 1182 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
= 237 272
imp 1191 89
all 1192
imp 1193 89
imp 1130 89
* 272 1
= 1196 17
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1194 1202
imp 1203 89
imp 1190 1204
imp 1205 89
imp 1206 89
imp 1131 1207
imp 1208 89
imp 1209 89
imp 1129 1210
imp 1211 89
imp 1089 322
imp 1212 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 639 1009
imp 1220 89
all 1221
imp 1222 89
+ 1014 132
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 1007 1232
imp 1233 89
imp 1234 89
imp 252 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1034 109
imp 1243 1244
all 1245
all 1246
all 1247
all 1248
imp 1089 1090
imp 1212 1250
all 1251
all 1252
all 1253
all 1254
all 1255
= 70 5
imp 1257 89
all 1258
imp 1259 89
= 331 5
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 335 1265
all 1266
all 1267
all 1268
imp 760 1075
all 1270
all 1271
imp 1272 854
imp 1273 89
imp 1274 89
imp 252 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
+ 767 589
= 174 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 1075
all 1289
all 1290
* 272 117
s 1292
+ 1293 1
+ 589 132
s 1295
* 1296 5
s 1297
= 1294 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 1292
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1291 1312
imp 1313 89
imp 1314 89
imp 252 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1283 1323
all 1324
all 1325
imp 865 1326
all 1327
all 1328
all 1329
imp 1135 1075
all 1331
all 1332
= 639 1157
imp 1334 89
all 1335
imp 1336 89
+ 1162 132
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 252 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1089 1260
imp 1357 1358
imp 137 1359
all 1360
all 1361
all 1362
all 1363
all 1364
* 426 1
= 1366 153
imp 1367 89
all 1368
imp 1369 89
imp 1370 1260
imp 1101 1371
all 1372
all 1373
all 1374
imp 988 1152
all 1376
all 1377
imp 1378 1023
imp 1379 89
imp 1380 89
imp 252 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 1090
all 1390
= 1196 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
= 174 800
imp 1397 89
all 1398
imp 1399 89
imp 1400 1152
all 1401
all 1402
s 596
* 1404 5
s 1405
= 742 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 117
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
imp 1403 1420
imp 1421 89
imp 1422 89
imp 252 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 574
all 1432
= 133 17
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
imp 1437 1433
imp 1439 89
imp 1438 1440
imp 1441 89
imp 1396 1442
imp 1391 1443
imp 1101 1444
imp 1194 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1250
imp 1118 1452
all 1453
all 1454
all 1455
all 1456
imp 1118 1109
all 1458
all 1459
all 1460
all 1461
imp 1089 574
all 1463
imp 1118 1464
all 1465
all 1466
all 1467
all 1468
= 118 51
imp 1470 89
all 1471
imp 1472 89
imp 1473 1056
= 0 0
imp 1475 1056
= 64 0
imp 1477 89
imp 1034 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 237 117
imp 1484 89
all 1485
imp 1486 89
imp 1475 89
imp 1264 89
imp 1488 1489
imp 1487 1490
imp 1491 89
imp 1483 1492
imp 1493 89
imp 1494 89
imp 1476 1495
imp 1496 89
imp 1497 89
imp 1474 1498
imp 1499 89
imp 1500 1056
all 1501
all 1502
all 1503
+ 589 1
= 1505 51
imp 1506 89
all 1507
imp 1508 89
imp 1509 1130
= 132 0
imp 1511 1130
v n11
* 5 1513
s 1514
+ 1515 1
= 1516 278
imp 1517 89
all 1518
imp 1519 89
+ 283 1514
= 132 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 271 1528
imp 1400 1529
all 1530
all 1531
imp 1532 1420
imp 1533 89
imp 1534 89
imp 252 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 1035 272
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 237 589
imp 1551 89
all 1552
imp 1553 89
imp 1511 89
* 589 1
= 1556 117
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1554 1562
imp 1563 89
imp 1550 1564
imp 1565 89
imp 1566 89
imp 1512 1567
imp 1568 89
imp 1569 89
imp 1510 1570
imp 1571 89
imp 1509 1056
imp 1511 1056
imp 988 1529
all 1575
all 1576
imp 1577 1023
imp 1578 89
imp 1579 89
imp 252 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 64 272
imp 1589 89
imp 1588 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 1556 5
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1555 1600
imp 1554 1601
imp 1602 89
imp 1595 1603
imp 1604 89
imp 1605 89
imp 1574 1606
imp 1607 89
imp 1608 89
imp 1573 1609
imp 1610 89
= 117 5
imp 1611 1612
imp 1572 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 17 1
imp 1611 1621
imp 1572 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
imp 1509 196
imp 1511 196
imp 760 1529
all 1632
all 1633
imp 1634 854
imp 1635 89
imp 1636 89
imp 252 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 1183 272
imp 1646 89
imp 1645 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 1556 17
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1555 1657
imp 1554 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1631 1663
imp 1664 89
imp 1665 89
imp 1630 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 1 5
imp 1671 1672
all 1673
imp 1118 1674
all 1675
all 1676
all 1677
all 1678
imp 197 113
imp 1260 1680
all 1681
all 1682
= 48 5
imp 1684 89
all 1685
imp 1686 89
imp 1687 196
all 1688
imp 361 109
imp 1260 1690
all 1691
all 1692
= 59 51
imp 1694 89
all 1695
imp 1696 89
imp 1697 957
all 1698
imp 196 1056
= 52 5
imp 1701 89
imp 1034 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 331 51
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 197 1712
imp 1487 1713
imp 1714 89
imp 1707 1715
imp 1716 89
imp 1717 89
imp 1700 1718
imp 1719 89
imp 1720 89
imp 1474 1721
imp 1722 89
imp 865 1723
imp 1487 1724
all 1725
all 1726
all 1727
= 1 17
imp 1056 1729
imp 1118 1730
all 1731
all 1732
all 1733
all 1734
= 25 51
imp 1736 89
all 1737
imp 1738 89
imp 1055 196
imp 1058 196
= 1183 117
imp 1742 89
imp 1283 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 1102 17
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1101 1753
imp 1100 1754
imp 1755 89
imp 1748 1756
imp 1757 89
imp 1758 89
imp 1741 1759
imp 1760 89
imp 1761 89
imp 1740 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 1672
all 1768
imp 1739 1769
all 1770
all 1771
* 5 51
s 1773
+ 1774 1
= 1775 278
imp 1776 89
all 1777
imp 1778 89
+ 283 1773
= 132 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 271 1787
imp 588 1788
all 1789
all 1790
* 376 5
s 1792
= 237 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 51
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
imp 1806 89
imp 1791 1807
imp 1808 89
imp 1809 89
imp 252 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
all 1818
= 117 51
imp 1820 89
hyp
imp 1128 196
imp 760 1152
all 1824
all 1825
imp 1826 854
imp 1827 89
imp 1828 89
imp 252 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 1743
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1101 1201
imp 1194 1843
imp 1844 89
imp 1842 1845
imp 1846 89
imp 1847 89
imp 1741 1848
imp 1849 89
imp 1850 89
imp 1823 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1130 196
imp 1645 1185
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1195 1657
imp 1554 1863
imp 1864 89
imp 1862 1865
imp 1866 89
imp 1867 89
imp 1857 1868
imp 1869 89
imp 1870 89
imp 1630 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 957
imp 1055 1058
imp 1056 1058
imp 1333 1171
imp 1880 89
imp 1881 89
imp 252 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 52 17
imp 1891 89
imp 1890 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1056 89
= 1102 51
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1898 1903
imp 1100 1904
imp 1905 89
imp 1897 1906
imp 1907 89
imp 1908 89
imp 1879 1909
imp 1910 89
imp 1911 89
imp 1878 1912
imp 1913 89
imp 1128 1130
imp 1058 1130
imp 1431 1091
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1101 1396
imp 1194 1922
imp 1923 89
imp 1921 1924
imp 1925 89
imp 1926 89
imp 1916 1927
imp 1928 89
imp 1929 89
imp 1915 1930
imp 1931 89
+ 596 1
= 1933 51
imp 1934 89
all 1935
imp 1936 89
imp 1937 196
v n12
* 5 1939
s 1940
+ 1941 1
= 1942 278
imp 1943 89
all 1944
imp 1945 89
+ 283 1940
= 132 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 271 1954
imp 760 1955
all 1956
all 1957
imp 1958 854
imp 1959 89
imp 1960 89
imp 252 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 1647
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 237 596
imp 1975 89
all 1976
imp 1977 89
* 596 1
= 1979 17
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1555 1984
imp 1978 1985
imp 1986 89
imp 1974 1987
imp 1988 89
imp 1989 89
imp 1631 1990
imp 1991 89
imp 1992 89
imp 1938 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 1672
all 1999
imp 1932 2000
imp 1130 1056
= 64 132
imp 2003 89
imp 1588 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1195 1600
imp 1554 2010
imp 2011 89
imp 2009 2012
imp 2013 89
imp 2014 89
imp 2002 2015
imp 2016 89
imp 2017 89
imp 1573 2018
imp 2019 89
+ 767 1
= 2021 51
imp 2022 89
all 2023
imp 2024 89
imp 2025 196
= 272 0
imp 2027 196
v n13
* 5 2029
s 2030
+ 2031 1
= 2032 278
imp 2033 89
all 2034
imp 2035 89
+ 283 2030
= 132 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 271 2044
imp 760 2045
all 2046
all 2047
imp 2048 854
imp 2049 89
imp 2050 89
imp 252 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 1183 589
imp 2060 89
imp 2059 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 237 767
imp 2067 89
all 2068
imp 2069 89
imp 2027 89
* 767 1
= 2072 17
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2070 2078
imp 2079 89
imp 2066 2080
imp 2081 89
imp 2082 89
imp 2028 2083
imp 2084 89
imp 2085 89
imp 2026 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 1672
all 2092
imp 2020 2093
all 2094
imp 1937 1056
imp 988 1955
all 2097
all 2098
imp 2099 1023
imp 2100 89
imp 2101 89
imp 252 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 1091
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
= 1979 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 1101 2120
imp 1978 2121
imp 2122 89
imp 2115 2123
imp 2124 89
imp 2125 89
imp 1059 2126
imp 2127 89
imp 2128 89
imp 2096 2129
imp 2130 89
+ 800 1
= 2132 51
imp 2133 89
all 2134
imp 2135 89
imp 2136 196
v n14
* 5 2138
s 2139
+ 2140 1
= 2141 278
imp 2142 89
all 2143
imp 2144 89
+ 283 2139
= 132 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 271 2153
imp 760 2154
all 2155
all 2156
imp 2157 854
imp 2158 89
imp 2159 89
imp 252 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1647
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
= 237 800
imp 2174 89
all 2175
imp 2176 89
* 800 1
= 2178 17
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 1555 2183
imp 2177 2184
imp 2185 89
imp 2173 2186
imp 2187 89
imp 2188 89
imp 1631 2189
imp 2190 89
imp 2191 89
imp 2137 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 1672
all 2198
imp 2131 2199
all 2200
all 2201
spec 1678 117 1822
spec 2202 5 2203
spec 2095 17 2204
spec 2001 51 2205
imp 196 1130
imp 1431 1702
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
= 1196 51
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 197 2217
imp 1194 2218
imp 2219 89
imp 2212 2220
imp 2221 89
imp 2222 89
imp 2207 2223
imp 2224 89
imp 2225 89
imp 1915 2226
imp 2227 89
imp 1890 2228
imp 1194 2229
imp 1588 1702
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
= 1556 51
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 197 2240
imp 1554 2241
imp 2242 89
imp 2235 2243
imp 2244 89
imp 2245 89
imp 1700 2246
imp 2247 89
imp 2248 89
imp 1573 2249
imp 2250 89
imp 1837 2251
imp 1554 2252
all 2253
spec 1727 117 1822
spec 2254 17 2255
spec 2230 5 2256
= 51 117
imp 2258 89
= 51 1
imp 2260 89
= 237 5
imp 2262 89
all 2263
imp 2264 89
imp 2261 2265
imp 322 2266
spec 215 51 1822
spec 2267 117 2268
= 0 117
imp 2270 89
= 2 132
imp 2272 89
all 2273
imp 2274 89
= 0 1
imp 2276 89
imp 2277 322
imp 102 2278
spec 215 0 1822
spec 2279 117 2280
spec 102 117 1822
mp 2275 2281 2282
refl 0
law 2284
subst 196 0 117 1822 2285
mp 1130 1822 2286
intro 2287
mp 2271 2283 2288
mp 437 2269 2289
refl 51
law 2291
subst 957 51 117 1822 2292
mp 1820 1822 2293
intro 2294
mp 2259 2290 2295
mp 1100 2257 2296
mp 1243 2297 1822
mp 1914 2206 2298
spec 1877 1 2299
mp 1856 2300 1822
mp 957 1822 2301
intro 2302
= 237 1009
imp 2304 89
all 2305
imp 2306 89
+ 1014 51
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2315 89
imp 1007 2316
imp 2317 89
imp 2318 89
imp 252 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
+ 640 1
= 2328 1157
imp 2329 89
all 2330
imp 2331 89
+ 1162 272
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 2340 89
imp 1333 2341
imp 2342 89
imp 2343 89
imp 252 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 1890 1621
imp 2352 2353
= 639 1406
imp 2355 89
all 2356
imp 2357 89
+ 1411 132
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 89
imp 1403 2367
imp 2368 89
imp 2369 89
imp 252 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1431 109
imp 2378 2379
all 2380
imp 1577 1232
imp 2382 89
imp 2383 89
imp 252 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 1588 109
imp 2392 2393
all 2394
all 2395
spec 1248 117 1822
spec 2396 17 2397
spec 2381 5 2398
spec 2354 51 2399
mp 1243 2400 1822
imp 1135 292
all 2402
all 2403
= 237 1157
imp 2405 89
all 2406
imp 2407 89
+ 1162 51
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
imp 2416 89
imp 2404 2417
imp 2418 89
imp 2419 89
imp 252 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
= 1 132
refl 117
law 2430
subst 2429 117 51 1822 2431
spec 1818 17 1822
subst 2428 51 117 2432 2433
mp 2327 2401 2434
imp 1876 1729
imp 1969 1743
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 1101 1984
imp 1978 2442
imp 2443 89
imp 2441 2444
imp 2445 89
imp 2446 89
imp 1741 2447
imp 2448 89
imp 2449 89
imp 1938 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 1672
all 2456
imp 1128 2457
spec 1771 117 1822
spec 2458 5 2459
= 132 1
= 1124 5
imp 2462 89
all 2463
imp 2464 89
imp 2461 2465
spec 115 117 1822
spec 2466 51 2467
mp 1820 2468 1822
mp 1055 2460 2469
spec 2436 1 2470
mp 1856 2471 1822
subst 109 5 51 2435 2472
mp 957 1822 2473
intro 2474
mp 1821 2303 2475
intro 2476
dne 2477
intro 2478
intro 2479
gen 2480
gen 2481
intro 2482
gen 2483
gen 2484
intro 2485
= 174 640
imp 2487 89
all 2488
imp 2489 89
imp 2490 1788
all 2491
all 2492
s 376
* 2494 5
s 2495
= 237 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 51
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2493 2510
imp 2511 89
imp 2512 89
imp 252 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1818 2521
all 2522
imp 256 1788
all 2524
all 2525
imp 2526 296
imp 2527 89
imp 2528 89
imp 252 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
ind 1818
spec 307 51 1822
mp 2537 2538 2539
imp 870 1788
all 2541
all 2542
imp 2543 973
imp 2544 89
imp 2545 89
imp 252 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
* 51 51
spec 56 51 1822
imp 760 1788
all 2557
all 2558
imp 2559 854
imp 2560 89
imp 2561 89
imp 252 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
* 117 51
s 2571
+ 2572 1
= 2573 879
imp 2574 89
all 2575
imp 2576 89
+ 884 2571
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2543 2586
imp 2587 89
imp 2588 89
imp 252 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2570 2597
all 2598
spec 907 51 1822
spec 2599 1 2600
spec 2598 51 2601
mp 1818 2602 1822
subst 2554 2555 51 2556 2603
intro 2604
gen 2605
mp 2523 2540 2606
mp 1819 2486 2607
intro 2608
= 5 17
imp 1128 1056
imp 1389 2004
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 1195 1396
imp 1194 2617
imp 2618 89
imp 2616 2619
imp 2620 89
imp 2621 89
imp 2002 2622
imp 2623 89
imp 2624 89
imp 2611 2625
imp 2626 89
= 1 117
imp 1056 2628
imp 2627 2629
imp 1056 2429
imp 1611 2631
all 2632
imp 2131 1730
all 2634
all 2635
spec 1734 117 1822
spec 2636 17 2637
spec 2633 1 2638
spec 2630 5 2639
mp 1764 2640 1822
imp 2627 2611
imp 1611 1573
all 2643
imp 2131 2096
all 2645
all 2646
spec 1122 117 1822
spec 2647 17 2648
spec 2644 1 2649
spec 2642 5 2650
mp 1764 2651 1822
mp 1055 2652 1822
mp 196 2641 2653
mp 2610 1822 2654
intro 2655
gen 2656
mp 1766 1822 2657
intro 2658
dne 2659
intro 2660
gen 2661
intro 2662
gen 2663
gen 2664
mp 1772 2609 2665
intro 2666
imp 760 1004
all 2668
all 2669
= 237 743
imp 2671 89
all 2672
imp 2673 89
+ 748 51
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2670 2683
imp 2684 89
imp 2685 89
imp 252 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 1543 1647
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 1660
imp 2700 89
imp 2701 89
imp 1512 2702
imp 2703 89
imp 2704 89
imp 1510 2705
imp 2706 89
imp 1182 2003
imp 2707 2708
all 2709
imp 1937 1058
imp 2027 1058
imp 1135 1955
all 2713
all 2714
imp 2715 1171
imp 2716 89
imp 2717 89
imp 252 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 2061
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2071 1984
imp 1978 2732
imp 2733 89
imp 2731 2734
imp 2735 89
imp 2736 89
imp 2712 2737
imp 2738 89
imp 2739 89
imp 2711 2740
imp 2741 89
imp 1588 1589
imp 2742 2743
all 2744
all 2745
imp 2025 1058
imp 1135 2045
all 2748
all 2749
imp 2750 1171
imp 2751 89
imp 2752 89
imp 252 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 1185
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 1195 2077
imp 2070 2767
imp 2768 89
imp 2766 2769
imp 2770 89
imp 2771 89
imp 1131 2772
imp 2773 89
imp 2774 89
imp 2747 2775
imp 2776 89
imp 2110 1090
imp 2777 2778
all 2779
all 2780
all 2781
spec 1255 117 1822
spec 2782 17 2783
spec 2746 5 2784
spec 2710 1 2785
spec 1251 51 2786
mp 1118 2787 1822
imp 588 1075
all 2789
all 2790
imp 2791 1807
imp 2792 89
imp 2793 89
imp 252 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
refl 5
law 2803
subst 1729 5 0 1822 2804
spec 307 117 1822
subst 2802 0 5 2805 2806
mp 2694 2788 2807
= 1 238
spec 56 1 1822
refl 55
law 2811
subst 2809 55 1 2810 2812
subst 109 55 17 2808 2813
intro 2814
intro 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 1735 2667 2820
intro 2821
= 237 51
imp 2823 89
all 2824
imp 2825 89
spec 186 51 1822
imp 712 2265
imp 1100 2828
= 237 17
imp 2830 89
all 2831
imp 2832 89
imp 113 2265
imp 2833 2834
all 2835
spec 130 236 1822
spec 2836 17 2837
spec 2829 51 2838
mp 1487 2839 1822
mp 1473 2840 1822
mp 2826 2827 2841
intro 2842
dne 2843
intro 2844
mp 1474 1822 2845
imp 322 2277
spec 194 0 1822
spec 2847 1 2848
imp 1034 322
imp 1283 322
all 2851
spec 1050 17 1822
= 309 236
imp 2854 89
all 2855
imp 2856 89
imp 2265 322
imp 2857 2858
imp 113 322
imp 318 2860
all 2861
spec 130 51 1822
spec 2862 236 2863
spec 2859 17 2864
spec 107 51 1822
mp 2857 2865 2866
mp 1487 2867 1822
mp 570 2853 2868
spec 2852 5 2869
spec 2850 1 2870
mp 865 2871 1822
mp 322 2849 2872
refl 1
law 2874
subst 1672 1 0 1822 2875
mp 2276 2873 2876
intro 2877
mp 196 2878 1822
intro 2879
dne 2880
intro 2881
mp 1700 1822 2882
imp 53 89
imp 865 2884
imp 2885 89
spec 1705 1 1822
mp 865 1822 1822
spec 53 1 1822
mp 53 2888 2889
intro 2890
mp 2886 2887 2891
intro 2892
mp 1707 1822 2893
= 17 51
= 51 17
imp 2265 2261
spec 194 51 1822
spec 2897 17 2898
mp 1487 2899 1822
refl 17
law 2901
subst 2628 17 51 1822 2902
mp 2896 2900 2903
intro 2904
spec 1698 17 1822
mp 1711 2906 1822
mp 2895 2905 2907
intro 2908
intro 2909
intro 2910
mp 1714 2894 2911
intro 2912
mp 1717 2883 2913
intro 2914
mp 1720 2846 2915
intro 2916
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
mp 1728 2822 2922
intro 2923
spec 1692 1 1822
spec 1691 51 2925
mp 1697 2926 1822
spec 92 1 1822
mp 92 2927 2928
intro 2929
gen 2930
mp 1699 2924 2931
intro 2932
imp 357 1621
imp 126 2934
spec 219 5 1822
spec 2935 1 2936
imp 197 126
imp 1264 2938
spec 1682 5 1822
spec 2939 1 2940
mp 1260 2941 1822
mp 197 2942 1822
mp 113 2937 2943
spec 1682 1 1822
spec 1681 5 2945
mp 361 2946 1822
mp 1898 2947 1822
mp 209 2944 2948
mp 109 1822 2949
intro 2950
subst 109 0 5 2805 1822
intro 2952
= 48 17
imp 2954 89
all 2955
imp 2956 89
spec 1688 5 1822
subst 493 1 0 1822 1822
mp 2957 2958 2959
mp 1056 2953 2960
subst 1672 1 5 2961 2875
mp 109 1822 2962
intro 2963
mp 197 2951 2964
intro 2965
dne 2966
mp 109 1822 2967
intro 2968
subst 1621 0 1 2876 1822
intro 2970
spec 1688 1 1822
subst 361 5 0 1822 1822
mp 1687 2972 2973
mp 196 2971 2974
mp 109 1822 2975
intro 2976
mp 1898 2969 2977
intro 2978
dne 2979
intro 2980
intro 2981
gen 2982
gen 2983
mp 1693 2933 2984
intro 2985
spec 49 1 1822
* 0 5
= 1 2988
refl 48
law 2990
subst 2989 48 5 1822 2991
subst 1621 48 0 2987 2992
mp 1056 1822 2993
intro 2994
gen 2995
mp 1686 1822 2996
intro 2997
dne 2998
intro 2999
gen 3000
mp 1689 2986 3001
intro 3002
+ 153 1
= 3004 17
imp 3005 89
all 3006
imp 3007 89
= 118 153
imp 3009 89
all 3010
imp 3011 89
= 133 151
imp 3013 89
all 3014
imp 3015 89
= 152 5
imp 3017 89
all 3018
imp 3019 89
imp 3020 712
imp 3016 3021
= 1124 17
imp 3023 89
all 3024
imp 3025 89
imp 113 2465
imp 3026 3027
all 3028
spec 130 17 1822
spec 3029 70 3030
spec 3022 5 3031
* 132 5
= 133 3033
imp 3034 89
all 3035
imp 3036 89
imp 322 3037
spec 352 17 1822
spec 3038 1 3039
spec 2279 1 2280
spec 102 1 1822
mp 102 3041 3042
subst 196 0 1 1822 2285
mp 196 1822 3044
intro 3045
mp 2277 3043 3046
mp 322 3040 3047
mp 3012 3032 3048
= 153 1
imp 3050 3020
spec 115 70 1822
spec 3051 5 3052
mp 1257 3053 1822
mp 3008 3049 3054
intro 3055
* 17 0
mul0 17
law 3058
= 153 331
refl 70
law 3061
subst 3060 1 0 1822 3062
subst 3050 3057 0 3059 3063
= 1 153
subst 3065 70 5 1822 3062
subst 1621 70 0 3064 3066
mp 1056 1822 3067
intro 3068
mp 197 3056 3069
mp 122 1822 3070
intro 3071
gen 3072
mp 1259 1822 3073
intro 3074
dne 3075
intro 3076
intro 3077
gen 3078
gen 3079
mp 1683 3003 3080
intro 3081
imp 2027 1056
= 1035 589
imp 3084 89
imp 2110 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
= 1979 117
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 2071 3095
imp 1978 3096
imp 3097 89
imp 3090 3098
imp 3099 89
imp 3100 89
imp 3083 3101
imp 3102 89
imp 3103 89
imp 2096 3104
imp 3105 89
imp 1937 1511
imp 2027 1511
= 174 1136
imp 3109 89
all 3110
imp 3111 89
imp 3112 1955
all 3113
all 3114
s 767
* 3116 5
s 3117
= 742 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 117
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3115 3132
imp 3133 89
imp 3134 89
imp 252 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
= 64 589
imp 3144 89
imp 3143 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 2071 2120
imp 1978 3151
imp 3152 89
imp 3150 3153
imp 3154 89
imp 3155 89
imp 3108 3156
imp 3157 89
imp 3158 89
imp 3107 3159
imp 3160 89
imp 3161 1621
imp 3106 3162
= 589 0
imp 3164 1058
* 1 132
= 3166 596
imp 3167 89
imp 2761 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3164 89
= 2072 132
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3174 3179
imp 2070 3180
imp 3181 89
imp 3173 3182
imp 3183 89
imp 3184 89
imp 3165 3185
imp 3186 89
imp 3187 89
imp 2747 3188
imp 3189 89
imp 2025 1056
imp 3164 1056
imp 988 2045
all 3193
all 3194
imp 3195 1023
imp 3196 89
imp 3197 89
imp 252 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 64 596
imp 3207 89
imp 3206 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 2072 5
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3174 3218
imp 2070 3219
imp 3220 89
imp 3213 3221
imp 3222 89
imp 3223 89
imp 3192 3224
imp 3225 89
imp 3226 89
imp 3191 3227
imp 3228 89
= 117 1
imp 3229 3230
imp 3190 3231
all 3232
imp 2136 1130
= 596 0
imp 3235 1130
imp 1400 2154
all 3237
all 3238
imp 3239 1420
imp 3240 89
imp 3241 89
imp 252 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
= 1035 767
imp 3251 89
imp 3250 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3235 89
= 2178 117
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3258 3263
imp 2177 3264
imp 3265 89
imp 3257 3266
imp 3267 89
imp 3268 89
imp 3236 3269
imp 3270 89
imp 3271 89
imp 3234 3272
imp 3273 89
imp 2136 1056
imp 3235 1056
imp 988 2154
all 3277
all 3278
imp 3279 1023
imp 3280 89
imp 3281 89
imp 252 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
= 64 767
imp 3291 89
imp 3290 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
= 2178 5
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3258 3302
imp 2177 3303
imp 3304 89
imp 3297 3305
imp 3306 89
imp 3307 89
imp 3276 3308
imp 3309 89
imp 3310 89
imp 3275 3311
imp 3312 89
imp 3313 1621
imp 3274 3314
all 3315
all 3316
+ 1136 1
= 3318 51
imp 3319 89
all 3320
imp 3321 89
imp 3322 1130
= 767 0
imp 3324 1130
v n15
* 5 3326
s 3327
+ 3328 1
= 3329 278
imp 3330 89
all 3331
imp 3332 89
+ 283 3327
= 132 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 271 3341
imp 1400 3342
all 3343
all 3344
imp 3345 1420
imp 3346 89
imp 3347 89
imp 252 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 1035 800
imp 3357 89
imp 3356 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
= 237 1136
imp 3364 89
all 3365
imp 3366 89
imp 3324 89
* 1136 1
= 3369 117
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3367 3375
imp 3376 89
imp 3363 3377
imp 3378 89
imp 3379 89
imp 3325 3380
imp 3381 89
imp 3382 89
imp 3323 3383
imp 3384 89
imp 3322 1056
imp 3324 1056
imp 988 3342
all 3388
all 3389
imp 3390 1023
imp 3391 89
imp 3392 89
imp 252 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 64 800
imp 3402 89
imp 3401 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
= 3369 5
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3368 3413
imp 3367 3414
imp 3415 89
imp 3408 3416
imp 3417 89
imp 3418 89
imp 3387 3419
imp 3420 89
imp 3421 89
imp 3386 3422
imp 3423 89
imp 3424 1621
imp 3385 3425
all 3426
all 3427
all 3428
+ 1513 1
= 3430 51
imp 3431 89
all 3432
imp 3433 89
imp 3434 1130
v n16
* 5 3436
s 3437
+ 3438 1
= 3439 278
imp 3440 89
all 3441
imp 3442 89
+ 283 3437
= 132 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3443 3449
imp 3450 89
imp 271 3451
imp 1400 3452
all 3453
all 3454
imp 3455 1420
imp 3456 89
imp 3457 89
imp 252 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 1545
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
= 237 1513
imp 3472 89
all 3473
imp 3474 89
* 1513 1
= 3476 117
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 1555 3481
imp 3475 3482
imp 3483 89
imp 3471 3484
imp 3485 89
imp 3486 89
imp 1512 3487
imp 3488 89
imp 3489 89
imp 3435 3490
imp 3491 89
imp 3434 1056
imp 988 3452
all 3494
all 3495
imp 3496 1023
imp 3497 89
imp 3498 89
imp 252 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 1590
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
= 3476 5
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 1555 3517
imp 3475 3518
imp 3519 89
imp 3512 3520
imp 3521 89
imp 3522 89
imp 1574 3523
imp 3524 89
imp 3525 89
imp 3493 3526
imp 3527 89
imp 3528 1621
imp 3492 3529
all 3530
all 3531
all 3532
all 3533
spec 1628 272 1822
spec 3534 132 3535
spec 3429 1 3536
spec 3317 5 3537
spec 3233 117 3538
spec 3163 17 3539
mp 1668 3540 1822
mp 1572 3541 1822
mp 2610 1822 3542
intro 3543
gen 3544
mp 1670 1822 3545
intro 3546
dne 3547
intro 3548
gen 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 1679 3082 3555
intro 3556
imp 1543 89
all 3558
imp 1969 89
all 3560
imp 3561 89
spec 912 272 1822
spec 3562 117 3563
spec 203 1 1822
= 3166 589
imp 3566 89
imp 3143 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 1979 132
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 2071 3577
imp 1978 3578
imp 3579 89
imp 3572 3580
imp 3581 89
imp 3582 89
imp 3108 3583
imp 3584 89
imp 3585 89
imp 3107 3586
imp 3587 89
imp 2025 2027
imp 3164 2027
= 174 1513
imp 3591 89
all 3592
imp 3593 89
imp 3594 2045
all 3595
all 3596
s 800
* 3598 5
s 3599
= 742 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 117
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3597 3614
imp 3615 89
imp 3616 89
imp 252 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
* 1 272
= 3626 596
imp 3627 89
imp 3625 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
= 2072 272
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3174 3638
imp 2070 3639
imp 3640 89
imp 3633 3641
imp 3642 89
imp 3643 89
imp 3590 3644
imp 3645 89
imp 3646 89
imp 3589 3647
imp 3648 89
imp 3143 322
imp 3649 3650
imp 2136 3164
imp 3235 3164
= 174 1939
imp 3654 89
all 3655
imp 3656 89
imp 3657 2154
all 3658
all 3659
s 1136
* 3661 5
s 3662
= 742 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 117
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3660 3677
imp 3678 89
imp 3679 89
imp 252 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
= 1183 767
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3258 2183
imp 2177 3696
imp 3697 89
imp 3695 3698
imp 3699 89
imp 3700 89
imp 3653 3701
imp 3702 89
imp 3703 89
imp 3652 3704
imp 3705 89
imp 3625 322
imp 3706 3707
all 3708
imp 3322 1058
imp 3324 1058
imp 1135 3342
all 3712
all 3713
imp 3714 1171
imp 3715 89
imp 3716 89
imp 252 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
= 1183 800
imp 3726 89
imp 3725 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
= 3369 17
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3368 3737
imp 3367 3738
imp 3739 89
imp 3732 3740
imp 3741 89
imp 3742 89
imp 3711 3743
imp 3744 89
imp 3745 89
imp 3710 3746
imp 3747 89
imp 3290 322
imp 3748 3749
all 3750
all 3751
imp 3434 1058
imp 1135 3452
all 3754
all 3755
imp 3756 1171
imp 3757 89
imp 3758 89
imp 252 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 1185
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
= 3476 17
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 1195 3777
imp 3475 3778
imp 3779 89
imp 3772 3780
imp 3781 89
imp 3782 89
imp 1131 3783
imp 3784 89
imp 3785 89
imp 3753 3786
imp 3787 89
imp 3401 322
imp 3788 3789
all 3790
all 3791
all 3792
spec 1218 589 1822
spec 3793 272 3794
spec 3752 132 3795
spec 3709 117 3796
spec 3651 1 3797
mp 3588 3798 1822
mp 1543 3799 1822
mp 322 2849 3800
mp 2276 3801 2876
intro 3802
mp 197 3565 3803
= 132 17
* 132 198
= 3806 225
* 272 198
* 117 198
= 3808 3809
= 272 117
imp 3810 3811
* 589 198
= 3813 226
= 589 5
imp 3814 3815
all 3816
spec 234 132 1822
spec 3817 17 3818
spec 3812 1 3819
= 1196 331
* 272 17
= 3822 1
* 5 132
* 17 272
= 3825 1
= 596 1
* 5 17
= 1 426
= 331 1035
spec 66 17 1822
spec 3830 5 3831
refl 69
law 3833
subst 3829 69 3828 3832 3834
* 17 117
= 1 3836
imp 2715 1346
imp 3838 89
imp 3839 89
imp 252 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 2025 1130
imp 3164 1130
imp 1400 2045
all 3851
all 3852
imp 3853 1420
imp 3854 89
imp 3855 89
imp 252 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
= 1035 596
imp 3865 89
imp 3864 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 2072 117
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3174 3876
imp 2070 3877
imp 3878 89
imp 3871 3879
imp 3880 89
imp 3881 89
imp 3850 3882
imp 3883 89
imp 3884 89
imp 3849 3885
imp 3886 89
imp 2136 1511
imp 3235 1511
imp 3112 2154
all 3890
all 3891
imp 3892 3132
imp 3893 89
imp 3894 89
imp 252 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 3166 767
imp 3904 89
imp 3903 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
= 2178 132
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3258 3915
imp 2177 3916
imp 3917 89
imp 3910 3918
imp 3919 89
imp 3920 89
imp 3889 3921
imp 3922 89
imp 3923 89
imp 3888 3924
imp 3925 89
imp 3864 3865
imp 3926 3927
imp 3322 2027
imp 3324 2027
imp 3594 3342
all 3931
all 3932
imp 3933 3614
imp 3934 89
imp 3935 89
imp 252 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 3727
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 3740
imp 3950 89
imp 3951 89
imp 3930 3952
imp 3953 89
imp 3954 89
imp 3929 3955
imp 3956 89
imp 3903 3291
imp 3957 3958
all 3959
= 800 0
imp 3961 1058
= 1183 1136
imp 3963 89
imp 3767 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3961 89
imp 3970 3777
imp 3475 3971
imp 3972 89
imp 3969 3973
imp 3974 89
imp 3975 89
imp 3962 3976
imp 3977 89
imp 3978 89
imp 3753 3979
imp 3980 89
imp 3401 3402
imp 3981 3982
all 3983
all 3984
+ 1939 1
= 3986 51
imp 3987 89
all 3988
imp 3989 89
imp 3990 1058
v n17
* 5 3992
s 3993
+ 3994 1
= 3995 278
imp 3996 89
all 3997
imp 3998 89
+ 283 3993
= 132 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 271 4007
imp 1135 4008
all 4009
all 4010
imp 4011 1171
imp 4012 89
imp 4013 89
imp 252 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 1185
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
= 237 1939
imp 4028 89
all 4029
imp 4030 89
* 1939 1
= 4032 17
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 1195 4037
imp 4031 4038
imp 4039 89
imp 4027 4040
imp 4041 89
imp 4042 89
imp 1131 4043
imp 4044 89
imp 4045 89
imp 3991 4046
imp 4047 89
imp 3507 1090
imp 4048 4049
all 4050
all 4051
all 4052
spec 1255 596 1822
spec 4053 589 4054
spec 3985 117 4055
spec 3960 17 4056
spec 3928 5 4057
mp 3887 4058 1822
imp 588 2045
all 4060
all 4061
= 2328 1793
imp 4063 89
all 4064
imp 4065 89
+ 1798 272
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 4062 4075
imp 4076 89
imp 4077 89
imp 252 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
* 1 589
= 4087 767
imp 4088 89
imp 3688 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
= 2178 589
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 3258 4099
imp 2177 4100
imp 4101 89
imp 4094 4102
imp 4103 89
imp 4104 89
imp 3653 4105
imp 4106 89
imp 4107 89
imp 3652 4108
imp 4109 89
imp 3903 3292
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 3305
imp 4116 89
imp 4117 89
imp 3889 4118
imp 4119 89
imp 4120 89
imp 3888 4121
imp 4122 89
= 589 132
imp 4123 4124
imp 4110 4125
imp 3322 3235
imp 3324 3235
= 174 2029
imp 4129 89
all 4130
imp 4131 89
imp 4132 3342
all 4133
all 4134
s 1513
* 4136 5
s 4137
= 742 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 117
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
imp 4151 89
imp 4135 4152
imp 4153 89
imp 4154 89
imp 252 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
* 1 596
= 4164 800
imp 4165 89
imp 4163 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
= 3369 596
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 3368 4176
imp 3367 4177
imp 4178 89
imp 4171 4179
imp 4180 89
imp 4181 89
imp 4128 4182
imp 4183 89
imp 4184 89
imp 4127 4185
imp 4186 89
= 596 5
imp 3424 4188
imp 4187 4189
all 4190
imp 3434 3324
imp 3961 3324
= 174 2138
imp 4194 89
all 4195
imp 4196 89
imp 4197 3452
all 4198
all 4199
s 1939
* 4201 5
s 4202
= 742 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 117
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4216 89
imp 4200 4217
imp 4218 89
imp 4219 89
imp 252 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 1035 1136
imp 4229 89
imp 4228 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 3970 3481
imp 3475 4236
imp 4237 89
imp 4235 4238
imp 4239 89
imp 4240 89
imp 4193 4241
imp 4242 89
imp 4243 89
imp 4192 4244
imp 4245 89
imp 3961 1056
= 64 1136
imp 4248 89
imp 3507 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 3970 3517
imp 3475 4255
imp 4256 89
imp 4254 4257
imp 4258 89
imp 4259 89
imp 4247 4260
imp 4261 89
imp 4262 89
imp 3493 4263
imp 4264 89
= 767 5
imp 4265 4266
imp 4246 4267
all 4268
all 4269
imp 3990 1130
= 1136 0
imp 4272 1130
imp 1400 4008
all 4274
all 4275
imp 4276 1420
imp 4277 89
imp 4278 89
imp 252 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
= 1035 1513
imp 4288 89
imp 4287 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4272 89
= 4032 117
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4295 4300
imp 4031 4301
imp 4302 89
imp 4294 4303
imp 4304 89
imp 4305 89
imp 4273 4306
imp 4307 89
imp 4308 89
imp 4271 4309
imp 4310 89
imp 3990 1056
imp 4272 1056
imp 988 4008
all 4314
all 4315
imp 4316 1023
imp 4317 89
imp 4318 89
imp 252 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 64 1513
imp 4328 89
imp 4327 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
= 4032 5
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4295 4339
imp 4031 4340
imp 4341 89
imp 4334 4342
imp 4343 89
imp 4344 89
imp 4313 4345
imp 4346 89
imp 4347 89
imp 4312 4348
imp 4349 89
imp 4350 1612
imp 4311 4351
all 4352
all 4353
all 4354
+ 2029 1
= 4356 51
imp 4357 89
all 4358
imp 4359 89
imp 4360 1130
v n18
* 5 4362
s 4363
+ 4364 1
= 4365 278
imp 4366 89
all 4367
imp 4368 89
+ 283 4363
= 132 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4369 4375
imp 4376 89
imp 271 4377
imp 1400 4378
all 4379
all 4380
imp 4381 1420
imp 4382 89
imp 4383 89
imp 252 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 1545
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
= 237 2029
imp 4398 89
all 4399
imp 4400 89
* 2029 1
= 4402 117
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 1555 4407
imp 4401 4408
imp 4409 89
imp 4397 4410
imp 4411 89
imp 4412 89
imp 1512 4413
imp 4414 89
imp 4415 89
imp 4361 4416
imp 4417 89
imp 4360 1056
imp 988 4378
all 4420
all 4421
imp 4422 1023
imp 4423 89
imp 4424 89
imp 252 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 1590
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
= 4402 5
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 1555 4443
imp 4401 4444
imp 4445 89
imp 4438 4446
imp 4447 89
imp 4448 89
imp 1574 4449
imp 4450 89
imp 4451 89
imp 4419 4452
imp 4453 89
imp 4454 1612
imp 4418 4455
all 4456
all 4457
all 4458
all 4459
spec 1619 596 1822
spec 4460 589 4461
spec 4355 272 4462
spec 4270 132 4463
spec 4191 117 4464
spec 4126 17 4465
mp 3649 4466 1822
mp 3887 4467 1822
subst 4086 272 117 4468 1822
mp 3848 4059 4469
refl 3828
law 4471
subst 3837 3828 589 4470 4472
subst 3827 3828 69 3835 4473
= 639 3118
imp 4475 89
all 4476
imp 4477 89
+ 3123 132
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 3115 4487
imp 4488 89
imp 4489 89
imp 252 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 3625 3627
imp 4110 4499
imp 4163 3727
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 3740
imp 4506 89
imp 4507 89
imp 4128 4508
imp 4509 89
imp 4510 89
imp 4127 4511
imp 4512 89
imp 3688 3291
imp 4513 4514
all 4515
spec 3985 272 4055
spec 4516 132 4517
spec 4500 5 4518
mp 3649 4519 1822
mp 4498 4520 1822
subst 3826 589 69 4474 4521
= 1196 3626
spec 66 132 1822
spec 4523 5 4524
subst 3823 3824 69 4522 4525
subst 3821 5 198 1822 4526
mp 3807 3820 4527
mp 3805 1822 4528
intro 4529
gen 4530
mp 201 3804 4531
intro 4532
dne 4533
mp 1612 1822 4534
intro 4535
gen 4536
mp 3559 3564 4537
intro 4538
dne 4539
intro 4540
intro 4541
gen 4542
gen 4543
gen 4544
gen 4545
gen 4546
gen 4547
mp 1629 3557 4548
intro 4549
imp 1509 89
= 25 132
imp 4552 89
all 4553
imp 4554 89
= 8 272
imp 4556 89
all 4557
imp 4558 89
imp 4559 2461
imp 2465 4560
spec 219 117 1822
spec 4561 5 4562
= 59 589
imp 4564 89
all 4565
imp 4566 89
imp 1543 4567
all 4568
imp 4569 1437
imp 1437 4569
imp 4571 89
imp 4570 4572
all 2743
imp 2726 3144
all 4575
= 59 596
imp 4577 89
all 4578
imp 4579 89
imp 3143 4580
all 4581
= 1124 117
imp 4583 89
all 4584
imp 4585 89
imp 4582 4586
imp 4586 4582
imp 4588 89
imp 4587 4589
imp 4590 89
imp 2120 4591
imp 4576 4592
imp 2071 4593
imp 1978 4594
imp 3206 3207
all 4596
= 59 767
imp 4598 89
all 4599
imp 4600 89
imp 3625 4601
all 4602
= 1505 17
imp 4604 89
all 4605
imp 4606 89
imp 4603 4607
imp 4607 4603
imp 4609 89
imp 4608 4610
imp 4611 89
imp 3218 4612
imp 4597 4613
imp 3174 4614
imp 2070 4615
all 4616
imp 3290 1090
all 4618
imp 3688 574
all 4620
= 1933 17
imp 4622 89
all 4623
imp 4624 89
imp 4621 4625
imp 4625 4621
imp 4627 89
imp 4626 4628
imp 4629 89
imp 3302 4630
imp 4619 4631
imp 1101 4632
imp 2177 4633
all 4634
all 4635
imp 3401 1090
all 4637
imp 3356 574
all 4639
imp 4640 1437
imp 1437 4640
imp 4642 89
imp 4641 4643
imp 4644 89
imp 3413 4645
imp 4638 4646
imp 1101 4647
imp 3367 4648
all 4649
all 4650
all 4651
spec 1450 272 1822
spec 4652 117 4653
spec 4636 132 4654
spec 4617 5 4655
spec 4595 1 4656
= 1933 5
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
= 7 596
imp 4663 89
all 4664
imp 4665 89
imp 4662 4666
spec 636 272 1822
spec 4667 51 4668
mp 4551 4669 1822
mp 1554 4657 4670
mp 1555 4671 1822
imp 2726 3145
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 3153
imp 4678 89
imp 4679 89
imp 2712 4680
imp 4681 89
imp 4682 89
imp 2711 4683
imp 4684 89
imp 4685 4576
imp 3229 4597
all 4687
imp 3290 1091
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 1101 3302
imp 2177 4694
imp 4695 89
imp 4693 4696
imp 4697 89
imp 4698 89
imp 1059 4699
imp 4700 89
imp 4701 89
imp 3275 4702
imp 4703 89
imp 4704 4619
all 4705
all 4706
spec 1456 272 1822
spec 4707 132 4708
spec 4688 5 4709
spec 4686 1 4710
mp 1611 4711 1822
mp 4574 4672 4712
imp 4685 3152
imp 3229 3220
all 4715
imp 4704 4695
all 4717
all 4718
spec 1461 272 1822
spec 4719 132 4720
spec 4716 5 4721
spec 4714 1 4722
mp 1611 4723 1822
mp 1554 4724 4670
mp 1555 4725 1822
mp 1600 4713 4726
mp 4570 1822 1822
intro 4728
intro 4729
mp 4573 4727 4730
intro 4731
dne 4732
imp 3161 4582
imp 3206 4601
all 4735
imp 3229 4736
all 4737
imp 3290 574
all 4739
imp 4704 4740
all 4741
all 4742
spec 1468 272 1822
spec 4743 132 4744
spec 4738 117 4745
spec 4734 17 4746
mp 1572 4747 1822
mp 4569 4733 4748
mp 1437 4563 4749
imp 1588 4567
all 4751
imp 4752 4555
imp 4555 4752
imp 4754 89
imp 4753 4755
imp 1543 1544
all 4757
imp 3143 3144
all 4759
imp 2726 4580
all 4761
= 118 272
imp 4763 89
all 4764
imp 4765 89
imp 4762 4766
imp 4766 4762
imp 4768 89
imp 4767 4769
imp 4770 89
imp 2120 4771
imp 4760 4772
imp 2071 4773
imp 1978 4774
imp 3864 4601
all 4776
imp 4777 1437
imp 1437 4777
imp 4779 89
imp 4778 4780
imp 4781 89
imp 3218 4782
imp 4597 4783
imp 3174 4784
imp 2070 4785
all 4786
imp 3903 574
all 4788
imp 4789 3026
imp 3026 4789
imp 4791 89
imp 4790 4792
imp 4793 89
imp 3302 4794
imp 4619 4795
imp 1101 4796
imp 2177 4797
all 4798
all 4799
spec 4652 5 4653
spec 4800 132 4801
spec 4787 117 4802
spec 4775 17 4803
mp 1554 4804 4670
mp 1555 4805 1822
imp 3161 4760
spec 4688 117 4709
spec 4807 17 4808
mp 1572 4809 1822
mp 4758 4806 4810
imp 3161 3152
spec 4716 117 4721
spec 4812 17 4813
mp 1572 4814 1822
mp 1554 4815 4670
mp 1555 4816 1822
mp 1561 4811 4817
mp 4753 1822 1822
intro 4819
intro 4820
mp 4756 4818 4821
intro 4822
dne 4823
imp 4685 4762
spec 4738 5 4745
spec 4825 1 4826
mp 1611 4827 1822
mp 4752 4824 4828
mp 4555 4750 4829
mp 1612 1822 4830
intro 4831
imp 1588 1478
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 1488 1600
imp 1554 4838
imp 4839 89
imp 4837 4840
imp 4841 89
imp 4842 89
imp 1476 4843
imp 4844 89
imp 4845 89
imp 1573 4846
imp 4847 89
imp 1475 1058
imp 2726 1478
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 1488 2120
imp 1978 4855
imp 4856 89
imp 4854 4857
imp 4858 89
imp 4859 89
imp 4849 4860
imp 4861 89
imp 4862 89
imp 2711 4863
imp 4864 89
imp 4865 1058
imp 3206 1478
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 1488 3218
imp 2070 4872
imp 4873 89
imp 4871 4874
imp 4875 89
imp 4876 89
imp 1476 4877
imp 4878 89
imp 4879 89
imp 3191 4880
imp 4881 89
imp 4882 1056
all 4883
spec 1503 272 1822
spec 4884 5 4885
spec 4866 1 4886
imp 196 1058
= 1183 5
imp 4889 89
imp 2726 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 197 1984
imp 1978 4896
imp 4897 89
imp 4895 4898
imp 4899 89
imp 4900 89
imp 4888 4901
imp 4902 89
imp 4903 89
imp 2711 4904
imp 4905 89
subst 4906 132 0 1822 1822
mp 4848 4887 4907
subst 1729 5 0 4908 2804
imp 1475 1130
= 1035 0
imp 4911 89
imp 1543 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 1488 1561
imp 1554 4918
imp 4919 89
imp 4917 4920
imp 4921 89
imp 4922 89
imp 4910 4923
imp 4924 89
imp 4925 89
imp 1510 4926
imp 4927 89
imp 1475 1511
imp 3143 1478
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 4857
imp 4935 89
imp 4936 89
imp 4929 4937
imp 4938 89
imp 4939 89
imp 3107 4940
imp 4941 89
imp 4942 1511
spec 4884 117 4885
spec 4943 17 4944
imp 196 1511
= 3166 5
imp 4947 89
imp 3143 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 197 3577
imp 1978 4954
imp 4955 89
imp 4953 4956
imp 4957 89
imp 4958 89
imp 4946 4959
imp 4960 89
imp 4961 89
imp 3107 4962
imp 4963 89
subst 4964 132 0 1822 1822
mp 4928 4945 4965
subst 2461 0 5 4909 4966
mp 1612 1822 4967
intro 4968
mp 1555 4832 4969
intro 4970
dne 4971
mp 1612 1822 4972
intro 4973
imp 4685 2711
imp 3229 3191
all 4976
imp 4704 3275
all 4978
all 4979
spec 1122 272 1822
spec 4980 132 4981
spec 4977 5 4982
spec 4975 1 4983
mp 1611 4984 1822
mp 1509 4985 1822
subst 1729 5 0 4986 2804
imp 3161 3107
spec 4977 117 4982
spec 4988 17 4989
mp 1572 4990 1822
mp 1509 4991 1822
subst 2461 0 5 4987 4992
mp 1612 1822 4993
intro 4994
mp 4551 4974 4995
intro 4996
dne 4997
intro 4998
intro 4999
gen 5000
gen 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 1620 4550 5006
intro 5007
mp 1475 1822 2285
intro 5009
mp 1491 1822 1822
intro 5011
intro 5012
mp 1493 1822 5013
intro 5014
dne 5015
mp 1491 5010 5016
intro 5017
mp 1483 1822 1822
intro 5019
intro 5020
mp 1493 1822 5021
intro 5022
dne 5023
mp 1483 5018 5024
intro 5025
mp 1494 1822 1822
intro 5027
intro 5028
mp 1496 1822 5029
intro 5030
dne 5031
mp 1494 5026 5032
intro 5033
mp 1476 1822 1822
intro 5035
intro 5036
mp 1496 1822 5037
intro 5038
dne 5039
mp 1476 5034 5040
intro 5041
mp 1497 1822 1822
intro 5043
intro 5044
mp 1499 1822 5045
intro 5046
dne 5047
mp 1497 5042 5048
intro 5049
mp 1474 1822 1822
intro 5051
intro 5052
mp 1499 1822 5053
intro 5054
dne 5055
mp 1474 5050 5056
intro 5057
mp 1500 5058 1822
intro 5059
gen 5060
gen 5061
gen 5062
mp 1504 5008 5063
intro 5064
spec 572 5 1822
imp 1182 1184
imp 1572 5067
imp 3143 2061
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 2734
imp 5074 89
imp 5075 89
imp 3108 5076
imp 5077 89
imp 5078 89
imp 3107 5079
imp 5080 89
imp 1543 1589
imp 5081 5082
all 5083
= 1183 596
imp 5085 89
imp 2761 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 3174 2077
imp 2070 5092
imp 5093 89
imp 5091 5094
imp 5095 89
imp 5096 89
imp 3165 5097
imp 5098 89
imp 5099 89
imp 2747 5100
imp 5101 89
imp 2110 3144
imp 5102 5103
all 5104
all 5105
imp 2136 1058
imp 1135 2154
all 5108
all 5109
imp 5110 1171
imp 5111 89
imp 5112 89
imp 252 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 1185
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 1195 2183
imp 2177 5127
imp 5128 89
imp 5126 5129
imp 5130 89
imp 5131 89
imp 1131 5132
imp 5133 89
imp 5134 89
imp 5107 5135
imp 5136 89
imp 3206 1090
imp 5137 5138
all 5139
all 5140
all 5141
spec 1255 132 1822
spec 5142 117 5143
spec 5106 17 5144
spec 5084 5 5145
spec 5068 1 5146
mp 1212 5147 1822
mp 1089 5148 1822
mp 1090 5066 5149
intro 5150
intro 5151
gen 5152
intro 5153
gen 5154
gen 5155
gen 5156
gen 5157
mp 1469 5065 5158
intro 5159
mp 1100 1822 1822
mp 1101 5161 1822
intro 5162
mp 1109 1822 1822
intro 5164
intro 5165
mp 1111 1822 5166
intro 5167
dne 5168
mp 1109 5163 5169
intro 5170
mp 1096 1822 1822
intro 5172
intro 5173
mp 1111 1822 5174
intro 5175
dne 5176
mp 1096 5171 5177
intro 5178
mp 1112 1822 1822
intro 5180
intro 5181
mp 1114 1822 5182
intro 5183
dne 5184
mp 1112 5179 5185
intro 5186
mp 1059 1822 1822
intro 5188
intro 5189
mp 1114 1822 5190
intro 5191
dne 5192
mp 1059 5187 5193
intro 5194
mp 1115 1822 1822
intro 5196
intro 5197
mp 1117 1822 5198
intro 5199
dne 5200
mp 1115 5195 5201
intro 5202
mp 1057 1822 1822
intro 5204
intro 5205
mp 1117 1822 5206
intro 5207
dne 5208
mp 1057 5203 5209
intro 5210
mp 1118 5211 1822
intro 5212
intro 5213
intro 5214
gen 5215
gen 5216
gen 5217
gen 5218
mp 1462 5160 5219
intro 5220
intro 5149
gen 5222
intro 5223
gen 5224
gen 5225
gen 5226
gen 5227
mp 1457 5221 5228
intro 5229
imp 1389 89
all 5231
imp 1645 89
all 5233
imp 5234 89
spec 912 132 1822
spec 5235 5 5236
imp 3112 1529
all 5238
all 5239
imp 5240 3132
imp 5241 89
imp 5242 89
imp 252 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
spec 3562 132 3563
= 3828 132
* 17 596
* 5256 1
= 5257 272
imp 5258 89
all 5259
imp 5260 89
= 5257 3836
imp 5262 89
all 5263
imp 5264 89
* 117 767
* 5266 1
= 5267 153
imp 5268 89
all 5269
imp 5270 89
imp 5271 3217
imp 1101 5272
* 151 1
= 5274 3033
imp 5275 89
all 5276
imp 5277 89
imp 5278 1260
imp 1195 5279
all 5280
spec 1374 5 1822
spec 5281 589 5282
spec 5273 17 5283
= 272 1
spec 49 17 1822
subst 4911 0 5 2805 5286
subst 3837 3828 132 1822 4472
subst 5285 3828 0 5287 5288
mp 1511 1822 5289
intro 5290
mp 1898 5284 5291
= 5267 5
imp 5293 89
all 5294
imp 5295 89
subst 5296 132 3828 5288 1822
mp 5265 5292 5297
mp 3094 1822 5298
intro 5299
= 5257 5
imp 5301 89
all 5302
imp 5303 89
= 5267 17
imp 5305 89
all 5306
imp 5307 89
imp 1260 5296
imp 5308 5309
* 132 800
* 5311 1
= 5312 17
imp 5313 89
all 5314
imp 5315 89
= 5312 5
imp 5317 89
all 5318
imp 5319 89
imp 1260 5320
imp 5316 5321
all 5322
spec 1268 914 1822
spec 5323 1 5324
spec 5310 132 5325
= 174 3116
imp 5327 89
all 5328
imp 5329 89
imp 5330 1529
all 5331
all 5332
s 5311
+ 5334 1
s 866
* 5336 5
s 5337
= 5335 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 5311
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 5333 5352
imp 5353 89
imp 5354 89
imp 252 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
= 639 589
imp 5364 89
all 5365
imp 5366 89
= 2328 596
imp 5368 89
all 5369
imp 5370 89
= 174 3598
imp 5372 89
all 5373
imp 5374 89
imp 5375 1955
all 5376
all 5377
* 272 1136
s 5379
+ 5380 1
s 1404
* 5382 5
s 5383
= 5381 5384
imp 5385 89
all 5386
imp 5387 89
* 1 5384
+ 5389 5379
= 17 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
imp 5397 89
imp 5378 5398
imp 5399 89
imp 5400 89
imp 252 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 3594 1955
all 5410
all 5411
imp 5412 3614
imp 5413 89
imp 5414 89
imp 252 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 5296
imp 5409 5424
imp 5371 5425
+ 866 1
= 5427 767
imp 5428 89
all 5429
imp 5430 89
= 174 3661
imp 5432 89
all 5433
imp 5434 89
imp 5435 2045
all 5436
all 5437
s 3116
* 5439 5
s 5440
= 639 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 132
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5438 5455
imp 5456 89
imp 5457 89
imp 252 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 3657 2045
all 5467
all 5468
imp 5469 3677
imp 5470 89
imp 5471 89
imp 252 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 1260
imp 5466 5481
imp 5431 5482
all 5483
+ 1404 1
= 5485 117
imp 5486 89
all 5487
imp 5488 89
= 174 4136
imp 5490 89
all 5491
imp 5492 89
imp 5493 2154
all 5494
all 5495
s 3598
* 5497 5
s 5498
= 639 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 132
= 17 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
imp 5512 89
imp 5496 5513
imp 5514 89
imp 5515 89
imp 252 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 3290 1260
imp 5524 5525
imp 5489 5526
all 5527
all 5528
imp 3714 1346
imp 5530 89
imp 5531 89
imp 252 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 3401 1260
imp 5540 5541
imp 137 5542
all 5543
all 5544
all 5545
spec 1364 589 1822
spec 5546 376 5547
spec 5529 272 5548
spec 5484 914 5549
spec 5426 1 5550
= 1505 132
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
spec 4667 117 4668
mp 5556 5557 1822
mp 5367 5551 5558
imp 1135 1529
all 5560
all 5561
imp 5562 1346
imp 5563 89
imp 5564 89
imp 252 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 1400 1955
all 5574
all 5575
imp 5576 1420
imp 5577 89
imp 5578 89
imp 252 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
* 117 1136
s 5588
+ 5589 1
= 5590 5384
imp 5591 89
all 5592
imp 5593 89
+ 5389 5588
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 5602 89
imp 5378 5603
imp 5604 89
imp 5605 89
imp 252 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5587 5614
imp 870 2045
all 5616
all 5617
* 117 1513
s 5619
+ 5620 1
= 5621 879
imp 5622 89
all 5623
imp 5624 89
+ 884 5619
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 5618 5634
imp 5635 89
imp 5636 89
imp 252 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 2059 5645
all 5646
spec 907 589 1822
spec 5647 117 5648
spec 5615 5 5649
mp 5573 5650 1822
mp 5363 5559 5651
mp 5251 5652 1822
mp 5304 5326 5653
imp 5423 4567
spec 5655 1 1822
mp 5251 5656 1822
mp 445 5654 5657
mp 5261 5300 5658
intro 5659
imp 5587 1544
spec 5661 5 1822
mp 5573 5662 1822
mp 5255 5660 5663
mp 89 1822 5664
intro 5665
gen 5666
mp 5253 5254 5667
intro 5668
dne 5669
mp 89 1822 5670
intro 5671
gen 5672
mp 5232 5237 5673
intro 5674
dne 5675
intro 5676
dne 5677
intro 5678
mp 1438 1822 5679
imp 5562 1171
imp 5681 89
imp 5682 89
imp 252 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
spec 3562 17 3563
= 70 272
imp 5695 89
all 5696
imp 5697 89
imp 1260 1106
imp 1752 5699
all 5700
spec 1268 5 1822
spec 5701 1 5702
spec 1266 132 5703
imp 5240 4487
imp 5705 89
imp 5706 89
imp 252 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
= 1933 272
imp 5716 89
all 5717
imp 5718 89
= 2328 3600
imp 5720 89
all 5721
imp 5722 89
+ 3605 272
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 5412 5732
imp 5733 89
imp 5734 89
imp 252 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5587 1264
imp 5743 5744
imp 5719 5745
= 2021 589
imp 5747 89
all 5748
imp 5749 89
= 639 3663
imp 5751 89
all 5752
imp 5753 89
+ 3668 132
= 17 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
imp 5469 5763
imp 5764 89
imp 5765 89
imp 252 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 3112 2045
all 5775
all 5776
imp 5777 3132
imp 5778 89
imp 5779 89
imp 252 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 1260
imp 5774 5789
imp 5750 5790
all 5791
= 2132 117
imp 5793 89
all 5794
imp 5795 89
imp 4132 2154
all 5797
all 5798
= 639 4138
imp 5800 89
all 5801
imp 5802 89
+ 4143 132
= 17 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
imp 5811 89
imp 5799 5812
imp 5813 89
imp 5814 89
imp 252 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 5525
imp 5796 5824
all 5825
all 5826
spec 5546 272 5547
spec 5827 117 5828
spec 5792 5 5829
spec 5746 1 5830
mp 5555 5831 1822
mp 5715 5832 1822
mp 5691 5833 1822
mp 1260 5704 5834
spec 443 17 1822
spec 5661 1 1822
mp 5691 5837 1822
mp 1184 5836 5838
intro 5839
mp 445 5835 5840
mp 5698 1822 5841
intro 5842
gen 5843
mp 5693 5694 5844
intro 5845
dne 5846
intro 5847
gen 5848
intro 5849
mp 1439 5680 5850
intro 5851
intro 5852
intro 5853
intro 5854
intro 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
mp 1451 5230 5861
intro 5862
spec 333 1 1822
= 132 198
imp 5865 89
all 5866
spec 203 117 1822
mp 1195 5868 1822
= 153 17
* 153 198
= 5871 225
* 151 198
= 5873 3809
= 151 117
imp 5874 5875
* 1292 198
= 5877 226
= 1292 5
imp 5878 5879
all 5880
spec 234 153 1822
spec 5881 17 5882
spec 5876 1 5883
= 5274 331
* 151 272
= 5886 1
* 132 117
* 5888 5
* 17 132
* 272 132
* 5891 17
= 5892 1
spec 4523 17 4524
subst 5893 151 5890 5894 1822
* 117 132
* 5 5896
= 1 5892
* 5896 5
* 132 272
* 5900 17
= 5901 1
* 117 3824
* 132 3825
= 5904 1
* 5 117
* 5906 132
* 5890 1
* 17 1102
= 5908 5909
* 153 1
* 117 59
= 5911 5912
all 5913
spec 86 5 1822
spec 5914 117 5915
spec 5910 132 5916
* 153 132
= 5886 3626
= 1102 3166
spec 66 117 1822
spec 5920 5 5921
refl 5918
law 5923
subst 5919 153 5906 5922 5924
= 1 5886
* 132 70
= 5274 5927
* 272 5
* 5929 1
* 272 59
= 5930 5931
all 5932
spec 86 117 1822
spec 5933 5 5934
spec 5928 132 5935
subst 5926 5918 5903 5936 5924
subst 5905 5918 5907 5925 5937
subst 5905 5907 5897 5917 5938
* 117 3033
* 132 3822
= 5941 1102
refl 5940
law 5943
subst 5942 3033 3824 4525 5944
* 5900 1
* 132 1196
= 5946 5947
spec 5933 132 5934
spec 5948 5 5949
subst 5902 5940 5903 5945 5950
subst 5902 5903 5897 5939 5951
= 5892 1183
spec 4523 117 4524
refl 5889
law 5955
subst 5953 5888 5896 5954 5956
subst 5893 5899 5897 5952 5957
subst 5898 5889 5897 5958 5956
subst 5887 5907 5897 5917 5925
subst 5887 5897 5889 5959 5960
subst 5887 5889 5890 5895 5961
subst 5885 132 198 1822 5962
mp 5872 5884 5963
mp 5870 1822 5964
intro 5965
gen 5966
mp 5867 5869 5967
intro 5968
dne 5969
mp 1257 5864 5970
intro 5971
mp 335 1822 5972
intro 5973
gen 5974
mp 1369 1822 5975
intro 5976
dne 5977
intro 5978
intro 5979
gen 5980
gen 5981
gen 5982
mp 1375 5863 5983
intro 5984
spec 3562 1 3563
= 1102 117
imp 5987 89
all 5988
imp 5989 89
= 2328 1406
imp 5991 89
all 5992
imp 5993 89
+ 1411 272
= 17 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5994 6000
imp 6001 89
imp 6002 89
imp 1532 6003
imp 6004 89
imp 6005 89
imp 252 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
* 589 117
s 6015
+ 6016 1
= 6017 1406
imp 6018 89
all 6019
imp 6020 89
+ 1411 6015
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 6029 89
imp 1532 6030
imp 6031 89
imp 6032 89
imp 252 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
* 596 132
s 6042
+ 6043 1
= 6044 3118
imp 6045 89
all 6046
imp 6047 89
+ 3123 6042
= 17 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 6056 89
imp 3115 6057
imp 6058 89
imp 6059 89
imp 252 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
= 3033 1
imp 3143 6069
imp 6068 6070
= 639 3600
imp 6072 89
all 6073
imp 6074 89
+ 3605 132
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6083 89
imp 3597 6084
imp 6085 89
imp 6086 89
imp 252 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 3625 109
imp 6095 6096
all 6097
imp 3279 1232
imp 6099 89
imp 6100 89
imp 252 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 3290 109
imp 6109 6110
all 6111
all 6112
spec 1248 589 1822
spec 6113 132 6114
spec 6098 331 6115
spec 6071 17 6116
imp 588 1955
all 6118
all 6119
= 6044 1793
imp 6121 89
all 6122
imp 6123 89
+ 1798 6042
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 89
imp 6120 6133
imp 6134 89
imp 6135 89
imp 252 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
+ 1513 596
= 174 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 1955
all 6150
all 6151
* 596 117
s 6153
+ 6154 1
+ 800 272
s 6156
* 6157 5
s 6158
= 6155 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 6153
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
imp 6172 89
imp 6152 6173
imp 6174 89
imp 6175 89
imp 252 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 2110 6184
+ 1939 589
= 174 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 2045
all 6191
all 6192
* 767 117
s 6194
+ 6195 1
+ 1136 132
s 6197
* 6198 5
s 6199
= 6196 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 6194
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 6213 89
imp 6193 6214
imp 6215 89
imp 6216 89
imp 252 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 2059 6225
all 6226
= 5427 3118
imp 6228 89
all 6229
imp 6230 89
+ 3123 589
= 17 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6239 89
imp 5240 6240
imp 6241 89
imp 6242 89
imp 252 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
+ 2029 589
= 174 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 2154
all 6257
all 6258
+ 1513 132
s 6260
* 6261 5
s 6262
= 1294 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 1292
= 17 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
imp 6276 89
imp 6259 6277
imp 6278 89
imp 6279 89
imp 252 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 2168 6288
all 6289
all 6290
imp 5423 6291
imp 760 3342
all 6293
all 6294
imp 6295 854
imp 6296 89
imp 6297 89
imp 252 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 1288 3342
all 6307
all 6308
imp 6309 1312
imp 6310 89
imp 6311 89
imp 252 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6306 6320
all 6321
all 6322
imp 2059 6323
all 6324
spec 1329 589 1822
spec 6325 272 6326
spec 6292 117 6327
mp 6251 6328 1822
spec 6227 5 6329
spec 6185 1 6330
mp 1645 6331 1822
subst 6144 552 132 1822 6332
mp 6041 6117 6333
mp 6014 6334 1822
= 331 331
= 1102 3033
imp 6337 89
spec 6338 1 1822
refl 331
law 6340
mp 6336 6339 6341
intro 6342
subst 1395 331 17 6335 6343
mp 5990 1822 6344
intro 6345
gen 6346
mp 5234 5986 6347
intro 6348
dne 6349
mp 335 1822 6350
intro 6351
gen 6352
mp 136 1822 6353
intro 6354
dne 6355
intro 6356
intro 6357
intro 6358
gen 6359
gen 6360
gen 6361
gen 6362
gen 6363
mp 1365 5985 6364
intro 6365
imp 870 1075
all 6367
all 6368
imp 6369 973
imp 6370 89
imp 6371 89
imp 252 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
+ 767 866
= 174 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 1075
all 6386
all 6387
+ 589 638
s 6389
* 6390 5
s 6391
= 1294 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 1292
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
imp 6405 89
imp 6388 6406
imp 6407 89
imp 6408 89
imp 252 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6380 6417
all 6418
imp 1325 6419
all 6420
imp 256 1004
all 6422
all 6423
imp 6424 945
imp 6425 89
imp 6426 89
imp 252 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
+ 596 0
= 174 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 1004
all 6441
all 6442
s 5888
+ 6444 1
+ 272 0
s 6446
* 6447 5
s 6448
= 6445 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 5888
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 89
imp 6443 6463
imp 6464 89
imp 6465 89
imp 252 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6435 6474
all 6475
ind 1325
+ 767 0
= 174 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 1075
all 6483
all 6484
+ 589 0
s 6486
* 6487 5
s 6488
= 742 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 117
= 17 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
imp 6502 89
imp 6485 6503
imp 6504 89
imp 6505 89
imp 252 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
= 1 69
= 70 17
imp 256 1075
all 6517
all 6518
imp 6519 945
imp 6520 89
imp 6521 89
imp 252 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 957
spec 959 117 1822
spec 6531 1 6532
mp 6435 6533 1822
subst 1672 1 51 6534 2875
spec 53 5 1822
subst 6516 51 1 6535 6536
refl 59
law 6538
subst 6515 59 5 6537 6539
imp 2791 4075
imp 6541 89
imp 6542 89
imp 252 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
+ 17 0
+ 117 0
= 1 6553
add0 17
law 6555
refl 6552
law 6557
subst 6554 6552 17 6556 6558
subst 6551 17 6552 6559 1822
subst 6514 5 59 6540 6560
intro 6561
gen 6562
mp 6476 6477 6563
= 5 3626
imp 6565 89
imp 1389 6566
imp 6567 89
imp 6568 89
all 6569
= 174 1404
imp 6571 89
all 6572
imp 6573 89
imp 6574 1152
all 6575
all 6576
s 640
* 6578 5
s 6579
= 742 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 117
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
imp 6593 89
imp 6577 6594
imp 6595 89
imp 6596 89
imp 252 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
= 5 4087
imp 6606 89
imp 5691 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6605 6612
imp 870 1529
all 6614
all 6615
imp 6616 973
imp 6617 89
imp 6618 89
imp 252 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
= 5 4164
imp 6628 89
imp 2110 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6627 6634
all 6635
spec 1045 132 1822
spec 6636 5 6637
spec 6613 1 6638
mp 6380 6639 1822
+ 800 1404
= 174 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 1152
all 6646
all 6647
* 589 132
s 6649
+ 6650 1
+ 596 640
s 6652
* 6653 5
s 6654
= 6651 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 6649
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 89
imp 6648 6669
imp 6670 89
imp 6671 89
imp 252 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
+ 1136 3116
= 174 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 1529
all 6686
all 6687
s 6381
* 6689 5
s 6690
= 742 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 117
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
imp 6704 89
imp 6688 6705
imp 6706 89
imp 6707 89
imp 252 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
* 331 272
* 3033 589
= 6718 1
* 117 3626
* 132 914
= 6721 1102
subst 1729 5 3626 1822 2804
refl 6720
law 6724
subst 6722 3626 5 6723 6725
* 1 874
= 1 6721
= 6721 1
* 1035 272
* 3824 1
* 5 1102
= 6731 6732
spec 86 1 1822
spec 85 117 6734
spec 6733 272 6735
= 6718 4087
spec 5920 1 5921
refl 6717
law 6739
subst 6737 331 1035 6738 6740
= 1 6718
* 3033 1
* 132 59
= 6743 6744
spec 5933 1 5934
spec 6745 272 6746
subst 6742 6717 6720 6747 6740
subst 6729 6717 6730 6741 6748
subst 6729 6730 6727 6736 6749
subst 6728 6720 6727 6750 6725
subst 6719 6730 6727 6736 6741
subst 6719 6727 6720 6751 6752
subst 6719 6720 153 6726 6753
imp 588 1529
all 6755
all 6756
* 6042 800
s 6758
+ 6759 1
= 6760 1793
imp 6761 89
all 6762
imp 6763 89
+ 1798 6758
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 6757 6773
imp 6774 89
imp 6775 89
imp 252 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
s 138
+ 132 173
+ 272 117
s 6787
= 6788 1
+ 17 132
+ 51 6790
+ 272 376
= 1 6792
= 6792 1
+ 51 17
+ 132 6795
+ 51 117
+ 272 6797
= 6798 1
+ 51 138
+ 51 6787
= 6801 309
+ 1 272
= 1124 6803
spec 15 132 1822
spec 6804 17 6805
refl 6800
law 6807
subst 6802 138 6790 6806 6808
+ 272 309
+ 51 1124
= 6810 6811
+ 589 8
+ 5 1505
= 6813 6814
all 6815
spec 34 132 1822
spec 6816 51 6817
spec 6812 17 6818
subst 6799 6800 6791 6809 6819
= 6792 1124
= 376 1
+ 17 51
+ 1 117
= 118 6824
spec 15 17 1822
spec 6825 51 6826
+ 117 51
= 1 6828
= 6828 1
s 6552
s 6553
= 6832 198
refl 6831
law 6834
subst 6833 6552 17 6556 6835
addS 17 0
law 6837
subst 6830 6831 173 6836 6838
refl 6823
law 6840
subst 6829 6823 173 6839 6841
subst 6822 6823 6795 6827 6842
refl 6786
law 6844
subst 6821 173 6795 6843 6845
subst 6794 6796 6791 6820 6846
subst 6793 6786 6791 6847 6845
+ 6790 51
+ 117 272
+ 6850 51
= 6851 1
+ 51 132
+ 17 6853
+ 117 309
+ 51 118
= 6855 6856
+ 132 8
+ 5 133
= 6858 6859
all 6860
spec 34 17 1822
spec 6861 51 6862
spec 6857 132 6863
+ 132 51
+ 17 6865
+ 272 51
+ 117 6867
= 6868 118
spec 6804 51 6805
refl 6866
law 6871
subst 6869 6865 6853 6870 6872
+ 6850 1
+ 117 1124
= 6874 6875
+ 132 5
+ 6877 1
= 6878 6858
all 6879
spec 23 17 1822
spec 6880 132 6881
spec 6876 51 6882
subst 6852 6866 6854 6873 6883
subst 6852 6854 6791 6864 6884
s 6790
= 1 6851
+ 6790 0
s 6888
+ 6850 0
s 6890
= 6891 198
add0 6790
law 6893
refl 6889
law 6895
subst 6892 6888 6790 6894 6896
addS 6790 0
law 6898
subst 6852 6889 6886 6897 6899
refl 6849
law 6901
subst 6887 6849 6886 6900 6902
= 6788 198
refl 6785
law 6905
subst 6904 138 6790 6806 6906
subst 6789 6886 6849 6903 6907
subst 6789 6849 6791 6885 6908
subst 6789 6791 6786 6848 6909
+ 800 596
= 174 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 1152
all 6916
all 6917
+ 596 272
s 6919
* 6920 5
s 6921
= 6017 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 6015
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 6918 6936
imp 6937 89
imp 6938 89
imp 252 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
+ 1136 767
= 174 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 1529
all 6953
all 6954
s 1284
* 6956 5
s 6957
= 742 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 117
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 6971 89
imp 6955 6972
imp 6973 89
imp 6974 89
imp 252 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
s 6948
= 174 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 1529
all 6989
all 6990
* 117 800
s 6992
+ 6993 1
s 6956
* 6995 5
s 6996
= 6994 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 6992
= 17 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
imp 7010 89
imp 6991 7011
imp 7012 89
imp 7013 89
imp 252 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 6983 7022
imp 870 1955
all 7024
all 7025
= 5590 879
imp 7027 89
all 7028
imp 7029 89
+ 884 5588
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
imp 7038 89
imp 7026 7039
imp 7040 89
imp 7041 89
imp 252 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 1969 7050
all 7051
spec 907 272 1822
spec 7052 138 7053
spec 7023 331 7054
= 6155 6958
imp 7056 89
all 7057
imp 7058 89
+ 6963 6153
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
imp 7067 89
imp 6955 7068
imp 7069 89
imp 7070 89
imp 252 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 5691 7079
spec 7080 1 1822
mp 1389 7081 1822
mp 6947 7055 7082
subst 6784 6785 6786 6910 7083
subst 6716 6717 153 6754 7084
intro 7085
mp 6565 1822 1822
intro 7087
intro 7088
mp 6567 1822 7089
intro 7090
dne 7091
mp 6565 7086 7092
intro 7093
mp 1389 1822 1822
intro 7095
intro 7096
mp 6567 1822 7097
intro 7098
dne 7099
mp 1389 7094 7100
intro 7101
mp 6568 7102 1822
mp 6680 1822 7103
intro 7104
gen 7105
mp 6570 6640 7106
intro 7107
dne 7108
intro 7109
gen 7110
intro 7111
gen 7112
mp 6421 6564 7113
intro 7114
gen 7115
gen 7116
gen 7117
mp 1330 6366 7118
intro 7119
= 1196 117
imp 7121 89
all 7122
imp 7123 89
= 6744 17
spec 7122 59 1822
* 272 69
= 7127 1
* 3822 5
= 7129 1
= 7129 64
refl 6743
law 7132
subst 7131 3033 117 1822 7133
subst 7130 331 17 1822 7134
= 1 7129
* 3822 1
* 272 70
= 7137 7138
* 589 5
* 7140 1
* 589 59
= 7141 7142
all 7143
spec 86 132 1822
spec 7144 5 7145
spec 7139 1 7146
subst 7136 6743 6744 7147 7133
subst 7128 6743 17 7135 7148
mp 7125 7126 7149
intro 7150
mp 7124 1822 7151
intro 7152
gen 7153
mp 334 1822 7154
intro 7155
dne 7156
mp 1752 1822 7157
intro 7158
gen 7159
mp 334 1822 7160
intro 7161
dne 7162
intro 7163
intro 7164
gen 7165
gen 7166
gen 7167
mp 1269 7120 7168
intro 7169
imp 1155 1346
imp 7171 89
imp 7172 89
imp 252 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 1532 2367
imp 7182 89
imp 7183 89
imp 252 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 1543 109
imp 7192 7193
imp 3143 109
imp 4498 7195
all 7196
imp 3195 1232
imp 7198 89
imp 7199 89
imp 252 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 3206 109
imp 7208 7209
all 7210
all 7211
spec 1248 272 1822
spec 7212 117 7213
spec 7197 1 7214
spec 7194 5 7215
mp 1182 7216 1822
mp 7181 7217 1822
subst 1544 1 5 7218 1822
intro 7219
mp 1184 1822 1822
intro 7221
intro 7222
mp 1186 1822 7223
intro 7224
dne 7225
mp 1184 7220 7226
intro 7227
mp 1182 1822 1822
intro 7229
intro 7230
mp 1186 1822 7231
intro 7232
dne 7233
mp 1182 7228 7234
intro 7235
mp 1187 7236 1822
mp 5255 1822 7237
intro 7238
gen 7239
mp 1189 1822 7240
intro 7241
dne 7242
intro 7243
mp 1203 1822 1822
intro 7245
intro 7246
mp 1205 1822 7247
intro 7248
dne 7249
mp 1203 7244 7250
intro 7251
mp 1190 1822 1822
intro 7253
intro 7254
mp 1205 1822 7255
intro 7256
dne 7257
mp 1190 7252 7258
intro 7259
mp 1206 1822 1822
intro 7261
intro 7262
mp 1208 1822 7263
intro 7264
dne 7265
mp 1206 7260 7266
intro 7267
mp 1131 1822 1822
intro 7269
intro 7270
mp 1208 1822 7271
intro 7272
dne 7273
mp 1131 7268 7274
intro 7275
mp 1209 1822 1822
intro 7277
intro 7278
mp 1211 1822 7279
intro 7280
dne 7281
mp 1209 7276 7282
intro 7283
mp 1129 1822 1822
intro 7285
intro 7286
mp 1211 1822 7287
intro 7288
dne 7289
mp 1129 7284 7290
intro 7291
mp 1212 7292 1822
intro 7293
intro 7294
gen 7295
gen 7296
gen 7297
gen 7298
gen 7299
mp 1256 7170 7300
intro 7301
imp 6574 1004
all 7303
all 7304
= 639 6580
imp 7306 89
all 7307
imp 7308 89
+ 6585 132
= 17 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7309 7315
imp 7316 89
imp 7317 89
imp 7305 7318
imp 7319 89
imp 7320 89
imp 252 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7305 6594
imp 7330 89
imp 7331 89
imp 252 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 109
imp 7329 7341
all 7342
all 7343
imp 1247 7344
all 7345
imp 256 850
all 7347
all 7348
= 639 239
imp 7350 89
all 7351
imp 7352 89
+ 244 132
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
imp 7361 89
imp 7349 7362
imp 7363 89
imp 7364 89
imp 252 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7349 945
imp 7374 89
imp 7375 89
imp 252 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 109
imp 7373 7385
all 7386
all 7387
ind 1247
imp 6435 957
spec 959 17 1822
spec 7390 1 7391
mp 7384 7392 1822
subst 1672 1 51 7393 2875
spec 7390 5 7391
mp 7373 7395 1822
subst 1621 51 1 7394 7396
intro 7397
intro 7398
gen 7399
gen 7400
mp 7388 7389 7401
= 17 3166
imp 7403 89
imp 1890 7404
imp 7405 89
imp 7406 89
all 7407
imp 5330 1075
all 7409
all 7410
= 742 5338
imp 7412 89
all 7413
imp 7414 89
+ 5343 117
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 7411 7424
imp 7425 89
imp 7426 89
imp 252 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 1431 6566
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7435 7440
imp 870 1152
all 7442
all 7443
imp 7444 973
imp 7445 89
imp 7446 89
imp 252 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 1588 6607
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7455 7460
all 7461
spec 1045 117 1822
spec 7462 17 7463
spec 7441 5 7464
mp 7329 7465 1822
= 17 3626
imp 7467 89
imp 1431 7468
imp 7469 89
imp 7470 89
all 7471
= 639 5338
imp 7473 89
all 7474
imp 7475 89
+ 5343 132
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
imp 7484 89
imp 7411 7485
imp 7486 89
imp 7487 89
imp 252 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 5375 1152
all 7497
all 7498
= 742 5384
imp 7500 89
all 7501
imp 7502 89
+ 5389 117
= 17 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 89
imp 7499 7512
imp 7513 89
imp 7514 89
imp 252 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 5251 6607
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7523 7528
spec 6636 117 6637
spec 7529 5 7530
mp 7496 7531 1822
= 117 17
* 17 589
= 7534 1
mp 7467 1822 1822
intro 7536
intro 7537
mp 7469 1822 7538
intro 7539
dne 7540
subst 2628 17 3626 7541 2902
= 7534 4087
= 2328 3118
imp 7544 89
all 7545
imp 7546 89
+ 3123 272
= 17 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
imp 5240 7556
imp 7557 89
imp 7558 89
imp 252 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 5251 1621
imp 7567 7568
imp 5412 6084
imp 7570 89
imp 7571 89
imp 252 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 5423 109
imp 7580 7581
all 7582
spec 7583 5 1822
spec 7569 1 7584
= 117 273
imp 7586 89
imp 2378 7587
mp 2378 1822 1822
intro 7589
intro 7590
mp 7588 1822 7591
intro 7592
dne 7593
mp 2378 7585 7594
mp 1431 1822 1822
intro 7596
intro 7597
mp 7469 1822 7598
intro 7599
dne 7600
mp 1431 7595 7601
refl 273
law 7603
subst 7543 5 1 7602 7604
subst 7535 3626 17 7542 7605
mp 7586 1822 1822
intro 7607
intro 7608
mp 7588 1822 7609
intro 7610
dne 7611
subst 2461 273 17 7606 7612
mp 7533 1822 7613
intro 7614
gen 7615
mp 7472 7532 7616
intro 7617
dne 7618
mp 37 1822 7619
intro 7620
gen 7621
mp 7408 7466 7622
intro 7623
dne 7624
intro 7625
intro 7626
gen 7627
gen 7628
intro 7629
gen 7630
mp 7346 7402 7631
gen 7632
mp 1249 7302 7633
intro 7634
imp 1182 322
imp 1645 322
all 7637
= 309 272
imp 7639 89
all 7640
imp 7641 89
spec 1050 132 1822
= 0 132
imp 7644 89
= 2 272
imp 7646 89
all 7647
imp 7648 89
spec 2279 132 2280
spec 102 132 1822
mp 7649 7650 7651
subst 196 0 132 1822 2285
mp 1511 1822 7653
intro 7654
mp 7645 7652 7655
mp 7642 7643 7656
spec 7638 17 7657
spec 7636 1 7658
mp 1089 7659 1822
mp 322 1822 7660
intro 7661
imp 256 1152
all 7663
all 7664
imp 7665 945
imp 7666 89
imp 7667 89
imp 252 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 957
spec 959 132 1822
spec 7677 1 7678
imp 588 1152
all 7680
all 7681
= 639 1793
imp 7683 89
all 7684
imp 7685 89
+ 1798 132
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 7682 7695
imp 7696 89
imp 7697 89
imp 252 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 1543 1590
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 1603
imp 7712 89
imp 7713 89
imp 1512 7714
imp 7715 89
imp 7716 89
imp 1510 7717
imp 7718 89
imp 7719 1510
imp 2110 3145
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 3153
imp 7726 89
imp 7727 89
imp 3083 7728
imp 7729 89
imp 7730 89
imp 2096 7731
imp 7732 89
imp 7733 2096
all 7734
imp 3206 1091
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 1101 3218
imp 2070 7741
imp 7742 89
imp 7740 7743
imp 7744 89
imp 7745 89
imp 1059 7746
imp 7747 89
imp 7748 89
imp 3191 7749
imp 7750 89
imp 7751 3191
all 7752
all 7753
spec 1122 132 1822
spec 7754 117 7755
spec 7735 17 7756
spec 7720 5 7757
mp 1212 7758 1822
= 8 51
imp 7760 89
all 7761
imp 7762 89
= 1 272
refl 132
law 7765
subst 7764 132 0 1822 7766
spec 102 51 1822
subst 7763 0 132 7767 7768
mp 1128 7759 7769
subst 7706 17 0 7770 1822
mp 6530 7679 7771
subst 1672 1 51 7772 2875
spec 313 0 1822
subst 322 51 1 7773 7774
mp 322 1822 7775
intro 7776
mp 1555 7662 7777
intro 7778
dne 7779
intro 7780
intro 7781
gen 7782
gen 7783
gen 7784
gen 7785
gen 7786
mp 1219 7635 7787
intro 7788
mp 1055 1822 1822
intro 7790
mp 1109 7791 5169
intro 7792
mp 1096 7793 5177
intro 7794
mp 1112 7795 5185
intro 7796
mp 1059 7797 5193
intro 7798
mp 1115 7799 5201
intro 7800
mp 1057 7801 5209
intro 7802
mp 1118 7803 1822
intro 7804
intro 7805
gen 7806
gen 7807
gen 7808
gen 7809
mp 1123 7789 7810
intro 7811
imp 984 322
all 7813
imp 1048 7814
all 7815
imp 956 322
all 7817
ind 1048
imp 7384 957
spec 959 5 1822
spec 7820 1 7821
mp 956 7822 1822
subst 1672 1 51 7823 2875
spec 97 51 1822
subst 322 51 1 7824 7825
intro 7826
gen 7827
mp 7818 7819 7828
= 5 3166
imp 7830 89
imp 1890 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7340 7836
imp 6570 89
imp 6380 7838
all 7839
spec 1045 17 1822
spec 7840 5 7841
spec 7837 1 7842
mp 984 7843 1822
mp 1036 1822 1822
intro 7845
intro 7846
mp 1038 1822 7847
intro 7848
dne 7849
subst 1729 5 1035 7850 2804
spec 329 1 1822
spec 328 117 7852
imp 1890 322
spec 7854 1 1822
mp 1034 1822 1822
intro 7856
intro 7857
mp 1038 1822 7858
intro 7859
dne 7860
mp 1034 7855 7861
mp 322 7853 7862
mp 437 7863 1822
subst 322 1035 5 7851 7864
mp 318 1822 7865
intro 7866
gen 7867
mp 1041 7844 7868
intro 7869
dne 7870
intro 7871
gen 7872
intro 7873
gen 7874
mp 7816 7829 7875
intro 7876
gen 7877
mp 1051 7812 7878
intro 7879
imp 7408 89
= 117 3626
imp 7882 89
imp 1431 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
* 640 17
s 7889
= 7 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 5
= 117 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 89
all 7904
= 272 264
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 262 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
all 7915
spec 413 5 1822
spec 7916 1 7917
spec 411 117 7918
= 132 4087
imp 7920 89
imp 5251 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
spec 7924 1 1822
= 132 245
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 243 7932
imp 7933 89
= 589 264
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 262 7939
imp 7940 89
= 589 1067
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 1066 7946
imp 7947 89
imp 7941 7948
imp 1135 7949
all 7950
all 7951
= 174 1157
imp 7953 89
all 7954
imp 7955 89
+ 1162 17
= 132 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
imp 7952 7965
imp 7966 89
imp 7967 89
imp 7934 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
spec 1429 17 1822
* 51 17
s 7975
= 237 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 51
= 117 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
* 276 132
s 7990
= 991 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 989
= 272 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 824 8004
imp 988 8005
all 8006
all 8007
imp 8008 7904
imp 8009 89
imp 8010 89
imp 7989 8011
imp 8012 89
spec 7971 5 1822
mp 7989 1822 1822
= 742 3116
imp 8016 89
all 8017
imp 8018 89
= 7 461
imp 8020 89
all 8021
imp 8022 89
* 1 461
+ 8024 5
= 589 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
* 2494 272
s 8033
= 1062 8034
imp 8035 89
all 8036
imp 8037 89
* 1 8034
+ 8039 1060
= 589 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8038 8045
imp 8046 89
imp 8032 8047
imp 8019 8048
* 276 589
s 8050
= 1139 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 1137
= 596 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
imp 605 8064
imp 5375 8065
all 8066
spec 8067 5 1822
spec 8049 1 8068
= 1933 1404
imp 8070 89
all 8071
imp 8072 89
= 742 767
imp 8074 89
all 8075
imp 8076 89
= 2021 5
imp 8078 89
all 8079
imp 8080 89
= 742 5
imp 8082 89
all 8083
imp 8084 89
imp 8081 8085
imp 8077 8086
= 639 17
imp 8088 89
all 8089
imp 8090 89
= 639 5
imp 8092 89
all 8093
imp 8094 89
imp 113 8095
imp 8091 8096
all 8097
spec 130 6 1822
spec 8098 589 8099
spec 8087 866 8100
mp 988 8101 1822
spec 107 589 1822
mp 8073 8102 8103
mp 6574 8069 8104
mp 824 8105 1822
intro 8106
intro 8107
gen 8108
gen 8109
mp 8008 1822 8110
mp 7903 8111 1822
intro 8112
mp 8010 8015 8113
intro 8114
mp 8013 8014 8115
intro 8116
mp 7973 7974 8117
intro 8118
mp 1431 1822 8119
* 6578 17
s 8121
= 916 8122
imp 8123 89
all 8124
imp 8125 89
* 1 8122
+ 8127 914
= 117 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
= 639 8122
imp 8136 89
all 8137
imp 8138 89
+ 8127 132
= 117 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
* 5336 117
s 8148
= 2328 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 272
= 132 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
= 7 8149
imp 8163 89
all 8164
imp 8165 89
+ 8154 5
= 132 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8174 2461
imp 8162 8175
* 5382 132
s 8177
= 174 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 17
= 272 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
= 7 8178
imp 8192 89
all 8193
imp 8194 89
+ 8183 5
= 272 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8195 8201
imp 8202 89
imp 8203 109
imp 8191 8204
all 8205
= 174 461
imp 8207 89
all 8208
imp 8209 89
+ 8024 17
= 589 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8210 8216
imp 8217 89
imp 8032 109
imp 8218 8219
all 8220
all 8221
= 596 539
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 537 8227
imp 8228 89
= 596 694
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 693 8234
imp 8235 89
imp 8236 109
imp 8229 8237
all 8238
all 8239
all 8240
spec 707 17 1822
spec 8241 5 8242
spec 8222 638 8243
spec 8206 117 8244
spec 8176 3626 8245
mp 8147 8246 1822
= 2328 640
imp 8248 89
all 8249
imp 8250 89
= 5427 866
imp 8252 89
all 8253
imp 8254 89
* 866 117
s 8256
= 7 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 5
= 132 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
= 837 8149
imp 8271 89
all 8272
imp 8273 89
+ 8154 835
= 132 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8270 8282
imp 8255 8283
imp 6574 8005
all 8285
spec 8286 132 1822
spec 8284 1 8287
spec 97 638 1822
mp 8251 8288 8289
mp 7903 8290 1822
mp 8135 8247 8291
mp 7882 8120 8292
intro 8293
mp 7885 7927 8294
intro 8295
mp 7926 1822 8296
intro 8297
gen 8298
mp 7905 7919 8299
intro 8300
dne 8301
intro 8302
mp 972 1822 1822
intro 8304
intro 8305
mp 974 1822 8306
intro 8307
dne 8308
mp 972 8303 8309
intro 8310
mp 873 1822 1822
intro 8312
intro 8313
mp 974 1822 8314
intro 8315
dne 8316
mp 873 8311 8317
intro 8318
mp 975 1822 1822
intro 8320
intro 8321
mp 977 1822 8322
intro 8323
dne 8324
mp 975 8319 8325
intro 8326
mp 252 1822 1822
intro 8328
intro 8329
mp 977 1822 8330
intro 8331
dne 8332
mp 252 8327 8333
intro 8334
mp 978 8335 1822
mp 7888 1822 8336
intro 8337
gen 8338
mp 980 1822 8339
intro 8340
dne 8341
mp 7881 1822 8342
intro 8343
gen 8344
mp 983 1822 8345
intro 8346
dne 8347
intro 8348
gen 8349
gen 8350
gen 8351
mp 1046 7880 8352
intro 8353
= 5 51
= 639 7976
imp 8356 89
all 8357
imp 8358 89
+ 7981 132
= 117 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
= 7 7976
imp 8368 89
all 8369
imp 8370 89
+ 7981 5
= 117 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 3230
imp 8367 8380
* 51 117
s 8382
= 174 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 17
= 132 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
= 7 8383
imp 8397 89
all 8398
imp 8399 89
+ 8388 5
= 132 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 8408 109
imp 8396 8409
all 8410
= 589 539
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 537 8416
imp 8417 89
= 589 694
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 693 8423
imp 8424 89
imp 8425 109
imp 8418 8426
all 8427
all 8428
all 8429
spec 707 5 1822
spec 8430 1 8431
spec 705 0 8432
spec 8411 17 8433
spec 8381 51 8434
mp 944 8435 1822
mp 252 8436 1822
intro 8437
mp 944 1822 1822
intro 8439
intro 8440
mp 946 1822 8441
intro 8442
dne 8443
mp 944 8438 8444
intro 8445
mp 932 1822 1822
intro 8447
intro 8448
mp 946 1822 8449
intro 8450
dne 8451
mp 932 8446 8452
intro 8453
mp 947 1822 1822
intro 8455
intro 8456
mp 949 1822 8457
intro 8458
dne 8459
mp 947 8454 8460
intro 8461
mp 949 1822 8330
intro 8463
dne 8464
mp 252 8462 8465
intro 8466
mp 950 8467 1822
mp 2895 1822 8468
intro 8469
gen 8470
mp 952 1822 8471
intro 8472
dne 8473
mp 8355 1822 8474
intro 8475
gen 8476
mp 955 1822 8477
intro 8478
dne 8479
intro 8480
gen 8481
gen 8482
mp 960 8354 8483
intro 8484
imp 984 89
all 8486
imp 8487 89
imp 911 8488
all 8489
imp 956 89
all 8491
imp 8492 89
ind 911
spec 8491 51 1822
spec 307 1 1822
mp 307 8495 8496
intro 8497
mp 8493 8494 8498
imp 7340 89
all 8500
imp 8501 89
spec 8500 1183 1822
* 117 589
s 8504
+ 8505 1
= 8506 6580
imp 8507 89
all 8508
imp 8509 89
+ 6585 8504
= 17 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8510 8516
imp 8517 89
imp 8518 89
imp 7305 8519
imp 8520 89
imp 8521 89
imp 252 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 1034 8530
* 117 596
s 8532
+ 8533 1
= 8534 879
imp 8535 89
all 8536
imp 8537 89
+ 884 8532
= 17 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8538 8544
imp 8545 89
imp 8546 89
imp 6369 8547
imp 8548 89
imp 8549 89
imp 252 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 1283 8558
all 8559
spec 907 17 1822
spec 8560 5 8561
spec 8531 1 8562
mp 865 8563 1822
mp 904 8503 8564
intro 8565
mp 8502 1822 8566
intro 8567
gen 8568
mp 910 1822 8569
intro 8570
dne 8571
intro 8572
gen 8573
mp 8490 8499 8574
gen 8575
mp 913 8485 8576
intro 8577
* 132 589
s 8579
+ 8580 1
= 8581 6580
imp 8582 89
all 8583
imp 8584 89
+ 6585 8579
= 17 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8593 89
imp 7305 8594
imp 8595 89
imp 8596 89
imp 252 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
* 272 596
s 8606
+ 8607 1
= 8608 5338
imp 8609 89
all 8610
imp 8611 89
+ 5343 8606
= 17 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
imp 8620 89
imp 7411 8621
imp 8622 89
imp 8623 89
imp 252 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
= 7 458
imp 8633 89
all 8634
imp 8635 89
* 1 458
+ 8637 5
= 589 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
imp 8645 271
imp 5330 8646
all 8647
all 8648
imp 8649 89
imp 8620 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 605 271
imp 5375 8658
all 8659
all 8660
imp 8661 89
imp 7511 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
= 800 769
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 766 8675
imp 8676 89
imp 8677 271
imp 760 8678
all 8679
all 8680
imp 8681 89
imp 756 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
all 8690
all 8691
spec 792 5 1822
spec 8692 1 8693
spec 790 376 8694
spec 8670 5890 8695
* 589 767
s 8697
+ 8698 1
= 8699 5384
imp 8700 89
all 8701
imp 8702 89
+ 5389 8697
= 17 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8703 8709
imp 8710 89
imp 8711 89
imp 7499 8712
imp 8713 89
imp 8714 89
imp 252 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 5435 1529
all 8724
all 8725
* 596 800
s 8727
+ 8728 1
= 8729 5441
imp 8730 89
all 8731
imp 8732 89
+ 5446 8727
= 17 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
imp 8741 89
imp 8726 8742
imp 8743 89
imp 8744 89
imp 252 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
= 117 245
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 243 8758
imp 8759 89
= 272 1144
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 1143 8765
imp 8766 89
imp 7912 8767
imp 5375 8768
all 8769
all 8770
= 117 8704
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8703 8776
imp 8777 89
imp 8778 89
imp 8771 8779
imp 8780 89
imp 8781 89
imp 8760 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
spec 8751 5 1822
spec 8785 1 1822
= 237 8383
imp 8790 89
all 8791
imp 8792 89
+ 8388 51
= 132 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8793 8799
imp 8800 89
= 309 866
imp 8802 89
all 8803
imp 8804 89
= 309 1404
imp 8806 89
all 8807
imp 8808 89
* 51 132
s 8810
= 7 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 5
= 272 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
imp 8824 8379
imp 8809 8825
spec 8648 0 1822
spec 8826 51 8827
spec 313 272 1822
mp 8805 8828 8829
mp 8801 8830 1822
mp 252 1822 8831
= 5 596
imp 8833 89
* 276 272
s 8835
= 1062 8836
imp 8837 89
all 8838
imp 8839 89
* 1 8836
+ 8841 1060
= 589 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
+ 276 1
= 8850 3116
imp 8851 89
all 8852
imp 8853 89
+ 2494 1
= 8855 3598
imp 8856 89
all 8857
imp 8858 89
* 2494 589
s 8860
= 7 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 5
= 596 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
* 2494 132
s 8875
= 7 8876
imp 8877 89
all 8878
imp 8879 89
* 1 8876
+ 8881 5
= 272 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8880 8887
imp 8888 89
imp 8874 8889
imp 8859 8890
* 1 767
imp 776 8645
imp 5435 8893
all 8894
spec 8895 6 1822
spec 8891 8892 8896
= 8855 6
imp 8898 89
all 8899
imp 8900 89
imp 8085 8901
spec 180 6 1822
spec 8902 596 8903
mp 1135 8904 1822
mp 8854 8897 8905
= 742 800
imp 8907 89
all 8908
imp 8909 89
* 376 589
s 8911
= 7 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 5
= 596 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
= 1139 8861
imp 8926 89
all 8927
imp 8928 89
+ 8866 1137
= 596 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 8925 8937
imp 8910 8938
* 276 596
s 8940
= 1516 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 1514
= 767 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
imp 776 8954
imp 3112 8955
all 8956
spec 8957 5 1822
spec 8939 1 8958
mp 1135 8959 1822
all 8895
imp 5493 810
all 8962
all 8963
= 742 3598
imp 8965 89
all 8966
imp 8967 89
imp 701 8925
imp 8968 8969
imp 8964 8970
= 174 4201
imp 8972 89
all 8973
imp 8974 89
* 173 800
s 8976
= 7 8977
imp 8978 89
all 8979
imp 8980 89
* 1 8977
+ 8982 5
= 1136 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8981 8988
imp 8989 89
imp 8990 776
imp 8975 8991
all 8992
all 8993
imp 8645 776
imp 5435 8995
imp 8994 8996
all 8997
* 173 1136
s 8999
= 7 9000
imp 9001 89
all 9002
imp 9003 89
* 1 9000
+ 9005 5
= 1513 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9004 9011
imp 9012 89
imp 9013 809
imp 588 9014
all 9015
all 9016
imp 605 809
imp 817 9018
imp 9017 9019
all 9020
all 9021
* 173 1513
s 9023
= 7 9024
imp 9025 89
all 9026
imp 9027 89
* 1 9024
+ 9029 5
= 1939 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9028 9035
imp 9036 89
= 1136 598
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 595 9042
imp 9043 89
imp 9037 9044
imp 588 9045
all 9046
all 9047
= 767 720
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 718 9053
imp 9054 89
imp 9055 8990
imp 817 9056
imp 9048 9057
all 9058
all 9059
all 9060
* 173 1939
s 9062
= 7 9063
imp 9064 89
all 9065
imp 9066 89
* 1 9063
+ 9068 5
= 2029 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9067 9074
imp 9075 89
imp 9076 605
imp 588 9077
all 9078
all 9079
imp 824 9013
imp 817 9081
imp 9080 9082
all 9083
all 9084
all 9085
all 9086
= 2138 802
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 799 9092
imp 9093 89
imp 9094 605
imp 588 9095
all 9096
all 9097
= 1939 598
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 595 9103
imp 9104 89
imp 824 9105
imp 817 9106
imp 9098 9107
all 9108
all 9109
all 9110
all 9111
all 9112
spec 833 272 1822
spec 9113 132 9114
spec 9087 117 9115
spec 9061 17 9116
spec 9022 1404 9117
spec 8998 5 9118
spec 8971 1 9119
mp 8961 9120 1822
mp 5330 9121 1822
mp 271 9122 1822
mp 8645 8960 9123
mp 8849 8906 9124
intro 9125
= 25 767
imp 9127 89
all 9128
imp 9129 89
imp 1621 89
imp 9131 8085
imp 126 9132
spec 215 5 1822
spec 9133 596 9134
= 742 6
imp 9136 89
all 9137
imp 9138 89
imp 9139 126
spec 345 5 1822
spec 9140 596 9141
mp 5330 9142 1822
mp 9130 9135 9143
mp 8834 9144 1822
mp 1135 9126 9145
mp 1074 1822 9146
intro 9147
* 17 1136
s 9149
+ 9150 1
s 6
* 9152 132
s 9153
= 9151 9154
imp 9155 89
all 9156
imp 9157 89
* 1 9154
+ 9159 9149
= 272 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
subst 1729 5 596 1822 2804
* 5497 132
s 9169
= 1139 9170
imp 9171 89
all 9172
imp 9173 89
* 1 9170
+ 9175 1137
= 272 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
* 3116 117
s 9184
= 7 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 5
= 132 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
= 5485 9185
imp 9199 89
all 9200
imp 9201 89
+ 9190 596
= 132 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
+ 3116 1
* 3598 132
s 9212
= 9211 9213
imp 9214 89
all 9215
imp 9216 89
* 1 9213
+ 9218 767
= 272 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9217 9224
imp 9225 89
= 7 9213
imp 9227 89
all 9228
imp 9229 89
+ 9218 5
= 272 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9230 9236
imp 9237 89
imp 9238 3827
imp 9226 9239
* 3661 272
s 9241
= 174 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 17
= 589 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
= 7 9242
imp 9256 89
all 9257
imp 9258 89
+ 9247 5
= 589 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
imp 9267 109
imp 9255 9268
all 9269
= 174 8912
imp 9271 89
all 9272
imp 9273 89
+ 8917 17
= 596 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 8925 109
imp 9282 9283
all 9284
all 9285
= 767 539
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 537 9291
imp 9292 89
= 767 694
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 693 9298
imp 9299 89
imp 9300 109
imp 9293 9301
all 9302
all 9303
all 9304
spec 707 117 1822
spec 9305 17 9306
spec 9286 596 9307
spec 9270 589 9308
spec 9240 1 9309
* 3116 272
s 9311
= 5485 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 596
= 589 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
= 9211 3116
imp 9326 89
all 9327
imp 9328 89
+ 3598 1
= 9330 3598
imp 9331 89
all 9332
imp 9333 89
* 3598 589
s 9335
= 7 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 5
= 596 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 9238
imp 9334 9350
spec 8895 596 1822
spec 9351 589 9352
spec 97 1404 1822
mp 9329 9353 9354
mp 9325 9355 1822
mp 9210 9310 9356
= 174 502
imp 9358 89
all 9359
imp 9360 89
* 1 502
+ 9362 17
= 272 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
subst 9370 5 596 1822 1822
mp 9198 9357 9371
subst 9183 589 1 9372 1822
subst 9167 596 5 9168 9373
mp 1074 1822 9374
intro 9375
mp 8834 9148 9376
intro 9377
dne 9378
intro 9379
intro 9380
gen 9381
gen 9382
mp 7411 1822 9383
mp 8620 9384 1822
intro 9385
mp 8623 8832 9386
intro 9387
mp 8626 8789 9388
intro 9389
mp 8787 8788 9390
intro 9391
intro 9392
mp 8649 1822 1822
intro 9394
intro 9395
mp 8651 1822 9396
intro 9397
dne 9398
mp 8649 9393 9399
intro 9400
mp 8620 1822 1822
intro 9402
intro 9403
mp 8651 1822 9404
intro 9405
dne 9406
mp 8620 9401 9407
intro 9408
mp 8652 9409 1822
mp 8753 1822 9410
intro 9411
gen 9412
mp 8654 1822 9413
intro 9414
dne 9415
mp 8723 1822 9416
intro 9417
gen 9418
mp 8657 8696 9419
intro 9420
dne 9421
intro 9422
mp 756 1822 1822
intro 9424
intro 9425
mp 855 1822 9426
intro 9427
dne 9428
mp 756 9423 9429
intro 9430
mp 853 1822 1822
intro 9432
intro 9433
mp 855 1822 9434
intro 9435
dne 9436
mp 853 9431 9437
intro 9438
mp 856 1822 1822
intro 9440
intro 9441
mp 858 1822 9442
intro 9443
dne 9444
mp 856 9439 9445
intro 9446
mp 858 1822 8330
intro 9448
dne 9449
mp 252 9447 9450
intro 9451
mp 859 9452 1822
mp 8632 1822 9453
intro 9454
gen 9455
mp 861 1822 9456
intro 9457
dne 9458
mp 8605 1822 9459
intro 9460
gen 9461
mp 864 1822 9462
intro 9463
dne 9464
intro 9465
gen 9466
gen 9467
gen 9468
mp 908 8578 9469
intro 9470
* 376 596
s 9472
= 7 9473
imp 9474 89
all 9475
imp 9476 89
* 1 9473
+ 9478 5
= 767 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9477 9484
imp 9485 89
imp 9486 89
all 9487
imp 809 89
all 9489
imp 9490 89
= 1136 264
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 262 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
all 9501
spec 413 589 1822
spec 9502 272 9503
spec 9491 5 9504
= 174 9473
imp 9506 89
all 9507
imp 9508 89
+ 9478 17
= 767 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
* 638 767
s 9518
= 7 9519
imp 9520 89
all 9521
imp 9522 89
* 1 9519
+ 9524 5
= 800 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
* 638 589
s 9533
= 174 9534
imp 9535 89
all 9536
imp 9537 89
* 1 9534
+ 9539 17
= 596 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9538 9545
imp 9546 89
= 7 9534
imp 9548 89
all 9549
imp 9550 89
+ 9539 5
= 596 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9551 9557
imp 9558 89
imp 9559 109
imp 9547 9560
* 640 596
s 9562
= 174 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 17
= 767 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
= 7 9563
imp 9577 89
all 9578
imp 9579 89
+ 9568 5
= 767 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
imp 9588 109
imp 9576 9589
all 9590
* 376 767
s 9592
= 174 9593
imp 9594 89
all 9595
imp 9596 89
* 1 9593
+ 9598 17
= 800 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9597 9604
imp 9605 89
= 7 9593
imp 9607 89
all 9608
imp 9609 89
+ 9598 5
= 800 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9610 9616
imp 9617 89
imp 9618 109
imp 9606 9619
all 9620
all 9621
= 1136 539
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 537 9627
imp 9628 89
= 1136 694
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 693 9634
imp 9635 89
imp 9636 109
imp 9629 9637
all 9638
all 9639
all 9640
spec 707 272 1822
spec 9641 132 9642
spec 9622 17 9643
spec 9591 1 9644
spec 9561 5 9645
= 742 132
imp 9647 89
all 9648
imp 9649 89
= 639 272
imp 9651 89
all 9652
imp 9653 89
imp 9532 9559
imp 9654 9655
imp 760 8991
all 9657
spec 9658 17 1822
spec 9656 1 9659
mp 9650 9660 1822
mp 9486 9661 1822
mp 8032 9646 9662
mp 8218 9663 1822
subst 9532 1 5 9664 1822
mp 9517 1822 9665
intro 9666
gen 9667
mp 9488 9505 9668
intro 9669
dne 9670
intro 9671
intro 9672
intro 9673
gen 9674
gen 9675
gen 9676
gen 9677
gen 9678
gen 9679
gen 9680
mp 834 9471 9681
intro 9682
imp 441 361
imp 322 9684
all 9685
+ 272 17
+ 9687 1
= 9688 5
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9686 9693
imp 9694 89
imp 9695 89
imp 322 9696
imp 9697 89
imp 9698 89
all 9699
+ 589 117
+ 9701 1
= 9702 5
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 364 9707
imp 9708 89
imp 9709 89
imp 322 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
spec 374 118 1822
spec 9715 5 9716
imp 809 271
imp 988 9718
all 9719
all 9720
imp 9721 89
imp 1231 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 776 727
imp 760 9731
all 9732
all 9733
imp 9734 89
all 9735
imp 4559 361
imp 322 9737
all 9738
= 1505 5
imp 9740 89
all 9741
imp 9742 89
imp 809 727
imp 988 9744
all 9745
all 9746
imp 9747 89
all 9748
imp 9749 89
imp 9743 9750
imp 9739 9751
imp 322 9752
imp 8990 727
imp 588 9754
all 9755
all 9756
imp 9757 89
all 9758
imp 9759 89
imp 4661 9760
imp 364 9761
imp 322 9762
all 9763
= 1513 598
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 595 9769
imp 9770 89
imp 9771 727
imp 588 9772
all 9773
all 9774
imp 9775 89
all 9776
imp 9777 89
imp 8081 9778
imp 364 9779
imp 322 9780
all 9781
all 9782
spec 740 132 1822
spec 9783 117 9784
spec 9764 17 9785
spec 9753 1 9786
mp 322 9787 1822
mp 9686 9788 1822
= 1124 9687
imp 9790 89
all 9791
imp 9792 89
= 1505 9701
imp 9794 89
all 9795
imp 9796 89
imp 9706 9743
imp 9797 9798
imp 113 4661
imp 4625 9800
all 9801
spec 130 132 1822
spec 9802 6877 9803
spec 9799 1 9804
= 6877 6877
spec 9791 5 1822
refl 6877
law 9808
mp 9806 9807 9809
intro 9810
mp 9793 9805 9811
mp 9692 9812 1822
mp 2465 9789 9813
imp 8990 271
imp 1135 9815
all 9816
all 9817
imp 9818 89
imp 2340 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
* 640 117
s 9828
= 639 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 132
= 5 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
= 132 8638
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 8636 9847
imp 9848 89
= 117 8638
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 8636 9854
imp 9855 89
imp 9849 9856
imp 988 9857
all 9858
all 9859
imp 9860 89
imp 9842 9861
imp 9862 89
imp 9863 89
all 9864
imp 4559 493
imp 322 9866
all 9867
= 8 589
imp 9869 89
all 9870
imp 9871 89
imp 9872 574
imp 322 9873
all 9874
* 866 132
s 9876
= 174 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 17
= 5 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
= 272 598
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 595 9895
imp 9896 89
imp 9897 612
imp 1135 9898
all 9899
all 9900
imp 9901 89
imp 9890 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 357 9907
imp 9875 9908
imp 570 9909
imp 357 445
imp 322 9911
all 9912
= 5 8211
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 8210 9918
imp 9919 89
= 589 769
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 766 9925
imp 9926 89
= 117 769
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 766 9932
imp 9933 89
imp 9927 9934
imp 588 9935
all 9936
all 9937
imp 9938 89
imp 9920 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 441 9944
imp 9913 9945
imp 437 9946
all 9947
spec 628 1 1822
spec 627 5 9949
spec 9948 117 9950
spec 9910 17 9951
mp 318 9952 1822
mp 9868 9953 1822
= 9702 17
imp 9955 89
all 9956
imp 9957 89
= 118 9701
imp 9959 89
all 9960
imp 9961 89
+ 596 132
= 133 9963
imp 9964 89
all 9965
imp 9966 89
+ 9963 1
= 9968 5
imp 9969 89
all 9970
imp 9971 89
imp 9972 712
imp 9967 9973
spec 3029 9687 3030
spec 9974 5 9975
+ 17 272
= 9977 9687
spec 9960 272 1822
spec 6825 272 6826
mp 9978 9979 9980
intro 9981
mp 9962 9976 9982
mp 9958 9983 1822
mp 122 9954 9984
= 5427 1406
imp 9986 89
all 9987
imp 9988 89
+ 1411 589
= 17 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 9989 9995
imp 9996 89
imp 9013 271
imp 1400 9998
all 9999
all 10000
imp 10001 89
imp 9997 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
spec 10008 1 1822
imp 809 9856
imp 988 10012
all 10013
all 10014
imp 10015 89
imp 9842 10016
imp 10017 89
spec 9822 17 1822
mp 9842 1822 1822
= 272 8918
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 8916 10025
imp 10026 89
= 132 8918
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 8916 10032
imp 10033 89
imp 10027 10034
imp 8077 10035
= 272 769
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 766 10041
imp 10042 89
imp 9927 10043
imp 1400 10044
all 10045
spec 10046 5 1822
spec 10036 1 10047
mp 988 10048 1822
* 376 800
s 10050
= 7 10051
imp 10052 89
all 10053
imp 10054 89
* 1 10051
+ 10056 5
= 1136 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10055 10062
imp 10063 89
imp 10064 10027
imp 8077 10065
imp 9013 9927
imp 1400 10067
all 10068
spec 10069 5 1822
spec 10066 1 10070
mp 988 10071 1822
mp 809 10072 1822
mp 9849 10049 10073
intro 10074
intro 10075
gen 10076
gen 10077
mp 10015 10020 10078
intro 10079
mp 10018 10019 10080
intro 10081
mp 9824 10011 10082
intro 10083
intro 10084
mp 9860 1822 1822
intro 10086
intro 10087
mp 9862 1822 10088
intro 10089
dne 10090
mp 9860 10085 10091
intro 10092
intro 10020
intro 10094
mp 9862 1822 10095
intro 10096
dne 10097
mp 9842 10093 10098
intro 10099
mp 9863 10100 1822
mp 10010 1822 10101
intro 10102
gen 10103
mp 9865 9985 10104
intro 10105
dne 10106
mp 9827 1822 10107
intro 10108
gen 10109
mp 9736 9814 10110
intro 10111
dne 10112
intro 10113
mp 9692 1822 1822
intro 10115
intro 10116
mp 9694 1822 10117
intro 10118
dne 10119
mp 9692 10114 10120
intro 10121
mp 9686 1822 1822
intro 10123
intro 10124
mp 9694 1822 10125
intro 10126
dne 10127
mp 9686 10122 10128
intro 10129
mp 9695 1822 1822
intro 10131
intro 10132
mp 9697 1822 10133
intro 10134
dne 10135
mp 9695 10130 10136
intro 10137
mp 322 1822 1822
intro 10139
intro 10140
mp 9697 1822 10141
intro 10142
dne 10143
mp 322 10138 10144
intro 10145
mp 9698 10146 1822
mp 9730 1822 10147
intro 10148
gen 10149
mp 9700 9717 10150
intro 10151
dne 10152
gen 10153
gen 10154
gen 10155
gen 10156
mp 793 9683 10157
intro 10158
= 174 132
imp 10160 89
all 10161
imp 10162 89
imp 776 9856
imp 10163 10164
all 10165
all 10166
imp 10167 89
all 10168
imp 10169 89
imp 357 10170
all 10171
= 25 17
imp 10173 89
all 10174
imp 10175 89
spec 10171 5 1822
spec 97 5 1822
mp 10176 10177 10178
intro 10179
= 174 638
imp 10181 89
all 10182
imp 10183 89
imp 10184 10164
all 10185
all 10186
imp 10187 89
all 10188
imp 10189 89
imp 500 10190
imp 10171 10191
all 10192
= 2 17
imp 10194 89
all 10195
imp 10196 89
imp 256 728
all 10198
all 10199
imp 10200 89
all 10201
imp 10202 89
imp 10197 10203
ind 10171
= 0 264
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 262 10210
imp 10211 89
imp 8645 10212
imp 256 10213
all 10214
all 10215
spec 10201 0 1822
= 174 17
imp 10218 89
all 10219
imp 10220 89
spec 186 5 1822
= 742 0
imp 10223 89
all 10224
imp 10225 89
imp 102 8085
imp 10226 10227
spec 8098 0 8099
spec 10228 5 10229
mp 256 10230 1822
spec 102 5 1822
mp 10197 10231 10232
mp 10221 10222 10233
intro 10234
dne 10235
intro 10236
intro 10237
gen 10238
gen 10239
mp 10216 10217 10240
intro 10241
intro 10242
mp 10204 10205 10243
mp 357 1822 1822
imp 809 612
imp 2490 10246
all 10247
all 10248
imp 10249 89
all 10250
imp 10251 89
imp 8925 89
all 10253
imp 776 89
all 10255
imp 10256 89
= 800 264
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 262 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
all 10267
spec 413 272 1822
spec 10268 132 10269
spec 10257 5 10270
imp 8990 9934
imp 870 10272
all 10273
all 10274
imp 10275 89
all 10276
imp 10277 89
* 638 272
s 10279
= 174 10280
imp 10281 89
all 10282
imp 10283 89
* 1 10280
+ 10285 17
= 5 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
imp 10043 9934
imp 760 10294
all 10295
all 10296
imp 10297 89
imp 10293 10298
imp 10299 89
imp 10300 89
all 10301
imp 4559 4567
imp 322 10303
all 10304
* 640 589
s 10306
= 174 10307
imp 10308 89
all 10309
imp 10310 89
* 1 10307
+ 10312 17
= 5 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10311 10318
imp 10319 89
= 589 802
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 799 10325
imp 10326 89
= 117 802
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 799 10332
imp 10333 89
imp 10327 10334
imp 988 10335
all 10336
all 10337
imp 10338 89
imp 10320 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 4559 10344
imp 10305 10345
imp 7642 10346
= 309 589
imp 10348 89
all 10349
imp 10350 89
imp 357 4580
imp 322 10352
all 10353
= 5 9510
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 9509 10359
imp 10360 89
= 596 8983
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 8981 10366
imp 10367 89
= 117 8983
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 8981 10373
imp 10374 89
imp 10368 10375
imp 588 10376
all 10377
all 10378
imp 10379 89
imp 10361 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 9872 10385
imp 10354 10386
imp 10351 10387
all 10388
= 767 598
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 595 10394
imp 10395 89
imp 10396 612
imp 588 10397
all 10398
all 10399
imp 10400 89
imp 584 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 357 10406
imp 577 10407
imp 570 10408
all 10409
all 10410
spec 628 5 1822
spec 10411 117 10412
spec 10389 17 10413
spec 10347 1 10414
mp 437 10415 1822
= 8 596
imp 10417 89
all 10418
imp 10419 89
imp 10420 4567
imp 322 10421
spec 10422 1 1822
mp 322 10423 1822
= 133 589
imp 10425 89
all 10426
imp 10427 89
= 25 272
imp 10429 89
all 10430
imp 10431 89
imp 2465 113
imp 10432 10433
spec 130 1 1822
spec 129 117 10435
spec 10434 272 10436
mp 441 10437 1822
mp 10428 10438 1822
mp 9872 10424 10439
intro 10440
intro 10441
gen 10442
mp 448 10416 10443
= 1933 132
imp 10445 89
all 10446
imp 10447 89
imp 8081 113
imp 9130 10449
spec 129 589 10435
spec 10450 117 10451
* 638 596
s 10453
= 7 10454
imp 10455 89
all 10456
imp 10457 89
* 1 10454
+ 10459 5
= 767 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10458 10465
imp 10466 89
= 8 767
imp 10468 89
all 10469
imp 10470 89
imp 10467 10471
= 8 800
imp 10473 89
all 10474
imp 10475 89
imp 809 10476
all 10477
= 8 1136
imp 10479 89
all 10480
imp 10481 89
imp 9498 10482
all 10483
all 10484
spec 633 589 1822
spec 10485 272 10486
spec 10478 17 10487
spec 10472 1 10488
mp 8925 10489 1822
mp 10420 10452 10490
mp 10448 10491 1822
mp 441 10444 10492
imp 9013 10334
imp 6574 10494
all 10495
all 10496
imp 10497 89
all 10498
imp 10499 89
spec 10498 1 1822
= 5 272
imp 10502 89
= 742 596
imp 10504 89
all 10505
imp 10506 89
= 589 9611
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 9610 10512
imp 10513 89
= 132 9611
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 9610 10519
imp 10520 89
imp 10514 10521
imp 10507 10522
= 272 8983
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 8981 10528
imp 10529 89
imp 10368 10530
imp 1135 10531
all 10532
spec 10533 5 1822
spec 10523 1 10534
mp 760 10535 1822
* 376 1136
s 10537
= 7 10538
imp 10539 89
all 10540
imp 10541 89
* 1 10538
+ 10543 5
= 1513 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10542 10549
imp 10550 89
imp 10551 10514
imp 10507 10552
imp 9037 10368
imp 1135 10554
all 10555
spec 10556 5 1822
spec 10553 1 10557
mp 760 10558 1822
mp 8990 10559 1822
mp 10043 10536 10560
intro 10561
= 25 589
imp 10563 89
all 10564
imp 10565 89
spec 9133 272 9134
spec 9140 272 9141
mp 870 10568 1822
mp 10566 10567 10569
mp 10503 10570 1822
mp 760 10562 10571
mp 9934 1822 10572
intro 10573
* 6 767
s 10575
= 174 10576
imp 10577 89
all 10578
imp 10579 89
* 1 10576
+ 10581 17
= 132 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
subst 1729 5 272 1822 2804
* 866 800
s 10591
= 7 10592
imp 10593 89
all 10594
imp 10595 89
* 1 10592
+ 10597 5
= 1136 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10596 10603
imp 10604 89
* 1404 767
s 10606
= 7 10607
imp 10608 89
all 10609
imp 10610 89
* 1 10607
+ 10612 5
= 132 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10611 10618
imp 10619 89
= 639 10592
imp 10621 89
all 10622
imp 10623 89
+ 10597 132
= 1136 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
* 1404 1136
s 10633
= 2328 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 272
= 1513 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
= 7 10634
imp 10648 89
all 10649
imp 10650 89
+ 10639 5
= 1513 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 2461
imp 10647 10660
* 3116 1513
s 10662
= 174 10663
imp 10664 89
all 10665
imp 10666 89
* 1 10663
+ 10668 17
= 1939 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10667 10674
imp 10675 89
= 7 10663
imp 10677 89
all 10678
imp 10679 89
+ 10668 5
= 1939 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10680 10686
imp 10687 89
imp 10688 109
imp 10676 10689
all 10690
* 376 1939
s 10692
= 174 10693
imp 10694 89
all 10695
imp 10696 89
* 1 10693
+ 10698 17
= 2029 10699
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 10697 10704
imp 10705 89
= 7 10693
imp 10707 89
all 10708
imp 10709 89
+ 10698 5
= 2029 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10710 10716
imp 10717 89
imp 10718 109
imp 10706 10719
all 10720
all 10721
= 2138 539
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 537 10727
imp 10728 89
= 2138 694
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 693 10734
imp 10735 89
imp 10736 109
imp 10729 10737
all 10738
all 10739
all 10740
spec 707 800 1822
spec 10741 767 10742
spec 10722 272 10743
spec 10691 117 10744
spec 10661 1 10745
mp 10632 10746 1822
mp 10605 10747 1822
subst 10620 117 1 10748 1822
intro 10749
* 6 1136
s 10751
= 174 10752
imp 10753 89
all 10754
imp 10755 89
* 1 10752
+ 10757 17
= 1513 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10756 10763
imp 10764 89
= 1 589
refl 272
law 10767
subst 10766 272 5 10590 10768
subst 10765 5 272 10769 1822
mp 10605 10750 10770
subst 10589 272 5 10590 10771
mp 9934 1822 10772
intro 10773
mp 10503 10574 10774
intro 10775
dne 10776
intro 10777
intro 10778
gen 10779
gen 10780
mp 10275 10501 10781
intro 10782
intro 10783
mp 10297 1822 1822
intro 10785
intro 10786
mp 10299 1822 10787
intro 10788
dne 10789
mp 10297 10784 10790
intro 10791
mp 10293 1822 1822
intro 10793
intro 10794
mp 10299 1822 10795
intro 10796
dne 10797
mp 10293 10792 10798
intro 10799
mp 10300 10800 1822
mp 10500 1822 10801
intro 10802
gen 10803
mp 10302 10493 10804
intro 10805
dne 10806
mp 10278 1822 10807
intro 10808
gen 10809
mp 10254 10271 10810
intro 10811
dne 10812
mp 10252 1822 10813
intro 10814
gen 10815
mp 10169 10245 10816
intro 10817
dne 10818
intro 10819
= 25 173
imp 10821 89
all 10822
imp 10823 89
imp 191 113
imp 10824 10825
spec 129 198 10435
spec 10826 17 10827
spec 107 1 1822
mp 107 10828 10829
mp 500 10830 1822
mp 357 10820 10831
intro 10832
intro 10833
gen 10834
mp 10193 10244 10835
mp 10172 10180 10836
intro 10837
intro 10838
intro 10839
gen 10840
gen 10841
gen 10842
gen 10843
mp 741 10159 10844
intro 10845
+ 547 5
= 10847 272
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 693 10852
imp 10853 89
+ 547 17
= 10855 272
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 537 10860
imp 10861 89
= 742 10280
imp 10863 89
all 10864
imp 10865 89
* 10280 1
+ 10867 117
= 10868 589
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10866 10873
imp 10874 89
= 7 10280
imp 10876 89
all 10877
imp 10878 89
+ 10867 5
= 10880 589
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
imp 10887 1621
imp 10875 10888
* 10307 1
+ 10890 17
= 10891 596
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10311 10896
imp 10897 89
= 7 10307
imp 10899 89
all 10900
imp 10901 89
+ 10890 5
= 10903 596
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
imp 10910 109
imp 10898 10911
all 10912
= 664 767
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 663 10918
imp 10919 89
= 382 767
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 380 10925
imp 10926 89
imp 10927 109
imp 10920 10928
all 10929
all 10930
spec 683 132 1822
spec 10931 257 10932
spec 10913 5 10933
spec 10889 1 10934
+ 10285 5
= 589 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10879 10941
imp 10942 89
imp 10943 10887
* 591 1
+ 10945 5
= 10946 596
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 595 10951
imp 10952 89
imp 605 10953
all 10954
= 767 264
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 262 10960
imp 10961 89
= 396 767
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 262 10967
imp 10968 89
imp 10962 10969
all 10970
all 10971
spec 688 132 1822
spec 10972 117 10973
spec 10955 17 10974
spec 10944 5 10975
mp 546 10976 1822
mp 10862 10935 10977
spec 10944 1 10975
mp 701 10979 1822
mp 10854 10978 10980
intro 10981
intro 10982
gen 10983
gen 10984
gen 10985
gen 10986
gen 10987
mp 708 10846 10988
intro 10989
mp 262 1822 1822
intro 10991
intro 10992
mp 270 1822 10993
intro 10994
dne 10995
mp 262 1822 10996
mp 268 1822 1822
intro 10998
intro 10999
mp 270 1822 11000
intro 11001
dne 11002
spec 10857 1 1822
* 505 5
+ 11005 17
= 11006 1
subst 7764 132 264 1822 7766
= 11006 42
= 547 538
spec 66 258 1822
spec 11010 1 11011
refl 396
law 11013
subst 11009 395 263 11012 11014
subst 11007 264 132 11008 11015
mp 397 11004 11016
intro 11017
mp 10859 1822 11018
intro 11019
gen 11020
mp 267 11003 11021
intro 11022
dne 11023
mp 400 10997 11024
intro 11025
intro 11026
gen 11027
gen 11028
gen 11029
gen 11030
mp 689 10990 11031
intro 11032
imp 650 89
all 11034
+ 645 17
= 646 11036
+ 1 132
= 11038 6824
= 132 117
imp 11039 11040
= 6803 13
= 272 5
imp 11042 11043
all 11044
spec 46 117 1822
spec 11045 17 11046
spec 11041 645 11047
+ 7889 132
= 11049 1
= 589 1
* 640 1
+ 11052 117
+ 7889 117
= 11053 11054
= 742 640
imp 11056 89
all 11057
imp 11058 89
= 639 866
imp 11060 89
all 11061
imp 11062 89
+ 1008 117
= 11064 589
+ 11052 132
= 11066 589
imp 11067 209
imp 11065 11068
imp 11063 11069
= 2328 1404
imp 11071 89
all 11072
imp 11073 89
+ 1156 132
= 11075 596
* 866 1
+ 11077 272
= 11078 596
imp 11079 209
imp 11076 11080
imp 11074 11081
all 11082
= 5427 3116
imp 11084 89
all 11085
imp 11086 89
+ 1405 272
= 11088 767
* 1404 1
+ 11090 17
= 11091 767
imp 11092 209
imp 11089 11093
imp 11087 11094
all 11095
all 11096
= 639 3598
imp 11098 89
all 11099
imp 11100 89
+ 3117 117
= 11102 800
* 3116 1
+ 11104 17
= 11105 800
imp 11106 209
imp 11103 11107
imp 11101 11108
all 11109
all 11110
all 11111
= 646 1136
= 649 1136
imp 11114 209
imp 11113 11115
imp 644 11116
all 11117
all 11118
all 11119
all 11120
spec 658 272 1822
spec 11121 132 11122
spec 11112 17 11123
spec 11097 117 11124
spec 11083 1 11125
spec 11070 5 11126
mp 11059 11127 1822
mp 650 11128 1822
mp 647 11129 1822
mp 113 2937 11130
= 2328 866
imp 11132 89
all 11133
imp 11134 89
= 11049 589
= 11053 589
imp 11137 357
imp 11136 11138
imp 11135 11139
= 5427 1404
imp 11141 89
all 11142
imp 11143 89
+ 1156 272
= 11145 596
+ 11077 132
= 11147 596
imp 11148 209
imp 11146 11149
imp 11144 11150
all 11151
= 5485 3116
imp 11153 89
all 11154
imp 11155 89
+ 1405 589
= 11157 767
imp 11158 11093
imp 11156 11159
all 11160
all 11161
spec 11112 117 11123
spec 11162 17 11163
spec 11152 5 11164
spec 11140 1 11165
mp 644 11166 1822
mp 647 11167 1822
mp 650 11168 1822
mp 209 11131 11169
subst 1729 5 1 11170 2804
subst 1672 1 5 11171 2875
refl 11036
law 11173
subst 11055 5 1 11172 11174
= 1 11064
refl 649
law 11177
subst 11176 649 272 1822 11178
subst 11051 649 11036 11175 11179
subst 11050 272 11036 11180 1822
mp 11037 11048 11181
mp 7533 1822 11182
intro 11183
gen 11184
mp 11035 1822 11185
intro 11186
dne 11187
mp 37 1822 11188
intro 11189
gen 11190
mp 667 1822 11191
intro 11192
dne 11193
intro 11194
mp 675 1822 1822
intro 11196
intro 11197
mp 677 1822 11198
intro 11199
dne 11200
mp 675 11195 11201
intro 11202
mp 380 1822 1822
intro 11204
intro 11205
mp 677 1822 11206
intro 11207
dne 11208
mp 380 11203 11209
intro 11210
mp 678 11211 1822
intro 11212
mp 668 1822 1822
intro 11214
intro 11215
mp 670 1822 11216
intro 11217
dne 11218
mp 668 11213 11219
intro 11220
mp 663 1822 1822
intro 11222
intro 11223
mp 670 1822 11224
intro 11225
dne 11226
mp 663 11221 11227
intro 11228
mp 671 11229 1822
intro 11230
intro 11231
gen 11232
gen 11233
gen 11234
gen 11235
mp 684 11033 11236
intro 11237
s 11049
+ 11239 1
= 11240 11049
imp 11241 89
all 11242
imp 11243 89
spec 186 646 1822
+ 11064 1
= 11246 11049
imp 11247 89
all 11248
imp 11249 89
= 11240 11064
imp 11251 89
all 11252
imp 11253 89
+ 8256 272
s 11255
+ 11256 1
* 866 17
+ 11258 132
= 11257 11259
imp 11260 89
all 11261
imp 11262 89
+ 11259 1
= 11264 5
imp 11265 89
all 11266
imp 11267 89
= 11257 5
imp 11269 89
all 11270
imp 11271 89
imp 11268 11272
imp 11263 11273
* 1404 132
+ 11275 589
s 11276
+ 11277 1
= 11278 17
imp 11279 89
all 11280
imp 11281 89
= 11278 5
imp 11283 89
all 11284
imp 11285 89
imp 113 11286
imp 11282 11287
all 11288
s 646
spec 130 11290 1822
spec 11289 649 11291
spec 11274 646 11292
+ 7889 640
+ 11294 1
= 11295 11064
imp 11296 89
all 11297
imp 11298 89
= 11240 11294
imp 11300 89
all 11301
imp 11302 89
+ 8256 866
= 11257 11304
imp 11305 89
all 11306
imp 11307 89
+ 11304 1
= 11309 5
imp 11310 89
all 11311
imp 11312 89
imp 11313 11272
imp 11308 11314
+ 645 638
spec 11289 11316 11291
spec 11315 649 11317
+ 7889 638
+ 11319 1
= 11320 11294
imp 11321 89
all 11322
imp 11323 89
= 11240 11319
imp 11325 89
all 11326
imp 11327 89
+ 8256 640
= 11257 11329
imp 11330 89
all 11331
imp 11332 89
+ 11329 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
imp 11338 11272
imp 11333 11339
+ 645 376
spec 11289 11341 11291
spec 11340 11316 11342
= 11290 11341
= 11239 1
imp 11345 11272
spec 115 11290 1822
spec 11346 11341 11347
= 1 11319
addS 645 117
law 11350
refl 11341
law 11352
subst 11349 11341 11290 11351 11353
mp 11344 11348 11354
mp 11328 11343 11355
+ 7889 1
= 11357 7889
imp 11358 89
all 11359
imp 11360 89
+ 8256 1
= 11362 8256
imp 11363 89
all 11364
imp 11365 89
= 2328 5
imp 11367 89
all 11368
imp 11369 89
+ 8256 5
= 11334 11371
imp 11372 89
all 11373
imp 11374 89
imp 11370 11375
imp 11366 11376
+ 11275 1
= 11378 11275
imp 11379 89
all 11380
imp 11381 89
+ 11275 17
+ 11383 1
+ 11275 5
= 11384 11385
imp 11386 89
all 11387
imp 11388 89
imp 113 11389
imp 11382 11390
all 11391
+ 9311 1
= 11393 117
imp 11394 89
all 11395
imp 11396 89
+ 9311 17
+ 11398 1
= 11399 140
imp 11400 89
all 11401
imp 11402 89
imp 113 11403
imp 11397 11404
all 11405
all 11406
spec 149 645 1822
spec 11407 645 11408
spec 11392 376 11409
spec 11377 638 11410
spec 97 645 1822
mp 11361 11411 11412
mp 644 11413 1822
mp 11324 11356 11414
mp 11303 11318 11415
+ 1008 1
= 11417 11064
imp 11418 89
all 11419
imp 11420 89
= 11295 1008
imp 11422 89
all 11423
imp 11424 89
= 11309 11258
imp 11426 89
all 11427
imp 11428 89
+ 11258 1
= 11430 5
imp 11431 89
all 11432
imp 11433 89
imp 11434 11313
imp 11429 11435
+ 11275 1404
+ 11437 1
= 11438 17
imp 11439 89
all 11440
imp 11441 89
= 11438 5
imp 11443 89
all 11444
imp 11445 89
imp 113 11446
imp 11442 11447
all 11448
spec 130 11316 1822
spec 11449 648 11450
spec 11436 649 11451
* 640 173
+ 11453 1
= 11454 1008
imp 11455 89
all 11456
imp 11457 89
= 11295 11453
imp 11459 89
all 11460
imp 11461 89
* 866 376
= 11309 11463
imp 11464 89
all 11465
imp 11466 89
+ 11463 1
= 11468 5
imp 11469 89
all 11470
imp 11471 89
imp 11472 11313
imp 11467 11473
* 638 6
spec 11449 11475 11450
spec 11474 648 11476
= 11316 11475
= 11294 1
imp 11479 11313
spec 115 11316 1822
spec 11480 11475 11481
= 1 11453
mulS 638 5
law 11484
refl 11475
law 11486
subst 11483 11475 11316 11485 11487
mp 11478 11482 11488
mp 11462 11477 11489
= 11468 1156
imp 11491 89
all 11492
imp 11493 89
imp 8085 11494
imp 8255 11495
= 5485 1404
imp 11497 89
all 11498
imp 11499 89
* 1404 17
+ 11501 1
= 11502 1405
imp 11503 89
all 11504
imp 11505 89
imp 113 11506
imp 11500 11507
all 11508
= 9211 117
imp 11510 89
all 11511
imp 11512 89
* 3116 17
+ 11514 1
= 11515 153
imp 11516 89
all 11517
imp 11518 89
imp 113 11519
imp 11513 11520
all 11521
all 11522
spec 162 638 1822
spec 11523 638 11524
spec 11509 6 11525
spec 11496 1 11526
mp 8251 11527 8289
mp 191 11528 1822
mp 11458 11490 11529
mp 11425 11452 11530
= 649 649
spec 11419 17 1822
mp 11532 11533 11178
intro 11534
mp 11421 11531 11535
mp 11299 11416 11536
mp 11254 11293 11537
= 649 646
= 11064 1
imp 11540 11268
spec 115 649 1822
spec 11541 646 11542
= 1 11049
refl 646
law 11545
subst 11544 646 272 1822 11546
subst 11540 272 646 11547 1822
mp 11539 11543 11548
mp 11250 11538 11549
mp 11244 11245 11550
intro 11551
imp 209 89
spec 636 1 1822
spec 635 5 11554
mp 11553 11555 1822
mp 191 11552 11556
intro 11557
dne 11558
intro 11559
intro 11560
intro 11561
gen 11562
gen 11563
gen 11564
gen 11565
gen 11566
gen 11567
mp 659 11238 11568
intro 11569
imp 1672 89
spec 215 1 1822
spec 214 5 11572
imp 365 357
spec 211 5 1822
spec 11574 1 11575
mp 205 11576 1822
mp 209 11573 11577
imp 1621 126
spec 115 5 1822
spec 11579 1 11580
subst 1672 1 5 1822 2875
mp 109 11581 11582
mp 113 1822 11583
intro 11584
mp 11571 11578 11585
intro 11586
gen 11587
gen 11588
mp 637 11570 11589
intro 11590
+ 5 263
= 11592 132
spec 10430 263 1822
* 5 505
+ 17 11595
= 11596 1
= 25 42
spec 15 5 1822
spec 11598 263 11599
subst 11597 264 132 11008 11600
mp 11593 11594 11601
intro 11602
mp 10432 1822 11603
intro 11604
gen 11605
mp 267 11003 11606
intro 11607
dne 11608
intro 11609
gen 11610
gen 11611
gen 11612
gen 11613
mp 634 11591 11614
intro 11615
= 7 132
imp 11617 89
all 11618
imp 11619 89
* 6 272
s 11621
* 11622 1
* 10280 17
s 11624
= 11623 11625
imp 11626 89
all 11627
imp 11628 89
imp 11620 11629
all 11630
imp 11631 89
all 11632
imp 209 445
imp 322 11634
all 11635
* 6 589
s 11637
* 11638 1
* 8912 17
s 11640
= 11639 11641
imp 11642 89
all 11643
imp 11644 89
imp 500 11645
all 11646
imp 11647 89
all 11648
imp 11649 89
imp 11636 11650
imp 437 11651
spec 519 17 1822
spec 11652 5 11653
mp 570 11654 1822
mp 577 11655 1822
+ 10285 117
= 5 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 10866 11662
imp 11663 89
imp 776 9934
imp 760 11665
all 11666
all 11667
imp 11668 89
imp 11664 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
s 11005
* 504 272
+ 11676 17
* 11675 11677
+ 272 11678
= 11679 539
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 537 11684
imp 11685 89
* 10307 117
s 11687
* 10306 596
+ 11689 132
* 11688 11690
+ 596 11691
= 11692 598
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 595 11697
imp 11698 89
imp 605 11699
imp 588 11700
all 11701
all 11702
imp 11703 89
imp 11686 11704
imp 11705 89
s 395
* 257 132
+ 11708 5
* 11707 11709
+ 132 11710
spec 11672 11711 1822
= 25 504
imp 11713 89
all 11714
imp 11715 89
imp 126 9139
spec 180 5 1822
spec 11717 257 11718
= 133 504
imp 11720 89
all 11721
imp 11722 89
imp 2465 126
imp 4766 11724
imp 113 712
imp 1437 11726
all 11727
spec 130 5 1822
spec 11728 117 11729
spec 11725 257 11730
mp 4555 11731 1822
+ 8810 1
= 11733 504
imp 11734 89
all 11735
imp 11736 89
= 133 8810
imp 11738 89
all 11739
imp 11740 89
* 51 272
= 1124 11742
imp 11743 89
all 11744
imp 11745 89
+ 11742 1
= 11747 5
imp 11748 89
all 11749
imp 11750 89
imp 11751 2465
imp 11746 11752
imp 113 9743
imp 4607 11754
all 11755
spec 130 117 1822
spec 11756 8382 11757
spec 11753 257 11758
= 117 8382
spec 2466 8382 2467
= 1 8810
spec 56 117 1822
refl 8382
law 11764
subst 11762 8382 117 11763 11765
mp 11760 11761 11766
mp 11741 11759 11767
= 133 132
imp 11769 89
all 11770
imp 11771 89
= 309 376
imp 11773 89
all 11774
imp 11775 89
= 309 638
imp 11777 89
all 11778
imp 11779 89
= 11747 645
imp 11781 89
all 11782
imp 11783 89
imp 2465 11784
imp 11780 11785
= 309 640
imp 11787 89
all 11788
imp 11789 89
+ 7975 1
= 11791 1008
imp 11792 89
all 11793
imp 11794 89
imp 113 11795
imp 11790 11796
all 11797
= 11791 153
imp 11799 89
all 11800
imp 11801 89
imp 113 11802
imp 570 11803
all 11804
all 11805
spec 162 51 1822
spec 11806 173 11807
spec 11798 117 11808
spec 11786 117 11809
spec 313 17 1822
mp 11776 11810 11811
spec 97 117 1822
mp 11772 11812 11813
mp 11737 11768 11814
mp 11723 11732 11815
mp 11716 11719 11816
mp 537 1822 11817
* 1 11709
+ 11819 132
* 11820 258
+ 11821 5
= 11711 11822
spec 11681 11820 1822
s 547
* 11825 11677
+ 272 11826
* 1 11677
+ 11828 272
* 11829 505
+ 11830 17
= 11827 11831
s 10867
* 10279 589
+ 11834 5
* 11833 11835
+ 589 11836
* 1 11835
+ 11838 589
* 11839 10280
+ 11840 5
= 11837 11841
all 11842
s 10890
* 10306 17
+ 11845 5
* 11844 11846
+ 17 11847
* 1 11846
+ 11849 17
* 11850 10307
+ 11851 5
= 11848 11852
all 11853
all 11854
spec 532 257 1822
spec 11855 132 11856
spec 11843 5 11857
spec 11832 1 11858
mp 11823 11824 11859
intro 11860
mp 11683 11818 11861
intro 11862
mp 11686 1822 11863
= 10945 11691
imp 11865 89
all 11866
imp 11867 89
* 9473 1
= 11869 5
imp 11870 89
all 11871
imp 11872 89
+ 767 5
= 11874 9510
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 9509 11879
imp 11880 89
imp 11873 11881
imp 9517 11882
+ 11834 117
* 11625 11884
= 174 9519
imp 11886 89
all 11887
imp 11888 89
+ 9524 17
= 800 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11889 11895
imp 11896 89
* 9519 1
= 11898 5
imp 11899 89
all 11900
imp 11901 89
+ 800 5
= 11903 11890
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 11889 11908
imp 11909 89
imp 11902 11910
imp 11897 11911
all 11912
= 174 10051
imp 11914 89
all 11915
imp 11916 89
+ 10056 17
= 1136 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 11917 11923
imp 11924 89
* 10051 1
= 11926 5
imp 11927 89
all 11928
imp 11929 89
+ 1136 5
= 11931 11918
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11917 11936
imp 11937 89
imp 11930 11938
imp 11925 11939
all 11940
all 11941
= 1513 539
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 537 11947
imp 11948 89
+ 1513 5
= 11950 539
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 537 11955
imp 11956 89
imp 551 11957
imp 11949 11958
all 11959
all 11960
all 11961
spec 565 589 1822
spec 11962 272 11963
spec 11942 5 11964
spec 11913 1 11965
spec 11883 11885 11966
mp 605 11967 1822
= 10945 11688
imp 11969 89
all 11970
imp 11971 89
* 866 596
s 11973
* 11974 132
s 11975
= 11869 11976
imp 11977 89
all 11978
imp 11979 89
* 11976 5
= 11869 11981
imp 11982 89
all 11983
imp 11984 89
imp 11980 11985
= 11898 17
imp 11987 89
all 11988
imp 11989 89
= 11898 69
imp 11991 89
all 11992
imp 11993 89
imp 11990 11994
all 11995
spec 342 11622 1822
spec 11996 11625 11997
spec 11986 11884 11998
= 7 589
imp 12000 89
all 12001
imp 12002 89
* 6 596
s 12004
* 12005 1
= 12006 11976
imp 12007 89
all 12008
imp 12009 89
imp 12003 12010
spec 12011 5 1822
mp 588 12012 1822
mp 11972 11999 12013
mp 11868 11968 12014
intro 12015
intro 12016
gen 12017
gen 12018
mp 11703 11864 12019
intro 12020
mp 11706 11712 12021
intro 12022
mp 11674 1822 12023
intro 12024
gen 12025
mp 11633 11656 12026
intro 12027
dne 12028
intro 12029
intro 12030
intro 12031
gen 12032
gen 12033
gen 12034
gen 12035
mp 629 11616 12036
intro 12037
mp 537 1822 1822
intro 12039
intro 12040
mp 545 1822 12041
intro 12042
dne 12043
mp 537 1822 12044
mp 543 1822 1822
intro 12046
intro 12047
mp 545 1822 12048
intro 12049
dne 12050
+ 589 17
= 12052 11657
imp 12053 89
all 12054
imp 12055 89
= 10867 17
imp 12057 89
all 12058
+ 596 117
+ 10312 132
= 12060 12061
imp 12062 89
all 12063
imp 12064 89
* 8 10280
+ 12066 117
= 12052 12067
spec 12063 8 1822
* 18 10307
+ 12070 132
= 6824 12071
* 5 10280
+ 12073 117
= 1 596
refl 589
law 12076
subst 12075 589 12074 1822 12077
* 17 10307
+ 12079 132
+ 12080 1
= 12081 12071
* 10307 5
= 1 12083
refl 10867
law 12085
subst 12084 10867 17 1822 12086
subst 2628 17 10867 12087 2902
+ 12080 12083
= 12089 1
* 1 5900
* 5 5900
+ 273 117
+ 12092 12093
+ 5 12094
+ 3626 12095
+ 12091 12096
+ 1 12097
= 1 12071
= 12071 1
+ 12092 273
+ 5 12101
+ 3626 12102
+ 12091 12103
+ 1 12104
+ 12105 117
* 272 589
* 5 12107
* 17 12107
+ 12109 7534
+ 17 12110
+ 914 12111
+ 12108 12112
+ 5 12113
+ 12114 132
= 12115 1
+ 12104 117
+ 1 12117
+ 12113 132
+ 5 12119
= 12120 8
= 12119 1
+ 12103 117
+ 12091 12123
+ 12112 132
+ 12108 12125
+ 12108 1
= 12126 12127
= 12125 1
+ 12102 117
+ 3626 12130
+ 12111 132
+ 914 12132
+ 914 1
= 12133 12134
= 12132 1
+ 12101 117
+ 5 12137
+ 12110 132
+ 17 12139
= 12140 25
+ 12110 1
+ 7534 1
+ 12109 12143
= 12142 12144
* 589 596
* 117 12146
+ 12147 5
+ 12148 1
+ 12147 8
= 12149 12150
all 12151
spec 23 12092 1822
spec 12152 273 12153
spec 12145 117 12154
refl 12138
law 12156
subst 12141 12137 12094 12155 12157
+ 12111 1
+ 17 12142
= 12159 12160
+ 117 8
= 164 12162
all 12163
spec 23 5 1822
spec 12164 12101 12165
spec 12161 117 12166
subst 12136 12138 12095 12158 12167
refl 12131
law 12169
subst 12135 12130 12095 12168 12170
+ 12112 1
+ 914 12159
= 12172 12173
+ 5256 5
+ 12175 1
+ 5256 8
= 12176 12177
all 12178
spec 23 3626 1822
spec 12179 12102 12180
spec 12174 117 12181
subst 12129 12131 12096 12171 12182
refl 12124
law 12184
subst 12128 12123 12096 12183 12185
+ 12113 1
+ 12108 12172
= 12187 12188
* 17 12146
+ 12190 5
+ 12191 1
+ 12190 8
= 12192 12193
all 12194
spec 23 12091 1822
spec 12195 12103 12196
spec 12189 117 12197
subst 12122 12124 12097 12186 12198
refl 12118
law 12200
subst 12121 12117 12097 12199 12201
+ 12114 1
+ 5 12187
= 12203 12204
spec 23 1 1822
spec 22 12104 12206
spec 12205 117 12207
subst 12116 12118 12098 12202 12208
= 12071 11038
= 12070 1
+ 5900 272
+ 51 12212
* 13 12213
+ 5 17
+ 12107 589
+ 51 12216
* 12215 12217
= 12218 1
+ 12091 3626
+ 1 12220
+ 12221 12102
+ 12108 914
+ 5 12223
+ 12224 12111
= 12225 1
+ 12220 12102
+ 1 12227
+ 12223 12111
+ 5 12229
= 12230 8
+ 12223 1
+ 12108 12134
= 12232 12233
spec 12195 3626 12196
spec 12234 12102 12235
refl 12228
law 12237
subst 12231 12227 12104 12236 12238
+ 12224 1
+ 5 12232
= 12240 12241
spec 22 12220 12206
spec 12242 12102 12243
subst 12226 12228 12105 12239 12244
* 1 12213
* 5 12213
+ 12246 12247
* 5 12217
* 17 12217
+ 12249 12250
= 12251 1
+ 12221 12247
+ 12224 12250
= 12254 12240
= 12250 1
* 5 12212
+ 1773 12257
* 17 51
* 17 12216
+ 12259 12260
= 12261 1
+ 5 12257
+ 17 12260
= 12264 25
+ 12107 1
* 17 12266
+ 12109 70
= 12267 12268
* 117 8
+ 153 331
= 12270 12271
all 12272
spec 74 5 1822
spec 12273 5900 12274
spec 12269 272 12275
refl 12263
law 12277
subst 12265 12257 12101 12276 12278
+ 1 12260
= 12261 12280
refl 12258
law 12282
subst 12281 1773 5 6536 12283
subst 12262 12263 12102 12279 12284
* 17 309
+ 12259 70
= 12286 12287
spec 12273 51 12274
spec 12288 12212 12289
subst 12256 12258 12102 12285 12290
refl 12253
law 12292
subst 12255 12247 12102 12291 12293
+ 1 12250
= 12251 12295
= 12249 1
* 1 12212
+ 52 12298
* 5 12216
+ 1773 12300
= 12301 1
+ 1 12298
+ 5 12300
= 12304 8
* 5 12266
+ 12108 59
= 12306 12307
spec 74 1 1822
spec 73 5900 12309
spec 12308 272 12310
refl 12303
law 12312
subst 12305 12298 12220 12311 12313
+ 1 12300
= 12301 12315
refl 12299
law 12317
subst 12316 52 1 2889 12318
subst 12302 12303 12221 12314 12319
* 5 309
+ 1773 59
= 12321 12322
spec 73 51 12309
spec 12323 12212 12324
subst 12297 12299 12221 12320 12325
refl 12248
law 12327
subst 12296 12246 12221 12326 12328
subst 12252 12253 12222 12294 12329
* 12215 1
+ 59 70
= 12331 12332
spec 80 1 1822
spec 79 5 12334
spec 12333 12213 12335
subst 12219 12248 12222 12330 12336
subst 12219 12222 12105 12245 12337
* 13 10280
* 12215 10307
= 12340 12331
= 10307 1
+ 12212 51
+ 12216 51
= 12344 1
+ 51 272
+ 5900 12346
+ 12107 309
+ 51 12266
= 12348 12349
+ 12146 8
+ 12146 1
+ 5 12352
= 12351 12353
all 12354
spec 34 5900 1822
spec 12355 51 12356
spec 12350 272 12357
+ 5900 6867
+ 589 51
+ 12107 12360
= 12361 12266
+ 1 589
= 1505 12363
spec 15 272 1822
spec 12364 51 12365
refl 12359
law 12367
subst 12362 6867 12346 12366 12368
+ 12216 1
+ 12107 1505
= 12370 12371
+ 12146 5
+ 12373 1
= 12374 12351
all 12375
spec 23 5900 1822
spec 12376 272 12377
spec 12372 51 12378
subst 12345 12359 12347 12369 12379
subst 12345 12347 12213 12358 12380
s 12212
= 1 12344
+ 12212 0
s 12384
+ 12216 0
s 12386
= 12387 198
add0 12212
law 12389
refl 12385
law 12391
subst 12388 12384 12212 12390 12392
addS 12212 0
law 12394
subst 12345 12385 12382 12393 12395
refl 12343
law 12397
subst 12383 12343 12382 12396 12398
= 10307 198
= 10306 1
* 6853 272
* 12346 589
= 12403 1
+ 272 5900
spec 12364 5900 12365
+ 11742 5900
* 51 589
+ 12408 12107
+ 1 12107
= 12409 12410
spec 56 272 1822
refl 12407
law 12413
subst 12411 11742 272 12412 12414
* 12346 1
+ 55 1196
= 12416 12417
+ 51 5
* 12419 1
+ 55 59
= 12420 12421
all 12422
spec 80 51 1822
spec 12423 132 12424
spec 12418 272 12425
subst 12404 12407 12405 12415 12426
subst 12404 12405 12212 12406 12427
= 10306 4087
= 640 1
= 1 6867
= 6867 1
+ 132 0
s 12433
= 6447 198
add0 132
law 12436
refl 12434
law 12438
subst 12435 12433 132 12437 12439
addS 132 0
law 12441
subst 12432 12434 638 12440 12442
refl 6865
law 12444
subst 12431 6865 638 12443 12445
subst 12430 6865 6853 6870 12446
refl 10279
law 12448
subst 12429 638 6853 12447 12449
subst 12401 12402 12212 12428 12450
refl 10280
law 12452
subst 12400 10279 12212 12451 12453
subst 12342 12382 12343 12399 12454
subst 12342 12343 12213 12381 12455
refl 12339
law 12457
subst 12341 10280 12213 12456 12458
= 12070 10312
spec 11598 1 11599
refl 12066
law 12462
subst 12460 8 13 12461 12463
subst 12211 12339 12214 12459 12464
subst 12211 12214 12105 12338 12465
refl 12067
law 12467
subst 12210 12066 12105 12466 12468
subst 12100 12106 12098 12209 12469
subst 12099 12067 12098 12470 12468
+ 12095 12221
+ 7534 132
+ 12109 12473
+ 17 12474
+ 12475 12224
= 12476 1
+ 3626 12094
+ 12091 12478
+ 1 12479
+ 5 12480
+ 914 12474
+ 12108 12482
+ 5 12483
+ 17 12484
= 12485 1
+ 5 12479
+ 1 12487
+ 17 12483
+ 5 12489
= 12490 8
= 12489 1
+ 5 12478
+ 12091 12493
+ 17 12482
+ 12108 12495
= 12496 12127
+ 17 12134
+ 914 25
= 12498 12499
+ 5 118
= 12162 12501
all 12502
spec 34 5 1822
spec 12503 3626 12504
spec 12500 12094 12505
refl 12494
law 12507
subst 12497 12493 12096 12506 12508
+ 17 12127
+ 12108 25
= 12510 12511
spec 12503 12091 12504
spec 12512 12478 12513
subst 12492 12494 12097 12509 12514
refl 12488
law 12516
subst 12491 12487 12097 12515 12517
spec 12503 1 12504
spec 32 12479 12519
subst 12486 12488 12098 12518 12520
+ 12094 12221
+ 5 12522
+ 12474 12224
+ 17 12524
= 12525 25
= 12524 1
+ 3626 12093
+ 12091 12528
+ 1 12529
+ 12092 12530
+ 914 12473
+ 12108 12532
+ 5 12533
+ 12109 12534
= 12535 1
+ 12092 12529
+ 1 12537
+ 12109 12533
+ 5 12539
= 12540 8
= 12539 1
+ 12092 12528
+ 12091 12543
+ 12109 12532
+ 12108 12545
= 12546 12127
+ 12109 12134
+ 12109 1
+ 914 12549
= 12548 12550
+ 12147 1
+ 5 12552
= 12150 12553
all 12554
spec 34 12092 1822
spec 12555 3626 12556
spec 12551 12093 12557
refl 12544
law 12559
subst 12547 12543 12478 12558 12560
+ 12109 12127
+ 12108 12549
= 12562 12563
spec 12555 12091 12556
spec 12564 12528 12565
subst 12542 12544 12479 12561 12566
refl 12538
law 12568
subst 12541 12537 12479 12567 12569
+ 12109 8
+ 5 12549
= 12571 12572
spec 12555 1 12556
spec 12573 12529 12574
subst 12536 12538 12480 12570 12575
+ 12093 12221
+ 12092 12577
+ 12473 12224
+ 12109 12579
= 12580 12549
= 12579 1
+ 3626 117
+ 12091 12583
+ 1 12584
+ 273 12585
+ 914 132
+ 12108 12587
+ 5 12588
+ 7534 12589
= 12590 1
+ 273 12584
+ 1 12592
+ 7534 12588
+ 5 12594
= 12595 8
= 12594 1
+ 273 12583
+ 12091 12598
+ 7534 12587
+ 12108 12600
= 12601 12127
+ 7534 12134
+ 914 12143
= 12603 12604
+ 8532 8
+ 8532 1
+ 5 12607
= 12606 12608
all 12609
spec 34 273 1822
spec 12610 3626 12611
spec 12605 117 12612
refl 12599
law 12614
subst 12602 12598 12528 12613 12615
+ 7534 12127
+ 12108 12143
= 12617 12618
spec 12610 12091 12611
spec 12619 12583 12620
subst 12597 12599 12529 12616 12621
refl 12593
law 12623
subst 12596 12592 12529 12622 12624
+ 7534 8
+ 5 12143
= 12626 12627
spec 12610 1 12611
spec 12628 12584 12629
subst 12591 12593 12530 12625 12630
+ 117 12221
+ 273 12632
+ 132 12224
+ 7534 12634
= 12635 12143
= 12634 1
+ 117 12220
+ 1 12638
+ 132 12223
+ 5 12640
= 12641 8
= 12640 1
+ 117 3626
+ 12091 12644
+ 132 914
+ 12108 12646
= 12647 12127
= 133 11038
spec 15 117 1822
spec 12649 3626 12650
refl 12645
law 12652
subst 12648 12644 12583 12651 12653
+ 132 12127
+ 12108 133
= 12655 12656
+ 272 8
+ 5 1124
= 12658 12659
all 12660
spec 34 117 1822
spec 12661 12091 12662
spec 12657 3626 12663
subst 12643 12645 12584 12654 12664
refl 12639
law 12666
subst 12642 12638 12584 12665 12667
spec 12661 1 12662
spec 6860 12220 12669
subst 12637 12639 12585 12668 12670
refl 12633
law 12672
subst 12636 12632 12585 12671 12673
+ 12473 1
+ 7534 133
= 12675 12676
+ 8532 5
+ 12678 1
= 12679 12606
all 12680
spec 23 273 1822
spec 12681 117 12682
spec 12677 12221 12683
subst 12582 12633 12586 12674 12684
subst 12582 12586 12530 12631 12685
refl 12578
law 12687
subst 12581 12577 12530 12686 12688
+ 12474 1
+ 12109 12675
= 12690 12691
spec 12152 12093 12153
spec 12692 12221 12693
subst 12527 12578 12531 12689 12694
subst 12527 12531 12480 12576 12695
refl 12523
law 12697
subst 12526 12522 12480 12696 12698
+ 12475 1
+ 17 12690
= 12700 12701
spec 12164 12094 12165
spec 12702 12221 12703
subst 12477 12523 12481 12699 12704
subst 12477 12481 12098 12521 12705
+ 12095 10867
+ 12475 12083
= 12708 12700
= 12083 1
* 12213 1
* 12217 5
= 12712 1
* 12212 1
+ 55 12714
* 12216 5
+ 238 12716
= 12717 1
+ 1 12714
+ 5 12716
= 12720 8
= 12716 1
+ 5946 1196
* 12107 5
+ 12724 7140
= 12725 1
+ 12091 1196
+ 12108 7140
= 12728 12127
= 1556 4087
spec 66 272 1822
spec 12730 1 12731
refl 12727
law 12733
subst 12729 1196 3626 12732 12734
+ 1 7140
= 12725 12736
= 12724 1
* 132 3626
* 272 914
= 12740 1
* 3166 272
* 273 1
* 5 1196
= 12743 12744
spec 85 132 6734
spec 12745 272 12746
* 1102 272
* 5929 589
= 12749 4087
spec 4523 1 4524
refl 12748
law 12752
subst 12750 1102 3166 12751 12753
= 1 12749
spec 7144 1 7145
spec 5932 272 12756
subst 12755 12748 12739 12757 12753
subst 12741 12748 12742 12754 12758
subst 12741 12742 12091 12747 12759
* 272 7140
= 12761 1196
refl 5947
law 12763
subst 12762 1196 3626 12732 12764
* 12107 1
* 272 1556
= 12766 12767
spec 7144 272 7145
spec 12768 1 12769
subst 12738 5947 12739 12765 12770
subst 12738 12739 12091 12760 12771
refl 12723
law 12773
subst 12737 5946 12091 12772 12774
subst 12726 12727 12220 12735 12775
* 12216 1
+ 12766 1556
= 12777 12778
* 12373 1
* 12146 1
+ 12781 59
= 12780 12782
all 12783
spec 80 5900 1822
spec 12784 272 12785
spec 12779 1 12786
subst 12722 12723 12220 12776 12787
refl 12719
law 12789
subst 12721 12714 12220 12788 12790
+ 1 12716
= 12717 12792
refl 12715
law 12794
subst 12793 55 1 2810 12795
subst 12718 12719 12221 12791 12796
* 12217 1
+ 55 12777
= 12798 12799
spec 12423 12212 12424
spec 12800 1 12801
subst 12713 12715 12221 12797 12802
= 12083 64
subst 12804 10280 12213 12456 12086
subst 12710 12711 12221 12803 12805
refl 12707
law 12807
subst 12709 10867 12221 12806 12808
+ 1 12083
= 12089 12810
= 12080 1
= 12080 11038
= 12079 1
= 12079 70
refl 12073
law 12816
subst 12815 10280 12213 12456 12817
subst 12814 12247 12102 12291 12818
refl 12074
law 12820
subst 12813 12073 12102 12819 12821
subst 12812 12130 12095 12168 12822
+ 12074 10867
refl 12824
law 12825
subst 12811 12074 12095 12823 12826
subst 12090 12707 12472 12809 12827
subst 12090 12472 12098 12706 12828
subst 12090 12098 12067 12471 12829
subst 12082 10867 17 12088 12830
subst 12072 12074 589 12078 12831
mp 12068 12069 12832
intro 12833
mp 12065 1822 12834
intro 12835
gen 12836
mp 12059 1822 12837
intro 12838
dne 12839
mp 12056 1822 12840
intro 12841
gen 12842
mp 542 12051 12843
intro 12844
dne 12845
mp 556 12045 12846
intro 12847
intro 12848
intro 12849
gen 12850
gen 12851
gen 12852
gen 12853
gen 12854
mp 566 12038 12855
intro 12856
+ 5888 17
* 743 12858
+ 117 12859
= 12860 1
* 1 5906
* 1 3836
* 117 117
* 17 12864
* 1 12865
+ 17 3836
+ 5 12867
+ 12866 12868
+ 12863 12869
+ 12862 12870
+ 64 12871
* 5 12858
+ 12873 117
* 12874 638
+ 12875 17
= 1 12876
= 12876 1
+ 12866 12867
+ 12863 12879
+ 12862 12880
+ 64 12881
+ 12882 5
* 5 5890
* 132 132
* 117 12885
* 5 12886
+ 117 5896
+ 12887 12888
+ 5897 12889
+ 12884 12890
+ 3828 12891
+ 12892 17
= 12893 1
+ 12881 5
+ 64 12895
+ 12891 17
+ 3828 12897
+ 3828 1
= 12898 12899
= 12897 1
+ 12880 5
+ 12862 12902
+ 12890 17
+ 12884 12904
+ 12884 1
= 12905 12906
= 12904 1
+ 12879 5
+ 12863 12909
+ 12889 17
+ 5897 12911
+ 5897 1
= 12912 12913
= 12911 1
+ 12867 5
+ 12866 12916
+ 12888 17
+ 12887 12918
+ 12887 1
= 12919 12920
= 12918 1
+ 5 3836
+ 17 12923
+ 117 25
+ 17 118
= 12925 12926
spec 6861 5 6862
spec 12927 3836 12928
+ 3836 5
+ 17 12930
+ 5896 17
+ 117 12932
= 12933 118
+ 5896 1
+ 1 5896
= 12935 12936
spec 15 3836 1822
spec 12937 5 12938
refl 12931
law 12940
subst 12934 12930 12923 12939 12941
+ 12888 1
+ 117 12935
= 12943 12944
spec 6880 3836 6881
spec 12945 5 12946
subst 12922 12931 12924 12942 12947
subst 12922 12924 12868 12929 12948
refl 12917
law 12950
subst 12921 12916 12868 12949 12951
+ 12889 1
+ 12887 12943
= 12953 12954
* 272 272
* 132 12956
* 17 12957
+ 12958 5
+ 12959 1
+ 12958 8
= 12960 12961
all 12962
spec 23 12866 1822
spec 12963 12867 12964
spec 12955 5 12965
subst 12915 12917 12869 12952 12966
refl 12910
law 12968
subst 12914 12909 12869 12967 12969
+ 12890 1
+ 5897 12953
= 12971 12972
* 17 5900
+ 12974 5
+ 12975 1
+ 12974 8
= 12976 12977
all 12978
spec 23 12863 1822
spec 12979 12879 12980
spec 12973 5 12981
subst 12908 12910 12870 12970 12982
refl 12903
law 12984
subst 12907 12902 12870 12983 12985
+ 12891 1
+ 12884 12971
= 12987 12988
* 17 874
+ 12990 5
+ 12991 1
+ 12990 8
= 12992 12993
all 12994
spec 23 12862 1822
spec 12995 12880 12996
spec 12989 5 12997
subst 12901 12903 12871 12986 12998
refl 12896
law 13000
subst 12900 12895 12871 12999 13001
+ 12892 1
+ 3828 12987
= 13003 13004
+ 12930 1
+ 3836 8
= 13006 13007
all 13008
spec 23 64 1822
spec 13009 12881 13010
spec 13005 5 13011
subst 12894 12896 12872 13002 13012
= 12876 42
= 12875 1
+ 12863 17
+ 64 13016
* 13017 6797
+ 5897 117
+ 3828 13019
* 13020 6853
= 13021 1
+ 64 12862
+ 13023 12880
+ 3828 12884
+ 13025 1
+ 3828 12906
= 13026 13027
spec 13009 12862 13010
spec 13028 12880 13029
* 64 6797
* 13016 6797
+ 13031 13032
* 3828 6853
* 13019 6853
+ 13034 13035
= 13036 1
+ 13023 13032
+ 13025 13035
= 13039 13026
= 13035 1
+ 12863 12866
+ 13042 12867
+ 5897 12887
+ 13044 1
+ 5897 12920
= 13045 13046
spec 12979 12866 12980
spec 13047 12867 13048
* 12863 6797
* 17 6797
+ 13050 13051
* 5897 6853
* 117 6853
+ 13053 13054
= 13055 1
+ 13042 13051
+ 13044 13054
= 13058 13045
= 13054 1
+ 12259 3836
+ 2571 5896
= 13062 12936
spec 53 17 1822
refl 13061
law 13065
subst 13063 12259 17 13064 13066
* 117 309
+ 2571 331
= 13068 13069
* 132 8
+ 3033 1102
= 13071 13072
all 13073
spec 74 17 1822
spec 13074 51 13075
spec 13070 117 13076
subst 13060 13061 12867 13067 13077
refl 13057
law 13079
subst 13059 13051 12867 13078 13080
+ 1 13054
= 13055 13082
= 13053 1
* 12863 51
* 12863 117
+ 13085 13086
* 5897 51
* 5897 132
+ 13088 13089
= 13090 1
+ 12863 13086
+ 5897 13089
= 13093 12913
= 13089 1
* 3836 117
* 1 13096
* 5896 132
* 5 13098
= 13099 59
* 5896 1
* 117 1102
= 13101 13102
all 6745
spec 86 17 1822
spec 13104 117 13105
spec 13103 117 13106
refl 13097
law 13108
subst 13100 13096 12865 13107 13109
* 5897 1
* 5 13101
= 13111 13112
spec 85 3836 6734
spec 13113 117 13114
subst 13095 13097 12866 13110 13115
refl 13092
law 13117
subst 13094 13086 12866 13116 13118
+ 1 13089
= 13090 13120
spec 53 12863 1822
refl 13087
law 13123
subst 13121 13085 12863 13122 13124
subst 13091 13092 13042 13119 13125
* 5897 309
+ 13088 13111
= 13127 13128
* 12974 8
* 12974 5
* 12974 1
+ 13131 13132
= 13130 13133
all 13134
spec 74 12863 1822
spec 13135 51 13136
spec 13129 117 13137
subst 13084 13087 13042 13126 13138
refl 13052
law 13140
subst 13083 13050 13042 13139 13141
subst 13056 13057 13043 13081 13142
* 13019 1
+ 13111 331
= 13144 13145
* 12975 1
+ 13132 59
= 13147 13148
all 13149
spec 80 12863 1822
spec 13150 17 13151
spec 13146 6797 13152
subst 13041 13052 13043 13143 13153
subst 13041 13043 12880 13049 13154
refl 13038
law 13156
subst 13040 13032 12880 13155 13157
+ 1 13035
= 13036 13159
= 13034 1
* 64 51
* 64 117
+ 13162 13163
* 3828 51
* 3828 132
+ 13165 13166
= 13167 1
+ 64 13163
+ 3828 13166
= 13170 12899
* 3828 1
* 5 70
= 13172 13173
spec 85 5 6734
spec 13174 117 13175
refl 13169
law 13177
subst 13171 13163 12862 13176 13178
+ 1 13166
= 13167 13180
spec 53 64 1822
refl 13164
law 13183
subst 13181 13162 64 13182 13184
subst 13168 13169 13023 13179 13185
* 3828 309
+ 13165 13172
= 13187 13188
* 3836 8
* 3836 5
* 3836 1
+ 13191 13192
= 13190 13193
all 13194
spec 74 64 1822
spec 13195 51 13196
spec 13189 117 13197
subst 13161 13164 13023 13186 13198
refl 13033
law 13200
subst 13160 13031 13023 13199 13201
subst 13037 13038 13024 13158 13202
* 13020 1
+ 13172 13144
= 13204 13205
* 12930 1
+ 13192 59
= 13207 13208
all 13209
spec 80 64 1822
spec 13210 13016 13211
spec 13206 6797 13212
subst 13022 13033 13024 13203 13213
subst 13022 13024 12882 13030 13214
* 13017 376
* 13020 638
= 13217 13204
= 638 1
spec 12649 51 12650
= 1 6865
= 6865 1
= 12434 198
add0 117
law 13224
refl 6832
law 13226
subst 13223 6553 117 13225 13227
addS 117 0
law 13229
subst 13222 6832 376 13228 13230
refl 6828
law 13232
subst 13221 6828 376 13231 13233
subst 13219 6828 6797 13220 13234
refl 13216
law 13236
subst 13218 376 6797 13235 13237
* 1 638
= 12875 13239
= 12874 1
+ 64 12863
+ 13242 17
+ 3828 5897
+ 13244 1
+ 3828 12913
= 13245 13246
spec 13009 12863 13010
spec 13247 17 13248
= 12874 6824
= 12873 1
* 1 12923
* 5 25
+ 3828 59
= 13253 13254
spec 73 5 12309
spec 13255 3836 13256
= 12873 59
= 12858 1
= 12858 42
spec 5920 17 5921
refl 522
law 13262
subst 13260 426 3836 13261 13263
subst 13259 12930 12923 12939 13264
refl 525
law 13266
subst 13258 522 12923 13265 13267
subst 13251 13252 13242 13257 13268
refl 526
law 13270
subst 13250 525 13242 13269 13271
subst 13241 13243 13017 13249 13272
refl 527
law 13274
subst 13240 526 13017 13273 13275
subst 13015 13216 13018 13238 13276
subst 13015 13018 12882 13215 13277
refl 528
law 13279
subst 13014 527 12882 13278 13280
subst 12878 12883 12872 13013 13281
subst 12877 528 12872 13282 13280
+ 12866 12923
+ 12863 13284
+ 12862 13285
+ 64 13286
+ 17 13287
+ 17 5896
+ 12887 13289
+ 5897 13290
+ 12884 13291
+ 3828 13292
+ 117 13293
= 13294 1
+ 17 13286
+ 64 13296
+ 117 13292
+ 3828 13298
= 13299 12899
= 13298 1
+ 17 13285
+ 12862 13302
+ 117 13291
+ 12884 13304
= 13305 12906
= 13304 1
+ 17 13284
+ 12863 13308
+ 117 13290
+ 5897 13310
= 13311 12913
= 13310 1
+ 12866 12924
+ 117 13289
+ 12887 13315
= 13316 12920
refl 13314
law 13318
subst 13317 12924 12868 12929 13319
+ 117 12920
+ 12887 118
= 13321 13322
spec 6861 12866 6862
spec 13323 12923 13324
subst 13313 13314 12869 13320 13325
refl 13309
law 13327
subst 13312 13308 12869 13326 13328
+ 117 12913
+ 5897 118
= 13330 13331
spec 6861 12863 6862
spec 13332 13284 13333
subst 13307 13309 12870 13329 13334
refl 13303
law 13336
subst 13306 13302 12870 13335 13337
+ 117 12906
+ 12884 118
= 13339 13340
spec 6861 12862 6862
spec 13341 13285 13342
subst 13301 13303 12871 13338 13343
refl 13297
law 13345
subst 13300 13296 12871 13344 13346
+ 117 12899
+ 3828 118
= 13348 13349
spec 6861 64 6862
spec 13350 13286 13351
subst 13295 13297 12872 13347 13352
= 12860 118
= 12859 1
+ 1 1035
+ 51 13356
* 13357 12923
+ 5 3824
+ 51 13359
* 13360 13289
= 13361 1
+ 12862 13042
+ 64 13363
+ 12923 13364
+ 12884 13044
+ 3828 13366
+ 13289 13367
= 13368 1
+ 12866 3836
+ 12863 13370
+ 12862 13371
+ 64 13372
+ 5 13373
+ 12887 5896
+ 5897 13375
+ 12884 13376
+ 3828 13377
+ 17 13378
= 13379 1
+ 5 13372
+ 64 13381
+ 17 13377
+ 3828 13383
= 13384 12899
= 13383 1
+ 5 13371
+ 12862 13387
+ 17 13376
+ 12884 13389
= 13390 12906
= 13389 1
+ 5 13370
+ 12863 13393
+ 17 13375
+ 5897 13395
= 13396 12913
+ 17 12920
+ 12887 25
= 13398 13399
spec 12503 12866 12504
spec 13400 3836 13401
refl 13394
law 13403
subst 13397 13393 13284 13402 13404
+ 17 12913
+ 5897 25
= 13406 13407
spec 12503 12863 12504
spec 13408 13370 13409
subst 13392 13394 13285 13405 13410
refl 13388
law 13412
subst 13391 13387 13285 13411 13413
+ 17 12906
+ 12884 25
= 13415 13416
spec 12503 12862 12504
spec 13417 13371 13418
subst 13386 13388 13286 13414 13419
refl 13382
law 13421
subst 13385 13381 13286 13420 13422
+ 17 12899
+ 3828 25
= 13424 13425
spec 12503 64 12504
spec 13426 13372 13427
subst 13380 13382 13287 13423 13428
+ 3836 13364
+ 5 13430
+ 5896 13367
+ 17 13432
= 13433 25
= 13432 1
+ 3836 13363
+ 64 13436
+ 5896 13366
+ 3828 13438
= 13439 12899
= 13438 1
+ 3836 13042
+ 12862 13442
+ 5896 13044
+ 12884 13444
= 13445 12906
= 13444 1
+ 3836 12866
+ 12863 13448
+ 5896 12887
+ 5897 13450
= 13451 12913
spec 12937 12866 12938
refl 13449
law 13454
subst 13452 13448 13370 13453 13455
+ 5896 12913
+ 5897 12935
= 13457 13458
+ 5900 8
+ 5900 1
+ 5 13461
= 13460 13462
all 13463
spec 34 3836 1822
spec 13464 12863 13465
spec 13459 12866 13466
subst 13447 13449 13371 13456 13467
refl 13443
law 13469
subst 13446 13442 13371 13468 13470
+ 5896 12906
+ 12884 12935
= 13472 13473
spec 13464 12862 13465
spec 13474 13042 13475
subst 13441 13443 13372 13471 13476
refl 13437
law 13478
subst 13440 13436 13372 13477 13479
+ 5896 12899
+ 3828 12935
= 13481 13482
spec 13464 64 13465
spec 13483 13363 13484
subst 13435 13437 13373 13480 13485
refl 13431
law 13487
subst 13434 13430 13373 13486 13488
+ 13289 1
+ 17 12935
= 13490 13491
spec 12164 3836 12165
spec 13492 13364 13493
subst 13369 13431 13374 13489 13494
subst 13369 13374 13287 13429 13495
* 51 12923
* 13356 12923
+ 13497 13498
* 51 13289
* 13359 13289
+ 13500 13501
= 13502 1
+ 12923 13498
+ 13289 13501
= 13505 13490
= 13501 1
+ 12862 12866
+ 13242 13508
+ 12884 12887
+ 13244 13510
= 13511 1
+ 12863 13508
+ 64 13513
+ 5897 13510
+ 3828 13515
= 13516 12899
+ 5897 12906
+ 12884 12913
= 13518 13519
+ 12974 1
+ 5 13521
= 12977 13522
all 13523
spec 34 12863 1822
spec 13524 12862 13525
spec 13520 12866 13526
refl 13514
law 13528
subst 13517 13513 13363 13527 13529
spec 13247 13508 13248
subst 13512 13514 13364 13530 13531
* 1035 12923
+ 13252 13533
* 5 13289
* 3824 13289
+ 13535 13536
= 13537 1
+ 13242 13533
+ 13244 13536
= 13540 13245
= 13536 1
* 1035 5
* 1035 3836
+ 13543 13544
* 3824 17
* 3824 5896
+ 13546 13547
= 13548 1
+ 12862 13544
+ 12884 13547
= 13551 12906
= 13547 1
* 117 3836
* 1 13554
* 132 5896
* 5 13556
= 13557 59
= 13556 1
* 426 117
* 5888 132
= 13561 3166
refl 13560
law 13563
subst 13562 426 3836 13261 13564
= 1 13561
* 5888 1
* 132 331
= 13567 13568
spec 5933 17 5934
spec 13569 117 13570
subst 13566 13560 13554 13571 13564
subst 13559 13560 13096 13565 13572
subst 13559 13096 12865 13107 13573
refl 13555
law 13575
subst 13558 13554 12865 13574 13576
spec 6733 3836 6735
subst 13553 13555 12866 13577 13578
refl 13550
law 13580
subst 13552 13544 12866 13579 13581
+ 1 13547
= 13548 13583
= 13546 1
* 1 153
* 5 151
= 13587 59
refl 13586
law 13589
subst 13588 153 5906 5922 13590
spec 6733 5 6735
subst 13585 13586 12862 13591 13592
refl 13545
law 13594
subst 13584 13543 12862 13593 13595
subst 13549 13550 13508 13582 13596
* 3824 25
+ 13546 6731
= 13598 13599
* 3825 8
* 3825 5
* 3825 1
+ 13602 13603
= 13601 13604
all 13605
spec 74 1035 1822
spec 13606 5 13607
spec 13600 3836 13608
subst 13542 13545 13508 13597 13609
refl 13539
law 13611
subst 13541 13533 13508 13610 13612
+ 1 13536
= 13537 13614
refl 13534
law 13616
subst 13615 13252 13242 13257 13617
subst 13538 13539 13509 13613 13618
* 13359 1
+ 59 6731
= 13620 13621
spec 79 1035 12334
spec 13622 12923 13623
subst 13507 13534 13509 13619 13624
subst 13507 13509 13364 13532 13625
refl 13504
law 13627
subst 13506 13498 13364 13626 13628
+ 1 13501
= 13502 13630
= 13500 1
* 51 3836
+ 238 13633
* 51 5896
+ 7975 13635
= 13636 1
+ 5 13633
+ 17 13635
= 13639 25
spec 56 3836 1822
refl 13638
law 13642
subst 13640 13633 3836 13641 13643
+ 1 13635
= 13636 13645
spec 56 5 1822
refl 13634
law 13648
subst 13646 238 5 13647 13649
subst 13637 13638 12923 13644 13650
* 51 25
+ 7975 55
= 13652 13653
* 51 8
+ 238 55
= 13655 13656
all 13657
spec 74 51 1822
spec 13658 5 13659
spec 13654 3836 13660
subst 13632 13634 12923 13651 13661
refl 13499
law 13663
subst 13631 13497 12923 13662 13664
subst 13503 13504 13365 13629 13665
* 13360 1
+ 55 13620
= 13667 13668
spec 12423 13356 12424
spec 13669 12923 13670
subst 13362 13499 13365 13666 13671
subst 13362 13365 13287 13496 13672
* 13357 522
* 13360 12858
= 13675 13667
refl 13674
law 13677
subst 13676 522 12923 13265 13678
* 1 12858
= 12859 13680
= 743 1
+ 13356 51
+ 13359 51
= 13684 1
+ 51 1035
+ 1 13686
+ 5 309
+ 51 8
= 13688 13689
spec 34 1 1822
spec 33 51 13691
spec 13690 1035 13692
+ 1035 51
+ 1 13694
+ 3824 51
+ 5 13696
= 13697 8
+ 3824 1
+ 1 3824
= 13699 13700
spec 15 1035 1822
spec 13701 51 13702
refl 13695
law 13704
subst 13698 13694 13686 13703 13705
+ 13359 1
+ 5 13699
= 13707 13708
spec 22 1035 12206
spec 13709 51 13710
subst 13685 13695 13687 13706 13711
subst 13685 13687 13357 13693 13712
s 13356
= 1 13684
+ 13356 0
s 13716
+ 13359 0
s 13718
= 13719 198
add0 13356
law 13721
refl 13717
law 13723
subst 13720 13716 13356 13722 13724
addS 13356 0
law 13726
subst 13685 13717 13714 13725 13727
refl 13683
law 13729
subst 13715 13683 13714 13728 13730
= 743 198
= 645 1
* 6797 1
* 6853 5
= 13735 1
+ 55 331
+ 238 3033
= 13738 1
+ 1 331
+ 5 3033
= 13741 8
refl 13740
law 13743
subst 13742 331 1035 6738 13744
+ 1 3033
= 13738 13746
refl 13737
law 13748
subst 13747 55 1 2810 13749
subst 13739 13740 13356 13745 13750
* 6853 1
+ 55 1102
= 13752 13753
spec 12423 117 12424
spec 13754 1 13755
subst 13736 13737 13356 13751 13756
= 645 64
refl 381
law 13759
subst 13758 376 6797 13235 13760
subst 13733 13734 13356 13757 13761
refl 521
law 13763
subst 13732 381 13356 13762 13764
subst 13682 13714 13683 13731 13765
subst 13682 13683 13357 13713 13766
refl 523
law 13768
subst 13681 521 13357 13767 13769
subst 13355 13674 13358 13679 13770
subst 13355 13358 13287 13673 13771
refl 524
law 13773
subst 13354 523 13287 13772 13774
subst 12861 13288 12872 13353 13775
subst 12861 12872 528 13283 13776
gen 13777
gen 13778
gen 13779
gen 13780
mp 533 12857 13781
intro 13782
imp 500 11629
all 13784
imp 13785 89
all 13786
imp 13787 89
imp 209 13788
all 13789
spec 13789 1 1822
spec 97 1 1822
mp 97 13791 13792
intro 13793
imp 380 11629
all 13795
imp 13796 89
all 13797
imp 13798 89
imp 456 13799
imp 13789 13800
all 13801
= 7 0
imp 13803 89
all 13804
imp 13805 89
imp 13806 511
all 13807
imp 13808 89
all 13809
imp 13810 89
imp 102 13811
ind 13789
* 6 117
s 13814
* 13815 1
* 258 0
s 13817
= 13816 13818
imp 13819 89
all 13820
imp 13821 89
imp 13806 13822
all 13823
spec 13809 0 1822
spec 186 1 1822
imp 102 191
imp 256 13827
= 742 17
imp 13829 89
all 13830
imp 13831 89
imp 113 8085
imp 13832 13833
all 13834
spec 130 198 1822
spec 13835 0 13836
spec 13828 1 13837
mp 13806 13838 1822
mp 102 13839 3042
mp 185 13826 13840
intro 13841
dne 13842
intro 13843
gen 13844
mp 13824 13825 13845
intro 13846
intro 13847
mp 13812 13813 13848
spec 10826 5 10827
mp 107 13850 10829
mp 456 13851 1822
mp 209 1822 13852
= 7 638
imp 13854 89
all 13855
imp 13856 89
* 10307 17
s 13858
= 11639 13859
imp 13860 89
all 13861
imp 13862 89
imp 13857 13863
all 13864
imp 13865 89
all 13866
imp 13867 89
* 461 5
= 13869 11833
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
= 118 117
imp 13876 89
all 13877
imp 13878 89
* 591 5
= 13880 11844
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 11620 13887
imp 11772 13888
imp 10305 13889
imp 7642 13890
imp 9872 4580
imp 322 13892
all 13893
* 762 5
s 11869
= 13895 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 456 13903
imp 10432 13904
imp 13894 13905
imp 10351 13906
all 13907
= 309 596
imp 13909 89
all 13910
imp 13911 89
imp 441 4601
imp 322 13913
all 13914
* 795 5
* 9593 1
s 13917
= 13916 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 456 13925
imp 452 13926
imp 13915 13927
imp 13912 13928
all 13929
all 13930
spec 477 117 1822
spec 13931 17 13932
spec 13908 17 13933
spec 13891 5 13934
mp 437 13935 1822
mp 448 13936 1822
spec 97 17 1822
mp 13879 13937 13938
mp 817 13939 1822
= 7 640
imp 13941 89
all 13942
imp 13943 89
* 11974 17
s 13945
= 12006 13946
imp 13947 89
all 13948
imp 13949 89
imp 13944 13950
all 13951
imp 13952 89
all 13953
imp 13954 89
= 7 866
imp 13956 89
all 13957
imp 13958 89
* 10576 1
* 10607 17
s 13961
= 13960 13962
imp 13963 89
all 13964
imp 13965 89
imp 13959 13966
all 13967
imp 13968 89
all 13969
imp 13970 89
* 132 13946
+ 13972 17
* 11974 13973
s 13974
= 12006 13975
imp 13976 89
all 13977
imp 13978 89
imp 13944 13979
all 13980
* 17 11833
+ 13982 1
spec 13969 13983 1822
* 795 1
= 13985 5
imp 13986 89
all 13987
imp 13988 89
s 12083
* 11688 13990
* 117 13990
+ 13992 5
* 10307 13993
s 13994
= 1 13975
* 11974 1
s 13997
* 132 13998
+ 13999 1
* 11974 14000
s 14001
* 11976 13998
= 14002 14003
* 10607 1
s 14005
* 5 14006
+ 14007 1
* 10607 14008
s 14009
* 10607 5
s 14011
* 14012 14006
= 14010 14013
all 14014
spec 488 10307 1822
spec 14015 117 14016
spec 14004 5 14017
refl 13995
law 14019
subst 13996 13995 13991 14018 14020
imp 2429 89
* 11976 13946
= 12006 14023
imp 14024 89
all 14025
imp 14026 89
* 10607 272
s 14028
= 13985 14029
imp 14030 89
all 14031
imp 14032 89
* 14029 5
= 13985 14034
imp 14035 89
all 14036
imp 14037 89
imp 14033 14038
= 11926 17
imp 14040 89
all 14041
imp 14042 89
= 11926 69
imp 14044 89
all 14045
imp 14046 89
imp 14043 14047
all 14048
* 198 589
s 14050
spec 342 14051 1822
spec 14049 11688 14052
spec 14039 13990 14053
= 7 272
imp 14055 89
all 14056
imp 14057 89
= 13960 14029
imp 14059 89
all 14060
imp 14061 89
imp 12003 14062
spec 14063 1 1822
spec 214 132 11572
spec 345 1 1822
spec 344 132 14066
mp 13944 14067 1822
mp 4559 14065 14068
mp 14022 14069 1822
mp 14058 14064 14070
mp 12010 14054 14071
mp 14027 1822 14072
intro 14073
* 10607 117
s 14075
* 14029 14076
= 13960 14077
imp 14078 89
all 14079
imp 14080 89
subst 1672 1 132 1822 2875
* 866 767
s 14083
* 14084 1
= 14085 5
imp 14086 89
all 14087
imp 14088 89
* 13990 11688
= 1 14023
* 11976 1
* 1 11976
= 14092 14093
spec 66 11688 1822
spec 14094 13990 14095
refl 13991
law 14097
subst 14091 13991 14090 14096 14098
* 9563 1
= 14100 13946
imp 14101 89
all 14102
imp 14103 89
= 14085 14076
imp 14105 89
all 14106
imp 14107 89
* 14076 5
= 14085 14109
imp 14110 89
all 14111
imp 14112 89
imp 14108 14113
* 1404 800
s 14115
* 14116 1
= 14117 17
imp 14118 89
all 14119
imp 14120 89
= 14117 69
imp 14122 89
all 14123
imp 14124 89
imp 14121 14125
all 14126
spec 342 9534 1822
spec 14127 13990 14128
spec 14114 11688 14129
* 9534 17
= 14131 13990
spec 14102 17 1822
mp 14132 14133 1822
intro 14134
mp 14104 14130 14135
subst 14089 14090 13991 14099 14136
subst 14081 132 1 14082 14137
mp 14027 1822 14138
intro 14139
mp 14022 14074 14140
intro 14141
dne 14142
subst 13989 13991 13995 14021 14143
intro 14144
gen 14145
mp 13981 13984 14146
intro 14147
mp 13971 1822 14148
intro 14149
gen 14150
mp 13872 1822 14151
intro 14152
dne 14153
mp 13955 1822 14154
intro 14155
gen 14156
mp 13875 13940 14157
intro 14158
dne 14159
mp 13868 1822 14160
intro 14161
gen 14162
mp 13787 13853 14163
intro 14164
dne 14165
intro 14166
intro 14167
gen 14168
mp 13802 13849 14169
mp 13790 13794 14170
intro 14171
intro 14172
gen 14173
gen 14174
mp 520 13783 14175
intro 14176
s 153
* 17 14178
+ 14179 5
* 117 14180
s 14181
= 14182 1
* 17 17
* 5 14184
* 1 14185
+ 1183 3828
+ 14186 14187
+ 51 14188
s 426
* 14190 14178
= 1 14191
= 14191 1
+ 51 3828
+ 51 1183
* 14194 14195
+ 51 3836
+ 51 5906
* 14197 14198
= 14199 1
+ 14186 3828
+ 14195 14201
* 5 12865
+ 14203 3836
+ 14198 14204
= 14205 1
+ 1183 14201
+ 51 14207
+ 5906 14204
+ 51 14209
= 14210 309
+ 14203 1
+ 5906 14212
+ 5906 1
+ 14203 14214
= 14213 14215
+ 5890 8
+ 5890 1
+ 5 14218
= 14217 14219
all 14220
spec 34 1183 1822
spec 14221 14186 14222
spec 14216 3828 14223
refl 14208
law 14225
subst 14211 14207 14188 14224 14226
+ 14198 1
+ 51 14214
= 14228 14229
+ 12419 1
= 14231 13689
all 14232
spec 23 51 1822
spec 14233 1183 14234
spec 14230 14201 14235
subst 14206 14208 14189 14227 14236
* 51 14195
* 3828 14195
+ 14238 14239
* 51 14198
* 3836 14198
+ 14241 14242
= 14243 1
+ 14195 14239
+ 14198 14242
= 14246 14228
= 14242 1
+ 3828 14186
+ 3836 1
+ 1 3836
= 14250 14251
spec 15 3828 1822
spec 14252 14186 14253
* 3828 1183
+ 13165 14255
* 3836 51
* 3836 5906
+ 14257 14258
= 14259 1
+ 3828 14255
+ 3836 14258
= 14262 14250
= 14258 1
* 1 14184
* 5 14265
* 5 12864
* 17 14267
= 14268 1
* 64 14184
spec 13174 14184 13175
* 59 14184
* 69 12864
* 1 12864
= 14273 14274
= 70 1183
spec 66 5 1822
spec 14276 1 14277
refl 14272
law 14279
subst 14275 59 64 14278 14280
= 1 14273
spec 5914 1 5915
spec 84 14184 14283
subst 14282 14272 14266 14284 14280
subst 14269 14272 14270 14281 14285
subst 14269 14270 14186 14271 14286
* 17 1183
* 5 14288
* 117 5906
* 17 14290
= 14291 70
= 14290 1
* 1183 17
* 5906 1
* 5 331
= 14295 14296
spec 85 17 6734
spec 14297 17 14298
* 70 17
* 153 117
= 14301 1035
spec 3830 1 3831
refl 14300
law 14304
subst 14302 70 1183 14303 14305
= 1 14301
spec 13104 1 13105
spec 5913 17 14308
subst 14307 14300 14288 14309 14305
subst 14293 14300 14294 14306 14310
subst 14293 14294 14265 14299 14311
refl 14289
law 14313
subst 14292 14288 14265 14312 14314
* 17 331
= 13192 14316
spec 5914 17 5915
spec 14317 1183 14318
subst 14264 14289 14266 14315 14319
subst 14264 14266 14186 14287 14320
refl 14261
law 14322
subst 14263 14255 14186 14321 14323
+ 1 14258
= 14259 14325
spec 53 3828 1822
refl 14256
law 14328
subst 14326 13165 3828 14327 14329
subst 14260 14261 14249 14324 14330
* 3836 309
+ 14257 13192
= 14332 14333
* 5896 8
+ 5899 13101
= 14335 14336
all 14337
spec 74 3828 1822
spec 14338 51 14339
spec 14334 1183 14340
subst 14248 14256 14249 14331 14341
subst 14248 14249 14201 14254 14342
refl 14245
law 14344
subst 14247 14239 14201 14343 14345
+ 1 14242
= 14243 14347
= 14241 1
* 51 1183
+ 2555 14350
* 51 5906
+ 2555 14352
= 14353 1
+ 51 14350
+ 51 14352
= 14356 309
spec 56 1183 1822
refl 14355
law 14359
subst 14357 14350 1183 14358 14360
+ 1 14352
= 14353 14362
refl 14351
law 14364
subst 14363 2555 51 2556 14365
subst 14354 14355 14195 14361 14366
* 51 309
+ 2555 55
= 14368 14369
spec 13658 51 13659
spec 14370 1183 14371
subst 14349 14351 14195 14367 14372
refl 14240
law 14374
subst 14348 14238 14195 14373 14375
subst 14244 14245 14202 14346 14376
* 14197 1
+ 55 13192
= 14378 14379
spec 12423 3828 12424
spec 14380 14195 14381
subst 14200 14240 14202 14377 14382
subst 14200 14202 14189 14237 14383
* 14194 479
* 14197 14178
= 14386 14378
= 14178 1
+ 1183 51
+ 1 5906
= 14214 14390
spec 15 1183 1822
spec 14391 51 14392
s 1183
+ 5906 51
= 1 14395
= 14395 1
+ 1183 0
s 14398
+ 5906 0
s 14400
= 14401 198
add0 1183
law 14403
refl 14399
law 14405
subst 14402 14398 1183 14404 14406
addS 1183 0
law 14408
subst 14397 14399 14394 14407 14409
refl 14389
law 14411
subst 14396 14389 14394 14410 14412
= 14178 198
refl 479
law 14415
subst 14414 70 1183 14303 14416
subst 14388 14394 14389 14413 14417
subst 14388 14389 14195 14393 14418
refl 14385
law 14420
subst 14387 479 14195 14419 14421
* 1 14178
= 14191 14423
= 14190 1
+ 3828 51
spec 14252 51 14253
s 3828
+ 3836 51
= 1 14429
= 14429 1
+ 3828 0
s 14432
+ 3836 0
s 14434
= 14435 198
add0 3828
law 14437
refl 14433
law 14439
subst 14436 14432 3828 14438 14440
addS 3828 0
law 14442
subst 14431 14433 14428 14441 14443
refl 14426
law 14445
subst 14430 14426 14428 14444 14446
= 14190 198
refl 484
law 14449
subst 14448 69 3828 3832 14450
subst 14425 14428 14426 14447 14451
subst 14425 14426 14194 14427 14452
refl 485
law 14454
subst 14424 484 14194 14453 14455
subst 14193 14385 14196 14422 14456
subst 14193 14196 14189 14384 14457
subst 14192 485 14189 14458 14455
+ 14188 51
+ 5906 3836
+ 14203 14461
+ 14462 51
= 14463 1
+ 51 14187
+ 14186 14465
+ 14203 309
+ 51 14212
= 14467 14468
* 17 12886
+ 14470 8
+ 14470 1
+ 5 14472
= 14471 14473
all 14474
spec 34 14186 1822
spec 14475 51 14476
spec 14469 14187 14477
+ 14187 51
+ 14186 14479
+ 14461 51
+ 14203 14481
= 14482 14212
= 14481 1
+ 1183 14194
+ 5906 309
= 14486 14229
spec 14221 51 14222
spec 14487 3828 14488
+ 1183 14426
+ 5906 14429
= 14491 14214
refl 14490
law 14493
subst 14492 14426 14194 14427 14494
+ 14461 1
+ 5906 14250
= 14496 14497
+ 5890 5
+ 14499 1
= 14500 14217
all 14501
spec 23 1183 1822
spec 14502 3828 14503
spec 14498 51 14504
subst 14484 14490 14485 14495 14505
subst 14484 14485 14465 14489 14506
refl 14480
law 14508
subst 14483 14479 14465 14507 14509
+ 14462 1
+ 14203 14496
= 14511 14512
+ 14470 5
+ 14514 1
= 14515 14471
all 14516
spec 23 14186 1822
spec 14517 14187 14518
spec 14513 51 14519
subst 14464 14480 14466 14510 14520
subst 14464 14466 14189 14478 14521
s 14188
= 1 14463
+ 14188 0
s 14525
+ 14462 0
s 14527
= 14528 198
add0 14188
law 14530
refl 14526
law 14532
subst 14529 14525 14188 14531 14533
addS 14188 0
law 14535
subst 14464 14526 14523 14534 14536
refl 14460
law 14538
subst 14524 14460 14523 14537 14539
= 14182 198
= 14181 1
* 1 3828
+ 14543 5
+ 1 14544
* 17 14545
* 5 3836
+ 14547 17
+ 5 14548
* 117 14549
= 14550 1
* 17 14544
+ 70 14552
* 117 14548
+ 153 14554
= 14555 1
+ 1183 14552
+ 5906 14554
= 14558 14214
= 14554 1
* 17 14543
+ 14561 69
* 117 14547
+ 14563 426
= 14564 1
+ 14186 69
+ 14203 426
= 14567 14212
refl 14566
law 14569
subst 14568 69 3828 3832 14570
+ 1 426
= 14564 14572
= 14563 1
* 17 3828
* 1 14575
* 5 13554
= 14577 59
= 13554 1
* 3828 17
spec 14317 17 14318
* 69 17
= 13560 1035
refl 14582
law 14584
subst 14583 69 3828 3832 14585
= 1 13560
* 117 70
= 1366 14588
spec 13104 5 13105
spec 14589 17 14590
subst 14587 14582 14575 14591 14585
subst 14579 14582 14580 14586 14592
subst 14579 14580 14185 14581 14593
refl 14576
law 14595
subst 14578 14575 14185 14594 14596
* 1183 3828
spec 14297 3828 14298
* 70 3828
* 153 3836
= 14601 12863
refl 14600
law 14603
subst 14602 70 1183 14303 14604
= 1 14601
spec 5913 3828 14308
subst 14606 14600 14561 14607 14604
subst 14574 14600 14598 14605 14608
subst 14574 14598 14576 14599 14609
subst 14574 14576 14186 14597 14610
refl 14562
law 14612
subst 14573 14561 14186 14611 14613
subst 14565 14566 14201 14571 14614
+ 14547 1
* 117 14616
+ 14563 331
= 14617 14618
spec 13074 14543 13075
spec 14619 5 14620
subst 14560 14562 14201 14615 14621
refl 14557
law 14623
subst 14559 14552 14201 14622 14624
+ 1 14554
= 14555 14626
refl 14553
law 14628
subst 14627 70 1183 14303 14629
subst 14556 14557 14207 14625 14630
spec 13074 1 13075
spec 12272 14544 14632
subst 14551 14553 14207 14631 14633
subst 14551 14207 14188 14224 14634
= 14181 331
= 14180 1
+ 14544 1
+ 14548 5
= 14639 1
+ 14543 13
+ 14547 8
+ 5 14616
= 14642 14643
* 17 5896
+ 14645 8
+ 14645 1
+ 5 14647
= 14646 14648
all 14649
spec 34 14543 1822
spec 14650 1 14651
spec 14644 5 14652
+ 14543 8
+ 14547 18
= 14655 14616
refl 14654
law 14657
subst 14656 8 13 12461 14658
+ 14548 1
+ 14547 25
= 14660 14661
+ 14645 5
+ 14663 1
= 14664 14646
all 14665
spec 23 14543 1822
spec 14666 5 14667
spec 14662 1 14668
subst 14640 14654 14641 14659 14669
subst 14640 14641 14545 14653 14670
= 14180 13
= 14179 1
* 5 14195
* 17 14198
= 14675 1
+ 5 14543
spec 11598 14543 11599
* 5 1183
+ 1773 14679
* 17 5906
+ 12259 14681
= 14682 1
+ 5 14679
+ 17 14681
= 14685 25
= 14681 1
* 64 17
spec 13174 17 13175
* 59 17
* 69 117
= 14691 1035
refl 14690
law 14693
subst 14692 59 64 14278 14694
= 1 14691
spec 84 17 14283
subst 14696 14690 14679 14697 14694
subst 14687 14690 14688 14695 14698
subst 14687 14688 14543 14689 14699
refl 14684
law 14701
subst 14686 14679 14543 14700 14702
+ 1 14681
= 14682 14704
refl 14680
law 14706
subst 14705 1773 5 6536 14707
subst 14683 14684 14677 14703 14708
spec 12288 1183 12289
subst 14676 14680 14677 14709 14710
subst 14676 14677 14544 14678 14711
= 14179 70
refl 480
law 14714
subst 14713 479 14195 14419 14715
subst 14673 14674 14544 14712 14716
refl 481
law 14718
subst 14672 480 14544 14717 14719
subst 14637 14638 14545 14671 14720
refl 482
law 14722
subst 14636 481 14545 14721 14723
subst 14542 14546 14188 14635 14724
refl 483
law 14726
subst 14541 482 14188 14725 14727
subst 14183 14523 14460 14540 14728
subst 14183 14460 14189 14522 14729
subst 14183 14189 485 14459 14730
gen 14731
gen 14732
gen 14733
mp 489 14177 14734
intro 14735
* 8912 5
* 9534 1
s 14738
= 14737 14739
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
= 58 272
imp 14747 89
all 14748
spec 10304 198 1822
spec 313 1 1822
mp 313 14750 14751
= 118 132
imp 14753 89
all 14754
imp 14755 89
imp 712 191
imp 10163 14757
spec 13835 17 13836
spec 14758 117 14759
+ 198 5
= 14761 17
spec 498 5 1822
+ 6 17
= 14764 1
+ 51 13
+ 173 5
= 1 14767
= 14767 1
+ 6795 5
= 14770 1
+ 51 18
= 14772 309
refl 13689
law 14774
subst 14773 8 13 12461 14775
+ 6795 1
+ 51 25
= 14777 14778
spec 14233 5 14234
spec 14779 1 14780
subst 14771 13689 14766 14776 14781
= 14767 13
= 173 1
+ 5 51
spec 11598 51 11599
= 1 6823
= 6823 1
+ 5 0
s 14789
= 6831 198
add0 5
law 14792
refl 14790
law 14794
subst 14791 14789 5 14793 14795
addS 5 0
law 14797
subst 14788 14790 6 14796 14798
refl 14785
law 14800
subst 14787 14785 6 14799 14801
subst 14784 14785 12419 14786 14802
refl 7
law 14804
subst 14783 6 12419 14803 14805
subst 14769 14231 14766 14782 14806
subst 14768 7 14766 14807 14805
+ 309 5
spec 14233 1 14234
spec 14232 5 14810
= 14764 42
= 6 1
+ 1 51
spec 15 1 1822
spec 14 51 14815
= 1 14785
= 14785 1
+ 1 0
s 14819
= 14790 198
add0 1
law 14822
refl 14820
law 14824
subst 14821 14819 1 14823 14825
addS 1 0
law 14827
subst 14818 14820 198 14826 14828
refl 14814
law 14830
subst 14817 14814 198 14829 14831
subst 14813 14814 309 14816 14832
refl 14761
law 14834
subst 14812 198 309 14833 14835
subst 14765 14809 14766 14811 14836
subst 14765 14766 7 14808 14837
subst 14765 7 17 1822 14838
mp 14762 14763 14839
intro 14840
mp 500 14760 14841
mp 14756 14842 1822
mp 11620 14752 14843
* 10454 5
s 14100
= 14845 14846
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
* 8912 1
* 8911 8911
* 8911 14855
s 14856
= 14854 14857
imp 14858 89
all 14859
= 309 8911
imp 14861 89
all 14862
imp 14863 89
spec 424 457 1822
= 309 645
imp 14866 89
all 14867
imp 14868 89
imp 322 14869
imp 11780 14870
spec 329 173 1822
spec 14871 272 14872
mp 11776 14873 11811
mp 10351 14874 1822
mp 14864 14865 14875
* 640 767
s 14877
* 14878 5
s 14085
= 14879 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
* 638 17
* 638 10453
* 14888 14889
+ 14890 5
* 10454 14891
= 14892 14846
imp 14893 89
all 14894
imp 14895 89
* 376 8911
* 1792 14897
+ 14898 1
spec 14885 14899 1822
* 8912 14899
* 9534 14898
s 14902
= 14901 14903
spec 14894 14898 1822
= 14892 1
* 8912 14898
+ 14907 14854
* 10454 14890
+ 14909 14845
= 14910 1
+ 14907 14857
* 10453 10453
* 10453 14913
s 14914
+ 14909 14915
= 14916 1
* 590 14898
s 14918
+ 14907 14919
* 9472 14890
s 14921
+ 14909 14922
= 14923 1
+ 8912 590
* 14925 14898
s 14926
+ 10454 9472
* 14928 14890
s 14929
* 1 14890
s 14931
= 14930 14932
= 1 9563
= 9563 1
+ 376 173
* 14936 589
s 14937
+ 638 376
* 14939 596
s 14940
= 14941 1
+ 8911 590
s 14943
= 1 14928
+ 10454 1
+ 10453 1
s 14947
= 14946 14948
spec 11 8911 1822
spec 14949 590 14950
refl 14925
law 14952
subst 14945 14925 14944 14951 14953
= 14941 198
* 14939 1
+ 648 381
= 14956 14957
+ 640 5
* 14959 1
+ 11052 59
= 14960 14961
all 14962
spec 80 376 1822
spec 14963 173 14964
spec 14958 589 14965
refl 14938
law 14967
subst 14955 14937 14943 14966 14968
subst 14942 14944 14925 14954 14969
s 4164
= 9563 14971
+ 376 17
s 14973
= 1 14939
addS 376 17
law 14976
refl 14936
law 14978
subst 14975 14936 14974 14977 14979
= 640 198
+ 638 117
= 1 14982
refl 14973
law 14984
subst 14983 14973 132 1822 14985
refl 638
law 14987
subst 14981 132 14973 14986 14988
subst 12430 14974 14936 14980 14989
refl 9534
law 14991
subst 14972 638 14936 14990 14992
subst 14935 14938 14925 14970 14993
subst 14934 9534 14925 14994 14992
refl 14927
law 14996
subst 14933 14925 9534 14995 14997
+ 14907 14918
s 14999
+ 14909 14921
s 15001
= 15002 198
= 1 14929
* 14928 1
* 10454 1
* 9472 1
+ 15006 15007
= 15005 15008
+ 14878 5
* 15010 1
* 14878 1
+ 15012 59
= 15011 15013
all 15014
spec 80 8912 1822
spec 15015 590 15016
spec 15009 14898 15017
refl 14926
law 15019
subst 15004 14926 14999 15018 15020
refl 15000
law 15022
subst 15003 14999 14926 15021 15023
addS 14907 14918
law 15025
subst 14924 15000 14927 15024 15026
subst 14924 14927 14903 14998 15027
+ 14909 198
= 14916 15029
= 1 14921
= 14921 1
* 173 1792
* 589 14897
* 15033 15034
* 596 14889
* 1 15036
= 15037 14914
* 376 14888
= 1 15039
= 15039 1
* 173 5
* 376 15042
* 376 17
* 638 15044
= 15045 648
refl 15043
law 15047
subst 15046 15042 589 1822 15048
+ 14547 5906
+ 3828 15050
+ 5 15051
= 1 15045
= 15045 1
+ 5 3828
* 6797 15055
* 6853 12867
= 15057 1
+ 15055 15050
+ 12867 1
+ 17 14250
= 15060 15061
spec 12164 3828 12165
spec 15062 15050 15063
* 51 15055
* 117 15055
+ 15065 15066
* 51 12867
* 132 12867
+ 15068 15069
= 15070 1
+ 15055 15066
+ 12867 15069
= 15073 15060
= 15069 1
+ 5906 14547
+ 1 5890
= 14218 15077
spec 15 5906 1822
spec 15078 14547 15079
* 117 3828
+ 153 15081
* 132 3836
+ 151 15083
= 15084 1
+ 5906 15081
+ 5890 15083
= 15087 14218
= 15083 1
* 5 426
* 17 5888
= 15091 70
refl 15090
law 15093
subst 15092 426 3836 13261 15094
* 5906 17
spec 5910 17 5916
* 153 17
* 151 117
= 15099 1035
refl 15098
law 15101
subst 15100 153 5906 5922 15102
= 1 15099
spec 5928 17 5935
subst 15104 15098 15081 15105 15102
subst 15089 15098 15096 15103 15106
subst 15089 15096 15090 15097 15107
subst 15089 15090 14547 15095 15108
refl 15086
law 15110
subst 15088 15081 14547 15109 15111
+ 1 15083
= 15084 15113
refl 15082
law 15115
subst 15114 153 5906 5922 15116
subst 15085 15086 15076 15112 15117
* 132 25
+ 151 1102
= 15119 15120
* 272 8
+ 5929 1196
= 15122 15123
all 15124
spec 74 117 1822
spec 15125 5 15126
spec 15121 3828 15127
subst 15075 15082 15076 15118 15128
subst 15075 15076 15050 15080 15129
refl 15072
law 15131
subst 15074 15066 15050 15130 15132
+ 1 15069
= 15070 15134
= 15068 1
* 51 3828
+ 238 15137
+ 7975 13633
= 15139 1
+ 5 15137
+ 17 13633
= 15142 25
spec 56 3828 1822
refl 15141
law 15145
subst 15143 15137 3828 15144 15146
+ 1 13633
= 15139 15148
refl 15138
law 15150
subst 15149 238 5 13647 15151
subst 15140 15141 15055 15147 15152
spec 13654 3828 13660
subst 15136 15138 15055 15153 15154
refl 15067
law 15156
subst 15135 15065 15055 15155 15157
subst 15071 15072 15059 15133 15158
spec 13754 15055 13755
subst 15058 15067 15059 15159 15160
subst 15058 15059 15052 15064 15161
* 6797 15042
* 6853 15044
= 15164 13752
= 15044 1
* 6795 5
* 6797 17
= 15168 1
+ 238 69
+ 7975 426
= 15171 1
+ 5 69
+ 17 426
= 15174 25
refl 15173
law 15176
subst 15175 69 3828 3832 15177
= 15171 14572
refl 15170
law 15180
subst 15179 238 5 13647 15181
subst 15172 15173 15055 15178 15182
= 13734 13737
spec 12423 17 12424
spec 15184 5 15185
subst 15169 15170 15055 15183 15186
= 15044 1183
refl 15042
law 15189
subst 15188 173 6795 6843 15190
subst 15166 15167 15055 15187 15191
refl 15163
law 15193
subst 15165 15042 15055 15192 15194
* 1 15044
= 15045 15196
subst 15197 376 6797 13235 15048
subst 15054 15163 15056 15195 15198
subst 15054 15056 15052 15162 15199
subst 15053 15043 15052 15200 15048
+ 5 5906
* 6795 15202
+ 17 5890
* 6797 15204
= 15205 1
+ 3828 14547
+ 15202 15207
+ 3836 14645
+ 15204 15209
= 15210 1
+ 5906 15207
+ 5 15212
+ 5890 15209
+ 17 15214
= 15215 25
= 15214 1
+ 3828 15076
+ 5890 14645
+ 3836 15219
= 15220 14250
refl 15218
law 15222
subst 15221 15076 15050 15080 15223
+ 5890 14250
+ 3836 14218
= 15225 15226
+ 874 8
+ 874 1
+ 5 15229
= 15228 15230
all 15231
spec 34 5906 1822
spec 15232 3828 15233
spec 15227 14547 15234
subst 15217 15218 15051 15224 15235
refl 15213
law 15237
subst 15216 15212 15051 15236 15238
+ 15204 1
+ 17 14218
= 15240 15241
spec 12164 5906 12165
spec 15242 15207 15243
subst 15211 15213 15052 15239 15244
* 51 15202
* 17 15202
+ 15246 15247
* 51 15204
* 117 15204
+ 15249 15250
= 15251 1
+ 15202 15247
+ 15204 15250
= 15254 15240
= 15250 1
+ 69 14681
* 117 5890
+ 426 15258
= 15259 1
+ 3828 14681
+ 3836 15258
= 15262 14250
= 15258 1
* 3828 117
spec 14317 117 14318
* 426 132
= 15267 3166
refl 14691
law 15269
subst 15268 69 3828 3832 15270
= 1 15267
spec 14589 117 14590
subst 15272 14691 14681 15273 15270
subst 15264 14691 15265 15271 15274
subst 15264 15265 14547 15266 15275
refl 15261
law 15277
subst 15263 14681 14547 15276 15278
+ 1 15258
= 15259 15280
refl 15257
law 15282
subst 15281 69 3828 3832 15283
subst 15260 15261 15207 15279 15284
* 117 25
+ 426 331
= 15286 15287
spec 13074 5 13075
spec 15288 5906 15289
subst 15256 15257 15207 15285 15290
refl 15253
law 15292
subst 15255 15247 15207 15291 15293
+ 1 15250
= 15251 15295
= 15249 1
+ 238 14352
* 51 5890
+ 7975 15299
= 15300 1
+ 5 14352
+ 17 15299
= 15303 25
spec 56 5906 1822
refl 15302
law 15306
subst 15304 14352 5906 15305 15307
+ 1 15299
= 15300 15309
refl 15298
law 15311
subst 15310 238 5 13647 15312
subst 15301 15302 15202 15308 15313
spec 13654 5906 13660
subst 15297 15298 15202 15314 15315
refl 15248
law 15317
subst 15296 15246 15202 15316 15318
subst 15252 15253 15208 15294 15319
spec 15184 15202 15185
subst 15206 15248 15208 15320 15321
subst 15206 15208 15052 15245 15322
* 6795 1792
* 6797 14888
= 15325 13734
= 14888 1
* 6797 5
* 6853 17
= 15329 1
+ 238 153
+ 7975 151
= 15332 1
+ 5 153
+ 17 151
= 15335 25
refl 15334
law 15337
subst 15336 153 5906 5922 15338
+ 1 151
= 15332 15340
refl 15331
law 15342
subst 15341 238 5 13647 15343
subst 15333 15334 15202 15339 15344
spec 13754 5 13755
subst 15330 15331 15202 15345 15346
= 14888 1183
refl 1792
law 15349
subst 15348 376 6797 13235 15350
subst 15327 15328 15202 15347 15351
refl 15324
law 15353
subst 15326 1792 15202 15352 15354
* 1 14888
= 15039 15356
refl 15033
law 15358
subst 15357 173 6795 6843 15359
subst 15041 15324 15203 15355 15360
subst 15041 15203 15052 15323 15361
subst 15041 15052 15043 15201 15362
subst 15041 15043 8911 15049 15363
subst 15040 15033 8911 15364 15359
* 10453 1
= 15366 14914
= 1 15036
= 15036 1
* 589 376
* 15370 8911
* 596 638
* 15372 10453
* 1 10453
= 15373 15374
= 1979 4164
spec 66 589 1822
spec 15376 376 15377
refl 15371
law 15379
subst 15375 15370 8911 15378 15380
= 1 15373
* 15372 1
* 596 648
= 15383 15384
* 767 5
* 15386 1
* 767 59
= 15387 15388
all 15389
spec 86 589 1822
spec 15390 376 15391
spec 15385 8911 15392
subst 15382 15371 15034 15393 15380
subst 15369 15371 14855 15381 15394
refl 15034
law 15396
subst 15368 15034 14855 15395 15397
refl 14856
law 15399
subst 15367 14855 15034 15398 15400
subst 15038 8911 15033 15365 15401
* 14888 1
* 9472 15403
* 15039 1979
= 15404 15405
* 9518 59
* 645 2072
= 15407 15408
all 15409
* 7889 59
* 1008 70
= 15411 15412
all 15413
all 15414
spec 432 173 1822
spec 15415 589 15416
spec 15410 1792 15417
spec 15406 14897 15418
subst 15032 15035 14856 15402 15419
refl 14918
law 15421
subst 15031 14918 14856 15420 15422
refl 14912
law 15424
subst 15030 14856 14918 15423 15425
subst 14917 14920 14903 15028 15426
+ 14909 1
= 14910 15428
refl 14908
law 15430
subst 15429 14854 14857 1822 15431
subst 14911 14912 14903 15427 15432
+ 14890 1
* 10454 15434
+ 14909 15006
= 15435 15436
* 14878 8
+ 14879 15012
= 15438 15439
all 15440
spec 74 8912 1822
spec 15441 14898 15442
spec 15437 1 15443
subst 14906 14908 14903 15433 15444
mp 14904 14905 15445
intro 15446
mp 14896 14900 15447
intro 15448
mp 14887 1822 15449
intro 15450
gen 15451
mp 14860 14876 15452
intro 15453
dne 15454
mp 14853 1822 15455
intro 15456
gen 15457
mp 14749 14844 15458
intro 15459
dne 15460
mp 14746 1822 15461
intro 15462
gen 15463
mp 455 1822 15464
intro 15465
dne 15466
intro 15467
intro 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
mp 478 14736 15475
intro 15476
* 5888 69
= 15478 1
* 117 83
* 117 69
* 132 15481
= 15482 1
* 117 13173
* 151 153
= 1 15485
spec 5928 70 5935
refl 428
law 15488
subst 15486 428 15484 15487 15489
= 15482 1102
= 15481 1
* 17 153
= 1 15493
= 15493 1
= 15493 70
refl 13173
law 15497
subst 15496 70 1183 14303 15498
subst 15495 14679 14543 14700 15499
subst 15494 13173 14543 15500 15498
* 17 64
= 15081 1
* 1 69
= 15090 59
refl 15504
law 15506
subst 15505 69 3828 3832 15507
* 1183 5
spec 14297 5 14298
* 70 5
= 15098 1183
refl 15511
law 15513
subst 15512 70 1183 14303 15514
= 1 15098
spec 5913 5 14308
subst 15516 15511 15502 15517 15514
subst 15503 15511 15509 15515 15518
subst 15503 15509 15504 15510 15519
subst 15503 15504 14543 15508 15520
= 15481 331
refl 83
law 15523
subst 15522 59 64 14278 15524
subst 15492 15502 14543 15521 15525
subst 15492 14543 13173 15501 15526
refl 15480
law 15528
subst 15491 83 13173 15527 15529
subst 15483 15484 428 15490 15530
spec 13569 59 13570
subst 15479 15480 428 15531 15532
gen 15533
gen 15534
gen 15535
gen 15536
mp 433 15477 15537
intro 15538
spec 415 1 1822
mp 322 15540 1822
* 173 1
* 17 14184
s 15543
= 15542 15544
imp 15545 89
all 15546
imp 15547 89
s 59
* 6 15549
= 15550 419
spec 15546 15549 1822
s 64
* 198 15553
* 1 1
* 1 15555
s 15556
= 15554 15557
subst 1729 5 198 1822 2804
* 6 5
s 15560
* 9152 15561
= 15562 1
+ 15555 15556
+ 15555 15564
+ 15555 15565
+ 1 15566
+ 1 15567
+ 1 15568
+ 51 15569
+ 51 15570
* 198 198
* 198 15572
s 15573
* 6 6
* 6 15575
s 15576
= 1 15577
= 15577 1
+ 15570 51
+ 417 418
+ 417 15581
+ 417 15582
+ 5 15583
+ 5 15584
+ 5 15585
+ 51 15586
+ 15587 51
= 15588 1
+ 15569 51
+ 51 15590
+ 15586 51
+ 51 15592
= 15593 309
= 15592 1
+ 51 15568
+ 1 15596
spec 13690 15568 13692
+ 15568 51
+ 1 15599
+ 15585 51
+ 5 15601
= 15602 8
= 15601 1
+ 51 15567
+ 1 15605
spec 13690 15567 13692
+ 15567 51
+ 1 15608
+ 15584 51
+ 5 15610
= 15611 8
= 15610 1
+ 51 15566
+ 1 15614
spec 13690 15566 13692
+ 15566 51
+ 1 15617
+ 15583 51
+ 5 15619
= 15620 8
= 15619 1
+ 51 15565
+ 15555 15623
+ 417 309
+ 417 1
+ 51 15626
= 15625 15627
+ 14184 8
+ 14184 1
+ 5 15630
= 15629 15631
all 15632
spec 34 15555 1822
spec 15633 51 15634
spec 15628 15565 15635
+ 15565 51
+ 15555 15637
+ 15582 51
+ 417 15639
= 15640 15626
= 15639 1
+ 51 15564
+ 15555 15643
spec 15628 15564 15635
+ 15564 51
+ 15555 15646
+ 15581 51
+ 417 15648
= 15649 15626
= 15648 1
+ 51 15556
+ 15555 15652
spec 15628 15556 15635
+ 15556 51
+ 15555 15655
+ 418 51
+ 417 15657
= 15658 15626
+ 418 1
+ 1 418
= 15660 15661
spec 15 15556 1822
spec 15662 51 15663
refl 15656
law 15665
subst 15659 15655 15652 15664 15666
+ 15581 1
+ 417 15660
= 15668 15669
+ 14184 5
+ 15671 1
= 15672 15629
all 15673
spec 23 15555 1822
spec 15674 15556 15675
spec 15670 51 15676
subst 15651 15656 15653 15667 15677
subst 15651 15653 15643 15654 15678
refl 15647
law 15680
subst 15650 15646 15643 15679 15681
+ 15582 1
+ 417 15668
= 15683 15684
spec 15674 15564 15675
spec 15685 51 15686
subst 15642 15647 15644 15682 15687
subst 15642 15644 15623 15645 15688
refl 15638
law 15690
subst 15641 15637 15623 15689 15691
+ 15583 1
+ 417 15683
= 15693 15694
spec 15674 15565 15675
spec 15695 51 15696
subst 15622 15638 15624 15692 15697
subst 15622 15624 15614 15636 15698
refl 15618
law 15700
subst 15621 15617 15614 15699 15701
+ 15584 1
+ 5 15693
= 15703 15704
spec 22 15566 12206
spec 15705 51 15706
subst 15613 15618 15615 15702 15707
subst 15613 15615 15605 15616 15708
refl 15609
law 15710
subst 15612 15608 15605 15709 15711
+ 15585 1
+ 5 15703
= 15713 15714
spec 22 15567 12206
spec 15715 51 15716
subst 15604 15609 15606 15712 15717
subst 15604 15606 15596 15607 15718
refl 15600
law 15720
subst 15603 15599 15596 15719 15721
+ 15586 1
+ 5 15713
= 15723 15724
spec 22 15568 12206
spec 15725 51 15726
subst 15595 15600 15597 15722 15727
subst 15595 15597 15570 15598 15728
refl 15591
law 15730
subst 15594 15590 15570 15729 15731
+ 15587 1
+ 51 15723
= 15733 15734
spec 14233 15569 14234
spec 15735 51 15736
subst 15589 15591 15571 15732 15737
s 15570
= 1 15588
+ 15570 0
s 15741
+ 15587 0
s 15743
= 15744 198
add0 15570
law 15746
refl 15742
law 15748
subst 15745 15741 15570 15747 15749
addS 15570 0
law 15751
subst 15589 15742 15739 15750 15752
refl 15580
law 15754
subst 15740 15580 15739 15753 15755
= 15577 198
= 15576 1
+ 1 15555
+ 1 15759
+ 51 15760
* 309 15761
+ 5 417
+ 5 15763
+ 51 15764
* 12419 15765
= 15766 1
+ 1 15565
+ 15761 15768
+ 5 15582
+ 15765 15770
= 15771 1
+ 15760 15768
+ 51 15773
+ 15764 15770
+ 51 15775
= 15776 309
= 15775 1
+ 15759 15768
+ 1 15779
+ 15763 15770
+ 5 15781
= 15782 8
= 15781 1
+ 15555 15768
+ 1 15785
+ 417 15770
+ 5 15787
= 15788 8
+ 417 8
+ 5 15626
= 15790 15791
spec 15633 1 15634
spec 15792 15565 15793
refl 15786
law 15795
subst 15789 15785 15567 15794 15796
+ 15763 1
= 15798 15791
spec 22 15555 12206
spec 15799 15768 15800
subst 15784 15786 15568 15797 15801
refl 15780
law 15803
subst 15783 15779 15568 15802 15804
+ 15764 1
+ 5 15798
= 15806 15807
spec 22 15759 12206
spec 15808 15768 15809
subst 15778 15780 15569 15805 15810
refl 15774
law 15812
subst 15777 15773 15569 15811 15813
+ 15765 1
+ 51 15806
= 15815 15816
spec 14233 15760 14234
spec 15817 15768 15818
subst 15772 15774 15570 15814 15819
* 51 15761
* 1 15761
+ 15821 15822
* 51 15765
* 5 15765
+ 15824 15825
= 15826 1
+ 15761 15822
+ 15765 15825
= 15829 15815
= 15825 1
* 1 15760
+ 52 15832
* 5 15764
+ 1773 15834
= 15835 1
+ 1 15832
+ 5 15834
= 15838 8
= 15834 1
* 1 15759
+ 15555 15841
* 5 15763
+ 417 15843
= 15844 15626
* 5 8
+ 417 59
= 15846 15847
spec 73 1 12309
spec 15848 15555 15849
refl 15842
law 15851
subst 15845 15841 15564 15850 15852
spec 15848 15759 15849
subst 15840 15842 15565 15853 15854
refl 15837
law 15856
subst 15839 15832 15565 15855 15857
+ 1 15834
= 15835 15859
refl 15833
law 15861
subst 15860 52 1 2889 15862
subst 15836 15837 15768 15858 15863
spec 12323 15760 12324
subst 15831 15833 15768 15864 15865
refl 15828
law 15867
subst 15830 15822 15768 15866 15868
+ 1 15825
= 15826 15870
= 15824 1
* 51 15760
+ 2555 15873
* 51 15764
+ 2555 15875
= 15876 1
+ 51 15873
+ 51 15875
= 15879 309
= 15875 1
* 51 15759
+ 55 15882
* 51 15763
+ 238 15884
= 15885 1
+ 1 15882
+ 5 15884
= 15888 8
= 15884 1
* 51 15555
+ 55 15891
* 51 417
+ 238 15893
= 15894 1
+ 1 15891
+ 5 15893
= 15897 8
spec 56 15555 1822
refl 15896
law 15900
subst 15898 15891 15555 15899 15901
+ 1 15893
= 15894 15903
refl 15892
law 15905
subst 15904 55 1 2810 15906
subst 15895 15896 15759 15902 15907
spec 13658 1 13659
spec 13657 15555 15909
subst 15890 15892 15759 15908 15910
refl 15887
law 15912
subst 15889 15882 15759 15911 15913
+ 1 15884
= 15885 15915
refl 15883
law 15917
subst 15916 55 1 2810 15918
subst 15886 15887 15760 15914 15919
spec 13657 15759 15909
subst 15881 15883 15760 15920 15921
refl 15878
law 15923
subst 15880 15873 15760 15922 15924
+ 1 15875
= 15876 15926
refl 15874
law 15928
subst 15927 2555 51 2556 15929
subst 15877 15878 15761 15925 15930
spec 14370 15760 14371
subst 15872 15874 15761 15931 15932
refl 15823
law 15934
subst 15871 15821 15761 15933 15935
subst 15827 15828 15769 15869 15936
spec 12423 1 12424
spec 12422 15761 15938
subst 15767 15823 15769 15937 15939
subst 15767 15769 15570 15820 15940
* 309 15572
* 12419 15575
= 15943 12420
= 15575 1
* 309 309
* 12419 12419
= 15947 1
+ 309 15759
spec 14232 15759 14810
* 1 309
+ 14368 15951
* 51 12419
* 5 12419
+ 15953 15954
= 15955 1
+ 309 15951
+ 12419 15954
= 15958 14231
= 15954 1
+ 52 15555
+ 1773 417
+ 1 417
= 15962 15963
refl 15961
law 15965
subst 15964 52 1 2889 15966
spec 12323 1 12324
subst 15960 15961 15759 15967 15968
refl 15957
law 15970
subst 15959 15951 15759 15969 15971
+ 1 15954
= 15955 15973
= 15953 1
+ 2555 238
= 15976 1
+ 51 55
+ 51 238
= 15979 309
refl 15978
law 15981
subst 15980 55 1 2810 15982
+ 1 238
= 15976 15984
refl 14369
law 15986
subst 15985 2555 51 2556 15987
subst 15977 15978 309 15983 15988
spec 14370 1 14371
subst 15975 14369 309 15989 15990
refl 15952
law 15992
subst 15974 14368 309 15991 15993
subst 15956 15957 15949 15972 15994
spec 12422 309 15938
subst 15948 15952 15949 15995 15996
subst 15948 15949 15761 15950 15997
* 309 198
* 12419 6
= 16000 12420
refl 15999
law 16002
subst 16001 198 309 14833 16003
* 1 6
= 15575 16005
refl 15572
law 16007
subst 16006 198 309 14833 16008
subst 15945 15999 15946 16004 16009
subst 15945 15946 15761 15998 16010
refl 15942
law 16012
subst 15944 15572 15761 16011 16013
* 1 15575
= 15576 16015
refl 15573
law 16017
subst 16016 198 309 14833 16018
subst 15758 15942 15762 16014 16019
subst 15758 15762 15570 15941 16020
refl 15574
law 16022
subst 15757 15573 15570 16021 16023
subst 15579 15739 15580 15756 16024
subst 15579 15580 15571 15738 16025
subst 15578 15574 15571 16026 16023
+ 51 309
+ 51 15759
* 16028 16029
+ 51 12419
+ 51 15763
* 16031 16032
= 16033 1
+ 1 15768
+ 51 16035
+ 16029 16036
+ 5 15770
+ 51 16038
+ 16032 16039
= 16040 1
+ 15759 16036
+ 51 16042
+ 15763 16039
+ 51 16044
= 16045 309
= 16044 1
+ 15555 16036
+ 1 16048
+ 417 16039
+ 5 16050
= 16051 8
= 16050 1
+ 15555 16035
+ 51 16054
+ 417 16038
+ 51 16056
= 16057 309
= 16056 1
spec 15792 15768 15793
subst 16059 15786 15568 15797 16060
refl 16055
law 16062
subst 16058 16054 15568 16061 16063
spec 15628 16035 15635
subst 16053 16055 15596 16064 16065
refl 16049
law 16067
subst 16052 16048 15596 16066 16068
spec 15799 16036 15800
subst 16047 16049 15597 16069 16070
subst 16047 15597 15570 15598 16071
refl 16043
law 16073
subst 16046 16042 15570 16072 16074
+ 16032 1
+ 51 15798
= 16076 16077
spec 14233 15759 14234
spec 16078 16036 16079
subst 16041 16043 15571 16075 16080
* 51 16029
* 309 16029
+ 16082 16083
* 51 16032
* 12419 16032
+ 16085 16086
= 16087 1
+ 16029 16083
+ 16032 16086
= 16090 16076
= 16086 1
+ 1 15564
+ 16029 16093
+ 5 15581
+ 16032 16095
= 16096 1
+ 15759 16093
+ 51 16098
+ 15763 16095
+ 51 16100
= 16101 309
= 16100 1
+ 15555 16093
+ 1 16104
+ 417 16095
+ 5 16106
= 16107 8
spec 15792 15564 15793
refl 16105
law 16110
subst 16108 16104 15768 16109 16111
spec 15799 16093 15800
subst 16103 16105 16035 16112 16113
refl 16099
law 16115
subst 16102 16098 16035 16114 16116
spec 16078 16093 16079
subst 16097 16099 16036 16117 16118
* 1 16029
+ 16082 16120
* 5 16032
+ 16085 16122
= 16123 1
+ 16029 16120
+ 16032 16122
= 16126 16076
= 16122 1
+ 52 15841
+ 1773 15843
= 16130 1
+ 1 15841
+ 5 15843
= 16133 8
refl 16132
law 16135
subst 16134 15841 15564 15850 16136
+ 1 15843
= 16130 16138
refl 16129
law 16140
subst 16139 52 1 2889 16141
subst 16131 16132 16093 16137 16142
spec 12323 15759 12324
subst 16128 16129 16093 16143 16144
refl 16125
law 16146
subst 16127 16120 16093 16145 16147
+ 1 16122
= 16123 16149
= 16085 1
+ 2555 15882
+ 2555 15884
= 16153 1
+ 51 15882
+ 51 15884
= 16156 309
refl 16155
law 16158
subst 16157 15882 15759 15911 16159
= 16153 15915
refl 16152
law 16162
subst 16161 2555 51 2556 16163
subst 16154 16155 16029 16160 16164
spec 14370 15759 14371
subst 16151 16152 16029 16165 16166
refl 16121
law 16168
subst 16150 16082 16029 16167 16169
subst 16124 16125 16094 16148 16170
spec 12422 16029 15938
subst 16092 16121 16094 16171 16172
subst 16092 16094 16036 16119 16173
refl 16089
law 16175
subst 16091 16083 16036 16174 16176
+ 1 16086
= 16087 16178
refl 16084
law 16180
subst 16179 16082 16029 16167 16181
subst 16088 16089 16037 16177 16182
* 16031 1
+ 55 12420
= 16184 16185
spec 12423 309 12424
spec 16186 16029 16187
subst 16034 16084 16037 16183 16188
subst 16034 16037 15571 16081 16189
* 198 1
s 16191
* 16028 16192
* 16031 15561
= 16194 16184
= 15561 1
+ 15759 51
+ 15763 51
= 16198 1
+ 51 15555
+ 1 16200
spec 13690 15555 13692
+ 15555 51
+ 1 16203
+ 417 51
+ 5 16205
= 16206 8
= 15626 15963
spec 15 15555 1822
spec 16208 51 16209
refl 16204
law 16211
subst 16207 16203 16200 16210 16212
spec 15799 51 15800
subst 16199 16204 16201 16213 16214
subst 16199 16201 16029 16202 16215
s 15759
= 1 16198
+ 15759 0
s 16219
+ 15763 0
s 16221
= 16222 198
add0 15759
law 16224
refl 16220
law 16226
subst 16223 16219 15759 16225 16227
addS 15759 0
law 16229
subst 16199 16220 16217 16228 16230
refl 16197
law 16232
subst 16218 16197 16217 16231 16233
= 15561 198
= 15560 1
* 309 1
* 12419 5
= 16238 1
+ 55 15555
+ 238 417
= 16241 15963
refl 16240
law 16243
subst 16242 55 1 2810 16244
spec 12422 1 15938
subst 16239 16240 15759 16245 16246
= 15560 64
refl 16191
law 16249
subst 16248 198 309 14833 16250
subst 16236 16237 15759 16247 16251
refl 16192
law 16253
subst 16235 16191 15759 16252 16254
subst 16196 16217 16197 16234 16255
subst 16196 16197 16029 16216 16256
refl 16193
law 16258
subst 16195 16192 16029 16257 16259
* 1 15561
= 15562 16261
s 198
= 9152 1
+ 309 51
+ 12419 51
= 16266 1
+ 51 14814
+ 51 14785
= 16269 309
refl 16268
law 16271
subst 16270 14814 309 14816 16272
spec 14232 51 14810
subst 16267 16268 16028 16273 16274
s 309
= 1 16266
+ 309 0
s 16278
+ 12419 0
s 16280
= 16281 198
add0 309
law 16283
refl 16279
law 16285
subst 16282 16278 309 16284 16286
addS 309 0
law 16288
subst 16267 16279 16276 16287 16289
refl 16265
law 16291
subst 16277 16265 16276 16290 16292
= 9152 198
refl 16263
law 16295
subst 16294 198 309 14833 16296
subst 16264 16276 16265 16293 16297
subst 16264 16265 16028 16275 16298
* 16263 16192
refl 16300
law 16301
subst 16262 16263 16028 16299 16302
subst 15563 16193 16030 16260 16303
subst 15563 16030 15571 16190 16304
subst 15563 15571 15574 16027 16305
subst 15558 198 5 15559 16306
mp 15551 15552 16307
intro 16308
mp 15548 1822 16309
intro 16310
gen 16311
mp 201 15541 16312
intro 16313
dne 16314
intro 16315
gen 16316
mp 425 15539 16317
intro 16318
mp 322 2849 1822
mp 2276 16320 2876
intro 16321
mp 197 3565 16322
intro 16323
gen 16324
mp 416 16319 16325
intro 16326
imp 403 89
all 16328
= 10847 17
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 693 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
* 198 5
spec 393 16340 1822
spec 16339 17 16341
imp 701 89
all 16343
imp 16344 89
spec 16343 1 1822
imp 10854 701
* 458 1
+ 16348 5
= 16349 589
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 8636 16354
imp 16355 89
imp 16356 8645
all 16357
= 396 596
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 262 16363
imp 16364 89
= 596 264
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 262 16370
imp 16371 89
imp 16365 16372
all 16373
all 16374
spec 407 117 1822
spec 16375 17 16376
spec 16358 5 16377
spec 16347 1 16378
mp 403 16379 1822
mp 271 16346 16380
intro 16381
mp 16345 1822 16382
intro 16383
gen 16384
mp 16329 16342 16385
intro 16386
dne 16387
gen 16388
gen 16389
gen 16390
mp 414 16327 16391
intro 16392
mp 402 1822 10993
intro 16394
dne 16395
mp 262 1822 16396
mp 400 1822 1822
intro 16398
intro 16399
mp 402 1822 16400
intro 16401
dne 16402
spec 541 1 1822
= 1 11006
subst 16405 396 132 1822 11014
subst 5285 396 264 11015 16406
mp 265 16404 16407
intro 16408
mp 543 1822 16409
intro 16410
gen 16411
mp 399 16403 16412
intro 16413
dne 16414
mp 268 16397 16415
intro 16416
intro 16417
gen 16418
gen 16419
gen 16420
gen 16421
mp 408 16393 16422
intro 16423
= 382 173
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 380 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 392 16434
all 16435
= 7 173
imp 16437 89
all 16438
imp 16439 89
+ 15542 5
= 16441 0
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 16440 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
ind 392
+ 58 0
= 16453 0
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 313 16458
imp 16459 89
spec 16449 0 1822
mp 313 1822 14751
* 198 0
+ 16463 0
= 16464 0
spec 16455 0 1822
* 6 0
+ 16467 0
= 16468 1
mul0 198
law 16470
add0 16463
law 16472
subst 16469 16463 0 16471 16473
mp 16465 16466 16474
intro 16475
mp 16457 16462 16476
intro 16477
mp 16460 16461 16478
intro 16479
mp 16451 16452 16480
+ 648 5
= 16482 376
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 13857 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
mp 386 1822 1822
intro 16493
intro 16494
mp 388 1822 16495
intro 16496
dne 16497
+ 11052 5
= 16499 638
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 13944 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
= 6 376
imp 16510 89
= 8850 638
imp 16512 89
all 16513
imp 16514 89
+ 648 173
= 16516 376
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16515 16521
imp 16522 89
spec 16507 6 1822
imp 14784 89
= 8855 5
imp 16526 89
all 16527
imp 16528 89
imp 16525 16529
imp 8085 16530
spec 215 6 1822
spec 16531 376 16532
mp 10184 16533 1822
mp 16511 16534 1822
mp 16515 1822 16535
+ 381 6
= 16537 173
spec 16518 1 1822
+ 645 173
= 16540 1
s 382
s 11036
= 16543 198
refl 16542
law 16545
subst 16544 382 17 1822 16546
addS 381 5
law 16548
subst 16541 16542 173 16547 16549
mp 16538 16539 16550
intro 16551
mp 16520 16536 16552
intro 16553
mp 16523 16524 16554
intro 16555
mp 16509 1822 16556
intro 16557
+ 648 0
= 16559 376
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
imp 11780 16564
imp 16565 89
spec 16507 0 1822
spec 313 117 1822
mp 11780 1822 16568
* 376 198
+ 16570 0
= 16571 173
spec 16561 198 1822
+ 11475 0
= 16574 1
+ 381 376
= 11316 1
+ 64 1
+ 64 173
= 16578 16579
= 1 638
= 1 173
refl 6
law 16583
subst 16582 6 376 1822 16584
refl 376
law 16586
subst 16581 376 6 16585 16587
+ 58 6
refl 16589
law 16590
subst 16580 6 376 16588 16591
subst 16577 16537 173 16550 16592
mulS 376 1
law 16594
add0 16570
law 16596
subst 16575 16570 16576 16595 16597
subst 16575 16576 173 16593 16598
mp 16572 16573 16599
intro 16600
mp 16563 16569 16601
intro 16602
mp 16566 16567 16603
intro 16604
mp 16509 1822 16605
intro 16606
mp 16511 16558 16607
intro 16608
dne 16609
mp 16509 1822 16610
intro 16611
gen 16612
mp 385 16498 16613
intro 16614
dne 16615
intro 16616
mp 388 1822 11206
intro 16618
dne 16619
mp 380 16617 16620
mp 16492 1822 16621
intro 16622
gen 16623
mp 391 1822 16624
intro 16625
dne 16626
intro 16627
gen 16628
mp 16436 16481 16629
gen 16630
mp 394 16424 16631
intro 16632
= 8 376
imp 16634 89
all 16635
imp 16636 89
imp 16637 361
imp 322 16638
all 16639
imp 16640 365
imp 16641 89
imp 16642 89
imp 322 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 373 16648
all 16649
imp 221 89
all 16651
imp 16652 89
imp 16653 361
imp 322 16654
all 16655
imp 16656 205
imp 16657 89
imp 16658 89
imp 322 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
ind 373
= 59 173
imp 16666 89
all 16667
imp 16668 89
imp 16653 16669
imp 322 16670
all 16671
imp 107 89
imp 16672 16673
imp 16674 89
imp 16675 89
imp 313 16676
imp 16677 89
spec 16662 198 1822
= 309 0
imp 16680 89
all 16681
imp 16682 89
spec 186 0 1822
spec 2862 1 2863
spec 2861 0 16685
mp 322 16686 1822
mp 16653 16687 1822
mp 16683 16684 16688
intro 16689
dne 16690
intro 16691
intro 16692
gen 16693
mp 16672 1822 16694
mp 107 16695 10829
intro 16696
mp 16675 16462 16697
intro 16698
mp 16678 16679 16699
intro 16700
mp 16664 16665 16701
= 8 638
imp 16703 89
all 16704
imp 16705 89
imp 16706 361
imp 322 16707
all 16708
imp 712 89
imp 16709 16710
imp 16711 89
imp 16712 89
imp 322 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
* 5 173
= 309 16719
imp 16720 89
all 16721
imp 16722 89
* 17 376
= 59 16724
imp 16725 89
all 16726
imp 16727 89
imp 16637 16728
imp 322 16729
all 16730
= 118 16719
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16731 16736
imp 16737 89
imp 16738 89
imp 16723 16739
imp 16740 89
spec 16716 16005 1822
= 309 173
imp 16743 89
all 16744
imp 16745 89
spec 328 6 7852
mp 322 16747 1822
spec 313 5 1822
mp 16746 16748 16749
mp 16723 1822 16750
imp 16582 89
= 70 117
imp 16753 89
all 16754
imp 16755 89
= 70 153
imp 16757 89
all 16758
imp 16759 89
imp 16756 16760
spec 342 1 1822
spec 341 5 16762
spec 16761 173 16763
imp 441 493
imp 322 16765
spec 16766 1 1822
mp 322 16767 1822
spec 344 17 14066
spec 214 173 11572
mp 16637 16770 1822
mp 16752 16771 1822
mp 380 16769 16772
mp 357 16768 16773
mp 361 16764 16774
mp 16728 1822 16775
intro 16776
= 64 16719
spec 16726 5 1822
= 1183 16724
subst 1672 1 173 1822 2875
* 1 376
= 381 16782
spec 66 173 1822
spec 16783 5 16784
subst 16780 173 1 16781 16785
mp 16778 16779 16786
intro 16787
mp 16728 1822 16788
intro 16789
mp 16752 16777 16790
intro 16791
dne 16792
intro 16793
intro 16794
gen 16795
mp 16731 1822 16796
= 8 16719
imp 16798 89
all 16799
imp 16800 89
spec 3029 1 3030
spec 11727 16005 16802
mp 126 16803 1822
spec 352 1 1822
spec 351 6 16805
mp 16746 16806 16749
mp 16801 16804 16807
mp 16735 16797 16808
intro 16809
mp 16738 16751 16810
intro 16811
mp 16741 16742 16812
intro 16813
intro 16814
mp 126 1822 1822
intro 16816
intro 16817
mp 366 1822 16818
intro 16819
dne 16820
mp 126 16815 16821
intro 16822
mp 364 1822 1822
intro 16824
intro 16825
mp 366 1822 16826
intro 16827
dne 16828
mp 364 16823 16829
intro 16830
mp 367 1822 1822
intro 16832
intro 16833
mp 369 1822 16834
intro 16835
dne 16836
mp 367 16831 16837
intro 16838
mp 369 1822 10141
intro 16840
dne 16841
mp 322 16839 16842
intro 16843
mp 370 16844 1822
mp 16718 1822 16845
intro 16846
gen 16847
mp 372 1822 16848
intro 16849
dne 16850
intro 16851
gen 16852
mp 16650 16702 16853
gen 16854
mp 375 16633 16855
intro 16856
+ 12259 1
= 16858 69
imp 16859 89
all 16860
imp 16861 89
= 25 12259
imp 16863 89
all 16864
imp 16865 89
= 118 2571
imp 16867 89
all 16868
imp 16869 89
+ 2571 1
= 16871 5
imp 16872 89
all 16873
imp 16874 89
imp 16875 126
imp 16870 16876
spec 11728 1773 11729
spec 16877 59 16878
= 5 1773
spec 11579 1773 11580
= 1 12259
refl 1773
law 16883
subst 16882 1773 5 6536 16884
mp 16880 16881 16885
mp 16866 16879 16886
= 16871 153
imp 16888 89
all 16889
imp 16890 89
imp 322 16891
imp 13879 16892
= 152 3033
imp 16894 89
all 16895
imp 16896 89
imp 113 16897
imp 11772 16898
all 16899
+ 3822 1
= 16901 153
imp 16902 89
all 16903
imp 16904 89
imp 113 16905
imp 4586 16906
all 16907
all 16908
spec 162 5 1822
spec 16909 5 16910
spec 16900 51 16911
spec 16893 1 16912
mp 10176 16913 10178
mp 322 16914 1822
mp 16862 16887 16915
intro 16916
gen 16917
gen 16918
mp 353 16857 16919
intro 16920
+ 6823 1
= 16922 14785
imp 16923 89
all 16924
imp 16925 89
= 6878 18
imp 16927 89
all 16928
imp 16929 89
imp 16930 1437
all 16931
spec 171 5 1822
spec 16932 1 16933
spec 169 51 16934
= 174 14785
imp 16936 89
all 16937
imp 16938 89
= 16922 173
imp 16940 89
all 16941
imp 16942 89
+ 6828 1
= 16944 376
imp 16945 89
all 16946
imp 16947 89
= 16944 5
imp 16949 89
all 16950
imp 16951 89
imp 8085 16952
imp 16948 16953
+ 6865 1
= 16955 17
imp 16956 89
all 16957
imp 16958 89
= 16955 5
imp 16960 89
all 16961
imp 16962 89
imp 113 16963
imp 16959 16964
all 16965
spec 130 14785 1822
spec 16966 6 16967
spec 16954 14814 16968
= 14785 6
imp 14788 16952
spec 115 14785 1822
spec 16971 6 16972
subst 16582 6 12419 14803 16584
subst 14788 12419 6 16974 14786
mp 16970 16973 16975
mp 16943 16969 16976
= 7 14785
imp 16978 89
all 16979
imp 16980 89
= 742 173
imp 16982 89
all 16983
imp 16984 89
imp 191 8085
imp 16985 16986
spec 8098 198 8099
spec 16987 14814 16988
mp 178 16989 1822
= 198 14814
imp 14813 191
spec 115 198 1822
spec 16992 14814 16993
subst 14817 14814 309 14816 14831
subst 14813 309 14814 16995 14833
mp 16991 16994 16996
mp 16981 16990 16997
mp 16939 16977 16998
mp 16926 16935 16999
intro 17000
gen 17001
gen 17002
mp 346 16921 17003
intro 17004
= 1102 426
imp 17006 89
all 17007
imp 17008 89
* 117 64
= 17010 69
spec 17007 64 1822
* 132 3828
= 17013 1
* 331 5
* 3033 17
= 17016 1183
refl 17015
law 17018
subst 17017 331 17 1822 17019
= 1 17016
spec 6745 5 6746
subst 17021 17015 17010 17022 17019
subst 17014 17015 69 17020 17023
mp 17011 17012 17024
intro 17025
mp 17009 1822 17026
intro 17027
gen 17028
mp 334 1822 17029
intro 17030
dne 17031
intro 17032
gen 17033
gen 17034
gen 17035
mp 343 17005 17036
intro 17037
+ 2555 1
= 17039 69
imp 17040 89
all 17041
imp 17042 89
= 309 2555
imp 17044 89
all 17045
imp 17046 89
= 17039 5
imp 17048 89
all 17049
imp 17050 89
imp 17051 322
imp 17047 17052
spec 2862 2555 2863
spec 17053 59 17054
= 51 2555
imp 2260 322
spec 115 51 1822
spec 17057 2555 17058
= 1 2555
refl 2555
law 17061
subst 17060 2555 51 2556 17062
mp 17056 17059 17063
mp 17047 17055 17064
= 17039 153
imp 17066 89
all 17067
imp 17068 89
imp 322 17069
imp 570 17070
= 11791 3033
imp 17072 89
all 17073
imp 17074 89
imp 113 17075
imp 437 17076
all 17077
spec 11806 5 11807
spec 17078 51 17079
spec 17071 1 17080
mp 318 17081 1822
mp 322 17082 1822
mp 17043 17065 17083
intro 17084
intro 17085
gen 17086
gen 17087
mp 330 17038 17088
intro 17089
imp 102 313
spec 180 0 1822
spec 17091 1 17092
mp 102 17093 3042
gen 17094
mp 314 17090 17095
intro 17096
= 51 245
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 243 17102
imp 17103 89
= 51 264
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
imp 262 17109
imp 17110 89
s 3824
+ 17112 1
= 17113 278
imp 17114 89
all 17115
imp 17116 89
+ 283 3824
= 51 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 17117 17123
imp 17124 89
imp 17111 17125
imp 256 17126
all 17127
all 17128
imp 17104 89
imp 17129 17130
imp 17131 89
imp 17132 89
imp 17104 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
spec 305 51 1822
s 2555
= 237 17140
imp 17141 89
all 17142
imp 17143 89
* 1 17140
+ 17145 51
= 51 17146
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
imp 17144 17151
imp 17152 89
* 173 51
s 17154
= 7 17155
imp 17156 89
all 17157
imp 17158 89
* 1 17155
+ 17160 5
= 51 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17159 17166
imp 17167 89
s 5906
+ 17169 1
* 276 51
s 17171
= 17170 17172
imp 17173 89
all 17174
imp 17175 89
* 1 17172
+ 17177 5906
= 51 17178
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 17176 17183
imp 17184 89
imp 17168 17185
imp 256 17186
all 17187
all 17188
imp 17153 89
imp 17189 17190
imp 17191 89
imp 17192 89
imp 17153 17193
imp 17194 89
spec 17136 51 1822
+ 236 0
= 17197 17140
spec 17142 0 1822
= 17197 1
+ 51 51
= 1 17140
= 17140 1
= 1 17201
= 17201 1
+ 51 0
s 17206
= 17207 198
add0 51
law 17209
refl 17207
law 17211
subst 17208 17206 51 17210 17212
addS 51 0
law 17214
subst 17205 17207 236 17213 17215
refl 17201
law 17217
subst 17204 17201 236 17216 17218
= 17140 198
refl 17140
law 17221
subst 17220 2555 51 2556 17222
subst 17203 236 17201 17219 17223
subst 17202 17140 17201 17224 17222
+ 17201 0
add0 17201
law 17227
= 17197 14819
refl 17197
law 17230
subst 17229 236 17201 17219 17231
subst 17200 17226 17201 17228 17232
subst 17200 17201 17140 17225 17233
mp 17198 17199 17234
intro 17235
mp 17144 1822 17236
* 0 17140
+ 17238 51
= 51 17239
spec 17148 0 1822
= 1 17239
= 17239 1
+ 0 51
spec 3 51 1822
= 17239 14814
= 17238 1
* 0 17201
spec 49 17201 1822
= 17238 48
refl 17238
law 17251
subst 17250 17140 17201 17224 17252
subst 17247 17248 0 17249 17253
refl 17239
law 17255
subst 17246 17238 0 17254 17256
subst 17243 17244 51 17245 17257
subst 17242 17239 51 17258 17256
mp 17240 17241 17259
intro 17260
mp 17150 17237 17261
intro 17262
mp 17153 1822 17263
mp 17189 1822 10240
mp 17153 17265 17263
intro 17266
mp 17192 17264 17267
intro 17268
mp 17195 17196 17269
intro 17270
mp 17138 17139 17271
intro 17272
gen 17273
mp 308 17097 17274
intro 17275
imp 122 89
= 226 225
= 225 3809
= 17 117
imp 17279 17280
imp 14756 17281
= 3809 226
imp 17283 1612
imp 1437 17284
all 17285
spec 231 5 1822
spec 17286 17 17287
spec 17282 1 17288
imp 16710 441
spec 211 17 1822
spec 17290 5 17291
mp 17277 17292 1822
mp 452 17289 17293
* 117 6
= 1 17295
refl 225
law 17297
subst 17296 225 226 1822 17298
mp 17278 17294 17299
subst 1729 5 17 17300 2804
mp 37 1822 17301
intro 17302
= 3809 225
imp 17304 7533
imp 137 17305
= 3806 226
= 132 5
imp 17307 17308
imp 3026 17309
all 17310
spec 231 17 1822
spec 17311 5 17312
spec 17306 1 17313
mp 122 17314 1822
mp 227 17315 1822
mp 37 1822 17316
intro 17317
mp 17277 17303 17318
intro 17319
dne 17320
intro 17321
gen 17322
gen 17323
gen 17324
mp 235 17276 17325
intro 17326
= 16005 0
= 132 133
= 1 12433
refl 6553
law 17331
subst 17330 6553 117 13225 17332
subst 17329 0 1 2876 17333
subst 2461 118 17 1822 17334
intro 17335
= 16578 0
= 12899 0
imp 17338 196
spec 223 64 1822
spec 17339 1 17340
+ 3828 5
= 17342 1
= 1 16719
mulS 1 5
law 17345
refl 16005
law 17347
subst 17344 16005 16578 17346 17348
subst 17343 16005 0 1822 17349
mp 17337 17341 17350
mp 196 17336 17351
intro 17352
+ 17295 16005
+ 17295 0
= 17354 17355
+ 1 16719
= 17357 14819
= 16719 0
imp 17358 17359
+ 1 16724
= 17361 13
= 16724 5
imp 17362 17363
all 17364
spec 46 16005 1822
spec 17365 0 17366
spec 17360 17295 17367
* 132 173
+ 17369 16719
= 17370 1
* 118 6
* 6877 173
= 17373 1
* 17 6
* 117 173
= 17376 1
+ 17369 0
= 1 17378
add0 17295
law 17380
refl 17355
law 17382
subst 17379 17355 17295 17381 17383
= 1 17369
refl 17295
law 17386
subst 17385 17295 17375 1822 17387
subst 17377 17295 17355 17384 17388
* 1 173
= 17373 17390
refl 17372
law 17392
subst 17391 118 17 1822 17393
subst 17374 17375 17355 17389 17394
+ 5906 117
+ 64 17396
+ 1 17397
= 1 17373
* 6824 12419
+ 5 132
* 17401 6795
= 17402 1
+ 1 64
+ 17404 17396
+ 15055 1
+ 5 12899
= 17406 17407
spec 22 64 12206
spec 17408 17396 17409
* 1 12419
* 117 12419
+ 17411 17412
* 5 6795
* 132 6795
+ 17414 17415
= 17416 1
+ 17404 17412
+ 15055 17415
= 17419 17406
= 17415 1
+ 117 5906
spec 12649 5906 12650
+ 2571 153
* 132 51
+ 17425 151
= 17426 1
+ 117 153
+ 132 151
= 17429 133
refl 17428
law 17431
subst 17430 153 5906 5922 17432
= 17426 15340
spec 53 117 1822
refl 17424
law 17436
subst 17434 2571 117 17435 17437
subst 17427 17428 17422 17433 17438
* 132 309
+ 17425 1102
= 17440 17441
spec 15125 51 15126
spec 17442 5 17443
subst 17421 17424 17422 17439 17444
subst 17421 17422 17396 17423 17445
refl 17418
law 17447
subst 17420 17412 17396 17446 17448
+ 1 17415
= 17416 17450
= 17414 1
+ 52 64
+ 1773 3828
+ 1 3828
= 17454 17455
refl 17453
law 17457
subst 17456 52 1 2889 17458
spec 12323 5 12324
subst 17452 17453 17404 17459 17460
refl 17413
law 17462
subst 17451 17411 17404 17461 17463
subst 17417 17418 17405 17449 17464
* 17401 1
+ 59 1102
= 17466 17467
spec 79 117 12334
spec 17468 12419 17469
subst 17403 17413 17405 17465 17470
subst 17403 17405 17398 17410 17471
* 6824 6
* 17401 173
= 17474 17466
refl 17473
law 17476
subst 17475 6 12419 14803 17477
spec 12649 1 12650
subst 17391 118 6824 17479 17393
subst 17374 17473 17400 17478 17480
subst 17374 17400 17398 17472 17481
subst 17399 17372 17398 17482 17393
+ 17396 17404
+ 5890 132
+ 17485 15055
= 17486 1
+ 64 117
+ 1 17488
+ 5906 17489
+ 3828 132
+ 5 17491
+ 5890 17492
= 17493 1
+ 5906 17488
+ 1 17495
+ 5890 17491
+ 5 17497
= 17498 8
+ 5890 12899
+ 3828 14218
= 17500 17501
spec 15232 64 15233
spec 17502 117 17503
refl 17496
law 17505
subst 17499 17495 17397 17504 17506
spec 15232 1 15233
spec 14220 17488 17508
subst 17494 17496 17398 17507 17509
+ 117 17404
+ 5906 17511
+ 132 15055
+ 5890 17513
= 17514 14218
= 17513 1
+ 117 64
+ 1 17517
+ 132 3828
+ 5 17519
= 17520 8
spec 12649 64 12650
refl 17518
law 17523
subst 17521 17517 17488 17522 17524
spec 6860 64 12669
subst 17516 17518 17489 17525 17526
refl 17512
law 17528
subst 17515 17511 17489 17527 17529
+ 17485 1
+ 5890 133
= 17531 17532
+ 874 5
+ 17534 1
= 17535 15228
all 17536
spec 23 5906 1822
spec 17537 117 17538
spec 17533 17404 17539
subst 17487 17512 17490 17530 17540
subst 17487 17490 17398 17510 17541
+ 17396 16005
+ 17485 16719
= 17544 17531
= 16719 1
= 16719 59
subst 17547 6 12419 14803 17348
subst 17546 17411 17404 17461 17548
refl 17543
law 17550
subst 17545 16005 17404 17549 17551
= 17370 17357
= 17369 1
= 17369 1102
subst 17555 6 12419 14803 17387
subst 17554 17412 17396 17446 17556
refl 17354
law 17558
subst 17553 17295 17396 17557 17559
subst 17371 17543 17484 17552 17560
subst 17371 17484 17398 17542 17561
subst 17371 17398 17372 17483 17562
subst 17371 17372 17355 17395 17563
mp 17356 17368 17564
mp 17328 17353 17565
mp 7533 1822 17566
intro 17567
gen 17568
mp 121 1822 17569
intro 17570
dne 17571
intro 17572
intro 17573
gen 17574
gen 17575
gen 17576
mp 232 17327 17577
intro 17578
+ 5 198
= 17580 0
= 198 0
imp 17581 17582
imp 222 17583
all 17584
= 14819 0
imp 17586 1475
ind 222
intro 2285
mp 17587 17588 17589
= 9 0
nz 8
law 17592
s 18
= 17594 1
+ 17 6
= 1 17596
addS 5 1
law 17598
refl 17580
law 17600
subst 17597 17580 9 17599 17601
subst 17595 17580 0 1822 17602
mp 17591 17593 17603
intro 17604
dne 17605
intro 17606
intro 17607
gen 17608
mp 17585 17590 17609
gen 17610
mp 224 17579 17611
intro 17612
spec 8098 1 8099
spec 13834 5 17614
spec 9133 1 9134
mp 113 17616 1822
mp 192 17617 1822
mp 191 17615 17618
mp 209 17619 1822
mp 10221 10222 17620
intro 17621
dne 17622
intro 17623
intro 17624
gen 17625
gen 17626
mp 220 17613 17627
intro 17628
mp 197 3565 1822
= 639 117
imp 17631 89
all 17632
imp 17633 89
spec 17632 1 1822
+ 638 5
= 17636 1
= 1 138
refl 140
law 17639
subst 17638 140 17 1822 17640
subst 2628 17 140 17641 2902
= 17636 133
+ 51 6824
+ 117 198
+ 132 6
= 1 17646
= 17646 1
+ 132 12419
= 17649 1
+ 51 6877
= 17651 309
refl 6856
law 17653
subst 17652 118 6824 17479 17654
+ 132 309
+ 51 133
= 17656 17657
spec 12661 51 12662
spec 17658 1 17659
subst 17650 6856 17644 17655 17660
= 17646 133
refl 17645
law 17663
subst 17662 198 309 14833 17664
subst 17648 6855 17644 17661 17665
subst 17647 17645 17644 17666 17664
+ 6797 1
+ 6853 5
= 17669 1
+ 6853 1
= 17671 17657
spec 14233 117 14234
spec 17672 1 17673
subst 17670 6856 17644 17655 17674
= 17636 13
refl 742
law 17677
subst 17676 376 6797 13235 17678
subst 17637 17668 17644 17675 17679
subst 17637 17644 17645 17667 17680
subst 17643 198 5 15559 17681
subst 17637 140 17 17642 17682
mp 13829 17635 17683
intro 17684
mp 17634 1822 17685
intro 17686
gen 17687
mp 201 17630 17688
intro 17689
dne 17690
mp 13832 1822 17691
intro 17692
= 117 118
subst 17694 0 1 2876 6559
subst 3230 25 5 1822 17695
mp 37 1822 17696
intro 17697
dne 17698
mp 13832 1822 17699
intro 17700
mp 197 17693 17701
intro 17702
dne 17703
mp 13832 1822 17704
intro 17705
gen 17706
mp 112 1822 17707
intro 17708
dne 17709
intro 17710
intro 17711
gen 17712
gen 17713
mp 216 17629 17714
intro 17715
imp 191 89
= 8 173
imp 17718 89
all 17719
imp 17720 89
imp 17717 17721
all 17722
imp 211 17723
all 17724
imp 102 89
imp 17726 16653
all 17727
ind 211
mp 102 1822 3042
intro 17730
dne 17731
intro 17732
gen 17733
mp 17728 17729 17734
= 25 376
imp 17736 89
all 17737
imp 17738 89
spec 180 1 1822
spec 179 17 17740
spec 17290 1 1822
= 639 6
imp 17743 89
all 17744
imp 17745 89
imp 712 17746
spec 180 17 1822
spec 17747 1 17748
mp 126 17749 1822
subst 8095 198 5 15559 17750
mp 13832 1822 17751
intro 17752
mp 365 17742 17753
mp 357 17741 17754
subst 16706 198 5 15559 17755
mp 17739 1822 17756
intro 17757
gen 17758
mp 201 17630 17759
intro 17760
dne 17761
mp 17721 1822 17762
intro 17763
spec 102 6 1822
subst 16637 0 1 2876 17765
mp 17721 1822 17766
intro 17767
mp 197 17764 17768
intro 17769
dne 17770
intro 17771
gen 17772
intro 17773
gen 17774
mp 17725 17735 17775
mp 212 17716 17776
intro 17777
imp 17582 89
= 6 198
imp 17780 89
all 17781
imp 17782 89
imp 17779 17783
imp 203 17784
all 17785
= 0 198
imp 17787 89
all 17788
imp 17789 89
imp 1488 17790
ind 203
dne 5010
intro 17793
mp 17791 17792 17794
= 198 198
spec 17781 1 1822
refl 198
law 17798
mp 17796 17797 17799
intro 17800
intro 17801
intro 17802
gen 17803
mp 17786 17795 17804
mp 204 17778 17805
intro 17806
mp 191 17615 1822
spec 115 1 1822
spec 114 5 17809
subst 1729 5 1 1822 2804
mp 1672 17810 17811
mp 209 17808 17812
mp 10221 10222 17813
intro 17814
intro 17815
gen 17816
gen 17817
mp 195 17807 17818
intro 17819
nz 1
law 17821
= 17580 14789
+ 1 6
= 17824 14819
= 6 0
imp 17825 17826
+ 1 173
= 17828 13
= 173 5
imp 17829 17830
all 17831
spec 46 198 1822
spec 17832 0 17833
spec 17827 5 17834
= 17596 1
= 1 6552
refl 14789
law 17838
subst 17837 14789 5 14793 17839
subst 14769 5 14789 17840 1822
+ 17 12419
= 17842 1
+ 17 309
= 17844 14778
spec 12503 51 12504
spec 17845 1 17846
subst 17843 13689 14766 14776 17847
= 17596 25
subst 17849 198 309 14833 17601
subst 17836 13688 14766 17848 17850
subst 17836 14766 7 14808 17851
subst 17836 7 14789 17841 17852
mp 17823 17835 17853
mp 17582 17822 17854
mp 89 1822 17855
intro 17856
gen 17857
mp 184 1822 17858
intro 17859
dne 17860
intro 17861
gen 17862
mp 187 17820 17863
intro 17864
spec 16983 1 1822
+ 376 5
= 17867 198
= 1 140
refl 25
law 17870
subst 17869 25 5 1822 17871
subst 1729 5 25 17872 2804
= 17867 1
+ 51 42
s 25
s 140
= 1 17877
= 17877 1
+ 42 51
+ 5 117
+ 17881 51
= 17882 1
+ 1 6795
spec 13690 17 13692
+ 1 6823
+ 5 6828
= 17887 8
refl 17886
law 17889
subst 17888 6823 6795 6827 17890
+ 17881 1
= 17892 12501
spec 22 17 12206
spec 17893 51 17894
subst 17883 17886 17884 17891 17895
subst 17883 17884 17875 17885 17896
s 42
= 1 17882
+ 42 0
s 17900
+ 17881 0
s 17902
= 17903 198
add0 42
law 17905
refl 17901
law 17907
subst 17904 17900 42 17906 17908
addS 42 0
law 17910
subst 17883 17901 17898 17909 17911
refl 17880
law 17913
subst 17899 17880 17898 17912 17914
= 17877 198
spec 6825 1 6826
refl 17876
law 17918
subst 17916 25 42 17917 17919
subst 17879 17898 17880 17915 17920
subst 17879 17880 17875 17897 17921
subst 17878 17876 17875 17922 17919
+ 6797 5
= 17924 1
+ 51 140
= 17926 309
refl 14778
law 17928
subst 17927 25 42 17917 17929
= 17668 6856
spec 14233 17 14234
spec 17931 1 17932
subst 17925 14778 17875 17930 17933
= 17867 13
refl 174
law 17936
subst 17935 173 6795 6843 17937
subst 17874 14777 17875 17934 17938
subst 17874 17875 17876 17923 17939
subst 17868 25 5 17873 17940
mp 175 17866 17941
intro 17942
mp 16985 1822 17943
intro 17944
gen 17945
mp 112 1822 17946
intro 17947
dne 17948
intro 17949
gen 17950
gen 17951
mp 181 17865 17952
intro 17953
spec 135 1 1822
+ 118 5
= 17956 18
= 6878 118
= 6877 117
imp 17958 17959
= 9688 8
= 9687 5
imp 17961 17962
all 17963
spec 40 118 1822
spec 17964 17 17965
spec 17960 5 17966
+ 6877 17
= 17968 1
+ 1 17881
+ 138 5
= 1 17971
= 17971 1
+ 6790 5
= 17974 1
+ 5 6824
spec 32 117 12519
+ 17 6877
= 17978 25
refl 12501
law 17980
subst 17979 118 6824 17479 17981
+ 6790 1
+ 17 133
= 17983 17984
spec 12164 117 12165
spec 17985 1 17986
subst 17975 12501 17976 17982 17987
subst 17975 17976 17970 17977 17988
= 17971 13
spec 12649 5 12650
refl 164
law 17992
subst 17990 140 17881 17991 17993
subst 17973 17892 17970 17989 17994
subst 17972 164 17970 17995 17993
+ 6824 5
+ 17401 17
= 17998 1
+ 1 140
+ 5 138
= 18001 8
refl 18000
law 18003
subst 18002 140 17881 17991 18004
+ 17401 1
= 18006 6859
spec 22 117 12206
spec 18007 5 18008
subst 17999 18000 17970 18005 18009
= 17968 42
refl 17956
law 18012
subst 18011 118 6824 17479 18013
subst 17969 17997 17970 18010 18014
subst 17969 17970 164 17996 18015
subst 17969 164 18 1822 18016
mp 17957 17967 18017
mp 119 17955 18018
intro 18019
mp 137 1822 18020
intro 18021
gen 18022
mp 167 1822 18023
intro 18024
dne 18025
intro 18026
gen 18027
gen 18028
gen 18029
mp 172 17954 18030
intro 18031
+ 1292 1
= 18033 151
imp 18034 89
all 18035
imp 18036 89
+ 6649 1
= 18038 1292
imp 18039 89
all 18040
imp 18041 89
+ 5906 1102
+ 1292 18043
= 18044 151
spec 18040 18043 1822
+ 5890 64
+ 6649 18047
= 18048 1035
= 1 12052
refl 552
law 18051
subst 18050 552 132 1822 18052
subst 7764 132 552 18053 7766
* 12052 5
+ 5890 18055
+ 6649 18056
* 12052 1
= 18057 18058
= 1 6877
refl 118
law 18061
subst 18060 118 17 1822 18062
subst 2628 17 118 18063 2902
= 18057 1
+ 5906 874
+ 3626 18066
+ 64 18067
* 552 118
* 12052 6877
= 1 18070
= 18070 1
+ 5 272
* 18073 6824
+ 17 589
* 18075 17401
= 18076 1
+ 64 5906
+ 3626 874
+ 18078 18079
+ 3828 5890
+ 914 8579
+ 18081 18082
= 18083 1
+ 5906 18079
+ 64 18085
+ 5890 18082
+ 3828 18087
= 18088 12899
+ 5890 12134
+ 914 14218
= 18090 18091
spec 15232 3626 15233
spec 18092 874 18093
refl 18086
law 18095
subst 18089 18085 18067 18094 18096
+ 18081 1
= 18098 17501
spec 13009 5906 13010
spec 18099 18079 18100
subst 18084 18086 18068 18097 18101
* 5 6824
* 272 6824
+ 18103 18104
* 17 17401
* 589 17401
+ 18106 18107
= 18108 1
+ 18078 18104
+ 18081 18107
= 18111 18098
= 18107 1
+ 1196 1292
+ 7140 6649
= 18115 1
+ 3626 1292
+ 914 6649
= 18118 12134
spec 12730 117 12731
refl 18117
law 18121
subst 18119 1292 874 18120 18122
+ 1 6649
= 18115 18124
refl 18114
law 18126
subst 18125 1196 3626 12732 18127
subst 18116 18117 18079 18123 18128
* 589 8
+ 7140 1556
= 18130 18131
* 596 8
* 596 5
+ 18134 1979
= 18133 18135
all 18136
spec 74 272 1822
spec 18137 1 18138
spec 18132 117 18139
subst 18113 18114 18079 18129 18140
refl 18110
law 18142
subst 18112 18104 18079 18141 18143
+ 1 18107
= 18108 18145
= 18106 1
+ 59 5906
+ 69 5890
= 18149 15077
refl 18148
law 18151
subst 18150 59 64 14278 18152
spec 12273 1 12274
spec 72 117 18154
subst 18147 18148 18078 18153 18155
refl 18105
law 18157
subst 18146 18103 18078 18156 18158
subst 18109 18110 18080 18144 18159
* 18075 1
+ 70 1556
= 18161 18162
* 140 1
+ 331 59
= 18164 18165
all 18166
spec 80 5 1822
spec 18167 272 18168
spec 18163 6824 18169
subst 18077 18105 18080 18160 18170
subst 18077 18080 18068 18102 18171
* 18073 118
* 18075 6877
= 18174 18161
refl 18173
law 18176
subst 18175 118 6824 17479 18177
* 1 6877
= 18070 18179
spec 12364 5 12365
refl 18069
law 18182
subst 18180 552 18073 18181 18183
subst 18072 18173 18074 18178 18184
subst 18072 18074 18068 18172 18185
subst 18071 18069 18068 18186 18183
+ 3626 5906
+ 64 18188
+ 874 18189
+ 914 5890
+ 3828 18191
+ 8579 18192
= 18193 1
+ 874 18188
+ 64 18195
+ 8579 18191
+ 3828 18197
= 18198 12899
= 18197 1
+ 874 5906
+ 3626 18201
+ 8579 5890
+ 914 18203
= 18204 12134
+ 8579 1
+ 1 8579
= 18206 18207
spec 15 874 1822
spec 18208 5906 18209
refl 18202
law 18211
subst 18205 18201 18066 18210 18212
+ 8579 12134
+ 914 18206
= 18214 18215
+ 8606 8
+ 8606 1
+ 5 18218
= 18217 18219
all 18220
spec 34 874 1822
spec 18221 3626 18222
spec 18216 5906 18223
subst 18200 18202 18067 18213 18224
refl 18196
law 18226
subst 18199 18195 18067 18225 18227
+ 8579 12899
+ 3828 18206
= 18229 18230
spec 18221 64 18222
spec 18231 18188 18232
subst 18194 18196 18068 18228 18233
* 552 1
+ 5906 18235
+ 874 18236
+ 8579 18056
= 18238 18206
= 18056 1
+ 64 3626
+ 5906 18241
+ 3828 914
+ 5890 18243
= 18244 1
+ 5906 3626
+ 64 18246
+ 5890 914
+ 3828 18248
= 18249 12899
spec 15078 3626 15079
refl 18247
law 18252
subst 18250 18246 18188 18251 18253
spec 17502 3626 17503
subst 18245 18247 18189 18254 18255
= 18056 14218
= 18055 1
* 18073 1
* 18075 5
= 18260 1
+ 59 1196
+ 69 7140
= 18263 1
+ 64 1196
+ 3828 7140
= 18266 12899
refl 18265
law 18268
subst 18267 1196 3626 12732 18269
= 18263 12736
refl 18262
law 18272
subst 18271 59 64 14278 18273
subst 18264 18265 18241 18270 18274
spec 18163 1 18169
subst 18261 18262 18241 18275 18276
= 18055 64
refl 18235
law 18279
subst 18278 552 18073 18181 18280
subst 18258 18259 18241 18277 18281
refl 18236
law 18283
subst 18257 18235 18241 18282 18284
subst 18240 18242 18189 18256 18285
refl 18237
law 18287
subst 18239 18236 18189 18286 18288
+ 1 18056
= 18057 18290
+ 1292 18236
refl 18292
law 18293
subst 18291 1292 874 18120 18294
subst 18065 18237 18190 18289 18295
subst 18065 18190 18068 18234 18296
subst 18065 18068 18069 18187 18297
subst 18059 118 17 18064 18298
subst 18049 552 132 18054 18299
mp 18045 18046 18300
intro 18301
mp 18042 1822 18302
intro 18303
gen 18304
mp 121 1822 18305
intro 18306
dne 18307
mp 18037 1822 18308
intro 18309
gen 18310
mp 136 1822 18311
intro 18312
dne 18313
intro 18314
intro 18315
gen 18316
gen 18317
gen 18318
gen 18319
mp 163 18032 18320
intro 18321
+ 6787 1
= 18323 138
imp 18324 89
all 18325
imp 18326 89
+ 1295 1
= 18328 6787
imp 18329 89
all 18330
imp 18331 89
+ 6787 8
= 18333 138
spec 18330 8 1822
+ 1295 18
= 18336 6824
+ 12052 1
= 18336 18338
= 18336 1
+ 5 6850
+ 1 18341
+ 552 118
+ 12052 6877
= 1 18344
= 18344 1
+ 18073 6824
+ 18075 17401
= 18348 1
+ 1 6850
+ 5 18350
spec 32 6850 12519
+ 272 6824
+ 5 18353
+ 589 17401
+ 17 18355
= 18356 25
= 18355 1
+ 1 6787
+ 5 1295
= 18360 8
spec 12364 117 12365
refl 18359
law 18363
subst 18361 6787 6850 18362 18364
+ 596 8
+ 5 1933
= 18366 18367
all 18368
spec 34 272 1822
spec 18369 1 18370
spec 6815 117 18371
subst 18358 18359 18350 18365 18372
refl 18354
law 18374
subst 18357 18353 18350 18373 18375
+ 18075 1
+ 17 1505
= 18377 18378
spec 12164 272 12165
spec 18379 6824 18380
subst 18349 18354 18351 18376 18381
subst 18349 18351 18342 18352 18382
+ 18073 118
+ 18075 6877
= 18385 18377
refl 18384
law 18387
subst 18386 118 6824 17479 18388
+ 1 6877
= 18344 18390
refl 18343
law 18392
subst 18391 552 18073 18181 18393
subst 18346 18384 18347 18389 18394
subst 18346 18347 18342 18383 18395
subst 18345 18343 18342 18396 18393
+ 6850 13
+ 132 589
+ 18399 12215
= 18400 1
+ 1 18073
+ 117 18402
+ 5 18075
+ 132 18404
= 18405 1
+ 117 18073
+ 1 18407
+ 132 18075
+ 5 18409
= 18410 8
+ 132 25
= 18412 17984
spec 12661 5 12662
spec 18413 272 18414
refl 18408
law 18416
subst 18411 18407 18341 18415 18417
spec 6860 18073 12669
subst 18406 18408 18342 18418 18419
+ 272 13
+ 117 18421
+ 589 12215
+ 132 18423
= 18424 133
= 18423 1
+ 1 552
+ 5 12052
= 18428 8
refl 18427
law 18430
subst 18429 552 18073 18181 18431
spec 6815 5 18371
subst 18426 18427 18402 18432 18433
refl 18422
law 18435
subst 18425 18421 18402 18434 18436
+ 18399 1
+ 132 1505
= 18438 18439
+ 552 1
= 18441 12658
all 18442
spec 23 117 1822
spec 18443 272 18444
spec 18440 13 18445
subst 18401 18422 18403 18437 18446
subst 18401 18403 18342 18420 18447
+ 6850 8
+ 18399 18
= 18450 18438
refl 18449
law 18452
subst 18451 8 13 12461 18453
+ 1 18
= 18336 18455
refl 18333
law 18457
subst 18456 6787 6850 18362 18458
subst 18340 18449 18398 18454 18459
subst 18340 18398 18342 18448 18460
subst 18340 18342 18343 18397 18461
subst 18339 118 17 18064 18462
subst 18337 552 132 18054 18463
mp 18334 18335 18464
intro 18465
mp 18332 1822 18466
intro 18467
gen 18468
mp 121 1822 18469
intro 18470
dne 18471
mp 18327 1822 18472
intro 18473
gen 18474
mp 136 1822 18475
intro 18476
dne 18477
intro 18478
intro 18479
gen 18480
gen 18481
gen 18482
gen 18483
mp 150 18322 18484
intro 18485
= 6858 17
spec 4584 8 1822
+ 272 18
= 18489 1
= 18489 13
= 1 9687
subst 18492 6877 117 1822 9809
subst 2429 117 6877 18493 2431
+ 1 17401
+ 9687 5
= 1 18496
= 18496 1
+ 9977 5
= 18499 1
+ 5 11038
spec 32 132 12519
+ 17 552
= 18503 25
spec 6804 1 6805
refl 6859
law 18506
subst 18504 133 11038 18505 18507
+ 9977 1
+ 17 1124
= 18509 18510
spec 12164 132 12165
spec 18511 1 18512
subst 18500 6859 18501 18508 18513
subst 18500 18501 18495 18502 18514
= 18496 13
spec 6804 5 6805
refl 6878
law 18518
subst 18516 6877 17401 18517 18519
subst 18498 18006 18495 18515 18520
subst 18497 6878 18495 18521 18519
+ 132 13
+ 272 12215
= 18524 1
+ 5 9687
= 18526 8
refl 18390
law 18528
subst 18527 6877 17401 18517 18529
spec 6816 1 6817
spec 12660 5 18531
subst 18525 18390 18495 18530 18532
= 18489 1124
refl 6858
law 18535
subst 18534 8 13 12461 18536
subst 18490 18523 18495 18533 18537
subst 18490 18495 6878 18522 18538
subst 18491 6877 117 18494 18539
subst 18490 118 17 18064 18540
mp 18487 18488 18541
intro 18542
mp 4586 1822 18543
intro 18544
gen 18545
mp 121 1822 18546
intro 18547
dne 18548
mp 1437 1822 18549
intro 18550
gen 18551
mp 121 1822 18552
intro 18553
dne 18554
intro 18555
intro 18556
gen 18557
gen 18558
gen 18559
mp 131 18486 18560
intro 18561
= 14789 1
spec 111 0 1822
= 6552 1
subst 18565 5 1 1822 14793
mp 18563 18564 18566
intro 18567
intro 18568
gen 18569
gen 18570
mp 116 18562 18571
intro 18572
= 14814 198
spec 105 51 1822
= 1 6
subst 18576 198 309 14833 17799
subst 14818 309 198 18577 14816
mp 18574 18575 18578
intro 18579
gen 18580
mp 108 18573 18581
intro 18582
spec 100 1 1822
spec 3 1 1822
mp 3 18584 18585
intro 18586
gen 18587
mp 103 18583 18588
intro 18589
= 14819 1
spec 95 0 1822
mp 18591 18592 14823
intro 18593
gen 18594
mp 98 18590 18595
intro 18596
spec 90 1 1822
mp 56 18598 2810
intro 18599
gen 18600
mp 93 18597 18601
intro 18602
* 69 198
* 17 226
= 18604 18605
imp 84 18606
all 18607
* 59 0
* 1 0
* 5 18610
= 18609 18611
ind 84
* 69 0
= 18614 1
* 5 0
= 3057 70
= 1 18616
mul0 1
law 18619
refl 18610
law 18621
subst 18618 18610 0 18620 18622
refl 18616
law 18624
subst 18617 0 18610 18623 18625
= 1 3057
mul0 5
law 18628
subst 18627 18616 0 18629 18625
subst 2276 18616 18611 18626 18630
mul0 59
law 18632
subst 18615 0 18611 18631 18633
mp 18612 18613 18634
* 426 6
= 18636 1
+ 82 69
* 426 5
+ 18639 426
= 18640 1
+ 83 69
+ 15481 426
= 18643 1
+ 59 5
* 17 18645
+ 69 17
* 117 18647
= 18648 331
= 1 17375
mulS 5 1
law 18651
refl 226
law 18653
subst 18650 226 18645 18652 18654
refl 18646
law 18656
subst 18649 18645 226 18655 18657
= 1 18648
+ 69 1
* 117 18660
+ 15481 331
= 18661 18662
spec 13074 59 13075
spec 18663 5 18664
subst 18659 18646 18642 18665 18657
subst 18644 18646 18605 18658 18666
= 18640 14572
refl 18638
law 18669
subst 18668 82 83 1822 18670
subst 18641 18642 18605 18667 18671
mulS 69 1
law 18673
subst 18637 18638 18605 18672 18674
intro 18675
gen 18676
mp 18608 18635 18677
gen 18678
gen 18679
mp 87 18603 18680
intro 18681
+ 117 17
* 18683 5
= 18684 1
* 1 18
* 5 18683
= 18687 1
+ 1183 64
+ 5906 3828
= 18690 1
+ 70 64
+ 153 3828
= 18693 3004
spec 66 1 1822
spec 65 5 18695
refl 18692
law 18697
subst 18694 64 59 18696 18698
= 18690 17455
spec 65 17 18695
refl 18689
law 18702
subst 18700 1183 70 18701 18703
subst 18691 18692 77 18699 18704
* 5 118
+ 5906 59
= 18706 18707
spec 73 17 12309
spec 18708 5 18709
subst 18688 18689 77 18705 18710
* 18683 1
* 1 18683
= 18712 18713
spec 66 18 1822
spec 18714 1 18715
subst 18685 18686 77 18711 18716
gen 18717
gen 18718
gen 18719
mp 81 18682 18720
intro 18721
* 17 17580
+ 69 225
= 18723 18724
imp 72 18725
all 18726
* 5 14819
+ 59 18616
= 18728 18729
ind 72
* 17 14789
= 18732 1
= 69 1
+ 59 0
+ 69 0
= 18736 18660
refl 18735
law 18738
subst 18737 0 18616 18630 18739
= 1 18736
add0 59
law 18742
subst 18741 18735 59 18743 18739
subst 18734 18735 18729 18740 18744
= 18732 70
refl 18728
law 18747
subst 18746 14819 1 14823 18748
subst 18733 59 18729 18745 18749
mp 18730 18731 18750
* 117 17596
= 18752 1
* 17 9
* 117 17594
= 18755 1
+ 68 17
* 117 18
+ 18758 117
= 18759 1
+ 71 17
+ 426 153
+ 18762 117
= 18763 1
+ 70 17
+ 69 18765
+ 153 117
+ 426 18767
+ 426 1
= 18768 18769
mulS 17 1
law 18771
subst 17296 225 18765 18772 17298
refl 18766
law 18774
subst 18770 18765 225 18773 18775
+ 18762 1
+ 426 3004
= 18777 18778
+ 5888 5
+ 18780 1
+ 5888 8
= 18781 18782
all 18783
spec 23 69 1822
spec 18784 70 18785
spec 18779 17 18786
subst 18764 18766 18724 18776 18787
= 18759 6824
refl 18757
law 18790
subst 18789 68 71 1822 18791
subst 18760 18761 18724 18788 18792
mulS 17 8
law 18794
subst 18756 18757 18724 18793 18795
= 18752 331
refl 18723
law 18798
subst 18797 17580 9 17599 18799
subst 18753 18754 18724 18796 18800
intro 18801
gen 18802
mp 18727 18751 18803
gen 18804
gen 18805
mp 75 18722 18806
intro 18807
= 226 16340
imp 65 18809
all 18810
= 18610 48
ind 65
= 18616 1
subst 2989 48 0 2987 2991
subst 18814 0 48 18815 18620
mp 18812 18813 18816
= 17375 1
= 18647 1
+ 64 5
* 6 17
= 1 18821
spec 62 1 1822
spec 61 5 18823
refl 16340
law 18825
subst 18822 16340 18820 18824 18826
= 18647 42
refl 18645
law 18829
subst 18828 59 64 1822 18830
subst 18819 18820 16340 18827 18831
subst 18818 18645 16340 18832 18652
intro 18833
gen 18834
mp 18811 18817 18835
gen 18836
mp 67 18808 18837
intro 18838
* 6 198
+ 226 198
= 18840 18841
imp 61 18842
all 18843
+ 18610 0
= 16463 18845
ind 61
= 16467 1
+ 18616 0
= 1 18849
add0 18610
law 18851
refl 18845
law 18853
subst 18850 18845 18610 18852 18854
subst 2276 18610 18845 18855 18623
subst 18848 0 18845 18856 16471
mp 18846 18847 18857
* 173 6
= 18859 1
+ 15042 173
= 18861 1
+ 60 6
+ 69 5
+ 18864 173
= 18865 1
+ 60 5
s 18867
+ 18864 17
s 18869
= 18870 1
+ 18645 1
s 18872
+ 18647 5
s 18874
= 18875 1
+ 18645 198
+ 18647 6
= 18878 17824
refl 18877
law 18880
subst 18879 18645 226 18655 18881
= 1 18878
addS 18645 1
law 18884
subst 18883 18877 18873 18885 18881
subst 18876 18877 18841 18882 18886
= 18870 198
+ 18864 1
+ 18660 5
= 18889 18890
+ 522 1
+ 18769 5
= 18892 18893
all 18894
spec 29 59 1822
spec 18895 1 18896
spec 18891 5 18897
refl 18868
law 18899
subst 18888 18867 18872 18898 18900
subst 18871 18873 18841 18887 18901
addS 60 5
law 18903
subst 18866 18868 18841 18902 18904
= 18861 17828
subst 18906 58 60 1822 16591
subst 18862 18863 18841 18905 18907
mulS 6 1
law 18909
subst 18860 16589 18841 18908 18910
intro 18911
gen 18912
mp 18844 18858 18913
gen 18914
mp 63 18839 18915
intro 18916
* 51 198
= 18918 198
imp 56 18919
all 18920
* 51 0
= 18922 0
ind 56
mul0 51
law 18925
mp 18923 18924 18926
* 51 6
= 18928 1
+ 55 51
+ 238 51
= 18931 1
+ 55 0
s 18933
+ 238 0
s 18935
= 18936 1
s 55
= 239 198
refl 18938
law 18940
subst 18939 55 1 1822 18941
= 18936 198
add0 55
law 18944
refl 18934
law 18946
subst 18943 18933 55 18945 18947
subst 18937 18938 198 18942 18948
addS 55 0
law 18950
subst 18932 18934 198 18949 18951
mulS 51 1
law 18953
subst 18929 18930 198 18952 18954
intro 18955
gen 18956
mp 18921 18927 18957
mp 57 18917 18958
intro 18959
= 1773 1
+ 18610 1
+ 18616 5
= 18963 1
= 18963 13
refl 18962
law 18966
subst 18965 18610 0 18620 18967
subst 18964 2 1 18585 18968
mulS 1 0
law 18970
subst 18961 18962 1 18969 18971
gen 18972
mp 54 18960 18973
intro 18974
* 0 198
= 18976 0
imp 49 18977
all 18978
* 0 0
= 18980 0
ind 49
mul0 0
law 18983
mp 18981 18982 18984
* 0 6
= 18986 1
+ 48 0
+ 2988 0
= 18989 1
add0 48
law 18991
subst 18990 48 0 1822 18992
mulS 0 1
law 18994
subst 18987 18988 0 18993 18995
intro 18996
gen 18997
mp 18979 18985 18998
mp 50 18975 18999
intro 19000
= 118 25
imp 19002 7533
= 133 8
imp 19004 17308
all 19005
spec 40 17 1822
spec 19006 5 19007
spec 19003 1 19008
= 140 1
= 17881 1
spec 14 5 14815
subst 19011 13 8 19012 1822
subst 19010 42 8 19013 17917
mp 36 19009 19014
intro 19015
gen 19016
gen 19017
gen 19018
mp 47 19001 19019
intro 19020
+ 17 198
= 19022 17580
imp 19023 37
imp 38 19024
all 19025
= 14789 14819
imp 19027 109
ind 38
subst 18565 14819 1 14823 1822
subst 1621 14789 1 19030 17840
intro 19031
mp 19028 19029 19032
= 17876 9
inj 25 8
law 19035
+ 117 6
= 19037 1
subst 19038 17580 9 17599 1822
= 1 19037
addS 17 1
law 19041
refl 19022
law 19043
subst 19040 19022 17876 19042 19044
subst 17879 19022 9 19039 19045
mp 19034 19036 19046
mp 36 1822 19047
intro 19048
intro 19049
gen 19050
mp 19026 19033 19051
gen 19052
gen 19053
mp 41 19021 19054
intro 19055
+ 117 18
= 19057 1
+ 18683 5
= 19059 1
+ 12215 1
+ 17 117
+ 19062 1
= 19063 12926
spec 12164 17 12165
spec 19064 1 19065
= 19059 13
spec 6825 5 6826
refl 19
law 19069
subst 19067 18 12215 19068 19070
subst 19060 19061 31 19066 19071
= 1 19059
+ 18683 1
= 19074 12925
spec 6880 5 6881
spec 19075 1 19076
subst 19073 19 20 19077 19070
subst 19058 19 31 19072 19078
gen 19079
gen 19080
gen 19081
mp 35 19056 19082
intro 19083
+ 17 13
+ 140 17
= 1 19086
spec 6880 1 6881
spec 12163 5 19088
refl 26
law 19090
subst 19087 26 19085 19089 19091
= 19057 118
refl 20
law 19094
subst 19093 8 13 12461 19095
subst 19058 19085 26 19092 19096
subst 19060 20 26 19097 19077
gen 19098
gen 19099
gen 19100
mp 30 19084 19101
intro 19102
+ 18 198
+ 17 17580
= 19104 19105
imp 21 19106
all 19107
+ 8 0
+ 5 14819
= 19109 19110
ind 21
+ 18 0
= 19113 1
= 18 25
= 1 14789
refl 14819
law 19117
subst 19116 14819 1 14823 19118
refl 8
law 19120
subst 19115 1 14819 19119 19121
add0 8
law 19123
subst 19114 8 19110 19122 19124
mp 19111 19112 19125
+ 18683 6
= 19127 1
s 19
s 19059
= 19130 1
s 20
s 19057
= 19133 1
+ 17 9
+ 117 17594
= 19136 118
refl 19135
law 19138
subst 19137 9 17580 17602 19139
= 1 19136
addS 17 8
law 19142
subst 19141 19135 19132 19143 19139
subst 19134 19135 19105 19140 19144
= 19130 198
refl 19129
law 19147
subst 19146 19 20 1822 19148
subst 19131 19132 19105 19145 19149
addS 18 1
law 19151
subst 19128 19129 19105 19150 19152
intro 19153
gen 19154
mp 19108 19126 19155
gen 19156
gen 19157
mp 24 19103 19158
intro 19159
= 17580 14761
imp 14 19161
all 19162
= 14819 2
ind 14
+ 0 5
= 1 19166
refl 2
law 19168
subst 19167 2 1 18585 19169
subst 18563 1 2 19170 14823
mp 19164 19165 19171
s 13
= 1 14764
spec 11 1 1822
spec 10 5 19175
subst 19174 14761 19173 19176 14835
= 17594 198
refl 9
law 19179
subst 19178 8 13 1822 19180
subst 17595 19173 14761 19177 19181
subst 17836 9 14761 19182 17599
intro 19183
gen 19184
mp 19163 19172 19185
gen 19186
mp 16 19160 19187
intro 19188
+ 6 198
s 17580
= 19190 19191
imp 10 19192
all 19193
+ 198 0
= 19195 14820
ind 10
+ 6 0
= 19198 1
subst 17780 1 14819 19119 17799
add0 198
law 19201
subst 19199 198 14820 19200 19202
mp 19196 19197 19203
+ 173 6
= 19205 1
s 7
s 14767
= 19208 1
s 9
s 17594
= 19211 198
refl 19210
law 19213
subst 19212 9 17580 17602 19214
= 19208 198
refl 19207
law 19217
subst 19216 7 9 1822 19218
subst 19209 19210 19191 19215 19219
addS 6 1
law 19221
subst 19206 19207 19191 19220 19222
intro 19223
gen 19224
mp 19194 19204 19225
gen 19226
mp 12 19189 19227
intro 19228
+ 0 198
= 19230 198
imp 3 19231
all 19232
+ 0 0
= 19234 0
ind 3
add0 0
law 19237
mp 19235 19236 19238
+ 0 6
= 19240 1
s 2
s 19166
= 19243 198
refl 19242
law 19245
subst 19244 2 1 1822 19246
addS 0 1
law 19248
subst 19241 19242 198 19247 19249
intro 19250
gen 19251
mp 19233 19239 19252
mp 4 19229 19253"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 12 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))) → (n3 = (Nat.succ 0))))))))) :=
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
