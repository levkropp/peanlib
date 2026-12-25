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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n4
+ 5 0
s 1
= 6 7
imp 8 3
all 9
imp 10 3
v n1
= 12 1
imp 11 13
v n2
= 15 1
imp 16 13
s 7
+ 18 0
* 7 12
s 20
= 19 21
imp 22 3
all 23
imp 24 3
* 0 21
+ 26 7
= 15 27
imp 28 3
all 29
imp 30 3
imp 31 3
imp 25 32
imp 33 3
s 15
+ 35 0
v n7
= 36 37
imp 38 3
all 39
imp 40 3
s 12
+ 42 0
v n3
* 35 44
s 45
= 43 46
imp 47 3
all 48
imp 49 3
* 0 46
+ 51 12
= 5 52
imp 53 3
all 54
imp 55 3
imp 56 3
imp 50 57
imp 58 3
v n9
* 12 60
s 61
+ 62 0
s 35
* 64 44
s 65
= 63 66
imp 67 3
all 68
imp 69 3
* 0 66
+ 71 61
= 5 72
imp 73 3
all 74
imp 75 3
imp 76 3
imp 70 77
imp 78 3
imp 59 79
imp 41 80
all 81
all 82
s 44
+ 84 0
v n5
s 86
* 87 12
s 88
= 85 89
imp 90 3
all 91
imp 92 3
* 0 89
+ 94 44
= 15 95
imp 96 3
all 97
imp 98 3
imp 99 3
imp 93 100
imp 101 3
imp 102 3
imp 83 103
imp 104 3
imp 105 3
imp 34 106
imp 107 3
imp 108 3
all 109
imp 110 3
imp 111 3
all 112
imp 113 3
* 0 12
= 115 44
imp 116 3
imp 114 117
imp 118 3
imp 119 3
all 120
imp 121 3
= 19 5
imp 123 3
all 124
imp 125 3
imp 16 3
* 5 0
= 128 12
imp 129 3
all 130
imp 131 3
imp 132 3
imp 127 133
imp 126 134
imp 135 3
imp 122 136
imp 137 3
imp 138 3
imp 17 139
imp 140 3
imp 141 3
imp 14 142
imp 143 3
imp 144 3
all 145
imp 146 3
= 43 15
imp 148 3
all 149
imp 150 3
imp 147 151
all 152
imp 4 153
all 154
all 155"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 619 112
imp 941 89
all 942
imp 943 89
s 146
+ 945 1
= 946 148
imp 947 89
all 948
imp 949 89
imp 108 950
imp 298 951
imp 944 952
all 953
all 954
all 955
all 956
= 722 859
imp 958 89
all 959
imp 960 89
+ 864 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 89
imp 853 970
imp 971 89
imp 972 89
imp 232 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 169 576
imp 982 89
all 983
imp 984 89
* 5 747
s 986
+ 987 1
= 988 258
imp 989 89
all 990
imp 991 89
+ 263 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 251 1000
imp 985 1001
all 1002
all 1003
* 620 5
s 1005
= 722 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1004 1020
imp 1021 89
imp 1022 89
imp 232 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
* 1 112
= 5 1032
imp 1033 89
imp 1031 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 981 1039
all 1040
all 1041
all 1042
imp 845 302
all 1044
all 1045
imp 302 1046
all 1047
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 192 108
imp 1052 1053
all 1054
all 1055
= 619 1006
imp 1057 89
all 1058
imp 1059 89
+ 1011 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1004 1069
imp 1070 89
imp 1071 89
imp 232 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1031 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 780
s 1087
+ 1088 1
= 1089 258
imp 1090 89
all 1091
imp 1092 89
+ 263 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 251 1101
imp 740 1102
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 232 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 747 569
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 252 112
s 1125
+ 1126 1
+ 569 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 747
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 846 5
s 1171
= 619 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 985 1102
all 1198
all 1199
imp 1200 1020
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1052
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 289 252
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 217 252
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 944 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 217 5
imp 1246 89
all 1247
imp 1248 89
imp 845 186
all 1250
all 1251
imp 1249 1252
all 1253
+ 252 1
= 1255 51
imp 1256 89
all 1257
imp 1258 89
= 17 0
imp 1259 1260
= 112 0
imp 1262 1260
v n10
* 5 1264
s 1265
+ 1266 1
= 1267 258
imp 1268 89
all 1269
imp 1270 89
+ 263 1265
= 127 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 251 1279
imp 1167 1280
all 1281
all 1282
= 722 1172
imp 1284 89
all 1285
imp 1286 89
+ 1177 112
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1283 1296
imp 1297 89
imp 1298 89
imp 232 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
* 1 17
= 1308 127
imp 1309 89
imp 1307 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1262 89
* 252 1
= 1317 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1236 1323
imp 1324 89
imp 1315 1325
imp 1326 89
imp 1327 89
imp 1263 1328
imp 1329 89
imp 1330 89
imp 1261 1331
imp 1332 89
= 64 112
imp 1211 1334
imp 1333 1335
all 1336
all 1337
all 1338
all 1339
all 1340
= 128 51
imp 1342 89
all 1343
imp 1344 89
= 5 0
imp 1345 1346
imp 1260 1346
imp 1334 89
imp 1211 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
= 217 127
imp 1355 89
all 1356
imp 1357 89
imp 1260 89
* 127 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1358 1366
imp 1367 89
imp 1354 1368
imp 1369 89
imp 1370 89
imp 1348 1371
imp 1372 89
imp 1373 89
imp 1347 1374
imp 1375 89
imp 1376 1347
all 1377
all 1378
all 1379
all 1380
imp 1376 89
all 1382
hyp
imp 1345 89
imp 1211 89
all 1386
imp 740 1280
all 1388
all 1389
imp 1390 834
imp 1391 89
imp 1392 89
imp 232 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
spec 892 112 1384
spec 1404 5 1405
= 722 127
imp 1407 89
all 1408
imp 1409 89
= 722 5
imp 1411 89
all 1412
imp 1413 89
= 619 17
imp 1415 89
all 1416
imp 1417 89
= 619 5
imp 1419 89
all 1420
imp 1421 89
imp 108 1422
imp 1418 1423
+ 620 1
= 1425 17
imp 1426 89
all 1427
imp 1428 89
= 1425 5
imp 1430 89
all 1431
imp 1432 89
imp 108 1433
imp 1429 1434
all 1435
spec 125 168 1384
spec 1436 1 1437
spec 1424 112 1438
imp 1307 1422
v n11
* 5 1441
s 1442
+ 1443 1
= 1444 258
imp 1445 89
all 1446
imp 1447 89
+ 263 1442
= 127 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 251 1456
imp 740 1457
all 1458
all 1459
imp 1460 834
imp 1461 89
imp 1462 89
imp 232 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 186
all 1472
spec 1253 127 1384
imp 1259 89
+ 569 1
= 1476 5
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
= 7 569
imp 1482 89
all 1483
imp 1484 89
imp 1481 1485
spec 616 127 1384
spec 1486 51 1487
mp 1475 1488 1384
mp 1236 1474 1489
spec 1473 17 1490
spec 1440 1 1491
mp 1211 1492 1384
mp 1414 1439 1493
spec 1055 1 1384
spec 1054 112 1495
spec 552 5 1384
= 1476 51
imp 1498 89
all 1499
imp 1500 89
imp 1501 1262
= 127 0
imp 1503 1262
= 169 780
imp 1505 89
all 1506
imp 1507 89
imp 1508 1457
all 1509
all 1510
s 576
* 1512 5
s 1513
= 722 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 112
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1511 1528
imp 1529 89
imp 1530 89
imp 232 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
= 1032 252
imp 1540 89
imp 1539 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
= 217 569
imp 1547 89
all 1548
imp 1549 89
imp 1503 89
* 569 1
= 1552 112
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1550 1558
imp 1559 89
imp 1546 1560
imp 1561 89
imp 1562 89
imp 1504 1563
imp 1564 89
imp 1565 89
imp 1502 1566
imp 1567 89
imp 1307 1309
imp 1568 1569
+ 576 1
= 1571 51
imp 1572 89
all 1573
imp 1574 89
imp 1575 1503
= 252 0
imp 1577 1503
= 169 1264
imp 1579 89
all 1580
imp 1581 89
v n12
* 5 1583
s 1584
+ 1585 1
= 1586 258
imp 1587 89
all 1588
imp 1589 89
+ 263 1584
= 127 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 251 1598
imp 1582 1599
all 1600
all 1601
s 747
* 1603 5
s 1604
= 722 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 112
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1602 1619
imp 1620 89
imp 1621 89
imp 232 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1308 569
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 217 576
imp 1638 89
all 1639
imp 1640 89
imp 1577 89
* 576 1
= 1643 17
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1578 1654
imp 1655 89
imp 1656 89
imp 1576 1657
imp 1658 89
= 64 252
imp 1539 1660
imp 1659 1661
all 1662
+ 747 1
= 1664 51
imp 1665 89
all 1666
imp 1667 89
imp 1668 1260
= 569 0
imp 1670 1260
v n13
* 5 1672
s 1673
+ 1674 1
= 1675 258
imp 1676 89
all 1677
imp 1678 89
+ 263 1673
= 127 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 251 1687
imp 1167 1688
all 1689
all 1690
imp 1691 1296
imp 1692 89
imp 1693 89
imp 232 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
= 1308 576
imp 1703 89
imp 1702 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 217 747
imp 1710 89
all 1711
imp 1712 89
imp 1670 89
* 747 1
= 1715 17
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1713 1721
imp 1722 89
imp 1709 1723
imp 1724 89
imp 1725 89
imp 1671 1726
imp 1727 89
imp 1728 89
imp 1669 1729
imp 1730 89
imp 985 1599
all 1732
all 1733
imp 1734 1020
imp 1735 89
imp 1736 89
imp 232 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
= 64 569
imp 1745 1746
imp 1731 1747
all 1748
all 1749
+ 780 1
= 1751 51
imp 1752 89
all 1753
imp 1754 89
imp 1755 1260
v n14
* 5 1757
s 1758
+ 1759 1
= 1760 258
imp 1761 89
all 1762
imp 1763 89
+ 263 1758
= 127 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
imp 251 1772
imp 1167 1773
all 1774
all 1775
imp 1776 1296
imp 1777 89
imp 1778 89
imp 232 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 1310
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 217 780
imp 1793 89
all 1794
imp 1795 89
* 780 1
= 1797 17
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1316 1802
imp 1796 1803
imp 1804 89
imp 1792 1805
imp 1806 89
imp 1807 89
imp 1263 1808
imp 1809 89
imp 1810 89
imp 1756 1811
imp 1812 89
imp 985 1688
all 1814
all 1815
imp 1816 1020
imp 1817 89
imp 1818 89
imp 232 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 1334
imp 1813 1828
all 1829
all 1830
all 1831
spec 1340 127 1384
spec 1832 112 1833
spec 1750 17 1834
spec 1663 5 1835
spec 1570 1 1836
mp 1333 1837 1384
mp 1211 1838 1384
mp 1334 1497 1839
intro 1840
mp 554 1496 1841
mp 1316 1842 1384
mp 421 1494 1843
mp 1410 1384 1844
intro 1845
gen 1846
mp 1387 1406 1847
intro 1848
dne 1849
mp 797 1384 1850
intro 1851
= 7 127
imp 1853 89
all 1854
imp 1855 89
= 1 17
= 64 127
imp 1858 89
imp 1307 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
= 1317 5
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1316 1869
imp 1236 1870
imp 1871 89
imp 1864 1872
imp 1873 89
imp 1874 89
imp 1263 1875
imp 1876 89
imp 1877 89
imp 1261 1878
imp 1879 89
imp 1880 1261
imp 1501 1346
imp 1503 1346
imp 985 1457
all 1884
all 1885
imp 1886 1020
imp 1887 89
imp 1888 89
imp 232 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1660 89
imp 1897 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 1552 5
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1551 1908
imp 1550 1909
imp 1910 89
imp 1903 1911
imp 1912 89
imp 1913 89
imp 1883 1914
imp 1915 89
imp 1916 89
imp 1882 1917
imp 1918 89
imp 1919 1882
all 1920
imp 1575 1346
imp 1745 1349
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
= 1643 5
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1359 1932
imp 1641 1933
imp 1934 89
imp 1927 1935
imp 1936 89
imp 1937 89
imp 1348 1938
imp 1939 89
imp 1940 89
imp 1922 1941
imp 1942 89
imp 1943 1922
all 1944
all 1945
spec 1380 112 1384
spec 1946 17 1947
spec 1921 5 1948
spec 1881 1 1949
mp 1376 1950 1384
mp 1345 1951 1384
refl 5
law 1953
subst 1857 5 0 1952 1954
= 0 17
imp 1956 89
= 2 112
imp 1958 89
all 1959
imp 1960 89
= 0 1
imp 1962 89
imp 1963 302
imp 97 1964
spec 210 0 1384
spec 1965 17 1966
spec 97 17 1384
mp 1961 1967 1968
refl 0
law 1970
subst 191 0 17 1384 1971
mp 1260 1384 1972
intro 1973
mp 1957 1969 1974
subst 1856 0 5 1955 1975
mp 797 1384 1976
intro 1977
mp 1385 1852 1978
intro 1979
dne 1980
mp 797 1384 1981
intro 1982
gen 1983
mp 1383 1384 1984
intro 1985
dne 1986
intro 1987
gen 1988
intro 1989
gen 1990
gen 1991
intro 1992
mp 1345 1384 1384
intro 1994
mp 1367 1384 1384
intro 1996
intro 1997
mp 1369 1384 1998
intro 1999
dne 2000
mp 1367 1995 2001
intro 2002
mp 1354 1384 1384
intro 2004
intro 2005
mp 1369 1384 2006
intro 2007
dne 2008
mp 1354 2003 2009
intro 2010
mp 1370 1384 1384
intro 2012
intro 2013
mp 1372 1384 2014
intro 2015
dne 2016
mp 1370 2011 2017
intro 2018
mp 1348 1384 1384
intro 2020
intro 2021
mp 1372 1384 2022
intro 2023
dne 2024
mp 1348 2019 2025
intro 2026
mp 1373 1384 1384
intro 2028
intro 2029
mp 1375 1384 2030
intro 2031
dne 2032
mp 1373 2027 2033
intro 2034
mp 1347 1384 1384
intro 2036
intro 2037
mp 1375 1384 2038
intro 2039
dne 2040
mp 1347 2035 2041
intro 2042
mp 1376 2043 1384
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
gen 2049
mp 1381 1993 2050
intro 2051
* 5 17
= 2053 127
imp 1283 1186
imp 2055 89
imp 2056 89
imp 232 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
= 619 1514
imp 2066 89
all 2067
imp 2068 89
+ 1519 127
= 17 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 2077 89
imp 1511 2078
imp 2079 89
imp 2080 89
imp 232 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 1539 104
imp 2089 2090
= 619 1605
imp 2092 89
all 2093
imp 2094 89
+ 1610 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1602 2104
imp 2105 89
imp 2106 89
imp 232 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1630 104
imp 2115 2116
all 2117
imp 1816 1069
imp 2119 89
imp 2120 89
imp 232 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1827 104
imp 2129 2130
all 2131
all 2132
spec 1085 252 1384
spec 2133 112 2134
spec 2118 1 2135
spec 2091 5 2136
mp 1307 2137 1384
mp 2065 2138 1384
subst 1540 1 5 2139 1384
intro 2140
mp 1309 1384 1384
intro 2142
intro 2143
mp 1311 1384 2144
intro 2145
dne 2146
mp 1309 2141 2147
intro 2148
mp 1307 1384 1384
intro 2150
intro 2151
mp 1311 1384 2152
intro 2153
dne 2154
mp 1307 2149 2155
intro 2156
mp 1312 2157 1384
mp 2054 1384 2158
intro 2159
gen 2160
mp 1314 1384 2161
intro 2162
dne 2163
intro 2164
mp 1324 1384 1384
intro 2166
intro 2167
mp 1326 1384 2168
intro 2169
dne 2170
mp 1324 2165 2171
intro 2172
mp 1315 1384 1384
intro 2174
intro 2175
mp 1326 1384 2176
intro 2177
dne 2178
mp 1315 2173 2179
intro 2180
mp 1327 1384 1384
intro 2182
intro 2183
mp 1329 1384 2184
intro 2185
dne 2186
mp 1327 2181 2187
intro 2188
mp 1263 1384 1384
intro 2190
intro 2191
mp 1329 1384 2192
intro 2193
dne 2194
mp 1263 2189 2195
intro 2196
mp 1330 1384 1384
intro 2198
intro 2199
mp 1332 1384 2200
intro 2201
dne 2202
mp 1330 2197 2203
intro 2204
mp 1261 1384 1384
intro 2206
intro 2207
mp 1332 1384 2208
intro 2209
dne 2210
mp 1261 2205 2211
intro 2212
mp 1333 2213 1384
intro 2214
intro 2215
gen 2216
gen 2217
gen 2218
gen 2219
gen 2220
mp 1341 2052 2221
intro 2222
+ 256 1
= 2224 5
imp 2225 89
all 2226
imp 2227 89
imp 981 2228
all 2229
imp 1251 2230
all 2231
imp 936 302
all 2233
ind 1251
= 1 5
imp 236 830
all 2237
all 2238
imp 2239 925
imp 2240 89
imp 2241 89
imp 232 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 937
spec 939 5 1384
spec 2251 1 2252
mp 936 2253 1384
refl 1
law 2255
subst 2236 1 51 2254 2256
spec 92 51 1384
subst 302 51 1 2257 2258
intro 2259
gen 2260
mp 2234 2235 2261
imp 1031 89
all 2263
imp 1116 89
all 2265
imp 2266 89
spec 892 17 1384
spec 2267 5 2268
s 356
+ 2270 1
= 2271 17
imp 2272 89
all 2273
imp 2274 89
= 2271 6
imp 2276 89
all 2277
imp 2278 89
+ 857 1
= 2280 168
imp 2281 89
all 2282
imp 2283 89
= 2280 5
imp 2285 89
all 2286
imp 2287 89
imp 186 2288
imp 2284 2289
s 620
+ 2291 1
= 2292 17
imp 2293 89
all 2294
imp 2295 89
= 2292 5
imp 2297 89
all 2298
imp 2299 89
imp 108 2300
imp 2296 2301
all 2302
spec 125 256 1384
spec 2303 193 2304
spec 2290 5 2305
= 2280 6
imp 2307 89
all 2308
imp 2309 89
imp 1422 2310
spec 175 168 1384
spec 2311 1 2312
imp 1170 1296
imp 2314 89
imp 2315 89
imp 232 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 1422
spec 2325 1 1384
mp 1031 2326 1384
mp 1414 2313 2327
mp 2279 2306 2328
= 169 1512
imp 2330 89
all 2331
imp 2332 89
imp 2333 1001
all 2334
all 2335
* 2291 5
s 2337
= 619 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 127
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 89
imp 2336 2352
imp 2353 89
imp 2354 89
imp 232 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 722 356
imp 2364 89
all 2365
imp 2366 89
= 619 618
imp 2368 89
all 2369
imp 2370 89
= 169 1603
imp 2372 89
all 2373
imp 2374 89
imp 2375 1102
all 2376
all 2377
s 846
* 2379 5
s 2380
= 722 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 112
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 89
imp 2378 2395
imp 2396 89
imp 2397 89
imp 232 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 186
imp 1197 2407
imp 2371 2408
imp 1236 2409
= 1425 620
imp 2411 89
all 2412
imp 2413 89
imp 1508 1280
all 2415
all 2416
imp 2417 2078
imp 2418 89
imp 2419 89
imp 232 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
s 780
= 169 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 1280
all 2434
all 2435
s 1512
* 2437 5
s 2438
= 722 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 112
= 17 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
imp 2452 89
imp 2436 2453
imp 2454 89
imp 2455 89
imp 232 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 186
imp 2428 2465
imp 2414 2466
imp 1550 2467
all 2468
+ 846 1
= 2470 112
imp 2471 89
all 2472
imp 2473 89
imp 1582 1457
all 2475
all 2476
imp 2477 2104
imp 2478 89
imp 2479 89
imp 232 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 1897 186
imp 2488 2489
imp 2474 2490
imp 1641 2491
all 2492
all 2493
imp 1167 1599
all 2495
all 2496
imp 2497 1186
imp 2498 89
imp 2499 89
imp 232 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 1745 186
imp 2508 2509
imp 944 2510
imp 1713 2511
all 2512
all 2513
all 2514
spec 1244 112 1384
spec 2515 17 2516
spec 2494 168 2517
spec 2469 1 2518
spec 2410 5 2519
mp 1358 2520 1384
spec 92 168 1384
mp 2367 2521 2522
mp 1031 2523 1384
mp 2363 2524 1384
mp 436 2329 2525
mp 2275 1384 2526
intro 2527
gen 2528
mp 2264 2269 2529
intro 2530
dne 2531
intro 2532
gen 2533
intro 2534
gen 2535
mp 2232 2262 2536
intro 2537
gen 2538
mp 1254 2223 2539
intro 2540
* 17 252
+ 2542 1
= 2543 5
imp 2544 89
all 2545
imp 2546 89
= 169 2542
imp 2548 89
all 2549
imp 2550 89
* 112 569
= 722 2552
imp 2553 89
all 2554
imp 2555 89
+ 2552 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
imp 2561 1414
imp 2556 2562
all 1424
* 5 127
spec 125 6 1384
spec 2564 2565 2566
spec 2563 1 2567
* 51 17
s 2569
+ 2570 1
= 2571 2542
imp 2572 89
all 2573
imp 2574 89
= 169 2570
imp 2576 89
all 2577
imp 2578 89
* 51 112
s 2580
= 722 2581
imp 2582 89
all 2583
imp 2584 89
+ 2581 1
= 2586 5
imp 2587 89
all 2588
imp 2589 89
imp 2590 1414
imp 2585 2591
spec 2564 219 2566
spec 2592 2565 2593
= 6 219
= 168 1
imp 2596 1414
spec 110 6 1384
spec 2597 219 2598
+ 51 5
= 1 2570
= 2570 1
+ 5 51
= 25 42
spec 15 5 1384
spec 2604 51 2605
+ 17 51
= 1 2607
= 2607 1
+ 5 0
s 2610
+ 17 0
s 2612
= 2613 193
add0 5
law 2615
refl 2611
law 2617
subst 2614 2610 5 2616 2618
addS 5 0
law 2620
subst 2609 2611 6 2619 2621
refl 2603
law 2623
subst 2608 2603 6 2622 2624
= 2570 193
spec 56 5 1384
refl 219
law 2628
subst 2626 218 5 2627 2629
subst 2602 6 2603 2625 2630
subst 2602 2603 2600 2606 2631
subst 2601 219 2600 2632 2629
subst 2596 2603 2600 2606 2625
subst 2596 2600 219 2633 2634
mp 2595 2599 2635
mp 2579 2594 2636
* 252 17
+ 2638 1
= 2639 2542
imp 2640 89
all 2641
imp 2642 89
= 2571 2638
imp 2644 89
all 2645
imp 2646 89
* 569 112
= 2586 2648
imp 2649 89
all 2650
imp 2651 89
+ 2648 1
= 2653 5
imp 2654 89
all 2655
imp 2656 89
imp 2657 2590
imp 2652 2658
* 51 127
s 2660
+ 2661 1
= 2662 17
imp 2663 89
all 2664
imp 2665 89
= 2662 5
imp 2667 89
all 2668
imp 2669 89
imp 108 2670
imp 2666 2671
all 2672
* 127 5
spec 125 219 1384
spec 2673 2674 2675
spec 2659 2565 2676
= 25 17
imp 2678 89
all 2679
imp 2680 89
* 569 5
= 2586 2682
imp 2683 89
all 2684
imp 2685 89
imp 121 2686
imp 550 2687
imp 1550 2688
* 576 5
= 2571 2690
imp 2691 89
all 2692
imp 2693 89
imp 108 2694
imp 298 2695
imp 1641 2696
all 2697
= 217 112
imp 2699 89
all 2700
imp 2701 89
= 2571 148
imp 2703 89
all 2704
imp 2705 89
imp 108 2706
imp 298 2707
imp 2702 2708
all 2709
all 2710
spec 956 51 1384
spec 2711 127 2712
spec 2698 5 2713
spec 2689 5 2714
mp 1236 2715 1384
imp 2417 1528
imp 2717 89
imp 2718 89
imp 232 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 302
imp 1471 302
all 2729
spec 1047 127 1384
= 289 216
imp 2732 89
all 2733
imp 2734 89
imp 1249 302
imp 2735 2736
imp 108 302
imp 298 2738
all 2739
spec 125 51 1384
spec 2740 216 2741
spec 2737 127 2742
spec 102 51 1384
mp 2735 2743 2744
mp 1236 2745 1384
mp 1223 2731 2746
spec 2730 112 2747
spec 2728 5 2748
mp 1197 2749 1384
mp 298 2716 2750
spec 92 5 1384
mp 2681 2751 2752
mp 2647 2677 2753
= 2674 2565
= 2638 1
imp 2756 2657
spec 110 2674 1384
spec 2757 2565 2758
* 1 252
= 1317 2760
spec 66 127 1384
spec 2761 5 2762
mp 2755 2759 2763
mp 2643 2754 2764
mp 2575 2637 2765
mp 2551 2568 2766
* 127 576
s 2768
+ 2769 1
= 2770 2381
imp 2771 89
all 2772
imp 2773 89
+ 2386 2768
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 2782 89
imp 2378 2783
imp 2784 89
imp 2785 89
imp 232 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
= 289 569
imp 2795 89
all 2796
imp 2797 89
= 1425 127
imp 2799 89
all 2800
imp 2801 89
* 252 747
s 2803
+ 2804 1
= 2805 2439
imp 2806 89
all 2807
imp 2808 89
+ 2444 2803
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 2817 89
imp 2436 2818
imp 2819 89
imp 2820 89
imp 232 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 1307 2561
imp 2829 2830
imp 2802 2831
imp 2798 2832
= 289 576
imp 2834 89
all 2835
imp 2836 89
= 2470 252
imp 2838 89
all 2839
imp 2840 89
s 1264
= 169 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 1457
all 2847
all 2848
s 1603
* 2850 5
s 2851
= 619 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 127
= 17 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 89
imp 2849 2866
imp 2867 89
imp 2868 89
imp 232 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 1539 108
imp 2877 2878
imp 2841 2879
imp 2837 2880
all 2881
= 289 747
imp 2883 89
all 2884
imp 2885 89
+ 1512 1
= 2887 112
imp 2888 89
all 2889
imp 2890 89
s 1441
= 169 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 1599
all 2897
all 2898
s 2429
* 2900 5
s 2901
= 619 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 127
= 17 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
imp 2915 89
imp 2899 2916
imp 2917 89
imp 2918 89
imp 232 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 1745 108
imp 2927 2928
imp 2891 2929
imp 2886 2930
all 2931
all 2932
= 289 780
imp 2934 89
all 2935
imp 2936 89
imp 1691 1186
imp 2938 89
imp 2939 89
imp 232 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 1827 108
imp 2948 2949
imp 132 2950
imp 2937 2951
all 2952
all 2953
all 2954
spec 1231 127 1384
spec 2955 356 2956
spec 2933 17 2957
spec 2882 2565 2958
spec 2833 1 2959
mp 1223 2960 2746
mp 944 2961 1384
* 112 747
s 2963
+ 2964 1
= 2965 2439
imp 2966 89
all 2967
imp 2968 89
+ 2444 2963
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 89
imp 2436 2978
imp 2979 89
imp 2980 89
imp 232 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2727 2989
imp 850 1457
all 2991
all 2992
* 112 780
s 2994
+ 2995 1
= 2996 859
imp 2997 89
all 2998
imp 2999 89
+ 864 2994
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 3000 3006
imp 3007 89
imp 3008 89
imp 2993 3009
imp 3010 89
imp 3011 89
imp 232 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 1471 3020
all 3021
spec 887 127 1384
spec 3022 112 3023
spec 2990 5 3024
mp 1197 3025 1384
mp 2794 2962 3026
mp 1211 3027 1384
mp 2547 2767 3028
intro 3029
intro 3030
intro 3031
intro 3032
gen 3033
gen 3034
gen 3035
gen 3036
gen 3037
mp 1245 2541 3038
intro 3039
= 311 5
imp 3041 89
all 3042
imp 3043 89
imp 192 121
imp 3044 3045
spec 1055 5 1384
spec 3046 1 3047
= 1255 127
imp 3049 89
all 3050
imp 3051 89
= 1425 1514
imp 3053 89
all 3054
imp 3055 89
+ 1519 252
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 89
imp 2417 3065
imp 3066 89
imp 3067 89
imp 232 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 1307 3044
imp 3076 3077
imp 3052 3078
= 1476 252
imp 3080 89
all 3081
imp 3082 89
imp 1539 1052
imp 2488 3084
imp 3083 3085
all 3086
= 1571 112
imp 3088 89
all 3089
imp 3090 89
= 169 1441
imp 3092 89
all 3093
imp 3094 89
imp 3095 1599
all 3096
all 3097
* 2429 5
s 3099
= 619 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 127
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3098 3114
imp 3115 89
imp 3116 89
imp 232 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 1745 1052
imp 3125 3126
imp 3091 3127
all 3128
all 3129
imp 1827 1052
imp 2948 3131
imp 132 3132
all 3133
all 3134
all 3135
spec 1218 127 1384
spec 3136 112 3137
spec 3130 17 3138
spec 3087 5 3139
spec 3079 1 3140
mp 132 3141 1384
mp 1197 3142 1384
mp 1211 3143 1384
mp 1052 3048 3144
imp 302 1963
spec 189 0 1384
spec 3146 1 3147
imp 1307 302
mp 1223 2731 1384
spec 2730 17 3150
spec 3149 1 3151
mp 1211 3152 1384
mp 302 3148 3153
subst 2236 1 0 1384 2256
mp 1962 3154 3155
intro 3156
mp 192 3145 3157
intro 3158
intro 3159
intro 3160
intro 3161
gen 3162
gen 3163
gen 3164
gen 3165
gen 3166
mp 1232 3040 3167
intro 3168
imp 1471 89
all 3170
imp 740 1599
all 3172
all 3173
imp 3174 834
imp 3175 89
imp 3176 89
imp 232 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
spec 892 252 1384
spec 3188 1 3189
= 1360 112
imp 3191 89
all 3192
imp 3193 89
imp 1511 3065
imp 3195 89
imp 3196 89
imp 232 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
s 2648
+ 3206 1
= 3207 1514
imp 3208 89
all 3209
imp 3210 89
+ 1519 2648
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3219 89
imp 1511 3220
imp 3221 89
imp 3222 89
imp 232 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
* 576 127
s 3232
+ 3233 1
= 3234 1605
imp 3235 89
all 3236
imp 3237 89
+ 1610 3232
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 3246 89
imp 1602 3247
imp 3248 89
imp 3249 89
imp 232 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 2674 1
imp 1630 3259
imp 3258 3260
imp 3095 1688
all 3262
all 3263
imp 3264 3114
imp 3265 89
imp 3266 89
imp 232 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 722 3100
imp 3276 89
all 3277
imp 3278 89
+ 3105 112
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 3264 3288
imp 3289 89
imp 3290 89
imp 232 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 104
imp 3275 3300
all 3301
imp 985 1773
all 3303
all 3304
imp 3305 1069
imp 3306 89
imp 3307 89
imp 232 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3305 1020
imp 3317 89
imp 3318 89
imp 232 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 104
imp 3316 3328
all 3329
all 3330
spec 1085 569 1384
spec 3331 127 3332
spec 3302 311 3333
spec 3261 17 3334
imp 568 1599
all 3336
all 3337
* 356 5
s 3339
= 3234 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 3232
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3338 3354
imp 3355 89
imp 3356 89
imp 232 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
+ 1441 576
= 169 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 1599
all 3371
all 3372
* 576 112
s 3374
+ 3375 1
+ 780 252
s 3377
* 3378 5
s 3379
= 3376 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 3374
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3373 3394
imp 3395 89
imp 3396 89
imp 232 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 1745 3405
imp 740 1688
all 3407
all 3408
imp 3409 834
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 1583 569
= 169 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 1688
all 3426
all 3427
* 747 112
s 3429
+ 3430 1
+ 1264 127
s 3432
* 3433 5
s 3434
= 3431 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 3429
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
imp 3448 89
imp 3428 3449
imp 3450 89
imp 3451 89
imp 232 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3420 3460
all 3461
= 2470 1605
imp 3463 89
all 3464
imp 3465 89
+ 1610 569
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
imp 2477 3475
imp 3476 89
imp 3477 89
imp 232 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3098 3288
imp 3487 89
imp 3488 89
imp 232 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 740 1773
all 3498
all 3499
imp 3500 834
imp 3501 89
imp 3502 89
imp 232 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
+ 1672 569
= 169 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 1773
all 3517
all 3518
+ 1441 127
s 3520
* 3521 5
s 3522
= 1127 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 1125
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 89
imp 3519 3537
imp 3538 89
imp 3539 89
imp 232 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3511 3548
all 3549
all 3550
imp 3497 3551
v n15
* 5 3553
s 3554
+ 3555 1
= 3556 258
imp 3557 89
all 3558
imp 3559 89
+ 263 3554
= 127 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 251 3568
imp 740 3569
all 3570
all 3571
imp 3572 834
imp 3573 89
imp 3574 89
imp 232 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 1121 3569
all 3584
all 3585
imp 3586 1145
imp 3587 89
imp 3588 89
imp 232 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3583 3597
all 3598
all 3599
imp 3420 3600
all 3601
spec 1162 569 1384
spec 3602 252 3603
spec 3552 112 3604
mp 3486 3605 1384
spec 3462 5 3606
spec 3406 1 3607
mp 1471 3608 1384
subst 3365 532 127 1384 3609
mp 3231 3335 3610
mp 3205 3611 1384
= 311 311
= 1360 2674
imp 3614 89
spec 3615 1 1384
refl 311
law 3617
mp 3613 3616 3618
intro 3619
subst 1868 311 17 3612 3620
mp 3194 1384 3621
intro 3622
gen 3623
mp 3171 3190 3624
intro 3625
dne 3626
mp 315 1384 3627
intro 3628
gen 3629
mp 131 1384 3630
intro 3631
dne 3632
intro 3633
intro 3634
intro 3635
gen 3636
gen 3637
gen 3638
gen 3639
gen 3640
mp 1219 3169 3641
intro 3642
imp 850 1102
all 3644
all 3645
imp 3646 970
imp 3647 89
imp 3648 89
imp 232 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
+ 747 846
= 169 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 1102
all 3663
all 3664
+ 569 618
s 3666
* 3667 5
s 3668
= 1127 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 1125
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
imp 3682 89
imp 3665 3683
imp 3684 89
imp 3685 89
imp 232 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3657 3694
all 3695
imp 1158 3696
all 3697
imp 236 1001
all 3699
all 3700
imp 3701 925
imp 3702 89
imp 3703 89
imp 232 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
+ 576 0
= 169 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 1001
all 3718
all 3719
* 127 112
s 3721
+ 3722 1
+ 252 0
s 3724
* 3725 5
s 3726
= 3723 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 3721
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 89
imp 3720 3741
imp 3742 89
imp 3743 89
imp 232 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3712 3752
all 3753
ind 1158
+ 747 0
= 169 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 1102
all 3761
all 3762
+ 569 0
s 3764
* 3765 5
s 3766
= 722 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 112
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
imp 3780 89
imp 3763 3781
imp 3782 89
imp 3783 89
imp 232 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
= 1 69
= 70 17
imp 236 1102
all 3795
all 3796
imp 3797 925
imp 3798 89
imp 3799 89
imp 232 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 937
spec 939 112 1384
spec 3809 1 3810
mp 3712 3811 1384
subst 2236 1 51 3812 2256
spec 53 5 1384
subst 3794 51 1 3813 3814
refl 59
law 3816
subst 3793 59 5 3815 3817
imp 568 1102
all 3819
all 3820
= 1425 3340
imp 3822 89
all 3823
imp 3824 89
+ 3345 252
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
imp 3833 89
imp 3821 3834
imp 3835 89
imp 3836 89
imp 232 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
+ 112 0
= 1 3846
add0 17
law 3848
refl 2612
law 3850
subst 3847 2612 17 3849 3851
subst 3845 17 2612 3852 1384
subst 3792 5 59 3818 3853
intro 3854
gen 3855
mp 3754 3755 3856
imp 985 1280
all 3858
all 3859
imp 3860 1020
imp 3861 89
imp 3862 89
imp 232 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 5 2760
imp 3872 89
imp 3871 3873
imp 3874 89
imp 3875 89
all 3876
imp 2333 1280
all 3878
all 3879
= 722 2338
imp 3881 89
all 3882
imp 3883 89
+ 2343 112
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 3880 3893
imp 3894 89
imp 3895 89
imp 232 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 1167 1457
all 3905
all 3906
imp 3907 1296
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
* 1 569
= 5 3919
imp 3920 89
imp 3918 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3904 3926
imp 2993 970
imp 3928 89
imp 3929 89
imp 232 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
* 1 576
= 5 3939
imp 3940 89
imp 1745 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3938 3946
all 3947
spec 1042 127 1384
spec 3948 5 3949
spec 3927 1 3950
mp 3657 3951 1384
+ 780 1512
= 169 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 1280
all 3958
all 3959
* 569 127
s 3961
+ 3962 1
+ 576 620
s 3964
* 3965 5
s 3966
= 3963 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 3961
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3960 3981
imp 3982 89
imp 3983 89
imp 232 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
+ 1264 1603
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 1457
all 3998
all 3999
s 3658
* 4001 5
s 4002
= 722 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 112
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4000 4017
imp 4018 89
imp 4019 89
imp 232 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
* 311 252
* 2674 569
= 4030 1
* 112 2760
* 127 894
= 4033 1360
subst 1857 5 2760 1384 1954
refl 4032
law 4036
subst 4034 2760 5 4035 4037
* 1 854
= 1 4033
= 4033 1
* 1032 252
* 2565 1
* 5 1360
= 4043 4044
spec 86 1 1384
spec 85 112 4046
spec 4045 252 4047
= 4030 3919
* 1 127
= 1360 4050
spec 66 112 1384
spec 4051 1 4052
refl 4029
law 4054
subst 4049 311 1032 4053 4055
= 1 4030
* 2674 1
* 127 59
= 4058 4059
* 252 5
* 4061 1
* 252 59
= 4062 4063
all 4064
spec 86 112 1384
spec 4065 1 4066
spec 4060 252 4067
subst 4057 4029 4032 4068 4055
subst 4041 4029 4042 4056 4069
subst 4041 4042 4039 4048 4070
subst 4040 4032 4039 4071 4037
subst 4031 4042 4039 4048 4056
subst 4031 4039 4032 4072 4073
subst 4031 4032 148 4038 4074
imp 568 1457
all 4076
all 4077
* 3232 780
s 4079
+ 4080 1
= 4081 3340
imp 4082 89
all 4083
imp 4084 89
+ 3345 4079
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 4078 4094
imp 4095 89
imp 4096 89
imp 232 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
s 133
+ 127 168
+ 252 112
s 4108
= 4109 1
+ 17 127
+ 51 4111
+ 252 356
= 1 4113
= 4113 1
+ 51 17
+ 127 4116
+ 51 112
+ 252 4118
= 4119 1
+ 51 133
+ 51 4108
= 4122 289
+ 1 252
= 1255 4124
spec 15 127 1384
spec 4125 17 4126
refl 4121
law 4128
subst 4123 133 4111 4127 4129
+ 252 289
+ 51 1255
= 4131 4132
+ 569 8
+ 5 1476
= 4134 4135
all 4136
spec 34 127 1384
spec 4137 51 4138
spec 4133 17 4139
subst 4120 4121 4112 4130 4140
= 4113 1255
= 356 1
+ 1 112
= 113 4144
spec 15 17 1384
spec 4145 51 4146
+ 112 51
= 1 4148
= 4148 1
s 3846
= 4151 193
refl 2613
law 4153
subst 4152 2612 17 3849 4154
addS 17 0
law 4156
subst 4150 2613 168 4155 4157
refl 2607
law 4159
subst 4149 2607 168 4158 4160
subst 4143 2607 4116 4147 4161
refl 4107
law 4163
subst 4142 168 4116 4162 4164
subst 4115 4117 4112 4141 4165
subst 4114 4107 4112 4166 4164
+ 4111 51
+ 112 252
+ 4169 51
= 4170 1
+ 51 127
+ 17 4172
+ 112 289
+ 51 113
= 4174 4175
+ 127 8
+ 5 128
= 4177 4178
all 4179
spec 34 17 1384
spec 4180 51 4181
spec 4176 127 4182
+ 127 51
+ 17 4184
+ 252 51
+ 112 4186
= 4187 113
spec 4125 51 4126
refl 4185
law 4190
subst 4188 4184 4172 4189 4191
+ 4169 1
+ 112 1255
= 4193 4194
+ 127 5
+ 4196 1
= 4197 4177
all 4198
spec 23 17 1384
spec 4199 127 4200
spec 4195 51 4201
subst 4171 4185 4173 4192 4202
subst 4171 4173 4112 4183 4203
s 4111
= 1 4170
+ 4111 0
s 4207
+ 4169 0
s 4209
= 4210 193
add0 4111
law 4212
refl 4208
law 4214
subst 4211 4207 4111 4213 4215
addS 4111 0
law 4217
subst 4171 4208 4205 4216 4218
refl 4168
law 4220
subst 4206 4168 4205 4219 4221
= 4109 193
refl 4106
law 4224
subst 4223 133 4111 4127 4225
subst 4110 4205 4168 4222 4226
subst 4110 4168 4112 4204 4227
subst 4110 4112 4107 4167 4228
+ 780 576
= 169 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 1280
all 4235
all 4236
+ 576 252
s 4238
* 4239 5
s 4240
= 3207 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 2648
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4237 4255
imp 4256 89
imp 4257 89
imp 232 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
+ 1264 747
= 169 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 1457
all 4272
all 4273
s 1117
* 4275 5
s 4276
= 722 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 112
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 89
imp 4274 4291
imp 4292 89
imp 4293 89
imp 232 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
s 4267
= 169 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 1457
all 4308
all 4309
s 4275
* 4311 5
s 4312
= 2996 4313
imp 4314 89
all 4315
imp 4316 89
* 1 4313
+ 4318 2994
= 17 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4317 4324
imp 4325 89
imp 4326 89
imp 4310 4327
imp 4328 89
imp 4329 89
imp 232 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4302 4338
imp 850 1599
all 4340
all 4341
* 112 1264
s 4343
+ 4344 1
= 4345 859
imp 4346 89
all 4347
imp 4348 89
+ 864 4343
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 4342 4358
imp 4359 89
imp 4360 89
imp 232 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 3185 4369
all 4370
spec 887 252 1384
spec 4371 133 4372
spec 4339 311 4373
= 3376 4277
imp 4375 89
all 4376
imp 4377 89
+ 4282 3374
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
imp 4274 4387
imp 4388 89
imp 4389 89
imp 232 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 3918 4398
spec 4399 1 1384
mp 3871 4400 1384
mp 4266 4374 4401
subst 4105 4106 4107 4229 4402
subst 4028 4029 148 4075 4403
intro 4404
mp 3872 1384 1384
intro 4406
intro 4407
mp 3874 1384 4408
intro 4409
dne 4410
mp 3872 4405 4411
intro 4412
mp 3871 1384 1384
intro 4414
intro 4415
mp 3874 1384 4416
intro 4417
dne 4418
mp 3871 4413 4419
intro 4420
mp 3875 4421 1384
mp 3992 1384 4422
intro 4423
gen 4424
mp 3877 3952 4425
intro 4426
dne 4427
intro 4428
gen 4429
intro 4430
gen 4431
mp 3698 3857 4432
intro 4433
gen 4434
gen 4435
gen 4436
mp 1163 3643 4437
intro 4438
imp 2336 3893
imp 4440 89
imp 4441 89
imp 232 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 104
imp 2363 4451
all 4452
all 4453
imp 1084 4454
all 4455
= 619 219
imp 4457 89
all 4458
imp 4459 89
+ 224 127
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 2239 4469
imp 4470 89
imp 4471 89
imp 232 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 2250 104
imp 4480 4481
all 4482
all 4483
ind 1084
= 17 1
imp 3712 937
spec 939 17 1384
spec 4487 1 4488
mp 2250 4489 1384
subst 2236 1 51 4490 2256
spec 4487 5 4488
mp 4480 4492 1384
subst 4486 51 1 4491 4493
intro 4494
intro 4495
gen 4496
gen 4497
mp 4484 4485 4498
= 17 4050
imp 4500 89
imp 2324 4501
imp 4502 89
imp 4503 89
all 4504
imp 2727 3873
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 2406 4510
imp 850 1280
all 4512
all 4513
imp 4514 970
imp 4515 89
imp 4516 89
imp 232 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 1897 3921
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4525 4530
all 4531
spec 1042 112 1384
spec 4532 17 4533
spec 4511 5 4534
mp 2363 4535 1384
= 17 2760
imp 4537 89
imp 2727 4538
imp 4539 89
imp 4540 89
all 4541
= 619 2381
imp 4543 89
all 4544
imp 4545 89
+ 2386 127
= 17 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4546 4552
imp 4553 89
imp 4554 89
imp 2378 4555
imp 4556 89
imp 4557 89
imp 232 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 2477 1619
imp 4567 89
imp 4568 89
imp 232 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 3921
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 2464 4582
spec 3948 112 3949
spec 4583 5 4584
mp 4566 4585 1384
= 112 17
= 127 1
* 17 569
= 4589 1
= 1 112
mp 4537 1384 1384
intro 4592
intro 4593
mp 4539 1384 4594
intro 4595
dne 4596
refl 17
law 4598
subst 4591 17 2760 4597 4599
= 4589 3919
= 1425 1605
imp 4602 89
all 4603
imp 4604 89
+ 1610 252
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 2477 4614
imp 4615 89
imp 4616 89
imp 232 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4577 4486
imp 4625 4626
imp 3497 104
imp 3125 4628
all 4629
spec 4630 5 1384
spec 4627 1 4631
= 112 253
imp 4633 89
imp 2428 4634
mp 2428 1384 1384
intro 4636
intro 4637
mp 4635 1384 4638
intro 4639
dne 4640
mp 2428 4632 4641
mp 2727 1384 1384
intro 4643
intro 4644
mp 4539 1384 4645
intro 4646
dne 4647
mp 2727 4642 4648
refl 253
law 4650
subst 4601 5 1 4649 4651
subst 4590 2760 17 4600 4652
mp 4633 1384 1384
intro 4654
intro 4655
mp 4635 1384 4656
intro 4657
dne 4658
subst 4588 253 17 4653 4659
mp 4587 1384 4660
intro 4661
gen 4662
mp 4542 4586 4663
intro 4664
dne 4665
mp 37 1384 4666
intro 4667
gen 4668
mp 4505 4536 4669
intro 4670
dne 4671
intro 4672
intro 4673
gen 4674
gen 4675
intro 4676
gen 4677
mp 4456 4499 4678
gen 4679
mp 1086 4439 4680
intro 4681
+ 148 1
= 4683 17
imp 4684 89
all 4685
imp 4686 89
= 113 148
imp 4688 89
all 4689
imp 4690 89
= 128 146
imp 4692 89
all 4693
imp 4694 89
= 147 5
imp 4696 89
all 4697
imp 4698 89
imp 4699 692
imp 4695 4700
= 1255 17
imp 4702 89
all 4703
imp 4704 89
= 1255 5
imp 4706 89
all 4707
imp 4708 89
imp 108 4709
imp 4705 4710
all 4711
spec 125 17 1384
spec 4712 70 4713
spec 4701 5 4714
= 128 2674
imp 4716 89
all 4717
imp 4718 89
imp 302 4719
spec 332 17 1384
spec 4720 1 4721
spec 1965 1 1966
spec 97 1 1384
mp 97 4723 4724
subst 191 0 1 1384 1971
mp 191 1384 4726
intro 4727
mp 1963 4725 4728
mp 302 4722 4729
mp 4691 4715 4730
= 148 1
imp 4732 4699
spec 110 70 1384
spec 4733 5 4734
mp 1049 4735 1384
mp 4687 4731 4736
intro 4737
* 17 0
mul0 17
law 4740
= 148 311
refl 70
law 4743
subst 4742 1 0 1384 4744
subst 4732 4739 0 4741 4745
= 1 148
subst 4747 70 5 1384 4744
subst 4486 70 0 4746 4748
mp 1346 1384 4749
intro 4750
mp 192 4738 4751
mp 117 1384 4752
intro 4753
gen 4754
mp 1051 1384 4755
intro 4756
dne 4757
intro 4758
intro 4759
gen 4760
gen 4761
mp 1056 4682 4762
intro 4763
imp 981 302
all 4765
imp 1045 4766
all 4767
ind 1045
mp 2234 4769 2261
= 5 4050
imp 4771 89
imp 2324 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4450 4777
imp 3877 89
imp 3657 4779
all 4780
spec 1042 17 1384
spec 4781 5 4782
spec 4778 1 4783
mp 981 4784 1384
mp 1033 1384 1384
intro 4786
intro 4787
mp 1035 1384 4788
intro 4789
dne 4790
subst 1857 5 1032 4791 1954
spec 309 1 1384
spec 308 112 4793
imp 2324 302
spec 4795 1 1384
mp 1031 1384 1384
intro 4797
intro 4798
mp 1035 1384 4799
intro 4800
dne 4801
mp 1031 4796 4802
mp 302 4794 4803
mp 417 4804 1384
subst 302 1032 5 4792 4805
mp 298 1384 4806
intro 4807
gen 4808
mp 1038 4785 4809
intro 4810
dne 4811
intro 4812
gen 4813
intro 4814
gen 4815
mp 4768 4770 4816
intro 4817
gen 4818
mp 1048 4764 4819
intro 4820
imp 4505 89
= 112 2760
imp 4823 89
imp 2727 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
* 620 17
s 4830
= 7 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 5
= 112 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
imp 4844 89
all 4845
= 252 244
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 242 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
all 4856
spec 393 5 1384
spec 4857 1 4858
spec 391 112 4859
= 127 3919
imp 4861 89
imp 4577 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
spec 4865 1 1384
= 127 225
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 223 4873
imp 4874 89
= 569 244
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 242 4880
imp 4881 89
= 569 1094
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 1093 4887
imp 4888 89
imp 4882 4889
imp 1167 4890
all 4891
all 4892
= 169 1172
imp 4894 89
all 4895
imp 4896 89
+ 1177 17
= 127 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 4893 4906
imp 4907 89
imp 4908 89
imp 4875 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
spec 2725 17 1384
= 217 2570
imp 4916 89
all 4917
imp 4918 89
* 1 2570
+ 4920 51
= 112 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
* 256 127
s 4929
= 988 4930
imp 4931 89
all 4932
imp 4933 89
* 1 4930
+ 4935 986
= 252 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
imp 804 4943
imp 985 4944
all 4945
all 4946
imp 4947 4845
imp 4948 89
imp 4949 89
imp 4928 4950
imp 4951 89
spec 4912 5 1384
mp 4928 1384 1384
= 722 1603
imp 4955 89
all 4956
imp 4957 89
= 7 441
imp 4959 89
all 4960
imp 4961 89
* 1 441
+ 4963 5
= 569 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
* 2270 252
s 4972
= 1089 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 1087
= 569 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 4971 4986
imp 4958 4987
* 256 569
s 4989
= 1267 4990
imp 4991 89
all 4992
imp 4993 89
* 1 4990
+ 4995 1265
= 576 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4994 5001
imp 5002 89
imp 585 5003
imp 2433 5004
all 5005
spec 5006 5 1384
spec 4988 1 5007
= 1571 1512
imp 5009 89
all 5010
imp 5011 89
= 722 747
imp 5013 89
all 5014
imp 5015 89
= 1664 5
imp 5017 89
all 5018
imp 5019 89
imp 5020 1414
imp 5016 5021
spec 2564 569 2566
spec 5022 846 5023
mp 985 5024 1384
spec 102 569 1384
mp 5012 5025 5026
mp 2333 5008 5027
mp 804 5028 1384
intro 5029
intro 5030
gen 5031
gen 5032
mp 4947 1384 5033
mp 4844 5034 1384
intro 5035
mp 4949 4954 5036
intro 5037
mp 4952 4953 5038
intro 5039
mp 4914 4915 5040
intro 5041
mp 2727 1384 5042
* 2291 17
s 5044
= 896 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 894
= 112 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
= 619 5045
imp 5059 89
all 5060
imp 5061 89
+ 5050 127
= 112 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
* 2379 112
s 5071
= 1425 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 252
= 127 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
= 7 5072
imp 5086 89
all 5087
imp 5088 89
+ 5077 5
= 127 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 5097 4588
imp 5085 5098
* 2437 127
s 5100
= 169 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 17
= 252 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 7 5101
imp 5115 89
all 5116
imp 5117 89
+ 5106 5
= 252 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 104
imp 5114 5127
all 5128
= 169 441
imp 5130 89
all 5131
imp 5132 89
+ 4963 17
= 569 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 4971 104
imp 5141 5142
all 5143
all 5144
= 576 519
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 517 5150
imp 5151 89
= 576 674
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 673 5157
imp 5158 89
imp 5159 104
imp 5152 5160
all 5161
all 5162
all 5163
spec 687 17 1384
spec 5164 5 5165
spec 5145 618 5166
spec 5129 112 5167
spec 5099 2760 5168
mp 5070 5169 1384
= 2470 846
imp 5171 89
all 5172
imp 5173 89
* 846 112
s 5175
= 7 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 5
= 127 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
= 817 5072
imp 5190 89
all 5191
imp 5192 89
+ 5077 815
= 127 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5189 5201
imp 5174 5202
imp 2333 4944
all 5204
spec 5205 127 1384
spec 5203 1 5206
spec 92 618 1384
mp 2414 5207 5208
mp 4844 5209 1384
mp 5058 5170 5210
mp 4823 5043 5211
intro 5212
mp 4826 4868 5213
intro 5214
mp 4867 1384 5215
intro 5216
gen 5217
mp 4846 4860 5218
intro 5219
dne 5220
intro 5221
mp 969 1384 1384
intro 5223
intro 5224
mp 971 1384 5225
intro 5226
dne 5227
mp 969 5222 5228
intro 5229
mp 853 1384 1384
intro 5231
intro 5232
mp 971 1384 5233
intro 5234
dne 5235
mp 853 5230 5236
intro 5237
mp 972 1384 1384
intro 5239
intro 5240
mp 974 1384 5241
intro 5242
dne 5243
mp 972 5238 5244
intro 5245
mp 232 1384 1384
intro 5247
intro 5248
mp 974 1384 5249
intro 5250
dne 5251
mp 232 5246 5252
intro 5253
mp 975 5254 1384
mp 4829 1384 5255
intro 5256
gen 5257
mp 977 1384 5258
intro 5259
dne 5260
mp 4822 1384 5261
intro 5262
gen 5263
mp 980 1384 5264
intro 5265
dne 5266
intro 5267
gen 5268
gen 5269
gen 5270
mp 1043 4821 5271
intro 5272
* 618 17
+ 5274 1
= 5275 148
imp 5276 89
all 5277
imp 5278 89
= 946 5274
imp 5280 89
all 5281
imp 5282 89
* 620 112
= 1127 5284
imp 5285 89
all 5286
imp 5287 89
+ 5284 1
= 5289 5
imp 5290 89
all 5291
imp 5292 89
= 1127 5
imp 5294 89
all 5295
imp 5296 89
imp 5293 5297
imp 5288 5298
= 3963 17
imp 5300 89
all 5301
imp 5302 89
= 3963 5
imp 5304 89
all 5305
imp 5306 89
imp 108 5307
imp 5303 5308
all 5309
s 148
spec 125 5311 1384
spec 5310 3339 5312
spec 5299 70 5313
+ 146 51
+ 5315 1
= 5316 5274
imp 5317 89
all 5318
imp 5319 89
= 946 5315
imp 5321 89
all 5322
imp 5323 89
+ 1125 51
= 1127 5325
imp 5326 89
all 5327
imp 5328 89
+ 5325 1
= 5330 5
imp 5331 89
all 5332
imp 5333 89
imp 5334 5297
imp 5329 5335
+ 148 51
spec 5310 5337 5312
spec 5336 3339 5338
= 5311 5337
= 945 1
imp 5341 5297
spec 110 5311 1384
spec 5342 5337 5343
* 5 112
+ 51 5345
= 1 5315
= 5315 1
+ 5345 51
* 17 127
+ 5350 1
+ 1 5350
= 5351 5352
spec 15 5345 1384
spec 5353 51 5354
+ 1 51
= 5315 5356
spec 4051 5 4052
refl 5337
law 5359
subst 5357 148 5345 5358 5360
subst 5348 5349 5346 5355 5361
subst 5347 5337 5346 5362 5360
s 5345
+ 5350 51
= 1 5365
= 5365 1
+ 5345 0
s 5368
+ 5350 0
s 5370
= 5371 193
add0 5345
law 5373
refl 5369
law 5375
subst 5372 5368 5345 5374 5376
addS 5345 0
law 5378
subst 5367 5369 5364 5377 5379
refl 5349
law 5381
subst 5366 5349 5364 5380 5382
= 945 193
refl 5311
law 5385
subst 5384 148 5345 5358 5386
subst 5341 5364 5349 5383 5387
subst 5341 5349 5346 5355 5388
subst 5341 5346 5337 5363 5389
mp 5340 5344 5390
mp 5324 5339 5391
+ 146 17
+ 5393 1
= 5394 5274
imp 5395 89
all 5396
imp 5397 89
= 5316 5393
imp 5399 89
all 5400
imp 5401 89
+ 1125 112
= 5330 5403
imp 5404 89
all 5405
imp 5406 89
+ 5403 1
= 5408 5
imp 5409 89
all 5410
imp 5411 89
imp 5412 5334
imp 5407 5413
+ 3961 51
+ 5415 1
= 5416 17
imp 5417 89
all 5418
imp 5419 89
= 5416 5
imp 5421 89
all 5422
imp 5423 89
imp 108 5424
imp 5420 5425
all 5426
+ 148 5
spec 125 5337 1384
spec 5427 5428 5429
spec 5414 3339 5430
= 147 146
imp 5432 89
all 5433
imp 5434 89
+ 1125 1
= 5436 1125
imp 5437 89
all 5438
imp 5439 89
+ 1125 5
= 5330 5441
imp 5442 89
all 5443
imp 5444 89
imp 302 5445
imp 5440 5446
+ 3961 1
= 5448 3961
imp 5449 89
all 5450
imp 5451 89
+ 3961 17
+ 5453 1
+ 3961 5
= 5454 5455
imp 5456 89
all 5457
imp 5458 89
imp 108 5459
imp 5452 5460
all 5461
* 576 252
+ 5463 1
= 5464 112
imp 5465 89
all 5466
imp 5467 89
+ 5463 17
+ 5469 1
= 5470 135
imp 5471 89
all 5472
imp 5473 89
imp 108 5474
imp 5468 5475
all 5476
all 5477
spec 144 148 1384
spec 5478 148 5479
spec 5462 51 5480
spec 5447 5 5481
spec 92 148 1384
mp 5435 5482 5483
mp 298 5484 1384
mp 5402 5431 5485
= 5428 3339
= 5393 1
imp 5488 5412
spec 110 5428 1384
spec 5489 3339 5490
+ 5 5345
= 1 5274
= 5274 1
* 4118 5
* 4172 17
= 5496 1
+ 218 148
+ 2569 146
= 5499 1
+ 5 148
+ 17 146
= 5502 25
refl 5501
law 5504
subst 5503 148 5345 5358 5505
+ 1 146
= 5499 5507
refl 5498
law 5509
subst 5508 218 5 2627 5510
subst 5500 5501 5492 5506 5511
* 4172 1
+ 55 1360
= 5513 5514
* 2600 1
+ 55 59
= 5516 5517
all 5518
spec 80 51 1384
spec 5519 112 5520
spec 5515 5 5521
subst 5497 5498 5492 5512 5522
= 5274 1308
= 618 1
+ 1 127
= 128 5526
spec 15 112 1384
spec 5527 51 5528
= 1 4184
= 4184 1
+ 127 0
s 5532
= 5533 193
add0 112
law 5535
refl 4151
law 5537
subst 5534 3846 112 5536 5538
addS 112 0
law 5540
subst 5531 4151 356 5539 5541
refl 4148
law 5543
subst 5530 4148 356 5542 5544
subst 5525 4148 4118 5529 5545
refl 3339
law 5547
subst 5524 356 4118 5546 5548
subst 5494 5495 5492 5523 5549
subst 5493 3339 5492 5550 5548
+ 5345 5
spec 5353 5 5354
= 5393 42
refl 5428
law 5555
subst 5554 148 5345 5358 5556
subst 5488 5552 5492 5553 5557
subst 5488 5492 3339 5551 5558
mp 5487 5491 5559
mp 5398 5486 5560
mp 5320 5392 5561
mp 5283 5314 5562
= 5289 2674
imp 5564 89
all 5565
imp 5566 89
imp 121 5567
imp 2802 5568
* 846 17
+ 5570 1
= 5571 4061
imp 5572 89
all 5573
imp 5574 89
imp 108 5575
imp 2841 5576
all 5577
* 1512 17
+ 5579 1
= 5580 148
imp 5581 89
all 5582
imp 5583 89
imp 108 5584
imp 2891 5585
all 5586
all 5587
spec 157 356 1384
spec 5588 17 5589
spec 5578 5 5590
spec 5569 1 5591
mp 944 5592 1384
mp 108 5593 1384
mp 5279 5563 5594
intro 5595
intro 5596
intro 5597
gen 5598
gen 5599
gen 5600
gen 5601
mp 957 5273 5602
intro 5603
= 5 51
= 17 51
= 619 2570
imp 5607 89
all 5608
imp 5609 89
+ 4920 127
= 112 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5610 5616
imp 5617 89
= 7 2570
imp 5619 89
all 5620
imp 5621 89
+ 4920 5
= 112 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
= 112 1
imp 5630 5631
imp 5618 5632
= 169 2581
imp 5634 89
all 5635
imp 5636 89
* 1 2581
+ 5638 17
= 127 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
= 7 2581
imp 5647 89
all 5648
imp 5649 89
+ 5638 5
= 127 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 104
imp 5646 5659
all 5660
= 569 519
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 517 5666
imp 5667 89
= 569 674
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 673 5673
imp 5674 89
imp 5675 104
imp 5668 5676
all 5677
all 5678
all 5679
spec 687 5 1384
spec 5680 1 5681
spec 685 0 5682
spec 5661 17 5683
spec 5633 51 5684
mp 924 5685 1384
mp 232 5686 1384
intro 5687
mp 924 1384 1384
intro 5689
intro 5690
mp 926 1384 5691
intro 5692
dne 5693
mp 924 5688 5694
intro 5695
mp 912 1384 1384
intro 5697
intro 5698
mp 926 1384 5699
intro 5700
dne 5701
mp 912 5696 5702
intro 5703
mp 927 1384 1384
intro 5705
intro 5706
mp 929 1384 5707
intro 5708
dne 5709
mp 927 5704 5710
intro 5711
mp 929 1384 5249
intro 5713
dne 5714
mp 232 5712 5715
intro 5716
mp 930 5717 1384
mp 5606 1384 5718
intro 5719
gen 5720
mp 932 1384 5721
intro 5722
dne 5723
mp 5605 1384 5724
intro 5725
gen 5726
mp 935 1384 5727
intro 5728
dne 5729
intro 5730
gen 5731
gen 5732
mp 940 5604 5733
intro 5734
imp 981 89
all 5736
imp 5737 89
imp 891 5738
all 5739
imp 936 89
all 5741
imp 5742 89
ind 891
spec 5741 51 1384
spec 287 1 1384
mp 287 5745 5746
intro 5747
mp 5743 5744 5748
imp 4450 89
all 5750
imp 5751 89
spec 5750 1308 1384
s 2552
+ 5754 1
= 5755 2338
imp 5756 89
all 5757
imp 5758 89
+ 2343 2552
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
imp 5767 89
imp 2336 5768
imp 5769 89
imp 5770 89
imp 232 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 1031 5779
* 112 576
s 5781
+ 5782 1
= 5783 859
imp 5784 89
all 5785
imp 5786 89
+ 864 5781
= 17 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
imp 5795 89
imp 3646 5796
imp 5797 89
imp 5798 89
imp 232 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 1116 5807
all 5808
spec 887 17 1384
spec 5809 5 5810
spec 5780 1 5811
mp 845 5812 1384
mp 884 5753 5813
intro 5814
mp 5752 1384 5815
intro 5816
gen 5817
mp 890 1384 5818
intro 5819
dne 5820
intro 5821
gen 5822
mp 5740 5749 5823
gen 5824
mp 893 5735 5825
intro 5826
* 127 569
s 5828
+ 5829 1
= 5830 2338
imp 5831 89
all 5832
imp 5833 89
+ 2343 5828
= 17 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
imp 5842 89
imp 2336 5843
imp 5844 89
imp 5845 89
imp 232 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
* 252 576
s 5855
+ 5856 1
= 5857 2381
imp 5858 89
all 5859
imp 5860 89
+ 2386 5855
= 17 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5869 89
imp 2378 5870
imp 5871 89
imp 5872 89
imp 232 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
= 7 438
imp 5882 89
all 5883
imp 5884 89
* 1 438
+ 5886 5
= 569 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 251
imp 2375 5895
all 5896
all 5897
imp 5898 89
imp 5869 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 585 251
imp 2433 5907
all 5908
all 5909
imp 5910 89
imp 2452 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
= 780 749
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 746 5924
imp 5925 89
imp 5926 251
imp 740 5927
all 5928
all 5929
imp 5930 89
imp 736 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
all 5939
all 5940
spec 772 5 1384
spec 5941 1 5942
spec 770 356 5943
spec 5919 5350 5944
* 569 747
s 5946
+ 5947 1
= 5948 2439
imp 5949 89
all 5950
imp 5951 89
+ 2444 5946
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 89
imp 2436 5961
imp 5962 89
imp 5963 89
imp 232 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
* 576 780
s 5973
+ 5974 1
= 5975 2852
imp 5976 89
all 5977
imp 5978 89
+ 2857 5973
= 17 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5979 5985
imp 5986 89
imp 5987 89
imp 2849 5988
imp 5989 89
imp 5990 89
imp 232 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 112 225
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 223 6004
imp 6005 89
= 252 1272
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 1271 6011
imp 6012 89
imp 4853 6013
imp 2433 6014
all 6015
all 6016
= 112 5953
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 5952 6022
imp 6023 89
imp 6024 89
imp 6017 6025
imp 6026 89
imp 6027 89
imp 6006 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
spec 5997 5 1384
spec 6031 1 1384
= 217 2581
imp 6036 89
all 6037
imp 6038 89
+ 5638 51
= 127 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6039 6045
imp 6046 89
= 289 846
imp 6048 89
all 6049
imp 6050 89
= 289 1512
imp 6052 89
all 6053
imp 6054 89
= 7 2661
imp 6056 89
all 6057
imp 6058 89
* 1 2661
+ 6060 5
= 252 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 5630
imp 6055 6069
spec 5897 0 1384
spec 6070 51 6071
spec 293 252 1384
mp 6051 6072 6073
mp 6047 6074 1384
mp 232 1384 6075
= 5 576
imp 6077 89
* 256 252
s 6079
= 1089 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 1087
= 569 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
= 2224 1603
imp 6094 89
all 6095
imp 6096 89
= 2271 2429
imp 6098 89
all 6099
imp 6100 89
* 2270 569
s 6102
= 7 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 5
= 576 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
* 2270 127
s 6117
= 7 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 5
= 252 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6116 6131
imp 6101 6132
* 1 747
imp 756 5894
imp 2846 6135
all 6136
spec 6137 6 1384
spec 6133 6134 6138
imp 1414 2279
spec 175 6 1384
spec 6140 576 6141
mp 1167 6142 1384
mp 6097 6139 6143
= 722 780
imp 6145 89
all 6146
imp 6147 89
* 356 569
s 6149
= 7 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 5
= 576 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
= 1267 6103
imp 6164 89
all 6165
imp 6166 89
+ 6108 1265
= 576 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
imp 6163 6175
imp 6148 6176
* 256 576
s 6178
= 1444 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 1442
= 747 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 756 6192
imp 1582 6193
all 6194
spec 6195 5 1384
spec 6177 1 6196
mp 1167 6197 1384
all 6137
imp 2896 790
all 6200
all 6201
= 722 2429
imp 6203 89
all 6204
imp 6205 89
imp 681 6163
imp 6206 6207
imp 6202 6208
s 1583
= 169 6210
imp 6211 89
all 6212
imp 6213 89
* 168 780
s 6215
= 7 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 5
= 1264 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
imp 6229 756
imp 6214 6230
all 6231
all 6232
imp 5894 756
imp 2846 6234
imp 6233 6235
all 6236
* 168 1264
s 6238
= 7 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 5
= 1441 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
imp 6252 789
imp 568 6253
all 6254
all 6255
imp 585 789
imp 797 6257
imp 6256 6258
all 6259
all 6260
* 168 1441
s 6262
= 7 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 5
= 1583 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
= 1264 578
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 575 6281
imp 6282 89
imp 6276 6283
imp 568 6284
all 6285
all 6286
= 747 700
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 698 6292
imp 6293 89
imp 6294 6229
imp 797 6295
imp 6287 6296
all 6297
all 6298
all 6299
* 168 1583
s 6301
= 7 6302
imp 6303 89
all 6304
imp 6305 89
* 1 6302
+ 6307 5
= 1672 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 585
imp 568 6316
all 6317
all 6318
imp 804 6252
imp 797 6320
imp 6319 6321
all 6322
all 6323
all 6324
all 6325
= 1757 782
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 779 6331
imp 6332 89
imp 6333 585
imp 568 6334
all 6335
all 6336
= 1583 578
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 575 6342
imp 6343 89
imp 804 6344
imp 797 6345
imp 6337 6346
all 6347
all 6348
all 6349
all 6350
all 6351
spec 813 252 1384
spec 6352 127 6353
spec 6326 112 6354
spec 6300 17 6355
spec 6261 1512 6356
spec 6237 5 6357
spec 6209 1 6358
mp 6199 6359 1384
mp 2375 6360 1384
mp 251 6361 1384
mp 5894 6198 6362
mp 6093 6144 6363
intro 6364
= 25 747
imp 6366 89
all 6367
imp 6368 89
imp 4486 89
imp 6370 1414
imp 121 6371
spec 210 5 1384
spec 6372 576 6373
= 722 6
imp 6375 89
all 6376
imp 6377 89
imp 6378 121
spec 325 5 1384
spec 6379 576 6380
mp 2375 6381 1384
mp 6369 6374 6382
mp 6078 6383 1384
mp 1167 6365 6384
mp 1101 1384 6385
intro 6386
* 17 1264
s 6388
+ 6389 1
s 6
* 6391 127
s 6392
= 6390 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 6388
= 252 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
subst 1857 5 576 1384 1954
* 2900 127
s 6408
= 1267 6409
imp 6410 89
all 6411
imp 6412 89
* 1 6409
+ 6414 1265
= 252 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6413 6420
imp 6421 89
* 1603 112
s 6423
= 7 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 5
= 127 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
= 2887 6424
imp 6438 89
all 6439
imp 6440 89
+ 6429 576
= 127 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
+ 1603 1
* 2429 127
s 6451
= 6450 6452
imp 6453 89
all 6454
imp 6455 89
* 1 6452
+ 6457 747
= 252 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6456 6463
imp 6464 89
= 7 6452
imp 6466 89
all 6467
imp 6468 89
+ 6457 5
= 252 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
= 576 1
imp 6477 6478
imp 6465 6479
* 2842 252
s 6481
= 169 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 17
= 569 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
= 7 6482
imp 6496 89
all 6497
imp 6498 89
+ 6487 5
= 569 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 104
imp 6495 6508
all 6509
= 169 6150
imp 6511 89
all 6512
imp 6513 89
+ 6155 17
= 576 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6163 104
imp 6522 6523
all 6524
all 6525
= 747 519
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 517 6531
imp 6532 89
= 747 674
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 673 6538
imp 6539 89
imp 6540 104
imp 6533 6541
all 6542
all 6543
all 6544
spec 687 112 1384
spec 6545 17 6546
spec 6526 576 6547
spec 6510 569 6548
spec 6480 1 6549
* 1603 252
s 6551
= 2887 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 576
= 569 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 6450 1603
imp 6566 89
all 6567
imp 6568 89
+ 2429 1
= 6570 2429
imp 6571 89
all 6572
imp 6573 89
* 2429 569
s 6575
= 7 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 5
= 576 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
imp 6589 6477
imp 6574 6590
spec 6137 576 1384
spec 6591 569 6592
spec 92 1512 1384
mp 6569 6593 6594
mp 6565 6595 1384
mp 6449 6550 6596
= 169 482
imp 6598 89
all 6599
imp 6600 89
* 1 482
+ 6602 17
= 252 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
subst 6610 5 576 1384 1384
mp 6437 6597 6611
subst 6422 569 1 6612 1384
subst 6406 576 5 6407 6613
mp 1101 1384 6614
intro 6615
mp 6078 6387 6616
intro 6617
dne 6618
intro 6619
intro 6620
gen 6621
gen 6622
mp 2378 1384 6623
mp 5869 6624 1384
intro 6625
mp 5872 6076 6626
intro 6627
mp 5875 6035 6628
intro 6629
mp 6033 6034 6630
intro 6631
intro 6632
mp 5898 1384 1384
intro 6634
intro 6635
mp 5900 1384 6636
intro 6637
dne 6638
mp 5898 6633 6639
intro 6640
mp 5869 1384 1384
intro 6642
intro 6643
mp 5900 1384 6644
intro 6645
dne 6646
mp 5869 6641 6647
intro 6648
mp 5901 6649 1384
mp 5999 1384 6650
intro 6651
gen 6652
mp 5903 1384 6653
intro 6654
dne 6655
mp 5972 1384 6656
intro 6657
gen 6658
mp 5906 5945 6659
intro 6660
dne 6661
intro 6662
mp 736 1384 1384
intro 6664
intro 6665
mp 835 1384 6666
intro 6667
dne 6668
mp 736 6663 6669
intro 6670
mp 833 1384 1384
intro 6672
intro 6673
mp 835 1384 6674
intro 6675
dne 6676
mp 833 6671 6677
intro 6678
mp 836 1384 1384
intro 6680
intro 6681
mp 838 1384 6682
intro 6683
dne 6684
mp 836 6679 6685
intro 6686
mp 838 1384 5249
intro 6688
dne 6689
mp 232 6687 6690
intro 6691
mp 839 6692 1384
mp 5881 1384 6693
intro 6694
gen 6695
mp 841 1384 6696
intro 6697
dne 6698
mp 5854 1384 6699
intro 6700
gen 6701
mp 844 1384 6702
intro 6703
dne 6704
intro 6705
gen 6706
gen 6707
gen 6708
mp 888 5827 6709
intro 6710
* 356 576
s 6712
= 7 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 5
= 747 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
imp 6726 89
all 6727
imp 789 89
all 6729
imp 6730 89
= 1264 244
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 242 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
all 6741
spec 393 569 1384
spec 6742 252 6743
spec 6731 5 6744
= 169 6713
imp 6746 89
all 6747
imp 6748 89
+ 6718 17
= 747 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
* 618 747
s 6758
= 7 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 5
= 780 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
* 618 569
s 6773
= 169 6774
imp 6775 89
all 6776
imp 6777 89
* 1 6774
+ 6779 17
= 576 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
= 7 6774
imp 6788 89
all 6789
imp 6790 89
+ 6779 5
= 576 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 104
imp 6787 6800
* 620 576
s 6802
= 169 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 17
= 747 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
= 7 6803
imp 6817 89
all 6818
imp 6819 89
+ 6808 5
= 747 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 6828 104
imp 6816 6829
all 6830
* 356 747
s 6832
= 169 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 17
= 780 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
= 7 6833
imp 6847 89
all 6848
imp 6849 89
+ 6838 5
= 780 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 104
imp 6846 6859
all 6860
all 6861
= 1264 519
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 517 6867
imp 6868 89
= 1264 674
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 673 6874
imp 6875 89
imp 6876 104
imp 6869 6877
all 6878
all 6879
all 6880
spec 687 252 1384
spec 6881 127 6882
spec 6862 17 6883
spec 6831 1 6884
spec 6801 5 6885
= 619 252
imp 6887 89
all 6888
imp 6889 89
imp 6772 6799
imp 6890 6891
imp 740 6230
all 6893
spec 6894 17 1384
spec 6892 1 6895
mp 1410 6896 1384
mp 6726 6897 1384
mp 4971 6886 6898
mp 5141 6899 1384
subst 6772 1 5 6900 1384
mp 6757 1384 6901
intro 6902
gen 6903
mp 6728 6745 6904
intro 6905
dne 6906
intro 6907
intro 6908
intro 6909
gen 6910
gen 6911
gen 6912
gen 6913
gen 6914
gen 6915
gen 6916
mp 814 6711 6917
intro 6918
imp 421 341
imp 302 6920
all 6921
+ 252 17
+ 6923 1
= 6924 5
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6922 6929
imp 6930 89
imp 6931 89
imp 302 6932
imp 6933 89
imp 6934 89
all 6935
+ 569 112
+ 6937 1
= 6938 5
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 344 6943
imp 6944 89
imp 6945 89
imp 302 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
spec 354 113 1384
spec 6951 5 6952
imp 789 251
imp 985 6954
all 6955
all 6956
imp 6957 89
imp 1068 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 756 707
imp 740 6967
all 6968
all 6969
imp 6970 89
all 6971
= 8 252
imp 6973 89
all 6974
imp 6975 89
imp 6976 341
imp 302 6977
all 6978
imp 789 707
imp 985 6980
all 6981
all 6982
imp 6983 89
all 6984
imp 6985 89
imp 1480 6986
imp 6979 6987
imp 302 6988
= 1571 5
imp 6990 89
all 6991
imp 6992 89
imp 6229 707
imp 568 6994
all 6995
all 6996
imp 6997 89
all 6998
imp 6999 89
imp 6993 7000
imp 344 7001
imp 302 7002
all 7003
= 1441 578
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 575 7009
imp 7010 89
imp 7011 707
imp 568 7012
all 7013
all 7014
imp 7015 89
all 7016
imp 7017 89
imp 5020 7018
imp 344 7019
imp 302 7020
all 7021
all 7022
spec 720 127 1384
spec 7023 112 7024
spec 7004 17 7025
spec 6989 1 7026
mp 302 7027 1384
mp 6922 7028 1384
= 1255 6923
imp 7030 89
all 7031
imp 7032 89
= 1476 6937
imp 7034 89
all 7035
imp 7036 89
imp 6942 1480
imp 7037 7038
= 1571 17
imp 7040 89
all 7041
imp 7042 89
imp 108 6993
imp 7043 7044
all 7045
spec 125 127 1384
spec 7046 4196 7047
spec 7039 1 7048
= 4196 4196
spec 7031 5 1384
refl 4196
law 7052
mp 7050 7051 7053
intro 7054
mp 7033 7049 7055
mp 6928 7056 1384
mp 4709 7029 7057
= 1425 1172
imp 7059 89
all 7060
imp 7061 89
+ 1177 252
= 17 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
imp 6229 251
imp 1167 7071
all 7072
all 7073
imp 7074 89
imp 7070 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
s 5284
= 619 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 127
= 5 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
= 127 5887
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 5885 7102
imp 7103 89
= 112 5887
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 5885 7109
imp 7110 89
imp 7104 7111
imp 985 7112
all 7113
all 7114
imp 7115 89
imp 7097 7116
imp 7117 89
imp 7118 89
all 7119
imp 6976 473
imp 302 7121
all 7122
= 8 569
imp 7124 89
all 7125
imp 7126 89
imp 7127 554
imp 302 7128
all 7129
* 846 127
s 7131
= 169 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 17
= 5 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
= 252 578
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 575 7150
imp 7151 89
imp 7152 592
imp 1167 7153
all 7154
all 7155
imp 7156 89
imp 7145 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 337 7162
imp 7130 7163
imp 550 7164
imp 337 425
imp 302 7166
all 7167
= 5 5134
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 5133 7173
imp 7174 89
= 569 749
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 746 7180
imp 7181 89
= 112 749
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 746 7187
imp 7188 89
imp 7182 7189
imp 568 7190
all 7191
all 7192
imp 7193 89
imp 7175 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 421 7199
imp 7168 7200
imp 417 7201
all 7202
spec 608 1 1384
spec 607 5 7204
spec 7203 112 7205
spec 7165 17 7206
mp 298 7207 1384
mp 7123 7208 1384
= 6938 17
imp 7210 89
all 7211
imp 7212 89
= 113 6937
imp 7214 89
all 7215
imp 7216 89
+ 576 127
= 128 7218
imp 7219 89
all 7220
imp 7221 89
+ 7218 1
= 7223 5
imp 7224 89
all 7225
imp 7226 89
imp 7227 692
imp 7222 7228
spec 4712 6923 4713
spec 7229 5 7230
+ 17 252
= 7232 6923
spec 7215 252 1384
spec 4145 252 4146
mp 7233 7234 7235
intro 7236
mp 7217 7231 7237
mp 7213 7238 1384
mp 117 7209 7239
= 2470 1514
imp 7241 89
all 7242
imp 7243 89
+ 1519 569
= 17 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7244 7250
imp 7251 89
imp 6252 251
imp 1508 7253
all 7254
all 7255
imp 7256 89
imp 7252 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
spec 7263 1 1384
imp 789 7111
imp 985 7267
all 7268
all 7269
imp 7270 89
imp 7097 7271
imp 7272 89
spec 7078 17 1384
mp 7097 1384 1384
= 252 6156
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 6154 7280
imp 7281 89
= 127 6156
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 6154 7287
imp 7288 89
imp 7282 7289
imp 5016 7290
= 252 749
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 746 7296
imp 7297 89
imp 7182 7298
imp 1508 7299
all 7300
spec 7301 5 1384
spec 7291 1 7302
mp 985 7303 1384
* 356 780
s 7305
= 7 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 5
= 1264 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
imp 7319 7282
imp 5016 7320
imp 6252 7182
imp 1508 7322
all 7323
spec 7324 5 1384
spec 7321 1 7325
mp 985 7326 1384
mp 789 7327 1384
mp 7104 7304 7328
intro 7329
intro 7330
gen 7331
gen 7332
mp 7270 7275 7333
intro 7334
mp 7273 7274 7335
intro 7336
mp 7080 7266 7337
intro 7338
intro 7339
mp 7115 1384 1384
intro 7341
intro 7342
mp 7117 1384 7343
intro 7344
dne 7345
mp 7115 7340 7346
intro 7347
intro 7275
intro 7349
mp 7117 1384 7350
intro 7351
dne 7352
mp 7097 7348 7353
intro 7354
mp 7118 7355 1384
mp 7265 1384 7356
intro 7357
gen 7358
mp 7120 7240 7359
intro 7360
dne 7361
mp 7083 1384 7362
intro 7363
gen 7364
mp 6972 7058 7365
intro 7366
dne 7367
intro 7368
mp 6928 1384 1384
intro 7370
intro 7371
mp 6930 1384 7372
intro 7373
dne 7374
mp 6928 7369 7375
intro 7376
mp 6922 1384 1384
intro 7378
intro 7379
mp 6930 1384 7380
intro 7381
dne 7382
mp 6922 7377 7383
intro 7384
mp 6931 1384 1384
intro 7386
intro 7387
mp 6933 1384 7388
intro 7389
dne 7390
mp 6931 7385 7391
intro 7392
mp 302 1384 1384
intro 7394
intro 7395
mp 6933 1384 7396
intro 7397
dne 7398
mp 302 7393 7399
intro 7400
mp 6934 7401 1384
mp 6966 1384 7402
intro 7403
gen 7404
mp 6936 6953 7405
intro 7406
dne 7407
gen 7408
gen 7409
gen 7410
gen 7411
mp 773 6919 7412
intro 7413
= 169 127
imp 7415 89
all 7416
imp 7417 89
imp 756 7111
imp 7418 7419
all 7420
all 7421
imp 7422 89
all 7423
imp 7424 89
imp 337 7425
all 7426
spec 7426 5 1384
mp 2681 7428 2752
intro 7429
= 169 618
imp 7431 89
all 7432
imp 7433 89
imp 7434 7419
all 7435
all 7436
imp 7437 89
all 7438
imp 7439 89
imp 480 7440
imp 7426 7441
all 7442
= 2 17
imp 7444 89
all 7445
imp 7446 89
imp 236 708
all 7448
all 7449
imp 7450 89
all 7451
imp 7452 89
imp 7447 7453
ind 7426
= 0 244
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 242 7460
imp 7461 89
imp 5894 7462
imp 236 7463
all 7464
all 7465
spec 7451 0 1384
= 169 17
imp 7468 89
all 7469
imp 7470 89
spec 181 5 1384
= 722 0
imp 7473 89
all 7474
imp 7475 89
imp 97 1414
imp 7476 7477
spec 2564 0 2566
spec 7478 5 7479
mp 236 7480 1384
spec 97 5 1384
mp 7447 7481 7482
mp 7471 7472 7483
intro 7484
dne 7485
intro 7486
intro 7487
gen 7488
gen 7489
mp 7466 7467 7490
intro 7491
intro 7492
mp 7454 7455 7493
mp 337 1384 1384
= 169 620
imp 7496 89
all 7497
imp 7498 89
imp 789 592
imp 7499 7500
all 7501
all 7502
imp 7503 89
all 7504
imp 7505 89
imp 6163 89
all 7507
imp 756 89
all 7509
imp 7510 89
= 780 244
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 242 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
all 7521
spec 393 252 1384
spec 7522 127 7523
spec 7511 5 7524
imp 6229 7189
imp 850 7526
all 7527
all 7528
imp 7529 89
all 7530
imp 7531 89
* 618 252
s 7533
= 169 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 17
= 5 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
imp 7298 7189
imp 740 7548
all 7549
all 7550
imp 7551 89
imp 7547 7552
imp 7553 89
imp 7554 89
all 7555
= 59 569
imp 7557 89
all 7558
imp 7559 89
imp 6976 7560
imp 302 7561
all 7562
* 620 569
s 7564
= 169 7565
imp 7566 89
all 7567
imp 7568 89
* 1 7565
+ 7570 17
= 5 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7569 7576
imp 7577 89
= 569 782
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 779 7583
imp 7584 89
= 112 782
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 779 7590
imp 7591 89
imp 7585 7592
imp 985 7593
all 7594
all 7595
imp 7596 89
imp 7578 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 6976 7602
imp 7563 7603
imp 1223 7604
= 59 576
imp 7606 89
all 7607
imp 7608 89
imp 337 7609
imp 302 7610
all 7611
= 5 6750
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 6749 7617
imp 7618 89
= 576 6222
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 6220 7624
imp 7625 89
= 112 6222
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 6220 7631
imp 7632 89
imp 7626 7633
imp 568 7634
all 7635
all 7636
imp 7637 89
imp 7619 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7127 7643
imp 7612 7644
imp 2798 7645
all 7646
= 747 578
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 575 7652
imp 7653 89
imp 7654 592
imp 568 7655
all 7656
all 7657
imp 7658 89
imp 564 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 337 7664
imp 557 7665
imp 550 7666
all 7667
all 7668
spec 608 5 1384
spec 7669 112 7670
spec 7647 17 7671
spec 7605 1 7672
mp 417 7673 1384
= 8 576
imp 7675 89
all 7676
imp 7677 89
imp 7678 7560
imp 302 7679
spec 7680 1 1384
mp 302 7681 1384
= 128 569
imp 7683 89
all 7684
imp 7685 89
= 25 252
imp 7687 89
all 7688
imp 7689 89
imp 4709 108
imp 7690 7691
spec 125 1 1384
spec 124 112 7693
spec 7692 252 7694
mp 421 7695 1384
mp 7686 7696 1384
mp 7127 7682 7697
intro 7698
intro 7699
gen 7700
mp 428 7674 7701
= 1571 127
imp 7703 89
all 7704
imp 7705 89
imp 5020 108
imp 6369 7707
spec 124 569 7693
spec 7708 112 7709
* 618 576
s 7711
= 7 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 5
= 747 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
= 8 747
imp 7726 89
all 7727
imp 7728 89
imp 7725 7729
= 8 780
imp 7731 89
all 7732
imp 7733 89
imp 789 7734
all 7735
= 8 1264
imp 7737 89
all 7738
imp 7739 89
imp 6738 7740
all 7741
all 7742
spec 613 569 1384
spec 7743 252 7744
spec 7736 17 7745
spec 7730 1 7746
mp 6163 7747 1384
mp 7678 7710 7748
mp 7706 7749 1384
mp 421 7702 7750
imp 6252 7592
imp 2333 7752
all 7753
all 7754
imp 7755 89
all 7756
imp 7757 89
spec 7756 1 1384
= 5 252
imp 7760 89
= 722 576
imp 7762 89
all 7763
imp 7764 89
= 569 6851
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 6850 7770
imp 7771 89
= 127 6851
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 6850 7777
imp 7778 89
imp 7772 7779
imp 7765 7780
= 252 6222
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 6220 7786
imp 7787 89
imp 7626 7788
imp 1167 7789
all 7790
spec 7791 5 1384
spec 7781 1 7792
mp 740 7793 1384
* 356 1264
s 7795
= 7 7796
imp 7797 89
all 7798
imp 7799 89
* 1 7796
+ 7801 5
= 1441 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7800 7807
imp 7808 89
imp 7809 7772
imp 7765 7810
imp 6276 7626
imp 1167 7812
all 7813
spec 7814 5 1384
spec 7811 1 7815
mp 740 7816 1384
mp 6229 7817 1384
mp 7298 7794 7818
intro 7819
= 25 569
imp 7821 89
all 7822
imp 7823 89
spec 6372 252 6373
spec 6379 252 6380
mp 850 7826 1384
mp 7824 7825 7827
mp 7761 7828 1384
mp 740 7820 7829
mp 7189 1384 7830
intro 7831
* 6 747
s 7833
= 169 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 17
= 127 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
subst 1857 5 252 1384 1954
* 846 780
s 7849
= 7 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 5
= 1264 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
* 1512 747
s 7864
= 7 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 5
= 127 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
= 619 7850
imp 7879 89
all 7880
imp 7881 89
+ 7855 127
= 1264 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
* 1512 1264
s 7891
= 1425 7892
imp 7893 89
all 7894
imp 7895 89
* 1 7892
+ 7897 252
= 1441 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
= 7 7892
imp 7906 89
all 7907
imp 7908 89
+ 7897 5
= 1441 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 7917 4588
imp 7905 7918
* 1603 1441
s 7920
= 169 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 17
= 1583 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
= 7 7921
imp 7935 89
all 7936
imp 7937 89
+ 7926 5
= 1583 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 104
imp 7934 7947
all 7948
* 356 1583
s 7950
= 169 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 17
= 1672 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
= 7 7951
imp 7965 89
all 7966
imp 7967 89
+ 7956 5
= 1672 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 104
imp 7964 7977
all 7978
all 7979
= 1757 519
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 517 7985
imp 7986 89
= 1757 674
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 673 7992
imp 7993 89
imp 7994 104
imp 7987 7995
all 7996
all 7997
all 7998
spec 687 780 1384
spec 7999 747 8000
spec 7980 252 8001
spec 7949 112 8002
spec 7919 1 8003
mp 7890 8004 1384
mp 7863 8005 1384
subst 7878 112 1 8006 1384
intro 8007
* 6 1264
s 8009
= 169 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 17
= 1441 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 1 569
refl 252
law 8025
subst 8024 252 5 7848 8026
subst 8023 5 252 8027 1384
mp 7863 8008 8028
subst 7847 252 5 7848 8029
mp 7189 1384 8030
intro 8031
mp 7761 7832 8032
intro 8033
dne 8034
intro 8035
intro 8036
gen 8037
gen 8038
mp 7529 7759 8039
intro 8040
intro 8041
mp 7551 1384 1384
intro 8043
intro 8044
mp 7553 1384 8045
intro 8046
dne 8047
mp 7551 8042 8048
intro 8049
mp 7547 1384 1384
intro 8051
intro 8052
mp 7553 1384 8053
intro 8054
dne 8055
mp 7547 8050 8056
intro 8057
mp 7554 8058 1384
mp 7758 1384 8059
intro 8060
gen 8061
mp 7556 7751 8062
intro 8063
dne 8064
mp 7532 1384 8065
intro 8066
gen 8067
mp 7508 7525 8068
intro 8069
dne 8070
mp 7506 1384 8071
intro 8072
gen 8073
mp 7424 7495 8074
intro 8075
dne 8076
intro 8077
= 25 168
imp 8079 89
all 8080
imp 8081 89
imp 186 108
imp 8082 8083
spec 124 193 7693
spec 8084 17 8085
spec 102 1 1384
mp 102 8086 8087
mp 480 8088 1384
mp 337 8078 8089
intro 8090
intro 8091
gen 8092
mp 7443 7494 8093
mp 7427 7430 8094
intro 8095
intro 8096
intro 8097
gen 8098
gen 8099
gen 8100
gen 8101
mp 721 7414 8102
intro 8103
+ 527 5
= 8105 252
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 673 8110
imp 8111 89
+ 527 17
= 8113 252
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 517 8118
imp 8119 89
= 722 7534
imp 8121 89
all 8122
imp 8123 89
* 7534 1
+ 8125 112
= 8126 569
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
= 7 7534
imp 8134 89
all 8135
imp 8136 89
+ 8125 5
= 8138 569
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 4486
imp 8133 8146
* 7565 1
+ 8148 17
= 8149 576
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 7569 8154
imp 8155 89
= 7 7565
imp 8157 89
all 8158
imp 8159 89
+ 8148 5
= 8161 576
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8160 8166
imp 8167 89
imp 8168 104
imp 8156 8169
all 8170
= 644 747
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 643 8176
imp 8177 89
= 362 747
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 360 8183
imp 8184 89
imp 8185 104
imp 8178 8186
all 8187
all 8188
spec 663 127 1384
spec 8189 237 8190
spec 8171 5 8191
spec 8147 1 8192
+ 7539 5
= 569 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8137 8199
imp 8200 89
imp 8201 8145
* 571 1
+ 8203 5
= 8204 576
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 575 8209
imp 8210 89
imp 585 8211
all 8212
= 747 244
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 242 8218
imp 8219 89
= 376 747
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 242 8225
imp 8226 89
imp 8220 8227
all 8228
all 8229
spec 668 127 1384
spec 8230 112 8231
spec 8213 17 8232
spec 8202 5 8233
mp 526 8234 1384
mp 8120 8193 8235
spec 8202 1 8233
mp 681 8237 1384
mp 8112 8236 8238
intro 8239
intro 8240
gen 8241
gen 8242
gen 8243
gen 8244
gen 8245
mp 688 8104 8246
intro 8247
mp 242 1384 1384
intro 8249
intro 8250
mp 250 1384 8251
intro 8252
dne 8253
mp 242 1384 8254
mp 248 1384 1384
intro 8256
intro 8257
mp 250 1384 8258
intro 8259
dne 8260
spec 8115 1 1384
* 485 5
+ 8263 17
= 8264 1
= 1 252
refl 127
law 8267
subst 8266 127 244 1384 8268
= 8264 42
= 527 518
spec 66 238 1384
spec 8271 1 8272
refl 376
law 8274
subst 8270 375 243 8273 8275
subst 8265 244 127 8269 8276
mp 377 8262 8277
intro 8278
mp 8117 1384 8279
intro 8280
gen 8281
mp 247 8261 8282
intro 8283
dne 8284
mp 380 8255 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 669 8248 8292
intro 8293
imp 630 89
all 8295
+ 625 17
= 626 8297
= 5526 4144
= 127 112
imp 8299 8300
= 4124 13
= 252 5
imp 8302 8303
all 8304
spec 46 112 1384
spec 8305 17 8306
spec 8301 625 8307
+ 4830 127
= 8309 1
= 569 1
* 620 1
+ 8312 112
+ 4830 112
= 8313 8314
imp 337 4486
imp 121 8316
spec 214 5 1384
spec 8317 1 8318
= 722 620
imp 8320 89
all 8321
imp 8322 89
= 619 846
imp 8324 89
all 8325
imp 8326 89
+ 1005 112
= 8328 569
+ 8312 127
= 8330 569
imp 8331 204
imp 8329 8332
imp 8327 8333
= 1425 1512
imp 8335 89
all 8336
imp 8337 89
+ 1171 127
= 8339 576
* 846 1
+ 8341 252
= 8342 576
imp 8343 204
imp 8340 8344
imp 8338 8345
all 8346
= 2470 1603
imp 8348 89
all 8349
imp 8350 89
+ 1513 252
= 8352 747
* 1512 1
+ 8354 17
= 8355 747
imp 8356 204
imp 8353 8357
imp 8351 8358
all 8359
all 8360
= 619 2429
imp 8362 89
all 8363
imp 8364 89
+ 1604 112
= 8366 780
* 1603 1
+ 8368 17
= 8369 780
imp 8370 204
imp 8367 8371
imp 8365 8372
all 8373
all 8374
all 8375
= 626 1264
= 629 1264
imp 8378 204
imp 8377 8379
imp 624 8380
all 8381
all 8382
all 8383
all 8384
spec 638 252 1384
spec 8385 127 8386
spec 8376 17 8387
spec 8361 112 8388
spec 8347 1 8389
spec 8334 5 8390
mp 8323 8391 1384
mp 630 8392 1384
mp 627 8393 1384
mp 108 8319 8394
= 1425 846
imp 8396 89
all 8397
imp 8398 89
= 8309 569
= 8313 569
imp 8401 337
imp 8400 8402
imp 8399 8403
= 2470 1512
imp 8405 89
all 8406
imp 8407 89
+ 1171 252
= 8409 576
+ 8341 127
= 8411 576
imp 8412 204
imp 8410 8413
imp 8408 8414
all 8415
= 2887 1603
imp 8417 89
all 8418
imp 8419 89
+ 1513 569
= 8421 747
imp 8422 8357
imp 8420 8423
all 8424
all 8425
spec 8376 112 8387
spec 8426 17 8427
spec 8416 5 8428
spec 8404 1 8429
mp 624 8430 1384
mp 627 8431 1384
mp 630 8432 1384
mp 204 8395 8433
subst 1857 5 1 8434 1954
subst 2236 1 5 8435 2256
refl 8297
law 8437
subst 8315 5 1 8436 8438
= 1 8328
refl 629
law 8441
subst 8440 629 252 1384 8442
subst 8311 629 8297 8439 8443
subst 8310 252 8297 8444 1384
mp 8298 8308 8445
mp 4587 1384 8446
intro 8447
gen 8448
mp 8296 1384 8449
intro 8450
dne 8451
mp 37 1384 8452
intro 8453
gen 8454
mp 647 1384 8455
intro 8456
dne 8457
intro 8458
mp 655 1384 1384
intro 8460
intro 8461
mp 657 1384 8462
intro 8463
dne 8464
mp 655 8459 8465
intro 8466
mp 360 1384 1384
intro 8468
intro 8469
mp 657 1384 8470
intro 8471
dne 8472
mp 360 8467 8473
intro 8474
mp 658 8475 1384
intro 8476
mp 648 1384 1384
intro 8478
intro 8479
mp 650 1384 8480
intro 8481
dne 8482
mp 648 8477 8483
intro 8484
mp 643 1384 1384
intro 8486
intro 8487
mp 650 1384 8488
intro 8489
dne 8490
mp 643 8485 8491
intro 8492
mp 651 8493 1384
intro 8494
intro 8495
gen 8496
gen 8497
gen 8498
gen 8499
mp 664 8294 8500
intro 8501
s 8309
+ 8503 1
= 8504 8309
imp 8505 89
all 8506
imp 8507 89
spec 181 626 1384
+ 8328 1
= 8510 8309
imp 8511 89
all 8512
imp 8513 89
= 8504 8328
imp 8515 89
all 8516
imp 8517 89
+ 5175 252
s 8519
+ 8520 1
+ 5570 127
= 8521 8522
imp 8523 89
all 8524
imp 8525 89
+ 8522 1
= 8527 5
imp 8528 89
all 8529
imp 8530 89
= 8521 5
imp 8532 89
all 8533
imp 8534 89
imp 8531 8535
imp 8526 8536
* 1512 127
+ 8538 569
s 8539
+ 8540 1
= 8541 17
imp 8542 89
all 8543
imp 8544 89
= 8541 5
imp 8546 89
all 8547
imp 8548 89
imp 108 8549
imp 8545 8550
all 8551
s 626
spec 125 8553 1384
spec 8552 629 8554
spec 8537 626 8555
+ 4830 620
+ 8557 1
= 8558 8328
imp 8559 89
all 8560
imp 8561 89
= 8504 8557
imp 8563 89
all 8564
imp 8565 89
+ 5175 846
= 8521 8567
imp 8568 89
all 8569
imp 8570 89
+ 8567 1
= 8572 5
imp 8573 89
all 8574
imp 8575 89
imp 8576 8535
imp 8571 8577
+ 625 618
spec 8552 8579 8554
spec 8578 629 8580
+ 4830 618
+ 8582 1
= 8583 8557
imp 8584 89
all 8585
imp 8586 89
= 8504 8582
imp 8588 89
all 8589
imp 8590 89
+ 5175 620
= 8521 8592
imp 8593 89
all 8594
imp 8595 89
+ 8592 1
= 8597 5
imp 8598 89
all 8599
imp 8600 89
imp 8601 8535
imp 8596 8602
+ 625 356
spec 8552 8604 8554
spec 8603 8579 8605
= 8553 8604
= 8503 1
imp 8608 8535
spec 110 8553 1384
spec 8609 8604 8610
= 1 8582
addS 625 112
law 8613
refl 8604
law 8615
subst 8612 8604 8553 8614 8616
mp 8607 8611 8617
mp 8591 8606 8618
+ 4830 1
= 8620 4830
imp 8621 89
all 8622
imp 8623 89
+ 5175 1
= 8625 5175
imp 8626 89
all 8627
imp 8628 89
+ 5175 5
= 8597 8630
imp 8631 89
all 8632
imp 8633 89
imp 1433 8634
imp 8629 8635
+ 8538 1
= 8637 8538
imp 8638 89
all 8639
imp 8640 89
+ 8538 17
+ 8642 1
+ 8538 5
= 8643 8644
imp 8645 89
all 8646
imp 8647 89
imp 108 8648
imp 8641 8649
all 8650
+ 6551 1
= 8652 112
imp 8653 89
all 8654
imp 8655 89
+ 6551 17
+ 8657 1
= 8658 135
imp 8659 89
all 8660
imp 8661 89
imp 108 8662
imp 8656 8663
all 8664
all 8665
spec 144 625 1384
spec 8666 625 8667
spec 8651 356 8668
spec 8636 618 8669
spec 92 625 1384
mp 8624 8670 8671
mp 624 8672 1384
mp 8587 8619 8673
mp 8566 8581 8674
+ 1005 1
= 8676 8328
imp 8677 89
all 8678
imp 8679 89
= 8558 1005
imp 8681 89
all 8682
imp 8683 89
= 8572 5570
imp 8685 89
all 8686
imp 8687 89
= 5571 5
imp 8689 89
all 8690
imp 8691 89
imp 8692 8576
imp 8688 8693
+ 8538 1512
+ 8695 1
= 8696 17
imp 8697 89
all 8698
imp 8699 89
= 8696 5
imp 8701 89
all 8702
imp 8703 89
imp 108 8704
imp 8700 8705
all 8706
spec 125 8579 1384
spec 8707 628 8708
spec 8694 629 8709
* 620 168
+ 8711 1
= 8712 1005
imp 8713 89
all 8714
imp 8715 89
= 8558 8711
imp 8717 89
all 8718
imp 8719 89
* 846 356
= 8572 8721
imp 8722 89
all 8723
imp 8724 89
+ 8721 1
= 8726 5
imp 8727 89
all 8728
imp 8729 89
imp 8730 8576
imp 8725 8731
* 618 6
spec 8707 8733 8708
spec 8732 628 8734
= 8579 8733
= 8557 1
imp 8737 8576
spec 110 8579 1384
spec 8738 8733 8739
= 1 8711
mulS 618 5
law 8742
refl 8733
law 8744
subst 8741 8733 8579 8743 8745
mp 8736 8740 8746
mp 8720 8735 8747
= 8726 1171
imp 8749 89
all 8750
imp 8751 89
imp 1414 8752
imp 5174 8753
= 2887 1512
imp 8755 89
all 8756
imp 8757 89
= 5580 1513
imp 8759 89
all 8760
imp 8761 89
imp 108 8762
imp 8758 8763
all 8764
= 6450 112
imp 8766 89
all 8767
imp 8768 89
* 1603 17
+ 8770 1
= 8771 148
imp 8772 89
all 8773
imp 8774 89
imp 108 8775
imp 8769 8776
all 8777
all 8778
spec 157 618 1384
spec 8779 618 8780
spec 8765 6 8781
spec 8754 1 8782
mp 2414 8783 5208
mp 186 8784 1384
mp 8716 8748 8785
mp 8684 8710 8786
= 629 629
spec 8678 17 1384
mp 8788 8789 8442
intro 8790
mp 8680 8787 8791
mp 8562 8675 8792
mp 8518 8556 8793
= 629 626
= 8328 1
imp 8796 8531
spec 110 629 1384
spec 8797 626 8798
= 1 8309
refl 626
law 8801
subst 8800 626 252 1384 8802
subst 8796 252 626 8803 1384
mp 8795 8799 8804
mp 8514 8794 8805
mp 8508 8509 8806
intro 8807
imp 204 89
spec 616 1 1384
spec 615 5 8810
mp 8809 8811 1384
mp 186 8808 8812
intro 8813
dne 8814
intro 8815
intro 8816
intro 8817
gen 8818
gen 8819
gen 8820
gen 8821
gen 8822
gen 8823
mp 639 8502 8824
intro 8825
imp 2236 89
spec 210 1 1384
spec 209 5 8828
imp 345 337
spec 206 5 1384
spec 8830 1 8831
mp 200 8832 1384
mp 204 8829 8833
imp 4486 121
spec 110 5 1384
spec 8835 1 8836
subst 2236 1 5 1384 2256
mp 104 8837 8838
mp 108 1384 8839
intro 8840
mp 8827 8834 8841
intro 8842
gen 8843
gen 8844
mp 617 8826 8845
intro 8846
+ 5 243
= 8848 127
spec 7688 243 1384
* 5 485
+ 17 8851
= 8852 1
spec 2604 243 2605
subst 8853 244 127 8269 8854
mp 8849 8850 8855
intro 8856
mp 7690 1384 8857
intro 8858
gen 8859
mp 247 8261 8860
intro 8861
dne 8862
intro 8863
gen 8864
gen 8865
gen 8866
gen 8867
mp 614 8847 8868
intro 8869
* 6 252
s 8871
* 8872 1
* 7534 17
s 8874
= 8873 8875
imp 8876 89
all 8877
imp 8878 89
imp 1856 8879
all 8880
imp 8881 89
all 8882
imp 204 425
imp 302 8884
all 8885
* 6 569
s 8887
* 8888 1
* 6150 17
s 8890
= 8889 8891
imp 8892 89
all 8893
imp 8894 89
imp 480 8895
all 8896
imp 8897 89
all 8898
imp 8899 89
imp 8886 8900
imp 417 8901
spec 499 17 1384
spec 8902 5 8903
mp 550 8904 1384
mp 557 8905 1384
+ 7539 112
= 5 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8124 8912
imp 8913 89
imp 756 7189
imp 740 8915
all 8916
all 8917
imp 8918 89
imp 8914 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
s 8263
* 484 252
+ 8926 17
* 8925 8927
+ 252 8928
= 8929 519
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 517 8934
imp 8935 89
* 7565 112
s 8937
* 7564 576
+ 8939 127
* 8938 8940
+ 576 8941
= 8942 578
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 575 8947
imp 8948 89
imp 585 8949
imp 568 8950
all 8951
all 8952
imp 8953 89
imp 8936 8954
imp 8955 89
s 375
* 237 127
+ 8958 5
* 8957 8959
+ 127 8960
spec 8922 8961 1384
= 25 484
imp 8963 89
all 8964
imp 8965 89
imp 121 6378
spec 175 5 1384
spec 8967 237 8968
= 128 484
imp 8970 89
all 8971
imp 8972 89
= 25 127
imp 8974 89
all 8975
imp 8976 89
= 113 252
imp 8978 89
all 8979
imp 8980 89
imp 4709 121
imp 8981 8982
= 128 17
imp 8984 89
all 8985
imp 8986 89
imp 108 692
imp 8987 8988
all 8989
spec 125 5 1384
spec 8990 112 8991
spec 8983 237 8992
mp 8977 8993 1384
+ 2660 1
= 8995 484
imp 8996 89
all 8997
imp 8998 89
= 128 2660
imp 9000 89
all 9001
imp 9002 89
* 51 252
= 1255 9004
imp 9005 89
all 9006
imp 9007 89
+ 9004 1
= 9009 5
imp 9010 89
all 9011
imp 9012 89
imp 9013 4709
imp 9008 9014
= 1476 17
imp 9016 89
all 9017
imp 9018 89
imp 108 1480
imp 9019 9020
all 9021
spec 125 112 1384
spec 9022 2580 9023
spec 9015 237 9024
= 112 2580
imp 4588 4709
spec 110 112 1384
spec 9027 2580 9028
= 1 2660
spec 56 112 1384
refl 2580
law 9032
subst 9030 2580 112 9031 9033
mp 9026 9029 9034
mp 9003 9025 9035
= 128 127
imp 9037 89
all 9038
imp 9039 89
= 289 356
imp 9041 89
all 9042
imp 9043 89
= 289 618
imp 9045 89
all 9046
imp 9047 89
= 9009 625
imp 9049 89
all 9050
imp 9051 89
imp 4709 9052
imp 9048 9053
= 289 620
imp 9055 89
all 9056
imp 9057 89
+ 2569 1
= 9059 1005
imp 9060 89
all 9061
imp 9062 89
imp 108 9063
imp 9058 9064
all 9065
= 9059 148
imp 9067 89
all 9068
imp 9069 89
imp 108 9070
imp 550 9071
all 9072
all 9073
spec 157 51 1384
spec 9074 168 9075
spec 9066 112 9076
spec 9054 112 9077
spec 293 17 1384
mp 9044 9078 9079
spec 92 112 1384
mp 9040 9080 9081
mp 8999 9036 9082
mp 8973 8994 9083
mp 8966 8969 9084
mp 517 1384 9085
* 1 8959
+ 9087 127
* 9088 238
+ 9089 5
= 8961 9090
spec 8931 9088 1384
s 527
* 9093 8927
+ 252 9094
* 1 8927
+ 9096 252
* 9097 485
+ 9098 17
= 9095 9099
s 8125
* 7533 569
+ 9102 5
* 9101 9103
+ 569 9104
* 1 9103
+ 9106 569
* 9107 7534
+ 9108 5
= 9105 9109
all 9110
s 8148
* 7564 17
+ 9113 5
* 9112 9114
+ 17 9115
* 1 9114
+ 9117 17
* 9118 7565
+ 9119 5
= 9116 9120
all 9121
all 9122
spec 512 237 1384
spec 9123 127 9124
spec 9111 5 9125
spec 9100 1 9126
mp 9091 9092 9127
intro 9128
mp 8933 9086 9129
intro 9130
mp 8936 1384 9131
= 8203 8941
imp 9133 89
all 9134
imp 9135 89
* 6713 1
= 9137 5
imp 9138 89
all 9139
imp 9140 89
+ 747 5
= 9142 6750
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 6749 9147
imp 9148 89
imp 9141 9149
imp 6757 9150
+ 9102 112
* 8875 9152
= 169 6759
imp 9154 89
all 9155
imp 9156 89
+ 6764 17
= 780 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
* 6759 1
= 9166 5
imp 9167 89
all 9168
imp 9169 89
+ 780 5
= 9171 9158
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 9157 9176
imp 9177 89
imp 9170 9178
imp 9165 9179
all 9180
= 169 7306
imp 9182 89
all 9183
imp 9184 89
+ 7311 17
= 1264 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
* 7306 1
= 9194 5
imp 9195 89
all 9196
imp 9197 89
+ 1264 5
= 9199 9186
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9185 9204
imp 9205 89
imp 9198 9206
imp 9193 9207
all 9208
all 9209
= 1441 519
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 517 9215
imp 9216 89
+ 1441 5
= 9218 519
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 517 9223
imp 9224 89
imp 531 9225
imp 9217 9226
all 9227
all 9228
all 9229
spec 545 569 1384
spec 9230 252 9231
spec 9210 5 9232
spec 9181 1 9233
spec 9151 9153 9234
mp 585 9235 1384
= 8203 8938
imp 9237 89
all 9238
imp 9239 89
* 846 576
s 9241
* 9242 127
s 9243
= 9137 9244
imp 9245 89
all 9246
imp 9247 89
* 9244 5
= 9137 9249
imp 9250 89
all 9251
imp 9252 89
imp 9248 9253
= 9166 17
imp 9255 89
all 9256
imp 9257 89
= 9166 69
imp 9259 89
all 9260
imp 9261 89
imp 9258 9262
all 9263
spec 322 8872 1384
spec 9264 8875 9265
spec 9254 9152 9266
* 6 576
s 9268
* 9269 1
= 9270 9244
imp 9271 89
all 9272
imp 9273 89
imp 1485 9274
spec 9275 5 1384
mp 568 9276 1384
mp 9240 9267 9277
mp 9136 9236 9278
intro 9279
intro 9280
gen 9281
gen 9282
mp 8953 9132 9283
intro 9284
mp 8956 8962 9285
intro 9286
mp 8924 1384 9287
intro 9288
gen 9289
mp 8883 8906 9290
intro 9291
dne 9292
intro 9293
intro 9294
intro 9295
gen 9296
gen 9297
gen 9298
gen 9299
mp 609 8870 9300
intro 9301
mp 517 1384 1384
intro 9303
intro 9304
mp 525 1384 9305
intro 9306
dne 9307
mp 517 1384 9308
mp 523 1384 1384
intro 9310
intro 9311
mp 525 1384 9312
intro 9313
dne 9314
+ 569 17
= 9316 8907
imp 9317 89
all 9318
imp 9319 89
= 8125 17
imp 9321 89
all 9322
+ 576 112
+ 7570 127
= 9324 9325
imp 9326 89
all 9327
imp 9328 89
* 8 7534
+ 9330 112
= 9316 9331
spec 9327 8 1384
* 18 7565
+ 9334 127
= 4144 9335
* 5 7534
+ 9337 112
= 1 576
refl 569
law 9340
subst 9339 569 9338 1384 9341
* 17 7565
+ 9343 127
+ 9344 1
= 9345 9335
* 7565 5
= 1 9347
refl 8125
law 9349
subst 9348 8125 17 1384 9350
subst 4591 17 8125 9351 4599
+ 9344 9347
= 9353 1
* 127 252
* 1 9355
* 5 9355
+ 253 112
+ 9357 9358
+ 5 9359
+ 2760 9360
+ 9356 9361
+ 1 9362
= 1 9335
= 9335 1
+ 9357 253
+ 5 9366
+ 2760 9367
+ 9356 9368
+ 1 9369
+ 9370 112
* 252 569
* 5 9372
* 17 9372
+ 9374 4589
+ 17 9375
+ 894 9376
+ 9373 9377
+ 5 9378
+ 9379 127
= 9380 1
+ 9369 112
+ 1 9382
+ 9378 127
+ 5 9384
= 9385 8
= 9384 1
+ 9368 112
+ 9356 9388
+ 9377 127
+ 9373 9390
+ 9373 1
= 9391 9392
= 9390 1
+ 9367 112
+ 2760 9395
+ 9376 127
+ 894 9397
+ 894 1
= 9398 9399
= 9397 1
+ 9366 112
+ 5 9402
+ 9375 127
+ 17 9404
= 9405 25
+ 9375 1
+ 4589 1
+ 9374 9408
= 9407 9409
* 569 576
* 112 9411
+ 9412 5
+ 9413 1
+ 9412 8
= 9414 9415
all 9416
spec 23 9357 1384
spec 9417 253 9418
spec 9410 112 9419
refl 9403
law 9421
subst 9406 9402 9359 9420 9422
+ 9376 1
+ 17 9407
= 9424 9425
+ 112 8
= 159 9427
all 9428
spec 23 5 1384
spec 9429 9366 9430
spec 9426 112 9431
subst 9401 9403 9360 9423 9432
refl 9396
law 9434
subst 9400 9395 9360 9433 9435
+ 9377 1
+ 894 9424
= 9437 9438
* 17 576
+ 9440 5
+ 9441 1
+ 9440 8
= 9442 9443
all 9444
spec 23 2760 1384
spec 9445 9367 9446
spec 9439 112 9447
subst 9394 9396 9361 9436 9448
refl 9389
law 9450
subst 9393 9388 9361 9449 9451
+ 9378 1
+ 9373 9437
= 9453 9454
* 17 9411
+ 9456 5
+ 9457 1
+ 9456 8
= 9458 9459
all 9460
spec 23 9356 1384
spec 9461 9368 9462
spec 9455 112 9463
subst 9387 9389 9362 9452 9464
refl 9383
law 9466
subst 9386 9382 9362 9465 9467
+ 9379 1
+ 5 9453
= 9469 9470
spec 23 1 1384
spec 22 9369 9472
spec 9471 112 9473
subst 9381 9383 9363 9468 9474
= 9335 5526
= 9334 1
+ 9355 252
+ 51 9478
* 13 9479
+ 5 17
+ 9372 569
+ 51 9482
* 9481 9483
= 9484 1
+ 9356 2760
+ 1 9486
+ 9487 9367
+ 9373 894
+ 5 9489
+ 9490 9376
= 9491 1
+ 9486 9367
+ 1 9493
+ 9489 9376
+ 5 9495
= 9496 8
+ 9489 1
+ 9373 9399
= 9498 9499
spec 9461 2760 9462
spec 9500 9367 9501
refl 9494
law 9503
subst 9497 9493 9369 9502 9504
+ 9490 1
+ 5 9498
= 9506 9507
spec 22 9486 9472
spec 9508 9367 9509
subst 9492 9494 9370 9505 9510
* 1 9479
* 5 9479
+ 9512 9513
* 5 9483
* 17 9483
+ 9515 9516
= 9517 1
+ 9487 9513
+ 9490 9516
= 9520 9506
= 9516 1
* 5 51
* 5 9478
+ 9523 9524
* 17 51
* 17 9482
+ 9526 9527
= 9528 1
+ 5 9524
+ 17 9527
= 9531 25
+ 9372 1
* 17 9533
+ 9374 70
= 9534 9535
* 112 8
+ 148 311
= 9537 9538
all 9539
spec 74 5 1384
spec 9540 9355 9541
spec 9536 252 9542
refl 9530
law 9544
subst 9532 9524 9366 9543 9545
+ 1 9527
= 9528 9547
refl 9525
law 9549
subst 9548 9523 5 3814 9550
subst 9529 9530 9367 9546 9551
* 17 289
+ 9526 70
= 9553 9554
spec 9540 51 9541
spec 9555 9478 9556
subst 9522 9525 9367 9552 9557
refl 9519
law 9559
subst 9521 9513 9367 9558 9560
+ 1 9516
= 9517 9562
= 9515 1
* 1 9478
+ 52 9565
* 5 9482
+ 9523 9567
= 9568 1
+ 1 9565
+ 5 9567
= 9571 8
* 5 9533
+ 9373 59
= 9573 9574
spec 74 1 1384
spec 73 9355 9576
spec 9575 252 9577
refl 9570
law 9579
subst 9572 9565 9486 9578 9580
+ 1 9567
= 9568 9582
spec 53 1 1384
refl 9566
law 9585
subst 9583 52 1 9584 9586
subst 9569 9570 9487 9581 9587
* 5 289
+ 9523 59
= 9589 9590
spec 73 51 9576
spec 9591 9478 9592
subst 9564 9566 9487 9588 9593
refl 9514
law 9595
subst 9563 9512 9487 9594 9596
subst 9518 9519 9488 9561 9597
* 9481 1
+ 59 70
= 9599 9600
spec 80 1 1384
spec 79 5 9602
spec 9601 9479 9603
subst 9485 9514 9488 9598 9604
subst 9485 9488 9370 9511 9605
* 13 7534
* 9481 7565
= 9608 9599
= 7565 1
+ 9478 51
+ 9482 51
= 9612 1
+ 51 252
+ 9355 9614
+ 9372 289
+ 51 9533
= 9616 9617
+ 9411 8
+ 9411 1
+ 5 9620
= 9619 9621
all 9622
spec 34 9355 1384
spec 9623 51 9624
spec 9618 252 9625
+ 9355 4186
+ 569 51
+ 9372 9628
= 9629 9533
+ 1 569
= 1476 9631
spec 15 252 1384
spec 9632 51 9633
refl 9627
law 9635
subst 9630 4186 9614 9634 9636
+ 9482 1
+ 9372 1476
= 9638 9639
+ 9411 5
+ 9641 1
= 9642 9619
all 9643
spec 23 9355 1384
spec 9644 252 9645
spec 9640 51 9646
subst 9613 9627 9615 9637 9647
subst 9613 9615 9479 9626 9648
s 9478
= 1 9612
+ 9478 0
s 9652
+ 9482 0
s 9654
= 9655 193
add0 9478
law 9657
refl 9653
law 9659
subst 9656 9652 9478 9658 9660
addS 9478 0
law 9662
subst 9613 9653 9650 9661 9663
refl 9611
law 9665
subst 9651 9611 9650 9664 9666
= 7565 193
= 7564 1
* 4172 252
* 9614 569
= 9671 1
+ 252 9355
spec 9632 9355 9633
+ 9004 9355
* 51 569
+ 9676 9372
+ 1 9372
= 9677 9678
spec 56 252 1384
refl 9675
law 9681
subst 9679 9004 252 9680 9682
* 9614 1
+ 55 1317
= 9684 9685
spec 5519 127 5520
spec 9686 252 9687
subst 9672 9675 9673 9683 9688
subst 9672 9673 9478 9674 9689
= 7564 3919
= 620 1
= 1 4186
= 4186 1
= 3725 193
add0 127
law 9696
refl 5533
law 9698
subst 9695 5532 127 9697 9699
addS 127 0
law 9701
subst 9694 5533 618 9700 9702
refl 4184
law 9704
subst 9693 4184 618 9703 9705
subst 9692 4184 4172 4189 9706
refl 7533
law 9708
subst 9691 618 4172 9707 9709
subst 9669 9670 9478 9690 9710
refl 7534
law 9712
subst 9668 7533 9478 9711 9713
subst 9610 9650 9611 9667 9714
subst 9610 9611 9479 9649 9715
refl 9607
law 9717
subst 9609 7534 9479 9716 9718
= 9334 7570
spec 2604 1 2605
refl 9330
law 9722
subst 9720 8 13 9721 9723
subst 9477 9607 9480 9719 9724
subst 9477 9480 9370 9606 9725
refl 9331
law 9727
subst 9476 9330 9370 9726 9728
subst 9365 9371 9363 9475 9729
subst 9364 9331 9363 9730 9728
+ 9360 9487
+ 4589 127
+ 9374 9733
+ 17 9734
+ 9735 9490
= 9736 1
+ 2760 9359
+ 9356 9738
+ 1 9739
+ 5 9740
+ 894 9734
+ 9373 9742
+ 5 9743
+ 17 9744
= 9745 1
+ 5 9739
+ 1 9747
+ 17 9743
+ 5 9749
= 9750 8
= 9749 1
+ 5 9738
+ 9356 9753
+ 17 9742
+ 9373 9755
= 9756 9392
+ 17 9399
+ 894 25
= 9758 9759
+ 5 113
= 9427 9761
all 9762
spec 34 5 1384
spec 9763 2760 9764
spec 9760 9359 9765
refl 9754
law 9767
subst 9757 9753 9361 9766 9768
+ 17 9392
+ 9373 25
= 9770 9771
spec 9763 9356 9764
spec 9772 9738 9773
subst 9752 9754 9362 9769 9774
refl 9748
law 9776
subst 9751 9747 9362 9775 9777
spec 9763 1 9764
spec 32 9739 9779
subst 9746 9748 9363 9778 9780
+ 9359 9487
+ 5 9782
+ 9734 9490
+ 17 9784
= 9785 25
= 9784 1
+ 2760 9358
+ 9356 9788
+ 1 9789
+ 9357 9790
+ 894 9733
+ 9373 9792
+ 5 9793
+ 9374 9794
= 9795 1
+ 9357 9789
+ 1 9797
+ 9374 9793
+ 5 9799
= 9800 8
= 9799 1
+ 9357 9788
+ 9356 9803
+ 9374 9792
+ 9373 9805
= 9806 9392
+ 9374 9399
+ 9374 1
+ 894 9809
= 9808 9810
+ 9412 1
+ 5 9812
= 9415 9813
all 9814
spec 34 9357 1384
spec 9815 2760 9816
spec 9811 9358 9817
refl 9804
law 9819
subst 9807 9803 9738 9818 9820
+ 9374 9392
+ 9373 9809
= 9822 9823
spec 9815 9356 9816
spec 9824 9788 9825
subst 9802 9804 9739 9821 9826
refl 9798
law 9828
subst 9801 9797 9739 9827 9829
+ 9374 8
+ 5 9809
= 9831 9832
spec 9815 1 9816
spec 9833 9789 9834
subst 9796 9798 9740 9830 9835
+ 9358 9487
+ 9357 9837
+ 9733 9490
+ 9374 9839
= 9840 9809
= 9839 1
+ 2760 112
+ 9356 9843
+ 1 9844
+ 253 9845
+ 894 127
+ 9373 9847
+ 5 9848
+ 4589 9849
= 9850 1
+ 253 9844
+ 1 9852
+ 4589 9848
+ 5 9854
= 9855 8
= 9854 1
+ 253 9843
+ 9356 9858
+ 4589 9847
+ 9373 9860
= 9861 9392
+ 4589 9399
+ 894 9408
= 9863 9864
+ 5781 8
+ 5781 1
+ 5 9867
= 9866 9868
all 9869
spec 34 253 1384
spec 9870 2760 9871
spec 9865 112 9872
refl 9859
law 9874
subst 9862 9858 9788 9873 9875
+ 4589 9392
+ 9373 9408
= 9877 9878
spec 9870 9356 9871
spec 9879 9843 9880
subst 9857 9859 9789 9876 9881
refl 9853
law 9883
subst 9856 9852 9789 9882 9884
+ 4589 8
+ 5 9408
= 9886 9887
spec 9870 1 9871
spec 9888 9844 9889
subst 9851 9853 9790 9885 9890
+ 112 9487
+ 253 9892
+ 127 9490
+ 4589 9894
= 9895 9408
= 9894 1
+ 112 9486
+ 1 9898
+ 127 9489
+ 5 9900
= 9901 8
= 9900 1
+ 112 2760
+ 9356 9904
+ 127 894
+ 9373 9906
= 9907 9392
spec 5527 2760 5528
refl 9905
law 9910
subst 9908 9904 9843 9909 9911
+ 127 9392
+ 9373 128
= 9913 9914
+ 252 8
+ 5 1255
= 9916 9917
all 9918
spec 34 112 1384
spec 9919 9356 9920
spec 9915 2760 9921
subst 9903 9905 9844 9912 9922
refl 9899
law 9924
subst 9902 9898 9844 9923 9925
spec 9919 1 9920
spec 4179 9486 9927
subst 9897 9899 9845 9926 9928
refl 9893
law 9930
subst 9896 9892 9845 9929 9931
+ 9733 1
+ 4589 128
= 9933 9934
+ 5781 5
+ 9936 1
= 9937 9866
all 9938
spec 23 253 1384
spec 9939 112 9940
spec 9935 9487 9941
subst 9842 9893 9846 9932 9942
subst 9842 9846 9790 9891 9943
refl 9838
law 9945
subst 9841 9837 9790 9944 9946
+ 9734 1
+ 9374 9933
= 9948 9949
spec 9417 9358 9418
spec 9950 9487 9951
subst 9787 9838 9791 9947 9952
subst 9787 9791 9740 9836 9953
refl 9783
law 9955
subst 9786 9782 9740 9954 9956
+ 9735 1
+ 17 9948
= 9958 9959
spec 9429 9359 9430
spec 9960 9487 9961
subst 9737 9783 9741 9957 9962
subst 9737 9741 9363 9781 9963
+ 9360 8125
+ 9735 9347
= 9966 9958
= 9347 1
* 9479 1
* 9483 5
= 9970 1
* 9478 1
+ 55 9972
* 9482 5
+ 218 9974
= 9975 1
+ 1 9972
+ 5 9974
= 9978 8
= 9974 1
* 9355 1
+ 9981 1317
* 9372 5
+ 9983 2682
= 9984 1
+ 9356 1317
+ 9373 2682
= 9987 9392
= 1552 3919
spec 66 252 1384
spec 9989 1 9990
refl 9986
law 9992
subst 9988 1317 2760 9991 9993
+ 1 2682
= 9984 9995
= 9983 1
* 127 2760
* 252 894
= 9999 1
* 4050 252
* 253 1
* 5 1317
= 10002 10003
spec 85 127 4046
spec 10004 252 10005
* 1360 252
* 4061 569
= 10008 3919
spec 2761 1 2762
refl 10007
law 10011
subst 10009 1360 4050 10010 10012
= 1 10008
* 2682 1
* 569 59
= 10015 10016
all 10017
spec 86 127 1384
spec 10018 1 10019
spec 4064 252 10020
subst 10014 10007 9998 10021 10012
subst 10000 10007 10001 10013 10022
subst 10000 10001 9356 10006 10023
* 127 1317
* 252 2682
= 10026 1317
refl 10025
law 10028
subst 10027 1317 2760 9991 10029
* 9372 1
* 252 1552
= 10031 10032
spec 10018 252 10019
spec 10033 1 10034
subst 9997 10025 9998 10030 10035
subst 9997 9998 9356 10024 10036
refl 9982
law 10038
subst 9996 9981 9356 10037 10039
subst 9985 9986 9486 9994 10040
* 9482 1
+ 10031 1552
= 10042 10043
* 9641 1
* 9411 1
+ 10046 59
= 10045 10047
all 10048
spec 80 9355 1384
spec 10049 252 10050
spec 10044 1 10051
subst 9980 9982 9486 10041 10052
refl 9977
law 10054
subst 9979 9972 9486 10053 10055
+ 1 9974
= 9975 10057
spec 56 1 1384
refl 9973
law 10060
subst 10058 55 1 10059 10061
subst 9976 9977 9487 10056 10062
* 9483 1
+ 55 10042
= 10064 10065
spec 5519 9478 5520
spec 10066 1 10067
subst 9971 9973 9487 10063 10068
= 9347 64
subst 10070 7534 9479 9716 9350
subst 9968 9969 9487 10069 10071
refl 9965
law 10073
subst 9967 8125 9487 10072 10074
+ 1 9347
= 9353 10076
= 9344 1
= 9344 5526
= 9343 1
= 9343 70
refl 9337
law 10082
subst 10081 7534 9479 9716 10083
subst 10080 9513 9367 9558 10084
refl 9338
law 10086
subst 10079 9337 9367 10085 10087
subst 10078 9395 9360 9433 10088
+ 9338 8125
refl 10090
law 10091
subst 10077 9338 9360 10089 10092
subst 9354 9965 9732 10075 10093
subst 9354 9732 9363 9964 10094
subst 9354 9363 9331 9731 10095
subst 9346 8125 17 9352 10096
subst 9336 9338 569 9342 10097
mp 9332 9333 10098
intro 10099
mp 9329 1384 10100
intro 10101
gen 10102
mp 9323 1384 10103
intro 10104
dne 10105
mp 9320 1384 10106
intro 10107
gen 10108
mp 522 9315 10109
intro 10110
dne 10111
mp 536 9309 10112
intro 10113
intro 10114
intro 10115
gen 10116
gen 10117
gen 10118
gen 10119
gen 10120
mp 546 9302 10121
intro 10122
+ 3721 17
* 723 10124
+ 112 10125
= 10126 1
* 1 5345
* 17 112
* 1 10129
* 112 112
* 17 10131
* 1 10132
+ 17 10129
+ 5 10134
+ 10133 10135
+ 10130 10136
+ 10128 10137
+ 64 10138
* 5 10124
+ 10140 112
* 10141 618
+ 10142 17
= 1 10143
= 10143 1
+ 10133 10134
+ 10130 10146
+ 10128 10147
+ 64 10148
+ 10149 5
* 5 5350
* 112 127
* 5 10152
* 127 127
* 112 10154
* 5 10155
+ 112 10152
+ 10156 10157
+ 10153 10158
+ 10151 10159
+ 2053 10160
+ 10161 17
= 10162 1
+ 10148 5
+ 64 10164
+ 10160 17
+ 2053 10166
+ 2053 1
= 10167 10168
= 10166 1
+ 10147 5
+ 10128 10171
+ 10159 17
+ 10151 10173
+ 10151 1
= 10174 10175
= 10173 1
+ 10146 5
+ 10130 10178
+ 10158 17
+ 10153 10180
+ 10153 1
= 10181 10182
= 10180 1
+ 10134 5
+ 10133 10185
+ 10157 17
+ 10156 10187
+ 10156 1
= 10188 10189
= 10187 1
+ 5 10129
+ 17 10192
+ 112 25
+ 17 113
= 10194 10195
spec 4180 5 4181
spec 10196 10129 10197
+ 10129 5
+ 17 10199
+ 10152 17
+ 112 10201
= 10202 113
+ 10152 1
+ 1 10152
= 10204 10205
spec 15 10129 1384
spec 10206 5 10207
refl 10200
law 10209
subst 10203 10199 10192 10208 10210
+ 10157 1
+ 112 10204
= 10212 10213
spec 4199 10129 4200
spec 10214 5 10215
subst 10191 10200 10193 10211 10216
subst 10191 10193 10135 10198 10217
refl 10186
law 10219
subst 10190 10185 10135 10218 10220
+ 10158 1
+ 10156 10212
= 10222 10223
* 252 252
* 127 10225
* 17 10226
+ 10227 5
+ 10228 1
+ 10227 8
= 10229 10230
all 10231
spec 23 10133 1384
spec 10232 10134 10233
spec 10224 5 10234
subst 10184 10186 10136 10221 10235
refl 10179
law 10237
subst 10183 10178 10136 10236 10238
+ 10159 1
+ 10153 10222
= 10240 10241
* 17 9355
+ 10243 5
+ 10244 1
+ 10243 8
= 10245 10246
all 10247
spec 23 10130 1384
spec 10248 10146 10249
spec 10242 5 10250
subst 10177 10179 10137 10239 10251
refl 10172
law 10253
subst 10176 10171 10137 10252 10254
+ 10160 1
+ 10151 10240
= 10256 10257
* 17 854
+ 10259 5
+ 10260 1
+ 10259 8
= 10261 10262
all 10263
spec 23 10128 1384
spec 10264 10147 10265
spec 10258 5 10266
subst 10170 10172 10138 10255 10267
refl 10165
law 10269
subst 10169 10164 10138 10268 10270
+ 10161 1
+ 2053 10256
= 10272 10273
+ 10199 1
+ 10129 8
= 10275 10276
all 10277
spec 23 64 1384
spec 10278 10148 10279
spec 10274 5 10280
subst 10163 10165 10139 10271 10281
= 10143 42
= 10142 1
+ 10130 17
+ 64 10285
* 10286 4118
+ 10153 112
+ 2053 10288
* 10289 4172
= 10290 1
+ 64 10128
+ 10292 10147
+ 2053 10151
+ 10294 1
+ 2053 10175
= 10295 10296
spec 10278 10128 10279
spec 10297 10147 10298
* 64 4118
* 10285 4118
+ 10300 10301
* 2053 4172
* 10288 4172
+ 10303 10304
= 10305 1
+ 10292 10301
+ 10294 10304
= 10308 10295
= 10304 1
+ 10130 10133
+ 10311 10134
+ 10153 10156
+ 10313 1
+ 10153 10189
= 10314 10315
spec 10248 10133 10249
spec 10316 10134 10317
* 10130 4118
* 17 4118
+ 10319 10320
* 10153 4172
* 112 4172
+ 10322 10323
= 10324 1
+ 10311 10320
+ 10313 10323
= 10327 10314
= 10323 1
+ 9526 10129
* 112 51
+ 10331 10152
= 10332 10205
spec 53 17 1384
refl 10330
law 10335
subst 10333 9526 17 10334 10336
* 112 289
+ 10331 311
= 10338 10339
* 127 8
+ 2674 1360
= 10341 10342
all 10343
spec 74 17 1384
spec 10344 51 10345
spec 10340 112 10346
subst 10329 10330 10134 10337 10347
refl 10326
law 10349
subst 10328 10320 10134 10348 10350
+ 1 10323
= 10324 10352
= 10322 1
* 10130 51
* 10130 112
+ 10355 10356
* 10153 51
* 10153 127
+ 10358 10359
= 10360 1
+ 10130 10356
+ 10153 10359
= 10363 10182
= 10359 1
* 10129 112
* 1 10366
* 10152 127
* 5 10368
= 10369 59
* 10152 1
* 112 1360
= 10371 10372
all 4060
spec 86 17 1384
spec 10374 112 10375
spec 10373 112 10376
refl 10367
law 10378
subst 10370 10366 10132 10377 10379
* 10153 1
* 5 10371
= 10381 10382
spec 85 10129 4046
spec 10383 112 10384
subst 10365 10367 10133 10380 10385
refl 10362
law 10387
subst 10364 10356 10133 10386 10388
+ 1 10359
= 10360 10390
spec 53 10130 1384
refl 10357
law 10393
subst 10391 10355 10130 10392 10394
subst 10361 10362 10311 10389 10395
* 10153 289
+ 10358 10381
= 10397 10398
* 10243 8
* 10243 5
* 10243 1
+ 10401 10402
= 10400 10403
all 10404
spec 74 10130 1384
spec 10405 51 10406
spec 10399 112 10407
subst 10354 10357 10311 10396 10408
refl 10321
law 10410
subst 10353 10319 10311 10409 10411
subst 10325 10326 10312 10351 10412
* 10288 1
+ 10381 311
= 10414 10415
* 10244 1
+ 10402 59
= 10417 10418
all 10419
spec 80 10130 1384
spec 10420 17 10421
spec 10416 4118 10422
subst 10310 10321 10312 10413 10423
subst 10310 10312 10147 10318 10424
refl 10307
law 10426
subst 10309 10301 10147 10425 10427
+ 1 10304
= 10305 10429
= 10303 1
* 64 51
* 64 112
+ 10432 10433
* 2053 51
* 2053 127
+ 10435 10436
= 10437 1
+ 64 10433
+ 2053 10436
= 10440 10168
* 2053 1
* 5 70
= 10442 10443
spec 85 5 4046
spec 10444 112 10445
refl 10439
law 10447
subst 10441 10433 10128 10446 10448
+ 1 10436
= 10437 10450
spec 53 64 1384
refl 10434
law 10453
subst 10451 10432 64 10452 10454
subst 10438 10439 10292 10449 10455
* 2053 289
+ 10435 10442
= 10457 10458
* 10129 8
* 10129 5
* 10129 1
+ 10461 10462
= 10460 10463
all 10464
spec 74 64 1384
spec 10465 51 10466
spec 10459 112 10467
subst 10431 10434 10292 10456 10468
refl 10302
law 10470
subst 10430 10300 10292 10469 10471
subst 10306 10307 10293 10428 10472
* 10289 1
+ 10442 10414
= 10474 10475
* 10199 1
+ 10462 59
= 10477 10478
all 10479
spec 80 64 1384
spec 10480 10285 10481
spec 10476 4118 10482
subst 10291 10302 10293 10473 10483
subst 10291 10293 10149 10299 10484
* 10286 356
* 10289 618
= 10487 10474
refl 10486
law 10489
subst 10488 356 4118 5546 10490
* 1 618
= 10142 10492
= 10141 1
+ 64 10130
+ 10495 17
+ 2053 10153
+ 10497 1
+ 2053 10182
= 10498 10499
spec 10278 10130 10279
spec 10500 17 10501
= 10141 4144
= 10140 1
* 1 10192
* 5 25
+ 2053 59
= 10506 10507
spec 73 5 9576
spec 10508 10129 10509
= 10140 59
= 10124 1
= 10124 42
spec 4051 17 4052
refl 502
law 10515
subst 10513 406 10129 10514 10516
subst 10512 10199 10192 10208 10517
refl 505
law 10519
subst 10511 502 10192 10518 10520
subst 10504 10505 10495 10510 10521
refl 506
law 10523
subst 10503 505 10495 10522 10524
subst 10494 10496 10286 10502 10525
refl 507
law 10527
subst 10493 506 10286 10526 10528
subst 10284 10486 10287 10491 10529
subst 10284 10287 10149 10485 10530
refl 508
law 10532
subst 10283 507 10149 10531 10533
subst 10145 10150 10139 10282 10534
subst 10144 508 10139 10535 10533
+ 10133 10192
+ 10130 10537
+ 10128 10538
+ 64 10539
+ 17 10540
+ 17 10152
+ 10156 10542
+ 10153 10543
+ 10151 10544
+ 2053 10545
+ 112 10546
= 10547 1
+ 17 10539
+ 64 10549
+ 112 10545
+ 2053 10551
= 10552 10168
= 10551 1
+ 17 10538
+ 10128 10555
+ 112 10544
+ 10151 10557
= 10558 10175
= 10557 1
+ 17 10537
+ 10130 10561
+ 112 10543
+ 10153 10563
= 10564 10182
= 10563 1
+ 10133 10193
+ 112 10542
+ 10156 10568
= 10569 10189
refl 10567
law 10571
subst 10570 10193 10135 10198 10572
+ 112 10189
+ 10156 113
= 10574 10575
spec 4180 10133 4181
spec 10576 10192 10577
subst 10566 10567 10136 10573 10578
refl 10562
law 10580
subst 10565 10561 10136 10579 10581
+ 112 10182
+ 10153 113
= 10583 10584
spec 4180 10130 4181
spec 10585 10537 10586
subst 10560 10562 10137 10582 10587
refl 10556
law 10589
subst 10559 10555 10137 10588 10590
+ 112 10175
+ 10151 113
= 10592 10593
spec 4180 10128 4181
spec 10594 10538 10595
subst 10554 10556 10138 10591 10596
refl 10550
law 10598
subst 10553 10549 10138 10597 10599
+ 112 10168
+ 2053 113
= 10601 10602
spec 4180 64 4181
spec 10603 10539 10604
subst 10548 10550 10139 10600 10605
= 10126 113
= 10125 1
+ 1 1032
+ 51 10609
* 10610 10192
+ 5 2565
+ 51 10612
* 10613 10542
= 10614 1
+ 10128 10311
+ 64 10616
+ 10192 10617
+ 10151 10313
+ 2053 10619
+ 10542 10620
= 10621 1
+ 10133 10129
+ 10130 10623
+ 10128 10624
+ 64 10625
+ 5 10626
+ 10156 10152
+ 10153 10628
+ 10151 10629
+ 2053 10630
+ 17 10631
= 10632 1
+ 5 10625
+ 64 10634
+ 17 10630
+ 2053 10636
= 10637 10168
= 10636 1
+ 5 10624
+ 10128 10640
+ 17 10629
+ 10151 10642
= 10643 10175
= 10642 1
+ 5 10623
+ 10130 10646
+ 17 10628
+ 10153 10648
= 10649 10182
+ 17 10189
+ 10156 25
= 10651 10652
spec 9763 10133 9764
spec 10653 10129 10654
refl 10647
law 10656
subst 10650 10646 10537 10655 10657
+ 17 10182
+ 10153 25
= 10659 10660
spec 9763 10130 9764
spec 10661 10623 10662
subst 10645 10647 10538 10658 10663
refl 10641
law 10665
subst 10644 10640 10538 10664 10666
+ 17 10175
+ 10151 25
= 10668 10669
spec 9763 10128 9764
spec 10670 10624 10671
subst 10639 10641 10539 10667 10672
refl 10635
law 10674
subst 10638 10634 10539 10673 10675
+ 17 10168
+ 2053 25
= 10677 10678
spec 9763 64 9764
spec 10679 10625 10680
subst 10633 10635 10540 10676 10681
+ 10129 10617
+ 5 10683
+ 10152 10620
+ 17 10685
= 10686 25
= 10685 1
+ 10129 10616
+ 64 10689
+ 10152 10619
+ 2053 10691
= 10692 10168
= 10691 1
+ 10129 10311
+ 10128 10695
+ 10152 10313
+ 10151 10697
= 10698 10175
= 10697 1
+ 10129 10133
+ 10130 10701
+ 10152 10156
+ 10153 10703
= 10704 10182
spec 10206 10133 10207
refl 10702
law 10707
subst 10705 10701 10623 10706 10708
+ 10152 10182
+ 10153 10204
= 10710 10711
+ 9355 8
+ 9355 1
+ 5 10714
= 10713 10715
all 10716
spec 34 10129 1384
spec 10717 10130 10718
spec 10712 10133 10719
subst 10700 10702 10624 10709 10720
refl 10696
law 10722
subst 10699 10695 10624 10721 10723
+ 10152 10175
+ 10151 10204
= 10725 10726
spec 10717 10128 10718
spec 10727 10311 10728
subst 10694 10696 10625 10724 10729
refl 10690
law 10731
subst 10693 10689 10625 10730 10732
+ 10152 10168
+ 2053 10204
= 10734 10735
spec 10717 64 10718
spec 10736 10616 10737
subst 10688 10690 10626 10733 10738
refl 10684
law 10740
subst 10687 10683 10626 10739 10741
+ 10542 1
+ 17 10204
= 10743 10744
spec 9429 10129 9430
spec 10745 10617 10746
subst 10622 10684 10627 10742 10747
subst 10622 10627 10540 10682 10748
* 51 10192
* 10609 10192
+ 10750 10751
* 51 10542
* 10612 10542
+ 10753 10754
= 10755 1
+ 10192 10751
+ 10542 10754
= 10758 10743
= 10754 1
+ 10128 10133
+ 10495 10761
+ 10151 10156
+ 10497 10763
= 10764 1
+ 10130 10761
+ 64 10766
+ 10153 10763
+ 2053 10768
= 10769 10168
+ 10153 10175
+ 10151 10182
= 10771 10772
+ 10243 1
+ 5 10774
= 10246 10775
all 10776
spec 34 10130 1384
spec 10777 10128 10778
spec 10773 10133 10779
refl 10767
law 10781
subst 10770 10766 10616 10780 10782
spec 10500 10761 10501
subst 10765 10767 10617 10783 10784
* 1032 10192
+ 10505 10786
* 5 10542
* 2565 10542
+ 10788 10789
= 10790 1
+ 10495 10786
+ 10497 10789
= 10793 10498
= 10789 1
* 1032 5
* 1032 10129
+ 10796 10797
* 2565 17
* 2565 10152
+ 10799 10800
= 10801 1
+ 10128 10797
+ 10151 10800
= 10804 10175
= 10800 1
* 112 10129
* 1 10807
* 127 10152
* 5 10809
= 10810 59
= 10809 1
* 406 112
* 3721 127
= 10814 4050
refl 10813
law 10816
subst 10815 406 10129 10514 10817
= 1 10814
* 3721 1
* 127 311
= 10820 10821
spec 4065 17 4066
spec 10822 112 10823
subst 10819 10813 10807 10824 10817
subst 10812 10813 10366 10818 10825
subst 10812 10366 10132 10377 10826
refl 10808
law 10828
subst 10811 10807 10132 10827 10829
spec 4045 10129 4047
subst 10806 10808 10133 10830 10831
refl 10803
law 10833
subst 10805 10797 10133 10832 10834
+ 1 10800
= 10801 10836
= 10799 1
* 1 148
* 5 146
= 10840 59
refl 10839
law 10842
subst 10841 148 5345 5358 10843
spec 4045 5 4047
subst 10838 10839 10128 10844 10845
refl 10798
law 10847
subst 10837 10796 10128 10846 10848
subst 10802 10803 10761 10835 10849
* 2565 25
+ 10799 4043
= 10851 10852
* 2542 8
* 2542 5
* 2542 1
+ 10855 10856
= 10854 10857
all 10858
spec 74 1032 1384
spec 10859 5 10860
spec 10853 10129 10861
subst 10795 10798 10761 10850 10862
refl 10792
law 10864
subst 10794 10786 10761 10863 10865
+ 1 10789
= 10790 10867
refl 10787
law 10869
subst 10868 10505 10495 10510 10870
subst 10791 10792 10762 10866 10871
* 10612 1
+ 59 4043
= 10873 10874
spec 79 1032 9602
spec 10875 10192 10876
subst 10760 10787 10762 10872 10877
subst 10760 10762 10617 10785 10878
refl 10757
law 10880
subst 10759 10751 10617 10879 10881
+ 1 10754
= 10755 10883
= 10753 1
* 51 10129
+ 218 10886
* 51 10152
+ 2569 10888
= 10889 1
+ 5 10886
+ 17 10888
= 10892 25
spec 56 10129 1384
refl 10891
law 10895
subst 10893 10886 10129 10894 10896
+ 1 10888
= 10889 10898
refl 10887
law 10900
subst 10899 218 5 2627 10901
subst 10890 10891 10192 10897 10902
* 51 25
+ 2569 55
= 10904 10905
* 51 8
+ 218 55
= 10907 10908
all 10909
spec 74 51 1384
spec 10910 5 10911
spec 10906 10129 10912
subst 10885 10887 10192 10903 10913
refl 10752
law 10915
subst 10884 10750 10192 10914 10916
subst 10756 10757 10618 10882 10917
* 10613 1
+ 55 10873
= 10919 10920
spec 5519 10609 5520
spec 10921 10192 10922
subst 10615 10752 10618 10918 10923
subst 10615 10618 10540 10749 10924
* 10610 502
* 10613 10124
= 10927 10919
refl 10926
law 10929
subst 10928 502 10192 10518 10930
* 1 10124
= 10125 10932
= 723 1
+ 10609 51
+ 10612 51
= 10936 1
+ 51 1032
+ 1 10938
+ 5 289
+ 51 8
= 10940 10941
spec 34 1 1384
spec 33 51 10943
spec 10942 1032 10944
+ 1032 51
+ 1 10946
+ 2565 51
+ 5 10948
= 10949 8
+ 2565 1
+ 1 2565
= 10951 10952
spec 15 1032 1384
spec 10953 51 10954
refl 10947
law 10956
subst 10950 10946 10938 10955 10957
+ 10612 1
+ 5 10951
= 10959 10960
spec 22 1032 9472
spec 10961 51 10962
subst 10937 10947 10939 10958 10963
subst 10937 10939 10610 10945 10964
s 10609
= 1 10936
+ 10609 0
s 10968
+ 10612 0
s 10970
= 10971 193
add0 10609
law 10973
refl 10969
law 10975
subst 10972 10968 10609 10974 10976
addS 10609 0
law 10978
subst 10937 10969 10966 10977 10979
refl 10935
law 10981
subst 10967 10935 10966 10980 10982
= 723 193
= 625 1
* 4118 1
* 4172 5
= 10987 1
+ 55 311
+ 218 2674
= 10990 1
+ 1 311
+ 5 2674
= 10993 8
refl 10992
law 10995
subst 10994 311 1032 4053 10996
+ 1 2674
= 10990 10998
refl 10989
law 11000
subst 10999 55 1 10059 11001
subst 10991 10992 10609 10997 11002
spec 5515 1 5521
subst 10988 10989 10609 11003 11004
= 625 64
refl 361
law 11007
subst 11006 356 4118 5546 11008
subst 10985 10986 10609 11005 11009
refl 501
law 11011
subst 10984 361 10609 11010 11012
subst 10934 10966 10935 10983 11013
subst 10934 10935 10610 10965 11014
refl 503
law 11016
subst 10933 501 10610 11015 11017
subst 10608 10926 10611 10931 11018
subst 10608 10611 10540 10925 11019
refl 504
law 11021
subst 10607 503 10540 11020 11022
subst 10127 10541 10139 10606 11023
subst 10127 10139 508 10536 11024
gen 11025
gen 11026
gen 11027
gen 11028
mp 513 10123 11029
intro 11030
imp 480 8879
all 11032
imp 11033 89
all 11034
imp 11035 89
imp 204 11036
all 11037
spec 11037 1 1384
spec 92 1 1384
mp 92 11039 11040
intro 11041
imp 360 8879
all 11043
imp 11044 89
all 11045
imp 11046 89
imp 436 11047
imp 11037 11048
all 11049
= 7 0
imp 11051 89
all 11052
imp 11053 89
imp 11054 491
all 11055
imp 11056 89
all 11057
imp 11058 89
imp 97 11059
ind 11037
* 6 112
s 11062
* 11063 1
* 238 0
s 11065
= 11064 11066
imp 11067 89
all 11068
imp 11069 89
imp 11054 11070
all 11071
spec 11057 0 1384
spec 181 1 1384
imp 97 186
imp 236 11075
= 722 17
imp 11077 89
all 11078
imp 11079 89
imp 108 1414
imp 11080 11081
all 11082
spec 125 193 1384
spec 11083 0 11084
spec 11076 1 11085
mp 11054 11086 1384
mp 97 11087 4724
mp 180 11074 11088
intro 11089
dne 11090
intro 11091
gen 11092
mp 11072 11073 11093
intro 11094
intro 11095
mp 11060 11061 11096
spec 8084 5 8085
mp 102 11098 8087
mp 436 11099 1384
mp 204 1384 11100
= 7 618
imp 11102 89
all 11103
imp 11104 89
* 7565 17
s 11106
= 8889 11107
imp 11108 89
all 11109
imp 11110 89
imp 11105 11111
all 11112
imp 11113 89
all 11114
imp 11115 89
* 441 5
= 11117 9101
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
= 113 112
imp 11124 89
all 11125
imp 11126 89
* 571 5
= 11128 9112
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 1856 11135
imp 9040 11136
imp 7563 11137
imp 1223 11138
imp 7127 7609
imp 302 11140
all 11141
* 742 5
s 9137
= 11143 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 436 11151
imp 7690 11152
imp 11142 11153
imp 2798 11154
all 11155
= 59 747
imp 11157 89
all 11158
imp 11159 89
imp 421 11160
imp 302 11161
all 11162
* 775 5
* 6833 1
s 11165
= 11164 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 436 11173
imp 432 11174
imp 11163 11175
imp 2837 11176
all 11177
all 11178
spec 457 112 1384
spec 11179 17 11180
spec 11156 17 11181
spec 11139 5 11182
mp 417 11183 1384
mp 428 11184 1384
spec 92 17 1384
mp 11127 11185 11186
mp 797 11187 1384
= 7 620
imp 11189 89
all 11190
imp 11191 89
* 9242 17
s 11193
= 9270 11194
imp 11195 89
all 11196
imp 11197 89
imp 11192 11198
all 11199
imp 11200 89
all 11201
imp 11202 89
= 7 846
imp 11204 89
all 11205
imp 11206 89
* 7834 1
* 7865 17
s 11209
= 11208 11210
imp 11211 89
all 11212
imp 11213 89
imp 11207 11214
all 11215
imp 11216 89
all 11217
imp 11218 89
* 127 11194
+ 11220 17
* 9242 11221
s 11222
= 9270 11223
imp 11224 89
all 11225
imp 11226 89
imp 11192 11227
all 11228
* 17 9101
+ 11230 1
spec 11217 11231 1384
* 775 1
= 11233 5
imp 11234 89
all 11235
imp 11236 89
s 9347
* 8938 11238
* 112 11238
+ 11240 5
* 7565 11241
s 11242
= 1 11223
* 9242 1
s 11245
* 127 11246
+ 11247 1
* 9242 11248
s 11249
* 9244 11246
= 11250 11251
* 7865 1
s 11253
* 5 11254
+ 11255 1
* 7865 11256
s 11257
* 7865 5
s 11259
* 11260 11254
= 11258 11261
all 11262
spec 468 7565 1384
spec 11263 112 11264
spec 11252 5 11265
refl 11243
law 11267
subst 11244 11243 11239 11266 11268
= 1 127
imp 11270 89
* 9244 11194
= 9270 11272
imp 11273 89
all 11274
imp 11275 89
* 7865 252
s 11277
= 11233 11278
imp 11279 89
all 11280
imp 11281 89
* 11278 5
= 11233 11283
imp 11284 89
all 11285
imp 11286 89
imp 11282 11287
= 9194 17
imp 11289 89
all 11290
imp 11291 89
= 9194 69
imp 11293 89
all 11294
imp 11295 89
imp 11292 11296
all 11297
* 193 569
s 11299
spec 322 11300 1384
spec 11298 8938 11301
spec 11288 11238 11302
= 7 252
imp 11304 89
all 11305
imp 11306 89
= 11208 11278
imp 11308 89
all 11309
imp 11310 89
imp 1485 11311
spec 11312 1 1384
spec 209 127 8828
spec 325 1 1384
spec 324 127 11315
mp 11192 11316 1384
mp 6976 11314 11317
mp 11271 11318 1384
mp 11307 11313 11319
mp 9274 11303 11320
mp 11276 1384 11321
intro 11322
* 7865 112
s 11324
* 11278 11325
= 11208 11326
imp 11327 89
all 11328
imp 11329 89
subst 2236 1 127 1384 2256
* 846 747
s 11332
* 11333 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
* 11238 8938
= 1 11272
* 9244 1
* 1 9244
= 11341 11342
spec 66 8938 1384
spec 11343 11238 11344
refl 11239
law 11346
subst 11340 11239 11339 11345 11347
* 6803 1
= 11349 11194
imp 11350 89
all 11351
imp 11352 89
= 11334 11325
imp 11354 89
all 11355
imp 11356 89
* 11325 5
= 11334 11358
imp 11359 89
all 11360
imp 11361 89
imp 11357 11362
* 1512 780
s 11364
* 11365 1
= 11366 17
imp 11367 89
all 11368
imp 11369 89
= 11366 69
imp 11371 89
all 11372
imp 11373 89
imp 11370 11374
all 11375
spec 322 6774 1384
spec 11376 11238 11377
spec 11363 8938 11378
* 6774 17
= 11380 11238
spec 11351 17 1384
mp 11381 11382 1384
intro 11383
mp 11353 11379 11384
subst 11338 11339 11239 11348 11385
subst 11330 127 1 11331 11386
mp 11276 1384 11387
intro 11388
mp 11271 11323 11389
intro 11390
dne 11391
subst 11237 11239 11243 11269 11392
intro 11393
gen 11394
mp 11229 11232 11395
intro 11396
mp 11219 1384 11397
intro 11398
gen 11399
mp 11120 1384 11400
intro 11401
dne 11402
mp 11203 1384 11403
intro 11404
gen 11405
mp 11123 11188 11406
intro 11407
dne 11408
mp 11116 1384 11409
intro 11410
gen 11411
mp 11035 11101 11412
intro 11413
dne 11414
intro 11415
intro 11416
gen 11417
mp 11050 11097 11418
mp 11038 11042 11419
intro 11420
intro 11421
gen 11422
gen 11423
mp 500 11031 11424
intro 11425
* 17 5311
+ 11427 5
* 112 11428
s 11429
= 11430 1
* 17 17
* 5 11432
* 1 11433
+ 1308 2053
+ 11434 11435
+ 51 11436
s 406
* 11438 5311
= 1 11439
= 11439 1
+ 51 2053
+ 51 1308
* 11442 11443
+ 51 10129
* 11445 5346
= 11446 1
+ 11434 2053
+ 11443 11448
* 5 10132
+ 11450 10129
+ 5346 11451
= 11452 1
+ 1308 11448
+ 51 11454
+ 5345 11451
+ 51 11456
= 11457 289
+ 11450 1
+ 5345 11459
+ 5345 1
+ 11450 11461
= 11460 11462
+ 5350 8
+ 5 5351
= 11464 11465
all 11466
spec 34 1308 1384
spec 11467 11434 11468
spec 11463 2053 11469
refl 11455
law 11471
subst 11458 11454 11436 11470 11472
+ 5346 1
+ 51 11461
= 11474 11475
+ 2600 1
= 11477 10941
all 11478
spec 23 51 1384
spec 11479 1308 11480
spec 11476 11448 11481
subst 11453 11455 11437 11473 11482
* 51 11443
* 2053 11443
+ 11484 11485
* 51 5346
* 10129 5346
+ 11487 11488
= 11489 1
+ 11443 11485
+ 5346 11488
= 11492 11474
= 11488 1
+ 2053 11434
+ 10129 1
+ 1 10129
= 11496 11497
spec 15 2053 1384
spec 11498 11434 11499
* 2053 1308
+ 10435 11501
* 10129 51
* 10129 5345
+ 11503 11504
= 11505 1
+ 2053 11501
+ 10129 11504
= 11508 11496
= 11504 1
* 1 11432
* 5 11511
* 5 10131
* 17 11513
= 11514 1
* 64 11432
spec 10444 11432 10445
* 59 11432
* 69 10131
* 1 10131
= 11519 11520
= 70 1308
spec 66 5 1384
spec 11522 1 11523
refl 11518
law 11525
subst 11521 59 64 11524 11526
= 1 11519
* 148 1
* 112 59
= 11529 11530
all 11531
spec 86 5 1384
spec 11532 1 11533
spec 84 11432 11534
subst 11528 11518 11512 11535 11526
subst 11515 11518 11516 11527 11536
subst 11515 11516 11434 11517 11537
* 17 1308
* 5 11539
* 112 5345
* 17 11541
= 11542 70
= 11541 1
* 1308 17
* 5345 1
* 5 311
= 11546 11547
spec 85 17 4046
spec 11548 17 11549
* 70 17
* 148 112
= 11552 1032
= 311 1032
spec 66 17 1384
spec 11554 1 11555
refl 11551
law 11557
subst 11553 70 1308 11556 11558
= 1 11552
spec 10374 1 10375
spec 11531 17 11561
subst 11560 11551 11539 11562 11558
subst 11544 11551 11545 11559 11563
subst 11544 11545 11511 11550 11564
refl 11540
law 11566
subst 11543 11539 11511 11565 11567
* 17 311
= 10462 11569
spec 11532 17 11533
spec 11570 1308 11571
subst 11510 11540 11512 11568 11572
subst 11510 11512 11434 11538 11573
refl 11507
law 11575
subst 11509 11501 11434 11574 11576
+ 1 11504
= 11505 11578
spec 53 2053 1384
refl 11502
law 11581
subst 11579 10435 2053 11580 11582
subst 11506 11507 11495 11577 11583
* 10129 289
+ 11503 10462
= 11585 11586
* 10152 8
* 10152 5
+ 11589 10371
= 11588 11590
all 11591
spec 74 2053 1384
spec 11592 51 11593
spec 11587 1308 11594
subst 11494 11502 11495 11584 11595
subst 11494 11495 11448 11500 11596
refl 11491
law 11598
subst 11493 11485 11448 11597 11599
+ 1 11488
= 11489 11601
= 11487 1
* 51 51
* 51 1308
+ 11604 11605
* 51 5345
+ 11604 11607
= 11608 1
+ 51 11605
+ 51 11607
= 11611 289
spec 56 1308 1384
refl 11610
law 11614
subst 11612 11605 1308 11613 11615
+ 1 11607
= 11608 11617
spec 56 51 1384
refl 11606
law 11620
subst 11618 11604 51 11619 11621
subst 11609 11610 11443 11616 11622
* 51 289
+ 11604 55
= 11624 11625
spec 10910 51 10911
spec 11626 1308 11627
subst 11603 11606 11443 11623 11628
refl 11486
law 11630
subst 11602 11484 11443 11629 11631
subst 11490 11491 11449 11600 11632
* 11445 1
+ 55 10462
= 11634 11635
spec 5519 2053 5520
spec 11636 11443 11637
subst 11447 11486 11449 11633 11638
subst 11447 11449 11437 11483 11639
* 11442 459
* 11445 5311
= 11642 11634
= 5311 1
+ 1308 51
+ 1 5345
= 11461 11646
spec 15 1308 1384
spec 11647 51 11648
s 1308
= 1 5349
= 5349 1
+ 1308 0
s 11653
= 5369 193
add0 1308
law 11656
refl 11654
law 11658
subst 11655 11653 1308 11657 11659
addS 1308 0
law 11661
subst 11652 11654 11650 11660 11662
refl 11645
law 11664
subst 11651 11645 11650 11663 11665
= 5311 193
refl 459
law 11668
subst 11667 70 1308 11556 11669
subst 11644 11650 11645 11666 11670
subst 11644 11645 11443 11649 11671
refl 11641
law 11673
subst 11643 459 11443 11672 11674
* 1 5311
= 11439 11676
= 11438 1
+ 2053 51
spec 11498 51 11499
s 2053
+ 10129 51
= 1 11682
= 11682 1
+ 2053 0
s 11685
+ 10129 0
s 11687
= 11688 193
add0 2053
law 11690
refl 11686
law 11692
subst 11689 11685 2053 11691 11693
addS 2053 0
law 11695
subst 11684 11686 11681 11694 11696
refl 11679
law 11698
subst 11683 11679 11681 11697 11699
= 11438 193
spec 11554 5 11555
refl 464
law 11703
subst 11701 69 2053 11702 11704
subst 11678 11681 11679 11700 11705
subst 11678 11679 11442 11680 11706
refl 465
law 11708
subst 11677 464 11442 11707 11709
subst 11441 11641 11444 11675 11710
subst 11441 11444 11437 11640 11711
subst 11440 465 11437 11712 11709
+ 11436 51
+ 5345 10129
+ 11450 11715
+ 11716 51
= 11717 1
+ 51 11435
+ 11434 11719
+ 11450 289
+ 51 11459
= 11721 11722
* 17 10155
+ 11724 8
+ 11724 1
+ 5 11726
= 11725 11727
all 11728
spec 34 11434 1384
spec 11729 51 11730
spec 11723 11435 11731
+ 11435 51
+ 11434 11733
+ 11715 51
+ 11450 11735
= 11736 11459
= 11735 1
+ 1308 11442
+ 5345 289
= 11740 11475
spec 11467 51 11468
spec 11741 2053 11742
+ 1308 11679
+ 5345 11682
= 11745 11461
refl 11744
law 11747
subst 11746 11679 11442 11680 11748
+ 11715 1
+ 5345 11496
= 11750 11751
+ 5350 5
+ 11753 1
= 11754 11464
all 11755
spec 23 1308 1384
spec 11756 2053 11757
spec 11752 51 11758
subst 11738 11744 11739 11749 11759
subst 11738 11739 11719 11743 11760
refl 11734
law 11762
subst 11737 11733 11719 11761 11763
+ 11716 1
+ 11450 11750
= 11765 11766
+ 11724 5
+ 11768 1
= 11769 11725
all 11770
spec 23 11434 1384
spec 11771 11435 11772
spec 11767 51 11773
subst 11718 11734 11720 11764 11774
subst 11718 11720 11437 11732 11775
s 11436
= 1 11717
+ 11436 0
s 11779
+ 11716 0
s 11781
= 11782 193
add0 11436
law 11784
refl 11780
law 11786
subst 11783 11779 11436 11785 11787
addS 11436 0
law 11789
subst 11718 11780 11777 11788 11790
refl 11714
law 11792
subst 11778 11714 11777 11791 11793
= 11430 193
= 11429 1
* 1 2053
+ 11797 5
+ 1 11798
* 17 11799
* 5 10129
+ 11801 17
+ 5 11802
* 112 11803
= 11804 1
* 17 11798
+ 70 11806
* 112 11802
+ 148 11808
= 11809 1
+ 1308 11806
+ 5345 11808
= 11812 11461
= 11808 1
* 17 11797
+ 11815 69
* 112 11801
+ 11817 406
= 11818 1
+ 11434 69
+ 11450 406
= 11821 11459
refl 11820
law 11823
subst 11822 69 2053 11702 11824
+ 1 406
= 11818 11826
= 11817 1
* 17 2053
* 1 11829
* 5 10807
= 11831 59
= 10807 1
* 2053 17
spec 11570 17 11571
* 69 17
= 10813 1032
refl 11836
law 11838
subst 11837 69 2053 11702 11839
= 1 10813
* 406 1
* 112 70
= 11842 11843
spec 10374 5 10375
spec 11844 17 11845
subst 11841 11836 11829 11846 11839
subst 11833 11836 11834 11840 11847
subst 11833 11834 11433 11835 11848
refl 11830
law 11850
subst 11832 11829 11433 11849 11851
* 1308 2053
spec 11548 2053 11549
* 70 2053
* 148 10129
= 11856 10130
refl 11855
law 11858
subst 11857 70 1308 11556 11859
= 1 11856
spec 11531 2053 11561
subst 11861 11855 11815 11862 11859
subst 11828 11855 11853 11860 11863
subst 11828 11853 11830 11854 11864
subst 11828 11830 11434 11852 11865
refl 11816
law 11867
subst 11827 11815 11434 11866 11868
subst 11819 11820 11448 11825 11869
+ 11801 1
* 112 11871
+ 11817 311
= 11872 11873
spec 10344 11797 10345
spec 11874 5 11875
subst 11814 11816 11448 11870 11876
refl 11811
law 11878
subst 11813 11806 11448 11877 11879
+ 1 11808
= 11809 11881
refl 11807
law 11883
subst 11882 70 1308 11556 11884
subst 11810 11811 11454 11880 11885
spec 10344 1 10345
spec 9539 11798 11887
subst 11805 11807 11454 11886 11888
subst 11805 11454 11436 11470 11889
= 11429 311
= 11428 1
+ 11798 1
+ 11802 5
= 11894 1
+ 11797 13
+ 11801 8
+ 5 11871
= 11897 11898
* 17 10152
+ 11900 8
+ 11900 1
+ 5 11902
= 11901 11903
all 11904
spec 34 11797 1384
spec 11905 1 11906
spec 11899 5 11907
+ 11797 8
+ 11801 18
= 11910 11871
refl 11909
law 11912
subst 11911 8 13 9721 11913
+ 11802 1
+ 11801 25
= 11915 11916
+ 11900 5
+ 11918 1
= 11919 11901
all 11920
spec 23 11797 1384
spec 11921 5 11922
spec 11917 1 11923
subst 11895 11909 11896 11914 11924
subst 11895 11896 11799 11908 11925
= 11428 13
= 11427 1
* 5 11443
* 17 5346
= 11930 1
+ 5 11797
spec 2604 11797 2605
* 5 1308
+ 9523 11934
* 17 5345
+ 9526 11936
= 11937 1
+ 5 11934
+ 17 11936
= 11940 25
= 11936 1
* 64 17
spec 10444 17 10445
* 59 17
* 69 112
= 11946 1032
refl 11945
law 11948
subst 11947 59 64 11524 11949
= 1 11946
spec 84 17 11534
subst 11951 11945 11934 11952 11949
subst 11942 11945 11943 11950 11953
subst 11942 11943 11797 11944 11954
refl 11939
law 11956
subst 11941 11934 11797 11955 11957
+ 1 11936
= 11937 11959
refl 11935
law 11961
subst 11960 9523 5 3814 11962
subst 11938 11939 11932 11958 11963
spec 9555 1308 9556
subst 11931 11935 11932 11964 11965
subst 11931 11932 11798 11933 11966
= 11427 70
refl 460
law 11969
subst 11968 459 11443 11672 11970
subst 11928 11929 11798 11967 11971
refl 461
law 11973
subst 11927 460 11798 11972 11974
subst 11892 11893 11799 11926 11975
refl 462
law 11977
subst 11891 461 11799 11976 11978
subst 11796 11800 11436 11890 11979
refl 463
law 11981
subst 11795 462 11436 11980 11982
subst 11431 11777 11714 11794 11983
subst 11431 11714 11437 11776 11984
subst 11431 11437 465 11713 11985
gen 11986
gen 11987
gen 11988
mp 469 11426 11989
intro 11990
* 6150 5
* 6774 1
s 11993
= 11992 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 58 252
imp 12002 89
all 12003
spec 7562 193 1384
spec 293 1 1384
mp 293 12005 12006
= 113 127
imp 12008 89
all 12009
imp 12010 89
imp 692 186
imp 7418 12012
spec 11083 17 11084
spec 12013 112 12014
+ 193 5
= 12016 17
spec 478 5 1384
+ 6 17
= 12019 1
+ 51 13
+ 168 5
= 1 12022
= 12022 1
+ 4116 5
= 12025 1
+ 51 18
= 12027 289
refl 10941
law 12029
subst 12028 8 13 9721 12030
+ 4116 1
+ 51 25
= 12032 12033
spec 11479 5 11480
spec 12034 1 12035
subst 12026 10941 12021 12031 12036
= 12022 13
refl 7
law 12039
subst 12038 6 2600 2634 12040
subst 12024 11477 12021 12037 12041
subst 12023 7 12021 12042 12040
+ 289 5
spec 11479 1 11480
spec 11478 5 12045
= 12019 42
= 6 1
spec 15 1 1384
spec 14 51 12049
= 1 2603
= 2603 1
+ 1 0
s 12053
= 2611 193
add0 1
law 12056
refl 12054
law 12058
subst 12055 12053 1 12057 12059
addS 1 0
law 12061
subst 12052 12054 193 12060 12062
refl 5356
law 12064
subst 12051 5356 193 12063 12065
subst 12048 5356 289 12050 12066
refl 12016
law 12068
subst 12047 193 289 12067 12069
subst 12020 12044 12021 12046 12070
subst 12020 12021 7 12043 12071
subst 12020 7 17 1384 12072
mp 12017 12018 12073
intro 12074
mp 480 12015 12075
mp 12011 12076 1384
mp 1856 12007 12077
* 7712 5
s 11349
= 12079 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
* 6150 1
* 6149 6149
* 6149 12089
s 12090
= 12088 12091
imp 12092 89
all 12093
= 289 6149
imp 12095 89
all 12096
imp 12097 89
spec 404 437 1384
= 289 625
imp 12100 89
all 12101
imp 12102 89
imp 302 12103
imp 9048 12104
spec 309 168 1384
spec 12105 252 12106
mp 9044 12107 9079
mp 2798 12108 1384
mp 12098 12099 12109
* 620 747
s 12111
* 12112 5
s 11334
= 12113 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
* 618 7711
* 5274 12122
+ 12123 5
* 7712 12124
= 12125 12080
imp 12126 89
all 12127
imp 12128 89
* 356 6149
* 3339 12130
+ 12131 1
spec 12119 12132 1384
* 6150 12132
* 6774 12131
s 12135
= 12134 12136
spec 12127 12131 1384
= 12125 1
* 6150 12131
+ 12140 12088
* 7712 12123
+ 12142 12079
= 12143 1
+ 12140 12091
* 7711 7711
* 7711 12146
s 12147
+ 12142 12148
= 12149 1
* 570 12131
s 12151
+ 12140 12152
* 6712 12123
s 12154
+ 12142 12155
= 12156 1
+ 6150 570
* 12158 12131
s 12159
+ 7712 6712
* 12161 12123
s 12162
* 1 12123
s 12164
= 12163 12165
= 1 6803
= 6803 1
+ 356 168
* 12169 569
s 12170
+ 618 356
* 12172 576
s 12173
= 12174 1
+ 6149 570
s 12176
= 1 12161
+ 7712 1
+ 7711 1
s 12180
= 12179 12181
spec 11 6149 1384
spec 12182 570 12183
refl 12158
law 12185
subst 12178 12158 12177 12184 12186
= 12174 193
* 12172 1
+ 628 361
= 12189 12190
+ 620 5
* 12192 1
+ 8312 59
= 12193 12194
all 12195
spec 80 356 1384
spec 12196 168 12197
spec 12191 569 12198
refl 12171
law 12200
subst 12188 12170 12176 12199 12201
subst 12175 12177 12158 12187 12202
s 3939
= 6803 12204
+ 356 17
s 12206
= 1 12172
addS 356 17
law 12209
refl 12169
law 12211
subst 12208 12169 12207 12210 12212
= 620 193
+ 618 112
= 1 12215
refl 12206
law 12217
subst 12216 12206 127 1384 12218
refl 618
law 12220
subst 12214 127 12206 12219 12221
subst 9692 12207 12169 12213 12222
refl 6774
law 12224
subst 12205 618 12169 12223 12225
subst 12168 12171 12158 12203 12226
subst 12167 6774 12158 12227 12225
refl 12160
law 12229
subst 12166 12158 6774 12228 12230
+ 12140 12151
s 12232
+ 12142 12154
s 12234
= 12235 193
= 1 12162
* 12161 1
* 7712 1
* 6712 1
+ 12239 12240
= 12238 12241
+ 12112 5
* 12243 1
* 12112 1
+ 12245 59
= 12244 12246
all 12247
spec 80 6150 1384
spec 12248 570 12249
spec 12242 12131 12250
refl 12159
law 12252
subst 12237 12159 12232 12251 12253
refl 12233
law 12255
subst 12236 12232 12159 12254 12256
addS 12140 12151
law 12258
subst 12157 12233 12160 12257 12259
subst 12157 12160 12136 12231 12260
+ 12142 193
= 12149 12262
= 1 12154
= 12154 1
* 168 3339
* 569 12130
* 12266 12267
* 576 12122
* 1 12269
= 12270 12147
* 356 5274
= 1 12272
= 12272 1
* 168 5
* 356 12275
* 356 17
* 618 12277
= 12278 628
refl 12276
law 12280
subst 12279 12275 569 1384 12281
+ 11801 5345
+ 2053 12283
+ 5 12284
= 1 12278
= 12278 1
+ 5 2053
* 4118 12288
* 4172 10134
= 12290 1
+ 12288 12283
+ 10134 1
+ 17 11496
= 12293 12294
spec 9429 2053 9430
spec 12295 12283 12296
* 51 12288
* 112 12288
+ 12298 12299
* 51 10134
* 127 10134
+ 12301 12302
= 12303 1
+ 12288 12299
+ 10134 12302
= 12306 12293
= 12302 1
+ 5345 11801
spec 5353 11801 5354
* 112 2053
+ 148 12311
* 127 10129
+ 146 12313
= 12314 1
+ 5345 12311
+ 5350 12313
= 12317 5351
= 12313 1
* 5 406
* 17 3721
= 12321 70
refl 12320
law 12323
subst 12322 406 10129 10514 12324
* 5345 17
* 5350 1
* 17 1360
= 12327 12328
spec 11532 112 11533
spec 12329 17 12330
* 148 17
* 146 112
= 12333 1032
refl 12332
law 12335
subst 12334 148 5345 5358 12336
= 1 12333
* 146 1
* 127 70
= 12339 12340
spec 4065 5 4066
spec 12341 17 12342
subst 12338 12332 12311 12343 12336
subst 12319 12332 12326 12337 12344
subst 12319 12326 12320 12331 12345
subst 12319 12320 11801 12325 12346
refl 12316
law 12348
subst 12318 12311 11801 12347 12349
+ 1 12313
= 12314 12351
refl 12312
law 12353
subst 12352 148 5345 5358 12354
subst 12315 12316 12309 12350 12355
* 127 25
+ 146 1360
= 12357 12358
* 252 8
+ 4061 1317
= 12360 12361
all 12362
spec 74 112 1384
spec 12363 5 12364
spec 12359 2053 12365
subst 12308 12312 12309 12356 12366
subst 12308 12309 12283 12310 12367
refl 12305
law 12369
subst 12307 12299 12283 12368 12370
+ 1 12302
= 12303 12372
= 12301 1
* 51 2053
+ 218 12375
+ 2569 10886
= 12377 1
+ 5 12375
+ 17 10886
= 12380 25
spec 56 2053 1384
refl 12379
law 12383
subst 12381 12375 2053 12382 12384
+ 1 10886
= 12377 12386
refl 12376
law 12388
subst 12387 218 5 2627 12389
subst 12378 12379 12288 12385 12390
spec 10906 2053 10912
subst 12374 12376 12288 12391 12392
refl 12300
law 12394
subst 12373 12298 12288 12393 12395
subst 12304 12305 12292 12371 12396
spec 5515 12288 5521
subst 12291 12300 12292 12397 12398
subst 12291 12292 12285 12297 12399
* 4118 12275
* 4172 12277
= 12402 5513
= 12277 1
* 4116 5
* 4118 17
= 12406 1
+ 218 69
+ 2569 406
= 12409 1
+ 5 69
+ 17 406
= 12412 25
refl 12411
law 12414
subst 12413 69 2053 11702 12415
= 12409 11826
refl 12408
law 12418
subst 12417 218 5 2627 12419
subst 12410 12411 12288 12416 12420
= 10986 10989
spec 5519 17 5520
spec 12422 5 12423
subst 12407 12408 12288 12421 12424
= 12277 1308
refl 12275
law 12427
subst 12426 168 4116 4162 12428
subst 12404 12405 12288 12425 12429
refl 12401
law 12431
subst 12403 12275 12288 12430 12432
* 1 12277
= 12278 12434
subst 12435 356 4118 5546 12281
subst 12287 12401 12289 12433 12436
subst 12287 12289 12285 12400 12437
subst 12286 12276 12285 12438 12281
* 4116 5492
+ 17 5350
* 4118 12441
= 12442 1
+ 2053 11801
+ 5492 12444
+ 10129 11900
+ 12441 12446
= 12447 1
+ 5345 12444
+ 5 12449
+ 5350 12446
+ 17 12451
= 12452 25
= 12451 1
+ 2053 12309
+ 5350 11900
+ 10129 12456
= 12457 11496
refl 12455
law 12459
subst 12458 12309 12283 12310 12460
+ 5350 11496
+ 10129 5351
= 12462 12463
+ 854 8
+ 854 1
+ 5 12466
= 12465 12467
all 12468
spec 34 5345 1384
spec 12469 2053 12470
spec 12464 11801 12471
subst 12454 12455 12284 12461 12472
refl 12450
law 12474
subst 12453 12449 12284 12473 12475
+ 12441 1
+ 17 5351
= 12477 12478
spec 9429 5345 9430
spec 12479 12444 12480
subst 12448 12450 12285 12476 12481
* 51 5492
* 17 5492
+ 12483 12484
* 51 12441
* 112 12441
+ 12486 12487
= 12488 1
+ 5492 12484
+ 12441 12487
= 12491 12477
= 12487 1
+ 69 11936
* 112 5350
+ 406 12495
= 12496 1
+ 2053 11936
+ 10129 12495
= 12499 11496
= 12495 1
* 2053 112
spec 11570 112 11571
* 406 127
= 12504 4050
refl 11946
law 12506
subst 12505 69 2053 11702 12507
= 1 12504
spec 11844 112 11845
subst 12509 11946 11936 12510 12507
subst 12501 11946 12502 12508 12511
subst 12501 12502 11801 12503 12512
refl 12498
law 12514
subst 12500 11936 11801 12513 12515
+ 1 12495
= 12496 12517
refl 12494
law 12519
subst 12518 69 2053 11702 12520
subst 12497 12498 12444 12516 12521
* 112 25
+ 406 311
= 12523 12524
spec 10344 5 10345
spec 12525 5345 12526
subst 12493 12494 12444 12522 12527
refl 12490
law 12529
subst 12492 12484 12444 12528 12530
+ 1 12487
= 12488 12532
= 12486 1
+ 218 11607
* 51 5350
+ 2569 12536
= 12537 1
+ 5 11607
+ 17 12536
= 12540 25
spec 56 5345 1384
refl 12539
law 12543
subst 12541 11607 5345 12542 12544
+ 1 12536
= 12537 12546
refl 12535
law 12548
subst 12547 218 5 2627 12549
subst 12538 12539 5492 12545 12550
spec 10906 5345 10912
subst 12534 12535 5492 12551 12552
refl 12485
law 12554
subst 12533 12483 5492 12553 12555
subst 12489 12490 12445 12531 12556
spec 12422 5492 12423
subst 12443 12485 12445 12557 12558
subst 12443 12445 12285 12482 12559
* 4116 3339
* 4118 5274
= 12562 10986
refl 12561
law 12564
subst 12563 3339 5492 5550 12565
* 1 5274
= 12272 12567
refl 12266
law 12569
subst 12568 168 4116 4162 12570
subst 12274 12561 12440 12566 12571
subst 12274 12440 12285 12560 12572
subst 12274 12285 12276 12439 12573
subst 12274 12276 6149 12282 12574
subst 12273 12266 6149 12575 12570
* 7711 1
= 12577 12147
= 1 12269
= 12269 1
* 569 356
* 12581 6149
* 576 618
* 12583 7711
* 1 7711
= 12584 12585
= 1643 3939
spec 66 569 1384
spec 12587 356 12588
refl 12582
law 12590
subst 12586 12581 6149 12589 12591
= 1 12584
* 12583 1
* 576 628
= 12594 12595
* 747 5
* 12597 1
* 747 59
= 12598 12599
all 12600
spec 86 569 1384
spec 12601 356 12602
spec 12596 6149 12603
subst 12593 12582 12267 12604 12591
subst 12580 12582 12089 12592 12605
refl 12267
law 12607
subst 12579 12267 12089 12606 12608
refl 12090
law 12610
subst 12578 12089 12267 12609 12611
subst 12271 6149 12266 12576 12612
* 5274 1
* 6712 12614
* 12272 1643
= 12615 12616
* 6758 59
* 625 1715
= 12618 12619
all 12620
* 4830 59
* 1005 70
= 12622 12623
all 12624
all 12625
spec 412 168 1384
spec 12626 569 12627
spec 12621 3339 12628
spec 12617 12130 12629
subst 12265 12268 12090 12613 12630
refl 12151
law 12632
subst 12264 12151 12090 12631 12633
refl 12145
law 12635
subst 12263 12090 12151 12634 12636
subst 12150 12153 12136 12261 12637
+ 12142 1
= 12143 12639
refl 12141
law 12641
subst 12640 12088 12091 1384 12642
subst 12144 12145 12136 12638 12643
+ 12123 1
* 7712 12645
+ 12142 12239
= 12646 12647
* 12112 8
+ 12113 12245
= 12649 12650
all 12651
spec 74 6150 1384
spec 12652 12131 12653
spec 12648 1 12654
subst 12139 12141 12136 12644 12655
mp 12137 12138 12656
intro 12657
mp 12129 12133 12658
intro 12659
mp 12121 1384 12660
intro 12661
gen 12662
mp 12094 12110 12663
intro 12664
dne 12665
mp 12087 1384 12666
intro 12667
gen 12668
mp 12004 12078 12669
intro 12670
dne 12671
mp 12001 1384 12672
intro 12673
gen 12674
mp 435 1384 12675
intro 12676
dne 12677
intro 12678
intro 12679
intro 12680
intro 12681
gen 12682
gen 12683
gen 12684
gen 12685
mp 458 11991 12686
intro 12687
* 3721 69
= 12689 1
* 112 83
* 112 69
* 127 12692
= 12693 1
* 112 10443
* 146 148
= 1 12696
spec 12341 70 12342
refl 408
law 12699
subst 12697 408 12695 12698 12700
= 12693 1360
= 12692 1
* 17 148
= 1 12704
= 12704 1
= 12704 70
refl 10443
law 12708
subst 12707 70 1308 11556 12709
subst 12706 11934 11797 11955 12710
subst 12705 10443 11797 12711 12709
* 17 64
= 12311 1
* 1 69
= 12320 59
refl 12715
law 12717
subst 12716 69 2053 11702 12718
* 1308 5
spec 11548 5 11549
* 70 5
= 12332 1308
refl 12722
law 12724
subst 12723 70 1308 11556 12725
= 1 12332
spec 11531 5 11561
subst 12727 12722 12713 12728 12725
subst 12714 12722 12720 12726 12729
subst 12714 12720 12715 12721 12730
subst 12714 12715 11797 12719 12731
= 12692 311
refl 83
law 12734
subst 12733 59 64 11524 12735
subst 12703 12713 11797 12732 12736
subst 12703 11797 10443 12712 12737
refl 12691
law 12739
subst 12702 83 10443 12738 12740
subst 12694 12695 408 12701 12741
spec 10822 59 10823
subst 12690 12691 408 12742 12743
gen 12744
gen 12745
gen 12746
gen 12747
mp 413 12688 12748
intro 12749
spec 395 1 1384
mp 302 12751 1384
* 168 1
* 17 11432
s 12754
= 12753 12755
imp 12756 89
all 12757
imp 12758 89
s 59
* 6 12760
= 12761 399
spec 12757 12760 1384
s 64
* 193 12764
* 1 1
* 1 12766
s 12767
= 12765 12768
subst 1857 5 193 1384 1954
* 6 5
s 12771
* 6391 12772
= 12773 1
+ 12766 12767
+ 12766 12775
+ 12766 12776
+ 1 12777
+ 1 12778
+ 1 12779
+ 51 12780
+ 51 12781
* 193 193
* 193 12783
s 12784
* 6 6
* 6 12786
s 12787
= 1 12788
= 12788 1
+ 12781 51
+ 397 398
+ 397 12792
+ 397 12793
+ 5 12794
+ 5 12795
+ 5 12796
+ 51 12797
+ 12798 51
= 12799 1
+ 12780 51
+ 51 12801
+ 12797 51
+ 51 12803
= 12804 289
= 12803 1
+ 51 12779
+ 1 12807
spec 10942 12779 10944
+ 12779 51
+ 1 12810
+ 12796 51
+ 5 12812
= 12813 8
= 12812 1
+ 51 12778
+ 1 12816
spec 10942 12778 10944
+ 12778 51
+ 1 12819
+ 12795 51
+ 5 12821
= 12822 8
= 12821 1
+ 51 12777
+ 1 12825
spec 10942 12777 10944
+ 12777 51
+ 1 12828
+ 12794 51
+ 5 12830
= 12831 8
= 12830 1
+ 51 12776
+ 12766 12834
+ 397 289
+ 397 1
+ 51 12837
= 12836 12838
+ 11432 8
+ 11432 1
+ 5 12841
= 12840 12842
all 12843
spec 34 12766 1384
spec 12844 51 12845
spec 12839 12776 12846
+ 12776 51
+ 12766 12848
+ 12793 51
+ 397 12850
= 12851 12837
= 12850 1
+ 51 12775
+ 12766 12854
spec 12839 12775 12846
+ 12775 51
+ 12766 12857
+ 12792 51
+ 397 12859
= 12860 12837
= 12859 1
+ 51 12767
+ 12766 12863
spec 12839 12767 12846
+ 12767 51
+ 12766 12866
+ 398 51
+ 397 12868
= 12869 12837
+ 398 1
+ 1 398
= 12871 12872
spec 15 12767 1384
spec 12873 51 12874
refl 12867
law 12876
subst 12870 12866 12863 12875 12877
+ 12792 1
+ 397 12871
= 12879 12880
+ 11432 5
+ 12882 1
= 12883 12840
all 12884
spec 23 12766 1384
spec 12885 12767 12886
spec 12881 51 12887
subst 12862 12867 12864 12878 12888
subst 12862 12864 12854 12865 12889
refl 12858
law 12891
subst 12861 12857 12854 12890 12892
+ 12793 1
+ 397 12879
= 12894 12895
spec 12885 12775 12886
spec 12896 51 12897
subst 12853 12858 12855 12893 12898
subst 12853 12855 12834 12856 12899
refl 12849
law 12901
subst 12852 12848 12834 12900 12902
+ 12794 1
+ 397 12894
= 12904 12905
spec 12885 12776 12886
spec 12906 51 12907
subst 12833 12849 12835 12903 12908
subst 12833 12835 12825 12847 12909
refl 12829
law 12911
subst 12832 12828 12825 12910 12912
+ 12795 1
+ 5 12904
= 12914 12915
spec 22 12777 9472
spec 12916 51 12917
subst 12824 12829 12826 12913 12918
subst 12824 12826 12816 12827 12919
refl 12820
law 12921
subst 12823 12819 12816 12920 12922
+ 12796 1
+ 5 12914
= 12924 12925
spec 22 12778 9472
spec 12926 51 12927
subst 12815 12820 12817 12923 12928
subst 12815 12817 12807 12818 12929
refl 12811
law 12931
subst 12814 12810 12807 12930 12932
+ 12797 1
+ 5 12924
= 12934 12935
spec 22 12779 9472
spec 12936 51 12937
subst 12806 12811 12808 12933 12938
subst 12806 12808 12781 12809 12939
refl 12802
law 12941
subst 12805 12801 12781 12940 12942
+ 12798 1
+ 51 12934
= 12944 12945
spec 11479 12780 11480
spec 12946 51 12947
subst 12800 12802 12782 12943 12948
s 12781
= 1 12799
+ 12781 0
s 12952
+ 12798 0
s 12954
= 12955 193
add0 12781
law 12957
refl 12953
law 12959
subst 12956 12952 12781 12958 12960
addS 12781 0
law 12962
subst 12800 12953 12950 12961 12963
refl 12791
law 12965
subst 12951 12791 12950 12964 12966
= 12788 193
= 12787 1
+ 1 12766
+ 1 12970
+ 51 12971
* 289 12972
+ 5 397
+ 5 12974
+ 51 12975
* 2600 12976
= 12977 1
+ 1 12776
+ 12972 12979
+ 5 12793
+ 12976 12981
= 12982 1
+ 12971 12979
+ 51 12984
+ 12975 12981
+ 51 12986
= 12987 289
= 12986 1
+ 12970 12979
+ 1 12990
+ 12974 12981
+ 5 12992
= 12993 8
= 12992 1
+ 12766 12979
+ 1 12996
+ 397 12981
+ 5 12998
= 12999 8
+ 397 8
+ 5 12837
= 13001 13002
spec 12844 1 12845
spec 13003 12776 13004
refl 12997
law 13006
subst 13000 12996 12778 13005 13007
+ 12974 1
= 13009 13002
spec 22 12766 9472
spec 13010 12979 13011
subst 12995 12997 12779 13008 13012
refl 12991
law 13014
subst 12994 12990 12779 13013 13015
+ 12975 1
+ 5 13009
= 13017 13018
spec 22 12970 9472
spec 13019 12979 13020
subst 12989 12991 12780 13016 13021
refl 12985
law 13023
subst 12988 12984 12780 13022 13024
+ 12976 1
+ 51 13017
= 13026 13027
spec 11479 12971 11480
spec 13028 12979 13029
subst 12983 12985 12781 13025 13030
* 51 12972
* 1 12972
+ 13032 13033
* 51 12976
* 5 12976
+ 13035 13036
= 13037 1
+ 12972 13033
+ 12976 13036
= 13040 13026
= 13036 1
* 1 12971
+ 52 13043
* 5 12975
+ 9523 13045
= 13046 1
+ 1 13043
+ 5 13045
= 13049 8
= 13045 1
* 1 12970
+ 12766 13052
* 5 12974
+ 397 13054
= 13055 12837
* 5 8
+ 397 59
= 13057 13058
spec 73 1 9576
spec 13059 12766 13060
refl 13053
law 13062
subst 13056 13052 12775 13061 13063
spec 13059 12970 13060
subst 13051 13053 12776 13064 13065
refl 13048
law 13067
subst 13050 13043 12776 13066 13068
+ 1 13045
= 13046 13070
refl 13044
law 13072
subst 13071 52 1 9584 13073
subst 13047 13048 12979 13069 13074
spec 9591 12971 9592
subst 13042 13044 12979 13075 13076
refl 13039
law 13078
subst 13041 13033 12979 13077 13079
+ 1 13036
= 13037 13081
= 13035 1
* 51 12971
+ 11604 13084
* 51 12975
+ 11604 13086
= 13087 1
+ 51 13084
+ 51 13086
= 13090 289
= 13086 1
* 51 12970
+ 55 13093
* 51 12974
+ 218 13095
= 13096 1
+ 1 13093
+ 5 13095
= 13099 8
= 13095 1
* 51 12766
+ 55 13102
* 51 397
+ 218 13104
= 13105 1
+ 1 13102
+ 5 13104
= 13108 8
spec 56 12766 1384
refl 13107
law 13111
subst 13109 13102 12766 13110 13112
+ 1 13104
= 13105 13114
refl 13103
law 13116
subst 13115 55 1 10059 13117
subst 13106 13107 12970 13113 13118
spec 10910 1 10911
spec 10909 12766 13120
subst 13101 13103 12970 13119 13121
refl 13098
law 13123
subst 13100 13093 12970 13122 13124
+ 1 13095
= 13096 13126
refl 13094
law 13128
subst 13127 55 1 10059 13129
subst 13097 13098 12971 13125 13130
spec 10909 12970 13120
subst 13092 13094 12971 13131 13132
refl 13089
law 13134
subst 13091 13084 12971 13133 13135
+ 1 13086
= 13087 13137
refl 13085
law 13139
subst 13138 11604 51 11619 13140
subst 13088 13089 12972 13136 13141
spec 11626 12971 11627
subst 13083 13085 12972 13142 13143
refl 13034
law 13145
subst 13082 13032 12972 13144 13146
subst 13038 13039 12980 13080 13147
spec 5519 1 5520
spec 5518 12972 13149
subst 12978 13034 12980 13148 13150
subst 12978 12980 12781 13031 13151
* 289 12783
* 2600 12786
= 13154 5516
= 12786 1
* 289 289
* 2600 2600
= 13158 1
+ 289 12970
spec 11478 12970 12045
* 1 289
+ 11624 13162
* 51 2600
* 5 2600
+ 13164 13165
= 13166 1
+ 289 13162
+ 2600 13165
= 13169 11477
= 13165 1
+ 52 12766
+ 9523 397
+ 1 397
= 13173 13174
refl 13172
law 13176
subst 13175 52 1 9584 13177
spec 9591 1 9592
subst 13171 13172 12970 13178 13179
refl 13168
law 13181
subst 13170 13162 12970 13180 13182
+ 1 13165
= 13166 13184
= 13164 1
+ 11604 218
= 13187 1
+ 51 55
+ 51 218
= 13190 289
refl 13189
law 13192
subst 13191 55 1 10059 13193
+ 1 218
= 13187 13195
refl 11625
law 13197
subst 13196 11604 51 11619 13198
subst 13188 13189 289 13194 13199
spec 11626 1 11627
subst 13186 11625 289 13200 13201
refl 13163
law 13203
subst 13185 11624 289 13202 13204
subst 13167 13168 13160 13183 13205
spec 5518 289 13149
subst 13159 13163 13160 13206 13207
subst 13159 13160 12972 13161 13208
* 289 193
* 2600 6
= 13211 5516
refl 13210
law 13213
subst 13212 193 289 12067 13214
* 1 6
= 12786 13216
refl 12783
law 13218
subst 13217 193 289 12067 13219
subst 13156 13210 13157 13215 13220
subst 13156 13157 12972 13209 13221
refl 13153
law 13223
subst 13155 12783 12972 13222 13224
* 1 12786
= 12787 13226
refl 12784
law 13228
subst 13227 193 289 12067 13229
subst 12969 13153 12973 13225 13230
subst 12969 12973 12781 13152 13231
refl 12785
law 13233
subst 12968 12784 12781 13232 13234
subst 12790 12950 12791 12967 13235
subst 12790 12791 12782 12949 13236
subst 12789 12785 12782 13237 13234
+ 51 289
+ 51 12970
* 13239 13240
+ 51 2600
+ 51 12974
* 13242 13243
= 13244 1
+ 1 12979
+ 51 13246
+ 13240 13247
+ 5 12981
+ 51 13249
+ 13243 13250
= 13251 1
+ 12970 13247
+ 51 13253
+ 12974 13250
+ 51 13255
= 13256 289
= 13255 1
+ 12766 13247
+ 1 13259
+ 397 13250
+ 5 13261
= 13262 8
= 13261 1
+ 12766 13246
+ 51 13265
+ 397 13249
+ 51 13267
= 13268 289
= 13267 1
spec 13003 12979 13004
subst 13270 12997 12779 13008 13271
refl 13266
law 13273
subst 13269 13265 12779 13272 13274
spec 12839 13246 12846
subst 13264 13266 12807 13275 13276
refl 13260
law 13278
subst 13263 13259 12807 13277 13279
spec 13010 13247 13011
subst 13258 13260 12808 13280 13281
subst 13258 12808 12781 12809 13282
refl 13254
law 13284
subst 13257 13253 12781 13283 13285
+ 13243 1
+ 51 13009
= 13287 13288
spec 11479 12970 11480
spec 13289 13247 13290
subst 13252 13254 12782 13286 13291
* 51 13240
* 289 13240
+ 13293 13294
* 51 13243
* 2600 13243
+ 13296 13297
= 13298 1
+ 13240 13294
+ 13243 13297
= 13301 13287
= 13297 1
+ 1 12775
+ 13240 13304
+ 5 12792
+ 13243 13306
= 13307 1
+ 12970 13304
+ 51 13309
+ 12974 13306
+ 51 13311
= 13312 289
= 13311 1
+ 12766 13304
+ 1 13315
+ 397 13306
+ 5 13317
= 13318 8
spec 13003 12775 13004
refl 13316
law 13321
subst 13319 13315 12979 13320 13322
spec 13010 13304 13011
subst 13314 13316 13246 13323 13324
refl 13310
law 13326
subst 13313 13309 13246 13325 13327
spec 13289 13304 13290
subst 13308 13310 13247 13328 13329
* 1 13240
+ 13293 13331
* 5 13243
+ 13296 13333
= 13334 1
+ 13240 13331
+ 13243 13333
= 13337 13287
= 13333 1
+ 52 13052
+ 9523 13054
= 13341 1
+ 1 13052
+ 5 13054
= 13344 8
refl 13343
law 13346
subst 13345 13052 12775 13061 13347
+ 1 13054
= 13341 13349
refl 13340
law 13351
subst 13350 52 1 9584 13352
subst 13342 13343 13304 13348 13353
spec 9591 12970 9592
subst 13339 13340 13304 13354 13355
refl 13336
law 13357
subst 13338 13331 13304 13356 13358
+ 1 13333
= 13334 13360
= 13296 1
+ 11604 13093
+ 11604 13095
= 13364 1
+ 51 13093
+ 51 13095
= 13367 289
refl 13366
law 13369
subst 13368 13093 12970 13122 13370
= 13364 13126
refl 13363
law 13373
subst 13372 11604 51 11619 13374
subst 13365 13366 13240 13371 13375
spec 11626 12970 11627
subst 13362 13363 13240 13376 13377
refl 13332
law 13379
subst 13361 13293 13240 13378 13380
subst 13335 13336 13305 13359 13381
spec 5518 13240 13149
subst 13303 13332 13305 13382 13383
subst 13303 13305 13247 13330 13384
refl 13300
law 13386
subst 13302 13294 13247 13385 13387
+ 1 13297
= 13298 13389
refl 13295
law 13391
subst 13390 13293 13240 13378 13392
subst 13299 13300 13248 13388 13393
* 13242 1
+ 55 5516
= 13395 13396
spec 5519 289 5520
spec 13397 13240 13398
subst 13245 13295 13248 13394 13399
subst 13245 13248 12782 13292 13400
* 193 1
s 13402
* 13239 13403
* 13242 12772
= 13405 13395
= 12772 1
+ 12970 51
+ 12974 51
= 13409 1
+ 51 12766
+ 1 13411
spec 10942 12766 10944
+ 12766 51
+ 1 13414
+ 397 51
+ 5 13416
= 13417 8
= 12837 13174
spec 15 12766 1384
spec 13419 51 13420
refl 13415
law 13422
subst 13418 13414 13411 13421 13423
spec 13010 51 13011
subst 13410 13415 13412 13424 13425
subst 13410 13412 13240 13413 13426
s 12970
= 1 13409
+ 12970 0
s 13430
+ 12974 0
s 13432
= 13433 193
add0 12970
law 13435
refl 13431
law 13437
subst 13434 13430 12970 13436 13438
addS 12970 0
law 13440
subst 13410 13431 13428 13439 13441
refl 13408
law 13443
subst 13429 13408 13428 13442 13444
= 12772 193
= 12771 1
* 289 1
* 2600 5
= 13449 1
+ 55 12766
+ 218 397
= 13452 13174
refl 13451
law 13454
subst 13453 55 1 10059 13455
spec 5518 1 13149
subst 13450 13451 12970 13456 13457
= 12771 64
refl 13402
law 13460
subst 13459 193 289 12067 13461
subst 13447 13448 12970 13458 13462
refl 13403
law 13464
subst 13446 13402 12970 13463 13465
subst 13407 13428 13408 13445 13466
subst 13407 13408 13240 13427 13467
refl 13404
law 13469
subst 13406 13403 13240 13468 13470
* 1 12772
= 12773 13472
s 193
= 6391 1
+ 289 51
+ 2600 51
= 13477 1
+ 51 5356
+ 51 2603
= 13480 289
refl 13479
law 13482
subst 13481 5356 289 12050 13483
spec 11478 51 12045
subst 13478 13479 13239 13484 13485
s 289
= 1 13477
+ 289 0
s 13489
+ 2600 0
s 13491
= 13492 193
add0 289
law 13494
refl 13490
law 13496
subst 13493 13489 289 13495 13497
addS 289 0
law 13499
subst 13478 13490 13487 13498 13500
refl 13476
law 13502
subst 13488 13476 13487 13501 13503
= 6391 193
refl 13474
law 13506
subst 13505 193 289 12067 13507
subst 13475 13487 13476 13504 13508
subst 13475 13476 13239 13486 13509
* 13474 13403
refl 13511
law 13512
subst 13473 13474 13239 13510 13513
subst 12774 13404 13241 13471 13514
subst 12774 13241 12782 13401 13515
subst 12774 12782 12785 13238 13516
subst 12769 193 5 12770 13517
mp 12762 12763 13518
intro 13519
mp 12759 1384 13520
intro 13521
gen 13522
mp 196 12752 13523
intro 13524
dne 13525
intro 13526
gen 13527
mp 405 12750 13528
intro 13529
spec 198 1 1384
mp 302 3148 1384
mp 1962 13532 3155
intro 13533
mp 192 13531 13534
intro 13535
gen 13536
mp 396 13530 13537
intro 13538
imp 383 89
all 13540
= 8105 17
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 673 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
* 193 5
spec 373 13552 1384
spec 13551 17 13553
imp 681 89
all 13555
imp 13556 89
spec 13555 1 1384
imp 8112 681
* 438 1
+ 13560 5
= 13561 569
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 5885 13566
imp 13567 89
imp 13568 5894
all 13569
= 376 576
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 242 13575
imp 13576 89
= 576 244
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 242 13582
imp 13583 89
imp 13577 13584
all 13585
all 13586
spec 387 112 1384
spec 13587 17 13588
spec 13570 5 13589
spec 13559 1 13590
mp 383 13591 1384
mp 251 13558 13592
intro 13593
mp 13557 1384 13594
intro 13595
gen 13596
mp 13541 13554 13597
intro 13598
dne 13599
gen 13600
gen 13601
gen 13602
mp 394 13539 13603
intro 13604
mp 382 1384 8251
intro 13606
dne 13607
mp 242 1384 13608
mp 380 1384 1384
intro 13610
intro 13611
mp 382 1384 13612
intro 13613
dne 13614
spec 521 1 1384
= 252 1
= 1 8264
subst 13618 376 127 1384 8275
subst 13617 376 244 8276 13619
mp 245 13616 13620
intro 13621
mp 523 1384 13622
intro 13623
gen 13624
mp 379 13615 13625
intro 13626
dne 13627
mp 248 13609 13628
intro 13629
intro 13630
gen 13631
gen 13632
gen 13633
gen 13634
mp 388 13605 13635
intro 13636
= 362 168
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 360 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 372 13647
all 13648
= 7 168
imp 13650 89
all 13651
imp 13652 89
+ 12753 5
= 13654 0
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13653 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
ind 372
+ 58 0
= 13666 0
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 293 13671
imp 13672 89
spec 13662 0 1384
mp 293 1384 12006
* 193 0
+ 13676 0
= 13677 0
spec 13668 0 1384
* 6 0
+ 13680 0
= 13681 1
mul0 193
law 13683
add0 13676
law 13685
subst 13682 13676 0 13684 13686
mp 13678 13679 13687
intro 13688
mp 13670 13675 13689
intro 13690
mp 13673 13674 13691
intro 13692
mp 13664 13665 13693
+ 628 5
= 13695 356
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 11105 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
mp 366 1384 1384
intro 13706
intro 13707
mp 368 1384 13708
intro 13709
dne 13710
+ 8312 5
= 13712 618
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 11192 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
= 6 356
imp 13723 89
= 2224 618
imp 13725 89
all 13726
imp 13727 89
+ 628 168
= 13729 356
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
spec 13720 6 1384
imp 2596 89
= 2271 5
imp 13739 89
all 13740
imp 13741 89
imp 13738 13742
imp 1414 13743
spec 210 6 1384
spec 13744 356 13745
mp 7434 13746 1384
mp 13724 13747 1384
mp 13728 1384 13748
+ 361 6
= 13750 168
spec 13731 1 1384
+ 625 168
= 13753 1
s 362
s 8297
= 13756 193
refl 13755
law 13758
subst 13757 362 17 1384 13759
addS 361 5
law 13761
subst 13754 13755 168 13760 13762
mp 13751 13752 13763
intro 13764
mp 13733 13749 13765
intro 13766
mp 13736 13737 13767
intro 13768
mp 13722 1384 13769
intro 13770
+ 628 0
= 13772 356
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 9048 13777
imp 13778 89
spec 13720 0 1384
spec 293 112 1384
mp 9048 1384 13781
* 356 193
+ 13783 0
= 13784 168
spec 13774 193 1384
+ 8733 0
= 13787 1
+ 361 356
= 8579 1
+ 64 1
+ 64 168
= 13791 13792
= 1 618
= 1 168
refl 6
law 13796
subst 13795 6 356 1384 13797
refl 356
law 13799
subst 13794 356 6 13798 13800
+ 58 6
refl 13802
law 13803
subst 13793 6 356 13801 13804
subst 13790 13750 168 13763 13805
mulS 356 1
law 13807
add0 13783
law 13809
subst 13788 13783 13789 13808 13810
subst 13788 13789 168 13806 13811
mp 13785 13786 13812
intro 13813
mp 13776 13782 13814
intro 13815
mp 13779 13780 13816
intro 13817
mp 13722 1384 13818
intro 13819
mp 13724 13771 13820
intro 13821
dne 13822
mp 13722 1384 13823
intro 13824
gen 13825
mp 365 13711 13826
intro 13827
dne 13828
intro 13829
mp 368 1384 8470
intro 13831
dne 13832
mp 360 13830 13833
mp 13705 1384 13834
intro 13835
gen 13836
mp 371 1384 13837
intro 13838
dne 13839
intro 13840
gen 13841
mp 13649 13694 13842
gen 13843
mp 374 13637 13844
intro 13845
= 8 356
imp 13847 89
all 13848
imp 13849 89
imp 13850 341
imp 302 13851
all 13852
imp 13853 345
imp 13854 89
imp 13855 89
imp 302 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 353 13861
all 13862
= 8 0
imp 13864 89
all 13865
imp 13866 89
imp 13867 341
imp 302 13868
all 13869
imp 13870 200
imp 13871 89
imp 13872 89
imp 302 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
ind 353
= 59 168
imp 13880 89
all 13881
imp 13882 89
imp 13867 13883
imp 302 13884
all 13885
imp 102 89
imp 13886 13887
imp 13888 89
imp 13889 89
imp 293 13890
imp 13891 89
spec 13876 193 1384
= 289 0
imp 13894 89
all 13895
imp 13896 89
spec 181 0 1384
spec 2740 1 2741
spec 2739 0 13899
mp 302 13900 1384
mp 13867 13901 1384
mp 13897 13898 13902
intro 13903
dne 13904
intro 13905
intro 13906
gen 13907
mp 13886 1384 13908
mp 102 13909 8087
intro 13910
mp 13889 13675 13911
intro 13912
mp 13892 13893 13913
intro 13914
mp 13878 13879 13915
= 8 618
imp 13917 89
all 13918
imp 13919 89
imp 13920 341
imp 302 13921
all 13922
imp 692 89
imp 13923 13924
imp 13925 89
imp 13926 89
imp 302 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
* 5 168
= 289 13933
imp 13934 89
all 13935
imp 13936 89
* 17 356
= 59 13938
imp 13939 89
all 13940
imp 13941 89
imp 13850 13942
imp 302 13943
all 13944
= 113 13933
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13945 13950
imp 13951 89
imp 13952 89
imp 13937 13953
imp 13954 89
spec 13930 13216 1384
= 289 168
imp 13957 89
all 13958
imp 13959 89
spec 308 6 4793
mp 302 13961 1384
spec 293 5 1384
mp 13960 13962 13963
mp 13937 1384 13964
imp 13795 89
= 70 112
imp 13967 89
all 13968
imp 13969 89
= 70 148
imp 13971 89
all 13972
imp 13973 89
imp 13970 13974
spec 322 1 1384
spec 321 5 13976
spec 13975 168 13977
imp 421 473
imp 302 13979
spec 13980 1 1384
mp 302 13981 1384
spec 324 17 11315
spec 209 168 8828
mp 13850 13984 1384
mp 13966 13985 1384
mp 360 13983 13986
mp 337 13982 13987
mp 341 13978 13988
mp 13942 1384 13989
intro 13990
= 64 13933
spec 13940 5 1384
= 1308 13938
subst 2236 1 168 1384 2256
* 1 356
= 361 13996
spec 66 168 1384
spec 13997 5 13998
subst 13994 168 1 13995 13999
mp 13992 13993 14000
intro 14001
mp 13942 1384 14002
intro 14003
mp 13966 13991 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
mp 13945 1384 14010
= 8 13933
imp 14012 89
all 14013
imp 14014 89
spec 4712 1 4713
spec 8989 13216 14016
mp 121 14017 1384
spec 332 1 1384
spec 331 6 14019
mp 13960 14020 13963
mp 14015 14018 14021
mp 13949 14011 14022
intro 14023
mp 13952 13965 14024
intro 14025
mp 13955 13956 14026
intro 14027
intro 14028
mp 121 1384 1384
intro 14030
intro 14031
mp 346 1384 14032
intro 14033
dne 14034
mp 121 14029 14035
intro 14036
mp 344 1384 1384
intro 14038
intro 14039
mp 346 1384 14040
intro 14041
dne 14042
mp 344 14037 14043
intro 14044
mp 347 1384 1384
intro 14046
intro 14047
mp 349 1384 14048
intro 14049
dne 14050
mp 347 14045 14051
intro 14052
mp 349 1384 7396
intro 14054
dne 14055
mp 302 14053 14056
intro 14057
mp 350 14058 1384
mp 13932 1384 14059
intro 14060
gen 14061
mp 352 1384 14062
intro 14063
dne 14064
intro 14065
gen 14066
mp 13863 13916 14067
gen 14068
mp 355 13846 14069
intro 14070
+ 9526 1
= 14072 69
imp 14073 89
all 14074
imp 14075 89
= 25 9526
imp 14077 89
all 14078
imp 14079 89
= 113 10331
imp 14081 89
all 14082
imp 14083 89
+ 10331 1
= 14085 5
imp 14086 89
all 14087
imp 14088 89
imp 14089 121
imp 14084 14090
spec 8990 9523 8991
spec 14091 59 14092
= 5 9523
spec 8835 9523 8836
= 1 9526
refl 9523
law 14097
subst 14096 9523 5 3814 14098
mp 14094 14095 14099
mp 14080 14093 14100
= 14085 148
imp 14102 89
all 14103
imp 14104 89
imp 302 14105
imp 11127 14106
= 147 2674
imp 14108 89
all 14109
imp 14110 89
imp 108 14111
imp 9040 14112
all 14113
= 1255 112
imp 14115 89
all 14116
imp 14117 89
= 2639 148
imp 14119 89
all 14120
imp 14121 89
imp 108 14122
imp 14118 14123
all 14124
all 14125
spec 157 5 1384
spec 14126 5 14127
spec 14114 51 14128
spec 14107 1 14129
mp 2681 14130 2752
mp 302 14131 1384
mp 14076 14101 14132
intro 14133
gen 14134
gen 14135
mp 333 14071 14136
intro 14137
+ 2607 1
= 14139 2603
imp 14140 89
all 14141
imp 14142 89
= 4197 18
imp 14144 89
all 14145
imp 14146 89
imp 14147 8987
all 14148
spec 166 5 1384
spec 14149 1 14150
spec 164 51 14151
= 169 2603
imp 14153 89
all 14154
imp 14155 89
= 14139 168
imp 14157 89
all 14158
imp 14159 89
+ 4148 1
= 14161 356
imp 14162 89
all 14163
imp 14164 89
= 14161 5
imp 14166 89
all 14167
imp 14168 89
imp 1414 14169
imp 14165 14170
+ 4184 1
= 14172 17
imp 14173 89
all 14174
imp 14175 89
= 14172 5
imp 14177 89
all 14178
imp 14179 89
imp 108 14180
imp 14176 14181
all 14182
spec 125 2603 1384
spec 14183 6 14184
spec 14171 5356 14185
= 2603 6
imp 2609 14169
spec 110 2603 1384
spec 14188 6 14189
subst 13795 6 2600 2634 13797
subst 2609 2600 6 14191 2606
mp 14187 14190 14192
mp 14160 14186 14193
= 7 2603
imp 14195 89
all 14196
imp 14197 89
= 722 168
imp 14199 89
all 14200
imp 14201 89
imp 186 1414
imp 14202 14203
spec 2564 193 2566
spec 14204 5356 14205
mp 173 14206 1384
= 193 5356
imp 12048 186
spec 110 193 1384
spec 14209 5356 14210
subst 12051 5356 289 12050 12065
subst 12048 289 5356 14212 12067
mp 14208 14211 14213
mp 14198 14207 14214
mp 14156 14194 14215
mp 14143 14152 14216
intro 14217
gen 14218
gen 14219
mp 326 14138 14220
intro 14221
= 1360 406
imp 14223 89
all 14224
imp 14225 89
* 112 64
= 14227 69
spec 14224 64 1384
* 127 2053
= 14230 1
* 311 5
* 2674 17
= 14233 1308
refl 14232
law 14235
subst 14234 311 17 1384 14236
= 1 14233
spec 4060 5 4067
subst 14238 14232 14227 14239 14236
subst 14231 14232 69 14237 14240
mp 14228 14229 14241
intro 14242
mp 14226 1384 14243
intro 14244
gen 14245
mp 314 1384 14246
intro 14247
dne 14248
intro 14249
gen 14250
gen 14251
gen 14252
mp 323 14222 14253
intro 14254
+ 11604 1
= 14256 69
imp 14257 89
all 14258
imp 14259 89
= 289 11604
imp 14261 89
all 14262
imp 14263 89
= 14256 5
imp 14265 89
all 14266
imp 14267 89
imp 14268 302
imp 14264 14269
spec 2740 11604 2741
spec 14270 59 14271
= 51 11604
= 51 1
imp 14274 302
spec 110 51 1384
spec 14275 11604 14276
= 1 11604
refl 11604
law 14279
subst 14278 11604 51 11619 14280
mp 14273 14277 14281
mp 14264 14272 14282
= 14256 148
imp 14284 89
all 14285
imp 14286 89
imp 302 14287
imp 550 14288
= 9059 2674
imp 14290 89
all 14291
imp 14292 89
imp 108 14293
imp 417 14294
all 14295
spec 9074 5 9075
spec 14296 51 14297
spec 14289 1 14298
mp 298 14299 1384
mp 302 14300 1384
mp 14260 14283 14301
intro 14302
intro 14303
gen 14304
gen 14305
mp 310 14255 14306
intro 14307
imp 97 293
spec 175 0 1384
spec 14309 1 14310
mp 97 14311 4724
gen 14312
mp 294 14308 14313
intro 14314
= 51 225
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 223 14320
imp 14321 89
= 51 244
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 242 14327
imp 14328 89
s 2565
+ 14330 1
= 14331 258
imp 14332 89
all 14333
imp 14334 89
+ 263 2565
= 51 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14335 14341
imp 14342 89
imp 14329 14343
imp 236 14344
all 14345
all 14346
imp 14322 89
imp 14347 14348
imp 14349 89
imp 14350 89
imp 14322 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
spec 285 51 1384
s 11604
= 217 14358
imp 14359 89
all 14360
imp 14361 89
* 1 14358
+ 14363 51
= 51 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14362 14369
imp 14370 89
* 168 51
s 14372
= 7 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 5
= 51 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
+ 5364 1
* 256 51
s 14388
= 14387 14389
imp 14390 89
all 14391
imp 14392 89
* 1 14389
+ 14394 5345
= 51 14395
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14393 14400
imp 14401 89
imp 14386 14402
imp 236 14403
all 14404
all 14405
imp 14371 89
imp 14406 14407
imp 14408 89
imp 14409 89
imp 14371 14410
imp 14411 89
spec 14354 51 1384
+ 216 0
= 14414 14358
spec 14360 0 1384
= 14414 1
+ 51 51
= 1 14358
= 14358 1
= 1 14418
= 14418 1
+ 51 0
s 14423
= 14424 193
add0 51
law 14426
refl 14424
law 14428
subst 14425 14423 51 14427 14429
addS 51 0
law 14431
subst 14422 14424 216 14430 14432
refl 14418
law 14434
subst 14421 14418 216 14433 14435
= 14358 193
refl 14358
law 14438
subst 14437 11604 51 11619 14439
subst 14420 216 14418 14436 14440
subst 14419 14358 14418 14441 14439
+ 14418 0
add0 14418
law 14444
= 14414 12053
refl 14414
law 14447
subst 14446 216 14418 14436 14448
subst 14417 14443 14418 14445 14449
subst 14417 14418 14358 14442 14450
mp 14415 14416 14451
intro 14452
mp 14362 1384 14453
* 0 14358
+ 14455 51
= 51 14456
spec 14366 0 1384
= 1 14456
= 14456 1
+ 0 51
spec 3 51 1384
= 14456 5356
= 14455 1
* 0 14418
spec 49 14418 1384
= 14455 48
refl 14455
law 14468
subst 14467 14358 14418 14441 14469
subst 14464 14465 0 14466 14470
refl 14456
law 14472
subst 14463 14455 0 14471 14473
subst 14460 14461 51 14462 14474
subst 14459 14456 51 14475 14473
mp 14457 14458 14476
intro 14477
mp 14368 14454 14478
intro 14479
mp 14371 1384 14480
mp 14406 1384 7490
mp 14371 14482 14480
intro 14483
mp 14409 14481 14484
intro 14485
mp 14412 14413 14486
intro 14487
mp 14356 14357 14488
intro 14489
gen 14490
mp 288 14315 14491
intro 14492
spec 2564 1 2566
spec 11082 5 14494
spec 6372 1 6373
mp 108 14496 1384
mp 187 14497 1384
mp 186 14495 14498
mp 204 14499 1384
mp 7471 7472 14500
intro 14501
dne 14502
intro 14503
intro 14504
gen 14505
gen 14506
mp 215 14493 14507
intro 14508
mp 192 13531 1384
spec 942 1 1384
+ 618 5
= 14512 1
= 1 133
refl 135
law 14515
subst 14514 135 17 1384 14516
subst 4591 17 135 14517 4599
= 14512 128
+ 51 4144
+ 112 193
+ 127 6
= 1 14522
= 14522 1
+ 127 2600
= 14525 1
+ 51 4196
= 14527 289
spec 5527 1 5528
refl 4175
law 14530
subst 14528 113 4144 14529 14531
+ 127 289
+ 51 128
= 14533 14534
spec 9919 51 9920
spec 14535 1 14536
subst 14526 4175 14520 14532 14537
= 14522 128
refl 14521
law 14540
subst 14539 193 289 12067 14541
subst 14524 4174 14520 14538 14542
subst 14523 14521 14520 14543 14541
+ 4118 1
+ 4172 5
= 14546 1
+ 4172 1
= 14548 14534
spec 11479 112 11480
spec 14549 1 14550
subst 14547 4175 14520 14532 14551
= 14512 13
refl 722
law 14554
subst 14553 356 4118 5546 14555
subst 14513 14545 14520 14552 14556
subst 14513 14520 14521 14544 14557
subst 14519 193 5 12770 14558
subst 14513 135 17 14518 14559
mp 11077 14511 14560
intro 14561
mp 944 1384 14562
intro 14563
gen 14564
mp 196 14510 14565
intro 14566
dne 14567
mp 11080 1384 14568
intro 14569
= 112 113
subst 14571 0 1 3155 3852
subst 5631 25 5 1384 14572
mp 37 1384 14573
intro 14574
dne 14575
mp 11080 1384 14576
intro 14577
mp 192 14570 14578
intro 14579
dne 14580
mp 11080 1384 14581
intro 14582
gen 14583
mp 107 1384 14584
intro 14585
dne 14586
intro 14587
intro 14588
gen 14589
gen 14590
mp 211 14509 14591
intro 14592
imp 186 89
= 8 168
imp 14595 89
all 14596
imp 14597 89
imp 14594 14598
all 14599
imp 206 14600
all 14601
imp 97 89
imp 14603 13867
all 14604
ind 206
mp 97 1384 4724
intro 14607
dne 14608
intro 14609
gen 14610
mp 14605 14606 14611
= 25 356
imp 14613 89
all 14614
imp 14615 89
spec 175 1 1384
spec 174 17 14617
imp 13924 421
spec 14619 1 1384
= 619 6
imp 14621 89
all 14622
imp 14623 89
imp 692 14624
spec 175 17 1384
spec 14625 1 14626
mp 121 14627 1384
subst 1422 193 5 12770 14628
mp 11080 1384 14629
intro 14630
mp 345 14620 14631
mp 337 14618 14632
subst 13920 193 5 12770 14633
mp 14616 1384 14634
intro 14635
gen 14636
mp 196 14510 14637
intro 14638
dne 14639
mp 14598 1384 14640
intro 14641
spec 97 6 1384
subst 13850 0 1 3155 14643
mp 14598 1384 14644
intro 14645
mp 192 14642 14646
intro 14647
dne 14648
intro 14649
gen 14650
intro 14651
gen 14652
mp 14602 14612 14653
mp 207 14593 14654
intro 14655
= 193 0
imp 14657 89
= 6 193
imp 14659 89
all 14660
imp 14661 89
imp 14658 14662
imp 198 14663
all 14664
= 0 0
imp 14666 89
= 0 193
imp 14668 89
all 14669
imp 14670 89
imp 14667 14671
ind 198
mp 14666 1384 1971
intro 14674
dne 14675
intro 14676
mp 14672 14673 14677
= 193 193
spec 14660 1 1384
refl 193
law 14681
mp 14679 14680 14682
intro 14683
intro 14684
intro 14685
gen 14686
mp 14665 14678 14687
mp 199 14656 14688
intro 14689
mp 186 14495 1384
spec 110 1 1384
spec 109 5 14692
subst 1857 5 1 1384 1954
mp 2236 14693 14694
mp 204 14691 14695
mp 7471 7472 14696
intro 14697
intro 14698
gen 14699
gen 14700
mp 190 14690 14701
intro 14702
nz 1
law 14704
+ 5 193
= 14706 2610
+ 1 6
= 14708 12053
= 6 0
imp 14709 14710
+ 1 168
= 14712 13
= 168 5
imp 14713 14714
all 14715
spec 46 193 1384
spec 14716 0 14717
spec 14711 5 14718
+ 17 6
= 14720 1
= 1 2612
refl 2610
law 14723
subst 14722 2610 5 2616 14724
subst 12024 5 2610 14725 1384
+ 17 2600
= 14727 1
+ 17 289
= 14729 12033
spec 9763 51 9764
spec 14730 1 14731
subst 14728 10941 12021 12031 14732
= 14720 25
refl 14706
law 14735
subst 14734 193 289 12067 14736
subst 14721 10940 12021 14733 14737
subst 14721 12021 7 12043 14738
subst 14721 7 2610 14726 14739
mp 14707 14719 14740
mp 14657 14705 14741
mp 89 1384 14742
intro 14743
gen 14744
mp 179 1384 14745
intro 14746
dne 14747
intro 14748
gen 14749
mp 182 14703 14750
intro 14751
spec 14200 1 1384
+ 356 5
= 14754 193
= 1 135
refl 25
law 14757
subst 14756 25 5 1384 14758
subst 1857 5 25 14759 1954
= 14754 1
+ 51 42
s 25
s 135
= 1 14764
= 14764 1
+ 42 51
+ 5 112
+ 14768 51
= 14769 1
+ 1 4116
spec 10942 17 10944
+ 1 2607
+ 5 4148
= 14774 8
refl 14773
law 14776
subst 14775 2607 4116 4147 14777
+ 14768 1
= 14779 9761
spec 22 17 9472
spec 14780 51 14781
subst 14770 14773 14771 14778 14782
subst 14770 14771 14762 14772 14783
s 42
= 1 14769
+ 42 0
s 14787
+ 14768 0
s 14789
= 14790 193
add0 42
law 14792
refl 14788
law 14794
subst 14791 14787 42 14793 14795
addS 42 0
law 14797
subst 14770 14788 14785 14796 14798
refl 14767
law 14800
subst 14786 14767 14785 14799 14801
= 14764 193
spec 4145 1 4146
refl 14763
law 14805
subst 14803 25 42 14804 14806
subst 14766 14785 14767 14802 14807
subst 14766 14767 14762 14784 14808
subst 14765 14763 14762 14809 14806
+ 4118 5
= 14811 1
+ 51 135
= 14813 289
refl 12033
law 14815
subst 14814 25 42 14804 14816
= 14545 4175
spec 11479 17 11480
spec 14818 1 14819
subst 14812 12033 14762 14817 14820
= 14754 13
refl 169
law 14823
subst 14822 168 4116 4162 14824
subst 14761 12032 14762 14821 14825
subst 14761 14762 14763 14810 14826
subst 14755 25 5 14760 14827
mp 170 14753 14828
intro 14829
mp 14202 1384 14830
intro 14831
gen 14832
mp 107 1384 14833
intro 14834
dne 14835
intro 14836
gen 14837
gen 14838
mp 176 14752 14839
intro 14840
spec 130 1 1384
+ 113 5
= 14843 18
= 4197 113
= 4196 112
imp 14845 14846
= 6924 8
= 6923 5
imp 14848 14849
all 14850
spec 40 113 1384
spec 14851 17 14852
spec 14847 5 14853
+ 4196 17
= 14855 1
+ 1 14768
+ 133 5
= 1 14858
= 14858 1
+ 4111 5
= 14861 1
+ 5 4144
spec 32 112 9779
+ 17 4196
= 14865 25
refl 9761
law 14867
subst 14866 113 4144 14529 14868
+ 4111 1
+ 17 128
= 14870 14871
spec 9429 112 9430
spec 14872 1 14873
subst 14862 9761 14863 14869 14874
subst 14862 14863 14857 14864 14875
= 14858 13
spec 5527 5 5528
refl 159
law 14879
subst 14877 135 14768 14878 14880
subst 14860 14779 14857 14876 14881
subst 14859 159 14857 14882 14880
+ 4144 5
+ 5 127
+ 14885 17
= 14886 1
+ 1 135
+ 5 133
= 14889 8
refl 14888
law 14891
subst 14890 135 14768 14878 14892
+ 14885 1
= 14894 4178
spec 22 112 9472
spec 14895 5 14896
subst 14887 14888 14857 14893 14897
= 14855 42
refl 14843
law 14900
subst 14899 113 4144 14529 14901
subst 14856 14884 14857 14898 14902
subst 14856 14857 159 14883 14903
subst 14856 159 18 1384 14904
mp 14844 14854 14905
mp 114 14842 14906
intro 14907
mp 132 1384 14908
intro 14909
gen 14910
mp 162 1384 14911
intro 14912
dne 14913
intro 14914
gen 14915
gen 14916
gen 14917
mp 167 14841 14918
intro 14919
= 5436 146
imp 14921 89
all 14922
imp 14923 89
= 5448 1125
imp 14925 89
all 14926
imp 14927 89
+ 5345 1360
+ 1125 14929
= 14930 146
spec 14926 14929 1384
+ 5350 64
+ 3961 14933
= 14934 1032
= 1 9316
refl 532
law 14937
subst 14936 532 127 1384 14938
subst 8266 127 532 14939 8268
* 9316 5
+ 5350 14941
+ 3961 14942
* 9316 1
= 14943 14944
= 1 4196
refl 113
law 14947
subst 14946 113 17 1384 14948
subst 4591 17 113 14949 4599
= 14943 1
+ 5345 854
+ 2760 14952
+ 64 14953
* 532 113
* 9316 4196
= 1 14956
= 14956 1
+ 5 252
* 14959 4144
+ 17 569
* 14961 14885
= 14962 1
+ 64 5345
+ 2760 854
+ 14964 14965
+ 2053 5350
+ 894 5828
+ 14967 14968
= 14969 1
+ 5345 14965
+ 64 14971
+ 5350 14968
+ 2053 14973
= 14974 10168
+ 5350 9399
+ 894 5351
= 14976 14977
spec 12469 2760 12470
spec 14978 854 14979
refl 14972
law 14981
subst 14975 14971 14953 14980 14982
+ 14967 1
+ 2053 5351
= 14984 14985
spec 10278 5345 10279
spec 14986 14965 14987
subst 14970 14972 14954 14983 14988
* 5 4144
* 252 4144
+ 14990 14991
* 17 14885
* 569 14885
+ 14993 14994
= 14995 1
+ 14964 14991
+ 14967 14994
= 14998 14984
= 14994 1
+ 1317 1125
+ 2682 3961
= 15002 1
+ 2760 1125
+ 894 3961
= 15005 9399
spec 9989 112 9990
refl 15004
law 15008
subst 15006 1125 854 15007 15009
+ 1 3961
= 15002 15011
refl 15001
law 15013
subst 15012 1317 2760 9991 15014
subst 15003 15004 14965 15010 15015
* 569 8
+ 2682 1552
= 15017 15018
* 576 8
+ 2690 1643
= 15020 15021
all 15022
spec 74 252 1384
spec 15023 1 15024
spec 15019 112 15025
subst 15000 15001 14965 15016 15026
refl 14997
law 15028
subst 14999 14991 14965 15027 15029
+ 1 14994
= 14995 15031
= 14993 1
+ 59 5345
+ 69 5350
= 15035 5352
refl 15034
law 15037
subst 15036 59 64 11524 15038
spec 9540 1 9541
spec 72 112 15040
subst 15033 15034 14964 15039 15041
refl 14992
law 15043
subst 15032 14990 14964 15042 15044
subst 14996 14997 14966 15030 15045
* 14961 1
+ 70 1552
= 15047 15048
* 135 1
+ 311 59
= 15050 15051
all 15052
spec 80 5 1384
spec 15053 252 15054
spec 15049 4144 15055
subst 14963 14992 14966 15046 15056
subst 14963 14966 14954 14989 15057
* 14959 113
* 14961 4196
= 15060 15047
refl 15059
law 15062
subst 15061 113 4144 14529 15063
* 1 4196
= 14956 15065
spec 9632 5 9633
refl 14955
law 15068
subst 15066 532 14959 15067 15069
subst 14958 15059 14960 15064 15070
subst 14958 14960 14954 15058 15071
subst 14957 14955 14954 15072 15069
+ 2760 5345
+ 64 15074
+ 854 15075
+ 894 5350
+ 2053 15077
+ 5828 15078
= 15079 1
+ 854 15074
+ 64 15081
+ 5828 15077
+ 2053 15083
= 15084 10168
= 15083 1
+ 854 5345
+ 2760 15087
+ 5828 5350
+ 894 15089
= 15090 9399
+ 5828 1
+ 1 5828
= 15092 15093
spec 15 854 1384
spec 15094 5345 15095
refl 15088
law 15097
subst 15091 15087 14952 15096 15098
+ 5828 9399
+ 894 15092
= 15100 15101
+ 5855 8
+ 5855 1
+ 5 15104
= 15103 15105
all 15106
spec 34 854 1384
spec 15107 2760 15108
spec 15102 5345 15109
subst 15086 15088 14953 15099 15110
refl 15082
law 15112
subst 15085 15081 14953 15111 15113
+ 5828 10168
+ 2053 15092
= 15115 15116
spec 15107 64 15108
spec 15117 15074 15118
subst 15080 15082 14954 15114 15119
* 532 1
+ 5345 15121
+ 854 15122
+ 5828 14942
= 15124 15092
= 14942 1
+ 64 2760
+ 5345 15127
+ 2053 894
+ 5350 15129
= 15130 1
+ 5345 2760
+ 64 15132
+ 5350 894
+ 2053 15134
= 15135 10168
spec 5353 2760 5354
refl 15133
law 15138
subst 15136 15132 15074 15137 15139
+ 5350 10168
= 15141 14985
spec 12469 64 12470
spec 15142 2760 15143
subst 15131 15133 15075 15140 15144
= 14942 5351
= 14941 1
* 14959 1
* 14961 5
= 15149 1
+ 59 1317
+ 69 2682
= 15152 1
+ 64 1317
+ 2053 2682
= 15155 10168
refl 15154
law 15157
subst 15156 1317 2760 9991 15158
= 15152 9995
refl 15151
law 15161
subst 15160 59 64 11524 15162
subst 15153 15154 15127 15159 15163
spec 15049 1 15055
subst 15150 15151 15127 15164 15165
= 14941 64
refl 15121
law 15168
subst 15167 532 14959 15067 15169
subst 15147 15148 15127 15166 15170
refl 15122
law 15172
subst 15146 15121 15127 15171 15173
subst 15126 15128 15075 15145 15174
refl 15123
law 15176
subst 15125 15122 15075 15175 15177
+ 1 14942
= 14943 15179
+ 1125 15122
refl 15181
law 15182
subst 15180 1125 854 15007 15183
subst 14951 15123 15076 15178 15184
subst 14951 15076 14954 15120 15185
subst 14951 14954 14955 15073 15186
subst 14945 113 17 14950 15187
subst 14935 532 127 14940 15188
mp 14931 14932 15189
intro 15190
mp 14928 1384 15191
intro 15192
gen 15193
mp 116 1384 15194
intro 15195
dne 15196
mp 14924 1384 15197
intro 15198
gen 15199
mp 131 1384 15200
intro 15201
dne 15202
intro 15203
intro 15204
gen 15205
gen 15206
gen 15207
gen 15208
mp 158 14920 15209
intro 15210
+ 4108 1
= 15212 133
imp 15213 89
all 15214
imp 15215 89
+ 1128 1
= 15217 4108
imp 15218 89
all 15219
imp 15220 89
+ 4108 8
= 15222 133
spec 15219 8 1384
+ 1128 18
= 15225 4144
+ 9316 1
= 15225 15227
= 15225 1
+ 5 4169
+ 1 15230
+ 532 113
+ 9316 4196
= 1 15233
= 15233 1
+ 14959 4144
+ 14961 14885
= 15237 1
+ 1 4169
+ 5 15239
spec 32 4169 9779
+ 252 4144
+ 5 15242
+ 569 14885
+ 17 15244
= 15245 25
= 15244 1
+ 1 4108
+ 5 1128
= 15249 8
spec 9632 112 9633
refl 15248
law 15252
subst 15250 4108 4169 15251 15253
+ 576 8
+ 5 1571
= 15255 15256
all 15257
spec 34 252 1384
spec 15258 1 15259
spec 4136 112 15260
subst 15247 15248 15239 15254 15261
refl 15243
law 15263
subst 15246 15242 15239 15262 15264
+ 14961 1
+ 17 1476
= 15266 15267
spec 9429 252 9430
spec 15268 4144 15269
subst 15238 15243 15240 15265 15270
subst 15238 15240 15231 15241 15271
+ 14959 113
+ 14961 4196
= 15274 15266
refl 15273
law 15276
subst 15275 113 4144 14529 15277
+ 1 4196
= 15233 15279
refl 15232
law 15281
subst 15280 532 14959 15067 15282
subst 15235 15273 15236 15278 15283
subst 15235 15236 15231 15272 15284
subst 15234 15232 15231 15285 15282
+ 4169 13
+ 127 569
+ 15288 9481
= 15289 1
+ 1 14959
+ 112 15291
+ 5 14961
+ 127 15293
= 15294 1
+ 112 14959
+ 1 15296
+ 127 14961
+ 5 15298
= 15299 8
+ 127 25
= 15301 14871
spec 9919 5 9920
spec 15302 252 15303
refl 15297
law 15305
subst 15300 15296 15230 15304 15306
spec 4179 14959 9927
subst 15295 15297 15231 15307 15308
+ 252 13
+ 112 15310
+ 569 9481
+ 127 15312
= 15313 128
= 15312 1
+ 1 532
+ 5 9316
= 15317 8
refl 15316
law 15319
subst 15318 532 14959 15067 15320
spec 4136 5 15260
subst 15315 15316 15291 15321 15322
refl 15311
law 15324
subst 15314 15310 15291 15323 15325
+ 15288 1
+ 127 1476
= 15327 15328
+ 532 1
= 15330 9916
all 15331
spec 23 112 1384
spec 15332 252 15333
spec 15329 13 15334
subst 15290 15311 15292 15326 15335
subst 15290 15292 15231 15309 15336
+ 4169 8
+ 15288 18
= 15339 15327
refl 15338
law 15341
subst 15340 8 13 9721 15342
+ 1 18
= 15225 15344
refl 15222
law 15346
subst 15345 4108 4169 15251 15347
subst 15229 15338 15287 15343 15348
subst 15229 15287 15231 15337 15349
subst 15229 15231 15232 15286 15350
subst 15228 113 17 14950 15351
subst 15226 532 127 14940 15352
mp 15223 15224 15353
intro 15354
mp 15221 1384 15355
intro 15356
gen 15357
mp 116 1384 15358
intro 15359
dne 15360
mp 15216 1384 15361
intro 15362
gen 15363
mp 131 1384 15364
intro 15365
dne 15366
intro 15367
intro 15368
gen 15369
gen 15370
gen 15371
gen 15372
mp 145 15211 15373
intro 15374
= 4177 17
spec 14116 8 1384
+ 252 18
= 15378 1
= 15378 13
= 1 6923
subst 15381 4196 112 1384 7053
refl 112
law 15383
subst 11270 112 4196 15382 15384
+ 1 14885
+ 6923 5
= 1 15387
= 15387 1
+ 7232 5
= 15390 1
+ 5 5526
spec 32 127 9779
+ 17 532
= 15394 25
spec 4125 1 4126
refl 4178
law 15397
subst 15395 128 5526 15396 15398
+ 7232 1
+ 17 1255
= 15400 15401
spec 9429 127 9430
spec 15402 1 15403
subst 15391 4178 15392 15399 15404
subst 15391 15392 15386 15393 15405
= 15387 13
spec 4125 5 4126
refl 4197
law 15409
subst 15407 4196 14885 15408 15410
subst 15389 14894 15386 15406 15411
subst 15388 4197 15386 15412 15410
+ 127 13
+ 252 9481
= 15415 1
+ 5 6923
= 15417 8
refl 15279
law 15419
subst 15418 4196 14885 15408 15420
spec 4137 1 4138
spec 9918 5 15422
subst 15416 15279 15386 15421 15423
= 15378 1255
refl 4177
law 15426
subst 15425 8 13 9721 15427
subst 15379 15414 15386 15424 15428
subst 15379 15386 4197 15413 15429
subst 15380 4196 112 15385 15430
subst 15379 113 17 14950 15431
mp 15376 15377 15432
intro 15433
mp 14118 1384 15434
intro 15435
gen 15436
mp 116 1384 15437
intro 15438
dne 15439
mp 8987 1384 15440
intro 15441
gen 15442
mp 116 1384 15443
intro 15444
dne 15445
intro 15446
intro 15447
gen 15448
gen 15449
gen 15450
mp 126 15375 15451
intro 15452
= 2610 1
spec 106 0 1384
= 2612 1
subst 15456 5 1 1384 2616
mp 15454 15455 15457
intro 15458
intro 15459
gen 15460
gen 15461
mp 111 15453 15462
intro 15463
= 5356 193
spec 100 51 1384
= 1 6
subst 15467 193 289 12067 14682
subst 12052 289 193 15468 12050
mp 15465 15466 15469
intro 15470
gen 15471
mp 103 15464 15472
intro 15473
spec 95 1 1384
spec 3 1 1384
mp 3 15475 15476
intro 15477
gen 15478
mp 98 15474 15479
intro 15480
= 12053 1
spec 90 0 1384
mp 15482 15483 12057
intro 15484
gen 15485
mp 93 15481 15486
intro 15487
* 69 193
* 5 193
* 17 15490
= 15489 15491
imp 84 15492
all 15493
* 59 0
* 1 0
* 5 15496
= 15495 15497
ind 84
* 69 0
= 15500 1
* 5 0
= 4739 70
= 1 15502
mul0 1
law 15505
refl 15496
law 15507
subst 15504 15496 0 15506 15508
refl 15502
law 15510
subst 15503 0 15496 15509 15511
= 1 4739
mul0 5
law 15514
subst 15513 15502 0 15515 15511
subst 1962 15502 15497 15512 15516
mul0 59
law 15518
subst 15501 0 15497 15517 15519
mp 15498 15499 15520
* 406 6
= 15522 1
+ 82 69
* 406 5
+ 15525 406
= 15526 1
+ 83 69
+ 12692 406
= 15529 1
+ 59 5
* 17 15531
+ 69 17
* 112 15533
= 15534 311
* 17 6
= 1 15536
mulS 5 1
law 15538
refl 15490
law 15540
subst 15537 15490 15531 15539 15541
refl 15532
law 15543
subst 15535 15531 15490 15542 15544
= 1 15534
+ 69 1
* 112 15547
+ 12692 311
= 15548 15549
spec 10344 59 10345
spec 15550 5 15551
subst 15546 15532 15528 15552 15544
subst 15530 15532 15491 15545 15553
= 15526 11826
refl 15524
law 15556
subst 15555 82 83 1384 15557
subst 15527 15528 15491 15554 15558
mulS 69 1
law 15560
subst 15523 15524 15491 15559 15561
intro 15562
gen 15563
mp 15494 15521 15564
gen 15565
gen 15566
mp 87 15488 15567
intro 15568
+ 112 17
* 15570 5
= 15571 1
* 1 18
* 5 15570
= 15574 1
+ 1308 64
+ 5345 2053
= 15577 1
+ 70 64
+ 148 2053
= 15580 4683
spec 66 1 1384
spec 65 5 15582
refl 15579
law 15584
subst 15581 64 59 15583 15585
+ 1 2053
= 15577 15587
spec 65 17 15582
refl 15576
law 15590
subst 15588 1308 70 15589 15591
subst 15578 15579 77 15586 15592
* 5 113
+ 5345 59
= 15594 15595
spec 73 17 9576
spec 15596 5 15597
subst 15575 15576 77 15593 15598
* 15570 1
* 1 15570
= 15600 15601
spec 66 18 1384
spec 15602 1 15603
subst 15572 15573 77 15599 15604
gen 15605
gen 15606
gen 15607
mp 81 15569 15608
intro 15609
* 17 14706
* 17 193
+ 69 15612
= 15611 15613
imp 72 15614
all 15615
* 5 12053
+ 59 15502
= 15617 15618
ind 72
* 17 2610
= 15621 1
= 69 1
+ 59 0
+ 69 0
= 15625 15547
refl 15624
law 15627
subst 15626 0 15502 15516 15628
= 1 15625
add0 59
law 15631
subst 15630 15624 59 15632 15628
subst 15623 15624 15618 15629 15633
= 15621 70
refl 15617
law 15636
subst 15635 12053 1 12057 15637
subst 15622 59 15618 15634 15638
mp 15619 15620 15639
* 112 14720
= 15641 1
* 17 9
s 18
* 112 15644
= 15645 1
+ 68 17
* 112 18
+ 15648 112
= 15649 1
+ 71 17
+ 406 148
+ 15652 112
= 15653 1
+ 70 17
+ 69 15655
+ 148 112
+ 406 15657
+ 406 1
= 15658 15659
* 112 6
= 1 15661
mulS 17 1
law 15663
refl 15612
law 15665
subst 15662 15612 15655 15664 15666
refl 15656
law 15668
subst 15660 15655 15612 15667 15669
+ 15652 1
+ 406 4683
= 15671 15672
+ 3721 5
+ 15674 1
+ 3721 8
= 15675 15676
all 15677
spec 23 69 1384
spec 15678 70 15679
spec 15673 17 15680
subst 15654 15656 15613 15670 15681
= 15649 4144
refl 15647
law 15684
subst 15683 68 71 1384 15685
subst 15650 15651 15613 15682 15686
mulS 17 8
law 15688
subst 15646 15647 15613 15687 15689
= 15641 311
addS 5 1
law 15692
refl 15611
law 15694
subst 15691 14706 9 15693 15695
subst 15642 15643 15613 15690 15696
intro 15697
gen 15698
mp 15616 15640 15699
gen 15700
gen 15701
mp 75 15610 15702
intro 15703
= 15490 13552
imp 65 15705
all 15706
= 15496 48
ind 65
= 15502 1
* 0 5
= 1 15711
spec 49 1 1384
refl 48
law 15714
subst 15712 48 0 15713 15715
subst 15710 0 48 15716 15506
mp 15708 15709 15717
= 15536 1
= 15533 1
+ 64 5
* 6 17
= 1 15722
spec 62 1 1384
spec 61 5 15724
refl 13552
law 15726
subst 15723 13552 15721 15725 15727
= 15533 42
refl 15531
law 15730
subst 15729 59 64 1384 15731
subst 15720 15721 13552 15728 15732
subst 15719 15531 13552 15733 15539
intro 15734
gen 15735
mp 15707 15718 15736
gen 15737
mp 67 15704 15738
intro 15739
* 6 193
+ 15490 193
= 15741 15742
imp 61 15743
all 15744
+ 15496 0
= 13676 15746
ind 61
= 13680 1
+ 15502 0
= 1 15750
add0 15496
law 15752
refl 15746
law 15754
subst 15751 15746 15496 15753 15755
subst 1962 15496 15746 15756 15509
subst 15749 0 15746 15757 13684
mp 15747 15748 15758
* 168 6
= 15760 1
+ 12275 168
= 15762 1
+ 60 6
+ 69 5
+ 15765 168
= 15766 1
+ 60 5
s 15768
+ 15765 17
s 15770
= 15771 1
+ 15531 1
s 15773
+ 15533 5
s 15775
= 15776 1
+ 15531 193
+ 15533 6
= 15779 14708
refl 15778
law 15781
subst 15780 15531 15490 15542 15782
= 1 15779
addS 15531 1
law 15785
subst 15784 15778 15774 15786 15782
subst 15777 15778 15742 15783 15787
= 15771 193
+ 15765 1
+ 15547 5
= 15790 15791
+ 502 1
+ 15659 5
= 15793 15794
all 15795
spec 29 59 1384
spec 15796 1 15797
spec 15792 5 15798
refl 15769
law 15800
subst 15789 15768 15773 15799 15801
subst 15772 15774 15742 15788 15802
addS 60 5
law 15804
subst 15767 15769 15742 15803 15805
= 15762 14712
subst 15807 58 60 1384 13804
subst 15763 15764 15742 15806 15808
mulS 6 1
law 15810
subst 15761 13802 15742 15809 15811
intro 15812
gen 15813
mp 15745 15759 15814
gen 15815
mp 63 15740 15816
intro 15817
* 51 193
= 15819 193
imp 56 15820
all 15821
* 51 0
= 15823 0
ind 56
mul0 51
law 15826
mp 15824 15825 15827
* 51 6
= 15829 1
+ 55 51
+ 218 51
= 15832 1
+ 55 0
s 15834
+ 218 0
s 15836
= 15837 1
s 55
= 219 193
refl 15839
law 15841
subst 15840 55 1 1384 15842
= 15837 193
add0 55
law 15845
refl 15835
law 15847
subst 15844 15834 55 15846 15848
subst 15838 15839 193 15843 15849
addS 55 0
law 15851
subst 15833 15835 193 15850 15852
mulS 51 1
law 15854
subst 15830 15831 193 15853 15855
intro 15856
gen 15857
mp 15822 15828 15858
mp 57 15818 15859
intro 15860
= 9523 1
+ 15496 1
+ 15502 5
= 15864 1
= 15864 13
refl 15863
law 15867
subst 15866 15496 0 15506 15868
subst 15865 2 1 15476 15869
mulS 1 0
law 15871
subst 15862 15863 1 15870 15872
gen 15873
mp 54 15861 15874
intro 15875
* 0 193
= 15877 0
imp 49 15878
all 15879
* 0 0
= 15881 0
ind 49
mul0 0
law 15884
mp 15882 15883 15885
* 0 6
= 15887 1
+ 48 0
+ 15711 0
= 15890 1
add0 48
law 15892
subst 15891 48 0 1384 15893
mulS 0 1
law 15895
subst 15888 15889 0 15894 15896
intro 15897
gen 15898
mp 15880 15886 15899
mp 50 15876 15900
intro 15901
= 113 25
imp 15903 4587
= 128 8
= 127 5
imp 15905 15906
all 15907
spec 40 17 1384
spec 15908 5 15909
spec 15904 1 15910
= 135 1
= 14768 1
spec 14 5 12049
subst 15913 13 8 15914 1384
subst 15912 42 8 15915 14804
mp 36 15911 15916
intro 15917
gen 15918
gen 15919
gen 15920
mp 47 15902 15921
intro 15922
+ 17 193
= 15924 14706
imp 15925 37
imp 38 15926
all 15927
= 2610 12053
imp 15929 104
ind 38
subst 15456 12053 1 12057 1384
subst 4486 2610 1 15932 14725
intro 15933
mp 15930 15931 15934
= 14763 9
inj 25 8
law 15937
+ 112 6
= 15939 1
subst 15940 14706 9 15693 1384
= 1 15939
addS 17 1
law 15943
refl 15924
law 15945
subst 15942 15924 14763 15944 15946
subst 14766 15924 9 15941 15947
mp 15936 15938 15948
mp 36 1384 15949
intro 15950
intro 15951
gen 15952
mp 15928 15935 15953
gen 15954
gen 15955
mp 41 15923 15956
intro 15957
+ 112 18
= 15959 1
+ 15570 5
= 15961 1
+ 9481 1
+ 17 112
+ 15964 1
= 15965 10195
spec 9429 17 9430
spec 15966 1 15967
= 15961 13
spec 4145 5 4146
refl 19
law 15971
subst 15969 18 9481 15970 15972
subst 15962 15963 31 15968 15973
= 1 15961
+ 15570 1
= 15976 10194
spec 4199 5 4200
spec 15977 1 15978
subst 15975 19 20 15979 15972
subst 15960 19 31 15974 15980
gen 15981
gen 15982
gen 15983
mp 35 15958 15984
intro 15985
+ 17 13
+ 135 17
= 1 15988
spec 4199 1 4200
spec 9428 5 15990
refl 26
law 15992
subst 15989 26 15987 15991 15993
= 15959 113
refl 20
law 15996
subst 15995 8 13 9721 15997
subst 15960 15987 26 15994 15998
subst 15962 20 26 15999 15979
gen 16000
gen 16001
gen 16002
mp 30 15986 16003
intro 16004
+ 18 193
+ 17 14706
= 16006 16007
imp 21 16008
all 16009
+ 8 0
+ 5 12053
= 16011 16012
ind 21
+ 18 0
= 16015 1
= 18 25
= 1 2610
refl 12053
law 16019
subst 16018 12053 1 12057 16020
refl 8
law 16022
subst 16017 1 12053 16021 16023
add0 8
law 16025
subst 16016 8 16012 16024 16026
mp 16013 16014 16027
+ 15570 6
= 16029 1
s 19
s 15961
= 16032 1
s 20
s 15959
= 16035 1
+ 17 9
+ 112 15644
= 16038 113
= 1 14720
subst 16040 14706 9 15693 14736
refl 16037
law 16042
subst 16039 9 14706 16041 16043
= 1 16038
addS 17 8
law 16046
subst 16045 16037 16034 16047 16043
subst 16036 16037 16007 16044 16048
= 16032 193
refl 16031
law 16051
subst 16050 19 20 1384 16052
subst 16033 16034 16007 16049 16053
addS 18 1
law 16055
subst 16030 16031 16007 16054 16056
intro 16057
gen 16058
mp 16010 16028 16059
gen 16060
gen 16061
mp 24 16005 16062
intro 16063
= 14706 12016
imp 14 16065
all 16066
= 12053 2
ind 14
+ 0 5
= 1 16070
refl 2
law 16072
subst 16071 2 1 15476 16073
subst 15454 1 2 16074 12057
mp 16068 16069 16075
= 15644 1
s 13
= 1 12019
spec 11 1 1384
spec 10 5 16080
subst 16079 12016 16078 16081 12069
= 15644 193
refl 9
law 16084
subst 16083 8 13 1384 16085
subst 16077 16078 12016 16082 16086
subst 14721 9 12016 16087 15693
intro 16088
gen 16089
mp 16067 16076 16090
gen 16091
mp 16 16064 16092
intro 16093
+ 6 193
s 14706
= 16095 16096
imp 10 16097
all 16098
+ 193 0
= 16100 12054
ind 10
+ 6 0
= 16103 1
subst 14659 1 12053 16021 14682
add0 193
law 16106
subst 16104 193 12054 16105 16107
mp 16101 16102 16108
+ 168 6
= 16110 1
s 7
s 12022
= 16113 1
s 9
s 15644
= 16116 193
refl 16115
law 16118
subst 16117 9 14706 16041 16119
= 16113 193
refl 16112
law 16122
subst 16121 7 9 1384 16123
subst 16114 16115 16096 16120 16124
addS 6 1
law 16126
subst 16111 16112 16096 16125 16127
intro 16128
gen 16129
mp 16099 16109 16130
gen 16131
mp 12 16094 16132
intro 16133
+ 0 193
= 16135 193
imp 3 16136
all 16137
+ 0 0
= 16139 0
ind 3
add0 0
law 16142
mp 16140 16141 16143
+ 0 6
= 16145 1
s 2
s 16070
= 16148 193
refl 16147
law 16150
subst 16149 2 1 1384 16151
addS 0 1
law 16153
subst 16146 16147 193 16152 16154
intro 16155
gen 16156
mp 16138 16144 16157
mp 4 16134 16158"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) :=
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
