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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 11 0
imp 12 7
* 1 11
s 14
= 4 15
imp 16 7
all 17
imp 18 7
v n2
* 3 15
+ 21 1
= 20 22
imp 23 7
all 24
imp 25 7
imp 26 7
imp 19 27
imp 28 7
s 20
+ 30 3
v n8
= 31 32
imp 33 7
all 34
imp 35 7
s 11
+ 37 3
* 30 5
s 39
= 38 40
imp 41 7
all 42
imp 43 7
v n4
* 3 40
+ 46 11
= 45 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 44 52
imp 53 7
v n10
* 11 55
s 56
+ 57 3
s 30
* 59 5
s 60
= 58 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 56
= 45 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
imp 54 74
imp 36 75
all 76
all 77
v n5
s 79
+ 80 3
v n6
s 82
* 83 11
s 84
= 81 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 79
= 20 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 98 7
imp 78 99
imp 100 7
imp 101 7
imp 29 102
imp 103 7
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
v n7
+ 111 3
= 112 1
imp 113 7
all 114
imp 115 7
= 20 0
imp 116 117
* 5 79
= 119 0
imp 120 117
v n12
* 11 122
s 123
+ 124 3
= 125 61
imp 126 7
all 127
imp 128 7
+ 66 123
= 45 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 136 7
imp 54 137
imp 36 138
all 139
all 140
s 5
+ 142 3
= 143 85
imp 144 7
all 145
imp 146 7
+ 90 5
= 20 148
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 154 7
imp 155 7
imp 141 156
imp 157 7
imp 158 7
imp 29 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 164 7
all 165
imp 166 7
* 3 11
* 45 82
= 168 169
imp 170 7
imp 167 171
imp 172 7
imp 173 7
all 174
imp 175 7
= 4 111
imp 177 7
all 178
imp 179 7
imp 120 7
* 111 3
= 182 11
imp 183 7
all 184
imp 185 7
imp 186 7
imp 181 187
imp 180 188
imp 189 7
imp 176 190
imp 191 7
imp 192 7
imp 121 193
imp 194 7
imp 195 7
imp 118 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 116 12
= 79 0
imp 203 12
= 31 111
imp 205 7
all 206
imp 207 7
imp 208 138
all 209
all 210
* 80 11
s 212
= 143 213
imp 214 7
all 215
imp 216 7
* 3 213
+ 218 5
= 20 219
imp 220 7
all 221
imp 222 7
imp 223 7
imp 217 224
imp 225 7
imp 226 7
imp 211 227
imp 228 7
imp 229 7
imp 29 230
imp 231 7
imp 232 7
all 233
imp 234 7
imp 235 7
all 236
imp 237 7
= 168 82
imp 239 7
imp 238 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 203 7
imp 246 187
imp 180 247
imp 248 7
imp 245 249
imp 250 7
imp 251 7
imp 204 252
imp 253 7
imp 254 7
imp 202 255
imp 256 7
imp 257 7
all 258
imp 259 7
+ 3 5
= 11 261
imp 260 262
imp 201 263
imp 110 264
all 265
all 266
all 267
= 3 0
imp 116 269
imp 120 269
= 31 82
imp 272 7
all 273
imp 274 7
imp 275 138
all 276
all 277
s 45
* 279 11
s 280
= 143 281
imp 282 7
all 283
imp 284 7
* 3 281
+ 286 5
= 20 287
imp 288 7
all 289
imp 290 7
imp 291 7
imp 285 292
imp 293 7
imp 294 7
imp 278 295
imp 296 7
imp 297 7
imp 29 298
imp 299 7
imp 300 7
all 301
imp 302 7
imp 303 7
all 304
imp 305 7
* 3 5
= 307 169
imp 308 7
imp 306 309
imp 310 7
imp 311 7
all 312
imp 313 7
= 182 5
imp 315 7
all 316
imp 317 7
imp 318 7
imp 181 319
imp 180 320
imp 321 7
imp 314 322
imp 323 7
imp 324 7
imp 271 325
imp 326 7
imp 327 7
imp 270 328
imp 329 7
imp 330 7
all 331
imp 332 7
imp 203 269
* 3 20
= 335 82
imp 336 7
imp 306 337
imp 338 7
imp 339 7
all 340
imp 341 7
= 182 20
imp 343 7
all 344
imp 345 7
imp 346 7
imp 246 347
imp 180 348
imp 349 7
imp 342 350
imp 351 7
imp 352 7
imp 334 353
imp 354 7
imp 355 7
imp 270 356
imp 357 7
imp 358 7
all 359
imp 360 7
= 11 3
imp 361 362
imp 333 363
imp 110 364
all 365
all 366
all 367
imp 368 7
imp 268 369
imp 370 7
imp 13 371
imp 10 372
all 373
all 374
all 375"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 1594 89
all 1604
imp 1605 89
= 1 17
imp 1606 1607
all 1608
imp 1429 1609
all 1610
all 1611
all 1612
all 1613
imp 860 317
all 1615
all 1616
imp 317 1617
all 1618
imp 755 1250
all 1620
all 1621
imp 1622 849
imp 1623 89
imp 1624 89
imp 247 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 135 0
imp 1492 1634
* 1 127
= 1636 0
imp 1637 1634
+ 795 591
= 169 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 1512
all 1644
all 1645
+ 591 267
s 1647
* 1648 5
s 1649
= 737 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 112
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1646 1664
imp 1665 89
imp 1666 89
imp 247 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 1043 268
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1637 89
imp 1683 1544
imp 1537 1684
imp 1685 89
imp 1682 1686
imp 1687 89
imp 1688 89
imp 1638 1689
imp 1690 89
imp 1691 89
imp 1635 1692
imp 1693 89
imp 1633 1694
imp 1555 1695
imp 1538 1696
imp 1537 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
imp 1400 89
+ 635 1
= 1706 1170
imp 1707 89
all 1708
imp 1709 89
+ 1175 267
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 1718 89
imp 1339 1719
imp 1720 89
imp 1721 89
imp 247 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
+ 591 1
= 1731 51
imp 1732 89
all 1733
imp 1734 89
imp 1735 1218
= 869 0
imp 1737 1218
v n12
* 5 1739
s 1740
+ 1741 1
= 1742 273
imp 1743 89
all 1744
imp 1745 89
+ 278 1740
= 127 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 266 1754
imp 1165 1755
all 1756
all 1757
imp 1758 1352
imp 1759 89
imp 1760 89
imp 247 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 127 584
= 64 1770
imp 1771 89
imp 1769 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 232 591
imp 1778 89
all 1779
imp 1780 89
imp 1737 89
* 591 1
= 1783 5
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1781 1789
imp 1790 89
imp 1777 1791
imp 1792 89
imp 1793 89
imp 1738 1794
imp 1795 89
imp 1796 89
imp 1736 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1735 1400
= 267 0
imp 1804 1400
imp 996 1755
all 1806
all 1807
imp 1808 1031
imp 1809 89
imp 1810 89
imp 247 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
= 64 584
imp 1820 89
imp 1819 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1804 89
imp 1827 1788
imp 1781 1828
imp 1829 89
imp 1826 1830
imp 1831 89
imp 1832 89
imp 1805 1833
imp 1834 89
imp 1835 89
imp 1803 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
+ 1 112
= 5 1842
imp 1841 1843
imp 1802 1844
imp 1730 1845
all 1846
all 1847
all 1848
imp 1705 1849
imp 1465 1850
all 1851
all 1852
all 1853
imp 1209 317
imp 1388 1855
all 1856
all 1857
all 1858
all 1859
all 1860
= 17 1
imp 1594 1862
imp 1555 1863
all 1864
all 1865
all 1866
all 1867
all 1868
all 1869
imp 1492 191
imp 1494 191
imp 755 1512
all 1873
all 1874
imp 1875 849
imp 1876 89
imp 1877 89
imp 247 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
= 1364 267
imp 1887 89
imp 1886 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
= 1539 17
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1538 1898
imp 1537 1899
imp 1900 89
imp 1893 1901
imp 1902 89
imp 1903 89
imp 1872 1904
imp 1905 89
imp 1906 89
imp 1871 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
= 1 5
imp 1912 1913
all 1914
imp 1429 1915
all 1916
all 1917
all 1918
all 1919
imp 1400 1607
imp 1429 1921
all 1922
all 1923
all 1924
all 1925
imp 1451 191
imp 1453 191
imp 755 1012
all 1929
all 1930
imp 1931 849
imp 1932 89
imp 1933 89
imp 247 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
= 1364 0
imp 1943 89
imp 1942 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 330 89
imp 1466 1950
imp 1465 1951
imp 1952 89
imp 1949 1953
imp 1954 89
imp 1955 89
imp 1928 1956
imp 1957 89
imp 1958 89
imp 1927 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 191
all 1965
all 1966
= 25 51
imp 1968 89
all 1969
imp 1970 89
imp 1399 191
imp 1218 191
= 1364 112
imp 1974 89
imp 1114 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 1413 17
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1219 1985
imp 1412 1986
imp 1987 89
imp 1980 1988
imp 1989 89
imp 1990 89
imp 1973 1991
imp 1992 89
imp 1993 89
imp 1972 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 1913
all 2000
imp 1971 2001
all 2002
all 2003
* 5 51
s 2005
+ 2006 1
= 2007 273
imp 2008 89
all 2009
imp 2010 89
+ 278 2005
= 127 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2018 89
imp 266 2019
imp 583 2020
all 2021
all 2022
* 371 5
s 2024
= 232 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 51
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
imp 2038 89
imp 2023 2039
imp 2040 89
imp 2041 89
imp 247 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
all 2050
imp 1735 191
imp 1737 191
imp 755 1755
all 2054
all 2055
imp 2056 849
imp 2057 89
imp 2058 89
imp 247 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 1043 1770
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
= 1783 112
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 1782 2079
imp 1781 2080
imp 2081 89
imp 2074 2082
imp 2083 89
imp 2084 89
imp 2053 2085
imp 2086 89
imp 2087 89
imp 2052 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1804 191
= 1364 584
imp 2095 89
imp 2067 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 1783 17
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 1827 2106
imp 1781 2107
imp 2108 89
imp 2101 2109
imp 2110 89
imp 2111 89
imp 2094 2112
imp 2113 89
imp 2114 89
imp 2052 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 104
imp 2093 2121
imp 1730 2122
all 2123
all 2124
all 2125
imp 1219 2126
all 2127
all 2128
all 2129
hyp
imp 1165 1512
all 2132
all 2133
imp 2134 1719
imp 2135 89
imp 2136 89
imp 247 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
+ 762 1
= 2146 51
imp 2147 89
all 2148
imp 2149 89
imp 2150 1218
* 112 584
= 2152 0
imp 2153 1218
v n13
* 5 2155
s 2156
+ 2157 1
= 2158 273
imp 2159 89
all 2160
imp 2161 89
+ 278 2156
= 127 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 266 2170
imp 1165 2171
all 2172
all 2173
imp 2174 1352
imp 2175 89
imp 2176 89
imp 247 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
* 127 591
= 64 2186
imp 2187 89
imp 2185 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
= 232 762
imp 2194 89
all 2195
imp 2196 89
imp 2153 89
* 762 1
= 2199 5
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2197 2205
imp 2206 89
imp 2193 2207
imp 2208 89
imp 2209 89
imp 2154 2210
imp 2211 89
imp 2212 89
imp 2151 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2150 1400
= 584 0
imp 2220 1400
imp 996 2171
all 2222
all 2223
imp 2224 1031
imp 2225 89
imp 2226 89
imp 247 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
= 64 591
imp 2236 89
imp 2235 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2220 89
imp 2243 2204
imp 2197 2244
imp 2245 89
imp 2242 2246
imp 2247 89
imp 2248 89
imp 2221 2249
imp 2250 89
imp 2251 89
imp 2219 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 1843
imp 2218 2258
imp 2145 2259
all 2260
all 2261
all 2262
imp 1219 2263
imp 1412 2264
imp 1758 1719
imp 2266 89
imp 2267 89
imp 247 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
+ 795 1
= 2277 51
imp 2278 89
all 2279
imp 2280 89
imp 2281 1218
v n14
* 5 2283
s 2284
+ 2285 1
= 2286 273
imp 2287 89
all 2288
imp 2289 89
+ 278 2284
= 127 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
imp 266 2298
imp 1165 2299
all 2300
all 2301
imp 2302 1352
imp 2303 89
imp 2304 89
imp 247 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 1772
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
= 232 795
imp 2319 89
all 2320
imp 2321 89
* 795 1
= 2323 5
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 1782 2328
imp 2322 2329
imp 2330 89
imp 2318 2331
imp 2332 89
imp 2333 89
imp 1738 2334
imp 2335 89
imp 2336 89
imp 2282 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2281 1400
imp 996 2299
all 2344
all 2345
imp 2346 1031
imp 2347 89
imp 2348 89
imp 247 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 1821
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1827 2328
imp 2322 2363
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
imp 1805 2368
imp 2369 89
imp 2370 89
imp 2343 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 1843
imp 2342 2377
imp 2276 2378
all 2379
all 2380
all 2381
imp 1705 2382
imp 1233 2383
all 2384
spec 1853 17 2131
spec 2385 5 2386
spec 2265 1 2387
mp 1465 2388 2131
mp 1705 2389 2131
mp 1849 2131 2390
imp 2150 191
imp 2153 191
imp 755 2171
all 2394
all 2395
imp 2396 849
imp 2397 89
imp 2398 89
imp 247 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
= 1043 2186
imp 2408 89
imp 2407 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
= 2199 112
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2198 2419
imp 2197 2420
imp 2421 89
imp 2414 2422
imp 2423 89
imp 2424 89
imp 2393 2425
imp 2426 89
imp 2427 89
imp 2392 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2220 191
= 1364 591
imp 2435 89
imp 2407 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 2199 17
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2243 2446
imp 2197 2447
imp 2448 89
imp 2441 2449
imp 2450 89
imp 2451 89
imp 2434 2452
imp 2453 89
imp 2454 89
imp 2392 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 104
imp 2433 2461
imp 2145 2462
all 2463
all 2464
all 2465
imp 1372 2466
imp 2281 191
imp 755 2299
all 2469
all 2470
imp 2471 849
imp 2472 89
imp 2473 89
imp 247 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 2069
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
= 2323 112
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 1782 2492
imp 2322 2493
imp 2494 89
imp 2487 2495
imp 2496 89
imp 2497 89
imp 2053 2498
imp 2499 89
imp 2500 89
imp 2468 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2482 2096
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 2323 17
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 1827 2516
imp 2322 2517
imp 2518 89
imp 2511 2519
imp 2520 89
imp 2521 89
imp 2094 2522
imp 2523 89
imp 2524 89
imp 2468 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 104
imp 2506 2531
imp 2276 2532
all 2533
all 2534
all 2535
imp 1538 2536
all 2537
spec 2129 17 2131
spec 2538 5 2539
spec 2467 1 2540
= 0 17
= 0 1
imp 2543 89
imp 317 2544
spec 189 0 2131
spec 2545 17 2546
= 304 231
imp 2548 89
all 2549
imp 2550 89
= 232 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 317
imp 2551 2556
imp 108 317
imp 313 2558
all 2559
spec 125 51 2131
spec 2560 231 2561
spec 2557 17 2562
spec 102 51 2131
mp 2551 2563 2564
mp 1465 2565 2131
mp 565 2547 2566
= 1 112
refl 17
law 2569
subst 2568 17 0 2131 2570
mp 2542 2567 2571
intro 2572
mp 1219 2541 2573
mp 2126 2391 2574
intro 2575
intro 2576
intro 2577
gen 2578
gen 2579
gen 2580
intro 2581
= 267 51
imp 2583 89
= 1770 0
imp 2585 191
* 267 591
= 1636 2587
imp 2588 89
imp 2407 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2585 89
= 2199 127
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2595 2600
imp 2197 2601
imp 2602 89
imp 2594 2603
imp 2604 89
imp 2605 89
imp 2586 2606
imp 2607 89
imp 2608 89
imp 2392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
= 2587 0
imp 2615 191
* 584 762
= 1364 2617
imp 2618 89
imp 2482 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2615 89
imp 2625 2516
imp 2322 2626
imp 2627 89
imp 2624 2628
imp 2629 89
imp 2630 89
imp 2616 2631
imp 2632 89
imp 2633 89
imp 2468 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 1607
+ 1 127
= 2641 0
imp 1735 2642
imp 1737 2642
+ 584 1234
= 169 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 1755
all 2650
all 2651
+ 127 762
s 2653
* 2654 5
s 2655
= 737 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 112
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2652 2670
imp 2671 89
imp 2672 89
imp 247 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 1364 1770
imp 2682 89
imp 2681 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 1782 2106
imp 1781 2689
imp 2690 89
imp 2688 2691
imp 2692 89
imp 2693 89
imp 2644 2694
imp 2695 89
imp 2696 89
imp 2643 2697
imp 2698 89
+ 5 267
= 2700 0
imp 2150 2701
imp 2585 2701
+ 591 1496
= 169 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 2171
all 2709
all 2710
+ 267 795
s 2712
* 2713 5
s 2714
= 737 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 112
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 89
imp 2711 2729
imp 2730 89
imp 2731 89
imp 247 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 64 2587
imp 2741 89
imp 2740 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2595 2204
imp 2197 2748
imp 2749 89
imp 2747 2750
imp 2751 89
imp 2752 89
imp 2703 2753
imp 2754 89
imp 2755 89
imp 2702 2756
imp 2757 89
+ 1234 1
= 2759 51
imp 2760 89
all 2761
imp 2762 89
imp 2763 191
= 2617 0
imp 2765 191
v n15
* 5 2767
s 2768
+ 2769 1
= 2770 273
imp 2771 89
all 2772
imp 2773 89
+ 278 2768
= 127 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 266 2782
imp 755 2783
all 2784
all 2785
imp 2786 849
imp 2787 89
imp 2788 89
imp 247 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 591 795
= 1364 2798
imp 2799 89
imp 2797 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 232 1234
imp 2806 89
all 2807
imp 2808 89
imp 2765 89
* 1234 1
= 2811 17
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2809 2817
imp 2818 89
imp 2805 2819
imp 2820 89
imp 2821 89
imp 2766 2822
imp 2823 89
imp 2824 89
imp 2764 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 1913
all 2831
imp 2758 2832
imp 2615 1400
= 64 2617
imp 2835 89
imp 2357 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2625 2328
imp 2322 2842
imp 2843 89
imp 2841 2844
imp 2845 89
imp 2846 89
imp 2834 2847
imp 2848 89
imp 2849 89
imp 2343 2850
imp 2851 89
+ 1496 1
= 2853 51
imp 2854 89
all 2855
imp 2856 89
imp 2857 191
= 2798 0
imp 2859 191
v n16
* 5 2861
s 2862
+ 2863 1
= 2864 273
imp 2865 89
all 2866
imp 2867 89
+ 278 2862
= 127 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 266 2876
imp 755 2877
all 2878
all 2879
imp 2880 849
imp 2881 89
imp 2882 89
imp 247 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
* 762 1234
= 1364 2892
imp 2893 89
imp 2891 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
= 232 1496
imp 2900 89
all 2901
imp 2902 89
imp 2859 89
* 1496 1
= 2905 17
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2903 2911
imp 2912 89
imp 2899 2913
imp 2914 89
imp 2915 89
imp 2860 2916
imp 2917 89
imp 2918 89
imp 2858 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 1913
all 2925
imp 2852 2926
all 2927
imp 2763 1400
imp 996 2783
all 2930
all 2931
imp 2932 1031
imp 2933 89
imp 2934 89
imp 247 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 1403
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 2811 5
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 1219 2953
imp 2809 2954
imp 2955 89
imp 2948 2956
imp 2957 89
imp 2958 89
imp 1402 2959
imp 2960 89
imp 2961 89
imp 2929 2962
imp 2963 89
+ 1739 1
= 2965 51
imp 2966 89
all 2967
imp 2968 89
imp 2969 191
v n17
* 5 2971
s 2972
+ 2973 1
= 2974 273
imp 2975 89
all 2976
imp 2977 89
+ 278 2972
= 127 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
imp 266 2986
imp 755 2987
all 2988
all 2989
imp 2990 849
imp 2991 89
imp 2992 89
imp 247 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 1888
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
= 232 1739
imp 3007 89
all 3008
imp 3009 89
* 1739 1
= 3011 17
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 1538 3016
imp 3010 3017
imp 3018 89
imp 3006 3019
imp 3020 89
imp 3021 89
imp 1872 3022
imp 3023 89
imp 3024 89
imp 2970 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 1913
all 3031
imp 2964 3032
all 3033
all 3034
spec 1919 584 2131
spec 3035 869 3036
spec 2928 2641 3037
spec 2833 5 3038
+ 861 1
= 3040 1283
imp 3041 89
all 3042
imp 3043 89
+ 1288 584
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3044 3050
imp 3051 89
imp 3052 89
imp 1515 3053
imp 3054 89
imp 3055 89
imp 247 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
= 1043 591
imp 3065 89
imp 2235 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 2243 2419
imp 2197 3072
imp 3073 89
imp 3071 3074
imp 3075 89
imp 3076 89
imp 2221 3077
imp 3078 89
imp 3079 89
imp 2219 3080
imp 3081 89
= 169 1234
imp 3083 89
all 3084
imp 3085 89
imp 3086 1755
all 3087
all 3088
s 762
* 3090 5
s 3091
= 737 3092
imp 3093 89
all 3094
imp 3095 89
* 1 3092
+ 3097 112
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
imp 3105 89
imp 3089 3106
imp 3107 89
imp 3108 89
imp 247 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
* 1 584
= 3118 0
imp 3119 2701
= 1043 830
imp 3121 89
imp 2740 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3119 89
imp 3128 2419
imp 2197 3129
imp 3130 89
imp 3127 3131
imp 3132 89
imp 3133 89
imp 3120 3134
imp 3135 89
imp 3136 89
imp 2702 3137
imp 3138 89
imp 3117 3139
imp 3082 3140
imp 2243 3141
imp 2197 3142
= 591 0
imp 3144 89
imp 3144 1218
= 1636 762
imp 3147 89
imp 2313 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 2323 127
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3145 3158
imp 2322 3159
imp 3160 89
imp 3153 3161
imp 3162 89
imp 3163 89
imp 3146 3164
imp 3165 89
imp 3166 89
imp 2282 3167
imp 3168 89
= 18 0
imp 2281 3170
* 1 591
= 3172 0
imp 3173 3170
+ 762 591
= 169 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 2299
all 3180
all 3181
+ 584 267
s 3183
* 3184 5
s 3185
= 737 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 112
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
imp 3199 89
imp 3182 3200
imp 3201 89
imp 3202 89
imp 247 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
= 1636 997
imp 3212 89
imp 3211 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3173 89
imp 3219 3158
imp 2322 3220
imp 3221 89
imp 3218 3222
imp 3223 89
imp 3224 89
imp 3174 3225
imp 3226 89
imp 3227 89
imp 3171 3228
imp 3229 89
imp 2407 3230
imp 3169 3231
imp 3145 3232
imp 2322 3233
all 3234
= 762 0
imp 3236 89
imp 2763 1335
imp 3236 1335
imp 1277 2783
all 3240
all 3241
imp 3242 1297
imp 3243 89
imp 3244 89
imp 247 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
= 1043 795
imp 3254 89
imp 3253 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
= 2811 112
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3237 3265
imp 2809 3266
imp 3267 89
imp 3260 3268
imp 3269 89
imp 3270 89
imp 3239 3271
imp 3272 89
imp 3273 89
imp 3238 3274
imp 3275 89
imp 2763 1634
* 1 762
= 3278 0
imp 3279 1634
imp 1643 2783
all 3281
all 3282
imp 3283 1664
imp 3284 89
imp 3285 89
imp 247 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 1043 1085
imp 3295 89
imp 3294 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3279 89
imp 3302 3265
imp 2809 3303
imp 3304 89
imp 3301 3305
imp 3306 89
imp 3307 89
imp 3280 3308
imp 3309 89
imp 3310 89
imp 3277 3311
imp 3312 89
imp 2482 3313
imp 3276 3314
imp 3237 3315
imp 2809 3316
all 3317
all 3318
= 795 0
imp 3320 89
imp 2857 1335
imp 3320 1335
imp 1277 2877
all 3324
all 3325
imp 3326 1297
imp 3327 89
imp 3328 89
imp 247 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 1043 1234
imp 3338 89
imp 3337 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 2905 112
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3321 3349
imp 2903 3350
imp 3351 89
imp 3344 3352
imp 3353 89
imp 3354 89
imp 3323 3355
imp 3356 89
imp 3357 89
imp 3322 3358
imp 3359 89
imp 2857 1634
* 1 795
= 3362 0
imp 3363 1634
imp 1643 2877
all 3365
all 3366
imp 3367 1664
imp 3368 89
imp 3369 89
imp 247 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
= 1043 1235
imp 3379 89
imp 3378 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3363 89
imp 3386 3349
imp 2903 3387
imp 3388 89
imp 3385 3389
imp 3390 89
imp 3391 89
imp 3364 3392
imp 3393 89
imp 3394 89
imp 3361 3395
imp 3396 89
imp 2797 3397
imp 3360 3398
imp 3321 3399
imp 2903 3400
all 3401
all 3402
all 3403
imp 2969 1335
imp 1277 2987
all 3406
all 3407
imp 3408 1297
imp 3409 89
imp 3410 89
imp 247 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 1528
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 3011 112
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 1538 3429
imp 3010 3430
imp 3431 89
imp 3424 3432
imp 3433 89
imp 3434 89
imp 1495 3435
imp 3436 89
imp 3437 89
imp 3405 3438
imp 3439 89
imp 2969 1634
imp 1643 2987
all 3442
all 3443
imp 3444 1664
imp 3445 89
imp 3446 89
imp 247 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 1677
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 1683 3429
imp 3010 3461
imp 3462 89
imp 3460 3463
imp 3464 89
imp 3465 89
imp 1638 3466
imp 3467 89
imp 3468 89
imp 3441 3469
imp 3470 89
imp 2891 3471
imp 3440 3472
imp 1538 3473
imp 3010 3474
all 3475
all 3476
all 3477
all 3478
spec 1703 584 2131
spec 3479 267 3480
spec 3404 1 3481
spec 3319 5 3482
spec 3235 127 3483
spec 3143 112 3484
= 51 584
imp 3486 89
= 304 591
imp 3488 89
all 3489
imp 3490 89
= 51 1
imp 3492 89
imp 3493 2555
imp 317 3494
spec 210 51 2131
spec 3495 584 3496
= 0 584
imp 3498 89
= 2 591
imp 3500 89
all 3501
imp 3502 89
imp 2544 317
imp 97 3504
spec 210 0 2131
spec 3505 584 3506
spec 97 584 2131
mp 3503 3507 3508
refl 0
law 3510
subst 191 0 584 2131 3511
mp 2220 2131 3512
intro 3513
mp 3499 3509 3514
mp 3491 3497 3515
= 584 51
refl 51
law 3518
subst 965 51 584 2131 3519
mp 3517 2131 3520
intro 3521
mp 3487 3516 3522
mp 1781 3485 3523
mp 1827 3524 2131
mp 2117 3525 2131
mp 3064 3526 2131
mp 2699 3039 3527
spec 2640 17 3528
mp 2614 3529 2131
mp 37 2131 3530
intro 3531
gen 3532
mp 2119 2131 3533
intro 3534
dne 3535
mp 104 2131 3536
intro 3537
imp 2067 1944
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 1466 2106
imp 1781 3544
imp 3545 89
imp 3543 3546
imp 3547 89
imp 3548 89
imp 1928 3549
imp 3550 89
imp 3551 89
imp 2052 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 2407 1944
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 1466 2446
imp 2197 3563
imp 3564 89
imp 3562 3565
imp 3566 89
imp 3567 89
imp 1928 3568
imp 3569 89
imp 3570 89
imp 2392 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 191
spec 1966 267 2131
spec 3577 1 3578
imp 1400 191
= 1043 17
imp 3581 89
imp 2407 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 1705 2419
imp 2197 3588
imp 3589 89
imp 3587 3590
imp 3591 89
imp 3592 89
imp 3580 3593
imp 3594 89
imp 3595 89
imp 2392 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
subst 3601 127 0 2131 2131
mp 3557 3579 3602
refl 1
law 3604
subst 1913 1 0 3603 3605
= 1043 0
imp 3607 89
imp 2067 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 1466 2079
imp 1781 3614
imp 3615 89
imp 3613 3616
imp 3617 89
imp 3618 89
imp 1928 3619
imp 3620 89
imp 3621 89
imp 2052 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
spec 3577 5 3578
= 1636 17
imp 3629 89
imp 2407 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 1705 2600
imp 2197 3636
imp 3637 89
imp 3635 3638
imp 3639 89
imp 3640 89
imp 3580 3641
imp 3642 89
imp 3643 89
imp 2392 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
* 17 127
= 326 0
= 1 267
refl 127
law 3653
subst 3652 127 0 2131 3654
mul0 17
law 3656
subst 3651 0 127 3655 3657
subst 3649 3650 0 3658 2131
mp 3627 3628 3659
subst 1862 0 1 3606 3660
mp 104 2131 3661
intro 3662
mp 1538 3538 3663
intro 3664
dne 3665
mp 104 2131 3666
intro 3667
= 869 1
imp 2460 3652
imp 2482 1975
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 1219 2516
imp 2322 3676
imp 3677 89
imp 3675 3678
imp 3679 89
imp 3680 89
imp 1973 3681
imp 3682 89
imp 3683 89
imp 2468 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 1913
all 3690
imp 1735 3691
spec 2003 267 2131
spec 3692 127 3693
= 584 1
= 1731 5
imp 3696 89
all 3697
imp 3698 89
imp 3695 3699
spec 110 267 2131
spec 3700 51 3701
mp 2583 3702 2131
mp 1492 3694 3703
spec 3670 1 3704
mp 2120 3705 2131
subst 1913 1 127 3706 3605
* 1 267
= 3708 267
= 232 1170
imp 3710 89
all 3711
imp 3712 89
+ 1175 51
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 1339 3722
imp 3723 89
imp 3724 89
imp 247 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
= 112 1
imp 1526 3734
imp 3064 3735
= 634 3092
imp 3737 89
all 3738
imp 3739 89
+ 3097 127
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 3748 89
imp 3089 3749
imp 3750 89
imp 3751 89
imp 247 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3117 104
imp 3760 3761
all 3762
imp 2224 1067
imp 3764 89
imp 3765 89
imp 247 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 2235 104
imp 3774 3775
all 3776
all 3777
spec 1083 267 2131
spec 3778 112 3779
spec 3763 17 3780
spec 3736 51 3781
mp 1730 3782 2131
imp 1277 287
all 3784
all 3785
= 232 1283
imp 3787 89
all 3788
imp 3789 89
+ 1288 51
= 17 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 3798 89
imp 3786 3799
imp 3800 89
imp 3801 89
imp 247 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
= 1 584
refl 267
law 3812
subst 3811 267 51 2131 3813
spec 2050 112 2131
subst 3810 51 267 3814 3815
mp 3733 3783 3816
subst 2568 17 51 3817 2570
spec 56 127 2131
subst 3709 51 17 3818 3819
subst 3669 127 1 3707 3820
= 1364 2587
imp 3822 89
imp 2407 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 2595 2446
imp 2197 3829
imp 3830 89
imp 3828 3831
imp 3832 89
imp 3833 89
imp 2586 3834
imp 3835 89
imp 3836 89
imp 2392 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
= 1 869
imp 3842 3843
spec 3692 3650 3693
mp 1492 3845 3703
spec 3844 5 3846
mp 2093 3847 2131
subst 1862 3650 1 3821 3848
mp 104 2131 3849
intro 3850
mp 2584 3668 3851
intro 3852
dne 3853
intro 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
intro 3860
gen 3861
gen 3862
gen 3863
mp 2130 2582 3864
intro 3865
= 169 635
imp 3867 89
all 3868
imp 3869 89
imp 3870 2020
all 3871
all 3872
s 371
* 3874 5
s 3875
= 232 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 51
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 3892 89
imp 247 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 2050 3901
all 3902
imp 251 2020
all 3904
all 3905
imp 3906 291
imp 3907 89
imp 3908 89
imp 247 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
ind 2050
spec 302 51 2131
mp 3917 3918 3919
imp 865 2020
all 3921
all 3922
imp 3923 981
imp 3924 89
imp 3925 89
imp 247 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
* 51 51
spec 56 51 2131
imp 755 2020
all 3937
all 3938
imp 3939 849
imp 3940 89
imp 3941 89
imp 247 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
* 112 51
s 3951
+ 3952 1
= 3953 874
imp 3954 89
all 3955
imp 3956 89
+ 879 3951
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
imp 3923 3966
imp 3967 89
imp 3968 89
imp 247 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3950 3977
all 3978
spec 902 51 2131
spec 3979 1 3980
spec 3978 51 3981
mp 2050 3982 2131
subst 3934 3935 51 3936 3983
intro 3984
gen 3985
mp 3903 3920 3986
mp 2051 3866 3987
intro 3988
= 5 17
imp 1333 1400
imp 1335 1400
= 64 127
imp 3993 89
imp 1264 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 1372 1273
imp 1233 4000
imp 4001 89
imp 3999 4002
imp 4003 89
imp 4004 89
imp 3992 4005
imp 4006 89
imp 4007 89
imp 3991 4008
imp 4009 89
imp 1400 2568
imp 4010 4011
= 1 127
imp 1400 4013
imp 1594 4014
all 4015
imp 1819 1403
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 1219 1788
imp 1781 4022
imp 4023 89
imp 4021 4024
imp 4025 89
imp 4026 89
imp 1402 4027
imp 4028 89
imp 4029 89
imp 1803 4030
imp 4031 89
imp 4032 1921
all 4033
all 4034
spec 1925 112 2131
spec 4035 17 4036
spec 4016 1 4037
spec 4012 5 4038
mp 1996 4039 2131
imp 4010 3991
imp 1594 1556
all 4042
imp 4032 1803
all 4044
all 4045
spec 1486 112 2131
spec 4046 17 4047
spec 4043 1 4048
spec 4041 5 4049
mp 1996 4050 2131
mp 1399 4051 2131
mp 191 4040 4052
mp 3990 2131 4053
intro 4054
gen 4055
mp 1998 2131 4056
intro 4057
dne 4058
intro 4059
gen 4060
intro 4061
gen 4062
gen 4063
mp 2004 3989 4064
intro 4065
imp 1209 1456
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 1466 1418
imp 1412 4072
imp 4073 89
imp 4071 4074
imp 4075 89
imp 4076 89
imp 1454 4077
imp 4078 89
imp 4079 89
imp 1401 4080
imp 4081 89
imp 4082 3580
imp 1264 1456
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 1466 1273
imp 1233 4089
imp 4090 89
imp 4088 4091
imp 4092 89
imp 4093 89
imp 1454 4094
imp 4095 89
imp 4096 89
imp 3991 4097
imp 4098 89
imp 4099 3580
all 4100
imp 1571 1403
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 1219 1583
imp 1537 4107
imp 4108 89
imp 4106 4109
imp 4110 89
imp 4111 89
imp 1402 4112
imp 4113 89
imp 4114 89
imp 1556 4115
imp 4116 89
imp 4117 1921
all 4118
all 4119
spec 1925 17 2131
spec 4120 0 4121
spec 4101 1 4122
spec 4083 5 4123
mp 1961 4124 2131
imp 4082 1400
imp 4099 1400
all 4127
spec 1481 17 2131
spec 4128 1 4129
spec 4126 5 4130
mp 1961 4131 2131
mp 191 4125 4132
mp 1400 2131 4133
intro 4134
gen 4135
mp 1963 2131 4136
intro 4137
dne 4138
intro 4139
gen 4140
gen 4141
mp 1967 4066 4142
intro 4143
= 232 738
imp 4145 89
all 4146
imp 4147 89
+ 743 51
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4148 4154
imp 4155 89
imp 4156 89
imp 1931 4157
imp 4158 89
imp 4159 89
imp 247 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 1526 1888
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 1901
imp 4174 89
imp 4175 89
imp 1495 4176
imp 4177 89
imp 4178 89
imp 1493 4179
imp 4180 89
imp 1363 3993
imp 4181 4182
all 4183
imp 1804 1218
imp 1769 2096
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 2109
imp 4191 89
imp 4192 89
imp 4185 4193
imp 4194 89
imp 4195 89
imp 1736 4196
imp 4197 89
imp 1571 1572
imp 4198 4199
all 4200
all 4201
imp 2185 1366
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 1372 2446
imp 2197 4208
imp 4209 89
imp 4207 4210
imp 4211 89
imp 4212 89
imp 1336 4213
imp 4214 89
imp 4215 89
imp 2151 4216
imp 4217 89
imp 1819 1265
imp 4218 4219
all 4220
all 4221
all 4222
spec 1394 112 2131
spec 4223 17 4224
spec 4202 5 4225
spec 4184 1 4226
spec 1390 51 4227
mp 1429 4228 2131
imp 583 1100
all 4230
all 4231
imp 4232 2039
imp 4233 89
imp 4234 89
imp 247 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
refl 5
law 4244
subst 1607 5 0 2131 4245
spec 302 112 2131
subst 4243 0 5 4246 4247
mp 4168 4229 4248
= 1 233
spec 56 1 2131
refl 55
law 4252
subst 4250 55 1 4251 4253
subst 104 55 17 4249 4254
intro 4255
intro 4256
gen 4257
gen 4258
gen 4259
gen 4260
mp 1926 4144 4261
intro 4262
= 1043 584
imp 4264 89
imp 1819 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 1827 2079
imp 1781 4271
imp 4272 89
imp 4270 4273
imp 4274 89
imp 4275 89
imp 1805 4276
imp 4277 89
imp 4278 89
imp 1803 4279
imp 4280 89
imp 1735 1494
imp 1804 1494
imp 3117 1821
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 1830
imp 4289 89
imp 4290 89
imp 4283 4291
imp 4292 89
imp 4293 89
imp 4282 4294
imp 4295 89
imp 4296 1862
imp 4281 4297
imp 2220 1218
= 1636 591
imp 4300 89
imp 2185 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 2243 2600
imp 2197 4307
imp 4308 89
imp 4306 4309
imp 4310 89
imp 4311 89
imp 4299 4312
imp 4313 89
imp 4314 89
imp 2151 4315
imp 4316 89
imp 2254 3734
imp 4317 4318
all 4319
imp 2281 1335
imp 3144 1335
imp 1277 2299
all 4323
all 4324
imp 4325 1297
imp 4326 89
imp 4327 89
imp 247 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
= 1043 762
imp 4337 89
imp 4336 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 3145 2492
imp 2322 4344
imp 4345 89
imp 4343 4346
imp 4347 89
imp 4348 89
imp 4322 4349
imp 4350 89
imp 4351 89
imp 4321 4352
imp 4353 89
imp 3144 1400
= 64 762
imp 4356 89
imp 2357 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 3145 2328
imp 2322 4363
imp 4364 89
imp 4362 4365
imp 4366 89
imp 4367 89
imp 4355 4368
imp 4369 89
imp 4370 89
imp 2343 4371
imp 4372 89
imp 4373 1862
imp 4354 4374
all 4375
all 4376
imp 3236 1400
= 64 795
imp 4379 89
imp 2943 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 3237 2953
imp 2809 4386
imp 4387 89
imp 4385 4388
imp 4389 89
imp 4390 89
imp 4378 4391
imp 4392 89
imp 4393 89
imp 2929 4394
imp 4395 89
imp 4396 1862
imp 3276 4397
all 4398
all 4399
all 4400
imp 3337 1528
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 1538 3349
imp 2903 4407
imp 4408 89
imp 4406 4409
imp 4410 89
imp 4411 89
imp 1495 4412
imp 4413 89
imp 4414 89
imp 3322 4415
imp 4416 89
imp 2857 1400
imp 996 2877
all 4419
all 4420
imp 4421 1031
imp 4422 89
imp 4423 89
imp 247 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 1573
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 2905 5
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 1538 4442
imp 2903 4443
imp 4444 89
imp 4437 4445
imp 4446 89
imp 4447 89
imp 1557 4448
imp 4449 89
imp 4450 89
imp 4418 4451
imp 4452 89
imp 4453 1862
imp 4417 4454
all 4455
all 4456
all 4457
all 4458
spec 1869 267 2131
spec 4459 127 4460
spec 4401 1 4461
spec 4377 5 4462
spec 4320 112 4463
spec 4298 17 4464
mp 1909 4465 2131
mp 1555 4466 2131
mp 3990 2131 4467
intro 4468
gen 4469
mp 1911 2131 4470
intro 4471
dne 4472
intro 4473
gen 4474
intro 4475
gen 4476
gen 4477
gen 4478
gen 4479
mp 1920 4263 4480
intro 4481
imp 1526 89
all 4483
imp 2067 89
all 4485
imp 4486 89
spec 907 267 2131
spec 4487 112 4488
spec 198 1 2131
spec 2545 1 2546
= 1636 584
imp 4492 89
imp 3117 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 1783 127
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 1827 4503
imp 1781 4504
imp 4505 89
imp 4498 4506
imp 4507 89
imp 4508 89
imp 4283 4509
imp 4510 89
imp 4511 89
imp 4282 4512
imp 4513 89
imp 2150 1804
imp 2220 1804
= 169 1496
imp 4517 89
all 4518
imp 4519 89
imp 4520 2171
all 4521
all 4522
s 795
* 4524 5
s 4525
= 737 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 112
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
imp 4523 4540
imp 4541 89
imp 4542 89
imp 247 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
= 3708 591
imp 4552 89
imp 4551 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
= 2199 267
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 2243 4563
imp 2197 4564
imp 4565 89
imp 4558 4566
imp 4567 89
imp 4568 89
imp 4516 4569
imp 4570 89
imp 4571 89
imp 4515 4572
imp 4573 89
imp 3117 317
imp 4574 4575
imp 2281 2220
imp 3144 2220
= 169 1739
imp 4579 89
all 4580
imp 4581 89
imp 4582 2299
all 4583
all 4584
s 1234
* 4586 5
s 4587
= 737 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 112
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4585 4602
imp 4603 89
imp 4604 89
imp 247 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
= 1364 762
imp 4614 89
imp 4613 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 3145 2516
imp 2322 4621
imp 4622 89
imp 4620 4623
imp 4624 89
imp 4625 89
imp 4578 4626
imp 4627 89
imp 4628 89
imp 4577 4629
imp 4630 89
imp 4551 317
imp 4631 4632
all 4633
imp 2763 1218
imp 3236 1218
imp 1165 2783
all 4637
all 4638
imp 4639 1352
imp 4640 89
imp 4641 89
imp 247 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 1364 795
imp 4651 89
imp 4650 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 3237 2816
imp 2809 4658
imp 4659 89
imp 4657 4660
imp 4661 89
imp 4662 89
imp 4636 4663
imp 4664 89
imp 4665 89
imp 4635 4666
imp 4667 89
imp 2357 317
imp 4668 4669
all 4670
all 4671
imp 2857 1218
imp 1165 2877
all 4674
all 4675
imp 4676 1352
imp 4677 89
imp 4678 89
imp 247 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 1366
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 1372 2910
imp 2903 4693
imp 4694 89
imp 4692 4695
imp 4696 89
imp 4697 89
imp 1336 4698
imp 4699 89
imp 4700 89
imp 4673 4701
imp 4702 89
imp 2943 317
imp 4703 4704
all 4705
all 4706
all 4707
spec 1860 584 2131
spec 4708 267 4709
spec 4672 127 4710
spec 4634 112 4711
spec 4576 1 4712
mp 4514 4713 2131
mp 1526 4714 2131
mp 317 4491 4715
subst 1913 1 0 2131 3605
mp 2543 4716 4717
intro 4718
mp 192 4490 4719
= 127 17
* 127 193
= 4722 220
* 267 193
* 112 193
= 4724 4725
= 267 112
imp 4726 4727
* 584 193
= 4729 221
= 584 5
imp 4730 4731
all 4732
spec 229 127 2131
spec 4733 17 4734
spec 4728 1 4735
= 1268 326
* 267 17
= 4738 1
* 5 127
* 17 267
= 4741 1
= 591 1
* 5 17
= 1 421
= 326 1043
spec 66 17 2131
spec 4746 5 4747
refl 69
law 4749
subst 4745 69 4744 4748 4750
* 17 112
= 1 4752
imp 1758 1184
imp 4754 89
imp 4755 89
imp 247 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 2150 1335
imp 2220 1335
imp 1277 2171
all 4767
all 4768
imp 4769 1297
imp 4770 89
imp 4771 89
imp 247 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 3066
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 3074
imp 4786 89
imp 4787 89
imp 4766 4788
imp 4789 89
imp 4790 89
imp 4765 4791
imp 4792 89
imp 2281 1494
imp 3144 1494
imp 3086 2299
all 4796
all 4797
imp 4798 3106
imp 4799 89
imp 4800 89
imp 247 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 3148
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 3161
imp 4815 89
imp 4816 89
imp 4795 4817
imp 4818 89
imp 4819 89
imp 4794 4820
imp 4821 89
imp 4780 3065
imp 4822 4823
imp 2763 1804
imp 3236 1804
imp 4520 2783
all 4827
all 4828
imp 4829 4540
imp 4830 89
imp 4831 89
imp 247 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 4652
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 4660
imp 4846 89
imp 4847 89
imp 4826 4848
imp 4849 89
imp 4850 89
imp 4825 4851
imp 4852 89
imp 4809 4356
imp 4853 4854
all 4855
imp 3320 1218
= 1364 1234
imp 4858 89
imp 4687 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 3321 2910
imp 2903 4865
imp 4866 89
imp 4864 4867
imp 4868 89
imp 4869 89
imp 4857 4870
imp 4871 89
imp 4872 89
imp 4673 4873
imp 4874 89
imp 2943 4379
imp 4875 4876
all 4877
all 4878
imp 2969 1218
imp 1165 2987
all 4881
all 4882
imp 4883 1352
imp 4884 89
imp 4885 89
imp 247 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 1366
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 1372 3016
imp 3010 4900
imp 4901 89
imp 4899 4902
imp 4903 89
imp 4904 89
imp 1336 4905
imp 4906 89
imp 4907 89
imp 4880 4908
imp 4909 89
imp 4432 1265
imp 4910 4911
all 4912
all 4913
all 4914
spec 1394 591 2131
spec 4915 584 4916
spec 4879 112 4917
spec 4856 17 4918
spec 4824 5 4919
mp 4793 4920 2131
imp 583 2171
all 4922
all 4923
= 1706 2025
imp 4925 89
all 4926
imp 4927 89
+ 2030 267
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 4924 4937
imp 4938 89
imp 4939 89
imp 247 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 3118 762
imp 4949 89
imp 4613 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
= 2323 584
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 3145 4960
imp 2322 4961
imp 4962 89
imp 4955 4963
imp 4964 89
imp 4965 89
imp 4578 4966
imp 4967 89
imp 4968 89
imp 4577 4969
imp 4970 89
imp 4809 4357
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 4365
imp 4977 89
imp 4978 89
imp 4795 4979
imp 4980 89
imp 4981 89
imp 4794 4982
imp 4983 89
= 584 127
imp 4984 4985
imp 4971 4986
imp 2763 3144
imp 3236 3144
= 169 2155
imp 4990 89
all 4991
imp 4992 89
imp 4993 2783
all 4994
all 4995
s 1496
* 4997 5
s 4998
= 737 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 112
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
imp 5012 89
imp 4996 5013
imp 5014 89
imp 5015 89
imp 247 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
= 3172 795
imp 5025 89
imp 5024 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
= 2811 591
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 3237 5036
imp 2809 5037
imp 5038 89
imp 5031 5039
imp 5040 89
imp 5041 89
imp 4989 5042
imp 5043 89
imp 5044 89
imp 4988 5045
imp 5046 89
= 591 5
imp 4396 5048
imp 5047 5049
all 5050
imp 2857 3236
imp 3320 3236
= 169 2283
imp 5054 89
all 5055
imp 5056 89
imp 5057 2877
all 5058
all 5059
s 1739
* 5061 5
s 5062
= 737 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 112
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
imp 5076 89
imp 5060 5077
imp 5078 89
imp 5079 89
imp 247 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 3339
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 3352
imp 5094 89
imp 5095 89
imp 5053 5096
imp 5097 89
imp 5098 89
imp 5052 5099
imp 5100 89
imp 3320 1400
= 64 1234
imp 5103 89
imp 4432 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 3321 4442
imp 2903 5110
imp 5111 89
imp 5109 5112
imp 5113 89
imp 5114 89
imp 5102 5115
imp 5116 89
imp 5117 89
imp 4418 5118
imp 5119 89
= 762 5
imp 5120 5121
imp 5101 5122
all 5123
all 5124
= 1234 0
imp 5126 1335
= 1043 1496
imp 5128 89
imp 3419 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5126 89
imp 5135 3429
imp 3010 5136
imp 5137 89
imp 5134 5138
imp 5139 89
imp 5140 89
imp 5127 5141
imp 5142 89
imp 5143 89
imp 3405 5144
imp 5145 89
imp 2969 1400
imp 5126 1400
imp 996 2987
all 5149
all 5150
imp 5151 1031
imp 5152 89
imp 5153 89
imp 247 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 64 1496
imp 5163 89
imp 5162 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 3011 5
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5135 5174
imp 3010 5175
imp 5176 89
imp 5169 5177
imp 5178 89
imp 5179 89
imp 5148 5180
imp 5181 89
imp 5182 89
imp 5147 5183
imp 5184 89
imp 5185 1595
imp 5146 5186
all 5187
all 5188
all 5189
+ 2155 1
= 5191 51
imp 5192 89
all 5193
imp 5194 89
imp 5195 1335
v n18
* 5 5197
s 5198
+ 5199 1
= 5200 273
imp 5201 89
all 5202
imp 5203 89
+ 278 5198
= 127 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5204 5210
imp 5211 89
imp 266 5212
imp 1277 5213
all 5214
all 5215
imp 5216 1297
imp 5217 89
imp 5218 89
imp 247 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 1528
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 232 2155
imp 5233 89
all 5234
imp 5235 89
* 2155 1
= 5237 112
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 1538 5242
imp 5236 5243
imp 5244 89
imp 5232 5245
imp 5246 89
imp 5247 89
imp 1495 5248
imp 5249 89
imp 5250 89
imp 5196 5251
imp 5252 89
imp 5195 1400
imp 996 5213
all 5255
all 5256
imp 5257 1031
imp 5258 89
imp 5259 89
imp 247 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 1573
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
= 5237 5
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 1538 5278
imp 5236 5279
imp 5280 89
imp 5273 5281
imp 5282 89
imp 5283 89
imp 1557 5284
imp 5285 89
imp 5286 89
imp 5254 5287
imp 5288 89
imp 5289 1595
imp 5253 5290
all 5291
all 5292
all 5293
all 5294
spec 1602 591 2131
spec 5295 584 5296
spec 5190 267 5297
spec 5125 127 5298
spec 5051 112 5299
spec 4987 17 5300
mp 4574 5301 2131
mp 4793 5302 2131
subst 4948 267 112 5303 2131
mp 4764 4921 5304
refl 4744
law 5306
subst 4753 4744 584 5305 5307
subst 4743 4744 69 4751 5308
imp 4551 4552
imp 4971 5310
imp 5024 4652
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 4660
imp 5317 89
imp 5318 89
imp 4989 5319
imp 5320 89
imp 5321 89
imp 4988 5322
imp 5323 89
imp 4613 4356
imp 5324 5325
all 5326
spec 4879 267 4917
spec 5327 127 5328
spec 5311 5 5329
mp 4574 5330 2131
mp 3760 5331 2131
subst 4742 584 69 5309 5332
= 1268 3708
spec 66 127 2131
spec 5334 5 5335
subst 4739 4740 69 5333 5336
subst 4737 5 193 2131 5337
mp 4723 4736 5338
mp 4721 2131 5339
intro 5340
gen 5341
mp 196 4720 5342
intro 5343
dne 5344
mp 1595 2131 5345
intro 5346
gen 5347
mp 4484 4489 5348
intro 5349
dne 5350
intro 5351
intro 5352
gen 5353
gen 5354
gen 5355
gen 5356
gen 5357
gen 5358
mp 1870 4482 5359
intro 5360
imp 1363 317
imp 1886 317
all 5363
= 304 267
imp 5365 89
all 5366
imp 5367 89
spec 1618 127 2131
= 0 127
imp 5370 89
= 2 267
imp 5372 89
all 5373
imp 5374 89
spec 3505 127 3506
spec 97 127 2131
mp 5375 5376 5377
subst 191 0 127 2131 3511
mp 1494 2131 5379
intro 5380
mp 5371 5378 5381
mp 5368 5369 5382
spec 5364 17 5383
spec 5362 1 5384
mp 1209 5385 2131
mp 317 2131 5386
intro 5387
imp 251 1100
all 5389
all 5390
imp 5391 953
imp 5392 89
imp 5393 89
imp 247 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 251 1250
all 5403
all 5404
imp 5405 953
imp 5406 89
imp 5407 89
imp 247 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 965
spec 967 127 2131
spec 5417 1 5418
imp 583 1250
all 5420
all 5421
= 634 2025
imp 5423 89
all 5424
imp 5425 89
+ 2030 127
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 89
imp 5422 5435
imp 5436 89
imp 5437 89
imp 247 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 1526 1573
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 1586
imp 5452 89
imp 5453 89
imp 1495 5454
imp 5455 89
imp 5456 89
imp 1493 5457
imp 5458 89
imp 5459 1493
imp 1838 1803
all 5461
imp 2235 1403
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1219 2204
imp 2197 5468
imp 5469 89
imp 5467 5470
imp 5471 89
imp 5472 89
imp 1402 5473
imp 5474 89
imp 5475 89
imp 2219 5476
imp 5477 89
imp 5478 2219
all 5479
all 5480
spec 1486 127 2131
spec 5481 112 5482
spec 5462 17 5483
spec 5460 5 5484
mp 1388 5485 2131
= 8 51
imp 5487 89
all 5488
imp 5489 89
spec 97 51 2131
subst 5490 0 127 3655 5491
mp 1333 5486 5492
subst 5446 17 0 5493 2131
mp 5402 5419 5494
subst 1913 1 51 5495 3605
spec 308 0 2131
subst 317 51 1 5496 5497
mp 317 2131 5498
intro 5499
mp 1538 5388 5500
intro 5501
dne 5502
intro 5503
intro 5504
gen 5505
gen 5506
gen 5507
gen 5508
gen 5509
mp 1861 5361 5510
intro 5511
+ 5 127
= 17 5513
imp 2585 1335
imp 4780 2742
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 2750
imp 5521 89
imp 5522 89
imp 5515 5523
imp 5524 89
imp 5525 89
imp 4765 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 2852 89
all 5532
imp 5533 89
+ 17 267
= 1 5535
imp 5534 5536
= 5513 0
imp 1735 5538
imp 1737 5538
+ 591 1234
= 169 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 1755
all 5546
all 5547
+ 267 762
s 5549
* 5550 5
s 5551
= 737 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 112
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
imp 5565 89
imp 5548 5566
imp 5567 89
imp 5568 89
imp 247 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 1772
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 1791
imp 5583 89
imp 5584 89
imp 5540 5585
imp 5586 89
imp 5587 89
imp 5539 5588
imp 5589 89
= 5535 0
imp 2150 5591
imp 2585 5591
+ 762 1496
= 169 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 2171
all 5599
all 5600
+ 584 795
s 5602
* 5603 5
s 5604
= 737 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 112
= 17 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
imp 5618 89
imp 5601 5619
imp 5620 89
imp 5621 89
imp 247 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 2742
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 2750
imp 5636 89
imp 5637 89
imp 5593 5638
imp 5639 89
imp 5640 89
imp 5592 5641
imp 5642 89
imp 2765 1400
= 64 2798
imp 5645 89
imp 2943 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 2810 2953
imp 2809 5652
imp 5653 89
imp 5651 5654
imp 5655 89
imp 5656 89
imp 5644 5657
imp 5658 89
imp 5659 89
imp 2929 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
+ 112 584
= 1 5666
imp 5665 5667
all 5668
imp 5643 5669
imp 2859 1400
= 64 2892
imp 5672 89
imp 4432 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 2904 4442
imp 2903 5679
imp 5680 89
imp 5678 5681
imp 5682 89
imp 5683 89
imp 5671 5684
imp 5685 89
imp 5686 89
imp 4418 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 1607
all 5693
imp 2852 5694
all 5695
imp 5162 1573
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 1538 5174
imp 3010 5702
imp 5703 89
imp 5701 5704
imp 5705 89
imp 5706 89
imp 1557 5707
imp 5708 89
imp 5709 89
imp 5147 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 1607
all 5716
imp 2964 5717
all 5718
all 5719
spec 1613 584 2131
spec 5720 869 5721
spec 5696 5513 5722
spec 5670 1 5723
imp 2185 2436
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 2449
imp 5730 89
imp 5731 89
imp 4299 5732
imp 5733 89
imp 5734 89
imp 2151 5735
imp 5736 89
imp 3119 5591
= 1364 830
imp 5739 89
imp 5630 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 3128 2446
imp 2197 5746
imp 5747 89
imp 5745 5748
imp 5749 89
imp 5750 89
imp 5738 5751
imp 5752 89
imp 5753 89
imp 5592 5754
imp 5755 89
imp 3117 5756
imp 5737 5757
imp 2243 5758
imp 2197 5759
imp 2281 1634
imp 3173 1634
imp 1643 2299
all 5763
all 5764
imp 5765 1664
imp 5766 89
imp 5767 89
imp 247 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
= 1043 997
imp 5777 89
imp 5776 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 3219 2492
imp 2322 5784
imp 5785 89
imp 5783 5786
imp 5787 89
imp 5788 89
imp 5762 5789
imp 5790 89
imp 5791 89
imp 5761 5792
imp 5793 89
imp 2407 5794
imp 4354 5795
imp 3145 5796
imp 2322 5797
all 5798
imp 2763 1494
imp 3236 1494
imp 3086 2783
all 5802
all 5803
imp 5804 3106
imp 5805 89
imp 5806 89
imp 247 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 3255
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 3268
imp 5821 89
imp 5822 89
imp 5801 5823
imp 5824 89
imp 5825 89
imp 5800 5826
imp 5827 89
+ 127 5
= 5829 0
imp 2763 5830
imp 3279 5830
+ 1234 591
= 169 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 2783
all 5838
all 5839
+ 762 267
s 5841
* 5842 5
s 5843
= 737 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 112
= 17 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
imp 5857 89
imp 5840 5858
imp 5859 89
imp 5860 89
imp 247 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 3296
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 3305
imp 5875 89
imp 5876 89
imp 5832 5877
imp 5878 89
imp 5879 89
imp 5831 5880
imp 5881 89
imp 2482 5882
imp 5828 5883
imp 3237 5884
imp 2809 5885
all 5886
all 5887
spec 3404 5 3481
spec 5888 1 5889
spec 5799 127 5890
spec 5760 112 5891
mp 1781 5892 2131
mp 1827 5893 2131
mp 1838 5894 2131
mp 3064 5895 2131
mp 5590 5724 5896
spec 5537 17 5897
mp 5531 5898 2131
mp 5514 2131 5899
intro 5900
gen 5901
mp 1840 2131 5902
intro 5903
dne 5904
intro 5905
intro 5906
intro 5907
gen 5908
gen 5909
gen 5910
intro 5911
intro 5912
gen 5913
gen 5914
gen 5915
mp 1854 5512 5916
intro 5917
= 133 0
imp 1735 5919
= 268 0
imp 5921 5919
+ 1234 762
= 169 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 1755
all 5928
all 5929
s 1115
* 5931 5
s 5932
= 737 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 112
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5930 5947
imp 5948 89
imp 5949 89
imp 247 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
* 17 584
= 1636 5959
imp 5960 89
imp 5958 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5921 89
imp 5967 4503
imp 1781 5968
imp 5969 89
imp 5966 5970
imp 5971 89
imp 5972 89
imp 5922 5973
imp 5974 89
imp 5975 89
imp 5920 5976
imp 5977 89
= 232 51
imp 5979 89
all 5980
imp 5981 89
spec 181 51 2131
= 2146 5
imp 5984 89
all 5985
imp 5986 89
imp 5987 2555
imp 2197 5988
= 232 17
imp 5990 89
all 5991
imp 5992 89
imp 108 2555
imp 5993 5994
all 5995
spec 125 231 2131
spec 5996 584 5997
spec 5989 51 5998
mp 1781 5999 2131
mp 1735 6000 2131
mp 5982 5983 6001
intro 6002
dne 6003
intro 6004
mp 5920 2131 6005
= 0 268
= 304 5959
imp 6008 89
all 6009
imp 6010 89
spec 2545 268 2546
= 304 584
imp 6013 89
all 6014
imp 6015 89
= 304 148
imp 6017 89
all 6018
imp 6019 89
imp 317 6020
imp 565 6021
spec 324 5 2131
spec 6022 267 6023
imp 1560 1067
imp 6025 89
imp 6026 89
imp 247 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 1769 317
imp 2407 317
all 6037
spec 1618 584 2131
spec 2557 584 2562
mp 2551 6040 2564
mp 1781 6041 2131
mp 3491 6039 6042
spec 6038 17 6043
spec 6036 5 6044
mp 6035 6045 2131
mp 313 6024 6046
= 0 267
imp 6048 89
= 2 584
imp 6050 89
all 6051
imp 6052 89
spec 3505 267 3506
spec 97 267 2131
mp 6053 6054 6055
subst 191 0 267 2131 3511
mp 1804 2131 6057
intro 6058
mp 6049 6056 6059
mp 6016 6047 6060
mp 6011 6012 6061
= 1 5959
refl 268
law 6064
subst 6063 268 0 2131 6065
mp 6007 6062 6066
intro 6067
mp 5921 6068 2131
intro 6069
dne 6070
intro 6071
mp 5922 2131 6072
* 112 127
s 6074
+ 6075 1
= 6076 1650
imp 6077 89
all 6078
imp 6079 89
+ 1655 6074
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 89
imp 1646 6089
imp 6090 89
imp 6091 89
imp 247 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
* 64 112
= 6101 268
imp 6102 89
imp 6100 6103
imp 6104 89
spec 5964 64 2131
* 127 112
s 6107
+ 6108 1
= 6109 5933
imp 6110 89
all 6111
imp 6112 89
+ 5938 6107
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 6121 89
imp 5930 6122
imp 6123 89
imp 6124 89
imp 247 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 1769 6133
+ 1496 584
= 169 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 2171
all 6140
all 6141
+ 795 127
s 6143
* 6144 5
s 6145
= 1125 6146
imp 6147 89
all 6148
imp 6149 89
* 1 6146
+ 6151 1123
= 17 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
imp 6159 89
imp 6142 6160
imp 6161 89
imp 6162 89
imp 247 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 2407 6171
all 6172
+ 1739 584
= 169 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 2299
all 6179
all 6180
+ 1234 127
s 6182
* 6183 5
s 6184
= 1125 6185
imp 6186 89
all 6187
imp 6188 89
* 1 6185
+ 6190 1123
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6189 6196
imp 6197 89
imp 6198 89
imp 6181 6199
imp 6200 89
imp 6201 89
imp 247 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 2482 6210
all 6211
all 6212
imp 3117 6213
imp 1119 2783
all 6215
all 6216
imp 6217 1143
imp 6218 89
imp 6219 89
imp 247 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 2797 6228
all 6229
all 6230
imp 2407 6231
all 6232
spec 1160 584 2131
spec 6233 127 6234
spec 6214 1 6235
mp 1526 6236 2131
spec 6173 17 6237
spec 6134 5 6238
mp 6035 6239 2131
mp 6100 2131 6240
* 4744 127
= 6242 1
* 5 1043
* 17 4740
= 6245 70
refl 6244
law 6247
subst 6246 1043 267 2131 6248
* 5 112
* 1 6250
= 1 6245
= 6245 1
* 4744 1
* 5 70
= 6254 6255
spec 86 1 2131
spec 85 5 6257
spec 6256 112 6258
* 59 112
* 69 127
= 6261 1636
= 70 1364
spec 66 5 2131
spec 6263 1 6264
refl 6260
law 6266
subst 6262 59 64 6265 6267
= 1 6261
* 148 1
* 112 59
= 6270 6271
all 6272
spec 86 5 2131
spec 6273 1 6274
spec 84 112 6275
subst 6269 6260 6244 6276 6267
subst 6253 6260 6101 6268 6277
subst 6253 6101 6251 6259 6278
subst 6252 6244 6251 6279 6248
subst 6243 6251 6244 6280 6259
subst 6243 6244 268 6249 6281
mp 6102 6241 6282
intro 6283
mp 6105 6106 6284
intro 6285
mp 5966 2131 6286
imp 4551 2237
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 2246
imp 6293 89
imp 6294 89
imp 4516 6295
imp 6296 89
imp 6297 89
imp 4515 6298
imp 6299 89
imp 6300 2245
imp 4373 4364
all 6302
imp 2964 2955
all 6304
all 6305
spec 1439 584 2131
spec 6306 267 6307
spec 6303 127 6308
spec 6301 112 6309
mp 4514 6310 2131
mp 1781 6311 2131
mp 1827 6312 2131
intro 6313
intro 6314
mp 5969 6287 6315
intro 6316
mp 5972 6073 6317
intro 6318
mp 5975 6006 6319
intro 6320
intro 6321
mp 1527 2131 2131
intro 6323
intro 6324
mp 1529 2131 6325
intro 6326
dne 6327
mp 1527 6322 6328
intro 6329
mp 1526 2131 2131
intro 6331
intro 6332
mp 1529 2131 6333
intro 6334
dne 6335
mp 1526 6330 6336
intro 6337
mp 1530 6338 2131
mp 5978 2131 6339
intro 6340
gen 6341
mp 1532 2131 6342
intro 6343
dne 6344
intro 6345
mp 1546 2131 2131
intro 6347
intro 6348
mp 1548 2131 6349
intro 6350
dne 6351
mp 1546 6346 6352
intro 6353
mp 1533 2131 2131
intro 6355
intro 6356
mp 1548 2131 6357
intro 6358
dne 6359
mp 1533 6354 6360
intro 6361
mp 1549 2131 2131
intro 6363
intro 6364
mp 1551 2131 6365
intro 6366
dne 6367
mp 1549 6362 6368
intro 6369
mp 1495 2131 2131
intro 6371
intro 6372
mp 1551 2131 6373
intro 6374
dne 6375
mp 1495 6370 6376
intro 6377
mp 1552 2131 2131
intro 6379
intro 6380
mp 1554 2131 6381
intro 6382
dne 6383
mp 1552 6378 6384
intro 6385
mp 1493 2131 2131
intro 6387
intro 6388
mp 1554 2131 6389
intro 6390
dne 6391
mp 1493 6386 6392
intro 6393
mp 1555 6394 2131
intro 6395
intro 6396
intro 6397
intro 6398
gen 6399
gen 6400
gen 6401
gen 6402
gen 6403
gen 6404
mp 1704 5918 6405
intro 6406
imp 992 317
all 6408
imp 1616 6409
all 6410
imp 964 317
all 6412
ind 1616
imp 251 845
all 6415
all 6416
imp 6417 953
imp 6418 89
imp 6419 89
imp 247 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 965
spec 967 5 2131
spec 6429 1 6430
mp 964 6431 2131
subst 1913 1 51 6432 3605
spec 92 51 2131
subst 317 51 1 6433 6434
intro 6435
gen 6436
mp 6413 6414 6437
= 169 1281
imp 6439 89
all 6440
imp 6441 89
imp 6442 1012
all 6443
all 6444
s 635
* 6446 5
s 6447
= 737 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 112
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
imp 6461 89
imp 6445 6462
imp 6463 89
imp 6464 89
imp 247 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 1168 1352
imp 6474 89
imp 6475 89
imp 247 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
= 5 1636
imp 6485 89
imp 6484 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6473 6491
imp 865 1100
all 6493
all 6494
imp 6495 981
imp 6496 89
imp 6497 89
imp 247 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
= 5 3708
imp 6507 89
imp 1264 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6506 6513
all 6514
spec 1053 17 2131
spec 6515 5 6516
spec 6492 1 6517
mp 992 6518 2131
mp 1044 2131 2131
intro 6520
intro 6521
mp 1046 2131 6522
intro 6523
dne 6524
subst 1607 5 1043 6525 4245
spec 324 1 2131
spec 323 112 6527
imp 6484 317
spec 6529 1 2131
mp 1042 2131 2131
intro 6531
intro 6532
mp 1046 2131 6533
intro 6534
dne 6535
mp 1042 6530 6536
mp 317 6528 6537
mp 432 6538 2131
subst 317 1043 5 6526 6539
mp 313 2131 6540
intro 6541
gen 6542
mp 1049 6519 6543
intro 6544
dne 6545
intro 6546
gen 6547
intro 6548
gen 6549
mp 6411 6438 6550
intro 6551
gen 6552
mp 1619 6407 6553
intro 6554
= 5 112
= 17 127
imp 4296 6557
imp 4198 6558
imp 2254 1595
imp 4793 6560
all 6561
imp 4809 4338
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 4346
imp 6568 89
imp 6569 89
imp 4795 6570
imp 6571 89
imp 6572 89
imp 4794 6573
imp 6574 89
= 127 5
imp 4373 6576
imp 6575 6577
all 6578
all 6579
imp 4396 1595
imp 3276 6581
all 6582
all 6583
all 6584
imp 4453 1595
imp 4417 6586
all 6587
all 6588
all 6589
all 6590
spec 1602 267 2131
spec 6591 127 6592
spec 6585 5 6593
spec 6580 1 6594
spec 6562 112 6595
spec 6559 17 6596
mp 1594 6597 2131
mp 1555 6598 2131
mp 6556 2131 6599
intro 6600
gen 6601
mp 1605 2131 6602
intro 6603
dne 6604
intro 6605
gen 6606
intro 6607
gen 6608
gen 6609
gen 6610
gen 6611
mp 1614 6555 6612
intro 6613
imp 1492 89
= 25 127
imp 6616 89
all 6617
imp 6618 89
= 1329 5
imp 6620 89
all 6621
imp 6622 89
= 8 267
imp 6624 89
all 6625
imp 6626 89
= 127 1
imp 6627 6628
imp 6623 6629
spec 214 112 2131
spec 6630 5 6631
= 59 584
imp 6633 89
all 6634
imp 6635 89
imp 1526 6636
all 6637
imp 6638 1314
imp 1314 6638
imp 6640 89
imp 6639 6641
all 4199
imp 1769 1820
all 6644
= 59 591
imp 6646 89
all 6647
imp 6648 89
imp 3117 6649
all 6650
= 1329 112
imp 6652 89
all 6653
imp 6654 89
imp 6651 6655
imp 6655 6651
imp 6657 89
imp 6656 6658
imp 6659 89
imp 1788 6660
imp 6645 6661
imp 1827 6662
imp 1781 6663
imp 2235 2236
all 6665
= 59 762
imp 6667 89
all 6668
imp 6669 89
imp 4551 6670
all 6671
= 1488 17
imp 6673 89
all 6674
imp 6675 89
imp 6672 6676
imp 6676 6672
imp 6678 89
imp 6677 6679
imp 6680 89
imp 2204 6681
imp 6666 6682
imp 2243 6683
imp 2197 6684
all 6685
imp 2357 1265
all 6687
imp 4613 569
all 6689
= 1731 17
imp 6691 89
all 6692
imp 6693 89
imp 6690 6694
imp 6694 6690
imp 6696 89
imp 6695 6697
imp 6698 89
imp 2328 6699
imp 6688 6700
imp 1219 6701
imp 2322 6702
all 6703
all 6704
imp 2943 1265
all 6706
imp 3253 569
all 6708
imp 6709 1314
imp 1314 6709
imp 6711 89
imp 6710 6712
imp 6713 89
imp 2953 6714
imp 6707 6715
imp 1219 6716
imp 2809 6717
all 6718
all 6719
all 6720
spec 1327 267 2131
spec 6721 112 6722
spec 6705 127 6723
spec 6686 5 6724
spec 6664 1 6725
imp 3699 89
= 7 591
imp 6728 89
all 6729
imp 6730 89
imp 6727 6731
spec 631 267 2131
spec 6732 51 6733
mp 6615 6734 2131
mp 1537 6726 6735
mp 1538 6736 2131
imp 1769 1821
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 1830
imp 6743 89
imp 6744 89
imp 4185 6745
imp 6746 89
imp 6747 89
imp 1736 6748
imp 6749 89
imp 6750 6645
imp 2254 6666
all 6752
imp 2357 1403
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 1219 2328
imp 2322 6759
imp 6760 89
imp 6758 6761
imp 6762 89
imp 6763 89
imp 1402 6764
imp 6765 89
imp 6766 89
imp 2343 6767
imp 6768 89
imp 6769 6688
all 6770
all 6771
spec 1434 267 2131
spec 6772 127 6773
spec 6753 5 6774
spec 6751 1 6775
mp 1594 6776 2131
mp 6643 6737 6777
imp 6750 1829
imp 2254 2245
all 6780
imp 6769 6760
all 6782
all 6783
spec 1439 267 2131
spec 6784 127 6785
spec 6781 5 6786
spec 6779 1 6787
mp 1594 6788 2131
mp 1537 6789 6735
mp 1538 6790 2131
mp 1583 6778 6791
mp 6639 2131 2131
intro 6793
intro 6794
mp 6642 6792 6795
intro 6796
dne 6797
imp 4296 6651
imp 2235 6670
all 6800
imp 2254 6801
all 6802
imp 2357 569
all 6804
imp 6769 6805
all 6806
all 6807
spec 1446 267 2131
spec 6808 127 6809
spec 6803 112 6810
spec 6799 17 6811
mp 1555 6812 2131
mp 6638 6798 6813
mp 1314 6632 6814
imp 1571 6636
all 6816
imp 6817 6619
imp 6619 6817
imp 6819 89
imp 6818 6820
imp 1526 1527
all 6822
imp 3117 1820
all 6824
imp 1769 6649
all 6826
= 113 267
imp 6828 89
all 6829
imp 6830 89
imp 6827 6831
imp 6831 6827
imp 6833 89
imp 6832 6834
imp 6835 89
imp 1788 6836
imp 6825 6837
imp 1827 6838
imp 1781 6839
imp 4780 6670
all 6841
imp 6842 1314
imp 1314 6842
imp 6844 89
imp 6843 6845
imp 6846 89
imp 2204 6847
imp 6666 6848
imp 2243 6849
imp 2197 6850
all 6851
imp 4809 569
all 6853
= 1329 17
imp 6855 89
all 6856
imp 6857 89
imp 6854 6858
imp 6858 6854
imp 6860 89
imp 6859 6861
imp 6862 89
imp 2328 6863
imp 6688 6864
imp 1219 6865
imp 2322 6866
all 6867
all 6868
spec 6721 5 6722
spec 6869 127 6870
spec 6852 112 6871
spec 6840 17 6872
mp 1537 6873 6735
mp 1538 6874 2131
imp 4296 6825
spec 6753 112 6774
spec 6876 17 6877
mp 1555 6878 2131
mp 6823 6875 6879
imp 4296 1829
spec 6781 112 6786
spec 6881 17 6882
mp 1555 6883 2131
mp 1537 6884 6735
mp 1538 6885 2131
mp 1544 6880 6886
mp 6818 2131 2131
intro 6888
intro 6889
mp 6821 6887 6890
intro 6891
dne 6892
imp 6750 6827
spec 6803 5 6810
spec 6894 1 6895
mp 1594 6896 2131
mp 6817 6893 6897
mp 6619 6815 6898
mp 1595 2131 6899
intro 6900
imp 1571 1456
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 1466 1583
imp 1537 6907
imp 6908 89
imp 6906 6909
imp 6910 89
imp 6911 89
imp 1454 6912
imp 6913 89
imp 6914 89
imp 1556 6915
imp 6916 89
imp 1453 1218
imp 1769 1456
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 1466 1788
imp 1781 6924
imp 6925 89
imp 6923 6926
imp 6927 89
imp 6928 89
imp 6918 6929
imp 6930 89
imp 6931 89
imp 1736 6932
imp 6933 89
imp 6934 1218
imp 2235 1456
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 1466 2204
imp 2197 6941
imp 6942 89
imp 6940 6943
imp 6944 89
imp 6945 89
imp 1454 6946
imp 6947 89
imp 6948 89
imp 2219 6949
imp 6950 89
imp 6951 1400
all 6952
spec 1481 267 2131
spec 6953 5 6954
spec 6935 1 6955
imp 191 1218
= 1364 5
imp 6958 89
imp 1769 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 192 2106
imp 1781 6965
imp 6966 89
imp 6964 6967
imp 6968 89
imp 6969 89
imp 6957 6970
imp 6971 89
imp 6972 89
imp 1736 6973
imp 6974 89
subst 6975 127 0 2131 2131
mp 6917 6956 6976
subst 1607 5 0 6977 4245
imp 1453 1335
imp 1526 3608
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 1466 1544
imp 1537 6985
imp 6986 89
imp 6984 6987
imp 6988 89
imp 6989 89
imp 6979 6990
imp 6991 89
imp 6992 89
imp 1493 6993
imp 6994 89
imp 1453 1494
imp 3117 1456
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 6926
imp 7002 89
imp 7003 89
imp 6996 7004
imp 7005 89
imp 7006 89
imp 4282 7007
imp 7008 89
imp 7009 1494
spec 6953 112 6954
spec 7010 17 7011
imp 191 1494
= 1636 5
imp 7014 89
imp 3117 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 192 4503
imp 1781 7021
imp 7022 89
imp 7020 7023
imp 7024 89
imp 7025 89
imp 7013 7026
imp 7027 89
imp 7028 89
imp 4282 7029
imp 7030 89
subst 7031 127 0 2131 2131
mp 6995 7012 7032
subst 6628 0 5 6978 7033
mp 1595 2131 7034
intro 7035
mp 1538 6901 7036
intro 7037
dne 7038
mp 1595 2131 7039
intro 7040
imp 6750 1736
imp 2254 2219
all 7043
imp 6769 2343
all 7045
all 7046
spec 1486 267 2131
spec 7047 127 7048
spec 7044 5 7049
spec 7042 1 7050
mp 1594 7051 2131
mp 1492 7052 2131
subst 1607 5 0 7053 4245
imp 4296 4282
spec 7044 112 7049
spec 7055 17 7056
mp 1555 7057 2131
mp 1492 7058 2131
subst 6628 0 5 7054 7059
mp 1595 2131 7060
intro 7061
mp 6615 7041 7062
intro 7063
dne 7064
intro 7065
intro 7066
gen 7067
gen 7068
gen 7069
gen 7070
gen 7071
gen 7072
mp 1603 6614 7073
intro 7074
mp 1399 2131 2131
intro 7076
mp 1420 2131 2131
intro 7078
intro 7079
mp 1422 2131 7080
intro 7081
dne 7082
mp 1420 7077 7083
intro 7084
mp 1408 2131 2131
intro 7086
intro 7087
mp 1422 2131 7088
intro 7089
dne 7090
mp 1408 7085 7091
intro 7092
mp 1423 2131 2131
intro 7094
intro 7095
mp 1425 2131 7096
intro 7097
dne 7098
mp 1423 7093 7099
intro 7100
mp 1402 2131 2131
intro 7102
intro 7103
mp 1425 2131 7104
intro 7105
dne 7106
mp 1402 7101 7107
intro 7108
mp 1426 2131 2131
intro 7110
intro 7111
mp 1428 2131 7112
intro 7113
dne 7114
mp 1426 7109 7115
intro 7116
mp 1401 2131 2131
intro 7118
intro 7119
mp 1428 2131 7120
intro 7121
dne 7122
mp 1401 7117 7123
intro 7124
mp 1429 7125 2131
intro 7126
intro 7127
gen 7128
gen 7129
gen 7130
gen 7131
mp 1487 7075 7132
intro 7133
mp 1453 2131 3511
intro 7135
mp 1469 2131 2131
intro 7137
intro 7138
mp 1471 2131 7139
intro 7140
dne 7141
mp 1469 7136 7142
intro 7143
mp 1461 2131 2131
intro 7145
intro 7146
mp 1471 2131 7147
intro 7148
dne 7149
mp 1461 7144 7150
intro 7151
mp 1472 2131 2131
intro 7153
intro 7154
mp 1474 2131 7155
intro 7156
dne 7157
mp 1472 7152 7158
intro 7159
mp 1454 2131 2131
intro 7161
intro 7162
mp 1474 2131 7163
intro 7164
dne 7165
mp 1454 7160 7166
intro 7167
mp 1475 2131 2131
intro 7169
intro 7170
mp 1477 2131 7171
intro 7172
dne 7173
mp 1475 7168 7174
intro 7175
mp 1452 2131 2131
intro 7177
intro 7178
mp 1477 2131 7179
intro 7180
dne 7181
mp 1452 7176 7182
intro 7183
mp 1478 7184 2131
intro 7185
gen 7186
gen 7187
gen 7188
mp 1482 7134 7189
intro 7190
spec 567 5 2131
imp 1363 1365
imp 1555 7193
imp 3117 2096
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 2109
imp 7200 89
imp 7201 89
imp 4283 7202
imp 7203 89
imp 7204 89
imp 4282 7205
imp 7206 89
imp 1526 1572
imp 7207 7208
all 7209
imp 1819 1820
imp 5737 7211
all 7212
all 7213
imp 2313 1366
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 1372 2516
imp 2322 7220
imp 7221 89
imp 7219 7222
imp 7223 89
imp 7224 89
imp 1336 7225
imp 7226 89
imp 7227 89
imp 2282 7228
imp 7229 89
imp 2235 1265
imp 7230 7231
all 7232
all 7233
all 7234
spec 1394 127 2131
spec 7235 112 7236
spec 7214 17 7237
spec 7210 5 7238
spec 7194 1 7239
mp 1388 7240 2131
mp 1209 7241 2131
mp 1265 7192 7242
intro 7243
intro 7244
gen 7245
intro 7246
gen 7247
gen 7248
gen 7249
gen 7250
mp 1447 7191 7251
intro 7252
mp 1412 2131 2131
mp 1219 7254 2131
intro 7255
mp 1420 7256 7083
intro 7257
mp 1408 7258 7091
intro 7259
mp 1423 7260 7099
intro 7261
mp 1402 7262 7107
intro 7263
mp 1426 7264 7115
intro 7265
mp 1401 7266 7123
intro 7267
mp 1429 7268 2131
intro 7269
intro 7270
intro 7271
gen 7272
gen 7273
gen 7274
gen 7275
mp 1440 7253 7276
intro 7277
intro 7242
gen 7279
intro 7280
gen 7281
gen 7282
gen 7283
gen 7284
mp 1435 7278 7285
intro 7286
= 4744 127
imp 1339 1184
imp 7289 89
imp 7290 89
imp 247 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
= 634 1283
imp 7300 89
all 7301
imp 7302 89
+ 1288 127
= 17 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 7311 89
imp 1515 7312
imp 7313 89
imp 7314 89
imp 247 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 1526 104
imp 7323 7324
spec 3763 1 3780
spec 7325 5 7326
mp 1363 7327 2131
mp 7299 7328 2131
subst 1527 1 5 7329 2131
intro 7330
mp 1365 2131 2131
intro 7332
intro 7333
mp 1367 2131 7334
intro 7335
dne 7336
mp 1365 7331 7337
intro 7338
mp 1363 2131 2131
intro 7340
intro 7341
mp 1367 2131 7342
intro 7343
dne 7344
mp 1363 7339 7345
intro 7346
mp 1368 7347 2131
mp 7288 2131 7348
intro 7349
gen 7350
mp 1370 2131 7351
intro 7352
dne 7353
intro 7354
mp 1379 2131 2131
intro 7356
intro 7357
mp 1381 2131 7358
intro 7359
dne 7360
mp 1379 7355 7361
intro 7362
mp 1371 2131 2131
intro 7364
intro 7365
mp 1381 2131 7366
intro 7367
dne 7368
mp 1371 7363 7369
intro 7370
mp 1382 2131 2131
intro 7372
intro 7373
mp 1384 2131 7374
intro 7375
dne 7376
mp 1382 7371 7377
intro 7378
mp 1336 2131 2131
intro 7380
intro 7381
mp 1384 2131 7382
intro 7383
dne 7384
mp 1336 7379 7385
intro 7386
mp 1385 2131 2131
intro 7388
intro 7389
mp 1387 2131 7390
intro 7391
dne 7392
mp 1385 7387 7393
intro 7394
mp 1334 2131 2131
intro 7396
intro 7397
mp 1387 2131 7398
intro 7399
dne 7400
mp 1334 7395 7401
intro 7402
mp 1388 7403 2131
intro 7404
intro 7405
gen 7406
gen 7407
gen 7408
gen 7409
gen 7410
mp 1395 7287 7411
intro 7412
imp 1264 89
all 7414
imp 1886 89
all 7416
imp 7417 89
spec 907 127 2131
spec 7418 5 7419
imp 3086 1512
all 7421
all 7422
imp 7423 3106
imp 7424 89
imp 7425 89
imp 247 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
spec 4487 127 4488
* 17 591
* 7438 1
= 7439 267
imp 7440 89
all 7441
imp 7442 89
= 7439 4752
imp 7444 89
all 7445
imp 7446 89
* 112 762
* 7448 1
= 7449 148
imp 7450 89
all 7451
imp 7452 89
imp 7453 2203
imp 1219 7454
* 146 1
* 127 5
= 7456 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 912
imp 1372 7462
all 7463
spec 1228 5 2131
spec 7464 584 7465
spec 7455 17 7466
= 267 1
spec 49 17 2131
subst 3607 0 5 4246 7469
subst 4753 4744 127 2131 5307
subst 7468 4744 0 7470 7471
mp 1494 2131 7472
intro 7473
mp 1705 7467 7474
= 7449 5
imp 7476 89
all 7477
imp 7478 89
subst 7479 127 4744 7471 2131
mp 7447 7475 7480
mp 2078 2131 7481
intro 7482
= 7439 5
imp 7484 89
all 7485
imp 7486 89
= 7449 17
imp 7488 89
all 7489
imp 7490 89
imp 912 7479
imp 7491 7492
* 127 795
* 7494 1
= 7495 17
imp 7496 89
all 7497
imp 7498 89
= 7495 5
imp 7500 89
all 7501
imp 7502 89
imp 912 7503
imp 7499 7504
all 7505
spec 920 922 2131
spec 7506 1 7507
spec 7493 127 7508
= 169 3090
imp 7510 89
all 7511
imp 7512 89
imp 7513 1512
all 7514
all 7515
s 7494
+ 7517 1
s 861
* 7519 5
s 7520
= 7518 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 7494
= 17 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 89
imp 7516 7535
imp 7536 89
imp 7537 89
imp 247 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
= 634 584
imp 7547 89
all 7548
imp 7549 89
= 1706 591
imp 7551 89
all 7552
imp 7553 89
= 169 4524
imp 7555 89
all 7556
imp 7557 89
imp 7558 1755
all 7559
all 7560
* 267 1234
s 7562
+ 7563 1
s 1281
* 7565 5
s 7566
= 7564 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 7562
= 17 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
imp 7580 89
imp 7561 7581
imp 7582 89
imp 7583 89
imp 247 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 4520 1755
all 7593
all 7594
imp 7595 4540
imp 7596 89
imp 7597 89
imp 247 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 7479
imp 7592 7607
imp 7554 7608
= 3040 762
imp 7610 89
all 7611
imp 7612 89
= 169 4586
imp 7614 89
all 7615
imp 7616 89
imp 7617 2171
all 7618
all 7619
s 3090
* 7621 5
s 7622
= 634 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 127
= 17 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 7636 89
imp 7620 7637
imp 7638 89
imp 7639 89
imp 247 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 4582 2171
all 7649
all 7650
imp 7651 4602
imp 7652 89
imp 7653 89
imp 247 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 912
imp 7648 7663
imp 7613 7664
all 7665
+ 1281 1
= 7667 112
imp 7668 89
all 7669
imp 7670 89
= 169 4997
imp 7672 89
all 7673
imp 7674 89
imp 7675 2299
all 7676
all 7677
s 4524
* 7679 5
s 7680
= 634 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 127
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
imp 7694 89
imp 7678 7695
imp 7696 89
imp 7697 89
imp 247 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 2357 912
imp 7706 7707
imp 7671 7708
all 7709
all 7710
imp 4639 1184
imp 7712 89
imp 7713 89
imp 247 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 2943 912
imp 7722 7723
imp 132 7724
all 7725
all 7726
all 7727
spec 1216 584 2131
spec 7728 371 7729
spec 7711 267 7730
spec 7666 922 7731
spec 7609 1 7732
= 1488 127
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
spec 6732 112 6733
mp 7738 7739 2131
mp 7550 7733 7740
imp 2134 1184
imp 7742 89
imp 7743 89
imp 247 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 1277 1755
all 7753
all 7754
imp 7755 1297
imp 7756 89
imp 7757 89
imp 247 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
* 112 1234
s 7767
+ 7768 1
= 7769 7567
imp 7770 89
all 7771
imp 7772 89
+ 7572 7767
= 17 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 89
imp 7561 7782
imp 7783 89
imp 7784 89
imp 247 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7766 7793
imp 865 2171
all 7795
all 7796
* 112 1496
s 7798
+ 7799 1
= 7800 874
imp 7801 89
all 7802
imp 7803 89
+ 879 7798
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 89
imp 7797 7813
imp 7814 89
imp 7815 89
imp 247 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 2407 7824
all 7825
spec 902 584 2131
spec 7826 112 7827
spec 7794 5 7828
mp 7752 7829 2131
mp 7546 7741 7830
mp 7434 7831 2131
mp 7487 7509 7832
imp 7606 6636
spec 7834 1 2131
mp 7434 7835 2131
mp 440 7833 7836
mp 7443 7483 7837
intro 7838
imp 7766 1527
spec 7840 5 2131
mp 7752 7841 2131
mp 7288 7839 7842
mp 89 2131 7843
intro 7844
gen 7845
mp 7436 7437 7846
intro 7847
dne 7848
mp 89 2131 7849
intro 7850
gen 7851
mp 7415 7420 7852
intro 7853
dne 7854
intro 7855
dne 7856
intro 7857
mp 1315 2131 7858
imp 2134 1352
imp 7860 89
imp 7861 89
imp 247 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
spec 4487 17 4488
= 70 267
imp 7874 89
all 7875
imp 7876 89
imp 912 1417
imp 1984 7878
all 7879
spec 920 5 2131
spec 7880 1 7881
spec 918 127 7882
imp 7423 3749
imp 7884 89
imp 7885 89
imp 247 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
= 1731 267
imp 7895 89
all 7896
imp 7897 89
= 1706 4526
imp 7899 89
all 7900
imp 7901 89
+ 4531 267
= 17 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 89
imp 7595 7911
imp 7912 89
imp 7913 89
imp 247 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7766 916
imp 7922 7923
imp 7898 7924
= 2146 584
imp 7926 89
all 7927
imp 7928 89
= 634 4588
imp 7930 89
all 7931
imp 7932 89
+ 4593 127
= 17 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7933 7939
imp 7940 89
imp 7941 89
imp 7651 7942
imp 7943 89
imp 7944 89
imp 247 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 3086 2171
all 7954
all 7955
imp 7956 3106
imp 7957 89
imp 7958 89
imp 247 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 912
imp 7953 7968
imp 7929 7969
all 7970
= 2277 112
imp 7972 89
all 7973
imp 7974 89
imp 4993 2299
all 7976
all 7977
= 634 4999
imp 7979 89
all 7980
imp 7981 89
+ 5004 127
= 17 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7982 7988
imp 7989 89
imp 7990 89
imp 7978 7991
imp 7992 89
imp 7993 89
imp 247 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 7707
imp 7975 8003
all 8004
all 8005
spec 7728 267 7729
spec 8006 112 8007
spec 7971 5 8008
spec 7925 1 8009
mp 7737 8010 2131
mp 7894 8011 2131
mp 7870 8012 2131
mp 912 7883 8013
spec 438 17 2131
spec 7840 1 2131
mp 7870 8016 2131
mp 1365 8015 8017
intro 8018
mp 440 8014 8019
mp 7877 2131 8020
intro 8021
gen 8022
mp 7872 7873 8023
intro 8024
dne 8025
intro 8026
gen 8027
intro 8028
mp 1316 7859 8029
intro 8030
intro 8031
intro 8032
intro 8033
intro 8034
gen 8035
gen 8036
gen 8037
gen 8038
gen 8039
mp 1328 7413 8040
intro 8041
spec 328 1 2131
= 127 193
imp 8044 89
all 8045
spec 198 112 2131
mp 1372 8047 2131
= 148 17
* 148 193
= 8050 220
* 146 193
= 8052 4725
= 146 112
imp 8053 8054
* 1123 193
= 8056 221
= 1123 5
imp 8057 8058
all 8059
spec 229 148 2131
spec 8060 17 8061
spec 8055 1 8062
= 7456 326
* 146 267
= 8065 1
* 6107 5
* 267 127
* 8068 17
= 8069 1
spec 5334 17 5335
subst 8070 146 3650 8071 2131
* 5 6074
= 1 8069
* 6074 5
* 127 267
* 8076 17
= 8077 1
* 112 4740
* 127 4741
= 8080 1
* 6250 127
* 3650 1
* 17 1413
= 8083 8084
spec 6273 112 6274
spec 8085 127 8086
* 148 127
= 8065 3708
= 1413 1636
spec 66 112 2131
spec 8090 5 8091
refl 8088
law 8093
subst 8089 148 6250 8092 8094
= 1 8065
* 127 70
= 7456 8097
* 267 5
* 8099 1
* 267 59
= 8100 8101
all 8102
spec 86 112 2131
spec 8103 5 8104
spec 8098 127 8105
subst 8096 8088 8079 8106 8094
subst 8081 8088 8082 8095 8107
subst 8081 8082 8073 8087 8108
* 112 7457
* 127 4738
= 8111 1413
refl 8110
law 8113
subst 8112 7457 4740 5336 8114
* 8076 1
* 127 1268
= 8116 8117
spec 8103 127 8104
spec 8118 5 8119
subst 8078 8110 8079 8115 8120
subst 8078 8079 8073 8109 8121
= 8069 1364
spec 5334 112 5335
refl 8067
law 8125
subst 8123 6107 6074 8124 8126
subst 8070 8075 8073 8122 8127
subst 8074 8067 8073 8128 8126
subst 8066 8082 8073 8087 8095
subst 8066 8073 8067 8129 8130
subst 8066 8067 3650 8072 8131
subst 8064 127 193 2131 8132
mp 8051 8063 8133
mp 8049 2131 8134
intro 8135
gen 8136
mp 8046 8048 8137
intro 8138
dne 8139
mp 909 8043 8140
intro 8141
mp 330 2131 8142
intro 8143
gen 8144
mp 1223 2131 8145
intro 8146
dne 8147
intro 8148
intro 8149
gen 8150
gen 8151
gen 8152
mp 1229 8042 8153
intro 8154
spec 4487 1 4488
= 1413 112
imp 8157 89
all 8158
imp 8159 89
= 1706 1283
imp 8161 89
all 8162
imp 8163 89
+ 1288 267
= 17 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8172 89
imp 1515 8173
imp 8174 89
imp 8175 89
imp 247 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
* 584 112
s 8185
+ 8186 1
= 8187 1283
imp 8188 89
all 8189
imp 8190 89
+ 1288 8185
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 89
imp 1515 8200
imp 8201 89
imp 8202 89
imp 247 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
* 591 127
s 8212
+ 8213 1
= 8214 3092
imp 8215 89
all 8216
imp 8217 89
+ 3097 8212
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 89
imp 3089 8227
imp 8228 89
imp 8229 89
imp 247 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
= 7457 1
imp 3117 8239
imp 8238 8240
= 634 4526
imp 8242 89
all 8243
imp 8244 89
+ 4531 127
= 17 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
imp 8253 89
imp 4523 8254
imp 8255 89
imp 8256 89
imp 247 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 4551 104
imp 8265 8266
all 8267
imp 2346 1067
imp 8269 89
imp 8270 89
imp 247 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 2357 104
imp 8279 8280
all 8281
all 8282
spec 1083 584 2131
spec 8283 127 8284
spec 8268 326 8285
spec 8241 17 8286
imp 583 1755
all 8288
all 8289
= 8214 2025
imp 8291 89
all 8292
imp 8293 89
+ 2030 8212
= 17 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 89
imp 8290 8303
imp 8304 89
imp 8305 89
imp 247 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
+ 1496 591
= 169 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 1755
all 8320
all 8321
* 591 112
s 8323
+ 8324 1
+ 795 267
s 8326
* 8327 5
s 8328
= 8325 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 8323
= 17 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
imp 8342 89
imp 8322 8343
imp 8344 89
imp 8345 89
imp 247 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 1819 8354
imp 6178 2171
all 8356
all 8357
* 762 112
s 8359
+ 8360 1
= 8361 6185
imp 8362 89
all 8363
imp 8364 89
+ 6190 8359
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
imp 8373 89
imp 8358 8374
imp 8375 89
imp 8376 89
imp 247 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 2407 8385
all 8386
= 3040 3092
imp 8388 89
all 8389
imp 8390 89
+ 3097 584
= 17 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8391 8397
imp 8398 89
imp 8399 89
imp 7423 8400
imp 8401 89
imp 8402 89
imp 247 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
+ 2155 584
= 169 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 2299
all 8417
all 8418
+ 1496 127
s 8420
* 8421 5
s 8422
= 1125 8423
imp 8424 89
all 8425
imp 8426 89
* 1 8423
+ 8428 1123
= 17 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8427 8434
imp 8435 89
imp 8436 89
imp 8419 8437
imp 8438 89
imp 8439 89
imp 247 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 2482 8448
all 8449
all 8450
imp 7606 8451
spec 6233 267 6234
spec 8452 112 8453
mp 8411 8454 2131
spec 8387 5 8455
spec 8355 1 8456
mp 1886 8457 2131
subst 8314 547 127 2131 8458
mp 8211 8287 8459
mp 8184 8460 2131
= 326 326
= 1413 7457
imp 8463 89
spec 8464 1 2131
refl 326
law 8466
mp 8462 8465 8467
intro 8468
subst 1272 326 17 8461 8469
mp 8160 2131 8470
intro 8471
gen 8472
mp 7417 8156 8473
intro 8474
dne 8475
mp 330 2131 8476
intro 8477
gen 8478
mp 131 2131 8479
intro 8480
dne 8481
intro 8482
intro 8483
intro 8484
gen 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 1217 8155 8490
intro 8491
+ 762 861
= 169 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 1100
all 8498
all 8499
+ 584 633
s 8501
* 8502 5
s 8503
= 1125 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 1123
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
imp 8517 89
imp 8500 8518
imp 8519 89
imp 8520 89
imp 247 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 6506 8529
all 8530
imp 1156 8531
all 8532
imp 251 1012
all 8534
all 8535
imp 8536 953
imp 8537 89
imp 8538 89
imp 247 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
+ 591 0
= 169 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 1012
all 8553
all 8554
+ 267 0
s 8556
* 8557 5
s 8558
= 6109 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 6107
= 17 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
imp 8572 89
imp 8555 8573
imp 8574 89
imp 8575 89
imp 247 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8547 8584
all 8585
ind 1156
+ 762 0
= 169 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 1100
all 8593
all 8594
+ 584 0
s 8596
* 8597 5
s 8598
= 737 8599
imp 8600 89
all 8601
imp 8602 89
* 1 8599
+ 8604 112
= 17 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8603 8610
imp 8611 89
imp 8612 89
imp 8595 8613
imp 8614 89
imp 8615 89
imp 247 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
= 1 69
= 70 17
imp 5402 965
spec 967 112 2131
spec 8627 1 8628
mp 8547 8629 2131
subst 1913 1 51 8630 3605
spec 53 5 2131
subst 8626 51 1 8631 8632
refl 59
law 8634
subst 8625 59 5 8633 8635
imp 4232 4937
imp 8637 89
imp 8638 89
imp 247 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
+ 17 0
+ 112 0
= 1 8649
add0 17
law 8651
refl 8648
law 8653
subst 8650 8648 17 8652 8654
subst 8647 17 8648 8655 2131
subst 8624 5 59 8636 8656
intro 8657
gen 8658
mp 8586 8587 8659
imp 6442 1250
all 8661
all 8662
imp 8663 6462
imp 8664 89
imp 8665 89
imp 247 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
= 5 3118
imp 8675 89
imp 7870 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8674 8681
imp 865 1512
all 8683
all 8684
imp 8685 981
imp 8686 89
imp 8687 89
imp 247 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
= 5 3172
imp 8697 89
imp 1819 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8696 8703
all 8704
spec 1053 127 2131
spec 8705 5 8706
spec 8682 1 8707
mp 6506 8708 2131
+ 795 1281
= 169 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 1250
all 8715
all 8716
* 584 127
s 8718
+ 8719 1
+ 591 635
s 8721
* 8722 5
s 8723
= 8720 8724
imp 8725 89
all 8726
imp 8727 89
* 1 8724
+ 8729 8718
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8728 8735
imp 8736 89
imp 8737 89
imp 8717 8738
imp 8739 89
imp 8740 89
imp 247 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
+ 1234 3090
= 169 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 1512
all 8755
all 8756
s 8493
* 8758 5
s 8759
= 737 8760
imp 8761 89
all 8762
imp 8763 89
* 1 8760
+ 8765 112
= 17 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8764 8771
imp 8772 89
imp 8773 89
imp 8757 8774
imp 8775 89
imp 8776 89
imp 247 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
* 326 267
* 7457 584
= 8787 1
* 112 3708
* 127 922
= 8790 1413
subst 1607 5 3708 2131 4245
refl 8789
law 8793
subst 8791 3708 5 8792 8794
* 1 869
= 1 8790
= 8790 1
* 1043 267
* 4740 1
* 5 1413
= 8800 8801
spec 85 112 6257
spec 8802 267 8803
= 8787 3118
spec 8090 1 8091
refl 8786
law 8807
subst 8805 326 1043 8806 8808
= 1 8787
* 7457 1
* 127 59
= 8811 8812
spec 8103 1 8104
spec 8813 267 8814
subst 8810 8786 8789 8815 8808
subst 8798 8786 8799 8809 8816
subst 8798 8799 8796 8804 8817
subst 8797 8789 8796 8818 8794
subst 8788 8799 8796 8804 8809
subst 8788 8796 8789 8819 8820
subst 8788 8789 148 8795 8821
imp 583 1512
all 8823
all 8824
* 8212 795
s 8826
+ 8827 1
= 8828 2025
imp 8829 89
all 8830
imp 8831 89
+ 2030 8826
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8840 89
imp 8825 8841
imp 8842 89
imp 8843 89
imp 247 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
s 133
+ 127 168
+ 267 112
s 8855
= 8856 1
+ 17 127
+ 51 8858
+ 267 371
= 1 8860
= 8860 1
+ 51 17
+ 127 8863
+ 51 112
+ 267 8865
= 8866 1
+ 51 133
+ 51 8855
= 8869 304
+ 1 267
= 1329 8871
spec 15 127 2131
spec 8872 17 8873
refl 8868
law 8875
subst 8870 133 8858 8874 8876
+ 267 304
+ 51 1329
= 8878 8879
+ 584 8
+ 5 1488
= 8881 8882
all 8883
spec 34 127 2131
spec 8884 51 8885
spec 8880 17 8886
subst 8867 8868 8859 8877 8887
= 8860 1329
= 371 1
+ 17 51
= 113 1842
spec 15 17 2131
spec 8892 51 8893
+ 112 51
= 1 8895
= 8895 1
s 8648
s 8649
= 8899 193
refl 8898
law 8901
subst 8900 8648 17 8652 8902
addS 17 0
law 8904
subst 8897 8898 168 8903 8905
refl 8891
law 8907
subst 8896 8891 168 8906 8908
subst 8890 8891 8863 8894 8909
refl 8854
law 8911
subst 8889 168 8863 8910 8912
subst 8862 8864 8859 8888 8913
subst 8861 8854 8859 8914 8912
+ 8858 51
+ 112 267
+ 8917 51
= 8918 1
+ 51 127
+ 17 8920
+ 112 304
+ 51 113
= 8922 8923
+ 127 8
+ 5 128
= 8925 8926
all 8927
spec 34 17 2131
spec 8928 51 8929
spec 8924 127 8930
+ 127 51
+ 17 8932
+ 267 51
+ 112 8934
= 8935 113
spec 8872 51 8873
refl 8933
law 8938
subst 8936 8932 8920 8937 8939
+ 8917 1
+ 112 1329
= 8941 8942
+ 5829 1
= 8944 8925
all 8945
spec 23 17 2131
spec 8946 127 8947
spec 8943 51 8948
subst 8919 8933 8921 8940 8949
subst 8919 8921 8859 8931 8950
s 8858
= 1 8918
+ 8858 0
s 8954
+ 8917 0
s 8956
= 8957 193
add0 8858
law 8959
refl 8955
law 8961
subst 8958 8954 8858 8960 8962
addS 8858 0
law 8964
subst 8919 8955 8952 8963 8965
refl 8916
law 8967
subst 8953 8916 8952 8966 8968
= 8856 193
refl 8853
law 8971
subst 8970 133 8858 8874 8972
subst 8857 8952 8916 8969 8973
subst 8857 8916 8859 8951 8974
subst 8857 8859 8854 8915 8975
imp 1643 1250
all 8977
all 8978
= 8187 1650
imp 8980 89
all 8981
imp 8982 89
+ 1655 8185
= 17 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8983 8989
imp 8990 89
imp 8991 89
imp 8979 8992
imp 8993 89
imp 8994 89
imp 247 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 5927 1512
all 9004
all 9005
imp 9006 5947
imp 9007 89
imp 9008 89
imp 247 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
s 5923
= 169 9018
imp 9019 89
all 9020
imp 9021 89
imp 9022 1512
all 9023
all 9024
* 112 795
s 9026
+ 9027 1
s 5931
* 9029 5
s 9030
= 9028 9031
imp 9032 89
all 9033
imp 9034 89
* 1 9031
+ 9036 9026
= 17 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9035 9042
imp 9043 89
imp 9044 89
imp 9025 9045
imp 9046 89
imp 9047 89
imp 247 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9017 9056
imp 865 1755
all 9058
all 9059
= 7769 874
imp 9061 89
all 9062
imp 9063 89
+ 879 7767
= 17 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 89
imp 9060 9073
imp 9074 89
imp 9075 89
imp 247 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 2067 9084
all 9085
spec 902 267 2131
spec 9086 133 9087
spec 9057 326 9088
= 8325 5933
imp 9090 89
all 9091
imp 9092 89
+ 5938 8323
= 17 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9093 9099
imp 9100 89
imp 9101 89
imp 9006 9102
imp 9103 89
imp 9104 89
imp 247 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 7870 9113
spec 9114 1 2131
mp 1264 9115 2131
mp 9003 9089 9116
subst 8852 8853 8854 8976 9117
subst 8785 8786 148 8822 9118
intro 9119
mp 6507 2131 2131
intro 9121
intro 9122
mp 6509 2131 9123
intro 9124
dne 9125
mp 6507 9120 9126
intro 9127
mp 1264 2131 2131
intro 9129
intro 9130
mp 6509 2131 9131
intro 9132
dne 9133
mp 1264 9128 9134
intro 9135
mp 6510 9136 2131
mp 8749 2131 9137
intro 9138
gen 9139
mp 6512 8709 9140
intro 9141
dne 9142
intro 9143
gen 9144
intro 9145
gen 9146
mp 8533 8660 9147
intro 9148
gen 9149
gen 9150
gen 9151
mp 1161 8492 9152
intro 9153
= 634 6448
imp 9155 89
all 9156
imp 9157 89
+ 6453 127
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9158 9164
imp 9165 89
imp 9166 89
imp 6445 9167
imp 9168 89
imp 9169 89
imp 247 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 6473 104
imp 9178 9179
all 9180
all 9181
imp 1082 9182
all 9183
= 634 234
imp 9185 89
all 9186
imp 9187 89
+ 239 127
= 17 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 9196 89
imp 6417 9197
imp 9198 89
imp 9199 89
imp 247 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 6428 104
imp 9208 9209
all 9210
all 9211
ind 1082
imp 8547 965
spec 967 17 2131
spec 9214 1 9215
mp 6428 9216 2131
subst 1913 1 51 9217 3605
spec 9214 5 9215
mp 9208 9219 2131
subst 1862 51 1 9218 9220
intro 9221
intro 9222
gen 9223
gen 9224
mp 9212 9213 9225
= 17 1636
imp 9227 89
imp 6484 9228
imp 9229 89
imp 9230 89
all 9231
imp 7513 1100
all 9233
all 9234
= 737 7521
imp 9236 89
all 9237
imp 9238 89
+ 7526 112
= 17 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9239 9245
imp 9246 89
imp 9247 89
imp 9235 9248
imp 9249 89
imp 9250 89
imp 247 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 1308 6508
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9259 9264
imp 865 1250
all 9266
all 9267
imp 9268 981
imp 9269 89
imp 9270 89
imp 247 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 1571 8676
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9279 9284
all 9285
spec 1053 112 2131
spec 9286 17 9287
spec 9265 5 9288
mp 9178 9289 2131
= 17 3708
imp 9291 89
imp 1308 9292
imp 9293 89
imp 9294 89
all 9295
= 634 7521
imp 9297 89
all 9298
imp 9299 89
+ 7526 127
= 17 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9300 9306
imp 9307 89
imp 9308 89
imp 9235 9309
imp 9310 89
imp 9311 89
imp 247 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 7558 1250
all 9321
all 9322
= 737 7567
imp 9324 89
all 9325
imp 9326 89
+ 7572 112
= 17 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9327 9333
imp 9334 89
imp 9335 89
imp 9323 9336
imp 9337 89
imp 9338 89
imp 247 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 7434 8676
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9347 9352
spec 8705 112 8706
spec 9353 5 9354
mp 9320 9355 2131
= 112 17
= 5959 1
mp 9291 2131 2131
intro 9359
intro 9360
mp 9293 2131 9361
intro 9362
dne 9363
subst 2568 17 3708 9364 2570
= 5959 3118
imp 1280 7312
imp 9367 89
imp 9368 89
imp 247 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
= 1706 3092
imp 9378 89
all 9379
imp 9380 89
+ 3097 267
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9389 89
imp 7423 9390
imp 9391 89
imp 9392 89
imp 247 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 7434 1862
imp 9401 9402
imp 7595 8254
imp 9404 89
imp 9405 89
imp 247 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 7606 104
imp 9414 9415
all 9416
spec 9417 5 2131
spec 9403 1 9418
= 112 268
imp 9420 89
imp 9377 9421
mp 9377 2131 2131
intro 9423
intro 9424
mp 9422 2131 9425
intro 9426
dne 9427
mp 9377 9419 9428
mp 1308 2131 2131
intro 9430
intro 9431
mp 9293 2131 9432
intro 9433
dne 9434
mp 1308 9429 9435
subst 9366 5 1 9436 6065
subst 9358 3708 17 9365 9437
mp 9420 2131 2131
intro 9439
intro 9440
mp 9422 2131 9441
intro 9442
dne 9443
subst 6628 268 17 9438 9444
mp 9357 2131 9445
intro 9446
gen 9447
mp 9296 9356 9448
intro 9449
dne 9450
mp 37 2131 9451
intro 9452
gen 9453
mp 9232 9290 9454
intro 9455
dne 9456
intro 9457
intro 9458
gen 9459
gen 9460
intro 9461
gen 9462
mp 9184 9226 9463
gen 9464
mp 1084 9154 9465
intro 9466
imp 9232 89
= 112 3708
imp 9469 89
imp 1308 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
* 635 17
s 9476
= 7 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 5
= 112 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
imp 9490 89
all 9491
= 267 259
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 257 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
all 9502
spec 408 5 2131
spec 9503 1 9504
spec 406 112 9505
= 127 3118
imp 9507 89
imp 7434 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
spec 9511 1 2131
= 127 240
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 238 9519
imp 9520 89
= 584 259
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 257 9526
imp 9527 89
= 584 1092
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 1091 9533
imp 9534 89
imp 9528 9535
imp 1165 9536
all 9537
all 9538
= 169 1170
imp 9540 89
all 9541
imp 9542 89
+ 1175 17
= 127 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9543 9549
imp 9550 89
imp 9551 89
imp 9539 9552
imp 9553 89
imp 9554 89
imp 9521 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
spec 1306 17 2131
* 51 17
s 9562
= 232 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 51
= 112 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
* 271 127
s 9577
= 999 9578
imp 9579 89
all 9580
imp 9581 89
* 1 9578
+ 9583 997
= 267 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9582 9589
imp 9590 89
imp 819 9591
imp 996 9592
all 9593
all 9594
imp 9595 9491
imp 9596 89
imp 9597 89
imp 9576 9598
imp 9599 89
spec 9558 5 2131
mp 9576 2131 2131
= 737 3090
imp 9603 89
all 9604
imp 9605 89
= 7 456
imp 9607 89
all 9608
imp 9609 89
* 1 456
+ 9611 5
= 584 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
* 3874 267
s 9620
= 1087 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 1085
= 584 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
imp 9619 9634
imp 9606 9635
* 271 584
s 9637
= 1237 9638
imp 9639 89
all 9640
imp 9641 89
* 1 9638
+ 9643 1235
= 591 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9642 9649
imp 9650 89
imp 600 9651
imp 7558 9652
all 9653
spec 9654 5 2131
spec 9636 1 9655
= 1731 1281
imp 9657 89
all 9658
imp 9659 89
= 737 762
imp 9661 89
all 9662
imp 9663 89
= 737 5
imp 9665 89
all 9666
imp 9667 89
imp 5987 9668
imp 9664 9669
= 634 17
imp 9671 89
all 9672
imp 9673 89
= 634 5
imp 9675 89
all 9676
imp 9677 89
imp 108 9678
imp 9674 9679
all 9680
spec 125 6 2131
spec 9681 584 9682
spec 9670 861 9683
mp 996 9684 2131
spec 102 584 2131
mp 9660 9685 9686
mp 6442 9656 9687
mp 819 9688 2131
intro 9689
intro 9690
gen 9691
gen 9692
mp 9595 2131 9693
mp 9490 9694 2131
intro 9695
mp 9597 9602 9696
intro 9697
mp 9600 9601 9698
intro 9699
mp 9560 9561 9700
intro 9701
mp 1308 2131 9702
* 6446 17
s 9704
= 924 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 922
= 112 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
= 634 9705
imp 9719 89
all 9720
imp 9721 89
+ 9710 127
= 112 9723
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 9722 9728
imp 9729 89
* 7519 112
s 9731
= 1706 9732
imp 9733 89
all 9734
imp 9735 89
* 1 9732
+ 9737 267
= 127 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9736 9743
imp 9744 89
= 7 9732
imp 9746 89
all 9747
imp 9748 89
+ 9737 5
= 127 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 9757 6628
imp 9745 9758
* 7565 127
s 9760
= 169 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 17
= 267 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 7 9761
imp 9775 89
all 9776
imp 9777 89
+ 9766 5
= 267 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 104
imp 9774 9787
all 9788
= 169 456
imp 9790 89
all 9791
imp 9792 89
+ 9611 17
= 584 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9793 9799
imp 9800 89
imp 9619 104
imp 9801 9802
all 9803
all 9804
= 591 534
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 532 9810
imp 9811 89
= 591 689
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 688 9817
imp 9818 89
imp 9819 104
imp 9812 9820
all 9821
all 9822
all 9823
spec 702 17 2131
spec 9824 5 9825
spec 9805 633 9826
spec 9789 112 9827
spec 9759 3708 9828
mp 9730 9829 2131
= 1706 635
imp 9831 89
all 9832
imp 9833 89
= 3040 861
imp 9835 89
all 9836
imp 9837 89
* 861 112
s 9839
= 7 9840
imp 9841 89
all 9842
imp 9843 89
* 1 9840
+ 9845 5
= 127 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9844 9851
imp 9852 89
= 832 9732
imp 9854 89
all 9855
imp 9856 89
+ 9737 830
= 127 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9853 9865
imp 9838 9866
imp 6442 9592
all 9868
spec 9869 127 2131
spec 9867 1 9870
spec 92 633 2131
mp 9834 9871 9872
mp 9490 9873 2131
mp 9718 9830 9874
mp 9469 9703 9875
intro 9876
mp 9472 9514 9877
intro 9878
mp 9513 2131 9879
intro 9880
gen 9881
mp 9492 9506 9882
intro 9883
dne 9884
intro 9885
mp 980 2131 2131
intro 9887
intro 9888
mp 982 2131 9889
intro 9890
dne 9891
mp 980 9886 9892
intro 9893
mp 868 2131 2131
intro 9895
intro 9896
mp 982 2131 9897
intro 9898
dne 9899
mp 868 9894 9900
intro 9901
mp 983 2131 2131
intro 9903
intro 9904
mp 985 2131 9905
intro 9906
dne 9907
mp 983 9902 9908
intro 9909
mp 247 2131 2131
intro 9911
intro 9912
mp 985 2131 9913
intro 9914
dne 9915
mp 247 9910 9916
intro 9917
mp 986 9918 2131
mp 9475 2131 9919
intro 9920
gen 9921
mp 988 2131 9922
intro 9923
dne 9924
mp 9468 2131 9925
intro 9926
gen 9927
mp 991 2131 9928
intro 9929
dne 9930
intro 9931
gen 9932
gen 9933
gen 9934
mp 1054 9467 9935
intro 9936
= 5 51
= 17 51
= 634 9563
imp 9940 89
all 9941
imp 9942 89
+ 9568 127
= 112 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
= 7 9563
imp 9952 89
all 9953
imp 9954 89
+ 9568 5
= 112 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9962 89
imp 9963 3734
imp 9951 9964
* 51 112
s 9966
= 169 9967
imp 9968 89
all 9969
imp 9970 89
* 1 9967
+ 9972 17
= 127 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9971 9978
imp 9979 89
= 7 9967
imp 9981 89
all 9982
imp 9983 89
+ 9972 5
= 127 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9984 9990
imp 9991 89
imp 9992 104
imp 9980 9993
all 9994
= 584 534
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 532 10000
imp 10001 89
= 584 689
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 688 10007
imp 10008 89
imp 10009 104
imp 10002 10010
all 10011
all 10012
all 10013
spec 702 5 2131
spec 10014 1 10015
spec 700 0 10016
spec 9995 17 10017
spec 9965 51 10018
mp 952 10019 2131
mp 247 10020 2131
intro 10021
mp 952 2131 2131
intro 10023
intro 10024
mp 954 2131 10025
intro 10026
dne 10027
mp 952 10022 10028
intro 10029
mp 940 2131 2131
intro 10031
intro 10032
mp 954 2131 10033
intro 10034
dne 10035
mp 940 10030 10036
intro 10037
mp 955 2131 2131
intro 10039
intro 10040
mp 957 2131 10041
intro 10042
dne 10043
mp 955 10038 10044
intro 10045
mp 957 2131 9913
intro 10047
dne 10048
mp 247 10046 10049
intro 10050
mp 958 10051 2131
mp 9939 2131 10052
intro 10053
gen 10054
mp 960 2131 10055
intro 10056
dne 10057
mp 9938 2131 10058
intro 10059
gen 10060
mp 963 2131 10061
intro 10062
dne 10063
intro 10064
gen 10065
gen 10066
mp 968 9937 10067
intro 10068
= 1268 112
imp 10070 89
all 10071
imp 10072 89
= 8812 17
spec 10071 59 2131
* 267 69
= 10076 1
* 4738 5
= 10078 1
= 10078 64
refl 8811
law 10081
subst 10080 7457 112 2131 10082
subst 10079 326 17 2131 10083
= 1 10078
* 4738 1
* 267 70
= 10086 10087
* 584 5
* 10089 1
* 584 59
= 10090 10091
all 10092
spec 86 127 2131
spec 10093 5 10094
spec 10088 1 10095
subst 10085 8811 8812 10096 10082
subst 10077 8811 17 10084 10097
mp 10074 10075 10098
intro 10099
mp 10073 2131 10100
intro 10101
gen 10102
mp 329 2131 10103
intro 10104
dne 10105
mp 1984 2131 10106
intro 10107
gen 10108
mp 329 2131 10109
intro 10110
dne 10111
intro 10112
intro 10113
gen 10114
gen 10115
gen 10116
mp 921 10069 10117
intro 10118
imp 992 89
all 10120
imp 10121 89
imp 906 10122
all 10123
imp 964 89
all 10125
imp 10126 89
ind 906
spec 10125 51 2131
spec 302 1 2131
mp 302 10129 10130
intro 10131
mp 10127 10128 10132
imp 6473 89
all 10134
imp 10135 89
spec 10134 1364 2131
s 2152
+ 10138 1
= 10139 6448
imp 10140 89
all 10141
imp 10142 89
+ 6453 2152
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 6445 10152
imp 10153 89
imp 10154 89
imp 247 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 1042 10163
* 112 591
s 10165
+ 10166 1
= 10167 874
imp 10168 89
all 10169
imp 10170 89
+ 879 10165
= 17 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 10171 10177
imp 10178 89
imp 10179 89
imp 6495 10180
imp 10181 89
imp 10182 89
imp 247 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 1114 10191
all 10192
spec 902 17 2131
spec 10193 5 10194
spec 10164 1 10195
mp 860 10196 2131
mp 899 10137 10197
intro 10198
mp 10136 2131 10199
intro 10200
gen 10201
mp 905 2131 10202
intro 10203
dne 10204
intro 10205
gen 10206
mp 10124 10133 10207
gen 10208
mp 908 10119 10209
intro 10210
s 1770
+ 10212 1
= 10213 6448
imp 10214 89
all 10215
imp 10216 89
+ 6453 1770
= 17 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10217 10223
imp 10224 89
imp 10225 89
imp 6445 10226
imp 10227 89
imp 10228 89
imp 247 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
s 2587
+ 10238 1
= 10239 7521
imp 10240 89
all 10241
imp 10242 89
+ 7526 2587
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 89
imp 9235 10252
imp 10253 89
imp 10254 89
imp 247 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
= 7 453
imp 10264 89
all 10265
imp 10266 89
* 1 453
+ 10268 5
= 584 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
imp 10276 266
imp 7513 10277
all 10278
all 10279
imp 10280 89
imp 10251 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 600 266
imp 7558 10289
all 10290
all 10291
imp 10292 89
imp 9335 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
= 795 764
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 761 10306
imp 10307 89
imp 10308 266
imp 755 10309
all 10310
all 10311
imp 10312 89
imp 751 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
all 10321
all 10322
spec 787 5 2131
spec 10323 1 10324
spec 785 371 10325
spec 10301 3650 10326
s 2617
+ 10328 1
= 10329 7567
imp 10330 89
all 10331
imp 10332 89
+ 7572 2617
= 17 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10333 10339
imp 10340 89
imp 10341 89
imp 9323 10342
imp 10343 89
imp 10344 89
imp 247 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 7617 1512
all 10354
all 10355
s 2798
+ 10357 1
= 10358 7623
imp 10359 89
all 10360
imp 10361 89
+ 7628 2798
= 17 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10370 89
imp 10356 10371
imp 10372 89
imp 10373 89
imp 247 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
= 112 240
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 238 10387
imp 10388 89
= 267 1242
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 1241 10394
imp 10395 89
imp 9499 10396
imp 7558 10397
all 10398
all 10399
= 112 10334
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10333 10405
imp 10406 89
imp 10407 89
imp 10400 10408
imp 10409 89
imp 10410 89
imp 10389 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
spec 10380 5 2131
spec 10414 1 2131
= 232 9967
imp 10419 89
all 10420
imp 10421 89
+ 9972 51
= 127 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10422 10428
imp 10429 89
= 304 861
imp 10431 89
all 10432
imp 10433 89
= 304 1281
imp 10435 89
all 10436
imp 10437 89
* 51 127
s 10439
= 7 10440
imp 10441 89
all 10442
imp 10443 89
* 1 10440
+ 10445 5
= 267 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10444 10451
imp 10452 89
imp 10453 9963
imp 10438 10454
spec 10279 0 2131
spec 10455 51 10456
spec 308 267 2131
mp 10434 10457 10458
mp 10430 10459 2131
mp 247 2131 10460
= 5 591
imp 10462 89
* 271 267
s 10464
= 1087 10465
imp 10466 89
all 10467
imp 10468 89
* 1 10465
+ 10470 1085
= 584 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10469 10476
imp 10477 89
+ 271 1
= 10479 3090
imp 10480 89
all 10481
imp 10482 89
+ 3874 1
= 10484 4524
imp 10485 89
all 10486
imp 10487 89
* 3874 584
s 10489
= 7 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 5
= 591 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
* 3874 127
s 10504
= 7 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 5
= 267 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10503 10518
imp 10488 10519
imp 771 10276
imp 7617 10521
all 10522
spec 10523 6 2131
spec 10520 3278 10524
= 10484 6
imp 10526 89
all 10527
imp 10528 89
imp 9668 10529
spec 175 6 2131
spec 10530 591 10531
mp 1165 10532 2131
mp 10483 10525 10533
= 737 795
imp 10535 89
all 10536
imp 10537 89
* 371 584
s 10539
= 7 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 5
= 591 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
= 1237 10490
imp 10554 89
all 10555
imp 10556 89
+ 10495 1235
= 591 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10553 10565
imp 10538 10566
* 271 591
s 10568
= 1499 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 1497
= 762 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
imp 771 10582
imp 3086 10583
all 10584
spec 10585 5 2131
spec 10567 1 10586
mp 1165 10587 2131
all 10523
imp 7675 805
all 10590
all 10591
= 737 4524
imp 10593 89
all 10594
imp 10595 89
imp 696 10553
imp 10596 10597
imp 10592 10598
= 169 5061
imp 10600 89
all 10601
imp 10602 89
* 168 795
s 10604
= 7 10605
imp 10606 89
all 10607
imp 10608 89
* 1 10605
+ 10610 5
= 1234 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10609 10616
imp 10617 89
imp 10618 771
imp 10603 10619
all 10620
all 10621
imp 10276 771
imp 7617 10623
imp 10622 10624
all 10625
* 168 1234
s 10627
= 7 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 5
= 1496 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
imp 10641 804
imp 583 10642
all 10643
all 10644
imp 600 804
imp 812 10646
imp 10645 10647
all 10648
all 10649
* 168 1496
s 10651
= 7 10652
imp 10653 89
all 10654
imp 10655 89
* 1 10652
+ 10657 5
= 1739 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10656 10663
imp 10664 89
= 1234 593
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 590 10670
imp 10671 89
imp 10665 10672
imp 583 10673
all 10674
all 10675
= 762 715
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 713 10681
imp 10682 89
imp 10683 10618
imp 812 10684
imp 10676 10685
all 10686
all 10687
all 10688
* 168 1739
s 10690
= 7 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 5
= 2155 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
imp 10704 600
imp 583 10705
all 10706
all 10707
imp 819 10641
imp 812 10709
imp 10708 10710
all 10711
all 10712
all 10713
all 10714
= 2283 797
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 794 10720
imp 10721 89
imp 10722 600
imp 583 10723
all 10724
all 10725
= 1739 593
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 590 10731
imp 10732 89
imp 819 10733
imp 812 10734
imp 10726 10735
all 10736
all 10737
all 10738
all 10739
all 10740
spec 828 267 2131
spec 10741 127 10742
spec 10715 112 10743
spec 10689 17 10744
spec 10650 1281 10745
spec 10626 5 10746
spec 10599 1 10747
mp 10589 10748 2131
mp 7513 10749 2131
mp 266 10750 2131
mp 10276 10588 10751
mp 10478 10534 10752
intro 10753
= 25 762
imp 10755 89
all 10756
imp 10757 89
imp 1862 89
imp 10759 9668
imp 121 10760
spec 210 5 2131
spec 10761 591 10762
= 737 6
imp 10764 89
all 10765
imp 10766 89
imp 10767 121
spec 340 5 2131
spec 10768 591 10769
mp 7513 10770 2131
mp 10758 10763 10771
mp 10463 10772 2131
mp 1165 10754 10773
mp 1099 2131 10774
intro 10775
* 17 1234
s 10777
+ 10778 1
s 6
* 10780 127
s 10781
= 10779 10782
imp 10783 89
all 10784
imp 10785 89
* 1 10782
+ 10787 10777
= 267 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10786 10793
imp 10794 89
subst 1607 5 591 2131 4245
* 7679 127
s 10797
= 1237 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 1235
= 267 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
* 3090 112
s 10812
= 7 10813
imp 10814 89
all 10815
imp 10816 89
* 1 10813
+ 10818 5
= 127 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10817 10824
imp 10825 89
= 7667 10813
imp 10827 89
all 10828
imp 10829 89
+ 10818 591
= 127 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
+ 3090 1
* 4524 127
s 10840
= 10839 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 762
= 267 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
= 7 10841
imp 10855 89
all 10856
imp 10857 89
+ 10846 5
= 267 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
imp 10866 4743
imp 10854 10867
* 4586 267
s 10869
= 169 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 17
= 584 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
= 7 10870
imp 10884 89
all 10885
imp 10886 89
+ 10875 5
= 584 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 104
imp 10883 10896
all 10897
= 169 10540
imp 10899 89
all 10900
imp 10901 89
+ 10545 17
= 591 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
imp 10553 104
imp 10910 10911
all 10912
all 10913
= 762 534
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 532 10919
imp 10920 89
= 762 689
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 688 10926
imp 10927 89
imp 10928 104
imp 10921 10929
all 10930
all 10931
all 10932
spec 702 112 2131
spec 10933 17 10934
spec 10914 591 10935
spec 10898 584 10936
spec 10868 1 10937
* 3090 267
s 10939
= 7667 10940
imp 10941 89
all 10942
imp 10943 89
* 1 10940
+ 10945 591
= 584 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10944 10951
imp 10952 89
= 10839 3090
imp 10954 89
all 10955
imp 10956 89
+ 4524 1
= 10958 4524
imp 10959 89
all 10960
imp 10961 89
* 4524 584
s 10963
= 7 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 5
= 591 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
imp 10977 10866
imp 10962 10978
spec 10523 591 2131
spec 10979 584 10980
spec 92 1281 2131
mp 10957 10981 10982
mp 10953 10983 2131
mp 10838 10938 10984
= 169 497
imp 10986 89
all 10987
imp 10988 89
* 1 497
+ 10990 17
= 267 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
subst 10998 5 591 2131 2131
mp 10826 10985 10999
subst 10811 584 1 11000 2131
subst 10795 591 5 10796 11001
mp 1099 2131 11002
intro 11003
mp 10463 10776 11004
intro 11005
dne 11006
intro 11007
intro 11008
gen 11009
gen 11010
mp 9235 2131 11011
mp 10251 11012 2131
intro 11013
mp 10254 10461 11014
intro 11015
mp 10257 10418 11016
intro 11017
mp 10416 10417 11018
intro 11019
intro 11020
mp 10280 2131 2131
intro 11022
intro 11023
mp 10282 2131 11024
intro 11025
dne 11026
mp 10280 11021 11027
intro 11028
mp 10251 2131 2131
intro 11030
intro 11031
mp 10282 2131 11032
intro 11033
dne 11034
mp 10251 11029 11035
intro 11036
mp 10283 11037 2131
mp 10382 2131 11038
intro 11039
gen 11040
mp 10285 2131 11041
intro 11042
dne 11043
mp 10353 2131 11044
intro 11045
gen 11046
mp 10288 10327 11047
intro 11048
dne 11049
intro 11050
mp 751 2131 2131
intro 11052
intro 11053
mp 850 2131 11054
intro 11055
dne 11056
mp 751 11051 11057
intro 11058
mp 848 2131 2131
intro 11060
intro 11061
mp 850 2131 11062
intro 11063
dne 11064
mp 848 11059 11065
intro 11066
mp 851 2131 2131
intro 11068
intro 11069
mp 853 2131 11070
intro 11071
dne 11072
mp 851 11067 11073
intro 11074
mp 853 2131 9913
intro 11076
dne 11077
mp 247 11075 11078
intro 11079
mp 854 11080 2131
mp 10263 2131 11081
intro 11082
gen 11083
mp 856 2131 11084
intro 11085
dne 11086
mp 10237 2131 11087
intro 11088
gen 11089
mp 859 2131 11090
intro 11091
dne 11092
intro 11093
gen 11094
gen 11095
gen 11096
mp 903 10211 11097
intro 11098
* 371 591
s 11100
= 7 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 5
= 762 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
imp 11114 89
all 11115
imp 804 89
all 11117
imp 11118 89
= 1234 259
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 257 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
all 11129
spec 408 584 2131
spec 11130 267 11131
spec 11119 5 11132
= 169 11101
imp 11134 89
all 11135
imp 11136 89
+ 11106 17
= 762 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 11137 11143
imp 11144 89
* 633 762
s 11146
= 7 11147
imp 11148 89
all 11149
imp 11150 89
* 1 11147
+ 11152 5
= 795 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11151 11158
imp 11159 89
* 633 584
s 11161
= 169 11162
imp 11163 89
all 11164
imp 11165 89
* 1 11162
+ 11167 17
= 591 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11166 11173
imp 11174 89
= 7 11162
imp 11176 89
all 11177
imp 11178 89
+ 11167 5
= 591 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11179 11185
imp 11186 89
imp 11187 104
imp 11175 11188
* 635 591
s 11190
= 169 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 17
= 762 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
= 7 11191
imp 11205 89
all 11206
imp 11207 89
+ 11196 5
= 762 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11208 11214
imp 11215 89
imp 11216 104
imp 11204 11217
all 11218
* 371 762
s 11220
= 169 11221
imp 11222 89
all 11223
imp 11224 89
* 1 11221
+ 11226 17
= 795 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11225 11232
imp 11233 89
= 7 11221
imp 11235 89
all 11236
imp 11237 89
+ 11226 5
= 795 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11238 11244
imp 11245 89
imp 11246 104
imp 11234 11247
all 11248
all 11249
= 1234 534
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 532 11255
imp 11256 89
= 1234 689
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 688 11262
imp 11263 89
imp 11264 104
imp 11257 11265
all 11266
all 11267
all 11268
spec 702 267 2131
spec 11269 127 11270
spec 11250 17 11271
spec 11219 1 11272
spec 11189 5 11273
= 737 127
imp 11275 89
all 11276
imp 11277 89
= 634 267
imp 11279 89
all 11280
imp 11281 89
imp 11160 11187
imp 11282 11283
imp 755 10619
all 11285
spec 11286 17 2131
spec 11284 1 11287
mp 11278 11288 2131
mp 11114 11289 2131
mp 9619 11274 11290
mp 9801 11291 2131
subst 11160 1 5 11292 2131
mp 11145 2131 11293
intro 11294
gen 11295
mp 11116 11133 11296
intro 11297
dne 11298
intro 11299
intro 11300
intro 11301
gen 11302
gen 11303
gen 11304
gen 11305
gen 11306
gen 11307
gen 11308
mp 829 11099 11309
intro 11310
imp 436 356
imp 317 11312
all 11313
+ 267 17
+ 11315 1
= 11316 5
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11314 11321
imp 11322 89
imp 11323 89
imp 317 11324
imp 11325 89
imp 11326 89
all 11327
+ 584 112
+ 11329 1
= 11330 5
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 359 11335
imp 11336 89
imp 11337 89
imp 317 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
spec 369 113 2131
spec 11343 5 11344
imp 804 266
imp 996 11346
all 11347
all 11348
imp 11349 89
imp 1066 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 771 722
imp 755 11359
all 11360
all 11361
imp 11362 89
all 11363
imp 6627 356
imp 317 11365
all 11366
= 1488 5
imp 11368 89
all 11369
imp 11370 89
imp 804 722
imp 996 11372
all 11373
all 11374
imp 11375 89
all 11376
imp 11377 89
imp 11371 11378
imp 11367 11379
imp 317 11380
imp 10618 722
imp 583 11382
all 11383
all 11384
imp 11385 89
all 11386
imp 11387 89
imp 3699 11388
imp 359 11389
imp 317 11390
all 11391
= 1496 593
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 590 11397
imp 11398 89
imp 11399 722
imp 583 11400
all 11401
all 11402
imp 11403 89
all 11404
imp 11405 89
imp 5987 11406
imp 359 11407
imp 317 11408
all 11409
all 11410
spec 735 127 2131
spec 11411 112 11412
spec 11392 17 11413
spec 11381 1 11414
mp 317 11415 2131
mp 11314 11416 2131
= 1329 11315
imp 11418 89
all 11419
imp 11420 89
= 1488 11329
imp 11422 89
all 11423
imp 11424 89
imp 11334 11371
imp 11425 11426
imp 108 3699
imp 6694 11428
all 11429
spec 125 127 2131
spec 11430 5829 11431
spec 11427 1 11432
= 5829 5829
spec 11419 5 2131
refl 5829
law 11436
mp 11434 11435 11437
intro 11438
mp 11421 11433 11439
mp 11320 11440 2131
mp 6623 11417 11441
imp 10618 266
imp 1165 11443
all 11444
all 11445
imp 11446 89
imp 1718 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
* 635 112
s 11456
= 634 11457
imp 11458 89
all 11459
imp 11460 89
* 1 11457
+ 11462 127
= 5 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11461 11468
imp 11469 89
= 127 10269
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 10267 11475
imp 11476 89
= 112 10269
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 10267 11482
imp 11483 89
imp 11477 11484
imp 996 11485
all 11486
all 11487
imp 11488 89
imp 11470 11489
imp 11490 89
imp 11491 89
all 11492
imp 6627 488
imp 317 11494
all 11495
= 8 584
imp 11497 89
all 11498
imp 11499 89
imp 11500 569
imp 317 11501
all 11502
* 861 127
s 11504
= 169 11505
imp 11506 89
all 11507
imp 11508 89
* 1 11505
+ 11510 17
= 5 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11509 11516
imp 11517 89
= 267 593
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 590 11523
imp 11524 89
imp 11525 607
imp 1165 11526
all 11527
all 11528
imp 11529 89
imp 11518 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 352 11535
imp 11503 11536
imp 565 11537
imp 352 440
imp 317 11539
all 11540
= 5 9794
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 9793 11546
imp 11547 89
= 584 764
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 761 11553
imp 11554 89
= 112 764
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 761 11560
imp 11561 89
imp 11555 11562
imp 583 11563
all 11564
all 11565
imp 11566 89
imp 11548 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 436 11572
imp 11541 11573
imp 432 11574
all 11575
spec 623 1 2131
spec 622 5 11577
spec 11576 112 11578
spec 11538 17 11579
mp 313 11580 2131
mp 11496 11581 2131
= 11330 17
imp 11583 89
all 11584
imp 11585 89
= 113 11329
imp 11587 89
all 11588
imp 11589 89
+ 591 127
= 128 11591
imp 11592 89
all 11593
imp 11594 89
+ 11591 1
= 11596 5
imp 11597 89
all 11598
imp 11599 89
imp 11600 707
imp 11595 11601
imp 108 6623
imp 6858 11603
all 11604
spec 125 17 2131
spec 11605 11315 11606
spec 11602 5 11607
= 5535 11315
spec 11588 267 2131
spec 8892 267 8893
mp 11609 11610 11611
intro 11612
mp 11590 11608 11613
mp 11586 11614 2131
mp 117 11582 11615
imp 10641 266
imp 1277 11617
all 11618
all 11619
imp 11620 89
imp 3052 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
spec 11627 1 2131
imp 804 11484
imp 996 11631
all 11632
all 11633
imp 11634 89
imp 11470 11635
imp 11636 89
spec 11450 17 2131
mp 11470 2131 2131
= 267 10546
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 10544 11644
imp 11645 89
= 127 10546
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 10544 11651
imp 11652 89
imp 11646 11653
imp 9664 11654
= 267 764
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 761 11660
imp 11661 89
imp 11555 11662
imp 1277 11663
all 11664
spec 11665 5 2131
spec 11655 1 11666
mp 996 11667 2131
* 371 795
s 11669
= 7 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 5
= 1234 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
imp 11683 11646
imp 9664 11684
imp 10641 11555
imp 1277 11686
all 11687
spec 11688 5 2131
spec 11685 1 11689
mp 996 11690 2131
mp 804 11691 2131
mp 11477 11668 11692
intro 11693
intro 11694
gen 11695
gen 11696
mp 11634 11639 11697
intro 11698
mp 11637 11638 11699
intro 11700
mp 11452 11630 11701
intro 11702
intro 11703
mp 11488 2131 2131
intro 11705
intro 11706
mp 11490 2131 11707
intro 11708
dne 11709
mp 11488 11704 11710
intro 11711
intro 11639
intro 11713
mp 11490 2131 11714
intro 11715
dne 11716
mp 11470 11712 11717
intro 11718
mp 11491 11719 2131
mp 11629 2131 11720
intro 11721
gen 11722
mp 11493 11616 11723
intro 11724
dne 11725
mp 11455 2131 11726
intro 11727
gen 11728
mp 11364 11442 11729
intro 11730
dne 11731
intro 11732
mp 11320 2131 2131
intro 11734
intro 11735
mp 11322 2131 11736
intro 11737
dne 11738
mp 11320 11733 11739
intro 11740
mp 11314 2131 2131
intro 11742
intro 11743
mp 11322 2131 11744
intro 11745
dne 11746
mp 11314 11741 11747
intro 11748
mp 11323 2131 2131
intro 11750
intro 11751
mp 11325 2131 11752
intro 11753
dne 11754
mp 11323 11749 11755
intro 11756
mp 317 2131 2131
intro 11758
intro 11759
mp 11325 2131 11760
intro 11761
dne 11762
mp 317 11757 11763
intro 11764
mp 11326 11765 2131
mp 11358 2131 11766
intro 11767
gen 11768
mp 11328 11345 11769
intro 11770
dne 11771
gen 11772
gen 11773
gen 11774
gen 11775
mp 788 11311 11776
intro 11777
= 169 127
imp 11779 89
all 11780
imp 11781 89
imp 771 11484
imp 11782 11783
all 11784
all 11785
imp 11786 89
all 11787
imp 11788 89
imp 352 11789
all 11790
= 25 17
imp 11792 89
all 11793
imp 11794 89
spec 11790 5 2131
spec 92 5 2131
mp 11795 11796 11797
intro 11798
= 169 633
imp 11800 89
all 11801
imp 11802 89
imp 11803 11783
all 11804
all 11805
imp 11806 89
all 11807
imp 11808 89
imp 495 11809
imp 11790 11810
all 11811
= 2 17
imp 11813 89
all 11814
imp 11815 89
imp 251 723
all 11817
all 11818
imp 11819 89
all 11820
imp 11821 89
imp 11816 11822
ind 11790
= 0 259
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 257 11829
imp 11830 89
imp 10276 11831
imp 251 11832
all 11833
all 11834
spec 11820 0 2131
= 169 17
imp 11837 89
all 11838
imp 11839 89
spec 181 5 2131
= 737 0
imp 11842 89
all 11843
imp 11844 89
imp 97 9668
imp 11845 11846
spec 9681 0 9682
spec 11847 5 11848
mp 251 11849 2131
spec 97 5 2131
mp 11816 11850 11851
mp 11840 11841 11852
intro 11853
dne 11854
intro 11855
intro 11856
gen 11857
gen 11858
mp 11835 11836 11859
intro 11860
intro 11861
mp 11823 11824 11862
mp 352 2131 2131
imp 804 607
imp 3870 11865
all 11866
all 11867
imp 11868 89
all 11869
imp 11870 89
imp 10553 89
all 11872
imp 771 89
all 11874
imp 11875 89
= 795 259
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 257 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
all 11886
spec 408 267 2131
spec 11887 127 11888
spec 11876 5 11889
imp 10618 11562
imp 865 11891
all 11892
all 11893
imp 11894 89
all 11895
imp 11896 89
* 633 267
s 11898
= 169 11899
imp 11900 89
all 11901
imp 11902 89
* 1 11899
+ 11904 17
= 5 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11903 11910
imp 11911 89
imp 11662 11562
imp 755 11913
all 11914
all 11915
imp 11916 89
imp 11912 11917
imp 11918 89
imp 11919 89
all 11920
imp 6627 6636
imp 317 11922
all 11923
* 635 584
s 11925
= 169 11926
imp 11927 89
all 11928
imp 11929 89
* 1 11926
+ 11931 17
= 5 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11930 11937
imp 11938 89
= 584 797
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 794 11944
imp 11945 89
= 112 797
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 794 11951
imp 11952 89
imp 11946 11953
imp 996 11954
all 11955
all 11956
imp 11957 89
imp 11939 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 6627 11963
imp 11924 11964
imp 5368 11965
imp 352 6649
imp 317 11967
all 11968
= 5 11138
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11137 11974
imp 11975 89
= 591 10611
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 10609 11981
imp 11982 89
= 112 10611
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 10609 11988
imp 11989 89
imp 11983 11990
imp 583 11991
all 11992
all 11993
imp 11994 89
imp 11976 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 11500 12000
imp 11969 12001
imp 6016 12002
all 12003
= 762 593
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 590 12009
imp 12010 89
imp 12011 607
imp 583 12012
all 12013
all 12014
imp 12015 89
imp 579 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 352 12021
imp 572 12022
imp 565 12023
all 12024
all 12025
spec 623 5 2131
spec 12026 112 12027
spec 12004 17 12028
spec 11966 1 12029
mp 432 12030 2131
= 8 591
imp 12032 89
all 12033
imp 12034 89
imp 12035 6636
imp 317 12036
spec 12037 1 2131
mp 317 12038 2131
= 128 584
imp 12040 89
all 12041
imp 12042 89
= 25 267
imp 12044 89
all 12045
imp 12046 89
imp 6623 108
imp 12047 12048
spec 125 1 2131
spec 124 112 12050
spec 12049 267 12051
mp 436 12052 2131
mp 12043 12053 2131
mp 11500 12039 12054
intro 12055
intro 12056
gen 12057
mp 443 12031 12058
= 1731 127
imp 12060 89
all 12061
imp 12062 89
imp 5987 108
imp 10758 12064
spec 124 584 12050
spec 12065 112 12066
* 633 591
s 12068
= 7 12069
imp 12070 89
all 12071
imp 12072 89
* 1 12069
+ 12074 5
= 762 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 12073 12080
imp 12081 89
= 8 762
imp 12083 89
all 12084
imp 12085 89
imp 12082 12086
= 8 795
imp 12088 89
all 12089
imp 12090 89
imp 804 12091
all 12092
= 8 1234
imp 12094 89
all 12095
imp 12096 89
imp 11126 12097
all 12098
all 12099
spec 628 584 2131
spec 12100 267 12101
spec 12093 17 12102
spec 12087 1 12103
mp 10553 12104 2131
mp 12035 12067 12105
mp 12063 12106 2131
mp 436 12059 12107
imp 10641 11953
imp 6442 12109
all 12110
all 12111
imp 12112 89
all 12113
imp 12114 89
spec 12113 1 2131
= 5 267
imp 12117 89
= 737 591
imp 12119 89
all 12120
imp 12121 89
= 584 11239
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 11238 12127
imp 12128 89
= 127 11239
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 11238 12134
imp 12135 89
imp 12129 12136
imp 12122 12137
= 267 10611
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 10609 12143
imp 12144 89
imp 11983 12145
imp 1165 12146
all 12147
spec 12148 5 2131
spec 12138 1 12149
mp 755 12150 2131
* 371 1234
s 12152
= 7 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 5
= 1496 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
imp 12166 12129
imp 12122 12167
imp 10665 11983
imp 1165 12169
all 12170
spec 12171 5 2131
spec 12168 1 12172
mp 755 12173 2131
mp 10618 12174 2131
mp 11662 12151 12175
intro 12176
= 25 584
imp 12178 89
all 12179
imp 12180 89
spec 10761 267 10762
spec 10768 267 10769
mp 865 12183 2131
mp 12181 12182 12184
mp 12118 12185 2131
mp 755 12177 12186
mp 11562 2131 12187
intro 12188
* 6 762
s 12190
= 169 12191
imp 12192 89
all 12193
imp 12194 89
* 1 12191
+ 12196 17
= 127 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12195 12202
imp 12203 89
subst 1607 5 267 2131 4245
* 861 795
s 12206
= 7 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 5
= 1234 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
* 1281 762
s 12221
= 7 12222
imp 12223 89
all 12224
imp 12225 89
* 1 12222
+ 12227 5
= 127 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 12226 12233
imp 12234 89
= 634 12207
imp 12236 89
all 12237
imp 12238 89
+ 12212 127
= 1234 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 12239 12245
imp 12246 89
* 1281 1234
s 12248
= 1706 12249
imp 12250 89
all 12251
imp 12252 89
* 1 12249
+ 12254 267
= 1496 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12253 12260
imp 12261 89
= 7 12249
imp 12263 89
all 12264
imp 12265 89
+ 12254 5
= 1496 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12266 12272
imp 12273 89
imp 12274 6628
imp 12262 12275
* 3090 1496
s 12277
= 169 12278
imp 12279 89
all 12280
imp 12281 89
* 1 12278
+ 12283 17
= 1739 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12282 12289
imp 12290 89
= 7 12278
imp 12292 89
all 12293
imp 12294 89
+ 12283 5
= 1739 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12295 12301
imp 12302 89
imp 12303 104
imp 12291 12304
all 12305
* 371 1739
s 12307
= 169 12308
imp 12309 89
all 12310
imp 12311 89
* 1 12308
+ 12313 17
= 2155 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12312 12319
imp 12320 89
= 7 12308
imp 12322 89
all 12323
imp 12324 89
+ 12313 5
= 2155 12326
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12325 12331
imp 12332 89
imp 12333 104
imp 12321 12334
all 12335
all 12336
= 2283 534
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 532 12342
imp 12343 89
= 2283 689
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 688 12349
imp 12350 89
imp 12351 104
imp 12344 12352
all 12353
all 12354
all 12355
spec 702 795 2131
spec 12356 762 12357
spec 12337 267 12358
spec 12306 112 12359
spec 12276 1 12360
mp 12247 12361 2131
mp 12220 12362 2131
subst 12235 112 1 12363 2131
intro 12364
* 6 1234
s 12366
= 169 12367
imp 12368 89
all 12369
imp 12370 89
* 1 12367
+ 12372 17
= 1496 12373
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 12371 12378
imp 12379 89
subst 3811 267 5 12205 3813
subst 12380 5 267 12381 2131
mp 12220 12365 12382
subst 12204 267 5 12205 12383
mp 11562 2131 12384
intro 12385
mp 12118 12189 12386
intro 12387
dne 12388
intro 12389
intro 12390
gen 12391
gen 12392
mp 11894 12116 12393
intro 12394
intro 12395
mp 11916 2131 2131
intro 12397
intro 12398
mp 11918 2131 12399
intro 12400
dne 12401
mp 11916 12396 12402
intro 12403
mp 11912 2131 2131
intro 12405
intro 12406
mp 11918 2131 12407
intro 12408
dne 12409
mp 11912 12404 12410
intro 12411
mp 11919 12412 2131
mp 12115 2131 12413
intro 12414
gen 12415
mp 11921 12108 12416
intro 12417
dne 12418
mp 11897 2131 12419
intro 12420
gen 12421
mp 11873 11890 12422
intro 12423
dne 12424
mp 11871 2131 12425
intro 12426
gen 12427
mp 11788 11864 12428
intro 12429
dne 12430
intro 12431
= 25 168
imp 12433 89
all 12434
imp 12435 89
imp 186 108
imp 12436 12437
spec 124 193 12050
spec 12438 17 12439
spec 102 1 2131
mp 102 12440 12441
mp 495 12442 2131
mp 352 12432 12443
intro 12444
intro 12445
gen 12446
mp 11812 11863 12447
mp 11791 11799 12448
intro 12449
intro 12450
intro 12451
gen 12452
gen 12453
gen 12454
gen 12455
mp 736 11778 12456
intro 12457
+ 542 5
= 12459 267
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 688 12464
imp 12465 89
+ 542 17
= 12467 267
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 532 12472
imp 12473 89
= 737 11899
imp 12475 89
all 12476
imp 12477 89
* 11899 1
+ 12479 112
= 12480 584
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
= 7 11899
imp 12488 89
all 12489
imp 12490 89
+ 12479 5
= 12492 584
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
imp 12491 12497
imp 12498 89
imp 12499 1862
imp 12487 12500
* 11926 1
+ 12502 17
= 12503 591
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 11930 12508
imp 12509 89
= 7 11926
imp 12511 89
all 12512
imp 12513 89
+ 12502 5
= 12515 591
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12522 104
imp 12510 12523
all 12524
= 659 762
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 658 12530
imp 12531 89
= 377 762
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 375 12537
imp 12538 89
imp 12539 104
imp 12532 12540
all 12541
all 12542
spec 678 127 2131
spec 12543 252 12544
spec 12525 5 12545
spec 12501 1 12546
+ 11904 5
= 584 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12491 12553
imp 12554 89
imp 12555 12499
* 586 1
+ 12557 5
= 12558 591
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 590 12563
imp 12564 89
imp 600 12565
all 12566
= 762 259
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 257 12572
imp 12573 89
= 391 762
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 257 12579
imp 12580 89
imp 12574 12581
all 12582
all 12583
spec 683 127 2131
spec 12584 112 12585
spec 12567 17 12586
spec 12556 5 12587
mp 541 12588 2131
mp 12474 12547 12589
spec 12556 1 12587
mp 696 12591 2131
mp 12466 12590 12592
intro 12593
intro 12594
gen 12595
gen 12596
gen 12597
gen 12598
gen 12599
mp 703 12458 12600
intro 12601
mp 257 2131 2131
intro 12603
intro 12604
mp 265 2131 12605
intro 12606
dne 12607
mp 257 2131 12608
mp 263 2131 2131
intro 12610
intro 12611
mp 265 2131 12612
intro 12613
dne 12614
spec 12469 1 2131
* 500 5
+ 12617 17
= 12618 1
subst 3652 127 259 2131 3654
= 12618 42
= 542 533
spec 66 253 2131
spec 12622 1 12623
refl 391
law 12625
subst 12621 390 258 12624 12626
subst 12619 259 127 12620 12627
mp 392 12616 12628
intro 12629
mp 12471 2131 12630
intro 12631
gen 12632
mp 262 12615 12633
intro 12634
dne 12635
mp 395 12609 12636
intro 12637
intro 12638
gen 12639
gen 12640
gen 12641
gen 12642
mp 684 12602 12643
intro 12644
imp 645 89
all 12646
+ 640 17
= 641 12648
= 2641 1842
= 127 112
imp 12650 12651
= 8871 13
= 267 5
imp 12653 12654
all 12655
spec 46 112 2131
spec 12656 17 12657
spec 12652 640 12658
+ 9476 127
= 12660 1
* 635 1
+ 12662 112
+ 9476 112
= 12663 12664
imp 352 1862
imp 121 12666
spec 214 5 2131
spec 12667 1 12668
= 737 635
imp 12670 89
all 12671
imp 12672 89
= 634 861
imp 12674 89
all 12675
imp 12676 89
+ 1016 112
= 12678 584
+ 12662 127
= 12680 584
imp 12681 204
imp 12679 12682
imp 12677 12683
= 1706 1281
imp 12685 89
all 12686
imp 12687 89
+ 1169 127
= 12689 591
* 861 1
+ 12691 267
= 12692 591
imp 12693 204
imp 12690 12694
imp 12688 12695
all 12696
= 3040 3090
imp 12698 89
all 12699
imp 12700 89
+ 1282 267
= 12702 762
* 1281 1
+ 12704 17
= 12705 762
imp 12706 204
imp 12703 12707
imp 12701 12708
all 12709
all 12710
= 634 4524
imp 12712 89
all 12713
imp 12714 89
+ 3091 112
= 12716 795
* 3090 1
+ 12718 17
= 12719 795
imp 12720 204
imp 12717 12721
imp 12715 12722
all 12723
all 12724
all 12725
= 641 1234
= 644 1234
imp 12728 204
imp 12727 12729
imp 639 12730
all 12731
all 12732
all 12733
all 12734
spec 653 267 2131
spec 12735 127 12736
spec 12726 17 12737
spec 12711 112 12738
spec 12697 1 12739
spec 12684 5 12740
mp 12673 12741 2131
mp 645 12742 2131
mp 642 12743 2131
mp 108 12669 12744
= 1706 861
imp 12746 89
all 12747
imp 12748 89
= 12660 584
= 12663 584
imp 12751 352
imp 12750 12752
imp 12749 12753
= 3040 1281
imp 12755 89
all 12756
imp 12757 89
+ 1169 267
= 12759 591
+ 12691 127
= 12761 591
imp 12762 204
imp 12760 12763
imp 12758 12764
all 12765
= 7667 3090
imp 12767 89
all 12768
imp 12769 89
+ 1282 584
= 12771 762
imp 12772 12707
imp 12770 12773
all 12774
all 12775
spec 12726 112 12737
spec 12776 17 12777
spec 12766 5 12778
spec 12754 1 12779
mp 639 12780 2131
mp 642 12781 2131
mp 645 12782 2131
mp 204 12745 12783
subst 1607 5 1 12784 4245
subst 1913 1 5 12785 3605
refl 12648
law 12787
subst 12665 5 1 12786 12788
= 1 12678
refl 644
law 12791
subst 12790 644 267 2131 12792
subst 3695 644 12648 12789 12793
subst 12661 267 12648 12794 2131
mp 12649 12659 12795
mp 9357 2131 12796
intro 12797
gen 12798
mp 12647 2131 12799
intro 12800
dne 12801
mp 37 2131 12802
intro 12803
gen 12804
mp 662 2131 12805
intro 12806
dne 12807
intro 12808
mp 670 2131 2131
intro 12810
intro 12811
mp 672 2131 12812
intro 12813
dne 12814
mp 670 12809 12815
intro 12816
mp 375 2131 2131
intro 12818
intro 12819
mp 672 2131 12820
intro 12821
dne 12822
mp 375 12817 12823
intro 12824
mp 673 12825 2131
intro 12826
mp 663 2131 2131
intro 12828
intro 12829
mp 665 2131 12830
intro 12831
dne 12832
mp 663 12827 12833
intro 12834
mp 658 2131 2131
intro 12836
intro 12837
mp 665 2131 12838
intro 12839
dne 12840
mp 658 12835 12841
intro 12842
mp 666 12843 2131
intro 12844
intro 12845
gen 12846
gen 12847
gen 12848
gen 12849
mp 679 12645 12850
intro 12851
s 12660
+ 12853 1
= 12854 12660
imp 12855 89
all 12856
imp 12857 89
spec 181 641 2131
+ 12678 1
= 12860 12660
imp 12861 89
all 12862
imp 12863 89
= 12854 12678
imp 12865 89
all 12866
imp 12867 89
+ 9839 267
s 12869
+ 12870 1
* 861 17
+ 12872 127
= 12871 12873
imp 12874 89
all 12875
imp 12876 89
+ 12873 1
= 12878 5
imp 12879 89
all 12880
imp 12881 89
= 12871 5
imp 12883 89
all 12884
imp 12885 89
imp 12882 12886
imp 12877 12887
* 1281 127
+ 12889 584
s 12890
+ 12891 1
= 12892 17
imp 12893 89
all 12894
imp 12895 89
= 12892 5
imp 12897 89
all 12898
imp 12899 89
imp 108 12900
imp 12896 12901
all 12902
s 641
spec 125 12904 2131
spec 12903 644 12905
spec 12888 641 12906
+ 9476 635
+ 12908 1
= 12909 12678
imp 12910 89
all 12911
imp 12912 89
= 12854 12908
imp 12914 89
all 12915
imp 12916 89
+ 9839 861
= 12871 12918
imp 12919 89
all 12920
imp 12921 89
+ 12918 1
= 12923 5
imp 12924 89
all 12925
imp 12926 89
imp 12927 12886
imp 12922 12928
+ 640 633
spec 12903 12930 12905
spec 12929 644 12931
+ 9476 633
+ 12933 1
= 12934 12908
imp 12935 89
all 12936
imp 12937 89
= 12854 12933
imp 12939 89
all 12940
imp 12941 89
+ 9839 635
= 12871 12943
imp 12944 89
all 12945
imp 12946 89
+ 12943 1
= 12948 5
imp 12949 89
all 12950
imp 12951 89
imp 12952 12886
imp 12947 12953
+ 640 371
spec 12903 12955 12905
spec 12954 12930 12956
= 12904 12955
= 12853 1
imp 12959 12886
spec 110 12904 2131
spec 12960 12955 12961
= 1 12933
addS 640 112
law 12964
refl 12955
law 12966
subst 12963 12955 12904 12965 12967
mp 12958 12962 12968
mp 12942 12957 12969
+ 9476 1
= 12971 9476
imp 12972 89
all 12973
imp 12974 89
+ 9839 1
= 12976 9839
imp 12977 89
all 12978
imp 12979 89
= 1706 5
imp 12981 89
all 12982
imp 12983 89
+ 9839 5
= 12948 12985
imp 12986 89
all 12987
imp 12988 89
imp 12984 12989
imp 12980 12990
+ 12889 1
= 12992 12889
imp 12993 89
all 12994
imp 12995 89
+ 12889 17
+ 12997 1
+ 12889 5
= 12998 12999
imp 13000 89
all 13001
imp 13002 89
imp 108 13003
imp 12996 13004
all 13005
+ 10939 1
= 13007 112
imp 13008 89
all 13009
imp 13010 89
+ 10939 17
+ 13012 1
= 13013 135
imp 13014 89
all 13015
imp 13016 89
imp 108 13017
imp 13011 13018
all 13019
all 13020
spec 144 640 2131
spec 13021 640 13022
spec 13006 371 13023
spec 12991 633 13024
spec 92 640 2131
mp 12975 13025 13026
mp 639 13027 2131
mp 12938 12970 13028
mp 12917 12932 13029
+ 1016 1
= 13031 12678
imp 13032 89
all 13033
imp 13034 89
= 12909 1016
imp 13036 89
all 13037
imp 13038 89
= 12923 12872
imp 13040 89
all 13041
imp 13042 89
+ 12872 1
= 13044 5
imp 13045 89
all 13046
imp 13047 89
imp 13048 12927
imp 13043 13049
+ 12889 1281
+ 13051 1
= 13052 17
imp 13053 89
all 13054
imp 13055 89
= 13052 5
imp 13057 89
all 13058
imp 13059 89
imp 108 13060
imp 13056 13061
all 13062
spec 125 12930 2131
spec 13063 643 13064
spec 13050 644 13065
* 635 168
+ 13067 1
= 13068 1016
imp 13069 89
all 13070
imp 13071 89
= 12909 13067
imp 13073 89
all 13074
imp 13075 89
* 861 371
= 12923 13077
imp 13078 89
all 13079
imp 13080 89
+ 13077 1
= 13082 5
imp 13083 89
all 13084
imp 13085 89
imp 13086 12927
imp 13081 13087
* 633 6
spec 13063 13089 13064
spec 13088 643 13090
= 12930 13089
= 12908 1
imp 13093 12927
spec 110 12930 2131
spec 13094 13089 13095
= 1 13067
mulS 633 5
law 13098
refl 13089
law 13100
subst 13097 13089 12930 13099 13101
mp 13092 13096 13102
mp 13076 13091 13103
= 13082 1169
imp 13105 89
all 13106
imp 13107 89
imp 9668 13108
imp 9838 13109
= 7667 1281
imp 13111 89
all 13112
imp 13113 89
* 1281 17
+ 13115 1
= 13116 1282
imp 13117 89
all 13118
imp 13119 89
imp 108 13120
imp 13114 13121
all 13122
= 10839 112
imp 13124 89
all 13125
imp 13126 89
* 3090 17
+ 13128 1
= 13129 148
imp 13130 89
all 13131
imp 13132 89
imp 108 13133
imp 13127 13134
all 13135
all 13136
spec 157 633 2131
spec 13137 633 13138
spec 13123 6 13139
spec 13110 1 13140
mp 9834 13141 9872
mp 186 13142 2131
mp 13072 13104 13143
mp 13039 13066 13144
= 644 644
spec 13033 17 2131
mp 13146 13147 12792
intro 13148
mp 13035 13145 13149
mp 12913 13030 13150
mp 12868 12907 13151
= 644 641
= 12678 1
imp 13154 12882
spec 110 644 2131
spec 13155 641 13156
= 1 12660
refl 641
law 13159
subst 13158 641 267 2131 13160
subst 13154 267 641 13161 2131
mp 13153 13157 13162
mp 12864 13152 13163
mp 12858 12859 13164
intro 13165
imp 204 89
spec 631 1 2131
spec 630 5 13168
mp 13167 13169 2131
mp 186 13166 13170
intro 13171
dne 13172
intro 13173
intro 13174
intro 13175
gen 13176
gen 13177
gen 13178
gen 13179
gen 13180
gen 13181
mp 654 12852 13182
intro 13183
imp 1913 89
spec 210 1 2131
spec 209 5 13186
imp 360 352
spec 206 5 2131
spec 13188 1 13189
mp 200 13190 2131
mp 204 13187 13191
imp 1862 121
spec 110 5 2131
spec 13193 1 13194
subst 1913 1 5 2131 3605
mp 104 13195 13196
mp 108 2131 13197
intro 13198
mp 13185 13192 13199
intro 13200
gen 13201
gen 13202
mp 632 13184 13203
intro 13204
+ 5 258
= 13206 127
spec 12045 258 2131
* 5 500
+ 17 13209
= 13210 1
= 25 42
spec 15 5 2131
spec 13212 258 13213
subst 13211 259 127 12620 13214
mp 13207 13208 13215
intro 13216
mp 12047 2131 13217
intro 13218
gen 13219
mp 262 12615 13220
intro 13221
dne 13222
intro 13223
gen 13224
gen 13225
gen 13226
gen 13227
mp 629 13205 13228
intro 13229
= 7 127
imp 13231 89
all 13232
imp 13233 89
* 6 267
s 13235
* 13236 1
* 11899 17
s 13238
= 13237 13239
imp 13240 89
all 13241
imp 13242 89
imp 13234 13243
all 13244
imp 13245 89
all 13246
imp 204 440
imp 317 13248
all 13249
* 6 584
s 13251
* 13252 1
* 10540 17
s 13254
= 13253 13255
imp 13256 89
all 13257
imp 13258 89
imp 495 13259
all 13260
imp 13261 89
all 13262
imp 13263 89
imp 13250 13264
imp 432 13265
spec 514 17 2131
spec 13266 5 13267
mp 565 13268 2131
mp 572 13269 2131
+ 11904 112
= 5 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 12478 13276
imp 13277 89
imp 771 11562
imp 755 13279
all 13280
all 13281
imp 13282 89
imp 13278 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
s 12617
* 499 267
+ 13290 17
* 13289 13291
+ 267 13292
= 13293 534
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 532 13298
imp 13299 89
* 11926 112
s 13301
* 11925 591
+ 13303 127
* 13302 13304
+ 591 13305
= 13306 593
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 590 13311
imp 13312 89
imp 600 13313
imp 583 13314
all 13315
all 13316
imp 13317 89
imp 13300 13318
imp 13319 89
s 390
* 252 127
+ 13322 5
* 13321 13323
+ 127 13324
spec 13286 13325 2131
= 25 499
imp 13327 89
all 13328
imp 13329 89
imp 121 10767
spec 175 5 2131
spec 13331 252 13332
= 128 499
imp 13334 89
all 13335
imp 13336 89
imp 6623 121
imp 6831 13338
imp 108 707
imp 1314 13340
all 13341
spec 125 5 2131
spec 13342 112 13343
spec 13339 252 13344
mp 6619 13345 2131
+ 10439 1
= 13347 499
imp 13348 89
all 13349
imp 13350 89
= 128 10439
imp 13352 89
all 13353
imp 13354 89
* 51 267
= 1329 13356
imp 13357 89
all 13358
imp 13359 89
+ 13356 1
= 13361 5
imp 13362 89
all 13363
imp 13364 89
imp 13365 6623
imp 13360 13366
imp 108 11371
imp 6676 13368
all 13369
spec 125 112 2131
spec 13370 9966 13371
spec 13367 252 13372
= 112 9966
imp 6628 6623
spec 110 112 2131
spec 13375 9966 13376
= 1 10439
spec 56 112 2131
refl 9966
law 13380
subst 13378 9966 112 13379 13381
mp 13374 13377 13382
mp 13355 13373 13383
= 128 127
imp 13385 89
all 13386
imp 13387 89
= 304 371
imp 13389 89
all 13390
imp 13391 89
= 304 633
imp 13393 89
all 13394
imp 13395 89
= 13361 640
imp 13397 89
all 13398
imp 13399 89
imp 6623 13400
imp 13396 13401
= 304 635
imp 13403 89
all 13404
imp 13405 89
+ 9562 1
= 13407 1016
imp 13408 89
all 13409
imp 13410 89
imp 108 13411
imp 13406 13412
all 13413
= 13407 148
imp 13415 89
all 13416
imp 13417 89
imp 108 13418
imp 565 13419
all 13420
all 13421
spec 157 51 2131
spec 13422 168 13423
spec 13414 112 13424
spec 13402 112 13425
spec 308 17 2131
mp 13392 13426 13427
spec 92 112 2131
mp 13388 13428 13429
mp 13351 13384 13430
mp 13337 13346 13431
mp 13330 13333 13432
mp 532 2131 13433
* 1 13323
+ 13435 127
* 13436 253
+ 13437 5
= 13325 13438
spec 13295 13436 2131
s 542
* 13441 13291
+ 267 13442
* 1 13291
+ 13444 267
* 13445 500
+ 13446 17
= 13443 13447
s 12479
* 11898 584
+ 13450 5
* 13449 13451
+ 584 13452
* 1 13451
+ 13454 584
* 13455 11899
+ 13456 5
= 13453 13457
all 13458
s 12502
* 11925 17
+ 13461 5
* 13460 13462
+ 17 13463
* 1 13462
+ 13465 17
* 13466 11926
+ 13467 5
= 13464 13468
all 13469
all 13470
spec 527 252 2131
spec 13471 127 13472
spec 13459 5 13473
spec 13448 1 13474
mp 13439 13440 13475
intro 13476
mp 13297 13434 13477
intro 13478
mp 13300 2131 13479
= 12557 13305
imp 13481 89
all 13482
imp 13483 89
* 11101 1
= 13485 5
imp 13486 89
all 13487
imp 13488 89
+ 762 5
= 13490 11138
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 11137 13495
imp 13496 89
imp 13489 13497
imp 11145 13498
+ 13450 112
* 13239 13500
= 169 11147
imp 13502 89
all 13503
imp 13504 89
+ 11152 17
= 795 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
* 11147 1
= 13514 5
imp 13515 89
all 13516
imp 13517 89
+ 795 5
= 13519 13506
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13505 13524
imp 13525 89
imp 13518 13526
imp 13513 13527
all 13528
= 169 11670
imp 13530 89
all 13531
imp 13532 89
+ 11675 17
= 1234 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13533 13539
imp 13540 89
* 11670 1
= 13542 5
imp 13543 89
all 13544
imp 13545 89
+ 1234 5
= 13547 13534
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13533 13552
imp 13553 89
imp 13546 13554
imp 13541 13555
all 13556
all 13557
= 1496 534
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 532 13563
imp 13564 89
+ 1496 5
= 13566 534
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 532 13571
imp 13572 89
imp 546 13573
imp 13565 13574
all 13575
all 13576
all 13577
spec 560 584 2131
spec 13578 267 13579
spec 13558 5 13580
spec 13529 1 13581
spec 13499 13501 13582
mp 600 13583 2131
= 12557 13302
imp 13585 89
all 13586
imp 13587 89
* 861 591
s 13589
* 13590 127
s 13591
= 13485 13592
imp 13593 89
all 13594
imp 13595 89
* 13592 5
= 13485 13597
imp 13598 89
all 13599
imp 13600 89
imp 13596 13601
= 13514 17
imp 13603 89
all 13604
imp 13605 89
= 13514 69
imp 13607 89
all 13608
imp 13609 89
imp 13606 13610
all 13611
spec 337 13236 2131
spec 13612 13239 13613
spec 13602 13500 13614
= 7 584
imp 13616 89
all 13617
imp 13618 89
* 6 591
s 13620
* 13621 1
= 13622 13592
imp 13623 89
all 13624
imp 13625 89
imp 13619 13626
spec 13627 5 2131
mp 583 13628 2131
mp 13588 13615 13629
mp 13484 13584 13630
intro 13631
intro 13632
gen 13633
gen 13634
mp 13317 13480 13635
intro 13636
mp 13320 13326 13637
intro 13638
mp 13288 2131 13639
intro 13640
gen 13641
mp 13247 13270 13642
intro 13643
dne 13644
intro 13645
intro 13646
intro 13647
gen 13648
gen 13649
gen 13650
gen 13651
mp 624 13230 13652
intro 13653
mp 532 2131 2131
intro 13655
intro 13656
mp 540 2131 13657
intro 13658
dne 13659
mp 532 2131 13660
mp 538 2131 2131
intro 13662
intro 13663
mp 540 2131 13664
intro 13665
dne 13666
+ 584 17
= 13668 13271
imp 13669 89
all 13670
imp 13671 89
= 12479 17
imp 13673 89
all 13674
+ 591 112
+ 11931 127
= 13676 13677
imp 13678 89
all 13679
imp 13680 89
* 8 11899
+ 13682 112
= 13668 13683
spec 13679 8 2131
* 18 11926
+ 13686 127
= 1842 13687
* 5 11899
+ 13689 112
= 1 591
refl 584
law 13692
subst 13691 584 13690 2131 13693
* 17 11926
+ 13695 127
+ 13696 1
= 13697 13687
* 11926 5
= 1 13699
refl 12479
law 13701
subst 13700 12479 17 2131 13702
subst 2568 17 12479 13703 2570
+ 13696 13699
= 13705 1
* 1 8076
* 5 8076
+ 268 112
+ 13708 13709
+ 5 13710
+ 3708 13711
+ 13707 13712
+ 1 13713
= 1 13687
= 13687 1
+ 13708 268
+ 5 13717
+ 3708 13718
+ 13707 13719
+ 1 13720
+ 13721 112
* 267 584
* 5 13723
* 17 13723
+ 13725 5959
+ 17 13726
+ 922 13727
+ 13724 13728
+ 5 13729
+ 13730 127
= 13731 1
+ 13720 112
+ 1 13733
+ 13729 127
+ 5 13735
= 13736 8
= 13735 1
+ 13719 112
+ 13707 13739
+ 13728 127
+ 13724 13741
+ 13724 1
= 13742 13743
= 13741 1
+ 13718 112
+ 3708 13746
+ 13727 127
+ 922 13748
+ 922 1
= 13749 13750
= 13748 1
+ 13717 112
+ 5 13753
+ 13726 127
+ 17 13755
= 13756 25
+ 13726 1
+ 5959 1
+ 13725 13759
= 13758 13760
* 584 591
* 112 13762
+ 13763 5
+ 13764 1
+ 13763 8
= 13765 13766
all 13767
spec 23 13708 2131
spec 13768 268 13769
spec 13761 112 13770
refl 13754
law 13772
subst 13757 13753 13710 13771 13773
+ 13727 1
+ 17 13758
= 13775 13776
+ 112 8
= 159 13778
all 13779
spec 23 5 2131
spec 13780 13717 13781
spec 13777 112 13782
subst 13752 13754 13711 13774 13783
refl 13747
law 13785
subst 13751 13746 13711 13784 13786
+ 13728 1
+ 922 13775
= 13788 13789
+ 7438 5
+ 13791 1
+ 7438 8
= 13792 13793
all 13794
spec 23 3708 2131
spec 13795 13718 13796
spec 13790 112 13797
subst 13745 13747 13712 13787 13798
refl 13740
law 13800
subst 13744 13739 13712 13799 13801
+ 13729 1
+ 13724 13788
= 13803 13804
* 17 13762
+ 13806 5
+ 13807 1
+ 13806 8
= 13808 13809
all 13810
spec 23 13707 2131
spec 13811 13719 13812
spec 13805 112 13813
subst 13738 13740 13713 13802 13814
refl 13734
law 13816
subst 13737 13733 13713 13815 13817
+ 13730 1
+ 5 13803
= 13819 13820
spec 23 1 2131
spec 22 13720 13822
spec 13821 112 13823
subst 13732 13734 13714 13818 13824
= 13687 2641
= 13686 1
+ 8076 267
+ 51 13828
* 13 13829
+ 5 17
+ 13723 584
+ 51 13832
* 13831 13833
= 13834 1
+ 13707 3708
+ 1 13836
+ 13837 13718
+ 13724 922
+ 5 13839
+ 13840 13727
= 13841 1
+ 13836 13718
+ 1 13843
+ 13839 13727
+ 5 13845
= 13846 8
+ 13839 1
+ 13724 13750
= 13848 13849
spec 13811 3708 13812
spec 13850 13718 13851
refl 13844
law 13853
subst 13847 13843 13720 13852 13854
+ 13840 1
+ 5 13848
= 13856 13857
spec 22 13836 13822
spec 13858 13718 13859
subst 13842 13844 13721 13855 13860
* 1 13829
* 5 13829
+ 13862 13863
* 5 13833
* 17 13833
+ 13865 13866
= 13867 1
+ 13837 13863
+ 13840 13866
= 13870 13856
= 13866 1
* 5 13828
+ 2005 13873
* 17 51
* 17 13832
+ 13875 13876
= 13877 1
+ 5 13873
+ 17 13876
= 13880 25
+ 13723 1
* 17 13882
+ 13725 70
= 13883 13884
* 112 8
+ 148 326
= 13886 13887
all 13888
spec 74 5 2131
spec 13889 8076 13890
spec 13885 267 13891
refl 13879
law 13893
subst 13881 13873 13717 13892 13894
+ 1 13876
= 13877 13896
refl 13874
law 13898
subst 13897 2005 5 8632 13899
subst 13878 13879 13718 13895 13900
* 17 304
+ 13875 70
= 13902 13903
spec 13889 51 13890
spec 13904 13828 13905
subst 13872 13874 13718 13901 13906
refl 13869
law 13908
subst 13871 13863 13718 13907 13909
+ 1 13866
= 13867 13911
= 13865 1
* 1 13828
+ 52 13914
* 5 13832
+ 2005 13916
= 13917 1
+ 1 13914
+ 5 13916
= 13920 8
* 5 13882
+ 13724 59
= 13922 13923
spec 74 1 2131
spec 73 8076 13925
spec 13924 267 13926
refl 13919
law 13928
subst 13921 13914 13836 13927 13929
+ 1 13916
= 13917 13931
spec 53 1 2131
refl 13915
law 13934
subst 13932 52 1 13933 13935
subst 13918 13919 13837 13930 13936
* 5 304
+ 2005 59
= 13938 13939
spec 73 51 13925
spec 13940 13828 13941
subst 13913 13915 13837 13937 13942
refl 13864
law 13944
subst 13912 13862 13837 13943 13945
subst 13868 13869 13838 13910 13946
* 13831 1
+ 59 70
= 13948 13949
spec 80 1 2131
spec 79 5 13951
spec 13950 13829 13952
subst 13835 13864 13838 13947 13953
subst 13835 13838 13721 13861 13954
* 13 11899
* 13831 11926
= 13957 13948
= 11926 1
+ 13828 51
+ 13832 51
= 13961 1
+ 51 267
+ 8076 13963
+ 13723 304
+ 51 13882
= 13965 13966
+ 13762 8
+ 13762 1
+ 5 13969
= 13968 13970
all 13971
spec 34 8076 2131
spec 13972 51 13973
spec 13967 267 13974
+ 8076 8934
+ 584 51
+ 13723 13977
= 13978 13882
+ 1 584
= 1488 13980
spec 15 267 2131
spec 13981 51 13982
refl 13976
law 13984
subst 13979 8934 13963 13983 13985
+ 13832 1
+ 13723 1488
= 13987 13988
+ 13762 5
+ 13990 1
= 13991 13968
all 13992
spec 23 8076 2131
spec 13993 267 13994
spec 13989 51 13995
subst 13962 13976 13964 13986 13996
subst 13962 13964 13829 13975 13997
s 13828
= 1 13961
+ 13828 0
s 14001
+ 13832 0
s 14003
= 14004 193
add0 13828
law 14006
refl 14002
law 14008
subst 14005 14001 13828 14007 14009
addS 13828 0
law 14011
subst 13962 14002 13999 14010 14012
refl 13960
law 14014
subst 14000 13960 13999 14013 14015
= 11926 193
= 11925 1
* 8920 267
* 13963 584
= 14020 1
+ 267 8076
spec 13981 8076 13982
+ 13356 8076
* 51 584
+ 14025 13723
+ 1 13723
= 14026 14027
spec 56 267 2131
refl 14024
law 14030
subst 14028 13356 267 14029 14031
* 13963 1
+ 55 1268
= 14033 14034
+ 51 5
* 14036 1
+ 55 59
= 14037 14038
all 14039
spec 80 51 2131
spec 14040 127 14041
spec 14035 267 14042
subst 14021 14024 14022 14032 14043
subst 14021 14022 13828 14023 14044
= 11925 3118
= 635 1
= 1 8934
= 8934 1
+ 127 0
s 14050
= 8557 193
add0 127
law 14053
refl 14051
law 14055
subst 14052 14050 127 14054 14056
addS 127 0
law 14058
subst 14049 14051 633 14057 14059
refl 8932
law 14061
subst 14048 8932 633 14060 14062
subst 14047 8932 8920 8937 14063
refl 11898
law 14065
subst 14046 633 8920 14064 14066
subst 14018 14019 13828 14045 14067
refl 11899
law 14069
subst 14017 11898 13828 14068 14070
subst 13959 13999 13960 14016 14071
subst 13959 13960 13829 13998 14072
refl 13956
law 14074
subst 13958 11899 13829 14073 14075
= 13686 11931
spec 13212 1 13213
refl 13682
law 14079
subst 14077 8 13 14078 14080
subst 13827 13956 13830 14076 14081
subst 13827 13830 13721 13955 14082
refl 13683
law 14084
subst 13826 13682 13721 14083 14085
subst 13716 13722 13714 13825 14086
subst 13715 13683 13714 14087 14085
+ 13711 13837
+ 5959 127
+ 13725 14090
+ 17 14091
+ 14092 13840
= 14093 1
+ 3708 13710
+ 13707 14095
+ 1 14096
+ 5 14097
+ 922 14091
+ 13724 14099
+ 5 14100
+ 17 14101
= 14102 1
+ 5 14096
+ 1 14104
+ 17 14100
+ 5 14106
= 14107 8
= 14106 1
+ 5 14095
+ 13707 14110
+ 17 14099
+ 13724 14112
= 14113 13743
+ 17 13750
+ 922 25
= 14115 14116
+ 5 113
= 13778 14118
all 14119
spec 34 5 2131
spec 14120 3708 14121
spec 14117 13710 14122
refl 14111
law 14124
subst 14114 14110 13712 14123 14125
+ 17 13743
+ 13724 25
= 14127 14128
spec 14120 13707 14121
spec 14129 14095 14130
subst 14109 14111 13713 14126 14131
refl 14105
law 14133
subst 14108 14104 13713 14132 14134
spec 14120 1 14121
spec 32 14096 14136
subst 14103 14105 13714 14135 14137
+ 13710 13837
+ 5 14139
+ 14091 13840
+ 17 14141
= 14142 25
= 14141 1
+ 3708 13709
+ 13707 14145
+ 1 14146
+ 13708 14147
+ 922 14090
+ 13724 14149
+ 5 14150
+ 13725 14151
= 14152 1
+ 13708 14146
+ 1 14154
+ 13725 14150
+ 5 14156
= 14157 8
= 14156 1
+ 13708 14145
+ 13707 14160
+ 13725 14149
+ 13724 14162
= 14163 13743
+ 13725 13750
+ 13725 1
+ 922 14166
= 14165 14167
+ 13763 1
+ 5 14169
= 13766 14170
all 14171
spec 34 13708 2131
spec 14172 3708 14173
spec 14168 13709 14174
refl 14161
law 14176
subst 14164 14160 14095 14175 14177
+ 13725 13743
+ 13724 14166
= 14179 14180
spec 14172 13707 14173
spec 14181 14145 14182
subst 14159 14161 14096 14178 14183
refl 14155
law 14185
subst 14158 14154 14096 14184 14186
+ 13725 8
+ 5 14166
= 14188 14189
spec 14172 1 14173
spec 14190 14146 14191
subst 14153 14155 14097 14187 14192
+ 13709 13837
+ 13708 14194
+ 14090 13840
+ 13725 14196
= 14197 14166
= 14196 1
+ 3708 112
+ 13707 14200
+ 1 14201
+ 268 14202
+ 922 127
+ 13724 14204
+ 5 14205
+ 5959 14206
= 14207 1
+ 268 14201
+ 1 14209
+ 5959 14205
+ 5 14211
= 14212 8
= 14211 1
+ 268 14200
+ 13707 14215
+ 5959 14204
+ 13724 14217
= 14218 13743
+ 5959 13750
+ 922 13759
= 14220 14221
+ 10165 8
+ 10165 1
+ 5 14224
= 14223 14225
all 14226
spec 34 268 2131
spec 14227 3708 14228
spec 14222 112 14229
refl 14216
law 14231
subst 14219 14215 14145 14230 14232
+ 5959 13743
+ 13724 13759
= 14234 14235
spec 14227 13707 14228
spec 14236 14200 14237
subst 14214 14216 14146 14233 14238
refl 14210
law 14240
subst 14213 14209 14146 14239 14241
+ 5959 8
+ 5 13759
= 14243 14244
spec 14227 1 14228
spec 14245 14201 14246
subst 14208 14210 14147 14242 14247
+ 112 13837
+ 268 14249
+ 127 13840
+ 5959 14251
= 14252 13759
= 14251 1
+ 112 13836
+ 1 14255
+ 127 13839
+ 5 14257
= 14258 8
= 14257 1
+ 112 3708
+ 13707 14261
+ 127 922
+ 13724 14263
= 14264 13743
= 128 2641
spec 15 112 2131
spec 14266 3708 14267
refl 14262
law 14269
subst 14265 14261 14200 14268 14270
+ 127 13743
+ 13724 128
= 14272 14273
+ 267 8
+ 5 1329
= 14275 14276
all 14277
spec 34 112 2131
spec 14278 13707 14279
spec 14274 3708 14280
subst 14260 14262 14201 14271 14281
refl 14256
law 14283
subst 14259 14255 14201 14282 14284
spec 14278 1 14279
spec 8927 13836 14286
subst 14254 14256 14202 14285 14287
refl 14250
law 14289
subst 14253 14249 14202 14288 14290
+ 14090 1
+ 5959 128
= 14292 14293
+ 10165 5
+ 14295 1
= 14296 14223
all 14297
spec 23 268 2131
spec 14298 112 14299
spec 14294 13837 14300
subst 14199 14250 14203 14291 14301
subst 14199 14203 14147 14248 14302
refl 14195
law 14304
subst 14198 14194 14147 14303 14305
+ 14091 1
+ 13725 14292
= 14307 14308
spec 13768 13709 13769
spec 14309 13837 14310
subst 14144 14195 14148 14306 14311
subst 14144 14148 14097 14193 14312
refl 14140
law 14314
subst 14143 14139 14097 14313 14315
+ 14092 1
+ 17 14307
= 14317 14318
spec 13780 13710 13781
spec 14319 13837 14320
subst 14094 14140 14098 14316 14321
subst 14094 14098 13714 14138 14322
+ 13711 12479
+ 14092 13699
= 14325 14317
= 13699 1
* 13829 1
* 13833 5
= 14329 1
* 13828 1
+ 55 14331
* 13832 5
+ 233 14333
= 14334 1
+ 1 14331
+ 5 14333
= 14337 8
= 14333 1
+ 8116 1268
* 13723 5
+ 14341 10089
= 14342 1
+ 13707 1268
+ 13724 10089
= 14345 13743
= 1539 3118
spec 66 267 2131
spec 14347 1 14348
refl 14344
law 14350
subst 14346 1268 3708 14349 14351
+ 1 10089
= 14342 14353
= 14341 1
* 127 3708
* 267 922
= 14357 1
* 1636 267
* 268 1
* 5 1268
= 14360 14361
spec 85 127 6257
spec 14362 267 14363
* 1413 267
* 8099 584
= 14366 3118
spec 5334 1 5335
refl 14365
law 14369
subst 14367 1413 1636 14368 14370
= 1 14366
spec 10093 1 10094
spec 8102 267 14373
subst 14372 14365 14356 14374 14370
subst 14358 14365 14359 14371 14375
subst 14358 14359 13707 14364 14376
* 267 10089
= 14378 1268
refl 8117
law 14380
subst 14379 1268 3708 14349 14381
* 13723 1
* 267 1539
= 14383 14384
spec 10093 267 10094
spec 14385 1 14386
subst 14355 8117 14356 14382 14387
subst 14355 14356 13707 14377 14388
refl 14340
law 14390
subst 14354 8116 13707 14389 14391
subst 14343 14344 13836 14352 14392
* 13832 1
+ 14383 1539
= 14394 14395
* 13990 1
* 13762 1
+ 14398 59
= 14397 14399
all 14400
spec 80 8076 2131
spec 14401 267 14402
spec 14396 1 14403
subst 14339 14340 13836 14393 14404
refl 14336
law 14406
subst 14338 14331 13836 14405 14407
+ 1 14333
= 14334 14409
refl 14332
law 14411
subst 14410 55 1 4251 14412
subst 14335 14336 13837 14408 14413
* 13833 1
+ 55 14394
= 14415 14416
spec 14040 13828 14041
spec 14417 1 14418
subst 14330 14332 13837 14414 14419
= 13699 64
subst 14421 11899 13829 14073 13702
subst 14327 14328 13837 14420 14422
refl 14324
law 14424
subst 14326 12479 13837 14423 14425
+ 1 13699
= 13705 14427
= 13696 1
= 13696 2641
= 13695 1
= 13695 70
refl 13689
law 14433
subst 14432 11899 13829 14073 14434
subst 14431 13863 13718 13907 14435
refl 13690
law 14437
subst 14430 13689 13718 14436 14438
subst 14429 13746 13711 13784 14439
+ 13690 12479
refl 14441
law 14442
subst 14428 13690 13711 14440 14443
subst 13706 14324 14089 14426 14444
subst 13706 14089 13714 14323 14445
subst 13706 13714 13683 14088 14446
subst 13698 12479 17 13704 14447
subst 13688 13690 584 13694 14448
mp 13684 13685 14449
intro 14450
mp 13681 2131 14451
intro 14452
gen 14453
mp 13675 2131 14454
intro 14455
dne 14456
mp 13672 2131 14457
intro 14458
gen 14459
mp 537 13667 14460
intro 14461
dne 14462
mp 551 13661 14463
intro 14464
intro 14465
intro 14466
gen 14467
gen 14468
gen 14469
gen 14470
gen 14471
mp 561 13654 14472
intro 14473
+ 6107 17
* 738 14475
+ 112 14476
= 14477 1
* 1 4752
* 112 112
* 17 14480
* 1 14481
+ 17 4752
+ 5 14483
+ 14482 14484
+ 14479 14485
+ 6251 14486
+ 64 14487
* 5 14475
+ 14489 112
* 14490 633
+ 14491 17
= 1 14492
= 14492 1
+ 14482 14483
+ 14479 14495
+ 6251 14496
+ 64 14497
+ 14498 5
* 5 3650
* 127 127
* 112 14501
* 5 14502
+ 112 6074
+ 14503 14504
+ 8073 14505
+ 14500 14506
+ 4744 14507
+ 14508 17
= 14509 1
+ 14497 5
+ 64 14511
+ 14507 17
+ 4744 14513
+ 4744 1
= 14514 14515
= 14513 1
+ 14496 5
+ 6251 14518
+ 14506 17
+ 14500 14520
+ 14500 1
= 14521 14522
= 14520 1
+ 14495 5
+ 14479 14525
+ 14505 17
+ 8073 14527
+ 8073 1
= 14528 14529
= 14527 1
+ 14483 5
+ 14482 14532
+ 14504 17
+ 14503 14534
+ 14503 1
= 14535 14536
= 14534 1
+ 5 4752
+ 17 14539
+ 112 25
+ 17 113
= 14541 14542
spec 8928 5 8929
spec 14543 4752 14544
+ 4752 5
+ 17 14546
+ 6074 17
+ 112 14548
= 14549 113
+ 6074 1
+ 1 6074
= 14551 14552
spec 15 4752 2131
spec 14553 5 14554
refl 14547
law 14556
subst 14550 14546 14539 14555 14557
+ 14504 1
+ 112 14551
= 14559 14560
spec 8946 4752 8947
spec 14561 5 14562
subst 14538 14547 14540 14558 14563
subst 14538 14540 14484 14545 14564
refl 14533
law 14566
subst 14537 14532 14484 14565 14567
+ 14505 1
+ 14503 14559
= 14569 14570
* 267 267
* 127 14572
* 17 14573
+ 14574 5
+ 14575 1
+ 14574 8
= 14576 14577
all 14578
spec 23 14482 2131
spec 14579 14483 14580
spec 14571 5 14581
subst 14531 14533 14485 14568 14582
refl 14526
law 14584
subst 14530 14525 14485 14583 14585
+ 14506 1
+ 8073 14569
= 14587 14588
* 17 8076
+ 14590 5
+ 14591 1
+ 14590 8
= 14592 14593
all 14594
spec 23 14479 2131
spec 14595 14495 14596
spec 14589 5 14597
subst 14524 14526 14486 14586 14598
refl 14519
law 14600
subst 14523 14518 14486 14599 14601
+ 14507 1
+ 14500 14587
= 14603 14604
* 17 869
+ 14606 5
+ 14607 1
+ 14606 8
= 14608 14609
all 14610
spec 23 6251 2131
spec 14611 14496 14612
spec 14605 5 14613
subst 14517 14519 14487 14602 14614
refl 14512
law 14616
subst 14516 14511 14487 14615 14617
+ 14508 1
+ 4744 14603
= 14619 14620
+ 14546 1
+ 4752 8
= 14622 14623
all 14624
spec 23 64 2131
spec 14625 14497 14626
spec 14621 5 14627
subst 14510 14512 14488 14618 14628
= 14492 42
= 14491 1
+ 14479 17
+ 64 14632
* 14633 8865
+ 8073 112
+ 4744 14635
* 14636 8920
= 14637 1
+ 64 6251
+ 14639 14496
+ 4744 14500
+ 14641 1
+ 4744 14522
= 14642 14643
spec 14625 6251 14626
spec 14644 14496 14645
* 64 8865
* 14632 8865
+ 14647 14648
* 4744 8920
* 14635 8920
+ 14650 14651
= 14652 1
+ 14639 14648
+ 14641 14651
= 14655 14642
= 14651 1
+ 14479 14482
+ 14658 14483
+ 8073 14503
+ 14660 1
+ 8073 14536
= 14661 14662
spec 14595 14482 14596
spec 14663 14483 14664
* 14479 8865
* 17 8865
+ 14666 14667
* 8073 8920
* 112 8920
+ 14669 14670
= 14671 1
+ 14658 14667
+ 14660 14670
= 14674 14661
= 14670 1
+ 13875 4752
+ 3951 6074
= 14678 14552
spec 53 17 2131
refl 14677
law 14681
subst 14679 13875 17 14680 14682
* 112 304
+ 3951 326
= 14684 14685
* 127 8
+ 7457 1413
= 14687 14688
all 14689
spec 74 17 2131
spec 14690 51 14691
spec 14686 112 14692
subst 14676 14677 14483 14683 14693
refl 14673
law 14695
subst 14675 14667 14483 14694 14696
+ 1 14670
= 14671 14698
= 14669 1
* 14479 51
* 14479 112
+ 14701 14702
* 8073 51
* 8073 127
+ 14704 14705
= 14706 1
+ 14479 14702
+ 8073 14705
= 14709 14529
= 14705 1
* 4752 112
* 1 14712
* 6074 127
* 5 14714
= 14715 59
* 6074 1
* 112 1413
= 14717 14718
all 8813
spec 86 17 2131
spec 14720 112 14721
spec 14719 112 14722
refl 14713
law 14724
subst 14716 14712 14481 14723 14725
* 8073 1
* 5 14717
= 14727 14728
spec 85 4752 6257
spec 14729 112 14730
subst 14711 14713 14482 14726 14731
refl 14708
law 14733
subst 14710 14702 14482 14732 14734
+ 1 14705
= 14706 14736
spec 53 14479 2131
refl 14703
law 14739
subst 14737 14701 14479 14738 14740
subst 14707 14708 14658 14735 14741
* 8073 304
+ 14704 14727
= 14743 14744
* 14590 8
* 14590 5
* 14590 1
+ 14747 14748
= 14746 14749
all 14750
spec 74 14479 2131
spec 14751 51 14752
spec 14745 112 14753
subst 14700 14703 14658 14742 14754
refl 14668
law 14756
subst 14699 14666 14658 14755 14757
subst 14672 14673 14659 14697 14758
* 14635 1
+ 14727 326
= 14760 14761
* 14591 1
+ 14748 59
= 14763 14764
all 14765
spec 80 14479 2131
spec 14766 17 14767
spec 14762 8865 14768
subst 14657 14668 14659 14759 14769
subst 14657 14659 14496 14665 14770
refl 14654
law 14772
subst 14656 14648 14496 14771 14773
+ 1 14651
= 14652 14775
= 14650 1
* 64 51
+ 14778 6101
* 4744 51
+ 14780 6242
= 14781 1
+ 64 6101
+ 4744 6242
= 14784 14515
refl 14783
law 14786
subst 14785 6101 6251 6259 14787
+ 1 6242
= 14781 14789
spec 53 64 2131
refl 14779
law 14792
subst 14790 14778 64 14791 14793
subst 14782 14783 14639 14788 14794
* 4744 304
+ 14780 6254
= 14796 14797
* 4752 8
* 4752 5
* 4752 1
+ 14800 14801
= 14799 14802
all 14803
spec 74 64 2131
spec 14804 51 14805
spec 14798 112 14806
subst 14777 14779 14639 14795 14807
refl 14649
law 14809
subst 14776 14647 14639 14808 14810
subst 14653 14654 14640 14774 14811
* 14636 1
+ 6254 14760
= 14813 14814
* 14546 1
+ 14801 59
= 14816 14817
all 14818
spec 80 64 2131
spec 14819 14632 14820
spec 14815 8865 14821
subst 14638 14649 14640 14812 14822
subst 14638 14640 14498 14646 14823
* 14633 371
* 14636 633
= 14826 14813
= 633 1
spec 14266 51 14267
= 1 8932
= 8932 1
= 14051 193
add0 112
law 14833
refl 8899
law 14835
subst 14832 8649 112 14834 14836
addS 112 0
law 14838
subst 14831 8899 371 14837 14839
refl 8895
law 14841
subst 14830 8895 371 14840 14842
subst 14828 8895 8865 14829 14843
refl 14825
law 14845
subst 14827 371 8865 14844 14846
* 1 633
= 14491 14848
= 14490 1
+ 64 14479
+ 14851 17
+ 4744 8073
+ 14853 1
+ 4744 14529
= 14854 14855
spec 14625 14479 14626
spec 14856 17 14857
= 14490 1842
= 14489 1
* 1 14539
* 5 25
+ 4744 59
= 14862 14863
spec 73 5 13925
spec 14864 4752 14865
= 14489 59
= 14475 1
= 14475 42
spec 8090 17 8091
refl 517
law 14871
subst 14869 421 4752 14870 14872
subst 14868 14546 14539 14555 14873
refl 520
law 14875
subst 14867 517 14539 14874 14876
subst 14860 14861 14851 14866 14877
refl 521
law 14879
subst 14859 520 14851 14878 14880
subst 14850 14852 14633 14858 14881
refl 522
law 14883
subst 14849 521 14633 14882 14884
subst 14631 14825 14634 14847 14885
subst 14631 14634 14498 14824 14886
refl 523
law 14888
subst 14630 522 14498 14887 14889
subst 14494 14499 14488 14629 14890
subst 14493 523 14488 14891 14889
+ 14482 14539
+ 14479 14893
+ 6251 14894
+ 64 14895
+ 17 14896
+ 17 6074
+ 14503 14898
+ 8073 14899
+ 14500 14900
+ 4744 14901
+ 112 14902
= 14903 1
+ 17 14895
+ 64 14905
+ 112 14901
+ 4744 14907
= 14908 14515
= 14907 1
+ 17 14894
+ 6251 14911
+ 112 14900
+ 14500 14913
= 14914 14522
= 14913 1
+ 17 14893
+ 14479 14917
+ 112 14899
+ 8073 14919
= 14920 14529
= 14919 1
+ 14482 14540
+ 112 14898
+ 14503 14924
= 14925 14536
refl 14923
law 14927
subst 14926 14540 14484 14545 14928
+ 112 14536
+ 14503 113
= 14930 14931
spec 8928 14482 8929
spec 14932 14539 14933
subst 14922 14923 14485 14929 14934
refl 14918
law 14936
subst 14921 14917 14485 14935 14937
+ 112 14529
+ 8073 113
= 14939 14940
spec 8928 14479 8929
spec 14941 14893 14942
subst 14916 14918 14486 14938 14943
refl 14912
law 14945
subst 14915 14911 14486 14944 14946
+ 112 14522
+ 14500 113
= 14948 14949
spec 8928 6251 8929
spec 14950 14894 14951
subst 14910 14912 14487 14947 14952
refl 14906
law 14954
subst 14909 14905 14487 14953 14955
+ 112 14515
+ 4744 113
= 14957 14958
spec 8928 64 8929
spec 14959 14895 14960
subst 14904 14906 14488 14956 14961
= 14477 113
= 14476 1
+ 1 1043
+ 51 14965
* 14966 14539
+ 5 4740
+ 51 14968
* 14969 14898
= 14970 1
+ 6251 14658
+ 64 14972
+ 14539 14973
+ 14500 14660
+ 4744 14975
+ 14898 14976
= 14977 1
+ 14482 4752
+ 14479 14979
+ 6251 14980
+ 64 14981
+ 5 14982
+ 14503 6074
+ 8073 14984
+ 14500 14985
+ 4744 14986
+ 17 14987
= 14988 1
+ 5 14981
+ 64 14990
+ 17 14986
+ 4744 14992
= 14993 14515
= 14992 1
+ 5 14980
+ 6251 14996
+ 17 14985
+ 14500 14998
= 14999 14522
= 14998 1
+ 5 14979
+ 14479 15002
+ 17 14984
+ 8073 15004
= 15005 14529
+ 17 14536
+ 14503 25
= 15007 15008
spec 14120 14482 14121
spec 15009 4752 15010
refl 15003
law 15012
subst 15006 15002 14893 15011 15013
+ 17 14529
+ 8073 25
= 15015 15016
spec 14120 14479 14121
spec 15017 14979 15018
subst 15001 15003 14894 15014 15019
refl 14997
law 15021
subst 15000 14996 14894 15020 15022
+ 17 14522
+ 14500 25
= 15024 15025
spec 14120 6251 14121
spec 15026 14980 15027
subst 14995 14997 14895 15023 15028
refl 14991
law 15030
subst 14994 14990 14895 15029 15031
+ 17 14515
+ 4744 25
= 15033 15034
spec 14120 64 14121
spec 15035 14981 15036
subst 14989 14991 14896 15032 15037
+ 4752 14973
+ 5 15039
+ 6074 14976
+ 17 15041
= 15042 25
= 15041 1
+ 4752 14972
+ 64 15045
+ 6074 14975
+ 4744 15047
= 15048 14515
= 15047 1
+ 4752 14658
+ 6251 15051
+ 6074 14660
+ 14500 15053
= 15054 14522
= 15053 1
+ 4752 14482
+ 14479 15057
+ 6074 14503
+ 8073 15059
= 15060 14529
spec 14553 14482 14554
refl 15058
law 15063
subst 15061 15057 14979 15062 15064
+ 6074 14529
+ 8073 14551
= 15066 15067
+ 8076 8
+ 8076 1
+ 5 15070
= 15069 15071
all 15072
spec 34 4752 2131
spec 15073 14479 15074
spec 15068 14482 15075
subst 15056 15058 14980 15065 15076
refl 15052
law 15078
subst 15055 15051 14980 15077 15079
+ 6074 14522
+ 14500 14551
= 15081 15082
spec 15073 6251 15074
spec 15083 14658 15084
subst 15050 15052 14981 15080 15085
refl 15046
law 15087
subst 15049 15045 14981 15086 15088
+ 6074 14515
+ 4744 14551
= 15090 15091
spec 15073 64 15074
spec 15092 14972 15093
subst 15044 15046 14982 15089 15094
refl 15040
law 15096
subst 15043 15039 14982 15095 15097
+ 14898 1
+ 17 14551
= 15099 15100
spec 13780 4752 13781
spec 15101 14973 15102
subst 14978 15040 14983 15098 15103
subst 14978 14983 14896 15038 15104
* 51 14539
* 14965 14539
+ 15106 15107
* 51 14898
* 14968 14898
+ 15109 15110
= 15111 1
+ 14539 15107
+ 14898 15110
= 15114 15099
= 15110 1
+ 6251 14482
+ 14851 15117
+ 14500 14503
+ 14853 15119
= 15120 1
+ 14479 15117
+ 64 15122
+ 8073 15119
+ 4744 15124
= 15125 14515
+ 8073 14522
+ 14500 14529
= 15127 15128
+ 14590 1
+ 5 15130
= 14593 15131
all 15132
spec 34 14479 2131
spec 15133 6251 15134
spec 15129 14482 15135
refl 15123
law 15137
subst 15126 15122 14972 15136 15138
spec 14856 15117 14857
subst 15121 15123 14973 15139 15140
* 1043 14539
+ 14861 15142
* 5 14898
* 4740 14898
+ 15144 15145
= 15146 1
+ 14851 15142
+ 14853 15145
= 15149 14854
= 15145 1
* 1043 5
* 1043 4752
+ 15152 15153
* 4740 17
* 4740 6074
+ 15155 15156
= 15157 1
+ 6251 15153
+ 14500 15156
= 15160 14522
= 15156 1
* 112 4752
* 1 15163
* 127 6074
* 5 15165
= 15166 59
= 15165 1
* 421 112
* 6107 127
= 15170 1636
refl 15169
law 15172
subst 15171 421 4752 14870 15173
= 1 15170
* 6107 1
* 127 326
= 15176 15177
spec 8103 17 8104
spec 15178 112 15179
subst 15175 15169 15163 15180 15173
subst 15168 15169 14712 15174 15181
subst 15168 14712 14481 14723 15182
refl 15164
law 15184
subst 15167 15163 14481 15183 15185
spec 8802 4752 8803
subst 15162 15164 14482 15186 15187
refl 15159
law 15189
subst 15161 15153 14482 15188 15190
+ 1 15156
= 15157 15192
= 15155 1
* 1 148
* 5 146
= 15196 59
refl 15195
law 15198
subst 15197 148 6250 8092 15199
spec 8802 5 8803
subst 15194 15195 6251 15200 15201
refl 15154
law 15203
subst 15193 15152 6251 15202 15204
subst 15158 15159 15117 15191 15205
* 4740 25
+ 15155 8800
= 15207 15208
* 4741 8
* 4741 5
* 4741 1
+ 15211 15212
= 15210 15213
all 15214
spec 74 1043 2131
spec 15215 5 15216
spec 15209 4752 15217
subst 15151 15154 15117 15206 15218
refl 15148
law 15220
subst 15150 15142 15117 15219 15221
+ 1 15145
= 15146 15223
refl 15143
law 15225
subst 15224 14861 14851 14866 15226
subst 15147 15148 15118 15222 15227
* 14968 1
+ 59 8800
= 15229 15230
spec 79 1043 13951
spec 15231 14539 15232
subst 15116 15143 15118 15228 15233
subst 15116 15118 14973 15141 15234
refl 15113
law 15236
subst 15115 15107 14973 15235 15237
+ 1 15110
= 15111 15239
= 15109 1
* 51 4752
+ 233 15242
* 51 6074
+ 9562 15244
= 15245 1
+ 5 15242
+ 17 15244
= 15248 25
spec 56 4752 2131
refl 15247
law 15251
subst 15249 15242 4752 15250 15252
+ 1 15244
= 15245 15254
spec 56 5 2131
refl 15243
law 15257
subst 15255 233 5 15256 15258
subst 15246 15247 14539 15253 15259
* 51 25
+ 9562 55
= 15261 15262
* 51 8
+ 233 55
= 15264 15265
all 15266
spec 74 51 2131
spec 15267 5 15268
spec 15263 4752 15269
subst 15241 15243 14539 15260 15270
refl 15108
law 15272
subst 15240 15106 14539 15271 15273
subst 15112 15113 14974 15238 15274
* 14969 1
+ 55 15229
= 15276 15277
spec 14040 14965 14041
spec 15278 14539 15279
subst 14971 15108 14974 15275 15280
subst 14971 14974 14896 15105 15281
* 14966 517
* 14969 14475
= 15284 15276
refl 15283
law 15286
subst 15285 517 14539 14874 15287
* 1 14475
= 14476 15289
= 738 1
+ 14965 51
+ 14968 51
= 15293 1
+ 51 1043
+ 1 15295
+ 5 304
+ 51 8
= 15297 15298
spec 34 1 2131
spec 33 51 15300
spec 15299 1043 15301
+ 1043 51
+ 1 15303
+ 4740 51
+ 5 15305
= 15306 8
+ 4740 1
+ 1 4740
= 15308 15309
spec 15 1043 2131
spec 15310 51 15311
refl 15304
law 15313
subst 15307 15303 15295 15312 15314
+ 14968 1
+ 5 15308
= 15316 15317
spec 22 1043 13822
spec 15318 51 15319
subst 15294 15304 15296 15315 15320
subst 15294 15296 14966 15302 15321
s 14965
= 1 15293
+ 14965 0
s 15325
+ 14968 0
s 15327
= 15328 193
add0 14965
law 15330
refl 15326
law 15332
subst 15329 15325 14965 15331 15333
addS 14965 0
law 15335
subst 15294 15326 15323 15334 15336
refl 15292
law 15338
subst 15324 15292 15323 15337 15339
= 738 193
= 640 1
* 8865 1
* 8920 5
= 15344 1
+ 55 326
+ 233 7457
= 15347 1
+ 1 326
+ 5 7457
= 15350 8
refl 15349
law 15352
subst 15351 326 1043 8806 15353
+ 1 7457
= 15347 15355
refl 15346
law 15357
subst 15356 55 1 4251 15358
subst 15348 15349 14965 15354 15359
* 8920 1
+ 55 1413
= 15361 15362
spec 14040 112 14041
spec 15363 1 15364
subst 15345 15346 14965 15360 15365
= 640 64
refl 376
law 15368
subst 15367 371 8865 14844 15369
subst 15342 15343 14965 15366 15370
refl 516
law 15372
subst 15341 376 14965 15371 15373
subst 15291 15323 15292 15340 15374
subst 15291 15292 14966 15322 15375
refl 518
law 15377
subst 15290 516 14966 15376 15378
subst 14964 15283 14967 15288 15379
subst 14964 14967 14896 15282 15380
refl 519
law 15382
subst 14963 518 14896 15381 15383
subst 14478 14897 14488 14962 15384
subst 14478 14488 523 14892 15385
gen 15386
gen 15387
gen 15388
gen 15389
mp 528 14474 15390
intro 15391
imp 495 13243
all 15393
imp 15394 89
all 15395
imp 15396 89
imp 204 15397
all 15398
spec 15398 1 2131
spec 92 1 2131
mp 92 15400 15401
intro 15402
imp 375 13243
all 15404
imp 15405 89
all 15406
imp 15407 89
imp 451 15408
imp 15398 15409
all 15410
= 7 0
imp 15412 89
all 15413
imp 15414 89
imp 15415 506
all 15416
imp 15417 89
all 15418
imp 15419 89
imp 97 15420
ind 15398
* 6 112
s 15423
* 15424 1
* 253 0
s 15426
= 15425 15427
imp 15428 89
all 15429
imp 15430 89
imp 15415 15431
all 15432
spec 15418 0 2131
spec 181 1 2131
imp 97 186
imp 251 15436
= 737 17
imp 15438 89
all 15439
imp 15440 89
imp 108 9668
imp 15441 15442
all 15443
spec 125 193 2131
spec 15444 0 15445
spec 15437 1 15446
mp 15415 15447 2131
spec 97 1 2131
mp 97 15448 15449
mp 180 15435 15450
intro 15451
dne 15452
intro 15453
gen 15454
mp 15433 15434 15455
intro 15456
intro 15457
mp 15421 15422 15458
spec 12438 5 12439
mp 102 15460 12441
mp 451 15461 2131
mp 204 2131 15462
= 7 633
imp 15464 89
all 15465
imp 15466 89
* 11926 17
s 15468
= 13253 15469
imp 15470 89
all 15471
imp 15472 89
imp 15467 15473
all 15474
imp 15475 89
all 15476
imp 15477 89
* 456 5
= 15479 13449
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
= 113 112
imp 15486 89
all 15487
imp 15488 89
* 586 5
= 15490 13460
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 13234 15497
imp 13388 15498
imp 11924 15499
imp 5368 15500
imp 11500 6649
imp 317 15502
all 15503
* 757 5
s 13485
= 15505 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 451 15513
imp 12047 15514
imp 15504 15515
imp 6016 15516
all 15517
imp 436 6670
imp 317 15519
all 15520
* 790 5
* 11221 1
s 15523
= 15522 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 451 15531
imp 447 15532
imp 15521 15533
imp 3491 15534
all 15535
all 15536
spec 472 112 2131
spec 15537 17 15538
spec 15518 17 15539
spec 15501 5 15540
mp 432 15541 2131
mp 443 15542 2131
spec 92 17 2131
mp 15489 15543 15544
mp 812 15545 2131
= 7 635
imp 15547 89
all 15548
imp 15549 89
* 13590 17
s 15551
= 13622 15552
imp 15553 89
all 15554
imp 15555 89
imp 15550 15556
all 15557
imp 15558 89
all 15559
imp 15560 89
= 7 861
imp 15562 89
all 15563
imp 15564 89
* 12191 1
* 12222 17
s 15567
= 15566 15568
imp 15569 89
all 15570
imp 15571 89
imp 15565 15572
all 15573
imp 15574 89
all 15575
imp 15576 89
* 127 15552
+ 15578 17
* 13590 15579
s 15580
= 13622 15581
imp 15582 89
all 15583
imp 15584 89
imp 15550 15585
all 15586
* 17 13449
+ 15588 1
spec 15575 15589 2131
* 790 1
= 15591 5
imp 15592 89
all 15593
imp 15594 89
s 13699
* 13302 15596
* 112 15596
+ 15598 5
* 11926 15599
s 15600
= 1 15581
* 13590 1
s 15603
* 127 15604
+ 15605 1
* 13590 15606
s 15607
* 13592 15604
= 15608 15609
* 12222 1
s 15611
* 5 15612
+ 15613 1
* 12222 15614
s 15615
* 12222 5
s 15617
* 15618 15612
= 15616 15619
all 15620
spec 483 11926 2131
spec 15621 112 15622
spec 15610 5 15623
refl 15601
law 15625
subst 15602 15601 15597 15624 15626
imp 4013 89
* 13592 15552
= 13622 15629
imp 15630 89
all 15631
imp 15632 89
* 12222 267
s 15634
= 15591 15635
imp 15636 89
all 15637
imp 15638 89
* 15635 5
= 15591 15640
imp 15641 89
all 15642
imp 15643 89
imp 15639 15644
= 13542 17
imp 15646 89
all 15647
imp 15648 89
= 13542 69
imp 15650 89
all 15651
imp 15652 89
imp 15649 15653
all 15654
* 193 584
s 15656
spec 337 15657 2131
spec 15655 13302 15658
spec 15645 15596 15659
= 7 267
imp 15661 89
all 15662
imp 15663 89
= 15566 15635
imp 15665 89
all 15666
imp 15667 89
imp 13619 15668
spec 15669 1 2131
spec 209 127 13186
spec 340 1 2131
spec 339 127 15672
mp 15550 15673 2131
mp 6627 15671 15674
mp 15628 15675 2131
mp 15664 15670 15676
mp 13626 15660 15677
mp 15633 2131 15678
intro 15679
* 12222 112
s 15681
* 15635 15682
= 15566 15683
imp 15684 89
all 15685
imp 15686 89
subst 1913 1 127 2131 3605
* 861 762
s 15689
* 15690 1
= 15691 5
imp 15692 89
all 15693
imp 15694 89
* 15596 13302
= 1 15629
* 13592 1
* 1 13592
= 15698 15699
spec 66 13302 2131
spec 15700 15596 15701
refl 15597
law 15703
subst 15697 15597 15696 15702 15704
* 11191 1
= 15706 15552
imp 15707 89
all 15708
imp 15709 89
= 15691 15682
imp 15711 89
all 15712
imp 15713 89
* 15682 5
= 15691 15715
imp 15716 89
all 15717
imp 15718 89
imp 15714 15719
* 1281 795
s 15721
* 15722 1
= 15723 17
imp 15724 89
all 15725
imp 15726 89
= 15723 69
imp 15728 89
all 15729
imp 15730 89
imp 15727 15731
all 15732
spec 337 11162 2131
spec 15733 15596 15734
spec 15720 13302 15735
* 11162 17
= 15737 15596
spec 15708 17 2131
mp 15738 15739 2131
intro 15740
mp 15710 15736 15741
subst 15695 15696 15597 15705 15742
subst 15687 127 1 15688 15743
mp 15633 2131 15744
intro 15745
mp 15628 15680 15746
intro 15747
dne 15748
subst 15595 15597 15601 15627 15749
intro 15750
gen 15751
mp 15587 15590 15752
intro 15753
mp 15577 2131 15754
intro 15755
gen 15756
mp 15482 2131 15757
intro 15758
dne 15759
mp 15561 2131 15760
intro 15761
gen 15762
mp 15485 15546 15763
intro 15764
dne 15765
mp 15478 2131 15766
intro 15767
gen 15768
mp 15396 15463 15769
intro 15770
dne 15771
intro 15772
intro 15773
gen 15774
mp 15411 15459 15775
mp 15399 15403 15776
intro 15777
intro 15778
gen 15779
gen 15780
mp 515 15392 15781
intro 15782
s 148
* 17 15784
+ 15785 5
* 112 15786
s 15787
= 15788 1
* 17 17
* 5 15790
* 1 15791
+ 1364 4744
+ 15792 15793
+ 51 15794
s 421
* 15796 15784
= 1 15797
= 15797 1
+ 51 4744
+ 51 1364
* 15800 15801
+ 51 4752
+ 51 6250
* 15803 15804
= 15805 1
+ 15792 4744
+ 15801 15807
* 5 14481
+ 15809 4752
+ 15804 15810
= 15811 1
+ 1364 15807
+ 51 15813
+ 6250 15810
+ 51 15815
= 15816 304
+ 15809 1
+ 6250 15818
+ 6250 1
+ 15809 15820
= 15819 15821
+ 3650 8
+ 3650 1
+ 5 15824
= 15823 15825
all 15826
spec 34 1364 2131
spec 15827 15792 15828
spec 15822 4744 15829
refl 15814
law 15831
subst 15817 15813 15794 15830 15832
+ 15804 1
+ 51 15820
= 15834 15835
+ 14036 1
= 15837 15298
all 15838
spec 23 51 2131
spec 15839 1364 15840
spec 15836 15807 15841
subst 15812 15814 15795 15833 15842
* 51 15801
* 4744 15801
+ 15844 15845
* 51 15804
* 4752 15804
+ 15847 15848
= 15849 1
+ 15801 15845
+ 15804 15848
= 15852 15834
= 15848 1
+ 4744 15792
+ 4752 1
+ 1 4752
= 15856 15857
spec 15 4744 2131
spec 15858 15792 15859
* 4744 1364
+ 14780 15861
* 4752 51
* 4752 6250
+ 15863 15864
= 15865 1
+ 4744 15861
+ 4752 15864
= 15868 15856
= 15864 1
* 1 15790
* 5 15871
* 5 14480
* 17 15873
= 15874 1
* 64 15790
spec 6256 15790 6258
* 59 15790
* 69 14480
* 1 14480
= 15879 15880
refl 15878
law 15882
subst 15881 59 64 6265 15883
= 1 15879
spec 84 15790 6275
subst 15885 15878 15872 15886 15883
subst 15875 15878 15876 15884 15887
subst 15875 15876 15792 15877 15888
* 17 1364
* 5 15890
* 112 6250
* 17 15892
= 15893 70
= 15892 1
* 1364 17
* 6250 1
* 5 326
= 15897 15898
spec 85 17 6257
spec 15899 17 15900
* 70 17
* 148 112
= 15903 1043
spec 4746 1 4747
refl 15902
law 15906
subst 15904 70 1364 15905 15907
= 1 15903
spec 14720 1 14721
spec 6272 17 15910
subst 15909 15902 15890 15911 15907
subst 15895 15902 15896 15908 15912
subst 15895 15896 15871 15901 15913
refl 15891
law 15915
subst 15894 15890 15871 15914 15916
* 17 326
= 14801 15918
spec 6273 17 6274
spec 15919 1364 15920
subst 15870 15891 15872 15917 15921
subst 15870 15872 15792 15889 15922
refl 15867
law 15924
subst 15869 15861 15792 15923 15925
+ 1 15864
= 15865 15927
spec 53 4744 2131
refl 15862
law 15930
subst 15928 14780 4744 15929 15931
subst 15866 15867 15855 15926 15932
* 4752 304
+ 15863 14801
= 15934 15935
* 6074 8
+ 8075 14717
= 15937 15938
all 15939
spec 74 4744 2131
spec 15940 51 15941
spec 15936 1364 15942
subst 15854 15862 15855 15933 15943
subst 15854 15855 15807 15860 15944
refl 15851
law 15946
subst 15853 15845 15807 15945 15947
+ 1 15848
= 15849 15949
= 15847 1
* 51 1364
+ 3935 15952
* 51 6250
+ 3935 15954
= 15955 1
+ 51 15952
+ 51 15954
= 15958 304
spec 56 1364 2131
refl 15957
law 15961
subst 15959 15952 1364 15960 15962
+ 1 15954
= 15955 15964
refl 15953
law 15966
subst 15965 3935 51 3936 15967
subst 15956 15957 15801 15963 15968
* 51 304
+ 3935 55
= 15970 15971
spec 15267 51 15268
spec 15972 1364 15973
subst 15951 15953 15801 15969 15974
refl 15846
law 15976
subst 15950 15844 15801 15975 15977
subst 15850 15851 15808 15948 15978
* 15803 1
+ 55 14801
= 15980 15981
spec 14040 4744 14041
spec 15982 15801 15983
subst 15806 15846 15808 15979 15984
subst 15806 15808 15795 15843 15985
* 15800 474
* 15803 15784
= 15988 15980
= 15784 1
+ 1364 51
+ 1 6250
= 15820 15992
spec 15 1364 2131
spec 15993 51 15994
s 1364
+ 6250 51
= 1 15997
= 15997 1
+ 1364 0
s 16000
+ 6250 0
s 16002
= 16003 193
add0 1364
law 16005
refl 16001
law 16007
subst 16004 16000 1364 16006 16008
addS 1364 0
law 16010
subst 15999 16001 15996 16009 16011
refl 15991
law 16013
subst 15998 15991 15996 16012 16014
= 15784 193
refl 474
law 16017
subst 16016 70 1364 15905 16018
subst 15990 15996 15991 16015 16019
subst 15990 15991 15801 15995 16020
refl 15987
law 16022
subst 15989 474 15801 16021 16023
* 1 15784
= 15797 16025
= 15796 1
+ 4744 51
spec 15858 51 15859
s 4744
+ 4752 51
= 1 16031
= 16031 1
+ 4744 0
s 16034
+ 4752 0
s 16036
= 16037 193
add0 4744
law 16039
refl 16035
law 16041
subst 16038 16034 4744 16040 16042
addS 4744 0
law 16044
subst 16033 16035 16030 16043 16045
refl 16028
law 16047
subst 16032 16028 16030 16046 16048
= 15796 193
refl 479
law 16051
subst 16050 69 4744 4748 16052
subst 16027 16030 16028 16049 16053
subst 16027 16028 15800 16029 16054
refl 480
law 16056
subst 16026 479 15800 16055 16057
subst 15799 15987 15802 16024 16058
subst 15799 15802 15795 15986 16059
subst 15798 480 15795 16060 16057
+ 15794 51
+ 6250 4752
+ 15809 16063
+ 16064 51
= 16065 1
+ 51 15793
+ 15792 16067
+ 15809 304
+ 51 15818
= 16069 16070
* 17 14502
+ 16072 8
+ 16072 1
+ 5 16074
= 16073 16075
all 16076
spec 34 15792 2131
spec 16077 51 16078
spec 16071 15793 16079
+ 15793 51
+ 15792 16081
+ 16063 51
+ 15809 16083
= 16084 15818
= 16083 1
+ 1364 15800
+ 6250 304
= 16088 15835
spec 15827 51 15828
spec 16089 4744 16090
+ 1364 16028
+ 6250 16031
= 16093 15820
refl 16092
law 16095
subst 16094 16028 15800 16029 16096
+ 16063 1
+ 6250 15856
= 16098 16099
+ 3650 5
+ 16101 1
= 16102 15823
all 16103
spec 23 1364 2131
spec 16104 4744 16105
spec 16100 51 16106
subst 16086 16092 16087 16097 16107
subst 16086 16087 16067 16091 16108
refl 16082
law 16110
subst 16085 16081 16067 16109 16111
+ 16064 1
+ 15809 16098
= 16113 16114
+ 16072 5
+ 16116 1
= 16117 16073
all 16118
spec 23 15792 2131
spec 16119 15793 16120
spec 16115 51 16121
subst 16066 16082 16068 16112 16122
subst 16066 16068 15795 16080 16123
s 15794
= 1 16065
+ 15794 0
s 16127
+ 16064 0
s 16129
= 16130 193
add0 15794
law 16132
refl 16128
law 16134
subst 16131 16127 15794 16133 16135
addS 15794 0
law 16137
subst 16066 16128 16125 16136 16138
refl 16062
law 16140
subst 16126 16062 16125 16139 16141
= 15788 193
= 15787 1
* 1 4744
+ 16145 5
+ 1 16146
* 17 16147
* 5 4752
+ 16149 17
+ 5 16150
* 112 16151
= 16152 1
* 17 16146
+ 70 16154
* 112 16150
+ 148 16156
= 16157 1
+ 1364 16154
+ 6250 16156
= 16160 15820
= 16156 1
* 17 16145
+ 16163 69
* 112 16149
+ 16165 421
= 16166 1
+ 15792 69
+ 15809 421
= 16169 15818
refl 16168
law 16171
subst 16170 69 4744 4748 16172
+ 1 421
= 16166 16174
= 16165 1
* 17 4744
* 1 16177
* 5 15163
= 16179 59
= 15163 1
* 4744 17
spec 15919 17 15920
* 69 17
= 15169 1043
refl 16184
law 16186
subst 16185 69 4744 4748 16187
= 1 15169
* 112 70
= 1220 16190
spec 14720 5 14721
spec 16191 17 16192
subst 16189 16184 16177 16193 16187
subst 16181 16184 16182 16188 16194
subst 16181 16182 15791 16183 16195
refl 16178
law 16197
subst 16180 16177 15791 16196 16198
* 1364 4744
spec 15899 4744 15900
* 70 4744
* 148 4752
= 16203 14479
refl 16202
law 16205
subst 16204 70 1364 15905 16206
= 1 16203
spec 6272 4744 15910
subst 16208 16202 16163 16209 16206
subst 16176 16202 16200 16207 16210
subst 16176 16200 16178 16201 16211
subst 16176 16178 15792 16199 16212
refl 16164
law 16214
subst 16175 16163 15792 16213 16215
subst 16167 16168 15807 16173 16216
+ 16149 1
* 112 16218
+ 16165 326
= 16219 16220
spec 14690 16145 14691
spec 16221 5 16222
subst 16162 16164 15807 16217 16223
refl 16159
law 16225
subst 16161 16154 15807 16224 16226
+ 1 16156
= 16157 16228
refl 16155
law 16230
subst 16229 70 1364 15905 16231
subst 16158 16159 15813 16227 16232
spec 14690 1 14691
spec 13888 16146 16234
subst 16153 16155 15813 16233 16235
subst 16153 15813 15794 15830 16236
= 15787 326
= 15786 1
+ 16146 1
+ 16150 5
= 16241 1
+ 16145 13
+ 16149 8
+ 5 16218
= 16244 16245
* 17 6074
+ 16247 8
+ 16247 1
+ 5 16249
= 16248 16250
all 16251
spec 34 16145 2131
spec 16252 1 16253
spec 16246 5 16254
+ 16145 8
+ 16149 18
= 16257 16218
refl 16256
law 16259
subst 16258 8 13 14078 16260
+ 16150 1
+ 16149 25
= 16262 16263
+ 16247 5
+ 16265 1
= 16266 16248
all 16267
spec 23 16145 2131
spec 16268 5 16269
spec 16264 1 16270
subst 16242 16256 16243 16261 16271
subst 16242 16243 16147 16255 16272
= 15786 13
= 15785 1
* 5 15801
* 17 15804
= 16277 1
+ 5 16145
spec 13212 16145 13213
* 5 1364
+ 2005 16281
* 17 6250
+ 13875 16283
= 16284 1
+ 5 16281
+ 17 16283
= 16287 25
= 16283 1
* 64 17
spec 6256 17 6258
* 59 17
* 69 112
= 16293 1043
refl 16292
law 16295
subst 16294 59 64 6265 16296
= 1 16293
spec 84 17 6275
subst 16298 16292 16281 16299 16296
subst 16289 16292 16290 16297 16300
subst 16289 16290 16145 16291 16301
refl 16286
law 16303
subst 16288 16281 16145 16302 16304
+ 1 16283
= 16284 16306
refl 16282
law 16308
subst 16307 2005 5 8632 16309
subst 16285 16286 16279 16305 16310
spec 13904 1364 13905
subst 16278 16282 16279 16311 16312
subst 16278 16279 16146 16280 16313
= 15785 70
refl 475
law 16316
subst 16315 474 15801 16021 16317
subst 16275 16276 16146 16314 16318
refl 476
law 16320
subst 16274 475 16146 16319 16321
subst 16239 16240 16147 16273 16322
refl 477
law 16324
subst 16238 476 16147 16323 16325
subst 16144 16148 15794 16237 16326
refl 478
law 16328
subst 16143 477 15794 16327 16329
subst 15789 16125 16062 16142 16330
subst 15789 16062 15795 16124 16331
subst 15789 15795 480 16061 16332
gen 16333
gen 16334
gen 16335
mp 484 15783 16336
intro 16337
* 10540 5
* 11162 1
s 16340
= 16339 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
= 58 267
imp 16349 89
all 16350
spec 11923 193 2131
spec 308 1 2131
mp 308 16352 16353
= 113 127
imp 16355 89
all 16356
imp 16357 89
imp 707 186
imp 11782 16359
spec 15444 17 15445
spec 16360 112 16361
+ 193 5
= 16363 17
spec 493 5 2131
+ 6 17
= 16366 1
+ 51 13
+ 168 5
= 1 16369
= 16369 1
+ 8863 5
= 16372 1
+ 51 18
= 16374 304
refl 15298
law 16376
subst 16375 8 13 14078 16377
+ 8863 1
+ 51 25
= 16379 16380
spec 15839 5 15840
spec 16381 1 16382
subst 16373 15298 16368 16378 16383
= 16369 13
= 168 1
+ 5 51
spec 13212 51 13213
= 1 8891
= 8891 1
+ 5 0
s 16391
= 8898 193
add0 5
law 16394
refl 16392
law 16396
subst 16393 16391 5 16395 16397
addS 5 0
law 16399
subst 16390 16392 6 16398 16400
refl 16387
law 16402
subst 16389 16387 6 16401 16403
subst 16386 16387 14036 16388 16404
refl 7
law 16406
subst 16385 6 14036 16405 16407
subst 16371 15837 16368 16384 16408
subst 16370 7 16368 16409 16407
+ 304 5
spec 15839 1 15840
spec 15838 5 16412
= 16366 42
= 6 1
+ 1 51
spec 15 1 2131
spec 14 51 16417
= 1 16387
= 16387 1
+ 1 0
s 16421
= 16392 193
add0 1
law 16424
refl 16422
law 16426
subst 16423 16421 1 16425 16427
addS 1 0
law 16429
subst 16420 16422 193 16428 16430
refl 16416
law 16432
subst 16419 16416 193 16431 16433
subst 16415 16416 304 16418 16434
refl 16363
law 16436
subst 16414 193 304 16435 16437
subst 16367 16411 16368 16413 16438
subst 16367 16368 7 16410 16439
subst 16367 7 17 2131 16440
mp 16364 16365 16441
intro 16442
mp 495 16362 16443
mp 16358 16444 2131
mp 13234 16354 16445
* 12069 5
s 15706
= 16447 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
* 10540 1
* 10539 10539
* 10539 16457
s 16458
= 16456 16459
imp 16460 89
all 16461
= 304 10539
imp 16463 89
all 16464
imp 16465 89
spec 419 452 2131
= 304 640
imp 16468 89
all 16469
imp 16470 89
imp 317 16471
imp 13396 16472
spec 324 168 2131
spec 16473 267 16474
mp 13392 16475 13427
mp 6016 16476 2131
mp 16466 16467 16477
* 635 762
s 16479
* 16480 5
s 15691
= 16481 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
* 633 17
* 633 12068
* 16490 16491
+ 16492 5
* 12069 16493
= 16494 16448
imp 16495 89
all 16496
imp 16497 89
* 371 10539
* 2024 16499
+ 16500 1
spec 16487 16501 2131
* 10540 16501
* 11162 16500
s 16504
= 16503 16505
spec 16496 16500 2131
= 16494 1
* 10540 16500
+ 16509 16456
* 12069 16492
+ 16511 16447
= 16512 1
+ 16509 16459
* 12068 12068
* 12068 16515
s 16516
+ 16511 16517
= 16518 1
* 585 16500
s 16520
+ 16509 16521
* 11100 16492
s 16523
+ 16511 16524
= 16525 1
+ 10540 585
* 16527 16500
s 16528
+ 12069 11100
* 16530 16492
s 16531
* 1 16492
s 16533
= 16532 16534
= 1 11191
= 11191 1
+ 371 168
* 16538 584
s 16539
+ 633 371
* 16541 591
s 16542
= 16543 1
+ 10539 585
s 16545
= 1 16530
+ 12069 1
+ 12068 1
s 16549
= 16548 16550
spec 11 10539 2131
spec 16551 585 16552
refl 16527
law 16554
subst 16547 16527 16546 16553 16555
= 16543 193
* 16541 1
+ 643 376
= 16558 16559
+ 635 5
* 16561 1
+ 12662 59
= 16562 16563
all 16564
spec 80 371 2131
spec 16565 168 16566
spec 16560 584 16567
refl 16540
law 16569
subst 16557 16539 16545 16568 16570
subst 16544 16546 16527 16556 16571
s 3172
= 11191 16573
+ 371 17
s 16575
= 1 16541
addS 371 17
law 16578
refl 16538
law 16580
subst 16577 16538 16576 16579 16581
= 635 193
+ 633 112
= 1 16584
refl 16575
law 16586
subst 16585 16575 127 2131 16587
refl 633
law 16589
subst 16583 127 16575 16588 16590
subst 14047 16576 16538 16582 16591
refl 11162
law 16593
subst 16574 633 16538 16592 16594
subst 16537 16540 16527 16572 16595
subst 16536 11162 16527 16596 16594
refl 16529
law 16598
subst 16535 16527 11162 16597 16599
+ 16509 16520
s 16601
+ 16511 16523
s 16603
= 16604 193
= 1 16531
* 16530 1
* 12069 1
* 11100 1
+ 16608 16609
= 16607 16610
+ 16480 5
* 16612 1
* 16480 1
+ 16614 59
= 16613 16615
all 16616
spec 80 10540 2131
spec 16617 585 16618
spec 16611 16500 16619
refl 16528
law 16621
subst 16606 16528 16601 16620 16622
refl 16602
law 16624
subst 16605 16601 16528 16623 16625
addS 16509 16520
law 16627
subst 16526 16602 16529 16626 16628
subst 16526 16529 16505 16600 16629
+ 16511 193
= 16518 16631
= 1 16523
= 16523 1
* 168 2024
* 584 16499
* 16635 16636
* 591 16491
* 1 16638
= 16639 16516
* 371 16490
= 1 16641
= 16641 1
* 168 5
* 371 16644
* 371 17
* 633 16646
= 16647 643
refl 16645
law 16649
subst 16648 16644 584 2131 16650
+ 16149 6250
+ 4744 16652
+ 5 16653
= 1 16647
= 16647 1
+ 5 4744
* 8865 16657
* 8920 14483
= 16659 1
+ 16657 16652
+ 14483 1
+ 17 15856
= 16662 16663
spec 13780 4744 13781
spec 16664 16652 16665
* 51 16657
* 112 16657
+ 16667 16668
* 51 14483
* 127 14483
+ 16670 16671
= 16672 1
+ 16657 16668
+ 14483 16671
= 16675 16662
= 16671 1
+ 6250 16149
+ 1 3650
= 15824 16679
spec 15 6250 2131
spec 16680 16149 16681
* 112 4744
+ 148 16683
* 127 4752
+ 146 16685
= 16686 1
+ 6250 16683
+ 3650 16685
= 16689 15824
= 16685 1
* 5 421
* 17 6107
= 16693 70
refl 16692
law 16695
subst 16694 421 4752 14870 16696
* 6250 17
spec 8085 17 8086
* 148 17
* 146 112
= 16701 1043
refl 16700
law 16703
subst 16702 148 6250 8092 16704
= 1 16701
spec 8098 17 8105
subst 16706 16700 16683 16707 16704
subst 16691 16700 16698 16705 16708
subst 16691 16698 16692 16699 16709
subst 16691 16692 16149 16697 16710
refl 16688
law 16712
subst 16690 16683 16149 16711 16713
+ 1 16685
= 16686 16715
refl 16684
law 16717
subst 16716 148 6250 8092 16718
subst 16687 16688 16678 16714 16719
* 127 25
+ 146 1413
= 16721 16722
* 267 8
+ 8099 1268
= 16724 16725
all 16726
spec 74 112 2131
spec 16727 5 16728
spec 16723 4744 16729
subst 16677 16684 16678 16720 16730
subst 16677 16678 16652 16682 16731
refl 16674
law 16733
subst 16676 16668 16652 16732 16734
+ 1 16671
= 16672 16736
= 16670 1
* 51 4744
+ 233 16739
+ 9562 15242
= 16741 1
+ 5 16739
+ 17 15242
= 16744 25
spec 56 4744 2131
refl 16743
law 16747
subst 16745 16739 4744 16746 16748
+ 1 15242
= 16741 16750
refl 16740
law 16752
subst 16751 233 5 15256 16753
subst 16742 16743 16657 16749 16754
spec 15263 4744 15269
subst 16738 16740 16657 16755 16756
refl 16669
law 16758
subst 16737 16667 16657 16757 16759
subst 16673 16674 16661 16735 16760
spec 15363 16657 15364
subst 16660 16669 16661 16761 16762
subst 16660 16661 16654 16666 16763
* 8865 16644
* 8920 16646
= 16766 15361
= 16646 1
* 8863 5
* 8865 17
= 16770 1
+ 233 69
+ 9562 421
= 16773 1
+ 5 69
+ 17 421
= 16776 25
refl 16775
law 16778
subst 16777 69 4744 4748 16779
= 16773 16174
refl 16772
law 16782
subst 16781 233 5 15256 16783
subst 16774 16775 16657 16780 16784
= 15343 15346
spec 14040 17 14041
spec 16786 5 16787
subst 16771 16772 16657 16785 16788
= 16646 1364
refl 16644
law 16791
subst 16790 168 8863 8910 16792
subst 16768 16769 16657 16789 16793
refl 16765
law 16795
subst 16767 16644 16657 16794 16796
* 1 16646
= 16647 16798
subst 16799 371 8865 14844 16650
subst 16656 16765 16658 16797 16800
subst 16656 16658 16654 16764 16801
subst 16655 16645 16654 16802 16650
+ 5 6250
* 8863 16804
+ 17 3650
* 8865 16806
= 16807 1
+ 4744 16149
+ 16804 16809
+ 4752 16247
+ 16806 16811
= 16812 1
+ 6250 16809
+ 5 16814
+ 3650 16811
+ 17 16816
= 16817 25
= 16816 1
+ 4744 16678
+ 3650 16247
+ 4752 16821
= 16822 15856
refl 16820
law 16824
subst 16823 16678 16652 16682 16825
+ 3650 15856
+ 4752 15824
= 16827 16828
+ 869 8
+ 869 1
+ 5 16831
= 16830 16832
all 16833
spec 34 6250 2131
spec 16834 4744 16835
spec 16829 16149 16836
subst 16819 16820 16653 16826 16837
refl 16815
law 16839
subst 16818 16814 16653 16838 16840
+ 16806 1
+ 17 15824
= 16842 16843
spec 13780 6250 13781
spec 16844 16809 16845
subst 16813 16815 16654 16841 16846
* 51 16804
* 17 16804
+ 16848 16849
* 51 16806
* 112 16806
+ 16851 16852
= 16853 1
+ 16804 16849
+ 16806 16852
= 16856 16842
= 16852 1
+ 69 16283
* 112 3650
+ 421 16860
= 16861 1
+ 4744 16283
+ 4752 16860
= 16864 15856
= 16860 1
* 4744 112
spec 15919 112 15920
* 421 127
= 16869 1636
refl 16293
law 16871
subst 16870 69 4744 4748 16872
= 1 16869
spec 16191 112 16192
subst 16874 16293 16283 16875 16872
subst 16866 16293 16867 16873 16876
subst 16866 16867 16149 16868 16877
refl 16863
law 16879
subst 16865 16283 16149 16878 16880
+ 1 16860
= 16861 16882
refl 16859
law 16884
subst 16883 69 4744 4748 16885
subst 16862 16863 16809 16881 16886
* 112 25
+ 421 326
= 16888 16889
spec 14690 5 14691
spec 16890 6250 16891
subst 16858 16859 16809 16887 16892
refl 16855
law 16894
subst 16857 16849 16809 16893 16895
+ 1 16852
= 16853 16897
= 16851 1
+ 233 15954
* 51 3650
+ 9562 16901
= 16902 1
+ 5 15954
+ 17 16901
= 16905 25
spec 56 6250 2131
refl 16904
law 16908
subst 16906 15954 6250 16907 16909
+ 1 16901
= 16902 16911
refl 16900
law 16913
subst 16912 233 5 15256 16914
subst 16903 16904 16804 16910 16915
spec 15263 6250 15269
subst 16899 16900 16804 16916 16917
refl 16850
law 16919
subst 16898 16848 16804 16918 16920
subst 16854 16855 16810 16896 16921
spec 16786 16804 16787
subst 16808 16850 16810 16922 16923
subst 16808 16810 16654 16847 16924
* 8863 2024
* 8865 16490
= 16927 15343
= 16490 1
* 8865 5
* 8920 17
= 16931 1
+ 233 148
+ 9562 146
= 16934 1
+ 5 148
+ 17 146
= 16937 25
refl 16936
law 16939
subst 16938 148 6250 8092 16940
+ 1 146
= 16934 16942
refl 16933
law 16944
subst 16943 233 5 15256 16945
subst 16935 16936 16804 16941 16946
spec 15363 5 15364
subst 16932 16933 16804 16947 16948
= 16490 1364
refl 2024
law 16951
subst 16950 371 8865 14844 16952
subst 16929 16930 16804 16949 16953
refl 16926
law 16955
subst 16928 2024 16804 16954 16956
* 1 16490
= 16641 16958
refl 16635
law 16960
subst 16959 168 8863 8910 16961
subst 16643 16926 16805 16957 16962
subst 16643 16805 16654 16925 16963
subst 16643 16654 16645 16803 16964
subst 16643 16645 10539 16651 16965
subst 16642 16635 10539 16966 16961
* 12068 1
= 16968 16516
= 1 16638
= 16638 1
* 584 371
* 16972 10539
* 591 633
* 16974 12068
* 1 12068
= 16975 16976
= 1783 3172
spec 66 584 2131
spec 16978 371 16979
refl 16973
law 16981
subst 16977 16972 10539 16980 16982
= 1 16975
* 16974 1
* 591 643
= 16985 16986
* 762 5
* 16988 1
* 762 59
= 16989 16990
all 16991
spec 86 584 2131
spec 16992 371 16993
spec 16987 10539 16994
subst 16984 16973 16636 16995 16982
subst 16971 16973 16457 16983 16996
refl 16636
law 16998
subst 16970 16636 16457 16997 16999
refl 16458
law 17001
subst 16969 16457 16636 17000 17002
subst 16640 10539 16635 16967 17003
* 16490 1
* 11100 17005
* 16641 1783
= 17006 17007
* 11146 59
* 640 2199
= 17009 17010
all 17011
* 9476 59
* 1016 70
= 17013 17014
all 17015
all 17016
spec 427 168 2131
spec 17017 584 17018
spec 17012 2024 17019
spec 17008 16499 17020
subst 16634 16637 16458 17004 17021
refl 16520
law 17023
subst 16633 16520 16458 17022 17024
refl 16514
law 17026
subst 16632 16458 16520 17025 17027
subst 16519 16522 16505 16630 17028
+ 16511 1
= 16512 17030
refl 16510
law 17032
subst 17031 16456 16459 2131 17033
subst 16513 16514 16505 17029 17034
+ 16492 1
* 12069 17036
+ 16511 16608
= 17037 17038
* 16480 8
+ 16481 16614
= 17040 17041
all 17042
spec 74 10540 2131
spec 17043 16500 17044
spec 17039 1 17045
subst 16508 16510 16505 17035 17046
mp 16506 16507 17047
intro 17048
mp 16498 16502 17049
intro 17050
mp 16489 2131 17051
intro 17052
gen 17053
mp 16462 16478 17054
intro 17055
dne 17056
mp 16455 2131 17057
intro 17058
gen 17059
mp 16351 16446 17060
intro 17061
dne 17062
mp 16348 2131 17063
intro 17064
gen 17065
mp 450 2131 17066
intro 17067
dne 17068
intro 17069
intro 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
mp 473 16338 17077
intro 17078
* 6107 69
= 17080 1
* 112 83
* 112 69
* 127 17083
= 17084 1
* 112 6255
* 146 148
= 1 17087
spec 8098 70 8105
refl 423
law 17090
subst 17088 423 17086 17089 17091
= 17084 1413
= 17083 1
* 17 148
= 1 17095
= 17095 1
= 17095 70
refl 6255
law 17099
subst 17098 70 1364 15905 17100
subst 17097 16281 16145 16302 17101
subst 17096 6255 16145 17102 17100
* 17 64
= 16683 1
* 1 69
= 16692 59
refl 17106
law 17108
subst 17107 69 4744 4748 17109
* 1364 5
spec 15899 5 15900
* 70 5
= 16700 1364
refl 17113
law 17115
subst 17114 70 1364 15905 17116
= 1 16700
spec 6272 5 15910
subst 17118 17113 17104 17119 17116
subst 17105 17113 17111 17117 17120
subst 17105 17111 17106 17112 17121
subst 17105 17106 16145 17110 17122
= 17083 326
refl 83
law 17125
subst 17124 59 64 6265 17126
subst 17094 17104 16145 17123 17127
subst 17094 16145 6255 17103 17128
refl 17082
law 17130
subst 17093 83 6255 17129 17131
subst 17085 17086 423 17092 17132
spec 15178 59 15179
subst 17081 17082 423 17133 17134
gen 17135
gen 17136
gen 17137
gen 17138
mp 428 17079 17139
intro 17140
spec 410 1 2131
mp 317 17142 2131
* 168 1
* 17 15790
s 17145
= 17144 17146
imp 17147 89
all 17148
imp 17149 89
s 59
* 6 17151
= 17152 414
spec 17148 17151 2131
s 64
* 193 17155
* 1 1
* 1 17157
s 17158
= 17156 17159
subst 1607 5 193 2131 4245
* 6 5
s 17162
* 10780 17163
= 17164 1
+ 17157 17158
+ 17157 17166
+ 17157 17167
+ 1 17168
+ 1 17169
+ 1 17170
+ 51 17171
+ 51 17172
* 193 193
* 193 17174
s 17175
* 6 6
* 6 17177
s 17178
= 1 17179
= 17179 1
+ 17172 51
+ 412 413
+ 412 17183
+ 412 17184
+ 5 17185
+ 5 17186
+ 5 17187
+ 51 17188
+ 17189 51
= 17190 1
+ 17171 51
+ 51 17192
+ 17188 51
+ 51 17194
= 17195 304
= 17194 1
+ 51 17170
+ 1 17198
spec 15299 17170 15301
+ 17170 51
+ 1 17201
+ 17187 51
+ 5 17203
= 17204 8
= 17203 1
+ 51 17169
+ 1 17207
spec 15299 17169 15301
+ 17169 51
+ 1 17210
+ 17186 51
+ 5 17212
= 17213 8
= 17212 1
+ 51 17168
+ 1 17216
spec 15299 17168 15301
+ 17168 51
+ 1 17219
+ 17185 51
+ 5 17221
= 17222 8
= 17221 1
+ 51 17167
+ 17157 17225
+ 412 304
+ 412 1
+ 51 17228
= 17227 17229
+ 15790 8
+ 15790 1
+ 5 17232
= 17231 17233
all 17234
spec 34 17157 2131
spec 17235 51 17236
spec 17230 17167 17237
+ 17167 51
+ 17157 17239
+ 17184 51
+ 412 17241
= 17242 17228
= 17241 1
+ 51 17166
+ 17157 17245
spec 17230 17166 17237
+ 17166 51
+ 17157 17248
+ 17183 51
+ 412 17250
= 17251 17228
= 17250 1
+ 51 17158
+ 17157 17254
spec 17230 17158 17237
+ 17158 51
+ 17157 17257
+ 413 51
+ 412 17259
= 17260 17228
+ 413 1
+ 1 413
= 17262 17263
spec 15 17158 2131
spec 17264 51 17265
refl 17258
law 17267
subst 17261 17257 17254 17266 17268
+ 17183 1
+ 412 17262
= 17270 17271
+ 15790 5
+ 17273 1
= 17274 17231
all 17275
spec 23 17157 2131
spec 17276 17158 17277
spec 17272 51 17278
subst 17253 17258 17255 17269 17279
subst 17253 17255 17245 17256 17280
refl 17249
law 17282
subst 17252 17248 17245 17281 17283
+ 17184 1
+ 412 17270
= 17285 17286
spec 17276 17166 17277
spec 17287 51 17288
subst 17244 17249 17246 17284 17289
subst 17244 17246 17225 17247 17290
refl 17240
law 17292
subst 17243 17239 17225 17291 17293
+ 17185 1
+ 412 17285
= 17295 17296
spec 17276 17167 17277
spec 17297 51 17298
subst 17224 17240 17226 17294 17299
subst 17224 17226 17216 17238 17300
refl 17220
law 17302
subst 17223 17219 17216 17301 17303
+ 17186 1
+ 5 17295
= 17305 17306
spec 22 17168 13822
spec 17307 51 17308
subst 17215 17220 17217 17304 17309
subst 17215 17217 17207 17218 17310
refl 17211
law 17312
subst 17214 17210 17207 17311 17313
+ 17187 1
+ 5 17305
= 17315 17316
spec 22 17169 13822
spec 17317 51 17318
subst 17206 17211 17208 17314 17319
subst 17206 17208 17198 17209 17320
refl 17202
law 17322
subst 17205 17201 17198 17321 17323
+ 17188 1
+ 5 17315
= 17325 17326
spec 22 17170 13822
spec 17327 51 17328
subst 17197 17202 17199 17324 17329
subst 17197 17199 17172 17200 17330
refl 17193
law 17332
subst 17196 17192 17172 17331 17333
+ 17189 1
+ 51 17325
= 17335 17336
spec 15839 17171 15840
spec 17337 51 17338
subst 17191 17193 17173 17334 17339
s 17172
= 1 17190
+ 17172 0
s 17343
+ 17189 0
s 17345
= 17346 193
add0 17172
law 17348
refl 17344
law 17350
subst 17347 17343 17172 17349 17351
addS 17172 0
law 17353
subst 17191 17344 17341 17352 17354
refl 17182
law 17356
subst 17342 17182 17341 17355 17357
= 17179 193
= 17178 1
+ 1 17157
+ 1 17361
+ 51 17362
* 304 17363
+ 5 412
+ 5 17365
+ 51 17366
* 14036 17367
= 17368 1
+ 1 17167
+ 17363 17370
+ 5 17184
+ 17367 17372
= 17373 1
+ 17362 17370
+ 51 17375
+ 17366 17372
+ 51 17377
= 17378 304
= 17377 1
+ 17361 17370
+ 1 17381
+ 17365 17372
+ 5 17383
= 17384 8
= 17383 1
+ 17157 17370
+ 1 17387
+ 412 17372
+ 5 17389
= 17390 8
+ 412 8
+ 5 17228
= 17392 17393
spec 17235 1 17236
spec 17394 17167 17395
refl 17388
law 17397
subst 17391 17387 17169 17396 17398
+ 17365 1
= 17400 17393
spec 22 17157 13822
spec 17401 17370 17402
subst 17386 17388 17170 17399 17403
refl 17382
law 17405
subst 17385 17381 17170 17404 17406
+ 17366 1
+ 5 17400
= 17408 17409
spec 22 17361 13822
spec 17410 17370 17411
subst 17380 17382 17171 17407 17412
refl 17376
law 17414
subst 17379 17375 17171 17413 17415
+ 17367 1
+ 51 17408
= 17417 17418
spec 15839 17362 15840
spec 17419 17370 17420
subst 17374 17376 17172 17416 17421
* 51 17363
* 1 17363
+ 17423 17424
* 51 17367
* 5 17367
+ 17426 17427
= 17428 1
+ 17363 17424
+ 17367 17427
= 17431 17417
= 17427 1
* 1 17362
+ 52 17434
* 5 17366
+ 2005 17436
= 17437 1
+ 1 17434
+ 5 17436
= 17440 8
= 17436 1
* 1 17361
+ 17157 17443
* 5 17365
+ 412 17445
= 17446 17228
* 5 8
+ 412 59
= 17448 17449
spec 73 1 13925
spec 17450 17157 17451
refl 17444
law 17453
subst 17447 17443 17166 17452 17454
spec 17450 17361 17451
subst 17442 17444 17167 17455 17456
refl 17439
law 17458
subst 17441 17434 17167 17457 17459
+ 1 17436
= 17437 17461
refl 17435
law 17463
subst 17462 52 1 13933 17464
subst 17438 17439 17370 17460 17465
spec 13940 17362 13941
subst 17433 17435 17370 17466 17467
refl 17430
law 17469
subst 17432 17424 17370 17468 17470
+ 1 17427
= 17428 17472
= 17426 1
* 51 17362
+ 3935 17475
* 51 17366
+ 3935 17477
= 17478 1
+ 51 17475
+ 51 17477
= 17481 304
= 17477 1
* 51 17361
+ 55 17484
* 51 17365
+ 233 17486
= 17487 1
+ 1 17484
+ 5 17486
= 17490 8
= 17486 1
* 51 17157
+ 55 17493
* 51 412
+ 233 17495
= 17496 1
+ 1 17493
+ 5 17495
= 17499 8
spec 56 17157 2131
refl 17498
law 17502
subst 17500 17493 17157 17501 17503
+ 1 17495
= 17496 17505
refl 17494
law 17507
subst 17506 55 1 4251 17508
subst 17497 17498 17361 17504 17509
spec 15267 1 15268
spec 15266 17157 17511
subst 17492 17494 17361 17510 17512
refl 17489
law 17514
subst 17491 17484 17361 17513 17515
+ 1 17486
= 17487 17517
refl 17485
law 17519
subst 17518 55 1 4251 17520
subst 17488 17489 17362 17516 17521
spec 15266 17361 17511
subst 17483 17485 17362 17522 17523
refl 17480
law 17525
subst 17482 17475 17362 17524 17526
+ 1 17477
= 17478 17528
refl 17476
law 17530
subst 17529 3935 51 3936 17531
subst 17479 17480 17363 17527 17532
spec 15972 17362 15973
subst 17474 17476 17363 17533 17534
refl 17425
law 17536
subst 17473 17423 17363 17535 17537
subst 17429 17430 17371 17471 17538
spec 14040 1 14041
spec 14039 17363 17540
subst 17369 17425 17371 17539 17541
subst 17369 17371 17172 17422 17542
* 304 17174
* 14036 17177
= 17545 14037
= 17177 1
* 304 304
* 14036 14036
= 17549 1
+ 304 17361
spec 15838 17361 16412
* 1 304
+ 15970 17553
* 51 14036
* 5 14036
+ 17555 17556
= 17557 1
+ 304 17553
+ 14036 17556
= 17560 15837
= 17556 1
+ 52 17157
+ 2005 412
+ 1 412
= 17564 17565
refl 17563
law 17567
subst 17566 52 1 13933 17568
spec 13940 1 13941
subst 17562 17563 17361 17569 17570
refl 17559
law 17572
subst 17561 17553 17361 17571 17573
+ 1 17556
= 17557 17575
= 17555 1
+ 3935 233
= 17578 1
+ 51 55
+ 51 233
= 17581 304
refl 17580
law 17583
subst 17582 55 1 4251 17584
+ 1 233
= 17578 17586
refl 15971
law 17588
subst 17587 3935 51 3936 17589
subst 17579 17580 304 17585 17590
spec 15972 1 15973
subst 17577 15971 304 17591 17592
refl 17554
law 17594
subst 17576 15970 304 17593 17595
subst 17558 17559 17551 17574 17596
spec 14039 304 17540
subst 17550 17554 17551 17597 17598
subst 17550 17551 17363 17552 17599
* 304 193
* 14036 6
= 17602 14037
refl 17601
law 17604
subst 17603 193 304 16435 17605
* 1 6
= 17177 17607
refl 17174
law 17609
subst 17608 193 304 16435 17610
subst 17547 17601 17548 17606 17611
subst 17547 17548 17363 17600 17612
refl 17544
law 17614
subst 17546 17174 17363 17613 17615
* 1 17177
= 17178 17617
refl 17175
law 17619
subst 17618 193 304 16435 17620
subst 17360 17544 17364 17616 17621
subst 17360 17364 17172 17543 17622
refl 17176
law 17624
subst 17359 17175 17172 17623 17625
subst 17181 17341 17182 17358 17626
subst 17181 17182 17173 17340 17627
subst 17180 17176 17173 17628 17625
+ 51 304
+ 51 17361
* 17630 17631
+ 51 14036
+ 51 17365
* 17633 17634
= 17635 1
+ 1 17370
+ 51 17637
+ 17631 17638
+ 5 17372
+ 51 17640
+ 17634 17641
= 17642 1
+ 17361 17638
+ 51 17644
+ 17365 17641
+ 51 17646
= 17647 304
= 17646 1
+ 17157 17638
+ 1 17650
+ 412 17641
+ 5 17652
= 17653 8
= 17652 1
+ 17157 17637
+ 51 17656
+ 412 17640
+ 51 17658
= 17659 304
= 17658 1
spec 17394 17370 17395
subst 17661 17388 17170 17399 17662
refl 17657
law 17664
subst 17660 17656 17170 17663 17665
spec 17230 17637 17237
subst 17655 17657 17198 17666 17667
refl 17651
law 17669
subst 17654 17650 17198 17668 17670
spec 17401 17638 17402
subst 17649 17651 17199 17671 17672
subst 17649 17199 17172 17200 17673
refl 17645
law 17675
subst 17648 17644 17172 17674 17676
+ 17634 1
+ 51 17400
= 17678 17679
spec 15839 17361 15840
spec 17680 17638 17681
subst 17643 17645 17173 17677 17682
* 51 17631
* 304 17631
+ 17684 17685
* 51 17634
* 14036 17634
+ 17687 17688
= 17689 1
+ 17631 17685
+ 17634 17688
= 17692 17678
= 17688 1
+ 1 17166
+ 17631 17695
+ 5 17183
+ 17634 17697
= 17698 1
+ 17361 17695
+ 51 17700
+ 17365 17697
+ 51 17702
= 17703 304
= 17702 1
+ 17157 17695
+ 1 17706
+ 412 17697
+ 5 17708
= 17709 8
spec 17394 17166 17395
refl 17707
law 17712
subst 17710 17706 17370 17711 17713
spec 17401 17695 17402
subst 17705 17707 17637 17714 17715
refl 17701
law 17717
subst 17704 17700 17637 17716 17718
spec 17680 17695 17681
subst 17699 17701 17638 17719 17720
* 1 17631
+ 17684 17722
* 5 17634
+ 17687 17724
= 17725 1
+ 17631 17722
+ 17634 17724
= 17728 17678
= 17724 1
+ 52 17443
+ 2005 17445
= 17732 1
+ 1 17443
+ 5 17445
= 17735 8
refl 17734
law 17737
subst 17736 17443 17166 17452 17738
+ 1 17445
= 17732 17740
refl 17731
law 17742
subst 17741 52 1 13933 17743
subst 17733 17734 17695 17739 17744
spec 13940 17361 13941
subst 17730 17731 17695 17745 17746
refl 17727
law 17748
subst 17729 17722 17695 17747 17749
+ 1 17724
= 17725 17751
= 17687 1
+ 3935 17484
+ 3935 17486
= 17755 1
+ 51 17484
+ 51 17486
= 17758 304
refl 17757
law 17760
subst 17759 17484 17361 17513 17761
= 17755 17517
refl 17754
law 17764
subst 17763 3935 51 3936 17765
subst 17756 17757 17631 17762 17766
spec 15972 17361 15973
subst 17753 17754 17631 17767 17768
refl 17723
law 17770
subst 17752 17684 17631 17769 17771
subst 17726 17727 17696 17750 17772
spec 14039 17631 17540
subst 17694 17723 17696 17773 17774
subst 17694 17696 17638 17721 17775
refl 17691
law 17777
subst 17693 17685 17638 17776 17778
+ 1 17688
= 17689 17780
refl 17686
law 17782
subst 17781 17684 17631 17769 17783
subst 17690 17691 17639 17779 17784
* 17633 1
+ 55 14037
= 17786 17787
spec 14040 304 14041
spec 17788 17631 17789
subst 17636 17686 17639 17785 17790
subst 17636 17639 17173 17683 17791
* 193 1
s 17793
* 17630 17794
* 17633 17163
= 17796 17786
= 17163 1
+ 17361 51
+ 17365 51
= 17800 1
+ 51 17157
+ 1 17802
spec 15299 17157 15301
+ 17157 51
+ 1 17805
+ 412 51
+ 5 17807
= 17808 8
= 17228 17565
spec 15 17157 2131
spec 17810 51 17811
refl 17806
law 17813
subst 17809 17805 17802 17812 17814
spec 17401 51 17402
subst 17801 17806 17803 17815 17816
subst 17801 17803 17631 17804 17817
s 17361
= 1 17800
+ 17361 0
s 17821
+ 17365 0
s 17823
= 17824 193
add0 17361
law 17826
refl 17822
law 17828
subst 17825 17821 17361 17827 17829
addS 17361 0
law 17831
subst 17801 17822 17819 17830 17832
refl 17799
law 17834
subst 17820 17799 17819 17833 17835
= 17163 193
= 17162 1
* 304 1
* 14036 5
= 17840 1
+ 55 17157
+ 233 412
= 17843 17565
refl 17842
law 17845
subst 17844 55 1 4251 17846
spec 14039 1 17540
subst 17841 17842 17361 17847 17848
= 17162 64
refl 17793
law 17851
subst 17850 193 304 16435 17852
subst 17838 17839 17361 17849 17853
refl 17794
law 17855
subst 17837 17793 17361 17854 17856
subst 17798 17819 17799 17836 17857
subst 17798 17799 17631 17818 17858
refl 17795
law 17860
subst 17797 17794 17631 17859 17861
* 1 17163
= 17164 17863
s 193
= 10780 1
+ 304 51
+ 14036 51
= 17868 1
+ 51 16416
+ 51 16387
= 17871 304
refl 17870
law 17873
subst 17872 16416 304 16418 17874
spec 15838 51 16412
subst 17869 17870 17630 17875 17876
s 304
= 1 17868
+ 304 0
s 17880
+ 14036 0
s 17882
= 17883 193
add0 304
law 17885
refl 17881
law 17887
subst 17884 17880 304 17886 17888
addS 304 0
law 17890
subst 17869 17881 17878 17889 17891
refl 17867
law 17893
subst 17879 17867 17878 17892 17894
= 10780 193
refl 17865
law 17897
subst 17896 193 304 16435 17898
subst 17866 17878 17867 17895 17899
subst 17866 17867 17630 17877 17900
* 17865 17794
refl 17902
law 17903
subst 17864 17865 17630 17901 17904
subst 17165 17795 17632 17862 17905
subst 17165 17632 17173 17792 17906
subst 17165 17173 17176 17629 17907
subst 17160 193 5 17161 17908
mp 17153 17154 17909
intro 17910
mp 17150 2131 17911
intro 17912
gen 17913
mp 196 17143 17914
intro 17915
dne 17916
intro 17917
gen 17918
mp 420 17141 17919
intro 17920
mp 317 4491 2131
mp 2543 17922 4717
intro 17923
mp 192 4490 17924
intro 17925
gen 17926
mp 411 17921 17927
intro 17928
imp 398 89
all 17930
= 12459 17
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 688 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
* 193 5
spec 388 17942 2131
spec 17941 17 17943
imp 696 89
all 17945
imp 17946 89
spec 17945 1 2131
imp 12466 696
* 453 1
+ 17950 5
= 17951 584
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 10267 17956
imp 17957 89
imp 17958 10276
all 17959
= 391 591
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 257 17965
imp 17966 89
= 591 259
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 257 17972
imp 17973 89
imp 17967 17974
all 17975
all 17976
spec 402 112 2131
spec 17977 17 17978
spec 17960 5 17979
spec 17949 1 17980
mp 398 17981 2131
mp 266 17948 17982
intro 17983
mp 17947 2131 17984
intro 17985
gen 17986
mp 17931 17944 17987
intro 17988
dne 17989
gen 17990
gen 17991
gen 17992
mp 409 17929 17993
intro 17994
mp 397 2131 12605
intro 17996
dne 17997
mp 257 2131 17998
mp 395 2131 2131
intro 18000
intro 18001
mp 397 2131 18002
intro 18003
dne 18004
spec 536 1 2131
= 1 12618
subst 18007 391 127 2131 12626
subst 7468 391 259 12627 18008
mp 260 18006 18009
intro 18010
mp 538 2131 18011
intro 18012
gen 18013
mp 394 18005 18014
intro 18015
dne 18016
mp 263 17999 18017
intro 18018
intro 18019
gen 18020
gen 18021
gen 18022
gen 18023
mp 403 17995 18024
intro 18025
= 377 168
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 375 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 387 18036
all 18037
= 7 168
imp 18039 89
all 18040
imp 18041 89
+ 17144 5
= 18043 0
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 18042 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
ind 387
+ 58 0
= 18055 0
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
imp 308 18060
imp 18061 89
spec 18051 0 2131
mp 308 2131 16353
* 193 0
+ 18065 0
= 18066 0
spec 18057 0 2131
* 6 0
+ 18069 0
= 18070 1
mul0 193
law 18072
add0 18065
law 18074
subst 18071 18065 0 18073 18075
mp 18067 18068 18076
intro 18077
mp 18059 18064 18078
intro 18079
mp 18062 18063 18080
intro 18081
mp 18053 18054 18082
+ 643 5
= 18084 371
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 15467 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
mp 381 2131 2131
intro 18095
intro 18096
mp 383 2131 18097
intro 18098
dne 18099
+ 12662 5
= 18101 633
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 15550 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
= 6 371
imp 18112 89
= 10479 633
imp 18114 89
all 18115
imp 18116 89
+ 643 168
= 18118 371
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18117 18123
imp 18124 89
spec 18109 6 2131
imp 16386 89
= 10484 5
imp 18128 89
all 18129
imp 18130 89
imp 18127 18131
imp 9668 18132
spec 210 6 2131
spec 18133 371 18134
mp 11803 18135 2131
mp 18113 18136 2131
mp 18117 2131 18137
+ 376 6
= 18139 168
spec 18120 1 2131
+ 640 168
= 18142 1
s 377
s 12648
= 18145 193
refl 18144
law 18147
subst 18146 377 17 2131 18148
addS 376 5
law 18150
subst 18143 18144 168 18149 18151
mp 18140 18141 18152
intro 18153
mp 18122 18138 18154
intro 18155
mp 18125 18126 18156
intro 18157
mp 18111 2131 18158
intro 18159
+ 643 0
= 18161 371
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 13396 18166
imp 18167 89
spec 18109 0 2131
spec 308 112 2131
mp 13396 2131 18170
* 371 193
+ 18172 0
= 18173 168
spec 18163 193 2131
+ 13089 0
= 18176 1
+ 376 371
= 12930 1
+ 64 1
+ 64 168
= 18180 18181
= 1 633
= 1 168
refl 6
law 18185
subst 18184 6 371 2131 18186
refl 371
law 18188
subst 18183 371 6 18187 18189
+ 58 6
refl 18191
law 18192
subst 18182 6 371 18190 18193
subst 18179 18139 168 18152 18194
mulS 371 1
law 18196
add0 18172
law 18198
subst 18177 18172 18178 18197 18199
subst 18177 18178 168 18195 18200
mp 18174 18175 18201
intro 18202
mp 18165 18171 18203
intro 18204
mp 18168 18169 18205
intro 18206
mp 18111 2131 18207
intro 18208
mp 18113 18160 18209
intro 18210
dne 18211
mp 18111 2131 18212
intro 18213
gen 18214
mp 380 18100 18215
intro 18216
dne 18217
intro 18218
mp 383 2131 12820
intro 18220
dne 18221
mp 375 18219 18222
mp 18094 2131 18223
intro 18224
gen 18225
mp 386 2131 18226
intro 18227
dne 18228
intro 18229
gen 18230
mp 18038 18083 18231
gen 18232
mp 389 18026 18233
intro 18234
= 8 371
imp 18236 89
all 18237
imp 18238 89
imp 18239 356
imp 317 18240
all 18241
imp 18242 360
imp 18243 89
imp 18244 89
imp 317 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 368 18250
all 18251
imp 216 89
all 18253
imp 18254 89
imp 18255 356
imp 317 18256
all 18257
imp 18258 200
imp 18259 89
imp 18260 89
imp 317 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
ind 368
= 59 168
imp 18268 89
all 18269
imp 18270 89
imp 18255 18271
imp 317 18272
all 18273
imp 102 89
imp 18274 18275
imp 18276 89
imp 18277 89
imp 308 18278
imp 18279 89
spec 18264 193 2131
= 304 0
imp 18282 89
all 18283
imp 18284 89
spec 181 0 2131
spec 2560 1 2561
spec 2559 0 18287
mp 317 18288 2131
mp 18255 18289 2131
mp 18285 18286 18290
intro 18291
dne 18292
intro 18293
intro 18294
gen 18295
mp 18274 2131 18296
mp 102 18297 12441
intro 18298
mp 18277 18064 18299
intro 18300
mp 18280 18281 18301
intro 18302
mp 18266 18267 18303
= 8 633
imp 18305 89
all 18306
imp 18307 89
imp 18308 356
imp 317 18309
all 18310
imp 707 89
imp 18311 18312
imp 18313 89
imp 18314 89
imp 317 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
* 5 168
= 304 18321
imp 18322 89
all 18323
imp 18324 89
* 17 371
= 59 18326
imp 18327 89
all 18328
imp 18329 89
imp 18239 18330
imp 317 18331
all 18332
= 113 18321
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 18333 18338
imp 18339 89
imp 18340 89
imp 18325 18341
imp 18342 89
spec 18318 17607 2131
= 304 168
imp 18345 89
all 18346
imp 18347 89
spec 323 6 6527
mp 317 18349 2131
spec 308 5 2131
mp 18348 18350 18351
mp 18325 2131 18352
imp 18184 89
= 70 112
imp 18355 89
all 18356
imp 18357 89
= 70 148
imp 18359 89
all 18360
imp 18361 89
imp 18358 18362
spec 337 1 2131
spec 336 5 18364
spec 18363 168 18365
imp 436 488
imp 317 18367
spec 18368 1 2131
mp 317 18369 2131
spec 339 17 15672
spec 209 168 13186
mp 18239 18372 2131
mp 18354 18373 2131
mp 375 18371 18374
mp 352 18370 18375
mp 356 18366 18376
mp 18330 2131 18377
intro 18378
= 64 18321
spec 18328 5 2131
= 1364 18326
subst 1913 1 168 2131 3605
* 1 371
= 376 18384
spec 66 168 2131
spec 18385 5 18386
subst 18382 168 1 18383 18387
mp 18380 18381 18388
intro 18389
mp 18330 2131 18390
intro 18391
mp 18354 18379 18392
intro 18393
dne 18394
intro 18395
intro 18396
gen 18397
mp 18333 2131 18398
= 8 18321
imp 18400 89
all 18401
imp 18402 89
spec 11605 1 11606
spec 13341 17607 18404
mp 121 18405 2131
spec 347 1 2131
spec 346 6 18407
mp 18348 18408 18351
mp 18403 18406 18409
mp 18337 18399 18410
intro 18411
mp 18340 18353 18412
intro 18413
mp 18343 18344 18414
intro 18415
intro 18416
mp 121 2131 2131
intro 18418
intro 18419
mp 361 2131 18420
intro 18421
dne 18422
mp 121 18417 18423
intro 18424
mp 359 2131 2131
intro 18426
intro 18427
mp 361 2131 18428
intro 18429
dne 18430
mp 359 18425 18431
intro 18432
mp 362 2131 2131
intro 18434
intro 18435
mp 364 2131 18436
intro 18437
dne 18438
mp 362 18433 18439
intro 18440
mp 364 2131 11760
intro 18442
dne 18443
mp 317 18441 18444
intro 18445
mp 365 18446 2131
mp 18320 2131 18447
intro 18448
gen 18449
mp 367 2131 18450
intro 18451
dne 18452
intro 18453
gen 18454
mp 18252 18304 18455
gen 18456
mp 370 18235 18457
intro 18458
+ 13875 1
= 18460 69
imp 18461 89
all 18462
imp 18463 89
= 25 13875
imp 18465 89
all 18466
imp 18467 89
= 113 3951
imp 18469 89
all 18470
imp 18471 89
+ 3951 1
= 18473 5
imp 18474 89
all 18475
imp 18476 89
imp 18477 121
imp 18472 18478
spec 13342 2005 13343
spec 18479 59 18480
= 5 2005
spec 13193 2005 13194
= 1 13875
refl 2005
law 18485
subst 18484 2005 5 8632 18486
mp 18482 18483 18487
mp 18468 18481 18488
= 18473 148
imp 18490 89
all 18491
imp 18492 89
imp 317 18493
imp 15489 18494
= 147 7457
imp 18496 89
all 18497
imp 18498 89
imp 108 18499
imp 13388 18500
all 18501
+ 4738 1
= 18503 148
imp 18504 89
all 18505
imp 18506 89
imp 108 18507
imp 6655 18508
all 18509
all 18510
spec 157 5 2131
spec 18511 5 18512
spec 18502 51 18513
spec 18495 1 18514
mp 11795 18515 11797
mp 317 18516 2131
mp 18464 18489 18517
intro 18518
gen 18519
gen 18520
mp 348 18459 18521
intro 18522
+ 8891 1
= 18524 16387
imp 18525 89
all 18526
imp 18527 89
= 8944 18
imp 18529 89
all 18530
imp 18531 89
imp 18532 1314
all 18533
spec 166 5 2131
spec 18534 1 18535
spec 164 51 18536
= 169 16387
imp 18538 89
all 18539
imp 18540 89
= 18524 168
imp 18542 89
all 18543
imp 18544 89
+ 8895 1
= 18546 371
imp 18547 89
all 18548
imp 18549 89
= 18546 5
imp 18551 89
all 18552
imp 18553 89
imp 9668 18554
imp 18550 18555
+ 8932 1
= 18557 17
imp 18558 89
all 18559
imp 18560 89
= 18557 5
imp 18562 89
all 18563
imp 18564 89
imp 108 18565
imp 18561 18566
all 18567
spec 125 16387 2131
spec 18568 6 18569
spec 18556 16416 18570
= 16387 6
imp 16390 18554
spec 110 16387 2131
spec 18573 6 18574
subst 18184 6 14036 16405 18186
subst 16390 14036 6 18576 16388
mp 18572 18575 18577
mp 18545 18571 18578
= 7 16387
imp 18580 89
all 18581
imp 18582 89
= 737 168
imp 18584 89
all 18585
imp 18586 89
imp 186 9668
imp 18587 18588
spec 9681 193 9682
spec 18589 16416 18590
mp 173 18591 2131
= 193 16416
imp 16415 186
spec 110 193 2131
spec 18594 16416 18595
subst 16419 16416 304 16418 16433
subst 16415 304 16416 18597 16435
mp 18593 18596 18598
mp 18583 18592 18599
mp 18541 18579 18600
mp 18528 18537 18601
intro 18602
gen 18603
gen 18604
mp 341 18523 18605
intro 18606
= 1413 421
imp 18608 89
all 18609
imp 18610 89
* 112 64
= 18612 69
spec 18609 64 2131
* 127 4744
= 18615 1
* 326 5
* 7457 17
= 18618 1364
refl 18617
law 18620
subst 18619 326 17 2131 18621
= 1 18618
spec 8813 5 8814
subst 18623 18617 18612 18624 18621
subst 18616 18617 69 18622 18625
mp 18613 18614 18626
intro 18627
mp 18611 2131 18628
intro 18629
gen 18630
mp 329 2131 18631
intro 18632
dne 18633
intro 18634
gen 18635
gen 18636
gen 18637
mp 338 18607 18638
intro 18639
+ 3935 1
= 18641 69
imp 18642 89
all 18643
imp 18644 89
= 304 3935
imp 18646 89
all 18647
imp 18648 89
= 18641 5
imp 18650 89
all 18651
imp 18652 89
imp 18653 317
imp 18649 18654
spec 2560 3935 2561
spec 18655 59 18656
= 51 3935
imp 3492 317
spec 110 51 2131
spec 18659 3935 18660
= 1 3935
refl 3935
law 18663
subst 18662 3935 51 3936 18664
mp 18658 18661 18665
mp 18649 18657 18666
= 18641 148
imp 18668 89
all 18669
imp 18670 89
imp 317 18671
imp 565 18672
= 13407 7457
imp 18674 89
all 18675
imp 18676 89
imp 108 18677
imp 432 18678
all 18679
spec 13422 5 13423
spec 18680 51 18681
spec 18673 1 18682
mp 313 18683 2131
mp 317 18684 2131
mp 18645 18667 18685
intro 18686
intro 18687
gen 18688
gen 18689
mp 325 18640 18690
intro 18691
imp 97 308
spec 175 0 2131
spec 18693 1 18694
mp 97 18695 15449
gen 18696
mp 309 18692 18697
intro 18698
= 51 240
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
imp 238 18704
imp 18705 89
= 51 259
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 257 18711
imp 18712 89
s 4740
+ 18714 1
= 18715 273
imp 18716 89
all 18717
imp 18718 89
+ 278 4740
= 51 18720
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18719 18725
imp 18726 89
imp 18713 18727
imp 251 18728
all 18729
all 18730
imp 18706 89
imp 18731 18732
imp 18733 89
imp 18734 89
imp 18706 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
spec 300 51 2131
s 3935
= 232 18742
imp 18743 89
all 18744
imp 18745 89
* 1 18742
+ 18747 51
= 51 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18746 18753
imp 18754 89
* 168 51
s 18756
= 7 18757
imp 18758 89
all 18759
imp 18760 89
* 1 18757
+ 18762 5
= 51 18763
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 18761 18768
imp 18769 89
s 6250
+ 18771 1
* 271 51
s 18773
= 18772 18774
imp 18775 89
all 18776
imp 18777 89
* 1 18774
+ 18779 6250
= 51 18780
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
imp 18778 18785
imp 18786 89
imp 18770 18787
imp 251 18788
all 18789
all 18790
imp 18755 89
imp 18791 18792
imp 18793 89
imp 18794 89
imp 18755 18795
imp 18796 89
spec 18738 51 2131
+ 231 0
= 18799 18742
spec 18744 0 2131
= 18799 1
+ 51 51
= 1 18742
= 18742 1
= 1 18803
= 18803 1
+ 51 0
s 18808
= 18809 193
add0 51
law 18811
refl 18809
law 18813
subst 18810 18808 51 18812 18814
addS 51 0
law 18816
subst 18807 18809 231 18815 18817
refl 18803
law 18819
subst 18806 18803 231 18818 18820
= 18742 193
refl 18742
law 18823
subst 18822 3935 51 3936 18824
subst 18805 231 18803 18821 18825
subst 18804 18742 18803 18826 18824
+ 18803 0
add0 18803
law 18829
= 18799 16421
refl 18799
law 18832
subst 18831 231 18803 18821 18833
subst 18802 18828 18803 18830 18834
subst 18802 18803 18742 18827 18835
mp 18800 18801 18836
intro 18837
mp 18746 2131 18838
* 0 18742
+ 18840 51
= 51 18841
spec 18750 0 2131
= 1 18841
= 18841 1
+ 0 51
spec 3 51 2131
= 18841 16416
= 18840 1
* 0 18803
spec 49 18803 2131
= 18840 48
refl 18840
law 18853
subst 18852 18742 18803 18826 18854
subst 18849 18850 0 18851 18855
refl 18841
law 18857
subst 18848 18840 0 18856 18858
subst 18845 18846 51 18847 18859
subst 18844 18841 51 18860 18858
mp 18842 18843 18861
intro 18862
mp 18752 18839 18863
intro 18864
mp 18755 2131 18865
mp 18791 2131 11859
mp 18755 18867 18865
intro 18868
mp 18794 18866 18869
intro 18870
mp 18797 18798 18871
intro 18872
mp 18740 18741 18873
intro 18874
gen 18875
mp 303 18699 18876
intro 18877
imp 117 89
= 221 220
= 220 4725
= 17 112
imp 18881 18882
imp 16358 18883
= 4725 221
imp 18885 1595
imp 1314 18886
all 18887
spec 226 5 2131
spec 18888 17 18889
spec 18884 1 18890
imp 18312 436
spec 206 17 2131
spec 18892 5 18893
mp 18879 18894 2131
mp 447 18891 18895
* 112 6
= 1 18897
refl 220
law 18899
subst 18898 220 221 2131 18900
mp 18880 18896 18901
subst 1607 5 17 18902 4245
mp 37 2131 18903
intro 18904
= 4725 220
imp 18906 9357
imp 132 18907
= 4722 221
imp 18909 6576
imp 6858 18910
all 18911
spec 226 17 2131
spec 18912 5 18913
spec 18908 1 18914
mp 117 18915 2131
mp 222 18916 2131
mp 37 2131 18917
intro 18918
mp 18879 18905 18919
intro 18920
dne 18921
intro 18922
gen 18923
gen 18924
gen 18925
mp 230 18878 18926
intro 18927
= 17607 0
= 127 128
= 1 14050
refl 8649
law 18932
subst 18931 8649 112 14834 18933
subst 18930 0 1 4717 18934
subst 6628 113 17 2131 18935
intro 18936
= 18180 0
= 14515 0
imp 18939 191
spec 218 64 2131
spec 18940 1 18941
+ 4744 5
= 18943 1
= 1 18321
mulS 1 5
law 18946
refl 17607
law 18948
subst 18945 17607 18180 18947 18949
subst 18944 17607 0 2131 18950
mp 18938 18942 18951
mp 191 18937 18952
intro 18953
+ 18897 17607
+ 18897 0
= 18955 18956
+ 1 18321
= 18958 16421
= 18321 0
imp 18959 18960
+ 1 18326
= 18962 13
= 18326 5
imp 18963 18964
all 18965
spec 46 17607 2131
spec 18966 0 18967
spec 18961 18897 18968
* 127 168
+ 18970 18321
= 18971 1
* 113 6
* 5829 168
= 18974 1
* 17 6
* 112 168
= 18977 1
+ 18970 0
= 1 18979
add0 18897
law 18981
refl 18956
law 18983
subst 18980 18956 18897 18982 18984
= 1 18970
refl 18897
law 18987
subst 18986 18897 18976 2131 18988
subst 18978 18897 18956 18985 18989
* 1 168
= 18974 18991
refl 18973
law 18993
subst 18992 113 17 2131 18994
subst 18975 18976 18956 18990 18995
+ 6250 112
+ 64 18997
+ 1 18998
= 1 18974
* 1842 14036
* 5513 8863
= 19002 1
+ 1 64
+ 19004 18997
+ 16657 1
+ 5 14515
= 19006 19007
spec 22 64 13822
spec 19008 18997 19009
* 1 14036
* 112 14036
+ 19011 19012
* 5 8863
* 127 8863
+ 19014 19015
= 19016 1
+ 19004 19012
+ 16657 19015
= 19019 19006
= 19015 1
+ 112 6250
spec 14266 6250 14267
+ 3951 148
* 127 51
+ 19025 146
= 19026 1
+ 112 148
+ 127 146
= 19029 128
refl 19028
law 19031
subst 19030 148 6250 8092 19032
= 19026 16942
spec 53 112 2131
refl 19024
law 19036
subst 19034 3951 112 19035 19037
subst 19027 19028 19022 19033 19038
* 127 304
+ 19025 1413
= 19040 19041
spec 16727 51 16728
spec 19042 5 19043
subst 19021 19024 19022 19039 19044
subst 19021 19022 18997 19023 19045
refl 19018
law 19047
subst 19020 19012 18997 19046 19048
+ 1 19015
= 19016 19050
= 19014 1
+ 52 64
+ 2005 4744
+ 1 4744
= 19054 19055
refl 19053
law 19057
subst 19056 52 1 13933 19058
spec 13940 5 13941
subst 19052 19053 19004 19059 19060
refl 19013
law 19062
subst 19051 19011 19004 19061 19063
subst 19017 19018 19005 19049 19064
* 5513 1
+ 59 1413
= 19066 19067
spec 79 112 13951
spec 19068 14036 19069
subst 19003 19013 19005 19065 19070
subst 19003 19005 18999 19010 19071
* 1842 6
* 5513 168
= 19074 19066
refl 19073
law 19076
subst 19075 6 14036 16405 19077
spec 14266 1 14267
subst 18992 113 1842 19079 18994
subst 18975 19073 19001 19078 19080
subst 18975 19001 18999 19072 19081
subst 19000 18973 18999 19082 18994
+ 18997 19004
+ 3650 127
+ 19085 16657
= 19086 1
+ 64 112
+ 1 19088
+ 6250 19089
+ 4744 127
+ 5 19091
+ 3650 19092
= 19093 1
+ 6250 19088
+ 1 19095
+ 3650 19091
+ 5 19097
= 19098 8
+ 3650 14515
+ 4744 15824
= 19100 19101
spec 16834 64 16835
spec 19102 112 19103
refl 19096
law 19105
subst 19099 19095 18998 19104 19106
spec 16834 1 16835
spec 15826 19088 19108
subst 19094 19096 18999 19107 19109
+ 112 19004
+ 6250 19111
+ 127 16657
+ 3650 19113
= 19114 15824
= 19113 1
+ 112 64
+ 1 19117
+ 127 4744
+ 5 19119
= 19120 8
spec 14266 64 14267
refl 19118
law 19123
subst 19121 19117 19088 19122 19124
spec 8927 64 14286
subst 19116 19118 19089 19125 19126
refl 19112
law 19128
subst 19115 19111 19089 19127 19129
+ 19085 1
+ 3650 128
= 19131 19132
+ 869 5
+ 19134 1
= 19135 16830
all 19136
spec 23 6250 2131
spec 19137 112 19138
spec 19133 19004 19139
subst 19087 19112 19090 19130 19140
subst 19087 19090 18999 19110 19141
+ 18997 17607
+ 19085 18321
= 19144 19131
= 18321 1
= 18321 59
subst 19147 6 14036 16405 18949
subst 19146 19011 19004 19061 19148
refl 19143
law 19150
subst 19145 17607 19004 19149 19151
= 18971 18958
= 18970 1
= 18970 1413
subst 19155 6 14036 16405 18988
subst 19154 19012 18997 19046 19156
refl 18955
law 19158
subst 19153 18897 18997 19157 19159
subst 18972 19143 19084 19152 19160
subst 18972 19084 18999 19142 19161
subst 18972 18999 18973 19083 19162
subst 18972 18973 18956 18996 19163
mp 18957 18969 19164
mp 18929 18954 19165
mp 9357 2131 19166
intro 19167
gen 19168
mp 116 2131 19169
intro 19170
dne 19171
intro 19172
intro 19173
gen 19174
gen 19175
gen 19176
mp 227 18928 19177
intro 19178
+ 5 193
= 19180 0
= 193 0
imp 19181 19182
imp 217 19183
all 19184
= 16421 0
imp 19186 1453
ind 217
intro 3511
mp 19187 19188 19189
= 9 0
nz 8
law 19192
s 18
= 19194 1
+ 17 6
= 1 19196
addS 5 1
law 19198
refl 19180
law 19200
subst 19197 19180 9 19199 19201
subst 19195 19180 0 2131 19202
mp 19191 19193 19203
intro 19204
dne 19205
intro 19206
intro 19207
gen 19208
mp 19185 19190 19209
gen 19210
mp 219 19179 19211
intro 19212
spec 9681 1 9682
spec 15443 5 19214
spec 10761 1 10762
mp 108 19216 2131
mp 187 19217 2131
mp 186 19215 19218
mp 204 19219 2131
mp 11840 11841 19220
intro 19221
dne 19222
intro 19223
intro 19224
gen 19225
gen 19226
mp 215 19213 19227
intro 19228
mp 192 4490 2131
= 634 112
imp 19231 89
all 19232
imp 19233 89
spec 19232 1 2131
+ 633 5
= 19236 1
= 1 133
refl 135
law 19239
subst 19238 135 17 2131 19240
subst 2568 17 135 19241 2570
= 19236 128
+ 51 1842
+ 112 193
+ 127 6
= 1 19246
= 19246 1
+ 127 14036
= 19249 1
+ 51 5829
= 19251 304
refl 8923
law 19253
subst 19252 113 1842 19079 19254
+ 127 304
+ 51 128
= 19256 19257
spec 14278 51 14279
spec 19258 1 19259
subst 19250 8923 19244 19255 19260
= 19246 128
refl 19245
law 19263
subst 19262 193 304 16435 19264
subst 19248 8922 19244 19261 19265
subst 19247 19245 19244 19266 19264
+ 8865 1
+ 8920 5
= 19269 1
+ 8920 1
= 19271 19257
spec 15839 112 15840
spec 19272 1 19273
subst 19270 8923 19244 19255 19274
= 19236 13
refl 737
law 19277
subst 19276 371 8865 14844 19278
subst 19237 19268 19244 19275 19279
subst 19237 19244 19245 19267 19280
subst 19243 193 5 17161 19281
subst 19237 135 17 19242 19282
mp 15438 19235 19283
intro 19284
mp 19234 2131 19285
intro 19286
gen 19287
mp 196 19230 19288
intro 19289
dne 19290
mp 15441 2131 19291
intro 19292
= 112 113
subst 19294 0 1 4717 8655
subst 3734 25 5 2131 19295
mp 37 2131 19296
intro 19297
dne 19298
mp 15441 2131 19299
intro 19300
mp 192 19293 19301
intro 19302
dne 19303
mp 15441 2131 19304
intro 19305
gen 19306
mp 107 2131 19307
intro 19308
dne 19309
intro 19310
intro 19311
gen 19312
gen 19313
mp 211 19229 19314
intro 19315
imp 186 89
= 8 168
imp 19318 89
all 19319
imp 19320 89
imp 19317 19321
all 19322
imp 206 19323
all 19324
imp 97 89
imp 19326 18255
all 19327
ind 206
mp 97 2131 15449
intro 19330
dne 19331
intro 19332
gen 19333
mp 19328 19329 19334
= 25 371
imp 19336 89
all 19337
imp 19338 89
spec 175 1 2131
spec 174 17 19340
spec 18892 1 2131
= 634 6
imp 19343 89
all 19344
imp 19345 89
imp 707 19346
spec 175 17 2131
spec 19347 1 19348
mp 121 19349 2131
subst 9678 193 5 17161 19350
mp 15441 2131 19351
intro 19352
mp 360 19342 19353
mp 352 19341 19354
subst 18308 193 5 17161 19355
mp 19339 2131 19356
intro 19357
gen 19358
mp 196 19230 19359
intro 19360
dne 19361
mp 19321 2131 19362
intro 19363
spec 97 6 2131
subst 18239 0 1 4717 19365
mp 19321 2131 19366
intro 19367
mp 192 19364 19368
intro 19369
dne 19370
intro 19371
gen 19372
intro 19373
gen 19374
mp 19325 19335 19375
mp 207 19316 19376
intro 19377
imp 19182 89
= 6 193
imp 19380 89
all 19381
imp 19382 89
imp 19379 19383
imp 198 19384
all 19385
= 0 193
imp 19387 89
all 19388
imp 19389 89
imp 1466 19390
ind 198
dne 7136
intro 19393
mp 19391 19392 19394
= 193 193
spec 19381 1 2131
refl 193
law 19398
mp 19396 19397 19399
intro 19400
intro 19401
intro 19402
gen 19403
mp 19386 19395 19404
mp 199 19378 19405
intro 19406
mp 186 19215 2131
spec 110 1 2131
spec 109 5 19409
subst 1607 5 1 2131 4245
mp 1913 19410 19411
mp 204 19408 19412
mp 11840 11841 19413
intro 19414
intro 19415
gen 19416
gen 19417
mp 190 19407 19418
intro 19419
nz 1
law 19421
= 19180 16391
+ 1 6
= 19424 16421
= 6 0
imp 19425 19426
+ 1 168
= 19428 13
= 168 5
imp 19429 19430
all 19431
spec 46 193 2131
spec 19432 0 19433
spec 19427 5 19434
= 19196 1
= 1 8648
refl 16391
law 19438
subst 19437 16391 5 16395 19439
subst 16371 5 16391 19440 2131
+ 17 14036
= 19442 1
+ 17 304
= 19444 16380
spec 14120 51 14121
spec 19445 1 19446
subst 19443 15298 16368 16378 19447
= 19196 25
subst 19449 193 304 16435 19201
subst 19436 15297 16368 19448 19450
subst 19436 16368 7 16410 19451
subst 19436 7 16391 19441 19452
mp 19423 19435 19453
mp 19182 19422 19454
mp 89 2131 19455
intro 19456
gen 19457
mp 179 2131 19458
intro 19459
dne 19460
intro 19461
gen 19462
mp 182 19420 19463
intro 19464
spec 18585 1 2131
+ 371 5
= 19467 193
= 1 135
refl 25
law 19470
subst 19469 25 5 2131 19471
subst 1607 5 25 19472 4245
= 19467 1
+ 51 42
s 25
s 135
= 1 19477
= 19477 1
+ 42 51
+ 5 112
+ 19481 51
= 19482 1
+ 1 8863
spec 15299 17 15301
+ 1 8891
+ 5 8895
= 19487 8
refl 19486
law 19489
subst 19488 8891 8863 8894 19490
+ 19481 1
= 19492 14118
spec 22 17 13822
spec 19493 51 19494
subst 19483 19486 19484 19491 19495
subst 19483 19484 19475 19485 19496
s 42
= 1 19482
+ 42 0
s 19500
+ 19481 0
s 19502
= 19503 193
add0 42
law 19505
refl 19501
law 19507
subst 19504 19500 42 19506 19508
addS 42 0
law 19510
subst 19483 19501 19498 19509 19511
refl 19480
law 19513
subst 19499 19480 19498 19512 19514
= 19477 193
spec 8892 1 8893
refl 19476
law 19518
subst 19516 25 42 19517 19519
subst 19479 19498 19480 19515 19520
subst 19479 19480 19475 19497 19521
subst 19478 19476 19475 19522 19519
+ 8865 5
= 19524 1
+ 51 135
= 19526 304
refl 16380
law 19528
subst 19527 25 42 19517 19529
= 19268 8923
spec 15839 17 15840
spec 19531 1 19532
subst 19525 16380 19475 19530 19533
= 19467 13
refl 169
law 19536
subst 19535 168 8863 8910 19537
subst 19474 16379 19475 19534 19538
subst 19474 19475 19476 19523 19539
subst 19468 25 5 19473 19540
mp 170 19466 19541
intro 19542
mp 18587 2131 19543
intro 19544
gen 19545
mp 107 2131 19546
intro 19547
dne 19548
intro 19549
gen 19550
gen 19551
mp 176 19465 19552
intro 19553
spec 130 1 2131
+ 113 5
= 19556 18
= 8944 113
= 5829 112
imp 19558 19559
= 11316 8
= 11315 5
imp 19561 19562
all 19563
spec 40 113 2131
spec 19564 17 19565
spec 19560 5 19566
+ 5829 17
= 19568 1
+ 1 19481
+ 133 5
= 1 19571
= 19571 1
+ 8858 5
= 19574 1
+ 5 1842
spec 32 112 14136
+ 17 5829
= 19578 25
refl 14118
law 19580
subst 19579 113 1842 19079 19581
+ 8858 1
+ 17 128
= 19583 19584
spec 13780 112 13781
spec 19585 1 19586
subst 19575 14118 19576 19582 19587
subst 19575 19576 19570 19577 19588
= 19571 13
spec 14266 5 14267
refl 159
law 19592
subst 19590 135 19481 19591 19593
subst 19573 19492 19570 19589 19594
subst 19572 159 19570 19595 19593
+ 1842 5
+ 5513 17
= 19598 1
+ 1 135
+ 5 133
= 19601 8
refl 19600
law 19603
subst 19602 135 19481 19591 19604
+ 5513 1
= 19606 8926
spec 22 112 13822
spec 19607 5 19608
subst 19599 19600 19570 19605 19609
= 19568 42
refl 19556
law 19612
subst 19611 113 1842 19079 19613
subst 19569 19597 19570 19610 19614
subst 19569 19570 159 19596 19615
subst 19569 159 18 2131 19616
mp 19557 19567 19617
mp 114 19555 19618
intro 19619
mp 132 2131 19620
intro 19621
gen 19622
mp 162 2131 19623
intro 19624
dne 19625
intro 19626
gen 19627
gen 19628
gen 19629
mp 167 19554 19630
intro 19631
+ 1123 1
= 19633 146
imp 19634 89
all 19635
imp 19636 89
+ 8718 1
= 19638 1123
imp 19639 89
all 19640
imp 19641 89
+ 6250 1413
+ 1123 19643
= 19644 146
spec 19640 19643 2131
+ 3650 64
+ 8718 19647
= 19648 1043
= 1 13668
refl 547
law 19651
subst 19650 547 127 2131 19652
subst 3652 127 547 19653 3654
* 13668 5
+ 3650 19655
+ 8718 19656
* 13668 1
= 19657 19658
= 1 5829
refl 113
law 19661
subst 19660 113 17 2131 19662
subst 2568 17 113 19663 2570
= 19657 1
+ 6250 869
+ 3708 19666
+ 64 19667
* 547 113
* 13668 5829
= 1 19670
= 19670 1
* 2700 1842
+ 17 584
* 19674 5513
= 19675 1
+ 64 6250
+ 3708 869
+ 19677 19678
+ 4744 3650
+ 922 1770
+ 19680 19681
= 19682 1
+ 6250 19678
+ 64 19684
+ 3650 19681
+ 4744 19686
= 19687 14515
+ 3650 13750
+ 922 15824
= 19689 19690
spec 16834 3708 16835
spec 19691 869 19692
refl 19685
law 19694
subst 19688 19684 19667 19693 19695
+ 19680 1
= 19697 19101
spec 14625 6250 14626
spec 19698 19678 19699
subst 19683 19685 19668 19696 19700
* 5 1842
* 267 1842
+ 19702 19703
* 17 5513
* 584 5513
+ 19705 19706
= 19707 1
+ 19677 19703
+ 19680 19706
= 19710 19697
= 19706 1
+ 1268 1123
+ 10089 8718
= 19714 1
+ 3708 1123
+ 922 8718
= 19717 13750
spec 14347 112 14348
refl 19716
law 19720
subst 19718 1123 869 19719 19721
+ 1 8718
= 19714 19723
refl 19713
law 19725
subst 19724 1268 3708 14349 19726
subst 19715 19716 19678 19722 19727
* 584 8
+ 10089 1539
= 19729 19730
* 591 8
* 591 5
+ 19733 1783
= 19732 19734
all 19735
spec 74 267 2131
spec 19736 1 19737
spec 19731 112 19738
subst 19712 19713 19678 19728 19739
refl 19709
law 19741
subst 19711 19703 19678 19740 19742
+ 1 19706
= 19707 19744
= 19705 1
+ 59 6250
+ 69 3650
= 19748 16679
refl 19747
law 19750
subst 19749 59 64 6265 19751
spec 13889 1 13890
spec 72 112 19753
subst 19746 19747 19677 19752 19754
refl 19704
law 19756
subst 19745 19702 19677 19755 19757
subst 19708 19709 19679 19743 19758
* 19674 1
+ 70 1539
= 19760 19761
* 135 1
+ 326 59
= 19763 19764
all 19765
spec 80 5 2131
spec 19766 267 19767
spec 19762 1842 19768
subst 19676 19704 19679 19759 19769
subst 19676 19679 19668 19701 19770
* 2700 113
* 19674 5829
= 19773 19760
refl 19772
law 19775
subst 19774 113 1842 19079 19776
* 1 5829
= 19670 19778
spec 13981 5 13982
refl 19669
law 19781
subst 19779 547 2700 19780 19782
subst 19672 19772 19673 19777 19783
subst 19672 19673 19668 19771 19784
subst 19671 19669 19668 19785 19782
+ 3708 6250
+ 64 19787
+ 869 19788
+ 922 3650
+ 4744 19790
+ 1770 19791
= 19792 1
+ 869 19787
+ 64 19794
+ 1770 19790
+ 4744 19796
= 19797 14515
= 19796 1
+ 869 6250
+ 3708 19800
+ 1770 3650
+ 922 19802
= 19803 13750
+ 1770 1
+ 1 1770
= 19805 19806
spec 15 869 2131
spec 19807 6250 19808
refl 19801
law 19810
subst 19804 19800 19666 19809 19811
+ 1770 13750
+ 922 19805
= 19813 19814
+ 2587 8
+ 2587 1
+ 5 19817
= 19816 19818
all 19819
spec 34 869 2131
spec 19820 3708 19821
spec 19815 6250 19822
subst 19799 19801 19667 19812 19823
refl 19795
law 19825
subst 19798 19794 19667 19824 19826
+ 1770 14515
+ 4744 19805
= 19828 19829
spec 19820 64 19821
spec 19830 19787 19831
subst 19793 19795 19668 19827 19832
* 547 1
+ 6250 19834
+ 869 19835
+ 1770 19656
= 19837 19805
= 19656 1
+ 64 3708
+ 6250 19840
+ 4744 922
+ 3650 19842
= 19843 1
+ 6250 3708
+ 64 19845
+ 3650 922
+ 4744 19847
= 19848 14515
spec 16680 3708 16681
refl 19846
law 19851
subst 19849 19845 19787 19850 19852
spec 19102 3708 19103
subst 19844 19846 19788 19853 19854
= 19656 15824
= 19655 1
* 2700 1
* 19674 5
= 19859 1
+ 59 1268
+ 69 10089
= 19862 1
+ 64 1268
+ 4744 10089
= 19865 14515
refl 19864
law 19867
subst 19866 1268 3708 14349 19868
= 19862 14353
refl 19861
law 19871
subst 19870 59 64 6265 19872
subst 19863 19864 19840 19869 19873
spec 19762 1 19768
subst 19860 19861 19840 19874 19875
= 19655 64
refl 19834
law 19878
subst 19877 547 2700 19780 19879
subst 19857 19858 19840 19876 19880
refl 19835
law 19882
subst 19856 19834 19840 19881 19883
subst 19839 19841 19788 19855 19884
refl 19836
law 19886
subst 19838 19835 19788 19885 19887
+ 1 19656
= 19657 19889
+ 1123 19835
refl 19891
law 19892
subst 19890 1123 869 19719 19893
subst 19665 19836 19789 19888 19894
subst 19665 19789 19668 19833 19895
subst 19665 19668 19669 19786 19896
subst 19659 113 17 19664 19897
subst 19649 547 127 19654 19898
mp 19645 19646 19899
intro 19900
mp 19642 2131 19901
intro 19902
gen 19903
mp 116 2131 19904
intro 19905
dne 19906
mp 19637 2131 19907
intro 19908
gen 19909
mp 131 2131 19910
intro 19911
dne 19912
intro 19913
intro 19914
gen 19915
gen 19916
gen 19917
gen 19918
mp 158 19632 19919
intro 19920
+ 8855 1
= 19922 133
imp 19923 89
all 19924
imp 19925 89
+ 1126 1
= 19927 8855
imp 19928 89
all 19929
imp 19930 89
+ 8855 8
= 19932 133
spec 19929 8 2131
+ 1126 18
= 19935 1842
+ 13668 1
= 19935 19937
= 19935 1
+ 5 8917
+ 1 19940
+ 547 113
+ 13668 5829
= 1 19943
= 19943 1
+ 2700 1842
+ 19674 5513
= 19947 1
+ 1 8917
+ 5 19949
spec 32 8917 14136
+ 267 1842
+ 5 19952
+ 584 5513
+ 17 19954
= 19955 25
= 19954 1
+ 1 8855
+ 5 1126
= 19959 8
spec 13981 112 13982
refl 19958
law 19962
subst 19960 8855 8917 19961 19963
+ 591 8
+ 5 1731
= 19965 19966
all 19967
spec 34 267 2131
spec 19968 1 19969
spec 8883 112 19970
subst 19957 19958 19949 19964 19971
refl 19953
law 19973
subst 19956 19952 19949 19972 19974
+ 19674 1
+ 17 1488
= 19976 19977
spec 13780 267 13781
spec 19978 1842 19979
subst 19948 19953 19950 19975 19980
subst 19948 19950 19941 19951 19981
+ 2700 113
+ 19674 5829
= 19984 19976
refl 19983
law 19986
subst 19985 113 1842 19079 19987
+ 1 5829
= 19943 19989
refl 19942
law 19991
subst 19990 547 2700 19780 19992
subst 19945 19983 19946 19988 19993
subst 19945 19946 19941 19982 19994
subst 19944 19942 19941 19995 19992
+ 8917 13
+ 127 584
+ 19998 13831
= 19999 1
+ 1 2700
+ 112 20001
+ 5 19674
+ 127 20003
= 20004 1
+ 112 2700
+ 1 20006
+ 127 19674
+ 5 20008
= 20009 8
+ 127 25
= 20011 19584
spec 14278 5 14279
spec 20012 267 20013
refl 20007
law 20015
subst 20010 20006 19940 20014 20016
spec 8927 2700 14286
subst 20005 20007 19941 20017 20018
+ 267 13
+ 112 20020
+ 584 13831
+ 127 20022
= 20023 128
= 20022 1
+ 1 547
+ 5 13668
= 20027 8
refl 20026
law 20029
subst 20028 547 2700 19780 20030
spec 8883 5 19970
subst 20025 20026 20001 20031 20032
refl 20021
law 20034
subst 20024 20020 20001 20033 20035
+ 19998 1
+ 127 1488
= 20037 20038
+ 547 1
= 20040 14275
all 20041
spec 23 112 2131
spec 20042 267 20043
spec 20039 13 20044
subst 20000 20021 20002 20036 20045
subst 20000 20002 19941 20019 20046
+ 8917 8
+ 19998 18
= 20049 20037
refl 20048
law 20051
subst 20050 8 13 14078 20052
+ 1 18
= 19935 20054
refl 19932
law 20056
subst 20055 8855 8917 19961 20057
subst 19939 20048 19997 20053 20058
subst 19939 19997 19941 20047 20059
subst 19939 19941 19942 19996 20060
subst 19938 113 17 19664 20061
subst 19936 547 127 19654 20062
mp 19933 19934 20063
intro 20064
mp 19931 2131 20065
intro 20066
gen 20067
mp 116 2131 20068
intro 20069
dne 20070
mp 19926 2131 20071
intro 20072
gen 20073
mp 131 2131 20074
intro 20075
dne 20076
intro 20077
intro 20078
gen 20079
gen 20080
gen 20081
gen 20082
mp 145 19921 20083
intro 20084
= 8925 17
spec 6653 8 2131
+ 267 18
= 20088 1
= 20088 13
= 1 11315
subst 20091 5829 112 2131 11437
refl 112
law 20093
subst 4013 112 5829 20092 20094
+ 1 5513
+ 11315 5
= 1 20097
= 20097 1
+ 5535 5
= 20100 1
+ 5 2641
spec 32 127 14136
+ 17 547
= 20104 25
spec 8872 1 8873
refl 8926
law 20107
subst 20105 128 2641 20106 20108
+ 5535 1
+ 17 1329
= 20110 20111
spec 13780 127 13781
spec 20112 1 20113
subst 20101 8926 20102 20109 20114
subst 20101 20102 20096 20103 20115
= 20097 13
spec 8872 5 8873
refl 8944
law 20119
subst 20117 5829 5513 20118 20120
subst 20099 19606 20096 20116 20121
subst 20098 8944 20096 20122 20120
+ 127 13
+ 267 13831
= 20125 1
+ 5 11315
= 20127 8
refl 19989
law 20129
subst 20128 5829 5513 20118 20130
spec 8884 1 8885
spec 14277 5 20132
subst 20126 19989 20096 20131 20133
= 20088 1329
refl 8925
law 20136
subst 20135 8 13 14078 20137
subst 20089 20124 20096 20134 20138
subst 20089 20096 8944 20123 20139
subst 20090 5829 112 20095 20140
subst 20089 113 17 19664 20141
mp 20086 20087 20142
intro 20143
mp 6655 2131 20144
intro 20145
gen 20146
mp 116 2131 20147
intro 20148
dne 20149
mp 1314 2131 20150
intro 20151
gen 20152
mp 116 2131 20153
intro 20154
dne 20155
intro 20156
intro 20157
gen 20158
gen 20159
gen 20160
mp 126 20085 20161
intro 20162
= 16391 1
spec 106 0 2131
= 8648 1
subst 20166 5 1 2131 16395
mp 20164 20165 20167
intro 20168
intro 20169
gen 20170
gen 20171
mp 111 20163 20172
intro 20173
= 16416 193
spec 100 51 2131
= 1 6
subst 20177 193 304 16435 19399
subst 16420 304 193 20178 16418
mp 20175 20176 20179
intro 20180
gen 20181
mp 103 20174 20182
intro 20183
spec 95 1 2131
spec 3 1 2131
mp 3 20185 20186
intro 20187
gen 20188
mp 98 20184 20189
intro 20190
= 16421 1
spec 90 0 2131
mp 20192 20193 16425
intro 20194
gen 20195
mp 93 20191 20196
intro 20197
* 69 193
* 17 221
= 20199 20200
imp 84 20201
all 20202
* 59 0
* 1 0
* 5 20205
= 20204 20206
ind 84
* 69 0
= 20209 1
* 5 0
* 17 0
= 20212 70
= 1 20211
mul0 1
law 20215
refl 20205
law 20217
subst 20214 20205 0 20216 20218
refl 20211
law 20220
subst 20213 0 20205 20219 20221
= 1 20212
mul0 5
law 20224
subst 20223 20211 0 20225 20221
subst 2543 20211 20206 20222 20226
mul0 59
law 20228
subst 20210 0 20206 20227 20229
mp 20207 20208 20230
* 421 6
= 20232 1
+ 82 69
* 421 5
+ 20235 421
= 20236 1
+ 83 69
+ 17083 421
= 20239 1
+ 59 5
* 17 20241
+ 69 17
* 112 20243
= 20244 326
= 1 18976
mulS 5 1
law 20247
refl 221
law 20249
subst 20246 221 20241 20248 20250
refl 20242
law 20252
subst 20245 20241 221 20251 20253
= 1 20244
+ 69 1
* 112 20256
+ 17083 326
= 20257 20258
spec 14690 59 14691
spec 20259 5 20260
subst 20255 20242 20238 20261 20253
subst 20240 20242 20200 20254 20262
= 20236 16174
refl 20234
law 20265
subst 20264 82 83 2131 20266
subst 20237 20238 20200 20263 20267
mulS 69 1
law 20269
subst 20233 20234 20200 20268 20270
intro 20271
gen 20272
mp 20203 20231 20273
gen 20274
gen 20275
mp 87 20198 20276
intro 20277
+ 112 17
* 20279 5
= 20280 1
* 1 18
* 5 20279
= 20283 1
+ 1364 64
+ 6250 4744
= 20286 1
+ 70 64
+ 148 4744
+ 148 1
= 20289 20290
spec 66 1 2131
spec 65 5 20292
refl 20288
law 20294
subst 20291 64 59 20293 20295
= 20286 19055
spec 65 17 20292
refl 20285
law 20299
subst 20297 1364 70 20298 20300
subst 20287 20288 77 20296 20301
* 5 113
+ 6250 59
= 20303 20304
spec 73 17 13925
spec 20305 5 20306
subst 20284 20285 77 20302 20307
* 20279 1
* 1 20279
= 20309 20310
spec 66 18 2131
spec 20311 1 20312
subst 20281 20282 77 20308 20313
gen 20314
gen 20315
gen 20316
mp 81 20278 20317
intro 20318
* 17 19180
+ 69 220
= 20320 20321
imp 72 20322
all 20323
* 5 16421
+ 59 20211
= 20325 20326
ind 72
* 17 16391
= 20329 1
= 69 1
+ 59 0
+ 69 0
= 20333 20256
refl 20332
law 20335
subst 20334 0 20211 20226 20336
= 1 20333
add0 59
law 20339
subst 20338 20332 59 20340 20336
subst 20331 20332 20326 20337 20341
= 20329 70
refl 20325
law 20344
subst 20343 16421 1 16425 20345
subst 20330 59 20326 20342 20346
mp 20327 20328 20347
* 112 19196
= 20349 1
* 17 9
* 112 19194
= 20352 1
+ 68 17
* 112 18
+ 20355 112
= 20356 1
+ 71 17
+ 421 148
+ 20359 112
= 20360 1
+ 70 17
+ 69 20362
+ 148 112
+ 421 20364
+ 421 1
= 20365 20366
mulS 17 1
law 20368
subst 18898 220 20362 20369 18900
refl 20363
law 20371
subst 20367 20362 220 20370 20372
+ 20359 1
+ 421 20290
= 20374 20375
+ 6107 5
+ 20377 1
+ 6107 8
= 20378 20379
all 20380
spec 23 69 2131
spec 20381 70 20382
spec 20376 17 20383
subst 20361 20363 20321 20373 20384
= 20356 1842
refl 20354
law 20387
subst 20386 68 71 2131 20388
subst 20357 20358 20321 20385 20389
mulS 17 8
law 20391
subst 20353 20354 20321 20390 20392
= 20349 326
refl 20320
law 20395
subst 20394 19180 9 19199 20396
subst 20350 20351 20321 20393 20397
intro 20398
gen 20399
mp 20324 20348 20400
gen 20401
gen 20402
mp 75 20319 20403
intro 20404
= 221 17942
imp 65 20406
all 20407
= 20205 48
ind 65
= 20211 1
* 0 5
= 1 20412
spec 49 1 2131
refl 48
law 20415
subst 20413 48 0 20414 20416
subst 20411 0 48 20417 20216
mp 20409 20410 20418
= 18976 1
= 20243 1
+ 64 5
* 6 17
= 1 20423
spec 62 1 2131
spec 61 5 20425
refl 17942
law 20427
subst 20424 17942 20422 20426 20428
= 20243 42
refl 20241
law 20431
subst 20430 59 64 2131 20432
subst 20421 20422 17942 20429 20433
subst 20420 20241 17942 20434 20248
intro 20435
gen 20436
mp 20408 20419 20437
gen 20438
mp 67 20405 20439
intro 20440
* 6 193
+ 221 193
= 20442 20443
imp 61 20444
all 20445
+ 20205 0
= 18065 20447
ind 61
= 18069 1
+ 20211 0
= 1 20451
add0 20205
law 20453
refl 20447
law 20455
subst 20452 20447 20205 20454 20456
subst 2543 20205 20447 20457 20219
subst 20450 0 20447 20458 18073
mp 20448 20449 20459
* 168 6
= 20461 1
+ 16644 168
= 20463 1
+ 60 6
+ 69 5
+ 20466 168
= 20467 1
+ 60 5
s 20469
+ 20466 17
s 20471
= 20472 1
+ 20241 1
s 20474
+ 20243 5
s 20476
= 20477 1
+ 20241 193
+ 20243 6
= 20480 19424
refl 20479
law 20482
subst 20481 20241 221 20251 20483
= 1 20480
addS 20241 1
law 20486
subst 20485 20479 20475 20487 20483
subst 20478 20479 20443 20484 20488
= 20472 193
+ 20466 1
+ 20256 5
= 20491 20492
+ 517 1
+ 20366 5
= 20494 20495
all 20496
spec 29 59 2131
spec 20497 1 20498
spec 20493 5 20499
refl 20470
law 20501
subst 20490 20469 20474 20500 20502
subst 20473 20475 20443 20489 20503
addS 60 5
law 20505
subst 20468 20470 20443 20504 20506
= 20463 19428
subst 20508 58 60 2131 18193
subst 20464 20465 20443 20507 20509
mulS 6 1
law 20511
subst 20462 18191 20443 20510 20512
intro 20513
gen 20514
mp 20446 20460 20515
gen 20516
mp 63 20441 20517
intro 20518
* 51 193
= 20520 193
imp 56 20521
all 20522
* 51 0
= 20524 0
ind 56
mul0 51
law 20527
mp 20525 20526 20528
* 51 6
= 20530 1
+ 55 51
+ 233 51
= 20533 1
+ 55 0
s 20535
+ 233 0
s 20537
= 20538 1
s 55
= 234 193
refl 20540
law 20542
subst 20541 55 1 2131 20543
= 20538 193
add0 55
law 20546
refl 20536
law 20548
subst 20545 20535 55 20547 20549
subst 20539 20540 193 20544 20550
addS 55 0
law 20552
subst 20534 20536 193 20551 20553
mulS 51 1
law 20555
subst 20531 20532 193 20554 20556
intro 20557
gen 20558
mp 20523 20529 20559
mp 57 20519 20560
intro 20561
= 2005 1
+ 20205 1
+ 20211 5
= 20565 1
= 20565 13
refl 20564
law 20568
subst 20567 20205 0 20216 20569
subst 20566 2 1 20186 20570
mulS 1 0
law 20572
subst 20563 20564 1 20571 20573
gen 20574
mp 54 20562 20575
intro 20576
* 0 193
= 20578 0
imp 49 20579
all 20580
* 0 0
= 20582 0
ind 49
mul0 0
law 20585
mp 20583 20584 20586
* 0 6
= 20588 1
+ 48 0
+ 20412 0
= 20591 1
add0 48
law 20593
subst 20592 48 0 2131 20594
mulS 0 1
law 20596
subst 20589 20590 0 20595 20597
intro 20598
gen 20599
mp 20581 20587 20600
mp 50 20577 20601
intro 20602
= 113 25
imp 20604 9357
= 128 8
imp 20606 6576
all 20607
spec 40 17 2131
spec 20608 5 20609
spec 20605 1 20610
= 135 1
= 19481 1
spec 14 5 16417
subst 20613 13 8 20614 2131
subst 20612 42 8 20615 19517
mp 36 20611 20616
intro 20617
gen 20618
gen 20619
gen 20620
mp 47 20603 20621
intro 20622
+ 17 193
= 20624 19180
imp 20625 37
imp 38 20626
all 20627
= 16391 16421
imp 20629 104
ind 38
subst 20166 16421 1 16425 2131
subst 1862 16391 1 20632 19440
intro 20633
mp 20630 20631 20634
= 19476 9
inj 25 8
law 20637
+ 112 6
= 20639 1
subst 20640 19180 9 19199 2131
= 1 20639
addS 17 1
law 20643
refl 20624
law 20645
subst 20642 20624 19476 20644 20646
subst 19479 20624 9 20641 20647
mp 20636 20638 20648
mp 36 2131 20649
intro 20650
intro 20651
gen 20652
mp 20628 20635 20653
gen 20654
gen 20655
mp 41 20623 20656
intro 20657
+ 112 18
= 20659 1
+ 20279 5
= 20661 1
+ 13831 1
+ 17 112
+ 20664 1
= 20665 14542
spec 13780 17 13781
spec 20666 1 20667
= 20661 13
spec 8892 5 8893
refl 19
law 20671
subst 20669 18 13831 20670 20672
subst 20662 20663 31 20668 20673
= 1 20661
+ 20279 1
= 20676 14541
spec 8946 5 8947
spec 20677 1 20678
subst 20675 19 20 20679 20672
subst 20660 19 31 20674 20680
gen 20681
gen 20682
gen 20683
mp 35 20658 20684
intro 20685
+ 17 13
+ 135 17
= 1 20688
spec 8946 1 8947
spec 13779 5 20690
refl 26
law 20692
subst 20689 26 20687 20691 20693
= 20659 113
refl 20
law 20696
subst 20695 8 13 14078 20697
subst 20660 20687 26 20694 20698
subst 20662 20 26 20699 20679
gen 20700
gen 20701
gen 20702
mp 30 20686 20703
intro 20704
+ 18 193
+ 17 19180
= 20706 20707
imp 21 20708
all 20709
+ 8 0
+ 5 16421
= 20711 20712
ind 21
+ 18 0
= 20715 1
= 18 25
= 1 16391
refl 16421
law 20719
subst 20718 16421 1 16425 20720
refl 8
law 20722
subst 20717 1 16421 20721 20723
add0 8
law 20725
subst 20716 8 20712 20724 20726
mp 20713 20714 20727
+ 20279 6
= 20729 1
s 19
s 20661
= 20732 1
s 20
s 20659
= 20735 1
+ 17 9
+ 112 19194
= 20738 113
refl 20737
law 20740
subst 20739 9 19180 19202 20741
= 1 20738
addS 17 8
law 20744
subst 20743 20737 20734 20745 20741
subst 20736 20737 20707 20742 20746
= 20732 193
refl 20731
law 20749
subst 20748 19 20 2131 20750
subst 20733 20734 20707 20747 20751
addS 18 1
law 20753
subst 20730 20731 20707 20752 20754
intro 20755
gen 20756
mp 20710 20728 20757
gen 20758
gen 20759
mp 24 20705 20760
intro 20761
= 19180 16363
imp 14 20763
all 20764
= 16421 2
ind 14
+ 0 5
= 1 20768
refl 2
law 20770
subst 20769 2 1 20186 20771
subst 20164 1 2 20772 16425
mp 20766 20767 20773
s 13
= 1 16366
spec 11 1 2131
spec 10 5 20777
subst 20776 16363 20775 20778 16437
= 19194 193
refl 9
law 20781
subst 20780 8 13 2131 20782
subst 19195 20775 16363 20779 20783
subst 19436 9 16363 20784 19199
intro 20785
gen 20786
mp 20765 20774 20787
gen 20788
mp 16 20762 20789
intro 20790
+ 6 193
s 19180
= 20792 20793
imp 10 20794
all 20795
+ 193 0
= 20797 16422
ind 10
+ 6 0
= 20800 1
subst 19380 1 16421 20721 19399
add0 193
law 20803
subst 20801 193 16422 20802 20804
mp 20798 20799 20805
+ 168 6
= 20807 1
s 7
s 16369
= 20810 1
s 9
s 19194
= 20813 193
refl 20812
law 20815
subst 20814 9 19180 19202 20816
= 20810 193
refl 20809
law 20819
subst 20818 7 9 2131 20820
subst 20811 20812 20793 20817 20821
addS 6 1
law 20823
subst 20808 20809 20793 20822 20824
intro 20825
gen 20826
mp 20796 20806 20827
gen 20828
mp 12 20791 20829
intro 20830
+ 0 193
= 20832 193
imp 3 20833
all 20834
+ 0 0
= 20836 0
ind 3
add0 0
law 20839
mp 20837 20838 20840
+ 0 6
= 20842 1
s 2
s 20768
= 20845 193
refl 20844
law 20847
subst 20846 2 1 2131 20848
addS 0 1
law 20850
subst 20843 20844 193 20849 20851
intro 20852
gen 20853
mp 20835 20841 20854
mp 4 20831 20855"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n3 * n1) = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n3 * n1)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n3 * n1) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n5 + n2)))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n3 * n1) = 0) → (n6 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n4) = (n3 * n1)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n3 * n1) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n1 = 0) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n3 * n1) = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n3 * n1)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n3 * n1) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n4 = (n5 + n2)))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n3 * n1) = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((n7 * n4) = (n3 * n1)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n3 * n1) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n4)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((n7 * n5) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n5)) → False))))))) → (n4 = n5))))))))))))) :=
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
