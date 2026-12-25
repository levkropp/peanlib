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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n7
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
* 42 13
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 11
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 42
* 71 13
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 48 87
all 88
all 89
s 57
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 57
= 5 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 41 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
+ 93 3
= 122 1
imp 123 7
all 124
imp 125 7
= 11 0
imp 126 127
= 5 0
imp 129 127
v n10
* 11 131
s 132
+ 133 3
= 134 73
imp 135 7
all 136
imp 137 7
+ 78 132
= 57 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 138 144
imp 145 7
imp 66 146
imp 48 147
all 148
all 149
s 13
+ 151 3
= 152 96
imp 153 7
all 154
imp 155 7
+ 101 13
= 5 157
imp 158 7
all 159
imp 160 7
imp 161 7
imp 156 162
imp 163 7
imp 164 7
imp 150 165
imp 166 7
imp 167 7
imp 41 168
imp 169 7
imp 170 7
all 171
imp 172 7
imp 173 7
all 174
imp 175 7
* 3 11
= 177 13
imp 178 7
imp 176 179
imp 180 7
imp 181 7
all 182
imp 183 7
= 4 93
imp 185 7
all 186
imp 187 7
imp 129 7
* 93 3
= 190 11
imp 191 7
all 192
imp 193 7
imp 194 7
imp 189 195
imp 188 196
imp 197 7
imp 184 198
imp 199 7
imp 200 7
imp 130 201
imp 202 7
imp 203 7
imp 128 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 20
imp 121 210
all 211
all 212
imp 26 213
all 214
all 215"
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
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
imp 1203 1072
imp 1705 89
imp 1706 89
imp 252 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1576 1408
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1224 1588
imp 1542 1721
imp 1722 89
imp 1720 1723
imp 1724 89
imp 1725 89
imp 1407 1726
imp 1727 89
imp 1728 89
imp 1561 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 1612
imp 1715 1735
all 1736
all 1737
imp 1470 1738
hyp
spec 1703 5 1740
spec 1739 1 1741
imp 970 89
imp 1743 1612
imp 493 1744
all 1745
intro 1740
imp 1746 89
imp 1677 1748
mp 1746 1740 1740
intro 1750
intro 1751
mp 1749 1740 1752
intro 1753
dne 1754
mp 1746 1747 1755
intro 1756
mp 1677 1740 1740
intro 1758
intro 1759
mp 1749 1740 1760
intro 1761
dne 1762
mp 1677 1757 1763
mp 1677 1742 1764
intro 1765
gen 1766
gen 1767
intro 1768
imp 1340 1405
= 64 132
imp 1771 89
imp 1576 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1377 1588
imp 1542 1778
imp 1779 89
imp 1777 1780
imp 1781 89
imp 1782 89
imp 1770 1783
imp 1784 89
imp 1785 89
imp 1561 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 1 117
imp 1791 1792
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 1796 89
imp 1797 89
imp 252 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 52 17
imp 1807 89
imp 1806 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1405 89
= 1418 51
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1814 1819
imp 1417 1820
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1795 1825
imp 1826 89
imp 1827 89
imp 1794 1828
imp 1829 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 1686
imp 1838 89
imp 1839 89
imp 1832 1840
imp 1841 89
imp 1842 89
imp 1831 1843
imp 1844 89
+ 596 1
= 1846 51
imp 1847 89
all 1848
imp 1849 89
imp 1850 1405
v n12
* 5 1852
s 1853
+ 1854 1
= 1855 278
imp 1856 89
all 1857
imp 1858 89
+ 283 1853
= 132 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 271 1867
imp 1001 1868
all 1869
all 1870
imp 1871 1036
imp 1872 89
imp 1873 89
imp 252 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 1578
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 237 596
imp 1888 89
all 1889
imp 1890 89
* 596 1
= 1892 5
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1543 1897
imp 1891 1898
imp 1899 89
imp 1887 1900
imp 1901 89
imp 1902 89
imp 1562 1903
imp 1904 89
imp 1905 89
imp 1851 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
= 1 132
imp 1911 1912
all 1913
imp 1845 1914
+ 767 1
= 1916 51
imp 1917 89
all 1918
imp 1919 89
imp 1920 1405
= 272 0
imp 1922 1405
v n13
* 5 1924
s 1925
+ 1926 1
= 1927 278
imp 1928 89
all 1929
imp 1930 89
+ 283 1925
= 132 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 271 1939
imp 1001 1940
all 1941
all 1942
imp 1943 1036
imp 1944 89
imp 1945 89
imp 252 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 64 589
imp 1955 89
imp 1954 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 237 767
imp 1962 89
all 1963
imp 1964 89
imp 1922 89
* 767 1
= 1967 5
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1965 1973
imp 1974 89
imp 1961 1975
imp 1976 89
imp 1977 89
imp 1923 1978
imp 1979 89
imp 1980 89
imp 1921 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 1612
all 1987
imp 1788 1988
all 1989
imp 1882 1408
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1224 1897
imp 1891 1996
imp 1997 89
imp 1995 1998
imp 1999 89
imp 2000 89
imp 1407 2001
imp 2002 89
imp 2003 89
imp 1851 2004
imp 2005 89
+ 800 1
= 2007 51
imp 2008 89
all 2009
imp 2010 89
imp 2011 1405
v n14
* 5 2013
s 2014
+ 2015 1
= 2016 278
imp 2017 89
all 2018
imp 2019 89
+ 283 2014
= 132 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 271 2028
imp 1001 2029
all 2030
all 2031
imp 2032 1036
imp 2033 89
imp 2034 89
imp 252 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 1578
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 237 800
imp 2049 89
all 2050
imp 2051 89
* 800 1
= 2053 5
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 1543 2058
imp 2052 2059
imp 2060 89
imp 2048 2061
imp 2062 89
imp 2063 89
imp 1562 2064
imp 2065 89
imp 2066 89
imp 2012 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 1612
all 2073
imp 2006 2074
all 2075
all 2076
spec 1618 117 1740
spec 2077 5 2078
spec 1990 17 2079
spec 1915 51 2080
imp 196 1340
imp 1313 1647
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
= 1273 51
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 197 2092
imp 1238 2093
imp 2094 89
imp 2087 2095
imp 2096 89
imp 2097 89
imp 2082 2098
imp 2099 89
imp 2100 89
imp 1831 2101
imp 2102 89
imp 1806 2103
imp 1238 2104
imp 760 1255
all 2106
all 2107
imp 2108 854
imp 2109 89
imp 2110 89
imp 252 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 1576 1647
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
= 1544 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 197 2129
imp 1542 2130
imp 2131 89
imp 2124 2132
imp 2133 89
imp 2134 89
imp 1645 2135
imp 2136 89
imp 2137 89
imp 1561 2138
imp 2139 89
imp 2119 2140
imp 1542 2141
all 2142
spec 1672 117 1740
spec 2143 17 2144
spec 2105 5 2145
mp 1417 2146 1740
mp 1083 2147 1740
mp 1830 2081 2148
spec 1793 1 2149
mp 1697 2150 1740
intro 2151
intro 2152
gen 2153
gen 2154
intro 2155
gen 2156
gen 2157
mp 1704 1769 2158
intro 2159
= 237 51
imp 2161 89
all 2162
imp 2163 89
spec 186 51 1740
= 237 5
imp 2166 89
all 2167
imp 2168 89
imp 712 2169
imp 1417 2170
imp 113 2169
imp 1677 2172
all 2173
spec 130 236 1740
spec 2174 17 2175
spec 2171 51 2176
mp 1470 2177 1740
mp 1456 2178 1740
mp 2164 2165 2179
intro 2180
dne 2181
intro 2182
mp 1457 1740 2183
= 0 1
imp 2185 89
imp 322 2186
spec 194 0 1740
spec 2187 1 2188
imp 1047 322
imp 1119 322
all 2191
spec 1623 17 1740
= 309 236
imp 2194 89
all 2195
imp 2196 89
imp 2169 322
imp 2197 2198
imp 113 322
imp 318 2200
all 2201
spec 130 51 1740
spec 2202 236 2203
spec 2199 17 2204
spec 107 51 1740
mp 2197 2205 2206
mp 1470 2207 1740
mp 570 2193 2208
spec 2192 5 2209
spec 2190 1 2210
mp 865 2211 1740
mp 322 2189 2212
= 1 5
refl 1
law 2215
subst 2214 1 0 1740 2216
mp 2185 2213 2217
intro 2218
mp 196 2219 1740
intro 2220
dne 2221
intro 2222
mp 1645 1740 2223
imp 53 89
imp 865 2225
imp 2226 89
spec 1650 1 1740
mp 865 1740 1740
spec 53 1 1740
mp 53 2229 2230
intro 2231
mp 2227 2228 2232
intro 2233
mp 1652 1740 2234
= 17 51
= 51 17
= 51 1
imp 2238 89
imp 2169 2239
spec 194 51 1740
spec 2240 17 2241
mp 1470 2242 1740
refl 17
law 2244
subst 1792 17 51 1740 2245
mp 2237 2243 2246
intro 2247
spec 1643 17 1740
mp 1656 2249 1740
mp 2236 2248 2250
intro 2251
intro 2252
intro 2253
mp 1659 2235 2254
intro 2255
mp 1662 2224 2256
intro 2257
mp 1665 2184 2258
intro 2259
intro 2260
intro 2261
gen 2262
gen 2263
gen 2264
mp 1673 2160 2265
intro 2266
spec 1637 1 1740
spec 1636 51 2268
mp 1642 2269 1740
spec 92 1 1740
mp 92 2270 2271
intro 2272
gen 2273
mp 1644 2267 2274
intro 2275
= 17 1
imp 357 2277
imp 126 2278
spec 219 5 1740
spec 2279 1 2280
imp 197 126
imp 921 2282
spec 1627 5 1740
spec 2283 1 2284
mp 917 2285 1740
mp 197 2286 1740
mp 113 2281 2287
spec 1627 1 1740
spec 1626 5 2289
mp 361 2290 1740
mp 1814 2291 1740
mp 209 2288 2292
mp 109 1740 2293
intro 2294
refl 5
law 2296
subst 1612 5 0 1740 2297
subst 109 0 5 2298 1740
intro 2299
= 48 17
imp 2301 89
all 2302
imp 2303 89
spec 1633 5 1740
subst 493 1 0 1740 1740
mp 2304 2305 2306
mp 1405 2300 2307
subst 2214 1 5 2308 2216
mp 109 1740 2309
intro 2310
mp 197 2295 2311
intro 2312
dne 2313
mp 109 1740 2314
intro 2315
subst 2277 0 1 2217 1740
intro 2317
spec 1633 1 1740
subst 361 5 0 1740 1740
mp 1632 2319 2320
mp 196 2318 2321
mp 109 1740 2322
intro 2323
mp 1814 2316 2324
intro 2325
dne 2326
intro 2327
intro 2328
gen 2329
gen 2330
mp 1638 2276 2331
intro 2332
spec 49 1 1740
* 0 5
= 1 2335
refl 48
law 2337
subst 2336 48 5 1740 2338
subst 2277 48 0 2334 2339
mp 1405 1740 2340
intro 2341
gen 2342
mp 1631 1740 2343
intro 2344
dne 2345
intro 2346
gen 2347
mp 1634 2333 2348
intro 2349
+ 153 1
= 2351 17
imp 2352 89
all 2353
imp 2354 89
= 118 153
imp 2356 89
all 2357
imp 2358 89
= 133 151
imp 2360 89
all 2361
imp 2362 89
= 152 5
imp 2364 89
all 2365
imp 2366 89
imp 2367 712
imp 2363 2368
= 1334 17
imp 2370 89
all 2371
imp 2372 89
= 1334 5
imp 2374 89
all 2375
imp 2376 89
imp 113 2377
imp 2373 2378
all 2379
spec 130 17 1740
spec 2380 70 2381
spec 2369 5 2382
* 132 5
= 133 2384
imp 2385 89
all 2386
imp 2387 89
imp 322 2388
spec 352 17 1740
spec 2389 1 2390
imp 2186 322
imp 102 2392
spec 215 0 1740
spec 2393 1 2394
spec 102 1 1740
mp 102 2395 2396
refl 0
law 2398
subst 196 0 1 1740 2399
mp 196 1740 2400
intro 2401
mp 2186 2397 2402
mp 322 2391 2403
mp 2359 2383 2404
= 153 1
imp 2406 2367
spec 115 70 1740
spec 2407 5 2408
mp 914 2409 1740
mp 2355 2405 2410
intro 2411
* 17 0
mul0 17
law 2414
= 153 331
refl 70
law 2417
subst 2416 1 0 1740 2418
subst 2406 2413 0 2415 2419
= 1 153
subst 2421 70 5 1740 2418
subst 2277 70 0 2420 2422
mp 1405 1740 2423
intro 2424
mp 197 2412 2425
mp 122 1740 2426
intro 2427
gen 2428
mp 916 1740 2429
intro 2430
dne 2431
intro 2432
intro 2433
gen 2434
gen 2435
mp 1628 2350 2436
intro 2437
imp 997 322
all 2439
imp 1621 2440
all 2441
imp 969 322
all 2443
ind 1621
imp 256 850
all 2446
all 2447
imp 2448 958
imp 2449 89
imp 2450 89
imp 252 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 970
spec 972 5 1740
spec 2460 1 2461
mp 969 2462 1740
subst 2214 1 51 2463 2216
spec 97 51 1740
subst 322 51 1 2464 2465
intro 2466
gen 2467
mp 2444 2445 2468
= 174 1286
imp 2470 89
all 2471
imp 2472 89
imp 2473 1017
all 2474
all 2475
s 640
* 2477 5
s 2478
= 742 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 117
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
imp 2492 89
imp 2476 2493
imp 2494 89
imp 2495 89
imp 252 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
* 1 132
= 5 2505
imp 2506 89
imp 1806 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2504 2512
imp 870 1105
all 2514
all 2515
imp 2516 986
imp 2517 89
imp 2518 89
imp 252 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
* 1 272
= 5 2528
imp 2529 89
imp 1269 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2527 2535
all 2536
spec 1058 17 1740
spec 2537 5 2538
spec 2513 1 2539
mp 997 2540 1740
mp 1049 1740 1740
intro 2542
intro 2543
mp 1051 1740 2544
intro 2545
dne 2546
subst 1612 5 1048 2547 2297
spec 329 1 1740
spec 328 117 2549
imp 1806 322
spec 2551 1 1740
mp 1047 1740 1740
intro 2553
intro 2554
mp 1051 1740 2555
intro 2556
dne 2557
mp 1047 2552 2558
mp 322 2550 2559
mp 437 2560 1740
subst 322 1048 5 2548 2561
mp 318 1740 2562
intro 2563
gen 2564
mp 1054 2541 2565
intro 2566
dne 2567
intro 2568
gen 2569
intro 2570
gen 2571
mp 2442 2469 2572
intro 2573
gen 2574
mp 1624 2438 2575
intro 2576
= 5 117
imp 1850 1223
imp 1922 1223
imp 1170 1868
all 2581
all 2582
imp 2583 1357
imp 2584 89
imp 2585 89
imp 252 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 1369 589
imp 2595 89
imp 2594 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 1892 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 1966 2606
imp 1891 2607
imp 2608 89
imp 2601 2609
imp 2610 89
imp 2611 89
imp 2580 2612
imp 2613 89
imp 2614 89
imp 2579 2615
imp 2616 89
imp 1850 1499
imp 1922 1499
= 174 1239
imp 2620 89
all 2621
imp 2622 89
imp 2623 1868
all 2624
all 2625
s 767
* 2627 5
s 2628
= 742 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 117
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
imp 2642 89
imp 2626 2643
imp 2644 89
imp 2645 89
imp 252 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 1956
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 1966 1897
imp 1891 2660
imp 2661 89
imp 2659 2662
imp 2663 89
imp 2664 89
imp 2619 2665
imp 2666 89
imp 2667 89
imp 2618 2668
imp 2669 89
= 17 132
imp 2670 2671
imp 2617 2672
imp 1920 1340
= 589 0
imp 2675 1340
imp 1282 1940
all 2677
all 2678
imp 2679 1302
imp 2680 89
imp 2681 89
imp 252 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 1048 596
imp 2691 89
imp 2690 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2675 89
= 1967 117
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2698 2703
imp 1965 2704
imp 2705 89
imp 2697 2706
imp 2707 89
imp 2708 89
imp 2676 2709
imp 2710 89
imp 2711 89
imp 2674 2712
imp 2713 89
imp 2675 1405
= 64 596
imp 2716 89
imp 1954 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2698 1972
imp 1965 2723
imp 2724 89
imp 2722 2725
imp 2726 89
imp 2727 89
imp 2715 2728
imp 2729 89
imp 2730 89
imp 1921 2731
imp 2732 89
imp 2733 1600
imp 2714 2734
all 2735
imp 2011 1499
= 596 0
imp 2738 1499
imp 2623 2029
all 2740
all 2741
imp 2742 2643
imp 2743 89
imp 2744 89
imp 252 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
= 1048 767
imp 2754 89
imp 2753 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2738 89
= 2053 117
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2761 2766
imp 2052 2767
imp 2768 89
imp 2760 2769
imp 2770 89
imp 2771 89
imp 2739 2772
imp 2773 89
imp 2774 89
imp 2737 2775
imp 2776 89
imp 2738 1405
= 64 767
imp 2779 89
imp 2043 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2761 2058
imp 2052 2786
imp 2787 89
imp 2785 2788
imp 2789 89
imp 2790 89
imp 2778 2791
imp 2792 89
imp 2793 89
imp 2012 2794
imp 2795 89
= 132 5
imp 2796 2797
imp 2777 2798
all 2799
all 2800
+ 1239 1
= 2802 51
imp 2803 89
all 2804
imp 2805 89
imp 2806 1340
= 767 0
imp 2808 1340
v n15
* 5 2810
s 2811
+ 2812 1
= 2813 278
imp 2814 89
all 2815
imp 2816 89
+ 283 2811
= 132 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 271 2825
imp 1282 2826
all 2827
all 2828
imp 2829 1302
imp 2830 89
imp 2831 89
imp 252 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
= 1048 800
imp 2841 89
imp 2840 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 237 1239
imp 2848 89
all 2849
imp 2850 89
imp 2808 89
* 1239 1
= 2853 117
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2851 2859
imp 2860 89
imp 2847 2861
imp 2862 89
imp 2863 89
imp 2809 2864
imp 2865 89
imp 2866 89
imp 2807 2867
imp 2868 89
imp 2806 1405
imp 2808 1405
imp 1001 2826
all 2872
all 2873
imp 2874 1036
imp 2875 89
imp 2876 89
imp 252 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
= 64 800
imp 2886 89
imp 2885 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 2853 5
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2852 2897
imp 2851 2898
imp 2899 89
imp 2892 2900
imp 2901 89
imp 2902 89
imp 2871 2903
imp 2904 89
imp 2905 89
imp 2870 2906
imp 2907 89
imp 2908 1600
imp 2869 2909
all 2910
all 2911
all 2912
+ 1501 1
= 2914 51
imp 2915 89
all 2916
imp 2917 89
imp 2918 1340
v n16
* 5 2920
s 2921
+ 2922 1
= 2923 278
imp 2924 89
all 2925
imp 2926 89
+ 283 2921
= 132 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2927 2933
imp 2934 89
imp 271 2935
imp 1282 2936
all 2937
all 2938
imp 2939 1302
imp 2940 89
imp 2941 89
imp 252 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 1533
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 237 1501
imp 2956 89
all 2957
imp 2958 89
* 1501 1
= 2960 117
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 1543 2965
imp 2959 2966
imp 2967 89
imp 2955 2968
imp 2969 89
imp 2970 89
imp 1500 2971
imp 2972 89
imp 2973 89
imp 2919 2974
imp 2975 89
imp 2918 1405
imp 1001 2936
all 2978
all 2979
imp 2980 1036
imp 2981 89
imp 2982 89
imp 252 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 1578
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
= 2960 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 1543 3001
imp 2959 3002
imp 3003 89
imp 2996 3004
imp 3005 89
imp 3006 89
imp 1562 3007
imp 3008 89
imp 3009 89
imp 2977 3010
imp 3011 89
imp 3012 1600
imp 2976 3013
all 3014
all 3015
all 3016
all 3017
spec 1607 272 1740
spec 3018 132 3019
spec 2913 5 3020
spec 2801 1 3021
spec 2736 117 3022
spec 2673 17 3023
mp 1599 3024 1740
mp 1560 3025 1740
mp 2578 1740 3026
intro 3027
gen 3028
mp 1610 1740 3029
intro 3030
dne 3031
intro 3032
gen 3033
intro 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 1619 2577 3039
intro 3040
imp 1497 89
= 25 132
imp 3043 89
all 3044
imp 3045 89
= 8 272
imp 3047 89
all 3048
imp 3049 89
= 132 1
imp 3050 3051
imp 2377 3052
spec 219 117 1740
spec 3053 5 3054
= 59 589
imp 3056 89
all 3057
imp 3058 89
imp 1531 3059
all 3060
imp 3061 1319
imp 1319 3061
imp 3063 89
imp 3062 3064
imp 1576 1577
all 3066
imp 2594 1955
all 3068
= 59 596
imp 3070 89
all 3071
imp 3072 89
imp 2654 3073
all 3074
= 1334 117
imp 3076 89
all 3077
imp 3078 89
imp 3075 3079
imp 3079 3075
imp 3081 89
imp 3080 3082
imp 3083 89
imp 1897 3084
imp 3069 3085
imp 1966 3086
imp 1891 3087
imp 1954 2716
all 3089
= 174 1501
imp 3091 89
all 3092
imp 3093 89
imp 3094 1940
all 3095
all 3096
s 800
* 3098 5
s 3099
= 742 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 117
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3097 3114
imp 3115 89
imp 3116 89
imp 252 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
= 59 767
imp 3126 89
all 3127
imp 3128 89
imp 3125 3129
all 3130
= 1493 17
imp 3132 89
all 3133
imp 3134 89
imp 3131 3135
imp 3135 3131
imp 3137 89
imp 3136 3138
imp 3139 89
imp 1972 3140
imp 3090 3141
imp 2698 3142
imp 1965 3143
all 3144
imp 2043 1270
all 3146
= 174 1852
imp 3148 89
all 3149
imp 3150 89
imp 3151 2029
all 3152
all 3153
s 1239
* 3155 5
s 3156
= 742 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 117
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3154 3171
imp 3172 89
imp 3173 89
imp 252 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 574
all 3183
= 1846 17
imp 3185 89
all 3186
imp 3187 89
imp 3184 3188
imp 3188 3184
imp 3190 89
imp 3189 3191
imp 3192 89
imp 2058 3193
imp 3147 3194
imp 1224 3195
imp 2052 3196
all 3197
all 3198
imp 2885 1270
all 3200
imp 2840 574
all 3202
imp 3203 1319
imp 1319 3203
imp 3205 89
imp 3204 3206
imp 3207 89
imp 2897 3208
imp 3201 3209
imp 1224 3210
imp 2851 3211
all 3212
all 3213
all 3214
spec 1332 272 1740
spec 3215 117 3216
spec 3199 132 3217
spec 3145 5 3218
spec 3088 1 3219
= 1846 5
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
= 7 596
imp 3226 89
all 3227
imp 3228 89
imp 3225 3229
spec 636 272 1740
spec 3230 51 3231
mp 3042 3232 1740
mp 1542 3220 3233
mp 1543 3234 1740
imp 2594 1956
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 2662
imp 3241 89
imp 3242 89
imp 2580 3243
imp 3244 89
imp 3245 89
imp 2579 3246
imp 3247 89
imp 3248 3069
imp 2733 3090
all 3250
imp 2043 1408
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 1224 2058
imp 2052 3257
imp 3258 89
imp 3256 3259
imp 3260 89
imp 3261 89
imp 1407 3262
imp 3263 89
imp 3264 89
imp 2012 3265
imp 3266 89
imp 3267 3147
all 3268
all 3269
spec 1439 272 1740
spec 3270 132 3271
spec 3251 5 3272
spec 3249 1 3273
mp 1599 3274 1740
mp 3067 3235 3275
imp 3248 2661
imp 2733 2724
all 3278
imp 3267 3258
all 3280
all 3281
spec 1444 272 1740
spec 3282 132 3283
spec 3279 5 3284
spec 3277 1 3285
mp 1599 3286 1740
mp 1542 3287 3233
mp 1543 3288 1740
mp 1588 3276 3289
mp 3062 1740 1740
intro 3291
intro 3292
mp 3065 3290 3293
intro 3294
dne 3295
imp 2670 3075
imp 1954 3129
all 3298
imp 2733 3299
all 3300
imp 2043 574
all 3302
imp 3267 3303
all 3304
all 3305
spec 1451 272 1740
spec 3306 132 3307
spec 3301 117 3308
spec 3297 17 3309
mp 1560 3310 1740
mp 3061 3296 3311
mp 1319 3055 3312
imp 1576 3059
all 3314
imp 3315 3046
imp 3046 3315
imp 3317 89
imp 3316 3318
imp 1531 1532
all 3320
imp 2654 1955
all 3322
imp 2594 3073
all 3324
= 118 272
imp 3326 89
all 3327
imp 3328 89
imp 3325 3329
imp 3329 3325
imp 3331 89
imp 3330 3332
imp 3333 89
imp 1897 3334
imp 3323 3335
imp 1966 3336
imp 1891 3337
imp 2690 3129
all 3339
imp 3340 1319
imp 1319 3340
imp 3342 89
imp 3341 3343
imp 3344 89
imp 1972 3345
imp 3090 3346
imp 2698 3347
imp 1965 3348
all 3349
imp 2753 574
all 3351
imp 3352 2373
imp 2373 3352
imp 3354 89
imp 3353 3355
imp 3356 89
imp 2058 3357
imp 3147 3358
imp 1224 3359
imp 2052 3360
all 3361
all 3362
spec 3215 5 3216
spec 3363 132 3364
spec 3350 117 3365
spec 3338 17 3366
mp 1542 3367 3233
mp 1543 3368 1740
imp 2670 3323
spec 3251 117 3272
spec 3370 17 3371
mp 1560 3372 1740
mp 3321 3369 3373
imp 2670 2661
spec 3279 117 3284
spec 3375 17 3376
mp 1560 3377 1740
mp 1542 3378 3233
mp 1543 3379 1740
mp 1549 3374 3380
mp 3316 1740 1740
intro 3382
intro 3383
mp 3319 3381 3384
intro 3385
dne 3386
imp 3248 3325
spec 3301 5 3308
spec 3388 1 3389
mp 1599 3390 1740
mp 3315 3387 3391
mp 3046 3313 3392
mp 1600 1740 3393
intro 3394
imp 1576 1461
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 1471 1588
imp 1542 3401
imp 3402 89
imp 3400 3403
imp 3404 89
imp 3405 89
imp 1459 3406
imp 3407 89
imp 3408 89
imp 1561 3409
imp 3410 89
imp 1458 1223
imp 2594 1461
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 1471 1897
imp 1891 3418
imp 3419 89
imp 3417 3420
imp 3421 89
imp 3422 89
imp 3412 3423
imp 3424 89
imp 3425 89
imp 2579 3426
imp 3427 89
imp 3428 1223
imp 1954 1461
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 1471 1972
imp 1965 3435
imp 3436 89
imp 3434 3437
imp 3438 89
imp 3439 89
imp 1459 3440
imp 3441 89
imp 3442 89
imp 1921 3443
imp 3444 89
imp 3445 1405
all 3446
spec 1486 272 1740
spec 3447 5 3448
spec 3429 1 3449
imp 196 1223
= 1369 5
imp 3452 89
imp 2594 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 197 2606
imp 1891 3459
imp 3460 89
imp 3458 3461
imp 3462 89
imp 3463 89
imp 3451 3464
imp 3465 89
imp 3466 89
imp 2579 3467
imp 3468 89
subst 3469 132 0 1740 1740
mp 3411 3450 3470
subst 1612 5 0 3471 2297
imp 1458 1340
= 1048 0
imp 3474 89
imp 1531 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 1471 1549
imp 1542 3481
imp 3482 89
imp 3480 3483
imp 3484 89
imp 3485 89
imp 3473 3486
imp 3487 89
imp 3488 89
imp 1498 3489
imp 3490 89
imp 1458 1499
imp 2654 1461
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 3420
imp 3498 89
imp 3499 89
imp 3492 3500
imp 3501 89
imp 3502 89
imp 2618 3503
imp 3504 89
imp 3505 1499
spec 3447 117 3448
spec 3506 17 3507
imp 196 1499
= 2505 5
imp 3510 89
imp 2654 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
= 1892 132
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 197 3521
imp 1891 3522
imp 3523 89
imp 3516 3524
imp 3525 89
imp 3526 89
imp 3509 3527
imp 3528 89
imp 3529 89
imp 2618 3530
imp 3531 89
subst 3532 132 0 1740 1740
mp 3491 3508 3533
subst 3051 0 5 3472 3534
mp 1600 1740 3535
intro 3536
mp 1543 3395 3537
intro 3538
dne 3539
mp 1600 1740 3540
intro 3541
imp 3248 2579
imp 2733 1921
all 3544
imp 3267 2012
all 3546
all 3547
spec 1491 272 1740
spec 3548 132 3549
spec 3545 5 3550
spec 3543 1 3551
mp 1599 3552 1740
mp 1497 3553 1740
subst 1612 5 0 3554 2297
imp 2670 2618
spec 3545 117 3550
spec 3556 17 3557
mp 1560 3558 1740
mp 1497 3559 1740
subst 3051 0 5 3555 3560
mp 1600 1740 3561
intro 3562
mp 3042 3542 3563
intro 3564
dne 3565
intro 3566
intro 3567
gen 3568
gen 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 1608 3041 3574
intro 3575
mp 1404 1740 1740
intro 3577
mp 1425 1740 1740
intro 3579
intro 3580
mp 1427 1740 3581
intro 3582
dne 3583
mp 1425 3578 3584
intro 3585
mp 1413 1740 1740
intro 3587
intro 3588
mp 1427 1740 3589
intro 3590
dne 3591
mp 1413 3586 3592
intro 3593
mp 1428 1740 1740
intro 3595
intro 3596
mp 1430 1740 3597
intro 3598
dne 3599
mp 1428 3594 3600
intro 3601
mp 1407 1740 1740
intro 3603
intro 3604
mp 1430 1740 3605
intro 3606
dne 3607
mp 1407 3602 3608
intro 3609
mp 1431 1740 1740
intro 3611
intro 3612
mp 1433 1740 3613
intro 3614
dne 3615
mp 1431 3610 3616
intro 3617
mp 1406 1740 1740
intro 3619
intro 3620
mp 1433 1740 3621
intro 3622
dne 3623
mp 1406 3618 3624
intro 3625
mp 1434 3626 1740
intro 3627
intro 3628
gen 3629
gen 3630
gen 3631
gen 3632
mp 1492 3576 3633
intro 3634
mp 1458 1740 2399
intro 3636
mp 1474 1740 1740
intro 3638
intro 3639
mp 1476 1740 3640
intro 3641
dne 3642
mp 1474 3637 3643
intro 3644
mp 1466 1740 1740
intro 3646
intro 3647
mp 1476 1740 3648
intro 3649
dne 3650
mp 1466 3645 3651
intro 3652
mp 1477 1740 1740
intro 3654
intro 3655
mp 1479 1740 3656
intro 3657
dne 3658
mp 1477 3653 3659
intro 3660
mp 1459 1740 1740
intro 3662
intro 3663
mp 1479 1740 3664
intro 3665
dne 3666
mp 1459 3661 3667
intro 3668
mp 1480 1740 1740
intro 3670
intro 3671
mp 1482 1740 3672
intro 3673
dne 3674
mp 1480 3669 3675
intro 3676
mp 1457 1740 1740
intro 3678
intro 3679
mp 1482 1740 3680
intro 3681
dne 3682
mp 1457 3677 3683
intro 3684
mp 1483 3685 1740
intro 3686
gen 3687
gen 3688
gen 3689
mp 1487 3635 3690
intro 3691
spec 572 5 1740
imp 1368 1370
imp 1560 3694
imp 2654 2596
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 2609
imp 3701 89
imp 3702 89
imp 2619 3703
imp 3704 89
imp 3705 89
imp 2618 3706
imp 3707 89
imp 1531 1577
imp 3708 3709
all 3710
imp 1920 1223
imp 2675 1223
imp 1170 1940
all 3714
all 3715
imp 3716 1357
imp 3717 89
imp 3718 89
imp 252 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 1369 596
imp 3728 89
imp 3727 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
= 1967 17
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 2698 3739
imp 1965 3740
imp 3741 89
imp 3734 3742
imp 3743 89
imp 3744 89
imp 3713 3745
imp 3746 89
imp 3747 89
imp 3712 3748
imp 3749 89
imp 1882 1955
imp 3750 3751
all 3752
all 3753
imp 2011 1223
imp 1170 2029
all 3756
all 3757
imp 3758 1357
imp 3759 89
imp 3760 89
imp 252 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 1371
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 2053 17
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 1377 3779
imp 2052 3780
imp 3781 89
imp 3774 3782
imp 3783 89
imp 3784 89
imp 1341 3785
imp 3786 89
imp 3787 89
imp 3755 3788
imp 3789 89
imp 1954 1270
imp 3790 3791
all 3792
all 3793
all 3794
spec 1399 132 1740
spec 3795 117 3796
spec 3754 17 3797
spec 3711 5 3798
spec 3695 1 3799
mp 1393 3800 1740
mp 1214 3801 1740
mp 1270 3693 3802
intro 3803
intro 3804
gen 3805
intro 3806
gen 3807
gen 3808
gen 3809
gen 3810
mp 1452 3692 3811
intro 3812
mp 1417 1740 1740
mp 1224 3814 1740
intro 3815
mp 1425 3816 3584
intro 3817
mp 1413 3818 3592
intro 3819
mp 1428 3820 3600
intro 3821
mp 1407 3822 3608
intro 3823
mp 1431 3824 3616
intro 3825
mp 1406 3826 3624
intro 3827
mp 1434 3828 1740
intro 3829
intro 3830
intro 3831
gen 3832
gen 3833
gen 3834
gen 3835
mp 1445 3813 3836
intro 3837
intro 3802
gen 3839
intro 3840
gen 3841
gen 3842
gen 3843
gen 3844
mp 1440 3838 3845
intro 3846
* 5 17
= 3848 132
imp 1344 1189
imp 3850 89
imp 3851 89
imp 252 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 639 1288
imp 3861 89
all 3862
imp 3863 89
+ 1293 132
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 1520 3873
imp 3874 89
imp 3875 89
imp 252 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 1531 109
imp 3884 3885
= 639 2629
imp 3887 89
all 3888
imp 3889 89
+ 2634 132
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 3898 89
imp 2626 3899
imp 3900 89
imp 3901 89
imp 252 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 2654 109
imp 3910 3911
all 3912
imp 1943 1072
imp 3914 89
imp 3915 89
imp 252 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 1954 109
imp 3924 3925
all 3926
all 3927
spec 1088 272 1740
spec 3928 117 3929
spec 3913 1 3930
spec 3886 5 3931
mp 1368 3932 1740
mp 3860 3933 1740
subst 1532 1 5 3934 1740
intro 3935
mp 1370 1740 1740
intro 3937
intro 3938
mp 1372 1740 3939
intro 3940
dne 3941
mp 1370 3936 3942
intro 3943
mp 1368 1740 1740
intro 3945
intro 3946
mp 1372 1740 3947
intro 3948
dne 3949
mp 1368 3944 3950
intro 3951
mp 1373 3952 1740
mp 3849 1740 3953
intro 3954
gen 3955
mp 1375 1740 3956
intro 3957
dne 3958
intro 3959
mp 1384 1740 1740
intro 3961
intro 3962
mp 1386 1740 3963
intro 3964
dne 3965
mp 1384 3960 3966
intro 3967
mp 1376 1740 1740
intro 3969
intro 3970
mp 1386 1740 3971
intro 3972
dne 3973
mp 1376 3968 3974
intro 3975
mp 1387 1740 1740
intro 3977
intro 3978
mp 1389 1740 3979
intro 3980
dne 3981
mp 1387 3976 3982
intro 3983
mp 1341 1740 1740
intro 3985
intro 3986
mp 1389 1740 3987
intro 3988
dne 3989
mp 1341 3984 3990
intro 3991
mp 1390 1740 1740
intro 3993
intro 3994
mp 1392 1740 3995
intro 3996
dne 3997
mp 1390 3992 3998
intro 3999
mp 1339 1740 1740
intro 4001
intro 4002
mp 1392 1740 4003
intro 4004
dne 4005
mp 1339 4000 4006
intro 4007
mp 1393 4008 1740
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
gen 4014
gen 4015
mp 1400 3847 4016
intro 4017
imp 1269 89
all 4019
imp 760 1517
all 4021
all 4022
imp 4023 854
imp 4024 89
imp 4025 89
imp 252 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
spec 912 132 1740
spec 4037 5 4038
imp 2623 1517
all 4040
all 4041
imp 4042 2643
imp 4043 89
imp 4044 89
imp 252 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 760 1868
all 4056
all 4057
imp 4058 854
imp 4059 89
imp 4060 89
imp 252 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
spec 912 272 1740
spec 4072 132 4073
* 17 596
* 4075 1
= 4076 272
imp 4077 89
all 4078
imp 4079 89
= 1892 117
imp 4081 89
all 4082
imp 4083 89
* 17 117
= 4076 4085
imp 4086 89
all 4087
imp 4088 89
* 117 767
* 4090 1
= 4091 153
imp 4092 89
all 4093
imp 4094 89
imp 4095 1971
imp 1224 4096
* 151 1
= 4098 2384
imp 4099 89
all 4100
imp 4101 89
imp 4102 917
imp 1377 4103
all 4104
spec 1233 5 1740
spec 4105 589 4106
spec 4097 17 4107
= 272 1
spec 49 17 1740
subst 3474 0 5 2298 4110
= 1 4085
refl 3848
law 4113
subst 4112 3848 132 1740 4114
subst 4109 3848 0 4111 4115
mp 1499 1740 4116
intro 4117
mp 1814 4108 4118
= 4091 5
imp 4120 89
all 4121
imp 4122 89
subst 4123 132 3848 4115 1740
mp 4089 4119 4124
mp 4084 1740 4125
intro 4126
= 4076 5
imp 4128 89
all 4129
imp 4130 89
= 4091 17
imp 4132 89
all 4133
imp 4134 89
imp 917 4123
imp 4135 4136
* 132 800
* 4138 1
= 4139 17
imp 4140 89
all 4141
imp 4142 89
= 4139 5
imp 4144 89
all 4145
imp 4146 89
imp 917 4147
imp 4143 4148
all 4149
spec 925 927 1740
spec 4150 1 4151
spec 4137 132 4152
= 174 2627
imp 4154 89
all 4155
imp 4156 89
imp 4157 1517
all 4158
all 4159
s 4138
+ 4161 1
s 866
* 4163 5
s 4164
= 4162 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 4138
= 17 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 89
imp 4160 4179
imp 4180 89
imp 4181 89
imp 252 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
= 639 589
imp 4191 89
all 4192
imp 4193 89
+ 640 1
= 4195 596
imp 4196 89
all 4197
imp 4198 89
= 174 3098
imp 4200 89
all 4201
imp 4202 89
imp 4203 1868
all 4204
all 4205
* 272 1239
s 4207
+ 4208 1
s 1286
* 4210 5
s 4211
= 4209 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 4207
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
imp 4225 89
imp 4206 4226
imp 4227 89
imp 4228 89
imp 252 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 3094 1868
all 4238
all 4239
imp 4240 3114
imp 4241 89
imp 4242 89
imp 252 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 4123
imp 4237 4252
imp 4199 4253
+ 866 1
= 4255 767
imp 4256 89
all 4257
imp 4258 89
= 174 3155
imp 4260 89
all 4261
imp 4262 89
imp 4263 1940
all 4264
all 4265
s 2627
* 4267 5
s 4268
= 639 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 132
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4266 4283
imp 4284 89
imp 4285 89
imp 252 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 3151 1940
all 4295
all 4296
imp 4297 3171
imp 4298 89
imp 4299 89
imp 252 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 917
imp 4294 4309
imp 4259 4310
all 4311
+ 1286 1
= 4313 117
imp 4314 89
all 4315
imp 4316 89
s 1501
= 174 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 2029
all 4323
all 4324
s 3098
* 4326 5
s 4327
= 639 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 132
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 89
imp 4325 4342
imp 4343 89
imp 4344 89
imp 252 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 2043 917
imp 4353 4354
imp 4317 4355
all 4356
all 4357
imp 1170 2826
all 4359
all 4360
imp 4361 1189
imp 4362 89
imp 4363 89
imp 252 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 2885 917
imp 4372 4373
imp 137 4374
all 4375
all 4376
all 4377
spec 1221 589 1740
spec 4378 376 4379
spec 4358 272 4380
spec 4312 927 4381
spec 4254 1 4382
= 1493 132
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
spec 3230 117 3231
mp 4388 4389 1740
mp 4194 4383 4390
imp 1170 1517
all 4392
all 4393
imp 4394 1189
imp 4395 89
imp 4396 89
imp 252 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 1282 1868
all 4406
all 4407
imp 4408 1302
imp 4409 89
imp 4410 89
imp 252 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
* 117 1239
s 4420
+ 4421 1
= 4422 4212
imp 4423 89
all 4424
imp 4425 89
+ 4217 4420
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 4206 4435
imp 4436 89
imp 4437 89
imp 252 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4419 4446
imp 760 1940
all 4448
all 4449
imp 4450 854
imp 4451 89
imp 4452 89
imp 252 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 870 1940
all 4462
all 4463
* 117 1501
s 4465
+ 4466 1
= 4467 879
imp 4468 89
all 4469
imp 4470 89
+ 884 4465
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4471 4477
imp 4478 89
imp 4479 89
imp 4464 4480
imp 4481 89
imp 4482 89
imp 252 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4461 4491
all 4492
spec 907 589 1740
spec 4493 117 4494
spec 4447 5 4495
mp 4405 4496 1740
mp 4190 4391 4497
mp 4053 4498 1740
mp 4131 4153 4499
imp 4251 3059
spec 4501 1 1740
mp 4053 4502 1740
mp 445 4500 4503
mp 4080 4127 4504
intro 4505
imp 4419 1532
spec 4507 5 1740
mp 4405 4508 1740
mp 3849 4506 4509
mp 89 1740 4510
intro 4511
gen 4512
mp 4055 4074 4513
intro 4514
dne 4515
mp 89 1740 4516
intro 4517
gen 4518
mp 4020 4039 4519
intro 4520
dne 4521
intro 4522
dne 4523
intro 4524
mp 1320 1740 4525
imp 4394 1357
imp 4527 89
imp 4528 89
imp 252 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
spec 4072 17 4073
= 70 272
imp 4541 89
all 4542
imp 4543 89
= 1418 17
imp 4545 89
all 4546
imp 4547 89
imp 917 1422
imp 4548 4549
all 4550
spec 925 5 1740
spec 4551 1 4552
spec 923 132 4553
imp 4042 3899
imp 4555 89
imp 4556 89
imp 252 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
= 1846 272
imp 4566 89
all 4567
imp 4568 89
= 4195 3100
imp 4570 89
all 4571
imp 4572 89
+ 3105 272
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 4240 4582
imp 4583 89
imp 4584 89
imp 252 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4419 921
imp 4593 4594
imp 4569 4595
= 1916 589
imp 4597 89
all 4598
imp 4599 89
= 639 3157
imp 4601 89
all 4602
imp 4603 89
+ 3162 132
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 4297 4613
imp 4614 89
imp 4615 89
imp 252 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 2623 1940
all 4625
all 4626
imp 4627 2643
imp 4628 89
imp 4629 89
imp 252 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 917
imp 4624 4639
imp 4600 4640
all 4641
= 2007 117
imp 4643 89
all 4644
imp 4645 89
= 174 1924
imp 4647 89
all 4648
imp 4649 89
imp 4650 2029
all 4651
all 4652
* 4318 5
s 4654
= 639 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 132
= 17 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 89
imp 4653 4669
imp 4670 89
imp 4671 89
imp 252 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 4354
imp 4646 4681
all 4682
all 4683
spec 4378 272 4379
spec 4684 117 4685
spec 4642 5 4686
spec 4596 1 4687
mp 4387 4688 1740
mp 4565 4689 1740
mp 4537 4690 1740
mp 917 4554 4691
spec 443 17 1740
spec 4507 1 1740
mp 4537 4694 1740
mp 1370 4693 4695
intro 4696
mp 445 4692 4697
mp 4544 1740 4698
intro 4699
gen 4700
mp 4539 4540 4701
intro 4702
dne 4703
intro 4704
gen 4705
intro 4706
mp 1321 4526 4707
intro 4708
intro 4709
intro 4710
intro 4711
intro 4712
gen 4713
gen 4714
gen 4715
gen 4716
gen 4717
mp 1333 4018 4718
intro 4719
spec 333 1 1740
= 132 198
imp 4722 89
all 4723
spec 203 117 1740
mp 1377 4725 1740
= 153 17
* 153 198
= 4728 225
* 151 198
* 117 198
= 4730 4731
= 151 117
imp 4732 4733
* 1128 198
= 4735 226
= 1128 5
imp 4736 4737
all 4738
spec 234 153 1740
spec 4739 17 4740
spec 4734 1 4741
= 4098 331
* 151 272
= 4744 1
* 132 117
* 4746 5
* 17 132
* 272 132
* 4749 17
= 4750 1
= 1273 2528
spec 66 132 1740
spec 4752 17 4753
subst 4751 151 4748 4754 1740
* 117 132
* 5 4756
= 1 4750
* 4756 5
* 132 272
* 4760 17
= 4761 1
* 5 132
* 117 4763
* 17 272
* 132 4765
= 4766 1
* 5 117
* 4768 132
* 4748 1
* 17 1418
= 4770 4771
* 153 1
* 117 59
= 4773 4774
all 4775
spec 86 5 1740
spec 4776 117 4777
spec 4772 132 4778
* 153 132
= 4744 2528
= 1418 2505
spec 66 117 1740
spec 4782 5 4783
refl 4780
law 4785
subst 4781 153 4768 4784 4786
= 1 4744
* 132 70
= 4098 4789
* 272 5
* 4791 1
* 272 59
= 4792 4793
all 4794
spec 86 117 1740
spec 4795 5 4796
spec 4790 132 4797
subst 4788 4780 4764 4798 4786
subst 4767 4780 4769 4787 4799
subst 4767 4769 4757 4779 4800
* 117 2384
* 272 17
* 132 4803
= 4804 1418
spec 4752 5 4753
refl 4802
law 4807
subst 4805 2384 4763 4806 4808
* 4760 1
* 132 1273
= 4810 4811
spec 4795 132 4796
spec 4812 5 4813
subst 4762 4802 4764 4809 4814
subst 4762 4764 4757 4801 4815
= 4750 1369
spec 4752 117 4753
refl 4747
law 4819
subst 4817 4746 4756 4818 4820
subst 4751 4759 4757 4816 4821
subst 4758 4747 4757 4822 4820
subst 4745 4769 4757 4779 4787
subst 4745 4757 4747 4823 4824
subst 4745 4747 4748 4755 4825
subst 4743 132 198 1740 4826
mp 4729 4742 4827
mp 4727 1740 4828
intro 4829
gen 4830
mp 4724 4726 4831
intro 4832
dne 4833
mp 914 4721 4834
intro 4835
mp 335 1740 4836
intro 4837
gen 4838
mp 1228 1740 4839
intro 4840
dne 4841
intro 4842
intro 4843
gen 4844
gen 4845
gen 4846
mp 1234 4720 4847
intro 4848
spec 4072 1 4073
= 1418 117
imp 4851 89
all 4852
imp 4853 89
= 4195 1288
imp 4855 89
all 4856
imp 4857 89
+ 1293 272
= 17 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 89
imp 1520 4867
imp 4868 89
imp 4869 89
imp 252 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
* 589 117
s 4879
+ 4880 1
= 4881 1288
imp 4882 89
all 4883
imp 4884 89
+ 1293 4879
= 17 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4885 4891
imp 4892 89
imp 4893 89
imp 1520 4894
imp 4895 89
imp 4896 89
imp 252 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
* 596 132
s 4906
+ 4907 1
= 4908 2629
imp 4909 89
all 4910
imp 4911 89
+ 2634 4906
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 2626 4921
imp 4922 89
imp 4923 89
imp 252 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 2384 1
imp 2654 4933
imp 4932 4934
= 639 3100
imp 4936 89
all 4937
imp 4938 89
+ 3105 132
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 3097 4948
imp 4949 89
imp 4950 89
imp 252 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 3125 109
imp 4959 4960
all 4961
imp 2032 1072
imp 4963 89
imp 4964 89
imp 252 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 2043 109
imp 4973 4974
all 4975
all 4976
spec 1088 589 1740
spec 4977 132 4978
spec 4962 331 4979
spec 4935 17 4980
imp 588 1868
all 4982
all 4983
* 376 5
s 4985
= 4908 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 4906
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
imp 4999 89
imp 4984 5000
imp 5001 89
imp 5002 89
imp 252 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
+ 1501 596
= 174 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 1868
all 5017
all 5018
* 596 117
s 5020
+ 5021 1
+ 800 272
s 5023
* 5024 5
s 5025
= 5022 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 5020
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5039 89
imp 5019 5040
imp 5041 89
imp 5042 89
imp 252 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 1882 5051
+ 1852 589
= 174 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 1940
all 5058
all 5059
* 767 117
s 5061
+ 5062 1
+ 1239 132
s 5064
* 5065 5
s 5066
= 5063 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5061
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 89
imp 5060 5081
imp 5082 89
imp 5083 89
imp 252 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 4461 5092
all 5093
= 4255 2629
imp 5095 89
all 5096
imp 5097 89
+ 2634 589
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
imp 4042 5107
imp 5108 89
imp 5109 89
imp 252 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 760 2029
all 5119
all 5120
imp 5121 854
imp 5122 89
imp 5123 89
imp 252 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
+ 1924 589
= 174 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 2029
all 5138
all 5139
+ 1501 132
s 5141
* 5142 5
s 5143
= 1130 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 1128
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
imp 5157 89
imp 5140 5158
imp 5159 89
imp 5160 89
imp 252 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5132 5169
all 5170
all 5171
imp 4251 5172
imp 760 2826
all 5174
all 5175
imp 5176 854
imp 5177 89
imp 5178 89
imp 252 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 1124 2826
all 5188
all 5189
imp 5190 1148
imp 5191 89
imp 5192 89
imp 252 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5187 5201
all 5202
all 5203
imp 4461 5204
all 5205
spec 1165 589 1740
spec 5206 272 5207
spec 5173 117 5208
mp 5118 5209 1740
spec 5094 5 5210
spec 5052 1 5211
mp 4034 5212 1740
subst 5011 552 132 1740 5213
mp 4905 4981 5214
mp 4878 5215 1740
= 331 331
= 1418 2384
imp 5218 89
spec 5219 1 1740
refl 331
law 5221
mp 5217 5220 5222
intro 5223
subst 1277 331 17 5216 5224
mp 4854 1740 5225
intro 5226
gen 5227
mp 4036 4850 5228
intro 5229
dne 5230
mp 335 1740 5231
intro 5232
gen 5233
mp 136 1740 5234
intro 5235
dne 5236
intro 5237
intro 5238
intro 5239
gen 5240
gen 5241
gen 5242
gen 5243
gen 5244
mp 1222 4849 5245
intro 5246
+ 767 866
= 174 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 1105
all 5253
all 5254
+ 589 638
s 5256
* 5257 5
s 5258
= 1130 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 1128
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
imp 5272 89
imp 5255 5273
imp 5274 89
imp 5275 89
imp 252 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 2527 5284
all 5285
imp 1161 5286
all 5287
imp 256 1017
all 5289
all 5290
imp 5291 958
imp 5292 89
imp 5293 89
imp 252 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
+ 596 0
= 174 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 1017
all 5308
all 5309
s 4746
+ 5311 1
+ 272 0
s 5313
* 5314 5
s 5315
= 5312 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 4746
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
imp 5329 89
imp 5310 5330
imp 5331 89
imp 5332 89
imp 252 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5302 5341
all 5342
ind 1161
+ 767 0
= 174 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 1105
all 5350
all 5351
+ 589 0
s 5353
* 5354 5
s 5355
= 742 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 117
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
imp 5369 89
imp 5352 5370
imp 5371 89
imp 5372 89
imp 252 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
= 1 69
= 70 17
imp 256 1105
all 5384
all 5385
imp 5386 958
imp 5387 89
imp 5388 89
imp 252 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 970
spec 972 117 1740
spec 5398 1 5399
mp 5302 5400 1740
subst 2214 1 51 5401 2216
spec 53 5 1740
subst 5383 51 1 5402 5403
refl 59
law 5405
subst 5382 59 5 5404 5406
imp 588 1105
all 5408
all 5409
= 4195 4986
imp 5411 89
all 5412
imp 5413 89
+ 4991 272
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 5410 5423
imp 5424 89
imp 5425 89
imp 252 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
+ 17 0
+ 117 0
= 1 5436
add0 17
law 5438
refl 5435
law 5440
subst 5437 5435 17 5439 5441
subst 5434 17 5435 5442 1740
subst 5381 5 59 5407 5443
intro 5444
gen 5445
mp 5343 5344 5446
imp 2473 1255
all 5448
all 5449
imp 5450 2493
imp 5451 89
imp 5452 89
imp 252 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
* 1 589
= 5 5462
imp 5463 89
imp 4537 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5461 5469
imp 870 1517
all 5471
all 5472
imp 5473 986
imp 5474 89
imp 5475 89
imp 252 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
* 1 596
= 5 5485
imp 5486 89
imp 1882 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5484 5492
all 5493
spec 1058 132 1740
spec 5494 5 5495
spec 5470 1 5496
mp 2527 5497 1740
+ 800 1286
= 174 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 1255
all 5504
all 5505
* 589 132
s 5507
+ 5508 1
+ 596 640
s 5510
* 5511 5
s 5512
= 5509 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 5507
= 17 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5526 89
imp 5506 5527
imp 5528 89
imp 5529 89
imp 252 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
+ 1239 2627
= 174 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 1517
all 5544
all 5545
s 5248
* 5547 5
s 5548
= 742 5549
imp 5550 89
all 5551
imp 5552 89
* 1 5549
+ 5554 117
= 17 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5553 5560
imp 5561 89
imp 5562 89
imp 5546 5563
imp 5564 89
imp 5565 89
imp 252 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
* 331 272
* 2384 589
= 5576 1
* 117 2528
* 132 927
= 5579 1418
subst 1612 5 2528 1740 2297
refl 5578
law 5582
subst 5580 2528 5 5581 5583
* 1 874
= 1 5579
= 5579 1
* 1048 272
* 4763 1
* 5 1418
= 5589 5590
spec 86 1 1740
spec 85 117 5592
spec 5591 272 5593
= 5576 5462
spec 4782 1 4783
refl 5575
law 5597
subst 5595 331 1048 5596 5598
= 1 5576
* 2384 1
* 132 59
= 5601 5602
spec 4795 1 4796
spec 5603 272 5604
subst 5600 5575 5578 5605 5598
subst 5587 5575 5588 5599 5606
subst 5587 5588 5585 5594 5607
subst 5586 5578 5585 5608 5583
subst 5577 5588 5585 5594 5599
subst 5577 5585 5578 5609 5610
subst 5577 5578 153 5584 5611
imp 588 1517
all 5613
all 5614
* 4906 800
s 5616
+ 5617 1
= 5618 4986
imp 5619 89
all 5620
imp 5621 89
+ 4991 5616
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
imp 5630 89
imp 5615 5631
imp 5632 89
imp 5633 89
imp 252 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
s 138
+ 132 173
+ 272 117
s 5645
= 5646 1
+ 17 132
+ 51 5648
+ 272 376
= 1 5650
= 5650 1
+ 51 17
+ 132 5653
+ 51 117
+ 272 5655
= 5656 1
+ 51 138
+ 51 5645
= 5659 309
+ 1 272
= 1334 5661
spec 15 132 1740
spec 5662 17 5663
refl 5658
law 5665
subst 5660 138 5648 5664 5666
+ 272 309
+ 51 1334
= 5668 5669
+ 589 8
+ 5 1493
= 5671 5672
all 5673
spec 34 132 1740
spec 5674 51 5675
spec 5670 17 5676
subst 5657 5658 5649 5667 5677
= 5650 1334
= 376 1
+ 17 51
+ 1 117
= 118 5682
spec 15 17 1740
spec 5683 51 5684
+ 117 51
= 1 5686
= 5686 1
s 5435
s 5436
= 5690 198
refl 5689
law 5692
subst 5691 5435 17 5439 5693
addS 17 0
law 5695
subst 5688 5689 173 5694 5696
refl 5681
law 5698
subst 5687 5681 173 5697 5699
subst 5680 5681 5653 5685 5700
refl 5644
law 5702
subst 5679 173 5653 5701 5703
subst 5652 5654 5649 5678 5704
subst 5651 5644 5649 5705 5703
+ 5648 51
+ 117 272
+ 5708 51
= 5709 1
+ 51 132
+ 17 5711
+ 117 309
+ 51 118
= 5713 5714
+ 132 8
+ 5 133
= 5716 5717
all 5718
spec 34 17 1740
spec 5719 51 5720
spec 5715 132 5721
+ 132 51
+ 17 5723
+ 272 51
+ 117 5725
= 5726 118
spec 5662 51 5663
refl 5724
law 5729
subst 5727 5723 5711 5728 5730
+ 5708 1
+ 117 1334
= 5732 5733
+ 132 5
+ 5735 1
= 5736 5716
all 5737
spec 23 17 1740
spec 5738 132 5739
spec 5734 51 5740
subst 5710 5724 5712 5731 5741
subst 5710 5712 5649 5722 5742
s 5648
= 1 5709
+ 5648 0
s 5746
+ 5708 0
s 5748
= 5749 198
add0 5648
law 5751
refl 5747
law 5753
subst 5750 5746 5648 5752 5754
addS 5648 0
law 5756
subst 5710 5747 5744 5755 5757
refl 5707
law 5759
subst 5745 5707 5744 5758 5760
= 5646 198
refl 5643
law 5763
subst 5762 138 5648 5664 5764
subst 5647 5744 5707 5761 5765
subst 5647 5707 5649 5743 5766
subst 5647 5649 5644 5706 5767
+ 800 596
= 174 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 1255
all 5774
all 5775
+ 596 272
s 5777
* 5778 5
s 5779
= 4881 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 4879
= 17 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
imp 5793 89
imp 5776 5794
imp 5795 89
imp 5796 89
imp 252 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 1239 767
= 174 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 1517
all 5811
all 5812
s 1120
* 5814 5
s 5815
= 742 5816
imp 5817 89
all 5818
imp 5819 89
* 1 5816
+ 5821 117
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5820 5827
imp 5828 89
imp 5829 89
imp 5813 5830
imp 5831 89
imp 5832 89
imp 252 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
s 5806
= 174 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 1517
all 5847
all 5848
* 117 800
s 5850
+ 5851 1
s 5814
* 5853 5
s 5854
= 5852 5855
imp 5856 89
all 5857
imp 5858 89
* 1 5855
+ 5860 5850
= 17 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5859 5866
imp 5867 89
imp 5868 89
imp 5849 5869
imp 5870 89
imp 5871 89
imp 252 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5841 5880
imp 870 1868
all 5882
all 5883
= 4422 879
imp 5885 89
all 5886
imp 5887 89
+ 884 4420
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 5896 89
imp 5884 5897
imp 5898 89
imp 5899 89
imp 252 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 4069 5908
all 5909
spec 907 272 1740
spec 5910 138 5911
spec 5881 331 5912
= 5022 5816
imp 5914 89
all 5915
imp 5916 89
+ 5821 5020
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
imp 5925 89
imp 5813 5926
imp 5927 89
imp 5928 89
imp 252 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 4537 5937
spec 5938 1 1740
mp 1269 5939 1740
mp 5805 5913 5940
subst 5642 5643 5644 5768 5941
subst 5574 5575 153 5612 5942
intro 5943
mp 2529 1740 1740
intro 5945
intro 5946
mp 2531 1740 5947
intro 5948
dne 5949
mp 2529 5944 5950
intro 5951
mp 1269 1740 1740
intro 5953
intro 5954
mp 2531 1740 5955
intro 5956
dne 5957
mp 1269 5952 5958
intro 5959
mp 2532 5960 1740
mp 5538 1740 5961
intro 5962
gen 5963
mp 2534 5498 5964
intro 5965
dne 5966
intro 5967
gen 5968
intro 5969
gen 5970
mp 5288 5447 5971
intro 5972
gen 5973
gen 5974
gen 5975
mp 1166 5247 5976
intro 5977
= 639 2479
imp 5979 89
all 5980
imp 5981 89
+ 2484 132
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 89
imp 2476 5991
imp 5992 89
imp 5993 89
imp 252 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 2504 109
imp 6002 6003
all 6004
all 6005
imp 1087 6006
all 6007
= 639 239
imp 6009 89
all 6010
imp 6011 89
+ 244 132
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6012 6018
imp 6019 89
imp 6020 89
imp 2448 6021
imp 6022 89
imp 6023 89
imp 252 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 2459 109
imp 6032 6033
all 6034
all 6035
ind 1087
imp 5302 970
spec 972 17 1740
spec 6038 1 6039
mp 2459 6040 1740
subst 2214 1 51 6041 2216
spec 6038 5 6039
mp 6032 6043 1740
subst 2277 51 1 6042 6044
intro 6045
intro 6046
gen 6047
gen 6048
mp 6036 6037 6049
= 17 2505
imp 6051 89
imp 1806 6052
imp 6053 89
imp 6054 89
all 6055
imp 4157 1105
all 6057
all 6058
= 742 4165
imp 6060 89
all 6061
imp 6062 89
+ 4170 117
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 6059 6072
imp 6073 89
imp 6074 89
imp 252 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 1313 2530
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6083 6088
imp 870 1255
all 6090
all 6091
imp 6092 986
imp 6093 89
imp 6094 89
imp 252 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 1576 5464
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6103 6108
all 6109
spec 1058 117 1740
spec 6110 17 6111
spec 6089 5 6112
mp 6002 6113 1740
= 17 2528
imp 6115 89
imp 1313 6116
imp 6117 89
imp 6118 89
all 6119
= 639 4165
imp 6121 89
all 6122
imp 6123 89
+ 4170 132
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 89
imp 6059 6133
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
imp 4203 1255
all 6145
all 6146
= 742 4212
imp 6148 89
all 6149
imp 6150 89
+ 4217 117
= 17 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
imp 6159 89
imp 6147 6160
imp 6161 89
imp 6162 89
imp 252 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 4053 5464
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6171 6176
spec 5494 117 5495
spec 6177 5 6178
mp 6144 6179 1740
= 117 17
* 17 589
= 6182 1
mp 6115 1740 1740
intro 6184
intro 6185
mp 6117 1740 6186
intro 6187
dne 6188
subst 1792 17 2528 6189 2245
= 6182 5462
imp 1285 3873
imp 6192 89
imp 6193 89
imp 252 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
= 4195 2629
imp 6203 89
all 6204
imp 6205 89
+ 2634 272
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 89
imp 4042 6215
imp 6216 89
imp 6217 89
imp 252 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 4053 2277
imp 6226 6227
imp 4240 4948
imp 6229 89
imp 6230 89
imp 252 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 4251 109
imp 6239 6240
all 6241
spec 6242 5 1740
spec 6228 1 6243
= 117 273
imp 6245 89
imp 6202 6246
mp 6202 1740 1740
intro 6248
intro 6249
mp 6247 1740 6250
intro 6251
dne 6252
mp 6202 6244 6253
mp 1313 1740 1740
intro 6255
intro 6256
mp 6117 1740 6257
intro 6258
dne 6259
mp 1313 6254 6260
refl 273
law 6262
subst 6191 5 1 6261 6263
subst 6183 2528 17 6190 6264
mp 6245 1740 1740
intro 6266
intro 6267
mp 6247 1740 6268
intro 6269
dne 6270
subst 3051 273 17 6265 6271
mp 6181 1740 6272
intro 6273
gen 6274
mp 6120 6180 6275
intro 6276
dne 6277
mp 37 1740 6278
intro 6279
gen 6280
mp 6056 6114 6281
intro 6282
dne 6283
intro 6284
intro 6285
gen 6286
gen 6287
intro 6288
gen 6289
mp 6008 6050 6290
gen 6291
mp 1089 5978 6292
intro 6293
imp 6056 89
= 117 2528
imp 6296 89
imp 1313 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
* 640 17
s 6303
= 7 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 5
= 117 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
imp 6317 89
all 6318
= 272 264
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 262 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
all 6329
spec 413 5 1740
spec 6330 1 6331
spec 411 117 6332
= 132 5462
imp 6334 89
imp 4053 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
spec 6338 1 1740
= 132 245
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 243 6346
imp 6347 89
= 589 264
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 262 6353
imp 6354 89
= 589 1097
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 1096 6360
imp 6361 89
imp 6355 6362
imp 1170 6363
all 6364
all 6365
= 174 1175
imp 6367 89
all 6368
imp 6369 89
+ 1180 17
= 132 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 6366 6379
imp 6380 89
imp 6381 89
imp 6348 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
spec 1311 17 1740
* 51 17
s 6389
= 237 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 51
= 117 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
* 276 132
s 6404
= 1004 6405
imp 6406 89
all 6407
imp 6408 89
* 1 6405
+ 6410 1002
= 272 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6409 6416
imp 6417 89
imp 824 6418
imp 1001 6419
all 6420
all 6421
imp 6422 6318
imp 6423 89
imp 6424 89
imp 6403 6425
imp 6426 89
spec 6385 5 1740
mp 6403 1740 1740
= 742 2627
imp 6430 89
all 6431
imp 6432 89
= 7 461
imp 6434 89
all 6435
imp 6436 89
* 1 461
+ 6438 5
= 589 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
s 376
* 6447 272
s 6448
= 1092 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 1090
= 589 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6446 6462
imp 6433 6463
* 276 589
s 6465
= 1242 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 1240
= 596 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 605 6479
imp 4203 6480
all 6481
spec 6482 5 1740
spec 6464 1 6483
= 1846 1286
imp 6485 89
all 6486
imp 6487 89
= 742 767
imp 6489 89
all 6490
imp 6491 89
= 1916 5
imp 6493 89
all 6494
imp 6495 89
= 742 5
imp 6497 89
all 6498
imp 6499 89
imp 6496 6500
imp 6492 6501
= 639 17
imp 6503 89
all 6504
imp 6505 89
= 639 5
imp 6507 89
all 6508
imp 6509 89
imp 113 6510
imp 6506 6511
all 6512
spec 130 6 1740
spec 6513 589 6514
spec 6502 866 6515
mp 1001 6516 1740
spec 107 589 1740
mp 6488 6517 6518
mp 2473 6484 6519
mp 824 6520 1740
intro 6521
intro 6522
gen 6523
gen 6524
mp 6422 1740 6525
mp 6317 6526 1740
intro 6527
mp 6424 6429 6528
intro 6529
mp 6427 6428 6530
intro 6531
mp 6387 6388 6532
intro 6533
mp 1313 1740 6534
* 2477 17
s 6536
= 929 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 927
= 117 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
= 639 6537
imp 6551 89
all 6552
imp 6553 89
+ 6542 132
= 117 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
* 4163 117
s 6563
= 4195 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 272
= 132 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
= 7 6564
imp 6578 89
all 6579
imp 6580 89
+ 6569 5
= 132 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
imp 6589 3051
imp 6577 6590
* 4210 132
s 6592
= 174 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 17
= 272 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
= 7 6593
imp 6607 89
all 6608
imp 6609 89
+ 6598 5
= 272 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 109
imp 6606 6619
all 6620
= 174 461
imp 6622 89
all 6623
imp 6624 89
+ 6438 17
= 589 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6446 109
imp 6633 6634
all 6635
all 6636
= 596 539
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 537 6642
imp 6643 89
= 596 694
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 693 6649
imp 6650 89
imp 6651 109
imp 6644 6652
all 6653
all 6654
all 6655
spec 707 17 1740
spec 6656 5 6657
spec 6637 638 6658
spec 6621 117 6659
spec 6591 2528 6660
mp 6562 6661 1740
= 4195 640
imp 6663 89
all 6664
imp 6665 89
= 4255 866
imp 6667 89
all 6668
imp 6669 89
* 866 117
s 6671
= 7 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 5
= 132 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
= 837 6564
imp 6686 89
all 6687
imp 6688 89
+ 6569 835
= 132 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
imp 6685 6697
imp 6670 6698
imp 2473 6419
all 6700
spec 6701 132 1740
spec 6699 1 6702
spec 97 638 1740
mp 6666 6703 6704
mp 6317 6705 1740
mp 6550 6662 6706
mp 6296 6535 6707
intro 6708
mp 6299 6341 6709
intro 6710
mp 6340 1740 6711
intro 6712
gen 6713
mp 6319 6333 6714
intro 6715
dne 6716
intro 6717
mp 985 1740 1740
intro 6719
intro 6720
mp 987 1740 6721
intro 6722
dne 6723
mp 985 6718 6724
intro 6725
mp 873 1740 1740
intro 6727
intro 6728
mp 987 1740 6729
intro 6730
dne 6731
mp 873 6726 6732
intro 6733
mp 988 1740 1740
intro 6735
intro 6736
mp 990 1740 6737
intro 6738
dne 6739
mp 988 6734 6740
intro 6741
mp 252 1740 1740
intro 6743
intro 6744
mp 990 1740 6745
intro 6746
dne 6747
mp 252 6742 6748
intro 6749
mp 991 6750 1740
mp 6302 1740 6751
intro 6752
gen 6753
mp 993 1740 6754
intro 6755
dne 6756
mp 6295 1740 6757
intro 6758
gen 6759
mp 996 1740 6760
intro 6761
dne 6762
intro 6763
gen 6764
gen 6765
gen 6766
mp 1059 6294 6767
intro 6768
= 5 51
= 639 6390
imp 6771 89
all 6772
imp 6773 89
+ 6395 132
= 117 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6774 6780
imp 6781 89
= 7 6390
imp 6783 89
all 6784
imp 6785 89
+ 6395 5
= 117 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6786 6792
imp 6793 89
= 117 1
imp 6794 6795
imp 6782 6796
* 51 117
s 6798
= 174 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 17
= 132 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
= 7 6799
imp 6813 89
all 6814
imp 6815 89
+ 6804 5
= 132 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6824 109
imp 6812 6825
all 6826
= 589 539
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 537 6832
imp 6833 89
= 589 694
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 693 6839
imp 6840 89
imp 6841 109
imp 6834 6842
all 6843
all 6844
all 6845
spec 707 5 1740
spec 6846 1 6847
spec 705 0 6848
spec 6827 17 6849
spec 6797 51 6850
mp 957 6851 1740
mp 252 6852 1740
intro 6853
mp 957 1740 1740
intro 6855
intro 6856
mp 959 1740 6857
intro 6858
dne 6859
mp 957 6854 6860
intro 6861
mp 945 1740 1740
intro 6863
intro 6864
mp 959 1740 6865
intro 6866
dne 6867
mp 945 6862 6868
intro 6869
mp 960 1740 1740
intro 6871
intro 6872
mp 962 1740 6873
intro 6874
dne 6875
mp 960 6870 6876
intro 6877
mp 962 1740 6745
intro 6879
dne 6880
mp 252 6878 6881
intro 6882
mp 963 6883 1740
mp 2236 1740 6884
intro 6885
gen 6886
mp 965 1740 6887
intro 6888
dne 6889
mp 6770 1740 6890
intro 6891
gen 6892
mp 968 1740 6893
intro 6894
dne 6895
intro 6896
gen 6897
gen 6898
mp 973 6769 6899
intro 6900
= 1273 117
imp 6902 89
all 6903
imp 6904 89
= 5602 17
spec 6903 59 1740
* 272 69
= 6908 1
* 4803 5
= 6910 1
= 6910 64
refl 5601
law 6913
subst 6912 2384 117 1740 6914
subst 6911 331 17 1740 6915
= 1 6910
* 4803 1
* 272 70
= 6918 6919
* 589 5
* 6921 1
* 589 59
= 6922 6923
all 6924
spec 86 132 1740
spec 6925 5 6926
spec 6920 1 6927
subst 6917 5601 5602 6928 6914
subst 6909 5601 17 6916 6929
mp 6906 6907 6930
intro 6931
mp 6905 1740 6932
intro 6933
gen 6934
mp 334 1740 6935
intro 6936
dne 6937
mp 4548 1740 6938
intro 6939
gen 6940
mp 334 1740 6941
intro 6942
dne 6943
intro 6944
intro 6945
gen 6946
gen 6947
gen 6948
mp 926 6901 6949
intro 6950
imp 997 89
all 6952
imp 6953 89
imp 911 6954
all 6955
imp 969 89
all 6957
imp 6958 89
ind 911
spec 6957 51 1740
spec 307 1 1740
mp 307 6961 6962
intro 6963
mp 6959 6960 6964
imp 2504 89
all 6966
imp 6967 89
spec 6966 1369 1740
* 117 589
s 6970
+ 6971 1
= 6972 2479
imp 6973 89
all 6974
imp 6975 89
+ 2484 6970
= 17 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6976 6982
imp 6983 89
imp 6984 89
imp 2476 6985
imp 6986 89
imp 6987 89
imp 252 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 1047 6996
* 117 596
s 6998
+ 6999 1
= 7000 879
imp 7001 89
all 7002
imp 7003 89
+ 884 6998
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 2516 7013
imp 7014 89
imp 7015 89
imp 252 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 1119 7024
all 7025
spec 907 17 1740
spec 7026 5 7027
spec 6997 1 7028
mp 865 7029 1740
mp 904 6969 7030
intro 7031
mp 6968 1740 7032
intro 7033
gen 7034
mp 910 1740 7035
intro 7036
dne 7037
intro 7038
gen 7039
mp 6956 6965 7040
gen 7041
mp 913 6951 7042
intro 7043
* 132 589
s 7045
+ 7046 1
= 7047 2479
imp 7048 89
all 7049
imp 7050 89
+ 2484 7045
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7051 7057
imp 7058 89
imp 7059 89
imp 2476 7060
imp 7061 89
imp 7062 89
imp 252 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
* 272 596
s 7072
+ 7073 1
= 7074 4165
imp 7075 89
all 7076
imp 7077 89
+ 4170 7072
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 6059 7087
imp 7088 89
imp 7089 89
imp 252 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
= 7 458
imp 7099 89
all 7100
imp 7101 89
* 1 458
+ 7103 5
= 589 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 271
imp 4157 7112
all 7113
all 7114
imp 7115 89
imp 7086 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 605 271
imp 4203 7124
all 7125
all 7126
imp 7127 89
imp 6159 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
= 800 769
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 766 7141
imp 7142 89
imp 7143 271
imp 760 7144
all 7145
all 7146
imp 7147 89
imp 756 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
all 7156
all 7157
spec 792 5 1740
spec 7158 1 7159
spec 790 376 7160
spec 7136 4748 7161
* 589 767
s 7163
+ 7164 1
= 7165 4212
imp 7166 89
all 7167
imp 7168 89
+ 4217 7163
= 17 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
imp 7177 89
imp 6147 7178
imp 7179 89
imp 7180 89
imp 252 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 4263 1517
all 7190
all 7191
* 596 800
s 7193
+ 7194 1
= 7195 4269
imp 7196 89
all 7197
imp 7198 89
+ 4274 7193
= 17 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
imp 7207 89
imp 7192 7208
imp 7209 89
imp 7210 89
imp 252 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
= 117 245
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 243 7224
imp 7225 89
= 272 1247
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 1246 7231
imp 7232 89
imp 6326 7233
imp 4203 7234
all 7235
all 7236
= 117 7170
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7169 7242
imp 7243 89
imp 7244 89
imp 7237 7245
imp 7246 89
imp 7247 89
imp 7226 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
spec 7217 5 1740
spec 7251 1 1740
= 237 6799
imp 7256 89
all 7257
imp 7258 89
+ 6804 51
= 132 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7259 7265
imp 7266 89
= 309 866
imp 7268 89
all 7269
imp 7270 89
= 309 1286
imp 7272 89
all 7273
imp 7274 89
* 51 132
s 7276
= 7 7277
imp 7278 89
all 7279
imp 7280 89
* 1 7277
+ 7282 5
= 272 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7281 7288
imp 7289 89
imp 7290 6794
imp 7275 7291
spec 7114 0 1740
spec 7292 51 7293
spec 313 272 1740
mp 7271 7294 7295
mp 7267 7296 1740
mp 252 1740 7297
= 5 596
imp 7299 89
* 276 272
s 7301
= 1092 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 1090
= 589 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
+ 276 1
= 7316 2627
imp 7317 89
all 7318
imp 7319 89
+ 6447 1
= 7321 3098
imp 7322 89
all 7323
imp 7324 89
* 6447 589
s 7326
= 7 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 5
= 596 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
* 6447 132
s 7341
= 7 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 5
= 272 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
imp 7340 7355
imp 7325 7356
* 1 767
imp 776 7111
imp 4263 7359
all 7360
spec 7361 6 1740
spec 7357 7358 7362
= 7321 6
imp 7364 89
all 7365
imp 7366 89
imp 6500 7367
spec 180 6 1740
spec 7368 596 7369
mp 1170 7370 1740
mp 7320 7363 7371
= 742 800
imp 7373 89
all 7374
imp 7375 89
* 376 589
s 7377
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 596 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
= 1242 7327
imp 7392 89
all 7393
imp 7394 89
+ 7332 1240
= 596 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7391 7403
imp 7376 7404
* 276 596
s 7406
= 1504 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 1502
= 767 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 776 7420
imp 2623 7421
all 7422
spec 7423 5 1740
spec 7405 1 7424
mp 1170 7425 1740
all 7361
imp 4322 810
all 7428
all 7429
= 742 3098
imp 7431 89
all 7432
imp 7433 89
imp 701 7391
imp 7434 7435
imp 7430 7436
s 1852
= 174 7438
imp 7439 89
all 7440
imp 7441 89
* 173 800
s 7443
= 7 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 5
= 1239 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
imp 7457 776
imp 7442 7458
all 7459
all 7460
imp 7111 776
imp 4263 7462
imp 7461 7463
all 7464
* 173 1239
s 7466
= 7 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 5
= 1501 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
imp 7480 809
imp 588 7481
all 7482
all 7483
imp 605 809
imp 817 7485
imp 7484 7486
all 7487
all 7488
* 173 1501
s 7490
= 7 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 5
= 1852 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
= 1239 598
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 595 7509
imp 7510 89
imp 7504 7511
imp 588 7512
all 7513
all 7514
= 767 720
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 718 7520
imp 7521 89
imp 7522 7457
imp 817 7523
imp 7515 7524
all 7525
all 7526
all 7527
* 173 1852
s 7529
= 7 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 5
= 1924 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 605
imp 588 7544
all 7545
all 7546
imp 824 7480
imp 817 7548
imp 7547 7549
all 7550
all 7551
all 7552
all 7553
= 2013 802
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 799 7559
imp 7560 89
imp 7561 605
imp 588 7562
all 7563
all 7564
= 1852 598
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 595 7570
imp 7571 89
imp 824 7572
imp 817 7573
imp 7565 7574
all 7575
all 7576
all 7577
all 7578
all 7579
spec 833 272 1740
spec 7580 132 7581
spec 7554 117 7582
spec 7528 17 7583
spec 7489 1286 7584
spec 7465 5 7585
spec 7437 1 7586
mp 7427 7587 1740
mp 4157 7588 1740
mp 271 7589 1740
mp 7111 7426 7590
mp 7315 7372 7591
intro 7592
= 25 767
imp 7594 89
all 7595
imp 7596 89
imp 2277 89
imp 7598 6500
imp 126 7599
spec 215 5 1740
spec 7600 596 7601
= 742 6
imp 7603 89
all 7604
imp 7605 89
imp 7606 126
spec 345 5 1740
spec 7607 596 7608
mp 4157 7609 1740
mp 7597 7602 7610
mp 7300 7611 1740
mp 1170 7593 7612
mp 1104 1740 7613
intro 7614
* 17 1239
s 7616
+ 7617 1
s 6
* 7619 132
s 7620
= 7618 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 7616
= 272 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
subst 1612 5 596 1740 2297
* 4326 132
s 7636
= 1242 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 1240
= 272 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
* 2627 117
s 7651
= 7 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 5
= 132 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
= 4313 7652
imp 7666 89
all 7667
imp 7668 89
+ 7657 596
= 132 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
+ 2627 1
* 3098 132
s 7679
= 7678 7680
imp 7681 89
all 7682
imp 7683 89
* 1 7680
+ 7685 767
= 272 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
= 7 7680
imp 7694 89
all 7695
imp 7696 89
+ 7685 5
= 272 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
= 596 1
imp 7705 7706
imp 7693 7707
* 3155 272
s 7709
= 174 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 589 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 7 7710
imp 7724 89
all 7725
imp 7726 89
+ 7715 5
= 589 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 109
imp 7723 7736
all 7737
= 174 7378
imp 7739 89
all 7740
imp 7741 89
+ 7383 17
= 596 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7742 7748
imp 7749 89
imp 7391 109
imp 7750 7751
all 7752
all 7753
= 767 539
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 537 7759
imp 7760 89
= 767 694
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 693 7766
imp 7767 89
imp 7768 109
imp 7761 7769
all 7770
all 7771
all 7772
spec 707 117 1740
spec 7773 17 7774
spec 7754 596 7775
spec 7738 589 7776
spec 7708 1 7777
* 2627 272
s 7779
= 4313 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 596
= 589 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
= 7678 2627
imp 7794 89
all 7795
imp 7796 89
+ 3098 1
= 7798 3098
imp 7799 89
all 7800
imp 7801 89
* 3098 589
s 7803
= 7 7804
imp 7805 89
all 7806
imp 7807 89
* 1 7804
+ 7809 5
= 596 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
imp 7817 7705
imp 7802 7818
spec 7361 596 1740
spec 7819 589 7820
spec 97 1286 1740
mp 7797 7821 7822
mp 7793 7823 1740
mp 7677 7778 7824
= 174 502
imp 7826 89
all 7827
imp 7828 89
* 1 502
+ 7830 17
= 272 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
subst 7838 5 596 1740 1740
mp 7665 7825 7839
subst 7650 589 1 7840 1740
subst 7634 596 5 7635 7841
mp 1104 1740 7842
intro 7843
mp 7300 7615 7844
intro 7845
dne 7846
intro 7847
intro 7848
gen 7849
gen 7850
mp 6059 1740 7851
mp 7086 7852 1740
intro 7853
mp 7089 7298 7854
intro 7855
mp 7092 7255 7856
intro 7857
mp 7253 7254 7858
intro 7859
intro 7860
mp 7115 1740 1740
intro 7862
intro 7863
mp 7117 1740 7864
intro 7865
dne 7866
mp 7115 7861 7867
intro 7868
mp 7086 1740 1740
intro 7870
intro 7871
mp 7117 1740 7872
intro 7873
dne 7874
mp 7086 7869 7875
intro 7876
mp 7118 7877 1740
mp 7219 1740 7878
intro 7879
gen 7880
mp 7120 1740 7881
intro 7882
dne 7883
mp 7189 1740 7884
intro 7885
gen 7886
mp 7123 7162 7887
intro 7888
dne 7889
intro 7890
mp 756 1740 1740
intro 7892
intro 7893
mp 855 1740 7894
intro 7895
dne 7896
mp 756 7891 7897
intro 7898
mp 853 1740 1740
intro 7900
intro 7901
mp 855 1740 7902
intro 7903
dne 7904
mp 853 7899 7905
intro 7906
mp 856 1740 1740
intro 7908
intro 7909
mp 858 1740 7910
intro 7911
dne 7912
mp 856 7907 7913
intro 7914
mp 858 1740 6745
intro 7916
dne 7917
mp 252 7915 7918
intro 7919
mp 859 7920 1740
mp 7098 1740 7921
intro 7922
gen 7923
mp 861 1740 7924
intro 7925
dne 7926
mp 7071 1740 7927
intro 7928
gen 7929
mp 864 1740 7930
intro 7931
dne 7932
intro 7933
gen 7934
gen 7935
gen 7936
mp 908 7044 7937
intro 7938
* 376 596
s 7940
= 7 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 5
= 767 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
imp 7954 89
all 7955
imp 809 89
all 7957
imp 7958 89
= 1239 264
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 262 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
all 7969
spec 413 589 1740
spec 7970 272 7971
spec 7959 5 7972
= 174 7941
imp 7974 89
all 7975
imp 7976 89
+ 7946 17
= 767 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
* 638 767
s 7986
= 7 7987
imp 7988 89
all 7989
imp 7990 89
* 1 7987
+ 7992 5
= 800 7993
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7991 7998
imp 7999 89
* 638 589
s 8001
= 174 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 17
= 596 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
= 7 8002
imp 8016 89
all 8017
imp 8018 89
+ 8007 5
= 596 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 109
imp 8015 8028
* 640 596
s 8030
= 174 8031
imp 8032 89
all 8033
imp 8034 89
* 1 8031
+ 8036 17
= 767 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8035 8042
imp 8043 89
= 7 8031
imp 8045 89
all 8046
imp 8047 89
+ 8036 5
= 767 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 8056 109
imp 8044 8057
all 8058
* 376 767
s 8060
= 174 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 17
= 800 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
= 7 8061
imp 8075 89
all 8076
imp 8077 89
+ 8066 5
= 800 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 109
imp 8074 8087
all 8088
all 8089
= 1239 539
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 537 8095
imp 8096 89
= 1239 694
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 693 8102
imp 8103 89
imp 8104 109
imp 8097 8105
all 8106
all 8107
all 8108
spec 707 272 1740
spec 8109 132 8110
spec 8090 17 8111
spec 8059 1 8112
spec 8029 5 8113
= 742 132
imp 8115 89
all 8116
imp 8117 89
= 639 272
imp 8119 89
all 8120
imp 8121 89
imp 8000 8027
imp 8122 8123
imp 760 7458
all 8125
spec 8126 17 1740
spec 8124 1 8127
mp 8118 8128 1740
mp 7954 8129 1740
mp 6446 8114 8130
mp 6633 8131 1740
subst 8000 1 5 8132 1740
mp 7985 1740 8133
intro 8134
gen 8135
mp 7956 7973 8136
intro 8137
dne 8138
intro 8139
intro 8140
intro 8141
gen 8142
gen 8143
gen 8144
gen 8145
gen 8146
gen 8147
gen 8148
mp 834 7939 8149
intro 8150
imp 441 361
imp 322 8152
all 8153
+ 272 17
+ 8155 1
= 8156 5
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
imp 8163 89
imp 322 8164
imp 8165 89
imp 8166 89
all 8167
+ 589 117
+ 8169 1
= 8170 5
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 364 8175
imp 8176 89
imp 8177 89
imp 322 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
spec 374 118 1740
spec 8183 5 8184
imp 809 271
imp 1001 8186
all 8187
all 8188
imp 8189 89
imp 1071 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 776 727
imp 760 8199
all 8200
all 8201
imp 8202 89
all 8203
imp 3050 361
imp 322 8205
all 8206
= 1493 5
imp 8208 89
all 8209
imp 8210 89
imp 809 727
imp 1001 8212
all 8213
all 8214
imp 8215 89
all 8216
imp 8217 89
imp 8211 8218
imp 8207 8219
imp 322 8220
imp 7457 727
imp 588 8222
all 8223
all 8224
imp 8225 89
all 8226
imp 8227 89
imp 3224 8228
imp 364 8229
imp 322 8230
all 8231
= 1501 598
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 595 8237
imp 8238 89
imp 8239 727
imp 588 8240
all 8241
all 8242
imp 8243 89
all 8244
imp 8245 89
imp 6496 8246
imp 364 8247
imp 322 8248
all 8249
all 8250
spec 740 132 1740
spec 8251 117 8252
spec 8232 17 8253
spec 8221 1 8254
mp 322 8255 1740
mp 8154 8256 1740
= 1334 8155
imp 8258 89
all 8259
imp 8260 89
= 1493 8169
imp 8262 89
all 8263
imp 8264 89
imp 8174 8211
imp 8265 8266
imp 113 3224
imp 3188 8268
all 8269
spec 130 132 1740
spec 8270 5735 8271
spec 8267 1 8272
= 5735 5735
spec 8259 5 1740
refl 5735
law 8276
mp 8274 8275 8277
intro 8278
mp 8261 8273 8279
mp 8160 8280 1740
mp 2377 8257 8281
= 4195 1175
imp 8283 89
all 8284
imp 8285 89
+ 1180 272
= 17 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 7457 271
imp 1170 8295
all 8296
all 8297
imp 8298 89
imp 8294 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
* 640 117
s 8308
= 639 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 132
= 5 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
= 132 7104
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 7102 8327
imp 8328 89
= 117 7104
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 7102 8334
imp 8335 89
imp 8329 8336
imp 1001 8337
all 8338
all 8339
imp 8340 89
imp 8322 8341
imp 8342 89
imp 8343 89
all 8344
imp 3050 493
imp 322 8346
all 8347
= 8 589
imp 8349 89
all 8350
imp 8351 89
imp 8352 574
imp 322 8353
all 8354
* 866 132
s 8356
= 174 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 17
= 5 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
= 272 598
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 595 8375
imp 8376 89
imp 8377 612
imp 1170 8378
all 8379
all 8380
imp 8381 89
imp 8370 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 357 8387
imp 8355 8388
imp 570 8389
imp 357 445
imp 322 8391
all 8392
= 5 6626
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 6625 8398
imp 8399 89
= 589 769
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 766 8405
imp 8406 89
= 117 769
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 766 8412
imp 8413 89
imp 8407 8414
imp 588 8415
all 8416
all 8417
imp 8418 89
imp 8400 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 441 8424
imp 8393 8425
imp 437 8426
all 8427
spec 628 1 1740
spec 627 5 8429
spec 8428 117 8430
spec 8390 17 8431
mp 318 8432 1740
mp 8348 8433 1740
= 8170 17
imp 8435 89
all 8436
imp 8437 89
= 118 8169
imp 8439 89
all 8440
imp 8441 89
+ 596 132
= 133 8443
imp 8444 89
all 8445
imp 8446 89
+ 8443 1
= 8448 5
imp 8449 89
all 8450
imp 8451 89
imp 8452 712
imp 8447 8453
spec 2380 8155 2381
spec 8454 5 8455
+ 17 272
= 8457 8155
spec 8440 272 1740
spec 5683 272 5684
mp 8458 8459 8460
intro 8461
mp 8442 8456 8462
mp 8438 8463 1740
mp 122 8434 8464
= 4255 1288
imp 8466 89
all 8467
imp 8468 89
+ 1293 589
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 7480 271
imp 1282 8478
all 8479
all 8480
imp 8481 89
imp 8477 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
spec 8488 1 1740
imp 809 8336
imp 1001 8492
all 8493
all 8494
imp 8495 89
imp 8322 8496
imp 8497 89
spec 8302 17 1740
mp 8322 1740 1740
= 272 7384
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 7382 8505
imp 8506 89
= 132 7384
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 7382 8512
imp 8513 89
imp 8507 8514
imp 6492 8515
= 272 769
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 766 8521
imp 8522 89
imp 8407 8523
imp 1282 8524
all 8525
spec 8526 5 1740
spec 8516 1 8527
mp 1001 8528 1740
* 376 800
s 8530
= 7 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 5
= 1239 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 8507
imp 6492 8545
imp 7480 8407
imp 1282 8547
all 8548
spec 8549 5 1740
spec 8546 1 8550
mp 1001 8551 1740
mp 809 8552 1740
mp 8329 8529 8553
intro 8554
intro 8555
gen 8556
gen 8557
mp 8495 8500 8558
intro 8559
mp 8498 8499 8560
intro 8561
mp 8304 8491 8562
intro 8563
intro 8564
mp 8340 1740 1740
intro 8566
intro 8567
mp 8342 1740 8568
intro 8569
dne 8570
mp 8340 8565 8571
intro 8572
intro 8500
intro 8574
mp 8342 1740 8575
intro 8576
dne 8577
mp 8322 8573 8578
intro 8579
mp 8343 8580 1740
mp 8490 1740 8581
intro 8582
gen 8583
mp 8345 8465 8584
intro 8585
dne 8586
mp 8307 1740 8587
intro 8588
gen 8589
mp 8204 8282 8590
intro 8591
dne 8592
intro 8593
mp 8160 1740 1740
intro 8595
intro 8596
mp 8162 1740 8597
intro 8598
dne 8599
mp 8160 8594 8600
intro 8601
mp 8154 1740 1740
intro 8603
intro 8604
mp 8162 1740 8605
intro 8606
dne 8607
mp 8154 8602 8608
intro 8609
mp 8163 1740 1740
intro 8611
intro 8612
mp 8165 1740 8613
intro 8614
dne 8615
mp 8163 8610 8616
intro 8617
mp 322 1740 1740
intro 8619
intro 8620
mp 8165 1740 8621
intro 8622
dne 8623
mp 322 8618 8624
intro 8625
mp 8166 8626 1740
mp 8198 1740 8627
intro 8628
gen 8629
mp 8168 8185 8630
intro 8631
dne 8632
gen 8633
gen 8634
gen 8635
gen 8636
mp 793 8151 8637
intro 8638
= 174 132
imp 8640 89
all 8641
imp 8642 89
imp 776 8336
imp 8643 8644
all 8645
all 8646
imp 8647 89
all 8648
imp 8649 89
imp 357 8650
all 8651
= 25 17
imp 8653 89
all 8654
imp 8655 89
spec 8651 5 1740
spec 97 5 1740
mp 8656 8657 8658
intro 8659
= 174 638
imp 8661 89
all 8662
imp 8663 89
imp 8664 8644
all 8665
all 8666
imp 8667 89
all 8668
imp 8669 89
imp 500 8670
imp 8651 8671
all 8672
= 2 17
imp 8674 89
all 8675
imp 8676 89
imp 256 728
all 8678
all 8679
imp 8680 89
all 8681
imp 8682 89
imp 8677 8683
ind 8651
= 0 264
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 262 8690
imp 8691 89
imp 7111 8692
imp 256 8693
all 8694
all 8695
spec 8681 0 1740
= 174 17
imp 8698 89
all 8699
imp 8700 89
spec 186 5 1740
= 742 0
imp 8703 89
all 8704
imp 8705 89
imp 102 6500
imp 8706 8707
spec 6513 0 6514
spec 8708 5 8709
mp 256 8710 1740
spec 102 5 1740
mp 8677 8711 8712
mp 8701 8702 8713
intro 8714
dne 8715
intro 8716
intro 8717
gen 8718
gen 8719
mp 8696 8697 8720
intro 8721
intro 8722
mp 8684 8685 8723
mp 357 1740 1740
= 174 640
imp 8726 89
all 8727
imp 8728 89
imp 809 612
imp 8729 8730
all 8731
all 8732
imp 8733 89
all 8734
imp 8735 89
imp 7391 89
all 8737
imp 776 89
all 8739
imp 8740 89
= 800 264
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 262 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
all 8751
spec 413 272 1740
spec 8752 132 8753
spec 8741 5 8754
imp 7457 8414
imp 870 8756
all 8757
all 8758
imp 8759 89
all 8760
imp 8761 89
* 638 272
s 8763
= 174 8764
imp 8765 89
all 8766
imp 8767 89
* 1 8764
+ 8769 17
= 5 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
imp 8523 8414
imp 760 8778
all 8779
all 8780
imp 8781 89
imp 8777 8782
imp 8783 89
imp 8784 89
all 8785
= 309 272
imp 8787 89
all 8788
imp 8789 89
imp 3050 3059
imp 322 8791
all 8792
* 640 589
s 8794
= 174 8795
imp 8796 89
all 8797
imp 8798 89
* 1 8795
+ 8800 17
= 5 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8799 8806
imp 8807 89
= 589 802
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 799 8813
imp 8814 89
= 117 802
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 799 8820
imp 8821 89
imp 8815 8822
imp 1001 8823
all 8824
all 8825
imp 8826 89
imp 8808 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 3050 8832
imp 8793 8833
imp 8790 8834
= 309 589
imp 8836 89
all 8837
imp 8838 89
imp 357 3073
imp 322 8840
all 8841
= 5 7978
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 7977 8847
imp 8848 89
= 596 7450
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 7448 8854
imp 8855 89
= 117 7450
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 7448 8861
imp 8862 89
imp 8856 8863
imp 588 8864
all 8865
all 8866
imp 8867 89
imp 8849 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8352 8873
imp 8842 8874
imp 8839 8875
all 8876
= 767 598
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 595 8882
imp 8883 89
imp 8884 612
imp 588 8885
all 8886
all 8887
imp 8888 89
imp 584 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 357 8894
imp 577 8895
imp 570 8896
all 8897
all 8898
spec 628 5 1740
spec 8899 117 8900
spec 8877 17 8901
spec 8835 1 8902
mp 437 8903 1740
= 8 596
imp 8905 89
all 8906
imp 8907 89
imp 8908 3059
imp 322 8909
spec 8910 1 1740
mp 322 8911 1740
= 133 589
imp 8913 89
all 8914
imp 8915 89
= 25 272
imp 8917 89
all 8918
imp 8919 89
imp 2377 113
imp 8920 8921
spec 130 1 1740
spec 129 117 8923
spec 8922 272 8924
mp 441 8925 1740
mp 8916 8926 1740
mp 8352 8912 8927
intro 8928
intro 8929
gen 8930
mp 448 8904 8931
= 1846 132
imp 8933 89
all 8934
imp 8935 89
imp 6496 113
imp 7597 8937
spec 129 589 8923
spec 8938 117 8939
* 638 596
s 8941
= 7 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 5
= 767 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
= 8 767
imp 8956 89
all 8957
imp 8958 89
imp 8955 8959
= 8 800
imp 8961 89
all 8962
imp 8963 89
imp 809 8964
all 8965
= 8 1239
imp 8967 89
all 8968
imp 8969 89
imp 7966 8970
all 8971
all 8972
spec 633 589 1740
spec 8973 272 8974
spec 8966 17 8975
spec 8960 1 8976
mp 7391 8977 1740
mp 8908 8940 8978
mp 8936 8979 1740
mp 441 8932 8980
imp 7480 8822
imp 2473 8982
all 8983
all 8984
imp 8985 89
all 8986
imp 8987 89
spec 8986 1 1740
= 5 272
imp 8990 89
= 742 596
imp 8992 89
all 8993
imp 8994 89
= 589 8079
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8078 9000
imp 9001 89
= 132 8079
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 8078 9007
imp 9008 89
imp 9002 9009
imp 8995 9010
= 272 7450
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 7448 9016
imp 9017 89
imp 8856 9018
imp 1170 9019
all 9020
spec 9021 5 1740
spec 9011 1 9022
mp 760 9023 1740
* 376 1239
s 9025
= 7 9026
imp 9027 89
all 9028
imp 9029 89
* 1 9026
+ 9031 5
= 1501 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9030 9037
imp 9038 89
imp 9039 9002
imp 8995 9040
imp 7504 8856
imp 1170 9042
all 9043
spec 9044 5 1740
spec 9041 1 9045
mp 760 9046 1740
mp 7457 9047 1740
mp 8523 9024 9048
intro 9049
= 25 589
imp 9051 89
all 9052
imp 9053 89
spec 7600 272 7601
spec 7607 272 7608
mp 870 9056 1740
mp 9054 9055 9057
mp 8991 9058 1740
mp 760 9050 9059
mp 8414 1740 9060
intro 9061
* 6 767
s 9063
= 174 9064
imp 9065 89
all 9066
imp 9067 89
* 1 9064
+ 9069 17
= 132 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9068 9075
imp 9076 89
subst 1612 5 272 1740 2297
* 866 800
s 9079
= 7 9080
imp 9081 89
all 9082
imp 9083 89
* 1 9080
+ 9085 5
= 1239 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9084 9091
imp 9092 89
* 1286 767
s 9094
= 7 9095
imp 9096 89
all 9097
imp 9098 89
* 1 9095
+ 9100 5
= 132 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9099 9106
imp 9107 89
= 639 9080
imp 9109 89
all 9110
imp 9111 89
+ 9085 132
= 1239 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
* 1286 1239
s 9121
= 4195 9122
imp 9123 89
all 9124
imp 9125 89
* 1 9122
+ 9127 272
= 1501 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9126 9133
imp 9134 89
= 7 9122
imp 9136 89
all 9137
imp 9138 89
+ 9127 5
= 1501 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
imp 9147 3051
imp 9135 9148
* 2627 1501
s 9150
= 174 9151
imp 9152 89
all 9153
imp 9154 89
* 1 9151
+ 9156 17
= 1852 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9155 9162
imp 9163 89
= 7 9151
imp 9165 89
all 9166
imp 9167 89
+ 9156 5
= 1852 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9168 9174
imp 9175 89
imp 9176 109
imp 9164 9177
all 9178
* 376 1852
s 9180
= 174 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 17
= 1924 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
= 7 9181
imp 9195 89
all 9196
imp 9197 89
+ 9186 5
= 1924 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9198 9204
imp 9205 89
imp 9206 109
imp 9194 9207
all 9208
all 9209
= 2013 539
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 537 9215
imp 9216 89
= 2013 694
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 693 9222
imp 9223 89
imp 9224 109
imp 9217 9225
all 9226
all 9227
all 9228
spec 707 800 1740
spec 9229 767 9230
spec 9210 272 9231
spec 9179 117 9232
spec 9149 1 9233
mp 9120 9234 1740
mp 9093 9235 1740
subst 9108 117 1 9236 1740
intro 9237
* 6 1239
s 9239
= 174 9240
imp 9241 89
all 9242
imp 9243 89
* 1 9240
+ 9245 17
= 1501 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9244 9251
imp 9252 89
= 1 589
refl 272
law 9255
subst 9254 272 5 9078 9256
subst 9253 5 272 9257 1740
mp 9093 9238 9258
subst 9077 272 5 9078 9259
mp 8414 1740 9260
intro 9261
mp 8991 9062 9262
intro 9263
dne 9264
intro 9265
intro 9266
gen 9267
gen 9268
mp 8759 8989 9269
intro 9270
intro 9271
mp 8781 1740 1740
intro 9273
intro 9274
mp 8783 1740 9275
intro 9276
dne 9277
mp 8781 9272 9278
intro 9279
mp 8777 1740 1740
intro 9281
intro 9282
mp 8783 1740 9283
intro 9284
dne 9285
mp 8777 9280 9286
intro 9287
mp 8784 9288 1740
mp 8988 1740 9289
intro 9290
gen 9291
mp 8786 8981 9292
intro 9293
dne 9294
mp 8762 1740 9295
intro 9296
gen 9297
mp 8738 8755 9298
intro 9299
dne 9300
mp 8736 1740 9301
intro 9302
gen 9303
mp 8649 8725 9304
intro 9305
dne 9306
intro 9307
= 25 173
imp 9309 89
all 9310
imp 9311 89
imp 191 113
imp 9312 9313
spec 129 198 8923
spec 9314 17 9315
spec 107 1 1740
mp 107 9316 9317
mp 500 9318 1740
mp 357 9308 9319
intro 9320
intro 9321
gen 9322
mp 8673 8724 9323
mp 8652 8660 9324
intro 9325
intro 9326
intro 9327
gen 9328
gen 9329
gen 9330
gen 9331
mp 741 8639 9332
intro 9333
+ 547 5
= 9335 272
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 693 9340
imp 9341 89
+ 547 17
= 9343 272
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 537 9348
imp 9349 89
= 742 8764
imp 9351 89
all 9352
imp 9353 89
* 8764 1
+ 9355 117
= 9356 589
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
= 7 8764
imp 9364 89
all 9365
imp 9366 89
+ 9355 5
= 9368 589
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 9375 2277
imp 9363 9376
* 8795 1
+ 9378 17
= 9379 596
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 8799 9384
imp 9385 89
= 7 8795
imp 9387 89
all 9388
imp 9389 89
+ 9378 5
= 9391 596
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9390 9396
imp 9397 89
imp 9398 109
imp 9386 9399
all 9400
= 664 767
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 663 9406
imp 9407 89
= 382 767
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 380 9413
imp 9414 89
imp 9415 109
imp 9408 9416
all 9417
all 9418
spec 683 132 1740
spec 9419 257 9420
spec 9401 5 9421
spec 9377 1 9422
+ 8769 5
= 589 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9367 9429
imp 9430 89
imp 9431 9375
* 591 1
+ 9433 5
= 9434 596
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 595 9439
imp 9440 89
imp 605 9441
all 9442
= 767 264
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 262 9448
imp 9449 89
= 396 767
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 262 9455
imp 9456 89
imp 9450 9457
all 9458
all 9459
spec 688 132 1740
spec 9460 117 9461
spec 9443 17 9462
spec 9432 5 9463
mp 546 9464 1740
mp 9350 9423 9465
spec 9432 1 9463
mp 701 9467 1740
mp 9342 9466 9468
intro 9469
intro 9470
gen 9471
gen 9472
gen 9473
gen 9474
gen 9475
mp 708 9334 9476
intro 9477
mp 262 1740 1740
intro 9479
intro 9480
mp 270 1740 9481
intro 9482
dne 9483
mp 262 1740 9484
mp 268 1740 1740
intro 9486
intro 9487
mp 270 1740 9488
intro 9489
dne 9490
spec 9345 1 1740
* 505 5
+ 9493 17
= 9494 1
= 1 272
refl 132
law 9497
subst 9496 132 264 1740 9498
= 9494 42
= 547 538
spec 66 258 1740
spec 9501 1 9502
refl 396
law 9504
subst 9500 395 263 9503 9505
subst 9495 264 132 9499 9506
mp 397 9492 9507
intro 9508
mp 9347 1740 9509
intro 9510
gen 9511
mp 267 9491 9512
intro 9513
dne 9514
mp 400 9485 9515
intro 9516
intro 9517
gen 9518
gen 9519
gen 9520
gen 9521
mp 689 9478 9522
intro 9523
imp 650 89
all 9525
+ 645 17
= 646 9527
+ 1 132
= 9529 5682
= 132 117
imp 9530 9531
= 5661 13
= 272 5
imp 9533 9534
all 9535
spec 46 117 1740
spec 9536 17 9537
spec 9532 645 9538
+ 6303 132
= 9540 1
= 589 1
* 640 1
+ 9543 117
+ 6303 117
= 9544 9545
= 742 640
imp 9547 89
all 9548
imp 9549 89
= 639 866
imp 9551 89
all 9552
imp 9553 89
+ 1021 117
= 9555 589
+ 9543 132
= 9557 589
imp 9558 209
imp 9556 9559
imp 9554 9560
= 4195 1286
imp 9562 89
all 9563
imp 9564 89
+ 1174 132
= 9566 596
* 866 1
+ 9568 272
= 9569 596
imp 9570 209
imp 9567 9571
imp 9565 9572
all 9573
= 4255 2627
imp 9575 89
all 9576
imp 9577 89
+ 1287 272
= 9579 767
* 1286 1
+ 9581 17
= 9582 767
imp 9583 209
imp 9580 9584
imp 9578 9585
all 9586
all 9587
= 639 3098
imp 9589 89
all 9590
imp 9591 89
+ 2628 117
= 9593 800
* 2627 1
+ 9595 17
= 9596 800
imp 9597 209
imp 9594 9598
imp 9592 9599
all 9600
all 9601
all 9602
= 646 1239
= 649 1239
imp 9605 209
imp 9604 9606
imp 644 9607
all 9608
all 9609
all 9610
all 9611
spec 658 272 1740
spec 9612 132 9613
spec 9603 17 9614
spec 9588 117 9615
spec 9574 1 9616
spec 9561 5 9617
mp 9550 9618 1740
mp 650 9619 1740
mp 647 9620 1740
mp 113 2281 9621
= 4195 866
imp 9623 89
all 9624
imp 9625 89
= 9540 589
= 9544 589
imp 9628 357
imp 9627 9629
imp 9626 9630
= 4255 1286
imp 9632 89
all 9633
imp 9634 89
+ 1174 272
= 9636 596
+ 9568 132
= 9638 596
imp 9639 209
imp 9637 9640
imp 9635 9641
all 9642
= 4313 2627
imp 9644 89
all 9645
imp 9646 89
+ 1287 589
= 9648 767
imp 9649 9584
imp 9647 9650
all 9651
all 9652
spec 9603 117 9614
spec 9653 17 9654
spec 9643 5 9655
spec 9631 1 9656
mp 644 9657 1740
mp 647 9658 1740
mp 650 9659 1740
mp 209 9622 9660
subst 1612 5 1 9661 2297
subst 2214 1 5 9662 2216
refl 9527
law 9664
subst 9546 5 1 9663 9665
= 1 9555
refl 649
law 9668
subst 9667 649 272 1740 9669
subst 9542 649 9527 9666 9670
subst 9541 272 9527 9671 1740
mp 9528 9539 9672
mp 6181 1740 9673
intro 9674
gen 9675
mp 9526 1740 9676
intro 9677
dne 9678
mp 37 1740 9679
intro 9680
gen 9681
mp 667 1740 9682
intro 9683
dne 9684
intro 9685
mp 675 1740 1740
intro 9687
intro 9688
mp 677 1740 9689
intro 9690
dne 9691
mp 675 9686 9692
intro 9693
mp 380 1740 1740
intro 9695
intro 9696
mp 677 1740 9697
intro 9698
dne 9699
mp 380 9694 9700
intro 9701
mp 678 9702 1740
intro 9703
mp 668 1740 1740
intro 9705
intro 9706
mp 670 1740 9707
intro 9708
dne 9709
mp 668 9704 9710
intro 9711
mp 663 1740 1740
intro 9713
intro 9714
mp 670 1740 9715
intro 9716
dne 9717
mp 663 9712 9718
intro 9719
mp 671 9720 1740
intro 9721
intro 9722
gen 9723
gen 9724
gen 9725
gen 9726
mp 684 9524 9727
intro 9728
s 9540
+ 9730 1
= 9731 9540
imp 9732 89
all 9733
imp 9734 89
spec 186 646 1740
+ 9555 1
= 9737 9540
imp 9738 89
all 9739
imp 9740 89
= 9731 9555
imp 9742 89
all 9743
imp 9744 89
+ 6671 272
s 9746
+ 9747 1
* 866 17
+ 9749 132
= 9748 9750
imp 9751 89
all 9752
imp 9753 89
+ 9750 1
= 9755 5
imp 9756 89
all 9757
imp 9758 89
= 9748 5
imp 9760 89
all 9761
imp 9762 89
imp 9759 9763
imp 9754 9764
* 1286 132
+ 9766 589
s 9767
+ 9768 1
= 9769 17
imp 9770 89
all 9771
imp 9772 89
= 9769 5
imp 9774 89
all 9775
imp 9776 89
imp 113 9777
imp 9773 9778
all 9779
s 646
spec 130 9781 1740
spec 9780 649 9782
spec 9765 646 9783
+ 6303 640
+ 9785 1
= 9786 9555
imp 9787 89
all 9788
imp 9789 89
= 9731 9785
imp 9791 89
all 9792
imp 9793 89
+ 6671 866
= 9748 9795
imp 9796 89
all 9797
imp 9798 89
+ 9795 1
= 9800 5
imp 9801 89
all 9802
imp 9803 89
imp 9804 9763
imp 9799 9805
+ 645 638
spec 9780 9807 9782
spec 9806 649 9808
+ 6303 638
+ 9810 1
= 9811 9785
imp 9812 89
all 9813
imp 9814 89
= 9731 9810
imp 9816 89
all 9817
imp 9818 89
+ 6671 640
= 9748 9820
imp 9821 89
all 9822
imp 9823 89
+ 9820 1
= 9825 5
imp 9826 89
all 9827
imp 9828 89
imp 9829 9763
imp 9824 9830
+ 645 376
spec 9780 9832 9782
spec 9831 9807 9833
= 9781 9832
= 9730 1
imp 9836 9763
spec 115 9781 1740
spec 9837 9832 9838
= 1 9810
addS 645 117
law 9841
refl 9832
law 9843
subst 9840 9832 9781 9842 9844
mp 9835 9839 9845
mp 9819 9834 9846
+ 6303 1
= 9848 6303
imp 9849 89
all 9850
imp 9851 89
+ 6671 1
= 9853 6671
imp 9854 89
all 9855
imp 9856 89
= 4195 5
imp 9858 89
all 9859
imp 9860 89
+ 6671 5
= 9825 9862
imp 9863 89
all 9864
imp 9865 89
imp 9861 9866
imp 9857 9867
+ 9766 1
= 9869 9766
imp 9870 89
all 9871
imp 9872 89
+ 9766 17
+ 9874 1
+ 9766 5
= 9875 9876
imp 9877 89
all 9878
imp 9879 89
imp 113 9880
imp 9873 9881
all 9882
+ 7779 1
= 9884 117
imp 9885 89
all 9886
imp 9887 89
+ 7779 17
+ 9889 1
= 9890 140
imp 9891 89
all 9892
imp 9893 89
imp 113 9894
imp 9888 9895
all 9896
all 9897
spec 149 645 1740
spec 9898 645 9899
spec 9883 376 9900
spec 9868 638 9901
spec 97 645 1740
mp 9852 9902 9903
mp 644 9904 1740
mp 9815 9847 9905
mp 9794 9809 9906
+ 1021 1
= 9908 9555
imp 9909 89
all 9910
imp 9911 89
= 9786 1021
imp 9913 89
all 9914
imp 9915 89
= 9800 9749
imp 9917 89
all 9918
imp 9919 89
+ 9749 1
= 9921 5
imp 9922 89
all 9923
imp 9924 89
imp 9925 9804
imp 9920 9926
+ 9766 1286
+ 9928 1
= 9929 17
imp 9930 89
all 9931
imp 9932 89
= 9929 5
imp 9934 89
all 9935
imp 9936 89
imp 113 9937
imp 9933 9938
all 9939
spec 130 9807 1740
spec 9940 648 9941
spec 9927 649 9942
* 640 173
+ 9944 1
= 9945 1021
imp 9946 89
all 9947
imp 9948 89
= 9786 9944
imp 9950 89
all 9951
imp 9952 89
* 866 376
= 9800 9954
imp 9955 89
all 9956
imp 9957 89
+ 9954 1
= 9959 5
imp 9960 89
all 9961
imp 9962 89
imp 9963 9804
imp 9958 9964
* 638 6
spec 9940 9966 9941
spec 9965 648 9967
= 9807 9966
= 9785 1
imp 9970 9804
spec 115 9807 1740
spec 9971 9966 9972
= 1 9944
mulS 638 5
law 9975
refl 9966
law 9977
subst 9974 9966 9807 9976 9978
mp 9969 9973 9979
mp 9953 9968 9980
= 9959 1174
imp 9982 89
all 9983
imp 9984 89
imp 6500 9985
imp 6670 9986
= 4313 1286
imp 9988 89
all 9989
imp 9990 89
* 1286 17
+ 9992 1
= 9993 1287
imp 9994 89
all 9995
imp 9996 89
imp 113 9997
imp 9991 9998
all 9999
= 7678 117
imp 10001 89
all 10002
imp 10003 89
* 2627 17
+ 10005 1
= 10006 153
imp 10007 89
all 10008
imp 10009 89
imp 113 10010
imp 10004 10011
all 10012
all 10013
spec 162 638 1740
spec 10014 638 10015
spec 10000 6 10016
spec 9987 1 10017
mp 6666 10018 6704
mp 191 10019 1740
mp 9949 9981 10020
mp 9916 9943 10021
= 649 649
spec 9910 17 1740
mp 10023 10024 9669
intro 10025
mp 9912 10022 10026
mp 9790 9907 10027
mp 9745 9784 10028
= 649 646
= 9555 1
imp 10031 9759
spec 115 649 1740
spec 10032 646 10033
= 1 9540
refl 646
law 10036
subst 10035 646 272 1740 10037
subst 10031 272 646 10038 1740
mp 10030 10034 10039
mp 9741 10029 10040
mp 9735 9736 10041
intro 10042
imp 209 89
spec 636 1 1740
spec 635 5 10045
mp 10044 10046 1740
mp 191 10043 10047
intro 10048
dne 10049
intro 10050
intro 10051
intro 10052
gen 10053
gen 10054
gen 10055
gen 10056
gen 10057
gen 10058
mp 659 9729 10059
intro 10060
imp 2214 89
spec 215 1 1740
spec 214 5 10063
imp 365 357
spec 211 5 1740
spec 10065 1 10066
mp 205 10067 1740
mp 209 10064 10068
imp 2277 126
spec 115 5 1740
spec 10070 1 10071
subst 2214 1 5 1740 2216
mp 109 10072 10073
mp 113 1740 10074
intro 10075
mp 10062 10069 10076
intro 10077
gen 10078
gen 10079
mp 637 10061 10080
intro 10081
+ 5 263
= 10083 132
spec 8918 263 1740
* 5 505
+ 17 10086
= 10087 1
= 25 42
spec 15 5 1740
spec 10089 263 10090
subst 10088 264 132 9499 10091
mp 10084 10085 10092
intro 10093
mp 8920 1740 10094
intro 10095
gen 10096
mp 267 9491 10097
intro 10098
dne 10099
intro 10100
gen 10101
gen 10102
gen 10103
gen 10104
mp 634 10082 10105
intro 10106
= 7 132
imp 10108 89
all 10109
imp 10110 89
* 6 272
s 10112
* 10113 1
* 8764 17
s 10115
= 10114 10116
imp 10117 89
all 10118
imp 10119 89
imp 10111 10120
all 10121
imp 10122 89
all 10123
imp 209 445
imp 322 10125
all 10126
* 6 589
s 10128
* 10129 1
* 7378 17
s 10131
= 10130 10132
imp 10133 89
all 10134
imp 10135 89
imp 500 10136
all 10137
imp 10138 89
all 10139
imp 10140 89
imp 10127 10141
imp 437 10142
spec 519 17 1740
spec 10143 5 10144
mp 570 10145 1740
mp 577 10146 1740
+ 8769 117
= 5 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 9354 10153
imp 10154 89
imp 776 8414
imp 760 10156
all 10157
all 10158
imp 10159 89
imp 10155 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
s 9493
* 504 272
+ 10167 17
* 10166 10168
+ 272 10169
= 10170 539
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 537 10175
imp 10176 89
* 8795 117
s 10178
* 8794 596
+ 10180 132
* 10179 10181
+ 596 10182
= 10183 598
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 595 10188
imp 10189 89
imp 605 10190
imp 588 10191
all 10192
all 10193
imp 10194 89
imp 10177 10195
imp 10196 89
s 395
* 257 132
+ 10199 5
* 10198 10200
+ 132 10201
spec 10163 10202 1740
= 25 504
imp 10204 89
all 10205
imp 10206 89
imp 126 7606
spec 180 5 1740
spec 10208 257 10209
= 133 504
imp 10211 89
all 10212
imp 10213 89
imp 2377 126
imp 3329 10215
imp 113 712
imp 1319 10217
all 10218
spec 130 5 1740
spec 10219 117 10220
spec 10216 257 10221
mp 3046 10222 1740
+ 7276 1
= 10224 504
imp 10225 89
all 10226
imp 10227 89
= 133 7276
imp 10229 89
all 10230
imp 10231 89
* 51 272
= 1334 10233
imp 10234 89
all 10235
imp 10236 89
+ 10233 1
= 10238 5
imp 10239 89
all 10240
imp 10241 89
imp 10242 2377
imp 10237 10243
imp 113 8211
imp 3135 10245
all 10246
spec 130 117 1740
spec 10247 6798 10248
spec 10244 257 10249
= 117 6798
imp 3051 2377
spec 115 117 1740
spec 10252 6798 10253
= 1 7276
spec 56 117 1740
refl 6798
law 10257
subst 10255 6798 117 10256 10258
mp 10251 10254 10259
mp 10232 10250 10260
= 133 132
imp 10262 89
all 10263
imp 10264 89
= 309 376
imp 10266 89
all 10267
imp 10268 89
= 309 638
imp 10270 89
all 10271
imp 10272 89
= 10238 645
imp 10274 89
all 10275
imp 10276 89
imp 2377 10277
imp 10273 10278
= 309 640
imp 10280 89
all 10281
imp 10282 89
+ 6389 1
= 10284 1021
imp 10285 89
all 10286
imp 10287 89
imp 113 10288
imp 10283 10289
all 10290
= 10284 153
imp 10292 89
all 10293
imp 10294 89
imp 113 10295
imp 570 10296
all 10297
all 10298
spec 162 51 1740
spec 10299 173 10300
spec 10291 117 10301
spec 10279 117 10302
spec 313 17 1740
mp 10269 10303 10304
spec 97 117 1740
mp 10265 10305 10306
mp 10228 10261 10307
mp 10214 10223 10308
mp 10207 10210 10309
mp 537 1740 10310
* 1 10200
+ 10312 132
* 10313 258
+ 10314 5
= 10202 10315
spec 10172 10313 1740
s 547
* 10318 10168
+ 272 10319
* 1 10168
+ 10321 272
* 10322 505
+ 10323 17
= 10320 10324
s 9355
* 8763 589
+ 10327 5
* 10326 10328
+ 589 10329
* 1 10328
+ 10331 589
* 10332 8764
+ 10333 5
= 10330 10334
all 10335
s 9378
* 8794 17
+ 10338 5
* 10337 10339
+ 17 10340
* 1 10339
+ 10342 17
* 10343 8795
+ 10344 5
= 10341 10345
all 10346
all 10347
spec 532 257 1740
spec 10348 132 10349
spec 10336 5 10350
spec 10325 1 10351
mp 10316 10317 10352
intro 10353
mp 10174 10311 10354
intro 10355
mp 10177 1740 10356
= 9433 10182
imp 10358 89
all 10359
imp 10360 89
* 7941 1
= 10362 5
imp 10363 89
all 10364
imp 10365 89
+ 767 5
= 10367 7978
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 7977 10372
imp 10373 89
imp 10366 10374
imp 7985 10375
+ 10327 117
* 10116 10377
= 174 7987
imp 10379 89
all 10380
imp 10381 89
+ 7992 17
= 800 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
* 7987 1
= 10391 5
imp 10392 89
all 10393
imp 10394 89
+ 800 5
= 10396 10383
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10382 10401
imp 10402 89
imp 10395 10403
imp 10390 10404
all 10405
= 174 8531
imp 10407 89
all 10408
imp 10409 89
+ 8536 17
= 1239 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
* 8531 1
= 10419 5
imp 10420 89
all 10421
imp 10422 89
+ 1239 5
= 10424 10411
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10410 10429
imp 10430 89
imp 10423 10431
imp 10418 10432
all 10433
all 10434
= 1501 539
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 537 10440
imp 10441 89
+ 1501 5
= 10443 539
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 537 10448
imp 10449 89
imp 551 10450
imp 10442 10451
all 10452
all 10453
all 10454
spec 565 589 1740
spec 10455 272 10456
spec 10435 5 10457
spec 10406 1 10458
spec 10376 10378 10459
mp 605 10460 1740
= 9433 10179
imp 10462 89
all 10463
imp 10464 89
* 866 596
s 10466
* 10467 132
s 10468
= 10362 10469
imp 10470 89
all 10471
imp 10472 89
* 10469 5
= 10362 10474
imp 10475 89
all 10476
imp 10477 89
imp 10473 10478
= 10391 17
imp 10480 89
all 10481
imp 10482 89
= 10391 69
imp 10484 89
all 10485
imp 10486 89
imp 10483 10487
all 10488
spec 342 10113 1740
spec 10489 10116 10490
spec 10479 10377 10491
= 7 589
imp 10493 89
all 10494
imp 10495 89
* 6 596
s 10497
* 10498 1
= 10499 10469
imp 10500 89
all 10501
imp 10502 89
imp 10496 10503
spec 10504 5 1740
mp 588 10505 1740
mp 10465 10492 10506
mp 10361 10461 10507
intro 10508
intro 10509
gen 10510
gen 10511
mp 10194 10357 10512
intro 10513
mp 10197 10203 10514
intro 10515
mp 10165 1740 10516
intro 10517
gen 10518
mp 10124 10147 10519
intro 10520
dne 10521
intro 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 629 10107 10529
intro 10530
mp 537 1740 1740
intro 10532
intro 10533
mp 545 1740 10534
intro 10535
dne 10536
mp 537 1740 10537
mp 543 1740 1740
intro 10539
intro 10540
mp 545 1740 10541
intro 10542
dne 10543
+ 589 17
= 10545 10148
imp 10546 89
all 10547
imp 10548 89
= 9355 17
imp 10550 89
all 10551
+ 596 117
+ 8800 132
= 10553 10554
imp 10555 89
all 10556
imp 10557 89
* 8 8764
+ 10559 117
= 10545 10560
spec 10556 8 1740
* 18 8795
+ 10563 132
= 5682 10564
* 5 8764
+ 10566 117
= 1 596
refl 589
law 10569
subst 10568 589 10567 1740 10570
* 17 8795
+ 10572 132
+ 10573 1
= 10574 10564
* 8795 5
= 1 10576
refl 9355
law 10578
subst 10577 9355 17 1740 10579
subst 1792 17 9355 10580 2245
+ 10573 10576
= 10582 1
* 1 4760
* 5 4760
+ 273 117
+ 10585 10586
+ 5 10587
+ 2528 10588
+ 10584 10589
+ 1 10590
= 1 10564
= 10564 1
+ 10585 273
+ 5 10594
+ 2528 10595
+ 10584 10596
+ 1 10597
+ 10598 117
* 272 589
* 5 10600
* 17 10600
+ 10602 6182
+ 17 10603
+ 927 10604
+ 10601 10605
+ 5 10606
+ 10607 132
= 10608 1
+ 10597 117
+ 1 10610
+ 10606 132
+ 5 10612
= 10613 8
= 10612 1
+ 10596 117
+ 10584 10616
+ 10605 132
+ 10601 10618
+ 10601 1
= 10619 10620
= 10618 1
+ 10595 117
+ 2528 10623
+ 10604 132
+ 927 10625
+ 927 1
= 10626 10627
= 10625 1
+ 10594 117
+ 5 10630
+ 10603 132
+ 17 10632
= 10633 25
+ 10603 1
+ 6182 1
+ 10602 10636
= 10635 10637
* 589 596
* 117 10639
+ 10640 5
+ 10641 1
+ 10640 8
= 10642 10643
all 10644
spec 23 10585 1740
spec 10645 273 10646
spec 10638 117 10647
refl 10631
law 10649
subst 10634 10630 10587 10648 10650
+ 10604 1
+ 17 10635
= 10652 10653
+ 117 8
= 164 10655
all 10656
spec 23 5 1740
spec 10657 10594 10658
spec 10654 117 10659
subst 10629 10631 10588 10651 10660
refl 10624
law 10662
subst 10628 10623 10588 10661 10663
+ 10605 1
+ 927 10652
= 10665 10666
+ 4075 5
+ 10668 1
+ 4075 8
= 10669 10670
all 10671
spec 23 2528 1740
spec 10672 10595 10673
spec 10667 117 10674
subst 10622 10624 10589 10664 10675
refl 10617
law 10677
subst 10621 10616 10589 10676 10678
+ 10606 1
+ 10601 10665
= 10680 10681
* 17 10639
+ 10683 5
+ 10684 1
+ 10683 8
= 10685 10686
all 10687
spec 23 10584 1740
spec 10688 10596 10689
spec 10682 117 10690
subst 10615 10617 10590 10679 10691
refl 10611
law 10693
subst 10614 10610 10590 10692 10694
+ 10607 1
+ 5 10680
= 10696 10697
spec 23 1 1740
spec 22 10597 10699
spec 10698 117 10700
subst 10609 10611 10591 10695 10701
= 10564 9529
= 10563 1
+ 4760 272
+ 51 10705
* 13 10706
+ 5 17
+ 10600 589
+ 51 10709
* 10708 10710
= 10711 1
+ 10584 2528
+ 1 10713
+ 10714 10595
+ 10601 927
+ 5 10716
+ 10717 10604
= 10718 1
+ 10713 10595
+ 1 10720
+ 10716 10604
+ 5 10722
= 10723 8
+ 10716 1
+ 10601 10627
= 10725 10726
spec 10688 2528 10689
spec 10727 10595 10728
refl 10721
law 10730
subst 10724 10720 10597 10729 10731
+ 10717 1
+ 5 10725
= 10733 10734
spec 22 10713 10699
spec 10735 10595 10736
subst 10719 10721 10598 10732 10737
* 1 10706
* 5 10706
+ 10739 10740
* 5 10710
* 17 10710
+ 10742 10743
= 10744 1
+ 10714 10740
+ 10717 10743
= 10747 10733
= 10743 1
* 5 51
* 5 10705
+ 10750 10751
* 17 51
* 17 10709
+ 10753 10754
= 10755 1
+ 5 10751
+ 17 10754
= 10758 25
+ 10600 1
* 17 10760
+ 10602 70
= 10761 10762
* 117 8
+ 153 331
= 10764 10765
all 10766
spec 74 5 1740
spec 10767 4760 10768
spec 10763 272 10769
refl 10757
law 10771
subst 10759 10751 10594 10770 10772
+ 1 10754
= 10755 10774
refl 10752
law 10776
subst 10775 10750 5 5403 10777
subst 10756 10757 10595 10773 10778
* 17 309
+ 10753 70
= 10780 10781
spec 10767 51 10768
spec 10782 10705 10783
subst 10749 10752 10595 10779 10784
refl 10746
law 10786
subst 10748 10740 10595 10785 10787
+ 1 10743
= 10744 10789
= 10742 1
* 1 10705
+ 52 10792
* 5 10709
+ 10750 10794
= 10795 1
+ 1 10792
+ 5 10794
= 10798 8
* 5 10760
+ 10601 59
= 10800 10801
spec 74 1 1740
spec 73 4760 10803
spec 10802 272 10804
refl 10797
law 10806
subst 10799 10792 10713 10805 10807
+ 1 10794
= 10795 10809
refl 10793
law 10811
subst 10810 52 1 2230 10812
subst 10796 10797 10714 10808 10813
* 5 309
+ 10750 59
= 10815 10816
spec 73 51 10803
spec 10817 10705 10818
subst 10791 10793 10714 10814 10819
refl 10741
law 10821
subst 10790 10739 10714 10820 10822
subst 10745 10746 10715 10788 10823
* 10708 1
+ 59 70
= 10825 10826
spec 80 1 1740
spec 79 5 10828
spec 10827 10706 10829
subst 10712 10741 10715 10824 10830
subst 10712 10715 10598 10738 10831
* 13 8764
* 10708 8795
= 10834 10825
= 8795 1
+ 10705 51
+ 10709 51
= 10838 1
+ 51 272
+ 4760 10840
+ 10600 309
+ 51 10760
= 10842 10843
+ 10639 8
+ 10639 1
+ 5 10846
= 10845 10847
all 10848
spec 34 4760 1740
spec 10849 51 10850
spec 10844 272 10851
+ 4760 5725
+ 589 51
+ 10600 10854
= 10855 10760
+ 1 589
= 1493 10857
spec 15 272 1740
spec 10858 51 10859
refl 10853
law 10861
subst 10856 5725 10840 10860 10862
+ 10709 1
+ 10600 1493
= 10864 10865
+ 10639 5
+ 10867 1
= 10868 10845
all 10869
spec 23 4760 1740
spec 10870 272 10871
spec 10866 51 10872
subst 10839 10853 10841 10863 10873
subst 10839 10841 10706 10852 10874
s 10705
= 1 10838
+ 10705 0
s 10878
+ 10709 0
s 10880
= 10881 198
add0 10705
law 10883
refl 10879
law 10885
subst 10882 10878 10705 10884 10886
addS 10705 0
law 10888
subst 10839 10879 10876 10887 10889
refl 10837
law 10891
subst 10877 10837 10876 10890 10892
= 8795 198
= 8794 1
* 5711 272
* 10840 589
= 10897 1
+ 272 4760
spec 10858 4760 10859
+ 10233 4760
* 51 589
+ 10902 10600
+ 1 10600
= 10903 10904
spec 56 272 1740
refl 10901
law 10907
subst 10905 10233 272 10906 10908
* 10840 1
+ 55 1273
= 10910 10911
+ 51 5
* 10913 1
+ 55 59
= 10914 10915
all 10916
spec 80 51 1740
spec 10917 132 10918
spec 10912 272 10919
subst 10898 10901 10899 10909 10920
subst 10898 10899 10705 10900 10921
= 8794 5462
= 640 1
= 1 5725
= 5725 1
+ 132 0
s 10927
= 5314 198
add0 132
law 10930
refl 10928
law 10932
subst 10929 10927 132 10931 10933
addS 132 0
law 10935
subst 10926 10928 638 10934 10936
refl 5723
law 10938
subst 10925 5723 638 10937 10939
subst 10924 5723 5711 5728 10940
refl 8763
law 10942
subst 10923 638 5711 10941 10943
subst 10895 10896 10705 10922 10944
refl 8764
law 10946
subst 10894 8763 10705 10945 10947
subst 10836 10876 10837 10893 10948
subst 10836 10837 10706 10875 10949
refl 10833
law 10951
subst 10835 8764 10706 10950 10952
= 10563 8800
spec 10089 1 10090
refl 10559
law 10956
subst 10954 8 13 10955 10957
subst 10704 10833 10707 10953 10958
subst 10704 10707 10598 10832 10959
refl 10560
law 10961
subst 10703 10559 10598 10960 10962
subst 10593 10599 10591 10702 10963
subst 10592 10560 10591 10964 10962
+ 10588 10714
+ 6182 132
+ 10602 10967
+ 17 10968
+ 10969 10717
= 10970 1
+ 2528 10587
+ 10584 10972
+ 1 10973
+ 5 10974
+ 927 10968
+ 10601 10976
+ 5 10977
+ 17 10978
= 10979 1
+ 5 10973
+ 1 10981
+ 17 10977
+ 5 10983
= 10984 8
= 10983 1
+ 5 10972
+ 10584 10987
+ 17 10976
+ 10601 10989
= 10990 10620
+ 17 10627
+ 927 25
= 10992 10993
+ 5 118
= 10655 10995
all 10996
spec 34 5 1740
spec 10997 2528 10998
spec 10994 10587 10999
refl 10988
law 11001
subst 10991 10987 10589 11000 11002
+ 17 10620
+ 10601 25
= 11004 11005
spec 10997 10584 10998
spec 11006 10972 11007
subst 10986 10988 10590 11003 11008
refl 10982
law 11010
subst 10985 10981 10590 11009 11011
spec 10997 1 10998
spec 32 10973 11013
subst 10980 10982 10591 11012 11014
+ 10587 10714
+ 5 11016
+ 10968 10717
+ 17 11018
= 11019 25
= 11018 1
+ 2528 10586
+ 10584 11022
+ 1 11023
+ 10585 11024
+ 927 10967
+ 10601 11026
+ 5 11027
+ 10602 11028
= 11029 1
+ 10585 11023
+ 1 11031
+ 10602 11027
+ 5 11033
= 11034 8
= 11033 1
+ 10585 11022
+ 10584 11037
+ 10602 11026
+ 10601 11039
= 11040 10620
+ 10602 10627
+ 10602 1
+ 927 11043
= 11042 11044
+ 10640 1
+ 5 11046
= 10643 11047
all 11048
spec 34 10585 1740
spec 11049 2528 11050
spec 11045 10586 11051
refl 11038
law 11053
subst 11041 11037 10972 11052 11054
+ 10602 10620
+ 10601 11043
= 11056 11057
spec 11049 10584 11050
spec 11058 11022 11059
subst 11036 11038 10973 11055 11060
refl 11032
law 11062
subst 11035 11031 10973 11061 11063
+ 10602 8
+ 5 11043
= 11065 11066
spec 11049 1 11050
spec 11067 11023 11068
subst 11030 11032 10974 11064 11069
+ 10586 10714
+ 10585 11071
+ 10967 10717
+ 10602 11073
= 11074 11043
= 11073 1
+ 2528 117
+ 10584 11077
+ 1 11078
+ 273 11079
+ 927 132
+ 10601 11081
+ 5 11082
+ 6182 11083
= 11084 1
+ 273 11078
+ 1 11086
+ 6182 11082
+ 5 11088
= 11089 8
= 11088 1
+ 273 11077
+ 10584 11092
+ 6182 11081
+ 10601 11094
= 11095 10620
+ 6182 10627
+ 927 10636
= 11097 11098
+ 6998 8
+ 6998 1
+ 5 11101
= 11100 11102
all 11103
spec 34 273 1740
spec 11104 2528 11105
spec 11099 117 11106
refl 11093
law 11108
subst 11096 11092 11022 11107 11109
+ 6182 10620
+ 10601 10636
= 11111 11112
spec 11104 10584 11105
spec 11113 11077 11114
subst 11091 11093 11023 11110 11115
refl 11087
law 11117
subst 11090 11086 11023 11116 11118
+ 6182 8
+ 5 10636
= 11120 11121
spec 11104 1 11105
spec 11122 11078 11123
subst 11085 11087 11024 11119 11124
+ 117 10714
+ 273 11126
+ 132 10717
+ 6182 11128
= 11129 10636
= 11128 1
+ 117 10713
+ 1 11132
+ 132 10716
+ 5 11134
= 11135 8
= 11134 1
+ 117 2528
+ 10584 11138
+ 132 927
+ 10601 11140
= 11141 10620
= 133 9529
spec 15 117 1740
spec 11143 2528 11144
refl 11139
law 11146
subst 11142 11138 11077 11145 11147
+ 132 10620
+ 10601 133
= 11149 11150
+ 272 8
+ 5 1334
= 11152 11153
all 11154
spec 34 117 1740
spec 11155 10584 11156
spec 11151 2528 11157
subst 11137 11139 11078 11148 11158
refl 11133
law 11160
subst 11136 11132 11078 11159 11161
spec 11155 1 11156
spec 5718 10713 11163
subst 11131 11133 11079 11162 11164
refl 11127
law 11166
subst 11130 11126 11079 11165 11167
+ 10967 1
+ 6182 133
= 11169 11170
+ 6998 5
+ 11172 1
= 11173 11100
all 11174
spec 23 273 1740
spec 11175 117 11176
spec 11171 10714 11177
subst 11076 11127 11080 11168 11178
subst 11076 11080 11024 11125 11179
refl 11072
law 11181
subst 11075 11071 11024 11180 11182
+ 10968 1
+ 10602 11169
= 11184 11185
spec 10645 10586 10646
spec 11186 10714 11187
subst 11021 11072 11025 11183 11188
subst 11021 11025 10974 11070 11189
refl 11017
law 11191
subst 11020 11016 10974 11190 11192
+ 10969 1
+ 17 11184
= 11194 11195
spec 10657 10587 10658
spec 11196 10714 11197
subst 10971 11017 10975 11193 11198
subst 10971 10975 10591 11015 11199
+ 10588 9355
+ 10969 10576
= 11202 11194
= 10576 1
* 10706 1
* 10710 5
= 11206 1
* 10705 1
+ 55 11208
* 10709 5
+ 238 11210
= 11211 1
+ 1 11208
+ 5 11210
= 11214 8
= 11210 1
+ 4810 1273
* 10600 5
+ 11218 6921
= 11219 1
+ 10584 1273
+ 10601 6921
= 11222 10620
= 1544 5462
spec 66 272 1740
spec 11224 1 11225
refl 11221
law 11227
subst 11223 1273 2528 11226 11228
+ 1 6921
= 11219 11230
= 11218 1
* 132 2528
* 272 927
= 11234 1
* 2505 272
* 273 1
* 5 1273
= 11237 11238
spec 85 132 5592
spec 11239 272 11240
* 1418 272
* 4791 589
= 11243 5462
spec 4752 1 4753
refl 11242
law 11246
subst 11244 1418 2505 11245 11247
= 1 11243
spec 6925 1 6926
spec 4794 272 11250
subst 11249 11242 11233 11251 11247
subst 11235 11242 11236 11248 11252
subst 11235 11236 10584 11241 11253
* 272 6921
= 11255 1273
refl 4811
law 11257
subst 11256 1273 2528 11226 11258
* 10600 1
* 272 1544
= 11260 11261
spec 6925 272 6926
spec 11262 1 11263
subst 11232 4811 11233 11259 11264
subst 11232 11233 10584 11254 11265
refl 11217
law 11267
subst 11231 4810 10584 11266 11268
subst 11220 11221 10713 11229 11269
* 10709 1
+ 11260 1544
= 11271 11272
* 10867 1
* 10639 1
+ 11275 59
= 11274 11276
all 11277
spec 80 4760 1740
spec 11278 272 11279
spec 11273 1 11280
subst 11216 11217 10713 11270 11281
refl 11213
law 11283
subst 11215 11208 10713 11282 11284
+ 1 11210
= 11211 11286
spec 56 1 1740
refl 11209
law 11289
subst 11287 55 1 11288 11290
subst 11212 11213 10714 11285 11291
* 10710 1
+ 55 11271
= 11293 11294
spec 10917 10705 10918
spec 11295 1 11296
subst 11207 11209 10714 11292 11297
= 10576 64
subst 11299 8764 10706 10950 10579
subst 11204 11205 10714 11298 11300
refl 11201
law 11302
subst 11203 9355 10714 11301 11303
+ 1 10576
= 10582 11305
= 10573 1
= 10573 9529
= 10572 1
= 10572 70
refl 10566
law 11311
subst 11310 8764 10706 10950 11312
subst 11309 10740 10595 10785 11313
refl 10567
law 11315
subst 11308 10566 10595 11314 11316
subst 11307 10623 10588 10661 11317
+ 10567 9355
refl 11319
law 11320
subst 11306 10567 10588 11318 11321
subst 10583 11201 10966 11304 11322
subst 10583 10966 10591 11200 11323
subst 10583 10591 10560 10965 11324
subst 10575 9355 17 10581 11325
subst 10565 10567 589 10571 11326
mp 10561 10562 11327
intro 11328
mp 10558 1740 11329
intro 11330
gen 11331
mp 10552 1740 11332
intro 11333
dne 11334
mp 10549 1740 11335
intro 11336
gen 11337
mp 542 10544 11338
intro 11339
dne 11340
mp 556 10538 11341
intro 11342
intro 11343
intro 11344
gen 11345
gen 11346
gen 11347
gen 11348
gen 11349
mp 566 10531 11350
intro 11351
+ 4746 17
* 743 11353
+ 117 11354
= 11355 1
* 1 4768
* 1 4085
* 117 117
* 17 11359
* 1 11360
+ 17 4085
+ 5 11362
+ 11361 11363
+ 11358 11364
+ 11357 11365
+ 64 11366
* 5 11353
+ 11368 117
* 11369 638
+ 11370 17
= 1 11371
= 11371 1
+ 11361 11362
+ 11358 11374
+ 11357 11375
+ 64 11376
+ 11377 5
* 5 4748
* 132 132
* 117 11380
* 5 11381
+ 117 4756
+ 11382 11383
+ 4757 11384
+ 11379 11385
+ 3848 11386
+ 11387 17
= 11388 1
+ 11376 5
+ 64 11390
+ 11386 17
+ 3848 11392
+ 3848 1
= 11393 11394
= 11392 1
+ 11375 5
+ 11357 11397
+ 11385 17
+ 11379 11399
+ 11379 1
= 11400 11401
= 11399 1
+ 11374 5
+ 11358 11404
+ 11384 17
+ 4757 11406
+ 4757 1
= 11407 11408
= 11406 1
+ 11362 5
+ 11361 11411
+ 11383 17
+ 11382 11413
+ 11382 1
= 11414 11415
= 11413 1
+ 5 4085
+ 17 11418
+ 117 25
+ 17 118
= 11420 11421
spec 5719 5 5720
spec 11422 4085 11423
+ 4085 5
+ 17 11425
+ 4756 17
+ 117 11427
= 11428 118
+ 4756 1
+ 1 4756
= 11430 11431
spec 15 4085 1740
spec 11432 5 11433
refl 11426
law 11435
subst 11429 11425 11418 11434 11436
+ 11383 1
+ 117 11430
= 11438 11439
spec 5738 4085 5739
spec 11440 5 11441
subst 11417 11426 11419 11437 11442
subst 11417 11419 11363 11424 11443
refl 11412
law 11445
subst 11416 11411 11363 11444 11446
+ 11384 1
+ 11382 11438
= 11448 11449
* 272 272
* 132 11451
* 17 11452
+ 11453 5
+ 11454 1
+ 11453 8
= 11455 11456
all 11457
spec 23 11361 1740
spec 11458 11362 11459
spec 11450 5 11460
subst 11410 11412 11364 11447 11461
refl 11405
law 11463
subst 11409 11404 11364 11462 11464
+ 11385 1
+ 4757 11448
= 11466 11467
* 17 4760
+ 11469 5
+ 11470 1
+ 11469 8
= 11471 11472
all 11473
spec 23 11358 1740
spec 11474 11374 11475
spec 11468 5 11476
subst 11403 11405 11365 11465 11477
refl 11398
law 11479
subst 11402 11397 11365 11478 11480
+ 11386 1
+ 11379 11466
= 11482 11483
* 17 874
+ 11485 5
+ 11486 1
+ 11485 8
= 11487 11488
all 11489
spec 23 11357 1740
spec 11490 11375 11491
spec 11484 5 11492
subst 11396 11398 11366 11481 11493
refl 11391
law 11495
subst 11395 11390 11366 11494 11496
+ 11387 1
+ 3848 11482
= 11498 11499
+ 11425 1
+ 4085 8
= 11501 11502
all 11503
spec 23 64 1740
spec 11504 11376 11505
spec 11500 5 11506
subst 11389 11391 11367 11497 11507
= 11371 42
= 11370 1
+ 11358 17
+ 64 11511
* 11512 5655
+ 4757 117
+ 3848 11514
* 11515 5711
= 11516 1
+ 64 11357
+ 11518 11375
+ 3848 11379
+ 11520 1
+ 3848 11401
= 11521 11522
spec 11504 11357 11505
spec 11523 11375 11524
* 64 5655
* 11511 5655
+ 11526 11527
* 3848 5711
* 11514 5711
+ 11529 11530
= 11531 1
+ 11518 11527
+ 11520 11530
= 11534 11521
= 11530 1
+ 11358 11361
+ 11537 11362
+ 4757 11382
+ 11539 1
+ 4757 11415
= 11540 11541
spec 11474 11361 11475
spec 11542 11362 11543
* 11358 5655
* 17 5655
+ 11545 11546
* 4757 5711
* 117 5711
+ 11548 11549
= 11550 1
+ 11537 11546
+ 11539 11549
= 11553 11540
= 11549 1
+ 10753 4085
* 117 51
+ 11557 4756
= 11558 11431
spec 53 17 1740
refl 11556
law 11561
subst 11559 10753 17 11560 11562
* 117 309
+ 11557 331
= 11564 11565
* 132 8
+ 2384 1418
= 11567 11568
all 11569
spec 74 17 1740
spec 11570 51 11571
spec 11566 117 11572
subst 11555 11556 11362 11563 11573
refl 11552
law 11575
subst 11554 11546 11362 11574 11576
+ 1 11549
= 11550 11578
= 11548 1
* 11358 51
* 11358 117
+ 11581 11582
* 4757 51
* 4757 132
+ 11584 11585
= 11586 1
+ 11358 11582
+ 4757 11585
= 11589 11408
= 11585 1
* 4085 117
* 1 11592
* 4756 132
* 5 11594
= 11595 59
* 4756 1
* 117 1418
= 11597 11598
all 5603
spec 86 17 1740
spec 11600 117 11601
spec 11599 117 11602
refl 11593
law 11604
subst 11596 11592 11360 11603 11605
* 4757 1
* 5 11597
= 11607 11608
spec 85 4085 5592
spec 11609 117 11610
subst 11591 11593 11361 11606 11611
refl 11588
law 11613
subst 11590 11582 11361 11612 11614
+ 1 11585
= 11586 11616
spec 53 11358 1740
refl 11583
law 11619
subst 11617 11581 11358 11618 11620
subst 11587 11588 11537 11615 11621
* 4757 309
+ 11584 11607
= 11623 11624
* 11469 8
* 11469 5
* 11469 1
+ 11627 11628
= 11626 11629
all 11630
spec 74 11358 1740
spec 11631 51 11632
spec 11625 117 11633
subst 11580 11583 11537 11622 11634
refl 11547
law 11636
subst 11579 11545 11537 11635 11637
subst 11551 11552 11538 11577 11638
* 11514 1
+ 11607 331
= 11640 11641
* 11470 1
+ 11628 59
= 11643 11644
all 11645
spec 80 11358 1740
spec 11646 17 11647
spec 11642 5655 11648
subst 11536 11547 11538 11639 11649
subst 11536 11538 11375 11544 11650
refl 11533
law 11652
subst 11535 11527 11375 11651 11653
+ 1 11530
= 11531 11655
= 11529 1
* 64 51
* 64 117
+ 11658 11659
* 3848 51
* 3848 132
+ 11661 11662
= 11663 1
+ 64 11659
+ 3848 11662
= 11666 11394
* 3848 1
* 5 70
= 11668 11669
spec 85 5 5592
spec 11670 117 11671
refl 11665
law 11673
subst 11667 11659 11357 11672 11674
+ 1 11662
= 11663 11676
spec 53 64 1740
refl 11660
law 11679
subst 11677 11658 64 11678 11680
subst 11664 11665 11518 11675 11681
* 3848 309
+ 11661 11668
= 11683 11684
* 4085 8
* 4085 5
* 4085 1
+ 11687 11688
= 11686 11689
all 11690
spec 74 64 1740
spec 11691 51 11692
spec 11685 117 11693
subst 11657 11660 11518 11682 11694
refl 11528
law 11696
subst 11656 11526 11518 11695 11697
subst 11532 11533 11519 11654 11698
* 11515 1
+ 11668 11640
= 11700 11701
* 11425 1
+ 11688 59
= 11703 11704
all 11705
spec 80 64 1740
spec 11706 11511 11707
spec 11702 5655 11708
subst 11517 11528 11519 11699 11709
subst 11517 11519 11377 11525 11710
* 11512 376
* 11515 638
= 11713 11700
= 638 1
spec 11143 51 11144
= 1 5723
= 5723 1
= 10928 198
add0 117
law 11720
refl 5690
law 11722
subst 11719 5436 117 11721 11723
addS 117 0
law 11725
subst 11718 5690 376 11724 11726
refl 5686
law 11728
subst 11717 5686 376 11727 11729
subst 11715 5686 5655 11716 11730
refl 11712
law 11732
subst 11714 376 5655 11731 11733
* 1 638
= 11370 11735
= 11369 1
+ 64 11358
+ 11738 17
+ 3848 4757
+ 11740 1
+ 3848 11408
= 11741 11742
spec 11504 11358 11505
spec 11743 17 11744
= 11369 5682
= 11368 1
* 1 11418
* 5 25
+ 3848 59
= 11749 11750
spec 73 5 10803
spec 11751 4085 11752
= 11368 59
= 11353 1
= 11353 42
spec 4782 17 4783
refl 522
law 11758
subst 11756 426 4085 11757 11759
subst 11755 11425 11418 11434 11760
refl 525
law 11762
subst 11754 522 11418 11761 11763
subst 11747 11748 11738 11753 11764
refl 526
law 11766
subst 11746 525 11738 11765 11767
subst 11737 11739 11512 11745 11768
refl 527
law 11770
subst 11736 526 11512 11769 11771
subst 11510 11712 11513 11734 11772
subst 11510 11513 11377 11711 11773
refl 528
law 11775
subst 11509 527 11377 11774 11776
subst 11373 11378 11367 11508 11777
subst 11372 528 11367 11778 11776
+ 11361 11418
+ 11358 11780
+ 11357 11781
+ 64 11782
+ 17 11783
+ 17 4756
+ 11382 11785
+ 4757 11786
+ 11379 11787
+ 3848 11788
+ 117 11789
= 11790 1
+ 17 11782
+ 64 11792
+ 117 11788
+ 3848 11794
= 11795 11394
= 11794 1
+ 17 11781
+ 11357 11798
+ 117 11787
+ 11379 11800
= 11801 11401
= 11800 1
+ 17 11780
+ 11358 11804
+ 117 11786
+ 4757 11806
= 11807 11408
= 11806 1
+ 11361 11419
+ 117 11785
+ 11382 11811
= 11812 11415
refl 11810
law 11814
subst 11813 11419 11363 11424 11815
+ 117 11415
+ 11382 118
= 11817 11818
spec 5719 11361 5720
spec 11819 11418 11820
subst 11809 11810 11364 11816 11821
refl 11805
law 11823
subst 11808 11804 11364 11822 11824
+ 117 11408
+ 4757 118
= 11826 11827
spec 5719 11358 5720
spec 11828 11780 11829
subst 11803 11805 11365 11825 11830
refl 11799
law 11832
subst 11802 11798 11365 11831 11833
+ 117 11401
+ 11379 118
= 11835 11836
spec 5719 11357 5720
spec 11837 11781 11838
subst 11797 11799 11366 11834 11839
refl 11793
law 11841
subst 11796 11792 11366 11840 11842
+ 117 11394
+ 3848 118
= 11844 11845
spec 5719 64 5720
spec 11846 11782 11847
subst 11791 11793 11367 11843 11848
= 11355 118
= 11354 1
+ 1 1048
+ 51 11852
* 11853 11418
+ 5 4763
+ 51 11855
* 11856 11785
= 11857 1
+ 11357 11537
+ 64 11859
+ 11418 11860
+ 11379 11539
+ 3848 11862
+ 11785 11863
= 11864 1
+ 11361 4085
+ 11358 11866
+ 11357 11867
+ 64 11868
+ 5 11869
+ 11382 4756
+ 4757 11871
+ 11379 11872
+ 3848 11873
+ 17 11874
= 11875 1
+ 5 11868
+ 64 11877
+ 17 11873
+ 3848 11879
= 11880 11394
= 11879 1
+ 5 11867
+ 11357 11883
+ 17 11872
+ 11379 11885
= 11886 11401
= 11885 1
+ 5 11866
+ 11358 11889
+ 17 11871
+ 4757 11891
= 11892 11408
+ 17 11415
+ 11382 25
= 11894 11895
spec 10997 11361 10998
spec 11896 4085 11897
refl 11890
law 11899
subst 11893 11889 11780 11898 11900
+ 17 11408
+ 4757 25
= 11902 11903
spec 10997 11358 10998
spec 11904 11866 11905
subst 11888 11890 11781 11901 11906
refl 11884
law 11908
subst 11887 11883 11781 11907 11909
+ 17 11401
+ 11379 25
= 11911 11912
spec 10997 11357 10998
spec 11913 11867 11914
subst 11882 11884 11782 11910 11915
refl 11878
law 11917
subst 11881 11877 11782 11916 11918
+ 17 11394
+ 3848 25
= 11920 11921
spec 10997 64 10998
spec 11922 11868 11923
subst 11876 11878 11783 11919 11924
+ 4085 11860
+ 5 11926
+ 4756 11863
+ 17 11928
= 11929 25
= 11928 1
+ 4085 11859
+ 64 11932
+ 4756 11862
+ 3848 11934
= 11935 11394
= 11934 1
+ 4085 11537
+ 11357 11938
+ 4756 11539
+ 11379 11940
= 11941 11401
= 11940 1
+ 4085 11361
+ 11358 11944
+ 4756 11382
+ 4757 11946
= 11947 11408
spec 11432 11361 11433
refl 11945
law 11950
subst 11948 11944 11866 11949 11951
+ 4756 11408
+ 4757 11430
= 11953 11954
+ 4760 8
+ 4760 1
+ 5 11957
= 11956 11958
all 11959
spec 34 4085 1740
spec 11960 11358 11961
spec 11955 11361 11962
subst 11943 11945 11867 11952 11963
refl 11939
law 11965
subst 11942 11938 11867 11964 11966
+ 4756 11401
+ 11379 11430
= 11968 11969
spec 11960 11357 11961
spec 11970 11537 11971
subst 11937 11939 11868 11967 11972
refl 11933
law 11974
subst 11936 11932 11868 11973 11975
+ 4756 11394
+ 3848 11430
= 11977 11978
spec 11960 64 11961
spec 11979 11859 11980
subst 11931 11933 11869 11976 11981
refl 11927
law 11983
subst 11930 11926 11869 11982 11984
+ 11785 1
+ 17 11430
= 11986 11987
spec 10657 4085 10658
spec 11988 11860 11989
subst 11865 11927 11870 11985 11990
subst 11865 11870 11783 11925 11991
* 51 11418
* 11852 11418
+ 11993 11994
* 51 11785
* 11855 11785
+ 11996 11997
= 11998 1
+ 11418 11994
+ 11785 11997
= 12001 11986
= 11997 1
+ 11357 11361
+ 11738 12004
+ 11379 11382
+ 11740 12006
= 12007 1
+ 11358 12004
+ 64 12009
+ 4757 12006
+ 3848 12011
= 12012 11394
+ 4757 11401
+ 11379 11408
= 12014 12015
+ 11469 1
+ 5 12017
= 11472 12018
all 12019
spec 34 11358 1740
spec 12020 11357 12021
spec 12016 11361 12022
refl 12010
law 12024
subst 12013 12009 11859 12023 12025
spec 11743 12004 11744
subst 12008 12010 11860 12026 12027
* 1048 11418
+ 11748 12029
* 5 11785
* 4763 11785
+ 12031 12032
= 12033 1
+ 11738 12029
+ 11740 12032
= 12036 11741
= 12032 1
* 1048 5
* 1048 4085
+ 12039 12040
* 4763 17
* 4763 4756
+ 12042 12043
= 12044 1
+ 11357 12040
+ 11379 12043
= 12047 11401
= 12043 1
* 117 4085
* 1 12050
* 132 4756
* 5 12052
= 12053 59
= 12052 1
* 426 117
* 4746 132
= 12057 2505
refl 12056
law 12059
subst 12058 426 4085 11757 12060
= 1 12057
* 4746 1
* 132 331
= 12063 12064
spec 4795 17 4796
spec 12065 117 12066
subst 12062 12056 12050 12067 12060
subst 12055 12056 11592 12061 12068
subst 12055 11592 11360 11603 12069
refl 12051
law 12071
subst 12054 12050 11360 12070 12072
spec 5591 4085 5593
subst 12049 12051 11361 12073 12074
refl 12046
law 12076
subst 12048 12040 11361 12075 12077
+ 1 12043
= 12044 12079
= 12042 1
* 1 153
* 5 151
= 12083 59
refl 12082
law 12085
subst 12084 153 4768 4784 12086
spec 5591 5 5593
subst 12081 12082 11357 12087 12088
refl 12041
law 12090
subst 12080 12039 11357 12089 12091
subst 12045 12046 12004 12078 12092
* 4763 25
+ 12042 5589
= 12094 12095
* 4765 8
* 4765 5
* 4765 1
+ 12098 12099
= 12097 12100
all 12101
spec 74 1048 1740
spec 12102 5 12103
spec 12096 4085 12104
subst 12038 12041 12004 12093 12105
refl 12035
law 12107
subst 12037 12029 12004 12106 12108
+ 1 12032
= 12033 12110
refl 12030
law 12112
subst 12111 11748 11738 11753 12113
subst 12034 12035 12005 12109 12114
* 11855 1
+ 59 5589
= 12116 12117
spec 79 1048 10828
spec 12118 11418 12119
subst 12003 12030 12005 12115 12120
subst 12003 12005 11860 12028 12121
refl 12000
law 12123
subst 12002 11994 11860 12122 12124
+ 1 11997
= 11998 12126
= 11996 1
* 51 4085
+ 238 12129
* 51 4756
+ 6389 12131
= 12132 1
+ 5 12129
+ 17 12131
= 12135 25
spec 56 4085 1740
refl 12134
law 12138
subst 12136 12129 4085 12137 12139
+ 1 12131
= 12132 12141
spec 56 5 1740
refl 12130
law 12144
subst 12142 238 5 12143 12145
subst 12133 12134 11418 12140 12146
* 51 25
+ 6389 55
= 12148 12149
* 51 8
+ 238 55
= 12151 12152
all 12153
spec 74 51 1740
spec 12154 5 12155
spec 12150 4085 12156
subst 12128 12130 11418 12147 12157
refl 11995
law 12159
subst 12127 11993 11418 12158 12160
subst 11999 12000 11861 12125 12161
* 11856 1
+ 55 12116
= 12163 12164
spec 10917 11852 10918
spec 12165 11418 12166
subst 11858 11995 11861 12162 12167
subst 11858 11861 11783 11992 12168
* 11853 522
* 11856 11353
= 12171 12163
refl 12170
law 12173
subst 12172 522 11418 11761 12174
* 1 11353
= 11354 12176
= 743 1
+ 11852 51
+ 11855 51
= 12180 1
+ 51 1048
+ 1 12182
+ 5 309
+ 51 8
= 12184 12185
spec 34 1 1740
spec 33 51 12187
spec 12186 1048 12188
+ 1048 51
+ 1 12190
+ 4763 51
+ 5 12192
= 12193 8
+ 4763 1
+ 1 4763
= 12195 12196
spec 15 1048 1740
spec 12197 51 12198
refl 12191
law 12200
subst 12194 12190 12182 12199 12201
+ 11855 1
+ 5 12195
= 12203 12204
spec 22 1048 10699
spec 12205 51 12206
subst 12181 12191 12183 12202 12207
subst 12181 12183 11853 12189 12208
s 11852
= 1 12180
+ 11852 0
s 12212
+ 11855 0
s 12214
= 12215 198
add0 11852
law 12217
refl 12213
law 12219
subst 12216 12212 11852 12218 12220
addS 11852 0
law 12222
subst 12181 12213 12210 12221 12223
refl 12179
law 12225
subst 12211 12179 12210 12224 12226
= 743 198
= 645 1
* 5655 1
* 5711 5
= 12231 1
+ 55 331
+ 238 2384
= 12234 1
+ 1 331
+ 5 2384
= 12237 8
refl 12236
law 12239
subst 12238 331 1048 5596 12240
+ 1 2384
= 12234 12242
refl 12233
law 12244
subst 12243 55 1 11288 12245
subst 12235 12236 11852 12241 12246
* 5711 1
+ 55 1418
= 12248 12249
spec 10917 117 10918
spec 12250 1 12251
subst 12232 12233 11852 12247 12252
= 645 64
refl 381
law 12255
subst 12254 376 5655 11731 12256
subst 12229 12230 11852 12253 12257
refl 521
law 12259
subst 12228 381 11852 12258 12260
subst 12178 12210 12179 12227 12261
subst 12178 12179 11853 12209 12262
refl 523
law 12264
subst 12177 521 11853 12263 12265
subst 11851 12170 11854 12175 12266
subst 11851 11854 11783 12169 12267
refl 524
law 12269
subst 11850 523 11783 12268 12270
subst 11356 11784 11367 11849 12271
subst 11356 11367 528 11779 12272
gen 12273
gen 12274
gen 12275
gen 12276
mp 533 11352 12277
intro 12278
imp 500 10120
all 12280
imp 12281 89
all 12282
imp 12283 89
imp 209 12284
all 12285
spec 12285 1 1740
spec 97 1 1740
mp 97 12287 12288
intro 12289
imp 380 10120
all 12291
imp 12292 89
all 12293
imp 12294 89
imp 456 12295
imp 12285 12296
all 12297
= 7 0
imp 12299 89
all 12300
imp 12301 89
imp 12302 511
all 12303
imp 12304 89
all 12305
imp 12306 89
imp 102 12307
ind 12285
* 6 117
s 12310
* 12311 1
* 258 0
s 12313
= 12312 12314
imp 12315 89
all 12316
imp 12317 89
imp 12302 12318
all 12319
spec 12305 0 1740
spec 186 1 1740
imp 102 191
imp 256 12323
= 742 17
imp 12325 89
all 12326
imp 12327 89
imp 113 6500
imp 12328 12329
all 12330
spec 130 198 1740
spec 12331 0 12332
spec 12324 1 12333
mp 12302 12334 1740
mp 102 12335 2396
mp 185 12322 12336
intro 12337
dne 12338
intro 12339
gen 12340
mp 12320 12321 12341
intro 12342
intro 12343
mp 12308 12309 12344
spec 9314 5 9315
mp 107 12346 9317
mp 456 12347 1740
mp 209 1740 12348
= 7 638
imp 12350 89
all 12351
imp 12352 89
* 8795 17
s 12354
= 10130 12355
imp 12356 89
all 12357
imp 12358 89
imp 12353 12359
all 12360
imp 12361 89
all 12362
imp 12363 89
* 461 5
= 12365 10326
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
all 12370
= 118 117
imp 12372 89
all 12373
imp 12374 89
* 591 5
= 12376 10337
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 10111 12383
imp 10265 12384
imp 8793 12385
imp 8790 12386
imp 8352 3073
imp 322 12388
all 12389
* 762 5
s 10362
= 12391 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 456 12399
imp 8920 12400
imp 12390 12401
imp 8839 12402
all 12403
= 309 596
imp 12405 89
all 12406
imp 12407 89
imp 441 3129
imp 322 12409
all 12410
* 795 5
* 8061 1
s 12413
= 12412 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 456 12421
imp 452 12422
imp 12411 12423
imp 12408 12424
all 12425
all 12426
spec 477 117 1740
spec 12427 17 12428
spec 12404 17 12429
spec 12387 5 12430
mp 437 12431 1740
mp 448 12432 1740
spec 97 17 1740
mp 12375 12433 12434
mp 817 12435 1740
= 7 640
imp 12437 89
all 12438
imp 12439 89
* 10467 17
s 12441
= 10499 12442
imp 12443 89
all 12444
imp 12445 89
imp 12440 12446
all 12447
imp 12448 89
all 12449
imp 12450 89
= 7 866
imp 12452 89
all 12453
imp 12454 89
* 9064 1
* 9095 17
s 12457
= 12456 12458
imp 12459 89
all 12460
imp 12461 89
imp 12455 12462
all 12463
imp 12464 89
all 12465
imp 12466 89
* 132 12442
+ 12468 17
* 10467 12469
s 12470
= 10499 12471
imp 12472 89
all 12473
imp 12474 89
imp 12440 12475
all 12476
* 17 10326
+ 12478 1
spec 12465 12479 1740
* 795 1
= 12481 5
imp 12482 89
all 12483
imp 12484 89
s 10576
* 10179 12486
* 117 12486
+ 12488 5
* 8795 12489
s 12490
= 1 12471
* 10467 1
s 12493
* 132 12494
+ 12495 1
* 10467 12496
s 12497
* 10469 12494
= 12498 12499
* 9095 1
s 12501
* 5 12502
+ 12503 1
* 9095 12504
s 12505
* 9095 5
s 12507
* 12508 12502
= 12506 12509
all 12510
spec 488 8795 1740
spec 12511 117 12512
spec 12500 5 12513
refl 12491
law 12515
subst 12492 12491 12487 12514 12516
imp 1912 89
* 10469 12442
= 10499 12519
imp 12520 89
all 12521
imp 12522 89
* 9095 272
s 12524
= 12481 12525
imp 12526 89
all 12527
imp 12528 89
* 12525 5
= 12481 12530
imp 12531 89
all 12532
imp 12533 89
imp 12529 12534
= 10419 17
imp 12536 89
all 12537
imp 12538 89
= 10419 69
imp 12540 89
all 12541
imp 12542 89
imp 12539 12543
all 12544
* 198 589
s 12546
spec 342 12547 1740
spec 12545 10179 12548
spec 12535 12486 12549
= 7 272
imp 12551 89
all 12552
imp 12553 89
= 12456 12525
imp 12555 89
all 12556
imp 12557 89
imp 10496 12558
spec 12559 1 1740
spec 214 132 10063
spec 345 1 1740
spec 344 132 12562
mp 12440 12563 1740
mp 3050 12561 12564
mp 12518 12565 1740
mp 12554 12560 12566
mp 10503 12550 12567
mp 12523 1740 12568
intro 12569
* 9095 117
s 12571
* 12525 12572
= 12456 12573
imp 12574 89
all 12575
imp 12576 89
subst 2214 1 132 1740 2216
* 866 767
s 12579
* 12580 1
= 12581 5
imp 12582 89
all 12583
imp 12584 89
* 12486 10179
= 1 12519
* 10469 1
* 1 10469
= 12588 12589
spec 66 10179 1740
spec 12590 12486 12591
refl 12487
law 12593
subst 12587 12487 12586 12592 12594
* 8031 1
= 12596 12442
imp 12597 89
all 12598
imp 12599 89
= 12581 12572
imp 12601 89
all 12602
imp 12603 89
* 12572 5
= 12581 12605
imp 12606 89
all 12607
imp 12608 89
imp 12604 12609
* 1286 800
s 12611
* 12612 1
= 12613 17
imp 12614 89
all 12615
imp 12616 89
= 12613 69
imp 12618 89
all 12619
imp 12620 89
imp 12617 12621
all 12622
spec 342 8002 1740
spec 12623 12486 12624
spec 12610 10179 12625
* 8002 17
= 12627 12486
spec 12598 17 1740
mp 12628 12629 1740
intro 12630
mp 12600 12626 12631
subst 12585 12586 12487 12595 12632
subst 12577 132 1 12578 12633
mp 12523 1740 12634
intro 12635
mp 12518 12570 12636
intro 12637
dne 12638
subst 12485 12487 12491 12517 12639
intro 12640
gen 12641
mp 12477 12480 12642
intro 12643
mp 12467 1740 12644
intro 12645
gen 12646
mp 12368 1740 12647
intro 12648
dne 12649
mp 12451 1740 12650
intro 12651
gen 12652
mp 12371 12436 12653
intro 12654
dne 12655
mp 12364 1740 12656
intro 12657
gen 12658
mp 12283 12349 12659
intro 12660
dne 12661
intro 12662
intro 12663
gen 12664
mp 12298 12345 12665
mp 12286 12290 12666
intro 12667
intro 12668
gen 12669
gen 12670
mp 520 12279 12671
intro 12672
s 153
* 17 12674
+ 12675 5
* 117 12676
s 12677
= 12678 1
* 17 17
* 5 12680
* 1 12681
+ 1369 3848
+ 12682 12683
+ 51 12684
s 426
* 12686 12674
= 1 12687
= 12687 1
+ 51 3848
+ 51 1369
* 12690 12691
+ 51 4085
+ 51 4768
* 12693 12694
= 12695 1
+ 12682 3848
+ 12691 12697
* 5 11360
+ 12699 4085
+ 12694 12700
= 12701 1
+ 1369 12697
+ 51 12703
+ 4768 12700
+ 51 12705
= 12706 309
+ 12699 1
+ 4768 12708
+ 4768 1
+ 12699 12710
= 12709 12711
+ 4748 8
+ 4748 1
+ 5 12714
= 12713 12715
all 12716
spec 34 1369 1740
spec 12717 12682 12718
spec 12712 3848 12719
refl 12704
law 12721
subst 12707 12703 12684 12720 12722
+ 12694 1
+ 51 12710
= 12724 12725
+ 10913 1
= 12727 12185
all 12728
spec 23 51 1740
spec 12729 1369 12730
spec 12726 12697 12731
subst 12702 12704 12685 12723 12732
* 51 12691
* 3848 12691
+ 12734 12735
* 51 12694
* 4085 12694
+ 12737 12738
= 12739 1
+ 12691 12735
+ 12694 12738
= 12742 12724
= 12738 1
+ 3848 12682
+ 4085 1
+ 1 4085
= 12746 12747
spec 15 3848 1740
spec 12748 12682 12749
* 3848 1369
+ 11661 12751
* 4085 51
* 4085 4768
+ 12753 12754
= 12755 1
+ 3848 12751
+ 4085 12754
= 12758 12746
= 12754 1
* 1 12680
* 5 12761
* 5 11359
* 17 12763
= 12764 1
* 64 12680
spec 11670 12680 11671
* 59 12680
* 69 11359
* 1 11359
= 12769 12770
= 70 1369
spec 66 5 1740
spec 12772 1 12773
refl 12768
law 12775
subst 12771 59 64 12774 12776
= 1 12769
spec 4776 1 4777
spec 84 12680 12779
subst 12778 12768 12762 12780 12776
subst 12765 12768 12766 12777 12781
subst 12765 12766 12682 12767 12782
* 17 1369
* 5 12784
* 117 4768
* 17 12786
= 12787 70
= 12786 1
* 1369 17
* 4768 1
* 5 331
= 12791 12792
spec 85 17 5592
spec 12793 17 12794
* 70 17
* 153 117
= 12797 1048
= 331 1048
spec 66 17 1740
spec 12799 1 12800
refl 12796
law 12802
subst 12798 70 1369 12801 12803
= 1 12797
spec 11600 1 11601
spec 4775 17 12806
subst 12805 12796 12784 12807 12803
subst 12789 12796 12790 12804 12808
subst 12789 12790 12761 12795 12809
refl 12785
law 12811
subst 12788 12784 12761 12810 12812
* 17 331
= 11688 12814
spec 4776 17 4777
spec 12815 1369 12816
subst 12760 12785 12762 12813 12817
subst 12760 12762 12682 12783 12818
refl 12757
law 12820
subst 12759 12751 12682 12819 12821
+ 1 12754
= 12755 12823
spec 53 3848 1740
refl 12752
law 12826
subst 12824 11661 3848 12825 12827
subst 12756 12757 12745 12822 12828
* 4085 309
+ 12753 11688
= 12830 12831
* 4756 8
+ 4759 11597
= 12833 12834
all 12835
spec 74 3848 1740
spec 12836 51 12837
spec 12832 1369 12838
subst 12744 12752 12745 12829 12839
subst 12744 12745 12697 12750 12840
refl 12741
law 12842
subst 12743 12735 12697 12841 12843
+ 1 12738
= 12739 12845
= 12737 1
* 51 51
* 51 1369
+ 12848 12849
* 51 4768
+ 12848 12851
= 12852 1
+ 51 12849
+ 51 12851
= 12855 309
spec 56 1369 1740
refl 12854
law 12858
subst 12856 12849 1369 12857 12859
+ 1 12851
= 12852 12861
spec 56 51 1740
refl 12850
law 12864
subst 12862 12848 51 12863 12865
subst 12853 12854 12691 12860 12866
* 51 309
+ 12848 55
= 12868 12869
spec 12154 51 12155
spec 12870 1369 12871
subst 12847 12850 12691 12867 12872
refl 12736
law 12874
subst 12846 12734 12691 12873 12875
subst 12740 12741 12698 12844 12876
* 12693 1
+ 55 11688
= 12878 12879
spec 10917 3848 10918
spec 12880 12691 12881
subst 12696 12736 12698 12877 12882
subst 12696 12698 12685 12733 12883
* 12690 479
* 12693 12674
= 12886 12878
= 12674 1
+ 1369 51
+ 1 4768
= 12710 12890
spec 15 1369 1740
spec 12891 51 12892
s 1369
+ 4768 51
= 1 12895
= 12895 1
+ 1369 0
s 12898
+ 4768 0
s 12900
= 12901 198
add0 1369
law 12903
refl 12899
law 12905
subst 12902 12898 1369 12904 12906
addS 1369 0
law 12908
subst 12897 12899 12894 12907 12909
refl 12889
law 12911
subst 12896 12889 12894 12910 12912
= 12674 198
refl 479
law 12915
subst 12914 70 1369 12801 12916
subst 12888 12894 12889 12913 12917
subst 12888 12889 12691 12893 12918
refl 12885
law 12920
subst 12887 479 12691 12919 12921
* 1 12674
= 12687 12923
= 12686 1
+ 3848 51
spec 12748 51 12749
s 3848
+ 4085 51
= 1 12929
= 12929 1
+ 3848 0
s 12932
+ 4085 0
s 12934
= 12935 198
add0 3848
law 12937
refl 12933
law 12939
subst 12936 12932 3848 12938 12940
addS 3848 0
law 12942
subst 12931 12933 12928 12941 12943
refl 12926
law 12945
subst 12930 12926 12928 12944 12946
= 12686 198
spec 12799 5 12800
refl 484
law 12950
subst 12948 69 3848 12949 12951
subst 12925 12928 12926 12947 12952
subst 12925 12926 12690 12927 12953
refl 485
law 12955
subst 12924 484 12690 12954 12956
subst 12689 12885 12692 12922 12957
subst 12689 12692 12685 12884 12958
subst 12688 485 12685 12959 12956
+ 12684 51
+ 4768 4085
+ 12699 12962
+ 12963 51
= 12964 1
+ 51 12683
+ 12682 12966
+ 12699 309
+ 51 12708
= 12968 12969
* 17 11381
+ 12971 8
+ 12971 1
+ 5 12973
= 12972 12974
all 12975
spec 34 12682 1740
spec 12976 51 12977
spec 12970 12683 12978
+ 12683 51
+ 12682 12980
+ 12962 51
+ 12699 12982
= 12983 12708
= 12982 1
+ 1369 12690
+ 4768 309
= 12987 12725
spec 12717 51 12718
spec 12988 3848 12989
+ 1369 12926
+ 4768 12929
= 12992 12710
refl 12991
law 12994
subst 12993 12926 12690 12927 12995
+ 12962 1
+ 4768 12746
= 12997 12998
+ 4748 5
+ 13000 1
= 13001 12713
all 13002
spec 23 1369 1740
spec 13003 3848 13004
spec 12999 51 13005
subst 12985 12991 12986 12996 13006
subst 12985 12986 12966 12990 13007
refl 12981
law 13009
subst 12984 12980 12966 13008 13010
+ 12963 1
+ 12699 12997
= 13012 13013
+ 12971 5
+ 13015 1
= 13016 12972
all 13017
spec 23 12682 1740
spec 13018 12683 13019
spec 13014 51 13020
subst 12965 12981 12967 13011 13021
subst 12965 12967 12685 12979 13022
s 12684
= 1 12964
+ 12684 0
s 13026
+ 12963 0
s 13028
= 13029 198
add0 12684
law 13031
refl 13027
law 13033
subst 13030 13026 12684 13032 13034
addS 12684 0
law 13036
subst 12965 13027 13024 13035 13037
refl 12961
law 13039
subst 13025 12961 13024 13038 13040
= 12678 198
= 12677 1
* 1 3848
+ 13044 5
+ 1 13045
* 17 13046
* 5 4085
+ 13048 17
+ 5 13049
* 117 13050
= 13051 1
* 17 13045
+ 70 13053
* 117 13049
+ 153 13055
= 13056 1
+ 1369 13053
+ 4768 13055
= 13059 12710
= 13055 1
* 17 13044
+ 13062 69
* 117 13048
+ 13064 426
= 13065 1
+ 12682 69
+ 12699 426
= 13068 12708
refl 13067
law 13070
subst 13069 69 3848 12949 13071
+ 1 426
= 13065 13073
= 13064 1
* 17 3848
* 1 13076
* 5 12050
= 13078 59
= 12050 1
* 3848 17
spec 12815 17 12816
* 69 17
= 12056 1048
refl 13083
law 13085
subst 13084 69 3848 12949 13086
= 1 12056
* 117 70
= 1225 13089
spec 11600 5 11601
spec 13090 17 13091
subst 13088 13083 13076 13092 13086
subst 13080 13083 13081 13087 13093
subst 13080 13081 12681 13082 13094
refl 13077
law 13096
subst 13079 13076 12681 13095 13097
* 1369 3848
spec 12793 3848 12794
* 70 3848
* 153 4085
= 13102 11358
refl 13101
law 13104
subst 13103 70 1369 12801 13105
= 1 13102
spec 4775 3848 12806
subst 13107 13101 13062 13108 13105
subst 13075 13101 13099 13106 13109
subst 13075 13099 13077 13100 13110
subst 13075 13077 12682 13098 13111
refl 13063
law 13113
subst 13074 13062 12682 13112 13114
subst 13066 13067 12697 13072 13115
+ 13048 1
* 117 13117
+ 13064 331
= 13118 13119
spec 11570 13044 11571
spec 13120 5 13121
subst 13061 13063 12697 13116 13122
refl 13058
law 13124
subst 13060 13053 12697 13123 13125
+ 1 13055
= 13056 13127
refl 13054
law 13129
subst 13128 70 1369 12801 13130
subst 13057 13058 12703 13126 13131
spec 11570 1 11571
spec 10766 13045 13133
subst 13052 13054 12703 13132 13134
subst 13052 12703 12684 12720 13135
= 12677 331
= 12676 1
+ 13045 1
+ 13049 5
= 13140 1
+ 13044 13
+ 13048 8
+ 5 13117
= 13143 13144
* 17 4756
+ 13146 8
+ 13146 1
+ 5 13148
= 13147 13149
all 13150
spec 34 13044 1740
spec 13151 1 13152
spec 13145 5 13153
+ 13044 8
+ 13048 18
= 13156 13117
refl 13155
law 13158
subst 13157 8 13 10955 13159
+ 13049 1
+ 13048 25
= 13161 13162
+ 13146 5
+ 13164 1
= 13165 13147
all 13166
spec 23 13044 1740
spec 13167 5 13168
spec 13163 1 13169
subst 13141 13155 13142 13160 13170
subst 13141 13142 13046 13154 13171
= 12676 13
= 12675 1
* 5 12691
* 17 12694
= 13176 1
+ 5 13044
spec 10089 13044 10090
* 5 1369
+ 10750 13180
* 17 4768
+ 10753 13182
= 13183 1
+ 5 13180
+ 17 13182
= 13186 25
= 13182 1
* 64 17
spec 11670 17 11671
* 59 17
* 69 117
= 13192 1048
refl 13191
law 13194
subst 13193 59 64 12774 13195
= 1 13192
spec 84 17 12779
subst 13197 13191 13180 13198 13195
subst 13188 13191 13189 13196 13199
subst 13188 13189 13044 13190 13200
refl 13185
law 13202
subst 13187 13180 13044 13201 13203
+ 1 13182
= 13183 13205
refl 13181
law 13207
subst 13206 10750 5 5403 13208
subst 13184 13185 13178 13204 13209
spec 10782 1369 10783
subst 13177 13181 13178 13210 13211
subst 13177 13178 13045 13179 13212
= 12675 70
refl 480
law 13215
subst 13214 479 12691 12919 13216
subst 13174 13175 13045 13213 13217
refl 481
law 13219
subst 13173 480 13045 13218 13220
subst 13138 13139 13046 13172 13221
refl 482
law 13223
subst 13137 481 13046 13222 13224
subst 13043 13047 12684 13136 13225
refl 483
law 13227
subst 13042 482 12684 13226 13228
subst 12679 13024 12961 13041 13229
subst 12679 12961 12685 13023 13230
subst 12679 12685 485 12960 13231
gen 13232
gen 13233
gen 13234
mp 489 12673 13235
intro 13236
* 7378 5
* 8002 1
s 13239
= 13238 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
= 58 272
imp 13248 89
all 13249
spec 8792 198 1740
spec 313 1 1740
mp 313 13251 13252
= 118 132
imp 13254 89
all 13255
imp 13256 89
imp 712 191
imp 8643 13258
spec 12331 17 12332
spec 13259 117 13260
+ 198 5
= 13262 17
spec 498 5 1740
+ 6 17
= 13265 1
+ 51 13
+ 173 5
= 1 13268
= 13268 1
+ 5653 5
= 13271 1
+ 51 18
= 13273 309
refl 12185
law 13275
subst 13274 8 13 10955 13276
+ 5653 1
+ 51 25
= 13278 13279
spec 12729 5 12730
spec 13280 1 13281
subst 13272 12185 13267 13277 13282
= 13268 13
= 173 1
+ 5 51
spec 10089 51 10090
= 1 5681
= 5681 1
+ 5 0
s 13290
= 5689 198
add0 5
law 13293
refl 13291
law 13295
subst 13292 13290 5 13294 13296
addS 5 0
law 13298
subst 13289 13291 6 13297 13299
refl 13286
law 13301
subst 13288 13286 6 13300 13302
subst 13285 13286 10913 13287 13303
refl 7
law 13305
subst 13284 6 10913 13304 13306
subst 13270 12727 13267 13283 13307
subst 13269 7 13267 13308 13306
+ 309 5
spec 12729 1 12730
spec 12728 5 13311
= 13265 42
= 6 1
+ 1 51
spec 15 1 1740
spec 14 51 13316
= 1 13286
= 13286 1
+ 1 0
s 13320
= 13291 198
add0 1
law 13323
refl 13321
law 13325
subst 13322 13320 1 13324 13326
addS 1 0
law 13328
subst 13319 13321 198 13327 13329
refl 13315
law 13331
subst 13318 13315 198 13330 13332
subst 13314 13315 309 13317 13333
refl 13262
law 13335
subst 13313 198 309 13334 13336
subst 13266 13310 13267 13312 13337
subst 13266 13267 7 13309 13338
subst 13266 7 17 1740 13339
mp 13263 13264 13340
intro 13341
mp 500 13261 13342
mp 13257 13343 1740
mp 10111 13253 13344
* 8942 5
s 12596
= 13346 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
* 7378 1
* 7377 7377
* 7377 13356
s 13357
= 13355 13358
imp 13359 89
all 13360
= 309 7377
imp 13362 89
all 13363
imp 13364 89
spec 424 457 1740
= 309 645
imp 13367 89
all 13368
imp 13369 89
imp 322 13370
imp 10273 13371
spec 329 173 1740
spec 13372 272 13373
mp 10269 13374 10304
mp 8839 13375 1740
mp 13365 13366 13376
* 640 767
s 13378
* 13379 5
s 12581
= 13380 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
* 638 17
* 638 8941
* 13389 13390
+ 13391 5
* 8942 13392
= 13393 13347
imp 13394 89
all 13395
imp 13396 89
* 376 7377
* 4985 13398
+ 13399 1
spec 13386 13400 1740
* 7378 13400
* 8002 13399
s 13403
= 13402 13404
spec 13395 13399 1740
= 13393 1
* 7378 13399
+ 13408 13355
* 8942 13391
+ 13410 13346
= 13411 1
+ 13408 13358
* 8941 8941
* 8941 13414
s 13415
+ 13410 13416
= 13417 1
* 590 13399
s 13419
+ 13408 13420
* 7940 13391
s 13422
+ 13410 13423
= 13424 1
+ 7378 590
* 13426 13399
s 13427
+ 8942 7940
* 13429 13391
s 13430
* 1 13391
s 13432
= 13431 13433
= 1 8031
= 8031 1
+ 376 173
* 13437 589
s 13438
+ 638 376
* 13440 596
s 13441
= 13442 1
+ 7377 590
s 13444
= 1 13429
+ 8942 1
+ 8941 1
s 13448
= 13447 13449
spec 11 7377 1740
spec 13450 590 13451
refl 13426
law 13453
subst 13446 13426 13445 13452 13454
= 13442 198
* 13440 1
+ 648 381
= 13457 13458
+ 640 5
* 13460 1
+ 9543 59
= 13461 13462
all 13463
spec 80 376 1740
spec 13464 173 13465
spec 13459 589 13466
refl 13439
law 13468
subst 13456 13438 13444 13467 13469
subst 13443 13445 13426 13455 13470
s 5485
= 8031 13472
+ 376 17
s 13474
= 1 13440
addS 376 17
law 13477
refl 13437
law 13479
subst 13476 13437 13475 13478 13480
= 640 198
+ 638 117
= 1 13483
refl 13474
law 13485
subst 13484 13474 132 1740 13486
refl 638
law 13488
subst 13482 132 13474 13487 13489
subst 10924 13475 13437 13481 13490
refl 8002
law 13492
subst 13473 638 13437 13491 13493
subst 13436 13439 13426 13471 13494
subst 13435 8002 13426 13495 13493
refl 13428
law 13497
subst 13434 13426 8002 13496 13498
+ 13408 13419
s 13500
+ 13410 13422
s 13502
= 13503 198
= 1 13430
* 13429 1
* 8942 1
* 7940 1
+ 13507 13508
= 13506 13509
+ 13379 5
* 13511 1
* 13379 1
+ 13513 59
= 13512 13514
all 13515
spec 80 7378 1740
spec 13516 590 13517
spec 13510 13399 13518
refl 13427
law 13520
subst 13505 13427 13500 13519 13521
refl 13501
law 13523
subst 13504 13500 13427 13522 13524
addS 13408 13419
law 13526
subst 13425 13501 13428 13525 13527
subst 13425 13428 13404 13499 13528
+ 13410 198
= 13417 13530
= 1 13422
= 13422 1
* 173 4985
* 589 13398
* 13534 13535
* 596 13390
* 1 13537
= 13538 13415
* 376 13389
= 1 13540
= 13540 1
* 173 5
* 376 13543
* 376 17
* 638 13545
= 13546 648
refl 13544
law 13548
subst 13547 13543 589 1740 13549
+ 13048 4768
+ 3848 13551
+ 5 13552
= 1 13546
= 13546 1
+ 5 3848
* 5655 13556
* 5711 11362
= 13558 1
+ 13556 13551
+ 11362 1
+ 17 12746
= 13561 13562
spec 10657 3848 10658
spec 13563 13551 13564
* 51 13556
* 117 13556
+ 13566 13567
* 51 11362
* 132 11362
+ 13569 13570
= 13571 1
+ 13556 13567
+ 11362 13570
= 13574 13561
= 13570 1
+ 4768 13048
+ 1 4748
= 12714 13578
spec 15 4768 1740
spec 13579 13048 13580
* 117 3848
+ 153 13582
* 132 4085
+ 151 13584
= 13585 1
+ 4768 13582
+ 4748 13584
= 13588 12714
= 13584 1
* 5 426
* 17 4746
= 13592 70
refl 13591
law 13594
subst 13593 426 4085 11757 13595
* 4768 17
spec 4772 17 4778
* 153 17
* 151 117
= 13600 1048
refl 13599
law 13602
subst 13601 153 4768 4784 13603
= 1 13600
spec 4790 17 4797
subst 13605 13599 13582 13606 13603
subst 13590 13599 13597 13604 13607
subst 13590 13597 13591 13598 13608
subst 13590 13591 13048 13596 13609
refl 13587
law 13611
subst 13589 13582 13048 13610 13612
+ 1 13584
= 13585 13614
refl 13583
law 13616
subst 13615 153 4768 4784 13617
subst 13586 13587 13577 13613 13618
* 132 25
+ 151 1418
= 13620 13621
* 272 8
+ 4791 1273
= 13623 13624
all 13625
spec 74 117 1740
spec 13626 5 13627
spec 13622 3848 13628
subst 13576 13583 13577 13619 13629
subst 13576 13577 13551 13581 13630
refl 13573
law 13632
subst 13575 13567 13551 13631 13633
+ 1 13570
= 13571 13635
= 13569 1
* 51 3848
+ 238 13638
+ 6389 12129
= 13640 1
+ 5 13638
+ 17 12129
= 13643 25
spec 56 3848 1740
refl 13642
law 13646
subst 13644 13638 3848 13645 13647
+ 1 12129
= 13640 13649
refl 13639
law 13651
subst 13650 238 5 12143 13652
subst 13641 13642 13556 13648 13653
spec 12150 3848 12156
subst 13637 13639 13556 13654 13655
refl 13568
law 13657
subst 13636 13566 13556 13656 13658
subst 13572 13573 13560 13634 13659
spec 12250 13556 12251
subst 13559 13568 13560 13660 13661
subst 13559 13560 13553 13565 13662
* 5655 13543
* 5711 13545
= 13665 12248
= 13545 1
* 5653 5
* 5655 17
= 13669 1
+ 238 69
+ 6389 426
= 13672 1
+ 5 69
+ 17 426
= 13675 25
refl 13674
law 13677
subst 13676 69 3848 12949 13678
= 13672 13073
refl 13671
law 13681
subst 13680 238 5 12143 13682
subst 13673 13674 13556 13679 13683
= 12230 12233
spec 10917 17 10918
spec 13685 5 13686
subst 13670 13671 13556 13684 13687
= 13545 1369
refl 13543
law 13690
subst 13689 173 5653 5701 13691
subst 13667 13668 13556 13688 13692
refl 13664
law 13694
subst 13666 13543 13556 13693 13695
* 1 13545
= 13546 13697
subst 13698 376 5655 11731 13549
subst 13555 13664 13557 13696 13699
subst 13555 13557 13553 13663 13700
subst 13554 13544 13553 13701 13549
+ 5 4768
* 5653 13703
+ 17 4748
* 5655 13705
= 13706 1
+ 3848 13048
+ 13703 13708
+ 4085 13146
+ 13705 13710
= 13711 1
+ 4768 13708
+ 5 13713
+ 4748 13710
+ 17 13715
= 13716 25
= 13715 1
+ 3848 13577
+ 4748 13146
+ 4085 13720
= 13721 12746
refl 13719
law 13723
subst 13722 13577 13551 13581 13724
+ 4748 12746
+ 4085 12714
= 13726 13727
+ 874 8
+ 874 1
+ 5 13730
= 13729 13731
all 13732
spec 34 4768 1740
spec 13733 3848 13734
spec 13728 13048 13735
subst 13718 13719 13552 13725 13736
refl 13714
law 13738
subst 13717 13713 13552 13737 13739
+ 13705 1
+ 17 12714
= 13741 13742
spec 10657 4768 10658
spec 13743 13708 13744
subst 13712 13714 13553 13740 13745
* 51 13703
* 17 13703
+ 13747 13748
* 51 13705
* 117 13705
+ 13750 13751
= 13752 1
+ 13703 13748
+ 13705 13751
= 13755 13741
= 13751 1
+ 69 13182
* 117 4748
+ 426 13759
= 13760 1
+ 3848 13182
+ 4085 13759
= 13763 12746
= 13759 1
* 3848 117
spec 12815 117 12816
* 426 132
= 13768 2505
refl 13192
law 13770
subst 13769 69 3848 12949 13771
= 1 13768
spec 13090 117 13091
subst 13773 13192 13182 13774 13771
subst 13765 13192 13766 13772 13775
subst 13765 13766 13048 13767 13776
refl 13762
law 13778
subst 13764 13182 13048 13777 13779
+ 1 13759
= 13760 13781
refl 13758
law 13783
subst 13782 69 3848 12949 13784
subst 13761 13762 13708 13780 13785
* 117 25
+ 426 331
= 13787 13788
spec 11570 5 11571
spec 13789 4768 13790
subst 13757 13758 13708 13786 13791
refl 13754
law 13793
subst 13756 13748 13708 13792 13794
+ 1 13751
= 13752 13796
= 13750 1
+ 238 12851
* 51 4748
+ 6389 13800
= 13801 1
+ 5 12851
+ 17 13800
= 13804 25
spec 56 4768 1740
refl 13803
law 13807
subst 13805 12851 4768 13806 13808
+ 1 13800
= 13801 13810
refl 13799
law 13812
subst 13811 238 5 12143 13813
subst 13802 13803 13703 13809 13814
spec 12150 4768 12156
subst 13798 13799 13703 13815 13816
refl 13749
law 13818
subst 13797 13747 13703 13817 13819
subst 13753 13754 13709 13795 13820
spec 13685 13703 13686
subst 13707 13749 13709 13821 13822
subst 13707 13709 13553 13746 13823
* 5653 4985
* 5655 13389
= 13826 12230
= 13389 1
* 5655 5
* 5711 17
= 13830 1
+ 238 153
+ 6389 151
= 13833 1
+ 5 153
+ 17 151
= 13836 25
refl 13835
law 13838
subst 13837 153 4768 4784 13839
+ 1 151
= 13833 13841
refl 13832
law 13843
subst 13842 238 5 12143 13844
subst 13834 13835 13703 13840 13845
spec 12250 5 12251
subst 13831 13832 13703 13846 13847
= 13389 1369
refl 4985
law 13850
subst 13849 376 5655 11731 13851
subst 13828 13829 13703 13848 13852
refl 13825
law 13854
subst 13827 4985 13703 13853 13855
* 1 13389
= 13540 13857
refl 13534
law 13859
subst 13858 173 5653 5701 13860
subst 13542 13825 13704 13856 13861
subst 13542 13704 13553 13824 13862
subst 13542 13553 13544 13702 13863
subst 13542 13544 7377 13550 13864
subst 13541 13534 7377 13865 13860
* 8941 1
= 13867 13415
= 1 13537
= 13537 1
* 589 376
* 13871 7377
* 596 638
* 13873 8941
* 1 8941
= 13874 13875
= 1892 5485
spec 66 589 1740
spec 13877 376 13878
refl 13872
law 13880
subst 13876 13871 7377 13879 13881
= 1 13874
* 13873 1
* 596 648
= 13884 13885
* 767 5
* 13887 1
* 767 59
= 13888 13889
all 13890
spec 86 589 1740
spec 13891 376 13892
spec 13886 7377 13893
subst 13883 13872 13535 13894 13881
subst 13870 13872 13356 13882 13895
refl 13535
law 13897
subst 13869 13535 13356 13896 13898
refl 13357
law 13900
subst 13868 13356 13535 13899 13901
subst 13539 7377 13534 13866 13902
* 13389 1
* 7940 13904
* 13540 1892
= 13905 13906
* 7986 59
* 645 1967
= 13908 13909
all 13910
* 6303 59
* 1021 70
= 13912 13913
all 13914
all 13915
spec 432 173 1740
spec 13916 589 13917
spec 13911 4985 13918
spec 13907 13398 13919
subst 13533 13536 13357 13903 13920
refl 13419
law 13922
subst 13532 13419 13357 13921 13923
refl 13413
law 13925
subst 13531 13357 13419 13924 13926
subst 13418 13421 13404 13529 13927
+ 13410 1
= 13411 13929
refl 13409
law 13931
subst 13930 13355 13358 1740 13932
subst 13412 13413 13404 13928 13933
+ 13391 1
* 8942 13935
+ 13410 13507
= 13936 13937
* 13379 8
+ 13380 13513
= 13939 13940
all 13941
spec 74 7378 1740
spec 13942 13399 13943
spec 13938 1 13944
subst 13407 13409 13404 13934 13945
mp 13405 13406 13946
intro 13947
mp 13397 13401 13948
intro 13949
mp 13388 1740 13950
intro 13951
gen 13952
mp 13361 13377 13953
intro 13954
dne 13955
mp 13354 1740 13956
intro 13957
gen 13958
mp 13250 13345 13959
intro 13960
dne 13961
mp 13247 1740 13962
intro 13963
gen 13964
mp 455 1740 13965
intro 13966
dne 13967
intro 13968
intro 13969
intro 13970
intro 13971
gen 13972
gen 13973
gen 13974
gen 13975
mp 478 13237 13976
intro 13977
* 4746 69
= 13979 1
* 117 83
* 117 69
* 132 13982
= 13983 1
* 117 11669
* 151 153
= 1 13986
spec 4790 70 4797
refl 428
law 13989
subst 13987 428 13985 13988 13990
= 13983 1418
= 13982 1
* 17 153
= 1 13994
= 13994 1
= 13994 70
refl 11669
law 13998
subst 13997 70 1369 12801 13999
subst 13996 13180 13044 13201 14000
subst 13995 11669 13044 14001 13999
* 17 64
= 13582 1
* 1 69
= 13591 59
refl 14005
law 14007
subst 14006 69 3848 12949 14008
* 1369 5
spec 12793 5 12794
* 70 5
= 13599 1369
refl 14012
law 14014
subst 14013 70 1369 12801 14015
= 1 13599
spec 4775 5 12806
subst 14017 14012 14003 14018 14015
subst 14004 14012 14010 14016 14019
subst 14004 14010 14005 14011 14020
subst 14004 14005 13044 14009 14021
= 13982 331
refl 83
law 14024
subst 14023 59 64 12774 14025
subst 13993 14003 13044 14022 14026
subst 13993 13044 11669 14002 14027
refl 13981
law 14029
subst 13992 83 11669 14028 14030
subst 13984 13985 428 13991 14031
spec 12065 59 12066
subst 13980 13981 428 14032 14033
gen 14034
gen 14035
gen 14036
gen 14037
mp 433 13978 14038
intro 14039
spec 415 1 1740
mp 322 14041 1740
* 173 1
* 17 12680
s 14044
= 14043 14045
imp 14046 89
all 14047
imp 14048 89
s 59
* 6 14050
= 14051 419
spec 14047 14050 1740
s 64
* 198 14054
* 1 1
* 1 14056
s 14057
= 14055 14058
subst 1612 5 198 1740 2297
* 6 5
s 14061
* 7619 14062
= 14063 1
+ 14056 14057
+ 14056 14065
+ 14056 14066
+ 1 14067
+ 1 14068
+ 1 14069
+ 51 14070
+ 51 14071
* 198 198
* 198 14073
s 14074
* 6 6
* 6 14076
s 14077
= 1 14078
= 14078 1
+ 14071 51
+ 417 418
+ 417 14082
+ 417 14083
+ 5 14084
+ 5 14085
+ 5 14086
+ 51 14087
+ 14088 51
= 14089 1
+ 14070 51
+ 51 14091
+ 14087 51
+ 51 14093
= 14094 309
= 14093 1
+ 51 14069
+ 1 14097
spec 12186 14069 12188
+ 14069 51
+ 1 14100
+ 14086 51
+ 5 14102
= 14103 8
= 14102 1
+ 51 14068
+ 1 14106
spec 12186 14068 12188
+ 14068 51
+ 1 14109
+ 14085 51
+ 5 14111
= 14112 8
= 14111 1
+ 51 14067
+ 1 14115
spec 12186 14067 12188
+ 14067 51
+ 1 14118
+ 14084 51
+ 5 14120
= 14121 8
= 14120 1
+ 51 14066
+ 14056 14124
+ 417 309
+ 417 1
+ 51 14127
= 14126 14128
+ 12680 8
+ 12680 1
+ 5 14131
= 14130 14132
all 14133
spec 34 14056 1740
spec 14134 51 14135
spec 14129 14066 14136
+ 14066 51
+ 14056 14138
+ 14083 51
+ 417 14140
= 14141 14127
= 14140 1
+ 51 14065
+ 14056 14144
spec 14129 14065 14136
+ 14065 51
+ 14056 14147
+ 14082 51
+ 417 14149
= 14150 14127
= 14149 1
+ 51 14057
+ 14056 14153
spec 14129 14057 14136
+ 14057 51
+ 14056 14156
+ 418 51
+ 417 14158
= 14159 14127
+ 418 1
+ 1 418
= 14161 14162
spec 15 14057 1740
spec 14163 51 14164
refl 14157
law 14166
subst 14160 14156 14153 14165 14167
+ 14082 1
+ 417 14161
= 14169 14170
+ 12680 5
+ 14172 1
= 14173 14130
all 14174
spec 23 14056 1740
spec 14175 14057 14176
spec 14171 51 14177
subst 14152 14157 14154 14168 14178
subst 14152 14154 14144 14155 14179
refl 14148
law 14181
subst 14151 14147 14144 14180 14182
+ 14083 1
+ 417 14169
= 14184 14185
spec 14175 14065 14176
spec 14186 51 14187
subst 14143 14148 14145 14183 14188
subst 14143 14145 14124 14146 14189
refl 14139
law 14191
subst 14142 14138 14124 14190 14192
+ 14084 1
+ 417 14184
= 14194 14195
spec 14175 14066 14176
spec 14196 51 14197
subst 14123 14139 14125 14193 14198
subst 14123 14125 14115 14137 14199
refl 14119
law 14201
subst 14122 14118 14115 14200 14202
+ 14085 1
+ 5 14194
= 14204 14205
spec 22 14067 10699
spec 14206 51 14207
subst 14114 14119 14116 14203 14208
subst 14114 14116 14106 14117 14209
refl 14110
law 14211
subst 14113 14109 14106 14210 14212
+ 14086 1
+ 5 14204
= 14214 14215
spec 22 14068 10699
spec 14216 51 14217
subst 14105 14110 14107 14213 14218
subst 14105 14107 14097 14108 14219
refl 14101
law 14221
subst 14104 14100 14097 14220 14222
+ 14087 1
+ 5 14214
= 14224 14225
spec 22 14069 10699
spec 14226 51 14227
subst 14096 14101 14098 14223 14228
subst 14096 14098 14071 14099 14229
refl 14092
law 14231
subst 14095 14091 14071 14230 14232
+ 14088 1
+ 51 14224
= 14234 14235
spec 12729 14070 12730
spec 14236 51 14237
subst 14090 14092 14072 14233 14238
s 14071
= 1 14089
+ 14071 0
s 14242
+ 14088 0
s 14244
= 14245 198
add0 14071
law 14247
refl 14243
law 14249
subst 14246 14242 14071 14248 14250
addS 14071 0
law 14252
subst 14090 14243 14240 14251 14253
refl 14081
law 14255
subst 14241 14081 14240 14254 14256
= 14078 198
= 14077 1
+ 1 14056
+ 1 14260
+ 51 14261
* 309 14262
+ 5 417
+ 5 14264
+ 51 14265
* 10913 14266
= 14267 1
+ 1 14066
+ 14262 14269
+ 5 14083
+ 14266 14271
= 14272 1
+ 14261 14269
+ 51 14274
+ 14265 14271
+ 51 14276
= 14277 309
= 14276 1
+ 14260 14269
+ 1 14280
+ 14264 14271
+ 5 14282
= 14283 8
= 14282 1
+ 14056 14269
+ 1 14286
+ 417 14271
+ 5 14288
= 14289 8
+ 417 8
+ 5 14127
= 14291 14292
spec 14134 1 14135
spec 14293 14066 14294
refl 14287
law 14296
subst 14290 14286 14068 14295 14297
+ 14264 1
= 14299 14292
spec 22 14056 10699
spec 14300 14269 14301
subst 14285 14287 14069 14298 14302
refl 14281
law 14304
subst 14284 14280 14069 14303 14305
+ 14265 1
+ 5 14299
= 14307 14308
spec 22 14260 10699
spec 14309 14269 14310
subst 14279 14281 14070 14306 14311
refl 14275
law 14313
subst 14278 14274 14070 14312 14314
+ 14266 1
+ 51 14307
= 14316 14317
spec 12729 14261 12730
spec 14318 14269 14319
subst 14273 14275 14071 14315 14320
* 51 14262
* 1 14262
+ 14322 14323
* 51 14266
* 5 14266
+ 14325 14326
= 14327 1
+ 14262 14323
+ 14266 14326
= 14330 14316
= 14326 1
* 1 14261
+ 52 14333
* 5 14265
+ 10750 14335
= 14336 1
+ 1 14333
+ 5 14335
= 14339 8
= 14335 1
* 1 14260
+ 14056 14342
* 5 14264
+ 417 14344
= 14345 14127
* 5 8
+ 417 59
= 14347 14348
spec 73 1 10803
spec 14349 14056 14350
refl 14343
law 14352
subst 14346 14342 14065 14351 14353
spec 14349 14260 14350
subst 14341 14343 14066 14354 14355
refl 14338
law 14357
subst 14340 14333 14066 14356 14358
+ 1 14335
= 14336 14360
refl 14334
law 14362
subst 14361 52 1 2230 14363
subst 14337 14338 14269 14359 14364
spec 10817 14261 10818
subst 14332 14334 14269 14365 14366
refl 14329
law 14368
subst 14331 14323 14269 14367 14369
+ 1 14326
= 14327 14371
= 14325 1
* 51 14261
+ 12848 14374
* 51 14265
+ 12848 14376
= 14377 1
+ 51 14374
+ 51 14376
= 14380 309
= 14376 1
* 51 14260
+ 55 14383
* 51 14264
+ 238 14385
= 14386 1
+ 1 14383
+ 5 14385
= 14389 8
= 14385 1
* 51 14056
+ 55 14392
* 51 417
+ 238 14394
= 14395 1
+ 1 14392
+ 5 14394
= 14398 8
spec 56 14056 1740
refl 14397
law 14401
subst 14399 14392 14056 14400 14402
+ 1 14394
= 14395 14404
refl 14393
law 14406
subst 14405 55 1 11288 14407
subst 14396 14397 14260 14403 14408
spec 12154 1 12155
spec 12153 14056 14410
subst 14391 14393 14260 14409 14411
refl 14388
law 14413
subst 14390 14383 14260 14412 14414
+ 1 14385
= 14386 14416
refl 14384
law 14418
subst 14417 55 1 11288 14419
subst 14387 14388 14261 14415 14420
spec 12153 14260 14410
subst 14382 14384 14261 14421 14422
refl 14379
law 14424
subst 14381 14374 14261 14423 14425
+ 1 14376
= 14377 14427
refl 14375
law 14429
subst 14428 12848 51 12863 14430
subst 14378 14379 14262 14426 14431
spec 12870 14261 12871
subst 14373 14375 14262 14432 14433
refl 14324
law 14435
subst 14372 14322 14262 14434 14436
subst 14328 14329 14270 14370 14437
spec 10917 1 10918
spec 10916 14262 14439
subst 14268 14324 14270 14438 14440
subst 14268 14270 14071 14321 14441
* 309 14073
* 10913 14076
= 14444 10914
= 14076 1
* 309 309
* 10913 10913
= 14448 1
+ 309 14260
spec 12728 14260 13311
* 1 309
+ 12868 14452
* 51 10913
* 5 10913
+ 14454 14455
= 14456 1
+ 309 14452
+ 10913 14455
= 14459 12727
= 14455 1
+ 52 14056
+ 10750 417
+ 1 417
= 14463 14464
refl 14462
law 14466
subst 14465 52 1 2230 14467
spec 10817 1 10818
subst 14461 14462 14260 14468 14469
refl 14458
law 14471
subst 14460 14452 14260 14470 14472
+ 1 14455
= 14456 14474
= 14454 1
+ 12848 238
= 14477 1
+ 51 55
+ 51 238
= 14480 309
refl 14479
law 14482
subst 14481 55 1 11288 14483
+ 1 238
= 14477 14485
refl 12869
law 14487
subst 14486 12848 51 12863 14488
subst 14478 14479 309 14484 14489
spec 12870 1 12871
subst 14476 12869 309 14490 14491
refl 14453
law 14493
subst 14475 12868 309 14492 14494
subst 14457 14458 14450 14473 14495
spec 10916 309 14439
subst 14449 14453 14450 14496 14497
subst 14449 14450 14262 14451 14498
* 309 198
* 10913 6
= 14501 10914
refl 14500
law 14503
subst 14502 198 309 13334 14504
* 1 6
= 14076 14506
refl 14073
law 14508
subst 14507 198 309 13334 14509
subst 14446 14500 14447 14505 14510
subst 14446 14447 14262 14499 14511
refl 14443
law 14513
subst 14445 14073 14262 14512 14514
* 1 14076
= 14077 14516
refl 14074
law 14518
subst 14517 198 309 13334 14519
subst 14259 14443 14263 14515 14520
subst 14259 14263 14071 14442 14521
refl 14075
law 14523
subst 14258 14074 14071 14522 14524
subst 14080 14240 14081 14257 14525
subst 14080 14081 14072 14239 14526
subst 14079 14075 14072 14527 14524
+ 51 309
+ 51 14260
* 14529 14530
+ 51 10913
+ 51 14264
* 14532 14533
= 14534 1
+ 1 14269
+ 51 14536
+ 14530 14537
+ 5 14271
+ 51 14539
+ 14533 14540
= 14541 1
+ 14260 14537
+ 51 14543
+ 14264 14540
+ 51 14545
= 14546 309
= 14545 1
+ 14056 14537
+ 1 14549
+ 417 14540
+ 5 14551
= 14552 8
= 14551 1
+ 14056 14536
+ 51 14555
+ 417 14539
+ 51 14557
= 14558 309
= 14557 1
spec 14293 14269 14294
subst 14560 14287 14069 14298 14561
refl 14556
law 14563
subst 14559 14555 14069 14562 14564
spec 14129 14536 14136
subst 14554 14556 14097 14565 14566
refl 14550
law 14568
subst 14553 14549 14097 14567 14569
spec 14300 14537 14301
subst 14548 14550 14098 14570 14571
subst 14548 14098 14071 14099 14572
refl 14544
law 14574
subst 14547 14543 14071 14573 14575
+ 14533 1
+ 51 14299
= 14577 14578
spec 12729 14260 12730
spec 14579 14537 14580
subst 14542 14544 14072 14576 14581
* 51 14530
* 309 14530
+ 14583 14584
* 51 14533
* 10913 14533
+ 14586 14587
= 14588 1
+ 14530 14584
+ 14533 14587
= 14591 14577
= 14587 1
+ 1 14065
+ 14530 14594
+ 5 14082
+ 14533 14596
= 14597 1
+ 14260 14594
+ 51 14599
+ 14264 14596
+ 51 14601
= 14602 309
= 14601 1
+ 14056 14594
+ 1 14605
+ 417 14596
+ 5 14607
= 14608 8
spec 14293 14065 14294
refl 14606
law 14611
subst 14609 14605 14269 14610 14612
spec 14300 14594 14301
subst 14604 14606 14536 14613 14614
refl 14600
law 14616
subst 14603 14599 14536 14615 14617
spec 14579 14594 14580
subst 14598 14600 14537 14618 14619
* 1 14530
+ 14583 14621
* 5 14533
+ 14586 14623
= 14624 1
+ 14530 14621
+ 14533 14623
= 14627 14577
= 14623 1
+ 52 14342
+ 10750 14344
= 14631 1
+ 1 14342
+ 5 14344
= 14634 8
refl 14633
law 14636
subst 14635 14342 14065 14351 14637
+ 1 14344
= 14631 14639
refl 14630
law 14641
subst 14640 52 1 2230 14642
subst 14632 14633 14594 14638 14643
spec 10817 14260 10818
subst 14629 14630 14594 14644 14645
refl 14626
law 14647
subst 14628 14621 14594 14646 14648
+ 1 14623
= 14624 14650
= 14586 1
+ 12848 14383
+ 12848 14385
= 14654 1
+ 51 14383
+ 51 14385
= 14657 309
refl 14656
law 14659
subst 14658 14383 14260 14412 14660
= 14654 14416
refl 14653
law 14663
subst 14662 12848 51 12863 14664
subst 14655 14656 14530 14661 14665
spec 12870 14260 12871
subst 14652 14653 14530 14666 14667
refl 14622
law 14669
subst 14651 14583 14530 14668 14670
subst 14625 14626 14595 14649 14671
spec 10916 14530 14439
subst 14593 14622 14595 14672 14673
subst 14593 14595 14537 14620 14674
refl 14590
law 14676
subst 14592 14584 14537 14675 14677
+ 1 14587
= 14588 14679
refl 14585
law 14681
subst 14680 14583 14530 14668 14682
subst 14589 14590 14538 14678 14683
* 14532 1
+ 55 10914
= 14685 14686
spec 10917 309 10918
spec 14687 14530 14688
subst 14535 14585 14538 14684 14689
subst 14535 14538 14072 14582 14690
* 198 1
s 14692
* 14529 14693
* 14532 14062
= 14695 14685
= 14062 1
+ 14260 51
+ 14264 51
= 14699 1
+ 51 14056
+ 1 14701
spec 12186 14056 12188
+ 14056 51
+ 1 14704
+ 417 51
+ 5 14706
= 14707 8
= 14127 14464
spec 15 14056 1740
spec 14709 51 14710
refl 14705
law 14712
subst 14708 14704 14701 14711 14713
spec 14300 51 14301
subst 14700 14705 14702 14714 14715
subst 14700 14702 14530 14703 14716
s 14260
= 1 14699
+ 14260 0
s 14720
+ 14264 0
s 14722
= 14723 198
add0 14260
law 14725
refl 14721
law 14727
subst 14724 14720 14260 14726 14728
addS 14260 0
law 14730
subst 14700 14721 14718 14729 14731
refl 14698
law 14733
subst 14719 14698 14718 14732 14734
= 14062 198
= 14061 1
* 309 1
* 10913 5
= 14739 1
+ 55 14056
+ 238 417
= 14742 14464
refl 14741
law 14744
subst 14743 55 1 11288 14745
spec 10916 1 14439
subst 14740 14741 14260 14746 14747
= 14061 64
refl 14692
law 14750
subst 14749 198 309 13334 14751
subst 14737 14738 14260 14748 14752
refl 14693
law 14754
subst 14736 14692 14260 14753 14755
subst 14697 14718 14698 14735 14756
subst 14697 14698 14530 14717 14757
refl 14694
law 14759
subst 14696 14693 14530 14758 14760
* 1 14062
= 14063 14762
s 198
= 7619 1
+ 309 51
+ 10913 51
= 14767 1
+ 51 13315
+ 51 13286
= 14770 309
refl 14769
law 14772
subst 14771 13315 309 13317 14773
spec 12728 51 13311
subst 14768 14769 14529 14774 14775
s 309
= 1 14767
+ 309 0
s 14779
+ 10913 0
s 14781
= 14782 198
add0 309
law 14784
refl 14780
law 14786
subst 14783 14779 309 14785 14787
addS 309 0
law 14789
subst 14768 14780 14777 14788 14790
refl 14766
law 14792
subst 14778 14766 14777 14791 14793
= 7619 198
refl 14764
law 14796
subst 14795 198 309 13334 14797
subst 14765 14777 14766 14794 14798
subst 14765 14766 14529 14776 14799
* 14764 14693
refl 14801
law 14802
subst 14763 14764 14529 14800 14803
subst 14064 14694 14531 14761 14804
subst 14064 14531 14072 14691 14805
subst 14064 14072 14075 14528 14806
subst 14059 198 5 14060 14807
mp 14052 14053 14808
intro 14809
mp 14049 1740 14810
intro 14811
gen 14812
mp 201 14042 14813
intro 14814
dne 14815
intro 14816
gen 14817
mp 425 14040 14818
intro 14819
spec 203 1 1740
mp 322 2189 1740
mp 2185 14822 2217
intro 14823
mp 197 14821 14824
intro 14825
gen 14826
mp 416 14820 14827
intro 14828
imp 403 89
all 14830
= 9335 17
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 693 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
* 198 5
spec 393 14842 1740
spec 14841 17 14843
imp 701 89
all 14845
imp 14846 89
spec 14845 1 1740
imp 9342 701
* 458 1
+ 14850 5
= 14851 589
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 7102 14856
imp 14857 89
imp 14858 7111
all 14859
= 396 596
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 262 14865
imp 14866 89
= 596 264
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 262 14872
imp 14873 89
imp 14867 14874
all 14875
all 14876
spec 407 117 1740
spec 14877 17 14878
spec 14860 5 14879
spec 14849 1 14880
mp 403 14881 1740
mp 271 14848 14882
intro 14883
mp 14847 1740 14884
intro 14885
gen 14886
mp 14831 14844 14887
intro 14888
dne 14889
gen 14890
gen 14891
gen 14892
mp 414 14829 14893
intro 14894
mp 402 1740 9481
intro 14896
dne 14897
mp 262 1740 14898
mp 400 1740 1740
intro 14900
intro 14901
mp 402 1740 14902
intro 14903
dne 14904
spec 541 1 1740
= 1 9494
subst 14907 396 132 1740 9505
subst 4109 396 264 9506 14908
mp 265 14906 14909
intro 14910
mp 543 1740 14911
intro 14912
gen 14913
mp 399 14905 14914
intro 14915
dne 14916
mp 268 14899 14917
intro 14918
intro 14919
gen 14920
gen 14921
gen 14922
gen 14923
mp 408 14895 14924
intro 14925
= 382 173
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 380 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 392 14936
all 14937
= 7 173
imp 14939 89
all 14940
imp 14941 89
+ 14043 5
= 14943 0
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 14942 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
ind 392
+ 58 0
= 14955 0
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 313 14960
imp 14961 89
spec 14951 0 1740
mp 313 1740 13252
* 198 0
+ 14965 0
= 14966 0
spec 14957 0 1740
* 6 0
+ 14969 0
= 14970 1
mul0 198
law 14972
add0 14965
law 14974
subst 14971 14965 0 14973 14975
mp 14967 14968 14976
intro 14977
mp 14959 14964 14978
intro 14979
mp 14962 14963 14980
intro 14981
mp 14953 14954 14982
+ 648 5
= 14984 376
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 12353 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
mp 386 1740 1740
intro 14995
intro 14996
mp 388 1740 14997
intro 14998
dne 14999
+ 9543 5
= 15001 638
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 12440 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
= 6 376
imp 15012 89
= 7316 638
imp 15014 89
all 15015
imp 15016 89
+ 648 173
= 15018 376
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 15017 15023
imp 15024 89
spec 15009 6 1740
imp 13285 89
= 7321 5
imp 15028 89
all 15029
imp 15030 89
imp 15027 15031
imp 6500 15032
spec 215 6 1740
spec 15033 376 15034
mp 8664 15035 1740
mp 15013 15036 1740
mp 15017 1740 15037
+ 381 6
= 15039 173
spec 15020 1 1740
+ 645 173
= 15042 1
s 382
s 9527
= 15045 198
refl 15044
law 15047
subst 15046 382 17 1740 15048
addS 381 5
law 15050
subst 15043 15044 173 15049 15051
mp 15040 15041 15052
intro 15053
mp 15022 15038 15054
intro 15055
mp 15025 15026 15056
intro 15057
mp 15011 1740 15058
intro 15059
+ 648 0
= 15061 376
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 10273 15066
imp 15067 89
spec 15009 0 1740
spec 313 117 1740
mp 10273 1740 15070
* 376 198
+ 15072 0
= 15073 173
spec 15063 198 1740
+ 9966 0
= 15076 1
+ 381 376
= 9807 1
+ 64 1
+ 64 173
= 15080 15081
= 1 638
= 1 173
refl 6
law 15085
subst 15084 6 376 1740 15086
refl 376
law 15088
subst 15083 376 6 15087 15089
+ 58 6
refl 15091
law 15092
subst 15082 6 376 15090 15093
subst 15079 15039 173 15052 15094
mulS 376 1
law 15096
add0 15072
law 15098
subst 15077 15072 15078 15097 15099
subst 15077 15078 173 15095 15100
mp 15074 15075 15101
intro 15102
mp 15065 15071 15103
intro 15104
mp 15068 15069 15105
intro 15106
mp 15011 1740 15107
intro 15108
mp 15013 15060 15109
intro 15110
dne 15111
mp 15011 1740 15112
intro 15113
gen 15114
mp 385 15000 15115
intro 15116
dne 15117
intro 15118
mp 388 1740 9697
intro 15120
dne 15121
mp 380 15119 15122
mp 14994 1740 15123
intro 15124
gen 15125
mp 391 1740 15126
intro 15127
dne 15128
intro 15129
gen 15130
mp 14938 14983 15131
gen 15132
mp 394 14926 15133
intro 15134
= 8 376
imp 15136 89
all 15137
imp 15138 89
imp 15139 361
imp 322 15140
all 15141
imp 15142 365
imp 15143 89
imp 15144 89
imp 322 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 373 15150
all 15151
imp 221 89
all 15153
imp 15154 89
imp 15155 361
imp 322 15156
all 15157
imp 15158 205
imp 15159 89
imp 15160 89
imp 322 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
ind 373
= 59 173
imp 15168 89
all 15169
imp 15170 89
imp 15155 15171
imp 322 15172
all 15173
imp 107 89
imp 15174 15175
imp 15176 89
imp 15177 89
imp 313 15178
imp 15179 89
spec 15164 198 1740
= 309 0
imp 15182 89
all 15183
imp 15184 89
spec 186 0 1740
spec 2202 1 2203
spec 2201 0 15187
mp 322 15188 1740
mp 15155 15189 1740
mp 15185 15186 15190
intro 15191
dne 15192
intro 15193
intro 15194
gen 15195
mp 15174 1740 15196
mp 107 15197 9317
intro 15198
mp 15177 14964 15199
intro 15200
mp 15180 15181 15201
intro 15202
mp 15166 15167 15203
= 8 638
imp 15205 89
all 15206
imp 15207 89
imp 15208 361
imp 322 15209
all 15210
imp 712 89
imp 15211 15212
imp 15213 89
imp 15214 89
imp 322 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
* 5 173
= 309 15221
imp 15222 89
all 15223
imp 15224 89
* 17 376
= 59 15226
imp 15227 89
all 15228
imp 15229 89
imp 15139 15230
imp 322 15231
all 15232
= 118 15221
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15233 15238
imp 15239 89
imp 15240 89
imp 15225 15241
imp 15242 89
spec 15218 14506 1740
= 309 173
imp 15245 89
all 15246
imp 15247 89
spec 328 6 2549
mp 322 15249 1740
spec 313 5 1740
mp 15248 15250 15251
mp 15225 1740 15252
imp 15084 89
= 70 117
imp 15255 89
all 15256
imp 15257 89
= 70 153
imp 15259 89
all 15260
imp 15261 89
imp 15258 15262
spec 342 1 1740
spec 341 5 15264
spec 15263 173 15265
imp 441 493
imp 322 15267
spec 15268 1 1740
mp 322 15269 1740
spec 344 17 12562
spec 214 173 10063
mp 15139 15272 1740
mp 15254 15273 1740
mp 380 15271 15274
mp 357 15270 15275
mp 361 15266 15276
mp 15230 1740 15277
intro 15278
= 64 15221
spec 15228 5 1740
= 1369 15226
subst 2214 1 173 1740 2216
* 1 376
= 381 15284
spec 66 173 1740
spec 15285 5 15286
subst 15282 173 1 15283 15287
mp 15280 15281 15288
intro 15289
mp 15230 1740 15290
intro 15291
mp 15254 15279 15292
intro 15293
dne 15294
intro 15295
intro 15296
gen 15297
mp 15233 1740 15298
= 8 15221
imp 15300 89
all 15301
imp 15302 89
spec 2380 1 2381
spec 10218 14506 15304
mp 126 15305 1740
spec 352 1 1740
spec 351 6 15307
mp 15248 15308 15251
mp 15303 15306 15309
mp 15237 15299 15310
intro 15311
mp 15240 15253 15312
intro 15313
mp 15243 15244 15314
intro 15315
intro 15316
mp 126 1740 1740
intro 15318
intro 15319
mp 366 1740 15320
intro 15321
dne 15322
mp 126 15317 15323
intro 15324
mp 364 1740 1740
intro 15326
intro 15327
mp 366 1740 15328
intro 15329
dne 15330
mp 364 15325 15331
intro 15332
mp 367 1740 1740
intro 15334
intro 15335
mp 369 1740 15336
intro 15337
dne 15338
mp 367 15333 15339
intro 15340
mp 369 1740 8621
intro 15342
dne 15343
mp 322 15341 15344
intro 15345
mp 370 15346 1740
mp 15220 1740 15347
intro 15348
gen 15349
mp 372 1740 15350
intro 15351
dne 15352
intro 15353
gen 15354
mp 15152 15204 15355
gen 15356
mp 375 15135 15357
intro 15358
+ 10753 1
= 15360 69
imp 15361 89
all 15362
imp 15363 89
= 25 10753
imp 15365 89
all 15366
imp 15367 89
= 118 11557
imp 15369 89
all 15370
imp 15371 89
+ 11557 1
= 15373 5
imp 15374 89
all 15375
imp 15376 89
imp 15377 126
imp 15372 15378
spec 10219 10750 10220
spec 15379 59 15380
= 5 10750
spec 10070 10750 10071
= 1 10753
refl 10750
law 15385
subst 15384 10750 5 5403 15386
mp 15382 15383 15387
mp 15368 15381 15388
= 15373 153
imp 15390 89
all 15391
imp 15392 89
imp 322 15393
imp 12375 15394
= 152 2384
imp 15396 89
all 15397
imp 15398 89
imp 113 15399
imp 10265 15400
all 15401
+ 4803 1
= 15403 153
imp 15404 89
all 15405
imp 15406 89
imp 113 15407
imp 3079 15408
all 15409
all 15410
spec 162 5 1740
spec 15411 5 15412
spec 15402 51 15413
spec 15395 1 15414
mp 8656 15415 8658
mp 322 15416 1740
mp 15364 15389 15417
intro 15418
gen 15419
gen 15420
mp 353 15359 15421
intro 15422
+ 5681 1
= 15424 13286
imp 15425 89
all 15426
imp 15427 89
= 5736 18
imp 15429 89
all 15430
imp 15431 89
imp 15432 1319
all 15433
spec 171 5 1740
spec 15434 1 15435
spec 169 51 15436
= 174 13286
imp 15438 89
all 15439
imp 15440 89
= 15424 173
imp 15442 89
all 15443
imp 15444 89
+ 5686 1
= 15446 376
imp 15447 89
all 15448
imp 15449 89
= 15446 5
imp 15451 89
all 15452
imp 15453 89
imp 6500 15454
imp 15450 15455
+ 5723 1
= 15457 17
imp 15458 89
all 15459
imp 15460 89
= 15457 5
imp 15462 89
all 15463
imp 15464 89
imp 113 15465
imp 15461 15466
all 15467
spec 130 13286 1740
spec 15468 6 15469
spec 15456 13315 15470
= 13286 6
imp 13289 15454
spec 115 13286 1740
spec 15473 6 15474
subst 15084 6 10913 13304 15086
subst 13289 10913 6 15476 13287
mp 15472 15475 15477
mp 15445 15471 15478
= 7 13286
imp 15480 89
all 15481
imp 15482 89
= 742 173
imp 15484 89
all 15485
imp 15486 89
imp 191 6500
imp 15487 15488
spec 6513 198 6514
spec 15489 13315 15490
mp 178 15491 1740
= 198 13315
imp 13314 191
spec 115 198 1740
spec 15494 13315 15495
subst 13318 13315 309 13317 13332
subst 13314 309 13315 15497 13334
mp 15493 15496 15498
mp 15483 15492 15499
mp 15441 15479 15500
mp 15428 15437 15501
intro 15502
gen 15503
gen 15504
mp 346 15423 15505
intro 15506
= 1418 426
imp 15508 89
all 15509
imp 15510 89
* 117 64
= 15512 69
spec 15509 64 1740
* 132 3848
= 15515 1
* 331 5
* 2384 17
= 15518 1369
refl 15517
law 15520
subst 15519 331 17 1740 15521
= 1 15518
spec 5603 5 5604
subst 15523 15517 15512 15524 15521
subst 15516 15517 69 15522 15525
mp 15513 15514 15526
intro 15527
mp 15511 1740 15528
intro 15529
gen 15530
mp 334 1740 15531
intro 15532
dne 15533
intro 15534
gen 15535
gen 15536
gen 15537
mp 343 15507 15538
intro 15539
+ 12848 1
= 15541 69
imp 15542 89
all 15543
imp 15544 89
= 309 12848
imp 15546 89
all 15547
imp 15548 89
= 15541 5
imp 15550 89
all 15551
imp 15552 89
imp 15553 322
imp 15549 15554
spec 2202 12848 2203
spec 15555 59 15556
= 51 12848
imp 2238 322
spec 115 51 1740
spec 15559 12848 15560
= 1 12848
refl 12848
law 15563
subst 15562 12848 51 12863 15564
mp 15558 15561 15565
mp 15549 15557 15566
= 15541 153
imp 15568 89
all 15569
imp 15570 89
imp 322 15571
imp 570 15572
= 10284 2384
imp 15574 89
all 15575
imp 15576 89
imp 113 15577
imp 437 15578
all 15579
spec 10299 5 10300
spec 15580 51 15581
spec 15573 1 15582
mp 318 15583 1740
mp 322 15584 1740
mp 15545 15567 15585
intro 15586
intro 15587
gen 15588
gen 15589
mp 330 15540 15590
intro 15591
imp 102 313
spec 180 0 1740
spec 15593 1 15594
mp 102 15595 2396
gen 15596
mp 314 15592 15597
intro 15598
= 51 245
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
imp 243 15604
imp 15605 89
= 51 264
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 262 15611
imp 15612 89
s 4763
+ 15614 1
= 15615 278
imp 15616 89
all 15617
imp 15618 89
+ 283 4763
= 51 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15613 15627
imp 256 15628
all 15629
all 15630
imp 15606 89
imp 15631 15632
imp 15633 89
imp 15634 89
imp 15606 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
spec 305 51 1740
s 12848
= 237 15642
imp 15643 89
all 15644
imp 15645 89
* 1 15642
+ 15647 51
= 51 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15646 15653
imp 15654 89
* 173 51
s 15656
= 7 15657
imp 15658 89
all 15659
imp 15660 89
* 1 15657
+ 15662 5
= 51 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15661 15668
imp 15669 89
s 4768
+ 15671 1
* 276 51
s 15673
= 15672 15674
imp 15675 89
all 15676
imp 15677 89
* 1 15674
+ 15679 4768
= 51 15680
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 15678 15685
imp 15686 89
imp 15670 15687
imp 256 15688
all 15689
all 15690
imp 15655 89
imp 15691 15692
imp 15693 89
imp 15694 89
imp 15655 15695
imp 15696 89
spec 15638 51 1740
+ 236 0
= 15699 15642
spec 15644 0 1740
= 15699 1
+ 51 51
= 1 15642
= 15642 1
= 1 15703
= 15703 1
+ 51 0
s 15708
= 15709 198
add0 51
law 15711
refl 15709
law 15713
subst 15710 15708 51 15712 15714
addS 51 0
law 15716
subst 15707 15709 236 15715 15717
refl 15703
law 15719
subst 15706 15703 236 15718 15720
= 15642 198
refl 15642
law 15723
subst 15722 12848 51 12863 15724
subst 15705 236 15703 15721 15725
subst 15704 15642 15703 15726 15724
+ 15703 0
add0 15703
law 15729
= 15699 13320
refl 15699
law 15732
subst 15731 236 15703 15721 15733
subst 15702 15728 15703 15730 15734
subst 15702 15703 15642 15727 15735
mp 15700 15701 15736
intro 15737
mp 15646 1740 15738
* 0 15642
+ 15740 51
= 51 15741
spec 15650 0 1740
= 1 15741
= 15741 1
+ 0 51
spec 3 51 1740
= 15741 13315
= 15740 1
* 0 15703
spec 49 15703 1740
= 15740 48
refl 15740
law 15753
subst 15752 15642 15703 15726 15754
subst 15749 15750 0 15751 15755
refl 15741
law 15757
subst 15748 15740 0 15756 15758
subst 15745 15746 51 15747 15759
subst 15744 15741 51 15760 15758
mp 15742 15743 15761
intro 15762
mp 15652 15739 15763
intro 15764
mp 15655 1740 15765
mp 15691 1740 8720
mp 15655 15767 15765
intro 15768
mp 15694 15766 15769
intro 15770
mp 15697 15698 15771
intro 15772
mp 15640 15641 15773
intro 15774
gen 15775
mp 308 15599 15776
intro 15777
imp 122 89
= 226 225
= 225 4731
= 17 117
imp 15781 15782
imp 13257 15783
= 4731 226
imp 15785 1600
imp 1319 15786
all 15787
spec 231 5 1740
spec 15788 17 15789
spec 15784 1 15790
imp 15212 441
spec 211 17 1740
spec 15792 5 15793
mp 15779 15794 1740
mp 452 15791 15795
* 117 6
= 1 15797
refl 225
law 15799
subst 15798 225 226 1740 15800
mp 15780 15796 15801
subst 1612 5 17 15802 2297
mp 37 1740 15803
intro 15804
= 4731 225
imp 15806 6181
imp 137 15807
* 132 198
= 15809 226
imp 15810 2797
imp 2373 15811
all 15812
spec 231 17 1740
spec 15813 5 15814
spec 15808 1 15815
mp 122 15816 1740
mp 227 15817 1740
mp 37 1740 15818
intro 15819
mp 15779 15805 15820
intro 15821
dne 15822
intro 15823
gen 15824
gen 15825
gen 15826
mp 235 15778 15827
intro 15828
= 14506 0
= 132 133
= 1 10927
refl 5436
law 15833
subst 15832 5436 117 11721 15834
subst 15831 0 1 2217 15835
subst 3051 118 17 1740 15836
intro 15837
= 15080 0
= 11394 0
imp 15840 196
spec 223 64 1740
spec 15841 1 15842
+ 3848 5
= 15844 1
= 1 15221
mulS 1 5
law 15847
refl 14506
law 15849
subst 15846 14506 15080 15848 15850
subst 15845 14506 0 1740 15851
mp 15839 15843 15852
mp 196 15838 15853
intro 15854
+ 15797 14506
+ 15797 0
= 15856 15857
+ 1 15221
= 15859 13320
= 15221 0
imp 15860 15861
+ 1 15226
= 15863 13
= 15226 5
imp 15864 15865
all 15866
spec 46 14506 1740
spec 15867 0 15868
spec 15862 15797 15869
* 132 173
+ 15871 15221
= 15872 1
* 118 6
* 5735 173
= 15875 1
* 17 6
* 117 173
= 15878 1
+ 15871 0
= 1 15880
add0 15797
law 15882
refl 15857
law 15884
subst 15881 15857 15797 15883 15885
= 1 15871
refl 15797
law 15888
subst 15887 15797 15877 1740 15889
subst 15879 15797 15857 15886 15890
* 1 173
= 15875 15892
refl 15874
law 15894
subst 15893 118 17 1740 15895
subst 15876 15877 15857 15891 15896
+ 4768 117
+ 64 15898
+ 1 15899
= 1 15875
* 5682 10913
+ 5 132
* 15903 5653
= 15904 1
+ 1 64
+ 15906 15898
+ 13556 1
+ 5 11394
= 15908 15909
spec 22 64 10699
spec 15910 15898 15911
* 1 10913
* 117 10913
+ 15913 15914
* 5 5653
* 132 5653
+ 15916 15917
= 15918 1
+ 15906 15914
+ 13556 15917
= 15921 15908
= 15917 1
+ 117 4768
spec 11143 4768 11144
+ 11557 153
* 132 51
+ 15927 151
= 15928 1
+ 117 153
+ 132 151
= 15931 133
refl 15930
law 15933
subst 15932 153 4768 4784 15934
= 15928 13841
spec 53 117 1740
refl 15926
law 15938
subst 15936 11557 117 15937 15939
subst 15929 15930 15924 15935 15940
* 132 309
+ 15927 1418
= 15942 15943
spec 13626 51 13627
spec 15944 5 15945
subst 15923 15926 15924 15941 15946
subst 15923 15924 15898 15925 15947
refl 15920
law 15949
subst 15922 15914 15898 15948 15950
+ 1 15917
= 15918 15952
= 15916 1
+ 52 64
+ 10750 3848
+ 1 3848
= 15956 15957
refl 15955
law 15959
subst 15958 52 1 2230 15960
spec 10817 5 10818
subst 15954 15955 15906 15961 15962
refl 15915
law 15964
subst 15953 15913 15906 15963 15965
subst 15919 15920 15907 15951 15966
* 15903 1
+ 59 1418
= 15968 15969
spec 79 117 10828
spec 15970 10913 15971
subst 15905 15915 15907 15967 15972
subst 15905 15907 15900 15912 15973
* 5682 6
* 15903 173
= 15976 15968
refl 15975
law 15978
subst 15977 6 10913 13304 15979
spec 11143 1 11144
subst 15893 118 5682 15981 15895
subst 15876 15975 15902 15980 15982
subst 15876 15902 15900 15974 15983
subst 15901 15874 15900 15984 15895
+ 15898 15906
+ 4748 132
+ 15987 13556
= 15988 1
+ 64 117
+ 1 15990
+ 4768 15991
+ 3848 132
+ 5 15993
+ 4748 15994
= 15995 1
+ 4768 15990
+ 1 15997
+ 4748 15993
+ 5 15999
= 16000 8
+ 4748 11394
+ 3848 12714
= 16002 16003
spec 13733 64 13734
spec 16004 117 16005
refl 15998
law 16007
subst 16001 15997 15899 16006 16008
spec 13733 1 13734
spec 12716 15990 16010
subst 15996 15998 15900 16009 16011
+ 117 15906
+ 4768 16013
+ 132 13556
+ 4748 16015
= 16016 12714
= 16015 1
+ 117 64
+ 1 16019
+ 132 3848
+ 5 16021
= 16022 8
spec 11143 64 11144
refl 16020
law 16025
subst 16023 16019 15990 16024 16026
spec 5718 64 11163
subst 16018 16020 15991 16027 16028
refl 16014
law 16030
subst 16017 16013 15991 16029 16031
+ 15987 1
+ 4748 133
= 16033 16034
+ 874 5
+ 16036 1
= 16037 13729
all 16038
spec 23 4768 1740
spec 16039 117 16040
spec 16035 15906 16041
subst 15989 16014 15992 16032 16042
subst 15989 15992 15900 16012 16043
+ 15898 14506
+ 15987 15221
= 16046 16033
= 15221 1
= 15221 59
subst 16049 6 10913 13304 15850
subst 16048 15913 15906 15963 16050
refl 16045
law 16052
subst 16047 14506 15906 16051 16053
= 15872 15859
= 15871 1
= 15871 1418
subst 16057 6 10913 13304 15889
subst 16056 15914 15898 15948 16058
refl 15856
law 16060
subst 16055 15797 15898 16059 16061
subst 15873 16045 15986 16054 16062
subst 15873 15986 15900 16044 16063
subst 15873 15900 15874 15985 16064
subst 15873 15874 15857 15897 16065
mp 15858 15870 16066
mp 15830 15855 16067
mp 6181 1740 16068
intro 16069
gen 16070
mp 121 1740 16071
intro 16072
dne 16073
intro 16074
intro 16075
gen 16076
gen 16077
gen 16078
mp 232 15829 16079
intro 16080
+ 5 198
= 16082 0
= 198 0
imp 16083 16084
imp 222 16085
all 16086
= 13320 0
imp 16088 1458
ind 222
intro 2399
mp 16089 16090 16091
= 9 0
nz 8
law 16094
s 18
= 16096 1
+ 17 6
= 1 16098
addS 5 1
law 16100
refl 16082
law 16102
subst 16099 16082 9 16101 16103
subst 16097 16082 0 1740 16104
mp 16093 16095 16105
intro 16106
dne 16107
intro 16108
intro 16109
gen 16110
mp 16087 16092 16111
gen 16112
mp 224 16081 16113
intro 16114
spec 6513 1 6514
spec 12330 5 16116
spec 7600 1 7601
mp 113 16118 1740
mp 192 16119 1740
mp 191 16117 16120
mp 209 16121 1740
mp 8701 8702 16122
intro 16123
dne 16124
intro 16125
intro 16126
gen 16127
gen 16128
mp 220 16115 16129
intro 16130
mp 197 14821 1740
= 639 117
imp 16133 89
all 16134
imp 16135 89
spec 16134 1 1740
+ 638 5
= 16138 1
= 1 138
refl 140
law 16141
subst 16140 140 17 1740 16142
subst 1792 17 140 16143 2245
= 16138 133
+ 51 5682
+ 117 198
+ 132 6
= 1 16148
= 16148 1
+ 132 10913
= 16151 1
+ 51 5735
= 16153 309
refl 5714
law 16155
subst 16154 118 5682 15981 16156
+ 132 309
+ 51 133
= 16158 16159
spec 11155 51 11156
spec 16160 1 16161
subst 16152 5714 16146 16157 16162
= 16148 133
refl 16147
law 16165
subst 16164 198 309 13334 16166
subst 16150 5713 16146 16163 16167
subst 16149 16147 16146 16168 16166
+ 5655 1
+ 5711 5
= 16171 1
+ 5711 1
= 16173 16159
spec 12729 117 12730
spec 16174 1 16175
subst 16172 5714 16146 16157 16176
= 16138 13
refl 742
law 16179
subst 16178 376 5655 11731 16180
subst 16139 16170 16146 16177 16181
subst 16139 16146 16147 16169 16182
subst 16145 198 5 14060 16183
subst 16139 140 17 16144 16184
mp 12325 16137 16185
intro 16186
mp 16136 1740 16187
intro 16188
gen 16189
mp 201 16132 16190
intro 16191
dne 16192
mp 12328 1740 16193
intro 16194
= 117 118
subst 16196 0 1 2217 5442
subst 6795 25 5 1740 16197
mp 37 1740 16198
intro 16199
dne 16200
mp 12328 1740 16201
intro 16202
mp 197 16195 16203
intro 16204
dne 16205
mp 12328 1740 16206
intro 16207
gen 16208
mp 112 1740 16209
intro 16210
dne 16211
intro 16212
intro 16213
gen 16214
gen 16215
mp 216 16131 16216
intro 16217
imp 191 89
= 8 173
imp 16220 89
all 16221
imp 16222 89
imp 16219 16223
all 16224
imp 211 16225
all 16226
imp 102 89
imp 16228 15155
all 16229
ind 211
mp 102 1740 2396
intro 16232
dne 16233
intro 16234
gen 16235
mp 16230 16231 16236
= 25 376
imp 16238 89
all 16239
imp 16240 89
spec 180 1 1740
spec 179 17 16242
spec 15792 1 1740
= 639 6
imp 16245 89
all 16246
imp 16247 89
imp 712 16248
spec 180 17 1740
spec 16249 1 16250
mp 126 16251 1740
subst 6510 198 5 14060 16252
mp 12328 1740 16253
intro 16254
mp 365 16244 16255
mp 357 16243 16256
subst 15208 198 5 14060 16257
mp 16241 1740 16258
intro 16259
gen 16260
mp 201 16132 16261
intro 16262
dne 16263
mp 16223 1740 16264
intro 16265
spec 102 6 1740
subst 15139 0 1 2217 16267
mp 16223 1740 16268
intro 16269
mp 197 16266 16270
intro 16271
dne 16272
intro 16273
gen 16274
intro 16275
gen 16276
mp 16227 16237 16277
mp 212 16218 16278
intro 16279
imp 16084 89
= 6 198
imp 16282 89
all 16283
imp 16284 89
imp 16281 16285
imp 203 16286
all 16287
= 0 198
imp 16289 89
all 16290
imp 16291 89
imp 1471 16292
ind 203
dne 3637
intro 16295
mp 16293 16294 16296
= 198 198
spec 16283 1 1740
refl 198
law 16300
mp 16298 16299 16301
intro 16302
intro 16303
intro 16304
gen 16305
mp 16288 16297 16306
mp 204 16280 16307
intro 16308
mp 191 16117 1740
spec 115 1 1740
spec 114 5 16311
subst 1612 5 1 1740 2297
mp 2214 16312 16313
mp 209 16310 16314
mp 8701 8702 16315
intro 16316
intro 16317
gen 16318
gen 16319
mp 195 16309 16320
intro 16321
nz 1
law 16323
= 16082 13290
+ 1 6
= 16326 13320
= 6 0
imp 16327 16328
+ 1 173
= 16330 13
= 173 5
imp 16331 16332
all 16333
spec 46 198 1740
spec 16334 0 16335
spec 16329 5 16336
= 16098 1
= 1 5435
refl 13290
law 16340
subst 16339 13290 5 13294 16341
subst 13270 5 13290 16342 1740
+ 17 10913
= 16344 1
+ 17 309
= 16346 13279
spec 10997 51 10998
spec 16347 1 16348
subst 16345 12185 13267 13277 16349
= 16098 25
subst 16351 198 309 13334 16103
subst 16338 12184 13267 16350 16352
subst 16338 13267 7 13309 16353
subst 16338 7 13290 16343 16354
mp 16325 16337 16355
mp 16084 16324 16356
mp 89 1740 16357
intro 16358
gen 16359
mp 184 1740 16360
intro 16361
dne 16362
intro 16363
gen 16364
mp 187 16322 16365
intro 16366
spec 15485 1 1740
+ 376 5
= 16369 198
= 1 140
refl 25
law 16372
subst 16371 25 5 1740 16373
subst 1612 5 25 16374 2297
= 16369 1
+ 51 42
s 25
s 140
= 1 16379
= 16379 1
+ 42 51
+ 5 117
+ 16383 51
= 16384 1
+ 1 5653
spec 12186 17 12188
+ 1 5681
+ 5 5686
= 16389 8
refl 16388
law 16391
subst 16390 5681 5653 5685 16392
+ 16383 1
= 16394 10995
spec 22 17 10699
spec 16395 51 16396
subst 16385 16388 16386 16393 16397
subst 16385 16386 16377 16387 16398
s 42
= 1 16384
+ 42 0
s 16402
+ 16383 0
s 16404
= 16405 198
add0 42
law 16407
refl 16403
law 16409
subst 16406 16402 42 16408 16410
addS 42 0
law 16412
subst 16385 16403 16400 16411 16413
refl 16382
law 16415
subst 16401 16382 16400 16414 16416
= 16379 198
spec 5683 1 5684
refl 16378
law 16420
subst 16418 25 42 16419 16421
subst 16381 16400 16382 16417 16422
subst 16381 16382 16377 16399 16423
subst 16380 16378 16377 16424 16421
+ 5655 5
= 16426 1
+ 51 140
= 16428 309
refl 13279
law 16430
subst 16429 25 42 16419 16431
= 16170 5714
spec 12729 17 12730
spec 16433 1 16434
subst 16427 13279 16377 16432 16435
= 16369 13
refl 174
law 16438
subst 16437 173 5653 5701 16439
subst 16376 13278 16377 16436 16440
subst 16376 16377 16378 16425 16441
subst 16370 25 5 16375 16442
mp 175 16368 16443
intro 16444
mp 15487 1740 16445
intro 16446
gen 16447
mp 112 1740 16448
intro 16449
dne 16450
intro 16451
gen 16452
gen 16453
mp 181 16367 16454
intro 16455
spec 135 1 1740
+ 118 5
= 16458 18
= 5736 118
= 5735 117
imp 16460 16461
= 8156 8
= 8155 5
imp 16463 16464
all 16465
spec 40 118 1740
spec 16466 17 16467
spec 16462 5 16468
+ 5735 17
= 16470 1
+ 1 16383
+ 138 5
= 1 16473
= 16473 1
+ 5648 5
= 16476 1
+ 5 5682
spec 32 117 11013
+ 17 5735
= 16480 25
refl 10995
law 16482
subst 16481 118 5682 15981 16483
+ 5648 1
+ 17 133
= 16485 16486
spec 10657 117 10658
spec 16487 1 16488
subst 16477 10995 16478 16484 16489
subst 16477 16478 16472 16479 16490
= 16473 13
spec 11143 5 11144
refl 164
law 16494
subst 16492 140 16383 16493 16495
subst 16475 16394 16472 16491 16496
subst 16474 164 16472 16497 16495
+ 5682 5
+ 15903 17
= 16500 1
+ 1 140
+ 5 138
= 16503 8
refl 16502
law 16505
subst 16504 140 16383 16493 16506
+ 15903 1
= 16508 5717
spec 22 117 10699
spec 16509 5 16510
subst 16501 16502 16472 16507 16511
= 16470 42
refl 16458
law 16514
subst 16513 118 5682 15981 16515
subst 16471 16499 16472 16512 16516
subst 16471 16472 164 16498 16517
subst 16471 164 18 1740 16518
mp 16459 16469 16519
mp 119 16457 16520
intro 16521
mp 137 1740 16522
intro 16523
gen 16524
mp 167 1740 16525
intro 16526
dne 16527
intro 16528
gen 16529
gen 16530
gen 16531
mp 172 16456 16532
intro 16533
+ 1128 1
= 16535 151
imp 16536 89
all 16537
imp 16538 89
+ 5507 1
= 16540 1128
imp 16541 89
all 16542
imp 16543 89
+ 4768 1418
+ 1128 16545
= 16546 151
spec 16542 16545 1740
+ 4748 64
+ 5507 16549
= 16550 1048
= 1 10545
refl 552
law 16553
subst 16552 552 132 1740 16554
subst 9496 132 552 16555 9498
* 10545 5
+ 4748 16557
+ 5507 16558
* 10545 1
= 16559 16560
= 1 5735
refl 118
law 16563
subst 16562 118 17 1740 16564
subst 1792 17 118 16565 2245
= 16559 1
+ 4768 874
+ 2528 16568
+ 64 16569
* 552 118
* 10545 5735
= 1 16572
= 16572 1
+ 5 272
* 16575 5682
+ 17 589
* 16577 15903
= 16578 1
+ 64 4768
+ 2528 874
+ 16580 16581
+ 3848 4748
+ 927 7045
+ 16583 16584
= 16585 1
+ 4768 16581
+ 64 16587
+ 4748 16584
+ 3848 16589
= 16590 11394
+ 4748 10627
+ 927 12714
= 16592 16593
spec 13733 2528 13734
spec 16594 874 16595
refl 16588
law 16597
subst 16591 16587 16569 16596 16598
+ 16583 1
= 16600 16003
spec 11504 4768 11505
spec 16601 16581 16602
subst 16586 16588 16570 16599 16603
* 5 5682
* 272 5682
+ 16605 16606
* 17 15903
* 589 15903
+ 16608 16609
= 16610 1
+ 16580 16606
+ 16583 16609
= 16613 16600
= 16609 1
+ 1273 1128
+ 6921 5507
= 16617 1
+ 2528 1128
+ 927 5507
= 16620 10627
spec 11224 117 11225
refl 16619
law 16623
subst 16621 1128 874 16622 16624
+ 1 5507
= 16617 16626
refl 16616
law 16628
subst 16627 1273 2528 11226 16629
subst 16618 16619 16581 16625 16630
* 589 8
+ 6921 1544
= 16632 16633
* 596 8
* 596 5
+ 16636 1892
= 16635 16637
all 16638
spec 74 272 1740
spec 16639 1 16640
spec 16634 117 16641
subst 16615 16616 16581 16631 16642
refl 16612
law 16644
subst 16614 16606 16581 16643 16645
+ 1 16609
= 16610 16647
= 16608 1
+ 59 4768
+ 69 4748
= 16651 13578
refl 16650
law 16653
subst 16652 59 64 12774 16654
spec 10767 1 10768
spec 72 117 16656
subst 16649 16650 16580 16655 16657
refl 16607
law 16659
subst 16648 16605 16580 16658 16660
subst 16611 16612 16582 16646 16661
* 16577 1
+ 70 1544
= 16663 16664
* 140 1
+ 331 59
= 16666 16667
all 16668
spec 80 5 1740
spec 16669 272 16670
spec 16665 5682 16671
subst 16579 16607 16582 16662 16672
subst 16579 16582 16570 16604 16673
* 16575 118
* 16577 5735
= 16676 16663
refl 16675
law 16678
subst 16677 118 5682 15981 16679
* 1 5735
= 16572 16681
spec 10858 5 10859
refl 16571
law 16684
subst 16682 552 16575 16683 16685
subst 16574 16675 16576 16680 16686
subst 16574 16576 16570 16674 16687
subst 16573 16571 16570 16688 16685
+ 2528 4768
+ 64 16690
+ 874 16691
+ 927 4748
+ 3848 16693
+ 7045 16694
= 16695 1
+ 874 16690
+ 64 16697
+ 7045 16693
+ 3848 16699
= 16700 11394
= 16699 1
+ 874 4768
+ 2528 16703
+ 7045 4748
+ 927 16705
= 16706 10627
+ 7045 1
+ 1 7045
= 16708 16709
spec 15 874 1740
spec 16710 4768 16711
refl 16704
law 16713
subst 16707 16703 16568 16712 16714
+ 7045 10627
+ 927 16708
= 16716 16717
+ 7072 8
+ 7072 1
+ 5 16720
= 16719 16721
all 16722
spec 34 874 1740
spec 16723 2528 16724
spec 16718 4768 16725
subst 16702 16704 16569 16715 16726
refl 16698
law 16728
subst 16701 16697 16569 16727 16729
+ 7045 11394
+ 3848 16708
= 16731 16732
spec 16723 64 16724
spec 16733 16690 16734
subst 16696 16698 16570 16730 16735
* 552 1
+ 4768 16737
+ 874 16738
+ 7045 16558
= 16740 16708
= 16558 1
+ 64 2528
+ 4768 16743
+ 3848 927
+ 4748 16745
= 16746 1
+ 4768 2528
+ 64 16748
+ 4748 927
+ 3848 16750
= 16751 11394
spec 13579 2528 13580
refl 16749
law 16754
subst 16752 16748 16690 16753 16755
spec 16004 2528 16005
subst 16747 16749 16691 16756 16757
= 16558 12714
= 16557 1
* 16575 1
* 16577 5
= 16762 1
+ 59 1273
+ 69 6921
= 16765 1
+ 64 1273
+ 3848 6921
= 16768 11394
refl 16767
law 16770
subst 16769 1273 2528 11226 16771
= 16765 11230
refl 16764
law 16774
subst 16773 59 64 12774 16775
subst 16766 16767 16743 16772 16776
spec 16665 1 16671
subst 16763 16764 16743 16777 16778
= 16557 64
refl 16737
law 16781
subst 16780 552 16575 16683 16782
subst 16760 16761 16743 16779 16783
refl 16738
law 16785
subst 16759 16737 16743 16784 16786
subst 16742 16744 16691 16758 16787
refl 16739
law 16789
subst 16741 16738 16691 16788 16790
+ 1 16558
= 16559 16792
+ 1128 16738
refl 16794
law 16795
subst 16793 1128 874 16622 16796
subst 16567 16739 16692 16791 16797
subst 16567 16692 16570 16736 16798
subst 16567 16570 16571 16689 16799
subst 16561 118 17 16566 16800
subst 16551 552 132 16556 16801
mp 16547 16548 16802
intro 16803
mp 16544 1740 16804
intro 16805
gen 16806
mp 121 1740 16807
intro 16808
dne 16809
mp 16539 1740 16810
intro 16811
gen 16812
mp 136 1740 16813
intro 16814
dne 16815
intro 16816
intro 16817
gen 16818
gen 16819
gen 16820
gen 16821
mp 163 16534 16822
intro 16823
+ 5645 1
= 16825 138
imp 16826 89
all 16827
imp 16828 89
+ 1131 1
= 16830 5645
imp 16831 89
all 16832
imp 16833 89
+ 5645 8
= 16835 138
spec 16832 8 1740
+ 1131 18
= 16838 5682
+ 10545 1
= 16838 16840
= 16838 1
+ 5 5708
+ 1 16843
+ 552 118
+ 10545 5735
= 1 16846
= 16846 1
+ 16575 5682
+ 16577 15903
= 16850 1
+ 1 5708
+ 5 16852
spec 32 5708 11013
+ 272 5682
+ 5 16855
+ 589 15903
+ 17 16857
= 16858 25
= 16857 1
+ 1 5645
+ 5 1131
= 16862 8
spec 10858 117 10859
refl 16861
law 16865
subst 16863 5645 5708 16864 16866
+ 596 8
+ 5 1846
= 16868 16869
all 16870
spec 34 272 1740
spec 16871 1 16872
spec 5673 117 16873
subst 16860 16861 16852 16867 16874
refl 16856
law 16876
subst 16859 16855 16852 16875 16877
+ 16577 1
+ 17 1493
= 16879 16880
spec 10657 272 10658
spec 16881 5682 16882
subst 16851 16856 16853 16878 16883
subst 16851 16853 16844 16854 16884
+ 16575 118
+ 16577 5735
= 16887 16879
refl 16886
law 16889
subst 16888 118 5682 15981 16890
+ 1 5735
= 16846 16892
refl 16845
law 16894
subst 16893 552 16575 16683 16895
subst 16848 16886 16849 16891 16896
subst 16848 16849 16844 16885 16897
subst 16847 16845 16844 16898 16895
+ 5708 13
+ 132 589
+ 16901 10708
= 16902 1
+ 1 16575
+ 117 16904
+ 5 16577
+ 132 16906
= 16907 1
+ 117 16575
+ 1 16909
+ 132 16577
+ 5 16911
= 16912 8
+ 132 25
= 16914 16486
spec 11155 5 11156
spec 16915 272 16916
refl 16910
law 16918
subst 16913 16909 16843 16917 16919
spec 5718 16575 11163
subst 16908 16910 16844 16920 16921
+ 272 13
+ 117 16923
+ 589 10708
+ 132 16925
= 16926 133
= 16925 1
+ 1 552
+ 5 10545
= 16930 8
refl 16929
law 16932
subst 16931 552 16575 16683 16933
spec 5673 5 16873
subst 16928 16929 16904 16934 16935
refl 16924
law 16937
subst 16927 16923 16904 16936 16938
+ 16901 1
+ 132 1493
= 16940 16941
+ 552 1
= 16943 11152
all 16944
spec 23 117 1740
spec 16945 272 16946
spec 16942 13 16947
subst 16903 16924 16905 16939 16948
subst 16903 16905 16844 16922 16949
+ 5708 8
+ 16901 18
= 16952 16940
refl 16951
law 16954
subst 16953 8 13 10955 16955
+ 1 18
= 16838 16957
refl 16835
law 16959
subst 16958 5645 5708 16864 16960
subst 16842 16951 16900 16956 16961
subst 16842 16900 16844 16950 16962
subst 16842 16844 16845 16899 16963
subst 16841 118 17 16566 16964
subst 16839 552 132 16556 16965
mp 16836 16837 16966
intro 16967
mp 16834 1740 16968
intro 16969
gen 16970
mp 121 1740 16971
intro 16972
dne 16973
mp 16829 1740 16974
intro 16975
gen 16976
mp 136 1740 16977
intro 16978
dne 16979
intro 16980
intro 16981
gen 16982
gen 16983
gen 16984
gen 16985
mp 150 16824 16986
intro 16987
= 5716 17
spec 3077 8 1740
+ 272 18
= 16991 1
= 16991 13
= 1 8155
subst 16994 5735 117 1740 8277
refl 117
law 16996
subst 1912 117 5735 16995 16997
+ 1 15903
+ 8155 5
= 1 17000
= 17000 1
+ 8457 5
= 17003 1
+ 5 9529
spec 32 132 11013
+ 17 552
= 17007 25
spec 5662 1 5663
refl 5717
law 17010
subst 17008 133 9529 17009 17011
+ 8457 1
+ 17 1334
= 17013 17014
spec 10657 132 10658
spec 17015 1 17016
subst 17004 5717 17005 17012 17017
subst 17004 17005 16999 17006 17018
= 17000 13
spec 5662 5 5663
refl 5736
law 17022
subst 17020 5735 15903 17021 17023
subst 17002 16508 16999 17019 17024
subst 17001 5736 16999 17025 17023
+ 132 13
+ 272 10708
= 17028 1
+ 5 8155
= 17030 8
refl 16892
law 17032
subst 17031 5735 15903 17021 17033
spec 5674 1 5675
spec 11154 5 17035
subst 17029 16892 16999 17034 17036
= 16991 1334
refl 5716
law 17039
subst 17038 8 13 10955 17040
subst 16992 17027 16999 17037 17041
subst 16992 16999 5736 17026 17042
subst 16993 5735 117 16998 17043
subst 16992 118 17 16566 17044
mp 16989 16990 17045
intro 17046
mp 3079 1740 17047
intro 17048
gen 17049
mp 121 1740 17050
intro 17051
dne 17052
mp 1319 1740 17053
intro 17054
gen 17055
mp 121 1740 17056
intro 17057
dne 17058
intro 17059
intro 17060
gen 17061
gen 17062
gen 17063
mp 131 16988 17064
intro 17065
= 13290 1
spec 111 0 1740
= 5435 1
subst 17069 5 1 1740 13294
mp 17067 17068 17070
intro 17071
intro 17072
gen 17073
gen 17074
mp 116 17066 17075
intro 17076
= 13315 198
spec 105 51 1740
= 1 6
subst 17080 198 309 13334 16301
subst 13319 309 198 17081 13317
mp 17078 17079 17082
intro 17083
gen 17084
mp 108 17077 17085
intro 17086
spec 100 1 1740
spec 3 1 1740
mp 3 17088 17089
intro 17090
gen 17091
mp 103 17087 17092
intro 17093
= 13320 1
spec 95 0 1740
mp 17095 17096 13324
intro 17097
gen 17098
mp 98 17094 17099
intro 17100
spec 90 1 1740
mp 56 17102 11288
intro 17103
gen 17104
mp 93 17101 17105
intro 17106
* 69 198
* 17 226
= 17108 17109
imp 84 17110
all 17111
* 59 0
* 1 0
* 5 17114
= 17113 17115
ind 84
* 69 0
= 17118 1
* 5 0
= 2413 70
= 1 17120
mul0 1
law 17123
refl 17114
law 17125
subst 17122 17114 0 17124 17126
refl 17120
law 17128
subst 17121 0 17114 17127 17129
= 1 2413
mul0 5
law 17132
subst 17131 17120 0 17133 17129
subst 2185 17120 17115 17130 17134
mul0 59
law 17136
subst 17119 0 17115 17135 17137
mp 17116 17117 17138
* 426 6
= 17140 1
+ 82 69
* 426 5
+ 17143 426
= 17144 1
+ 83 69
+ 13982 426
= 17147 1
+ 59 5
* 17 17149
+ 69 17
* 117 17151
= 17152 331
= 1 15877
mulS 5 1
law 17155
refl 226
law 17157
subst 17154 226 17149 17156 17158
refl 17150
law 17160
subst 17153 17149 226 17159 17161
= 1 17152
+ 69 1
* 117 17164
+ 13982 331
= 17165 17166
spec 11570 59 11571
spec 17167 5 17168
subst 17163 17150 17146 17169 17161
subst 17148 17150 17109 17162 17170
= 17144 13073
refl 17142
law 17173
subst 17172 82 83 1740 17174
subst 17145 17146 17109 17171 17175
mulS 69 1
law 17177
subst 17141 17142 17109 17176 17178
intro 17179
gen 17180
mp 17112 17139 17181
gen 17182
gen 17183
mp 87 17107 17184
intro 17185
+ 117 17
* 17187 5
= 17188 1
* 1 18
* 5 17187
= 17191 1
+ 1369 64
+ 4768 3848
= 17194 1
+ 70 64
+ 153 3848
= 17197 2351
spec 66 1 1740
spec 65 5 17199
refl 17196
law 17201
subst 17198 64 59 17200 17202
= 17194 15957
spec 65 17 17199
refl 17193
law 17206
subst 17204 1369 70 17205 17207
subst 17195 17196 77 17203 17208
* 5 118
+ 4768 59
= 17210 17211
spec 73 17 10803
spec 17212 5 17213
subst 17192 17193 77 17209 17214
* 17187 1
* 1 17187
= 17216 17217
spec 66 18 1740
spec 17218 1 17219
subst 17189 17190 77 17215 17220
gen 17221
gen 17222
gen 17223
mp 81 17186 17224
intro 17225
* 17 16082
+ 69 225
= 17227 17228
imp 72 17229
all 17230
* 5 13320
+ 59 17120
= 17232 17233
ind 72
* 17 13290
= 17236 1
= 69 1
+ 59 0
+ 69 0
= 17240 17164
refl 17239
law 17242
subst 17241 0 17120 17134 17243
= 1 17240
add0 59
law 17246
subst 17245 17239 59 17247 17243
subst 17238 17239 17233 17244 17248
= 17236 70
refl 17232
law 17251
subst 17250 13320 1 13324 17252
subst 17237 59 17233 17249 17253
mp 17234 17235 17254
* 117 16098
= 17256 1
* 17 9
* 117 16096
= 17259 1
+ 68 17
* 117 18
+ 17262 117
= 17263 1
+ 71 17
+ 426 153
+ 17266 117
= 17267 1
+ 70 17
+ 69 17269
+ 153 117
+ 426 17271
+ 426 1
= 17272 17273
mulS 17 1
law 17275
subst 15798 225 17269 17276 15800
refl 17270
law 17278
subst 17274 17269 225 17277 17279
+ 17266 1
+ 426 2351
= 17281 17282
+ 4746 5
+ 17284 1
+ 4746 8
= 17285 17286
all 17287
spec 23 69 1740
spec 17288 70 17289
spec 17283 17 17290
subst 17268 17270 17228 17280 17291
= 17263 5682
refl 17261
law 17294
subst 17293 68 71 1740 17295
subst 17264 17265 17228 17292 17296
mulS 17 8
law 17298
subst 17260 17261 17228 17297 17299
= 17256 331
refl 17227
law 17302
subst 17301 16082 9 16101 17303
subst 17257 17258 17228 17300 17304
intro 17305
gen 17306
mp 17231 17255 17307
gen 17308
gen 17309
mp 75 17226 17310
intro 17311
= 226 14842
imp 65 17313
all 17314
= 17114 48
ind 65
= 17120 1
subst 2336 48 0 2334 2338
subst 17318 0 48 17319 17124
mp 17316 17317 17320
= 15877 1
= 17151 1
+ 64 5
* 6 17
= 1 17325
spec 62 1 1740
spec 61 5 17327
refl 14842
law 17329
subst 17326 14842 17324 17328 17330
= 17151 42
refl 17149
law 17333
subst 17332 59 64 1740 17334
subst 17323 17324 14842 17331 17335
subst 17322 17149 14842 17336 17156
intro 17337
gen 17338
mp 17315 17321 17339
gen 17340
mp 67 17312 17341
intro 17342
* 6 198
+ 226 198
= 17344 17345
imp 61 17346
all 17347
+ 17114 0
= 14965 17349
ind 61
= 14969 1
+ 17120 0
= 1 17353
add0 17114
law 17355
refl 17349
law 17357
subst 17354 17349 17114 17356 17358
subst 2185 17114 17349 17359 17127
subst 17352 0 17349 17360 14973
mp 17350 17351 17361
* 173 6
= 17363 1
+ 13543 173
= 17365 1
+ 60 6
+ 69 5
+ 17368 173
= 17369 1
+ 60 5
s 17371
+ 17368 17
s 17373
= 17374 1
+ 17149 1
s 17376
+ 17151 5
s 17378
= 17379 1
+ 17149 198
+ 17151 6
= 17382 16326
refl 17381
law 17384
subst 17383 17149 226 17159 17385
= 1 17382
addS 17149 1
law 17388
subst 17387 17381 17377 17389 17385
subst 17380 17381 17345 17386 17390
= 17374 198
+ 17368 1
+ 17164 5
= 17393 17394
+ 522 1
+ 17273 5
= 17396 17397
all 17398
spec 29 59 1740
spec 17399 1 17400
spec 17395 5 17401
refl 17372
law 17403
subst 17392 17371 17376 17402 17404
subst 17375 17377 17345 17391 17405
addS 60 5
law 17407
subst 17370 17372 17345 17406 17408
= 17365 16330
subst 17410 58 60 1740 15093
subst 17366 17367 17345 17409 17411
mulS 6 1
law 17413
subst 17364 15091 17345 17412 17414
intro 17415
gen 17416
mp 17348 17362 17417
gen 17418
mp 63 17343 17419
intro 17420
* 51 198
= 17422 198
imp 56 17423
all 17424
* 51 0
= 17426 0
ind 56
mul0 51
law 17429
mp 17427 17428 17430
* 51 6
= 17432 1
+ 55 51
+ 238 51
= 17435 1
+ 55 0
s 17437
+ 238 0
s 17439
= 17440 1
s 55
= 239 198
refl 17442
law 17444
subst 17443 55 1 1740 17445
= 17440 198
add0 55
law 17448
refl 17438
law 17450
subst 17447 17437 55 17449 17451
subst 17441 17442 198 17446 17452
addS 55 0
law 17454
subst 17436 17438 198 17453 17455
mulS 51 1
law 17457
subst 17433 17434 198 17456 17458
intro 17459
gen 17460
mp 17425 17431 17461
mp 57 17421 17462
intro 17463
= 10750 1
+ 17114 1
+ 17120 5
= 17467 1
= 17467 13
refl 17466
law 17470
subst 17469 17114 0 17124 17471
subst 17468 2 1 17089 17472
mulS 1 0
law 17474
subst 17465 17466 1 17473 17475
gen 17476
mp 54 17464 17477
intro 17478
* 0 198
= 17480 0
imp 49 17481
all 17482
* 0 0
= 17484 0
ind 49
mul0 0
law 17487
mp 17485 17486 17488
* 0 6
= 17490 1
+ 48 0
+ 2335 0
= 17493 1
add0 48
law 17495
subst 17494 48 0 1740 17496
mulS 0 1
law 17498
subst 17491 17492 0 17497 17499
intro 17500
gen 17501
mp 17483 17489 17502
mp 50 17479 17503
intro 17504
= 118 25
imp 17506 6181
= 133 8
imp 17508 2797
all 17509
spec 40 17 1740
spec 17510 5 17511
spec 17507 1 17512
= 140 1
= 16383 1
spec 14 5 13316
subst 17515 13 8 17516 1740
subst 17514 42 8 17517 16419
mp 36 17513 17518
intro 17519
gen 17520
gen 17521
gen 17522
mp 47 17505 17523
intro 17524
+ 17 198
= 17526 16082
imp 17527 37
imp 38 17528
all 17529
= 13290 13320
imp 17531 109
ind 38
subst 17069 13320 1 13324 1740
subst 2277 13290 1 17534 16342
intro 17535
mp 17532 17533 17536
= 16378 9
inj 25 8
law 17539
+ 117 6
= 17541 1
subst 17542 16082 9 16101 1740
= 1 17541
addS 17 1
law 17545
refl 17526
law 17547
subst 17544 17526 16378 17546 17548
subst 16381 17526 9 17543 17549
mp 17538 17540 17550
mp 36 1740 17551
intro 17552
intro 17553
gen 17554
mp 17530 17537 17555
gen 17556
gen 17557
mp 41 17525 17558
intro 17559
+ 117 18
= 17561 1
+ 17187 5
= 17563 1
+ 10708 1
+ 17 117
+ 17566 1
= 17567 11421
spec 10657 17 10658
spec 17568 1 17569
= 17563 13
spec 5683 5 5684
refl 19
law 17573
subst 17571 18 10708 17572 17574
subst 17564 17565 31 17570 17575
= 1 17563
+ 17187 1
= 17578 11420
spec 5738 5 5739
spec 17579 1 17580
subst 17577 19 20 17581 17574
subst 17562 19 31 17576 17582
gen 17583
gen 17584
gen 17585
mp 35 17560 17586
intro 17587
+ 17 13
+ 140 17
= 1 17590
spec 5738 1 5739
spec 10656 5 17592
refl 26
law 17594
subst 17591 26 17589 17593 17595
= 17561 118
refl 20
law 17598
subst 17597 8 13 10955 17599
subst 17562 17589 26 17596 17600
subst 17564 20 26 17601 17581
gen 17602
gen 17603
gen 17604
mp 30 17588 17605
intro 17606
+ 18 198
+ 17 16082
= 17608 17609
imp 21 17610
all 17611
+ 8 0
+ 5 13320
= 17613 17614
ind 21
+ 18 0
= 17617 1
= 18 25
= 1 13290
refl 13320
law 17621
subst 17620 13320 1 13324 17622
refl 8
law 17624
subst 17619 1 13320 17623 17625
add0 8
law 17627
subst 17618 8 17614 17626 17628
mp 17615 17616 17629
+ 17187 6
= 17631 1
s 19
s 17563
= 17634 1
s 20
s 17561
= 17637 1
+ 17 9
+ 117 16096
= 17640 118
refl 17639
law 17642
subst 17641 9 16082 16104 17643
= 1 17640
addS 17 8
law 17646
subst 17645 17639 17636 17647 17643
subst 17638 17639 17609 17644 17648
= 17634 198
refl 17633
law 17651
subst 17650 19 20 1740 17652
subst 17635 17636 17609 17649 17653
addS 18 1
law 17655
subst 17632 17633 17609 17654 17656
intro 17657
gen 17658
mp 17612 17630 17659
gen 17660
gen 17661
mp 24 17607 17662
intro 17663
= 16082 13262
imp 14 17665
all 17666
= 13320 2
ind 14
+ 0 5
= 1 17670
refl 2
law 17672
subst 17671 2 1 17089 17673
subst 17067 1 2 17674 13324
mp 17668 17669 17675
s 13
= 1 13265
spec 11 1 1740
spec 10 5 17679
subst 17678 13262 17677 17680 13336
= 16096 198
refl 9
law 17683
subst 17682 8 13 1740 17684
subst 16097 17677 13262 17681 17685
subst 16338 9 13262 17686 16101
intro 17687
gen 17688
mp 17667 17676 17689
gen 17690
mp 16 17664 17691
intro 17692
+ 6 198
s 16082
= 17694 17695
imp 10 17696
all 17697
+ 198 0
= 17699 13321
ind 10
+ 6 0
= 17702 1
subst 16282 1 13320 17623 16301
add0 198
law 17705
subst 17703 198 13321 17704 17706
mp 17700 17701 17707
+ 173 6
= 17709 1
s 7
s 13268
= 17712 1
s 9
s 16096
= 17715 198
refl 17714
law 17717
subst 17716 9 16082 16104 17718
= 17712 198
refl 17711
law 17721
subst 17720 7 9 1740 17722
subst 17713 17714 17695 17719 17723
addS 6 1
law 17725
subst 17710 17711 17695 17724 17726
intro 17727
gen 17728
mp 17698 17708 17729
gen 17730
mp 12 17693 17731
intro 17732
+ 0 198
= 17734 198
imp 3 17735
all 17736
+ 0 0
= 17738 0
ind 3
add0 0
law 17741
mp 17739 17740 17742
+ 0 6
= 17744 1
s 2
s 17670
= 17747 198
refl 17746
law 17749
subst 17748 2 1 1740 17750
addS 0 1
law 17752
subst 17745 17746 198 17751 17753
intro 17754
gen 17755
mp 17737 17743 17756
mp 4 17733 17757"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n3 = n1)))))))) :=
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
