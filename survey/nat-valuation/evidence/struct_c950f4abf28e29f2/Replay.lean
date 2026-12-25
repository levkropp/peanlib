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
imp 13 268
imp 10 269
all 270
all 271
all 272"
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
+ 591 1
= 1705 51
imp 1706 89
all 1707
imp 1708 89
imp 1709 1400
= 267 0
imp 1711 1400
v n12
* 5 1713
s 1714
+ 1715 1
= 1716 273
imp 1717 89
all 1718
imp 1719 89
+ 278 1714
= 127 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 266 1728
imp 996 1729
all 1730
all 1731
imp 1732 1031
imp 1733 89
imp 1734 89
imp 247 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 64 584
imp 1744 89
imp 1743 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
= 232 591
imp 1751 89
all 1752
imp 1753 89
imp 1711 89
* 591 1
= 1756 5
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1754 1762
imp 1763 89
imp 1750 1764
imp 1765 89
imp 1766 89
imp 1712 1767
imp 1768 89
imp 1769 89
imp 1710 1770
imp 1771 89
imp 1772 89
all 1773
hyp
+ 5 127
= 17 1776
+ 762 1
= 1778 51
imp 1779 89
all 1780
imp 1781 89
imp 1782 1335
* 127 584
= 1784 0
imp 1785 1335
v n13
* 5 1787
s 1788
+ 1789 1
= 1790 273
imp 1791 89
all 1792
imp 1793 89
+ 278 1788
= 127 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 266 1802
imp 1277 1803
all 1804
all 1805
imp 1806 1297
imp 1807 89
imp 1808 89
imp 247 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
* 267 591
= 64 1818
imp 1819 89
imp 1817 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
= 232 762
imp 1826 89
all 1827
imp 1828 89
imp 1785 89
* 762 1
= 1831 5
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1829 1837
imp 1838 89
imp 1825 1839
imp 1840 89
imp 1841 89
imp 1786 1842
imp 1843 89
imp 1844 89
imp 1783 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
+ 795 1
= 1851 51
imp 1852 89
all 1853
imp 1854 89
imp 1855 1400
= 1818 0
imp 1857 1400
v n14
* 5 1859
s 1860
+ 1861 1
= 1862 273
imp 1863 89
all 1864
imp 1865 89
+ 278 1860
= 127 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 266 1874
imp 996 1875
all 1876
all 1877
imp 1878 1031
imp 1879 89
imp 1880 89
imp 247 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
* 584 762
= 64 1890
imp 1891 89
imp 1889 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 232 795
imp 1898 89
all 1899
imp 1900 89
imp 1857 89
* 795 1
= 1903 5
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1901 1909
imp 1910 89
imp 1897 1911
imp 1912 89
imp 1913 89
imp 1858 1914
imp 1915 89
imp 1916 89
imp 1856 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
+ 17 267
= 1 1923
imp 1922 1924
= 1776 0
imp 1709 1926
= 869 0
imp 1928 1926
+ 591 1234
= 169 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 1729
all 1935
all 1936
+ 267 762
s 1938
* 1939 5
s 1940
= 737 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 112
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
imp 1954 89
imp 1937 1955
imp 1956 89
imp 1957 89
imp 247 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
= 64 1784
imp 1967 89
imp 1966 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1928 89
imp 1974 1761
imp 1754 1975
imp 1976 89
imp 1973 1977
imp 1978 89
imp 1979 89
imp 1929 1980
imp 1981 89
imp 1982 89
imp 1927 1983
imp 1984 89
= 1923 0
imp 1782 1986
imp 1785 1986
+ 762 1496
= 169 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 1803
all 1994
all 1995
+ 584 795
s 1997
* 1998 5
s 1999
= 737 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 112
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1996 2014
imp 2015 89
imp 2016 89
imp 247 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 1820
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 1839
imp 2031 89
imp 2032 89
imp 1988 2033
imp 2034 89
imp 2035 89
imp 1987 2036
imp 2037 89
+ 1234 1
= 2039 51
imp 2040 89
all 2041
imp 2042 89
imp 2043 1400
= 1890 0
imp 2045 1400
v n15
* 5 2047
s 2048
+ 2049 1
= 2050 273
imp 2051 89
all 2052
imp 2053 89
+ 278 2048
= 127 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2054 2060
imp 2061 89
imp 266 2062
imp 996 2063
all 2064
all 2065
imp 2066 1031
imp 2067 89
imp 2068 89
imp 247 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
* 591 795
= 64 2078
imp 2079 89
imp 2077 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 232 1234
imp 2086 89
all 2087
imp 2088 89
imp 2045 89
* 1234 1
= 2091 5
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2089 2097
imp 2098 89
imp 2085 2099
imp 2100 89
imp 2101 89
imp 2046 2102
imp 2103 89
imp 2104 89
imp 2044 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
+ 112 584
= 1 2111
imp 2110 2112
all 2113
imp 2038 2114
+ 1496 1
= 2116 51
imp 2117 89
all 2118
imp 2119 89
imp 2120 1400
= 2078 0
imp 2122 1400
v n16
* 5 2124
s 2125
+ 2126 1
= 2127 273
imp 2128 89
all 2129
imp 2130 89
+ 278 2125
= 127 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 266 2139
imp 996 2140
all 2141
all 2142
imp 2143 1031
imp 2144 89
imp 2145 89
imp 247 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
* 762 1234
= 64 2155
imp 2156 89
imp 2154 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
= 232 1496
imp 2163 89
all 2164
imp 2165 89
imp 2122 89
* 1496 1
= 2168 5
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2166 2174
imp 2175 89
imp 2162 2176
imp 2177 89
imp 2178 89
imp 2123 2179
imp 2180 89
imp 2181 89
imp 2121 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 1607
all 2188
imp 1919 2189
all 2190
imp 2077 1403
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 1219 2096
imp 2089 2197
imp 2198 89
imp 2196 2199
imp 2200 89
imp 2201 89
imp 1402 2202
imp 2203 89
imp 2204 89
imp 2044 2205
imp 2206 89
+ 1713 1
= 2208 51
imp 2209 89
all 2210
imp 2211 89
imp 2212 1400
v n17
* 5 2214
s 2215
+ 2216 1
= 2217 273
imp 2218 89
all 2219
imp 2220 89
+ 278 2215
= 127 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 266 2229
imp 996 2230
all 2231
all 2232
imp 2233 1031
imp 2234 89
imp 2235 89
imp 247 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 1573
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
= 232 1713
imp 2250 89
all 2251
imp 2252 89
* 1713 1
= 2254 5
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 1538 2259
imp 2253 2260
imp 2261 89
imp 2249 2262
imp 2263 89
imp 2264 89
imp 1557 2265
imp 2266 89
imp 2267 89
imp 2213 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 1607
all 2274
imp 2207 2275
all 2276
all 2277
spec 1613 584 1775
spec 2278 869 2279
spec 2191 1776 2280
spec 2115 1 2281
+ 861 1
= 2283 1283
imp 2284 89
all 2285
imp 2286 89
+ 1288 584
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 1515 2296
imp 2297 89
imp 2298 89
imp 247 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
= 584 0
imp 2308 89
imp 1782 1218
imp 2308 1218
imp 1165 1803
all 2312
all 2313
imp 2314 1352
imp 2315 89
imp 2316 89
imp 247 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 1364 591
imp 2326 89
imp 2325 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 1831 17
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2309 2337
imp 1829 2338
imp 2339 89
imp 2332 2340
imp 2341 89
imp 2342 89
imp 2311 2343
imp 2344 89
imp 2345 89
imp 2310 2346
imp 2347 89
= 169 1234
imp 2349 89
all 2350
imp 2351 89
imp 2352 1729
all 2353
all 2354
s 762
* 2356 5
s 2357
= 737 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 112
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 2355 2372
imp 2373 89
imp 2374 89
imp 247 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
* 1 584
= 2384 0
imp 2385 1986
= 1364 830
imp 2387 89
imp 2025 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2385 89
imp 2394 2337
imp 1829 2395
imp 2396 89
imp 2393 2397
imp 2398 89
imp 2399 89
imp 2386 2400
imp 2401 89
imp 2402 89
imp 1987 2403
imp 2404 89
imp 2383 2405
imp 2348 2406
imp 2309 2407
imp 1829 2408
= 591 0
imp 2410 89
imp 1855 1335
imp 2410 1335
imp 1277 1875
all 2414
all 2415
imp 2416 1297
imp 2417 89
imp 2418 89
imp 247 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
= 1043 762
imp 2428 89
imp 2427 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
= 1903 112
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2411 2439
imp 1901 2440
imp 2441 89
imp 2434 2442
imp 2443 89
imp 2444 89
imp 2413 2445
imp 2446 89
imp 2447 89
imp 2412 2448
imp 2449 89
imp 755 1803
all 2451
all 2452
imp 2453 849
imp 2454 89
imp 2455 89
imp 247 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 1855 1634
* 1 591
= 2466 0
imp 2467 1634
imp 1643 1875
all 2469
all 2470
imp 2471 1664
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
= 1043 997
imp 2483 89
imp 2482 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2467 89
imp 2490 2439
imp 1901 2491
imp 2492 89
imp 2489 2493
imp 2494 89
imp 2495 89
imp 2468 2496
imp 2497 89
imp 2498 89
imp 2465 2499
imp 2500 89
imp 2464 2501
imp 2450 2502
imp 2411 2503
imp 1901 2504
all 2505
= 762 0
imp 2507 89
imp 2043 1494
imp 2507 1494
imp 2352 2063
all 2511
all 2512
imp 2513 2372
imp 2514 89
imp 2515 89
imp 247 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
= 1043 795
imp 2525 89
imp 2524 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
= 2091 112
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2508 2536
imp 2089 2537
imp 2538 89
imp 2531 2539
imp 2540 89
imp 2541 89
imp 2510 2542
imp 2543 89
imp 2544 89
imp 2509 2545
imp 2546 89
imp 755 1875
all 2548
all 2549
imp 2550 849
imp 2551 89
imp 2552 89
imp 247 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
+ 127 5
= 2562 0
imp 2043 2563
* 1 762
= 2565 0
imp 2566 2563
+ 1234 591
= 169 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 2063
all 2573
all 2574
+ 762 267
s 2576
* 2577 5
s 2578
= 737 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 112
= 17 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
imp 2592 89
imp 2575 2593
imp 2594 89
imp 2595 89
imp 247 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
= 1043 1085
imp 2605 89
imp 2604 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2566 89
imp 2612 2536
imp 2089 2613
imp 2614 89
imp 2611 2615
imp 2616 89
imp 2617 89
imp 2567 2618
imp 2619 89
imp 2620 89
imp 2564 2621
imp 2622 89
imp 2561 2623
imp 2547 2624
imp 2508 2625
imp 2089 2626
all 2627
all 2628
= 795 0
imp 2630 89
imp 2120 1335
imp 2630 1335
imp 1277 2140
all 2634
all 2635
imp 2636 1297
imp 2637 89
imp 2638 89
imp 247 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
= 1043 1234
imp 2648 89
imp 2647 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
= 2168 112
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2631 2659
imp 2166 2660
imp 2661 89
imp 2654 2662
imp 2663 89
imp 2664 89
imp 2633 2665
imp 2666 89
imp 2667 89
imp 2632 2668
imp 2669 89
imp 755 2063
all 2671
all 2672
imp 2673 849
imp 2674 89
imp 2675 89
imp 247 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2120 1634
* 1 795
= 2686 0
imp 2687 1634
imp 1643 2140
all 2689
all 2690
imp 2691 1664
imp 2692 89
imp 2693 89
imp 247 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 1043 1235
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2687 89
imp 2710 2659
imp 2166 2711
imp 2712 89
imp 2709 2713
imp 2714 89
imp 2715 89
imp 2688 2716
imp 2717 89
imp 2718 89
imp 2685 2719
imp 2720 89
imp 2684 2721
imp 2670 2722
imp 2631 2723
imp 2166 2724
all 2725
all 2726
all 2727
imp 2212 1335
imp 1277 2230
all 2730
all 2731
imp 2732 1297
imp 2733 89
imp 2734 89
imp 247 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 1528
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 2254 112
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 1538 2753
imp 2253 2754
imp 2755 89
imp 2748 2756
imp 2757 89
imp 2758 89
imp 1495 2759
imp 2760 89
imp 2761 89
imp 2729 2762
imp 2763 89
imp 755 2140
all 2765
all 2766
imp 2767 849
imp 2768 89
imp 2769 89
imp 247 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2212 1634
imp 1643 2230
all 2780
all 2781
imp 2782 1664
imp 2783 89
imp 2784 89
imp 247 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1677
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1683 2753
imp 2253 2799
imp 2800 89
imp 2798 2801
imp 2802 89
imp 2803 89
imp 1638 2804
imp 2805 89
imp 2806 89
imp 2779 2807
imp 2808 89
imp 2778 2809
imp 2764 2810
imp 1538 2811
imp 2253 2812
all 2813
all 2814
all 2815
all 2816
spec 1703 584 1775
spec 2817 267 2818
spec 2728 5 2819
spec 2629 1 2820
spec 2506 127 2821
spec 2409 112 2822
mp 1754 2823 1775
mp 1755 2824 1775
mp 1772 2825 1775
mp 2307 2826 1775
mp 1985 2282 2827
spec 1925 17 2828
mp 1850 2829 1775
mp 1777 1775 2830
intro 2831
gen 2832
mp 1774 1775 2833
intro 2834
dne 2835
intro 2836
intro 2837
intro 2838
gen 2839
gen 2840
gen 2841
intro 2842
intro 2843
gen 2844
gen 2845
gen 2846
intro 2847
= 133 0
imp 1709 2849
= 268 0
imp 2851 2849
+ 1234 762
= 169 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 1729
all 2858
all 2859
s 1115
* 2861 5
s 2862
= 737 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 112
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2860 2877
imp 2878 89
imp 2879 89
imp 247 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
* 17 584
= 1636 2889
imp 2890 89
imp 2888 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2851 89
= 1756 127
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2897 2902
imp 1754 2903
imp 2904 89
imp 2896 2905
imp 2906 89
imp 2907 89
imp 2852 2908
imp 2909 89
imp 2910 89
imp 2850 2911
imp 2912 89
= 232 51
imp 2914 89
all 2915
imp 2916 89
spec 181 51 1775
= 1778 5
imp 2919 89
all 2920
imp 2921 89
= 232 5
imp 2923 89
all 2924
imp 2925 89
imp 2922 2926
imp 1829 2927
= 232 17
imp 2929 89
all 2930
imp 2931 89
imp 108 2926
imp 2932 2933
all 2934
spec 125 231 1775
spec 2935 584 2936
spec 2928 51 2937
mp 1754 2938 1775
mp 1709 2939 1775
mp 2917 2918 2940
intro 2941
dne 2942
intro 2943
mp 2850 1775 2944
= 0 268
= 304 2889
imp 2947 89
all 2948
imp 2949 89
= 0 1
imp 2951 89
imp 317 2952
spec 189 0 1775
spec 2953 268 2954
= 304 584
imp 2956 89
all 2957
imp 2958 89
= 304 148
imp 2960 89
all 2961
imp 2962 89
imp 317 2963
imp 565 2964
spec 324 5 1775
spec 2965 267 2966
imp 1560 1067
imp 2968 89
imp 2969 89
imp 247 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 1165 1729
all 2979
all 2980
imp 2981 1352
imp 2982 89
imp 2983 89
imp 247 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 317
imp 2464 317
all 2994
= 304 591
imp 2996 89
all 2997
imp 2998 89
spec 1618 584 1775
= 304 231
imp 3001 89
all 3002
imp 3003 89
imp 2926 317
imp 3004 3005
imp 108 317
imp 313 3007
all 3008
spec 125 51 1775
spec 3009 231 3010
spec 3006 584 3011
spec 102 51 1775
mp 3004 3012 3013
mp 1754 3014 1775
mp 2999 3000 3015
spec 2995 17 3016
spec 2993 5 3017
mp 2978 3018 1775
mp 313 2967 3019
= 0 267
imp 3021 89
= 2 584
imp 3023 89
all 3024
imp 3025 89
imp 2952 317
imp 97 3027
spec 210 0 1775
spec 3028 267 3029
spec 97 267 1775
mp 3026 3030 3031
refl 0
law 3033
subst 191 0 267 1775 3034
mp 1711 1775 3035
intro 3036
mp 3022 3032 3037
mp 2959 3020 3038
mp 2950 2955 3039
= 1 2889
refl 268
law 3042
subst 3041 268 0 1775 3043
mp 2946 3040 3044
intro 3045
mp 2851 3046 1775
intro 3047
dne 3048
intro 3049
mp 2852 1775 3050
* 112 127
s 3052
+ 3053 1
= 3054 1650
imp 3055 89
all 3056
imp 3057 89
+ 1655 3052
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3066 89
imp 1646 3067
imp 3068 89
imp 3069 89
imp 247 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
* 64 112
= 3079 268
imp 3080 89
imp 3078 3081
imp 3082 89
spec 2894 64 1775
* 127 112
s 3085
+ 3086 1
= 3087 2863
imp 3088 89
all 3089
imp 3090 89
+ 2868 3085
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 3099 89
imp 2860 3100
imp 3101 89
imp 3102 89
imp 247 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 2992 3111
+ 1496 584
= 169 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 1803
all 3118
all 3119
+ 795 127
s 3121
* 3122 5
s 3123
= 1125 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 1123
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
imp 3137 89
imp 3120 3138
imp 3139 89
imp 3140 89
imp 247 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 2464 3149
all 3150
+ 1713 584
= 169 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 1875
all 3157
all 3158
+ 1234 127
s 3160
* 3161 5
s 3162
= 1125 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 1123
= 17 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 3176 89
imp 3159 3177
imp 3178 89
imp 3179 89
imp 247 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 2561 3188
all 3189
all 3190
imp 2383 3191
imp 1119 2063
all 3193
all 3194
imp 3195 1143
imp 3196 89
imp 3197 89
imp 247 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2684 3206
all 3207
all 3208
imp 2464 3209
all 3210
spec 1160 584 1775
spec 3211 127 3212
spec 3192 1 3213
mp 1526 3214 1775
spec 3151 17 3215
spec 3112 5 3216
mp 2978 3217 1775
mp 3078 1775 3218
* 5 17
* 3220 127
= 3221 1
* 5 1043
* 5 127
* 17 3224
= 3225 70
refl 3223
law 3227
subst 3226 1043 267 1775 3228
* 5 112
* 1 3230
= 1 3225
= 3225 1
* 3220 1
* 5 70
= 3234 3235
spec 86 1 1775
spec 85 5 3237
spec 3236 112 3238
* 59 112
* 69 127
= 3241 1636
= 70 1364
spec 66 5 1775
spec 3243 1 3244
refl 3240
law 3246
subst 3242 59 64 3245 3247
= 1 3241
* 148 1
* 112 59
= 3250 3251
all 3252
spec 86 5 1775
spec 3253 1 3254
spec 84 112 3255
subst 3249 3240 3223 3256 3247
subst 3233 3240 3079 3248 3257
subst 3233 3079 3231 3239 3258
subst 3232 3223 3231 3259 3228
subst 3222 3231 3223 3260 3239
subst 3222 3223 268 3229 3261
mp 3080 3219 3262
intro 3263
mp 3083 3084 3264
intro 3265
mp 2896 1775 3266
imp 1709 1494
imp 1711 1494
= 1636 584
imp 3270 89
imp 2383 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 1755 2902
imp 1754 3277
imp 3278 89
imp 3276 3279
imp 3280 89
imp 3281 89
imp 3269 3282
imp 3283 89
imp 3284 89
imp 3268 3285
imp 3286 89
imp 1782 1711
imp 2308 1711
= 169 1496
imp 3290 89
all 3291
imp 3292 89
imp 3293 1803
all 3294
all 3295
s 795
* 3297 5
s 3298
= 737 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 112
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 89
imp 3296 3313
imp 3314 89
imp 3315 89
imp 247 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 64 591
imp 3325 89
imp 3324 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 2309 1836
imp 1829 3332
imp 3333 89
imp 3331 3334
imp 3335 89
imp 3336 89
imp 3289 3337
imp 3338 89
imp 3339 89
imp 3288 3340
imp 3341 89
imp 3342 3333
imp 2410 1400
= 64 762
imp 3345 89
imp 1889 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 2411 1908
imp 1901 3352
imp 3353 89
imp 3351 3354
imp 3355 89
imp 3356 89
imp 3344 3357
imp 3358 89
imp 3359 89
imp 1856 3360
imp 3361 89
imp 3362 3353
all 3363
imp 2207 2198
all 3365
all 3366
spec 1439 584 1775
spec 3367 267 3368
spec 3364 127 3369
spec 3343 112 3370
mp 3287 3371 1775
mp 1754 3372 1775
mp 1755 3373 1775
intro 3374
intro 3375
mp 2904 3267 3376
intro 3377
mp 2907 3051 3378
intro 3379
mp 2910 2945 3380
intro 3381
intro 3382
mp 1527 1775 1775
intro 3384
intro 3385
mp 1529 1775 3386
intro 3387
dne 3388
mp 1527 3383 3389
intro 3390
mp 1526 1775 1775
intro 3392
intro 3393
mp 1529 1775 3394
intro 3395
dne 3396
mp 1526 3391 3397
intro 3398
mp 1530 3399 1775
mp 2913 1775 3400
intro 3401
gen 3402
mp 1532 1775 3403
intro 3404
dne 3405
intro 3406
mp 1546 1775 1775
intro 3408
intro 3409
mp 1548 1775 3410
intro 3411
dne 3412
mp 1546 3407 3413
intro 3414
mp 1533 1775 1775
intro 3416
intro 3417
mp 1548 1775 3418
intro 3419
dne 3420
mp 1533 3415 3421
intro 3422
mp 1549 1775 1775
intro 3424
intro 3425
mp 1551 1775 3426
intro 3427
dne 3428
mp 1549 3423 3429
intro 3430
mp 1495 1775 1775
intro 3432
intro 3433
mp 1551 1775 3434
intro 3435
dne 3436
mp 1495 3431 3437
intro 3438
mp 1552 1775 1775
intro 3440
intro 3441
mp 1554 1775 3442
intro 3443
dne 3444
mp 1552 3439 3445
intro 3446
mp 1493 1775 1775
intro 3448
intro 3449
mp 1554 1775 3450
intro 3451
dne 3452
mp 1493 3447 3453
intro 3454
mp 1555 3455 1775
intro 3456
intro 3457
intro 3458
intro 3459
gen 3460
gen 3461
gen 3462
gen 3463
gen 3464
gen 3465
mp 1704 2848 3466
intro 3467
imp 992 317
all 3469
imp 1616 3470
all 3471
imp 964 317
all 3473
ind 1616
= 1 5
imp 251 845
all 3477
all 3478
imp 3479 953
imp 3480 89
imp 3481 89
imp 247 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 965
spec 967 5 1775
spec 3491 1 3492
mp 964 3493 1775
refl 1
law 3495
subst 3476 1 51 3494 3496
spec 92 51 1775
subst 317 51 1 3497 3498
intro 3499
gen 3500
mp 3474 3475 3501
= 169 1281
imp 3503 89
all 3504
imp 3505 89
imp 3506 1012
all 3507
all 3508
s 635
* 3510 5
s 3511
= 737 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 112
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
imp 3525 89
imp 3509 3526
imp 3527 89
imp 3528 89
imp 247 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 1168 1352
imp 3538 89
imp 3539 89
imp 247 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
= 5 1636
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3537 3555
imp 865 1100
all 3557
all 3558
imp 3559 981
imp 3560 89
imp 3561 89
imp 247 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
* 1 267
= 5 3571
imp 3572 89
imp 1264 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3570 3578
all 3579
spec 1053 17 1775
spec 3580 5 3581
spec 3556 1 3582
mp 992 3583 1775
mp 1044 1775 1775
intro 3585
intro 3586
mp 1046 1775 3587
intro 3588
dne 3589
refl 5
law 3591
subst 1607 5 1043 3590 3592
spec 324 1 1775
spec 323 112 3594
imp 3548 317
spec 3596 1 1775
mp 1042 1775 1775
intro 3598
intro 3599
mp 1046 1775 3600
intro 3601
dne 3602
mp 1042 3597 3603
mp 317 3595 3604
mp 432 3605 1775
subst 317 1043 5 3593 3606
mp 313 1775 3607
intro 3608
gen 3609
mp 1049 3584 3610
intro 3611
dne 3612
intro 3613
gen 3614
intro 3615
gen 3616
mp 3472 3502 3617
intro 3618
gen 3619
mp 1619 3468 3620
intro 3621
= 5 112
imp 1709 1218
imp 1711 1218
= 1364 584
imp 3626 89
imp 2992 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
= 1756 17
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 1755 3637
imp 1754 3638
imp 3639 89
imp 3632 3640
imp 3641 89
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3645 89
imp 3624 3646
imp 3647 89
imp 2383 1745
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 1764
imp 3654 89
imp 3655 89
imp 3269 3656
imp 3657 89
imp 3658 89
imp 3268 3659
imp 3660 89
= 17 127
imp 3661 3662
imp 3648 3663
imp 2308 1335
= 1043 591
imp 3666 89
imp 1817 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
= 1831 112
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 2309 3677
imp 1829 3678
imp 3679 89
imp 3672 3680
imp 3681 89
imp 3682 89
imp 3665 3683
imp 3684 89
imp 3685 89
imp 1783 3686
imp 3687 89
imp 1782 1400
imp 2308 1400
imp 996 1803
all 3691
all 3692
imp 3693 1031
imp 3694 89
imp 3695 89
imp 247 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 3326
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 3334
imp 3710 89
imp 3711 89
imp 3690 3712
imp 3713 89
imp 3714 89
imp 3689 3715
imp 3716 89
imp 3717 1595
imp 3688 3718
all 3719
imp 1855 1494
imp 2410 1494
imp 2352 1875
all 3723
all 3724
imp 3725 2372
imp 3726 89
imp 3727 89
imp 247 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 2429
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 2442
imp 3742 89
imp 3743 89
imp 3722 3744
imp 3745 89
imp 3746 89
imp 3721 3747
imp 3748 89
= 127 5
imp 3362 3750
imp 3749 3751
all 3752
all 3753
imp 2043 1335
imp 2507 1335
imp 1277 2063
all 3757
all 3758
imp 3759 1297
imp 3760 89
imp 3761 89
imp 247 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 2526
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 2539
imp 3776 89
imp 3777 89
imp 3756 3778
imp 3779 89
imp 3780 89
imp 3755 3781
imp 3782 89
imp 2507 1400
= 64 795
imp 3785 89
imp 2077 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 2508 2096
imp 2089 3792
imp 3793 89
imp 3791 3794
imp 3795 89
imp 3796 89
imp 3784 3797
imp 3798 89
imp 3799 89
imp 2044 3800
imp 3801 89
imp 3802 1595
imp 3783 3803
all 3804
all 3805
all 3806
imp 2647 1528
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1538 2659
imp 2166 3813
imp 3814 89
imp 3812 3815
imp 3816 89
imp 3817 89
imp 1495 3818
imp 3819 89
imp 3820 89
imp 2632 3821
imp 3822 89
imp 2154 1573
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1538 2173
imp 2166 3829
imp 3830 89
imp 3828 3831
imp 3832 89
imp 3833 89
imp 1557 3834
imp 3835 89
imp 3836 89
imp 2121 3837
imp 3838 89
imp 3839 1595
imp 3823 3840
all 3841
all 3842
all 3843
all 3844
spec 1602 267 1775
spec 3845 127 3846
spec 3807 5 3847
spec 3754 1 3848
spec 3720 112 3849
spec 3664 17 3850
mp 1594 3851 1775
mp 1555 3852 1775
mp 3623 1775 3853
intro 3854
gen 3855
mp 1605 1775 3856
intro 3857
dne 3858
intro 3859
gen 3860
intro 3861
gen 3862
gen 3863
gen 3864
gen 3865
mp 1614 3622 3866
intro 3867
imp 1492 89
= 25 127
imp 3870 89
all 3871
imp 3872 89
= 1329 5
imp 3874 89
all 3875
imp 3876 89
= 8 267
imp 3878 89
all 3879
imp 3880 89
= 127 1
imp 3881 3882
imp 3877 3883
spec 214 112 1775
spec 3884 5 3885
= 59 584
imp 3887 89
all 3888
imp 3889 89
imp 1526 3890
all 3891
imp 3892 1314
imp 1314 3892
imp 3894 89
imp 3893 3895
imp 1571 1572
all 3897
imp 2992 1744
all 3899
= 59 591
imp 3901 89
all 3902
imp 3903 89
imp 2383 3904
all 3905
= 1329 112
imp 3907 89
all 3908
imp 3909 89
imp 3906 3910
imp 3910 3906
imp 3912 89
imp 3911 3913
imp 3914 89
imp 1761 3915
imp 3900 3916
imp 1755 3917
imp 1754 3918
imp 3704 3325
all 3920
= 59 762
imp 3922 89
all 3923
imp 3924 89
imp 3324 3925
all 3926
= 1488 17
imp 3928 89
all 3929
imp 3930 89
imp 3927 3931
imp 3931 3927
imp 3933 89
imp 3932 3934
imp 3935 89
imp 1836 3936
imp 3921 3937
imp 2309 3938
imp 1829 3939
all 3940
imp 1889 1265
all 3942
= 169 1713
imp 3944 89
all 3945
imp 3946 89
imp 3947 1875
all 3948
all 3949
s 1234
* 3951 5
s 3952
= 737 3953
imp 3954 89
all 3955
imp 3956 89
* 1 3953
+ 3958 112
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3957 3964
imp 3965 89
imp 3966 89
imp 3950 3967
imp 3968 89
imp 3969 89
imp 247 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 569
all 3979
= 1705 17
imp 3981 89
all 3982
imp 3983 89
imp 3980 3984
imp 3984 3980
imp 3986 89
imp 3985 3987
imp 3988 89
imp 1908 3989
imp 3943 3990
imp 1219 3991
imp 1901 3992
all 3993
all 3994
imp 2077 1265
all 3996
imp 3770 569
all 3998
imp 3999 1314
imp 1314 3999
imp 4001 89
imp 4000 4002
imp 4003 89
imp 2096 4004
imp 3997 4005
imp 1219 4006
imp 2089 4007
all 4008
all 4009
all 4010
spec 1327 267 1775
spec 4011 112 4012
spec 3995 127 4013
spec 3941 5 4014
spec 3919 1 4015
= 1705 5
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
= 7 591
imp 4022 89
all 4023
imp 4024 89
imp 4021 4025
spec 631 267 1775
spec 4026 51 4027
mp 3869 4028 1775
mp 1537 4016 4029
mp 1538 4030 1775
imp 2992 1745
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 1764
imp 4037 89
imp 4038 89
imp 3625 4039
imp 4040 89
imp 4041 89
imp 3624 4042
imp 4043 89
imp 4044 3900
imp 3717 3921
all 4046
imp 1889 1403
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 1219 1908
imp 1901 4053
imp 4054 89
imp 4052 4055
imp 4056 89
imp 4057 89
imp 1402 4058
imp 4059 89
imp 4060 89
imp 1856 4061
imp 4062 89
imp 4063 3943
all 4064
all 4065
spec 1434 267 1775
spec 4066 127 4067
spec 4047 5 4068
spec 4045 1 4069
mp 1594 4070 1775
mp 3898 4031 4071
imp 4044 1763
imp 3717 3333
all 4074
imp 4063 4054
all 4076
all 4077
spec 1439 267 1775
spec 4078 127 4079
spec 4075 5 4080
spec 4073 1 4081
mp 1594 4082 1775
mp 1537 4083 4029
mp 1538 4084 1775
mp 1583 4072 4085
mp 3893 1775 1775
intro 4087
intro 4088
mp 3896 4086 4089
intro 4090
dne 4091
imp 3661 3906
imp 3704 3925
all 4094
imp 3717 4095
all 4096
imp 1889 569
all 4098
imp 4063 4099
all 4100
all 4101
spec 1446 267 1775
spec 4102 127 4103
spec 4097 112 4104
spec 4093 17 4105
mp 1555 4106 1775
mp 3892 4092 4107
mp 1314 3886 4108
imp 1571 3890
all 4110
imp 4111 3873
imp 3873 4111
imp 4113 89
imp 4112 4114
imp 1526 1527
all 4116
imp 2383 1744
all 4118
imp 2992 3904
all 4120
= 113 267
imp 4122 89
all 4123
imp 4124 89
imp 4121 4125
imp 4125 4121
imp 4127 89
imp 4126 4128
imp 4129 89
imp 1761 4130
imp 4119 4131
imp 1755 4132
imp 1754 4133
imp 1817 3925
all 4135
imp 4136 1314
imp 1314 4136
imp 4138 89
imp 4137 4139
imp 4140 89
imp 1836 4141
imp 3921 4142
imp 2309 4143
imp 1829 4144
all 4145
imp 3736 569
all 4147
= 1329 17
imp 4149 89
all 4150
imp 4151 89
imp 4148 4152
imp 4152 4148
imp 4154 89
imp 4153 4155
imp 4156 89
imp 1908 4157
imp 3943 4158
imp 1219 4159
imp 1901 4160
all 4161
all 4162
spec 4011 5 4012
spec 4163 127 4164
spec 4146 112 4165
spec 4134 17 4166
mp 1537 4167 4029
mp 1538 4168 1775
imp 3661 4119
spec 4047 112 4068
spec 4170 17 4171
mp 1555 4172 1775
mp 4117 4169 4173
imp 3661 1763
spec 4075 112 4080
spec 4175 17 4176
mp 1555 4177 1775
mp 1537 4178 4029
mp 1538 4179 1775
mp 1544 4174 4180
mp 4112 1775 1775
intro 4182
intro 4183
mp 4115 4181 4184
intro 4185
dne 4186
imp 4044 4121
spec 4097 5 4104
spec 4188 1 4189
mp 1594 4190 1775
mp 4111 4187 4191
mp 3873 4109 4192
mp 1595 1775 4193
intro 4194
imp 1571 1456
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 1466 1583
imp 1537 4201
imp 4202 89
imp 4200 4203
imp 4204 89
imp 4205 89
imp 1454 4206
imp 4207 89
imp 4208 89
imp 1556 4209
imp 4210 89
imp 1453 1218
imp 2992 1456
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 1466 1761
imp 1754 4218
imp 4219 89
imp 4217 4220
imp 4221 89
imp 4222 89
imp 4212 4223
imp 4224 89
imp 4225 89
imp 3624 4226
imp 4227 89
imp 4228 1218
imp 3704 1456
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 1466 1836
imp 1829 4235
imp 4236 89
imp 4234 4237
imp 4238 89
imp 4239 89
imp 1454 4240
imp 4241 89
imp 4242 89
imp 3689 4243
imp 4244 89
imp 4245 1400
all 4246
spec 1481 267 1775
spec 4247 5 4248
spec 4229 1 4249
imp 191 1218
= 1364 5
imp 4252 89
imp 2992 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 192 3637
imp 1754 4259
imp 4260 89
imp 4258 4261
imp 4262 89
imp 4263 89
imp 4251 4264
imp 4265 89
imp 4266 89
imp 3624 4267
imp 4268 89
subst 4269 127 0 1775 1775
mp 4211 4250 4270
subst 1607 5 0 4271 3592
imp 1453 1335
= 1043 0
imp 4274 89
imp 1526 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 1466 1544
imp 1537 4281
imp 4282 89
imp 4280 4283
imp 4284 89
imp 4285 89
imp 4273 4286
imp 4287 89
imp 4288 89
imp 1493 4289
imp 4290 89
imp 1453 1494
imp 2383 1456
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 4220
imp 4298 89
imp 4299 89
imp 4292 4300
imp 4301 89
imp 4302 89
imp 3268 4303
imp 4304 89
imp 4305 1494
spec 4247 112 4248
spec 4306 17 4307
imp 191 1494
= 1636 5
imp 4310 89
imp 2383 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 192 2902
imp 1754 4317
imp 4318 89
imp 4316 4319
imp 4320 89
imp 4321 89
imp 4309 4322
imp 4323 89
imp 4324 89
imp 3268 4325
imp 4326 89
subst 4327 127 0 1775 1775
mp 4291 4308 4328
subst 3882 0 5 4272 4329
mp 1595 1775 4330
intro 4331
mp 1538 4195 4332
intro 4333
dne 4334
mp 1595 1775 4335
intro 4336
imp 4044 3624
imp 3717 3689
all 4339
imp 4063 1856
all 4341
all 4342
spec 1486 267 1775
spec 4343 127 4344
spec 4340 5 4345
spec 4338 1 4346
mp 1594 4347 1775
mp 1492 4348 1775
subst 1607 5 0 4349 3592
imp 3661 3268
spec 4340 112 4345
spec 4351 17 4352
mp 1555 4353 1775
mp 1492 4354 1775
subst 3882 0 5 4350 4355
mp 1595 1775 4356
intro 4357
mp 3869 4337 4358
intro 4359
dne 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
gen 4366
gen 4367
gen 4368
mp 1603 3868 4369
intro 4370
mp 1399 1775 1775
intro 4372
mp 1420 1775 1775
intro 4374
intro 4375
mp 1422 1775 4376
intro 4377
dne 4378
mp 1420 4373 4379
intro 4380
mp 1408 1775 1775
intro 4382
intro 4383
mp 1422 1775 4384
intro 4385
dne 4386
mp 1408 4381 4387
intro 4388
mp 1423 1775 1775
intro 4390
intro 4391
mp 1425 1775 4392
intro 4393
dne 4394
mp 1423 4389 4395
intro 4396
mp 1402 1775 1775
intro 4398
intro 4399
mp 1425 1775 4400
intro 4401
dne 4402
mp 1402 4397 4403
intro 4404
mp 1426 1775 1775
intro 4406
intro 4407
mp 1428 1775 4408
intro 4409
dne 4410
mp 1426 4405 4411
intro 4412
mp 1401 1775 1775
intro 4414
intro 4415
mp 1428 1775 4416
intro 4417
dne 4418
mp 1401 4413 4419
intro 4420
mp 1429 4421 1775
intro 4422
intro 4423
gen 4424
gen 4425
gen 4426
gen 4427
mp 1487 4371 4428
intro 4429
mp 1453 1775 3034
intro 4431
mp 1469 1775 1775
intro 4433
intro 4434
mp 1471 1775 4435
intro 4436
dne 4437
mp 1469 4432 4438
intro 4439
mp 1461 1775 1775
intro 4441
intro 4442
mp 1471 1775 4443
intro 4444
dne 4445
mp 1461 4440 4446
intro 4447
mp 1472 1775 1775
intro 4449
intro 4450
mp 1474 1775 4451
intro 4452
dne 4453
mp 1472 4448 4454
intro 4455
mp 1454 1775 1775
intro 4457
intro 4458
mp 1474 1775 4459
intro 4460
dne 4461
mp 1454 4456 4462
intro 4463
mp 1475 1775 1775
intro 4465
intro 4466
mp 1477 1775 4467
intro 4468
dne 4469
mp 1475 4464 4470
intro 4471
mp 1452 1775 1775
intro 4473
intro 4474
mp 1477 1775 4475
intro 4476
dne 4477
mp 1452 4472 4478
intro 4479
mp 1478 4480 1775
intro 4481
gen 4482
gen 4483
gen 4484
mp 1482 4430 4485
intro 4486
spec 567 5 1775
imp 1363 1365
imp 1555 4489
imp 2383 3627
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 3640
imp 4496 89
imp 4497 89
imp 3269 4498
imp 4499 89
imp 4500 89
imp 3268 4501
imp 4502 89
imp 1526 1572
imp 4503 4504
all 4505
imp 1743 1744
imp 2348 4507
all 4508
all 4509
imp 1855 1218
imp 1165 1875
all 4512
all 4513
imp 4514 1352
imp 4515 89
imp 4516 89
imp 247 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 1366
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
= 1903 17
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 1372 4535
imp 1901 4536
imp 4537 89
imp 4530 4538
imp 4539 89
imp 4540 89
imp 1336 4541
imp 4542 89
imp 4543 89
imp 4511 4544
imp 4545 89
imp 3704 1265
imp 4546 4547
all 4548
all 4549
all 4550
spec 1394 127 1775
spec 4551 112 4552
spec 4510 17 4553
spec 4506 5 4554
spec 4490 1 4555
mp 1388 4556 1775
mp 1209 4557 1775
mp 1265 4488 4558
intro 4559
intro 4560
gen 4561
intro 4562
gen 4563
gen 4564
gen 4565
gen 4566
mp 1447 4487 4567
intro 4568
mp 1412 1775 1775
mp 1219 4570 1775
intro 4571
mp 1420 4572 4379
intro 4573
mp 1408 4574 4387
intro 4575
mp 1423 4576 4395
intro 4577
mp 1402 4578 4403
intro 4579
mp 1426 4580 4411
intro 4581
mp 1401 4582 4419
intro 4583
mp 1429 4584 1775
intro 4585
intro 4586
intro 4587
gen 4588
gen 4589
gen 4590
gen 4591
mp 1440 4569 4592
intro 4593
intro 4558
gen 4595
intro 4596
gen 4597
gen 4598
gen 4599
gen 4600
mp 1435 4594 4601
intro 4602
= 3220 127
imp 1339 1184
imp 4605 89
imp 4606 89
imp 247 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
= 634 1283
imp 4616 89
all 4617
imp 4618 89
+ 1288 127
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 1515 4628
imp 4629 89
imp 4630 89
imp 247 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 1526 104
imp 4639 4640
= 634 2358
imp 4642 89
all 4643
imp 4644 89
+ 2363 127
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4645 4651
imp 4652 89
imp 4653 89
imp 2355 4654
imp 4655 89
imp 4656 89
imp 247 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 2383 104
imp 4665 4666
all 4667
imp 3693 1067
imp 4669 89
imp 4670 89
imp 247 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 3704 104
imp 4679 4680
all 4681
all 4682
spec 1083 267 1775
spec 4683 112 4684
spec 4668 1 4685
spec 4641 5 4686
mp 1363 4687 1775
mp 4615 4688 1775
subst 1527 1 5 4689 1775
intro 4690
mp 1365 1775 1775
intro 4692
intro 4693
mp 1367 1775 4694
intro 4695
dne 4696
mp 1365 4691 4697
intro 4698
mp 1363 1775 1775
intro 4700
intro 4701
mp 1367 1775 4702
intro 4703
dne 4704
mp 1363 4699 4705
intro 4706
mp 1368 4707 1775
mp 4604 1775 4708
intro 4709
gen 4710
mp 1370 1775 4711
intro 4712
dne 4713
intro 4714
mp 1379 1775 1775
intro 4716
intro 4717
mp 1381 1775 4718
intro 4719
dne 4720
mp 1379 4715 4721
intro 4722
mp 1371 1775 1775
intro 4724
intro 4725
mp 1381 1775 4726
intro 4727
dne 4728
mp 1371 4723 4729
intro 4730
mp 1382 1775 1775
intro 4732
intro 4733
mp 1384 1775 4734
intro 4735
dne 4736
mp 1382 4731 4737
intro 4738
mp 1336 1775 1775
intro 4740
intro 4741
mp 1384 1775 4742
intro 4743
dne 4744
mp 1336 4739 4745
intro 4746
mp 1385 1775 1775
intro 4748
intro 4749
mp 1387 1775 4750
intro 4751
dne 4752
mp 1385 4747 4753
intro 4754
mp 1334 1775 1775
intro 4756
intro 4757
mp 1387 1775 4758
intro 4759
dne 4760
mp 1334 4755 4761
intro 4762
mp 1388 4763 1775
intro 4764
intro 4765
gen 4766
gen 4767
gen 4768
gen 4769
gen 4770
mp 1395 4603 4771
intro 4772
imp 1264 89
all 4774
imp 755 1512
all 4776
all 4777
imp 4778 849
imp 4779 89
imp 4780 89
imp 247 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
spec 907 127 1775
spec 4792 5 4793
imp 2352 1512
all 4795
all 4796
imp 4797 2372
imp 4798 89
imp 4799 89
imp 247 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 755 1729
all 4811
all 4812
imp 4813 849
imp 4814 89
imp 4815 89
imp 247 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
spec 907 267 1775
spec 4827 127 4828
* 17 591
* 4830 1
= 4831 267
imp 4832 89
all 4833
imp 4834 89
= 1756 112
imp 4836 89
all 4837
imp 4838 89
* 17 112
= 4831 4840
imp 4841 89
all 4842
imp 4843 89
imp 1400 89
* 112 762
* 4846 1
= 4847 148
imp 4848 89
all 4849
imp 4850 89
imp 4851 1835
imp 1219 4852
* 146 1
* 127 5
= 4854 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 912
imp 1372 4860
all 4861
spec 1228 5 1775
spec 4862 584 4863
spec 4853 17 4864
= 267 1
subst 1607 5 0 1775 3592
spec 49 17 1775
subst 4274 0 5 4867 4868
= 1 4840
refl 3220
law 4871
subst 4870 3220 127 1775 4872
subst 4866 3220 0 4869 4873
mp 1494 1775 4874
intro 4875
mp 4845 4865 4876
= 4847 5
imp 4878 89
all 4879
imp 4880 89
subst 4881 127 3220 4873 1775
mp 4844 4877 4882
mp 4839 1775 4883
intro 4884
= 4831 5
imp 4886 89
all 4887
imp 4888 89
= 4847 17
imp 4890 89
all 4891
imp 4892 89
imp 912 4881
imp 4893 4894
* 127 795
* 4896 1
= 4897 17
imp 4898 89
all 4899
imp 4900 89
= 4897 5
imp 4902 89
all 4903
imp 4904 89
imp 912 4905
imp 4901 4906
all 4907
spec 920 922 1775
spec 4908 1 4909
spec 4895 127 4910
= 169 2356
imp 4912 89
all 4913
imp 4914 89
imp 4915 1512
all 4916
all 4917
s 4896
+ 4919 1
s 861
* 4921 5
s 4922
= 4920 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 4896
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4918 4937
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
= 634 584
imp 4949 89
all 4950
imp 4951 89
+ 635 1
= 4953 591
imp 4954 89
all 4955
imp 4956 89
= 169 3297
imp 4958 89
all 4959
imp 4960 89
imp 4961 1729
all 4962
all 4963
* 267 1234
s 4965
+ 4966 1
s 1281
* 4968 5
s 4969
= 4967 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 4965
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 4983 89
imp 4964 4984
imp 4985 89
imp 4986 89
imp 247 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 3293 1729
all 4996
all 4997
imp 4998 3313
imp 4999 89
imp 5000 89
imp 247 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 4881
imp 4995 5010
imp 4957 5011
= 2283 762
imp 5013 89
all 5014
imp 5015 89
= 169 3951
imp 5017 89
all 5018
imp 5019 89
imp 5020 1803
all 5021
all 5022
s 2356
* 5024 5
s 5025
= 634 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 127
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5039 89
imp 5023 5040
imp 5041 89
imp 5042 89
imp 247 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 3947 1803
all 5052
all 5053
imp 5054 3967
imp 5055 89
imp 5056 89
imp 247 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 912
imp 5051 5066
imp 5016 5067
all 5068
+ 1281 1
= 5070 112
imp 5071 89
all 5072
imp 5073 89
s 1496
= 169 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 1875
all 5080
all 5081
s 3297
* 5083 5
s 5084
= 634 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 127
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5082 5099
imp 5100 89
imp 5101 89
imp 247 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 1889 912
imp 5110 5111
imp 5074 5112
all 5113
all 5114
imp 1165 2063
all 5116
all 5117
imp 5118 1184
imp 5119 89
imp 5120 89
imp 247 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 2077 912
imp 5129 5130
imp 132 5131
all 5132
all 5133
all 5134
spec 1216 584 1775
spec 5135 371 5136
spec 5115 267 5137
spec 5069 922 5138
spec 5012 1 5139
= 1488 127
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
spec 4026 112 4027
mp 5145 5146 1775
mp 4952 5140 5147
imp 1165 1512
all 5149
all 5150
imp 5151 1184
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
imp 1277 1729
all 5163
all 5164
imp 5165 1297
imp 5166 89
imp 5167 89
imp 247 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
* 112 1234
s 5177
+ 5178 1
= 5179 4970
imp 5180 89
all 5181
imp 5182 89
+ 4975 5177
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 4964 5192
imp 5193 89
imp 5194 89
imp 247 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5176 5203
imp 865 1803
all 5205
all 5206
* 112 1496
s 5208
+ 5209 1
= 5210 874
imp 5211 89
all 5212
imp 5213 89
+ 879 5208
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5221 89
imp 5222 89
imp 5207 5223
imp 5224 89
imp 5225 89
imp 247 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 2464 5234
all 5235
spec 902 584 1775
spec 5236 112 5237
spec 5204 5 5238
mp 5162 5239 1775
mp 4948 5148 5240
mp 4808 5241 1775
mp 4889 4911 5242
imp 5009 3890
spec 5244 1 1775
mp 4808 5245 1775
mp 440 5243 5246
mp 4835 4885 5247
intro 5248
imp 5176 1527
spec 5250 5 1775
mp 5162 5251 1775
mp 4604 5249 5252
mp 89 1775 5253
intro 5254
gen 5255
mp 4810 4829 5256
intro 5257
dne 5258
mp 89 1775 5259
intro 5260
gen 5261
mp 4775 4794 5262
intro 5263
dne 5264
intro 5265
dne 5266
intro 5267
mp 1315 1775 5268
imp 5151 1352
imp 5270 89
imp 5271 89
imp 247 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
spec 4827 17 4828
= 70 267
imp 5284 89
all 5285
imp 5286 89
= 1413 17
imp 5288 89
all 5289
imp 5290 89
imp 912 1417
imp 5291 5292
all 5293
spec 920 5 1775
spec 5294 1 5295
spec 918 127 5296
imp 4797 4654
imp 5298 89
imp 5299 89
imp 247 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
= 1705 267
imp 5309 89
all 5310
imp 5311 89
= 4953 3299
imp 5313 89
all 5314
imp 5315 89
+ 3304 267
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
imp 5324 89
imp 4998 5325
imp 5326 89
imp 5327 89
imp 247 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5176 916
imp 5336 5337
imp 5312 5338
= 1778 584
imp 5340 89
all 5341
imp 5342 89
= 634 3953
imp 5344 89
all 5345
imp 5346 89
+ 3958 127
= 17 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
imp 5054 5356
imp 5357 89
imp 5358 89
imp 247 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 2352 1803
all 5368
all 5369
imp 5370 2372
imp 5371 89
imp 5372 89
imp 247 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 912
imp 5367 5382
imp 5343 5383
all 5384
= 1851 112
imp 5386 89
all 5387
imp 5388 89
= 169 1787
imp 5390 89
all 5391
imp 5392 89
imp 5393 1875
all 5394
all 5395
* 5075 5
s 5397
= 634 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 127
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 89
imp 5396 5412
imp 5413 89
imp 5414 89
imp 247 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 5111
imp 5389 5424
all 5425
all 5426
spec 5135 267 5136
spec 5427 112 5428
spec 5385 5 5429
spec 5339 1 5430
mp 5144 5431 1775
mp 5308 5432 1775
mp 5280 5433 1775
mp 912 5297 5434
spec 438 17 1775
spec 5250 1 1775
mp 5280 5437 1775
mp 1365 5436 5438
intro 5439
mp 440 5435 5440
mp 5287 1775 5441
intro 5442
gen 5443
mp 5282 5283 5444
intro 5445
dne 5446
intro 5447
gen 5448
intro 5449
mp 1316 5269 5450
intro 5451
intro 5452
intro 5453
intro 5454
intro 5455
gen 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 1328 4773 5461
intro 5462
spec 328 1 1775
= 127 193
imp 5465 89
all 5466
spec 198 112 1775
mp 1372 5468 1775
= 148 17
* 148 193
= 5471 220
* 146 193
* 112 193
= 5473 5474
= 146 112
imp 5475 5476
* 1123 193
= 5478 221
= 1123 5
imp 5479 5480
all 5481
spec 229 148 1775
spec 5482 17 5483
spec 5477 1 5484
= 4854 326
* 146 267
= 5487 1
* 3085 5
* 17 127
* 267 127
* 5491 17
= 5492 1
= 1268 3571
spec 66 127 1775
spec 5494 17 5495
subst 5493 146 5490 5496 1775
* 5 3052
= 1 5492
* 3052 5
* 127 267
* 5501 17
= 5502 1
* 112 3224
* 17 267
* 127 5505
= 5506 1
* 3230 127
* 5490 1
* 17 1413
= 5509 5510
spec 3253 112 3254
spec 5511 127 5512
* 148 127
= 5487 3571
= 1413 1636
spec 66 112 1775
spec 5516 5 5517
refl 5514
law 5519
subst 5515 148 3230 5518 5520
= 1 5487
* 127 70
= 4854 5523
* 267 5
* 5525 1
* 267 59
= 5526 5527
all 5528
spec 86 112 1775
spec 5529 5 5530
spec 5524 127 5531
subst 5522 5514 5504 5532 5520
subst 5507 5514 5508 5521 5533
subst 5507 5508 5498 5513 5534
* 112 4855
* 267 17
* 127 5537
= 5538 1413
spec 5494 5 5495
refl 5536
law 5541
subst 5539 4855 3224 5540 5542
* 5501 1
* 127 1268
= 5544 5545
spec 5529 127 5530
spec 5546 5 5547
subst 5503 5536 5504 5543 5548
subst 5503 5504 5498 5535 5549
= 5492 1364
spec 5494 112 5495
refl 5489
law 5553
subst 5551 3085 3052 5552 5554
subst 5493 5500 5498 5550 5555
subst 5499 5489 5498 5556 5554
subst 5488 5508 5498 5513 5521
subst 5488 5498 5489 5557 5558
subst 5488 5489 5490 5497 5559
subst 5486 127 193 1775 5560
mp 5472 5485 5561
mp 5470 1775 5562
intro 5563
gen 5564
mp 5467 5469 5565
intro 5566
dne 5567
mp 909 5464 5568
intro 5569
mp 330 1775 5570
intro 5571
gen 5572
mp 1223 1775 5573
intro 5574
dne 5575
intro 5576
intro 5577
gen 5578
gen 5579
gen 5580
mp 1229 5463 5581
intro 5582
spec 4827 1 4828
= 1413 112
imp 5585 89
all 5586
imp 5587 89
= 4953 1283
imp 5589 89
all 5590
imp 5591 89
+ 1288 267
= 17 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
imp 5600 89
imp 1515 5601
imp 5602 89
imp 5603 89
imp 247 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
* 584 112
s 5613
+ 5614 1
= 5615 1283
imp 5616 89
all 5617
imp 5618 89
+ 1288 5613
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
imp 1515 5628
imp 5629 89
imp 5630 89
imp 247 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
* 591 127
s 5640
+ 5641 1
= 5642 2358
imp 5643 89
all 5644
imp 5645 89
+ 2363 5640
= 17 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
imp 5654 89
imp 2355 5655
imp 5656 89
imp 5657 89
imp 247 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
= 4855 1
imp 2383 5667
imp 5666 5668
= 634 3299
imp 5670 89
all 5671
imp 5672 89
+ 3304 127
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 3296 5682
imp 5683 89
imp 5684 89
imp 247 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 3324 104
imp 5693 5694
all 5695
imp 1878 1067
imp 5697 89
imp 5698 89
imp 247 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 1889 104
imp 5707 5708
all 5709
all 5710
spec 1083 584 1775
spec 5711 127 5712
spec 5696 326 5713
spec 5669 17 5714
imp 583 1729
all 5716
all 5717
* 371 5
s 5719
= 5642 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 5640
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5718 5734
imp 5735 89
imp 5736 89
imp 247 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
+ 1496 591
= 169 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 1729
all 5751
all 5752
* 591 112
s 5754
+ 5755 1
+ 795 267
s 5757
* 5758 5
s 5759
= 5756 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 5754
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 5753 5774
imp 5775 89
imp 5776 89
imp 247 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 1743 5785
imp 3156 1803
all 5787
all 5788
* 762 112
s 5790
+ 5791 1
= 5792 3163
imp 5793 89
all 5794
imp 5795 89
+ 3168 5790
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 5789 5805
imp 5806 89
imp 5807 89
imp 247 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 2464 5816
all 5817
= 2283 2358
imp 5819 89
all 5820
imp 5821 89
+ 2363 584
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 5830 89
imp 4797 5831
imp 5832 89
imp 5833 89
imp 247 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
+ 1787 584
= 169 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 1875
all 5848
all 5849
+ 1496 127
s 5851
* 5852 5
s 5853
= 1125 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 1123
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 89
imp 5850 5868
imp 5869 89
imp 5870 89
imp 247 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 2561 5879
all 5880
all 5881
imp 5009 5882
spec 3211 267 3212
spec 5883 112 5884
mp 5842 5885 1775
spec 5818 5 5886
spec 5786 1 5887
mp 4789 5888 1775
subst 5745 547 127 1775 5889
mp 5639 5715 5890
mp 5612 5891 1775
= 326 326
= 1413 4855
imp 5894 89
spec 5895 1 1775
refl 326
law 5897
mp 5893 5896 5898
intro 5899
subst 1272 326 17 5892 5900
mp 5588 1775 5901
intro 5902
gen 5903
mp 4791 5584 5904
intro 5905
dne 5906
mp 330 1775 5907
intro 5908
gen 5909
mp 131 1775 5910
intro 5911
dne 5912
intro 5913
intro 5914
intro 5915
gen 5916
gen 5917
gen 5918
gen 5919
gen 5920
mp 1217 5583 5921
intro 5922
+ 762 861
= 169 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 1100
all 5929
all 5930
+ 584 633
s 5932
* 5933 5
s 5934
= 1125 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 1123
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
imp 5931 5949
imp 5950 89
imp 5951 89
imp 247 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 3570 5960
all 5961
imp 1156 5962
all 5963
imp 251 1012
all 5965
all 5966
imp 5967 953
imp 5968 89
imp 5969 89
imp 247 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
+ 591 0
= 169 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 1012
all 5984
all 5985
+ 267 0
s 5987
* 5988 5
s 5989
= 3087 5990
imp 5991 89
all 5992
imp 5993 89
* 1 5990
+ 5995 3085
= 17 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5994 6001
imp 6002 89
imp 6003 89
imp 5986 6004
imp 6005 89
imp 6006 89
imp 247 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 5978 6015
all 6016
ind 1156
+ 762 0
= 169 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 1100
all 6024
all 6025
+ 584 0
s 6027
* 6028 5
s 6029
= 737 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 112
= 17 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 89
imp 6026 6044
imp 6045 89
imp 6046 89
imp 247 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
= 1 69
= 70 17
imp 251 1100
all 6058
all 6059
imp 6060 953
imp 6061 89
imp 6062 89
imp 247 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 965
spec 967 112 1775
spec 6072 1 6073
mp 5978 6074 1775
subst 3476 1 51 6075 3496
spec 53 5 1775
subst 6057 51 1 6076 6077
refl 59
law 6079
subst 6056 59 5 6078 6080
imp 583 1100
all 6082
all 6083
= 4953 5720
imp 6085 89
all 6086
imp 6087 89
+ 5725 267
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 6084 6097
imp 6098 89
imp 6099 89
imp 247 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
+ 17 0
+ 112 0
= 1 6110
add0 17
law 6112
refl 6109
law 6114
subst 6111 6109 17 6113 6115
subst 6108 17 6109 6116 1775
subst 6055 5 59 6081 6117
intro 6118
gen 6119
mp 6017 6018 6120
imp 3506 1250
all 6122
all 6123
imp 6124 3526
imp 6125 89
imp 6126 89
imp 247 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
= 5 2384
imp 6136 89
imp 5280 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6135 6142
imp 865 1512
all 6144
all 6145
imp 6146 981
imp 6147 89
imp 6148 89
imp 247 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
= 5 2466
imp 6158 89
imp 1743 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6157 6164
all 6165
spec 1053 127 1775
spec 6166 5 6167
spec 6143 1 6168
mp 3570 6169 1775
+ 795 1281
= 169 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 1250
all 6176
all 6177
* 584 127
s 6179
+ 6180 1
+ 591 635
s 6182
* 6183 5
s 6184
= 6181 6185
imp 6186 89
all 6187
imp 6188 89
* 1 6185
+ 6190 6179
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6189 6196
imp 6197 89
imp 6198 89
imp 6178 6199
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
+ 1234 2356
= 169 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 1512
all 6216
all 6217
s 5924
* 6219 5
s 6220
= 737 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 112
= 17 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
imp 6234 89
imp 6218 6235
imp 6236 89
imp 6237 89
imp 247 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
* 326 267
* 4855 584
= 6248 1
* 112 3571
* 127 922
= 6251 1413
subst 1607 5 3571 1775 3592
refl 6250
law 6254
subst 6252 3571 5 6253 6255
* 1 869
= 1 6251
= 6251 1
* 1043 267
* 3224 1
* 5 1413
= 6261 6262
spec 85 112 3237
spec 6263 267 6264
= 6248 2384
spec 5516 1 5517
refl 6247
law 6268
subst 6266 326 1043 6267 6269
= 1 6248
* 4855 1
* 127 59
= 6272 6273
spec 5529 1 5530
spec 6274 267 6275
subst 6271 6247 6250 6276 6269
subst 6259 6247 6260 6270 6277
subst 6259 6260 6257 6265 6278
subst 6258 6250 6257 6279 6255
subst 6249 6260 6257 6265 6270
subst 6249 6257 6250 6280 6281
subst 6249 6250 148 6256 6282
imp 583 1512
all 6284
all 6285
* 5640 795
s 6287
+ 6288 1
= 6289 5720
imp 6290 89
all 6291
imp 6292 89
+ 5725 6287
= 17 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 6301 89
imp 6286 6302
imp 6303 89
imp 6304 89
imp 247 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
s 133
+ 127 168
+ 267 112
s 6316
= 6317 1
+ 17 127
+ 51 6319
+ 267 371
= 1 6321
= 6321 1
+ 51 17
+ 127 6324
+ 51 112
+ 267 6326
= 6327 1
+ 51 133
+ 51 6316
= 6330 304
+ 1 267
= 1329 6332
spec 15 127 1775
spec 6333 17 6334
refl 6329
law 6336
subst 6331 133 6319 6335 6337
+ 267 304
+ 51 1329
= 6339 6340
+ 584 8
+ 5 1488
= 6342 6343
all 6344
spec 34 127 1775
spec 6345 51 6346
spec 6341 17 6347
subst 6328 6329 6320 6338 6348
= 6321 1329
= 371 1
+ 17 51
+ 1 112
= 113 6353
spec 15 17 1775
spec 6354 51 6355
+ 112 51
= 1 6357
= 6357 1
s 6109
s 6110
= 6361 193
refl 6360
law 6363
subst 6362 6109 17 6113 6364
addS 17 0
law 6366
subst 6359 6360 168 6365 6367
refl 6352
law 6369
subst 6358 6352 168 6368 6370
subst 6351 6352 6324 6356 6371
refl 6315
law 6373
subst 6350 168 6324 6372 6374
subst 6323 6325 6320 6349 6375
subst 6322 6315 6320 6376 6374
+ 6319 51
+ 112 267
+ 6379 51
= 6380 1
+ 51 127
+ 17 6382
+ 112 304
+ 51 113
= 6384 6385
+ 127 8
+ 5 128
= 6387 6388
all 6389
spec 34 17 1775
spec 6390 51 6391
spec 6386 127 6392
+ 127 51
+ 17 6394
+ 267 51
+ 112 6396
= 6397 113
spec 6333 51 6334
refl 6395
law 6400
subst 6398 6394 6382 6399 6401
+ 6379 1
+ 112 1329
= 6403 6404
+ 2562 1
= 6406 6387
all 6407
spec 23 17 1775
spec 6408 127 6409
spec 6405 51 6410
subst 6381 6395 6383 6402 6411
subst 6381 6383 6320 6393 6412
s 6319
= 1 6380
+ 6319 0
s 6416
+ 6379 0
s 6418
= 6419 193
add0 6319
law 6421
refl 6417
law 6423
subst 6420 6416 6319 6422 6424
addS 6319 0
law 6426
subst 6381 6417 6414 6425 6427
refl 6378
law 6429
subst 6415 6378 6414 6428 6430
= 6317 193
refl 6314
law 6433
subst 6432 133 6319 6335 6434
subst 6318 6414 6378 6431 6435
subst 6318 6378 6320 6413 6436
subst 6318 6320 6315 6377 6437
imp 1643 1250
all 6439
all 6440
= 5615 1650
imp 6442 89
all 6443
imp 6444 89
+ 1655 5613
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 6441 6454
imp 6455 89
imp 6456 89
imp 247 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 2857 1512
all 6466
all 6467
imp 6468 2877
imp 6469 89
imp 6470 89
imp 247 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
s 2853
= 169 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 1512
all 6485
all 6486
* 112 795
s 6488
+ 6489 1
s 2861
* 6491 5
s 6492
= 6490 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 6488
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
imp 6506 89
imp 6487 6507
imp 6508 89
imp 6509 89
imp 247 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6479 6518
imp 865 1729
all 6520
all 6521
= 5179 874
imp 6523 89
all 6524
imp 6525 89
+ 879 5177
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6534 89
imp 6522 6535
imp 6536 89
imp 6537 89
imp 247 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 4824 6546
all 6547
spec 902 267 1775
spec 6548 133 6549
spec 6519 326 6550
= 5756 2863
imp 6552 89
all 6553
imp 6554 89
+ 2868 5754
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 89
imp 6468 6564
imp 6565 89
imp 6566 89
imp 247 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 5280 6575
spec 6576 1 1775
mp 1264 6577 1775
mp 6465 6551 6578
subst 6313 6314 6315 6438 6579
subst 6246 6247 148 6283 6580
intro 6581
mp 3572 1775 1775
intro 6583
intro 6584
mp 3574 1775 6585
intro 6586
dne 6587
mp 3572 6582 6588
intro 6589
mp 1264 1775 1775
intro 6591
intro 6592
mp 3574 1775 6593
intro 6594
dne 6595
mp 1264 6590 6596
intro 6597
mp 3575 6598 1775
mp 6210 1775 6599
intro 6600
gen 6601
mp 3577 6170 6602
intro 6603
dne 6604
intro 6605
gen 6606
intro 6607
gen 6608
mp 5964 6121 6609
intro 6610
gen 6611
gen 6612
gen 6613
mp 1161 5923 6614
intro 6615
= 634 3512
imp 6617 89
all 6618
imp 6619 89
+ 3517 127
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6620 6626
imp 6627 89
imp 6628 89
imp 3509 6629
imp 6630 89
imp 6631 89
imp 247 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 3537 104
imp 6640 6641
all 6642
all 6643
imp 1082 6644
all 6645
= 634 234
imp 6647 89
all 6648
imp 6649 89
+ 239 127
= 17 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 6658 89
imp 3479 6659
imp 6660 89
imp 6661 89
imp 247 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 3490 104
imp 6670 6671
all 6672
all 6673
ind 1082
= 17 1
imp 5978 965
spec 967 17 1775
spec 6677 1 6678
mp 3490 6679 1775
subst 3476 1 51 6680 3496
spec 6677 5 6678
mp 6670 6682 1775
subst 6676 51 1 6681 6683
intro 6684
intro 6685
gen 6686
gen 6687
mp 6674 6675 6688
= 17 1636
imp 6690 89
imp 3548 6691
imp 6692 89
imp 6693 89
all 6694
imp 4915 1100
all 6696
all 6697
= 737 4923
imp 6699 89
all 6700
imp 6701 89
+ 4928 112
= 17 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6702 6708
imp 6709 89
imp 6710 89
imp 6698 6711
imp 6712 89
imp 6713 89
imp 247 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 1308 3573
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6722 6727
imp 865 1250
all 6729
all 6730
imp 6731 981
imp 6732 89
imp 6733 89
imp 247 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 1571 6137
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6742 6747
all 6748
spec 1053 112 1775
spec 6749 17 6750
spec 6728 5 6751
mp 6640 6752 1775
= 17 3571
imp 6754 89
imp 1308 6755
imp 6756 89
imp 6757 89
all 6758
= 634 4923
imp 6760 89
all 6761
imp 6762 89
+ 4928 127
= 17 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
imp 6771 89
imp 6698 6772
imp 6773 89
imp 6774 89
imp 247 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 4961 1250
all 6784
all 6785
= 737 4970
imp 6787 89
all 6788
imp 6789 89
+ 4975 112
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
imp 6798 89
imp 6786 6799
imp 6800 89
imp 6801 89
imp 247 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 4808 6137
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6810 6815
spec 6166 112 6167
spec 6816 5 6817
mp 6783 6818 1775
= 112 17
= 2889 1
= 1 112
mp 6754 1775 1775
intro 6823
intro 6824
mp 6756 1775 6825
intro 6826
dne 6827
refl 17
law 6829
subst 6822 17 3571 6828 6830
= 2889 2384
imp 1280 4628
imp 6833 89
imp 6834 89
imp 247 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
= 4953 2358
imp 6844 89
all 6845
imp 6846 89
+ 2363 267
= 17 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 6855 89
imp 4797 6856
imp 6857 89
imp 6858 89
imp 247 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 4808 6676
imp 6867 6868
imp 4998 5682
imp 6870 89
imp 6871 89
imp 247 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 5009 104
imp 6880 6881
all 6882
spec 6883 5 1775
spec 6869 1 6884
= 112 268
imp 6886 89
imp 6843 6887
mp 6843 1775 1775
intro 6889
intro 6890
mp 6888 1775 6891
intro 6892
dne 6893
mp 6843 6885 6894
mp 1308 1775 1775
intro 6896
intro 6897
mp 6756 1775 6898
intro 6899
dne 6900
mp 1308 6895 6901
subst 6832 5 1 6902 3043
subst 6821 3571 17 6831 6903
mp 6886 1775 1775
intro 6905
intro 6906
mp 6888 1775 6907
intro 6908
dne 6909
subst 3882 268 17 6904 6910
mp 6820 1775 6911
intro 6912
gen 6913
mp 6759 6819 6914
intro 6915
dne 6916
mp 37 1775 6917
intro 6918
gen 6919
mp 6695 6753 6920
intro 6921
dne 6922
intro 6923
intro 6924
gen 6925
gen 6926
intro 6927
gen 6928
mp 6646 6689 6929
gen 6930
mp 1084 6616 6931
intro 6932
imp 6695 89
= 112 3571
imp 6935 89
imp 1308 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
* 635 17
s 6942
= 7 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 5
= 112 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
imp 6956 89
all 6957
= 267 259
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 257 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
all 6968
spec 408 5 1775
spec 6969 1 6970
spec 406 112 6971
= 127 2384
imp 6973 89
imp 4808 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
spec 6977 1 1775
= 127 240
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 238 6985
imp 6986 89
= 584 259
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 257 6992
imp 6993 89
= 584 1092
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 1091 6999
imp 7000 89
imp 6994 7001
imp 1165 7002
all 7003
all 7004
= 169 1170
imp 7006 89
all 7007
imp 7008 89
+ 1175 17
= 127 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7009 7015
imp 7016 89
imp 7017 89
imp 7005 7018
imp 7019 89
imp 7020 89
imp 6987 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
spec 1306 17 1775
* 51 17
s 7028
= 232 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 51
= 112 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
* 271 127
s 7043
= 999 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 997
= 267 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 819 7057
imp 996 7058
all 7059
all 7060
imp 7061 6957
imp 7062 89
imp 7063 89
imp 7042 7064
imp 7065 89
spec 7024 5 1775
mp 7042 1775 1775
= 737 2356
imp 7069 89
all 7070
imp 7071 89
= 7 456
imp 7073 89
all 7074
imp 7075 89
* 1 456
+ 7077 5
= 584 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
s 371
* 7086 267
s 7087
= 1087 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 1085
= 584 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
imp 7085 7101
imp 7072 7102
* 271 584
s 7104
= 1237 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 1235
= 591 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
imp 600 7118
imp 4961 7119
all 7120
spec 7121 5 1775
spec 7103 1 7122
= 1705 1281
imp 7124 89
all 7125
imp 7126 89
= 737 762
imp 7128 89
all 7129
imp 7130 89
= 737 5
imp 7132 89
all 7133
imp 7134 89
imp 2922 7135
imp 7131 7136
= 634 17
imp 7138 89
all 7139
imp 7140 89
= 634 5
imp 7142 89
all 7143
imp 7144 89
imp 108 7145
imp 7141 7146
all 7147
spec 125 6 1775
spec 7148 584 7149
spec 7137 861 7150
mp 996 7151 1775
spec 102 584 1775
mp 7127 7152 7153
mp 3506 7123 7154
mp 819 7155 1775
intro 7156
intro 7157
gen 7158
gen 7159
mp 7061 1775 7160
mp 6956 7161 1775
intro 7162
mp 7063 7068 7163
intro 7164
mp 7066 7067 7165
intro 7166
mp 7026 7027 7167
intro 7168
mp 1308 1775 7169
* 3510 17
s 7171
= 924 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 922
= 112 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
= 634 7172
imp 7186 89
all 7187
imp 7188 89
+ 7177 127
= 112 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
* 4921 112
s 7198
= 4953 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 267
= 127 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 7 7199
imp 7213 89
all 7214
imp 7215 89
+ 7204 5
= 127 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 3882
imp 7212 7225
* 4968 127
s 7227
= 169 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 17
= 267 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
= 7 7228
imp 7242 89
all 7243
imp 7244 89
+ 7233 5
= 267 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
imp 7253 104
imp 7241 7254
all 7255
= 169 456
imp 7257 89
all 7258
imp 7259 89
+ 7077 17
= 584 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7260 7266
imp 7267 89
imp 7085 104
imp 7268 7269
all 7270
all 7271
= 591 534
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 532 7277
imp 7278 89
= 591 689
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 688 7284
imp 7285 89
imp 7286 104
imp 7279 7287
all 7288
all 7289
all 7290
spec 702 17 1775
spec 7291 5 7292
spec 7272 633 7293
spec 7256 112 7294
spec 7226 3571 7295
mp 7197 7296 1775
= 4953 635
imp 7298 89
all 7299
imp 7300 89
= 2283 861
imp 7302 89
all 7303
imp 7304 89
* 861 112
s 7306
= 7 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 5
= 127 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
= 832 7199
imp 7321 89
all 7322
imp 7323 89
+ 7204 830
= 127 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7320 7332
imp 7305 7333
imp 3506 7058
all 7335
spec 7336 127 1775
spec 7334 1 7337
spec 92 633 1775
mp 7301 7338 7339
mp 6956 7340 1775
mp 7185 7297 7341
mp 6935 7170 7342
intro 7343
mp 6938 6980 7344
intro 7345
mp 6979 1775 7346
intro 7347
gen 7348
mp 6958 6972 7349
intro 7350
dne 7351
intro 7352
mp 980 1775 1775
intro 7354
intro 7355
mp 982 1775 7356
intro 7357
dne 7358
mp 980 7353 7359
intro 7360
mp 868 1775 1775
intro 7362
intro 7363
mp 982 1775 7364
intro 7365
dne 7366
mp 868 7361 7367
intro 7368
mp 983 1775 1775
intro 7370
intro 7371
mp 985 1775 7372
intro 7373
dne 7374
mp 983 7369 7375
intro 7376
mp 247 1775 1775
intro 7378
intro 7379
mp 985 1775 7380
intro 7381
dne 7382
mp 247 7377 7383
intro 7384
mp 986 7385 1775
mp 6941 1775 7386
intro 7387
gen 7388
mp 988 1775 7389
intro 7390
dne 7391
mp 6934 1775 7392
intro 7393
gen 7394
mp 991 1775 7395
intro 7396
dne 7397
intro 7398
gen 7399
gen 7400
gen 7401
mp 1054 6933 7402
intro 7403
= 5 51
= 17 51
= 634 7029
imp 7407 89
all 7408
imp 7409 89
+ 7034 127
= 112 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
= 7 7029
imp 7419 89
all 7420
imp 7421 89
+ 7034 5
= 112 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7422 7428
imp 7429 89
= 112 1
imp 7430 7431
imp 7418 7432
* 51 112
s 7434
= 169 7435
imp 7436 89
all 7437
imp 7438 89
* 1 7435
+ 7440 17
= 127 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7439 7446
imp 7447 89
= 7 7435
imp 7449 89
all 7450
imp 7451 89
+ 7440 5
= 127 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 104
imp 7448 7461
all 7462
= 584 534
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 532 7468
imp 7469 89
= 584 689
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 688 7475
imp 7476 89
imp 7477 104
imp 7470 7478
all 7479
all 7480
all 7481
spec 702 5 1775
spec 7482 1 7483
spec 700 0 7484
spec 7463 17 7485
spec 7433 51 7486
mp 952 7487 1775
mp 247 7488 1775
intro 7489
mp 952 1775 1775
intro 7491
intro 7492
mp 954 1775 7493
intro 7494
dne 7495
mp 952 7490 7496
intro 7497
mp 940 1775 1775
intro 7499
intro 7500
mp 954 1775 7501
intro 7502
dne 7503
mp 940 7498 7504
intro 7505
mp 955 1775 1775
intro 7507
intro 7508
mp 957 1775 7509
intro 7510
dne 7511
mp 955 7506 7512
intro 7513
mp 957 1775 7380
intro 7515
dne 7516
mp 247 7514 7517
intro 7518
mp 958 7519 1775
mp 7406 1775 7520
intro 7521
gen 7522
mp 960 1775 7523
intro 7524
dne 7525
mp 7405 1775 7526
intro 7527
gen 7528
mp 963 1775 7529
intro 7530
dne 7531
intro 7532
gen 7533
gen 7534
mp 968 7404 7535
intro 7536
= 1268 112
imp 7538 89
all 7539
imp 7540 89
= 6273 17
spec 7539 59 1775
* 267 69
= 7544 1
* 5537 5
= 7546 1
= 7546 64
refl 6272
law 7549
subst 7548 4855 112 1775 7550
subst 7547 326 17 1775 7551
= 1 7546
* 5537 1
* 267 70
= 7554 7555
* 584 5
* 7557 1
* 584 59
= 7558 7559
all 7560
spec 86 127 1775
spec 7561 5 7562
spec 7556 1 7563
subst 7553 6272 6273 7564 7550
subst 7545 6272 17 7552 7565
mp 7542 7543 7566
intro 7567
mp 7541 1775 7568
intro 7569
gen 7570
mp 329 1775 7571
intro 7572
dne 7573
mp 5291 1775 7574
intro 7575
gen 7576
mp 329 1775 7577
intro 7578
dne 7579
intro 7580
intro 7581
gen 7582
gen 7583
gen 7584
mp 921 7537 7585
intro 7586
imp 992 89
all 7588
imp 7589 89
imp 906 7590
all 7591
imp 964 89
all 7593
imp 7594 89
ind 906
spec 7593 51 1775
spec 302 1 1775
mp 302 7597 7598
intro 7599
mp 7595 7596 7600
imp 3537 89
all 7602
imp 7603 89
spec 7602 1364 1775
* 112 584
s 7606
+ 7607 1
= 7608 3512
imp 7609 89
all 7610
imp 7611 89
+ 3517 7606
= 17 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
imp 7620 89
imp 3509 7621
imp 7622 89
imp 7623 89
imp 247 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 1042 7632
* 112 591
s 7634
+ 7635 1
= 7636 874
imp 7637 89
all 7638
imp 7639 89
+ 879 7634
= 17 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
imp 7648 89
imp 3559 7649
imp 7650 89
imp 7651 89
imp 247 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 1114 7660
all 7661
spec 902 17 1775
spec 7662 5 7663
spec 7633 1 7664
mp 860 7665 1775
mp 899 7605 7666
intro 7667
mp 7604 1775 7668
intro 7669
gen 7670
mp 905 1775 7671
intro 7672
dne 7673
intro 7674
gen 7675
mp 7592 7601 7676
gen 7677
mp 908 7587 7678
intro 7679
s 1784
+ 7681 1
= 7682 3512
imp 7683 89
all 7684
imp 7685 89
+ 3517 1784
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 3509 7695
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
s 1818
+ 7707 1
= 7708 4923
imp 7709 89
all 7710
imp 7711 89
+ 4928 1818
= 17 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7712 7718
imp 7719 89
imp 7720 89
imp 6698 7721
imp 7722 89
imp 7723 89
imp 247 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 7 453
imp 7733 89
all 7734
imp 7735 89
* 1 453
+ 7737 5
= 584 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
imp 7745 266
imp 4915 7746
all 7747
all 7748
imp 7749 89
imp 7720 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 600 266
imp 4961 7758
all 7759
all 7760
imp 7761 89
imp 6798 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
= 795 764
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 761 7775
imp 7776 89
imp 7777 266
imp 755 7778
all 7779
all 7780
imp 7781 89
imp 751 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
all 7790
all 7791
spec 787 5 1775
spec 7792 1 7793
spec 785 371 7794
spec 7770 5490 7795
s 1890
+ 7797 1
= 7798 4970
imp 7799 89
all 7800
imp 7801 89
+ 4975 1890
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 89
imp 6786 7811
imp 7812 89
imp 7813 89
imp 247 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 5020 1512
all 7823
all 7824
s 2078
+ 7826 1
= 7827 5026
imp 7828 89
all 7829
imp 7830 89
+ 5031 2078
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 89
imp 7825 7840
imp 7841 89
imp 7842 89
imp 247 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 112 240
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 238 7856
imp 7857 89
= 267 1242
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 1241 7863
imp 7864 89
imp 6965 7865
imp 4961 7866
all 7867
all 7868
= 112 7803
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7802 7874
imp 7875 89
imp 7876 89
imp 7869 7877
imp 7878 89
imp 7879 89
imp 7858 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
spec 7849 5 1775
spec 7883 1 1775
= 232 7435
imp 7888 89
all 7889
imp 7890 89
+ 7440 51
= 127 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
= 304 861
imp 7900 89
all 7901
imp 7902 89
= 304 1281
imp 7904 89
all 7905
imp 7906 89
* 51 127
s 7908
= 7 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 5
= 267 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
imp 7922 7430
imp 7907 7923
spec 7748 0 1775
spec 7924 51 7925
spec 308 267 1775
mp 7903 7926 7927
mp 7899 7928 1775
mp 247 1775 7929
= 5 591
imp 7931 89
* 271 267
s 7933
= 1087 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 1085
= 584 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
+ 271 1
= 7948 2356
imp 7949 89
all 7950
imp 7951 89
+ 7086 1
= 7953 3297
imp 7954 89
all 7955
imp 7956 89
* 7086 584
s 7958
= 7 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 5
= 591 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
* 7086 127
s 7973
= 7 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 5
= 267 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
imp 7972 7987
imp 7957 7988
imp 771 7745
imp 5020 7990
all 7991
spec 7992 6 1775
spec 7989 2565 7993
= 7953 6
imp 7995 89
all 7996
imp 7997 89
imp 7135 7998
spec 175 6 1775
spec 7999 591 8000
mp 1165 8001 1775
mp 7952 7994 8002
= 737 795
imp 8004 89
all 8005
imp 8006 89
* 371 584
s 8008
= 7 8009
imp 8010 89
all 8011
imp 8012 89
* 1 8009
+ 8014 5
= 591 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
= 1237 7959
imp 8023 89
all 8024
imp 8025 89
+ 7964 1235
= 591 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8026 8032
imp 8033 89
imp 8022 8034
imp 8007 8035
* 271 591
s 8037
= 1499 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 1497
= 762 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 771 8051
imp 2352 8052
all 8053
spec 8054 5 1775
spec 8036 1 8055
mp 1165 8056 1775
all 7992
imp 5079 805
all 8059
all 8060
= 737 3297
imp 8062 89
all 8063
imp 8064 89
imp 696 8022
imp 8065 8066
imp 8061 8067
s 1713
= 169 8069
imp 8070 89
all 8071
imp 8072 89
* 168 795
s 8074
= 7 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 5
= 1234 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
imp 8088 771
imp 8073 8089
all 8090
all 8091
imp 7745 771
imp 5020 8093
imp 8092 8094
all 8095
* 168 1234
s 8097
= 7 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 5
= 1496 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 804
imp 583 8112
all 8113
all 8114
imp 600 804
imp 812 8116
imp 8115 8117
all 8118
all 8119
* 168 1496
s 8121
= 7 8122
imp 8123 89
all 8124
imp 8125 89
* 1 8122
+ 8127 5
= 1713 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
= 1234 593
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 590 8140
imp 8141 89
imp 8135 8142
imp 583 8143
all 8144
all 8145
= 762 715
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 713 8151
imp 8152 89
imp 8153 8088
imp 812 8154
imp 8146 8155
all 8156
all 8157
all 8158
* 168 1713
s 8160
= 7 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 5
= 1787 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
imp 8174 600
imp 583 8175
all 8176
all 8177
imp 819 8111
imp 812 8179
imp 8178 8180
all 8181
all 8182
all 8183
all 8184
= 1859 797
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 794 8190
imp 8191 89
imp 8192 600
imp 583 8193
all 8194
all 8195
= 1713 593
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 590 8201
imp 8202 89
imp 819 8203
imp 812 8204
imp 8196 8205
all 8206
all 8207
all 8208
all 8209
all 8210
spec 828 267 1775
spec 8211 127 8212
spec 8185 112 8213
spec 8159 17 8214
spec 8120 1281 8215
spec 8096 5 8216
spec 8068 1 8217
mp 8058 8218 1775
mp 4915 8219 1775
mp 266 8220 1775
mp 7745 8057 8221
mp 7947 8003 8222
intro 8223
= 25 762
imp 8225 89
all 8226
imp 8227 89
imp 6676 89
imp 8229 7135
imp 121 8230
spec 210 5 1775
spec 8231 591 8232
= 737 6
imp 8234 89
all 8235
imp 8236 89
imp 8237 121
spec 340 5 1775
spec 8238 591 8239
mp 4915 8240 1775
mp 8228 8233 8241
mp 7932 8242 1775
mp 1165 8224 8243
mp 1099 1775 8244
intro 8245
* 17 1234
s 8247
+ 8248 1
s 6
* 8250 127
s 8251
= 8249 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 8247
= 267 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
subst 1607 5 591 1775 3592
* 5083 127
s 8267
= 1237 8268
imp 8269 89
all 8270
imp 8271 89
* 1 8268
+ 8273 1235
= 267 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8272 8279
imp 8280 89
* 2356 112
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 127 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 5070 8283
imp 8297 89
all 8298
imp 8299 89
+ 8288 591
= 127 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
+ 2356 1
* 3297 127
s 8310
= 8309 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 762
= 267 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
= 7 8311
imp 8325 89
all 8326
imp 8327 89
+ 8316 5
= 267 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
= 591 1
imp 8336 8337
imp 8324 8338
* 3951 267
s 8340
= 169 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 17
= 584 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
= 7 8341
imp 8355 89
all 8356
imp 8357 89
+ 8346 5
= 584 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 104
imp 8354 8367
all 8368
= 169 8009
imp 8370 89
all 8371
imp 8372 89
+ 8014 17
= 591 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8022 104
imp 8381 8382
all 8383
all 8384
= 762 534
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 532 8390
imp 8391 89
= 762 689
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 688 8397
imp 8398 89
imp 8399 104
imp 8392 8400
all 8401
all 8402
all 8403
spec 702 112 1775
spec 8404 17 8405
spec 8385 591 8406
spec 8369 584 8407
spec 8339 1 8408
* 2356 267
s 8410
= 5070 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 591
= 584 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
= 8309 2356
imp 8425 89
all 8426
imp 8427 89
+ 3297 1
= 8429 3297
imp 8430 89
all 8431
imp 8432 89
* 3297 584
s 8434
= 7 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 5
= 591 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 8336
imp 8433 8449
spec 7992 591 1775
spec 8450 584 8451
spec 92 1281 1775
mp 8428 8452 8453
mp 8424 8454 1775
mp 8308 8409 8455
= 169 497
imp 8457 89
all 8458
imp 8459 89
* 1 497
+ 8461 17
= 267 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
subst 8469 5 591 1775 1775
mp 8296 8456 8470
subst 8281 584 1 8471 1775
subst 8265 591 5 8266 8472
mp 1099 1775 8473
intro 8474
mp 7932 8246 8475
intro 8476
dne 8477
intro 8478
intro 8479
gen 8480
gen 8481
mp 6698 1775 8482
mp 7720 8483 1775
intro 8484
mp 7723 7930 8485
intro 8486
mp 7726 7887 8487
intro 8488
mp 7885 7886 8489
intro 8490
intro 8491
mp 7749 1775 1775
intro 8493
intro 8494
mp 7751 1775 8495
intro 8496
dne 8497
mp 7749 8492 8498
intro 8499
mp 7720 1775 1775
intro 8501
intro 8502
mp 7751 1775 8503
intro 8504
dne 8505
mp 7720 8500 8506
intro 8507
mp 7752 8508 1775
mp 7851 1775 8509
intro 8510
gen 8511
mp 7754 1775 8512
intro 8513
dne 8514
mp 7822 1775 8515
intro 8516
gen 8517
mp 7757 7796 8518
intro 8519
dne 8520
intro 8521
mp 751 1775 1775
intro 8523
intro 8524
mp 850 1775 8525
intro 8526
dne 8527
mp 751 8522 8528
intro 8529
mp 848 1775 1775
intro 8531
intro 8532
mp 850 1775 8533
intro 8534
dne 8535
mp 848 8530 8536
intro 8537
mp 851 1775 1775
intro 8539
intro 8540
mp 853 1775 8541
intro 8542
dne 8543
mp 851 8538 8544
intro 8545
mp 853 1775 7380
intro 8547
dne 8548
mp 247 8546 8549
intro 8550
mp 854 8551 1775
mp 7732 1775 8552
intro 8553
gen 8554
mp 856 1775 8555
intro 8556
dne 8557
mp 7706 1775 8558
intro 8559
gen 8560
mp 859 1775 8561
intro 8562
dne 8563
intro 8564
gen 8565
gen 8566
gen 8567
mp 903 7680 8568
intro 8569
* 371 591
s 8571
= 7 8572
imp 8573 89
all 8574
imp 8575 89
* 1 8572
+ 8577 5
= 762 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8576 8583
imp 8584 89
imp 8585 89
all 8586
imp 804 89
all 8588
imp 8589 89
= 1234 259
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 257 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
all 8600
spec 408 584 1775
spec 8601 267 8602
spec 8590 5 8603
= 169 8572
imp 8605 89
all 8606
imp 8607 89
+ 8577 17
= 762 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
* 633 762
s 8617
= 7 8618
imp 8619 89
all 8620
imp 8621 89
* 1 8618
+ 8623 5
= 795 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8622 8629
imp 8630 89
* 633 584
s 8632
= 169 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 17
= 591 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
= 7 8633
imp 8647 89
all 8648
imp 8649 89
+ 8638 5
= 591 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8658 104
imp 8646 8659
* 635 591
s 8661
= 169 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 17
= 762 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
= 7 8662
imp 8676 89
all 8677
imp 8678 89
+ 8667 5
= 762 8680
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8679 8685
imp 8686 89
imp 8687 104
imp 8675 8688
all 8689
* 371 762
s 8691
= 169 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 17
= 795 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
= 7 8692
imp 8706 89
all 8707
imp 8708 89
+ 8697 5
= 795 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 104
imp 8705 8718
all 8719
all 8720
= 1234 534
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 532 8726
imp 8727 89
= 1234 689
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 688 8733
imp 8734 89
imp 8735 104
imp 8728 8736
all 8737
all 8738
all 8739
spec 702 267 1775
spec 8740 127 8741
spec 8721 17 8742
spec 8690 1 8743
spec 8660 5 8744
= 737 127
imp 8746 89
all 8747
imp 8748 89
= 634 267
imp 8750 89
all 8751
imp 8752 89
imp 8631 8658
imp 8753 8754
imp 755 8089
all 8756
spec 8757 17 1775
spec 8755 1 8758
mp 8749 8759 1775
mp 8585 8760 1775
mp 7085 8745 8761
mp 7268 8762 1775
subst 8631 1 5 8763 1775
mp 8616 1775 8764
intro 8765
gen 8766
mp 8587 8604 8767
intro 8768
dne 8769
intro 8770
intro 8771
intro 8772
gen 8773
gen 8774
gen 8775
gen 8776
gen 8777
gen 8778
gen 8779
mp 829 8570 8780
intro 8781
imp 436 356
imp 317 8783
all 8784
+ 267 17
+ 8786 1
= 8787 5
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
imp 8794 89
imp 317 8795
imp 8796 89
imp 8797 89
all 8798
+ 584 112
+ 8800 1
= 8801 5
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 359 8806
imp 8807 89
imp 8808 89
imp 317 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
spec 369 113 1775
spec 8814 5 8815
imp 804 266
imp 996 8817
all 8818
all 8819
imp 8820 89
imp 1066 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 771 722
imp 755 8830
all 8831
all 8832
imp 8833 89
all 8834
imp 3881 356
imp 317 8836
all 8837
= 1488 5
imp 8839 89
all 8840
imp 8841 89
imp 804 722
imp 996 8843
all 8844
all 8845
imp 8846 89
all 8847
imp 8848 89
imp 8842 8849
imp 8838 8850
imp 317 8851
imp 8088 722
imp 583 8853
all 8854
all 8855
imp 8856 89
all 8857
imp 8858 89
imp 4020 8859
imp 359 8860
imp 317 8861
all 8862
= 1496 593
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 590 8868
imp 8869 89
imp 8870 722
imp 583 8871
all 8872
all 8873
imp 8874 89
all 8875
imp 8876 89
imp 2922 8877
imp 359 8878
imp 317 8879
all 8880
all 8881
spec 735 127 1775
spec 8882 112 8883
spec 8863 17 8884
spec 8852 1 8885
mp 317 8886 1775
mp 8785 8887 1775
= 1329 8786
imp 8889 89
all 8890
imp 8891 89
= 1488 8800
imp 8893 89
all 8894
imp 8895 89
imp 8805 8842
imp 8896 8897
imp 108 4020
imp 3984 8899
all 8900
spec 125 127 1775
spec 8901 2562 8902
spec 8898 1 8903
= 2562 2562
spec 8890 5 1775
refl 2562
law 8907
mp 8905 8906 8908
intro 8909
mp 8892 8904 8910
mp 8791 8911 1775
mp 3877 8888 8912
= 4953 1170
imp 8914 89
all 8915
imp 8916 89
+ 1175 267
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
imp 8088 266
imp 1165 8926
all 8927
all 8928
imp 8929 89
imp 8925 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
* 635 112
s 8939
= 634 8940
imp 8941 89
all 8942
imp 8943 89
* 1 8940
+ 8945 127
= 5 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
= 127 7738
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 7736 8958
imp 8959 89
= 112 7738
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 7736 8965
imp 8966 89
imp 8960 8967
imp 996 8968
all 8969
all 8970
imp 8971 89
imp 8953 8972
imp 8973 89
imp 8974 89
all 8975
imp 3881 488
imp 317 8977
all 8978
= 8 584
imp 8980 89
all 8981
imp 8982 89
imp 8983 569
imp 317 8984
all 8985
* 861 127
s 8987
= 169 8988
imp 8989 89
all 8990
imp 8991 89
* 1 8988
+ 8993 17
= 5 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8992 8999
imp 9000 89
= 267 593
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 590 9006
imp 9007 89
imp 9008 607
imp 1165 9009
all 9010
all 9011
imp 9012 89
imp 9001 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 352 9018
imp 8986 9019
imp 565 9020
imp 352 440
imp 317 9022
all 9023
= 5 7261
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 7260 9029
imp 9030 89
= 584 764
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 761 9036
imp 9037 89
= 112 764
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 761 9043
imp 9044 89
imp 9038 9045
imp 583 9046
all 9047
all 9048
imp 9049 89
imp 9031 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 436 9055
imp 9024 9056
imp 432 9057
all 9058
spec 623 1 1775
spec 622 5 9060
spec 9059 112 9061
spec 9021 17 9062
mp 313 9063 1775
mp 8979 9064 1775
= 8801 17
imp 9066 89
all 9067
imp 9068 89
= 113 8800
imp 9070 89
all 9071
imp 9072 89
+ 591 127
= 128 9074
imp 9075 89
all 9076
imp 9077 89
+ 9074 1
= 9079 5
imp 9080 89
all 9081
imp 9082 89
imp 9083 707
imp 9078 9084
imp 108 3877
imp 4152 9086
all 9087
spec 125 17 1775
spec 9088 8786 9089
spec 9085 5 9090
= 1923 8786
spec 9071 267 1775
spec 6354 267 6355
mp 9092 9093 9094
intro 9095
mp 9073 9091 9096
mp 9069 9097 1775
mp 117 9065 9098
imp 8111 266
imp 1277 9100
all 9101
all 9102
imp 9103 89
imp 2295 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
spec 9110 1 1775
imp 804 8967
imp 996 9114
all 9115
all 9116
imp 9117 89
imp 8953 9118
imp 9119 89
spec 8933 17 1775
mp 8953 1775 1775
= 267 8015
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 8013 9127
imp 9128 89
= 127 8015
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 8013 9134
imp 9135 89
imp 9129 9136
imp 7131 9137
= 267 764
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 761 9143
imp 9144 89
imp 9038 9145
imp 1277 9146
all 9147
spec 9148 5 1775
spec 9138 1 9149
mp 996 9150 1775
* 371 795
s 9152
= 7 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 5
= 1234 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 9129
imp 7131 9167
imp 8111 9038
imp 1277 9169
all 9170
spec 9171 5 1775
spec 9168 1 9172
mp 996 9173 1775
mp 804 9174 1775
mp 8960 9151 9175
intro 9176
intro 9177
gen 9178
gen 9179
mp 9117 9122 9180
intro 9181
mp 9120 9121 9182
intro 9183
mp 8935 9113 9184
intro 9185
intro 9186
mp 8971 1775 1775
intro 9188
intro 9189
mp 8973 1775 9190
intro 9191
dne 9192
mp 8971 9187 9193
intro 9194
intro 9122
intro 9196
mp 8973 1775 9197
intro 9198
dne 9199
mp 8953 9195 9200
intro 9201
mp 8974 9202 1775
mp 9112 1775 9203
intro 9204
gen 9205
mp 8976 9099 9206
intro 9207
dne 9208
mp 8938 1775 9209
intro 9210
gen 9211
mp 8835 8913 9212
intro 9213
dne 9214
intro 9215
mp 8791 1775 1775
intro 9217
intro 9218
mp 8793 1775 9219
intro 9220
dne 9221
mp 8791 9216 9222
intro 9223
mp 8785 1775 1775
intro 9225
intro 9226
mp 8793 1775 9227
intro 9228
dne 9229
mp 8785 9224 9230
intro 9231
mp 8794 1775 1775
intro 9233
intro 9234
mp 8796 1775 9235
intro 9236
dne 9237
mp 8794 9232 9238
intro 9239
mp 317 1775 1775
intro 9241
intro 9242
mp 8796 1775 9243
intro 9244
dne 9245
mp 317 9240 9246
intro 9247
mp 8797 9248 1775
mp 8829 1775 9249
intro 9250
gen 9251
mp 8799 8816 9252
intro 9253
dne 9254
gen 9255
gen 9256
gen 9257
gen 9258
mp 788 8782 9259
intro 9260
= 169 127
imp 9262 89
all 9263
imp 9264 89
imp 771 8967
imp 9265 9266
all 9267
all 9268
imp 9269 89
all 9270
imp 9271 89
imp 352 9272
all 9273
= 25 17
imp 9275 89
all 9276
imp 9277 89
spec 9273 5 1775
spec 92 5 1775
mp 9278 9279 9280
intro 9281
= 169 633
imp 9283 89
all 9284
imp 9285 89
imp 9286 9266
all 9287
all 9288
imp 9289 89
all 9290
imp 9291 89
imp 495 9292
imp 9273 9293
all 9294
= 2 17
imp 9296 89
all 9297
imp 9298 89
imp 251 723
all 9300
all 9301
imp 9302 89
all 9303
imp 9304 89
imp 9299 9305
ind 9273
= 0 259
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 257 9312
imp 9313 89
imp 7745 9314
imp 251 9315
all 9316
all 9317
spec 9303 0 1775
= 169 17
imp 9320 89
all 9321
imp 9322 89
spec 181 5 1775
= 737 0
imp 9325 89
all 9326
imp 9327 89
imp 97 7135
imp 9328 9329
spec 7148 0 7149
spec 9330 5 9331
mp 251 9332 1775
spec 97 5 1775
mp 9299 9333 9334
mp 9323 9324 9335
intro 9336
dne 9337
intro 9338
intro 9339
gen 9340
gen 9341
mp 9318 9319 9342
intro 9343
intro 9344
mp 9306 9307 9345
mp 352 1775 1775
= 169 635
imp 9348 89
all 9349
imp 9350 89
imp 804 607
imp 9351 9352
all 9353
all 9354
imp 9355 89
all 9356
imp 9357 89
imp 8022 89
all 9359
imp 771 89
all 9361
imp 9362 89
= 795 259
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 257 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
all 9373
spec 408 267 1775
spec 9374 127 9375
spec 9363 5 9376
imp 8088 9045
imp 865 9378
all 9379
all 9380
imp 9381 89
all 9382
imp 9383 89
* 633 267
s 9385
= 169 9386
imp 9387 89
all 9388
imp 9389 89
* 1 9386
+ 9391 17
= 5 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
imp 9145 9045
imp 755 9400
all 9401
all 9402
imp 9403 89
imp 9399 9404
imp 9405 89
imp 9406 89
all 9407
= 304 267
imp 9409 89
all 9410
imp 9411 89
imp 3881 3890
imp 317 9413
all 9414
* 635 584
s 9416
= 169 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 17
= 5 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
= 584 797
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 794 9435
imp 9436 89
= 112 797
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 794 9442
imp 9443 89
imp 9437 9444
imp 996 9445
all 9446
all 9447
imp 9448 89
imp 9430 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 3881 9454
imp 9415 9455
imp 9412 9456
imp 352 3904
imp 317 9458
all 9459
= 5 8609
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 8608 9465
imp 9466 89
= 591 8081
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 8079 9472
imp 9473 89
= 112 8081
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 8079 9479
imp 9480 89
imp 9474 9481
imp 583 9482
all 9483
all 9484
imp 9485 89
imp 9467 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 8983 9491
imp 9460 9492
imp 2959 9493
all 9494
= 762 593
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 590 9500
imp 9501 89
imp 9502 607
imp 583 9503
all 9504
all 9505
imp 9506 89
imp 579 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 352 9512
imp 572 9513
imp 565 9514
all 9515
all 9516
spec 623 5 1775
spec 9517 112 9518
spec 9495 17 9519
spec 9457 1 9520
mp 432 9521 1775
= 8 591
imp 9523 89
all 9524
imp 9525 89
imp 9526 3890
imp 317 9527
spec 9528 1 1775
mp 317 9529 1775
= 128 584
imp 9531 89
all 9532
imp 9533 89
= 25 267
imp 9535 89
all 9536
imp 9537 89
imp 3877 108
imp 9538 9539
spec 125 1 1775
spec 124 112 9541
spec 9540 267 9542
mp 436 9543 1775
mp 9534 9544 1775
mp 8983 9530 9545
intro 9546
intro 9547
gen 9548
mp 443 9522 9549
= 1705 127
imp 9551 89
all 9552
imp 9553 89
imp 2922 108
imp 8228 9555
spec 124 584 9541
spec 9556 112 9557
* 633 591
s 9559
= 7 9560
imp 9561 89
all 9562
imp 9563 89
* 1 9560
+ 9565 5
= 762 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9564 9571
imp 9572 89
= 8 762
imp 9574 89
all 9575
imp 9576 89
imp 9573 9577
= 8 795
imp 9579 89
all 9580
imp 9581 89
imp 804 9582
all 9583
= 8 1234
imp 9585 89
all 9586
imp 9587 89
imp 8597 9588
all 9589
all 9590
spec 628 584 1775
spec 9591 267 9592
spec 9584 17 9593
spec 9578 1 9594
mp 8022 9595 1775
mp 9526 9558 9596
mp 9554 9597 1775
mp 436 9550 9598
imp 8111 9444
imp 3506 9600
all 9601
all 9602
imp 9603 89
all 9604
imp 9605 89
spec 9604 1 1775
= 5 267
imp 9608 89
= 737 591
imp 9610 89
all 9611
imp 9612 89
= 584 8710
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 8709 9618
imp 9619 89
= 127 8710
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 8709 9625
imp 9626 89
imp 9620 9627
imp 9613 9628
= 267 8081
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 8079 9634
imp 9635 89
imp 9474 9636
imp 1165 9637
all 9638
spec 9639 5 1775
spec 9629 1 9640
mp 755 9641 1775
* 371 1234
s 9643
= 7 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 5
= 1496 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
imp 9657 9620
imp 9613 9658
imp 8135 9474
imp 1165 9660
all 9661
spec 9662 5 1775
spec 9659 1 9663
mp 755 9664 1775
mp 8088 9665 1775
mp 9145 9642 9666
intro 9667
= 25 584
imp 9669 89
all 9670
imp 9671 89
spec 8231 267 8232
spec 8238 267 8239
mp 865 9674 1775
mp 9672 9673 9675
mp 9609 9676 1775
mp 755 9668 9677
mp 9045 1775 9678
intro 9679
* 6 762
s 9681
= 169 9682
imp 9683 89
all 9684
imp 9685 89
* 1 9682
+ 9687 17
= 127 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9686 9693
imp 9694 89
subst 1607 5 267 1775 3592
* 861 795
s 9697
= 7 9698
imp 9699 89
all 9700
imp 9701 89
* 1 9698
+ 9703 5
= 1234 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9702 9709
imp 9710 89
* 1281 762
s 9712
= 7 9713
imp 9714 89
all 9715
imp 9716 89
* 1 9713
+ 9718 5
= 127 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 9717 9724
imp 9725 89
= 634 9698
imp 9727 89
all 9728
imp 9729 89
+ 9703 127
= 1234 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
* 1281 1234
s 9739
= 4953 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 267
= 1496 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
= 7 9740
imp 9754 89
all 9755
imp 9756 89
+ 9745 5
= 1496 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9757 9763
imp 9764 89
imp 9765 3882
imp 9753 9766
* 2356 1496
s 9768
= 169 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 17
= 1713 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
= 7 9769
imp 9783 89
all 9784
imp 9785 89
+ 9774 5
= 1713 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 104
imp 9782 9795
all 9796
* 371 1713
s 9798
= 169 9799
imp 9800 89
all 9801
imp 9802 89
* 1 9799
+ 9804 17
= 1787 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9803 9810
imp 9811 89
= 7 9799
imp 9813 89
all 9814
imp 9815 89
+ 9804 5
= 1787 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9816 9822
imp 9823 89
imp 9824 104
imp 9812 9825
all 9826
all 9827
= 1859 534
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 532 9833
imp 9834 89
= 1859 689
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 688 9840
imp 9841 89
imp 9842 104
imp 9835 9843
all 9844
all 9845
all 9846
spec 702 795 1775
spec 9847 762 9848
spec 9828 267 9849
spec 9797 112 9850
spec 9767 1 9851
mp 9738 9852 1775
mp 9711 9853 1775
subst 9726 112 1 9854 1775
intro 9855
* 6 1234
s 9857
= 169 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 17
= 1496 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
= 1 584
refl 267
law 9873
subst 9872 267 5 9696 9874
subst 9871 5 267 9875 1775
mp 9711 9856 9876
subst 9695 267 5 9696 9877
mp 9045 1775 9878
intro 9879
mp 9609 9680 9880
intro 9881
dne 9882
intro 9883
intro 9884
gen 9885
gen 9886
mp 9381 9607 9887
intro 9888
intro 9889
mp 9403 1775 1775
intro 9891
intro 9892
mp 9405 1775 9893
intro 9894
dne 9895
mp 9403 9890 9896
intro 9897
mp 9399 1775 1775
intro 9899
intro 9900
mp 9405 1775 9901
intro 9902
dne 9903
mp 9399 9898 9904
intro 9905
mp 9406 9906 1775
mp 9606 1775 9907
intro 9908
gen 9909
mp 9408 9599 9910
intro 9911
dne 9912
mp 9384 1775 9913
intro 9914
gen 9915
mp 9360 9377 9916
intro 9917
dne 9918
mp 9358 1775 9919
intro 9920
gen 9921
mp 9271 9347 9922
intro 9923
dne 9924
intro 9925
= 25 168
imp 9927 89
all 9928
imp 9929 89
imp 186 108
imp 9930 9931
spec 124 193 9541
spec 9932 17 9933
spec 102 1 1775
mp 102 9934 9935
mp 495 9936 1775
mp 352 9926 9937
intro 9938
intro 9939
gen 9940
mp 9295 9346 9941
mp 9274 9282 9942
intro 9943
intro 9944
intro 9945
gen 9946
gen 9947
gen 9948
gen 9949
mp 736 9261 9950
intro 9951
+ 542 5
= 9953 267
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 688 9958
imp 9959 89
+ 542 17
= 9961 267
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 532 9966
imp 9967 89
= 737 9386
imp 9969 89
all 9970
imp 9971 89
* 9386 1
+ 9973 112
= 9974 584
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
= 7 9386
imp 9982 89
all 9983
imp 9984 89
+ 9973 5
= 9986 584
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9985 9991
imp 9992 89
imp 9993 6676
imp 9981 9994
* 9417 1
+ 9996 17
= 9997 591
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9421 10002
imp 10003 89
= 7 9417
imp 10005 89
all 10006
imp 10007 89
+ 9996 5
= 10009 591
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 104
imp 10004 10017
all 10018
= 659 762
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 658 10024
imp 10025 89
= 377 762
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 375 10031
imp 10032 89
imp 10033 104
imp 10026 10034
all 10035
all 10036
spec 678 127 1775
spec 10037 252 10038
spec 10019 5 10039
spec 9995 1 10040
+ 9391 5
= 584 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 9985 10047
imp 10048 89
imp 10049 9993
* 586 1
+ 10051 5
= 10052 591
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 590 10057
imp 10058 89
imp 600 10059
all 10060
= 762 259
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 257 10066
imp 10067 89
= 391 762
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 257 10073
imp 10074 89
imp 10068 10075
all 10076
all 10077
spec 683 127 1775
spec 10078 112 10079
spec 10061 17 10080
spec 10050 5 10081
mp 541 10082 1775
mp 9968 10041 10083
spec 10050 1 10081
mp 696 10085 1775
mp 9960 10084 10086
intro 10087
intro 10088
gen 10089
gen 10090
gen 10091
gen 10092
gen 10093
mp 703 9952 10094
intro 10095
mp 257 1775 1775
intro 10097
intro 10098
mp 265 1775 10099
intro 10100
dne 10101
mp 257 1775 10102
mp 263 1775 1775
intro 10104
intro 10105
mp 265 1775 10106
intro 10107
dne 10108
spec 9963 1 1775
* 500 5
+ 10111 17
= 10112 1
= 1 267
refl 127
law 10115
subst 10114 127 259 1775 10116
= 10112 42
= 542 533
spec 66 253 1775
spec 10119 1 10120
refl 391
law 10122
subst 10118 390 258 10121 10123
subst 10113 259 127 10117 10124
mp 392 10110 10125
intro 10126
mp 9965 1775 10127
intro 10128
gen 10129
mp 262 10109 10130
intro 10131
dne 10132
mp 395 10103 10133
intro 10134
intro 10135
gen 10136
gen 10137
gen 10138
gen 10139
mp 684 10096 10140
intro 10141
imp 645 89
all 10143
+ 640 17
= 641 10145
+ 1 127
= 10147 6353
= 127 112
imp 10148 10149
= 6332 13
= 267 5
imp 10151 10152
all 10153
spec 46 112 1775
spec 10154 17 10155
spec 10150 640 10156
+ 6942 127
= 10158 1
= 584 1
* 635 1
+ 10161 112
+ 6942 112
= 10162 10163
imp 352 6676
imp 121 10165
spec 214 5 1775
spec 10166 1 10167
= 737 635
imp 10169 89
all 10170
imp 10171 89
= 634 861
imp 10173 89
all 10174
imp 10175 89
+ 1016 112
= 10177 584
+ 10161 127
= 10179 584
imp 10180 204
imp 10178 10181
imp 10176 10182
= 4953 1281
imp 10184 89
all 10185
imp 10186 89
+ 1169 127
= 10188 591
* 861 1
+ 10190 267
= 10191 591
imp 10192 204
imp 10189 10193
imp 10187 10194
all 10195
= 2283 2356
imp 10197 89
all 10198
imp 10199 89
+ 1282 267
= 10201 762
* 1281 1
+ 10203 17
= 10204 762
imp 10205 204
imp 10202 10206
imp 10200 10207
all 10208
all 10209
= 634 3297
imp 10211 89
all 10212
imp 10213 89
+ 2357 112
= 10215 795
* 2356 1
+ 10217 17
= 10218 795
imp 10219 204
imp 10216 10220
imp 10214 10221
all 10222
all 10223
all 10224
= 641 1234
= 644 1234
imp 10227 204
imp 10226 10228
imp 639 10229
all 10230
all 10231
all 10232
all 10233
spec 653 267 1775
spec 10234 127 10235
spec 10225 17 10236
spec 10210 112 10237
spec 10196 1 10238
spec 10183 5 10239
mp 10172 10240 1775
mp 645 10241 1775
mp 642 10242 1775
mp 108 10168 10243
= 4953 861
imp 10245 89
all 10246
imp 10247 89
= 10158 584
= 10162 584
imp 10250 352
imp 10249 10251
imp 10248 10252
= 2283 1281
imp 10254 89
all 10255
imp 10256 89
+ 1169 267
= 10258 591
+ 10190 127
= 10260 591
imp 10261 204
imp 10259 10262
imp 10257 10263
all 10264
= 5070 2356
imp 10266 89
all 10267
imp 10268 89
+ 1282 584
= 10270 762
imp 10271 10206
imp 10269 10272
all 10273
all 10274
spec 10225 112 10236
spec 10275 17 10276
spec 10265 5 10277
spec 10253 1 10278
mp 639 10279 1775
mp 642 10280 1775
mp 645 10281 1775
mp 204 10244 10282
subst 1607 5 1 10283 3592
subst 3476 1 5 10284 3496
refl 10145
law 10286
subst 10164 5 1 10285 10287
= 1 10177
refl 644
law 10290
subst 10289 644 267 1775 10291
subst 10160 644 10145 10288 10292
subst 10159 267 10145 10293 1775
mp 10146 10157 10294
mp 6820 1775 10295
intro 10296
gen 10297
mp 10144 1775 10298
intro 10299
dne 10300
mp 37 1775 10301
intro 10302
gen 10303
mp 662 1775 10304
intro 10305
dne 10306
intro 10307
mp 670 1775 1775
intro 10309
intro 10310
mp 672 1775 10311
intro 10312
dne 10313
mp 670 10308 10314
intro 10315
mp 375 1775 1775
intro 10317
intro 10318
mp 672 1775 10319
intro 10320
dne 10321
mp 375 10316 10322
intro 10323
mp 673 10324 1775
intro 10325
mp 663 1775 1775
intro 10327
intro 10328
mp 665 1775 10329
intro 10330
dne 10331
mp 663 10326 10332
intro 10333
mp 658 1775 1775
intro 10335
intro 10336
mp 665 1775 10337
intro 10338
dne 10339
mp 658 10334 10340
intro 10341
mp 666 10342 1775
intro 10343
intro 10344
gen 10345
gen 10346
gen 10347
gen 10348
mp 679 10142 10349
intro 10350
s 10158
+ 10352 1
= 10353 10158
imp 10354 89
all 10355
imp 10356 89
spec 181 641 1775
+ 10177 1
= 10359 10158
imp 10360 89
all 10361
imp 10362 89
= 10353 10177
imp 10364 89
all 10365
imp 10366 89
+ 7306 267
s 10368
+ 10369 1
* 861 17
+ 10371 127
= 10370 10372
imp 10373 89
all 10374
imp 10375 89
+ 10372 1
= 10377 5
imp 10378 89
all 10379
imp 10380 89
= 10370 5
imp 10382 89
all 10383
imp 10384 89
imp 10381 10385
imp 10376 10386
* 1281 127
+ 10388 584
s 10389
+ 10390 1
= 10391 17
imp 10392 89
all 10393
imp 10394 89
= 10391 5
imp 10396 89
all 10397
imp 10398 89
imp 108 10399
imp 10395 10400
all 10401
s 641
spec 125 10403 1775
spec 10402 644 10404
spec 10387 641 10405
+ 6942 635
+ 10407 1
= 10408 10177
imp 10409 89
all 10410
imp 10411 89
= 10353 10407
imp 10413 89
all 10414
imp 10415 89
+ 7306 861
= 10370 10417
imp 10418 89
all 10419
imp 10420 89
+ 10417 1
= 10422 5
imp 10423 89
all 10424
imp 10425 89
imp 10426 10385
imp 10421 10427
+ 640 633
spec 10402 10429 10404
spec 10428 644 10430
+ 6942 633
+ 10432 1
= 10433 10407
imp 10434 89
all 10435
imp 10436 89
= 10353 10432
imp 10438 89
all 10439
imp 10440 89
+ 7306 635
= 10370 10442
imp 10443 89
all 10444
imp 10445 89
+ 10442 1
= 10447 5
imp 10448 89
all 10449
imp 10450 89
imp 10451 10385
imp 10446 10452
+ 640 371
spec 10402 10454 10404
spec 10453 10429 10455
= 10403 10454
= 10352 1
imp 10458 10385
spec 110 10403 1775
spec 10459 10454 10460
= 1 10432
addS 640 112
law 10463
refl 10454
law 10465
subst 10462 10454 10403 10464 10466
mp 10457 10461 10467
mp 10441 10456 10468
+ 6942 1
= 10470 6942
imp 10471 89
all 10472
imp 10473 89
+ 7306 1
= 10475 7306
imp 10476 89
all 10477
imp 10478 89
= 4953 5
imp 10480 89
all 10481
imp 10482 89
+ 7306 5
= 10447 10484
imp 10485 89
all 10486
imp 10487 89
imp 10483 10488
imp 10479 10489
+ 10388 1
= 10491 10388
imp 10492 89
all 10493
imp 10494 89
+ 10388 17
+ 10496 1
+ 10388 5
= 10497 10498
imp 10499 89
all 10500
imp 10501 89
imp 108 10502
imp 10495 10503
all 10504
+ 8410 1
= 10506 112
imp 10507 89
all 10508
imp 10509 89
+ 8410 17
+ 10511 1
= 10512 135
imp 10513 89
all 10514
imp 10515 89
imp 108 10516
imp 10510 10517
all 10518
all 10519
spec 144 640 1775
spec 10520 640 10521
spec 10505 371 10522
spec 10490 633 10523
spec 92 640 1775
mp 10474 10524 10525
mp 639 10526 1775
mp 10437 10469 10527
mp 10416 10431 10528
+ 1016 1
= 10530 10177
imp 10531 89
all 10532
imp 10533 89
= 10408 1016
imp 10535 89
all 10536
imp 10537 89
= 10422 10371
imp 10539 89
all 10540
imp 10541 89
+ 10371 1
= 10543 5
imp 10544 89
all 10545
imp 10546 89
imp 10547 10426
imp 10542 10548
+ 10388 1281
+ 10550 1
= 10551 17
imp 10552 89
all 10553
imp 10554 89
= 10551 5
imp 10556 89
all 10557
imp 10558 89
imp 108 10559
imp 10555 10560
all 10561
spec 125 10429 1775
spec 10562 643 10563
spec 10549 644 10564
* 635 168
+ 10566 1
= 10567 1016
imp 10568 89
all 10569
imp 10570 89
= 10408 10566
imp 10572 89
all 10573
imp 10574 89
* 861 371
= 10422 10576
imp 10577 89
all 10578
imp 10579 89
+ 10576 1
= 10581 5
imp 10582 89
all 10583
imp 10584 89
imp 10585 10426
imp 10580 10586
* 633 6
spec 10562 10588 10563
spec 10587 643 10589
= 10429 10588
= 10407 1
imp 10592 10426
spec 110 10429 1775
spec 10593 10588 10594
= 1 10566
mulS 633 5
law 10597
refl 10588
law 10599
subst 10596 10588 10429 10598 10600
mp 10591 10595 10601
mp 10575 10590 10602
= 10581 1169
imp 10604 89
all 10605
imp 10606 89
imp 7135 10607
imp 7305 10608
= 5070 1281
imp 10610 89
all 10611
imp 10612 89
* 1281 17
+ 10614 1
= 10615 1282
imp 10616 89
all 10617
imp 10618 89
imp 108 10619
imp 10613 10620
all 10621
= 8309 112
imp 10623 89
all 10624
imp 10625 89
* 2356 17
+ 10627 1
= 10628 148
imp 10629 89
all 10630
imp 10631 89
imp 108 10632
imp 10626 10633
all 10634
all 10635
spec 157 633 1775
spec 10636 633 10637
spec 10622 6 10638
spec 10609 1 10639
mp 7301 10640 7339
mp 186 10641 1775
mp 10571 10603 10642
mp 10538 10565 10643
= 644 644
spec 10532 17 1775
mp 10645 10646 10291
intro 10647
mp 10534 10644 10648
mp 10412 10529 10649
mp 10367 10406 10650
= 644 641
= 10177 1
imp 10653 10381
spec 110 644 1775
spec 10654 641 10655
= 1 10158
refl 641
law 10658
subst 10657 641 267 1775 10659
subst 10653 267 641 10660 1775
mp 10652 10656 10661
mp 10363 10651 10662
mp 10357 10358 10663
intro 10664
imp 204 89
spec 631 1 1775
spec 630 5 10667
mp 10666 10668 1775
mp 186 10665 10669
intro 10670
dne 10671
intro 10672
intro 10673
intro 10674
gen 10675
gen 10676
gen 10677
gen 10678
gen 10679
gen 10680
mp 654 10351 10681
intro 10682
imp 3476 89
spec 210 1 1775
spec 209 5 10685
imp 360 352
spec 206 5 1775
spec 10687 1 10688
mp 200 10689 1775
mp 204 10686 10690
imp 6676 121
spec 110 5 1775
spec 10692 1 10693
subst 3476 1 5 1775 3496
mp 104 10694 10695
mp 108 1775 10696
intro 10697
mp 10684 10691 10698
intro 10699
gen 10700
gen 10701
mp 632 10683 10702
intro 10703
+ 5 258
= 10705 127
spec 9536 258 1775
* 5 500
+ 17 10708
= 10709 1
= 25 42
spec 15 5 1775
spec 10711 258 10712
subst 10710 259 127 10117 10713
mp 10706 10707 10714
intro 10715
mp 9538 1775 10716
intro 10717
gen 10718
mp 262 10109 10719
intro 10720
dne 10721
intro 10722
gen 10723
gen 10724
gen 10725
gen 10726
mp 629 10704 10727
intro 10728
= 7 127
imp 10730 89
all 10731
imp 10732 89
* 6 267
s 10734
* 10735 1
* 9386 17
s 10737
= 10736 10738
imp 10739 89
all 10740
imp 10741 89
imp 10733 10742
all 10743
imp 10744 89
all 10745
imp 204 440
imp 317 10747
all 10748
* 6 584
s 10750
* 10751 1
* 8009 17
s 10753
= 10752 10754
imp 10755 89
all 10756
imp 10757 89
imp 495 10758
all 10759
imp 10760 89
all 10761
imp 10762 89
imp 10749 10763
imp 432 10764
spec 514 17 1775
spec 10765 5 10766
mp 565 10767 1775
mp 572 10768 1775
+ 9391 112
= 5 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 9972 10775
imp 10776 89
imp 771 9045
imp 755 10778
all 10779
all 10780
imp 10781 89
imp 10777 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
s 10111
* 499 267
+ 10789 17
* 10788 10790
+ 267 10791
= 10792 534
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 532 10797
imp 10798 89
* 9417 112
s 10800
* 9416 591
+ 10802 127
* 10801 10803
+ 591 10804
= 10805 593
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 590 10810
imp 10811 89
imp 600 10812
imp 583 10813
all 10814
all 10815
imp 10816 89
imp 10799 10817
imp 10818 89
s 390
* 252 127
+ 10821 5
* 10820 10822
+ 127 10823
spec 10785 10824 1775
= 25 499
imp 10826 89
all 10827
imp 10828 89
imp 121 8237
spec 175 5 1775
spec 10830 252 10831
= 128 499
imp 10833 89
all 10834
imp 10835 89
imp 3877 121
imp 4125 10837
imp 108 707
imp 1314 10839
all 10840
spec 125 5 1775
spec 10841 112 10842
spec 10838 252 10843
mp 3873 10844 1775
+ 7908 1
= 10846 499
imp 10847 89
all 10848
imp 10849 89
= 128 7908
imp 10851 89
all 10852
imp 10853 89
* 51 267
= 1329 10855
imp 10856 89
all 10857
imp 10858 89
+ 10855 1
= 10860 5
imp 10861 89
all 10862
imp 10863 89
imp 10864 3877
imp 10859 10865
imp 108 8842
imp 3931 10867
all 10868
spec 125 112 1775
spec 10869 7434 10870
spec 10866 252 10871
= 112 7434
imp 3882 3877
spec 110 112 1775
spec 10874 7434 10875
= 1 7908
spec 56 112 1775
refl 7434
law 10879
subst 10877 7434 112 10878 10880
mp 10873 10876 10881
mp 10854 10872 10882
= 128 127
imp 10884 89
all 10885
imp 10886 89
= 304 371
imp 10888 89
all 10889
imp 10890 89
= 304 633
imp 10892 89
all 10893
imp 10894 89
= 10860 640
imp 10896 89
all 10897
imp 10898 89
imp 3877 10899
imp 10895 10900
= 304 635
imp 10902 89
all 10903
imp 10904 89
+ 7028 1
= 10906 1016
imp 10907 89
all 10908
imp 10909 89
imp 108 10910
imp 10905 10911
all 10912
= 10906 148
imp 10914 89
all 10915
imp 10916 89
imp 108 10917
imp 565 10918
all 10919
all 10920
spec 157 51 1775
spec 10921 168 10922
spec 10913 112 10923
spec 10901 112 10924
spec 308 17 1775
mp 10891 10925 10926
spec 92 112 1775
mp 10887 10927 10928
mp 10850 10883 10929
mp 10836 10845 10930
mp 10829 10832 10931
mp 532 1775 10932
* 1 10822
+ 10934 127
* 10935 253
+ 10936 5
= 10824 10937
spec 10794 10935 1775
s 542
* 10940 10790
+ 267 10941
* 1 10790
+ 10943 267
* 10944 500
+ 10945 17
= 10942 10946
s 9973
* 9385 584
+ 10949 5
* 10948 10950
+ 584 10951
* 1 10950
+ 10953 584
* 10954 9386
+ 10955 5
= 10952 10956
all 10957
s 9996
* 9416 17
+ 10960 5
* 10959 10961
+ 17 10962
* 1 10961
+ 10964 17
* 10965 9417
+ 10966 5
= 10963 10967
all 10968
all 10969
spec 527 252 1775
spec 10970 127 10971
spec 10958 5 10972
spec 10947 1 10973
mp 10938 10939 10974
intro 10975
mp 10796 10933 10976
intro 10977
mp 10799 1775 10978
= 10051 10804
imp 10980 89
all 10981
imp 10982 89
* 8572 1
= 10984 5
imp 10985 89
all 10986
imp 10987 89
+ 762 5
= 10989 8609
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 8608 10994
imp 10995 89
imp 10988 10996
imp 8616 10997
+ 10949 112
* 10738 10999
= 169 8618
imp 11001 89
all 11002
imp 11003 89
+ 8623 17
= 795 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
* 8618 1
= 11013 5
imp 11014 89
all 11015
imp 11016 89
+ 795 5
= 11018 11005
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11004 11023
imp 11024 89
imp 11017 11025
imp 11012 11026
all 11027
= 169 9153
imp 11029 89
all 11030
imp 11031 89
+ 9158 17
= 1234 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11032 11038
imp 11039 89
* 9153 1
= 11041 5
imp 11042 89
all 11043
imp 11044 89
+ 1234 5
= 11046 11033
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11032 11051
imp 11052 89
imp 11045 11053
imp 11040 11054
all 11055
all 11056
= 1496 534
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 532 11062
imp 11063 89
+ 1496 5
= 11065 534
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 532 11070
imp 11071 89
imp 546 11072
imp 11064 11073
all 11074
all 11075
all 11076
spec 560 584 1775
spec 11077 267 11078
spec 11057 5 11079
spec 11028 1 11080
spec 10998 11000 11081
mp 600 11082 1775
= 10051 10801
imp 11084 89
all 11085
imp 11086 89
* 861 591
s 11088
* 11089 127
s 11090
= 10984 11091
imp 11092 89
all 11093
imp 11094 89
* 11091 5
= 10984 11096
imp 11097 89
all 11098
imp 11099 89
imp 11095 11100
= 11013 17
imp 11102 89
all 11103
imp 11104 89
= 11013 69
imp 11106 89
all 11107
imp 11108 89
imp 11105 11109
all 11110
spec 337 10735 1775
spec 11111 10738 11112
spec 11101 10999 11113
= 7 584
imp 11115 89
all 11116
imp 11117 89
* 6 591
s 11119
* 11120 1
= 11121 11091
imp 11122 89
all 11123
imp 11124 89
imp 11118 11125
spec 11126 5 1775
mp 583 11127 1775
mp 11087 11114 11128
mp 10983 11083 11129
intro 11130
intro 11131
gen 11132
gen 11133
mp 10816 10979 11134
intro 11135
mp 10819 10825 11136
intro 11137
mp 10787 1775 11138
intro 11139
gen 11140
mp 10746 10769 11141
intro 11142
dne 11143
intro 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 624 10729 11151
intro 11152
mp 532 1775 1775
intro 11154
intro 11155
mp 540 1775 11156
intro 11157
dne 11158
mp 532 1775 11159
mp 538 1775 1775
intro 11161
intro 11162
mp 540 1775 11163
intro 11164
dne 11165
+ 584 17
= 11167 10770
imp 11168 89
all 11169
imp 11170 89
= 9973 17
imp 11172 89
all 11173
+ 591 112
+ 9422 127
= 11175 11176
imp 11177 89
all 11178
imp 11179 89
* 8 9386
+ 11181 112
= 11167 11182
spec 11178 8 1775
* 18 9417
+ 11185 127
= 6353 11186
* 5 9386
+ 11188 112
= 1 591
refl 584
law 11191
subst 11190 584 11189 1775 11192
* 17 9417
+ 11194 127
+ 11195 1
= 11196 11186
* 9417 5
= 1 11198
refl 9973
law 11200
subst 11199 9973 17 1775 11201
subst 6822 17 9973 11202 6830
+ 11195 11198
= 11204 1
* 1 5501
* 5 5501
+ 268 112
+ 11207 11208
+ 5 11209
+ 3571 11210
+ 11206 11211
+ 1 11212
= 1 11186
= 11186 1
+ 11207 268
+ 5 11216
+ 3571 11217
+ 11206 11218
+ 1 11219
+ 11220 112
* 267 584
* 5 11222
* 17 11222
+ 11224 2889
+ 17 11225
+ 922 11226
+ 11223 11227
+ 5 11228
+ 11229 127
= 11230 1
+ 11219 112
+ 1 11232
+ 11228 127
+ 5 11234
= 11235 8
= 11234 1
+ 11218 112
+ 11206 11238
+ 11227 127
+ 11223 11240
+ 11223 1
= 11241 11242
= 11240 1
+ 11217 112
+ 3571 11245
+ 11226 127
+ 922 11247
+ 922 1
= 11248 11249
= 11247 1
+ 11216 112
+ 5 11252
+ 11225 127
+ 17 11254
= 11255 25
+ 11225 1
+ 2889 1
+ 11224 11258
= 11257 11259
* 584 591
* 112 11261
+ 11262 5
+ 11263 1
+ 11262 8
= 11264 11265
all 11266
spec 23 11207 1775
spec 11267 268 11268
spec 11260 112 11269
refl 11253
law 11271
subst 11256 11252 11209 11270 11272
+ 11226 1
+ 17 11257
= 11274 11275
+ 112 8
= 159 11277
all 11278
spec 23 5 1775
spec 11279 11216 11280
spec 11276 112 11281
subst 11251 11253 11210 11273 11282
refl 11246
law 11284
subst 11250 11245 11210 11283 11285
+ 11227 1
+ 922 11274
= 11287 11288
+ 4830 5
+ 11290 1
+ 4830 8
= 11291 11292
all 11293
spec 23 3571 1775
spec 11294 11217 11295
spec 11289 112 11296
subst 11244 11246 11211 11286 11297
refl 11239
law 11299
subst 11243 11238 11211 11298 11300
+ 11228 1
+ 11223 11287
= 11302 11303
* 17 11261
+ 11305 5
+ 11306 1
+ 11305 8
= 11307 11308
all 11309
spec 23 11206 1775
spec 11310 11218 11311
spec 11304 112 11312
subst 11237 11239 11212 11301 11313
refl 11233
law 11315
subst 11236 11232 11212 11314 11316
+ 11229 1
+ 5 11302
= 11318 11319
spec 23 1 1775
spec 22 11219 11321
spec 11320 112 11322
subst 11231 11233 11213 11317 11323
= 11186 10147
= 11185 1
+ 5501 267
+ 51 11327
* 13 11328
+ 5 17
+ 11222 584
+ 51 11331
* 11330 11332
= 11333 1
+ 11206 3571
+ 1 11335
+ 11336 11217
+ 11223 922
+ 5 11338
+ 11339 11226
= 11340 1
+ 11335 11217
+ 1 11342
+ 11338 11226
+ 5 11344
= 11345 8
+ 11338 1
+ 11223 11249
= 11347 11348
spec 11310 3571 11311
spec 11349 11217 11350
refl 11343
law 11352
subst 11346 11342 11219 11351 11353
+ 11339 1
+ 5 11347
= 11355 11356
spec 22 11335 11321
spec 11357 11217 11358
subst 11341 11343 11220 11354 11359
* 1 11328
* 5 11328
+ 11361 11362
* 5 11332
* 17 11332
+ 11364 11365
= 11366 1
+ 11336 11362
+ 11339 11365
= 11369 11355
= 11365 1
* 5 51
* 5 11327
+ 11372 11373
* 17 51
* 17 11331
+ 11375 11376
= 11377 1
+ 5 11373
+ 17 11376
= 11380 25
+ 11222 1
* 17 11382
+ 11224 70
= 11383 11384
* 112 8
+ 148 326
= 11386 11387
all 11388
spec 74 5 1775
spec 11389 5501 11390
spec 11385 267 11391
refl 11379
law 11393
subst 11381 11373 11216 11392 11394
+ 1 11376
= 11377 11396
refl 11374
law 11398
subst 11397 11372 5 6077 11399
subst 11378 11379 11217 11395 11400
* 17 304
+ 11375 70
= 11402 11403
spec 11389 51 11390
spec 11404 11327 11405
subst 11371 11374 11217 11401 11406
refl 11368
law 11408
subst 11370 11362 11217 11407 11409
+ 1 11365
= 11366 11411
= 11364 1
* 1 11327
+ 52 11414
* 5 11331
+ 11372 11416
= 11417 1
+ 1 11414
+ 5 11416
= 11420 8
* 5 11382
+ 11223 59
= 11422 11423
spec 74 1 1775
spec 73 5501 11425
spec 11424 267 11426
refl 11419
law 11428
subst 11421 11414 11335 11427 11429
+ 1 11416
= 11417 11431
spec 53 1 1775
refl 11415
law 11434
subst 11432 52 1 11433 11435
subst 11418 11419 11336 11430 11436
* 5 304
+ 11372 59
= 11438 11439
spec 73 51 11425
spec 11440 11327 11441
subst 11413 11415 11336 11437 11442
refl 11363
law 11444
subst 11412 11361 11336 11443 11445
subst 11367 11368 11337 11410 11446
* 11330 1
+ 59 70
= 11448 11449
spec 80 1 1775
spec 79 5 11451
spec 11450 11328 11452
subst 11334 11363 11337 11447 11453
subst 11334 11337 11220 11360 11454
* 13 9386
* 11330 9417
= 11457 11448
= 9417 1
+ 11327 51
+ 11331 51
= 11461 1
+ 51 267
+ 5501 11463
+ 11222 304
+ 51 11382
= 11465 11466
+ 11261 8
+ 11261 1
+ 5 11469
= 11468 11470
all 11471
spec 34 5501 1775
spec 11472 51 11473
spec 11467 267 11474
+ 5501 6396
+ 584 51
+ 11222 11477
= 11478 11382
+ 1 584
= 1488 11480
spec 15 267 1775
spec 11481 51 11482
refl 11476
law 11484
subst 11479 6396 11463 11483 11485
+ 11331 1
+ 11222 1488
= 11487 11488
+ 11261 5
+ 11490 1
= 11491 11468
all 11492
spec 23 5501 1775
spec 11493 267 11494
spec 11489 51 11495
subst 11462 11476 11464 11486 11496
subst 11462 11464 11328 11475 11497
s 11327
= 1 11461
+ 11327 0
s 11501
+ 11331 0
s 11503
= 11504 193
add0 11327
law 11506
refl 11502
law 11508
subst 11505 11501 11327 11507 11509
addS 11327 0
law 11511
subst 11462 11502 11499 11510 11512
refl 11460
law 11514
subst 11500 11460 11499 11513 11515
= 9417 193
= 9416 1
* 6382 267
* 11463 584
= 11520 1
+ 267 5501
spec 11481 5501 11482
+ 10855 5501
* 51 584
+ 11525 11222
+ 1 11222
= 11526 11527
spec 56 267 1775
refl 11524
law 11530
subst 11528 10855 267 11529 11531
* 11463 1
+ 55 1268
= 11533 11534
+ 51 5
* 11536 1
+ 55 59
= 11537 11538
all 11539
spec 80 51 1775
spec 11540 127 11541
spec 11535 267 11542
subst 11521 11524 11522 11532 11543
subst 11521 11522 11327 11523 11544
= 9416 2384
= 635 1
= 1 6396
= 6396 1
+ 127 0
s 11550
= 5988 193
add0 127
law 11553
refl 11551
law 11555
subst 11552 11550 127 11554 11556
addS 127 0
law 11558
subst 11549 11551 633 11557 11559
refl 6394
law 11561
subst 11548 6394 633 11560 11562
subst 11547 6394 6382 6399 11563
refl 9385
law 11565
subst 11546 633 6382 11564 11566
subst 11518 11519 11327 11545 11567
refl 9386
law 11569
subst 11517 9385 11327 11568 11570
subst 11459 11499 11460 11516 11571
subst 11459 11460 11328 11498 11572
refl 11456
law 11574
subst 11458 9386 11328 11573 11575
= 11185 9422
spec 10711 1 10712
refl 11181
law 11579
subst 11577 8 13 11578 11580
subst 11326 11456 11329 11576 11581
subst 11326 11329 11220 11455 11582
refl 11182
law 11584
subst 11325 11181 11220 11583 11585
subst 11215 11221 11213 11324 11586
subst 11214 11182 11213 11587 11585
+ 11210 11336
+ 2889 127
+ 11224 11590
+ 17 11591
+ 11592 11339
= 11593 1
+ 3571 11209
+ 11206 11595
+ 1 11596
+ 5 11597
+ 922 11591
+ 11223 11599
+ 5 11600
+ 17 11601
= 11602 1
+ 5 11596
+ 1 11604
+ 17 11600
+ 5 11606
= 11607 8
= 11606 1
+ 5 11595
+ 11206 11610
+ 17 11599
+ 11223 11612
= 11613 11242
+ 17 11249
+ 922 25
= 11615 11616
+ 5 113
= 11277 11618
all 11619
spec 34 5 1775
spec 11620 3571 11621
spec 11617 11209 11622
refl 11611
law 11624
subst 11614 11610 11211 11623 11625
+ 17 11242
+ 11223 25
= 11627 11628
spec 11620 11206 11621
spec 11629 11595 11630
subst 11609 11611 11212 11626 11631
refl 11605
law 11633
subst 11608 11604 11212 11632 11634
spec 11620 1 11621
spec 32 11596 11636
subst 11603 11605 11213 11635 11637
+ 11209 11336
+ 5 11639
+ 11591 11339
+ 17 11641
= 11642 25
= 11641 1
+ 3571 11208
+ 11206 11645
+ 1 11646
+ 11207 11647
+ 922 11590
+ 11223 11649
+ 5 11650
+ 11224 11651
= 11652 1
+ 11207 11646
+ 1 11654
+ 11224 11650
+ 5 11656
= 11657 8
= 11656 1
+ 11207 11645
+ 11206 11660
+ 11224 11649
+ 11223 11662
= 11663 11242
+ 11224 11249
+ 11224 1
+ 922 11666
= 11665 11667
+ 11262 1
+ 5 11669
= 11265 11670
all 11671
spec 34 11207 1775
spec 11672 3571 11673
spec 11668 11208 11674
refl 11661
law 11676
subst 11664 11660 11595 11675 11677
+ 11224 11242
+ 11223 11666
= 11679 11680
spec 11672 11206 11673
spec 11681 11645 11682
subst 11659 11661 11596 11678 11683
refl 11655
law 11685
subst 11658 11654 11596 11684 11686
+ 11224 8
+ 5 11666
= 11688 11689
spec 11672 1 11673
spec 11690 11646 11691
subst 11653 11655 11597 11687 11692
+ 11208 11336
+ 11207 11694
+ 11590 11339
+ 11224 11696
= 11697 11666
= 11696 1
+ 3571 112
+ 11206 11700
+ 1 11701
+ 268 11702
+ 922 127
+ 11223 11704
+ 5 11705
+ 2889 11706
= 11707 1
+ 268 11701
+ 1 11709
+ 2889 11705
+ 5 11711
= 11712 8
= 11711 1
+ 268 11700
+ 11206 11715
+ 2889 11704
+ 11223 11717
= 11718 11242
+ 2889 11249
+ 922 11258
= 11720 11721
+ 7634 8
+ 7634 1
+ 5 11724
= 11723 11725
all 11726
spec 34 268 1775
spec 11727 3571 11728
spec 11722 112 11729
refl 11716
law 11731
subst 11719 11715 11645 11730 11732
+ 2889 11242
+ 11223 11258
= 11734 11735
spec 11727 11206 11728
spec 11736 11700 11737
subst 11714 11716 11646 11733 11738
refl 11710
law 11740
subst 11713 11709 11646 11739 11741
+ 2889 8
+ 5 11258
= 11743 11744
spec 11727 1 11728
spec 11745 11701 11746
subst 11708 11710 11647 11742 11747
+ 112 11336
+ 268 11749
+ 127 11339
+ 2889 11751
= 11752 11258
= 11751 1
+ 112 11335
+ 1 11755
+ 127 11338
+ 5 11757
= 11758 8
= 11757 1
+ 112 3571
+ 11206 11761
+ 127 922
+ 11223 11763
= 11764 11242
= 128 10147
spec 15 112 1775
spec 11766 3571 11767
refl 11762
law 11769
subst 11765 11761 11700 11768 11770
+ 127 11242
+ 11223 128
= 11772 11773
+ 267 8
+ 5 1329
= 11775 11776
all 11777
spec 34 112 1775
spec 11778 11206 11779
spec 11774 3571 11780
subst 11760 11762 11701 11771 11781
refl 11756
law 11783
subst 11759 11755 11701 11782 11784
spec 11778 1 11779
spec 6389 11335 11786
subst 11754 11756 11702 11785 11787
refl 11750
law 11789
subst 11753 11749 11702 11788 11790
+ 11590 1
+ 2889 128
= 11792 11793
+ 7634 5
+ 11795 1
= 11796 11723
all 11797
spec 23 268 1775
spec 11798 112 11799
spec 11794 11336 11800
subst 11699 11750 11703 11791 11801
subst 11699 11703 11647 11748 11802
refl 11695
law 11804
subst 11698 11694 11647 11803 11805
+ 11591 1
+ 11224 11792
= 11807 11808
spec 11267 11208 11268
spec 11809 11336 11810
subst 11644 11695 11648 11806 11811
subst 11644 11648 11597 11693 11812
refl 11640
law 11814
subst 11643 11639 11597 11813 11815
+ 11592 1
+ 17 11807
= 11817 11818
spec 11279 11209 11280
spec 11819 11336 11820
subst 11594 11640 11598 11816 11821
subst 11594 11598 11213 11638 11822
+ 11210 9973
+ 11592 11198
= 11825 11817
= 11198 1
* 11328 1
* 11332 5
= 11829 1
* 11327 1
+ 55 11831
* 11331 5
+ 233 11833
= 11834 1
+ 1 11831
+ 5 11833
= 11837 8
= 11833 1
+ 5544 1268
* 11222 5
+ 11841 7557
= 11842 1
+ 11206 1268
+ 11223 7557
= 11845 11242
= 1539 2384
spec 66 267 1775
spec 11847 1 11848
refl 11844
law 11850
subst 11846 1268 3571 11849 11851
+ 1 7557
= 11842 11853
= 11841 1
* 127 3571
* 267 922
= 11857 1
* 1636 267
* 268 1
* 5 1268
= 11860 11861
spec 85 127 3237
spec 11862 267 11863
* 1413 267
* 5525 584
= 11866 2384
spec 5494 1 5495
refl 11865
law 11869
subst 11867 1413 1636 11868 11870
= 1 11866
spec 7561 1 7562
spec 5528 267 11873
subst 11872 11865 11856 11874 11870
subst 11858 11865 11859 11871 11875
subst 11858 11859 11206 11864 11876
* 267 7557
= 11878 1268
refl 5545
law 11880
subst 11879 1268 3571 11849 11881
* 11222 1
* 267 1539
= 11883 11884
spec 7561 267 7562
spec 11885 1 11886
subst 11855 5545 11856 11882 11887
subst 11855 11856 11206 11877 11888
refl 11840
law 11890
subst 11854 5544 11206 11889 11891
subst 11843 11844 11335 11852 11892
* 11331 1
+ 11883 1539
= 11894 11895
* 11490 1
* 11261 1
+ 11898 59
= 11897 11899
all 11900
spec 80 5501 1775
spec 11901 267 11902
spec 11896 1 11903
subst 11839 11840 11335 11893 11904
refl 11836
law 11906
subst 11838 11831 11335 11905 11907
+ 1 11833
= 11834 11909
spec 56 1 1775
refl 11832
law 11912
subst 11910 55 1 11911 11913
subst 11835 11836 11336 11908 11914
* 11332 1
+ 55 11894
= 11916 11917
spec 11540 11327 11541
spec 11918 1 11919
subst 11830 11832 11336 11915 11920
= 11198 64
subst 11922 9386 11328 11573 11201
subst 11827 11828 11336 11921 11923
refl 11824
law 11925
subst 11826 9973 11336 11924 11926
+ 1 11198
= 11204 11928
= 11195 1
= 11195 10147
= 11194 1
= 11194 70
refl 11188
law 11934
subst 11933 9386 11328 11573 11935
subst 11932 11362 11217 11407 11936
refl 11189
law 11938
subst 11931 11188 11217 11937 11939
subst 11930 11245 11210 11283 11940
+ 11189 9973
refl 11942
law 11943
subst 11929 11189 11210 11941 11944
subst 11205 11824 11589 11927 11945
subst 11205 11589 11213 11823 11946
subst 11205 11213 11182 11588 11947
subst 11197 9973 17 11203 11948
subst 11187 11189 584 11193 11949
mp 11183 11184 11950
intro 11951
mp 11180 1775 11952
intro 11953
gen 11954
mp 11174 1775 11955
intro 11956
dne 11957
mp 11171 1775 11958
intro 11959
gen 11960
mp 537 11166 11961
intro 11962
dne 11963
mp 551 11160 11964
intro 11965
intro 11966
intro 11967
gen 11968
gen 11969
gen 11970
gen 11971
gen 11972
mp 561 11153 11973
intro 11974
+ 3085 17
* 738 11976
+ 112 11977
= 11978 1
* 1 4840
* 112 112
* 17 11981
* 1 11982
+ 17 4840
+ 5 11984
+ 11983 11985
+ 11980 11986
+ 3231 11987
+ 64 11988
* 5 11976
+ 11990 112
* 11991 633
+ 11992 17
= 1 11993
= 11993 1
+ 11983 11984
+ 11980 11996
+ 3231 11997
+ 64 11998
+ 11999 5
* 5 5490
* 127 127
* 112 12002
* 5 12003
+ 112 3052
+ 12004 12005
+ 5498 12006
+ 12001 12007
+ 3220 12008
+ 12009 17
= 12010 1
+ 11998 5
+ 64 12012
+ 12008 17
+ 3220 12014
+ 3220 1
= 12015 12016
= 12014 1
+ 11997 5
+ 3231 12019
+ 12007 17
+ 12001 12021
+ 12001 1
= 12022 12023
= 12021 1
+ 11996 5
+ 11980 12026
+ 12006 17
+ 5498 12028
+ 5498 1
= 12029 12030
= 12028 1
+ 11984 5
+ 11983 12033
+ 12005 17
+ 12004 12035
+ 12004 1
= 12036 12037
= 12035 1
+ 5 4840
+ 17 12040
+ 112 25
+ 17 113
= 12042 12043
spec 6390 5 6391
spec 12044 4840 12045
+ 4840 5
+ 17 12047
+ 3052 17
+ 112 12049
= 12050 113
+ 3052 1
+ 1 3052
= 12052 12053
spec 15 4840 1775
spec 12054 5 12055
refl 12048
law 12057
subst 12051 12047 12040 12056 12058
+ 12005 1
+ 112 12052
= 12060 12061
spec 6408 4840 6409
spec 12062 5 12063
subst 12039 12048 12041 12059 12064
subst 12039 12041 11985 12046 12065
refl 12034
law 12067
subst 12038 12033 11985 12066 12068
+ 12006 1
+ 12004 12060
= 12070 12071
* 267 267
* 127 12073
* 17 12074
+ 12075 5
+ 12076 1
+ 12075 8
= 12077 12078
all 12079
spec 23 11983 1775
spec 12080 11984 12081
spec 12072 5 12082
subst 12032 12034 11986 12069 12083
refl 12027
law 12085
subst 12031 12026 11986 12084 12086
+ 12007 1
+ 5498 12070
= 12088 12089
* 17 5501
+ 12091 5
+ 12092 1
+ 12091 8
= 12093 12094
all 12095
spec 23 11980 1775
spec 12096 11996 12097
spec 12090 5 12098
subst 12025 12027 11987 12087 12099
refl 12020
law 12101
subst 12024 12019 11987 12100 12102
+ 12008 1
+ 12001 12088
= 12104 12105
* 17 869
+ 12107 5
+ 12108 1
+ 12107 8
= 12109 12110
all 12111
spec 23 3231 1775
spec 12112 11997 12113
spec 12106 5 12114
subst 12018 12020 11988 12103 12115
refl 12013
law 12117
subst 12017 12012 11988 12116 12118
+ 12009 1
+ 3220 12104
= 12120 12121
+ 12047 1
+ 4840 8
= 12123 12124
all 12125
spec 23 64 1775
spec 12126 11998 12127
spec 12122 5 12128
subst 12011 12013 11989 12119 12129
= 11993 42
= 11992 1
+ 11980 17
+ 64 12133
* 12134 6326
+ 5498 112
+ 3220 12136
* 12137 6382
= 12138 1
+ 64 3231
+ 12140 11997
+ 3220 12001
+ 12142 1
+ 3220 12023
= 12143 12144
spec 12126 3231 12127
spec 12145 11997 12146
* 64 6326
* 12133 6326
+ 12148 12149
* 3220 6382
* 12136 6382
+ 12151 12152
= 12153 1
+ 12140 12149
+ 12142 12152
= 12156 12143
= 12152 1
+ 11980 11983
+ 12159 11984
+ 5498 12004
+ 12161 1
+ 5498 12037
= 12162 12163
spec 12096 11983 12097
spec 12164 11984 12165
* 11980 6326
* 17 6326
+ 12167 12168
* 5498 6382
* 112 6382
+ 12170 12171
= 12172 1
+ 12159 12168
+ 12161 12171
= 12175 12162
= 12171 1
+ 11375 4840
* 112 51
+ 12179 3052
= 12180 12053
spec 53 17 1775
refl 12178
law 12183
subst 12181 11375 17 12182 12184
* 112 304
+ 12179 326
= 12186 12187
* 127 8
+ 4855 1413
= 12189 12190
all 12191
spec 74 17 1775
spec 12192 51 12193
spec 12188 112 12194
subst 12177 12178 11984 12185 12195
refl 12174
law 12197
subst 12176 12168 11984 12196 12198
+ 1 12171
= 12172 12200
= 12170 1
* 11980 51
* 11980 112
+ 12203 12204
* 5498 51
* 5498 127
+ 12206 12207
= 12208 1
+ 11980 12204
+ 5498 12207
= 12211 12030
= 12207 1
* 4840 112
* 1 12214
* 3052 127
* 5 12216
= 12217 59
* 3052 1
* 112 1413
= 12219 12220
all 6274
spec 86 17 1775
spec 12222 112 12223
spec 12221 112 12224
refl 12215
law 12226
subst 12218 12214 11982 12225 12227
* 5498 1
* 5 12219
= 12229 12230
spec 85 4840 3237
spec 12231 112 12232
subst 12213 12215 11983 12228 12233
refl 12210
law 12235
subst 12212 12204 11983 12234 12236
+ 1 12207
= 12208 12238
spec 53 11980 1775
refl 12205
law 12241
subst 12239 12203 11980 12240 12242
subst 12209 12210 12159 12237 12243
* 5498 304
+ 12206 12229
= 12245 12246
* 12091 8
* 12091 5
* 12091 1
+ 12249 12250
= 12248 12251
all 12252
spec 74 11980 1775
spec 12253 51 12254
spec 12247 112 12255
subst 12202 12205 12159 12244 12256
refl 12169
law 12258
subst 12201 12167 12159 12257 12259
subst 12173 12174 12160 12199 12260
* 12136 1
+ 12229 326
= 12262 12263
* 12092 1
+ 12250 59
= 12265 12266
all 12267
spec 80 11980 1775
spec 12268 17 12269
spec 12264 6326 12270
subst 12158 12169 12160 12261 12271
subst 12158 12160 11997 12166 12272
refl 12155
law 12274
subst 12157 12149 11997 12273 12275
+ 1 12152
= 12153 12277
= 12151 1
* 64 51
+ 12280 3079
* 3220 51
+ 12282 3221
= 12283 1
+ 64 3079
+ 3220 3221
= 12286 12016
refl 12285
law 12288
subst 12287 3079 3231 3239 12289
+ 1 3221
= 12283 12291
spec 53 64 1775
refl 12281
law 12294
subst 12292 12280 64 12293 12295
subst 12284 12285 12140 12290 12296
* 3220 304
+ 12282 3234
= 12298 12299
* 4840 8
* 4840 5
* 4840 1
+ 12302 12303
= 12301 12304
all 12305
spec 74 64 1775
spec 12306 51 12307
spec 12300 112 12308
subst 12279 12281 12140 12297 12309
refl 12150
law 12311
subst 12278 12148 12140 12310 12312
subst 12154 12155 12141 12276 12313
* 12137 1
+ 3234 12262
= 12315 12316
* 12047 1
+ 12303 59
= 12318 12319
all 12320
spec 80 64 1775
spec 12321 12133 12322
spec 12317 6326 12323
subst 12139 12150 12141 12314 12324
subst 12139 12141 11999 12147 12325
* 12134 371
* 12137 633
= 12328 12315
= 633 1
spec 11766 51 11767
= 1 6394
= 6394 1
= 11551 193
add0 112
law 12335
refl 6361
law 12337
subst 12334 6110 112 12336 12338
addS 112 0
law 12340
subst 12333 6361 371 12339 12341
refl 6357
law 12343
subst 12332 6357 371 12342 12344
subst 12330 6357 6326 12331 12345
refl 12327
law 12347
subst 12329 371 6326 12346 12348
* 1 633
= 11992 12350
= 11991 1
+ 64 11980
+ 12353 17
+ 3220 5498
+ 12355 1
+ 3220 12030
= 12356 12357
spec 12126 11980 12127
spec 12358 17 12359
= 11991 6353
= 11990 1
* 1 12040
* 5 25
+ 3220 59
= 12364 12365
spec 73 5 11425
spec 12366 4840 12367
= 11990 59
= 11976 1
= 11976 42
spec 5516 17 5517
refl 517
law 12373
subst 12371 421 4840 12372 12374
subst 12370 12047 12040 12056 12375
refl 520
law 12377
subst 12369 517 12040 12376 12378
subst 12362 12363 12353 12368 12379
refl 521
law 12381
subst 12361 520 12353 12380 12382
subst 12352 12354 12134 12360 12383
refl 522
law 12385
subst 12351 521 12134 12384 12386
subst 12132 12327 12135 12349 12387
subst 12132 12135 11999 12326 12388
refl 523
law 12390
subst 12131 522 11999 12389 12391
subst 11995 12000 11989 12130 12392
subst 11994 523 11989 12393 12391
+ 11983 12040
+ 11980 12395
+ 3231 12396
+ 64 12397
+ 17 12398
+ 17 3052
+ 12004 12400
+ 5498 12401
+ 12001 12402
+ 3220 12403
+ 112 12404
= 12405 1
+ 17 12397
+ 64 12407
+ 112 12403
+ 3220 12409
= 12410 12016
= 12409 1
+ 17 12396
+ 3231 12413
+ 112 12402
+ 12001 12415
= 12416 12023
= 12415 1
+ 17 12395
+ 11980 12419
+ 112 12401
+ 5498 12421
= 12422 12030
= 12421 1
+ 11983 12041
+ 112 12400
+ 12004 12426
= 12427 12037
refl 12425
law 12429
subst 12428 12041 11985 12046 12430
+ 112 12037
+ 12004 113
= 12432 12433
spec 6390 11983 6391
spec 12434 12040 12435
subst 12424 12425 11986 12431 12436
refl 12420
law 12438
subst 12423 12419 11986 12437 12439
+ 112 12030
+ 5498 113
= 12441 12442
spec 6390 11980 6391
spec 12443 12395 12444
subst 12418 12420 11987 12440 12445
refl 12414
law 12447
subst 12417 12413 11987 12446 12448
+ 112 12023
+ 12001 113
= 12450 12451
spec 6390 3231 6391
spec 12452 12396 12453
subst 12412 12414 11988 12449 12454
refl 12408
law 12456
subst 12411 12407 11988 12455 12457
+ 112 12016
+ 3220 113
= 12459 12460
spec 6390 64 6391
spec 12461 12397 12462
subst 12406 12408 11989 12458 12463
= 11978 113
= 11977 1
+ 1 1043
+ 51 12467
* 12468 12040
+ 5 3224
+ 51 12470
* 12471 12400
= 12472 1
+ 3231 12159
+ 64 12474
+ 12040 12475
+ 12001 12161
+ 3220 12477
+ 12400 12478
= 12479 1
+ 11983 4840
+ 11980 12481
+ 3231 12482
+ 64 12483
+ 5 12484
+ 12004 3052
+ 5498 12486
+ 12001 12487
+ 3220 12488
+ 17 12489
= 12490 1
+ 5 12483
+ 64 12492
+ 17 12488
+ 3220 12494
= 12495 12016
= 12494 1
+ 5 12482
+ 3231 12498
+ 17 12487
+ 12001 12500
= 12501 12023
= 12500 1
+ 5 12481
+ 11980 12504
+ 17 12486
+ 5498 12506
= 12507 12030
+ 17 12037
+ 12004 25
= 12509 12510
spec 11620 11983 11621
spec 12511 4840 12512
refl 12505
law 12514
subst 12508 12504 12395 12513 12515
+ 17 12030
+ 5498 25
= 12517 12518
spec 11620 11980 11621
spec 12519 12481 12520
subst 12503 12505 12396 12516 12521
refl 12499
law 12523
subst 12502 12498 12396 12522 12524
+ 17 12023
+ 12001 25
= 12526 12527
spec 11620 3231 11621
spec 12528 12482 12529
subst 12497 12499 12397 12525 12530
refl 12493
law 12532
subst 12496 12492 12397 12531 12533
+ 17 12016
+ 3220 25
= 12535 12536
spec 11620 64 11621
spec 12537 12483 12538
subst 12491 12493 12398 12534 12539
+ 4840 12475
+ 5 12541
+ 3052 12478
+ 17 12543
= 12544 25
= 12543 1
+ 4840 12474
+ 64 12547
+ 3052 12477
+ 3220 12549
= 12550 12016
= 12549 1
+ 4840 12159
+ 3231 12553
+ 3052 12161
+ 12001 12555
= 12556 12023
= 12555 1
+ 4840 11983
+ 11980 12559
+ 3052 12004
+ 5498 12561
= 12562 12030
spec 12054 11983 12055
refl 12560
law 12565
subst 12563 12559 12481 12564 12566
+ 3052 12030
+ 5498 12052
= 12568 12569
+ 5501 8
+ 5501 1
+ 5 12572
= 12571 12573
all 12574
spec 34 4840 1775
spec 12575 11980 12576
spec 12570 11983 12577
subst 12558 12560 12482 12567 12578
refl 12554
law 12580
subst 12557 12553 12482 12579 12581
+ 3052 12023
+ 12001 12052
= 12583 12584
spec 12575 3231 12576
spec 12585 12159 12586
subst 12552 12554 12483 12582 12587
refl 12548
law 12589
subst 12551 12547 12483 12588 12590
+ 3052 12016
+ 3220 12052
= 12592 12593
spec 12575 64 12576
spec 12594 12474 12595
subst 12546 12548 12484 12591 12596
refl 12542
law 12598
subst 12545 12541 12484 12597 12599
+ 12400 1
+ 17 12052
= 12601 12602
spec 11279 4840 11280
spec 12603 12475 12604
subst 12480 12542 12485 12600 12605
subst 12480 12485 12398 12540 12606
* 51 12040
* 12467 12040
+ 12608 12609
* 51 12400
* 12470 12400
+ 12611 12612
= 12613 1
+ 12040 12609
+ 12400 12612
= 12616 12601
= 12612 1
+ 3231 11983
+ 12353 12619
+ 12001 12004
+ 12355 12621
= 12622 1
+ 11980 12619
+ 64 12624
+ 5498 12621
+ 3220 12626
= 12627 12016
+ 5498 12023
+ 12001 12030
= 12629 12630
+ 12091 1
+ 5 12632
= 12094 12633
all 12634
spec 34 11980 1775
spec 12635 3231 12636
spec 12631 11983 12637
refl 12625
law 12639
subst 12628 12624 12474 12638 12640
spec 12358 12619 12359
subst 12623 12625 12475 12641 12642
* 1043 12040
+ 12363 12644
* 5 12400
* 3224 12400
+ 12646 12647
= 12648 1
+ 12353 12644
+ 12355 12647
= 12651 12356
= 12647 1
* 1043 5
* 1043 4840
+ 12654 12655
* 3224 17
* 3224 3052
+ 12657 12658
= 12659 1
+ 3231 12655
+ 12001 12658
= 12662 12023
= 12658 1
* 112 4840
* 1 12665
* 127 3052
* 5 12667
= 12668 59
= 12667 1
* 421 112
* 3085 127
= 12672 1636
refl 12671
law 12674
subst 12673 421 4840 12372 12675
= 1 12672
* 3085 1
* 127 326
= 12678 12679
spec 5529 17 5530
spec 12680 112 12681
subst 12677 12671 12665 12682 12675
subst 12670 12671 12214 12676 12683
subst 12670 12214 11982 12225 12684
refl 12666
law 12686
subst 12669 12665 11982 12685 12687
spec 6263 4840 6264
subst 12664 12666 11983 12688 12689
refl 12661
law 12691
subst 12663 12655 11983 12690 12692
+ 1 12658
= 12659 12694
= 12657 1
* 1 148
* 5 146
= 12698 59
refl 12697
law 12700
subst 12699 148 3230 5518 12701
spec 6263 5 6264
subst 12696 12697 3231 12702 12703
refl 12656
law 12705
subst 12695 12654 3231 12704 12706
subst 12660 12661 12619 12693 12707
* 3224 25
+ 12657 6261
= 12709 12710
* 5505 8
* 5505 5
* 5505 1
+ 12713 12714
= 12712 12715
all 12716
spec 74 1043 1775
spec 12717 5 12718
spec 12711 4840 12719
subst 12653 12656 12619 12708 12720
refl 12650
law 12722
subst 12652 12644 12619 12721 12723
+ 1 12647
= 12648 12725
refl 12645
law 12727
subst 12726 12363 12353 12368 12728
subst 12649 12650 12620 12724 12729
* 12470 1
+ 59 6261
= 12731 12732
spec 79 1043 11451
spec 12733 12040 12734
subst 12618 12645 12620 12730 12735
subst 12618 12620 12475 12643 12736
refl 12615
law 12738
subst 12617 12609 12475 12737 12739
+ 1 12612
= 12613 12741
= 12611 1
* 51 4840
+ 233 12744
* 51 3052
+ 7028 12746
= 12747 1
+ 5 12744
+ 17 12746
= 12750 25
spec 56 4840 1775
refl 12749
law 12753
subst 12751 12744 4840 12752 12754
+ 1 12746
= 12747 12756
spec 56 5 1775
refl 12745
law 12759
subst 12757 233 5 12758 12760
subst 12748 12749 12040 12755 12761
* 51 25
+ 7028 55
= 12763 12764
* 51 8
+ 233 55
= 12766 12767
all 12768
spec 74 51 1775
spec 12769 5 12770
spec 12765 4840 12771
subst 12743 12745 12040 12762 12772
refl 12610
law 12774
subst 12742 12608 12040 12773 12775
subst 12614 12615 12476 12740 12776
* 12471 1
+ 55 12731
= 12778 12779
spec 11540 12467 11541
spec 12780 12040 12781
subst 12473 12610 12476 12777 12782
subst 12473 12476 12398 12607 12783
* 12468 517
* 12471 11976
= 12786 12778
refl 12785
law 12788
subst 12787 517 12040 12376 12789
* 1 11976
= 11977 12791
= 738 1
+ 12467 51
+ 12470 51
= 12795 1
+ 51 1043
+ 1 12797
+ 5 304
+ 51 8
= 12799 12800
spec 34 1 1775
spec 33 51 12802
spec 12801 1043 12803
+ 1043 51
+ 1 12805
+ 3224 51
+ 5 12807
= 12808 8
+ 3224 1
+ 1 3224
= 12810 12811
spec 15 1043 1775
spec 12812 51 12813
refl 12806
law 12815
subst 12809 12805 12797 12814 12816
+ 12470 1
+ 5 12810
= 12818 12819
spec 22 1043 11321
spec 12820 51 12821
subst 12796 12806 12798 12817 12822
subst 12796 12798 12468 12804 12823
s 12467
= 1 12795
+ 12467 0
s 12827
+ 12470 0
s 12829
= 12830 193
add0 12467
law 12832
refl 12828
law 12834
subst 12831 12827 12467 12833 12835
addS 12467 0
law 12837
subst 12796 12828 12825 12836 12838
refl 12794
law 12840
subst 12826 12794 12825 12839 12841
= 738 193
= 640 1
* 6326 1
* 6382 5
= 12846 1
+ 55 326
+ 233 4855
= 12849 1
+ 1 326
+ 5 4855
= 12852 8
refl 12851
law 12854
subst 12853 326 1043 6267 12855
+ 1 4855
= 12849 12857
refl 12848
law 12859
subst 12858 55 1 11911 12860
subst 12850 12851 12467 12856 12861
* 6382 1
+ 55 1413
= 12863 12864
spec 11540 112 11541
spec 12865 1 12866
subst 12847 12848 12467 12862 12867
= 640 64
refl 376
law 12870
subst 12869 371 6326 12346 12871
subst 12844 12845 12467 12868 12872
refl 516
law 12874
subst 12843 376 12467 12873 12875
subst 12793 12825 12794 12842 12876
subst 12793 12794 12468 12824 12877
refl 518
law 12879
subst 12792 516 12468 12878 12880
subst 12466 12785 12469 12790 12881
subst 12466 12469 12398 12784 12882
refl 519
law 12884
subst 12465 518 12398 12883 12885
subst 11979 12399 11989 12464 12886
subst 11979 11989 523 12394 12887
gen 12888
gen 12889
gen 12890
gen 12891
mp 528 11975 12892
intro 12893
imp 495 10742
all 12895
imp 12896 89
all 12897
imp 12898 89
imp 204 12899
all 12900
spec 12900 1 1775
spec 92 1 1775
mp 92 12902 12903
intro 12904
imp 375 10742
all 12906
imp 12907 89
all 12908
imp 12909 89
imp 451 12910
imp 12900 12911
all 12912
= 7 0
imp 12914 89
all 12915
imp 12916 89
imp 12917 506
all 12918
imp 12919 89
all 12920
imp 12921 89
imp 97 12922
ind 12900
* 6 112
s 12925
* 12926 1
* 253 0
s 12928
= 12927 12929
imp 12930 89
all 12931
imp 12932 89
imp 12917 12933
all 12934
spec 12920 0 1775
spec 181 1 1775
imp 97 186
imp 251 12938
= 737 17
imp 12940 89
all 12941
imp 12942 89
imp 108 7135
imp 12943 12944
all 12945
spec 125 193 1775
spec 12946 0 12947
spec 12939 1 12948
mp 12917 12949 1775
spec 97 1 1775
mp 97 12950 12951
mp 180 12937 12952
intro 12953
dne 12954
intro 12955
gen 12956
mp 12935 12936 12957
intro 12958
intro 12959
mp 12923 12924 12960
spec 9932 5 9933
mp 102 12962 9935
mp 451 12963 1775
mp 204 1775 12964
= 7 633
imp 12966 89
all 12967
imp 12968 89
* 9417 17
s 12970
= 10752 12971
imp 12972 89
all 12973
imp 12974 89
imp 12969 12975
all 12976
imp 12977 89
all 12978
imp 12979 89
* 456 5
= 12981 10948
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
= 113 112
imp 12988 89
all 12989
imp 12990 89
* 586 5
= 12992 10959
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 10733 12999
imp 10887 13000
imp 9415 13001
imp 9412 13002
imp 8983 3904
imp 317 13004
all 13005
* 757 5
s 10984
= 13007 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 451 13015
imp 9538 13016
imp 13006 13017
imp 2959 13018
all 13019
imp 436 3925
imp 317 13021
all 13022
* 790 5
* 8692 1
s 13025
= 13024 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 451 13033
imp 447 13034
imp 13023 13035
imp 2999 13036
all 13037
all 13038
spec 472 112 1775
spec 13039 17 13040
spec 13020 17 13041
spec 13003 5 13042
mp 432 13043 1775
mp 443 13044 1775
spec 92 17 1775
mp 12991 13045 13046
mp 812 13047 1775
= 7 635
imp 13049 89
all 13050
imp 13051 89
* 11089 17
s 13053
= 11121 13054
imp 13055 89
all 13056
imp 13057 89
imp 13052 13058
all 13059
imp 13060 89
all 13061
imp 13062 89
= 7 861
imp 13064 89
all 13065
imp 13066 89
* 9682 1
* 9713 17
s 13069
= 13068 13070
imp 13071 89
all 13072
imp 13073 89
imp 13067 13074
all 13075
imp 13076 89
all 13077
imp 13078 89
* 127 13054
+ 13080 17
* 11089 13081
s 13082
= 11121 13083
imp 13084 89
all 13085
imp 13086 89
imp 13052 13087
all 13088
* 17 10948
+ 13090 1
spec 13077 13091 1775
* 790 1
= 13093 5
imp 13094 89
all 13095
imp 13096 89
s 11198
* 10801 13098
* 112 13098
+ 13100 5
* 9417 13101
s 13102
= 1 13083
* 11089 1
s 13105
* 127 13106
+ 13107 1
* 11089 13108
s 13109
* 11091 13106
= 13110 13111
* 9713 1
s 13113
* 5 13114
+ 13115 1
* 9713 13116
s 13117
* 9713 5
s 13119
* 13120 13114
= 13118 13121
all 13122
spec 483 9417 1775
spec 13123 112 13124
spec 13112 5 13125
refl 13103
law 13127
subst 13104 13103 13099 13126 13128
= 1 127
imp 13130 89
* 11091 13054
= 11121 13132
imp 13133 89
all 13134
imp 13135 89
* 9713 267
s 13137
= 13093 13138
imp 13139 89
all 13140
imp 13141 89
* 13138 5
= 13093 13143
imp 13144 89
all 13145
imp 13146 89
imp 13142 13147
= 11041 17
imp 13149 89
all 13150
imp 13151 89
= 11041 69
imp 13153 89
all 13154
imp 13155 89
imp 13152 13156
all 13157
* 193 584
s 13159
spec 337 13160 1775
spec 13158 10801 13161
spec 13148 13098 13162
= 7 267
imp 13164 89
all 13165
imp 13166 89
= 13068 13138
imp 13168 89
all 13169
imp 13170 89
imp 11118 13171
spec 13172 1 1775
spec 209 127 10685
spec 340 1 1775
spec 339 127 13175
mp 13052 13176 1775
mp 3881 13174 13177
mp 13131 13178 1775
mp 13167 13173 13179
mp 11125 13163 13180
mp 13136 1775 13181
intro 13182
* 9713 112
s 13184
* 13138 13185
= 13068 13186
imp 13187 89
all 13188
imp 13189 89
subst 3476 1 127 1775 3496
* 861 762
s 13192
* 13193 1
= 13194 5
imp 13195 89
all 13196
imp 13197 89
* 13098 10801
= 1 13132
* 11091 1
* 1 11091
= 13201 13202
spec 66 10801 1775
spec 13203 13098 13204
refl 13099
law 13206
subst 13200 13099 13199 13205 13207
* 8662 1
= 13209 13054
imp 13210 89
all 13211
imp 13212 89
= 13194 13185
imp 13214 89
all 13215
imp 13216 89
* 13185 5
= 13194 13218
imp 13219 89
all 13220
imp 13221 89
imp 13217 13222
* 1281 795
s 13224
* 13225 1
= 13226 17
imp 13227 89
all 13228
imp 13229 89
= 13226 69
imp 13231 89
all 13232
imp 13233 89
imp 13230 13234
all 13235
spec 337 8633 1775
spec 13236 13098 13237
spec 13223 10801 13238
* 8633 17
= 13240 13098
spec 13211 17 1775
mp 13241 13242 1775
intro 13243
mp 13213 13239 13244
subst 13198 13199 13099 13208 13245
subst 13190 127 1 13191 13246
mp 13136 1775 13247
intro 13248
mp 13131 13183 13249
intro 13250
dne 13251
subst 13097 13099 13103 13129 13252
intro 13253
gen 13254
mp 13089 13092 13255
intro 13256
mp 13079 1775 13257
intro 13258
gen 13259
mp 12984 1775 13260
intro 13261
dne 13262
mp 13063 1775 13263
intro 13264
gen 13265
mp 12987 13048 13266
intro 13267
dne 13268
mp 12980 1775 13269
intro 13270
gen 13271
mp 12898 12965 13272
intro 13273
dne 13274
intro 13275
intro 13276
gen 13277
mp 12913 12961 13278
mp 12901 12905 13279
intro 13280
intro 13281
gen 13282
gen 13283
mp 515 12894 13284
intro 13285
s 148
* 17 13287
+ 13288 5
* 112 13289
s 13290
= 13291 1
* 17 17
* 5 13293
* 1 13294
+ 1364 3220
+ 13295 13296
+ 51 13297
s 421
* 13299 13287
= 1 13300
= 13300 1
+ 51 3220
+ 51 1364
* 13303 13304
+ 51 4840
+ 51 3230
* 13306 13307
= 13308 1
+ 13295 3220
+ 13304 13310
* 5 11982
+ 13312 4840
+ 13307 13313
= 13314 1
+ 1364 13310
+ 51 13316
+ 3230 13313
+ 51 13318
= 13319 304
+ 13312 1
+ 3230 13321
+ 3230 1
+ 13312 13323
= 13322 13324
+ 5490 8
+ 5490 1
+ 5 13327
= 13326 13328
all 13329
spec 34 1364 1775
spec 13330 13295 13331
spec 13325 3220 13332
refl 13317
law 13334
subst 13320 13316 13297 13333 13335
+ 13307 1
+ 51 13323
= 13337 13338
+ 11536 1
= 13340 12800
all 13341
spec 23 51 1775
spec 13342 1364 13343
spec 13339 13310 13344
subst 13315 13317 13298 13336 13345
* 51 13304
* 3220 13304
+ 13347 13348
* 51 13307
* 4840 13307
+ 13350 13351
= 13352 1
+ 13304 13348
+ 13307 13351
= 13355 13337
= 13351 1
+ 3220 13295
+ 4840 1
+ 1 4840
= 13359 13360
spec 15 3220 1775
spec 13361 13295 13362
* 3220 1364
+ 12282 13364
* 4840 51
* 4840 3230
+ 13366 13367
= 13368 1
+ 3220 13364
+ 4840 13367
= 13371 13359
= 13367 1
* 1 13293
* 5 13374
* 5 11981
* 17 13376
= 13377 1
* 64 13293
spec 3236 13293 3238
* 59 13293
* 69 11981
* 1 11981
= 13382 13383
refl 13381
law 13385
subst 13384 59 64 3245 13386
= 1 13382
spec 84 13293 3255
subst 13388 13381 13375 13389 13386
subst 13378 13381 13379 13387 13390
subst 13378 13379 13295 13380 13391
* 17 1364
* 5 13393
* 112 3230
* 17 13395
= 13396 70
= 13395 1
* 1364 17
* 3230 1
* 5 326
= 13400 13401
spec 85 17 3237
spec 13402 17 13403
* 70 17
* 148 112
= 13406 1043
= 326 1043
spec 66 17 1775
spec 13408 1 13409
refl 13405
law 13411
subst 13407 70 1364 13410 13412
= 1 13406
spec 12222 1 12223
spec 3252 17 13415
subst 13414 13405 13393 13416 13412
subst 13398 13405 13399 13413 13417
subst 13398 13399 13374 13404 13418
refl 13394
law 13420
subst 13397 13393 13374 13419 13421
* 17 326
= 12303 13423
spec 3253 17 3254
spec 13424 1364 13425
subst 13373 13394 13375 13422 13426
subst 13373 13375 13295 13392 13427
refl 13370
law 13429
subst 13372 13364 13295 13428 13430
+ 1 13367
= 13368 13432
spec 53 3220 1775
refl 13365
law 13435
subst 13433 12282 3220 13434 13436
subst 13369 13370 13358 13431 13437
* 4840 304
+ 13366 12303
= 13439 13440
* 3052 8
+ 5500 12219
= 13442 13443
all 13444
spec 74 3220 1775
spec 13445 51 13446
spec 13441 1364 13447
subst 13357 13365 13358 13438 13448
subst 13357 13358 13310 13363 13449
refl 13354
law 13451
subst 13356 13348 13310 13450 13452
+ 1 13351
= 13352 13454
= 13350 1
* 51 51
* 51 1364
+ 13457 13458
* 51 3230
+ 13457 13460
= 13461 1
+ 51 13458
+ 51 13460
= 13464 304
spec 56 1364 1775
refl 13463
law 13467
subst 13465 13458 1364 13466 13468
+ 1 13460
= 13461 13470
spec 56 51 1775
refl 13459
law 13473
subst 13471 13457 51 13472 13474
subst 13462 13463 13304 13469 13475
* 51 304
+ 13457 55
= 13477 13478
spec 12769 51 12770
spec 13479 1364 13480
subst 13456 13459 13304 13476 13481
refl 13349
law 13483
subst 13455 13347 13304 13482 13484
subst 13353 13354 13311 13453 13485
* 13306 1
+ 55 12303
= 13487 13488
spec 11540 3220 11541
spec 13489 13304 13490
subst 13309 13349 13311 13486 13491
subst 13309 13311 13298 13346 13492
* 13303 474
* 13306 13287
= 13495 13487
= 13287 1
+ 1364 51
+ 1 3230
= 13323 13499
spec 15 1364 1775
spec 13500 51 13501
s 1364
+ 3230 51
= 1 13504
= 13504 1
+ 1364 0
s 13507
+ 3230 0
s 13509
= 13510 193
add0 1364
law 13512
refl 13508
law 13514
subst 13511 13507 1364 13513 13515
addS 1364 0
law 13517
subst 13506 13508 13503 13516 13518
refl 13498
law 13520
subst 13505 13498 13503 13519 13521
= 13287 193
refl 474
law 13524
subst 13523 70 1364 13410 13525
subst 13497 13503 13498 13522 13526
subst 13497 13498 13304 13502 13527
refl 13494
law 13529
subst 13496 474 13304 13528 13530
* 1 13287
= 13300 13532
= 13299 1
+ 3220 51
spec 13361 51 13362
s 3220
+ 4840 51
= 1 13538
= 13538 1
+ 3220 0
s 13541
+ 4840 0
s 13543
= 13544 193
add0 3220
law 13546
refl 13542
law 13548
subst 13545 13541 3220 13547 13549
addS 3220 0
law 13551
subst 13540 13542 13537 13550 13552
refl 13535
law 13554
subst 13539 13535 13537 13553 13555
= 13299 193
spec 13408 5 13409
refl 479
law 13559
subst 13557 69 3220 13558 13560
subst 13534 13537 13535 13556 13561
subst 13534 13535 13303 13536 13562
refl 480
law 13564
subst 13533 479 13303 13563 13565
subst 13302 13494 13305 13531 13566
subst 13302 13305 13298 13493 13567
subst 13301 480 13298 13568 13565
+ 13297 51
+ 3230 4840
+ 13312 13571
+ 13572 51
= 13573 1
+ 51 13296
+ 13295 13575
+ 13312 304
+ 51 13321
= 13577 13578
* 17 12003
+ 13580 8
+ 13580 1
+ 5 13582
= 13581 13583
all 13584
spec 34 13295 1775
spec 13585 51 13586
spec 13579 13296 13587
+ 13296 51
+ 13295 13589
+ 13571 51
+ 13312 13591
= 13592 13321
= 13591 1
+ 1364 13303
+ 3230 304
= 13596 13338
spec 13330 51 13331
spec 13597 3220 13598
+ 1364 13535
+ 3230 13538
= 13601 13323
refl 13600
law 13603
subst 13602 13535 13303 13536 13604
+ 13571 1
+ 3230 13359
= 13606 13607
+ 5490 5
+ 13609 1
= 13610 13326
all 13611
spec 23 1364 1775
spec 13612 3220 13613
spec 13608 51 13614
subst 13594 13600 13595 13605 13615
subst 13594 13595 13575 13599 13616
refl 13590
law 13618
subst 13593 13589 13575 13617 13619
+ 13572 1
+ 13312 13606
= 13621 13622
+ 13580 5
+ 13624 1
= 13625 13581
all 13626
spec 23 13295 1775
spec 13627 13296 13628
spec 13623 51 13629
subst 13574 13590 13576 13620 13630
subst 13574 13576 13298 13588 13631
s 13297
= 1 13573
+ 13297 0
s 13635
+ 13572 0
s 13637
= 13638 193
add0 13297
law 13640
refl 13636
law 13642
subst 13639 13635 13297 13641 13643
addS 13297 0
law 13645
subst 13574 13636 13633 13644 13646
refl 13570
law 13648
subst 13634 13570 13633 13647 13649
= 13291 193
= 13290 1
* 1 3220
+ 13653 5
+ 1 13654
* 17 13655
* 5 4840
+ 13657 17
+ 5 13658
* 112 13659
= 13660 1
* 17 13654
+ 70 13662
* 112 13658
+ 148 13664
= 13665 1
+ 1364 13662
+ 3230 13664
= 13668 13323
= 13664 1
* 17 13653
+ 13671 69
* 112 13657
+ 13673 421
= 13674 1
+ 13295 69
+ 13312 421
= 13677 13321
refl 13676
law 13679
subst 13678 69 3220 13558 13680
+ 1 421
= 13674 13682
= 13673 1
* 17 3220
* 1 13685
* 5 12665
= 13687 59
= 12665 1
* 3220 17
spec 13424 17 13425
* 69 17
= 12671 1043
refl 13692
law 13694
subst 13693 69 3220 13558 13695
= 1 12671
* 112 70
= 1220 13698
spec 12222 5 12223
spec 13699 17 13700
subst 13697 13692 13685 13701 13695
subst 13689 13692 13690 13696 13702
subst 13689 13690 13294 13691 13703
refl 13686
law 13705
subst 13688 13685 13294 13704 13706
* 1364 3220
spec 13402 3220 13403
* 70 3220
* 148 4840
= 13711 11980
refl 13710
law 13713
subst 13712 70 1364 13410 13714
= 1 13711
spec 3252 3220 13415
subst 13716 13710 13671 13717 13714
subst 13684 13710 13708 13715 13718
subst 13684 13708 13686 13709 13719
subst 13684 13686 13295 13707 13720
refl 13672
law 13722
subst 13683 13671 13295 13721 13723
subst 13675 13676 13310 13681 13724
+ 13657 1
* 112 13726
+ 13673 326
= 13727 13728
spec 12192 13653 12193
spec 13729 5 13730
subst 13670 13672 13310 13725 13731
refl 13667
law 13733
subst 13669 13662 13310 13732 13734
+ 1 13664
= 13665 13736
refl 13663
law 13738
subst 13737 70 1364 13410 13739
subst 13666 13667 13316 13735 13740
spec 12192 1 12193
spec 11388 13654 13742
subst 13661 13663 13316 13741 13743
subst 13661 13316 13297 13333 13744
= 13290 326
= 13289 1
+ 13654 1
+ 13658 5
= 13749 1
+ 13653 13
+ 13657 8
+ 5 13726
= 13752 13753
* 17 3052
+ 13755 8
+ 13755 1
+ 5 13757
= 13756 13758
all 13759
spec 34 13653 1775
spec 13760 1 13761
spec 13754 5 13762
+ 13653 8
+ 13657 18
= 13765 13726
refl 13764
law 13767
subst 13766 8 13 11578 13768
+ 13658 1
+ 13657 25
= 13770 13771
+ 13755 5
+ 13773 1
= 13774 13756
all 13775
spec 23 13653 1775
spec 13776 5 13777
spec 13772 1 13778
subst 13750 13764 13751 13769 13779
subst 13750 13751 13655 13763 13780
= 13289 13
= 13288 1
* 5 13304
* 17 13307
= 13785 1
+ 5 13653
spec 10711 13653 10712
* 5 1364
+ 11372 13789
* 17 3230
+ 11375 13791
= 13792 1
+ 5 13789
+ 17 13791
= 13795 25
= 13791 1
* 64 17
spec 3236 17 3238
* 59 17
* 69 112
= 13801 1043
refl 13800
law 13803
subst 13802 59 64 3245 13804
= 1 13801
spec 84 17 3255
subst 13806 13800 13789 13807 13804
subst 13797 13800 13798 13805 13808
subst 13797 13798 13653 13799 13809
refl 13794
law 13811
subst 13796 13789 13653 13810 13812
+ 1 13791
= 13792 13814
refl 13790
law 13816
subst 13815 11372 5 6077 13817
subst 13793 13794 13787 13813 13818
spec 11404 1364 11405
subst 13786 13790 13787 13819 13820
subst 13786 13787 13654 13788 13821
= 13288 70
refl 475
law 13824
subst 13823 474 13304 13528 13825
subst 13783 13784 13654 13822 13826
refl 476
law 13828
subst 13782 475 13654 13827 13829
subst 13747 13748 13655 13781 13830
refl 477
law 13832
subst 13746 476 13655 13831 13833
subst 13652 13656 13297 13745 13834
refl 478
law 13836
subst 13651 477 13297 13835 13837
subst 13292 13633 13570 13650 13838
subst 13292 13570 13298 13632 13839
subst 13292 13298 480 13569 13840
gen 13841
gen 13842
gen 13843
mp 484 13286 13844
intro 13845
* 8009 5
* 8633 1
s 13848
= 13847 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 58 267
imp 13857 89
all 13858
spec 9414 193 1775
spec 308 1 1775
mp 308 13860 13861
= 113 127
imp 13863 89
all 13864
imp 13865 89
imp 707 186
imp 9265 13867
spec 12946 17 12947
spec 13868 112 13869
+ 193 5
= 13871 17
spec 493 5 1775
+ 6 17
= 13874 1
+ 51 13
+ 168 5
= 1 13877
= 13877 1
+ 6324 5
= 13880 1
+ 51 18
= 13882 304
refl 12800
law 13884
subst 13883 8 13 11578 13885
+ 6324 1
+ 51 25
= 13887 13888
spec 13342 5 13343
spec 13889 1 13890
subst 13881 12800 13876 13886 13891
= 13877 13
= 168 1
+ 5 51
spec 10711 51 10712
= 1 6352
= 6352 1
+ 5 0
s 13899
= 6360 193
add0 5
law 13902
refl 13900
law 13904
subst 13901 13899 5 13903 13905
addS 5 0
law 13907
subst 13898 13900 6 13906 13908
refl 13895
law 13910
subst 13897 13895 6 13909 13911
subst 13894 13895 11536 13896 13912
refl 7
law 13914
subst 13893 6 11536 13913 13915
subst 13879 13340 13876 13892 13916
subst 13878 7 13876 13917 13915
+ 304 5
spec 13342 1 13343
spec 13341 5 13920
= 13874 42
= 6 1
+ 1 51
spec 15 1 1775
spec 14 51 13925
= 1 13895
= 13895 1
+ 1 0
s 13929
= 13900 193
add0 1
law 13932
refl 13930
law 13934
subst 13931 13929 1 13933 13935
addS 1 0
law 13937
subst 13928 13930 193 13936 13938
refl 13924
law 13940
subst 13927 13924 193 13939 13941
subst 13923 13924 304 13926 13942
refl 13871
law 13944
subst 13922 193 304 13943 13945
subst 13875 13919 13876 13921 13946
subst 13875 13876 7 13918 13947
subst 13875 7 17 1775 13948
mp 13872 13873 13949
intro 13950
mp 495 13870 13951
mp 13866 13952 1775
mp 10733 13862 13953
* 9560 5
s 13209
= 13955 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
* 8009 1
* 8008 8008
* 8008 13965
s 13966
= 13964 13967
imp 13968 89
all 13969
= 304 8008
imp 13971 89
all 13972
imp 13973 89
spec 419 452 1775
= 304 640
imp 13976 89
all 13977
imp 13978 89
imp 317 13979
imp 10895 13980
spec 324 168 1775
spec 13981 267 13982
mp 10891 13983 10926
mp 2959 13984 1775
mp 13974 13975 13985
* 635 762
s 13987
* 13988 5
s 13194
= 13989 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
* 633 17
* 633 9559
* 13998 13999
+ 14000 5
* 9560 14001
= 14002 13956
imp 14003 89
all 14004
imp 14005 89
* 371 8008
* 5719 14007
+ 14008 1
spec 13995 14009 1775
* 8009 14009
* 8633 14008
s 14012
= 14011 14013
spec 14004 14008 1775
= 14002 1
* 8009 14008
+ 14017 13964
* 9560 14000
+ 14019 13955
= 14020 1
+ 14017 13967
* 9559 9559
* 9559 14023
s 14024
+ 14019 14025
= 14026 1
* 585 14008
s 14028
+ 14017 14029
* 8571 14000
s 14031
+ 14019 14032
= 14033 1
+ 8009 585
* 14035 14008
s 14036
+ 9560 8571
* 14038 14000
s 14039
* 1 14000
s 14041
= 14040 14042
= 1 8662
= 8662 1
+ 371 168
* 14046 584
s 14047
+ 633 371
* 14049 591
s 14050
= 14051 1
+ 8008 585
s 14053
= 1 14038
+ 9560 1
+ 9559 1
s 14057
= 14056 14058
spec 11 8008 1775
spec 14059 585 14060
refl 14035
law 14062
subst 14055 14035 14054 14061 14063
= 14051 193
* 14049 1
+ 643 376
= 14066 14067
+ 635 5
* 14069 1
+ 10161 59
= 14070 14071
all 14072
spec 80 371 1775
spec 14073 168 14074
spec 14068 584 14075
refl 14048
law 14077
subst 14065 14047 14053 14076 14078
subst 14052 14054 14035 14064 14079
s 2466
= 8662 14081
+ 371 17
s 14083
= 1 14049
addS 371 17
law 14086
refl 14046
law 14088
subst 14085 14046 14084 14087 14089
= 635 193
+ 633 112
= 1 14092
refl 14083
law 14094
subst 14093 14083 127 1775 14095
refl 633
law 14097
subst 14091 127 14083 14096 14098
subst 11547 14084 14046 14090 14099
refl 8633
law 14101
subst 14082 633 14046 14100 14102
subst 14045 14048 14035 14080 14103
subst 14044 8633 14035 14104 14102
refl 14037
law 14106
subst 14043 14035 8633 14105 14107
+ 14017 14028
s 14109
+ 14019 14031
s 14111
= 14112 193
= 1 14039
* 14038 1
* 9560 1
* 8571 1
+ 14116 14117
= 14115 14118
+ 13988 5
* 14120 1
* 13988 1
+ 14122 59
= 14121 14123
all 14124
spec 80 8009 1775
spec 14125 585 14126
spec 14119 14008 14127
refl 14036
law 14129
subst 14114 14036 14109 14128 14130
refl 14110
law 14132
subst 14113 14109 14036 14131 14133
addS 14017 14028
law 14135
subst 14034 14110 14037 14134 14136
subst 14034 14037 14013 14108 14137
+ 14019 193
= 14026 14139
= 1 14031
= 14031 1
* 168 5719
* 584 14007
* 14143 14144
* 591 13999
* 1 14146
= 14147 14024
* 371 13998
= 1 14149
= 14149 1
* 168 5
* 371 14152
* 371 17
* 633 14154
= 14155 643
refl 14153
law 14157
subst 14156 14152 584 1775 14158
+ 13657 3230
+ 3220 14160
+ 5 14161
= 1 14155
= 14155 1
+ 5 3220
* 6326 14165
* 6382 11984
= 14167 1
+ 14165 14160
+ 11984 1
+ 17 13359
= 14170 14171
spec 11279 3220 11280
spec 14172 14160 14173
* 51 14165
* 112 14165
+ 14175 14176
* 51 11984
* 127 11984
+ 14178 14179
= 14180 1
+ 14165 14176
+ 11984 14179
= 14183 14170
= 14179 1
+ 3230 13657
+ 1 5490
= 13327 14187
spec 15 3230 1775
spec 14188 13657 14189
* 112 3220
+ 148 14191
* 127 4840
+ 146 14193
= 14194 1
+ 3230 14191
+ 5490 14193
= 14197 13327
= 14193 1
* 5 421
* 17 3085
= 14201 70
refl 14200
law 14203
subst 14202 421 4840 12372 14204
* 3230 17
spec 5511 17 5512
* 148 17
* 146 112
= 14209 1043
refl 14208
law 14211
subst 14210 148 3230 5518 14212
= 1 14209
spec 5524 17 5531
subst 14214 14208 14191 14215 14212
subst 14199 14208 14206 14213 14216
subst 14199 14206 14200 14207 14217
subst 14199 14200 13657 14205 14218
refl 14196
law 14220
subst 14198 14191 13657 14219 14221
+ 1 14193
= 14194 14223
refl 14192
law 14225
subst 14224 148 3230 5518 14226
subst 14195 14196 14186 14222 14227
* 127 25
+ 146 1413
= 14229 14230
* 267 8
+ 5525 1268
= 14232 14233
all 14234
spec 74 112 1775
spec 14235 5 14236
spec 14231 3220 14237
subst 14185 14192 14186 14228 14238
subst 14185 14186 14160 14190 14239
refl 14182
law 14241
subst 14184 14176 14160 14240 14242
+ 1 14179
= 14180 14244
= 14178 1
* 51 3220
+ 233 14247
+ 7028 12744
= 14249 1
+ 5 14247
+ 17 12744
= 14252 25
spec 56 3220 1775
refl 14251
law 14255
subst 14253 14247 3220 14254 14256
+ 1 12744
= 14249 14258
refl 14248
law 14260
subst 14259 233 5 12758 14261
subst 14250 14251 14165 14257 14262
spec 12765 3220 12771
subst 14246 14248 14165 14263 14264
refl 14177
law 14266
subst 14245 14175 14165 14265 14267
subst 14181 14182 14169 14243 14268
spec 12865 14165 12866
subst 14168 14177 14169 14269 14270
subst 14168 14169 14162 14174 14271
* 6326 14152
* 6382 14154
= 14274 12863
= 14154 1
* 6324 5
* 6326 17
= 14278 1
+ 233 69
+ 7028 421
= 14281 1
+ 5 69
+ 17 421
= 14284 25
refl 14283
law 14286
subst 14285 69 3220 13558 14287
= 14281 13682
refl 14280
law 14290
subst 14289 233 5 12758 14291
subst 14282 14283 14165 14288 14292
= 12845 12848
spec 11540 17 11541
spec 14294 5 14295
subst 14279 14280 14165 14293 14296
= 14154 1364
refl 14152
law 14299
subst 14298 168 6324 6372 14300
subst 14276 14277 14165 14297 14301
refl 14273
law 14303
subst 14275 14152 14165 14302 14304
* 1 14154
= 14155 14306
subst 14307 371 6326 12346 14158
subst 14164 14273 14166 14305 14308
subst 14164 14166 14162 14272 14309
subst 14163 14153 14162 14310 14158
+ 5 3230
* 6324 14312
+ 17 5490
* 6326 14314
= 14315 1
+ 3220 13657
+ 14312 14317
+ 4840 13755
+ 14314 14319
= 14320 1
+ 3230 14317
+ 5 14322
+ 5490 14319
+ 17 14324
= 14325 25
= 14324 1
+ 3220 14186
+ 5490 13755
+ 4840 14329
= 14330 13359
refl 14328
law 14332
subst 14331 14186 14160 14190 14333
+ 5490 13359
+ 4840 13327
= 14335 14336
+ 869 8
+ 869 1
+ 5 14339
= 14338 14340
all 14341
spec 34 3230 1775
spec 14342 3220 14343
spec 14337 13657 14344
subst 14327 14328 14161 14334 14345
refl 14323
law 14347
subst 14326 14322 14161 14346 14348
+ 14314 1
+ 17 13327
= 14350 14351
spec 11279 3230 11280
spec 14352 14317 14353
subst 14321 14323 14162 14349 14354
* 51 14312
* 17 14312
+ 14356 14357
* 51 14314
* 112 14314
+ 14359 14360
= 14361 1
+ 14312 14357
+ 14314 14360
= 14364 14350
= 14360 1
+ 69 13791
* 112 5490
+ 421 14368
= 14369 1
+ 3220 13791
+ 4840 14368
= 14372 13359
= 14368 1
* 3220 112
spec 13424 112 13425
* 421 127
= 14377 1636
refl 13801
law 14379
subst 14378 69 3220 13558 14380
= 1 14377
spec 13699 112 13700
subst 14382 13801 13791 14383 14380
subst 14374 13801 14375 14381 14384
subst 14374 14375 13657 14376 14385
refl 14371
law 14387
subst 14373 13791 13657 14386 14388
+ 1 14368
= 14369 14390
refl 14367
law 14392
subst 14391 69 3220 13558 14393
subst 14370 14371 14317 14389 14394
* 112 25
+ 421 326
= 14396 14397
spec 12192 5 12193
spec 14398 3230 14399
subst 14366 14367 14317 14395 14400
refl 14363
law 14402
subst 14365 14357 14317 14401 14403
+ 1 14360
= 14361 14405
= 14359 1
+ 233 13460
* 51 5490
+ 7028 14409
= 14410 1
+ 5 13460
+ 17 14409
= 14413 25
spec 56 3230 1775
refl 14412
law 14416
subst 14414 13460 3230 14415 14417
+ 1 14409
= 14410 14419
refl 14408
law 14421
subst 14420 233 5 12758 14422
subst 14411 14412 14312 14418 14423
spec 12765 3230 12771
subst 14407 14408 14312 14424 14425
refl 14358
law 14427
subst 14406 14356 14312 14426 14428
subst 14362 14363 14318 14404 14429
spec 14294 14312 14295
subst 14316 14358 14318 14430 14431
subst 14316 14318 14162 14355 14432
* 6324 5719
* 6326 13998
= 14435 12845
= 13998 1
* 6326 5
* 6382 17
= 14439 1
+ 233 148
+ 7028 146
= 14442 1
+ 5 148
+ 17 146
= 14445 25
refl 14444
law 14447
subst 14446 148 3230 5518 14448
+ 1 146
= 14442 14450
refl 14441
law 14452
subst 14451 233 5 12758 14453
subst 14443 14444 14312 14449 14454
spec 12865 5 12866
subst 14440 14441 14312 14455 14456
= 13998 1364
refl 5719
law 14459
subst 14458 371 6326 12346 14460
subst 14437 14438 14312 14457 14461
refl 14434
law 14463
subst 14436 5719 14312 14462 14464
* 1 13998
= 14149 14466
refl 14143
law 14468
subst 14467 168 6324 6372 14469
subst 14151 14434 14313 14465 14470
subst 14151 14313 14162 14433 14471
subst 14151 14162 14153 14311 14472
subst 14151 14153 8008 14159 14473
subst 14150 14143 8008 14474 14469
* 9559 1
= 14476 14024
= 1 14146
= 14146 1
* 584 371
* 14480 8008
* 591 633
* 14482 9559
* 1 9559
= 14483 14484
= 1756 2466
spec 66 584 1775
spec 14486 371 14487
refl 14481
law 14489
subst 14485 14480 8008 14488 14490
= 1 14483
* 14482 1
* 591 643
= 14493 14494
* 762 5
* 14496 1
* 762 59
= 14497 14498
all 14499
spec 86 584 1775
spec 14500 371 14501
spec 14495 8008 14502
subst 14492 14481 14144 14503 14490
subst 14479 14481 13965 14491 14504
refl 14144
law 14506
subst 14478 14144 13965 14505 14507
refl 13966
law 14509
subst 14477 13965 14144 14508 14510
subst 14148 8008 14143 14475 14511
* 13998 1
* 8571 14513
* 14149 1756
= 14514 14515
* 8617 59
* 640 1831
= 14517 14518
all 14519
* 6942 59
* 1016 70
= 14521 14522
all 14523
all 14524
spec 427 168 1775
spec 14525 584 14526
spec 14520 5719 14527
spec 14516 14007 14528
subst 14142 14145 13966 14512 14529
refl 14028
law 14531
subst 14141 14028 13966 14530 14532
refl 14022
law 14534
subst 14140 13966 14028 14533 14535
subst 14027 14030 14013 14138 14536
+ 14019 1
= 14020 14538
refl 14018
law 14540
subst 14539 13964 13967 1775 14541
subst 14021 14022 14013 14537 14542
+ 14000 1
* 9560 14544
+ 14019 14116
= 14545 14546
* 13988 8
+ 13989 14122
= 14548 14549
all 14550
spec 74 8009 1775
spec 14551 14008 14552
spec 14547 1 14553
subst 14016 14018 14013 14543 14554
mp 14014 14015 14555
intro 14556
mp 14006 14010 14557
intro 14558
mp 13997 1775 14559
intro 14560
gen 14561
mp 13970 13986 14562
intro 14563
dne 14564
mp 13963 1775 14565
intro 14566
gen 14567
mp 13859 13954 14568
intro 14569
dne 14570
mp 13856 1775 14571
intro 14572
gen 14573
mp 450 1775 14574
intro 14575
dne 14576
intro 14577
intro 14578
intro 14579
intro 14580
gen 14581
gen 14582
gen 14583
gen 14584
mp 473 13846 14585
intro 14586
* 3085 69
= 14588 1
* 112 83
* 112 69
* 127 14591
= 14592 1
* 112 3235
* 146 148
= 1 14595
spec 5524 70 5531
refl 423
law 14598
subst 14596 423 14594 14597 14599
= 14592 1413
= 14591 1
* 17 148
= 1 14603
= 14603 1
= 14603 70
refl 3235
law 14607
subst 14606 70 1364 13410 14608
subst 14605 13789 13653 13810 14609
subst 14604 3235 13653 14610 14608
* 17 64
= 14191 1
* 1 69
= 14200 59
refl 14614
law 14616
subst 14615 69 3220 13558 14617
* 1364 5
spec 13402 5 13403
* 70 5
= 14208 1364
refl 14621
law 14623
subst 14622 70 1364 13410 14624
= 1 14208
spec 3252 5 13415
subst 14626 14621 14612 14627 14624
subst 14613 14621 14619 14625 14628
subst 14613 14619 14614 14620 14629
subst 14613 14614 13653 14618 14630
= 14591 326
refl 83
law 14633
subst 14632 59 64 3245 14634
subst 14602 14612 13653 14631 14635
subst 14602 13653 3235 14611 14636
refl 14590
law 14638
subst 14601 83 3235 14637 14639
subst 14593 14594 423 14600 14640
spec 12680 59 12681
subst 14589 14590 423 14641 14642
gen 14643
gen 14644
gen 14645
gen 14646
mp 428 14587 14647
intro 14648
spec 410 1 1775
mp 317 14650 1775
* 168 1
* 17 13293
s 14653
= 14652 14654
imp 14655 89
all 14656
imp 14657 89
s 59
* 6 14659
= 14660 414
spec 14656 14659 1775
s 64
* 193 14663
* 1 1
* 1 14665
s 14666
= 14664 14667
subst 1607 5 193 1775 3592
* 6 5
s 14670
* 8250 14671
= 14672 1
+ 14665 14666
+ 14665 14674
+ 14665 14675
+ 1 14676
+ 1 14677
+ 1 14678
+ 51 14679
+ 51 14680
* 193 193
* 193 14682
s 14683
* 6 6
* 6 14685
s 14686
= 1 14687
= 14687 1
+ 14680 51
+ 412 413
+ 412 14691
+ 412 14692
+ 5 14693
+ 5 14694
+ 5 14695
+ 51 14696
+ 14697 51
= 14698 1
+ 14679 51
+ 51 14700
+ 14696 51
+ 51 14702
= 14703 304
= 14702 1
+ 51 14678
+ 1 14706
spec 12801 14678 12803
+ 14678 51
+ 1 14709
+ 14695 51
+ 5 14711
= 14712 8
= 14711 1
+ 51 14677
+ 1 14715
spec 12801 14677 12803
+ 14677 51
+ 1 14718
+ 14694 51
+ 5 14720
= 14721 8
= 14720 1
+ 51 14676
+ 1 14724
spec 12801 14676 12803
+ 14676 51
+ 1 14727
+ 14693 51
+ 5 14729
= 14730 8
= 14729 1
+ 51 14675
+ 14665 14733
+ 412 304
+ 412 1
+ 51 14736
= 14735 14737
+ 13293 8
+ 13293 1
+ 5 14740
= 14739 14741
all 14742
spec 34 14665 1775
spec 14743 51 14744
spec 14738 14675 14745
+ 14675 51
+ 14665 14747
+ 14692 51
+ 412 14749
= 14750 14736
= 14749 1
+ 51 14674
+ 14665 14753
spec 14738 14674 14745
+ 14674 51
+ 14665 14756
+ 14691 51
+ 412 14758
= 14759 14736
= 14758 1
+ 51 14666
+ 14665 14762
spec 14738 14666 14745
+ 14666 51
+ 14665 14765
+ 413 51
+ 412 14767
= 14768 14736
+ 413 1
+ 1 413
= 14770 14771
spec 15 14666 1775
spec 14772 51 14773
refl 14766
law 14775
subst 14769 14765 14762 14774 14776
+ 14691 1
+ 412 14770
= 14778 14779
+ 13293 5
+ 14781 1
= 14782 14739
all 14783
spec 23 14665 1775
spec 14784 14666 14785
spec 14780 51 14786
subst 14761 14766 14763 14777 14787
subst 14761 14763 14753 14764 14788
refl 14757
law 14790
subst 14760 14756 14753 14789 14791
+ 14692 1
+ 412 14778
= 14793 14794
spec 14784 14674 14785
spec 14795 51 14796
subst 14752 14757 14754 14792 14797
subst 14752 14754 14733 14755 14798
refl 14748
law 14800
subst 14751 14747 14733 14799 14801
+ 14693 1
+ 412 14793
= 14803 14804
spec 14784 14675 14785
spec 14805 51 14806
subst 14732 14748 14734 14802 14807
subst 14732 14734 14724 14746 14808
refl 14728
law 14810
subst 14731 14727 14724 14809 14811
+ 14694 1
+ 5 14803
= 14813 14814
spec 22 14676 11321
spec 14815 51 14816
subst 14723 14728 14725 14812 14817
subst 14723 14725 14715 14726 14818
refl 14719
law 14820
subst 14722 14718 14715 14819 14821
+ 14695 1
+ 5 14813
= 14823 14824
spec 22 14677 11321
spec 14825 51 14826
subst 14714 14719 14716 14822 14827
subst 14714 14716 14706 14717 14828
refl 14710
law 14830
subst 14713 14709 14706 14829 14831
+ 14696 1
+ 5 14823
= 14833 14834
spec 22 14678 11321
spec 14835 51 14836
subst 14705 14710 14707 14832 14837
subst 14705 14707 14680 14708 14838
refl 14701
law 14840
subst 14704 14700 14680 14839 14841
+ 14697 1
+ 51 14833
= 14843 14844
spec 13342 14679 13343
spec 14845 51 14846
subst 14699 14701 14681 14842 14847
s 14680
= 1 14698
+ 14680 0
s 14851
+ 14697 0
s 14853
= 14854 193
add0 14680
law 14856
refl 14852
law 14858
subst 14855 14851 14680 14857 14859
addS 14680 0
law 14861
subst 14699 14852 14849 14860 14862
refl 14690
law 14864
subst 14850 14690 14849 14863 14865
= 14687 193
= 14686 1
+ 1 14665
+ 1 14869
+ 51 14870
* 304 14871
+ 5 412
+ 5 14873
+ 51 14874
* 11536 14875
= 14876 1
+ 1 14675
+ 14871 14878
+ 5 14692
+ 14875 14880
= 14881 1
+ 14870 14878
+ 51 14883
+ 14874 14880
+ 51 14885
= 14886 304
= 14885 1
+ 14869 14878
+ 1 14889
+ 14873 14880
+ 5 14891
= 14892 8
= 14891 1
+ 14665 14878
+ 1 14895
+ 412 14880
+ 5 14897
= 14898 8
+ 412 8
+ 5 14736
= 14900 14901
spec 14743 1 14744
spec 14902 14675 14903
refl 14896
law 14905
subst 14899 14895 14677 14904 14906
+ 14873 1
= 14908 14901
spec 22 14665 11321
spec 14909 14878 14910
subst 14894 14896 14678 14907 14911
refl 14890
law 14913
subst 14893 14889 14678 14912 14914
+ 14874 1
+ 5 14908
= 14916 14917
spec 22 14869 11321
spec 14918 14878 14919
subst 14888 14890 14679 14915 14920
refl 14884
law 14922
subst 14887 14883 14679 14921 14923
+ 14875 1
+ 51 14916
= 14925 14926
spec 13342 14870 13343
spec 14927 14878 14928
subst 14882 14884 14680 14924 14929
* 51 14871
* 1 14871
+ 14931 14932
* 51 14875
* 5 14875
+ 14934 14935
= 14936 1
+ 14871 14932
+ 14875 14935
= 14939 14925
= 14935 1
* 1 14870
+ 52 14942
* 5 14874
+ 11372 14944
= 14945 1
+ 1 14942
+ 5 14944
= 14948 8
= 14944 1
* 1 14869
+ 14665 14951
* 5 14873
+ 412 14953
= 14954 14736
* 5 8
+ 412 59
= 14956 14957
spec 73 1 11425
spec 14958 14665 14959
refl 14952
law 14961
subst 14955 14951 14674 14960 14962
spec 14958 14869 14959
subst 14950 14952 14675 14963 14964
refl 14947
law 14966
subst 14949 14942 14675 14965 14967
+ 1 14944
= 14945 14969
refl 14943
law 14971
subst 14970 52 1 11433 14972
subst 14946 14947 14878 14968 14973
spec 11440 14870 11441
subst 14941 14943 14878 14974 14975
refl 14938
law 14977
subst 14940 14932 14878 14976 14978
+ 1 14935
= 14936 14980
= 14934 1
* 51 14870
+ 13457 14983
* 51 14874
+ 13457 14985
= 14986 1
+ 51 14983
+ 51 14985
= 14989 304
= 14985 1
* 51 14869
+ 55 14992
* 51 14873
+ 233 14994
= 14995 1
+ 1 14992
+ 5 14994
= 14998 8
= 14994 1
* 51 14665
+ 55 15001
* 51 412
+ 233 15003
= 15004 1
+ 1 15001
+ 5 15003
= 15007 8
spec 56 14665 1775
refl 15006
law 15010
subst 15008 15001 14665 15009 15011
+ 1 15003
= 15004 15013
refl 15002
law 15015
subst 15014 55 1 11911 15016
subst 15005 15006 14869 15012 15017
spec 12769 1 12770
spec 12768 14665 15019
subst 15000 15002 14869 15018 15020
refl 14997
law 15022
subst 14999 14992 14869 15021 15023
+ 1 14994
= 14995 15025
refl 14993
law 15027
subst 15026 55 1 11911 15028
subst 14996 14997 14870 15024 15029
spec 12768 14869 15019
subst 14991 14993 14870 15030 15031
refl 14988
law 15033
subst 14990 14983 14870 15032 15034
+ 1 14985
= 14986 15036
refl 14984
law 15038
subst 15037 13457 51 13472 15039
subst 14987 14988 14871 15035 15040
spec 13479 14870 13480
subst 14982 14984 14871 15041 15042
refl 14933
law 15044
subst 14981 14931 14871 15043 15045
subst 14937 14938 14879 14979 15046
spec 11540 1 11541
spec 11539 14871 15048
subst 14877 14933 14879 15047 15049
subst 14877 14879 14680 14930 15050
* 304 14682
* 11536 14685
= 15053 11537
= 14685 1
* 304 304
* 11536 11536
= 15057 1
+ 304 14869
spec 13341 14869 13920
* 1 304
+ 13477 15061
* 51 11536
* 5 11536
+ 15063 15064
= 15065 1
+ 304 15061
+ 11536 15064
= 15068 13340
= 15064 1
+ 52 14665
+ 11372 412
+ 1 412
= 15072 15073
refl 15071
law 15075
subst 15074 52 1 11433 15076
spec 11440 1 11441
subst 15070 15071 14869 15077 15078
refl 15067
law 15080
subst 15069 15061 14869 15079 15081
+ 1 15064
= 15065 15083
= 15063 1
+ 13457 233
= 15086 1
+ 51 55
+ 51 233
= 15089 304
refl 15088
law 15091
subst 15090 55 1 11911 15092
+ 1 233
= 15086 15094
refl 13478
law 15096
subst 15095 13457 51 13472 15097
subst 15087 15088 304 15093 15098
spec 13479 1 13480
subst 15085 13478 304 15099 15100
refl 15062
law 15102
subst 15084 13477 304 15101 15103
subst 15066 15067 15059 15082 15104
spec 11539 304 15048
subst 15058 15062 15059 15105 15106
subst 15058 15059 14871 15060 15107
* 304 193
* 11536 6
= 15110 11537
refl 15109
law 15112
subst 15111 193 304 13943 15113
* 1 6
= 14685 15115
refl 14682
law 15117
subst 15116 193 304 13943 15118
subst 15055 15109 15056 15114 15119
subst 15055 15056 14871 15108 15120
refl 15052
law 15122
subst 15054 14682 14871 15121 15123
* 1 14685
= 14686 15125
refl 14683
law 15127
subst 15126 193 304 13943 15128
subst 14868 15052 14872 15124 15129
subst 14868 14872 14680 15051 15130
refl 14684
law 15132
subst 14867 14683 14680 15131 15133
subst 14689 14849 14690 14866 15134
subst 14689 14690 14681 14848 15135
subst 14688 14684 14681 15136 15133
+ 51 304
+ 51 14869
* 15138 15139
+ 51 11536
+ 51 14873
* 15141 15142
= 15143 1
+ 1 14878
+ 51 15145
+ 15139 15146
+ 5 14880
+ 51 15148
+ 15142 15149
= 15150 1
+ 14869 15146
+ 51 15152
+ 14873 15149
+ 51 15154
= 15155 304
= 15154 1
+ 14665 15146
+ 1 15158
+ 412 15149
+ 5 15160
= 15161 8
= 15160 1
+ 14665 15145
+ 51 15164
+ 412 15148
+ 51 15166
= 15167 304
= 15166 1
spec 14902 14878 14903
subst 15169 14896 14678 14907 15170
refl 15165
law 15172
subst 15168 15164 14678 15171 15173
spec 14738 15145 14745
subst 15163 15165 14706 15174 15175
refl 15159
law 15177
subst 15162 15158 14706 15176 15178
spec 14909 15146 14910
subst 15157 15159 14707 15179 15180
subst 15157 14707 14680 14708 15181
refl 15153
law 15183
subst 15156 15152 14680 15182 15184
+ 15142 1
+ 51 14908
= 15186 15187
spec 13342 14869 13343
spec 15188 15146 15189
subst 15151 15153 14681 15185 15190
* 51 15139
* 304 15139
+ 15192 15193
* 51 15142
* 11536 15142
+ 15195 15196
= 15197 1
+ 15139 15193
+ 15142 15196
= 15200 15186
= 15196 1
+ 1 14674
+ 15139 15203
+ 5 14691
+ 15142 15205
= 15206 1
+ 14869 15203
+ 51 15208
+ 14873 15205
+ 51 15210
= 15211 304
= 15210 1
+ 14665 15203
+ 1 15214
+ 412 15205
+ 5 15216
= 15217 8
spec 14902 14674 14903
refl 15215
law 15220
subst 15218 15214 14878 15219 15221
spec 14909 15203 14910
subst 15213 15215 15145 15222 15223
refl 15209
law 15225
subst 15212 15208 15145 15224 15226
spec 15188 15203 15189
subst 15207 15209 15146 15227 15228
* 1 15139
+ 15192 15230
* 5 15142
+ 15195 15232
= 15233 1
+ 15139 15230
+ 15142 15232
= 15236 15186
= 15232 1
+ 52 14951
+ 11372 14953
= 15240 1
+ 1 14951
+ 5 14953
= 15243 8
refl 15242
law 15245
subst 15244 14951 14674 14960 15246
+ 1 14953
= 15240 15248
refl 15239
law 15250
subst 15249 52 1 11433 15251
subst 15241 15242 15203 15247 15252
spec 11440 14869 11441
subst 15238 15239 15203 15253 15254
refl 15235
law 15256
subst 15237 15230 15203 15255 15257
+ 1 15232
= 15233 15259
= 15195 1
+ 13457 14992
+ 13457 14994
= 15263 1
+ 51 14992
+ 51 14994
= 15266 304
refl 15265
law 15268
subst 15267 14992 14869 15021 15269
= 15263 15025
refl 15262
law 15272
subst 15271 13457 51 13472 15273
subst 15264 15265 15139 15270 15274
spec 13479 14869 13480
subst 15261 15262 15139 15275 15276
refl 15231
law 15278
subst 15260 15192 15139 15277 15279
subst 15234 15235 15204 15258 15280
spec 11539 15139 15048
subst 15202 15231 15204 15281 15282
subst 15202 15204 15146 15229 15283
refl 15199
law 15285
subst 15201 15193 15146 15284 15286
+ 1 15196
= 15197 15288
refl 15194
law 15290
subst 15289 15192 15139 15277 15291
subst 15198 15199 15147 15287 15292
* 15141 1
+ 55 11537
= 15294 15295
spec 11540 304 11541
spec 15296 15139 15297
subst 15144 15194 15147 15293 15298
subst 15144 15147 14681 15191 15299
* 193 1
s 15301
* 15138 15302
* 15141 14671
= 15304 15294
= 14671 1
+ 14869 51
+ 14873 51
= 15308 1
+ 51 14665
+ 1 15310
spec 12801 14665 12803
+ 14665 51
+ 1 15313
+ 412 51
+ 5 15315
= 15316 8
= 14736 15073
spec 15 14665 1775
spec 15318 51 15319
refl 15314
law 15321
subst 15317 15313 15310 15320 15322
spec 14909 51 14910
subst 15309 15314 15311 15323 15324
subst 15309 15311 15139 15312 15325
s 14869
= 1 15308
+ 14869 0
s 15329
+ 14873 0
s 15331
= 15332 193
add0 14869
law 15334
refl 15330
law 15336
subst 15333 15329 14869 15335 15337
addS 14869 0
law 15339
subst 15309 15330 15327 15338 15340
refl 15307
law 15342
subst 15328 15307 15327 15341 15343
= 14671 193
= 14670 1
* 304 1
* 11536 5
= 15348 1
+ 55 14665
+ 233 412
= 15351 15073
refl 15350
law 15353
subst 15352 55 1 11911 15354
spec 11539 1 15048
subst 15349 15350 14869 15355 15356
= 14670 64
refl 15301
law 15359
subst 15358 193 304 13943 15360
subst 15346 15347 14869 15357 15361
refl 15302
law 15363
subst 15345 15301 14869 15362 15364
subst 15306 15327 15307 15344 15365
subst 15306 15307 15139 15326 15366
refl 15303
law 15368
subst 15305 15302 15139 15367 15369
* 1 14671
= 14672 15371
s 193
= 8250 1
+ 304 51
+ 11536 51
= 15376 1
+ 51 13924
+ 51 13895
= 15379 304
refl 15378
law 15381
subst 15380 13924 304 13926 15382
spec 13341 51 13920
subst 15377 15378 15138 15383 15384
s 304
= 1 15376
+ 304 0
s 15388
+ 11536 0
s 15390
= 15391 193
add0 304
law 15393
refl 15389
law 15395
subst 15392 15388 304 15394 15396
addS 304 0
law 15398
subst 15377 15389 15386 15397 15399
refl 15375
law 15401
subst 15387 15375 15386 15400 15402
= 8250 193
refl 15373
law 15405
subst 15404 193 304 13943 15406
subst 15374 15386 15375 15403 15407
subst 15374 15375 15138 15385 15408
* 15373 15302
refl 15410
law 15411
subst 15372 15373 15138 15409 15412
subst 14673 15303 15140 15370 15413
subst 14673 15140 14681 15300 15414
subst 14673 14681 14684 15137 15415
subst 14668 193 5 14669 15416
mp 14661 14662 15417
intro 15418
mp 14658 1775 15419
intro 15420
gen 15421
mp 196 14651 15422
intro 15423
dne 15424
intro 15425
gen 15426
mp 420 14649 15427
intro 15428
spec 198 1 1775
spec 2953 1 2954
mp 317 15431 1775
subst 3476 1 0 1775 3496
mp 2951 15432 15433
intro 15434
mp 192 15430 15435
intro 15436
gen 15437
mp 411 15429 15438
intro 15439
imp 398 89
all 15441
= 9953 17
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 688 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
* 193 5
spec 388 15453 1775
spec 15452 17 15454
imp 696 89
all 15456
imp 15457 89
spec 15456 1 1775
imp 9960 696
* 453 1
+ 15461 5
= 15462 584
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 7736 15467
imp 15468 89
imp 15469 7745
all 15470
= 391 591
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 257 15476
imp 15477 89
= 591 259
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 257 15483
imp 15484 89
imp 15478 15485
all 15486
all 15487
spec 402 112 1775
spec 15488 17 15489
spec 15471 5 15490
spec 15460 1 15491
mp 398 15492 1775
mp 266 15459 15493
intro 15494
mp 15458 1775 15495
intro 15496
gen 15497
mp 15442 15455 15498
intro 15499
dne 15500
gen 15501
gen 15502
gen 15503
mp 409 15440 15504
intro 15505
mp 397 1775 10099
intro 15507
dne 15508
mp 257 1775 15509
mp 395 1775 1775
intro 15511
intro 15512
mp 397 1775 15513
intro 15514
dne 15515
spec 536 1 1775
= 1 10112
subst 15518 391 127 1775 10123
subst 4866 391 259 10124 15519
mp 260 15517 15520
intro 15521
mp 538 1775 15522
intro 15523
gen 15524
mp 394 15516 15525
intro 15526
dne 15527
mp 263 15510 15528
intro 15529
intro 15530
gen 15531
gen 15532
gen 15533
gen 15534
mp 403 15506 15535
intro 15536
= 377 168
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 375 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 387 15547
all 15548
= 7 168
imp 15550 89
all 15551
imp 15552 89
+ 14652 5
= 15554 0
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15553 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
ind 387
+ 58 0
= 15566 0
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 308 15571
imp 15572 89
spec 15562 0 1775
mp 308 1775 13861
* 193 0
+ 15576 0
= 15577 0
spec 15568 0 1775
* 6 0
+ 15580 0
= 15581 1
mul0 193
law 15583
add0 15576
law 15585
subst 15582 15576 0 15584 15586
mp 15578 15579 15587
intro 15588
mp 15570 15575 15589
intro 15590
mp 15573 15574 15591
intro 15592
mp 15564 15565 15593
+ 643 5
= 15595 371
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 12969 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
mp 381 1775 1775
intro 15606
intro 15607
mp 383 1775 15608
intro 15609
dne 15610
+ 10161 5
= 15612 633
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 13052 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
= 6 371
imp 15623 89
= 7948 633
imp 15625 89
all 15626
imp 15627 89
+ 643 168
= 15629 371
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15628 15634
imp 15635 89
spec 15620 6 1775
imp 13894 89
= 7953 5
imp 15639 89
all 15640
imp 15641 89
imp 15638 15642
imp 7135 15643
spec 210 6 1775
spec 15644 371 15645
mp 9286 15646 1775
mp 15624 15647 1775
mp 15628 1775 15648
+ 376 6
= 15650 168
spec 15631 1 1775
+ 640 168
= 15653 1
s 377
s 10145
= 15656 193
refl 15655
law 15658
subst 15657 377 17 1775 15659
addS 376 5
law 15661
subst 15654 15655 168 15660 15662
mp 15651 15652 15663
intro 15664
mp 15633 15649 15665
intro 15666
mp 15636 15637 15667
intro 15668
mp 15622 1775 15669
intro 15670
+ 643 0
= 15672 371
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 10895 15677
imp 15678 89
spec 15620 0 1775
spec 308 112 1775
mp 10895 1775 15681
* 371 193
+ 15683 0
= 15684 168
spec 15674 193 1775
+ 10588 0
= 15687 1
+ 376 371
= 10429 1
+ 64 1
+ 64 168
= 15691 15692
= 1 633
= 1 168
refl 6
law 15696
subst 15695 6 371 1775 15697
refl 371
law 15699
subst 15694 371 6 15698 15700
+ 58 6
refl 15702
law 15703
subst 15693 6 371 15701 15704
subst 15690 15650 168 15663 15705
mulS 371 1
law 15707
add0 15683
law 15709
subst 15688 15683 15689 15708 15710
subst 15688 15689 168 15706 15711
mp 15685 15686 15712
intro 15713
mp 15676 15682 15714
intro 15715
mp 15679 15680 15716
intro 15717
mp 15622 1775 15718
intro 15719
mp 15624 15671 15720
intro 15721
dne 15722
mp 15622 1775 15723
intro 15724
gen 15725
mp 380 15611 15726
intro 15727
dne 15728
intro 15729
mp 383 1775 10319
intro 15731
dne 15732
mp 375 15730 15733
mp 15605 1775 15734
intro 15735
gen 15736
mp 386 1775 15737
intro 15738
dne 15739
intro 15740
gen 15741
mp 15549 15594 15742
gen 15743
mp 389 15537 15744
intro 15745
= 8 371
imp 15747 89
all 15748
imp 15749 89
imp 15750 356
imp 317 15751
all 15752
imp 15753 360
imp 15754 89
imp 15755 89
imp 317 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 368 15761
all 15762
imp 216 89
all 15764
imp 15765 89
imp 15766 356
imp 317 15767
all 15768
imp 15769 200
imp 15770 89
imp 15771 89
imp 317 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
ind 368
= 59 168
imp 15779 89
all 15780
imp 15781 89
imp 15766 15782
imp 317 15783
all 15784
imp 102 89
imp 15785 15786
imp 15787 89
imp 15788 89
imp 308 15789
imp 15790 89
spec 15775 193 1775
= 304 0
imp 15793 89
all 15794
imp 15795 89
spec 181 0 1775
spec 3009 1 3010
spec 3008 0 15798
mp 317 15799 1775
mp 15766 15800 1775
mp 15796 15797 15801
intro 15802
dne 15803
intro 15804
intro 15805
gen 15806
mp 15785 1775 15807
mp 102 15808 9935
intro 15809
mp 15788 15575 15810
intro 15811
mp 15791 15792 15812
intro 15813
mp 15777 15778 15814
= 8 633
imp 15816 89
all 15817
imp 15818 89
imp 15819 356
imp 317 15820
all 15821
imp 707 89
imp 15822 15823
imp 15824 89
imp 15825 89
imp 317 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
* 5 168
= 304 15832
imp 15833 89
all 15834
imp 15835 89
* 17 371
= 59 15837
imp 15838 89
all 15839
imp 15840 89
imp 15750 15841
imp 317 15842
all 15843
= 113 15832
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15844 15849
imp 15850 89
imp 15851 89
imp 15836 15852
imp 15853 89
spec 15829 15115 1775
= 304 168
imp 15856 89
all 15857
imp 15858 89
spec 323 6 3594
mp 317 15860 1775
spec 308 5 1775
mp 15859 15861 15862
mp 15836 1775 15863
imp 15695 89
= 70 112
imp 15866 89
all 15867
imp 15868 89
= 70 148
imp 15870 89
all 15871
imp 15872 89
imp 15869 15873
spec 337 1 1775
spec 336 5 15875
spec 15874 168 15876
imp 436 488
imp 317 15878
spec 15879 1 1775
mp 317 15880 1775
spec 339 17 13175
spec 209 168 10685
mp 15750 15883 1775
mp 15865 15884 1775
mp 375 15882 15885
mp 352 15881 15886
mp 356 15877 15887
mp 15841 1775 15888
intro 15889
= 64 15832
spec 15839 5 1775
= 1364 15837
subst 3476 1 168 1775 3496
* 1 371
= 376 15895
spec 66 168 1775
spec 15896 5 15897
subst 15893 168 1 15894 15898
mp 15891 15892 15899
intro 15900
mp 15841 1775 15901
intro 15902
mp 15865 15890 15903
intro 15904
dne 15905
intro 15906
intro 15907
gen 15908
mp 15844 1775 15909
= 8 15832
imp 15911 89
all 15912
imp 15913 89
spec 9088 1 9089
spec 10840 15115 15915
mp 121 15916 1775
spec 347 1 1775
spec 346 6 15918
mp 15859 15919 15862
mp 15914 15917 15920
mp 15848 15910 15921
intro 15922
mp 15851 15864 15923
intro 15924
mp 15854 15855 15925
intro 15926
intro 15927
mp 121 1775 1775
intro 15929
intro 15930
mp 361 1775 15931
intro 15932
dne 15933
mp 121 15928 15934
intro 15935
mp 359 1775 1775
intro 15937
intro 15938
mp 361 1775 15939
intro 15940
dne 15941
mp 359 15936 15942
intro 15943
mp 362 1775 1775
intro 15945
intro 15946
mp 364 1775 15947
intro 15948
dne 15949
mp 362 15944 15950
intro 15951
mp 364 1775 9243
intro 15953
dne 15954
mp 317 15952 15955
intro 15956
mp 365 15957 1775
mp 15831 1775 15958
intro 15959
gen 15960
mp 367 1775 15961
intro 15962
dne 15963
intro 15964
gen 15965
mp 15763 15815 15966
gen 15967
mp 370 15746 15968
intro 15969
+ 11375 1
= 15971 69
imp 15972 89
all 15973
imp 15974 89
= 25 11375
imp 15976 89
all 15977
imp 15978 89
= 113 12179
imp 15980 89
all 15981
imp 15982 89
+ 12179 1
= 15984 5
imp 15985 89
all 15986
imp 15987 89
imp 15988 121
imp 15983 15989
spec 10841 11372 10842
spec 15990 59 15991
= 5 11372
spec 10692 11372 10693
= 1 11375
refl 11372
law 15996
subst 15995 11372 5 6077 15997
mp 15993 15994 15998
mp 15979 15992 15999
= 15984 148
imp 16001 89
all 16002
imp 16003 89
imp 317 16004
imp 12991 16005
= 147 4855
imp 16007 89
all 16008
imp 16009 89
imp 108 16010
imp 10887 16011
all 16012
+ 5537 1
= 16014 148
imp 16015 89
all 16016
imp 16017 89
imp 108 16018
imp 3910 16019
all 16020
all 16021
spec 157 5 1775
spec 16022 5 16023
spec 16013 51 16024
spec 16006 1 16025
mp 9278 16026 9280
mp 317 16027 1775
mp 15975 16000 16028
intro 16029
gen 16030
gen 16031
mp 348 15970 16032
intro 16033
+ 6352 1
= 16035 13895
imp 16036 89
all 16037
imp 16038 89
= 6406 18
imp 16040 89
all 16041
imp 16042 89
imp 16043 1314
all 16044
spec 166 5 1775
spec 16045 1 16046
spec 164 51 16047
= 169 13895
imp 16049 89
all 16050
imp 16051 89
= 16035 168
imp 16053 89
all 16054
imp 16055 89
+ 6357 1
= 16057 371
imp 16058 89
all 16059
imp 16060 89
= 16057 5
imp 16062 89
all 16063
imp 16064 89
imp 7135 16065
imp 16061 16066
+ 6394 1
= 16068 17
imp 16069 89
all 16070
imp 16071 89
= 16068 5
imp 16073 89
all 16074
imp 16075 89
imp 108 16076
imp 16072 16077
all 16078
spec 125 13895 1775
spec 16079 6 16080
spec 16067 13924 16081
= 13895 6
imp 13898 16065
spec 110 13895 1775
spec 16084 6 16085
subst 15695 6 11536 13913 15697
subst 13898 11536 6 16087 13896
mp 16083 16086 16088
mp 16056 16082 16089
= 7 13895
imp 16091 89
all 16092
imp 16093 89
= 737 168
imp 16095 89
all 16096
imp 16097 89
imp 186 7135
imp 16098 16099
spec 7148 193 7149
spec 16100 13924 16101
mp 173 16102 1775
= 193 13924
imp 13923 186
spec 110 193 1775
spec 16105 13924 16106
subst 13927 13924 304 13926 13941
subst 13923 304 13924 16108 13943
mp 16104 16107 16109
mp 16094 16103 16110
mp 16052 16090 16111
mp 16039 16048 16112
intro 16113
gen 16114
gen 16115
mp 341 16034 16116
intro 16117
= 1413 421
imp 16119 89
all 16120
imp 16121 89
* 112 64
= 16123 69
spec 16120 64 1775
* 127 3220
= 16126 1
* 326 5
* 4855 17
= 16129 1364
refl 16128
law 16131
subst 16130 326 17 1775 16132
= 1 16129
spec 6274 5 6275
subst 16134 16128 16123 16135 16132
subst 16127 16128 69 16133 16136
mp 16124 16125 16137
intro 16138
mp 16122 1775 16139
intro 16140
gen 16141
mp 329 1775 16142
intro 16143
dne 16144
intro 16145
gen 16146
gen 16147
gen 16148
mp 338 16118 16149
intro 16150
+ 13457 1
= 16152 69
imp 16153 89
all 16154
imp 16155 89
= 304 13457
imp 16157 89
all 16158
imp 16159 89
= 16152 5
imp 16161 89
all 16162
imp 16163 89
imp 16164 317
imp 16160 16165
spec 3009 13457 3010
spec 16166 59 16167
= 51 13457
= 51 1
imp 16170 317
spec 110 51 1775
spec 16171 13457 16172
= 1 13457
refl 13457
law 16175
subst 16174 13457 51 13472 16176
mp 16169 16173 16177
mp 16160 16168 16178
= 16152 148
imp 16180 89
all 16181
imp 16182 89
imp 317 16183
imp 565 16184
= 10906 4855
imp 16186 89
all 16187
imp 16188 89
imp 108 16189
imp 432 16190
all 16191
spec 10921 5 10922
spec 16192 51 16193
spec 16185 1 16194
mp 313 16195 1775
mp 317 16196 1775
mp 16156 16179 16197
intro 16198
intro 16199
gen 16200
gen 16201
mp 325 16151 16202
intro 16203
imp 97 308
spec 175 0 1775
spec 16205 1 16206
mp 97 16207 12951
gen 16208
mp 309 16204 16209
intro 16210
= 51 240
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 238 16216
imp 16217 89
= 51 259
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 257 16223
imp 16224 89
s 3224
+ 16226 1
= 16227 273
imp 16228 89
all 16229
imp 16230 89
+ 278 3224
= 51 16232
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 16231 16237
imp 16238 89
imp 16225 16239
imp 251 16240
all 16241
all 16242
imp 16218 89
imp 16243 16244
imp 16245 89
imp 16246 89
imp 16218 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
spec 300 51 1775
s 13457
= 232 16254
imp 16255 89
all 16256
imp 16257 89
* 1 16254
+ 16259 51
= 51 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
* 168 51
s 16268
= 7 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 5
= 51 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
s 3230
+ 16283 1
* 271 51
s 16285
= 16284 16286
imp 16287 89
all 16288
imp 16289 89
* 1 16286
+ 16291 3230
= 51 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16290 16297
imp 16298 89
imp 16282 16299
imp 251 16300
all 16301
all 16302
imp 16267 89
imp 16303 16304
imp 16305 89
imp 16306 89
imp 16267 16307
imp 16308 89
spec 16250 51 1775
+ 231 0
= 16311 16254
spec 16256 0 1775
= 16311 1
+ 51 51
= 1 16254
= 16254 1
= 1 16315
= 16315 1
+ 51 0
s 16320
= 16321 193
add0 51
law 16323
refl 16321
law 16325
subst 16322 16320 51 16324 16326
addS 51 0
law 16328
subst 16319 16321 231 16327 16329
refl 16315
law 16331
subst 16318 16315 231 16330 16332
= 16254 193
refl 16254
law 16335
subst 16334 13457 51 13472 16336
subst 16317 231 16315 16333 16337
subst 16316 16254 16315 16338 16336
+ 16315 0
add0 16315
law 16341
= 16311 13929
refl 16311
law 16344
subst 16343 231 16315 16333 16345
subst 16314 16340 16315 16342 16346
subst 16314 16315 16254 16339 16347
mp 16312 16313 16348
intro 16349
mp 16258 1775 16350
* 0 16254
+ 16352 51
= 51 16353
spec 16262 0 1775
= 1 16353
= 16353 1
+ 0 51
spec 3 51 1775
= 16353 13924
= 16352 1
* 0 16315
spec 49 16315 1775
= 16352 48
refl 16352
law 16365
subst 16364 16254 16315 16338 16366
subst 16361 16362 0 16363 16367
refl 16353
law 16369
subst 16360 16352 0 16368 16370
subst 16357 16358 51 16359 16371
subst 16356 16353 51 16372 16370
mp 16354 16355 16373
intro 16374
mp 16264 16351 16375
intro 16376
mp 16267 1775 16377
mp 16303 1775 9342
mp 16267 16379 16377
intro 16380
mp 16306 16378 16381
intro 16382
mp 16309 16310 16383
intro 16384
mp 16252 16253 16385
intro 16386
gen 16387
mp 303 16211 16388
intro 16389
imp 117 89
= 221 220
= 220 5474
= 17 112
imp 16393 16394
imp 13866 16395
= 5474 221
imp 16397 1595
imp 1314 16398
all 16399
spec 226 5 1775
spec 16400 17 16401
spec 16396 1 16402
imp 15823 436
spec 206 17 1775
spec 16404 5 16405
mp 16391 16406 1775
mp 447 16403 16407
* 112 6
= 1 16409
refl 220
law 16411
subst 16410 220 221 1775 16412
mp 16392 16408 16413
subst 1607 5 17 16414 3592
mp 37 1775 16415
intro 16416
= 5474 220
imp 16418 6820
imp 132 16419
* 127 193
= 16421 221
imp 16422 3750
imp 4152 16423
all 16424
spec 226 17 1775
spec 16425 5 16426
spec 16420 1 16427
mp 117 16428 1775
mp 222 16429 1775
mp 37 1775 16430
intro 16431
mp 16391 16417 16432
intro 16433
dne 16434
intro 16435
gen 16436
gen 16437
gen 16438
mp 230 16390 16439
intro 16440
= 15115 0
= 127 128
= 1 11550
refl 6110
law 16445
subst 16444 6110 112 12336 16446
subst 16443 0 1 15433 16447
subst 3882 113 17 1775 16448
intro 16449
= 15691 0
= 12016 0
imp 16452 191
spec 218 64 1775
spec 16453 1 16454
+ 3220 5
= 16456 1
= 1 15832
mulS 1 5
law 16459
refl 15115
law 16461
subst 16458 15115 15691 16460 16462
subst 16457 15115 0 1775 16463
mp 16451 16455 16464
mp 191 16450 16465
intro 16466
+ 16409 15115
+ 16409 0
= 16468 16469
+ 1 15832
= 16471 13929
= 15832 0
imp 16472 16473
+ 1 15837
= 16475 13
= 15837 5
imp 16476 16477
all 16478
spec 46 15115 1775
spec 16479 0 16480
spec 16474 16409 16481
* 127 168
+ 16483 15832
= 16484 1
* 113 6
* 2562 168
= 16487 1
* 17 6
* 112 168
= 16490 1
+ 16483 0
= 1 16492
add0 16409
law 16494
refl 16469
law 16496
subst 16493 16469 16409 16495 16497
= 1 16483
refl 16409
law 16500
subst 16499 16409 16489 1775 16501
subst 16491 16409 16469 16498 16502
* 1 168
= 16487 16504
refl 16486
law 16506
subst 16505 113 17 1775 16507
subst 16488 16489 16469 16503 16508
+ 3230 112
+ 64 16510
+ 1 16511
= 1 16487
* 6353 11536
* 1776 6324
= 16515 1
+ 1 64
+ 16517 16510
+ 14165 1
+ 5 12016
= 16519 16520
spec 22 64 11321
spec 16521 16510 16522
* 1 11536
* 112 11536
+ 16524 16525
* 5 6324
* 127 6324
+ 16527 16528
= 16529 1
+ 16517 16525
+ 14165 16528
= 16532 16519
= 16528 1
+ 112 3230
spec 11766 3230 11767
+ 12179 148
* 127 51
+ 16538 146
= 16539 1
+ 112 148
+ 127 146
= 16542 128
refl 16541
law 16544
subst 16543 148 3230 5518 16545
= 16539 14450
spec 53 112 1775
refl 16537
law 16549
subst 16547 12179 112 16548 16550
subst 16540 16541 16535 16546 16551
* 127 304
+ 16538 1413
= 16553 16554
spec 14235 51 14236
spec 16555 5 16556
subst 16534 16537 16535 16552 16557
subst 16534 16535 16510 16536 16558
refl 16531
law 16560
subst 16533 16525 16510 16559 16561
+ 1 16528
= 16529 16563
= 16527 1
+ 52 64
+ 11372 3220
+ 1 3220
= 16567 16568
refl 16566
law 16570
subst 16569 52 1 11433 16571
spec 11440 5 11441
subst 16565 16566 16517 16572 16573
refl 16526
law 16575
subst 16564 16524 16517 16574 16576
subst 16530 16531 16518 16562 16577
* 1776 1
+ 59 1413
= 16579 16580
spec 79 112 11451
spec 16581 11536 16582
subst 16516 16526 16518 16578 16583
subst 16516 16518 16512 16523 16584
* 6353 6
* 1776 168
= 16587 16579
refl 16586
law 16589
subst 16588 6 11536 13913 16590
spec 11766 1 11767
subst 16505 113 6353 16592 16507
subst 16488 16586 16514 16591 16593
subst 16488 16514 16512 16585 16594
subst 16513 16486 16512 16595 16507
+ 16510 16517
+ 5490 127
+ 16598 14165
= 16599 1
+ 64 112
+ 1 16601
+ 3230 16602
+ 3220 127
+ 5 16604
+ 5490 16605
= 16606 1
+ 3230 16601
+ 1 16608
+ 5490 16604
+ 5 16610
= 16611 8
+ 5490 12016
+ 3220 13327
= 16613 16614
spec 14342 64 14343
spec 16615 112 16616
refl 16609
law 16618
subst 16612 16608 16511 16617 16619
spec 14342 1 14343
spec 13329 16601 16621
subst 16607 16609 16512 16620 16622
+ 112 16517
+ 3230 16624
+ 127 14165
+ 5490 16626
= 16627 13327
= 16626 1
+ 112 64
+ 1 16630
+ 127 3220
+ 5 16632
= 16633 8
spec 11766 64 11767
refl 16631
law 16636
subst 16634 16630 16601 16635 16637
spec 6389 64 11786
subst 16629 16631 16602 16638 16639
refl 16625
law 16641
subst 16628 16624 16602 16640 16642
+ 16598 1
+ 5490 128
= 16644 16645
+ 869 5
+ 16647 1
= 16648 14338
all 16649
spec 23 3230 1775
spec 16650 112 16651
spec 16646 16517 16652
subst 16600 16625 16603 16643 16653
subst 16600 16603 16512 16623 16654
+ 16510 15115
+ 16598 15832
= 16657 16644
= 15832 1
= 15832 59
subst 16660 6 11536 13913 16462
subst 16659 16524 16517 16574 16661
refl 16656
law 16663
subst 16658 15115 16517 16662 16664
= 16484 16471
= 16483 1
= 16483 1413
subst 16668 6 11536 13913 16501
subst 16667 16525 16510 16559 16669
refl 16468
law 16671
subst 16666 16409 16510 16670 16672
subst 16485 16656 16597 16665 16673
subst 16485 16597 16512 16655 16674
subst 16485 16512 16486 16596 16675
subst 16485 16486 16469 16509 16676
mp 16470 16482 16677
mp 16442 16467 16678
mp 6820 1775 16679
intro 16680
gen 16681
mp 116 1775 16682
intro 16683
dne 16684
intro 16685
intro 16686
gen 16687
gen 16688
gen 16689
mp 227 16441 16690
intro 16691
+ 5 193
= 16693 0
= 193 0
imp 16694 16695
imp 217 16696
all 16697
= 13929 0
imp 16699 1453
ind 217
intro 3034
mp 16700 16701 16702
= 9 0
nz 8
law 16705
s 18
= 16707 1
+ 17 6
= 1 16709
addS 5 1
law 16711
refl 16693
law 16713
subst 16710 16693 9 16712 16714
subst 16708 16693 0 1775 16715
mp 16704 16706 16716
intro 16717
dne 16718
intro 16719
intro 16720
gen 16721
mp 16698 16703 16722
gen 16723
mp 219 16692 16724
intro 16725
spec 7148 1 7149
spec 12945 5 16727
spec 8231 1 8232
mp 108 16729 1775
mp 187 16730 1775
mp 186 16728 16731
mp 204 16732 1775
mp 9323 9324 16733
intro 16734
dne 16735
intro 16736
intro 16737
gen 16738
gen 16739
mp 215 16726 16740
intro 16741
mp 192 15430 1775
= 634 112
imp 16744 89
all 16745
imp 16746 89
spec 16745 1 1775
+ 633 5
= 16749 1
= 1 133
refl 135
law 16752
subst 16751 135 17 1775 16753
subst 6822 17 135 16754 6830
= 16749 128
+ 51 6353
+ 112 193
+ 127 6
= 1 16759
= 16759 1
+ 127 11536
= 16762 1
+ 51 2562
= 16764 304
refl 6385
law 16766
subst 16765 113 6353 16592 16767
+ 127 304
+ 51 128
= 16769 16770
spec 11778 51 11779
spec 16771 1 16772
subst 16763 6385 16757 16768 16773
= 16759 128
refl 16758
law 16776
subst 16775 193 304 13943 16777
subst 16761 6384 16757 16774 16778
subst 16760 16758 16757 16779 16777
+ 6326 1
+ 6382 5
= 16782 1
+ 6382 1
= 16784 16770
spec 13342 112 13343
spec 16785 1 16786
subst 16783 6385 16757 16768 16787
= 16749 13
refl 737
law 16790
subst 16789 371 6326 12346 16791
subst 16750 16781 16757 16788 16792
subst 16750 16757 16758 16780 16793
subst 16756 193 5 14669 16794
subst 16750 135 17 16755 16795
mp 12940 16748 16796
intro 16797
mp 16747 1775 16798
intro 16799
gen 16800
mp 196 16743 16801
intro 16802
dne 16803
mp 12943 1775 16804
intro 16805
= 112 113
subst 16807 0 1 15433 6116
subst 7431 25 5 1775 16808
mp 37 1775 16809
intro 16810
dne 16811
mp 12943 1775 16812
intro 16813
mp 192 16806 16814
intro 16815
dne 16816
mp 12943 1775 16817
intro 16818
gen 16819
mp 107 1775 16820
intro 16821
dne 16822
intro 16823
intro 16824
gen 16825
gen 16826
mp 211 16742 16827
intro 16828
imp 186 89
= 8 168
imp 16831 89
all 16832
imp 16833 89
imp 16830 16834
all 16835
imp 206 16836
all 16837
imp 97 89
imp 16839 15766
all 16840
ind 206
mp 97 1775 12951
intro 16843
dne 16844
intro 16845
gen 16846
mp 16841 16842 16847
= 25 371
imp 16849 89
all 16850
imp 16851 89
spec 175 1 1775
spec 174 17 16853
spec 16404 1 1775
= 634 6
imp 16856 89
all 16857
imp 16858 89
imp 707 16859
spec 175 17 1775
spec 16860 1 16861
mp 121 16862 1775
subst 7145 193 5 14669 16863
mp 12943 1775 16864
intro 16865
mp 360 16855 16866
mp 352 16854 16867
subst 15819 193 5 14669 16868
mp 16852 1775 16869
intro 16870
gen 16871
mp 196 16743 16872
intro 16873
dne 16874
mp 16834 1775 16875
intro 16876
spec 97 6 1775
subst 15750 0 1 15433 16878
mp 16834 1775 16879
intro 16880
mp 192 16877 16881
intro 16882
dne 16883
intro 16884
gen 16885
intro 16886
gen 16887
mp 16838 16848 16888
mp 207 16829 16889
intro 16890
imp 16695 89
= 6 193
imp 16893 89
all 16894
imp 16895 89
imp 16892 16896
imp 198 16897
all 16898
= 0 193
imp 16900 89
all 16901
imp 16902 89
imp 1466 16903
ind 198
dne 4432
intro 16906
mp 16904 16905 16907
= 193 193
spec 16894 1 1775
refl 193
law 16911
mp 16909 16910 16912
intro 16913
intro 16914
intro 16915
gen 16916
mp 16899 16908 16917
mp 199 16891 16918
intro 16919
mp 186 16728 1775
spec 110 1 1775
spec 109 5 16922
subst 1607 5 1 1775 3592
mp 3476 16923 16924
mp 204 16921 16925
mp 9323 9324 16926
intro 16927
intro 16928
gen 16929
gen 16930
mp 190 16920 16931
intro 16932
nz 1
law 16934
= 16693 13899
+ 1 6
= 16937 13929
= 6 0
imp 16938 16939
+ 1 168
= 16941 13
= 168 5
imp 16942 16943
all 16944
spec 46 193 1775
spec 16945 0 16946
spec 16940 5 16947
= 16709 1
= 1 6109
refl 13899
law 16951
subst 16950 13899 5 13903 16952
subst 13879 5 13899 16953 1775
+ 17 11536
= 16955 1
+ 17 304
= 16957 13888
spec 11620 51 11621
spec 16958 1 16959
subst 16956 12800 13876 13886 16960
= 16709 25
subst 16962 193 304 13943 16714
subst 16949 12799 13876 16961 16963
subst 16949 13876 7 13918 16964
subst 16949 7 13899 16954 16965
mp 16936 16948 16966
mp 16695 16935 16967
mp 89 1775 16968
intro 16969
gen 16970
mp 179 1775 16971
intro 16972
dne 16973
intro 16974
gen 16975
mp 182 16933 16976
intro 16977
spec 16096 1 1775
+ 371 5
= 16980 193
= 1 135
refl 25
law 16983
subst 16982 25 5 1775 16984
subst 1607 5 25 16985 3592
= 16980 1
+ 51 42
s 25
s 135
= 1 16990
= 16990 1
+ 42 51
+ 5 112
+ 16994 51
= 16995 1
+ 1 6324
spec 12801 17 12803
+ 1 6352
+ 5 6357
= 17000 8
refl 16999
law 17002
subst 17001 6352 6324 6356 17003
+ 16994 1
= 17005 11618
spec 22 17 11321
spec 17006 51 17007
subst 16996 16999 16997 17004 17008
subst 16996 16997 16988 16998 17009
s 42
= 1 16995
+ 42 0
s 17013
+ 16994 0
s 17015
= 17016 193
add0 42
law 17018
refl 17014
law 17020
subst 17017 17013 42 17019 17021
addS 42 0
law 17023
subst 16996 17014 17011 17022 17024
refl 16993
law 17026
subst 17012 16993 17011 17025 17027
= 16990 193
spec 6354 1 6355
refl 16989
law 17031
subst 17029 25 42 17030 17032
subst 16992 17011 16993 17028 17033
subst 16992 16993 16988 17010 17034
subst 16991 16989 16988 17035 17032
+ 6326 5
= 17037 1
+ 51 135
= 17039 304
refl 13888
law 17041
subst 17040 25 42 17030 17042
= 16781 6385
spec 13342 17 13343
spec 17044 1 17045
subst 17038 13888 16988 17043 17046
= 16980 13
refl 169
law 17049
subst 17048 168 6324 6372 17050
subst 16987 13887 16988 17047 17051
subst 16987 16988 16989 17036 17052
subst 16981 25 5 16986 17053
mp 170 16979 17054
intro 17055
mp 16098 1775 17056
intro 17057
gen 17058
mp 107 1775 17059
intro 17060
dne 17061
intro 17062
gen 17063
gen 17064
mp 176 16978 17065
intro 17066
spec 130 1 1775
+ 113 5
= 17069 18
= 6406 113
= 2562 112
imp 17071 17072
= 8787 8
= 8786 5
imp 17074 17075
all 17076
spec 40 113 1775
spec 17077 17 17078
spec 17073 5 17079
+ 2562 17
= 17081 1
+ 1 16994
+ 133 5
= 1 17084
= 17084 1
+ 6319 5
= 17087 1
+ 5 6353
spec 32 112 11636
+ 17 2562
= 17091 25
refl 11618
law 17093
subst 17092 113 6353 16592 17094
+ 6319 1
+ 17 128
= 17096 17097
spec 11279 112 11280
spec 17098 1 17099
subst 17088 11618 17089 17095 17100
subst 17088 17089 17083 17090 17101
= 17084 13
spec 11766 5 11767
refl 159
law 17105
subst 17103 135 16994 17104 17106
subst 17086 17005 17083 17102 17107
subst 17085 159 17083 17108 17106
+ 6353 5
+ 1776 17
= 17111 1
+ 1 135
+ 5 133
= 17114 8
refl 17113
law 17116
subst 17115 135 16994 17104 17117
+ 1776 1
= 17119 6388
spec 22 112 11321
spec 17120 5 17121
subst 17112 17113 17083 17118 17122
= 17081 42
refl 17069
law 17125
subst 17124 113 6353 16592 17126
subst 17082 17110 17083 17123 17127
subst 17082 17083 159 17109 17128
subst 17082 159 18 1775 17129
mp 17070 17080 17130
mp 114 17068 17131
intro 17132
mp 132 1775 17133
intro 17134
gen 17135
mp 162 1775 17136
intro 17137
dne 17138
intro 17139
gen 17140
gen 17141
gen 17142
mp 167 17067 17143
intro 17144
+ 1123 1
= 17146 146
imp 17147 89
all 17148
imp 17149 89
+ 6179 1
= 17151 1123
imp 17152 89
all 17153
imp 17154 89
+ 3230 1413
+ 1123 17156
= 17157 146
spec 17153 17156 1775
+ 5490 64
+ 6179 17160
= 17161 1043
= 1 11167
refl 547
law 17164
subst 17163 547 127 1775 17165
subst 10114 127 547 17166 10116
* 11167 5
+ 5490 17168
+ 6179 17169
* 11167 1
= 17170 17171
= 1 2562
refl 113
law 17174
subst 17173 113 17 1775 17175
subst 6822 17 113 17176 6830
= 17170 1
+ 3230 869
+ 3571 17179
+ 64 17180
* 547 113
* 11167 2562
= 1 17183
= 17183 1
+ 5 267
* 17186 6353
+ 17 584
* 17188 1776
= 17189 1
+ 64 3230
+ 3571 869
+ 17191 17192
+ 3220 5490
+ 922 1784
+ 17194 17195
= 17196 1
+ 3230 17192
+ 64 17198
+ 5490 17195
+ 3220 17200
= 17201 12016
+ 5490 11249
+ 922 13327
= 17203 17204
spec 14342 3571 14343
spec 17205 869 17206
refl 17199
law 17208
subst 17202 17198 17180 17207 17209
+ 17194 1
= 17211 16614
spec 12126 3230 12127
spec 17212 17192 17213
subst 17197 17199 17181 17210 17214
* 5 6353
* 267 6353
+ 17216 17217
* 17 1776
* 584 1776
+ 17219 17220
= 17221 1
+ 17191 17217
+ 17194 17220
= 17224 17211
= 17220 1
+ 1268 1123
+ 7557 6179
= 17228 1
+ 3571 1123
+ 922 6179
= 17231 11249
spec 11847 112 11848
refl 17230
law 17234
subst 17232 1123 869 17233 17235
+ 1 6179
= 17228 17237
refl 17227
law 17239
subst 17238 1268 3571 11849 17240
subst 17229 17230 17192 17236 17241
* 584 8
+ 7557 1539
= 17243 17244
* 591 8
* 591 5
+ 17247 1756
= 17246 17248
all 17249
spec 74 267 1775
spec 17250 1 17251
spec 17245 112 17252
subst 17226 17227 17192 17242 17253
refl 17223
law 17255
subst 17225 17217 17192 17254 17256
+ 1 17220
= 17221 17258
= 17219 1
+ 59 3230
+ 69 5490
= 17262 14187
refl 17261
law 17264
subst 17263 59 64 3245 17265
spec 11389 1 11390
spec 72 112 17267
subst 17260 17261 17191 17266 17268
refl 17218
law 17270
subst 17259 17216 17191 17269 17271
subst 17222 17223 17193 17257 17272
* 17188 1
+ 70 1539
= 17274 17275
* 135 1
+ 326 59
= 17277 17278
all 17279
spec 80 5 1775
spec 17280 267 17281
spec 17276 6353 17282
subst 17190 17218 17193 17273 17283
subst 17190 17193 17181 17215 17284
* 17186 113
* 17188 2562
= 17287 17274
refl 17286
law 17289
subst 17288 113 6353 16592 17290
* 1 2562
= 17183 17292
spec 11481 5 11482
refl 17182
law 17295
subst 17293 547 17186 17294 17296
subst 17185 17286 17187 17291 17297
subst 17185 17187 17181 17285 17298
subst 17184 17182 17181 17299 17296
+ 3571 3230
+ 64 17301
+ 869 17302
+ 922 5490
+ 3220 17304
+ 1784 17305
= 17306 1
+ 869 17301
+ 64 17308
+ 1784 17304
+ 3220 17310
= 17311 12016
= 17310 1
+ 869 3230
+ 3571 17314
+ 1784 5490
+ 922 17316
= 17317 11249
+ 1784 1
+ 1 1784
= 17319 17320
spec 15 869 1775
spec 17321 3230 17322
refl 17315
law 17324
subst 17318 17314 17179 17323 17325
+ 1784 11249
+ 922 17319
= 17327 17328
+ 1818 8
+ 1818 1
+ 5 17331
= 17330 17332
all 17333
spec 34 869 1775
spec 17334 3571 17335
spec 17329 3230 17336
subst 17313 17315 17180 17326 17337
refl 17309
law 17339
subst 17312 17308 17180 17338 17340
+ 1784 12016
+ 3220 17319
= 17342 17343
spec 17334 64 17335
spec 17344 17301 17345
subst 17307 17309 17181 17341 17346
* 547 1
+ 3230 17348
+ 869 17349
+ 1784 17169
= 17351 17319
= 17169 1
+ 64 3571
+ 3230 17354
+ 3220 922
+ 5490 17356
= 17357 1
+ 3230 3571
+ 64 17359
+ 5490 922
+ 3220 17361
= 17362 12016
spec 14188 3571 14189
refl 17360
law 17365
subst 17363 17359 17301 17364 17366
spec 16615 3571 16616
subst 17358 17360 17302 17367 17368
= 17169 13327
= 17168 1
* 17186 1
* 17188 5
= 17373 1
+ 59 1268
+ 69 7557
= 17376 1
+ 64 1268
+ 3220 7557
= 17379 12016
refl 17378
law 17381
subst 17380 1268 3571 11849 17382
= 17376 11853
refl 17375
law 17385
subst 17384 59 64 3245 17386
subst 17377 17378 17354 17383 17387
spec 17276 1 17282
subst 17374 17375 17354 17388 17389
= 17168 64
refl 17348
law 17392
subst 17391 547 17186 17294 17393
subst 17371 17372 17354 17390 17394
refl 17349
law 17396
subst 17370 17348 17354 17395 17397
subst 17353 17355 17302 17369 17398
refl 17350
law 17400
subst 17352 17349 17302 17399 17401
+ 1 17169
= 17170 17403
+ 1123 17349
refl 17405
law 17406
subst 17404 1123 869 17233 17407
subst 17178 17350 17303 17402 17408
subst 17178 17303 17181 17347 17409
subst 17178 17181 17182 17300 17410
subst 17172 113 17 17177 17411
subst 17162 547 127 17167 17412
mp 17158 17159 17413
intro 17414
mp 17155 1775 17415
intro 17416
gen 17417
mp 116 1775 17418
intro 17419
dne 17420
mp 17150 1775 17421
intro 17422
gen 17423
mp 131 1775 17424
intro 17425
dne 17426
intro 17427
intro 17428
gen 17429
gen 17430
gen 17431
gen 17432
mp 158 17145 17433
intro 17434
+ 6316 1
= 17436 133
imp 17437 89
all 17438
imp 17439 89
+ 1126 1
= 17441 6316
imp 17442 89
all 17443
imp 17444 89
+ 6316 8
= 17446 133
spec 17443 8 1775
+ 1126 18
= 17449 6353
+ 11167 1
= 17449 17451
= 17449 1
+ 5 6379
+ 1 17454
+ 547 113
+ 11167 2562
= 1 17457
= 17457 1
+ 17186 6353
+ 17188 1776
= 17461 1
+ 1 6379
+ 5 17463
spec 32 6379 11636
+ 267 6353
+ 5 17466
+ 584 1776
+ 17 17468
= 17469 25
= 17468 1
+ 1 6316
+ 5 1126
= 17473 8
spec 11481 112 11482
refl 17472
law 17476
subst 17474 6316 6379 17475 17477
+ 591 8
+ 5 1705
= 17479 17480
all 17481
spec 34 267 1775
spec 17482 1 17483
spec 6344 112 17484
subst 17471 17472 17463 17478 17485
refl 17467
law 17487
subst 17470 17466 17463 17486 17488
+ 17188 1
+ 17 1488
= 17490 17491
spec 11279 267 11280
spec 17492 6353 17493
subst 17462 17467 17464 17489 17494
subst 17462 17464 17455 17465 17495
+ 17186 113
+ 17188 2562
= 17498 17490
refl 17497
law 17500
subst 17499 113 6353 16592 17501
+ 1 2562
= 17457 17503
refl 17456
law 17505
subst 17504 547 17186 17294 17506
subst 17459 17497 17460 17502 17507
subst 17459 17460 17455 17496 17508
subst 17458 17456 17455 17509 17506
+ 6379 13
+ 127 584
+ 17512 11330
= 17513 1
+ 1 17186
+ 112 17515
+ 5 17188
+ 127 17517
= 17518 1
+ 112 17186
+ 1 17520
+ 127 17188
+ 5 17522
= 17523 8
+ 127 25
= 17525 17097
spec 11778 5 11779
spec 17526 267 17527
refl 17521
law 17529
subst 17524 17520 17454 17528 17530
spec 6389 17186 11786
subst 17519 17521 17455 17531 17532
+ 267 13
+ 112 17534
+ 584 11330
+ 127 17536
= 17537 128
= 17536 1
+ 1 547
+ 5 11167
= 17541 8
refl 17540
law 17543
subst 17542 547 17186 17294 17544
spec 6344 5 17484
subst 17539 17540 17515 17545 17546
refl 17535
law 17548
subst 17538 17534 17515 17547 17549
+ 17512 1
+ 127 1488
= 17551 17552
+ 547 1
= 17554 11775
all 17555
spec 23 112 1775
spec 17556 267 17557
spec 17553 13 17558
subst 17514 17535 17516 17550 17559
subst 17514 17516 17455 17533 17560
+ 6379 8
+ 17512 18
= 17563 17551
refl 17562
law 17565
subst 17564 8 13 11578 17566
+ 1 18
= 17449 17568
refl 17446
law 17570
subst 17569 6316 6379 17475 17571
subst 17453 17562 17511 17567 17572
subst 17453 17511 17455 17561 17573
subst 17453 17455 17456 17510 17574
subst 17452 113 17 17177 17575
subst 17450 547 127 17167 17576
mp 17447 17448 17577
intro 17578
mp 17445 1775 17579
intro 17580
gen 17581
mp 116 1775 17582
intro 17583
dne 17584
mp 17440 1775 17585
intro 17586
gen 17587
mp 131 1775 17588
intro 17589
dne 17590
intro 17591
intro 17592
gen 17593
gen 17594
gen 17595
gen 17596
mp 145 17435 17597
intro 17598
= 6387 17
spec 3908 8 1775
+ 267 18
= 17602 1
= 17602 13
= 1 8786
subst 17605 2562 112 1775 8908
refl 112
law 17607
subst 13130 112 2562 17606 17608
+ 1 1776
+ 8786 5
= 1 17611
= 17611 1
+ 1923 5
= 17614 1
+ 5 10147
spec 32 127 11636
+ 17 547
= 17618 25
spec 6333 1 6334
refl 6388
law 17621
subst 17619 128 10147 17620 17622
+ 1923 1
+ 17 1329
= 17624 17625
spec 11279 127 11280
spec 17626 1 17627
subst 17615 6388 17616 17623 17628
subst 17615 17616 17610 17617 17629
= 17611 13
spec 6333 5 6334
refl 6406
law 17633
subst 17631 2562 1776 17632 17634
subst 17613 17119 17610 17630 17635
subst 17612 6406 17610 17636 17634
+ 127 13
+ 267 11330
= 17639 1
+ 5 8786
= 17641 8
refl 17503
law 17643
subst 17642 2562 1776 17632 17644
spec 6345 1 6346
spec 11777 5 17646
subst 17640 17503 17610 17645 17647
= 17602 1329
refl 6387
law 17650
subst 17649 8 13 11578 17651
subst 17603 17638 17610 17648 17652
subst 17603 17610 6406 17637 17653
subst 17604 2562 112 17609 17654
subst 17603 113 17 17177 17655
mp 17600 17601 17656
intro 17657
mp 3910 1775 17658
intro 17659
gen 17660
mp 116 1775 17661
intro 17662
dne 17663
mp 1314 1775 17664
intro 17665
gen 17666
mp 116 1775 17667
intro 17668
dne 17669
intro 17670
intro 17671
gen 17672
gen 17673
gen 17674
mp 126 17599 17675
intro 17676
= 13899 1
spec 106 0 1775
= 6109 1
subst 17680 5 1 1775 13903
mp 17678 17679 17681
intro 17682
intro 17683
gen 17684
gen 17685
mp 111 17677 17686
intro 17687
= 13924 193
spec 100 51 1775
= 1 6
subst 17691 193 304 13943 16912
subst 13928 304 193 17692 13926
mp 17689 17690 17693
intro 17694
gen 17695
mp 103 17688 17696
intro 17697
spec 95 1 1775
spec 3 1 1775
mp 3 17699 17700
intro 17701
gen 17702
mp 98 17698 17703
intro 17704
= 13929 1
spec 90 0 1775
mp 17706 17707 13933
intro 17708
gen 17709
mp 93 17705 17710
intro 17711
* 69 193
* 17 221
= 17713 17714
imp 84 17715
all 17716
* 59 0
* 1 0
* 5 17719
= 17718 17720
ind 84
* 69 0
= 17723 1
* 5 0
* 17 0
= 17726 70
= 1 17725
mul0 1
law 17729
refl 17719
law 17731
subst 17728 17719 0 17730 17732
refl 17725
law 17734
subst 17727 0 17719 17733 17735
= 1 17726
mul0 5
law 17738
subst 17737 17725 0 17739 17735
subst 2951 17725 17720 17736 17740
mul0 59
law 17742
subst 17724 0 17720 17741 17743
mp 17721 17722 17744
* 421 6
= 17746 1
+ 82 69
* 421 5
+ 17749 421
= 17750 1
+ 83 69
+ 14591 421
= 17753 1
+ 59 5
* 17 17755
+ 69 17
* 112 17757
= 17758 326
= 1 16489
mulS 5 1
law 17761
refl 221
law 17763
subst 17760 221 17755 17762 17764
refl 17756
law 17766
subst 17759 17755 221 17765 17767
= 1 17758
+ 69 1
* 112 17770
+ 14591 326
= 17771 17772
spec 12192 59 12193
spec 17773 5 17774
subst 17769 17756 17752 17775 17767
subst 17754 17756 17714 17768 17776
= 17750 13682
refl 17748
law 17779
subst 17778 82 83 1775 17780
subst 17751 17752 17714 17777 17781
mulS 69 1
law 17783
subst 17747 17748 17714 17782 17784
intro 17785
gen 17786
mp 17717 17745 17787
gen 17788
gen 17789
mp 87 17712 17790
intro 17791
+ 112 17
* 17793 5
= 17794 1
* 1 18
* 5 17793
= 17797 1
+ 1364 64
+ 3230 3220
= 17800 1
+ 70 64
+ 148 3220
+ 148 1
= 17803 17804
spec 66 1 1775
spec 65 5 17806
refl 17802
law 17808
subst 17805 64 59 17807 17809
= 17800 16568
spec 65 17 17806
refl 17799
law 17813
subst 17811 1364 70 17812 17814
subst 17801 17802 77 17810 17815
* 5 113
+ 3230 59
= 17817 17818
spec 73 17 11425
spec 17819 5 17820
subst 17798 17799 77 17816 17821
* 17793 1
* 1 17793
= 17823 17824
spec 66 18 1775
spec 17825 1 17826
subst 17795 17796 77 17822 17827
gen 17828
gen 17829
gen 17830
mp 81 17792 17831
intro 17832
* 17 16693
+ 69 220
= 17834 17835
imp 72 17836
all 17837
* 5 13929
+ 59 17725
= 17839 17840
ind 72
* 17 13899
= 17843 1
= 69 1
+ 59 0
+ 69 0
= 17847 17770
refl 17846
law 17849
subst 17848 0 17725 17740 17850
= 1 17847
add0 59
law 17853
subst 17852 17846 59 17854 17850
subst 17845 17846 17840 17851 17855
= 17843 70
refl 17839
law 17858
subst 17857 13929 1 13933 17859
subst 17844 59 17840 17856 17860
mp 17841 17842 17861
* 112 16709
= 17863 1
* 17 9
* 112 16707
= 17866 1
+ 68 17
* 112 18
+ 17869 112
= 17870 1
+ 71 17
+ 421 148
+ 17873 112
= 17874 1
+ 70 17
+ 69 17876
+ 148 112
+ 421 17878
+ 421 1
= 17879 17880
mulS 17 1
law 17882
subst 16410 220 17876 17883 16412
refl 17877
law 17885
subst 17881 17876 220 17884 17886
+ 17873 1
+ 421 17804
= 17888 17889
+ 3085 5
+ 17891 1
+ 3085 8
= 17892 17893
all 17894
spec 23 69 1775
spec 17895 70 17896
spec 17890 17 17897
subst 17875 17877 17835 17887 17898
= 17870 6353
refl 17868
law 17901
subst 17900 68 71 1775 17902
subst 17871 17872 17835 17899 17903
mulS 17 8
law 17905
subst 17867 17868 17835 17904 17906
= 17863 326
refl 17834
law 17909
subst 17908 16693 9 16712 17910
subst 17864 17865 17835 17907 17911
intro 17912
gen 17913
mp 17838 17862 17914
gen 17915
gen 17916
mp 75 17833 17917
intro 17918
= 221 15453
imp 65 17920
all 17921
= 17719 48
ind 65
= 17725 1
* 0 5
= 1 17926
spec 49 1 1775
refl 48
law 17929
subst 17927 48 0 17928 17930
subst 17925 0 48 17931 17730
mp 17923 17924 17932
= 16489 1
= 17757 1
+ 64 5
* 6 17
= 1 17937
spec 62 1 1775
spec 61 5 17939
refl 15453
law 17941
subst 17938 15453 17936 17940 17942
= 17757 42
refl 17755
law 17945
subst 17944 59 64 1775 17946
subst 17935 17936 15453 17943 17947
subst 17934 17755 15453 17948 17762
intro 17949
gen 17950
mp 17922 17933 17951
gen 17952
mp 67 17919 17953
intro 17954
* 6 193
+ 221 193
= 17956 17957
imp 61 17958
all 17959
+ 17719 0
= 15576 17961
ind 61
= 15580 1
+ 17725 0
= 1 17965
add0 17719
law 17967
refl 17961
law 17969
subst 17966 17961 17719 17968 17970
subst 2951 17719 17961 17971 17733
subst 17964 0 17961 17972 15584
mp 17962 17963 17973
* 168 6
= 17975 1
+ 14152 168
= 17977 1
+ 60 6
+ 69 5
+ 17980 168
= 17981 1
+ 60 5
s 17983
+ 17980 17
s 17985
= 17986 1
+ 17755 1
s 17988
+ 17757 5
s 17990
= 17991 1
+ 17755 193
+ 17757 6
= 17994 16937
refl 17993
law 17996
subst 17995 17755 221 17765 17997
= 1 17994
addS 17755 1
law 18000
subst 17999 17993 17989 18001 17997
subst 17992 17993 17957 17998 18002
= 17986 193
+ 17980 1
+ 17770 5
= 18005 18006
+ 517 1
+ 17880 5
= 18008 18009
all 18010
spec 29 59 1775
spec 18011 1 18012
spec 18007 5 18013
refl 17984
law 18015
subst 18004 17983 17988 18014 18016
subst 17987 17989 17957 18003 18017
addS 60 5
law 18019
subst 17982 17984 17957 18018 18020
= 17977 16941
subst 18022 58 60 1775 15704
subst 17978 17979 17957 18021 18023
mulS 6 1
law 18025
subst 17976 15702 17957 18024 18026
intro 18027
gen 18028
mp 17960 17974 18029
gen 18030
mp 63 17955 18031
intro 18032
* 51 193
= 18034 193
imp 56 18035
all 18036
* 51 0
= 18038 0
ind 56
mul0 51
law 18041
mp 18039 18040 18042
* 51 6
= 18044 1
+ 55 51
+ 233 51
= 18047 1
+ 55 0
s 18049
+ 233 0
s 18051
= 18052 1
s 55
= 234 193
refl 18054
law 18056
subst 18055 55 1 1775 18057
= 18052 193
add0 55
law 18060
refl 18050
law 18062
subst 18059 18049 55 18061 18063
subst 18053 18054 193 18058 18064
addS 55 0
law 18066
subst 18048 18050 193 18065 18067
mulS 51 1
law 18069
subst 18045 18046 193 18068 18070
intro 18071
gen 18072
mp 18037 18043 18073
mp 57 18033 18074
intro 18075
= 11372 1
+ 17719 1
+ 17725 5
= 18079 1
= 18079 13
refl 18078
law 18082
subst 18081 17719 0 17730 18083
subst 18080 2 1 17700 18084
mulS 1 0
law 18086
subst 18077 18078 1 18085 18087
gen 18088
mp 54 18076 18089
intro 18090
* 0 193
= 18092 0
imp 49 18093
all 18094
* 0 0
= 18096 0
ind 49
mul0 0
law 18099
mp 18097 18098 18100
* 0 6
= 18102 1
+ 48 0
+ 17926 0
= 18105 1
add0 48
law 18107
subst 18106 48 0 1775 18108
mulS 0 1
law 18110
subst 18103 18104 0 18109 18111
intro 18112
gen 18113
mp 18095 18101 18114
mp 50 18091 18115
intro 18116
= 113 25
imp 18118 6820
= 128 8
imp 18120 3750
all 18121
spec 40 17 1775
spec 18122 5 18123
spec 18119 1 18124
= 135 1
= 16994 1
spec 14 5 13925
subst 18127 13 8 18128 1775
subst 18126 42 8 18129 17030
mp 36 18125 18130
intro 18131
gen 18132
gen 18133
gen 18134
mp 47 18117 18135
intro 18136
+ 17 193
= 18138 16693
imp 18139 37
imp 38 18140
all 18141
= 13899 13929
imp 18143 104
ind 38
subst 17680 13929 1 13933 1775
subst 6676 13899 1 18146 16953
intro 18147
mp 18144 18145 18148
= 16989 9
inj 25 8
law 18151
+ 112 6
= 18153 1
subst 18154 16693 9 16712 1775
= 1 18153
addS 17 1
law 18157
refl 18138
law 18159
subst 18156 18138 16989 18158 18160
subst 16992 18138 9 18155 18161
mp 18150 18152 18162
mp 36 1775 18163
intro 18164
intro 18165
gen 18166
mp 18142 18149 18167
gen 18168
gen 18169
mp 41 18137 18170
intro 18171
+ 112 18
= 18173 1
+ 17793 5
= 18175 1
+ 11330 1
+ 17 112
+ 18178 1
= 18179 12043
spec 11279 17 11280
spec 18180 1 18181
= 18175 13
spec 6354 5 6355
refl 19
law 18185
subst 18183 18 11330 18184 18186
subst 18176 18177 31 18182 18187
= 1 18175
+ 17793 1
= 18190 12042
spec 6408 5 6409
spec 18191 1 18192
subst 18189 19 20 18193 18186
subst 18174 19 31 18188 18194
gen 18195
gen 18196
gen 18197
mp 35 18172 18198
intro 18199
+ 17 13
+ 135 17
= 1 18202
spec 6408 1 6409
spec 11278 5 18204
refl 26
law 18206
subst 18203 26 18201 18205 18207
= 18173 113
refl 20
law 18210
subst 18209 8 13 11578 18211
subst 18174 18201 26 18208 18212
subst 18176 20 26 18213 18193
gen 18214
gen 18215
gen 18216
mp 30 18200 18217
intro 18218
+ 18 193
+ 17 16693
= 18220 18221
imp 21 18222
all 18223
+ 8 0
+ 5 13929
= 18225 18226
ind 21
+ 18 0
= 18229 1
= 18 25
= 1 13899
refl 13929
law 18233
subst 18232 13929 1 13933 18234
refl 8
law 18236
subst 18231 1 13929 18235 18237
add0 8
law 18239
subst 18230 8 18226 18238 18240
mp 18227 18228 18241
+ 17793 6
= 18243 1
s 19
s 18175
= 18246 1
s 20
s 18173
= 18249 1
+ 17 9
+ 112 16707
= 18252 113
refl 18251
law 18254
subst 18253 9 16693 16715 18255
= 1 18252
addS 17 8
law 18258
subst 18257 18251 18248 18259 18255
subst 18250 18251 18221 18256 18260
= 18246 193
refl 18245
law 18263
subst 18262 19 20 1775 18264
subst 18247 18248 18221 18261 18265
addS 18 1
law 18267
subst 18244 18245 18221 18266 18268
intro 18269
gen 18270
mp 18224 18242 18271
gen 18272
gen 18273
mp 24 18219 18274
intro 18275
= 16693 13871
imp 14 18277
all 18278
= 13929 2
ind 14
+ 0 5
= 1 18282
refl 2
law 18284
subst 18283 2 1 17700 18285
subst 17678 1 2 18286 13933
mp 18280 18281 18287
s 13
= 1 13874
spec 11 1 1775
spec 10 5 18291
subst 18290 13871 18289 18292 13945
= 16707 193
refl 9
law 18295
subst 18294 8 13 1775 18296
subst 16708 18289 13871 18293 18297
subst 16949 9 13871 18298 16712
intro 18299
gen 18300
mp 18279 18288 18301
gen 18302
mp 16 18276 18303
intro 18304
+ 6 193
s 16693
= 18306 18307
imp 10 18308
all 18309
+ 193 0
= 18311 13930
ind 10
+ 6 0
= 18314 1
subst 16893 1 13929 18235 16912
add0 193
law 18317
subst 18315 193 13930 18316 18318
mp 18312 18313 18319
+ 168 6
= 18321 1
s 7
s 13877
= 18324 1
s 9
s 16707
= 18327 193
refl 18326
law 18329
subst 18328 9 16693 16715 18330
= 18324 193
refl 18323
law 18333
subst 18332 7 9 1775 18334
subst 18325 18326 18307 18331 18335
addS 6 1
law 18337
subst 18322 18323 18307 18336 18338
intro 18339
gen 18340
mp 18310 18320 18341
gen 18342
mp 12 18305 18343
intro 18344
+ 0 193
= 18346 193
imp 3 18347
all 18348
+ 0 0
= 18350 0
ind 3
add0 0
law 18353
mp 18351 18352 18354
+ 0 6
= 18356 1
s 2
s 18282
= 18359 193
refl 18358
law 18361
subst 18360 2 1 1775 18362
addS 0 1
law 18364
subst 18357 18358 193 18363 18365
intro 18366
gen 18367
mp 18349 18355 18368
mp 4 18345 18369"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n3 * n1) = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n3 * n1)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n3 * n1) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n5 + n2))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n3 * n1) = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n3 * n1)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n3 * n1) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n4 = (n5 + n2))))))))))))) :=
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
