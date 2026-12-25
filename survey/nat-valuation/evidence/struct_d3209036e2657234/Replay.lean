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
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 11
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
* 11 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 43
+ 77 3
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 43
= 5 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 26 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 79 3
= 108 1
imp 109 7
all 110
imp 111 7
= 11 0
imp 112 113
= 5 0
imp 115 113
v n10
* 11 117
s 118
+ 119 3
= 120 59
imp 121 7
all 122
imp 123 7
+ 64 118
= 43 125
imp 126 7
all 127
imp 128 7
imp 129 7
imp 124 130
imp 131 7
imp 52 132
imp 33 133
all 134
all 135
s 36
+ 137 3
= 138 82
imp 139 7
all 140
imp 141 7
+ 87 36
= 5 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 142 148
imp 149 7
imp 150 7
imp 136 151
imp 152 7
imp 153 7
imp 26 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
* 3 11
= 163 36
imp 164 7
imp 162 165
imp 166 7
imp 167 7
all 168
imp 169 7
= 4 79
imp 171 7
all 172
imp 173 7
imp 115 7
* 79 3
= 176 11
imp 177 7
all 178
imp 179 7
imp 180 7
imp 175 181
imp 174 182
imp 183 7
imp 170 184
imp 185 7
imp 186 7
imp 116 187
imp 188 7
imp 189 7
imp 114 190
imp 191 7
imp 192 7
all 193
imp 194 7
= 3 5
imp 195 196
imp 107 197
all 198
all 199
imp 10 200
all 201
all 202"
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
imp 1338 1405
imp 1269 1408
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1224 1278
imp 1238 1680
imp 1681 89
imp 1679 1682
imp 1683 89
imp 1684 89
imp 1407 1685
imp 1686 89
imp 1687 89
imp 1674 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1340 1405
= 64 132
imp 1695 89
imp 1576 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1377 1588
imp 1542 1702
imp 1703 89
imp 1701 1704
imp 1705 89
imp 1706 89
imp 1694 1707
imp 1708 89
imp 1709 89
imp 1561 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
= 1 117
imp 1715 1716
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 1720 89
imp 1721 89
imp 252 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
= 52 17
imp 1731 89
imp 1730 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1405 89
= 1418 51
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1738 1743
imp 1417 1744
imp 1745 89
imp 1737 1746
imp 1747 89
imp 1748 89
imp 1719 1749
imp 1750 89
imp 1751 89
imp 1718 1752
imp 1753 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 1682
imp 1762 89
imp 1763 89
imp 1756 1764
imp 1765 89
imp 1766 89
imp 1755 1767
imp 1768 89
+ 596 1
= 1770 51
imp 1771 89
all 1772
imp 1773 89
imp 1774 1405
v n12
* 5 1776
s 1777
+ 1778 1
= 1779 278
imp 1780 89
all 1781
imp 1782 89
+ 283 1777
= 132 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 271 1791
imp 1001 1792
all 1793
all 1794
imp 1795 1036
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
imp 1806 1578
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 237 596
imp 1812 89
all 1813
imp 1814 89
* 596 1
= 1816 5
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1543 1821
imp 1815 1822
imp 1823 89
imp 1811 1824
imp 1825 89
imp 1826 89
imp 1562 1827
imp 1828 89
imp 1829 89
imp 1775 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 1 132
imp 1835 1836
all 1837
imp 1769 1838
+ 767 1
= 1840 51
imp 1841 89
all 1842
imp 1843 89
imp 1844 1405
= 272 0
imp 1846 1405
v n13
* 5 1848
s 1849
+ 1850 1
= 1851 278
imp 1852 89
all 1853
imp 1854 89
+ 283 1849
= 132 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 271 1863
imp 1001 1864
all 1865
all 1866
imp 1867 1036
imp 1868 89
imp 1869 89
imp 252 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 64 589
imp 1879 89
imp 1878 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 237 767
imp 1886 89
all 1887
imp 1888 89
imp 1846 89
* 767 1
= 1891 5
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1889 1897
imp 1898 89
imp 1885 1899
imp 1900 89
imp 1901 89
imp 1847 1902
imp 1903 89
imp 1904 89
imp 1845 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1612
all 1911
imp 1712 1912
all 1913
imp 1806 1408
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1224 1821
imp 1815 1920
imp 1921 89
imp 1919 1922
imp 1923 89
imp 1924 89
imp 1407 1925
imp 1926 89
imp 1927 89
imp 1775 1928
imp 1929 89
+ 800 1
= 1931 51
imp 1932 89
all 1933
imp 1934 89
imp 1935 1405
v n14
* 5 1937
s 1938
+ 1939 1
= 1940 278
imp 1941 89
all 1942
imp 1943 89
+ 283 1938
= 132 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
imp 271 1952
imp 1001 1953
all 1954
all 1955
imp 1956 1036
imp 1957 89
imp 1958 89
imp 252 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 1578
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 237 800
imp 1973 89
all 1974
imp 1975 89
* 800 1
= 1977 5
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1543 1982
imp 1976 1983
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 1562 1988
imp 1989 89
imp 1990 89
imp 1936 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 1612
all 1997
imp 1930 1998
all 1999
all 2000
hyp
spec 1618 117 2002
spec 2001 5 2003
spec 1914 17 2004
spec 1839 51 2005
imp 196 1340
imp 1313 1647
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 1273 51
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 197 2017
imp 1238 2018
imp 2019 89
imp 2012 2020
imp 2021 89
imp 2022 89
imp 2007 2023
imp 2024 89
imp 2025 89
imp 1755 2026
imp 2027 89
imp 1730 2028
imp 1238 2029
imp 760 1255
all 2031
all 2032
imp 2033 854
imp 2034 89
imp 2035 89
imp 252 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1576 1647
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 1544 51
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 197 2054
imp 1542 2055
imp 2056 89
imp 2049 2057
imp 2058 89
imp 2059 89
imp 1645 2060
imp 2061 89
imp 2062 89
imp 1561 2063
imp 2064 89
imp 2044 2065
imp 1542 2066
all 2067
spec 1672 117 2002
spec 2068 17 2069
spec 2030 5 2070
mp 1417 2071 2002
mp 1083 2072 2002
mp 1754 2006 2073
spec 1717 1 2074
mp 1693 2075 2002
intro 2076
intro 2077
gen 2078
gen 2079
intro 2080
gen 2081
gen 2082
intro 2083
= 237 51
imp 2085 89
all 2086
imp 2087 89
spec 186 51 2002
= 237 5
imp 2090 89
all 2091
imp 2092 89
imp 712 2093
imp 1417 2094
= 237 17
imp 2096 89
all 2097
imp 2098 89
imp 113 2093
imp 2099 2100
all 2101
spec 130 236 2002
spec 2102 17 2103
spec 2095 51 2104
mp 1470 2105 2002
mp 1456 2106 2002
mp 2088 2089 2107
intro 2108
dne 2109
intro 2110
mp 1457 2002 2111
= 0 1
imp 2113 89
imp 322 2114
spec 194 0 2002
spec 2115 1 2116
imp 1047 322
imp 1119 322
all 2119
spec 1623 17 2002
= 309 236
imp 2122 89
all 2123
imp 2124 89
imp 2093 322
imp 2125 2126
imp 113 322
imp 318 2128
all 2129
spec 130 51 2002
spec 2130 236 2131
spec 2127 17 2132
spec 107 51 2002
mp 2125 2133 2134
mp 1470 2135 2002
mp 570 2121 2136
spec 2120 5 2137
spec 2118 1 2138
mp 865 2139 2002
mp 322 2117 2140
= 1 5
refl 1
law 2143
subst 2142 1 0 2002 2144
mp 2113 2141 2145
intro 2146
mp 196 2147 2002
intro 2148
dne 2149
intro 2150
mp 1645 2002 2151
imp 53 89
imp 865 2153
imp 2154 89
spec 1650 1 2002
mp 865 2002 2002
spec 53 1 2002
mp 53 2157 2158
intro 2159
mp 2155 2156 2160
intro 2161
mp 1652 2002 2162
= 17 51
= 51 17
= 51 1
imp 2166 89
imp 2093 2167
spec 194 51 2002
spec 2168 17 2169
mp 1470 2170 2002
refl 17
law 2172
subst 1716 17 51 2002 2173
mp 2165 2171 2174
intro 2175
spec 1643 17 2002
mp 1656 2177 2002
mp 2164 2176 2178
intro 2179
intro 2180
intro 2181
mp 1659 2163 2182
intro 2183
mp 1662 2152 2184
intro 2185
mp 1665 2112 2186
intro 2187
intro 2188
intro 2189
gen 2190
gen 2191
gen 2192
mp 1673 2084 2193
intro 2194
spec 1637 1 2002
spec 1636 51 2196
mp 1642 2197 2002
spec 92 1 2002
mp 92 2198 2199
intro 2200
gen 2201
mp 1644 2195 2202
intro 2203
= 17 1
imp 357 2205
imp 126 2206
spec 219 5 2002
spec 2207 1 2208
imp 197 126
imp 921 2210
spec 1627 5 2002
spec 2211 1 2212
mp 917 2213 2002
mp 197 2214 2002
mp 113 2209 2215
spec 1627 1 2002
spec 1626 5 2217
mp 361 2218 2002
mp 1738 2219 2002
mp 209 2216 2220
mp 109 2002 2221
intro 2222
refl 5
law 2224
subst 1612 5 0 2002 2225
subst 109 0 5 2226 2002
intro 2227
= 48 17
imp 2229 89
all 2230
imp 2231 89
spec 1633 5 2002
subst 493 1 0 2002 2002
mp 2232 2233 2234
mp 1405 2228 2235
subst 2142 1 5 2236 2144
mp 109 2002 2237
intro 2238
mp 197 2223 2239
intro 2240
dne 2241
mp 109 2002 2242
intro 2243
subst 2205 0 1 2145 2002
intro 2245
spec 1633 1 2002
subst 361 5 0 2002 2002
mp 1632 2247 2248
mp 196 2246 2249
mp 109 2002 2250
intro 2251
mp 1738 2244 2252
intro 2253
dne 2254
intro 2255
intro 2256
gen 2257
gen 2258
mp 1638 2204 2259
intro 2260
spec 49 1 2002
* 0 5
= 1 2263
refl 48
law 2265
subst 2264 48 5 2002 2266
subst 2205 48 0 2262 2267
mp 1405 2002 2268
intro 2269
gen 2270
mp 1631 2002 2271
intro 2272
dne 2273
intro 2274
gen 2275
mp 1634 2261 2276
intro 2277
+ 153 1
= 2279 17
imp 2280 89
all 2281
imp 2282 89
= 118 153
imp 2284 89
all 2285
imp 2286 89
= 133 151
imp 2288 89
all 2289
imp 2290 89
= 152 5
imp 2292 89
all 2293
imp 2294 89
imp 2295 712
imp 2291 2296
= 1334 17
imp 2298 89
all 2299
imp 2300 89
= 1334 5
imp 2302 89
all 2303
imp 2304 89
imp 113 2305
imp 2301 2306
all 2307
spec 130 17 2002
spec 2308 70 2309
spec 2297 5 2310
* 132 5
= 133 2312
imp 2313 89
all 2314
imp 2315 89
imp 322 2316
spec 352 17 2002
spec 2317 1 2318
imp 2114 322
imp 102 2320
spec 215 0 2002
spec 2321 1 2322
spec 102 1 2002
mp 102 2323 2324
refl 0
law 2326
subst 196 0 1 2002 2327
mp 196 2002 2328
intro 2329
mp 2114 2325 2330
mp 322 2319 2331
mp 2287 2311 2332
= 153 1
imp 2334 2295
spec 115 70 2002
spec 2335 5 2336
mp 914 2337 2002
mp 2283 2333 2338
intro 2339
* 17 0
mul0 17
law 2342
= 153 331
refl 70
law 2345
subst 2344 1 0 2002 2346
subst 2334 2341 0 2343 2347
= 1 153
subst 2349 70 5 2002 2346
subst 2205 70 0 2348 2350
mp 1405 2002 2351
intro 2352
mp 197 2340 2353
mp 122 2002 2354
intro 2355
gen 2356
mp 916 2002 2357
intro 2358
dne 2359
intro 2360
intro 2361
gen 2362
gen 2363
mp 1628 2278 2364
intro 2365
imp 997 322
all 2367
imp 1621 2368
all 2369
imp 969 322
all 2371
ind 1621
imp 256 850
all 2374
all 2375
imp 2376 958
imp 2377 89
imp 2378 89
imp 252 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 970
spec 972 5 2002
spec 2388 1 2389
mp 969 2390 2002
subst 2142 1 51 2391 2144
spec 97 51 2002
subst 322 51 1 2392 2393
intro 2394
gen 2395
mp 2372 2373 2396
= 174 1286
imp 2398 89
all 2399
imp 2400 89
imp 2401 1017
all 2402
all 2403
s 640
* 2405 5
s 2406
= 742 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 117
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2404 2421
imp 2422 89
imp 2423 89
imp 252 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 1 132
= 5 2433
imp 2434 89
imp 1730 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2432 2440
imp 870 1105
all 2442
all 2443
imp 2444 986
imp 2445 89
imp 2446 89
imp 252 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
* 1 272
= 5 2456
imp 2457 89
imp 1269 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2455 2463
all 2464
spec 1058 17 2002
spec 2465 5 2466
spec 2441 1 2467
mp 997 2468 2002
mp 1049 2002 2002
intro 2470
intro 2471
mp 1051 2002 2472
intro 2473
dne 2474
subst 1612 5 1048 2475 2225
spec 329 1 2002
spec 328 117 2477
imp 1730 322
spec 2479 1 2002
mp 1047 2002 2002
intro 2481
intro 2482
mp 1051 2002 2483
intro 2484
dne 2485
mp 1047 2480 2486
mp 322 2478 2487
mp 437 2488 2002
subst 322 1048 5 2476 2489
mp 318 2002 2490
intro 2491
gen 2492
mp 1054 2469 2493
intro 2494
dne 2495
intro 2496
gen 2497
intro 2498
gen 2499
mp 2370 2397 2500
intro 2501
gen 2502
mp 1624 2366 2503
intro 2504
= 5 117
imp 1774 1223
imp 1846 1223
imp 1170 1792
all 2509
all 2510
imp 2511 1357
imp 2512 89
imp 2513 89
imp 252 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
= 1369 589
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 1816 17
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 1890 2534
imp 1815 2535
imp 2536 89
imp 2529 2537
imp 2538 89
imp 2539 89
imp 2508 2540
imp 2541 89
imp 2542 89
imp 2507 2543
imp 2544 89
imp 1774 1499
imp 1846 1499
= 174 1239
imp 2548 89
all 2549
imp 2550 89
imp 2551 1792
all 2552
all 2553
s 767
* 2555 5
s 2556
= 742 2557
imp 2558 89
all 2559
imp 2560 89
* 1 2557
+ 2562 117
= 17 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 2561 2568
imp 2569 89
imp 2570 89
imp 2554 2571
imp 2572 89
imp 2573 89
imp 252 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 1880
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 1890 1821
imp 1815 2588
imp 2589 89
imp 2587 2590
imp 2591 89
imp 2592 89
imp 2547 2593
imp 2594 89
imp 2595 89
imp 2546 2596
imp 2597 89
= 17 132
imp 2598 2599
imp 2545 2600
imp 1844 1340
= 589 0
imp 2603 1340
imp 1282 1864
all 2605
all 2606
imp 2607 1302
imp 2608 89
imp 2609 89
imp 252 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 1048 596
imp 2619 89
imp 2618 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2603 89
= 1891 117
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2626 2631
imp 1889 2632
imp 2633 89
imp 2625 2634
imp 2635 89
imp 2636 89
imp 2604 2637
imp 2638 89
imp 2639 89
imp 2602 2640
imp 2641 89
imp 2603 1405
= 64 596
imp 2644 89
imp 1878 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2626 1896
imp 1889 2651
imp 2652 89
imp 2650 2653
imp 2654 89
imp 2655 89
imp 2643 2656
imp 2657 89
imp 2658 89
imp 1845 2659
imp 2660 89
imp 2661 1600
imp 2642 2662
all 2663
imp 1935 1499
= 596 0
imp 2666 1499
imp 2551 1953
all 2668
all 2669
imp 2670 2571
imp 2671 89
imp 2672 89
imp 252 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 1048 767
imp 2682 89
imp 2681 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2666 89
= 1977 117
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2689 2694
imp 1976 2695
imp 2696 89
imp 2688 2697
imp 2698 89
imp 2699 89
imp 2667 2700
imp 2701 89
imp 2702 89
imp 2665 2703
imp 2704 89
imp 2666 1405
= 64 767
imp 2707 89
imp 1967 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2689 1982
imp 1976 2714
imp 2715 89
imp 2713 2716
imp 2717 89
imp 2718 89
imp 2706 2719
imp 2720 89
imp 2721 89
imp 1936 2722
imp 2723 89
= 132 5
imp 2724 2725
imp 2705 2726
all 2727
all 2728
+ 1239 1
= 2730 51
imp 2731 89
all 2732
imp 2733 89
imp 2734 1340
= 767 0
imp 2736 1340
v n15
* 5 2738
s 2739
+ 2740 1
= 2741 278
imp 2742 89
all 2743
imp 2744 89
+ 283 2739
= 132 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2745 2751
imp 2752 89
imp 271 2753
imp 1282 2754
all 2755
all 2756
imp 2757 1302
imp 2758 89
imp 2759 89
imp 252 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 1048 800
imp 2769 89
imp 2768 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
= 237 1239
imp 2776 89
all 2777
imp 2778 89
imp 2736 89
* 1239 1
= 2781 117
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2779 2787
imp 2788 89
imp 2775 2789
imp 2790 89
imp 2791 89
imp 2737 2792
imp 2793 89
imp 2794 89
imp 2735 2795
imp 2796 89
imp 2734 1405
imp 2736 1405
imp 1001 2754
all 2800
all 2801
imp 2802 1036
imp 2803 89
imp 2804 89
imp 252 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 64 800
imp 2814 89
imp 2813 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 2781 5
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2780 2825
imp 2779 2826
imp 2827 89
imp 2820 2828
imp 2829 89
imp 2830 89
imp 2799 2831
imp 2832 89
imp 2833 89
imp 2798 2834
imp 2835 89
imp 2836 1600
imp 2797 2837
all 2838
all 2839
all 2840
+ 1501 1
= 2842 51
imp 2843 89
all 2844
imp 2845 89
imp 2846 1340
v n16
* 5 2848
s 2849
+ 2850 1
= 2851 278
imp 2852 89
all 2853
imp 2854 89
+ 283 2849
= 132 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 271 2863
imp 1282 2864
all 2865
all 2866
imp 2867 1302
imp 2868 89
imp 2869 89
imp 252 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 1533
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
= 237 1501
imp 2884 89
all 2885
imp 2886 89
* 1501 1
= 2888 117
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 1543 2893
imp 2887 2894
imp 2895 89
imp 2883 2896
imp 2897 89
imp 2898 89
imp 1500 2899
imp 2900 89
imp 2901 89
imp 2847 2902
imp 2903 89
imp 2846 1405
imp 1001 2864
all 2906
all 2907
imp 2908 1036
imp 2909 89
imp 2910 89
imp 252 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 1578
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
= 2888 5
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 1543 2929
imp 2887 2930
imp 2931 89
imp 2924 2932
imp 2933 89
imp 2934 89
imp 1562 2935
imp 2936 89
imp 2937 89
imp 2905 2938
imp 2939 89
imp 2940 1600
imp 2904 2941
all 2942
all 2943
all 2944
all 2945
spec 1607 272 2002
spec 2946 132 2947
spec 2841 5 2948
spec 2729 1 2949
spec 2664 117 2950
spec 2601 17 2951
mp 1599 2952 2002
mp 1560 2953 2002
mp 2506 2002 2954
intro 2955
gen 2956
mp 1610 2002 2957
intro 2958
dne 2959
intro 2960
gen 2961
intro 2962
gen 2963
gen 2964
gen 2965
gen 2966
mp 1619 2505 2967
intro 2968
imp 1497 89
= 25 132
imp 2971 89
all 2972
imp 2973 89
= 8 272
imp 2975 89
all 2976
imp 2977 89
= 132 1
imp 2978 2979
imp 2305 2980
spec 219 117 2002
spec 2981 5 2982
= 59 589
imp 2984 89
all 2985
imp 2986 89
imp 1531 2987
all 2988
imp 2989 1319
imp 1319 2989
imp 2991 89
imp 2990 2992
imp 1576 1577
all 2994
imp 2522 1879
all 2996
= 59 596
imp 2998 89
all 2999
imp 3000 89
imp 2582 3001
all 3002
= 1334 117
imp 3004 89
all 3005
imp 3006 89
imp 3003 3007
imp 3007 3003
imp 3009 89
imp 3008 3010
imp 3011 89
imp 1821 3012
imp 2997 3013
imp 1890 3014
imp 1815 3015
imp 1878 2644
all 3017
= 174 1501
imp 3019 89
all 3020
imp 3021 89
imp 3022 1864
all 3023
all 3024
s 800
* 3026 5
s 3027
= 742 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 117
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
imp 252 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
= 59 767
imp 3054 89
all 3055
imp 3056 89
imp 3053 3057
all 3058
= 1493 17
imp 3060 89
all 3061
imp 3062 89
imp 3059 3063
imp 3063 3059
imp 3065 89
imp 3064 3066
imp 3067 89
imp 1896 3068
imp 3018 3069
imp 2626 3070
imp 1889 3071
all 3072
imp 1967 1270
all 3074
= 174 1776
imp 3076 89
all 3077
imp 3078 89
imp 3079 1953
all 3080
all 3081
s 1239
* 3083 5
s 3084
= 742 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 117
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 89
imp 3082 3099
imp 3100 89
imp 3101 89
imp 252 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 574
all 3111
= 1770 17
imp 3113 89
all 3114
imp 3115 89
imp 3112 3116
imp 3116 3112
imp 3118 89
imp 3117 3119
imp 3120 89
imp 1982 3121
imp 3075 3122
imp 1224 3123
imp 1976 3124
all 3125
all 3126
imp 2813 1270
all 3128
imp 2768 574
all 3130
imp 3131 1319
imp 1319 3131
imp 3133 89
imp 3132 3134
imp 3135 89
imp 2825 3136
imp 3129 3137
imp 1224 3138
imp 2779 3139
all 3140
all 3141
all 3142
spec 1332 272 2002
spec 3143 117 3144
spec 3127 132 3145
spec 3073 5 3146
spec 3016 1 3147
= 1770 5
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
= 7 596
imp 3154 89
all 3155
imp 3156 89
imp 3153 3157
spec 636 272 2002
spec 3158 51 3159
mp 2970 3160 2002
mp 1542 3148 3161
mp 1543 3162 2002
imp 2522 1880
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 2590
imp 3169 89
imp 3170 89
imp 2508 3171
imp 3172 89
imp 3173 89
imp 2507 3174
imp 3175 89
imp 3176 2997
imp 2661 3018
all 3178
imp 1967 1408
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 1224 1982
imp 1976 3185
imp 3186 89
imp 3184 3187
imp 3188 89
imp 3189 89
imp 1407 3190
imp 3191 89
imp 3192 89
imp 1936 3193
imp 3194 89
imp 3195 3075
all 3196
all 3197
spec 1439 272 2002
spec 3198 132 3199
spec 3179 5 3200
spec 3177 1 3201
mp 1599 3202 2002
mp 2995 3163 3203
imp 3176 2589
imp 2661 2652
all 3206
imp 3195 3186
all 3208
all 3209
spec 1444 272 2002
spec 3210 132 3211
spec 3207 5 3212
spec 3205 1 3213
mp 1599 3214 2002
mp 1542 3215 3161
mp 1543 3216 2002
mp 1588 3204 3217
mp 2990 2002 2002
intro 3219
intro 3220
mp 2993 3218 3221
intro 3222
dne 3223
imp 2598 3003
imp 1878 3057
all 3226
imp 2661 3227
all 3228
imp 1967 574
all 3230
imp 3195 3231
all 3232
all 3233
spec 1451 272 2002
spec 3234 132 3235
spec 3229 117 3236
spec 3225 17 3237
mp 1560 3238 2002
mp 2989 3224 3239
mp 1319 2983 3240
imp 1576 2987
all 3242
imp 3243 2974
imp 2974 3243
imp 3245 89
imp 3244 3246
imp 1531 1532
all 3248
imp 2582 1879
all 3250
imp 2522 3001
all 3252
= 118 272
imp 3254 89
all 3255
imp 3256 89
imp 3253 3257
imp 3257 3253
imp 3259 89
imp 3258 3260
imp 3261 89
imp 1821 3262
imp 3251 3263
imp 1890 3264
imp 1815 3265
imp 2618 3057
all 3267
imp 3268 1319
imp 1319 3268
imp 3270 89
imp 3269 3271
imp 3272 89
imp 1896 3273
imp 3018 3274
imp 2626 3275
imp 1889 3276
all 3277
imp 2681 574
all 3279
imp 3280 2301
imp 2301 3280
imp 3282 89
imp 3281 3283
imp 3284 89
imp 1982 3285
imp 3075 3286
imp 1224 3287
imp 1976 3288
all 3289
all 3290
spec 3143 5 3144
spec 3291 132 3292
spec 3278 117 3293
spec 3266 17 3294
mp 1542 3295 3161
mp 1543 3296 2002
imp 2598 3251
spec 3179 117 3200
spec 3298 17 3299
mp 1560 3300 2002
mp 3249 3297 3301
imp 2598 2589
spec 3207 117 3212
spec 3303 17 3304
mp 1560 3305 2002
mp 1542 3306 3161
mp 1543 3307 2002
mp 1549 3302 3308
mp 3244 2002 2002
intro 3310
intro 3311
mp 3247 3309 3312
intro 3313
dne 3314
imp 3176 3253
spec 3229 5 3236
spec 3316 1 3317
mp 1599 3318 2002
mp 3243 3315 3319
mp 2974 3241 3320
mp 1600 2002 3321
intro 3322
imp 1576 1461
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 1471 1588
imp 1542 3329
imp 3330 89
imp 3328 3331
imp 3332 89
imp 3333 89
imp 1459 3334
imp 3335 89
imp 3336 89
imp 1561 3337
imp 3338 89
imp 1458 1223
imp 2522 1461
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 1471 1821
imp 1815 3346
imp 3347 89
imp 3345 3348
imp 3349 89
imp 3350 89
imp 3340 3351
imp 3352 89
imp 3353 89
imp 2507 3354
imp 3355 89
imp 3356 1223
imp 1878 1461
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 1471 1896
imp 1889 3363
imp 3364 89
imp 3362 3365
imp 3366 89
imp 3367 89
imp 1459 3368
imp 3369 89
imp 3370 89
imp 1845 3371
imp 3372 89
imp 3373 1405
all 3374
spec 1486 272 2002
spec 3375 5 3376
spec 3357 1 3377
imp 196 1223
= 1369 5
imp 3380 89
imp 2522 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 197 2534
imp 1815 3387
imp 3388 89
imp 3386 3389
imp 3390 89
imp 3391 89
imp 3379 3392
imp 3393 89
imp 3394 89
imp 2507 3395
imp 3396 89
subst 3397 132 0 2002 2002
mp 3339 3378 3398
subst 1612 5 0 3399 2225
imp 1458 1340
= 1048 0
imp 3402 89
imp 1531 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 1471 1549
imp 1542 3409
imp 3410 89
imp 3408 3411
imp 3412 89
imp 3413 89
imp 3401 3414
imp 3415 89
imp 3416 89
imp 1498 3417
imp 3418 89
imp 1458 1499
imp 2582 1461
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 3348
imp 3426 89
imp 3427 89
imp 3420 3428
imp 3429 89
imp 3430 89
imp 2546 3431
imp 3432 89
imp 3433 1499
spec 3375 117 3376
spec 3434 17 3435
imp 196 1499
= 2433 5
imp 3438 89
imp 2582 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
= 1816 132
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 197 3449
imp 1815 3450
imp 3451 89
imp 3444 3452
imp 3453 89
imp 3454 89
imp 3437 3455
imp 3456 89
imp 3457 89
imp 2546 3458
imp 3459 89
subst 3460 132 0 2002 2002
mp 3419 3436 3461
subst 2979 0 5 3400 3462
mp 1600 2002 3463
intro 3464
mp 1543 3323 3465
intro 3466
dne 3467
mp 1600 2002 3468
intro 3469
imp 3176 2507
imp 2661 1845
all 3472
imp 3195 1936
all 3474
all 3475
spec 1491 272 2002
spec 3476 132 3477
spec 3473 5 3478
spec 3471 1 3479
mp 1599 3480 2002
mp 1497 3481 2002
subst 1612 5 0 3482 2225
imp 2598 2546
spec 3473 117 3478
spec 3484 17 3485
mp 1560 3486 2002
mp 1497 3487 2002
subst 2979 0 5 3483 3488
mp 1600 2002 3489
intro 3490
mp 2970 3470 3491
intro 3492
dne 3493
intro 3494
intro 3495
gen 3496
gen 3497
gen 3498
gen 3499
gen 3500
gen 3501
mp 1608 2969 3502
intro 3503
mp 1404 2002 2002
intro 3505
mp 1425 2002 2002
intro 3507
intro 3508
mp 1427 2002 3509
intro 3510
dne 3511
mp 1425 3506 3512
intro 3513
mp 1413 2002 2002
intro 3515
intro 3516
mp 1427 2002 3517
intro 3518
dne 3519
mp 1413 3514 3520
intro 3521
mp 1428 2002 2002
intro 3523
intro 3524
mp 1430 2002 3525
intro 3526
dne 3527
mp 1428 3522 3528
intro 3529
mp 1407 2002 2002
intro 3531
intro 3532
mp 1430 2002 3533
intro 3534
dne 3535
mp 1407 3530 3536
intro 3537
mp 1431 2002 2002
intro 3539
intro 3540
mp 1433 2002 3541
intro 3542
dne 3543
mp 1431 3538 3544
intro 3545
mp 1406 2002 2002
intro 3547
intro 3548
mp 1433 2002 3549
intro 3550
dne 3551
mp 1406 3546 3552
intro 3553
mp 1434 3554 2002
intro 3555
intro 3556
gen 3557
gen 3558
gen 3559
gen 3560
mp 1492 3504 3561
intro 3562
mp 1458 2002 2327
intro 3564
mp 1474 2002 2002
intro 3566
intro 3567
mp 1476 2002 3568
intro 3569
dne 3570
mp 1474 3565 3571
intro 3572
mp 1466 2002 2002
intro 3574
intro 3575
mp 1476 2002 3576
intro 3577
dne 3578
mp 1466 3573 3579
intro 3580
mp 1477 2002 2002
intro 3582
intro 3583
mp 1479 2002 3584
intro 3585
dne 3586
mp 1477 3581 3587
intro 3588
mp 1459 2002 2002
intro 3590
intro 3591
mp 1479 2002 3592
intro 3593
dne 3594
mp 1459 3589 3595
intro 3596
mp 1480 2002 2002
intro 3598
intro 3599
mp 1482 2002 3600
intro 3601
dne 3602
mp 1480 3597 3603
intro 3604
mp 1457 2002 2002
intro 3606
intro 3607
mp 1482 2002 3608
intro 3609
dne 3610
mp 1457 3605 3611
intro 3612
mp 1483 3613 2002
intro 3614
gen 3615
gen 3616
gen 3617
mp 1487 3563 3618
intro 3619
spec 572 5 2002
imp 1368 1370
imp 1560 3622
imp 2582 2524
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 2537
imp 3629 89
imp 3630 89
imp 2547 3631
imp 3632 89
imp 3633 89
imp 2546 3634
imp 3635 89
imp 1531 1577
imp 3636 3637
all 3638
imp 1844 1223
imp 2603 1223
imp 1170 1864
all 3642
all 3643
imp 3644 1357
imp 3645 89
imp 3646 89
imp 252 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
= 1369 596
imp 3656 89
imp 3655 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 1891 17
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 2626 3667
imp 1889 3668
imp 3669 89
imp 3662 3670
imp 3671 89
imp 3672 89
imp 3641 3673
imp 3674 89
imp 3675 89
imp 3640 3676
imp 3677 89
imp 1806 1879
imp 3678 3679
all 3680
all 3681
imp 1935 1223
imp 1170 1953
all 3684
all 3685
imp 3686 1357
imp 3687 89
imp 3688 89
imp 252 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 1371
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
= 1977 17
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 1377 3707
imp 1976 3708
imp 3709 89
imp 3702 3710
imp 3711 89
imp 3712 89
imp 1341 3713
imp 3714 89
imp 3715 89
imp 3683 3716
imp 3717 89
imp 1878 1270
imp 3718 3719
all 3720
all 3721
all 3722
spec 1399 132 2002
spec 3723 117 3724
spec 3682 17 3725
spec 3639 5 3726
spec 3623 1 3727
mp 1393 3728 2002
mp 1214 3729 2002
mp 1270 3621 3730
intro 3731
intro 3732
gen 3733
intro 3734
gen 3735
gen 3736
gen 3737
gen 3738
mp 1452 3620 3739
intro 3740
mp 1417 2002 2002
mp 1224 3742 2002
intro 3743
mp 1425 3744 3512
intro 3745
mp 1413 3746 3520
intro 3747
mp 1428 3748 3528
intro 3749
mp 1407 3750 3536
intro 3751
mp 1431 3752 3544
intro 3753
mp 1406 3754 3552
intro 3755
mp 1434 3756 2002
intro 3757
intro 3758
intro 3759
gen 3760
gen 3761
gen 3762
gen 3763
mp 1445 3741 3764
intro 3765
intro 3730
gen 3767
intro 3768
gen 3769
gen 3770
gen 3771
gen 3772
mp 1440 3766 3773
intro 3774
* 5 17
= 3776 132
imp 1344 1189
imp 3778 89
imp 3779 89
imp 252 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
= 639 1288
imp 3789 89
all 3790
imp 3791 89
+ 1293 132
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 3800 89
imp 1520 3801
imp 3802 89
imp 3803 89
imp 252 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1531 109
imp 3812 3813
= 639 2557
imp 3815 89
all 3816
imp 3817 89
+ 2562 132
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 2554 3827
imp 3828 89
imp 3829 89
imp 252 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 2582 109
imp 3838 3839
all 3840
imp 1867 1072
imp 3842 89
imp 3843 89
imp 252 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 1878 109
imp 3852 3853
all 3854
all 3855
spec 1088 272 2002
spec 3856 117 3857
spec 3841 1 3858
spec 3814 5 3859
mp 1368 3860 2002
mp 3788 3861 2002
subst 1532 1 5 3862 2002
intro 3863
mp 1370 2002 2002
intro 3865
intro 3866
mp 1372 2002 3867
intro 3868
dne 3869
mp 1370 3864 3870
intro 3871
mp 1368 2002 2002
intro 3873
intro 3874
mp 1372 2002 3875
intro 3876
dne 3877
mp 1368 3872 3878
intro 3879
mp 1373 3880 2002
mp 3777 2002 3881
intro 3882
gen 3883
mp 1375 2002 3884
intro 3885
dne 3886
intro 3887
mp 1384 2002 2002
intro 3889
intro 3890
mp 1386 2002 3891
intro 3892
dne 3893
mp 1384 3888 3894
intro 3895
mp 1376 2002 2002
intro 3897
intro 3898
mp 1386 2002 3899
intro 3900
dne 3901
mp 1376 3896 3902
intro 3903
mp 1387 2002 2002
intro 3905
intro 3906
mp 1389 2002 3907
intro 3908
dne 3909
mp 1387 3904 3910
intro 3911
mp 1341 2002 2002
intro 3913
intro 3914
mp 1389 2002 3915
intro 3916
dne 3917
mp 1341 3912 3918
intro 3919
mp 1390 2002 2002
intro 3921
intro 3922
mp 1392 2002 3923
intro 3924
dne 3925
mp 1390 3920 3926
intro 3927
mp 1339 2002 2002
intro 3929
intro 3930
mp 1392 2002 3931
intro 3932
dne 3933
mp 1339 3928 3934
intro 3935
mp 1393 3936 2002
intro 3937
intro 3938
gen 3939
gen 3940
gen 3941
gen 3942
gen 3943
mp 1400 3775 3944
intro 3945
imp 1269 89
all 3947
imp 760 1517
all 3949
all 3950
imp 3951 854
imp 3952 89
imp 3953 89
imp 252 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
spec 912 132 2002
spec 3965 5 3966
imp 2551 1517
all 3968
all 3969
imp 3970 2571
imp 3971 89
imp 3972 89
imp 252 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 760 1792
all 3984
all 3985
imp 3986 854
imp 3987 89
imp 3988 89
imp 252 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
spec 912 272 2002
spec 4000 132 4001
* 17 596
* 4003 1
= 4004 272
imp 4005 89
all 4006
imp 4007 89
= 1816 117
imp 4009 89
all 4010
imp 4011 89
* 17 117
= 4004 4013
imp 4014 89
all 4015
imp 4016 89
* 117 767
* 4018 1
= 4019 153
imp 4020 89
all 4021
imp 4022 89
imp 4023 1895
imp 1224 4024
* 151 1
= 4026 2312
imp 4027 89
all 4028
imp 4029 89
imp 4030 917
imp 1377 4031
all 4032
spec 1233 5 2002
spec 4033 589 4034
spec 4025 17 4035
= 272 1
spec 49 17 2002
subst 3402 0 5 2226 4038
= 1 4013
refl 3776
law 4041
subst 4040 3776 132 2002 4042
subst 4037 3776 0 4039 4043
mp 1499 2002 4044
intro 4045
mp 1738 4036 4046
= 4019 5
imp 4048 89
all 4049
imp 4050 89
subst 4051 132 3776 4043 2002
mp 4017 4047 4052
mp 4012 2002 4053
intro 4054
= 4004 5
imp 4056 89
all 4057
imp 4058 89
= 4019 17
imp 4060 89
all 4061
imp 4062 89
imp 917 4051
imp 4063 4064
* 132 800
* 4066 1
= 4067 17
imp 4068 89
all 4069
imp 4070 89
= 4067 5
imp 4072 89
all 4073
imp 4074 89
imp 917 4075
imp 4071 4076
all 4077
spec 925 927 2002
spec 4078 1 4079
spec 4065 132 4080
= 174 2555
imp 4082 89
all 4083
imp 4084 89
imp 4085 1517
all 4086
all 4087
s 4066
+ 4089 1
s 866
* 4091 5
s 4092
= 4090 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 4066
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 89
imp 4088 4107
imp 4108 89
imp 4109 89
imp 252 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
= 639 589
imp 4119 89
all 4120
imp 4121 89
+ 640 1
= 4123 596
imp 4124 89
all 4125
imp 4126 89
= 174 3026
imp 4128 89
all 4129
imp 4130 89
imp 4131 1792
all 4132
all 4133
* 272 1239
s 4135
+ 4136 1
s 1286
* 4138 5
s 4139
= 4137 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 4135
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4134 4154
imp 4155 89
imp 4156 89
imp 252 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 3022 1792
all 4166
all 4167
imp 4168 3042
imp 4169 89
imp 4170 89
imp 252 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 4051
imp 4165 4180
imp 4127 4181
+ 866 1
= 4183 767
imp 4184 89
all 4185
imp 4186 89
= 174 3083
imp 4188 89
all 4189
imp 4190 89
imp 4191 1864
all 4192
all 4193
s 2555
* 4195 5
s 4196
= 639 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 132
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
imp 4210 89
imp 4194 4211
imp 4212 89
imp 4213 89
imp 252 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 3079 1864
all 4223
all 4224
imp 4225 3099
imp 4226 89
imp 4227 89
imp 252 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 917
imp 4222 4237
imp 4187 4238
all 4239
+ 1286 1
= 4241 117
imp 4242 89
all 4243
imp 4244 89
s 1501
= 174 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 1953
all 4251
all 4252
s 3026
* 4254 5
s 4255
= 639 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 132
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 4269 89
imp 4253 4270
imp 4271 89
imp 4272 89
imp 252 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 1967 917
imp 4281 4282
imp 4245 4283
all 4284
all 4285
imp 1170 2754
all 4287
all 4288
imp 4289 1189
imp 4290 89
imp 4291 89
imp 252 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 2813 917
imp 4300 4301
imp 137 4302
all 4303
all 4304
all 4305
spec 1221 589 2002
spec 4306 376 4307
spec 4286 272 4308
spec 4240 927 4309
spec 4182 1 4310
= 1493 132
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
spec 3158 117 3159
mp 4316 4317 2002
mp 4122 4311 4318
imp 1170 1517
all 4320
all 4321
imp 4322 1189
imp 4323 89
imp 4324 89
imp 252 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 1282 1792
all 4334
all 4335
imp 4336 1302
imp 4337 89
imp 4338 89
imp 252 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
* 117 1239
s 4348
+ 4349 1
= 4350 4140
imp 4351 89
all 4352
imp 4353 89
+ 4145 4348
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4134 4363
imp 4364 89
imp 4365 89
imp 252 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4347 4374
imp 760 1864
all 4376
all 4377
imp 4378 854
imp 4379 89
imp 4380 89
imp 252 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 870 1864
all 4390
all 4391
* 117 1501
s 4393
+ 4394 1
= 4395 879
imp 4396 89
all 4397
imp 4398 89
+ 884 4393
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
imp 4407 89
imp 4392 4408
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
imp 4389 4419
all 4420
spec 907 589 2002
spec 4421 117 4422
spec 4375 5 4423
mp 4333 4424 2002
mp 4118 4319 4425
mp 3981 4426 2002
mp 4059 4081 4427
imp 4179 2987
spec 4429 1 2002
mp 3981 4430 2002
mp 445 4428 4431
mp 4008 4055 4432
intro 4433
imp 4347 1532
spec 4435 5 2002
mp 4333 4436 2002
mp 3777 4434 4437
mp 89 2002 4438
intro 4439
gen 4440
mp 3983 4002 4441
intro 4442
dne 4443
mp 89 2002 4444
intro 4445
gen 4446
mp 3948 3967 4447
intro 4448
dne 4449
intro 4450
dne 4451
intro 4452
mp 1320 2002 4453
imp 4322 1357
imp 4455 89
imp 4456 89
imp 252 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
spec 4000 17 4001
= 70 272
imp 4469 89
all 4470
imp 4471 89
= 1418 17
imp 4473 89
all 4474
imp 4475 89
imp 917 1422
imp 4476 4477
all 4478
spec 925 5 2002
spec 4479 1 4480
spec 923 132 4481
imp 3970 3827
imp 4483 89
imp 4484 89
imp 252 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 1770 272
imp 4494 89
all 4495
imp 4496 89
= 4123 3028
imp 4498 89
all 4499
imp 4500 89
+ 3033 272
= 17 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
imp 4509 89
imp 4168 4510
imp 4511 89
imp 4512 89
imp 252 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4347 921
imp 4521 4522
imp 4497 4523
= 1840 589
imp 4525 89
all 4526
imp 4527 89
= 639 3085
imp 4529 89
all 4530
imp 4531 89
+ 3090 132
= 17 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 89
imp 4225 4541
imp 4542 89
imp 4543 89
imp 252 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 2551 1864
all 4553
all 4554
imp 4555 2571
imp 4556 89
imp 4557 89
imp 252 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 917
imp 4552 4567
imp 4528 4568
all 4569
= 1931 117
imp 4571 89
all 4572
imp 4573 89
= 174 1848
imp 4575 89
all 4576
imp 4577 89
imp 4578 1953
all 4579
all 4580
* 4246 5
s 4582
= 639 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 132
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
imp 4596 89
imp 4581 4597
imp 4598 89
imp 4599 89
imp 252 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 4282
imp 4574 4609
all 4610
all 4611
spec 4306 272 4307
spec 4612 117 4613
spec 4570 5 4614
spec 4524 1 4615
mp 4315 4616 2002
mp 4493 4617 2002
mp 4465 4618 2002
mp 917 4482 4619
spec 443 17 2002
spec 4435 1 2002
mp 4465 4622 2002
mp 1370 4621 4623
intro 4624
mp 445 4620 4625
mp 4472 2002 4626
intro 4627
gen 4628
mp 4467 4468 4629
intro 4630
dne 4631
intro 4632
gen 4633
intro 4634
mp 1321 4454 4635
intro 4636
intro 4637
intro 4638
intro 4639
intro 4640
gen 4641
gen 4642
gen 4643
gen 4644
gen 4645
mp 1333 3946 4646
intro 4647
spec 333 1 2002
= 132 198
imp 4650 89
all 4651
spec 203 117 2002
mp 1377 4653 2002
= 153 17
* 153 198
= 4656 225
* 151 198
* 117 198
= 4658 4659
= 151 117
imp 4660 4661
* 1128 198
= 4663 226
= 1128 5
imp 4664 4665
all 4666
spec 234 153 2002
spec 4667 17 4668
spec 4662 1 4669
= 4026 331
* 151 272
= 4672 1
* 132 117
* 4674 5
* 17 132
* 272 132
* 4677 17
= 4678 1
= 1273 2456
spec 66 132 2002
spec 4680 17 4681
subst 4679 151 4676 4682 2002
* 117 132
* 5 4684
= 1 4678
* 4684 5
* 132 272
* 4688 17
= 4689 1
* 5 132
* 117 4691
* 17 272
* 132 4693
= 4694 1
* 5 117
* 4696 132
* 4676 1
* 17 1418
= 4698 4699
* 153 1
* 117 59
= 4701 4702
all 4703
spec 86 5 2002
spec 4704 117 4705
spec 4700 132 4706
* 153 132
= 4672 2456
= 1418 2433
spec 66 117 2002
spec 4710 5 4711
refl 4708
law 4713
subst 4709 153 4696 4712 4714
= 1 4672
* 132 70
= 4026 4717
* 272 5
* 4719 1
* 272 59
= 4720 4721
all 4722
spec 86 117 2002
spec 4723 5 4724
spec 4718 132 4725
subst 4716 4708 4692 4726 4714
subst 4695 4708 4697 4715 4727
subst 4695 4697 4685 4707 4728
* 117 2312
* 272 17
* 132 4731
= 4732 1418
spec 4680 5 4681
refl 4730
law 4735
subst 4733 2312 4691 4734 4736
* 4688 1
* 132 1273
= 4738 4739
spec 4723 132 4724
spec 4740 5 4741
subst 4690 4730 4692 4737 4742
subst 4690 4692 4685 4729 4743
= 4678 1369
spec 4680 117 4681
refl 4675
law 4747
subst 4745 4674 4684 4746 4748
subst 4679 4687 4685 4744 4749
subst 4686 4675 4685 4750 4748
subst 4673 4697 4685 4707 4715
subst 4673 4685 4675 4751 4752
subst 4673 4675 4676 4683 4753
subst 4671 132 198 2002 4754
mp 4657 4670 4755
mp 4655 2002 4756
intro 4757
gen 4758
mp 4652 4654 4759
intro 4760
dne 4761
mp 914 4649 4762
intro 4763
mp 335 2002 4764
intro 4765
gen 4766
mp 1228 2002 4767
intro 4768
dne 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
mp 1234 4648 4775
intro 4776
spec 4000 1 4001
= 1418 117
imp 4779 89
all 4780
imp 4781 89
= 4123 1288
imp 4783 89
all 4784
imp 4785 89
+ 1293 272
= 17 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 4794 89
imp 1520 4795
imp 4796 89
imp 4797 89
imp 252 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
* 589 117
s 4807
+ 4808 1
= 4809 1288
imp 4810 89
all 4811
imp 4812 89
+ 1293 4807
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4813 4819
imp 4820 89
imp 4821 89
imp 1520 4822
imp 4823 89
imp 4824 89
imp 252 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
* 596 132
s 4834
+ 4835 1
= 4836 2557
imp 4837 89
all 4838
imp 4839 89
+ 2562 4834
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 2554 4849
imp 4850 89
imp 4851 89
imp 252 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 2312 1
imp 2582 4861
imp 4860 4862
= 639 3028
imp 4864 89
all 4865
imp 4866 89
+ 3033 132
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4875 89
imp 3025 4876
imp 4877 89
imp 4878 89
imp 252 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 3053 109
imp 4887 4888
all 4889
imp 1956 1072
imp 4891 89
imp 4892 89
imp 252 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 1967 109
imp 4901 4902
all 4903
all 4904
spec 1088 589 2002
spec 4905 132 4906
spec 4890 331 4907
spec 4863 17 4908
imp 588 1792
all 4910
all 4911
* 376 5
s 4913
= 4836 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 4834
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4912 4928
imp 4929 89
imp 4930 89
imp 252 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
+ 1501 596
= 174 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 1792
all 4945
all 4946
* 596 117
s 4948
+ 4949 1
+ 800 272
s 4951
* 4952 5
s 4953
= 4950 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 4948
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
imp 4967 89
imp 4947 4968
imp 4969 89
imp 4970 89
imp 252 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 1806 4979
+ 1776 589
= 174 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 1864
all 4986
all 4987
* 767 117
s 4989
+ 4990 1
+ 1239 132
s 4992
* 4993 5
s 4994
= 4991 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 4989
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
imp 5008 89
imp 4988 5009
imp 5010 89
imp 5011 89
imp 252 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 4389 5020
all 5021
= 4183 2557
imp 5023 89
all 5024
imp 5025 89
+ 2562 589
= 17 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5026 5032
imp 5033 89
imp 5034 89
imp 3970 5035
imp 5036 89
imp 5037 89
imp 252 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 760 1953
all 5047
all 5048
imp 5049 854
imp 5050 89
imp 5051 89
imp 252 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
+ 1848 589
= 174 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 1953
all 5066
all 5067
+ 1501 132
s 5069
* 5070 5
s 5071
= 1130 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 1128
= 17 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
imp 5085 89
imp 5068 5086
imp 5087 89
imp 5088 89
imp 252 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5060 5097
all 5098
all 5099
imp 4179 5100
imp 760 2754
all 5102
all 5103
imp 5104 854
imp 5105 89
imp 5106 89
imp 252 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 1124 2754
all 5116
all 5117
imp 5118 1148
imp 5119 89
imp 5120 89
imp 252 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5115 5129
all 5130
all 5131
imp 4389 5132
all 5133
spec 1165 589 2002
spec 5134 272 5135
spec 5101 117 5136
mp 5046 5137 2002
spec 5022 5 5138
spec 4980 1 5139
mp 3962 5140 2002
subst 4939 552 132 2002 5141
mp 4833 4909 5142
mp 4806 5143 2002
= 331 331
= 1418 2312
imp 5146 89
spec 5147 1 2002
refl 331
law 5149
mp 5145 5148 5150
intro 5151
subst 1277 331 17 5144 5152
mp 4782 2002 5153
intro 5154
gen 5155
mp 3964 4778 5156
intro 5157
dne 5158
mp 335 2002 5159
intro 5160
gen 5161
mp 136 2002 5162
intro 5163
dne 5164
intro 5165
intro 5166
intro 5167
gen 5168
gen 5169
gen 5170
gen 5171
gen 5172
mp 1222 4777 5173
intro 5174
+ 767 866
= 174 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 1105
all 5181
all 5182
+ 589 638
s 5184
* 5185 5
s 5186
= 1130 5187
imp 5188 89
all 5189
imp 5190 89
* 1 5187
+ 5192 1128
= 17 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5191 5198
imp 5199 89
imp 5200 89
imp 5183 5201
imp 5202 89
imp 5203 89
imp 252 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 2455 5212
all 5213
imp 1161 5214
all 5215
imp 256 1017
all 5217
all 5218
imp 5219 958
imp 5220 89
imp 5221 89
imp 252 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
+ 596 0
= 174 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 1017
all 5236
all 5237
s 4674
+ 5239 1
+ 272 0
s 5241
* 5242 5
s 5243
= 5240 5244
imp 5245 89
all 5246
imp 5247 89
* 1 5244
+ 5249 4674
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5248 5255
imp 5256 89
imp 5257 89
imp 5238 5258
imp 5259 89
imp 5260 89
imp 252 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5230 5269
all 5270
ind 1161
+ 767 0
= 174 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 1105
all 5278
all 5279
+ 589 0
s 5281
* 5282 5
s 5283
= 742 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 117
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
imp 5297 89
imp 5280 5298
imp 5299 89
imp 5300 89
imp 252 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 1 69
= 70 17
imp 256 1105
all 5312
all 5313
imp 5314 958
imp 5315 89
imp 5316 89
imp 252 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 970
spec 972 117 2002
spec 5326 1 5327
mp 5230 5328 2002
subst 2142 1 51 5329 2144
spec 53 5 2002
subst 5311 51 1 5330 5331
refl 59
law 5333
subst 5310 59 5 5332 5334
imp 588 1105
all 5336
all 5337
= 4123 4914
imp 5339 89
all 5340
imp 5341 89
+ 4919 272
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 89
imp 5338 5351
imp 5352 89
imp 5353 89
imp 252 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
+ 17 0
+ 117 0
= 1 5364
add0 17
law 5366
refl 5363
law 5368
subst 5365 5363 17 5367 5369
subst 5362 17 5363 5370 2002
subst 5309 5 59 5335 5371
intro 5372
gen 5373
mp 5271 5272 5374
imp 2401 1255
all 5376
all 5377
imp 5378 2421
imp 5379 89
imp 5380 89
imp 252 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
* 1 589
= 5 5390
imp 5391 89
imp 4465 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5389 5397
imp 870 1517
all 5399
all 5400
imp 5401 986
imp 5402 89
imp 5403 89
imp 252 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
* 1 596
= 5 5413
imp 5414 89
imp 1806 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5412 5420
all 5421
spec 1058 132 2002
spec 5422 5 5423
spec 5398 1 5424
mp 2455 5425 2002
+ 800 1286
= 174 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 1255
all 5432
all 5433
* 589 132
s 5435
+ 5436 1
+ 596 640
s 5438
* 5439 5
s 5440
= 5437 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 5435
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5434 5455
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
+ 1239 2555
= 174 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 1517
all 5472
all 5473
s 5176
* 5475 5
s 5476
= 742 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 117
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5474 5491
imp 5492 89
imp 5493 89
imp 252 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
* 331 272
* 2312 589
= 5504 1
* 117 2456
* 132 927
= 5507 1418
subst 1612 5 2456 2002 2225
refl 5506
law 5510
subst 5508 2456 5 5509 5511
* 1 874
= 1 5507
= 5507 1
* 1048 272
* 4691 1
* 5 1418
= 5517 5518
spec 86 1 2002
spec 85 117 5520
spec 5519 272 5521
= 5504 5390
spec 4710 1 4711
refl 5503
law 5525
subst 5523 331 1048 5524 5526
= 1 5504
* 2312 1
* 132 59
= 5529 5530
spec 4723 1 4724
spec 5531 272 5532
subst 5528 5503 5506 5533 5526
subst 5515 5503 5516 5527 5534
subst 5515 5516 5513 5522 5535
subst 5514 5506 5513 5536 5511
subst 5505 5516 5513 5522 5527
subst 5505 5513 5506 5537 5538
subst 5505 5506 153 5512 5539
imp 588 1517
all 5541
all 5542
* 4834 800
s 5544
+ 5545 1
= 5546 4914
imp 5547 89
all 5548
imp 5549 89
+ 4919 5544
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 5543 5559
imp 5560 89
imp 5561 89
imp 252 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
s 138
+ 132 173
+ 272 117
s 5573
= 5574 1
+ 17 132
+ 51 5576
+ 272 376
= 1 5578
= 5578 1
+ 51 17
+ 132 5581
+ 51 117
+ 272 5583
= 5584 1
+ 51 138
+ 51 5573
= 5587 309
+ 1 272
= 1334 5589
spec 15 132 2002
spec 5590 17 5591
refl 5586
law 5593
subst 5588 138 5576 5592 5594
+ 272 309
+ 51 1334
= 5596 5597
+ 589 8
+ 5 1493
= 5599 5600
all 5601
spec 34 132 2002
spec 5602 51 5603
spec 5598 17 5604
subst 5585 5586 5577 5595 5605
= 5578 1334
= 376 1
+ 17 51
+ 1 117
= 118 5610
spec 15 17 2002
spec 5611 51 5612
+ 117 51
= 1 5614
= 5614 1
s 5363
s 5364
= 5618 198
refl 5617
law 5620
subst 5619 5363 17 5367 5621
addS 17 0
law 5623
subst 5616 5617 173 5622 5624
refl 5609
law 5626
subst 5615 5609 173 5625 5627
subst 5608 5609 5581 5613 5628
refl 5572
law 5630
subst 5607 173 5581 5629 5631
subst 5580 5582 5577 5606 5632
subst 5579 5572 5577 5633 5631
+ 5576 51
+ 117 272
+ 5636 51
= 5637 1
+ 51 132
+ 17 5639
+ 117 309
+ 51 118
= 5641 5642
+ 132 8
+ 5 133
= 5644 5645
all 5646
spec 34 17 2002
spec 5647 51 5648
spec 5643 132 5649
+ 132 51
+ 17 5651
+ 272 51
+ 117 5653
= 5654 118
spec 5590 51 5591
refl 5652
law 5657
subst 5655 5651 5639 5656 5658
+ 5636 1
+ 117 1334
= 5660 5661
+ 132 5
+ 5663 1
= 5664 5644
all 5665
spec 23 17 2002
spec 5666 132 5667
spec 5662 51 5668
subst 5638 5652 5640 5659 5669
subst 5638 5640 5577 5650 5670
s 5576
= 1 5637
+ 5576 0
s 5674
+ 5636 0
s 5676
= 5677 198
add0 5576
law 5679
refl 5675
law 5681
subst 5678 5674 5576 5680 5682
addS 5576 0
law 5684
subst 5638 5675 5672 5683 5685
refl 5635
law 5687
subst 5673 5635 5672 5686 5688
= 5574 198
refl 5571
law 5691
subst 5690 138 5576 5592 5692
subst 5575 5672 5635 5689 5693
subst 5575 5635 5577 5671 5694
subst 5575 5577 5572 5634 5695
+ 800 596
= 174 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 1255
all 5702
all 5703
+ 596 272
s 5705
* 5706 5
s 5707
= 4809 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 4807
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5704 5722
imp 5723 89
imp 5724 89
imp 252 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
+ 1239 767
= 174 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 1517
all 5739
all 5740
s 1120
* 5742 5
s 5743
= 742 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 117
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
imp 5757 89
imp 5741 5758
imp 5759 89
imp 5760 89
imp 252 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
s 5734
= 174 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 1517
all 5775
all 5776
* 117 800
s 5778
+ 5779 1
s 5742
* 5781 5
s 5782
= 5780 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 5778
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
imp 5796 89
imp 5777 5797
imp 5798 89
imp 5799 89
imp 252 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5769 5808
imp 870 1792
all 5810
all 5811
= 4350 879
imp 5813 89
all 5814
imp 5815 89
+ 884 4348
= 17 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 89
imp 5812 5825
imp 5826 89
imp 5827 89
imp 252 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 3997 5836
all 5837
spec 907 272 2002
spec 5838 138 5839
spec 5809 331 5840
= 4950 5744
imp 5842 89
all 5843
imp 5844 89
+ 5749 4948
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 89
imp 5741 5854
imp 5855 89
imp 5856 89
imp 252 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 4465 5865
spec 5866 1 2002
mp 1269 5867 2002
mp 5733 5841 5868
subst 5570 5571 5572 5696 5869
subst 5502 5503 153 5540 5870
intro 5871
mp 2457 2002 2002
intro 5873
intro 5874
mp 2459 2002 5875
intro 5876
dne 5877
mp 2457 5872 5878
intro 5879
mp 1269 2002 2002
intro 5881
intro 5882
mp 2459 2002 5883
intro 5884
dne 5885
mp 1269 5880 5886
intro 5887
mp 2460 5888 2002
mp 5466 2002 5889
intro 5890
gen 5891
mp 2462 5426 5892
intro 5893
dne 5894
intro 5895
gen 5896
intro 5897
gen 5898
mp 5216 5375 5899
intro 5900
gen 5901
gen 5902
gen 5903
mp 1166 5175 5904
intro 5905
= 639 2407
imp 5907 89
all 5908
imp 5909 89
+ 2412 132
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 5918 89
imp 2404 5919
imp 5920 89
imp 5921 89
imp 252 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 2432 109
imp 5930 5931
all 5932
all 5933
imp 1087 5934
all 5935
= 639 239
imp 5937 89
all 5938
imp 5939 89
+ 244 132
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5940 5946
imp 5947 89
imp 5948 89
imp 2376 5949
imp 5950 89
imp 5951 89
imp 252 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 2387 109
imp 5960 5961
all 5962
all 5963
ind 1087
imp 5230 970
spec 972 17 2002
spec 5966 1 5967
mp 2387 5968 2002
subst 2142 1 51 5969 2144
spec 5966 5 5967
mp 5960 5971 2002
subst 2205 51 1 5970 5972
intro 5973
intro 5974
gen 5975
gen 5976
mp 5964 5965 5977
= 17 2433
imp 5979 89
imp 1730 5980
imp 5981 89
imp 5982 89
all 5983
imp 4085 1105
all 5985
all 5986
= 742 4093
imp 5988 89
all 5989
imp 5990 89
+ 4098 117
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 5987 6000
imp 6001 89
imp 6002 89
imp 252 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 1313 2458
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6011 6016
imp 870 1255
all 6018
all 6019
imp 6020 986
imp 6021 89
imp 6022 89
imp 252 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 1576 5392
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6031 6036
all 6037
spec 1058 117 2002
spec 6038 17 6039
spec 6017 5 6040
mp 5930 6041 2002
= 17 2456
imp 6043 89
imp 1313 6044
imp 6045 89
imp 6046 89
all 6047
= 639 4093
imp 6049 89
all 6050
imp 6051 89
+ 4098 132
= 17 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 89
imp 5987 6061
imp 6062 89
imp 6063 89
imp 252 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 4131 1255
all 6073
all 6074
= 742 4140
imp 6076 89
all 6077
imp 6078 89
+ 4145 117
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 6075 6088
imp 6089 89
imp 6090 89
imp 252 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 3981 5392
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6099 6104
spec 5422 117 5423
spec 6105 5 6106
mp 6072 6107 2002
= 117 17
* 17 589
= 6110 1
mp 6043 2002 2002
intro 6112
intro 6113
mp 6045 2002 6114
intro 6115
dne 6116
subst 1716 17 2456 6117 2173
= 6110 5390
imp 1285 3801
imp 6120 89
imp 6121 89
imp 252 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
= 4123 2557
imp 6131 89
all 6132
imp 6133 89
+ 2562 272
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 3970 6143
imp 6144 89
imp 6145 89
imp 252 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 3981 2205
imp 6154 6155
imp 4168 4876
imp 6157 89
imp 6158 89
imp 252 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 4179 109
imp 6167 6168
all 6169
spec 6170 5 2002
spec 6156 1 6171
= 117 273
imp 6173 89
imp 6130 6174
mp 6130 2002 2002
intro 6176
intro 6177
mp 6175 2002 6178
intro 6179
dne 6180
mp 6130 6172 6181
mp 1313 2002 2002
intro 6183
intro 6184
mp 6045 2002 6185
intro 6186
dne 6187
mp 1313 6182 6188
refl 273
law 6190
subst 6119 5 1 6189 6191
subst 6111 2456 17 6118 6192
mp 6173 2002 2002
intro 6194
intro 6195
mp 6175 2002 6196
intro 6197
dne 6198
subst 2979 273 17 6193 6199
mp 6109 2002 6200
intro 6201
gen 6202
mp 6048 6108 6203
intro 6204
dne 6205
mp 37 2002 6206
intro 6207
gen 6208
mp 5984 6042 6209
intro 6210
dne 6211
intro 6212
intro 6213
gen 6214
gen 6215
intro 6216
gen 6217
mp 5936 5978 6218
gen 6219
mp 1089 5906 6220
intro 6221
imp 5984 89
= 117 2456
imp 6224 89
imp 1313 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
* 640 17
s 6231
= 7 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 5
= 117 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
imp 6245 89
all 6246
= 272 264
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 262 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
all 6257
spec 413 5 2002
spec 6258 1 6259
spec 411 117 6260
= 132 5390
imp 6262 89
imp 3981 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
spec 6266 1 2002
= 132 245
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 243 6274
imp 6275 89
= 589 264
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 262 6281
imp 6282 89
= 589 1097
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 1096 6288
imp 6289 89
imp 6283 6290
imp 1170 6291
all 6292
all 6293
= 174 1175
imp 6295 89
all 6296
imp 6297 89
+ 1180 17
= 132 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 6294 6307
imp 6308 89
imp 6309 89
imp 6276 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
spec 1311 17 2002
* 51 17
s 6317
= 237 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 51
= 117 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
* 276 132
s 6332
= 1004 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 1002
= 272 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
imp 824 6346
imp 1001 6347
all 6348
all 6349
imp 6350 6246
imp 6351 89
imp 6352 89
imp 6331 6353
imp 6354 89
spec 6313 5 2002
mp 6331 2002 2002
= 742 2555
imp 6358 89
all 6359
imp 6360 89
= 7 461
imp 6362 89
all 6363
imp 6364 89
* 1 461
+ 6366 5
= 589 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
s 376
* 6375 272
s 6376
= 1092 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 1090
= 589 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
imp 6374 6390
imp 6361 6391
* 276 589
s 6393
= 1242 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 1240
= 596 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 605 6407
imp 4131 6408
all 6409
spec 6410 5 2002
spec 6392 1 6411
= 1770 1286
imp 6413 89
all 6414
imp 6415 89
= 742 767
imp 6417 89
all 6418
imp 6419 89
= 1840 5
imp 6421 89
all 6422
imp 6423 89
= 742 5
imp 6425 89
all 6426
imp 6427 89
imp 6424 6428
imp 6420 6429
= 639 17
imp 6431 89
all 6432
imp 6433 89
= 639 5
imp 6435 89
all 6436
imp 6437 89
imp 113 6438
imp 6434 6439
all 6440
spec 130 6 2002
spec 6441 589 6442
spec 6430 866 6443
mp 1001 6444 2002
spec 107 589 2002
mp 6416 6445 6446
mp 2401 6412 6447
mp 824 6448 2002
intro 6449
intro 6450
gen 6451
gen 6452
mp 6350 2002 6453
mp 6245 6454 2002
intro 6455
mp 6352 6357 6456
intro 6457
mp 6355 6356 6458
intro 6459
mp 6315 6316 6460
intro 6461
mp 1313 2002 6462
* 2405 17
s 6464
= 929 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 927
= 117 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
= 639 6465
imp 6479 89
all 6480
imp 6481 89
+ 6470 132
= 117 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
* 4091 117
s 6491
= 4123 6492
imp 6493 89
all 6494
imp 6495 89
* 1 6492
+ 6497 272
= 132 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
= 7 6492
imp 6506 89
all 6507
imp 6508 89
+ 6497 5
= 132 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
imp 6517 2979
imp 6505 6518
* 4138 132
s 6520
= 174 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 17
= 272 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
= 7 6521
imp 6535 89
all 6536
imp 6537 89
+ 6526 5
= 272 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6538 6544
imp 6545 89
imp 6546 109
imp 6534 6547
all 6548
= 174 461
imp 6550 89
all 6551
imp 6552 89
+ 6366 17
= 589 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6374 109
imp 6561 6562
all 6563
all 6564
= 596 539
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 537 6570
imp 6571 89
= 596 694
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 693 6577
imp 6578 89
imp 6579 109
imp 6572 6580
all 6581
all 6582
all 6583
spec 707 17 2002
spec 6584 5 6585
spec 6565 638 6586
spec 6549 117 6587
spec 6519 2456 6588
mp 6490 6589 2002
= 4123 640
imp 6591 89
all 6592
imp 6593 89
= 4183 866
imp 6595 89
all 6596
imp 6597 89
* 866 117
s 6599
= 7 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 5
= 132 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
= 837 6492
imp 6614 89
all 6615
imp 6616 89
+ 6497 835
= 132 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6613 6625
imp 6598 6626
imp 2401 6347
all 6628
spec 6629 132 2002
spec 6627 1 6630
spec 97 638 2002
mp 6594 6631 6632
mp 6245 6633 2002
mp 6478 6590 6634
mp 6224 6463 6635
intro 6636
mp 6227 6269 6637
intro 6638
mp 6268 2002 6639
intro 6640
gen 6641
mp 6247 6261 6642
intro 6643
dne 6644
intro 6645
mp 985 2002 2002
intro 6647
intro 6648
mp 987 2002 6649
intro 6650
dne 6651
mp 985 6646 6652
intro 6653
mp 873 2002 2002
intro 6655
intro 6656
mp 987 2002 6657
intro 6658
dne 6659
mp 873 6654 6660
intro 6661
mp 988 2002 2002
intro 6663
intro 6664
mp 990 2002 6665
intro 6666
dne 6667
mp 988 6662 6668
intro 6669
mp 252 2002 2002
intro 6671
intro 6672
mp 990 2002 6673
intro 6674
dne 6675
mp 252 6670 6676
intro 6677
mp 991 6678 2002
mp 6230 2002 6679
intro 6680
gen 6681
mp 993 2002 6682
intro 6683
dne 6684
mp 6223 2002 6685
intro 6686
gen 6687
mp 996 2002 6688
intro 6689
dne 6690
intro 6691
gen 6692
gen 6693
gen 6694
mp 1059 6222 6695
intro 6696
= 5 51
= 639 6318
imp 6699 89
all 6700
imp 6701 89
+ 6323 132
= 117 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6702 6708
imp 6709 89
= 7 6318
imp 6711 89
all 6712
imp 6713 89
+ 6323 5
= 117 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
= 117 1
imp 6722 6723
imp 6710 6724
* 51 117
s 6726
= 174 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 17
= 132 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
= 7 6727
imp 6741 89
all 6742
imp 6743 89
+ 6732 5
= 132 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 109
imp 6740 6753
all 6754
= 589 539
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 537 6760
imp 6761 89
= 589 694
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 693 6767
imp 6768 89
imp 6769 109
imp 6762 6770
all 6771
all 6772
all 6773
spec 707 5 2002
spec 6774 1 6775
spec 705 0 6776
spec 6755 17 6777
spec 6725 51 6778
mp 957 6779 2002
mp 252 6780 2002
intro 6781
mp 957 2002 2002
intro 6783
intro 6784
mp 959 2002 6785
intro 6786
dne 6787
mp 957 6782 6788
intro 6789
mp 945 2002 2002
intro 6791
intro 6792
mp 959 2002 6793
intro 6794
dne 6795
mp 945 6790 6796
intro 6797
mp 960 2002 2002
intro 6799
intro 6800
mp 962 2002 6801
intro 6802
dne 6803
mp 960 6798 6804
intro 6805
mp 962 2002 6673
intro 6807
dne 6808
mp 252 6806 6809
intro 6810
mp 963 6811 2002
mp 2164 2002 6812
intro 6813
gen 6814
mp 965 2002 6815
intro 6816
dne 6817
mp 6698 2002 6818
intro 6819
gen 6820
mp 968 2002 6821
intro 6822
dne 6823
intro 6824
gen 6825
gen 6826
mp 973 6697 6827
intro 6828
= 1273 117
imp 6830 89
all 6831
imp 6832 89
= 5530 17
spec 6831 59 2002
* 272 69
= 6836 1
* 4731 5
= 6838 1
= 6838 64
refl 5529
law 6841
subst 6840 2312 117 2002 6842
subst 6839 331 17 2002 6843
= 1 6838
* 4731 1
* 272 70
= 6846 6847
* 589 5
* 6849 1
* 589 59
= 6850 6851
all 6852
spec 86 132 2002
spec 6853 5 6854
spec 6848 1 6855
subst 6845 5529 5530 6856 6842
subst 6837 5529 17 6844 6857
mp 6834 6835 6858
intro 6859
mp 6833 2002 6860
intro 6861
gen 6862
mp 334 2002 6863
intro 6864
dne 6865
mp 4476 2002 6866
intro 6867
gen 6868
mp 334 2002 6869
intro 6870
dne 6871
intro 6872
intro 6873
gen 6874
gen 6875
gen 6876
mp 926 6829 6877
intro 6878
imp 997 89
all 6880
imp 6881 89
imp 911 6882
all 6883
imp 969 89
all 6885
imp 6886 89
ind 911
spec 6885 51 2002
spec 307 1 2002
mp 307 6889 6890
intro 6891
mp 6887 6888 6892
imp 2432 89
all 6894
imp 6895 89
spec 6894 1369 2002
* 117 589
s 6898
+ 6899 1
= 6900 2407
imp 6901 89
all 6902
imp 6903 89
+ 2412 6898
= 17 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 89
imp 2404 6913
imp 6914 89
imp 6915 89
imp 252 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 1047 6924
* 117 596
s 6926
+ 6927 1
= 6928 879
imp 6929 89
all 6930
imp 6931 89
+ 884 6926
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 2444 6941
imp 6942 89
imp 6943 89
imp 252 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 1119 6952
all 6953
spec 907 17 2002
spec 6954 5 6955
spec 6925 1 6956
mp 865 6957 2002
mp 904 6897 6958
intro 6959
mp 6896 2002 6960
intro 6961
gen 6962
mp 910 2002 6963
intro 6964
dne 6965
intro 6966
gen 6967
mp 6884 6893 6968
gen 6969
mp 913 6879 6970
intro 6971
* 132 589
s 6973
+ 6974 1
= 6975 2407
imp 6976 89
all 6977
imp 6978 89
+ 2412 6973
= 17 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6987 89
imp 2404 6988
imp 6989 89
imp 6990 89
imp 252 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
* 272 596
s 7000
+ 7001 1
= 7002 4093
imp 7003 89
all 7004
imp 7005 89
+ 4098 7000
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 89
imp 5987 7015
imp 7016 89
imp 7017 89
imp 252 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
= 7 458
imp 7027 89
all 7028
imp 7029 89
* 1 458
+ 7031 5
= 589 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
imp 7039 271
imp 4085 7040
all 7041
all 7042
imp 7043 89
imp 7014 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 605 271
imp 4131 7052
all 7053
all 7054
imp 7055 89
imp 6087 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
= 800 769
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 766 7069
imp 7070 89
imp 7071 271
imp 760 7072
all 7073
all 7074
imp 7075 89
imp 756 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
all 7084
all 7085
spec 792 5 2002
spec 7086 1 7087
spec 790 376 7088
spec 7064 4676 7089
* 589 767
s 7091
+ 7092 1
= 7093 4140
imp 7094 89
all 7095
imp 7096 89
+ 4145 7091
= 17 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 7105 89
imp 6075 7106
imp 7107 89
imp 7108 89
imp 252 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 4191 1517
all 7118
all 7119
* 596 800
s 7121
+ 7122 1
= 7123 4197
imp 7124 89
all 7125
imp 7126 89
+ 4202 7121
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 7120 7136
imp 7137 89
imp 7138 89
imp 252 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
= 117 245
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 243 7152
imp 7153 89
= 272 1247
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 1246 7159
imp 7160 89
imp 6254 7161
imp 4131 7162
all 7163
all 7164
= 117 7098
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7097 7170
imp 7171 89
imp 7172 89
imp 7165 7173
imp 7174 89
imp 7175 89
imp 7154 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
spec 7145 5 2002
spec 7179 1 2002
= 237 6727
imp 7184 89
all 7185
imp 7186 89
+ 6732 51
= 132 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7187 7193
imp 7194 89
= 309 866
imp 7196 89
all 7197
imp 7198 89
= 309 1286
imp 7200 89
all 7201
imp 7202 89
* 51 132
s 7204
= 7 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 5
= 272 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
imp 7218 6722
imp 7203 7219
spec 7042 0 2002
spec 7220 51 7221
spec 313 272 2002
mp 7199 7222 7223
mp 7195 7224 2002
mp 252 2002 7225
= 5 596
imp 7227 89
* 276 272
s 7229
= 1092 7230
imp 7231 89
all 7232
imp 7233 89
* 1 7230
+ 7235 1090
= 589 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7234 7241
imp 7242 89
+ 276 1
= 7244 2555
imp 7245 89
all 7246
imp 7247 89
+ 6375 1
= 7249 3026
imp 7250 89
all 7251
imp 7252 89
* 6375 589
s 7254
= 7 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 5
= 596 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
* 6375 132
s 7269
= 7 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 5
= 272 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
imp 7268 7283
imp 7253 7284
* 1 767
imp 776 7039
imp 4191 7287
all 7288
spec 7289 6 2002
spec 7285 7286 7290
= 7249 6
imp 7292 89
all 7293
imp 7294 89
imp 6428 7295
spec 180 6 2002
spec 7296 596 7297
mp 1170 7298 2002
mp 7248 7291 7299
= 742 800
imp 7301 89
all 7302
imp 7303 89
* 376 589
s 7305
= 7 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 5
= 596 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 1242 7255
imp 7320 89
all 7321
imp 7322 89
+ 7260 1240
= 596 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7319 7331
imp 7304 7332
* 276 596
s 7334
= 1504 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 1502
= 767 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 776 7348
imp 2551 7349
all 7350
spec 7351 5 2002
spec 7333 1 7352
mp 1170 7353 2002
all 7289
imp 4250 810
all 7356
all 7357
= 742 3026
imp 7359 89
all 7360
imp 7361 89
imp 701 7319
imp 7362 7363
imp 7358 7364
s 1776
= 174 7366
imp 7367 89
all 7368
imp 7369 89
* 173 800
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 1239 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
imp 7385 776
imp 7370 7386
all 7387
all 7388
imp 7039 776
imp 4191 7390
imp 7389 7391
all 7392
* 173 1239
s 7394
= 7 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 5
= 1501 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
imp 7408 809
imp 588 7409
all 7410
all 7411
imp 605 809
imp 817 7413
imp 7412 7414
all 7415
all 7416
* 173 1501
s 7418
= 7 7419
imp 7420 89
all 7421
imp 7422 89
* 1 7419
+ 7424 5
= 1776 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7423 7430
imp 7431 89
= 1239 598
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 595 7437
imp 7438 89
imp 7432 7439
imp 588 7440
all 7441
all 7442
= 767 720
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 718 7448
imp 7449 89
imp 7450 7385
imp 817 7451
imp 7443 7452
all 7453
all 7454
all 7455
* 173 1776
s 7457
= 7 7458
imp 7459 89
all 7460
imp 7461 89
* 1 7458
+ 7463 5
= 1848 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7462 7469
imp 7470 89
imp 7471 605
imp 588 7472
all 7473
all 7474
imp 824 7408
imp 817 7476
imp 7475 7477
all 7478
all 7479
all 7480
all 7481
= 1937 802
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 799 7487
imp 7488 89
imp 7489 605
imp 588 7490
all 7491
all 7492
= 1776 598
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 595 7498
imp 7499 89
imp 824 7500
imp 817 7501
imp 7493 7502
all 7503
all 7504
all 7505
all 7506
all 7507
spec 833 272 2002
spec 7508 132 7509
spec 7482 117 7510
spec 7456 17 7511
spec 7417 1286 7512
spec 7393 5 7513
spec 7365 1 7514
mp 7355 7515 2002
mp 4085 7516 2002
mp 271 7517 2002
mp 7039 7354 7518
mp 7243 7300 7519
intro 7520
= 25 767
imp 7522 89
all 7523
imp 7524 89
imp 2205 89
imp 7526 6428
imp 126 7527
spec 215 5 2002
spec 7528 596 7529
= 742 6
imp 7531 89
all 7532
imp 7533 89
imp 7534 126
spec 345 5 2002
spec 7535 596 7536
mp 4085 7537 2002
mp 7525 7530 7538
mp 7228 7539 2002
mp 1170 7521 7540
mp 1104 2002 7541
intro 7542
* 17 1239
s 7544
+ 7545 1
s 6
* 7547 132
s 7548
= 7546 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 7544
= 272 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
subst 1612 5 596 2002 2225
* 4254 132
s 7564
= 1242 7565
imp 7566 89
all 7567
imp 7568 89
* 1 7565
+ 7570 1240
= 272 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7569 7576
imp 7577 89
* 2555 117
s 7579
= 7 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 5
= 132 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
= 4241 7580
imp 7594 89
all 7595
imp 7596 89
+ 7585 596
= 132 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7597 7603
imp 7604 89
+ 2555 1
* 3026 132
s 7607
= 7606 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 767
= 272 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
= 7 7608
imp 7622 89
all 7623
imp 7624 89
+ 7613 5
= 272 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
= 596 1
imp 7633 7634
imp 7621 7635
* 3083 272
s 7637
= 174 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 17
= 589 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
= 7 7638
imp 7652 89
all 7653
imp 7654 89
+ 7643 5
= 589 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 7663 109
imp 7651 7664
all 7665
= 174 7306
imp 7667 89
all 7668
imp 7669 89
+ 7311 17
= 596 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
imp 7319 109
imp 7678 7679
all 7680
all 7681
= 767 539
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 537 7687
imp 7688 89
= 767 694
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 693 7694
imp 7695 89
imp 7696 109
imp 7689 7697
all 7698
all 7699
all 7700
spec 707 117 2002
spec 7701 17 7702
spec 7682 596 7703
spec 7666 589 7704
spec 7636 1 7705
* 2555 272
s 7707
= 4241 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 596
= 589 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
= 7606 2555
imp 7722 89
all 7723
imp 7724 89
+ 3026 1
= 7726 3026
imp 7727 89
all 7728
imp 7729 89
* 3026 589
s 7731
= 7 7732
imp 7733 89
all 7734
imp 7735 89
* 1 7732
+ 7737 5
= 596 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
imp 7745 7633
imp 7730 7746
spec 7289 596 2002
spec 7747 589 7748
spec 97 1286 2002
mp 7725 7749 7750
mp 7721 7751 2002
mp 7605 7706 7752
= 174 502
imp 7754 89
all 7755
imp 7756 89
* 1 502
+ 7758 17
= 272 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
subst 7766 5 596 2002 2002
mp 7593 7753 7767
subst 7578 589 1 7768 2002
subst 7562 596 5 7563 7769
mp 1104 2002 7770
intro 7771
mp 7228 7543 7772
intro 7773
dne 7774
intro 7775
intro 7776
gen 7777
gen 7778
mp 5987 2002 7779
mp 7014 7780 2002
intro 7781
mp 7017 7226 7782
intro 7783
mp 7020 7183 7784
intro 7785
mp 7181 7182 7786
intro 7787
intro 7788
mp 7043 2002 2002
intro 7790
intro 7791
mp 7045 2002 7792
intro 7793
dne 7794
mp 7043 7789 7795
intro 7796
mp 7014 2002 2002
intro 7798
intro 7799
mp 7045 2002 7800
intro 7801
dne 7802
mp 7014 7797 7803
intro 7804
mp 7046 7805 2002
mp 7147 2002 7806
intro 7807
gen 7808
mp 7048 2002 7809
intro 7810
dne 7811
mp 7117 2002 7812
intro 7813
gen 7814
mp 7051 7090 7815
intro 7816
dne 7817
intro 7818
mp 756 2002 2002
intro 7820
intro 7821
mp 855 2002 7822
intro 7823
dne 7824
mp 756 7819 7825
intro 7826
mp 853 2002 2002
intro 7828
intro 7829
mp 855 2002 7830
intro 7831
dne 7832
mp 853 7827 7833
intro 7834
mp 856 2002 2002
intro 7836
intro 7837
mp 858 2002 7838
intro 7839
dne 7840
mp 856 7835 7841
intro 7842
mp 858 2002 6673
intro 7844
dne 7845
mp 252 7843 7846
intro 7847
mp 859 7848 2002
mp 7026 2002 7849
intro 7850
gen 7851
mp 861 2002 7852
intro 7853
dne 7854
mp 6999 2002 7855
intro 7856
gen 7857
mp 864 2002 7858
intro 7859
dne 7860
intro 7861
gen 7862
gen 7863
gen 7864
mp 908 6972 7865
intro 7866
* 376 596
s 7868
= 7 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 5
= 767 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
imp 7882 89
all 7883
imp 809 89
all 7885
imp 7886 89
= 1239 264
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 262 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
all 7897
spec 413 589 2002
spec 7898 272 7899
spec 7887 5 7900
= 174 7869
imp 7902 89
all 7903
imp 7904 89
+ 7874 17
= 767 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
* 638 767
s 7914
= 7 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 5
= 800 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
* 638 589
s 7929
= 174 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 17
= 596 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
= 7 7930
imp 7944 89
all 7945
imp 7946 89
+ 7935 5
= 596 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 109
imp 7943 7956
* 640 596
s 7958
= 174 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 17
= 767 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
= 7 7959
imp 7973 89
all 7974
imp 7975 89
+ 7964 5
= 767 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
imp 7984 109
imp 7972 7985
all 7986
* 376 767
s 7988
= 174 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 17
= 800 7995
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
= 800 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8006 8012
imp 8013 89
imp 8014 109
imp 8002 8015
all 8016
all 8017
= 1239 539
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 537 8023
imp 8024 89
= 1239 694
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 693 8030
imp 8031 89
imp 8032 109
imp 8025 8033
all 8034
all 8035
all 8036
spec 707 272 2002
spec 8037 132 8038
spec 8018 17 8039
spec 7987 1 8040
spec 7957 5 8041
= 742 132
imp 8043 89
all 8044
imp 8045 89
= 639 272
imp 8047 89
all 8048
imp 8049 89
imp 7928 7955
imp 8050 8051
imp 760 7386
all 8053
spec 8054 17 2002
spec 8052 1 8055
mp 8046 8056 2002
mp 7882 8057 2002
mp 6374 8042 8058
mp 6561 8059 2002
subst 7928 1 5 8060 2002
mp 7913 2002 8061
intro 8062
gen 8063
mp 7884 7901 8064
intro 8065
dne 8066
intro 8067
intro 8068
intro 8069
gen 8070
gen 8071
gen 8072
gen 8073
gen 8074
gen 8075
gen 8076
mp 834 7867 8077
intro 8078
imp 441 361
imp 322 8080
all 8081
+ 272 17
+ 8083 1
= 8084 5
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
imp 8091 89
imp 322 8092
imp 8093 89
imp 8094 89
all 8095
+ 589 117
+ 8097 1
= 8098 5
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 364 8103
imp 8104 89
imp 8105 89
imp 322 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
spec 374 118 2002
spec 8111 5 8112
imp 809 271
imp 1001 8114
all 8115
all 8116
imp 8117 89
imp 1071 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 776 727
imp 760 8127
all 8128
all 8129
imp 8130 89
all 8131
imp 2978 361
imp 322 8133
all 8134
= 1493 5
imp 8136 89
all 8137
imp 8138 89
imp 809 727
imp 1001 8140
all 8141
all 8142
imp 8143 89
all 8144
imp 8145 89
imp 8139 8146
imp 8135 8147
imp 322 8148
imp 7385 727
imp 588 8150
all 8151
all 8152
imp 8153 89
all 8154
imp 8155 89
imp 3152 8156
imp 364 8157
imp 322 8158
all 8159
= 1501 598
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 595 8165
imp 8166 89
imp 8167 727
imp 588 8168
all 8169
all 8170
imp 8171 89
all 8172
imp 8173 89
imp 6424 8174
imp 364 8175
imp 322 8176
all 8177
all 8178
spec 740 132 2002
spec 8179 117 8180
spec 8160 17 8181
spec 8149 1 8182
mp 322 8183 2002
mp 8082 8184 2002
= 1334 8083
imp 8186 89
all 8187
imp 8188 89
= 1493 8097
imp 8190 89
all 8191
imp 8192 89
imp 8102 8139
imp 8193 8194
imp 113 3152
imp 3116 8196
all 8197
spec 130 132 2002
spec 8198 5663 8199
spec 8195 1 8200
= 5663 5663
spec 8187 5 2002
refl 5663
law 8204
mp 8202 8203 8205
intro 8206
mp 8189 8201 8207
mp 8088 8208 2002
mp 2305 8185 8209
= 4123 1175
imp 8211 89
all 8212
imp 8213 89
+ 1180 272
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 7385 271
imp 1170 8223
all 8224
all 8225
imp 8226 89
imp 8222 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
* 640 117
s 8236
= 639 8237
imp 8238 89
all 8239
imp 8240 89
* 1 8237
+ 8242 132
= 5 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8241 8248
imp 8249 89
= 132 7032
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 7030 8255
imp 8256 89
= 117 7032
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 7030 8262
imp 8263 89
imp 8257 8264
imp 1001 8265
all 8266
all 8267
imp 8268 89
imp 8250 8269
imp 8270 89
imp 8271 89
all 8272
imp 2978 493
imp 322 8274
all 8275
= 8 589
imp 8277 89
all 8278
imp 8279 89
imp 8280 574
imp 322 8281
all 8282
* 866 132
s 8284
= 174 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 17
= 5 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
= 272 598
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 595 8303
imp 8304 89
imp 8305 612
imp 1170 8306
all 8307
all 8308
imp 8309 89
imp 8298 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 357 8315
imp 8283 8316
imp 570 8317
imp 357 445
imp 322 8319
all 8320
= 5 6554
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 6553 8326
imp 8327 89
= 589 769
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 766 8333
imp 8334 89
= 117 769
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 766 8340
imp 8341 89
imp 8335 8342
imp 588 8343
all 8344
all 8345
imp 8346 89
imp 8328 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 441 8352
imp 8321 8353
imp 437 8354
all 8355
spec 628 1 2002
spec 627 5 8357
spec 8356 117 8358
spec 8318 17 8359
mp 318 8360 2002
mp 8276 8361 2002
= 8098 17
imp 8363 89
all 8364
imp 8365 89
= 118 8097
imp 8367 89
all 8368
imp 8369 89
+ 596 132
= 133 8371
imp 8372 89
all 8373
imp 8374 89
+ 8371 1
= 8376 5
imp 8377 89
all 8378
imp 8379 89
imp 8380 712
imp 8375 8381
spec 2308 8083 2309
spec 8382 5 8383
+ 17 272
= 8385 8083
spec 8368 272 2002
spec 5611 272 5612
mp 8386 8387 8388
intro 8389
mp 8370 8384 8390
mp 8366 8391 2002
mp 122 8362 8392
= 4183 1288
imp 8394 89
all 8395
imp 8396 89
+ 1293 589
= 17 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
imp 7408 271
imp 1282 8406
all 8407
all 8408
imp 8409 89
imp 8405 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
spec 8416 1 2002
imp 809 8264
imp 1001 8420
all 8421
all 8422
imp 8423 89
imp 8250 8424
imp 8425 89
spec 8230 17 2002
mp 8250 2002 2002
= 272 7312
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 7310 8433
imp 8434 89
= 132 7312
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 7310 8440
imp 8441 89
imp 8435 8442
imp 6420 8443
= 272 769
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 766 8449
imp 8450 89
imp 8335 8451
imp 1282 8452
all 8453
spec 8454 5 2002
spec 8444 1 8455
mp 1001 8456 2002
* 376 800
s 8458
= 7 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 5
= 1239 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8472 8435
imp 6420 8473
imp 7408 8335
imp 1282 8475
all 8476
spec 8477 5 2002
spec 8474 1 8478
mp 1001 8479 2002
mp 809 8480 2002
mp 8257 8457 8481
intro 8482
intro 8483
gen 8484
gen 8485
mp 8423 8428 8486
intro 8487
mp 8426 8427 8488
intro 8489
mp 8232 8419 8490
intro 8491
intro 8492
mp 8268 2002 2002
intro 8494
intro 8495
mp 8270 2002 8496
intro 8497
dne 8498
mp 8268 8493 8499
intro 8500
intro 8428
intro 8502
mp 8270 2002 8503
intro 8504
dne 8505
mp 8250 8501 8506
intro 8507
mp 8271 8508 2002
mp 8418 2002 8509
intro 8510
gen 8511
mp 8273 8393 8512
intro 8513
dne 8514
mp 8235 2002 8515
intro 8516
gen 8517
mp 8132 8210 8518
intro 8519
dne 8520
intro 8521
mp 8088 2002 2002
intro 8523
intro 8524
mp 8090 2002 8525
intro 8526
dne 8527
mp 8088 8522 8528
intro 8529
mp 8082 2002 2002
intro 8531
intro 8532
mp 8090 2002 8533
intro 8534
dne 8535
mp 8082 8530 8536
intro 8537
mp 8091 2002 2002
intro 8539
intro 8540
mp 8093 2002 8541
intro 8542
dne 8543
mp 8091 8538 8544
intro 8545
mp 322 2002 2002
intro 8547
intro 8548
mp 8093 2002 8549
intro 8550
dne 8551
mp 322 8546 8552
intro 8553
mp 8094 8554 2002
mp 8126 2002 8555
intro 8556
gen 8557
mp 8096 8113 8558
intro 8559
dne 8560
gen 8561
gen 8562
gen 8563
gen 8564
mp 793 8079 8565
intro 8566
= 174 132
imp 8568 89
all 8569
imp 8570 89
imp 776 8264
imp 8571 8572
all 8573
all 8574
imp 8575 89
all 8576
imp 8577 89
imp 357 8578
all 8579
= 25 17
imp 8581 89
all 8582
imp 8583 89
spec 8579 5 2002
spec 97 5 2002
mp 8584 8585 8586
intro 8587
= 174 638
imp 8589 89
all 8590
imp 8591 89
imp 8592 8572
all 8593
all 8594
imp 8595 89
all 8596
imp 8597 89
imp 500 8598
imp 8579 8599
all 8600
= 2 17
imp 8602 89
all 8603
imp 8604 89
imp 256 728
all 8606
all 8607
imp 8608 89
all 8609
imp 8610 89
imp 8605 8611
ind 8579
= 0 264
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 262 8618
imp 8619 89
imp 7039 8620
imp 256 8621
all 8622
all 8623
spec 8609 0 2002
= 174 17
imp 8626 89
all 8627
imp 8628 89
spec 186 5 2002
= 742 0
imp 8631 89
all 8632
imp 8633 89
imp 102 6428
imp 8634 8635
spec 6441 0 6442
spec 8636 5 8637
mp 256 8638 2002
spec 102 5 2002
mp 8605 8639 8640
mp 8629 8630 8641
intro 8642
dne 8643
intro 8644
intro 8645
gen 8646
gen 8647
mp 8624 8625 8648
intro 8649
intro 8650
mp 8612 8613 8651
mp 357 2002 2002
= 174 640
imp 8654 89
all 8655
imp 8656 89
imp 809 612
imp 8657 8658
all 8659
all 8660
imp 8661 89
all 8662
imp 8663 89
imp 7319 89
all 8665
imp 776 89
all 8667
imp 8668 89
= 800 264
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 262 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
all 8679
spec 413 272 2002
spec 8680 132 8681
spec 8669 5 8682
imp 7385 8342
imp 870 8684
all 8685
all 8686
imp 8687 89
all 8688
imp 8689 89
* 638 272
s 8691
= 174 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 17
= 5 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8451 8342
imp 760 8706
all 8707
all 8708
imp 8709 89
imp 8705 8710
imp 8711 89
imp 8712 89
all 8713
= 309 272
imp 8715 89
all 8716
imp 8717 89
imp 2978 2987
imp 322 8719
all 8720
* 640 589
s 8722
= 174 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 17
= 5 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
= 589 802
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 799 8741
imp 8742 89
= 117 802
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 799 8748
imp 8749 89
imp 8743 8750
imp 1001 8751
all 8752
all 8753
imp 8754 89
imp 8736 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 2978 8760
imp 8721 8761
imp 8718 8762
= 309 589
imp 8764 89
all 8765
imp 8766 89
imp 357 3001
imp 322 8768
all 8769
= 5 7906
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 7905 8775
imp 8776 89
= 596 7378
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 7376 8782
imp 8783 89
= 117 7378
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 7376 8789
imp 8790 89
imp 8784 8791
imp 588 8792
all 8793
all 8794
imp 8795 89
imp 8777 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8280 8801
imp 8770 8802
imp 8767 8803
all 8804
= 767 598
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 595 8810
imp 8811 89
imp 8812 612
imp 588 8813
all 8814
all 8815
imp 8816 89
imp 584 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 357 8822
imp 577 8823
imp 570 8824
all 8825
all 8826
spec 628 5 2002
spec 8827 117 8828
spec 8805 17 8829
spec 8763 1 8830
mp 437 8831 2002
= 8 596
imp 8833 89
all 8834
imp 8835 89
imp 8836 2987
imp 322 8837
spec 8838 1 2002
mp 322 8839 2002
= 133 589
imp 8841 89
all 8842
imp 8843 89
= 25 272
imp 8845 89
all 8846
imp 8847 89
imp 2305 113
imp 8848 8849
spec 130 1 2002
spec 129 117 8851
spec 8850 272 8852
mp 441 8853 2002
mp 8844 8854 2002
mp 8280 8840 8855
intro 8856
intro 8857
gen 8858
mp 448 8832 8859
= 1770 132
imp 8861 89
all 8862
imp 8863 89
imp 6424 113
imp 7525 8865
spec 129 589 8851
spec 8866 117 8867
* 638 596
s 8869
= 7 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 5
= 767 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
= 8 767
imp 8884 89
all 8885
imp 8886 89
imp 8883 8887
= 8 800
imp 8889 89
all 8890
imp 8891 89
imp 809 8892
all 8893
= 8 1239
imp 8895 89
all 8896
imp 8897 89
imp 7894 8898
all 8899
all 8900
spec 633 589 2002
spec 8901 272 8902
spec 8894 17 8903
spec 8888 1 8904
mp 7319 8905 2002
mp 8836 8868 8906
mp 8864 8907 2002
mp 441 8860 8908
imp 7408 8750
imp 2401 8910
all 8911
all 8912
imp 8913 89
all 8914
imp 8915 89
spec 8914 1 2002
= 5 272
imp 8918 89
= 742 596
imp 8920 89
all 8921
imp 8922 89
= 589 8007
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8006 8928
imp 8929 89
= 132 8007
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8006 8935
imp 8936 89
imp 8930 8937
imp 8923 8938
= 272 7378
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 7376 8944
imp 8945 89
imp 8784 8946
imp 1170 8947
all 8948
spec 8949 5 2002
spec 8939 1 8950
mp 760 8951 2002
* 376 1239
s 8953
= 7 8954
imp 8955 89
all 8956
imp 8957 89
* 1 8954
+ 8959 5
= 1501 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8958 8965
imp 8966 89
imp 8967 8930
imp 8923 8968
imp 7432 8784
imp 1170 8970
all 8971
spec 8972 5 2002
spec 8969 1 8973
mp 760 8974 2002
mp 7385 8975 2002
mp 8451 8952 8976
intro 8977
= 25 589
imp 8979 89
all 8980
imp 8981 89
spec 7528 272 7529
spec 7535 272 7536
mp 870 8984 2002
mp 8982 8983 8985
mp 8919 8986 2002
mp 760 8978 8987
mp 8342 2002 8988
intro 8989
* 6 767
s 8991
= 174 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 17
= 132 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
subst 1612 5 272 2002 2225
* 866 800
s 9007
= 7 9008
imp 9009 89
all 9010
imp 9011 89
* 1 9008
+ 9013 5
= 1239 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9012 9019
imp 9020 89
* 1286 767
s 9022
= 7 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 5
= 132 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
= 639 9008
imp 9037 89
all 9038
imp 9039 89
+ 9013 132
= 1239 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
* 1286 1239
s 9049
= 4123 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 272
= 1501 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
= 7 9050
imp 9064 89
all 9065
imp 9066 89
+ 9055 5
= 1501 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 2979
imp 9063 9076
* 2555 1501
s 9078
= 174 9079
imp 9080 89
all 9081
imp 9082 89
* 1 9079
+ 9084 17
= 1776 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 9083 9090
imp 9091 89
= 7 9079
imp 9093 89
all 9094
imp 9095 89
+ 9084 5
= 1776 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9096 9102
imp 9103 89
imp 9104 109
imp 9092 9105
all 9106
* 376 1776
s 9108
= 174 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 17
= 1848 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
= 7 9109
imp 9123 89
all 9124
imp 9125 89
+ 9114 5
= 1848 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9134 109
imp 9122 9135
all 9136
all 9137
= 1937 539
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 537 9143
imp 9144 89
= 1937 694
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 693 9150
imp 9151 89
imp 9152 109
imp 9145 9153
all 9154
all 9155
all 9156
spec 707 800 2002
spec 9157 767 9158
spec 9138 272 9159
spec 9107 117 9160
spec 9077 1 9161
mp 9048 9162 2002
mp 9021 9163 2002
subst 9036 117 1 9164 2002
intro 9165
* 6 1239
s 9167
= 174 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 17
= 1501 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
= 1 589
refl 272
law 9183
subst 9182 272 5 9006 9184
subst 9181 5 272 9185 2002
mp 9021 9166 9186
subst 9005 272 5 9006 9187
mp 8342 2002 9188
intro 9189
mp 8919 8990 9190
intro 9191
dne 9192
intro 9193
intro 9194
gen 9195
gen 9196
mp 8687 8917 9197
intro 9198
intro 9199
mp 8709 2002 2002
intro 9201
intro 9202
mp 8711 2002 9203
intro 9204
dne 9205
mp 8709 9200 9206
intro 9207
mp 8705 2002 2002
intro 9209
intro 9210
mp 8711 2002 9211
intro 9212
dne 9213
mp 8705 9208 9214
intro 9215
mp 8712 9216 2002
mp 8916 2002 9217
intro 9218
gen 9219
mp 8714 8909 9220
intro 9221
dne 9222
mp 8690 2002 9223
intro 9224
gen 9225
mp 8666 8683 9226
intro 9227
dne 9228
mp 8664 2002 9229
intro 9230
gen 9231
mp 8577 8653 9232
intro 9233
dne 9234
intro 9235
= 25 173
imp 9237 89
all 9238
imp 9239 89
imp 191 113
imp 9240 9241
spec 129 198 8851
spec 9242 17 9243
spec 107 1 2002
mp 107 9244 9245
mp 500 9246 2002
mp 357 9236 9247
intro 9248
intro 9249
gen 9250
mp 8601 8652 9251
mp 8580 8588 9252
intro 9253
intro 9254
intro 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 741 8567 9260
intro 9261
+ 547 5
= 9263 272
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 693 9268
imp 9269 89
+ 547 17
= 9271 272
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 537 9276
imp 9277 89
= 742 8692
imp 9279 89
all 9280
imp 9281 89
* 8692 1
+ 9283 117
= 9284 589
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9282 9289
imp 9290 89
= 7 8692
imp 9292 89
all 9293
imp 9294 89
+ 9283 5
= 9296 589
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9303 2205
imp 9291 9304
* 8723 1
+ 9306 17
= 9307 596
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 8727 9312
imp 9313 89
= 7 8723
imp 9315 89
all 9316
imp 9317 89
+ 9306 5
= 9319 596
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9318 9324
imp 9325 89
imp 9326 109
imp 9314 9327
all 9328
= 664 767
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 663 9334
imp 9335 89
= 382 767
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 380 9341
imp 9342 89
imp 9343 109
imp 9336 9344
all 9345
all 9346
spec 683 132 2002
spec 9347 257 9348
spec 9329 5 9349
spec 9305 1 9350
+ 8697 5
= 589 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9295 9357
imp 9358 89
imp 9359 9303
* 591 1
+ 9361 5
= 9362 596
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 595 9367
imp 9368 89
imp 605 9369
all 9370
= 767 264
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 262 9376
imp 9377 89
= 396 767
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 262 9383
imp 9384 89
imp 9378 9385
all 9386
all 9387
spec 688 132 2002
spec 9388 117 9389
spec 9371 17 9390
spec 9360 5 9391
mp 546 9392 2002
mp 9278 9351 9393
spec 9360 1 9391
mp 701 9395 2002
mp 9270 9394 9396
intro 9397
intro 9398
gen 9399
gen 9400
gen 9401
gen 9402
gen 9403
mp 708 9262 9404
intro 9405
mp 262 2002 2002
intro 9407
intro 9408
mp 270 2002 9409
intro 9410
dne 9411
mp 262 2002 9412
mp 268 2002 2002
intro 9414
intro 9415
mp 270 2002 9416
intro 9417
dne 9418
spec 9273 1 2002
* 505 5
+ 9421 17
= 9422 1
= 1 272
refl 132
law 9425
subst 9424 132 264 2002 9426
= 9422 42
= 547 538
spec 66 258 2002
spec 9429 1 9430
refl 396
law 9432
subst 9428 395 263 9431 9433
subst 9423 264 132 9427 9434
mp 397 9420 9435
intro 9436
mp 9275 2002 9437
intro 9438
gen 9439
mp 267 9419 9440
intro 9441
dne 9442
mp 400 9413 9443
intro 9444
intro 9445
gen 9446
gen 9447
gen 9448
gen 9449
mp 689 9406 9450
intro 9451
imp 650 89
all 9453
+ 645 17
= 646 9455
+ 1 132
= 9457 5610
= 132 117
imp 9458 9459
= 5589 13
= 272 5
imp 9461 9462
all 9463
spec 46 117 2002
spec 9464 17 9465
spec 9460 645 9466
+ 6231 132
= 9468 1
= 589 1
* 640 1
+ 9471 117
+ 6231 117
= 9472 9473
= 742 640
imp 9475 89
all 9476
imp 9477 89
= 639 866
imp 9479 89
all 9480
imp 9481 89
+ 1021 117
= 9483 589
+ 9471 132
= 9485 589
imp 9486 209
imp 9484 9487
imp 9482 9488
= 4123 1286
imp 9490 89
all 9491
imp 9492 89
+ 1174 132
= 9494 596
* 866 1
+ 9496 272
= 9497 596
imp 9498 209
imp 9495 9499
imp 9493 9500
all 9501
= 4183 2555
imp 9503 89
all 9504
imp 9505 89
+ 1287 272
= 9507 767
* 1286 1
+ 9509 17
= 9510 767
imp 9511 209
imp 9508 9512
imp 9506 9513
all 9514
all 9515
= 639 3026
imp 9517 89
all 9518
imp 9519 89
+ 2556 117
= 9521 800
* 2555 1
+ 9523 17
= 9524 800
imp 9525 209
imp 9522 9526
imp 9520 9527
all 9528
all 9529
all 9530
= 646 1239
= 649 1239
imp 9533 209
imp 9532 9534
imp 644 9535
all 9536
all 9537
all 9538
all 9539
spec 658 272 2002
spec 9540 132 9541
spec 9531 17 9542
spec 9516 117 9543
spec 9502 1 9544
spec 9489 5 9545
mp 9478 9546 2002
mp 650 9547 2002
mp 647 9548 2002
mp 113 2209 9549
= 4123 866
imp 9551 89
all 9552
imp 9553 89
= 9468 589
= 9472 589
imp 9556 357
imp 9555 9557
imp 9554 9558
= 4183 1286
imp 9560 89
all 9561
imp 9562 89
+ 1174 272
= 9564 596
+ 9496 132
= 9566 596
imp 9567 209
imp 9565 9568
imp 9563 9569
all 9570
= 4241 2555
imp 9572 89
all 9573
imp 9574 89
+ 1287 589
= 9576 767
imp 9577 9512
imp 9575 9578
all 9579
all 9580
spec 9531 117 9542
spec 9581 17 9582
spec 9571 5 9583
spec 9559 1 9584
mp 644 9585 2002
mp 647 9586 2002
mp 650 9587 2002
mp 209 9550 9588
subst 1612 5 1 9589 2225
subst 2142 1 5 9590 2144
refl 9455
law 9592
subst 9474 5 1 9591 9593
= 1 9483
refl 649
law 9596
subst 9595 649 272 2002 9597
subst 9470 649 9455 9594 9598
subst 9469 272 9455 9599 2002
mp 9456 9467 9600
mp 6109 2002 9601
intro 9602
gen 9603
mp 9454 2002 9604
intro 9605
dne 9606
mp 37 2002 9607
intro 9608
gen 9609
mp 667 2002 9610
intro 9611
dne 9612
intro 9613
mp 675 2002 2002
intro 9615
intro 9616
mp 677 2002 9617
intro 9618
dne 9619
mp 675 9614 9620
intro 9621
mp 380 2002 2002
intro 9623
intro 9624
mp 677 2002 9625
intro 9626
dne 9627
mp 380 9622 9628
intro 9629
mp 678 9630 2002
intro 9631
mp 668 2002 2002
intro 9633
intro 9634
mp 670 2002 9635
intro 9636
dne 9637
mp 668 9632 9638
intro 9639
mp 663 2002 2002
intro 9641
intro 9642
mp 670 2002 9643
intro 9644
dne 9645
mp 663 9640 9646
intro 9647
mp 671 9648 2002
intro 9649
intro 9650
gen 9651
gen 9652
gen 9653
gen 9654
mp 684 9452 9655
intro 9656
s 9468
+ 9658 1
= 9659 9468
imp 9660 89
all 9661
imp 9662 89
spec 186 646 2002
+ 9483 1
= 9665 9468
imp 9666 89
all 9667
imp 9668 89
= 9659 9483
imp 9670 89
all 9671
imp 9672 89
+ 6599 272
s 9674
+ 9675 1
* 866 17
+ 9677 132
= 9676 9678
imp 9679 89
all 9680
imp 9681 89
+ 9678 1
= 9683 5
imp 9684 89
all 9685
imp 9686 89
= 9676 5
imp 9688 89
all 9689
imp 9690 89
imp 9687 9691
imp 9682 9692
* 1286 132
+ 9694 589
s 9695
+ 9696 1
= 9697 17
imp 9698 89
all 9699
imp 9700 89
= 9697 5
imp 9702 89
all 9703
imp 9704 89
imp 113 9705
imp 9701 9706
all 9707
s 646
spec 130 9709 2002
spec 9708 649 9710
spec 9693 646 9711
+ 6231 640
+ 9713 1
= 9714 9483
imp 9715 89
all 9716
imp 9717 89
= 9659 9713
imp 9719 89
all 9720
imp 9721 89
+ 6599 866
= 9676 9723
imp 9724 89
all 9725
imp 9726 89
+ 9723 1
= 9728 5
imp 9729 89
all 9730
imp 9731 89
imp 9732 9691
imp 9727 9733
+ 645 638
spec 9708 9735 9710
spec 9734 649 9736
+ 6231 638
+ 9738 1
= 9739 9713
imp 9740 89
all 9741
imp 9742 89
= 9659 9738
imp 9744 89
all 9745
imp 9746 89
+ 6599 640
= 9676 9748
imp 9749 89
all 9750
imp 9751 89
+ 9748 1
= 9753 5
imp 9754 89
all 9755
imp 9756 89
imp 9757 9691
imp 9752 9758
+ 645 376
spec 9708 9760 9710
spec 9759 9735 9761
= 9709 9760
= 9658 1
imp 9764 9691
spec 115 9709 2002
spec 9765 9760 9766
= 1 9738
addS 645 117
law 9769
refl 9760
law 9771
subst 9768 9760 9709 9770 9772
mp 9763 9767 9773
mp 9747 9762 9774
+ 6231 1
= 9776 6231
imp 9777 89
all 9778
imp 9779 89
+ 6599 1
= 9781 6599
imp 9782 89
all 9783
imp 9784 89
= 4123 5
imp 9786 89
all 9787
imp 9788 89
+ 6599 5
= 9753 9790
imp 9791 89
all 9792
imp 9793 89
imp 9789 9794
imp 9785 9795
+ 9694 1
= 9797 9694
imp 9798 89
all 9799
imp 9800 89
+ 9694 17
+ 9802 1
+ 9694 5
= 9803 9804
imp 9805 89
all 9806
imp 9807 89
imp 113 9808
imp 9801 9809
all 9810
+ 7707 1
= 9812 117
imp 9813 89
all 9814
imp 9815 89
+ 7707 17
+ 9817 1
= 9818 140
imp 9819 89
all 9820
imp 9821 89
imp 113 9822
imp 9816 9823
all 9824
all 9825
spec 149 645 2002
spec 9826 645 9827
spec 9811 376 9828
spec 9796 638 9829
spec 97 645 2002
mp 9780 9830 9831
mp 644 9832 2002
mp 9743 9775 9833
mp 9722 9737 9834
+ 1021 1
= 9836 9483
imp 9837 89
all 9838
imp 9839 89
= 9714 1021
imp 9841 89
all 9842
imp 9843 89
= 9728 9677
imp 9845 89
all 9846
imp 9847 89
+ 9677 1
= 9849 5
imp 9850 89
all 9851
imp 9852 89
imp 9853 9732
imp 9848 9854
+ 9694 1286
+ 9856 1
= 9857 17
imp 9858 89
all 9859
imp 9860 89
= 9857 5
imp 9862 89
all 9863
imp 9864 89
imp 113 9865
imp 9861 9866
all 9867
spec 130 9735 2002
spec 9868 648 9869
spec 9855 649 9870
* 640 173
+ 9872 1
= 9873 1021
imp 9874 89
all 9875
imp 9876 89
= 9714 9872
imp 9878 89
all 9879
imp 9880 89
* 866 376
= 9728 9882
imp 9883 89
all 9884
imp 9885 89
+ 9882 1
= 9887 5
imp 9888 89
all 9889
imp 9890 89
imp 9891 9732
imp 9886 9892
* 638 6
spec 9868 9894 9869
spec 9893 648 9895
= 9735 9894
= 9713 1
imp 9898 9732
spec 115 9735 2002
spec 9899 9894 9900
= 1 9872
mulS 638 5
law 9903
refl 9894
law 9905
subst 9902 9894 9735 9904 9906
mp 9897 9901 9907
mp 9881 9896 9908
= 9887 1174
imp 9910 89
all 9911
imp 9912 89
imp 6428 9913
imp 6598 9914
= 4241 1286
imp 9916 89
all 9917
imp 9918 89
* 1286 17
+ 9920 1
= 9921 1287
imp 9922 89
all 9923
imp 9924 89
imp 113 9925
imp 9919 9926
all 9927
= 7606 117
imp 9929 89
all 9930
imp 9931 89
* 2555 17
+ 9933 1
= 9934 153
imp 9935 89
all 9936
imp 9937 89
imp 113 9938
imp 9932 9939
all 9940
all 9941
spec 162 638 2002
spec 9942 638 9943
spec 9928 6 9944
spec 9915 1 9945
mp 6594 9946 6632
mp 191 9947 2002
mp 9877 9909 9948
mp 9844 9871 9949
= 649 649
spec 9838 17 2002
mp 9951 9952 9597
intro 9953
mp 9840 9950 9954
mp 9718 9835 9955
mp 9673 9712 9956
= 649 646
= 9483 1
imp 9959 9687
spec 115 649 2002
spec 9960 646 9961
= 1 9468
refl 646
law 9964
subst 9963 646 272 2002 9965
subst 9959 272 646 9966 2002
mp 9958 9962 9967
mp 9669 9957 9968
mp 9663 9664 9969
intro 9970
imp 209 89
spec 636 1 2002
spec 635 5 9973
mp 9972 9974 2002
mp 191 9971 9975
intro 9976
dne 9977
intro 9978
intro 9979
intro 9980
gen 9981
gen 9982
gen 9983
gen 9984
gen 9985
gen 9986
mp 659 9657 9987
intro 9988
imp 2142 89
spec 215 1 2002
spec 214 5 9991
imp 365 357
spec 211 5 2002
spec 9993 1 9994
mp 205 9995 2002
mp 209 9992 9996
imp 2205 126
spec 115 5 2002
spec 9998 1 9999
subst 2142 1 5 2002 2144
mp 109 10000 10001
mp 113 2002 10002
intro 10003
mp 9990 9997 10004
intro 10005
gen 10006
gen 10007
mp 637 9989 10008
intro 10009
+ 5 263
= 10011 132
spec 8846 263 2002
* 5 505
+ 17 10014
= 10015 1
= 25 42
spec 15 5 2002
spec 10017 263 10018
subst 10016 264 132 9427 10019
mp 10012 10013 10020
intro 10021
mp 8848 2002 10022
intro 10023
gen 10024
mp 267 9419 10025
intro 10026
dne 10027
intro 10028
gen 10029
gen 10030
gen 10031
gen 10032
mp 634 10010 10033
intro 10034
= 7 132
imp 10036 89
all 10037
imp 10038 89
* 6 272
s 10040
* 10041 1
* 8692 17
s 10043
= 10042 10044
imp 10045 89
all 10046
imp 10047 89
imp 10039 10048
all 10049
imp 10050 89
all 10051
imp 209 445
imp 322 10053
all 10054
* 6 589
s 10056
* 10057 1
* 7306 17
s 10059
= 10058 10060
imp 10061 89
all 10062
imp 10063 89
imp 500 10064
all 10065
imp 10066 89
all 10067
imp 10068 89
imp 10055 10069
imp 437 10070
spec 519 17 2002
spec 10071 5 10072
mp 570 10073 2002
mp 577 10074 2002
+ 8697 117
= 5 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 9282 10081
imp 10082 89
imp 776 8342
imp 760 10084
all 10085
all 10086
imp 10087 89
imp 10083 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
s 9421
* 504 272
+ 10095 17
* 10094 10096
+ 272 10097
= 10098 539
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 537 10103
imp 10104 89
* 8723 117
s 10106
* 8722 596
+ 10108 132
* 10107 10109
+ 596 10110
= 10111 598
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 595 10116
imp 10117 89
imp 605 10118
imp 588 10119
all 10120
all 10121
imp 10122 89
imp 10105 10123
imp 10124 89
s 395
* 257 132
+ 10127 5
* 10126 10128
+ 132 10129
spec 10091 10130 2002
= 25 504
imp 10132 89
all 10133
imp 10134 89
imp 126 7534
spec 180 5 2002
spec 10136 257 10137
= 133 504
imp 10139 89
all 10140
imp 10141 89
imp 2305 126
imp 3257 10143
imp 113 712
imp 1319 10145
all 10146
spec 130 5 2002
spec 10147 117 10148
spec 10144 257 10149
mp 2974 10150 2002
+ 7204 1
= 10152 504
imp 10153 89
all 10154
imp 10155 89
= 133 7204
imp 10157 89
all 10158
imp 10159 89
* 51 272
= 1334 10161
imp 10162 89
all 10163
imp 10164 89
+ 10161 1
= 10166 5
imp 10167 89
all 10168
imp 10169 89
imp 10170 2305
imp 10165 10171
imp 113 8139
imp 3063 10173
all 10174
spec 130 117 2002
spec 10175 6726 10176
spec 10172 257 10177
= 117 6726
imp 2979 2305
spec 115 117 2002
spec 10180 6726 10181
= 1 7204
spec 56 117 2002
refl 6726
law 10185
subst 10183 6726 117 10184 10186
mp 10179 10182 10187
mp 10160 10178 10188
= 133 132
imp 10190 89
all 10191
imp 10192 89
= 309 376
imp 10194 89
all 10195
imp 10196 89
= 309 638
imp 10198 89
all 10199
imp 10200 89
= 10166 645
imp 10202 89
all 10203
imp 10204 89
imp 2305 10205
imp 10201 10206
= 309 640
imp 10208 89
all 10209
imp 10210 89
+ 6317 1
= 10212 1021
imp 10213 89
all 10214
imp 10215 89
imp 113 10216
imp 10211 10217
all 10218
= 10212 153
imp 10220 89
all 10221
imp 10222 89
imp 113 10223
imp 570 10224
all 10225
all 10226
spec 162 51 2002
spec 10227 173 10228
spec 10219 117 10229
spec 10207 117 10230
spec 313 17 2002
mp 10197 10231 10232
spec 97 117 2002
mp 10193 10233 10234
mp 10156 10189 10235
mp 10142 10151 10236
mp 10135 10138 10237
mp 537 2002 10238
* 1 10128
+ 10240 132
* 10241 258
+ 10242 5
= 10130 10243
spec 10100 10241 2002
s 547
* 10246 10096
+ 272 10247
* 1 10096
+ 10249 272
* 10250 505
+ 10251 17
= 10248 10252
s 9283
* 8691 589
+ 10255 5
* 10254 10256
+ 589 10257
* 1 10256
+ 10259 589
* 10260 8692
+ 10261 5
= 10258 10262
all 10263
s 9306
* 8722 17
+ 10266 5
* 10265 10267
+ 17 10268
* 1 10267
+ 10270 17
* 10271 8723
+ 10272 5
= 10269 10273
all 10274
all 10275
spec 532 257 2002
spec 10276 132 10277
spec 10264 5 10278
spec 10253 1 10279
mp 10244 10245 10280
intro 10281
mp 10102 10239 10282
intro 10283
mp 10105 2002 10284
= 9361 10110
imp 10286 89
all 10287
imp 10288 89
* 7869 1
= 10290 5
imp 10291 89
all 10292
imp 10293 89
+ 767 5
= 10295 7906
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 7905 10300
imp 10301 89
imp 10294 10302
imp 7913 10303
+ 10255 117
* 10044 10305
= 174 7915
imp 10307 89
all 10308
imp 10309 89
+ 7920 17
= 800 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10310 10316
imp 10317 89
* 7915 1
= 10319 5
imp 10320 89
all 10321
imp 10322 89
+ 800 5
= 10324 10311
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10310 10329
imp 10330 89
imp 10323 10331
imp 10318 10332
all 10333
= 174 8459
imp 10335 89
all 10336
imp 10337 89
+ 8464 17
= 1239 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
* 8459 1
= 10347 5
imp 10348 89
all 10349
imp 10350 89
+ 1239 5
= 10352 10339
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 10338 10357
imp 10358 89
imp 10351 10359
imp 10346 10360
all 10361
all 10362
= 1501 539
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 537 10368
imp 10369 89
+ 1501 5
= 10371 539
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 537 10376
imp 10377 89
imp 551 10378
imp 10370 10379
all 10380
all 10381
all 10382
spec 565 589 2002
spec 10383 272 10384
spec 10363 5 10385
spec 10334 1 10386
spec 10304 10306 10387
mp 605 10388 2002
= 9361 10107
imp 10390 89
all 10391
imp 10392 89
* 866 596
s 10394
* 10395 132
s 10396
= 10290 10397
imp 10398 89
all 10399
imp 10400 89
* 10397 5
= 10290 10402
imp 10403 89
all 10404
imp 10405 89
imp 10401 10406
= 10319 17
imp 10408 89
all 10409
imp 10410 89
= 10319 69
imp 10412 89
all 10413
imp 10414 89
imp 10411 10415
all 10416
spec 342 10041 2002
spec 10417 10044 10418
spec 10407 10305 10419
= 7 589
imp 10421 89
all 10422
imp 10423 89
* 6 596
s 10425
* 10426 1
= 10427 10397
imp 10428 89
all 10429
imp 10430 89
imp 10424 10431
spec 10432 5 2002
mp 588 10433 2002
mp 10393 10420 10434
mp 10289 10389 10435
intro 10436
intro 10437
gen 10438
gen 10439
mp 10122 10285 10440
intro 10441
mp 10125 10131 10442
intro 10443
mp 10093 2002 10444
intro 10445
gen 10446
mp 10052 10075 10447
intro 10448
dne 10449
intro 10450
intro 10451
intro 10452
gen 10453
gen 10454
gen 10455
gen 10456
mp 629 10035 10457
intro 10458
mp 537 2002 2002
intro 10460
intro 10461
mp 545 2002 10462
intro 10463
dne 10464
mp 537 2002 10465
mp 543 2002 2002
intro 10467
intro 10468
mp 545 2002 10469
intro 10470
dne 10471
+ 589 17
= 10473 10076
imp 10474 89
all 10475
imp 10476 89
= 9283 17
imp 10478 89
all 10479
+ 596 117
+ 8728 132
= 10481 10482
imp 10483 89
all 10484
imp 10485 89
* 8 8692
+ 10487 117
= 10473 10488
spec 10484 8 2002
* 18 8723
+ 10491 132
= 5610 10492
* 5 8692
+ 10494 117
= 1 596
refl 589
law 10497
subst 10496 589 10495 2002 10498
* 17 8723
+ 10500 132
+ 10501 1
= 10502 10492
* 8723 5
= 1 10504
refl 9283
law 10506
subst 10505 9283 17 2002 10507
subst 1716 17 9283 10508 2173
+ 10501 10504
= 10510 1
* 1 4688
* 5 4688
+ 273 117
+ 10513 10514
+ 5 10515
+ 2456 10516
+ 10512 10517
+ 1 10518
= 1 10492
= 10492 1
+ 10513 273
+ 5 10522
+ 2456 10523
+ 10512 10524
+ 1 10525
+ 10526 117
* 272 589
* 5 10528
* 17 10528
+ 10530 6110
+ 17 10531
+ 927 10532
+ 10529 10533
+ 5 10534
+ 10535 132
= 10536 1
+ 10525 117
+ 1 10538
+ 10534 132
+ 5 10540
= 10541 8
= 10540 1
+ 10524 117
+ 10512 10544
+ 10533 132
+ 10529 10546
+ 10529 1
= 10547 10548
= 10546 1
+ 10523 117
+ 2456 10551
+ 10532 132
+ 927 10553
+ 927 1
= 10554 10555
= 10553 1
+ 10522 117
+ 5 10558
+ 10531 132
+ 17 10560
= 10561 25
+ 10531 1
+ 6110 1
+ 10530 10564
= 10563 10565
* 589 596
* 117 10567
+ 10568 5
+ 10569 1
+ 10568 8
= 10570 10571
all 10572
spec 23 10513 2002
spec 10573 273 10574
spec 10566 117 10575
refl 10559
law 10577
subst 10562 10558 10515 10576 10578
+ 10532 1
+ 17 10563
= 10580 10581
+ 117 8
= 164 10583
all 10584
spec 23 5 2002
spec 10585 10522 10586
spec 10582 117 10587
subst 10557 10559 10516 10579 10588
refl 10552
law 10590
subst 10556 10551 10516 10589 10591
+ 10533 1
+ 927 10580
= 10593 10594
+ 4003 5
+ 10596 1
+ 4003 8
= 10597 10598
all 10599
spec 23 2456 2002
spec 10600 10523 10601
spec 10595 117 10602
subst 10550 10552 10517 10592 10603
refl 10545
law 10605
subst 10549 10544 10517 10604 10606
+ 10534 1
+ 10529 10593
= 10608 10609
* 17 10567
+ 10611 5
+ 10612 1
+ 10611 8
= 10613 10614
all 10615
spec 23 10512 2002
spec 10616 10524 10617
spec 10610 117 10618
subst 10543 10545 10518 10607 10619
refl 10539
law 10621
subst 10542 10538 10518 10620 10622
+ 10535 1
+ 5 10608
= 10624 10625
spec 23 1 2002
spec 22 10525 10627
spec 10626 117 10628
subst 10537 10539 10519 10623 10629
= 10492 9457
= 10491 1
+ 4688 272
+ 51 10633
* 13 10634
+ 5 17
+ 10528 589
+ 51 10637
* 10636 10638
= 10639 1
+ 10512 2456
+ 1 10641
+ 10642 10523
+ 10529 927
+ 5 10644
+ 10645 10532
= 10646 1
+ 10641 10523
+ 1 10648
+ 10644 10532
+ 5 10650
= 10651 8
+ 10644 1
+ 10529 10555
= 10653 10654
spec 10616 2456 10617
spec 10655 10523 10656
refl 10649
law 10658
subst 10652 10648 10525 10657 10659
+ 10645 1
+ 5 10653
= 10661 10662
spec 22 10641 10627
spec 10663 10523 10664
subst 10647 10649 10526 10660 10665
* 1 10634
* 5 10634
+ 10667 10668
* 5 10638
* 17 10638
+ 10670 10671
= 10672 1
+ 10642 10668
+ 10645 10671
= 10675 10661
= 10671 1
* 5 51
* 5 10633
+ 10678 10679
* 17 51
* 17 10637
+ 10681 10682
= 10683 1
+ 5 10679
+ 17 10682
= 10686 25
+ 10528 1
* 17 10688
+ 10530 70
= 10689 10690
* 117 8
+ 153 331
= 10692 10693
all 10694
spec 74 5 2002
spec 10695 4688 10696
spec 10691 272 10697
refl 10685
law 10699
subst 10687 10679 10522 10698 10700
+ 1 10682
= 10683 10702
refl 10680
law 10704
subst 10703 10678 5 5331 10705
subst 10684 10685 10523 10701 10706
* 17 309
+ 10681 70
= 10708 10709
spec 10695 51 10696
spec 10710 10633 10711
subst 10677 10680 10523 10707 10712
refl 10674
law 10714
subst 10676 10668 10523 10713 10715
+ 1 10671
= 10672 10717
= 10670 1
* 1 10633
+ 52 10720
* 5 10637
+ 10678 10722
= 10723 1
+ 1 10720
+ 5 10722
= 10726 8
* 5 10688
+ 10529 59
= 10728 10729
spec 74 1 2002
spec 73 4688 10731
spec 10730 272 10732
refl 10725
law 10734
subst 10727 10720 10641 10733 10735
+ 1 10722
= 10723 10737
refl 10721
law 10739
subst 10738 52 1 2158 10740
subst 10724 10725 10642 10736 10741
* 5 309
+ 10678 59
= 10743 10744
spec 73 51 10731
spec 10745 10633 10746
subst 10719 10721 10642 10742 10747
refl 10669
law 10749
subst 10718 10667 10642 10748 10750
subst 10673 10674 10643 10716 10751
* 10636 1
+ 59 70
= 10753 10754
spec 80 1 2002
spec 79 5 10756
spec 10755 10634 10757
subst 10640 10669 10643 10752 10758
subst 10640 10643 10526 10666 10759
* 13 8692
* 10636 8723
= 10762 10753
= 8723 1
+ 10633 51
+ 10637 51
= 10766 1
+ 51 272
+ 4688 10768
+ 10528 309
+ 51 10688
= 10770 10771
+ 10567 8
+ 10567 1
+ 5 10774
= 10773 10775
all 10776
spec 34 4688 2002
spec 10777 51 10778
spec 10772 272 10779
+ 4688 5653
+ 589 51
+ 10528 10782
= 10783 10688
+ 1 589
= 1493 10785
spec 15 272 2002
spec 10786 51 10787
refl 10781
law 10789
subst 10784 5653 10768 10788 10790
+ 10637 1
+ 10528 1493
= 10792 10793
+ 10567 5
+ 10795 1
= 10796 10773
all 10797
spec 23 4688 2002
spec 10798 272 10799
spec 10794 51 10800
subst 10767 10781 10769 10791 10801
subst 10767 10769 10634 10780 10802
s 10633
= 1 10766
+ 10633 0
s 10806
+ 10637 0
s 10808
= 10809 198
add0 10633
law 10811
refl 10807
law 10813
subst 10810 10806 10633 10812 10814
addS 10633 0
law 10816
subst 10767 10807 10804 10815 10817
refl 10765
law 10819
subst 10805 10765 10804 10818 10820
= 8723 198
= 8722 1
* 5639 272
* 10768 589
= 10825 1
+ 272 4688
spec 10786 4688 10787
+ 10161 4688
* 51 589
+ 10830 10528
+ 1 10528
= 10831 10832
spec 56 272 2002
refl 10829
law 10835
subst 10833 10161 272 10834 10836
* 10768 1
+ 55 1273
= 10838 10839
+ 51 5
* 10841 1
+ 55 59
= 10842 10843
all 10844
spec 80 51 2002
spec 10845 132 10846
spec 10840 272 10847
subst 10826 10829 10827 10837 10848
subst 10826 10827 10633 10828 10849
= 8722 5390
= 640 1
= 1 5653
= 5653 1
+ 132 0
s 10855
= 5242 198
add0 132
law 10858
refl 10856
law 10860
subst 10857 10855 132 10859 10861
addS 132 0
law 10863
subst 10854 10856 638 10862 10864
refl 5651
law 10866
subst 10853 5651 638 10865 10867
subst 10852 5651 5639 5656 10868
refl 8691
law 10870
subst 10851 638 5639 10869 10871
subst 10823 10824 10633 10850 10872
refl 8692
law 10874
subst 10822 8691 10633 10873 10875
subst 10764 10804 10765 10821 10876
subst 10764 10765 10634 10803 10877
refl 10761
law 10879
subst 10763 8692 10634 10878 10880
= 10491 8728
spec 10017 1 10018
refl 10487
law 10884
subst 10882 8 13 10883 10885
subst 10632 10761 10635 10881 10886
subst 10632 10635 10526 10760 10887
refl 10488
law 10889
subst 10631 10487 10526 10888 10890
subst 10521 10527 10519 10630 10891
subst 10520 10488 10519 10892 10890
+ 10516 10642
+ 6110 132
+ 10530 10895
+ 17 10896
+ 10897 10645
= 10898 1
+ 2456 10515
+ 10512 10900
+ 1 10901
+ 5 10902
+ 927 10896
+ 10529 10904
+ 5 10905
+ 17 10906
= 10907 1
+ 5 10901
+ 1 10909
+ 17 10905
+ 5 10911
= 10912 8
= 10911 1
+ 5 10900
+ 10512 10915
+ 17 10904
+ 10529 10917
= 10918 10548
+ 17 10555
+ 927 25
= 10920 10921
+ 5 118
= 10583 10923
all 10924
spec 34 5 2002
spec 10925 2456 10926
spec 10922 10515 10927
refl 10916
law 10929
subst 10919 10915 10517 10928 10930
+ 17 10548
+ 10529 25
= 10932 10933
spec 10925 10512 10926
spec 10934 10900 10935
subst 10914 10916 10518 10931 10936
refl 10910
law 10938
subst 10913 10909 10518 10937 10939
spec 10925 1 10926
spec 32 10901 10941
subst 10908 10910 10519 10940 10942
+ 10515 10642
+ 5 10944
+ 10896 10645
+ 17 10946
= 10947 25
= 10946 1
+ 2456 10514
+ 10512 10950
+ 1 10951
+ 10513 10952
+ 927 10895
+ 10529 10954
+ 5 10955
+ 10530 10956
= 10957 1
+ 10513 10951
+ 1 10959
+ 10530 10955
+ 5 10961
= 10962 8
= 10961 1
+ 10513 10950
+ 10512 10965
+ 10530 10954
+ 10529 10967
= 10968 10548
+ 10530 10555
+ 10530 1
+ 927 10971
= 10970 10972
+ 10568 1
+ 5 10974
= 10571 10975
all 10976
spec 34 10513 2002
spec 10977 2456 10978
spec 10973 10514 10979
refl 10966
law 10981
subst 10969 10965 10900 10980 10982
+ 10530 10548
+ 10529 10971
= 10984 10985
spec 10977 10512 10978
spec 10986 10950 10987
subst 10964 10966 10901 10983 10988
refl 10960
law 10990
subst 10963 10959 10901 10989 10991
+ 10530 8
+ 5 10971
= 10993 10994
spec 10977 1 10978
spec 10995 10951 10996
subst 10958 10960 10902 10992 10997
+ 10514 10642
+ 10513 10999
+ 10895 10645
+ 10530 11001
= 11002 10971
= 11001 1
+ 2456 117
+ 10512 11005
+ 1 11006
+ 273 11007
+ 927 132
+ 10529 11009
+ 5 11010
+ 6110 11011
= 11012 1
+ 273 11006
+ 1 11014
+ 6110 11010
+ 5 11016
= 11017 8
= 11016 1
+ 273 11005
+ 10512 11020
+ 6110 11009
+ 10529 11022
= 11023 10548
+ 6110 10555
+ 927 10564
= 11025 11026
+ 6926 8
+ 6926 1
+ 5 11029
= 11028 11030
all 11031
spec 34 273 2002
spec 11032 2456 11033
spec 11027 117 11034
refl 11021
law 11036
subst 11024 11020 10950 11035 11037
+ 6110 10548
+ 10529 10564
= 11039 11040
spec 11032 10512 11033
spec 11041 11005 11042
subst 11019 11021 10951 11038 11043
refl 11015
law 11045
subst 11018 11014 10951 11044 11046
+ 6110 8
+ 5 10564
= 11048 11049
spec 11032 1 11033
spec 11050 11006 11051
subst 11013 11015 10952 11047 11052
+ 117 10642
+ 273 11054
+ 132 10645
+ 6110 11056
= 11057 10564
= 11056 1
+ 117 10641
+ 1 11060
+ 132 10644
+ 5 11062
= 11063 8
= 11062 1
+ 117 2456
+ 10512 11066
+ 132 927
+ 10529 11068
= 11069 10548
= 133 9457
spec 15 117 2002
spec 11071 2456 11072
refl 11067
law 11074
subst 11070 11066 11005 11073 11075
+ 132 10548
+ 10529 133
= 11077 11078
+ 272 8
+ 5 1334
= 11080 11081
all 11082
spec 34 117 2002
spec 11083 10512 11084
spec 11079 2456 11085
subst 11065 11067 11006 11076 11086
refl 11061
law 11088
subst 11064 11060 11006 11087 11089
spec 11083 1 11084
spec 5646 10641 11091
subst 11059 11061 11007 11090 11092
refl 11055
law 11094
subst 11058 11054 11007 11093 11095
+ 10895 1
+ 6110 133
= 11097 11098
+ 6926 5
+ 11100 1
= 11101 11028
all 11102
spec 23 273 2002
spec 11103 117 11104
spec 11099 10642 11105
subst 11004 11055 11008 11096 11106
subst 11004 11008 10952 11053 11107
refl 11000
law 11109
subst 11003 10999 10952 11108 11110
+ 10896 1
+ 10530 11097
= 11112 11113
spec 10573 10514 10574
spec 11114 10642 11115
subst 10949 11000 10953 11111 11116
subst 10949 10953 10902 10998 11117
refl 10945
law 11119
subst 10948 10944 10902 11118 11120
+ 10897 1
+ 17 11112
= 11122 11123
spec 10585 10515 10586
spec 11124 10642 11125
subst 10899 10945 10903 11121 11126
subst 10899 10903 10519 10943 11127
+ 10516 9283
+ 10897 10504
= 11130 11122
= 10504 1
* 10634 1
* 10638 5
= 11134 1
* 10633 1
+ 55 11136
* 10637 5
+ 238 11138
= 11139 1
+ 1 11136
+ 5 11138
= 11142 8
= 11138 1
+ 4738 1273
* 10528 5
+ 11146 6849
= 11147 1
+ 10512 1273
+ 10529 6849
= 11150 10548
= 1544 5390
spec 66 272 2002
spec 11152 1 11153
refl 11149
law 11155
subst 11151 1273 2456 11154 11156
+ 1 6849
= 11147 11158
= 11146 1
* 132 2456
* 272 927
= 11162 1
* 2433 272
* 273 1
* 5 1273
= 11165 11166
spec 85 132 5520
spec 11167 272 11168
* 1418 272
* 4719 589
= 11171 5390
spec 4680 1 4681
refl 11170
law 11174
subst 11172 1418 2433 11173 11175
= 1 11171
spec 6853 1 6854
spec 4722 272 11178
subst 11177 11170 11161 11179 11175
subst 11163 11170 11164 11176 11180
subst 11163 11164 10512 11169 11181
* 272 6849
= 11183 1273
refl 4739
law 11185
subst 11184 1273 2456 11154 11186
* 10528 1
* 272 1544
= 11188 11189
spec 6853 272 6854
spec 11190 1 11191
subst 11160 4739 11161 11187 11192
subst 11160 11161 10512 11182 11193
refl 11145
law 11195
subst 11159 4738 10512 11194 11196
subst 11148 11149 10641 11157 11197
* 10637 1
+ 11188 1544
= 11199 11200
* 10795 1
* 10567 1
+ 11203 59
= 11202 11204
all 11205
spec 80 4688 2002
spec 11206 272 11207
spec 11201 1 11208
subst 11144 11145 10641 11198 11209
refl 11141
law 11211
subst 11143 11136 10641 11210 11212
+ 1 11138
= 11139 11214
spec 56 1 2002
refl 11137
law 11217
subst 11215 55 1 11216 11218
subst 11140 11141 10642 11213 11219
* 10638 1
+ 55 11199
= 11221 11222
spec 10845 10633 10846
spec 11223 1 11224
subst 11135 11137 10642 11220 11225
= 10504 64
subst 11227 8692 10634 10878 10507
subst 11132 11133 10642 11226 11228
refl 11129
law 11230
subst 11131 9283 10642 11229 11231
+ 1 10504
= 10510 11233
= 10501 1
= 10501 9457
= 10500 1
= 10500 70
refl 10494
law 11239
subst 11238 8692 10634 10878 11240
subst 11237 10668 10523 10713 11241
refl 10495
law 11243
subst 11236 10494 10523 11242 11244
subst 11235 10551 10516 10589 11245
+ 10495 9283
refl 11247
law 11248
subst 11234 10495 10516 11246 11249
subst 10511 11129 10894 11232 11250
subst 10511 10894 10519 11128 11251
subst 10511 10519 10488 10893 11252
subst 10503 9283 17 10509 11253
subst 10493 10495 589 10499 11254
mp 10489 10490 11255
intro 11256
mp 10486 2002 11257
intro 11258
gen 11259
mp 10480 2002 11260
intro 11261
dne 11262
mp 10477 2002 11263
intro 11264
gen 11265
mp 542 10472 11266
intro 11267
dne 11268
mp 556 10466 11269
intro 11270
intro 11271
intro 11272
gen 11273
gen 11274
gen 11275
gen 11276
gen 11277
mp 566 10459 11278
intro 11279
+ 4674 17
* 743 11281
+ 117 11282
= 11283 1
* 1 4696
* 1 4013
* 117 117
* 17 11287
* 1 11288
+ 17 4013
+ 5 11290
+ 11289 11291
+ 11286 11292
+ 11285 11293
+ 64 11294
* 5 11281
+ 11296 117
* 11297 638
+ 11298 17
= 1 11299
= 11299 1
+ 11289 11290
+ 11286 11302
+ 11285 11303
+ 64 11304
+ 11305 5
* 5 4676
* 132 132
* 117 11308
* 5 11309
+ 117 4684
+ 11310 11311
+ 4685 11312
+ 11307 11313
+ 3776 11314
+ 11315 17
= 11316 1
+ 11304 5
+ 64 11318
+ 11314 17
+ 3776 11320
+ 3776 1
= 11321 11322
= 11320 1
+ 11303 5
+ 11285 11325
+ 11313 17
+ 11307 11327
+ 11307 1
= 11328 11329
= 11327 1
+ 11302 5
+ 11286 11332
+ 11312 17
+ 4685 11334
+ 4685 1
= 11335 11336
= 11334 1
+ 11290 5
+ 11289 11339
+ 11311 17
+ 11310 11341
+ 11310 1
= 11342 11343
= 11341 1
+ 5 4013
+ 17 11346
+ 117 25
+ 17 118
= 11348 11349
spec 5647 5 5648
spec 11350 4013 11351
+ 4013 5
+ 17 11353
+ 4684 17
+ 117 11355
= 11356 118
+ 4684 1
+ 1 4684
= 11358 11359
spec 15 4013 2002
spec 11360 5 11361
refl 11354
law 11363
subst 11357 11353 11346 11362 11364
+ 11311 1
+ 117 11358
= 11366 11367
spec 5666 4013 5667
spec 11368 5 11369
subst 11345 11354 11347 11365 11370
subst 11345 11347 11291 11352 11371
refl 11340
law 11373
subst 11344 11339 11291 11372 11374
+ 11312 1
+ 11310 11366
= 11376 11377
* 272 272
* 132 11379
* 17 11380
+ 11381 5
+ 11382 1
+ 11381 8
= 11383 11384
all 11385
spec 23 11289 2002
spec 11386 11290 11387
spec 11378 5 11388
subst 11338 11340 11292 11375 11389
refl 11333
law 11391
subst 11337 11332 11292 11390 11392
+ 11313 1
+ 4685 11376
= 11394 11395
* 17 4688
+ 11397 5
+ 11398 1
+ 11397 8
= 11399 11400
all 11401
spec 23 11286 2002
spec 11402 11302 11403
spec 11396 5 11404
subst 11331 11333 11293 11393 11405
refl 11326
law 11407
subst 11330 11325 11293 11406 11408
+ 11314 1
+ 11307 11394
= 11410 11411
* 17 874
+ 11413 5
+ 11414 1
+ 11413 8
= 11415 11416
all 11417
spec 23 11285 2002
spec 11418 11303 11419
spec 11412 5 11420
subst 11324 11326 11294 11409 11421
refl 11319
law 11423
subst 11323 11318 11294 11422 11424
+ 11315 1
+ 3776 11410
= 11426 11427
+ 11353 1
+ 4013 8
= 11429 11430
all 11431
spec 23 64 2002
spec 11432 11304 11433
spec 11428 5 11434
subst 11317 11319 11295 11425 11435
= 11299 42
= 11298 1
+ 11286 17
+ 64 11439
* 11440 5583
+ 4685 117
+ 3776 11442
* 11443 5639
= 11444 1
+ 64 11285
+ 11446 11303
+ 3776 11307
+ 11448 1
+ 3776 11329
= 11449 11450
spec 11432 11285 11433
spec 11451 11303 11452
* 64 5583
* 11439 5583
+ 11454 11455
* 3776 5639
* 11442 5639
+ 11457 11458
= 11459 1
+ 11446 11455
+ 11448 11458
= 11462 11449
= 11458 1
+ 11286 11289
+ 11465 11290
+ 4685 11310
+ 11467 1
+ 4685 11343
= 11468 11469
spec 11402 11289 11403
spec 11470 11290 11471
* 11286 5583
* 17 5583
+ 11473 11474
* 4685 5639
* 117 5639
+ 11476 11477
= 11478 1
+ 11465 11474
+ 11467 11477
= 11481 11468
= 11477 1
+ 10681 4013
* 117 51
+ 11485 4684
= 11486 11359
spec 53 17 2002
refl 11484
law 11489
subst 11487 10681 17 11488 11490
* 117 309
+ 11485 331
= 11492 11493
* 132 8
+ 2312 1418
= 11495 11496
all 11497
spec 74 17 2002
spec 11498 51 11499
spec 11494 117 11500
subst 11483 11484 11290 11491 11501
refl 11480
law 11503
subst 11482 11474 11290 11502 11504
+ 1 11477
= 11478 11506
= 11476 1
* 11286 51
* 11286 117
+ 11509 11510
* 4685 51
* 4685 132
+ 11512 11513
= 11514 1
+ 11286 11510
+ 4685 11513
= 11517 11336
= 11513 1
* 4013 117
* 1 11520
* 4684 132
* 5 11522
= 11523 59
* 4684 1
* 117 1418
= 11525 11526
all 5531
spec 86 17 2002
spec 11528 117 11529
spec 11527 117 11530
refl 11521
law 11532
subst 11524 11520 11288 11531 11533
* 4685 1
* 5 11525
= 11535 11536
spec 85 4013 5520
spec 11537 117 11538
subst 11519 11521 11289 11534 11539
refl 11516
law 11541
subst 11518 11510 11289 11540 11542
+ 1 11513
= 11514 11544
spec 53 11286 2002
refl 11511
law 11547
subst 11545 11509 11286 11546 11548
subst 11515 11516 11465 11543 11549
* 4685 309
+ 11512 11535
= 11551 11552
* 11397 8
* 11397 5
* 11397 1
+ 11555 11556
= 11554 11557
all 11558
spec 74 11286 2002
spec 11559 51 11560
spec 11553 117 11561
subst 11508 11511 11465 11550 11562
refl 11475
law 11564
subst 11507 11473 11465 11563 11565
subst 11479 11480 11466 11505 11566
* 11442 1
+ 11535 331
= 11568 11569
* 11398 1
+ 11556 59
= 11571 11572
all 11573
spec 80 11286 2002
spec 11574 17 11575
spec 11570 5583 11576
subst 11464 11475 11466 11567 11577
subst 11464 11466 11303 11472 11578
refl 11461
law 11580
subst 11463 11455 11303 11579 11581
+ 1 11458
= 11459 11583
= 11457 1
* 64 51
* 64 117
+ 11586 11587
* 3776 51
* 3776 132
+ 11589 11590
= 11591 1
+ 64 11587
+ 3776 11590
= 11594 11322
* 3776 1
* 5 70
= 11596 11597
spec 85 5 5520
spec 11598 117 11599
refl 11593
law 11601
subst 11595 11587 11285 11600 11602
+ 1 11590
= 11591 11604
spec 53 64 2002
refl 11588
law 11607
subst 11605 11586 64 11606 11608
subst 11592 11593 11446 11603 11609
* 3776 309
+ 11589 11596
= 11611 11612
* 4013 8
* 4013 5
* 4013 1
+ 11615 11616
= 11614 11617
all 11618
spec 74 64 2002
spec 11619 51 11620
spec 11613 117 11621
subst 11585 11588 11446 11610 11622
refl 11456
law 11624
subst 11584 11454 11446 11623 11625
subst 11460 11461 11447 11582 11626
* 11443 1
+ 11596 11568
= 11628 11629
* 11353 1
+ 11616 59
= 11631 11632
all 11633
spec 80 64 2002
spec 11634 11439 11635
spec 11630 5583 11636
subst 11445 11456 11447 11627 11637
subst 11445 11447 11305 11453 11638
* 11440 376
* 11443 638
= 11641 11628
= 638 1
spec 11071 51 11072
= 1 5651
= 5651 1
= 10856 198
add0 117
law 11648
refl 5618
law 11650
subst 11647 5364 117 11649 11651
addS 117 0
law 11653
subst 11646 5618 376 11652 11654
refl 5614
law 11656
subst 11645 5614 376 11655 11657
subst 11643 5614 5583 11644 11658
refl 11640
law 11660
subst 11642 376 5583 11659 11661
* 1 638
= 11298 11663
= 11297 1
+ 64 11286
+ 11666 17
+ 3776 4685
+ 11668 1
+ 3776 11336
= 11669 11670
spec 11432 11286 11433
spec 11671 17 11672
= 11297 5610
= 11296 1
* 1 11346
* 5 25
+ 3776 59
= 11677 11678
spec 73 5 10731
spec 11679 4013 11680
= 11296 59
= 11281 1
= 11281 42
spec 4710 17 4711
refl 522
law 11686
subst 11684 426 4013 11685 11687
subst 11683 11353 11346 11362 11688
refl 525
law 11690
subst 11682 522 11346 11689 11691
subst 11675 11676 11666 11681 11692
refl 526
law 11694
subst 11674 525 11666 11693 11695
subst 11665 11667 11440 11673 11696
refl 527
law 11698
subst 11664 526 11440 11697 11699
subst 11438 11640 11441 11662 11700
subst 11438 11441 11305 11639 11701
refl 528
law 11703
subst 11437 527 11305 11702 11704
subst 11301 11306 11295 11436 11705
subst 11300 528 11295 11706 11704
+ 11289 11346
+ 11286 11708
+ 11285 11709
+ 64 11710
+ 17 11711
+ 17 4684
+ 11310 11713
+ 4685 11714
+ 11307 11715
+ 3776 11716
+ 117 11717
= 11718 1
+ 17 11710
+ 64 11720
+ 117 11716
+ 3776 11722
= 11723 11322
= 11722 1
+ 17 11709
+ 11285 11726
+ 117 11715
+ 11307 11728
= 11729 11329
= 11728 1
+ 17 11708
+ 11286 11732
+ 117 11714
+ 4685 11734
= 11735 11336
= 11734 1
+ 11289 11347
+ 117 11713
+ 11310 11739
= 11740 11343
refl 11738
law 11742
subst 11741 11347 11291 11352 11743
+ 117 11343
+ 11310 118
= 11745 11746
spec 5647 11289 5648
spec 11747 11346 11748
subst 11737 11738 11292 11744 11749
refl 11733
law 11751
subst 11736 11732 11292 11750 11752
+ 117 11336
+ 4685 118
= 11754 11755
spec 5647 11286 5648
spec 11756 11708 11757
subst 11731 11733 11293 11753 11758
refl 11727
law 11760
subst 11730 11726 11293 11759 11761
+ 117 11329
+ 11307 118
= 11763 11764
spec 5647 11285 5648
spec 11765 11709 11766
subst 11725 11727 11294 11762 11767
refl 11721
law 11769
subst 11724 11720 11294 11768 11770
+ 117 11322
+ 3776 118
= 11772 11773
spec 5647 64 5648
spec 11774 11710 11775
subst 11719 11721 11295 11771 11776
= 11283 118
= 11282 1
+ 1 1048
+ 51 11780
* 11781 11346
+ 5 4691
+ 51 11783
* 11784 11713
= 11785 1
+ 11285 11465
+ 64 11787
+ 11346 11788
+ 11307 11467
+ 3776 11790
+ 11713 11791
= 11792 1
+ 11289 4013
+ 11286 11794
+ 11285 11795
+ 64 11796
+ 5 11797
+ 11310 4684
+ 4685 11799
+ 11307 11800
+ 3776 11801
+ 17 11802
= 11803 1
+ 5 11796
+ 64 11805
+ 17 11801
+ 3776 11807
= 11808 11322
= 11807 1
+ 5 11795
+ 11285 11811
+ 17 11800
+ 11307 11813
= 11814 11329
= 11813 1
+ 5 11794
+ 11286 11817
+ 17 11799
+ 4685 11819
= 11820 11336
+ 17 11343
+ 11310 25
= 11822 11823
spec 10925 11289 10926
spec 11824 4013 11825
refl 11818
law 11827
subst 11821 11817 11708 11826 11828
+ 17 11336
+ 4685 25
= 11830 11831
spec 10925 11286 10926
spec 11832 11794 11833
subst 11816 11818 11709 11829 11834
refl 11812
law 11836
subst 11815 11811 11709 11835 11837
+ 17 11329
+ 11307 25
= 11839 11840
spec 10925 11285 10926
spec 11841 11795 11842
subst 11810 11812 11710 11838 11843
refl 11806
law 11845
subst 11809 11805 11710 11844 11846
+ 17 11322
+ 3776 25
= 11848 11849
spec 10925 64 10926
spec 11850 11796 11851
subst 11804 11806 11711 11847 11852
+ 4013 11788
+ 5 11854
+ 4684 11791
+ 17 11856
= 11857 25
= 11856 1
+ 4013 11787
+ 64 11860
+ 4684 11790
+ 3776 11862
= 11863 11322
= 11862 1
+ 4013 11465
+ 11285 11866
+ 4684 11467
+ 11307 11868
= 11869 11329
= 11868 1
+ 4013 11289
+ 11286 11872
+ 4684 11310
+ 4685 11874
= 11875 11336
spec 11360 11289 11361
refl 11873
law 11878
subst 11876 11872 11794 11877 11879
+ 4684 11336
+ 4685 11358
= 11881 11882
+ 4688 8
+ 4688 1
+ 5 11885
= 11884 11886
all 11887
spec 34 4013 2002
spec 11888 11286 11889
spec 11883 11289 11890
subst 11871 11873 11795 11880 11891
refl 11867
law 11893
subst 11870 11866 11795 11892 11894
+ 4684 11329
+ 11307 11358
= 11896 11897
spec 11888 11285 11889
spec 11898 11465 11899
subst 11865 11867 11796 11895 11900
refl 11861
law 11902
subst 11864 11860 11796 11901 11903
+ 4684 11322
+ 3776 11358
= 11905 11906
spec 11888 64 11889
spec 11907 11787 11908
subst 11859 11861 11797 11904 11909
refl 11855
law 11911
subst 11858 11854 11797 11910 11912
+ 11713 1
+ 17 11358
= 11914 11915
spec 10585 4013 10586
spec 11916 11788 11917
subst 11793 11855 11798 11913 11918
subst 11793 11798 11711 11853 11919
* 51 11346
* 11780 11346
+ 11921 11922
* 51 11713
* 11783 11713
+ 11924 11925
= 11926 1
+ 11346 11922
+ 11713 11925
= 11929 11914
= 11925 1
+ 11285 11289
+ 11666 11932
+ 11307 11310
+ 11668 11934
= 11935 1
+ 11286 11932
+ 64 11937
+ 4685 11934
+ 3776 11939
= 11940 11322
+ 4685 11329
+ 11307 11336
= 11942 11943
+ 11397 1
+ 5 11945
= 11400 11946
all 11947
spec 34 11286 2002
spec 11948 11285 11949
spec 11944 11289 11950
refl 11938
law 11952
subst 11941 11937 11787 11951 11953
spec 11671 11932 11672
subst 11936 11938 11788 11954 11955
* 1048 11346
+ 11676 11957
* 5 11713
* 4691 11713
+ 11959 11960
= 11961 1
+ 11666 11957
+ 11668 11960
= 11964 11669
= 11960 1
* 1048 5
* 1048 4013
+ 11967 11968
* 4691 17
* 4691 4684
+ 11970 11971
= 11972 1
+ 11285 11968
+ 11307 11971
= 11975 11329
= 11971 1
* 117 4013
* 1 11978
* 132 4684
* 5 11980
= 11981 59
= 11980 1
* 426 117
* 4674 132
= 11985 2433
refl 11984
law 11987
subst 11986 426 4013 11685 11988
= 1 11985
* 4674 1
* 132 331
= 11991 11992
spec 4723 17 4724
spec 11993 117 11994
subst 11990 11984 11978 11995 11988
subst 11983 11984 11520 11989 11996
subst 11983 11520 11288 11531 11997
refl 11979
law 11999
subst 11982 11978 11288 11998 12000
spec 5519 4013 5521
subst 11977 11979 11289 12001 12002
refl 11974
law 12004
subst 11976 11968 11289 12003 12005
+ 1 11971
= 11972 12007
= 11970 1
* 1 153
* 5 151
= 12011 59
refl 12010
law 12013
subst 12012 153 4696 4712 12014
spec 5519 5 5521
subst 12009 12010 11285 12015 12016
refl 11969
law 12018
subst 12008 11967 11285 12017 12019
subst 11973 11974 11932 12006 12020
* 4691 25
+ 11970 5517
= 12022 12023
* 4693 8
* 4693 5
* 4693 1
+ 12026 12027
= 12025 12028
all 12029
spec 74 1048 2002
spec 12030 5 12031
spec 12024 4013 12032
subst 11966 11969 11932 12021 12033
refl 11963
law 12035
subst 11965 11957 11932 12034 12036
+ 1 11960
= 11961 12038
refl 11958
law 12040
subst 12039 11676 11666 11681 12041
subst 11962 11963 11933 12037 12042
* 11783 1
+ 59 5517
= 12044 12045
spec 79 1048 10756
spec 12046 11346 12047
subst 11931 11958 11933 12043 12048
subst 11931 11933 11788 11956 12049
refl 11928
law 12051
subst 11930 11922 11788 12050 12052
+ 1 11925
= 11926 12054
= 11924 1
* 51 4013
+ 238 12057
* 51 4684
+ 6317 12059
= 12060 1
+ 5 12057
+ 17 12059
= 12063 25
spec 56 4013 2002
refl 12062
law 12066
subst 12064 12057 4013 12065 12067
+ 1 12059
= 12060 12069
spec 56 5 2002
refl 12058
law 12072
subst 12070 238 5 12071 12073
subst 12061 12062 11346 12068 12074
* 51 25
+ 6317 55
= 12076 12077
* 51 8
+ 238 55
= 12079 12080
all 12081
spec 74 51 2002
spec 12082 5 12083
spec 12078 4013 12084
subst 12056 12058 11346 12075 12085
refl 11923
law 12087
subst 12055 11921 11346 12086 12088
subst 11927 11928 11789 12053 12089
* 11784 1
+ 55 12044
= 12091 12092
spec 10845 11780 10846
spec 12093 11346 12094
subst 11786 11923 11789 12090 12095
subst 11786 11789 11711 11920 12096
* 11781 522
* 11784 11281
= 12099 12091
refl 12098
law 12101
subst 12100 522 11346 11689 12102
* 1 11281
= 11282 12104
= 743 1
+ 11780 51
+ 11783 51
= 12108 1
+ 51 1048
+ 1 12110
+ 5 309
+ 51 8
= 12112 12113
spec 34 1 2002
spec 33 51 12115
spec 12114 1048 12116
+ 1048 51
+ 1 12118
+ 4691 51
+ 5 12120
= 12121 8
+ 4691 1
+ 1 4691
= 12123 12124
spec 15 1048 2002
spec 12125 51 12126
refl 12119
law 12128
subst 12122 12118 12110 12127 12129
+ 11783 1
+ 5 12123
= 12131 12132
spec 22 1048 10627
spec 12133 51 12134
subst 12109 12119 12111 12130 12135
subst 12109 12111 11781 12117 12136
s 11780
= 1 12108
+ 11780 0
s 12140
+ 11783 0
s 12142
= 12143 198
add0 11780
law 12145
refl 12141
law 12147
subst 12144 12140 11780 12146 12148
addS 11780 0
law 12150
subst 12109 12141 12138 12149 12151
refl 12107
law 12153
subst 12139 12107 12138 12152 12154
= 743 198
= 645 1
* 5583 1
* 5639 5
= 12159 1
+ 55 331
+ 238 2312
= 12162 1
+ 1 331
+ 5 2312
= 12165 8
refl 12164
law 12167
subst 12166 331 1048 5524 12168
+ 1 2312
= 12162 12170
refl 12161
law 12172
subst 12171 55 1 11216 12173
subst 12163 12164 11780 12169 12174
* 5639 1
+ 55 1418
= 12176 12177
spec 10845 117 10846
spec 12178 1 12179
subst 12160 12161 11780 12175 12180
= 645 64
refl 381
law 12183
subst 12182 376 5583 11659 12184
subst 12157 12158 11780 12181 12185
refl 521
law 12187
subst 12156 381 11780 12186 12188
subst 12106 12138 12107 12155 12189
subst 12106 12107 11781 12137 12190
refl 523
law 12192
subst 12105 521 11781 12191 12193
subst 11779 12098 11782 12103 12194
subst 11779 11782 11711 12097 12195
refl 524
law 12197
subst 11778 523 11711 12196 12198
subst 11284 11712 11295 11777 12199
subst 11284 11295 528 11707 12200
gen 12201
gen 12202
gen 12203
gen 12204
mp 533 11280 12205
intro 12206
imp 500 10048
all 12208
imp 12209 89
all 12210
imp 12211 89
imp 209 12212
all 12213
spec 12213 1 2002
spec 97 1 2002
mp 97 12215 12216
intro 12217
imp 380 10048
all 12219
imp 12220 89
all 12221
imp 12222 89
imp 456 12223
imp 12213 12224
all 12225
= 7 0
imp 12227 89
all 12228
imp 12229 89
imp 12230 511
all 12231
imp 12232 89
all 12233
imp 12234 89
imp 102 12235
ind 12213
* 6 117
s 12238
* 12239 1
* 258 0
s 12241
= 12240 12242
imp 12243 89
all 12244
imp 12245 89
imp 12230 12246
all 12247
spec 12233 0 2002
spec 186 1 2002
imp 102 191
imp 256 12251
= 742 17
imp 12253 89
all 12254
imp 12255 89
imp 113 6428
imp 12256 12257
all 12258
spec 130 198 2002
spec 12259 0 12260
spec 12252 1 12261
mp 12230 12262 2002
mp 102 12263 2324
mp 185 12250 12264
intro 12265
dne 12266
intro 12267
gen 12268
mp 12248 12249 12269
intro 12270
intro 12271
mp 12236 12237 12272
spec 9242 5 9243
mp 107 12274 9245
mp 456 12275 2002
mp 209 2002 12276
= 7 638
imp 12278 89
all 12279
imp 12280 89
* 8723 17
s 12282
= 10058 12283
imp 12284 89
all 12285
imp 12286 89
imp 12281 12287
all 12288
imp 12289 89
all 12290
imp 12291 89
* 461 5
= 12293 10254
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
= 118 117
imp 12300 89
all 12301
imp 12302 89
* 591 5
= 12304 10265
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 10039 12311
imp 10193 12312
imp 8721 12313
imp 8718 12314
imp 8280 3001
imp 322 12316
all 12317
* 762 5
s 10290
= 12319 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 456 12327
imp 8848 12328
imp 12318 12329
imp 8767 12330
all 12331
= 309 596
imp 12333 89
all 12334
imp 12335 89
imp 441 3057
imp 322 12337
all 12338
* 795 5
* 7989 1
s 12341
= 12340 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 456 12349
imp 452 12350
imp 12339 12351
imp 12336 12352
all 12353
all 12354
spec 477 117 2002
spec 12355 17 12356
spec 12332 17 12357
spec 12315 5 12358
mp 437 12359 2002
mp 448 12360 2002
spec 97 17 2002
mp 12303 12361 12362
mp 817 12363 2002
= 7 640
imp 12365 89
all 12366
imp 12367 89
* 10395 17
s 12369
= 10427 12370
imp 12371 89
all 12372
imp 12373 89
imp 12368 12374
all 12375
imp 12376 89
all 12377
imp 12378 89
= 7 866
imp 12380 89
all 12381
imp 12382 89
* 8992 1
* 9023 17
s 12385
= 12384 12386
imp 12387 89
all 12388
imp 12389 89
imp 12383 12390
all 12391
imp 12392 89
all 12393
imp 12394 89
* 132 12370
+ 12396 17
* 10395 12397
s 12398
= 10427 12399
imp 12400 89
all 12401
imp 12402 89
imp 12368 12403
all 12404
* 17 10254
+ 12406 1
spec 12393 12407 2002
* 795 1
= 12409 5
imp 12410 89
all 12411
imp 12412 89
s 10504
* 10107 12414
* 117 12414
+ 12416 5
* 8723 12417
s 12418
= 1 12399
* 10395 1
s 12421
* 132 12422
+ 12423 1
* 10395 12424
s 12425
* 10397 12422
= 12426 12427
* 9023 1
s 12429
* 5 12430
+ 12431 1
* 9023 12432
s 12433
* 9023 5
s 12435
* 12436 12430
= 12434 12437
all 12438
spec 488 8723 2002
spec 12439 117 12440
spec 12428 5 12441
refl 12419
law 12443
subst 12420 12419 12415 12442 12444
imp 1836 89
* 10397 12370
= 10427 12447
imp 12448 89
all 12449
imp 12450 89
* 9023 272
s 12452
= 12409 12453
imp 12454 89
all 12455
imp 12456 89
* 12453 5
= 12409 12458
imp 12459 89
all 12460
imp 12461 89
imp 12457 12462
= 10347 17
imp 12464 89
all 12465
imp 12466 89
= 10347 69
imp 12468 89
all 12469
imp 12470 89
imp 12467 12471
all 12472
* 198 589
s 12474
spec 342 12475 2002
spec 12473 10107 12476
spec 12463 12414 12477
= 7 272
imp 12479 89
all 12480
imp 12481 89
= 12384 12453
imp 12483 89
all 12484
imp 12485 89
imp 10424 12486
spec 12487 1 2002
spec 214 132 9991
spec 345 1 2002
spec 344 132 12490
mp 12368 12491 2002
mp 2978 12489 12492
mp 12446 12493 2002
mp 12482 12488 12494
mp 10431 12478 12495
mp 12451 2002 12496
intro 12497
* 9023 117
s 12499
* 12453 12500
= 12384 12501
imp 12502 89
all 12503
imp 12504 89
subst 2142 1 132 2002 2144
* 866 767
s 12507
* 12508 1
= 12509 5
imp 12510 89
all 12511
imp 12512 89
* 12414 10107
= 1 12447
* 10397 1
* 1 10397
= 12516 12517
spec 66 10107 2002
spec 12518 12414 12519
refl 12415
law 12521
subst 12515 12415 12514 12520 12522
* 7959 1
= 12524 12370
imp 12525 89
all 12526
imp 12527 89
= 12509 12500
imp 12529 89
all 12530
imp 12531 89
* 12500 5
= 12509 12533
imp 12534 89
all 12535
imp 12536 89
imp 12532 12537
* 1286 800
s 12539
* 12540 1
= 12541 17
imp 12542 89
all 12543
imp 12544 89
= 12541 69
imp 12546 89
all 12547
imp 12548 89
imp 12545 12549
all 12550
spec 342 7930 2002
spec 12551 12414 12552
spec 12538 10107 12553
* 7930 17
= 12555 12414
spec 12526 17 2002
mp 12556 12557 2002
intro 12558
mp 12528 12554 12559
subst 12513 12514 12415 12523 12560
subst 12505 132 1 12506 12561
mp 12451 2002 12562
intro 12563
mp 12446 12498 12564
intro 12565
dne 12566
subst 12413 12415 12419 12445 12567
intro 12568
gen 12569
mp 12405 12408 12570
intro 12571
mp 12395 2002 12572
intro 12573
gen 12574
mp 12296 2002 12575
intro 12576
dne 12577
mp 12379 2002 12578
intro 12579
gen 12580
mp 12299 12364 12581
intro 12582
dne 12583
mp 12292 2002 12584
intro 12585
gen 12586
mp 12211 12277 12587
intro 12588
dne 12589
intro 12590
intro 12591
gen 12592
mp 12226 12273 12593
mp 12214 12218 12594
intro 12595
intro 12596
gen 12597
gen 12598
mp 520 12207 12599
intro 12600
s 153
* 17 12602
+ 12603 5
* 117 12604
s 12605
= 12606 1
* 17 17
* 5 12608
* 1 12609
+ 1369 3776
+ 12610 12611
+ 51 12612
s 426
* 12614 12602
= 1 12615
= 12615 1
+ 51 3776
+ 51 1369
* 12618 12619
+ 51 4013
+ 51 4696
* 12621 12622
= 12623 1
+ 12610 3776
+ 12619 12625
* 5 11288
+ 12627 4013
+ 12622 12628
= 12629 1
+ 1369 12625
+ 51 12631
+ 4696 12628
+ 51 12633
= 12634 309
+ 12627 1
+ 4696 12636
+ 4696 1
+ 12627 12638
= 12637 12639
+ 4676 8
+ 4676 1
+ 5 12642
= 12641 12643
all 12644
spec 34 1369 2002
spec 12645 12610 12646
spec 12640 3776 12647
refl 12632
law 12649
subst 12635 12631 12612 12648 12650
+ 12622 1
+ 51 12638
= 12652 12653
+ 10841 1
= 12655 12113
all 12656
spec 23 51 2002
spec 12657 1369 12658
spec 12654 12625 12659
subst 12630 12632 12613 12651 12660
* 51 12619
* 3776 12619
+ 12662 12663
* 51 12622
* 4013 12622
+ 12665 12666
= 12667 1
+ 12619 12663
+ 12622 12666
= 12670 12652
= 12666 1
+ 3776 12610
+ 4013 1
+ 1 4013
= 12674 12675
spec 15 3776 2002
spec 12676 12610 12677
* 3776 1369
+ 11589 12679
* 4013 51
* 4013 4696
+ 12681 12682
= 12683 1
+ 3776 12679
+ 4013 12682
= 12686 12674
= 12682 1
* 1 12608
* 5 12689
* 5 11287
* 17 12691
= 12692 1
* 64 12608
spec 11598 12608 11599
* 59 12608
* 69 11287
* 1 11287
= 12697 12698
= 70 1369
spec 66 5 2002
spec 12700 1 12701
refl 12696
law 12703
subst 12699 59 64 12702 12704
= 1 12697
spec 4704 1 4705
spec 84 12608 12707
subst 12706 12696 12690 12708 12704
subst 12693 12696 12694 12705 12709
subst 12693 12694 12610 12695 12710
* 17 1369
* 5 12712
* 117 4696
* 17 12714
= 12715 70
= 12714 1
* 1369 17
* 4696 1
* 5 331
= 12719 12720
spec 85 17 5520
spec 12721 17 12722
* 70 17
* 153 117
= 12725 1048
= 331 1048
spec 66 17 2002
spec 12727 1 12728
refl 12724
law 12730
subst 12726 70 1369 12729 12731
= 1 12725
spec 11528 1 11529
spec 4703 17 12734
subst 12733 12724 12712 12735 12731
subst 12717 12724 12718 12732 12736
subst 12717 12718 12689 12723 12737
refl 12713
law 12739
subst 12716 12712 12689 12738 12740
* 17 331
= 11616 12742
spec 4704 17 4705
spec 12743 1369 12744
subst 12688 12713 12690 12741 12745
subst 12688 12690 12610 12711 12746
refl 12685
law 12748
subst 12687 12679 12610 12747 12749
+ 1 12682
= 12683 12751
spec 53 3776 2002
refl 12680
law 12754
subst 12752 11589 3776 12753 12755
subst 12684 12685 12673 12750 12756
* 4013 309
+ 12681 11616
= 12758 12759
* 4684 8
+ 4687 11525
= 12761 12762
all 12763
spec 74 3776 2002
spec 12764 51 12765
spec 12760 1369 12766
subst 12672 12680 12673 12757 12767
subst 12672 12673 12625 12678 12768
refl 12669
law 12770
subst 12671 12663 12625 12769 12771
+ 1 12666
= 12667 12773
= 12665 1
* 51 51
* 51 1369
+ 12776 12777
* 51 4696
+ 12776 12779
= 12780 1
+ 51 12777
+ 51 12779
= 12783 309
spec 56 1369 2002
refl 12782
law 12786
subst 12784 12777 1369 12785 12787
+ 1 12779
= 12780 12789
spec 56 51 2002
refl 12778
law 12792
subst 12790 12776 51 12791 12793
subst 12781 12782 12619 12788 12794
* 51 309
+ 12776 55
= 12796 12797
spec 12082 51 12083
spec 12798 1369 12799
subst 12775 12778 12619 12795 12800
refl 12664
law 12802
subst 12774 12662 12619 12801 12803
subst 12668 12669 12626 12772 12804
* 12621 1
+ 55 11616
= 12806 12807
spec 10845 3776 10846
spec 12808 12619 12809
subst 12624 12664 12626 12805 12810
subst 12624 12626 12613 12661 12811
* 12618 479
* 12621 12602
= 12814 12806
= 12602 1
+ 1369 51
+ 1 4696
= 12638 12818
spec 15 1369 2002
spec 12819 51 12820
s 1369
+ 4696 51
= 1 12823
= 12823 1
+ 1369 0
s 12826
+ 4696 0
s 12828
= 12829 198
add0 1369
law 12831
refl 12827
law 12833
subst 12830 12826 1369 12832 12834
addS 1369 0
law 12836
subst 12825 12827 12822 12835 12837
refl 12817
law 12839
subst 12824 12817 12822 12838 12840
= 12602 198
refl 479
law 12843
subst 12842 70 1369 12729 12844
subst 12816 12822 12817 12841 12845
subst 12816 12817 12619 12821 12846
refl 12813
law 12848
subst 12815 479 12619 12847 12849
* 1 12602
= 12615 12851
= 12614 1
+ 3776 51
spec 12676 51 12677
s 3776
+ 4013 51
= 1 12857
= 12857 1
+ 3776 0
s 12860
+ 4013 0
s 12862
= 12863 198
add0 3776
law 12865
refl 12861
law 12867
subst 12864 12860 3776 12866 12868
addS 3776 0
law 12870
subst 12859 12861 12856 12869 12871
refl 12854
law 12873
subst 12858 12854 12856 12872 12874
= 12614 198
spec 12727 5 12728
refl 484
law 12878
subst 12876 69 3776 12877 12879
subst 12853 12856 12854 12875 12880
subst 12853 12854 12618 12855 12881
refl 485
law 12883
subst 12852 484 12618 12882 12884
subst 12617 12813 12620 12850 12885
subst 12617 12620 12613 12812 12886
subst 12616 485 12613 12887 12884
+ 12612 51
+ 4696 4013
+ 12627 12890
+ 12891 51
= 12892 1
+ 51 12611
+ 12610 12894
+ 12627 309
+ 51 12636
= 12896 12897
* 17 11309
+ 12899 8
+ 12899 1
+ 5 12901
= 12900 12902
all 12903
spec 34 12610 2002
spec 12904 51 12905
spec 12898 12611 12906
+ 12611 51
+ 12610 12908
+ 12890 51
+ 12627 12910
= 12911 12636
= 12910 1
+ 1369 12618
+ 4696 309
= 12915 12653
spec 12645 51 12646
spec 12916 3776 12917
+ 1369 12854
+ 4696 12857
= 12920 12638
refl 12919
law 12922
subst 12921 12854 12618 12855 12923
+ 12890 1
+ 4696 12674
= 12925 12926
+ 4676 5
+ 12928 1
= 12929 12641
all 12930
spec 23 1369 2002
spec 12931 3776 12932
spec 12927 51 12933
subst 12913 12919 12914 12924 12934
subst 12913 12914 12894 12918 12935
refl 12909
law 12937
subst 12912 12908 12894 12936 12938
+ 12891 1
+ 12627 12925
= 12940 12941
+ 12899 5
+ 12943 1
= 12944 12900
all 12945
spec 23 12610 2002
spec 12946 12611 12947
spec 12942 51 12948
subst 12893 12909 12895 12939 12949
subst 12893 12895 12613 12907 12950
s 12612
= 1 12892
+ 12612 0
s 12954
+ 12891 0
s 12956
= 12957 198
add0 12612
law 12959
refl 12955
law 12961
subst 12958 12954 12612 12960 12962
addS 12612 0
law 12964
subst 12893 12955 12952 12963 12965
refl 12889
law 12967
subst 12953 12889 12952 12966 12968
= 12606 198
= 12605 1
* 1 3776
+ 12972 5
+ 1 12973
* 17 12974
* 5 4013
+ 12976 17
+ 5 12977
* 117 12978
= 12979 1
* 17 12973
+ 70 12981
* 117 12977
+ 153 12983
= 12984 1
+ 1369 12981
+ 4696 12983
= 12987 12638
= 12983 1
* 17 12972
+ 12990 69
* 117 12976
+ 12992 426
= 12993 1
+ 12610 69
+ 12627 426
= 12996 12636
refl 12995
law 12998
subst 12997 69 3776 12877 12999
+ 1 426
= 12993 13001
= 12992 1
* 17 3776
* 1 13004
* 5 11978
= 13006 59
= 11978 1
* 3776 17
spec 12743 17 12744
* 69 17
= 11984 1048
refl 13011
law 13013
subst 13012 69 3776 12877 13014
= 1 11984
* 117 70
= 1225 13017
spec 11528 5 11529
spec 13018 17 13019
subst 13016 13011 13004 13020 13014
subst 13008 13011 13009 13015 13021
subst 13008 13009 12609 13010 13022
refl 13005
law 13024
subst 13007 13004 12609 13023 13025
* 1369 3776
spec 12721 3776 12722
* 70 3776
* 153 4013
= 13030 11286
refl 13029
law 13032
subst 13031 70 1369 12729 13033
= 1 13030
spec 4703 3776 12734
subst 13035 13029 12990 13036 13033
subst 13003 13029 13027 13034 13037
subst 13003 13027 13005 13028 13038
subst 13003 13005 12610 13026 13039
refl 12991
law 13041
subst 13002 12990 12610 13040 13042
subst 12994 12995 12625 13000 13043
+ 12976 1
* 117 13045
+ 12992 331
= 13046 13047
spec 11498 12972 11499
spec 13048 5 13049
subst 12989 12991 12625 13044 13050
refl 12986
law 13052
subst 12988 12981 12625 13051 13053
+ 1 12983
= 12984 13055
refl 12982
law 13057
subst 13056 70 1369 12729 13058
subst 12985 12986 12631 13054 13059
spec 11498 1 11499
spec 10694 12973 13061
subst 12980 12982 12631 13060 13062
subst 12980 12631 12612 12648 13063
= 12605 331
= 12604 1
+ 12973 1
+ 12977 5
= 13068 1
+ 12972 13
+ 12976 8
+ 5 13045
= 13071 13072
* 17 4684
+ 13074 8
+ 13074 1
+ 5 13076
= 13075 13077
all 13078
spec 34 12972 2002
spec 13079 1 13080
spec 13073 5 13081
+ 12972 8
+ 12976 18
= 13084 13045
refl 13083
law 13086
subst 13085 8 13 10883 13087
+ 12977 1
+ 12976 25
= 13089 13090
+ 13074 5
+ 13092 1
= 13093 13075
all 13094
spec 23 12972 2002
spec 13095 5 13096
spec 13091 1 13097
subst 13069 13083 13070 13088 13098
subst 13069 13070 12974 13082 13099
= 12604 13
= 12603 1
* 5 12619
* 17 12622
= 13104 1
+ 5 12972
spec 10017 12972 10018
* 5 1369
+ 10678 13108
* 17 4696
+ 10681 13110
= 13111 1
+ 5 13108
+ 17 13110
= 13114 25
= 13110 1
* 64 17
spec 11598 17 11599
* 59 17
* 69 117
= 13120 1048
refl 13119
law 13122
subst 13121 59 64 12702 13123
= 1 13120
spec 84 17 12707
subst 13125 13119 13108 13126 13123
subst 13116 13119 13117 13124 13127
subst 13116 13117 12972 13118 13128
refl 13113
law 13130
subst 13115 13108 12972 13129 13131
+ 1 13110
= 13111 13133
refl 13109
law 13135
subst 13134 10678 5 5331 13136
subst 13112 13113 13106 13132 13137
spec 10710 1369 10711
subst 13105 13109 13106 13138 13139
subst 13105 13106 12973 13107 13140
= 12603 70
refl 480
law 13143
subst 13142 479 12619 12847 13144
subst 13102 13103 12973 13141 13145
refl 481
law 13147
subst 13101 480 12973 13146 13148
subst 13066 13067 12974 13100 13149
refl 482
law 13151
subst 13065 481 12974 13150 13152
subst 12971 12975 12612 13064 13153
refl 483
law 13155
subst 12970 482 12612 13154 13156
subst 12607 12952 12889 12969 13157
subst 12607 12889 12613 12951 13158
subst 12607 12613 485 12888 13159
gen 13160
gen 13161
gen 13162
mp 489 12601 13163
intro 13164
* 7306 5
* 7930 1
s 13167
= 13166 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
= 58 272
imp 13176 89
all 13177
spec 8720 198 2002
spec 313 1 2002
mp 313 13179 13180
= 118 132
imp 13182 89
all 13183
imp 13184 89
imp 712 191
imp 8571 13186
spec 12259 17 12260
spec 13187 117 13188
+ 198 5
= 13190 17
spec 498 5 2002
+ 6 17
= 13193 1
+ 51 13
+ 173 5
= 1 13196
= 13196 1
+ 5581 5
= 13199 1
+ 51 18
= 13201 309
refl 12113
law 13203
subst 13202 8 13 10883 13204
+ 5581 1
+ 51 25
= 13206 13207
spec 12657 5 12658
spec 13208 1 13209
subst 13200 12113 13195 13205 13210
= 13196 13
= 173 1
+ 5 51
spec 10017 51 10018
= 1 5609
= 5609 1
+ 5 0
s 13218
= 5617 198
add0 5
law 13221
refl 13219
law 13223
subst 13220 13218 5 13222 13224
addS 5 0
law 13226
subst 13217 13219 6 13225 13227
refl 13214
law 13229
subst 13216 13214 6 13228 13230
subst 13213 13214 10841 13215 13231
refl 7
law 13233
subst 13212 6 10841 13232 13234
subst 13198 12655 13195 13211 13235
subst 13197 7 13195 13236 13234
+ 309 5
spec 12657 1 12658
spec 12656 5 13239
= 13193 42
= 6 1
+ 1 51
spec 15 1 2002
spec 14 51 13244
= 1 13214
= 13214 1
+ 1 0
s 13248
= 13219 198
add0 1
law 13251
refl 13249
law 13253
subst 13250 13248 1 13252 13254
addS 1 0
law 13256
subst 13247 13249 198 13255 13257
refl 13243
law 13259
subst 13246 13243 198 13258 13260
subst 13242 13243 309 13245 13261
refl 13190
law 13263
subst 13241 198 309 13262 13264
subst 13194 13238 13195 13240 13265
subst 13194 13195 7 13237 13266
subst 13194 7 17 2002 13267
mp 13191 13192 13268
intro 13269
mp 500 13189 13270
mp 13185 13271 2002
mp 10039 13181 13272
* 8870 5
s 12524
= 13274 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
* 7306 1
* 7305 7305
* 7305 13284
s 13285
= 13283 13286
imp 13287 89
all 13288
= 309 7305
imp 13290 89
all 13291
imp 13292 89
spec 424 457 2002
= 309 645
imp 13295 89
all 13296
imp 13297 89
imp 322 13298
imp 10201 13299
spec 329 173 2002
spec 13300 272 13301
mp 10197 13302 10232
mp 8767 13303 2002
mp 13293 13294 13304
* 640 767
s 13306
* 13307 5
s 12509
= 13308 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
* 638 17
* 638 8869
* 13317 13318
+ 13319 5
* 8870 13320
= 13321 13275
imp 13322 89
all 13323
imp 13324 89
* 376 7305
* 4913 13326
+ 13327 1
spec 13314 13328 2002
* 7306 13328
* 7930 13327
s 13331
= 13330 13332
spec 13323 13327 2002
= 13321 1
* 7306 13327
+ 13336 13283
* 8870 13319
+ 13338 13274
= 13339 1
+ 13336 13286
* 8869 8869
* 8869 13342
s 13343
+ 13338 13344
= 13345 1
* 590 13327
s 13347
+ 13336 13348
* 7868 13319
s 13350
+ 13338 13351
= 13352 1
+ 7306 590
* 13354 13327
s 13355
+ 8870 7868
* 13357 13319
s 13358
* 1 13319
s 13360
= 13359 13361
= 1 7959
= 7959 1
+ 376 173
* 13365 589
s 13366
+ 638 376
* 13368 596
s 13369
= 13370 1
+ 7305 590
s 13372
= 1 13357
+ 8870 1
+ 8869 1
s 13376
= 13375 13377
spec 11 7305 2002
spec 13378 590 13379
refl 13354
law 13381
subst 13374 13354 13373 13380 13382
= 13370 198
* 13368 1
+ 648 381
= 13385 13386
+ 640 5
* 13388 1
+ 9471 59
= 13389 13390
all 13391
spec 80 376 2002
spec 13392 173 13393
spec 13387 589 13394
refl 13367
law 13396
subst 13384 13366 13372 13395 13397
subst 13371 13373 13354 13383 13398
s 5413
= 7959 13400
+ 376 17
s 13402
= 1 13368
addS 376 17
law 13405
refl 13365
law 13407
subst 13404 13365 13403 13406 13408
= 640 198
+ 638 117
= 1 13411
refl 13402
law 13413
subst 13412 13402 132 2002 13414
refl 638
law 13416
subst 13410 132 13402 13415 13417
subst 10852 13403 13365 13409 13418
refl 7930
law 13420
subst 13401 638 13365 13419 13421
subst 13364 13367 13354 13399 13422
subst 13363 7930 13354 13423 13421
refl 13356
law 13425
subst 13362 13354 7930 13424 13426
+ 13336 13347
s 13428
+ 13338 13350
s 13430
= 13431 198
= 1 13358
* 13357 1
* 8870 1
* 7868 1
+ 13435 13436
= 13434 13437
+ 13307 5
* 13439 1
* 13307 1
+ 13441 59
= 13440 13442
all 13443
spec 80 7306 2002
spec 13444 590 13445
spec 13438 13327 13446
refl 13355
law 13448
subst 13433 13355 13428 13447 13449
refl 13429
law 13451
subst 13432 13428 13355 13450 13452
addS 13336 13347
law 13454
subst 13353 13429 13356 13453 13455
subst 13353 13356 13332 13427 13456
+ 13338 198
= 13345 13458
= 1 13350
= 13350 1
* 173 4913
* 589 13326
* 13462 13463
* 596 13318
* 1 13465
= 13466 13343
* 376 13317
= 1 13468
= 13468 1
* 173 5
* 376 13471
* 376 17
* 638 13473
= 13474 648
refl 13472
law 13476
subst 13475 13471 589 2002 13477
+ 12976 4696
+ 3776 13479
+ 5 13480
= 1 13474
= 13474 1
+ 5 3776
* 5583 13484
* 5639 11290
= 13486 1
+ 13484 13479
+ 11290 1
+ 17 12674
= 13489 13490
spec 10585 3776 10586
spec 13491 13479 13492
* 51 13484
* 117 13484
+ 13494 13495
* 51 11290
* 132 11290
+ 13497 13498
= 13499 1
+ 13484 13495
+ 11290 13498
= 13502 13489
= 13498 1
+ 4696 12976
+ 1 4676
= 12642 13506
spec 15 4696 2002
spec 13507 12976 13508
* 117 3776
+ 153 13510
* 132 4013
+ 151 13512
= 13513 1
+ 4696 13510
+ 4676 13512
= 13516 12642
= 13512 1
* 5 426
* 17 4674
= 13520 70
refl 13519
law 13522
subst 13521 426 4013 11685 13523
* 4696 17
spec 4700 17 4706
* 153 17
* 151 117
= 13528 1048
refl 13527
law 13530
subst 13529 153 4696 4712 13531
= 1 13528
spec 4718 17 4725
subst 13533 13527 13510 13534 13531
subst 13518 13527 13525 13532 13535
subst 13518 13525 13519 13526 13536
subst 13518 13519 12976 13524 13537
refl 13515
law 13539
subst 13517 13510 12976 13538 13540
+ 1 13512
= 13513 13542
refl 13511
law 13544
subst 13543 153 4696 4712 13545
subst 13514 13515 13505 13541 13546
* 132 25
+ 151 1418
= 13548 13549
* 272 8
+ 4719 1273
= 13551 13552
all 13553
spec 74 117 2002
spec 13554 5 13555
spec 13550 3776 13556
subst 13504 13511 13505 13547 13557
subst 13504 13505 13479 13509 13558
refl 13501
law 13560
subst 13503 13495 13479 13559 13561
+ 1 13498
= 13499 13563
= 13497 1
* 51 3776
+ 238 13566
+ 6317 12057
= 13568 1
+ 5 13566
+ 17 12057
= 13571 25
spec 56 3776 2002
refl 13570
law 13574
subst 13572 13566 3776 13573 13575
+ 1 12057
= 13568 13577
refl 13567
law 13579
subst 13578 238 5 12071 13580
subst 13569 13570 13484 13576 13581
spec 12078 3776 12084
subst 13565 13567 13484 13582 13583
refl 13496
law 13585
subst 13564 13494 13484 13584 13586
subst 13500 13501 13488 13562 13587
spec 12178 13484 12179
subst 13487 13496 13488 13588 13589
subst 13487 13488 13481 13493 13590
* 5583 13471
* 5639 13473
= 13593 12176
= 13473 1
* 5581 5
* 5583 17
= 13597 1
+ 238 69
+ 6317 426
= 13600 1
+ 5 69
+ 17 426
= 13603 25
refl 13602
law 13605
subst 13604 69 3776 12877 13606
= 13600 13001
refl 13599
law 13609
subst 13608 238 5 12071 13610
subst 13601 13602 13484 13607 13611
= 12158 12161
spec 10845 17 10846
spec 13613 5 13614
subst 13598 13599 13484 13612 13615
= 13473 1369
refl 13471
law 13618
subst 13617 173 5581 5629 13619
subst 13595 13596 13484 13616 13620
refl 13592
law 13622
subst 13594 13471 13484 13621 13623
* 1 13473
= 13474 13625
subst 13626 376 5583 11659 13477
subst 13483 13592 13485 13624 13627
subst 13483 13485 13481 13591 13628
subst 13482 13472 13481 13629 13477
+ 5 4696
* 5581 13631
+ 17 4676
* 5583 13633
= 13634 1
+ 3776 12976
+ 13631 13636
+ 4013 13074
+ 13633 13638
= 13639 1
+ 4696 13636
+ 5 13641
+ 4676 13638
+ 17 13643
= 13644 25
= 13643 1
+ 3776 13505
+ 4676 13074
+ 4013 13648
= 13649 12674
refl 13647
law 13651
subst 13650 13505 13479 13509 13652
+ 4676 12674
+ 4013 12642
= 13654 13655
+ 874 8
+ 874 1
+ 5 13658
= 13657 13659
all 13660
spec 34 4696 2002
spec 13661 3776 13662
spec 13656 12976 13663
subst 13646 13647 13480 13653 13664
refl 13642
law 13666
subst 13645 13641 13480 13665 13667
+ 13633 1
+ 17 12642
= 13669 13670
spec 10585 4696 10586
spec 13671 13636 13672
subst 13640 13642 13481 13668 13673
* 51 13631
* 17 13631
+ 13675 13676
* 51 13633
* 117 13633
+ 13678 13679
= 13680 1
+ 13631 13676
+ 13633 13679
= 13683 13669
= 13679 1
+ 69 13110
* 117 4676
+ 426 13687
= 13688 1
+ 3776 13110
+ 4013 13687
= 13691 12674
= 13687 1
* 3776 117
spec 12743 117 12744
* 426 132
= 13696 2433
refl 13120
law 13698
subst 13697 69 3776 12877 13699
= 1 13696
spec 13018 117 13019
subst 13701 13120 13110 13702 13699
subst 13693 13120 13694 13700 13703
subst 13693 13694 12976 13695 13704
refl 13690
law 13706
subst 13692 13110 12976 13705 13707
+ 1 13687
= 13688 13709
refl 13686
law 13711
subst 13710 69 3776 12877 13712
subst 13689 13690 13636 13708 13713
* 117 25
+ 426 331
= 13715 13716
spec 11498 5 11499
spec 13717 4696 13718
subst 13685 13686 13636 13714 13719
refl 13682
law 13721
subst 13684 13676 13636 13720 13722
+ 1 13679
= 13680 13724
= 13678 1
+ 238 12779
* 51 4676
+ 6317 13728
= 13729 1
+ 5 12779
+ 17 13728
= 13732 25
spec 56 4696 2002
refl 13731
law 13735
subst 13733 12779 4696 13734 13736
+ 1 13728
= 13729 13738
refl 13727
law 13740
subst 13739 238 5 12071 13741
subst 13730 13731 13631 13737 13742
spec 12078 4696 12084
subst 13726 13727 13631 13743 13744
refl 13677
law 13746
subst 13725 13675 13631 13745 13747
subst 13681 13682 13637 13723 13748
spec 13613 13631 13614
subst 13635 13677 13637 13749 13750
subst 13635 13637 13481 13674 13751
* 5581 4913
* 5583 13317
= 13754 12158
= 13317 1
* 5583 5
* 5639 17
= 13758 1
+ 238 153
+ 6317 151
= 13761 1
+ 5 153
+ 17 151
= 13764 25
refl 13763
law 13766
subst 13765 153 4696 4712 13767
+ 1 151
= 13761 13769
refl 13760
law 13771
subst 13770 238 5 12071 13772
subst 13762 13763 13631 13768 13773
spec 12178 5 12179
subst 13759 13760 13631 13774 13775
= 13317 1369
refl 4913
law 13778
subst 13777 376 5583 11659 13779
subst 13756 13757 13631 13776 13780
refl 13753
law 13782
subst 13755 4913 13631 13781 13783
* 1 13317
= 13468 13785
refl 13462
law 13787
subst 13786 173 5581 5629 13788
subst 13470 13753 13632 13784 13789
subst 13470 13632 13481 13752 13790
subst 13470 13481 13472 13630 13791
subst 13470 13472 7305 13478 13792
subst 13469 13462 7305 13793 13788
* 8869 1
= 13795 13343
= 1 13465
= 13465 1
* 589 376
* 13799 7305
* 596 638
* 13801 8869
* 1 8869
= 13802 13803
= 1816 5413
spec 66 589 2002
spec 13805 376 13806
refl 13800
law 13808
subst 13804 13799 7305 13807 13809
= 1 13802
* 13801 1
* 596 648
= 13812 13813
* 767 5
* 13815 1
* 767 59
= 13816 13817
all 13818
spec 86 589 2002
spec 13819 376 13820
spec 13814 7305 13821
subst 13811 13800 13463 13822 13809
subst 13798 13800 13284 13810 13823
refl 13463
law 13825
subst 13797 13463 13284 13824 13826
refl 13285
law 13828
subst 13796 13284 13463 13827 13829
subst 13467 7305 13462 13794 13830
* 13317 1
* 7868 13832
* 13468 1816
= 13833 13834
* 7914 59
* 645 1891
= 13836 13837
all 13838
* 6231 59
* 1021 70
= 13840 13841
all 13842
all 13843
spec 432 173 2002
spec 13844 589 13845
spec 13839 4913 13846
spec 13835 13326 13847
subst 13461 13464 13285 13831 13848
refl 13347
law 13850
subst 13460 13347 13285 13849 13851
refl 13341
law 13853
subst 13459 13285 13347 13852 13854
subst 13346 13349 13332 13457 13855
+ 13338 1
= 13339 13857
refl 13337
law 13859
subst 13858 13283 13286 2002 13860
subst 13340 13341 13332 13856 13861
+ 13319 1
* 8870 13863
+ 13338 13435
= 13864 13865
* 13307 8
+ 13308 13441
= 13867 13868
all 13869
spec 74 7306 2002
spec 13870 13327 13871
spec 13866 1 13872
subst 13335 13337 13332 13862 13873
mp 13333 13334 13874
intro 13875
mp 13325 13329 13876
intro 13877
mp 13316 2002 13878
intro 13879
gen 13880
mp 13289 13305 13881
intro 13882
dne 13883
mp 13282 2002 13884
intro 13885
gen 13886
mp 13178 13273 13887
intro 13888
dne 13889
mp 13175 2002 13890
intro 13891
gen 13892
mp 455 2002 13893
intro 13894
dne 13895
intro 13896
intro 13897
intro 13898
intro 13899
gen 13900
gen 13901
gen 13902
gen 13903
mp 478 13165 13904
intro 13905
* 4674 69
= 13907 1
* 117 83
* 117 69
* 132 13910
= 13911 1
* 117 11597
* 151 153
= 1 13914
spec 4718 70 4725
refl 428
law 13917
subst 13915 428 13913 13916 13918
= 13911 1418
= 13910 1
* 17 153
= 1 13922
= 13922 1
= 13922 70
refl 11597
law 13926
subst 13925 70 1369 12729 13927
subst 13924 13108 12972 13129 13928
subst 13923 11597 12972 13929 13927
* 17 64
= 13510 1
* 1 69
= 13519 59
refl 13933
law 13935
subst 13934 69 3776 12877 13936
* 1369 5
spec 12721 5 12722
* 70 5
= 13527 1369
refl 13940
law 13942
subst 13941 70 1369 12729 13943
= 1 13527
spec 4703 5 12734
subst 13945 13940 13931 13946 13943
subst 13932 13940 13938 13944 13947
subst 13932 13938 13933 13939 13948
subst 13932 13933 12972 13937 13949
= 13910 331
refl 83
law 13952
subst 13951 59 64 12702 13953
subst 13921 13931 12972 13950 13954
subst 13921 12972 11597 13930 13955
refl 13909
law 13957
subst 13920 83 11597 13956 13958
subst 13912 13913 428 13919 13959
spec 11993 59 11994
subst 13908 13909 428 13960 13961
gen 13962
gen 13963
gen 13964
gen 13965
mp 433 13906 13966
intro 13967
spec 415 1 2002
mp 322 13969 2002
* 173 1
* 17 12608
s 13972
= 13971 13973
imp 13974 89
all 13975
imp 13976 89
s 59
* 6 13978
= 13979 419
spec 13975 13978 2002
s 64
* 198 13982
* 1 1
* 1 13984
s 13985
= 13983 13986
subst 1612 5 198 2002 2225
* 6 5
s 13989
* 7547 13990
= 13991 1
+ 13984 13985
+ 13984 13993
+ 13984 13994
+ 1 13995
+ 1 13996
+ 1 13997
+ 51 13998
+ 51 13999
* 198 198
* 198 14001
s 14002
* 6 6
* 6 14004
s 14005
= 1 14006
= 14006 1
+ 13999 51
+ 417 418
+ 417 14010
+ 417 14011
+ 5 14012
+ 5 14013
+ 5 14014
+ 51 14015
+ 14016 51
= 14017 1
+ 13998 51
+ 51 14019
+ 14015 51
+ 51 14021
= 14022 309
= 14021 1
+ 51 13997
+ 1 14025
spec 12114 13997 12116
+ 13997 51
+ 1 14028
+ 14014 51
+ 5 14030
= 14031 8
= 14030 1
+ 51 13996
+ 1 14034
spec 12114 13996 12116
+ 13996 51
+ 1 14037
+ 14013 51
+ 5 14039
= 14040 8
= 14039 1
+ 51 13995
+ 1 14043
spec 12114 13995 12116
+ 13995 51
+ 1 14046
+ 14012 51
+ 5 14048
= 14049 8
= 14048 1
+ 51 13994
+ 13984 14052
+ 417 309
+ 417 1
+ 51 14055
= 14054 14056
+ 12608 8
+ 12608 1
+ 5 14059
= 14058 14060
all 14061
spec 34 13984 2002
spec 14062 51 14063
spec 14057 13994 14064
+ 13994 51
+ 13984 14066
+ 14011 51
+ 417 14068
= 14069 14055
= 14068 1
+ 51 13993
+ 13984 14072
spec 14057 13993 14064
+ 13993 51
+ 13984 14075
+ 14010 51
+ 417 14077
= 14078 14055
= 14077 1
+ 51 13985
+ 13984 14081
spec 14057 13985 14064
+ 13985 51
+ 13984 14084
+ 418 51
+ 417 14086
= 14087 14055
+ 418 1
+ 1 418
= 14089 14090
spec 15 13985 2002
spec 14091 51 14092
refl 14085
law 14094
subst 14088 14084 14081 14093 14095
+ 14010 1
+ 417 14089
= 14097 14098
+ 12608 5
+ 14100 1
= 14101 14058
all 14102
spec 23 13984 2002
spec 14103 13985 14104
spec 14099 51 14105
subst 14080 14085 14082 14096 14106
subst 14080 14082 14072 14083 14107
refl 14076
law 14109
subst 14079 14075 14072 14108 14110
+ 14011 1
+ 417 14097
= 14112 14113
spec 14103 13993 14104
spec 14114 51 14115
subst 14071 14076 14073 14111 14116
subst 14071 14073 14052 14074 14117
refl 14067
law 14119
subst 14070 14066 14052 14118 14120
+ 14012 1
+ 417 14112
= 14122 14123
spec 14103 13994 14104
spec 14124 51 14125
subst 14051 14067 14053 14121 14126
subst 14051 14053 14043 14065 14127
refl 14047
law 14129
subst 14050 14046 14043 14128 14130
+ 14013 1
+ 5 14122
= 14132 14133
spec 22 13995 10627
spec 14134 51 14135
subst 14042 14047 14044 14131 14136
subst 14042 14044 14034 14045 14137
refl 14038
law 14139
subst 14041 14037 14034 14138 14140
+ 14014 1
+ 5 14132
= 14142 14143
spec 22 13996 10627
spec 14144 51 14145
subst 14033 14038 14035 14141 14146
subst 14033 14035 14025 14036 14147
refl 14029
law 14149
subst 14032 14028 14025 14148 14150
+ 14015 1
+ 5 14142
= 14152 14153
spec 22 13997 10627
spec 14154 51 14155
subst 14024 14029 14026 14151 14156
subst 14024 14026 13999 14027 14157
refl 14020
law 14159
subst 14023 14019 13999 14158 14160
+ 14016 1
+ 51 14152
= 14162 14163
spec 12657 13998 12658
spec 14164 51 14165
subst 14018 14020 14000 14161 14166
s 13999
= 1 14017
+ 13999 0
s 14170
+ 14016 0
s 14172
= 14173 198
add0 13999
law 14175
refl 14171
law 14177
subst 14174 14170 13999 14176 14178
addS 13999 0
law 14180
subst 14018 14171 14168 14179 14181
refl 14009
law 14183
subst 14169 14009 14168 14182 14184
= 14006 198
= 14005 1
+ 1 13984
+ 1 14188
+ 51 14189
* 309 14190
+ 5 417
+ 5 14192
+ 51 14193
* 10841 14194
= 14195 1
+ 1 13994
+ 14190 14197
+ 5 14011
+ 14194 14199
= 14200 1
+ 14189 14197
+ 51 14202
+ 14193 14199
+ 51 14204
= 14205 309
= 14204 1
+ 14188 14197
+ 1 14208
+ 14192 14199
+ 5 14210
= 14211 8
= 14210 1
+ 13984 14197
+ 1 14214
+ 417 14199
+ 5 14216
= 14217 8
+ 417 8
+ 5 14055
= 14219 14220
spec 14062 1 14063
spec 14221 13994 14222
refl 14215
law 14224
subst 14218 14214 13996 14223 14225
+ 14192 1
= 14227 14220
spec 22 13984 10627
spec 14228 14197 14229
subst 14213 14215 13997 14226 14230
refl 14209
law 14232
subst 14212 14208 13997 14231 14233
+ 14193 1
+ 5 14227
= 14235 14236
spec 22 14188 10627
spec 14237 14197 14238
subst 14207 14209 13998 14234 14239
refl 14203
law 14241
subst 14206 14202 13998 14240 14242
+ 14194 1
+ 51 14235
= 14244 14245
spec 12657 14189 12658
spec 14246 14197 14247
subst 14201 14203 13999 14243 14248
* 51 14190
* 1 14190
+ 14250 14251
* 51 14194
* 5 14194
+ 14253 14254
= 14255 1
+ 14190 14251
+ 14194 14254
= 14258 14244
= 14254 1
* 1 14189
+ 52 14261
* 5 14193
+ 10678 14263
= 14264 1
+ 1 14261
+ 5 14263
= 14267 8
= 14263 1
* 1 14188
+ 13984 14270
* 5 14192
+ 417 14272
= 14273 14055
* 5 8
+ 417 59
= 14275 14276
spec 73 1 10731
spec 14277 13984 14278
refl 14271
law 14280
subst 14274 14270 13993 14279 14281
spec 14277 14188 14278
subst 14269 14271 13994 14282 14283
refl 14266
law 14285
subst 14268 14261 13994 14284 14286
+ 1 14263
= 14264 14288
refl 14262
law 14290
subst 14289 52 1 2158 14291
subst 14265 14266 14197 14287 14292
spec 10745 14189 10746
subst 14260 14262 14197 14293 14294
refl 14257
law 14296
subst 14259 14251 14197 14295 14297
+ 1 14254
= 14255 14299
= 14253 1
* 51 14189
+ 12776 14302
* 51 14193
+ 12776 14304
= 14305 1
+ 51 14302
+ 51 14304
= 14308 309
= 14304 1
* 51 14188
+ 55 14311
* 51 14192
+ 238 14313
= 14314 1
+ 1 14311
+ 5 14313
= 14317 8
= 14313 1
* 51 13984
+ 55 14320
* 51 417
+ 238 14322
= 14323 1
+ 1 14320
+ 5 14322
= 14326 8
spec 56 13984 2002
refl 14325
law 14329
subst 14327 14320 13984 14328 14330
+ 1 14322
= 14323 14332
refl 14321
law 14334
subst 14333 55 1 11216 14335
subst 14324 14325 14188 14331 14336
spec 12082 1 12083
spec 12081 13984 14338
subst 14319 14321 14188 14337 14339
refl 14316
law 14341
subst 14318 14311 14188 14340 14342
+ 1 14313
= 14314 14344
refl 14312
law 14346
subst 14345 55 1 11216 14347
subst 14315 14316 14189 14343 14348
spec 12081 14188 14338
subst 14310 14312 14189 14349 14350
refl 14307
law 14352
subst 14309 14302 14189 14351 14353
+ 1 14304
= 14305 14355
refl 14303
law 14357
subst 14356 12776 51 12791 14358
subst 14306 14307 14190 14354 14359
spec 12798 14189 12799
subst 14301 14303 14190 14360 14361
refl 14252
law 14363
subst 14300 14250 14190 14362 14364
subst 14256 14257 14198 14298 14365
spec 10845 1 10846
spec 10844 14190 14367
subst 14196 14252 14198 14366 14368
subst 14196 14198 13999 14249 14369
* 309 14001
* 10841 14004
= 14372 10842
= 14004 1
* 309 309
* 10841 10841
= 14376 1
+ 309 14188
spec 12656 14188 13239
* 1 309
+ 12796 14380
* 51 10841
* 5 10841
+ 14382 14383
= 14384 1
+ 309 14380
+ 10841 14383
= 14387 12655
= 14383 1
+ 52 13984
+ 10678 417
+ 1 417
= 14391 14392
refl 14390
law 14394
subst 14393 52 1 2158 14395
spec 10745 1 10746
subst 14389 14390 14188 14396 14397
refl 14386
law 14399
subst 14388 14380 14188 14398 14400
+ 1 14383
= 14384 14402
= 14382 1
+ 12776 238
= 14405 1
+ 51 55
+ 51 238
= 14408 309
refl 14407
law 14410
subst 14409 55 1 11216 14411
+ 1 238
= 14405 14413
refl 12797
law 14415
subst 14414 12776 51 12791 14416
subst 14406 14407 309 14412 14417
spec 12798 1 12799
subst 14404 12797 309 14418 14419
refl 14381
law 14421
subst 14403 12796 309 14420 14422
subst 14385 14386 14378 14401 14423
spec 10844 309 14367
subst 14377 14381 14378 14424 14425
subst 14377 14378 14190 14379 14426
* 309 198
* 10841 6
= 14429 10842
refl 14428
law 14431
subst 14430 198 309 13262 14432
* 1 6
= 14004 14434
refl 14001
law 14436
subst 14435 198 309 13262 14437
subst 14374 14428 14375 14433 14438
subst 14374 14375 14190 14427 14439
refl 14371
law 14441
subst 14373 14001 14190 14440 14442
* 1 14004
= 14005 14444
refl 14002
law 14446
subst 14445 198 309 13262 14447
subst 14187 14371 14191 14443 14448
subst 14187 14191 13999 14370 14449
refl 14003
law 14451
subst 14186 14002 13999 14450 14452
subst 14008 14168 14009 14185 14453
subst 14008 14009 14000 14167 14454
subst 14007 14003 14000 14455 14452
+ 51 309
+ 51 14188
* 14457 14458
+ 51 10841
+ 51 14192
* 14460 14461
= 14462 1
+ 1 14197
+ 51 14464
+ 14458 14465
+ 5 14199
+ 51 14467
+ 14461 14468
= 14469 1
+ 14188 14465
+ 51 14471
+ 14192 14468
+ 51 14473
= 14474 309
= 14473 1
+ 13984 14465
+ 1 14477
+ 417 14468
+ 5 14479
= 14480 8
= 14479 1
+ 13984 14464
+ 51 14483
+ 417 14467
+ 51 14485
= 14486 309
= 14485 1
spec 14221 14197 14222
subst 14488 14215 13997 14226 14489
refl 14484
law 14491
subst 14487 14483 13997 14490 14492
spec 14057 14464 14064
subst 14482 14484 14025 14493 14494
refl 14478
law 14496
subst 14481 14477 14025 14495 14497
spec 14228 14465 14229
subst 14476 14478 14026 14498 14499
subst 14476 14026 13999 14027 14500
refl 14472
law 14502
subst 14475 14471 13999 14501 14503
+ 14461 1
+ 51 14227
= 14505 14506
spec 12657 14188 12658
spec 14507 14465 14508
subst 14470 14472 14000 14504 14509
* 51 14458
* 309 14458
+ 14511 14512
* 51 14461
* 10841 14461
+ 14514 14515
= 14516 1
+ 14458 14512
+ 14461 14515
= 14519 14505
= 14515 1
+ 1 13993
+ 14458 14522
+ 5 14010
+ 14461 14524
= 14525 1
+ 14188 14522
+ 51 14527
+ 14192 14524
+ 51 14529
= 14530 309
= 14529 1
+ 13984 14522
+ 1 14533
+ 417 14524
+ 5 14535
= 14536 8
spec 14221 13993 14222
refl 14534
law 14539
subst 14537 14533 14197 14538 14540
spec 14228 14522 14229
subst 14532 14534 14464 14541 14542
refl 14528
law 14544
subst 14531 14527 14464 14543 14545
spec 14507 14522 14508
subst 14526 14528 14465 14546 14547
* 1 14458
+ 14511 14549
* 5 14461
+ 14514 14551
= 14552 1
+ 14458 14549
+ 14461 14551
= 14555 14505
= 14551 1
+ 52 14270
+ 10678 14272
= 14559 1
+ 1 14270
+ 5 14272
= 14562 8
refl 14561
law 14564
subst 14563 14270 13993 14279 14565
+ 1 14272
= 14559 14567
refl 14558
law 14569
subst 14568 52 1 2158 14570
subst 14560 14561 14522 14566 14571
spec 10745 14188 10746
subst 14557 14558 14522 14572 14573
refl 14554
law 14575
subst 14556 14549 14522 14574 14576
+ 1 14551
= 14552 14578
= 14514 1
+ 12776 14311
+ 12776 14313
= 14582 1
+ 51 14311
+ 51 14313
= 14585 309
refl 14584
law 14587
subst 14586 14311 14188 14340 14588
= 14582 14344
refl 14581
law 14591
subst 14590 12776 51 12791 14592
subst 14583 14584 14458 14589 14593
spec 12798 14188 12799
subst 14580 14581 14458 14594 14595
refl 14550
law 14597
subst 14579 14511 14458 14596 14598
subst 14553 14554 14523 14577 14599
spec 10844 14458 14367
subst 14521 14550 14523 14600 14601
subst 14521 14523 14465 14548 14602
refl 14518
law 14604
subst 14520 14512 14465 14603 14605
+ 1 14515
= 14516 14607
refl 14513
law 14609
subst 14608 14511 14458 14596 14610
subst 14517 14518 14466 14606 14611
* 14460 1
+ 55 10842
= 14613 14614
spec 10845 309 10846
spec 14615 14458 14616
subst 14463 14513 14466 14612 14617
subst 14463 14466 14000 14510 14618
* 198 1
s 14620
* 14457 14621
* 14460 13990
= 14623 14613
= 13990 1
+ 14188 51
+ 14192 51
= 14627 1
+ 51 13984
+ 1 14629
spec 12114 13984 12116
+ 13984 51
+ 1 14632
+ 417 51
+ 5 14634
= 14635 8
= 14055 14392
spec 15 13984 2002
spec 14637 51 14638
refl 14633
law 14640
subst 14636 14632 14629 14639 14641
spec 14228 51 14229
subst 14628 14633 14630 14642 14643
subst 14628 14630 14458 14631 14644
s 14188
= 1 14627
+ 14188 0
s 14648
+ 14192 0
s 14650
= 14651 198
add0 14188
law 14653
refl 14649
law 14655
subst 14652 14648 14188 14654 14656
addS 14188 0
law 14658
subst 14628 14649 14646 14657 14659
refl 14626
law 14661
subst 14647 14626 14646 14660 14662
= 13990 198
= 13989 1
* 309 1
* 10841 5
= 14667 1
+ 55 13984
+ 238 417
= 14670 14392
refl 14669
law 14672
subst 14671 55 1 11216 14673
spec 10844 1 14367
subst 14668 14669 14188 14674 14675
= 13989 64
refl 14620
law 14678
subst 14677 198 309 13262 14679
subst 14665 14666 14188 14676 14680
refl 14621
law 14682
subst 14664 14620 14188 14681 14683
subst 14625 14646 14626 14663 14684
subst 14625 14626 14458 14645 14685
refl 14622
law 14687
subst 14624 14621 14458 14686 14688
* 1 13990
= 13991 14690
s 198
= 7547 1
+ 309 51
+ 10841 51
= 14695 1
+ 51 13243
+ 51 13214
= 14698 309
refl 14697
law 14700
subst 14699 13243 309 13245 14701
spec 12656 51 13239
subst 14696 14697 14457 14702 14703
s 309
= 1 14695
+ 309 0
s 14707
+ 10841 0
s 14709
= 14710 198
add0 309
law 14712
refl 14708
law 14714
subst 14711 14707 309 14713 14715
addS 309 0
law 14717
subst 14696 14708 14705 14716 14718
refl 14694
law 14720
subst 14706 14694 14705 14719 14721
= 7547 198
refl 14692
law 14724
subst 14723 198 309 13262 14725
subst 14693 14705 14694 14722 14726
subst 14693 14694 14457 14704 14727
* 14692 14621
refl 14729
law 14730
subst 14691 14692 14457 14728 14731
subst 13992 14622 14459 14689 14732
subst 13992 14459 14000 14619 14733
subst 13992 14000 14003 14456 14734
subst 13987 198 5 13988 14735
mp 13980 13981 14736
intro 14737
mp 13977 2002 14738
intro 14739
gen 14740
mp 201 13970 14741
intro 14742
dne 14743
intro 14744
gen 14745
mp 425 13968 14746
intro 14747
spec 203 1 2002
mp 322 2117 2002
mp 2113 14750 2145
intro 14751
mp 197 14749 14752
intro 14753
gen 14754
mp 416 14748 14755
intro 14756
imp 403 89
all 14758
= 9263 17
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 693 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
* 198 5
spec 393 14770 2002
spec 14769 17 14771
imp 701 89
all 14773
imp 14774 89
spec 14773 1 2002
imp 9270 701
* 458 1
+ 14778 5
= 14779 589
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 7030 14784
imp 14785 89
imp 14786 7039
all 14787
= 396 596
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 262 14793
imp 14794 89
= 596 264
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 262 14800
imp 14801 89
imp 14795 14802
all 14803
all 14804
spec 407 117 2002
spec 14805 17 14806
spec 14788 5 14807
spec 14777 1 14808
mp 403 14809 2002
mp 271 14776 14810
intro 14811
mp 14775 2002 14812
intro 14813
gen 14814
mp 14759 14772 14815
intro 14816
dne 14817
gen 14818
gen 14819
gen 14820
mp 414 14757 14821
intro 14822
mp 402 2002 9409
intro 14824
dne 14825
mp 262 2002 14826
mp 400 2002 2002
intro 14828
intro 14829
mp 402 2002 14830
intro 14831
dne 14832
spec 541 1 2002
= 1 9422
subst 14835 396 132 2002 9433
subst 4037 396 264 9434 14836
mp 265 14834 14837
intro 14838
mp 543 2002 14839
intro 14840
gen 14841
mp 399 14833 14842
intro 14843
dne 14844
mp 268 14827 14845
intro 14846
intro 14847
gen 14848
gen 14849
gen 14850
gen 14851
mp 408 14823 14852
intro 14853
= 382 173
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 380 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 392 14864
all 14865
= 7 173
imp 14867 89
all 14868
imp 14869 89
+ 13971 5
= 14871 0
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
ind 392
+ 58 0
= 14883 0
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 313 14888
imp 14889 89
spec 14879 0 2002
mp 313 2002 13180
* 198 0
+ 14893 0
= 14894 0
spec 14885 0 2002
* 6 0
+ 14897 0
= 14898 1
mul0 198
law 14900
add0 14893
law 14902
subst 14899 14893 0 14901 14903
mp 14895 14896 14904
intro 14905
mp 14887 14892 14906
intro 14907
mp 14890 14891 14908
intro 14909
mp 14881 14882 14910
+ 648 5
= 14912 376
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 12281 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
mp 386 2002 2002
intro 14923
intro 14924
mp 388 2002 14925
intro 14926
dne 14927
+ 9471 5
= 14929 638
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 12368 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
= 6 376
imp 14940 89
= 7244 638
imp 14942 89
all 14943
imp 14944 89
+ 648 173
= 14946 376
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
spec 14937 6 2002
imp 13213 89
= 7249 5
imp 14956 89
all 14957
imp 14958 89
imp 14955 14959
imp 6428 14960
spec 215 6 2002
spec 14961 376 14962
mp 8592 14963 2002
mp 14941 14964 2002
mp 14945 2002 14965
+ 381 6
= 14967 173
spec 14948 1 2002
+ 645 173
= 14970 1
s 382
s 9455
= 14973 198
refl 14972
law 14975
subst 14974 382 17 2002 14976
addS 381 5
law 14978
subst 14971 14972 173 14977 14979
mp 14968 14969 14980
intro 14981
mp 14950 14966 14982
intro 14983
mp 14953 14954 14984
intro 14985
mp 14939 2002 14986
intro 14987
+ 648 0
= 14989 376
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 10201 14994
imp 14995 89
spec 14937 0 2002
spec 313 117 2002
mp 10201 2002 14998
* 376 198
+ 15000 0
= 15001 173
spec 14991 198 2002
+ 9894 0
= 15004 1
+ 381 376
= 9735 1
+ 64 1
+ 64 173
= 15008 15009
= 1 638
= 1 173
refl 6
law 15013
subst 15012 6 376 2002 15014
refl 376
law 15016
subst 15011 376 6 15015 15017
+ 58 6
refl 15019
law 15020
subst 15010 6 376 15018 15021
subst 15007 14967 173 14980 15022
mulS 376 1
law 15024
add0 15000
law 15026
subst 15005 15000 15006 15025 15027
subst 15005 15006 173 15023 15028
mp 15002 15003 15029
intro 15030
mp 14993 14999 15031
intro 15032
mp 14996 14997 15033
intro 15034
mp 14939 2002 15035
intro 15036
mp 14941 14988 15037
intro 15038
dne 15039
mp 14939 2002 15040
intro 15041
gen 15042
mp 385 14928 15043
intro 15044
dne 15045
intro 15046
mp 388 2002 9625
intro 15048
dne 15049
mp 380 15047 15050
mp 14922 2002 15051
intro 15052
gen 15053
mp 391 2002 15054
intro 15055
dne 15056
intro 15057
gen 15058
mp 14866 14911 15059
gen 15060
mp 394 14854 15061
intro 15062
= 8 376
imp 15064 89
all 15065
imp 15066 89
imp 15067 361
imp 322 15068
all 15069
imp 15070 365
imp 15071 89
imp 15072 89
imp 322 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 373 15078
all 15079
imp 221 89
all 15081
imp 15082 89
imp 15083 361
imp 322 15084
all 15085
imp 15086 205
imp 15087 89
imp 15088 89
imp 322 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
ind 373
= 59 173
imp 15096 89
all 15097
imp 15098 89
imp 15083 15099
imp 322 15100
all 15101
imp 107 89
imp 15102 15103
imp 15104 89
imp 15105 89
imp 313 15106
imp 15107 89
spec 15092 198 2002
= 309 0
imp 15110 89
all 15111
imp 15112 89
spec 186 0 2002
spec 2130 1 2131
spec 2129 0 15115
mp 322 15116 2002
mp 15083 15117 2002
mp 15113 15114 15118
intro 15119
dne 15120
intro 15121
intro 15122
gen 15123
mp 15102 2002 15124
mp 107 15125 9245
intro 15126
mp 15105 14892 15127
intro 15128
mp 15108 15109 15129
intro 15130
mp 15094 15095 15131
= 8 638
imp 15133 89
all 15134
imp 15135 89
imp 15136 361
imp 322 15137
all 15138
imp 712 89
imp 15139 15140
imp 15141 89
imp 15142 89
imp 322 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
* 5 173
= 309 15149
imp 15150 89
all 15151
imp 15152 89
* 17 376
= 59 15154
imp 15155 89
all 15156
imp 15157 89
imp 15067 15158
imp 322 15159
all 15160
= 118 15149
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15161 15166
imp 15167 89
imp 15168 89
imp 15153 15169
imp 15170 89
spec 15146 14434 2002
= 309 173
imp 15173 89
all 15174
imp 15175 89
spec 328 6 2477
mp 322 15177 2002
spec 313 5 2002
mp 15176 15178 15179
mp 15153 2002 15180
imp 15012 89
= 70 117
imp 15183 89
all 15184
imp 15185 89
= 70 153
imp 15187 89
all 15188
imp 15189 89
imp 15186 15190
spec 342 1 2002
spec 341 5 15192
spec 15191 173 15193
imp 441 493
imp 322 15195
spec 15196 1 2002
mp 322 15197 2002
spec 344 17 12490
spec 214 173 9991
mp 15067 15200 2002
mp 15182 15201 2002
mp 380 15199 15202
mp 357 15198 15203
mp 361 15194 15204
mp 15158 2002 15205
intro 15206
= 64 15149
spec 15156 5 2002
= 1369 15154
subst 2142 1 173 2002 2144
* 1 376
= 381 15212
spec 66 173 2002
spec 15213 5 15214
subst 15210 173 1 15211 15215
mp 15208 15209 15216
intro 15217
mp 15158 2002 15218
intro 15219
mp 15182 15207 15220
intro 15221
dne 15222
intro 15223
intro 15224
gen 15225
mp 15161 2002 15226
= 8 15149
imp 15228 89
all 15229
imp 15230 89
spec 2308 1 2309
spec 10146 14434 15232
mp 126 15233 2002
spec 352 1 2002
spec 351 6 15235
mp 15176 15236 15179
mp 15231 15234 15237
mp 15165 15227 15238
intro 15239
mp 15168 15181 15240
intro 15241
mp 15171 15172 15242
intro 15243
intro 15244
mp 126 2002 2002
intro 15246
intro 15247
mp 366 2002 15248
intro 15249
dne 15250
mp 126 15245 15251
intro 15252
mp 364 2002 2002
intro 15254
intro 15255
mp 366 2002 15256
intro 15257
dne 15258
mp 364 15253 15259
intro 15260
mp 367 2002 2002
intro 15262
intro 15263
mp 369 2002 15264
intro 15265
dne 15266
mp 367 15261 15267
intro 15268
mp 369 2002 8549
intro 15270
dne 15271
mp 322 15269 15272
intro 15273
mp 370 15274 2002
mp 15148 2002 15275
intro 15276
gen 15277
mp 372 2002 15278
intro 15279
dne 15280
intro 15281
gen 15282
mp 15080 15132 15283
gen 15284
mp 375 15063 15285
intro 15286
+ 10681 1
= 15288 69
imp 15289 89
all 15290
imp 15291 89
= 25 10681
imp 15293 89
all 15294
imp 15295 89
= 118 11485
imp 15297 89
all 15298
imp 15299 89
+ 11485 1
= 15301 5
imp 15302 89
all 15303
imp 15304 89
imp 15305 126
imp 15300 15306
spec 10147 10678 10148
spec 15307 59 15308
= 5 10678
spec 9998 10678 9999
= 1 10681
refl 10678
law 15313
subst 15312 10678 5 5331 15314
mp 15310 15311 15315
mp 15296 15309 15316
= 15301 153
imp 15318 89
all 15319
imp 15320 89
imp 322 15321
imp 12303 15322
= 152 2312
imp 15324 89
all 15325
imp 15326 89
imp 113 15327
imp 10193 15328
all 15329
+ 4731 1
= 15331 153
imp 15332 89
all 15333
imp 15334 89
imp 113 15335
imp 3007 15336
all 15337
all 15338
spec 162 5 2002
spec 15339 5 15340
spec 15330 51 15341
spec 15323 1 15342
mp 8584 15343 8586
mp 322 15344 2002
mp 15292 15317 15345
intro 15346
gen 15347
gen 15348
mp 353 15287 15349
intro 15350
+ 5609 1
= 15352 13214
imp 15353 89
all 15354
imp 15355 89
= 5664 18
imp 15357 89
all 15358
imp 15359 89
imp 15360 1319
all 15361
spec 171 5 2002
spec 15362 1 15363
spec 169 51 15364
= 174 13214
imp 15366 89
all 15367
imp 15368 89
= 15352 173
imp 15370 89
all 15371
imp 15372 89
+ 5614 1
= 15374 376
imp 15375 89
all 15376
imp 15377 89
= 15374 5
imp 15379 89
all 15380
imp 15381 89
imp 6428 15382
imp 15378 15383
+ 5651 1
= 15385 17
imp 15386 89
all 15387
imp 15388 89
= 15385 5
imp 15390 89
all 15391
imp 15392 89
imp 113 15393
imp 15389 15394
all 15395
spec 130 13214 2002
spec 15396 6 15397
spec 15384 13243 15398
= 13214 6
imp 13217 15382
spec 115 13214 2002
spec 15401 6 15402
subst 15012 6 10841 13232 15014
subst 13217 10841 6 15404 13215
mp 15400 15403 15405
mp 15373 15399 15406
= 7 13214
imp 15408 89
all 15409
imp 15410 89
= 742 173
imp 15412 89
all 15413
imp 15414 89
imp 191 6428
imp 15415 15416
spec 6441 198 6442
spec 15417 13243 15418
mp 178 15419 2002
= 198 13243
imp 13242 191
spec 115 198 2002
spec 15422 13243 15423
subst 13246 13243 309 13245 13260
subst 13242 309 13243 15425 13262
mp 15421 15424 15426
mp 15411 15420 15427
mp 15369 15407 15428
mp 15356 15365 15429
intro 15430
gen 15431
gen 15432
mp 346 15351 15433
intro 15434
= 1418 426
imp 15436 89
all 15437
imp 15438 89
* 117 64
= 15440 69
spec 15437 64 2002
* 132 3776
= 15443 1
* 331 5
* 2312 17
= 15446 1369
refl 15445
law 15448
subst 15447 331 17 2002 15449
= 1 15446
spec 5531 5 5532
subst 15451 15445 15440 15452 15449
subst 15444 15445 69 15450 15453
mp 15441 15442 15454
intro 15455
mp 15439 2002 15456
intro 15457
gen 15458
mp 334 2002 15459
intro 15460
dne 15461
intro 15462
gen 15463
gen 15464
gen 15465
mp 343 15435 15466
intro 15467
+ 12776 1
= 15469 69
imp 15470 89
all 15471
imp 15472 89
= 309 12776
imp 15474 89
all 15475
imp 15476 89
= 15469 5
imp 15478 89
all 15479
imp 15480 89
imp 15481 322
imp 15477 15482
spec 2130 12776 2131
spec 15483 59 15484
= 51 12776
imp 2166 322
spec 115 51 2002
spec 15487 12776 15488
= 1 12776
refl 12776
law 15491
subst 15490 12776 51 12791 15492
mp 15486 15489 15493
mp 15477 15485 15494
= 15469 153
imp 15496 89
all 15497
imp 15498 89
imp 322 15499
imp 570 15500
= 10212 2312
imp 15502 89
all 15503
imp 15504 89
imp 113 15505
imp 437 15506
all 15507
spec 10227 5 10228
spec 15508 51 15509
spec 15501 1 15510
mp 318 15511 2002
mp 322 15512 2002
mp 15473 15495 15513
intro 15514
intro 15515
gen 15516
gen 15517
mp 330 15468 15518
intro 15519
imp 102 313
spec 180 0 2002
spec 15521 1 15522
mp 102 15523 2324
gen 15524
mp 314 15520 15525
intro 15526
= 51 245
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 243 15532
imp 15533 89
= 51 264
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
imp 262 15539
imp 15540 89
s 4691
+ 15542 1
= 15543 278
imp 15544 89
all 15545
imp 15546 89
+ 283 4691
= 51 15548
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 15547 15553
imp 15554 89
imp 15541 15555
imp 256 15556
all 15557
all 15558
imp 15534 89
imp 15559 15560
imp 15561 89
imp 15562 89
imp 15534 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
spec 305 51 2002
s 12776
= 237 15570
imp 15571 89
all 15572
imp 15573 89
* 1 15570
+ 15575 51
= 51 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15574 15581
imp 15582 89
* 173 51
s 15584
= 7 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 5
= 51 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
s 4696
+ 15599 1
* 276 51
s 15601
= 15600 15602
imp 15603 89
all 15604
imp 15605 89
* 1 15602
+ 15607 4696
= 51 15608
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 15606 15613
imp 15614 89
imp 15598 15615
imp 256 15616
all 15617
all 15618
imp 15583 89
imp 15619 15620
imp 15621 89
imp 15622 89
imp 15583 15623
imp 15624 89
spec 15566 51 2002
+ 236 0
= 15627 15570
spec 15572 0 2002
= 15627 1
+ 51 51
= 1 15570
= 15570 1
= 1 15631
= 15631 1
+ 51 0
s 15636
= 15637 198
add0 51
law 15639
refl 15637
law 15641
subst 15638 15636 51 15640 15642
addS 51 0
law 15644
subst 15635 15637 236 15643 15645
refl 15631
law 15647
subst 15634 15631 236 15646 15648
= 15570 198
refl 15570
law 15651
subst 15650 12776 51 12791 15652
subst 15633 236 15631 15649 15653
subst 15632 15570 15631 15654 15652
+ 15631 0
add0 15631
law 15657
= 15627 13248
refl 15627
law 15660
subst 15659 236 15631 15649 15661
subst 15630 15656 15631 15658 15662
subst 15630 15631 15570 15655 15663
mp 15628 15629 15664
intro 15665
mp 15574 2002 15666
* 0 15570
+ 15668 51
= 51 15669
spec 15578 0 2002
= 1 15669
= 15669 1
+ 0 51
spec 3 51 2002
= 15669 13243
= 15668 1
* 0 15631
spec 49 15631 2002
= 15668 48
refl 15668
law 15681
subst 15680 15570 15631 15654 15682
subst 15677 15678 0 15679 15683
refl 15669
law 15685
subst 15676 15668 0 15684 15686
subst 15673 15674 51 15675 15687
subst 15672 15669 51 15688 15686
mp 15670 15671 15689
intro 15690
mp 15580 15667 15691
intro 15692
mp 15583 2002 15693
mp 15619 2002 8648
mp 15583 15695 15693
intro 15696
mp 15622 15694 15697
intro 15698
mp 15625 15626 15699
intro 15700
mp 15568 15569 15701
intro 15702
gen 15703
mp 308 15527 15704
intro 15705
imp 122 89
= 226 225
= 225 4659
= 17 117
imp 15709 15710
imp 13185 15711
= 4659 226
imp 15713 1600
imp 1319 15714
all 15715
spec 231 5 2002
spec 15716 17 15717
spec 15712 1 15718
imp 15140 441
spec 211 17 2002
spec 15720 5 15721
mp 15707 15722 2002
mp 452 15719 15723
* 117 6
= 1 15725
refl 225
law 15727
subst 15726 225 226 2002 15728
mp 15708 15724 15729
subst 1612 5 17 15730 2225
mp 37 2002 15731
intro 15732
= 4659 225
imp 15734 6109
imp 137 15735
* 132 198
= 15737 226
imp 15738 2725
imp 2301 15739
all 15740
spec 231 17 2002
spec 15741 5 15742
spec 15736 1 15743
mp 122 15744 2002
mp 227 15745 2002
mp 37 2002 15746
intro 15747
mp 15707 15733 15748
intro 15749
dne 15750
intro 15751
gen 15752
gen 15753
gen 15754
mp 235 15706 15755
intro 15756
= 14434 0
= 132 133
= 1 10855
refl 5364
law 15761
subst 15760 5364 117 11649 15762
subst 15759 0 1 2145 15763
subst 2979 118 17 2002 15764
intro 15765
= 15008 0
= 11322 0
imp 15768 196
spec 223 64 2002
spec 15769 1 15770
+ 3776 5
= 15772 1
= 1 15149
mulS 1 5
law 15775
refl 14434
law 15777
subst 15774 14434 15008 15776 15778
subst 15773 14434 0 2002 15779
mp 15767 15771 15780
mp 196 15766 15781
intro 15782
+ 15725 14434
+ 15725 0
= 15784 15785
+ 1 15149
= 15787 13248
= 15149 0
imp 15788 15789
+ 1 15154
= 15791 13
= 15154 5
imp 15792 15793
all 15794
spec 46 14434 2002
spec 15795 0 15796
spec 15790 15725 15797
* 132 173
+ 15799 15149
= 15800 1
* 118 6
* 5663 173
= 15803 1
* 17 6
* 117 173
= 15806 1
+ 15799 0
= 1 15808
add0 15725
law 15810
refl 15785
law 15812
subst 15809 15785 15725 15811 15813
= 1 15799
refl 15725
law 15816
subst 15815 15725 15805 2002 15817
subst 15807 15725 15785 15814 15818
* 1 173
= 15803 15820
refl 15802
law 15822
subst 15821 118 17 2002 15823
subst 15804 15805 15785 15819 15824
+ 4696 117
+ 64 15826
+ 1 15827
= 1 15803
* 5610 10841
+ 5 132
* 15831 5581
= 15832 1
+ 1 64
+ 15834 15826
+ 13484 1
+ 5 11322
= 15836 15837
spec 22 64 10627
spec 15838 15826 15839
* 1 10841
* 117 10841
+ 15841 15842
* 5 5581
* 132 5581
+ 15844 15845
= 15846 1
+ 15834 15842
+ 13484 15845
= 15849 15836
= 15845 1
+ 117 4696
spec 11071 4696 11072
+ 11485 153
* 132 51
+ 15855 151
= 15856 1
+ 117 153
+ 132 151
= 15859 133
refl 15858
law 15861
subst 15860 153 4696 4712 15862
= 15856 13769
spec 53 117 2002
refl 15854
law 15866
subst 15864 11485 117 15865 15867
subst 15857 15858 15852 15863 15868
* 132 309
+ 15855 1418
= 15870 15871
spec 13554 51 13555
spec 15872 5 15873
subst 15851 15854 15852 15869 15874
subst 15851 15852 15826 15853 15875
refl 15848
law 15877
subst 15850 15842 15826 15876 15878
+ 1 15845
= 15846 15880
= 15844 1
+ 52 64
+ 10678 3776
+ 1 3776
= 15884 15885
refl 15883
law 15887
subst 15886 52 1 2158 15888
spec 10745 5 10746
subst 15882 15883 15834 15889 15890
refl 15843
law 15892
subst 15881 15841 15834 15891 15893
subst 15847 15848 15835 15879 15894
* 15831 1
+ 59 1418
= 15896 15897
spec 79 117 10756
spec 15898 10841 15899
subst 15833 15843 15835 15895 15900
subst 15833 15835 15828 15840 15901
* 5610 6
* 15831 173
= 15904 15896
refl 15903
law 15906
subst 15905 6 10841 13232 15907
spec 11071 1 11072
subst 15821 118 5610 15909 15823
subst 15804 15903 15830 15908 15910
subst 15804 15830 15828 15902 15911
subst 15829 15802 15828 15912 15823
+ 15826 15834
+ 4676 132
+ 15915 13484
= 15916 1
+ 64 117
+ 1 15918
+ 4696 15919
+ 3776 132
+ 5 15921
+ 4676 15922
= 15923 1
+ 4696 15918
+ 1 15925
+ 4676 15921
+ 5 15927
= 15928 8
+ 4676 11322
+ 3776 12642
= 15930 15931
spec 13661 64 13662
spec 15932 117 15933
refl 15926
law 15935
subst 15929 15925 15827 15934 15936
spec 13661 1 13662
spec 12644 15918 15938
subst 15924 15926 15828 15937 15939
+ 117 15834
+ 4696 15941
+ 132 13484
+ 4676 15943
= 15944 12642
= 15943 1
+ 117 64
+ 1 15947
+ 132 3776
+ 5 15949
= 15950 8
spec 11071 64 11072
refl 15948
law 15953
subst 15951 15947 15918 15952 15954
spec 5646 64 11091
subst 15946 15948 15919 15955 15956
refl 15942
law 15958
subst 15945 15941 15919 15957 15959
+ 15915 1
+ 4676 133
= 15961 15962
+ 874 5
+ 15964 1
= 15965 13657
all 15966
spec 23 4696 2002
spec 15967 117 15968
spec 15963 15834 15969
subst 15917 15942 15920 15960 15970
subst 15917 15920 15828 15940 15971
+ 15826 14434
+ 15915 15149
= 15974 15961
= 15149 1
= 15149 59
subst 15977 6 10841 13232 15778
subst 15976 15841 15834 15891 15978
refl 15973
law 15980
subst 15975 14434 15834 15979 15981
= 15800 15787
= 15799 1
= 15799 1418
subst 15985 6 10841 13232 15817
subst 15984 15842 15826 15876 15986
refl 15784
law 15988
subst 15983 15725 15826 15987 15989
subst 15801 15973 15914 15982 15990
subst 15801 15914 15828 15972 15991
subst 15801 15828 15802 15913 15992
subst 15801 15802 15785 15825 15993
mp 15786 15798 15994
mp 15758 15783 15995
mp 6109 2002 15996
intro 15997
gen 15998
mp 121 2002 15999
intro 16000
dne 16001
intro 16002
intro 16003
gen 16004
gen 16005
gen 16006
mp 232 15757 16007
intro 16008
+ 5 198
= 16010 0
= 198 0
imp 16011 16012
imp 222 16013
all 16014
= 13248 0
imp 16016 1458
ind 222
intro 2327
mp 16017 16018 16019
= 9 0
nz 8
law 16022
s 18
= 16024 1
+ 17 6
= 1 16026
addS 5 1
law 16028
refl 16010
law 16030
subst 16027 16010 9 16029 16031
subst 16025 16010 0 2002 16032
mp 16021 16023 16033
intro 16034
dne 16035
intro 16036
intro 16037
gen 16038
mp 16015 16020 16039
gen 16040
mp 224 16009 16041
intro 16042
spec 6441 1 6442
spec 12258 5 16044
spec 7528 1 7529
mp 113 16046 2002
mp 192 16047 2002
mp 191 16045 16048
mp 209 16049 2002
mp 8629 8630 16050
intro 16051
dne 16052
intro 16053
intro 16054
gen 16055
gen 16056
mp 220 16043 16057
intro 16058
mp 197 14749 2002
= 639 117
imp 16061 89
all 16062
imp 16063 89
spec 16062 1 2002
+ 638 5
= 16066 1
= 1 138
refl 140
law 16069
subst 16068 140 17 2002 16070
subst 1716 17 140 16071 2173
= 16066 133
+ 51 5610
+ 117 198
+ 132 6
= 1 16076
= 16076 1
+ 132 10841
= 16079 1
+ 51 5663
= 16081 309
refl 5642
law 16083
subst 16082 118 5610 15909 16084
+ 132 309
+ 51 133
= 16086 16087
spec 11083 51 11084
spec 16088 1 16089
subst 16080 5642 16074 16085 16090
= 16076 133
refl 16075
law 16093
subst 16092 198 309 13262 16094
subst 16078 5641 16074 16091 16095
subst 16077 16075 16074 16096 16094
+ 5583 1
+ 5639 5
= 16099 1
+ 5639 1
= 16101 16087
spec 12657 117 12658
spec 16102 1 16103
subst 16100 5642 16074 16085 16104
= 16066 13
refl 742
law 16107
subst 16106 376 5583 11659 16108
subst 16067 16098 16074 16105 16109
subst 16067 16074 16075 16097 16110
subst 16073 198 5 13988 16111
subst 16067 140 17 16072 16112
mp 12253 16065 16113
intro 16114
mp 16064 2002 16115
intro 16116
gen 16117
mp 201 16060 16118
intro 16119
dne 16120
mp 12256 2002 16121
intro 16122
= 117 118
subst 16124 0 1 2145 5370
subst 6723 25 5 2002 16125
mp 37 2002 16126
intro 16127
dne 16128
mp 12256 2002 16129
intro 16130
mp 197 16123 16131
intro 16132
dne 16133
mp 12256 2002 16134
intro 16135
gen 16136
mp 112 2002 16137
intro 16138
dne 16139
intro 16140
intro 16141
gen 16142
gen 16143
mp 216 16059 16144
intro 16145
imp 191 89
= 8 173
imp 16148 89
all 16149
imp 16150 89
imp 16147 16151
all 16152
imp 211 16153
all 16154
imp 102 89
imp 16156 15083
all 16157
ind 211
mp 102 2002 2324
intro 16160
dne 16161
intro 16162
gen 16163
mp 16158 16159 16164
= 25 376
imp 16166 89
all 16167
imp 16168 89
spec 180 1 2002
spec 179 17 16170
spec 15720 1 2002
= 639 6
imp 16173 89
all 16174
imp 16175 89
imp 712 16176
spec 180 17 2002
spec 16177 1 16178
mp 126 16179 2002
subst 6438 198 5 13988 16180
mp 12256 2002 16181
intro 16182
mp 365 16172 16183
mp 357 16171 16184
subst 15136 198 5 13988 16185
mp 16169 2002 16186
intro 16187
gen 16188
mp 201 16060 16189
intro 16190
dne 16191
mp 16151 2002 16192
intro 16193
spec 102 6 2002
subst 15067 0 1 2145 16195
mp 16151 2002 16196
intro 16197
mp 197 16194 16198
intro 16199
dne 16200
intro 16201
gen 16202
intro 16203
gen 16204
mp 16155 16165 16205
mp 212 16146 16206
intro 16207
imp 16012 89
= 6 198
imp 16210 89
all 16211
imp 16212 89
imp 16209 16213
imp 203 16214
all 16215
= 0 198
imp 16217 89
all 16218
imp 16219 89
imp 1471 16220
ind 203
dne 3565
intro 16223
mp 16221 16222 16224
= 198 198
spec 16211 1 2002
refl 198
law 16228
mp 16226 16227 16229
intro 16230
intro 16231
intro 16232
gen 16233
mp 16216 16225 16234
mp 204 16208 16235
intro 16236
mp 191 16045 2002
spec 115 1 2002
spec 114 5 16239
subst 1612 5 1 2002 2225
mp 2142 16240 16241
mp 209 16238 16242
mp 8629 8630 16243
intro 16244
intro 16245
gen 16246
gen 16247
mp 195 16237 16248
intro 16249
nz 1
law 16251
= 16010 13218
+ 1 6
= 16254 13248
= 6 0
imp 16255 16256
+ 1 173
= 16258 13
= 173 5
imp 16259 16260
all 16261
spec 46 198 2002
spec 16262 0 16263
spec 16257 5 16264
= 16026 1
= 1 5363
refl 13218
law 16268
subst 16267 13218 5 13222 16269
subst 13198 5 13218 16270 2002
+ 17 10841
= 16272 1
+ 17 309
= 16274 13207
spec 10925 51 10926
spec 16275 1 16276
subst 16273 12113 13195 13205 16277
= 16026 25
subst 16279 198 309 13262 16031
subst 16266 12112 13195 16278 16280
subst 16266 13195 7 13237 16281
subst 16266 7 13218 16271 16282
mp 16253 16265 16283
mp 16012 16252 16284
mp 89 2002 16285
intro 16286
gen 16287
mp 184 2002 16288
intro 16289
dne 16290
intro 16291
gen 16292
mp 187 16250 16293
intro 16294
spec 15413 1 2002
+ 376 5
= 16297 198
= 1 140
refl 25
law 16300
subst 16299 25 5 2002 16301
subst 1612 5 25 16302 2225
= 16297 1
+ 51 42
s 25
s 140
= 1 16307
= 16307 1
+ 42 51
+ 5 117
+ 16311 51
= 16312 1
+ 1 5581
spec 12114 17 12116
+ 1 5609
+ 5 5614
= 16317 8
refl 16316
law 16319
subst 16318 5609 5581 5613 16320
+ 16311 1
= 16322 10923
spec 22 17 10627
spec 16323 51 16324
subst 16313 16316 16314 16321 16325
subst 16313 16314 16305 16315 16326
s 42
= 1 16312
+ 42 0
s 16330
+ 16311 0
s 16332
= 16333 198
add0 42
law 16335
refl 16331
law 16337
subst 16334 16330 42 16336 16338
addS 42 0
law 16340
subst 16313 16331 16328 16339 16341
refl 16310
law 16343
subst 16329 16310 16328 16342 16344
= 16307 198
spec 5611 1 5612
refl 16306
law 16348
subst 16346 25 42 16347 16349
subst 16309 16328 16310 16345 16350
subst 16309 16310 16305 16327 16351
subst 16308 16306 16305 16352 16349
+ 5583 5
= 16354 1
+ 51 140
= 16356 309
refl 13207
law 16358
subst 16357 25 42 16347 16359
= 16098 5642
spec 12657 17 12658
spec 16361 1 16362
subst 16355 13207 16305 16360 16363
= 16297 13
refl 174
law 16366
subst 16365 173 5581 5629 16367
subst 16304 13206 16305 16364 16368
subst 16304 16305 16306 16353 16369
subst 16298 25 5 16303 16370
mp 175 16296 16371
intro 16372
mp 15415 2002 16373
intro 16374
gen 16375
mp 112 2002 16376
intro 16377
dne 16378
intro 16379
gen 16380
gen 16381
mp 181 16295 16382
intro 16383
spec 135 1 2002
+ 118 5
= 16386 18
= 5664 118
= 5663 117
imp 16388 16389
= 8084 8
= 8083 5
imp 16391 16392
all 16393
spec 40 118 2002
spec 16394 17 16395
spec 16390 5 16396
+ 5663 17
= 16398 1
+ 1 16311
+ 138 5
= 1 16401
= 16401 1
+ 5576 5
= 16404 1
+ 5 5610
spec 32 117 10941
+ 17 5663
= 16408 25
refl 10923
law 16410
subst 16409 118 5610 15909 16411
+ 5576 1
+ 17 133
= 16413 16414
spec 10585 117 10586
spec 16415 1 16416
subst 16405 10923 16406 16412 16417
subst 16405 16406 16400 16407 16418
= 16401 13
spec 11071 5 11072
refl 164
law 16422
subst 16420 140 16311 16421 16423
subst 16403 16322 16400 16419 16424
subst 16402 164 16400 16425 16423
+ 5610 5
+ 15831 17
= 16428 1
+ 1 140
+ 5 138
= 16431 8
refl 16430
law 16433
subst 16432 140 16311 16421 16434
+ 15831 1
= 16436 5645
spec 22 117 10627
spec 16437 5 16438
subst 16429 16430 16400 16435 16439
= 16398 42
refl 16386
law 16442
subst 16441 118 5610 15909 16443
subst 16399 16427 16400 16440 16444
subst 16399 16400 164 16426 16445
subst 16399 164 18 2002 16446
mp 16387 16397 16447
mp 119 16385 16448
intro 16449
mp 137 2002 16450
intro 16451
gen 16452
mp 167 2002 16453
intro 16454
dne 16455
intro 16456
gen 16457
gen 16458
gen 16459
mp 172 16384 16460
intro 16461
+ 1128 1
= 16463 151
imp 16464 89
all 16465
imp 16466 89
+ 5435 1
= 16468 1128
imp 16469 89
all 16470
imp 16471 89
+ 4696 1418
+ 1128 16473
= 16474 151
spec 16470 16473 2002
+ 4676 64
+ 5435 16477
= 16478 1048
= 1 10473
refl 552
law 16481
subst 16480 552 132 2002 16482
subst 9424 132 552 16483 9426
* 10473 5
+ 4676 16485
+ 5435 16486
* 10473 1
= 16487 16488
= 1 5663
refl 118
law 16491
subst 16490 118 17 2002 16492
subst 1716 17 118 16493 2173
= 16487 1
+ 4696 874
+ 2456 16496
+ 64 16497
* 552 118
* 10473 5663
= 1 16500
= 16500 1
+ 5 272
* 16503 5610
+ 17 589
* 16505 15831
= 16506 1
+ 64 4696
+ 2456 874
+ 16508 16509
+ 3776 4676
+ 927 6973
+ 16511 16512
= 16513 1
+ 4696 16509
+ 64 16515
+ 4676 16512
+ 3776 16517
= 16518 11322
+ 4676 10555
+ 927 12642
= 16520 16521
spec 13661 2456 13662
spec 16522 874 16523
refl 16516
law 16525
subst 16519 16515 16497 16524 16526
+ 16511 1
= 16528 15931
spec 11432 4696 11433
spec 16529 16509 16530
subst 16514 16516 16498 16527 16531
* 5 5610
* 272 5610
+ 16533 16534
* 17 15831
* 589 15831
+ 16536 16537
= 16538 1
+ 16508 16534
+ 16511 16537
= 16541 16528
= 16537 1
+ 1273 1128
+ 6849 5435
= 16545 1
+ 2456 1128
+ 927 5435
= 16548 10555
spec 11152 117 11153
refl 16547
law 16551
subst 16549 1128 874 16550 16552
+ 1 5435
= 16545 16554
refl 16544
law 16556
subst 16555 1273 2456 11154 16557
subst 16546 16547 16509 16553 16558
* 589 8
+ 6849 1544
= 16560 16561
* 596 8
* 596 5
+ 16564 1816
= 16563 16565
all 16566
spec 74 272 2002
spec 16567 1 16568
spec 16562 117 16569
subst 16543 16544 16509 16559 16570
refl 16540
law 16572
subst 16542 16534 16509 16571 16573
+ 1 16537
= 16538 16575
= 16536 1
+ 59 4696
+ 69 4676
= 16579 13506
refl 16578
law 16581
subst 16580 59 64 12702 16582
spec 10695 1 10696
spec 72 117 16584
subst 16577 16578 16508 16583 16585
refl 16535
law 16587
subst 16576 16533 16508 16586 16588
subst 16539 16540 16510 16574 16589
* 16505 1
+ 70 1544
= 16591 16592
* 140 1
+ 331 59
= 16594 16595
all 16596
spec 80 5 2002
spec 16597 272 16598
spec 16593 5610 16599
subst 16507 16535 16510 16590 16600
subst 16507 16510 16498 16532 16601
* 16503 118
* 16505 5663
= 16604 16591
refl 16603
law 16606
subst 16605 118 5610 15909 16607
* 1 5663
= 16500 16609
spec 10786 5 10787
refl 16499
law 16612
subst 16610 552 16503 16611 16613
subst 16502 16603 16504 16608 16614
subst 16502 16504 16498 16602 16615
subst 16501 16499 16498 16616 16613
+ 2456 4696
+ 64 16618
+ 874 16619
+ 927 4676
+ 3776 16621
+ 6973 16622
= 16623 1
+ 874 16618
+ 64 16625
+ 6973 16621
+ 3776 16627
= 16628 11322
= 16627 1
+ 874 4696
+ 2456 16631
+ 6973 4676
+ 927 16633
= 16634 10555
+ 6973 1
+ 1 6973
= 16636 16637
spec 15 874 2002
spec 16638 4696 16639
refl 16632
law 16641
subst 16635 16631 16496 16640 16642
+ 6973 10555
+ 927 16636
= 16644 16645
+ 7000 8
+ 7000 1
+ 5 16648
= 16647 16649
all 16650
spec 34 874 2002
spec 16651 2456 16652
spec 16646 4696 16653
subst 16630 16632 16497 16643 16654
refl 16626
law 16656
subst 16629 16625 16497 16655 16657
+ 6973 11322
+ 3776 16636
= 16659 16660
spec 16651 64 16652
spec 16661 16618 16662
subst 16624 16626 16498 16658 16663
* 552 1
+ 4696 16665
+ 874 16666
+ 6973 16486
= 16668 16636
= 16486 1
+ 64 2456
+ 4696 16671
+ 3776 927
+ 4676 16673
= 16674 1
+ 4696 2456
+ 64 16676
+ 4676 927
+ 3776 16678
= 16679 11322
spec 13507 2456 13508
refl 16677
law 16682
subst 16680 16676 16618 16681 16683
spec 15932 2456 15933
subst 16675 16677 16619 16684 16685
= 16486 12642
= 16485 1
* 16503 1
* 16505 5
= 16690 1
+ 59 1273
+ 69 6849
= 16693 1
+ 64 1273
+ 3776 6849
= 16696 11322
refl 16695
law 16698
subst 16697 1273 2456 11154 16699
= 16693 11158
refl 16692
law 16702
subst 16701 59 64 12702 16703
subst 16694 16695 16671 16700 16704
spec 16593 1 16599
subst 16691 16692 16671 16705 16706
= 16485 64
refl 16665
law 16709
subst 16708 552 16503 16611 16710
subst 16688 16689 16671 16707 16711
refl 16666
law 16713
subst 16687 16665 16671 16712 16714
subst 16670 16672 16619 16686 16715
refl 16667
law 16717
subst 16669 16666 16619 16716 16718
+ 1 16486
= 16487 16720
+ 1128 16666
refl 16722
law 16723
subst 16721 1128 874 16550 16724
subst 16495 16667 16620 16719 16725
subst 16495 16620 16498 16664 16726
subst 16495 16498 16499 16617 16727
subst 16489 118 17 16494 16728
subst 16479 552 132 16484 16729
mp 16475 16476 16730
intro 16731
mp 16472 2002 16732
intro 16733
gen 16734
mp 121 2002 16735
intro 16736
dne 16737
mp 16467 2002 16738
intro 16739
gen 16740
mp 136 2002 16741
intro 16742
dne 16743
intro 16744
intro 16745
gen 16746
gen 16747
gen 16748
gen 16749
mp 163 16462 16750
intro 16751
+ 5573 1
= 16753 138
imp 16754 89
all 16755
imp 16756 89
+ 1131 1
= 16758 5573
imp 16759 89
all 16760
imp 16761 89
+ 5573 8
= 16763 138
spec 16760 8 2002
+ 1131 18
= 16766 5610
+ 10473 1
= 16766 16768
= 16766 1
+ 5 5636
+ 1 16771
+ 552 118
+ 10473 5663
= 1 16774
= 16774 1
+ 16503 5610
+ 16505 15831
= 16778 1
+ 1 5636
+ 5 16780
spec 32 5636 10941
+ 272 5610
+ 5 16783
+ 589 15831
+ 17 16785
= 16786 25
= 16785 1
+ 1 5573
+ 5 1131
= 16790 8
spec 10786 117 10787
refl 16789
law 16793
subst 16791 5573 5636 16792 16794
+ 596 8
+ 5 1770
= 16796 16797
all 16798
spec 34 272 2002
spec 16799 1 16800
spec 5601 117 16801
subst 16788 16789 16780 16795 16802
refl 16784
law 16804
subst 16787 16783 16780 16803 16805
+ 16505 1
+ 17 1493
= 16807 16808
spec 10585 272 10586
spec 16809 5610 16810
subst 16779 16784 16781 16806 16811
subst 16779 16781 16772 16782 16812
+ 16503 118
+ 16505 5663
= 16815 16807
refl 16814
law 16817
subst 16816 118 5610 15909 16818
+ 1 5663
= 16774 16820
refl 16773
law 16822
subst 16821 552 16503 16611 16823
subst 16776 16814 16777 16819 16824
subst 16776 16777 16772 16813 16825
subst 16775 16773 16772 16826 16823
+ 5636 13
+ 132 589
+ 16829 10636
= 16830 1
+ 1 16503
+ 117 16832
+ 5 16505
+ 132 16834
= 16835 1
+ 117 16503
+ 1 16837
+ 132 16505
+ 5 16839
= 16840 8
+ 132 25
= 16842 16414
spec 11083 5 11084
spec 16843 272 16844
refl 16838
law 16846
subst 16841 16837 16771 16845 16847
spec 5646 16503 11091
subst 16836 16838 16772 16848 16849
+ 272 13
+ 117 16851
+ 589 10636
+ 132 16853
= 16854 133
= 16853 1
+ 1 552
+ 5 10473
= 16858 8
refl 16857
law 16860
subst 16859 552 16503 16611 16861
spec 5601 5 16801
subst 16856 16857 16832 16862 16863
refl 16852
law 16865
subst 16855 16851 16832 16864 16866
+ 16829 1
+ 132 1493
= 16868 16869
+ 552 1
= 16871 11080
all 16872
spec 23 117 2002
spec 16873 272 16874
spec 16870 13 16875
subst 16831 16852 16833 16867 16876
subst 16831 16833 16772 16850 16877
+ 5636 8
+ 16829 18
= 16880 16868
refl 16879
law 16882
subst 16881 8 13 10883 16883
+ 1 18
= 16766 16885
refl 16763
law 16887
subst 16886 5573 5636 16792 16888
subst 16770 16879 16828 16884 16889
subst 16770 16828 16772 16878 16890
subst 16770 16772 16773 16827 16891
subst 16769 118 17 16494 16892
subst 16767 552 132 16484 16893
mp 16764 16765 16894
intro 16895
mp 16762 2002 16896
intro 16897
gen 16898
mp 121 2002 16899
intro 16900
dne 16901
mp 16757 2002 16902
intro 16903
gen 16904
mp 136 2002 16905
intro 16906
dne 16907
intro 16908
intro 16909
gen 16910
gen 16911
gen 16912
gen 16913
mp 150 16752 16914
intro 16915
= 5644 17
spec 3005 8 2002
+ 272 18
= 16919 1
= 16919 13
= 1 8083
subst 16922 5663 117 2002 8205
refl 117
law 16924
subst 1836 117 5663 16923 16925
+ 1 15831
+ 8083 5
= 1 16928
= 16928 1
+ 8385 5
= 16931 1
+ 5 9457
spec 32 132 10941
+ 17 552
= 16935 25
spec 5590 1 5591
refl 5645
law 16938
subst 16936 133 9457 16937 16939
+ 8385 1
+ 17 1334
= 16941 16942
spec 10585 132 10586
spec 16943 1 16944
subst 16932 5645 16933 16940 16945
subst 16932 16933 16927 16934 16946
= 16928 13
spec 5590 5 5591
refl 5664
law 16950
subst 16948 5663 15831 16949 16951
subst 16930 16436 16927 16947 16952
subst 16929 5664 16927 16953 16951
+ 132 13
+ 272 10636
= 16956 1
+ 5 8083
= 16958 8
refl 16820
law 16960
subst 16959 5663 15831 16949 16961
spec 5602 1 5603
spec 11082 5 16963
subst 16957 16820 16927 16962 16964
= 16919 1334
refl 5644
law 16967
subst 16966 8 13 10883 16968
subst 16920 16955 16927 16965 16969
subst 16920 16927 5664 16954 16970
subst 16921 5663 117 16926 16971
subst 16920 118 17 16494 16972
mp 16917 16918 16973
intro 16974
mp 3007 2002 16975
intro 16976
gen 16977
mp 121 2002 16978
intro 16979
dne 16980
mp 1319 2002 16981
intro 16982
gen 16983
mp 121 2002 16984
intro 16985
dne 16986
intro 16987
intro 16988
gen 16989
gen 16990
gen 16991
mp 131 16916 16992
intro 16993
= 13218 1
spec 111 0 2002
= 5363 1
subst 16997 5 1 2002 13222
mp 16995 16996 16998
intro 16999
intro 17000
gen 17001
gen 17002
mp 116 16994 17003
intro 17004
= 13243 198
spec 105 51 2002
= 1 6
subst 17008 198 309 13262 16229
subst 13247 309 198 17009 13245
mp 17006 17007 17010
intro 17011
gen 17012
mp 108 17005 17013
intro 17014
spec 100 1 2002
spec 3 1 2002
mp 3 17016 17017
intro 17018
gen 17019
mp 103 17015 17020
intro 17021
= 13248 1
spec 95 0 2002
mp 17023 17024 13252
intro 17025
gen 17026
mp 98 17022 17027
intro 17028
spec 90 1 2002
mp 56 17030 11216
intro 17031
gen 17032
mp 93 17029 17033
intro 17034
* 69 198
* 17 226
= 17036 17037
imp 84 17038
all 17039
* 59 0
* 1 0
* 5 17042
= 17041 17043
ind 84
* 69 0
= 17046 1
* 5 0
= 2341 70
= 1 17048
mul0 1
law 17051
refl 17042
law 17053
subst 17050 17042 0 17052 17054
refl 17048
law 17056
subst 17049 0 17042 17055 17057
= 1 2341
mul0 5
law 17060
subst 17059 17048 0 17061 17057
subst 2113 17048 17043 17058 17062
mul0 59
law 17064
subst 17047 0 17043 17063 17065
mp 17044 17045 17066
* 426 6
= 17068 1
+ 82 69
* 426 5
+ 17071 426
= 17072 1
+ 83 69
+ 13910 426
= 17075 1
+ 59 5
* 17 17077
+ 69 17
* 117 17079
= 17080 331
= 1 15805
mulS 5 1
law 17083
refl 226
law 17085
subst 17082 226 17077 17084 17086
refl 17078
law 17088
subst 17081 17077 226 17087 17089
= 1 17080
+ 69 1
* 117 17092
+ 13910 331
= 17093 17094
spec 11498 59 11499
spec 17095 5 17096
subst 17091 17078 17074 17097 17089
subst 17076 17078 17037 17090 17098
= 17072 13001
refl 17070
law 17101
subst 17100 82 83 2002 17102
subst 17073 17074 17037 17099 17103
mulS 69 1
law 17105
subst 17069 17070 17037 17104 17106
intro 17107
gen 17108
mp 17040 17067 17109
gen 17110
gen 17111
mp 87 17035 17112
intro 17113
+ 117 17
* 17115 5
= 17116 1
* 1 18
* 5 17115
= 17119 1
+ 1369 64
+ 4696 3776
= 17122 1
+ 70 64
+ 153 3776
= 17125 2279
spec 66 1 2002
spec 65 5 17127
refl 17124
law 17129
subst 17126 64 59 17128 17130
= 17122 15885
spec 65 17 17127
refl 17121
law 17134
subst 17132 1369 70 17133 17135
subst 17123 17124 77 17131 17136
* 5 118
+ 4696 59
= 17138 17139
spec 73 17 10731
spec 17140 5 17141
subst 17120 17121 77 17137 17142
* 17115 1
* 1 17115
= 17144 17145
spec 66 18 2002
spec 17146 1 17147
subst 17117 17118 77 17143 17148
gen 17149
gen 17150
gen 17151
mp 81 17114 17152
intro 17153
* 17 16010
+ 69 225
= 17155 17156
imp 72 17157
all 17158
* 5 13248
+ 59 17048
= 17160 17161
ind 72
* 17 13218
= 17164 1
= 69 1
+ 59 0
+ 69 0
= 17168 17092
refl 17167
law 17170
subst 17169 0 17048 17062 17171
= 1 17168
add0 59
law 17174
subst 17173 17167 59 17175 17171
subst 17166 17167 17161 17172 17176
= 17164 70
refl 17160
law 17179
subst 17178 13248 1 13252 17180
subst 17165 59 17161 17177 17181
mp 17162 17163 17182
* 117 16026
= 17184 1
* 17 9
* 117 16024
= 17187 1
+ 68 17
* 117 18
+ 17190 117
= 17191 1
+ 71 17
+ 426 153
+ 17194 117
= 17195 1
+ 70 17
+ 69 17197
+ 153 117
+ 426 17199
+ 426 1
= 17200 17201
mulS 17 1
law 17203
subst 15726 225 17197 17204 15728
refl 17198
law 17206
subst 17202 17197 225 17205 17207
+ 17194 1
+ 426 2279
= 17209 17210
+ 4674 5
+ 17212 1
+ 4674 8
= 17213 17214
all 17215
spec 23 69 2002
spec 17216 70 17217
spec 17211 17 17218
subst 17196 17198 17156 17208 17219
= 17191 5610
refl 17189
law 17222
subst 17221 68 71 2002 17223
subst 17192 17193 17156 17220 17224
mulS 17 8
law 17226
subst 17188 17189 17156 17225 17227
= 17184 331
refl 17155
law 17230
subst 17229 16010 9 16029 17231
subst 17185 17186 17156 17228 17232
intro 17233
gen 17234
mp 17159 17183 17235
gen 17236
gen 17237
mp 75 17154 17238
intro 17239
= 226 14770
imp 65 17241
all 17242
= 17042 48
ind 65
= 17048 1
subst 2264 48 0 2262 2266
subst 17246 0 48 17247 17052
mp 17244 17245 17248
= 15805 1
= 17079 1
+ 64 5
* 6 17
= 1 17253
spec 62 1 2002
spec 61 5 17255
refl 14770
law 17257
subst 17254 14770 17252 17256 17258
= 17079 42
refl 17077
law 17261
subst 17260 59 64 2002 17262
subst 17251 17252 14770 17259 17263
subst 17250 17077 14770 17264 17084
intro 17265
gen 17266
mp 17243 17249 17267
gen 17268
mp 67 17240 17269
intro 17270
* 6 198
+ 226 198
= 17272 17273
imp 61 17274
all 17275
+ 17042 0
= 14893 17277
ind 61
= 14897 1
+ 17048 0
= 1 17281
add0 17042
law 17283
refl 17277
law 17285
subst 17282 17277 17042 17284 17286
subst 2113 17042 17277 17287 17055
subst 17280 0 17277 17288 14901
mp 17278 17279 17289
* 173 6
= 17291 1
+ 13471 173
= 17293 1
+ 60 6
+ 69 5
+ 17296 173
= 17297 1
+ 60 5
s 17299
+ 17296 17
s 17301
= 17302 1
+ 17077 1
s 17304
+ 17079 5
s 17306
= 17307 1
+ 17077 198
+ 17079 6
= 17310 16254
refl 17309
law 17312
subst 17311 17077 226 17087 17313
= 1 17310
addS 17077 1
law 17316
subst 17315 17309 17305 17317 17313
subst 17308 17309 17273 17314 17318
= 17302 198
+ 17296 1
+ 17092 5
= 17321 17322
+ 522 1
+ 17201 5
= 17324 17325
all 17326
spec 29 59 2002
spec 17327 1 17328
spec 17323 5 17329
refl 17300
law 17331
subst 17320 17299 17304 17330 17332
subst 17303 17305 17273 17319 17333
addS 60 5
law 17335
subst 17298 17300 17273 17334 17336
= 17293 16258
subst 17338 58 60 2002 15021
subst 17294 17295 17273 17337 17339
mulS 6 1
law 17341
subst 17292 15019 17273 17340 17342
intro 17343
gen 17344
mp 17276 17290 17345
gen 17346
mp 63 17271 17347
intro 17348
* 51 198
= 17350 198
imp 56 17351
all 17352
* 51 0
= 17354 0
ind 56
mul0 51
law 17357
mp 17355 17356 17358
* 51 6
= 17360 1
+ 55 51
+ 238 51
= 17363 1
+ 55 0
s 17365
+ 238 0
s 17367
= 17368 1
s 55
= 239 198
refl 17370
law 17372
subst 17371 55 1 2002 17373
= 17368 198
add0 55
law 17376
refl 17366
law 17378
subst 17375 17365 55 17377 17379
subst 17369 17370 198 17374 17380
addS 55 0
law 17382
subst 17364 17366 198 17381 17383
mulS 51 1
law 17385
subst 17361 17362 198 17384 17386
intro 17387
gen 17388
mp 17353 17359 17389
mp 57 17349 17390
intro 17391
= 10678 1
+ 17042 1
+ 17048 5
= 17395 1
= 17395 13
refl 17394
law 17398
subst 17397 17042 0 17052 17399
subst 17396 2 1 17017 17400
mulS 1 0
law 17402
subst 17393 17394 1 17401 17403
gen 17404
mp 54 17392 17405
intro 17406
* 0 198
= 17408 0
imp 49 17409
all 17410
* 0 0
= 17412 0
ind 49
mul0 0
law 17415
mp 17413 17414 17416
* 0 6
= 17418 1
+ 48 0
+ 2263 0
= 17421 1
add0 48
law 17423
subst 17422 48 0 2002 17424
mulS 0 1
law 17426
subst 17419 17420 0 17425 17427
intro 17428
gen 17429
mp 17411 17417 17430
mp 50 17407 17431
intro 17432
= 118 25
imp 17434 6109
= 133 8
imp 17436 2725
all 17437
spec 40 17 2002
spec 17438 5 17439
spec 17435 1 17440
= 140 1
= 16311 1
spec 14 5 13244
subst 17443 13 8 17444 2002
subst 17442 42 8 17445 16347
mp 36 17441 17446
intro 17447
gen 17448
gen 17449
gen 17450
mp 47 17433 17451
intro 17452
+ 17 198
= 17454 16010
imp 17455 37
imp 38 17456
all 17457
= 13218 13248
imp 17459 109
ind 38
subst 16997 13248 1 13252 2002
subst 2205 13218 1 17462 16270
intro 17463
mp 17460 17461 17464
= 16306 9
inj 25 8
law 17467
+ 117 6
= 17469 1
subst 17470 16010 9 16029 2002
= 1 17469
addS 17 1
law 17473
refl 17454
law 17475
subst 17472 17454 16306 17474 17476
subst 16309 17454 9 17471 17477
mp 17466 17468 17478
mp 36 2002 17479
intro 17480
intro 17481
gen 17482
mp 17458 17465 17483
gen 17484
gen 17485
mp 41 17453 17486
intro 17487
+ 117 18
= 17489 1
+ 17115 5
= 17491 1
+ 10636 1
+ 17 117
+ 17494 1
= 17495 11349
spec 10585 17 10586
spec 17496 1 17497
= 17491 13
spec 5611 5 5612
refl 19
law 17501
subst 17499 18 10636 17500 17502
subst 17492 17493 31 17498 17503
= 1 17491
+ 17115 1
= 17506 11348
spec 5666 5 5667
spec 17507 1 17508
subst 17505 19 20 17509 17502
subst 17490 19 31 17504 17510
gen 17511
gen 17512
gen 17513
mp 35 17488 17514
intro 17515
+ 17 13
+ 140 17
= 1 17518
spec 5666 1 5667
spec 10584 5 17520
refl 26
law 17522
subst 17519 26 17517 17521 17523
= 17489 118
refl 20
law 17526
subst 17525 8 13 10883 17527
subst 17490 17517 26 17524 17528
subst 17492 20 26 17529 17509
gen 17530
gen 17531
gen 17532
mp 30 17516 17533
intro 17534
+ 18 198
+ 17 16010
= 17536 17537
imp 21 17538
all 17539
+ 8 0
+ 5 13248
= 17541 17542
ind 21
+ 18 0
= 17545 1
= 18 25
= 1 13218
refl 13248
law 17549
subst 17548 13248 1 13252 17550
refl 8
law 17552
subst 17547 1 13248 17551 17553
add0 8
law 17555
subst 17546 8 17542 17554 17556
mp 17543 17544 17557
+ 17115 6
= 17559 1
s 19
s 17491
= 17562 1
s 20
s 17489
= 17565 1
+ 17 9
+ 117 16024
= 17568 118
refl 17567
law 17570
subst 17569 9 16010 16032 17571
= 1 17568
addS 17 8
law 17574
subst 17573 17567 17564 17575 17571
subst 17566 17567 17537 17572 17576
= 17562 198
refl 17561
law 17579
subst 17578 19 20 2002 17580
subst 17563 17564 17537 17577 17581
addS 18 1
law 17583
subst 17560 17561 17537 17582 17584
intro 17585
gen 17586
mp 17540 17558 17587
gen 17588
gen 17589
mp 24 17535 17590
intro 17591
= 16010 13190
imp 14 17593
all 17594
= 13248 2
ind 14
+ 0 5
= 1 17598
refl 2
law 17600
subst 17599 2 1 17017 17601
subst 16995 1 2 17602 13252
mp 17596 17597 17603
s 13
= 1 13193
spec 11 1 2002
spec 10 5 17607
subst 17606 13190 17605 17608 13264
= 16024 198
refl 9
law 17611
subst 17610 8 13 2002 17612
subst 16025 17605 13190 17609 17613
subst 16266 9 13190 17614 16029
intro 17615
gen 17616
mp 17595 17604 17617
gen 17618
mp 16 17592 17619
intro 17620
+ 6 198
s 16010
= 17622 17623
imp 10 17624
all 17625
+ 198 0
= 17627 13249
ind 10
+ 6 0
= 17630 1
subst 16210 1 13248 17551 16229
add0 198
law 17633
subst 17631 198 13249 17632 17634
mp 17628 17629 17635
+ 173 6
= 17637 1
s 7
s 13196
= 17640 1
s 9
s 16024
= 17643 198
refl 17642
law 17645
subst 17644 9 16010 16032 17646
= 17640 198
refl 17639
law 17649
subst 17648 7 9 2002 17650
subst 17641 17642 17623 17647 17651
addS 6 1
law 17653
subst 17638 17639 17623 17652 17654
intro 17655
gen 17656
mp 17626 17636 17657
gen 17658
mp 12 17621 17659
intro 17660
+ 0 198
= 17662 198
imp 3 17663
all 17664
+ 0 0
= 17666 0
ind 3
add0 0
law 17669
mp 17667 17668 17670
+ 0 6
= 17672 1
s 2
s 17598
= 17675 198
refl 17674
law 17677
subst 17676 2 1 2002 17678
addS 0 1
law 17680
subst 17673 17674 198 17679 17681
intro 17682
gen 17683
mp 17665 17671 17684
mp 4 17661 17685"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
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
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n3 = n1)))))))) :=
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
