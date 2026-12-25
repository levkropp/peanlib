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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n4
+ 10 1
= 11 4
imp 12 6
all 13
imp 14 6
v n1
= 16 3
imp 15 17
= 0 3
imp 19 17
s 4
+ 21 1
* 4 16
s 23
= 22 24
imp 25 6
all 26
imp 27 6
* 1 24
+ 29 4
= 0 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 28 35
imp 36 6
s 0
+ 38 1
v n7
= 39 40
imp 41 6
all 42
imp 43 6
s 16
+ 45 1
v n3
* 38 47
s 48
= 46 49
imp 50 6
all 51
imp 52 6
* 1 49
+ 54 16
= 10 55
imp 56 6
all 57
imp 58 6
imp 59 6
imp 53 60
imp 61 6
v n9
* 16 63
s 64
+ 65 1
s 38
* 67 47
s 68
= 66 69
imp 70 6
all 71
imp 72 6
* 1 69
+ 74 64
= 10 75
imp 76 6
all 77
imp 78 6
imp 79 6
imp 73 80
imp 81 6
imp 62 82
imp 44 83
all 84
all 85
s 47
+ 87 1
v n5
s 89
* 90 16
s 91
= 88 92
imp 93 6
all 94
imp 95 6
* 1 92
+ 97 47
= 0 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
imp 105 6
imp 86 106
imp 107 6
imp 108 6
imp 37 109
imp 110 6
imp 111 6
all 112
imp 113 6
imp 114 6
all 115
imp 116 6
* 1 16
= 118 47
imp 119 6
imp 117 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 22 10
imp 126 6
all 127
imp 128 6
imp 19 6
* 10 1
= 131 16
imp 132 6
all 133
imp 134 6
imp 135 6
imp 130 136
imp 129 137
imp 138 6
imp 125 139
imp 140 6
imp 141 6
imp 20 142
imp 143 6
imp 144 6
imp 18 145
imp 146 6
imp 147 6
all 148
imp 149 6
= 1 3
imp 150 151
all 152
imp 15 151
imp 19 151
v n6
= 39 156
imp 157 6
all 158
imp 159 6
imp 160 83
all 161
all 162
s 10
* 164 16
s 165
= 88 166
imp 167 6
all 168
imp 169 6
* 1 166
+ 171 47
= 0 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 170 177
imp 178 6
imp 179 6
imp 163 180
imp 181 6
imp 182 6
imp 37 183
imp 184 6
imp 185 6
all 186
imp 187 6
imp 188 6
all 189
imp 190 6
* 1 0
= 192 47
imp 193 6
imp 191 194
imp 195 6
imp 196 6
all 197
imp 198 6
= 131 0
imp 200 6
all 201
imp 202 6
imp 203 6
imp 130 204
imp 129 205
imp 206 6
imp 199 207
imp 208 6
imp 209 6
imp 155 210
imp 211 6
imp 212 6
imp 154 213
imp 214 6
imp 215 6
all 216
imp 217 6
= 1 16
imp 218 219
all 220
imp 221 6
imp 153 222
imp 223 6
imp 9 224
all 225
all 226"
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
= 119 51
imp 195 80
all 196
imp 197 80
= 5 0
imp 198 199
= 17 0
imp 201 199
s 51
+ 203 1
* 51 5
s 205
= 204 206
imp 207 80
all 208
imp 209 80
* 1 206
+ 211 51
= 17 212
imp 213 80
all 214
imp 215 80
imp 216 80
imp 210 217
imp 218 80
v n7
= 151 220
imp 221 80
all 222
imp 223 80
* 150 103
s 225
= 7 226
imp 227 80
all 228
imp 229 80
* 1 226
+ 231 5
= 118 232
imp 233 80
all 234
imp 235 80
imp 236 80
imp 230 237
imp 238 80
v n9
* 5 240
s 241
+ 242 1
s 150
* 244 103
s 245
= 243 246
imp 247 80
all 248
imp 249 80
* 1 246
+ 251 241
= 118 252
imp 253 80
all 254
imp 255 80
imp 256 80
imp 250 257
imp 258 80
imp 239 259
imp 224 260
all 261
all 262
s 103
+ 264 1
v n5
s 266
* 267 5
s 268
= 265 269
imp 270 80
all 271
imp 272 80
* 1 269
+ 274 103
= 17 275
imp 276 80
all 277
imp 278 80
imp 279 80
imp 273 280
imp 281 80
imp 282 80
imp 263 283
imp 284 80
imp 285 80
imp 219 286
imp 287 80
imp 288 80
all 289
imp 290 80
imp 291 80
all 292
imp 293 80
= 61 103
imp 295 80
imp 294 296
imp 297 80
imp 298 80
all 299
imp 300 80
= 204 118
imp 302 80
all 303
imp 304 80
imp 201 80
* 118 1
= 307 5
imp 308 80
all 309
imp 310 80
imp 311 80
imp 306 312
imp 305 313
imp 314 80
imp 301 315
imp 316 80
imp 317 80
imp 202 318
imp 319 80
imp 320 80
imp 200 321
imp 322 80
imp 323 200
all 324
all 325
all 326
all 327
= 25 51
imp 329 80
all 330
imp 331 80
imp 323 80
all 333
imp 334 80
imp 335 165
all 336
imp 332 337
all 338
all 339
= 7 17
imp 341 80
all 342
imp 343 80
imp 174 344
all 345
all 346
s 118
+ 348 1
= 349 267
imp 350 80
all 351
imp 352 80
* 348 5
+ 354 103
= 355 266
* 348 1
+ 357 17
= 358 266
imp 359 178
imp 356 360
imp 353 361
all 362
all 363
all 364
all 365
all 366
all 367
= 151 264
imp 369 80
all 370
imp 371 80
* 264 1
+ 373 17
= 374 118
imp 375 80
all 376
imp 377 80
imp 378 80
imp 372 379
imp 380 80
= 7 264
imp 382 80
all 383
imp 384 80
+ 373 5
= 386 118
imp 387 80
all 388
imp 389 80
imp 390 80
imp 385 391
imp 392 80
imp 393 95
imp 381 394
all 395
all 396
all 397
all 398
* 226 1
+ 400 5
= 401 118
imp 402 80
all 403
imp 404 80
imp 405 80
imp 230 406
imp 407 80
imp 239 408
all 409
all 410
all 411
all 412
* 264 118
s 414
= 151 415
imp 416 80
all 417
imp 418 80
* 1 415
+ 420 17
= 266 421
imp 422 80
all 423
imp 424 80
imp 425 80
imp 419 426
imp 427 80
= 7 415
imp 429 80
all 430
imp 431 80
+ 420 5
= 266 433
imp 434 80
all 435
imp 436 80
imp 437 80
imp 432 438
imp 439 80
imp 440 95
imp 428 441
all 442
all 443
all 444
all 445
all 446
= 151 0
imp 448 80
all 449
imp 450 80
v n6
* 5 452
s 453
+ 454 1
= 455 246
imp 456 80
all 457
imp 458 80
+ 251 453
= 118 460
imp 461 80
all 462
imp 463 80
imp 464 80
imp 459 465
imp 466 80
imp 239 467
imp 451 468
all 469
all 470
= 265 206
imp 472 80
all 473
imp 474 80
+ 211 103
= 17 476
imp 477 80
all 478
imp 479 80
imp 480 80
imp 475 481
imp 482 80
imp 483 80
imp 471 484
imp 485 80
imp 486 80
imp 219 487
imp 488 80
imp 489 80
all 490
imp 491 80
imp 492 80
all 493
imp 494 80
= 1 51
imp 495 496
all 497
all 498
+ 51 1
= 500 6
imp 501 80
all 502
imp 503 80
all 504
= 386 17
imp 506 80
all 507
imp 508 80
imp 509 80
imp 385 510
imp 511 80
imp 512 80
all 513
imp 514 80
all 515
all 516
imp 408 239
all 518
all 519
all 520
all 521
imp 239 80
all 523
imp 524 80
all 525
all 526
all 527
s 452
= 151 529
imp 530 80
all 531
imp 532 80
* 5 220
s 534
+ 535 1
= 536 246
imp 537 80
all 538
imp 539 80
+ 251 534
= 118 541
imp 542 80
all 543
imp 544 80
imp 545 80
imp 540 546
imp 547 80
imp 239 548
imp 533 549
all 550
all 551
s 348
* 553 5
s 554
= 265 555
imp 556 80
all 557
imp 558 80
* 1 555
+ 560 103
= 17 561
imp 562 80
all 563
imp 564 80
imp 565 80
imp 559 566
imp 567 80
imp 568 80
imp 552 569
imp 570 80
imp 571 80
imp 219 572
imp 573 80
imp 574 80
all 575
imp 576 80
imp 577 80
all 578
imp 579 80
v n8
* 5 581
s 582
+ 583 1
= 584 246
imp 585 80
all 586
imp 587 80
+ 251 582
= 118 589
imp 590 80
all 591
imp 592 80
imp 593 80
imp 588 594
imp 595 80
imp 239 596
imp 224 597
all 598
all 599
imp 600 283
imp 601 80
imp 602 80
imp 219 603
imp 604 80
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
* 1 103
= 5 612
imp 613 80
imp 611 614
imp 615 80
imp 616 80
all 617
imp 618 80
imp 580 619
all 620
all 621
all 622
= 349 269
imp 624 80
all 625
imp 626 80
+ 274 118
= 17 628
imp 629 80
all 630
imp 631 80
imp 632 80
imp 627 633
imp 634 80
imp 635 80
imp 600 636
imp 637 80
imp 638 80
imp 219 639
imp 640 80
imp 641 80
all 642
imp 643 80
imp 644 80
all 645
imp 646 80
imp 611 95
imp 647 648
all 649
all 650
all 651
all 652
+ 266 1
= 654 51
imp 655 80
all 656
imp 657 80
imp 658 201
= 103 0
imp 660 201
= 151 581
imp 662 80
all 663
imp 664 80
v n10
* 5 666
s 667
+ 668 1
= 669 246
imp 670 80
all 671
imp 672 80
+ 251 667
= 118 674
imp 675 80
all 676
imp 677 80
imp 678 80
imp 673 679
imp 680 80
imp 239 681
imp 665 682
all 683
all 684
* 529 5
s 686
= 265 687
imp 688 80
all 689
imp 690 80
* 1 687
+ 692 103
= 17 693
imp 694 80
all 695
imp 696 80
imp 697 80
imp 691 698
imp 699 80
imp 700 80
imp 685 701
imp 702 80
imp 703 80
imp 219 704
imp 705 80
imp 706 80
all 707
imp 708 80
imp 709 80
all 710
imp 711 80
* 1 17
= 713 118
imp 714 80
imp 712 715
imp 716 80
imp 717 80
all 718
imp 719 80
= 204 266
imp 721 80
all 722
imp 723 80
imp 660 80
* 266 1
= 726 17
imp 727 80
all 728
imp 729 80
imp 730 80
imp 725 731
imp 724 732
imp 733 80
imp 720 734
imp 735 80
imp 736 80
imp 661 737
imp 738 80
imp 739 80
imp 659 740
imp 741 80
imp 294 295
imp 742 743
all 744
all 745
all 746
all 747
all 748
* 5 266
s 750
+ 751 1
= 752 246
imp 753 80
all 754
imp 755 80
+ 251 750
= 118 757
imp 758 80
all 759
imp 760 80
imp 761 80
imp 756 762
imp 763 80
imp 239 764
imp 451 765
all 766
all 767
imp 219 80
imp 768 769
imp 770 80
imp 771 80
imp 219 772
imp 773 80
imp 774 80
all 775
imp 776 80
imp 777 80
all 778
imp 779 80
all 780
= 1 17
imp 199 782
imp 323 783
all 784
all 785
all 786
all 787
imp 198 165
imp 201 165
= 151 452
imp 791 80
all 792
imp 793 80
imp 794 260
all 795
all 796
s 354
= 265 798
imp 799 80
all 800
imp 801 80
* 1 798
+ 803 103
= 17 804
imp 805 80
all 806
imp 807 80
imp 808 80
imp 802 809
imp 810 80
imp 811 80
imp 797 812
imp 813 80
imp 814 80
imp 219 815
imp 816 80
imp 817 80
all 818
imp 819 80
imp 820 80
all 821
imp 822 80
= 713 103
imp 824 80
imp 823 825
imp 826 80
imp 827 80
all 828
imp 829 80
= 307 17
imp 831 80
all 832
imp 833 80
imp 834 80
imp 306 835
imp 305 836
imp 837 80
imp 830 838
imp 839 80
imp 840 80
imp 790 841
imp 842 80
imp 843 80
imp 789 844
imp 845 80
imp 846 80
all 847
imp 848 80
= 1 5
imp 849 850
all 851
imp 332 852
all 853
all 854
hyp
= 104 51
imp 857 80
all 858
imp 859 80
imp 658 199
imp 224 682
all 862
all 863
imp 864 283
imp 865 80
imp 866 80
imp 219 867
imp 868 80
imp 869 80
all 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 875 296
imp 876 80
imp 877 80
all 878
imp 879 80
= 726 5
imp 881 80
all 882
imp 883 80
imp 884 80
imp 306 885
imp 724 886
imp 887 80
imp 880 888
imp 889 80
imp 890 80
imp 202 891
imp 892 80
imp 893 80
imp 861 894
imp 895 80
imp 896 80
all 897
imp 898 80
imp 899 165
all 900
imp 860 901
spec 339 5 856
spec 902 1 903
mp 332 904 856
mp 337 856 905
imp 658 165
imp 794 682
all 908
all 909
imp 910 812
imp 911 80
imp 912 80
imp 219 913
imp 914 80
imp 915 80
all 916
imp 917 80
imp 918 80
all 919
imp 920 80
imp 921 825
imp 922 80
imp 923 80
all 924
imp 925 80
imp 306 731
imp 724 927
imp 928 80
imp 926 929
imp 930 80
imp 931 80
imp 790 932
imp 933 80
imp 934 80
imp 907 935
imp 936 80
imp 937 80
all 938
imp 939 80
imp 940 850
all 941
imp 860 942
spec 854 5 856
spec 943 1 944
mp 332 945 856
mp 852 906 946
intro 947
intro 948
gen 949
gen 950
intro 951
= 5 17
imp 660 199
= 61 118
imp 955 80
imp 875 956
imp 957 80
imp 958 80
all 959
imp 960 80
imp 725 885
imp 724 962
imp 963 80
imp 961 964
imp 965 80
imp 966 80
imp 954 967
imp 968 80
imp 969 80
imp 861 970
imp 971 80
= 1 103
imp 199 973
imp 972 974
+ 452 1
= 976 51
imp 977 80
all 978
imp 979 80
imp 980 199
= 118 0
imp 982 199
v n11
* 5 984
s 985
+ 986 1
= 987 246
imp 988 80
all 989
imp 990 80
+ 251 985
= 118 992
imp 993 80
all 994
imp 995 80
imp 996 80
imp 991 997
imp 998 80
imp 239 999
imp 224 1000
all 1001
all 1002
imp 1003 283
imp 1004 80
imp 1005 80
imp 219 1006
imp 1007 80
imp 1008 80
all 1009
imp 1010 80
imp 1011 80
all 1012
imp 1013 80
= 61 266
imp 1015 80
imp 1014 1016
imp 1017 80
imp 1018 80
all 1019
imp 1020 80
= 204 452
imp 1022 80
all 1023
imp 1024 80
imp 982 80
* 452 1
= 1027 5
imp 1028 80
all 1029
imp 1030 80
imp 1031 80
imp 1026 1032
imp 1025 1033
imp 1034 80
imp 1021 1035
imp 1036 80
imp 1037 80
imp 983 1038
imp 1039 80
imp 1040 80
imp 981 1041
imp 1042 80
= 1 118
imp 199 1044
imp 1043 1045
all 1046
+ 220 1
= 1048 51
imp 1049 80
all 1050
imp 1051 80
imp 1052 199
v n12
* 5 1054
s 1055
+ 1056 1
= 1057 246
imp 1058 80
all 1059
imp 1060 80
+ 251 1055
= 118 1062
imp 1063 80
all 1064
imp 1065 80
imp 1066 80
imp 1061 1067
imp 1068 80
imp 239 1069
imp 224 1070
all 1071
all 1072
imp 1073 283
imp 1074 80
imp 1075 80
imp 219 1076
imp 1077 80
imp 1078 80
all 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
imp 1084 296
imp 1085 80
imp 1086 80
all 1087
imp 1088 80
= 204 220
imp 1090 80
all 1091
imp 1092 80
* 220 1
= 1094 5
imp 1095 80
all 1096
imp 1097 80
imp 1098 80
imp 306 1099
imp 1093 1100
imp 1101 80
imp 1089 1102
imp 1103 80
imp 1104 80
imp 202 1105
imp 1106 80
imp 1107 80
imp 1053 1108
imp 1109 80
imp 1110 783
all 1111
all 1112
spec 787 103 856
spec 1113 17 1114
spec 1047 1 1115
spec 975 5 1116
mp 846 1117 856
imp 972 861
imp 1043 981
all 1120
imp 1110 1053
all 1122
all 1123
spec 327 103 856
spec 1124 17 1125
spec 1121 1 1126
spec 1119 5 1127
mp 846 1128 856
mp 198 1129 856
mp 165 1118 1130
mp 953 856 1131
intro 1132
gen 1133
mp 848 856 1134
intro 1135
dne 1136
intro 1137
gen 1138
intro 1139
gen 1140
gen 1141
mp 855 952 1142
intro 1143
imp 794 597
all 1145
all 1146
= 204 798
imp 1148 80
all 1149
imp 1150 80
+ 803 51
= 17 1152
imp 1153 80
all 1154
imp 1155 80
imp 1156 80
imp 1151 1157
imp 1158 80
imp 1159 80
imp 1147 1160
imp 1161 80
imp 1162 80
imp 219 1163
imp 1164 80
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
all 1169
imp 1170 80
imp 980 660
imp 982 660
= 151 240
imp 1174 80
all 1175
imp 1176 80
imp 1177 1000
all 1178
all 1179
s 220
* 1181 5
s 1182
= 265 1183
imp 1184 80
all 1185
imp 1186 80
* 1 1183
+ 1188 103
= 17 1189
imp 1190 80
all 1191
imp 1192 80
imp 1193 80
imp 1187 1194
imp 1195 80
imp 1196 80
imp 1180 1197
imp 1198 80
imp 1199 80
imp 219 1200
imp 1201 80
imp 1202 80
all 1203
imp 1204 80
imp 1205 80
all 1206
imp 1207 80
= 713 266
imp 1209 80
imp 1208 1210
imp 1211 80
imp 1212 80
all 1213
imp 1214 80
= 1027 17
imp 1216 80
all 1217
imp 1218 80
imp 1219 80
imp 1026 1220
imp 1025 1221
imp 1222 80
imp 1215 1223
imp 1224 80
imp 1225 80
imp 1173 1226
imp 1227 80
imp 1228 80
imp 1172 1229
imp 1230 80
imp 712 955
imp 1231 1232
all 1233
imp 1052 201
= 266 0
imp 1236 201
imp 665 1070
all 1238
all 1239
imp 1240 701
imp 1241 80
imp 1242 80
imp 219 1243
imp 1244 80
imp 1245 80
all 1246
imp 1247 80
imp 1248 80
all 1249
imp 1250 80
= 713 452
imp 1252 80
imp 1251 1253
imp 1254 80
imp 1255 80
all 1256
imp 1257 80
imp 1236 80
= 1094 17
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1259 1264
imp 1093 1265
imp 1266 80
imp 1258 1267
imp 1268 80
imp 1269 80
imp 1237 1270
imp 1271 80
imp 1272 80
imp 1235 1273
imp 1274 80
imp 1014 1015
imp 1275 1276
all 1277
all 1278
+ 581 1
= 1280 51
imp 1281 80
all 1282
imp 1283 80
imp 1284 201
v n13
* 5 1286
s 1287
+ 1288 1
= 1289 246
imp 1290 80
all 1291
imp 1292 80
+ 251 1287
= 118 1294
imp 1295 80
all 1296
imp 1297 80
imp 1298 80
imp 1293 1299
imp 1300 80
imp 239 1301
imp 665 1302
all 1303
all 1304
imp 1305 701
imp 1306 80
imp 1307 80
imp 219 1308
imp 1309 80
imp 1310 80
all 1311
imp 1312 80
imp 1313 80
all 1314
imp 1315 80
imp 1316 715
imp 1317 80
imp 1318 80
all 1319
imp 1320 80
= 204 581
imp 1322 80
all 1323
imp 1324 80
* 581 1
= 1326 17
imp 1327 80
all 1328
imp 1329 80
imp 1330 80
imp 725 1331
imp 1325 1332
imp 1333 80
imp 1321 1334
imp 1335 80
imp 1336 80
imp 661 1337
imp 1338 80
imp 1339 80
imp 1285 1340
imp 1341 80
imp 1084 295
imp 1342 1343
all 1344
all 1345
all 1346
spec 748 103 856
spec 1347 17 1348
spec 1279 5 1349
spec 1234 1 1350
spec 744 51 1351
mp 323 1352 856
= 151 266
imp 1354 80
all 1355
imp 1356 80
imp 1357 260
all 1358
all 1359
* 264 5
s 1361
= 204 1362
imp 1363 80
all 1364
imp 1365 80
* 1 1362
+ 1367 51
= 17 1368
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
imp 1366 1373
imp 1374 80
imp 1375 80
imp 1360 1376
imp 1377 80
imp 1378 80
imp 219 1379
imp 1380 80
imp 1381 80
all 1382
imp 1383 80
imp 1384 80
all 1385
imp 1386 80
refl 5
law 1388
subst 782 5 0 856 1389
spec 780 103 856
subst 1387 0 5 1390 1391
mp 1171 1353 1392
= 1 205
spec 53 1 856
refl 52
law 1396
subst 1394 52 1 1395 1397
subst 95 52 17 1393 1398
intro 1399
intro 1400
gen 1401
gen 1402
gen 1403
gen 1404
mp 788 1144 1405
intro 1406
= 51 212
imp 1408 80
all 1409
imp 1410 80
imp 1411 80
imp 210 1412
imp 1413 80
= 51 232
imp 1415 80
all 1416
imp 1417 80
imp 1418 80
imp 230 1419
imp 1420 80
* 5 118
s 1422
+ 1423 1
= 1424 246
imp 1425 80
all 1426
imp 1427 80
+ 251 1422
= 51 1429
imp 1430 80
all 1431
imp 1432 80
imp 1433 80
imp 1428 1434
imp 1435 80
imp 1421 1436
imp 451 1437
all 1438
all 1439
imp 1414 80
imp 1440 1441
imp 1442 80
imp 1443 80
imp 1414 1444
imp 1445 80
imp 1446 80
all 1447
imp 1448 80
spec 778 51 856
* 51 51
s 1451
= 204 1452
imp 1453 80
all 1454
imp 1455 80
* 1 1452
+ 1457 51
= 51 1458
imp 1459 80
all 1460
imp 1461 80
imp 1462 80
imp 1456 1463
imp 1464 80
* 150 51
s 1466
= 7 1467
imp 1468 80
all 1469
imp 1470 80
* 1 1467
+ 1472 5
= 51 1473
imp 1474 80
all 1475
imp 1476 80
imp 1477 80
imp 1471 1478
imp 1479 80
* 5 103
s 1481
+ 1482 1
* 244 51
s 1484
= 1483 1485
imp 1486 80
all 1487
imp 1488 80
* 1 1485
+ 1490 1481
= 51 1491
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
imp 1489 1496
imp 1497 80
imp 1480 1498
imp 451 1499
all 1500
all 1501
imp 1465 80
imp 1502 1503
imp 1504 80
imp 1505 80
imp 1465 1506
imp 1507 80
spec 1447 51 856
+ 203 0
= 1510 1452
spec 1454 0 856
= 1510 1
+ 51 51
= 1 1452
= 1452 1
= 1 1514
= 1514 1
+ 51 0
s 1519
= 1520 167
add0 51
law 1522
refl 1520
law 1524
subst 1521 1519 51 1523 1525
addS 51 0
law 1527
subst 1518 1520 203 1526 1528
refl 1514
law 1530
subst 1517 1514 203 1529 1531
= 1452 167
spec 53 51 856
refl 1452
law 1535
subst 1533 1451 51 1534 1536
subst 1516 203 1514 1532 1537
subst 1515 1452 1514 1538 1536
+ 1514 0
add0 1514
law 1541
+ 1 0
= 1510 1543
refl 1510
law 1545
subst 1544 203 1514 1532 1546
subst 1513 1540 1514 1542 1547
subst 1513 1514 1452 1539 1548
mp 1511 1512 1549
intro 1550
mp 1456 856 1551
* 0 1452
+ 1553 51
= 51 1554
spec 1460 0 856
= 1 1554
= 1554 1
+ 0 51
spec 3 51 856
+ 1 51
= 1554 1561
= 1553 1
* 0 1514
spec 49 1514 856
= 1553 48
refl 1553
law 1567
subst 1566 1452 1514 1538 1568
subst 1563 1564 0 1565 1569
refl 1554
law 1571
subst 1562 1553 0 1570 1572
subst 1558 1559 51 1560 1573
subst 1557 1554 51 1574 1572
mp 1555 1556 1575
intro 1576
mp 1462 1552 1577
intro 1578
mp 1465 856 1579
= 151 17
imp 1581 80
all 1582
imp 1583 80
spec 163 5 856
= 2 17
imp 1586 80
all 1587
imp 1588 80
= 265 0
imp 1590 80
all 1591
imp 1592 80
= 265 5
imp 1594 80
all 1595
imp 1596 80
imp 88 1597
imp 1593 1598
= 349 17
imp 1600 80
all 1601
imp 1602 80
= 349 5
imp 1604 80
all 1605
imp 1606 80
imp 99 1607
imp 1603 1608
all 1609
spec 116 6 856
spec 1610 0 1611
spec 1599 5 1612
mp 451 1613 856
spec 88 5 856
mp 1589 1614 1615
mp 1584 1585 1616
intro 1617
dne 1618
intro 1619
intro 1620
gen 1621
gen 1622
mp 1502 856 1623
mp 1465 1624 1579
intro 1625
mp 1505 1580 1626
intro 1627
mp 1508 1509 1628
intro 1629
mp 1449 1450 1630
intro 1631
gen 1632
mp 781 1407 1633
intro 1634
* 5 17
= 1636 118
= 612 266
= 349 687
imp 1639 80
all 1640
imp 1641 80
+ 692 118
= 17 1643
imp 1644 80
all 1645
imp 1646 80
imp 1647 80
imp 1642 1648
imp 1649 80
imp 1650 80
imp 685 1651
imp 1652 80
imp 1653 80
imp 219 1654
imp 1655 80
imp 1656 80
all 1657
imp 1658 80
imp 1659 80
all 1660
imp 1661 80
= 349 1183
imp 1663 80
all 1664
imp 1665 80
+ 1188 118
= 17 1667
imp 1668 80
all 1669
imp 1670 80
imp 1671 80
imp 1666 1672
imp 1673 80
imp 1674 80
imp 1180 1675
imp 1676 80
imp 1677 80
imp 219 1678
imp 1679 80
imp 1680 80
all 1681
imp 1682 80
imp 1683 80
all 1684
imp 1685 80
imp 1208 95
imp 1686 1687
= 151 666
imp 1689 80
all 1690
imp 1691 80
imp 1692 1070
all 1693
all 1694
s 581
* 1696 5
s 1697
= 349 1698
imp 1699 80
all 1700
imp 1701 80
* 1 1698
+ 1703 118
= 17 1704
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
imp 1702 1709
imp 1710 80
imp 1711 80
imp 1695 1712
imp 1713 80
imp 1714 80
imp 219 1715
imp 1716 80
imp 1717 80
all 1718
imp 1719 80
imp 1720 80
all 1721
imp 1722 80
= 265 1698
imp 1724 80
all 1725
imp 1726 80
+ 1703 103
= 17 1728
imp 1729 80
all 1730
imp 1731 80
imp 1732 80
imp 1727 1733
imp 1734 80
imp 1735 80
imp 1695 1736
imp 1737 80
imp 1738 80
imp 219 1739
imp 1740 80
imp 1741 80
all 1742
imp 1743 80
imp 1744 80
all 1745
imp 1746 80
imp 1747 95
imp 1723 1748
all 1749
imp 224 1302
all 1751
all 1752
imp 1753 636
imp 1754 80
imp 1755 80
imp 219 1756
imp 1757 80
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
all 1762
imp 1763 80
imp 1753 283
imp 1765 80
imp 1766 80
imp 219 1767
imp 1768 80
imp 1769 80
all 1770
imp 1771 80
imp 1772 80
all 1773
imp 1774 80
imp 1775 95
imp 1764 1776
all 1777
all 1778
spec 652 266 856
spec 1779 103 1780
spec 1750 1 1781
spec 1688 5 1782
mp 712 1783 856
mp 1662 1784 856
subst 1638 1 5 1785 856
intro 1786
mp 714 856 856
intro 1788
intro 1789
mp 716 856 1790
intro 1791
dne 1792
mp 714 1787 1793
intro 1794
mp 712 856 856
intro 1796
intro 1797
mp 716 856 1798
intro 1799
dne 1800
mp 712 1795 1801
intro 1802
mp 717 1803 856
mp 1637 856 1804
intro 1805
gen 1806
mp 719 856 1807
intro 1808
dne 1809
intro 1810
mp 733 856 856
intro 1812
intro 1813
mp 735 856 1814
intro 1815
dne 1816
mp 733 1811 1817
intro 1818
mp 720 856 856
intro 1820
intro 1821
mp 735 856 1822
intro 1823
dne 1824
mp 720 1819 1825
intro 1826
mp 736 856 856
intro 1828
intro 1829
mp 738 856 1830
intro 1831
dne 1832
mp 736 1827 1833
intro 1834
mp 661 856 856
intro 1836
intro 1837
mp 738 856 1838
intro 1839
dne 1840
mp 661 1835 1841
intro 1842
mp 739 856 856
intro 1844
intro 1845
mp 741 856 1846
intro 1847
dne 1848
mp 739 1843 1849
intro 1850
mp 659 856 856
intro 1852
intro 1853
mp 741 856 1854
intro 1855
dne 1856
mp 659 1851 1857
intro 1858
mp 742 1859 856
intro 1860
intro 1861
gen 1862
gen 1863
gen 1864
gen 1865
gen 1866
mp 749 1635 1867
intro 1868
= 151 1181
imp 1870 80
all 1871
imp 1872 80
imp 1873 597
all 1874
all 1875
s 267
* 1877 5
s 1878
= 349 1879
imp 1880 80
all 1881
imp 1882 80
* 1 1879
+ 1884 118
= 17 1885
imp 1886 80
all 1887
imp 1888 80
imp 1889 80
imp 1883 1890
imp 1891 80
imp 1892 80
imp 1876 1893
imp 1894 80
imp 1895 80
imp 219 1896
imp 1897 80
imp 1898 80
all 1899
imp 1900 80
imp 1901 80
all 1902
imp 1903 80
= 265 1879
imp 1905 80
all 1906
imp 1907 80
+ 1884 103
= 17 1909
imp 1910 80
all 1911
imp 1912 80
imp 1913 80
imp 1908 1914
imp 1915 80
imp 1916 80
imp 1876 1917
imp 1918 80
imp 1919 80
imp 219 1920
imp 1921 80
imp 1922 80
all 1923
imp 1924 80
imp 1925 80
all 1926
imp 1927 80
imp 1928 95
imp 1904 1929
all 1930
all 1931
imp 651 1932
all 1933
imp 451 549
all 1935
all 1936
= 349 206
imp 1938 80
all 1939
imp 1940 80
+ 211 118
= 17 1942
imp 1943 80
all 1944
imp 1945 80
imp 1946 80
imp 1941 1947
imp 1948 80
imp 1949 80
imp 1937 1950
imp 1951 80
imp 1952 80
imp 219 1953
imp 1954 80
imp 1955 80
all 1956
imp 1957 80
imp 1958 80
all 1959
imp 1960 80
imp 1937 484
imp 1962 80
imp 1963 80
imp 219 1964
imp 1965 80
imp 1966 80
all 1967
imp 1968 80
imp 1969 80
all 1970
imp 1971 80
imp 1972 95
imp 1961 1973
all 1974
all 1975
ind 651
= 17 1
imp 451 597
all 1979
all 1980
imp 1981 484
imp 1982 80
imp 1983 80
imp 219 1984
imp 1985 80
imp 1986 80
all 1987
imp 1988 80
imp 1989 80
all 1990
imp 1991 80
imp 1992 496
spec 498 17 856
spec 1993 1 1994
mp 1972 1995 856
refl 1
law 1997
subst 850 1 51 1996 1998
spec 1993 5 1994
mp 1961 2000 856
subst 1978 51 1 1999 2001
intro 2002
intro 2003
gen 2004
gen 2005
mp 1976 1977 2006
imp 665 260
all 2008
all 2009
imp 2010 701
imp 2011 80
imp 2012 80
imp 219 2013
imp 2014 80
imp 2015 80
all 2016
imp 2017 80
imp 2018 80
all 2019
imp 2020 80
* 1 118
= 17 2022
imp 2023 80
imp 2021 2024
imp 2025 80
imp 2026 80
all 2027
= 151 1696
imp 2029 80
all 2030
imp 2031 80
imp 2032 260
all 2033
all 2034
s 529
* 2036 5
s 2037
= 265 2038
imp 2039 80
all 2040
imp 2041 80
* 1 2038
+ 2043 103
= 17 2044
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
imp 2042 2049
imp 2050 80
imp 2051 80
imp 2035 2052
imp 2053 80
imp 2054 80
imp 219 2055
imp 2056 80
imp 2057 80
all 2058
imp 2059 80
imp 2060 80
all 2061
imp 2062 80
imp 1177 682
all 2064
all 2065
imp 2066 1197
imp 2067 80
imp 2068 80
imp 219 2069
imp 2070 80
imp 2071 80
all 2072
imp 2073 80
imp 2074 80
all 2075
imp 2076 80
* 1 266
= 5 2078
imp 2079 80
imp 2077 2080
imp 2081 80
imp 2082 80
all 2083
imp 2084 80
imp 2063 2085
imp 533 682
all 2087
all 2088
imp 2089 569
imp 2090 80
imp 2091 80
imp 219 2092
imp 2093 80
imp 2094 80
all 2095
imp 2096 80
imp 2097 80
all 2098
imp 2099 80
* 1 452
= 5 2101
imp 2102 80
imp 1014 2103
imp 2104 80
imp 2105 80
all 2106
imp 2107 80
imp 2100 2108
all 2109
spec 622 103 856
spec 2110 17 2111
spec 2086 5 2112
mp 1904 2113 856
= 17 2078
imp 2115 80
imp 2077 2116
imp 2117 80
imp 2118 80
all 2119
= 349 2038
imp 2121 80
all 2122
imp 2123 80
+ 2043 118
= 17 2125
imp 2126 80
all 2127
imp 2128 80
imp 2129 80
imp 2124 2130
imp 2131 80
imp 2132 80
imp 2035 2133
imp 2134 80
imp 2135 80
imp 219 2136
imp 2137 80
imp 2138 80
all 2139
imp 2140 80
imp 2141 80
all 2142
imp 2143 80
s 240
= 151 2145
imp 2146 80
all 2147
imp 2148 80
imp 2149 682
all 2150
all 2151
s 1181
* 2153 5
s 2154
= 265 2155
imp 2156 80
all 2157
imp 2158 80
* 1 2155
+ 2160 103
= 17 2161
imp 2162 80
all 2163
imp 2164 80
imp 2165 80
imp 2159 2166
imp 2167 80
imp 2168 80
imp 2152 2169
imp 2170 80
imp 2171 80
imp 219 2172
imp 2173 80
imp 2174 80
all 2175
imp 2176 80
imp 2177 80
all 2178
imp 2179 80
imp 1692 1000
all 2181
all 2182
imp 2183 1736
imp 2184 80
imp 2185 80
imp 219 2186
imp 2187 80
imp 2188 80
all 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2194 2103
imp 2195 80
imp 2196 80
all 2197
imp 2198 80
imp 2180 2199
imp 533 1000
all 2201
all 2202
imp 2203 569
imp 2204 80
imp 2205 80
imp 219 2206
imp 2207 80
imp 2208 80
all 2209
imp 2210 80
imp 2211 80
all 2212
imp 2213 80
* 1 220
= 5 2215
imp 2216 80
imp 1084 2217
imp 2218 80
imp 2219 80
all 2220
imp 2221 80
imp 2214 2222
all 2223
spec 622 118 856
spec 2224 103 2225
spec 2200 5 2226
mp 2144 2227 856
= 103 17
= 118 1
* 17 452
= 2231 1
mp 2115 856 856
intro 2233
intro 2234
mp 2117 856 2235
intro 2236
dne 2237
refl 17
law 2239
subst 973 17 2078 2238 2240
= 2231 2101
imp 2066 1675
imp 2243 80
imp 2244 80
imp 219 2245
imp 2246 80
imp 2247 80
all 2248
imp 2249 80
imp 2250 80
all 2251
imp 2252 80
+ 267 1
= 2254 1698
imp 2255 80
all 2256
imp 2257 80
+ 1703 266
= 17 2259
imp 2260 80
all 2261
imp 2262 80
imp 2263 80
imp 2258 2264
imp 2265 80
imp 2266 80
imp 2183 2267
imp 2268 80
imp 2269 80
imp 219 2270
imp 2271 80
imp 2272 80
all 2273
imp 2274 80
imp 2275 80
all 2276
imp 2277 80
imp 2194 1978
imp 2278 2279
= 151 984
imp 2281 80
all 2282
imp 2283 80
imp 2284 1070
all 2285
all 2286
* 2145 5
s 2288
= 349 2289
imp 2290 80
all 2291
imp 2292 80
* 1 2289
+ 2294 118
= 17 2295
imp 2296 80
all 2297
imp 2298 80
imp 2299 80
imp 2293 2300
imp 2301 80
imp 2302 80
imp 2287 2303
imp 2304 80
imp 2305 80
imp 219 2306
imp 2307 80
imp 2308 80
all 2309
imp 2310 80
imp 2311 80
all 2312
imp 2313 80
= 265 2289
imp 2315 80
all 2316
imp 2317 80
+ 2294 103
= 17 2319
imp 2320 80
all 2321
imp 2322 80
imp 2323 80
imp 2318 2324
imp 2325 80
imp 2326 80
imp 2287 2327
imp 2328 80
imp 2329 80
imp 219 2330
imp 2331 80
imp 2332 80
all 2333
imp 2334 80
imp 2335 80
all 2336
imp 2337 80
imp 2338 95
imp 2314 2339
all 2340
spec 2341 5 856
spec 2280 1 2342
= 103 750
imp 2344 80
imp 2253 2345
mp 2253 856 856
intro 2347
intro 2348
mp 2346 856 2349
intro 2350
dne 2351
mp 2253 2343 2352
mp 2077 856 856
intro 2354
intro 2355
mp 2117 856 2356
intro 2357
dne 2358
mp 2077 2353 2359
refl 750
law 2361
subst 2242 5 1 2360 2362
subst 2232 2078 17 2241 2363
mp 2344 856 856
intro 2365
intro 2366
mp 2346 856 2367
intro 2368
dne 2369
subst 2230 750 17 2364 2370
mp 2229 856 2371
intro 2372
gen 2373
mp 2120 2228 2374
intro 2375
dne 2376
mp 37 856 2377
intro 2378
gen 2379
mp 2028 2114 2380
intro 2381
dne 2382
intro 2383
intro 2384
gen 2385
gen 2386
intro 2387
gen 2388
mp 1934 2007 2389
gen 2390
mp 653 1869 2391
intro 2392
imp 2028 80
= 103 2078
imp 2395 80
imp 2077 2396
imp 2397 80
imp 2398 80
all 2399
imp 2400 80
* 267 17
s 2402
= 7 2403
imp 2404 80
all 2405
imp 2406 80
* 1 2403
+ 2408 5
= 103 2409
imp 2410 80
all 2411
imp 2412 80
imp 2413 80
imp 2407 2414
imp 2415 80
imp 2416 80
all 2417
= 266 232
imp 2419 80
all 2420
imp 2421 80
imp 2422 80
imp 230 2423
imp 2424 80
imp 2425 80
all 2426
imp 2427 80
all 2428
spec 527 5 856
spec 2429 1 2430
spec 525 103 2431
= 118 2101
imp 2433 80
imp 2194 2434
imp 2435 80
imp 2436 80
all 2437
imp 2438 80
spec 2437 1 856
= 118 212
imp 2441 80
all 2442
imp 2443 80
imp 2444 80
imp 210 2445
imp 2446 80
= 452 232
imp 2448 80
all 2449
imp 2450 80
imp 2451 80
imp 230 2452
imp 2453 80
= 452 252
imp 2455 80
all 2456
imp 2457 80
imp 2458 80
imp 250 2459
imp 2460 80
imp 2454 2461
imp 665 2462
all 2463
all 2464
= 151 687
imp 2466 80
all 2467
imp 2468 80
+ 692 17
= 118 2470
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
imp 2469 2475
imp 2476 80
imp 2477 80
imp 2465 2478
imp 2479 80
imp 2480 80
imp 2447 2481
imp 2482 80
imp 2483 80
all 2484
imp 2485 80
spec 2075 17 856
* 51 17
s 2488
= 204 2489
imp 2490 80
all 2491
imp 2492 80
* 1 2489
+ 2494 51
= 103 2495
imp 2496 80
all 2497
imp 2498 80
imp 2499 80
imp 2493 2500
imp 2501 80
* 150 118
s 2503
= 7 2504
imp 2505 80
all 2506
imp 2507 80
* 1 2504
+ 2509 5
= 266 2510
imp 2511 80
all 2512
imp 2513 80
imp 2514 80
imp 2508 2515
imp 2516 80
* 244 118
s 2518
= 584 2519
imp 2520 80
all 2521
imp 2522 80
* 1 2519
+ 2524 582
= 266 2525
imp 2526 80
all 2527
imp 2528 80
imp 2529 80
imp 2523 2530
imp 2531 80
imp 2517 2532
imp 224 2533
all 2534
all 2535
imp 2536 2417
imp 2537 80
imp 2538 80
imp 2502 2539
imp 2540 80
spec 2484 5 856
mp 2502 856 856
= 265 1696
imp 2544 80
all 2545
imp 2546 80
* 264 266
s 2548
= 7 2549
imp 2550 80
all 2551
imp 2552 80
* 1 2549
+ 2554 5
= 452 2555
imp 2556 80
all 2557
imp 2558 80
imp 2559 80
imp 2553 2560
imp 2561 80
s 264
* 2563 266
s 2564
= 243 2565
imp 2566 80
all 2567
imp 2568 80
* 1 2565
+ 2570 241
= 452 2571
imp 2572 80
all 2573
imp 2574 80
imp 2575 80
imp 2569 2576
imp 2577 80
imp 2562 2578
imp 2547 2579
* 150 452
s 2581
= 7 2582
imp 2583 80
all 2584
imp 2585 80
* 1 2582
+ 2587 5
= 220 2588
imp 2589 80
all 2590
imp 2591 80
imp 2592 80
imp 2586 2593
imp 2594 80
* 244 452
s 2596
= 669 2597
imp 2598 80
all 2599
imp 2600 80
* 1 2597
+ 2602 667
= 220 2603
imp 2604 80
all 2605
imp 2606 80
imp 2607 80
imp 2601 2608
imp 2609 80
imp 2595 2610
imp 2149 2611
all 2612
spec 2613 5 856
spec 2580 1 2614
= 1048 1181
imp 2616 80
all 2617
imp 2618 80
= 265 581
imp 2620 80
all 2621
imp 2622 80
= 1280 5
imp 2624 80
all 2625
imp 2626 80
imp 2627 1597
imp 2623 2628
spec 1610 452 1611
spec 2629 529 2630
mp 224 2631 856
spec 93 452 856
mp 2619 2632 2633
mp 1873 2615 2634
mp 2517 2635 856
intro 2636
intro 2637
gen 2638
gen 2639
mp 2536 856 2640
mp 2416 2641 856
intro 2642
mp 2538 2543 2643
intro 2644
mp 2541 2542 2645
intro 2646
mp 2486 2487 2647
intro 2648
mp 2077 856 2649
* 1877 17
s 2651
= 455 2652
imp 2653 80
all 2654
imp 2655 80
* 1 2652
+ 2657 453
= 103 2658
imp 2659 80
all 2660
imp 2661 80
imp 2662 80
imp 2656 2663
imp 2664 80
= 349 2652
imp 2666 80
all 2667
imp 2668 80
+ 2657 118
= 103 2670
imp 2671 80
all 2672
imp 2673 80
imp 2674 80
imp 2669 2675
imp 2676 80
* 2036 103
s 2678
= 2254 2679
imp 2680 80
all 2681
imp 2682 80
* 1 2679
+ 2684 266
= 118 2685
imp 2686 80
all 2687
imp 2688 80
imp 2689 80
imp 2683 2690
imp 2691 80
= 7 2679
imp 2693 80
all 2694
imp 2695 80
+ 2684 5
= 118 2697
imp 2698 80
all 2699
imp 2700 80
imp 2701 80
imp 2696 2702
imp 2703 80
imp 2704 2230
imp 2692 2705
* 2153 118
s 2707
= 151 2708
imp 2709 80
all 2710
imp 2711 80
* 1 2708
+ 2713 17
= 266 2714
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
imp 2712 2719
imp 2720 80
= 7 2708
imp 2722 80
all 2723
imp 2724 80
+ 2713 5
= 266 2726
imp 2727 80
all 2728
imp 2729 80
imp 2730 80
imp 2725 2731
imp 2732 80
imp 2733 95
imp 2721 2734
all 2735
= 151 2549
imp 2737 80
all 2738
imp 2739 80
+ 2554 17
= 452 2741
imp 2742 80
all 2743
imp 2744 80
imp 2745 80
imp 2740 2746
imp 2747 80
imp 2562 95
imp 2748 2749
all 2750
all 2751
= 220 421
imp 2753 80
all 2754
imp 2755 80
imp 2756 80
imp 419 2757
imp 2758 80
= 220 433
imp 2760 80
all 2761
imp 2762 80
imp 2763 80
imp 432 2764
imp 2765 80
imp 2766 95
imp 2759 2767
all 2768
all 2769
all 2770
spec 446 17 856
spec 2771 5 2772
spec 2752 348 2773
spec 2736 103 2774
spec 2706 2078 2775
mp 2677 2776 856
= 2254 267
imp 2778 80
all 2779
imp 2780 80
+ 529 1
= 2782 529
imp 2783 80
all 2784
imp 2785 80
* 529 103
s 2787
= 7 2788
imp 2789 80
all 2790
imp 2791 80
* 1 2788
+ 2793 5
= 118 2794
imp 2795 80
all 2796
imp 2797 80
imp 2798 80
imp 2792 2799
imp 2800 80
= 536 2679
imp 2802 80
all 2803
imp 2804 80
+ 2684 534
= 118 2806
imp 2807 80
all 2808
imp 2809 80
imp 2810 80
imp 2805 2811
imp 2812 80
imp 2801 2813
imp 2786 2814
imp 1873 2533
all 2816
spec 2817 118 856
spec 2815 1 2818
spec 83 348 856
mp 2781 2819 2820
mp 2416 2821 856
mp 2665 2777 2822
mp 2395 2650 2823
intro 2824
mp 2398 2440 2825
intro 2826
mp 2439 856 2827
intro 2828
gen 2829
mp 2418 2432 2830
intro 2831
dne 2832
intro 2833
mp 568 856 856
intro 2835
intro 2836
mp 570 856 2837
intro 2838
dne 2839
mp 568 2834 2840
intro 2841
mp 552 856 856
intro 2843
intro 2844
mp 570 856 2845
intro 2846
dne 2847
mp 552 2842 2848
intro 2849
mp 571 856 856
intro 2851
intro 2852
mp 573 856 2853
intro 2854
dne 2855
mp 571 2850 2856
intro 2857
mp 219 856 856
intro 2859
intro 2860
mp 573 856 2861
intro 2862
dne 2863
mp 219 2858 2864
intro 2865
mp 574 2866 856
mp 2401 856 2867
intro 2868
gen 2869
mp 576 856 2870
intro 2871
dne 2872
mp 2394 856 2873
intro 2874
gen 2875
mp 579 856 2876
intro 2877
dne 2878
intro 2879
gen 2880
gen 2881
gen 2882
mp 623 2393 2883
intro 2884
imp 408 80
all 2886
* 415 1
+ 2888 5
= 2889 17
imp 2890 80
all 2891
imp 2892 80
imp 2893 80
imp 432 2894
imp 2895 80
imp 2896 80
all 2897
imp 2898 80
* 167 5
spec 516 2900 856
spec 2899 17 2901
imp 440 80
all 2903
imp 2904 80
spec 2903 1 856
= 2889 266
imp 2907 80
all 2908
imp 2909 80
imp 2910 80
imp 432 2911
imp 2912 80
imp 2913 440
* 150 266
s 2915
= 7 2916
imp 2917 80
all 2918
imp 2919 80
* 2916 1
+ 2921 5
= 2922 452
imp 2923 80
all 2924
imp 2925 80
imp 2926 80
imp 2920 2927
imp 2928 80
* 1 2916
+ 2930 5
= 452 2931
imp 2932 80
all 2933
imp 2934 80
imp 2935 80
imp 2920 2936
imp 2937 80
imp 2929 2938
all 2939
= 401 220
imp 2941 80
all 2942
imp 2943 80
imp 2944 80
imp 230 2945
imp 2946 80
= 220 232
imp 2948 80
all 2949
imp 2950 80
imp 2951 80
imp 230 2952
imp 2953 80
imp 2947 2954
all 2955
all 2956
spec 521 103 856
spec 2957 17 2958
spec 2940 5 2959
spec 2914 1 2960
mp 408 2961 856
mp 239 2906 2962
intro 2963
mp 2905 856 2964
intro 2965
gen 2966
mp 2887 2902 2967
intro 2968
dne 2969
gen 2970
gen 2971
gen 2972
mp 528 2885 2973
intro 2974
mp 230 856 856
intro 2976
intro 2977
mp 407 856 2978
intro 2979
dne 2980
mp 230 856 2981
mp 405 856 856
intro 2983
intro 2984
mp 407 856 2985
intro 2986
dne 2987
spec 423 1 856
= 266 1
* 415 5
+ 2991 17
= 2992 42
= 2888 420
spec 63 226 856
spec 2994 1 2995
refl 401
law 2997
subst 2993 400 231 2996 2998
= 1 2992
subst 3000 401 118 856 2998
subst 2990 401 232 2999 3001
mp 233 2989 3002
intro 3003
mp 425 856 3004
intro 3005
gen 3006
mp 404 2988 3007
intro 3008
dne 3009
mp 236 2982 3010
intro 3011
intro 3012
gen 3013
gen 3014
gen 3015
gen 3016
mp 522 2975 3017
intro 3018
= 386 150
imp 3020 80
all 3021
imp 3022 80
imp 3023 80
imp 385 3024
imp 3025 80
imp 3026 80
all 3027
imp 3028 80
imp 515 3029
all 3030
= 7 150
imp 3032 80
all 3033
imp 3034 80
* 150 1
+ 3036 5
= 3037 0
imp 3038 80
all 3039
imp 3040 80
imp 3041 80
imp 3035 3042
imp 3043 80
imp 3044 80
all 3045
imp 3046 80
ind 515
+ 55 0
= 3049 0
imp 3050 80
all 3051
imp 3052 80
imp 3053 80
imp 504 3054
imp 3055 80
spec 3045 0 856
spec 504 1 856
mp 504 856 3058
* 167 0
+ 3060 0
= 3061 0
spec 3051 0 856
* 6 0
+ 3064 0
= 3065 1
mul0 167
law 3067
add0 3060
law 3069
subst 3066 3060 0 3068 3070
mp 3062 3063 3071
intro 3072
mp 3053 3059 3073
intro 3074
mp 3056 3057 3075
intro 3076
mp 3047 3048 3077
= 7 348
imp 3079 80
all 3080
imp 3081 80
+ 357 5
= 3083 264
imp 3084 80
all 3085
imp 3086 80
imp 3087 80
imp 3082 3088
imp 3089 80
imp 3090 80
all 3091
imp 3092 80
mp 509 856 856
intro 3094
intro 3095
mp 511 856 3096
intro 3097
dne 3098
= 7 267
imp 3100 80
all 3101
imp 3102 80
* 267 1
+ 3104 5
= 3105 348
imp 3106 80
all 3107
imp 3108 80
imp 3109 80
imp 3103 3110
imp 3111 80
imp 3112 80
all 3113
imp 3114 80
= 6 264
imp 3116 80
+ 244 1
= 3118 348
imp 3119 80
all 3120
imp 3121 80
+ 357 150
= 3123 264
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
imp 3122 3128
imp 3129 80
spec 3113 6 856
= 151 348
imp 3132 80
all 3133
imp 3134 80
= 150 1
imp 3136 80
+ 2563 1
= 3138 5
imp 3139 80
all 3140
imp 3141 80
imp 3137 3142
imp 1597 3143
spec 189 6 856
spec 3144 264 3145
mp 3135 3146 856
mp 3117 3147 856
mp 3122 856 3148
+ 373 6
= 3150 150
spec 3125 1 856
+ 354 150
= 3153 1
s 386
+ 354 17
s 3156
= 3157 167
refl 3155
law 3159
subst 3158 386 17 856 3160
addS 373 5
law 3162
subst 3154 3155 150 3161 3163
mp 3151 3152 3164
intro 3165
mp 3127 3149 3166
intro 3167
mp 3130 3131 3168
intro 3169
mp 3115 856 3170
intro 3171
= 500 348
imp 3173 80
all 3174
imp 3175 80
+ 357 0
= 3177 264
imp 3178 80
all 3179
imp 3180 80
imp 3181 80
imp 3176 3182
imp 3183 80
spec 3113 0 856
spec 504 103 856
mp 3176 856 3186
* 264 167
+ 3188 0
= 3189 150
spec 3179 167 856
* 348 6
+ 3192 0
= 3193 1
+ 373 264
+ 354 348
= 3196 1
+ 61 1
+ 61 150
= 3198 3199
= 1 348
= 1 150
refl 6
law 3203
subst 3202 6 264 856 3204
refl 264
law 3206
subst 3201 264 6 3205 3207
+ 55 6
refl 3209
law 3210
subst 3200 6 264 3208 3211
subst 3197 3150 150 3164 3212
mulS 264 1
law 3214
add0 3188
law 3216
subst 3194 3188 3195 3215 3217
subst 3194 3195 150 3213 3218
mp 3190 3191 3219
intro 3220
mp 3181 3187 3221
intro 3222
mp 3184 3185 3223
intro 3224
mp 3115 856 3225
intro 3226
mp 3117 3172 3227
intro 3228
dne 3229
mp 3115 856 3230
intro 3231
gen 3232
mp 508 3099 3233
intro 3234
dne 3235
intro 3236
mp 385 856 856
intro 3238
intro 3239
mp 511 856 3240
intro 3241
dne 3242
mp 385 3237 3243
mp 3093 856 3244
intro 3245
gen 3246
mp 514 856 3247
intro 3248
dne 3249
intro 3250
gen 3251
mp 3031 3078 3252
gen 3253
mp 517 3019 3254
intro 3255
imp 88 504
spec 157 0 856
spec 3257 1 3258
spec 88 1 856
mp 88 3259 3260
gen 3261
mp 505 3256 3262
intro 3263
= 5 51
= 17 51
= 349 2489
imp 3267 80
all 3268
imp 3269 80
+ 2494 118
= 103 3271
imp 3272 80
all 3273
imp 3274 80
imp 3275 80
imp 3270 3276
imp 3277 80
= 7 2489
imp 3279 80
all 3280
imp 3281 80
+ 2494 5
= 103 3283
imp 3284 80
all 3285
imp 3286 80
imp 3287 80
imp 3282 3288
imp 3289 80
= 103 1
imp 3290 3291
imp 3278 3292
* 51 103
s 3294
= 151 3295
imp 3296 80
all 3297
imp 3298 80
* 1 3295
+ 3300 17
= 118 3301
imp 3302 80
all 3303
imp 3304 80
imp 3305 80
imp 3299 3306
imp 3307 80
= 7 3295
imp 3309 80
all 3310
imp 3311 80
+ 3300 5
= 118 3313
imp 3314 80
all 3315
imp 3316 80
imp 3317 80
imp 3312 3318
imp 3319 80
imp 3320 95
imp 3308 3321
all 3322
= 452 421
imp 3324 80
all 3325
imp 3326 80
imp 3327 80
imp 419 3328
imp 3329 80
= 452 433
imp 3331 80
all 3332
imp 3333 80
imp 3334 80
imp 432 3335
imp 3336 80
imp 3337 95
imp 3330 3338
all 3339
all 3340
all 3341
spec 446 5 856
spec 3342 1 3343
spec 444 0 3344
spec 3323 17 3345
spec 3293 51 3346
mp 483 3347 856
mp 219 3348 856
intro 3349
mp 483 856 856
intro 3351
intro 3352
mp 485 856 3353
intro 3354
dne 3355
mp 483 3350 3356
intro 3357
mp 471 856 856
intro 3359
intro 3360
mp 485 856 3361
intro 3362
dne 3363
mp 471 3358 3364
intro 3365
mp 486 856 856
intro 3367
intro 3368
mp 488 856 3369
intro 3370
dne 3371
mp 486 3366 3372
intro 3373
mp 488 856 2861
intro 3375
dne 3376
mp 219 3374 3377
intro 3378
mp 489 3379 856
mp 3266 856 3380
intro 3381
gen 3382
mp 491 856 3383
intro 3384
dne 3385
mp 3265 856 3386
intro 3387
gen 3388
mp 494 856 3389
intro 3390
dne 3391
intro 3392
gen 3393
gen 3394
mp 499 3264 3395
intro 3396
+ 2888 17
= 3398 266
imp 3399 80
all 3400
imp 3401 80
imp 3402 80
imp 419 3403
imp 3404 80
* 348 266
s 3406
= 265 3407
imp 3408 80
all 3409
imp 3410 80
* 3407 1
+ 3412 103
= 3413 452
imp 3414 80
all 3415
imp 3416 80
imp 3417 80
imp 3411 3418
imp 3419 80
= 7 3407
imp 3421 80
all 3422
imp 3423 80
+ 3412 5
= 3425 452
imp 3426 80
all 3427
imp 3428 80
imp 3429 80
imp 3424 3430
imp 3431 80
imp 3432 1978
imp 3420 3433
* 267 452
s 3435
= 151 3436
imp 3437 80
all 3438
imp 3439 80
* 3436 1
+ 3441 17
= 3442 220
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
imp 3440 3447
imp 3448 80
= 7 3436
imp 3450 80
all 3451
imp 3452 80
+ 3441 5
= 3454 220
imp 3455 80
all 3456
imp 3457 80
imp 3458 80
imp 3453 3459
imp 3460 80
imp 3461 95
imp 3449 3462
all 3463
= 374 581
imp 3465 80
all 3466
imp 3467 80
imp 3468 80
imp 372 3469
imp 3470 80
= 386 581
imp 3472 80
all 3473
imp 3474 80
imp 3475 80
imp 385 3476
imp 3477 80
imp 3478 95
imp 3471 3479
all 3480
all 3481
spec 398 118 856
spec 3482 225 3483
spec 3464 5 3484
spec 3434 1 3485
* 1 3407
+ 3487 5
= 452 3488
imp 3489 80
all 3490
imp 3491 80
imp 3492 80
imp 3424 3493
imp 3494 80
imp 3495 3432
* 2582 1
+ 3497 5
= 3498 220
imp 3499 80
all 3500
imp 3501 80
imp 3502 80
imp 2586 3503
imp 3504 80
imp 2595 3505
all 3506
= 581 232
imp 3508 80
all 3509
imp 3510 80
imp 3511 80
imp 230 3512
imp 3513 80
= 401 581
imp 3515 80
all 3516
imp 3517 80
imp 3518 80
imp 230 3519
imp 3520 80
imp 3514 3521
all 3522
all 3523
spec 412 118 856
spec 3524 103 3525
spec 3507 17 3526
spec 3496 5 3527
mp 428 3528 856
mp 3405 3486 3529
spec 3496 1 3527
mp 440 3531 856
mp 2913 3530 3532
intro 3533
intro 3534
gen 3535
gen 3536
gen 3537
gen 3538
gen 3539
mp 447 3397 3540
intro 3541
mp 238 856 2978
intro 3543
dne 3544
mp 230 856 3545
mp 236 856 856
intro 3547
intro 3548
mp 238 856 3549
intro 3550
dne 3551
spec 3400 1 856
= 2992 1
= 1 266
refl 118
law 3556
subst 3555 118 232 856 3557
subst 3554 232 118 3558 2999
mp 402 3553 3559
intro 3560
mp 3402 856 3561
intro 3562
gen 3563
mp 235 3552 3564
intro 3565
dne 3566
mp 405 3546 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 413 3542 3574
intro 3575
imp 359 80
all 3577
= 355 3156
+ 1 118
+ 1 103
= 3580 3581
= 118 103
imp 3582 3583
+ 1 266
= 3585 13
= 266 5
imp 3586 3587
all 3588
spec 46 103 856
spec 3589 17 3590
spec 3584 354 3591
+ 2402 118
= 3593 1
= 452 1
+ 3104 103
+ 2402 103
= 3596 3597
= 8 103
imp 3599 80
all 3600
imp 3601 80
imp 3602 1978
imp 112 3603
spec 193 5 856
spec 3604 1 3605
= 265 267
imp 3607 80
all 3608
imp 3609 80
= 349 529
imp 3611 80
all 3612
imp 3613 80
+ 268 103
= 3615 452
+ 3104 118
= 3617 452
imp 3618 178
imp 3616 3619
imp 3614 3620
= 2254 1181
imp 3622 80
all 3623
imp 3624 80
+ 686 118
= 3626 220
* 529 1
+ 3628 266
= 3629 220
imp 3630 178
imp 3627 3631
imp 3625 3632
all 3633
= 2782 1696
imp 3635 80
all 3636
imp 3637 80
+ 1182 266
= 3639 581
* 1181 1
+ 3641 17
= 3642 581
imp 3643 178
imp 3640 3644
imp 3638 3645
all 3646
all 3647
= 349 2145
imp 3649 80
all 3650
imp 3651 80
+ 1697 103
= 3653 240
* 1696 1
+ 3655 17
= 3656 240
imp 3657 178
imp 3654 3658
imp 3652 3659
all 3660
all 3661
all 3662
= 355 666
= 358 666
imp 3665 178
imp 3664 3666
imp 353 3667
all 3668
all 3669
all 3670
all 3671
spec 367 266 856
spec 3672 118 3673
spec 3663 17 3674
spec 3648 103 3675
spec 3634 1 3676
spec 3621 5 3677
mp 3610 3678 856
mp 359 3679 856
mp 356 3680 856
mp 99 3606 3681
= 2254 529
imp 3683 80
all 3684
imp 3685 80
= 3593 452
= 3596 452
imp 3688 3602
imp 3687 3689
imp 3686 3690
= 2782 1181
imp 3692 80
all 3693
imp 3694 80
+ 686 266
= 3696 220
+ 3628 118
= 3698 220
imp 3699 178
imp 3697 3700
imp 3695 3701
all 3702
+ 1181 1
= 3704 1696
imp 3705 80
all 3706
imp 3707 80
+ 1182 452
= 3709 581
imp 3710 3644
imp 3708 3711
all 3712
all 3713
spec 3663 103 3674
spec 3714 17 3715
spec 3703 5 3716
spec 3691 1 3717
mp 353 3718 856
mp 356 3719 856
mp 359 3720 856
mp 178 3682 3721
subst 782 5 1 3722 1389
subst 850 1 5 3723 1998
refl 3156
law 3725
subst 3598 5 1 3724 3726
= 1 3615
refl 358
law 3729
subst 3728 358 266 856 3730
subst 3595 358 3156 3727 3731
subst 3594 266 3156 3732 856
mp 3579 3592 3733
mp 2229 856 3734
intro 3735
gen 3736
mp 3578 856 3737
intro 3738
dne 3739
mp 37 856 3740
intro 3741
gen 3742
mp 377 856 3743
intro 3744
dne 3745
intro 3746
mp 390 856 856
intro 3748
intro 3749
mp 392 856 3750
intro 3751
dne 3752
mp 390 3747 3753
intro 3754
mp 392 856 3240
intro 3756
dne 3757
mp 385 3755 3758
intro 3759
mp 393 3760 856
intro 3761
mp 378 856 856
intro 3763
intro 3764
mp 380 856 3765
intro 3766
dne 3767
mp 378 3762 3768
intro 3769
mp 372 856 856
intro 3771
intro 3772
mp 380 856 3773
intro 3774
dne 3775
mp 372 3770 3776
intro 3777
mp 381 3778 856
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 399 3576 3785
intro 3786
s 3593
+ 3788 1
= 3789 3593
imp 3790 80
all 3791
imp 3792 80
spec 163 355 856
+ 3615 1
= 3795 3593
imp 3796 80
all 3797
imp 3798 80
= 3789 3615
imp 3800 80
all 3801
imp 3802 80
+ 2787 266
s 3804
+ 3805 1
* 529 17
+ 3807 118
= 3806 3808
imp 3809 80
all 3810
imp 3811 80
+ 3808 1
= 3813 5
imp 3814 80
all 3815
imp 3816 80
= 3806 5
imp 3818 80
all 3819
imp 3820 80
imp 3817 3821
imp 3812 3822
* 1181 118
+ 3824 452
s 3825
+ 3826 1
= 3827 17
imp 3828 80
all 3829
imp 3830 80
= 3827 5
imp 3832 80
all 3833
imp 3834 80
imp 99 3835
imp 3831 3836
all 3837
s 355
spec 116 3839 856
spec 3838 358 3840
spec 3823 355 3841
+ 2402 267
+ 3843 1
= 3844 3615
imp 3845 80
all 3846
imp 3847 80
= 3789 3843
imp 3849 80
all 3850
imp 3851 80
+ 2787 529
= 3806 3853
imp 3854 80
all 3855
imp 3856 80
+ 3853 1
= 3858 5
imp 3859 80
all 3860
imp 3861 80
imp 3862 3821
imp 3857 3863
spec 3838 3196 3840
spec 3864 358 3865
+ 2402 348
+ 3867 1
= 3868 3843
imp 3869 80
all 3870
imp 3871 80
= 3789 3867
imp 3873 80
all 3874
imp 3875 80
+ 2787 267
= 3806 3877
imp 3878 80
all 3879
imp 3880 80
+ 3877 1
= 3882 5
imp 3883 80
all 3884
imp 3885 80
imp 3886 3821
imp 3881 3887
+ 354 264
spec 3838 3889 3840
spec 3888 3196 3890
= 3839 3889
= 3788 1
imp 3893 3821
spec 101 3839 856
spec 3894 3889 3895
= 1 3867
addS 354 103
law 3898
refl 3889
law 3900
subst 3897 3889 3839 3899 3901
mp 3892 3896 3902
mp 3876 3891 3903
+ 2402 1
= 3905 2402
imp 3906 80
all 3907
imp 3908 80
+ 2787 1
= 3910 2787
imp 3911 80
all 3912
imp 3913 80
= 2254 5
imp 3915 80
all 3916
imp 3917 80
+ 2787 5
= 3882 3919
imp 3920 80
all 3921
imp 3922 80
imp 3918 3923
imp 3914 3924
+ 3824 1
= 3926 3824
imp 3927 80
all 3928
imp 3929 80
+ 3824 17
+ 3931 1
+ 3824 5
= 3932 3933
imp 3934 80
all 3935
imp 3936 80
imp 99 3937
imp 3930 3938
all 3939
* 1696 266
+ 3941 1
= 3942 103
imp 3943 80
all 3944
imp 3945 80
+ 3941 17
+ 3947 1
= 3948 126
imp 3949 80
all 3950
imp 3951 80
imp 99 3952
imp 3946 3953
all 3954
all 3955
spec 135 354 856
spec 3956 354 3957
spec 3940 264 3958
spec 3925 348 3959
spec 83 354 856
mp 3909 3960 3961
mp 353 3962 856
mp 3872 3904 3963
mp 3852 3866 3964
+ 268 1
= 3966 3615
imp 3967 80
all 3968
imp 3969 80
= 3844 268
imp 3971 80
all 3972
imp 3973 80
= 3858 3807
imp 3975 80
all 3976
imp 3977 80
+ 3807 1
= 3979 5
imp 3980 80
all 3981
imp 3982 80
imp 3983 3862
imp 3978 3984
+ 3824 1181
+ 3986 1
= 3987 17
imp 3988 80
all 3989
imp 3990 80
= 3987 5
imp 3992 80
all 3993
imp 3994 80
imp 99 3995
imp 3991 3996
all 3997
spec 116 3196 856
spec 3998 357 3999
spec 3985 358 4000
* 267 150
+ 4002 1
= 4003 268
imp 4004 80
all 4005
imp 4006 80
= 3844 4002
imp 4008 80
all 4009
imp 4010 80
* 529 264
= 3858 4012
imp 4013 80
all 4014
imp 4015 80
+ 4012 1
= 4017 5
imp 4018 80
all 4019
imp 4020 80
imp 4021 3862
imp 4016 4022
spec 3998 3192 3999
spec 4023 357 4024
= 3196 3192
= 3843 1
imp 4027 3862
spec 101 3196 856
spec 4028 3192 4029
= 1 4002
mulS 348 5
law 4032
refl 3192
law 4034
subst 4031 3192 3196 4033 4035
mp 4026 4030 4036
mp 4011 4025 4037
= 4017 686
imp 4039 80
all 4040
imp 4041 80
imp 1597 4042
imp 2786 4043
= 3704 1181
imp 4045 80
all 4046
imp 4047 80
* 1181 17
+ 4049 1
= 4050 1182
imp 4051 80
all 4052
imp 4053 80
imp 99 4054
imp 4048 4055
all 4056
+ 1696 1
= 4058 103
imp 4059 80
all 4060
imp 4061 80
* 1696 17
+ 4063 1
= 4064 139
imp 4065 80
all 4066
imp 4067 80
imp 99 4068
imp 4062 4069
all 4070
all 4071
spec 148 348 856
spec 4072 348 4073
spec 4057 6 4074
spec 4044 1 4075
mp 2781 4076 2820
mp 186 4077 856
mp 4007 4038 4078
mp 3974 4001 4079
= 358 358
spec 3968 17 856
mp 4081 4082 3730
intro 4083
mp 3970 4080 4084
mp 3848 3965 4085
mp 3803 3842 4086
= 358 355
= 3615 1
imp 4089 3817
spec 101 358 856
spec 4090 355 4091
= 1 3593
refl 355
law 4094
subst 4093 355 266 856 4095
subst 4089 266 355 4096 856
mp 4088 4092 4097
mp 3799 4087 4098
mp 3793 3794 4099
intro 4100
imp 178 80
spec 346 1 856
spec 345 5 4103
mp 4102 4104 856
mp 186 4101 4105
intro 4106
dne 4107
intro 4108
intro 4109
intro 4110
gen 4111
gen 4112
gen 4113
gen 4114
gen 4115
gen 4116
mp 368 3787 4117
intro 4118
imp 850 80
spec 189 1 856
spec 188 5 4121
imp 112 80
imp 4123 3602
spec 180 5 856
spec 4124 1 4125
mp 174 4126 856
mp 178 4122 4127
imp 1978 112
spec 101 5 856
spec 4129 1 4130
subst 850 1 5 856 1998
mp 95 4131 4132
mp 99 856 4133
intro 4134
mp 4120 4128 4135
intro 4136
gen 4137
gen 4138
mp 347 4119 4139
intro 4140
imp 712 956
imp 4142 80
imp 4143 80
all 4144
imp 4145 80
imp 4146 964
imp 4147 80
imp 4148 80
imp 661 4149
imp 4150 80
imp 4151 80
imp 659 4152
imp 4153 80
imp 4154 659
spec 1121 5 1126
spec 4155 1 4156
mp 323 4157 856
mp 198 4158 856
mp 199 856 4159
intro 4160
gen 4161
mp 334 856 4162
intro 4163
dne 4164
intro 4165
gen 4166
intro 4167
gen 4168
gen 4169
mp 340 4141 4170
intro 4171
mp 198 856 856
intro 4173
mp 314 856 856
intro 4175
intro 4176
mp 316 856 4177
intro 4178
dne 4179
mp 314 4174 4180
intro 4181
mp 301 856 856
intro 4183
intro 4184
mp 316 856 4185
intro 4186
dne 4187
mp 301 4182 4188
intro 4189
mp 317 856 856
intro 4191
intro 4192
mp 319 856 4193
intro 4194
dne 4195
mp 317 4190 4196
intro 4197
mp 202 856 856
intro 4199
intro 4200
mp 319 856 4201
intro 4202
dne 4203
mp 202 4198 4204
intro 4205
mp 320 856 856
intro 4207
intro 4208
mp 322 856 4209
intro 4210
dne 4211
mp 320 4206 4212
intro 4213
mp 200 856 856
intro 4215
intro 4216
mp 322 856 4217
intro 4218
dne 4219
mp 200 4214 4220
intro 4221
mp 323 4222 856
intro 4223
intro 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 328 4172 4229
intro 4230
= 265 17
imp 4232 80
all 4233
imp 4234 80
imp 99 1597
imp 4235 4236
spec 1610 1 1611
spec 4237 5 4238
imp 1978 80
imp 4240 1597
imp 112 4241
spec 189 5 856
spec 4242 1 4243
mp 99 4244 856
mp 182 4245 856
mp 186 4239 4246
mp 178 4247 856
mp 1584 1585 4248
intro 4249
dne 4250
intro 4251
intro 4252
gen 4253
gen 4254
mp 194 4231 4255
intro 4256
spec 172 1 856
mp 166 4258 856
= 349 103
imp 4260 80
all 4261
imp 4262 80
spec 4261 1 856
+ 348 5
= 4265 1
= 1 124
refl 126
law 4268
subst 4267 126 17 856 4269
subst 973 17 126 4270 2240
= 4265 119
subst 782 5 167 856 1389
+ 51 3581
+ 103 167
+ 118 6
= 1 4276
= 4276 1
+ 103 500
+ 51 5
+ 118 4280
= 4281 1
+ 51 104
+ 118 5
+ 51 4284
= 4285 500
= 119 3580
spec 15 103 856
spec 4287 1 4288
refl 4283
law 4290
subst 4286 104 3581 4289 4291
+ 118 500
+ 51 119
= 4293 4294
+ 266 8
+ 5 654
= 4296 4297
all 4298
spec 34 103 856
spec 4299 51 4300
spec 4295 1 4301
subst 4282 4283 4274 4292 4302
= 4276 119
= 6 1
spec 15 1 856
spec 14 51 4306
+ 5 51
= 1 4308
= 4308 1
s 1543
+ 5 0
s 4312
= 4313 167
add0 1
law 4315
refl 4311
law 4317
subst 4314 1543 1 4316 4318
addS 1 0
law 4320
subst 4310 4311 167 4319 4321
refl 1561
law 4323
subst 4309 1561 167 4322 4324
subst 4305 1561 500 4307 4325
refl 4275
law 4327
subst 4304 167 500 4326 4328
subst 4278 4279 4274 4303 4329
subst 4277 4275 4274 4330 4328
+ 51 103
+ 4332 1
+ 51 118
+ 4334 5
= 4335 1
+ 4334 1
= 4337 4294
+ 4280 1
+ 51 8
= 4339 4340
all 4341
spec 23 51 856
spec 4342 103 4343
spec 4338 1 4344
subst 4336 4283 4274 4292 4345
= 4265 13
= 348 1
+ 103 51
spec 4287 51 4288
+ 118 51
= 1 4351
= 4351 1
+ 103 0
s 4354
+ 118 0
s 4356
= 4357 167
add0 103
law 4359
refl 4355
law 4361
subst 4358 4354 103 4360 4362
addS 103 0
law 4364
subst 4353 4355 264 4363 4365
refl 4349
law 4367
subst 4352 4349 264 4366 4368
subst 4348 4349 4332 4350 4369
refl 265
law 4371
subst 4347 264 4332 4370 4372
subst 4266 4333 4274 4346 4373
subst 4266 4274 4275 4331 4374
subst 4272 167 5 4273 4375
subst 4266 126 17 4271 4376
mp 4232 4264 4377
intro 4378
mp 4263 856 4379
intro 4380
gen 4381
mp 170 4259 4382
intro 4383
dne 4384
mp 4235 856 4385
intro 4386
= 103 104
subst 850 1 0 856 1998
= 1 4354
+ 17 0
add0 17
law 4392
refl 4391
law 4394
subst 4390 4391 17 4393 4395
subst 4388 0 1 4389 4396
subst 3291 25 5 856 4397
mp 37 856 4398
intro 4399
dne 4400
mp 4235 856 4401
intro 4402
mp 166 4387 4403
intro 4404
dne 4405
mp 4235 856 4406
intro 4407
gen 4408
mp 98 856 4409
intro 4410
dne 4411
intro 4412
intro 4413
gen 4414
gen 4415
mp 190 4257 4416
intro 4417
imp 186 80
= 8 150
imp 4420 80
all 4421
imp 4422 80
imp 4419 4423
all 4424
imp 180 4425
all 4426
imp 88 80
= 8 0
imp 4429 80
all 4430
imp 4431 80
imp 4428 4432
all 4433
ind 180
mp 88 856 3260
intro 4436
dne 4437
intro 4438
gen 4439
mp 4434 4435 4440
= 25 264
imp 4442 80
all 4443
imp 4444 80
= 8 348
imp 4446 80
all 4447
imp 4448 80
spec 157 1 856
spec 156 17 4450
= 119 5
imp 4452 80
all 4453
imp 4454 80
imp 4455 80
= 8 118
imp 4457 80
all 4458
imp 4459 80
imp 4456 4460
spec 4461 1 856
= 349 6
imp 4463 80
all 4464
imp 4465 80
imp 4455 4466
spec 157 17 856
spec 4467 1 4468
mp 112 4469 856
subst 1607 167 5 4273 4470
mp 4235 856 4471
intro 4472
mp 4123 4462 4473
mp 3602 4451 4474
subst 4449 167 5 4273 4475
mp 4445 856 4476
intro 4477
gen 4478
mp 170 4259 4479
intro 4480
dne 4481
mp 4423 856 4482
intro 4483
= 8 264
imp 4485 80
all 4486
imp 4487 80
spec 88 6 856
subst 4488 0 1 4389 4489
mp 4423 856 4490
intro 4491
mp 166 4484 4492
intro 4493
dne 4494
intro 4495
gen 4496
intro 4497
gen 4498
mp 4427 4441 4499
mp 181 4418 4500
intro 4501
= 167 0
imp 4503 80
= 6 167
imp 4505 80
all 4506
imp 4507 80
imp 4504 4508
imp 172 4509
all 4510
= 0 0
imp 4512 80
= 0 167
imp 4514 80
all 4515
imp 4516 80
imp 4513 4517
ind 172
refl 0
law 4520
mp 4512 856 4521
intro 4522
dne 4523
intro 4524
mp 4518 4519 4525
= 167 167
spec 4506 1 856
refl 167
law 4529
mp 4527 4528 4530
intro 4531
intro 4532
intro 4533
gen 4534
mp 4511 4526 4535
mp 173 4502 4536
intro 4537
nz 1
law 4539
+ 5 167
= 4541 4312
+ 1 6
= 4543 1543
= 6 0
imp 4544 4545
+ 1 150
= 4547 13
= 150 5
imp 4548 4549
all 4550
spec 46 167 856
spec 4551 0 4552
spec 4546 5 4553
+ 17 6
= 4555 1
+ 150 5
= 4557 1
= 1 4391
add0 5
law 4560
refl 4312
law 4562
subst 4559 4312 5 4561 4563
subst 4558 5 4312 4564 856
+ 51 13
= 1 4557
+ 51 17
+ 4568 5
= 4569 1
+ 51 18
= 4571 500
= 25 42
spec 15 5 856
spec 4573 1 4574
refl 4340
law 4576
subst 4572 8 13 4575 4577
+ 4568 1
+ 51 25
= 4579 4580
spec 4342 5 4343
spec 4581 1 4582
subst 4570 4340 4566 4578 4583
= 4557 13
spec 4573 51 4574
+ 17 51
= 1 4587
= 4587 1
s 4391
= 4590 167
refl 4313
law 4592
subst 4591 4312 5 4561 4593
addS 5 0
law 4595
subst 4589 4313 6 4594 4596
refl 4308
law 4598
subst 4588 4308 6 4597 4599
subst 3136 4308 4280 4586 4600
refl 7
law 4602
subst 4585 6 4280 4601 4603
subst 4558 4339 4566 4584 4604
subst 4567 7 4566 4605 4603
+ 5 500
+ 17 4280
= 4608 1
+ 17 500
= 4610 4580
+ 103 8
+ 5 104
= 4612 4613
all 4614
spec 34 5 856
spec 4615 51 4616
spec 4611 1 4617
subst 4609 4340 4566 4578 4618
= 4555 25
refl 4541
law 4621
subst 4620 167 500 4326 4622
subst 4556 4607 4566 4619 4623
subst 4556 4566 7 4606 4624
subst 4556 7 4312 4565 4625
mp 4542 4554 4626
mp 4503 4540 4627
mp 80 856 4628
intro 4629
gen 4630
mp 161 856 4631
intro 4632
dne 4633
intro 4634
gen 4635
mp 164 4538 4636
intro 4637
= 265 150
imp 4639 80
all 4640
imp 4641 80
spec 4640 1 856
+ 264 5
= 4644 167
= 1 126
refl 25
law 4647
subst 4646 25 5 856 4648
subst 782 5 25 4649 1389
= 4644 1
+ 51 42
s 25
s 126
= 1 4654
= 4654 1
+ 42 51
+ 5 103
+ 4658 51
= 4659 1
+ 1 4568
= 4607 4340
spec 34 1 856
spec 33 51 4663
spec 4662 17 4664
+ 1 4587
+ 5 4349
= 4667 8
= 104 3581
spec 15 17 856
spec 4669 51 4670
refl 4666
law 4672
subst 4668 4587 4568 4671 4673
+ 4658 1
= 4675 4613
spec 23 1 856
spec 22 17 4677
spec 4676 51 4678
subst 4660 4666 4661 4674 4679
subst 4660 4661 4652 4665 4680
s 42
= 1 4659
+ 42 0
s 4684
+ 4658 0
s 4686
= 4687 167
add0 42
law 4689
refl 4685
law 4691
subst 4688 4684 42 4690 4692
addS 42 0
law 4694
subst 4660 4685 4682 4693 4695
refl 4657
law 4697
subst 4683 4657 4682 4696 4698
= 4654 167
spec 4669 1 4670
refl 4653
law 4702
subst 4700 25 42 4701 4703
subst 4656 4682 4657 4699 4704
subst 4656 4657 4652 4681 4705
subst 4655 4653 4652 4706 4703
+ 4332 5
= 4708 1
+ 51 126
= 4710 500
refl 4580
law 4712
subst 4711 25 42 4701 4713
= 4333 4283
spec 4342 17 4343
spec 4715 1 4716
subst 4709 4580 4652 4714 4717
= 4644 13
= 264 1
= 1 4349
= 4349 1
= 4355 167
refl 4590
law 4724
subst 4723 4391 17 4393 4725
addS 17 0
law 4727
subst 4722 4590 150 4726 4728
refl 4587
law 4730
subst 4721 4587 150 4729 4731
subst 4720 4587 4568 4671 4732
refl 151
law 4734
subst 4719 150 4568 4733 4735
subst 4651 4579 4652 4718 4736
subst 4651 4652 4653 4707 4737
subst 4645 25 5 4650 4738
mp 152 4643 4739
intro 4740
mp 4642 856 4741
intro 4742
gen 4743
mp 98 856 4744
intro 4745
dne 4746
intro 4747
gen 4748
gen 4749
mp 158 4638 4750
intro 4751
* 266 103
+ 4753 1
= 4754 137
imp 4755 80
all 4756
imp 4757 80
* 452 118
+ 4759 1
= 4760 4753
imp 4761 80
all 4762
imp 4763 80
+ 1481 307
+ 4753 4765
= 4766 137
spec 4762 4765 856
* 17 118
+ 4769 61
+ 4759 4770
= 4771 612
+ 266 5
+ 452 17
= 1 4774
refl 4773
law 4776
subst 4775 4773 118 856 4777
subst 3555 118 4773 4778 3557
* 4774 5
+ 4769 4780
+ 4759 4781
* 4774 1
= 4782 4783
= 1 4284
refl 104
law 4786
subst 4785 104 17 856 4787
subst 973 17 104 4788 2240
= 4782 1
* 103 266
+ 1481 4791
+ 2078 4792
+ 61 4793
* 4773 104
* 4774 4284
= 1 4796
= 4796 1
+ 5 266
* 4799 3581
+ 17 452
+ 5 118
* 4801 4802
= 4803 1
+ 61 1481
+ 2078 4791
+ 4805 4806
+ 1636 4769
* 118 452
+ 453 4809
+ 4808 4810
= 4811 1
+ 1481 4806
+ 61 4813
+ 4769 4810
+ 1636 4815
+ 1636 1
= 4816 4817
+ 453 1
+ 4769 4819
+ 4769 1
+ 453 4821
= 4820 4822
+ 4791 8
+ 4791 1
+ 5 4825
= 4824 4826
all 4827
spec 34 1481 856
spec 4828 2078 4829
spec 4823 4791 4830
refl 4814
law 4832
subst 4818 4813 4793 4831 4833
+ 4808 1
+ 1636 4821
= 4835 4836
* 17 103
+ 4838 5
+ 4839 1
+ 4838 8
= 4840 4841
all 4842
spec 23 61 856
spec 4843 1481 4844
spec 4837 4806 4845
subst 4812 4814 4794 4834 4846
* 5 3581
* 266 3581
+ 4848 4849
* 17 4802
* 452 4802
+ 4851 4852
= 4853 1
+ 4805 4849
+ 4808 4852
= 4856 4835
= 4852 1
+ 726 4753
* 452 5
+ 4860 4759
= 4861 1
+ 2078 4753
+ 453 4759
= 4864 4819
= 1027 2101
spec 63 266 856
spec 4866 103 4867
refl 4863
law 4869
subst 4865 4753 4791 4868 4870
+ 1 4759
= 4861 4872
spec 4866 1 4867
refl 4859
law 4875
subst 4873 726 2078 4874 4876
subst 4862 4863 4806 4871 4877
* 452 8
+ 4860 1027
= 4879 4880
* 220 8
* 220 5
+ 4883 1094
= 4882 4884
all 4885
spec 71 266 856
spec 4886 1 4887
spec 4881 103 4888
subst 4858 4859 4806 4878 4889
refl 4855
law 4891
subst 4857 4849 4806 4890 4892
+ 1 4852
= 4853 4894
= 4851 1
+ 56 1481
+ 66 4769
+ 1 4769
= 4898 4899
= 67 713
spec 63 5 856
spec 4901 1 4902
refl 4897
law 4904
subst 4900 56 61 4903 4905
* 103 8
* 103 1
+ 139 4908
= 4907 4909
all 4910
spec 71 5 856
spec 4911 1 4912
spec 69 103 4913
subst 4896 4897 4805 4906 4914
refl 4850
law 4916
subst 4895 4848 4805 4915 4917
subst 4854 4855 4807 4893 4918
* 4801 1
+ 67 1027
= 4920 4921
* 126 1
+ 4908 56
= 4923 4924
all 4925
spec 77 5 856
spec 4926 266 4927
spec 4922 3581 4928
subst 4804 4850 4807 4919 4929
subst 4804 4807 4794 4847 4930
* 4799 104
* 4801 4284
= 4933 4920
refl 4932
law 4935
subst 4934 104 3581 4289 4936
* 1 4284
= 4796 4938
+ 1 452
= 976 4940
spec 15 266 856
spec 4941 5 4942
refl 4795
law 4944
subst 4939 4773 4799 4943 4945
subst 4798 4932 4800 4937 4946
subst 4798 4800 4794 4931 4947
subst 4797 4795 4794 4948 4945
+ 2078 1481
+ 61 4950
+ 4791 4951
+ 453 4769
+ 1636 4953
+ 4809 4954
= 4955 1
+ 4791 4950
+ 61 4957
+ 4809 4953
+ 1636 4959
= 4960 4817
= 4959 1
+ 4791 1481
+ 2078 4963
+ 4809 4769
+ 453 4965
= 4966 4819
+ 4809 1
+ 1 4809
= 4968 4969
spec 15 4791 856
spec 4970 1481 4971
refl 4964
law 4973
subst 4967 4963 4792 4972 4974
+ 4809 4819
+ 453 4968
= 4976 4977
* 266 220
+ 4979 8
+ 4979 1
+ 5 4981
= 4980 4982
all 4983
spec 34 4791 856
spec 4984 2078 4985
spec 4978 1481 4986
subst 4962 4964 4793 4975 4987
refl 4958
law 4989
subst 4961 4957 4793 4988 4990
+ 4809 4817
+ 1636 4968
= 4992 4993
spec 4984 61 4985
spec 4994 4950 4995
subst 4956 4958 4794 4991 4996
* 4773 1
+ 1481 4998
+ 4791 4999
+ 4809 4781
= 5001 4968
= 4781 1
+ 61 2078
+ 1481 5004
+ 1636 453
+ 4769 5006
= 5007 1
+ 1481 2078
+ 61 5009
+ 4769 453
+ 1636 5011
= 5012 4817
= 4821 4899
spec 15 1481 856
spec 5014 2078 5015
refl 5010
law 5017
subst 5013 5009 4950 5016 5018
+ 4769 4817
= 5020 4836
spec 4828 61 4829
spec 5021 2078 5022
subst 5008 5010 4951 5019 5023
= 4781 4821
= 4780 1
* 4799 1
* 4801 5
= 5028 1
+ 56 726
+ 66 4860
= 5031 1
+ 61 726
+ 1636 4860
= 5034 4817
refl 5033
law 5036
subst 5035 726 2078 4874 5037
+ 1 4860
= 5031 5039
refl 5030
law 5041
subst 5040 56 61 4903 5042
subst 5032 5033 5004 5038 5043
spec 4922 1 4928
subst 5029 5030 5004 5044 5045
= 4780 61
refl 4998
law 5048
subst 5047 4773 4799 4943 5049
subst 5026 5027 5004 5046 5050
refl 4999
law 5052
subst 5025 4998 5004 5051 5053
subst 5003 5005 4951 5024 5054
refl 5000
law 5056
subst 5002 4999 4951 5055 5057
+ 1 4781
= 4782 5059
+ 4753 4999
refl 5061
law 5062
subst 5060 4753 4791 4868 5063
subst 4790 5000 4952 5058 5064
subst 4790 4952 4794 4997 5065
subst 4790 4794 4795 4949 5066
subst 4784 104 17 4789 5067
subst 4772 4773 118 4779 5068
mp 4767 4768 5069
intro 5070
mp 4764 856 5071
intro 5072
gen 5073
mp 107 856 5074
intro 5075
dne 5076
mp 4758 856 5077
intro 5078
gen 5079
mp 122 856 5080
intro 5081
dne 5082
intro 5083
intro 5084
gen 5085
gen 5086
gen 5087
gen 5088
mp 149 4752 5089
intro 5090
+ 266 103
+ 5092 1
= 5093 124
imp 5094 80
all 5095
imp 5096 80
+ 452 118
+ 5098 1
= 5099 5092
imp 5100 80
all 5101
imp 5102 80
+ 5092 8
= 5104 124
spec 5101 8 856
+ 5098 18
= 5107 3581
+ 4774 1
= 5107 5109
= 5107 1
+ 103 266
+ 5 5112
+ 1 5113
+ 4773 104
+ 4774 4284
= 1 5116
= 5116 1
+ 4799 3581
+ 4801 4802
= 5120 1
+ 1 5112
+ 5 5122
spec 4615 1 4616
spec 32 5112 5124
+ 266 3581
+ 5 5126
+ 452 4802
+ 17 5128
= 5129 25
= 5128 1
+ 1 5092
+ 5 5098
= 5133 8
spec 4941 103 4942
refl 5132
law 5136
subst 5134 5092 5112 5135 5137
+ 452 8
+ 5 976
= 5139 5140
+ 220 8
+ 5 1048
= 5142 5143
all 5144
spec 34 266 856
spec 5145 1 5146
spec 5141 103 5147
subst 5131 5132 5122 5138 5148
refl 5127
law 5150
subst 5130 5126 5122 5149 5151
+ 4801 1
+ 17 976
= 5153 5154
+ 126 1
= 5156 4612
all 5157
spec 23 5 856
spec 5158 266 5159
spec 5155 3581 5160
subst 5121 5127 5123 5152 5161
subst 5121 5123 5114 5125 5162
+ 4799 104
+ 4801 4284
= 5165 5153
refl 5164
law 5167
subst 5166 104 3581 4289 5168
+ 1 4284
= 5116 5170
refl 5115
law 5172
subst 5171 4773 4799 4943 5173
subst 5118 5164 5119 5169 5174
subst 5118 5119 5114 5163 5175
subst 5117 5115 5114 5176 5173
+ 5112 13
+ 118 452
+ 5 17
+ 5179 5180
= 5181 1
+ 1 4799
+ 103 5183
+ 5 4801
+ 118 5185
= 5186 1
+ 103 4799
+ 1 5188
+ 118 4801
+ 5 5190
= 5191 8
+ 118 25
+ 17 119
= 5193 5194
spec 4299 5 4300
spec 5195 266 5196
refl 5189
law 5198
subst 5192 5188 5113 5197 5199
+ 118 8
+ 5 119
= 5201 5202
spec 4299 1 4300
spec 5203 4799 5204
subst 5187 5189 5114 5200 5205
+ 266 13
+ 103 5207
+ 452 5180
+ 118 5209
= 5210 119
= 5209 1
+ 1 4773
+ 5 4774
= 5214 8
refl 5213
law 5216
subst 5215 4773 4799 4943 5217
spec 5141 5 5147
subst 5212 5213 5183 5218 5219
refl 5208
law 5221
subst 5211 5207 5183 5220 5222
+ 5179 1
+ 118 976
= 5224 5225
+ 4773 1
= 5227 4296
all 5228
spec 23 103 856
spec 5229 266 5230
spec 5226 13 5231
subst 5182 5208 5184 5223 5232
subst 5182 5184 5114 5206 5233
+ 5112 8
+ 5179 18
= 5236 5224
refl 5235
law 5238
subst 5237 8 13 4575 5239
+ 1 18
= 5107 5241
refl 5104
law 5243
subst 5242 5092 5112 5135 5244
subst 5111 5235 5178 5240 5245
subst 5111 5178 5114 5234 5246
subst 5111 5114 5115 5177 5247
subst 5110 104 17 4789 5248
subst 5108 4773 118 4779 5249
mp 5105 5106 5250
intro 5251
mp 5103 856 5252
intro 5253
gen 5254
mp 107 856 5255
intro 5256
dne 5257
mp 5097 856 5258
intro 5259
gen 5260
mp 122 856 5261
intro 5262
dne 5263
intro 5264
intro 5265
gen 5266
gen 5267
gen 5268
gen 5269
mp 136 5091 5270
intro 5271
= 119 17
imp 5273 80
all 5274
imp 5275 80
= 654 103
imp 5277 80
all 5278
imp 5279 80
= 5201 17
spec 5278 8 856
+ 266 18
= 5283 1
= 5283 13
+ 266 17
= 1 5286
refl 4284
law 5288
subst 5287 4284 103 856 5289
refl 103
law 5291
subst 1044 103 4284 5290 5292
+ 1 4802
+ 4284 1
+ 5286 5
= 1 5296
= 5296 1
+ 4802 1
+ 17 266
+ 5300 5
= 5301 1
+ 5 3580
spec 32 118 5124
+ 17 4773
= 5305 25
= 654 3585
spec 15 118 856
spec 5307 1 5308
refl 5202
law 5310
subst 5306 119 3580 5309 5311
+ 5300 1
+ 17 654
= 5313 5314
spec 5158 118 5159
spec 5315 1 5316
subst 5302 5202 5303 5312 5317
subst 5302 5303 5294 5304 5318
= 5296 13
spec 5307 5 5308
refl 5295
law 5322
subst 5320 4284 4802 5321 5323
subst 5298 5299 5294 5319 5324
subst 5297 5295 5294 5325 5323
+ 118 13
+ 266 5180
= 5328 1
+ 5 5286
= 5330 8
refl 5170
law 5332
subst 5331 4284 4802 5321 5333
all 5141
spec 34 118 856
spec 5335 1 5336
spec 4298 5 5337
subst 5329 5170 5294 5334 5338
= 5283 654
refl 5201
law 5341
subst 5340 8 13 4575 5342
subst 5284 5327 5294 5339 5343
subst 5284 5294 5295 5326 5344
subst 5285 4284 103 5293 5345
subst 5284 104 17 4789 5346
mp 5281 5282 5347
intro 5348
mp 5280 856 5349
intro 5350
gen 5351
mp 107 856 5352
intro 5353
dne 5354
mp 5276 856 5355
intro 5356
gen 5357
mp 107 856 5358
intro 5359
dne 5360
intro 5361
intro 5362
gen 5363
gen 5364
gen 5365
mp 117 5272 5366
intro 5367
= 4312 1
spec 97 0 856
= 4391 1
subst 5371 5 1 856 4561
mp 5369 5370 5372
intro 5373
intro 5374
gen 5375
gen 5376
mp 102 5368 5377
intro 5378
= 1561 167
spec 91 51 856
= 1 6
subst 5382 167 500 4326 4530
subst 4310 500 167 5383 4307
mp 5380 5381 5384
intro 5385
gen 5386
mp 94 5379 5387
intro 5388
spec 86 1 856
spec 3 1 856
mp 3 5390 5391
intro 5392
gen 5393
mp 89 5389 5394
intro 5395
= 1543 1
spec 81 0 856
mp 5397 5398 4316
intro 5399
gen 5400
mp 84 5396 5401
intro 5402
+ 103 17
* 5404 5
= 5405 1
* 1 18
* 5 5404
= 5408 1
+ 713 61
+ 1481 1636
= 5411 1
+ 67 61
+ 139 1636
+ 139 1
= 5414 5415
spec 63 1 856
spec 62 5 5417
refl 5413
law 5419
subst 5416 61 56 5418 5420
+ 1 1636
= 5411 5422
spec 62 17 5417
refl 5410
law 5425
subst 5423 713 67 5424 5426
subst 5412 5413 74 5421 5427
* 5 104
+ 1481 56
= 5429 5430
spec 71 1 856
spec 70 17 5432
spec 5431 5 5433
subst 5409 5410 74 5428 5434
* 5404 1
* 1 5404
= 5436 5437
spec 63 18 856
spec 5438 1 5439
subst 5406 5407 74 5435 5440
gen 5441
gen 5442
gen 5443
mp 78 5403 5444
intro 5445
* 17 4541
* 17 167
+ 66 5448
= 5447 5449
imp 69 5450
all 5451
* 5 1543
* 5 0
+ 56 5454
= 5453 5455
ind 69
* 17 4312
= 5458 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5462 5463
* 17 0
= 1 5465
mul0 5
law 5467
refl 5454
law 5469
subst 5466 5454 0 5468 5470
refl 5461
law 5472
subst 5464 0 5454 5471 5473
= 1 5462
add0 56
law 5476
subst 5475 5461 56 5477 5473
subst 5460 5461 5455 5474 5478
= 5458 67
refl 5453
law 5481
subst 5480 1543 1 4316 5482
subst 5459 56 5455 5479 5483
mp 5456 5457 5484
* 103 4555
= 5486 1
* 17 9
s 18
* 103 5489
= 5490 1
+ 65 17
* 103 18
+ 5493 103
= 5494 1
+ 68 17
* 103 17
+ 5497 139
+ 5498 103
= 5499 1
+ 67 17
+ 66 5501
+ 139 103
+ 5497 5503
+ 5497 1
= 5504 5505
* 103 6
= 1 5507
mulS 17 1
law 5509
refl 5448
law 5511
subst 5508 5448 5501 5510 5512
refl 5502
law 5514
subst 5506 5501 5448 5513 5515
+ 5498 1
+ 5497 5415
= 5517 5518
* 118 103
+ 5520 5
+ 5521 1
+ 5520 8
= 5522 5523
all 5524
spec 23 66 856
spec 5525 67 5526
spec 5519 17 5527
subst 5500 5502 5449 5516 5528
= 5494 3581
refl 5492
law 5531
subst 5530 65 68 856 5532
subst 5495 5496 5449 5529 5533
mulS 17 8
law 5535
subst 5491 5492 5449 5534 5536
= 5486 4908
addS 5 1
law 5539
refl 5447
law 5541
subst 5538 4541 9 5540 5542
subst 5487 5488 5449 5537 5543
intro 5544
gen 5545
mp 5452 5485 5546
gen 5547
gen 5548
mp 72 5446 5549
intro 5550
* 5 167
= 5552 2900
imp 62 5553
all 5554
* 1 0
= 5556 48
ind 62
= 5454 1
* 0 5
= 1 5560
spec 49 1 856
refl 48
law 5563
subst 5561 48 0 5562 5564
mul0 1
law 5566
subst 5559 0 48 5565 5567
mp 5557 5558 5568
* 17 6
= 5570 1
+ 56 5
+ 66 17
= 5573 1
+ 61 5
* 6 17
= 1 5576
spec 59 1 856
spec 58 5 5578
refl 2900
law 5580
subst 5577 2900 5575 5579 5581
= 5573 42
refl 5572
law 5584
subst 5583 56 61 856 5585
subst 5574 5575 2900 5582 5586
mulS 5 1
law 5588
subst 5571 5572 2900 5587 5589
intro 5590
gen 5591
mp 5555 5569 5592
gen 5593
mp 64 5551 5594
intro 5595
* 6 167
+ 5552 167
= 5597 5598
imp 58 5599
all 5600
+ 5556 0
= 3060 5602
ind 58
= 3064 1
= 0 1
+ 5454 0
= 1 5607
add0 5556
law 5609
refl 5602
law 5611
subst 5608 5602 5556 5610 5612
= 1 5454
refl 5556
law 5615
subst 5614 5556 0 5567 5616
subst 5606 5556 5602 5613 5617
subst 5605 0 5602 5618 3068
mp 5603 5604 5619
* 150 6
= 5621 1
* 150 5
+ 5623 150
= 5624 1
+ 57 6
+ 66 5
+ 5627 150
= 5628 1
+ 57 5
s 5630
+ 5627 17
s 5632
= 5633 1
+ 5572 1
s 5635
+ 5573 5
s 5637
= 5638 1
+ 5572 167
+ 5573 6
= 5641 4543
= 1 5570
refl 5552
law 5644
subst 5643 5552 5572 5589 5645
refl 5640
law 5647
subst 5642 5572 5552 5646 5648
= 1 5641
addS 5572 1
law 5651
subst 5650 5640 5636 5652 5648
subst 5639 5640 5598 5649 5653
= 5633 167
+ 5627 1
+ 5463 5
= 5656 5657
+ 5497 5
+ 5659 1
+ 5505 5
= 5660 5661
all 5662
spec 29 56 856
spec 5663 1 5664
spec 5658 5 5665
refl 5631
law 5667
subst 5655 5630 5635 5666 5668
subst 5634 5636 5598 5654 5669
addS 57 5
law 5671
subst 5629 5631 5598 5670 5672
= 5624 4547
subst 5674 55 57 856 3211
subst 5625 5626 5598 5673 5675
mulS 6 1
law 5677
subst 5622 3209 5598 5676 5678
intro 5679
gen 5680
mp 5601 5620 5681
gen 5682
mp 60 5596 5683
intro 5684
* 51 167
= 5686 167
imp 53 5687
all 5688
* 51 0
= 5690 0
ind 53
mul0 51
law 5693
mp 5691 5692 5694
* 51 6
= 5696 1
+ 52 51
+ 205 51
= 5699 1
+ 52 0
s 5701
+ 205 0
s 5703
= 5704 1
s 52
= 206 167
refl 5706
law 5708
subst 5707 52 1 856 5709
= 5704 167
add0 52
law 5712
refl 5702
law 5714
subst 5711 5701 52 5713 5715
subst 5705 5706 167 5710 5716
addS 52 0
law 5718
subst 5700 5702 167 5717 5719
mulS 51 1
law 5721
subst 5697 5698 167 5720 5722
intro 5723
gen 5724
mp 5689 5695 5725
mp 54 5685 5726
intro 5727
* 0 167
= 5729 0
imp 49 5730
all 5731
* 0 0
= 5733 0
ind 49
mul0 0
law 5736
mp 5734 5735 5737
* 0 6
= 5739 1
+ 48 0
+ 5560 0
= 5742 1
add0 48
law 5744
subst 5743 48 0 856 5745
mulS 0 1
law 5747
subst 5740 5741 0 5746 5748
intro 5749
gen 5750
mp 5732 5738 5751
mp 50 5728 5752
intro 5753
= 104 25
imp 5755 2229
= 119 8
= 118 5
imp 5757 5758
all 5759
spec 40 17 856
spec 5760 5 5761
spec 5756 1 5762
= 126 1
= 4658 1
spec 14 5 4306
subst 5765 13 8 5766 856
subst 5764 42 8 5767 4701
mp 36 5763 5768
intro 5769
gen 5770
gen 5771
gen 5772
mp 47 5754 5773
intro 5774
+ 17 167
= 5776 4541
imp 5777 37
imp 38 5778
all 5779
= 4312 1543
imp 5781 95
ind 38
subst 5371 1543 1 4316 856
subst 1978 4312 1 5784 4564
intro 5785
mp 5782 5783 5786
= 4653 9
inj 25 8
law 5789
+ 103 6
= 5791 1
subst 5792 4541 9 5540 856
= 1 5791
addS 17 1
law 5795
refl 5776
law 5797
subst 5794 5776 4653 5796 5798
subst 4656 5776 9 5793 5799
mp 5788 5790 5800
mp 36 856 5801
intro 5802
intro 5803
gen 5804
mp 5780 5787 5805
gen 5806
gen 5807
mp 41 5775 5808
intro 5809
+ 103 18
= 5811 1
+ 5404 5
= 5813 1
+ 5180 1
+ 17 103
+ 5816 1
+ 17 104
= 5817 5818
spec 5158 17 5159
spec 5819 1 5820
= 5813 13
spec 4669 5 4670
refl 19
law 5824
subst 5822 18 5180 5823 5825
subst 5814 5815 31 5821 5826
= 1 5813
+ 5404 1
+ 103 25
= 5829 5830
= 5295 5201
all 5832
spec 23 17 856
spec 5833 5 5834
spec 5831 1 5835
subst 5828 19 20 5836 5825
subst 5812 19 31 5827 5837
gen 5838
gen 5839
gen 5840
mp 35 5810 5841
intro 5842
+ 17 13
+ 126 17
= 1 5845
spec 5833 1 5834
spec 5157 5 5847
refl 26
law 5849
subst 5846 26 5844 5848 5850
= 5811 104
refl 20
law 5853
subst 5852 8 13 4575 5854
subst 5812 5844 26 5851 5855
subst 5814 20 26 5856 5836
gen 5857
gen 5858
gen 5859
mp 30 5843 5860
intro 5861
+ 18 167
+ 17 4541
= 5863 5864
imp 21 5865
all 5866
+ 8 0
+ 5 1543
= 5868 5869
ind 21
+ 18 0
= 5872 1
= 18 25
= 1 4312
refl 1543
law 5876
subst 5875 1543 1 4316 5877
refl 8
law 5879
subst 5874 1 1543 5878 5880
add0 8
law 5882
subst 5873 8 5869 5881 5883
mp 5870 5871 5884
+ 5404 6
= 5886 1
s 19
s 5813
= 5889 1
s 20
s 5811
= 5892 1
+ 17 9
+ 103 5489
= 5895 104
= 1 4555
subst 5897 4541 9 5540 4622
refl 5894
law 5899
subst 5896 9 4541 5898 5900
= 1 5895
addS 17 8
law 5903
subst 5902 5894 5891 5904 5900
subst 5893 5894 5864 5901 5905
= 5889 167
refl 5888
law 5908
subst 5907 19 20 856 5909
subst 5890 5891 5864 5906 5910
addS 18 1
law 5912
subst 5887 5888 5864 5911 5913
intro 5914
gen 5915
mp 5867 5885 5916
gen 5917
gen 5918
mp 24 5862 5919
intro 5920
+ 167 5
= 4541 5922
imp 14 5923
all 5924
= 1543 2
ind 14
+ 0 5
= 1 5928
refl 2
law 5930
subst 5929 2 1 5391 5931
subst 5369 1 2 5932 4316
mp 5926 5927 5933
= 5489 1
s 13
+ 6 17
= 1 5937
spec 11 1 856
spec 10 5 5939
refl 5922
law 5941
subst 5938 5922 5936 5940 5942
= 5489 167
refl 9
law 5945
subst 5944 8 13 856 5946
subst 5935 5936 5922 5943 5947
subst 4556 9 5922 5948 5540
intro 5949
gen 5950
mp 5925 5934 5951
gen 5952
mp 16 5921 5953
intro 5954
+ 6 167
s 4541
= 5956 5957
imp 10 5958
all 5959
+ 167 0
= 5961 4311
ind 10
+ 6 0
= 5964 1
subst 4505 1 1543 5878 4530
add0 167
law 5967
subst 5965 167 4311 5966 5968
mp 5962 5963 5969
+ 150 6
= 5971 1
s 7
s 4557
= 5974 1
s 9
s 5489
= 5977 167
refl 5976
law 5979
subst 5978 9 4541 5898 5980
= 5974 167
refl 5973
law 5983
subst 5982 7 9 856 5984
subst 5975 5976 5957 5981 5985
addS 6 1
law 5987
subst 5972 5973 5957 5986 5988
intro 5989
gen 5990
mp 5960 5970 5991
gen 5992
mp 12 5955 5993
intro 5994
+ 0 167
= 5996 167
imp 3 5997
all 5998
+ 0 0
= 6000 0
ind 3
add0 0
law 6003
mp 6001 6002 6004
+ 0 6
= 6006 1
s 2
s 5928
= 6009 167
refl 6008
law 6011
subst 6010 2 1 856 6012
addS 0 1
law 6014
subst 6007 6008 167 6013 6015
intro 6016
gen 6017
mp 5999 6005 6018
mp 4 5995 6019"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n2) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n1))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((n4 * n2) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n2)) → False))))))) → (n2 = n1))))))) :=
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
