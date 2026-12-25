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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
v n6
* 15 10
v n2
* 17 4
+ 16 18
+ 19 2
v n5
* 21 10
v n3
* 23 4
+ 22 24
= 20 25
imp 26 6
all 27
imp 28 6
+ 15 2
= 30 21
imp 31 6
all 32
imp 33 6
+ 23 2
= 35 17
imp 36 6
all 37
imp 38 6
+ 0 2
= 40 0
imp 41 6
all 42
imp 43 6
imp 39 44
imp 34 45
imp 39 6
+ 17 2
= 48 23
imp 49 6
all 50
imp 51 6
imp 47 52
imp 34 53
imp 54 6
imp 46 55
imp 56 6
imp 34 6
imp 58 47
imp 47 29
imp 58 60
imp 61 6
imp 59 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
imp 29 67
imp 14 68
imp 9 69
all 70
all 71
all 72
all 73
all 74
all 75"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 0 1
imp 163 83
s 0
= 8 165
imp 166 83
all 167
imp 168 83
imp 164 169
all 170
imp 97 83
= 11 20
imp 173 83
all 174
imp 175 83
imp 172 176
all 177
all 178
imp 93 83
= 149 8
imp 181 83
all 182
imp 183 83
imp 180 184
imp 97 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 172 192
all 193
all 194
imp 184 83
imp 196 176
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 165 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
s 116
+ 242 0
= 243 101
imp 244 83
all 245
imp 246 83
= 210 20
imp 248 83
all 249
imp 250 83
s 135
+ 252 0
= 253 137
imp 254 83
all 255
imp 256 83
imp 97 257
imp 251 258
imp 247 259
all 260
all 261
all 262
all 263
+ 220 0
= 265 221
imp 266 83
all 267
imp 268 83
imp 269 83
imp 106 83
imp 270 271
* 220 8
* 20 116
+ 273 274
+ 275 0
* 221 8
* 101 116
+ 277 278
= 276 279
imp 280 83
all 281
imp 282 83
imp 271 283
imp 270 284
imp 285 83
imp 272 286
imp 287 83
= 5 1
imp 289 83
all 290
imp 291 83
imp 106 292
imp 269 293
= 28 101
imp 295 83
all 296
imp 297 83
imp 271 298
imp 269 299
imp 300 83
imp 294 301
imp 302 83
hyp
spec 86 1 304
intro 305
intro 306
mp 294 304 307
= 149 101
imp 309 83
all 310
imp 311 83
= 10 116
imp 313 83
all 314
imp 315 83
= 11 116
imp 317 83
all 318
imp 319 83
imp 316 320
imp 192 176
all 322
s 101
+ 324 0
= 325 8
imp 326 83
all 327
imp 328 83
imp 329 83
= 11 101
imp 331 83
all 332
imp 333 83
imp 330 334
spec 198 8 304
spec 335 0 336
s 21
+ 338 0
= 339 21
imp 340 83
all 341
imp 342 83
spec 161 11 304
+ 9 148
+ 345 0
= 346 21
imp 347 83
all 348
imp 349 83
= 339 345
imp 351 83
all 352
imp 353 83
s 202
+ 355 0
+ 148 324
= 356 357
imp 358 83
all 359
imp 360 83
+ 357 0
= 362 8
imp 363 83
all 364
imp 365 83
= 356 8
imp 367 83
all 368
imp 369 83
imp 366 370
imp 361 371
s 224
+ 373 0
= 374 20
imp 375 83
all 376
imp 377 83
= 374 8
imp 379 83
all 380
imp 381 83
imp 97 382
imp 378 383
all 384
+ 165 9
spec 114 12 304
spec 385 386 387
spec 372 11 388
+ 12 54
= 390 386
spec 352 54 304
+ 338 54
= 393 0
* 54 8
s 54
+ 395 396
+ 55 397
= 0 345
= 345 0
* 1 8
+ 401 54
+ 55 402
+ 395 54
+ 51 404
+ 403 405
+ 402 404
= 407 397
+ 54 1
= 409 54
+ 213 54
* 54 20
+ 412 54
+ 411 413
+ 412 396
= 414 415
+ 55 411
+ 51 413
+ 417 418
+ 55 415
= 419 420
imp 416 421
imp 410 422
* 1 101
+ 424 54
* 54 101
+ 426 54
+ 425 427
= 428 8
+ 55 425
+ 51 427
+ 430 431
+ 55 8
= 432 433
imp 429 434
imp 410 435
all 436
= 409 20
* 1 116
+ 439 54
* 54 116
+ 441 54
+ 440 442
= 443 8
+ 55 440
+ 51 442
+ 445 446
= 447 231
imp 444 448
imp 438 449
all 450
all 451
* 1 221
+ 453 54
+ 454 101
= 455 8
+ 55 454
+ 51 101
+ 457 458
= 459 231
imp 456 460
imp 438 461
all 462
all 463
all 464
+ 55 116
+ 466 458
= 467 231
imp 225 468
imp 438 469
all 470
all 471
all 472
all 473
+ 54 221
= 475 20
+ 466 229
= 477 231
imp 225 478
imp 476 479
all 480
all 481
all 482
all 483
all 484
spec 240 54 304
spec 485 1 486
spec 474 402 487
spec 465 404 488
spec 452 54 489
spec 437 397 490
spec 423 0 491
spec 3 54 304
mp 410 492 493
+ 54 54
= 495 396
+ 1 54
= 497 54
+ 51 54
+ 55 54
+ 499 500
+ 55 396
= 501 502
imp 496 503
imp 498 504
= 495 8
= 501 433
imp 506 507
imp 498 508
all 509
= 497 20
= 501 231
imp 506 512
imp 511 513
all 514
all 515
+ 54 101
= 517 8
+ 55 101
+ 499 519
= 520 231
imp 518 521
imp 511 522
all 523
all 524
all 525
+ 51 116
+ 527 519
= 528 231
imp 225 529
imp 511 530
all 531
all 532
all 533
all 534
+ 1 221
= 536 20
+ 527 229
= 538 231
imp 225 539
imp 537 540
all 541
all 542
all 543
all 544
all 545
spec 240 1 304
spec 546 54 547
spec 535 54 548
spec 526 54 549
spec 516 54 550
spec 510 396 551
spec 505 8 552
spec 6 54 304
mp 498 553 554
= 495 0
s 409
= 557 165
refl 557
law 559
subst 558 409 54 493 560
addS 54 1
law 562
subst 556 557 396 561 563
mp 496 555 564
mp 408 494 565
= 9 405
= 165 403
+ 395 411
= 9 569
= 148 0
+ 569 0
= 345 572
imp 571 573
imp 570 574
= 148 8
= 324 0
= 357 11
imp 577 578
imp 576 579
all 580
= 324 8
+ 324 20
= 583 11
imp 201 584
imp 582 585
all 586
all 587
spec 208 165 304
spec 588 9 589
spec 581 403 590
spec 575 405 591
= 9 0
+ 54 8
= 594 0
+ 51 402
+ 401 1
+ 55 597
+ 596 598
+ 402 597
= 600 402
+ 213 1
+ 411 602
= 603 411
+ 51 411
+ 55 602
+ 605 606
= 607 417
imp 604 608
imp 498 609
+ 424 1
+ 425 611
= 612 8
+ 51 425
+ 55 611
+ 614 615
= 616 433
imp 613 617
imp 498 618
all 619
+ 439 1
+ 440 621
= 622 8
+ 51 440
+ 55 621
+ 624 625
= 626 231
imp 623 627
imp 511 628
all 629
all 630
+ 51 454
+ 632 519
= 633 231
imp 456 634
imp 511 635
all 636
all 637
all 638
spec 535 402 548
spec 639 597 640
spec 631 54 641
spec 620 402 642
spec 610 0 643
mp 498 644 554
+ 1 1
= 646 1
+ 51 1
+ 499 648
= 649 499
imp 410 650
imp 647 651
= 409 8
+ 51 8
= 649 654
imp 653 655
imp 647 656
all 657
= 646 20
= 649 231
imp 653 660
imp 659 661
all 662
all 663
+ 499 458
= 665 231
imp 518 666
imp 659 667
all 668
all 669
all 670
+ 527 458
= 672 231
imp 225 673
imp 659 674
all 675
all 676
all 677
all 678
spec 546 1 547
spec 679 54 680
spec 671 1 681
spec 664 1 682
spec 658 54 683
spec 652 8 684
spec 3 1 304
mp 647 685 686
mp 410 687 493
mp 601 645 688
= 0 598
= 54 596
+ 401 411
= 54 692
+ 692 0
= 594 694
imp 93 695
imp 693 696
= 54 8
+ 54 20
= 699 11
imp 201 700
imp 698 701
all 702
all 703
spec 208 54 304
spec 704 0 705
spec 703 596 706
spec 697 598 707
= 54 402
= 54 0
+ 401 0
= 54 711
imp 710 712
spec 218 0 304
spec 217 54 714
spec 713 402 715
= 54 54
= 54 214
imp 710 718
+ 424 0
= 8 720
imp 93 721
all 722
spec 218 8 304
spec 723 54 724
spec 719 54 725
refl 54
law 727
mp 717 726 728
mp 709 716 729
mp 691 708 730
+ 395 602
= 0 732
= 732 0
add0 0
law 735
+ 0 597
+ 8 602
= 738 11
= 602 0
add0 1
law 741
= 602 2
spec 52 8 304
refl 597
law 745
subst 743 401 1 744 746
subst 740 646 1 742 747
refl 737
law 749
subst 739 597 1 748 750
+ 0 602
= 732 752
spec 56 0 304
refl 598
law 755
subst 753 55 0 754 756
subst 734 737 2 751 757
subst 734 2 0 736 758
subst 733 598 0 759 756
mp 690 731 760
subst 595 599 403 689 761
spec 211 0 304
subst 593 210 403 762 763
mp 568 592 764
= 699 0
+ 395 1
+ 51 767
+ 596 768
+ 402 767
= 770 404
+ 412 1
+ 411 772
= 773 413
+ 51 772
+ 605 775
= 776 418
imp 774 777
imp 647 778
+ 426 1
+ 425 780
= 781 8
+ 51 780
+ 614 783
= 784 654
imp 782 785
imp 647 786
all 787
+ 441 1
+ 440 789
= 790 8
+ 51 789
+ 624 792
= 793 231
imp 791 794
imp 659 795
all 796
all 797
+ 632 458
= 799 231
imp 456 800
imp 659 801
all 802
all 803
all 804
spec 679 402 680
spec 805 767 806
spec 798 1 807
spec 788 404 808
spec 779 0 809
mp 647 810 686
+ 55 1
+ 499 812
= 813 500
imp 410 814
imp 498 815
= 813 433
imp 653 817
imp 498 818
all 819
= 813 231
imp 653 821
imp 511 822
all 823
all 824
spec 526 1 549
spec 825 54 826
spec 820 54 827
spec 816 8 828
mp 498 829 554
mp 410 830 493
mp 771 811 831
= 8 768
= 699 694
imp 201 834
imp 693 835
= 101 0
= 517 11
imp 837 838
imp 698 839
all 840
spec 704 8 705
spec 841 596 842
spec 836 768 843
mp 691 844 730
+ 401 772
= 0 846
= 846 0
+ 1 8
spec 6 8 304
+ 1 767
+ 1 772
= 852 5
= 772 0
+ 8 1
add0 8
law 856
= 772 2
spec 56 8 304
refl 767
law 860
subst 858 395 8 859 861
subst 854 855 8 857 862
refl 851
law 864
subst 853 767 8 863 865
+ 0 772
= 846 867
spec 52 0 304
refl 768
law 870
subst 868 51 1 869 871
subst 848 851 849 866 872
subst 848 849 8 850 873
subst 847 768 8 874 871
mp 833 845 875
subst 766 769 405 832 876
spec 211 8 304
subst 571 594 405 877 878
mp 567 765 879
subst 400 406 398 566 880
refl 386
law 882
subst 399 386 398 881 883
+ 55 404
+ 885 596
+ 404 402
= 887 397
+ 413 411
= 889 415
+ 55 413
+ 891 605
= 892 420
imp 890 893
imp 410 894
+ 427 425
= 896 8
+ 55 427
+ 898 614
= 899 433
imp 897 900
imp 410 901
all 902
+ 442 440
= 904 8
+ 55 442
+ 906 624
= 907 231
imp 905 908
imp 438 909
all 910
all 911
* 54 221
+ 913 54
+ 914 101
= 915 8
+ 55 914
+ 917 458
= 918 231
imp 916 919
imp 438 920
all 921
all 922
all 923
spec 474 404 487
spec 924 402 925
spec 912 54 926
spec 903 397 927
spec 895 0 928
mp 410 929 493
+ 500 499
= 931 502
imp 496 932
imp 410 933
= 931 433
imp 506 935
imp 410 936
all 937
= 931 231
imp 506 939
imp 438 940
all 941
all 942
+ 500 458
= 944 231
imp 518 945
imp 438 946
all 947
all 948
all 949
spec 474 54 487
spec 950 54 951
spec 943 54 952
spec 938 396 953
spec 934 8 954
mp 410 955 493
mp 496 956 564
mp 888 930 957
= 12 885
+ 395 413
= 338 960
+ 960 0
= 393 962
imp 710 963
imp 961 964
= 355 8
+ 355 54
= 967 11
imp 710 968
imp 966 969
all 970
= 373 8
+ 373 20
= 973 11
imp 201 974
imp 972 975
all 976
all 977
spec 208 12 304
spec 978 54 979
spec 971 885 980
spec 965 596 981
= 338 0
+ 54 11
+ 54 21
= 985 0
+ 55 767
+ 596 987
+ 55 772
+ 605 989
= 990 891
imp 774 991
imp 498 992
+ 55 780
+ 614 994
= 995 433
imp 782 996
imp 498 997
all 998
+ 55 789
+ 624 1000
= 1001 231
imp 791 1002
imp 511 1003
all 1004
all 1005
spec 639 767 640
spec 1006 54 1007
spec 999 404 1008
spec 993 0 1009
mp 498 1010 554
mp 771 1011 831
= 11 987
= 21 0
= 985 694
imp 1014 1015
imp 693 1016
= 202 0
+ 54 202
= 1019 11
imp 1018 1020
imp 698 1021
all 1022
spec 704 11 705
spec 1023 596 1024
spec 1017 987 1025
mp 691 1026 730
+ 768 598
+ 767 597
= 1029 767
+ 772 602
= 1031 772
+ 775 606
= 1033 989
imp 1032 1034
imp 498 1035
+ 780 611
= 1037 8
+ 783 615
= 1039 433
imp 1038 1040
imp 498 1041
all 1042
+ 789 621
= 1044 8
+ 792 625
= 1046 231
imp 1045 1047
imp 511 1048
all 1049
all 1050
+ 913 1
+ 1052 101
= 1053 8
+ 51 1052
+ 1055 519
= 1056 231
imp 1054 1057
imp 511 1058
all 1059
all 1060
all 1061
spec 535 767 548
spec 1062 597 1063
spec 1051 54 1064
spec 1043 767 1065
spec 1036 0 1066
mp 498 1067 554
+ 812 648
= 1069 812
imp 647 1070
imp 410 1071
= 646 8
= 1069 433
imp 1073 1074
imp 410 1075
all 1076
= 1069 231
imp 1073 1078
imp 438 1079
all 1080
all 1081
+ 1 101
= 1083 8
+ 812 458
= 1085 231
imp 1084 1086
imp 438 1087
all 1088
all 1089
all 1090
spec 474 1 487
spec 1091 1 1092
spec 1082 54 1093
spec 1077 1 1094
spec 1072 8 1095
mp 410 1096 493
mp 647 1097 686
mp 1030 1068 1098
= 20 846
+ 846 0
= 21 1101
imp 93 1102
imp 1100 1103
= 116 8
= 122 11
imp 201 1106
imp 1105 1107
all 1108
all 1109
spec 208 8 304
spec 1110 0 1111
spec 206 768 1112
spec 1104 598 1113
mp 833 1114 875
mp 690 1115 760
subst 1014 1028 987 1099 1116
mp 1013 1027 1117
subst 986 988 885 1012 1118
spec 211 11 304
subst 983 984 885 1119 1120
mp 959 982 1121
mp 691 1122 730
subst 394 886 398 958 1123
subst 394 398 386 884 1124
mp 391 392 1125
intro 1126
mp 354 389 1127
= 362 124
imp 1129 83
all 1130
imp 1131 83
imp 329 1132
imp 312 1133
= 325 116
imp 1135 83
all 1136
imp 1137 83
+ 583 0
+ 116 8
= 1139 1140
imp 1141 83
all 1142
imp 1143 83
imp 97 1144
imp 1138 1145
all 1146
+ 242 20
+ 1148 0
= 1149 124
imp 1150 83
all 1151
imp 1152 83
imp 97 1153
imp 247 1154
all 1155
all 1156
spec 133 165 304
spec 1157 8 1158
spec 1147 9 1159
spec 1134 0 1160
mp 192 1161 304
mp 184 1162 304
mp 350 1128 1163
mp 343 344 1164
intro 1165
mp 196 337 1166
intro 1167
gen 1168
gen 1169
spec 323 20 1170
spec 321 8 1171
mp 312 1172 304
intro 1173
= 117 8
imp 1175 83
all 1176
imp 1177 83
imp 1178 83
imp 1179 316
spec 194 20 304
spec 1180 8 1181
mp 271 1182 304
mp 312 1174 1183
intro 1184
intro 1185
mp 300 308 1186
intro 1187
mp 303 304 1188
s 221
+ 1190 0
= 1191 220
imp 1192 83
all 1193
imp 1194 83
s 277
+ 1196 0
= 1197 273
imp 1198 83
all 1199
imp 1200 83
+ 278 0
= 1202 274
imp 1203 83
all 1204
imp 1205 83
* 101 221
+ 8 1207
+ 1208 0
* 220 20
* 116 221
+ 1210 1211
= 1209 1212
imp 1213 83
all 1214
imp 1215 83
s 1210
+ 1217 0
= 1218 8
imp 1219 83
all 1220
imp 1221 83
+ 1211 0
= 1223 1207
imp 1224 83
all 1225
imp 1226 83
imp 1227 83
imp 1222 1228
imp 1216 1229
+ 8 20
+ 1231 0
v n7
* 1233 101
* 221 220
+ 1234 1235
= 1232 1236
imp 1237 83
all 1238
imp 1239 83
s 1234
+ 1241 0
= 1242 8
imp 1243 83
all 1244
imp 1245 83
+ 1235 0
= 1247 20
imp 1248 83
all 1249
imp 1250 83
imp 1251 83
imp 1246 1252
imp 1240 1253
all 1254
* 8 101
* 220 1233
+ 101 1257
= 1232 1258
imp 1259 83
all 1260
imp 1261 83
+ 1257 0
= 1263 20
imp 1264 83
all 1265
imp 1266 83
imp 1267 83
imp 329 1268
imp 1262 1269
all 1270
all 1271
* 116 0
+ 101 116
= 1232 1274
imp 1275 83
all 1276
imp 1277 83
= 117 20
imp 1279 83
all 1280
imp 1281 83
imp 1282 83
imp 329 1283
imp 1278 1284
all 1285
all 1286
all 1287
* 20 101
+ 1274 8
+ 1290 20
s 1291
+ 1292 0
= 1293 1291
imp 1294 83
all 1295
imp 1296 83
+ 20 101
+ 1298 0
+ 1299 8
spec 161 1300 304
+ 1231 324
+ 1302 116
+ 1303 0
= 1304 1291
imp 1305 83
all 1306
imp 1307 83
= 1293 1303
imp 1309 83
all 1310
imp 1311 83
+ 116 221
+ 1313 20
+ 1314 101
s 1315
+ 1316 0
+ 1298 242
+ 1318 221
= 1317 1319
imp 1320 83
all 1321
imp 1322 83
+ 1319 0
= 1324 8
imp 1325 83
all 1326
imp 1327 83
= 1317 8
imp 1329 83
all 1330
imp 1331 83
imp 1328 1332
imp 1323 1333
+ 221 220
+ 1335 101
+ 1336 116
s 1337
+ 1338 0
= 1339 20
imp 1340 83
all 1341
imp 1342 83
= 1339 8
imp 1344 83
all 1345
imp 1346 83
imp 97 1347
imp 1343 1348
all 1349
+ 16 148
+ 1351 101
s 1300
spec 114 1353 304
spec 1350 1352 1354
spec 1334 1300 1355
+ 1353 1
= 1357 1352
spec 1310 1 304
+ 1292 1
= 1360 0
+ 412 427
+ 395 1362
+ 55 1363
= 0 1303
= 1303 0
+ 412 425
+ 395 1367
+ 55 1368
+ 213 780
+ 401 1370
+ 51 1371
+ 1369 1372
+ 1368 1371
= 1374 1363
+ 426 440
+ 412 1376
+ 424 789
+ 213 1378
+ 1377 1379
+ 426 442
+ 412 1381
= 1380 1382
+ 55 1377
+ 51 1379
+ 1384 1385
+ 55 1382
= 1386 1387
imp 1383 1388
imp 410 1389
+ 441 454
+ 426 1391
+ 439 1052
+ 424 1393
+ 1392 1394
= 1395 8
+ 55 1392
+ 51 1394
+ 1397 1398
= 1399 433
imp 1396 1400
imp 410 1401
all 1402
* 1 220
+ 1404 54
+ 913 1405
+ 441 1406
* 54 220
+ 1408 1
+ 453 1409
+ 439 1410
+ 1407 1411
= 1412 8
+ 55 1407
+ 51 1411
+ 1414 1415
= 1416 231
imp 1413 1417
imp 438 1418
all 1419
all 1420
* 1 1233
+ 1422 54
+ 1408 1423
+ 913 1424
+ 1425 101
= 1426 8
+ 55 1425
+ 1428 458
= 1429 231
imp 1427 1430
imp 438 1431
all 1432
all 1433
all 1434
spec 474 1368 487
spec 1435 1371 1436
spec 1421 54 1437
spec 1403 1363 1438
spec 1390 0 1439
mp 410 1440 493
+ 1367 1370
= 1442 1362
+ 1376 1378
= 1444 1381
+ 55 1376
+ 51 1378
+ 1446 1447
+ 55 1381
= 1448 1449
imp 1445 1450
imp 410 1451
+ 1391 1393
= 1453 8
+ 55 1391
+ 51 1393
+ 1455 1456
= 1457 433
imp 1454 1458
imp 410 1459
all 1460
+ 1406 1410
= 1462 8
+ 55 1406
+ 51 1410
+ 1464 1465
= 1466 231
imp 1463 1467
imp 438 1468
all 1469
all 1470
+ 1424 101
= 1472 8
+ 55 1424
+ 1474 458
= 1475 231
imp 1473 1476
imp 438 1477
all 1478
all 1479
all 1480
spec 474 1367 487
spec 1481 1370 1482
spec 1471 54 1483
spec 1461 1362 1484
spec 1452 8 1485
mp 410 1486 493
= 781 427
= 790 442
+ 445 792
= 1490 906
imp 1489 1491
imp 410 1492
+ 454 1052
= 1494 8
+ 457 1055
= 1496 433
imp 1495 1497
imp 410 1498
all 1499
+ 1405 1409
= 1501 8
+ 55 1405
+ 51 1409
+ 1503 1504
= 1505 231
imp 1502 1506
imp 438 1507
all 1508
all 1509
+ 1423 101
= 1511 8
+ 55 1423
+ 1513 458
= 1514 231
imp 1512 1515
imp 438 1516
all 1517
all 1518
all 1519
spec 474 425 487
spec 1520 780 1521
spec 1510 54 1522
spec 1500 427 1523
spec 1493 20 1524
mp 410 1525 493
spec 816 101 828
mp 498 1527 554
mp 410 1528 493
mp 1488 1526 1529
mp 1443 1487 1530
mp 1375 1441 1531
= 101 1372
= 1351 1369
+ 395 1377
= 1302 1535
= 116 0
+ 1535 0
= 1303 1538
imp 1537 1539
imp 1536 1540
= 1318 8
= 221 0
= 1319 11
imp 1543 1544
imp 1542 1545
all 1546
+ 1274 1190
= 1548 8
+ 1548 20
= 1550 11
imp 201 1551
imp 1549 1552
all 1553
all 1554
spec 208 1351 304
spec 1555 101 1556
spec 1547 1369 1557
spec 1541 1372 1558
= 1302 0
+ 213 611
+ 395 1561
+ 55 1562
+ 401 1367
+ 51 1564
+ 1563 1565
+ 1562 1564
= 1567 1368
+ 424 621
+ 412 1569
+ 213 1376
+ 1570 1571
= 1572 1377
+ 55 1570
+ 51 1571
+ 1574 1575
= 1576 1384
imp 1573 1577
imp 410 1578
+ 453 1
+ 439 1580
+ 426 1581
+ 424 1391
+ 1582 1583
= 1584 8
+ 55 1582
+ 51 1583
+ 1586 1587
= 1588 433
imp 1585 1589
imp 410 1590
all 1591
+ 1404 1
+ 453 1593
+ 441 1594
+ 439 1406
+ 1595 1596
= 1597 8
+ 55 1595
+ 51 1596
+ 1599 1600
= 1601 231
imp 1598 1602
imp 438 1603
all 1604
all 1605
+ 1422 1
+ 1404 1607
+ 913 1608
+ 1609 101
= 1610 8
+ 55 1609
+ 1612 458
= 1613 231
imp 1611 1614
imp 438 1615
all 1616
all 1617
all 1618
spec 474 1562 487
spec 1619 1564 1620
spec 1606 54 1621
spec 1592 1368 1622
spec 1579 0 1623
mp 410 1624 493
+ 1561 1367
= 1626 1367
+ 1569 1376
= 1628 1376
+ 55 1569
+ 51 1376
+ 1630 1631
= 1632 1446
imp 1629 1633
imp 410 1634
+ 1581 1391
= 1636 8
+ 55 1581
+ 51 1391
+ 1638 1639
= 1640 433
imp 1637 1641
imp 410 1642
all 1643
+ 1594 1406
= 1645 8
+ 55 1594
+ 51 1406
+ 1647 1648
= 1649 231
imp 1646 1650
imp 438 1651
all 1652
all 1653
+ 1608 101
= 1655 8
+ 55 1608
+ 1657 458
= 1658 231
imp 1656 1659
imp 438 1660
all 1661
all 1662
all 1663
spec 474 1561 487
spec 1664 1367 1665
spec 1654 54 1666
spec 1644 1367 1667
spec 1635 8 1668
mp 410 1669 493
+ 611 425
= 1671 425
+ 621 440
= 1673 440
+ 51 621
+ 1675 445
= 1676 445
imp 1674 1677
imp 498 1678
+ 1580 454
= 1680 8
+ 51 1580
+ 1682 457
= 1683 433
imp 1681 1684
imp 498 1685
all 1686
+ 1593 1405
= 1688 8
+ 51 1593
+ 1690 1503
= 1691 231
imp 1689 1692
imp 511 1693
all 1694
all 1695
+ 1607 101
= 1697 8
+ 51 1607
+ 1699 519
= 1700 231
imp 1698 1701
imp 511 1702
all 1703
all 1704
all 1705
spec 535 611 548
spec 1706 425 1707
spec 1696 54 1708
spec 1687 425 1709
spec 1679 20 1710
mp 498 1711 554
+ 648 499
= 1713 499
imp 498 1714
imp 647 1715
= 497 8
= 1713 654
imp 1717 1718
imp 647 1719
all 1720
= 1713 231
imp 1717 1722
imp 659 1723
all 1724
all 1725
+ 648 458
= 1727 231
imp 1084 1728
imp 659 1729
all 1730
all 1731
all 1732
spec 679 1 680
spec 1733 54 1734
spec 1726 1 1735
spec 1721 54 1736
spec 1716 101 1737
mp 647 1738 686
mp 498 1739 554
mp 1672 1712 1740
mp 1627 1670 1741
mp 1568 1625 1742
= 148 1565
= 16 1563
+ 395 1570
= 1231 1746
+ 1746 0
= 1302 1748
imp 577 1749
imp 1747 1750
= 1298 8
= 242 0
= 1318 11
imp 1753 1754
imp 1752 1755
all 1756
= 1274 8
+ 1274 20
= 1759 11
imp 201 1760
imp 1758 1761
all 1762
all 1763
spec 208 16 304
spec 1764 148 1765
spec 1757 1563 1766
spec 1751 1565 1767
= 1231 0
+ 401 1561
+ 55 1770
+ 51 1562
+ 1771 1772
+ 1770 1562
= 1774 1562
+ 213 1569
+ 1776 1570
= 1777 1570
+ 55 1776
+ 51 1570
+ 1779 1780
= 1781 1574
imp 1778 1782
imp 410 1783
+ 424 1581
+ 1785 1582
= 1786 8
+ 55 1785
+ 51 1582
+ 1788 1789
= 1790 433
imp 1787 1791
imp 410 1792
all 1793
+ 439 1594
+ 1795 1595
= 1796 8
+ 55 1795
+ 51 1595
+ 1798 1799
= 1800 231
imp 1797 1801
imp 438 1802
all 1803
all 1804
+ 453 1608
+ 1806 101
= 1807 8
+ 55 1806
+ 1809 458
= 1810 231
imp 1808 1811
imp 438 1812
all 1813
all 1814
all 1815
spec 474 1770 487
spec 1816 1562 1817
spec 1805 54 1818
spec 1794 1562 1819
spec 1784 0 1820
mp 410 1821 493
+ 1561 1561
= 1823 1561
+ 1569 1569
= 1825 1569
+ 51 1569
+ 1827 1630
= 1828 1630
imp 1826 1829
imp 498 1830
+ 1581 1581
= 1832 8
+ 51 1581
+ 1834 1638
= 1835 433
imp 1833 1836
imp 498 1837
all 1838
+ 1594 1594
= 1840 8
+ 51 1594
+ 1842 1647
= 1843 231
imp 1841 1844
imp 511 1845
all 1846
all 1847
+ 51 1608
+ 1849 519
= 1850 231
imp 1656 1851
imp 511 1852
all 1853
all 1854
all 1855
spec 535 1561 548
spec 1856 1561 1857
spec 1848 54 1858
spec 1839 1561 1859
spec 1831 8 1860
mp 498 1861 554
+ 611 611
= 1863 611
+ 621 621
= 1865 621
+ 1675 1675
= 1867 1675
imp 1866 1868
imp 647 1869
+ 1580 1580
= 1871 8
+ 1682 1682
= 1873 654
imp 1872 1874
imp 647 1875
all 1876
+ 1593 1593
= 1878 8
+ 1690 1690
= 1880 231
imp 1879 1881
imp 659 1882
all 1883
all 1884
+ 1699 458
= 1886 231
imp 1698 1887
imp 659 1888
all 1889
all 1890
all 1891
spec 679 611 680
spec 1892 611 1893
spec 1885 1 1894
spec 1877 611 1895
spec 1870 20 1896
mp 647 1897 686
+ 648 648
= 1899 648
imp 647 1900
imp 647 1901
= 1899 654
imp 1073 1903
imp 647 1904
all 1905
= 1899 231
imp 1073 1907
imp 659 1908
all 1909
all 1910
spec 1733 1 1734
spec 1911 1 1912
spec 1906 1 1913
spec 1902 101 1914
mp 647 1915 686
mp 647 1916 686
mp 1864 1898 1917
mp 1824 1862 1918
mp 1775 1822 1919
= 8 1772
= 0 1771
+ 395 1776
= 8 1923
+ 1923 0
= 1231 1925
imp 201 1926
imp 1924 1927
= 1298 11
imp 837 1929
imp 40 1930
all 1931
spec 208 0 304
spec 207 8 1933
spec 1932 1771 1934
spec 1928 1772 1935
= 0 1923
= 1923 0
+ 0 1770
+ 8 1776
= 1940 11
= 1776 0
+ 1 1561
+ 1 1569
= 1944 5
= 1569 0
+ 1 611
+ 1 621
= 1948 5
= 621 0
= 621 2
spec 52 101 304
refl 611
law 1953
subst 1951 424 1 1952 1954
subst 1950 646 1 742 1955
refl 1947
law 1957
subst 1949 611 1 1956 1958
+ 0 621
= 1569 1960
spec 52 20 304
refl 1561
law 1963
subst 1961 213 1 1962 1964
subst 1946 1947 646 1959 1965
subst 1946 646 1 742 1966
refl 1943
law 1968
subst 1945 1561 1 1967 1969
+ 0 1569
= 1776 1971
refl 1770
law 1973
subst 1972 401 1 744 1974
subst 1942 1943 646 1970 1975
subst 1942 646 1 742 1976
refl 1939
law 1978
subst 1941 1770 1 1977 1979
+ 0 1776
= 1923 1981
refl 1771
law 1983
subst 1982 55 0 754 1984
subst 1938 1939 2 1980 1985
subst 1938 2 0 736 1986
subst 1937 1771 0 1987 1984
mp 1922 1936 1988
+ 401 1570
= 0 1990
= 1990 0
+ 1 1562
+ 1 1570
= 1994 5
= 1570 0
+ 8 1561
+ 20 1569
= 1998 28
refl 1997
law 2000
subst 1999 1561 1 1967 2001
= 1570 1971
refl 1562
law 2004
subst 2003 395 8 859 2005
subst 1996 1997 855 2002 2006
subst 1996 855 8 857 2007
refl 1993
law 2009
subst 1995 1562 8 2008 2010
+ 0 1570
= 1990 2012
refl 1772
law 2014
subst 2013 51 1 869 2015
subst 1992 1993 849 2011 2016
subst 1992 849 8 850 2017
subst 1991 1772 8 2018 2015
mp 1921 1989 2019
subst 1769 1773 1563 1920 2020
mp 1745 1768 2021
= 517 0
+ 213 425
+ 401 2024
+ 51 2025
+ 412 611
+ 401 2027
+ 51 2028
+ 2026 2029
+ 2025 2028
= 2031 1564
+ 424 440
+ 213 2033
+ 426 621
+ 213 2035
+ 2034 2036
= 2037 1571
+ 51 2034
+ 51 2036
+ 2039 2040
= 2041 1575
imp 2038 2042
imp 647 2043
+ 439 454
+ 424 2045
+ 441 1580
+ 424 2047
+ 2046 2048
= 2049 8
+ 51 2046
+ 51 2048
+ 2051 2052
= 2053 654
imp 2050 2054
imp 647 2055
all 2056
+ 453 1405
+ 439 2058
+ 913 1593
+ 439 2060
+ 2059 2061
= 2062 8
+ 51 2059
+ 51 2061
+ 2064 2065
= 2066 231
imp 2063 2067
imp 659 2068
all 2069
all 2070
+ 1404 1423
+ 453 2072
+ 2073 101
= 2074 8
+ 51 2073
+ 2076 458
= 2077 231
imp 2075 2078
imp 659 2079
all 2080
all 2081
all 2082
spec 679 2025 680
spec 2083 2028 2084
spec 2071 1 2085
spec 2057 1564 2086
spec 2044 0 2087
mp 647 2088 686
+ 2024 2027
= 2090 1367
+ 2033 2035
= 2092 1376
+ 51 2033
+ 51 2035
+ 2094 2095
= 2096 1631
imp 2093 2097
imp 647 2098
+ 2045 2047
= 2100 8
+ 51 2045
+ 51 2047
+ 2102 2103
= 2104 654
imp 2101 2105
imp 647 2106
all 2107
+ 2058 2060
= 2109 8
+ 51 2058
+ 51 2060
+ 2111 2112
= 2113 231
imp 2110 2114
imp 659 2115
all 2116
all 2117
+ 2072 101
= 2119 8
+ 51 2072
+ 2121 458
= 2122 231
imp 2120 2123
imp 659 2124
all 2125
all 2126
all 2127
spec 679 2024 680
spec 2128 2027 2129
spec 2118 1 2130
spec 2108 1367 2131
spec 2099 8 2132
mp 647 2133 686
= 612 425
= 622 440
= 626 445
imp 2136 2137
imp 498 2138
+ 454 1580
= 2140 8
+ 55 1580
+ 632 2142
= 2143 433
imp 2141 2144
imp 498 2145
all 2146
+ 1405 1593
= 2148 8
+ 51 1405
+ 55 1593
+ 2150 2151
= 2152 231
imp 2149 2153
imp 511 2154
all 2155
all 2156
+ 51 1423
+ 2158 519
= 2159 231
imp 1512 2160
imp 511 2161
all 2162
all 2163
all 2164
spec 535 425 548
spec 2165 611 2166
spec 2157 54 2167
spec 2147 425 2168
spec 2139 20 2169
mp 498 2170 554
spec 652 101 684
mp 647 2172 686
mp 410 2173 493
mp 2135 2171 2174
mp 2091 2134 2175
mp 2032 2089 2176
= 20 2029
= 54 2026
+ 401 2034
= 54 2180
+ 2180 0
= 517 2182
imp 837 2183
imp 2181 2184
+ 54 116
= 2186 11
imp 1537 2187
imp 698 2188
all 2189
spec 704 20 705
spec 2190 2026 2191
spec 2185 2029 2192
= 54 2025
spec 713 2025 715
= 54 2024
spec 719 2024 725
= 54 425
= 54 720
imp 710 2199
+ 439 0
= 8 2201
imp 93 2202
all 2203
spec 218 20 304
spec 2204 54 2205
spec 2200 425 2206
= 54 2201
imp 710 2208
+ 453 0
= 8 2210
imp 93 2211
all 2212
spec 218 101 304
spec 2213 54 2214
spec 2209 54 2215
mp 717 2216 728
mp 2198 2207 2217
mp 2196 2197 2218
mp 2194 2195 2219
mp 2179 2193 2220
+ 401 2036
= 0 2222
= 2222 0
+ 1 20
spec 6 20 304
+ 1 2028
+ 1 2036
= 2228 5
= 2036 0
+ 1 2027
+ 1 2035
= 2232 5
= 2035 0
+ 20 1
add0 20
law 2236
+ 20 611
+ 101 621
= 2239 102
refl 2238
law 2241
subst 2240 611 1 1956 2242
= 2035 1960
spec 56 20 304
refl 2027
law 2246
subst 2244 412 20 2245 2247
subst 2234 2238 2235 2243 2248
subst 2234 2235 20 2237 2249
refl 2231
law 2251
subst 2233 2027 20 2250 2252
+ 0 2035
= 2036 2254
refl 2028
law 2256
subst 2255 401 1 744 2257
subst 2230 2231 2225 2253 2258
subst 2230 2225 20 2226 2259
refl 2227
law 2261
subst 2229 2028 20 2260 2262
+ 0 2036
= 2222 2264
refl 2029
law 2266
subst 2265 51 1 869 2267
subst 2224 2227 2225 2263 2268
subst 2224 2225 20 2226 2269
subst 2223 2029 20 2270 2267
mp 2178 2221 2271
subst 2023 2030 1565 2177 2272
spec 211 20 304
subst 577 699 1565 2273 2274
mp 1744 2022 2275
subst 1560 1566 1369 1743 2276
mp 1534 1559 2277
+ 401 1379
= 0 2279
= 2279 0
spec 6 101 304
+ 1 1371
+ 1 1379
= 2284 5
= 1379 0
+ 1 1370
+ 1 1378
= 2288 5
= 1378 0
+ 1 780
+ 1 789
= 2292 5
= 789 0
+ 101 1
add0 101
law 2296
= 789 2
spec 56 101 304
refl 780
law 2300
subst 2298 426 101 2299 2301
subst 2294 2295 101 2297 2302
refl 2291
law 2304
subst 2293 780 101 2303 2305
+ 0 789
= 1378 2307
refl 1370
law 2309
subst 2308 213 1 1962 2310
subst 2290 2291 1083 2306 2311
subst 2290 1083 101 2282 2312
refl 2287
law 2314
subst 2289 1370 101 2313 2315
+ 0 1378
= 1379 2317
refl 1371
law 2319
subst 2318 401 1 744 2320
subst 2286 2287 1083 2316 2321
subst 2286 1083 101 2282 2322
refl 2283
law 2324
subst 2285 1371 101 2323 2325
+ 0 1379
= 2279 2327
refl 1372
law 2329
subst 2328 51 1 869 2330
subst 2281 2283 1083 2326 2331
subst 2281 1083 101 2282 2332
subst 2280 1372 101 2333 2330
mp 1533 2278 2334
subst 1366 1373 1364 1532 2335
refl 1352
law 2337
subst 1365 1352 1364 2336 2338
+ 51 1770
+ 1364 2340
+ 1363 1770
= 2342 1363
+ 1382 1776
= 2344 1382
+ 51 1776
+ 1387 2346
= 2347 1387
imp 2345 2348
imp 410 2349
+ 441 914
+ 426 2351
+ 2352 1785
= 2353 8
+ 55 2352
+ 51 1785
+ 2355 2356
= 2357 433
imp 2354 2358
imp 410 2359
all 2360
+ 1408 54
+ 913 2362
+ 441 2363
+ 2364 1795
= 2365 8
+ 55 2364
+ 51 1795
+ 2367 2368
= 2369 231
imp 2366 2370
imp 438 2371
all 2372
all 2373
* 54 1233
+ 2375 54
+ 1408 2376
+ 913 2377
+ 2378 101
= 2379 8
+ 55 2378
+ 2381 458
= 2382 231
imp 2380 2383
imp 438 2384
all 2385
all 2386
all 2387
spec 474 1363 487
spec 2388 1770 2389
spec 2374 54 2390
spec 2361 1363 2391
spec 2350 0 2392
mp 410 2393 493
+ 1362 1561
= 2395 1362
+ 1381 1569
= 2397 1381
+ 1449 1827
= 2399 1449
imp 2398 2400
imp 410 2401
+ 2351 1581
= 2403 8
+ 55 2351
+ 2405 1834
= 2406 433
imp 2404 2407
imp 410 2408
all 2409
+ 2363 1594
= 2411 8
+ 55 2363
+ 2413 1842
= 2414 231
imp 2412 2415
imp 438 2416
all 2417
all 2418
+ 2377 101
= 2420 8
+ 55 2377
+ 2422 458
= 2423 231
imp 2421 2424
imp 438 2425
all 2426
all 2427
all 2428
spec 474 1362 487
spec 2429 1561 2430
spec 2419 54 2431
spec 2410 1362 2432
spec 2402 8 2433
mp 410 2434 493
+ 427 611
= 2436 427
+ 442 621
= 2438 442
+ 906 1675
= 2440 906
imp 2439 2441
imp 410 2442
+ 914 1580
= 2444 8
+ 917 1682
= 2446 433
imp 2445 2447
imp 410 2448
all 2449
+ 2362 1593
= 2451 8
+ 55 2362
+ 2453 1690
= 2454 231
imp 2452 2455
imp 438 2456
all 2457
all 2458
+ 2376 101
= 2460 8
+ 55 2376
+ 2462 458
= 2463 231
imp 2461 2464
imp 438 2465
all 2466
all 2467
all 2468
spec 474 427 487
spec 2469 611 2470
spec 2459 54 2471
spec 2450 427 2472
spec 2443 20 2473
mp 410 2474 493
+ 500 648
= 2476 500
imp 410 2477
imp 410 2478
= 2476 433
imp 653 2480
imp 410 2481
all 2482
= 2476 231
imp 653 2484
imp 438 2485
all 2486
all 2487
spec 950 1 951
spec 2488 54 2489
spec 2483 54 2490
spec 2479 101 2491
mp 410 2492 493
mp 410 2493 493
mp 2437 2475 2494
mp 2396 2435 2495
mp 2343 2394 2496
= 1 2340
= 1353 1364
+ 395 1382
= 1292 2500
= 1 0
+ 2500 0
= 1360 2503
imp 2502 2504
imp 2501 2505
= 1316 8
+ 1316 1
= 2508 11
imp 2502 2509
imp 2507 2510
all 2511
= 1338 8
+ 1338 20
= 2514 11
imp 201 2515
imp 2513 2516
all 2517
all 2518
spec 208 1353 304
spec 2519 1 2520
spec 2512 1364 2521
spec 2506 2340 2522
= 1292 0
+ 54 1300
+ 54 1291
= 2526 0
+ 412 780
+ 395 2528
+ 55 2529
+ 2026 2530
+ 2025 2529
= 2532 1363
+ 426 789
+ 412 2534
+ 2034 2535
= 2536 1382
+ 55 2535
+ 2039 2538
= 2539 1387
imp 2537 2540
imp 498 2541
+ 441 1052
+ 426 2543
+ 2046 2544
= 2545 8
+ 55 2544
+ 2051 2547
= 2548 433
imp 2546 2549
imp 498 2550
all 2551
+ 913 1409
+ 441 2553
+ 2059 2554
= 2555 8
+ 55 2554
+ 2064 2557
= 2558 231
imp 2556 2559
imp 511 2560
all 2561
all 2562
+ 2076 519
= 2564 231
imp 2075 2565
imp 511 2566
all 2567
all 2568
all 2569
spec 535 2025 548
spec 2570 2529 2571
spec 2563 54 2572
spec 2552 1363 2573
spec 2542 0 2574
mp 498 2575 554
+ 2024 2528
= 2577 1362
+ 2033 2534
= 2579 1381
+ 55 2534
+ 2094 2581
= 2582 1449
imp 2580 2583
imp 498 2584
+ 2045 2543
= 2586 8
+ 55 2543
+ 2102 2588
= 2589 433
imp 2587 2590
imp 498 2591
all 2592
+ 2058 2553
= 2594 8
+ 55 2553
+ 2111 2596
= 2597 231
imp 2595 2598
imp 511 2599
all 2600
all 2601
+ 2121 519
= 2603 231
imp 2120 2604
imp 511 2605
all 2606
all 2607
all 2608
spec 535 2024 548
spec 2609 2528 2610
spec 2602 54 2611
spec 2593 1362 2612
spec 2585 8 2613
mp 498 2614 554
= 1001 906
imp 1489 2616
imp 498 2617
+ 55 1052
+ 632 2619
= 2620 433
imp 1495 2621
imp 498 2622
all 2623
+ 55 1409
+ 2150 2625
= 2626 231
imp 1502 2627
imp 511 2628
all 2629
all 2630
spec 2165 780 2166
spec 2631 54 2632
spec 2624 427 2633
spec 2618 20 2634
mp 498 2635 554
mp 1488 2636 1529
mp 2578 2615 2637
mp 2533 2576 2638
= 1300 2530
= 1291 0
= 2526 2182
imp 2641 2642
imp 2181 2643
= 1315 0
+ 54 1315
= 2646 11
imp 2645 2647
imp 698 2648
all 2649
spec 704 1300 705
spec 2650 2026 2651
spec 2644 2530 2652
mp 2179 2653 2220
+ 401 2528
+ 55 2655
+ 2656 1772
+ 2655 1562
= 2658 2529
+ 213 2534
+ 2660 1570
= 2661 2535
+ 55 2660
+ 2663 1780
= 2664 2538
imp 2662 2665
imp 410 2666
+ 424 2543
+ 2668 1582
= 2669 8
+ 55 2668
+ 2671 1789
= 2672 433
imp 2670 2673
imp 410 2674
all 2675
+ 439 2553
+ 2677 1595
= 2678 8
+ 55 2677
+ 2680 1799
= 2681 231
imp 2679 2682
imp 438 2683
all 2684
all 2685
+ 2375 1
+ 1408 2687
+ 453 2688
+ 2689 101
= 2690 8
+ 55 2689
+ 2692 458
= 2693 231
imp 2691 2694
imp 438 2695
all 2696
all 2697
all 2698
spec 474 2655 487
spec 2699 1562 2700
spec 2686 54 2701
spec 2676 2529 2702
spec 2667 0 2703
mp 410 2704 493
+ 2528 1561
= 2706 2528
+ 2534 1569
= 2708 2534
+ 51 2534
+ 2710 1630
= 2711 2581
imp 2709 2712
imp 498 2713
+ 2543 1581
= 2715 8
+ 51 2543
+ 2717 1638
= 2718 433
imp 2716 2719
imp 498 2720
all 2721
+ 2553 1594
= 2723 8
+ 51 2553
+ 2725 1647
= 2726 231
imp 2724 2727
imp 511 2728
all 2729
all 2730
+ 2688 101
= 2732 8
+ 51 2688
+ 2734 519
= 2735 231
imp 2733 2736
imp 511 2737
all 2738
all 2739
all 2740
spec 535 2528 548
spec 2741 1561 2742
spec 2731 54 2743
spec 2722 2528 2744
spec 2714 8 2745
mp 498 2746 554
= 1037 780
= 1044 789
+ 1000 1675
= 2750 1000
imp 2749 2751
imp 410 2752
+ 1052 1580
= 2754 8
+ 2619 1682
= 2756 433
imp 2755 2757
imp 410 2758
all 2759
+ 1409 1593
= 2761 8
+ 2625 1690
= 2763 231
imp 2762 2764
imp 438 2765
all 2766
all 2767
+ 2687 101
= 2769 8
+ 55 2687
+ 2771 458
= 2772 231
imp 2770 2773
imp 438 2774
all 2775
all 2776
all 2777
spec 474 780 487
spec 2778 611 2779
spec 2768 54 2780
spec 2760 780 2781
spec 2753 20 2782
mp 410 2783 493
spec 1072 101 1095
mp 410 2785 493
mp 647 2786 686
mp 2748 2784 2787
mp 2707 2747 2788
mp 2659 2705 2789
= 1299 2656
+ 395 2660
= 1290 2792
+ 2792 0
= 1291 2794
imp 201 2795
imp 2793 2796
= 1314 8
= 1315 11
imp 837 2799
imp 2798 2800
all 2801
= 1336 8
+ 1336 20
= 2804 11
imp 201 2805
imp 2803 2806
all 2807
all 2808
spec 208 1299 304
spec 2809 8 2810
spec 2802 2656 2811
spec 2797 1772 2812
= 1290 0
+ 51 2655
+ 2815 1771
+ 2655 1770
= 2817 2655
+ 2660 1776
= 2819 2660
+ 51 2660
+ 2821 1779
= 2822 2663
imp 2820 2823
imp 498 2824
+ 2668 1785
= 2826 8
+ 51 2668
+ 2828 1788
= 2829 433
imp 2827 2830
imp 498 2831
all 2832
+ 2677 1795
= 2834 8
+ 51 2677
+ 2836 1798
= 2837 231
imp 2835 2838
imp 511 2839
all 2840
all 2841
+ 51 2689
+ 2843 519
= 2844 231
imp 2691 2845
imp 511 2846
all 2847
all 2848
all 2849
spec 535 2655 548
spec 2850 1770 2851
spec 2842 54 2852
spec 2833 2655 2853
spec 2825 0 2854
mp 498 2855 554
+ 2710 1827
= 2857 2710
imp 2709 2858
imp 647 2859
+ 2717 1834
= 2861 654
imp 2716 2862
imp 647 2863
all 2864
+ 2725 1842
= 2866 231
imp 2724 2867
imp 659 2868
all 2869
all 2870
+ 2734 458
= 2872 231
imp 2733 2873
imp 659 2874
all 2875
all 2876
all 2877
spec 679 2528 680
spec 2878 1561 2879
spec 2871 1 2880
spec 2865 2528 2881
spec 2860 8 2882
mp 647 2883 686
mp 2707 2884 2788
mp 2818 2856 2885
= 1298 2815
+ 401 2660
= 1274 2888
+ 2888 0
= 1290 2890
imp 93 2891
imp 2889 2892
= 1313 8
= 1314 11
imp 201 2895
imp 2894 2896
all 2897
= 1335 8
+ 1335 20
= 2900 11
imp 201 2901
imp 2899 2902
all 2903
all 2904
spec 208 1298 304
spec 2905 0 2906
spec 2898 2815 2907
spec 2893 1771 2908
= 1274 0
+ 2029 1372
+ 2028 1371
= 2912 2655
+ 2036 1379
= 2914 2660
+ 2040 1385
= 2916 2821
imp 2915 2917
imp 647 2918
+ 2048 1394
= 2920 8
+ 2052 1398
= 2922 654
imp 2921 2923
imp 647 2924
all 2925
+ 2061 1411
= 2927 8
+ 2065 1415
= 2929 231
imp 2928 2930
imp 659 2931
all 2932
all 2933
+ 1408 1607
+ 453 2935
+ 2936 101
= 2937 8
+ 51 2936
+ 2939 458
= 2940 231
imp 2938 2941
imp 659 2942
all 2943
all 2944
all 2945
spec 679 2028 680
spec 2946 1371 2947
spec 2934 1 2948
spec 2926 2655 2949
spec 2919 0 2950
mp 647 2951 686
+ 2027 1370
= 2953 2528
+ 2035 1378
= 2955 2534
+ 2095 1447
= 2957 2710
imp 2956 2958
imp 647 2959
+ 2047 1393
= 2961 8
+ 2103 1456
= 2963 654
imp 2962 2964
imp 647 2965
all 2966
+ 2060 1410
= 2968 8
+ 2112 1465
= 2970 231
imp 2969 2971
imp 659 2972
all 2973
all 2974
+ 2935 101
= 2976 8
+ 51 2935
+ 2978 458
= 2979 231
imp 2977 2980
imp 659 2981
all 2982
all 2983
all 2984
spec 679 2027 680
spec 2985 1370 2986
spec 2975 1 2987
spec 2967 2528 2988
spec 2960 8 2989
mp 647 2990 686
+ 611 780
= 2992 780
+ 621 789
= 2994 789
+ 625 792
= 2996 1000
imp 2995 2997
imp 410 2998
+ 1580 1052
= 3000 8
+ 2142 1055
= 3002 433
imp 3001 3003
imp 410 3004
all 3005
+ 1593 1409
= 3007 8
+ 2151 1504
= 3009 231
imp 3008 3010
imp 438 3011
all 3012
all 3013
+ 55 1607
+ 3015 458
= 3016 231
imp 1698 3017
imp 438 3018
all 3019
all 3020
all 3021
spec 474 611 487
spec 3022 780 3023
spec 3014 54 3024
spec 3006 780 3025
spec 2999 20 3026
mp 410 3027 493
+ 648 812
= 3029 812
imp 647 3030
imp 498 3031
= 3029 433
imp 1073 3033
imp 498 3034
all 3035
= 3029 231
imp 1073 3037
imp 511 3038
all 3039
all 3040
+ 648 519
= 3042 231
imp 1084 3043
imp 511 3044
all 3045
all 3046
all 3047
spec 535 1 548
spec 3048 1 3049
spec 3041 54 3050
spec 3036 1 3051
spec 3032 101 3052
mp 498 3053 554
mp 647 3054 686
mp 2993 3028 3055
mp 2954 2991 3056
mp 2913 2952 3057
= 101 2222
+ 2222 0
= 1274 3060
imp 1537 3061
imp 3059 3062
= 1313 11
imp 1543 3064
imp 1105 3065
all 3066
= 221 8
+ 221 20
= 3069 11
imp 201 3070
imp 3068 3071
all 3072
all 3073
spec 208 20 304
spec 3074 101 3075
spec 3067 2029 3076
spec 3063 1372 3077
mp 2178 3078 2271
mp 1533 3079 2334
subst 2910 2911 2815 3058 3080
mp 2887 2909 3081
mp 1922 3082 1988
subst 2814 2816 2656 2886 3083
mp 2791 2813 3084
mp 1921 3085 2019
subst 2641 2657 2530 2790 3086
mp 2640 2654 3087
subst 2527 2531 1364 2639 3088
spec 211 1300 304
subst 2524 2525 1364 3089 3090
mp 2499 2523 3091
= 1 1770
= 1 711
imp 2502 3094
spec 217 1 714
spec 3095 1770 3096
= 1 1561
= 1 214
imp 2502 3099
spec 723 1 724
spec 3100 1561 3101
= 1 611
= 1 720
imp 2502 3104
spec 2204 1 2205
spec 3105 611 3106
= 1 1
= 1 2201
imp 2502 3109
spec 2213 1 2214
spec 3110 1 3111
refl 1
law 3113
mp 3108 3112 3114
mp 3103 3107 3115
mp 3098 3102 3116
mp 3093 3097 3117
mp 2498 3092 3118
subst 1361 2341 1364 2497 3119
subst 1361 1364 1352 2339 3120
mp 1358 1359 3121
intro 3122
mp 1312 1356 3123
+ 1302 0
= 3125 1290
imp 3126 83
all 3127
imp 3128 83
+ 1318 0
= 3130 1314
imp 3131 83
all 3132
imp 3133 83
+ 221 0
= 3135 8
imp 3136 83
all 3137
imp 3138 83
+ 1314 8
= 1324 3140
imp 3141 83
all 3142
imp 3143 83
imp 3139 3144
imp 3134 3145
+ 1548 0
= 3147 1336
imp 3148 83
all 3149
imp 3150 83
+ 1550 0
+ 1336 8
= 3152 3153
imp 3154 83
all 3155
imp 3156 83
imp 97 3157
imp 3151 3158
all 3159
s 220
+ 1313 3161
+ 3162 0
= 3163 101
imp 3164 83
all 3165
imp 3166 83
+ 3162 20
+ 3168 0
= 3169 124
imp 3170 83
all 3171
imp 3172 83
imp 97 3173
imp 3167 3174
all 3175
all 3176
spec 133 1351 304
spec 3177 1299 3178
spec 3160 101 3179
spec 3146 8 3180
= 1299 1313
imp 3182 83
all 3183
imp 3184 83
= 243 8
imp 3186 83
all 3187
imp 3188 83
+ 1313 8
= 3130 3190
imp 3191 83
all 3192
imp 3193 83
imp 3189 3194
imp 3185 3195
+ 1274 0
= 3197 1335
imp 3198 83
all 3199
imp 3200 83
+ 1759 0
+ 1335 8
= 3202 3203
imp 3204 83
all 3205
imp 3206 83
imp 97 3207
imp 3201 3208
all 3209
+ 1313 0
= 3211 101
imp 3212 83
all 3213
imp 3214 83
+ 1314 0
= 3216 124
imp 3217 83
all 3218
imp 3219 83
imp 97 3220
imp 3215 3221
all 3222
all 3223
spec 133 16 304
spec 3224 1298 3225
spec 3210 148 3226
spec 3196 0 3227
mp 1278 3228 304
mp 329 3229 304
mp 3129 3181 3230
mp 1282 3231 304
mp 1308 3124 3232
mp 1297 1301 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
spec 1288 1289 3241
spec 1272 1273 3242
spec 1255 1256 3243
spec 1230 228 3244
mp 283 3245 304
mp 1201 3246 304
mp 1206 3247 304
intro 3248
= 117 116
imp 3250 83
all 3251
imp 3252 83
= 1223 137
imp 3254 83
all 3255
imp 3256 83
imp 3139 3257
imp 121 3258
= 3135 116
imp 3260 83
all 3261
imp 3262 83
* 221 20
+ 3264 0
* 116 8
= 3265 3266
imp 3267 83
all 3268
imp 3269 83
imp 97 3270
imp 3263 3271
all 3272
= 265 101
imp 3274 83
all 3275
imp 3276 83
+ 1210 0
= 3278 137
imp 3279 83
all 3280
imp 3281 83
imp 97 3282
imp 3277 3283
all 3284
all 3285
spec 146 20 304
spec 3286 8 3287
spec 3273 101 3288
spec 3259 101 3289
mp 106 3290 304
spec 86 101 304
mp 3253 3291 3292
mp 1206 3249 3293
intro 3294
= 210 8
imp 3296 83
all 3297
imp 3298 83
+ 3161 0
= 3300 1233
imp 3301 83
all 3302
imp 3303 83
* 1233 8
= 1218 3305
imp 3306 83
all 3307
imp 3308 83
imp 97 3309
imp 251 3310
imp 3304 3311
s 1233
+ 3313 0
v n8
= 3314 3315
imp 3316 83
all 3317
imp 3318 83
* 1233 20
s 3320
+ 3321 0
* 3315 8
= 3322 3323
imp 3324 83
all 3325
imp 3326 83
imp 97 3327
imp 251 3328
imp 3319 3329
all 3330
s 3315
+ 3332 0
= 3333 101
imp 3334 83
all 3335
imp 3336 83
* 3315 20
s 3338
+ 3339 0
= 3340 137
imp 3341 83
all 3342
imp 3343 83
imp 97 3344
imp 251 3345
imp 3337 3346
all 3347
all 3348
spec 263 116 304
spec 3349 221 3350
spec 3331 0 3351
spec 3312 0 3352
mp 1195 3353 304
mp 3299 3354 304
spec 86 0 304
mp 86 3355 3356
mp 1201 3295 3357
intro 3358
+ 1233 0
= 3360 8
imp 3361 83
all 3362
imp 3363 83
imp 3364 83
= 10 1233
imp 3366 83
all 3367
imp 3368 83
imp 3365 3369
spec 194 221 304
spec 3370 116 3371
mp 270 3372 304
mp 1195 3359 3373
intro 3374
intro 3375
mp 272 304 3376
intro 304
intro 3378
mp 285 3377 3379
intro 3380
mp 288 1189 3381
intro 3382
intro 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
gen 3391
intro 3392
* 242 20
+ 3394 0
= 3395 137
imp 3396 83
all 3397
imp 3398 83
= 253 3394
imp 3400 83
all 3401
imp 3402 83
* 221 101
s 3404
+ 3405 0
* 1190 101
= 3406 3407
imp 3408 83
all 3409
imp 3410 83
+ 3407 0
= 3412 8
imp 3413 83
all 3414
imp 3415 83
= 3406 8
imp 3417 83
all 3418
imp 3419 83
imp 3416 3420
imp 3411 3421
* 220 116
s 3423
+ 3424 0
= 3425 20
imp 3426 83
all 3427
imp 3428 83
= 3425 8
imp 3430 83
all 3431
imp 3432 83
imp 97 3433
imp 3429 3434
all 3435
* 324 8
s 137
spec 114 3438 304
spec 3436 3437 3439
spec 3422 70 3440
+ 135 54
+ 3442 0
= 3443 3394
imp 3444 83
all 3445
imp 3446 83
= 253 3442
imp 3448 83
all 3449
imp 3450 83
+ 3404 54
= 3406 3452
imp 3453 83
all 3454
imp 3455 83
+ 3452 0
= 3457 8
imp 3458 83
all 3459
imp 3460 83
imp 3461 3420
imp 3456 3462
+ 137 54
spec 3436 3464 3439
spec 3463 3437 3465
= 3438 3464
= 252 0
imp 3468 3420
spec 99 3438 304
spec 3469 3464 3470
+ 54 1256
= 0 3442
= 3442 0
+ 1256 54
+ 274 0
+ 0 274
= 3476 3477
spec 18 1256 304
spec 3478 54 3479
+ 0 54
= 3442 3481
* 0 116
= 1273 3483
spec 66 101 304
spec 3484 8 3485
refl 3464
law 3487
subst 3482 137 1256 3486 3488
subst 3474 3475 3472 3480 3489
subst 3473 3464 3472 3490 3488
s 1256
+ 274 54
= 0 3493
= 3493 0
+ 1256 1
s 3496
+ 274 1
s 3498
= 3499 165
add0 1256
law 3501
refl 3497
law 3503
subst 3500 3496 1256 3502 3504
addS 1256 1
law 3506
subst 3495 3497 3492 3505 3507
refl 3475
law 3509
subst 3494 3475 3492 3508 3510
= 252 165
refl 3438
law 3513
subst 3512 137 1256 3486 3514
subst 3468 3492 3475 3511 3515
subst 3468 3475 3472 3480 3516
subst 3468 3472 3464 3491 3517
mp 3467 3471 3518
mp 3451 3466 3519
+ 135 20
+ 3521 0
= 3522 3394
imp 3523 83
all 3524
imp 3525 83
= 3443 3521
imp 3527 83
all 3528
imp 3529 83
+ 3404 101
= 3457 3531
imp 3532 83
all 3533
imp 3534 83
+ 3531 0
= 3536 8
imp 3537 83
all 3538
imp 3539 83
imp 3540 3461
imp 3535 3541
+ 3423 54
+ 3543 0
= 3544 20
imp 3545 83
all 3546
imp 3547 83
= 3544 8
imp 3549 83
all 3550
imp 3551 83
imp 97 3552
imp 3548 3553
all 3554
+ 137 8
spec 114 3464 304
spec 3555 3556 3557
spec 3542 3437 3558
= 136 135
imp 3560 83
all 3561
imp 3562 83
+ 3404 0
= 3564 3404
imp 3565 83
all 3566
imp 3567 83
+ 3404 8
= 3457 3569
imp 3570 83
all 3571
imp 3572 83
imp 3299 3573
imp 3568 3574
+ 3423 0
= 3576 3423
imp 3577 83
all 3578
imp 3579 83
+ 3423 20
+ 3581 0
+ 3423 8
= 3582 3583
imp 3584 83
all 3585
imp 3586 83
imp 97 3587
imp 3580 3588
all 3589
* 1233 221
+ 3591 0
= 3592 101
imp 3593 83
all 3594
imp 3595 83
+ 3591 20
+ 3597 0
= 3598 124
imp 3599 83
all 3600
imp 3601 83
imp 97 3602
imp 3596 3603
all 3604
all 3605
spec 133 137 304
spec 3606 137 3607
spec 3590 54 3608
spec 3575 8 3609
spec 86 137 304
mp 3563 3610 3611
mp 251 3612 304
mp 3530 3559 3613
= 3556 3437
= 3521 0
imp 3616 3540
spec 99 3556 304
spec 3617 3437 3618
+ 8 1256
= 0 3394
= 3394 0
* 517 8
* 2186 20
= 3624 0
+ 395 137
+ 412 135
= 3627 0
+ 8 137
+ 20 135
= 3630 28
refl 3629
law 3632
subst 3631 137 1256 3486 3633
+ 0 135
= 3627 3635
refl 3626
law 3637
subst 3636 395 8 859 3638
subst 3628 3629 3620 3634 3639
* 2186 0
+ 55 1273
= 3641 3642
* 594 0
+ 55 59
= 3644 3645
all 3646
spec 80 54 304
spec 3647 101 3648
spec 3643 8 3649
subst 3625 3626 3620 3640 3650
* 0 20
= 3394 3652
+ 101 54
+ 0 116
= 117 3655
spec 18 101 304
spec 3656 54 3657
+ 116 54
= 0 3659
= 3659 0
s 2295
+ 116 1
s 3663
= 3664 165
refl 3662
law 3666
subst 3665 2295 101 2297 3667
addS 101 1
law 3669
subst 3661 3662 324 3668 3670
refl 3654
law 3672
subst 3660 3654 324 3671 3673
subst 1753 3654 517 3658 3674
refl 3437
law 3676
subst 3653 324 517 3675 3677
subst 3622 3623 3620 3651 3678
subst 3621 3437 3620 3679 3677
+ 1256 8
spec 3478 8 3479
= 3521 45
refl 3556
law 3684
subst 3683 137 1256 3486 3685
subst 3616 3681 3620 3682 3686
subst 3616 3620 3437 3680 3687
mp 3615 3619 3688
mp 3526 3614 3689
mp 3447 3520 3690
mp 3403 3441 3691
= 1191 116
imp 3693 83
all 3694
imp 3695 83
= 3412 3266
imp 3697 83
all 3698
imp 3699 83
imp 110 3700
imp 3696 3701
= 3300 221
imp 3703 83
all 3704
imp 3705 83
* 3161 20
+ 3707 0
= 3708 277
imp 3709 83
all 3710
imp 3711 83
imp 97 3712
imp 3706 3713
all 3714
= 3314 101
imp 3716 83
all 3717
imp 3718 83
* 3313 20
+ 3720 0
= 3721 137
imp 3722 83
all 3723
imp 3724 83
imp 97 3725
imp 3719 3726
all 3727
all 3728
spec 146 324 304
spec 3729 20 3730
spec 3715 8 3731
spec 3702 0 3732
mp 247 3733 304
mp 97 3734 304
mp 3399 3692 3735
intro 3736
intro 3737
intro 3738
gen 3739
gen 3740
gen 3741
gen 3742
mp 264 3393 3743
intro 3744
+ 3305 221
+ 273 116
+ 3746 3747
= 3748 0
* 222 0
+ 3750 224
+ 1233 220
* 3752 8
+ 221 116
+ 3753 3754
= 3755 0
+ 70 224
+ 137 3754
+ 137 0
= 3758 3759
refl 3757
law 3761
subst 3760 224 8 304 3762
+ 64 3754
= 3755 3764
refl 3751
law 3766
subst 3765 222 20 304 3767
subst 3756 3757 231 3763 3768
* 0 221
* 0 220
+ 3771 1274
+ 3770 3772
= 0 3755
+ 3770 3771
+ 3775 1274
* 8 220
* 8 1233
+ 3777 3778
+ 3779 0
+ 3778 0
+ 3777 3781
= 3780 3782
* 20 1233
+ 3784 8
+ 3785 0
+ 3784 11
= 3786 3787
all 3788
spec 26 3770 304
spec 3789 3771 3790
spec 3783 1274 3791
+ 3775 224
+ 3779 3754
= 3794 3780
+ 0 221
= 3135 3796
spec 18 116 304
spec 3797 101 3798
refl 3793
law 3800
subst 3795 224 1274 3799 3801
+ 0 3754
= 3755 3803
= 3753 0
* 1335 0
+ 220 1233
* 3807 8
= 3808 0
+ 228 226
+ 273 3305
= 3811 0
+ 3770 226
+ 3777 3305
+ 3777 0
= 3814 3815
* 1233 0
* 0 1233
= 3817 3818
spec 66 220 304
spec 3819 0 3820
refl 3813
law 3822
subst 3816 226 3771 3821 3823
+ 0 3305
= 3811 3825
= 226 3771
spec 66 221 304
spec 3827 0 3828
refl 3810
law 3830
subst 3826 228 3770 3829 3831
subst 3812 3813 3775 3824 3832
* 3807 0
+ 226 3817
= 3834 3835
+ 1233 8
* 3837 0
+ 3817 59
= 3838 3839
all 3840
spec 80 221 304
spec 3841 220 3842
spec 3836 0 3843
subst 3809 3810 3775 3833 3844
= 3753 64
+ 0 1233
= 3360 3847
spec 18 220 304
spec 3848 221 3849
refl 3750
law 3851
subst 3846 222 1335 3850 3852
subst 3805 3806 3775 3845 3853
subst 3804 3750 3775 3854 3767
subst 3756 3793 3776 3802 3855
subst 3756 3776 3773 3792 3856
subst 3774 3751 3773 3857 3767
+ 3771 116
+ 3770 101
+ 3859 3860
+ 3778 221
+ 3777 116
+ 3862 3863
= 3864 0
+ 3770 1274
+ 3771 3866
+ 3778 3815
= 3868 3782
* 20 3315
+ 3870 11
+ 3870 0
+ 8 3872
= 3871 3873
all 3874
spec 37 3771 304
spec 3875 3770 3876
spec 3869 1274 3877
+ 116 3860
+ 3771 3879
+ 221 3863
+ 3778 3881
= 3882 3781
= 3881 0
+ 3770 224
+ 3777 3754
= 3886 3815
refl 3885
law 3888
subst 3887 224 1274 3799 3889
+ 221 3815
+ 3777 3135
= 3891 3892
+ 220 11
+ 8 265
= 3894 3895
all 3896
spec 37 116 304
spec 3897 3770 3898
spec 3893 101 3899
subst 3884 3885 3866 3890 3900
refl 3880
law 3902
subst 3883 3879 3866 3901 3903
+ 3862 0
+ 3778 3135
= 3905 3906
+ 3870 8
+ 3908 0
= 3909 3871
all 3910
spec 26 3771 304
spec 3911 116 3912
spec 3907 3860 3913
subst 3865 3880 3867 3904 3914
subst 3865 3867 3773 3878 3915
+ 3859 229
+ 3862 3747
= 3918 3905
= 3747 3655
refl 229
law 3921
subst 3920 228 3770 3829 3922
refl 3917
law 3924
subst 3919 229 3860 3923 3925
+ 0 3747
= 3748 3927
= 3746 3796
refl 227
law 3930
subst 3929 226 3771 3821 3931
refl 230
law 3933
subst 3928 227 3859 3932 3934
subst 3749 3917 3861 3926 3935
subst 3749 3861 3773 3916 3936
subst 3749 3773 3751 3858 3937
subst 3749 3751 231 3769 3938
intro 3939
intro 3940
gen 3941
gen 3942
gen 3943
gen 3944
gen 3945
gen 3946
gen 3947
mp 241 3745 3948
intro 3949
+ 424 8
= 0 3951
= 3951 0
spec 6 0 304
= 3951 16
refl 214
law 3956
subst 3955 213 1 1962 3957
subst 3953 5 0 3954 3958
subst 3952 214 0 3959 3957
subst 201 0 214 3960 304
intro 3961
gen 3962
gen 3963
gen 3964
mp 219 3950 3965
intro 3966
spec 18 0 304
spec 17 54 3968
+ 8 54
= 0 3970
= 3970 0
s 2
s 855
= 3974 165
refl 3973
law 3976
subst 3975 2 0 736 3977
addS 0 1
law 3979
subst 3972 3973 165 3978 3980
refl 3481
law 3982
subst 3971 3481 165 3981 3983
subst 593 3481 210 3969 3984
gen 3985
mp 212 3967 3986
intro 3987
= 224 0
= 1298 28
refl 1231
law 3991
subst 3990 20 0 304 3992
+ 0 101
= 224 3994
refl 202
law 3996
subst 3995 101 8 304 3997
subst 3989 1231 11 3993 3998
intro 3999
intro 4000
gen 4001
gen 4002
gen 4003
gen 4004
mp 209 3988 4005
intro 4006
imp 176 83
spec 194 0 304
spec 193 8 4009
mp 4008 4010 304
mp 184 304 4011
intro 4012
dne 4013
intro 4014
gen 4015
gen 4016
mp 199 4007 4017
intro 4018
= 0 8
imp 4020 83
spec 187 0 304
spec 186 8 4022
imp 110 83
imp 4024 334
spec 178 8 304
spec 4025 0 4026
mp 172 4027 304
mp 176 4023 4028
imp 201 110
spec 99 8 304
spec 4030 0 4031
refl 0
law 4033
subst 4020 0 8 304 4034
mp 93 4032 4035
mp 97 304 4036
intro 4037
mp 4021 4029 4038
intro 4039
gen 4040
gen 4041
mp 195 4019 4042
intro 4043
= 325 20
imp 4045 83
all 4046
imp 4047 83
spec 170 0 304
mp 164 4049 304
spec 245 0 304
+ 242 8
= 4052 0
= 0 101
= 0 122
refl 124
law 4056
subst 4055 124 20 304 4057
refl 20
law 4059
subst 4054 20 124 4058 4060
= 4052 117
= 0 20
refl 8
law 4064
subst 4063 8 165 304 4065
+ 54 3994
+ 101 165
+ 116 9
= 0 4069
= 4069 0
+ 101 210
+ 116 594
= 4073 0
+ 54 102
+ 54 1140
= 4076 210
spec 3656 0 3657
refl 4075
law 4079
subst 4077 102 3994 4078 4080
+ 116 210
+ 54 117
= 4082 4083
+ 221 11
+ 8 3135
= 4085 4086
all 4087
spec 37 101 304
spec 4088 54 4089
spec 4084 0 4090
subst 4074 4075 4067 4081 4091
= 4069 117
refl 4068
law 4094
subst 4093 165 210 3985 4095
subst 4071 4072 4067 4092 4096
subst 4070 4068 4067 4097 4095
+ 517 0
+ 2186 8
= 4100 0
+ 2186 0
= 4102 4083
+ 594 0
= 4104 984
all 4105
spec 26 54 304
spec 4106 101 4107
spec 4103 0 4108
subst 4101 4075 4067 4081 4109
= 4052 16
refl 325
law 4112
subst 4111 324 517 3675 4113
subst 4053 4099 4067 4110 4114
subst 4053 4067 4068 4098 4115
subst 4062 165 8 4066 4116
subst 4053 124 20 4061 4117
mp 4045 4051 4118
intro 4119
mp 247 304 4120
intro 4121
gen 4122
mp 168 4050 4123
intro 4124
dne 4125
mp 4048 304 4126
intro 4127
= 101 102
subst 4020 0 1 304 4034
= 0 2295
refl 2235
law 4132
subst 4131 2235 20 2237 4133
subst 4129 1 0 4130 4134
subst 837 28 8 304 4135
mp 40 304 4136
intro 4137
dne 4138
mp 4048 304 4139
intro 4140
mp 164 4128 4141
intro 4142
dne 4143
mp 4048 304 4144
intro 4145
gen 4146
mp 96 304 4147
intro 4148
dne 4149
intro 4150
intro 4151
gen 4152
gen 4153
mp 188 4044 4154
intro 4155
= 11 148
imp 4157 83
all 4158
imp 4159 83
imp 196 4160
all 4161
imp 178 4162
all 4163
imp 91 83
= 11 1
imp 4166 83
all 4167
imp 4168 83
imp 4165 4169
all 4170
ind 178
spec 91 0 304
mp 91 304 4173
intro 4174
dne 4175
intro 4176
gen 4177
mp 4171 4172 4178
= 28 324
imp 4180 83
all 4181
imp 4182 83
= 11 242
imp 4184 83
all 4185
imp 4186 83
spec 155 0 304
spec 154 20 4188
imp 1179 320
spec 4190 0 304
= 243 9
imp 4192 83
all 4193
imp 4194 83
imp 1178 4195
spec 155 20 304
spec 4196 0 4197
mp 110 4198 304
subst 3189 165 8 4066 4199
mp 4048 304 4200
intro 4201
mp 4024 4191 4202
mp 334 4189 4203
subst 4187 165 8 4066 4204
mp 4183 304 4205
intro 4206
gen 4207
mp 168 4050 4208
intro 4209
dne 4210
mp 4160 304 4211
intro 4212
= 11 324
imp 4214 83
all 4215
imp 4216 83
spec 91 9 304
subst 4217 1 0 4130 4218
mp 4160 304 4219
intro 4220
mp 164 4213 4221
intro 4222
dne 4223
intro 4224
gen 4225
intro 4226
gen 4227
mp 4164 4179 4228
mp 179 4156 4229
intro 4230
= 165 1
imp 4232 83
= 9 165
imp 4234 83
all 4235
imp 4236 83
imp 4233 4237
imp 170 4238
all 4239
imp 3108 83
= 1 165
imp 4242 83
all 4243
imp 4244 83
imp 4241 4245
ind 170
mp 3108 304 3114
intro 4248
dne 4249
intro 4250
mp 4246 4247 4251
= 165 165
spec 4235 0 304
refl 165
law 4255
mp 4253 4254 4256
intro 4257
intro 4258
intro 4259
gen 4260
mp 4240 4252 4261
mp 171 4231 4262
intro 4263
nz 0
law 4265
+ 8 165
= 4267 855
+ 0 9
= 4269 2
= 9 1
imp 4270 4271
+ 0 148
= 4273 16
imp 4274 576
all 4275
spec 49 165 304
spec 4276 1 4277
spec 4272 8 4278
+ 20 9
= 4280 0
+ 148 8
= 4282 0
= 0 2235
refl 855
law 4285
subst 4284 855 8 857 4286
subst 4283 8 855 4287 304
+ 54 16
= 0 4282
+ 699 8
= 4291 0
= 985 210
= 28 45
spec 18 8 304
spec 4294 0 4295
refl 984
law 4297
subst 4293 11 16 4296 4298
+ 699 0
+ 54 28
= 4300 4301
spec 4106 8 4107
spec 4302 0 4303
subst 4292 984 4289 4299 4304
= 4282 16
spec 4294 54 4295
+ 20 54
= 0 4308
= 4308 0
s 2235
= 4311 165
refl 3974
law 4313
subst 4312 855 8 857 4314
addS 8 1
law 4316
subst 4310 3974 9 4315 4317
refl 3970
law 4319
subst 4309 3970 9 4318 4320
subst 571 3970 594 4307 4321
refl 10
law 4323
subst 4306 9 594 4322 4324
subst 4283 4104 4289 4305 4325
subst 4290 10 4289 4326 4324
+ 8 210
+ 20 594
= 4329 0
+ 20 210
= 4331 4301
+ 101 11
+ 8 102
= 4333 4334
all 4335
spec 37 8 304
spec 4336 54 4337
spec 4332 0 4338
subst 4330 984 4289 4299 4339
= 4280 28
refl 4267
law 4342
subst 4341 165 210 3985 4343
subst 4281 4328 4289 4340 4344
subst 4281 4289 10 4327 4345
subst 4281 10 855 4288 4346
mp 4268 4279 4347
mp 4232 4266 4348
mp 83 304 4349
intro 4350
gen 4351
mp 159 304 4352
intro 4353
dne 4354
intro 4355
gen 4356
mp 162 4264 4357
intro 4358
= 325 148
imp 4360 83
all 4361
imp 4362 83
spec 4361 0 304
+ 324 8
= 4365 165
= 0 124
refl 28
law 4368
subst 4367 28 8 304 4369
subst 4063 8 28 4370 4065
= 4365 0
+ 54 45
s 28
s 124
= 0 4375
= 4375 0
+ 45 54
+ 8 101
+ 4379 54
= 4380 0
+ 0 699
= 4328 984
spec 37 0 304
spec 36 54 4384
spec 4383 20 4385
+ 0 4308
+ 8 3654
= 4388 11
= 102 3994
spec 18 20 304
spec 4390 54 4391
refl 4387
law 4393
subst 4389 4308 699 4392 4394
+ 4379 0
= 4396 4334
spec 26 0 304
spec 25 20 4398
spec 4397 54 4399
subst 4381 4387 4382 4395 4400
subst 4381 4382 4373 4386 4401
s 45
= 0 4380
+ 45 1
s 4405
+ 4379 1
s 4407
= 4408 165
add0 45
law 4410
refl 4406
law 4412
subst 4409 4405 45 4411 4413
addS 45 1
law 4415
subst 4381 4406 4403 4414 4416
refl 4378
law 4418
subst 4404 4378 4403 4417 4419
= 4375 165
spec 4390 0 4391
refl 4374
law 4423
subst 4421 28 45 4422 4424
subst 4377 4403 4378 4420 4425
subst 4377 4378 4373 4402 4426
subst 4376 4374 4373 4427 4424
+ 517 8
= 4429 0
+ 54 124
= 4431 210
refl 4301
law 4433
subst 4432 28 45 4422 4434
= 4099 4075
spec 4106 20 4107
spec 4436 0 4437
subst 4430 4301 4373 4435 4438
= 4365 16
= 0 3654
= 3654 0
= 3662 165
refl 4311
law 4444
subst 4443 2235 20 2237 4445
addS 20 1
law 4447
subst 4442 4311 148 4446 4448
refl 4308
law 4450
subst 4441 4308 148 4449 4451
subst 577 4308 699 4392 4452
refl 149
law 4454
subst 4440 148 699 4453 4455
subst 4372 4300 4373 4439 4456
subst 4372 4373 4374 4428 4457
subst 4366 28 8 4371 4458
mp 150 4364 4459
intro 4460
mp 4363 304 4461
intro 4462
gen 4463
mp 96 304 4464
intro 4465
dne 4466
intro 4467
gen 4468
gen 4469
mp 156 4359 4470
intro 4471
= 3564 135
imp 4473 83
all 4474
imp 4475 83
= 3576 3404
imp 4477 83
all 4478
imp 4479 83
+ 1256 1273
+ 3404 4481
= 4482 135
spec 4478 4481 304
+ 274 64
+ 3423 4485
* 0 101
= 4486 4487
+ 221 8
= 0 221
+ 220 20
= 0 4491
refl 4489
law 4493
subst 4492 4489 116 304 4494
refl 116
law 4496
subst 4490 116 4489 4495 4497
* 4491 8
+ 274 4499
+ 3423 4500
* 4491 0
= 4501 4502
= 0 1140
refl 102
law 4505
subst 4504 102 20 304 4506
subst 4054 20 102 4507 4060
= 4501 0
+ 1256 1207
+ 3770 4510
+ 64 4511
* 4489 102
* 4491 1140
= 0 4514
= 4514 0
+ 8 221
* 4517 3994
+ 20 220
+ 8 116
* 4519 4520
= 4521 0
+ 64 1256
+ 3770 1207
+ 4523 4524
* 8 20
+ 4526 274
* 116 220
+ 3777 4528
+ 4527 4529
= 4530 0
+ 1256 4524
+ 64 4532
+ 274 4529
+ 4526 4534
+ 4526 0
= 4535 4536
+ 274 3815
+ 3777 3476
= 4538 4539
+ 1207 11
+ 1207 0
+ 8 4542
= 4541 4543
all 4544
spec 37 1256 304
spec 4545 3770 4546
spec 4540 1207 4547
refl 4533
law 4549
subst 4537 4532 4511 4548 4550
+ 4527 0
+ 4526 3476
= 4552 4553
+ 1289 8
+ 4555 0
+ 1289 11
= 4556 4557
all 4558
spec 26 64 304
spec 4559 1256 4560
spec 4554 4524 4561
subst 4531 4533 4512 4551 4562
* 8 3994
* 221 3994
+ 4564 4565
* 20 4520
* 220 4520
+ 4567 4568
= 4569 0
+ 4523 4565
+ 4527 4568
= 4572 4552
= 4568 0
+ 228 3404
+ 273 3423
= 4576 0
+ 3770 3404
+ 3777 3423
= 4579 3815
spec 3827 101 3828
refl 4578
law 4582
subst 4580 3404 1207 4581 4583
+ 0 3423
= 4576 4585
refl 4575
law 4587
subst 4586 228 3770 3829 4588
subst 4577 4578 4524 4584 4589
* 220 11
+ 273 226
= 4591 4592
* 1233 11
+ 3305 3817
= 4594 4595
all 4596
spec 74 221 304
spec 4597 0 4598
spec 4593 101 4599
subst 4574 4575 4524 4590 4600
refl 4571
law 4602
subst 4573 4565 4524 4601 4603
+ 0 4568
= 4569 4605
= 4567 0
+ 59 1256
+ 69 274
= 4609 3477
= 70 3652
spec 66 8 304
spec 4611 0 4612
refl 4608
law 4614
subst 4610 59 64 4613 4615
* 101 11
* 101 0
+ 137 4618
= 4617 4619
all 4620
spec 74 8 304
spec 4621 0 4622
spec 72 101 4623
subst 4607 4608 4523 4616 4624
refl 4566
law 4626
subst 4606 4564 4523 4625 4627
subst 4570 4571 4525 4604 4628
* 4519 0
+ 70 226
= 4630 4631
* 124 0
+ 4618 59
= 4633 4634
all 4635
spec 80 8 304
spec 4636 221 4637
spec 4632 3994 4638
subst 4522 4566 4525 4629 4639
subst 4522 4525 4512 4563 4640
* 4517 102
* 4519 1140
= 4643 4630
refl 4642
law 4645
subst 4644 102 3994 4078 4646
* 0 1140
= 4514 4648
+ 0 220
= 265 4650
spec 18 221 304
spec 4651 8 4652
refl 4513
law 4654
subst 4649 4489 4517 4653 4655
subst 4516 4642 4518 4647 4656
subst 4516 4518 4512 4641 4657
subst 4515 4513 4512 4658 4655
+ 3770 1256
+ 64 4660
+ 1207 4661
+ 3777 274
+ 4526 4663
+ 4528 4664
= 4665 0
+ 1207 4660
+ 64 4667
+ 4528 4663
+ 4526 4669
= 4670 4536
= 4669 0
+ 1207 1256
+ 3770 4673
+ 4528 274
+ 3777 4675
= 4676 3815
+ 4528 0
+ 0 4528
= 4678 4679
spec 18 1207 304
spec 4680 1256 4681
refl 4674
law 4683
subst 4677 4673 4510 4682 4684
+ 4528 3815
+ 3777 4678
= 4686 4687
* 221 1233
+ 4689 11
+ 4689 0
+ 8 4691
= 4690 4692
all 4693
spec 37 1207 304
spec 4694 3770 4695
spec 4688 1256 4696
subst 4672 4674 4511 4685 4697
refl 4668
law 4699
subst 4671 4667 4511 4698 4700
+ 4528 4536
+ 4526 4678
= 4702 4703
spec 4694 64 4695
spec 4704 4660 4705
subst 4666 4668 4512 4701 4706
* 4489 0
+ 1256 4708
+ 1207 4709
+ 4528 4500
= 4711 4678
= 4500 0
+ 64 3770
+ 1256 4714
+ 4526 3777
+ 274 4716
= 4717 0
+ 1256 3770
+ 64 4719
+ 274 3777
+ 4526 4721
= 4722 4536
spec 3478 3770 3479
refl 4720
law 4725
subst 4723 4719 4660 4724 4726
+ 274 4536
= 4728 4553
spec 4545 64 4546
spec 4729 3770 4730
subst 4718 4720 4661 4727 4731
= 4500 3476
= 4499 0
* 4517 0
* 4519 8
= 4736 0
+ 59 228
+ 69 273
= 4739 0
+ 64 228
+ 4526 273
= 4742 4536
refl 4741
law 4744
subst 4743 228 3770 3829 4745
+ 0 273
= 4739 4747
refl 4738
law 4749
subst 4748 59 64 4613 4750
subst 4740 4741 4714 4746 4751
spec 4632 0 4638
subst 4737 4738 4714 4752 4753
= 4499 64
refl 4708
law 4756
subst 4755 4489 4517 4653 4757
subst 4734 4735 4714 4754 4758
refl 4709
law 4760
subst 4733 4708 4714 4759 4761
subst 4713 4715 4661 4732 4762
refl 4710
law 4764
subst 4712 4709 4661 4763 4765
+ 0 4500
= 4501 4767
+ 3404 4709
refl 4769
law 4770
subst 4768 3404 1207 4581 4771
subst 4509 4710 4662 4766 4772
subst 4509 4662 4512 4707 4773
subst 4509 4512 4513 4659 4774
subst 4503 102 20 4508 4775
subst 4488 4489 116 4498 4776
mp 4483 4484 4777
intro 4778
mp 4480 304 4779
intro 4780
gen 4781
mp 105 304 4782
intro 4783
dne 4784
mp 4476 304 4785
intro 4786
gen 4787
mp 120 304 4788
intro 4789
dne 4790
intro 4791
intro 4792
gen 4793
gen 4794
gen 4795
gen 4796
mp 147 4472 4797
intro 4798
+ 221 101
+ 4800 0
= 4801 122
imp 4802 83
all 4803
imp 4804 83
+ 220 116
+ 4806 0
= 4807 4800
imp 4808 83
all 4809
imp 4810 83
+ 4800 11
= 4812 122
spec 4809 11 304
+ 4806 21
= 4815 3994
+ 4491 0
= 4815 4817
= 4815 0
+ 101 221
+ 8 4820
+ 0 4821
+ 4489 102
+ 4491 1140
= 0 4824
= 4824 0
+ 4517 3994
+ 4519 4520
= 4828 0
+ 0 4820
+ 8 4830
spec 4336 0 4337
spec 35 4820 4832
+ 221 3994
+ 8 4834
+ 220 4520
+ 20 4836
= 4837 28
= 4836 0
+ 0 4800
+ 8 4806
= 4841 11
spec 4651 101 4652
refl 4840
law 4844
subst 4842 4800 4820 4843 4845
+ 1233 11
+ 8 3360
= 4847 4848
all 4849
spec 37 221 304
spec 4850 0 4851
spec 3896 101 4852
subst 4839 4840 4830 4846 4853
refl 4835
law 4855
subst 4838 4834 4830 4854 4856
+ 4519 0
+ 20 265
= 4858 4859
+ 124 0
= 4861 4333
all 4862
spec 26 8 304
spec 4863 221 4864
spec 4860 3994 4865
subst 4829 4835 4831 4857 4866
subst 4829 4831 4822 4833 4867
+ 4517 102
+ 4519 1140
= 4870 4858
refl 4869
law 4872
subst 4871 102 3994 4078 4873
+ 0 1140
= 4824 4875
refl 4823
law 4877
subst 4876 4489 4517 4653 4878
subst 4826 4869 4827 4874 4879
subst 4826 4827 4822 4868 4880
subst 4825 4823 4822 4881 4878
+ 4820 16
+ 116 220
+ 4884 1231
= 4885 0
+ 0 4517
+ 101 4887
+ 8 4519
+ 116 4889
= 4890 0
+ 101 4517
+ 0 4892
+ 116 4519
+ 8 4894
= 4895 11
+ 116 28
+ 20 117
= 4897 4898
spec 4088 8 4089
spec 4899 221 4900
refl 4893
law 4902
subst 4896 4892 4821 4901 4903
+ 116 11
+ 8 117
= 4905 4906
spec 4088 0 4089
spec 4907 4517 4908
subst 4891 4893 4822 4904 4909
+ 221 16
+ 101 4911
+ 220 1231
+ 116 4913
= 4914 117
= 4913 0
+ 0 4489
+ 8 4491
= 4918 11
refl 4917
law 4920
subst 4919 4489 4517 4653 4921
spec 3896 8 4852
subst 4916 4917 4887 4922 4923
refl 4912
law 4925
subst 4915 4911 4887 4924 4926
+ 4884 0
+ 116 265
= 4928 4929
+ 4489 0
= 4931 4085
all 4932
spec 26 101 304
spec 4933 221 4934
spec 4930 16 4935
subst 4886 4912 4888 4927 4936
subst 4886 4888 4822 4910 4937
+ 4820 11
+ 4884 21
= 4940 4928
refl 4939
law 4942
subst 4941 11 16 4296 4943
+ 0 21
= 4815 4945
refl 4812
law 4947
subst 4946 4800 4820 4843 4948
subst 4819 4939 4883 4944 4949
subst 4819 4883 4822 4938 4950
subst 4819 4822 4823 4882 4951
subst 4818 102 20 4508 4952
subst 4816 4489 116 4498 4953
mp 4813 4814 4954
intro 4955
mp 4811 304 4956
intro 4957
gen 4958
mp 105 304 4959
intro 4960
dne 4961
mp 4805 304 4962
intro 4963
gen 4964
mp 120 304 4965
intro 4966
dne 4967
intro 4968
intro 4969
gen 4970
gen 4971
gen 4972
gen 4973
mp 134 4799 4974
intro 4975
= 3135 101
imp 4977 83
all 4978
imp 4979 83
= 4905 20
spec 4978 11 304
+ 221 21
= 4983 0
= 4983 16
= 0 116
= 0 3069
refl 1140
law 4988
subst 4987 1140 101 304 4989
refl 101
law 4991
subst 4986 101 1140 4990 4992
+ 0 4520
+ 1140 0
+ 3069 8
= 0 4996
= 4996 0
+ 4520 0
+ 20 221
+ 5000 8
= 5001 0
+ 8 3655
spec 35 116 4832
+ 20 4489
= 5005 28
spec 3797 0 3798
refl 4906
law 5008
subst 5006 117 3655 5007 5009
+ 5000 0
+ 20 3135
= 5011 5012
spec 4863 116 4864
spec 5013 0 5014
subst 5002 4906 5003 5010 5015
subst 5002 5003 4994 5004 5016
= 4996 16
spec 3797 8 3798
refl 4995
law 5020
subst 5018 1140 4520 5019 5021
subst 4998 4999 4994 5017 5022
subst 4997 4995 4994 5023 5021
+ 116 16
+ 221 1231
= 5026 0
+ 8 3069
= 5028 11
refl 4875
law 5030
subst 5029 1140 4520 5019 5031
spec 3897 0 3898
spec 4087 8 5033
subst 5027 4875 4994 5032 5034
= 4983 3135
refl 4905
law 5037
subst 5036 11 16 4296 5038
subst 4984 5025 4994 5035 5039
subst 4984 4994 4995 5024 5040
subst 4985 1140 101 4993 5041
subst 4984 102 20 4508 5042
mp 4981 4982 5043
intro 5044
mp 4980 304 5045
intro 5046
gen 5047
mp 105 304 5048
intro 5049
dne 5050
mp 1282 304 5051
intro 5052
gen 5053
mp 105 304 5054
intro 5055
dne 5056
intro 5057
intro 5058
gen 5059
gen 5060
gen 5061
mp 115 4976 5062
intro 5063
= 855 0
spec 95 1 304
= 2235 0
subst 5067 8 0 304 857
mp 5065 5066 5068
intro 5069
intro 5070
gen 5071
gen 5072
mp 100 5064 5073
intro 5074
spec 89 0 304
mp 6 5076 3954
intro 5077
gen 5078
mp 92 5075 5079
intro 5080
spec 84 1 304
mp 3 5082 736
intro 5083
gen 5084
mp 87 5081 5085
intro 5086
* 202 8
= 5088 0
* 0 21
* 8 202
= 5091 0
+ 3652 64
+ 1256 4526
= 5094 0
+ 70 64
+ 137 4526
= 5097 3759
spec 66 0 304
spec 65 8 5099
refl 5096
law 5101
subst 5098 64 59 5100 5102
+ 0 4526
= 5094 5104
spec 65 20 5099
refl 5093
law 5107
subst 5105 3652 70 5106 5108
subst 5095 5096 77 5103 5109
* 8 102
+ 1256 59
= 5111 5112
spec 74 0 304
spec 73 20 5114
spec 5113 8 5115
subst 5092 5093 77 5110 5116
* 202 0
* 0 202
= 5118 5119
spec 66 21 304
spec 5120 0 5121
subst 5089 5090 77 5117 5122
gen 5123
gen 5124
gen 5125
mp 81 5087 5126
intro 5127
* 20 4267
* 20 165
+ 69 5130
= 5129 5131
imp 72 5132
all 5133
* 8 2
* 8 1
+ 59 5136
= 5135 5137
ind 72
* 20 855
= 5140 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5144 5145
* 20 1
= 0 5147
mul0 8
law 5149
refl 5136
law 5151
subst 5148 5136 1 5150 5152
refl 5143
law 5154
subst 5146 1 5136 5153 5155
= 0 5144
add0 59
law 5158
subst 5157 5143 59 5159 5155
subst 5142 5143 5137 5156 5160
= 5140 70
refl 5135
law 5163
subst 5162 2 0 736 5164
subst 5141 59 5137 5161 5165
mp 5138 5139 5166
* 101 4280
= 5168 0
* 20 12
* 101 338
= 5171 0
+ 68 20
* 101 21
+ 5174 101
= 5175 0
+ 71 20
* 101 20
+ 5178 137
+ 5179 101
= 5180 0
+ 70 20
+ 69 5182
+ 137 101
+ 5178 5184
+ 5178 0
= 5185 5186
* 101 9
= 0 5188
mulS 20 0
law 5190
refl 5130
law 5192
subst 5189 5130 5182 5191 5193
refl 5183
law 5195
subst 5187 5182 5130 5194 5196
+ 5179 0
+ 5178 3759
= 5198 5199
* 116 101
+ 5201 8
+ 5202 0
+ 5201 11
= 5203 5204
all 5205
spec 26 69 304
spec 5206 70 5207
spec 5200 20 5208
subst 5181 5183 5131 5197 5209
= 5175 3994
refl 5173
law 5212
subst 5211 68 71 304 5213
subst 5176 5177 5131 5210 5214
mulS 20 11
law 5216
subst 5172 5173 5131 5215 5217
= 5168 4618
addS 8 0
law 5220
refl 5129
law 5222
subst 5219 4267 12 5221 5223
subst 5169 5170 5131 5218 5224
intro 5225
gen 5226
mp 5134 5167 5227
gen 5228
gen 5229
mp 75 5128 5230
intro 5231
* 8 165
* 165 8
= 5233 5234
imp 65 5235
all 5236
* 0 1
= 5238 51
ind 65
= 5136 0
= 0 401
refl 51
law 5243
subst 5242 51 1 869 5244
mul0 0
law 5246
subst 5241 1 51 5245 5247
mp 5239 5240 5248
* 20 9
= 5250 0
+ 59 8
+ 69 20
= 5253 0
+ 64 8
* 9 20
= 0 5256
spec 62 0 304
spec 61 8 5258
refl 5234
law 5260
subst 5257 5234 5255 5259 5261
= 5253 45
refl 5252
law 5264
subst 5263 59 64 304 5265
subst 5254 5255 5234 5262 5266
mulS 8 0
law 5268
subst 5251 5252 5234 5267 5269
intro 5270
gen 5271
mp 5237 5249 5272
gen 5273
mp 67 5232 5274
intro 5275
* 9 165
+ 5233 165
= 5277 5278
imp 61 5279
all 5280
* 165 1
+ 5238 1
= 5282 5283
ind 61
* 9 1
= 5286 0
+ 5136 1
= 0 5288
add0 5238
law 5290
refl 5283
law 5292
subst 5289 5283 5238 5291 5293
= 0 5136
refl 5238
law 5296
subst 5295 5238 1 5247 5297
subst 2502 5238 5283 5294 5298
mul0 165
law 5300
subst 5287 1 5283 5299 5301
mp 5284 5285 5302
* 148 9
= 5304 0
+ 58 9
* 148 8
+ 5307 148
= 5308 0
+ 60 9
+ 69 8
+ 5311 148
= 5312 0
+ 60 8
s 5314
+ 5311 20
s 5316
= 5317 0
+ 5252 0
s 5319
+ 5253 8
s 5321
= 5322 0
+ 5252 165
+ 5253 9
= 5325 4269
= 0 5250
refl 5233
law 5328
subst 5327 5233 5252 5269 5329
refl 5324
law 5331
subst 5326 5252 5233 5330 5332
= 0 5325
addS 5252 0
law 5335
subst 5334 5324 5320 5336 5332
subst 5323 5324 5278 5333 5337
= 5317 165
+ 5311 0
+ 5145 8
= 5340 5341
+ 5178 8
+ 5343 0
+ 5186 8
= 5344 5345
all 5346
spec 32 59 304
spec 5347 0 5348
spec 5342 8 5349
refl 5315
law 5351
subst 5339 5314 5319 5350 5352
subst 5318 5320 5278 5338 5353
addS 60 8
law 5355
subst 5313 5315 5278 5354 5356
= 5308 4273
refl 5306
law 5359
subst 5358 58 60 304 5360
subst 5309 5310 5278 5357 5361
mulS 9 0
law 5363
subst 5305 5306 5278 5362 5364
intro 5365
gen 5366
mp 5281 5303 5367
gen 5368
mp 63 5276 5369
intro 5370
* 54 165
= 5372 165
imp 56 5373
all 5374
* 54 1
= 5376 1
ind 56
mul0 54
law 5379
mp 5377 5378 5380
* 54 9
= 5382 0
= 404 0
s 812
s 767
= 5386 0
s 55
s 395
= 5389 165
refl 5388
law 5391
subst 5390 55 0 304 5392
= 5386 165
add0 55
law 5395
refl 5385
law 5397
subst 5394 812 55 5396 5398
subst 5387 5388 165 5393 5399
addS 55 1
law 5401
subst 5384 5385 165 5400 5402
mulS 54 0
law 5404
subst 5383 500 165 5403 5405
intro 5406
gen 5407
mp 5375 5381 5408
mp 57 5371 5409
intro 5410
* 1 165
= 5412 1
imp 52 5413
all 5414
* 1 1
= 5416 1
ind 52
mul0 1
law 5419
mp 5417 5418 5420
* 1 9
= 5422 0
= 597 0
add0 51
law 5425
subst 5424 51 1 304 5426
mulS 1 0
law 5428
subst 5423 648 1 5427 5429
intro 5430
gen 5431
mp 5415 5421 5432
mp 53 5411 5433
intro 5434
= 102 28
= 101 20
imp 5436 5437
= 117 11
imp 5439 1105
all 5440
spec 43 20 304
spec 5441 8 5442
spec 5438 0 5443
= 124 0
= 4379 0
spec 17 8 3968
subst 5446 16 11 5447 304
subst 5445 45 11 5448 4422
mp 39 5444 5449
intro 5450
gen 5451
gen 5452
gen 5453
mp 50 5435 5454
intro 5455
+ 20 165
= 5457 4267
imp 5458 40
imp 41 5459
all 5460
= 855 2
imp 5462 93
ind 41
subst 5067 2 0 736 304
subst 201 855 0 5465 4287
intro 5466
mp 5463 5464 5467
= 4374 12
inj 28 11
law 5470
+ 101 9
= 5472 0
subst 5473 4267 12 5221 304
= 0 5472
addS 20 0
law 5476
refl 5457
law 5478
subst 5475 5457 4374 5477 5479
subst 4377 5457 12 5474 5480
mp 5469 5471 5481
mp 39 304 5482
intro 5483
intro 5484
gen 5485
mp 5461 5468 5486
gen 5487
gen 5488
mp 44 5456 5489
intro 5490
+ 101 21
= 5492 0
+ 202 8
= 5494 0
+ 20 102
= 1299 5496
spec 4863 20 4864
spec 5497 0 5498
= 5494 16
spec 4390 8 4391
refl 22
law 5502
subst 5500 21 1231 5501 5503
subst 5495 1232 34 5499 5504
= 0 5494
+ 202 0
+ 101 28
= 5507 5508
= 4995 4905
all 5510
spec 26 20 304
spec 5511 8 5512
spec 5509 0 5513
subst 5506 22 23 5514 5503
subst 5493 22 34 5505 5515
gen 5516
gen 5517
gen 5518
mp 38 5491 5519
intro 5520
+ 20 16
+ 124 20
= 0 5523
spec 5511 0 5512
spec 4862 8 5525
refl 29
law 5527
subst 5524 29 5522 5526 5528
= 5492 102
refl 23
law 5531
subst 5530 11 16 4296 5532
subst 5493 5522 29 5529 5533
subst 5495 23 29 5534 5514
gen 5535
gen 5536
gen 5537
mp 33 5521 5538
intro 5539
+ 21 165
+ 20 4267
= 5541 5542
imp 24 5543
all 5544
+ 11 1
+ 8 2
= 5546 5547
ind 24
+ 21 1
= 5550 0
= 21 28
= 0 855
refl 2
law 5554
subst 5553 2 0 736 5555
refl 11
law 5557
subst 5552 0 2 5556 5558
add0 11
law 5560
subst 5551 11 5547 5559 5561
mp 5548 5549 5562
+ 202 9
= 5564 0
s 22
s 5494
= 5567 0
s 23
s 5492
= 5570 0
+ 20 12
+ 101 338
= 5573 102
= 0 4280
subst 5575 4267 12 5221 4343
refl 5572
law 5577
subst 5574 12 4267 5576 5578
= 0 5573
addS 20 11
law 5581
subst 5580 5572 5569 5582 5578
subst 5571 5572 5542 5579 5583
= 5567 165
refl 5566
law 5586
subst 5585 22 23 304 5587
subst 5568 5569 5542 5584 5588
addS 21 0
law 5590
subst 5565 5566 5542 5589 5591
intro 5592
gen 5593
mp 5545 5563 5594
gen 5595
gen 5596
mp 27 5540 5597
intro 5598
+ 165 8
= 4267 5600
imp 17 5601
all 5602
= 2 5
ind 17
= 0 849
refl 5
law 5607
subst 5606 5 0 3954 5608
subst 5065 0 5 5609 736
mp 5604 5605 5610
s 16
+ 9 20
= 0 5613
spec 14 0 304
spec 13 8 5615
refl 5600
law 5617
subst 5614 5600 5612 5616 5618
= 338 165
refl 12
law 5621
subst 5620 11 16 304 5622
subst 983 5612 5600 5619 5623
subst 4281 12 5600 5624 5221
intro 5625
gen 5626
mp 5603 5611 5627
gen 5628
mp 19 5599 5629
intro 5630
+ 9 165
s 4267
= 5632 5633
imp 13 5634
all 5635
+ 165 1
= 5637 3973
ind 13
+ 9 1
= 5640 0
subst 4234 0 2 5556 4256
add0 165
law 5643
subst 5641 165 3973 5642 5644
mp 5638 5639 5645
+ 148 9
= 5647 0
s 10
s 4282
= 5650 0
s 12
s 338
= 5653 165
refl 5652
law 5655
subst 5654 12 4267 5576 5656
= 5650 165
refl 5649
law 5659
subst 5658 10 12 304 5660
subst 5651 5652 5633 5657 5661
addS 9 0
law 5663
subst 5648 5649 5633 5662 5664
intro 5665
gen 5666
mp 5636 5646 5667
gen 5668
mp 15 5631 5669
intro 5670
+ 1 165
= 5672 165
imp 6 5673
all 5674
ind 6
mp 647 5676 742
+ 1 9
= 5678 0
s 5
s 849
= 5681 165
refl 5680
law 5683
subst 5682 5 0 304 5684
addS 1 0
law 5686
subst 5679 5680 165 5685 5687
intro 5688
gen 5689
mp 5675 5677 5690
mp 7 5671 5691
intro 5692
gen 736
mp 4 5693 5694"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False) → (((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((0 + n6) = 0) → False)) → False))) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → False) → ((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False))) → False)) → False) → (((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → False) → (((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → False)) → (((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → False) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → False) → ((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → ((∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))) → ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n3 + n6) = n4)) → (∃ n6 : Nat, ((0 + n6) = 0)))) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (((∃ n6 : Nat, ((n3 + n6) = n4)) → False) → (∃ n6 : Nat, ((n4 + n6) = n3))))) ∧ ((((∃ n6 : Nat, ((n0 + n6) = n1)) → False) → ((∃ n6 : Nat, ((n3 + n6) = n4)) → False)) ∧ (((∃ n6 : Nat, ((n0 + n6) = n1)) → False) → (((∃ n6 : Nat, ((n3 + n6) = n4)) → False) → (∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))))))))))))))))) :=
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
