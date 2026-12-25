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
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
* 57 93
= 171 25
* 92 1
= 173 33
= 2 57
imp 175 5
all 176
imp 177 5
= 2 92
imp 179 5
all 180
imp 181 5
imp 182 16
imp 178 183
all 184
= 2 89
imp 186 5
all 187
imp 188 5
= 2 93
imp 190 5
all 191
imp 192 5
imp 193 16
imp 189 194
all 195
= 80 89
imp 197 5
all 198
imp 199 5
= 80 0
imp 201 5
all 202
imp 203 5
* 9 33
* 39 25
= 205 206
= 89 0
= 93 1
imp 209 5
imp 208 210
imp 211 5
imp 207 212
imp 212 207
imp 214 5
imp 213 215
imp 216 5
imp 204 217
imp 200 218
imp 196 219
imp 185 220
imp 174 221
imp 97 222
imp 172 223
imp 91 224
imp 88 225
imp 84 226
all 227
all 228
all 229
all 230
all 231
all 232
all 233
all 234
all 235
all 236
= 171 39
= 96 25
* 89 0
* 240 134
* 93 1
* 129 242
= 241 243
imp 174 244
imp 239 245
imp 238 246
imp 91 247
all 248
all 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
* 93 0
= 259 14
= 0 14
imp 16 5
imp 261 262
imp 263 5
imp 196 264
imp 260 265
imp 200 266
all 267
all 268
all 269
imp 270 5
imp 258 271
imp 272 5
imp 273 5
imp 237 274
imp 275 5
imp 276 5
imp 170 277
imp 278 5"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 8 0
= 28 8
imp 118 92
all 119
imp 120 92
imp 117 121
all 122
all 123
v n3
+ 125 0
= 126 20
imp 127 92
all 128
imp 129 92
= 126 8
imp 131 92
all 132
imp 133 92
imp 121 134
imp 130 135
all 136
all 137
all 138
v n4
+ 140 0
= 141 125
imp 142 92
all 143
imp 144 92
+ 140 20
+ 146 0
+ 125 8
= 147 148
imp 149 92
all 150
imp 151 92
imp 121 152
imp 145 153
all 154
all 155
all 156
all 157
* 140 20
+ 159 0
* 125 8
= 160 161
imp 162 92
all 163
imp 164 92
imp 121 165
imp 145 166
all 167
all 168
all 169
all 170
+ 148 0
= 172 21
imp 173 92
all 174
imp 175 92
imp 176 130
all 177
all 178
all 179
s 20
+ 181 0
= 182 9
imp 183 92
all 184
imp 185 92
imp 121 186
all 187
all 188
= 10 8
imp 190 92
all 191
imp 192 92
imp 193 92
all 194
= 182 8
imp 196 92
all 197
imp 198 92
imp 117 92
imp 199 200
all 201
all 202
= 0 1
imp 204 92
s 0
= 8 206
imp 207 92
all 208
imp 209 92
imp 205 210
all 211
imp 121 92
= 11 20
imp 214 92
all 215
imp 216 92
imp 213 217
all 218
all 219
imp 200 199
imp 121 221
all 222
all 223
imp 217 117
imp 121 225
all 226
all 227
= 11 1
imp 229 204
all 230
all 231
* 20 206
* 8 206
= 233 234
imp 235 40
imp 130 236
all 237
all 238
all 239
all 236
all 241
all 242
imp 229 92
all 244
imp 245 92
imp 246 204
all 247
= 62 20
imp 249 92
all 250
imp 251 92
imp 252 252
imp 105 253
all 254
imp 255 92
imp 95 256
imp 257 92
imp 258 92
imp 105 259
imp 260 92
all 261
+ 54 0
= 263 8
imp 264 92
all 265
imp 266 92
imp 267 210
all 268
= 263 9
imp 270 92
all 271
imp 272 92
all 273
s 125
= 10 275
imp 276 92
all 277
imp 278 92
* 275 0
+ 280 8
= 281 20
imp 282 92
all 283
imp 284 92
imp 285 92
imp 279 286
imp 287 92
imp 288 92
all 289
imp 290 92
all 291
all 292
= 10 125
imp 294 92
all 295
imp 296 92
+ 72 0
= 298 125
imp 299 92
imp 297 300
imp 301 92
imp 302 92
all 303
imp 304 92
imp 305 92
all 306
imp 307 92
imp 267 308
all 309
all 310
= 20 1
= 0 125
imp 312 313
= 263 125
imp 315 92
all 316
imp 317 92
* 125 0
+ 319 8
= 320 140
imp 321 92
all 322
imp 323 92
imp 324 92
imp 297 325
imp 326 92
imp 318 327
imp 328 92
imp 314 329
imp 330 92
imp 302 331
all 332
all 333
all 334
all 335
= 8 1
= 0 20
imp 337 338
= 263 20
imp 340 92
all 341
imp 342 92
= 10 20
imp 344 92
all 345
imp 346 92
+ 73 8
= 348 125
imp 349 92
all 350
imp 351 92
imp 352 92
imp 347 353
imp 354 92
imp 343 355
imp 356 92
imp 339 357
imp 358 92
imp 359 92
all 360
imp 361 92
all 362
all 363
imp 186 121
all 365
all 366
= 62 125
imp 368 92
all 369
imp 370 92
= 62 140
imp 372 92
all 373
imp 374 92
imp 371 252
imp 375 376
all 377
imp 378 92
imp 252 379
imp 380 92
imp 381 92
imp 371 382
imp 383 92
imp 375 252
imp 371 385
all 386
imp 387 92
imp 371 388
imp 389 92
imp 390 92
imp 252 391
imp 392 92
imp 384 393
all 394
all 395
all 396
= 319 20
imp 398 92
all 399
imp 400 92
= 319 21
imp 402 92
all 403
imp 404 92
= 319 8
imp 406 92
all 407
imp 408 92
imp 405 409
imp 401 410
all 411
all 412
all 413
imp 405 401
imp 409 415
all 416
all 417
all 418
+ 20 161
+ 1 319
= 420 421
imp 422 92
all 423
imp 424 92
imp 425 92
all 426
imp 427 92
= 73 8
imp 429 92
all 430
imp 431 92
imp 428 432
all 433
all 434
v n5
* 436 8
+ 140 437
* 436 0
+ 125 439
= 438 440
imp 441 92
all 442
imp 443 92
imp 444 92
all 445
imp 446 92
+ 125 437
+ 20 439
= 448 449
imp 450 92
all 451
imp 452 92
imp 453 92
all 454
imp 455 92
= 438 449
imp 457 92
all 458
imp 459 92
imp 460 92
all 461
imp 462 92
imp 456 463
imp 447 464
all 465
all 466
all 467
all 468
* 140 8
+ 125 470
* 140 0
+ 20 472
= 471 473
imp 474 92
all 475
imp 476 92
imp 477 92
all 478
imp 479 92
+ 20 470
+ 125 472
= 481 482
imp 483 92
all 484
imp 485 92
imp 486 92
all 487
imp 488 92
imp 480 489
all 490
all 491
all 492
= 472 125
imp 494 92
all 495
imp 496 92
imp 480 456
imp 497 498
all 499
all 500
all 501
all 502
imp 432 428
all 504
all 505
= 62 436
imp 507 92
all 508
imp 509 92
imp 510 252
imp 375 511
all 512
imp 513 92
imp 375 514
imp 515 92
imp 516 92
imp 371 517
imp 518 92
imp 371 511
all 520
imp 521 92
imp 375 522
imp 523 92
imp 524 92
imp 252 525
imp 526 92
imp 519 527
imp 447 528
all 529
all 530
all 531
all 532
imp 312 337
= 10 140
imp 535 92
all 536
imp 537 92
* 125 20
+ 539 0
= 540 140
imp 541 92
imp 538 542
imp 543 92
imp 544 92
all 545
imp 546 92
imp 318 547
imp 548 92
imp 534 549
imp 550 92
imp 302 551
all 552
all 553
all 554
all 555
imp 337 204
imp 343 305
imp 558 92
imp 557 559
imp 560 92
imp 561 92
all 562
imp 563 92
all 564
all 565
imp 213 347
all 567
all 568
s 140
+ 570 0
s 436
= 571 572
imp 573 92
all 574
imp 575 92
* 570 8
+ 577 125
= 578 436
* 570 0
+ 580 20
= 581 436
imp 582 217
imp 579 583
imp 576 584
all 585
all 586
all 587
all 588
all 589
all 590
+ 275 0
= 592 436
imp 593 92
all 594
imp 595 92
* 140 125
+ 597 20
= 598 436
imp 599 92
imp 596 600
imp 601 92
= 10 436
imp 603 92
all 604
imp 605 92
+ 470 0
= 607 436
imp 608 92
imp 606 609
imp 610 92
= 125 8
= 20 0
imp 613 92
imp 612 614
imp 615 92
imp 611 616
imp 602 617
all 618
all 619
all 620
all 621
all 622
all 623
imp 331 302
imp 551 625
imp 318 626
all 627
all 628
all 629
all 630
imp 331 299
imp 551 632
all 633
all 634
all 635
all 636
+ 140 319
= 420 638
imp 639 92
all 640
imp 641 92
imp 642 92
all 643
imp 644 92
imp 359 645
all 646
all 647
all 648
= 125 1
= 8 20
imp 650 651
= 263 140
imp 653 92
all 654
imp 655 92
= 182 140
imp 657 92
all 658
imp 659 92
+ 472 20
= 661 125
imp 662 92
all 663
imp 664 92
imp 665 92
imp 660 666
imp 667 92
imp 656 668
imp 669 92
imp 652 670
imp 671 92
imp 510 385
all 673
imp 674 92
imp 371 675
imp 676 92
imp 677 92
imp 375 678
imp 679 92
imp 527 680
imp 672 681
all 682
all 683
all 684
all 685
= 28 125
imp 687 92
all 688
imp 689 92
imp 384 92
all 691
imp 692 92
imp 690 693
all 694
all 695
all 696
all 693
all 698
imp 432 409
imp 401 700
all 701
all 702
all 703
* 539 0
= 705 161
imp 706 92
all 707
imp 708 92
imp 432 709
all 710
all 711
all 712
imp 312 92
imp 709 432
imp 714 715
all 716
all 717
all 718
= 319 436
imp 720 92
all 721
imp 722 92
= 319 140
imp 724 92
all 725
imp 726 92
v n6
= 62 728
imp 729 92
all 730
imp 731 92
imp 510 375
imp 732 733
all 734
imp 735 92
imp 727 736
imp 737 92
imp 738 92
imp 723 739
imp 740 92
* 20 436
= 62 742
imp 743 92
all 744
imp 745 92
* 20 140
= 62 747
imp 748 92
all 749
imp 750 92
* 20 125
= 62 752
imp 753 92
all 754
imp 755 92
imp 751 756
imp 746 757
imp 741 758
all 759
all 760
all 761
all 762
all 763
imp 117 432
all 765
all 766
= 0 54
imp 252 768
imp 371 769
all 770
= 58 20
imp 772 92
all 773
imp 774 92
= 62 54
imp 776 92
all 777
imp 778 92
imp 252 779
imp 371 780
all 781
imp 782 92
imp 100 783
imp 784 92
imp 785 92
imp 775 786
imp 787 92
imp 771 788
all 789
all 790
= 319 72
imp 792 92
all 793
imp 794 92
imp 401 795
all 796
all 797
all 798
imp 371 768
imp 252 800
all 801
= 62 539
imp 803 92
all 804
imp 805 92
imp 806 371
imp 371 806
imp 808 92
imp 807 809
imp 810 92
imp 802 811
all 812
all 813
all 814
imp 375 768
imp 252 816
all 817
imp 806 252
imp 252 806
imp 820 92
imp 819 821
imp 822 92
imp 818 823
all 824
all 825
all 826
imp 375 769
all 828
imp 771 829
imp 401 830
all 831
all 832
all 833
imp 771 802
all 835
all 836
= 28 72
imp 838 92
all 839
imp 840 92
imp 267 841
all 842
all 843
imp 205 121
imp 432 845
all 846
all 847
= 51 8
imp 849 92
all 850
imp 851 92
imp 852 204
all 853
imp 252 117
imp 432 855
all 856
all 857
imp 779 768
all 859
imp 199 92
imp 861 217
all 862
all 863
= 571 125
imp 865 92
all 866
imp 867 92
s 159
+ 869 0
= 870 161
imp 871 92
all 872
imp 873 92
imp 121 874
imp 343 875
imp 868 876
all 877
all 878
all 879
all 880
imp 510 816
all 882
= 161 73
= 472 8
imp 885 92
all 886
imp 887 92
imp 884 888
imp 883 889
all 890
all 891
all 892
all 893
= 263 72
imp 895 92
all 896
imp 897 92
imp 267 898
imp 343 899
all 900
all 901
imp 510 800
all 903
imp 829 904
imp 432 905
imp 497 906
all 907
all 908
all 909
all 910
= 73 140
imp 912 92
all 913
imp 914 92
= 73 125
imp 916 92
all 917
imp 918 92
imp 375 371
imp 510 920
all 921
imp 922 92
imp 919 923
imp 924 92
imp 925 92
imp 915 926
imp 927 92
* 8 20
* 929 0
* 8 140
= 930 931
imp 932 92
all 933
imp 934 92
* 8 125
= 930 936
imp 937 92
all 938
imp 939 92
all 758
imp 941 92
imp 940 942
imp 943 92
imp 944 92
imp 935 945
imp 946 92
imp 928 947
all 948
all 949
all 950
all 951
+ 125 20
= 953 11
imp 613 954
imp 612 955
all 956
all 957
all 958
all 959
= 206 263
all 961
* 1 20
+ 963 0
= 8 964
imp 117 965
all 966
all 967
all 968
+ 728 436
= 970 20
+ 140 125
= 972 8
* 728 0
+ 974 140
+ 439 125
+ 975 976
= 977 348
imp 973 978
imp 971 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
= 62 597
imp 988 92
all 989
imp 990 92
imp 991 769
all 992
imp 771 993
imp 829 994
all 995
all 996
all 997
imp 375 800
all 999
imp 510 769
all 1001
* 436 140
= 62 1003
imp 1004 92
all 1005
imp 1006 92
imp 806 768
imp 1007 1008
all 1009
imp 829 1010
imp 1002 1011
imp 1000 1012
imp 904 1013
all 1014
all 1015
all 1016
all 1017
= 72 140
imp 916 771
imp 1019 1020
imp 318 1021
imp 741 1022
all 1023
all 1024
all 1025
all 1026
all 1027
= 72 73
imp 1029 117
imp 318 1030
all 1031
all 1032
all 1033
= 319 929
imp 1035 616
imp 267 1036
imp 318 1037
imp 771 1038
imp 883 1039
all 1040
all 1041
all 1042
all 1043
= 263 728
imp 1045 92
all 1046
imp 1047 92
= 263 436
imp 1049 92
all 1050
imp 1051 92
* 436 125
v n9
= 1053 1054
* 436 20
v n8
= 1056 1057
v n7
= 470 1059
= 472 728
* 1054 728
* 1059 1057
= 1062 1063
imp 1064 1035
imp 1035 1064
imp 1066 92
imp 1065 1067
imp 1068 92
imp 1061 1069
imp 1060 1070
imp 1058 1071
imp 1055 1072
imp 1052 1073
imp 1048 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
imp 1064 616
imp 616 1064
imp 1087 92
imp 1086 1088
imp 1089 92
imp 267 1090
imp 318 1091
imp 771 1092
imp 883 1093
imp 1061 1094
imp 1060 1095
imp 1058 1096
imp 1055 1097
imp 1052 1098
imp 1048 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
= 1056 1059
= 470 1057
* 1059 728
* 161 1113
* 1054 1057
* 1115 73
= 1114 1116
imp 1061 1117
imp 1112 1118
imp 1111 1119
imp 1055 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
= 72 1
imp 768 92
imp 337 1133
imp 1134 92
imp 771 1135
imp 1132 1136
imp 318 1137
all 1138
all 1139
all 1140
imp 1141 92
imp 1131 1142
imp 1143 92
imp 1144 92
imp 1110 1145
imp 1146 92
v n11
= 62 1148
imp 1149 92
all 1150
imp 1151 92
= 62 1054
imp 1153 92
all 1154
imp 1155 92
imp 1156 768
imp 1152 1157
all 1158
v n10
= 62 1160
imp 1161 92
all 1162
imp 1163 92
= 62 1057
imp 1165 92
all 1166
imp 1167 92
imp 1168 768
imp 1164 1169
all 1170
= 974 1160
imp 1172 92
all 1173
imp 1174 92
= 974 1059
imp 1176 92
all 1177
imp 1178 92
= 62 1059
imp 1180 92
all 1181
imp 1182 92
imp 1168 1183
imp 1152 1184
all 1185
imp 1186 92
imp 1179 1187
imp 1188 92
imp 1189 92
imp 1175 1190
imp 1191 92
= 439 1054
imp 1193 92
all 1194
imp 1195 92
= 439 1057
imp 1197 92
all 1198
imp 1199 92
imp 1156 732
imp 1164 1201
all 1202
imp 1203 92
imp 1200 1204
imp 1205 92
imp 1206 92
imp 1196 1207
imp 1208 92
= 159 1057
= 439 728
* 728 436
* 1212 0
* 1160 1054
= 1213 1214
imp 1215 92
all 1216
imp 1217 92
* 1057 1059
= 1213 1219
imp 1220 92
all 1221
imp 1222 92
* 1148 1160
= 62 1224
imp 1225 92
all 1226
imp 1227 92
= 62 1115
imp 1229 92
all 1230
imp 1231 92
= 62 1113
imp 1233 92
all 1234
imp 1235 92
imp 1232 1236
imp 1228 1237
all 1238
imp 1239 92
imp 1223 1240
imp 1241 92
imp 1242 92
imp 1218 1243
imp 1244 92
imp 1245 92
imp 1010 1246
imp 1247 92
imp 1211 1248
imp 1060 1249
imp 1210 1250
imp 1055 1251
imp 1052 1252
imp 1048 1253
imp 1209 1254
imp 1192 1255
imp 1171 1256
imp 1159 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
hyp
imp 732 816
all 1270
imp 732 769
all 1272
= 62 1212
imp 1274 92
all 1275
imp 1276 92
= 62 159
imp 1278 92
all 1279
imp 1280 92
imp 1281 768
imp 1277 1282
all 1283
imp 1002 1284
imp 1273 1285
imp 883 1286
imp 1271 1287
imp 1183 800
all 1289
imp 732 800
all 1291
imp 1183 769
all 1293
imp 1236 1008
all 1295
imp 1273 1296
imp 1294 1297
imp 1292 1298
imp 1290 1299
all 1300
imp 1168 800
all 1302
imp 1168 769
all 1304
* 1057 140
= 62 1306
imp 1307 92
all 1308
imp 1309 92
imp 1310 1008
all 1311
imp 829 1312
imp 1305 1313
imp 1000 1314
imp 1303 1315
all 1316
all 1317
spec 1017 125 1269
spec 1318 20 1319
spec 1301 8 1320
spec 1288 0 1321
= 73 1057
imp 1323 92
all 1324
imp 1325 92
= 472 1160
imp 1327 92
all 1328
imp 1329 92
= 439 1148
imp 1331 92
all 1332
imp 1333 92
v n12
= 62 1335
imp 1336 92
all 1337
imp 1338 92
imp 1339 769
all 1340
imp 1341 1271
imp 409 1342
imp 1334 1343
= 974 1335
imp 1345 92
all 1346
imp 1347 92
v n13
= 62 1349
imp 1350 92
all 1351
imp 1352 92
imp 1353 769
all 1354
imp 1355 1290
imp 432 1356
imp 1348 1357
all 1358
* 1059 0
= 1360 125
imp 1361 92
all 1362
imp 1363 92
imp 829 1303
imp 432 1365
imp 1364 1366
all 1367
all 1368
spec 910 125 1269
spec 1369 1054 1370
spec 1359 8 1371
spec 1344 1059 1372
* 125 436
= 1374 1054
spec 1328 436 1269
* 140 728
= 1377 0
* 728 140
= 0 1379
* 0 728
= 974 1381
spec 69 436 1269
spec 1382 125 1383
refl 1053
law 1385
subst 1380 1053 1374 1384 1386
subst 1378 1053 1054 1269 1387
mp 1375 1376 1388
intro 1389
mp 1330 1373 1390
= 931 1059
spec 1324 140 1269
= 742 0
= 0 1056
* 0 436
= 439 1396
spec 69 140 1269
spec 1397 8 1398
refl 470
law 1400
subst 1395 470 931 1399 1401
subst 1394 470 1059 1269 1402
mp 1392 1393 1403
intro 1404
mp 1326 1391 1405
mp 1159 1406 1269
mp 904 1322 1407
= 974 1054
imp 1409 92
all 1410
imp 1411 92
imp 1164 1183
imp 1152 1413
all 1414
imp 1415 92
imp 1412 1416
imp 1417 92
imp 1418 92
imp 1175 1419
imp 1420 92
imp 1197 1002
imp 1055 1422
imp 1048 1423
imp 1421 1424
= 1360 1148
imp 1426 92
all 1427
imp 1428 92
= 1360 1160
imp 1430 92
all 1431
imp 1432 92
imp 1152 1168
imp 1339 1434
all 1435
imp 1436 92
imp 1433 1437
imp 1438 92
imp 1439 92
imp 1429 1440
imp 1441 92
= 263 1059
imp 1443 92
all 1444
imp 1445 92
* 728 8
= 1447 1160
imp 1409 771
imp 1448 1449
imp 1446 1450
imp 1442 1451
all 1452
= 319 1335
imp 1454 92
all 1455
imp 1456 92
= 319 1148
imp 1458 92
all 1459
imp 1460 92
imp 1339 375
imp 1353 1462
all 1463
imp 1464 92
imp 1461 1465
imp 1466 92
imp 1467 92
imp 1457 1468
imp 1469 92
= 72 1148
= 73 1160
imp 1472 771
imp 1471 1473
imp 318 1474
imp 1470 1475
all 1476
all 1477
= 319 1349
imp 1479 92
all 1480
imp 1481 92
v n14
= 62 1483
imp 1484 92
all 1485
imp 1486 92
imp 1487 733
all 1488
imp 1489 92
imp 727 1490
imp 1491 92
imp 1492 92
imp 1482 1493
imp 1494 92
= 72 1335
imp 1496 1020
imp 318 1497
imp 1495 1498
all 1499
all 1500
all 1501
spec 1027 1057 1269
spec 1502 1059 1503
spec 1478 140 1504
spec 1453 20 1505
spec 1425 8 1506
mp 1209 1507 1269
mp 1052 1508 1269
mp 1210 1509 1269
mp 1060 1510 1269
mp 1000 1408 1511
= 1360 1057
imp 1513 92
all 1514
imp 1515 92
imp 1156 1168
imp 1339 1517
all 1518
imp 1519 92
imp 1516 1520
imp 1521 92
imp 1522 92
imp 1429 1523
imp 1524 92
= 1379 1160
imp 1176 1273
imp 1526 1527
imp 1446 1528
imp 1525 1529
* 1057 0
= 1531 1335
imp 1532 92
all 1533
imp 1534 92
= 1531 1054
imp 1536 92
all 1537
imp 1538 92
imp 1164 1156
imp 1353 1540
all 1541
imp 1542 92
imp 1539 1543
imp 1544 92
imp 1545 92
imp 1535 1546
imp 1547 92
= 263 1057
imp 1549 92
all 1550
imp 1551 92
* 1059 8
= 1553 1148
imp 1513 771
imp 1554 1555
imp 1552 1556
imp 1548 1557
all 1558
= 319 1160
imp 1560 92
all 1561
imp 1562 92
imp 1152 375
imp 1487 1564
all 1565
imp 1566 92
imp 1563 1567
imp 1568 92
imp 1569 92
imp 1482 1570
imp 1571 92
= 73 1054
imp 1573 771
imp 1496 1574
imp 318 1575
imp 1572 1576
all 1577
all 1578
= 319 1483
imp 1580 92
all 1581
imp 1582 92
v n15
= 62 1584
imp 1585 92
all 1586
imp 1587 92
imp 1588 733
all 1589
imp 1590 92
imp 727 1591
imp 1592 92
imp 1593 92
imp 1583 1594
imp 1595 92
= 72 1349
imp 1597 1020
imp 318 1598
imp 1596 1599
all 1600
all 1601
all 1602
spec 1027 1054 1269
spec 1603 728 1604
spec 1579 436 1605
spec 1559 125 1606
spec 1530 0 1607
mp 1192 1608 1269
mp 1048 1609 1269
mp 1055 1610 1269
mp 1211 1611 1269
mp 1002 1512 1612
= 319 1054
imp 1614 92
all 1615
imp 1616 92
imp 1152 769
all 1618
imp 1619 904
imp 432 1620
imp 1330 1621
imp 1341 1292
imp 432 1623
imp 1334 1624
all 1625
= 974 125
imp 1627 92
all 1628
imp 1629 92
imp 829 1290
imp 432 1631
imp 1630 1632
all 1633
all 1634
spec 910 20 1269
spec 1635 1057 1636
spec 1626 0 1637
spec 1622 728 1638
= 747 1057
spec 1615 140 1269
= 1374 0
= 0 1053
spec 1397 20 1398
refl 159
law 1645
subst 1643 159 747 1644 1646
subst 1642 159 1057 1269 1647
mp 1640 1641 1648
intro 1649
mp 1617 1639 1650
= 1396 728
spec 1181 436 1269
* 8 728
= 1654 0
= 0 1447
spec 1382 0 1383
refl 439
law 1658
subst 1656 439 1396 1657 1659
subst 1655 439 728 1269 1660
mp 1652 1653 1661
intro 1662
mp 1183 1651 1663
mp 1171 1664 1269
mp 829 1613 1665
mp 1010 1269 1666
* 1335 1148
= 62 1668
imp 1669 92
all 1670
imp 1671 92
= 62 1214
imp 1673 92
all 1674
imp 1675 92
imp 1676 252
imp 1672 1677
all 1678
imp 1679 92
imp 1232 1680
imp 1681 92
imp 1682 92
imp 1228 1683
imp 1684 92
* 1003 54
* 1212 54
= 1687 0
* 140 436
= 0 1212
spec 1382 140 1383
refl 1003
law 1692
subst 1690 1003 1689 1691 1693
* 1689 54
spec 56 1689 1269
= 1687 55
refl 1686
law 1698
subst 1697 1003 1689 1691 1699
subst 1688 1695 1689 1696 1700
subst 1688 1689 1003 1694 1701
* 1113 54
* 1703 0
= 1704 1224
imp 1705 92
all 1706
imp 1707 92
= 1704 8
imp 1709 92
all 1710
imp 1711 92
* 1219 54
= 62 1713
imp 1714 92
all 1715
imp 1716 92
imp 252 1717
imp 1672 1718
all 1719
imp 1720 92
imp 1712 1721
imp 1722 92
imp 1723 92
imp 1708 1724
imp 1725 92
* 1003 62
* 1212 72
= 1728 0
* 470 439
* 1056 1447
= 1731 0
* 1059 439
* 1057 1447
= 1734 1531
refl 1733
law 1736
subst 1735 439 728 1269 1737
* 0 1447
= 1731 1739
refl 1730
law 1741
subst 1740 470 1059 1269 1742
subst 1732 1733 1113 1738 1743
* 8 1689
* 0 1745
= 0 1731
* 931 1396
* 742 1654
= 1749 0
* 0 1689
* 8 1751
* 436 728
* 8 1753
* 20 1754
= 1755 0
* 67 1689
* 8 73
= 930 1758
spec 89 0 1269
spec 88 8 1760
spec 1759 1689 1761
* 62 1689
* 72 1753
* 0 1753
= 1764 1765
* 0 20
= 73 1767
spec 69 8 1269
spec 1768 0 1769
refl 1763
law 1771
subst 1766 62 67 1770 1772
= 0 1764
* 161 0
* 125 62
= 1775 1776
all 1777
spec 89 8 1269
spec 1778 0 1779
spec 87 1689 1780
subst 1774 1763 1752 1781 1772
subst 1756 1763 1757 1773 1782
subst 1756 1757 1746 1762 1783
* 140 1396
* 8 1785
* 436 1654
* 20 1787
= 1788 73
= 1787 0
* 0 140
* 1791 436
* 8 436
* 1793 0
* 8 439
= 1794 1795
spec 88 140 1760
spec 1796 436 1797
* 472 436
* 437 728
= 1800 1381
spec 1397 0 1398
refl 1799
law 1803
subst 1801 472 1791 1802 1804
= 0 1800
* 437 0
* 436 62
= 1807 1808
* 1447 0
* 728 62
= 1810 1811
all 1812
spec 89 140 1269
spec 1813 0 1814
spec 1809 436 1815
subst 1806 1799 1785 1816 1804
subst 1790 1799 1792 1805 1817
subst 1790 1792 1751 1798 1818
refl 1786
law 1820
subst 1789 1785 1751 1819 1821
* 742 0
* 20 439
= 1823 1824
spec 1778 140 1779
spec 1825 1396 1826
subst 1750 1786 1752 1822 1827
subst 1750 1752 1746 1784 1828
* 931 439
* 742 1447
= 1831 1823
refl 1830
law 1833
subst 1832 439 1396 1657 1834
subst 1740 470 931 1399 1742
subst 1732 1830 1748 1835 1836
subst 1732 1748 1746 1829 1837
subst 1747 1730 1746 1838 1742
* 1689 67
* 1753 929
= 1841 0
* 0 1793
* 140 1843
* 20 728
* 8 1845
* 436 1846
= 1847 0
* 140 1793
* 0 1849
* 436 1845
* 8 1851
= 1852 62
= 1851 0
* 931 436
spec 1825 436 1826
* 470 436
* 1056 728
= 1858 1381
refl 1857
law 1860
subst 1859 470 931 1399 1861
= 0 1858
* 1056 0
* 436 73
= 1864 1865
spec 1813 8 1814
spec 1866 436 1867
subst 1863 1857 1849 1868 1861
subst 1854 1857 1855 1862 1869
subst 1854 1855 1745 1856 1870
refl 1850
law 1872
subst 1853 1849 1745 1871 1873
* 1791 1793
spec 1796 1793 1797
* 472 1793
* 437 1845
* 0 1845
= 1878 1879
refl 1877
law 1881
subst 1880 472 1791 1802 1882
= 0 1878
spec 1809 1793 1815
subst 1884 1877 1844 1885 1882
subst 1848 1877 1875 1883 1886
subst 1848 1875 1850 1876 1887
subst 1848 1850 1746 1874 1888
* 436 67
* 140 1890
* 728 929
* 436 1892
= 1893 439
= 1892 0
* 0 437
* 728 20
* 8 1897
= 1898 62
spec 1382 8 1383
refl 1896
law 1901
subst 1899 437 1793 1900 1902
* 1396 8
* 1654 0
* 8 974
= 1905 1906
spec 88 436 1760
spec 1907 8 1908
* 439 8
* 1447 20
= 1911 1767
refl 1910
law 1913
subst 1912 439 1396 1657 1914
= 0 1911
* 1553 0
* 1059 62
= 1917 1918
all 1919
spec 89 436 1269
spec 1920 0 1921
spec 1812 8 1922
subst 1916 1910 1890 1923 1914
subst 1895 1910 1904 1915 1924
subst 1895 1904 1896 1909 1925
subst 1895 1896 1843 1903 1926
refl 1891
law 1928
subst 1894 1890 1843 1927 1929
* 1753 0
* 436 974
= 1931 1932
spec 1813 436 1814
spec 1933 67 1934
subst 1842 1891 1844 1930 1935
subst 1842 1844 1746 1889 1936
* 1689 62
* 1753 72
= 1939 1931
refl 1938
law 1941
subst 1940 62 67 1770 1942
* 0 72
= 1728 1944
refl 1727
law 1946
subst 1945 1003 1689 1691 1947
subst 1729 1938 1840 1943 1948
subst 1729 1840 1746 1937 1949
subst 1729 1746 1730 1839 1950
subst 1729 1730 1113 1744 1951
* 1113 539
= 1704 1953
imp 1954 92
all 1955
imp 1956 92
* 1219 597
= 62 1958
imp 1959 92
all 1960
imp 1961 92
imp 1962 1717
imp 252 1963
all 1964
imp 1965 92
imp 1957 1966
imp 1967 92
imp 1968 92
imp 1712 1969
imp 1970 92
* 1003 539
* 1212 597
= 1973 0
* 1053 159
* 1379 1053
= 1976 0
* 1054 159
* 1160 1053
* 1160 0
= 1979 1980
refl 1978
law 1982
subst 1981 159 1057 1269 1983
* 0 1053
= 1976 1985
refl 1975
law 1987
subst 1986 1053 1054 1269 1988
subst 1977 1978 1115 1984 1989
* 125 1689
* 20 1991
= 0 1976
* 1374 747
* 1377 1374
= 1995 0
* 20 1689
* 125 1997
* 125 1753
* 140 1999
= 2000 0
* 752 1689
* 125 140
* 2003 0
* 125 472
= 2004 2005
* 470 0
* 140 62
= 2007 2008
all 2009
spec 89 20 1269
spec 2010 125 2011
spec 2006 1689 2012
* 539 1689
* 597 1753
= 2015 1765
= 472 1791
spec 69 125 1269
spec 2017 20 2018
refl 2014
law 2020
subst 2016 539 752 2019 2021
= 0 2015
* 597 0
* 140 319
= 2024 2025
all 1809
spec 89 125 1269
spec 2027 20 2028
spec 2026 1689 2029
subst 2023 2014 1998 2030 2021
subst 2001 2014 2002 2022 2031
subst 2001 2002 1992 2013 2032
* 436 747
* 125 2034
* 728 1374
* 140 2036
= 2037 472
= 2036 0
* 20 1003
* 125 1212
= 2041 319
refl 2040
law 2043
subst 2042 1003 1689 1691 2044
* 742 140
* 125 728
* 2047 0
* 125 974
= 2048 2049
spec 2010 436 2011
spec 2050 140 2051
* 1056 140
* 728 125
* 2054 436
= 2055 1396
spec 1382 20 1383
refl 2053
law 2058
subst 2056 1056 742 2057 2059
= 0 2055
* 2054 0
* 728 319
= 2062 2063
spec 1920 20 1921
spec 2064 140 2065
subst 2061 2053 2034 2066 2059
subst 2039 2053 2046 2060 2067
subst 2039 2046 2040 2052 2068
subst 2039 2040 1997 2045 2069
refl 2035
law 2071
subst 2038 2034 1997 2070 2072
* 1377 0
* 140 974
= 2074 2075
spec 2027 436 2028
spec 2076 747 2077
subst 1996 2035 1998 2073 2078
subst 1996 1998 1992 2033 2079
* 1374 159
* 1377 1053
= 2082 2074
refl 2081
law 2084
subst 2083 159 747 1644 2085
subst 1986 1053 1374 1384 1988
subst 1977 2081 1994 2086 2087
subst 1977 1994 1992 2080 2088
subst 1993 1975 1992 2089 1988
* 1689 752
* 1753 2003
= 2092 0
* 20 1374
* 140 2094
* 125 1377
* 436 2096
= 2097 0
* 140 1374
* 20 2099
* 436 1377
* 125 2101
= 2102 319
= 2101 0
* 2003 436
* 1689 0
* 140 439
= 2106 2107
spec 2027 140 2028
spec 2108 436 2109
* 597 436
* 1003 728
= 2112 1381
spec 1397 125 1398
refl 2111
law 2115
subst 2113 597 2003 2114 2116
= 0 2112
* 1003 0
* 436 472
= 2119 2120
spec 1813 125 1814
spec 2121 436 2122
subst 2118 2111 2099 2123 2116
subst 2104 2111 2105 2117 2124
subst 2104 2105 1991 2110 2125
refl 2100
law 2127
subst 2103 2099 1991 2126 2128
* 747 1374
* 1374 0
* 125 439
= 2131 2132
spec 2010 140 2011
spec 2133 1374 2134
* 159 1374
* 1053 1377
* 0 1377
= 2137 2138
refl 2136
law 2140
subst 2139 159 747 1644 2141
= 0 2137
* 1053 0
* 436 319
= 2144 2145
spec 1813 20 1814
spec 2146 1374 2147
subst 2143 2136 2095 2148 2141
subst 2098 2136 2130 2142 2149
subst 2098 2130 2100 2135 2150
subst 2098 2100 1992 2129 2151
* 436 752
* 140 2153
* 728 2003
* 436 2155
= 2156 439
= 2155 0
* 20 1053
* 125 1379
= 2160 319
refl 2159
law 2162
subst 2161 1053 1374 1384 2163
* 742 125
spec 2050 125 2051
* 1056 125
* 2054 140
= 2168 1791
refl 2167
law 2170
subst 2169 1056 742 2057 2171
= 0 2168
spec 2064 125 2065
subst 2173 2167 2153 2174 2171
subst 2158 2167 2165 2172 2175
subst 2158 2165 2159 2166 2176
subst 2158 2159 2094 2164 2177
refl 2154
law 2179
subst 2157 2153 2094 2178 2180
spec 1933 752 1934
subst 2093 2154 2095 2181 2182
subst 2093 2095 1992 2152 2183
* 1689 539
* 1753 597
= 2186 1931
refl 2185
law 2188
subst 2187 539 752 2019 2189
* 0 597
= 1973 2191
refl 1972
law 2193
subst 2192 1003 1689 1691 2194
subst 1974 2185 2091 2190 2195
subst 1974 2091 1992 2184 2196
subst 1974 1992 1975 2090 2197
subst 1974 1975 1115 1990 2198
= 58 597
imp 2200 92
all 2201
imp 2202 92
= 58 72
imp 2204 92
all 2205
imp 2206 92
imp 806 779
imp 1007 2208
all 2209
imp 2210 92
imp 2207 2211
imp 2212 92
imp 2213 92
imp 2203 2214
imp 2215 92
= 58 1003
imp 2217 92
all 2218
imp 2219 92
= 58 539
imp 2221 92
all 2222
imp 2223 92
imp 991 779
imp 1277 2225
all 2226
imp 2227 92
imp 2224 2228
imp 2229 92
imp 2230 92
imp 2220 2231
imp 2232 92
* 8 54
* 2234 0
* 8 1003
= 2235 2236
imp 2237 92
all 2238
imp 2239 92
* 8 539
= 2235 2241
imp 2242 92
all 2243
imp 2244 92
* 20 1212
= 62 2246
imp 2247 92
all 2248
imp 2249 92
* 20 597
= 62 2251
imp 2252 92
all 2253
imp 2254 92
* 20 54
= 62 2256
imp 2257 92
all 2258
imp 2259 92
imp 2255 2260
imp 2250 2261
all 2262
imp 2263 92
imp 2245 2264
imp 2265 92
imp 2266 92
imp 2240 2267
imp 2268 92
imp 2233 2269
= 73 1212
imp 2271 92
all 2272
imp 2273 92
= 73 597
imp 2275 92
all 2276
imp 2277 92
imp 1007 371
imp 1236 2279
all 2280
imp 2281 92
imp 2278 2282
imp 2283 92
imp 2284 92
imp 2274 2285
imp 2286 92
* 8 1212
= 930 2288
imp 2289 92
all 2290
imp 2291 92
* 8 597
= 930 2293
imp 2294 92
all 2295
imp 2296 92
* 20 1113
= 62 2298
imp 2299 92
all 2300
imp 2301 92
= 62 2040
imp 2303 92
all 2304
imp 2305 92
imp 2306 756
imp 2302 2307
all 2308
imp 2309 92
imp 2297 2310
imp 2311 92
imp 2312 92
imp 2292 2313
imp 2314 92
imp 2287 2315
all 2316
= 73 1113
imp 2318 92
all 2319
imp 2320 92
= 62 1219
imp 2322 92
all 2323
imp 2324 92
imp 2325 920
all 2326
imp 2327 92
imp 919 2328
imp 2329 92
imp 2330 92
imp 2321 2331
imp 2332 92
* 8 1113
= 930 2334
imp 2335 92
all 2336
imp 2337 92
* 20 1219
= 62 2339
imp 2340 92
all 2341
imp 2342 92
imp 2343 757
all 2344
imp 2345 92
imp 940 2346
imp 2347 92
imp 2348 92
imp 2338 2349
imp 2350 92
imp 2333 2351
all 2352
all 2353
spec 951 539 1269
spec 2354 62 2355
spec 2317 54 2356
spec 2270 1003 2357
imp 1277 769
all 2359
imp 1277 780
all 2361
imp 2362 92
imp 100 2363
imp 2364 92
imp 2365 92
imp 2220 2366
imp 2367 92
imp 2360 2368
spec 790 539 1269
spec 2369 62 2370
mp 1010 2371 1666
mp 2216 2358 2372
subst 1971 1972 1115 2199 2373
subst 1726 1727 1113 1952 2374
subst 1685 1686 1003 1702 2375
mp 1245 1667 2376
intro 2377
intro 2378
intro 2379
intro 2380
intro 2381
intro 2382
intro 2383
intro 2384
intro 2385
intro 2386
intro 2387
gen 2388
gen 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
gen 2395
gen 2396
gen 2397
mp 1268 1269 2398
imp 510 768
imp 732 2400
all 2401
= 472 752
= 140 20
= 125 0
imp 2405 92
imp 2404 2406
imp 2407 92
imp 2403 2408
imp 267 2409
imp 656 2410
imp 829 2411
imp 2402 2412
imp 732 768
imp 1183 2414
all 2415
= 439 931
= 436 8
= 140 0
imp 2419 92
imp 2418 2420
imp 2421 92
imp 2417 2422
imp 267 2423
imp 1052 2424
imp 771 2425
imp 2416 2426
all 2427
imp 1168 816
all 2429
= 974 929
= 728 8
imp 2432 614
imp 2433 92
imp 2431 2434
imp 267 2435
imp 318 2436
imp 771 2437
imp 2430 2438
all 2439
all 2440
spec 1043 125 1269
spec 2441 20 2442
spec 2428 8 2443
spec 2413 0 2444
mp 883 2445 1269
mp 771 2446 1269
mp 318 2447 1269
mp 267 2448 1269
= 2054 1054
= 439 1059
* 1160 1059
* 1057 1054
= 2452 2453
imp 2454 2403
imp 2403 2454
imp 2456 92
imp 2455 2457
imp 2458 92
imp 2451 2459
imp 1058 2460
imp 2450 2461
imp 1526 2462
imp 1048 2463
imp 1446 2464
* 1059 436
= 2466 1148
* 1059 140
= 2468 1160
= 1447 1054
= 974 1057
* 1148 1057
* 1054 1160
= 2472 2473
imp 2474 2417
imp 2417 2474
imp 2476 92
imp 2475 2477
imp 2478 92
imp 2471 2479
imp 2470 2480
imp 2469 2481
imp 2467 2482
imp 1446 2483
imp 1552 2484
all 2485
= 263 1054
imp 2487 92
all 2488
imp 2489 92
* 1057 728
= 2491 1335
* 1057 20
= 2493 1148
= 1553 1160
= 1360 1054
* 1335 1054
* 1160 1148
= 2497 2498
imp 2499 2431
imp 2431 2499
imp 2501 92
imp 2500 2502
imp 2503 92
imp 2496 2504
imp 2495 2505
imp 2494 2506
imp 2492 2507
imp 1552 2508
imp 2490 2509
all 2510
all 2511
= 263 1160
imp 2513 92
all 2514
imp 2515 92
* 1054 125
= 2517 1349
* 1054 20
= 2519 1335
* 1057 8
= 2521 1148
= 1531 1160
* 1349 1160
* 1148 1335
= 2524 2525
imp 2526 1035
imp 1035 2526
imp 2528 92
imp 2527 2529
imp 2530 92
imp 2523 2531
imp 2522 2532
imp 2520 2533
imp 2518 2534
imp 2490 2535
imp 2516 2536
all 2537
all 2538
all 2539
= 263 1148
imp 2541 92
all 2542
imp 2543 92
* 1160 125
= 2545 1483
* 1160 20
= 2547 1349
= 470 1335
= 472 1148
* 1483 1148
* 1335 1349
= 2551 2552
imp 2553 1035
imp 1035 2553
imp 2555 92
imp 2554 2556
imp 2557 92
imp 2550 2558
imp 2549 2559
imp 2548 2560
imp 2546 2561
imp 1052 2562
imp 2544 2563
all 2564
all 2565
all 2566
all 2567
= 1053 1584
= 1056 1483
= 470 1349
= 472 1335
* 1584 1335
* 1349 1483
= 2573 2574
imp 2575 1035
imp 1035 2575
imp 2577 92
imp 2576 2578
imp 2579 92
imp 2572 2580
imp 2571 2581
imp 2570 2582
imp 2569 2583
imp 1052 2584
imp 1048 2585
all 2586
all 2587
all 2588
all 2589
all 2590
v n16
= 1053 2592
= 1056 1584
= 470 1483
* 2592 728
* 1483 1584
= 2596 2597
imp 2598 1035
imp 1035 2598
imp 2600 92
imp 2599 2601
imp 2602 92
imp 1061 2603
imp 2595 2604
imp 2594 2605
imp 2593 2606
imp 1052 2607
imp 1048 2608
all 2609
all 2610
all 2611
all 2612
all 2613
all 2614
v n17
= 1053 2616
= 1056 2592
* 2616 728
* 1059 2592
= 2619 2620
imp 2621 1035
imp 1035 2621
imp 2623 92
imp 2622 2624
imp 2625 92
imp 1061 2626
imp 1060 2627
imp 2618 2628
imp 2617 2629
imp 1052 2630
imp 1048 2631
all 2632
all 2633
all 2634
all 2635
all 2636
all 2637
all 2638
v n18
= 1053 2640
* 2640 728
= 2642 1063
imp 2643 1035
imp 1035 2643
imp 2645 92
imp 2644 2646
imp 2647 92
imp 1061 2648
imp 1060 2649
imp 1058 2650
imp 2641 2651
imp 1052 2652
imp 1048 2653
all 2654
all 2655
all 2656
all 2657
all 2658
all 2659
all 2660
all 2661
spec 1084 1054 1269
spec 2662 1057 2663
spec 2639 1059 2664
spec 2615 728 2665
spec 2591 436 2666
spec 2568 140 2667
spec 2540 125 2668
spec 2512 20 2669
spec 2486 8 2670
spec 2465 0 2671
mp 1048 2672 1269
mp 1052 2673 1269
mp 1055 2674 1269
mp 1058 2675 1269
mp 1060 2676 1269
mp 1061 2677 1269
mp 1065 1269 1269
intro 2679
intro 2680
mp 1068 2678 2681
intro 2682
dne 2683
mp 1064 2684 1269
mp 1035 2449 2685
intro 2686
mp 1086 1269 2687
mp 1066 1269 1269
intro 2689
intro 2690
mp 1068 2678 2691
intro 2692
dne 2693
= 470 0
mp 613 1269 1269
intro 2696
intro 2697
mp 615 1269 2698
intro 2699
dne 2700
refl 20
law 2702
subst 313 20 0 2701 2703
refl 62
law 2705
subst 1029 0 20 2704 2706
= 470 67
mp 612 1269 1269
intro 2709
intro 2710
mp 615 1269 2711
intro 2712
dne 2713
refl 319
law 2715
subst 2708 125 8 2714 2716
subst 2695 62 929 2707 2717
mp 1035 2694 2718
intro 2719
mp 1087 2688 2720
intro 2721
intro 2722
intro 2723
intro 2724
intro 2725
intro 2726
intro 2727
intro 2728
intro 2729
intro 2730
intro 2731
gen 2732
gen 2733
gen 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
gen 2740
gen 2741
mp 1110 1269 2742
* 159 1219
= 2744 0
* 161 1858
* 2054 1059
* 159 2747
= 2748 0
* 1056 472
* 161 2750
* 2054 437
* 159 2752
= 2753 0
* 1053 470
* 2755 73
* 1379 1056
* 2757 161
= 2758 0
* 1054 470
* 2760 73
* 1160 1056
* 2762 161
* 1980 161
= 2763 2764
refl 2761
law 2766
subst 2765 470 1057 1269 2767
* 0 1056
* 2769 161
= 2758 2770
refl 2756
law 2772
subst 2771 1053 1054 1269 2773
subst 2759 2761 1116 2768 2774
* 8 1992
* 0 2776
= 0 2758
* 8 1991
* 2779 1767
* 140 1753
* 20 2781
* 2782 936
= 2783 0
* 0 1992
* 8 2785
* 125 2781
* 8 2787
* 20 2788
= 2789 0
* 67 1992
spec 1759 1992 1761
* 62 1992
* 72 2787
* 0 2787
= 2794 2795
refl 2793
law 2797
subst 2796 62 67 1770 2798
= 0 2794
spec 87 1992 1780
subst 2800 2793 2786 2801 2798
subst 2790 2793 2791 2799 2802
subst 2790 2791 2777 2792 2803
* 1991 1767
* 8 2805
* 2781 936
* 20 2807
= 2808 73
= 2807 0
* 0 1997
* 125 2811
* 8 1999
* 140 2813
= 2814 0
* 0 1998
* 8 2000
= 2817 62
refl 2816
law 2819
subst 2818 1998 1992 2033 2820
* 0 125
* 2822 1997
* 931 0
* 8 472
= 2824 2825
spec 88 125 1760
spec 2826 1997 2827
* 319 1997
* 470 1999
* 0 1999
= 2830 2831
spec 2017 0 2018
refl 2829
law 2834
subst 2832 319 2822 2833 2835
= 0 2830
spec 2027 0 2028
spec 2009 1997 2838
subst 2837 2829 2812 2839 2835
subst 2815 2829 2823 2836 2840
subst 2815 2823 2816 2828 2841
subst 2815 2816 2785 2821 2842
* 1689 1767
* 125 2844
* 1753 936
* 140 2846
= 2847 472
= 2846 0
* 0 742
* 140 2850
* 8 2047
* 436 2852
= 2853 0
* 140 742
* 0 2855
* 436 2047
* 8 2857
= 2858 62
= 2857 0
* 747 436
spec 2133 436 2134
* 159 436
* 1053 728
= 2864 1381
refl 2863
law 2866
subst 2865 159 747 1644 2867
= 0 2864
spec 2146 436 2147
subst 2869 2863 2855 2870 2867
subst 2860 2863 2861 2868 2871
subst 2860 2861 1997 2862 2872
refl 2856
law 2874
subst 2859 2855 1997 2873 2875
* 1791 742
spec 1796 742 1797
* 472 742
* 437 2047
* 0 2047
= 2880 2881
refl 2879
law 2883
subst 2882 472 1791 1802 2884
= 0 2880
spec 1809 742 1815
subst 2886 2879 2851 2887 2884
subst 2854 2879 2877 2885 2888
subst 2854 2877 2856 2878 2889
subst 2854 2856 2811 2876 2890
* 436 1767
* 140 2892
* 728 936
* 436 2894
= 2895 439
= 2894 0
* 8 2054
= 2898 62
refl 2769
law 2900
subst 2899 1056 742 2057 2901
* 1396 20
spec 1907 20 1908
* 439 20
* 1447 125
= 2906 2822
refl 2905
law 2908
subst 2907 439 1396 1657 2909
= 0 2906
spec 1812 20 1922
subst 2911 2905 2892 2912 2909
subst 2897 2905 2903 2910 2913
subst 2897 2903 2769 2904 2914
subst 2897 2769 2850 2902 2915
refl 2893
law 2917
subst 2896 2892 2850 2916 2918
spec 1933 1767 1934
subst 2849 2893 2851 2919 2920
subst 2849 2851 2811 2891 2921
refl 2845
law 2923
subst 2848 2844 2811 2922 2924
* 2781 0
* 140 1931
= 2926 2927
spec 2027 1689 2028
spec 2928 1767 2929
subst 2810 2845 2812 2925 2930
subst 2810 2812 2785 2843 2931
refl 2806
law 2933
subst 2809 2805 2785 2932 2934
* 2782 0
* 20 2926
= 2936 2937
spec 1778 1991 1779
spec 2938 1767 2939
subst 2784 2806 2786 2935 2940
subst 2784 2786 2777 2804 2941
* 2779 73
* 2782 161
= 2944 2936
= 319 2822
spec 69 20 1269
spec 2946 0 2947
refl 2943
law 2949
subst 2945 73 1767 2948 2950
* 0 161
= 2758 2952
= 2757 0
* 1374 931
* 1377 742
= 2956 0
* 125 1745
* 20 1753
* 140 2959
= 2960 0
* 936 1689
* 747 0
* 20 472
= 2963 2964
spec 1778 125 1779
spec 2965 1689 2966
* 161 1689
* 159 1753
= 2969 1765
spec 2017 8 2018
refl 2968
law 2972
subst 2970 161 936 2971 2973
= 0 2969
* 159 0
* 140 73
= 2976 2977
spec 2027 8 2028
spec 2978 1689 2979
subst 2975 2968 2958 2980 2973
subst 2961 2968 2962 2974 2981
subst 2961 2962 2779 2967 2982
* 436 931
* 125 2984
* 728 742
* 140 2986
= 2987 472
= 2986 0
= 2246 73
refl 2236
law 2991
subst 2990 1003 1689 1691 2992
* 1793 140
* 1845 0
* 20 974
= 2995 2996
spec 1778 436 1779
spec 2997 140 2998
* 437 140
* 1897 436
= 3001 1396
refl 3000
law 3003
subst 3002 437 1793 1900 3004
= 0 3001
* 1897 0
* 728 73
= 3007 3008
spec 1920 8 1921
spec 3009 140 3010
subst 3006 3000 2984 3011 3004
subst 2989 3000 2994 3005 3012
subst 2989 2994 2236 2999 3013
subst 2989 2236 1745 2993 3014
refl 2985
law 3016
subst 2988 2984 1745 3015 3017
spec 2076 931 2077
subst 2957 2985 2958 3018 3019
subst 2957 2958 2779 2983 3020
* 1374 470
* 1377 1056
= 3023 2074
refl 3022
law 3025
subst 3024 470 931 1399 3026
= 2757 2769
refl 2755
law 3029
subst 3028 1053 1374 1384 3030
subst 2954 3022 2955 3027 3031
subst 2954 2955 2779 3021 3032
subst 2953 2755 2779 3033 2773
subst 2759 2943 2780 2951 3034
subst 2759 2780 2777 2942 3035
subst 2778 2756 2777 3036 2773
* 936 2811
* 747 2813
= 3039 0
* 8 2812
* 20 2814
= 3042 73
refl 3041
law 3044
subst 3043 2812 2785 2843 3045
spec 2965 2811 2966
subst 3040 3041 2786 3046 3047
subst 3040 2786 2777 2804 3048
* 936 2750
* 747 2752
= 3051 2963
= 2752 0
* 742 1791
* 2047 1793
= 3055 0
* 20 1751
* 125 1754
= 3058 0
* 1767 1689
* 936 0
* 8 319
= 3061 3062
spec 88 20 1760
spec 3063 1689 3064
* 73 1689
* 161 1753
= 3067 1765
refl 3066
law 3069
subst 3068 73 1767 2948 3070
= 0 3067
spec 2010 0 2011
spec 1777 1689 3073
subst 3072 3066 3057 3074 3070
subst 3059 3066 3060 3071 3075
subst 3059 3060 2811 3065 3076
* 436 1791
* 20 3078
* 728 1793
* 125 3080
= 3081 319
= 3080 0
* 0 1003
= 2288 62
refl 3084
law 3086
subst 3085 1003 1689 1691 3087
* 1396 140
spec 1907 140 1908
* 439 140
* 1447 436
= 3092 1396
refl 3091
law 3094
subst 3093 439 1396 1657 3095
= 0 3092
spec 1812 140 1922
subst 3097 3091 3078 3098 3095
subst 3083 3091 3089 3096 3099
subst 3083 3089 3084 3090 3100
subst 3083 3084 1751 3088 3101
refl 3079
law 3103
subst 3082 3078 1751 3102 3104
spec 2050 1791 2051
subst 3056 3079 3057 3105 3106
subst 3056 3057 2811 3077 3107
* 742 472
* 2047 437
= 3110 2048
refl 3109
law 3112
subst 3111 472 1791 1802 3113
= 2752 1896
refl 2750
law 3116
subst 3115 1056 742 2057 3117
subst 3053 3109 3054 3114 3118
subst 3053 3054 2811 3108 3119
refl 3050
law 3121
subst 3052 2750 2811 3120 3122
* 0 2752
= 2753 3124
refl 2751
law 3126
subst 3125 161 936 2971 3127
subst 2754 3050 3038 3123 3128
subst 2754 3038 2777 3049 3129
subst 2754 2777 2756 3037 3130
subst 2754 2756 1116 2775 3131
* 159 2062
= 2748 3133
= 0 437
refl 472
law 3136
subst 3135 472 728 1269 3137
refl 2746
law 3139
subst 3134 728 472 3138 3140
subst 2749 2751 1116 3132 3141
* 0 1059
* 159 3143
= 2744 3144
= 0 2054
refl 1056
law 3147
subst 3146 1056 1059 1269 3148
refl 1114
law 3150
subst 3145 1059 1056 3149 3151
subst 2745 2746 1116 3142 3152
intro 3153
intro 3154
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
gen 3160
gen 3161
gen 3162
gen 3163
gen 3164
gen 3165
gen 3166
mp 1131 1269 3167
mp 337 1269 1269
spec 770 0 1269
* 0 1
= 3171 8
spec 250 1 1269
* 8 1
= 3174 0
refl 8
law 3176
subst 338 8 1 1269 3177
mul0 0
law 3179
subst 3175 1 8 3178 3180
mp 3172 3173 3181
intro 3182
mp 252 3170 3183
spec 93 54 1269
spec 56 0 1269
mp 56 3185 3186
intro 3187
mp 95 3184 3188
mp 768 3169 3189
intro 3190
intro 3191
= 263 539
imp 3193 92
all 3194
imp 3195 92
imp 267 92
imp 204 3197
+ 1 8
s 3199
+ 3200 0
= 3201 3199
imp 3202 92
all 3203
imp 3204 92
spec 194 5 1269
+ 8 54
+ 3207 0
= 3208 3199
imp 3209 92
all 3210
imp 3211 92
= 3201 3207
imp 3213 92
all 3214
imp 3215 92
+ 1 20
s 3217
+ 3218 0
+ 20 54
= 3219 3220
imp 3221 92
all 3222
imp 3223 92
+ 3220 0
= 3225 8
imp 3226 92
all 3227
imp 3228 92
= 3219 8
imp 3230 92
all 3231
imp 3232 92
imp 3229 3233
imp 3224 3234
+ 1 125
s 3236
+ 3237 0
= 3238 20
imp 3239 92
all 3240
imp 3241 92
= 3238 8
imp 3243 92
all 3244
imp 3245 92
imp 121 3246
imp 3242 3247
all 3248
+ 0 54
s 5
spec 138 3251 1269
spec 3249 3250 3252
spec 3235 5 3253
+ 3251 1
= 3255 3250
spec 3214 1 1269
+ 3200 1
= 3258 0
+ 58 54
= 0 3207
= 3207 0
+ 58 1
+ 51 54
+ 3263 3264
+ 1 54
= 3266 54
+ 54 1
= 3268 54
= 3265 3260
imp 3267 3270
imp 3269 3271
= 3266 8
+ 58 8
= 3265 3274
imp 3273 3275
imp 3269 3276
all 3277
= 3268 20
= 3265 348
imp 3273 3280
imp 3279 3281
all 3282
all 3283
= 3236 8
+ 51 125
+ 3263 3286
= 3287 348
imp 3285 3288
imp 3279 3289
all 3290
all 3291
all 3292
+ 58 140
+ 3294 3286
= 3295 348
imp 973 3296
imp 3279 3297
all 3298
all 3299
all 3300
all 3301
+ 54 436
= 3303 20
+ 3294 976
= 3305 348
imp 973 3306
imp 3304 3307
all 3308
all 3309
all 3310
all 3311
all 3312
spec 986 54 1269
spec 3313 1 3314
spec 3302 1 3315
spec 3293 54 3316
spec 3284 54 3317
spec 3278 54 3318
spec 3272 0 3319
spec 3 54 1269
mp 3269 3320 3321
spec 6 54 1269
mp 3267 3322 3323
= 54 3264
= 0 3263
* 54 8
+ 3327 1
= 8 3328
= 54 0
+ 3328 0
= 3207 3331
imp 3330 3332
imp 3329 3333
= 3220 11
imp 3330 3335
imp 40 3336
all 3337
spec 959 0 1269
spec 958 54 3339
spec 3338 3263 3340
spec 3334 3264 3341
= 0 3328
= 3328 0
add0 0
law 3345
= 3328 2
spec 59 0 1269
refl 3263
law 3349
subst 3347 58 0 3348 3350
subst 3344 2 0 3346 3351
subst 3343 3263 0 3352 3350
mp 3326 3342 3353
= 3268 0
+ 51 1
+ 3264 3356
+ 1 1
= 3358 1
= 3357 3264
imp 3269 3360
imp 3359 3361
= 3268 8
+ 51 8
= 3357 3364
imp 3363 3365
imp 3359 3366
all 3367
= 3358 20
= 3357 348
imp 3363 3370
imp 3369 3371
all 3372
all 3373
+ 54 125
= 3375 8
+ 3264 3286
= 3377 348
imp 3376 3378
imp 3369 3379
all 3380
all 3381
all 3382
+ 51 140
+ 3384 3286
= 3385 348
imp 973 3386
imp 3369 3387
all 3388
all 3389
all 3390
all 3391
+ 1 436
= 3393 20
+ 3384 976
= 3395 348
imp 973 3396
imp 3394 3397
all 3398
all 3399
all 3400
all 3401
all 3402
spec 986 1 1269
spec 3403 1 3404
spec 3392 54 3405
spec 3383 1 3406
spec 3374 1 3407
spec 3368 54 3408
spec 3362 0 3409
spec 3 1 1269
mp 3359 3410 3411
mp 3269 3412 3321
= 1 3356
* 1 8
+ 3415 54
= 54 3416
= 1 0
+ 3416 0
= 3268 3419
imp 3418 3420
imp 3417 3421
= 54 8
= 3268 11
imp 3418 3424
imp 3423 3425
all 3426
+ 54 20
= 3428 11
imp 613 3429
imp 3423 3430
all 3431
all 3432
spec 959 54 1269
spec 3433 1 3434
spec 3427 3264 3435
spec 3422 3356 3436
= 54 54
+ 3415 0
= 54 3439
imp 3330 3440
spec 968 0 1269
spec 967 54 3442
spec 3441 54 3443
refl 54
law 3445
mp 3438 3444 3446
mp 3325 3437 3447
= 1 1
= 1 3439
imp 3418 3450
spec 967 1 3442
spec 3451 1 3452
refl 1
law 3454
mp 3449 3453 3455
mp 3414 3448 3456
subst 3355 3357 3264 3413 3457
spec 961 1 1269
subst 3330 3268 3264 3458 3459
mp 3325 3354 3460
subst 3262 3265 3260 3324 3461
refl 3250
law 3463
subst 3261 3250 3260 3462 3464
+ 3260 3356
= 3466 3260
imp 3269 3467
imp 3269 3468
= 3466 3274
imp 3363 3470
imp 3269 3471
all 3472
= 3466 348
imp 3363 3474
imp 3279 3475
all 3476
all 3477
+ 3260 3286
= 3479 348
imp 3376 3480
imp 3279 3481
all 3482
all 3483
all 3484
spec 3302 54 3315
spec 3485 1 3486
spec 3478 54 3487
spec 3473 54 3488
spec 3469 0 3489
mp 3269 3490 3321
mp 3269 3491 3321
= 3251 3260
+ 3327 54
= 3200 3494
+ 3494 0
= 3258 3496
imp 3418 3497
imp 3495 3498
= 3218 8
+ 3218 1
= 3501 11
imp 3418 3502
imp 3500 3503
all 3504
= 3237 8
+ 3237 20
= 3507 11
imp 613 3508
imp 3506 3509
all 3510
all 3511
spec 959 3251 1269
spec 3512 1 3513
spec 3505 3260 3514
spec 3499 3356 3515
= 3200 0
+ 54 5
+ 54 3199
= 3519 0
+ 3264 3263
= 3521 3260
imp 3269 3522
imp 3267 3523
= 3521 3274
imp 3363 3525
imp 3267 3526
all 3527
= 3266 20
= 3521 348
imp 3363 3530
imp 3529 3531
all 3532
all 3533
+ 58 125
+ 3264 3535
= 3536 348
imp 3376 3537
imp 3529 3538
all 3539
all 3540
all 3541
+ 3384 3535
= 3543 348
imp 973 3544
imp 3529 3545
all 3546
all 3547
all 3548
all 3549
spec 3403 54 3404
spec 3550 54 3551
spec 3542 1 3552
spec 3534 54 3553
spec 3528 54 3554
spec 3524 0 3555
mp 3267 3556 3323
mp 3269 3557 3321
= 5 3263
= 3199 0
= 3519 3419
imp 3560 3561
imp 3417 3562
= 3217 0
+ 54 3217
= 3565 11
imp 3564 3566
imp 3423 3567
all 3568
spec 3433 5 3434
spec 3569 3264 3570
spec 3563 3263 3571
mp 3325 3572 3447
+ 3356 3263
= 3574 3263
imp 3359 3575
imp 3267 3576
= 3358 8
= 3574 3274
imp 3578 3579
imp 3267 3580
all 3581
= 3574 348
imp 3578 3583
imp 3529 3584
all 3585
all 3586
+ 3356 3535
= 3588 348
imp 3285 3589
imp 3529 3590
all 3591
all 3592
all 3593
spec 3550 1 3551
spec 3594 1 3595
spec 3587 54 3596
spec 3582 1 3597
spec 3577 0 3598
mp 3267 3599 3323
mp 3359 3600 3411
+ 3415 1
= 1 3602
+ 3602 0
= 3199 3604
imp 117 3605
imp 3603 3606
= 1 8
= 3217 11
imp 613 3609
imp 3608 3610
all 3611
all 3612
spec 959 1 1269
spec 3613 0 3614
spec 3612 3356 3615
spec 3607 3263 3616
mp 3414 3617 3456
mp 3326 3618 3353
subst 3560 3574 3263 3601 3619
mp 3559 3573 3620
subst 3520 3521 3260 3558 3621
spec 961 5 1269
subst 3517 3518 3260 3622 3623
mp 3493 3516 3624
mp 3414 3625 3456
subst 3259 3466 3260 3492 3626
subst 3259 3260 3250 3465 3627
mp 3256 3257 3628
intro 3629
mp 3216 3254 3630
= 28 1
imp 3632 92
all 3633
imp 3634 92
= 3225 3199
imp 3636 92
all 3637
imp 3638 92
imp 267 3639
imp 3635 3640
= 126 1
imp 3642 92
all 3643
imp 3644 92
+ 953 0
= 3646 3199
imp 3647 92
all 3648
imp 3649 92
imp 121 3650
imp 3645 3651
all 3652
spec 157 0 1269
spec 156 1 3654
spec 3653 54 3655
spec 3641 0 3656
spec 123 0 1269
spec 122 1 3658
mp 204 3659 1269
mp 246 3657 3660
mp 267 3661 1269
mp 3212 3631 3662
mp 3205 3206 3663
intro 3664
intro 3665
gen 3666
spec 3198 72 3667
mp 1132 3668 1269
mp 3196 3669 1269
intro 3670
= 263 470
imp 3672 92
all 3673
imp 3674 92
imp 267 3675
imp 656 3676
spec 901 20 1269
spec 3677 8 3678
mp 318 3679 1269
mp 343 3680 1269
mp 3196 3671 3681
intro 3682
imp 3635 92
imp 134 92
imp 3685 297
spec 568 8 1269
spec 3686 1 3687
spec 227 0 1269
spec 226 1 3689
imp 3197 246
spec 863 1 1269
spec 3691 0 3692
mp 246 3657 1269
mp 267 3694 1269
mp 3212 3631 3695
mp 3205 3206 3696
intro 3697
mp 3197 3693 3698
mp 246 3690 3699
= 10 1
imp 3701 92
all 3702
imp 3703 92
imp 3704 92
spec 863 0 1269
spec 862 1 3706
= 263 1
imp 3708 92
all 3709
imp 3710 92
spec 194 1 1269
= 263 181
imp 3713 92
all 3714
imp 3715 92
imp 199 267
imp 3716 3717
imp 121 267
imp 343 3719
all 3720
spec 138 54 1269
spec 3721 206 3722
spec 3718 1 3723
= 263 206
spec 271 0 1269
+ 54 8
= 3727 0
= 0 9
= 9 0
= 3727 3419
imp 117 3731
imp 3417 3732
spec 3433 0 3434
spec 3432 3264 3734
spec 3733 3263 3735
mp 3325 3736 3447
mp 3326 3737 3353
subst 3728 3521 3260 3558 3738
spec 961 0 1269
subst 3730 263 3260 3739 3740
refl 206
law 3742
subst 3729 206 3260 3741 3743
mp 3325 3736 3460
mp 3326 3745 3353
subst 3728 3521 3260 3558 3746
subst 3728 3260 206 3744 3747
mp 3725 3726 3748
intro 3749
mp 273 3724 3750
mp 3704 3751 1269
mp 3711 3712 3752
intro 3753
mp 3705 3707 3754
mp 115 3700 3755
intro 3756
gen 3757
spec 247 8 3758
mp 3635 3759 1269
mp 337 1269 3760
intro 3761
mp 3684 3688 3762
mp 343 3683 3763
intro 3764
dne 3765
mp 337 3192 3766
intro 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
mp 1141 3168 3773
intro 3774
mp 1144 2743 3775
intro 3776
mp 1147 2399 3777
intro 3778
intro 3779
* 1003 319
* 1003 929
= 3781 3782
= 263 1212
imp 3784 92
all 3785
imp 3786 92
= 263 1113
imp 3788 92
all 3789
imp 3790 92
* 1212 470
= 3792 1213
imp 3793 2695
imp 3791 3794
= 263 1219
imp 3796 92
all 3797
imp 3798 92
* 1113 8
* 1113 0
= 3800 3801
imp 3802 117
imp 3799 3803
all 3804
spec 1033 1003 1269
spec 3805 319 3806
spec 3795 929 3807
= 263 1553
imp 3809 92
all 3810
imp 3811 92
imp 267 3812
imp 1446 3813
spec 901 436 1269
spec 3814 140 3815
mp 1048 3816 1269
mp 1052 3817 1269
mp 3787 3808 3818
= 3792 0
= 2452 0
* 1212 752
= 0 3822
= 3822 0
* 470 1056
* 1056 2054
= 3826 0
* 1059 1056
* 1057 2054
= 3829 1531
refl 3828
law 3831
subst 3830 1056 1057 1269 3832
* 0 2054
= 3826 3834
refl 3825
law 3836
subst 3835 470 1059 1269 3837
subst 3827 3828 1063 3833 3838
* 8 1997
= 0 3826
* 931 742
* 742 2047
= 3843 0
* 8 2855
* 20 2857
= 3846 73
refl 3845
law 3848
subst 3847 2855 1997 2873 3849
spec 1825 742 1826
subst 3844 3845 3840 3850 3851
* 931 1056
* 742 2054
= 3854 1823
refl 3853
law 3856
subst 3855 1056 742 2057 3857
subst 3835 470 931 1399 3837
subst 3827 3853 3842 3858 3859
subst 3827 3842 3840 3852 3860
subst 3841 3825 3840 3861 3837
* 1689 929
* 1753 752
= 3864 0
* 8 742
* 140 3866
* 20 2047
* 436 3868
= 3869 0
* 470 742
* 1056 2047
= 3872 2881
refl 3871
law 3874
subst 3873 470 931 1399 3875
= 0 3872
spec 1866 742 1867
subst 3877 3871 3867 3878 3875
subst 3870 3871 3842 3876 3879
subst 3870 3842 3845 3851 3880
subst 3870 3845 3840 3850 3881
* 436 929
* 140 3883
* 728 752
* 436 3885
= 3886 439
= 3885 0
* 8 1056
* 20 2054
= 3890 73
refl 3889
law 3892
subst 3891 1056 742 2057 3893
* 1793 20
spec 2997 20 2998
* 437 20
* 1897 125
= 3898 2822
refl 3897
law 3900
subst 3899 437 1793 1900 3901
= 0 3898
spec 3009 20 3010
subst 3903 3897 3883 3904 3901
subst 3888 3897 3895 3902 3905
subst 3888 3895 3889 3896 3906
subst 3888 3889 3866 3894 3907
refl 3884
law 3909
subst 3887 3883 3866 3908 3910
spec 1933 929 1934
subst 3865 3884 3867 3911 3912
subst 3865 3867 3840 3882 3913
* 0 752
= 3822 3915
refl 3782
law 3917
subst 3916 1003 1689 1691 3918
subst 3824 3863 3840 3914 3919
subst 3824 3840 3825 3862 3920
subst 3824 3825 1063 3839 3921
subst 3823 3782 1063 3922 3918
subst 3821 1063 3782 3923 1269
* 1053 472
* 1379 437
= 3926 0
* 1054 472
* 1160 437
= 3929 1980
refl 3928
law 3931
subst 3930 472 728 1269 3932
= 3926 1896
refl 3925
law 3935
subst 3934 1053 1054 1269 3936
subst 3927 3928 1062 3933 3937
* 0 1991
= 0 3926
* 1374 1791
* 1377 1793
= 3942 0
* 125 1751
* 140 1754
= 3945 0
* 2822 1689
spec 2826 1689 2827
* 319 1689
* 470 1753
= 3950 1765
refl 3949
law 3952
subst 3951 319 2822 2833 3953
= 0 3950
spec 2009 1689 2838
subst 3955 3949 3944 3956 3953
subst 3946 3949 3947 3954 3957
subst 3946 3947 3939 3948 3958
* 125 3078
* 140 3080
= 3961 472
refl 3960
law 3963
subst 3962 3078 1751 3102 3964
spec 2076 1791 2077
subst 3943 3960 3944 3965 3966
subst 3943 3944 3939 3959 3967
* 1374 472
* 1377 437
= 3970 2074
refl 3969
law 3972
subst 3971 472 1791 1802 3973
subst 3934 1053 1374 1384 3936
subst 3927 3969 3941 3974 3975
subst 3927 3941 3939 3968 3976
subst 3940 3925 3939 3977 3936
* 1689 2822
* 1753 931
= 3980 0
* 0 1374
* 140 3982
* 8 1377
* 436 3984
= 3985 0
* 0 2099
* 8 2101
= 3988 62
refl 3987
law 3990
subst 3989 2099 1991 2126 3991
* 1791 1374
spec 1796 1374 1797
* 472 1374
* 437 1377
= 3996 2138
refl 3995
law 3998
subst 3997 472 1791 1802 3999
= 0 3996
spec 1809 1374 1815
subst 4001 3995 3983 4002 3999
subst 3986 3995 3993 4000 4003
subst 3986 3993 3987 3994 4004
subst 3986 3987 3939 3992 4005
* 436 2822
* 140 4007
* 728 931
* 436 4009
= 4010 439
= 4009 0
* 8 1379
= 4013 62
refl 1985
law 4015
subst 4014 1053 1374 1384 4016
* 1396 125
spec 1907 125 1908
* 439 125
* 1447 140
= 4021 1791
refl 4020
law 4023
subst 4022 439 1396 1657 4024
= 0 4021
spec 1812 125 1922
subst 4026 4020 4007 4027 4024
subst 4012 4020 4018 4025 4028
subst 4012 4018 1985 4019 4029
subst 4012 1985 3982 4017 4030
refl 4008
law 4032
subst 4011 4007 3982 4031 4033
spec 1933 2822 1934
subst 3981 4008 3983 4034 4035
subst 3981 3983 3939 4006 4036
* 1689 319
* 1753 470
= 4039 1931
refl 4038
law 4041
subst 4040 319 2822 2833 4042
* 0 470
= 3792 4044
refl 3781
law 4046
subst 4045 1003 1689 1691 4047
subst 3820 4038 3979 4043 4048
subst 3820 3979 3939 4037 4049
subst 3820 3939 3925 3978 4050
subst 3820 3925 1062 3938 4051
subst 3820 1062 3782 3924 4052
mp 3783 3819 4053
intro 4054
mp 1065 1269 4055
subst 3793 319 929 1269 4047
subst 3820 3782 1063 3922 4057
= 0 3792
subst 4059 3781 1062 4052 4047
subst 3821 3781 1063 4058 4060
intro 4061
mp 1066 4056 4062
intro 4063
intro 4064
intro 4065
intro 4066
intro 4067
intro 4068
intro 4069
gen 4070
gen 4071
gen 4072
gen 4073
gen 4074
gen 4075
gen 4076
gen 4077
gen 4078
gen 4079
mp 1085 3780 4080
intro 4081
= 752 72
= 2003 319
imp 4084 2419
imp 656 4085
= 470 472
imp 4087 117
imp 1052 4088
all 4089
spec 1033 20 1269
spec 4090 125 4091
spec 4086 8 4092
mp 318 4093 1269
= 2003 0
= 597 0
= 0 539
spec 2946 8 2947
refl 72
law 4099
subst 4097 72 929 4098 4100
= 597 472
imp 375 2405
imp 888 4103
spec 857 20 1269
spec 4104 0 4105
= 72 319
imp 375 2400
all 4108
imp 510 2414
all 4110
= 539 472
imp 4112 888
imp 4111 4113
imp 1183 768
imp 732 4115
all 4116
= 470 439
= 439 8
imp 4119 92
all 4120
imp 4121 92
imp 4118 4122
imp 4117 4123
all 4124
imp 1183 816
all 4126
= 437 73
= 974 8
imp 4129 92
all 4130
imp 4131 92
imp 4128 4132
imp 4127 4133
all 4134
all 4135
spec 893 20 1269
spec 4136 125 4137
spec 4125 8 4138
spec 4114 0 4139
imp 252 2414
all 4141
imp 1273 4142
spec 836 125 1269
spec 4143 20 4144
mp 883 4145 1269
mp 4109 4140 4146
= 539 0
= 0 470
subst 4149 319 929 1269 2716
subst 4148 929 319 4150 4098
mp 4107 4147 4151
mp 409 4106 4152
= 2822 929
imp 371 816
all 4155
= 931 73
imp 4157 432
imp 4156 4158
imp 4107 409
imp 4109 4160
all 4161
spec 893 0 1269
spec 892 8 4163
spec 4162 125 4164
spec 4159 20 4165
imp 829 818
spec 836 8 1269
spec 4167 0 4168
mp 771 4169 1269
mp 802 4166 4170
= 931 0
subst 4149 319 2822 2833 2716
subst 4172 319 929 1269 4173
mp 4154 4171 4174
mp 371 4153 4175
refl 539
law 4177
subst 4102 20 0 4176 4178
subst 4096 319 929 1269 4179
subst 4096 929 72 4101 4180
= 0 597
subst 4182 539 752 2019 4178
subst 4095 539 72 4181 4183
mp 4083 4094 4184
mp 612 1269 4185
mp 613 4186 4176
intro 4187
intro 4188
intro 4189
intro 4190
intro 4191
intro 4192
gen 4193
gen 4194
gen 4195
gen 4196
mp 1044 4082 4197
intro 4198
= 11 125
imp 4200 92
all 4201
imp 4202 92
imp 4203 613
imp 134 4204
spec 227 8 1269
spec 4205 0 4206
imp 347 92
spec 862 8 3706
= 1767 929
s 936
+ 4211 0
= 4212 752
imp 4213 92
all 4214
imp 4215 92
s 747
+ 4217 0
= 4218 8
imp 4219 92
all 4220
imp 4221 92
= 936 0
imp 4223 92
imp 4222 4224
spec 202 1767 1269
spec 4225 929 4226
= 126 125
imp 4228 92
all 4229
imp 4230 92
= 182 125
imp 4232 92
all 4233
imp 4234 92
= 141 8
imp 4236 92
all 4237
imp 4238 92
= 4218 161
imp 4240 92
all 4241
imp 4242 92
imp 4239 4243
imp 656 4244
imp 4235 4245
= 592 140
imp 4247 92
all 4248
imp 4249 92
s 539
+ 4251 0
= 4252 470
imp 4253 92
all 4254
imp 4255 92
imp 121 4256
imp 343 4257
imp 4250 4258
all 4259
spec 880 0 1269
spec 879 8 4261
spec 4260 20 4262
spec 4246 20 4263
mp 347 4264 1269
mp 318 4265 1269
spec 110 20 1269
mp 4231 4266 4267
mp 4216 4227 4268
= 0 752
= 752 0
subst 4148 73 1767 2948 1269
subst 4271 72 1767 4272 4101
refl 929
law 4274
subst 4270 929 1767 4273 4275
mp 4210 4269 4276
intro 4277
mp 4208 4209 4278
mp 121 4207 4279
= 592 8
imp 4281 92
all 4282
imp 4283 92
imp 4284 92
imp 4285 4203
spec 863 8 1269
spec 4286 0 4287
= 929 1767
s 752
+ 4290 0
= 4291 936
imp 4292 92
all 4293
imp 4294 92
s 2003
+ 4296 0
= 4297 8
imp 4298 92
all 4299
imp 4300 92
imp 4271 92
imp 4301 4302
spec 202 929 1269
spec 4303 1767 4304
= 592 20
imp 4306 92
all 4307
imp 4308 92
= 4297 72
imp 4310 92
all 4311
imp 4312 92
imp 4239 4313
imp 656 4314
imp 4309 4315
+ 572 0
= 4317 125
imp 4318 92
all 4319
imp 4320 92
s 1056
+ 4322 0
= 4323 161
imp 4324 92
all 4325
imp 4326 92
imp 121 4327
imp 343 4328
imp 4321 4329
all 4330
all 4331
spec 880 8 1269
spec 4332 0 4333
spec 878 20 4334
spec 4316 20 4335
mp 199 4336 1269
mp 318 4337 1269
mp 4231 4338 4267
mp 4295 4305 4339
mp 4289 4340 4273
intro 4341
mp 861 4288 4342
mp 217 4280 4343
intro 4344
intro 4345
gen 4346
gen 4347
gen 4348
mp 1034 4199 4349
intro 4350
spec 859 0 1269
* 140 54
= 2007 4353
imp 4354 92
all 4355
imp 4356 92
imp 650 92
= 140 1
imp 4359 92
= 1864 437
imp 4361 92
all 4362
imp 4363 92
imp 4364 432
imp 4360 4365
= 436 1
imp 4367 92
= 3007 1447
imp 4369 92
all 4370
imp 4371 92
imp 4372 432
imp 4368 4373
all 4374
spec 718 125 1269
spec 4375 0 4376
spec 4366 54 4377
= 1 125
imp 3418 92
imp 267 4380
spec 202 1 1269
spec 4381 125 4382
mp 656 4383 1269
= 0 140
refl 125
law 4386
subst 4385 125 1 1269 4387
mp 4379 4384 4388
intro 4389
mp 4358 4378 4390
= 1864 8
imp 4392 92
all 4393
imp 4394 92
* 125 54
= 0 4353
spec 56 125 1269
refl 4396
law 4399
subst 4397 4396 125 4398 4400
= 2007 436
imp 4402 92
all 4403
imp 4404 92
= 2007 728
imp 4406 92
all 4407
imp 4408 92
imp 732 510
imp 1183 4410
= 472 436
imp 4412 92
all 4413
imp 4414 92
all 4411
imp 4416 92
imp 4415 4417
imp 1061 92
all 4419
imp 4420 92
imp 4418 92
imp 4422 92
imp 4421 4423
mp 4422 1269 1269
intro 4425
intro 4426
mp 4424 1269 4427
intro 4428
dne 4429
mp 4416 1269 1269
intro 4431
intro 4432
mp 4418 4430 4433
intro 4434
dne 4435
spec 4411 319 4436
imp 432 4364
imp 432 4372
all 4439
spec 712 125 1269
spec 4440 0 4441
spec 4438 20 4442
mp 371 4443 1269
subst 4395 539 436 1269 4444
mp 4409 4437 4445
spec 4438 8 4442
mp 252 4447 1269
subst 4395 161 140 1269 4448
mp 4405 4446 4449
subst 4395 125 4396 4401 4450
mp 4357 4391 4451
mp 779 4352 4452
intro 4453
intro 4454
gen 4455
intro 4456
intro 4457
intro 4458
intro 4459
gen 4460
gen 4461
gen 4462
gen 4463
gen 4464
mp 1028 4351 4465
intro 4466
imp 1007 768
imp 806 4468
all 4469
imp 991 768
imp 252 4471
all 4472
imp 993 4473
spec 836 62 1269
spec 4474 539 4475
imp 252 4468
all 4477
imp 371 4468
all 4479
= 62 1053
imp 4481 92
all 4482
imp 4483 92
imp 4484 769
all 4485
imp 771 4486
imp 1002 4487
all 4488
spec 997 8 1269
spec 4489 0 4490
spec 995 539 4491
imp 1007 800
all 4493
imp 1277 768
imp 252 4495
all 4496
imp 2360 4497
spec 836 539 1269
spec 4498 8 4499
imp 1002 2360
imp 1273 4501
* 1059 125
= 62 4503
imp 4504 92
all 4505
imp 4506 92
imp 4507 769
all 4508
imp 771 4509
imp 1294 4510
all 4511
spec 997 125 1269
spec 4512 20 4513
spec 4502 8 4514
mp 904 4515 1269
mp 1000 4516 1269
mp 4494 4500 4517
mp 4480 4492 4518
imp 1007 769
all 4520
spec 4498 0 4499
spec 4502 0 4514
mp 1002 4523 1269
mp 829 4524 1269
mp 4521 4522 4525
mp 4478 4519 4526
mp 4470 4476 4527
intro 4528
intro 4529
intro 4530
intro 4531
gen 4532
gen 4533
gen 4534
gen 4535
mp 1018 4467 4536
intro 4537
spec 999 0 1269
imp 991 371
imp 371 991
imp 4541 92
imp 4540 4542
imp 252 2400
all 4544
imp 1007 375
imp 375 1007
imp 4547 92
imp 4546 4548
imp 4549 92
imp 4142 4550
imp 252 4115
all 4552
= 62 1897
imp 4554 92
all 4555
imp 4556 92
imp 4557 252
imp 252 4557
imp 4559 92
imp 4558 4560
imp 4561 92
imp 4553 4562
all 4563
spec 826 125 1269
spec 4564 20 4565
spec 4551 0 4566
imp 371 2400
all 4568
imp 829 771
imp 919 4570
spec 833 0 1269
spec 832 8 4572
spec 4571 125 4573
mp 252 4574 1269
spec 4143 8 4144
mp 904 4576 1269
mp 4569 4575 4577
mp 4545 4567 4578
mp 4540 1269 1269
intro 4580
intro 4581
mp 4543 4579 4582
intro 4583
dne 4584
mp 991 4585 1269
mp 371 4539 4586
mp 252 4587 1269
intro 4588
intro 4589
gen 4590
intro 4591
intro 4592
gen 4593
gen 4594
gen 4595
mp 998 4538 4596
intro 4597
+ 1553 436
+ 1447 140
+ 4599 4600
= 4601 0
* 970 0
+ 4603 972
+ 1059 728
* 4605 8
+ 436 140
+ 4606 4607
= 4608 0
+ 73 972
+ 161 4607
+ 161 0
= 4611 4612
refl 4610
law 4614
subst 4613 972 8 1269 4615
+ 67 4607
= 4608 4617
refl 4604
law 4619
subst 4618 970 20 1269 4620
subst 4609 4610 348 4616 4621
+ 125 140
+ 1381 4623
+ 1396 4624
= 0 4608
+ 1396 1381
+ 4627 4623
* 8 1059
+ 1654 4629
+ 4630 0
+ 4629 0
+ 1654 4632
= 4631 4633
* 20 1059
+ 4635 8
+ 4636 0
+ 4635 11
= 4637 4638
all 4639
spec 26 1396 1269
spec 4640 1381 4641
spec 4634 4623 4642
+ 4627 972
+ 4630 4607
= 4645 4631
+ 436 0
+ 0 436
= 4647 4648
spec 18 140 1269
spec 4649 125 4650
refl 4644
law 4652
subst 4646 972 4623 4651 4653
+ 0 4607
= 4608 4655
= 4606 0
+ 436 728
* 4658 0
+ 728 1059
* 4660 8
= 4661 0
+ 439 974
+ 1447 1553
= 4664 0
+ 1396 974
+ 1654 1553
+ 1654 0
= 4667 4668
= 1360 3143
spec 69 728 1269
spec 4670 0 4671
refl 4666
law 4673
subst 4669 974 1381 4672 4674
+ 0 1553
= 4664 4676
refl 4663
law 4678
subst 4677 439 1396 1657 4679
subst 4665 4666 4627 4675 4680
* 4660 0
+ 974 1360
= 4682 4683
+ 1059 8
* 4685 0
+ 1360 62
= 4686 4687
all 4688
spec 83 436 1269
spec 4689 728 4690
spec 4684 0 4691
subst 4662 4663 4627 4681 4692
= 4606 67
+ 1059 0
+ 0 1059
= 4695 4696
spec 18 728 1269
spec 4697 436 4698
refl 4603
law 4700
subst 4694 970 4658 4699 4701
subst 4657 4659 4627 4693 4702
subst 4656 4603 4627 4703 4620
subst 4609 4644 4628 4654 4704
subst 4609 4628 4625 4643 4705
subst 4626 4604 4625 4706 4620
+ 1381 140
+ 1396 125
+ 4708 4709
+ 4629 436
+ 1654 140
+ 4711 4712
= 4713 0
+ 1396 4623
+ 1381 4715
+ 4629 4668
= 4717 4633
* 20 1057
+ 4719 11
+ 4719 0
+ 8 4721
= 4720 4722
all 4723
spec 37 1381 1269
spec 4724 1396 4725
spec 4718 4623 4726
+ 140 4709
+ 1381 4728
+ 436 4712
+ 4629 4730
= 4731 4632
= 4730 0
+ 1396 972
+ 1654 4607
= 4735 4668
refl 4734
law 4737
subst 4736 972 4623 4651 4738
+ 436 4668
+ 1654 4647
= 4740 4741
+ 728 11
+ 728 0
+ 8 4744
= 4743 4745
all 4746
spec 37 140 1269
spec 4747 1396 4748
spec 4742 125 4749
subst 4733 4734 4715 4739 4750
refl 4729
law 4752
subst 4732 4728 4715 4751 4753
+ 4711 0
+ 4629 4647
= 4755 4756
+ 4719 8
+ 4758 0
= 4759 4720
all 4760
spec 26 1381 1269
spec 4761 140 4762
spec 4757 4709 4763
subst 4714 4729 4716 4754 4764
subst 4714 4716 4625 4727 4765
+ 4708 976
+ 4711 4600
= 4768 4755
+ 0 140
= 4600 4770
refl 976
law 4772
subst 4771 439 1396 1657 4773
refl 4767
law 4775
subst 4769 976 4709 4774 4776
+ 0 4600
= 4601 4778
= 4599 4648
refl 975
law 4781
subst 4780 974 1381 4672 4782
refl 977
law 4784
subst 4779 975 4708 4783 4785
subst 4602 4767 4710 4777 4786
subst 4602 4710 4625 4766 4787
subst 4602 4625 4604 4707 4788
subst 4602 4604 348 4622 4789
intro 4790
intro 4791
gen 4792
gen 4793
gen 4794
gen 4795
gen 4796
gen 4797
gen 4798
mp 987 4598 4799
intro 4800
* 1 125
+ 4802 8
= 0 4803
= 4803 0
spec 6 0 1269
= 4803 16
spec 52 20 1269
refl 964
law 4809
subst 4807 963 1 4808 4810
subst 4805 5 0 4806 4811
subst 4804 964 0 4812 4810
subst 613 0 964 4813 1269
intro 4814
gen 4815
gen 4816
gen 4817
mp 969 4801 4818
intro 4819
spec 18 0 1269
spec 17 54 4821
s 2
+ 8 1
s 4824
= 4825 206
refl 4823
law 4827
subst 4826 2 0 3346 4828
addS 0 1
law 4830
subst 3262 4823 206 4829 4831
subst 3261 3250 206 4832 3464
subst 3730 3250 263 4822 4833
gen 4834
mp 962 4820 4835
intro 4836
= 972 0
+ 8 20
+ 20 125
= 4840 28
refl 4839
law 4842
subst 4841 20 0 1269 4843
+ 0 125
= 972 4845
refl 953
law 4847
subst 4846 125 8 1269 4848
subst 4838 4839 11 4844 4849
intro 4850
intro 4851
gen 4852
gen 4853
gen 4854
gen 4855
mp 960 4837 4856
intro 4857
* 752 0
= 4859 72
imp 4860 92
all 4861
imp 4862 92
imp 409 4863
spec 712 0 1269
spec 711 8 4865
spec 4864 125 4866
mp 915 1269 1269
intro 4868
intro 4869
mp 927 1269 4870
intro 4871
dne 4872
mp 915 4867 4873
mp 935 1269 4874
spec 4864 20 4866
mp 925 1269 1269
intro 4877
intro 4878
mp 927 1269 4879
intro 4880
dne 4881
mp 919 1269 1269
intro 4883
intro 4884
mp 924 4882 4885
intro 4886
dne 4887
mp 919 4876 4888
mp 940 1269 4889
imp 4424 92
= 62 2047
imp 4892 92
all 4893
imp 4894 92
= 62 1374
imp 4896 92
all 4897
imp 4898 92
= 62 2003
imp 4900 92
all 4901
imp 4902 92
imp 4899 4903
imp 4895 4904
imp 4891 4905
imp 2451 92
all 4907
imp 4908 92
imp 1211 92
all 4910
imp 4911 92
imp 1183 732
imp 1168 4913
all 4914
imp 4915 92
imp 4912 4916
imp 4917 92
imp 4918 92
imp 4909 4919
imp 4920 92
= 62 4635
imp 4922 92
all 4923
imp 4924 92
= 62 1845
imp 4926 92
all 4927
imp 4928 92
imp 4929 746
imp 4925 4930
imp 4921 4931
all 4932
= 319 1057
imp 4934 92
all 4935
imp 4936 92
= 319 1059
imp 4938 92
all 4939
imp 4940 92
imp 1168 375
imp 1156 4942
all 4943
imp 4944 92
imp 4941 4945
imp 4946 92
imp 4947 92
imp 4937 4948
imp 4949 92
= 62 4719
imp 4951 92
all 4952
imp 4953 92
imp 4925 756
imp 4954 4955
imp 4950 4956
all 4957
all 4958
imp 1164 733
all 4960
imp 4961 92
imp 727 4962
imp 4963 92
imp 4964 92
imp 1617 4965
imp 4966 92
* 20 1054
= 62 4968
imp 4969 92
all 4970
imp 4971 92
imp 4972 757
imp 4967 4973
all 4974
all 4975
all 4976
spec 763 140 1269
spec 4977 125 4978
spec 4959 20 4979
spec 4933 8 4980
spec 4906 0 4981
mp 741 4982 1269
mp 746 4983 1269
mp 751 4984 1269
intro 4985
intro 4986
gen 4987
mp 941 4890 4988
intro 4989
mp 944 4875 4990
intro 4991
intro 4992
gen 4993
gen 4994
gen 4995
gen 4996
mp 952 4858 4997
intro 4998
spec 903 0 1269
= 439 140
imp 5001 92
all 5002
imp 5003 92
= 73 728
imp 5005 92
all 5006
imp 5007 92
imp 4132 432
imp 5008 5009
spec 703 0 1269
spec 702 140 5011
spec 5010 125 5012
mp 510 5013 1269
mp 5004 5014 1269
mp 375 5000 5015
imp 888 432
imp 915 5017
spec 702 20 5011
spec 5018 8 5019
mp 371 5020 1269
mp 401 5021 1269
mp 252 5016 5022
intro 5023
intro 5024
gen 5025
intro 5026
intro 5027
intro 5028
gen 5029
gen 5030
gen 5031
gen 5032
mp 911 4999 5033
intro 5034
* 54 54
+ 5036 0
= 5037 72
imp 5038 92
all 5039
imp 5040 92
= 263 5036
imp 5042 92
all 5043
imp 5044 92
= 5037 8
imp 5046 92
all 5047
imp 5048 92
imp 5049 267
imp 5045 5050
spec 3721 5036 3722
spec 5051 62 5052
= 54 5036
imp 3330 267
spec 123 54 1269
spec 5055 5036 5056
= 0 5036
spec 59 54 1269
refl 5036
law 5060
subst 5058 5036 54 5059 5061
mp 5054 5057 5062
mp 5045 5053 5063
= 5037 161
imp 5065 92
all 5066
imp 5067 92
imp 267 5068
imp 318 5069
* 54 20
+ 5071 0
= 5072 470
imp 5073 92
all 5074
imp 5075 92
imp 121 5076
imp 656 5077
all 5078
= 5072 161
imp 5080 92
all 5081
imp 5082 92
imp 121 5083
imp 318 5084
all 5085
all 5086
spec 170 54 1269
spec 5087 8 5088
spec 5079 54 5089
spec 5070 0 5090
mp 343 5091 1269
mp 267 5092 1269
mp 5041 5064 5093
intro 5094
intro 5095
gen 5096
gen 5097
mp 902 5035 5098
intro 5099
= 472 936
imp 5101 92
all 5102
imp 5103 92
imp 5104 888
imp 888 5104
imp 5106 92
imp 5105 5107
imp 751 252
imp 252 751
imp 5110 92
imp 5109 5111
imp 5112 92
imp 4545 5113
spec 814 0 1269
spec 813 20 5115
spec 5114 125 5116
mp 883 5117 1269
mp 5105 1269 1269
intro 5119
intro 5120
mp 5108 5118 5121
intro 5122
dne 5123
= 161 1767
spec 5102 8 1269
= 159 0
subst 5127 73 1767 2948 1269
mp 5125 5126 5128
intro 5129
mp 5104 5124 5130
intro 5131
intro 5132
gen 5133
gen 5134
gen 5135
gen 5136
mp 894 5100 5137
intro 5138
* 570 20
+ 5140 0
= 5141 161
imp 5142 92
all 5143
imp 5144 92
= 870 5140
imp 5146 92
all 5147
imp 5148 92
s 1053
+ 5150 0
* 572 125
= 5151 5152
imp 5153 92
all 5154
imp 5155 92
+ 5152 0
= 5157 8
imp 5158 92
all 5159
imp 5160 92
= 5151 8
imp 5162 92
all 5163
imp 5164 92
imp 5161 5165
imp 5156 5166
s 1379
+ 5168 0
= 5169 20
imp 5170 92
all 5171
imp 5172 92
= 5169 8
imp 5174 92
all 5175
imp 5176 92
imp 121 5177
imp 5173 5178
all 5179
* 275 8
s 161
spec 138 5182 1269
spec 5180 5181 5183
spec 5167 73 5184
+ 159 54
+ 5186 0
= 5187 5140
imp 5188 92
all 5189
imp 5190 92
= 870 5186
imp 5192 92
all 5193
imp 5194 92
+ 1053 54
= 5151 5196
imp 5197 92
all 5198
imp 5199 92
+ 5196 0
= 5201 8
imp 5202 92
all 5203
imp 5204 92
imp 5205 5165
imp 5200 5206
+ 161 54
spec 5180 5208 5183
spec 5207 5181 5209
= 5182 5208
= 869 0
imp 5212 5165
spec 123 5182 1269
spec 5213 5208 5214
+ 54 936
= 0 5186
= 5186 0
+ 936 54
+ 747 0
+ 0 747
= 5220 5221
spec 18 936 1269
spec 5222 54 5223
= 5186 3250
refl 5208
law 5226
subst 5225 161 936 2971 5227
subst 5218 5219 5216 5224 5228
subst 5217 5208 5216 5229 5227
+ 747 54
= 0 5231
= 5231 0
+ 936 1
s 5234
+ 747 1
s 5236
= 5237 206
add0 936
law 5239
refl 5235
law 5241
subst 5238 5234 936 5240 5242
addS 936 1
law 5244
subst 5233 5235 4211 5243 5245
refl 5219
law 5247
subst 5232 5219 4211 5246 5248
= 869 206
refl 5182
law 5251
subst 5250 161 936 2971 5252
subst 5212 4211 5219 5249 5253
subst 5212 5219 5216 5224 5254
subst 5212 5216 5208 5230 5255
mp 5211 5215 5256
mp 5195 5210 5257
+ 159 20
+ 5259 0
= 5260 5140
imp 5261 92
all 5262
imp 5263 92
= 5187 5259
imp 5265 92
all 5266
imp 5267 92
+ 1053 125
= 5201 5269
imp 5270 92
all 5271
imp 5272 92
+ 5269 0
= 5274 8
imp 5275 92
all 5276
imp 5277 92
imp 5278 5205
imp 5273 5279
+ 1379 54
+ 5281 0
= 5282 20
imp 5283 92
all 5284
imp 5285 92
= 5282 8
imp 5287 92
all 5288
imp 5289 92
imp 121 5290
imp 5286 5291
all 5292
+ 161 8
spec 138 5208 1269
spec 5293 5294 5295
spec 5280 5181 5296
= 160 159
imp 5298 92
all 5299
imp 5300 92
+ 1053 0
= 5302 1053
imp 5303 92
all 5304
imp 5305 92
+ 1053 8
= 5201 5307
imp 5308 92
all 5309
imp 5310 92
imp 267 5311
imp 5306 5312
+ 1379 0
= 5314 1379
imp 5315 92
all 5316
imp 5317 92
+ 1379 20
+ 5319 0
+ 1379 8
= 5320 5321
imp 5322 92
all 5323
imp 5324 92
imp 121 5325
imp 5318 5326
all 5327
+ 2466 0
= 5329 125
imp 5330 92
all 5331
imp 5332 92
+ 2466 20
+ 5334 0
= 5335 148
imp 5336 92
all 5337
imp 5338 92
imp 121 5339
imp 5333 5340
all 5341
all 5342
spec 157 161 1269
spec 5343 161 5344
spec 5328 54 5345
spec 5313 8 5346
spec 110 161 1269
mp 5301 5347 5348
mp 343 5349 1269
mp 5268 5297 5350
= 5294 5181
= 5259 0
imp 5353 5278
spec 123 5294 1269
spec 5354 5181 5355
+ 8 936
= 0 5140
= 5140 0
* 3375 8
+ 54 140
* 5361 20
= 5362 0
+ 3327 161
+ 5071 159
= 5365 0
+ 8 161
+ 20 159
= 5368 28
refl 5367
law 5370
subst 5369 161 936 2971 5371
+ 0 159
= 5365 5373
spec 59 8 1269
refl 5364
law 5376
subst 5374 3327 8 5375 5377
subst 5366 5367 5357 5372 5378
* 5361 0
+ 58 472
= 5380 5381
* 3727 0
+ 58 62
= 5383 5384
all 5385
spec 83 54 1269
spec 5386 125 5387
spec 5382 8 5388
subst 5363 5364 5357 5379 5389
= 5140 1767
= 570 0
+ 125 54
= 141 4770
spec 18 125 1269
spec 5394 54 5395
+ 140 54
= 0 5397
= 5397 0
+ 125 1
s 5400
+ 140 1
s 5402
= 5403 206
add0 125
law 5405
refl 5401
law 5407
subst 5404 5400 125 5406 5408
addS 125 1
law 5410
subst 5399 5401 275 5409 5411
refl 5393
law 5413
subst 5398 5393 275 5412 5414
subst 5392 5393 3375 5396 5415
refl 5181
law 5417
subst 5391 275 3375 5416 5418
subst 5359 5360 5357 5390 5419
subst 5358 5181 5357 5420 5418
+ 936 8
spec 5222 8 5223
= 5259 45
refl 5294
law 5425
subst 5424 161 936 2971 5426
subst 5353 5422 5357 5423 5427
subst 5353 5357 5181 5421 5428
mp 5352 5356 5429
mp 5264 5351 5430
mp 5191 5258 5431
mp 5149 5185 5432
= 4317 140
imp 5434 92
all 5435
imp 5436 92
= 5157 470
imp 5438 92
all 5439
imp 5440 92
imp 134 5441
imp 5437 5442
s 728
+ 5444 0
= 5445 436
imp 5446 92
all 5447
imp 5448 92
* 5444 20
+ 5450 0
= 5451 437
imp 5452 92
all 5453
imp 5454 92
imp 121 5455
imp 5449 5456
all 5457
s 1059
+ 5459 0
= 5460 125
imp 5461 92
all 5462
imp 5463 92
* 5459 20
+ 5465 0
= 5466 161
imp 5467 92
all 5468
imp 5469 92
imp 121 5470
imp 5464 5471
all 5472
all 5473
spec 170 275 1269
spec 5474 20 5475
spec 5458 8 5476
spec 5443 0 5477
mp 868 5478 1269
mp 121 5479 1269
mp 5145 5433 5480
intro 5481
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
gen 5487
mp 881 5139 5488
intro 5489
imp 217 92
spec 568 0 1269
spec 567 8 5492
mp 5491 5493 1269
mp 199 1269 5494
intro 5495
dne 5496
intro 5497
gen 5498
gen 5499
mp 864 5490 5500
intro 5501
spec 857 0 1269
spec 856 54 5503
mp 779 5504 1269
spec 100 0 1269
mp 100 5505 5506
intro 5507
gen 5508
mp 860 5502 5509
intro 5510
imp 337 92
imp 205 134
imp 409 5513
spec 847 8 1269
spec 5514 0 5515
mp 432 5516 1269
mp 205 5517 1269
mp 121 4207 5518
spec 847 0 1269
spec 846 8 5520
mp 252 5521 1269
mp 5512 5522 1269
mp 217 5519 5523
mp 117 1269 5524
intro 5525
= 0 8
subst 117 1 8 3178 1269
intro 5528
= 51 20
imp 5530 92
all 5531
imp 5532 92
spec 853 8 1269
subst 371 0 1 1269 1269
mp 5533 5534 5535
mp 337 5529 5536
refl 0
law 5538
subst 5527 0 8 5537 5539
mp 117 1269 5540
intro 5541
mp 205 5526 5542
intro 5543
dne 5544
mp 117 1269 5545
intro 5546
subst 5527 0 1 1269 5539
subst 613 1 0 5548 1269
intro 5549
spec 853 0 1269
subst 252 8 1 1269 1269
mp 852 5551 5552
mp 204 5550 5553
mp 117 1269 5554
intro 5555
mp 5512 5547 5556
intro 5557
dne 5558
intro 5559
intro 5560
gen 5561
gen 5562
mp 858 5511 5563
intro 5564
spec 52 0 1269
= 0 3415
refl 51
law 5568
subst 5567 51 8 1269 5569
subst 613 51 1 5566 5570
mp 337 1269 5571
intro 5572
gen 5573
mp 851 1269 5574
intro 5575
dne 5576
intro 5577
gen 5578
mp 854 5565 5579
intro 5580
= 4612 20
imp 5582 92
all 5583
imp 5584 92
= 126 161
imp 5586 92
all 5587
imp 5588 92
= 141 159
imp 5590 92
all 5591
imp 5592 92
= 160 8
imp 5594 92
all 5595
imp 5596 92
imp 5597 4239
imp 5593 5598
= 4647 20
imp 5600 92
all 5601
imp 5602 92
= 4647 8
imp 5604 92
all 5605
imp 5606 92
imp 121 5607
imp 5603 5608
all 5609
spec 138 20 1269
spec 5610 73 5611
spec 5599 8 5612
= 141 470
imp 5614 92
all 5615
imp 5616 92
imp 267 5617
spec 843 20 1269
spec 5618 0 5619
imp 4380 267
imp 115 5621
spec 223 1 1269
spec 5622 0 5623
spec 115 0 1269
mp 115 5624 5625
subst 204 1 0 1269 3455
mp 204 1269 5627
intro 5628
mp 4380 5626 5629
mp 267 5620 5630
mp 5589 5613 5631
= 161 0
imp 5633 5597
spec 123 73 1269
spec 5634 8 5635
mp 429 5636 1269
mp 5585 5632 5637
intro 5638
* 20 1
mul0 20
law 5641
= 161 319
refl 73
law 5644
subst 5643 0 1 1269 5645
subst 5633 5640 1 5642 5646
= 0 161
subst 5648 73 8 1269 5645
subst 613 73 1 5647 5649
mp 337 1269 5650
intro 5651
mp 205 5639 5652
mp 130 1269 5653
intro 5654
gen 5655
mp 431 1269 5656
intro 5657
dne 5658
intro 5659
intro 5660
gen 5661
gen 5662
mp 848 5581 5663
intro 5664
+ 2256 0
= 5666 72
imp 5667 92
all 5668
imp 5669 92
= 28 2256
imp 5671 92
all 5672
imp 5673 92
= 126 4396
imp 5675 92
all 5676
imp 5677 92
+ 4396 0
= 5679 8
imp 5680 92
all 5681
imp 5682 92
imp 5683 134
imp 5678 5684
= 141 20
imp 5686 92
all 5687
imp 5688 92
imp 121 4239
imp 5689 5690
all 5691
spec 138 8 1269
spec 5692 2234 5693
spec 5685 62 5694
= 8 2234
imp 613 134
spec 123 8 1269
spec 5697 2234 5698
= 0 2256
spec 56 8 1269
refl 2234
law 5702
subst 5700 2234 8 5701 5703
mp 5696 5699 5704
mp 5674 5695 5705
= 28 20
imp 5707 92
all 5708
imp 5709 92
= 5679 161
imp 5711 92
all 5712
imp 5713 92
imp 267 5714
imp 4231 5715
= 141 140
imp 5717 92
all 5718
imp 5719 92
= 160 470
imp 5721 92
all 5722
imp 5723 92
imp 121 5724
imp 5720 5725
all 5726
= 4647 125
imp 5728 92
all 5729
imp 5730 92
+ 1056 0
= 5732 161
imp 5733 92
all 5734
imp 5735 92
imp 121 5736
imp 5731 5737
all 5738
all 5739
spec 170 8 1269
spec 5740 8 5741
spec 5727 54 5742
spec 5716 0 5743
spec 110 8 1269
mp 5710 5744 5745
mp 267 5746 1269
mp 5670 5706 5747
intro 5748
gen 5749
gen 5750
mp 844 5665 5751
intro 5752
mp 371 4539 1269
mp 252 5754 1269
intro 5755
intro 5756
gen 5757
intro 5758
gen 5759
gen 5760
mp 837 5753 5761
intro 5762
= 73 436
imp 5764 92
all 5765
imp 5766 92
imp 4122 432
imp 5767 5768
spec 702 125 5011
spec 5769 20 5770
mp 375 5771 1269
mp 497 5772 1269
mp 371 4539 5773
mp 252 5774 1269
intro 5775
intro 5776
gen 5777
intro 5778
intro 5779
gen 5780
gen 5781
gen 5782
mp 834 5763 5783
intro 5784
imp 756 252
imp 252 756
imp 5787 92
imp 5786 5788
imp 4903 371
imp 371 4903
imp 5791 92
imp 5790 5792
imp 5793 92
imp 4545 5794
imp 1281 375
imp 375 1281
imp 5797 92
imp 5796 5798
imp 5799 92
imp 802 5800
all 5801
spec 814 8 1269
spec 5802 20 5803
spec 5795 0 5804
mp 818 5805 1269
mp 5786 1269 1269
intro 5807
intro 5808
mp 5789 5806 5809
intro 5810
dne 5811
subst 432 72 929 4098 1269
mp 756 5812 5813
intro 5814
mp 819 1269 5815
= 73 161
imp 5817 92
all 5818
imp 5819 92
imp 919 5820
spec 798 0 1269
spec 797 8 5822
spec 5821 20 5823
mp 252 5824 1269
subst 432 929 72 4101 5825
intro 5826
mp 820 5816 5827
intro 5828
intro 5829
gen 5830
gen 5831
gen 5832
mp 827 5785 5833
intro 5834
spec 56 20 1269
= 62 161
imp 5837 92
all 5838
imp 5839 92
imp 371 779
imp 252 5841
all 5842
imp 5843 92
imp 775 5844
imp 5845 92
imp 5846 92
imp 100 5847
imp 5848 92
= 58 125
imp 5850 92
all 5851
imp 5852 92
imp 375 779
imp 371 5854
all 5855
imp 5856 92
imp 5853 5857
imp 5858 92
imp 5859 92
imp 775 5860
imp 5861 92
= 62 4353
imp 5863 92
all 5864
imp 5865 92
imp 991 5866
imp 1281 5867
imp 5862 5868
= 58 140
imp 5870 92
all 5871
imp 5872 92
imp 510 779
imp 375 5874
all 5875
imp 5876 92
imp 5873 5877
imp 5878 92
imp 5879 92
imp 5853 5880
imp 5881 92
imp 751 2260
imp 756 5883
imp 5882 5884
all 5885
imp 732 375
imp 510 5887
all 5888
imp 5889 92
imp 723 5890
imp 5891 92
imp 5892 92
imp 727 5893
imp 5894 92
imp 746 756
imp 751 5896
imp 5895 5897
all 5898
all 5899
spec 763 0 1269
spec 762 8 5901
spec 5900 54 5902
spec 5886 20 5903
spec 5869 0 5904
spec 790 0 1269
spec 789 8 5906
mp 802 5907 1269
mp 5849 5905 5908
= 1767 73
spec 5838 20 1269
subst 5648 73 1767 2948 5645
mp 5910 5911 5912
intro 5913
mp 5840 5909 5914
mp 806 5915 1269
subst 432 2256 20 5836 5916
intro 5917
mp 807 1269 5918
= 73 470
imp 5920 92
all 5921
imp 5922 92
imp 915 5923
spec 797 20 5822
spec 5924 8 5925
mp 371 5926 1269
intro 5927
mp 808 5919 5928
intro 5929
intro 5930
gen 5931
gen 5932
gen 5933
mp 815 5835 5934
intro 5935
= 472 539
imp 5937 92
all 5938
imp 5939 92
* 125 67
= 5941 72
spec 5938 67 1269
* 140 929
= 5944 0
* 319 8
* 470 20
= 5947 1767
refl 5946
law 5949
subst 5948 319 20 1269 5950
= 0 5947
spec 2009 8 2838
subst 5952 5946 5941 5953 5950
subst 5945 5946 72 5951 5954
mp 5942 5943 5955
intro 5956
mp 5940 1269 5957
intro 5958
gen 5959
mp 400 1269 5960
intro 5961
dne 5962
intro 5963
gen 5964
gen 5965
gen 5966
mp 799 5936 5967
intro 5968
spec 100 8 1269
mp 775 1269 5970
mp 100 1269 5506
spec 766 0 1269
spec 765 54 5973
mp 768 5974 5755
intro 5975
intro 5976
gen 5977
mp 782 5972 5978
intro 5979
mp 785 5971 5980
intro 5981
intro 5982
gen 5983
gen 5984
mp 791 5969 5985
intro 5986
spec 95 8 1269
subst 409 8 0 1269 5988
intro 5989
gen 5990
gen 5991
mp 767 5987 5992
intro 5993
* 140 1059
= 62 5995
imp 5996 92
all 5997
imp 5998 92
= 62 1377
imp 6000 92
all 6001
imp 6002 92
imp 6003 252
imp 5999 6004
all 6005
imp 6006 92
imp 4899 6007
imp 6008 92
imp 6009 92
imp 4895 6010
imp 6011 92
imp 6012 92
all 6013
* 436 1057
= 62 6015
imp 6016 92
all 6017
imp 6018 92
imp 6019 376
all 6020
imp 6021 92
imp 252 6022
imp 6023 92
imp 6024 92
imp 5999 6025
imp 6026 92
imp 6027 92
all 6028
imp 6029 92
spec 698 931 1269
spec 6030 936 6031
= 73 2003
imp 6033 92
all 6034
imp 6035 92
= 319 1374
imp 6037 92
all 6038
imp 6039 92
= 319 2047
imp 6041 92
all 6042
imp 6043 92
mp 6009 1269 1269
intro 6045
intro 6046
mp 6011 1269 6047
intro 6048
dne 6049
mp 6006 1269 1269
intro 6051
intro 6052
mp 6008 6050 6053
intro 6054
dne 6055
spec 6005 20 6056
= 742 742
spec 6042 436 1269
refl 742
law 6060
mp 6058 6059 6061
intro 6062
mp 6044 6057 6063
= 747 747
spec 6038 140 1269
refl 747
law 6067
mp 6065 6066 6068
intro 6069
mp 6040 6064 6070
= 319 1689
imp 6072 92
all 6073
imp 6074 92
= 73 1689
imp 6076 92
all 6077
imp 6078 92
imp 409 888
imp 497 6080
= 439 20
imp 6082 92
all 6083
imp 6084 92
imp 432 4122
imp 6085 6086
all 6087
spec 703 20 1269
spec 6088 8 6089
spec 6081 2003 6090
= 319 1377
imp 6092 92
all 6093
imp 6094 92
= 319 5995
imp 6096 92
all 6097
imp 6098 92
* 436 1059
= 62 6100
imp 6101 92
all 6102
imp 6103 92
imp 6104 371
imp 6019 6105
= 73 1377
imp 6107 92
all 6108
imp 6109 92
all 6106
imp 6111 92
imp 6110 6112
= 73 5995
imp 6114 92
all 6115
imp 6116 92
imp 6113 92
imp 6118 92
imp 6117 6119
mp 6118 1269 1269
intro 6121
intro 6122
mp 6120 1269 6123
intro 6124
dne 6125
mp 6111 1269 1269
intro 6127
intro 6128
mp 6113 6126 6129
intro 6130
dne 6131
spec 6106 20 6132
mp 6099 6133 1269
mp 6095 6134 1269
mp 401 6091 6135
= 62 1753
imp 6137 92
all 6138
imp 6139 92
spec 4438 140 4442
mp 4918 1269 1269
intro 6142
intro 6143
mp 4920 1269 6144
intro 6145
dne 6146
mp 4915 1269 1269
intro 6148
intro 6149
mp 4917 6147 6150
intro 6151
dne 6152
spec 4914 0 6153
= 2007 5995
imp 6155 92
all 6156
imp 6157 92
spec 4366 728 4377
mp 4358 6159 1269
subst 4149 319 8 1269 2716
mp 6117 1269 1269
intro 6162
intro 6163
mp 6120 1269 6164
intro 6165
dne 6166
subst 6019 8 319 6161 6167
mp 6158 6160 6168
mp 1183 6154 6169
= 2007 1377
imp 6171 92
all 6172
imp 6173 92
spec 4366 436 4377
mp 4358 6175 1269
mp 6110 1269 1269
intro 6177
intro 6178
mp 6113 6126 6179
intro 6180
dne 6181
subst 6104 8 319 6161 6182
mp 6174 6176 6183
mp 732 6170 6184
mp 510 6141 6185
subst 6140 319 8 1269 6186
mp 6079 6136 6187
mp 6075 1269 6188
intro 6189
gen 6190
mp 408 6071 6191
intro 6192
dne 6193
mp 6036 1269 6194
intro 6195
gen 6196
mp 6014 6032 6197
intro 6198
dne 6199
mp 756 1269 6200
intro 6201
= 2822 1
subst 6203 1 8 3178 4808
subst 4270 929 1 6204 4275
spec 105 0 1269
subst 432 1 929 6205 6206
mp 756 1269 6207
intro 6208
mp 5512 6202 6209
intro 6210
dne 6211
intro 6212
intro 6213
intro 6214
gen 6215
gen 6216
gen 6217
gen 6218
gen 6219
mp 764 5994 6220
intro 6221
spec 399 0 1269
= 140 206
imp 6224 92
all 6225
spec 211 125 1269
mp 4358 6227 1269
= 161 20
* 161 206
= 6230 233
* 159 206
* 125 206
= 6232 6233
= 159 125
imp 6234 6235
* 1053 206
= 6237 234
= 1053 8
imp 6238 6239
all 6240
spec 242 161 1269
spec 6241 20 6242
spec 6236 0 6243
= 2976 319
= 2863 0
* 597 8
* 1003 20
= 6248 0
subst 6249 159 747 1644 1269
* 8 2003
= 0 6248
* 2003 8
* 1689 20
= 6254 0
* 125 931
= 2855 0
* 936 140
spec 2965 140 2966
* 161 140
= 2863 1396
refl 6260
law 6262
subst 6261 161 936 2971 6263
= 0 2863
spec 2978 140 2979
subst 6265 6260 6256 6266 6263
subst 6257 6260 6258 6264 6267
subst 6257 6258 6251 6259 6268
* 125 470
* 140 1056
= 6271 472
refl 6270
law 6273
subst 6272 470 931 1399 6274
spec 2108 8 2109
subst 6255 6270 6256 6275 6276
subst 6255 6256 6251 6269 6277
= 6248 1767
refl 6247
law 6280
subst 6279 597 2003 2114 6281
subst 6249 6253 6251 6278 6282
subst 6252 6247 6251 6283 6281
subst 6246 6258 6251 6259 6264
subst 6246 6251 6247 6284 6285
subst 6246 6247 747 6250 6286
subst 6245 140 206 1269 6287
mp 6231 6244 6288
mp 6229 1269 6289
intro 6290
gen 6291
mp 6226 6228 6292
intro 6293
dne 6294
mp 429 6223 6295
intro 6296
mp 401 1269 6297
intro 6298
gen 6299
mp 708 1269 6300
intro 6301
dne 6302
intro 6303
intro 6304
gen 6305
gen 6306
gen 6307
mp 719 6222 6308
intro 6309
= 2024 159
imp 6311 92
all 6312
imp 6313 92
spec 6312 0 1269
= 6247 0
* 125 73
* 140 161
= 6318 472
refl 6317
law 6320
subst 6319 73 8 1269 6321
= 0 6318
= 6318 0
* 125 1767
* 140 936
= 6326 0
* 0 539
= 2293 62
refl 6328
law 6330
subst 6329 539 752 2019 6331
* 2822 20
spec 2826 20 2827
* 319 20
* 470 125
= 6336 2822
refl 6335
law 6338
subst 6337 319 2822 2833 6339
= 0 6336
spec 2009 20 2838
subst 6341 6335 6325 6342 6339
subst 6327 6335 6333 6340 6343
subst 6327 6333 6328 6334 6344
subst 6327 6328 3915 6332 6345
subst 6319 73 1767 2948 6321
subst 6324 6325 3915 6346 6347
subst 6323 6317 3915 6348 6321
= 6253 0
* 20 2822
= 6256 0
* 1767 125
spec 3063 125 3064
* 73 125
= 6260 1791
refl 6355
law 6357
subst 6356 73 1767 2948 6358
= 0 6260
spec 1777 125 3073
subst 6360 6355 6351 6361 6358
subst 6352 6355 6353 6359 6362
subst 6352 6353 3915 6354 6363
* 20 319
= 6270 319
refl 6365
law 6367
subst 6366 319 2822 2833 6368
spec 2006 0 2012
subst 6350 6365 6351 6369 6370
subst 6350 6351 3915 6364 6371
= 6247 67
refl 705
law 6374
subst 6373 539 752 2019 6375
subst 6316 4859 3915 6372 6376
subst 6316 3915 6317 6349 6377
subst 6316 6317 161 6322 6378
mp 706 6315 6379
intro 6380
mp 6314 1269 6381
intro 6382
gen 6383
mp 431 1269 6384
intro 6385
dne 6386
intro 6387
gen 6388
gen 6389
gen 6390
mp 713 6310 6391
intro 6392
= 472 20
imp 6394 92
all 6395
imp 6396 92
= 439 125
imp 6398 92
all 6399
imp 6400 92
= 2008 20
spec 6399 62 1269
* 436 72
= 6404 0
* 1056 8
= 6406 0
= 6406 67
refl 2007
law 6409
subst 6408 470 125 1269 6410
subst 6407 319 20 1269 6411
= 0 6406
spec 1866 0 1867
subst 6413 2007 2008 6414 6410
subst 6405 2007 20 6412 6415
mp 6402 6403 6416
intro 6417
mp 6401 1269 6418
intro 6419
gen 6420
mp 400 1269 6421
intro 6422
dne 6423
mp 6397 1269 6424
intro 6425
gen 6426
mp 400 1269 6427
intro 6428
dne 6429
intro 6430
intro 6431
gen 6432
gen 6433
gen 6434
mp 704 6393 6435
intro 6436
imp 510 376
all 6438
imp 6439 92
imp 252 6440
imp 6441 92
imp 6442 92
imp 375 6443
imp 6444 92
imp 6445 92
all 6446
imp 6447 92
imp 4231 6448
= 28 140
imp 6450 92
all 6451
imp 6452 92
imp 6453 693
all 6454
spec 696 8 1269
spec 6455 8 6456
spec 6449 0 6457
mp 5710 6458 5745
gen 6459
gen 6460
mp 699 6437 6461
intro 6462
= 28 275
imp 6464 92
all 6465
imp 6466 92
imp 6467 693
all 6468
all 6469
imp 696 6470
all 6471
imp 3635 693
all 6473
all 6474
ind 696
imp 371 253
all 6477
imp 6478 92
imp 95 6479
imp 6480 92
imp 6481 92
imp 252 6482
imp 6483 92
spec 691 0 1269
= 73 20
imp 6486 92
all 6487
imp 6488 92
imp 371 371
imp 252 6490
all 6491
imp 6492 92
imp 6489 6493
imp 6494 92
imp 6495 92
imp 432 6496
imp 6497 92
spec 247 8 1269
mp 3635 6499 1269
subst 338 8 1 6500 3177
spec 261 0 1269
subst 6498 1 8 6501 6502
mp 6484 6485 6503
intro 6504
intro 6505
gen 6506
gen 6507
mp 6475 6476 6508
imp 312 5527
= 320 20
imp 6511 92
all 6512
imp 6513 92
imp 6514 92
imp 297 6515
imp 6516 92
imp 318 6517
imp 6518 92
imp 6510 6519
imp 6520 92
imp 6521 92
all 6522
spec 363 0 1269
spec 362 8 6524
imp 680 92
all 6526
imp 6527 92
imp 527 92
all 6529
= 11 140
imp 6531 92
all 6532
imp 6533 92
= 28 436
imp 6535 92
all 6536
imp 6537 92
imp 6538 693
= 28 728
imp 6540 92
all 6541
imp 6542 92
imp 6543 693
all 6544
spec 6545 0 1269
spec 6539 20 6546
= 10 570
imp 6548 92
all 6549
imp 6550 92
spec 366 0 1269
spec 365 125 6552
= 126 570
imp 6554 92
all 6555
imp 6556 92
imp 4239 199
imp 660 6558
imp 121 4284
imp 4309 6560
all 6561
spec 138 206 1269
spec 6562 20 6563
spec 6559 275 6564
mp 6518 1269 1269
intro 6566
intro 6567
mp 6520 1269 6568
intro 6569
dne 6570
= 1 20
imp 6572 92
= 5 125
imp 6574 92
all 6575
imp 6576 92
spec 5622 20 5623
spec 115 20 1269
mp 6577 6578 6579
subst 204 1 20 1269 3455
mp 312 1269 6581
intro 6582
mp 6573 6580 6583
mp 318 6571 6584
mp 297 1269 1269
intro 6586
intro 6587
mp 6516 6585 6588
intro 6589
dne 6590
mp 297 6565 6591
mp 6557 6592 1269
mp 6551 6553 6593
mp 6534 6547 6594
imp 732 511
all 6596
imp 6597 92
imp 375 6598
imp 6599 92
imp 6600 92
imp 510 6601
imp 6602 92
imp 6603 92
all 6604
imp 6605 92
spec 6604 0 1269
= 20 125
imp 4359 6608
= 976 140
imp 6610 92
all 6611
imp 6612 92
imp 6613 92
imp 596 6614
imp 6615 92
imp 1052 6616
imp 6617 92
imp 6609 6618
imp 6619 92
imp 732 252
imp 375 6621
all 6622
imp 6623 92
imp 510 6624
imp 6625 92
imp 6626 92
imp 371 6627
imp 6628 92
imp 6629 6603
imp 6620 6630
= 8 140
imp 4367 6632
= 182 728
imp 6634 92
all 6635
imp 6636 92
+ 974 20
= 6638 436
imp 6639 92
all 6640
imp 6641 92
imp 6642 92
imp 6637 6643
imp 6644 92
imp 1048 6645
imp 6646 92
imp 6633 6647
imp 6648 92
imp 1183 252
imp 371 6650
all 6651
imp 6652 92
imp 732 6653
imp 6654 92
imp 6655 92
imp 252 6656
imp 6657 92
imp 1183 6621
all 6659
imp 6660 92
imp 510 6661
imp 6662 92
imp 6663 92
imp 732 6664
imp 6665 92
imp 6658 6666
imp 6649 6667
all 6668
= 728 1
imp 6670 651
= 182 1059
imp 6672 92
all 6673
imp 6674 92
+ 1360 20
= 6676 125
imp 6677 92
all 6678
imp 6679 92
imp 6680 92
imp 6675 6681
imp 6682 92
imp 1446 6683
imp 6684 92
imp 6671 6685
imp 6686 92
imp 1168 252
imp 371 6688
all 6689
imp 6690 92
imp 1183 6691
imp 6692 92
imp 6693 92
imp 252 6694
imp 6695 92
imp 1168 385
all 6697
imp 6698 92
imp 371 6699
imp 6700 92
imp 6701 92
imp 1183 6702
imp 6703 92
imp 6696 6704
imp 6687 6705
all 6706
all 6707
spec 685 125 1269
spec 6708 20 6709
spec 6669 8 6710
spec 6631 0 6711
mp 672 6712 1269
mp 527 6713 1269
mp 680 6607 6714
intro 6715
mp 6606 1269 6716
intro 6717
gen 6718
mp 6530 6595 6719
intro 6720
dne 6721
mp 6528 1269 6722
intro 6723
gen 6724
mp 6523 6525 6725
intro 6726
dne 6727
mp 693 1269 6728
intro 6729
subst 6498 1 8 3178 6502
mp 6484 6485 6731
intro 6732
mp 693 1269 6733
intro 6734
mp 5512 6730 6735
intro 6736
dne 6737
intro 6738
gen 6739
gen 6740
intro 6741
gen 6742
mp 6472 6509 6743
mp 697 6463 6744
intro 6745
imp 510 6621
all 6747
imp 6748 92
imp 510 6749
imp 6750 92
imp 6751 92
imp 375 6752
imp 6753 92
imp 6754 6603
imp 732 376
all 6756
imp 6757 92
imp 252 6758
imp 6759 92
imp 6760 92
imp 510 6761
imp 6762 92
imp 371 6621
all 6764
imp 6765 92
imp 510 6766
imp 6767 92
imp 6768 92
imp 252 6769
imp 6770 92
imp 6763 6771
all 6772
spec 396 20 1269
spec 6773 125 6774
spec 6755 0 6775
+ 140 439
= 448 6777
imp 6778 92
all 6779
imp 6780 92
imp 6781 92
all 6782
imp 6783 92
+ 140 1447
+ 436 974
= 6785 6786
imp 6787 92
all 6788
imp 6789 92
imp 6790 92
all 6791
imp 6792 92
imp 6629 6754
imp 6793 6794
+ 436 1553
+ 125 1360
= 6796 6797
imp 6798 92
all 6799
imp 6800 92
imp 6801 92
all 6802
imp 6803 92
imp 510 6650
all 6805
imp 6806 92
imp 732 6807
imp 6808 92
imp 6809 92
imp 375 6810
imp 6811 92
imp 6812 6658
imp 6804 6813
all 6814
+ 140 2521
+ 125 1531
= 6816 6817
imp 6818 92
all 6819
imp 6820 92
imp 6821 92
all 6822
imp 6823 92
imp 375 6688
all 6825
imp 6826 92
imp 1183 6827
imp 6828 92
imp 6829 92
imp 371 6830
imp 6831 92
imp 6832 6696
imp 6824 6833
all 6834
all 6835
spec 532 125 1269
spec 6836 8 6837
spec 6815 20 6838
spec 6795 0 6839
imp 4359 313
+ 439 8
= 6842 140
imp 6843 92
all 6844
imp 6845 92
imp 6846 92
imp 606 6847
imp 6848 92
imp 1052 6849
imp 6850 92
imp 6841 6851
imp 6852 92
+ 20 1447
= 6854 6786
imp 6855 92
all 6856
imp 6857 92
imp 6858 92
all 6859
imp 6860 92
imp 6853 6861
imp 337 4385
= 348 436
imp 6864 92
all 6865
imp 6866 92
imp 6867 92
imp 347 6868
imp 6869 92
imp 343 6870
imp 6871 92
imp 6863 6872
imp 6873 92
+ 728 319
= 420 6875
imp 6876 92
all 6877
imp 6878 92
imp 6879 92
all 6880
imp 6881 92
imp 6874 6882
all 6883
spec 648 20 1269
spec 6884 125 6885
spec 6862 8 6886
mp 672 6887 1269
mp 6784 6840 6888
mp 527 6889 1269
mp 519 6776 6890
intro 6891
intro 6892
gen 6893
gen 6894
gen 6895
gen 6896
mp 686 6746 6897
intro 6898
imp 312 204
= 4612 140
imp 6901 92
imp 538 6902
imp 6903 92
imp 6904 92
all 6905
imp 6906 92
imp 318 6907
imp 6908 92
imp 6900 6909
imp 6910 92
imp 6911 92
all 6912
= 298 436
imp 6914 92
imp 297 6915
imp 6916 92
imp 6917 92
all 6918
imp 6919 92
imp 343 6920
imp 6921 92
imp 557 6922
imp 6923 92
imp 6924 92
all 6925
imp 6926 92
spec 565 20 1269
spec 6927 8 6928
+ 436 472
= 471 6930
imp 6931 92
all 6932
imp 6933 92
imp 6934 92
all 6935
imp 6936 92
spec 6935 0 1269
+ 8 73
+ 125 5640
= 6939 6940
spec 640 1 1269
= 420 0
+ 161 20
= 6944 0
* 125 1
+ 140 6946
= 0 6947
= 6947 0
= 6947 141
refl 6940
law 6951
subst 6950 5640 1 5642 6952
subst 6949 5400 125 5406 6953
subst 6948 6940 125 6954 6952
= 8 125
imp 312 6956
+ 319 20
= 6958 140
imp 6959 92
all 6960
imp 6961 92
imp 6962 92
imp 4235 6963
imp 6964 92
imp 318 6965
imp 6966 92
imp 6957 6967
imp 6968 92
imp 650 337
= 160 436
imp 6971 92
imp 606 6972
imp 6973 92
imp 6974 92
all 6975
imp 6976 92
imp 656 6977
imp 6978 92
imp 6970 6979
imp 6980 92
imp 650 4385
+ 472 8
= 6983 436
imp 6984 92
all 6985
imp 6986 92
imp 6987 92
imp 538 6988
imp 6989 92
imp 656 6990
imp 6991 92
imp 6982 6992
imp 6993 92
imp 6994 6901
imp 6981 6995
imp 4359 337
= 10 728
imp 6998 92
all 6999
imp 7000 92
= 5732 728
imp 7002 92
imp 7001 7003
imp 7004 92
imp 7005 92
all 7006
imp 7007 92
imp 1052 7008
imp 7009 92
imp 6997 7010
imp 7011 92
= 0 436
imp 4359 7013
= 6842 728
imp 7015 92
all 7016
imp 7017 92
imp 7018 92
imp 606 7019
imp 7020 92
imp 1052 7021
imp 7022 92
imp 7014 7023
imp 7024 92
imp 7025 608
imp 7012 7026
all 7027
= 540 1059
imp 7029 92
imp 538 7030
imp 7031 92
imp 7032 92
all 7033
imp 7034 92
imp 318 7035
imp 7036 92
imp 534 7037
imp 7038 92
= 0 728
imp 312 7040
= 320 1059
imp 7042 92
all 7043
imp 7044 92
imp 7045 92
imp 297 7046
imp 7047 92
imp 318 7048
imp 7049 92
imp 7041 7050
imp 7051 92
= 298 728
imp 7052 7053
imp 7039 7054
all 7055
all 7056
spec 636 125 1269
spec 7057 20 7058
spec 7028 0 7059
spec 6996 8 7060
mp 6911 7061 1269
mp 6969 7062 1269
subst 6945 125 6940 6955 7063
+ 1767 8
= 0 6944
= 6944 45
refl 348
law 7068
subst 7067 73 1767 2948 7069
subst 7066 348 7065 7070 7069
+ 8 1767
= 28 45
spec 18 8 1269
spec 7073 1767 7074
= 420 28
refl 6939
law 7077
subst 7076 73 1767 2948 7078
subst 6943 7072 7065 7075 7079
subst 6943 7065 348 7071 7080
subst 6943 348 6940 7064 7081
mp 6941 6942 7082
intro 7083
mp 642 6938 7084
intro 7085
mp 6937 1269 7086
intro 7087
gen 7088
mp 6913 6929 7089
intro 7090
dne 7091
intro 7092
gen 7093
gen 7094
gen 7095
mp 649 6899 7096
intro 7097
imp 650 312
+ 597 0
= 7100 436
imp 7101 92
imp 606 7102
imp 7103 92
imp 7104 92
all 7105
imp 7106 92
imp 656 7107
imp 7108 92
imp 7099 7109
imp 7110 92
imp 6994 544
imp 7111 7112
imp 656 7113
imp 7025 611
imp 7012 7115
imp 1052 7116
all 7117
imp 7053 92
imp 297 7119
imp 7120 92
imp 7052 7121
imp 7039 7122
imp 318 7123
all 7124
all 7125
spec 630 125 1269
spec 7126 20 7127
spec 7118 8 7128
spec 7114 0 7129
mp 318 7130 6584
mp 551 7131 1269
mp 331 7132 1269
mp 299 1269 1269
intro 7134
intro 7135
mp 301 7133 7136
intro 7137
dne 7138
mp 299 1269 7139
intro 7140
+ 539 8
= 7142 0
mp 314 1269 1269
intro 7144
intro 7145
mp 330 1269 7146
intro 7147
dne 7148
mp 312 7149 1269
= 7142 16
spec 52 8 1269
= 539 1767
subst 7153 20 1 1269 4100
subst 4148 3415 1 7152 7154
refl 298
law 7156
subst 7151 72 1 7155 7157
subst 7143 5 0 4806 7158
subst 7143 0 125 7150 7159
mp 299 1269 7160
intro 7161
mp 714 7141 7162
intro 7163
dne 7164
intro 7165
intro 7166
gen 7167
gen 7168
gen 7169
gen 7170
mp 637 7098 7171
intro 7172
mp 548 1269 1269
intro 7174
intro 7175
mp 550 1269 7176
intro 7177
dne 7178
mp 318 7179 1269
= 7142 140
imp 7181 92
imp 660 7182
imp 7183 92
= 661 436
imp 7185 92
all 7186
imp 7187 92
imp 7188 92
imp 660 7189
imp 7190 92
imp 596 7186
imp 7192 92
+ 1003 0
= 7194 728
imp 7195 92
imp 7001 7196
imp 7197 92
imp 651 92
imp 2405 7199
= 182 436
imp 7201 92
all 7202
imp 7203 92
+ 597 8
= 7205 436
imp 7206 92
imp 7204 7207
imp 7208 92
= 592 728
imp 7210 92
all 7211
imp 7212 92
+ 1003 20
= 7214 728
imp 7215 92
imp 7213 7216
imp 7217 92
+ 437 0
= 7219 728
imp 7220 92
imp 7001 7221
imp 7222 92
= 140 8
imp 7224 614
imp 7225 92
imp 7223 7226
imp 7218 7227
= 571 1059
imp 7229 92
all 7230
imp 7231 92
+ 1212 125
= 7233 1059
imp 7234 92
imp 7232 7235
imp 7236 92
= 10 1059
imp 7238 92
all 7239
imp 7240 92
+ 1447 0
= 7242 1059
imp 7243 92
imp 7241 7244
imp 7245 92
imp 2418 2406
imp 7247 92
imp 7246 7248
imp 7237 7249
all 7250
= 592 1057
imp 7252 92
all 7253
imp 7254 92
+ 1113 20
= 7256 1057
imp 7257 92
imp 7255 7258
imp 7259 92
= 10 1057
imp 7261 92
all 7262
imp 7263 92
+ 1553 0
= 7265 1057
imp 7266 92
imp 7264 7267
imp 7268 92
imp 7269 2434
imp 7260 7270
all 7271
all 7272
= 592 1054
imp 7274 92
all 7275
imp 7276 92
* 1057 125
+ 7278 20
= 7279 1054
imp 7280 92
imp 7277 7281
imp 7282 92
= 10 1054
imp 7284 92
all 7285
imp 7286 92
+ 2521 0
= 7288 1054
imp 7289 92
imp 7287 7290
imp 7291 92
imp 7292 616
imp 7283 7293
all 7294
all 7295
all 7296
= 598 1160
imp 7298 92
imp 596 7299
imp 7300 92
= 607 1160
imp 7302 92
imp 606 7303
imp 7304 92
imp 7305 616
imp 7301 7306
all 7307
all 7308
all 7309
all 7310
spec 623 436 1269
spec 7311 140 7312
spec 7297 125 7313
spec 7273 8 7314
spec 7251 0 7315
spec 7228 20 7316
mp 7209 7317 1269
mp 7193 7318 1269
mp 651 1269 1269
intro 7320
intro 7321
mp 7200 7319 7322
intro 7323
dne 7324
subst 7198 8 20 7325 1269
intro 7326
mp 596 1269 1269
mp 7185 7328 1269
intro 7329
mp 7193 7327 7330
mp 602 1269 7331
intro 7332
gen 7333
mp 7187 1269 7334
intro 7335
dne 7336
intro 7337
mp 7188 1269 1269
intro 7339
intro 7340
mp 7190 1269 7341
intro 7342
dne 7343
mp 7188 7338 7344
intro 7345
mp 660 1269 1269
intro 7347
intro 7348
mp 7190 1269 7349
intro 7350
dne 7351
mp 660 7346 7352
intro 7353
imp 650 6632
imp 656 7191
imp 7356 92
imp 7355 7357
mp 7356 1269 1269
intro 7359
intro 7360
mp 7358 1269 7361
intro 7362
dne 7363
mp 656 7364 1269
mp 7191 7354 7365
intro 7366
mp 541 1269 1269
intro 7368
intro 7369
mp 543 1269 7370
intro 7371
dne 7372
mp 541 7367 7373
intro 7374
mp 538 1269 1269
intro 7376
intro 7377
mp 543 1269 7378
intro 7379
dne 7380
mp 538 7375 7381
intro 7382
mp 544 7383 1269
mp 7184 1269 7384
intro 7385
gen 7386
mp 546 7180 7387
intro 7388
dne 7389
intro 7390
intro 7391
intro 7392
gen 7393
gen 7394
gen 7395
gen 7396
mp 631 7173 7397
intro 7398
= 436 206
imp 7400 92
all 7401
spec 268 140 1269
= 263 275
imp 7404 92
all 7405
imp 7406 92
= 263 570
imp 7408 92
all 7409
imp 7410 92
= 571 8
imp 7412 92
all 7413
imp 7414 92
imp 7415 267
imp 7411 7416
spec 3721 181 3722
spec 7417 140 7418
imp 115 273
spec 188 1 1269
spec 7420 20 7421
mp 6577 7422 6579
mp 7407 7419 7423
intro 7328
intro 7425
mp 601 1269 7426
intro 7427
dne 7428
mp 596 7424 7429
mp 1052 7403 7430
imp 612 92
imp 2404 7432
imp 7433 92
= 571 9
imp 7435 92
all 7436
imp 7437 92
* 206 140
+ 7439 125
= 7440 728
imp 7441 92
imp 7438 7442
imp 7443 92
* 206 20
+ 7445 8
= 7446 728
imp 7447 92
imp 186 7448
imp 7449 92
= 126 436
imp 7451 92
all 7452
imp 7453 92
= 4744 8
imp 7455 92
all 7456
imp 7457 92
= 11 728
imp 7459 92
all 7460
imp 7461 92
= 436 0
imp 7462 7463
imp 7458 7464
spec 227 140 1269
spec 7465 20 7466
= 592 181
imp 7468 92
all 7469
imp 7470 92
* 9 125
+ 7472 20
= 7473 1059
+ 61 140
= 7475 1059
imp 7476 6534
imp 7474 7477
imp 7471 7478
= 571 275
imp 7480 92
all 7481
imp 7482 92
* 181 8
+ 7484 125
= 7485 1057
* 181 0
+ 7487 436
= 7488 1057
imp 7489 217
imp 7486 7490
imp 7483 7491
all 7492
= 4317 570
imp 7494 92
all 7495
imp 7496 92
+ 5181 140
= 7498 1054
+ 280 20
= 7500 1054
imp 7501 217
imp 7499 7502
imp 7497 7503
all 7504
all 7505
= 578 1160
= 581 1160
imp 7508 217
imp 7507 7509
imp 576 7510
all 7511
all 7512
all 7513
= 578 1148
= 581 1148
imp 7516 217
imp 7515 7517
imp 576 7518
all 7519
all 7520
all 7521
all 7522
spec 590 728 1269
spec 7523 0 7524
spec 7514 8 7525
spec 7506 125 7526
spec 7493 20 7527
spec 7479 140 7528
mp 186 7529 1269
mp 7447 7530 1269
mp 7441 7531 1269
mp 5731 7467 7532
= 4317 181
imp 7534 92
all 7535
imp 7536 92
* 9 436
+ 7538 140
= 7539 1059
+ 61 20
= 7541 1059
imp 7542 7462
imp 7540 7543
imp 7537 7544
= 5445 275
imp 7546 92
all 7547
imp 7548 92
+ 7484 436
= 7550 1057
+ 7487 125
= 7552 1057
imp 7553 217
imp 7551 7554
imp 7549 7555
all 7556
= 5460 570
imp 7558 92
all 7559
imp 7560 92
+ 5181 728
= 7562 1054
imp 7563 7502
imp 7561 7564
all 7565
all 7566
spec 7514 125 7525
spec 7567 8 7568
spec 7557 140 7569
spec 7545 20 7570
mp 7438 7571 1269
mp 7441 7572 1269
mp 7447 7573 1269
mp 7454 7533 7574
mp 2404 1269 7575
+ 7439 8
= 7440 7577
= 4770 45
imp 7579 2404
= 4648 16
imp 7581 2418
all 7582
spec 49 125 1269
spec 7583 8 7584
spec 7580 7439 7585
= 7539 0
= 1059 0
= 7473 7541
refl 140
law 7590
subst 7013 140 20 7575 7591
refl 7446
law 7593
subst 7589 20 140 7592 7594
= 0 7473
subst 7596 7446 728 1269 7594
subst 7588 7446 7577 7595 7597
subst 7587 728 7577 7598 1269
mp 7578 7586 7599
mp 612 7576 7600
intro 7601
intro 7602
mp 7447 1269 1269
intro 7604
intro 7605
mp 7449 1269 7606
intro 7607
dne 7608
mp 7447 7603 7609
intro 7610
mp 186 1269 1269
intro 7612
intro 7613
mp 7449 1269 7614
intro 7615
dne 7616
mp 186 7611 7617
intro 7618
+ 2822 20
= 7620 1059
imp 7621 92
imp 4284 7622
imp 7623 92
subst 7624 436 206 1269 1269
mp 7450 7619 7625
intro 7626
mp 7441 1269 1269
intro 7628
intro 7629
mp 7443 1269 7630
intro 7631
dne 7632
mp 7441 7627 7633
intro 7634
mp 7438 1269 1269
intro 7636
intro 7637
mp 7443 1269 7638
intro 7639
dne 7640
mp 7438 7635 7641
intro 7642
= 4317 8
imp 7644 92
all 7645
imp 7646 92
+ 1396 140
= 7648 1059
imp 7649 92
imp 7647 7650
imp 7651 92
subst 7652 436 206 1269 1269
mp 7444 7643 7653
mp 7434 1269 7654
intro 7655
gen 7656
mp 7402 7431 7657
intro 7658
dne 7659
intro 7660
intro 7661
gen 7662
gen 7663
gen 7664
gen 7665
gen 7666
gen 7667
mp 624 7399 7668
intro 7669
* 572 20
+ 7671 140
s 7672
+ 7673 0
= 7674 7672
imp 7675 92
all 7676
imp 7677 92
spec 194 578 1269
* 572 8
+ 7680 125
+ 7681 0
= 7682 7672
imp 7683 92
all 7684
imp 7685 92
= 7674 7681
imp 7687 92
all 7688
imp 7689 92
* 5444 125
+ 7691 436
s 7692
+ 7693 0
+ 5450 140
= 7694 7695
imp 7696 92
all 7697
imp 7698 92
+ 7695 0
= 7700 8
imp 7701 92
all 7702
imp 7703 92
= 7694 8
imp 7705 92
all 7706
imp 7707 92
imp 7704 7708
imp 7699 7709
* 5459 140
+ 7711 728
s 7712
+ 7713 0
= 7714 20
imp 7715 92
all 7716
imp 7717 92
= 7714 8
imp 7719 92
all 7720
imp 7721 92
imp 121 7722
imp 7718 7723
all 7724
s 578
spec 138 7726 1269
spec 7725 581 7727
spec 7710 578 7728
+ 7671 572
+ 7730 0
= 7731 7681
imp 7732 92
all 7733
imp 7734 92
= 7674 7730
imp 7736 92
all 7737
imp 7738 92
+ 7691 5444
= 7694 7740
imp 7741 92
all 7742
imp 7743 92
+ 7740 0
= 7745 8
imp 7746 92
all 7747
imp 7748 92
imp 7749 7708
imp 7744 7750
+ 577 570
spec 7725 7752 7727
spec 7751 581 7753
+ 7671 570
+ 7755 0
= 7756 7730
imp 7757 92
all 7758
imp 7759 92
= 7674 7755
imp 7761 92
all 7762
imp 7763 92
+ 7691 572
= 7694 7765
imp 7766 92
all 7767
imp 7768 92
+ 7765 0
= 7770 8
imp 7771 92
all 7772
imp 7773 92
imp 7774 7708
imp 7769 7775
+ 577 275
spec 7725 7777 7727
spec 7776 7752 7778
= 7726 7777
= 7673 0
imp 7781 7708
spec 123 7726 1269
spec 7782 7777 7783
= 0 7755
addS 577 125
law 7786
refl 7777
law 7788
subst 7785 7777 7726 7787 7789
mp 7780 7784 7790
mp 7764 7779 7791
+ 7671 0
= 7793 7671
imp 7794 92
all 7795
imp 7796 92
+ 7691 0
= 7798 7691
imp 7799 92
all 7800
imp 7801 92
+ 7691 8
= 7770 7803
imp 7804 92
all 7805
imp 7806 92
imp 7647 7807
imp 7802 7808
+ 7711 0
= 7810 7711
imp 7811 92
all 7812
imp 7813 92
+ 7711 20
+ 7815 0
+ 7711 8
= 7816 7817
imp 7818 92
all 7819
imp 7820 92
imp 121 7821
imp 7814 7822
all 7823
s 1057
* 7825 436
+ 7826 0
= 7827 125
imp 7828 92
all 7829
imp 7830 92
+ 7826 20
+ 7832 0
= 7833 148
imp 7834 92
all 7835
imp 7836 92
imp 121 7837
imp 7831 7838
all 7839
all 7840
spec 157 577 1269
spec 7841 577 7842
spec 7824 275 7843
spec 7809 570 7844
spec 110 577 1269
mp 7797 7845 7846
mp 576 7847 1269
mp 7760 7792 7848
mp 7739 7754 7849
+ 7680 0
= 7851 7681
imp 7852 92
all 7853
imp 7854 92
= 7731 7680
imp 7856 92
all 7857
imp 7858 92
= 7745 5450
imp 7860 92
all 7861
imp 7862 92
= 5451 8
imp 7864 92
all 7865
imp 7866 92
imp 7867 7749
imp 7863 7868
+ 7711 5459
+ 7870 0
= 7871 20
imp 7872 92
all 7873
imp 7874 92
= 7871 8
imp 7876 92
all 7877
imp 7878 92
imp 121 7879
imp 7875 7880
all 7881
spec 138 7752 1269
spec 7882 580 7883
spec 7869 581 7884
* 572 181
+ 7886 0
= 7887 7680
imp 7888 92
all 7889
imp 7890 92
= 7731 7886
imp 7892 92
all 7893
imp 7894 92
* 5444 275
= 7745 7896
imp 7897 92
all 7898
imp 7899 92
+ 7896 0
= 7901 8
imp 7902 92
all 7903
imp 7904 92
imp 7905 7749
imp 7900 7906
* 570 9
spec 7882 7908 7883
spec 7907 580 7909
= 7752 7908
= 7730 0
imp 7912 7749
spec 123 7752 1269
spec 7913 7908 7914
= 0 7886
mulS 570 8
law 7917
refl 7908
law 7919
subst 7916 7908 7752 7918 7920
mp 7911 7915 7921
mp 7895 7910 7922
= 4317 572
imp 7924 92
all 7925
imp 7926 92
= 5445 5444
imp 7928 92
all 7929
imp 7930 92
* 5444 8
= 7901 7932
imp 7933 92
all 7934
imp 7935 92
imp 4284 7936
imp 7931 7937
= 5460 5459
imp 7939 92
all 7940
imp 7941 92
* 5459 8
= 5466 7943
imp 7944 92
all 7945
imp 7946 92
imp 121 7947
imp 7942 7948
all 7949
+ 7825 0
= 7951 125
imp 7952 92
all 7953
imp 7954 92
* 7825 20
+ 7956 0
= 7957 161
imp 7958 92
all 7959
imp 7960 92
imp 121 7961
imp 7955 7962
all 7963
all 7964
spec 170 570 1269
spec 7965 570 7966
spec 7950 9 7967
spec 7938 0 7968
spec 110 570 1269
mp 7927 7969 7970
mp 199 7971 1269
mp 7891 7923 7972
mp 7859 7885 7973
= 581 581
spec 7853 20 1269
refl 581
law 7977
mp 7975 7976 7978
intro 7979
mp 7855 7974 7980
mp 7735 7850 7981
mp 7690 7729 7982
= 581 578
= 7681 0
imp 7985 7704
spec 123 581 1269
spec 7986 578 7987
= 0 7672
refl 578
law 7990
subst 7989 578 436 1269 7991
subst 7985 436 578 7992 1269
mp 7984 7988 7993
mp 7686 7983 7994
mp 7678 7679 7995
intro 7996
mp 199 7997 5494
intro 7998
dne 7999
intro 8000
intro 8001
intro 8002
gen 8003
gen 8004
gen 8005
gen 8006
gen 8007
gen 8008
mp 591 7670 8009
intro 8010
imp 5527 92
spec 223 0 1269
spec 222 8 8013
imp 3685 4203
spec 219 8 1269
spec 8015 0 8016
mp 213 8017 1269
mp 217 8014 8018
spec 5697 0 5698
subst 5527 0 8 1269 5539
mp 117 8020 8021
mp 121 1269 8022
intro 8023
mp 8012 8019 8024
intro 8025
gen 8026
gen 8027
mp 569 8011 8028
intro 8029
= 298 140
imp 8031 92
imp 297 8032
imp 8033 92
imp 8034 92
all 8035
imp 8036 92
imp 8037 92
all 8038
imp 8039 92
imp 267 8040
spec 310 8 1269
spec 8041 0 8042
mp 267 8043 5630
imp 6913 92
imp 650 204
imp 611 92
all 8047
imp 8048 92
imp 656 8049
imp 8050 92
imp 8046 8051
imp 8052 92
imp 8053 92
all 8054
imp 8055 92
spec 8054 8 1269
imp 544 7111
imp 611 7012
all 8059
imp 7121 7039
all 8061
all 8062
spec 555 125 1269
spec 8063 20 8064
spec 8060 8 8065
spec 8058 0 8066
mp 302 8067 1269
mp 551 8057 8068
intro 8069
mp 8056 1269 8070
intro 8071
gen 8072
mp 304 1269 8073
intro 8074
dne 8075
mp 8045 1269 8076
intro 8077
gen 8078
mp 307 8044 8079
intro 8080
dne 8081
mp 564 1269 8082
intro 8083
imp 204 3449
+ 3174 0
= 8086 20
imp 8087 92
imp 347 8088
imp 8089 92
imp 8090 92
all 8091
imp 8092 92
imp 267 8093
imp 8094 92
imp 8085 8095
imp 8096 92
spec 562 1 1269
intro 3455
mp 8085 1269 8099
spec 4381 0 4382
mp 267 8101 1269
mp 3418 8102 5548
intro 8103
dne 8104
intro 8105
mp 8094 8100 8106
intro 8107
mp 8097 8098 8108
intro 8109
mp 564 1269 8110
intro 8111
mp 205 8084 8112
intro 8113
dne 8114
gen 8115
gen 8116
mp 566 8030 8117
intro 8118
spec 4381 20 4382
spec 3718 20 3723
spec 7420 0 7421
mp 115 8122 5625
mp 273 8121 8123
mp 301 1269 6588
intro 8125
dne 8126
mp 297 8124 8127
mp 318 8120 8128
subst 313 20 1 1269 2703
mp 6572 8129 8130
intro 8131
dne 8132
intro 8133
mp 534 1269 8134
spec 545 0 1269
mp 302 8136 1269
intro 8137
intro 8138
mp 548 8135 8139
intro 8140
intro 8141
gen 8142
gen 8143
gen 8144
gen 8145
mp 556 8119 8146
intro 8147
+ 125 72
+ 1 73
= 8149 8150
imp 8151 92
all 8152
imp 8153 92
imp 8154 92
all 8155
imp 8156 92
spec 434 0 1269
spec 433 8 8158
+ 140 72
= 8160 8150
imp 8161 92
all 8162
imp 8163 92
imp 8164 92
all 8165
imp 8166 92
+ 140 73
= 8149 8168
imp 8169 92
all 8170
imp 8171 92
imp 8172 92
all 8173
imp 8174 92
+ 140 161
+ 436 319
= 8176 8177
imp 8178 92
all 8179
imp 8180 92
imp 8181 92
all 8182
imp 8183 92
+ 436 161
+ 20 319
= 8185 8186
imp 8187 92
all 8188
imp 8189 92
imp 8190 92
all 8191
imp 8192 92
= 8176 8186
imp 8194 92
all 8195
imp 8196 92
imp 8197 92
all 8198
imp 8199 92
imp 8193 8200
imp 8184 8201
+ 436 470
= 8203 482
imp 8204 92
all 8205
imp 8206 92
imp 8207 92
all 8208
imp 8209 92
= 8203 473
imp 8211 92
all 8212
imp 8213 92
imp 8214 92
all 8215
imp 8216 92
imp 480 8217
imp 8210 8218
all 8219
spec 468 0 1269
spec 467 8 8221
spec 8220 20 8222
spec 8202 1 8223
+ 125 73
= 8160 8225
imp 8226 92
all 8227
imp 8228 92
imp 8229 92
all 8230
imp 8231 92
= 420 8177
imp 8233 92
all 8234
imp 8235 92
imp 8236 92
all 8237
imp 8238 92
imp 8193 8239
spec 492 0 1269
spec 491 20 8241
spec 8240 8 8242
+ 436 1447
+ 20 974
= 8244 8245
imp 8246 92
all 8247
imp 8248 92
imp 8249 92
all 8250
imp 8251 92
imp 8252 8193
imp 5767 8253
= 319 728
imp 8255 92
all 8256
imp 8257 92
+ 125 1553
+ 20 1360
= 8259 8260
imp 8261 92
all 8262
imp 8263 92
imp 8264 92
all 8265
imp 8266 92
imp 8267 480
imp 8258 8268
all 8269
spec 502 0 1269
spec 501 125 8271
spec 8270 20 8272
spec 8254 8 8273
mp 516 1269 1269
intro 8275
intro 8276
mp 518 1269 8277
intro 8278
dne 8279
mp 375 1269 1269
intro 8281
intro 8282
mp 515 8280 8283
intro 8284
dne 8285
mp 375 8274 8286
mp 447 8287 1269
mp 8232 8243 8288
mp 8175 8224 8289
spec 505 0 1269
spec 504 20 8291
mp 371 1269 1269
intro 8293
intro 8294
mp 518 1269 8295
intro 8296
dne 8297
mp 371 8292 8298
mp 8167 8290 8299
mp 8157 8159 8300
mp 252 1269 8301
mp 375 1269 8286
imp 732 371
imp 510 8304
all 8305
imp 8306 92
imp 5767 8307
imp 8308 92
imp 8309 92
imp 915 8310
mp 8309 1269 1269
intro 8312
intro 8313
mp 8311 1269 8314
intro 8315
dne 8316
mp 8306 1269 1269
intro 8318
intro 8319
mp 8308 8317 8320
intro 8321
dne 8322
spec 8305 0 8323
+ 436 72
= 8325 8150
imp 8326 92
all 8327
imp 8328 92
imp 8329 92
all 8330
imp 8331 92
spec 433 125 8158
= 8325 8168
imp 8334 92
all 8335
imp 8336 92
imp 8337 92
all 8338
imp 8339 92
+ 728 161
= 8341 8177
imp 8342 92
all 8343
imp 8344 92
imp 8345 92
all 8346
imp 8347 92
= 8341 8186
imp 8349 92
all 8350
imp 8351 92
imp 8352 92
all 8353
imp 8354 92
imp 8193 8355
imp 8348 8356
+ 1059 470
= 8358 482
imp 8359 92
all 8360
imp 8361 92
imp 8362 92
all 8363
imp 8364 92
= 8358 473
imp 8366 92
all 8367
imp 8368 92
imp 8369 92
all 8370
imp 8371 92
imp 480 8372
imp 8365 8373
all 8374
spec 467 125 8221
spec 8375 20 8376
spec 8357 1 8377
+ 436 73
= 8160 8379
imp 8380 92
all 8381
imp 8382 92
imp 8383 92
all 8384
imp 8385 92
spec 8240 125 8242
= 6796 8260
imp 8388 92
all 8389
imp 8390 92
imp 8391 92
all 8392
imp 8393 92
imp 8394 8193
imp 5008 8395
+ 125 2521
+ 20 1531
= 8397 8398
imp 8399 92
all 8400
imp 8401 92
imp 8402 92
all 8403
imp 8404 92
imp 8405 480
imp 4941 8406
all 8407
spec 501 140 8271
spec 8408 20 8409
spec 8396 125 8410
mp 510 8411 1269
+ 140 974
= 8244 8413
imp 8414 92
all 8415
imp 8416 92
imp 8417 92
all 8418
imp 8419 92
+ 728 1553
= 8421 8260
imp 8422 92
all 8423
imp 8424 92
imp 8425 92
all 8426
imp 8427 92
+ 20 1553
+ 728 1360
= 8429 8430
imp 8431 92
all 8432
imp 8433 92
imp 8434 92
all 8435
imp 8436 92
imp 8428 8437
+ 20 2521
= 8439 6817
imp 8440 92
all 8441
imp 8442 92
imp 8443 92
all 8444
imp 8445 92
imp 8405 8446
all 8447
spec 492 140 1269
spec 8448 125 8449
spec 8438 20 8450
mp 8420 8451 1269
mp 6793 8412 8452
mp 8386 8387 8453
mp 8340 8378 8454
mp 371 8292 1269
mp 8167 8455 8456
mp 8332 8333 8457
mp 375 8324 8458
mp 510 8459 1269
intro 8460
intro 8461
gen 8462
mp 521 8303 8463
intro 8464
mp 524 8302 8465
intro 8466
intro 8467
intro 8468
gen 8469
gen 8470
gen 8471
gen 8472
mp 533 8148 8473
intro 8474
+ 1 472
= 471 8476
imp 8477 92
all 8478
imp 8479 92
imp 8480 92
all 8481
imp 8482 92
+ 20 6946
= 8484 421
imp 8485 92
all 8486
imp 8487 92
spec 8481 1 1269
+ 8 5640
= 8490 8150
spec 8486 0 1269
= 8484 0
+ 1 161
= 0 8494
= 8494 0
+ 1 1767
spec 6 1767 1269
= 8494 5
refl 8150
law 8500
subst 8499 73 1767 2948 8501
subst 8496 8497 1767 8498 8502
subst 8495 8150 1767 8503 8501
subst 5633 1767 8150 8504 2948
subst 613 73 8150 8505 5649
add0 8
law 8507
= 8484 28
refl 8490
law 8510
subst 8509 5640 1 5642 8511
subst 8493 4824 8 8508 8512
subst 8493 8 8150 8506 8513
mp 8491 8492 8514
intro 8515
mp 8488 8489 8516
intro 8517
mp 8483 1269 8518
intro 8519
gen 8520
mp 431 1269 8521
intro 8522
dne 8523
intro 8524
gen 8525
gen 8526
mp 506 8475 8527
intro 8528
+ 125 974
= 6785 8530
imp 8531 92
all 8532
imp 8533 92
imp 8534 92
all 8535
imp 8536 92
+ 140 1360
= 6796 8538
imp 8539 92
all 8540
imp 8541 92
imp 8542 92
all 8543
imp 8544 92
+ 728 2521
+ 436 1531
= 8546 8547
imp 8548 92
all 8549
imp 8550 92
imp 8551 92
all 8552
imp 8553 92
* 1059 539
+ 436 8555
= 8556 8538
imp 8557 92
all 8558
imp 8559 92
spec 8552 72 1269
* 728 72
+ 140 8562
+ 125 3008
= 8563 8564
spec 8558 73 1269
= 8556 0
* 1897 8
+ 140 8568
* 4503 20
+ 436 8570
= 8571 0
+ 436 1897
= 8573 0
= 6785 0
+ 125 3007
* 4503 8
+ 140 8577
= 8578 0
+ 1879 125
* 1059 161
+ 140 8581
= 0 8582
= 8582 0
+ 125 1879
spec 5394 1879 5395
= 8582 141
= 8581 0
* 728 1767
* 1059 936
= 8590 0
* 0 1897
* 8 4503
= 8593 62
spec 4670 20 4671
refl 8592
law 8596
subst 8594 1897 1845 8595 8597
* 1381 20
* 4629 0
* 8 1360
= 8600 8601
spec 88 728 1760
spec 8602 20 8603
* 974 20
* 1553 125
= 8606 2822
refl 8605
law 8608
subst 8607 974 1381 4672 8609
= 0 8606
* 2521 0
* 1057 62
= 8612 8613
all 8614
spec 89 728 1269
spec 8615 0 8616
spec 1919 20 8617
subst 8611 8605 8589 8618 8609
subst 8591 8605 8599 8610 8619
subst 8591 8599 8592 8604 8620
subst 8591 8592 1879 8598 8621
= 8581 1360
refl 3008
law 8624
subst 8623 73 1767 2948 8625
subst 8588 8589 1879 8622 8626
refl 8564
law 8628
subst 8587 3008 1879 8627 8629
subst 8584 8585 8580 8586 8630
subst 8583 8564 8580 8631 8629
= 8578 141
= 8577 0
* 125 1059
* 8635 8
= 8636 0
* 20 1381
* 125 4629
= 8639 0
* 1767 728
spec 3063 728 3064
* 73 728
* 161 1059
= 8644 3143
refl 8643
law 8646
subst 8645 73 1767 2948 8647
= 0 8644
spec 1777 728 3073
subst 8649 8643 8638 8650 8647
subst 8640 8643 8641 8648 8651
subst 8640 8641 1879 8642 8652
* 125 1553
= 8654 319
refl 2996
law 8656
subst 8655 974 1381 4672 8657
* 8635 0
* 125 1360
= 8659 8660
spec 2010 728 2011
spec 8661 0 8662
subst 8637 2996 8638 8658 8663
subst 8637 8638 1879 8653 8664
= 8577 67
refl 3007
law 8667
subst 8666 1897 1845 8595 8668
subst 8634 2995 1879 8665 8669
refl 8576
law 8671
subst 8633 3007 1879 8670 8672
subst 8579 8585 8580 8586 8673
subst 8579 8580 8564 8632 8674
+ 140 67
= 6785 8676
= 0 4503
refl 1897
law 8679
subst 8678 1897 436 1269 8680
refl 440
law 8682
subst 8677 436 1897 8681 8683
subst 8575 8576 8564 8675 8684
subst 8574 440 8564 8685 1269
+ 436 1767
= 8571 8687
refl 8569
law 8689
subst 8688 1897 436 1269 8690
subst 8572 438 8564 8686 8691
+ 1846 140
= 0 8571
+ 140 1846
spec 4649 1846 4650
= 8571 4647
= 8570 0
* 1845 8
* 8635 20
= 8700 0
* 20 1654
* 125 4635
= 8703 0
* 929 728
= 4859 6365
spec 1778 20 1779
spec 8706 728 8707
* 72 728
* 539 1059
= 8710 3143
refl 8709
law 8712
subst 8711 72 929 4098 8713
= 0 8710
= 705 6317
spec 2010 8 2011
spec 8716 728 8717
subst 8715 8709 8702 8718 8713
subst 8704 8709 8705 8714 8719
subst 8704 8705 1846 8708 8720
* 20 1447
* 1059 20
* 125 8723
= 8724 319
spec 4670 8 4671
refl 8722
law 8727
subst 8725 1447 1654 8726 8728
spec 8661 8 8662
subst 8701 8722 8702 8729 8730
subst 8701 8702 1846 8721 8731
= 8570 1767
refl 8568
law 8734
subst 8733 1897 1845 8595 8735
subst 8698 8699 1846 8732 8736
subst 8697 8568 1846 8737 8690
subst 8572 8695 8693 8696 8738
subst 8694 8569 8693 8739 8690
= 8556 4647
= 8555 0
* 1059 752
= 8743 0
* 20 4503
= 8745 73
refl 1898
law 8747
subst 8746 1897 1845 8595 8748
* 1654 20
* 4635 0
* 20 1360
= 8751 8752
spec 1778 728 1779
spec 8753 20 8754
* 8723 125
= 8756 2822
refl 1911
law 8758
subst 8757 1447 1654 8726 8759
= 0 8756
* 8723 0
* 1059 73
= 8762 8763
spec 8615 8 8616
spec 8764 20 8765
subst 8761 1911 1892 8766 8759
subst 8744 1911 8750 8760 8767
subst 8744 8750 1898 8755 8768
subst 8744 1898 1846 8749 8769
= 8555 1360
refl 8562
law 8772
subst 8771 72 929 4098 8773
subst 8742 1892 1846 8770 8774
refl 8563
law 8776
subst 8741 8562 1846 8775 8777
subst 8567 8695 8693 8696 8778
subst 8567 8693 8569 8740 8779
subst 8567 8569 8564 8692 8780
mp 8565 8566 8781
intro 8782
mp 8560 8561 8783
intro 8784
mp 8554 1269 8785
intro 8786
gen 8787
mp 443 1269 8788
intro 8789
dne 8790
mp 8545 1269 8791
intro 8792
gen 8793
mp 446 1269 8794
intro 8795
dne 8796
mp 8537 1269 8797
intro 8798
gen 8799
mp 496 1269 8800
intro 8801
dne 8802
intro 8803
intro 8804
gen 8805
gen 8806
gen 8807
gen 8808
mp 503 8529 8809
intro 8810
spec 6791 0 1269
= 473 471
spec 6779 8 1269
+ 140 1056
= 0 8815
refl 471
law 8817
subst 8816 471 473 1269 8818
mp 8813 8814 8819
intro 8820
mp 6781 8812 8821
intro 8822
mp 6793 1269 8823
intro 8824
gen 8825
mp 476 1269 8826
intro 8827
dne 8828
mp 6784 1269 8829
intro 8830
gen 8831
mp 479 1269 8832
intro 8833
dne 8834
intro 8835
gen 8836
gen 8837
gen 8838
mp 493 8811 8839
intro 8840
= 8244 8530
imp 8842 92
all 8843
imp 8844 92
imp 8845 92
all 8846
imp 8847 92
= 8421 8538
imp 8849 92
all 8850
imp 8851 92
imp 8852 92
all 8853
imp 8854 92
+ 1059 2521
= 8856 8547
imp 8857 92
all 8858
imp 8859 92
imp 8860 92
all 8861
imp 8862 92
* 1054 8
+ 1057 8864
* 1054 0
+ 728 8866
= 8865 8867
imp 8868 92
all 8869
imp 8870 92
imp 8871 92
all 8872
imp 8873 92
* 1057 146
+ 1059 8875
= 8876 8547
imp 8877 92
all 8878
imp 8879 92
spec 8872 148 1269
* 1059 148
+ 728 8882
* 1059 28
+ 140 8884
= 8883 8885
spec 8878 28 1269
= 8876 0
+ 728 4503
+ 8889 1553
+ 1059 1306
+ 8891 2493
= 8892 0
+ 436 8723
+ 8894 1553
+ 728 7278
+ 8896 2493
= 8897 0
+ 6796 8723
+ 728 2493
+ 8900 7278
= 8901 0
+ 8538 8723
+ 436 2521
+ 8904 7278
= 8905 0
+ 4635 140
+ 3143 8907
* 1057 148
+ 436 8909
= 0 8910
= 8910 0
+ 3143 4635
+ 140 8913
* 8 1057
* 125 1057
+ 8915 8916
+ 436 8917
= 8918 0
+ 140 4635
+ 3143 8920
+ 436 8916
+ 8915 8922
+ 8915 0
= 8923 8924
spec 4649 4635 4650
refl 8921
law 8927
subst 8925 8920 8907 8926 8928
+ 436 8924
+ 8915 4647
= 8930 8931
spec 4747 3143 4748
spec 8932 4635 8933
subst 8919 8921 8908 8929 8934
= 8910 4647
= 8909 0
* 1059 45
+ 8 125
* 1057 8939
= 8940 0
+ 1360 8723
+ 2521 7278
= 8943 0
+ 3143 8723
+ 8915 7278
= 8946 8924
* 0 1057
= 1531 8948
spec 69 1059 1269
spec 8949 20 8950
refl 8945
law 8952
subst 8947 8723 4635 8951 8953
+ 0 7278
= 8943 8955
spec 8949 0 8950
refl 8942
law 8958
subst 8956 1360 3143 8957 8959
subst 8944 8945 8913 8954 8960
* 1057 11
+ 2521 1531
= 8962 8963
* 1054 11
+ 8864 8866
= 8965 8966
all 8967
spec 77 1059 1269
spec 8968 0 8969
spec 8964 20 8970
subst 8941 8942 8913 8961 8971
= 8909 1531
= 126 4845
spec 18 20 1269
spec 8974 0 8975
refl 8884
law 8977
subst 8973 28 45 8976 8978
subst 8937 8938 8913 8972 8979
refl 8885
law 8981
subst 8936 8884 8913 8980 8982
subst 8912 8914 8908 8935 8983
subst 8911 8885 8908 8984 8982
+ 3143 140
+ 8986 4635
+ 8915 436
+ 8988 8916
= 8989 0
+ 8988 0
= 8991 8931
+ 4968 8
+ 8993 0
+ 4968 11
= 8994 8995
all 8996
spec 26 3143 1269
spec 8997 140 8998
spec 8992 4635 8999
subst 8990 8921 8908 8929 9000
+ 8986 8723
+ 8988 7278
= 9003 8991
refl 9002
law 9005
subst 9004 8723 4635 8951 9006
= 8905 8955
= 8904 0
+ 140 3143
spec 4649 3143 4650
= 8904 4647
refl 8538
law 9013
subst 9012 1360 3143 8957 9014
subst 9009 9010 8986 9011 9015
refl 8903
law 9017
subst 9008 8538 8986 9016 9018
subst 8906 9002 8987 9007 9019
subst 8906 8987 8908 9001 9020
subst 8906 8908 8885 8985 9021
= 8901 8955
refl 8899
law 9024
subst 9023 6796 8538 1269 9025
subst 8902 8903 8885 9022 9026
+ 4635 436
+ 4629 9028
= 0 8901
+ 4711 4635
+ 4719 728
+ 9032 8916
= 9033 0
+ 436 4635
+ 4629 9035
+ 728 8916
+ 4719 9037
= 9038 4721
+ 0 728
= 4744 9040
spec 18 436 1269
spec 9041 4635 9042
refl 9036
law 9044
subst 9039 9035 9028 9043 9045
+ 9032 0
+ 4719 4744
= 9047 9048
* 125 1054
+ 9050 8
+ 9051 0
+ 9050 11
= 9052 9053
all 9054
spec 26 4629 1269
spec 9055 436 9056
spec 9049 4635 9057
subst 9034 9036 9029 9046 9058
+ 4711 8723
+ 9032 7278
= 9061 9047
refl 9060
law 9063
subst 9062 8723 4635 8951 9064
= 8900 0
+ 436 4629
spec 9041 4629 9042
= 8900 4744
spec 8949 8 8950
refl 6796
law 9071
subst 9069 1553 4629 9070 9072
subst 9066 9067 4711 9068 9073
subst 9023 6796 4711 9074 9025
subst 8902 9060 9031 9065 9075
subst 8902 9031 9029 9059 9076
subst 9030 8899 9029 9077 9025
+ 9028 4629
+ 8916 728
+ 9080 4719
= 9081 0
+ 4635 4711
+ 8916 4721
+ 8916 0
+ 4719 9085
= 9084 9086
* 140 1054
+ 9088 11
+ 9088 0
+ 8 9090
= 9089 9091
all 9092
spec 37 4635 1269
spec 9093 4629 9094
spec 9087 436 9095
+ 4635 9067
+ 728 4719
+ 8916 9098
= 9099 9085
refl 9097
law 9101
subst 9100 9067 4711 9068 9102
+ 9080 0
+ 8916 4744
= 9104 9105
+ 9088 8
+ 9107 0
= 9108 9089
all 9109
spec 26 4635 1269
spec 9110 436 9111
spec 9106 4629 9112
subst 9082 9097 9083 9103 9113
subst 9082 9083 9029 9096 9114
+ 9028 1553
+ 9080 2493
= 9117 9104
refl 9116
law 9119
subst 9118 1553 4629 9070 9120
+ 0 2493
= 8897 9122
= 8896 0
= 8896 4744
refl 8894
law 9126
subst 9125 8723 4635 8951 9127
subst 9124 9035 9028 9043 9128
refl 8895
law 9130
subst 9123 8894 9028 9129 9131
subst 8898 9116 9079 9121 9132
subst 8898 9079 9029 9115 9133
subst 8898 9029 8899 9078 9134
subst 8898 8899 8885 9027 9135
= 8892 9122
refl 8890
law 9138
subst 9137 8889 8894 1269 9139
subst 8893 8895 8885 9136 9140
+ 8635 728
+ 4629 9142
= 0 8892
+ 9142 4629
* 140 1057
+ 9146 1059
+ 9147 4719
= 9148 0
+ 4629 728
+ 8635 9150
+ 9146 4721
+ 9146 0
+ 4719 9153
= 9152 9154
* 436 1054
+ 9156 11
+ 9156 0
+ 8 9158
= 9157 9159
all 9160
spec 37 8635 1269
spec 9161 4629 9162
spec 9155 728 9163
+ 728 4629
+ 8635 9165
+ 1059 4719
+ 9146 9167
= 9168 9153
spec 4697 4629 4698
refl 9166
law 9171
subst 9169 9165 9150 9170 9172
+ 9147 0
+ 9146 4695
= 9174 9175
+ 9156 8
+ 9177 0
= 9178 9157
all 9179
spec 26 8635 1269
spec 9180 728 9181
spec 9176 4629 9182
subst 9149 9166 9151 9173 9183
subst 9149 9151 9143 9164 9184
+ 9142 1553
+ 9147 2493
= 9187 9174
refl 9186
law 9189
subst 9188 1553 4629 9070 9190
= 8891 0
+ 728 8635
spec 4697 8635 4698
= 8891 4695
spec 8949 125 8950
refl 8889
law 9197
subst 9195 4503 8635 9196 9198
subst 9192 9193 9142 9194 9199
subst 9137 8889 9142 9200 9139
subst 8893 9186 9145 9191 9201
subst 8893 9145 9143 9185 9202
subst 9144 8890 9143 9203 9139
+ 4629 8635
+ 728 9205
+ 4719 9146
+ 1059 9207
= 9208 0
+ 4629 9193
+ 1059 9146
+ 4719 9211
= 9212 4721
refl 9210
law 9214
subst 9213 9193 9142 9194 9215
+ 1059 4721
+ 4719 4695
= 9217 9218
+ 1057 11
+ 1057 0
+ 8 9221
= 9220 9222
all 9223
spec 37 728 1269
spec 9224 4629 9225
spec 9219 8635 9226
subst 9209 9210 9143 9216 9227
= 8876 4695
= 8875 0
* 1059 8939
+ 20 140
* 1057 9232
= 9233 0
+ 1553 4503
+ 2493 1306
= 9236 0
+ 4629 4503
+ 4719 1306
= 9239 4721
refl 9238
law 9241
subst 9240 4503 8635 9196 9242
+ 0 1306
= 9236 9244
refl 9235
law 9246
subst 9245 1553 4629 9070 9247
subst 9237 9238 9205 9243 9248
* 1057 28
+ 2493 1531
= 9250 9251
spec 8968 8 8969
spec 9252 125 9253
subst 9234 9235 9205 9249 9254
= 8875 1531
spec 5394 8 5395
refl 8882
law 9258
subst 9256 148 8939 9257 9259
subst 9230 9231 9205 9255 9260
refl 8883
law 9262
subst 9229 8882 9205 9261 9263
subst 8888 9206 9143 9228 9264
subst 8888 9143 8890 9204 9265
subst 8888 8890 8885 9141 9266
mp 8886 8887 9267
intro 9268
mp 8880 8881 9269
intro 9270
mp 8874 1269 9271
intro 9272
gen 9273
mp 8541 1269 9274
intro 9275
dne 9276
mp 8863 1269 9277
intro 9278
gen 9279
mp 8544 1269 9280
intro 9281
dne 9282
mp 8855 1269 9283
intro 9284
gen 9285
mp 443 1269 9286
intro 9287
dne 9288
mp 8848 1269 9289
intro 9290
gen 9291
mp 446 1269 9292
intro 9293
dne 9294
intro 9295
intro 9296
gen 9297
gen 9298
gen 9299
gen 9300
mp 469 8841 9301
intro 9302
+ 125 159
= 472 9304
imp 9305 92
all 9306
imp 9307 92
= 472 159
imp 9309 92
all 9310
imp 9311 92
+ 140 8
= 439 9313
imp 9314 92
all 9315
imp 9316 92
imp 9317 5004
imp 4122 9318
= 974 21
imp 9320 92
all 9321
imp 9322 92
= 974 20
imp 9324 92
all 9325
imp 9326 92
imp 9323 9327
imp 4132 9328
all 9329
spec 418 125 1269
spec 9330 20 9331
spec 9319 161 9332
= 161 161
spec 9310 8 1269
refl 161
law 9336
mp 9334 9335 9337
intro 9338
mp 9312 9333 9339
= 319 420
spec 9306 0 1269
= 0 9304
refl 420
law 9344
subst 9343 420 421 1269 9345
+ 1 470
= 0 9347
= 9347 0
+ 1 2822
spec 6 2822 1269
= 9347 5
refl 421
law 9353
subst 9352 319 2822 2833 9354
subst 9349 9350 2822 9351 9355
subst 9348 421 2822 9356 9354
subst 2695 2822 421 9357 2833
subst 2695 421 420 9346 9358
mp 9341 9342 9359
intro 9360
mp 9308 9340 9361
mp 497 1269 9362
intro 9363
gen 9364
mp 424 1269 9365
intro 9366
dne 9367
mp 401 1269 9368
intro 9369
gen 9370
mp 427 1269 9371
intro 9372
dne 9373
intro 9374
gen 9375
gen 9376
mp 435 9303 9377
intro 9378
= 319 4839
imp 9380 92
all 9381
imp 9382 92
= 472 21
imp 9384 92
all 9385
imp 9386 92
imp 9387 888
imp 6397 9388
= 439 21
imp 9390 92
all 9391
imp 9392 92
imp 9393 4122
imp 6085 9394
all 9395
spec 413 20 1269
spec 9396 0 9397
spec 9389 8 9398
mp 409 9399 1269
spec 7073 0 7074
subst 888 11 16 9401 1269
mp 9383 9400 9402
intro 9403
intro 9404
gen 9405
gen 9406
gen 9407
mp 419 9379 9408
intro 9409
= 472 953
imp 9411 92
all 9412
+ 972 0
= 9414 140
imp 9415 92
all 9416
imp 9417 92
spec 105 140 1269
subst 4132 1 20 8130 9419
intro 9420
spec 247 20 1269
+ 4623 0
+ 1 140
= 9423 9424
imp 9425 92
all 9426
imp 9427 92
+ 9313 0
= 9429 3199
imp 9430 92
all 9431
imp 9432 92
= 141 1
imp 9434 92
all 9435
imp 9436 92
imp 9433 9437
+ 436 8
+ 9439 0
= 9440 21
imp 9441 92
all 9442
imp 9443 92
imp 9444 5603
all 9445
spec 179 20 1269
spec 9446 1 9447
spec 9438 125 9448
= 9414 9424
imp 9450 92
all 9451
imp 9452 92
= 9423 972
imp 9454 92
all 9455
imp 9456 92
+ 140 436
+ 9458 0
= 9459 4607
imp 9460 92
all 9461
imp 9462 92
+ 4607 0
= 9464 8
imp 9465 92
all 9466
imp 9467 92
= 9459 8
imp 9469 92
all 9470
imp 9471 92
imp 9468 9472
imp 9463 9473
+ 4658 0
= 9475 20
imp 9476 92
all 9477
imp 9478 92
= 9475 8
imp 9480 92
all 9481
imp 9482 92
imp 121 9483
imp 9479 9484
all 9485
spec 138 4840 1269
spec 9486 953 9487
spec 9474 3236 9488
= 4840 953
= 4623 0
imp 9491 9472
spec 123 4840 1269
spec 9492 953 9493
= 0 972
spec 5394 20 5395
subst 9495 953 4840 9496 4848
mp 9490 9494 9497
mp 9457 9489 9498
= 141 9424
imp 9500 92
all 9501
imp 9502 92
= 9464 436
imp 9504 92
all 9505
imp 9506 92
imp 5607 9468
imp 9507 9508
+ 970 0
= 9510 20
imp 9511 92
all 9512
imp 9513 92
= 9510 8
imp 9515 92
all 9516
imp 9517 92
imp 121 9518
imp 9514 9519
all 9520
spec 138 953 1269
spec 9521 125 9522
spec 9509 3236 9523
mp 9418 9524 1269
= 125 3236
imp 2419 5607
spec 123 125 1269
spec 9527 3236 9528
= 0 9424
spec 6 125 1269
refl 3236
law 9532
subst 9530 3236 125 9531 9533
mp 9526 9529 9534
mp 9503 9525 9535
mp 9453 9499 9536
mp 9428 9449 9537
mp 3645 9422 9538
mp 312 9421 9539
intro 9540
= 7219 140
imp 9542 92
all 9543
imp 9544 92
= 9414 437
imp 9546 92
all 9547
imp 9548 92
= 9464 1897
imp 9550 92
all 9551
imp 9552 92
+ 1897 0
= 9554 8
imp 9555 92
all 9556
imp 9557 92
imp 9558 9468
imp 9553 9559
spec 9521 472 9522
spec 9560 125 9561
= 953 472
imp 4838 9468
spec 123 953 1269
spec 9564 472 9565
subst 3135 472 953 1269 3137
mp 9563 9566 9567
mp 9549 9562 9568
= 5732 140
imp 9570 92
all 9571
imp 9572 92
= 7219 1056
imp 9574 92
all 9575
imp 9576 92
= 9554 2054
imp 9578 92
all 9579
imp 9580 92
+ 2054 0
= 9582 8
imp 9583 92
all 9584
imp 9585 92
imp 9586 9558
imp 9581 9587
+ 4503 0
= 9589 20
imp 9590 92
all 9591
imp 9592 92
= 9589 8
imp 9594 92
all 9595
imp 9596 92
imp 121 9597
imp 9593 9598
all 9599
spec 138 472 1269
spec 9600 470 9601
spec 9588 125 9602
= 4647 436
imp 9604 92
all 9605
imp 9606 92
= 4744 728
imp 9608 92
all 9609
imp 9610 92
= 9554 1447
imp 9612 92
all 9613
imp 9614 92
imp 121 9615
imp 9611 9616
= 4695 1059
imp 9618 92
all 9619
imp 9620 92
+ 8723 0
= 9622 1553
imp 9623 92
all 9624
imp 9625 92
imp 121 9626
imp 9621 9627
all 9628
= 9221 125
imp 9630 92
all 9631
imp 9632 92
+ 2493 0
= 9634 161
imp 9635 92
all 9636
imp 9637 92
imp 121 9638
imp 9633 9639
all 9640
all 9641
spec 170 140 1269
spec 9642 140 9643
spec 9629 0 9644
spec 9617 8 9645
spec 110 140 1269
mp 9607 9646 9647
mp 217 9648 8018
mp 9577 9603 9649
= 470 125
= 1056 0
imp 9652 9586
spec 123 470 1269
spec 9653 125 9654
mp 9651 9655 1269
mp 9573 9650 9656
mp 9545 9569 9657
mp 9418 9541 9658
mp 6401 1269 9659
intro 9660
= 974 140
imp 9662 92
all 9663
imp 9664 92
spec 9663 0 1269
= 6777 972
+ 0 1447
= 9668 4770
= 1447 140
imp 9669 9670
+ 0 8723
= 9672 16
= 8723 8
imp 9673 9674
all 9675
spec 49 439 1269
spec 9676 125 9677
spec 9671 140 9678
= 8244 0
+ 1056 439
+ 2054 1447
= 9682 0
* 436 28
* 728 148
= 9685 0
= 9685 974
refl 9684
law 9688
subst 9687 28 8 1269 9689
subst 9686 437 972 1269 9690
= 0 9685
* 728 126
+ 2054 974
= 9693 9694
* 1059 11
+ 1553 1360
= 9696 9697
all 9698
spec 77 436 1269
spec 9699 20 9700
spec 9695 0 9701
subst 9692 9684 9681 9702 9689
subst 9683 9684 972 9691 9703
= 8244 9668
subst 3146 1056 140 1269 3148
refl 6777
law 9707
subst 9705 140 1056 9706 9708
subst 9680 9681 972 9704 9709
mp 9667 9679 9710
mp 6398 9666 9711
intro 9712
mp 9665 1269 9713
intro 9714
gen 9715
mp 120 1269 9716
intro 9717
dne 9718
mp 6401 1269 9719
intro 9720
mp 213 9661 9721
intro 9722
dne 9723
mp 6401 1269 9724
intro 9725
gen 9726
mp 9413 1269 9727
intro 9728
dne 9729
mp 6397 1269 9730
intro 9731
gen 9732
mp 400 1269 9733
intro 9734
dne 9735
intro 9736
intro 9737
gen 9738
gen 9739
gen 9740
mp 414 9410 9741
intro 9742
mp 381 1269 1269
intro 9744
intro 9745
mp 383 1269 9746
intro 9747
dne 9748
mp 252 1269 1269
intro 9750
intro 9751
mp 380 9749 9752
intro 9753
dne 9754
mp 252 1269 9755
mp 383 1269 8295
intro 9757
dne 9758
mp 371 1269 9759
mp 922 1269 1269
intro 9761
intro 9762
mp 924 4882 9763
intro 9764
dne 9765
spec 921 0 9766
mp 375 9767 1269
mp 371 9768 1269
intro 9769
intro 9770
gen 9771
mp 387 9760 9772
intro 9773
mp 390 9756 9774
intro 9775
intro 9776
gen 9777
gen 9778
gen 9779
mp 397 9743 9780
intro 9781
= 3225 3207
imp 9783 92
all 9784
imp 9785 92
= 9429 21
imp 9787 92
all 9788
imp 9789 92
imp 9790 5689
all 9791
spec 179 8 1269
spec 9792 0 9793
spec 177 54 9794
= 182 3207
imp 9796 92
all 9797
imp 9798 92
= 3225 181
imp 9800 92
all 9801
imp 9802 92
+ 5393 0
= 9804 275
imp 9805 92
all 9806
imp 9807 92
= 9804 8
imp 9809 92
all 9810
imp 9811 92
imp 4284 9812
imp 9808 9813
+ 5397 0
= 9815 20
imp 9816 92
all 9817
imp 9818 92
= 9815 8
imp 9820 92
all 9821
imp 9822 92
imp 121 9823
imp 9819 9824
all 9825
spec 138 3207 1269
spec 9826 9 9827
spec 9814 3250 9828
= 3207 9
= 3220 0
imp 9831 9812
spec 123 3207 1269
spec 9832 9 9833
= 0 181
= 181 0
spec 7073 54 7074
= 0 3220
+ 20 1
s 9839
= 9840 206
refl 4825
law 9842
subst 9841 4824 8 8508 9843
addS 8 1
law 9845
subst 9831 4825 9 9844 9846
refl 3207
law 9848
subst 9838 3207 9 9847 9849
subst 9836 3207 3727 9837 9850
refl 9
law 9852
subst 9835 9 3727 9851 9853
subst 9831 3727 9 9854 9837
mp 9830 9834 9855
mp 9803 9829 9856
= 10 3207
imp 9858 92
all 9859
imp 9860 92
imp 199 4284
imp 7471 9862
= 571 20
imp 9864 92
all 9865
imp 9866 92
imp 121 7415
imp 9867 9868
all 9869
spec 138 9 1269
spec 9870 206 9871
spec 9863 3250 9872
mp 186 9873 1269
= 206 3250
imp 3730 199
spec 123 206 1269
spec 9876 3250 9877
subst 3261 3250 263 4822 3464
subst 3730 263 3250 9879 4834
mp 9875 9878 9880
mp 9861 9874 9881
mp 9799 9857 9882
mp 9786 9795 9883
intro 9884
gen 9885
gen 9886
mp 367 9782 9887
intro 9888
imp 331 92
all 9890
imp 9891 92
imp 6994 92
all 9893
imp 9894 92
spec 9893 0 1269
imp 544 6994
imp 611 7025
all 9898
imp 7121 7052
all 9900
all 9901
spec 335 125 1269
spec 9902 20 9903
spec 9899 8 9904
spec 9897 0 9905
mp 302 9906 1269
mp 331 9896 9907
intro 9908
mp 9895 1269 9909
intro 9910
gen 9911
mp 304 1269 9912
intro 9913
dne 9914
mp 9892 1269 9915
intro 9916
gen 9917
mp 307 8044 9918
intro 9919
dne 9920
mp 362 1269 9921
intro 9922
= 8 8
imp 204 9924
+ 62 20
= 9926 20
imp 9927 92
all 9928
imp 9929 92
imp 9930 92
imp 199 9931
imp 9932 92
imp 267 9933
imp 9934 92
imp 9925 9935
imp 9936 92
spec 360 8 1269
intro 3177
mp 9925 1269 9939
mp 9934 9940 8106
intro 9941
mp 9937 9938 9942
intro 9943
mp 362 1269 9944
intro 9945
mp 205 9923 9946
intro 9947
dne 9948
gen 9949
gen 9950
mp 364 9889 9951
intro 9952
mp 314 1269 8134
mp 297 1269 8127
spec 322 8 1269
mp 301 1269 7136
intro 9957
dne 9958
mp 299 9956 9959
intro 9960
mp 324 9955 9961
intro 9962
intro 9963
mp 328 9954 9964
intro 9965
intro 9966
gen 9967
gen 9968
gen 9969
gen 9970
mp 336 9953 9971
intro 9972
spec 268 0 1269
mp 267 9974 1269
imp 6907 92
all 9976
imp 9977 92
imp 6920 92
all 9979
imp 9980 92
subst 338 8 206 1269 3177
= 10 181
imp 9983 92
all 9984
imp 9985 92
+ 7487 8
= 9987 140
imp 9988 92
all 9989
imp 9990 92
imp 9991 92
imp 9986 9992
imp 9993 92
imp 9994 92
all 9995
spec 292 0 1269
spec 291 20 9997
+ 5181 0
= 9999 436
imp 10000 92
imp 6551 10001
imp 10002 92
imp 10003 92
all 10004
imp 10005 92
imp 10006 92
all 10007
imp 10008 92
= 10 572
imp 10010 92
all 10011
imp 10012 92
+ 577 0
= 10014 728
imp 10015 92
imp 10013 10016
imp 10017 92
imp 10018 92
all 10019
imp 10020 92
imp 10021 92
all 10022
imp 10023 92
spec 10022 0 1269
= 182 275
imp 10026 92
all 10027
imp 10028 92
imp 10029 9989
imp 10030 92
spec 10004 8 1269
mp 10029 1269 1269
mp 9988 10033 1269
intro 10034
mp 10031 10032 10035
intro 10036
mp 10006 10025 10037
intro 10038
mp 10024 1269 10039
intro 10040
gen 10041
mp 9990 1269 10042
intro 10043
dne 10044
intro 10045
mp 9991 1269 1269
intro 10047
intro 10048
mp 9993 1269 10049
intro 10050
dne 10051
mp 9991 10046 10052
intro 10053
mp 9986 1269 1269
intro 10055
intro 10056
mp 9993 1269 10057
intro 10058
dne 10059
mp 9986 10054 10060
intro 10061
mp 9994 10062 1269
mp 10009 1269 10063
intro 10064
gen 10065
mp 9996 9998 10066
intro 10067
dne 10068
subst 9981 206 8 9982 10069
mp 9978 1269 10070
intro 10071
gen 10072
mp 209 9975 10073
intro 10074
dne 10075
intro 10076
gen 10077
gen 10078
mp 311 9973 10079
intro 10080
= 281 181
imp 10082 92
all 10083
imp 10084 92
imp 10085 92
imp 279 10086
imp 10087 92
imp 10088 92
all 10089
imp 10090 92
imp 291 10091
all 10092
= 9987 1
imp 10094 92
all 10095
imp 10096 92
imp 10097 92
imp 9986 10098
imp 10099 92
imp 10100 92
all 10101
imp 10102 92
ind 291
+ 61 1
= 10105 1
imp 10106 92
all 10107
imp 10108 92
imp 10109 92
imp 273 10110
imp 10111 92
spec 10101 1 1269
spec 273 0 1269
mp 273 1269 10114
* 206 1
+ 10116 1
= 10117 1
spec 10107 1 1269
* 9 1
+ 10120 1
= 10121 0
mul0 206
law 10123
add0 10116
law 10125
subst 10122 10116 1 10124 10126
mp 10118 10119 10127
intro 10128
mp 10109 10115 10129
intro 10130
mp 10112 10113 10131
intro 10132
mp 10103 10104 10133
+ 580 8
= 10135 275
imp 10136 92
all 10137
imp 10138 92
imp 10139 92
imp 6551 10140
imp 10141 92
imp 10142 92
all 10143
imp 10144 92
mp 285 1269 1269
intro 10146
intro 10147
mp 287 1269 10148
intro 10149
dne 10150
* 572 0
+ 10152 8
= 10153 570
imp 10154 92
all 10155
imp 10156 92
imp 10157 92
imp 10013 10158
imp 10159 92
imp 10160 92
all 10161
imp 10162 92
= 9 275
imp 10164 92
s 181
+ 10166 0
= 10167 570
imp 10168 92
all 10169
imp 10170 92
+ 580 181
= 10172 275
imp 10173 92
all 10174
imp 10175 92
imp 10176 92
imp 10171 10177
imp 10178 92
spec 10161 9 1269
= 182 570
imp 10181 92
all 10182
imp 10183 92
imp 9836 92
s 275
+ 10186 0
= 10187 8
imp 10188 92
all 10189
imp 10190 92
imp 10185 10191
imp 4284 10192
spec 223 9 1269
spec 10193 275 10194
mp 10184 10195 1269
mp 10165 10196 1269
mp 10171 1269 10197
+ 280 9
= 10199 181
spec 10174 0 1269
+ 577 181
= 10202 0
s 281
+ 577 20
s 10205
= 10206 206
refl 10204
law 10208
subst 10207 281 20 1269 10209
addS 280 8
law 10211
subst 10203 10204 181 10210 10212
mp 10200 10201 10213
intro 10214
mp 10176 10198 10215
intro 10216
mp 10179 10180 10217
intro 10218
mp 10163 1269 10219
intro 10220
+ 580 1
= 10222 275
imp 10223 92
all 10224
imp 10225 92
imp 10226 92
imp 7411 10227
imp 10228 92
spec 10161 1 1269
spec 273 125 1269
mp 7411 1269 10231
* 275 206
+ 10233 1
= 10234 181
spec 10224 206 1269
+ 7908 1
= 10237 0
+ 280 275
= 7752 0
+ 67 0
+ 67 181
= 10241 10242
= 0 570
subst 9835 9 275 1269 9853
refl 275
law 10246
subst 10244 275 9 10245 10247
+ 61 9
refl 10249
law 10250
subst 10243 9 275 10248 10251
subst 10240 10199 181 10213 10252
mulS 275 0
law 10254
add0 10233
law 10256
subst 10238 10233 10239 10255 10257
subst 10238 10239 181 10253 10258
mp 10235 10236 10259
intro 10260
mp 10226 10232 10261
intro 10262
mp 10229 10230 10263
intro 10264
mp 10163 1269 10265
intro 10266
mp 10165 10221 10267
intro 10268
dne 10269
mp 10163 1269 10270
intro 10271
gen 10272
mp 284 10151 10273
intro 10274
dne 10275
intro 10276
mp 279 1269 1269
intro 10278
intro 10279
mp 287 1269 10280
intro 10281
dne 10282
mp 279 10277 10283
mp 10145 1269 10284
intro 10285
gen 10286
mp 290 1269 10287
intro 10288
dne 10289
intro 10290
gen 10291
mp 10093 10134 10292
gen 10293
mp 293 10081 10294
intro 10295
gen 8123
mp 274 10296 10297
intro 10298
spec 211 0 1269
mp 205 10300 8104
intro 10301
gen 10302
mp 269 10299 10303
intro 10304
mp 105 1269 6206
spec 95 0 1269
mp 95 1269 10307
intro 1269
intro 10309
gen 10310
mp 255 10308 10311
intro 10312
mp 258 10306 10313
intro 10314
gen 10315
mp 262 10305 10316
intro 10317
mp 246 3690 1269
mp 115 10319 5625
intro 10320
gen 10321
mp 248 10318 10322
intro 10323
imp 130 92
= 234 233
= 126 140
imp 10327 92
all 10328
imp 10329 92
= 233 6233
imp 10331 6608
imp 10330 10332
= 6233 234
imp 10334 612
imp 5689 10335
all 10336
spec 239 8 1269
spec 10337 20 10338
spec 10333 0 10339
imp 4239 92
imp 10341 6534
spec 219 20 1269
spec 10342 8 10343
mp 10325 10344 1269
mp 690 10340 10345
* 125 9
= 0 10347
refl 233
law 10349
subst 10348 233 234 1269 10350
mp 10326 10346 10351
subst 338 8 20 10352 3177
mp 40 1269 10353
intro 10354
= 6233 233
= 125 20
imp 10356 10357
imp 145 10358
* 140 206
= 10360 234
imp 10361 7224
imp 5603 10362
all 10363
spec 239 20 1269
spec 10364 8 10365
spec 10359 0 10366
mp 130 10367 1269
mp 235 10368 1269
mp 40 1269 10369
intro 10370
mp 10325 10355 10371
intro 10372
dne 10373
intro 10374
gen 10375
gen 10376
gen 10377
mp 243 10324 10378
intro 10379
* 0 9
= 10381 1
= 140 141
= 0 5402
refl 5400
law 10385
subst 10384 5400 125 5406 10386
subst 10383 1 0 5548 10387
subst 2419 126 20 1269 10388
intro 10389
= 10241 1
+ 929 0
= 10392 1
imp 10393 204
spec 231 67 1269
spec 10394 0 10395
+ 929 8
= 10397 0
* 8 181
= 0 10399
mulS 0 8
law 10401
refl 10381
law 10403
subst 10400 10381 10241 10402 10404
subst 10398 10381 1 1269 10405
mp 10391 10396 10406
mp 204 10390 10407
intro 10408
+ 10347 10381
+ 10347 1
= 10410 10411
+ 0 10399
= 10413 2
= 10399 1
imp 10414 10415
* 20 275
+ 0 10417
= 10418 16
= 10417 8
imp 10419 10420
all 10421
spec 49 10381 1269
spec 10422 1 10423
spec 10416 10347 10424
* 140 181
+ 10426 10399
= 10427 0
* 126 9
* 9313 181
= 10430 0
* 20 9
* 125 181
= 10433 0
+ 10426 1
= 0 10435
add0 10347
law 10437
refl 10411
law 10439
subst 10436 10411 10347 10438 10440
= 0 10426
refl 10347
law 10443
subst 10442 10347 10432 1269 10444
subst 10434 10347 10411 10441 10445
* 0 181
= 10430 10447
refl 10429
law 10449
subst 10448 126 20 1269 10450
subst 10431 10432 10411 10446 10451
+ 936 125
+ 67 10453
+ 0 10454
= 0 10430
* 4845 3727
+ 8 140
* 10458 3428
= 10459 0
+ 0 67
+ 10461 10453
+ 8 929
+ 10463 0
+ 8 10392
= 10464 10465
spec 26 0 1269
spec 25 67 10467
spec 10466 10453 10468
* 0 3727
* 125 3727
+ 10470 10471
* 8 3428
* 140 3428
+ 10473 10474
= 10475 0
+ 10461 10471
+ 10463 10474
= 10478 10464
= 10474 0
+ 125 936
spec 5394 936 5395
+ 4396 161
+ 4353 159
= 10484 0
+ 125 161
+ 140 159
= 10487 141
refl 10486
law 10489
subst 10488 161 936 2971 10490
= 10484 5373
refl 10483
law 10493
subst 10492 4396 125 4398 10494
subst 10485 10486 10481 10491 10495
* 140 263
+ 4353 472
= 10497 10498
* 436 11
+ 437 439
= 10500 10501
all 10502
spec 77 125 1269
spec 10503 54 10504
spec 10499 8 10505
subst 10480 10483 10481 10496 10506
subst 10480 10481 10453 10482 10507
refl 10477
law 10509
subst 10479 10471 10453 10508 10510
+ 0 10474
= 10475 10512
= 10473 0
+ 55 67
+ 2234 929
+ 0 929
= 10516 10517
refl 10515
law 10519
subst 10518 55 0 3186 10520
* 8 263
+ 2234 62
= 10522 10523
spec 77 0 1269
spec 76 54 10525
spec 10524 8 10526
subst 10514 10515 10461 10521 10527
refl 10472
law 10529
subst 10513 10470 10461 10528 10530
subst 10476 10477 10462 10511 10531
* 10458 0
+ 62 472
= 10533 10534
spec 83 0 1269
spec 82 125 10536
spec 10535 3727 10537
subst 10460 10472 10462 10532 10538
subst 10460 10462 10455 10469 10539
* 4845 9
* 10458 181
= 10542 10533
refl 10541
law 10544
subst 10543 9 3727 9851 10545
spec 5394 0 5395
subst 10448 126 4845 10547 10450
subst 10431 10541 10457 10546 10548
subst 10431 10457 10455 10540 10549
subst 10456 10429 10455 10550 10450
+ 10453 10461
+ 747 140
+ 10553 10463
= 10554 0
+ 67 125
+ 0 10556
+ 936 10557
+ 929 140
+ 8 10559
+ 747 10560
= 10561 0
+ 936 10556
+ 0 10563
+ 747 10559
+ 8 10565
= 10566 11
+ 747 10392
+ 929 5220
= 10568 10569
+ 1374 11
+ 1374 0
+ 8 10572
= 10571 10573
all 10574
spec 37 936 1269
spec 10575 67 10576
spec 10570 125 10577
refl 10564
law 10579
subst 10567 10563 10454 10578 10580
+ 747 11
+ 8 5220
= 10582 10583
spec 10575 0 10576
spec 10584 10556 10585
subst 10562 10564 10455 10581 10586
+ 125 10461
+ 936 10588
+ 140 10463
+ 747 10590
= 10591 5220
= 10590 0
+ 125 67
+ 0 10594
+ 140 929
+ 8 10596
= 10597 11
spec 5394 67 5395
refl 10595
law 10600
subst 10598 10594 10556 10599 10601
+ 140 11
+ 8 141
= 10603 10604
+ 436 11
+ 8 4647
= 10606 10607
all 10608
spec 37 125 1269
spec 10609 0 10610
spec 10605 67 10611
subst 10593 10595 10557 10602 10612
refl 10589
law 10614
subst 10592 10588 10557 10613 10615
+ 10553 0
+ 747 141
= 10617 10618
+ 1374 8
+ 10620 0
= 10621 10571
all 10622
spec 26 936 1269
spec 10623 125 10624
spec 10619 10461 10625
subst 10555 10589 10558 10616 10626
subst 10555 10558 10455 10587 10627
+ 10453 10381
+ 10553 10399
= 10630 10617
= 10399 0
= 10399 62
subst 10633 9 3727 9851 10404
subst 10632 10470 10461 10528 10634
refl 10629
law 10636
subst 10631 10381 10461 10635 10637
= 10427 10413
= 10426 0
= 10426 472
subst 10641 9 3727 9851 10444
subst 10640 10471 10453 10508 10642
refl 10410
law 10644
subst 10639 10347 10453 10643 10645
subst 10428 10629 10552 10638 10646
subst 10428 10552 10455 10628 10647
subst 10428 10455 10429 10551 10648
subst 10428 10429 10411 10452 10649
mp 10412 10425 10650
mp 10382 10409 10651
mp 10357 1269 10652
intro 10653
gen 10654
mp 129 1269 10655
intro 10656
dne 10657
intro 10658
intro 10659
gen 10660
gen 10661
gen 10662
mp 240 10380 10663
intro 10664
+ 8 206
= 10666 1
= 206 1
imp 10667 10668
imp 230 10669
all 10670
= 2 1
imp 10672 3449
ind 230
mp 10673 10674 8099
= 12 1
nz 11
law 10677
s 21
= 10679 0
+ 20 9
= 0 10681
addS 8 0
law 10683
refl 10666
law 10685
subst 10682 10666 12 10684 10686
subst 10680 10666 1 1269 10687
mp 10676 10678 10688
intro 10689
dne 10690
intro 10691
intro 10692
gen 10693
mp 10671 10675 10694
gen 10695
mp 232 10665 10696
intro 10697
= 182 20
imp 10699 92
all 10700
imp 10701 92
spec 194 8 1269
spec 9870 0 9871
spec 6561 8 10704
imp 614 4284
imp 134 10706
spec 223 8 1269
spec 10707 0 10708
mp 121 10709 1269
mp 200 10710 1269
mp 199 10705 10711
mp 217 10712 1269
mp 10702 10703 10713
intro 10714
dne 10715
intro 10716
intro 10717
gen 10718
gen 10719
mp 228 10698 10720
intro 10721
mp 205 10300 1269
spec 866 0 1269
+ 570 8
= 10725 0
= 0 146
refl 148
law 10728
subst 10727 148 20 1269 10729
subst 313 20 148 10730 2703
= 10725 141
+ 54 4845
+ 125 206
+ 140 9
= 0 10735
= 10735 0
+ 125 263
+ 140 3727
= 10739 0
+ 54 126
+ 54 9313
= 10742 263
refl 10741
law 10744
subst 10743 126 4845 10547 10745
+ 140 263
+ 54 141
= 10747 10748
spec 10609 54 10610
spec 10749 0 10750
subst 10740 10741 10733 10746 10751
= 10735 141
refl 10734
law 10754
subst 10753 206 263 4834 10755
subst 10737 10738 10733 10752 10756
subst 10736 10734 10733 10757 10755
+ 3375 0
+ 5361 8
= 10760 0
+ 5361 0
= 10762 10748
+ 3727 0
+ 54 11
= 10764 10765
all 10766
spec 26 54 1269
spec 10767 125 10768
spec 10763 0 10769
subst 10761 10741 10733 10746 10770
= 10725 16
refl 592
law 10773
subst 10772 275 3375 5416 10774
subst 10726 10759 10733 10771 10775
subst 10726 10733 10734 10758 10776
subst 10732 206 8 9982 10777
subst 10726 148 20 10731 10778
mp 4306 10724 10779
intro 10780
mp 868 1269 10781
intro 10782
gen 10783
mp 209 10723 10784
intro 10785
dne 10786
mp 4309 1269 10787
intro 10788
= 125 126
= 0 5400
add0 20
law 10792
refl 9839
law 10794
subst 10791 9839 20 10793 10795
subst 10790 1 0 5548 10796
subst 2405 28 8 1269 10797
mp 40 1269 10798
intro 10799
dne 10800
mp 4309 1269 10801
intro 10802
mp 205 10789 10803
intro 10804
dne 10805
mp 4309 1269 10806
intro 10807
gen 10808
mp 120 1269 10809
intro 10810
dne 10811
intro 10812
intro 10813
gen 10814
gen 10815
mp 224 10722 10816
intro 10817
= 11 181
imp 10819 92
all 10820
imp 10821 92
imp 861 10822
all 10823
imp 219 10824
all 10825
imp 115 92
imp 10827 246
all 10828
ind 219
mp 115 1269 5625
intro 10831
dne 10832
intro 10833
gen 10834
mp 10829 10830 10835
= 11 570
imp 10837 92
all 10838
imp 10839 92
spec 188 0 1269
spec 187 20 10841
spec 10342 0 1269
imp 4239 7438
spec 188 20 1269
spec 10844 0 10845
mp 134 10846 1269
subst 7415 206 8 9982 10847
mp 4309 1269 10848
intro 10849
mp 3685 10843 10850
mp 4203 10842 10851
subst 10840 206 8 9982 10852
mp 6467 1269 10853
intro 10854
gen 10855
mp 209 10723 10856
intro 10857
dne 10858
mp 10822 1269 10859
intro 10860
= 11 275
imp 10862 92
all 10863
imp 10864 92
spec 115 9 1269
subst 10865 1 0 5548 10866
mp 10822 1269 10867
intro 10868
mp 205 10861 10869
intro 10870
dne 10871
intro 10872
gen 10873
intro 10874
gen 10875
mp 10826 10836 10876
mp 220 10818 10877
intro 10878
imp 10668 92
= 9 206
imp 10881 92
all 10882
imp 10883 92
imp 10880 10884
imp 211 10885
all 10886
imp 3449 92
= 1 206
imp 10889 92
all 10890
imp 10891 92
imp 10888 10892
ind 211
mp 3449 1269 3455
intro 10895
dne 10896
intro 10897
mp 10893 10894 10898
= 206 206
spec 10882 0 1269
mp 10900 10901 3743
intro 10902
intro 10903
intro 10904
gen 10905
mp 10887 10899 10906
mp 212 10879 10907
intro 10908
mp 199 10705 1269
spec 122 8 3658
subst 338 8 0 1269 3177
mp 5527 10911 10912
mp 217 10910 10913
mp 10702 10703 10914
intro 10915
intro 10916
gen 10917
gen 10918
mp 203 10909 10919
intro 10920
nz 0
law 10922
= 10666 4824
+ 0 9
= 10925 2
= 9 1
imp 10926 10927
+ 0 181
= 10929 16
= 181 8
imp 10930 10931
all 10932
spec 49 206 1269
spec 10933 1 10934
spec 10928 8 10935
= 10681 0
+ 181 8
= 10938 0
= 0 9839
refl 4824
law 10941
subst 10940 4824 8 8508 10942
subst 10939 8 4824 10943 1269
+ 54 16
= 0 10938
+ 3428 8
= 10947 0
+ 54 21
= 10949 263
refl 10765
law 10951
subst 10950 11 16 9401 10952
+ 3428 0
+ 54 28
= 10954 10955
spec 10767 8 10768
spec 10956 0 10957
subst 10948 10765 10945 10953 10958
= 10938 16
refl 10
law 10961
subst 10960 9 3727 9851 10962
subst 10939 10764 10945 10959 10963
subst 10946 10 10945 10964 10962
+ 8 263
+ 20 3727
= 10967 0
+ 20 263
= 10969 10955
+ 125 11
+ 8 126
= 10971 10972
all 10973
spec 37 8 1269
spec 10974 54 10975
spec 10970 0 10976
subst 10968 10765 10945 10953 10977
= 10681 28
subst 10979 206 263 4834 10686
subst 10937 10966 10945 10978 10980
subst 10937 10945 10 10965 10981
subst 10937 10 4824 10944 10982
mp 10924 10936 10983
mp 10668 10923 10984
mp 92 1269 10985
intro 10986
gen 10987
mp 192 1269 10988
intro 10989
dne 10990
intro 10991
gen 10992
mp 195 10921 10993
intro 10994
spec 7469 0 1269
+ 275 8
= 10997 206
= 0 148
refl 28
law 11000
subst 10999 28 8 1269 11001
subst 338 8 28 11002 3177
= 10997 0
+ 54 45
s 28
s 148
= 0 11007
= 11007 0
+ 45 54
+ 8939 54
= 11011 0
+ 0 3428
= 10966 10765
spec 37 0 1269
spec 36 54 11015
spec 11014 20 11016
+ 0 3220
+ 8 5393
= 11019 11
spec 8974 54 8975
refl 11018
law 11022
subst 11020 3220 3428 11021 11023
+ 8939 0
= 11025 10972
spec 25 20 10467
spec 11026 54 11027
subst 11012 11018 11013 11024 11028
subst 11012 11013 11005 11017 11029
s 45
= 0 11011
+ 45 1
s 11033
+ 8939 1
s 11035
= 11036 206
add0 45
law 11038
refl 11034
law 11040
subst 11037 11033 45 11039 11041
addS 45 1
law 11043
subst 11012 11034 11031 11042 11044
refl 11010
law 11046
subst 11032 11010 11031 11045 11047
= 11007 206
refl 11006
law 11050
subst 11049 28 45 8976 11051
subst 11009 11031 11010 11048 11052
subst 11009 11010 11005 11030 11053
subst 11008 11006 11005 11054 11051
+ 3375 8
= 11056 0
+ 54 148
= 11058 263
refl 10955
law 11060
subst 11059 28 45 8976 11061
= 10759 10741
spec 10767 20 10768
spec 11063 0 11064
subst 11057 10955 11005 11062 11065
= 10997 16
= 275 0
= 0 5393
= 5393 0
= 5401 206
refl 9840
law 11072
subst 11071 9839 20 10793 11073
addS 20 1
law 11075
subst 11070 9840 181 11074 11076
refl 3220
law 11078
subst 11069 3220 181 11077 11079
subst 11068 3220 3428 11021 11080
refl 182
law 11082
subst 11067 181 3428 11081 11083
subst 11004 10954 11005 11066 11084
subst 11004 11005 11006 11055 11085
subst 10998 28 8 11003 11086
mp 183 10996 11087
intro 11088
mp 7471 1269 11089
intro 11090
gen 11091
mp 120 1269 11092
intro 11093
dne 11094
intro 11095
gen 11096
gen 11097
mp 189 10995 11098
intro 11099
spec 143 0 1269
+ 126 8
= 11102 21
= 9429 126
= 9313 125
imp 11104 11105
+ 436 20
+ 11107 0
= 11108 11
= 11107 8
imp 11109 11110
all 11111
spec 43 126 1269
spec 11112 20 11113
spec 11106 8 11114
+ 9313 20
= 11116 0
+ 0 8939
+ 146 8
= 0 11119
= 11119 0
+ 9232 8
= 11122 0
+ 8 4845
spec 10974 0 10975
spec 35 125 11125
+ 20 9313
= 11127 28
refl 10972
law 11129
subst 11128 126 4845 10547 11130
+ 9232 0
+ 20 141
= 11132 11133
= 172 10971
all 11135
spec 26 8 1269
spec 11136 125 11137
spec 11134 0 11138
subst 11123 10972 11124 11131 11139
subst 11123 11124 11118 11126 11140
= 11119 16
refl 172
law 11143
subst 11142 148 8939 9257 11144
subst 11121 11025 11118 11141 11145
subst 11120 172 11118 11146 11144
+ 4845 8
+ 10458 20
= 11149 0
+ 0 148
+ 8 146
= 11152 11
refl 11151
law 11154
subst 11153 148 8939 9257 11155
+ 10458 0
= 11157 10604
spec 25 125 10467
spec 11158 8 11159
subst 11150 11151 11118 11156 11160
= 11116 45
refl 11102
law 11163
subst 11162 126 4845 10547 11164
subst 11117 11148 11118 11161 11165
subst 11117 11118 172 11147 11166
subst 11117 172 21 1269 11167
mp 11103 11115 11168
mp 127 11101 11169
intro 11170
mp 145 1269 11171
intro 11172
gen 11173
mp 175 1269 11174
intro 11175
dne 11176
intro 11177
gen 11178
gen 11179
gen 11180
mp 180 11100 11181
intro 11182
= 5302 159
imp 11184 92
all 11185
imp 11186 92
= 5314 1053
imp 11188 92
all 11189
imp 11190 92
+ 936 472
+ 1053 11192
= 11193 159
spec 11189 11192 1269
+ 747 67
+ 1379 11196
= 11197 2822
+ 728 20
= 0 11199
refl 9439
law 11201
subst 11200 9439 140 1269 11202
subst 7013 140 9439 11203 7591
* 11199 8
+ 747 11205
+ 1379 11206
* 11199 0
= 11207 11208
= 0 9313
refl 126
law 11211
subst 11210 126 20 1269 11212
subst 313 20 126 11213 2703
= 11207 0
+ 936 1374
+ 1396 11216
+ 67 11217
* 9439 126
* 11199 9313
= 0 11220
= 11220 0
+ 8 436
* 11223 4845
+ 20 728
* 11225 10458
= 11226 0
+ 67 936
+ 1396 1374
+ 11228 11229
+ 929 747
+ 1654 1377
+ 11231 11232
= 11233 0
+ 936 11229
+ 67 11235
+ 747 11232
+ 929 11237
= 11238 10392
+ 747 4668
+ 1654 5220
= 11240 11241
spec 10575 1396 10576
spec 11242 1374 11243
refl 11236
law 11245
subst 11239 11235 11217 11244 11246
+ 11231 0
= 11248 10569
+ 752 8
+ 11250 0
+ 752 11
= 11251 11252
all 11253
spec 26 67 1269
spec 11254 936 11255
spec 11249 11229 11256
subst 11234 11236 11218 11247 11257
* 8 4845
* 436 4845
+ 11259 11260
* 20 10458
* 728 10458
+ 11262 11263
= 11264 0
+ 11228 11260
+ 11231 11263
= 11267 11248
= 11263 0
+ 439 1053
+ 1447 1379
= 11271 0
+ 1396 1053
+ 1654 1379
= 11274 4668
refl 11273
law 11276
subst 11275 1053 1374 1384 11277
+ 0 1379
= 11271 11279
refl 11270
law 11281
subst 11280 439 1396 1657 11282
subst 11272 11273 11229 11278 11283
* 728 11
+ 1447 974
= 11285 11286
spec 9699 0 9700
spec 11287 125 11288
subst 11269 11270 11229 11284 11289
refl 11266
law 11291
subst 11268 11260 11229 11290 11292
+ 0 11263
= 11264 11294
= 11262 0
+ 62 936
+ 72 747
= 11298 5221
refl 11297
law 11300
subst 11299 62 67 1770 11301
* 125 11
+ 161 319
= 11303 11304
all 11305
spec 77 8 1269
spec 11306 0 11307
spec 75 125 11308
subst 11296 11297 11228 11302 11309
refl 11261
law 11311
subst 11295 11259 11228 11310 11312
subst 11265 11266 11230 11293 11313
* 11225 0
+ 73 974
= 11315 11316
* 148 0
+ 319 62
= 11318 11319
all 11320
spec 83 8 1269
spec 11321 436 11322
spec 11317 4845 11323
subst 11227 11261 11230 11314 11324
subst 11227 11230 11218 11258 11325
* 11223 126
* 11225 9313
= 11328 11315
refl 11327
law 11330
subst 11329 126 4845 10547 11331
* 0 9313
= 11220 11333
spec 9041 8 9042
refl 11219
law 11336
subst 11334 9439 11223 11335 11337
subst 11222 11327 11224 11332 11338
subst 11222 11224 11218 11326 11339
subst 11221 11219 11218 11340 11337
+ 1396 936
+ 67 11342
+ 1374 11343
+ 1654 747
+ 929 11345
+ 1377 11346
= 11347 0
+ 1374 11342
+ 67 11349
+ 1377 11345
+ 929 11351
= 11352 10392
= 11351 0
+ 1374 936
+ 1396 11355
+ 1377 747
+ 1654 11357
= 11358 4668
+ 1377 0
+ 0 1377
= 11360 11361
spec 18 1374 1269
spec 11362 936 11363
refl 11356
law 11365
subst 11359 11355 11216 11364 11366
+ 1377 4668
+ 1654 11360
= 11368 11369
+ 6100 11
+ 6100 0
+ 8 11372
= 11371 11373
all 11374
spec 37 1374 1269
spec 11375 1396 11376
spec 11370 936 11377
subst 11354 11356 11217 11367 11378
refl 11350
law 11380
subst 11353 11349 11217 11379 11381
+ 1377 10392
+ 929 11360
= 11383 11384
spec 11375 67 11376
spec 11385 11342 11386
subst 11348 11350 11218 11382 11387
* 9439 0
+ 936 11389
+ 1374 11390
+ 1377 11206
= 11392 11360
= 11206 0
+ 67 1396
+ 936 11395
+ 929 1654
+ 747 11397
= 11398 0
+ 936 1396
+ 67 11400
+ 747 1654
+ 929 11402
= 11403 10392
spec 5222 1396 5223
refl 11401
law 11406
subst 11404 11400 11342 11405 11407
spec 10570 1396 10577
subst 11399 11401 11343 11408 11409
= 11206 5220
= 11205 0
* 11223 0
* 11225 8
= 11414 0
+ 62 439
+ 72 1447
= 11417 0
+ 67 439
+ 929 1447
= 11420 10392
refl 11419
law 11422
subst 11421 439 1396 1657 11423
= 11417 9668
refl 11416
law 11426
subst 11425 62 67 1770 11427
subst 11418 11419 11395 11424 11428
spec 11317 0 11323
subst 11415 11416 11395 11429 11430
= 11205 67
refl 11389
law 11433
subst 11432 9439 11223 11335 11434
subst 11412 11413 11395 11431 11435
refl 11390
law 11437
subst 11411 11389 11395 11436 11438
subst 11394 11396 11343 11410 11439
refl 11391
law 11441
subst 11393 11390 11343 11440 11442
+ 0 11206
= 11207 11444
+ 1053 11390
refl 11446
law 11447
subst 11445 1053 1374 1384 11448
subst 11215 11391 11344 11443 11449
subst 11215 11344 11218 11388 11450
subst 11215 11218 11219 11341 11451
subst 11209 126 20 11214 11452
subst 11198 9439 140 11204 11453
mp 11194 11195 11454
intro 11455
mp 11191 1269 11456
intro 11457
gen 11458
mp 129 1269 11459
intro 11460
dne 11461
mp 11187 1269 11462
intro 11463
gen 11464
mp 144 1269 11465
intro 11466
dne 11467
intro 11468
intro 11469
gen 11470
gen 11471
gen 11472
gen 11473
mp 171 11183 11474
intro 11475
+ 436 125
+ 11477 0
= 11478 146
imp 11479 92
all 11480
imp 11481 92
+ 728 140
+ 11483 0
= 11484 11477
imp 11485 92
all 11486
imp 11487 92
+ 11477 11
= 11489 146
spec 11486 11 1269
+ 11483 21
= 11492 4845
+ 11199 0
= 11492 11494
= 11492 0
+ 125 436
+ 8 11497
+ 0 11498
+ 9439 126
+ 11199 9313
= 0 11501
= 11501 0
+ 11223 4845
+ 11225 10458
= 11505 0
+ 0 11497
+ 8 11507
spec 35 11497 11125
+ 436 4845
+ 8 11510
+ 728 10458
+ 20 11512
= 11513 28
= 11512 0
+ 0 11477
+ 8 11483
= 11517 11
spec 9041 125 9042
refl 11516
law 11520
subst 11518 11477 11497 11519 11521
+ 1059 11
+ 8 4695
= 11523 11524
all 11525
spec 37 436 1269
spec 11526 0 11527
spec 4746 125 11528
subst 11515 11516 11507 11522 11529
refl 11511
law 11531
subst 11514 11510 11507 11530 11532
+ 11225 0
+ 20 4744
= 11534 11535
spec 11136 436 11137
spec 11536 4845 11537
subst 11506 11511 11508 11533 11538
subst 11506 11508 11499 11509 11539
+ 11223 126
+ 11225 9313
= 11542 11534
refl 11541
law 11544
subst 11543 126 4845 10547 11545
+ 0 9313
= 11501 11547
refl 11500
law 11549
subst 11548 9439 11223 11335 11550
subst 11503 11541 11504 11546 11551
subst 11503 11504 11499 11540 11552
subst 11502 11500 11499 11553 11550
+ 11497 16
+ 140 728
+ 11556 4839
= 11557 0
+ 0 11223
+ 125 11559
+ 8 11225
+ 140 11561
= 11562 0
+ 125 11223
+ 0 11564
+ 140 11225
+ 8 11566
= 11567 11
+ 140 28
= 11569 11133
spec 10609 8 10610
spec 11570 436 11571
refl 11565
law 11573
subst 11568 11564 11498 11572 11574
spec 10605 11223 10611
subst 11563 11565 11499 11575 11576
+ 436 16
+ 125 11578
+ 728 4839
+ 140 11580
= 11581 141
= 11580 0
+ 0 9439
+ 8 11199
= 11585 11
refl 11584
law 11587
subst 11586 9439 11223 11335 11588
spec 4746 8 11528
subst 11583 11584 11559 11589 11590
refl 11579
law 11592
subst 11582 11578 11559 11591 11593
+ 11556 0
+ 140 4744
= 11595 11596
= 9440 10606
all 11598
spec 26 125 1269
spec 11599 436 11600
spec 11597 16 11601
subst 11558 11579 11560 11594 11602
subst 11558 11560 11499 11577 11603
+ 11497 11
+ 11556 21
= 11606 11595
refl 11605
law 11608
subst 11607 11 16 9401 11609
+ 0 21
= 11492 11611
refl 11489
law 11613
subst 11612 11477 11497 11519 11614
subst 11496 11605 11555 11610 11615
subst 11496 11555 11499 11604 11616
subst 11496 11499 11500 11554 11617
subst 11495 126 20 11214 11618
subst 11493 9439 140 11204 11619
mp 11490 11491 11620
intro 11621
mp 11488 1269 11622
intro 11623
gen 11624
mp 129 1269 11625
intro 11626
dne 11627
mp 11482 1269 11628
intro 11629
gen 11630
mp 144 1269 11631
intro 11632
dne 11633
intro 11634
intro 11635
gen 11636
gen 11637
gen 11638
gen 11639
mp 158 11476 11640
intro 11641
= 10603 20
spec 5729 11 1269
+ 436 21
= 11645 0
= 11645 16
= 0 11107
refl 9313
law 11649
subst 11648 9313 125 1269 11650
subst 4385 125 9313 11651 4387
+ 0 10458
+ 11107 8
= 0 11654
= 11654 0
+ 20 436
+ 11657 8
= 11658 0
+ 8 4770
spec 35 140 11125
+ 20 9439
= 11662 28
spec 4649 0 4650
refl 10604
law 11665
subst 11663 141 4770 11664 11666
+ 11657 0
+ 20 4647
= 11668 11669
spec 11136 140 11137
spec 11670 0 11671
subst 11659 10604 11660 11667 11672
subst 11659 11660 11653 11661 11673
= 11654 16
spec 4649 8 4650
refl 9429
law 11677
subst 11675 9313 10458 11676 11678
subst 11656 11157 11653 11674 11679
subst 11655 9429 11653 11680 11678
+ 140 16
+ 436 4839
= 11683 0
+ 8 11107
= 11685 11
refl 11547
law 11687
subst 11686 9313 10458 11676 11688
spec 4747 0 4748
spec 10608 8 11690
subst 11684 11547 11653 11689 11691
= 11645 4647
refl 10603
law 11694
subst 11693 11 16 9401 11695
subst 11646 11682 11653 11692 11696
subst 11646 11653 9429 11681 11697
subst 11647 9313 125 11652 11698
subst 11646 126 20 11214 11699
mp 11643 11644 11700
intro 11701
mp 5731 1269 11702
intro 11703
gen 11704
mp 129 1269 11705
intro 11706
dne 11707
mp 5689 1269 11708
intro 11709
gen 11710
mp 129 1269 11711
intro 11712
dne 11713
intro 11714
intro 11715
gen 11716
gen 11717
gen 11718
mp 139 11642 11719
intro 11720
= 4824 0
spec 119 1 1269
= 9839 0
subst 11724 8 0 1269 8508
mp 11722 11723 11725
intro 11726
intro 11727
gen 11728
gen 11729
mp 124 11721 11730
intro 11731
spec 113 0 1269
mp 6 11733 4806
intro 11734
gen 11735
mp 116 11732 11736
intro 11737
spec 108 1 1269
mp 3 11739 3346
intro 11740
gen 11741
mp 111 11738 11742
intro 11743
= 3171 1
spec 103 1 1269
mp 11745 11746 3180
intro 11747
gen 11748
mp 106 11744 11749
intro 11750
spec 98 0 1269
mp 59 11752 3348
intro 11753
gen 11754
mp 101 11751 11755
intro 11756
gen 3188
mp 96 11757 11758
intro 11759
* 72 206
* 20 234
= 11761 11762
imp 87 11763
all 11764
* 62 1
* 8 3171
= 11766 11767
ind 87
* 72 1
= 11770 0
= 5640 73
= 0 3174
refl 3171
law 11774
subst 11773 3171 1 3180 11775
refl 3174
law 11777
subst 11772 1 3171 11776 11778
= 0 5640
mul0 8
law 11781
subst 11780 3174 1 11782 11778
subst 3418 3174 11767 11779 11783
mul0 62
law 11785
subst 11771 1 11767 11784 11786
mp 11768 11769 11787
* 539 9
= 11789 0
+ 85 72
* 539 8
+ 11792 539
= 11793 0
+ 86 72
* 125 72
+ 11796 539
= 11797 0
+ 62 8
* 20 11799
+ 72 20
* 125 11801
= 11802 319
= 0 10432
mulS 8 0
law 11805
refl 234
law 11807
subst 11804 234 11799 11806 11808
refl 11800
law 11810
subst 11803 11799 234 11809 11811
= 0 11802
* 125 298
+ 11796 319
= 11814 11815
* 140 11
+ 470 472
= 11817 11818
all 11819
spec 77 20 1269
spec 11820 62 11821
spec 11816 8 11822
subst 11813 11800 11795 11823 11811
subst 11798 11800 11762 11812 11824
+ 0 539
= 11793 11826
refl 11791
law 11828
subst 11827 85 86 1269 11829
subst 11794 11795 11762 11825 11830
mulS 72 0
law 11832
subst 11790 11791 11762 11831 11833
intro 11834
gen 11835
mp 11765 11788 11836
gen 11837
gen 11838
mp 90 11760 11839
intro 11840
* 953 8
= 11842 0
* 0 21
* 8 953
= 11845 0
+ 1767 67
+ 936 929
= 11848 0
+ 73 67
+ 161 929
= 11851 4612
spec 69 0 1269
spec 68 8 11853
refl 11850
law 11855
subst 11852 67 62 11854 11856
= 11848 10517
spec 68 20 11853
refl 11847
law 11860
subst 11858 1767 73 11859 11861
subst 11849 11850 80 11857 11862
* 8 126
+ 936 62
= 11864 11865
spec 76 20 10525
spec 11866 8 11867
subst 11846 11847 80 11863 11868
* 953 0
* 0 953
= 11870 11871
spec 69 21 1269
spec 11872 0 11873
subst 11843 11844 80 11869 11874
gen 11875
gen 11876
gen 11877
mp 84 11841 11878
intro 11879
* 20 10666
+ 72 233
= 11881 11882
imp 75 11883
all 11884
* 8 2
+ 62 3174
= 11886 11887
ind 75
* 20 4824
= 11890 0
= 72 0
+ 62 1
+ 72 1
= 11894 298
refl 11893
law 11896
subst 11895 1 3174 11783 11897
= 0 11894
add0 62
law 11900
subst 11899 11893 62 11901 11897
subst 11892 11893 11887 11898 11902
= 11890 73
refl 11886
law 11905
subst 11904 2 0 3346 11906
subst 11891 62 11887 11903 11907
mp 11888 11889 11908
* 125 10681
= 11910 0
* 20 12
* 125 10679
= 11913 0
+ 71 20
* 125 21
+ 11916 125
= 11917 0
+ 74 20
+ 539 161
+ 11920 125
= 11921 0
+ 73 20
+ 72 11923
+ 161 125
+ 539 11925
= 11926 540
mulS 20 0
law 11928
subst 10348 233 11923 11929 10350
refl 11924
law 11931
subst 11927 11923 233 11930 11932
+ 11920 0
+ 539 4612
= 11934 11935
+ 7205 0
+ 597 11
= 11937 11938
all 11939
spec 26 72 1269
spec 11940 73 11941
spec 11936 20 11942
subst 11922 11924 11882 11933 11943
= 11917 4845
refl 11915
law 11946
subst 11945 71 74 1269 11947
subst 11918 11919 11882 11944 11948
mulS 20 11
law 11950
subst 11914 11915 11882 11949 11951
= 11910 319
refl 11881
law 11954
subst 11953 10666 12 10684 11955
subst 11911 11912 11882 11952 11956
intro 11957
gen 11958
mp 11885 11909 11959
gen 11960
gen 11961
mp 78 11880 11962
intro 11963
* 206 8
= 234 11965
imp 68 11966
all 11967
= 3171 51
ind 68
subst 5567 51 1 5566 5569
subst 3175 1 51 11971 3180
mp 11969 11970 11972
= 10432 0
= 11801 0
+ 67 8
* 9 20
= 0 11977
spec 65 0 1269
spec 64 8 11979
refl 11965
law 11981
subst 11978 11965 11976 11980 11982
= 11801 45
refl 11799
law 11985
subst 11984 62 67 1269 11986
subst 11975 11976 11965 11983 11987
subst 11974 11799 11965 11988 11806
intro 11989
gen 11990
mp 11968 11973 11991
gen 11992
mp 70 11964 11993
intro 11994
* 9 206
+ 234 206
= 11996 11997
imp 64 11998
all 11999
+ 3171 1
= 10116 12001
ind 64
= 10120 0
+ 3174 1
= 0 12005
add0 3171
law 12007
refl 12001
law 12009
subst 12006 12001 3171 12008 12010
subst 3418 3171 12001 12011 11776
subst 12004 1 12001 12012 10124
mp 12002 12003 12013
* 181 9
= 12015 0
+ 7484 181
= 12017 0
+ 63 9
+ 72 8
+ 12020 181
= 12021 0
+ 63 8
s 12023
+ 12020 20
s 12025
= 12026 0
+ 11799 0
s 12028
+ 11801 8
s 12030
= 12031 0
+ 11799 206
+ 11801 9
= 12034 10925
refl 12033
law 12036
subst 12035 11799 234 11809 12037
= 0 12034
addS 11799 0
law 12040
subst 12039 12033 12029 12041 12037
subst 12032 12033 11997 12038 12042
= 12026 206
+ 12020 0
+ 298 8
= 12045 12046
+ 7142 0
+ 540 8
= 12048 12049
all 12050
spec 32 62 1269
spec 12051 0 12052
spec 12047 8 12053
refl 12024
law 12055
subst 12044 12023 12028 12054 12056
subst 12027 12029 11997 12043 12057
addS 63 8
law 12059
subst 12022 12024 11997 12058 12060
= 12017 10929
subst 12062 61 63 1269 10251
subst 12018 12019 11997 12061 12063
mulS 9 0
law 12065
subst 12016 10249 11997 12064 12066
intro 12067
gen 12068
mp 12000 12014 12069
gen 12070
mp 66 11995 12071
intro 12072
* 54 206
= 12074 206
imp 59 12075
all 12076
* 54 1
= 12078 1
ind 59
mul0 54
law 12081
mp 12079 12080 12082
* 54 9
= 12084 0
= 3494 0
s 3263
s 3328
= 12088 0
s 58
s 3327
= 12091 206
refl 12090
law 12093
subst 12092 58 0 1269 12094
= 12088 206
add0 58
law 12097
refl 12087
law 12099
subst 12096 3263 58 12098 12100
subst 12089 12090 206 12095 12101
addS 58 1
law 12103
subst 12086 12087 206 12102 12104
mulS 54 0
law 12106
subst 12085 3260 206 12105 12107
intro 12108
gen 12109
mp 12077 12083 12110
mp 60 12073 12111
intro 12112
= 2234 0
+ 3171 0
+ 3174 8
= 12116 0
= 12116 16
refl 12115
law 12119
subst 12118 3171 1 3180 12120
subst 12117 5 0 4806 12121
mulS 0 1
law 12123
subst 12114 12115 0 12122 12124
gen 12125
mp 57 12113 12126
intro 12127
* 1 206
= 12129 1
imp 52 12130
all 12131
* 1 1
= 12133 1
ind 52
mul0 1
law 12136
mp 12134 12135 12137
* 1 9
= 12139 0
= 3602 0
add0 51
law 12142
subst 12141 51 1 1269 12143
mulS 1 0
law 12145
subst 12140 3356 1 12144 12146
intro 12147
gen 12148
mp 12132 12138 12149
mp 53 12128 12150
intro 12151
= 126 28
imp 12153 10357
= 141 11
imp 12155 7224
all 12156
spec 43 20 1269
spec 12157 8 12158
spec 12154 0 12159
= 148 0
= 8939 0
spec 17 8 4821
subst 12162 16 11 12163 1269
subst 12161 45 11 12164 8976
mp 39 12160 12165
intro 12166
gen 12167
gen 12168
gen 12169
mp 50 12152 12170
intro 12171
+ 20 206
= 12173 10666
imp 12174 40
imp 41 12175
all 12176
= 4824 2
imp 12178 117
ind 41
subst 11724 2 0 3346 1269
subst 613 4824 0 12181 10943
intro 12182
mp 12179 12180 12183
= 11006 12
inj 28 11
law 12186
+ 125 9
= 12188 0
subst 12189 10666 12 10684 1269
= 0 12188
addS 20 0
law 12192
refl 12173
law 12194
subst 12191 12173 11006 12193 12195
subst 11009 12173 12 12190 12196
mp 12185 12187 12197
mp 39 1269 12198
intro 12199
intro 12200
gen 12201
mp 12177 12184 12202
gen 12203
gen 12204
mp 44 12172 12205
intro 12206
+ 125 21
= 12208 0
+ 953 8
= 12210 0
+ 4839 0
+ 4840 0
+ 20 126
= 12213 12214
spec 11136 20 11137
spec 12215 0 12216
= 12210 16
spec 8974 8 8975
refl 22
law 12220
subst 12218 21 4839 12219 12221
subst 12211 12212 34 12217 12222
= 0 12210
+ 125 28
= 3646 12225
= 9429 10603
all 12227
spec 26 20 1269
spec 12228 8 12229
spec 12226 0 12230
subst 12224 22 23 12231 12221
subst 12209 22 34 12223 12232
gen 12233
gen 12234
gen 12235
mp 38 12207 12236
intro 12237
+ 20 16
+ 148 20
= 0 12240
spec 12228 0 12229
spec 11135 8 12242
refl 29
law 12244
subst 12241 29 12239 12243 12245
= 12208 126
refl 23
law 12248
subst 12247 11 16 9401 12249
subst 12209 12239 29 12246 12250
subst 12211 23 29 12251 12231
gen 12252
gen 12253
gen 12254
mp 33 12238 12255
intro 12256
+ 21 206
+ 20 10666
= 12258 12259
imp 24 12260
all 12261
+ 11 1
+ 8 2
= 12263 12264
ind 24
+ 21 1
= 12267 0
= 21 28
= 0 4824
refl 2
law 12271
subst 12270 2 0 3346 12272
refl 11
law 12274
subst 12269 0 2 12273 12275
add0 11
law 12277
subst 12268 11 12264 12276 12278
mp 12265 12266 12279
+ 953 9
= 12281 0
s 22
s 12210
= 12284 0
s 23
s 12208
= 12287 0
+ 20 12
+ 125 10679
= 12290 126
refl 12289
law 12292
subst 12291 12 10666 10687 12293
= 0 12290
addS 20 11
law 12296
subst 12295 12289 12286 12297 12293
subst 12288 12289 12259 12294 12298
= 12284 206
refl 12283
law 12301
subst 12300 22 23 1269 12302
subst 12285 12286 12259 12299 12303
addS 21 0
law 12305
subst 12282 12283 12259 12304 12306
intro 12307
gen 12308
mp 12262 12280 12309
gen 12310
gen 12311
mp 27 12257 12312
intro 12313
+ 206 8
= 10666 12315
imp 17 12316
all 12317
= 2 5
ind 17
= 0 3199
refl 5
law 12322
subst 12321 5 0 4806 12323
subst 11722 0 5 12324 3346
mp 12319 12320 12325
s 16
+ 9 20
= 0 12328
spec 14 0 1269
spec 13 8 12330
refl 12315
law 12332
subst 12329 12315 12327 12331 12333
= 10679 206
refl 12
law 12336
subst 12335 11 16 1269 12337
subst 10680 12327 12315 12334 12338
subst 10937 12 12315 12339 10684
intro 12340
gen 12341
mp 12318 12326 12342
gen 12343
mp 19 12314 12344
intro 12345
+ 9 206
s 10666
= 12347 12348
imp 13 12349
all 12350
+ 206 1
= 12352 4823
ind 13
+ 9 1
= 12355 0
subst 10881 0 2 12273 3743
add0 206
law 12358
subst 12356 206 4823 12357 12359
mp 12353 12354 12360
+ 181 9
= 12362 0
s 10
s 10938
= 12365 0
s 12
s 10679
= 12368 206
refl 12367
law 12370
subst 12369 12 10666 10687 12371
= 12365 206
refl 12364
law 12374
subst 12373 10 12 1269 12375
subst 12366 12367 12348 12372 12376
addS 9 0
law 12378
subst 12363 12364 12348 12377 12379
intro 12380
gen 12381
mp 12351 12361 12382
gen 12383
mp 15 12346 12384
intro 12385
+ 1 206
= 12387 206
imp 6 12388
all 12389
ind 6
add0 1
law 12392
mp 3359 12391 12393
+ 1 9
= 12395 0
= 3200 206
refl 3251
law 12398
subst 12397 5 0 1269 12399
addS 1 0
law 12401
subst 12396 3251 206 12400 12402
intro 12403
gen 12404
mp 12390 12394 12405
mp 7 12386 12406
intro 12407
gen 3346
mp 4 12408 12409"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 18
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 18 result6
    (link Peanis.Theory.pa target part6.rest 3 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (n10 = (Nat.succ 0))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n9) → False)) → False) → (((((n0 * n3) = (n2 * n1)) → (((n6 = n8) → ((n7 = n9) → False)) → False)) → (((((n6 = n8) → ((n7 = n9) → False)) → False) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 * n6) = n0) → (((n4 * n7) = n2) → (((n5 * n8) = n1) → (((n5 * n9) = n3) → (((n6 * n8) * (n2 * n3)) = ((n0 * n1) * (n7 * n9))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = 0) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n1 = 0) → ((n2 = (Nat.succ 0)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → ((∃ n11 : Nat, ((n10 * n11) = n7)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n8)) → ((∃ n11 : Nat, ((n10 * n11) = n9)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n9)) → ((((n0 * n3) = (n2 * n1)) → ((n6 = n8) ∧ (n7 = n9))) ∧ (((n6 = n8) ∧ (n7 = n9)) → ((n0 * n3) = (n2 * n1)))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 * n6) = n0) → (((n4 * n7) = n2) → (((n5 * n8) = n1) → (((n5 * n9) = n3) → (((n6 * n8) * (n2 * n3)) = ((n0 * n1) * (n7 * n9))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = 0) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((n1 = 0) ∧ (n2 = (Nat.succ 0)))))))))))) :=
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
