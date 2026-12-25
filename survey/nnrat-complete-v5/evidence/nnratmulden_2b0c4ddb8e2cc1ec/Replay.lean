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
* 89 1
= 171 99
imp 172 5
all 173
imp 174 5
= 171 92
imp 176 5
all 177
imp 178 5
= 2 112
imp 180 5
all 181
imp 182 5
= 2 57
imp 184 5
all 185
imp 186 5
= 2 92
imp 188 5
all 189
imp 190 5
imp 187 191
imp 183 192
all 193
imp 194 5
imp 179 195
imp 196 5
imp 197 5
imp 175 198
imp 199 5
= 80 92
imp 201 5
all 202
imp 203 5
* 93 0
* 92 89
= 205 206
* 93 1
= 208 89
= 0 92
imp 16 5
imp 210 211
imp 212 5
imp 209 213
imp 207 214
imp 204 215
imp 200 216
all 217
all 218
all 219
all 220
all 221
imp 222 5
imp 170 223
imp 224 5"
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
imp 510 800
all 861
imp 829 862
imp 432 863
imp 497 864
all 865
all 866
all 867
all 868
= 73 140
imp 870 92
all 871
imp 872 92
= 73 125
imp 874 92
all 875
imp 876 92
imp 375 371
imp 510 878
all 879
imp 880 92
imp 877 881
imp 882 92
imp 883 92
imp 873 884
imp 885 92
* 8 20
* 887 0
* 8 140
= 888 889
imp 890 92
all 891
imp 892 92
* 8 125
= 888 894
imp 895 92
all 896
imp 897 92
all 758
imp 899 92
imp 898 900
imp 901 92
imp 902 92
imp 893 903
imp 904 92
imp 886 905
all 906
all 907
all 908
all 909
imp 680 117
imp 886 911
all 912
all 913
all 914
all 915
imp 199 92
imp 917 217
all 918
all 919
= 571 125
imp 921 92
all 922
imp 923 92
s 159
+ 925 0
= 926 161
imp 927 92
all 928
imp 929 92
imp 121 930
imp 343 931
imp 924 932
all 933
all 934
all 935
all 936
+ 125 20
= 938 11
imp 613 939
imp 612 940
all 941
all 942
all 943
all 944
= 206 263
all 946
* 1 20
+ 948 0
= 8 949
imp 117 950
all 951
all 952
all 953
+ 728 436
= 955 20
+ 140 125
= 957 8
* 728 0
+ 959 140
+ 439 125
+ 960 961
= 962 348
imp 958 963
imp 956 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
= 62 597
imp 973 92
all 974
imp 975 92
imp 976 769
all 977
imp 771 978
imp 829 979
all 980
all 981
all 982
imp 375 800
all 984
imp 510 769
all 986
* 436 140
= 62 988
imp 989 92
all 990
imp 991 92
imp 806 768
imp 992 993
all 994
imp 829 995
imp 987 996
imp 985 997
imp 862 998
all 999
all 1000
all 1001
all 1002
= 72 140
imp 874 771
imp 1004 1005
imp 318 1006
imp 741 1007
all 1008
all 1009
all 1010
all 1011
all 1012
= 319 988
imp 1014 92
all 1015
imp 1016 92
* 728 436
= 62 1018
imp 1019 92
all 1020
imp 1021 92
imp 1022 733
all 1023
imp 1024 92
imp 727 1025
imp 1026 92
imp 1027 92
imp 1017 1028
imp 1029 92
= 72 597
= 8 140
imp 768 92
imp 1032 1033
imp 1034 92
imp 874 1035
imp 1031 1036
imp 656 1037
imp 1030 1038
all 1039
all 1040
all 1041
all 1042
all 1043
v n11
= 62 1045
imp 1046 92
all 1047
imp 1048 92
v n9
= 62 1050
imp 1051 92
all 1052
imp 1053 92
imp 1054 768
imp 1049 1055
all 1056
v n10
= 62 1058
imp 1059 92
all 1060
imp 1061 92
v n8
= 62 1063
imp 1064 92
all 1065
imp 1066 92
imp 1067 768
imp 1062 1068
all 1069
= 959 1058
imp 1071 92
all 1072
imp 1073 92
v n7
= 959 1075
imp 1076 92
all 1077
imp 1078 92
= 62 1075
imp 1080 92
all 1081
imp 1082 92
imp 1067 1083
imp 1049 1084
all 1085
imp 1086 92
imp 1079 1087
imp 1088 92
imp 1089 92
imp 1074 1090
imp 1091 92
= 439 1050
imp 1093 92
all 1094
imp 1095 92
= 439 1063
imp 1097 92
all 1098
imp 1099 92
imp 1054 732
imp 1062 1101
all 1102
imp 1103 92
imp 1100 1104
imp 1105 92
imp 1106 92
imp 1096 1107
imp 1108 92
= 263 728
imp 1110 92
all 1111
imp 1112 92
= 263 436
imp 1114 92
all 1115
imp 1116 92
* 436 125
= 1118 1050
= 159 1063
= 470 1075
= 439 728
* 1018 0
* 1058 1050
= 1123 1124
imp 1125 92
all 1126
imp 1127 92
* 1063 1075
= 1123 1129
imp 1130 92
all 1131
imp 1132 92
* 1045 1058
= 62 1134
imp 1135 92
all 1136
imp 1137 92
* 1050 1063
= 62 1139
imp 1140 92
all 1141
imp 1142 92
* 1075 728
= 62 1144
imp 1145 92
all 1146
imp 1147 92
imp 1143 1148
imp 1138 1149
all 1150
imp 1151 92
imp 1133 1152
imp 1153 92
imp 1154 92
imp 1128 1155
imp 1156 92
imp 1157 92
imp 995 1158
imp 1159 92
imp 1122 1160
imp 1121 1161
imp 1120 1162
imp 1119 1163
imp 1117 1164
imp 1113 1165
imp 1109 1166
imp 1092 1167
imp 1070 1168
imp 1057 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
hyp
imp 732 816
all 1182
imp 510 816
all 1184
imp 732 769
all 1186
= 62 159
imp 1188 92
all 1189
imp 1190 92
imp 1191 768
imp 1022 1192
all 1193
imp 987 1194
imp 1187 1195
imp 1185 1196
imp 1183 1197
imp 1083 800
all 1199
imp 732 800
all 1201
imp 1083 769
all 1203
imp 1148 993
all 1205
imp 1187 1206
imp 1204 1207
imp 1202 1208
imp 1200 1209
all 1210
imp 1067 800
all 1212
imp 1067 769
all 1214
* 1063 140
= 62 1216
imp 1217 92
all 1218
imp 1219 92
imp 1220 993
all 1221
imp 829 1222
imp 1215 1223
imp 985 1224
imp 1213 1225
all 1226
all 1227
spec 1002 125 1181
spec 1228 20 1229
spec 1211 8 1230
spec 1198 0 1231
= 73 1063
imp 1233 92
all 1234
imp 1235 92
= 472 1058
imp 1237 92
all 1238
imp 1239 92
= 439 1045
imp 1241 92
all 1242
imp 1243 92
v n12
= 62 1245
imp 1246 92
all 1247
imp 1248 92
imp 1249 769
all 1250
imp 1251 1183
imp 409 1252
imp 1244 1253
= 959 1245
imp 1255 92
all 1256
imp 1257 92
v n13
= 62 1259
imp 1260 92
all 1261
imp 1262 92
imp 1263 769
all 1264
imp 1265 1200
imp 432 1266
imp 1258 1267
all 1268
* 1075 0
= 1270 125
imp 1271 92
all 1272
imp 1273 92
imp 829 1213
imp 432 1275
imp 1274 1276
all 1277
all 1278
spec 868 125 1181
spec 1279 1050 1280
spec 1269 8 1281
spec 1254 1075 1282
* 125 436
= 1284 1050
spec 1238 436 1181
* 140 728
= 1287 0
* 728 140
= 0 1289
* 0 728
= 959 1291
spec 69 436 1181
spec 1292 125 1293
refl 1118
law 1295
subst 1290 1118 1284 1294 1296
subst 1288 1118 1050 1181 1297
mp 1285 1286 1298
intro 1299
mp 1240 1283 1300
= 889 1075
spec 1234 140 1181
= 742 0
* 436 20
= 0 1305
* 0 436
= 439 1307
spec 69 140 1181
spec 1308 8 1309
refl 470
law 1311
subst 1306 470 889 1310 1312
subst 1304 470 1075 1181 1313
mp 1302 1303 1314
intro 1315
mp 1236 1301 1316
mp 1057 1317 1181
mp 862 1232 1318
= 959 1050
imp 1320 92
all 1321
imp 1322 92
imp 1062 1083
imp 1049 1324
all 1325
imp 1326 92
imp 1323 1327
imp 1328 92
imp 1329 92
imp 1074 1330
imp 1331 92
imp 1097 987
imp 1119 1333
imp 1113 1334
imp 1332 1335
= 1270 1045
imp 1337 92
all 1338
imp 1339 92
= 1270 1058
imp 1341 92
all 1342
imp 1343 92
imp 1049 1067
imp 1249 1345
all 1346
imp 1347 92
imp 1344 1348
imp 1349 92
imp 1350 92
imp 1340 1351
imp 1352 92
= 263 1075
imp 1354 92
all 1355
imp 1356 92
* 728 8
= 1358 1058
imp 1320 771
imp 1359 1360
imp 1357 1361
imp 1353 1362
all 1363
= 319 1245
imp 1365 92
all 1366
imp 1367 92
= 319 1045
imp 1369 92
all 1370
imp 1371 92
imp 1249 375
imp 1263 1373
all 1374
imp 1375 92
imp 1372 1376
imp 1377 92
imp 1378 92
imp 1368 1379
imp 1380 92
= 72 1045
= 73 1058
imp 1383 771
imp 1382 1384
imp 318 1385
imp 1381 1386
all 1387
all 1388
= 319 1259
imp 1390 92
all 1391
imp 1392 92
v n14
= 62 1394
imp 1395 92
all 1396
imp 1397 92
imp 1398 733
all 1399
imp 1400 92
imp 727 1401
imp 1402 92
imp 1403 92
imp 1393 1404
imp 1405 92
= 72 1245
imp 1407 1005
imp 318 1408
imp 1406 1409
all 1410
all 1411
all 1412
spec 1012 1063 1181
spec 1413 1075 1414
spec 1389 140 1415
spec 1364 20 1416
spec 1336 8 1417
mp 1109 1418 1181
mp 1117 1419 1181
mp 1120 1420 1181
mp 1121 1421 1181
mp 985 1319 1422
= 1270 1063
imp 1424 92
all 1425
imp 1426 92
imp 1054 1067
imp 1249 1428
all 1429
imp 1430 92
imp 1427 1431
imp 1432 92
imp 1433 92
imp 1340 1434
imp 1435 92
= 1289 1058
imp 1076 1187
imp 1437 1438
imp 1357 1439
imp 1436 1440
* 1063 0
= 1442 1245
imp 1443 92
all 1444
imp 1445 92
= 1442 1050
imp 1447 92
all 1448
imp 1449 92
imp 1062 1054
imp 1263 1451
all 1452
imp 1453 92
imp 1450 1454
imp 1455 92
imp 1456 92
imp 1446 1457
imp 1458 92
= 263 1063
imp 1460 92
all 1461
imp 1462 92
* 1075 8
= 1464 1045
imp 1424 771
imp 1465 1466
imp 1463 1467
imp 1459 1468
all 1469
= 319 1058
imp 1471 92
all 1472
imp 1473 92
imp 1049 375
imp 1398 1475
all 1476
imp 1477 92
imp 1474 1478
imp 1479 92
imp 1480 92
imp 1393 1481
imp 1482 92
= 73 1050
imp 1484 771
imp 1407 1485
imp 318 1486
imp 1483 1487
all 1488
all 1489
= 319 1394
imp 1491 92
all 1492
imp 1493 92
v n15
= 62 1495
imp 1496 92
all 1497
imp 1498 92
imp 1499 733
all 1500
imp 1501 92
imp 727 1502
imp 1503 92
imp 1504 92
imp 1494 1505
imp 1506 92
= 72 1259
imp 1508 1005
imp 318 1509
imp 1507 1510
all 1511
all 1512
all 1513
spec 1012 1050 1181
spec 1514 728 1515
spec 1490 436 1516
spec 1470 125 1517
spec 1441 0 1518
mp 1092 1519 1181
mp 1113 1520 1181
mp 1119 1521 1181
mp 1122 1522 1181
mp 987 1423 1523
= 319 1050
imp 1525 92
all 1526
imp 1527 92
imp 1049 769
all 1529
imp 1530 862
imp 432 1531
imp 1240 1532
imp 1251 1202
imp 432 1534
imp 1244 1535
all 1536
= 959 125
imp 1538 92
all 1539
imp 1540 92
imp 829 1200
imp 432 1542
imp 1541 1543
all 1544
all 1545
spec 868 20 1181
spec 1546 1063 1547
spec 1537 0 1548
spec 1533 728 1549
= 747 1063
spec 1526 140 1181
= 1284 0
= 0 1118
spec 1308 20 1309
refl 159
law 1556
subst 1554 159 747 1555 1557
subst 1553 159 1063 1181 1558
mp 1551 1552 1559
intro 1560
mp 1528 1550 1561
= 1307 728
spec 1081 436 1181
* 8 728
= 1565 0
= 0 1358
spec 1292 0 1293
refl 439
law 1569
subst 1567 439 1307 1568 1570
subst 1566 439 728 1181 1571
mp 1563 1564 1572
intro 1573
mp 1083 1562 1574
mp 1070 1575 1181
mp 829 1524 1576
mp 995 1181 1577
* 1245 1045
= 62 1579
imp 1580 92
all 1581
imp 1582 92
= 62 1124
imp 1584 92
all 1585
imp 1586 92
imp 1587 252
imp 1583 1588
all 1589
imp 1590 92
imp 1143 1591
imp 1592 92
imp 1593 92
imp 1138 1594
imp 1595 92
* 988 54
* 1018 54
= 1598 0
* 140 436
= 0 1018
spec 1292 140 1293
refl 988
law 1603
subst 1601 988 1600 1602 1604
* 1600 54
spec 56 1600 1181
= 1598 55
refl 1597
law 1609
subst 1608 988 1600 1602 1610
subst 1599 1606 1600 1607 1611
subst 1599 1600 988 1605 1612
* 1144 54
* 1614 0
= 1615 1134
imp 1616 92
all 1617
imp 1618 92
= 1615 8
imp 1620 92
all 1621
imp 1622 92
* 1129 54
= 62 1624
imp 1625 92
all 1626
imp 1627 92
imp 252 1628
imp 1583 1629
all 1630
imp 1631 92
imp 1623 1632
imp 1633 92
imp 1634 92
imp 1619 1635
imp 1636 92
* 988 62
* 1018 72
= 1639 0
* 470 439
* 1305 1358
= 1642 0
* 1075 439
* 1063 1358
= 1645 1442
refl 1644
law 1647
subst 1646 439 728 1181 1648
* 0 1358
= 1642 1650
refl 1641
law 1652
subst 1651 470 1075 1181 1653
subst 1643 1644 1144 1649 1654
* 8 1600
* 0 1656
= 0 1642
* 889 1307
* 742 1565
= 1660 0
* 0 1600
* 8 1662
* 436 728
* 8 1664
* 20 1665
= 1666 0
* 67 1600
* 8 73
= 888 1669
spec 89 0 1181
spec 88 8 1671
spec 1670 1600 1672
* 62 1600
* 72 1664
* 0 1664
= 1675 1676
* 0 20
= 73 1678
spec 69 8 1181
spec 1679 0 1680
refl 1674
law 1682
subst 1677 62 67 1681 1683
= 0 1675
* 161 0
* 125 62
= 1686 1687
all 1688
spec 89 8 1181
spec 1689 0 1690
spec 87 1600 1691
subst 1685 1674 1663 1692 1683
subst 1667 1674 1668 1684 1693
subst 1667 1668 1657 1673 1694
* 140 1307
* 8 1696
* 436 1565
* 20 1698
= 1699 73
= 1698 0
* 0 140
* 1702 436
* 8 436
* 1704 0
* 8 439
= 1705 1706
spec 88 140 1671
spec 1707 436 1708
* 472 436
* 437 728
= 1711 1291
spec 1308 0 1309
refl 1710
law 1714
subst 1712 472 1702 1713 1715
= 0 1711
* 437 0
* 436 62
= 1718 1719
* 1358 0
* 728 62
= 1721 1722
all 1723
spec 89 140 1181
spec 1724 0 1725
spec 1720 436 1726
subst 1717 1710 1696 1727 1715
subst 1701 1710 1703 1716 1728
subst 1701 1703 1662 1709 1729
refl 1697
law 1731
subst 1700 1696 1662 1730 1732
* 742 0
* 20 439
= 1734 1735
spec 1689 140 1690
spec 1736 1307 1737
subst 1661 1697 1663 1733 1738
subst 1661 1663 1657 1695 1739
* 889 439
* 742 1358
= 1742 1734
refl 1741
law 1744
subst 1743 439 1307 1568 1745
subst 1651 470 889 1310 1653
subst 1643 1741 1659 1746 1747
subst 1643 1659 1657 1740 1748
subst 1658 1641 1657 1749 1653
* 1600 67
* 1664 887
= 1752 0
* 0 1704
* 140 1754
* 20 728
* 8 1756
* 436 1757
= 1758 0
* 140 1704
* 0 1760
* 436 1756
* 8 1762
= 1763 62
= 1762 0
* 889 436
spec 1736 436 1737
* 470 436
* 1305 728
= 1769 1291
refl 1768
law 1771
subst 1770 470 889 1310 1772
= 0 1769
* 1305 0
* 436 73
= 1775 1776
spec 1724 8 1725
spec 1777 436 1778
subst 1774 1768 1760 1779 1772
subst 1765 1768 1766 1773 1780
subst 1765 1766 1656 1767 1781
refl 1761
law 1783
subst 1764 1760 1656 1782 1784
* 1702 1704
spec 1707 1704 1708
* 472 1704
* 437 1756
* 0 1756
= 1789 1790
refl 1788
law 1792
subst 1791 472 1702 1713 1793
= 0 1789
spec 1720 1704 1726
subst 1795 1788 1755 1796 1793
subst 1759 1788 1786 1794 1797
subst 1759 1786 1761 1787 1798
subst 1759 1761 1657 1785 1799
* 436 67
* 140 1801
* 728 887
* 436 1803
= 1804 439
= 1803 0
* 0 437
* 728 20
* 8 1808
= 1809 62
spec 1292 8 1293
refl 1807
law 1812
subst 1810 437 1704 1811 1813
* 1307 8
* 1565 0
* 8 959
= 1816 1817
spec 88 436 1671
spec 1818 8 1819
* 439 8
* 1358 20
= 1822 1678
refl 1821
law 1824
subst 1823 439 1307 1568 1825
= 0 1822
* 1464 0
* 1075 62
= 1828 1829
all 1830
spec 89 436 1181
spec 1831 0 1832
spec 1723 8 1833
subst 1827 1821 1801 1834 1825
subst 1806 1821 1815 1826 1835
subst 1806 1815 1807 1820 1836
subst 1806 1807 1754 1814 1837
refl 1802
law 1839
subst 1805 1801 1754 1838 1840
* 1664 0
* 436 959
= 1842 1843
spec 1724 436 1725
spec 1844 67 1845
subst 1753 1802 1755 1841 1846
subst 1753 1755 1657 1800 1847
* 1600 62
* 1664 72
= 1850 1842
refl 1849
law 1852
subst 1851 62 67 1681 1853
* 0 72
= 1639 1855
refl 1638
law 1857
subst 1856 988 1600 1602 1858
subst 1640 1849 1751 1854 1859
subst 1640 1751 1657 1848 1860
subst 1640 1657 1641 1750 1861
subst 1640 1641 1144 1655 1862
* 1144 539
= 1615 1864
imp 1865 92
all 1866
imp 1867 92
* 1129 597
= 62 1869
imp 1870 92
all 1871
imp 1872 92
imp 1873 1628
imp 252 1874
all 1875
imp 1876 92
imp 1868 1877
imp 1878 92
imp 1879 92
imp 1623 1880
imp 1881 92
* 988 539
* 1018 597
= 1884 0
* 1118 159
* 1289 1118
= 1887 0
* 1050 159
* 1058 1118
* 1058 0
= 1890 1891
refl 1889
law 1893
subst 1892 159 1063 1181 1894
* 0 1118
= 1887 1896
refl 1886
law 1898
subst 1897 1118 1050 1181 1899
subst 1888 1889 1139 1895 1900
* 125 1600
* 20 1902
= 0 1887
* 1284 747
* 1287 1284
= 1906 0
* 20 1600
* 125 1908
* 125 1664
* 140 1910
= 1911 0
* 752 1600
* 125 140
* 1914 0
* 125 472
= 1915 1916
* 470 0
* 140 62
= 1918 1919
all 1920
spec 89 20 1181
spec 1921 125 1922
spec 1917 1600 1923
* 539 1600
* 597 1664
= 1926 1676
= 472 1702
spec 69 125 1181
spec 1928 20 1929
refl 1925
law 1931
subst 1927 539 752 1930 1932
= 0 1926
* 597 0
* 140 319
= 1935 1936
all 1720
spec 89 125 1181
spec 1938 20 1939
spec 1937 1600 1940
subst 1934 1925 1909 1941 1932
subst 1912 1925 1913 1933 1942
subst 1912 1913 1903 1924 1943
* 436 747
* 125 1945
* 728 1284
* 140 1947
= 1948 472
= 1947 0
* 20 988
* 125 1018
= 1952 319
refl 1951
law 1954
subst 1953 988 1600 1602 1955
* 742 140
* 125 728
* 1958 0
* 125 959
= 1959 1960
spec 1921 436 1922
spec 1961 140 1962
* 1305 140
* 728 125
* 1965 436
= 1966 1307
spec 1292 20 1293
refl 1964
law 1969
subst 1967 1305 742 1968 1970
= 0 1966
* 1965 0
* 728 319
= 1973 1974
spec 1831 20 1832
spec 1975 140 1976
subst 1972 1964 1945 1977 1970
subst 1950 1964 1957 1971 1978
subst 1950 1957 1951 1963 1979
subst 1950 1951 1908 1956 1980
refl 1946
law 1982
subst 1949 1945 1908 1981 1983
* 1287 0
* 140 959
= 1985 1986
spec 1938 436 1939
spec 1987 747 1988
subst 1907 1946 1909 1984 1989
subst 1907 1909 1903 1944 1990
* 1284 159
* 1287 1118
= 1993 1985
refl 1992
law 1995
subst 1994 159 747 1555 1996
subst 1897 1118 1284 1294 1899
subst 1888 1992 1905 1997 1998
subst 1888 1905 1903 1991 1999
subst 1904 1886 1903 2000 1899
* 1600 752
* 1664 1914
= 2003 0
* 20 1284
* 140 2005
* 125 1287
* 436 2007
= 2008 0
* 140 1284
* 20 2010
* 436 1287
* 125 2012
= 2013 319
= 2012 0
* 1914 436
* 1600 0
* 140 439
= 2017 2018
spec 1938 140 1939
spec 2019 436 2020
* 597 436
* 988 728
= 2023 1291
spec 1308 125 1309
refl 2022
law 2026
subst 2024 597 1914 2025 2027
= 0 2023
* 988 0
* 436 472
= 2030 2031
spec 1724 125 1725
spec 2032 436 2033
subst 2029 2022 2010 2034 2027
subst 2015 2022 2016 2028 2035
subst 2015 2016 1902 2021 2036
refl 2011
law 2038
subst 2014 2010 1902 2037 2039
* 747 1284
* 1284 0
* 125 439
= 2042 2043
spec 1921 140 1922
spec 2044 1284 2045
* 159 1284
* 1118 1287
* 0 1287
= 2048 2049
refl 2047
law 2051
subst 2050 159 747 1555 2052
= 0 2048
* 1118 0
* 436 319
= 2055 2056
spec 1724 20 1725
spec 2057 1284 2058
subst 2054 2047 2006 2059 2052
subst 2009 2047 2041 2053 2060
subst 2009 2041 2011 2046 2061
subst 2009 2011 1903 2040 2062
* 436 752
* 140 2064
* 728 1914
* 436 2066
= 2067 439
= 2066 0
* 20 1118
* 125 1289
= 2071 319
refl 2070
law 2073
subst 2072 1118 1284 1294 2074
* 742 125
spec 1961 125 1962
* 1305 125
* 1965 140
= 2079 1702
refl 2078
law 2081
subst 2080 1305 742 1968 2082
= 0 2079
spec 1975 125 1976
subst 2084 2078 2064 2085 2082
subst 2069 2078 2076 2083 2086
subst 2069 2076 2070 2077 2087
subst 2069 2070 2005 2075 2088
refl 2065
law 2090
subst 2068 2064 2005 2089 2091
spec 1844 752 1845
subst 2004 2065 2006 2092 2093
subst 2004 2006 1903 2063 2094
* 1600 539
* 1664 597
= 2097 1842
refl 2096
law 2099
subst 2098 539 752 1930 2100
* 0 597
= 1884 2102
refl 1883
law 2104
subst 2103 988 1600 1602 2105
subst 1885 2096 2002 2101 2106
subst 1885 2002 1903 2095 2107
subst 1885 1903 1886 2001 2108
subst 1885 1886 1139 1901 2109
= 58 597
imp 2111 92
all 2112
imp 2113 92
= 58 72
imp 2115 92
all 2116
imp 2117 92
imp 806 779
imp 992 2119
all 2120
imp 2121 92
imp 2118 2122
imp 2123 92
imp 2124 92
imp 2114 2125
imp 2126 92
= 58 988
imp 2128 92
all 2129
imp 2130 92
= 58 539
imp 2132 92
all 2133
imp 2134 92
imp 976 779
imp 1022 2136
all 2137
imp 2138 92
imp 2135 2139
imp 2140 92
imp 2141 92
imp 2131 2142
imp 2143 92
* 8 54
* 2145 0
* 8 988
= 2146 2147
imp 2148 92
all 2149
imp 2150 92
* 8 539
= 2146 2152
imp 2153 92
all 2154
imp 2155 92
* 20 1018
= 62 2157
imp 2158 92
all 2159
imp 2160 92
* 20 597
= 62 2162
imp 2163 92
all 2164
imp 2165 92
* 20 54
= 62 2167
imp 2168 92
all 2169
imp 2170 92
imp 2166 2171
imp 2161 2172
all 2173
imp 2174 92
imp 2156 2175
imp 2176 92
imp 2177 92
imp 2151 2178
imp 2179 92
imp 2144 2180
= 73 1018
imp 2182 92
all 2183
imp 2184 92
= 73 597
imp 2186 92
all 2187
imp 2188 92
imp 992 371
imp 1148 2190
all 2191
imp 2192 92
imp 2189 2193
imp 2194 92
imp 2195 92
imp 2185 2196
imp 2197 92
* 8 1018
= 888 2199
imp 2200 92
all 2201
imp 2202 92
* 8 597
= 888 2204
imp 2205 92
all 2206
imp 2207 92
* 20 1144
= 62 2209
imp 2210 92
all 2211
imp 2212 92
= 62 1951
imp 2214 92
all 2215
imp 2216 92
imp 2217 756
imp 2213 2218
all 2219
imp 2220 92
imp 2208 2221
imp 2222 92
imp 2223 92
imp 2203 2224
imp 2225 92
imp 2198 2226
all 2227
= 73 1144
imp 2229 92
all 2230
imp 2231 92
= 62 1129
imp 2233 92
all 2234
imp 2235 92
imp 2236 878
all 2237
imp 2238 92
imp 877 2239
imp 2240 92
imp 2241 92
imp 2232 2242
imp 2243 92
* 8 1144
= 888 2245
imp 2246 92
all 2247
imp 2248 92
* 20 1129
= 62 2250
imp 2251 92
all 2252
imp 2253 92
imp 2254 757
all 2255
imp 2256 92
imp 898 2257
imp 2258 92
imp 2259 92
imp 2249 2260
imp 2261 92
imp 2244 2262
all 2263
all 2264
spec 909 539 1181
spec 2265 62 2266
spec 2228 54 2267
spec 2181 988 2268
imp 1022 769
all 2270
imp 1022 780
all 2272
imp 2273 92
imp 100 2274
imp 2275 92
imp 2276 92
imp 2131 2277
imp 2278 92
imp 2271 2279
spec 790 539 1181
spec 2280 62 2281
mp 995 2282 1577
mp 2127 2269 2283
subst 1882 1883 1139 2110 2284
subst 1637 1638 1144 1863 2285
subst 1596 1597 988 1613 2286
mp 1157 1578 2287
intro 2288
intro 2289
intro 2290
intro 2291
intro 2292
intro 2293
intro 2294
intro 2295
intro 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
gen 2302
gen 2303
gen 2304
gen 2305
gen 2306
gen 2307
gen 2308
mp 1180 1181 2309
= 20 125
= 894 597
= 28 436
imp 2313 92
all 2314
imp 2315 92
+ 436 0
= 2317 20
imp 2318 92
all 2319
imp 2320 92
= 11 728
imp 2322 92
all 2323
imp 2324 92
+ 728 0
= 2326 8
imp 2327 92
all 2328
imp 2329 92
= 0 436
imp 2330 2331
imp 2325 2332
= 0 8
imp 121 2334
imp 217 2335
all 2336
spec 227 0 1181
spec 226 8 2338
= 592 8
imp 2340 92
all 2341
imp 2342 92
imp 2343 92
= 11 125
imp 2345 92
all 2346
imp 2347 92
imp 2344 2348
spec 919 8 1181
spec 2349 0 2350
s 21
+ 2352 0
= 2353 21
imp 2354 92
all 2355
imp 2356 92
spec 194 11 1181
+ 8 181
+ 2359 0
= 2360 21
imp 2361 92
all 2362
imp 2363 92
= 2353 2359
imp 2365 92
all 2366
imp 2367 92
s 938
+ 2369 0
+ 20 275
= 2370 2371
imp 2372 92
all 2373
imp 2374 92
+ 2371 0
= 2376 8
imp 2377 92
all 2378
imp 2379 92
= 2370 8
imp 2381 92
all 2382
imp 2383 92
imp 2380 2384
imp 2375 2385
s 957
+ 2387 0
= 2388 20
imp 2389 92
all 2390
imp 2391 92
= 2388 8
imp 2393 92
all 2394
imp 2395 92
imp 121 2396
imp 2392 2397
all 2398
+ 0 9
spec 138 12 1181
spec 2399 2400 2401
spec 2386 11 2402
+ 12 1
= 2404 2400
spec 2366 1 1181
+ 2352 1
= 2407 0
* 54 8
+ 2409 54
+ 58 2410
= 0 2359
= 2359 0
* 1 8
+ 2414 1
+ 58 2415
+ 51 2410
+ 2416 2417
+ 2415 2410
= 2419 2410
+ 54 1
= 2421 54
+ 948 1
* 54 20
+ 2424 54
+ 2423 2425
= 2426 2425
+ 58 2423
+ 51 2425
+ 2428 2429
+ 58 2425
= 2430 2431
imp 2427 2432
imp 2422 2433
* 1 125
+ 2435 1
* 54 125
+ 2437 54
+ 2436 2438
= 2439 8
+ 58 2436
+ 51 2438
+ 2441 2442
+ 58 8
= 2443 2444
imp 2440 2445
imp 2422 2446
all 2447
= 2421 20
* 1 140
+ 2450 1
* 54 140
+ 2452 54
+ 2451 2453
= 2454 8
+ 58 2451
+ 51 2453
+ 2456 2457
= 2458 348
imp 2455 2459
imp 2449 2460
all 2461
all 2462
* 1 436
+ 2464 1
+ 2465 125
= 2466 8
+ 58 2465
+ 51 125
+ 2468 2469
= 2470 348
imp 2467 2471
imp 2449 2472
all 2473
all 2474
all 2475
+ 58 140
+ 2477 2469
= 2478 348
imp 958 2479
imp 2449 2480
all 2481
all 2482
all 2483
all 2484
+ 54 436
= 2486 20
+ 2477 961
= 2488 348
imp 958 2489
imp 2487 2490
all 2491
all 2492
all 2493
all 2494
all 2495
spec 971 54 1181
spec 2496 1 2497
spec 2485 2415 2498
spec 2476 2410 2499
spec 2463 54 2500
spec 2448 2410 2501
spec 2434 0 2502
spec 3 54 1181
mp 2422 2503 2504
+ 1 54
= 2506 54
+ 51 1
+ 58 54
+ 2508 2509
= 2510 2509
imp 2507 2511
imp 2507 2512
= 2506 8
= 2510 2444
imp 2514 2515
imp 2507 2516
all 2517
= 2506 20
= 2510 348
imp 2514 2520
imp 2519 2521
all 2522
all 2523
+ 1 125
= 2525 8
+ 58 125
+ 2508 2527
= 2528 348
imp 2526 2529
imp 2519 2530
all 2531
all 2532
all 2533
+ 51 140
+ 2535 2527
= 2536 348
imp 958 2537
imp 2519 2538
all 2539
all 2540
all 2541
all 2542
+ 1 436
= 2544 20
+ 2535 961
= 2546 348
imp 958 2547
imp 2545 2548
all 2549
all 2550
all 2551
all 2552
all 2553
spec 971 1 1181
spec 2554 54 2555
spec 2543 1 2556
spec 2534 54 2557
spec 2524 54 2558
spec 2518 54 2559
spec 2513 8 2560
spec 6 54 1181
mp 2507 2561 2562
mp 2507 2563 2562
mp 2420 2505 2564
= 9 2417
= 0 2416
+ 2409 2423
= 8 2568
= 181 0
+ 2568 0
= 2359 2571
imp 2570 2572
imp 2569 2573
= 275 0
= 2371 11
imp 2575 2576
imp 40 2577
all 2578
spec 944 0 1181
spec 943 9 2580
spec 2579 2416 2581
spec 2574 2417 2582
= 0 2568
= 2568 0
add0 0
law 2586
+ 0 2415
+ 8 2423
= 2589 11
= 2423 0
+ 1 1
add0 1
law 2593
= 2423 2
spec 52 8 1181
refl 2415
law 2597
subst 2595 2414 1 2596 2598
subst 2591 2592 1 2594 2599
refl 2588
law 2601
subst 2590 2415 1 2600 2602
+ 0 2423
= 2568 2604
spec 59 0 1181
refl 2416
law 2607
subst 2605 58 0 2606 2608
subst 2585 2588 2 2603 2609
subst 2585 2 0 2587 2610
subst 2584 2416 0 2611 2608
mp 2567 2583 2612
+ 54 8
+ 54 20
= 2615 0
+ 2414 54
+ 51 2617
+ 2409 1
+ 51 2619
+ 2618 2620
+ 2617 2619
= 2622 2410
= 2592 1
+ 948 54
+ 2424 1
+ 2625 2626
= 2627 2425
+ 51 2625
+ 51 2626
+ 2629 2630
= 2631 2429
imp 2628 2632
imp 2624 2633
+ 2435 54
+ 2437 1
+ 2635 2636
= 2637 8
+ 51 2635
+ 51 2636
+ 2639 2640
+ 51 8
= 2641 2642
imp 2638 2643
imp 2624 2644
all 2645
= 2592 20
+ 2450 54
+ 2452 1
+ 2648 2649
= 2650 8
+ 51 2648
+ 51 2649
+ 2652 2653
= 2654 348
imp 2651 2655
imp 2647 2656
all 2657
all 2658
+ 2464 54
+ 2660 125
= 2661 8
+ 51 2660
+ 2663 2469
= 2664 348
imp 2662 2665
imp 2647 2666
all 2667
all 2668
all 2669
+ 2535 2469
= 2671 348
imp 958 2672
imp 2647 2673
all 2674
all 2675
all 2676
all 2677
spec 2554 1 2555
spec 2678 2617 2679
spec 2670 2619 2680
spec 2659 1 2681
spec 2646 2410 2682
spec 2634 0 2683
spec 3 1 1181
mp 2624 2684 2685
+ 51 54
+ 58 1
+ 2687 2688
= 2689 2509
imp 2422 2690
imp 2507 2691
= 2421 8
= 2689 2444
imp 2693 2694
imp 2507 2695
all 2696
= 2689 348
imp 2693 2698
imp 2519 2699
all 2700
all 2701
+ 54 125
= 2703 8
+ 2687 2527
= 2705 348
imp 2704 2706
imp 2519 2707
all 2708
all 2709
all 2710
spec 2543 54 2556
spec 2711 1 2712
spec 2702 54 2713
spec 2697 54 2714
spec 2692 8 2715
mp 2507 2716 2562
mp 2422 2717 2504
mp 2623 2686 2718
= 8 2620
= 54 2618
+ 2414 2625
= 54 2722
+ 2722 0
= 2615 2724
imp 613 2725
imp 2723 2726
= 54 8
= 125 0
= 2703 11
imp 2729 2730
imp 2728 2731
all 2732
= 2615 11
imp 613 2734
imp 2728 2735
all 2736
all 2737
spec 944 54 1181
spec 2738 8 2739
spec 2733 2618 2740
spec 2727 2620 2741
= 54 2617
= 54 0
+ 2414 0
= 54 2745
imp 2744 2746
spec 953 0 1181
spec 952 54 2748
spec 2747 2617 2749
= 54 54
= 54 949
imp 2744 2752
+ 2435 0
= 8 2754
imp 117 2755
all 2756
spec 953 8 1181
spec 2757 54 2758
spec 2753 54 2759
refl 54
law 2761
mp 2751 2760 2762
mp 2743 2750 2763
mp 2721 2742 2764
+ 2414 2626
= 0 2766
= 2766 0
+ 1 8
spec 6 8 1181
+ 1 2619
+ 1 2626
= 2772 5
= 2626 0
+ 8 1
add0 8
law 2776
= 2626 2
spec 59 8 1181
refl 2619
law 2780
subst 2778 2409 8 2779 2781
subst 2774 2775 8 2777 2782
refl 2771
law 2784
subst 2773 2619 8 2783 2785
+ 0 2626
= 2766 2787
spec 52 0 1181
refl 2620
law 2790
subst 2788 51 1 2789 2791
subst 2768 2771 2769 2786 2792
subst 2768 2769 8 2770 2793
subst 2767 2620 8 2794 2791
mp 2720 2765 2795
subst 2616 2621 2417 2719 2796
spec 946 8 1181
subst 2570 2614 2417 2797 2798
mp 2566 2613 2799
subst 2413 2418 2411 2565 2800
refl 2400
law 2802
subst 2412 2400 2411 2801 2803
+ 51 2415
+ 2411 2805
+ 2410 2415
= 2807 2410
+ 2425 2423
= 2809 2425
+ 51 2423
+ 2431 2811
= 2812 2431
imp 2810 2813
imp 2422 2814
+ 2438 2436
= 2816 8
+ 58 2438
+ 51 2436
+ 2818 2819
= 2820 2444
imp 2817 2821
imp 2422 2822
all 2823
+ 2453 2451
= 2825 8
+ 58 2453
+ 51 2451
+ 2827 2828
= 2829 348
imp 2826 2830
imp 2449 2831
all 2832
all 2833
* 54 436
+ 2835 54
+ 2836 125
= 2837 8
+ 58 2836
+ 2839 2469
= 2840 348
imp 2838 2841
imp 2449 2842
all 2843
all 2844
all 2845
spec 2485 2410 2498
spec 2846 2415 2847
spec 2834 54 2848
spec 2824 2410 2849
spec 2815 0 2850
mp 2422 2851 2504
+ 2509 2508
= 2853 2509
imp 2422 2854
imp 2422 2855
= 2853 2444
imp 2693 2857
imp 2422 2858
all 2859
= 2853 348
imp 2693 2861
imp 2449 2862
all 2863
all 2864
+ 2509 2469
= 2866 348
imp 2704 2867
imp 2449 2868
all 2869
all 2870
all 2871
spec 2485 54 2498
spec 2872 1 2873
spec 2865 54 2874
spec 2860 54 2875
spec 2856 8 2876
mp 2422 2877 2504
mp 2422 2878 2504
mp 2808 2852 2879
= 1 2805
= 12 2411
+ 2409 2425
= 2352 2883
= 1 0
+ 2883 0
= 2407 2886
imp 2885 2887
imp 2884 2888
= 2369 8
+ 2369 1
= 2891 11
imp 2885 2892
imp 2890 2893
all 2894
= 2387 8
+ 2387 20
= 2897 11
imp 613 2898
imp 2896 2899
all 2900
all 2901
spec 944 12 1181
spec 2902 1 2903
spec 2895 2411 2904
spec 2889 2805 2905
= 2352 0
+ 54 11
+ 54 21
= 2909 0
+ 58 2619
+ 2618 2911
+ 58 2626
+ 2629 2913
= 2914 2431
imp 2628 2915
imp 2507 2916
+ 58 2636
+ 2639 2918
= 2919 2444
imp 2638 2920
imp 2507 2921
all 2922
+ 58 2649
+ 2652 2924
= 2925 348
imp 2651 2926
imp 2519 2927
all 2928
all 2929
+ 2663 2527
= 2931 348
imp 2662 2932
imp 2519 2933
all 2934
all 2935
all 2936
spec 2543 2617 2556
spec 2937 2619 2938
spec 2930 54 2939
spec 2923 2410 2940
spec 2917 0 2941
mp 2507 2942 2562
mp 2623 2943 2718
= 11 2911
= 21 0
= 2909 2724
imp 2946 2947
imp 2723 2948
= 938 0
+ 54 938
= 2951 11
imp 2950 2952
imp 2728 2953
all 2954
spec 2738 11 2739
spec 2955 2618 2956
spec 2949 2911 2957
mp 2721 2958 2764
+ 2620 2416
+ 2619 2415
= 2961 2619
+ 2626 2423
= 2963 2626
+ 2630 2428
= 2965 2913
imp 2964 2966
imp 2507 2967
+ 2636 2436
= 2969 8
+ 2640 2441
= 2971 2444
imp 2970 2972
imp 2507 2973
all 2974
+ 2649 2451
= 2976 8
+ 2653 2456
= 2978 348
imp 2977 2979
imp 2519 2980
all 2981
all 2982
+ 2835 1
+ 2984 125
= 2985 8
+ 51 2984
+ 2987 2527
= 2988 348
imp 2986 2989
imp 2519 2990
all 2991
all 2992
all 2993
spec 2543 2619 2556
spec 2994 2415 2995
spec 2983 54 2996
spec 2975 2619 2997
spec 2968 0 2998
mp 2507 2999 2562
+ 2688 2508
= 3001 2688
imp 2624 3002
imp 2422 3003
= 2592 8
= 3001 2444
imp 3005 3006
imp 2422 3007
all 3008
= 3001 348
imp 3005 3010
imp 2449 3011
all 3012
all 3013
+ 2688 2469
= 3015 348
imp 2526 3016
imp 2449 3017
all 3018
all 3019
all 3020
spec 2485 1 2498
spec 3021 1 3022
spec 3014 54 3023
spec 3009 1 3024
spec 3004 8 3025
mp 2422 3026 2504
mp 2624 3027 2685
mp 2962 3000 3028
= 20 2766
+ 2766 0
= 21 3031
imp 117 3032
imp 3030 3033
= 140 8
= 146 11
imp 613 3036
imp 3035 3037
all 3038
all 3039
spec 944 8 1181
spec 3040 0 3041
spec 942 2620 3042
spec 3034 2416 3043
mp 2720 3044 2795
mp 2567 3045 2612
subst 2946 2960 2911 3029 3046
mp 2945 2959 3047
subst 2910 2912 2411 2944 3048
spec 946 11 1181
subst 2907 2908 2411 3049 3050
mp 2882 2906 3051
= 1 2415
= 1 2745
imp 2885 3054
spec 952 1 2748
spec 3055 2415 3056
= 1 1
= 1 949
imp 2885 3059
spec 2757 1 2758
spec 3060 1 3061
refl 1
law 3063
mp 3058 3062 3064
mp 3053 3057 3065
mp 2881 3052 3066
subst 2408 2806 2411 2880 3067
subst 2408 2411 2400 2804 3068
mp 2405 2406 3069
intro 3070
mp 2368 2403 3071
= 2376 148
imp 3073 92
all 3074
imp 3075 92
imp 2343 3076
imp 690 3077
= 126 140
imp 3079 92
all 3080
imp 3081 92
+ 938 0
+ 140 8
= 3083 3084
imp 3085 92
all 3086
imp 3087 92
imp 121 3088
imp 3082 3089
all 3090
spec 157 0 1181
spec 156 8 3092
spec 3091 9 3093
spec 3078 0 3094
mp 217 3095 1181
mp 199 3096 1181
mp 2364 3072 3097
mp 2357 2358 3098
intro 3099
mp 917 2351 3100
mp 217 2339 3101
imp 347 92
spec 919 0 1181
spec 918 8 3104
+ 8 20
s 3106
+ 3107 0
= 3108 3106
imp 3109 92
all 3110
imp 3111 92
spec 194 16 1181
+ 20 9
+ 3114 0
= 3115 3106
imp 3116 92
all 3117
imp 3118 92
= 3108 3114
imp 3120 92
all 3121
imp 3122 92
+ 20 125
s 3124
+ 3125 0
+ 125 181
= 3126 3127
imp 3128 92
all 3129
imp 3130 92
+ 3127 0
= 3132 8
imp 3133 92
all 3134
imp 3135 92
= 3126 8
imp 3137 92
all 3138
imp 3139 92
imp 3136 3140
imp 3131 3141
+ 125 140
s 3143
+ 3144 0
= 3145 20
imp 3146 92
all 3147
imp 3148 92
= 3145 8
imp 3150 92
all 3151
imp 3152 92
imp 121 3153
imp 3149 3154
all 3155
+ 8 206
s 16
spec 138 3158 1181
spec 3156 3157 3159
spec 3142 16 3160
+ 3158 1
= 3162 3157
spec 3121 1 1181
+ 3107 1
= 3165 0
= 0 3114
= 3114 0
+ 58 2617
+ 2620 3169
+ 2619 2617
= 3171 2410
+ 2626 2625
= 3173 2425
+ 58 2625
+ 2630 3175
= 3176 2431
imp 3174 3177
imp 2507 3178
+ 2636 2635
= 3180 8
+ 58 2635
+ 2640 3182
= 3183 2444
imp 3181 3184
imp 2507 3185
all 3186
+ 2649 2648
= 3188 8
+ 58 2648
+ 2653 3190
= 3191 348
imp 3189 3192
imp 2519 3193
all 3194
all 3195
spec 2994 2617 2995
spec 3196 54 3197
spec 3187 2410 3198
spec 3179 0 3199
mp 2507 3200 2562
+ 2688 2687
= 3202 2509
imp 2507 3203
imp 2422 3204
= 3202 2444
imp 2514 3206
imp 2422 3207
all 3208
= 3202 348
imp 2514 3210
imp 2449 3211
all 3212
all 3213
spec 3021 54 3022
spec 3214 54 3215
spec 3209 54 3216
spec 3205 8 3217
mp 2422 3218 2504
mp 2507 3219 2562
mp 3172 3201 3220
= 206 3169
= 9 0
= 3114 3031
imp 3223 3224
imp 3030 3225
= 3127 11
imp 2570 3227
imp 612 3228
all 3229
spec 3040 206 3041
spec 3230 2620 3231
spec 3226 3169 3232
mp 2720 3233 2795
= 2614 0
+ 2618 2416
+ 2617 2415
= 3237 2617
+ 2625 2423
= 3239 2625
+ 2629 2428
= 3241 3175
imp 3240 3242
imp 2507 3243
+ 2635 2436
= 3245 8
+ 2639 2441
= 3247 2444
imp 3246 3248
imp 2507 3249
all 3250
+ 2648 2451
= 3252 8
+ 2652 2456
= 3254 348
imp 3253 3255
imp 2519 3256
all 3257
all 3258
spec 2937 2415 2938
spec 3259 54 3260
spec 3251 2617 3261
spec 3244 0 3262
mp 2507 3263 2562
+ 2687 2508
= 3265 2687
imp 2422 3266
imp 2624 3267
= 3265 2642
imp 2693 3269
imp 2624 3270
all 3271
= 3265 348
imp 2693 3273
imp 2647 3274
all 3275
all 3276
+ 2687 2469
= 3278 348
imp 2704 3279
imp 2647 3280
all 3281
all 3282
all 3283
spec 2678 54 2679
spec 3284 1 3285
spec 3277 1 3286
spec 3272 54 3287
spec 3268 8 3288
mp 2624 3289 2685
mp 2422 3290 2504
mp 3238 3264 3291
= 2614 2724
imp 117 3293
imp 2723 3294
spec 2738 0 2739
spec 2737 2618 3296
spec 3295 2416 3297
mp 2721 3298 2764
mp 2567 3299 2612
subst 3235 3236 3169 3292 3300
spec 946 0 1181
subst 3223 263 3169 3301 3302
mp 3222 3234 3303
subst 3168 3170 2411 3221 3304
refl 3157
law 3306
subst 3167 3157 2411 3305 3307
= 3158 2411
= 3107 2883
= 3165 2886
imp 2885 3311
imp 3310 3312
= 3125 8
+ 3125 1
= 3315 11
imp 2885 3316
imp 3314 3317
all 3318
= 3144 8
+ 3144 20
= 3321 11
imp 613 3322
imp 3320 3323
all 3324
all 3325
spec 944 3158 1181
spec 3326 1 3327
spec 3319 2411 3328
spec 3313 2805 3329
= 3107 0
+ 54 16
+ 54 3106
= 3333 0
= 16 2911
= 3106 0
= 3333 2724
imp 3336 3337
imp 2723 3338
= 3124 0
+ 54 3124
= 3341 11
imp 3340 3342
imp 2728 3343
all 3344
spec 2738 16 2739
spec 3345 2618 3346
spec 3339 2911 3347
mp 2721 3348 2764
+ 2416 2620
+ 2415 2619
= 3351 2619
+ 2423 2626
= 3353 2626
+ 2428 2630
= 3355 2913
imp 3354 3356
imp 2422 3357
+ 2436 2636
= 3359 8
+ 2441 2640
= 3361 2444
imp 3360 3362
imp 2422 3363
all 3364
+ 2451 2649
= 3366 8
+ 2456 2653
= 3368 348
imp 3367 3369
imp 2449 3370
all 3371
all 3372
spec 2476 2619 2499
spec 3373 54 3374
spec 3365 2619 3375
spec 3358 0 3376
mp 2422 3377 2504
+ 2508 2688
= 3379 2688
imp 2624 3380
imp 2507 3381
= 3379 2444
imp 3005 3383
imp 2507 3384
all 3385
= 3379 348
imp 3005 3387
imp 2519 3388
all 3389
all 3390
spec 2534 1 2557
spec 3391 54 3392
spec 3386 1 3393
spec 3382 8 3394
mp 2507 3395 2562
mp 2624 3396 2685
mp 3352 3378 3397
= 3106 2571
imp 613 3399
imp 2569 3400
= 3124 11
imp 2729 3402
imp 40 3403
all 3404
spec 943 8 2580
spec 3405 2416 3406
spec 3401 2620 3407
mp 2567 3408 2612
mp 2720 3409 2795
subst 3336 3350 2911 3398 3410
mp 3335 3349 3411
subst 3334 2912 2411 2944 3412
spec 946 16 1181
subst 3331 3332 2411 3413 3414
mp 3309 3330 3415
mp 2881 3416 3066
subst 3166 2806 2411 2880 3417
subst 3166 2411 3157 3308 3418
mp 3163 3164 3419
intro 3420
mp 3123 3161 3421
= 3132 21
imp 3423 92
all 3424
imp 3425 92
imp 199 3426
imp 130 3427
= 2317 125
imp 3429 92
all 3430
imp 3431 92
+ 436 20
+ 3433 0
= 3434 148
imp 3435 92
all 3436
imp 3437 92
imp 121 3438
imp 3432 3439
all 3440
all 3441
spec 157 8 1181
spec 3442 0 3443
spec 155 206 3444
spec 3428 8 3445
mp 121 3446 1181
mp 347 3447 1181
mp 3119 3422 3448
mp 3112 3113 3449
intro 3450
mp 3103 3105 3451
mp 121 3102 3452
intro 3453
intro 3454
gen 3455
gen 3456
spec 2337 140 3457
spec 2333 8 3458
mp 2316 3459 1181
mp 2321 3460 1181
intro 3461
= 182 436
imp 3463 92
all 3464
imp 3465 92
imp 3466 92
spec 2349 140 2350
s 747
+ 3469 0
= 3470 988
imp 3471 92
all 3472
imp 3473 92
= 0 988
= 10 1018
imp 3476 92
all 3477
imp 3478 92
imp 3479 92
imp 3475 3480
imp 2334 3103
all 3482
imp 613 134
spec 123 8 1181
spec 3484 0 3485
refl 0
law 3487
subst 2334 0 8 1181 3488
mp 117 3486 3489
mp 121 3446 3490
mp 347 3491 1181
mp 3119 3422 3492
mp 3112 3113 3493
intro 3494
intro 3495
gen 3496
gen 3497
spec 3483 597 3498
spec 3481 894 3499
mp 2312 3500 1181
mp 3474 3501 1181
intro 3502
= 141 140
imp 3504 92
all 3505
imp 3506 92
= 592 728
imp 3508 92
all 3509
imp 3510 92
= 2317 8
imp 3512 92
all 3513
imp 3514 92
s 1284
+ 3516 0
= 3517 1358
imp 3518 92
all 3519
imp 3520 92
imp 3515 3521
imp 1117 3522
imp 3511 3523
= 571 1075
imp 3525 92
all 3526
imp 3527 92
= 926 1464
imp 3529 92
all 3530
imp 3531 92
imp 121 3532
imp 343 3533
imp 3528 3534
all 3535
+ 572 0
= 3537 125
imp 3538 92
all 3539
imp 3540 92
s 1305
+ 3542 0
= 3543 161
imp 3544 92
all 3545
imp 3546 92
imp 121 3547
imp 343 3548
imp 3541 3549
all 3550
all 3551
spec 936 8 1181
spec 3552 140 3553
spec 3536 125 3554
spec 3524 125 3555
mp 3466 3556 1181
mp 656 3557 1181
spec 110 125 1181
mp 3507 3558 3559
mp 3474 3503 3560
intro 3561
mp 3467 3468 3562
mp 2321 3462 3563
intro 3564
= 3537 20
imp 3566 92
all 3567
imp 3568 92
imp 3569 92
s 728
+ 3571 0
= 3572 8
imp 3573 92
all 3574
imp 3575 92
imp 3576 92
imp 3577 2325
spec 919 140 1181
spec 3578 8 3579
s 988
+ 3581 0
= 3582 747
imp 3583 92
all 3584
imp 3585 92
s 1018
+ 3587 0
= 3588 8
imp 3589 92
all 3590
imp 3591 92
imp 3592 92
imp 3475 3593
imp 2334 917
all 3595
spec 123 0 1181
spec 122 8 3597
mp 2334 3598 1181
mp 217 3095 3599
mp 199 3600 1181
mp 2364 3072 3601
mp 2357 2358 3602
intro 3603
intro 3604
gen 3605
gen 3606
spec 3596 597 3607
spec 3594 894 3608
mp 2312 3609 1181
mp 3586 3610 1181
intro 3611
= 3572 125
imp 3613 92
all 3614
imp 3615 92
= 3588 161
imp 3617 92
all 3618
imp 3619 92
imp 3515 3620
imp 1117 3621
imp 3616 3622
s 1075
+ 3624 0
= 3625 140
imp 3626 92
all 3627
imp 3628 92
* 1075 20
s 3630
+ 3631 0
= 3632 470
imp 3633 92
all 3634
imp 3635 92
imp 121 3636
imp 343 3637
imp 3629 3638
all 3639
s 1063
+ 3641 0
= 3642 125
imp 3643 92
all 3644
imp 3645 92
* 1063 20
s 3647
+ 3648 0
= 3649 161
imp 3650 92
all 3651
imp 3652 92
imp 121 3653
imp 343 3654
imp 3646 3655
all 3656
all 3657
spec 936 140 1181
spec 3658 8 3659
spec 3640 125 3660
spec 3623 125 3661
mp 3569 3662 1181
mp 656 3663 1181
mp 3507 3664 3559
mp 3586 3612 3665
intro 3666
mp 3570 3580 3667
mp 2316 3565 3668
intro 3669
= 747 0
= 159 0
= 159 1678
refl 20
law 3674
subst 313 20 125 1181 3675
refl 161
law 3677
subst 3673 125 20 3676 3678
subst 3672 72 597 1181 3679
= 0 159
spec 1928 8 1929
subst 3681 161 894 3682 3678
subst 3671 161 597 3680 3683
mp 2312 3670 3684
mp 1032 1181 3685
* 0 125
= 3687 2437
= 11 54
imp 3689 92
all 3690
imp 3691 92
imp 267 768
imp 3692 3693
spec 226 54 2338
s 54
+ 3696 0
= 3697 8
imp 3698 92
all 3699
imp 3700 92
imp 3701 92
imp 3702 3692
spec 919 54 1181
spec 3703 0 3704
s 2614
+ 3706 0
= 3707 2614
imp 3708 92
all 3709
imp 3710 92
spec 194 263 1181
+ 8 3696
+ 3713 0
= 3714 2614
imp 3715 92
all 3716
imp 3717 92
= 3707 3713
imp 3719 92
all 3720
imp 3721 92
s 2615
+ 3723 0
+ 20 3696
= 3724 3725
imp 3726 92
all 3727
imp 3728 92
+ 3725 0
= 3730 8
imp 3731 92
all 3732
imp 3733 92
= 3724 8
imp 3735 92
all 3736
imp 3737 92
imp 3734 3738
imp 3729 3739
s 2703
+ 3741 0
= 3742 20
imp 3743 92
all 3744
imp 3745 92
= 3742 8
imp 3747 92
all 3748
imp 3749 92
imp 121 3750
imp 3746 3751
all 3752
+ 0 3696
s 263
spec 138 3755 1181
spec 3753 3754 3756
spec 3740 263 3757
+ 3755 1
= 3759 3754
spec 3720 1 1181
+ 3706 1
= 3762 0
+ 58 3696
= 0 3713
= 3713 0
+ 51 3696
+ 2688 3767
+ 1 3696
= 3769 3696
= 3768 3764
imp 3770 3771
imp 2422 3772
= 3769 8
= 3768 2444
imp 3774 3775
imp 2422 3776
all 3777
= 3768 348
imp 3774 3779
imp 2449 3780
all 3781
all 3782
spec 3021 3696 3022
spec 3783 54 3784
spec 3778 3696 3785
spec 3773 0 3786
mp 2422 3787 2504
spec 6 3696 1181
mp 3770 3788 3789
= 3696 3767
= 0 2688
= 8 2619
= 3696 0
+ 2619 0
= 3713 3795
imp 3794 3796
imp 3793 3797
= 3725 11
imp 3794 3799
imp 40 3800
all 3801
spec 943 3696 2580
spec 3802 2688 3803
spec 3798 3767 3804
= 0 2619
= 2619 0
= 2619 2
refl 2688
law 3809
subst 3808 58 0 2606 3810
subst 3807 2 0 2587 3811
subst 3806 2688 0 3812 3810
mp 3792 3805 3813
+ 54 54
= 3815 0
+ 2687 2687
= 3815 3696
= 3817 3767
imp 3818 3819
imp 2624 3820
= 3815 8
= 3817 2642
imp 3822 3823
imp 2624 3824
all 3825
= 3817 348
imp 3822 3827
imp 2647 3828
all 3829
all 3830
spec 3284 54 3285
spec 3831 1 3832
spec 3826 3696 3833
spec 3821 0 3834
mp 2624 3835 2685
s 2421
= 3837 206
refl 3837
law 3839
subst 3838 2421 54 2504 3840
addS 54 1
law 3842
subst 3816 3837 3696 3841 3843
mp 3818 3836 3844
= 54 2687
+ 2617 0
= 3815 3847
imp 2744 3848
imp 2743 3849
= 3815 11
imp 2744 3851
imp 2728 3852
all 3853
spec 2738 54 2739
spec 3854 2687 3855
spec 3850 2687 3856
spec 2747 54 2749
mp 2751 3858 2762
mp 3846 3857 3859
mp 3846 3860 3859
subst 3816 3817 3767 3845 3861
spec 946 54 1181
subst 3794 3815 3767 3862 3863
mp 3791 3814 3864
subst 3766 3768 3764 3790 3865
refl 3754
law 3867
subst 3765 3754 3764 3866 3868
+ 3764 2508
+ 3696 1
= 3871 3696
= 3870 3764
imp 3872 3873
imp 2422 3874
= 3871 8
= 3870 2444
imp 3876 3877
imp 2422 3878
all 3879
= 3870 348
imp 3876 3881
imp 2449 3882
all 3883
all 3884
+ 3696 125
= 3886 8
+ 3764 2469
= 3888 348
imp 3887 3889
imp 2449 3890
all 3891
all 3892
all 3893
spec 2485 3696 2498
spec 3894 1 3895
spec 3885 54 3896
spec 3880 3696 3897
spec 3875 0 3898
mp 2422 3899 2504
spec 3 3696 1181
mp 3872 3900 3901
= 1 2508
= 3755 3764
+ 2409 3696
= 3706 3905
+ 3905 0
= 3762 3907
imp 2885 3908
imp 3906 3909
= 3723 8
+ 3723 1
= 3912 11
imp 2885 3913
imp 3911 3914
all 3915
= 3741 8
+ 3741 20
= 3918 11
imp 613 3919
imp 3917 3920
all 3921
all 3922
spec 944 3755 1181
spec 3923 1 3924
spec 3916 3764 3925
spec 3910 2508 3926
= 3706 0
+ 54 263
+ 54 2614
= 3930 0
+ 2687 2509
= 3932 3764
imp 3818 3933
imp 2507 3934
= 3932 2444
imp 3822 3936
imp 2507 3937
all 3938
= 3932 348
imp 3822 3940
imp 2519 3941
all 3942
all 3943
spec 2711 54 2712
spec 3944 54 3945
spec 3939 3696 3946
spec 3935 0 3947
mp 2507 3948 2562
mp 3818 3949 3844
= 263 2509
= 3930 3847
imp 3235 3952
imp 2743 3953
+ 54 2615
= 3955 11
imp 2616 3956
imp 2728 3957
all 3958
spec 2738 263 2739
spec 3959 2687 3960
spec 3954 2509 3961
mp 3846 3962 3859
spec 2692 0 2715
mp 2507 3964 2562
mp 2422 3965 2504
= 2614 3847
imp 117 3967
imp 2743 3968
spec 2737 2687 3296
spec 3969 2688 3970
mp 3846 3971 3859
mp 3792 3972 3813
subst 3235 2689 2509 3966 3973
mp 3951 3963 3974
subst 3931 3932 3764 3950 3975
spec 946 263 1181
subst 3928 3929 3764 3976 3977
mp 3904 3927 3978
spec 3055 1 3056
mp 3058 3980 3064
mp 3903 3979 3981
subst 3763 3870 3764 3902 3982
subst 3763 3764 3754 3869 3983
mp 3760 3761 3984
intro 3985
mp 3722 3758 3986
= 28 54
imp 3988 92
all 3989
imp 3990 92
= 3730 2614
imp 3992 92
all 3993
imp 3994 92
imp 3701 3995
imp 3991 3996
= 126 54
imp 3998 92
all 3999
imp 4000 92
= 3083 2614
imp 4002 92
all 4003
imp 4004 92
imp 121 4005
imp 4001 4006
all 4007
spec 156 54 3092
spec 4008 3696 4009
spec 3997 0 4010
mp 3692 4011 1181
mp 3701 4012 1181
mp 3718 3987 4013
mp 3711 3712 4014
intro 4015
mp 3702 3705 4016
mp 3692 3695 4017
= 10 54
imp 4019 92
all 4020
imp 4021 92
imp 4022 92
spec 918 54 3104
+ 8 54
s 4025
+ 4026 0
= 4027 4025
imp 4028 92
all 4029
imp 4030 92
+ 0 54
spec 194 4032 1181
+ 54 9
+ 4034 0
= 4035 4025
imp 4036 92
all 4037
imp 4038 92
= 4027 4034
imp 4040 92
all 4041
imp 4042 92
+ 20 54
s 4044
+ 4045 0
+ 54 181
= 4046 4047
imp 4048 92
all 4049
imp 4050 92
+ 4047 0
= 4052 8
imp 4053 92
all 4054
imp 4055 92
= 4046 8
imp 4057 92
all 4058
imp 4059 92
imp 4056 4060
imp 4051 4061
+ 125 54
s 4063
+ 4064 0
= 4065 20
imp 4066 92
all 4067
imp 4068 92
= 4065 8
imp 4070 92
all 4071
imp 4072 92
imp 121 4073
imp 4069 4074
all 4075
+ 54 206
s 4032
spec 138 4078 1181
spec 4076 4077 4079
spec 4062 4032 4080
+ 4078 1
= 4082 4077
spec 4041 1 1181
+ 4026 1
= 4085 0
= 0 4034
= 4034 0
= 206 2509
= 4034 3847
imp 3223 4090
imp 2743 4091
= 4047 11
imp 2570 4093
imp 2728 4094
all 4095
spec 2738 206 2739
spec 4096 2687 4097
spec 4092 2509 4098
mp 3846 4099 3859
subst 3223 263 2509 3974 3302
mp 4089 4100 4101
subst 4088 3932 3764 3950 4102
refl 4077
law 4104
subst 4087 4077 3764 4103 4105
= 4078 3764
= 4026 3905
= 4085 3907
imp 2885 4109
imp 4108 4110
= 4045 8
+ 4045 1
= 4113 11
imp 2885 4114
imp 4112 4115
all 4116
= 4064 8
+ 4064 20
= 4119 11
imp 613 4120
imp 4118 4121
all 4122
all 4123
spec 944 4078 1181
spec 4124 1 4125
spec 4117 3764 4126
spec 4111 2508 4127
= 4026 0
+ 54 4032
+ 54 4025
= 4131 0
= 4032 2509
= 4025 0
= 4131 3847
imp 4134 4135
imp 2743 4136
= 4044 0
+ 54 4044
= 4139 11
imp 4138 4140
imp 2728 4141
all 4142
spec 2738 4032 2739
spec 4143 2687 4144
spec 4137 2509 4145
mp 3846 4146 3859
spec 3205 0 3217
mp 2422 4148 2504
mp 2507 4149 2562
= 4025 3795
imp 2744 4151
imp 3793 4152
= 4044 11
imp 2744 4154
imp 40 4155
all 4156
spec 943 54 2580
spec 4157 2688 4158
spec 4153 2687 4159
mp 3792 4160 3813
mp 3846 4161 3859
subst 4134 3202 2509 4150 4162
mp 4133 4147 4163
subst 4132 3932 3764 3950 4164
spec 946 4032 1181
subst 4129 4130 3764 4165 4166
mp 4107 4128 4167
mp 3903 4168 3981
subst 4086 3870 3764 3902 4169
subst 4086 3764 4077 4106 4170
mp 4083 4084 4171
intro 4172
mp 4043 4081 4173
= 4052 21
imp 4175 92
all 4176
imp 4177 92
imp 199 4178
imp 343 4179
+ 2615 0
= 4181 148
imp 4182 92
all 4183
imp 4184 92
imp 121 4185
imp 318 4186
all 4187
all 4188
spec 157 54 1181
spec 4189 0 4190
spec 4188 206 4191
spec 4180 54 4192
mp 267 4193 1181
mp 4022 4194 1181
mp 4039 4174 4195
mp 4031 4033 4196
intro 4197
mp 4023 4024 4198
mp 267 4018 4199
intro 4200
intro 4201
gen 4202
spec 3694 0 4203
mp 3692 4204 1181
mp 267 4205 1181
intro 4206
s 889
+ 4208 0
= 4209 2452
imp 4210 92
all 4211
imp 4212 92
= 0 2452
= 10 2835
imp 4215 92
all 4216
imp 4217 92
imp 4218 92
imp 4214 4219
spec 3483 2437 3498
spec 4220 3687 4221
mp 3688 4222 1181
mp 4213 4223 1181
intro 4224
= 182 54
imp 4226 92
all 4227
imp 4228 92
s 742
+ 4230 0
= 4231 2409
imp 4232 92
all 4233
imp 4234 92
imp 3515 4235
imp 1117 4236
imp 4229 4237
= 592 54
imp 4239 92
all 4240
imp 4241 92
s 539
+ 4243 0
= 4244 2409
imp 4245 92
all 4246
imp 4247 92
imp 121 4248
imp 343 4249
imp 4242 4250
all 4251
spec 936 0 1181
spec 935 54 4253
spec 4252 125 4254
spec 4238 125 4255
mp 4022 4256 1181
mp 656 4257 1181
mp 3507 4258 3559
mp 4213 4225 4259
intro 4260
mp 4023 4024 4261
mp 267 4207 4262
intro 4263
s 2452
+ 4265 0
= 4266 889
imp 4267 92
all 4268
imp 4269 92
s 2835
+ 4271 0
= 4272 8
imp 4273 92
all 4274
imp 4275 92
imp 4276 92
imp 4214 4277
spec 3596 2437 3607
spec 4278 3687 4279
mp 3688 4280 1181
mp 4270 4281 1181
intro 4282
= 3697 20
imp 4284 92
all 4285
imp 4286 92
= 4272 72
imp 4288 92
all 4289
imp 4290 92
imp 3515 4291
imp 1117 4292
imp 4287 4293
= 3697 125
imp 4295 92
all 4296
imp 4297 92
s 2424
+ 4299 0
= 4300 161
imp 4301 92
all 4302
imp 4303 92
imp 121 4304
imp 343 4305
imp 4298 4306
all 4307
all 4308
spec 936 54 1181
spec 4309 0 4310
spec 4308 125 4311
spec 4294 125 4312
mp 3701 4313 1181
mp 656 4314 1181
mp 3507 4315 3559
mp 4270 4283 4316
intro 4317
mp 3702 3705 4318
mp 3692 4264 4319
intro 4320
= 889 0
= 470 0
= 161 0
spec 59 125 1181
refl 2437
law 4326
subst 4214 2437 125 4325 4327
subst 4324 125 2437 4328 1181
= 470 67
refl 319
law 4331
subst 4330 125 20 3676 4332
subst 4323 73 2437 4329 4333
= 0 470
spec 1928 0 1929
subst 4335 319 3687 4336 4332
subst 4322 319 2437 4334 4337
mp 3688 4321 4338
mp 768 3686 4339
intro 4340
intro 4341
= 472 988
imp 4343 92
all 4344
imp 4345 92
= 472 140
imp 4347 92
all 4348
imp 4349 92
imp 510 510
imp 1022 4351
all 4352
imp 4353 92
imp 4350 4354
imp 4355 92
imp 4356 92
imp 4346 4357
imp 4358 92
= 472 1018
imp 4360 92
all 4361
imp 4362 92
= 472 436
imp 4364 92
all 4365
imp 4366 92
imp 732 510
imp 1148 4368
all 4369
imp 4370 92
imp 4367 4371
imp 4372 92
imp 4373 92
imp 4363 4374
imp 4375 92
imp 732 252
imp 1148 4377
all 4378
imp 4379 92
imp 510 4380
imp 4381 92
imp 4382 92
imp 1022 4383
imp 4384 92
imp 4385 2729
imp 4376 4386
= 73 728
imp 4388 92
all 4389
imp 4390 92
imp 1083 371
imp 2236 4392
all 4393
imp 4394 92
imp 4391 4395
imp 4396 92
imp 4397 92
imp 2232 4398
imp 4399 92
imp 1083 252
imp 2236 4401
all 4402
imp 4403 92
imp 732 4404
imp 4405 92
imp 4406 92
imp 1148 4407
imp 4408 92
imp 4409 117
imp 4400 4410
all 4411
= 73 1129
imp 4413 92
all 4414
imp 4415 92
imp 1143 878
all 4417
imp 4418 92
imp 877 4419
imp 4420 92
imp 4421 92
imp 4416 4422
imp 4423 92
imp 1143 385
all 4425
imp 4426 92
imp 371 4427
imp 4428 92
imp 4429 92
imp 2236 4430
imp 4431 92
imp 4432 117
imp 4424 4433
all 4434
all 4435
spec 915 597 1181
spec 4436 125 4437
spec 4412 20 4438
spec 4387 125 4439
mp 1030 4440 1181
mp 4359 4441 1181
intro 4442
= 1914 597
spec 4344 140 1181
refl 597
law 4446
subst 3475 597 1914 2025 4447
mp 4444 4445 4448
intro 4449
mp 4346 1181 4450
* 125 54
= 4452 125
spec 4348 54 1181
spec 56 125 1181
mp 4453 4454 4455
intro 4456
mp 4350 1181 4457
intro 1181
intro 4459
gen 4460
mp 4353 4458 4461
intro 4462
mp 4356 4451 4463
intro 4464
mp 4359 4443 4465
mp 2311 4342 4466
intro 4467
intro 4468
intro 4469
intro 4470
gen 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 1044 2310 4476
intro 4477
intro 4478
spec 859 0 1181
* 140 54
= 1918 4481
imp 4482 92
all 4483
imp 4484 92
imp 650 92
= 140 1
imp 4487 92
= 1775 437
imp 4489 92
all 4490
imp 4491 92
imp 4492 432
imp 4488 4493
= 436 1
imp 4495 92
* 1808 0
= 4497 1358
imp 4498 92
all 4499
imp 4500 92
imp 4501 432
imp 4496 4502
all 4503
spec 718 125 1181
spec 4504 0 4505
spec 4494 54 4506
= 1 125
imp 2885 92
imp 267 4509
spec 202 1 1181
spec 4510 125 4511
mp 656 4512 1181
= 0 140
refl 125
law 4515
subst 4514 125 1 1181 4516
mp 4508 4513 4517
intro 4518
mp 4486 4507 4519
= 1775 8
imp 4521 92
all 4522
imp 4523 92
= 0 4481
refl 4452
law 4526
subst 4525 4452 125 4455 4527
= 1918 436
imp 4529 92
all 4530
imp 4531 92
= 1918 728
imp 4533 92
all 4534
imp 4535 92
imp 1083 4368
all 4537
imp 4538 92
imp 4367 4539
= 472 728
imp 4541 92
all 4542
imp 4543 92
imp 4540 92
imp 4545 92
imp 4544 4546
mp 4545 1181 1181
intro 4548
intro 4549
mp 4547 1181 4550
intro 4551
dne 4552
mp 4538 1181 1181
intro 4554
intro 4555
mp 4540 4553 4556
intro 4557
dne 4558
spec 4537 319 4559
imp 432 4492
imp 432 4501
all 4562
spec 712 125 1181
spec 4563 0 4564
spec 4561 20 4565
mp 371 4566 1181
subst 4524 539 436 1181 4567
mp 4536 4560 4568
spec 4561 8 4565
mp 252 4570 1181
subst 4524 161 140 1181 4571
mp 4532 4569 4572
subst 4524 125 4452 4528 4573
mp 4485 4520 4574
mp 779 4480 4575
intro 4576
intro 4577
gen 4578
intro 4579
intro 4580
intro 4581
intro 4582
gen 4583
gen 4584
gen 4585
gen 4586
gen 4587
mp 1013 4479 4588
intro 4589
imp 992 768
imp 806 4591
all 4592
imp 976 768
imp 252 4594
all 4595
imp 978 4596
spec 836 62 1181
spec 4597 539 4598
imp 252 4591
all 4600
imp 371 4591
all 4602
= 62 1118
imp 4604 92
all 4605
imp 4606 92
imp 4607 769
all 4608
imp 771 4609
imp 987 4610
all 4611
spec 982 8 1181
spec 4612 0 4613
spec 980 539 4614
imp 992 800
all 4616
imp 1022 768
imp 252 4618
all 4619
imp 2271 4620
spec 836 539 1181
spec 4621 8 4622
imp 987 2271
imp 1187 4624
* 1075 125
= 62 4626
imp 4627 92
all 4628
imp 4629 92
imp 4630 769
all 4631
imp 771 4632
imp 1204 4633
all 4634
spec 982 125 1181
spec 4635 20 4636
spec 4625 8 4637
mp 862 4638 1181
mp 985 4639 1181
mp 4617 4623 4640
mp 4603 4615 4641
imp 992 769
all 4643
spec 4621 0 4622
spec 4625 0 4637
mp 987 4646 1181
mp 829 4647 1181
mp 4644 4645 4648
mp 4601 4642 4649
mp 4593 4599 4650
intro 4651
intro 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
gen 4658
mp 1003 4590 4659
intro 4660
spec 984 0 1181
imp 976 371
imp 371 976
imp 4664 92
imp 4663 4665
imp 510 768
imp 252 4667
all 4668
imp 732 768
imp 252 4670
all 4671
imp 992 375
imp 375 992
imp 4674 92
imp 4673 4675
imp 4676 92
imp 4672 4677
imp 1083 768
imp 252 4679
all 4680
= 62 1808
imp 4682 92
all 4683
imp 4684 92
imp 4685 252
imp 252 4685
imp 4687 92
imp 4686 4688
imp 4689 92
imp 4681 4690
all 4691
spec 826 125 1181
spec 4692 20 4693
spec 4678 0 4694
imp 371 4667
all 4696
imp 829 771
imp 877 4698
spec 833 0 1181
spec 832 8 4700
spec 4699 125 4701
mp 252 4702 1181
imp 1187 4672
spec 836 125 1181
spec 4704 8 4705
mp 862 4706 1181
mp 4697 4703 4707
mp 4669 4695 4708
mp 4663 1181 1181
intro 4710
intro 4711
mp 4666 4709 4712
intro 4713
dne 4714
mp 976 4715 1181
mp 371 4662 4716
mp 252 4717 1181
intro 4718
intro 4719
gen 4720
intro 4721
intro 4722
gen 4723
gen 4724
gen 4725
mp 983 4661 4726
intro 4727
+ 1464 436
+ 1358 140
+ 4729 4730
= 4731 0
* 955 0
+ 4733 957
+ 1075 728
* 4735 8
+ 436 140
+ 4736 4737
= 4738 0
+ 73 957
+ 161 4737
+ 161 0
= 4741 4742
refl 4740
law 4744
subst 4743 957 8 1181 4745
+ 67 4737
= 4738 4747
refl 4734
law 4749
subst 4748 955 20 1181 4750
subst 4739 4740 348 4746 4751
+ 1291 3143
+ 1307 4753
= 0 4738
+ 1307 1291
+ 4756 3143
* 8 1075
+ 1565 4758
+ 4759 0
+ 4758 0
+ 1565 4761
= 4760 4762
* 20 1075
+ 4764 8
+ 4765 0
+ 4764 11
= 4766 4767
all 4768
spec 26 1307 1181
spec 4769 1291 4770
spec 4763 3143 4771
+ 4756 957
+ 4759 4737
= 4774 4760
+ 0 436
= 2317 4776
spec 18 140 1181
spec 4777 125 4778
refl 4773
law 4780
subst 4775 957 3143 4779 4781
+ 0 4737
= 4738 4783
= 4736 0
+ 436 728
* 4786 0
+ 728 1075
* 4788 8
= 4789 0
+ 439 959
+ 1358 1464
= 4792 0
+ 1307 959
+ 1565 1464
+ 1565 0
= 4795 4796
* 0 1075
= 1270 4798
spec 69 728 1181
spec 4799 0 4800
refl 4794
law 4802
subst 4797 959 1291 4801 4803
+ 0 1464
= 4792 4805
refl 4791
law 4807
subst 4806 439 1307 1568 4808
subst 4793 4794 4756 4804 4809
* 4788 0
+ 959 1270
= 4811 4812
+ 1075 8
* 4814 0
+ 1270 62
= 4815 4816
all 4817
spec 83 436 1181
spec 4818 728 4819
spec 4813 0 4820
subst 4790 4791 4756 4810 4821
= 4736 67
+ 1075 0
+ 0 1075
= 4824 4825
spec 18 728 1181
spec 4826 436 4827
refl 4733
law 4829
subst 4823 955 4786 4828 4830
subst 4785 4787 4756 4822 4831
subst 4784 4733 4756 4832 4750
subst 4739 4773 4757 4782 4833
subst 4739 4757 4754 4772 4834
subst 4755 4734 4754 4835 4750
+ 1291 140
+ 1307 125
+ 4837 4838
+ 4758 436
+ 1565 140
+ 4840 4841
= 4842 0
+ 1307 3143
+ 1291 4844
+ 4758 4796
= 4846 4762
* 20 1063
+ 4848 11
+ 4848 0
+ 8 4850
= 4849 4851
all 4852
spec 37 1291 1181
spec 4853 1307 4854
spec 4847 3143 4855
+ 140 4838
+ 1291 4857
+ 436 4841
+ 4758 4859
= 4860 4761
= 4859 0
+ 1307 957
+ 1565 4737
= 4864 4796
refl 4863
law 4866
subst 4865 957 3143 4779 4867
+ 436 4796
+ 1565 2317
= 4869 4870
+ 728 11
+ 8 2326
= 4872 4873
all 4874
spec 37 140 1181
spec 4875 1307 4876
spec 4871 125 4877
subst 4862 4863 4844 4868 4878
refl 4858
law 4880
subst 4861 4857 4844 4879 4881
+ 4840 0
+ 4758 2317
= 4883 4884
+ 4848 8
+ 4886 0
= 4887 4849
all 4888
spec 26 1291 1181
spec 4889 140 4890
spec 4885 4838 4891
subst 4843 4858 4845 4882 4892
subst 4843 4845 4754 4856 4893
+ 4837 961
+ 4840 4730
= 4896 4883
+ 0 140
= 4730 4898
refl 961
law 4900
subst 4899 439 1307 1568 4901
refl 4895
law 4903
subst 4897 961 4838 4902 4904
+ 0 4730
= 4731 4906
= 4729 4776
refl 960
law 4909
subst 4908 959 1291 4801 4910
refl 962
law 4912
subst 4907 960 4837 4911 4913
subst 4732 4895 4839 4905 4914
subst 4732 4839 4754 4894 4915
subst 4732 4754 4734 4836 4916
subst 4732 4734 348 4752 4917
intro 4918
intro 4919
gen 4920
gen 4921
gen 4922
gen 4923
gen 4924
gen 4925
gen 4926
mp 972 4728 4927
intro 4928
+ 2435 8
= 0 4930
= 4930 0
spec 6 0 1181
= 4930 16
spec 52 20 1181
refl 949
law 4936
subst 4934 948 1 4935 4937
subst 4932 5 0 4933 4938
subst 4931 949 0 4939 4937
subst 613 0 949 4940 1181
intro 4941
gen 4942
gen 4943
gen 4944
mp 954 4929 4945
intro 4946
spec 18 0 1181
spec 17 54 4948
= 0 4025
s 2
s 2775
= 4952 206
refl 4951
law 4954
subst 4953 2 0 2587 4955
addS 0 1
law 4957
subst 4134 4951 206 4956 4958
refl 4032
law 4960
subst 4950 4032 206 4959 4961
subst 3223 4032 263 4949 4962
gen 4963
mp 947 4947 4964
intro 4965
= 957 0
= 3124 28
refl 3106
law 4969
subst 4968 20 0 1181 4970
+ 0 125
= 957 4972
refl 938
law 4974
subst 4973 125 8 1181 4975
subst 4967 3106 11 4971 4976
intro 4977
intro 4978
gen 4979
gen 4980
gen 4981
gen 4982
mp 945 4966 4983
intro 4984
* 570 20
+ 4986 0
= 4987 161
imp 4988 92
all 4989
imp 4990 92
= 926 4986
imp 4992 92
all 4993
imp 4994 92
s 1118
+ 4996 0
* 572 125
= 4997 4998
imp 4999 92
all 5000
imp 5001 92
+ 4998 0
= 5003 8
imp 5004 92
all 5005
imp 5006 92
= 4997 8
imp 5008 92
all 5009
imp 5010 92
imp 5007 5011
imp 5002 5012
s 1289
+ 5014 0
= 5015 20
imp 5016 92
all 5017
imp 5018 92
= 5015 8
imp 5020 92
all 5021
imp 5022 92
imp 121 5023
imp 5019 5024
all 5025
* 275 8
s 161
spec 138 5028 1181
spec 5026 5027 5029
spec 5013 73 5030
+ 159 54
+ 5032 0
= 5033 4986
imp 5034 92
all 5035
imp 5036 92
= 926 5032
imp 5038 92
all 5039
imp 5040 92
+ 1118 54
= 4997 5042
imp 5043 92
all 5044
imp 5045 92
+ 5042 0
= 5047 8
imp 5048 92
all 5049
imp 5050 92
imp 5051 5011
imp 5046 5052
+ 161 54
spec 5026 5054 5029
spec 5053 5027 5055
= 5028 5054
= 925 0
imp 5058 5011
spec 123 5028 1181
spec 5059 5054 5060
+ 54 894
= 0 5032
= 5032 0
+ 894 54
+ 747 0
+ 0 747
= 5066 5067
spec 18 894 1181
spec 5068 54 5069
= 5032 4032
refl 5054
law 5072
subst 5071 161 894 3682 5073
subst 5064 5065 5062 5070 5074
subst 5063 5054 5062 5075 5073
s 894
+ 747 54
= 0 5078
= 5078 0
+ 894 1
s 5081
+ 747 1
s 5083
= 5084 206
add0 894
law 5086
refl 5082
law 5088
subst 5085 5081 894 5087 5089
addS 894 1
law 5091
subst 5080 5082 5077 5090 5092
refl 5065
law 5094
subst 5079 5065 5077 5093 5095
= 925 206
refl 5028
law 5098
subst 5097 161 894 3682 5099
subst 5058 5077 5065 5096 5100
subst 5058 5065 5062 5070 5101
subst 5058 5062 5054 5076 5102
mp 5057 5061 5103
mp 5041 5056 5104
+ 159 20
+ 5106 0
= 5107 4986
imp 5108 92
all 5109
imp 5110 92
= 5033 5106
imp 5112 92
all 5113
imp 5114 92
+ 1118 125
= 5047 5116
imp 5117 92
all 5118
imp 5119 92
+ 5116 0
= 5121 8
imp 5122 92
all 5123
imp 5124 92
imp 5125 5051
imp 5120 5126
+ 1289 54
+ 5128 0
= 5129 20
imp 5130 92
all 5131
imp 5132 92
= 5129 8
imp 5134 92
all 5135
imp 5136 92
imp 121 5137
imp 5133 5138
all 5139
+ 161 8
spec 138 5054 1181
spec 5140 5141 5142
spec 5127 5027 5143
= 160 159
imp 5145 92
all 5146
imp 5147 92
+ 1118 0
= 5149 1118
imp 5150 92
all 5151
imp 5152 92
+ 1118 8
= 5047 5154
imp 5155 92
all 5156
imp 5157 92
imp 267 5158
imp 5153 5159
+ 1289 0
= 5161 1289
imp 5162 92
all 5163
imp 5164 92
+ 1289 20
+ 5166 0
+ 1289 8
= 5167 5168
imp 5169 92
all 5170
imp 5171 92
imp 121 5172
imp 5165 5173
all 5174
* 1075 436
+ 5176 0
= 5177 125
imp 5178 92
all 5179
imp 5180 92
+ 5176 20
+ 5182 0
= 5183 148
imp 5184 92
all 5185
imp 5186 92
imp 121 5187
imp 5181 5188
all 5189
all 5190
spec 157 161 1181
spec 5191 161 5192
spec 5175 54 5193
spec 5160 8 5194
spec 110 161 1181
mp 5148 5195 5196
mp 343 5197 1181
mp 5115 5144 5198
= 5141 5027
= 5106 0
imp 5201 5125
spec 123 5141 1181
spec 5202 5027 5203
+ 8 894
= 0 4986
= 4986 0
* 2703 8
+ 54 140
* 5209 20
= 5210 0
+ 2409 161
+ 2424 159
= 5213 0
+ 8 161
+ 20 159
= 5216 28
refl 5215
law 5218
subst 5217 161 894 3682 5219
+ 0 159
= 5213 5221
refl 5212
law 5223
subst 5222 2409 8 2779 5224
subst 5214 5215 5205 5220 5225
* 5209 0
+ 58 472
= 5227 5228
* 2614 0
+ 58 62
= 5230 5231
all 5232
spec 83 54 1181
spec 5233 125 5234
spec 5229 8 5235
subst 5211 5212 5205 5226 5236
= 4986 1678
= 570 0
= 141 4898
spec 18 125 1181
spec 5240 54 5241
+ 140 54
= 0 5243
= 5243 0
+ 125 1
s 5246
+ 140 1
s 5248
= 5249 206
add0 125
law 5251
refl 5247
law 5253
subst 5250 5246 125 5252 5254
addS 125 1
law 5256
subst 5245 5247 275 5255 5257
refl 4063
law 5259
subst 5244 4063 275 5258 5260
subst 5239 4063 2703 5242 5261
refl 5027
law 5263
subst 5238 275 2703 5262 5264
subst 5207 5208 5205 5237 5265
subst 5206 5027 5205 5266 5264
+ 894 8
spec 5068 8 5069
= 5106 45
refl 5141
law 5271
subst 5270 161 894 3682 5272
subst 5201 5268 5205 5269 5273
subst 5201 5205 5027 5267 5274
mp 5200 5204 5275
mp 5111 5199 5276
mp 5037 5105 5277
mp 4995 5031 5278
= 3537 140
imp 5280 92
all 5281
imp 5282 92
= 5003 470
imp 5284 92
all 5285
imp 5286 92
imp 134 5287
imp 5283 5288
= 3572 436
imp 5290 92
all 5291
imp 5292 92
* 3571 20
+ 5294 0
= 5295 437
imp 5296 92
all 5297
imp 5298 92
imp 121 5299
imp 5293 5300
all 5301
= 3625 125
imp 5303 92
all 5304
imp 5305 92
* 3624 20
+ 5307 0
= 5308 161
imp 5309 92
all 5310
imp 5311 92
imp 121 5312
imp 5306 5313
all 5314
all 5315
spec 170 275 1181
spec 5316 20 5317
spec 5302 8 5318
spec 5289 0 5319
mp 924 5320 1181
mp 121 5321 1181
mp 4991 5279 5322
intro 5323
intro 5324
intro 5325
gen 5326
gen 5327
gen 5328
gen 5329
mp 937 4985 5330
intro 5331
imp 217 92
spec 568 0 1181
spec 567 8 5334
mp 5333 5335 1181
mp 199 1181 5336
intro 5337
dne 5338
intro 5339
gen 5340
gen 5341
mp 920 5332 5342
intro 5343
imp 371 613
imp 409 5345
spec 857 8 1181
spec 5346 0 5347
mp 677 1181 1181
intro 5349
intro 5350
mp 679 1181 5351
intro 5352
dne 5353
mp 674 1181 1181
intro 5355
intro 5356
mp 676 5354 5357
intro 5358
dne 5359
spec 673 8 5360
mp 873 1181 1181
intro 5362
intro 5363
mp 885 1181 5364
intro 5365
dne 5366
mp 873 5361 5367
mp 883 1181 1181
intro 5369
intro 5370
mp 885 1181 5371
intro 5372
dne 5373
mp 877 1181 1181
intro 5375
intro 5376
mp 882 5374 5377
intro 5378
dne 5379
mp 877 5368 5380
mp 432 5348 5381
mp 880 1181 1181
intro 5383
intro 5384
mp 882 5374 5385
intro 5386
dne 5387
spec 879 0 5388
mp 375 1181 1181
intro 5390
intro 5391
mp 679 1181 5392
intro 5393
dne 5394
mp 375 5389 5395
mp 371 1181 1181
intro 5397
intro 5398
mp 676 5354 5399
intro 5400
dne 5401
mp 371 5396 5402
mp 252 5382 5403
intro 5404
intro 5405
gen 5406
gen 5407
gen 5408
gen 5409
mp 916 5344 5410
intro 5411
* 752 0
= 5413 72
imp 5414 92
all 5415
imp 5416 92
imp 409 5417
spec 712 0 1181
spec 711 8 5419
spec 5418 125 5420
mp 873 5421 5367
mp 893 1181 5422
spec 5418 20 5420
mp 877 5424 5380
mp 898 1181 5425
imp 4547 92
= 62 1958
imp 5428 92
all 5429
imp 5430 92
= 62 1284
imp 5432 92
all 5433
imp 5434 92
= 62 1914
imp 5436 92
all 5437
imp 5438 92
imp 5435 5439
imp 5431 5440
imp 5427 5441
= 439 1075
imp 5443 92
all 5444
imp 5445 92
imp 1122 92
all 5447
imp 5448 92
imp 1083 732
imp 1067 5450
all 5451
imp 5452 92
imp 5449 5453
imp 5454 92
imp 5455 92
imp 5446 5456
imp 5457 92
= 62 4764
imp 5459 92
all 5460
imp 5461 92
= 62 1756
imp 5463 92
all 5464
imp 5465 92
imp 5466 746
imp 5462 5467
imp 5458 5468
all 5469
= 319 1063
imp 5471 92
all 5472
imp 5473 92
= 319 1075
imp 5475 92
all 5476
imp 5477 92
imp 1067 375
imp 1054 5479
all 5480
imp 5481 92
imp 5478 5482
imp 5483 92
imp 5484 92
imp 5474 5485
imp 5486 92
= 62 4848
imp 5488 92
all 5489
imp 5490 92
imp 5462 756
imp 5491 5492
imp 5487 5493
all 5494
all 5495
imp 1062 733
all 5497
imp 5498 92
imp 727 5499
imp 5500 92
imp 5501 92
imp 1528 5502
imp 5503 92
* 20 1050
= 62 5505
imp 5506 92
all 5507
imp 5508 92
imp 5509 757
imp 5504 5510
all 5511
all 5512
all 5513
spec 763 140 1181
spec 5514 125 5515
spec 5496 20 5516
spec 5470 8 5517
spec 5442 0 5518
mp 741 5519 1181
mp 746 5520 1181
mp 751 5521 1181
intro 5522
intro 5523
gen 5524
mp 899 5426 5525
intro 5526
mp 902 5423 5527
intro 5528
intro 5529
gen 5530
gen 5531
gen 5532
gen 5533
mp 910 5412 5534
intro 5535
spec 861 0 1181
= 439 140
imp 5538 92
all 5539
imp 5540 92
= 959 8
imp 5542 92
all 5543
imp 5544 92
imp 5545 432
imp 4391 5546
spec 703 0 1181
spec 702 140 5548
spec 5547 125 5549
mp 510 5550 1181
mp 5541 5551 1181
mp 375 5537 5552
= 472 8
imp 5554 92
all 5555
imp 5556 92
imp 5557 432
imp 873 5558
spec 702 20 5548
spec 5559 8 5560
mp 371 5561 1181
mp 401 5562 1181
mp 252 5553 5563
intro 5564
intro 5565
gen 5566
intro 5567
intro 5568
intro 5569
gen 5570
gen 5571
gen 5572
gen 5573
mp 869 5536 5574
intro 5575
spec 857 0 1181
spec 856 54 5577
mp 779 5578 1181
spec 100 0 1181
mp 100 5579 5580
intro 5581
gen 5582
mp 860 5576 5583
intro 5584
imp 337 92
imp 2348 613
imp 134 5587
spec 227 8 1181
spec 5588 0 5589
imp 205 134
imp 409 5591
spec 847 8 1181
spec 5592 0 5593
mp 432 5594 1181
mp 205 5595 1181
mp 121 5590 5596
spec 847 0 1181
spec 846 8 5598
mp 252 5599 1181
mp 5586 5600 1181
mp 217 5597 5601
mp 117 1181 5602
intro 5603
refl 8
law 5605
subst 338 8 1 1181 5606
subst 117 1 8 5607 1181
intro 5608
= 51 20
imp 5610 92
all 5611
imp 5612 92
spec 853 8 1181
subst 371 0 1 1181 1181
mp 5613 5614 5615
mp 337 5609 5616
subst 2334 0 8 5617 3488
mp 117 1181 5618
intro 5619
mp 205 5604 5620
intro 5621
dne 5622
mp 117 1181 5623
intro 5624
subst 2334 0 1 1181 3488
subst 613 1 0 5626 1181
intro 5627
spec 853 0 1181
subst 252 8 1 1181 1181
mp 852 5629 5630
mp 204 5628 5631
mp 117 1181 5632
intro 5633
mp 5586 5625 5634
intro 5635
dne 5636
intro 5637
intro 5638
gen 5639
gen 5640
mp 858 5585 5641
intro 5642
= 0 2414
refl 51
law 5645
subst 5644 51 8 1181 5646
subst 613 51 1 2789 5647
mp 337 1181 5648
intro 5649
gen 5650
mp 851 1181 5651
intro 5652
dne 5653
intro 5654
gen 5655
mp 854 5643 5656
intro 5657
= 4742 20
imp 5659 92
all 5660
imp 5661 92
= 126 161
imp 5663 92
all 5664
imp 5665 92
= 141 159
imp 5667 92
all 5668
imp 5669 92
= 160 8
imp 5671 92
all 5672
imp 5673 92
= 141 8
imp 5675 92
all 5676
imp 5677 92
imp 5674 5678
imp 5670 5679
imp 121 3515
imp 2321 5681
all 5682
spec 138 20 1181
spec 5683 73 5684
spec 5680 8 5685
= 141 470
imp 5687 92
all 5688
imp 5689 92
imp 267 5690
spec 843 20 1181
spec 5691 0 5692
imp 4509 267
imp 115 5694
spec 223 1 1181
spec 5695 0 5696
spec 115 0 1181
mp 115 5697 5698
subst 204 1 0 1181 3064
mp 204 1181 5700
intro 5701
mp 4509 5699 5702
mp 267 5693 5703
mp 5666 5686 5704
imp 4324 5674
spec 123 73 1181
spec 5706 8 5707
mp 429 5708 1181
mp 5662 5705 5709
intro 5710
* 20 1
mul0 20
law 5713
= 161 319
refl 73
law 5716
subst 5715 0 1 1181 5717
subst 4324 5712 1 5714 5718
= 0 161
subst 5720 73 8 1181 5717
subst 613 73 1 5719 5721
mp 337 1181 5722
intro 5723
mp 205 5711 5724
mp 130 1181 5725
intro 5726
gen 5727
mp 431 1181 5728
intro 5729
dne 5730
intro 5731
intro 5732
gen 5733
gen 5734
mp 848 5658 5735
intro 5736
+ 2167 0
= 5738 72
imp 5739 92
all 5740
imp 5741 92
= 28 2167
imp 5743 92
all 5744
imp 5745 92
= 126 4452
imp 5747 92
all 5748
imp 5749 92
+ 4452 0
= 5751 8
imp 5752 92
all 5753
imp 5754 92
imp 5755 134
imp 5750 5756
= 141 20
imp 5758 92
all 5759
imp 5760 92
imp 121 5678
imp 5761 5762
all 5763
spec 138 8 1181
spec 5764 2145 5765
spec 5757 62 5766
= 8 2145
spec 3484 2145 3485
= 0 2167
spec 56 8 1181
refl 2145
law 5772
subst 5770 2145 8 5771 5773
mp 5768 5769 5774
mp 5746 5767 5775
= 28 20
imp 5777 92
all 5778
imp 5779 92
= 126 125
imp 5781 92
all 5782
imp 5783 92
= 5751 161
imp 5785 92
all 5786
imp 5787 92
imp 267 5788
imp 5784 5789
= 160 470
imp 5791 92
all 5792
imp 5793 92
imp 121 5794
imp 3507 5795
all 5796
+ 1305 0
= 5798 161
imp 5799 92
all 5800
imp 5801 92
imp 121 5802
imp 3432 5803
all 5804
all 5805
spec 170 8 1181
spec 5806 8 5807
spec 5797 54 5808
spec 5790 0 5809
spec 110 8 1181
mp 5780 5810 5811
mp 267 5812 1181
mp 5742 5776 5813
intro 5814
gen 5815
gen 5816
mp 844 5737 5817
intro 5818
mp 371 4662 1181
mp 252 5820 1181
intro 5821
intro 5822
gen 5823
intro 5824
gen 5825
gen 5826
mp 837 5819 5827
intro 5828
= 73 436
imp 5830 92
all 5831
imp 5832 92
= 439 8
imp 5834 92
all 5835
imp 5836 92
imp 5837 432
imp 5833 5838
spec 702 125 5548
spec 5839 20 5840
mp 375 5841 1181
mp 497 5842 1181
mp 371 4662 5843
mp 252 5844 1181
intro 5845
intro 5846
gen 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
mp 834 5829 5853
intro 5854
imp 756 252
imp 252 756
imp 5857 92
imp 5856 5858
imp 5439 371
imp 371 5439
imp 5861 92
imp 5860 5862
imp 5863 92
imp 4669 5864
imp 1191 375
imp 375 1191
imp 5867 92
imp 5866 5868
imp 5869 92
imp 802 5870
all 5871
spec 814 8 1181
spec 5872 20 5873
spec 5865 0 5874
mp 818 5875 1181
mp 5856 1181 1181
intro 5877
intro 5878
mp 5859 5876 5879
intro 5880
dne 5881
= 319 3687
spec 69 20 1181
spec 5883 8 5884
subst 432 72 887 5885 1181
mp 756 5882 5886
intro 5887
mp 819 1181 5888
= 0 539
refl 72
law 5891
subst 5890 72 887 5885 5892
= 73 161
imp 5894 92
all 5895
imp 5896 92
imp 877 5897
spec 798 0 1181
spec 797 8 5899
spec 5898 20 5900
mp 252 5901 1181
subst 432 887 72 5893 5902
intro 5903
mp 820 5889 5904
intro 5905
intro 5906
gen 5907
gen 5908
gen 5909
mp 827 5855 5910
intro 5911
spec 56 20 1181
= 62 161
imp 5914 92
all 5915
imp 5916 92
imp 371 779
imp 252 5918
all 5919
imp 5920 92
imp 775 5921
imp 5922 92
imp 5923 92
imp 100 5924
imp 5925 92
= 58 125
imp 5927 92
all 5928
imp 5929 92
imp 375 779
imp 371 5931
all 5932
imp 5933 92
imp 5930 5934
imp 5935 92
imp 5936 92
imp 775 5937
imp 5938 92
= 62 4481
imp 5940 92
all 5941
imp 5942 92
imp 976 5943
imp 1191 5944
imp 5939 5945
= 58 140
imp 5947 92
all 5948
imp 5949 92
imp 510 779
imp 375 5951
all 5952
imp 5953 92
imp 5950 5954
imp 5955 92
imp 5956 92
imp 5930 5957
imp 5958 92
imp 751 2171
imp 756 5960
imp 5959 5961
all 5962
imp 732 375
imp 510 5964
all 5965
imp 5966 92
imp 723 5967
imp 5968 92
imp 5969 92
imp 727 5970
imp 5971 92
imp 746 756
imp 751 5973
imp 5972 5974
all 5975
all 5976
spec 763 0 1181
spec 762 8 5978
spec 5977 54 5979
spec 5963 20 5980
spec 5946 0 5981
spec 790 0 1181
spec 789 8 5983
mp 802 5984 1181
mp 5926 5982 5985
= 1678 73
spec 5915 20 1181
spec 5883 0 5884
subst 5720 73 1678 5989 5717
mp 5987 5988 5990
intro 5991
mp 5917 5986 5992
mp 806 5993 1181
subst 432 2167 20 5913 5994
intro 5995
mp 807 1181 5996
= 73 470
imp 5998 92
all 5999
imp 6000 92
imp 873 6001
spec 797 20 5899
spec 6002 8 6003
mp 371 6004 1181
intro 6005
mp 808 5997 6006
intro 6007
intro 6008
gen 6009
gen 6010
gen 6011
mp 815 5912 6012
intro 6013
= 472 539
imp 6015 92
all 6016
imp 6017 92
* 125 67
= 6019 72
spec 6016 67 1181
* 140 887
= 6022 0
* 319 8
* 470 20
= 6025 1678
refl 6024
law 6027
subst 6026 319 20 1181 6028
= 0 6025
spec 1938 0 1939
spec 1920 8 6031
subst 6030 6024 6019 6032 6028
subst 6023 6024 72 6029 6033
mp 6020 6021 6034
intro 6035
mp 6018 1181 6036
intro 6037
gen 6038
mp 400 1181 6039
intro 6040
dne 6041
intro 6042
gen 6043
gen 6044
gen 6045
mp 799 6014 6046
intro 6047
spec 100 8 1181
mp 775 1181 6049
mp 100 1181 5580
spec 766 0 1181
spec 765 54 6052
mp 768 6053 5821
intro 6054
intro 6055
gen 6056
mp 782 6051 6057
intro 6058
mp 785 6050 6059
intro 6060
intro 6061
gen 6062
gen 6063
mp 791 6048 6064
intro 6065
spec 95 8 1181
subst 409 8 0 1181 6067
intro 6068
gen 6069
gen 6070
mp 767 6066 6071
intro 6072
* 140 1075
= 62 6074
imp 6075 92
all 6076
imp 6077 92
= 62 1287
imp 6079 92
all 6080
imp 6081 92
imp 6082 252
imp 6078 6083
all 6084
imp 6085 92
imp 5435 6086
imp 6087 92
imp 6088 92
imp 5431 6089
imp 6090 92
imp 6091 92
all 6092
* 436 1063
= 62 6094
imp 6095 92
all 6096
imp 6097 92
imp 6098 376
all 6099
imp 6100 92
imp 252 6101
imp 6102 92
imp 6103 92
imp 6078 6104
imp 6105 92
imp 6106 92
all 6107
imp 6108 92
spec 698 889 1181
spec 6109 894 6110
= 73 1914
imp 6112 92
all 6113
imp 6114 92
= 319 1284
imp 6116 92
all 6117
imp 6118 92
= 319 1958
imp 6120 92
all 6121
imp 6122 92
mp 6088 1181 1181
intro 6124
intro 6125
mp 6090 1181 6126
intro 6127
dne 6128
mp 6085 1181 1181
intro 6130
intro 6131
mp 6087 6129 6132
intro 6133
dne 6134
spec 6084 20 6135
= 742 742
spec 6121 436 1181
refl 742
law 6139
mp 6137 6138 6140
intro 6141
mp 6123 6136 6142
= 747 747
spec 6117 140 1181
refl 747
law 6146
mp 6144 6145 6147
intro 6148
mp 6119 6143 6149
= 319 1600
imp 6151 92
all 6152
imp 6153 92
= 73 1600
imp 6155 92
all 6156
imp 6157 92
imp 409 5557
imp 497 6159
= 439 20
imp 6161 92
all 6162
imp 6163 92
imp 432 5837
imp 6164 6165
all 6166
spec 703 20 1181
spec 6167 8 6168
spec 6160 1914 6169
= 319 1287
imp 6171 92
all 6172
imp 6173 92
= 319 6074
imp 6175 92
all 6176
imp 6177 92
* 436 1075
= 62 6179
imp 6180 92
all 6181
imp 6182 92
imp 6183 371
imp 6098 6184
= 73 1287
imp 6186 92
all 6187
imp 6188 92
all 6185
imp 6190 92
imp 6189 6191
= 73 6074
imp 6193 92
all 6194
imp 6195 92
imp 6192 92
imp 6197 92
imp 6196 6198
mp 6197 1181 1181
intro 6200
intro 6201
mp 6199 1181 6202
intro 6203
dne 6204
mp 6190 1181 1181
intro 6206
intro 6207
mp 6192 6205 6208
intro 6209
dne 6210
spec 6185 20 6211
mp 6178 6212 1181
mp 6174 6213 1181
mp 401 6170 6214
= 62 1664
imp 6216 92
all 6217
imp 6218 92
spec 4561 140 4565
mp 5455 1181 1181
intro 6221
intro 6222
mp 5457 1181 6223
intro 6224
dne 6225
mp 5452 1181 1181
intro 6227
intro 6228
mp 5454 6226 6229
intro 6230
dne 6231
spec 5451 0 6232
= 1918 6074
imp 6234 92
all 6235
imp 6236 92
spec 4494 728 4506
mp 4486 6238 1181
subst 4335 319 8 1181 4332
mp 6196 1181 1181
intro 6241
intro 6242
mp 6199 1181 6243
intro 6244
dne 6245
subst 6098 8 319 6240 6246
mp 6237 6239 6247
mp 1083 6233 6248
= 1918 1287
imp 6250 92
all 6251
imp 6252 92
spec 4494 436 4506
mp 4486 6254 1181
mp 6189 1181 1181
intro 6256
intro 6257
mp 6192 6205 6258
intro 6259
dne 6260
subst 6183 8 319 6240 6261
mp 6253 6255 6262
mp 732 6249 6263
mp 510 6220 6264
subst 6219 319 8 1181 6265
mp 6158 6215 6266
mp 6154 1181 6267
intro 6268
gen 6269
mp 408 6150 6270
intro 6271
dne 6272
mp 6115 1181 6273
intro 6274
gen 6275
mp 6093 6111 6276
intro 6277
dne 6278
mp 756 1181 6279
intro 6280
= 0 752
= 3687 1
subst 6283 1 8 5607 4935
refl 887
law 6285
subst 6282 887 1 6284 6286
spec 105 0 1181
subst 432 1 887 6287 6288
mp 756 1181 6289
intro 6290
mp 5586 6281 6291
intro 6292
dne 6293
intro 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 764 6073 6302
intro 6303
spec 399 0 1181
= 140 206
imp 6306 92
all 6307
spec 211 125 1181
mp 4486 6309 1181
= 161 20
* 161 206
= 6312 233
* 159 206
* 125 206
= 6314 6315
= 159 125
imp 6316 6317
* 1118 206
= 6319 234
= 1118 8
imp 6320 6321
all 6322
spec 242 161 1181
spec 6323 20 6324
spec 6318 0 6325
* 159 0
= 6327 319
* 159 436
= 6329 0
* 597 8
* 988 20
= 6332 0
subst 6333 159 747 1555 1181
* 8 1914
= 0 6332
* 1914 8
* 1600 20
= 6338 0
* 125 889
* 140 742
= 6341 0
* 894 140
* 747 0
* 20 472
= 6344 6345
spec 1689 125 1690
spec 6346 140 6347
* 161 140
= 6329 1307
refl 6349
law 6351
subst 6350 161 894 3682 6352
= 0 6329
* 140 73
= 6327 6355
spec 1938 8 1939
spec 6356 140 6357
subst 6354 6349 6340 6358 6352
subst 6342 6349 6343 6353 6359
subst 6342 6343 6335 6348 6360
* 125 470
* 140 1305
= 6363 472
refl 6362
law 6365
subst 6364 470 889 1310 6366
spec 2019 8 2020
subst 6339 6362 6340 6367 6368
subst 6339 6340 6335 6361 6369
= 6332 1678
refl 6331
law 6372
subst 6371 597 1914 2025 6373
subst 6333 6337 6335 6370 6374
subst 6336 6331 6335 6375 6373
subst 6330 6343 6335 6348 6353
subst 6330 6335 6331 6376 6377
subst 6330 6331 747 6334 6378
subst 6328 140 206 1181 6379
mp 6313 6326 6380
mp 6311 1181 6381
intro 6382
gen 6383
mp 6308 6310 6384
intro 6385
dne 6386
mp 429 6305 6387
intro 6388
mp 401 1181 6389
intro 6390
gen 6391
mp 708 1181 6392
intro 6393
dne 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
mp 719 6304 6400
intro 6401
= 1935 159
imp 6403 92
all 6404
imp 6405 92
spec 6404 0 1181
= 6331 0
* 125 73
* 140 161
= 6410 472
refl 6409
law 6412
subst 6411 73 8 1181 6413
* 0 752
= 0 6410
= 6410 0
* 125 1678
* 140 894
= 6419 0
* 0 539
= 2204 62
refl 6421
law 6423
subst 6422 539 752 1930 6424
* 3687 20
* 889 0
* 8 472
= 6427 6428
spec 88 125 1671
spec 6429 20 6430
* 319 20
* 470 125
= 6433 3687
refl 6432
law 6435
subst 6434 319 3687 4336 6436
= 0 6433
spec 1920 20 6031
subst 6438 6432 6418 6439 6436
subst 6420 6432 6426 6437 6440
subst 6420 6426 6421 6431 6441
subst 6420 6421 6415 6425 6442
subst 6411 73 1678 5989 6413
subst 6417 6418 6415 6443 6444
subst 6416 6409 6415 6445 6413
= 6337 0
* 20 3687
= 6340 0
* 1678 125
* 894 0
* 8 319
= 6451 6452
spec 88 20 1671
spec 6453 125 6454
* 73 125
= 6349 1702
refl 6456
law 6458
subst 6457 73 1678 5989 6459
= 0 6349
spec 1921 0 1922
spec 1688 125 6462
subst 6461 6456 6448 6463 6459
subst 6449 6456 6450 6460 6464
subst 6449 6450 6415 6455 6465
* 20 319
= 6362 319
refl 6467
law 6469
subst 6468 319 3687 4336 6470
spec 1917 0 1923
subst 6447 6467 6448 6471 6472
subst 6447 6448 6415 6466 6473
= 6331 67
refl 705
law 6476
subst 6475 539 752 1930 6477
subst 6408 5413 6415 6474 6478
subst 6408 6415 6409 6446 6479
subst 6408 6409 161 6414 6480
mp 706 6407 6481
intro 6482
mp 6406 1181 6483
intro 6484
gen 6485
mp 431 1181 6486
intro 6487
dne 6488
intro 6489
gen 6490
gen 6491
gen 6492
mp 713 6402 6493
intro 6494
= 472 20
imp 6496 92
all 6497
imp 6498 92
= 439 125
imp 6500 92
all 6501
imp 6502 92
= 1919 20
spec 6501 62 1181
* 436 72
= 6506 0
* 1305 8
= 6508 0
= 6508 67
refl 1918
law 6511
subst 6510 470 125 1181 6512
subst 6509 319 20 1181 6513
= 0 6508
spec 1777 0 1778
subst 6515 1918 1919 6516 6512
subst 6507 1918 20 6514 6517
mp 6504 6505 6518
intro 6519
mp 6503 1181 6520
intro 6521
gen 6522
mp 400 1181 6523
intro 6524
dne 6525
mp 6499 1181 6526
intro 6527
gen 6528
mp 400 1181 6529
intro 6530
dne 6531
intro 6532
intro 6533
gen 6534
gen 6535
gen 6536
mp 704 6495 6537
intro 6538
imp 510 376
all 6540
imp 6541 92
imp 252 6542
imp 6543 92
imp 6544 92
imp 375 6545
imp 6546 92
imp 6547 92
all 6548
imp 6549 92
imp 5784 6550
= 28 140
imp 6552 92
all 6553
imp 6554 92
imp 6555 693
all 6556
spec 696 8 1181
spec 6557 8 6558
spec 6551 0 6559
mp 5780 6560 5811
gen 6561
gen 6562
mp 699 6539 6563
intro 6564
= 28 275
imp 6566 92
all 6567
imp 6568 92
imp 6569 693
all 6570
all 6571
imp 696 6572
all 6573
= 28 1
imp 6575 92
all 6576
imp 6577 92
imp 6578 693
all 6579
all 6580
ind 696
imp 371 253
all 6583
imp 6584 92
imp 95 6585
imp 6586 92
imp 6587 92
imp 252 6588
imp 6589 92
spec 691 0 1181
= 73 20
imp 6592 92
all 6593
imp 6594 92
imp 371 371
imp 252 6596
all 6597
imp 6598 92
imp 6595 6599
imp 6600 92
imp 6601 92
imp 432 6602
imp 6603 92
spec 247 8 1181
mp 6578 6605 1181
subst 338 8 1 6606 5606
spec 261 0 1181
subst 6604 1 8 6607 6608
mp 6590 6591 6609
intro 6610
intro 6611
gen 6612
gen 6613
mp 6581 6582 6614
imp 312 2334
= 320 20
imp 6617 92
all 6618
imp 6619 92
imp 6620 92
imp 297 6621
imp 6622 92
imp 318 6623
imp 6624 92
imp 6616 6625
imp 6626 92
imp 6627 92
all 6628
spec 363 0 1181
spec 362 8 6630
imp 680 92
all 6632
imp 6633 92
imp 527 92
all 6635
= 11 140
imp 6637 92
all 6638
imp 6639 92
imp 2316 693
= 28 728
imp 6642 92
all 6643
imp 6644 92
imp 6645 693
all 6646
spec 6647 0 1181
spec 6641 20 6648
= 10 570
imp 6650 92
all 6651
imp 6652 92
spec 366 0 1181
spec 365 125 6654
= 126 570
imp 6656 92
all 6657
imp 6658 92
imp 5678 199
imp 660 6660
= 592 20
imp 6662 92
all 6663
imp 6664 92
imp 121 2343
imp 6665 6666
all 6667
spec 138 206 1181
spec 6668 20 6669
spec 6661 275 6670
mp 6624 1181 1181
intro 6672
intro 6673
mp 6626 1181 6674
intro 6675
dne 6676
= 1 20
imp 6678 92
= 5 125
imp 6680 92
all 6681
imp 6682 92
spec 5695 20 5696
spec 115 20 1181
mp 6683 6684 6685
subst 204 1 20 1181 3064
mp 312 1181 6687
intro 6688
mp 6679 6686 6689
mp 318 6677 6690
mp 297 1181 1181
intro 6692
intro 6693
mp 6622 6691 6694
intro 6695
dne 6696
mp 297 6671 6697
mp 6659 6698 1181
mp 6653 6655 6699
mp 6640 6649 6700
imp 732 511
all 6702
imp 6703 92
imp 375 6704
imp 6705 92
imp 6706 92
imp 510 6707
imp 6708 92
imp 6709 92
all 6710
imp 6711 92
spec 6710 0 1181
imp 4487 2311
= 961 140
imp 6715 92
all 6716
imp 6717 92
imp 6718 92
imp 596 6719
imp 6720 92
imp 1117 6721
imp 6722 92
imp 6714 6723
imp 6724 92
imp 375 4377
all 6726
imp 6727 92
imp 510 6728
imp 6729 92
imp 6730 92
imp 371 6731
imp 6732 92
imp 6733 6709
imp 6725 6734
imp 4495 1032
= 182 728
imp 6737 92
all 6738
imp 6739 92
+ 959 20
= 6741 436
imp 6742 92
all 6743
imp 6744 92
imp 6745 92
imp 6740 6746
imp 6747 92
imp 1113 6748
imp 6749 92
imp 6736 6750
imp 6751 92
imp 371 4401
all 6753
imp 6754 92
imp 732 6755
imp 6756 92
imp 6757 92
imp 252 6758
imp 6759 92
imp 1083 4377
all 6761
imp 6762 92
imp 510 6763
imp 6764 92
imp 6765 92
imp 732 6766
imp 6767 92
imp 6760 6768
imp 6752 6769
all 6770
= 728 1
imp 6772 651
= 182 1075
imp 6774 92
all 6775
imp 6776 92
+ 1270 20
= 6778 125
imp 6779 92
all 6780
imp 6781 92
imp 6782 92
imp 6777 6783
imp 6784 92
imp 1357 6785
imp 6786 92
imp 6773 6787
imp 6788 92
imp 1067 252
imp 371 6790
all 6791
imp 6792 92
imp 1083 6793
imp 6794 92
imp 6795 92
imp 252 6796
imp 6797 92
imp 1067 385
all 6799
imp 6800 92
imp 371 6801
imp 6802 92
imp 6803 92
imp 1083 6804
imp 6805 92
imp 6798 6806
imp 6789 6807
all 6808
all 6809
spec 685 125 1181
spec 6810 20 6811
spec 6771 8 6812
spec 6735 0 6813
mp 672 6814 1181
mp 527 6815 1181
mp 680 6713 6816
intro 6817
mp 6712 1181 6818
intro 6819
gen 6820
mp 6636 6701 6821
intro 6822
dne 6823
mp 6634 1181 6824
intro 6825
gen 6826
mp 6629 6631 6827
intro 6828
dne 6829
mp 693 1181 6830
intro 6831
subst 6604 1 8 5607 6608
mp 6590 6591 6833
intro 6834
mp 693 1181 6835
intro 6836
mp 5586 6832 6837
intro 6838
dne 6839
intro 6840
gen 6841
gen 6842
intro 6843
gen 6844
mp 6574 6615 6845
mp 697 6565 6846
intro 6847
imp 510 4377
all 6849
imp 6850 92
imp 510 6851
imp 6852 92
imp 6853 92
imp 375 6854
imp 6855 92
imp 6856 6709
imp 732 376
all 6858
imp 6859 92
imp 252 6860
imp 6861 92
imp 6862 92
imp 510 6863
imp 6864 92
imp 371 4377
all 6866
imp 6867 92
imp 510 6868
imp 6869 92
imp 6870 92
imp 252 6871
imp 6872 92
imp 6865 6873
all 6874
spec 396 20 1181
spec 6875 125 6876
spec 6857 0 6877
+ 140 439
= 448 6879
imp 6880 92
all 6881
imp 6882 92
imp 6883 92
all 6884
imp 6885 92
+ 140 1358
+ 436 959
= 6887 6888
imp 6889 92
all 6890
imp 6891 92
imp 6892 92
all 6893
imp 6894 92
imp 6733 6856
imp 6895 6896
+ 436 1464
+ 125 1270
= 6898 6899
imp 6900 92
all 6901
imp 6902 92
imp 6903 92
all 6904
imp 6905 92
imp 510 4401
all 6907
imp 6908 92
imp 732 6909
imp 6910 92
imp 6911 92
imp 375 6912
imp 6913 92
imp 6914 6760
imp 6906 6915
all 6916
* 1063 8
+ 140 6918
+ 125 1442
= 6919 6920
imp 6921 92
all 6922
imp 6923 92
imp 6924 92
all 6925
imp 6926 92
imp 375 6790
all 6928
imp 6929 92
imp 1083 6930
imp 6931 92
imp 6932 92
imp 371 6933
imp 6934 92
imp 6935 6798
imp 6927 6936
all 6937
all 6938
spec 532 125 1181
spec 6939 8 6940
spec 6917 20 6941
spec 6897 0 6942
imp 4487 313
+ 439 8
= 6945 140
imp 6946 92
all 6947
imp 6948 92
imp 6949 92
imp 606 6950
imp 6951 92
imp 1117 6952
imp 6953 92
imp 6944 6954
imp 6955 92
+ 20 1358
= 6957 6888
imp 6958 92
all 6959
imp 6960 92
imp 6961 92
all 6962
imp 6963 92
imp 6956 6964
imp 337 4514
= 348 436
imp 6967 92
all 6968
imp 6969 92
imp 6970 92
imp 347 6971
imp 6972 92
imp 343 6973
imp 6974 92
imp 6966 6975
imp 6976 92
+ 728 319
= 420 6978
imp 6979 92
all 6980
imp 6981 92
imp 6982 92
all 6983
imp 6984 92
imp 6977 6985
all 6986
spec 648 20 1181
spec 6987 125 6988
spec 6965 8 6989
mp 672 6990 1181
mp 6886 6943 6991
mp 527 6992 1181
mp 519 6878 6993
intro 6994
intro 6995
gen 6996
gen 6997
gen 6998
gen 6999
mp 686 6848 7000
intro 7001
imp 312 204
= 4742 140
imp 7004 92
imp 538 7005
imp 7006 92
imp 7007 92
all 7008
imp 7009 92
imp 318 7010
imp 7011 92
imp 7003 7012
imp 7013 92
imp 7014 92
all 7015
= 298 436
imp 7017 92
imp 297 7018
imp 7019 92
imp 7020 92
all 7021
imp 7022 92
imp 343 7023
imp 7024 92
imp 557 7025
imp 7026 92
imp 7027 92
all 7028
imp 7029 92
spec 565 20 1181
spec 7030 8 7031
+ 436 472
= 471 7033
imp 7034 92
all 7035
imp 7036 92
imp 7037 92
all 7038
imp 7039 92
spec 7038 0 1181
+ 8 73
+ 125 5712
= 7042 7043
spec 640 1 1181
= 420 0
+ 161 20
= 7047 0
* 125 1
+ 140 7049
= 0 7050
= 7050 0
= 7050 141
refl 7043
law 7054
subst 7053 5712 1 5714 7055
subst 7052 5246 125 5252 7056
subst 7051 7043 125 7057 7055
= 8 125
imp 312 7059
= 182 125
imp 7061 92
all 7062
imp 7063 92
+ 319 20
= 7065 140
imp 7066 92
all 7067
imp 7068 92
imp 7069 92
imp 7064 7070
imp 7071 92
imp 318 7072
imp 7073 92
imp 7060 7074
imp 7075 92
imp 650 337
= 160 436
imp 7078 92
imp 606 7079
imp 7080 92
imp 7081 92
all 7082
imp 7083 92
imp 656 7084
imp 7085 92
imp 7077 7086
imp 7087 92
imp 650 4514
+ 472 8
= 7090 436
imp 7091 92
all 7092
imp 7093 92
imp 7094 92
imp 538 7095
imp 7096 92
imp 656 7097
imp 7098 92
imp 7089 7099
imp 7100 92
imp 7101 7004
imp 7088 7102
imp 4487 337
= 10 728
imp 7105 92
all 7106
imp 7107 92
= 5798 728
imp 7109 92
imp 7108 7110
imp 7111 92
imp 7112 92
all 7113
imp 7114 92
imp 1117 7115
imp 7116 92
imp 7104 7117
imp 7118 92
imp 4487 2331
= 6945 728
imp 7121 92
all 7122
imp 7123 92
imp 7124 92
imp 606 7125
imp 7126 92
imp 1117 7127
imp 7128 92
imp 7120 7129
imp 7130 92
imp 7131 608
imp 7119 7132
all 7133
= 540 1075
imp 7135 92
imp 538 7136
imp 7137 92
imp 7138 92
all 7139
imp 7140 92
imp 318 7141
imp 7142 92
imp 534 7143
imp 7144 92
= 0 728
imp 312 7146
= 320 1075
imp 7148 92
all 7149
imp 7150 92
imp 7151 92
imp 297 7152
imp 7153 92
imp 318 7154
imp 7155 92
imp 7147 7156
imp 7157 92
= 298 728
imp 7158 7159
imp 7145 7160
all 7161
all 7162
spec 636 125 1181
spec 7163 20 7164
spec 7134 0 7165
spec 7103 8 7166
mp 7014 7167 1181
mp 7076 7168 1181
subst 7048 125 7043 7058 7169
+ 1678 8
= 0 7047
= 7047 45
refl 348
law 7174
subst 7173 73 1678 5989 7175
subst 7172 348 7171 7176 7175
+ 8 1678
= 28 45
spec 18 8 1181
spec 7179 1678 7180
= 420 28
refl 7042
law 7183
subst 7182 73 1678 5989 7184
subst 7046 7178 7171 7181 7185
subst 7046 7171 348 7177 7186
subst 7046 348 7043 7170 7187
mp 7044 7045 7188
intro 7189
mp 642 7041 7190
intro 7191
mp 7040 1181 7192
intro 7193
gen 7194
mp 7016 7032 7195
intro 7196
dne 7197
intro 7198
gen 7199
gen 7200
gen 7201
mp 649 7002 7202
intro 7203
imp 650 312
+ 597 0
= 7206 436
imp 7207 92
imp 606 7208
imp 7209 92
imp 7210 92
all 7211
imp 7212 92
imp 656 7213
imp 7214 92
imp 7205 7215
imp 7216 92
imp 7101 544
imp 7217 7218
imp 656 7219
imp 7131 611
imp 7119 7221
imp 1117 7222
all 7223
imp 7159 92
imp 297 7225
imp 7226 92
imp 7158 7227
imp 7145 7228
imp 318 7229
all 7230
all 7231
spec 630 125 1181
spec 7232 20 7233
spec 7224 8 7234
spec 7220 0 7235
mp 318 7236 6690
mp 551 7237 1181
mp 331 7238 1181
mp 299 1181 1181
intro 7240
intro 7241
mp 301 7239 7242
intro 7243
dne 7244
mp 299 1181 7245
intro 7246
+ 539 8
= 7248 0
mp 314 1181 1181
intro 7250
intro 7251
mp 330 1181 7252
intro 7253
dne 7254
mp 312 7255 1181
= 7248 16
= 539 0
= 539 1678
subst 7259 20 1 1181 5892
subst 7258 2414 1 2596 7260
refl 298
law 7262
subst 7257 72 1 7261 7263
subst 7249 5 0 4933 7264
subst 7249 0 125 7256 7265
mp 299 1181 7266
intro 7267
mp 714 7247 7268
intro 7269
dne 7270
intro 7271
intro 7272
gen 7273
gen 7274
gen 7275
gen 7276
mp 637 7204 7277
intro 7278
mp 548 1181 1181
intro 7280
intro 7281
mp 550 1181 7282
intro 7283
dne 7284
mp 318 7285 1181
= 7248 140
imp 7287 92
imp 660 7288
imp 7289 92
= 661 436
imp 7291 92
all 7292
imp 7293 92
imp 7294 92
imp 660 7295
imp 7296 92
imp 596 7292
imp 7298 92
+ 988 0
= 7300 728
imp 7301 92
imp 7108 7302
imp 7303 92
imp 651 92
imp 2729 7305
+ 597 8
= 7307 436
imp 7308 92
imp 3466 7309
imp 7310 92
+ 988 20
= 7312 728
imp 7313 92
imp 3511 7314
imp 7315 92
+ 437 0
= 7317 728
imp 7318 92
imp 7108 7319
imp 7320 92
imp 3035 614
imp 7322 92
imp 7321 7323
imp 7316 7324
+ 1018 125
= 7326 1075
imp 7327 92
imp 3528 7328
imp 7329 92
= 10 1075
imp 7331 92
all 7332
imp 7333 92
+ 1358 0
= 7335 1075
imp 7336 92
imp 7334 7337
imp 7338 92
= 436 8
imp 2729 92
imp 7340 7341
imp 7342 92
imp 7339 7343
imp 7330 7344
all 7345
= 592 1063
imp 7347 92
all 7348
imp 7349 92
+ 1144 20
= 7351 1063
imp 7352 92
imp 7350 7353
imp 7354 92
= 10 1063
imp 7356 92
all 7357
imp 7358 92
+ 1464 0
= 7360 1063
imp 7361 92
imp 7359 7362
imp 7363 92
= 728 8
imp 7365 614
imp 7366 92
imp 7364 7367
imp 7355 7368
all 7369
all 7370
= 592 1050
imp 7372 92
all 7373
imp 7374 92
* 1063 125
+ 7376 20
= 7377 1050
imp 7378 92
imp 7375 7379
imp 7380 92
= 10 1050
imp 7382 92
all 7383
imp 7384 92
+ 6918 0
= 7386 1050
imp 7387 92
imp 7385 7388
imp 7389 92
imp 7390 616
imp 7381 7391
all 7392
all 7393
all 7394
= 598 1058
imp 7396 92
imp 596 7397
imp 7398 92
= 607 1058
imp 7400 92
imp 606 7401
imp 7402 92
imp 7403 616
imp 7399 7404
all 7405
all 7406
all 7407
all 7408
spec 623 436 1181
spec 7409 140 7410
spec 7395 125 7411
spec 7371 8 7412
spec 7346 0 7413
spec 7325 20 7414
mp 7311 7415 1181
mp 7299 7416 1181
mp 651 1181 1181
intro 7418
intro 7419
mp 7306 7417 7420
intro 7421
dne 7422
subst 7304 8 20 7423 1181
intro 7424
mp 596 1181 1181
mp 7291 7426 1181
intro 7427
mp 7299 7425 7428
mp 602 1181 7429
intro 7430
gen 7431
mp 7293 1181 7432
intro 7433
dne 7434
intro 7435
mp 7294 1181 1181
intro 7437
intro 7438
mp 7296 1181 7439
intro 7440
dne 7441
mp 7294 7436 7442
intro 7443
mp 660 1181 1181
intro 7445
intro 7446
mp 7296 1181 7447
intro 7448
dne 7449
mp 660 7444 7450
intro 7451
imp 650 1032
imp 656 7297
imp 7454 92
imp 7453 7455
mp 7454 1181 1181
intro 7457
intro 7458
mp 7456 1181 7459
intro 7460
dne 7461
mp 656 7462 1181
mp 7297 7452 7463
intro 7464
mp 541 1181 1181
intro 7466
intro 7467
mp 543 1181 7468
intro 7469
dne 7470
mp 541 7465 7471
intro 7472
mp 538 1181 1181
intro 7474
intro 7475
mp 543 1181 7476
intro 7477
dne 7478
mp 538 7473 7479
intro 7480
mp 544 7481 1181
mp 7290 1181 7482
intro 7483
gen 7484
mp 546 7286 7485
intro 7486
dne 7487
intro 7488
intro 7489
intro 7490
gen 7491
gen 7492
gen 7493
gen 7494
mp 631 7279 7495
intro 7496
= 436 206
imp 7498 92
all 7499
spec 268 140 1181
= 263 275
imp 7502 92
all 7503
imp 7504 92
= 263 570
imp 7506 92
all 7507
imp 7508 92
= 571 8
imp 7510 92
all 7511
imp 7512 92
imp 7513 267
imp 7509 7514
imp 121 267
imp 343 7516
all 7517
spec 138 54 1181
spec 7518 181 7519
spec 7515 140 7520
imp 115 273
spec 188 1 1181
spec 7522 20 7523
mp 6683 7524 6685
mp 7505 7521 7525
intro 7426
intro 7527
mp 601 1181 7528
intro 7529
dne 7530
mp 596 7526 7531
mp 1117 7501 7532
= 140 20
imp 612 92
imp 7534 7535
imp 7536 92
= 571 9
imp 7538 92
all 7539
imp 7540 92
* 206 140
+ 7542 125
= 7543 728
imp 7544 92
imp 7541 7545
imp 7546 92
* 206 20
+ 7548 8
= 7549 728
imp 7550 92
imp 186 7551
imp 7552 92
= 126 436
imp 7554 92
all 7555
imp 7556 92
= 436 0
imp 2325 7558
imp 2330 7559
spec 227 140 1181
spec 7560 20 7561
= 592 181
imp 7563 92
all 7564
imp 7565 92
* 9 125
+ 7567 20
= 7568 1075
+ 61 140
= 7570 1075
imp 7571 6640
imp 7569 7572
imp 7566 7573
= 571 275
imp 7575 92
all 7576
imp 7577 92
* 181 8
+ 7579 125
= 7580 1063
* 181 0
+ 7582 436
= 7583 1063
imp 7584 217
imp 7581 7585
imp 7578 7586
all 7587
= 3537 570
imp 7589 92
all 7590
imp 7591 92
+ 5027 140
= 7593 1050
+ 280 20
= 7595 1050
imp 7596 217
imp 7594 7597
imp 7592 7598
all 7599
all 7600
= 578 1058
= 581 1058
imp 7603 217
imp 7602 7604
imp 576 7605
all 7606
all 7607
all 7608
= 578 1045
= 581 1045
imp 7611 217
imp 7610 7612
imp 576 7613
all 7614
all 7615
all 7616
all 7617
spec 590 728 1181
spec 7618 0 7619
spec 7609 8 7620
spec 7601 125 7621
spec 7588 20 7622
spec 7574 140 7623
mp 186 7624 1181
mp 7550 7625 1181
mp 7544 7626 1181
mp 3432 7562 7627
= 3537 181
imp 7629 92
all 7630
imp 7631 92
* 9 436
+ 7633 140
= 7634 1075
+ 61 20
= 7636 1075
imp 7637 2325
imp 7635 7638
imp 7632 7639
= 3572 275
imp 7641 92
all 7642
imp 7643 92
+ 7579 436
= 7645 1063
+ 7582 125
= 7647 1063
imp 7648 217
imp 7646 7649
imp 7644 7650
all 7651
= 3625 570
imp 7653 92
all 7654
imp 7655 92
+ 5027 728
= 7657 1050
imp 7658 7597
imp 7656 7659
all 7660
all 7661
spec 7609 125 7620
spec 7662 8 7663
spec 7652 140 7664
spec 7640 20 7665
mp 7541 7666 1181
mp 7544 7667 1181
mp 7550 7668 1181
mp 7557 7628 7669
mp 7534 1181 7670
+ 7542 8
= 7543 7672
= 4898 45
imp 7674 7534
= 4776 16
imp 7676 7340
all 7677
spec 49 125 1181
spec 7678 8 7679
spec 7675 7542 7680
= 7634 0
= 1075 0
= 7568 7636
refl 140
law 7685
subst 2331 140 20 7670 7686
refl 7549
law 7688
subst 7684 20 140 7687 7689
= 0 7568
subst 7691 7549 728 1181 7689
subst 7683 7549 7672 7690 7692
subst 7682 728 7672 7693 1181
mp 7673 7681 7694
mp 612 7671 7695
intro 7696
intro 7697
mp 7550 1181 1181
intro 7699
intro 7700
mp 7552 1181 7701
intro 7702
dne 7703
mp 7550 7698 7704
intro 7705
mp 186 1181 1181
intro 7707
intro 7708
mp 7552 1181 7709
intro 7710
dne 7711
mp 186 7706 7712
intro 7713
+ 3687 20
= 7715 1075
imp 7716 92
imp 2343 7717
imp 7718 92
subst 7719 436 206 1181 1181
mp 7553 7714 7720
intro 7721
mp 7544 1181 1181
intro 7723
intro 7724
mp 7546 1181 7725
intro 7726
dne 7727
mp 7544 7722 7728
intro 7729
mp 7541 1181 1181
intro 7731
intro 7732
mp 7546 1181 7733
intro 7734
dne 7735
mp 7541 7730 7736
intro 7737
= 3537 8
imp 7739 92
all 7740
imp 7741 92
+ 1307 140
= 7743 1075
imp 7744 92
imp 7742 7745
imp 7746 92
subst 7747 436 206 1181 1181
mp 7547 7738 7748
mp 7537 1181 7749
intro 7750
gen 7751
mp 7500 7533 7752
intro 7753
dne 7754
intro 7755
intro 7756
gen 7757
gen 7758
gen 7759
gen 7760
gen 7761
gen 7762
mp 624 7497 7763
intro 7764
* 572 20
+ 7766 140
s 7767
+ 7768 0
= 7769 7767
imp 7770 92
all 7771
imp 7772 92
spec 194 578 1181
* 572 8
+ 7775 125
+ 7776 0
= 7777 7767
imp 7778 92
all 7779
imp 7780 92
= 7769 7776
imp 7782 92
all 7783
imp 7784 92
* 3571 125
+ 7786 436
s 7787
+ 7788 0
+ 5294 140
= 7789 7790
imp 7791 92
all 7792
imp 7793 92
+ 7790 0
= 7795 8
imp 7796 92
all 7797
imp 7798 92
= 7789 8
imp 7800 92
all 7801
imp 7802 92
imp 7799 7803
imp 7794 7804
* 3624 140
+ 7806 728
s 7807
+ 7808 0
= 7809 20
imp 7810 92
all 7811
imp 7812 92
= 7809 8
imp 7814 92
all 7815
imp 7816 92
imp 121 7817
imp 7813 7818
all 7819
s 578
spec 138 7821 1181
spec 7820 581 7822
spec 7805 578 7823
+ 7766 572
+ 7825 0
= 7826 7776
imp 7827 92
all 7828
imp 7829 92
= 7769 7825
imp 7831 92
all 7832
imp 7833 92
+ 7786 3571
= 7789 7835
imp 7836 92
all 7837
imp 7838 92
+ 7835 0
= 7840 8
imp 7841 92
all 7842
imp 7843 92
imp 7844 7803
imp 7839 7845
+ 577 570
spec 7820 7847 7822
spec 7846 581 7848
+ 7766 570
+ 7850 0
= 7851 7825
imp 7852 92
all 7853
imp 7854 92
= 7769 7850
imp 7856 92
all 7857
imp 7858 92
+ 7786 572
= 7789 7860
imp 7861 92
all 7862
imp 7863 92
+ 7860 0
= 7865 8
imp 7866 92
all 7867
imp 7868 92
imp 7869 7803
imp 7864 7870
+ 577 275
spec 7820 7872 7822
spec 7871 7847 7873
= 7821 7872
= 7768 0
imp 7876 7803
spec 123 7821 1181
spec 7877 7872 7878
= 0 7850
addS 577 125
law 7881
refl 7872
law 7883
subst 7880 7872 7821 7882 7884
mp 7875 7879 7885
mp 7859 7874 7886
+ 7766 0
= 7888 7766
imp 7889 92
all 7890
imp 7891 92
+ 7786 0
= 7893 7786
imp 7894 92
all 7895
imp 7896 92
+ 7786 8
= 7865 7898
imp 7899 92
all 7900
imp 7901 92
imp 7742 7902
imp 7897 7903
+ 7806 0
= 7905 7806
imp 7906 92
all 7907
imp 7908 92
+ 7806 20
+ 7910 0
+ 7806 8
= 7911 7912
imp 7913 92
all 7914
imp 7915 92
imp 121 7916
imp 7909 7917
all 7918
* 3641 436
+ 7920 0
= 7921 125
imp 7922 92
all 7923
imp 7924 92
+ 7920 20
+ 7926 0
= 7927 148
imp 7928 92
all 7929
imp 7930 92
imp 121 7931
imp 7925 7932
all 7933
all 7934
spec 157 577 1181
spec 7935 577 7936
spec 7919 275 7937
spec 7904 570 7938
spec 110 577 1181
mp 7892 7939 7940
mp 576 7941 1181
mp 7855 7887 7942
mp 7834 7849 7943
+ 7775 0
= 7945 7776
imp 7946 92
all 7947
imp 7948 92
= 7826 7775
imp 7950 92
all 7951
imp 7952 92
= 7840 5294
imp 7954 92
all 7955
imp 7956 92
= 5295 8
imp 7958 92
all 7959
imp 7960 92
imp 7961 7844
imp 7957 7962
+ 7806 3624
+ 7964 0
= 7965 20
imp 7966 92
all 7967
imp 7968 92
= 7965 8
imp 7970 92
all 7971
imp 7972 92
imp 121 7973
imp 7969 7974
all 7975
spec 138 7847 1181
spec 7976 580 7977
spec 7963 581 7978
* 572 181
+ 7980 0
= 7981 7775
imp 7982 92
all 7983
imp 7984 92
= 7826 7980
imp 7986 92
all 7987
imp 7988 92
* 3571 275
= 7840 7990
imp 7991 92
all 7992
imp 7993 92
+ 7990 0
= 7995 8
imp 7996 92
all 7997
imp 7998 92
imp 7999 7844
imp 7994 8000
* 570 9
spec 7976 8002 7977
spec 8001 580 8003
= 7847 8002
= 7825 0
imp 8006 7844
spec 123 7847 1181
spec 8007 8002 8008
= 0 7980
mulS 570 8
law 8011
refl 8002
law 8013
subst 8010 8002 7847 8012 8014
mp 8005 8009 8015
mp 7989 8004 8016
= 3537 572
imp 8018 92
all 8019
imp 8020 92
= 3572 3571
imp 8022 92
all 8023
imp 8024 92
* 3571 8
= 7995 8026
imp 8027 92
all 8028
imp 8029 92
imp 2343 8030
imp 8025 8031
= 3625 3624
imp 8033 92
all 8034
imp 8035 92
* 3624 8
= 5308 8037
imp 8038 92
all 8039
imp 8040 92
imp 121 8041
imp 8036 8042
all 8043
* 3641 20
+ 8045 0
= 8046 161
imp 8047 92
all 8048
imp 8049 92
imp 121 8050
imp 3646 8051
all 8052
all 8053
spec 170 570 1181
spec 8054 570 8055
spec 8044 9 8056
spec 8032 0 8057
spec 110 570 1181
mp 8021 8058 8059
mp 199 8060 1181
mp 7985 8017 8061
mp 7953 7979 8062
= 581 581
spec 7947 20 1181
refl 581
law 8066
mp 8064 8065 8067
intro 8068
mp 7949 8063 8069
mp 7830 7944 8070
mp 7785 7824 8071
= 581 578
= 7776 0
imp 8074 7799
spec 123 581 1181
spec 8075 578 8076
= 0 7767
refl 578
law 8079
subst 8078 578 436 1181 8080
subst 8074 436 578 8081 1181
mp 8073 8077 8082
mp 7781 8072 8083
mp 7773 7774 8084
intro 8085
mp 199 8086 5336
intro 8087
dne 8088
intro 8089
intro 8090
intro 8091
gen 8092
gen 8093
gen 8094
gen 8095
gen 8096
gen 8097
mp 591 7765 8098
intro 8099
imp 2334 92
spec 223 0 1181
spec 222 8 8102
imp 134 92
imp 8104 2348
spec 219 8 1181
spec 8105 0 8106
mp 213 8107 1181
mp 217 8103 8108
mp 121 1181 3490
intro 8110
mp 8101 8109 8111
intro 8112
gen 8113
gen 8114
mp 569 8100 8115
intro 8116
= 298 140
imp 8118 92
imp 297 8119
imp 8120 92
imp 8121 92
all 8122
imp 8123 92
imp 8124 92
all 8125
imp 8126 92
imp 267 8127
spec 310 8 1181
spec 8128 0 8129
mp 267 8130 5703
imp 7016 92
imp 650 204
imp 611 92
all 8134
imp 8135 92
imp 656 8136
imp 8137 92
imp 8133 8138
imp 8139 92
imp 8140 92
all 8141
imp 8142 92
spec 8141 8 1181
imp 544 7217
imp 611 7119
all 8146
imp 7227 7145
all 8148
all 8149
spec 555 125 1181
spec 8150 20 8151
spec 8147 8 8152
spec 8145 0 8153
mp 302 8154 1181
mp 551 8144 8155
intro 8156
mp 8143 1181 8157
intro 8158
gen 8159
mp 304 1181 8160
intro 8161
dne 8162
mp 8132 1181 8163
intro 8164
gen 8165
mp 307 8131 8166
intro 8167
dne 8168
mp 564 1181 8169
intro 8170
imp 204 3058
* 8 1
+ 8173 0
= 8174 20
imp 8175 92
imp 347 8176
imp 8177 92
imp 8178 92
all 8179
imp 8180 92
imp 267 8181
imp 8182 92
imp 8172 8183
imp 8184 92
spec 562 1 1181
intro 3064
mp 8172 1181 8187
spec 4510 0 4511
mp 267 8189 1181
mp 2885 8190 5626
intro 8191
dne 8192
intro 8193
mp 8182 8188 8194
intro 8195
mp 8185 8186 8196
intro 8197
mp 564 1181 8198
intro 8199
mp 205 8171 8200
intro 8201
dne 8202
gen 8203
gen 8204
mp 566 8117 8205
intro 8206
spec 4510 20 4511
= 263 181
imp 8209 92
all 8210
imp 8211 92
imp 199 267
imp 8212 8213
spec 7518 206 7519
spec 8214 20 8215
spec 7522 0 7523
mp 115 8217 5698
mp 273 8216 8218
mp 301 1181 6694
intro 8220
dne 8221
mp 297 8219 8222
mp 318 8208 8223
subst 313 20 1 1181 3675
mp 6678 8224 8225
intro 8226
dne 8227
intro 8228
mp 534 1181 8229
spec 545 0 1181
mp 302 8231 1181
intro 8232
intro 8233
mp 548 8230 8234
intro 8235
intro 8236
gen 8237
gen 8238
gen 8239
gen 8240
mp 556 8207 8241
intro 8242
+ 125 72
+ 1 73
= 8244 8245
imp 8246 92
all 8247
imp 8248 92
imp 8249 92
all 8250
imp 8251 92
spec 434 0 1181
spec 433 8 8253
+ 140 72
= 8255 8245
imp 8256 92
all 8257
imp 8258 92
imp 8259 92
all 8260
imp 8261 92
+ 140 73
= 8244 8263
imp 8264 92
all 8265
imp 8266 92
imp 8267 92
all 8268
imp 8269 92
+ 140 161
+ 436 319
= 8271 8272
imp 8273 92
all 8274
imp 8275 92
imp 8276 92
all 8277
imp 8278 92
+ 436 161
+ 20 319
= 8280 8281
imp 8282 92
all 8283
imp 8284 92
imp 8285 92
all 8286
imp 8287 92
= 8271 8281
imp 8289 92
all 8290
imp 8291 92
imp 8292 92
all 8293
imp 8294 92
imp 8288 8295
imp 8279 8296
+ 436 470
= 8298 482
imp 8299 92
all 8300
imp 8301 92
imp 8302 92
all 8303
imp 8304 92
= 8298 473
imp 8306 92
all 8307
imp 8308 92
imp 8309 92
all 8310
imp 8311 92
imp 480 8312
imp 8305 8313
all 8314
spec 468 0 1181
spec 467 8 8316
spec 8315 20 8317
spec 8297 1 8318
+ 125 73
= 8255 8320
imp 8321 92
all 8322
imp 8323 92
imp 8324 92
all 8325
imp 8326 92
= 420 8272
imp 8328 92
all 8329
imp 8330 92
imp 8331 92
all 8332
imp 8333 92
imp 8288 8334
spec 492 0 1181
spec 491 20 8336
spec 8335 8 8337
+ 436 1358
+ 20 959
= 8339 8340
imp 8341 92
all 8342
imp 8343 92
imp 8344 92
all 8345
imp 8346 92
imp 8347 8288
imp 5833 8348
= 319 728
imp 8350 92
all 8351
imp 8352 92
+ 125 1464
+ 20 1270
= 8354 8355
imp 8356 92
all 8357
imp 8358 92
imp 8359 92
all 8360
imp 8361 92
imp 8362 480
imp 8353 8363
all 8364
spec 502 0 1181
spec 501 125 8366
spec 8365 20 8367
spec 8349 8 8368
mp 516 1181 1181
intro 8370
intro 8371
mp 518 1181 8372
intro 8373
dne 8374
mp 515 8375 5392
intro 8376
dne 8377
mp 375 8369 8378
mp 447 8379 1181
mp 8327 8338 8380
mp 8270 8319 8381
spec 505 0 1181
spec 504 20 8383
mp 518 1181 5399
intro 8385
dne 8386
mp 371 8384 8387
mp 8262 8382 8388
mp 8252 8254 8389
mp 252 1181 8390
mp 375 1181 8378
imp 732 371
imp 510 8393
all 8394
imp 8395 92
imp 5833 8396
imp 8397 92
imp 8398 92
imp 873 8399
mp 8398 1181 1181
intro 8401
intro 8402
mp 8400 1181 8403
intro 8404
dne 8405
mp 8395 1181 1181
intro 8407
intro 8408
mp 8397 8406 8409
intro 8410
dne 8411
spec 8394 0 8412
+ 436 72
= 8414 8245
imp 8415 92
all 8416
imp 8417 92
imp 8418 92
all 8419
imp 8420 92
spec 433 125 8253
= 8414 8263
imp 8423 92
all 8424
imp 8425 92
imp 8426 92
all 8427
imp 8428 92
+ 728 161
= 8430 8272
imp 8431 92
all 8432
imp 8433 92
imp 8434 92
all 8435
imp 8436 92
= 8430 8281
imp 8438 92
all 8439
imp 8440 92
imp 8441 92
all 8442
imp 8443 92
imp 8288 8444
imp 8437 8445
+ 1075 470
= 8447 482
imp 8448 92
all 8449
imp 8450 92
imp 8451 92
all 8452
imp 8453 92
= 8447 473
imp 8455 92
all 8456
imp 8457 92
imp 8458 92
all 8459
imp 8460 92
imp 480 8461
imp 8454 8462
all 8463
spec 467 125 8316
spec 8464 20 8465
spec 8446 1 8466
+ 436 73
= 8255 8468
imp 8469 92
all 8470
imp 8471 92
imp 8472 92
all 8473
imp 8474 92
spec 8335 125 8337
= 6898 8355
imp 8477 92
all 8478
imp 8479 92
imp 8480 92
all 8481
imp 8482 92
imp 8483 8288
imp 4391 8484
+ 125 6918
+ 20 1442
= 8486 8487
imp 8488 92
all 8489
imp 8490 92
imp 8491 92
all 8492
imp 8493 92
imp 8494 480
imp 5478 8495
all 8496
spec 501 140 8366
spec 8497 20 8498
spec 8485 125 8499
mp 510 8500 1181
+ 140 959
= 8339 8502
imp 8503 92
all 8504
imp 8505 92
imp 8506 92
all 8507
imp 8508 92
+ 728 1464
= 8510 8355
imp 8511 92
all 8512
imp 8513 92
imp 8514 92
all 8515
imp 8516 92
+ 20 1464
+ 728 1270
= 8518 8519
imp 8520 92
all 8521
imp 8522 92
imp 8523 92
all 8524
imp 8525 92
imp 8517 8526
+ 20 6918
= 8528 6920
imp 8529 92
all 8530
imp 8531 92
imp 8532 92
all 8533
imp 8534 92
imp 8494 8535
all 8536
spec 492 140 1181
spec 8537 125 8538
spec 8527 20 8539
mp 8509 8540 1181
mp 6895 8501 8541
mp 8475 8476 8542
mp 8429 8467 8543
mp 371 8384 1181
mp 8262 8544 8545
mp 8421 8422 8546
mp 375 8413 8547
mp 510 8548 1181
intro 8549
intro 8550
gen 8551
mp 521 8392 8552
intro 8553
mp 524 8391 8554
intro 8555
intro 8556
intro 8557
gen 8558
gen 8559
gen 8560
gen 8561
mp 533 8243 8562
intro 8563
+ 1 472
= 471 8565
imp 8566 92
all 8567
imp 8568 92
imp 8569 92
all 8570
imp 8571 92
+ 20 7049
= 8573 421
imp 8574 92
all 8575
imp 8576 92
spec 8570 1 1181
+ 8 5712
= 8579 8245
spec 8575 0 1181
= 8573 0
+ 1 161
= 0 8583
= 8583 0
+ 1 1678
spec 6 1678 1181
= 8583 5
refl 8245
law 8589
subst 8588 73 1678 5989 8590
subst 8585 8586 1678 8587 8591
subst 8584 8245 1678 8592 8590
subst 4324 1678 8245 8593 5989
subst 613 73 8245 8594 5721
= 8573 28
refl 8579
law 8597
subst 8596 5712 1 5714 8598
subst 8582 2775 8 2777 8599
subst 8582 8 8245 8595 8600
mp 8580 8581 8601
intro 8602
mp 8577 8578 8603
intro 8604
mp 8572 1181 8605
intro 8606
gen 8607
mp 431 1181 8608
intro 8609
dne 8610
intro 8611
gen 8612
gen 8613
mp 506 8564 8614
intro 8615
+ 125 959
= 6887 8617
imp 8618 92
all 8619
imp 8620 92
imp 8621 92
all 8622
imp 8623 92
+ 140 1270
= 6898 8625
imp 8626 92
all 8627
imp 8628 92
imp 8629 92
all 8630
imp 8631 92
+ 728 6918
+ 436 1442
= 8633 8634
imp 8635 92
all 8636
imp 8637 92
imp 8638 92
all 8639
imp 8640 92
* 1075 539
+ 436 8642
= 8643 8625
imp 8644 92
all 8645
imp 8646 92
spec 8639 72 1181
* 728 72
+ 140 8649
* 728 73
+ 125 8651
= 8650 8652
spec 8645 73 1181
= 8643 0
* 1808 8
+ 140 8656
* 4626 20
+ 436 8658
= 8659 0
+ 436 1808
= 8661 0
= 6887 0
+ 125 4497
* 4626 8
+ 140 8665
= 8666 0
+ 1790 125
* 1075 161
+ 140 8669
= 0 8670
= 8670 0
+ 125 1790
spec 5240 1790 5241
= 8670 141
= 8669 0
* 728 1678
* 1075 894
= 8678 0
* 0 1808
* 8 4626
= 8681 62
spec 4799 20 4800
refl 8680
law 8684
subst 8682 1808 1756 8683 8685
* 1291 20
* 4758 0
* 8 1270
= 8688 8689
spec 88 728 1671
spec 8690 20 8691
* 959 20
* 1464 125
= 8694 3687
refl 8693
law 8696
subst 8695 959 1291 4801 8697
= 0 8694
* 6918 0
* 1063 62
= 8700 8701
all 8702
spec 89 728 1181
spec 8703 0 8704
spec 1830 20 8705
subst 8699 8693 8677 8706 8697
subst 8679 8693 8687 8698 8707
subst 8679 8687 8680 8692 8708
subst 8679 8680 1790 8686 8709
= 8669 1270
refl 8651
law 8712
subst 8711 73 1678 5989 8713
subst 8676 8677 1790 8710 8714
refl 8652
law 8716
subst 8675 8651 1790 8715 8717
subst 8672 8673 8668 8674 8718
subst 8671 8652 8668 8719 8717
= 8666 141
= 8665 0
* 1756 0
* 125 1075
* 8724 8
= 8725 0
* 20 1291
* 125 4758
= 8728 0
* 1678 728
spec 6453 728 6454
* 73 728
* 161 1075
= 8733 4798
refl 8732
law 8735
subst 8734 73 1678 5989 8736
= 0 8733
spec 1688 728 6462
subst 8738 8732 8727 8739 8736
subst 8729 8732 8730 8737 8740
subst 8729 8730 1790 8731 8741
* 20 959
* 125 1464
= 8744 319
refl 8743
law 8746
subst 8745 959 1291 4801 8747
* 8724 0
* 125 1270
= 8749 8750
spec 1921 728 1922
spec 8751 0 8752
subst 8726 8743 8727 8748 8753
subst 8726 8727 1790 8742 8754
= 8665 67
refl 4497
law 8757
subst 8756 1808 1756 8683 8758
subst 8722 8723 1790 8755 8759
refl 8664
law 8761
subst 8721 4497 1790 8760 8762
subst 8667 8673 8668 8674 8763
subst 8667 8668 8652 8720 8764
+ 140 67
= 6887 8766
= 0 4626
refl 1808
law 8769
subst 8768 1808 436 1181 8770
refl 440
law 8772
subst 8767 436 1808 8771 8773
subst 8663 8664 8652 8765 8774
subst 8662 440 8652 8775 1181
+ 436 1678
= 8659 8777
refl 8657
law 8779
subst 8778 1808 436 1181 8780
subst 8660 438 8652 8776 8781
+ 1757 140
= 0 8659
+ 140 1757
spec 4777 1757 4778
= 8659 2317
= 8658 0
* 1756 8
* 8724 20
= 8790 0
* 20 1565
* 125 4764
= 8793 0
* 887 728
= 5413 6467
spec 1689 20 1690
spec 8796 728 8797
* 72 728
* 539 1075
= 8800 4798
refl 8799
law 8802
subst 8801 72 887 5885 8803
= 0 8800
= 705 6409
spec 1921 8 1922
spec 8806 728 8807
subst 8805 8799 8792 8808 8803
subst 8794 8799 8795 8804 8809
subst 8794 8795 1757 8798 8810
* 20 1358
* 125 3630
= 8813 319
spec 4799 8 4800
refl 8812
law 8816
subst 8814 1358 1565 8815 8817
spec 8751 8 8752
subst 8791 8812 8792 8818 8819
subst 8791 8792 1757 8811 8820
= 8658 1678
refl 8656
law 8823
subst 8822 1808 1756 8683 8824
subst 8788 8789 1757 8821 8825
subst 8787 8656 1757 8826 8780
subst 8660 8785 8783 8786 8827
subst 8784 8657 8783 8828 8780
= 8643 2317
= 8642 0
* 1075 752
= 8832 0
* 20 4626
= 8834 73
refl 1809
law 8836
subst 8835 1808 1756 8683 8837
* 1565 20
* 4764 0
* 20 1270
= 8840 8841
spec 1689 728 1690
spec 8842 20 8843
* 3630 125
= 8845 3687
refl 1822
law 8847
subst 8846 1358 1565 8815 8848
= 0 8845
* 3630 0
* 1075 73
= 8851 8852
spec 8703 8 8704
spec 8853 20 8854
subst 8850 1822 1803 8855 8848
subst 8833 1822 8839 8849 8856
subst 8833 8839 1809 8844 8857
subst 8833 1809 1757 8838 8858
= 8642 1270
refl 8649
law 8861
subst 8860 72 887 5885 8862
subst 8831 1803 1757 8859 8863
refl 8650
law 8865
subst 8830 8649 1757 8864 8866
subst 8655 8785 8783 8786 8867
subst 8655 8783 8657 8829 8868
subst 8655 8657 8652 8782 8869
mp 8653 8654 8870
intro 8871
mp 8647 8648 8872
intro 8873
mp 8641 1181 8874
intro 8875
gen 8876
mp 443 1181 8877
intro 8878
dne 8879
mp 8632 1181 8880
intro 8881
gen 8882
mp 446 1181 8883
intro 8884
dne 8885
mp 8624 1181 8886
intro 8887
gen 8888
mp 496 1181 8889
intro 8890
dne 8891
intro 8892
intro 8893
gen 8894
gen 8895
gen 8896
gen 8897
mp 503 8616 8898
intro 8899
spec 6893 0 1181
= 473 471
spec 6881 8 1181
+ 140 1305
= 0 8904
refl 471
law 8906
subst 8905 471 473 1181 8907
mp 8902 8903 8908
intro 8909
mp 6883 8901 8910
intro 8911
mp 6895 1181 8912
intro 8913
gen 8914
mp 476 1181 8915
intro 8916
dne 8917
mp 6886 1181 8918
intro 8919
gen 8920
mp 479 1181 8921
intro 8922
dne 8923
intro 8924
gen 8925
gen 8926
gen 8927
mp 493 8900 8928
intro 8929
= 8339 8617
imp 8931 92
all 8932
imp 8933 92
imp 8934 92
all 8935
imp 8936 92
= 8510 8625
imp 8938 92
all 8939
imp 8940 92
imp 8941 92
all 8942
imp 8943 92
+ 1075 6918
= 8945 8634
imp 8946 92
all 8947
imp 8948 92
imp 8949 92
all 8950
imp 8951 92
* 1050 8
+ 1063 8953
* 1050 0
+ 728 8955
= 8954 8956
imp 8957 92
all 8958
imp 8959 92
imp 8960 92
all 8961
imp 8962 92
* 1063 146
+ 1075 8964
= 8965 8634
imp 8966 92
all 8967
imp 8968 92
spec 8961 148 1181
* 1075 148
+ 728 8971
* 1075 28
+ 140 8973
= 8972 8974
spec 8967 28 1181
= 8965 0
+ 728 4626
+ 8978 1464
+ 1075 1216
+ 8980 3647
= 8981 0
+ 436 3630
+ 8983 1464
+ 728 7376
+ 8985 3647
= 8986 0
+ 6898 3630
+ 728 3647
+ 8989 7376
= 8990 0
+ 8625 3630
+ 436 6918
+ 8993 7376
= 8994 0
+ 4764 140
+ 4798 8996
* 1063 148
+ 436 8998
= 0 8999
= 8999 0
+ 4798 4764
+ 140 9002
* 8 1063
* 125 1063
+ 9004 9005
+ 436 9006
= 9007 0
+ 140 4764
+ 4798 9009
+ 436 9005
+ 9004 9011
+ 9004 0
= 9012 9013
spec 4777 4764 4778
refl 9010
law 9016
subst 9014 9009 8996 9015 9017
+ 436 9013
+ 9004 2317
= 9019 9020
spec 4875 4798 4876
spec 9021 4764 9022
subst 9008 9010 8997 9018 9023
= 8999 2317
= 8998 0
* 1075 45
+ 8 125
* 1063 9028
= 9029 0
+ 1270 3630
+ 6918 7376
= 9032 0
+ 4798 3630
+ 9004 7376
= 9035 9013
* 0 1063
= 1442 9037
spec 69 1075 1181
spec 9038 20 9039
refl 9034
law 9041
subst 9036 3630 4764 9040 9042
+ 0 7376
= 9032 9044
spec 9038 0 9039
refl 9031
law 9047
subst 9045 1270 4798 9046 9048
subst 9033 9034 9002 9043 9049
* 1063 11
+ 6918 1442
= 9051 9052
* 1050 11
+ 8953 8955
= 9054 9055
all 9056
spec 77 1075 1181
spec 9057 0 9058
spec 9053 20 9059
subst 9030 9031 9002 9050 9060
= 8998 1442
= 126 4972
spec 18 20 1181
spec 9063 0 9064
refl 8973
law 9066
subst 9062 28 45 9065 9067
subst 9026 9027 9002 9061 9068
refl 8974
law 9070
subst 9025 8973 9002 9069 9071
subst 9001 9003 8997 9024 9072
subst 9000 8974 8997 9073 9071
+ 4798 140
+ 9075 4764
+ 9004 436
+ 9077 9005
= 9078 0
+ 9077 0
= 9080 9020
+ 5505 8
+ 9082 0
+ 5505 11
= 9083 9084
all 9085
spec 26 4798 1181
spec 9086 140 9087
spec 9081 4764 9088
subst 9079 9010 8997 9018 9089
+ 9075 3630
+ 9077 7376
= 9092 9080
refl 9091
law 9094
subst 9093 3630 4764 9040 9095
= 8994 9044
= 8993 0
+ 140 4798
spec 4777 4798 4778
= 8993 2317
refl 8625
law 9102
subst 9101 1270 4798 9046 9103
subst 9098 9099 9075 9100 9104
refl 8992
law 9106
subst 9097 8625 9075 9105 9107
subst 8995 9091 9076 9096 9108
subst 8995 9076 8997 9090 9109
subst 8995 8997 8974 9074 9110
= 8990 9044
refl 8988
law 9113
subst 9112 6898 8625 1181 9114
subst 8991 8992 8974 9111 9115
+ 4764 436
+ 4758 9117
= 0 8990
+ 4840 4764
+ 4848 728
+ 9121 9005
= 9122 0
+ 436 4764
+ 4758 9124
+ 728 9005
+ 4848 9126
= 9127 4850
+ 0 728
= 2326 9129
spec 18 436 1181
spec 9130 4764 9131
refl 9125
law 9133
subst 9128 9124 9117 9132 9134
+ 9121 0
+ 4848 2326
= 9136 9137
* 125 1050
+ 9139 8
+ 9140 0
+ 9139 11
= 9141 9142
all 9143
spec 26 4758 1181
spec 9144 436 9145
spec 9138 4764 9146
subst 9123 9125 9118 9135 9147
+ 4840 3630
+ 9121 7376
= 9150 9136
refl 9149
law 9152
subst 9151 3630 4764 9040 9153
= 8989 0
+ 436 4758
spec 9130 4758 9131
= 8989 2326
spec 9038 8 9039
refl 6898
law 9160
subst 9158 1464 4758 9159 9161
subst 9155 9156 4840 9157 9162
subst 9112 6898 4840 9163 9114
subst 8991 9149 9120 9154 9164
subst 8991 9120 9118 9148 9165
subst 9119 8988 9118 9166 9114
+ 9117 4758
+ 9005 728
+ 9169 4848
= 9170 0
+ 4764 4840
+ 9005 4850
+ 9005 0
+ 4848 9174
= 9173 9175
* 140 1050
+ 9177 11
+ 9177 0
+ 8 9179
= 9178 9180
all 9181
spec 37 4764 1181
spec 9182 4758 9183
spec 9176 436 9184
+ 4764 9156
+ 728 4848
+ 9005 9187
= 9188 9174
refl 9186
law 9190
subst 9189 9156 4840 9157 9191
+ 9169 0
+ 9005 2326
= 9193 9194
+ 9177 8
+ 9196 0
= 9197 9178
all 9198
spec 26 4764 1181
spec 9199 436 9200
spec 9195 4758 9201
subst 9171 9186 9172 9192 9202
subst 9171 9172 9118 9185 9203
+ 9117 1464
+ 9169 3647
= 9206 9193
refl 9205
law 9208
subst 9207 1464 4758 9159 9209
+ 0 3647
= 8986 9211
= 8985 0
= 8985 2326
refl 8983
law 9215
subst 9214 3630 4764 9040 9216
subst 9213 9124 9117 9132 9217
refl 8984
law 9219
subst 9212 8983 9117 9218 9220
subst 8987 9205 9168 9210 9221
subst 8987 9168 9118 9204 9222
subst 8987 9118 8988 9167 9223
subst 8987 8988 8974 9116 9224
= 8981 9211
refl 8979
law 9227
subst 9226 8978 8983 1181 9228
subst 8982 8984 8974 9225 9229
+ 8724 728
+ 4758 9231
= 0 8981
+ 9231 4758
* 140 1063
+ 9235 1075
+ 9236 4848
= 9237 0
+ 4758 728
+ 8724 9239
+ 9235 4850
+ 9235 0
+ 4848 9242
= 9241 9243
* 436 1050
+ 9245 11
+ 9245 0
+ 8 9247
= 9246 9248
all 9249
spec 37 8724 1181
spec 9250 4758 9251
spec 9244 728 9252
+ 728 4758
+ 8724 9254
+ 1075 4848
+ 9235 9256
= 9257 9242
spec 4826 4758 4827
refl 9255
law 9260
subst 9258 9254 9239 9259 9261
+ 9236 0
+ 9235 4824
= 9263 9264
+ 9245 8
+ 9266 0
= 9267 9246
all 9268
spec 26 8724 1181
spec 9269 728 9270
spec 9265 4758 9271
subst 9238 9255 9240 9262 9272
subst 9238 9240 9232 9253 9273
+ 9231 1464
+ 9236 3647
= 9276 9263
refl 9275
law 9278
subst 9277 1464 4758 9159 9279
= 8980 0
+ 728 8724
spec 4826 8724 4827
= 8980 4824
spec 9038 125 9039
refl 8978
law 9286
subst 9284 4626 8724 9285 9287
subst 9281 9282 9231 9283 9288
subst 9226 8978 9231 9289 9228
subst 8982 9275 9234 9280 9290
subst 8982 9234 9232 9274 9291
subst 9233 8979 9232 9292 9228
+ 4758 8724
+ 728 9294
+ 4848 9235
+ 1075 9296
= 9297 0
+ 4758 9282
+ 1075 9235
+ 4848 9300
= 9301 4850
refl 9299
law 9303
subst 9302 9282 9231 9283 9304
+ 1075 4850
+ 4848 4824
= 9306 9307
+ 1063 11
+ 1063 0
+ 8 9310
= 9309 9311
all 9312
spec 37 728 1181
spec 9313 4758 9314
spec 9308 8724 9315
subst 9298 9299 9232 9305 9316
= 8965 4824
= 8964 0
* 1075 9028
+ 20 140
* 1063 9321
= 9322 0
+ 1464 4626
+ 3647 1216
= 9325 0
+ 4758 4626
+ 4848 1216
= 9328 4850
refl 9327
law 9330
subst 9329 4626 8724 9285 9331
+ 0 1216
= 9325 9333
refl 9324
law 9335
subst 9334 1464 4758 9159 9336
subst 9326 9327 9294 9332 9337
* 1063 28
+ 3647 1442
= 9339 9340
spec 9057 8 9058
spec 9341 125 9342
subst 9323 9324 9294 9338 9343
= 8964 1442
spec 5240 8 5241
refl 8971
law 9347
subst 9345 148 9028 9346 9348
subst 9319 9320 9294 9344 9349
refl 8972
law 9351
subst 9318 8971 9294 9350 9352
subst 8977 9295 9232 9317 9353
subst 8977 9232 8979 9293 9354
subst 8977 8979 8974 9230 9355
mp 8975 8976 9356
intro 9357
mp 8969 8970 9358
intro 9359
mp 8963 1181 9360
intro 9361
gen 9362
mp 8628 1181 9363
intro 9364
dne 9365
mp 8952 1181 9366
intro 9367
gen 9368
mp 8631 1181 9369
intro 9370
dne 9371
mp 8944 1181 9372
intro 9373
gen 9374
mp 443 1181 9375
intro 9376
dne 9377
mp 8937 1181 9378
intro 9379
gen 9380
mp 446 1181 9381
intro 9382
dne 9383
intro 9384
intro 9385
gen 9386
gen 9387
gen 9388
gen 9389
mp 469 8930 9390
intro 9391
+ 125 159
= 472 9393
imp 9394 92
all 9395
imp 9396 92
= 472 159
imp 9398 92
all 9399
imp 9400 92
= 439 3084
imp 9402 92
all 9403
imp 9404 92
imp 9405 5541
imp 5837 9406
= 959 21
imp 9408 92
all 9409
imp 9410 92
= 959 20
imp 9412 92
all 9413
imp 9414 92
imp 9411 9415
imp 5545 9416
all 9417
spec 418 125 1181
spec 9418 20 9419
spec 9407 161 9420
= 161 161
spec 9399 8 1181
mp 9422 9423 3678
intro 9424
mp 9401 9421 9425
= 319 420
spec 9395 0 1181
= 0 9393
refl 420
law 9430
subst 9429 420 421 1181 9431
+ 1 470
= 0 9433
= 9433 0
+ 1 3687
spec 6 3687 1181
= 9433 5
refl 421
law 9439
subst 9438 319 3687 4336 9440
subst 9435 9436 3687 9437 9441
subst 9434 421 3687 9442 9440
subst 4323 3687 421 9443 4336
subst 4323 421 420 9432 9444
mp 9427 9428 9445
intro 9446
mp 9397 9426 9447
mp 497 1181 9448
intro 9449
gen 9450
mp 424 1181 9451
intro 9452
dne 9453
mp 401 1181 9454
intro 9455
gen 9456
mp 427 1181 9457
intro 9458
dne 9459
intro 9460
gen 9461
gen 9462
mp 435 9392 9463
intro 9464
= 319 3106
imp 9466 92
all 9467
imp 9468 92
= 472 21
imp 9470 92
all 9471
imp 9472 92
imp 9473 5557
imp 6499 9474
= 439 21
imp 9476 92
all 9477
imp 9478 92
imp 9479 5837
imp 6164 9480
all 9481
spec 413 20 1181
spec 9482 0 9483
spec 9475 8 9484
mp 409 9485 1181
spec 7179 0 7180
subst 5557 11 16 9487 1181
mp 9469 9486 9488
intro 9489
intro 9490
gen 9491
gen 9492
gen 9493
mp 419 9465 9494
intro 9495
= 472 938
imp 9497 92
all 9498
+ 957 0
= 9500 140
imp 9501 92
all 9502
imp 9503 92
spec 105 140 1181
subst 5545 1 20 8225 9505
intro 9506
= 126 1
imp 9508 92
all 9509
imp 9510 92
spec 247 20 1181
+ 3143 0
+ 1 140
= 9513 9514
imp 9515 92
all 9516
imp 9517 92
+ 3084 0
= 9519 2769
imp 9520 92
all 9521
imp 9522 92
= 141 1
imp 9524 92
all 9525
imp 9526 92
imp 9523 9527
+ 436 8
+ 9529 0
= 9530 21
imp 9531 92
all 9532
imp 9533 92
imp 9534 2321
all 9535
spec 179 20 1181
spec 9536 1 9537
spec 9528 125 9538
= 9500 9514
imp 9540 92
all 9541
imp 9542 92
= 9513 957
imp 9544 92
all 9545
imp 9546 92
+ 140 436
+ 9548 0
= 9549 4737
imp 9550 92
all 9551
imp 9552 92
+ 4737 0
= 9554 8
imp 9555 92
all 9556
imp 9557 92
= 9549 8
imp 9559 92
all 9560
imp 9561 92
imp 9558 9562
imp 9553 9563
+ 4786 0
= 9565 20
imp 9566 92
all 9567
imp 9568 92
= 9565 8
imp 9570 92
all 9571
imp 9572 92
imp 121 9573
imp 9569 9574
all 9575
spec 138 3124 1181
spec 9576 938 9577
spec 9564 2525 9578
= 3124 938
= 3143 0
imp 9581 9562
spec 123 3124 1181
spec 9582 938 9583
= 0 957
spec 5240 20 5241
subst 9585 938 3124 9586 4975
mp 9580 9584 9587
mp 9547 9579 9588
= 141 9514
imp 9590 92
all 9591
imp 9592 92
= 9554 436
imp 9594 92
all 9595
imp 9596 92
imp 3515 9558
imp 9597 9598
+ 955 0
= 9600 20
imp 9601 92
all 9602
imp 9603 92
= 9600 8
imp 9605 92
all 9606
imp 9607 92
imp 121 9608
imp 9604 9609
all 9610
spec 138 938 1181
spec 9611 125 9612
spec 9599 2525 9613
mp 9504 9614 1181
= 125 2525
= 140 0
imp 9617 3515
spec 123 125 1181
spec 9618 2525 9619
= 0 9514
spec 6 125 1181
refl 2525
law 9623
subst 9621 2525 125 9622 9624
mp 9616 9620 9625
mp 9593 9615 9626
mp 9543 9589 9627
mp 9518 9539 9628
mp 9511 9512 9629
mp 312 9507 9630
intro 9631
= 7317 140
imp 9633 92
all 9634
imp 9635 92
= 9500 437
imp 9637 92
all 9638
imp 9639 92
= 9554 1808
imp 9641 92
all 9642
imp 9643 92
+ 1808 0
= 9645 8
imp 9646 92
all 9647
imp 9648 92
imp 9649 9558
imp 9644 9650
spec 9611 472 9612
spec 9651 125 9652
= 938 472
imp 4967 9558
spec 123 938 1181
spec 9655 472 9656
= 0 437
refl 472
law 9659
subst 9658 472 938 1181 9660
mp 9654 9657 9661
mp 9640 9653 9662
= 5798 140
imp 9664 92
all 9665
imp 9666 92
= 7317 1305
imp 9668 92
all 9669
imp 9670 92
= 9645 1965
imp 9672 92
all 9673
imp 9674 92
+ 1965 0
= 9676 8
imp 9677 92
all 9678
imp 9679 92
imp 9680 9649
imp 9675 9681
+ 4626 0
= 9683 20
imp 9684 92
all 9685
imp 9686 92
= 9683 8
imp 9688 92
all 9689
imp 9690 92
imp 121 9691
imp 9687 9692
all 9693
spec 138 472 1181
spec 9694 470 9695
spec 9682 125 9696
= 2317 436
imp 9698 92
all 9699
imp 9700 92
= 2326 728
imp 9702 92
all 9703
imp 9704 92
= 9645 1358
imp 9706 92
all 9707
imp 9708 92
imp 121 9709
imp 9705 9710
= 4824 1075
imp 9712 92
all 9713
imp 9714 92
+ 3630 0
= 9716 1464
imp 9717 92
all 9718
imp 9719 92
imp 121 9720
imp 9715 9721
all 9722
= 9310 125
imp 9724 92
all 9725
imp 9726 92
+ 3647 0
= 9728 161
imp 9729 92
all 9730
imp 9731 92
imp 121 9732
imp 9727 9733
all 9734
all 9735
spec 170 140 1181
spec 9736 140 9737
spec 9723 0 9738
spec 9711 8 9739
spec 110 140 1181
mp 9701 9740 9741
mp 217 9742 8108
mp 9671 9697 9743
= 470 125
= 1305 0
imp 9746 9680
spec 123 470 1181
spec 9747 125 9748
mp 9745 9749 1181
mp 9667 9744 9750
mp 9636 9663 9751
mp 9504 9632 9752
mp 6503 1181 9753
intro 9754
= 959 140
imp 9756 92
all 9757
imp 9758 92
spec 9757 0 1181
= 6879 957
+ 0 1358
= 9762 4898
= 1358 140
imp 9763 9764
+ 0 3630
= 9766 16
= 3630 8
imp 9767 9768
all 9769
spec 49 439 1181
spec 9770 125 9771
spec 9765 140 9772
= 8339 0
+ 1305 439
+ 1965 1358
= 9776 0
* 436 28
* 728 148
= 9779 0
= 9779 959
refl 9778
law 9782
subst 9781 28 8 1181 9783
subst 9780 437 957 1181 9784
= 0 9779
* 728 126
+ 1965 959
= 9787 9788
* 1075 11
+ 1464 1270
= 9790 9791
all 9792
spec 77 436 1181
spec 9793 20 9794
spec 9789 0 9795
subst 9786 9778 9775 9796 9783
subst 9777 9778 957 9785 9797
= 8339 9762
= 0 1965
refl 1305
law 9801
subst 9800 1305 140 1181 9802
refl 6879
law 9804
subst 9799 140 1305 9803 9805
subst 9774 9775 957 9798 9806
mp 9761 9773 9807
mp 6500 9760 9808
intro 9809
mp 9759 1181 9810
intro 9811
gen 9812
mp 120 1181 9813
intro 9814
dne 9815
mp 6503 1181 9816
intro 9817
mp 213 9755 9818
intro 9819
dne 9820
mp 6503 1181 9821
intro 9822
gen 9823
mp 9499 1181 9824
intro 9825
dne 9826
mp 6499 1181 9827
intro 9828
gen 9829
mp 400 1181 9830
intro 9831
dne 9832
intro 9833
intro 9834
gen 9835
gen 9836
gen 9837
mp 414 9496 9838
intro 9839
mp 381 1181 1181
intro 9841
intro 9842
mp 383 1181 9843
intro 9844
dne 9845
mp 252 1181 1181
intro 9847
intro 9848
mp 380 9846 9849
intro 9850
dne 9851
mp 252 1181 9852
mp 383 1181 5399
intro 9854
dne 9855
mp 371 1181 9856
mp 375 5389 1181
mp 371 9858 1181
intro 9859
intro 9860
gen 9861
mp 387 9857 9862
intro 9863
mp 390 9853 9864
intro 9865
intro 9866
gen 9867
gen 9868
gen 9869
mp 397 9840 9870
intro 9871
+ 4044 0
= 9873 4025
imp 9874 92
all 9875
imp 9876 92
= 9519 21
imp 9878 92
all 9879
imp 9880 92
imp 9881 5761
all 9882
spec 179 8 1181
spec 9883 0 9884
spec 177 54 9885
= 182 4025
imp 9887 92
all 9888
imp 9889 92
= 9873 181
imp 9891 92
all 9892
imp 9893 92
+ 4063 0
= 9895 275
imp 9896 92
all 9897
imp 9898 92
= 9895 8
imp 9900 92
all 9901
imp 9902 92
imp 2343 9903
imp 9899 9904
+ 5243 0
= 9906 20
imp 9907 92
all 9908
imp 9909 92
= 9906 8
imp 9911 92
all 9912
imp 9913 92
imp 121 9914
imp 9910 9915
all 9916
spec 138 4025 1181
spec 9917 9 9918
spec 9905 4032 9919
= 4025 9
imp 4138 9903
spec 123 4025 1181
spec 9922 9 9923
= 0 181
spec 7179 54 7180
= 0 4044
+ 20 1
s 9928
= 9929 206
refl 4952
law 9931
subst 9930 2775 8 2777 9932
addS 8 1
law 9934
subst 4138 4952 9 9933 9935
refl 4025
law 9937
subst 9927 4025 9 9936 9938
subst 2570 4025 2614 9926 9939
refl 9
law 9941
subst 9925 9 2614 9940 9942
subst 4138 2614 9 9943 9926
mp 9921 9924 9944
mp 9894 9920 9945
= 10 4025
imp 9947 92
all 9948
imp 9949 92
imp 199 2343
imp 7566 9951
= 571 20
imp 9953 92
all 9954
imp 9955 92
imp 121 7513
imp 9956 9957
all 9958
spec 138 9 1181
spec 9959 206 9960
spec 9952 4032 9961
mp 186 9962 1181
= 206 4032
imp 3223 199
spec 123 206 1181
spec 9965 4032 9966
subst 4950 4032 263 4949 4961
subst 3223 263 4032 9968 4963
mp 9964 9967 9969
mp 9950 9963 9970
mp 9890 9946 9971
mp 9877 9886 9972
intro 9973
gen 9974
gen 9975
mp 367 9872 9976
intro 9977
imp 331 92
all 9979
imp 9980 92
imp 7101 92
all 9982
imp 9983 92
spec 9982 0 1181
imp 544 7101
imp 611 7131
all 9987
imp 7227 7158
all 9989
all 9990
spec 335 125 1181
spec 9991 20 9992
spec 9988 8 9993
spec 9986 0 9994
mp 302 9995 1181
mp 331 9985 9996
intro 9997
mp 9984 1181 9998
intro 9999
gen 10000
mp 304 1181 10001
intro 10002
dne 10003
mp 9981 1181 10004
intro 10005
gen 10006
mp 307 8131 10007
intro 10008
dne 10009
mp 362 1181 10010
intro 10011
= 8 8
imp 204 10013
+ 62 20
= 10015 20
imp 10016 92
all 10017
imp 10018 92
imp 10019 92
imp 199 10020
imp 10021 92
imp 267 10022
imp 10023 92
imp 10014 10024
imp 10025 92
spec 360 8 1181
intro 5606
mp 10014 1181 10028
mp 10023 10029 8194
intro 10030
mp 10026 10027 10031
intro 10032
mp 362 1181 10033
intro 10034
mp 205 10012 10035
intro 10036
dne 10037
gen 10038
gen 10039
mp 364 9978 10040
intro 10041
mp 314 1181 8229
mp 297 1181 8222
spec 322 8 1181
mp 301 1181 7242
intro 10046
dne 10047
mp 299 10045 10048
intro 10049
mp 324 10044 10050
intro 10051
intro 10052
mp 328 10043 10053
intro 10054
intro 10055
gen 10056
gen 10057
gen 10058
gen 10059
mp 336 10042 10060
intro 10061
spec 268 0 1181
mp 267 10063 1181
imp 7010 92
all 10065
imp 10066 92
imp 7023 92
all 10068
imp 10069 92
subst 338 8 206 1181 5606
= 10 181
imp 10072 92
all 10073
imp 10074 92
+ 7582 8
= 10076 140
imp 10077 92
all 10078
imp 10079 92
imp 10080 92
imp 10075 10081
imp 10082 92
imp 10083 92
all 10084
spec 292 0 1181
spec 291 20 10086
+ 5027 0
= 10088 436
imp 10089 92
imp 6653 10090
imp 10091 92
imp 10092 92
all 10093
imp 10094 92
imp 10095 92
all 10096
imp 10097 92
= 10 572
imp 10099 92
all 10100
imp 10101 92
+ 577 0
= 10103 728
imp 10104 92
imp 10102 10105
imp 10106 92
imp 10107 92
all 10108
imp 10109 92
imp 10110 92
all 10111
imp 10112 92
spec 10111 0 1181
= 182 275
imp 10115 92
all 10116
imp 10117 92
imp 10118 10078
imp 10119 92
spec 10093 8 1181
mp 10118 1181 1181
mp 10077 10122 1181
intro 10123
mp 10120 10121 10124
intro 10125
mp 10095 10114 10126
intro 10127
mp 10113 1181 10128
intro 10129
gen 10130
mp 10079 1181 10131
intro 10132
dne 10133
intro 10134
mp 10080 1181 1181
intro 10136
intro 10137
mp 10082 1181 10138
intro 10139
dne 10140
mp 10080 10135 10141
intro 10142
mp 10075 1181 1181
intro 10144
intro 10145
mp 10082 1181 10146
intro 10147
dne 10148
mp 10075 10143 10149
intro 10150
mp 10083 10151 1181
mp 10098 1181 10152
intro 10153
gen 10154
mp 10085 10087 10155
intro 10156
dne 10157
subst 10070 206 8 10071 10158
mp 10067 1181 10159
intro 10160
gen 10161
mp 209 10064 10162
intro 10163
dne 10164
intro 10165
gen 10166
gen 10167
mp 311 10062 10168
intro 10169
= 281 181
imp 10171 92
all 10172
imp 10173 92
imp 10174 92
imp 279 10175
imp 10176 92
imp 10177 92
all 10178
imp 10179 92
imp 291 10180
all 10181
= 10076 1
imp 10183 92
all 10184
imp 10185 92
imp 10186 92
imp 10075 10187
imp 10188 92
imp 10189 92
all 10190
imp 10191 92
ind 291
+ 61 1
= 10194 1
imp 10195 92
all 10196
imp 10197 92
imp 10198 92
imp 273 10199
imp 10200 92
spec 10190 1 1181
spec 273 0 1181
mp 273 1181 10203
* 206 1
+ 10205 1
= 10206 1
spec 10196 1 1181
* 9 1
+ 10209 1
= 10210 0
mul0 206
law 10212
add0 10205
law 10214
subst 10211 10205 1 10213 10215
mp 10207 10208 10216
intro 10217
mp 10198 10204 10218
intro 10219
mp 10201 10202 10220
intro 10221
mp 10192 10193 10222
+ 580 8
= 10224 275
imp 10225 92
all 10226
imp 10227 92
imp 10228 92
imp 6653 10229
imp 10230 92
imp 10231 92
all 10232
imp 10233 92
mp 285 1181 1181
intro 10235
intro 10236
mp 287 1181 10237
intro 10238
dne 10239
* 572 0
+ 10241 8
= 10242 570
imp 10243 92
all 10244
imp 10245 92
imp 10246 92
imp 10102 10247
imp 10248 92
imp 10249 92
all 10250
imp 10251 92
= 9 275
imp 10253 92
s 181
+ 10255 0
= 10256 570
imp 10257 92
all 10258
imp 10259 92
+ 580 181
= 10261 275
imp 10262 92
all 10263
imp 10264 92
imp 10265 92
imp 10260 10266
imp 10267 92
spec 10250 9 1181
= 182 570
imp 10270 92
all 10271
imp 10272 92
imp 2570 92
s 275
+ 10275 0
= 10276 8
imp 10277 92
all 10278
imp 10279 92
imp 10274 10280
imp 2343 10281
spec 223 9 1181
spec 10282 275 10283
mp 10273 10284 1181
mp 10254 10285 1181
mp 10260 1181 10286
+ 280 9
= 10288 181
spec 10263 0 1181
+ 577 181
= 10291 0
s 281
+ 577 20
s 10294
= 10295 206
refl 10293
law 10297
subst 10296 281 20 1181 10298
addS 280 8
law 10300
subst 10292 10293 181 10299 10301
mp 10289 10290 10302
intro 10303
mp 10265 10287 10304
intro 10305
mp 10268 10269 10306
intro 10307
mp 10252 1181 10308
intro 10309
+ 580 1
= 10311 275
imp 10312 92
all 10313
imp 10314 92
imp 10315 92
imp 7509 10316
imp 10317 92
spec 10250 1 1181
spec 273 125 1181
mp 7509 1181 10320
* 275 206
+ 10322 1
= 10323 181
spec 10313 206 1181
+ 8002 1
= 10326 0
+ 280 275
= 7847 0
+ 67 0
+ 67 181
= 10330 10331
= 0 570
subst 9925 9 275 1181 9942
refl 275
law 10335
subst 10333 275 9 10334 10336
+ 61 9
refl 10338
law 10339
subst 10332 9 275 10337 10340
subst 10329 10288 181 10302 10341
mulS 275 0
law 10343
add0 10322
law 10345
subst 10327 10322 10328 10344 10346
subst 10327 10328 181 10342 10347
mp 10324 10325 10348
intro 10349
mp 10315 10321 10350
intro 10351
mp 10318 10319 10352
intro 10353
mp 10252 1181 10354
intro 10355
mp 10254 10310 10356
intro 10357
dne 10358
mp 10252 1181 10359
intro 10360
gen 10361
mp 284 10240 10362
intro 10363
dne 10364
intro 10365
mp 279 1181 1181
intro 10367
intro 10368
mp 287 1181 10369
intro 10370
dne 10371
mp 279 10366 10372
mp 10234 1181 10373
intro 10374
gen 10375
mp 290 1181 10376
intro 10377
dne 10378
intro 10379
gen 10380
mp 10182 10223 10381
gen 10382
mp 293 10170 10383
intro 10384
gen 8218
mp 274 10385 10386
intro 10387
spec 211 0 1181
mp 205 10389 8192
intro 10390
gen 10391
mp 269 10388 10392
intro 10393
mp 105 1181 6288
spec 95 0 1181
mp 95 1181 10396
mp 255 10397 4461
intro 10398
mp 258 10395 10399
intro 10400
gen 10401
mp 262 10394 10402
intro 10403
spec 226 1 2338
mp 246 10405 1181
mp 115 10406 5698
intro 10407
gen 10408
mp 248 10404 10409
intro 10410
imp 130 92
= 234 233
= 233 6315
imp 10414 2311
imp 3082 10415
= 6315 234
imp 10417 612
imp 5761 10418
all 10419
spec 239 8 1181
spec 10420 20 10421
spec 10416 0 10422
imp 5678 92
imp 10424 6640
spec 219 20 1181
spec 10425 8 10426
mp 10412 10427 1181
mp 690 10423 10428
* 125 9
= 0 10430
refl 233
law 10432
subst 10431 233 234 1181 10433
mp 10413 10429 10434
subst 338 8 20 10435 5606
mp 40 1181 10436
intro 10437
= 6315 233
= 125 20
imp 10439 10440
imp 145 10441
* 140 206
= 10443 234
imp 10444 3035
imp 2321 10445
all 10446
spec 239 20 1181
spec 10447 8 10448
spec 10442 0 10449
mp 130 10450 1181
mp 235 10451 1181
mp 40 1181 10452
intro 10453
mp 10412 10438 10454
intro 10455
dne 10456
intro 10457
gen 10458
gen 10459
gen 10460
mp 243 10411 10461
intro 10462
* 0 9
= 10464 1
= 140 141
= 0 5248
refl 5246
law 10468
subst 10467 5246 125 5252 10469
subst 10466 1 0 5626 10470
subst 9617 126 20 1181 10471
intro 10472
= 10330 1
+ 887 0
= 10475 1
imp 10476 204
spec 231 67 1181
spec 10477 0 10478
+ 887 8
= 10480 0
* 8 181
= 0 10482
mulS 0 8
law 10484
refl 10464
law 10486
subst 10483 10464 10330 10485 10487
subst 10481 10464 1 1181 10488
mp 10474 10479 10489
mp 204 10473 10490
intro 10491
+ 10430 10464
+ 10430 1
= 10493 10494
+ 0 10482
= 10496 2
= 10482 1
imp 10497 10498
* 20 275
+ 0 10500
= 10501 16
= 10500 8
imp 10502 10503
all 10504
spec 49 10464 1181
spec 10505 1 10506
spec 10499 10430 10507
* 140 181
+ 10509 10482
= 10510 0
* 126 9
* 3084 181
= 10513 0
* 20 9
* 125 181
= 10516 0
+ 10509 1
= 0 10518
add0 10430
law 10520
refl 10494
law 10522
subst 10519 10494 10430 10521 10523
= 0 10509
refl 10430
law 10526
subst 10525 10430 10515 1181 10527
subst 10517 10430 10494 10524 10528
* 0 181
= 10513 10530
refl 10512
law 10532
subst 10531 126 20 1181 10533
subst 10514 10515 10494 10529 10534
+ 894 125
+ 67 10536
+ 0 10537
= 0 10513
* 4972 2614
+ 8 140
* 10541 2615
= 10542 0
+ 0 67
+ 10544 10536
+ 8 887
+ 10546 0
+ 8 10475
= 10547 10548
spec 26 0 1181
spec 25 67 10550
spec 10549 10536 10551
* 0 2614
* 125 2614
+ 10553 10554
* 8 2615
* 140 2615
+ 10556 10557
= 10558 0
+ 10544 10554
+ 10546 10557
= 10561 10547
= 10557 0
+ 125 894
spec 5240 894 5241
+ 4452 161
+ 4481 159
= 10567 0
+ 125 161
+ 140 159
= 10570 141
refl 10569
law 10572
subst 10571 161 894 3682 10573
= 10567 5221
refl 10566
law 10576
subst 10575 4452 125 4455 10577
subst 10568 10569 10564 10574 10578
* 140 263
+ 4481 472
= 10580 10581
* 436 11
+ 437 439
= 10583 10584
all 10585
spec 77 125 1181
spec 10586 54 10587
spec 10582 8 10588
subst 10563 10566 10564 10579 10589
subst 10563 10564 10536 10565 10590
refl 10560
law 10592
subst 10562 10554 10536 10591 10593
+ 0 10557
= 10558 10595
= 10556 0
+ 55 67
+ 2145 887
+ 0 887
= 10599 10600
spec 56 0 1181
refl 10598
law 10603
subst 10601 55 0 10602 10604
* 8 263
+ 2145 62
= 10606 10607
spec 77 0 1181
spec 76 54 10609
spec 10608 8 10610
subst 10597 10598 10544 10605 10611
refl 10555
law 10613
subst 10596 10553 10544 10612 10614
subst 10559 10560 10545 10594 10615
* 10541 0
+ 62 472
= 10617 10618
spec 83 0 1181
spec 82 125 10620
spec 10619 2614 10621
subst 10543 10555 10545 10616 10622
subst 10543 10545 10538 10552 10623
* 4972 9
* 10541 181
= 10626 10617
refl 10625
law 10628
subst 10627 9 2614 9940 10629
spec 5240 0 5241
subst 10531 126 4972 10631 10533
subst 10514 10625 10540 10630 10632
subst 10514 10540 10538 10624 10633
subst 10539 10512 10538 10634 10533
+ 10536 10544
+ 747 140
+ 10637 10546
= 10638 0
+ 67 125
+ 0 10640
+ 894 10641
+ 887 140
+ 8 10643
+ 747 10644
= 10645 0
+ 894 10640
+ 0 10647
+ 747 10643
+ 8 10649
= 10650 11
+ 747 10475
+ 887 5066
= 10652 10653
+ 1284 11
+ 1284 0
+ 8 10656
= 10655 10657
all 10658
spec 37 894 1181
spec 10659 67 10660
spec 10654 125 10661
refl 10648
law 10663
subst 10651 10647 10537 10662 10664
+ 747 11
+ 8 5066
= 10666 10667
spec 10659 0 10660
spec 10668 10640 10669
subst 10646 10648 10538 10665 10670
+ 125 10544
+ 894 10672
+ 140 10546
+ 747 10674
= 10675 5066
= 10674 0
+ 125 67
+ 0 10678
+ 140 887
+ 8 10680
= 10681 11
spec 5240 67 5241
refl 10679
law 10684
subst 10682 10678 10640 10683 10685
+ 140 11
+ 8 141
= 10687 10688
+ 436 11
+ 8 2317
= 10690 10691
all 10692
spec 37 125 1181
spec 10693 0 10694
spec 10689 67 10695
subst 10677 10679 10641 10686 10696
refl 10673
law 10698
subst 10676 10672 10641 10697 10699
+ 10637 0
+ 747 141
= 10701 10702
+ 1284 8
+ 10704 0
= 10705 10655
all 10706
spec 26 894 1181
spec 10707 125 10708
spec 10703 10544 10709
subst 10639 10673 10642 10700 10710
subst 10639 10642 10538 10671 10711
+ 10536 10464
+ 10637 10482
= 10714 10701
= 10482 0
= 10482 62
subst 10717 9 2614 9940 10487
subst 10716 10553 10544 10612 10718
refl 10713
law 10720
subst 10715 10464 10544 10719 10721
= 10510 10496
= 10509 0
= 10509 472
subst 10725 9 2614 9940 10527
subst 10724 10554 10536 10591 10726
refl 10493
law 10728
subst 10723 10430 10536 10727 10729
subst 10511 10713 10636 10722 10730
subst 10511 10636 10538 10712 10731
subst 10511 10538 10512 10635 10732
subst 10511 10512 10494 10535 10733
mp 10495 10508 10734
mp 10465 10492 10735
mp 10440 1181 10736
intro 10737
gen 10738
mp 129 1181 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
mp 240 10463 10747
intro 10748
= 3157 1
= 206 1
imp 10750 10751
imp 230 10752
all 10753
= 2 1
imp 10755 3058
ind 230
mp 10756 10757 8187
= 12 1
nz 11
law 10760
addS 8 0
law 10762
subst 3167 3157 12 10763 3307
subst 2907 3157 1 1181 10764
mp 10759 10761 10765
intro 10766
dne 10767
intro 10768
intro 10769
gen 10770
mp 10754 10758 10771
gen 10772
mp 232 10749 10773
intro 10774
= 182 20
imp 10776 92
all 10777
imp 10778 92
spec 194 8 1181
spec 9959 0 9960
spec 6667 8 10781
imp 614 2343
imp 134 10783
spec 223 8 1181
spec 10784 0 10785
mp 121 10786 1181
mp 200 10787 1181
mp 199 10782 10788
mp 217 10789 1181
mp 10779 10780 10790
intro 10791
dne 10792
intro 10793
intro 10794
gen 10795
gen 10796
mp 228 10775 10797
intro 10798
mp 205 10389 1181
spec 922 0 1181
+ 570 8
= 10802 0
= 0 146
refl 148
law 10805
subst 10804 148 20 1181 10806
subst 313 20 148 10807 3675
= 10802 141
+ 54 4972
+ 125 206
+ 140 9
= 0 10812
= 10812 0
+ 125 263
+ 140 2614
= 10816 0
+ 54 126
+ 54 3084
= 10819 263
refl 10818
law 10821
subst 10820 126 4972 10631 10822
+ 140 263
+ 54 141
= 10824 10825
spec 10693 54 10694
spec 10826 0 10827
subst 10817 10818 10810 10823 10828
= 10812 141
refl 10811
law 10831
subst 10830 206 263 4963 10832
subst 10814 10815 10810 10829 10833
subst 10813 10811 10810 10834 10832
+ 2703 0
+ 5209 8
= 10837 0
+ 5209 0
= 10839 10825
+ 2614 0
= 10841 2908
all 10842
spec 26 54 1181
spec 10843 125 10844
spec 10840 0 10845
subst 10838 10818 10810 10823 10846
= 10802 16
refl 592
law 10849
subst 10848 275 2703 5262 10850
subst 10803 10836 10810 10847 10851
subst 10803 10810 10811 10835 10852
subst 10809 206 8 10071 10853
subst 10803 148 20 10808 10854
mp 6662 10801 10855
intro 10856
mp 924 1181 10857
intro 10858
gen 10859
mp 209 10800 10860
intro 10861
dne 10862
mp 6665 1181 10863
intro 10864
= 125 126
= 0 5246
add0 20
law 10868
refl 9928
law 10870
subst 10867 9928 20 10869 10871
subst 10866 1 0 5626 10872
subst 2729 28 8 1181 10873
mp 40 1181 10874
intro 10875
dne 10876
mp 6665 1181 10877
intro 10878
mp 205 10865 10879
intro 10880
dne 10881
mp 6665 1181 10882
intro 10883
gen 10884
mp 120 1181 10885
intro 10886
dne 10887
intro 10888
intro 10889
gen 10890
gen 10891
mp 224 10799 10892
intro 10893
= 11 181
imp 10895 92
all 10896
imp 10897 92
imp 917 10898
all 10899
imp 219 10900
all 10901
imp 115 92
imp 10903 246
all 10904
ind 219
mp 115 1181 5698
intro 10907
dne 10908
intro 10909
gen 10910
mp 10905 10906 10911
= 11 570
imp 10913 92
all 10914
imp 10915 92
spec 188 0 1181
spec 187 20 10917
spec 10425 0 1181
imp 5678 7541
spec 188 20 1181
spec 10920 0 10921
mp 134 10922 1181
subst 7513 206 8 10071 10923
mp 6665 1181 10924
intro 10925
mp 8104 10919 10926
mp 2348 10918 10927
subst 10916 206 8 10071 10928
mp 6569 1181 10929
intro 10930
gen 10931
mp 209 10800 10932
intro 10933
dne 10934
mp 10898 1181 10935
intro 10936
= 11 275
imp 10938 92
all 10939
imp 10940 92
spec 115 9 1181
subst 10941 1 0 5626 10942
mp 10898 1181 10943
intro 10944
mp 205 10937 10945
intro 10946
dne 10947
intro 10948
gen 10949
intro 10950
gen 10951
mp 10902 10912 10952
mp 220 10894 10953
intro 10954
imp 10751 92
= 9 206
imp 10957 92
all 10958
imp 10959 92
imp 10956 10960
imp 211 10961
all 10962
imp 3058 92
= 1 206
imp 10965 92
all 10966
imp 10967 92
imp 10964 10968
ind 211
mp 3058 1181 3064
intro 10971
dne 10972
intro 10973
mp 10969 10970 10974
= 206 206
spec 10958 0 1181
refl 206
law 10978
mp 10976 10977 10979
intro 10980
intro 10981
intro 10982
gen 10983
mp 10963 10975 10984
mp 212 10955 10985
intro 10986
mp 199 10782 1181
subst 338 8 0 1181 5606
mp 2334 3598 10989
mp 217 10988 10990
mp 10779 10780 10991
intro 10992
intro 10993
gen 10994
gen 10995
mp 203 10987 10996
intro 10997
nz 0
law 10999
= 3157 2775
= 2400 2
= 9 1
imp 11002 11003
+ 0 181
= 11005 16
= 181 8
imp 11006 11007
all 11008
spec 49 206 1181
spec 11009 1 11010
spec 11004 8 11011
+ 181 8
= 11013 0
= 0 9928
refl 2775
law 11016
subst 11015 2775 8 2777 11017
subst 11014 8 2775 11018 1181
= 0 11013
+ 2615 8
= 11021 0
= 2909 263
refl 2908
law 11024
subst 11023 11 16 9487 11025
+ 54 28
= 4181 11027
spec 10843 8 10844
spec 11028 0 11029
subst 11022 2908 3332 11026 11030
= 11013 16
refl 10
law 11033
subst 11032 9 2614 9940 11034
subst 11014 10841 3332 11031 11035
subst 11020 10 3332 11036 11034
+ 8 263
+ 20 2614
= 11039 0
+ 20 263
= 11041 11027
+ 125 11
+ 8 126
= 11043 11044
all 11045
spec 37 8 1181
spec 11046 54 11047
spec 11042 0 11048
subst 11040 2908 3332 11026 11049
= 3114 28
subst 11051 206 263 4963 3307
subst 3168 11038 3332 11050 11052
subst 3168 3332 10 11037 11053
subst 3168 10 2775 11019 11054
mp 11001 11012 11055
mp 10751 11000 11056
mp 92 1181 11057
intro 11058
gen 11059
mp 192 1181 11060
intro 11061
dne 11062
intro 11063
gen 11064
mp 195 10998 11065
intro 11066
spec 7564 0 1181
+ 275 8
= 11069 206
= 0 148
refl 28
law 11072
subst 11071 28 8 1181 11073
subst 338 8 28 11074 5606
= 11069 0
+ 54 45
s 28
s 148
= 0 11079
= 11079 0
+ 45 54
+ 9028 54
= 11083 0
+ 0 2615
= 11038 2908
spec 37 0 1181
spec 36 54 11087
spec 11086 20 11088
+ 0 4044
+ 8 4063
= 11091 11
spec 9063 54 9064
refl 11090
law 11094
subst 11092 4044 2615 11093 11095
+ 9028 0
= 11097 11044
spec 25 20 10550
spec 11098 54 11099
subst 11084 11090 11085 11096 11100
subst 11084 11085 11077 11089 11101
s 45
= 0 11083
+ 45 1
s 11105
+ 9028 1
s 11107
= 11108 206
add0 45
law 11110
refl 11106
law 11112
subst 11109 11105 45 11111 11113
addS 45 1
law 11115
subst 11084 11106 11103 11114 11116
refl 11082
law 11118
subst 11104 11082 11103 11117 11119
= 11079 206
refl 11078
law 11122
subst 11121 28 45 9065 11123
subst 11081 11103 11082 11120 11124
subst 11081 11082 11077 11102 11125
subst 11080 11078 11077 11126 11123
+ 2703 8
= 11128 0
+ 54 148
= 11130 263
refl 11027
law 11132
subst 11131 28 45 9065 11133
= 10836 10818
spec 10843 20 10844
spec 11135 0 11136
subst 11129 11027 11077 11134 11137
= 11069 16
= 0 4063
= 4063 0
= 5247 206
refl 9929
law 11143
subst 11142 9928 20 10869 11144
addS 20 1
law 11146
subst 11141 9929 181 11145 11147
refl 4044
law 11149
subst 11140 4044 181 11148 11150
subst 2575 4044 2615 11093 11151
refl 182
law 11153
subst 11139 181 2615 11152 11154
subst 11076 4181 11077 11138 11155
subst 11076 11077 11078 11127 11156
subst 11070 28 8 11075 11157
mp 183 11068 11158
intro 11159
mp 7566 1181 11160
intro 11161
gen 11162
mp 120 1181 11163
intro 11164
dne 11165
intro 11166
gen 11167
gen 11168
mp 189 11067 11169
intro 11170
spec 143 0 1181
+ 126 8
= 11173 21
= 9519 126
= 3084 125
imp 11175 11176
= 3434 11
= 3433 8
imp 11178 11179
all 11180
spec 43 126 1181
spec 11181 20 11182
spec 11177 8 11183
+ 3084 20
= 11185 0
+ 0 9028
+ 146 8
= 0 11188
= 11188 0
+ 9321 8
= 11191 0
+ 8 4972
spec 11046 0 11047
spec 35 125 11194
+ 20 3084
= 11196 28
refl 11044
law 11198
subst 11197 126 4972 10631 11199
+ 9321 0
+ 20 141
= 11201 11202
= 172 11043
all 11204
spec 26 8 1181
spec 11205 125 11206
spec 11203 0 11207
subst 11192 11044 11193 11200 11208
subst 11192 11193 11187 11195 11209
= 11188 16
refl 172
law 11212
subst 11211 148 9028 9346 11213
subst 11190 11097 11187 11210 11214
subst 11189 172 11187 11215 11213
+ 4972 8
+ 10541 20
= 11218 0
+ 0 148
+ 8 146
= 11221 11
refl 11220
law 11223
subst 11222 148 9028 9346 11224
+ 10541 0
= 11226 10688
spec 25 125 10550
spec 11227 8 11228
subst 11219 11220 11187 11225 11229
= 11185 45
refl 11173
law 11232
subst 11231 126 4972 10631 11233
subst 11186 11217 11187 11230 11234
subst 11186 11187 172 11216 11235
subst 11186 172 21 1181 11236
mp 11174 11184 11237
mp 127 11172 11238
intro 11239
mp 145 1181 11240
intro 11241
gen 11242
mp 175 1181 11243
intro 11244
dne 11245
intro 11246
gen 11247
gen 11248
gen 11249
mp 180 11171 11250
intro 11251
= 5149 159
imp 11253 92
all 11254
imp 11255 92
= 5161 1118
imp 11257 92
all 11258
imp 11259 92
+ 894 472
+ 1118 11261
= 11262 159
spec 11258 11261 1181
+ 747 67
+ 1289 11265
= 11266 3687
+ 728 20
= 0 11268
refl 9529
law 11270
subst 11269 9529 140 1181 11271
subst 2331 140 9529 11272 7686
* 11268 8
+ 747 11274
+ 1289 11275
* 11268 0
= 11276 11277
= 0 3084
refl 126
law 11280
subst 11279 126 20 1181 11281
subst 313 20 126 11282 3675
= 11276 0
+ 894 1284
+ 1307 11285
+ 67 11286
* 9529 126
* 11268 3084
= 0 11289
= 11289 0
+ 8 436
* 11292 4972
+ 20 728
* 11294 10541
= 11295 0
+ 67 894
+ 1307 1284
+ 11297 11298
+ 887 747
+ 1565 1287
+ 11300 11301
= 11302 0
+ 894 11298
+ 67 11304
+ 747 11301
+ 887 11306
= 11307 10475
+ 747 4796
+ 1565 5066
= 11309 11310
spec 10659 1307 10660
spec 11311 1284 11312
refl 11305
law 11314
subst 11308 11304 11286 11313 11315
+ 11300 0
= 11317 10653
+ 752 8
+ 11319 0
+ 752 11
= 11320 11321
all 11322
spec 26 67 1181
spec 11323 894 11324
spec 11318 11298 11325
subst 11303 11305 11287 11316 11326
* 8 4972
* 436 4972
+ 11328 11329
* 20 10541
* 728 10541
+ 11331 11332
= 11333 0
+ 11297 11329
+ 11300 11332
= 11336 11317
= 11332 0
+ 439 1118
+ 1358 1289
= 11340 0
+ 1307 1118
+ 1565 1289
= 11343 4796
refl 11342
law 11345
subst 11344 1118 1284 1294 11346
+ 0 1289
= 11340 11348
refl 11339
law 11350
subst 11349 439 1307 1568 11351
subst 11341 11342 11298 11347 11352
* 728 11
+ 1358 959
= 11354 11355
spec 9793 0 9794
spec 11356 125 11357
subst 11338 11339 11298 11353 11358
refl 11335
law 11360
subst 11337 11329 11298 11359 11361
+ 0 11332
= 11333 11363
= 11331 0
+ 62 894
+ 72 747
= 11367 5067
refl 11366
law 11369
subst 11368 62 67 1681 11370
* 125 11
+ 161 319
= 11372 11373
all 11374
spec 77 8 1181
spec 11375 0 11376
spec 75 125 11377
subst 11365 11366 11297 11371 11378
refl 11330
law 11380
subst 11364 11328 11297 11379 11381
subst 11334 11335 11299 11362 11382
* 11294 0
+ 73 959
= 11384 11385
* 148 0
+ 319 62
= 11387 11388
all 11389
spec 83 8 1181
spec 11390 436 11391
spec 11386 4972 11392
subst 11296 11330 11299 11383 11393
subst 11296 11299 11287 11327 11394
* 11292 126
* 11294 3084
= 11397 11384
refl 11396
law 11399
subst 11398 126 4972 10631 11400
* 0 3084
= 11289 11402
spec 9130 8 9131
refl 11288
law 11405
subst 11403 9529 11292 11404 11406
subst 11291 11396 11293 11401 11407
subst 11291 11293 11287 11395 11408
subst 11290 11288 11287 11409 11406
+ 1307 894
+ 67 11411
+ 1284 11412
+ 1565 747
+ 887 11414
+ 1287 11415
= 11416 0
+ 1284 11411
+ 67 11418
+ 1287 11414
+ 887 11420
= 11421 10475
= 11420 0
+ 1284 894
+ 1307 11424
+ 1287 747
+ 1565 11426
= 11427 4796
+ 1287 0
+ 0 1287
= 11429 11430
spec 18 1284 1181
spec 11431 894 11432
refl 11425
law 11434
subst 11428 11424 11285 11433 11435
+ 1287 4796
+ 1565 11429
= 11437 11438
+ 6179 11
+ 6179 0
+ 8 11441
= 11440 11442
all 11443
spec 37 1284 1181
spec 11444 1307 11445
spec 11439 894 11446
subst 11423 11425 11286 11436 11447
refl 11419
law 11449
subst 11422 11418 11286 11448 11450
+ 1287 10475
+ 887 11429
= 11452 11453
spec 11444 67 11445
spec 11454 11411 11455
subst 11417 11419 11287 11451 11456
* 9529 0
+ 894 11458
+ 1284 11459
+ 1287 11275
= 11461 11429
= 11275 0
+ 67 1307
+ 894 11464
+ 887 1565
+ 747 11466
= 11467 0
+ 894 1307
+ 67 11469
+ 747 1565
+ 887 11471
= 11472 10475
spec 5068 1307 5069
refl 11470
law 11475
subst 11473 11469 11411 11474 11476
spec 10654 1307 10661
subst 11468 11470 11412 11477 11478
= 11275 5066
= 11274 0
* 11292 0
* 11294 8
= 11483 0
+ 62 439
+ 72 1358
= 11486 0
+ 67 439
+ 887 1358
= 11489 10475
refl 11488
law 11491
subst 11490 439 1307 1568 11492
= 11486 9762
refl 11485
law 11495
subst 11494 62 67 1681 11496
subst 11487 11488 11464 11493 11497
spec 11386 0 11392
subst 11484 11485 11464 11498 11499
= 11274 67
refl 11458
law 11502
subst 11501 9529 11292 11404 11503
subst 11481 11482 11464 11500 11504
refl 11459
law 11506
subst 11480 11458 11464 11505 11507
subst 11463 11465 11412 11479 11508
refl 11460
law 11510
subst 11462 11459 11412 11509 11511
+ 0 11275
= 11276 11513
+ 1118 11459
refl 11515
law 11516
subst 11514 1118 1284 1294 11517
subst 11284 11460 11413 11512 11518
subst 11284 11413 11287 11457 11519
subst 11284 11287 11288 11410 11520
subst 11278 126 20 11283 11521
subst 11267 9529 140 11273 11522
mp 11263 11264 11523
intro 11524
mp 11260 1181 11525
intro 11526
gen 11527
mp 129 1181 11528
intro 11529
dne 11530
mp 11256 1181 11531
intro 11532
gen 11533
mp 144 1181 11534
intro 11535
dne 11536
intro 11537
intro 11538
gen 11539
gen 11540
gen 11541
gen 11542
mp 171 11252 11543
intro 11544
+ 436 125
+ 11546 0
= 11547 146
imp 11548 92
all 11549
imp 11550 92
+ 728 140
+ 11552 0
= 11553 11546
imp 11554 92
all 11555
imp 11556 92
+ 11546 11
= 11558 146
spec 11555 11 1181
+ 11552 21
= 11561 4972
+ 11268 0
= 11561 11563
= 11561 0
+ 125 436
+ 8 11566
+ 0 11567
+ 9529 126
+ 11268 3084
= 0 11570
= 11570 0
+ 11292 4972
+ 11294 10541
= 11574 0
+ 0 11566
+ 8 11576
spec 35 11566 11194
+ 436 4972
+ 8 11579
+ 728 10541
+ 20 11581
= 11582 28
= 11581 0
+ 0 11546
+ 8 11552
= 11586 11
spec 9130 125 9131
refl 11585
law 11589
subst 11587 11546 11566 11588 11590
+ 1075 11
+ 8 4824
= 11592 11593
all 11594
spec 37 436 1181
spec 11595 0 11596
spec 4874 125 11597
subst 11584 11585 11576 11591 11598
refl 11580
law 11600
subst 11583 11579 11576 11599 11601
+ 11294 0
+ 20 2326
= 11603 11604
spec 11205 436 11206
spec 11605 4972 11606
subst 11575 11580 11577 11602 11607
subst 11575 11577 11568 11578 11608
+ 11292 126
+ 11294 3084
= 11611 11603
refl 11610
law 11613
subst 11612 126 4972 10631 11614
+ 0 3084
= 11570 11616
refl 11569
law 11618
subst 11617 9529 11292 11404 11619
subst 11572 11610 11573 11615 11620
subst 11572 11573 11568 11609 11621
subst 11571 11569 11568 11622 11619
+ 11566 16
+ 140 728
+ 11625 3106
= 11626 0
+ 0 11292
+ 125 11628
+ 8 11294
+ 140 11630
= 11631 0
+ 125 11292
+ 0 11633
+ 140 11294
+ 8 11635
= 11636 11
+ 140 28
= 11638 11202
spec 10693 8 10694
spec 11639 436 11640
refl 11634
law 11642
subst 11637 11633 11567 11641 11643
spec 10689 11292 10695
subst 11632 11634 11568 11644 11645
+ 436 16
+ 125 11647
+ 728 3106
+ 140 11649
= 11650 141
= 11649 0
+ 0 9529
+ 8 11268
= 11654 11
refl 11653
law 11656
subst 11655 9529 11292 11404 11657
spec 4874 8 11597
subst 11652 11653 11628 11658 11659
refl 11648
law 11661
subst 11651 11647 11628 11660 11662
+ 11625 0
+ 140 2326
= 11664 11665
= 9530 10690
all 11667
spec 26 125 1181
spec 11668 436 11669
spec 11666 16 11670
subst 11627 11648 11629 11663 11671
subst 11627 11629 11568 11646 11672
+ 11566 11
+ 11625 21
= 11675 11664
refl 11674
law 11677
subst 11676 11 16 9487 11678
+ 0 21
= 11561 11680
refl 11558
law 11682
subst 11681 11546 11566 11588 11683
subst 11565 11674 11624 11679 11684
subst 11565 11624 11568 11673 11685
subst 11565 11568 11569 11623 11686
subst 11564 126 20 11283 11687
subst 11562 9529 140 11273 11688
mp 11559 11560 11689
intro 11690
mp 11557 1181 11691
intro 11692
gen 11693
mp 129 1181 11694
intro 11695
dne 11696
mp 11551 1181 11697
intro 11698
gen 11699
mp 144 1181 11700
intro 11701
dne 11702
intro 11703
intro 11704
gen 11705
gen 11706
gen 11707
gen 11708
mp 158 11545 11709
intro 11710
= 10687 20
spec 3430 11 1181
+ 436 21
= 11714 0
= 11714 16
= 0 3433
refl 3084
law 11718
subst 11717 3084 125 1181 11719
subst 4514 125 3084 11720 4516
+ 0 10541
+ 3433 8
= 0 11723
= 11723 0
+ 20 436
+ 11726 8
= 11727 0
+ 8 4898
spec 35 140 11194
+ 20 9529
= 11731 28
spec 4777 0 4778
refl 10688
law 11734
subst 11732 141 4898 11733 11735
+ 11726 0
+ 20 2317
= 11737 11738
spec 11205 140 11206
spec 11739 0 11740
subst 11728 10688 11729 11736 11741
subst 11728 11729 11722 11730 11742
= 11723 16
spec 4777 8 4778
refl 9519
law 11746
subst 11744 3084 10541 11745 11747
subst 11725 11226 11722 11743 11748
subst 11724 9519 11722 11749 11747
+ 140 16
+ 436 3106
= 11752 0
+ 8 3433
= 11754 11
refl 11616
law 11756
subst 11755 3084 10541 11745 11757
spec 4875 0 4876
spec 10692 8 11759
subst 11753 11616 11722 11758 11760
= 11714 2317
refl 10687
law 11763
subst 11762 11 16 9487 11764
subst 11715 11751 11722 11761 11765
subst 11715 11722 9519 11750 11766
subst 11716 3084 125 11721 11767
subst 11715 126 20 11283 11768
mp 11712 11713 11769
intro 11770
mp 3432 1181 11771
intro 11772
gen 11773
mp 129 1181 11774
intro 11775
dne 11776
mp 5761 1181 11777
intro 11778
gen 11779
mp 129 1181 11780
intro 11781
dne 11782
intro 11783
intro 11784
gen 11785
gen 11786
gen 11787
mp 139 11711 11788
intro 11789
= 2775 0
spec 119 1 1181
= 9928 0
subst 11793 8 0 1181 2777
mp 11791 11792 11794
intro 11795
intro 11796
gen 11797
gen 11798
mp 124 11790 11799
intro 11800
spec 113 0 1181
mp 6 11802 4933
intro 11803
gen 11804
mp 116 11801 11805
intro 11806
spec 108 1 1181
mp 3 11808 2587
intro 11809
gen 11810
mp 111 11807 11811
intro 11812
* 0 1
= 11814 1
spec 103 1 1181
mul0 0
law 11817
mp 11815 11816 11818
intro 11819
gen 11820
mp 106 11813 11821
intro 11822
spec 98 0 1181
mp 59 11824 2606
intro 11825
gen 11826
mp 101 11823 11827
intro 11828
spec 93 54 1181
mp 56 11830 10602
intro 11831
gen 11832
mp 96 11829 11833
intro 11834
* 72 206
* 20 234
= 11836 11837
imp 87 11838
all 11839
* 62 1
* 8 11814
= 11841 11842
ind 87
* 72 1
= 11845 0
= 5712 73
= 0 8173
refl 11814
law 11849
subst 11848 11814 1 11818 11850
refl 8173
law 11852
subst 11847 1 11814 11851 11853
= 0 5712
mul0 8
law 11856
subst 11855 8173 1 11857 11853
subst 2885 8173 11842 11854 11858
mul0 62
law 11860
subst 11846 1 11842 11859 11861
mp 11843 11844 11862
* 539 9
= 11864 0
+ 85 72
* 539 8
+ 11867 539
= 11868 0
+ 86 72
* 125 72
+ 11871 539
= 11872 0
+ 62 8
* 20 11874
+ 72 20
* 125 11876
= 11877 319
= 0 10515
mulS 8 0
law 11880
refl 234
law 11882
subst 11879 234 11874 11881 11883
refl 11875
law 11885
subst 11878 11874 234 11884 11886
= 0 11877
* 125 298
+ 11871 319
= 11889 11890
* 140 11
+ 470 472
= 11892 11893
all 11894
spec 77 20 1181
spec 11895 62 11896
spec 11891 8 11897
subst 11888 11875 11870 11898 11886
subst 11873 11875 11837 11887 11899
+ 0 539
= 11868 11901
refl 11866
law 11903
subst 11902 85 86 1181 11904
subst 11869 11870 11837 11900 11905
mulS 72 0
law 11907
subst 11865 11866 11837 11906 11908
intro 11909
gen 11910
mp 11840 11863 11911
gen 11912
gen 11913
mp 90 11835 11914
intro 11915
* 938 8
= 11917 0
* 0 21
* 8 938
= 11920 0
+ 1678 67
+ 894 887
= 11923 0
+ 73 67
+ 161 887
= 11926 4742
spec 69 0 1181
spec 68 8 11928
refl 11925
law 11930
subst 11927 67 62 11929 11931
= 11923 10600
spec 68 20 11928
refl 11922
law 11935
subst 11933 1678 73 11934 11936
subst 11924 11925 80 11932 11937
* 8 126
+ 894 62
= 11939 11940
spec 76 20 10609
spec 11941 8 11942
subst 11921 11922 80 11938 11943
* 938 0
* 0 938
= 11945 11946
spec 69 21 1181
spec 11947 0 11948
subst 11918 11919 80 11944 11949
gen 11950
gen 11951
gen 11952
mp 84 11916 11953
intro 11954
* 20 3157
+ 72 233
= 11956 11957
imp 75 11958
all 11959
* 8 2
+ 62 8173
= 11961 11962
ind 75
* 20 2775
= 11965 0
= 72 0
+ 62 1
+ 72 1
= 11969 298
refl 11968
law 11971
subst 11970 1 8173 11858 11972
= 0 11969
add0 62
law 11975
subst 11974 11968 62 11976 11972
subst 11967 11968 11962 11973 11977
= 11965 73
refl 11961
law 11980
subst 11979 2 0 2587 11981
subst 11966 62 11962 11978 11982
mp 11963 11964 11983
* 125 3114
= 11985 0
* 20 12
* 125 2352
= 11988 0
+ 71 20
* 125 21
+ 11991 125
= 11992 0
+ 74 20
+ 539 161
+ 11995 125
= 11996 0
+ 73 20
+ 72 11998
+ 161 125
+ 539 12000
= 12001 540
mulS 20 0
law 12003
subst 10431 233 11998 12004 10433
refl 11999
law 12006
subst 12002 11998 233 12005 12007
+ 11995 0
+ 539 4742
= 12009 12010
+ 7307 0
+ 597 11
= 12012 12013
all 12014
spec 26 72 1181
spec 12015 73 12016
spec 12011 20 12017
subst 11997 11999 11957 12008 12018
= 11992 4972
refl 11990
law 12021
subst 12020 71 74 1181 12022
subst 11993 11994 11957 12019 12023
mulS 20 11
law 12025
subst 11989 11990 11957 12024 12026
= 11985 319
refl 11956
law 12029
subst 12028 3157 12 10763 12030
subst 11986 11987 11957 12027 12031
intro 12032
gen 12033
mp 11960 11984 12034
gen 12035
gen 12036
mp 78 11955 12037
intro 12038
* 206 8
= 234 12040
imp 68 12041
all 12042
= 11814 51
ind 68
= 8173 0
subst 5644 51 1 2789 5646
subst 12046 1 51 12047 11818
mp 12044 12045 12048
= 10515 0
= 11876 0
+ 67 8
* 9 20
= 0 12053
spec 65 0 1181
spec 64 8 12055
refl 12040
law 12057
subst 12054 12040 12052 12056 12058
= 11876 45
refl 11874
law 12061
subst 12060 62 67 1181 12062
subst 12051 12052 12040 12059 12063
subst 12050 11874 12040 12064 11881
intro 12065
gen 12066
mp 12043 12049 12067
gen 12068
mp 70 12039 12069
intro 12070
* 9 206
+ 234 206
= 12072 12073
imp 64 12074
all 12075
+ 11814 1
= 10205 12077
ind 64
= 10209 0
+ 8173 1
= 0 12081
add0 11814
law 12083
refl 12077
law 12085
subst 12082 12077 11814 12084 12086
subst 2885 11814 12077 12087 11851
subst 12080 1 12077 12088 10213
mp 12078 12079 12089
* 181 9
= 12091 0
+ 7579 181
= 12093 0
+ 63 9
+ 72 8
+ 12096 181
= 12097 0
+ 63 8
s 12099
+ 12096 20
s 12101
= 12102 0
+ 11874 0
s 12104
+ 11876 8
s 12106
= 12107 0
+ 11874 206
+ 11876 9
= 12110 2400
refl 12109
law 12112
subst 12111 11874 234 11884 12113
= 0 12110
addS 11874 0
law 12116
subst 12115 12109 12105 12117 12113
subst 12108 12109 12073 12114 12118
= 12102 206
+ 12096 0
+ 298 8
= 12121 12122
+ 7248 0
+ 540 8
= 12124 12125
all 12126
spec 32 62 1181
spec 12127 0 12128
spec 12123 8 12129
refl 12100
law 12131
subst 12120 12099 12104 12130 12132
subst 12103 12105 12073 12119 12133
addS 63 8
law 12135
subst 12098 12100 12073 12134 12136
= 12093 11005
subst 12138 61 63 1181 10340
subst 12094 12095 12073 12137 12139
mulS 9 0
law 12141
subst 12092 10338 12073 12140 12142
intro 12143
gen 12144
mp 12076 12090 12145
gen 12146
mp 66 12071 12147
intro 12148
* 54 206
= 12150 206
imp 59 12151
all 12152
* 54 1
= 12154 1
ind 59
mul0 54
law 12157
mp 12155 12156 12158
* 54 9
= 12160 0
= 2410 0
s 2688
s 2619
= 12164 0
s 58
s 2409
= 12167 206
refl 12166
law 12169
subst 12168 58 0 1181 12170
= 12164 206
add0 58
law 12173
refl 12163
law 12175
subst 12172 2688 58 12174 12176
subst 12165 12166 206 12171 12177
addS 58 1
law 12179
subst 12162 12163 206 12178 12180
mulS 54 0
law 12182
subst 12161 2509 206 12181 12183
intro 12184
gen 12185
mp 12153 12159 12186
mp 60 12149 12187
intro 12188
= 2145 0
+ 11814 0
+ 8173 8
= 12192 0
= 12192 16
refl 12191
law 12195
subst 12194 11814 1 11818 12196
subst 12193 5 0 4933 12197
mulS 0 1
law 12199
subst 12190 12191 0 12198 12200
gen 12201
mp 57 12189 12202
intro 12203
* 1 206
= 12205 1
imp 52 12206
all 12207
* 1 1
= 12209 1
ind 52
mul0 1
law 12212
mp 12210 12211 12213
* 1 9
= 12215 0
= 2415 0
add0 51
law 12218
subst 12217 51 1 1181 12219
mulS 1 0
law 12221
subst 12216 2508 1 12220 12222
intro 12223
gen 12224
mp 12208 12214 12225
mp 53 12204 12226
intro 12227
= 126 28
imp 12229 10440
= 141 11
imp 12231 3035
all 12232
spec 43 20 1181
spec 12233 8 12234
spec 12230 0 12235
= 148 0
= 9028 0
spec 17 8 4948
subst 12238 16 11 12239 1181
subst 12237 45 11 12240 9065
mp 39 12236 12241
intro 12242
gen 12243
gen 12244
gen 12245
mp 50 12228 12246
intro 12247
+ 20 206
= 12249 3157
imp 12250 40
imp 41 12251
all 12252
= 2775 2
imp 12254 117
ind 41
subst 11793 2 0 2587 1181
subst 613 2775 0 12257 11018
intro 12258
mp 12255 12256 12259
= 11078 12
inj 28 11
law 12262
+ 125 9
= 12264 0
subst 12265 3157 12 10763 1181
= 0 12264
addS 20 0
law 12268
refl 12249
law 12270
subst 12267 12249 11078 12269 12271
subst 11081 12249 12 12266 12272
mp 12261 12263 12273
mp 39 1181 12274
intro 12275
intro 12276
gen 12277
mp 12253 12260 12278
gen 12279
gen 12280
mp 44 12248 12281
intro 12282
+ 125 21
= 12284 0
+ 938 8
= 12286 0
+ 3106 0
+ 3124 0
+ 20 126
= 12289 12290
spec 11205 20 11206
spec 12291 0 12292
= 12286 16
spec 9063 8 9064
refl 22
law 12296
subst 12294 21 3106 12295 12297
subst 12287 12288 34 12293 12298
= 0 12286
+ 125 28
= 3083 12301
= 9519 10687
all 12303
spec 26 20 1181
spec 12304 8 12305
spec 12302 0 12306
subst 12300 22 23 12307 12297
subst 12285 22 34 12299 12308
gen 12309
gen 12310
gen 12311
mp 38 12283 12312
intro 12313
+ 20 16
+ 148 20
= 0 12316
spec 12304 0 12305
spec 11204 8 12318
refl 29
law 12320
subst 12317 29 12315 12319 12321
= 12284 126
refl 23
law 12324
subst 12323 11 16 9487 12325
subst 12285 12315 29 12322 12326
subst 12287 23 29 12327 12307
gen 12328
gen 12329
gen 12330
mp 33 12314 12331
intro 12332
+ 21 206
+ 20 3157
= 12334 12335
imp 24 12336
all 12337
+ 11 1
+ 8 2
= 12339 12340
ind 24
+ 21 1
= 12343 0
= 21 28
= 0 2775
refl 2
law 12347
subst 12346 2 0 2587 12348
refl 11
law 12350
subst 12345 0 2 12349 12351
add0 11
law 12353
subst 12344 11 12340 12352 12354
mp 12341 12342 12355
+ 938 9
= 12357 0
s 22
s 12286
= 12360 0
s 23
s 12284
= 12363 0
+ 20 12
+ 125 2352
= 12366 126
refl 12365
law 12368
subst 12367 12 3157 10764 12369
= 0 12366
addS 20 11
law 12372
subst 12371 12365 12362 12373 12369
subst 12364 12365 12335 12370 12374
= 12360 206
refl 12359
law 12377
subst 12376 22 23 1181 12378
subst 12361 12362 12335 12375 12379
addS 21 0
law 12381
subst 12358 12359 12335 12380 12382
intro 12383
gen 12384
mp 12338 12356 12385
gen 12386
gen 12387
mp 27 12333 12388
intro 12389
+ 206 8
= 3157 12391
imp 17 12392
all 12393
= 2 5
ind 17
= 0 2769
refl 5
law 12398
subst 12397 5 0 4933 12399
subst 11791 0 5 12400 2587
mp 12395 12396 12401
+ 9 20
= 0 12403
spec 14 0 1181
spec 13 8 12405
refl 12391
law 12407
subst 12404 12391 3158 12406 12408
= 2352 206
refl 12
law 12411
subst 12410 11 16 1181 12412
subst 2907 3158 12391 12409 12413
subst 3168 12 12391 12414 10763
intro 12415
gen 12416
mp 12394 12402 12417
gen 12418
mp 19 12390 12419
intro 12420
+ 9 206
s 3157
= 12422 12423
imp 13 12424
all 12425
+ 206 1
= 12427 4951
ind 13
+ 9 1
= 12430 0
subst 10957 0 2 12349 10979
add0 206
law 12433
subst 12431 206 4951 12432 12434
mp 12428 12429 12435
+ 181 9
= 12437 0
s 10
s 11013
= 12440 0
s 12
s 2352
= 12443 206
refl 12442
law 12445
subst 12444 12 3157 10764 12446
= 12440 206
refl 12439
law 12449
subst 12448 10 12 1181 12450
subst 12441 12442 12423 12447 12451
addS 9 0
law 12453
subst 12438 12439 12423 12452 12454
intro 12455
gen 12456
mp 12426 12436 12457
gen 12458
mp 15 12421 12459
intro 12460
+ 1 206
= 12462 206
imp 6 12463
all 12464
ind 6
mp 2624 12466 2594
+ 1 9
= 12468 0
s 5
s 2769
= 12471 206
refl 12470
law 12473
subst 12472 5 0 1181 12474
addS 1 0
law 12476
subst 12469 12470 206 12475 12477
intro 12478
gen 12479
mp 12465 12467 12480
mp 7 12461 12481
intro 12482
gen 2587
mp 4 12483 12484"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 17
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 17 result6 bodyOk)))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((n2 * n3) = (n0 * n1)) → (((n2 * n4) = n1) → (((n3 = n0) → ((n4 = (Nat.succ 0)) → False)) → False)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (n0 * n1))) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((n2 * n3) = (n0 * n1)) → (((n2 * n4) = n1) → ((n3 = n0) ∧ (n4 = (Nat.succ 0))))))))))))) :=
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
