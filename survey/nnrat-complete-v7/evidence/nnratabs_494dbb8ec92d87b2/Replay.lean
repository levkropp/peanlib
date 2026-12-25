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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
* 10 4
+ 11 11
+ 12 2
= 13 0
imp 14 6
all 15
imp 16 6
= 4 0
imp 17 18
imp 9 19
all 20
all 21"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
imp 188 105
imp 109 201
all 202
all 203
= 10 20
imp 205 95
all 206
imp 207 95
imp 184 208
all 209
all 210
imp 196 95
imp 212 188
all 213
all 214
= 113 8
= 20 0
+ 113 20
= 218 11
imp 217 219
imp 216 220
all 221
all 222
all 223
all 224
+ 57 0
= 177 226
all 227
* 1 20
+ 229 0
= 8 230
imp 105 231
all 232
all 233
all 234
v n6
v n5
+ 236 237
= 238 20
+ 128 113
= 240 8
* 236 0
+ 242 128
* 237 0
+ 244 113
+ 243 245
+ 76 8
= 246 247
imp 241 248
imp 239 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
= 226 20
imp 258 95
all 259
imp 260 95
= 226 8
imp 262 95
all 263
imp 264 95
= 226 75
imp 266 95
all 267
imp 268 95
imp 265 269
imp 261 270
all 271
all 272
* 113 20
= 274 65
imp 217 275
imp 216 276
all 277
all 278
all 279
all 280
* 237 128
= 282 20
* 237 113
= 284 8
* 128 0
+ 286 113
* 237 287
= 288 247
imp 285 289
imp 283 290
all 291
all 292
all 293
all 294
all 295
all 296
+ 75 75
+ 298 0
= 299 1
imp 300 95
all 301
imp 302 95
+ 8 8
+ 304 0
= 305 1
imp 306 95
all 307
imp 308 95
imp 265 95
imp 309 310
s 57
* 8 312
+ 1 313
s 314
+ 315 0
= 316 314
imp 317 95
all 318
imp 319 95
* 0 312
+ 1 321
hyp
spec 173 322 323
* 57 312
+ 304 325
+ 326 0
= 327 314
imp 328 95
all 329
imp 330 95
= 316 326
imp 332 95
all 333
imp 334 95
* 20 312
+ 1 336
s 337
+ 338 0
+ 20 20
+ 340 325
= 339 341
imp 342 95
all 343
imp 344 95
+ 341 0
= 346 8
imp 347 95
all 348
imp 349 95
= 339 8
imp 351 95
all 352
imp 353 95
imp 350 354
imp 345 355
* 113 312
+ 1 357
s 358
+ 359 0
= 360 20
imp 361 95
all 362
imp 363 95
= 360 8
imp 365 95
all 366
imp 367 95
imp 109 368
imp 364 369
all 370
+ 0 0
+ 372 325
s 322
spec 126 374 323
spec 371 373 375
spec 356 322 376
+ 374 57
= 378 373
spec 333 57 323
+ 315 57
= 381 0
* 312 0
+ 383 312
= 0 326
= 326 0
+ 383 1
+ 54 312
+ 387 388
+ 1 312
= 390 312
+ 312 1
= 392 312
= 389 384
imp 391 394
imp 393 395
= 390 8
+ 383 8
= 389 398
imp 397 399
imp 393 400
all 401
= 392 20
= 389 247
imp 397 404
imp 403 405
all 406
all 407
+ 1 113
= 409 8
+ 54 113
+ 387 411
= 412 247
imp 410 413
imp 403 414
all 415
all 416
all 417
+ 383 128
+ 419 411
= 420 247
imp 241 421
imp 403 422
all 423
all 424
all 425
all 426
+ 312 237
= 428 20
+ 419 245
= 430 247
imp 241 431
imp 429 432
all 433
all 434
all 435
all 436
all 437
spec 256 312 323
spec 438 1 439
spec 427 1 440
spec 418 312 441
spec 408 312 442
spec 402 312 443
spec 396 0 444
spec 3 312 323
mp 393 445 446
spec 6 312 323
mp 391 447 448
= 325 388
= 372 387
* 312 8
+ 452 1
= 304 453
= 325 0
+ 453 0
= 326 456
imp 455 457
imp 454 458
= 340 8
= 341 11
imp 455 461
imp 460 462
all 463
+ 113 113
= 465 8
+ 465 20
= 467 11
imp 217 468
imp 466 469
all 470
all 471
spec 224 372 323
spec 472 325 473
spec 464 387 474
spec 459 388 475
= 304 0
+ 61 1
+ 478 478
+ 1 1
= 480 1
+ 57 57
= 482 312
= 479 387
imp 481 484
imp 483 485
= 480 8
= 479 398
imp 487 488
imp 483 489
all 490
= 482 20
= 479 247
imp 487 493
imp 492 494
all 495
all 496
+ 61 113
+ 478 498
= 499 247
imp 410 500
imp 492 501
all 502
all 503
all 504
+ 61 128
+ 506 498
= 507 247
imp 241 508
imp 492 509
all 510
all 511
all 512
all 513
+ 57 237
= 515 20
+ 506 245
= 517 247
imp 241 518
imp 516 519
all 520
all 521
all 522
all 523
all 524
spec 256 57 323
spec 525 57 526
spec 514 1 527
spec 505 1 528
spec 497 312 529
spec 491 1 530
spec 486 0 531
= 482 0
+ 57 1
s 534
= 535 177
spec 3 57 323
refl 535
law 538
subst 536 534 57 537 539
addS 57 1
law 541
subst 533 535 312 540 542
mp 483 532 543
spec 3 1 323
mp 481 544 545
= 0 478
* 57 8
+ 548 1
= 8 549
+ 549 0
= 304 551
imp 105 552
imp 550 553
= 340 11
imp 217 555
imp 40 556
all 557
spec 224 0 323
spec 223 0 559
spec 558 478 560
spec 554 478 561
= 0 549
= 549 0
add0 0
law 565
= 549 2
spec 62 0 323
refl 478
law 569
subst 567 61 0 568 570
subst 564 2 0 566 571
subst 563 478 0 572 570
mp 547 562 573
mp 547 574 573
subst 477 479 387 546 575
mp 451 476 576
* 57 388
= 325 312
* 57 1
= 580 1
= 578 388
imp 579 582
imp 581 583
= 325 8
+ 54 8
= 578 586
imp 585 587
imp 581 588
all 589
= 580 20
= 578 247
imp 585 592
imp 591 593
all 594
all 595
* 57 113
= 597 8
* 57 411
= 599 247
imp 598 600
imp 591 601
all 602
all 603
all 604
* 57 128
= 606 20
* 57 287
= 608 247
imp 598 609
imp 607 610
all 611
all 612
all 613
all 614
spec 296 57 323
spec 615 1 616
spec 605 312 617
spec 596 1 618
spec 590 312 619
spec 584 0 620
spec 52 57 323
mp 581 621 622
spec 62 312 323
mp 579 623 624
= 312 388
= 57 57
= 312 0
= 325 61
imp 628 629
imp 627 630
= 57 8
= 325 65
imp 628 633
imp 632 634
all 635
* 57 20
= 637 65
imp 217 638
imp 632 639
all 640
all 641
spec 280 57 323
spec 642 312 643
spec 636 57 644
spec 631 388 645
= 57 0
+ 54 57
= 0 57
* 1 8
+ 650 0
= 57 651
imp 647 652
spec 234 0 323
spec 233 57 654
spec 653 57 655
refl 57
law 657
mp 627 656 658
subst 649 57 648 659 658
= 534 0
+ 54 1
+ 648 662
= 534 57
= 663 648
imp 664 665
imp 481 666
= 534 8
= 663 586
imp 668 669
imp 481 670
all 671
= 480 20
= 663 247
imp 668 674
imp 673 675
all 676
all 677
+ 57 113
= 679 8
+ 648 411
= 681 247
imp 680 682
imp 673 683
all 684
all 685
all 686
+ 54 128
+ 688 411
= 689 247
imp 241 690
imp 673 691
all 692
all 693
all 694
all 695
+ 1 237
= 697 20
+ 688 245
= 699 247
imp 241 700
imp 698 701
all 702
all 703
all 704
all 705
all 706
spec 256 1 323
spec 707 1 708
spec 696 57 709
spec 687 1 710
spec 678 1 711
spec 672 57 712
spec 667 0 713
mp 481 714 545
mp 664 715 537
= 1 662
= 57 648
+ 650 57
= 57 719
= 1 0
+ 719 0
= 534 722
imp 721 723
imp 720 724
= 534 11
imp 721 726
imp 632 727
all 728
+ 57 20
= 730 11
imp 217 731
imp 632 732
all 733
all 734
spec 224 57 323
spec 735 1 736
spec 729 648 737
spec 725 662 738
mp 718 739 659
= 1 1
= 1 651
imp 721 742
spec 233 1 654
spec 743 1 744
refl 1
law 746
mp 741 745 747
mp 717 740 748
subst 661 663 648 716 749
spec 227 1 323
subst 647 534 648 750 751
subst 647 648 57 660 752
mp 627 646 753
= 312 312
= 312 651
imp 628 756
spec 233 312 654
spec 757 312 758
refl 312
law 760
mp 755 759 761
mp 626 754 762
subst 455 578 388 625 763
mp 450 577 764
subst 386 389 384 449 765
refl 373
law 767
subst 385 373 384 766 768
+ 383 57
+ 770 648
= 771 384
imp 483 772
imp 393 773
= 482 8
= 771 398
imp 775 776
imp 393 777
all 778
= 771 247
imp 775 780
imp 403 781
all 782
all 783
+ 770 411
= 785 247
imp 680 786
imp 403 787
all 788
all 789
all 790
spec 427 57 440
spec 791 57 792
spec 784 312 793
spec 779 312 794
spec 774 0 795
mp 393 796 446
mp 483 797 543
= 374 770
+ 452 57
= 315 800
+ 800 0
= 381 802
imp 647 803
imp 801 804
= 338 8
+ 338 57
= 807 11
imp 647 808
imp 806 809
all 810
= 359 8
+ 359 20
= 813 11
imp 217 814
imp 812 815
all 816
all 817
spec 224 374 323
spec 818 57 819
spec 811 770 820
spec 805 648 821
= 315 0
+ 57 322
+ 57 314
= 825 0
+ 648 387
= 827 770
imp 664 828
imp 391 829
= 827 398
imp 668 831
imp 391 832
all 833
= 390 20
= 827 247
imp 668 836
imp 835 837
all 838
all 839
+ 383 113
+ 648 841
= 842 247
imp 680 843
imp 835 844
all 845
all 846
all 847
+ 688 841
= 849 247
imp 241 850
imp 835 851
all 852
all 853
all 854
all 855
spec 707 312 708
spec 856 57 857
spec 848 1 858
spec 840 312 859
spec 834 57 860
spec 830 0 861
mp 391 862 448
mp 664 863 537
= 322 387
= 314 0
= 825 722
imp 866 867
imp 720 868
= 337 0
+ 57 337
= 871 11
imp 870 872
imp 632 873
all 874
spec 735 322 736
spec 875 648 876
spec 869 387 877
mp 718 878 659
+ 662 387
= 880 387
imp 481 881
imp 391 882
= 880 398
imp 487 884
imp 391 885
all 886
= 880 247
imp 487 888
imp 835 889
all 890
all 891
+ 662 841
= 893 247
imp 410 894
imp 835 895
all 896
all 897
all 898
spec 856 1 857
spec 899 1 900
spec 892 312 901
spec 887 1 902
spec 883 0 903
mp 391 904 448
mp 481 905 545
= 321 387
+ 650 1
= 1 908
= 313 0
+ 908 0
= 314 911
imp 910 912
imp 909 913
= 1 8
= 336 0
= 337 11
imp 916 917
imp 915 918
all 919
+ 1 20
= 921 11
imp 217 922
imp 915 923
all 924
all 925
spec 224 1 323
spec 926 321 927
spec 920 662 928
spec 914 387 929
mp 717 930 748
= 452 0
* 312 478
* 312 1
= 934 1
* 312 57
= 936 312
= 933 387
imp 935 938
imp 937 939
= 934 8
= 933 398
imp 941 942
imp 937 943
all 944
= 936 20
= 933 247
imp 941 947
imp 946 948
all 949
all 950
* 312 113
= 952 8
* 312 498
= 954 247
imp 953 955
imp 946 956
all 957
all 958
all 959
* 312 128
= 961 20
* 312 287
= 963 247
imp 953 964
imp 962 965
all 966
all 967
all 968
all 969
spec 296 312 323
spec 970 57 971
spec 960 1 972
spec 951 312 973
spec 945 1 974
spec 940 0 975
spec 59 312 323
mp 937 976 977
spec 52 312 323
mp 935 978 979
= 452 383
imp 105 981
imp 755 982
= 312 8
* 312 20
= 985 65
imp 217 986
imp 984 987
all 988
all 989
spec 280 312 323
spec 990 0 991
spec 989 312 992
spec 983 478 993
mp 755 994 761
mp 547 995 573
subst 932 933 387 980 996
spec 72 0 323
spec 71 312 998
subst 910 383 387 997 999
mp 907 931 1000
subst 866 880 387 906 1001
mp 865 879 1002
subst 826 827 770 864 1003
spec 227 322 323
subst 823 824 770 1004 1005
mp 799 822 1006
mp 718 1007 659
subst 382 771 384 798 1008
subst 382 384 373 769 1009
mp 379 380 1010
intro 1011
mp 335 377 1012
+ 325 0
= 1014 313
imp 1015 95
all 1016
imp 1017 95
+ 340 0
= 1019 1
imp 1020 95
all 1021
imp 1022 95
= 1014 8
imp 1024 95
all 1025
imp 1026 95
+ 1 8
= 346 1028
imp 1029 95
all 1030
imp 1031 95
imp 1027 1032
imp 1023 1033
+ 465 0
= 1035 1
imp 1036 95
all 1037
imp 1038 95
+ 467 0
= 1040 1028
imp 1041 95
all 1042
imp 1043 95
imp 109 1044
imp 1039 1045
all 1046
+ 128 128
+ 1048 0
= 1049 113
imp 1050 95
all 1051
imp 1052 95
+ 1048 20
+ 1054 0
= 1055 136
imp 1056 95
all 1057
imp 1058 95
imp 109 1059
imp 1053 1060
all 1061
all 1062
spec 145 372 323
spec 1063 1 1064
spec 1047 325 1065
spec 1034 321 1066
mp 309 1067 323
+ 312 0
= 1069 312
imp 1070 95
all 1071
imp 1072 95
= 1069 8
imp 1074 95
all 1075
imp 1076 95
= 1014 75
imp 1078 95
all 1079
imp 1080 95
imp 1077 1081
imp 261 1082
= 226 113
imp 1084 95
all 1085
imp 1086 95
+ 637 0
= 1088 149
imp 1089 95
all 1090
imp 1091 95
imp 109 1092
imp 1087 1093
all 1094
all 1095
spec 158 57 323
spec 1096 0 1097
spec 1095 312 1098
spec 1083 312 1099
mp 265 1100 323
spec 98 312 323
mp 1073 1101 1102
mp 1018 1068 1103
mp 331 1013 1104
mp 320 324 1105
intro 1106
intro 1107
gen 1108
spec 311 65 1109
mp 303 1110 323
mp 269 1111 323
intro 1112
= 226 149
imp 1114 95
all 1115
imp 1116 95
imp 265 1117
imp 1087 1118
spec 272 8 323
spec 1119 0 1120
mp 261 1121 323
mp 265 1122 323
mp 269 1113 1123
intro 1124
= 28 1
imp 1126 95
all 1127
imp 1128 95
imp 1129 95
imp 122 95
= 10 113
imp 1132 95
all 1133
imp 1134 95
imp 1131 1135
spec 210 8 323
spec 1136 1 1137
= 8 1
= 11 1
imp 1140 95
all 1141
imp 1142 95
imp 1143 175
spec 203 0 323
spec 202 1 1145
imp 310 1143
spec 214 1 323
spec 1147 0 1148
s 1028
+ 1150 0
= 1151 1028
imp 1152 95
all 1153
imp 1154 95
spec 173 5 323
+ 8 57
+ 1157 0
= 1158 1028
imp 1159 95
all 1160
imp 1161 95
= 1151 1157
imp 1163 95
all 1164
imp 1165 95
s 921
+ 1167 0
+ 20 57
= 1168 1169
imp 1170 95
all 1171
imp 1172 95
+ 1169 0
= 1174 8
imp 1175 95
all 1176
imp 1177 95
= 1168 8
imp 1179 95
all 1180
imp 1181 95
imp 1178 1182
imp 1173 1183
s 409
+ 1185 0
= 1186 20
imp 1187 95
all 1188
imp 1189 95
= 1186 8
imp 1191 95
all 1192
imp 1193 95
imp 109 1194
imp 1190 1195
all 1196
+ 0 57
s 5
spec 126 1199 323
spec 1197 1198 1200
spec 1184 5 1201
+ 1199 1
= 1203 1198
spec 1164 1 323
+ 1150 1
= 1206 0
+ 61 57
= 0 1157
= 1157 0
+ 478 648
+ 1 57
= 1212 57
= 1211 1208
imp 1213 1214
imp 664 1215
= 1212 8
+ 61 8
= 1211 1218
imp 1217 1219
imp 664 1220
all 1221
= 534 20
= 1211 247
imp 1217 1224
imp 1223 1225
all 1226
all 1227
+ 478 411
= 1229 247
imp 410 1230
imp 1223 1231
all 1232
all 1233
all 1234
+ 506 411
= 1236 247
imp 241 1237
imp 1223 1238
all 1239
all 1240
all 1241
all 1242
spec 525 1 526
spec 1243 1 1244
spec 1235 57 1245
spec 1228 57 1246
spec 1222 57 1247
spec 1216 0 1248
mp 664 1249 537
spec 6 57 323
mp 1213 1250 1251
= 1157 551
imp 647 1253
imp 550 1254
= 1169 11
imp 647 1256
imp 40 1257
all 1258
spec 223 57 559
spec 1259 478 1260
spec 1255 648 1261
mp 547 1262 573
mp 718 1263 752
subst 1210 1211 1208 1252 1264
refl 1198
law 1266
subst 1209 1198 1208 1265 1267
+ 1208 662
= 1269 1208
imp 664 1270
imp 664 1271
= 1269 1218
imp 668 1273
imp 664 1274
all 1275
= 1269 247
imp 668 1277
imp 1223 1278
all 1279
all 1280
+ 1208 411
= 1282 247
imp 680 1283
imp 1223 1284
all 1285
all 1286
all 1287
spec 1243 57 1244
spec 1288 1 1289
spec 1281 57 1290
spec 1276 57 1291
spec 1272 0 1292
mp 664 1293 537
mp 664 1294 537
= 1199 1208
+ 548 57
= 1150 1297
+ 1297 0
= 1206 1299
imp 721 1300
imp 1298 1301
= 1167 8
+ 1167 1
= 1304 11
imp 721 1305
imp 1303 1306
all 1307
= 1185 8
+ 1185 20
= 1310 11
imp 217 1311
imp 1309 1312
all 1313
all 1314
spec 224 1199 323
spec 1315 1 1316
spec 1308 1208 1317
spec 1302 662 1318
= 1150 0
+ 57 5
+ 57 1028
= 1322 0
+ 648 478
= 1324 1208
imp 664 1325
imp 1213 1326
= 1324 1218
imp 668 1328
imp 1213 1329
all 1330
= 1212 20
= 1324 247
imp 668 1333
imp 1332 1334
all 1335
all 1336
+ 648 498
= 1338 247
imp 680 1339
imp 1332 1340
all 1341
all 1342
all 1343
+ 688 498
= 1345 247
imp 241 1346
imp 1332 1347
all 1348
all 1349
all 1350
all 1351
spec 707 57 708
spec 1352 57 1353
spec 1344 1 1354
spec 1337 57 1355
spec 1331 57 1356
spec 1327 0 1357
mp 1213 1358 1251
mp 664 1359 537
= 5 478
= 1028 0
= 1322 722
imp 1362 1363
imp 720 1364
= 921 0
+ 57 921
= 1367 11
imp 1366 1368
imp 632 1369
all 1370
spec 735 5 736
spec 1371 648 1372
spec 1365 478 1373
mp 718 1374 659
+ 662 478
= 1376 478
imp 481 1377
imp 1213 1378
= 1376 1218
imp 487 1380
imp 1213 1381
all 1382
= 1376 247
imp 487 1384
imp 1332 1385
all 1386
all 1387
+ 662 498
= 1389 247
imp 410 1390
imp 1332 1391
all 1392
all 1393
all 1394
spec 1352 1 1353
spec 1395 1 1396
spec 1388 57 1397
spec 1383 1 1398
spec 1379 0 1399
mp 1213 1400 1251
mp 481 1401 545
= 1028 911
imp 105 1403
imp 909 1404
spec 926 0 927
spec 925 662 1406
spec 1405 478 1407
mp 717 1408 748
mp 547 1409 573
subst 1362 1376 478 1402 1410
mp 1361 1375 1411
subst 1323 1324 1208 1360 1412
spec 227 5 323
subst 1320 1321 1208 1413 1414
mp 1296 1319 1415
mp 717 1416 748
subst 1207 1269 1208 1295 1417
subst 1207 1208 1198 1268 1418
mp 1204 1205 1419
intro 1420
mp 1166 1202 1421
= 1174 1028
imp 1423 95
all 1424
imp 1425 95
imp 265 1426
imp 1129 1427
= 114 1
imp 1429 95
all 1430
imp 1431 95
+ 218 0
= 1433 1028
imp 1434 95
all 1435
imp 1436 95
imp 109 1437
imp 1432 1438
all 1439
spec 145 0 323
spec 144 1 1441
spec 1440 57 1442
spec 1428 0 1443
mp 1143 1444 323
mp 265 1445 323
mp 1162 1422 1446
mp 1155 1156 1447
intro 1448
mp 310 1149 1449
mp 1143 1146 1450
= 10 1
imp 1452 95
all 1453
imp 1454 95
imp 1455 95
spec 214 0 323
spec 213 1 1457
= 226 1
imp 1459 95
all 1460
imp 1461 95
spec 173 1 323
= 226 9
imp 1464 95
all 1465
imp 1466 95
= 226 160
imp 1468 95
all 1469
imp 1470 95
imp 196 265
imp 1471 1472
imp 109 265
imp 261 1474
all 1475
spec 126 57 323
spec 1476 177 1477
spec 1473 1 1478
= 226 177
spec 1465 0 323
+ 57 8
= 1482 0
= 0 9
= 9 0
= 1482 722
imp 105 1486
imp 720 1487
spec 735 0 736
spec 734 648 1489
spec 1488 478 1490
mp 718 1491 659
mp 547 1492 573
subst 1483 1324 1208 1360 1493
spec 227 0 323
subst 1485 226 1208 1494 1495
refl 177
law 1497
subst 1484 177 1208 1496 1498
mp 718 1491 752
mp 547 1500 573
subst 1483 1324 1208 1360 1501
subst 1483 1208 177 1499 1502
mp 1480 1481 1503
intro 1504
mp 1467 1479 1505
mp 1455 1506 323
mp 1462 1463 1507
intro 1508
mp 1456 1458 1509
mp 103 1451 1510
intro 1511
gen 1512
spec 1144 8 1513
mp 1129 1514 323
mp 1139 323 1515
intro 1516
mp 1130 1138 1517
mp 261 1125 1518
intro 1519
dne 1520
intro 1521
intro 1522
gen 1523
gen 1524
intro 1525
* 237 8
+ 1527 128
* 236 1528
= 1529 0
* 282 0
+ 1531 284
* 236 237
* 1533 8
* 236 128
+ 1534 1535
= 1536 0
+ 76 284
+ 149 1535
+ 149 0
= 1539 1540
refl 1538
law 1542
subst 1541 284 8 323 1543
+ 70 1535
= 1536 1545
refl 1532
law 1547
subst 1546 282 20 323 1548
subst 1537 1538 247 1544 1549
* 128 237
* 0 1551
* 113 237
+ 1552 1553
= 0 1536
+ 1552 284
* 237 236
* 8 1557
+ 1558 1535
+ 1558 0
= 1559 1560
* 0 236
= 242 1562
spec 72 237 323
spec 1563 113 1564
refl 1556
law 1566
subst 1561 284 1553 1565 1567
+ 0 1535
= 1536 1569
= 1534 0
* 1551 0
* 1557 8
= 1573 0
* 0 237
* 128 1575
* 8 236
* 237 1577
= 1578 0
* 0 128
* 1580 237
* 8 237
* 1582 0
* 8 244
= 1583 1584
spec 92 0 323
spec 91 128 1586
spec 1585 237 1587
* 286 237
* 1527 236
= 1590 1562
= 244 1575
spec 72 128 323
spec 1592 0 1593
refl 1589
law 1595
subst 1591 286 1580 1594 1596
= 0 1590
* 1527 0
* 237 65
= 1599 1600
* 236 8
* 1602 0
* 236 65
= 1603 1604
all 1605
spec 92 128 323
spec 1606 0 1607
spec 1601 237 1608
subst 1598 1589 1576 1609 1596
subst 1579 1589 1581 1597 1610
subst 1579 1581 1552 1588 1611
* 128 244
* 237 1602
= 1614 244
spec 1563 0 1564
refl 1613
law 1617
subst 1615 244 1575 1616 1618
* 1557 0
* 237 242
= 1620 1621
spec 1606 237 1607
spec 1622 0 1623
subst 1574 1613 1576 1619 1624
subst 1574 1576 1552 1612 1625
= 1534 70
spec 1563 128 1564
refl 1531
law 1629
subst 1627 282 1551 1628 1630
subst 1571 1572 1552 1626 1631
subst 1570 1531 1552 1632 1548
subst 1537 1556 1554 1568 1633
subst 1555 1532 1554 1634 1548
+ 1580 113
* 237 1636
+ 1582 128
* 236 1638
= 1639 0
* 237 1580
+ 1641 284
* 236 1582
+ 1643 1535
= 1644 0
= 1644 1569
= 1643 0
* 0 282
* 8 1533
= 1649 65
refl 1648
law 1651
subst 1650 282 1551 1628 1652
* 1575 128
* 1577 0
* 8 242
= 1655 1656
spec 91 237 1586
spec 1657 128 1658
* 244 128
* 1602 237
= 1661 1575
refl 1660
law 1663
subst 1662 244 1575 1616 1664
= 0 1661
v n7
* 1667 8
* 1668 0
* 1667 65
= 1669 1670
all 1671
spec 92 237 323
spec 1672 0 1673
spec 1605 128 1674
subst 1666 1660 1641 1675 1664
subst 1647 1660 1654 1665 1676
subst 1647 1654 1648 1659 1677
subst 1647 1648 1552 1653 1678
refl 1642
law 1680
subst 1646 1641 1552 1679 1681
subst 1645 1556 1554 1568 1682
+ 1582 0
* 236 1684
+ 1643 242
= 1685 1686
* 1667 11
* 1667 0
+ 1668 1689
= 1688 1690
all 1691
spec 80 237 323
spec 1692 1580 1693
spec 1687 113 1694
subst 1640 1642 1554 1683 1695
= 1529 242
+ 0 128
= 1528 1698
refl 287
law 1700
subst 1699 286 1580 1594 1701
refl 288
law 1703
subst 1697 287 1636 1702 1704
subst 1530 1637 1554 1696 1705
subst 1530 1554 1532 1635 1706
subst 1530 1532 247 1550 1707
intro 1708
intro 1709
gen 1710
gen 1711
gen 1712
gen 1713
gen 1714
gen 1715
mp 297 1526 1716
intro 1717
* 128 113
= 1719 0
* 8 20
* 20 113
= 1722 76
refl 1721
law 1724
subst 1723 20 0 323 1725
* 0 113
= 1719 1727
refl 274
law 1729
subst 1728 113 8 323 1730
subst 1720 1721 65 1726 1731
intro 1732
intro 1733
gen 1734
gen 1735
gen 1736
gen 1737
mp 281 1718 1738
intro 1739
* 57 57
+ 1741 0
= 1742 75
imp 1743 95
all 1744
imp 1745 95
= 226 1741
imp 1747 95
all 1748
imp 1749 95
= 1742 8
imp 1751 95
all 1752
imp 1753 95
imp 1754 265
imp 1750 1755
spec 1476 1741 1477
spec 1756 65 1757
= 57 1741
imp 647 265
spec 111 57 323
spec 1760 1741 1761
= 0 1741
spec 62 57 323
refl 1741
law 1765
subst 1763 1741 57 1764 1766
mp 1759 1762 1767
mp 1750 1758 1768
= 1742 149
imp 1770 95
all 1771
imp 1772 95
imp 265 1773
imp 1087 1774
= 226 128
imp 1776 95
all 1777
imp 1778 95
* 128 8
= 1088 1780
imp 1781 95
all 1782
imp 1783 95
imp 109 1784
imp 1779 1785
all 1786
spec 1096 8 1097
spec 1787 57 1788
spec 1775 0 1789
mp 261 1790 323
mp 265 1791 323
mp 1746 1769 1792
intro 1793
intro 1794
gen 1795
gen 1796
mp 273 1740 1797
intro 1798
+ 1668 237
+ 1602 128
+ 1800 1801
= 1802 0
* 238 0
+ 1804 240
+ 1667 236
* 1806 8
+ 237 128
+ 1807 1808
= 1809 0
+ 76 240
+ 149 1808
= 1812 1540
refl 1811
law 1814
subst 1813 240 8 323 1815
+ 70 1808
= 1809 1817
refl 1805
law 1819
subst 1818 238 20 323 1820
subst 1810 1811 247 1816 1821
+ 113 128
+ 1562 1823
+ 1575 1824
= 0 1809
+ 1575 1562
+ 1827 1823
* 8 1667
+ 1577 1829
+ 1830 0
+ 1829 0
+ 1577 1832
= 1831 1833
* 20 1667
+ 1835 8
+ 1836 0
+ 1835 11
= 1837 1838
all 1839
spec 26 1575 323
spec 1840 1562 1841
spec 1834 1823 1842
+ 1827 240
+ 1830 1808
= 1845 1831
+ 237 0
+ 0 237
= 1847 1848
spec 18 128 323
spec 1849 113 1850
refl 1844
law 1852
subst 1846 240 1823 1851 1853
+ 0 1808
= 1809 1855
= 1807 0
+ 237 236
* 1858 0
+ 236 1667
* 1860 8
= 1861 0
+ 244 242
+ 1602 1668
= 1864 0
+ 1575 242
+ 1577 1668
+ 1577 0
= 1867 1868
* 0 1667
= 1689 1870
spec 72 236 323
spec 1871 0 1872
refl 1866
law 1874
subst 1869 242 1562 1873 1875
+ 0 1668
= 1864 1877
refl 1863
law 1879
subst 1878 244 1575 1616 1880
subst 1865 1866 1827 1876 1881
* 1860 0
+ 242 1689
= 1883 1884
+ 1667 8
* 1886 0
+ 1689 65
= 1887 1888
all 1889
spec 86 237 323
spec 1890 236 1891
spec 1885 0 1892
subst 1862 1863 1827 1882 1893
= 1807 70
+ 1667 0
+ 0 1667
= 1896 1897
spec 18 236 323
spec 1898 237 1899
refl 1804
law 1901
subst 1895 238 1858 1900 1902
subst 1857 1859 1827 1894 1903
subst 1856 1804 1827 1904 1820
subst 1810 1844 1828 1854 1905
subst 1810 1828 1825 1843 1906
subst 1826 1805 1825 1907 1820
+ 1562 128
+ 1575 113
+ 1909 1910
+ 1829 237
+ 1577 128
+ 1912 1913
= 1914 0
+ 1575 1823
+ 1562 1916
+ 1829 1868
= 1918 1833
v n8
* 20 1920
+ 1921 11
+ 1921 0
+ 8 1923
= 1922 1924
all 1925
spec 37 1562 323
spec 1926 1575 1927
spec 1919 1823 1928
+ 128 1910
+ 1562 1930
+ 237 1913
+ 1829 1932
= 1933 1832
= 1932 0
+ 1575 240
+ 1577 1808
= 1937 1868
refl 1936
law 1939
subst 1938 240 1823 1851 1940
+ 237 1868
+ 1577 1847
= 1942 1943
+ 236 11
+ 236 0
+ 8 1946
= 1945 1947
all 1948
spec 37 128 323
spec 1949 1575 1950
spec 1944 113 1951
subst 1935 1936 1916 1941 1952
refl 1931
law 1954
subst 1934 1930 1916 1953 1955
+ 1912 0
+ 1829 1847
= 1957 1958
+ 1921 8
+ 1960 0
= 1961 1922
all 1962
spec 26 1562 323
spec 1963 128 1964
spec 1959 1910 1965
subst 1915 1931 1917 1956 1966
subst 1915 1917 1825 1929 1967
+ 1909 245
+ 1912 1801
= 1970 1957
= 1801 1698
refl 245
law 1973
subst 1972 244 1575 1616 1974
refl 1969
law 1976
subst 1971 245 1910 1975 1977
+ 0 1801
= 1802 1979
= 1800 1848
refl 243
law 1982
subst 1981 242 1562 1873 1983
refl 246
law 1985
subst 1980 243 1909 1984 1986
subst 1803 1969 1911 1978 1987
subst 1803 1911 1825 1968 1988
subst 1803 1825 1805 1908 1989
subst 1803 1805 247 1822 1990
intro 1991
intro 1992
gen 1993
gen 1994
gen 1995
gen 1996
gen 1997
gen 1998
gen 1999
mp 257 1799 2000
intro 2001
* 1 113
+ 2003 8
= 0 2004
= 2004 0
spec 6 0 323
= 2004 16
spec 55 20 323
refl 230
law 2010
subst 2008 229 1 2009 2011
subst 2006 5 0 2007 2012
subst 2005 230 0 2013 2011
subst 217 0 230 2014 323
intro 2015
gen 2016
gen 2017
gen 2018
mp 235 2002 2019
intro 2020
spec 18 0 323
spec 17 57 2022
s 2
+ 8 1
s 2025
= 2026 177
refl 2024
law 2028
subst 2027 2 0 566 2029
addS 0 1
law 2031
subst 1210 2024 177 2030 2032
subst 1209 1198 177 2033 1267
subst 1485 1198 226 2023 2034
gen 2035
mp 228 2021 2036
intro 2037
= 240 0
+ 8 20
+ 20 113
= 2041 28
refl 2040
law 2043
subst 2042 20 0 323 2044
+ 0 113
= 240 2046
refl 218
law 2048
subst 2047 113 8 323 2049
subst 2039 2040 11 2045 2050
intro 2051
intro 2052
gen 2053
gen 2054
gen 2055
gen 2056
mp 225 2038 2057
intro 2058
imp 188 95
spec 210 0 323
spec 209 8 2061
mp 2060 2062 323
mp 196 323 2063
intro 2064
dne 2065
intro 2066
gen 2067
gen 2068
mp 215 2059 2069
intro 2070
= 0 8
imp 2072 95
spec 199 0 323
spec 198 8 2074
= 11 113
imp 2076 95
all 2077
imp 2078 95
imp 1131 2079
spec 190 8 323
spec 2080 0 2081
mp 184 2082 323
mp 188 2075 2083
imp 217 122
spec 111 8 323
spec 2085 0 2086
refl 0
law 2088
subst 2072 0 8 323 2089
mp 105 2087 2090
mp 109 323 2091
intro 2092
mp 2073 2084 2093
intro 2094
gen 2095
gen 2096
mp 211 2071 2097
intro 2098
= 161 20
imp 2100 95
all 2101
imp 2102 95
spec 173 8 323
s 113
+ 2105 0
= 2106 20
imp 2107 95
all 2108
imp 2109 95
= 2106 8
imp 2111 95
all 2112
imp 2113 95
imp 109 2114
imp 2110 2115
s 128
+ 2117 0
= 2118 20
imp 2119 95
all 2120
imp 2121 95
= 2118 8
imp 2123 95
all 2124
imp 2125 95
imp 109 2126
imp 2122 2127
all 2128
spec 126 9 323
spec 2129 0 2130
spec 2116 8 2131
imp 217 95
imp 2133 2114
imp 122 2134
spec 199 8 323
spec 2135 0 2136
mp 109 2137 323
mp 192 2138 323
mp 196 2132 2139
mp 188 2140 323
mp 2103 2104 2141
intro 2142
dne 2143
intro 2144
intro 2145
gen 2146
gen 2147
mp 204 2099 2148
intro 2149
spec 182 0 323
mp 176 2151 323
= 2118 113
imp 2153 95
all 2154
imp 2155 95
spec 2154 0 323
+ 2117 8
= 2158 0
= 0 113
= 0 134
refl 136
law 2162
subst 2161 136 20 323 2163
refl 20
law 2165
subst 2160 20 136 2164 2166
= 2158 129
= 0 20
refl 8
law 2170
subst 2169 8 177 323 2171
+ 57 2046
+ 113 177
+ 128 9
= 0 2175
= 2175 0
+ 113 226
+ 128 1482
= 2179 0
+ 57 114
+ 128 8
+ 57 2182
= 2183 226
= 129 1698
spec 18 113 323
spec 2185 0 2186
refl 2181
law 2188
subst 2184 114 2046 2187 2189
+ 128 226
+ 57 129
= 2191 2192
+ 237 11
+ 8 1847
= 2194 2195
all 2196
spec 37 113 323
spec 2197 57 2198
spec 2193 0 2199
subst 2180 2181 2173 2190 2200
= 2175 129
refl 2174
law 2203
subst 2202 177 226 2035 2204
subst 2177 2178 2173 2201 2205
subst 2176 2174 2173 2206 2204
+ 679 0
+ 57 128
+ 2209 8
= 2210 0
+ 2209 0
= 2212 2192
+ 1482 0
+ 57 11
= 2214 2215
all 2216
spec 26 57 323
spec 2217 113 2218
spec 2213 0 2219
subst 2211 2181 2173 2190 2220
= 2158 16
= 2117 0
+ 113 57
spec 2185 57 2186
+ 128 57
= 0 2226
= 2226 0
+ 113 1
s 2229
+ 128 1
s 2231
= 2232 177
add0 113
law 2234
refl 2230
law 2236
subst 2233 2229 113 2235 2237
addS 113 1
law 2239
subst 2228 2230 2105 2238 2240
refl 2224
law 2242
subst 2227 2224 2105 2241 2243
subst 2223 2224 679 2225 2244
refl 2106
law 2246
subst 2222 2105 679 2245 2247
subst 2159 2208 2173 2221 2248
subst 2159 2173 2174 2207 2249
subst 2168 177 8 2172 2250
subst 2159 136 20 2167 2251
mp 2107 2157 2252
intro 2253
mp 2156 323 2254
intro 2255
gen 2256
mp 180 2152 2257
intro 2258
dne 2259
mp 2110 323 2260
intro 2261
= 113 0
= 113 114
subst 2072 0 1 323 2089
= 0 2229
+ 20 1
add0 20
law 2268
refl 2267
law 2270
subst 2266 2267 20 2269 2271
subst 2264 1 0 2265 2272
subst 2263 28 8 323 2273
mp 40 323 2274
intro 2275
dne 2276
mp 2110 323 2277
intro 2278
mp 176 2262 2279
intro 2280
dne 2281
mp 2110 323 2282
intro 2283
gen 2284
mp 108 323 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
mp 200 2150 2292
intro 2293
= 11 160
imp 2295 95
all 2296
imp 2297 95
imp 212 2298
all 2299
imp 190 2300
all 2301
imp 103 95
imp 2303 1143
all 2304
ind 190
spec 103 0 323
mp 103 323 2307
intro 2308
dne 2309
intro 2310
gen 2311
mp 2305 2306 2312
= 28 2105
imp 2314 95
all 2315
imp 2316 95
= 11 2117
imp 2318 95
all 2319
imp 2320 95
spec 167 0 323
spec 166 20 2322
= 129 8
imp 2324 95
all 2325
imp 2326 95
imp 2327 95
= 11 128
imp 2329 95
all 2330
imp 2331 95
imp 2328 2332
spec 2333 0 323
= 2118 9
imp 2335 95
all 2336
imp 2337 95
imp 2327 2338
spec 167 20 323
spec 2339 0 2340
mp 122 2341 323
subst 2126 177 8 2172 2342
mp 2110 323 2343
intro 2344
mp 1131 2334 2345
mp 2079 2323 2346
subst 2321 177 8 2172 2347
mp 2317 323 2348
intro 2349
gen 2350
mp 180 2152 2351
intro 2352
dne 2353
mp 2298 323 2354
intro 2355
= 11 2105
imp 2357 95
all 2358
imp 2359 95
spec 103 9 323
subst 2360 1 0 2265 2361
mp 2298 323 2362
intro 2363
mp 176 2356 2364
intro 2365
dne 2366
intro 2367
gen 2368
intro 2369
gen 2370
mp 2302 2313 2371
mp 191 2294 2372
intro 2373
= 177 1
imp 2375 95
= 9 177
imp 2377 95
all 2378
imp 2379 95
imp 2376 2380
imp 182 2381
all 2382
imp 741 95
= 1 177
imp 2385 95
all 2386
imp 2387 95
imp 2384 2388
ind 182
mp 741 323 747
intro 2391
dne 2392
intro 2393
mp 2389 2390 2394
= 177 177
spec 2378 0 323
mp 2396 2397 1498
intro 2398
intro 2399
intro 2400
gen 2401
mp 2383 2395 2402
mp 183 2374 2403
intro 2404
nz 0
law 2406
+ 8 177
= 2408 2025
+ 0 9
= 2410 2
= 9 1
imp 2411 2412
+ 0 160
= 2414 16
= 160 8
imp 2415 2416
all 2417
spec 49 177 323
spec 2418 1 2419
spec 2413 8 2420
+ 20 9
= 2422 0
+ 160 8
= 2424 0
= 0 2267
add0 8
law 2427
refl 2025
law 2429
subst 2426 2025 8 2428 2430
subst 2425 8 2025 2431 323
+ 57 16
= 0 2424
+ 730 8
= 2435 0
+ 57 21
= 2437 226
= 28 45
spec 18 8 323
spec 2439 0 2440
refl 2215
law 2442
subst 2438 11 16 2441 2443
+ 730 0
+ 57 28
= 2445 2446
spec 2217 8 2218
spec 2447 0 2448
subst 2436 2215 2433 2444 2449
= 2424 16
= 160 0
spec 2439 57 2440
= 0 1169
= 1169 0
s 2267
= 2456 177
refl 2026
law 2458
subst 2457 2025 8 2428 2459
addS 8 1
law 2461
subst 2455 2026 9 2460 2462
refl 1157
law 2464
subst 2454 1157 9 2463 2465
subst 2452 1157 1482 2453 2466
refl 10
law 2468
subst 2451 9 1482 2467 2469
subst 2425 2214 2433 2450 2470
subst 2434 10 2433 2471 2469
+ 8 226
+ 20 1482
= 2474 0
+ 20 226
= 2476 2446
+ 113 11
+ 8 114
= 2478 2479
all 2480
spec 37 8 323
spec 2481 57 2482
spec 2477 0 2483
subst 2475 2215 2433 2444 2484
= 2422 28
refl 2408
law 2487
subst 2486 177 226 2035 2488
subst 2423 2473 2433 2485 2489
subst 2423 2433 10 2472 2490
subst 2423 10 2025 2432 2491
mp 2409 2421 2492
mp 2375 2407 2493
mp 95 323 2494
intro 2495
gen 2496
mp 171 323 2497
intro 2498
dne 2499
intro 2500
gen 2501
mp 174 2405 2502
intro 2503
= 2106 160
imp 2505 95
all 2506
imp 2507 95
spec 2506 0 323
+ 2105 8
= 2510 177
= 0 136
refl 28
law 2513
subst 2512 28 8 323 2514
subst 2169 8 28 2515 2171
= 2510 0
+ 57 45
s 28
s 136
= 0 2520
= 2520 0
+ 45 57
+ 8 113
+ 2524 57
= 2525 0
+ 0 730
= 2473 2215
spec 37 0 323
spec 36 57 2529
spec 2528 20 2530
+ 0 1169
+ 8 2224
= 2533 11
= 114 2046
spec 18 20 323
spec 2535 57 2536
refl 2532
law 2538
subst 2534 1169 730 2537 2539
+ 2524 0
= 2541 2479
spec 26 0 323
spec 25 20 2543
spec 2542 57 2544
subst 2526 2532 2527 2540 2545
subst 2526 2527 2518 2531 2546
s 45
= 0 2525
+ 45 1
s 2550
+ 2524 1
s 2552
= 2553 177
add0 45
law 2555
refl 2551
law 2557
subst 2554 2550 45 2556 2558
addS 45 1
law 2560
subst 2526 2551 2548 2559 2561
refl 2523
law 2563
subst 2549 2523 2548 2562 2564
= 2520 177
spec 2535 0 2536
refl 2519
law 2568
subst 2566 28 45 2567 2569
subst 2522 2548 2523 2565 2570
subst 2522 2523 2518 2547 2571
subst 2521 2519 2518 2572 2569
+ 679 8
= 2574 0
+ 57 136
= 2576 226
refl 2446
law 2578
subst 2577 28 45 2567 2579
= 2208 2181
spec 2217 20 2218
spec 2581 0 2582
subst 2575 2446 2518 2580 2583
= 2510 16
= 2105 0
= 0 2224
= 2224 0
= 2230 177
refl 2456
law 2590
subst 2589 2267 20 2269 2591
addS 20 1
law 2593
subst 2588 2456 160 2592 2594
refl 1169
law 2596
subst 2587 1169 160 2595 2597
subst 2586 1169 730 2537 2598
refl 161
law 2600
subst 2585 160 730 2599 2601
subst 2517 2445 2518 2584 2602
subst 2517 2518 2519 2573 2603
subst 2511 28 8 2516 2604
mp 162 2509 2605
intro 2606
mp 2508 323 2607
intro 2608
gen 2609
mp 108 323 2610
intro 2611
dne 2612
intro 2613
gen 2614
gen 2615
mp 168 2504 2616
intro 2617
+ 284 0
= 2619 147
imp 2620 95
all 2621
imp 2622 95
+ 1535 0
= 2624 284
imp 2625 95
all 2626
imp 2627 95
* 8 113
+ 2629 286
+ 284 2630
= 2631 147
spec 2626 2630 323
* 20 128
+ 2634 70
+ 1535 2635
= 2636 1727
+ 237 8
= 0 237
+ 236 20
= 0 2640
refl 2638
law 2642
subst 2641 2638 128 323 2643
refl 128
law 2645
subst 2639 128 2638 2644 2646
* 2640 8
+ 2634 2648
+ 1535 2649
* 2640 0
= 2650 2651
= 0 2182
refl 114
law 2654
subst 2653 114 20 323 2655
subst 2160 20 114 2656 2166
= 2650 0
+ 2629 1553
+ 1575 2659
+ 70 2660
* 2638 114
* 2640 2182
= 0 2663
= 2663 0
+ 8 237
* 2666 2046
+ 20 236
+ 8 128
* 2668 2669
= 2670 0
+ 70 2629
+ 1575 1553
+ 2672 2673
+ 1721 2634
* 128 236
+ 1577 2676
+ 2675 2677
= 2678 0
+ 2629 2673
+ 70 2680
+ 2634 2677
+ 1721 2682
+ 1721 0
= 2683 2684
+ 2634 1868
+ 2634 0
+ 1577 2687
= 2686 2688
+ 1553 11
+ 1553 0
+ 8 2691
= 2690 2692
all 2693
spec 37 2629 323
spec 2694 1575 2695
spec 2689 1553 2696
refl 2681
law 2698
subst 2685 2680 2660 2697 2699
+ 2675 0
+ 1721 2687
= 2701 2702
+ 1722 8
+ 2704 0
+ 1722 11
= 2705 2706
all 2707
spec 26 70 323
spec 2708 2629 2709
spec 2703 2673 2710
subst 2679 2681 2661 2700 2711
* 8 2046
* 237 2046
+ 2713 2714
* 20 2669
* 236 2669
+ 2716 2717
= 2718 0
+ 2672 2714
+ 2675 2717
= 2721 2701
= 2717 0
+ 244 284
+ 1602 1535
= 2725 0
+ 1575 284
+ 1577 1535
= 2728 1868
refl 2727
law 2730
subst 2729 284 1553 1565 2731
= 2725 1569
refl 2724
law 2734
subst 2733 244 1575 1616 2735
subst 2726 2727 2673 2732 2736
* 236 11
+ 1602 242
= 2738 2739
spec 1692 0 1693
spec 2740 113 2741
subst 2723 2724 2673 2737 2742
refl 2720
law 2744
subst 2722 2714 2673 2743 2745
+ 0 2717
= 2718 2747
= 2716 0
+ 65 2629
+ 75 2634
+ 0 2634
= 2751 2752
* 0 20
= 76 2754
spec 72 8 323
spec 2755 0 2756
refl 2750
law 2758
subst 2753 65 70 2757 2759
* 113 11
* 113 0
+ 149 2762
= 2761 2763
all 2764
spec 80 8 323
spec 2765 0 2766
spec 78 113 2767
subst 2749 2750 2672 2760 2768
refl 2715
law 2770
subst 2748 2713 2672 2769 2771
subst 2719 2720 2674 2746 2772
* 2668 0
+ 76 242
= 2774 2775
* 136 0
+ 2762 65
= 2777 2778
all 2779
spec 86 8 323
spec 2780 237 2781
spec 2776 2046 2782
subst 2671 2715 2674 2773 2783
subst 2671 2674 2661 2712 2784
* 2666 114
* 2668 2182
= 2787 2774
refl 2786
law 2789
subst 2788 114 2046 2187 2790
* 0 2182
= 2663 2792
+ 0 236
= 1946 2794
spec 18 237 323
spec 2795 8 2796
refl 2662
law 2798
subst 2793 2638 2666 2797 2799
subst 2665 2786 2667 2791 2800
subst 2665 2667 2661 2785 2801
subst 2664 2662 2661 2802 2799
+ 1575 2629
+ 70 2804
+ 1553 2805
+ 1577 2634
+ 1721 2807
+ 2676 2808
= 2809 0
+ 1553 2804
+ 70 2811
+ 2676 2807
+ 1721 2813
= 2814 2684
= 2813 0
+ 1553 2629
+ 1575 2817
+ 2676 2634
+ 1577 2819
= 2820 1868
+ 2676 0
+ 0 2676
= 2822 2823
spec 18 1553 323
spec 2824 2629 2825
refl 2818
law 2827
subst 2821 2817 2659 2826 2828
+ 2676 1868
+ 1577 2822
= 2830 2831
* 237 1667
+ 2833 11
+ 2833 0
+ 8 2835
= 2834 2836
all 2837
spec 37 1553 323
spec 2838 1575 2839
spec 2832 2629 2840
subst 2816 2818 2660 2829 2841
refl 2812
law 2843
subst 2815 2811 2660 2842 2844
+ 2676 2684
+ 1721 2822
= 2846 2847
spec 2838 70 2839
spec 2848 2804 2849
subst 2810 2812 2661 2845 2850
* 2638 0
+ 2629 2852
+ 1553 2853
+ 2676 2649
= 2855 2822
= 2649 0
+ 70 1575
+ 2629 2858
+ 1721 1577
+ 2634 2860
= 2861 0
+ 2629 1575
+ 70 2863
+ 2634 1577
+ 1721 2865
= 2866 2684
= 2687 2752
spec 18 2629 323
spec 2868 1575 2869
refl 2864
law 2871
subst 2867 2863 2804 2870 2872
+ 2634 2684
= 2874 2702
spec 2694 70 2695
spec 2875 1575 2876
subst 2862 2864 2805 2873 2877
= 2649 2687
= 2648 0
* 2666 0
* 2668 8
= 2882 0
+ 65 244
+ 75 1602
= 2885 0
+ 70 244
+ 1721 1602
= 2888 2684
refl 2887
law 2890
subst 2889 244 1575 1616 2891
+ 0 1602
= 2885 2893
refl 2884
law 2895
subst 2894 65 70 2757 2896
subst 2886 2887 2858 2892 2897
spec 2776 0 2782
subst 2883 2884 2858 2898 2899
= 2648 70
refl 2852
law 2902
subst 2901 2638 2666 2797 2903
subst 2880 2881 2858 2900 2904
refl 2853
law 2906
subst 2879 2852 2858 2905 2907
subst 2857 2859 2805 2878 2908
refl 2854
law 2910
subst 2856 2853 2805 2909 2911
+ 0 2649
= 2650 2913
+ 284 2853
refl 2915
law 2916
subst 2914 284 1553 1565 2917
subst 2658 2854 2806 2912 2918
subst 2658 2806 2661 2851 2919
subst 2658 2661 2662 2803 2920
subst 2652 114 20 2657 2921
subst 2637 2638 128 2647 2922
mp 2632 2633 2923
intro 2924
mp 2628 323 2925
intro 2926
gen 2927
mp 117 323 2928
intro 2929
dne 2930
mp 2623 323 2931
intro 2932
gen 2933
mp 132 323 2934
intro 2935
dne 2936
intro 2937
intro 2938
gen 2939
gen 2940
gen 2941
gen 2942
mp 159 2618 2943
intro 2944
+ 237 113
+ 2946 0
= 2947 134
imp 2948 95
all 2949
imp 2950 95
+ 236 128
+ 2952 0
= 2953 2946
imp 2954 95
all 2955
imp 2956 95
+ 2946 11
= 2958 134
spec 2955 11 323
+ 2952 21
= 2961 2046
+ 2640 0
= 2961 2963
= 2961 0
+ 113 237
+ 8 2966
+ 0 2967
+ 2638 114
+ 2640 2182
= 0 2970
= 2970 0
+ 2666 2046
+ 2668 2669
= 2974 0
+ 0 2966
+ 8 2976
spec 2481 0 2482
spec 35 2966 2978
+ 237 2046
+ 8 2980
+ 236 2669
+ 20 2982
= 2983 28
= 2982 0
+ 0 2946
+ 8 2952
= 2987 11
spec 2795 113 2796
refl 2986
law 2990
subst 2988 2946 2966 2989 2991
+ 1667 11
+ 8 1896
= 2993 2994
all 2995
spec 37 237 323
spec 2996 0 2997
spec 1948 113 2998
subst 2985 2986 2976 2992 2999
refl 2981
law 3001
subst 2984 2980 2976 3000 3002
+ 2668 0
+ 20 1946
= 3004 3005
+ 136 0
= 3007 2478
all 3008
spec 26 8 323
spec 3009 237 3010
spec 3006 2046 3011
subst 2975 2981 2977 3003 3012
subst 2975 2977 2968 2979 3013
+ 2666 114
+ 2668 2182
= 3016 3004
refl 3015
law 3018
subst 3017 114 2046 2187 3019
+ 0 2182
= 2970 3021
refl 2969
law 3023
subst 3022 2638 2666 2797 3024
subst 2972 3015 2973 3020 3025
subst 2972 2973 2968 3014 3026
subst 2971 2969 2968 3027 3024
+ 2966 16
+ 128 236
+ 3030 2040
= 3031 0
+ 0 2666
+ 113 3033
+ 8 2668
+ 128 3035
= 3036 0
+ 113 2666
+ 0 3038
+ 128 2668
+ 8 3040
= 3041 11
+ 128 28
+ 20 129
= 3043 3044
spec 2197 8 2198
spec 3045 237 3046
refl 3039
law 3048
subst 3042 3038 2967 3047 3049
+ 128 11
+ 8 129
= 3051 3052
spec 2197 0 2198
spec 3053 2666 3054
subst 3037 3039 2968 3050 3055
+ 237 16
+ 113 3057
+ 236 2040
+ 128 3059
= 3060 129
= 3059 0
+ 0 2638
+ 8 2640
= 3064 11
refl 3063
law 3066
subst 3065 2638 2666 2797 3067
spec 1948 8 2998
subst 3062 3063 3033 3068 3069
refl 3058
law 3071
subst 3061 3057 3033 3070 3072
+ 3030 0
+ 128 1946
= 3074 3075
+ 2638 0
= 3077 2194
all 3078
spec 26 113 323
spec 3079 237 3080
spec 3076 16 3081
subst 3032 3058 3034 3073 3082
subst 3032 3034 2968 3056 3083
+ 2966 11
+ 3030 21
= 3086 3074
refl 3085
law 3088
subst 3087 11 16 2441 3089
+ 0 21
= 2961 3091
refl 2958
law 3093
subst 3092 2946 2966 2989 3094
subst 2965 3085 3029 3090 3095
subst 2965 3029 2968 3084 3096
subst 2965 2968 2969 3028 3097
subst 2964 114 20 2657 3098
subst 2962 2638 128 2647 3099
mp 2959 2960 3100
intro 3101
mp 2957 323 3102
intro 3103
gen 3104
mp 117 323 3105
intro 3106
dne 3107
mp 2951 323 3108
intro 3109
gen 3110
mp 132 323 3111
intro 3112
dne 3113
intro 3114
intro 3115
gen 3116
gen 3117
gen 3118
gen 3119
mp 146 2945 3120
intro 3121
= 129 20
imp 3123 95
all 3124
imp 3125 95
= 1847 113
imp 3127 95
all 3128
imp 3129 95
= 3051 20
spec 3128 11 323
+ 237 21
= 3133 0
= 3133 16
= 0 128
+ 237 20
= 0 3137
refl 2182
law 3139
subst 3138 2182 113 323 3140
refl 113
law 3142
subst 3136 113 2182 3141 3143
+ 0 2669
+ 2182 0
+ 3137 8
= 0 3147
= 3147 0
+ 2669 0
+ 20 237
+ 3151 8
= 3152 0
+ 8 1698
spec 35 128 2978
+ 20 2638
= 3156 28
spec 1849 0 1850
refl 3052
law 3159
subst 3157 129 1698 3158 3160
+ 3151 0
+ 20 1847
= 3162 3163
spec 3009 128 3010
spec 3164 0 3165
subst 3153 3052 3154 3161 3166
subst 3153 3154 3145 3155 3167
= 3147 16
spec 1849 8 1850
refl 3146
law 3171
subst 3169 2182 2669 3170 3172
subst 3149 3150 3145 3168 3173
subst 3148 3146 3145 3174 3172
+ 128 16
+ 237 2040
= 3177 0
+ 8 3137
= 3179 11
refl 3021
law 3181
subst 3180 2182 2669 3170 3182
spec 1949 0 1950
spec 2196 8 3184
subst 3178 3021 3145 3183 3185
= 3133 1847
refl 3051
law 3188
subst 3187 11 16 2441 3189
subst 3134 3176 3145 3186 3190
subst 3134 3145 3146 3175 3191
subst 3135 2182 113 3144 3192
subst 3134 114 20 2657 3193
mp 3131 3132 3194
intro 3195
mp 3130 323 3196
intro 3197
gen 3198
mp 117 323 3199
intro 3200
dne 3201
mp 3126 323 3202
intro 3203
gen 3204
mp 117 323 3205
intro 3206
dne 3207
intro 3208
intro 3209
gen 3210
gen 3211
gen 3212
mp 127 3122 3213
intro 3214
= 2025 0
spec 107 1 323
= 2267 0
subst 3218 8 0 323 2428
mp 3216 3217 3219
intro 3220
intro 3221
gen 3222
gen 3223
mp 112 3215 3224
intro 3225
spec 101 0 323
mp 6 3227 2007
intro 3228
gen 3229
mp 104 3226 3230
intro 3231
spec 96 1 323
mp 3 3233 566
intro 3234
gen 3235
mp 99 3232 3236
intro 3237
* 75 177
* 8 177
* 20 3240
= 3239 3241
imp 90 3242
all 3243
* 65 1
* 8 51
= 3245 3246
ind 90
* 75 1
= 3249 0
* 8 1
* 20 1
= 3252 76
= 0 3251
mul0 0
law 3255
refl 51
law 3257
subst 3254 51 1 3256 3258
refl 3251
law 3260
subst 3253 1 51 3259 3261
= 0 3252
mul0 8
law 3264
subst 3263 3251 1 3265 3261
subst 721 3251 3246 3262 3266
mul0 65
law 3268
subst 3250 1 3246 3267 3269
mp 3247 3248 3270
* 274 9
= 3272 0
+ 88 75
* 274 8
+ 3275 274
= 3276 0
+ 89 75
* 113 75
+ 3279 274
= 3280 0
+ 65 8
* 20 3282
+ 75 20
* 113 3284
= 3285 2762
* 20 9
= 0 3287
mulS 8 0
law 3289
refl 3240
law 3291
subst 3288 3240 3282 3290 3292
refl 3283
law 3294
subst 3286 3282 3240 3293 3295
= 0 3285
+ 75 0
* 113 3298
+ 3279 2762
= 3299 3300
* 128 11
+ 1780 286
= 3302 3303
all 3304
spec 80 20 323
spec 3305 65 3306
spec 3301 8 3307
subst 3297 3283 3278 3308 3295
subst 3281 3283 3241 3296 3309
+ 0 274
= 3276 3311
refl 3274
law 3313
subst 3312 88 89 323 3314
subst 3277 3278 3241 3310 3315
mulS 75 0
law 3317
subst 3273 3274 3241 3316 3318
intro 3319
gen 3320
mp 3244 3271 3321
gen 3322
gen 3323
mp 93 3238 3324
intro 3325
* 218 8
= 3327 0
* 0 21
* 8 218
= 3330 0
+ 2754 70
+ 2629 1721
= 3333 0
+ 76 70
+ 149 1721
= 3336 1540
spec 71 8 998
refl 3335
law 3339
subst 3337 70 65 3338 3340
+ 0 1721
= 3333 3342
spec 71 20 998
refl 3332
law 3345
subst 3343 2754 76 3344 3346
subst 3334 3335 83 3341 3347
* 8 114
+ 2629 65
= 3349 3350
spec 80 0 323
spec 79 20 3352
spec 3351 8 3353
subst 3331 3332 83 3348 3354
* 218 0
* 0 218
= 3356 3357
spec 72 21 323
spec 3358 0 3359
subst 3328 3329 83 3355 3360
gen 3361
gen 3362
gen 3363
mp 87 3326 3364
intro 3365
* 20 2408
* 20 177
+ 75 3368
= 3367 3369
imp 78 3370
all 3371
* 8 2
+ 65 3251
= 3373 3374
ind 78
* 20 2025
= 3377 0
= 75 0
+ 65 1
+ 75 1
= 3381 3298
refl 3380
law 3383
subst 3382 1 3251 3266 3384
= 0 3381
add0 65
law 3387
subst 3386 3380 65 3388 3384
subst 3379 3380 3374 3385 3389
= 3377 76
refl 3373
law 3392
subst 3391 2 0 566 3393
subst 3378 65 3374 3390 3394
mp 3375 3376 3395
* 113 2422
= 3397 0
* 20 12
s 21
* 113 3400
= 3401 0
+ 74 20
* 113 21
+ 3404 113
= 3405 0
+ 77 20
+ 274 149
+ 3408 113
= 3409 0
+ 76 20
+ 75 3411
+ 149 113
+ 274 3413
+ 274 0
= 3414 3415
* 113 9
= 0 3417
mulS 20 0
law 3419
refl 3368
law 3421
subst 3418 3368 3411 3420 3422
refl 3412
law 3424
subst 3416 3411 3368 3423 3425
+ 3408 0
+ 274 1540
= 3427 3428
+ 1719 8
+ 3430 0
+ 1719 11
= 3431 3432
all 3433
spec 26 75 323
spec 3434 76 3435
spec 3429 20 3436
subst 3410 3412 3369 3426 3437
= 3405 2046
refl 3403
law 3440
subst 3439 74 77 323 3441
subst 3406 3407 3369 3438 3442
mulS 20 11
law 3444
subst 3402 3403 3369 3443 3445
= 3397 2762
addS 8 0
law 3448
refl 3367
law 3450
subst 3447 2408 12 3449 3451
subst 3398 3399 3369 3446 3452
intro 3453
gen 3454
mp 3372 3396 3455
gen 3456
gen 3457
mp 81 3366 3458
intro 3459
* 177 8
= 3240 3461
imp 71 3462
all 3463
= 51 54
ind 71
= 3251 0
= 0 650
spec 55 0 323
refl 54
law 3470
subst 3468 54 1 3469 3471
subst 3467 1 54 3472 3256
mp 3465 3466 3473
= 3287 0
= 3284 0
+ 70 8
* 9 20
= 0 3478
spec 68 0 323
spec 67 8 3480
refl 3461
law 3482
subst 3479 3461 3477 3481 3483
= 3284 45
refl 3282
law 3486
subst 3485 65 70 323 3487
subst 3476 3477 3461 3484 3488
subst 3475 3282 3461 3489 3290
intro 3490
gen 3491
mp 3464 3474 3492
gen 3493
mp 73 3460 3494
intro 3495
* 9 177
+ 3240 177
= 3497 3498
imp 67 3499
all 3500
* 177 1
+ 51 1
= 3502 3503
ind 67
* 9 1
= 3506 0
+ 3251 1
= 0 3508
add0 51
law 3510
refl 3503
law 3512
subst 3509 3503 51 3511 3513
subst 721 51 3503 3514 3259
mul0 177
law 3516
subst 3507 1 3503 3515 3517
mp 3504 3505 3518
* 160 9
= 3520 0
+ 64 9
* 160 8
+ 3523 160
= 3524 0
+ 66 9
+ 75 8
+ 3527 160
= 3528 0
+ 66 8
s 3530
+ 3527 20
s 3532
= 3533 0
+ 3282 0
s 3535
+ 3284 8
s 3537
= 3538 0
+ 3282 177
+ 3284 9
= 3541 2410
refl 3540
law 3543
subst 3542 3282 3240 3293 3544
= 0 3541
addS 3282 0
law 3547
subst 3546 3540 3536 3548 3544
subst 3539 3540 3498 3545 3549
= 3533 177
+ 3527 0
+ 3298 8
= 3552 3553
+ 274 8
+ 3555 0
+ 3415 8
= 3556 3557
all 3558
spec 32 65 323
spec 3559 0 3560
spec 3554 8 3561
refl 3531
law 3563
subst 3551 3530 3535 3562 3564
subst 3534 3536 3498 3550 3565
addS 66 8
law 3567
subst 3529 3531 3498 3566 3568
= 3524 2414
refl 3522
law 3571
subst 3570 64 66 323 3572
subst 3525 3526 3498 3569 3573
mulS 9 0
law 3575
subst 3521 3522 3498 3574 3576
intro 3577
gen 3578
mp 3501 3519 3579
gen 3580
mp 69 3496 3581
intro 3582
* 57 177
= 3584 177
imp 62 3585
all 3586
ind 62
mul0 57
law 3589
mp 581 3588 3590
* 57 9
= 3592 0
= 1297 0
s 478
s 549
= 3596 0
s 61
s 548
= 3599 177
refl 3598
law 3601
subst 3600 61 0 323 3602
= 3596 177
add0 61
law 3605
refl 3595
law 3607
subst 3604 478 61 3606 3608
subst 3597 3598 177 3603 3609
addS 61 1
law 3611
subst 3594 3595 177 3610 3612
mulS 57 0
law 3614
subst 3593 1208 177 3613 3615
intro 3616
gen 3617
mp 3587 3591 3618
mp 63 3583 3619
intro 3620
* 8 57
= 3622 0
+ 51 0
+ 3251 8
= 3625 0
= 3625 16
refl 3624
law 3628
subst 3627 51 1 3256 3629
subst 3626 5 0 2007 3630
mulS 0 1
law 3632
subst 3623 3624 0 3631 3633
gen 3634
mp 60 3621 3635
intro 3636
* 1 177
= 3638 1
imp 55 3639
all 3640
* 1 1
= 3642 1
ind 55
mul0 1
law 3645
mp 3643 3644 3646
* 1 9
= 3648 0
= 908 0
add0 54
law 3651
subst 3650 54 1 323 3652
mulS 1 0
law 3654
subst 3649 662 1 3653 3655
intro 3656
gen 3657
mp 3641 3647 3658
mp 56 3637 3659
intro 3660
gen 3256
mp 53 3661 3662
intro 3663
= 114 28
= 113 20
imp 3665 3666
= 129 11
= 128 8
imp 3668 3669
all 3670
spec 43 20 323
spec 3671 8 3672
spec 3667 0 3673
= 136 0
= 2524 0
spec 17 8 2022
subst 3676 16 11 3677 323
subst 3675 45 11 3678 2567
mp 39 3674 3679
intro 3680
gen 3681
gen 3682
gen 3683
mp 50 3664 3684
intro 3685
+ 20 177
= 3687 2408
imp 3688 40
imp 41 3689
all 3690
= 2025 2
imp 3692 105
ind 41
subst 3218 2 0 566 323
subst 217 2025 0 3695 2431
intro 3696
mp 3693 3694 3697
= 2519 12
inj 28 11
law 3700
+ 113 9
= 3702 0
subst 3703 2408 12 3449 323
= 0 3702
addS 20 0
law 3706
refl 3687
law 3708
subst 3705 3687 2519 3707 3709
subst 2522 3687 12 3704 3710
mp 3699 3701 3711
mp 39 323 3712
intro 3713
intro 3714
gen 3715
mp 3691 3698 3716
gen 3717
gen 3718
mp 44 3686 3719
intro 3720
+ 113 21
= 3722 0
+ 218 8
= 3724 0
+ 2040 0
+ 2041 0
+ 20 114
= 3727 3728
spec 3009 20 3010
spec 3729 0 3730
= 3724 16
spec 2535 8 2536
refl 22
law 3734
subst 3732 21 2040 3733 3735
subst 3725 3726 34 3731 3736
= 0 3724
+ 113 28
= 1433 3739
= 3146 3051
all 3741
spec 26 20 323
spec 3742 8 3743
spec 3740 0 3744
subst 3738 22 23 3745 3735
subst 3723 22 34 3737 3746
gen 3747
gen 3748
gen 3749
mp 38 3721 3750
intro 3751
+ 20 16
+ 136 20
= 0 3754
spec 3742 0 3743
spec 3008 8 3756
refl 29
law 3758
subst 3755 29 3753 3757 3759
= 3722 114
refl 23
law 3762
subst 3761 11 16 2441 3763
subst 3723 3753 29 3760 3764
subst 3725 23 29 3765 3745
gen 3766
gen 3767
gen 3768
mp 33 3752 3769
intro 3770
+ 21 177
+ 20 2408
= 3772 3773
imp 24 3774
all 3775
+ 11 1
+ 8 2
= 3777 3778
ind 24
+ 21 1
= 3781 0
= 21 28
= 0 2025
refl 2
law 3785
subst 3784 2 0 566 3786
refl 11
law 3788
subst 3783 0 2 3787 3789
add0 11
law 3791
subst 3782 11 3778 3790 3792
mp 3779 3780 3793
+ 218 9
= 3795 0
s 22
s 3724
= 3798 0
s 23
s 3722
= 3801 0
+ 20 12
+ 113 3400
= 3804 114
= 0 2422
subst 3806 2408 12 3449 2488
refl 3803
law 3808
subst 3805 12 2408 3807 3809
= 0 3804
addS 20 11
law 3812
subst 3811 3803 3800 3813 3809
subst 3802 3803 3773 3810 3814
= 3798 177
refl 3797
law 3817
subst 3816 22 23 323 3818
subst 3799 3800 3773 3815 3819
addS 21 0
law 3821
subst 3796 3797 3773 3820 3822
intro 3823
gen 3824
mp 3776 3794 3825
gen 3826
gen 3827
mp 27 3771 3828
intro 3829
+ 177 8
= 2408 3831
imp 17 3832
all 3833
= 2 5
ind 17
= 0 1028
refl 5
law 3838
subst 3837 5 0 2007 3839
subst 3216 0 5 3840 566
mp 3835 3836 3841
= 3400 0
s 16
+ 9 20
= 0 3845
spec 14 0 323
spec 13 8 3847
refl 3831
law 3849
subst 3846 3831 3844 3848 3850
= 3400 177
refl 12
law 3853
subst 3852 11 16 323 3854
subst 3843 3844 3831 3851 3855
subst 2423 12 3831 3856 3449
intro 3857
gen 3858
mp 3834 3842 3859
gen 3860
mp 19 3830 3861
intro 3862
+ 9 177
s 2408
= 3864 3865
imp 13 3866
all 3867
+ 177 1
= 3869 2024
ind 13
+ 9 1
= 3872 0
subst 2377 0 2 3787 1498
add0 177
law 3875
subst 3873 177 2024 3874 3876
mp 3870 3871 3877
+ 160 9
= 3879 0
s 10
s 2424
= 3882 0
s 12
s 3400
= 3885 177
refl 3884
law 3887
subst 3886 12 2408 3807 3888
= 3882 177
refl 3881
law 3891
subst 3890 10 12 323 3892
subst 3883 3884 3865 3889 3893
addS 9 0
law 3895
subst 3880 3881 3865 3894 3896
intro 3897
gen 3898
mp 3868 3878 3899
gen 3900
mp 15 3863 3901
intro 3902
+ 1 177
= 3904 177
imp 6 3905
all 3906
ind 6
add0 1
law 3909
mp 481 3908 3910
+ 1 9
= 3912 0
= 1150 177
refl 1199
law 3915
subst 3914 5 0 323 3916
addS 1 0
law 3918
subst 3913 1199 177 3917 3919
intro 3920
gen 3921
mp 3907 3911 3922
mp 7 3903 3923
intro 3924
gen 566
mp 4 3925 3926"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((n0 * n1) + (n0 * n1)) + n2) = 0) → False)) → False) → (n0 = 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((((n0 * n1) + (n0 * n1)) + n2) = 0)) → (n0 = 0))))) :=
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
