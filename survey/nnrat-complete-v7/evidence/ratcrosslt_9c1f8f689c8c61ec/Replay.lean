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
= 80 0
imp 171 5
all 172
imp 173 5
* 92 1
= 175 93
* 89 1
= 177 0
+ 57 1
= 179 92
imp 180 5
all 181
imp 182 5
+ 89 1
= 184 93
imp 185 5
all 186
imp 187 5
imp 183 188
imp 188 183
imp 190 5
imp 189 191
imp 192 5
imp 178 193
imp 176 194
imp 174 195
all 196
all 197
all 198
all 199
all 200
imp 201 5
imp 170 202
imp 203 5"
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
imp 199 92
imp 911 217
all 912
all 913
+ 125 20
= 915 11
imp 613 916
imp 612 917
all 918
all 919
all 920
all 921
= 206 263
all 923
* 1 20
+ 925 0
= 8 926
imp 117 927
all 928
all 929
all 930
+ 728 436
= 932 20
+ 140 125
= 934 8
* 728 0
+ 936 140
+ 439 125
+ 937 938
= 939 348
imp 935 940
imp 933 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
s 161
+ 950 0
= 951 72
imp 952 92
all 953
imp 954 92
= 592 20
imp 956 92
all 957
imp 958 92
imp 955 959
all 960
all 961
all 962
= 571 125
imp 964 92
all 965
imp 966 92
s 159
+ 968 0
= 969 161
imp 970 92
all 971
imp 972 92
imp 121 973
imp 343 974
imp 967 975
all 976
all 977
all 978
all 979
= 62 597
imp 981 92
all 982
imp 983 92
imp 984 769
all 985
imp 771 986
imp 829 987
all 988
all 989
all 990
imp 375 800
all 992
imp 510 769
all 994
* 436 140
= 62 996
imp 997 92
all 998
imp 999 92
imp 806 768
imp 1000 1001
all 1002
imp 829 1003
imp 995 1004
imp 993 1005
imp 862 1006
all 1007
all 1008
all 1009
all 1010
= 72 140
imp 874 771
imp 1012 1013
imp 318 1014
imp 741 1015
all 1016
all 1017
all 1018
all 1019
all 1020
= 472 20
+ 436 0
= 1023 140
imp 1024 92
all 1025
imp 1026 92
imp 1027 130
imp 130 1027
imp 1029 92
imp 1028 1030
imp 1031 92
imp 406 1032
imp 1022 1033
imp 267 1034
all 1035
all 1036
all 1037
all 1038
all 1039
v n11
= 62 1041
imp 1042 92
all 1043
imp 1044 92
v n9
= 62 1046
imp 1047 92
all 1048
imp 1049 92
imp 1050 768
imp 1045 1051
all 1052
v n10
= 62 1054
imp 1055 92
all 1056
imp 1057 92
v n8
= 62 1059
imp 1060 92
all 1061
imp 1062 92
imp 1063 768
imp 1058 1064
all 1065
= 936 1054
imp 1067 92
all 1068
imp 1069 92
v n7
= 936 1071
imp 1072 92
all 1073
imp 1074 92
= 62 1071
imp 1076 92
all 1077
imp 1078 92
imp 1063 1079
imp 1045 1080
all 1081
imp 1082 92
imp 1075 1083
imp 1084 92
imp 1085 92
imp 1070 1086
imp 1087 92
= 439 1046
imp 1089 92
all 1090
imp 1091 92
= 439 1059
imp 1093 92
all 1094
imp 1095 92
imp 1050 732
imp 1058 1097
all 1098
imp 1099 92
imp 1096 1100
imp 1101 92
imp 1102 92
imp 1092 1103
imp 1104 92
= 263 728
imp 1106 92
all 1107
imp 1108 92
= 263 436
imp 1110 92
all 1111
imp 1112 92
* 436 125
= 1114 1046
= 159 1059
= 470 1071
= 439 728
* 728 436
* 1119 0
* 1054 1046
= 1120 1121
imp 1122 92
all 1123
imp 1124 92
* 1059 1071
= 1120 1126
imp 1127 92
all 1128
imp 1129 92
* 1041 1054
= 62 1131
imp 1132 92
all 1133
imp 1134 92
* 1046 1059
= 62 1136
imp 1137 92
all 1138
imp 1139 92
* 1071 728
= 62 1141
imp 1142 92
all 1143
imp 1144 92
imp 1140 1145
imp 1135 1146
all 1147
imp 1148 92
imp 1130 1149
imp 1150 92
imp 1151 92
imp 1125 1152
imp 1153 92
imp 1154 92
imp 1003 1155
imp 1156 92
imp 1118 1157
imp 1117 1158
imp 1116 1159
imp 1115 1160
imp 1113 1161
imp 1109 1162
imp 1105 1163
imp 1088 1164
imp 1066 1165
imp 1053 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
hyp
imp 732 816
all 1179
imp 510 816
all 1181
imp 732 769
all 1183
= 62 1119
imp 1185 92
all 1186
imp 1187 92
= 62 159
imp 1189 92
all 1190
imp 1191 92
imp 1192 768
imp 1188 1193
all 1194
imp 995 1195
imp 1184 1196
imp 1182 1197
imp 1180 1198
imp 1079 800
all 1200
imp 732 800
all 1202
imp 1079 769
all 1204
imp 1145 1001
all 1206
imp 1184 1207
imp 1205 1208
imp 1203 1209
imp 1201 1210
all 1211
imp 1063 800
all 1213
imp 1063 769
all 1215
* 1059 140
= 62 1217
imp 1218 92
all 1219
imp 1220 92
imp 1221 1001
all 1222
imp 829 1223
imp 1216 1224
imp 993 1225
imp 1214 1226
all 1227
all 1228
spec 1010 125 1178
spec 1229 20 1230
spec 1212 8 1231
spec 1199 0 1232
= 73 1059
imp 1234 92
all 1235
imp 1236 92
= 472 1054
imp 1238 92
all 1239
imp 1240 92
= 439 1041
imp 1242 92
all 1243
imp 1244 92
v n12
= 62 1246
imp 1247 92
all 1248
imp 1249 92
imp 1250 769
all 1251
imp 1252 1180
imp 409 1253
imp 1245 1254
= 936 1246
imp 1256 92
all 1257
imp 1258 92
v n13
= 62 1260
imp 1261 92
all 1262
imp 1263 92
imp 1264 769
all 1265
imp 1266 1201
imp 432 1267
imp 1259 1268
all 1269
* 1071 0
= 1271 125
imp 1272 92
all 1273
imp 1274 92
imp 829 1214
imp 432 1276
imp 1275 1277
all 1278
all 1279
spec 868 125 1178
spec 1280 1046 1281
spec 1270 8 1282
spec 1255 1071 1283
* 125 436
= 1285 1046
spec 1239 436 1178
* 140 728
= 1288 0
* 728 140
= 0 1290
* 0 728
= 936 1292
spec 69 436 1178
spec 1293 125 1294
refl 1114
law 1296
subst 1291 1114 1285 1295 1297
subst 1289 1114 1046 1178 1298
mp 1286 1287 1299
intro 1300
mp 1241 1284 1301
= 889 1071
spec 1235 140 1178
= 742 0
* 436 20
= 0 1306
* 0 436
= 439 1308
spec 69 140 1178
spec 1309 8 1310
refl 470
law 1312
subst 1307 470 889 1311 1313
subst 1305 470 1071 1178 1314
mp 1303 1304 1315
intro 1316
mp 1237 1302 1317
mp 1053 1318 1178
mp 862 1233 1319
= 936 1046
imp 1321 92
all 1322
imp 1323 92
imp 1058 1079
imp 1045 1325
all 1326
imp 1327 92
imp 1324 1328
imp 1329 92
imp 1330 92
imp 1070 1331
imp 1332 92
imp 1093 995
imp 1115 1334
imp 1109 1335
imp 1333 1336
= 1271 1041
imp 1338 92
all 1339
imp 1340 92
= 1271 1054
imp 1342 92
all 1343
imp 1344 92
imp 1045 1063
imp 1250 1346
all 1347
imp 1348 92
imp 1345 1349
imp 1350 92
imp 1351 92
imp 1341 1352
imp 1353 92
= 263 1071
imp 1355 92
all 1356
imp 1357 92
* 728 8
= 1359 1054
imp 1321 771
imp 1360 1361
imp 1358 1362
imp 1354 1363
all 1364
= 319 1246
imp 1366 92
all 1367
imp 1368 92
= 319 1041
imp 1370 92
all 1371
imp 1372 92
imp 1250 375
imp 1264 1374
all 1375
imp 1376 92
imp 1373 1377
imp 1378 92
imp 1379 92
imp 1369 1380
imp 1381 92
= 72 1041
= 73 1054
imp 1384 771
imp 1383 1385
imp 318 1386
imp 1382 1387
all 1388
all 1389
= 319 1260
imp 1391 92
all 1392
imp 1393 92
v n14
= 62 1395
imp 1396 92
all 1397
imp 1398 92
imp 1399 733
all 1400
imp 1401 92
imp 727 1402
imp 1403 92
imp 1404 92
imp 1394 1405
imp 1406 92
= 72 1246
imp 1408 1013
imp 318 1409
imp 1407 1410
all 1411
all 1412
all 1413
spec 1020 1059 1178
spec 1414 1071 1415
spec 1390 140 1416
spec 1365 20 1417
spec 1337 8 1418
mp 1105 1419 1178
mp 1113 1420 1178
mp 1116 1421 1178
mp 1117 1422 1178
mp 993 1320 1423
= 1271 1059
imp 1425 92
all 1426
imp 1427 92
imp 1050 1063
imp 1250 1429
all 1430
imp 1431 92
imp 1428 1432
imp 1433 92
imp 1434 92
imp 1341 1435
imp 1436 92
= 1290 1054
imp 1072 1184
imp 1438 1439
imp 1358 1440
imp 1437 1441
* 1059 0
= 1443 1246
imp 1444 92
all 1445
imp 1446 92
= 1443 1046
imp 1448 92
all 1449
imp 1450 92
imp 1058 1050
imp 1264 1452
all 1453
imp 1454 92
imp 1451 1455
imp 1456 92
imp 1457 92
imp 1447 1458
imp 1459 92
= 263 1059
imp 1461 92
all 1462
imp 1463 92
* 1071 8
= 1465 1041
imp 1425 771
imp 1466 1467
imp 1464 1468
imp 1460 1469
all 1470
= 319 1054
imp 1472 92
all 1473
imp 1474 92
imp 1045 375
imp 1399 1476
all 1477
imp 1478 92
imp 1475 1479
imp 1480 92
imp 1481 92
imp 1394 1482
imp 1483 92
= 73 1046
imp 1485 771
imp 1408 1486
imp 318 1487
imp 1484 1488
all 1489
all 1490
= 319 1395
imp 1492 92
all 1493
imp 1494 92
v n15
= 62 1496
imp 1497 92
all 1498
imp 1499 92
imp 1500 733
all 1501
imp 1502 92
imp 727 1503
imp 1504 92
imp 1505 92
imp 1495 1506
imp 1507 92
= 72 1260
imp 1509 1013
imp 318 1510
imp 1508 1511
all 1512
all 1513
all 1514
spec 1020 1046 1178
spec 1515 728 1516
spec 1491 436 1517
spec 1471 125 1518
spec 1442 0 1519
mp 1088 1520 1178
mp 1109 1521 1178
mp 1115 1522 1178
mp 1118 1523 1178
mp 995 1424 1524
= 319 1046
imp 1526 92
all 1527
imp 1528 92
imp 1045 769
all 1530
imp 1531 862
imp 432 1532
imp 1241 1533
imp 1252 1203
imp 432 1535
imp 1245 1536
all 1537
= 936 125
imp 1539 92
all 1540
imp 1541 92
imp 829 1201
imp 432 1543
imp 1542 1544
all 1545
all 1546
spec 868 20 1178
spec 1547 1059 1548
spec 1538 0 1549
spec 1534 728 1550
= 747 1059
spec 1527 140 1178
= 1285 0
= 0 1114
spec 1309 20 1310
refl 159
law 1557
subst 1555 159 747 1556 1558
subst 1554 159 1059 1178 1559
mp 1552 1553 1560
intro 1561
mp 1529 1551 1562
= 1308 728
spec 1077 436 1178
* 8 728
= 1566 0
= 0 1359
spec 1293 0 1294
refl 439
law 1570
subst 1568 439 1308 1569 1571
subst 1567 439 728 1178 1572
mp 1564 1565 1573
intro 1574
mp 1079 1563 1575
mp 1066 1576 1178
mp 829 1525 1577
mp 1003 1178 1578
* 1246 1041
= 62 1580
imp 1581 92
all 1582
imp 1583 92
= 62 1121
imp 1585 92
all 1586
imp 1587 92
imp 1588 252
imp 1584 1589
all 1590
imp 1591 92
imp 1140 1592
imp 1593 92
imp 1594 92
imp 1135 1595
imp 1596 92
* 996 54
* 1119 54
= 1599 0
* 140 436
= 0 1119
spec 1293 140 1294
refl 996
law 1604
subst 1602 996 1601 1603 1605
* 1601 54
spec 56 1601 1178
= 1599 55
refl 1598
law 1610
subst 1609 996 1601 1603 1611
subst 1600 1607 1601 1608 1612
subst 1600 1601 996 1606 1613
* 1141 54
* 1615 0
= 1616 1131
imp 1617 92
all 1618
imp 1619 92
= 1616 8
imp 1621 92
all 1622
imp 1623 92
* 1126 54
= 62 1625
imp 1626 92
all 1627
imp 1628 92
imp 252 1629
imp 1584 1630
all 1631
imp 1632 92
imp 1624 1633
imp 1634 92
imp 1635 92
imp 1620 1636
imp 1637 92
* 996 62
* 1119 72
= 1640 0
* 470 439
* 1306 1359
= 1643 0
* 1071 439
* 1059 1359
= 1646 1443
refl 1645
law 1648
subst 1647 439 728 1178 1649
* 0 1359
= 1643 1651
refl 1642
law 1653
subst 1652 470 1071 1178 1654
subst 1644 1645 1141 1650 1655
* 8 1601
* 0 1657
= 0 1643
* 889 1308
* 742 1566
= 1661 0
* 0 1601
* 8 1663
* 436 728
* 8 1665
* 20 1666
= 1667 0
* 67 1601
* 8 73
= 888 1670
spec 89 0 1178
spec 88 8 1672
spec 1671 1601 1673
* 62 1601
* 72 1665
* 0 1665
= 1676 1677
* 0 20
= 73 1679
spec 69 8 1178
spec 1680 0 1681
refl 1675
law 1683
subst 1678 62 67 1682 1684
= 0 1676
* 161 0
* 125 62
= 1687 1688
all 1689
spec 89 8 1178
spec 1690 0 1691
spec 87 1601 1692
subst 1686 1675 1664 1693 1684
subst 1668 1675 1669 1685 1694
subst 1668 1669 1658 1674 1695
* 140 1308
* 8 1697
* 436 1566
* 20 1699
= 1700 73
= 1699 0
* 0 140
* 1703 436
* 8 436
* 1705 0
* 8 439
= 1706 1707
spec 88 140 1672
spec 1708 436 1709
* 472 436
* 437 728
= 1712 1292
spec 1309 0 1310
refl 1711
law 1715
subst 1713 472 1703 1714 1716
= 0 1712
* 437 0
* 436 62
= 1719 1720
* 1359 0
* 728 62
= 1722 1723
all 1724
spec 89 140 1178
spec 1725 0 1726
spec 1721 436 1727
subst 1718 1711 1697 1728 1716
subst 1702 1711 1704 1717 1729
subst 1702 1704 1663 1710 1730
refl 1698
law 1732
subst 1701 1697 1663 1731 1733
* 742 0
* 20 439
= 1735 1736
spec 1690 140 1691
spec 1737 1308 1738
subst 1662 1698 1664 1734 1739
subst 1662 1664 1658 1696 1740
* 889 439
* 742 1359
= 1743 1735
refl 1742
law 1745
subst 1744 439 1308 1569 1746
subst 1652 470 889 1311 1654
subst 1644 1742 1660 1747 1748
subst 1644 1660 1658 1741 1749
subst 1659 1642 1658 1750 1654
* 1601 67
* 1665 887
= 1753 0
* 0 1705
* 140 1755
* 20 728
* 8 1757
* 436 1758
= 1759 0
* 140 1705
* 0 1761
* 436 1757
* 8 1763
= 1764 62
= 1763 0
* 889 436
spec 1737 436 1738
* 470 436
* 1306 728
= 1770 1292
refl 1769
law 1772
subst 1771 470 889 1311 1773
= 0 1770
* 1306 0
* 436 73
= 1776 1777
spec 1725 8 1726
spec 1778 436 1779
subst 1775 1769 1761 1780 1773
subst 1766 1769 1767 1774 1781
subst 1766 1767 1657 1768 1782
refl 1762
law 1784
subst 1765 1761 1657 1783 1785
* 1703 1705
spec 1708 1705 1709
* 472 1705
* 437 1757
* 0 1757
= 1790 1791
refl 1789
law 1793
subst 1792 472 1703 1714 1794
= 0 1790
spec 1721 1705 1727
subst 1796 1789 1756 1797 1794
subst 1760 1789 1787 1795 1798
subst 1760 1787 1762 1788 1799
subst 1760 1762 1658 1786 1800
* 436 67
* 140 1802
* 728 887
* 436 1804
= 1805 439
= 1804 0
* 0 437
* 728 20
* 8 1809
= 1810 62
spec 1293 8 1294
refl 1808
law 1813
subst 1811 437 1705 1812 1814
* 1308 8
* 1566 0
* 8 936
= 1817 1818
spec 88 436 1672
spec 1819 8 1820
* 439 8
* 1359 20
= 1823 1679
refl 1822
law 1825
subst 1824 439 1308 1569 1826
= 0 1823
* 1465 0
* 1071 62
= 1829 1830
all 1831
spec 89 436 1178
spec 1832 0 1833
spec 1724 8 1834
subst 1828 1822 1802 1835 1826
subst 1807 1822 1816 1827 1836
subst 1807 1816 1808 1821 1837
subst 1807 1808 1755 1815 1838
refl 1803
law 1840
subst 1806 1802 1755 1839 1841
* 1665 0
* 436 936
= 1843 1844
spec 1725 436 1726
spec 1845 67 1846
subst 1754 1803 1756 1842 1847
subst 1754 1756 1658 1801 1848
* 1601 62
* 1665 72
= 1851 1843
refl 1850
law 1853
subst 1852 62 67 1682 1854
* 0 72
= 1640 1856
refl 1639
law 1858
subst 1857 996 1601 1603 1859
subst 1641 1850 1752 1855 1860
subst 1641 1752 1658 1849 1861
subst 1641 1658 1642 1751 1862
subst 1641 1642 1141 1656 1863
* 1141 539
= 1616 1865
imp 1866 92
all 1867
imp 1868 92
* 1126 597
= 62 1870
imp 1871 92
all 1872
imp 1873 92
imp 1874 1629
imp 252 1875
all 1876
imp 1877 92
imp 1869 1878
imp 1879 92
imp 1880 92
imp 1624 1881
imp 1882 92
* 996 539
* 1119 597
= 1885 0
* 1114 159
* 1290 1114
= 1888 0
* 1046 159
* 1054 1114
* 1054 0
= 1891 1892
refl 1890
law 1894
subst 1893 159 1059 1178 1895
* 0 1114
= 1888 1897
refl 1887
law 1899
subst 1898 1114 1046 1178 1900
subst 1889 1890 1136 1896 1901
* 125 1601
* 20 1903
= 0 1888
* 1285 747
* 1288 1285
= 1907 0
* 20 1601
* 125 1909
* 125 1665
* 140 1911
= 1912 0
* 752 1601
* 125 140
* 1915 0
* 125 472
= 1916 1917
* 470 0
* 140 62
= 1919 1920
all 1921
spec 89 20 1178
spec 1922 125 1923
spec 1918 1601 1924
* 539 1601
* 597 1665
= 1927 1677
= 472 1703
spec 69 125 1178
spec 1929 20 1930
refl 1926
law 1932
subst 1928 539 752 1931 1933
= 0 1927
* 597 0
* 140 319
= 1936 1937
all 1721
spec 89 125 1178
spec 1939 20 1940
spec 1938 1601 1941
subst 1935 1926 1910 1942 1933
subst 1913 1926 1914 1934 1943
subst 1913 1914 1904 1925 1944
* 436 747
* 125 1946
* 728 1285
* 140 1948
= 1949 472
= 1948 0
* 20 996
* 125 1119
= 1953 319
refl 1952
law 1955
subst 1954 996 1601 1603 1956
* 742 140
* 125 728
* 1959 0
* 125 936
= 1960 1961
spec 1922 436 1923
spec 1962 140 1963
* 1306 140
* 728 125
* 1966 436
= 1967 1308
spec 1293 20 1294
refl 1965
law 1970
subst 1968 1306 742 1969 1971
= 0 1967
* 1966 0
* 728 319
= 1974 1975
spec 1832 20 1833
spec 1976 140 1977
subst 1973 1965 1946 1978 1971
subst 1951 1965 1958 1972 1979
subst 1951 1958 1952 1964 1980
subst 1951 1952 1909 1957 1981
refl 1947
law 1983
subst 1950 1946 1909 1982 1984
* 1288 0
* 140 936
= 1986 1987
spec 1939 436 1940
spec 1988 747 1989
subst 1908 1947 1910 1985 1990
subst 1908 1910 1904 1945 1991
* 1285 159
* 1288 1114
= 1994 1986
refl 1993
law 1996
subst 1995 159 747 1556 1997
subst 1898 1114 1285 1295 1900
subst 1889 1993 1906 1998 1999
subst 1889 1906 1904 1992 2000
subst 1905 1887 1904 2001 1900
* 1601 752
* 1665 1915
= 2004 0
* 20 1285
* 140 2006
* 125 1288
* 436 2008
= 2009 0
* 140 1285
* 20 2011
* 436 1288
* 125 2013
= 2014 319
= 2013 0
* 1915 436
* 1601 0
* 140 439
= 2018 2019
spec 1939 140 1940
spec 2020 436 2021
* 597 436
* 996 728
= 2024 1292
spec 1309 125 1310
refl 2023
law 2027
subst 2025 597 1915 2026 2028
= 0 2024
* 996 0
* 436 472
= 2031 2032
spec 1725 125 1726
spec 2033 436 2034
subst 2030 2023 2011 2035 2028
subst 2016 2023 2017 2029 2036
subst 2016 2017 1903 2022 2037
refl 2012
law 2039
subst 2015 2011 1903 2038 2040
* 747 1285
* 1285 0
* 125 439
= 2043 2044
spec 1922 140 1923
spec 2045 1285 2046
* 159 1285
* 1114 1288
* 0 1288
= 2049 2050
refl 2048
law 2052
subst 2051 159 747 1556 2053
= 0 2049
* 1114 0
* 436 319
= 2056 2057
spec 1725 20 1726
spec 2058 1285 2059
subst 2055 2048 2007 2060 2053
subst 2010 2048 2042 2054 2061
subst 2010 2042 2012 2047 2062
subst 2010 2012 1904 2041 2063
* 436 752
* 140 2065
* 728 1915
* 436 2067
= 2068 439
= 2067 0
* 20 1114
* 125 1290
= 2072 319
refl 2071
law 2074
subst 2073 1114 1285 1295 2075
* 742 125
spec 1962 125 1963
* 1306 125
* 1966 140
= 2080 1703
refl 2079
law 2082
subst 2081 1306 742 1969 2083
= 0 2080
spec 1976 125 1977
subst 2085 2079 2065 2086 2083
subst 2070 2079 2077 2084 2087
subst 2070 2077 2071 2078 2088
subst 2070 2071 2006 2076 2089
refl 2066
law 2091
subst 2069 2065 2006 2090 2092
spec 1845 752 1846
subst 2005 2066 2007 2093 2094
subst 2005 2007 1904 2064 2095
* 1601 539
* 1665 597
= 2098 1843
refl 2097
law 2100
subst 2099 539 752 1931 2101
* 0 597
= 1885 2103
refl 1884
law 2105
subst 2104 996 1601 1603 2106
subst 1886 2097 2003 2102 2107
subst 1886 2003 1904 2096 2108
subst 1886 1904 1887 2002 2109
subst 1886 1887 1136 1902 2110
= 58 597
imp 2112 92
all 2113
imp 2114 92
= 58 72
imp 2116 92
all 2117
imp 2118 92
imp 806 779
imp 1000 2120
all 2121
imp 2122 92
imp 2119 2123
imp 2124 92
imp 2125 92
imp 2115 2126
imp 2127 92
= 58 996
imp 2129 92
all 2130
imp 2131 92
= 58 539
imp 2133 92
all 2134
imp 2135 92
imp 984 779
imp 1188 2137
all 2138
imp 2139 92
imp 2136 2140
imp 2141 92
imp 2142 92
imp 2132 2143
imp 2144 92
* 8 54
* 2146 0
* 8 996
= 2147 2148
imp 2149 92
all 2150
imp 2151 92
* 8 539
= 2147 2153
imp 2154 92
all 2155
imp 2156 92
* 20 1119
= 62 2158
imp 2159 92
all 2160
imp 2161 92
* 20 597
= 62 2163
imp 2164 92
all 2165
imp 2166 92
* 20 54
= 62 2168
imp 2169 92
all 2170
imp 2171 92
imp 2167 2172
imp 2162 2173
all 2174
imp 2175 92
imp 2157 2176
imp 2177 92
imp 2178 92
imp 2152 2179
imp 2180 92
imp 2145 2181
= 73 1119
imp 2183 92
all 2184
imp 2185 92
= 73 597
imp 2187 92
all 2188
imp 2189 92
imp 1000 371
imp 1145 2191
all 2192
imp 2193 92
imp 2190 2194
imp 2195 92
imp 2196 92
imp 2186 2197
imp 2198 92
* 8 1119
= 888 2200
imp 2201 92
all 2202
imp 2203 92
* 8 597
= 888 2205
imp 2206 92
all 2207
imp 2208 92
* 20 1141
= 62 2210
imp 2211 92
all 2212
imp 2213 92
= 62 1952
imp 2215 92
all 2216
imp 2217 92
imp 2218 756
imp 2214 2219
all 2220
imp 2221 92
imp 2209 2222
imp 2223 92
imp 2224 92
imp 2204 2225
imp 2226 92
imp 2199 2227
all 2228
= 73 1141
imp 2230 92
all 2231
imp 2232 92
= 62 1126
imp 2234 92
all 2235
imp 2236 92
imp 2237 878
all 2238
imp 2239 92
imp 877 2240
imp 2241 92
imp 2242 92
imp 2233 2243
imp 2244 92
* 8 1141
= 888 2246
imp 2247 92
all 2248
imp 2249 92
* 20 1126
= 62 2251
imp 2252 92
all 2253
imp 2254 92
imp 2255 757
all 2256
imp 2257 92
imp 898 2258
imp 2259 92
imp 2260 92
imp 2250 2261
imp 2262 92
imp 2245 2263
all 2264
all 2265
spec 909 539 1178
spec 2266 62 2267
spec 2229 54 2268
spec 2182 996 2269
imp 1188 769
all 2271
imp 1188 780
all 2273
imp 2274 92
imp 100 2275
imp 2276 92
imp 2277 92
imp 2132 2278
imp 2279 92
imp 2272 2280
spec 790 539 1178
spec 2281 62 2282
mp 1003 2283 1578
mp 2128 2270 2284
subst 1883 1884 1136 2111 2285
subst 1638 1639 1141 1864 2286
subst 1597 1598 996 1614 2287
mp 1154 1579 2288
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
intro 2299
gen 2300
gen 2301
gen 2302
gen 2303
gen 2304
gen 2305
gen 2306
gen 2307
gen 2308
gen 2309
mp 1177 1178 2310
= 182 125
imp 2312 92
all 2313
imp 2314 92
imp 2315 92
= 592 8
imp 2317 92
all 2318
imp 2319 92
imp 2320 92
= 11 125
imp 2322 92
all 2323
imp 2324 92
imp 2321 2325
spec 913 8 1178
spec 2326 20 2327
s 470
+ 2329 0
= 2330 437
imp 2331 92
all 2332
imp 2333 92
= 571 436
imp 2335 92
all 2336
imp 2337 92
= 11 436
imp 2339 92
all 2340
imp 2341 92
+ 572 0
= 2343 8
imp 2344 92
all 2345
imp 2346 92
imp 2347 92
imp 2342 2348
imp 217 911
all 2350
s 21
+ 2352 0
= 2353 21
imp 2354 92
all 2355
imp 2356 92
spec 194 11 1178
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
s 915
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
s 934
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
spec 138 12 1178
spec 2399 2400 2401
spec 2386 11 2402
+ 12 1
= 2404 2400
spec 2366 1 1178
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
+ 925 1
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
imp 935 2479
imp 2449 2480
all 2481
all 2482
all 2483
all 2484
+ 54 436
= 2486 20
+ 2477 938
= 2488 348
imp 935 2489
imp 2487 2490
all 2491
all 2492
all 2493
all 2494
all 2495
spec 948 54 1178
spec 2496 1 2497
spec 2485 2415 2498
spec 2476 2410 2499
spec 2463 54 2500
spec 2448 2410 2501
spec 2434 0 2502
spec 3 54 1178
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
imp 935 2537
imp 2519 2538
all 2539
all 2540
all 2541
all 2542
+ 1 436
= 2544 20
+ 2535 938
= 2546 348
imp 935 2547
imp 2545 2548
all 2549
all 2550
all 2551
all 2552
all 2553
spec 948 1 1178
spec 2554 54 2555
spec 2543 1 2556
spec 2534 54 2557
spec 2524 54 2558
spec 2518 54 2559
spec 2513 8 2560
spec 6 54 1178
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
spec 921 0 1178
spec 920 9 2580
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
spec 52 8 1178
refl 2415
law 2597
subst 2595 2414 1 2596 2598
subst 2591 2592 1 2594 2599
refl 2588
law 2601
subst 2590 2415 1 2600 2602
+ 0 2423
= 2568 2604
spec 59 0 1178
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
+ 925 54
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
imp 935 2672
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
spec 3 1 1178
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
spec 921 54 1178
spec 2738 8 2739
spec 2733 2618 2740
spec 2727 2620 2741
= 54 2617
= 54 0
+ 2414 0
= 54 2745
imp 2744 2746
spec 930 0 1178
spec 929 54 2748
spec 2747 2617 2749
= 54 54
= 54 926
imp 2744 2752
+ 2435 0
= 8 2754
imp 117 2755
all 2756
spec 930 8 1178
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
spec 6 8 1178
+ 1 2619
+ 1 2626
= 2772 5
= 2626 0
+ 8 1
add0 8
law 2776
= 2626 2
spec 59 8 1178
refl 2619
law 2780
subst 2778 2409 8 2779 2781
subst 2774 2775 8 2777 2782
refl 2771
law 2784
subst 2773 2619 8 2783 2785
+ 0 2626
= 2766 2787
spec 52 0 1178
refl 2620
law 2790
subst 2788 51 1 2789 2791
subst 2768 2771 2769 2786 2792
subst 2768 2769 8 2770 2793
subst 2767 2620 8 2794 2791
mp 2720 2765 2795
subst 2616 2621 2417 2719 2796
spec 923 8 1178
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
spec 921 12 1178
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
= 915 0
+ 54 915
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
spec 921 8 1178
spec 3040 0 3041
spec 919 2620 3042
spec 3034 2416 3043
mp 2720 3044 2795
mp 2567 3045 2612
subst 2946 2960 2911 3029 3046
mp 2945 2959 3047
subst 2910 2912 2411 2944 3048
spec 923 11 1178
subst 2907 2908 2411 3049 3050
mp 2882 2906 3051
= 1 2415
= 1 2745
imp 2885 3054
spec 929 1 2748
spec 3055 2415 3056
= 1 1
= 1 926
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
imp 2320 3076
imp 690 3077
= 126 140
imp 3079 92
all 3080
imp 3081 92
+ 915 0
+ 140 8
= 3083 3084
imp 3085 92
all 3086
imp 3087 92
imp 121 3088
imp 3082 3089
all 3090
spec 157 0 1178
spec 156 8 3092
spec 3091 9 3093
spec 3078 0 3094
mp 217 3095 1178
mp 199 3096 1178
mp 2364 3072 3097
mp 2357 2358 3098
intro 3099
intro 3100
gen 3101
gen 3102
spec 2351 125 3103
spec 2349 140 3104
mp 1027 3105 1178
mp 2338 3106 1178
intro 3107
s 437
+ 3109 0
= 3110 1359
imp 3111 92
all 3112
imp 3113 92
= 2343 728
imp 3115 92
all 3116
imp 3117 92
imp 3114 3118
s 1359
+ 3120 0
= 3121 72
imp 3122 92
all 3123
imp 3124 92
s 728
+ 3126 0
= 3127 20
imp 3128 92
all 3129
imp 3130 92
imp 3125 3131
all 3132
spec 962 125 1178
spec 3133 140 3134
spec 3119 0 3135
mp 2334 3136 1178
mp 2338 3108 3137
intro 3138
= 470 20
= 592 140
imp 3141 92
all 3142
imp 3143 92
s 1306
+ 3145 0
= 3146 8
imp 3147 92
all 3148
imp 3149 92
imp 3144 3150
imp 3140 3151
imp 313 3152
= 0 8
= 1306 125
= 571 20
imp 3156 92
all 3157
imp 3158 92
s 1966
+ 3160 0
= 3161 8
imp 3162 92
all 3163
imp 3164 92
imp 3159 3165
imp 3155 3166
imp 3154 3167
all 3168
= 20 140
= 2343 20
imp 3171 92
all 3172
imp 3173 92
imp 3174 2320
imp 3170 3175
imp 3154 3176
all 3177
all 3178
= 20 125
imp 3159 2320
imp 3180 3181
imp 3154 3182
all 3183
all 3184
all 3185
imp 2325 92
spec 568 0 1178
spec 567 20 3188
+ 8 140
+ 3190 20
+ 3191 125
s 3192
+ 3193 0
= 3194 3192
imp 3195 92
all 3196
imp 3197 92
+ 0 125
+ 3199 8
+ 3200 20
spec 194 3201 1178
+ 20 125
+ 3203 570
+ 3204 8
+ 3205 0
= 3206 3192
imp 3207 92
all 3208
imp 3209 92
= 3194 3205
imp 3211 92
all 3212
imp 3213 92
+ 20 436
+ 3215 125
+ 3216 140
s 3217
+ 3218 0
+ 125 140
+ 3220 572
+ 3221 20
= 3219 3222
imp 3223 92
all 3224
imp 3225 92
+ 3222 0
= 3227 8
imp 3228 92
all 3229
imp 3230 92
= 3219 8
imp 3232 92
all 3233
imp 3234 92
imp 3231 3235
imp 3226 3236
+ 125 728
+ 3238 140
+ 3239 436
s 3240
+ 3241 0
= 3242 20
imp 3243 92
all 3244
imp 3245 92
= 3242 8
imp 3247 92
all 3248
imp 3249 92
imp 121 3250
imp 3246 3251
all 3252
+ 8 20
+ 3254 275
+ 3255 0
s 3201
spec 138 3257 1178
spec 3253 3256 3258
spec 3237 3201 3259
+ 3257 1
= 3261 3256
spec 3212 1 1178
+ 3193 1
= 3264 0
+ 2424 2438
+ 2409 3266
+ 58 3267
= 0 3205
= 3205 0
+ 51 3267
+ 925 2436
+ 2414 3272
+ 58 3273
+ 3271 3274
+ 3267 3273
= 3276 3267
+ 2437 2453
+ 2424 3278
+ 2435 2451
+ 925 3280
+ 3279 3281
= 3282 3279
+ 51 3279
+ 58 3281
+ 3284 3285
+ 58 3279
= 3286 3287
imp 3283 3288
imp 2507 3289
+ 2452 2836
+ 2437 3291
+ 2450 2465
+ 2435 3293
+ 3292 3294
= 3295 8
+ 51 3292
+ 58 3294
+ 3297 3298
= 3299 2444
imp 3296 3300
imp 2507 3301
all 3302
* 54 728
+ 3304 54
+ 2835 3305
+ 2452 3306
* 1 728
+ 3308 1
+ 2464 3309
+ 2450 3310
+ 3307 3311
= 3312 8
+ 51 3307
+ 58 3311
+ 3314 3315
= 3316 348
imp 3313 3317
imp 2519 3318
all 3319
all 3320
* 54 1071
+ 3322 54
+ 3304 3323
+ 2835 3324
+ 3325 125
= 3326 8
+ 51 3325
+ 3328 2527
= 3329 348
imp 3327 3330
imp 2519 3331
all 3332
all 3333
all 3334
spec 2543 3267 2556
spec 3335 3273 3336
spec 3321 54 3337
spec 3303 3267 3338
spec 3290 0 3339
mp 2507 3340 2562
+ 3266 3272
= 3342 3266
+ 3278 3280
= 3344 3278
+ 58 3278
+ 51 3280
+ 3346 3347
= 3348 3346
imp 3345 3349
imp 2422 3350
+ 3291 3293
= 3352 8
+ 58 3291
+ 51 3293
+ 3354 3355
= 3356 2444
imp 3353 3357
imp 2422 3358
all 3359
+ 3306 3310
= 3361 8
+ 58 3306
+ 51 3310
+ 3363 3364
= 3365 348
imp 3362 3366
imp 2449 3367
all 3368
all 3369
+ 3324 125
= 3371 8
+ 58 3324
+ 3373 2469
= 3374 348
imp 3372 3375
imp 2449 3376
all 3377
all 3378
all 3379
spec 2485 3266 2498
spec 3380 3272 3381
spec 3370 54 3382
spec 3360 3266 3383
spec 3351 8 3384
mp 2422 3385 2504
= 2816 2438
= 2825 2453
= 2829 2827
imp 3388 3389
imp 2422 3390
+ 2836 2465
= 3392 8
+ 51 2465
+ 2839 3394
= 3395 2444
imp 3393 3396
imp 2422 3397
all 3398
+ 3305 3309
= 3400 8
+ 58 3305
+ 51 3309
+ 3402 3403
= 3404 348
imp 3401 3405
imp 2449 3406
all 3407
all 3408
+ 3323 125
= 3410 8
+ 58 3323
+ 3412 2469
= 3413 348
imp 3411 3414
imp 2449 3415
all 3416
all 3417
all 3418
spec 2485 2438 2498
spec 3419 2436 3420
spec 3409 54 3421
spec 3399 2438 3422
spec 3391 20 3423
mp 2422 3424 2504
spec 2856 125 2876
mp 2422 3426 2504
mp 2422 3427 2504
mp 3387 3425 3428
mp 3343 3386 3429
mp 3277 3341 3430
= 0 3274
= 3255 3271
+ 2414 3279
= 3204 3434
+ 3434 0
= 3205 3436
imp 117 3437
imp 3435 3438
= 3221 8
= 3222 11
imp 613 3441
imp 3440 3442
all 3443
+ 140 436
+ 3445 3126
= 3446 8
+ 3446 20
= 3448 11
imp 613 3449
imp 3447 3450
all 3451
all 3452
spec 921 3255 1178
spec 3453 0 3454
spec 3444 3271 3455
spec 3439 3274 3456
= 3204 0
+ 2424 2436
+ 2409 3459
+ 51 3460
+ 925 2438
+ 2414 3462
+ 51 3463
+ 3461 3464
+ 3460 3463
= 3466 3267
+ 2437 2451
+ 2424 3468
+ 2435 2453
+ 925 3470
+ 3469 3471
= 3472 3279
+ 51 3469
+ 51 3471
+ 3474 3475
= 3476 3284
imp 3473 3477
imp 2624 3478
+ 2452 2465
+ 2437 3480
+ 2450 2836
+ 2435 3482
+ 3481 3483
= 3484 8
+ 51 3481
+ 51 3483
+ 3486 3487
= 3488 2642
imp 3485 3489
imp 2624 3490
all 3491
+ 2835 3309
+ 2452 3493
+ 2464 3305
+ 2450 3495
+ 3494 3496
= 3497 8
+ 51 3494
+ 51 3496
+ 3499 3500
= 3501 348
imp 3498 3502
imp 2647 3503
all 3504
all 3505
* 1 1071
+ 3507 1
+ 3304 3508
+ 2835 3509
+ 3510 125
= 3511 8
+ 51 3510
+ 3513 2469
= 3514 348
imp 3512 3515
imp 2647 3516
all 3517
all 3518
all 3519
spec 2678 3460 2679
spec 3520 3463 3521
spec 3506 1 3522
spec 3492 3267 3523
spec 3479 0 3524
mp 2624 3525 2685
+ 3459 3462
= 3527 3266
+ 3468 3470
= 3529 3278
+ 58 3468
+ 51 3470
+ 3531 3532
= 3533 3346
imp 3530 3534
imp 2422 3535
+ 3480 3482
= 3537 8
+ 58 3480
+ 51 3482
+ 3539 3540
= 3541 2444
imp 3538 3542
imp 2422 3543
all 3544
+ 3493 3495
= 3546 8
+ 58 3493
+ 51 3495
+ 3548 3549
= 3550 348
imp 3547 3551
imp 2449 3552
all 3553
all 3554
+ 3509 125
= 3556 8
+ 58 3509
+ 3558 2469
= 3559 348
imp 3557 3560
imp 2449 3561
all 3562
all 3563
all 3564
spec 2485 3459 2498
spec 3565 3462 3566
spec 3555 54 3567
spec 3545 3266 3568
spec 3536 8 3569
mp 2422 3570 2504
= 2439 2438
= 2454 2453
= 2458 2827
imp 3573 3574
imp 2422 3575
+ 2465 2836
= 3577 8
+ 51 2836
+ 2468 3579
= 3580 2444
imp 3578 3581
imp 2422 3582
all 3583
+ 3309 3305
= 3585 8
+ 58 3309
+ 51 3305
+ 3587 3588
= 3589 348
imp 3586 3590
imp 2449 3591
all 3592
all 3593
+ 3508 125
= 3595 8
+ 58 3508
+ 3597 2469
= 3598 348
imp 3596 3599
imp 2449 3600
all 3601
all 3602
all 3603
spec 2485 2436 2498
spec 3604 2438 3605
spec 3594 54 3606
spec 3584 2438 3607
spec 3576 20 3608
mp 2422 3609 2504
spec 2513 125 2560
mp 2507 3611 2562
mp 2507 3612 2562
mp 3572 3610 3613
mp 3528 3571 3614
mp 3467 3526 3615
= 275 3464
= 3254 3461
+ 2414 3469
= 3203 3619
= 570 0
+ 3619 0
= 3204 3622
imp 3621 3623
imp 3620 3624
= 3220 8
= 572 0
= 3221 11
imp 3627 3628
imp 3626 3629
all 3630
= 3445 8
+ 3445 20
= 3633 11
imp 613 3634
imp 3632 3635
all 3636
all 3637
spec 921 3254 1178
spec 3638 275 3639
spec 3631 3461 3640
spec 3625 3464 3641
= 3203 0
+ 2409 3272
+ 51 3644
+ 2414 3459
+ 51 3646
+ 3645 3647
+ 3644 3646
= 3649 3460
+ 2424 3280
+ 925 3468
+ 3651 3652
= 3653 3469
+ 51 3651
+ 51 3652
+ 3655 3656
= 3657 3474
imp 3654 3658
imp 2624 3659
+ 2437 3293
+ 2435 3480
+ 3661 3662
= 3663 8
+ 51 3661
+ 51 3662
+ 3665 3666
= 3667 2642
imp 3664 3668
imp 2624 3669
all 3670
+ 2452 3310
+ 2450 3493
+ 3672 3673
= 3674 8
+ 51 3672
+ 51 3673
+ 3676 3677
= 3678 348
imp 3675 3679
imp 2647 3680
all 3681
all 3682
+ 3308 3508
+ 2835 3684
+ 3685 125
= 3686 8
+ 51 3685
+ 3688 2469
= 3689 348
imp 3687 3690
imp 2647 3691
all 3692
all 3693
all 3694
spec 2678 3644 2679
spec 3695 3646 3696
spec 3683 1 3697
spec 3671 3460 3698
spec 3660 0 3699
mp 2624 3700 2685
+ 3272 3459
= 3702 3459
+ 3280 3468
= 3704 3468
+ 58 3280
+ 51 3468
+ 3706 3707
= 3708 3531
imp 3705 3709
imp 2422 3710
+ 3293 3480
= 3712 8
+ 58 3293
+ 51 3480
+ 3714 3715
= 3716 2444
imp 3713 3717
imp 2422 3718
all 3719
+ 3310 3493
= 3721 8
+ 58 3310
+ 51 3493
+ 3723 3724
= 3725 348
imp 3722 3726
imp 2449 3727
all 3728
all 3729
+ 3684 125
= 3731 8
+ 58 3684
+ 3733 2469
= 3734 348
imp 3732 3735
imp 2449 3736
all 3737
all 3738
all 3739
spec 2485 3272 2498
spec 3740 3459 3741
spec 3730 54 3742
spec 3720 3459 3743
spec 3711 8 3744
mp 2422 3745 2504
+ 2436 2436
= 3747 2436
+ 2451 2451
= 3749 2451
+ 2828 2456
= 3751 2456
imp 3750 3752
imp 2507 3753
+ 2465 2465
= 3755 8
+ 3394 2468
= 3757 2444
imp 3756 3758
imp 2507 3759
all 3760
+ 3309 3309
= 3762 8
+ 3403 3587
= 3764 348
imp 3763 3765
imp 2519 3766
all 3767
all 3768
+ 51 3508
+ 3770 2527
= 3771 348
imp 3596 3772
imp 2519 3773
all 3774
all 3775
all 3776
spec 2543 2436 2556
spec 3777 2436 3778
spec 3769 54 3779
spec 3761 2436 3780
spec 3754 20 3781
mp 2507 3782 2562
+ 2508 2508
= 3784 2508
imp 2624 3785
imp 2624 3786
= 3784 2642
imp 3005 3788
imp 2624 3789
all 3790
= 3784 348
imp 3005 3792
imp 2647 3793
all 3794
all 3795
+ 2508 2469
= 3797 348
imp 2526 3798
imp 2647 3799
all 3800
all 3801
all 3802
spec 2678 1 2679
spec 3803 1 3804
spec 3796 1 3805
spec 3791 1 3806
spec 3787 125 3807
mp 2624 3808 2685
mp 2624 3809 2685
mp 3748 3783 3810
mp 3703 3746 3811
mp 3650 3701 3812
= 20 3647
= 8 3645
+ 2414 3651
= 20 3816
+ 3816 0
= 3203 3818
imp 2729 3819
imp 3817 3820
= 140 0
= 3220 11
imp 3822 3823
imp 612 3824
all 3825
spec 3040 20 3041
spec 3826 3645 3827
spec 3821 3647 3828
= 0 3816
= 3816 0
+ 1 3644
+ 1 3651
= 3833 5
= 3651 0
+ 8 3272
+ 20 3280
= 3837 28
= 3280 0
+ 1 2436
+ 1 2451
= 3841 5
= 2451 0
= 2451 2
spec 52 125 1178
refl 2436
law 3846
subst 3844 2435 1 3845 3847
subst 3843 2592 1 2594 3848
refl 3840
law 3850
subst 3842 2436 1 3849 3851
+ 0 2451
= 3280 3853
spec 52 20 1178
refl 3272
law 3856
subst 3854 925 1 3855 3857
subst 3839 3840 2592 3852 3858
subst 3839 2592 1 2594 3859
refl 3836
law 3861
subst 3838 3272 1 3860 3862
+ 0 3280
= 3651 3864
refl 3644
law 3866
subst 3865 2409 8 2779 3867
subst 3835 3836 2775 3863 3868
subst 3835 2775 8 2777 3869
refl 3832
law 3871
subst 3834 3644 8 3870 3872
+ 0 3651
= 3816 3874
refl 3645
law 3876
subst 3875 51 1 2789 3877
subst 3831 3832 2769 3873 3878
subst 3831 2769 8 2770 3879
subst 3830 3645 8 3880 3877
mp 3815 3829 3881
+ 2414 3652
= 0 3883
= 3883 0
+ 1 20
spec 6 20 1178
+ 1 3646
+ 1 3652
= 3889 5
= 3652 0
+ 1 3459
+ 1 3468
= 3893 5
= 3468 0
+ 20 1
add0 20
law 3897
+ 20 2436
+ 125 2451
= 3900 126
refl 3899
law 3902
subst 3901 2436 1 3849 3903
= 3468 3853
spec 59 20 1178
refl 3459
law 3907
subst 3905 2424 20 3906 3908
subst 3895 3899 3896 3904 3909
subst 3895 3896 20 3898 3910
refl 3892
law 3912
subst 3894 3459 20 3911 3913
+ 0 3468
= 3652 3915
refl 3646
law 3917
subst 3916 2414 1 2596 3918
subst 3891 3892 3886 3914 3919
subst 3891 3886 20 3887 3920
refl 3888
law 3922
subst 3890 3646 20 3921 3923
+ 0 3652
= 3883 3925
refl 3647
law 3927
subst 3926 51 1 2789 3928
subst 3885 3888 3886 3924 3929
subst 3885 3886 20 3887 3930
subst 3884 3647 20 3931 3928
mp 3814 3882 3932
subst 3643 3648 3461 3813 3933
mp 3618 3642 3934
+ 54 140
= 3936 0
+ 925 2635
+ 2414 3938
+ 51 3939
+ 925 2636
+ 2414 3941
+ 51 3942
+ 3940 3943
+ 3939 3942
= 3945 3463
+ 2435 2648
+ 925 3947
+ 2435 2649
+ 925 3949
+ 3948 3950
= 3951 3471
+ 51 3948
+ 51 3950
+ 3953 3954
= 3955 3475
imp 3952 3956
imp 2624 3957
+ 2450 2660
+ 2435 3959
+ 2450 2984
+ 2435 3961
+ 3960 3962
= 3963 8
+ 51 3960
+ 51 3962
+ 3965 3966
= 3967 2642
imp 3964 3968
imp 2624 3969
all 3970
+ 3308 54
+ 2464 3972
+ 2450 3973
+ 3304 1
+ 2464 3975
+ 2450 3976
+ 3974 3977
= 3978 8
+ 51 3974
+ 51 3977
+ 3980 3981
= 3982 348
imp 3979 3983
imp 2647 3984
all 3985
all 3986
+ 3507 54
+ 3308 3988
+ 2464 3989
+ 3990 125
= 3991 8
+ 51 3990
+ 3993 2469
= 3994 348
imp 3992 3995
imp 2647 3996
all 3997
all 3998
all 3999
spec 2678 3939 2679
spec 4000 3942 4001
spec 3987 1 4002
spec 3971 3463 4003
spec 3958 0 4004
mp 2624 4005 2685
+ 3938 3941
= 4007 3462
+ 3947 3949
= 4009 3470
+ 51 3947
+ 51 3949
+ 4011 4012
= 4013 3532
imp 4010 4014
imp 2624 4015
+ 3959 3961
= 4017 8
+ 51 3959
+ 51 3961
+ 4019 4020
= 4021 2642
imp 4018 4022
imp 2624 4023
all 4024
+ 3973 3976
= 4026 8
+ 51 3973
+ 51 3976
+ 4028 4029
= 4030 348
imp 4027 4031
imp 2647 4032
all 4033
all 4034
+ 3989 125
= 4036 8
+ 51 3989
+ 4038 2469
= 4039 348
imp 4037 4040
imp 2647 4041
all 4042
all 4043
all 4044
spec 2678 3938 2679
spec 4045 3941 4046
spec 4035 1 4047
spec 4025 3462 4048
spec 4016 8 4049
mp 2624 4050 2685
= 2637 2438
= 2650 2453
= 2654 2457
imp 4053 4054
imp 2624 4055
+ 2660 2984
= 4057 8
+ 2663 2987
= 4059 2642
imp 4058 4060
imp 2624 4061
all 4062
+ 3972 3975
= 4064 8
+ 51 3972
+ 51 3975
+ 4066 4067
= 4068 348
imp 4065 4069
imp 2647 4070
all 4071
all 4072
+ 3988 125
= 4074 8
+ 51 3988
+ 4076 2469
= 4077 348
imp 4075 4078
imp 2647 4079
all 4080
all 4081
all 4082
spec 2678 2635 2679
spec 4083 2636 4084
spec 4073 1 4085
spec 4063 2438 4086
spec 4056 20 4087
mp 2624 4088 2685
spec 2692 125 2715
mp 2507 4090 2562
mp 2422 4091 2504
mp 4052 4089 4092
mp 4008 4051 4093
mp 3946 4006 4094
= 125 3943
= 54 3940
+ 2414 3948
= 54 4098
+ 4098 0
= 3936 4100
imp 3822 4101
imp 4099 4102
= 436 0
= 2486 11
imp 4104 4105
imp 2728 4106
all 4107
spec 2738 125 2739
spec 4108 3940 4109
spec 4103 3943 4110
= 54 3939
spec 2747 3939 2749
= 54 3938
spec 2753 3938 2759
= 54 2635
= 54 2754
imp 2744 4117
+ 2450 0
= 8 4119
imp 117 4120
all 4121
spec 930 20 1178
spec 4122 54 4123
spec 4118 2635 4124
= 54 4119
imp 2744 4126
+ 2464 0
= 8 4128
imp 117 4129
all 4130
spec 930 125 1178
spec 4131 54 4132
spec 4127 54 4133
mp 2751 4134 2762
mp 4116 4125 4135
mp 4114 4115 4136
mp 4112 4113 4137
mp 4097 4111 4138
+ 2414 3950
= 0 4140
= 4140 0
spec 6 125 1178
+ 1 3942
+ 1 3950
= 4145 5
= 3950 0
+ 1 3941
+ 1 3949
= 4149 5
= 3949 0
+ 1 2636
+ 1 2649
= 4153 5
= 2649 0
+ 125 1
add0 125
law 4157
= 2649 2
spec 59 125 1178
refl 2636
law 4161
subst 4159 2437 125 4160 4162
subst 4155 4156 125 4158 4163
refl 4152
law 4165
subst 4154 2636 125 4164 4166
+ 0 2649
= 3949 4168
refl 3941
law 4170
subst 4169 925 1 3855 4171
subst 4151 4152 2525 4167 4172
subst 4151 2525 125 4143 4173
refl 4148
law 4175
subst 4150 3941 125 4174 4176
+ 0 3949
= 3950 4178
refl 3942
law 4180
subst 4179 2414 1 2596 4181
subst 4147 4148 2525 4177 4182
subst 4147 2525 125 4143 4183
refl 4144
law 4185
subst 4146 3942 125 4184 4186
+ 0 3950
= 4140 4188
refl 3943
law 4190
subst 4189 51 1 2789 4191
subst 4142 4144 2525 4187 4192
subst 4142 2525 125 4143 4193
subst 4141 3943 125 4194 4191
mp 4096 4139 4195
subst 3937 3944 3464 4095 4196
spec 923 125 1178
subst 3621 2703 3464 4197 4198
mp 3617 3935 4199
subst 3458 3465 3271 3616 4200
mp 3433 3457 4201
+ 2409 3281
= 0 4203
= 4203 0
+ 0 3273
+ 8 3281
= 4207 11
= 3281 0
+ 1 3272
+ 1 3280
= 4211 5
refl 4210
law 4213
subst 4212 3272 1 3860 4214
= 3281 3864
refl 3273
law 4217
subst 4216 2414 1 2596 4218
subst 4209 4210 2592 4215 4219
subst 4209 2592 1 2594 4220
refl 4206
law 4222
subst 4208 3273 1 4221 4223
+ 0 3281
= 4203 4225
refl 3274
law 4227
subst 4226 58 0 2606 4228
subst 4205 4206 2 4224 4229
subst 4205 2 0 2587 4230
subst 4204 3274 0 4231 4228
mp 3432 4202 4232
subst 3270 3275 3268 3431 4233
refl 3256
law 4235
subst 3269 3256 3268 4234 4236
+ 51 3273
+ 3268 4238
+ 51 3281
+ 3287 4240
= 4241 3287
imp 3283 4242
imp 2422 4243
+ 58 3292
+ 51 3294
+ 4245 4246
= 4247 2444
imp 3296 4248
imp 2422 4249
all 4250
+ 58 3307
+ 51 3311
+ 4252 4253
= 4254 348
imp 3313 4255
imp 2449 4256
all 4257
all 4258
+ 58 3325
+ 4260 2469
= 4261 348
imp 3327 4262
imp 2449 4263
all 4264
all 4265
all 4266
spec 2485 3267 2498
spec 4267 3273 4268
spec 4259 54 4269
spec 4251 3267 4270
spec 4244 0 4271
mp 2422 4272 2504
mp 3277 4273 3430
= 1 4238
= 3257 3268
+ 2409 3279
= 3193 4277
+ 4277 0
= 3264 4279
imp 2885 4280
imp 4278 4281
= 3218 8
+ 3218 1
= 4284 11
imp 2885 4285
imp 4283 4286
all 4287
= 3241 8
+ 3241 20
= 4290 11
imp 613 4291
imp 4289 4292
all 4293
all 4294
spec 921 3257 1178
spec 4295 1 4296
spec 4288 3268 4297
spec 4282 4238 4298
= 3193 0
+ 54 3201
+ 54 3192
= 4302 0
+ 2424 2636
+ 2409 4304
+ 58 4305
+ 3940 4306
+ 3939 4305
= 4308 3267
+ 2437 2649
+ 2424 4310
+ 3948 4311
= 4312 3279
+ 58 4311
+ 3953 4314
= 4315 3287
imp 4313 4316
imp 2507 4317
+ 2452 2984
+ 2437 4319
+ 3960 4320
= 4321 8
+ 58 4320
+ 3965 4323
= 4324 2444
imp 4322 4325
imp 2507 4326
all 4327
+ 2835 3975
+ 2452 4329
+ 3974 4330
= 4331 8
+ 58 4330
+ 3980 4333
= 4334 348
imp 4332 4335
imp 2519 4336
all 4337
all 4338
+ 3993 2527
= 4340 348
imp 3992 4341
imp 2519 4342
all 4343
all 4344
all 4345
spec 2543 3939 2556
spec 4346 4305 4347
spec 4339 54 4348
spec 4328 3267 4349
spec 4318 0 4350
mp 2507 4351 2562
+ 3938 4304
= 4353 3266
+ 3947 4310
= 4355 3278
+ 58 4310
+ 4011 4357
= 4358 3346
imp 4356 4359
imp 2507 4360
+ 3959 4319
= 4362 8
+ 58 4319
+ 4019 4364
= 4365 2444
imp 4363 4366
imp 2507 4367
all 4368
+ 3973 4329
= 4370 8
+ 58 4329
+ 4028 4372
= 4373 348
imp 4371 4374
imp 2519 4375
all 4376
all 4377
+ 4038 2527
= 4379 348
imp 4037 4380
imp 2519 4381
all 4382
all 4383
all 4384
spec 2543 3938 2556
spec 4385 4304 4386
spec 4378 54 4387
spec 4369 3266 4388
spec 4361 8 4389
mp 2507 4390 2562
= 2925 2827
imp 4053 4392
imp 2507 4393
+ 58 2984
+ 2663 4395
= 4396 2444
imp 4058 4397
imp 2507 4398
all 4399
+ 58 3975
+ 4066 4401
= 4402 348
imp 4065 4403
imp 2519 4404
all 4405
all 4406
+ 4076 2527
= 4408 348
imp 4075 4409
imp 2519 4410
all 4411
all 4412
all 4413
spec 2543 2635 2556
spec 4414 2636 4415
spec 4407 54 4416
spec 4400 2438 4417
spec 4394 20 4418
mp 2507 4419 2562
mp 4052 4420 4092
mp 4354 4391 4421
mp 4309 4352 4422
= 3201 4306
= 3192 0
= 4302 4100
imp 4425 4426
imp 4099 4427
= 3217 0
+ 54 3217
= 4430 11
imp 4429 4431
imp 2728 4432
all 4433
spec 2738 3201 2739
spec 4434 3940 4435
spec 4428 4306 4436
mp 4097 4437 4138
+ 2409 3941
+ 58 4439
+ 4440 3647
+ 4439 3646
= 4442 4305
+ 2424 3949
+ 4444 3652
= 4445 4311
+ 58 4444
+ 4447 3656
= 4448 4314
imp 4446 4449
imp 2422 4450
+ 2437 3961
+ 4452 3662
= 4453 8
+ 58 4452
+ 4455 3666
= 4456 2444
imp 4454 4457
imp 2422 4458
all 4459
+ 2452 3976
+ 4461 3673
= 4462 8
+ 58 4461
+ 4464 3677
= 4465 348
imp 4463 4466
imp 2449 4467
all 4468
all 4469
+ 3322 1
+ 3308 4471
+ 2835 4472
+ 4473 125
= 4474 8
+ 58 4473
+ 4476 2469
= 4477 348
imp 4475 4478
imp 2449 4479
all 4480
all 4481
all 4482
spec 2485 4439 2498
spec 4483 3646 4484
spec 4470 54 4485
spec 4460 4305 4486
spec 4451 0 4487
mp 2422 4488 2504
+ 3941 3459
= 4490 4304
+ 3949 3468
= 4492 4310
+ 58 3949
+ 4494 3707
= 4495 4357
imp 4493 4496
imp 2422 4497
+ 3961 3480
= 4499 8
+ 58 3961
+ 4501 3715
= 4502 2444
imp 4500 4503
imp 2422 4504
all 4505
+ 3976 3493
= 4507 8
+ 58 3976
+ 4509 3724
= 4510 348
imp 4508 4511
imp 2449 4512
all 4513
all 4514
+ 4472 125
= 4516 8
+ 58 4472
+ 4518 2469
= 4519 348
imp 4517 4520
imp 2449 4521
all 4522
all 4523
all 4524
spec 2485 3941 2498
spec 4525 3459 4526
spec 4515 54 4527
spec 4506 4304 4528
spec 4498 8 4529
mp 2422 4530 2504
= 2969 2636
= 2976 2649
= 2978 2924
imp 4533 4534
imp 2507 4535
+ 2984 2465
= 4537 8
+ 2987 2468
= 4539 2444
imp 4538 4540
imp 2507 4541
all 4542
+ 3975 3309
= 4544 8
+ 4067 3587
= 4546 348
imp 4545 4547
imp 2519 4548
all 4549
all 4550
+ 4471 125
= 4552 8
+ 51 4471
+ 4554 2527
= 4555 348
imp 4553 4556
imp 2519 4557
all 4558
all 4559
all 4560
spec 2543 2636 2556
spec 4561 2436 4562
spec 4551 54 4563
spec 4543 2636 4564
spec 4536 20 4565
mp 2507 4566 2562
spec 3004 125 3025
mp 2422 4568 2504
mp 2624 4569 2685
mp 4532 4567 4570
mp 4491 4531 4571
mp 4443 4489 4572
= 3200 4440
+ 2409 4444
= 3191 4575
+ 4575 0
= 3192 4577
imp 2729 4578
imp 4576 4579
= 3216 8
= 3217 11
imp 3822 4582
imp 4581 4583
all 4584
= 3239 8
+ 3239 20
= 4587 11
imp 613 4588
imp 4586 4589
all 4590
all 4591
spec 921 3200 1178
spec 4592 20 4593
spec 4585 4440 4594
spec 4580 3647 4595
= 3191 0
+ 58 3942
+ 4598 3645
+ 3942 3644
= 4600 4439
+ 3950 3651
= 4602 4444
+ 58 3950
+ 4604 3655
= 4605 4447
imp 4603 4606
imp 2422 4607
+ 3962 3661
= 4609 8
+ 58 3962
+ 4611 3665
= 4612 2444
imp 4610 4613
imp 2422 4614
all 4615
+ 3977 3672
= 4617 8
+ 58 3977
+ 4619 3676
= 4620 348
imp 4618 4621
imp 2449 4622
all 4623
all 4624
+ 2464 4472
+ 4626 125
= 4627 8
+ 58 4626
+ 4629 2469
= 4630 348
imp 4628 4631
imp 2449 4632
all 4633
all 4634
all 4635
spec 2485 3942 2498
spec 4636 3644 4637
spec 4625 54 4638
spec 4616 4439 4639
spec 4608 0 4640
mp 2422 4641 2504
+ 3941 3272
= 4643 3941
+ 3949 3280
= 4645 3949
+ 4012 3706
= 4647 4494
imp 4646 4648
imp 2507 4649
+ 3961 3293
= 4651 8
+ 4020 3714
= 4653 2444
imp 4652 4654
imp 2507 4655
all 4656
+ 3976 3310
= 4658 8
+ 4029 3723
= 4660 348
imp 4659 4661
imp 2519 4662
all 4663
all 4664
+ 51 4472
+ 4666 2527
= 4667 348
imp 4517 4668
imp 2519 4669
all 4670
all 4671
all 4672
spec 2543 3941 2556
spec 4673 3272 4674
spec 4665 54 4675
spec 4657 3941 4676
spec 4650 8 4677
mp 2507 4678 2562
+ 2653 2828
= 4680 2653
imp 4533 4681
imp 2624 4682
+ 2987 3394
= 4684 2642
imp 4538 4685
imp 2624 4686
all 4687
+ 4067 3403
= 4689 348
imp 4545 4690
imp 2647 4691
all 4692
all 4693
+ 4554 2469
= 4695 348
imp 4553 4696
imp 2647 4697
all 4698
all 4699
all 4700
spec 2678 2636 2679
spec 4701 2436 4702
spec 4694 1 4703
spec 4688 2636 4704
spec 4683 20 4705
mp 2624 4706 2685
mp 4532 4707 4570
mp 4644 4679 4708
mp 4601 4642 4709
= 3199 4598
+ 2409 3950
= 3190 4712
+ 4712 0
= 3191 4714
imp 613 4715
imp 4713 4716
= 3215 8
= 3216 11
imp 2729 4719
imp 4718 4720
all 4721
= 3238 8
+ 3238 20
= 4724 11
imp 613 4725
imp 4723 4726
all 4727
all 4728
spec 921 3199 1178
spec 4729 8 4730
spec 4722 4598 4731
spec 4717 3645 4732
= 3190 0
+ 3274 3943
+ 3273 3942
= 4736 3942
+ 3281 3950
= 4738 3950
+ 3285 3954
= 4740 4604
imp 4739 4741
imp 2422 4742
+ 3294 3962
= 4744 8
+ 3298 3966
= 4746 2444
imp 4745 4747
imp 2422 4748
all 4749
+ 3311 3977
= 4751 8
+ 3315 3981
= 4753 348
imp 4752 4754
imp 2449 4755
all 4756
all 4757
+ 2464 3684
+ 4759 125
= 4760 8
+ 58 4759
+ 4762 2469
= 4763 348
imp 4761 4764
imp 2449 4765
all 4766
all 4767
all 4768
spec 2485 3273 2498
spec 4769 3942 4770
spec 4758 54 4771
spec 4750 3942 4772
spec 4743 0 4773
mp 2422 4774 2504
+ 3272 3941
= 4776 3941
+ 3280 3949
= 4778 3949
+ 3347 4012
= 4780 4012
imp 4779 4781
imp 2624 4782
+ 3293 3961
= 4784 8
+ 3355 4020
= 4786 2642
imp 4785 4787
imp 2624 4788
all 4789
+ 3310 3976
= 4791 8
+ 3364 4029
= 4793 348
imp 4792 4794
imp 2647 4795
all 4796
all 4797
+ 51 3684
+ 4799 2469
= 4800 348
imp 3732 4801
imp 2647 4802
all 4803
all 4804
all 4805
spec 2678 3272 2679
spec 4806 3941 4807
spec 4798 1 4808
spec 4790 3941 4809
spec 4783 8 4810
mp 2624 4811 2685
+ 2436 2636
= 4813 2636
+ 2451 2649
= 4815 2649
+ 2828 2653
= 4817 2653
imp 4816 4818
imp 2624 4819
+ 2465 2984
= 4821 8
+ 3394 2987
= 4823 2642
imp 4822 4824
imp 2624 4825
all 4826
+ 3309 3975
= 4828 8
+ 3403 4067
= 4830 348
imp 4829 4831
imp 2647 4832
all 4833
all 4834
+ 3770 2469
= 4836 348
imp 3596 4837
imp 2647 4838
all 4839
all 4840
all 4841
spec 2678 2436 2679
spec 4842 2636 4843
spec 4835 1 4844
spec 4827 2636 4845
spec 4820 20 4846
mp 2624 4847 2685
+ 2508 2688
= 4849 2688
imp 2624 4850
imp 2507 4851
= 4849 2444
imp 3005 4853
imp 2507 4854
all 4855
= 4849 348
imp 3005 4857
imp 2519 4858
all 4859
all 4860
spec 2534 1 2557
spec 4861 54 4862
spec 4856 1 4863
spec 4852 125 4864
mp 2507 4865 2562
mp 2624 4866 2685
mp 4814 4848 4867
mp 4777 4812 4868
mp 4737 4775 4869
= 8 4203
+ 4203 0
= 3190 4872
imp 3822 4873
imp 4871 4874
= 3215 11
imp 4104 4876
imp 40 4877
all 4878
spec 920 125 2580
spec 4879 3274 4880
spec 4875 3943 4881
mp 3432 4882 4232
mp 4096 4883 4195
subst 4734 4735 4598 4870 4884
mp 4711 4733 4885
mp 3815 4886 3881
subst 4597 4599 4440 4710 4887
mp 4574 4596 4888
mp 3814 4889 3932
subst 4425 4441 4306 4573 4890
mp 4424 4438 4891
subst 4303 4307 3268 4423 4892
spec 923 3201 1178
subst 4300 4301 3268 4893 4894
mp 4276 4299 4895
= 1 3273
spec 3055 3273 3056
= 1 3272
spec 3060 3272 3061
= 1 2436
= 1 2754
imp 2885 4902
spec 4122 1 4123
spec 4903 2436 4904
= 1 4119
imp 2885 4906
spec 4131 1 4132
spec 4907 1 4908
mp 3058 4909 3064
mp 4901 4905 4910
mp 4899 4900 4911
mp 4897 4898 4912
mp 4275 4896 4913
subst 3265 4239 3268 4274 4914
subst 3265 3268 3256 4237 4915
mp 3262 3263 4916
intro 4917
mp 3214 3260 4918
+ 3204 0
= 4920 3191
imp 4921 92
all 4922
imp 4923 92
+ 3221 0
= 4925 3216
imp 4926 92
all 4927
imp 4928 92
+ 3216 8
= 3227 4930
imp 4931 92
all 4932
imp 4933 92
imp 121 4934
imp 4929 4935
+ 3446 0
= 4937 3239
imp 4938 92
all 4939
imp 4940 92
+ 3448 0
+ 3239 8
= 4942 4943
imp 4944 92
all 4945
imp 4946 92
imp 121 4947
imp 4941 4948
all 4949
+ 436 728
s 1071
+ 4951 4952
+ 4953 0
= 4954 125
imp 4955 92
all 4956
imp 4957 92
+ 4953 20
+ 4959 0
= 4960 148
imp 4961 92
all 4962
imp 4963 92
imp 121 4964
imp 4958 4965
all 4966
all 4967
spec 157 3255 1178
spec 4968 3200 4969
spec 4950 0 4970
spec 4936 20 4971
+ 3203 0
= 4973 3190
imp 4974 92
all 4975
imp 4976 92
+ 3220 0
= 4978 3215
imp 4979 92
all 4980
imp 4981 92
+ 3215 8
= 4925 4983
imp 4984 92
all 4985
imp 4986 92
imp 2347 4987
imp 4982 4988
+ 3445 0
= 4990 3238
imp 4991 92
all 4992
imp 4993 92
+ 3633 0
+ 3238 8
= 4995 4996
imp 4997 92
all 4998
imp 4999 92
imp 121 5000
imp 4994 5001
all 5002
+ 4951 0
= 5004 125
imp 5005 92
all 5006
imp 5007 92
+ 4951 20
+ 5009 0
= 5010 148
imp 5011 92
all 5012
imp 5013 92
imp 121 5014
imp 5008 5015
all 5016
all 5017
spec 157 3254 1178
spec 5018 3199 5019
spec 5003 275 5020
spec 4989 8 5021
= 141 8
imp 5023 92
all 5024
imp 5025 92
= 4978 21
imp 5027 92
all 5028
imp 5029 92
imp 5026 5030
imp 130 5031
= 1023 125
imp 5033 92
all 5034
imp 5035 92
+ 436 20
+ 5037 0
= 5038 148
imp 5039 92
all 5040
imp 5041 92
imp 121 5042
imp 5036 5043
all 5044
all 5045
spec 157 8 1178
spec 5046 0 5047
spec 155 20 5048
spec 5032 125 5049
imp 613 134
spec 123 8 1178
spec 5051 0 5052
refl 0
law 5054
subst 3154 0 8 1178 5055
mp 117 5053 5056
mp 121 5050 5057
imp 2729 5026
spec 123 20 1178
spec 5059 125 5060
mp 3180 5061 1178
mp 3082 5058 5062
mp 4977 5022 5063
mp 3159 5064 1178
mp 4924 4972 5065
mp 2325 5066 1178
mp 3210 4919 5067
mp 3198 3202 5068
intro 5069
mp 3187 3189 5070
intro 5071
intro 5072
intro 5073
gen 5074
gen 5075
gen 5076
gen 5077
spec 3186 8 5078
spec 3179 319 5079
spec 3169 20 5080
spec 3153 472 5081
mp 1022 5082 1178
mp 406 5083 1178
mp 2315 5084 1178
mp 2334 3139 5085
intro 5086
mp 2316 2328 5087
intro 5088
mp 1028 1178 5089
imp 2338 92
imp 2348 2342
spec 913 125 1178
spec 5092 140 5093
imp 2325 2321
spec 2351 8 3103
spec 5095 20 5096
mp 130 5097 1178
mp 2315 5098 1178
intro 5099
imp 3150 3144
imp 3140 5101
imp 313 5102
imp 3165 3159
imp 3155 5104
imp 3154 5105
all 5106
imp 2320 3174
imp 3170 5108
imp 3154 5109
all 5110
all 5111
imp 2320 3159
imp 3180 5113
imp 3154 5114
all 5115
all 5116
all 5117
= 28 140
imp 5119 92
all 5120
imp 5121 92
imp 5122 92
imp 134 92
imp 5124 297
spec 568 8 1178
spec 5125 125 5126
+ 3203 8
+ 5128 140
s 5129
+ 5130 0
= 5131 5129
imp 5132 92
all 5133
imp 5134 92
+ 3254 0
+ 5136 125
spec 194 5137 1178
+ 3190 275
+ 5139 20
+ 5140 0
= 5141 5129
imp 5142 92
all 5143
imp 5144 92
= 5131 5140
imp 5146 92
all 5147
imp 5148 92
+ 3220 20
+ 5150 436
s 5151
+ 5152 0
+ 3215 570
+ 5154 125
= 5153 5155
imp 5156 92
all 5157
imp 5158 92
+ 5155 0
= 5160 8
imp 5161 92
all 5162
imp 5163 92
= 5153 8
imp 5165 92
all 5166
imp 5167 92
imp 5164 5168
imp 5159 5169
+ 3445 125
+ 5171 728
s 5172
+ 5173 0
= 5174 20
imp 5175 92
all 5176
imp 5177 92
= 5174 8
imp 5179 92
all 5180
imp 5181 92
imp 121 5182
imp 5178 5183
all 5184
+ 3199 181
+ 5186 8
s 5137
spec 138 5188 1178
spec 5185 5187 5189
spec 5170 5137 5190
+ 5188 1
= 5192 5187
spec 5147 1 1178
+ 5130 1
= 5195 0
= 0 5140
= 5140 0
+ 2414 3266
+ 58 5199
+ 5200 3645
+ 5199 3644
= 5202 3267
+ 925 3278
+ 5204 3651
= 5205 3279
+ 58 5204
+ 5207 3655
= 5208 3287
imp 5206 5209
imp 2422 5210
+ 2435 3291
+ 5212 3661
= 5213 8
+ 58 5212
+ 5215 3665
= 5216 2444
imp 5214 5217
imp 2422 5218
all 5219
+ 2450 3306
+ 5221 3672
= 5222 8
+ 58 5221
+ 5224 3676
= 5225 348
imp 5223 5226
imp 2449 5227
all 5228
all 5229
+ 2464 3324
+ 5231 125
= 5232 8
+ 58 5231
+ 5234 2469
= 5235 348
imp 5233 5236
imp 2449 5237
all 5238
all 5239
all 5240
spec 2485 5199 2498
spec 5241 3644 5242
spec 5230 54 5243
spec 5220 3267 5244
spec 5211 0 5245
mp 2422 5246 2504
+ 51 3278
+ 5248 3706
= 5249 3346
imp 3345 5250
imp 2507 5251
+ 51 3291
+ 5253 3714
= 5254 2444
imp 3353 5255
imp 2507 5256
all 5257
+ 51 3306
+ 5259 3723
= 5260 348
imp 3362 5261
imp 2519 5262
all 5263
all 5264
+ 51 3324
+ 5266 2527
= 5267 348
imp 3372 5268
imp 2519 5269
all 5270
all 5271
all 5272
spec 2543 3266 2556
spec 5273 3272 5274
spec 5265 54 5275
spec 5258 3266 5276
spec 5252 8 5277
mp 2507 5278 2562
mp 3343 5279 3429
mp 5203 5247 5280
= 5186 5200
+ 2409 5204
= 5139 5283
+ 5283 0
= 5140 5285
imp 613 5286
imp 5284 5287
= 5154 8
= 5155 11
imp 2729 5290
imp 5289 5291
all 5292
+ 3238 572
= 5294 8
+ 5294 20
= 5296 11
imp 613 5297
imp 5295 5298
all 5299
all 5300
spec 921 5186 1178
spec 5301 8 5302
spec 5293 5200 5303
spec 5288 3645 5304
= 5139 0
+ 2424 2635
+ 2414 5307
+ 51 5308
+ 4598 5309
+ 3942 5308
= 5311 5199
+ 2437 2648
+ 925 5313
+ 3950 5314
= 5315 5204
+ 51 5314
+ 4604 5317
= 5318 5207
imp 5316 5319
imp 2422 5320
+ 2452 2660
+ 2435 5322
+ 3962 5323
= 5324 8
+ 51 5323
+ 4611 5326
= 5327 2444
imp 5325 5328
imp 2422 5329
all 5330
+ 2835 3972
+ 2450 5332
+ 3977 5333
= 5334 8
+ 51 5333
+ 4619 5336
= 5337 348
imp 5335 5338
imp 2449 5339
all 5340
all 5341
spec 4636 5308 4637
spec 5342 54 5343
spec 5331 5199 5344
spec 5321 0 5345
mp 2422 5346 2504
+ 3941 5307
= 5348 3266
+ 3949 5313
= 5350 3278
+ 51 5313
+ 4012 5352
= 5353 5248
imp 5351 5354
imp 2624 5355
+ 3961 5322
= 5357 8
+ 51 5322
+ 4020 5359
= 5360 2642
imp 5358 5361
imp 2624 5362
all 5363
+ 3976 5332
= 5365 8
+ 51 5332
+ 4029 5367
= 5368 348
imp 5366 5369
imp 2647 5370
all 5371
all 5372
+ 4666 2469
= 5374 348
imp 4517 5375
imp 2647 5376
all 5377
all 5378
all 5379
spec 2678 3941 2679
spec 5380 5307 5381
spec 5373 1 5382
spec 5364 3266 5383
spec 5356 8 5384
mp 2624 5385 2685
+ 2636 2635
= 5387 2438
+ 2649 2648
= 5389 2453
+ 58 2648
+ 2653 5391
= 5392 2827
imp 5390 5393
imp 2507 5394
+ 2984 2660
= 5396 8
+ 58 2660
+ 2987 5398
= 5399 2444
imp 5397 5400
imp 2507 5401
all 5402
+ 3975 3972
= 5404 8
+ 58 3972
+ 4067 5406
= 5407 348
imp 5405 5408
imp 2519 5409
all 5410
all 5411
spec 4561 2635 4562
spec 5412 54 5413
spec 5403 2438 5414
spec 5395 20 5415
mp 2507 5416 2562
+ 2688 2687
= 5418 2509
imp 2507 5419
imp 2422 5420
= 5418 2444
imp 2514 5422
imp 2422 5423
all 5424
= 5418 348
imp 2514 5426
imp 2449 5427
all 5428
all 5429
spec 3021 54 3022
spec 5430 54 5431
spec 5425 54 5432
spec 5421 125 5433
mp 2422 5434 2504
mp 2507 5435 2562
mp 5388 5417 5436
mp 5349 5386 5437
mp 5312 5347 5438
= 181 5309
= 5139 4714
imp 2575 5441
imp 4713 5442
= 5154 11
imp 3621 5444
imp 4718 5445
all 5446
spec 4729 181 4730
spec 5447 4598 5448
spec 5443 5309 5449
mp 4711 5450 4885
= 2703 0
+ 3940 3647
+ 3939 3646
= 5454 5308
+ 3948 3652
= 5456 5314
+ 3953 3656
= 5458 5317
imp 5457 5459
imp 2624 5460
+ 3960 3662
= 5462 8
+ 3965 3666
= 5464 2642
imp 5463 5465
imp 2624 5466
all 5467
+ 3974 3673
= 5469 8
+ 3980 3677
= 5471 348
imp 5470 5472
imp 2647 5473
all 5474
all 5475
spec 4000 3646 4001
spec 5476 1 5477
spec 5468 5308 5478
spec 5461 0 5479
mp 2624 5480 2685
+ 3938 3459
= 5482 5307
+ 3947 3468
= 5484 5313
+ 4011 3707
= 5486 5352
imp 5485 5487
imp 2624 5488
+ 3959 3480
= 5490 8
+ 4019 3715
= 5492 2642
imp 5491 5493
imp 2624 5494
all 5495
+ 3973 3493
= 5497 8
+ 4028 3724
= 5499 348
imp 5498 5500
imp 2647 5501
all 5502
all 5503
spec 4045 3459 4046
spec 5504 1 5505
spec 5496 5307 5506
spec 5489 8 5507
mp 2624 5508 2685
+ 2635 2436
= 5510 2635
+ 2648 2451
= 5512 2648
+ 2652 2456
= 5514 5391
imp 5513 5515
imp 2507 5516
+ 2660 2465
= 5518 8
+ 2663 2468
= 5520 2444
imp 5519 5521
imp 2507 5522
all 5523
+ 3972 3309
= 5525 8
+ 4066 3587
= 5527 348
imp 5526 5528
imp 2519 5529
all 5530
all 5531
spec 4414 2436 4415
spec 5532 54 5533
spec 5524 2635 5534
spec 5517 20 5535
mp 2507 5536 2562
+ 2687 2508
= 5538 2687
imp 2422 5539
imp 2624 5540
= 5538 2642
imp 2693 5542
imp 2624 5543
all 5544
= 5538 348
imp 2693 5546
imp 2647 5547
all 5548
all 5549
+ 2687 2469
= 5551 348
imp 2704 5552
imp 2647 5553
all 5554
all 5555
all 5556
spec 2678 54 2679
spec 5557 1 5558
spec 5550 1 5559
spec 5545 54 5560
spec 5541 125 5561
mp 2624 5562 2685
mp 2422 5563 2504
mp 5511 5537 5564
mp 5483 5509 5565
mp 5455 5481 5566
= 2703 4100
imp 2729 5568
imp 4099 5569
= 3936 11
imp 3822 5571
imp 2728 5572
all 5573
spec 2738 20 2739
spec 5574 3940 5575
spec 5570 3647 5576
mp 4097 5577 4138
mp 3814 5578 3932
subst 5452 5453 5309 5567 5579
spec 923 20 1178
subst 2575 2615 5309 5580 5581
mp 5440 5451 5582
subst 5306 5310 5200 5439 5583
mp 5282 5305 5584
mp 3815 5585 3881
subst 5198 5201 3268 5281 5586
refl 5187
law 5588
subst 5197 5187 3268 5587 5589
= 5188 3268
= 5130 4277
= 5195 4279
imp 2885 5593
imp 5592 5594
= 5152 8
+ 5152 1
= 5597 11
imp 2885 5598
imp 5596 5599
all 5600
= 5173 8
+ 5173 20
= 5603 11
imp 613 5604
imp 5602 5605
all 5606
all 5607
spec 921 5188 1178
spec 5608 1 5609
spec 5601 3268 5610
spec 5595 4238 5611
= 5130 0
+ 54 5137
+ 54 5129
= 5615 0
= 5137 4306
= 5129 0
= 5615 4100
imp 5618 5619
imp 4099 5620
= 5151 0
+ 54 5151
= 5623 11
imp 5622 5624
imp 2728 5625
all 5626
spec 2738 5137 2739
spec 5627 3940 5628
spec 5621 4306 5629
mp 4097 5630 4138
+ 58 3460
+ 5632 3943
+ 3460 3942
= 5634 4305
+ 3469 3950
= 5636 4311
+ 58 3469
+ 5638 3954
= 5639 4314
imp 5637 5640
imp 2422 5641
+ 3481 3962
= 5643 8
+ 58 3481
+ 5645 3966
= 5646 2444
imp 5644 5647
imp 2422 5648
all 5649
+ 3494 3977
= 5651 8
+ 58 3494
+ 5653 3981
= 5654 348
imp 5652 5655
imp 2449 5656
all 5657
all 5658
+ 58 3510
+ 5660 2469
= 5661 348
imp 3512 5662
imp 2449 5663
all 5664
all 5665
all 5666
spec 2485 3460 2498
spec 5667 3942 5668
spec 5659 54 5669
spec 5650 4305 5670
spec 5642 0 5671
mp 2422 5672 2504
+ 3459 3941
= 5674 4304
+ 3468 3949
= 5676 4310
+ 3531 4012
= 5678 4357
imp 5677 5679
imp 2422 5680
+ 3480 3961
= 5682 8
+ 3539 4020
= 5684 2444
imp 5683 5685
imp 2422 5686
all 5687
+ 3493 3976
= 5689 8
+ 3548 4029
= 5691 348
imp 5690 5692
imp 2449 5693
all 5694
all 5695
spec 3565 3941 3566
spec 5696 54 5697
spec 5688 4304 5698
spec 5681 8 5699
mp 2422 5700 2504
+ 2456 2653
= 5702 2924
imp 4816 5703
imp 2422 5704
+ 2468 2987
= 5706 2444
imp 4822 5707
imp 2422 5708
all 5709
+ 3587 4067
= 5711 348
imp 4829 5712
imp 2449 5713
all 5714
all 5715
spec 3604 2636 3605
spec 5716 54 5717
spec 5710 2636 5718
spec 5705 20 5719
mp 2422 5720 2504
mp 4814 5721 4867
mp 5675 5701 5722
mp 5635 5673 5723
= 5136 5632
+ 2409 3469
= 5128 5726
+ 5726 0
= 5129 5728
imp 3822 5729
imp 5727 5730
= 5150 8
= 5151 11
imp 4104 5733
imp 5732 5734
all 5735
= 5171 8
+ 5171 20
= 5738 11
imp 613 5739
imp 5737 5740
all 5741
all 5742
spec 921 5136 1178
spec 5743 125 5744
spec 5736 5632 5745
spec 5731 3943 5746
= 5128 0
+ 3461 3274
+ 3460 3273
= 5750 3460
+ 3469 3281
= 5752 3469
+ 3474 3285
= 5754 5638
imp 5753 5755
imp 2507 5756
+ 3481 3294
= 5758 8
+ 3486 3298
= 5760 2444
imp 5759 5761
imp 2507 5762
all 5763
+ 3494 3311
= 5765 8
+ 3499 3315
= 5767 348
imp 5766 5768
imp 2519 5769
all 5770
all 5771
+ 3513 2527
= 5773 348
imp 3512 5774
imp 2519 5775
all 5776
all 5777
all 5778
spec 2543 3460 2556
spec 5779 3273 5780
spec 5772 54 5781
spec 5764 3460 5782
spec 5757 0 5783
mp 2507 5784 2562
+ 3459 3272
= 5786 3459
+ 3468 3280
= 5788 3468
+ 3531 3347
= 5790 3531
imp 5789 5791
imp 2422 5792
+ 3480 3293
= 5794 8
+ 3539 3355
= 5796 2444
imp 5795 5797
imp 2422 5798
all 5799
+ 3493 3310
= 5801 8
+ 3548 3364
= 5803 348
imp 5802 5804
imp 2449 5805
all 5806
all 5807
spec 3565 3272 3566
spec 5808 54 5809
spec 5800 3459 5810
spec 5793 8 5811
mp 2422 5812 2504
+ 2456 2828
= 5814 2456
imp 3750 5815
imp 2422 5816
+ 2468 3394
= 5818 2444
imp 3756 5819
imp 2422 5820
all 5821
+ 3587 3403
= 5823 348
imp 3763 5824
imp 2449 5825
all 5826
all 5827
spec 3604 2436 3605
spec 5828 54 5829
spec 5822 2436 5830
spec 5817 20 5831
mp 2422 5832 2504
mp 3748 5833 3810
mp 5787 5813 5834
mp 5751 5785 5835
= 5128 3622
imp 117 5837
imp 3620 5838
= 5150 11
imp 613 5840
imp 3626 5841
all 5842
spec 3638 0 3639
spec 5843 3461 5844
spec 5839 3274 5845
mp 3618 5846 3934
mp 3432 5847 4232
subst 5748 5749 5632 5836 5848
mp 5725 5747 5849
mp 4096 5850 4195
subst 5618 5633 4306 5724 5851
mp 5617 5631 5852
subst 5616 4307 3268 4423 5853
spec 923 5137 1178
subst 5613 5614 3268 5854 5855
mp 5591 5612 5856
mp 4275 5857 4913
subst 5196 4239 3268 4274 5858
subst 5196 3268 5187 5590 5859
mp 5193 5194 5860
intro 5861
mp 5149 5191 5862
+ 5139 0
= 5864 5128
imp 5865 92
all 5866
imp 5867 92
+ 5154 0
= 5869 5150
imp 5870 92
all 5871
imp 5872 92
+ 5150 8
= 5160 5874
imp 5875 92
all 5876
imp 5877 92
imp 134 5878
imp 5873 5879
+ 5294 0
= 5881 5171
imp 5882 92
all 5883
imp 5884 92
+ 5296 0
+ 5171 8
= 5886 5887
imp 5888 92
all 5889
imp 5890 92
imp 121 5891
imp 5885 5892
all 5893
+ 140 1071
+ 5895 3126
+ 5896 0
= 5897 125
imp 5898 92
all 5899
imp 5900 92
+ 5896 20
+ 5902 0
= 5903 148
imp 5904 92
all 5905
imp 5906 92
imp 121 5907
imp 5901 5908
all 5909
all 5910
spec 157 5186 1178
spec 5911 5136 5912
spec 5894 8 5913
spec 5880 125 5914
+ 3190 0
= 5916 3203
imp 5917 92
all 5918
imp 5919 92
+ 3215 0
= 5921 3220
imp 5922 92
all 5923
imp 5924 92
= 571 8
imp 5926 92
all 5927
imp 5928 92
+ 3220 8
= 5869 5930
imp 5931 92
all 5932
imp 5933 92
imp 5929 5934
imp 5925 5935
+ 3238 0
= 5937 3445
imp 5938 92
all 5939
imp 5940 92
+ 4724 0
+ 3445 8
= 5942 5943
imp 5944 92
all 5945
imp 5946 92
imp 121 5947
imp 5941 5948
all 5949
+ 5895 0
= 5951 125
imp 5952 92
all 5953
imp 5954 92
+ 5895 20
+ 5956 0
= 5957 148
imp 5958 92
all 5959
imp 5960 92
imp 121 5961
imp 5955 5962
all 5963
all 5964
spec 157 3199 1178
spec 5965 3254 5966
spec 5950 181 5967
spec 5936 0 5968
= 1023 8
imp 5970 92
all 5971
imp 5972 92
= 5921 148
imp 5974 92
all 5975
imp 5976 92
imp 5973 5977
imp 690 5978
spec 3091 125 3093
spec 5979 20 5980
spec 123 0 1178
spec 122 8 5982
mp 3154 5983 1178
mp 217 5981 5984
= 125 20
imp 3822 5973
spec 123 125 1178
spec 5987 20 5988
refl 20
law 5990
subst 313 20 125 1178 5991
mp 5986 5989 5992
mp 145 5985 5993
mp 5920 5969 5994
mp 2320 5995 1178
mp 5868 5915 5996
mp 5122 5997 1178
mp 5145 5863 5998
mp 5135 5138 5999
intro 6000
mp 5123 5127 6001
intro 6002
intro 6003
intro 6004
gen 6005
gen 6006
gen 6007
gen 6008
spec 5118 8 6009
spec 5112 319 6010
spec 5107 20 6011
spec 5103 472 6012
mp 1022 6013 1178
mp 406 6014 1178
mp 2334 6015 1178
mp 2315 5100 6016
intro 6017
= 3146 1359
imp 6019 92
all 6020
imp 6021 92
imp 121 6022
imp 343 6023
imp 3118 6024
= 3127 1071
imp 6026 92
all 6027
imp 6028 92
s 1809
+ 6030 0
= 6031 1465
imp 6032 92
all 6033
imp 6034 92
imp 121 6035
imp 343 6036
imp 6029 6037
all 6038
+ 4952 0
= 6040 125
imp 6041 92
all 6042
imp 6043 92
* 1071 20
s 6045
+ 6046 0
= 6047 161
imp 6048 92
all 6049
imp 6050 92
imp 121 6051
imp 343 6052
imp 6044 6053
all 6054
all 6055
spec 979 125 1178
spec 6056 140 6057
spec 6039 0 6058
spec 6025 0 6059
mp 2338 6060 1178
mp 267 6061 1178
spec 110 0 1178
mp 110 6062 6063
mp 2334 6018 6064
intro 6065
mp 5091 5094 6066
intro 6067
mp 1029 5090 6068
intro 6069
intro 6070
intro 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
gen 6077
mp 1040 2311 6078
intro 6079
intro 6080
spec 859 0 1178
* 140 54
= 1919 6083
imp 6084 92
all 6085
imp 6086 92
imp 650 92
= 140 1
imp 6089 92
= 1776 437
imp 6091 92
all 6092
imp 6093 92
imp 6094 432
imp 6090 6095
= 436 1
imp 6097 92
* 1809 0
= 6099 1359
imp 6100 92
all 6101
imp 6102 92
imp 6103 432
imp 6098 6104
all 6105
spec 718 125 1178
spec 6106 0 6107
spec 6096 54 6108
= 1 125
imp 2885 92
imp 267 6111
spec 202 1 1178
spec 6112 125 6113
mp 656 6114 1178
= 0 140
refl 125
law 6117
subst 6116 125 1 1178 6118
mp 6110 6115 6119
intro 6120
mp 6088 6109 6121
= 1776 8
imp 6123 92
all 6124
imp 6125 92
* 125 54
= 0 6083
spec 56 125 1178
refl 6127
law 6130
subst 6128 6127 125 6129 6131
= 1919 436
imp 6133 92
all 6134
imp 6135 92
= 1919 728
imp 6137 92
all 6138
imp 6139 92
imp 732 510
imp 1079 6141
= 472 436
imp 6143 92
all 6144
imp 6145 92
all 6142
imp 6147 92
imp 6146 6148
= 472 728
imp 6150 92
all 6151
imp 6152 92
imp 6149 92
imp 6154 92
imp 6153 6155
mp 6154 1178 1178
intro 6157
intro 6158
mp 6156 1178 6159
intro 6160
dne 6161
mp 6147 1178 1178
intro 6163
intro 6164
mp 6149 6162 6165
intro 6166
dne 6167
spec 6142 319 6168
imp 432 6094
imp 432 6103
all 6171
spec 712 125 1178
spec 6172 0 6173
spec 6170 20 6174
mp 371 6175 1178
subst 6126 539 436 1178 6176
mp 6140 6169 6177
spec 6170 8 6174
mp 252 6179 1178
subst 6126 161 140 1178 6180
mp 6136 6178 6181
subst 6126 125 6127 6132 6182
mp 6087 6122 6183
mp 779 6082 6184
intro 6185
intro 6186
gen 6187
intro 6188
intro 6189
intro 6190
intro 6191
gen 6192
gen 6193
gen 6194
gen 6195
gen 6196
mp 1021 6081 6197
intro 6198
imp 1000 768
imp 806 6200
all 6201
imp 984 768
imp 252 6203
all 6204
imp 986 6205
spec 836 62 1178
spec 6206 539 6207
imp 252 6200
all 6209
imp 371 6200
all 6211
= 62 1114
imp 6213 92
all 6214
imp 6215 92
imp 6216 769
all 6217
imp 771 6218
imp 995 6219
all 6220
spec 990 8 1178
spec 6221 0 6222
spec 988 539 6223
imp 1000 800
all 6225
imp 1188 768
imp 252 6227
all 6228
imp 2272 6229
spec 836 539 1178
spec 6230 8 6231
imp 995 2272
imp 1184 6233
* 1071 125
= 62 6235
imp 6236 92
all 6237
imp 6238 92
imp 6239 769
all 6240
imp 771 6241
imp 1205 6242
all 6243
spec 990 125 1178
spec 6244 20 6245
spec 6234 8 6246
mp 862 6247 1178
mp 993 6248 1178
mp 6226 6232 6249
mp 6212 6224 6250
imp 1000 769
all 6252
spec 6230 0 6231
spec 6234 0 6246
mp 995 6255 1178
mp 829 6256 1178
mp 6253 6254 6257
mp 6210 6251 6258
mp 6202 6208 6259
intro 6260
intro 6261
intro 6262
intro 6263
gen 6264
gen 6265
gen 6266
gen 6267
mp 1011 6199 6268
intro 6269
spec 992 0 1178
imp 984 371
imp 371 984
imp 6273 92
imp 6272 6274
imp 510 768
imp 252 6276
all 6277
imp 732 768
imp 252 6279
all 6280
imp 1000 375
imp 375 1000
imp 6283 92
imp 6282 6284
imp 6285 92
imp 6281 6286
imp 1079 768
imp 252 6288
all 6289
= 62 1809
imp 6291 92
all 6292
imp 6293 92
imp 6294 252
imp 252 6294
imp 6296 92
imp 6295 6297
imp 6298 92
imp 6290 6299
all 6300
spec 826 125 1178
spec 6301 20 6302
spec 6287 0 6303
imp 371 6276
all 6305
imp 829 771
imp 877 6307
spec 833 0 1178
spec 832 8 6309
spec 6308 125 6310
mp 252 6311 1178
imp 1184 6281
spec 836 125 1178
spec 6313 8 6314
mp 862 6315 1178
mp 6306 6312 6316
mp 6278 6304 6317
mp 6272 1178 1178
intro 6319
intro 6320
mp 6275 6318 6321
intro 6322
dne 6323
mp 984 6324 1178
mp 371 6271 6325
mp 252 6326 1178
intro 6327
intro 6328
gen 6329
intro 6330
intro 6331
gen 6332
gen 6333
gen 6334
mp 991 6270 6335
intro 6336
* 570 20
+ 6338 0
= 6339 161
imp 6340 92
all 6341
imp 6342 92
= 969 6338
imp 6344 92
all 6345
imp 6346 92
s 1114
+ 6348 0
* 572 125
= 6349 6350
imp 6351 92
all 6352
imp 6353 92
+ 6350 0
= 6355 8
imp 6356 92
all 6357
imp 6358 92
= 6349 8
imp 6360 92
all 6361
imp 6362 92
imp 6359 6363
imp 6354 6364
s 1290
+ 6366 0
= 6367 20
imp 6368 92
all 6369
imp 6370 92
= 6367 8
imp 6372 92
all 6373
imp 6374 92
imp 121 6375
imp 6371 6376
all 6377
* 275 8
spec 138 950 1178
spec 6378 6379 6380
spec 6365 73 6381
+ 159 54
+ 6383 0
= 6384 6338
imp 6385 92
all 6386
imp 6387 92
= 969 6383
imp 6389 92
all 6390
imp 6391 92
+ 1114 54
= 6349 6393
imp 6394 92
all 6395
imp 6396 92
+ 6393 0
= 6398 8
imp 6399 92
all 6400
imp 6401 92
imp 6402 6363
imp 6397 6403
+ 161 54
spec 6378 6405 6380
spec 6404 6379 6406
= 950 6405
= 968 0
imp 6409 6363
spec 123 950 1178
spec 6410 6405 6411
+ 54 894
= 0 6383
= 6383 0
+ 894 54
+ 747 0
+ 0 747
= 6417 6418
spec 18 894 1178
spec 6419 54 6420
+ 0 54
= 6383 6422
spec 1929 8 1930
refl 6405
law 6425
subst 6423 161 894 6424 6426
subst 6415 6416 6413 6421 6427
subst 6414 6405 6413 6428 6426
s 894
+ 747 54
= 0 6431
= 6431 0
+ 894 1
s 6434
+ 747 1
s 6436
= 6437 206
add0 894
law 6439
refl 6435
law 6441
subst 6438 6434 894 6440 6442
addS 894 1
law 6444
subst 6433 6435 6430 6443 6445
refl 6416
law 6447
subst 6432 6416 6430 6446 6448
= 968 206
refl 950
law 6451
subst 6450 161 894 6424 6452
subst 6409 6430 6416 6449 6453
subst 6409 6416 6413 6421 6454
subst 6409 6413 6405 6429 6455
mp 6408 6412 6456
mp 6392 6407 6457
+ 159 20
+ 6459 0
= 6460 6338
imp 6461 92
all 6462
imp 6463 92
= 6384 6459
imp 6465 92
all 6466
imp 6467 92
+ 1114 125
= 6398 6469
imp 6470 92
all 6471
imp 6472 92
+ 6469 0
= 6474 8
imp 6475 92
all 6476
imp 6477 92
imp 6478 6402
imp 6473 6479
+ 1290 54
+ 6481 0
= 6482 20
imp 6483 92
all 6484
imp 6485 92
= 6482 8
imp 6487 92
all 6488
imp 6489 92
imp 121 6490
imp 6486 6491
all 6492
+ 161 8
spec 138 6405 1178
spec 6493 6494 6495
spec 6480 6379 6496
= 160 159
imp 6498 92
all 6499
imp 6500 92
+ 1114 0
= 6502 1114
imp 6503 92
all 6504
imp 6505 92
+ 1114 8
= 6398 6507
imp 6508 92
all 6509
imp 6510 92
imp 267 6511
imp 6506 6512
+ 1290 0
= 6514 1290
imp 6515 92
all 6516
imp 6517 92
+ 1290 20
+ 6519 0
+ 1290 8
= 6520 6521
imp 6522 92
all 6523
imp 6524 92
imp 121 6525
imp 6518 6526
all 6527
* 1071 436
+ 6529 0
= 6530 125
imp 6531 92
all 6532
imp 6533 92
+ 6529 20
+ 6535 0
= 6536 148
imp 6537 92
all 6538
imp 6539 92
imp 121 6540
imp 6534 6541
all 6542
all 6543
spec 157 161 1178
spec 6544 161 6545
spec 6528 54 6546
spec 6513 8 6547
spec 110 161 1178
mp 6501 6548 6549
mp 343 6550 1178
mp 6468 6497 6551
= 6494 6379
= 6459 0
imp 6554 6478
spec 123 6494 1178
spec 6555 6379 6556
+ 8 894
= 0 6338
= 6338 0
* 2703 8
* 3936 20
= 6562 0
+ 2409 161
+ 2424 159
= 6565 0
+ 8 161
+ 20 159
= 6568 28
refl 6567
law 6570
subst 6569 161 894 6424 6571
+ 0 159
= 6565 6573
refl 6564
law 6575
subst 6574 2409 8 2779 6576
subst 6566 6567 6558 6572 6577
* 3936 0
+ 58 472
= 6579 6580
* 2614 0
+ 58 62
= 6582 6583
all 6584
spec 83 54 1178
spec 6585 125 6586
spec 6581 8 6587
subst 6563 6564 6558 6578 6588
= 6338 1679
+ 125 54
+ 0 140
= 141 6592
spec 18 125 1178
spec 6593 54 6594
+ 140 54
= 0 6596
= 6596 0
s 4156
+ 140 1
s 6600
= 6601 206
refl 6599
law 6603
subst 6602 4156 125 4158 6604
addS 125 1
law 6606
subst 6598 6599 275 6605 6607
refl 6591
law 6609
subst 6597 6591 275 6608 6610
subst 3621 6591 2703 6595 6611
refl 6379
law 6613
subst 6590 275 2703 6612 6614
subst 6560 6561 6558 6589 6615
subst 6559 6379 6558 6616 6614
+ 894 8
spec 6419 8 6420
= 6459 45
refl 6494
law 6621
subst 6620 161 894 6424 6622
subst 6554 6618 6558 6619 6623
subst 6554 6558 6379 6617 6624
mp 6553 6557 6625
mp 6464 6552 6626
mp 6388 6458 6627
mp 6347 6382 6628
= 2343 140
imp 6630 92
all 6631
imp 6632 92
= 6355 470
imp 6634 92
all 6635
imp 6636 92
imp 134 6637
imp 6633 6638
= 3127 436
imp 6640 92
all 6641
imp 6642 92
* 3126 20
+ 6644 0
= 6645 437
imp 6646 92
all 6647
imp 6648 92
imp 121 6649
imp 6643 6650
all 6651
* 4952 20
+ 6653 0
= 6654 161
imp 6655 92
all 6656
imp 6657 92
imp 121 6658
imp 6044 6659
all 6660
all 6661
spec 170 275 1178
spec 6662 20 6663
spec 6652 8 6664
spec 6639 0 6665
mp 967 6666 1178
mp 121 6667 1178
mp 6343 6629 6668
intro 6669
intro 6670
intro 6671
gen 6672
gen 6673
gen 6674
gen 6675
mp 980 6337 6676
intro 6677
imp 690 92
spec 5125 20 5126
= 951 161
imp 6681 92
all 6682
imp 6683 92
spec 194 73 1178
= 298 161
imp 6686 92
all 6687
imp 6688 92
= 969 539
imp 6690 92
all 6691
imp 6692 92
= 540 8
imp 6694 92
all 6695
imp 6696 92
= 969 8
imp 6698 92
all 6699
imp 6700 92
imp 6697 6701
imp 6693 6702
= 6349 20
imp 6704 92
all 6705
imp 6706 92
imp 121 6363
imp 6707 6708
all 6709
s 73
spec 138 6711 1178
spec 6710 62 6712
spec 6703 73 6713
mp 955 6714 1178
= 540 470
imp 6716 92
all 6717
imp 6718 92
imp 121 6719
imp 3082 6720
= 141 436
imp 6722 92
all 6723
imp 6724 92
= 160 437
imp 6726 92
all 6727
imp 6728 92
imp 121 6729
imp 6725 6730
all 6731
+ 1306 0
= 6733 161
imp 6734 92
all 6735
imp 6736 92
imp 121 6737
imp 5036 6738
all 6739
all 6740
spec 170 8 1178
spec 6741 20 6742
spec 6732 0 6743
spec 6721 0 6744
mp 690 6745 1178
mp 110 6746 6063
mp 6689 6715 6747
mp 6684 6685 6748
intro 6749
mp 6679 6680 6750
intro 6751
gen 6752
gen 6753
gen 6754
mp 963 6678 6755
intro 6756
+ 1465 436
+ 1359 140
+ 6758 6759
= 6760 0
* 932 0
+ 6762 934
+ 1071 728
* 6764 8
+ 436 140
+ 6765 6766
= 6767 0
+ 73 934
+ 161 6766
+ 161 0
= 6770 6771
refl 6769
law 6773
subst 6772 934 8 1178 6774
+ 67 6766
= 6767 6776
refl 6763
law 6778
subst 6777 932 20 1178 6779
subst 6768 6769 348 6775 6780
+ 1292 3220
+ 1308 6782
= 0 6767
+ 1308 1292
+ 6785 3220
* 8 1071
+ 1566 6787
+ 6788 0
+ 6787 0
+ 1566 6790
= 6789 6791
* 20 1071
+ 6793 8
+ 6794 0
+ 6793 11
= 6795 6796
all 6797
spec 26 1308 1178
spec 6798 1292 6799
spec 6792 3220 6800
+ 6785 934
+ 6788 6766
= 6803 6789
+ 0 436
= 1023 6805
spec 18 140 1178
spec 6806 125 6807
refl 6802
law 6809
subst 6804 934 3220 6808 6810
+ 0 6766
= 6767 6812
= 6765 0
* 4951 0
+ 728 1071
* 6816 8
= 6817 0
+ 439 936
+ 1359 1465
= 6820 0
+ 1308 936
+ 1566 1465
+ 1566 0
= 6823 6824
* 0 1071
= 1271 6826
spec 69 728 1178
spec 6827 0 6828
refl 6822
law 6830
subst 6825 936 1292 6829 6831
+ 0 1465
= 6820 6833
refl 6819
law 6835
subst 6834 439 1308 1569 6836
subst 6821 6822 6785 6832 6837
* 6816 0
+ 936 1271
= 6839 6840
+ 1071 8
* 6842 0
+ 1271 62
= 6843 6844
all 6845
spec 83 436 1178
spec 6846 728 6847
spec 6841 0 6848
subst 6818 6819 6785 6838 6849
= 6765 67
+ 1071 0
+ 0 1071
= 6852 6853
spec 18 728 1178
spec 6854 436 6855
refl 6762
law 6857
subst 6851 932 4951 6856 6858
subst 6814 6815 6785 6850 6859
subst 6813 6762 6785 6860 6779
subst 6768 6802 6786 6811 6861
subst 6768 6786 6783 6801 6862
subst 6784 6763 6783 6863 6779
+ 1292 140
+ 1308 125
+ 6865 6866
+ 6787 436
+ 1566 140
+ 6868 6869
= 6870 0
+ 1308 3220
+ 1292 6872
+ 6787 6824
= 6874 6791
* 20 1059
+ 6876 11
+ 6876 0
+ 8 6878
= 6877 6879
all 6880
spec 37 1292 1178
spec 6881 1308 6882
spec 6875 3220 6883
+ 140 6866
+ 1292 6885
+ 436 6869
+ 6787 6887
= 6888 6790
= 6887 0
+ 1308 934
+ 1566 6766
= 6892 6824
refl 6891
law 6894
subst 6893 934 3220 6808 6895
+ 436 6824
+ 1566 1023
= 6897 6898
+ 728 11
+ 728 0
+ 8 6901
= 6900 6902
all 6903
spec 37 140 1178
spec 6904 1308 6905
spec 6899 125 6906
subst 6890 6891 6872 6896 6907
refl 6886
law 6909
subst 6889 6885 6872 6908 6910
+ 6868 0
+ 6787 1023
= 6912 6913
+ 6876 8
+ 6915 0
= 6916 6877
all 6917
spec 26 1292 1178
spec 6918 140 6919
spec 6914 6866 6920
subst 6871 6886 6873 6911 6921
subst 6871 6873 6783 6884 6922
+ 6865 938
+ 6868 6759
= 6925 6912
= 6759 6592
refl 938
law 6928
subst 6927 439 1308 1569 6929
refl 6924
law 6931
subst 6926 938 6866 6930 6932
+ 0 6759
= 6760 6934
= 6758 6805
refl 937
law 6937
subst 6936 936 1292 6829 6938
refl 939
law 6940
subst 6935 937 6865 6939 6941
subst 6761 6924 6867 6933 6942
subst 6761 6867 6783 6923 6943
subst 6761 6783 6763 6864 6944
subst 6761 6763 348 6781 6945
intro 6946
intro 6947
gen 6948
gen 6949
gen 6950
gen 6951
gen 6952
gen 6953
gen 6954
mp 949 6757 6955
intro 6956
+ 2435 8
= 0 6958
= 6958 0
spec 6 0 1178
= 6958 16
refl 926
law 6963
subst 6962 925 1 3855 6964
subst 6960 5 0 6961 6965
subst 6959 926 0 6966 6964
subst 613 0 926 6967 1178
intro 6968
gen 6969
gen 6970
gen 6971
mp 931 6957 6972
intro 6973
= 9 0
spec 18 0 1178
spec 17 54 6976
+ 8 54
= 0 6978
= 6978 0
s 2
s 2775
= 6982 206
refl 6981
law 6984
subst 6983 2 0 2587 6985
addS 0 1
law 6987
subst 6980 6981 206 6986 6988
refl 6422
law 6990
subst 6979 6422 206 6989 6991
subst 6975 6422 263 6977 6992
gen 6993
mp 924 6974 6994
intro 6995
= 934 0
= 3203 28
refl 3254
law 6999
subst 6998 20 0 1178 7000
= 934 3199
refl 915
law 7003
subst 7002 125 8 1178 7004
subst 6997 3254 11 7001 7005
intro 7006
intro 7007
gen 7008
gen 7009
gen 7010
gen 7011
mp 922 6996 7012
intro 7013
imp 217 92
spec 567 8 3188
mp 7015 7016 1178
mp 199 1178 7017
intro 7018
dne 7019
intro 7020
gen 7021
gen 7022
mp 914 7014 7023
intro 7024
* 752 0
= 7026 72
imp 7027 92
all 7028
imp 7029 92
imp 409 7030
spec 712 0 1178
spec 711 8 7032
spec 7031 125 7033
mp 873 1178 1178
intro 7035
intro 7036
mp 885 1178 7037
intro 7038
dne 7039
mp 873 7034 7040
mp 893 1178 7041
spec 7031 20 7033
mp 883 1178 1178
intro 7044
intro 7045
mp 885 1178 7046
intro 7047
dne 7048
mp 877 1178 1178
intro 7050
intro 7051
mp 882 7049 7052
intro 7053
dne 7054
mp 877 7043 7055
mp 898 1178 7056
imp 6156 92
= 62 1959
imp 7059 92
all 7060
imp 7061 92
= 62 1285
imp 7063 92
all 7064
imp 7065 92
= 62 1915
imp 7067 92
all 7068
imp 7069 92
imp 7066 7070
imp 7062 7071
imp 7058 7072
= 439 1071
imp 7074 92
all 7075
imp 7076 92
imp 1118 92
all 7078
imp 7079 92
imp 1079 732
imp 1063 7081
all 7082
imp 7083 92
imp 7080 7084
imp 7085 92
imp 7086 92
imp 7077 7087
imp 7088 92
= 62 6793
imp 7090 92
all 7091
imp 7092 92
= 62 1757
imp 7094 92
all 7095
imp 7096 92
imp 7097 746
imp 7093 7098
imp 7089 7099
all 7100
= 319 1059
imp 7102 92
all 7103
imp 7104 92
= 319 1071
imp 7106 92
all 7107
imp 7108 92
imp 1063 375
imp 1050 7110
all 7111
imp 7112 92
imp 7109 7113
imp 7114 92
imp 7115 92
imp 7105 7116
imp 7117 92
= 62 6876
imp 7119 92
all 7120
imp 7121 92
imp 7093 756
imp 7122 7123
imp 7118 7124
all 7125
all 7126
imp 1058 733
all 7128
imp 7129 92
imp 727 7130
imp 7131 92
imp 7132 92
imp 1529 7133
imp 7134 92
* 20 1046
= 62 7136
imp 7137 92
all 7138
imp 7139 92
imp 7140 757
imp 7135 7141
all 7142
all 7143
all 7144
spec 763 140 1178
spec 7145 125 7146
spec 7127 20 7147
spec 7101 8 7148
spec 7073 0 7149
mp 741 7150 1178
mp 746 7151 1178
mp 751 7152 1178
intro 7153
intro 7154
gen 7155
mp 899 7057 7156
intro 7157
mp 902 7042 7158
intro 7159
intro 7160
gen 7161
gen 7162
gen 7163
gen 7164
mp 910 7025 7165
intro 7166
spec 861 0 1178
= 439 140
imp 7169 92
all 7170
imp 7171 92
= 73 728
imp 7173 92
all 7174
imp 7175 92
= 936 8
imp 7177 92
all 7178
imp 7179 92
imp 7180 432
imp 7176 7181
spec 703 0 1178
spec 702 140 7183
spec 7182 125 7184
mp 510 7185 1178
mp 7172 7186 1178
mp 375 7168 7187
= 472 8
imp 7189 92
all 7190
imp 7191 92
imp 7192 432
imp 873 7193
spec 702 20 7183
spec 7194 8 7195
mp 371 7196 1178
mp 401 7197 1178
mp 252 7188 7198
intro 7199
intro 7200
gen 7201
intro 7202
intro 7203
intro 7204
gen 7205
gen 7206
gen 7207
gen 7208
mp 869 7167 7209
intro 7210
spec 857 0 1178
spec 856 54 7212
mp 779 7213 1178
spec 100 0 1178
mp 100 7214 7215
intro 7216
gen 7217
mp 860 7211 7218
intro 7219
imp 337 92
imp 2325 613
imp 134 7222
spec 227 8 1178
spec 7223 0 7224
imp 205 134
imp 409 7226
spec 847 8 1178
spec 7227 0 7228
mp 432 7229 1178
mp 205 7230 1178
mp 121 7225 7231
spec 847 0 1178
spec 846 8 7233
mp 252 7234 1178
mp 7221 7235 1178
mp 217 7232 7236
mp 117 1178 7237
intro 7238
refl 8
law 7240
subst 338 8 1 1178 7241
subst 117 1 8 7242 1178
intro 7243
= 51 20
imp 7245 92
all 7246
imp 7247 92
spec 853 8 1178
subst 371 0 1 1178 1178
mp 7248 7249 7250
mp 337 7244 7251
subst 3154 0 8 7252 5055
mp 117 1178 7253
intro 7254
mp 205 7239 7255
intro 7256
dne 7257
mp 117 1178 7258
intro 7259
subst 3154 0 1 1178 5055
subst 613 1 0 7261 1178
intro 7262
spec 853 0 1178
subst 252 8 1 1178 1178
mp 852 7264 7265
mp 204 7263 7266
mp 117 1178 7267
intro 7268
mp 7221 7260 7269
intro 7270
dne 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 858 7220 7276
intro 7277
= 0 2414
refl 51
law 7280
subst 7279 51 8 1178 7281
subst 613 51 1 2789 7282
mp 337 1178 7283
intro 7284
gen 7285
mp 851 1178 7286
intro 7287
dne 7288
intro 7289
gen 7290
mp 854 7278 7291
intro 7292
= 6771 20
imp 7294 92
all 7295
imp 7296 92
= 126 161
imp 7298 92
all 7299
imp 7300 92
= 141 159
imp 7302 92
all 7303
imp 7304 92
= 160 8
imp 7306 92
all 7307
imp 7308 92
imp 7309 5026
imp 7305 7310
= 1023 20
imp 7312 92
all 7313
imp 7314 92
imp 121 5973
imp 7315 7316
all 7317
spec 138 20 1178
spec 7318 73 7319
spec 7311 8 7320
= 141 470
imp 7322 92
all 7323
imp 7324 92
imp 267 7325
spec 843 20 1178
spec 7326 0 7327
imp 6111 267
imp 115 7329
spec 223 1 1178
spec 7330 0 7331
spec 115 0 1178
mp 115 7332 7333
subst 204 1 0 1178 3064
mp 204 1178 7335
intro 7336
mp 6111 7334 7337
mp 267 7328 7338
mp 7301 7321 7339
= 161 0
imp 7341 7309
spec 123 73 1178
spec 7342 8 7343
mp 429 7344 1178
mp 7297 7340 7345
intro 7346
* 20 1
mul0 20
law 7349
= 161 319
refl 73
law 7352
subst 7351 0 1 1178 7353
subst 7341 7348 1 7350 7354
= 0 161
subst 7356 73 8 1178 7353
subst 613 73 1 7355 7357
mp 337 1178 7358
intro 7359
mp 205 7347 7360
mp 130 1178 7361
intro 7362
gen 7363
mp 431 1178 7364
intro 7365
dne 7366
intro 7367
intro 7368
gen 7369
gen 7370
mp 848 7293 7371
intro 7372
+ 2168 0
= 7374 72
imp 7375 92
all 7376
imp 7377 92
= 28 2168
imp 7379 92
all 7380
imp 7381 92
= 126 6127
imp 7383 92
all 7384
imp 7385 92
+ 6127 0
= 7387 8
imp 7388 92
all 7389
imp 7390 92
imp 7391 134
imp 7386 7392
= 141 20
imp 7394 92
all 7395
imp 7396 92
imp 121 5026
imp 7397 7398
all 7399
spec 138 8 1178
spec 7400 2146 7401
spec 7393 62 7402
= 8 2146
spec 5051 2146 5052
= 0 2168
spec 56 8 1178
refl 2146
law 7408
subst 7406 2146 8 7407 7409
mp 7404 7405 7410
mp 7382 7403 7411
= 28 20
imp 7413 92
all 7414
imp 7415 92
= 126 125
imp 7417 92
all 7418
imp 7419 92
= 7387 161
imp 7421 92
all 7422
imp 7423 92
imp 267 7424
imp 7420 7425
= 141 140
imp 7427 92
all 7428
imp 7429 92
= 160 470
imp 7431 92
all 7432
imp 7433 92
imp 121 7434
imp 7430 7435
all 7436
spec 6741 8 6742
spec 7437 54 7438
spec 7426 0 7439
spec 110 8 1178
mp 7416 7440 7441
mp 267 7442 1178
mp 7378 7412 7443
intro 7444
gen 7445
gen 7446
mp 844 7373 7447
intro 7448
mp 371 6271 1178
mp 252 7450 1178
intro 7451
intro 7452
gen 7453
intro 7454
gen 7455
gen 7456
mp 837 7449 7457
intro 7458
= 73 436
imp 7460 92
all 7461
imp 7462 92
= 439 8
imp 7464 92
all 7465
imp 7466 92
imp 7467 432
imp 7463 7468
spec 702 125 7183
spec 7469 20 7470
mp 375 7471 1178
mp 497 7472 1178
mp 371 6271 7473
mp 252 7474 1178
intro 7475
intro 7476
gen 7477
intro 7478
intro 7479
gen 7480
gen 7481
gen 7482
mp 834 7459 7483
intro 7484
imp 756 252
imp 252 756
imp 7487 92
imp 7486 7488
imp 7070 371
imp 371 7070
imp 7491 92
imp 7490 7492
imp 7493 92
imp 6278 7494
imp 1192 375
imp 375 1192
imp 7497 92
imp 7496 7498
imp 7499 92
imp 802 7500
all 7501
spec 814 8 1178
spec 7502 20 7503
spec 7495 0 7504
mp 818 7505 1178
mp 7486 1178 1178
intro 7507
intro 7508
mp 7489 7506 7509
intro 7510
dne 7511
* 0 125
= 319 7513
spec 69 20 1178
spec 7514 8 7515
subst 432 72 887 7516 1178
mp 756 7512 7517
intro 7518
mp 819 1178 7519
= 0 539
refl 72
law 7522
subst 7521 72 887 7516 7523
= 73 161
imp 7525 92
all 7526
imp 7527 92
imp 877 7528
spec 798 0 1178
spec 797 8 7530
spec 7529 20 7531
mp 252 7532 1178
subst 432 887 72 7524 7533
intro 7534
mp 820 7520 7535
intro 7536
intro 7537
gen 7538
gen 7539
gen 7540
mp 827 7485 7541
intro 7542
spec 56 20 1178
= 62 161
imp 7545 92
all 7546
imp 7547 92
imp 371 779
imp 252 7549
all 7550
imp 7551 92
imp 775 7552
imp 7553 92
imp 7554 92
imp 100 7555
imp 7556 92
= 58 125
imp 7558 92
all 7559
imp 7560 92
imp 375 779
imp 371 7562
all 7563
imp 7564 92
imp 7561 7565
imp 7566 92
imp 7567 92
imp 775 7568
imp 7569 92
= 62 6083
imp 7571 92
all 7572
imp 7573 92
imp 984 7574
imp 1192 7575
imp 7570 7576
= 58 140
imp 7578 92
all 7579
imp 7580 92
imp 510 779
imp 375 7582
all 7583
imp 7584 92
imp 7581 7585
imp 7586 92
imp 7587 92
imp 7561 7588
imp 7589 92
imp 751 2172
imp 756 7591
imp 7590 7592
all 7593
imp 732 375
imp 510 7595
all 7596
imp 7597 92
imp 723 7598
imp 7599 92
imp 7600 92
imp 727 7601
imp 7602 92
imp 746 756
imp 751 7604
imp 7603 7605
all 7606
all 7607
spec 763 0 1178
spec 762 8 7609
spec 7608 54 7610
spec 7594 20 7611
spec 7577 0 7612
spec 790 0 1178
spec 789 8 7614
mp 802 7615 1178
mp 7557 7613 7616
= 1679 73
spec 7546 20 1178
spec 7514 0 7515
subst 7356 73 1679 7620 7353
mp 7618 7619 7621
intro 7622
mp 7548 7617 7623
mp 806 7624 1178
subst 432 2168 20 7544 7625
intro 7626
mp 807 1178 7627
= 73 470
imp 7629 92
all 7630
imp 7631 92
imp 873 7632
spec 797 20 7530
spec 7633 8 7634
mp 371 7635 1178
intro 7636
mp 808 7628 7637
intro 7638
intro 7639
gen 7640
gen 7641
gen 7642
mp 815 7543 7643
intro 7644
= 472 539
imp 7646 92
all 7647
imp 7648 92
* 125 67
= 7650 72
spec 7647 67 1178
* 140 887
= 7653 0
* 319 8
* 470 20
= 7656 1679
refl 7655
law 7658
subst 7657 319 20 1178 7659
= 0 7656
spec 1939 0 1940
spec 1921 8 7662
subst 7661 7655 7650 7663 7659
subst 7654 7655 72 7660 7664
mp 7651 7652 7665
intro 7666
mp 7649 1178 7667
intro 7668
gen 7669
mp 400 1178 7670
intro 7671
dne 7672
intro 7673
gen 7674
gen 7675
gen 7676
mp 799 7645 7677
intro 7678
spec 100 8 1178
mp 775 1178 7680
mp 100 1178 7215
spec 766 0 1178
spec 765 54 7683
mp 768 7684 7451
intro 7685
intro 7686
gen 7687
mp 782 7682 7688
intro 7689
mp 785 7681 7690
intro 7691
intro 7692
gen 7693
gen 7694
mp 791 7679 7695
intro 7696
spec 95 8 1178
subst 409 8 0 1178 7698
intro 7699
gen 7700
gen 7701
mp 767 7697 7702
intro 7703
* 140 1071
= 62 7705
imp 7706 92
all 7707
imp 7708 92
= 62 1288
imp 7710 92
all 7711
imp 7712 92
imp 7713 252
imp 7709 7714
all 7715
imp 7716 92
imp 7066 7717
imp 7718 92
imp 7719 92
imp 7062 7720
imp 7721 92
imp 7722 92
all 7723
* 436 1059
= 62 7725
imp 7726 92
all 7727
imp 7728 92
imp 7729 376
all 7730
imp 7731 92
imp 252 7732
imp 7733 92
imp 7734 92
imp 7709 7735
imp 7736 92
imp 7737 92
all 7738
imp 7739 92
spec 698 889 1178
spec 7740 894 7741
= 73 1915
imp 7743 92
all 7744
imp 7745 92
= 319 1285
imp 7747 92
all 7748
imp 7749 92
= 319 1959
imp 7751 92
all 7752
imp 7753 92
mp 7719 1178 1178
intro 7755
intro 7756
mp 7721 1178 7757
intro 7758
dne 7759
mp 7716 1178 1178
intro 7761
intro 7762
mp 7718 7760 7763
intro 7764
dne 7765
spec 7715 20 7766
= 742 742
spec 7752 436 1178
refl 742
law 7770
mp 7768 7769 7771
intro 7772
mp 7754 7767 7773
= 747 747
spec 7748 140 1178
refl 747
law 7777
mp 7775 7776 7778
intro 7779
mp 7750 7774 7780
= 319 1601
imp 7782 92
all 7783
imp 7784 92
= 73 1601
imp 7786 92
all 7787
imp 7788 92
imp 409 7192
imp 497 7790
= 439 20
imp 7792 92
all 7793
imp 7794 92
imp 432 7467
imp 7795 7796
all 7797
spec 703 20 1178
spec 7798 8 7799
spec 7791 1915 7800
= 319 1288
imp 7802 92
all 7803
imp 7804 92
= 319 7705
imp 7806 92
all 7807
imp 7808 92
* 436 1071
= 62 7810
imp 7811 92
all 7812
imp 7813 92
imp 7814 371
imp 7729 7815
= 73 1288
imp 7817 92
all 7818
imp 7819 92
all 7816
imp 7821 92
imp 7820 7822
= 73 7705
imp 7824 92
all 7825
imp 7826 92
imp 7823 92
imp 7828 92
imp 7827 7829
mp 7828 1178 1178
intro 7831
intro 7832
mp 7830 1178 7833
intro 7834
dne 7835
mp 7821 1178 1178
intro 7837
intro 7838
mp 7823 7836 7839
intro 7840
dne 7841
spec 7816 20 7842
mp 7809 7843 1178
mp 7805 7844 1178
mp 401 7801 7845
= 62 1665
imp 7847 92
all 7848
imp 7849 92
spec 6170 140 6174
mp 7086 1178 1178
intro 7852
intro 7853
mp 7088 1178 7854
intro 7855
dne 7856
mp 7083 1178 1178
intro 7858
intro 7859
mp 7085 7857 7860
intro 7861
dne 7862
spec 7082 0 7863
= 1919 7705
imp 7865 92
all 7866
imp 7867 92
spec 6096 728 6108
mp 6088 7869 1178
= 0 470
refl 319
law 7872
subst 7871 319 8 1178 7873
mp 7827 1178 1178
intro 7875
intro 7876
mp 7830 1178 7877
intro 7878
dne 7879
subst 7729 8 319 7874 7880
mp 7868 7870 7881
mp 1079 7864 7882
= 1919 1288
imp 7884 92
all 7885
imp 7886 92
spec 6096 436 6108
mp 6088 7888 1178
mp 7820 1178 1178
intro 7890
intro 7891
mp 7823 7836 7892
intro 7893
dne 7894
subst 7814 8 319 7874 7895
mp 7887 7889 7896
mp 732 7883 7897
mp 510 7851 7898
subst 7850 319 8 1178 7899
mp 7789 7846 7900
mp 7785 1178 7901
intro 7902
gen 7903
mp 408 7781 7904
intro 7905
dne 7906
mp 7746 1178 7907
intro 7908
gen 7909
mp 7724 7742 7910
intro 7911
dne 7912
mp 756 1178 7913
intro 7914
= 0 752
= 7513 1
subst 7917 1 8 7242 3855
refl 887
law 7919
subst 7916 887 1 7918 7920
spec 105 0 1178
subst 432 1 887 7921 7922
mp 756 1178 7923
intro 7924
mp 7221 7915 7925
intro 7926
dne 7927
intro 7928
intro 7929
intro 7930
gen 7931
gen 7932
gen 7933
gen 7934
gen 7935
mp 764 7704 7936
intro 7937
spec 399 0 1178
= 140 206
imp 7940 92
all 7941
spec 211 125 1178
mp 6088 7943 1178
= 161 20
* 161 206
= 7946 233
* 159 206
* 125 206
= 7948 7949
= 159 125
imp 7950 7951
* 1114 206
= 7953 234
= 1114 8
imp 7954 7955
all 7956
spec 242 161 1178
spec 7957 20 7958
spec 7952 0 7959
* 159 0
= 7961 319
* 159 436
= 7963 0
* 597 8
* 996 20
= 7966 0
subst 7967 159 747 1556 1178
* 8 1915
= 0 7966
* 1915 8
* 1601 20
= 7972 0
* 125 889
* 140 742
= 7975 0
* 894 140
* 747 0
* 20 472
= 7978 7979
spec 1690 125 1691
spec 7980 140 7981
* 161 140
= 7963 1308
refl 7983
law 7985
subst 7984 161 894 6424 7986
= 0 7963
* 140 73
= 7961 7989
spec 1939 8 1940
spec 7990 140 7991
subst 7988 7983 7974 7992 7986
subst 7976 7983 7977 7987 7993
subst 7976 7977 7969 7982 7994
* 125 470
* 140 1306
= 7997 472
refl 7996
law 7999
subst 7998 470 889 1311 8000
spec 2020 8 2021
subst 7973 7996 7974 8001 8002
subst 7973 7974 7969 7995 8003
= 7966 1679
refl 7965
law 8006
subst 8005 597 1915 2026 8007
subst 7967 7971 7969 8004 8008
subst 7970 7965 7969 8009 8007
subst 7964 7977 7969 7982 7987
subst 7964 7969 7965 8010 8011
subst 7964 7965 747 7968 8012
subst 7962 140 206 1178 8013
mp 7947 7960 8014
mp 7945 1178 8015
intro 8016
gen 8017
mp 7942 7944 8018
intro 8019
dne 8020
mp 429 7939 8021
intro 8022
mp 401 1178 8023
intro 8024
gen 8025
mp 708 1178 8026
intro 8027
dne 8028
intro 8029
intro 8030
gen 8031
gen 8032
gen 8033
mp 719 7938 8034
intro 8035
= 1936 159
imp 8037 92
all 8038
imp 8039 92
spec 8038 0 1178
= 7965 0
* 125 73
* 140 161
= 8044 472
refl 8043
law 8046
subst 8045 73 8 1178 8047
* 0 752
= 0 8044
= 8044 0
* 125 1679
* 140 894
= 8053 0
* 0 539
= 2205 62
refl 8055
law 8057
subst 8056 539 752 1931 8058
* 7513 20
* 889 0
* 8 472
= 8061 8062
spec 88 125 1672
spec 8063 20 8064
* 319 20
* 470 125
= 8067 7513
spec 1929 0 1930
refl 8066
law 8070
subst 8068 319 7513 8069 8071
= 0 8067
spec 1921 20 7662
subst 8073 8066 8052 8074 8071
subst 8054 8066 8060 8072 8075
subst 8054 8060 8055 8065 8076
subst 8054 8055 8049 8059 8077
subst 8045 73 1679 7620 8047
subst 8051 8052 8049 8078 8079
subst 8050 8043 8049 8080 8047
= 7971 0
* 20 7513
= 7974 0
* 1679 125
* 894 0
* 8 319
= 8086 8087
spec 88 20 1672
spec 8088 125 8089
* 73 125
= 7983 1703
refl 8091
law 8093
subst 8092 73 1679 7620 8094
= 0 7983
spec 1922 0 1923
spec 1689 125 8097
subst 8096 8091 8083 8098 8094
subst 8084 8091 8085 8095 8099
subst 8084 8085 8049 8090 8100
* 20 319
= 7996 319
refl 8102
law 8104
subst 8103 319 7513 8069 8105
spec 1918 0 1924
subst 8082 8102 8083 8106 8107
subst 8082 8083 8049 8101 8108
= 7965 67
refl 705
law 8111
subst 8110 539 752 1931 8112
subst 8042 7026 8049 8109 8113
subst 8042 8049 8043 8081 8114
subst 8042 8043 161 8048 8115
mp 706 8041 8116
intro 8117
mp 8040 1178 8118
intro 8119
gen 8120
mp 431 1178 8121
intro 8122
dne 8123
intro 8124
gen 8125
gen 8126
gen 8127
mp 713 8036 8128
intro 8129
imp 1022 92
all 8131
imp 8132 92
= 439 125
imp 8134 92
all 8135
imp 8136 92
= 1920 20
spec 8135 62 1178
* 436 72
= 8140 0
* 1306 8
= 8142 0
= 8142 67
refl 1919
law 8145
subst 8144 470 125 1178 8146
subst 8143 319 20 1178 8147
= 0 8142
spec 1778 0 1779
subst 8149 1919 1920 8150 8146
subst 8141 1919 20 8148 8151
mp 8138 8139 8152
intro 8153
mp 8137 1178 8154
intro 8155
gen 8156
mp 400 1178 8157
intro 8158
dne 8159
mp 8133 1178 8160
intro 8161
gen 8162
mp 400 1178 8163
intro 8164
dne 8165
intro 8166
intro 8167
gen 8168
gen 8169
gen 8170
mp 704 8130 8171
intro 8172
imp 510 376
all 8174
imp 8175 92
imp 252 8176
imp 8177 92
imp 8178 92
imp 375 8179
imp 8180 92
imp 8181 92
all 8182
imp 8183 92
imp 7420 8184
imp 5122 693
all 8186
spec 696 8 1178
spec 8187 8 8188
spec 8185 0 8189
mp 7416 8190 7441
gen 8191
gen 8192
mp 699 8173 8193
intro 8194
= 28 275
imp 8196 92
all 8197
imp 8198 92
imp 8199 693
all 8200
all 8201
imp 696 8202
all 8203
= 28 1
imp 8205 92
all 8206
imp 8207 92
imp 8208 693
all 8209
all 8210
ind 696
imp 371 253
all 8213
imp 8214 92
imp 95 8215
imp 8216 92
imp 8217 92
imp 252 8218
imp 8219 92
spec 691 0 1178
= 73 20
imp 8222 92
all 8223
imp 8224 92
imp 371 371
imp 252 8226
all 8227
imp 8228 92
imp 8225 8229
imp 8230 92
imp 8231 92
imp 432 8232
imp 8233 92
spec 247 8 1178
mp 8208 8235 1178
subst 338 8 1 8236 7241
spec 261 0 1178
subst 8234 1 8 8237 8238
mp 8220 8221 8239
intro 8240
intro 8241
gen 8242
gen 8243
mp 8211 8212 8244
imp 312 3154
= 320 20
imp 8247 92
all 8248
imp 8249 92
imp 8250 92
imp 297 8251
imp 8252 92
imp 318 8253
imp 8254 92
imp 8246 8255
imp 8256 92
imp 8257 92
all 8258
spec 363 0 1178
spec 362 8 8260
imp 680 92
all 8262
imp 8263 92
imp 527 92
all 8265
= 11 140
imp 8267 92
all 8268
imp 8269 92
= 28 436
imp 8271 92
all 8272
imp 8273 92
imp 8274 693
= 28 728
imp 8276 92
all 8277
imp 8278 92
imp 8279 693
all 8280
spec 8281 0 1178
spec 8275 20 8282
= 10 570
imp 8284 92
all 8285
imp 8286 92
spec 366 0 1178
spec 365 125 8288
= 126 570
imp 8290 92
all 8291
imp 8292 92
imp 5026 199
imp 660 8294
imp 121 2320
imp 959 8296
all 8297
spec 138 206 1178
spec 8298 20 8299
spec 8295 275 8300
mp 8254 1178 1178
intro 8302
intro 8303
mp 8256 1178 8304
intro 8305
dne 8306
= 1 20
imp 8308 92
= 5 125
imp 8310 92
all 8311
imp 8312 92
spec 7330 20 7331
spec 115 20 1178
mp 8313 8314 8315
subst 204 1 20 1178 3064
mp 312 1178 8317
intro 8318
mp 8309 8316 8319
mp 318 8307 8320
mp 297 1178 1178
intro 8322
intro 8323
mp 8252 8321 8324
intro 8325
dne 8326
mp 297 8301 8327
mp 8293 8328 1178
mp 8287 8289 8329
mp 8270 8283 8330
imp 732 511
all 8332
imp 8333 92
imp 375 8334
imp 8335 92
imp 8336 92
imp 510 8337
imp 8338 92
imp 8339 92
all 8340
imp 8341 92
spec 8340 0 1178
imp 6089 3180
= 938 140
imp 8345 92
all 8346
imp 8347 92
imp 8348 92
imp 596 8349
imp 8350 92
imp 1113 8351
imp 8352 92
imp 8344 8353
imp 8354 92
imp 732 252
imp 375 8356
all 8357
imp 8358 92
imp 510 8359
imp 8360 92
imp 8361 92
imp 371 8362
imp 8363 92
imp 8364 8339
imp 8355 8365
= 8 140
imp 6097 8367
= 182 728
imp 8369 92
all 8370
imp 8371 92
+ 936 20
= 8373 436
imp 8374 92
all 8375
imp 8376 92
imp 8377 92
imp 8372 8378
imp 8379 92
imp 1109 8380
imp 8381 92
imp 8368 8382
imp 8383 92
imp 1079 252
imp 371 8385
all 8386
imp 8387 92
imp 732 8388
imp 8389 92
imp 8390 92
imp 252 8391
imp 8392 92
imp 1079 8356
all 8394
imp 8395 92
imp 510 8396
imp 8397 92
imp 8398 92
imp 732 8399
imp 8400 92
imp 8393 8401
imp 8384 8402
all 8403
= 728 1
imp 8405 651
= 182 1071
imp 8407 92
all 8408
imp 8409 92
+ 1271 20
= 8411 125
imp 8412 92
all 8413
imp 8414 92
imp 8415 92
imp 8410 8416
imp 8417 92
imp 1358 8418
imp 8419 92
imp 8406 8420
imp 8421 92
imp 1063 252
imp 371 8423
all 8424
imp 8425 92
imp 1079 8426
imp 8427 92
imp 8428 92
imp 252 8429
imp 8430 92
imp 1063 385
all 8432
imp 8433 92
imp 371 8434
imp 8435 92
imp 8436 92
imp 1079 8437
imp 8438 92
imp 8431 8439
imp 8422 8440
all 8441
all 8442
spec 685 125 1178
spec 8443 20 8444
spec 8404 8 8445
spec 8366 0 8446
mp 672 8447 1178
mp 527 8448 1178
mp 680 8343 8449
intro 8450
mp 8342 1178 8451
intro 8452
gen 8453
mp 8266 8331 8454
intro 8455
dne 8456
mp 8264 1178 8457
intro 8458
gen 8459
mp 8259 8261 8460
intro 8461
dne 8462
mp 693 1178 8463
intro 8464
subst 8234 1 8 7242 8238
mp 8220 8221 8466
intro 8467
mp 693 1178 8468
intro 8469
mp 7221 8465 8470
intro 8471
dne 8472
intro 8473
gen 8474
gen 8475
intro 8476
gen 8477
mp 8204 8245 8478
mp 697 8195 8479
intro 8480
imp 510 8356
all 8482
imp 8483 92
imp 510 8484
imp 8485 92
imp 8486 92
imp 375 8487
imp 8488 92
imp 8489 8339
imp 732 376
all 8491
imp 8492 92
imp 252 8493
imp 8494 92
imp 8495 92
imp 510 8496
imp 8497 92
imp 371 8356
all 8499
imp 8500 92
imp 510 8501
imp 8502 92
imp 8503 92
imp 252 8504
imp 8505 92
imp 8498 8506
all 8507
spec 396 20 1178
spec 8508 125 8509
spec 8490 0 8510
+ 140 439
= 448 8512
imp 8513 92
all 8514
imp 8515 92
imp 8516 92
all 8517
imp 8518 92
+ 140 1359
+ 436 936
= 8520 8521
imp 8522 92
all 8523
imp 8524 92
imp 8525 92
all 8526
imp 8527 92
imp 8364 8489
imp 8528 8529
+ 436 1465
+ 125 1271
= 8531 8532
imp 8533 92
all 8534
imp 8535 92
imp 8536 92
all 8537
imp 8538 92
imp 510 8385
all 8540
imp 8541 92
imp 732 8542
imp 8543 92
imp 8544 92
imp 375 8545
imp 8546 92
imp 8547 8393
imp 8539 8548
all 8549
* 1059 8
+ 140 8551
+ 125 1443
= 8552 8553
imp 8554 92
all 8555
imp 8556 92
imp 8557 92
all 8558
imp 8559 92
imp 375 8423
all 8561
imp 8562 92
imp 1079 8563
imp 8564 92
imp 8565 92
imp 371 8566
imp 8567 92
imp 8568 8431
imp 8560 8569
all 8570
all 8571
spec 532 125 1178
spec 8572 8 8573
spec 8550 20 8574
spec 8530 0 8575
imp 6089 313
+ 439 8
= 8578 140
imp 8579 92
all 8580
imp 8581 92
imp 8582 92
imp 606 8583
imp 8584 92
imp 1113 8585
imp 8586 92
imp 8577 8587
imp 8588 92
+ 20 1359
= 8590 8521
imp 8591 92
all 8592
imp 8593 92
imp 8594 92
all 8595
imp 8596 92
imp 8589 8597
imp 337 6116
= 348 436
imp 8600 92
all 8601
imp 8602 92
imp 8603 92
imp 347 8604
imp 8605 92
imp 343 8606
imp 8607 92
imp 8599 8608
imp 8609 92
+ 728 319
= 420 8611
imp 8612 92
all 8613
imp 8614 92
imp 8615 92
all 8616
imp 8617 92
imp 8610 8618
all 8619
spec 648 20 1178
spec 8620 125 8621
spec 8598 8 8622
mp 672 8623 1178
mp 8519 8576 8624
mp 527 8625 1178
mp 519 8511 8626
intro 8627
intro 8628
gen 8629
gen 8630
gen 8631
gen 8632
mp 686 8481 8633
intro 8634
imp 312 204
= 6771 140
imp 8637 92
imp 538 8638
imp 8639 92
imp 8640 92
all 8641
imp 8642 92
imp 318 8643
imp 8644 92
imp 8636 8645
imp 8646 92
imp 8647 92
all 8648
= 298 436
imp 8650 92
imp 297 8651
imp 8652 92
imp 8653 92
all 8654
imp 8655 92
imp 343 8656
imp 8657 92
imp 557 8658
imp 8659 92
imp 8660 92
all 8661
imp 8662 92
spec 565 20 1178
spec 8663 8 8664
+ 436 472
= 471 8666
imp 8667 92
all 8668
imp 8669 92
imp 8670 92
all 8671
imp 8672 92
spec 8671 0 1178
+ 8 73
+ 125 7348
= 8675 8676
spec 640 1 1178
= 420 0
+ 161 20
= 8680 0
* 125 1
+ 140 8682
= 0 8683
= 8683 0
= 8683 141
refl 8676
law 8687
subst 8686 7348 1 7350 8688
subst 8685 4156 125 4158 8689
subst 8684 8676 125 8690 8688
= 8 125
imp 312 8692
+ 319 20
= 8694 140
imp 8695 92
all 8696
imp 8697 92
imp 8698 92
imp 2315 8699
imp 8700 92
imp 318 8701
imp 8702 92
imp 8693 8703
imp 8704 92
imp 650 337
= 160 436
imp 8707 92
imp 606 8708
imp 8709 92
imp 8710 92
all 8711
imp 8712 92
imp 656 8713
imp 8714 92
imp 8706 8715
imp 8716 92
imp 650 6116
+ 472 8
= 8719 436
imp 8720 92
all 8721
imp 8722 92
imp 8723 92
imp 538 8724
imp 8725 92
imp 656 8726
imp 8727 92
imp 8718 8728
imp 8729 92
imp 8730 8637
imp 8717 8731
imp 6089 337
= 10 728
imp 8734 92
all 8735
imp 8736 92
= 6733 728
imp 8738 92
imp 8737 8739
imp 8740 92
imp 8741 92
all 8742
imp 8743 92
imp 1113 8744
imp 8745 92
imp 8733 8746
imp 8747 92
= 0 436
imp 6089 8749
= 8578 728
imp 8751 92
all 8752
imp 8753 92
imp 8754 92
imp 606 8755
imp 8756 92
imp 1113 8757
imp 8758 92
imp 8750 8759
imp 8760 92
imp 8761 608
imp 8748 8762
all 8763
= 540 1071
imp 8765 92
imp 538 8766
imp 8767 92
imp 8768 92
all 8769
imp 8770 92
imp 318 8771
imp 8772 92
imp 534 8773
imp 8774 92
= 0 728
imp 312 8776
= 320 1071
imp 8778 92
all 8779
imp 8780 92
imp 8781 92
imp 297 8782
imp 8783 92
imp 318 8784
imp 8785 92
imp 8777 8786
imp 8787 92
= 298 728
imp 8788 8789
imp 8775 8790
all 8791
all 8792
spec 636 125 1178
spec 8793 20 8794
spec 8764 0 8795
spec 8732 8 8796
mp 8647 8797 1178
mp 8705 8798 1178
subst 8681 125 8676 8691 8799
+ 1679 8
= 0 8680
= 8680 45
refl 348
law 8804
subst 8803 73 1679 7620 8805
subst 8802 348 8801 8806 8805
+ 8 1679
= 28 45
spec 18 8 1178
spec 8809 1679 8810
= 420 28
refl 8675
law 8813
subst 8812 73 1679 7620 8814
subst 8679 8808 8801 8811 8815
subst 8679 8801 348 8807 8816
subst 8679 348 8676 8800 8817
mp 8677 8678 8818
intro 8819
mp 642 8674 8820
intro 8821
mp 8673 1178 8822
intro 8823
gen 8824
mp 8649 8665 8825
intro 8826
dne 8827
intro 8828
gen 8829
gen 8830
gen 8831
mp 649 8635 8832
intro 8833
imp 650 312
+ 597 0
= 8836 436
imp 8837 92
imp 606 8838
imp 8839 92
imp 8840 92
all 8841
imp 8842 92
imp 656 8843
imp 8844 92
imp 8835 8845
imp 8846 92
imp 8730 544
imp 8847 8848
imp 656 8849
imp 8761 611
imp 8748 8851
imp 1113 8852
all 8853
imp 8789 92
imp 297 8855
imp 8856 92
imp 8788 8857
imp 8775 8858
imp 318 8859
all 8860
all 8861
spec 630 125 1178
spec 8862 20 8863
spec 8854 8 8864
spec 8850 0 8865
mp 318 8866 8320
mp 551 8867 1178
mp 331 8868 1178
mp 299 1178 1178
intro 8870
intro 8871
mp 301 8869 8872
intro 8873
dne 8874
mp 299 1178 8875
intro 8876
+ 539 8
= 8878 0
mp 314 1178 1178
intro 8880
intro 8881
mp 330 1178 8882
intro 8883
dne 8884
mp 312 8885 1178
= 8878 16
= 539 0
= 539 1679
subst 8889 20 1 1178 7523
subst 8888 2414 1 2596 8890
refl 298
law 8892
subst 8887 72 1 8891 8893
subst 8879 5 0 6961 8894
subst 8879 0 125 8886 8895
mp 299 1178 8896
intro 8897
mp 714 8877 8898
intro 8899
dne 8900
intro 8901
intro 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 637 8834 8907
intro 8908
mp 548 1178 1178
intro 8910
intro 8911
mp 550 1178 8912
intro 8913
dne 8914
mp 318 8915 1178
= 8878 140
imp 8917 92
imp 660 8918
imp 8919 92
= 661 436
imp 8921 92
all 8922
imp 8923 92
imp 8924 92
imp 660 8925
imp 8926 92
imp 596 8922
imp 8928 92
+ 996 0
= 8930 728
imp 8931 92
imp 8737 8932
imp 8933 92
imp 651 92
imp 2729 8935
= 182 436
imp 8937 92
all 8938
imp 8939 92
+ 597 8
= 8941 436
imp 8942 92
imp 8940 8943
imp 8944 92
= 592 728
imp 8946 92
all 8947
imp 8948 92
+ 996 20
= 8950 728
imp 8951 92
imp 8949 8952
imp 8953 92
+ 437 0
= 8955 728
imp 8956 92
imp 8737 8957
imp 8958 92
imp 3035 614
imp 8960 92
imp 8959 8961
imp 8954 8962
= 571 1071
imp 8964 92
all 8965
imp 8966 92
+ 1119 125
= 8968 1071
imp 8969 92
imp 8967 8970
imp 8971 92
= 10 1071
imp 8973 92
all 8974
imp 8975 92
+ 1359 0
= 8977 1071
imp 8978 92
imp 8976 8979
imp 8980 92
= 436 8
imp 2729 92
imp 8982 8983
imp 8984 92
imp 8981 8985
imp 8972 8986
all 8987
= 592 1059
imp 8989 92
all 8990
imp 8991 92
+ 1141 20
= 8993 1059
imp 8994 92
imp 8992 8995
imp 8996 92
= 10 1059
imp 8998 92
all 8999
imp 9000 92
+ 1465 0
= 9002 1059
imp 9003 92
imp 9001 9004
imp 9005 92
= 728 8
imp 9007 614
imp 9008 92
imp 9006 9009
imp 8997 9010
all 9011
all 9012
= 592 1046
imp 9014 92
all 9015
imp 9016 92
* 1059 125
+ 9018 20
= 9019 1046
imp 9020 92
imp 9017 9021
imp 9022 92
= 10 1046
imp 9024 92
all 9025
imp 9026 92
+ 8551 0
= 9028 1046
imp 9029 92
imp 9027 9030
imp 9031 92
imp 9032 616
imp 9023 9033
all 9034
all 9035
all 9036
= 598 1054
imp 9038 92
imp 596 9039
imp 9040 92
= 607 1054
imp 9042 92
imp 606 9043
imp 9044 92
imp 9045 616
imp 9041 9046
all 9047
all 9048
all 9049
all 9050
spec 623 436 1178
spec 9051 140 9052
spec 9037 125 9053
spec 9013 8 9054
spec 8988 0 9055
spec 8963 20 9056
mp 8945 9057 1178
mp 8929 9058 1178
mp 651 1178 1178
intro 9060
intro 9061
mp 8936 9059 9062
intro 9063
dne 9064
subst 8934 8 20 9065 1178
intro 9066
mp 596 1178 1178
mp 8921 9068 1178
intro 9069
mp 8929 9067 9070
mp 602 1178 9071
intro 9072
gen 9073
mp 8923 1178 9074
intro 9075
dne 9076
intro 9077
mp 8924 1178 1178
intro 9079
intro 9080
mp 8926 1178 9081
intro 9082
dne 9083
mp 8924 9078 9084
intro 9085
mp 660 1178 1178
intro 9087
intro 9088
mp 8926 1178 9089
intro 9090
dne 9091
mp 660 9086 9092
intro 9093
imp 650 8367
imp 656 8927
imp 9096 92
imp 9095 9097
mp 9096 1178 1178
intro 9099
intro 9100
mp 9098 1178 9101
intro 9102
dne 9103
mp 656 9104 1178
mp 8927 9094 9105
intro 9106
mp 541 1178 1178
intro 9108
intro 9109
mp 543 1178 9110
intro 9111
dne 9112
mp 541 9107 9113
intro 9114
mp 538 1178 1178
intro 9116
intro 9117
mp 543 1178 9118
intro 9119
dne 9120
mp 538 9115 9121
intro 9122
mp 544 9123 1178
mp 8920 1178 9124
intro 9125
gen 9126
mp 546 8916 9127
intro 9128
dne 9129
intro 9130
intro 9131
intro 9132
gen 9133
gen 9134
gen 9135
gen 9136
mp 631 8909 9137
intro 9138
= 436 206
imp 9140 92
all 9141
spec 268 140 1178
= 263 275
imp 9144 92
all 9145
imp 9146 92
= 263 570
imp 9148 92
all 9149
imp 9150 92
imp 5929 267
imp 9151 9152
imp 121 267
imp 343 9154
all 9155
spec 138 54 1178
spec 9156 181 9157
spec 9153 140 9158
imp 115 273
spec 188 1 1178
spec 9160 20 9161
mp 8313 9162 8315
mp 9147 9159 9163
intro 9068
intro 9165
mp 601 1178 9166
intro 9167
dne 9168
mp 596 9164 9169
mp 1113 9143 9170
= 140 20
imp 612 92
imp 9172 9173
imp 9174 92
= 571 9
imp 9176 92
all 9177
imp 9178 92
* 206 140
+ 9180 125
= 9181 728
imp 9182 92
imp 9179 9183
imp 9184 92
* 206 20
+ 9186 8
= 9187 728
imp 9188 92
imp 186 9189
imp 9190 92
= 126 436
imp 9192 92
all 9193
imp 9194 92
= 6901 8
imp 9196 92
all 9197
imp 9198 92
= 11 728
imp 9200 92
all 9201
imp 9202 92
imp 9203 4104
imp 9199 9204
spec 227 140 1178
spec 9205 20 9206
= 592 181
imp 9208 92
all 9209
imp 9210 92
* 9 125
+ 9212 20
= 9213 1071
+ 61 140
= 9215 1071
imp 9216 8270
imp 9214 9217
imp 9211 9218
= 571 275
imp 9220 92
all 9221
imp 9222 92
* 181 8
+ 9224 125
= 9225 1059
* 181 0
+ 9227 436
= 9228 1059
imp 9229 217
imp 9226 9230
imp 9223 9231
all 9232
= 2343 570
imp 9234 92
all 9235
imp 9236 92
+ 6379 140
= 9238 1046
+ 280 20
= 9240 1046
imp 9241 217
imp 9239 9242
imp 9237 9243
all 9244
all 9245
= 578 1054
= 581 1054
imp 9248 217
imp 9247 9249
imp 576 9250
all 9251
all 9252
all 9253
= 578 1041
= 581 1041
imp 9256 217
imp 9255 9257
imp 576 9258
all 9259
all 9260
all 9261
all 9262
spec 590 728 1178
spec 9263 0 9264
spec 9254 8 9265
spec 9246 125 9266
spec 9233 20 9267
spec 9219 140 9268
mp 186 9269 1178
mp 9188 9270 1178
mp 9182 9271 1178
mp 5036 9207 9272
= 2343 181
imp 9274 92
all 9275
imp 9276 92
* 9 436
+ 9278 140
= 9279 1071
+ 61 20
= 9281 1071
imp 9282 9203
imp 9280 9283
imp 9277 9284
= 3127 275
imp 9286 92
all 9287
imp 9288 92
+ 9224 436
= 9290 1059
+ 9227 125
= 9292 1059
imp 9293 217
imp 9291 9294
imp 9289 9295
all 9296
= 6040 570
imp 9298 92
all 9299
imp 9300 92
+ 6379 728
= 9302 1046
imp 9303 9242
imp 9301 9304
all 9305
all 9306
spec 9254 125 9265
spec 9307 8 9308
spec 9297 140 9309
spec 9285 20 9310
mp 9179 9311 1178
mp 9182 9312 1178
mp 9188 9313 1178
mp 9195 9273 9314
mp 9172 1178 9315
+ 9180 8
= 9181 9317
= 6592 45
imp 9319 9172
= 6805 16
imp 9321 8982
all 9322
spec 49 125 1178
spec 9323 8 9324
spec 9320 9180 9325
= 9279 0
= 1071 0
= 9213 9281
refl 140
law 9330
subst 8749 140 20 9315 9331
refl 9187
law 9333
subst 9329 20 140 9332 9334
= 0 9213
subst 9336 9187 728 1178 9334
subst 9328 9187 9317 9335 9337
subst 9327 728 9317 9338 1178
mp 9318 9326 9339
mp 612 9316 9340
intro 9341
intro 9342
mp 9188 1178 1178
intro 9344
intro 9345
mp 9190 1178 9346
intro 9347
dne 9348
mp 9188 9343 9349
intro 9350
mp 186 1178 1178
intro 9352
intro 9353
mp 9190 1178 9354
intro 9355
dne 9356
mp 186 9351 9357
intro 9358
+ 7513 20
= 9360 1071
imp 9361 92
imp 2320 9362
imp 9363 92
subst 9364 436 206 1178 1178
mp 9191 9359 9365
intro 9366
mp 9182 1178 1178
intro 9368
intro 9369
mp 9184 1178 9370
intro 9371
dne 9372
mp 9182 9367 9373
intro 9374
mp 9179 1178 1178
intro 9376
intro 9377
mp 9184 1178 9378
intro 9379
dne 9380
mp 9179 9375 9381
intro 9382
+ 1308 140
= 9384 1071
imp 9385 92
imp 2347 9386
imp 9387 92
subst 9388 436 206 1178 1178
mp 9185 9383 9389
mp 9175 1178 9390
intro 9391
gen 9392
mp 9142 9171 9393
intro 9394
dne 9395
intro 9396
intro 9397
gen 9398
gen 9399
gen 9400
gen 9401
gen 9402
gen 9403
mp 624 9139 9404
intro 9405
* 572 20
+ 9407 140
s 9408
+ 9409 0
= 9410 9408
imp 9411 92
all 9412
imp 9413 92
spec 194 578 1178
* 572 8
+ 9416 125
+ 9417 0
= 9418 9408
imp 9419 92
all 9420
imp 9421 92
= 9410 9417
imp 9423 92
all 9424
imp 9425 92
* 3126 125
+ 9427 436
s 9428
+ 9429 0
+ 6644 140
= 9430 9431
imp 9432 92
all 9433
imp 9434 92
+ 9431 0
= 9436 8
imp 9437 92
all 9438
imp 9439 92
= 9430 8
imp 9441 92
all 9442
imp 9443 92
imp 9440 9444
imp 9435 9445
* 4952 140
+ 9447 728
s 9448
+ 9449 0
= 9450 20
imp 9451 92
all 9452
imp 9453 92
= 9450 8
imp 9455 92
all 9456
imp 9457 92
imp 121 9458
imp 9454 9459
all 9460
s 578
spec 138 9462 1178
spec 9461 581 9463
spec 9446 578 9464
+ 9407 572
+ 9466 0
= 9467 9417
imp 9468 92
all 9469
imp 9470 92
= 9410 9466
imp 9472 92
all 9473
imp 9474 92
+ 9427 3126
= 9430 9476
imp 9477 92
all 9478
imp 9479 92
+ 9476 0
= 9481 8
imp 9482 92
all 9483
imp 9484 92
imp 9485 9444
imp 9480 9486
+ 577 570
spec 9461 9488 9463
spec 9487 581 9489
+ 9407 570
+ 9491 0
= 9492 9466
imp 9493 92
all 9494
imp 9495 92
= 9410 9491
imp 9497 92
all 9498
imp 9499 92
+ 9427 572
= 9430 9501
imp 9502 92
all 9503
imp 9504 92
+ 9501 0
= 9506 8
imp 9507 92
all 9508
imp 9509 92
imp 9510 9444
imp 9505 9511
+ 577 275
spec 9461 9513 9463
spec 9512 9488 9514
= 9462 9513
= 9409 0
imp 9517 9444
spec 123 9462 1178
spec 9518 9513 9519
= 0 9491
addS 577 125
law 9522
refl 9513
law 9524
subst 9521 9513 9462 9523 9525
mp 9516 9520 9526
mp 9500 9515 9527
+ 9407 0
= 9529 9407
imp 9530 92
all 9531
imp 9532 92
+ 9427 0
= 9534 9427
imp 9535 92
all 9536
imp 9537 92
+ 9427 8
= 9506 9539
imp 9540 92
all 9541
imp 9542 92
imp 2347 9543
imp 9538 9544
+ 9447 0
= 9546 9447
imp 9547 92
all 9548
imp 9549 92
+ 9447 20
+ 9551 0
+ 9447 8
= 9552 9553
imp 9554 92
all 9555
imp 9556 92
imp 121 9557
imp 9550 9558
all 9559
s 1059
* 9561 436
+ 9562 0
= 9563 125
imp 9564 92
all 9565
imp 9566 92
+ 9562 20
+ 9568 0
= 9569 148
imp 9570 92
all 9571
imp 9572 92
imp 121 9573
imp 9567 9574
all 9575
all 9576
spec 157 577 1178
spec 9577 577 9578
spec 9560 275 9579
spec 9545 570 9580
spec 110 577 1178
mp 9533 9581 9582
mp 576 9583 1178
mp 9496 9528 9584
mp 9475 9490 9585
+ 9416 0
= 9587 9417
imp 9588 92
all 9589
imp 9590 92
= 9467 9416
imp 9592 92
all 9593
imp 9594 92
= 9481 6644
imp 9596 92
all 9597
imp 9598 92
= 6645 8
imp 9600 92
all 9601
imp 9602 92
imp 9603 9485
imp 9599 9604
+ 9447 4952
+ 9606 0
= 9607 20
imp 9608 92
all 9609
imp 9610 92
= 9607 8
imp 9612 92
all 9613
imp 9614 92
imp 121 9615
imp 9611 9616
all 9617
spec 138 9488 1178
spec 9618 580 9619
spec 9605 581 9620
* 572 181
+ 9622 0
= 9623 9416
imp 9624 92
all 9625
imp 9626 92
= 9467 9622
imp 9628 92
all 9629
imp 9630 92
* 3126 275
= 9481 9632
imp 9633 92
all 9634
imp 9635 92
+ 9632 0
= 9637 8
imp 9638 92
all 9639
imp 9640 92
imp 9641 9485
imp 9636 9642
* 570 9
spec 9618 9644 9619
spec 9643 580 9645
= 9488 9644
= 9466 0
imp 9648 9485
spec 123 9488 1178
spec 9649 9644 9650
= 0 9622
mulS 570 8
law 9653
refl 9644
law 9655
subst 9652 9644 9488 9654 9656
mp 9647 9651 9657
mp 9631 9646 9658
= 2343 572
imp 9660 92
all 9661
imp 9662 92
= 3127 3126
imp 9664 92
all 9665
imp 9666 92
* 3126 8
= 9637 9668
imp 9669 92
all 9670
imp 9671 92
imp 2320 9672
imp 9667 9673
= 6040 4952
imp 9675 92
all 9676
imp 9677 92
* 4952 8
= 6654 9679
imp 9680 92
all 9681
imp 9682 92
imp 121 9683
imp 9678 9684
all 9685
+ 9561 0
= 9687 125
imp 9688 92
all 9689
imp 9690 92
* 9561 20
+ 9692 0
= 9693 161
imp 9694 92
all 9695
imp 9696 92
imp 121 9697
imp 9691 9698
all 9699
all 9700
spec 170 570 1178
spec 9701 570 9702
spec 9686 9 9703
spec 9674 0 9704
spec 110 570 1178
mp 9663 9705 9706
mp 199 9707 1178
mp 9627 9659 9708
mp 9595 9621 9709
= 581 581
spec 9589 20 1178
refl 581
law 9713
mp 9711 9712 9714
intro 9715
mp 9591 9710 9716
mp 9471 9586 9717
mp 9426 9465 9718
= 581 578
= 9417 0
imp 9721 9440
spec 123 581 1178
spec 9722 578 9723
= 0 9408
refl 578
law 9726
subst 9725 578 436 1178 9727
subst 9721 436 578 9728 1178
mp 9720 9724 9729
mp 9422 9719 9730
mp 9414 9415 9731
intro 9732
mp 199 9733 7017
intro 9734
dne 9735
intro 9736
intro 9737
intro 9738
gen 9739
gen 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 591 9406 9745
intro 9746
imp 3154 92
spec 223 0 1178
spec 222 8 9749
imp 5124 2325
spec 219 8 1178
spec 9751 0 9752
mp 213 9753 1178
mp 217 9750 9754
mp 121 1178 5057
intro 9756
mp 9748 9755 9757
intro 9758
gen 9759
gen 9760
mp 569 9747 9761
intro 9762
= 298 140
imp 9764 92
imp 297 9765
imp 9766 92
imp 9767 92
all 9768
imp 9769 92
imp 9770 92
all 9771
imp 9772 92
imp 267 9773
spec 310 8 1178
spec 9774 0 9775
mp 267 9776 7338
imp 8649 92
imp 650 204
imp 611 92
all 9780
imp 9781 92
imp 656 9782
imp 9783 92
imp 9779 9784
imp 9785 92
imp 9786 92
all 9787
imp 9788 92
spec 9787 8 1178
imp 544 8847
imp 611 8748
all 9792
imp 8857 8775
all 9794
all 9795
spec 555 125 1178
spec 9796 20 9797
spec 9793 8 9798
spec 9791 0 9799
mp 302 9800 1178
mp 551 9790 9801
intro 9802
mp 9789 1178 9803
intro 9804
gen 9805
mp 304 1178 9806
intro 9807
dne 9808
mp 9778 1178 9809
intro 9810
gen 9811
mp 307 9777 9812
intro 9813
dne 9814
mp 564 1178 9815
intro 9816
imp 204 3058
* 8 1
+ 9819 0
= 9820 20
imp 9821 92
imp 347 9822
imp 9823 92
imp 9824 92
all 9825
imp 9826 92
imp 267 9827
imp 9828 92
imp 9818 9829
imp 9830 92
spec 562 1 1178
intro 3064
mp 9818 1178 9833
spec 6112 0 6113
mp 267 9835 1178
mp 2885 9836 7261
intro 9837
dne 9838
intro 9839
mp 9828 9834 9840
intro 9841
mp 9831 9832 9842
intro 9843
mp 564 1178 9844
intro 9845
mp 205 9817 9846
intro 9847
dne 9848
gen 9849
gen 9850
mp 566 9763 9851
intro 9852
spec 6112 20 6113
= 263 181
imp 9855 92
all 9856
imp 9857 92
imp 199 267
imp 9858 9859
spec 9156 206 9157
spec 9860 20 9861
spec 9160 0 9161
mp 115 9863 7333
mp 273 9862 9864
mp 301 1178 8324
intro 9866
dne 9867
mp 297 9865 9868
mp 318 9854 9869
subst 313 20 1 1178 5991
mp 8308 9870 9871
intro 9872
dne 9873
intro 9874
mp 534 1178 9875
spec 545 0 1178
mp 302 9877 1178
intro 9878
intro 9879
mp 548 9876 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 556 9853 9887
intro 9888
+ 125 72
+ 1 73
= 9890 9891
imp 9892 92
all 9893
imp 9894 92
imp 9895 92
all 9896
imp 9897 92
spec 434 0 1178
spec 433 8 9899
+ 140 72
= 9901 9891
imp 9902 92
all 9903
imp 9904 92
imp 9905 92
all 9906
imp 9907 92
+ 140 73
= 9890 9909
imp 9910 92
all 9911
imp 9912 92
imp 9913 92
all 9914
imp 9915 92
+ 140 161
+ 436 319
= 9917 9918
imp 9919 92
all 9920
imp 9921 92
imp 9922 92
all 9923
imp 9924 92
+ 436 161
+ 20 319
= 9926 9927
imp 9928 92
all 9929
imp 9930 92
imp 9931 92
all 9932
imp 9933 92
= 9917 9927
imp 9935 92
all 9936
imp 9937 92
imp 9938 92
all 9939
imp 9940 92
imp 9934 9941
imp 9925 9942
+ 436 470
= 9944 482
imp 9945 92
all 9946
imp 9947 92
imp 9948 92
all 9949
imp 9950 92
= 9944 473
imp 9952 92
all 9953
imp 9954 92
imp 9955 92
all 9956
imp 9957 92
imp 480 9958
imp 9951 9959
all 9960
spec 468 0 1178
spec 467 8 9962
spec 9961 20 9963
spec 9943 1 9964
+ 125 73
= 9901 9966
imp 9967 92
all 9968
imp 9969 92
imp 9970 92
all 9971
imp 9972 92
= 420 9918
imp 9974 92
all 9975
imp 9976 92
imp 9977 92
all 9978
imp 9979 92
imp 9934 9980
spec 492 0 1178
spec 491 20 9982
spec 9981 8 9983
+ 436 1359
+ 20 936
= 9985 9986
imp 9987 92
all 9988
imp 9989 92
imp 9990 92
all 9991
imp 9992 92
imp 9993 9934
imp 7463 9994
= 319 728
imp 9996 92
all 9997
imp 9998 92
+ 125 1465
+ 20 1271
= 10000 10001
imp 10002 92
all 10003
imp 10004 92
imp 10005 92
all 10006
imp 10007 92
imp 10008 480
imp 9999 10009
all 10010
spec 502 0 1178
spec 501 125 10012
spec 10011 20 10013
spec 9995 8 10014
mp 516 1178 1178
intro 10016
intro 10017
mp 518 1178 10018
intro 10019
dne 10020
mp 375 1178 1178
intro 10022
intro 10023
mp 515 10021 10024
intro 10025
dne 10026
mp 375 10015 10027
mp 447 10028 1178
mp 9973 9984 10029
mp 9916 9965 10030
spec 505 0 1178
spec 504 20 10032
mp 371 1178 1178
intro 10034
intro 10035
mp 518 1178 10036
intro 10037
dne 10038
mp 371 10033 10039
mp 9908 10031 10040
mp 9898 9900 10041
mp 252 1178 10042
mp 375 1178 10027
imp 732 371
imp 510 10045
all 10046
imp 10047 92
imp 7463 10048
imp 10049 92
imp 10050 92
imp 873 10051
mp 10050 1178 1178
intro 10053
intro 10054
mp 10052 1178 10055
intro 10056
dne 10057
mp 10047 1178 1178
intro 10059
intro 10060
mp 10049 10058 10061
intro 10062
dne 10063
spec 10046 0 10064
+ 436 72
= 10066 9891
imp 10067 92
all 10068
imp 10069 92
imp 10070 92
all 10071
imp 10072 92
spec 433 125 9899
= 10066 9909
imp 10075 92
all 10076
imp 10077 92
imp 10078 92
all 10079
imp 10080 92
+ 728 161
= 10082 9918
imp 10083 92
all 10084
imp 10085 92
imp 10086 92
all 10087
imp 10088 92
= 10082 9927
imp 10090 92
all 10091
imp 10092 92
imp 10093 92
all 10094
imp 10095 92
imp 9934 10096
imp 10089 10097
+ 1071 470
= 10099 482
imp 10100 92
all 10101
imp 10102 92
imp 10103 92
all 10104
imp 10105 92
= 10099 473
imp 10107 92
all 10108
imp 10109 92
imp 10110 92
all 10111
imp 10112 92
imp 480 10113
imp 10106 10114
all 10115
spec 467 125 9962
spec 10116 20 10117
spec 10098 1 10118
+ 436 73
= 9901 10120
imp 10121 92
all 10122
imp 10123 92
imp 10124 92
all 10125
imp 10126 92
spec 9981 125 9983
= 8531 10001
imp 10129 92
all 10130
imp 10131 92
imp 10132 92
all 10133
imp 10134 92
imp 10135 9934
imp 7176 10136
+ 125 8551
+ 20 1443
= 10138 10139
imp 10140 92
all 10141
imp 10142 92
imp 10143 92
all 10144
imp 10145 92
imp 10146 480
imp 7109 10147
all 10148
spec 501 140 10012
spec 10149 20 10150
spec 10137 125 10151
mp 510 10152 1178
+ 140 936
= 9985 10154
imp 10155 92
all 10156
imp 10157 92
imp 10158 92
all 10159
imp 10160 92
+ 728 1465
= 10162 10001
imp 10163 92
all 10164
imp 10165 92
imp 10166 92
all 10167
imp 10168 92
+ 20 1465
+ 728 1271
= 10170 10171
imp 10172 92
all 10173
imp 10174 92
imp 10175 92
all 10176
imp 10177 92
imp 10169 10178
+ 20 8551
= 10180 8553
imp 10181 92
all 10182
imp 10183 92
imp 10184 92
all 10185
imp 10186 92
imp 10146 10187
all 10188
spec 492 140 1178
spec 10189 125 10190
spec 10179 20 10191
mp 10161 10192 1178
mp 8528 10153 10193
mp 10127 10128 10194
mp 10081 10119 10195
mp 371 10033 1178
mp 9908 10196 10197
mp 10073 10074 10198
mp 375 10065 10199
mp 510 10200 1178
intro 10201
intro 10202
gen 10203
mp 521 10044 10204
intro 10205
mp 524 10043 10206
intro 10207
intro 10208
intro 10209
gen 10210
gen 10211
gen 10212
gen 10213
mp 533 9889 10214
intro 10215
+ 1 472
= 471 10217
imp 10218 92
all 10219
imp 10220 92
imp 10221 92
all 10222
imp 10223 92
+ 20 8682
= 10225 421
imp 10226 92
all 10227
imp 10228 92
spec 10222 1 1178
+ 8 7348
= 10231 9891
spec 10227 0 1178
= 10225 0
+ 1 161
= 0 10235
= 10235 0
+ 1 1679
spec 6 1679 1178
= 10235 5
refl 9891
law 10241
subst 10240 73 1679 7620 10242
subst 10237 10238 1679 10239 10243
subst 10236 9891 1679 10244 10242
subst 7341 1679 9891 10245 7620
subst 613 73 9891 10246 7357
= 10225 28
refl 10231
law 10249
subst 10248 7348 1 7350 10250
subst 10234 2775 8 2777 10251
subst 10234 8 9891 10247 10252
mp 10232 10233 10253
intro 10254
mp 10229 10230 10255
intro 10256
mp 10224 1178 10257
intro 10258
gen 10259
mp 431 1178 10260
intro 10261
dne 10262
intro 10263
gen 10264
gen 10265
mp 506 10216 10266
intro 10267
+ 125 936
= 8520 10269
imp 10270 92
all 10271
imp 10272 92
imp 10273 92
all 10274
imp 10275 92
+ 140 1271
= 8531 10277
imp 10278 92
all 10279
imp 10280 92
imp 10281 92
all 10282
imp 10283 92
+ 728 8551
+ 436 1443
= 10285 10286
imp 10287 92
all 10288
imp 10289 92
imp 10290 92
all 10291
imp 10292 92
* 1071 539
+ 436 10294
= 10295 10277
imp 10296 92
all 10297
imp 10298 92
spec 10291 72 1178
* 728 72
+ 140 10301
* 728 73
+ 125 10303
= 10302 10304
spec 10297 73 1178
= 10295 0
* 1809 8
+ 140 10308
* 6235 20
+ 436 10310
= 10311 0
+ 436 1809
= 10313 0
= 8520 0
+ 125 6099
* 6235 8
+ 140 10317
= 10318 0
+ 1791 125
* 1071 161
+ 140 10321
= 0 10322
= 10322 0
+ 125 1791
spec 6593 1791 6594
= 10322 141
= 10321 0
* 728 1679
* 1071 894
= 10330 0
* 0 1809
* 8 6235
= 10333 62
spec 6827 20 6828
refl 10332
law 10336
subst 10334 1809 1757 10335 10337
* 1292 20
* 6787 0
* 8 1271
= 10340 10341
spec 88 728 1672
spec 10342 20 10343
* 936 20
* 1465 125
= 10346 7513
refl 10345
law 10348
subst 10347 936 1292 6829 10349
= 0 10346
* 8551 0
* 1059 62
= 10352 10353
all 10354
spec 89 728 1178
spec 10355 0 10356
spec 1831 20 10357
subst 10351 10345 10329 10358 10349
subst 10331 10345 10339 10350 10359
subst 10331 10339 10332 10344 10360
subst 10331 10332 1791 10338 10361
= 10321 1271
refl 10303
law 10364
subst 10363 73 1679 7620 10365
subst 10328 10329 1791 10362 10366
refl 10304
law 10368
subst 10327 10303 1791 10367 10369
subst 10324 10325 10320 10326 10370
subst 10323 10304 10320 10371 10369
= 10318 141
= 10317 0
* 1757 0
* 125 1071
* 10376 8
= 10377 0
* 20 1292
* 125 6787
= 10380 0
* 1679 728
spec 8088 728 8089
* 73 728
* 161 1071
= 10385 6826
refl 10384
law 10387
subst 10386 73 1679 7620 10388
= 0 10385
spec 1689 728 8097
subst 10390 10384 10379 10391 10388
subst 10381 10384 10382 10389 10392
subst 10381 10382 1791 10383 10393
* 20 936
* 125 1465
= 10396 319
refl 10395
law 10398
subst 10397 936 1292 6829 10399
* 10376 0
* 125 1271
= 10401 10402
spec 1922 728 1923
spec 10403 0 10404
subst 10378 10395 10379 10400 10405
subst 10378 10379 1791 10394 10406
= 10317 67
refl 6099
law 10409
subst 10408 1809 1757 10335 10410
subst 10374 10375 1791 10407 10411
refl 10316
law 10413
subst 10373 6099 1791 10412 10414
subst 10319 10325 10320 10326 10415
subst 10319 10320 10304 10372 10416
+ 140 67
= 8520 10418
= 0 6235
refl 1809
law 10421
subst 10420 1809 436 1178 10422
refl 440
law 10424
subst 10419 436 1809 10423 10425
subst 10315 10316 10304 10417 10426
subst 10314 440 10304 10427 1178
+ 436 1679
= 10311 10429
refl 10309
law 10431
subst 10430 1809 436 1178 10432
subst 10312 438 10304 10428 10433
+ 1758 140
= 0 10311
+ 140 1758
spec 6806 1758 6807
= 10311 1023
= 10310 0
* 1757 8
* 10376 20
= 10442 0
* 20 1566
* 125 6793
= 10445 0
* 887 728
= 7026 8102
spec 1690 20 1691
spec 10448 728 10449
* 72 728
* 539 1071
= 10452 6826
refl 10451
law 10454
subst 10453 72 887 7516 10455
= 0 10452
= 705 8043
spec 1922 8 1923
spec 10458 728 10459
subst 10457 10451 10444 10460 10455
subst 10446 10451 10447 10456 10461
subst 10446 10447 1758 10450 10462
* 20 1359
* 125 6045
= 10465 319
spec 6827 8 6828
refl 10464
law 10468
subst 10466 1359 1566 10467 10469
spec 10403 8 10404
subst 10443 10464 10444 10470 10471
subst 10443 10444 1758 10463 10472
= 10310 1679
refl 10308
law 10475
subst 10474 1809 1757 10335 10476
subst 10440 10441 1758 10473 10477
subst 10439 10308 1758 10478 10432
subst 10312 10437 10435 10438 10479
subst 10436 10309 10435 10480 10432
= 10295 1023
= 10294 0
* 1071 752
= 10484 0
* 20 6235
= 10486 73
refl 1810
law 10488
subst 10487 1809 1757 10335 10489
* 1566 20
* 6793 0
* 20 1271
= 10492 10493
spec 1690 728 1691
spec 10494 20 10495
* 6045 125
= 10497 7513
refl 1823
law 10499
subst 10498 1359 1566 10467 10500
= 0 10497
* 6045 0
* 1071 73
= 10503 10504
spec 10355 8 10356
spec 10505 20 10506
subst 10502 1823 1804 10507 10500
subst 10485 1823 10491 10501 10508
subst 10485 10491 1810 10496 10509
subst 10485 1810 1758 10490 10510
= 10294 1271
refl 10301
law 10513
subst 10512 72 887 7516 10514
subst 10483 1804 1758 10511 10515
refl 10302
law 10517
subst 10482 10301 1758 10516 10518
subst 10307 10437 10435 10438 10519
subst 10307 10435 10309 10481 10520
subst 10307 10309 10304 10434 10521
mp 10305 10306 10522
intro 10523
mp 10299 10300 10524
intro 10525
mp 10293 1178 10526
intro 10527
gen 10528
mp 443 1178 10529
intro 10530
dne 10531
mp 10284 1178 10532
intro 10533
gen 10534
mp 446 1178 10535
intro 10536
dne 10537
mp 10276 1178 10538
intro 10539
gen 10540
mp 496 1178 10541
intro 10542
dne 10543
intro 10544
intro 10545
gen 10546
gen 10547
gen 10548
gen 10549
mp 503 10268 10550
intro 10551
spec 8526 0 1178
= 473 471
spec 8514 8 1178
+ 140 1306
= 0 10556
refl 471
law 10558
subst 10557 471 473 1178 10559
mp 10554 10555 10560
intro 10561
mp 8516 10553 10562
intro 10563
mp 8528 1178 10564
intro 10565
gen 10566
mp 476 1178 10567
intro 10568
dne 10569
mp 8519 1178 10570
intro 10571
gen 10572
mp 479 1178 10573
intro 10574
dne 10575
intro 10576
gen 10577
gen 10578
gen 10579
mp 493 10552 10580
intro 10581
= 9985 10269
imp 10583 92
all 10584
imp 10585 92
imp 10586 92
all 10587
imp 10588 92
= 10162 10277
imp 10590 92
all 10591
imp 10592 92
imp 10593 92
all 10594
imp 10595 92
+ 1071 8551
= 10597 10286
imp 10598 92
all 10599
imp 10600 92
imp 10601 92
all 10602
imp 10603 92
* 1046 8
+ 1059 10605
* 1046 0
+ 728 10607
= 10606 10608
imp 10609 92
all 10610
imp 10611 92
imp 10612 92
all 10613
imp 10614 92
* 1059 146
+ 1071 10616
= 10617 10286
imp 10618 92
all 10619
imp 10620 92
spec 10613 148 1178
* 1071 148
+ 728 10623
* 1071 28
+ 140 10625
= 10624 10626
spec 10619 28 1178
= 10617 0
+ 728 6235
+ 10630 1465
+ 1071 1217
* 1059 20
+ 10632 10633
= 10634 0
+ 436 6045
+ 10636 1465
+ 728 9018
+ 10638 10633
= 10639 0
+ 8531 6045
+ 728 10633
+ 10642 9018
= 10643 0
+ 10277 6045
+ 436 8551
+ 10646 9018
= 10647 0
+ 6793 140
+ 6826 10649
* 1059 148
+ 436 10651
= 0 10652
= 10652 0
+ 6826 6793
+ 140 10655
* 8 1059
* 125 1059
+ 10657 10658
+ 436 10659
= 10660 0
+ 140 6793
+ 6826 10662
+ 436 10658
+ 10657 10664
+ 10657 0
= 10665 10666
spec 6806 6793 6807
refl 10663
law 10669
subst 10667 10662 10649 10668 10670
+ 436 10666
+ 10657 1023
= 10672 10673
spec 6904 6826 6905
spec 10674 6793 10675
subst 10661 10663 10650 10671 10676
= 10652 1023
= 10651 0
* 1071 45
+ 8 125
* 1059 10681
= 10682 0
+ 1271 6045
+ 8551 9018
= 10685 0
+ 6826 6045
+ 10657 9018
= 10688 10666
* 0 1059
= 1443 10690
spec 69 1071 1178
spec 10691 20 10692
refl 10687
law 10694
subst 10689 6045 6793 10693 10695
+ 0 9018
= 10685 10697
spec 10691 0 10692
refl 10684
law 10700
subst 10698 1271 6826 10699 10701
subst 10686 10687 10655 10696 10702
* 1059 11
+ 8551 1443
= 10704 10705
* 1046 11
+ 10605 10607
= 10707 10708
all 10709
spec 77 1071 1178
spec 10710 0 10711
spec 10706 20 10712
subst 10683 10684 10655 10703 10713
= 10651 1443
= 126 3199
spec 18 20 1178
spec 10716 0 10717
refl 10625
law 10719
subst 10715 28 45 10718 10720
subst 10679 10680 10655 10714 10721
refl 10626
law 10723
subst 10678 10625 10655 10722 10724
subst 10654 10656 10650 10677 10725
subst 10653 10626 10650 10726 10724
+ 6826 140
+ 10728 6793
+ 10657 436
+ 10730 10658
= 10731 0
+ 10730 0
= 10733 10673
+ 7136 8
+ 10735 0
+ 7136 11
= 10736 10737
all 10738
spec 26 6826 1178
spec 10739 140 10740
spec 10734 6793 10741
subst 10732 10663 10650 10671 10742
+ 10728 6045
+ 10730 9018
= 10745 10733
refl 10744
law 10747
subst 10746 6045 6793 10693 10748
= 10647 10697
= 10646 0
+ 140 6826
spec 6806 6826 6807
= 10646 1023
refl 10277
law 10755
subst 10754 1271 6826 10699 10756
subst 10751 10752 10728 10753 10757
refl 10645
law 10759
subst 10750 10277 10728 10758 10760
subst 10648 10744 10729 10749 10761
subst 10648 10729 10650 10743 10762
subst 10648 10650 10626 10727 10763
= 10643 10697
refl 10641
law 10766
subst 10765 8531 10277 1178 10767
subst 10644 10645 10626 10764 10768
+ 6793 436
+ 6787 10770
= 0 10643
+ 6868 6793
+ 6876 728
+ 10774 10658
= 10775 0
+ 436 6793
+ 6787 10777
+ 728 10658
+ 6876 10779
= 10780 6878
+ 0 728
= 6901 10782
spec 18 436 1178
spec 10783 6793 10784
refl 10778
law 10786
subst 10781 10777 10770 10785 10787
+ 10774 0
+ 6876 6901
= 10789 10790
* 125 1046
+ 10792 8
+ 10793 0
+ 10792 11
= 10794 10795
all 10796
spec 26 6787 1178
spec 10797 436 10798
spec 10791 6793 10799
subst 10776 10778 10771 10788 10800
+ 6868 6045
+ 10774 9018
= 10803 10789
refl 10802
law 10805
subst 10804 6045 6793 10693 10806
= 10642 0
+ 436 6787
spec 10783 6787 10784
= 10642 6901
spec 10691 8 10692
refl 8531
law 10813
subst 10811 1465 6787 10812 10814
subst 10808 10809 6868 10810 10815
subst 10765 8531 6868 10816 10767
subst 10644 10802 10773 10807 10817
subst 10644 10773 10771 10801 10818
subst 10772 10641 10771 10819 10767
+ 10770 6787
+ 10658 728
+ 10822 6876
= 10823 0
+ 6793 6868
+ 10658 6878
+ 10658 0
+ 6876 10827
= 10826 10828
* 140 1046
+ 10830 11
+ 10830 0
+ 8 10832
= 10831 10833
all 10834
spec 37 6793 1178
spec 10835 6787 10836
spec 10829 436 10837
+ 6793 10809
+ 728 6876
+ 10658 10840
= 10841 10827
refl 10839
law 10843
subst 10842 10809 6868 10810 10844
+ 10822 0
+ 10658 6901
= 10846 10847
+ 10830 8
+ 10849 0
= 10850 10831
all 10851
spec 26 6793 1178
spec 10852 436 10853
spec 10848 6787 10854
subst 10824 10839 10825 10845 10855
subst 10824 10825 10771 10838 10856
+ 10770 1465
+ 10822 10633
= 10859 10846
refl 10858
law 10861
subst 10860 1465 6787 10812 10862
+ 0 10633
= 10639 10864
= 10638 0
= 10638 6901
refl 10636
law 10868
subst 10867 6045 6793 10693 10869
subst 10866 10777 10770 10785 10870
refl 10637
law 10872
subst 10865 10636 10770 10871 10873
subst 10640 10858 10821 10863 10874
subst 10640 10821 10771 10857 10875
subst 10640 10771 10641 10820 10876
subst 10640 10641 10626 10769 10877
= 10634 10864
refl 10631
law 10880
subst 10879 10630 10636 1178 10881
subst 10635 10637 10626 10878 10882
+ 10376 728
+ 6787 10884
= 0 10634
+ 10884 6787
* 140 1059
+ 10888 1071
+ 10889 6876
= 10890 0
+ 6787 728
+ 10376 10892
+ 10888 6878
+ 10888 0
+ 6876 10895
= 10894 10896
* 436 1046
+ 10898 11
+ 10898 0
+ 8 10900
= 10899 10901
all 10902
spec 37 10376 1178
spec 10903 6787 10904
spec 10897 728 10905
+ 728 6787
+ 10376 10907
+ 1071 6876
+ 10888 10909
= 10910 10895
spec 6854 6787 6855
refl 10908
law 10913
subst 10911 10907 10892 10912 10914
+ 10889 0
+ 10888 6852
= 10916 10917
+ 10898 8
+ 10919 0
= 10920 10899
all 10921
spec 26 10376 1178
spec 10922 728 10923
spec 10918 6787 10924
subst 10891 10908 10893 10915 10925
subst 10891 10893 10885 10906 10926
+ 10884 1465
+ 10889 10633
= 10929 10916
refl 10928
law 10931
subst 10930 1465 6787 10812 10932
= 10632 0
+ 728 10376
spec 6854 10376 6855
= 10632 6852
spec 10691 125 10692
refl 10630
law 10939
subst 10937 6235 10376 10938 10940
subst 10934 10935 10884 10936 10941
subst 10879 10630 10884 10942 10881
subst 10635 10928 10887 10933 10943
subst 10635 10887 10885 10927 10944
subst 10886 10631 10885 10945 10881
+ 6787 10376
+ 728 10947
+ 6876 10888
+ 1071 10949
= 10950 0
+ 6787 10935
+ 1071 10888
+ 6876 10953
= 10954 6878
refl 10952
law 10956
subst 10955 10935 10884 10936 10957
+ 1071 6878
+ 6876 6852
= 10959 10960
+ 1059 11
+ 1059 0
+ 8 10963
= 10962 10964
all 10965
spec 37 728 1178
spec 10966 6787 10967
spec 10961 10376 10968
subst 10951 10952 10885 10958 10969
= 10617 6852
= 10616 0
* 1071 10681
+ 20 140
* 1059 10974
= 10975 0
+ 1465 6235
+ 10633 1217
= 10978 0
+ 6787 6235
+ 6876 1217
= 10981 6878
refl 10980
law 10983
subst 10982 6235 10376 10938 10984
+ 0 1217
= 10978 10986
refl 10977
law 10988
subst 10987 1465 6787 10812 10989
subst 10979 10980 10947 10985 10990
* 1059 28
+ 10633 1443
= 10992 10993
spec 10710 8 10711
spec 10994 125 10995
subst 10976 10977 10947 10991 10996
= 10616 1443
spec 6593 8 6594
refl 10623
law 11000
subst 10998 148 10681 10999 11001
subst 10972 10973 10947 10997 11002
refl 10624
law 11004
subst 10971 10623 10947 11003 11005
subst 10629 10948 10885 10970 11006
subst 10629 10885 10631 10946 11007
subst 10629 10631 10626 10883 11008
mp 10627 10628 11009
intro 11010
mp 10621 10622 11011
intro 11012
mp 10615 1178 11013
intro 11014
gen 11015
mp 10280 1178 11016
intro 11017
dne 11018
mp 10604 1178 11019
intro 11020
gen 11021
mp 10283 1178 11022
intro 11023
dne 11024
mp 10596 1178 11025
intro 11026
gen 11027
mp 443 1178 11028
intro 11029
dne 11030
mp 10589 1178 11031
intro 11032
gen 11033
mp 446 1178 11034
intro 11035
dne 11036
intro 11037
intro 11038
gen 11039
gen 11040
gen 11041
gen 11042
mp 469 10582 11043
intro 11044
+ 125 159
= 472 11046
imp 11047 92
all 11048
imp 11049 92
= 472 159
imp 11051 92
all 11052
imp 11053 92
= 439 3084
imp 11055 92
all 11056
imp 11057 92
imp 11058 7172
imp 7467 11059
= 936 21
imp 11061 92
all 11062
imp 11063 92
= 936 20
imp 11065 92
all 11066
imp 11067 92
imp 11064 11068
imp 7180 11069
all 11070
spec 418 125 1178
spec 11071 20 11072
spec 11060 161 11073
= 161 161
spec 11052 8 1178
refl 161
law 11077
mp 11075 11076 11078
intro 11079
mp 11054 11074 11080
= 319 420
spec 11048 0 1178
= 470 0
= 0 11046
refl 420
law 11086
subst 11085 420 421 1178 11087
+ 1 470
= 0 11089
= 11089 0
+ 1 7513
spec 6 7513 1178
= 11089 5
refl 421
law 11095
subst 11094 319 7513 8069 11096
subst 11091 11092 7513 11093 11097
subst 11090 421 7513 11098 11096
subst 11084 7513 421 11099 8069
subst 11084 421 420 11088 11100
mp 11082 11083 11101
intro 11102
mp 11050 11081 11103
mp 497 1178 11104
intro 11105
gen 11106
mp 424 1178 11107
intro 11108
dne 11109
mp 401 1178 11110
intro 11111
gen 11112
mp 427 1178 11113
intro 11114
dne 11115
intro 11116
gen 11117
gen 11118
mp 435 11045 11119
intro 11120
= 319 3254
imp 11122 92
all 11123
imp 11124 92
= 472 21
imp 11126 92
all 11127
imp 11128 92
imp 11129 7192
imp 8133 11130
= 439 21
imp 11132 92
all 11133
imp 11134 92
imp 11135 7467
imp 7795 11136
all 11137
spec 413 20 1178
spec 11138 0 11139
spec 11131 8 11140
mp 409 11141 1178
spec 8809 0 8810
subst 7192 11 16 11143 1178
mp 11125 11142 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
mp 419 11121 11150
intro 11151
= 472 915
imp 11153 92
all 11154
+ 934 0
= 11156 140
imp 11157 92
all 11158
imp 11159 92
spec 105 140 1178
subst 7180 1 20 9871 11161
intro 11162
= 126 1
imp 11164 92
all 11165
imp 11166 92
spec 247 20 1178
+ 1 140
= 4978 11169
imp 11170 92
all 11171
imp 11172 92
+ 3084 0
= 11174 2769
imp 11175 92
all 11176
imp 11177 92
= 141 1
imp 11179 92
all 11180
imp 11181 92
imp 11178 11182
+ 436 8
+ 11184 0
= 11185 21
imp 11186 92
all 11187
imp 11188 92
imp 11189 7315
all 11190
spec 179 20 1178
spec 11191 1 11192
spec 11183 125 11193
= 11156 11169
imp 11195 92
all 11196
imp 11197 92
= 4978 934
imp 11199 92
all 11200
imp 11201 92
= 4990 6766
imp 11203 92
all 11204
imp 11205 92
+ 6766 0
= 11207 8
imp 11208 92
all 11209
imp 11210 92
= 4990 8
imp 11212 92
all 11213
imp 11214 92
imp 11211 11215
imp 11206 11216
= 5004 20
imp 11218 92
all 11219
imp 11220 92
= 5004 8
imp 11222 92
all 11223
imp 11224 92
imp 121 11225
imp 11221 11226
all 11227
spec 138 3203 1178
spec 11228 915 11229
spec 11217 2525 11230
= 3203 915
= 3220 0
imp 11233 11215
spec 123 3203 1178
spec 11234 915 11235
= 0 934
spec 6593 20 6594
subst 11237 915 3203 11238 7004
mp 11232 11236 11239
mp 11202 11231 11240
= 141 11169
imp 11242 92
all 11243
imp 11244 92
= 11207 436
imp 11246 92
all 11247
imp 11248 92
imp 5973 11211
imp 11249 11250
+ 932 0
= 11252 20
imp 11253 92
all 11254
imp 11255 92
= 11252 8
imp 11257 92
all 11258
imp 11259 92
imp 121 11260
imp 11256 11261
all 11262
spec 138 915 1178
spec 11263 125 11264
spec 11251 2525 11265
mp 11160 11266 1178
= 125 2525
spec 5987 2525 5988
= 0 11169
refl 2525
law 11271
subst 11270 2525 125 4143 11272
mp 11268 11269 11273
mp 11245 11267 11274
mp 11198 11241 11275
mp 11173 11194 11276
mp 11167 11168 11277
mp 312 11163 11278
intro 11279
= 8955 140
imp 11281 92
all 11282
imp 11283 92
= 11156 437
imp 11285 92
all 11286
imp 11287 92
= 11207 1809
imp 11289 92
all 11290
imp 11291 92
+ 1809 0
= 11293 8
imp 11294 92
all 11295
imp 11296 92
imp 11297 11211
imp 11292 11298
spec 11263 472 11264
spec 11299 125 11300
= 915 472
imp 6997 11211
spec 123 915 1178
spec 11303 472 11304
= 0 437
refl 472
law 11307
subst 11306 472 915 1178 11308
mp 11302 11305 11309
mp 11288 11301 11310
= 6733 140
imp 11312 92
all 11313
imp 11314 92
= 8955 1306
imp 11316 92
all 11317
imp 11318 92
= 11293 1966
imp 11320 92
all 11321
imp 11322 92
+ 1966 0
= 11324 8
imp 11325 92
all 11326
imp 11327 92
imp 11328 11297
imp 11323 11329
+ 6235 0
= 11331 20
imp 11332 92
all 11333
imp 11334 92
= 11331 8
imp 11336 92
all 11337
imp 11338 92
imp 121 11339
imp 11335 11340
all 11341
spec 138 472 1178
spec 11342 470 11343
spec 11330 125 11344
= 1023 436
imp 11346 92
all 11347
imp 11348 92
= 6901 728
imp 11350 92
all 11351
imp 11352 92
= 11293 1359
imp 11354 92
all 11355
imp 11356 92
imp 121 11357
imp 11353 11358
= 6852 1071
imp 11360 92
all 11361
imp 11362 92
+ 6045 0
= 11364 1465
imp 11365 92
all 11366
imp 11367 92
imp 121 11368
imp 11363 11369
all 11370
= 10963 125
imp 11372 92
all 11373
imp 11374 92
+ 10633 0
= 11376 161
imp 11377 92
all 11378
imp 11379 92
imp 121 11380
imp 11375 11381
all 11382
all 11383
spec 170 140 1178
spec 11384 140 11385
spec 11371 0 11386
spec 11359 8 11387
spec 110 140 1178
mp 11349 11388 11389
mp 217 11390 9754
mp 11319 11345 11391
= 470 125
= 1306 0
imp 11394 11328
spec 123 470 1178
spec 11395 125 11396
mp 11393 11397 1178
mp 11315 11392 11398
mp 11284 11311 11399
mp 11160 11280 11400
mp 8137 1178 11401
intro 11402
= 936 140
imp 11404 92
all 11405
imp 11406 92
spec 11405 0 1178
= 8512 934
+ 0 1359
= 11410 6592
= 1359 140
imp 11411 11412
+ 0 6045
= 11414 16
= 6045 8
imp 11415 11416
all 11417
spec 49 439 1178
spec 11418 125 11419
spec 11413 140 11420
= 9985 0
+ 1306 439
+ 1966 1359
= 11424 0
* 436 28
* 728 148
= 11427 0
= 11427 936
refl 11426
law 11430
subst 11429 28 8 1178 11431
subst 11428 437 934 1178 11432
= 0 11427
* 728 126
+ 1966 936
= 11435 11436
* 1071 11
+ 1465 1271
= 11438 11439
all 11440
spec 77 436 1178
spec 11441 20 11442
spec 11437 0 11443
subst 11434 11426 11423 11444 11431
subst 11425 11426 934 11433 11445
= 9985 11410
= 0 1966
refl 1306
law 11449
subst 11448 1306 140 1178 11450
refl 8512
law 11452
subst 11447 140 1306 11451 11453
subst 11422 11423 934 11446 11454
mp 11409 11421 11455
mp 8134 11408 11456
intro 11457
mp 11407 1178 11458
intro 11459
gen 11460
mp 120 1178 11461
intro 11462
dne 11463
mp 8137 1178 11464
intro 11465
mp 213 11403 11466
intro 11467
dne 11468
mp 8137 1178 11469
intro 11470
gen 11471
mp 11155 1178 11472
intro 11473
dne 11474
mp 8133 1178 11475
intro 11476
gen 11477
mp 400 1178 11478
intro 11479
dne 11480
intro 11481
intro 11482
gen 11483
gen 11484
gen 11485
mp 414 11152 11486
intro 11487
mp 381 1178 1178
intro 11489
intro 11490
mp 383 1178 11491
intro 11492
dne 11493
mp 252 1178 1178
intro 11495
intro 11496
mp 380 11494 11497
intro 11498
dne 11499
mp 252 1178 11500
mp 383 1178 10036
intro 11502
dne 11503
mp 371 1178 11504
mp 880 1178 1178
intro 11506
intro 11507
mp 882 7049 11508
intro 11509
dne 11510
spec 879 0 11511
mp 375 11512 1178
mp 371 11513 1178
intro 11514
intro 11515
gen 11516
mp 387 11505 11517
intro 11518
mp 390 11501 11519
intro 11520
intro 11521
gen 11522
gen 11523
gen 11524
mp 397 11488 11525
intro 11526
+ 20 54
+ 11528 0
= 11529 6978
imp 11530 92
all 11531
imp 11532 92
= 11174 21
imp 11534 92
all 11535
imp 11536 92
imp 11537 7397
all 11538
spec 179 8 1178
spec 11539 0 11540
spec 177 54 11541
= 182 6978
imp 11543 92
all 11544
imp 11545 92
= 11529 181
imp 11547 92
all 11548
imp 11549 92
+ 6591 0
= 11551 275
imp 11552 92
all 11553
imp 11554 92
= 11551 8
imp 11556 92
all 11557
imp 11558 92
imp 2320 11559
imp 11555 11560
+ 6596 0
= 11562 20
imp 11563 92
all 11564
imp 11565 92
= 11562 8
imp 11567 92
all 11568
imp 11569 92
imp 121 11570
imp 11566 11571
all 11572
spec 138 6978 1178
spec 11573 9 11574
spec 11561 6422 11575
= 6978 9
= 11528 0
imp 11578 11559
spec 123 6978 1178
spec 11579 9 11580
= 0 181
spec 8809 54 8810
= 0 11528
s 3896
= 11585 206
refl 6982
law 11587
subst 11586 2775 8 2777 11588
addS 8 1
law 11590
subst 11578 6982 9 11589 11591
refl 6978
law 11593
subst 11584 6978 9 11592 11594
subst 2570 6978 2614 11583 11595
refl 9
law 11597
subst 11582 9 2614 11596 11598
subst 11578 2614 9 11599 11583
mp 11577 11581 11600
mp 11550 11576 11601
= 10 6978
imp 11603 92
all 11604
imp 11605 92
imp 199 2320
imp 9211 11607
imp 121 5929
imp 3159 11609
all 11610
spec 138 9 1178
spec 11611 206 11612
spec 11608 6422 11613
mp 186 11614 1178
= 206 6422
imp 6975 199
spec 123 206 1178
spec 11617 6422 11618
subst 6979 6422 263 6977 6991
subst 6975 263 6422 11620 6993
mp 11616 11619 11621
mp 11606 11615 11622
mp 11546 11602 11623
mp 11533 11542 11624
intro 11625
gen 11626
gen 11627
mp 367 11527 11628
intro 11629
imp 331 92
all 11631
imp 11632 92
imp 8730 92
all 11634
imp 11635 92
spec 11634 0 1178
imp 544 8730
imp 611 8761
all 11639
imp 8857 8788
all 11641
all 11642
spec 335 125 1178
spec 11643 20 11644
spec 11640 8 11645
spec 11638 0 11646
mp 302 11647 1178
mp 331 11637 11648
intro 11649
mp 11636 1178 11650
intro 11651
gen 11652
mp 304 1178 11653
intro 11654
dne 11655
mp 11633 1178 11656
intro 11657
gen 11658
mp 307 9777 11659
intro 11660
dne 11661
mp 362 1178 11662
intro 11663
= 8 8
imp 204 11665
+ 62 20
= 11667 20
imp 11668 92
all 11669
imp 11670 92
imp 11671 92
imp 199 11672
imp 11673 92
imp 267 11674
imp 11675 92
imp 11666 11676
imp 11677 92
spec 360 8 1178
intro 7241
mp 11666 1178 11680
mp 11675 11681 9840
intro 11682
mp 11678 11679 11683
intro 11684
mp 362 1178 11685
intro 11686
mp 205 11664 11687
intro 11688
dne 11689
gen 11690
gen 11691
mp 364 11630 11692
intro 11693
mp 314 1178 9875
mp 297 1178 9868
spec 322 8 1178
mp 301 1178 8872
intro 11698
dne 11699
mp 299 11697 11700
intro 11701
mp 324 11696 11702
intro 11703
intro 11704
mp 328 11695 11705
intro 11706
intro 11707
gen 11708
gen 11709
gen 11710
gen 11711
mp 336 11694 11712
intro 11713
spec 268 0 1178
mp 267 11715 1178
imp 8643 92
all 11717
imp 11718 92
imp 8656 92
all 11720
imp 11721 92
subst 338 8 206 1178 7241
= 10 181
imp 11724 92
all 11725
imp 11726 92
+ 9227 8
= 11728 140
imp 11729 92
all 11730
imp 11731 92
imp 11732 92
imp 11727 11733
imp 11734 92
imp 11735 92
all 11736
spec 292 0 1178
spec 291 20 11738
+ 6379 0
= 11740 436
imp 11741 92
imp 8287 11742
imp 11743 92
imp 11744 92
all 11745
imp 11746 92
imp 11747 92
all 11748
imp 11749 92
= 10 572
imp 11751 92
all 11752
imp 11753 92
+ 577 0
= 11755 728
imp 11756 92
imp 11754 11757
imp 11758 92
imp 11759 92
all 11760
imp 11761 92
imp 11762 92
all 11763
imp 11764 92
spec 11763 0 1178
= 182 275
imp 11767 92
all 11768
imp 11769 92
imp 11770 11730
imp 11771 92
spec 11745 8 1178
mp 11770 1178 1178
mp 11729 11774 1178
intro 11775
mp 11772 11773 11776
intro 11777
mp 11747 11766 11778
intro 11779
mp 11765 1178 11780
intro 11781
gen 11782
mp 11731 1178 11783
intro 11784
dne 11785
intro 11786
mp 11732 1178 1178
intro 11788
intro 11789
mp 11734 1178 11790
intro 11791
dne 11792
mp 11732 11787 11793
intro 11794
mp 11727 1178 1178
intro 11796
intro 11797
mp 11734 1178 11798
intro 11799
dne 11800
mp 11727 11795 11801
intro 11802
mp 11735 11803 1178
mp 11750 1178 11804
intro 11805
gen 11806
mp 11737 11739 11807
intro 11808
dne 11809
subst 11722 206 8 11723 11810
mp 11719 1178 11811
intro 11812
gen 11813
mp 209 11716 11814
intro 11815
dne 11816
intro 11817
gen 11818
gen 11819
mp 311 11714 11820
intro 11821
= 281 181
imp 11823 92
all 11824
imp 11825 92
imp 11826 92
imp 279 11827
imp 11828 92
imp 11829 92
all 11830
imp 11831 92
imp 291 11832
all 11833
= 11728 1
imp 11835 92
all 11836
imp 11837 92
imp 11838 92
imp 11727 11839
imp 11840 92
imp 11841 92
all 11842
imp 11843 92
ind 291
+ 61 1
= 11846 1
imp 11847 92
all 11848
imp 11849 92
imp 11850 92
imp 273 11851
imp 11852 92
spec 11842 1 1178
spec 273 0 1178
mp 273 1178 11855
* 206 1
+ 11857 1
= 11858 1
spec 11848 1 1178
* 9 1
+ 11861 1
= 11862 0
mul0 206
law 11864
add0 11857
law 11866
subst 11863 11857 1 11865 11867
mp 11859 11860 11868
intro 11869
mp 11850 11856 11870
intro 11871
mp 11853 11854 11872
intro 11873
mp 11844 11845 11874
+ 580 8
= 11876 275
imp 11877 92
all 11878
imp 11879 92
imp 11880 92
imp 8287 11881
imp 11882 92
imp 11883 92
all 11884
imp 11885 92
mp 285 1178 1178
intro 11887
intro 11888
mp 287 1178 11889
intro 11890
dne 11891
* 572 0
+ 11893 8
= 11894 570
imp 11895 92
all 11896
imp 11897 92
imp 11898 92
imp 11754 11899
imp 11900 92
imp 11901 92
all 11902
imp 11903 92
= 9 275
imp 11905 92
s 181
+ 11907 0
= 11908 570
imp 11909 92
all 11910
imp 11911 92
+ 580 181
= 11913 275
imp 11914 92
all 11915
imp 11916 92
imp 11917 92
imp 11912 11918
imp 11919 92
spec 11902 9 1178
= 182 570
imp 11922 92
all 11923
imp 11924 92
imp 2570 92
s 275
+ 11927 0
= 11928 8
imp 11929 92
all 11930
imp 11931 92
imp 11926 11932
imp 2320 11933
spec 223 9 1178
spec 11934 275 11935
mp 11925 11936 1178
mp 11906 11937 1178
mp 11912 1178 11938
+ 280 9
= 11940 181
spec 11915 0 1178
+ 577 181
= 11943 0
s 281
+ 577 20
s 11946
= 11947 206
refl 11945
law 11949
subst 11948 281 20 1178 11950
addS 280 8
law 11952
subst 11944 11945 181 11951 11953
mp 11941 11942 11954
intro 11955
mp 11917 11939 11956
intro 11957
mp 11920 11921 11958
intro 11959
mp 11904 1178 11960
intro 11961
+ 580 1
= 11963 275
imp 11964 92
all 11965
imp 11966 92
imp 11967 92
imp 9151 11968
imp 11969 92
spec 11902 1 1178
spec 273 125 1178
mp 9151 1178 11972
* 275 206
+ 11974 1
= 11975 181
spec 11965 206 1178
+ 9644 1
= 11978 0
+ 280 275
= 9488 0
+ 67 0
+ 67 181
= 11982 11983
= 0 570
subst 11582 9 275 1178 11598
refl 275
law 11987
subst 11985 275 9 11986 11988
+ 61 9
refl 11990
law 11991
subst 11984 9 275 11989 11992
subst 11981 11940 181 11954 11993
mulS 275 0
law 11995
add0 11974
law 11997
subst 11979 11974 11980 11996 11998
subst 11979 11980 181 11994 11999
mp 11976 11977 12000
intro 12001
mp 11967 11973 12002
intro 12003
mp 11970 11971 12004
intro 12005
mp 11904 1178 12006
intro 12007
mp 11906 11962 12008
intro 12009
dne 12010
mp 11904 1178 12011
intro 12012
gen 12013
mp 284 11892 12014
intro 12015
dne 12016
intro 12017
mp 279 1178 1178
intro 12019
intro 12020
mp 287 1178 12021
intro 12022
dne 12023
mp 279 12018 12024
mp 11886 1178 12025
intro 12026
gen 12027
mp 290 1178 12028
intro 12029
dne 12030
intro 12031
gen 12032
mp 11834 11875 12033
gen 12034
mp 293 11822 12035
intro 12036
gen 9864
mp 274 12037 12038
intro 12039
spec 211 0 1178
mp 205 12041 9838
intro 12042
gen 12043
mp 269 12040 12044
intro 12045
mp 105 1178 7922
spec 95 0 1178
mp 95 1178 12048
intro 1178
intro 12050
gen 12051
mp 255 12049 12052
intro 12053
mp 258 12047 12054
intro 12055
gen 12056
mp 262 12046 12057
intro 12058
spec 227 0 1178
spec 226 1 12060
mp 246 12061 1178
mp 115 12062 7333
intro 12063
gen 12064
mp 248 12059 12065
intro 12066
imp 130 92
= 234 233
= 233 7949
imp 12070 3180
imp 3082 12071
= 7949 234
imp 12073 612
imp 7397 12074
all 12075
spec 239 8 1178
spec 12076 20 12077
spec 12072 0 12078
imp 5026 92
imp 12080 8270
spec 219 20 1178
spec 12081 8 12082
mp 12068 12083 1178
mp 690 12079 12084
* 125 9
= 0 12086
refl 233
law 12088
subst 12087 233 234 1178 12089
mp 12069 12085 12090
subst 338 8 20 12091 7241
mp 40 1178 12092
intro 12093
= 7949 233
imp 12095 5986
imp 145 12096
* 140 206
= 12098 234
imp 12099 3035
imp 7315 12100
all 12101
spec 239 20 1178
spec 12102 8 12103
spec 12097 0 12104
mp 130 12105 1178
mp 235 12106 1178
mp 40 1178 12107
intro 12108
mp 12068 12094 12109
intro 12110
dne 12111
intro 12112
gen 12113
gen 12114
gen 12115
mp 243 12067 12116
intro 12117
* 0 9
= 12119 1
= 140 141
= 0 6600
refl 4156
law 12123
subst 12122 4156 125 4158 12124
subst 12121 1 0 7261 12125
subst 3822 126 20 1178 12126
intro 12127
= 11982 1
+ 887 0
= 12130 1
imp 12131 204
spec 231 67 1178
spec 12132 0 12133
+ 887 8
= 12135 0
* 8 181
= 0 12137
mulS 0 8
law 12139
refl 12119
law 12141
subst 12138 12119 11982 12140 12142
subst 12136 12119 1 1178 12143
mp 12129 12134 12144
mp 204 12128 12145
intro 12146
+ 12086 12119
+ 12086 1
= 12148 12149
+ 0 12137
= 12151 2
= 12137 1
imp 12152 12153
* 20 275
+ 0 12155
= 12156 16
= 12155 8
imp 12157 12158
all 12159
spec 49 12119 1178
spec 12160 1 12161
spec 12154 12086 12162
* 140 181
+ 12164 12137
= 12165 0
* 126 9
* 3084 181
= 12168 0
* 20 9
* 125 181
= 12171 0
+ 12164 1
= 0 12173
add0 12086
law 12175
refl 12149
law 12177
subst 12174 12149 12086 12176 12178
= 0 12164
refl 12086
law 12181
subst 12180 12086 12170 1178 12182
subst 12172 12086 12149 12179 12183
* 0 181
= 12168 12185
refl 12167
law 12187
subst 12186 126 20 1178 12188
subst 12169 12170 12149 12184 12189
+ 894 125
+ 67 12191
+ 0 12192
= 0 12168
* 3199 2614
* 3190 2615
= 12196 0
+ 0 67
+ 12198 12191
+ 8 887
+ 12200 0
+ 8 12130
= 12201 12202
spec 26 0 1178
spec 25 67 12204
spec 12203 12191 12205
* 0 2614
* 125 2614
+ 12207 12208
* 8 2615
* 140 2615
+ 12210 12211
= 12212 0
+ 12198 12208
+ 12200 12211
= 12215 12201
= 12211 0
+ 125 894
spec 6593 894 6594
+ 6127 161
+ 6083 159
= 12221 0
+ 125 161
+ 140 159
= 12224 141
refl 12223
law 12226
subst 12225 161 894 6424 12227
= 12221 6573
refl 12220
law 12230
subst 12229 6127 125 6129 12231
subst 12222 12223 12218 12228 12232
* 140 263
+ 6083 472
= 12234 12235
* 436 11
+ 437 439
= 12237 12238
all 12239
spec 77 125 1178
spec 12240 54 12241
spec 12236 8 12242
subst 12217 12220 12218 12233 12243
subst 12217 12218 12191 12219 12244
refl 12214
law 12246
subst 12216 12208 12191 12245 12247
+ 0 12211
= 12212 12249
= 12210 0
+ 55 67
+ 2146 887
+ 0 887
= 12253 12254
spec 56 0 1178
refl 12252
law 12257
subst 12255 55 0 12256 12258
* 8 263
+ 2146 62
= 12260 12261
spec 77 0 1178
spec 76 54 12263
spec 12262 8 12264
subst 12251 12252 12198 12259 12265
refl 12209
law 12267
subst 12250 12207 12198 12266 12268
subst 12213 12214 12199 12248 12269
* 3190 0
+ 62 472
= 12271 12272
spec 83 0 1178
spec 82 125 12274
spec 12273 2614 12275
subst 12197 12209 12199 12270 12276
subst 12197 12199 12193 12206 12277
* 3199 9
* 3190 181
= 12280 12271
refl 12279
law 12282
subst 12281 9 2614 11596 12283
spec 6593 0 6594
subst 12186 126 3199 12285 12188
subst 12169 12279 12195 12284 12286
subst 12169 12195 12193 12278 12287
subst 12194 12167 12193 12288 12188
+ 12191 12198
+ 747 140
+ 12291 12200
= 12292 0
+ 67 125
+ 0 12294
+ 894 12295
+ 887 140
+ 8 12297
+ 747 12298
= 12299 0
+ 894 12294
+ 0 12301
+ 747 12297
+ 8 12303
= 12304 11
+ 747 12130
+ 887 6417
= 12306 12307
+ 1285 11
+ 1285 0
+ 8 12310
= 12309 12311
all 12312
spec 37 894 1178
spec 12313 67 12314
spec 12308 125 12315
refl 12302
law 12317
subst 12305 12301 12192 12316 12318
+ 747 11
+ 8 6417
= 12320 12321
spec 12313 0 12314
spec 12322 12294 12323
subst 12300 12302 12193 12319 12324
+ 125 12198
+ 894 12326
+ 140 12200
+ 747 12328
= 12329 6417
= 12328 0
+ 125 67
+ 0 12332
+ 140 887
+ 8 12334
= 12335 11
spec 6593 67 6594
refl 12333
law 12338
subst 12336 12332 12294 12337 12339
+ 140 11
+ 8 141
= 12341 12342
+ 436 11
+ 8 1023
= 12344 12345
all 12346
spec 37 125 1178
spec 12347 0 12348
spec 12343 67 12349
subst 12331 12333 12295 12340 12350
refl 12327
law 12352
subst 12330 12326 12295 12351 12353
+ 12291 0
+ 747 141
= 12355 12356
+ 1285 8
+ 12358 0
= 12359 12309
all 12360
spec 26 894 1178
spec 12361 125 12362
spec 12357 12198 12363
subst 12293 12327 12296 12354 12364
subst 12293 12296 12193 12325 12365
+ 12191 12119
+ 12291 12137
= 12368 12355
= 12137 0
= 12137 62
subst 12371 9 2614 11596 12142
subst 12370 12207 12198 12266 12372
refl 12367
law 12374
subst 12369 12119 12198 12373 12375
= 12165 12151
= 12164 0
= 12164 472
subst 12379 9 2614 11596 12182
subst 12378 12208 12191 12245 12380
refl 12148
law 12382
subst 12377 12086 12191 12381 12383
subst 12166 12367 12290 12376 12384
subst 12166 12290 12193 12366 12385
subst 12166 12193 12167 12289 12386
subst 12166 12167 12149 12190 12387
mp 12150 12163 12388
mp 12120 12147 12389
mp 5986 1178 12390
intro 12391
gen 12392
mp 129 1178 12393
intro 12394
dne 12395
intro 12396
intro 12397
gen 12398
gen 12399
gen 12400
mp 240 12118 12401
intro 12402
+ 8 206
= 12404 1
= 206 1
imp 12405 12406
imp 230 12407
all 12408
= 2 1
imp 12410 3058
ind 230
mp 12411 12412 9833
= 12 1
nz 11
law 12415
+ 20 9
= 0 12417
addS 8 0
law 12419
refl 12404
law 12421
subst 12418 12404 12 12420 12422
subst 2907 12404 1 1178 12423
mp 12414 12416 12424
intro 12425
dne 12426
intro 12427
intro 12428
gen 12429
mp 12409 12413 12430
gen 12431
mp 232 12403 12432
intro 12433
= 182 20
imp 12435 92
all 12436
imp 12437 92
spec 194 8 1178
spec 11611 0 11612
spec 8297 8 12440
imp 614 2320
imp 134 12442
spec 223 8 1178
spec 12443 0 12444
mp 121 12445 1178
mp 200 12446 1178
mp 199 12441 12447
mp 217 12448 1178
mp 12438 12439 12449
intro 12450
dne 12451
intro 12452
intro 12453
gen 12454
gen 12455
mp 228 12434 12456
intro 12457
mp 205 12041 1178
spec 965 0 1178
+ 570 8
= 12461 0
= 0 146
refl 148
law 12464
subst 12463 148 20 1178 12465
subst 313 20 148 12466 5991
= 12461 141
+ 54 3199
+ 125 206
+ 140 9
= 0 12471
= 12471 0
+ 125 263
+ 140 2614
= 12475 0
+ 54 126
+ 54 3084
= 12478 263
refl 12477
law 12480
subst 12479 126 3199 12285 12481
+ 140 263
+ 54 141
= 12483 12484
spec 12347 54 12348
spec 12485 0 12486
subst 12476 12477 12469 12482 12487
= 12471 141
refl 12470
law 12490
subst 12489 206 263 6993 12491
subst 12473 12474 12469 12488 12492
subst 12472 12470 12469 12493 12491
+ 2703 0
+ 3936 8
= 12496 0
+ 3936 0
= 12498 12484
+ 2614 0
= 12500 2908
all 12501
spec 26 54 1178
spec 12502 125 12503
spec 12499 0 12504
subst 12497 12477 12469 12482 12505
= 12461 16
refl 592
law 12508
subst 12507 275 2703 6612 12509
subst 12462 12495 12469 12506 12510
subst 12462 12469 12470 12494 12511
subst 12468 206 8 11723 12512
subst 12462 148 20 12467 12513
mp 956 12460 12514
intro 12515
mp 967 1178 12516
intro 12517
gen 12518
mp 209 12459 12519
intro 12520
dne 12521
mp 959 1178 12522
intro 12523
= 125 126
= 0 4156
refl 3896
law 12527
subst 12526 3896 20 3898 12528
subst 12525 1 0 7261 12529
subst 2729 28 8 1178 12530
mp 40 1178 12531
intro 12532
dne 12533
mp 959 1178 12534
intro 12535
mp 205 12524 12536
intro 12537
dne 12538
mp 959 1178 12539
intro 12540
gen 12541
mp 120 1178 12542
intro 12543
dne 12544
intro 12545
intro 12546
gen 12547
gen 12548
mp 224 12458 12549
intro 12550
= 11 181
imp 12552 92
all 12553
imp 12554 92
imp 911 12555
all 12556
imp 219 12557
all 12558
imp 115 92
imp 12560 246
all 12561
ind 219
mp 115 1178 7333
intro 12564
dne 12565
intro 12566
gen 12567
mp 12562 12563 12568
= 11 570
imp 12570 92
all 12571
imp 12572 92
spec 188 0 1178
spec 187 20 12574
spec 12081 0 1178
imp 5026 9179
spec 188 20 1178
spec 12577 0 12578
mp 134 12579 1178
subst 5929 206 8 11723 12580
mp 959 1178 12581
intro 12582
mp 5124 12576 12583
mp 2325 12575 12584
subst 12573 206 8 11723 12585
mp 8199 1178 12586
intro 12587
gen 12588
mp 209 12459 12589
intro 12590
dne 12591
mp 12555 1178 12592
intro 12593
= 11 275
imp 12595 92
all 12596
imp 12597 92
spec 115 9 1178
subst 12598 1 0 7261 12599
mp 12555 1178 12600
intro 12601
mp 205 12594 12602
intro 12603
dne 12604
intro 12605
gen 12606
intro 12607
gen 12608
mp 12559 12569 12609
mp 220 12551 12610
intro 12611
imp 12406 92
= 9 206
imp 12614 92
all 12615
imp 12616 92
imp 12613 12617
imp 211 12618
all 12619
imp 3058 92
= 1 206
imp 12622 92
all 12623
imp 12624 92
imp 12621 12625
ind 211
mp 3058 1178 3064
intro 12628
dne 12629
intro 12630
mp 12626 12627 12631
= 206 206
spec 12615 0 1178
refl 206
law 12635
mp 12633 12634 12636
intro 12637
intro 12638
intro 12639
gen 12640
mp 12620 12632 12641
mp 212 12612 12642
intro 12643
mp 199 12441 1178
subst 338 8 0 1178 7241
mp 3154 5983 12646
mp 217 12645 12647
mp 12438 12439 12648
intro 12649
intro 12650
gen 12651
gen 12652
mp 203 12644 12653
intro 12654
nz 0
law 12656
= 12404 2775
= 2400 2
= 9 1
imp 12659 12660
+ 0 181
= 12662 16
= 181 8
imp 12663 12664
all 12665
spec 49 206 1178
spec 12666 1 12667
spec 12661 8 12668
= 12417 0
+ 181 8
= 12671 0
= 0 3896
refl 2775
law 12674
subst 12673 2775 8 2777 12675
subst 12672 8 2775 12676 1178
+ 54 16
= 0 12671
+ 2615 8
= 12680 0
= 2909 263
refl 2908
law 12683
subst 12682 11 16 11143 12684
+ 2615 0
+ 54 28
= 12686 12687
spec 12502 8 12503
spec 12688 0 12689
subst 12681 2908 12678 12685 12690
= 12671 16
refl 10
law 12693
subst 12692 9 2614 11596 12694
subst 12672 12500 12678 12691 12695
subst 12679 10 12678 12696 12694
+ 8 263
+ 20 2614
= 12699 0
+ 20 263
= 12701 12687
+ 125 11
+ 8 126
= 12703 12704
all 12705
spec 37 8 1178
spec 12706 54 12707
spec 12702 0 12708
subst 12700 2908 12678 12685 12709
= 12417 28
subst 12711 206 263 6993 12422
subst 12670 12698 12678 12710 12712
subst 12670 12678 10 12697 12713
subst 12670 10 2775 12677 12714
mp 12658 12669 12715
mp 12406 12657 12716
mp 92 1178 12717
intro 12718
gen 12719
mp 192 1178 12720
intro 12721
dne 12722
intro 12723
gen 12724
mp 195 12655 12725
intro 12726
spec 9209 0 1178
+ 275 8
= 12729 206
= 0 148
refl 28
law 12732
subst 12731 28 8 1178 12733
subst 338 8 28 12734 7241
= 12729 0
+ 54 45
s 28
s 148
= 0 12739
= 12739 0
+ 45 54
+ 10681 54
= 12743 0
+ 0 2615
= 12698 2908
spec 37 0 1178
spec 36 54 12747
spec 12746 20 12748
+ 0 11528
+ 8 6591
= 12751 11
spec 10716 54 10717
refl 12750
law 12754
subst 12752 11528 2615 12753 12755
+ 10681 0
= 12757 12704
spec 25 20 12204
spec 12758 54 12759
subst 12744 12750 12745 12756 12760
subst 12744 12745 12737 12749 12761
s 45
= 0 12743
+ 45 1
s 12765
+ 10681 1
s 12767
= 12768 206
add0 45
law 12770
refl 12766
law 12772
subst 12769 12765 45 12771 12773
addS 45 1
law 12775
subst 12744 12766 12763 12774 12776
refl 12742
law 12778
subst 12764 12742 12763 12777 12779
= 12739 206
refl 12738
law 12782
subst 12781 28 45 10718 12783
subst 12741 12763 12742 12780 12784
subst 12741 12742 12737 12762 12785
subst 12740 12738 12737 12786 12783
+ 2703 8
= 12788 0
+ 54 148
= 12790 263
refl 12687
law 12792
subst 12791 28 45 10718 12793
= 12495 12477
spec 12502 20 12503
spec 12795 0 12796
subst 12789 12687 12737 12794 12797
= 12729 16
= 0 6591
= 6591 0
= 6599 206
refl 11585
law 12803
subst 12802 3896 20 3898 12804
addS 20 1
law 12806
subst 12801 11585 181 12805 12807
refl 11528
law 12809
subst 12800 11528 181 12808 12810
subst 2575 11528 2615 12753 12811
refl 182
law 12813
subst 12799 181 2615 12812 12814
subst 12736 12686 12737 12798 12815
subst 12736 12737 12738 12787 12816
subst 12730 28 8 12735 12817
mp 183 12728 12818
intro 12819
mp 9211 1178 12820
intro 12821
gen 12822
mp 120 1178 12823
intro 12824
dne 12825
intro 12826
gen 12827
gen 12828
mp 189 12727 12829
intro 12830
spec 143 0 1178
+ 126 8
= 12833 21
= 11174 126
= 3084 125
imp 12835 12836
= 5038 11
= 5037 8
imp 12838 12839
all 12840
spec 43 126 1178
spec 12841 20 12842
spec 12837 8 12843
+ 3084 20
= 12845 0
+ 0 10681
+ 146 8
= 0 12848
= 12848 0
+ 10974 8
= 12851 0
+ 8 3199
spec 12706 0 12707
spec 35 125 12854
+ 20 3084
= 12856 28
refl 12704
law 12858
subst 12857 126 3199 12285 12859
+ 10974 0
+ 20 141
= 12861 12862
= 172 12703
all 12864
spec 26 8 1178
spec 12865 125 12866
spec 12863 0 12867
subst 12852 12704 12853 12860 12868
subst 12852 12853 12847 12855 12869
= 12848 16
refl 172
law 12872
subst 12871 148 10681 10999 12873
subst 12850 12757 12847 12870 12874
subst 12849 172 12847 12875 12873
+ 0 148
+ 8 146
= 12878 11
refl 12877
law 12880
subst 12879 148 10681 10999 12881
= 5916 12342
spec 25 125 12204
spec 12883 8 12884
subst 4597 12877 12847 12882 12885
= 12845 45
refl 12833
law 12888
subst 12887 126 3199 12285 12889
subst 12846 3200 12847 12886 12890
subst 12846 12847 172 12876 12891
subst 12846 172 21 1178 12892
mp 12834 12844 12893
mp 127 12832 12894
intro 12895
mp 145 1178 12896
intro 12897
gen 12898
mp 175 1178 12899
intro 12900
dne 12901
intro 12902
gen 12903
gen 12904
gen 12905
mp 180 12831 12906
intro 12907
= 6502 159
imp 12909 92
all 12910
imp 12911 92
= 6514 1114
imp 12913 92
all 12914
imp 12915 92
+ 894 472
+ 1114 12917
= 12918 159
spec 12914 12917 1178
+ 747 67
+ 1290 12921
= 12922 7513
+ 728 20
= 0 12924
refl 11184
law 12926
subst 12925 11184 140 1178 12927
subst 8749 140 11184 12928 9331
* 12924 8
+ 747 12930
+ 1290 12931
* 12924 0
= 12932 12933
= 0 3084
refl 126
law 12936
subst 12935 126 20 1178 12937
subst 313 20 126 12938 5991
= 12932 0
+ 894 1285
+ 1308 12941
+ 67 12942
* 11184 126
* 12924 3084
= 0 12945
= 12945 0
+ 8 436
* 12948 3199
+ 20 728
* 12950 3190
= 12951 0
+ 67 894
+ 1308 1285
+ 12953 12954
+ 887 747
+ 1566 1288
+ 12956 12957
= 12958 0
+ 894 12954
+ 67 12960
+ 747 12957
+ 887 12962
= 12963 12130
+ 747 6824
+ 1566 6417
= 12965 12966
spec 12313 1308 12314
spec 12967 1285 12968
refl 12961
law 12970
subst 12964 12960 12942 12969 12971
+ 12956 0
= 12973 12307
+ 752 8
+ 12975 0
+ 752 11
= 12976 12977
all 12978
spec 26 67 1178
spec 12979 894 12980
spec 12974 12954 12981
subst 12959 12961 12943 12972 12982
* 8 3199
* 436 3199
+ 12984 12985
* 20 3190
* 728 3190
+ 12987 12988
= 12989 0
+ 12953 12985
+ 12956 12988
= 12992 12973
= 12988 0
+ 439 1114
+ 1359 1290
= 12996 0
+ 1308 1114
+ 1566 1290
= 12999 6824
refl 12998
law 13001
subst 13000 1114 1285 1295 13002
+ 0 1290
= 12996 13004
refl 12995
law 13006
subst 13005 439 1308 1569 13007
subst 12997 12998 12954 13003 13008
* 728 11
+ 1359 936
= 13010 13011
spec 11441 0 11442
spec 13012 125 13013
subst 12994 12995 12954 13009 13014
refl 12991
law 13016
subst 12993 12985 12954 13015 13017
+ 0 12988
= 12989 13019
= 12987 0
+ 62 894
+ 72 747
= 13023 6418
refl 13022
law 13025
subst 13024 62 67 1682 13026
* 125 11
+ 161 319
= 13028 13029
all 13030
spec 77 8 1178
spec 13031 0 13032
spec 75 125 13033
subst 13021 13022 12953 13027 13034
refl 12986
law 13036
subst 13020 12984 12953 13035 13037
subst 12990 12991 12955 13018 13038
* 12950 0
+ 73 936
= 13040 13041
* 148 0
+ 319 62
= 13043 13044
all 13045
spec 83 8 1178
spec 13046 436 13047
spec 13042 3199 13048
subst 12952 12986 12955 13039 13049
subst 12952 12955 12943 12983 13050
* 12948 126
* 12950 3084
= 13053 13040
refl 13052
law 13055
subst 13054 126 3199 12285 13056
* 0 3084
= 12945 13058
spec 10783 8 10784
refl 12944
law 13061
subst 13059 11184 12948 13060 13062
subst 12947 13052 12949 13057 13063
subst 12947 12949 12943 13051 13064
subst 12946 12944 12943 13065 13062
+ 1308 894
+ 67 13067
+ 1285 13068
+ 1566 747
+ 887 13070
+ 1288 13071
= 13072 0
+ 1285 13067
+ 67 13074
+ 1288 13070
+ 887 13076
= 13077 12130
= 13076 0
+ 1285 894
+ 1308 13080
+ 1288 747
+ 1566 13082
= 13083 6824
+ 1288 0
+ 0 1288
= 13085 13086
spec 18 1285 1178
spec 13087 894 13088
refl 13081
law 13090
subst 13084 13080 12941 13089 13091
+ 1288 6824
+ 1566 13085
= 13093 13094
+ 7810 11
+ 7810 0
+ 8 13097
= 13096 13098
all 13099
spec 37 1285 1178
spec 13100 1308 13101
spec 13095 894 13102
subst 13079 13081 12942 13092 13103
refl 13075
law 13105
subst 13078 13074 12942 13104 13106
+ 1288 12130
+ 887 13085
= 13108 13109
spec 13100 67 13101
spec 13110 13067 13111
subst 13073 13075 12943 13107 13112
* 11184 0
+ 894 13114
+ 1285 13115
+ 1288 12931
= 13117 13085
= 12931 0
+ 67 1308
+ 894 13120
+ 887 1566
+ 747 13122
= 13123 0
+ 894 1308
+ 67 13125
+ 747 1566
+ 887 13127
= 13128 12130
spec 6419 1308 6420
refl 13126
law 13131
subst 13129 13125 13067 13130 13132
spec 12308 1308 12315
subst 13124 13126 13068 13133 13134
= 12931 6417
= 12930 0
* 12948 0
* 12950 8
= 13139 0
+ 62 439
+ 72 1359
= 13142 0
+ 67 439
+ 887 1359
= 13145 12130
refl 13144
law 13147
subst 13146 439 1308 1569 13148
= 13142 11410
refl 13141
law 13151
subst 13150 62 67 1682 13152
subst 13143 13144 13120 13149 13153
spec 13042 0 13048
subst 13140 13141 13120 13154 13155
= 12930 67
refl 13114
law 13158
subst 13157 11184 12948 13060 13159
subst 13137 13138 13120 13156 13160
refl 13115
law 13162
subst 13136 13114 13120 13161 13163
subst 13119 13121 13068 13135 13164
refl 13116
law 13166
subst 13118 13115 13068 13165 13167
+ 0 12931
= 12932 13169
+ 1114 13115
refl 13171
law 13172
subst 13170 1114 1285 1295 13173
subst 12940 13116 13069 13168 13174
subst 12940 13069 12943 13113 13175
subst 12940 12943 12944 13066 13176
subst 12934 126 20 12939 13177
subst 12923 11184 140 12929 13178
mp 12919 12920 13179
intro 13180
mp 12916 1178 13181
intro 13182
gen 13183
mp 129 1178 13184
intro 13185
dne 13186
mp 12912 1178 13187
intro 13188
gen 13189
mp 144 1178 13190
intro 13191
dne 13192
intro 13193
intro 13194
gen 13195
gen 13196
gen 13197
gen 13198
mp 171 12908 13199
intro 13200
+ 436 125
+ 13202 0
= 13203 146
imp 13204 92
all 13205
imp 13206 92
+ 728 140
+ 13208 0
= 13209 13202
imp 13210 92
all 13211
imp 13212 92
+ 13202 11
= 13214 146
spec 13211 11 1178
+ 13208 21
= 13217 3199
+ 12924 0
= 13217 13219
= 13217 0
+ 125 436
+ 8 13222
+ 0 13223
+ 11184 126
+ 12924 3084
= 0 13226
= 13226 0
+ 12948 3199
+ 12950 3190
= 13230 0
+ 0 13222
+ 8 13232
spec 35 13222 12854
+ 436 3199
+ 8 13235
+ 728 3190
+ 20 13237
= 13238 28
= 13237 0
+ 0 13202
+ 8 13208
= 13242 11
spec 10783 125 10784
refl 13241
law 13245
subst 13243 13202 13222 13244 13246
+ 1071 11
+ 8 6852
= 13248 13249
all 13250
spec 37 436 1178
spec 13251 0 13252
spec 6903 125 13253
subst 13240 13241 13232 13247 13254
refl 13236
law 13256
subst 13239 13235 13232 13255 13257
+ 12950 0
+ 20 6901
= 13259 13260
spec 12865 436 12866
spec 13261 3199 13262
subst 13231 13236 13233 13258 13263
subst 13231 13233 13224 13234 13264
+ 12948 126
+ 12950 3084
= 13267 13259
refl 13266
law 13269
subst 13268 126 3199 12285 13270
+ 0 3084
= 13226 13272
refl 13225
law 13274
subst 13273 11184 12948 13060 13275
subst 13228 13266 13229 13271 13276
subst 13228 13229 13224 13265 13277
subst 13227 13225 13224 13278 13275
+ 13222 16
+ 140 728
+ 13281 3254
= 13282 0
+ 0 12948
+ 125 13284
+ 8 12950
+ 140 13286
= 13287 0
+ 125 12948
+ 0 13289
+ 140 12950
+ 8 13291
= 13292 11
+ 140 28
= 13294 12862
spec 12347 8 12348
spec 13295 436 13296
refl 13290
law 13298
subst 13293 13289 13223 13297 13299
spec 12343 12948 12349
subst 13288 13290 13224 13300 13301
+ 436 16
+ 125 13303
+ 728 3254
+ 140 13305
= 13306 141
= 13305 0
+ 0 11184
+ 8 12924
= 13310 11
refl 13309
law 13312
subst 13311 11184 12948 13060 13313
spec 6903 8 13253
subst 13308 13309 13284 13314 13315
refl 13304
law 13317
subst 13307 13303 13284 13316 13318
+ 13281 0
+ 140 6901
= 13320 13321
= 11185 12344
all 13323
spec 26 125 1178
spec 13324 436 13325
spec 13322 16 13326
subst 13283 13304 13285 13319 13327
subst 13283 13285 13224 13302 13328
+ 13222 11
+ 13281 21
= 13331 13320
refl 13330
law 13333
subst 13332 11 16 11143 13334
+ 0 21
= 13217 13336
refl 13214
law 13338
subst 13337 13202 13222 13244 13339
subst 13221 13330 13280 13335 13340
subst 13221 13280 13224 13329 13341
subst 13221 13224 13225 13279 13342
subst 13220 126 20 12939 13343
subst 13218 11184 140 12929 13344
mp 13215 13216 13345
intro 13346
mp 13213 1178 13347
intro 13348
gen 13349
mp 129 1178 13350
intro 13351
dne 13352
mp 13207 1178 13353
intro 13354
gen 13355
mp 144 1178 13356
intro 13357
dne 13358
intro 13359
intro 13360
gen 13361
gen 13362
gen 13363
gen 13364
mp 158 13201 13365
intro 13366
= 12341 20
spec 5034 11 1178
+ 436 21
= 13370 0
= 13370 16
= 0 5037
refl 3084
law 13374
subst 13373 3084 125 1178 13375
subst 6116 125 3084 13376 6118
+ 0 3190
+ 5037 8
= 0 13379
= 13379 0
= 4983 0
+ 8 6592
spec 35 140 12854
+ 20 11184
= 13385 28
spec 6806 0 6807
refl 12342
law 13388
subst 13386 141 6592 13387 13389
+ 20 1023
= 5921 13391
spec 12865 140 12866
spec 13392 0 13393
subst 13382 12342 13383 13390 13394
subst 13382 13383 13378 13384 13395
= 13379 16
spec 6806 8 6807
refl 11174
law 13399
subst 13397 3084 3190 13398 13400
subst 13381 5916 13378 13396 13401
subst 13380 11174 13378 13402 13400
+ 140 16
+ 436 3254
= 13405 0
+ 8 5037
= 13407 11
refl 13272
law 13409
subst 13408 3084 3190 13398 13410
spec 6904 0 6905
spec 12346 8 13412
subst 13406 13272 13378 13411 13413
= 13370 1023
refl 12341
law 13416
subst 13415 11 16 11143 13417
subst 13371 13404 13378 13414 13418
subst 13371 13378 11174 13403 13419
subst 13372 3084 125 13377 13420
subst 13371 126 20 12939 13421
mp 13368 13369 13422
intro 13423
mp 5036 1178 13424
intro 13425
gen 13426
mp 129 1178 13427
intro 13428
dne 13429
mp 7397 1178 13430
intro 13431
gen 13432
mp 129 1178 13433
intro 13434
dne 13435
intro 13436
intro 13437
gen 13438
gen 13439
gen 13440
mp 139 13367 13441
intro 13442
= 2775 0
spec 119 1 1178
= 3896 0
subst 13446 8 0 1178 2777
mp 13444 13445 13447
intro 13448
intro 13449
gen 13450
gen 13451
mp 124 13443 13452
intro 13453
spec 113 0 1178
mp 6 13455 6961
intro 13456
gen 13457
mp 116 13454 13458
intro 13459
spec 108 1 1178
mp 3 13461 2587
intro 13462
gen 13463
mp 111 13460 13464
intro 13465
* 0 1
= 13467 1
spec 103 1 1178
mul0 0
law 13470
mp 13468 13469 13471
intro 13472
gen 13473
mp 106 13466 13474
intro 13475
spec 98 0 1178
mp 59 13477 2606
intro 13478
gen 13479
mp 101 13476 13480
intro 13481
spec 93 54 1178
mp 56 13483 12256
intro 13484
gen 13485
mp 96 13482 13486
intro 13487
* 72 206
* 20 234
= 13489 13490
imp 87 13491
all 13492
* 62 1
* 8 13467
= 13494 13495
ind 87
* 72 1
= 13498 0
= 7348 73
= 0 9819
refl 13467
law 13502
subst 13501 13467 1 13471 13503
refl 9819
law 13505
subst 13500 1 13467 13504 13506
= 0 7348
mul0 8
law 13509
subst 13508 9819 1 13510 13506
subst 2885 9819 13495 13507 13511
mul0 62
law 13513
subst 13499 1 13495 13512 13514
mp 13496 13497 13515
* 539 9
= 13517 0
+ 85 72
* 539 8
+ 13520 539
= 13521 0
+ 86 72
* 125 72
+ 13524 539
= 13525 0
+ 62 8
* 20 13527
+ 72 20
* 125 13529
= 13530 319
= 0 12170
mulS 8 0
law 13533
refl 234
law 13535
subst 13532 234 13527 13534 13536
refl 13528
law 13538
subst 13531 13527 234 13537 13539
= 0 13530
* 125 298
+ 13524 319
= 13542 13543
* 140 11
+ 470 472
= 13545 13546
all 13547
spec 77 20 1178
spec 13548 62 13549
spec 13544 8 13550
subst 13541 13528 13523 13551 13539
subst 13526 13528 13490 13540 13552
+ 0 539
= 13521 13554
refl 13519
law 13556
subst 13555 85 86 1178 13557
subst 13522 13523 13490 13553 13558
mulS 72 0
law 13560
subst 13518 13519 13490 13559 13561
intro 13562
gen 13563
mp 13493 13516 13564
gen 13565
gen 13566
mp 90 13488 13567
intro 13568
* 915 8
= 13570 0
* 0 21
* 8 915
= 13573 0
+ 1679 67
+ 894 887
= 13576 0
+ 73 67
+ 161 887
= 13579 6771
spec 69 0 1178
spec 68 8 13581
refl 13578
law 13583
subst 13580 67 62 13582 13584
= 13576 12254
spec 68 20 13581
refl 13575
law 13588
subst 13586 1679 73 13587 13589
subst 13577 13578 80 13585 13590
* 8 126
+ 894 62
= 13592 13593
spec 76 20 12263
spec 13594 8 13595
subst 13574 13575 80 13591 13596
* 915 0
* 0 915
= 13598 13599
spec 69 21 1178
spec 13600 0 13601
subst 13571 13572 80 13597 13602
gen 13603
gen 13604
gen 13605
mp 84 13569 13606
intro 13607
* 20 12404
+ 72 233
= 13609 13610
imp 75 13611
all 13612
* 8 2
+ 62 9819
= 13614 13615
ind 75
* 20 2775
= 13618 0
= 72 0
+ 62 1
+ 72 1
= 13622 298
refl 13621
law 13624
subst 13623 1 9819 13511 13625
= 0 13622
add0 62
law 13628
subst 13627 13621 62 13629 13625
subst 13620 13621 13615 13626 13630
= 13618 73
refl 13614
law 13633
subst 13632 2 0 2587 13634
subst 13619 62 13615 13631 13635
mp 13616 13617 13636
* 125 12417
= 13638 0
* 20 12
* 125 2352
= 13641 0
+ 71 20
* 125 21
+ 13644 125
= 13645 0
+ 74 20
+ 539 161
+ 13648 125
= 13649 0
+ 73 20
+ 72 13651
+ 161 125
+ 539 13653
= 13654 540
mulS 20 0
law 13656
subst 12087 233 13651 13657 12089
refl 13652
law 13659
subst 13655 13651 233 13658 13660
+ 13648 0
+ 539 6771
= 13662 13663
+ 8941 0
+ 597 11
= 13665 13666
all 13667
spec 26 72 1178
spec 13668 73 13669
spec 13664 20 13670
subst 13650 13652 13610 13661 13671
= 13645 3199
refl 13643
law 13674
subst 13673 71 74 1178 13675
subst 13646 13647 13610 13672 13676
mulS 20 11
law 13678
subst 13642 13643 13610 13677 13679
= 13638 319
refl 13609
law 13682
subst 13681 12404 12 12420 13683
subst 13639 13640 13610 13680 13684
intro 13685
gen 13686
mp 13613 13637 13687
gen 13688
gen 13689
mp 78 13608 13690
intro 13691
* 206 8
= 234 13693
imp 68 13694
all 13695
= 13467 51
ind 68
= 9819 0
subst 7279 51 1 2789 7281
subst 13699 1 51 13700 13471
mp 13697 13698 13701
= 12170 0
= 13529 0
+ 67 8
* 9 20
= 0 13706
spec 65 0 1178
spec 64 8 13708
refl 13693
law 13710
subst 13707 13693 13705 13709 13711
= 13529 45
refl 13527
law 13714
subst 13713 62 67 1178 13715
subst 13704 13705 13693 13712 13716
subst 13703 13527 13693 13717 13534
intro 13718
gen 13719
mp 13696 13702 13720
gen 13721
mp 70 13692 13722
intro 13723
* 9 206
+ 234 206
= 13725 13726
imp 64 13727
all 13728
+ 13467 1
= 11857 13730
ind 64
= 11861 0
+ 9819 1
= 0 13734
add0 13467
law 13736
refl 13730
law 13738
subst 13735 13730 13467 13737 13739
subst 2885 13467 13730 13740 13504
subst 13733 1 13730 13741 11865
mp 13731 13732 13742
* 181 9
= 13744 0
+ 9224 181
= 13746 0
+ 63 9
+ 72 8
+ 13749 181
= 13750 0
+ 63 8
s 13752
+ 13749 20
s 13754
= 13755 0
+ 13527 0
s 13757
+ 13529 8
s 13759
= 13760 0
+ 13527 206
+ 13529 9
= 13763 2400
refl 13762
law 13765
subst 13764 13527 234 13537 13766
= 0 13763
addS 13527 0
law 13769
subst 13768 13762 13758 13770 13766
subst 13761 13762 13726 13767 13771
= 13755 206
+ 13749 0
+ 298 8
= 13774 13775
+ 8878 0
+ 540 8
= 13777 13778
all 13779
spec 32 62 1178
spec 13780 0 13781
spec 13776 8 13782
refl 13753
law 13784
subst 13773 13752 13757 13783 13785
subst 13756 13758 13726 13772 13786
addS 63 8
law 13788
subst 13751 13753 13726 13787 13789
= 13746 12662
subst 13791 61 63 1178 11992
subst 13747 13748 13726 13790 13792
mulS 9 0
law 13794
subst 13745 11990 13726 13793 13795
intro 13796
gen 13797
mp 13729 13743 13798
gen 13799
mp 66 13724 13800
intro 13801
* 54 206
= 13803 206
imp 59 13804
all 13805
* 54 1
= 13807 1
ind 59
mul0 54
law 13810
mp 13808 13809 13811
* 54 9
= 13813 0
= 2410 0
s 2688
s 2619
= 13817 0
s 58
s 2409
= 13820 206
refl 13819
law 13822
subst 13821 58 0 1178 13823
= 13817 206
add0 58
law 13826
refl 13816
law 13828
subst 13825 2688 58 13827 13829
subst 13818 13819 206 13824 13830
addS 58 1
law 13832
subst 13815 13816 206 13831 13833
mulS 54 0
law 13835
subst 13814 2509 206 13834 13836
intro 13837
gen 13838
mp 13806 13812 13839
mp 60 13802 13840
intro 13841
= 2146 0
+ 13467 0
+ 9819 8
= 13845 0
= 13845 16
refl 13844
law 13848
subst 13847 13467 1 13471 13849
subst 13846 5 0 6961 13850
mulS 0 1
law 13852
subst 13843 13844 0 13851 13853
gen 13854
mp 57 13842 13855
intro 13856
* 1 206
= 13858 1
imp 52 13859
all 13860
* 1 1
= 13862 1
ind 52
mul0 1
law 13865
mp 13863 13864 13866
* 1 9
= 13868 0
= 2415 0
add0 51
law 13871
subst 13870 51 1 1178 13872
mulS 1 0
law 13874
subst 13869 2508 1 13873 13875
intro 13876
gen 13877
mp 13861 13867 13878
mp 53 13857 13879
intro 13880
= 126 28
imp 13882 5986
= 141 11
imp 13884 3035
all 13885
spec 43 20 1178
spec 13886 8 13887
spec 13883 0 13888
= 148 0
= 10681 0
spec 17 8 6976
subst 13891 16 11 13892 1178
subst 13890 45 11 13893 10718
mp 39 13889 13894
intro 13895
gen 13896
gen 13897
gen 13898
mp 50 13881 13899
intro 13900
+ 20 206
= 13902 12404
imp 13903 40
imp 41 13904
all 13905
= 2775 2
imp 13907 117
ind 41
subst 13446 2 0 2587 1178
subst 613 2775 0 13910 12676
intro 13911
mp 13908 13909 13912
= 12738 12
inj 28 11
law 13915
+ 125 9
= 13917 0
subst 13918 12404 12 12420 1178
= 0 13917
addS 20 0
law 13921
refl 13902
law 13923
subst 13920 13902 12738 13922 13924
subst 12741 13902 12 13919 13925
mp 13914 13916 13926
mp 39 1178 13927
intro 13928
intro 13929
gen 13930
mp 13906 13913 13931
gen 13932
gen 13933
mp 44 13901 13934
intro 13935
+ 125 21
= 13937 0
+ 915 8
= 13939 0
+ 20 126
= 4973 13941
spec 12865 20 12866
spec 13942 0 13943
= 13939 16
spec 10716 8 10717
refl 22
law 13947
subst 13945 21 3254 13946 13948
subst 13940 5136 34 13944 13949
= 0 13939
+ 125 28
= 3083 13952
= 11174 12341
all 13954
spec 26 20 1178
spec 13955 8 13956
spec 13953 0 13957
subst 13951 22 23 13958 13948
subst 13938 22 34 13950 13959
gen 13960
gen 13961
gen 13962
mp 38 13936 13963
intro 13964
+ 20 16
+ 148 20
= 0 13967
spec 13955 0 13956
spec 12864 8 13969
refl 29
law 13971
subst 13968 29 13966 13970 13972
= 13937 126
refl 23
law 13975
subst 13974 11 16 11143 13976
subst 13938 13966 29 13973 13977
subst 13940 23 29 13978 13958
gen 13979
gen 13980
gen 13981
mp 33 13965 13982
intro 13983
+ 21 206
+ 20 12404
= 13985 13986
imp 24 13987
all 13988
+ 11 1
+ 8 2
= 13990 13991
ind 24
+ 21 1
= 13994 0
= 21 28
= 0 2775
refl 2
law 13998
subst 13997 2 0 2587 13999
refl 11
law 14001
subst 13996 0 2 14000 14002
add0 11
law 14004
subst 13995 11 13991 14003 14005
mp 13992 13993 14006
+ 915 9
= 14008 0
s 22
s 13939
= 14011 0
s 23
s 13937
= 14014 0
+ 20 12
+ 125 2352
= 14017 126
refl 14016
law 14019
subst 14018 12 12404 12423 14020
= 0 14017
addS 20 11
law 14023
subst 14022 14016 14013 14024 14020
subst 14015 14016 13986 14021 14025
= 14011 206
refl 14010
law 14028
subst 14027 22 23 1178 14029
subst 14012 14013 13986 14026 14030
addS 21 0
law 14032
subst 14009 14010 13986 14031 14033
intro 14034
gen 14035
mp 13989 14007 14036
gen 14037
gen 14038
mp 27 13984 14039
intro 14040
+ 206 8
= 12404 14042
imp 17 14043
all 14044
= 2 5
ind 17
= 0 2769
refl 5
law 14049
subst 14048 5 0 6961 14050
subst 13444 0 5 14051 2587
mp 14046 14047 14052
s 16
+ 9 20
= 0 14055
spec 14 0 1178
spec 13 8 14057
refl 14042
law 14059
subst 14056 14042 14054 14058 14060
= 2352 206
refl 12
law 14063
subst 14062 11 16 1178 14064
subst 2907 14054 14042 14061 14065
subst 12670 12 14042 14066 12420
intro 14067
gen 14068
mp 14045 14053 14069
gen 14070
mp 19 14041 14071
intro 14072
+ 9 206
s 12404
= 14074 14075
imp 13 14076
all 14077
+ 206 1
= 14079 6981
ind 13
+ 9 1
= 14082 0
subst 12614 0 2 14000 12636
add0 206
law 14085
subst 14083 206 6981 14084 14086
mp 14080 14081 14087
+ 181 9
= 14089 0
s 10
s 12671
= 14092 0
s 12
s 2352
= 14095 206
refl 14094
law 14097
subst 14096 12 12404 12423 14098
= 14092 206
refl 14091
law 14101
subst 14100 10 12 1178 14102
subst 14093 14094 14075 14099 14103
addS 9 0
law 14105
subst 14090 14091 14075 14104 14106
intro 14107
gen 14108
mp 14078 14088 14109
gen 14110
mp 15 14073 14111
intro 14112
+ 1 206
= 14114 206
imp 6 14115
all 14116
ind 6
mp 2624 14118 2594
+ 1 9
= 14120 0
s 5
s 2769
= 14123 206
refl 14122
law 14125
subst 14124 5 0 1178 14126
addS 1 0
law 14128
subst 14121 14122 206 14127 14129
intro 14130
gen 14131
mp 14117 14119 14132
mp 7 14113 14133
intro 14134
gen 2587
mp 4 14135 14136"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False)) → False)) → False))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, ((n2 + n5) = n3))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (∃ n5 : Nat, ((n0 + n5) = n1))))))))))))) :=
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
