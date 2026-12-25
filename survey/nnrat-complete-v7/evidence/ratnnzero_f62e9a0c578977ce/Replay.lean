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
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
imp 14 5
imp 15 5
imp 8 16
imp 17 5
imp 8 18
z
= 3 20
v n1
= 22 20
imp 23 5
imp 21 24
imp 25 5
imp 26 8
* 0 22
* 3 22
+ 28 29
+ 30 1
+ 29 28
= 31 32
imp 33 5
all 34
imp 35 5
imp 36 5
imp 27 37
imp 38 5
imp 39 5
imp 19 40
imp 41 5
all 42
all 43
all 44"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 96 8
= 20 0
+ 96 20
= 173 11
imp 172 174
imp 171 175
all 176
all 177
all 178
all 179
+ 54 0
= 147 181
all 182
* 1 20
+ 184 0
= 8 185
imp 88 186
all 187
all 188
all 189
v n6
v n5
+ 191 192
= 193 20
+ 111 96
= 195 8
* 191 0
+ 197 111
* 192 0
+ 199 96
+ 198 200
+ 70 8
= 201 202
imp 196 203
imp 194 204
all 205
all 206
all 207
all 208
all 209
all 210
all 211
= 10 20
imp 213 83
all 214
imp 215 83
imp 154 216
all 217
all 218
imp 166 83
imp 220 158
all 221
all 222
= 20 1
= 8 1
imp 225 83
imp 224 226
imp 227 83
imp 228 101
* 96 8
+ 230 69
+ 231 0
+ 69 230
= 232 233
imp 234 83
all 235
imp 236 83
imp 237 83
imp 229 238
imp 239 83
= 131 96
imp 241 83
all 242
imp 243 83
imp 244 83
imp 245 83
imp 101 246
imp 247 83
imp 101 248
hyp
mp 101 250 250
= 11 96
imp 252 83
all 253
imp 254 83
s 96
+ 256 0
= 257 8
imp 258 83
all 259
imp 260 83
imp 261 83
imp 255 262
imp 158 220
all 264
s 21
+ 266 0
= 267 21
imp 268 83
all 269
imp 270 83
spec 143 11 250
+ 8 130
+ 273 0
= 274 21
imp 275 83
all 276
imp 277 83
= 267 273
imp 279 83
all 280
imp 281 83
s 173
+ 283 0
+ 20 256
= 284 285
imp 286 83
all 287
imp 288 83
+ 285 0
= 290 8
imp 291 83
all 292
imp 293 83
= 284 8
imp 295 83
all 296
imp 297 83
imp 294 298
imp 289 299
s 195
+ 301 0
= 302 20
imp 303 83
all 304
imp 305 83
= 302 8
imp 307 83
all 308
imp 309 83
imp 92 310
imp 306 311
all 312
+ 0 9
spec 109 12 250
spec 313 314 315
spec 300 11 316
+ 12 1
= 318 314
spec 280 1 250
+ 266 1
= 321 0
* 54 8
+ 323 54
+ 55 324
= 0 273
= 273 0
* 1 8
+ 328 1
+ 55 329
+ 51 324
+ 330 331
+ 329 324
= 333 324
+ 54 1
= 335 54
+ 184 1
* 54 20
+ 338 54
+ 337 339
= 340 339
+ 55 337
+ 51 339
+ 342 343
+ 55 339
= 344 345
imp 341 346
imp 336 347
* 1 96
+ 349 1
* 54 96
+ 351 54
+ 350 352
= 353 8
+ 55 350
+ 51 352
+ 355 356
+ 55 8
= 357 358
imp 354 359
imp 336 360
all 361
= 335 20
* 1 111
+ 364 1
* 54 111
+ 366 54
+ 365 367
= 368 8
+ 55 365
+ 51 367
+ 370 371
= 372 202
imp 369 373
imp 363 374
all 375
all 376
* 1 192
+ 378 1
+ 379 96
= 380 8
+ 55 379
+ 51 96
+ 382 383
= 384 202
imp 381 385
imp 363 386
all 387
all 388
all 389
+ 55 111
+ 391 383
= 392 202
imp 196 393
imp 363 394
all 395
all 396
all 397
all 398
+ 54 192
= 400 20
+ 391 200
= 402 202
imp 196 403
imp 401 404
all 405
all 406
all 407
all 408
all 409
spec 211 54 250
spec 410 1 411
spec 399 329 412
spec 390 324 413
spec 377 54 414
spec 362 324 415
spec 348 0 416
spec 3 54 250
mp 336 417 418
+ 1 54
= 420 54
+ 51 1
+ 55 54
+ 422 423
= 424 423
imp 421 425
imp 421 426
= 420 8
= 424 358
imp 428 429
imp 421 430
all 431
= 420 20
= 424 202
imp 428 434
imp 433 435
all 436
all 437
+ 1 96
= 439 8
+ 55 96
+ 422 441
= 442 202
imp 440 443
imp 433 444
all 445
all 446
all 447
+ 51 111
+ 449 441
= 450 202
imp 196 451
imp 433 452
all 453
all 454
all 455
all 456
+ 1 192
= 458 20
+ 449 200
= 460 202
imp 196 461
imp 459 462
all 463
all 464
all 465
all 466
all 467
spec 211 1 250
spec 468 54 469
spec 457 1 470
spec 448 54 471
spec 438 54 472
spec 432 54 473
spec 427 8 474
spec 6 54 250
mp 421 475 476
mp 421 477 476
mp 334 419 478
= 9 331
= 0 330
+ 323 337
= 8 482
= 130 0
+ 482 0
= 273 485
imp 484 486
imp 483 487
= 256 0
= 285 11
imp 489 490
imp 40 491
all 492
spec 179 0 250
spec 178 9 494
spec 493 330 495
spec 488 331 496
= 0 482
= 482 0
add0 0
law 500
+ 0 329
+ 8 337
= 503 11
= 337 0
+ 1 1
add0 1
law 507
= 337 2
spec 52 8 250
refl 329
law 511
subst 509 328 1 510 512
subst 505 506 1 508 513
refl 502
law 515
subst 504 329 1 514 516
+ 0 337
= 482 518
spec 56 0 250
refl 330
law 521
subst 519 55 0 520 522
subst 499 502 2 517 523
subst 499 2 0 501 524
subst 498 330 0 525 522
mp 481 497 526
+ 54 8
+ 54 20
= 529 0
+ 328 54
+ 51 531
+ 323 1
+ 51 533
+ 532 534
+ 531 533
= 536 324
= 506 1
+ 184 54
+ 338 1
+ 539 540
= 541 339
+ 51 539
+ 51 540
+ 543 544
= 545 343
imp 542 546
imp 538 547
+ 349 54
+ 351 1
+ 549 550
= 551 8
+ 51 549
+ 51 550
+ 553 554
+ 51 8
= 555 556
imp 552 557
imp 538 558
all 559
= 506 20
+ 364 54
+ 366 1
+ 562 563
= 564 8
+ 51 562
+ 51 563
+ 566 567
= 568 202
imp 565 569
imp 561 570
all 571
all 572
+ 378 54
+ 574 96
= 575 8
+ 51 574
+ 577 383
= 578 202
imp 576 579
imp 561 580
all 581
all 582
all 583
+ 449 383
= 585 202
imp 196 586
imp 561 587
all 588
all 589
all 590
all 591
spec 468 1 469
spec 592 531 593
spec 584 533 594
spec 573 1 595
spec 560 324 596
spec 548 0 597
spec 3 1 250
mp 538 598 599
+ 51 54
+ 55 1
+ 601 602
= 603 423
imp 336 604
imp 421 605
= 335 8
= 603 358
imp 607 608
imp 421 609
all 610
= 603 202
imp 607 612
imp 433 613
all 614
all 615
+ 54 96
= 617 8
+ 601 441
= 619 202
imp 618 620
imp 433 621
all 622
all 623
all 624
spec 457 54 470
spec 625 1 626
spec 616 54 627
spec 611 54 628
spec 606 8 629
mp 421 630 476
mp 336 631 418
mp 537 600 632
= 8 534
= 54 532
+ 328 539
= 54 636
+ 636 0
= 529 638
imp 172 639
imp 637 640
= 54 8
= 96 0
= 617 11
imp 643 644
imp 642 645
all 646
= 529 11
imp 172 648
imp 642 649
all 650
all 651
spec 179 54 250
spec 652 8 653
spec 647 532 654
spec 641 534 655
= 54 531
= 54 0
+ 328 0
= 54 659
imp 658 660
spec 189 0 250
spec 188 54 662
spec 661 531 663
= 54 54
= 54 185
imp 658 666
+ 349 0
= 8 668
imp 88 669
all 670
spec 189 8 250
spec 671 54 672
spec 667 54 673
refl 54
law 675
mp 665 674 676
mp 657 664 677
mp 635 656 678
+ 328 540
= 0 680
= 680 0
+ 1 8
spec 6 8 250
+ 1 533
+ 1 540
= 686 5
= 540 0
+ 8 1
add0 8
law 690
= 540 2
spec 56 8 250
refl 533
law 694
subst 692 323 8 693 695
subst 688 689 8 691 696
refl 685
law 698
subst 687 533 8 697 699
+ 0 540
= 680 701
spec 52 0 250
refl 534
law 704
subst 702 51 1 703 705
subst 682 685 683 700 706
subst 682 683 8 684 707
subst 681 534 8 708 705
mp 634 679 709
subst 530 535 331 633 710
spec 182 8 250
subst 484 528 331 711 712
mp 480 527 713
subst 327 332 325 479 714
refl 314
law 716
subst 326 314 325 715 717
+ 51 329
+ 325 719
+ 324 329
= 721 324
+ 339 337
= 723 339
+ 51 337
+ 345 725
= 726 345
imp 724 727
imp 336 728
+ 352 350
= 730 8
+ 55 352
+ 51 350
+ 732 733
= 734 358
imp 731 735
imp 336 736
all 737
+ 367 365
= 739 8
+ 55 367
+ 51 365
+ 741 742
= 743 202
imp 740 744
imp 363 745
all 746
all 747
* 54 192
+ 749 54
+ 750 96
= 751 8
+ 55 750
+ 753 383
= 754 202
imp 752 755
imp 363 756
all 757
all 758
all 759
spec 399 324 412
spec 760 329 761
spec 748 54 762
spec 738 324 763
spec 729 0 764
mp 336 765 418
+ 423 422
= 767 423
imp 336 768
imp 336 769
= 767 358
imp 607 771
imp 336 772
all 773
= 767 202
imp 607 775
imp 363 776
all 777
all 778
+ 423 383
= 780 202
imp 618 781
imp 363 782
all 783
all 784
all 785
spec 399 54 412
spec 786 1 787
spec 779 54 788
spec 774 54 789
spec 770 8 790
mp 336 791 418
mp 336 792 418
mp 722 766 793
= 1 719
= 12 325
+ 323 339
= 266 797
= 1 0
+ 797 0
= 321 800
imp 799 801
imp 798 802
= 283 8
+ 283 1
= 805 11
imp 799 806
imp 804 807
all 808
= 301 8
+ 301 20
= 811 11
imp 172 812
imp 810 813
all 814
all 815
spec 179 12 250
spec 816 1 817
spec 809 325 818
spec 803 719 819
= 266 0
+ 54 11
+ 54 21
= 823 0
+ 55 533
+ 532 825
+ 55 540
+ 543 827
= 828 345
imp 542 829
imp 421 830
+ 55 550
+ 553 832
= 833 358
imp 552 834
imp 421 835
all 836
+ 55 563
+ 566 838
= 839 202
imp 565 840
imp 433 841
all 842
all 843
+ 577 441
= 845 202
imp 576 846
imp 433 847
all 848
all 849
all 850
spec 457 531 470
spec 851 533 852
spec 844 54 853
spec 837 324 854
spec 831 0 855
mp 421 856 476
mp 537 857 632
= 11 825
= 21 0
= 823 638
imp 860 861
imp 637 862
= 173 0
+ 54 173
= 865 11
imp 864 866
imp 642 867
all 868
spec 652 11 653
spec 869 532 870
spec 863 825 871
mp 635 872 678
+ 534 330
+ 533 329
= 875 533
+ 540 337
= 877 540
+ 544 342
= 879 827
imp 878 880
imp 421 881
+ 550 350
= 883 8
+ 554 355
= 885 358
imp 884 886
imp 421 887
all 888
+ 563 365
= 890 8
+ 567 370
= 892 202
imp 891 893
imp 433 894
all 895
all 896
+ 749 1
+ 898 96
= 899 8
+ 51 898
+ 901 441
= 902 202
imp 900 903
imp 433 904
all 905
all 906
all 907
spec 457 533 470
spec 908 329 909
spec 897 54 910
spec 889 533 911
spec 882 0 912
mp 421 913 476
+ 602 422
= 915 602
imp 538 916
imp 336 917
= 506 8
= 915 358
imp 919 920
imp 336 921
all 922
= 915 202
imp 919 924
imp 363 925
all 926
all 927
+ 602 383
= 929 202
imp 440 930
imp 363 931
all 932
all 933
all 934
spec 399 1 412
spec 935 1 936
spec 928 54 937
spec 923 1 938
spec 918 8 939
mp 336 940 418
mp 538 941 599
mp 876 914 942
= 20 680
+ 680 0
= 21 945
imp 88 946
imp 944 947
= 111 8
= 117 11
imp 172 950
imp 949 951
all 952
all 953
spec 179 8 250
spec 954 0 955
spec 177 534 956
spec 948 330 957
mp 634 958 709
mp 481 959 526
subst 860 874 825 943 960
mp 859 873 961
subst 824 826 325 858 962
spec 182 11 250
subst 821 822 325 963 964
mp 796 820 965
= 1 329
= 1 659
imp 799 968
spec 188 1 662
spec 969 329 970
= 1 1
= 1 185
imp 799 973
spec 671 1 672
spec 974 1 975
refl 1
law 977
mp 972 976 978
mp 967 971 979
mp 795 966 980
subst 322 720 325 794 981
subst 322 325 314 718 982
mp 319 320 983
intro 984
mp 282 317 985
= 28 96
imp 987 83
all 988
imp 989 83
= 290 119
imp 991 83
all 992
imp 993 83
imp 261 994
imp 990 995
= 97 111
imp 997 83
all 998
imp 999 83
+ 173 0
+ 111 8
= 1001 1002
imp 1003 83
all 1004
imp 1005 83
imp 92 1006
imp 1000 1007
all 1008
spec 128 0 250
spec 127 8 1010
spec 1009 9 1011
spec 996 0 1012
mp 158 1013 250
mp 166 1014 250
mp 278 986 1015
mp 271 272 1016
intro 1017
intro 1018
gen 1019
gen 1020
spec 265 8 1021
spec 263 20 1022
mp 101 1023 250
mp 244 1024 250
intro 1025
mp 245 251 1026
intro 1027
intro 1028
mp 249 250 1029
imp 224 255
imp 145 1031
imp 225 158
imp 145 1033
all 1034
imp 262 255
spec 222 8 250
spec 1036 0 1037
s 683
+ 1039 0
= 1040 683
imp 1041 83
all 1042
imp 1043 83
spec 143 5 250
= 274 683
imp 1046 83
all 1047
imp 1048 83
= 1040 273
imp 1050 83
all 1051
imp 1052 83
+ 1 20
s 1054
+ 1055 0
= 1056 285
imp 1057 83
all 1058
imp 1059 83
= 1056 8
imp 1061 83
all 1062
imp 1063 83
imp 294 1064
imp 1060 1065
s 439
+ 1067 0
= 1068 20
imp 1069 83
all 1070
imp 1071 83
= 1068 8
imp 1073 83
all 1074
imp 1075 83
imp 92 1076
imp 1072 1077
all 1078
s 5
spec 109 1080 250
spec 1079 314 1081
spec 1066 5 1082
+ 1080 8
= 1084 314
spec 1051 8 250
+ 1039 20
= 1087 0
+ 55 531
+ 1089 534
+ 55 539
+ 1091 544
= 1092 345
imp 542 1093
imp 336 1094
+ 55 549
+ 1096 554
= 1097 358
imp 552 1098
imp 336 1099
all 1100
+ 55 562
+ 1102 567
= 1103 202
imp 565 1104
imp 363 1105
all 1106
all 1107
+ 55 574
+ 1109 383
= 1110 202
imp 576 1111
imp 363 1112
all 1113
all 1114
all 1115
spec 399 531 412
spec 1116 533 1117
spec 1108 54 1118
spec 1101 324 1119
spec 1095 0 1120
mp 336 1121 418
mp 537 1122 632
= 1080 1089
+ 323 539
= 1039 1125
+ 1125 0
= 1087 1127
imp 172 1128
imp 1126 1129
= 1055 8
+ 1055 96
= 1132 11
imp 643 1133
imp 1131 1134
all 1135
= 1067 8
+ 1067 20
= 1138 11
imp 172 1139
imp 1137 1140
all 1141
all 1142
spec 179 1080 250
spec 1143 8 1144
spec 1136 1089 1145
spec 1130 534 1146
= 1039 0
+ 54 5
+ 54 683
= 1150 0
+ 532 330
+ 531 329
= 1153 531
+ 539 337
= 1155 539
+ 543 342
= 1157 1091
imp 1156 1158
imp 421 1159
+ 549 350
= 1161 8
+ 553 355
= 1163 358
imp 1162 1164
imp 421 1165
all 1166
+ 562 365
= 1168 8
+ 566 370
= 1170 202
imp 1169 1171
imp 433 1172
all 1173
all 1174
spec 851 329 852
spec 1175 54 1176
spec 1167 531 1177
spec 1160 0 1178
mp 421 1179 476
+ 601 422
= 1181 601
imp 336 1182
imp 538 1183
= 1181 556
imp 607 1185
imp 538 1186
all 1187
= 1181 202
imp 607 1189
imp 561 1190
all 1191
all 1192
+ 601 383
= 1194 202
imp 618 1195
imp 561 1196
all 1197
all 1198
all 1199
spec 592 54 593
spec 1200 1 1201
spec 1193 1 1202
spec 1188 54 1203
spec 1184 8 1204
mp 538 1205 599
mp 336 1206 418
mp 1154 1180 1207
= 5 330
= 683 0
= 1150 638
imp 1210 1211
imp 637 1212
= 1054 0
+ 54 1054
= 1215 11
imp 1214 1216
imp 642 1217
all 1218
spec 652 5 653
spec 1219 532 1220
spec 1213 330 1221
mp 635 1222 678
+ 719 330
+ 329 329
= 1225 329
+ 337 337
= 1227 337
+ 725 342
= 1229 342
imp 1228 1230
imp 421 1231
+ 350 350
= 1233 8
+ 733 355
= 1235 358
imp 1234 1236
imp 421 1237
all 1238
+ 365 365
= 1240 8
+ 742 370
= 1242 202
imp 1241 1243
imp 433 1244
all 1245
all 1246
+ 51 379
+ 1248 441
= 1249 202
imp 381 1250
imp 433 1251
all 1252
all 1253
all 1254
spec 457 329 470
spec 1255 329 1256
spec 1247 54 1257
spec 1239 329 1258
spec 1232 0 1259
mp 421 1260 476
+ 422 422
= 1262 422
imp 538 1263
imp 538 1264
= 1262 556
imp 919 1266
imp 538 1267
all 1268
= 1262 202
imp 919 1270
imp 561 1271
all 1272
all 1273
+ 422 383
= 1275 202
imp 440 1276
imp 561 1277
all 1278
all 1279
all 1280
spec 592 1 593
spec 1281 1 1282
spec 1274 1 1283
spec 1269 1 1284
spec 1265 8 1285
mp 538 1286 599
mp 538 1287 599
mp 1226 1261 1288
+ 328 337
= 1 1290
+ 1290 0
= 683 1292
imp 88 1293
imp 1291 1294
= 1 8
= 1054 11
imp 172 1297
imp 1296 1298
all 1299
all 1300
spec 179 1 250
spec 1301 0 1302
spec 1300 719 1303
spec 1295 330 1304
mp 795 1305 980
mp 481 1306 526
subst 1210 1224 330 1289 1307
mp 1209 1223 1308
subst 1151 1152 1089 1208 1309
spec 182 5 250
subst 1148 1149 1089 1310 1311
mp 1124 1147 1312
mp 634 1313 709
subst 1088 1090 325 1123 1314
subst 1088 325 314 718 1315
mp 1085 1086 1316
intro 1317
mp 1053 1083 1318
= 11 1
imp 1320 83
all 1321
imp 1322 83
= 28 1
imp 1324 83
all 1325
imp 1326 83
= 290 683
imp 1328 83
all 1329
imp 1330 83
imp 261 1331
imp 1327 1332
= 97 1
imp 1334 83
all 1335
imp 1336 83
= 1001 683
imp 1338 83
all 1339
imp 1340 83
imp 92 1341
imp 1337 1342
all 1343
spec 127 1 1010
spec 1344 9 1345
spec 1333 0 1346
spec 94 0 250
spec 93 1 1348
mp 145 1349 250
mp 1323 1347 1350
mp 166 1351 250
mp 1049 1319 1352
mp 1044 1045 1353
intro 1354
mp 220 1038 1355
intro 1356
intro 1357
gen 1358
gen 1359
spec 1035 8 1360
spec 1032 20 1361
mp 224 1362 250
mp 225 1363 250
intro 1364
mp 225 250 250
intro 1366
intro 1367
mp 227 250 1368
intro 1369
dne 1370
mp 225 1365 1371
intro 1372
mp 224 250 250
intro 1374
intro 1375
mp 227 250 1376
intro 1377
dne 1378
mp 224 1373 1379
intro 1380
mp 229 250 1381
+ 59 70
= 77 1383
+ 0 69
+ 69 0
= 1385 1386
* 96 20
+ 8 1388
+ 1389 0
+ 1388 8
= 1390 1391
imp 1392 83
all 1393
imp 1394 83
imp 1387 1395
= 16 11
+ 8 20
+ 1398 0
= 1399 21
imp 1400 83
all 1401
imp 1402 83
imp 1397 1403
all 1404
= 267 1398
imp 1406 83
all 1407
imp 1408 83
imp 1409 83
imp 298 83
= 11 173
imp 1412 83
all 1413
imp 1414 83
imp 1411 1415
spec 222 11 250
spec 1416 16 1417
s 1398
+ 1419 0
= 1420 1398
imp 1421 83
all 1422
imp 1423 83
spec 143 16 250
= 1420 266
imp 1426 83
all 1427
imp 1428 83
+ 20 96
s 1430
+ 1431 0
= 1432 283
imp 1433 83
all 1434
imp 1435 83
= 1432 8
imp 1437 83
all 1438
imp 1439 83
imp 298 1440
imp 1436 1441
+ 96 111
s 1443
+ 1444 0
= 1445 20
imp 1446 83
all 1447
imp 1448 83
= 1445 8
imp 1450 83
all 1451
imp 1452 83
imp 92 1453
imp 1449 1454
all 1455
s 16
spec 109 1457 250
spec 1456 12 1458
spec 1442 16 1459
+ 1457 1
= 1461 12
spec 1427 1 250
+ 1419 1
= 1464 0
= 0 266
refl 12
law 1467
subst 1466 12 325 965 1468
= 1457 325
= 1419 797
= 1464 800
imp 799 1472
imp 1471 1473
= 1431 8
+ 1431 1
= 1476 11
imp 799 1477
imp 1475 1478
all 1479
= 1444 8
+ 1444 20
= 1482 11
imp 172 1483
imp 1481 1484
all 1485
all 1486
spec 179 1457 250
spec 1487 1 1488
spec 1480 325 1489
spec 1474 719 1490
= 1419 0
+ 54 16
+ 54 1398
= 1494 0
= 16 825
= 1398 0
= 1494 638
imp 1497 1498
imp 637 1499
= 1430 0
+ 54 1430
= 1502 11
imp 1501 1503
imp 642 1504
all 1505
spec 652 16 653
spec 1506 532 1507
spec 1500 825 1508
mp 635 1509 678
+ 330 534
+ 329 533
= 1512 533
+ 337 540
= 1514 540
+ 342 544
= 1516 827
imp 1515 1517
imp 336 1518
+ 350 550
= 1520 8
+ 355 554
= 1522 358
imp 1521 1523
imp 336 1524
all 1525
+ 365 563
= 1527 8
+ 370 567
= 1529 202
imp 1528 1530
imp 363 1531
all 1532
all 1533
spec 390 533 413
spec 1534 54 1535
spec 1526 533 1536
spec 1519 0 1537
mp 336 1538 418
+ 422 602
= 1540 602
imp 538 1541
imp 421 1542
= 1540 358
imp 919 1544
imp 421 1545
all 1546
= 1540 202
imp 919 1548
imp 433 1549
all 1550
all 1551
spec 448 1 471
spec 1552 54 1553
spec 1547 1 1554
spec 1543 8 1555
mp 421 1556 476
mp 538 1557 599
mp 1513 1539 1558
= 1398 485
imp 172 1560
imp 483 1561
= 1430 11
imp 643 1563
imp 40 1564
all 1565
spec 178 8 494
spec 1566 330 1567
spec 1562 534 1568
mp 481 1569 526
mp 634 1570 709
subst 1497 1511 825 1559 1571
mp 1496 1510 1572
subst 1495 826 325 858 1573
spec 182 16 250
subst 1492 1493 325 1574 1575
mp 1470 1491 1576
mp 795 1577 980
subst 1465 720 325 794 1578
subst 1465 325 12 1469 1579
mp 1462 1463 1580
intro 1581
mp 1429 1460 1582
mp 1409 1583 250
mp 1424 1425 1584
intro 1585
mp 1410 1418 1586
intro 1587
gen 1588
gen 1589
spec 1405 59 1590
spec 1396 70 1591
mp 1384 1592 250
intro 1593
= 231 0
* 0 20
+ 64 1596
= 0 233
= 233 0
+ 64 70
* 8 20
+ 1601 230
+ 1601 0
= 1602 1603
* 96 0
* 0 96
= 1605 1606
spec 66 20 250
spec 1607 0 1608
refl 1600
law 1610
subst 1604 70 1596 1609 1611
+ 0 230
= 233 1613
= 70 1596
spec 66 8 250
spec 1615 0 1616
refl 1383
law 1618
subst 1614 59 64 1617 1619
subst 1599 1600 1597 1612 1620
subst 1598 1383 1597 1621 1619
+ 1596 64
* 8 96
+ 1624 0
+ 0 1624
= 1625 1626
spec 18 1596 250
spec 1627 64 1628
+ 1596 59
+ 1624 69
= 1631 1625
refl 1630
law 1633
subst 1632 59 64 1617 1634
= 231 1385
refl 77
law 1637
subst 1636 70 1596 1609 1638
subst 1595 1630 1623 1635 1639
subst 1595 1623 1597 1629 1640
subst 1595 1597 1383 1622 1641
mp 1384 1594 1642
mp 237 1382 1643
intro 1644
mp 240 1030 1645
intro 1646
gen 1647
gen 1648
gen 1649
intro 1650
imp 158 83
spec 218 0 250
spec 217 8 1653
mp 1652 1654 250
mp 166 250 1655
intro 1656
dne 1657
intro 1658
gen 1659
gen 1660
mp 223 1651 1661
intro 1662
= 0 8
imp 1664 83
spec 169 0 250
spec 168 8 1666
imp 105 83
imp 1668 255
spec 160 8 250
spec 1669 0 1670
mp 154 1671 250
mp 158 1667 1672
imp 172 105
spec 94 8 250
spec 1674 0 1675
refl 0
law 1677
subst 1664 0 8 250 1678
mp 88 1676 1679
mp 92 250 1680
intro 1681
mp 1665 1673 1682
intro 1683
gen 1684
gen 1685
mp 219 1663 1686
intro 1687
v n7
* 1689 8
+ 1690 192
* 191 8
+ 1692 111
+ 1691 1693
= 1694 0
* 193 0
+ 1696 195
+ 1689 191
* 1698 8
+ 192 111
+ 1699 1700
= 1701 0
+ 70 195
+ 230 1700
+ 230 0
= 1704 1705
refl 1703
law 1707
subst 1706 195 8 250 1708
+ 64 1700
= 1701 1710
refl 1697
law 1712
subst 1711 193 20 250 1713
subst 1702 1703 202 1709 1714
* 0 192
* 0 191
+ 1717 1443
+ 1716 1718
= 0 1701
+ 1716 1717
+ 1721 1443
* 8 191
* 8 1689
+ 1723 1724
+ 1725 0
+ 1724 0
+ 1723 1727
= 1726 1728
* 20 1689
+ 1730 8
+ 1731 0
+ 1730 11
= 1732 1733
all 1734
spec 26 1716 250
spec 1735 1717 1736
spec 1729 1443 1737
+ 1721 195
+ 1725 1700
= 1740 1726
+ 192 0
+ 0 192
= 1742 1743
spec 18 111 250
spec 1744 96 1745
refl 1739
law 1747
subst 1741 195 1443 1746 1748
+ 0 1700
= 1701 1750
= 1699 0
+ 192 191
* 1753 0
+ 191 1689
* 1755 8
= 1756 0
+ 199 197
+ 1692 1690
= 1759 0
+ 1716 197
+ 1723 1690
+ 1723 0
= 1762 1763
* 1689 0
* 0 1689
= 1765 1766
spec 66 191 250
spec 1767 0 1768
refl 1761
law 1770
subst 1764 197 1717 1769 1771
+ 0 1690
= 1759 1773
= 197 1717
spec 66 192 250
spec 1775 0 1776
refl 1758
law 1778
subst 1774 199 1716 1777 1779
subst 1760 1761 1721 1772 1780
* 1755 0
+ 197 1765
= 1782 1783
+ 1689 8
* 1785 0
+ 1765 59
= 1786 1787
all 1788
spec 80 192 250
spec 1789 191 1790
spec 1784 0 1791
subst 1757 1758 1721 1781 1792
= 1699 64
+ 1689 0
+ 0 1689
= 1795 1796
spec 18 191 250
spec 1797 192 1798
refl 1696
law 1800
subst 1794 193 1753 1799 1801
subst 1752 1754 1721 1793 1802
subst 1751 1696 1721 1803 1713
subst 1702 1739 1722 1749 1804
subst 1702 1722 1719 1738 1805
subst 1720 1697 1719 1806 1713
+ 1717 111
+ 1716 96
+ 1808 1809
+ 1724 192
+ 1723 111
+ 1811 1812
= 1813 0
+ 1716 1443
+ 1717 1815
+ 1724 1763
= 1817 1728
v n8
* 20 1819
+ 1820 11
+ 1820 0
+ 8 1822
= 1821 1823
all 1824
spec 37 1717 250
spec 1825 1716 1826
spec 1818 1443 1827
+ 111 1809
+ 1717 1829
+ 192 1812
+ 1724 1831
= 1832 1727
= 1831 0
+ 1716 195
+ 1723 1700
= 1836 1763
refl 1835
law 1838
subst 1837 195 1443 1746 1839
+ 192 1763
+ 1723 1742
= 1841 1842
+ 191 11
+ 191 0
+ 8 1845
= 1844 1846
all 1847
spec 37 111 250
spec 1848 1716 1849
spec 1843 96 1850
subst 1834 1835 1815 1840 1851
refl 1830
law 1853
subst 1833 1829 1815 1852 1854
+ 1811 0
+ 1724 1742
= 1856 1857
+ 1820 8
+ 1859 0
= 1860 1821
all 1861
spec 26 1717 250
spec 1862 111 1863
spec 1858 1809 1864
subst 1814 1830 1816 1855 1865
subst 1814 1816 1719 1828 1866
+ 1808 200
+ 1811 1693
= 1869 1856
+ 0 111
= 1693 1871
refl 200
law 1873
subst 1872 199 1716 1777 1874
refl 1868
law 1876
subst 1870 200 1809 1875 1877
+ 0 1693
= 1694 1879
= 1691 1743
refl 198
law 1882
subst 1881 197 1717 1769 1883
refl 201
law 1885
subst 1880 198 1808 1884 1886
subst 1695 1868 1810 1878 1887
subst 1695 1810 1719 1867 1888
subst 1695 1719 1697 1807 1889
subst 1695 1697 202 1715 1890
intro 1891
intro 1892
gen 1893
gen 1894
gen 1895
gen 1896
gen 1897
gen 1898
gen 1899
mp 212 1688 1900
intro 1901
+ 349 8
= 0 1903
= 1903 0
spec 6 0 250
= 1903 16
spec 52 20 250
refl 185
law 1909
subst 1907 184 1 1908 1910
subst 1905 5 0 1906 1911
subst 1904 185 0 1912 1910
subst 172 0 185 1913 250
intro 1914
gen 1915
gen 1916
gen 1917
mp 190 1902 1918
intro 1919
= 9 0
+ 0 54
spec 18 0 250
spec 17 54 1923
+ 8 54
= 0 1925
= 1925 0
s 2
s 689
= 1929 147
refl 1928
law 1931
subst 1930 2 0 501 1932
addS 0 1
law 1934
subst 1927 1928 147 1933 1935
refl 1922
law 1937
subst 1926 1922 147 1936 1938
subst 1921 1922 181 1924 1939
gen 1940
mp 183 1920 1941
intro 1942
= 195 0
= 1430 28
refl 1398
law 1946
subst 1945 20 0 250 1947
+ 0 96
= 195 1949
refl 173
law 1951
subst 1950 96 8 250 1952
subst 1944 1398 11 1948 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
gen 1959
mp 180 1943 1960
intro 1961
= 257 20
imp 1963 83
all 1964
imp 1965 83
spec 152 0 250
mp 146 1967 250
s 111
+ 1969 0
= 1970 96
imp 1971 83
all 1972
imp 1973 83
spec 1972 0 250
+ 1969 8
= 1976 0
= 0 96
= 0 117
refl 119
law 1980
subst 1979 119 20 250 1981
refl 20
law 1983
subst 1978 20 119 1982 1984
= 1976 112
= 0 20
refl 8
law 1988
subst 1987 8 147 250 1989
+ 54 1949
+ 96 147
+ 111 9
= 0 1993
= 1993 0
+ 96 181
+ 111 528
= 1997 0
+ 54 97
+ 54 1002
= 2000 181
= 112 1871
spec 18 96 250
spec 2002 0 2003
refl 1999
law 2005
subst 2001 97 1949 2004 2006
+ 111 181
+ 54 112
= 2008 2009
+ 192 11
+ 8 1742
= 2011 2012
all 2013
spec 37 96 250
spec 2014 54 2015
spec 2010 0 2016
subst 1998 1999 1991 2007 2017
= 1993 112
refl 1992
law 2020
subst 2019 147 181 1940 2021
subst 1995 1996 1991 2018 2022
subst 1994 1992 1991 2023 2021
+ 617 0
+ 54 111
+ 2026 8
= 2027 0
+ 2026 0
= 2029 2009
+ 528 0
= 2031 822
all 2032
spec 26 54 250
spec 2033 96 2034
spec 2030 0 2035
subst 2028 1999 1991 2007 2036
= 1976 16
= 1969 0
+ 96 54
spec 2002 54 2003
+ 111 54
= 0 2042
= 2042 0
+ 96 1
s 2045
+ 111 1
s 2047
= 2048 147
add0 96
law 2050
refl 2046
law 2052
subst 2049 2045 96 2051 2053
addS 96 1
law 2055
subst 2044 2046 256 2054 2056
refl 2040
law 2058
subst 2043 2040 256 2057 2059
subst 2039 2040 617 2041 2060
refl 257
law 2062
subst 2038 256 617 2061 2063
subst 1977 2025 1991 2037 2064
subst 1977 1991 1992 2024 2065
subst 1986 147 8 1990 2066
subst 1977 119 20 1985 2067
mp 1963 1975 2068
intro 2069
mp 1974 250 2070
intro 2071
gen 2072
mp 150 1968 2073
intro 2074
dne 2075
mp 1966 250 2076
intro 2077
= 96 97
subst 1664 0 1 250 1678
= 0 2045
+ 20 1
add0 20
law 2083
refl 2082
law 2085
subst 2081 2082 20 2084 2086
subst 2079 1 0 2080 2087
subst 643 28 8 250 2088
mp 40 250 2089
intro 2090
dne 2091
mp 1966 250 2092
intro 2093
mp 146 2078 2094
intro 2095
dne 2096
mp 1966 250 2097
intro 2098
gen 2099
mp 91 250 2100
intro 2101
dne 2102
intro 2103
intro 2104
gen 2105
gen 2106
mp 170 1962 2107
intro 2108
= 11 130
imp 2110 83
all 2111
imp 2112 83
imp 220 2113
all 2114
imp 160 2115
all 2116
imp 86 83
imp 2118 1323
all 2119
ind 160
spec 86 0 250
mp 86 250 2122
intro 2123
dne 2124
intro 2125
gen 2126
mp 2120 2121 2127
= 28 256
imp 2129 83
all 2130
imp 2131 83
= 11 1969
imp 2133 83
all 2134
imp 2135 83
spec 137 0 250
spec 136 20 2137
= 112 8
imp 2139 83
all 2140
imp 2141 83
imp 2142 83
= 11 111
imp 2144 83
all 2145
imp 2146 83
imp 2143 2147
spec 2148 0 250
= 1970 8
imp 2150 83
all 2151
imp 2152 83
= 1970 9
imp 2154 83
all 2155
imp 2156 83
imp 2142 2157
spec 137 20 250
spec 2158 0 2159
mp 105 2160 250
subst 2153 147 8 1990 2161
mp 1966 250 2162
intro 2163
mp 1668 2149 2164
mp 255 2138 2165
subst 2136 147 8 1990 2166
mp 2132 250 2167
intro 2168
gen 2169
mp 150 1968 2170
intro 2171
dne 2172
mp 2113 250 2173
intro 2174
= 11 256
imp 2176 83
all 2177
imp 2178 83
spec 86 9 250
subst 2179 1 0 2080 2180
mp 2113 250 2181
intro 2182
mp 146 2175 2183
intro 2184
dne 2185
intro 2186
gen 2187
intro 2188
gen 2189
mp 2117 2128 2190
mp 161 2109 2191
intro 2192
= 147 1
imp 2194 83
= 9 147
imp 2196 83
all 2197
imp 2198 83
imp 2195 2199
imp 152 2200
all 2201
imp 972 83
= 1 147
imp 2204 83
all 2205
imp 2206 83
imp 2203 2207
ind 152
mp 972 250 978
intro 2210
dne 2211
intro 2212
mp 2208 2209 2213
= 147 147
spec 2197 0 250
refl 147
law 2217
mp 2215 2216 2218
intro 2219
intro 2220
intro 2221
gen 2222
mp 2202 2214 2223
mp 153 2193 2224
intro 2225
nz 0
law 2227
+ 8 147
= 2229 689
= 314 2
= 9 1
imp 2231 2232
+ 0 130
= 2234 16
= 130 8
imp 2235 2236
all 2237
spec 49 147 250
spec 2238 1 2239
spec 2233 8 2240
+ 20 9
= 2242 0
+ 130 8
= 2244 0
= 0 2082
refl 689
law 2247
subst 2246 689 8 691 2248
subst 2245 8 689 2249 250
= 0 2244
+ 529 8
= 2252 0
= 823 181
= 28 45
spec 18 8 250
spec 2255 0 2256
refl 822
law 2258
subst 2254 11 16 2257 2259
+ 529 0
+ 54 28
= 2261 2262
spec 2033 8 2034
spec 2263 0 2264
subst 2253 822 1493 2260 2265
= 2244 16
spec 2255 54 2256
+ 20 54
= 0 2269
= 2269 0
s 2082
= 2272 147
refl 1929
law 2274
subst 2273 689 8 691 2275
addS 8 1
law 2277
subst 2271 1929 9 2276 2278
refl 1925
law 2280
subst 2270 1925 9 2279 2281
subst 484 1925 528 2268 2282
refl 10
law 2284
subst 2267 9 528 2283 2285
subst 2245 2031 1493 2266 2286
subst 2251 10 1493 2287 2285
+ 8 181
+ 20 528
= 2290 0
+ 20 181
= 2292 2262
+ 96 11
+ 8 97
= 2294 2295
all 2296
spec 37 8 250
spec 2297 54 2298
spec 2293 0 2299
subst 2291 822 1493 2260 2300
= 2242 28
refl 2229
law 2303
subst 2302 147 181 1940 2304
subst 2243 2289 1493 2301 2305
subst 2243 1493 10 2288 2306
subst 2243 10 689 2250 2307
mp 2230 2241 2308
mp 2194 2228 2309
mp 83 250 2310
intro 2311
gen 2312
mp 141 250 2313
intro 2314
dne 2315
intro 2316
gen 2317
mp 144 2226 2318
intro 2319
= 257 130
imp 2321 83
all 2322
imp 2323 83
spec 2322 0 250
+ 256 8
= 2326 147
= 0 119
refl 28
law 2329
subst 2328 28 8 250 2330
subst 1987 8 28 2331 1989
= 2326 0
+ 54 45
s 28
s 119
= 0 2336
= 2336 0
+ 45 54
+ 8 96
+ 2340 54
= 2341 0
+ 0 529
= 2289 822
spec 37 0 250
spec 36 54 2345
spec 2344 20 2346
+ 0 2269
+ 8 2040
= 2349 11
= 97 1949
spec 18 20 250
spec 2351 54 2352
refl 2348
law 2354
subst 2350 2269 529 2353 2355
+ 2340 0
= 2357 2295
spec 26 0 250
spec 25 20 2359
spec 2358 54 2360
subst 2342 2348 2343 2356 2361
subst 2342 2343 2334 2347 2362
s 45
= 0 2341
+ 45 1
s 2366
+ 2340 1
s 2368
= 2369 147
add0 45
law 2371
refl 2367
law 2373
subst 2370 2366 45 2372 2374
addS 45 1
law 2376
subst 2342 2367 2364 2375 2377
refl 2339
law 2379
subst 2365 2339 2364 2378 2380
= 2336 147
spec 2351 0 2352
refl 2335
law 2384
subst 2382 28 45 2383 2385
subst 2338 2364 2339 2381 2386
subst 2338 2339 2334 2363 2387
subst 2337 2335 2334 2388 2385
+ 617 8
= 2390 0
+ 54 119
= 2392 181
refl 2262
law 2394
subst 2393 28 45 2383 2395
= 2025 1999
spec 2033 20 2034
spec 2397 0 2398
subst 2391 2262 2334 2396 2399
= 2326 16
= 0 2040
= 2040 0
= 2046 147
refl 2272
law 2405
subst 2404 2082 20 2084 2406
addS 20 1
law 2408
subst 2403 2272 130 2407 2409
refl 2269
law 2411
subst 2402 2269 130 2410 2412
subst 489 2269 529 2353 2413
refl 131
law 2415
subst 2401 130 529 2414 2416
subst 2333 2261 2334 2400 2417
subst 2333 2334 2335 2389 2418
subst 2327 28 8 2332 2419
mp 132 2325 2420
intro 2421
mp 2324 250 2422
intro 2423
gen 2424
mp 91 250 2425
intro 2426
dne 2427
intro 2428
gen 2429
gen 2430
mp 138 2320 2431
intro 2432
+ 192 96
+ 2434 0
= 2435 117
imp 2436 83
all 2437
imp 2438 83
+ 191 111
+ 2440 0
= 2441 2434
imp 2442 83
all 2443
imp 2444 83
+ 2434 11
= 2446 117
spec 2443 11 250
+ 2440 21
= 2449 1949
+ 192 8
= 0 192
+ 191 20
= 0 2453
refl 2451
law 2455
subst 2454 2451 111 250 2456
refl 111
law 2458
subst 2452 111 2451 2457 2459
+ 2453 0
= 2449 2461
= 0 1002
refl 97
law 2464
subst 2463 97 20 250 2465
subst 1978 20 97 2466 1984
= 2449 0
+ 96 192
+ 8 2469
+ 0 2470
+ 2451 97
+ 2453 1002
= 0 2473
= 2473 0
+ 8 192
+ 2476 1949
+ 20 191
+ 8 111
+ 2478 2479
= 2480 0
+ 0 2469
+ 8 2482
spec 2297 0 2298
spec 35 2469 2484
+ 192 1949
+ 8 2486
+ 191 2479
+ 20 2488
= 2489 28
= 2488 0
+ 0 2434
+ 8 2440
= 2493 11
+ 0 191
= 1845 2495
spec 18 192 250
spec 2496 96 2497
refl 2492
law 2499
subst 2494 2434 2469 2498 2500
+ 1689 11
+ 8 1795
= 2502 2503
all 2504
spec 37 192 250
spec 2505 0 2506
spec 1847 96 2507
subst 2491 2492 2482 2501 2508
refl 2487
law 2510
subst 2490 2486 2482 2509 2511
+ 2478 0
+ 20 1845
= 2513 2514
+ 119 0
= 2516 2294
all 2517
spec 26 8 250
spec 2518 192 2519
spec 2515 1949 2520
subst 2481 2487 2483 2512 2521
subst 2481 2483 2471 2485 2522
+ 2476 97
+ 2478 1002
= 2525 2513
refl 2524
law 2527
subst 2526 97 1949 2004 2528
+ 0 1002
= 2473 2530
spec 2496 8 2497
refl 2472
law 2533
subst 2531 2451 2476 2532 2534
subst 2475 2524 2477 2529 2535
subst 2475 2477 2471 2523 2536
subst 2474 2472 2471 2537 2534
+ 2469 16
+ 111 191
+ 2540 1398
= 2541 0
+ 0 2476
+ 96 2543
+ 8 2478
+ 111 2545
= 2546 0
+ 96 2476
+ 0 2548
+ 111 2478
+ 8 2550
= 2551 11
+ 111 28
+ 20 112
= 2553 2554
spec 2014 8 2015
spec 2555 192 2556
refl 2549
law 2558
subst 2552 2548 2470 2557 2559
+ 111 11
+ 8 112
= 2561 2562
spec 2014 0 2015
spec 2563 2476 2564
subst 2547 2549 2471 2560 2565
+ 192 16
+ 96 2567
+ 191 1398
+ 111 2569
= 2570 112
= 2569 0
+ 0 2451
+ 8 2453
= 2574 11
refl 2573
law 2576
subst 2575 2451 2476 2532 2577
spec 1847 8 2507
subst 2572 2573 2543 2578 2579
refl 2568
law 2581
subst 2571 2567 2543 2580 2582
+ 2540 0
+ 111 1845
= 2584 2585
+ 2451 0
= 2587 2011
all 2588
spec 26 96 250
spec 2589 192 2590
spec 2586 16 2591
subst 2542 2568 2544 2583 2592
subst 2542 2544 2471 2566 2593
+ 2469 11
+ 2540 21
= 2596 2584
refl 2595
law 2598
subst 2597 11 16 2257 2599
+ 0 21
= 2449 2601
refl 2446
law 2603
subst 2602 2434 2469 2498 2604
subst 2468 2595 2539 2600 2605
subst 2468 2539 2471 2594 2606
subst 2468 2471 2472 2538 2607
subst 2462 97 20 2467 2608
subst 2450 2451 111 2460 2609
mp 2447 2448 2610
intro 2611
mp 2445 250 2612
intro 2613
gen 2614
mp 100 250 2615
intro 2616
dne 2617
mp 2439 250 2618
intro 2619
gen 2620
mp 115 250 2621
intro 2622
dne 2623
intro 2624
intro 2625
gen 2626
gen 2627
gen 2628
gen 2629
mp 129 2433 2630
intro 2631
= 112 20
imp 2633 83
all 2634
imp 2635 83
= 1742 96
imp 2637 83
all 2638
imp 2639 83
= 2561 20
spec 2638 11 250
+ 192 21
= 2643 0
= 2643 16
= 0 111
+ 192 20
= 0 2647
refl 1002
law 2649
subst 2648 1002 96 250 2650
refl 96
law 2652
subst 2646 96 1002 2651 2653
+ 0 2479
+ 1002 0
+ 2647 8
= 0 2657
= 2657 0
+ 2479 0
+ 20 192
+ 2661 8
= 2662 0
+ 8 1871
spec 35 111 2484
+ 20 2451
= 2666 28
spec 1744 0 1745
refl 2562
law 2669
subst 2667 112 1871 2668 2670
+ 2661 0
+ 20 1742
= 2672 2673
spec 2518 111 2519
spec 2674 0 2675
subst 2663 2562 2664 2671 2676
subst 2663 2664 2655 2665 2677
= 2657 16
spec 1744 8 1745
refl 2656
law 2681
subst 2679 1002 2479 2680 2682
subst 2659 2660 2655 2678 2683
subst 2658 2656 2655 2684 2682
+ 111 16
+ 192 1398
= 2687 0
+ 8 2647
= 2689 11
refl 2530
law 2691
subst 2690 1002 2479 2680 2692
spec 1848 0 1849
spec 2013 8 2694
subst 2688 2530 2655 2693 2695
= 2643 1742
refl 2561
law 2698
subst 2697 11 16 2257 2699
subst 2644 2686 2655 2696 2700
subst 2644 2655 2656 2685 2701
subst 2645 1002 96 2654 2702
subst 2644 97 20 2467 2703
mp 2641 2642 2704
intro 2705
mp 2640 250 2706
intro 2707
gen 2708
mp 100 250 2709
intro 2710
dne 2711
mp 2636 250 2712
intro 2713
gen 2714
mp 100 250 2715
intro 2716
dne 2717
intro 2718
intro 2719
gen 2720
gen 2721
gen 2722
mp 110 2632 2723
intro 2724
= 689 0
spec 90 1 250
= 2082 0
subst 2728 8 0 250 691
mp 2726 2727 2729
intro 2730
intro 2731
gen 2732
gen 2733
mp 95 2725 2734
intro 2735
spec 84 0 250
mp 6 2737 1906
intro 2738
gen 2739
mp 87 2736 2740
intro 2741
* 173 8
= 2743 0
* 0 21
* 8 173
= 2746 0
+ 1624 1601
= 2748 0
+ 70 64
+ 230 1601
= 2751 1705
spec 66 0 250
spec 65 8 2753
refl 2750
law 2755
subst 2752 64 59 2754 2756
+ 0 1601
= 2748 2758
spec 65 20 2753
refl 1623
law 2761
subst 2759 1596 70 2760 2762
subst 2749 2750 77 2757 2763
* 8 97
+ 1624 59
= 2765 2766
spec 74 0 250
spec 73 20 2768
spec 2767 8 2769
subst 2747 1623 77 2764 2770
* 173 0
* 0 173
= 2772 2773
spec 66 21 250
spec 2774 0 2775
subst 2744 2745 77 2771 2776
gen 2777
gen 2778
gen 2779
mp 81 2742 2780
intro 2781
* 20 2229
* 20 147
+ 69 2784
= 2783 2785
imp 72 2786
all 2787
* 8 2
* 8 1
+ 59 2790
= 2789 2791
ind 72
* 20 689
= 2794 0
= 69 0
+ 59 1
+ 69 1
= 2798 1386
* 20 1
= 0 2800
mul0 8
law 2802
refl 2790
law 2804
subst 2801 2790 1 2803 2805
refl 2797
law 2807
subst 2799 1 2790 2806 2808
= 0 2798
add0 59
law 2811
subst 2810 2797 59 2812 2808
subst 2796 2797 2791 2809 2813
= 2794 70
refl 2789
law 2816
subst 2815 2 0 501 2817
subst 2795 59 2791 2814 2818
mp 2792 2793 2819
* 96 2242
= 2821 0
* 20 12
* 96 266
= 2824 0
+ 68 20
* 96 21
+ 2827 96
= 2828 0
+ 71 20
+ 1388 230
+ 2831 96
= 2832 0
+ 70 20
+ 69 2834
+ 230 96
+ 1388 2836
+ 1388 0
= 2837 2838
* 96 9
= 0 2840
mulS 20 0
law 2842
refl 2784
law 2844
subst 2841 2784 2834 2843 2845
refl 2835
law 2847
subst 2839 2834 2784 2846 2848
+ 2831 0
+ 1388 1705
= 2850 2851
* 111 96
+ 2853 8
+ 2854 0
+ 2853 11
= 2855 2856
all 2857
spec 26 69 250
spec 2858 70 2859
spec 2852 20 2860
subst 2833 2835 2785 2849 2861
= 2828 1949
refl 2826
law 2864
subst 2863 68 71 250 2865
subst 2829 2830 2785 2862 2866
mulS 20 11
law 2868
subst 2825 2826 2785 2867 2869
= 2821 1605
addS 8 0
law 2872
refl 2783
law 2874
subst 2871 2229 12 2873 2875
subst 2822 2823 2785 2870 2876
intro 2877
gen 2878
mp 2788 2820 2879
gen 2880
gen 2881
mp 75 2782 2882
intro 2883
* 8 147
* 147 8
= 2885 2886
imp 65 2887
all 2888
* 0 1
= 2890 51
ind 65
= 2790 0
= 0 328
refl 51
law 2895
subst 2894 51 1 703 2896
mul0 0
law 2898
subst 2893 1 51 2897 2899
mp 2891 2892 2900
* 20 9
= 2902 0
+ 59 8
+ 69 20
= 2905 0
+ 64 8
* 9 20
= 0 2908
spec 62 0 250
spec 61 8 2910
refl 2886
law 2912
subst 2909 2886 2907 2911 2913
= 2905 45
refl 2904
law 2916
subst 2915 59 64 250 2917
subst 2906 2907 2886 2914 2918
mulS 8 0
law 2920
subst 2903 2904 2886 2919 2921
intro 2922
gen 2923
mp 2889 2901 2924
gen 2925
mp 67 2884 2926
intro 2927
* 9 147
+ 2885 147
= 2929 2930
imp 61 2931
all 2932
* 147 1
+ 2890 1
= 2934 2935
ind 61
* 9 1
= 2938 0
+ 2790 1
= 0 2940
add0 2890
law 2942
refl 2935
law 2944
subst 2941 2935 2890 2943 2945
= 0 2790
refl 2890
law 2948
subst 2947 2890 1 2899 2949
subst 799 2890 2935 2946 2950
mul0 147
law 2952
subst 2939 1 2935 2951 2953
mp 2936 2937 2954
* 130 9
= 2956 0
+ 58 9
* 130 8
+ 2959 130
= 2960 0
+ 60 9
+ 69 8
+ 2963 130
= 2964 0
+ 60 8
s 2966
+ 2963 20
s 2968
= 2969 0
+ 2904 0
s 2971
+ 2905 8
s 2973
= 2974 0
+ 2904 147
+ 2905 9
= 2977 314
= 0 2902
refl 2885
law 2980
subst 2979 2885 2904 2921 2981
refl 2976
law 2983
subst 2978 2904 2885 2982 2984
= 0 2977
addS 2904 0
law 2987
subst 2986 2976 2972 2988 2984
subst 2975 2976 2930 2985 2989
= 2969 147
+ 2963 0
+ 1386 8
= 2992 2993
+ 1391 0
+ 2838 8
= 2995 2996
all 2997
spec 32 59 250
spec 2998 0 2999
spec 2994 8 3000
refl 2967
law 3002
subst 2991 2966 2971 3001 3003
subst 2970 2972 2930 2990 3004
addS 60 8
law 3006
subst 2965 2967 2930 3005 3007
= 2960 2234
refl 2958
law 3010
subst 3009 58 60 250 3011
subst 2961 2962 2930 3008 3012
mulS 9 0
law 3014
subst 2957 2958 2930 3013 3015
intro 3016
gen 3017
mp 2933 2955 3018
gen 3019
mp 63 2928 3020
intro 3021
* 54 147
= 3023 147
imp 56 3024
all 3025
* 54 1
= 3027 1
ind 56
mul0 54
law 3030
mp 3028 3029 3031
* 54 9
= 3033 0
= 324 0
s 602
s 533
= 3037 0
s 55
s 323
= 3040 147
refl 3039
law 3042
subst 3041 55 0 250 3043
= 3037 147
add0 55
law 3046
refl 3036
law 3048
subst 3045 602 55 3047 3049
subst 3038 3039 147 3044 3050
addS 55 1
law 3052
subst 3035 3036 147 3051 3053
mulS 54 0
law 3055
subst 3034 423 147 3054 3056
intro 3057
gen 3058
mp 3026 3032 3059
mp 57 3022 3060
intro 3061
* 1 147
= 3063 1
imp 52 3064
all 3065
* 1 1
= 3067 1
ind 52
mul0 1
law 3070
mp 3068 3069 3071
* 1 9
= 3073 0
= 329 0
add0 51
law 3076
subst 3075 51 1 250 3077
mulS 1 0
law 3079
subst 3074 422 1 3078 3080
intro 3081
gen 3082
mp 3066 3072 3083
mp 53 3062 3084
intro 3085
= 97 28
= 96 20
imp 3087 3088
= 112 11
imp 3090 949
all 3091
spec 43 20 250
spec 3092 8 3093
spec 3089 0 3094
= 119 0
= 2340 0
spec 17 8 1923
subst 3097 16 11 3098 250
subst 3096 45 11 3099 2383
mp 39 3095 3100
intro 3101
gen 3102
gen 3103
gen 3104
mp 50 3086 3105
intro 3106
+ 20 147
= 3108 2229
imp 3109 40
imp 41 3110
all 3111
= 689 2
imp 3113 88
ind 41
subst 2728 2 0 501 250
subst 172 689 0 3116 2249
intro 3117
mp 3114 3115 3118
= 2335 12
inj 28 11
law 3121
+ 96 9
= 3123 0
subst 3124 2229 12 2873 250
= 0 3123
addS 20 0
law 3127
refl 3108
law 3129
subst 3126 3108 2335 3128 3130
subst 2338 3108 12 3125 3131
mp 3120 3122 3132
mp 39 250 3133
intro 3134
intro 3135
gen 3136
mp 3112 3119 3137
gen 3138
gen 3139
mp 44 3107 3140
intro 3141
+ 96 21
= 3143 0
+ 173 8
= 3145 0
+ 1430 0
+ 20 97
= 3147 3148
spec 2518 20 2519
spec 3149 0 3150
= 3145 16
spec 2351 8 2352
refl 22
law 3154
subst 3152 21 1398 3153 3155
subst 3146 1399 34 3151 3156
= 0 3145
+ 96 28
= 1001 3159
= 2656 2561
all 3161
spec 26 20 250
spec 3162 8 3163
spec 3160 0 3164
subst 3158 22 23 3165 3155
subst 3144 22 34 3157 3166
gen 3167
gen 3168
gen 3169
mp 38 3142 3170
intro 3171
+ 20 16
+ 119 20
= 0 3174
spec 3162 0 3163
spec 2517 8 3176
refl 29
law 3178
subst 3175 29 3173 3177 3179
= 3143 97
refl 23
law 3182
subst 3181 11 16 2257 3183
subst 3144 3173 29 3180 3184
subst 3146 23 29 3185 3165
gen 3186
gen 3187
gen 3188
mp 33 3172 3189
intro 3190
+ 21 147
+ 20 2229
= 3192 3193
imp 24 3194
all 3195
+ 11 1
+ 8 2
= 3197 3198
ind 24
+ 21 1
= 3201 0
= 21 28
= 0 689
refl 2
law 3205
subst 3204 2 0 501 3206
refl 11
law 3208
subst 3203 0 2 3207 3209
add0 11
law 3211
subst 3202 11 3198 3210 3212
mp 3199 3200 3213
+ 173 9
= 3215 0
s 22
s 3145
= 3218 0
s 23
s 3143
= 3221 0
+ 20 12
+ 96 266
= 3224 97
= 0 2242
subst 3226 2229 12 2873 2304
refl 3223
law 3228
subst 3225 12 2229 3227 3229
= 0 3224
addS 20 11
law 3232
subst 3231 3223 3220 3233 3229
subst 3222 3223 3193 3230 3234
= 3218 147
refl 3217
law 3237
subst 3236 22 23 250 3238
subst 3219 3220 3193 3235 3239
addS 21 0
law 3241
subst 3216 3217 3193 3240 3242
intro 3243
gen 3244
mp 3196 3214 3245
gen 3246
gen 3247
mp 27 3191 3248
intro 3249
+ 147 8
= 2229 3251
imp 17 3252
all 3253
= 2 5
ind 17
= 0 683
refl 5
law 3258
subst 3257 5 0 1906 3259
subst 2726 0 5 3260 501
mp 3255 3256 3261
+ 9 20
= 0 3263
spec 14 0 250
spec 13 8 3265
refl 3251
law 3267
subst 3264 3251 1457 3266 3268
= 266 147
subst 3270 11 16 250 1468
subst 821 1457 3251 3269 3271
subst 2243 12 3251 3272 2873
intro 3273
gen 3274
mp 3254 3262 3275
gen 3276
mp 19 3250 3277
intro 3278
+ 9 147
s 2229
= 3280 3281
imp 13 3282
all 3283
+ 147 1
= 3285 1928
ind 13
+ 9 1
= 3288 0
subst 2196 0 2 3207 2218
add0 147
law 3291
subst 3289 147 1928 3290 3292
mp 3286 3287 3293
+ 130 9
= 3295 0
s 10
s 2244
= 3298 0
s 12
s 266
= 3301 147
refl 3300
law 3303
subst 3302 12 2229 3227 3304
= 3298 147
refl 3297
law 3307
subst 3306 10 12 250 3308
subst 3299 3300 3281 3305 3309
addS 9 0
law 3311
subst 3296 3297 3281 3310 3312
intro 3313
gen 3314
mp 3284 3294 3315
gen 3316
mp 15 3279 3317
intro 3318
+ 1 147
= 3320 147
imp 6 3321
all 3322
ind 6
mp 538 3324 508
+ 1 9
= 3326 0
= 1039 147
refl 1080
law 3329
subst 3328 5 0 250 3330
addS 1 0
law 3332
subst 3327 1080 147 3331 3333
intro 3334
gen 3335
mp 3323 3325 3336
mp 7 3319 3337
intro 3338
gen 501
mp 4 3339 3340"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → False) → False)) → False)) → (((((((n0 = 0) → ((n1 = 0) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False)) → (((∀ n3 : Nat, (((((n0 * n2) + (n1 * n2)) + n3) = ((n1 * n2) + (n0 * n2))) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∃ n3 : Nat, ((n0 + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → False))) ∧ ((((n0 = 0) ∧ (n1 = 0)) → (∃ n3 : Nat, ((n0 + n3) = n1))) ∧ (∃ n3 : Nat, ((((n0 * n2) + (n1 * n2)) + n3) = ((n1 * n2) + (n0 * n2))))))))) :=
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
