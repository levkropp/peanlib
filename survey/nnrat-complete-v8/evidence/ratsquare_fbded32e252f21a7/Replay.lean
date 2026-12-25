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
* 89 89
= 2 171
imp 172 5
all 173
imp 174 5
* 93 93
= 2 176
imp 177 5
all 178
imp 179 5
imp 180 16
imp 175 181
all 182
= 2 89
imp 184 5
all 185
imp 186 5
= 2 93
imp 188 5
all 189
imp 190 5
imp 191 16
imp 187 192
all 193
imp 183 194
all 195
all 196
imp 197 5
imp 170 198
imp 199 5"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 372 766
all 825
imp 768 826
imp 398 827
all 828
all 829
all 830
imp 768 799
all 832
all 833
= 25 69
imp 835 89
all 836
imp 837 89
imp 264 838
all 839
all 840
imp 202 118
imp 429 842
all 843
all 844
= 48 5
imp 846 89
all 847
imp 848 89
imp 849 201
all 850
imp 249 114
imp 429 852
all 853
all 854
imp 776 765
all 856
imp 507 797
all 858
imp 826 859
imp 429 860
imp 494 861
all 862
all 863
all 864
all 865
= 70 137
imp 867 89
all 868
imp 869 89
= 70 122
imp 871 89
all 872
imp 873 89
imp 372 368
imp 507 875
all 876
imp 877 89
imp 874 878
imp 879 89
imp 880 89
imp 870 881
imp 882 89
* 5 17
* 884 1
* 5 137
= 885 886
imp 887 89
all 888
imp 889 89
* 5 122
= 885 891
imp 892 89
all 893
imp 894 89
all 755
imp 896 89
imp 895 897
imp 898 89
imp 899 89
imp 890 900
imp 901 89
imp 883 902
all 903
all 904
all 905
all 906
= 59 594
imp 908 89
all 909
imp 910 89
imp 911 766
all 912
imp 768 913
imp 826 914
all 915
all 916
all 917
imp 372 797
all 919
imp 507 766
all 921
* 433 137
= 59 923
imp 924 89
all 925
imp 926 89
imp 803 765
imp 927 928
all 929
imp 826 930
imp 922 931
imp 920 932
imp 859 933
all 934
all 935
all 936
all 937
= 69 137
imp 871 768
imp 939 940
imp 315 941
imp 738 942
all 943
all 944
all 945
all 946
all 947
* 122 122
= 59 949
imp 950 89
all 951
imp 952 89
* 17 17
= 59 954
imp 955 89
all 956
imp 957 89
imp 958 765
imp 953 959
all 960
imp 961 768
all 962
all 963
v n11
= 59 965
imp 966 89
all 967
imp 968 89
v n9
= 59 970
imp 971 89
all 972
imp 973 89
imp 974 765
imp 969 975
all 976
v n10
= 59 978
imp 979 89
all 980
imp 981 89
v n8
= 59 983
imp 984 89
all 985
imp 986 89
imp 987 765
imp 982 988
all 989
* 725 1
= 991 978
imp 992 89
all 993
imp 994 89
v n7
= 991 996
imp 997 89
all 998
imp 999 89
= 59 996
imp 1001 89
all 1002
imp 1003 89
imp 987 1004
imp 969 1005
all 1006
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
= 436 970
imp 1014 89
all 1015
imp 1016 89
= 436 983
imp 1018 89
all 1019
imp 1020 89
imp 974 729
imp 982 1022
all 1023
imp 1024 89
imp 1021 1025
imp 1026 89
imp 1027 89
imp 1017 1028
imp 1029 89
= 260 725
imp 1031 89
all 1032
imp 1033 89
= 260 433
imp 1035 89
all 1036
imp 1037 89
* 433 122
= 1039 970
= 156 983
= 467 996
= 436 725
* 725 433
* 1044 1
* 978 970
= 1045 1046
imp 1047 89
all 1048
imp 1049 89
* 983 996
= 1045 1051
imp 1052 89
all 1053
imp 1054 89
* 965 978
= 59 1056
imp 1057 89
all 1058
imp 1059 89
* 970 983
= 59 1061
imp 1062 89
all 1063
imp 1064 89
* 996 725
= 59 1066
imp 1067 89
all 1068
imp 1069 89
imp 1065 1070
imp 1060 1071
all 1072
imp 1073 89
imp 1055 1074
imp 1075 89
imp 1076 89
imp 1050 1077
imp 1078 89
imp 1079 89
imp 930 1080
imp 1081 89
imp 1043 1082
imp 1042 1083
imp 1041 1084
imp 1040 1085
imp 1038 1086
imp 1034 1087
imp 1030 1088
imp 1013 1089
imp 990 1090
imp 977 1091
all 1092
all 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
hyp
imp 729 813
all 1104
imp 507 813
all 1106
imp 729 766
all 1108
= 59 1044
imp 1110 89
all 1111
imp 1112 89
= 59 156
imp 1114 89
all 1115
imp 1116 89
imp 1117 765
imp 1113 1118
all 1119
imp 922 1120
imp 1109 1121
imp 1107 1122
imp 1105 1123
imp 1004 797
all 1125
imp 729 797
all 1127
imp 1004 766
all 1129
imp 1070 928
all 1131
imp 1109 1132
imp 1130 1133
imp 1128 1134
imp 1126 1135
all 1136
imp 987 797
all 1138
imp 987 766
all 1140
* 983 137
= 59 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 928
all 1147
imp 826 1148
imp 1141 1149
imp 920 1150
imp 1139 1151
all 1152
all 1153
spec 937 122 1103
spec 1154 17 1155
spec 1137 5 1156
spec 1124 1 1157
= 70 983
imp 1159 89
all 1160
imp 1161 89
= 469 978
imp 1163 89
all 1164
imp 1165 89
= 436 965
imp 1167 89
all 1168
imp 1169 89
v n12
= 59 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 766
all 1176
imp 1177 1105
imp 406 1178
imp 1170 1179
= 991 1171
imp 1181 89
all 1182
imp 1183 89
v n13
= 59 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 766
all 1190
imp 1191 1126
imp 429 1192
imp 1184 1193
all 1194
* 996 1
= 1196 122
imp 1197 89
all 1198
imp 1199 89
imp 826 1139
imp 429 1201
imp 1200 1202
all 1203
all 1204
spec 865 122 1103
spec 1205 970 1206
spec 1195 5 1207
spec 1180 996 1208
* 122 433
= 1210 970
spec 1164 433 1103
* 137 725
= 1213 1
* 725 137
= 1 1215
* 1 725
= 991 1217
spec 66 433 1103
spec 1218 122 1219
refl 1039
law 1221
subst 1216 1039 1210 1220 1222
subst 1214 1039 970 1103 1223
mp 1211 1212 1224
intro 1225
mp 1166 1209 1226
= 886 996
spec 1160 137 1103
= 739 1
* 433 17
= 1 1231
* 1 433
= 436 1233
spec 66 137 1103
spec 1234 5 1235
refl 467
law 1237
subst 1232 467 886 1236 1238
subst 1230 467 996 1103 1239
mp 1228 1229 1240
intro 1241
mp 1162 1227 1242
mp 977 1243 1103
mp 859 1158 1244
= 991 970
imp 1246 89
all 1247
imp 1248 89
imp 982 1004
imp 969 1250
all 1251
imp 1252 89
imp 1249 1253
imp 1254 89
imp 1255 89
imp 995 1256
imp 1257 89
imp 1018 922
imp 1040 1259
imp 1034 1260
imp 1258 1261
= 1196 965
imp 1263 89
all 1264
imp 1265 89
= 1196 978
imp 1267 89
all 1268
imp 1269 89
imp 969 987
imp 1175 1271
all 1272
imp 1273 89
imp 1270 1274
imp 1275 89
imp 1276 89
imp 1266 1277
imp 1278 89
= 260 996
imp 1280 89
all 1281
imp 1282 89
* 725 5
= 1284 978
imp 1246 768
imp 1285 1286
imp 1283 1287
imp 1279 1288
all 1289
= 316 1171
imp 1291 89
all 1292
imp 1293 89
= 316 965
imp 1295 89
all 1296
imp 1297 89
imp 1175 372
imp 1189 1299
all 1300
imp 1301 89
imp 1298 1302
imp 1303 89
imp 1304 89
imp 1294 1305
imp 1306 89
= 69 965
= 70 978
imp 1309 768
imp 1308 1310
imp 315 1311
imp 1307 1312
all 1313
all 1314
= 316 1185
imp 1316 89
all 1317
imp 1318 89
v n14
= 59 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 730
all 1325
imp 1326 89
imp 724 1327
imp 1328 89
imp 1329 89
imp 1319 1330
imp 1331 89
= 69 1171
imp 1333 940
imp 315 1334
imp 1332 1335
all 1336
all 1337
all 1338
spec 947 983 1103
spec 1339 996 1340
spec 1315 137 1341
spec 1290 17 1342
spec 1262 5 1343
mp 1030 1344 1103
mp 1038 1345 1103
mp 1041 1346 1103
mp 1042 1347 1103
mp 920 1245 1348
= 1196 983
imp 1350 89
all 1351
imp 1352 89
imp 974 987
imp 1175 1354
all 1355
imp 1356 89
imp 1353 1357
imp 1358 89
imp 1359 89
imp 1266 1360
imp 1361 89
= 1215 978
imp 997 1109
imp 1363 1364
imp 1283 1365
imp 1362 1366
* 983 1
= 1368 1171
imp 1369 89
all 1370
imp 1371 89
= 1368 970
imp 1373 89
all 1374
imp 1375 89
imp 982 974
imp 1189 1377
all 1378
imp 1379 89
imp 1376 1380
imp 1381 89
imp 1382 89
imp 1372 1383
imp 1384 89
= 260 983
imp 1386 89
all 1387
imp 1388 89
* 996 5
= 1390 965
imp 1350 768
imp 1391 1392
imp 1389 1393
imp 1385 1394
all 1395
= 316 978
imp 1397 89
all 1398
imp 1399 89
imp 969 372
imp 1324 1401
all 1402
imp 1403 89
imp 1400 1404
imp 1405 89
imp 1406 89
imp 1319 1407
imp 1408 89
= 70 970
imp 1410 768
imp 1333 1411
imp 315 1412
imp 1409 1413
all 1414
all 1415
= 316 1320
imp 1417 89
all 1418
imp 1419 89
v n15
= 59 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 730
all 1426
imp 1427 89
imp 724 1428
imp 1429 89
imp 1430 89
imp 1420 1431
imp 1432 89
= 69 1185
imp 1434 940
imp 315 1435
imp 1433 1436
all 1437
all 1438
all 1439
spec 947 970 1103
spec 1440 725 1441
spec 1416 433 1442
spec 1396 122 1443
spec 1367 1 1444
mp 1013 1445 1103
mp 1034 1446 1103
mp 1040 1447 1103
mp 1043 1448 1103
mp 922 1349 1449
= 316 970
imp 1451 89
all 1452
imp 1453 89
imp 969 766
all 1455
imp 1456 859
imp 429 1457
imp 1166 1458
imp 1177 1128
imp 429 1460
imp 1170 1461
all 1462
= 991 122
imp 1464 89
all 1465
imp 1466 89
imp 826 1126
imp 429 1468
imp 1467 1469
all 1470
all 1471
spec 865 17 1103
spec 1472 983 1473
spec 1463 1 1474
spec 1459 725 1475
= 744 983
spec 1452 137 1103
= 1210 1
= 1 1039
spec 1234 17 1235
refl 156
law 1482
subst 1480 156 744 1481 1483
subst 1479 156 983 1103 1484
mp 1477 1478 1485
intro 1486
mp 1454 1476 1487
= 1233 725
spec 1002 433 1103
* 5 725
= 1491 1
= 1 1284
spec 1218 1 1219
refl 436
law 1495
subst 1493 436 1233 1494 1496
subst 1492 436 725 1103 1497
mp 1489 1490 1498
intro 1499
mp 1004 1488 1500
mp 990 1501 1103
mp 826 1450 1502
mp 930 1103 1503
* 1171 965
= 59 1505
imp 1506 89
all 1507
imp 1508 89
= 59 1046
imp 1510 89
all 1511
imp 1512 89
imp 1513 249
imp 1509 1514
all 1515
imp 1516 89
imp 1065 1517
imp 1518 89
imp 1519 89
imp 1060 1520
imp 1521 89
* 923 51
* 1044 51
= 1524 1
* 137 433
= 1 1044
spec 1218 137 1219
refl 923
law 1529
subst 1527 923 1526 1528 1530
* 1526 51
spec 53 1526 1103
= 1524 52
refl 1523
law 1535
subst 1534 923 1526 1528 1536
subst 1525 1532 1526 1533 1537
subst 1525 1526 923 1531 1538
* 1066 51
* 1540 1
= 1541 1056
imp 1542 89
all 1543
imp 1544 89
= 1541 5
imp 1546 89
all 1547
imp 1548 89
* 1051 51
= 59 1550
imp 1551 89
all 1552
imp 1553 89
imp 249 1554
imp 1509 1555
all 1556
imp 1557 89
imp 1549 1558
imp 1559 89
imp 1560 89
imp 1545 1561
imp 1562 89
* 923 59
* 1044 69
= 1565 1
* 467 436
* 1231 1284
= 1568 1
* 996 436
* 983 1284
= 1571 1368
refl 1570
law 1573
subst 1572 436 725 1103 1574
* 1 1284
= 1568 1576
refl 1567
law 1578
subst 1577 467 996 1103 1579
subst 1569 1570 1066 1575 1580
* 5 1526
* 1 1582
= 1 1568
* 886 1233
* 739 1491
= 1586 1
* 1 1526
* 5 1588
* 433 725
* 5 1590
* 17 1591
= 1592 1
* 64 1526
* 5 70
= 885 1595
spec 86 1 1103
spec 85 5 1597
spec 1596 1526 1598
* 59 1526
* 69 1590
* 1 1590
= 1601 1602
* 1 17
= 70 1604
spec 66 5 1103
spec 1605 1 1606
refl 1600
law 1608
subst 1603 59 64 1607 1609
= 1 1601
* 158 1
* 122 59
= 1612 1613
all 1614
spec 86 5 1103
spec 1615 1 1616
spec 84 1526 1617
subst 1611 1600 1589 1618 1609
subst 1593 1600 1594 1610 1619
subst 1593 1594 1583 1599 1620
* 137 1233
* 5 1622
* 433 1491
* 17 1624
= 1625 70
= 1624 1
* 1 137
* 1628 433
* 5 433
* 1630 1
* 5 436
= 1631 1632
spec 85 137 1597
spec 1633 433 1634
* 469 433
* 434 725
= 1637 1217
spec 1234 1 1235
refl 1636
law 1640
subst 1638 469 1628 1639 1641
= 1 1637
* 434 1
* 433 59
= 1644 1645
* 1284 1
* 725 59
= 1647 1648
all 1649
spec 86 137 1103
spec 1650 1 1651
spec 1646 433 1652
subst 1643 1636 1622 1653 1641
subst 1627 1636 1629 1642 1654
subst 1627 1629 1588 1635 1655
refl 1623
law 1657
subst 1626 1622 1588 1656 1658
* 739 1
* 17 436
= 1660 1661
spec 1615 137 1616
spec 1662 1233 1663
subst 1587 1623 1589 1659 1664
subst 1587 1589 1583 1621 1665
* 886 436
* 739 1284
= 1668 1660
refl 1667
law 1670
subst 1669 436 1233 1494 1671
subst 1577 467 886 1236 1579
subst 1569 1667 1585 1672 1673
subst 1569 1585 1583 1666 1674
subst 1584 1567 1583 1675 1579
* 1526 64
* 1590 884
= 1678 1
* 1 1630
* 137 1680
* 17 725
* 5 1682
* 433 1683
= 1684 1
* 137 1630
* 1 1686
* 433 1682
* 5 1688
= 1689 59
= 1688 1
* 886 433
spec 1662 433 1663
* 467 433
* 1231 725
= 1695 1217
refl 1694
law 1697
subst 1696 467 886 1236 1698
= 1 1695
* 1231 1
* 433 70
= 1701 1702
spec 1650 5 1651
spec 1703 433 1704
subst 1700 1694 1686 1705 1698
subst 1691 1694 1692 1699 1706
subst 1691 1692 1582 1693 1707
refl 1687
law 1709
subst 1690 1686 1582 1708 1710
* 1628 1630
spec 1633 1630 1634
* 469 1630
* 434 1682
* 1 1682
= 1715 1716
refl 1714
law 1718
subst 1717 469 1628 1639 1719
= 1 1715
spec 1646 1630 1652
subst 1721 1714 1681 1722 1719
subst 1685 1714 1712 1720 1723
subst 1685 1712 1687 1713 1724
subst 1685 1687 1583 1711 1725
* 433 64
* 137 1727
* 725 884
* 433 1729
= 1730 436
= 1729 1
* 1 434
* 725 17
* 5 1734
= 1735 59
spec 1218 5 1219
refl 1733
law 1738
subst 1736 434 1630 1737 1739
* 1233 5
* 1491 1
* 5 991
= 1742 1743
spec 85 433 1597
spec 1744 5 1745
* 436 5
* 1284 17
= 1748 1604
refl 1747
law 1750
subst 1749 436 1233 1494 1751
= 1 1748
* 1390 1
* 996 59
= 1754 1755
all 1756
spec 86 433 1103
spec 1757 1 1758
spec 1649 5 1759
subst 1753 1747 1727 1760 1751
subst 1732 1747 1741 1752 1761
subst 1732 1741 1733 1746 1762
subst 1732 1733 1680 1740 1763
refl 1728
law 1765
subst 1731 1727 1680 1764 1766
* 1590 1
* 433 991
= 1768 1769
spec 1650 433 1651
spec 1770 64 1771
subst 1679 1728 1681 1767 1772
subst 1679 1681 1583 1726 1773
* 1526 59
* 1590 69
= 1776 1768
refl 1775
law 1778
subst 1777 59 64 1607 1779
* 1 69
= 1565 1781
refl 1564
law 1783
subst 1782 923 1526 1528 1784
subst 1566 1775 1677 1780 1785
subst 1566 1677 1583 1774 1786
subst 1566 1583 1567 1676 1787
subst 1566 1567 1066 1581 1788
* 1066 536
= 1541 1790
imp 1791 89
all 1792
imp 1793 89
* 1051 594
= 59 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 1554
imp 249 1800
all 1801
imp 1802 89
imp 1794 1803
imp 1804 89
imp 1805 89
imp 1549 1806
imp 1807 89
* 923 536
* 1044 594
= 1810 1
* 1039 156
* 1215 1039
= 1813 1
* 970 156
* 978 1039
* 978 1
= 1816 1817
refl 1815
law 1819
subst 1818 156 983 1103 1820
* 1 1039
= 1813 1822
refl 1812
law 1824
subst 1823 1039 970 1103 1825
subst 1814 1815 1061 1821 1826
* 122 1526
* 17 1828
= 1 1813
* 1210 744
* 1213 1210
= 1832 1
* 17 1526
* 122 1834
* 122 1590
* 137 1836
= 1837 1
* 749 1526
* 122 137
* 1840 1
* 122 469
= 1841 1842
* 467 1
* 137 59
= 1844 1845
all 1846
spec 86 17 1103
spec 1847 122 1848
spec 1843 1526 1849
* 536 1526
* 594 1590
= 1852 1602
= 469 1628
spec 66 122 1103
spec 1854 17 1855
refl 1851
law 1857
subst 1853 536 749 1856 1858
= 1 1852
* 594 1
* 137 316
= 1861 1862
all 1646
spec 86 122 1103
spec 1864 17 1865
spec 1863 1526 1866
subst 1860 1851 1835 1867 1858
subst 1838 1851 1839 1859 1868
subst 1838 1839 1829 1850 1869
* 433 744
* 122 1871
* 725 1210
* 137 1873
= 1874 469
= 1873 1
* 17 923
* 122 1044
= 1878 316
refl 1877
law 1880
subst 1879 923 1526 1528 1881
* 739 137
* 122 725
* 1884 1
* 122 991
= 1885 1886
spec 1847 433 1848
spec 1887 137 1888
* 1231 137
* 725 122
* 1891 433
= 1892 1233
spec 1218 17 1219
refl 1890
law 1895
subst 1893 1231 739 1894 1896
= 1 1892
* 1891 1
* 725 316
= 1899 1900
spec 1757 17 1758
spec 1901 137 1902
subst 1898 1890 1871 1903 1896
subst 1876 1890 1883 1897 1904
subst 1876 1883 1877 1889 1905
subst 1876 1877 1834 1882 1906
refl 1872
law 1908
subst 1875 1871 1834 1907 1909
* 1213 1
* 137 991
= 1911 1912
spec 1864 433 1865
spec 1913 744 1914
subst 1833 1872 1835 1910 1915
subst 1833 1835 1829 1870 1916
* 1210 156
* 1213 1039
= 1919 1911
refl 1918
law 1921
subst 1920 156 744 1481 1922
subst 1823 1039 1210 1220 1825
subst 1814 1918 1831 1923 1924
subst 1814 1831 1829 1917 1925
subst 1830 1812 1829 1926 1825
* 1526 749
* 1590 1840
= 1929 1
* 17 1210
* 137 1931
* 122 1213
* 433 1933
= 1934 1
* 137 1210
* 17 1936
* 433 1213
* 122 1938
= 1939 316
= 1938 1
* 1840 433
* 1526 1
* 137 436
= 1943 1944
spec 1864 137 1865
spec 1945 433 1946
* 594 433
* 923 725
= 1949 1217
spec 1234 122 1235
refl 1948
law 1952
subst 1950 594 1840 1951 1953
= 1 1949
* 923 1
* 433 469
= 1956 1957
spec 1650 122 1651
spec 1958 433 1959
subst 1955 1948 1936 1960 1953
subst 1941 1948 1942 1954 1961
subst 1941 1942 1828 1947 1962
refl 1937
law 1964
subst 1940 1936 1828 1963 1965
* 744 1210
* 1210 1
* 122 436
= 1968 1969
spec 1847 137 1848
spec 1970 1210 1971
* 156 1210
* 1039 1213
* 1 1213
= 1974 1975
refl 1973
law 1977
subst 1976 156 744 1481 1978
= 1 1974
* 1039 1
* 433 316
= 1981 1982
spec 1650 17 1651
spec 1983 1210 1984
subst 1980 1973 1932 1985 1978
subst 1935 1973 1967 1979 1986
subst 1935 1967 1937 1972 1987
subst 1935 1937 1829 1966 1988
* 433 749
* 137 1990
* 725 1840
* 433 1992
= 1993 436
= 1992 1
* 17 1039
* 122 1215
= 1997 316
refl 1996
law 1999
subst 1998 1039 1210 1220 2000
* 739 122
spec 1887 122 1888
* 1231 122
* 1891 137
= 2005 1628
refl 2004
law 2007
subst 2006 1231 739 1894 2008
= 1 2005
spec 1901 122 1902
subst 2010 2004 1990 2011 2008
subst 1995 2004 2002 2009 2012
subst 1995 2002 1996 2003 2013
subst 1995 1996 1931 2001 2014
refl 1991
law 2016
subst 1994 1990 1931 2015 2017
spec 1770 749 1771
subst 1930 1991 1932 2018 2019
subst 1930 1932 1829 1989 2020
* 1526 536
* 1590 594
= 2023 1768
refl 2022
law 2025
subst 2024 536 749 1856 2026
* 1 594
= 1810 2028
refl 1809
law 2030
subst 2029 923 1526 1528 2031
subst 1811 2022 1928 2027 2032
subst 1811 1928 1829 2021 2033
subst 1811 1829 1812 1927 2034
subst 1811 1812 1061 1827 2035
= 55 594
imp 2037 89
all 2038
imp 2039 89
= 55 69
imp 2041 89
all 2042
imp 2043 89
imp 803 776
imp 927 2045
all 2046
imp 2047 89
imp 2044 2048
imp 2049 89
imp 2050 89
imp 2040 2051
imp 2052 89
= 55 923
imp 2054 89
all 2055
imp 2056 89
= 55 536
imp 2058 89
all 2059
imp 2060 89
imp 911 776
imp 1113 2062
all 2063
imp 2064 89
imp 2061 2065
imp 2066 89
imp 2067 89
imp 2057 2068
imp 2069 89
* 5 51
* 2071 1
* 5 923
= 2072 2073
imp 2074 89
all 2075
imp 2076 89
* 5 536
= 2072 2078
imp 2079 89
all 2080
imp 2081 89
* 17 1044
= 59 2083
imp 2084 89
all 2085
imp 2086 89
* 17 594
= 59 2088
imp 2089 89
all 2090
imp 2091 89
* 17 51
= 59 2093
imp 2094 89
all 2095
imp 2096 89
imp 2092 2097
imp 2087 2098
all 2099
imp 2100 89
imp 2082 2101
imp 2102 89
imp 2103 89
imp 2077 2104
imp 2105 89
imp 2070 2106
= 70 1044
imp 2108 89
all 2109
imp 2110 89
= 70 594
imp 2112 89
all 2113
imp 2114 89
imp 927 368
imp 1070 2116
all 2117
imp 2118 89
imp 2115 2119
imp 2120 89
imp 2121 89
imp 2111 2122
imp 2123 89
* 5 1044
= 885 2125
imp 2126 89
all 2127
imp 2128 89
* 5 594
= 885 2130
imp 2131 89
all 2132
imp 2133 89
* 17 1066
= 59 2135
imp 2136 89
all 2137
imp 2138 89
= 59 1877
imp 2140 89
all 2141
imp 2142 89
imp 2143 753
imp 2139 2144
all 2145
imp 2146 89
imp 2134 2147
imp 2148 89
imp 2149 89
imp 2129 2150
imp 2151 89
imp 2124 2152
all 2153
= 70 1066
imp 2155 89
all 2156
imp 2157 89
= 59 1051
imp 2159 89
all 2160
imp 2161 89
imp 2162 875
all 2163
imp 2164 89
imp 874 2165
imp 2166 89
imp 2167 89
imp 2158 2168
imp 2169 89
* 5 1066
= 885 2171
imp 2172 89
all 2173
imp 2174 89
* 17 1051
= 59 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 754
all 2181
imp 2182 89
imp 895 2183
imp 2184 89
imp 2185 89
imp 2175 2186
imp 2187 89
imp 2170 2188
all 2189
all 2190
spec 906 536 1103
spec 2191 59 2192
spec 2154 51 2193
spec 2107 923 2194
imp 1113 766
all 2196
imp 1113 777
all 2198
imp 2199 89
imp 97 2200
imp 2201 89
imp 2202 89
imp 2057 2203
imp 2204 89
imp 2197 2205
spec 787 536 1103
spec 2206 59 2207
mp 930 2208 1503
mp 2053 2195 2209
subst 1808 1809 1061 2036 2210
subst 1563 1564 1066 1789 2211
subst 1522 1523 923 1539 2212
mp 1079 1504 2213
intro 2214
intro 2215
intro 2216
intro 2217
intro 2218
intro 2219
intro 2220
intro 2221
intro 2222
intro 2223
intro 2224
gen 2225
gen 2226
gen 2227
gen 2228
gen 2229
gen 2230
gen 2231
gen 2232
gen 2233
gen 2234
mp 1102 1103 2235
* 5 5
= 59 2237
imp 2238 89
all 2239
imp 2240 89
= 70 954
imp 2242 89
all 2243
imp 2244 89
= 316 949
imp 2246 89
all 2247
imp 2248 89
* 137 137
= 59 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 766
all 2255
imp 2256 920
imp 429 2257
imp 2249 2258
* 1 1
= 469 2250
imp 2261 89
all 2262
imp 2263 89
* 433 433
= 59 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 766
all 2270
imp 2271 859
imp 429 2272
imp 2264 2273
all 2274
= 436 122
imp 2276 89
all 2277
imp 2278 89
imp 826 1128
imp 429 2280
imp 2279 2281
all 2282
all 2283
spec 865 5 1103
spec 2284 2237 2285
spec 2275 1 2286
spec 2259 2260 2287
= 2237 2237
spec 2243 5 1103
refl 2237
law 2291
mp 2289 2290 2292
intro 2293
mp 2245 2288 2294
= 2260 2260
spec 2239 1 1103
refl 2260
law 2298
mp 2296 2297 2299
intro 2300
mp 2241 2295 2301
mp 961 2302 1103
intro 2303
gen 2304
gen 2305
mp 964 2236 2306
intro 2307
intro 2308
spec 856 1 1103
* 137 51
= 1844 2311
imp 2312 89
all 2313
imp 2314 89
imp 647 89
= 137 0
imp 2317 89
= 1701 434
imp 2319 89
all 2320
imp 2321 89
imp 2322 429
imp 2318 2323
= 433 0
imp 2325 89
* 1734 1
= 2327 1284
imp 2328 89
all 2329
imp 2330 89
imp 2331 429
imp 2326 2332
all 2333
spec 715 122 1103
spec 2334 1 2335
spec 2324 51 2336
= 0 122
= 0 1
imp 2339 89
imp 264 2340
spec 199 0 1103
spec 2341 122 2342
mp 653 2343 1103
= 1 137
refl 122
law 2346
subst 2345 122 0 1103 2347
mp 2338 2344 2348
intro 2349
mp 2316 2337 2350
= 1701 5
imp 2352 89
all 2353
imp 2354 89
* 122 51
= 1 2311
spec 53 122 1103
refl 2356
law 2359
subst 2357 2356 122 2358 2360
= 1844 433
imp 2362 89
all 2363
imp 2364 89
= 1844 725
imp 2366 89
all 2367
imp 2368 89
imp 729 507
imp 1004 2370
= 469 433
imp 2372 89
all 2373
imp 2374 89
all 2371
imp 2376 89
imp 2375 2377
= 469 725
imp 2379 89
all 2380
imp 2381 89
imp 2378 89
imp 2383 89
imp 2382 2384
mp 2383 1103 1103
intro 2386
intro 2387
mp 2385 1103 2388
intro 2389
dne 2390
mp 2376 1103 1103
intro 2392
intro 2393
mp 2378 2391 2394
intro 2395
dne 2396
spec 2371 316 2397
imp 429 2322
imp 429 2331
all 2400
spec 709 122 1103
spec 2401 1 2402
spec 2399 17 2403
mp 368 2404 1103
subst 2355 536 433 1103 2405
mp 2369 2398 2406
spec 2399 5 2403
mp 249 2408 1103
subst 2355 158 137 1103 2409
mp 2365 2407 2410
subst 2355 122 2356 2361 2411
mp 2315 2351 2412
mp 776 2310 2413
intro 2414
intro 2415
gen 2416
intro 2417
intro 2418
intro 2419
intro 2420
gen 2421
gen 2422
gen 2423
gen 2424
gen 2425
mp 948 2309 2426
intro 2427
imp 927 765
imp 803 2429
all 2430
imp 911 765
imp 249 2432
all 2433
imp 913 2434
spec 833 59 1103
spec 2435 536 2436
imp 249 2429
all 2438
imp 368 2429
all 2440
= 59 1039
imp 2442 89
all 2443
imp 2444 89
imp 2445 766
all 2446
imp 768 2447
imp 922 2448
all 2449
spec 917 5 1103
spec 2450 1 2451
spec 915 536 2452
imp 927 797
all 2454
imp 1113 765
imp 249 2456
all 2457
imp 2197 2458
spec 833 536 1103
spec 2459 5 2460
imp 922 2197
imp 1109 2462
* 996 122
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 766
all 2469
imp 768 2470
imp 1130 2471
all 2472
spec 917 122 1103
spec 2473 17 2474
spec 2463 5 2475
mp 859 2476 1103
mp 920 2477 1103
mp 2455 2461 2478
mp 2441 2453 2479
imp 927 766
all 2481
spec 2459 1 2460
spec 2463 1 2475
mp 922 2484 1103
mp 826 2485 1103
mp 2482 2483 2486
mp 2439 2480 2487
mp 2431 2437 2488
intro 2489
intro 2490
intro 2491
intro 2492
gen 2493
gen 2494
gen 2495
gen 2496
mp 938 2428 2497
intro 2498
spec 919 1 1103
imp 911 368
imp 368 911
imp 2502 89
imp 2501 2503
imp 507 765
imp 249 2505
all 2506
imp 729 765
imp 249 2508
all 2509
imp 927 372
imp 372 927
imp 2512 89
imp 2511 2513
imp 2514 89
imp 2510 2515
imp 1004 765
imp 249 2517
all 2518
= 59 1734
imp 2520 89
all 2521
imp 2522 89
imp 2523 249
imp 249 2523
imp 2525 89
imp 2524 2526
imp 2527 89
imp 2519 2528
all 2529
spec 823 122 1103
spec 2530 17 2531
spec 2516 1 2532
imp 368 2505
all 2534
imp 826 768
imp 874 2536
spec 830 1 1103
spec 829 5 2538
spec 2537 122 2539
mp 249 2540 1103
imp 1109 2510
spec 833 122 1103
spec 2542 5 2543
mp 859 2544 1103
mp 2535 2541 2545
mp 2507 2533 2546
mp 2501 1103 1103
intro 2548
intro 2549
mp 2504 2547 2550
intro 2551
dne 2552
mp 911 2553 1103
mp 368 2500 2554
mp 249 2555 1103
intro 2556
intro 2557
gen 2558
intro 2559
intro 2560
gen 2561
gen 2562
gen 2563
mp 918 2499 2564
intro 2565
* 749 1
= 2567 69
imp 2568 89
all 2569
imp 2570 89
imp 406 2571
spec 709 1 1103
spec 708 5 2573
spec 2572 122 2574
mp 870 1103 1103
intro 2576
intro 2577
mp 882 1103 2578
intro 2579
dne 2580
mp 870 2575 2581
mp 890 1103 2582
spec 2572 17 2574
mp 880 1103 1103
intro 2585
intro 2586
mp 882 1103 2587
intro 2588
dne 2589
mp 874 1103 1103
intro 2591
intro 2592
mp 879 2590 2593
intro 2594
dne 2595
mp 874 2584 2596
mp 895 1103 2597
imp 2385 89
= 59 1884
imp 2600 89
all 2601
imp 2602 89
= 59 1210
imp 2604 89
all 2605
imp 2606 89
= 59 1840
imp 2608 89
all 2609
imp 2610 89
imp 2607 2611
imp 2603 2612
imp 2599 2613
= 436 996
imp 2615 89
all 2616
imp 2617 89
imp 1043 89
all 2619
imp 2620 89
imp 1004 729
imp 987 2622
all 2623
imp 2624 89
imp 2621 2625
imp 2626 89
imp 2627 89
imp 2618 2628
imp 2629 89
* 17 996
= 59 2631
imp 2632 89
all 2633
imp 2634 89
= 59 1682
imp 2636 89
all 2637
imp 2638 89
imp 2639 743
imp 2635 2640
imp 2630 2641
all 2642
= 316 983
imp 2644 89
all 2645
imp 2646 89
= 316 996
imp 2648 89
all 2649
imp 2650 89
imp 987 372
imp 974 2652
all 2653
imp 2654 89
imp 2651 2655
imp 2656 89
imp 2657 89
imp 2647 2658
imp 2659 89
* 17 983
= 59 2661
imp 2662 89
all 2663
imp 2664 89
imp 2635 753
imp 2665 2666
imp 2660 2667
all 2668
all 2669
imp 982 730
all 2671
imp 2672 89
imp 724 2673
imp 2674 89
imp 2675 89
imp 1454 2676
imp 2677 89
* 17 970
= 59 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 754
imp 2678 2684
all 2685
all 2686
all 2687
spec 760 137 1103
spec 2688 122 2689
spec 2670 17 2690
spec 2643 5 2691
spec 2614 1 2692
mp 738 2693 1103
mp 743 2694 1103
mp 748 2695 1103
intro 2696
intro 2697
gen 2698
mp 896 2598 2699
intro 2700
mp 899 2583 2701
intro 2702
intro 2703
gen 2704
gen 2705
gen 2706
gen 2707
mp 907 2566 2708
intro 2709
spec 858 1 1103
= 436 137
imp 2712 89
all 2713
imp 2714 89
= 70 725
imp 2716 89
all 2717
imp 2718 89
= 991 5
imp 2720 89
all 2721
imp 2722 89
imp 2723 429
imp 2719 2724
spec 700 1 1103
spec 699 137 2726
spec 2725 122 2727
mp 507 2728 1103
mp 2715 2729 1103
mp 372 2711 2730
= 469 5
imp 2732 89
all 2733
imp 2734 89
imp 2735 429
imp 870 2736
spec 699 17 2726
spec 2737 5 2738
mp 368 2739 1103
mp 398 2740 1103
mp 249 2731 2741
intro 2742
intro 2743
gen 2744
intro 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
gen 2751
mp 866 2710 2752
intro 2753
spec 854 1 1103
spec 853 51 2755
mp 776 2756 1103
spec 97 1 1103
mp 97 2757 2758
intro 2759
gen 2760
mp 857 2754 2761
intro 2762
imp 334 89
= 8 122
imp 2765 89
all 2766
imp 2767 89
imp 2768 610
imp 131 2769
spec 224 5 1103
spec 2770 1 2771
imp 202 131
imp 406 2773
spec 844 5 1103
spec 2774 1 2775
mp 429 2776 1103
mp 202 2777 1103
mp 118 2772 2778
spec 844 1 1103
spec 843 5 2780
mp 249 2781 1103
mp 2764 2782 1103
mp 214 2779 2783
mp 114 1103 2784
intro 2785
= 1 5
refl 5
law 2788
subst 335 5 0 1103 2789
subst 114 0 5 2790 1103
intro 2791
= 48 17
imp 2793 89
all 2794
imp 2795 89
spec 850 5 1103
subst 368 1 0 1103 1103
mp 2796 2797 2798
mp 334 2792 2799
refl 1
law 2801
subst 2787 1 5 2800 2802
mp 114 1103 2803
intro 2804
mp 202 2786 2805
intro 2806
dne 2807
mp 114 1103 2808
intro 2809
subst 2787 1 0 1103 2802
subst 610 0 1 2811 1103
intro 2812
spec 850 1 1103
subst 249 5 0 1103 1103
mp 849 2814 2815
mp 201 2813 2816
mp 114 1103 2817
intro 2818
mp 2764 2810 2819
intro 2820
dne 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 855 2763 2826
intro 2827
spec 49 1 1103
* 0 5
= 1 2830
refl 48
law 2832
subst 2831 48 5 1103 2833
subst 610 48 0 2829 2834
mp 334 1103 2835
intro 2836
gen 2837
mp 848 1103 2838
intro 2839
dne 2840
intro 2841
gen 2842
mp 851 2828 2843
intro 2844
+ 158 1
= 2846 17
imp 2847 89
all 2848
imp 2849 89
= 123 158
imp 2851 89
all 2852
imp 2853 89
= 138 156
imp 2855 89
all 2856
imp 2857 89
= 157 5
imp 2859 89
all 2860
imp 2861 89
= 138 5
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
imp 2858 2867
+ 433 1
= 2869 17
imp 2870 89
all 2871
imp 2872 89
= 2869 5
imp 2874 89
all 2875
imp 2876 89
imp 118 2877
imp 2873 2878
all 2879
spec 135 17 1103
spec 2880 70 2881
spec 2868 5 2882
= 138 467
imp 2884 89
all 2885
imp 2886 89
imp 264 2887
spec 840 17 1103
spec 2888 1 2889
imp 2340 264
imp 112 2891
spec 220 0 1103
spec 2892 1 2893
spec 112 1 1103
mp 112 2894 2895
refl 0
law 2897
subst 201 0 1 1103 2898
mp 201 1103 2899
intro 2900
mp 2340 2896 2901
mp 264 2890 2902
mp 2854 2883 2903
= 158 1
imp 2905 2862
spec 120 70 1103
spec 2906 5 2907
mp 426 2908 1103
mp 2850 2904 2909
intro 2910
* 17 0
mul0 17
law 2913
= 158 316
refl 70
law 2916
subst 2915 1 0 1103 2917
subst 2905 2912 0 2914 2918
= 1 158
subst 2920 70 5 1103 2917
subst 610 70 0 2919 2921
mp 334 1103 2922
intro 2923
mp 202 2911 2924
mp 127 1103 2925
intro 2926
gen 2927
mp 428 1103 2928
intro 2929
dne 2930
intro 2931
intro 2932
gen 2933
gen 2934
mp 845 2845 2935
intro 2936
+ 2093 1
= 2938 69
imp 2939 89
all 2940
imp 2941 89
= 25 2093
imp 2943 89
all 2944
imp 2945 89
= 123 2356
imp 2947 89
all 2948
imp 2949 89
+ 2356 1
= 2951 5
imp 2952 89
all 2953
imp 2954 89
imp 2955 131
imp 2950 2956
= 138 17
imp 2958 89
all 2959
imp 2960 89
imp 118 2866
imp 2961 2962
all 2963
spec 135 5 1103
spec 2964 2071 2965
spec 2957 59 2966
= 5 2071
imp 610 131
spec 120 5 1103
spec 2969 2071 2970
= 1 2093
spec 53 5 1103
refl 2071
law 2974
subst 2972 2071 5 2973 2975
mp 2968 2971 2976
mp 2946 2967 2977
= 25 17
imp 2979 89
all 2980
imp 2981 89
= 123 122
imp 2983 89
all 2984
imp 2985 89
= 2951 158
imp 2987 89
all 2988
imp 2989 89
imp 264 2990
imp 2986 2991
= 138 137
imp 2993 89
all 2994
imp 2995 89
= 157 467
imp 2997 89
all 2998
imp 2999 89
imp 118 3000
imp 2996 3001
all 3002
= 2869 122
imp 3004 89
all 3005
imp 3006 89
+ 1231 1
= 3008 158
imp 3009 89
all 3010
imp 3011 89
imp 118 3012
imp 3007 3013
all 3014
all 3015
spec 167 5 1103
spec 3016 5 3017
spec 3003 51 3018
spec 2992 1 3019
spec 107 5 1103
mp 2982 3020 3021
mp 264 3022 1103
mp 2942 2978 3023
intro 3024
gen 3025
gen 3026
mp 841 2937 3027
intro 3028
mp 368 2500 1103
mp 249 3030 1103
intro 3031
intro 3032
gen 3033
intro 3034
gen 3035
gen 3036
mp 834 3029 3037
intro 3038
= 70 433
imp 3040 89
all 3041
imp 3042 89
= 436 5
imp 3044 89
all 3045
imp 3046 89
imp 3047 429
imp 3043 3048
spec 699 122 2726
spec 3049 17 3050
mp 372 3051 1103
mp 494 3052 1103
mp 368 2500 3053
mp 249 3054 1103
intro 3055
intro 3056
gen 3057
intro 3058
intro 3059
gen 3060
gen 3061
gen 3062
mp 831 3039 3063
intro 3064
imp 753 249
imp 249 753
imp 3067 89
imp 3066 3068
imp 2611 368
imp 368 2611
imp 3071 89
imp 3070 3072
imp 3073 89
imp 2507 3074
imp 1117 372
imp 372 1117
imp 3077 89
imp 3076 3078
imp 3079 89
imp 799 3080
all 3081
spec 811 5 1103
spec 3082 17 3083
spec 3075 1 3084
mp 815 3085 1103
mp 3066 1103 1103
intro 3087
intro 3088
mp 3069 3086 3089
intro 3090
dne 3091
* 1 122
= 316 3093
spec 66 17 1103
spec 3094 5 3095
subst 429 69 884 3096 1103
mp 753 3092 3097
intro 3098
mp 816 1103 3099
= 1 536
refl 69
law 3102
subst 3101 69 884 3096 3103
= 70 158
imp 3105 89
all 3106
imp 3107 89
imp 874 3108
spec 795 1 1103
spec 794 5 3110
spec 3109 17 3111
mp 249 3112 1103
subst 429 884 69 3104 3113
intro 3114
mp 817 3100 3115
intro 3116
intro 3117
gen 3118
gen 3119
gen 3120
mp 824 3065 3121
intro 3122
spec 53 17 1103
= 59 158
imp 3125 89
all 3126
imp 3127 89
imp 368 776
imp 249 3129
all 3130
imp 3131 89
imp 772 3132
imp 3133 89
imp 3134 89
imp 97 3135
imp 3136 89
= 55 122
imp 3138 89
all 3139
imp 3140 89
imp 372 776
imp 368 3142
all 3143
imp 3144 89
imp 3141 3145
imp 3146 89
imp 3147 89
imp 772 3148
imp 3149 89
= 59 2311
imp 3151 89
all 3152
imp 3153 89
imp 911 3154
imp 1117 3155
imp 3150 3156
= 55 137
imp 3158 89
all 3159
imp 3160 89
imp 507 776
imp 372 3162
all 3163
imp 3164 89
imp 3161 3165
imp 3166 89
imp 3167 89
imp 3141 3168
imp 3169 89
imp 748 2097
imp 753 3171
imp 3170 3172
all 3173
imp 729 372
imp 507 3175
all 3176
imp 3177 89
imp 720 3178
imp 3179 89
imp 3180 89
imp 724 3181
imp 3182 89
imp 743 753
imp 748 3184
imp 3183 3185
all 3186
all 3187
spec 760 1 1103
spec 759 5 3189
spec 3188 51 3190
spec 3174 17 3191
spec 3157 1 3192
spec 787 1 1103
spec 786 5 3194
mp 799 3195 1103
mp 3137 3193 3196
= 1604 70
spec 3126 17 1103
spec 3094 1 3095
subst 2920 70 1604 3200 2917
mp 3198 3199 3201
intro 3202
mp 3128 3197 3203
mp 803 3204 1103
subst 429 2093 17 3124 3205
intro 3206
mp 804 1103 3207
= 70 467
imp 3209 89
all 3210
imp 3211 89
imp 870 3212
spec 794 17 3110
spec 3213 5 3214
mp 368 3215 1103
intro 3216
mp 805 3208 3217
intro 3218
intro 3219
gen 3220
gen 3221
gen 3222
mp 812 3123 3223
intro 3224
= 469 536
imp 3226 89
all 3227
imp 3228 89
* 122 64
= 3230 69
spec 3227 64 1103
* 137 884
= 3233 1
* 316 5
* 467 17
= 3236 1604
refl 3235
law 3238
subst 3237 316 17 1103 3239
= 1 3236
spec 1864 1 1865
spec 1846 5 3242
subst 3241 3235 3230 3243 3239
subst 3234 3235 69 3240 3244
mp 3231 3232 3245
intro 3246
mp 3229 1103 3247
intro 3248
gen 3249
mp 397 1103 3250
intro 3251
dne 3252
intro 3253
gen 3254
gen 3255
gen 3256
mp 796 3225 3257
intro 3258
spec 97 5 1103
mp 772 1103 3260
mp 97 1103 2758
spec 763 1 1103
spec 762 51 3263
mp 765 3264 3031
intro 3265
intro 3266
gen 3267
mp 779 3262 3268
intro 3269
mp 782 3261 3270
intro 3271
intro 3272
gen 3273
gen 3274
mp 788 3259 3275
intro 3276
spec 92 5 1103
subst 406 5 1 1103 3278
intro 3279
gen 3280
gen 3281
mp 764 3277 3282
intro 3283
* 137 996
= 59 3285
imp 3286 89
all 3287
imp 3288 89
= 59 1213
imp 3290 89
all 3291
imp 3292 89
imp 3293 249
imp 3289 3294
all 3295
imp 3296 89
imp 2607 3297
imp 3298 89
imp 3299 89
imp 2603 3300
imp 3301 89
imp 3302 89
all 3303
* 433 983
= 59 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 373
all 3310
imp 3311 89
imp 249 3312
imp 3313 89
imp 3314 89
imp 3289 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
spec 695 886 1103
spec 3320 891 3321
= 70 1840
imp 3323 89
all 3324
imp 3325 89
= 316 1210
imp 3327 89
all 3328
imp 3329 89
= 316 1884
imp 3331 89
all 3332
imp 3333 89
mp 3299 1103 1103
intro 3335
intro 3336
mp 3301 1103 3337
intro 3338
dne 3339
mp 3296 1103 1103
intro 3341
intro 3342
mp 3298 3340 3343
intro 3344
dne 3345
spec 3295 17 3346
= 739 739
spec 3332 433 1103
refl 739
law 3350
mp 3348 3349 3351
intro 3352
mp 3334 3347 3353
= 744 744
spec 3328 137 1103
refl 744
law 3357
mp 3355 3356 3358
intro 3359
mp 3330 3354 3360
= 316 1526
imp 3362 89
all 3363
imp 3364 89
= 70 1526
imp 3366 89
all 3367
imp 3368 89
imp 406 2735
imp 494 3370
= 436 17
imp 3372 89
all 3373
imp 3374 89
imp 429 3047
imp 3375 3376
all 3377
spec 700 17 1103
spec 3378 5 3379
spec 3371 1840 3380
= 316 1213
imp 3382 89
all 3383
imp 3384 89
= 316 3285
imp 3386 89
all 3387
imp 3388 89
* 433 996
= 59 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 368
imp 3309 3395
= 70 1213
imp 3397 89
all 3398
imp 3399 89
all 3396
imp 3401 89
imp 3400 3402
= 70 3285
imp 3404 89
all 3405
imp 3406 89
imp 3403 89
imp 3408 89
imp 3407 3409
mp 3408 1103 1103
intro 3411
intro 3412
mp 3410 1103 3413
intro 3414
dne 3415
mp 3401 1103 1103
intro 3417
intro 3418
mp 3403 3416 3419
intro 3420
dne 3421
spec 3396 17 3422
mp 3389 3423 1103
mp 3385 3424 1103
mp 398 3381 3425
= 59 1590
imp 3427 89
all 3428
imp 3429 89
spec 2399 137 2403
mp 2627 1103 1103
intro 3432
intro 3433
mp 2629 1103 3434
intro 3435
dne 3436
mp 2624 1103 1103
intro 3438
intro 3439
mp 2626 3437 3440
intro 3441
dne 3442
spec 2623 1 3443
= 1844 3285
imp 3445 89
all 3446
imp 3447 89
spec 2324 725 2336
mp 2316 3449 1103
= 1 467
refl 316
law 3452
subst 3451 316 5 1103 3453
mp 3407 1103 1103
intro 3455
intro 3456
mp 3410 1103 3457
intro 3458
dne 3459
subst 3309 5 316 3454 3460
mp 3448 3450 3461
mp 1004 3444 3462
= 1844 1213
imp 3464 89
all 3465
imp 3466 89
spec 2324 433 2336
mp 2316 3468 1103
mp 3400 1103 1103
intro 3470
intro 3471
mp 3403 3416 3472
intro 3473
dne 3474
subst 3394 5 316 3454 3475
mp 3467 3469 3476
mp 729 3463 3477
mp 507 3431 3478
subst 3430 316 5 1103 3479
mp 3369 3426 3480
mp 3365 1103 3481
intro 3482
gen 3483
mp 405 3361 3484
intro 3485
dne 3486
mp 3326 1103 3487
intro 3488
gen 3489
mp 3304 3322 3490
intro 3491
dne 3492
mp 753 1103 3493
intro 3494
= 1 749
= 3093 0
spec 49 17 1103
subst 3497 0 5 2790 3498
refl 884
law 3500
subst 3496 884 0 3499 3501
spec 102 1 1103
subst 429 0 884 3502 3503
mp 753 1103 3504
intro 3505
mp 2764 3495 3506
intro 3507
dne 3508
intro 3509
intro 3510
intro 3511
gen 3512
gen 3513
gen 3514
gen 3515
gen 3516
mp 761 3284 3517
intro 3518
spec 396 1 1103
= 137 203
imp 3521 89
all 3522
spec 208 122 1103
mp 2316 3524 1103
= 158 17
* 158 203
= 3527 230
* 156 203
* 122 203
= 3529 3530
= 156 122
imp 3531 3532
* 1039 203
= 3534 231
= 1039 5
imp 3535 3536
all 3537
spec 239 158 1103
spec 3538 17 3539
spec 3533 1 3540
* 156 1
= 3542 316
* 156 433
= 3544 1
* 594 5
* 923 17
= 3547 1
subst 3548 156 744 1481 1103
* 5 1840
= 1 3547
* 1840 5
* 1526 17
= 3553 1
* 122 886
* 137 739
= 3556 1
* 891 137
* 744 1
* 17 469
= 3559 3560
spec 1615 122 1616
spec 3561 137 3562
* 158 137
= 3544 1233
spec 1854 5 1855
refl 3564
law 3567
subst 3565 158 891 3566 3568
= 1 3544
* 137 70
= 3542 3571
spec 1864 5 1865
spec 3572 137 3573
subst 3570 3564 3555 3574 3568
subst 3557 3564 3558 3569 3575
subst 3557 3558 3550 3563 3576
* 122 467
* 137 1231
= 3579 469
refl 3578
law 3581
subst 3580 467 886 1236 3582
spec 1945 5 1946
subst 3554 3578 3555 3583 3584
subst 3554 3555 3550 3577 3585
= 3547 1604
refl 3546
law 3588
subst 3587 594 1840 1951 3589
subst 3548 3552 3550 3586 3590
subst 3551 3546 3550 3591 3589
subst 3545 3558 3550 3563 3569
subst 3545 3550 3546 3592 3593
subst 3545 3546 744 3549 3594
subst 3543 137 203 1103 3595
mp 3528 3541 3596
mp 3526 1103 3597
intro 3598
gen 3599
mp 3523 3525 3600
intro 3601
dne 3602
mp 426 3520 3603
intro 3604
mp 398 1103 3605
intro 3606
gen 3607
mp 705 1103 3608
intro 3609
dne 3610
intro 3611
intro 3612
gen 3613
gen 3614
gen 3615
mp 716 3519 3616
intro 3617
= 1861 156
imp 3619 89
all 3620
imp 3621 89
spec 3620 1 1103
= 3546 1
* 122 70
* 137 158
= 3626 469
refl 3625
law 3628
subst 3627 70 5 1103 3629
* 1 749
= 1 3626
= 3626 1
* 122 1604
* 137 891
= 3635 1
* 1 536
= 2130 59
refl 3637
law 3639
subst 3638 536 749 1856 3640
* 3093 17
* 886 1
* 5 469
= 3643 3644
spec 85 122 1597
spec 3645 17 3646
* 316 17
* 467 122
= 3649 3093
spec 1854 1 1855
refl 3648
law 3652
subst 3650 316 3093 3651 3653
= 1 3649
spec 1846 17 3242
subst 3655 3648 3634 3656 3653
subst 3636 3648 3642 3654 3657
subst 3636 3642 3637 3647 3658
subst 3636 3637 3631 3641 3659
subst 3627 70 1604 3200 3629
subst 3633 3634 3631 3660 3661
subst 3632 3625 3631 3662 3629
= 3552 1
* 17 3093
= 3555 1
* 1604 122
* 891 1
* 5 316
= 3668 3669
spec 85 17 1597
spec 3670 122 3671
* 70 122
= 3564 1628
refl 3673
law 3675
subst 3674 70 1604 3200 3676
= 1 3564
spec 1847 1 1848
spec 1614 122 3679
subst 3678 3673 3665 3680 3676
subst 3666 3673 3667 3677 3681
subst 3666 3667 3631 3672 3682
* 17 316
= 3578 316
refl 3684
law 3686
subst 3685 316 3093 3651 3687
spec 1843 1 1849
subst 3664 3684 3665 3688 3689
subst 3664 3665 3631 3683 3690
= 3546 64
refl 702
law 3693
subst 3692 536 749 1856 3694
subst 3624 2567 3631 3691 3695
subst 3624 3631 3625 3663 3696
subst 3624 3625 158 3630 3697
mp 703 3623 3698
intro 3699
mp 3622 1103 3700
intro 3701
gen 3702
mp 428 1103 3703
intro 3704
dne 3705
intro 3706
gen 3707
gen 3708
gen 3709
mp 710 3618 3710
intro 3711
= 469 17
imp 3713 89
all 3714
imp 3715 89
= 1845 17
spec 2277 59 1103
* 433 69
= 3719 1
* 1231 5
= 3721 1
= 3721 64
refl 1844
law 3724
subst 3723 467 122 1103 3725
subst 3722 316 17 1103 3726
= 1 3721
spec 1703 1 1704
subst 3728 1844 1845 3729 3725
subst 3720 1844 17 3727 3730
mp 3717 3718 3731
intro 3732
mp 2279 1103 3733
intro 3734
gen 3735
mp 397 1103 3736
intro 3737
dne 3738
mp 3716 1103 3739
intro 3740
gen 3741
mp 397 1103 3742
intro 3743
dne 3744
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
mp 701 3712 3750
intro 3751
imp 507 373
all 3753
imp 3754 89
imp 249 3755
imp 3756 89
imp 3757 89
imp 372 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 2986 3763
= 25 137
imp 3765 89
all 3766
imp 3767 89
imp 3768 690
all 3769
spec 693 5 1103
spec 3770 5 3771
spec 3764 1 3772
mp 2982 3773 3021
gen 3774
gen 3775
mp 696 3752 3776
intro 3777
= 25 272
imp 3779 89
all 3780
imp 3781 89
imp 3782 690
all 3783
all 3784
imp 693 3785
all 3786
= 25 0
imp 3788 89
all 3789
imp 3790 89
imp 3791 690
all 3792
all 3793
ind 693
imp 368 250
all 3796
imp 3797 89
imp 92 3798
imp 3799 89
imp 3800 89
imp 249 3801
imp 3802 89
spec 688 1 1103
= 70 17
imp 3805 89
all 3806
imp 3807 89
imp 368 368
imp 249 3809
all 3810
imp 3811 89
imp 3808 3812
imp 3813 89
imp 3814 89
imp 429 3815
imp 3816 89
spec 244 5 1103
mp 3791 3818 1103
subst 335 5 0 3819 2789
spec 258 1 1103
subst 3817 0 5 3820 3821
mp 3803 3804 3822
intro 3823
intro 3824
gen 3825
gen 3826
mp 3794 3795 3827
imp 309 2787
= 317 17
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 294 3834
imp 3835 89
imp 315 3836
imp 3837 89
imp 3829 3838
imp 3839 89
imp 3840 89
all 3841
spec 360 1 1103
spec 359 5 3843
imp 677 89
all 3845
imp 3846 89
imp 524 89
all 3848
= 8 137
imp 3850 89
all 3851
imp 3852 89
= 25 433
imp 3854 89
all 3855
imp 3856 89
imp 3857 690
= 25 725
imp 3859 89
all 3860
imp 3861 89
imp 3862 690
all 3863
spec 3864 1 1103
spec 3858 17 3865
= 7 567
imp 3867 89
all 3868
imp 3869 89
spec 363 1 1103
spec 362 122 3871
= 123 567
imp 3873 89
all 3874
imp 3875 89
imp 2866 196
imp 657 3877
= 589 17
imp 3879 89
all 3880
imp 3881 89
= 589 5
imp 3883 89
all 3884
imp 3885 89
imp 118 3886
imp 3882 3887
all 3888
spec 135 203 1103
spec 3889 17 3890
spec 3878 272 3891
mp 3837 1103 1103
intro 3893
intro 3894
mp 3839 1103 3895
intro 3896
dne 3897
= 0 17
imp 3899 89
= 2 122
imp 3901 89
all 3902
imp 3903 89
spec 2892 17 2893
spec 112 17 1103
mp 3904 3905 3906
subst 201 0 17 1103 2898
mp 309 1103 3908
intro 3909
mp 3900 3907 3910
mp 315 3898 3911
mp 294 1103 1103
intro 3913
intro 3914
mp 3835 3912 3915
intro 3916
dne 3917
mp 294 3892 3918
mp 3876 3919 1103
mp 3870 3872 3920
mp 3853 3866 3921
imp 729 508
all 3923
imp 3924 89
imp 372 3925
imp 3926 89
imp 3927 89
imp 507 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
spec 3931 1 1103
= 17 122
imp 2317 3935
+ 436 122
= 3937 137
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 593 3942
imp 3943 89
imp 1038 3944
imp 3945 89
imp 3936 3946
imp 3947 89
imp 729 249
imp 372 3949
all 3950
imp 3951 89
imp 507 3952
imp 3953 89
imp 3954 89
imp 368 3955
imp 3956 89
imp 3957 3930
imp 3948 3958
= 5 137
imp 2325 3960
= 179 725
imp 3962 89
all 3963
imp 3964 89
+ 991 17
= 3966 433
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 1034 3973
imp 3974 89
imp 3961 3975
imp 3976 89
imp 1004 249
imp 368 3978
all 3979
imp 3980 89
imp 729 3981
imp 3982 89
imp 3983 89
imp 249 3984
imp 3985 89
imp 1004 3949
all 3987
imp 3988 89
imp 507 3989
imp 3990 89
imp 3991 89
imp 729 3992
imp 3993 89
imp 3986 3994
imp 3977 3995
all 3996
= 725 0
imp 3998 648
= 179 996
imp 4000 89
all 4001
imp 4002 89
+ 1196 17
= 4004 122
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 1283 4011
imp 4012 89
imp 3999 4013
imp 4014 89
imp 987 249
imp 368 4016
all 4017
imp 4018 89
imp 1004 4019
imp 4020 89
imp 4021 89
imp 249 4022
imp 4023 89
imp 987 382
all 4025
imp 4026 89
imp 368 4027
imp 4028 89
imp 4029 89
imp 1004 4030
imp 4031 89
imp 4024 4032
imp 4015 4033
all 4034
all 4035
spec 682 122 1103
spec 4036 17 4037
spec 3997 5 4038
spec 3959 1 4039
mp 669 4040 1103
mp 524 4041 1103
mp 677 3934 4042
intro 4043
mp 3933 1103 4044
intro 4045
gen 4046
mp 3849 3922 4047
intro 4048
dne 4049
mp 3847 1103 4050
intro 4051
gen 4052
mp 3842 3844 4053
intro 4054
dne 4055
mp 690 1103 4056
intro 4057
subst 3817 0 5 2790 3821
mp 3803 3804 4059
intro 4060
mp 690 1103 4061
intro 4062
mp 2764 4058 4063
intro 4064
dne 4065
intro 4066
gen 4067
gen 4068
intro 4069
gen 4070
mp 3787 3828 4071
mp 694 3778 4072
intro 4073
imp 507 3949
all 4075
imp 4076 89
imp 507 4077
imp 4078 89
imp 4079 89
imp 372 4080
imp 4081 89
imp 4082 3930
imp 729 373
all 4084
imp 4085 89
imp 249 4086
imp 4087 89
imp 4088 89
imp 507 4089
imp 4090 89
imp 368 3949
all 4092
imp 4093 89
imp 507 4094
imp 4095 89
imp 4096 89
imp 249 4097
imp 4098 89
imp 4091 4099
all 4100
spec 393 17 1103
spec 4101 122 4102
spec 4083 1 4103
+ 137 436
= 445 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
+ 137 1284
+ 433 991
= 4113 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 3957 4082
imp 4121 4122
+ 433 1390
+ 122 1196
= 4124 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 507 3978
all 4133
imp 4134 89
imp 729 4135
imp 4136 89
imp 4137 89
imp 372 4138
imp 4139 89
imp 4140 3986
imp 4132 4141
all 4142
* 983 5
+ 137 4144
+ 122 1368
= 4145 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 372 4016
all 4154
imp 4155 89
imp 1004 4156
imp 4157 89
imp 4158 89
imp 368 4159
imp 4160 89
imp 4161 4024
imp 4153 4162
all 4163
all 4164
spec 529 122 1103
spec 4165 5 4166
spec 4143 17 4167
spec 4123 1 4168
imp 2317 310
+ 436 5
= 4171 137
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 603 4176
imp 4177 89
imp 1038 4178
imp 4179 89
imp 4170 4180
imp 4181 89
+ 17 1284
= 4183 4114
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4182 4190
imp 334 2345
= 345 433
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 344 4197
imp 4198 89
imp 340 4199
imp 4200 89
imp 4192 4201
imp 4202 89
+ 725 316
= 417 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4203 4211
all 4212
spec 645 17 1103
spec 4213 122 4214
spec 4191 5 4215
mp 669 4216 1103
mp 4112 4169 4217
mp 524 4218 1103
mp 516 4104 4219
intro 4220
intro 4221
gen 4222
gen 4223
gen 4224
gen 4225
mp 683 4074 4226
intro 4227
imp 309 201
= 2846 137
imp 4230 89
imp 535 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 315 4236
imp 4237 89
imp 4229 4238
imp 4239 89
imp 4240 89
all 4241
= 295 433
imp 4243 89
imp 294 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 340 4249
imp 4250 89
imp 554 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
spec 562 17 1103
spec 4256 5 4257
+ 433 469
= 468 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
spec 4264 1 1103
+ 5 70
+ 122 2912
= 4268 4269
spec 637 0 1103
= 417 1
+ 158 17
= 4273 1
* 122 0
+ 137 4275
= 1 4276
= 4276 1
+ 122 0
add0 122
law 4280
= 4276 138
refl 4269
law 4283
subst 4282 2912 0 2914 4284
subst 4278 4279 122 4281 4285
subst 4277 4269 122 4286 4284
= 5 122
imp 309 4288
= 179 122
imp 4290 89
all 4291
imp 4292 89
+ 316 17
= 4294 137
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 315 4301
imp 4302 89
imp 4289 4303
imp 4304 89
imp 647 334
= 157 433
imp 4307 89
imp 603 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 653 4313
imp 4314 89
imp 4306 4315
imp 4316 89
imp 647 2345
+ 469 5
= 4319 433
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 535 4324
imp 4325 89
imp 653 4326
imp 4327 89
imp 4318 4328
imp 4329 89
imp 4330 4230
imp 4317 4331
imp 2317 334
= 7 725
imp 4334 89
all 4335
imp 4336 89
= 3008 725
imp 4338 89
imp 4337 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 1038 4344
imp 4345 89
imp 4333 4346
imp 4347 89
= 1 433
imp 2317 4349
= 4171 725
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 603 4355
imp 4356 89
imp 1038 4357
imp 4358 89
imp 4350 4359
imp 4360 89
imp 4361 605
imp 4348 4362
all 4363
= 537 996
imp 4365 89
imp 535 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 315 4371
imp 4372 89
imp 531 4373
imp 4374 89
= 1 725
imp 309 4376
= 317 996
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 294 4382
imp 4383 89
imp 315 4384
imp 4385 89
imp 4377 4386
imp 4387 89
= 295 725
imp 4388 4389
imp 4375 4390
all 4391
all 4392
spec 633 122 1103
spec 4393 17 4394
spec 4364 1 4395
spec 4332 5 4396
mp 4240 4397 1103
mp 4305 4398 1103
subst 4274 122 4269 4287 4399
+ 1604 5
= 1 4273
= 4273 42
refl 345
law 4404
subst 4403 70 1604 3200 4405
subst 4402 345 4401 4406 4405
+ 5 1604
= 25 42
spec 15 5 1103
spec 4409 1604 4410
= 417 25
refl 4268
law 4413
subst 4412 70 1604 3200 4414
subst 4272 4408 4401 4411 4415
subst 4272 4401 345 4407 4416
subst 4272 345 4269 4400 4417
mp 4270 4271 4418
intro 4419
mp 639 4267 4420
intro 4421
mp 4266 1103 4422
intro 4423
gen 4424
mp 4242 4258 4425
intro 4426
dne 4427
intro 4428
gen 4429
gen 4430
gen 4431
mp 646 4228 4432
intro 4433
imp 647 309
+ 594 1
= 4436 433
imp 4437 89
imp 603 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 653 4443
imp 4444 89
imp 4435 4445
imp 4446 89
imp 4330 541
imp 4447 4448
imp 653 4449
imp 4361 608
imp 4348 4451
imp 1038 4452
all 4453
imp 4389 89
imp 294 4455
imp 4456 89
imp 4388 4457
imp 4375 4458
imp 315 4459
all 4460
all 4461
spec 627 122 1103
spec 4462 17 4463
spec 4454 5 4464
spec 4450 1 4465
mp 315 4466 3911
mp 548 4467 1103
mp 328 4468 1103
mp 296 1103 1103
intro 4470
intro 4471
mp 298 4469 4472
intro 4473
dne 4474
mp 296 1103 4475
intro 4476
+ 536 5
= 4478 1
mp 311 1103 1103
intro 4480
intro 4481
mp 327 1103 4482
intro 4483
dne 4484
mp 309 4485 1103
spec 3 1 1103
= 4478 13
= 536 1
spec 49 5 1103
= 536 1604
subst 4491 17 0 1103 3103
subst 4489 2830 0 4490 4492
refl 295
law 4494
subst 4488 69 0 4493 4495
subst 4479 2 1 4487 4496
subst 4479 1 122 4486 4497
mp 296 1103 4498
intro 4499
mp 711 4477 4500
intro 4501
dne 4502
intro 4503
intro 4504
gen 4505
gen 4506
gen 4507
gen 4508
mp 634 4434 4509
intro 4510
mp 545 1103 1103
intro 4512
intro 4513
mp 547 1103 4514
intro 4515
dne 4516
mp 315 4517 1103
= 4478 137
imp 4519 89
imp 657 4520
imp 4521 89
= 658 433
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 657 4527
imp 4528 89
imp 593 4524
imp 4530 89
+ 923 1
= 4532 725
imp 4533 89
imp 4337 4534
imp 4535 89
= 122 1
imp 648 89
imp 4537 4538
= 179 433
imp 4540 89
all 4541
imp 4542 89
+ 594 5
= 4544 433
imp 4545 89
imp 4543 4546
imp 4547 89
= 589 725
imp 4549 89
all 4550
imp 4551 89
+ 923 17
= 4553 725
imp 4554 89
imp 4552 4555
imp 4556 89
+ 434 1
= 4558 725
imp 4559 89
imp 4337 4560
imp 4561 89
= 137 5
imp 4563 611
imp 4564 89
imp 4562 4565
imp 4557 4566
= 568 996
imp 4568 89
all 4569
imp 4570 89
+ 1044 122
= 4572 996
imp 4573 89
imp 4571 4574
imp 4575 89
= 7 996
imp 4577 89
all 4578
imp 4579 89
+ 1284 1
= 4581 996
imp 4582 89
imp 4580 4583
imp 4584 89
= 433 5
imp 4537 89
imp 4586 4587
imp 4588 89
imp 4585 4589
imp 4576 4590
all 4591
= 589 983
imp 4593 89
all 4594
imp 4595 89
+ 1066 17
= 4597 983
imp 4598 89
imp 4596 4599
imp 4600 89
= 7 983
imp 4602 89
all 4603
imp 4604 89
+ 1390 1
= 4606 983
imp 4607 89
imp 4605 4608
imp 4609 89
= 725 5
imp 4611 611
imp 4612 89
imp 4610 4613
imp 4601 4614
all 4615
all 4616
= 589 970
imp 4618 89
all 4619
imp 4620 89
* 983 122
+ 4622 17
= 4623 970
imp 4624 89
imp 4621 4625
imp 4626 89
= 7 970
imp 4628 89
all 4629
imp 4630 89
+ 4144 1
= 4632 970
imp 4633 89
imp 4631 4634
imp 4635 89
imp 4636 613
imp 4627 4637
all 4638
all 4639
all 4640
= 595 978
imp 4642 89
imp 593 4643
imp 4644 89
= 604 978
imp 4646 89
imp 603 4647
imp 4648 89
imp 4649 613
imp 4645 4650
all 4651
all 4652
all 4653
all 4654
spec 620 433 1103
spec 4655 137 4656
spec 4641 122 4657
spec 4617 5 4658
spec 4592 1 4659
spec 4567 17 4660
mp 4548 4661 1103
mp 4531 4662 1103
mp 648 1103 1103
intro 4664
intro 4665
mp 4539 4663 4666
intro 4667
dne 4668
subst 4536 5 17 4669 1103
intro 4670
mp 593 1103 1103
mp 4523 4672 1103
intro 4673
mp 4531 4671 4674
mp 599 1103 4675
intro 4676
gen 4677
mp 4525 1103 4678
intro 4679
dne 4680
intro 4681
mp 4526 1103 1103
intro 4683
intro 4684
mp 4528 1103 4685
intro 4686
dne 4687
mp 4526 4682 4688
intro 4689
mp 657 1103 1103
intro 4691
intro 4692
mp 4528 1103 4693
intro 4694
dne 4695
mp 657 4690 4696
intro 4697
imp 647 3960
imp 653 4529
imp 4700 89
imp 4699 4701
mp 4700 1103 1103
intro 4703
intro 4704
mp 4702 1103 4705
intro 4706
dne 4707
mp 653 4708 1103
mp 4529 4698 4709
intro 4710
mp 538 1103 1103
intro 4712
intro 4713
mp 540 1103 4714
intro 4715
dne 4716
mp 538 4711 4717
intro 4718
mp 535 1103 1103
intro 4720
intro 4721
mp 540 1103 4722
intro 4723
dne 4724
mp 535 4719 4725
intro 4726
mp 541 4727 1103
mp 4522 1103 4728
intro 4729
gen 4730
mp 543 4518 4731
intro 4732
dne 4733
intro 4734
intro 4735
intro 4736
gen 4737
gen 4738
gen 4739
gen 4740
mp 628 4511 4741
intro 4742
= 433 203
imp 4744 89
all 4745
spec 265 137 1103
= 260 272
imp 4748 89
all 4749
imp 4750 89
= 260 567
imp 4752 89
all 4753
imp 4754 89
= 568 5
imp 4756 89
all 4757
imp 4758 89
imp 4759 264
imp 4755 4760
imp 118 264
imp 340 4762
all 4763
spec 135 51 1103
spec 4764 178 4765
spec 4761 137 4766
imp 112 270
spec 185 0 1103
spec 4768 17 4769
mp 3904 4770 3906
mp 4751 4767 4771
intro 4672
intro 4773
mp 598 1103 4774
intro 4775
dne 4776
mp 593 4772 4777
mp 1038 4747 4778
= 137 17
imp 609 89
imp 4780 4781
imp 4782 89
= 568 6
imp 4784 89
all 4785
imp 4786 89
* 203 137
+ 4788 122
= 4789 725
imp 4790 89
imp 4787 4791
imp 4792 89
* 203 17
+ 4794 5
= 4795 725
imp 4796 89
imp 183 4797
imp 4798 89
= 123 433
imp 4800 89
all 4801
imp 4802 89
+ 725 1
= 4804 5
imp 4805 89
all 4806
imp 4807 89
= 8 725
imp 4809 89
all 4810
imp 4811 89
= 433 1
imp 4812 4813
imp 4808 4814
spec 224 137 1103
spec 4815 17 4816
= 589 178
imp 4818 89
all 4819
imp 4820 89
* 6 122
+ 4822 17
= 4823 996
+ 58 137
= 4825 996
imp 4826 3853
imp 4824 4827
imp 4821 4828
= 568 272
imp 4830 89
all 4831
imp 4832 89
* 178 5
+ 4834 122
= 4835 983
* 178 1
+ 4837 433
= 4838 983
imp 4839 214
imp 4836 4840
imp 4833 4841
all 4842
+ 569 1
= 4844 567
imp 4845 89
all 4846
imp 4847 89
* 272 5
+ 4849 137
= 4850 970
+ 277 17
= 4852 970
imp 4853 214
imp 4851 4854
imp 4848 4855
all 4856
all 4857
= 575 978
= 578 978
imp 4860 214
imp 4859 4861
imp 573 4862
all 4863
all 4864
all 4865
= 575 965
= 578 965
imp 4868 214
imp 4867 4869
imp 573 4870
all 4871
all 4872
all 4873
all 4874
spec 587 725 1103
spec 4875 1 4876
spec 4866 5 4877
spec 4858 122 4878
spec 4843 17 4879
spec 4829 137 4880
mp 183 4881 1103
mp 4796 4882 1103
mp 4790 4883 1103
mp 3007 4817 4884
= 4844 178
imp 4886 89
all 4887
imp 4888 89
* 6 433
+ 4890 137
= 4891 996
+ 58 17
= 4893 996
imp 4894 4812
imp 4892 4895
imp 4889 4896
s 725
+ 4898 1
= 4899 272
imp 4900 89
all 4901
imp 4902 89
+ 4834 433
= 4904 983
+ 4837 122
= 4906 983
imp 4907 214
imp 4905 4908
imp 4903 4909
all 4910
s 996
+ 4912 1
= 4913 567
imp 4914 89
all 4915
imp 4916 89
+ 4849 725
= 4918 970
imp 4919 4854
imp 4917 4920
all 4921
all 4922
spec 4866 122 4877
spec 4923 5 4924
spec 4911 137 4925
spec 4897 17 4926
mp 4787 4927 1103
mp 4790 4928 1103
mp 4796 4929 1103
mp 4803 4885 4930
mp 4780 1103 4931
+ 4788 5
= 4789 4933
+ 1 137
= 4935 42
imp 4936 4780
+ 1 433
= 4938 13
imp 4939 4586
all 4940
spec 46 122 1103
spec 4941 5 4942
spec 4937 4788 4943
= 4891 1
= 996 1
= 4823 4893
refl 137
law 4948
subst 4349 137 17 4931 4949
refl 4795
law 4951
subst 4947 17 137 4950 4952
= 1 4823
subst 4954 4795 725 1103 4952
subst 4946 4795 4933 4953 4955
subst 4945 725 4933 4956 1103
mp 4934 4944 4957
mp 609 4932 4958
intro 4959
intro 4960
mp 4796 1103 1103
intro 4962
intro 4963
mp 4798 1103 4964
intro 4965
dne 4966
mp 4796 4961 4967
intro 4968
mp 183 1103 1103
intro 4970
intro 4971
mp 4798 1103 4972
intro 4973
dne 4974
mp 183 4969 4975
intro 4976
+ 3093 17
= 4978 996
imp 4979 89
imp 3886 4980
imp 4981 89
subst 4982 433 203 1103 1103
mp 4799 4977 4983
intro 4984
mp 4790 1103 1103
intro 4986
intro 4987
mp 4792 1103 4988
intro 4989
dne 4990
mp 4790 4985 4991
intro 4992
mp 4787 1103 1103
intro 4994
intro 4995
mp 4792 1103 4996
intro 4997
dne 4998
mp 4787 4993 4999
intro 5000
= 4844 5
imp 5002 89
all 5003
imp 5004 89
+ 1233 137
= 5006 996
imp 5007 89
imp 5005 5008
imp 5009 89
subst 5010 433 203 1103 1103
mp 4793 5001 5011
mp 4783 1103 5012
intro 5013
gen 5014
mp 4746 4779 5015
intro 5016
dne 5017
intro 5018
intro 5019
gen 5020
gen 5021
gen 5022
gen 5023
gen 5024
gen 5025
mp 621 4743 5026
intro 5027
* 569 17
+ 5029 137
s 5030
+ 5031 1
= 5032 5030
imp 5033 89
all 5034
imp 5035 89
spec 191 575 1103
* 569 5
+ 5038 122
+ 5039 1
= 5040 5030
imp 5041 89
all 5042
imp 5043 89
= 5032 5039
imp 5045 89
all 5046
imp 5047 89
* 4898 122
+ 5049 433
s 5050
+ 5051 1
* 4898 17
+ 5053 137
= 5052 5054
imp 5055 89
all 5056
imp 5057 89
+ 5054 1
= 5059 5
imp 5060 89
all 5061
imp 5062 89
= 5052 5
imp 5064 89
all 5065
imp 5066 89
imp 5063 5067
imp 5058 5068
* 4912 137
+ 5070 725
s 5071
+ 5072 1
= 5073 17
imp 5074 89
all 5075
imp 5076 89
= 5073 5
imp 5078 89
all 5079
imp 5080 89
imp 118 5081
imp 5077 5082
all 5083
s 575
spec 135 5085 1103
spec 5084 578 5086
spec 5069 575 5087
+ 5029 569
+ 5089 1
= 5090 5039
imp 5091 89
all 5092
imp 5093 89
= 5032 5089
imp 5095 89
all 5096
imp 5097 89
+ 5049 4898
= 5052 5099
imp 5100 89
all 5101
imp 5102 89
+ 5099 1
= 5104 5
imp 5105 89
all 5106
imp 5107 89
imp 5108 5067
imp 5103 5109
+ 574 567
spec 5084 5111 5086
spec 5110 578 5112
+ 5029 567
+ 5114 1
= 5115 5089
imp 5116 89
all 5117
imp 5118 89
= 5032 5114
imp 5120 89
all 5121
imp 5122 89
+ 5049 569
= 5052 5124
imp 5125 89
all 5126
imp 5127 89
+ 5124 1
= 5129 5
imp 5130 89
all 5131
imp 5132 89
imp 5133 5067
imp 5128 5134
+ 574 272
spec 5084 5136 5086
spec 5135 5111 5137
= 5085 5136
= 5031 1
imp 5140 5067
spec 120 5085 1103
spec 5141 5136 5142
= 1 5114
addS 574 122
law 5145
refl 5136
law 5147
subst 5144 5136 5085 5146 5148
mp 5139 5143 5149
mp 5123 5138 5150
+ 5029 1
= 5152 5029
imp 5153 89
all 5154
imp 5155 89
+ 5049 1
= 5157 5049
imp 5158 89
all 5159
imp 5160 89
+ 5049 5
= 5129 5162
imp 5163 89
all 5164
imp 5165 89
imp 5005 5166
imp 5161 5167
+ 5070 1
= 5169 5070
imp 5170 89
all 5171
imp 5172 89
+ 5070 17
+ 5174 1
+ 5070 5
= 5175 5176
imp 5177 89
all 5178
imp 5179 89
imp 118 5180
imp 5173 5181
all 5182
s 983
* 5184 433
+ 5185 1
= 5186 122
imp 5187 89
all 5188
imp 5189 89
+ 5185 17
+ 5191 1
= 5192 145
imp 5193 89
all 5194
imp 5195 89
imp 118 5196
imp 5190 5197
all 5198
all 5199
spec 154 574 1103
spec 5200 574 5201
spec 5183 272 5202
spec 5168 567 5203
spec 107 574 1103
mp 5156 5204 5205
mp 573 5206 1103
mp 5119 5151 5207
mp 5098 5113 5208
+ 5038 1
= 5210 5039
imp 5211 89
all 5212
imp 5213 89
= 5090 5038
imp 5215 89
all 5216
imp 5217 89
= 5104 5053
imp 5219 89
all 5220
imp 5221 89
+ 5053 1
= 5223 5
imp 5224 89
all 5225
imp 5226 89
imp 5227 5108
imp 5222 5228
+ 5070 4912
+ 5230 1
= 5231 17
imp 5232 89
all 5233
imp 5234 89
= 5231 5
imp 5236 89
all 5237
imp 5238 89
imp 118 5239
imp 5235 5240
all 5241
spec 135 5111 1103
spec 5242 577 5243
spec 5229 578 5244
* 569 178
+ 5246 1
= 5247 5038
imp 5248 89
all 5249
imp 5250 89
= 5090 5246
imp 5252 89
all 5253
imp 5254 89
* 4898 272
= 5104 5256
imp 5257 89
all 5258
imp 5259 89
+ 5256 1
= 5261 5
imp 5262 89
all 5263
imp 5264 89
imp 5265 5108
imp 5260 5266
* 567 6
spec 5242 5268 5243
spec 5267 577 5269
= 5111 5268
= 5089 1
imp 5272 5108
spec 120 5111 1103
spec 5273 5268 5274
= 1 5246
mulS 567 5
law 5277
refl 5268
law 5279
subst 5276 5268 5111 5278 5280
mp 5271 5275 5281
mp 5255 5270 5282
= 4844 569
imp 5284 89
all 5285
imp 5286 89
= 4899 4898
imp 5288 89
all 5289
imp 5290 89
* 4898 5
= 5261 5292
imp 5293 89
all 5294
imp 5295 89
imp 3886 5296
imp 5291 5297
= 4913 4912
imp 5299 89
all 5300
imp 5301 89
* 4912 17
+ 5303 1
* 4912 5
= 5304 5305
imp 5306 89
all 5307
imp 5308 89
imp 118 5309
imp 5302 5310
all 5311
+ 5184 1
= 5313 122
imp 5314 89
all 5315
imp 5316 89
* 5184 17
+ 5318 1
= 5319 158
imp 5320 89
all 5321
imp 5322 89
imp 118 5323
imp 5317 5324
all 5325
all 5326
spec 167 567 1103
spec 5327 567 5328
spec 5312 6 5329
spec 5298 1 5330
spec 107 567 1103
mp 5287 5331 5332
mp 196 5333 1103
mp 5251 5283 5334
mp 5218 5245 5335
= 578 578
spec 5212 17 1103
refl 578
law 5339
mp 5337 5338 5340
intro 5341
mp 5214 5336 5342
mp 5094 5209 5343
mp 5048 5088 5344
= 578 575
= 5039 1
imp 5347 5063
spec 120 578 1103
spec 5348 575 5349
= 1 5030
refl 575
law 5352
subst 5351 575 433 1103 5353
subst 5347 433 575 5354 1103
mp 5346 5350 5355
mp 5044 5345 5356
mp 5036 5037 5357
intro 5358
imp 214 89
spec 565 1 1103
spec 564 5 5361
mp 5360 5362 1103
mp 196 5359 5363
intro 5364
dne 5365
intro 5366
intro 5367
intro 5368
gen 5369
gen 5370
gen 5371
gen 5372
gen 5373
gen 5374
mp 588 5028 5375
intro 5376
imp 2787 89
spec 220 1 1103
spec 219 5 5379
imp 131 89
imp 5381 2768
spec 216 5 1103
spec 5382 1 5383
mp 210 5384 1103
mp 214 5380 5385
spec 2969 1 2970
subst 2787 1 5 1103 2802
mp 114 5387 5388
mp 118 1103 5389
intro 5390
mp 5378 5386 5391
intro 5392
gen 5393
gen 5394
mp 566 5377 5395
intro 5396
= 295 137
imp 5398 89
imp 294 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 264 5407
spec 307 5 1103
spec 5408 1 5409
mp 264 5410 2902
imp 4242 89
imp 647 201
imp 608 89
all 5414
imp 5415 89
imp 653 5416
imp 5417 89
imp 5413 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
spec 5421 5 1103
imp 541 4447
imp 608 4348
all 5426
imp 4457 4375
all 5428
all 5429
spec 552 122 1103
spec 5430 17 5431
spec 5427 5 5432
spec 5425 1 5433
mp 299 5434 1103
mp 548 5424 5435
intro 5436
mp 5423 1103 5437
intro 5438
gen 5439
mp 301 1103 5440
intro 5441
dne 5442
mp 5412 1103 5443
intro 5444
gen 5445
mp 304 5411 5446
intro 5447
dne 5448
mp 561 1103 5449
intro 5450
= 0 0
imp 201 5452
* 5 0
+ 5454 1
= 5455 17
imp 5456 89
imp 344 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 264 5462
imp 5463 89
imp 5453 5464
imp 5465 89
spec 559 0 1103
intro 2898
mp 5453 1103 5468
spec 2341 1 2342
mp 264 5470 1103
mp 2339 5471 2811
intro 5472
dne 5473
intro 5474
mp 5463 5469 5475
intro 5476
mp 5466 5467 5477
intro 5478
mp 561 1103 5479
intro 5480
mp 202 5451 5481
intro 5482
dne 5483
gen 5484
gen 5485
mp 563 5397 5486
intro 5487
spec 2341 17 2342
= 260 178
imp 5490 89
all 5491
imp 5492 89
imp 196 264
imp 5493 5494
spec 4764 203 4765
spec 5495 17 5496
spec 4768 1 4769
mp 112 5498 2895
mp 270 5497 5499
mp 298 1103 3915
intro 5501
dne 5502
mp 294 5500 5503
mp 315 5489 5504
refl 17
law 5506
subst 310 17 0 1103 5507
mp 3899 5505 5508
intro 5509
dne 5510
intro 5511
mp 531 1103 5512
spec 542 1 1103
mp 299 5514 1103
intro 5515
intro 5516
mp 545 5513 5517
intro 5518
intro 5519
gen 5520
gen 5521
gen 5522
gen 5523
mp 553 5488 5524
intro 5525
+ 122 69
+ 0 70
= 5527 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
spec 431 1 1103
spec 430 5 5536
+ 137 69
= 5538 5528
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
+ 137 70
= 5527 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
+ 137 158
+ 433 316
= 5554 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
+ 433 158
+ 17 316
= 5563 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 5554 5564
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5571 5578
imp 5562 5579
+ 433 467
= 5581 479
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
= 5581 470
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 477 5595
imp 5588 5596
all 5597
spec 465 1 1103
spec 464 5 5599
spec 5598 17 5600
spec 5580 0 5601
+ 122 70
= 5538 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 417 5555
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5571 5617
spec 489 1 1103
spec 488 17 5619
spec 5618 5 5620
+ 433 1284
+ 17 991
= 5622 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 5571
imp 3043 5631
= 316 725
imp 5633 89
all 5634
imp 5635 89
+ 122 1390
+ 17 1196
= 5637 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 477
imp 5636 5646
all 5647
spec 499 1 1103
spec 498 122 5649
spec 5648 17 5650
spec 5632 5 5651
mp 513 1103 1103
intro 5653
intro 5654
mp 515 1103 5655
intro 5656
dne 5657
mp 372 1103 1103
intro 5659
intro 5660
mp 512 5658 5661
intro 5662
dne 5663
mp 372 5652 5664
mp 444 5665 1103
mp 5610 5621 5666
mp 5553 5602 5667
spec 502 1 1103
spec 501 17 5669
mp 368 1103 1103
intro 5671
intro 5672
mp 515 1103 5673
intro 5674
dne 5675
mp 368 5670 5676
mp 5545 5668 5677
mp 5535 5537 5678
mp 249 1103 5679
mp 372 1103 5664
imp 729 368
imp 507 5682
all 5683
imp 5684 89
imp 3043 5685
imp 5686 89
imp 5687 89
imp 870 5688
mp 5687 1103 1103
intro 5690
intro 5691
mp 5689 1103 5692
intro 5693
dne 5694
mp 5684 1103 1103
intro 5696
intro 5697
mp 5686 5695 5698
intro 5699
dne 5700
spec 5683 1 5701
+ 433 69
= 5703 5528
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
spec 430 122 5536
= 5703 5546
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
+ 725 158
= 5719 5555
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
= 5719 5564
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5571 5733
imp 5726 5734
+ 996 467
= 5736 479
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
= 5736 470
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 477 5750
imp 5743 5751
all 5752
spec 464 122 5599
spec 5753 17 5754
spec 5735 0 5755
+ 433 70
= 5538 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
spec 5618 122 5620
= 4124 5638
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 5571
imp 2719 5773
+ 122 4144
+ 17 1368
= 5775 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 477
imp 2651 5784
all 5785
spec 498 137 5649
spec 5786 17 5787
spec 5774 122 5788
mp 507 5789 1103
+ 137 991
= 5622 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
+ 725 1390
= 5799 5638
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
+ 17 1390
+ 725 1196
= 5807 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5806 5815
+ 17 4144
= 5817 4146
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5783 5824
all 5825
spec 489 137 1103
spec 5826 122 5827
spec 5816 17 5828
mp 5798 5829 1103
mp 4121 5790 5830
mp 5764 5765 5831
mp 5718 5756 5832
mp 368 5670 1103
mp 5545 5833 5834
mp 5710 5711 5835
mp 372 5702 5836
mp 507 5837 1103
intro 5838
intro 5839
gen 5840
mp 518 5681 5841
intro 5842
mp 521 5680 5843
intro 5844
intro 5845
intro 5846
gen 5847
gen 5848
gen 5849
gen 5850
mp 530 5526 5851
intro 5852
+ 0 469
= 468 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
+ 17 4275
= 5862 418
imp 5863 89
all 5864
imp 5865 89
spec 5859 0 1103
+ 5 2912
= 5868 5528
spec 5864 1 1103
= 5862 1
+ 0 158
= 1 5872
= 5872 1
+ 0 1604
spec 3 1604 1103
= 5872 2
refl 5528
law 5878
subst 5877 70 1604 3200 5879
subst 5874 5875 1604 5876 5880
subst 5873 5528 1604 5881 5879
subst 2905 1604 5528 5882 3200
subst 610 70 5528 5883 2921
+ 5 0
add0 5
law 5886
= 5862 25
refl 5868
law 5889
subst 5888 2912 0 2914 5890
subst 5871 5885 5 5887 5891
subst 5871 5 5528 5884 5892
mp 5869 5870 5893
intro 5894
mp 5866 5867 5895
intro 5896
mp 5861 1103 5897
intro 5898
gen 5899
mp 428 1103 5900
intro 5901
dne 5902
intro 5903
gen 5904
gen 5905
mp 503 5853 5906
intro 5907
+ 122 991
= 4113 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
+ 137 1196
= 4124 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
+ 725 4144
+ 433 1368
= 5925 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
* 996 536
+ 433 5934
= 5935 5917
imp 5936 89
all 5937
imp 5938 89
spec 5931 69 1103
* 725 69
+ 137 5941
* 725 70
+ 122 5943
= 5942 5944
spec 5937 70 1103
= 5935 1
* 1734 5
+ 137 5948
* 2464 17
+ 433 5950
= 5951 1
+ 433 1734
= 5953 1
= 4113 1
+ 122 2327
* 2464 5
+ 137 5957
= 5958 1
+ 1716 122
* 996 158
+ 137 5961
= 1 5962
= 5962 1
+ 122 1716
= 138 4935
spec 15 122 1103
spec 5966 1716 5967
= 5962 138
= 5961 1
* 725 1604
* 996 891
= 5972 1
* 1 1734
* 5 2464
= 5975 59
* 1 996
= 1196 5977
spec 66 725 1103
spec 5978 17 5979
refl 5974
law 5981
subst 5976 1734 1682 5980 5982
* 1217 17
* 5 996
* 5985 1
* 5 1196
= 5986 5987
spec 85 725 1597
spec 5988 17 5989
* 991 17
* 1390 122
= 5992 3093
spec 5978 1 5979
refl 5991
law 5995
subst 5993 991 1217 5994 5996
= 1 5992
* 4144 1
* 983 59
= 5999 6000
all 6001
spec 86 725 1103
spec 6002 1 6003
spec 1756 17 6004
subst 5998 5991 5971 6005 5996
subst 5973 5991 5984 5997 6006
subst 5973 5984 5974 5990 6007
subst 5973 5974 1716 5983 6008
= 5961 1196
refl 5943
law 6011
subst 6010 70 1604 3200 6012
subst 5970 5971 1716 6009 6013
refl 5944
law 6015
subst 5969 5943 1716 6014 6016
subst 5964 5965 5960 5968 6017
subst 5963 5944 5960 6018 6016
= 5958 138
= 5957 1
* 1682 1
* 122 996
* 6023 5
= 6024 1
* 17 1217
* 122 5985
= 6027 1
* 1604 725
spec 3670 725 3671
* 70 725
* 158 996
= 6032 5977
refl 6031
law 6034
subst 6033 70 1604 3200 6035
= 1 6032
spec 1614 725 3679
subst 6037 6031 6026 6038 6035
subst 6028 6031 6029 6036 6039
subst 6028 6029 1716 6030 6040
* 17 991
* 122 1390
= 6043 316
refl 6042
law 6045
subst 6044 991 1217 5994 6046
* 6023 1
* 122 1196
= 6048 6049
spec 1847 725 1848
spec 6050 1 6051
subst 6025 6042 6026 6047 6052
subst 6025 6026 1716 6041 6053
= 5957 64
refl 2327
law 6056
subst 6055 1734 1682 5980 6057
subst 6021 6022 1716 6054 6058
refl 5956
law 6060
subst 6020 2327 1716 6059 6061
subst 5959 5965 5960 5968 6062
subst 5959 5960 5944 6019 6063
+ 137 64
= 4113 6065
= 1 2464
refl 1734
law 6068
subst 6067 1734 433 1103 6069
refl 437
law 6071
subst 6066 433 1734 6070 6072
subst 5955 5956 5944 6064 6073
subst 5954 437 5944 6074 1103
+ 433 1604
= 5951 6076
refl 5949
law 6078
subst 6077 1734 433 1103 6079
subst 5952 435 5944 6075 6080
+ 1683 137
= 1 5951
+ 137 1683
= 2869 4938
spec 15 137 1103
spec 6085 1683 6086
= 5951 2869
= 5950 1
* 1682 5
* 6023 17
= 6091 1
* 17 1491
* 122 2631
= 6094 1
* 884 725
= 2567 3684
spec 1615 17 1616
spec 6097 725 6098
* 69 725
* 536 996
= 6101 5977
refl 6100
law 6103
subst 6102 69 884 3096 6104
= 1 6101
= 702 3625
spec 1847 5 1848
spec 6107 725 6108
subst 6106 6100 6093 6109 6104
subst 6095 6100 6096 6105 6110
subst 6095 6096 1683 6099 6111
* 17 1284
* 996 17
* 122 6114
= 6115 316
spec 5978 5 5979
refl 6113
law 6118
subst 6116 1284 1491 6117 6119
spec 6050 5 6051
subst 6092 6113 6093 6120 6121
subst 6092 6093 1683 6112 6122
= 5950 1604
refl 5948
law 6125
subst 6124 1734 1682 5980 6126
subst 6089 6090 1683 6123 6127
subst 6088 5948 1683 6128 6079
subst 5952 6084 6082 6087 6129
subst 6083 5949 6082 6130 6079
= 5935 2869
= 5934 1
* 996 749
= 6134 1
* 17 2464
= 6136 70
refl 1735
law 6138
subst 6137 1734 1682 5980 6139
* 1491 17
* 2631 1
* 17 1196
= 6142 6143
spec 1615 725 1616
spec 6144 17 6145
* 6114 122
= 6147 3093
refl 1748
law 6149
subst 6148 1284 1491 6117 6150
= 1 6147
* 6114 1
* 996 70
= 6153 6154
spec 6002 5 6003
spec 6155 17 6156
subst 6152 1748 1729 6157 6150
subst 6135 1748 6141 6151 6158
subst 6135 6141 1735 6146 6159
subst 6135 1735 1683 6140 6160
= 5934 1196
refl 5941
law 6163
subst 6162 69 884 3096 6164
subst 6133 1729 1683 6161 6165
refl 5942
law 6167
subst 6132 5941 1683 6166 6168
subst 5947 6084 6082 6087 6169
subst 5947 6082 5949 6131 6170
subst 5947 5949 5944 6081 6171
mp 5945 5946 6172
intro 6173
mp 5939 5940 6174
intro 6175
mp 5933 1103 6176
intro 6177
gen 6178
mp 440 1103 6179
intro 6180
dne 6181
mp 5924 1103 6182
intro 6183
gen 6184
mp 443 1103 6185
intro 6186
dne 6187
mp 5916 1103 6188
intro 6189
gen 6190
mp 493 1103 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
gen 6198
gen 6199
mp 500 5908 6200
intro 6201
spec 4119 1 1103
= 470 468
spec 4107 5 1103
+ 137 1231
= 1 6206
refl 468
law 6208
subst 6207 468 470 1103 6209
mp 6204 6205 6210
intro 6211
mp 4109 6203 6212
intro 6213
mp 4121 1103 6214
intro 6215
gen 6216
mp 473 1103 6217
intro 6218
dne 6219
mp 4112 1103 6220
intro 6221
gen 6222
mp 476 1103 6223
intro 6224
dne 6225
intro 6226
gen 6227
gen 6228
gen 6229
mp 490 6202 6230
intro 6231
= 5622 5909
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 5799 5917
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
+ 996 4144
= 6247 5926
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
* 970 5
+ 983 6255
* 970 1
+ 725 6257
= 6256 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
* 983 143
+ 996 6266
= 6267 5926
imp 6268 89
all 6269
imp 6270 89
spec 6263 145 1103
* 996 145
+ 725 6273
* 996 25
+ 137 6275
= 6274 6276
spec 6269 25 1103
= 6267 1
+ 725 2464
+ 6280 1390
+ 996 1142
* 983 17
+ 6282 6283
= 6284 1
+ 433 6114
+ 6286 1390
+ 725 4622
+ 6288 6283
= 6289 1
+ 4124 6114
+ 725 6283
+ 6292 4622
= 6293 1
+ 5917 6114
+ 433 4144
+ 6296 4622
= 6297 1
+ 2631 137
+ 5977 6299
* 983 145
+ 433 6301
= 1 6302
= 6302 1
+ 5977 2631
+ 137 6305
* 5 983
* 122 983
+ 6307 6308
+ 433 6309
= 6310 1
+ 137 2631
+ 5977 6312
+ 433 6308
+ 6307 6314
+ 6307 1
= 6315 6316
spec 6085 2631 6086
refl 6313
law 6319
subst 6317 6312 6299 6318 6320
+ 433 6316
+ 6307 2869
= 6322 6323
+ 725 8
+ 5 4804
= 6325 6326
all 6327
spec 34 137 1103
spec 6328 5977 6329
spec 6324 2631 6330
subst 6311 6313 6300 6321 6331
= 6302 2869
= 6301 1
* 996 42
+ 5 122
* 983 6336
= 6337 1
+ 1196 6114
+ 4144 4622
= 6340 1
+ 5977 6114
+ 6307 4622
= 6343 6316
* 1 983
= 1368 6345
spec 66 996 1103
spec 6346 17 6347
refl 6342
law 6349
subst 6344 6114 2631 6348 6350
+ 1 4622
= 6340 6352
spec 6346 1 6347
refl 6339
law 6355
subst 6353 1196 5977 6354 6356
subst 6341 6342 6305 6351 6357
* 983 8
+ 4144 1368
= 6359 6360
* 970 8
+ 6255 6257
= 6362 6363
all 6364
spec 74 996 1103
spec 6365 1 6366
spec 6361 17 6367
subst 6338 6339 6305 6358 6368
= 6301 1368
+ 1 122
= 123 6371
spec 15 17 1103
spec 6372 1 6373
refl 6275
law 6375
subst 6370 25 42 6374 6376
subst 6334 6335 6305 6369 6377
refl 6276
law 6379
subst 6333 6275 6305 6378 6380
subst 6304 6306 6300 6332 6381
subst 6303 6276 6300 6382 6380
+ 5977 137
+ 6384 2631
+ 6307 433
+ 6386 6308
= 6387 1
+ 6386 1
= 6389 6323
+ 2679 5
+ 6391 1
+ 2679 8
= 6392 6393
all 6394
spec 23 5977 1103
spec 6395 137 6396
spec 6390 2631 6397
subst 6388 6313 6300 6321 6398
+ 6384 6114
+ 6386 4622
= 6401 6389
refl 6400
law 6403
subst 6402 6114 2631 6348 6404
= 6297 6352
= 6296 1
+ 137 5977
spec 6085 5977 6086
= 6296 2869
refl 5917
law 6411
subst 6410 1196 5977 6354 6412
subst 6407 6408 6384 6409 6413
refl 6295
law 6415
subst 6406 5917 6384 6414 6416
subst 6298 6400 6385 6405 6417
subst 6298 6385 6300 6399 6418
subst 6298 6300 6276 6383 6419
= 6293 6352
refl 6291
law 6422
subst 6421 4124 5917 1103 6423
subst 6294 6295 6276 6420 6424
+ 2631 433
+ 5985 6426
= 1 6293
+ 5985 433
+ 6429 2631
+ 2661 725
+ 6431 6308
= 6432 1
+ 433 2631
+ 5985 6434
+ 725 6308
+ 2661 6436
+ 2661 1
= 6437 6438
+ 1 725
= 4804 6440
spec 15 433 1103
spec 6441 2631 6442
refl 6435
law 6444
subst 6439 6434 6426 6443 6445
+ 6431 1
+ 2661 4804
= 6447 6448
* 122 970
+ 6450 5
+ 6451 1
+ 6450 8
= 6452 6453
all 6454
spec 23 5985 1103
spec 6455 433 6456
spec 6449 2631 6457
subst 6433 6435 6427 6446 6458
+ 6429 6114
+ 6431 4622
= 6461 6447
refl 6460
law 6463
subst 6462 6114 2631 6348 6464
= 6292 1
+ 433 5985
spec 6441 5985 6442
= 6292 4804
spec 6346 5 6347
refl 4124
law 6471
subst 6469 1390 5985 6470 6472
subst 6466 6467 6429 6468 6473
subst 6421 4124 6429 6474 6423
subst 6294 6460 6430 6465 6475
subst 6294 6430 6427 6459 6476
subst 6428 6291 6427 6477 6423
+ 6426 5985
+ 6308 725
+ 6480 2661
= 6481 1
+ 2631 6429
+ 6308 6438
+ 6308 1
+ 2661 6485
= 6484 6486
* 137 970
+ 6488 8
+ 6488 1
+ 5 6490
= 6489 6491
all 6492
spec 34 2631 1103
spec 6493 5985 6494
spec 6487 433 6495
+ 2631 6467
+ 725 2661
+ 6308 6498
= 6499 6485
refl 6497
law 6501
subst 6500 6467 6429 6468 6502
+ 6480 1
+ 6308 4804
= 6504 6505
+ 6488 5
+ 6507 1
= 6508 6489
all 6509
spec 23 2631 1103
spec 6510 433 6511
spec 6506 5985 6512
subst 6482 6497 6483 6503 6513
subst 6482 6483 6427 6496 6514
+ 6426 1390
+ 6480 6283
= 6517 6504
refl 6516
law 6519
subst 6518 1390 5985 6470 6520
+ 1 6283
= 6289 6522
= 6288 1
= 6288 4804
refl 6286
law 6526
subst 6525 6114 2631 6348 6527
subst 6524 6434 6426 6443 6528
refl 6287
law 6530
subst 6523 6286 6426 6529 6531
subst 6290 6516 6479 6521 6532
subst 6290 6479 6427 6515 6533
subst 6290 6427 6291 6478 6534
subst 6290 6291 6276 6425 6535
= 6284 6522
refl 6281
law 6538
subst 6537 6280 6286 1103 6539
subst 6285 6287 6276 6536 6540
+ 6023 725
+ 5985 6542
= 1 6284
+ 6542 5985
* 137 983
+ 6546 996
+ 6547 2661
= 6548 1
+ 5985 725
+ 6023 6550
+ 6546 6438
+ 6546 1
+ 2661 6553
= 6552 6554
* 433 970
+ 6556 8
+ 6556 1
+ 5 6558
= 6557 6559
all 6560
spec 34 6023 1103
spec 6561 5985 6562
spec 6555 725 6563
+ 725 5985
+ 6023 6565
+ 996 2661
+ 6546 6567
= 6568 6553
+ 996 1
+ 1 996
= 6570 6571
spec 15 725 1103
spec 6572 5985 6573
refl 6566
law 6575
subst 6569 6565 6550 6574 6576
+ 6547 1
+ 6546 6570
= 6578 6579
+ 6556 5
+ 6581 1
= 6582 6557
all 6583
spec 23 6023 1103
spec 6584 725 6585
spec 6580 5985 6586
subst 6549 6566 6551 6577 6587
subst 6549 6551 6543 6564 6588
+ 6542 1390
+ 6547 6283
= 6591 6578
refl 6590
law 6593
subst 6592 1390 5985 6470 6594
= 6282 1
+ 725 6023
spec 6572 6023 6573
= 6282 6570
spec 6346 122 6347
refl 6280
law 6601
subst 6599 2464 6023 6600 6602
subst 6596 6597 6542 6598 6603
subst 6537 6280 6542 6604 6539
subst 6285 6590 6545 6595 6605
subst 6285 6545 6543 6589 6606
subst 6544 6281 6543 6607 6539
+ 5985 6023
+ 725 6609
+ 2661 6546
+ 996 6611
= 6612 1
+ 5985 6597
+ 996 6546
+ 2661 6615
= 6616 6438
refl 6614
law 6618
subst 6617 6597 6542 6598 6619
+ 996 6438
+ 2661 6570
= 6621 6622
+ 983 8
+ 983 1
+ 5 6625
= 6624 6626
all 6627
spec 34 725 1103
spec 6628 5985 6629
spec 6623 6023 6630
subst 6613 6614 6543 6620 6631
= 6267 6570
= 6266 1
* 996 6336
+ 17 137
* 983 6636
= 6637 1
+ 1390 2464
+ 6283 1142
= 6640 1
+ 5985 2464
+ 2661 1142
= 6643 6438
refl 6642
law 6645
subst 6644 2464 6023 6600 6646
+ 1 1142
= 6640 6648
refl 6639
law 6650
subst 6649 1390 5985 6470 6651
subst 6641 6642 6609 6647 6652
* 983 25
+ 6283 1368
= 6654 6655
spec 6365 5 6366
spec 6656 122 6657
subst 6638 6639 6609 6653 6658
= 6266 1368
spec 5966 5 5967
refl 6273
law 6662
subst 6660 145 6336 6661 6663
subst 6634 6635 6609 6659 6664
refl 6274
law 6666
subst 6633 6273 6609 6665 6667
subst 6279 6610 6543 6632 6668
subst 6279 6543 6281 6608 6669
subst 6279 6281 6276 6541 6670
mp 6277 6278 6671
intro 6672
mp 6271 6272 6673
intro 6674
mp 6265 1103 6675
intro 6676
gen 6677
mp 5920 1103 6678
intro 6679
dne 6680
mp 6254 1103 6681
intro 6682
gen 6683
mp 5923 1103 6684
intro 6685
dne 6686
mp 6246 1103 6687
intro 6688
gen 6689
mp 440 1103 6690
intro 6691
dne 6692
mp 6239 1103 6693
intro 6694
gen 6695
mp 443 1103 6696
intro 6697
dne 6698
intro 6699
intro 6700
gen 6701
gen 6702
gen 6703
gen 6704
mp 466 6232 6705
intro 6706
+ 122 156
= 469 6708
imp 6709 89
all 6710
imp 6711 89
= 469 156
imp 6713 89
all 6714
imp 6715 89
+ 137 5
= 436 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 2715
imp 3047 6722
= 991 18
imp 6724 89
all 6725
imp 6726 89
= 991 17
imp 6728 89
all 6729
imp 6730 89
imp 6727 6731
imp 2723 6732
all 6733
spec 415 122 1103
spec 6734 17 6735
spec 6723 158 6736
= 158 158
spec 6714 5 1103
refl 158
law 6740
mp 6738 6739 6741
intro 6742
mp 6716 6737 6743
= 316 417
spec 6710 1 1103
= 467 1
= 1 6708
refl 417
law 6749
subst 6748 417 418 1103 6750
+ 0 467
= 1 6752
= 6752 1
+ 0 3093
spec 3 3093 1103
= 6752 2
refl 418
law 6758
subst 6757 316 3093 3651 6759
subst 6754 6755 3093 6756 6760
subst 6753 418 3093 6761 6759
subst 6747 3093 418 6762 3651
subst 6747 418 417 6751 6763
mp 6745 6746 6764
intro 6765
mp 6712 6744 6766
mp 494 1103 6767
intro 6768
gen 6769
mp 421 1103 6770
intro 6771
dne 6772
mp 398 1103 6773
intro 6774
gen 6775
mp 424 1103 6776
intro 6777
dne 6778
intro 6779
gen 6780
gen 6781
mp 432 6707 6782
intro 6783
+ 5 17
= 316 6785
imp 6786 89
all 6787
imp 6788 89
= 469 18
imp 6790 89
all 6791
imp 6792 89
imp 6793 2735
imp 3716 6794
= 436 18
imp 6796 89
all 6797
imp 6798 89
imp 6799 3047
imp 3375 6800
all 6801
spec 410 17 1103
spec 6802 1 6803
spec 6795 5 6804
mp 406 6805 1103
spec 4409 1 4410
subst 2735 8 13 6807 1103
mp 6789 6806 6808
intro 6809
intro 6810
gen 6811
gen 6812
gen 6813
mp 416 6784 6814
intro 6815
+ 122 17
= 469 6817
imp 6818 89
all 6819
+ 137 122
+ 6821 1
= 6822 137
imp 6823 89
all 6824
imp 6825 89
spec 102 137 1103
subst 2723 0 17 5508 6827
intro 6828
= 123 0
imp 6830 89
all 6831
imp 6832 89
spec 244 17 1103
+ 122 137
+ 6835 1
+ 0 137
= 6836 6837
imp 6838 89
all 6839
imp 6840 89
+ 6717 1
+ 0 5
= 6842 6843
imp 6844 89
all 6845
imp 6846 89
= 138 0
imp 6848 89
all 6849
imp 6850 89
imp 6847 6851
+ 433 5
+ 6853 1
= 6854 18
imp 6855 89
all 6856
imp 6857 89
imp 6858 2873
all 6859
spec 176 17 1103
spec 6860 0 6861
spec 6852 122 6862
= 6822 6837
imp 6864 89
all 6865
imp 6866 89
= 6836 6821
imp 6868 89
all 6869
imp 6870 89
+ 137 433
+ 6872 1
+ 433 137
= 6873 6874
imp 6875 89
all 6876
imp 6877 89
+ 6874 1
= 6879 5
imp 6880 89
all 6881
imp 6882 89
= 6873 5
imp 6884 89
all 6885
imp 6886 89
imp 6883 6887
imp 6878 6888
+ 0 122
+ 433 725
+ 6891 1
= 6892 17
imp 6893 89
all 6894
imp 6895 89
= 6892 5
imp 6897 89
all 6898
imp 6899 89
imp 118 6900
imp 6896 6901
all 6902
+ 17 122
spec 135 6904 1103
spec 6903 6817 6905
spec 6889 6890 6906
= 6904 6817
= 6835 1
imp 6909 6887
spec 120 6904 1103
spec 6910 6817 6911
= 1 6821
spec 5966 17 5967
refl 6817
law 6915
subst 6913 6817 6904 6914 6916
mp 6908 6912 6917
mp 6871 6907 6918
= 138 6837
imp 6920 89
all 6921
imp 6922 89
= 6879 433
imp 6924 89
all 6925
imp 6926 89
imp 2877 6883
imp 6927 6928
+ 725 433
+ 6930 1
= 6931 17
imp 6932 89
all 6933
imp 6934 89
= 6931 5
imp 6936 89
all 6937
imp 6938 89
imp 118 6939
imp 6935 6940
all 6941
spec 135 6817 1103
spec 6942 122 6943
spec 6929 6890 6944
mp 6826 6945 1103
= 122 6890
= 137 1
imp 6948 2877
spec 120 122 1103
spec 6949 6890 6950
= 1 6837
spec 3 122 1103
refl 6890
law 6954
subst 6952 6890 122 6953 6955
mp 6947 6951 6956
mp 6923 6946 6957
mp 6867 6919 6958
mp 6841 6863 6959
mp 6833 6834 6960
mp 309 6829 6961
intro 6962
= 4558 137
imp 6964 89
all 6965
imp 6966 89
= 6822 434
imp 6968 89
all 6969
imp 6970 89
= 6879 1734
imp 6972 89
all 6973
imp 6974 89
+ 1734 1
= 6976 5
imp 6977 89
all 6978
imp 6979 89
imp 6980 6883
imp 6975 6981
spec 6942 469 6943
spec 6982 122 6983
= 6817 469
= 6821 1
imp 6986 6883
spec 120 6817 1103
spec 6987 469 6988
= 1 434
refl 469
law 6991
subst 6990 469 6817 1103 6992
mp 6985 6989 6993
mp 6971 6984 6994
= 3008 137
imp 6996 89
all 6997
imp 6998 89
= 4558 1231
imp 7000 89
all 7001
imp 7002 89
= 6976 1891
imp 7004 89
all 7005
imp 7006 89
+ 1891 1
= 7008 5
imp 7009 89
all 7010
imp 7011 89
imp 7012 6980
imp 7007 7013
+ 2464 1
= 7015 17
imp 7016 89
all 7017
imp 7018 89
= 7015 5
imp 7020 89
all 7021
imp 7022 89
imp 118 7023
imp 7019 7024
all 7025
spec 135 469 1103
spec 7026 467 7027
spec 7014 122 7028
= 2869 433
imp 7030 89
all 7031
imp 7032 89
= 4804 725
imp 7034 89
all 7035
imp 7036 89
= 6976 1284
imp 7038 89
all 7039
imp 7040 89
imp 118 7041
imp 7037 7042
= 6570 996
imp 7044 89
all 7045
imp 7046 89
+ 6114 1
= 7048 1390
imp 7049 89
all 7050
imp 7051 89
imp 118 7052
imp 7047 7053
all 7054
= 6625 122
imp 7056 89
all 7057
imp 7058 89
+ 6283 1
= 7060 158
imp 7061 89
all 7062
imp 7063 89
imp 118 7064
imp 7059 7065
all 7066
all 7067
spec 167 137 1103
spec 7068 137 7069
spec 7055 1 7070
spec 7043 5 7071
spec 107 137 1103
mp 7033 7072 7073
mp 214 7074 5385
mp 7003 7029 7075
= 467 122
= 1231 1
imp 7078 7012
spec 120 467 1103
spec 7079 122 7080
mp 7077 7081 1103
mp 6999 7076 7082
mp 6967 6995 7083
mp 6826 6963 7084
mp 2279 1103 7085
intro 7086
= 991 137
imp 7088 89
all 7089
imp 7090 89
spec 7089 1 1103
= 4105 6821
+ 1 1284
= 7094 4935
= 1284 137
imp 7095 7096
+ 1 6114
= 7098 13
= 6114 5
imp 7099 7100
all 7101
spec 46 436 1103
spec 7102 122 7103
spec 7097 137 7104
= 5622 1
+ 1231 436
+ 1891 1284
= 7108 1
* 433 25
* 725 145
= 7111 1
= 7111 991
refl 7110
law 7114
subst 7113 25 5 1103 7115
subst 7112 434 6821 1103 7116
= 1 7111
* 725 123
+ 1891 991
= 7119 7120
* 996 8
+ 1390 1196
= 7122 7123
all 7124
spec 74 433 1103
spec 7125 17 7126
spec 7121 1 7127
subst 7118 7110 7107 7128 7115
subst 7109 7110 6821 7117 7129
= 5622 7094
= 1 1891
refl 1231
law 7133
subst 7132 1231 137 1103 7134
refl 4105
law 7136
subst 7131 137 1231 7135 7137
subst 7106 7107 6821 7130 7138
mp 7093 7105 7139
mp 2276 7092 7140
intro 7141
mp 7091 1103 7142
intro 7143
gen 7144
mp 117 1103 7145
intro 7146
dne 7147
mp 2279 1103 7148
intro 7149
mp 210 7087 7150
intro 7151
dne 7152
mp 2279 1103 7153
intro 7154
gen 7155
mp 6820 1103 7156
intro 7157
dne 7158
mp 3716 1103 7159
intro 7160
gen 7161
mp 397 1103 7162
intro 7163
dne 7164
intro 7165
intro 7166
gen 7167
gen 7168
gen 7169
mp 411 6816 7170
intro 7171
mp 378 1103 1103
intro 7173
intro 7174
mp 380 1103 7175
intro 7176
dne 7177
mp 249 1103 1103
intro 7179
intro 7180
mp 377 7178 7181
intro 7182
dne 7183
mp 249 1103 7184
mp 380 1103 5673
intro 7186
dne 7187
mp 368 1103 7188
mp 877 1103 1103
intro 7190
intro 7191
mp 879 2590 7192
intro 7193
dne 7194
spec 876 1 7195
mp 372 7196 1103
mp 368 7197 1103
intro 7198
intro 7199
gen 7200
mp 384 7189 7201
intro 7202
mp 387 7185 7203
intro 7204
intro 7205
gen 7206
gen 7207
gen 7208
mp 394 7172 7209
intro 7210
+ 17 51
+ 7212 1
+ 5 51
= 7213 7214
imp 7215 89
all 7216
imp 7217 89
= 6842 18
imp 7219 89
all 7220
imp 7221 89
imp 7222 2961
all 7223
spec 176 5 1103
spec 7224 1 7225
spec 174 51 7226
= 179 7214
imp 7228 89
all 7229
imp 7230 89
= 7213 178
imp 7232 89
all 7233
imp 7234 89
+ 122 51
+ 7236 1
= 7237 272
imp 7238 89
all 7239
imp 7240 89
= 7237 5
imp 7242 89
all 7243
imp 7244 89
imp 3886 7245
imp 7241 7246
+ 1 51
+ 137 51
+ 7249 1
= 7250 17
imp 7251 89
all 7252
imp 7253 89
= 7250 5
imp 7255 89
all 7256
imp 7257 89
imp 118 7258
imp 7254 7259
all 7260
spec 135 7214 1103
spec 7261 6 7262
spec 7247 7248 7263
= 7214 6
= 7212 1
imp 7266 7245
spec 120 7214 1103
spec 7267 6 7268
+ 51 5
= 1 178
= 178 1
spec 4409 51 4410
= 1 7212
s 5885
+ 17 0
s 7276
= 7277 203
refl 7275
law 7279
subst 7278 5885 5 5887 7280
addS 5 0
law 7282
subst 7266 7275 6 7281 7283
refl 7214
law 7285
subst 7274 7214 6 7284 7286
subst 7272 7214 7270 7273 7287
refl 6
law 7289
subst 7271 6 7270 7288 7290
subst 7266 7270 6 7291 7273
mp 7265 7269 7292
mp 7235 7264 7293
= 7 7214
imp 7295 89
all 7296
imp 7297 89
imp 196 3886
imp 4821 7299
= 568 17
imp 7301 89
all 7302
imp 7303 89
imp 118 4759
imp 7304 7305
all 7306
spec 135 6 1103
spec 7307 203 7308
spec 7300 7248 7309
mp 183 7310 1103
= 203 7248
= 6 1
imp 7313 196
spec 120 203 1103
spec 7314 7248 7315
= 1 7214
spec 15 1 1103
spec 14 51 7318
refl 7248
law 7320
subst 7317 7248 260 7319 7321
= 7214 1
+ 1 0
s 7324
= 7275 203
add0 1
law 7327
refl 7325
law 7329
subst 7326 7324 1 7328 7330
addS 1 0
law 7332
subst 7323 7325 203 7331 7333
subst 7317 7248 203 7334 7321
subst 7313 7248 260 7319 7335
subst 7313 260 7248 7322 7336
mp 7312 7316 7337
mp 7298 7311 7338
mp 7231 7294 7339
mp 7218 7227 7340
intro 7341
gen 7342
gen 7343
mp 364 7211 7344
intro 7345
imp 328 89
all 7347
imp 7348 89
imp 4330 89
all 7350
imp 7351 89
spec 7350 1 1103
imp 541 4330
imp 608 4361
all 7355
imp 4457 4388
all 7357
all 7358
spec 332 122 1103
spec 7359 17 7360
spec 7356 5 7361
spec 7354 1 7362
mp 299 7363 1103
mp 328 7353 7364
intro 7365
mp 7352 1103 7366
intro 7367
gen 7368
mp 301 1103 7369
intro 7370
dne 7371
mp 7349 1103 7372
intro 7373
gen 7374
mp 304 5411 7375
intro 7376
dne 7377
mp 359 1103 7378
intro 7379
= 5 5
imp 201 7381
+ 59 17
= 7383 17
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 196 7388
imp 7389 89
imp 264 7390
imp 7391 89
imp 7382 7392
imp 7393 89
spec 357 5 1103
intro 2789
mp 7382 1103 7396
mp 7391 7397 5475
intro 7398
mp 7394 7395 7399
intro 7400
mp 359 1103 7401
intro 7402
mp 202 7380 7403
intro 7404
dne 7405
gen 7406
gen 7407
mp 361 7346 7408
intro 7409
mp 311 1103 5512
mp 294 1103 5503
spec 319 5 1103
mp 298 1103 4472
intro 7414
dne 7415
mp 296 7413 7416
intro 7417
mp 321 7412 7418
intro 7419
intro 7420
mp 325 7411 7421
intro 7422
intro 7423
gen 7424
gen 7425
gen 7426
gen 7427
mp 333 7410 7428
intro 7429
spec 265 1 1103
mp 264 7431 1103
imp 4236 89
all 7433
imp 7434 89
imp 4249 89
all 7436
imp 7437 89
subst 335 5 203 1103 2789
= 7 178
imp 7440 89
all 7441
imp 7442 89
+ 4837 5
= 7444 137
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 89
all 7452
spec 289 1 1103
spec 288 17 7454
+ 4849 1
= 7456 433
imp 7457 89
imp 3870 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
= 7 569
imp 7467 89
all 7468
imp 7469 89
+ 574 1
= 7471 725
imp 7472 89
imp 7470 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
spec 7479 1 1103
= 179 272
imp 7483 89
all 7484
imp 7485 89
imp 7486 7446
imp 7487 89
spec 7461 5 1103
mp 7486 1103 1103
mp 7445 7490 1103
intro 7491
mp 7488 7489 7492
intro 7493
mp 7463 7482 7494
intro 7495
mp 7481 1103 7496
intro 7497
gen 7498
mp 7447 1103 7499
intro 7500
dne 7501
intro 7502
mp 7448 1103 1103
intro 7504
intro 7505
mp 7450 1103 7506
intro 7507
dne 7508
mp 7448 7503 7509
intro 7510
mp 7443 1103 1103
intro 7512
intro 7513
mp 7450 1103 7514
intro 7515
dne 7516
mp 7443 7511 7517
intro 7518
mp 7451 7519 1103
mp 7466 1103 7520
intro 7521
gen 7522
mp 7453 7455 7523
intro 7524
dne 7525
subst 7438 203 5 7439 7526
mp 7435 1103 7527
intro 7528
gen 7529
mp 206 7432 7530
intro 7531
dne 7532
intro 7533
gen 7534
gen 7535
mp 308 7430 7536
intro 7537
= 278 178
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 276 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 288 7548
all 7549
= 7444 0
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7443 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
ind 288
+ 58 0
= 7562 0
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 270 7567
imp 7568 89
spec 7558 0 1103
spec 270 1 1103
mp 270 1103 7571
* 203 0
+ 7573 0
= 7574 0
spec 7564 0 1103
* 6 0
+ 7577 0
= 7578 1
mul0 203
law 7580
add0 7573
law 7582
subst 7579 7573 0 7581 7583
mp 7575 7576 7584
intro 7585
mp 7566 7572 7586
intro 7587
mp 7569 7570 7588
intro 7589
mp 7560 7561 7590
+ 577 5
= 7592 272
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 3870 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
mp 282 1103 1103
intro 7603
intro 7604
mp 284 1103 7605
intro 7606
dne 7607
* 569 1
+ 7609 5
= 7610 567
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7470 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
= 6 272
imp 7621 89
s 178
+ 7623 1
= 7624 567
imp 7625 89
all 7626
imp 7627 89
+ 577 178
= 7629 272
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7628 7634
imp 7635 89
spec 7618 6 1103
= 179 567
imp 7638 89
all 7639
imp 7640 89
imp 7272 89
s 272
+ 7643 1
= 7644 5
imp 7645 89
all 7646
imp 7647 89
imp 7642 7648
imp 3886 7649
spec 220 6 1103
spec 7650 272 7651
mp 7641 7652 1103
mp 7622 7653 1103
mp 7628 1103 7654
+ 277 6
= 7656 178
spec 7631 1 1103
+ 574 178
= 7659 1
s 278
+ 574 17
s 7662
= 7663 203
refl 7661
law 7665
subst 7664 278 17 1103 7666
addS 277 5
law 7668
subst 7660 7661 178 7667 7669
mp 7657 7658 7670
intro 7671
mp 7633 7655 7672
intro 7673
mp 7636 7637 7674
intro 7675
mp 7620 1103 7676
intro 7677
+ 577 0
= 7679 272
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 4755 7684
imp 7685 89
spec 7618 0 1103
spec 270 122 1103
mp 4755 1103 7688
* 272 203
+ 7690 0
= 7691 178
spec 7681 203 1103
+ 5268 0
= 7694 1
+ 277 272
= 5111 1
+ 64 1
+ 64 178
= 7698 7699
= 1 567
subst 7271 6 272 1103 7290
refl 272
law 7703
subst 7701 272 6 7702 7704
+ 58 6
refl 7706
law 7707
subst 7700 6 272 7705 7708
subst 7697 7656 178 7670 7709
mulS 272 1
law 7711
add0 7690
law 7713
subst 7695 7690 7696 7712 7714
subst 7695 7696 178 7710 7715
mp 7692 7693 7716
intro 7717
mp 7683 7689 7718
intro 7719
mp 7686 7687 7720
intro 7721
mp 7620 1103 7722
intro 7723
mp 7622 7678 7724
intro 7725
dne 7726
mp 7620 1103 7727
intro 7728
gen 7729
mp 281 7608 7730
intro 7731
dne 7732
intro 7733
mp 276 1103 1103
intro 7735
intro 7736
mp 284 1103 7737
intro 7738
dne 7739
mp 276 7734 7740
mp 7602 1103 7741
intro 7742
gen 7743
mp 287 1103 7744
intro 7745
dne 7746
intro 7747
gen 7748
mp 7550 7591 7749
gen 7750
mp 290 7538 7751
intro 7752
gen 5499
mp 271 7753 7754
intro 7755
spec 208 1 1103
mp 202 7757 5473
intro 7758
gen 7759
mp 266 7756 7760
intro 7761
mp 102 1103 3503
spec 92 1 1103
mp 92 1103 7764
intro 1103
intro 7766
gen 7767
mp 252 7765 7768
intro 7769
mp 255 7763 7770
intro 7771
gen 7772
mp 259 7762 7773
intro 7774
spec 224 1 1103
spec 223 0 7776
mp 243 7777 1103
mp 112 7778 2895
intro 7779
gen 7780
mp 245 7775 7781
intro 7782
imp 127 89
= 231 230
= 123 137
imp 7786 89
all 7787
imp 7788 89
= 230 3530
imp 7790 3935
imp 7789 7791
= 3530 231
imp 7793 609
imp 2961 7794
all 7795
spec 236 5 1103
spec 7796 17 7797
spec 7792 1 7798
imp 2866 89
imp 7800 3853
spec 216 17 1103
spec 7801 5 7802
mp 7784 7803 1103
mp 687 7799 7804
* 122 6
= 1 7806
refl 230
law 7808
subst 7807 230 231 1103 7809
mp 7785 7805 7810
subst 335 5 17 7811 2789
mp 37 1103 7812
intro 7813
= 3530 230
= 122 17
imp 7815 7816
imp 142 7817
* 137 203
= 7819 231
imp 7820 4563
imp 2873 7821
all 7822
spec 236 17 1103
spec 7823 5 7824
spec 7818 1 7825
mp 127 7826 1103
mp 232 7827 1103
mp 37 1103 7828
intro 7829
mp 7784 7814 7830
intro 7831
dne 7832
intro 7833
gen 7834
gen 7835
gen 7836
mp 240 7783 7837
intro 7838
* 1 6
= 7840 0
= 137 138
+ 137 0
= 1 7843
refl 4279
law 7845
subst 7844 4279 122 4281 7846
subst 7842 0 1 2811 7847
subst 6948 123 17 1103 7848
intro 7849
= 7698 0
+ 884 1
= 7852 0
imp 7853 201
spec 228 64 1103
spec 7854 1 7855
+ 884 5
= 7857 1
* 5 178
= 1 7859
mulS 1 5
law 7861
refl 7840
law 7863
subst 7860 7840 7698 7862 7864
subst 7858 7840 0 1103 7865
mp 7851 7856 7866
mp 201 7850 7867
intro 7868
+ 7806 7840
+ 7806 0
= 7870 7871
+ 1 7859
= 7873 7324
= 7859 0
imp 7874 7875
* 17 272
+ 1 7877
= 7878 13
= 7877 5
imp 7879 7880
all 7881
spec 46 7840 1103
spec 7882 0 7883
spec 7876 7806 7884
* 137 178
+ 7886 7859
= 7887 1
* 123 6
* 6717 178
= 7890 1
* 17 6
* 122 178
= 7893 1
+ 7886 0
= 1 7895
add0 7806
law 7897
refl 7871
law 7899
subst 7896 7871 7806 7898 7900
= 1 7886
refl 7806
law 7903
subst 7902 7806 7892 1103 7904
subst 7894 7806 7871 7901 7905
* 1 178
= 7890 7907
refl 7889
law 7909
subst 7908 123 17 1103 7910
subst 7891 7892 7871 7906 7911
+ 891 122
+ 64 7913
+ 1 7914
= 1 7890
* 6371 7270
+ 5 137
+ 51 17
* 7918 7919
= 7920 1
+ 1 64
+ 7922 7913
+ 5 884
+ 7924 1
+ 5 7852
= 7925 7926
spec 23 1 1103
spec 22 64 7928
spec 7927 7913 7929
* 1 7270
* 122 7270
+ 7931 7932
* 5 7919
* 137 7919
+ 7934 7935
= 7936 1
+ 7922 7932
+ 7924 7935
= 7939 7925
= 7935 1
+ 122 891
spec 5966 891 5967
+ 2356 158
+ 2311 156
= 7945 1
+ 122 158
+ 137 156
= 7948 138
refl 7947
law 7950
subst 7949 158 891 3566 7951
+ 1 156
= 7945 7953
refl 7944
law 7955
subst 7954 2356 122 2358 7956
subst 7946 7947 7942 7952 7957
* 137 260
+ 2311 469
= 7959 7960
* 433 8
+ 434 436
= 7962 7963
all 7964
spec 74 122 1103
spec 7965 51 7966
spec 7961 5 7967
subst 7941 7944 7942 7958 7968
subst 7941 7942 7913 7943 7969
refl 7938
law 7971
subst 7940 7932 7913 7970 7972
+ 1 7935
= 7936 7974
= 7934 1
+ 52 64
+ 2071 884
+ 1 884
= 7978 7979
spec 53 1 1103
refl 7977
law 7982
subst 7980 52 1 7981 7983
* 5 260
+ 2071 59
= 7985 7986
spec 74 1 1103
spec 73 51 7988
spec 7987 5 7989
subst 7976 7977 7922 7984 7990
refl 7933
law 7992
subst 7975 7931 7922 7991 7993
subst 7937 7938 7923 7973 7994
* 7918 1
+ 59 469
= 7996 7997
spec 80 1 1103
spec 79 122 7999
spec 7998 7270 8000
subst 7921 7933 7923 7995 8001
subst 7921 7923 7915 7930 8002
* 6371 6
* 7918 178
= 8005 7996
refl 8004
law 8007
subst 8006 6 7270 7288 8008
spec 5966 1 5967
subst 7908 123 6371 8010 7910
subst 7891 8004 7917 8009 8011
subst 7891 7917 7915 8003 8012
subst 7916 7889 7915 8013 7910
+ 7913 7922
+ 744 137
+ 8016 7924
= 8017 1
+ 64 122
+ 1 8019
+ 891 8020
+ 884 137
+ 5 8022
+ 744 8023
= 8024 1
+ 891 8019
+ 1 8026
+ 744 8022
+ 5 8028
= 8029 8
+ 744 7852
+ 744 1
+ 884 8032
= 8031 8033
+ 1210 8
+ 1210 1
+ 5 8036
= 8035 8037
all 8038
spec 34 891 1103
spec 8039 64 8040
spec 8034 122 8041
refl 8027
law 8043
subst 8030 8026 7914 8042 8044
+ 744 8
+ 5 8032
= 8046 8047
spec 8039 1 8040
spec 8048 8019 8049
subst 8025 8027 7915 8045 8050
+ 122 7922
+ 891 8052
+ 137 7924
+ 744 8054
= 8055 8032
= 8054 1
+ 122 64
+ 1 8058
+ 137 884
+ 5 8060
= 8061 8
spec 5966 64 5967
refl 8059
law 8064
subst 8062 8058 8019 8063 8065
+ 137 8
+ 5 138
= 8067 8068
+ 433 8
+ 5 2869
= 8070 8071
all 8072
spec 34 122 1103
spec 8073 1 8074
spec 8069 64 8075
subst 8057 8059 8020 8066 8076
refl 8053
law 8078
subst 8056 8052 8020 8077 8079
+ 8016 1
+ 744 138
= 8081 8082
+ 1210 5
+ 8084 1
= 8085 8035
all 8086
spec 23 891 1103
spec 8087 122 8088
spec 8083 7922 8089
subst 8018 8053 8021 8080 8090
subst 8018 8021 7915 8051 8091
+ 7913 7840
+ 8016 7859
= 8094 8081
= 7859 1
= 7859 59
subst 8097 6 7270 7288 7864
subst 8096 7931 7922 7991 8098
refl 8093
law 8100
subst 8095 7840 7922 8099 8101
= 7887 7873
= 7886 1
= 7886 469
subst 8105 6 7270 7288 7904
subst 8104 7932 7913 7970 8106
refl 7870
law 8108
subst 8103 7806 7913 8107 8109
subst 7888 8093 8015 8102 8110
subst 7888 8015 7915 8092 8111
subst 7888 7915 7889 8014 8112
subst 7888 7889 7871 7912 8113
mp 7872 7885 8114
mp 7841 7869 8115
mp 7816 1103 8116
intro 8117
gen 8118
mp 126 1103 8119
intro 8120
dne 8121
intro 8122
intro 8123
gen 8124
gen 8125
gen 8126
mp 237 7839 8127
intro 8128
+ 5 203
= 8130 0
= 203 0
imp 8131 8132
imp 227 8133
all 8134
= 7324 0
imp 8136 5452
ind 227
mp 8137 8138 5468
= 9 0
nz 8
law 8141
s 18
= 8143 1
+ 17 6
= 1 8145
addS 5 1
law 8147
refl 8130
law 8149
subst 8146 8130 9 8148 8150
subst 8144 8130 0 1103 8151
mp 8140 8142 8152
intro 8153
dne 8154
intro 8155
intro 8156
gen 8157
mp 8135 8139 8158
gen 8159
mp 229 8129 8160
intro 8161
= 179 17
imp 8163 89
all 8164
imp 8165 89
spec 191 5 1103
spec 7307 1 7308
spec 3888 5 8168
imp 611 3886
imp 131 8170
spec 220 5 1103
spec 8171 1 8172
mp 118 8173 1103
mp 197 8174 1103
mp 196 8169 8175
mp 214 8176 1103
mp 8166 8167 8177
intro 8178
dne 8179
intro 8180
intro 8181
gen 8182
gen 8183
mp 225 8162 8184
intro 8185
mp 202 7757 1103
= 568 122
imp 8188 89
all 8189
imp 8190 89
spec 8189 1 1103
+ 567 5
= 8193 1
= 1 143
refl 145
law 8196
subst 8195 145 17 1103 8197
subst 310 17 145 8198 5507
= 8193 138
+ 51 6371
+ 122 203
+ 137 6
= 1 8203
= 8203 1
+ 122 260
+ 137 7270
= 8207 1
+ 51 123
+ 51 6717
= 8210 260
refl 8209
law 8212
subst 8211 123 6371 8010 8213
+ 137 260
+ 51 138
= 8215 8216
spec 8073 51 8074
spec 8217 1 8218
subst 8208 8209 8201 8214 8219
= 8203 138
refl 8202
law 8222
subst 8221 203 260 7336 8223
subst 8205 8206 8201 8220 8224
subst 8204 8202 8201 8225 8223
+ 51 122
+ 8227 1
+ 51 137
+ 8229 5
= 8230 1
+ 8229 1
= 8232 8216
+ 7270 1
+ 51 8
= 8234 8235
all 8236
spec 23 51 1103
spec 8237 122 8238
spec 8233 1 8239
subst 8231 8209 8201 8214 8240
= 8193 13
= 567 1
spec 5966 51 5967
= 1 7249
= 7249 1
s 4279
s 7843
= 8248 203
refl 8247
law 8250
subst 8249 4279 122 4281 8251
addS 122 0
law 8253
subst 8246 8247 272 8252 8254
refl 7236
law 8256
subst 8245 7236 272 8255 8257
subst 8243 7236 8227 8244 8258
refl 589
law 8260
subst 8242 272 8227 8259 8261
subst 8194 8228 8201 8241 8262
subst 8194 8201 8202 8226 8263
subst 8200 203 5 7439 8264
subst 8194 145 17 8199 8265
mp 3879 8192 8266
intro 8267
mp 8191 1103 8268
intro 8269
gen 8270
mp 206 8187 8271
intro 8272
dne 8273
mp 3882 1103 8274
intro 8275
= 122 123
= 1 4279
add0 17
law 8279
refl 7276
law 8281
subst 8278 7276 17 8280 8282
subst 8277 0 1 2811 8283
subst 4537 25 5 1103 8284
mp 37 1103 8285
intro 8286
dne 8287
mp 3882 1103 8288
intro 8289
mp 202 8276 8290
intro 8291
dne 8292
mp 3882 1103 8293
intro 8294
gen 8295
mp 117 1103 8296
intro 8297
dne 8298
intro 8299
intro 8300
gen 8301
gen 8302
mp 221 8186 8303
intro 8304
imp 196 89
= 8 178
imp 8307 89
all 8308
imp 8309 89
imp 8306 8310
all 8311
imp 216 8312
all 8313
imp 112 89
imp 8315 243
all 8316
ind 216
mp 112 1103 2895
intro 8319
dne 8320
intro 8321
gen 8322
mp 8317 8318 8323
= 8 567
imp 8325 89
all 8326
imp 8327 89
spec 185 1 1103
spec 184 17 8329
spec 7801 1 1103
imp 2866 4787
spec 185 17 1103
spec 8332 1 8333
mp 131 8334 1103
subst 4759 203 5 7439 8335
mp 3882 1103 8336
intro 8337
mp 5381 8331 8338
mp 2768 8330 8339
subst 8328 203 5 7439 8340
mp 3782 1103 8341
intro 8342
gen 8343
mp 206 8187 8344
intro 8345
dne 8346
mp 8310 1103 8347
intro 8348
= 8 272
imp 8350 89
all 8351
imp 8352 89
spec 112 6 1103
subst 8353 0 1 2811 8354
mp 8310 1103 8355
intro 8356
mp 202 8349 8357
intro 8358
dne 8359
intro 8360
gen 8361
intro 8362
gen 8363
mp 8314 8324 8364
mp 217 8305 8365
intro 8366
imp 8132 89
= 6 203
imp 8369 89
all 8370
imp 8371 89
imp 8368 8372
imp 208 8373
all 8374
imp 5452 89
= 0 203
imp 8377 89
all 8378
imp 8379 89
imp 8376 8380
ind 208
mp 5452 1103 2898
intro 8383
dne 8384
intro 8385
mp 8381 8382 8386
= 203 203
spec 8370 1 1103
refl 203
law 8390
mp 8388 8389 8391
intro 8392
intro 8393
intro 8394
gen 8395
mp 8375 8387 8396
mp 209 8367 8397
intro 8398
mp 196 8169 1103
spec 120 1 1103
spec 119 5 8401
subst 335 5 1 1103 2789
mp 2787 8402 8403
mp 214 8400 8404
mp 8166 8167 8405
intro 8406
intro 8407
gen 8408
gen 8409
mp 200 8399 8410
intro 8411
nz 1
law 8413
= 8130 5885
+ 1 6
= 8416 7324
= 6 0
imp 8417 8418
+ 1 178
= 8420 13
= 178 5
imp 8421 8422
all 8423
spec 46 203 1103
spec 8424 0 8425
spec 8419 5 8426
= 8145 1
+ 178 5
= 8429 1
= 1 7276
refl 5885
law 8432
subst 8431 5885 5 5887 8433
subst 8430 5 5885 8434 1103
+ 51 13
= 1 8429
+ 7919 5
= 8438 1
+ 51 18
= 8440 260
refl 8235
law 8442
subst 8441 8 13 6807 8443
+ 7919 1
+ 51 25
= 8445 8446
spec 8237 5 8238
spec 8447 1 8448
subst 8439 8235 8436 8444 8449
= 8429 13
refl 7
law 8452
subst 8451 6 7270 7288 8453
subst 8430 8234 8436 8450 8454
subst 8437 7 8436 8455 8453
+ 5 260
+ 17 7270
= 8458 1
+ 17 260
= 8460 8446
+ 122 8
+ 5 123
= 8462 8463
all 8464
spec 34 5 1103
spec 8465 51 8466
spec 8461 1 8467
subst 8459 8235 8436 8444 8468
= 8145 25
subst 8470 203 260 7336 8150
subst 8428 8457 8436 8469 8471
subst 8428 8436 7 8456 8472
subst 8428 7 5885 8435 8473
mp 8415 8427 8474
mp 8132 8414 8475
mp 89 1103 8476
intro 8477
gen 8478
mp 189 1103 8479
intro 8480
dne 8481
intro 8482
gen 8483
mp 192 8412 8484
intro 8485
spec 4819 1 1103
+ 272 5
= 8488 203
= 1 145
refl 25
law 8491
subst 8490 25 5 1103 8492
subst 335 5 25 8493 2789
= 8488 1
+ 51 42
s 25
s 145
= 1 8498
= 8498 1
+ 42 51
+ 6336 51
= 8502 1
+ 1 7919
= 8457 8235
spec 34 1 1103
spec 33 51 8506
spec 8505 17 8507
+ 1 7212
+ 5 7236
= 8510 8
spec 6372 51 6373
refl 8509
law 8513
subst 8511 7212 7919 8512 8514
+ 6336 1
= 8516 8463
spec 22 17 7928
spec 8517 51 8518
subst 8503 8509 8504 8515 8519
subst 8503 8504 8496 8508 8520
s 42
= 1 8502
+ 42 0
s 8524
+ 6336 0
s 8526
= 8527 203
add0 42
law 8529
refl 8525
law 8531
subst 8528 8524 42 8530 8532
addS 42 0
law 8534
subst 8503 8525 8522 8533 8535
refl 8501
law 8537
subst 8523 8501 8522 8536 8538
= 8498 203
refl 8497
law 8541
subst 8540 25 42 6374 8542
subst 8500 8522 8501 8539 8543
subst 8500 8501 8496 8521 8544
subst 8499 8497 8496 8545 8542
+ 8227 5
= 8547 1
+ 51 145
= 8549 260
refl 8446
law 8551
subst 8550 25 42 6374 8552
= 8228 8209
spec 8237 17 8238
spec 8554 1 8555
subst 8548 8446 8496 8553 8556
= 8488 13
= 272 1
= 1 7236
= 7236 1
= 8247 203
refl 7277
law 8563
subst 8562 7276 17 8280 8564
addS 17 0
law 8566
subst 8561 7277 178 8565 8567
refl 7212
law 8569
subst 8560 7212 178 8568 8570
subst 8559 7212 7919 8512 8571
refl 179
law 8573
subst 8558 178 7919 8572 8574
subst 8495 8445 8496 8557 8575
subst 8495 8496 8497 8546 8576
subst 8489 25 5 8494 8577
mp 180 8487 8578
intro 8579
mp 4821 1103 8580
intro 8581
gen 8582
mp 117 1103 8583
intro 8584
dne 8585
intro 8586
gen 8587
gen 8588
mp 186 8486 8589
intro 8590
spec 140 1 1103
+ 123 5
= 8593 18
= 6842 123
= 6717 122
imp 8595 8596
+ 433 17
+ 8598 1
= 8599 8
= 8598 5
imp 8600 8601
all 8602
spec 40 123 1103
spec 8603 17 8604
spec 8597 5 8605
+ 6717 17
= 8607 1
+ 1 6336
+ 143 5
= 1 8610
= 8610 1
+ 6636 5
= 8613 1
+ 5 6371
spec 8465 1 8466
spec 32 122 8616
+ 17 6717
= 8618 25
refl 8463
law 8620
subst 8619 123 6371 8010 8621
+ 6636 1
+ 17 138
= 8623 8624
= 169 8462
all 8626
spec 23 5 1103
spec 8627 122 8628
spec 8625 1 8629
subst 8614 8463 8615 8622 8630
subst 8614 8615 8609 8617 8631
= 8610 13
refl 169
law 8634
subst 8633 145 6336 6661 8635
subst 8612 8516 8609 8632 8636
subst 8611 169 8609 8637 8635
+ 6371 5
+ 7918 17
= 8640 1
+ 1 145
+ 5 143
= 8643 8
refl 8642
law 8645
subst 8644 145 6336 6661 8646
+ 7918 1
= 8648 8068
spec 22 122 7928
spec 8649 5 8650
subst 8641 8642 8609 8647 8651
= 8607 42
refl 8593
law 8654
subst 8653 123 6371 8010 8655
subst 8608 8639 8609 8652 8656
subst 8608 8609 169 8638 8657
subst 8608 169 18 1103 8658
mp 8594 8606 8659
mp 124 8592 8660
intro 8661
mp 142 1103 8662
intro 8663
gen 8664
mp 172 1103 8665
intro 8666
dne 8667
intro 8668
gen 8669
gen 8670
gen 8671
mp 177 8591 8672
intro 8673
+ 1039 1
= 8675 156
imp 8676 89
all 8677
imp 8678 89
+ 1215 1
= 8680 1039
imp 8681 89
all 8682
imp 8683 89
+ 891 469
+ 1039 8685
= 8686 156
spec 8682 8685 1103
+ 744 64
+ 1215 8689
= 8690 3093
+ 725 17
= 1 8692
refl 6853
law 8694
subst 8693 6853 137 1103 8695
subst 4349 137 6853 8696 4949
* 8692 5
+ 744 8698
+ 1215 8699
* 8692 1
= 8700 8701
= 1 6717
refl 123
law 8704
subst 8703 123 17 1103 8705
subst 310 17 123 8706 5507
= 8700 1
+ 891 1210
+ 1233 8709
+ 64 8710
* 6853 123
* 8692 6717
= 1 8713
= 8713 1
+ 5 433
* 8716 6371
+ 17 725
* 8718 7918
= 8719 1
+ 64 891
+ 1233 1210
+ 8721 8722
+ 884 744
+ 1491 1213
+ 8724 8725
= 8726 1
+ 891 8722
+ 64 8728
+ 744 8725
+ 884 8730
= 8731 7852
+ 1491 1
+ 744 8733
+ 1491 8032
= 8734 8735
spec 8039 1233 8040
spec 8736 1210 8737
refl 8729
law 8739
subst 8732 8728 8710 8738 8740
+ 8724 1
= 8742 8033
+ 749 5
+ 8744 1
+ 749 8
= 8745 8746
all 8747
spec 23 64 1103
spec 8748 891 8749
spec 8743 8722 8750
subst 8727 8729 8711 8741 8751
* 5 6371
* 433 6371
+ 8753 8754
* 17 7918
* 725 7918
+ 8756 8757
= 8758 1
+ 8721 8754
+ 8724 8757
= 8761 8742
= 8757 1
+ 436 1039
+ 1284 1215
= 8765 1
+ 1233 1039
+ 1491 1215
= 8768 8733
refl 8767
law 8770
subst 8769 1039 1210 1220 8771
+ 1 1215
= 8765 8773
refl 8764
law 8775
subst 8774 436 1233 1494 8776
subst 8766 8767 8722 8772 8777
* 725 8
+ 1284 991
= 8779 8780
spec 7125 1 7126
spec 8781 122 8782
subst 8763 8764 8722 8778 8783
refl 8760
law 8785
subst 8762 8754 8722 8784 8786
+ 1 8757
= 8758 8788
= 8756 1
+ 59 891
+ 69 744
+ 1 744
= 8792 8793
refl 8791
law 8795
subst 8794 59 64 1607 8796
* 122 8
+ 158 316
= 8798 8799
all 8800
spec 74 5 1103
spec 8801 1 8802
spec 72 122 8803
subst 8790 8791 8721 8797 8804
refl 8755
law 8806
subst 8789 8753 8721 8805 8807
subst 8759 8760 8723 8787 8808
* 8718 1
+ 70 991
= 8810 8811
* 145 1
+ 316 59
= 8813 8814
all 8815
spec 80 5 1103
spec 8816 433 8817
spec 8812 6371 8818
subst 8720 8755 8723 8809 8819
subst 8720 8723 8711 8752 8820
* 8716 123
* 8718 6717
= 8823 8810
refl 8822
law 8825
subst 8824 123 6371 8010 8826
* 1 6717
= 8713 8828
spec 6441 5 6442
refl 8712
law 8831
subst 8829 6853 8716 8830 8832
subst 8715 8822 8717 8827 8833
subst 8715 8717 8711 8821 8834
subst 8714 8712 8711 8835 8832
+ 1233 891
+ 64 8837
+ 1210 8838
+ 1491 744
+ 884 8840
+ 1213 8841
= 8842 1
+ 1210 8837
+ 64 8844
+ 1213 8840
+ 884 8846
= 8847 7852
= 8846 1
+ 1210 891
+ 1233 8850
+ 1213 744
+ 1491 8852
= 8853 8733
+ 1213 1
+ 1 1213
= 8855 8856
spec 15 1210 1103
spec 8857 891 8858
refl 8851
law 8860
subst 8854 8850 8709 8859 8861
+ 1213 8733
+ 1491 8855
= 8863 8864
+ 3390 8
+ 3390 1
+ 5 8867
= 8866 8868
all 8869
spec 34 1210 1103
spec 8870 1233 8871
spec 8865 891 8872
subst 8849 8851 8710 8862 8873
refl 8845
law 8875
subst 8848 8844 8710 8874 8876
+ 1213 7852
+ 884 8855
= 8878 8879
spec 8870 64 8871
spec 8880 8837 8881
subst 8843 8845 8711 8877 8882
* 6853 1
+ 891 8884
+ 1210 8885
+ 1213 8699
= 8887 8855
= 8699 1
+ 64 1233
+ 891 8890
+ 884 1491
+ 744 8892
= 8893 1
+ 891 1233
+ 64 8895
+ 744 1491
+ 884 8897
= 8898 7852
= 8032 8793
spec 15 891 1103
spec 8900 1233 8901
refl 8896
law 8903
subst 8899 8895 8837 8902 8904
spec 8034 1233 8041
subst 8894 8896 8838 8905 8906
= 8699 8032
= 8698 1
* 8716 1
* 8718 5
= 8911 1
+ 59 436
+ 69 1284
= 8914 1
+ 64 436
+ 884 1284
= 8917 7852
refl 8916
law 8919
subst 8918 436 1233 1494 8920
= 8914 7094
refl 8913
law 8923
subst 8922 59 64 1607 8924
subst 8915 8916 8890 8921 8925
spec 8812 1 8818
subst 8912 8913 8890 8926 8927
= 8698 64
refl 8884
law 8930
subst 8929 6853 8716 8830 8931
subst 8909 8910 8890 8928 8932
refl 8885
law 8934
subst 8908 8884 8890 8933 8935
subst 8889 8891 8838 8907 8936
refl 8886
law 8938
subst 8888 8885 8838 8937 8939
+ 1 8699
= 8700 8941
+ 1039 8885
refl 8943
law 8944
subst 8942 1039 1210 1220 8945
subst 8708 8886 8839 8940 8946
subst 8708 8839 8711 8883 8947
subst 8708 8711 8712 8836 8948
subst 8702 123 17 8707 8949
subst 8691 6853 137 8697 8950
mp 8687 8688 8951
intro 8952
mp 8684 1103 8953
intro 8954
gen 8955
mp 126 1103 8956
intro 8957
dne 8958
mp 8679 1103 8959
intro 8960
gen 8961
mp 141 1103 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
gen 8968
gen 8969
gen 8970
mp 168 8674 8971
intro 8972
+ 433 122
+ 8974 1
= 8975 143
imp 8976 89
all 8977
imp 8978 89
+ 725 137
+ 8980 1
= 8981 8974
imp 8982 89
all 8983
imp 8984 89
+ 8974 8
= 8986 143
spec 8983 8 1103
+ 8980 18
= 8989 6371
+ 8692 1
= 8989 8991
= 8989 1
+ 122 433
+ 5 8994
+ 1 8995
+ 6853 123
+ 8692 6717
= 1 8998
= 8998 1
+ 8716 6371
+ 8718 7918
= 9002 1
+ 1 8994
+ 5 9004
spec 32 8994 8616
+ 433 6371
+ 5 9007
+ 725 7918
+ 17 9009
= 9010 25
= 9009 1
+ 1 8974
+ 5 8980
= 9014 8
spec 6441 122 6442
refl 9013
law 9017
subst 9015 8974 8994 9016 9018
+ 996 8
+ 5 6570
= 9020 9021
all 9022
spec 34 433 1103
spec 9023 1 9024
spec 6327 122 9025
subst 9012 9013 9004 9019 9026
refl 9008
law 9028
subst 9011 9007 9004 9027 9029
+ 8718 1
+ 17 4804
= 9031 9032
spec 8627 433 8628
spec 9033 6371 9034
subst 9003 9008 9005 9030 9035
subst 9003 9005 8996 9006 9036
+ 8716 123
+ 8718 6717
= 9039 9031
refl 9038
law 9041
subst 9040 123 6371 8010 9042
+ 1 6717
= 8998 9044
refl 8997
law 9046
subst 9045 6853 8716 8830 9047
subst 9000 9038 9001 9043 9048
subst 9000 9001 8996 9037 9049
subst 8999 8997 8996 9050 9047
+ 8994 13
+ 137 725
+ 9053 6785
= 9054 1
+ 1 8716
+ 122 9056
+ 5 8718
+ 137 9058
= 9059 1
+ 122 8716
+ 1 9061
+ 137 8718
+ 5 9063
= 9064 8
+ 137 25
= 9066 8624
spec 8073 5 8074
spec 9067 433 9068
refl 9062
law 9070
subst 9065 9061 8995 9069 9071
spec 8069 8716 8075
subst 9060 9062 8996 9072 9073
+ 433 13
+ 122 9075
+ 725 6785
+ 137 9077
= 9078 138
= 9077 1
+ 1 6853
+ 5 8692
= 9082 8
refl 9081
law 9084
subst 9083 6853 8716 8830 9085
spec 6327 5 9025
subst 9080 9081 9056 9086 9087
refl 9076
law 9089
subst 9079 9075 9056 9088 9090
+ 9053 1
+ 137 4804
= 9092 9093
= 6854 8070
all 9095
spec 23 122 1103
spec 9096 433 9097
spec 9094 13 9098
subst 9055 9076 9057 9091 9099
subst 9055 9057 8996 9074 9100
+ 8994 8
+ 9053 18
= 9103 9092
refl 9102
law 9105
subst 9104 8 13 6807 9106
+ 1 18
= 8989 9108
refl 8986
law 9110
subst 9109 8974 8994 9016 9111
subst 8993 9102 9052 9107 9112
subst 8993 9052 8996 9101 9113
subst 8993 8996 8997 9051 9114
subst 8992 123 17 8707 9115
subst 8990 6853 137 8697 9116
mp 8987 8988 9117
intro 9118
mp 8985 1103 9119
intro 9120
gen 9121
mp 126 1103 9122
intro 9123
dne 9124
mp 8979 1103 9125
intro 9126
gen 9127
mp 141 1103 9128
intro 9129
dne 9130
intro 9131
intro 9132
gen 9133
gen 9134
gen 9135
gen 9136
mp 155 8973 9137
intro 9138
= 8067 17
spec 3005 8 1103
+ 433 18
= 9142 1
= 9142 13
= 1 8598
refl 6717
law 9146
subst 9145 6717 122 1103 9147
subst 2345 122 6717 9148 2347
+ 1 7918
+ 8598 5
= 1 9151
= 9151 1
+ 17 433
+ 9154 5
= 9155 1
+ 5 4935
spec 32 137 8616
+ 17 6853
= 9159 25
spec 6085 1 6086
refl 8068
law 9162
subst 9160 138 4935 9161 9163
+ 9154 1
+ 17 2869
= 9165 9166
spec 8627 137 8628
spec 9167 1 9168
subst 9156 8068 9157 9164 9169
subst 9156 9157 9150 9158 9170
= 9151 13
spec 6085 5 6086
refl 6842
law 9174
subst 9172 6717 7918 9173 9175
subst 9153 8648 9150 9171 9176
subst 9152 6842 9150 9177 9175
+ 137 13
+ 433 6785
= 9180 1
+ 5 8598
= 9182 8
refl 9044
law 9184
subst 9183 6717 7918 9173 9185
spec 6328 1 6329
spec 8072 5 9187
subst 9181 9044 9150 9186 9188
= 9142 2869
refl 8067
law 9191
subst 9190 8 13 6807 9192
subst 9143 9179 9150 9189 9193
subst 9143 9150 6842 9178 9194
subst 9144 6717 122 9149 9195
subst 9143 123 17 8707 9196
mp 9140 9141 9197
intro 9198
mp 3007 1103 9199
intro 9200
gen 9201
mp 126 1103 9202
intro 9203
dne 9204
mp 2961 1103 9205
intro 9206
gen 9207
mp 126 1103 9208
intro 9209
dne 9210
intro 9211
intro 9212
gen 9213
gen 9214
gen 9215
mp 136 9139 9216
intro 9217
= 5885 1
spec 116 0 1103
= 7276 1
subst 9221 5 1 1103 5887
mp 9219 9220 9222
intro 9223
intro 9224
gen 9225
gen 9226
mp 121 9218 9227
intro 9228
spec 110 1 1103
mp 3 9230 4487
intro 9231
gen 9232
mp 113 9229 9233
intro 9234
= 7324 1
spec 105 0 1103
mp 9236 9237 7328
intro 9238
gen 9239
mp 108 9235 9240
intro 9241
* 1 0
= 9243 0
spec 100 0 1103
mul0 1
law 9246
mp 9244 9245 9247
intro 9248
gen 9249
mp 103 9242 9250
intro 9251
spec 95 1 1103
spec 56 1 1103
mp 56 9253 9254
intro 9255
gen 9256
mp 98 9252 9257
intro 9258
spec 90 51 1103
mp 53 9260 7981
intro 9261
gen 9262
mp 93 9259 9263
intro 9264
* 69 203
* 17 231
= 9266 9267
imp 84 9268
all 9269
* 59 0
* 5 9243
= 9271 9272
ind 84
* 69 0
= 9275 1
= 2912 70
= 1 5454
refl 9243
law 9279
subst 9278 9243 0 9247 9280
refl 5454
law 9282
subst 9277 0 9243 9281 9283
= 1 2912
mul0 5
law 9286
subst 9285 5454 0 9287 9283
subst 2339 5454 9272 9284 9288
mul0 59
law 9290
subst 9276 0 9272 9289 9291
mp 9273 9274 9292
* 536 6
= 9294 1
+ 82 69
* 536 5
+ 9297 536
= 9298 1
+ 83 69
* 122 69
+ 9301 536
= 9302 1
+ 59 5
* 17 9304
+ 69 17
* 122 9306
= 9307 316
= 1 7892
mulS 5 1
law 9310
refl 231
law 9312
subst 9309 231 9304 9311 9313
refl 9305
law 9315
subst 9308 9304 231 9314 9316
= 1 9307
* 122 295
+ 9301 316
= 9319 9320
* 137 8
+ 467 469
= 9322 9323
all 9324
spec 74 17 1103
spec 9325 59 9326
spec 9321 5 9327
subst 9318 9305 9300 9328 9316
subst 9303 9305 9267 9317 9329
+ 1 536
= 9298 9331
refl 9296
law 9333
subst 9332 82 83 1103 9334
subst 9299 9300 9267 9330 9335
mulS 69 1
law 9337
subst 9295 9296 9267 9336 9338
intro 9339
gen 9340
mp 9270 9293 9341
gen 9342
gen 9343
mp 87 9265 9344
intro 9345
* 6817 5
= 9347 1
* 1 18
* 5 6817
= 9350 1
+ 1604 64
+ 891 884
= 9353 1
+ 70 64
+ 158 884
= 9356 2846
spec 66 1 1103
spec 65 5 9358
refl 9355
law 9360
subst 9357 64 59 9359 9361
= 9353 7979
spec 65 17 9358
refl 9352
law 9365
subst 9363 1604 70 9364 9366
subst 9354 9355 77 9362 9367
* 5 123
+ 891 59
= 9369 9370
spec 73 17 7988
spec 9371 5 9372
subst 9351 9352 77 9368 9373
* 6817 1
* 1 6817
= 9375 9376
spec 66 18 1103
spec 9377 1 9378
subst 9348 9349 77 9374 9379
gen 9380
gen 9381
gen 9382
mp 81 9346 9383
intro 9384
* 17 8130
+ 69 230
= 9386 9387
imp 72 9388
all 9389
* 5 7324
+ 59 5454
= 9391 9392
ind 72
* 17 5885
= 9395 1
= 69 1
+ 59 0
+ 69 0
= 9399 295
refl 9398
law 9401
subst 9400 0 5454 9288 9402
= 1 9399
add0 59
law 9405
subst 9404 9398 59 9406 9402
subst 9397 9398 9392 9403 9407
= 9395 70
refl 9391
law 9410
subst 9409 7324 1 7328 9411
subst 9396 59 9392 9408 9412
mp 9393 9394 9413
* 122 8145
= 9415 1
* 17 9
* 122 8143
= 9418 1
+ 68 17
* 122 18
+ 9421 122
= 9422 1
+ 71 17
+ 536 158
+ 9425 122
= 9426 1
+ 70 17
+ 69 9428
+ 158 122
+ 536 9430
= 9431 537
mulS 17 1
law 9433
subst 7807 230 9428 9434 7809
refl 9429
law 9436
subst 9432 9428 230 9435 9437
+ 9425 1
+ 536 2846
= 9439 9440
+ 4544 1
+ 594 8
= 9442 9443
all 9444
spec 23 69 1103
spec 9445 70 9446
spec 9441 17 9447
subst 9427 9429 9387 9438 9448
= 9422 6371
refl 9420
law 9451
subst 9450 68 71 1103 9452
subst 9423 9424 9387 9449 9453
mulS 17 8
law 9455
subst 9419 9420 9387 9454 9456
= 9415 316
refl 9386
law 9459
subst 9458 8130 9 8148 9460
subst 9416 9417 9387 9457 9461
intro 9462
gen 9463
mp 9390 9414 9464
gen 9465
gen 9466
mp 75 9385 9467
intro 9468
* 203 5
= 231 9470
imp 65 9471
all 9472
= 9243 48
ind 65
= 5454 1
subst 2831 48 0 2829 2833
subst 9476 0 48 9477 9247
mp 9474 9475 9478
= 7892 1
= 9306 1
+ 64 5
* 6 17
= 1 9483
spec 62 1 1103
spec 61 5 9485
refl 9470
law 9487
subst 9484 9470 9482 9486 9488
= 9306 42
refl 9304
law 9491
subst 9490 59 64 1103 9492
subst 9481 9482 9470 9489 9493
subst 9480 9304 9470 9494 9311
intro 9495
gen 9496
mp 9473 9479 9497
gen 9498
mp 67 9469 9499
intro 9500
* 6 203
+ 231 203
= 9502 9503
imp 61 9504
all 9505
+ 9243 0
= 7573 9507
ind 61
= 7577 1
+ 5454 0
= 1 9511
add0 9243
law 9513
refl 9507
law 9515
subst 9512 9507 9243 9514 9516
subst 2339 9243 9507 9517 9281
subst 9510 0 9507 9518 7581
mp 9508 9509 9519
* 178 6
= 9521 1
+ 4834 178
= 9523 1
+ 60 6
+ 69 5
+ 9526 178
= 9527 1
+ 60 5
s 9529
+ 9526 17
s 9531
= 9532 1
+ 9304 1
s 9534
+ 9306 5
s 9536
= 9537 1
+ 9304 203
+ 9306 6
= 9540 8416
refl 9539
law 9542
subst 9541 9304 231 9314 9543
= 1 9540
addS 9304 1
law 9546
subst 9545 9539 9535 9547 9543
subst 9538 9539 9503 9544 9548
= 9532 203
+ 9526 1
+ 295 5
= 9551 9552
+ 4478 1
+ 537 5
= 9554 9555
all 9556
spec 29 59 1103
spec 9557 1 9558
spec 9553 5 9559
refl 9530
law 9561
subst 9550 9529 9534 9560 9562
subst 9533 9535 9503 9549 9563
addS 60 5
law 9565
subst 9528 9530 9503 9564 9566
= 9523 8420
subst 9568 58 60 1103 7708
subst 9524 9525 9503 9567 9569
mulS 6 1
law 9571
subst 9522 7706 9503 9570 9572
intro 9573
gen 9574
mp 9506 9520 9575
gen 9576
mp 63 9501 9577
intro 9578
* 51 203
= 9580 203
imp 56 9581
all 9582
* 51 0
= 9584 0
ind 56
mul0 51
law 9587
mp 9585 9586 9588
* 51 6
= 9590 1
+ 55 51
* 51 5
+ 9593 51
= 9594 1
+ 55 0
s 9596
+ 9593 0
s 9598
= 9599 1
s 55
s 9593
= 9602 203
refl 9601
law 9604
subst 9603 55 1 1103 9605
= 9599 203
add0 55
law 9608
refl 9597
law 9610
subst 9607 9596 55 9609 9611
subst 9600 9601 203 9606 9612
addS 55 0
law 9614
subst 9595 9597 203 9613 9615
mulS 51 1
law 9617
subst 9591 9592 203 9616 9618
intro 9619
gen 9620
mp 9583 9589 9621
mp 57 9579 9622
intro 9623
= 2071 1
+ 9243 1
+ 5454 5
= 9627 1
= 9627 13
refl 9626
law 9630
subst 9629 9243 0 9247 9631
subst 9628 2 1 4487 9632
mulS 1 0
law 9634
subst 9625 9626 1 9633 9635
gen 9636
mp 54 9624 9637
intro 9638
* 0 203
= 9640 0
imp 49 9641
all 9642
* 0 0
= 9644 0
ind 49
mul0 0
law 9647
mp 9645 9646 9648
* 0 6
= 9650 1
+ 48 0
+ 2830 0
= 9653 1
add0 48
law 9655
subst 9654 48 0 1103 9656
mulS 0 1
law 9658
subst 9651 9652 0 9657 9659
intro 9660
gen 9661
mp 9643 9649 9662
mp 50 9639 9663
intro 9664
= 123 25
imp 9666 7816
= 138 8
imp 9668 4563
all 9669
spec 40 17 1103
spec 9670 5 9671
spec 9667 1 9672
= 145 1
= 6336 1
spec 14 5 7318
subst 9675 13 8 9676 1103
subst 9674 42 8 9677 6374
mp 36 9673 9678
intro 9679
gen 9680
gen 9681
gen 9682
mp 47 9665 9683
intro 9684
+ 17 203
= 9686 8130
imp 9687 37
imp 38 9688
all 9689
= 5885 7324
imp 9691 114
ind 38
subst 9221 7324 1 7328 1103
subst 610 5885 1 9694 8434
intro 9695
mp 9692 9693 9696
= 8497 9
inj 25 8
law 9699
+ 122 6
= 9701 1
subst 9702 8130 9 8148 1103
= 1 9701
addS 17 1
law 9705
refl 9686
law 9707
subst 9704 9686 8497 9706 9708
subst 8500 9686 9 9703 9709
mp 9698 9700 9710
mp 36 1103 9711
intro 9712
intro 9713
gen 9714
mp 9690 9697 9715
gen 9716
gen 9717
mp 41 9685 9718
intro 9719
+ 122 18
= 9721 1
+ 6817 5
= 9723 1
+ 6785 1
+ 6904 1
+ 17 123
= 9726 9727
spec 8627 17 8628
spec 9728 1 9729
= 9723 13
spec 6372 5 6373
refl 19
law 9733
subst 9731 18 6785 9732 9734
subst 9724 9725 31 9730 9735
= 1 9723
+ 6817 1
+ 122 25
= 9738 9739
= 6842 8067
all 9741
spec 23 17 1103
spec 9742 5 9743
spec 9740 1 9744
subst 9737 19 20 9745 9734
subst 9722 19 31 9736 9746
gen 9747
gen 9748
gen 9749
mp 35 9720 9750
intro 9751
+ 17 13
+ 145 17
= 1 9754
spec 9742 1 9743
spec 8626 5 9756
refl 26
law 9758
subst 9755 26 9753 9757 9759
= 9721 123
refl 20
law 9762
subst 9761 8 13 6807 9763
subst 9722 9753 26 9760 9764
subst 9724 20 26 9765 9745
gen 9766
gen 9767
gen 9768
mp 30 9752 9769
intro 9770
+ 18 203
+ 17 8130
= 9772 9773
imp 21 9774
all 9775
+ 8 0
+ 5 7324
= 9777 9778
ind 21
+ 18 0
= 9781 1
= 18 25
= 1 5885
refl 7324
law 9785
subst 9784 7324 1 7328 9786
refl 8
law 9788
subst 9783 1 7324 9787 9789
add0 8
law 9791
subst 9782 8 9778 9790 9792
mp 9779 9780 9793
+ 6817 6
= 9795 1
s 19
s 9723
= 9798 1
s 20
s 9721
= 9801 1
+ 17 9
+ 122 8143
= 9804 123
refl 9803
law 9806
subst 9805 9 8130 8151 9807
= 1 9804
addS 17 8
law 9810
subst 9809 9803 9800 9811 9807
subst 9802 9803 9773 9808 9812
= 9798 203
refl 9797
law 9815
subst 9814 19 20 1103 9816
subst 9799 9800 9773 9813 9817
addS 18 1
law 9819
subst 9796 9797 9773 9818 9820
intro 9821
gen 9822
mp 9776 9794 9823
gen 9824
gen 9825
mp 24 9771 9826
intro 9827
+ 203 5
= 8130 9829
imp 14 9830
all 9831
= 7324 2
ind 14
= 1 6843
refl 2
law 9836
subst 9835 2 1 4487 9837
subst 9219 1 2 9838 7328
mp 9833 9834 9839
s 13
+ 6 17
= 1 9842
spec 11 1 1103
spec 10 5 9844
refl 9829
law 9846
subst 9843 9829 9841 9845 9847
= 8143 203
refl 9
law 9850
subst 9849 8 13 1103 9851
subst 8144 9841 9829 9848 9852
subst 8428 9 9829 9853 8148
intro 9854
gen 9855
mp 9832 9840 9856
gen 9857
mp 16 9828 9858
intro 9859
+ 6 203
s 8130
= 9861 9862
imp 10 9863
all 9864
+ 203 0
= 9866 7325
ind 10
+ 6 0
= 9869 1
subst 8369 1 7324 9787 8391
add0 203
law 9872
subst 9870 203 7325 9871 9873
mp 9867 9868 9874
+ 178 6
= 9876 1
s 7
s 8429
= 9879 1
s 9
s 8143
= 9882 203
refl 9881
law 9884
subst 9883 9 8130 8151 9885
= 9879 203
refl 9878
law 9888
subst 9887 7 9 1103 9889
subst 9880 9881 9862 9886 9890
addS 6 1
law 9892
subst 9877 9878 9862 9891 9893
intro 9894
gen 9895
mp 9865 9875 9896
gen 9897
mp 12 9860 9898
intro 9899
+ 0 203
= 9901 203
imp 3 9902
all 9903
+ 0 0
= 9905 0
ind 3
add0 0
law 9908
mp 9906 9907 9909
+ 0 6
= 9911 1
s 2
s 6843
= 9914 203
refl 9913
law 9916
subst 9915 2 1 1103 9917
addS 0 1
law 9919
subst 9912 9913 203 9918 9920
intro 9921
gen 9922
mp 9904 9910 9923
mp 4 9900 9924"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 10 result6 bodyOk)))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 * n0)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n1 * n1)) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 * n0))) → ((∃ n3 : Nat, ((n2 * n3) = (n1 * n1))) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))) :=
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
