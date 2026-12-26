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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 75 3
= 108 7
imp 109 9
all 110
imp 111 9
+ 14 39
= 13 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 112 118
imp 119 9
= 74 25
imp 121 9
all 122
imp 123 9
* 73 39
s 125
= 24 126
imp 127 9
all 128
imp 129 9
v n5
* 3 126
+ 132 13
= 131 133
imp 134 9
all 135
imp 136 9
imp 137 9
imp 130 138
imp 139 9
s 73
* 141 39
s 142
= 31 143
imp 144 9
all 145
imp 146 9
* 3 143
+ 148 5
= 131 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 147 154
imp 155 9
v n16
s 157
= 24 158
imp 159 9
all 160
imp 161 9
v n9
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
s 131
+ 183 3
v n14
s 185
s 186
* 187 5
s 188
= 184 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 131
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 182 203
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 13 0
= 5 0
imp 215 216
+ 1 3
= 218 32
imp 219 9
all 220
imp 221 9
= 31 39
imp 223 9
all 224
imp 225 9
* 32 13
+ 227 3
v n11
= 228 229
imp 230 9
imp 226 231
imp 232 9
imp 233 9
all 234
imp 235 9
imp 222 236
imp 237 9
imp 217 238
imp 239 9
s 229
s 241
= 242 0
= 3 0
imp 243 244
v n12
s 246
s 247
= 218 248
imp 249 9
all 250
imp 251 9
v n13
s 253
s 254
= 31 255
imp 256 9
all 257
imp 258 9
* 248 5
+ 260 3
* 247 131
+ 13 262
= 261 263
imp 264 9
imp 259 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 252 270
imp 271 9
imp 245 272
imp 273 9
= 31 131
imp 275 9
all 276
imp 277 9
= 32 3
imp 278 279
+ 131 3
= 281 5
imp 282 9
all 283
imp 284 9
= 32 39
imp 285 286
imp 287 9
imp 280 288
imp 289 9
imp 290 9
imp 274 291
imp 292 9
imp 293 9
imp 240 294
imp 295 9
imp 296 9
imp 214 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 156 308
imp 140 309
imp 124 310
all 311
all 312
all 313
imp 314 9
imp 120 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
all 323
all 324
all 325
all 326
= 24 248
imp 328 9
all 329
imp 330 9
s 163
* 5 332
s 333
+ 334 3
= 335 55
imp 336 9
all 337
imp 338 9
+ 60 333
= 39 340
imp 341 9
all 342
imp 343 9
imp 344 9
imp 339 345
imp 346 9
imp 48 347
imp 331 348
all 349
all 350
v n10
s 352
s 353
s 354
* 355 5
s 356
= 74 357
imp 358 9
all 359
imp 360 9
* 3 357
+ 362 32
= 13 363
imp 364 9
all 365
imp 366 9
imp 367 9
imp 361 368
imp 369 9
imp 370 9
imp 351 371
imp 372 9
imp 373 9
imp 22 374
imp 375 9
imp 376 9
all 377
imp 378 9
imp 379 9
all 380
imp 381 9
s 49
+ 383 3
= 384 5
imp 385 9
all 386
imp 387 9
imp 382 388
all 389
+ 39 3
= 391 131
imp 392 9
all 393
imp 394 9
* 1 13
s 396
= 108 397
imp 398 9
all 399
imp 400 9
* 3 397
+ 402 39
= 32 403
imp 404 9
all 405
imp 406 9
imp 407 9
imp 401 408
imp 409 9
v n8
= 74 411
imp 412 9
all 413
imp 414 9
* 73 131
s 416
= 24 417
imp 418 9
all 419
imp 420 9
* 3 417
+ 422 13
= 25 423
imp 424 9
all 425
imp 426 9
imp 427 9
imp 421 428
imp 429 9
* 141 131
s 431
= 31 432
imp 433 9
all 434
imp 435 9
* 3 432
+ 437 5
= 25 438
imp 439 9
all 440
imp 441 9
imp 442 9
imp 436 443
imp 444 9
v n17
s 446
= 24 447
imp 448 9
all 449
imp 450 9
imp 451 179
all 452
all 453
v n15
s 455
s 456
* 457 5
s 458
= 184 459
imp 460 9
all 461
imp 462 9
* 3 459
+ 464 131
= 13 465
imp 466 9
all 467
imp 468 9
imp 469 9
imp 463 470
imp 471 9
imp 472 9
imp 454 473
imp 474 9
imp 475 9
imp 22 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
= 228 246
imp 485 9
imp 226 486
imp 487 9
imp 488 9
all 489
imp 490 9
imp 222 491
imp 492 9
imp 217 493
imp 494 9
= 248 0
imp 496 244
= 218 255
imp 498 9
all 499
imp 500 9
= 31 187
imp 502 9
all 503
imp 504 9
* 255 5
+ 506 3
* 254 131
+ 13 508
= 507 509
imp 510 9
imp 505 511
imp 512 9
imp 513 9
all 514
imp 515 9
imp 501 516
imp 517 9
imp 497 518
imp 519 9
imp 520 291
imp 521 9
imp 522 9
imp 495 523
imp 524 9
imp 525 9
imp 484 526
imp 527 9
imp 528 9
all 529
imp 530 9
imp 531 9
all 532
imp 533 9
imp 534 9
all 535
imp 536 9
imp 445 537
imp 430 538
imp 415 539
all 540
all 541
all 542
* 183 13
s 544
= 31 545
imp 546 9
all 547
imp 548 9
* 3 545
+ 550 5
= 32 551
imp 552 9
all 553
imp 554 9
imp 555 9
imp 549 556
imp 557 9
* 5 25
s 559
+ 560 3
= 561 55
imp 562 9
all 563
imp 564 9
+ 60 559
= 39 566
imp 567 9
all 568
imp 569 9
imp 570 9
imp 565 571
imp 572 9
imp 48 573
imp 331 574
all 575
all 576
imp 577 371
imp 578 9
imp 579 9
imp 22 580
imp 581 9
imp 582 9
all 583
imp 584 9
imp 585 9
all 586
imp 587 9
+ 5 3
= 589 49
imp 590 9
all 591
imp 592 9
imp 588 593
all 594
s 25
* 5 596
s 597
+ 598 3
= 599 55
imp 600 9
all 601
imp 602 9
+ 60 597
= 39 604
imp 605 9
all 606
imp 607 9
imp 608 9
imp 603 609
imp 610 9
imp 48 611
imp 331 612
all 613
all 614
imp 615 371
imp 616 9
imp 617 9
imp 22 618
imp 619 9
imp 620 9
all 621
imp 622 9
imp 623 9
all 624
imp 625 9
imp 626 388
all 627
imp 628 9
imp 595 629
imp 630 9
imp 558 631
imp 543 632
imp 410 633
imp 395 634
imp 390 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
s 383
= 24 644
imp 645 9
all 646
imp 647 9
imp 648 612
all 649
all 650
s 183
s 652
* 653 5
s 654
= 74 655
imp 656 9
all 657
imp 658 9
* 3 655
+ 660 32
= 13 661
imp 662 9
all 663
imp 664 9
imp 665 9
imp 659 666
imp 667 9
imp 668 9
imp 651 669
imp 670 9
imp 671 9
imp 22 672
imp 673 9
imp 674 9
all 675
imp 676 9
imp 677 9
all 678
imp 679 9
= 24 5
imp 681 9
all 682
imp 683 9
imp 680 684
all 685
all 686
all 687
= 184 39
imp 689 9
all 690
imp 691 9
= 24 383
imp 693 9
all 694
imp 695 9
imp 696 179
all 697
all 698
* 652 5
s 700
= 108 701
imp 702 9
all 703
imp 704 9
* 3 701
+ 706 39
= 13 707
imp 708 9
all 709
imp 710 9
imp 711 9
imp 705 712
imp 713 9
imp 714 9
imp 699 715
imp 716 9
imp 717 9
imp 22 718
imp 719 9
imp 720 9
all 721
imp 722 9
imp 723 9
all 724
imp 725 9
* 5 411
s 727
+ 728 3
= 729 55
imp 730 9
all 731
imp 732 9
+ 60 727
= 39 734
imp 735 9
all 736
imp 737 9
imp 738 9
imp 733 739
imp 740 9
imp 48 741
imp 696 742
all 743
all 744
= 74 701
imp 746 9
all 747
imp 748 9
+ 706 32
= 13 750
imp 751 9
all 752
imp 753 9
imp 754 9
imp 749 755
imp 756 9
imp 757 9
imp 745 758
imp 759 9
imp 760 9
imp 22 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
all 767
imp 768 9
imp 769 684
imp 726 770
imp 692 771
all 772
all 773
all 774
all 775
all 776
= 218 131
imp 778 9
all 779
imp 780 9
= 24 229
imp 782 9
all 783
imp 784 9
imp 785 179
all 786
all 787
+ 596 3
* 332 5
s 790
= 789 791
imp 792 9
all 793
imp 794 9
* 3 791
+ 796 25
= 13 797
imp 798 9
all 799
imp 800 9
imp 801 9
imp 795 802
imp 803 9
imp 804 9
imp 788 805
imp 806 9
imp 807 9
imp 22 808
imp 809 9
imp 810 9
all 811
imp 812 9
imp 813 9
all 814
imp 815 9
= 32 0
imp 817 215
= 218 39
imp 819 9
all 820
imp 821 9
* 39 32
+ 823 3
= 824 25
imp 825 9
imp 278 826
imp 827 9
imp 828 9
all 829
imp 830 9
imp 822 831
imp 832 9
imp 818 833
imp 834 9
= 596 0
imp 836 216
= 218 383
imp 838 9
all 839
imp 840 9
s 411
= 31 842
imp 843 9
all 844
imp 845 9
* 383 13
+ 847 3
* 49 131
+ 32 849
= 848 850
imp 851 9
imp 846 852
imp 853 9
imp 854 9
all 855
imp 856 9
imp 841 857
imp 858 9
imp 837 859
imp 860 9
= 24 241
imp 862 9
all 863
imp 864 9
imp 865 612
all 866
all 867
s 332
* 869 5
s 870
= 74 871
imp 872 9
all 873
imp 874 9
* 3 871
+ 876 32
= 13 877
imp 878 9
all 879
imp 880 9
imp 881 9
imp 875 882
imp 883 9
imp 884 9
imp 868 885
imp 886 9
imp 887 9
imp 22 888
imp 889 9
imp 890 9
all 891
imp 892 9
imp 893 9
all 894
imp 895 9
= 789 5
imp 897 9
all 898
imp 899 9
imp 896 900
imp 861 901
imp 835 902
imp 816 903
imp 781 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
imp 912 9
imp 777 913
imp 914 9
imp 915 9
imp 688 916
imp 917 9
imp 918 9
imp 643 919
imp 920 9
imp 921 9
imp 327 922
imp 923 9
imp 924 9
imp 107 925
imp 926 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 127
imp 911 89
all 912
imp 913 89
+ 406 1
= 915 127
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 550 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 191
imp 298 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
v n11
s 942
= 169 943
imp 944 89
all 945
imp 946 89
* 5 780
s 948
+ 949 1
= 950 258
imp 951 89
all 952
imp 953 89
+ 263 948
= 127 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 251 962
imp 947 963
all 964
all 965
+ 620 1
s 780
s 968
* 969 5
s 970
= 967 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 252
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 966 985
imp 986 89
imp 987 89
imp 232 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 915 569
imp 997 89
imp 914 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 550 1003
imp 1004 89
imp 910 1005
imp 1006 89
s 846
= 1008 0
imp 1009 191
s 576
s 1011
= 289 1012
imp 1013 89
all 1014
imp 1015 89
s 747
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1012 5
+ 1023 1
* 1011 252
+ 17 1025
= 1024 1026
imp 1027 89
imp 1022 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1016 1033
imp 1034 89
imp 1010 1035
imp 1036 89
= 7 252
imp 1038 89
all 1039
imp 1040 89
= 112 1
imp 1041 1042
+ 252 1
= 1044 5
imp 1045 89
all 1046
imp 1047 89
= 112 127
imp 1048 1049
imp 1050 89
imp 1043 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 1007 1057
imp 1058 89
imp 1059 89
imp 996 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
all 1074
all 1075
all 1076
= 619 219
imp 1078 89
all 1079
imp 1080 89
+ 224 127
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
= 722 569
imp 1090 89
all 1091
imp 1092 89
s 356
* 1094 127
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 252 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
v n16
s 1110
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 963
all 1116
all 1117
v n14
s 1119
s 1120
* 1121 5
s 1122
= 967 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 252
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
imp 1136 89
imp 1118 1137
imp 1138 89
imp 1139 89
imp 232 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
= 915 942
imp 1149 89
imp 914 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 550 1155
imp 1156 89
imp 910 1157
imp 1158 89
s 943
= 1160 0
imp 1161 191
v n12
s 1163
s 1164
= 289 1165
imp 1166 89
all 1167
imp 1168 89
v n13
s 1170
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1165 5
+ 1177 1
* 1164 252
+ 17 1179
= 1178 1180
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1169 1187
imp 1188 89
imp 1162 1189
imp 1190 89
imp 1191 1054
imp 1192 89
imp 1193 89
imp 1159 1194
imp 1195 89
imp 1196 89
imp 1148 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1109 1208
imp 526 1209
imp 1093 1210
all 1211
all 1212
all 1213
imp 1214 89
imp 1089 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
all 1223
all 1224
all 1225
all 1226
imp 186 89
imp 1228 204
all 1229
all 1230
= 722 859
imp 1232 89
all 1233
imp 1234 89
+ 864 112
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 1243 89
imp 853 1244
imp 1245 89
imp 1246 89
imp 232 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
= 169 576
imp 1256 89
all 1257
imp 1258 89
* 5 747
s 1260
+ 1261 1
= 1262 258
imp 1263 89
all 1264
imp 1265 89
+ 263 1260
= 127 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 251 1274
imp 1259 1275
all 1276
all 1277
* 620 5
s 1279
= 722 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 112
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1278 1294
imp 1295 89
imp 1296 89
imp 232 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
* 1 112
= 5 1306
imp 1307 89
imp 1305 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1255 1313
all 1314
all 1315
all 1316
* 5 569
s 1318
+ 1319 1
= 1320 258
imp 1321 89
all 1322
imp 1323 89
+ 263 1318
= 127 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 251 1332
imp 236 1333
all 1334
all 1335
= 722 219
imp 1337 89
all 1338
imp 1339 89
+ 224 112
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
imp 1351 89
imp 232 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
= 1 51
imp 1360 1361
all 1362
all 1363
= 619 1280
imp 1365 89
all 1366
imp 1367 89
+ 1285 127
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1376 89
imp 1278 1377
imp 1378 89
imp 1379 89
imp 232 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1305 104
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
= 1 112
imp 908 1395
+ 311 5
= 1397 127
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 480 1402
imp 1403 89
imp 550 1404
imp 1405 89
imp 1396 1406
imp 1407 89
imp 898 1408
all 1409
all 1410
all 1411
all 1412
= 1 17
imp 909 1414
+ 70 5
= 1416 112
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 436 1421
imp 1422 89
imp 298 1423
imp 1424 89
imp 1415 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
all 1430
all 1431
= 722 252
imp 1433 89
all 1434
imp 1435 89
* 127 112
+ 1437 17
= 1438 252
imp 1439 89
imp 1436 1440
imp 1441 89
* 127 5
+ 1443 1
= 1444 252
imp 1445 89
imp 1041 1446
imp 1447 89
= 112 5
= 17 1
imp 1450 89
imp 1449 1451
imp 1452 89
imp 1448 1453
imp 1442 1454
all 1455
all 1456
all 1457
all 1458
all 1459
all 1460
imp 1408 898
imp 926 1462
imp 550 1463
all 1464
all 1465
all 1466
all 1467
imp 1408 895
imp 926 1469
all 1470
all 1471
all 1472
all 1473
all 896
imp 1475 89
imp 936 1476
all 1477
all 1478
all 1479
= 619 112
imp 1481 89
all 1482
imp 1483 89
s 133
+ 1485 1
= 1486 135
imp 1487 89
all 1488
imp 1489 89
imp 108 1490
imp 1484 1491
all 1492
all 1493
all 1494
all 1495
* 17 6
= 722 1497
imp 1498 89
all 1499
imp 1500 89
imp 936 1501
imp 298 1502
all 1503
all 1504
all 1505
+ 148 1
= 1507 127
imp 1508 89
all 1509
imp 1510 89
imp 204 1511
imp 1511 204
imp 1513 89
imp 1512 1514
imp 1515 89
imp 926 1516
imp 550 1517
all 1518
all 1519
all 1520
all 1521
v n10
s 1523
= 169 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 1275
all 1529
all 1530
* 1018 5
s 1532
= 967 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 252
= 17 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1546 89
imp 1531 1547
imp 1548 89
imp 1549 89
imp 232 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
= 915 252
imp 1559 89
imp 914 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 550 1565
imp 1566 89
imp 910 1567
imp 1568 89
s 620
= 1570 0
imp 1571 191
= 289 1008
imp 1573 89
all 1574
imp 1575 89
= 7 1012
imp 1577 89
all 1578
imp 1579 89
* 1008 5
+ 1581 1
* 846 127
+ 17 1583
= 1582 1584
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1576 1591
imp 1592 89
imp 1572 1593
imp 1594 89
= 169 1160
imp 1596 89
all 1597
imp 1598 89
imp 1599 963
all 1600
all 1601
s 969
* 1603 5
s 1604
= 722 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 112
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1602 1619
imp 1620 89
imp 1621 89
imp 232 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 8 569
imp 1631 89
all 1632
imp 1633 89
imp 1630 1634
all 1635
imp 692 1636
imp 1595 1637
imp 1569 1638
imp 1558 1639
all 1640
all 1641
all 1642
all 1643
all 1644
all 1645
* 5 0
s 1647
+ 1648 1
= 1649 258
imp 1650 89
all 1651
imp 1652 89
+ 263 1647
= 127 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 251 1661
imp 850 1662
all 1663
all 1664
imp 1665 1244
imp 1666 89
imp 1667 89
imp 232 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 191
all 1677
all 1678
* 5 51
s 1680
+ 1681 1
= 1682 258
imp 1683 89
all 1684
imp 1685 89
+ 263 1680
= 127 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 251 1694
imp 568 1695
all 1696
all 1697
* 356 5
s 1699
= 217 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 51
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1698 1714
imp 1715 89
imp 1716 89
imp 232 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
all 1725
imp 1259 963
all 1727
all 1728
imp 1729 1377
imp 1730 89
imp 1731 89
imp 232 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1305 108
imp 1740 1741
all 1742
all 1743
all 1744
imp 108 1745
all 1746
all 1747
s 146
+ 1749 1
= 1750 148
imp 1751 89
all 1752
imp 1753 89
imp 108 1754
imp 298 1755
imp 1484 1756
all 1757
all 1758
all 1759
all 1760
imp 845 302
all 1762
all 1763
imp 302 1764
all 1765
= 967 127
imp 1767 89
all 1768
imp 1769 89
= 169 1011
imp 1771 89
all 1772
imp 1773 89
imp 1774 963
all 1775
all 1776
* 1570 5
s 1778
= 619 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 127
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
imp 1777 1793
imp 1794 89
imp 1795 89
imp 232 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1774 1275
all 1805
all 1806
= 722 1779
imp 1808 89
all 1809
imp 1810 89
+ 1784 112
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1807 1820
imp 1821 89
imp 1822 89
imp 232 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 186
imp 1804 1832
imp 1770 1833
all 1834
all 1835
all 1836
all 1837
all 1838
= 169 968
imp 1840 89
all 1841
imp 1842 89
imp 1843 830
all 1844
all 1845
s 1023
= 619 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 127
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1846 1861
imp 1862 89
imp 1863 89
imp 232 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 5 1011
s 1873
+ 1874 1
= 1875 258
imp 1876 89
all 1877
imp 1878 89
+ 263 1873
= 127 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 251 1887
imp 1843 1888
all 1889
all 1890
= 722 1847
imp 1892 89
all 1893
imp 1894 89
+ 1852 112
= 17 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 1903 89
imp 1891 1904
imp 1905 89
imp 1906 89
imp 232 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 25 127
imp 1916 89
all 1917
imp 1918 89
= 619 5
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1919 1924
imp 1925 89
imp 1926 89
imp 1915 1927
imp 1928 89
imp 1929 89
imp 1872 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
all 1941
all 1942
= 169 51
imp 1944 89
all 1945
imp 1946 89
imp 1947 272
all 1948
all 1949
* 216 5
s 1951
= 722 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 112
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1950 1966
imp 1967 89
imp 1968 89
imp 232 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
all 1977
* 216 17
* 1979 5
+ 1980 1
* 17 17
+ 1982 397
= 1981 1983
imp 1984 89
all 1985
imp 1986 89
all 1987
all 1988
* 440 5
+ 1990 1
* 112 127
* 1992 5
+ 17 1993
= 1991 1994
imp 1995 89
all 1996
imp 1997 89
imp 1305 1998
imp 1804 1999
all 2000
all 2001
all 2002
all 2003
all 2004
= 289 252
imp 2006 89
all 2007
imp 2008 89
= 169 942
imp 2010 89
all 2011
imp 2012 89
imp 2013 963
all 2014
all 2015
+ 846 1
* 968 5
s 2018
= 2017 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 569
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
imp 2032 89
imp 2016 2033
imp 2034 89
imp 2035 89
imp 232 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 112 0
imp 2045 908
+ 1437 1
= 2047 569
imp 2048 89
imp 1041 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 417 2054
imp 2055 89
imp 2046 2056
imp 2057 89
= 846 0
imp 2059 909
= 289 1011
imp 2061 89
all 2062
imp 2063 89
= 7 1017
imp 2065 89
all 2066
imp 2067 89
* 1011 17
+ 2069 1
* 576 252
+ 112 2071
= 2070 2072
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2064 2079
imp 2080 89
imp 2060 2081
imp 2082 89
* 5 846
s 2084
+ 2085 1
= 2086 258
imp 2087 89
all 2088
imp 2089 89
+ 263 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 251 2098
imp 947 2099
all 2100
all 2101
= 722 971
imp 2103 89
all 2104
imp 2105 89
+ 976 112
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 2102 2115
imp 2116 89
imp 2117 89
imp 232 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
= 2017 5
imp 2127 89
all 2128
imp 2129 89
imp 2126 2130
imp 2083 2131
imp 2058 2132
imp 2044 2133
imp 2009 2134
all 2135
all 2136
all 2137
all 2138
all 2139
all 2140
all 2141
imp 1599 1888
all 2143
all 2144
imp 2145 1619
imp 2146 89
imp 2147 89
imp 232 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 2130
all 2157
imp 1599 830
all 2159
all 2160
imp 2161 1619
imp 2162 89
imp 2163 89
imp 232 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1634
all 2173
imp 2174 89
+ 17 112
+ 2176 1
= 2177 127
imp 2178 89
all 2179
imp 2180 89
imp 2175 2181
= 169 1171
imp 2183 89
all 2184
imp 2185 89
imp 2186 963
all 2187
all 2188
* 1160 5
s 2190
= 967 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 252
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2189 2205
imp 2206 89
imp 2207 89
imp 232 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
= 915 747
imp 2217 89
imp 914 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 550 2223
imp 2224 89
imp 910 2225
imp 2226 89
= 1018 0
imp 2228 191
= 289 969
imp 2230 89
all 2231
imp 2232 89
s 1524
= 7 2234
imp 2235 89
all 2236
imp 2237 89
+ 970 1
* 968 252
+ 17 2240
= 2239 2241
imp 2242 89
imp 2238 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2233 2248
imp 2249 89
imp 2229 2250
imp 2251 89
imp 2252 1054
imp 2253 89
imp 2254 89
imp 2227 2255
imp 2256 89
imp 2257 89
imp 2216 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1599 2099
all 2270
all 2271
imp 2272 1619
imp 2273 89
imp 2274 89
imp 232 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 2130
all 2284
imp 1599 1333
all 2286
all 2287
imp 2288 1619
imp 2289 89
imp 2290 89
imp 232 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 1634
all 2300
imp 2301 89
+ 5 356
+ 2303 1
= 2304 127
imp 2305 89
all 2306
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2285 2310
imp 2311 89
imp 2269 2312
imp 2182 2313
imp 2158 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
* 5 1017
s 2322
+ 2323 1
= 2324 258
imp 2325 89
all 2326
imp 2327 89
+ 263 2322
= 127 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 251 2336
imp 1599 2337
all 2338
all 2339
imp 2340 1619
imp 2341 89
imp 2342 89
imp 232 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 2130
all 2352
= 113 127
imp 2354 89
all 2355
imp 2356 89
= 722 576
imp 2358 89
all 2359
imp 2360 89
imp 2361 1210
all 2362
all 2363
all 2364
= 25 569
imp 2366 89
all 2367
imp 2368 89
= 169 1172
imp 2370 89
all 2371
imp 2372 89
imp 2373 2099
all 2374
all 2375
s 1160
* 2377 5
s 2378
= 722 2379
imp 2380 89
all 2381
imp 2382 89
* 1 2379
+ 2384 112
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 2376 2393
imp 2394 89
imp 2395 89
imp 232 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
+ 1017 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2404 2409
all 2410
imp 2373 1333
all 2412
all 2413
imp 2414 2393
imp 2415 89
imp 2416 89
imp 232 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 8 747
imp 2426 89
all 2427
imp 2428 89
imp 2425 2429
all 2430
imp 2431 89
+ 5 17
+ 2433 1
= 2434 569
imp 2435 89
all 2436
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2411 2440
imp 2441 89
imp 251 2442
imp 2369 2443
all 2444
all 2445
imp 2365 2446
imp 1348 2447
imp 2357 2448
imp 2353 2449
all 2450
all 2451
all 2452
all 2453
all 2454
all 2455
= 8 0
imp 2457 89
all 2458
imp 2459 89
imp 2460 191
all 2461
= 169 1165
imp 2463 89
all 2464
imp 2465 89
* 5 968
s 2467
+ 2468 1
= 2469 258
imp 2470 89
all 2471
imp 2472 89
+ 263 2467
= 127 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 251 2481
imp 2466 2482
all 2483
all 2484
s 2234
* 2486 5
s 2487
= 722 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 112
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2485 2502
imp 2503 89
imp 2504 89
imp 232 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
+ 1011 1
= 2514 5
imp 2515 89
all 2516
imp 2517 89
imp 2513 2518
all 2519
= 128 252
imp 2521 89
all 2522
imp 2523 89
* 51 17
s 2525
= 619 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 127
= 112 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
= 722 747
imp 2540 89
all 2541
imp 2542 89
= 169 441
imp 2544 89
all 2545
imp 2546 89
* 1 441
+ 2548 17
= 569 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
* 1094 252
s 2557
= 7 2558
imp 2559 89
all 2560
imp 2561 89
* 1 2558
+ 2563 5
= 569 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2562 2569
imp 2570 89
v n17
s 2572
= 169 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 963
all 2578
all 2579
v n15
s 2581
s 2582
* 2583 5
s 2584
= 967 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 252
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2598 89
imp 2580 2599
imp 2600 89
imp 2601 89
imp 232 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 915 1163
imp 2611 89
imp 914 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 550 2617
imp 2618 89
imp 910 2619
imp 2620 89
= 1165 0
imp 2622 191
= 289 1172
imp 2624 89
all 2625
imp 2626 89
= 7 1121
imp 2628 89
all 2629
imp 2630 89
* 1172 5
+ 2632 1
* 1171 252
+ 17 2634
= 2633 2635
imp 2636 89
imp 2631 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2627 2642
imp 2643 89
imp 2623 2644
imp 2645 89
imp 2646 1054
imp 2647 89
imp 2648 89
imp 2621 2649
imp 2650 89
imp 2651 89
imp 2610 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2571 2663
imp 2556 2664
imp 2543 2665
all 2666
all 2667
all 2668
* 620 17
s 2670
= 7 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 5
= 112 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2466 1333
all 2685
all 2686
imp 2687 2502
imp 2688 89
imp 2689 89
imp 232 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
= 8 576
imp 2699 89
all 2700
imp 2701 89
imp 2698 2702
all 2703
imp 2466 2099
all 2705
all 2706
imp 2707 2502
imp 2708 89
imp 2709 89
imp 232 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 2518
all 2719
imp 2720 89
imp 2704 2721
imp 2722 89
imp 2684 2723
imp 2669 2724
imp 2539 2725
imp 2524 2726
imp 2520 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
all 2734
= 70 5
imp 2736 89
all 2737
imp 2738 89
imp 192 108
imp 2739 2740
all 2741
all 2742
imp 740 963
all 2744
all 2745
imp 2746 834
imp 2747 89
imp 2748 89
imp 232 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
+ 747 569
= 169 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 963
all 2763
all 2764
* 252 112
s 2766
+ 2767 1
+ 569 127
s 2769
* 2770 5
s 2771
= 2768 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 2766
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2765 2786
imp 2787 89
imp 2788 89
imp 232 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2757 2797
all 2798
all 2799
imp 845 2800
all 2801
all 2802
all 2803
= 169 747
imp 2805 89
all 2806
imp 2807 89
imp 2808 963
all 2809
all 2810
* 846 5
s 2812
= 619 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 127
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2811 2827
imp 2828 89
imp 2829 89
imp 232 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 1729 1294
imp 2839 89
imp 2840 89
imp 232 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 2739
imp 2838 2850
imp 132 2851
all 2852
all 2853
all 2854
all 2855
all 2856
imp 2849 108
imp 2838 2858
imp 132 2859
imp 2009 2860
all 2861
all 2862
all 2863
all 2864
all 2865
= 169 1012
imp 2867 89
all 2868
imp 2869 89
imp 2870 2099
all 2871
all 2872
s 1570
* 2874 5
s 2875
= 722 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 112
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 232 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 186
all 2902
all 2903
all 2904
imp 2142 89
imp 1839 2906
imp 2907 89
imp 2908 89
imp 2905 2909
imp 2910 89
imp 2911 89
imp 2735 2912
imp 2913 89
imp 2914 89
imp 1227 2915
imp 2916 89
hyp
mp 893 2918 2918
mp 1227 2918 2918
mp 2735 2918 2918
mp 2905 2918 2918
mp 1839 2918 2918
mp 2142 2923 2918
intro 2924
mp 2908 2922 2925
intro 2926
mp 2911 2921 2927
intro 2928
mp 2914 2920 2929
intro 2930
mp 2917 2919 2931
intro 2932
intro 2933
= 169 168
imp 2935 89
all 2936
imp 2937 89
= 722 356
imp 2939 89
all 2940
imp 2941 89
= 722 5
imp 2943 89
all 2944
imp 2945 89
imp 2946 2946
imp 2942 2947
= 619 17
imp 2949 89
all 2950
imp 2951 89
imp 108 1923
imp 2952 2953
all 2954
spec 125 6 2918
spec 2955 6 2956
spec 2948 1 2957
spec 92 6 2918
mp 2938 2958 2959
imp 1947 2099
all 2961
all 2962
+ 857 1
= 2964 1952
imp 2965 89
all 2966
imp 2967 89
+ 1957 618
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2963 2977
imp 2978 89
imp 2979 89
imp 232 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
= 289 1094
imp 2989 89
all 2990
imp 2991 89
= 289 168
imp 2993 89
all 2994
imp 2995 89
= 289 356
imp 2997 89
all 2998
imp 2999 89
= 289 857
imp 3001 89
all 3002
imp 3003 89
imp 1947 1888
all 3005
all 3006
+ 1570 1
= 3008 1952
imp 3009 89
all 3010
imp 3011 89
+ 1957 620
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 3007 3021
imp 3022 89
imp 3023 89
imp 232 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
= 169 1018
imp 3033 89
all 3034
imp 3035 89
imp 3036 1888
all 3037
all 3038
s 1008
* 3040 5
s 3041
= 722 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 112
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
imp 3055 89
imp 3039 3056
imp 3057 89
imp 3058 89
imp 232 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 2946
imp 3032 3068
imp 3004 3069
imp 3000 3070
= 289 618
imp 3072 89
all 3073
imp 3074 89
= 289 1570
imp 3076 89
all 3077
imp 3078 89
imp 1947 2337
all 3080
all 3081
= 619 1952
imp 3083 89
all 3084
imp 3085 89
+ 1957 127
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 3082 3095
imp 3096 89
imp 3097 89
imp 232 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
= 169 969
imp 3107 89
all 3108
imp 3109 89
imp 3110 2337
all 3111
all 3112
s 1012
* 3114 5
s 3115
= 722 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 112
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3113 3130
imp 3131 89
imp 3132 89
imp 232 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 108
imp 3106 3142
imp 3079 3143
imp 3075 3144
all 3145
= 289 620
imp 3147 89
all 3148
imp 3149 89
imp 1947 2482
all 3151
all 3152
imp 3153 3095
imp 3154 89
imp 3155 89
imp 232 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 1259 2482
all 3165
all 3166
imp 3167 1294
imp 3168 89
imp 3169 89
imp 232 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 108
imp 3164 3179
imp 550 3180
imp 3150 3181
all 3182
all 3183
= 289 846
imp 3185 89
all 3186
imp 3187 89
* 5 1524
s 3189
+ 3190 1
= 3191 258
imp 3192 89
all 3193
imp 3194 89
+ 263 3189
= 127 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 251 3203
imp 2808 3204
all 3205
all 3206
imp 3207 2827
imp 3208 89
imp 3209 89
imp 232 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 1259 3204
all 3219
all 3220
imp 3221 1294
imp 3222 89
imp 3223 89
imp 232 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 108
imp 3218 3233
imp 132 3234
imp 3188 3235
all 3236
all 3237
all 3238
spec 2865 6 2918
spec 3239 51 3240
spec 3184 256 3241
spec 3146 6 3242
spec 3071 1 3243
spec 293 5 2918
mp 2996 3244 3245
= 2 356
imp 3247 89
all 3248
imp 3249 89
imp 97 293
spec 175 0 2918
spec 3251 168 3252
spec 97 168 2918
mp 3250 3253 3254
mp 2992 3246 3255
spec 1977 6 2918
mp 2988 3256 3257
mp 2901 3258 2918
mp 186 2960 3259
intro 3260
gen 3261
gen 3262
gen 3263
mp 2905 2934 3264
intro 3265
= 311 5
imp 3267 89
all 3268
imp 3269 89
imp 192 121
imp 3270 3271
spec 2742 5 2918
spec 3272 1 3273
= 1044 127
imp 3275 89
all 3276
imp 3277 89
= 169 780
imp 3279 89
all 3280
imp 3281 89
* 5 1523
s 3283
+ 3284 1
= 3285 258
imp 3286 89
all 3287
imp 3288 89
+ 263 3283
= 127 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 251 3297
imp 3282 3298
all 3299
all 3300
* 1011 5
s 3302
= 967 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 252
= 17 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
imp 3316 89
imp 3301 3317
imp 3318 89
imp 3319 89
imp 232 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 2808 3298
all 3329
all 3330
= 722 2813
imp 3332 89
all 3333
imp 3334 89
+ 2818 112
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 3331 3344
imp 3345 89
imp 3346 89
imp 232 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 3270
imp 3328 3356
imp 3278 3357
+ 569 1
= 3359 252
imp 3360 89
all 3361
imp 3362 89
= 169 1523
imp 3364 89
all 3365
imp 3366 89
* 5 942
s 3368
+ 3369 1
= 3370 258
imp 3371 89
all 3372
imp 3373 89
+ 263 3368
= 127 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 251 3382
imp 3367 3383
all 3384
all 3385
* 1017 5
s 3387
= 619 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 127
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
imp 3401 89
imp 3386 3402
imp 3403 89
imp 3404 89
imp 232 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3282 3383
all 3414
all 3415
= 722 3303
imp 3417 89
all 3418
imp 3419 89
+ 3308 112
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 3416 3429
imp 3430 89
imp 3431 89
imp 232 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 2739
imp 3413 3441
imp 3363 3442
all 3443
+ 576 1
= 3445 112
imp 3446 89
all 3447
imp 3448 89
* 5 1163
s 3450
+ 3451 1
= 3452 258
imp 3453 89
all 3454
imp 3455 89
+ 263 3450
= 127 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 251 3464
imp 2013 3465
all 3466
all 3467
= 619 2019
imp 3469 89
all 3470
imp 3471 89
+ 2024 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 3468 3481
imp 3482 89
imp 3483 89
imp 232 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 1259 3465
all 3493
all 3494
imp 3495 1294
imp 3496 89
imp 3497 89
imp 232 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 2739
imp 3492 3507
imp 3449 3508
all 3509
all 3510
* 5 1170
s 3512
+ 3513 1
= 3514 258
imp 3515 89
all 3516
imp 3517 89
+ 263 3512
= 127 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 251 3526
imp 2808 3527
all 3528
all 3529
imp 3530 2827
imp 3531 89
imp 3532 89
imp 232 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 1259 3527
all 3542
all 3543
imp 3544 1294
imp 3545 89
imp 3546 89
imp 232 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 2739
imp 3541 3556
imp 132 3557
all 3558
all 3559
all 3560
spec 2856 127 2918
spec 3561 112 3562
spec 3511 17 3563
spec 3444 5 3564
spec 3358 1 3565
mp 132 3566 2918
mp 2838 3567 2918
mp 2849 3568 2918
mp 2739 3274 3569
= 0 1
imp 3571 89
imp 302 3572
spec 189 0 2918
spec 3573 1 3574
imp 3355 302
imp 740 3383
all 3577
all 3578
imp 3579 834
imp 3580 89
imp 3581 89
imp 232 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 302
all 3591
spec 1765 127 2918
mp 2009 3593 2918
spec 3592 17 3594
spec 3576 1 3595
mp 2849 3596 2918
mp 302 3575 3597
= 1 5
refl 1
law 3600
subst 3599 1 0 2918 3601
mp 3571 3598 3602
intro 3603
mp 192 3570 3604
intro 3605
intro 3606
intro 3607
intro 3608
gen 3609
gen 3610
gen 3611
gen 3612
gen 3613
mp 2866 3266 3614
intro 3615
imp 3590 89
all 3617
imp 740 3465
all 3619
all 3620
imp 3621 834
imp 3622 89
imp 3623 89
imp 232 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
spec 892 252 2918
spec 3635 1 3636
* 127 1
= 3638 112
imp 3639 89
all 3640
imp 3641 89
* 252 1
= 3643 5
imp 3644 89
all 3645
imp 3646 89
imp 3416 3317
imp 3648 89
imp 3649 89
imp 232 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
* 569 112
s 3659
+ 3660 1
= 3661 3303
imp 3662 89
all 3663
imp 3664 89
+ 3308 3659
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 89
imp 3416 3674
imp 3675 89
imp 3676 89
imp 232 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3367 3465
all 3686
all 3687
* 576 127
s 3689
+ 3690 1
= 3691 3388
imp 3692 89
all 3693
imp 3694 89
+ 3393 3689
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
imp 3703 89
imp 3688 3704
imp 3705 89
imp 3706 89
imp 232 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
= 722 3388
imp 3716 89
all 3717
imp 3718 89
+ 3393 112
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 3688 3728
imp 3729 89
imp 3730 89
imp 232 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
= 1443 1
imp 3739 3740
imp 3715 3741
imp 2013 3527
all 3743
all 3744
imp 3745 3481
imp 3746 89
imp 3747 89
imp 232 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
= 722 2019
imp 3757 89
all 3758
imp 3759 89
+ 2024 112
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 89
imp 3745 3769
imp 3770 89
imp 3771 89
imp 232 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 104
imp 3756 3781
all 3782
* 5 1119
s 3784
+ 3785 1
= 3786 258
imp 3787 89
all 3788
imp 3789 89
+ 263 3784
= 127 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 251 3798
imp 1259 3799
all 3800
all 3801
imp 3802 1377
imp 3803 89
imp 3804 89
imp 232 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3802 1294
imp 3814 89
imp 3815 89
imp 232 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 104
imp 3813 3825
all 3826
all 3827
spec 1393 569 2918
spec 3828 127 3829
spec 3783 311 3830
spec 3742 17 3831
imp 568 3465
all 3833
all 3834
= 3691 1700
imp 3836 89
all 3837
imp 3838 89
+ 1705 3689
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 3847 89
imp 3835 3848
imp 3849 89
imp 3850 89
imp 232 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
+ 942 576
= 169 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 3465
all 3865
all 3866
* 576 112
s 3868
+ 3869 1
+ 780 252
s 3871
* 3872 5
s 3873
= 3870 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 3868
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3867 3888
imp 3889 89
imp 3890 89
imp 232 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3506 3899
imp 740 3527
all 3901
all 3902
imp 3903 834
imp 3904 89
imp 3905 89
imp 232 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
+ 1163 569
= 169 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 3527
all 3920
all 3921
* 747 112
s 3923
+ 3924 1
+ 1523 127
s 3926
* 3927 5
s 3928
= 3925 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 3923
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 89
imp 3922 3943
imp 3944 89
imp 3945 89
imp 232 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3914 3954
all 3955
= 2017 3388
imp 3957 89
all 3958
imp 3959 89
+ 3393 569
= 17 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
imp 3968 89
imp 3386 3969
imp 3970 89
imp 3971 89
imp 232 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3468 3769
imp 3981 89
imp 3982 89
imp 232 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 740 3799
all 3992
all 3993
imp 3994 834
imp 3995 89
imp 3996 89
imp 232 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 1170 569
= 169 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 3799
all 4011
all 4012
+ 942 127
s 4014
* 4015 5
s 4016
= 2768 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 2766
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
imp 4030 89
imp 4013 4031
imp 4032 89
imp 4033 89
imp 232 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4005 4042
all 4043
all 4044
imp 3991 4045
* 5 2581
s 4047
+ 4048 1
= 4049 258
imp 4050 89
all 4051
imp 4052 89
+ 263 4047
= 127 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 251 4061
imp 740 4062
all 4063
all 4064
imp 4065 834
imp 4066 89
imp 4067 89
imp 232 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 2762 4062
all 4077
all 4078
imp 4079 2786
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4076 4090
all 4091
all 4092
imp 3914 4093
all 4094
spec 2803 569 2918
spec 4095 252 4096
spec 4046 112 4097
mp 3980 4098 2918
spec 3956 5 4099
spec 3900 1 4100
mp 3590 4101 2918
subst 3859 532 127 2918 4102
mp 3685 3832 4103
mp 3658 4104 2918
= 311 311
= 3638 1443
imp 4107 89
spec 4108 1 2918
refl 311
law 4110
mp 4106 4109 4111
intro 4112
subst 3647 311 17 4105 4113
mp 3642 2918 4114
intro 4115
gen 4116
mp 3618 3637 4117
intro 4118
dne 4119
mp 315 2918 4120
intro 4121
gen 4122
mp 131 2918 4123
intro 4124
dne 4125
intro 4126
intro 4127
intro 4128
gen 4129
gen 4130
gen 4131
gen 4132
gen 4133
mp 2857 3616 4134
intro 4135
imp 850 963
all 4137
all 4138
imp 4139 1244
imp 4140 89
imp 4141 89
imp 232 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
+ 747 846
= 169 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 963
all 4156
all 4157
+ 569 618
s 4159
* 4160 5
s 4161
= 2768 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 2766
= 17 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
imp 4175 89
imp 4158 4176
imp 4177 89
imp 4178 89
imp 232 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4150 4187
all 4188
imp 2799 4189
all 4190
imp 236 1275
all 4192
all 4193
imp 4194 1349
imp 4195 89
imp 4196 89
imp 232 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
+ 576 0
= 169 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 1275
all 4211
all 4212
s 1437
+ 4214 1
+ 252 0
s 4216
* 4217 5
s 4218
= 4215 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 1437
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4213 4233
imp 4234 89
imp 4235 89
imp 232 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4205 4244
all 4245
ind 2799
+ 747 0
= 169 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 963
all 4253
all 4254
+ 569 0
s 4256
* 4257 5
s 4258
= 722 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 112
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
imp 4272 89
imp 4255 4273
imp 4274 89
imp 4275 89
imp 232 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
= 1 69
= 70 17
imp 236 963
all 4287
all 4288
imp 4289 1349
imp 4290 89
imp 4291 89
imp 232 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 1361
spec 1363 112 2918
spec 4301 1 4302
mp 4205 4303 2918
subst 3599 1 51 4304 3601
spec 53 5 2918
subst 4286 51 1 4305 4306
refl 59
law 4308
subst 4285 59 5 4307 4309
imp 568 963
all 4311
all 4312
= 967 1700
imp 4314 89
all 4315
imp 4316 89
+ 1705 252
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 4313 4326
imp 4327 89
imp 4328 89
imp 232 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
+ 17 0
+ 112 0
= 1 4339
add0 17
law 4341
refl 4338
law 4343
subst 4340 4338 17 4342 4344
subst 4337 17 4338 4345 2918
subst 4284 5 59 4310 4346
intro 4347
gen 4348
mp 4246 4247 4349
imp 1259 3298
all 4351
all 4352
imp 4353 1294
imp 4354 89
imp 4355 89
imp 232 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
* 1 252
= 5 4365
imp 4366 89
imp 4364 4367
imp 4368 89
imp 4369 89
all 4370
imp 1774 3298
all 4372
all 4373
imp 4374 1820
imp 4375 89
imp 4376 89
imp 232 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 2808 3383
all 4386
all 4387
imp 4388 3344
imp 4389 89
imp 4390 89
imp 232 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
* 1 569
= 5 4400
imp 4401 89
imp 4399 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4385 4407
imp 850 3383
all 4409
all 4410
imp 4411 1244
imp 4412 89
imp 4413 89
imp 232 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
* 1 576
= 5 4423
imp 4424 89
imp 3506 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4422 4430
all 4431
spec 1316 127 2918
spec 4432 5 4433
spec 4408 1 4434
mp 4150 4435 2918
+ 780 1011
= 169 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 3298
all 4442
all 4443
* 569 127
s 4445
+ 4446 1
+ 576 620
s 4448
* 4449 5
s 4450
= 4447 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 4445
= 17 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4464 89
imp 4444 4465
imp 4466 89
imp 4467 89
imp 232 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
+ 1523 1017
= 169 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 3383
all 4482
all 4483
s 4151
* 4485 5
s 4486
= 722 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 112
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 89
imp 4484 4501
imp 4502 89
imp 4503 89
imp 232 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
* 311 252
* 1443 569
= 4514 1
* 112 4365
* 127 1318
= 4517 3638
refl 5
law 4519
subst 1414 5 4365 2918 4520
refl 4516
law 4522
subst 4518 4365 5 4521 4523
* 1 854
= 1 4517
= 4517 1
* 1306 252
* 5 127
* 4529 1
* 5 3638
= 4530 4531
spec 86 1 2918
spec 85 112 4533
spec 4532 252 4534
= 4514 4400
* 1 127
= 3638 4537
spec 66 112 2918
spec 4538 1 4539
refl 4513
law 4541
subst 4536 311 1306 4540 4542
= 1 4514
* 1443 1
* 127 59
= 4545 4546
* 252 5
* 4548 1
* 252 59
= 4549 4550
all 4551
spec 86 112 2918
spec 4552 1 4553
spec 4547 252 4554
subst 4544 4513 4516 4555 4542
subst 4527 4513 4528 4543 4556
subst 4527 4528 4525 4535 4557
subst 4526 4516 4525 4558 4523
subst 4515 4528 4525 4535 4543
subst 4515 4525 4516 4559 4560
subst 4515 4516 148 4524 4561
imp 568 3383
all 4563
all 4564
* 3689 780
s 4566
+ 4567 1
= 4568 1700
imp 4569 89
all 4570
imp 4571 89
+ 1705 4566
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 4565 4581
imp 4582 89
imp 4583 89
imp 232 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
+ 127 168
+ 252 112
s 4594
= 4595 1
+ 17 127
+ 51 4597
+ 252 356
= 1 4599
= 4599 1
+ 51 17
+ 127 4602
+ 51 112
+ 252 4604
= 4605 1
+ 51 133
+ 51 4594
= 4608 289
+ 1 252
= 1044 4610
spec 15 127 2918
spec 4611 17 4612
refl 4607
law 4614
subst 4609 133 4597 4613 4615
+ 252 289
+ 51 1044
= 4617 4618
+ 569 8
+ 5 3359
= 4620 4621
all 4622
spec 34 127 2918
spec 4623 51 4624
spec 4619 17 4625
subst 4606 4607 4598 4616 4626
= 4599 1044
= 356 1
+ 17 51
+ 1 112
= 113 4631
spec 15 17 2918
spec 4632 51 4633
+ 112 51
= 1 4635
= 4635 1
s 4338
s 4339
= 4639 193
refl 4638
law 4641
subst 4640 4338 17 4342 4642
addS 17 0
law 4644
subst 4637 4638 168 4643 4645
refl 4630
law 4647
subst 4636 4630 168 4646 4648
subst 4629 4630 4602 4634 4649
refl 4593
law 4651
subst 4628 168 4602 4650 4652
subst 4601 4603 4598 4627 4653
subst 4600 4593 4598 4654 4652
+ 4597 51
+ 112 252
+ 4657 51
= 4658 1
+ 51 127
+ 17 4660
+ 112 289
+ 51 113
= 4662 4663
+ 127 8
+ 5 128
= 4665 4666
all 4667
spec 34 17 2918
spec 4668 51 4669
spec 4664 127 4670
+ 127 51
+ 17 4672
+ 252 51
+ 112 4674
= 4675 113
spec 4611 51 4612
refl 4673
law 4678
subst 4676 4672 4660 4677 4679
+ 4657 1
+ 112 1044
= 4681 4682
+ 127 5
+ 4684 1
= 4685 4665
all 4686
spec 23 17 2918
spec 4687 127 4688
spec 4683 51 4689
subst 4659 4673 4661 4680 4690
subst 4659 4661 4598 4671 4691
s 4597
= 1 4658
+ 4597 0
s 4695
+ 4657 0
s 4697
= 4698 193
add0 4597
law 4700
refl 4696
law 4702
subst 4699 4695 4597 4701 4703
addS 4597 0
law 4705
subst 4659 4696 4693 4704 4706
refl 4656
law 4708
subst 4694 4656 4693 4707 4709
= 4595 193
refl 1485
law 4712
subst 4711 133 4597 4613 4713
subst 4596 4693 4656 4710 4714
subst 4596 4656 4598 4692 4715
subst 4596 4598 4593 4655 4716
+ 780 576
= 169 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 3298
all 4723
all 4724
+ 576 252
s 4726
* 4727 5
s 4728
= 3661 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 3659
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
imp 4742 89
imp 4725 4743
imp 4744 89
imp 4745 89
imp 232 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
+ 1523 747
= 169 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 3383
all 4760
all 4761
s 2758
* 4763 5
s 4764
= 722 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 112
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4762 4779
imp 4780 89
imp 4781 89
imp 232 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
s 4755
= 169 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 3383
all 4796
all 4797
* 112 780
s 4799
+ 4800 1
s 4763
* 4802 5
s 4803
= 4801 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 4799
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 4798 4818
imp 4819 89
imp 4820 89
imp 232 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4790 4829
imp 850 3465
all 4831
all 4832
* 112 1523
s 4834
+ 4835 1
= 4836 859
imp 4837 89
all 4838
imp 4839 89
+ 864 4834
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 4833 4849
imp 4850 89
imp 4851 89
imp 232 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 3632 4860
all 4861
spec 887 252 2918
spec 4862 133 4863
spec 4830 311 4864
= 3870 4765
imp 4866 89
all 4867
imp 4868 89
+ 4770 3868
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
imp 4762 4878
imp 4879 89
imp 4880 89
imp 232 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4399 4889
spec 4890 1 2918
mp 4364 4891 2918
mp 4754 4865 4892
subst 4592 1485 4593 4717 4893
subst 4512 4513 148 4562 4894
intro 4895
mp 4366 2918 2918
intro 4897
intro 4898
mp 4368 2918 4899
intro 4900
dne 4901
mp 4366 4896 4902
intro 4903
mp 4364 2918 2918
intro 4905
intro 4906
mp 4368 2918 4907
intro 4908
dne 4909
mp 4364 4904 4910
intro 4911
mp 4369 4912 2918
mp 4476 2918 4913
intro 4914
gen 4915
mp 4371 4436 4916
intro 4917
dne 4918
intro 4919
gen 4920
intro 4921
gen 4922
mp 4191 4350 4923
intro 4924
gen 4925
gen 4926
gen 4927
mp 2804 4136 4928
intro 4929
= 1507 17
imp 4931 89
all 4932
imp 4933 89
= 113 148
imp 4935 89
all 4936
imp 4937 89
= 128 146
imp 4939 89
all 4940
imp 4941 89
= 147 5
imp 4943 89
all 4944
imp 4945 89
imp 4946 692
imp 4942 4947
= 1044 17
imp 4949 89
all 4950
imp 4951 89
imp 108 1048
imp 4952 4953
all 4954
spec 125 17 2918
spec 4955 70 4956
spec 4948 5 4957
= 128 1443
imp 4959 89
all 4960
imp 4961 89
imp 302 4962
spec 332 17 2918
spec 4963 1 4964
imp 3572 302
imp 97 4966
spec 210 0 2918
spec 4967 1 4968
spec 97 1 2918
mp 97 4969 4970
refl 0
law 4972
subst 191 0 1 2918 4973
mp 191 2918 4974
intro 4975
mp 3572 4971 4976
mp 302 4965 4977
mp 4938 4958 4978
= 148 1
imp 4980 4946
spec 110 70 2918
spec 4981 5 4982
mp 2736 4983 2918
mp 4934 4979 4984
intro 4985
* 17 0
mul0 17
law 4988
= 148 311
refl 70
law 4991
subst 4990 1 0 2918 4992
subst 4980 4987 0 4989 4993
= 1 148
subst 4995 70 5 2918 4992
subst 1450 70 0 4994 4996
mp 909 2918 4997
intro 4998
mp 192 4986 4999
mp 117 2918 5000
intro 5001
gen 5002
mp 2738 2918 5003
intro 5004
dne 5005
intro 5006
intro 5007
gen 5008
gen 5009
mp 2743 4930 5010
intro 5011
imp 2704 89
+ 5 252
+ 5014 1
= 5015 252
imp 5016 89
all 5017
imp 5018 89
imp 5013 5019
imp 5020 89
imp 2720 5021
imp 5022 89
imp 2466 1662
all 5024
all 5025
imp 5026 2502
imp 5027 89
imp 5028 89
imp 232 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 2373 1662
all 5038
all 5039
imp 5040 2393
imp 5041 89
imp 5042 89
imp 232 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 191
spec 1678 1011 2918
spec 5052 1 5053
mp 5037 5054 2918
subst 3599 1 0 5055 3601
spec 97 569 2918
subst 2429 0 1 5056 5057
intro 5058
gen 5059
subst 2431 0 1 3602 5060
mp 2704 2918 5061
intro 5062
spec 2461 1 2918
+ 0 252
= 5015 5065
imp 5066 89
all 5067
imp 5068 89
+ 0 5
= 19 5070
imp 5071 89
all 5072
imp 5073 89
= 25 0
imp 5075 89
all 5076
imp 5077 89
imp 5074 5078
spec 166 1 2918
spec 165 0 5080
spec 5079 127 5081
= 5015 5014
imp 5083 89
all 5084
imp 5085 89
+ 17 569
+ 5087 1
= 5088 5087
imp 5089 89
all 5090
imp 5091 89
= 5088 5
imp 5093 89
all 5094
imp 5095 89
imp 5096 5096
imp 5092 5097
+ 0 127
+ 112 576
+ 5100 1
= 5101 17
imp 5102 89
all 5103
imp 5104 89
= 5101 5
imp 5106 89
all 5107
imp 5108 89
imp 108 5109
imp 5105 5110
all 5111
+ 1 127
spec 125 5113 2918
spec 5112 5113 5114
spec 5098 5099 5115
= 5113 5113
= 5014 1
imp 5118 5096
spec 110 5113 2918
spec 5119 5113 5120
refl 5113
law 5122
mp 5117 5121 5123
mp 5086 5116 5124
= 1044 5065
imp 5126 89
all 5127
imp 5128 89
= 5088 569
imp 5130 89
all 5131
imp 5132 89
= 3359 5
imp 5134 89
all 5135
imp 5136 89
imp 5137 5096
imp 5133 5138
spec 5112 127 5114
spec 5139 5099 5140
mp 5019 5141 2918
= 127 5099
= 252 1
imp 5144 5137
spec 110 127 2918
spec 5145 5099 5146
= 1 5065
spec 3 127 2918
refl 5099
law 5150
subst 5148 5099 127 5149 5151
mp 5143 5147 5152
mp 5129 5142 5153
mp 5069 5125 5154
mp 5069 5082 5155
mp 2460 5064 5156
mp 191 5063 5157
intro 5158
mp 5013 2918 2918
mp 5019 5159 5160
intro 5161
dne 5162
mp 2704 2918 5163
mp 2720 5164 2918
intro 5165
intro 5166
mp 5020 2918 2918
intro 5168
intro 5169
mp 5022 2918 5170
intro 5171
dne 5172
mp 5020 5167 5173
intro 5174
mp 2720 2918 2918
intro 5176
intro 5177
mp 5022 2918 5178
intro 5179
dne 5180
mp 2720 5175 5181
intro 5182
= 1044 252
imp 5184 89
all 5185
imp 5186 89
= 3359 569
imp 5188 89
all 5189
imp 5190 89
* 846 112
s 5192
= 7 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 5
= 127 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
+ 5 569
+ 5207 1
= 5208 569
imp 5209 89
all 5210
imp 5211 89
imp 2432 5212
imp 5213 89
imp 2411 5214
imp 5215 89
imp 5206 5216
imp 5191 5217
= 25 576
imp 5219 89
all 5220
imp 5221 89
= 169 1121
imp 5223 89
all 5224
imp 5225 89
imp 5226 2099
all 5227
all 5228
s 1165
* 5230 5
s 5231
= 722 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 112
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5245 89
imp 5229 5246
imp 5247 89
imp 5248 89
imp 232 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
+ 968 1
= 5258 5
imp 5259 89
all 5260
imp 5261 89
imp 5257 5262
all 5263
imp 5226 1333
all 5265
all 5266
imp 5267 5246
imp 5268 89
imp 5269 89
imp 232 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
= 8 780
imp 5279 89
all 5280
imp 5281 89
imp 5278 5282
all 5283
imp 5284 89
= 2434 576
imp 5286 89
all 5287
imp 5288 89
imp 5285 5289
imp 5290 89
imp 5264 5291
imp 5292 89
imp 804 5293
imp 5222 5294
all 5295
imp 2373 3204
all 5297
all 5298
imp 5299 2393
imp 5300 89
imp 5301 89
imp 232 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 2409
all 5311
= 1044 569
imp 5313 89
all 5314
imp 5315 89
= 967 219
imp 5317 89
all 5318
imp 5319 89
+ 224 252
= 127 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5320 5326
imp 5327 89
= 722 780
imp 5329 89
all 5330
imp 5331 89
= 576 519
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 517 5337
imp 5338 89
= 576 1102
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 1100 5344
imp 5345 89
v n18
s 5347
= 169 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 963
all 5353
all 5354
s 1111
* 5356 5
s 5357
= 967 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 252
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 89
imp 5355 5372
imp 5373 89
imp 5374 89
imp 232 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
= 915 1170
imp 5384 89
imp 914 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 550 5390
imp 5391 89
imp 910 5392
imp 5393 89
= 1172 0
imp 5395 191
= 289 1121
imp 5397 89
all 5398
imp 5399 89
= 7 2583
imp 5401 89
all 5402
imp 5403 89
+ 1122 1
* 1120 252
+ 17 5406
= 5405 5407
imp 5408 89
imp 5404 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5400 5414
imp 5415 89
imp 5396 5416
imp 5417 89
imp 5418 1054
imp 5419 89
imp 5420 89
imp 5394 5421
imp 5422 89
imp 5423 89
imp 5383 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5346 5435
imp 5339 5436
imp 5332 5437
all 5438
all 5439
all 5440
= 25 747
imp 5442 89
all 5443
imp 5444 89
= 569 244
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 242 5450
imp 5451 89
= 169 2583
imp 5453 89
all 5454
imp 5455 89
imp 5456 2099
all 5457
all 5458
s 1172
* 5460 5
s 5461
= 722 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 112
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 89
imp 5459 5476
imp 5477 89
imp 5478 89
imp 232 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
+ 1524 1
= 5488 5
imp 5489 89
all 5490
imp 5491 89
imp 5487 5492
all 5493
imp 5456 1333
all 5495
all 5496
imp 5497 5476
imp 5498 89
imp 5499 89
imp 232 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 8 1523
imp 5509 89
all 5510
imp 5511 89
imp 5508 5512
all 5513
imp 5514 89
= 2434 747
imp 5516 89
all 5517
imp 5518 89
imp 5515 5519
imp 5520 89
imp 5494 5521
imp 5522 89
imp 5452 5523
imp 5445 5524
all 5525
all 5526
imp 5441 5527
imp 5328 5528
imp 5316 5529
imp 5312 5530
* 5 943
s 5532
+ 5533 1
= 5534 258
imp 5535 89
all 5536
imp 5537 89
+ 263 5532
= 127 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 251 5546
imp 5226 5547
all 5548
all 5549
imp 5550 5246
imp 5551 89
imp 5552 89
imp 232 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 5262
all 5562
= 3359 576
imp 5564 89
all 5565
imp 5566 89
= 2017 219
imp 5568 89
all 5569
imp 5570 89
+ 224 569
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
= 722 1523
imp 5580 89
all 5581
imp 5582 89
v n19
s 5584
= 169 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 963
all 5590
all 5591
s 2573
* 5593 5
s 5594
= 967 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 252
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
imp 5592 5609
imp 5610 89
imp 5611 89
imp 232 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
= 915 1119
imp 5621 89
imp 914 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 550 5627
imp 5628 89
imp 910 5629
imp 5630 89
= 1121 0
imp 5632 191
= 289 2583
imp 5634 89
all 5635
imp 5636 89
= 7 5356
imp 5638 89
all 5639
imp 5640 89
+ 2584 1
* 2582 252
+ 17 5643
= 5642 5644
imp 5645 89
imp 5641 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5637 5651
imp 5652 89
imp 5633 5653
imp 5654 89
imp 5655 1054
imp 5656 89
imp 5657 89
imp 5631 5658
imp 5659 89
imp 5660 89
imp 5620 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 1109 5672
imp 526 5673
imp 5583 5674
all 5675
all 5676
all 5677
= 25 780
imp 5679 89
all 5680
imp 5681 89
= 169 5356
imp 5683 89
all 5684
imp 5685 89
imp 5686 2099
all 5687
all 5688
s 1121
* 5690 5
s 5691
= 722 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 112
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 89
imp 5689 5706
imp 5707 89
imp 5708 89
imp 232 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
+ 943 1
= 5718 5
imp 5719 89
all 5720
imp 5721 89
imp 5717 5722
all 5723
imp 5686 1333
all 5725
all 5726
imp 5727 5706
imp 5728 89
imp 5729 89
imp 232 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
= 8 942
imp 5739 89
all 5740
imp 5741 89
imp 5738 5742
all 5743
imp 5744 89
= 2434 780
imp 5746 89
all 5747
imp 5748 89
imp 5745 5749
imp 5750 89
imp 5724 5751
imp 5752 89
imp 251 5753
imp 5682 5754
all 5755
all 5756
imp 5678 5757
imp 5579 5758
imp 5567 5759
imp 5563 5760
all 5761
imp 5456 2337
all 5763
all 5764
imp 5765 5476
imp 5766 89
imp 5767 89
imp 232 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 5492
all 5777
= 113 747
imp 5779 89
all 5780
imp 5781 89
= 722 942
imp 5783 89
all 5784
imp 5785 89
v n20
s 5787
= 169 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 963
all 5793
all 5794
s 5348
* 5796 5
s 5797
= 967 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 252
= 17 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 5811 89
imp 5795 5812
imp 5813 89
imp 5814 89
imp 232 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
= 915 2581
imp 5824 89
imp 914 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 550 5830
imp 5831 89
imp 910 5832
imp 5833 89
= 2583 0
imp 5835 191
= 289 5356
imp 5837 89
all 5838
imp 5839 89
= 7 5593
imp 5841 89
all 5842
imp 5843 89
+ 5357 1
* 1111 252
+ 17 5846
= 5845 5847
imp 5848 89
imp 5844 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5840 5854
imp 5855 89
imp 5836 5856
imp 5857 89
imp 5858 1054
imp 5859 89
imp 5860 89
imp 5834 5861
imp 5862 89
imp 5863 89
imp 5823 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 1109 5875
imp 526 5876
imp 5786 5877
all 5878
all 5879
all 5880
= 25 1523
imp 5882 89
all 5883
imp 5884 89
= 169 5593
imp 5886 89
all 5887
imp 5888 89
imp 5889 2099
all 5890
all 5891
s 2583
* 5893 5
s 5894
= 722 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 112
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5892 5909
imp 5910 89
imp 5911 89
imp 232 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
+ 1164 1
= 5921 5
imp 5922 89
all 5923
imp 5924 89
imp 5920 5925
all 5926
imp 5889 1333
all 5928
all 5929
imp 5930 5909
imp 5931 89
imp 5932 89
imp 232 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 8 1163
imp 5942 89
all 5943
imp 5944 89
imp 5941 5945
all 5946
imp 5947 89
= 2434 1523
imp 5949 89
all 5950
imp 5951 89
imp 5948 5952
imp 5953 89
imp 5927 5954
imp 5955 89
imp 251 5956
imp 5885 5957
all 5958
all 5959
imp 5881 5960
imp 1348 5961
imp 5782 5962
imp 5778 5963
all 5964
all 5965
imp 5686 2337
all 5967
all 5968
imp 5969 5706
imp 5970 89
imp 5971 89
imp 232 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 5722
all 5981
v n21
s 5983
= 169 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 963
all 5989
all 5990
s 5585
* 5992 5
s 5993
= 967 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 252
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 6007 89
imp 5991 6008
imp 6009 89
imp 6010 89
imp 232 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
= 915 1110
imp 6020 89
imp 914 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 550 6026
imp 6027 89
imp 910 6028
imp 6029 89
= 5356 0
imp 6031 191
= 289 5593
imp 6033 89
all 6034
imp 6035 89
= 7 5796
imp 6037 89
all 6038
imp 6039 89
+ 5594 1
* 2573 252
+ 17 6042
= 6041 6043
imp 6044 89
imp 6040 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6036 6050
imp 6051 89
imp 6032 6052
imp 6053 89
imp 6054 1054
imp 6055 89
imp 6056 89
imp 6030 6057
imp 6058 89
imp 6059 89
imp 6019 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 1109 6071
imp 526 6072
imp 2361 6073
all 6074
all 6075
all 6076
= 169 5796
imp 6078 89
all 6079
imp 6080 89
imp 6081 2099
all 6082
all 6083
s 5356
* 6085 5
s 6086
= 722 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 112
= 17 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
imp 6100 89
imp 6084 6101
imp 6102 89
imp 6103 89
imp 232 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
+ 1171 1
= 6113 5
imp 6114 89
all 6115
imp 6116 89
imp 6112 6117
all 6118
imp 6081 1333
all 6120
all 6121
imp 6122 6101
imp 6123 89
imp 6124 89
imp 232 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
= 8 1170
imp 6134 89
all 6135
imp 6136 89
imp 6133 6137
all 6138
imp 6139 89
imp 6140 2438
imp 6141 89
imp 6119 6142
imp 6143 89
imp 251 6144
imp 2369 6145
all 6146
all 6147
imp 6077 6148
imp 1348 6149
imp 2357 6150
imp 5982 6151
all 6152
all 6153
all 6154
imp 5889 2337
all 6156
all 6157
imp 6158 5909
imp 6159 89
imp 6160 89
imp 232 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 2130
all 6170
v n22
s 6172
= 169 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 963
all 6178
all 6179
s 5788
* 6181 5
s 6182
= 967 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 252
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 6196 89
imp 6180 6197
imp 6198 89
imp 6199 89
imp 232 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
= 5593 0
imp 6209 191
= 289 5796
imp 6211 89
all 6212
imp 6213 89
= 7 5992
imp 6215 89
all 6216
imp 6217 89
+ 5797 1
* 5348 252
+ 17 6220
= 6219 6221
imp 6222 89
imp 6218 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6214 6228
imp 6229 89
imp 6210 6230
imp 6231 89
imp 6232 1054
imp 6233 89
imp 6234 89
imp 1159 6235
imp 6236 89
imp 6237 89
imp 6208 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 1109 6249
imp 526 6250
imp 2361 6251
all 6252
all 6253
all 6254
= 169 5992
imp 6256 89
all 6257
imp 6258 89
imp 6259 2099
all 6260
all 6261
s 5593
* 6263 5
s 6264
= 722 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 112
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 89
imp 6262 6279
imp 6280 89
imp 6281 89
imp 232 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 2409
all 6291
imp 6259 1333
all 6293
all 6294
imp 6295 6279
imp 6296 89
imp 6297 89
imp 232 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 2429
all 6307
imp 6308 89
imp 6309 2438
imp 6310 89
imp 6292 6311
imp 6312 89
imp 251 6313
imp 2369 6314
all 6315
all 6316
imp 6255 6317
imp 1348 6318
imp 2357 6319
imp 6171 6320
all 6321
all 6322
all 6323
all 6324
spec 2455 569 2918
spec 6325 252 6326
spec 6155 127 6327
spec 5966 112 6328
spec 5762 17 6329
spec 5531 5 6330
mp 2520 6331 2918
mp 2524 6332 2918
mp 2539 6333 2918
mp 2669 6334 2918
spec 5296 127 6335
spec 5218 1 6336
spec 92 127 2918
mp 5187 6337 6338
mp 2684 6339 2918
mp 5023 5183 6340
intro 6341
intro 6342
intro 6343
intro 6344
intro 6345
gen 6346
gen 6347
gen 6348
gen 6349
gen 6350
gen 6351
gen 6352
mp 2735 5012 6353
intro 6354
spec 214 1 2918
spec 213 0 6356
mp 2460 6357 2918
mp 97 6358 4970
intro 6359
gen 6360
mp 2462 6355 6361
intro 6362
= 7 258
imp 6364 89
all 6365
imp 6366 89
+ 263 5
= 127 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
+ 5 168
+ 6376 1
= 6377 569
imp 6378 89
all 6379
imp 6380 89
imp 2432 6381
imp 6382 89
imp 2411 6383
imp 6384 89
imp 6375 6385
imp 740 6386
all 6387
imp 2445 6388
all 6389
= 2 252
imp 6391 89
all 6392
imp 6393 89
= 7 2526
imp 6395 89
all 6396
imp 6397 89
+ 2531 5
= 112 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
+ 5 0
+ 6407 1
= 6408 252
imp 6409 89
all 6410
imp 6411 89
imp 5013 6412
imp 6413 89
imp 2720 6414
imp 6415 89
imp 6406 6416
imp 6394 6417
all 6418
ind 2445
= 6408 569
imp 6421 89
all 6422
imp 6423 89
imp 2432 6424
imp 6425 89
imp 2411 6426
imp 6427 89
* 51 112
s 6429
= 169 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 17
= 127 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 7 6430
imp 6444 89
all 6445
imp 6446 89
+ 6435 5
= 127 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 104
imp 6443 6456
* 51 127
s 6458
= 169 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 17
= 252 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
= 7 6459
imp 6473 89
all 6474
imp 6475 89
+ 6464 5
= 252 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6484 104
imp 6472 6485
all 6486
= 7 441
imp 6488 89
all 6489
imp 6490 89
+ 2548 5
= 569 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 104
imp 2556 6500
all 6501
all 6502
= 576 674
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 673 6508
imp 6509 89
imp 6510 104
imp 5339 6511
all 6512
all 6513
all 6514
spec 687 17 2918
spec 6515 5 6516
spec 6503 0 6517
spec 6487 1 6518
spec 6457 112 6519
mp 6406 6520 2918
mp 2539 6521 2918
subst 3599 1 112 6522 3601
imp 2466 963
all 6524
all 6525
imp 6526 2502
imp 6527 89
imp 6528 89
imp 232 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 2702
all 6538
imp 6539 89
+ 127 0
+ 6541 1
= 6542 252
imp 6543 89
all 6544
imp 6545 89
imp 6540 6546
mp 2520 2918 2918
= 6542 127
imp 6549 89
all 6550
imp 6551 89
+ 4216 1
= 6553 252
imp 6554 89
all 6555
imp 6556 89
= 6553 5
imp 6558 89
all 6559
imp 6560 89
imp 1048 6561
imp 6557 6562
+ 4256 1
= 6564 17
imp 6565 89
all 6566
imp 6567 89
= 6564 5
imp 6569 89
all 6570
imp 6571 89
imp 108 6572
imp 6568 6573
all 6574
spec 125 4339 2918
spec 6575 112 6576
spec 6563 127 6577
= 4339 112
= 6541 1
imp 6580 6561
spec 110 4339 2918
spec 6581 112 6582
add0 112
law 6584
mp 6579 6583 6585
mp 6552 6578 6586
imp 5137 1048
imp 5316 6588
= 3359 17
imp 6590 89
all 6591
imp 6592 89
imp 108 5137
imp 6593 6594
all 6595
spec 125 112 2918
spec 6596 127 6597
spec 6589 127 6598
mp 2524 6599 2918
= 127 127
spec 5145 127 5146
refl 127
law 6603
mp 6601 6602 6604
mp 5187 6600 6605
mp 2524 6587 6606
intro 6607
mp 6547 6548 6608
intro 6609
subst 6428 112 1 6523 6610
intro 6611
intro 6612
gen 6613
mp 6419 6420 6614
imp 681 89
all 6616
= 7 438
imp 6618 89
all 6619
imp 6620 89
* 1 438
+ 6622 5
= 569 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
= 576 244
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 242 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
all 6643
spec 393 112 2918
spec 6644 17 6645
spec 6633 5 6646
imp 5226 1888
all 6648
all 6649
imp 6650 5246
imp 6651 89
imp 6652 89
imp 232 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 5262
all 6662
imp 5226 830
all 6664
all 6665
imp 6666 5246
imp 6667 89
imp 6668 89
imp 232 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 5282
all 6678
imp 6679 89
+ 17 356
+ 6681 1
= 6682 576
imp 6683 89
all 6684
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6663 6688
imp 6689 89
+ 5 112
+ 6691 1
= 6692 576
imp 6693 89
all 6694
imp 6695 89
imp 5285 6696
imp 6697 89
imp 5264 6698
imp 6699 89
imp 1115 1275
all 6701
all 6702
imp 6703 1137
imp 6704 89
imp 6705 89
imp 232 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
* 1164 127
+ 17 6715
= 1178 6716
imp 6717 89
imp 1176 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 1169 6723
imp 6724 89
imp 1162 6725
imp 6726 89
= 127 1
imp 914 6728
= 127 112
imp 692 6730
imp 6731 89
imp 6729 6732
imp 6733 89
imp 6734 89
imp 6727 6735
imp 6736 89
imp 6737 89
imp 1159 6738
imp 6739 89
imp 6740 89
imp 6714 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 5456 1888
all 6753
all 6754
imp 6755 5476
imp 6756 89
imp 6757 89
imp 232 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 5492
all 6767
imp 5456 830
all 6769
all 6770
imp 6771 5476
imp 6772 89
imp 6773 89
imp 232 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 5512
all 6783
imp 6784 89
+ 4597 1
= 6786 747
imp 6787 89
all 6788
imp 6789 89
imp 6785 6790
+ 5 618
+ 6792 1
= 6793 747
imp 6794 89
all 6795
imp 6796 89
imp 5515 6797
imp 6798 89
imp 5494 6799
imp 6800 89
imp 2663 6801
imp 6791 6802
imp 6768 6803
imp 5686 1888
all 6805
all 6806
imp 6807 5706
imp 6808 89
imp 6809 89
imp 232 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 5722
all 6819
imp 5686 830
all 6821
all 6822
imp 6823 5706
imp 6824 89
imp 6825 89
imp 232 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 5742
all 6835
imp 6836 89
+ 17 252
+ 6838 1
= 6839 780
imp 6840 89
all 6841
imp 6842 89
imp 6837 6843
+ 5 620
+ 6845 1
= 6846 780
imp 6847 89
all 6848
imp 6849 89
imp 5745 6850
imp 6851 89
imp 5724 6852
imp 6853 89
imp 5435 6854
imp 6844 6855
imp 6820 6856
all 6857
imp 5889 1888
all 6859
all 6860
imp 6861 5909
imp 6862 89
imp 6863 89
imp 232 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 5925
all 6873
imp 5889 830
all 6875
all 6876
imp 6877 5909
imp 6878 89
imp 6879 89
imp 232 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 5945
all 6889
imp 6890 89
= 2177 1523
imp 6892 89
all 6893
imp 6894 89
imp 6891 6895
= 2304 1523
imp 6897 89
all 6898
imp 6899 89
imp 5948 6900
imp 6901 89
imp 5927 6902
imp 6903 89
imp 5672 6904
imp 6896 6905
imp 6874 6906
all 6907
all 6908
imp 6081 1888
all 6910
all 6911
imp 6912 6101
imp 6913 89
imp 6914 89
imp 232 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 6117
all 6924
imp 6081 830
all 6926
all 6927
imp 6928 6101
imp 6929 89
imp 6930 89
imp 232 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 6137
all 6940
imp 6941 89
imp 6942 2181
imp 6140 2308
imp 6944 89
imp 6119 6945
imp 6946 89
imp 5875 6947
imp 6943 6948
imp 6925 6949
all 6950
all 6951
all 6952
imp 6259 1888
all 6954
all 6955
imp 6956 6279
imp 6957 89
imp 6958 89
imp 232 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 2130
all 6968
imp 6259 830
all 6970
all 6971
imp 6972 6279
imp 6973 89
imp 6974 89
imp 232 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 1634
all 6984
imp 6985 89
imp 6986 2181
imp 2227 6057
imp 6988 89
imp 6989 89
imp 6019 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6290 2130
all 7002
imp 6306 1634
all 7004
imp 7005 89
imp 7006 2308
imp 7007 89
imp 7003 7008
imp 7009 89
imp 7001 7010
imp 6987 7011
imp 6969 7012
all 7013
all 7014
all 7015
all 7016
spec 2320 747 2918
spec 7017 576 7018
spec 6953 569 7019
spec 6909 17 7020
spec 6858 1 7021
spec 6804 5 7022
mp 5264 7023 2918
mp 6697 7024 2918
= 169 1096
imp 7026 89
all 7027
imp 7028 89
+ 1101 17
= 252 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7029 7035
imp 7036 89
= 619 747
imp 7038 89
all 7039
imp 7040 89
* 618 252
s 7042
= 169 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 17
= 569 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
* 857 252
s 7057
= 7 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 5
= 569 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
imp 7071 2663
imp 7056 7072
imp 7041 7073
= 967 780
imp 7075 89
all 7076
imp 7077 89
* 620 569
s 7079
= 169 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 17
= 576 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
* 1570 569
s 7094
= 7 7095
imp 7096 89
all 7097
imp 7098 89
* 1 7095
+ 7100 5
= 576 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
imp 7108 5435
imp 7093 7109
imp 7078 7110
all 7111
* 356 576
s 7113
= 169 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 17
= 747 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
* 1094 576
s 7128
= 7 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 5
= 747 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
imp 7142 5672
imp 7127 7143
imp 5583 7144
all 7145
all 7146
spec 7147 17 2918
spec 7112 1 7148
spec 7074 5 7149
mp 2361 7150 2918
mp 681 7151 2918
mp 7037 7152 2918
mp 6752 7025 7153
intro 7154
mp 6697 2918 2918
intro 7156
intro 7157
mp 6699 2918 7158
intro 7159
dne 7160
mp 6697 7155 7161
intro 7162
mp 5264 2918 2918
intro 7164
intro 7165
mp 6699 2918 7166
intro 7167
dne 7168
mp 5264 7163 7169
intro 7170
= 113 576
imp 7172 89
all 7173
imp 7174 89
= 128 747
imp 7176 89
all 7177
imp 7178 89
= 7 7043
imp 7180 89
all 7181
imp 7182 89
+ 7048 5
= 569 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
+ 5 127
+ 7192 1
= 7193 747
imp 7194 89
all 7195
imp 7196 89
imp 5515 7197
imp 7198 89
imp 5494 7199
imp 7200 89
imp 7191 7201
imp 7179 7202
spec 7203 1 2918
= 113 356
imp 7205 89
all 7206
imp 7207 89
= 128 618
imp 7209 89
all 7210
imp 7211 89
imp 1923 692
imp 7212 7213
spec 4955 168 4956
spec 7214 569 7215
spec 102 17 2918
mp 7208 7216 7217
mp 2361 7218 2918
mp 7175 7204 7219
mp 681 7220 2918
mp 6700 7171 7221
mp 6690 2918 7222
intro 7223
gen 7224
mp 6617 6647 7225
intro 7226
dne 7227
intro 7228
mp 740 7229 2918
intro 7230
intro 7231
gen 7232
intro 7233
gen 7234
mp 6390 6615 7235
intro 7236
intro 7237
intro 7238
intro 7239
gen 7240
gen 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 2456 6363 7246
intro 7247
imp 2466 1888
all 7249
all 7250
imp 7251 2502
imp 7252 89
imp 7253 89
imp 232 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 2518
all 7263
imp 2466 830
all 7265
all 7266
imp 7267 2502
imp 7268 89
imp 7269 89
imp 232 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 2702
all 7279
imp 7280 89
+ 17 618
+ 7282 1
= 7283 252
imp 7284 89
all 7285
imp 7286 89
imp 7281 7287
imp 7288 89
imp 7264 7289
imp 7290 89
imp 2373 2337
all 7292
all 7293
imp 7294 2393
imp 7295 89
imp 7296 89
imp 232 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 2409
all 7306
imp 2373 1275
all 7308
all 7309
imp 7310 2393
imp 7311 89
imp 7312 89
imp 232 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 2429
all 7322
imp 7323 89
+ 112 620
+ 7325 1
= 7326 569
imp 7327 89
all 7328
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7307 7332
imp 7333 89
imp 5226 2482
all 7335
all 7336
imp 7337 5246
imp 7338 89
imp 7339 89
imp 232 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 5262
all 7349
imp 5226 963
all 7351
all 7352
imp 7353 5246
imp 7354 89
imp 7355 89
imp 232 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 5282
all 7365
imp 7366 89
+ 127 846
+ 7368 1
= 7369 576
imp 7370 89
all 7371
imp 7372 89
imp 7367 7373
imp 7374 89
imp 7350 7375
imp 7376 89
imp 1041 89
+ 5 1011
+ 7379 1
= 7380 747
imp 7381 89
all 7382
imp 7383 89
imp 5515 7384
imp 7385 89
imp 5494 7386
imp 7387 89
= 1 127
mp 1050 2918 2918
intro 7390
intro 7391
mp 1052 2918 7392
intro 7393
dne 7394
mp 1048 7395 2918
refl 112
law 7397
subst 7389 112 127 7396 7398
imp 5226 3298
all 7400
all 7401
imp 7402 5246
imp 7403 89
imp 7404 89
imp 232 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 5282
all 7414
imp 7415 89
+ 252 846
+ 7417 1
= 7418 576
imp 7419 89
all 7420
imp 7421 89
imp 7416 7422
imp 5226 3204
all 7424
all 7425
imp 7426 5246
imp 7427 89
imp 7428 89
imp 232 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 5262
all 7438
mp 7439 2918 2918
= 169 1120
imp 7441 89
all 7442
imp 7443 89
imp 7444 3298
all 7445
all 7446
s 1177
= 2017 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 569
= 17 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
imp 7461 89
imp 7447 7462
imp 7463 89
imp 7464 89
imp 232 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
= 2047 780
imp 7474 89
imp 1041 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 417 7480
imp 7481 89
imp 2046 7482
imp 7483 89
= 969 0
imp 7485 191
= 289 2234
imp 7487 89
all 7488
imp 7489 89
= 7 1160
imp 7491 89
all 7492
imp 7493 89
* 2234 5
+ 7495 1
* 1524 569
+ 112 7497
= 7496 7498
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7490 7505
imp 7506 89
imp 7486 7507
imp 7508 89
imp 5456 3383
all 7510
all 7511
imp 7512 5476
imp 7513 89
imp 7514 89
imp 232 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 5512
all 7524
imp 5137 7525
imp 7509 7526
imp 7484 7527
imp 7473 7528
= 169 2582
imp 7530 89
all 7531
imp 7532 89
imp 7533 3383
all 7534
all 7535
s 2632
= 2514 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 576
= 17 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
imp 7550 89
imp 7536 7551
imp 7552 89
imp 7553 89
imp 232 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 127 0
imp 7563 909
= 7 569
imp 7565 89
all 7566
imp 7567 89
* 252 17
+ 7569 1
= 7570 1523
imp 7571 89
imp 7568 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 2009 7577
imp 7578 89
imp 7564 7579
imp 7580 89
= 2234 0
imp 7582 191
= 289 1160
imp 7584 89
all 7585
imp 7586 89
= 7 1165
imp 7588 89
all 7589
imp 7590 89
+ 2190 1
* 943 576
+ 17 7593
= 7592 7594
imp 7595 89
imp 7591 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7587 7601
imp 7602 89
imp 7583 7603
imp 7604 89
= 3445 5
imp 7606 89
all 7607
imp 7608 89
imp 5686 3465
all 7610
all 7611
imp 7612 5706
imp 7613 89
imp 7614 89
imp 232 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 5742
all 7624
imp 7609 7625
imp 7605 7626
imp 7581 7627
imp 7562 7628
all 7629
imp 1115 3465
all 7631
all 7632
imp 7633 1137
imp 7634 89
imp 7635 89
imp 232 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
* 1164 747
+ 17 7645
= 1178 7646
imp 7647 89
imp 1176 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 1169 7653
imp 7654 89
imp 1162 7655
imp 7656 89
+ 747 1
= 7658 5
imp 7659 89
all 7660
imp 7661 89
imp 5889 3527
all 7663
all 7664
imp 7665 5909
imp 7666 89
imp 7667 89
imp 232 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 5945
all 7677
imp 7662 7678
imp 7657 7679
imp 1159 7680
imp 7644 7681
all 7682
all 7683
imp 2577 1275
all 7685
all 7686
imp 7687 2599
imp 7688 89
imp 7689 89
imp 232 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
* 1171 127
+ 17 7699
= 2633 7700
imp 7701 89
imp 2631 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 2627 7707
imp 7708 89
imp 2623 7709
imp 7710 89
imp 6081 963
all 7712
all 7713
imp 7714 6101
imp 7715 89
imp 7716 89
imp 232 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 6137
all 7726
imp 692 7727
imp 7711 7728
imp 2621 7729
imp 7698 7730
all 7731
all 7732
all 7733
imp 5352 1275
all 7735
all 7736
imp 7737 5372
imp 7738 89
imp 7739 89
imp 232 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
* 1120 127
+ 17 7749
= 5405 7750
imp 7751 89
imp 5404 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 5400 7757
imp 7758 89
imp 5396 7759
imp 7760 89
imp 6259 963
all 7762
all 7763
imp 7764 6279
imp 7765 89
imp 7766 89
imp 232 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 1634
all 7776
imp 692 7777
imp 7761 7778
imp 1569 7779
imp 7748 7780
all 7781
all 7782
all 7783
all 7784
spec 1645 747 2918
spec 7785 576 7786
spec 7734 127 7787
spec 7684 17 7788
spec 7630 5 7789
spec 7529 1 7790
mp 2216 7791 2918
mp 2227 7792 2918
mp 2252 7793 2918
mp 1048 7794 2918
mp 7415 2918 7795
intro 7796
dne 7797
intro 7798
mp 7423 7440 7799
intro 7800
subst 7388 127 112 7399 7801
intro 7802
spec 1230 1 2918
spec 1229 127 7804
mp 7378 7805 2918
mp 1048 7803 7806
mp 7377 2918 7807
intro 7808
= 8 252
imp 7810 89
all 7811
imp 7812 89
mp 1043 2918 2918
intro 7814
intro 7815
mp 1052 2918 7816
intro 7817
dne 7818
mp 1041 7819 2918
subst 7389 112 1 7820 7398
+ 5 846
+ 7822 1
= 7823 576
imp 7824 89
all 7825
imp 7826 89
imp 5285 7827
imp 7485 909
* 2234 17
+ 7830 1
= 7831 7498
imp 7832 89
imp 7494 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7490 7838
imp 7839 89
imp 7829 7840
imp 7841 89
= 289 569
imp 7843 89
all 7844
imp 7845 89
= 289 576
imp 7847 89
all 7848
imp 7849 89
imp 7563 2045
* 252 127
+ 7852 1
= 7853 1523
imp 7854 89
imp 7568 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 2009 7860
imp 7861 89
imp 7851 7862
imp 7863 89
imp 7582 908
* 1160 112
+ 7866 1
+ 127 7593
= 7867 7868
imp 7869 89
imp 7591 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7587 7875
imp 7876 89
imp 7865 7877
imp 7878 89
imp 7879 6767
imp 7864 7880
imp 7562 7881
imp 7850 7882
= 289 747
imp 7884 89
all 7885
imp 7886 89
= 2405 1123
imp 7888 89
all 7889
imp 7890 89
+ 1128 747
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 89
imp 7633 7900
imp 7901 89
imp 7902 89
imp 232 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
= 252 0
imp 7912 7563
= 7 576
imp 7914 89
all 7915
imp 7916 89
* 569 252
+ 7918 1
= 7919 942
imp 7920 89
imp 7917 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7846 7926
imp 7927 89
imp 7913 7928
imp 7929 89
imp 1161 909
* 1165 17
+ 7932 1
+ 252 7645
= 7933 7934
imp 7935 89
imp 1176 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 1169 7941
imp 7942 89
imp 7931 7943
imp 7944 89
imp 7945 5723
imp 7930 7946
imp 7911 7947
imp 7887 7948
all 7949
= 289 780
imp 7951 89
all 7952
imp 7953 89
imp 2577 3527
all 7955
all 7956
= 5258 2585
imp 7958 89
all 7959
imp 7960 89
+ 2590 780
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 7957 7970
imp 7971 89
imp 7972 89
imp 232 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
= 569 0
imp 7982 908
= 7 747
imp 7984 89
all 7985
imp 7986 89
+ 3868 1
= 7988 1163
imp 7989 89
imp 7987 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7850 7995
imp 7996 89
imp 7983 7997
imp 7998 89
imp 2622 909
* 1172 17
+ 8001 1
* 1171 780
+ 112 8003
= 8002 8004
imp 8005 89
imp 2631 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 2627 8011
imp 8012 89
imp 8000 8013
imp 8014 89
imp 8015 5926
imp 7999 8016
imp 7981 8017
imp 7954 8018
all 8019
all 8020
= 289 1523
imp 8022 89
all 8023
imp 8024 89
imp 5352 3799
all 8026
all 8027
= 2017 5358
imp 8029 89
all 8030
imp 8031 89
+ 5363 569
= 17 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
imp 8040 89
imp 8028 8041
imp 8042 89
imp 8043 89
imp 232 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
= 2047 1170
imp 8053 89
imp 1041 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 417 8059
imp 8060 89
imp 2046 8061
imp 8062 89
imp 5395 909
* 1121 17
+ 8065 1
* 1120 1523
+ 112 8067
= 8066 8068
imp 8069 89
imp 5404 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 5400 8075
imp 8076 89
imp 8064 8077
imp 8078 89
imp 8079 6118
imp 8063 8080
imp 8052 8081
imp 8025 8082
all 8083
all 8084
all 8085
= 2017 5595
imp 8087 89
all 8088
imp 8089 89
+ 5600 569
= 17 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8090 8096
imp 8097 89
imp 8098 89
imp 5592 8099
imp 8100 89
imp 8101 89
imp 232 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
= 2047 1119
imp 8111 89
imp 1041 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 417 8117
imp 8118 89
imp 2046 8119
imp 8120 89
imp 5632 909
* 2583 17
+ 8123 1
+ 112 5643
= 8124 8125
imp 8126 89
imp 5641 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 5637 8132
imp 8133 89
imp 8122 8134
imp 8135 89
+ 1120 1
= 8137 5
imp 8138 89
all 8139
imp 8140 89
imp 6290 8141
imp 8136 8142
imp 8121 8143
imp 8110 8144
imp 2009 8145
all 8146
all 8147
all 8148
all 8149
= 2017 5798
imp 8151 89
all 8152
imp 8153 89
+ 5803 569
= 17 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8154 8160
imp 8161 89
imp 8162 89
imp 5795 8163
imp 8164 89
imp 8165 89
imp 232 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 5835 909
* 5356 17
+ 8176 1
+ 112 5846
= 8177 8178
imp 8179 89
imp 5844 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 5840 8185
imp 8186 89
imp 8175 8187
imp 8188 89
= 169 6181
imp 8190 89
all 8191
imp 8192 89
imp 8193 2099
all 8194
all 8195
s 5796
* 8197 5
s 8198
= 722 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 112
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
imp 8212 89
imp 8196 8213
imp 8214 89
imp 8215 89
imp 232 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 2130
imp 8189 8225
imp 2058 8226
imp 8174 8227
imp 2009 8228
all 8229
all 8230
all 8231
all 8232
all 8233
spec 2141 968 2918
spec 8234 747 8235
spec 8150 252 8236
spec 8086 112 8237
spec 8021 17 8238
spec 7950 5 8239
spec 7883 1 8240
mp 7846 8241 2918
mp 7473 8242 2918
mp 7484 8243 2918
mp 7842 8244 2918
mp 5257 8245 2918
intro 8246
gen 8247
mp 5264 2918 8248
+ 252 569
+ 8250 1
= 8251 576
imp 8252 89
all 8253
imp 8254 89
= 7823 8250
imp 8256 89
all 8257
imp 8258 89
+ 17 1011
+ 8260 1
+ 569 576
= 8261 8262
imp 8263 89
all 8264
imp 8265 89
+ 8262 1
= 8267 5
imp 8268 89
all 8269
imp 8270 89
= 8261 5
imp 8272 89
all 8273
imp 8274 89
imp 8271 8275
imp 8266 8276
+ 112 1017
+ 8278 1
= 8279 17
imp 8280 89
all 8281
imp 8282 89
= 8279 5
imp 8284 89
all 8285
imp 8286 89
imp 108 8287
imp 8283 8288
all 8289
+ 127 252
+ 1 620
spec 125 8292 2918
spec 8290 8291 8293
spec 8277 569 8294
+ 6 569
+ 8296 1
= 8297 8250
imp 8298 89
all 8299
imp 8300 89
= 7823 8296
imp 8302 89
all 8303
imp 8304 89
+ 168 576
= 8261 8306
imp 8307 89
all 8308
imp 8309 89
+ 8306 1
= 8311 5
imp 8312 89
all 8313
imp 8314 89
imp 8315 8275
imp 8310 8316
+ 193 252
spec 8290 8318 8293
spec 8317 8291 8319
= 8292 8318
= 7822 1
imp 8322 8275
spec 110 8292 2918
spec 8323 8318 8324
+ 51 4610
= 1 8296
= 8296 1
+ 289 252
+ 51 5
+ 8330 1
+ 51 8
= 8331 8332
all 8333
spec 23 51 2918
spec 8334 1 8335
spec 8333 252 8336
+ 1 569
= 8296 8338
= 6 1
+ 1 51
spec 15 1 2918
spec 14 51 8342
+ 5 51
= 1 8344
= 8344 1
+ 1 0
s 8347
s 6407
= 8349 193
add0 1
law 8351
refl 8348
law 8353
subst 8350 8347 1 8352 8354
addS 1 0
law 8356
subst 8346 8348 193 8355 8357
refl 8341
law 8359
subst 8345 8341 193 8358 8360
subst 8340 8341 289 8343 8361
refl 8318
law 8363
subst 8339 193 289 8362 8364
subst 8328 8329 8326 8337 8365
subst 8327 8318 8326 8366 8364
+ 51 252
+ 1 8368
+ 5 289
= 8370 8332
spec 34 1 2918
spec 33 51 8372
spec 8371 252 8373
= 7822 8
= 846 1
= 3359 8338
spec 15 252 2918
spec 8377 51 8378
+ 569 51
= 1 8380
= 8380 1
= 4257 193
add0 252
law 8384
refl 4217
law 8386
subst 8383 4216 252 8385 8387
addS 252 0
law 8389
subst 8382 4217 620 8388 8390
refl 4674
law 8392
subst 8381 4674 620 8391 8393
subst 8376 4674 8368 8379 8394
refl 8292
law 8396
subst 8375 620 8368 8395 8397
subst 8322 8369 8326 8374 8398
subst 8322 8326 8318 8367 8399
mp 8321 8325 8400
mp 8305 8320 8401
= 8251 8250
imp 8403 89
all 8404
imp 8405 89
= 8311 8262
imp 8407 89
all 8408
imp 8409 89
imp 8271 8315
imp 8410 8411
+ 356 747
+ 8413 1
= 8414 17
imp 8415 89
all 8416
imp 8417 89
= 8414 5
imp 8419 89
all 8420
imp 8421 89
imp 108 8422
imp 8418 8423
all 8424
spec 125 8318 2918
spec 8425 8291 8426
spec 8412 8291 8427
+ 569 5
= 8311 8429
imp 8430 89
all 8431
imp 8432 89
imp 7609 8433
imp 740 8434
+ 356 17
+ 8436 1
+ 576 5
= 8437 8438
imp 8439 89
all 8440
imp 8441 89
imp 108 8442
imp 2361 8443
all 8444
+ 618 17
+ 8446 1
= 8447 135
imp 8448 89
all 8449
imp 8450 89
imp 108 8451
imp 1484 8452
all 8453
all 8454
spec 144 193 2918
spec 8455 127 8456
spec 8445 252 8457
spec 8435 252 8458
mp 1041 8459 2918
spec 92 252 2918
mp 5191 8460 8461
mp 8301 8428 8462
= 8291 8291
= 8250 1
imp 8465 8271
spec 110 8291 2918
spec 8466 8291 8467
refl 8291
law 8469
mp 8464 8468 8470
mp 8406 8463 8471
mp 8301 8402 8472
mp 8259 8295 8473
mp 8255 8474 2918
intro 8475
mp 7416 2918 2918
mp 8255 8476 8477
intro 8478
imp 7523 89
all 8480
spec 3635 969 3636
= 128 17
imp 8483 89
all 8484
imp 8485 89
imp 108 692
imp 8486 8487
all 8488
spec 125 5 2918
spec 8489 1 8490
spec 123 780 8491
= 619 5462
imp 8493 89
all 8494
imp 8495 89
+ 5467 127
= 17 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8496 8502
imp 8503 89
imp 8504 89
imp 6771 8505
imp 8506 89
imp 8507 89
imp 232 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 5686 1275
all 8517
all 8518
= 967 5692
imp 8520 89
all 8521
imp 8522 89
+ 5697 252
= 17 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8523 8529
imp 8530 89
imp 8531 89
imp 8519 8532
imp 8533 89
imp 8534 89
imp 232 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 7623 121
imp 8543 8544
imp 5889 963
all 8546
all 8547
= 619 5895
imp 8549 89
all 8550
imp 8551 89
+ 5900 127
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8560 89
imp 8548 8561
imp 8562 89
imp 8563 89
imp 232 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 7676 108
imp 8572 8573
all 8574
imp 4353 1377
imp 8576 89
imp 8577 89
imp 232 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 3824 108
imp 8586 8587
all 8588
all 8589
imp 1259 3383
all 8591
all 8592
imp 8593 1377
imp 8594 89
imp 8595 89
imp 232 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 1741
all 8605
all 8606
all 8607
imp 692 8608
spec 1747 17 2918
spec 8609 569 8610
mp 7175 8611 2918
spec 8590 2234 8612
spec 8575 5 8613
spec 8545 1 8614
mp 8516 8615 2918
mp 7523 8616 2918
mp 108 8492 8617
spec 7624 1 2918
mp 7523 8619 2918
mp 5512 8618 8620
mp 5885 2918 8621
intro 8622
gen 8623
mp 8481 8482 8624
intro 8625
dne 8626
intro 8627
gen 8628
mp 5284 2918 8629
intro 8630
mp 7416 8479 8631
intro 8632
mp 7828 8249 8633
intro 8634
subst 7388 1 112 7821 8635
intro 8636
= 25 168
imp 8638 89
all 8639
imp 8640 89
imp 186 108
imp 8641 8642
spec 125 1 2918
spec 124 193 8644
spec 8643 127 8645
spec 102 1 2918
mp 102 8646 8647
mp 1041 8648 2918
mp 7813 8637 8649
intro 8650
imp 186 302
imp 2996 8652
imp 108 302
imp 298 8654
all 8655
spec 125 51 2918
spec 8656 193 8657
spec 8653 127 8658
spec 3251 1 3252
mp 97 8660 4970
mp 293 8659 8661
mp 1041 8662 2918
mp 2009 8651 8663
mp 7377 2918 8664
intro 8665
mp 7378 7809 8666
intro 8667
dne 8668
intro 8669
mp 1053 2918 2918
intro 8671
intro 8672
mp 2253 2918 8673
intro 8674
dne 8675
mp 1053 8670 8676
intro 8677
mp 2252 2918 2918
intro 8679
intro 8680
mp 2253 2918 8681
intro 8682
dne 8683
mp 2252 8678 8684
intro 8685
mp 2254 2918 2918
intro 8687
intro 8688
mp 2256 2918 8689
intro 8690
dne 8691
mp 2254 8686 8692
intro 8693
mp 2227 2918 2918
intro 8695
intro 8696
mp 2256 2918 8697
intro 8698
dne 8699
mp 2227 8694 8700
intro 8701
mp 2257 2918 2918
intro 8703
intro 8704
mp 2259 2918 8705
intro 8706
dne 8707
mp 2257 8702 8708
intro 8709
mp 2216 2918 2918
intro 8711
intro 8712
mp 2259 2918 8713
intro 8714
dne 8715
mp 2216 8710 8716
intro 8717
mp 2260 8718 2918
mp 7377 2918 8719
intro 8720
gen 8721
mp 2262 2918 8722
intro 8723
dne 8724
mp 7334 2918 8725
intro 8726
gen 8727
mp 2265 2918 8728
intro 8729
dne 8730
mp 7291 2918 8731
intro 8732
gen 8733
mp 2268 2918 8734
intro 8735
dne 8736
intro 8737
intro 8738
intro 8739
gen 8740
gen 8741
gen 8742
gen 8743
gen 8744
gen 8745
mp 2321 7248 8746
intro 8747
imp 7444 830
all 8749
all 8750
= 619 7448
imp 8752 89
all 8753
imp 8754 89
+ 7453 127
= 17 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 89
imp 8751 8764
imp 8765 89
imp 8766 89
imp 232 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 7444 1888
all 8776
all 8777
= 722 7448
imp 8779 89
all 8780
imp 8781 89
+ 7453 112
= 17 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 89
imp 8778 8791
imp 8792 89
imp 8793 89
imp 232 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 5262 89
imp 5682 8803
imp 8804 89
imp 8805 89
imp 8802 8806
imp 8807 89
imp 8808 89
imp 8775 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 7533 830
all 8820
all 8821
= 619 7537
imp 8823 89
all 8824
imp 8825 89
+ 7542 127
= 17 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
imp 8834 89
imp 8822 8835
imp 8836 89
imp 8837 89
imp 232 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 7533 1888
all 8847
all 8848
= 722 7537
imp 8850 89
all 8851
imp 8852 89
+ 7542 112
= 17 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8853 8859
imp 8860 89
imp 8861 89
imp 8849 8862
imp 8863 89
imp 8864 89
imp 232 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 1927
imp 8874 89
imp 8875 89
imp 8846 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
spec 1942 569 2918
spec 8887 252 8888
= 2514 17
imp 8890 89
all 8891
imp 8892 89
= 2405 112
imp 8894 89
all 8895
imp 8896 89
= 5258 127
imp 8898 89
all 8899
imp 8900 89
= 5488 17
imp 8902 89
all 8903
imp 8904 89
imp 108 5492
imp 8905 8906
= 5718 17
imp 8908 89
all 8909
imp 8910 89
imp 108 5722
imp 8911 8912
all 8913
spec 125 1017 2918
spec 8914 1 8915
spec 8907 112 8916
mp 5262 8917 2918
imp 7444 2482
all 8919
all 8920
imp 8921 7462
imp 8922 89
imp 8923 89
imp 232 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 7533 2337
all 8933
all 8934
imp 8935 8835
imp 8936 89
imp 8937 89
imp 232 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 7533 3204
all 8947
all 8948
imp 8949 8862
imp 8950 89
imp 8951 89
imp 232 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 108
imp 8946 8961
imp 1115 2482
all 8963
all 8964
= 619 1123
imp 8966 89
all 8967
imp 8968 89
+ 1128 127
= 17 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8969 8975
imp 8976 89
imp 8977 89
imp 8965 8978
imp 8979 89
imp 8980 89
imp 232 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 1115 5547
all 8990
all 8991
= 722 1123
imp 8993 89
all 8994
imp 8995 89
+ 1128 112
= 17 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8996 9002
imp 9003 89
imp 9004 89
imp 8992 9005
imp 9006 89
imp 9007 89
imp 232 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 108
imp 8989 9017
all 9018
imp 3221 1377
imp 9020 89
imp 9021 89
imp 232 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
* 5 1164
s 9031
+ 9032 1
= 9033 258
imp 9034 89
all 9035
imp 9036 89
+ 263 9031
= 127 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
imp 251 9045
imp 1259 9046
all 9047
all 9048
imp 9049 1294
imp 9050 89
imp 9051 89
imp 232 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 108
imp 9030 9061
all 9062
all 9063
= 722 620
imp 9065 89
all 9066
imp 9067 89
imp 1259 5547
all 9069
all 9070
imp 9071 1377
imp 9072 89
imp 9073 89
imp 232 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 1741
all 9083
all 9084
all 9085
imp 1923 9086
spec 1747 168 2918
spec 9087 618 9088
= 113 252
imp 9090 89
all 9091
imp 9092 89
= 619 6
imp 9094 89
all 9095
imp 9096 89
imp 692 9097
spec 175 17 2918
spec 9098 127 9099
* 1524 112
+ 9101 1
* 1523 747
+ 569 9103
= 9102 9104
imp 9105 89
all 9106
imp 9107 89
imp 9093 9108
imp 9108 9093
imp 9110 89
imp 9109 9111
= 968 0
imp 9113 7563
= 289 1524
imp 9115 89
all 9116
imp 9117 89
= 7 943
imp 9119 89
all 9120
imp 9121 89
* 1524 252
+ 9123 1
= 9124 9104
imp 9125 89
imp 9122 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9118 9131
imp 9132 89
imp 9114 9133
imp 9134 89
= 289 943
imp 9136 89
all 9137
imp 9138 89
= 1524 0
imp 9140 7912
= 7 1164
imp 9142 89
all 9143
imp 9144 89
* 943 569
+ 9146 1
* 942 780
+ 576 9148
= 9147 9149
imp 9150 89
imp 9145 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9139 9156
imp 9157 89
imp 9141 9158
imp 9159 89
* 943 5
+ 9161 1
= 9162 9149
imp 9163 89
all 9164
imp 9165 89
imp 1634 9166
imp 9166 1634
imp 9168 89
imp 9167 9169
imp 9170 89
imp 9160 9171
imp 9139 9172
= 289 1164
imp 9174 89
all 9175
imp 9176 89
= 943 0
imp 9178 909
= 7 1171
imp 9180 89
all 9181
imp 9182 89
* 1164 17
+ 9184 1
* 1163 1523
+ 747 9186
= 9185 9187
imp 9188 89
imp 9183 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9177 9194
imp 9195 89
imp 9179 9196
imp 9197 89
* 1164 5
+ 9199 1
= 9200 9187
imp 9201 89
all 9202
imp 9203 89
imp 204 9204
imp 9204 204
imp 9206 89
imp 9205 9207
imp 9208 89
imp 9198 9209
imp 9177 9210
all 9211
* 1170 942
+ 780 9213
= 915 9214
imp 9215 89
imp 914 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 550 9221
imp 9222 89
imp 910 9223
imp 9224 89
= 1507 9214
imp 9226 89
all 9227
imp 9228 89
imp 204 9229
imp 9229 204
imp 9231 89
imp 9230 9232
imp 9233 89
imp 9225 9234
imp 550 9235
all 9236
all 9237
* 780 576
+ 252 9239
spec 1521 9240 2918
spec 9238 968 9241
spec 9212 127 9242
spec 9173 17 9243
spec 293 780 2918
mp 9118 9244 9245
mp 9135 9246 2918
mp 9110 2918 2918
intro 9248
intro 9249
mp 9112 9247 9250
intro 9251
dne 9252
s 9104
+ 9254 1
= 9255 9101
imp 9256 89
all 9257
imp 9258 89
* 9103 576
+ 780 9260
s 9261
+ 9262 1
= 9263 9261
imp 9264 89
all 9265
imp 9266 89
* 9239 569
+ 747 9268
spec 181 9269 2918
* 9101 576
+ 9271 1
= 9272 9261
imp 9273 89
all 9274
imp 9275 89
= 9263 9271
imp 9277 89
all 9278
imp 9279 89
* 9148 747
+ 1523 9281
s 9282
+ 9283 1
* 943 127
* 9285 747
= 9284 9286
imp 9287 89
all 9288
imp 9289 89
+ 9286 1
= 9291 5
imp 9292 89
all 9293
imp 9294 89
= 9284 5
imp 9296 89
all 9297
imp 9298 89
imp 9295 9299
imp 9290 9300
* 9186 780
+ 942 9302
s 9303
+ 9304 1
= 9305 17
imp 9306 89
all 9307
imp 9308 89
= 9305 5
imp 9310 89
all 9311
imp 9312 89
imp 108 9313
imp 9309 9314
all 9315
* 968 17
* 9317 569
s 9269
spec 125 9319 2918
spec 9316 9318 9320
spec 9301 9269 9321
* 576 9254
+ 9323 1
= 9324 9271
imp 9325 89
all 9326
imp 9327 89
= 9263 9323
imp 9329 89
all 9330
imp 9331 89
s 9149
* 747 9333
= 9284 9334
imp 9335 89
all 9336
imp 9337 89
+ 9334 1
= 9339 5
imp 9340 89
all 9341
imp 9342 89
imp 9343 9299
imp 9338 9344
s 9240
* 569 9346
spec 9316 9347 9320
spec 9345 9318 9348
= 9263 9262
imp 9350 89
all 9351
imp 9352 89
= 9284 9283
imp 9354 89
all 9355
imp 9356 89
imp 9299 9299
imp 9357 9358
spec 9316 9319 9320
spec 9359 9347 9360
= 9319 9319
= 9262 1
imp 9363 9299
spec 110 9319 2918
spec 9364 9319 9365
refl 9319
law 9367
mp 9362 9366 9368
mp 9353 9361 9369
* 576 846
+ 9371 9260
+ 9372 1
= 9373 9323
imp 9374 89
all 9375
imp 9376 89
= 9263 9372
imp 9378 89
all 9379
imp 9380 89
* 747 1011
+ 9382 9281
= 9284 9383
imp 9384 89
all 9385
imp 9386 89
+ 9383 1
= 9388 5
imp 9389 89
all 9390
imp 9391 89
imp 9392 9299
imp 9387 9393
* 569 620
+ 9395 9268
spec 9316 9396 9320
spec 9394 9347 9397
+ 9260 1
= 9399 9260
imp 9400 89
all 9401
imp 9402 89
= 5258 9371
imp 9404 89
all 9405
imp 9406 89
= 5488 9382
imp 9408 89
all 9409
imp 9410 89
+ 9281 1
= 9412 5
imp 9413 89
all 9414
imp 9415 89
+ 9382 5
= 9284 9417
imp 9418 89
all 9419
imp 9420 89
imp 9416 9421
imp 9411 9422
* 780 1017
= 5718 9424
imp 9425 89
all 9426
imp 9427 89
+ 942 17
s 9429
+ 9430 1
+ 9424 5
= 9431 9432
imp 9433 89
all 9434
imp 9435 89
imp 108 9436
imp 9428 9437
all 9438
= 5921 112
imp 9440 89
all 9441
imp 9442 89
+ 1163 17
s 9444
+ 9445 1
= 9446 135
imp 9447 89
all 9448
imp 9449 89
imp 108 9450
imp 9443 9451
all 9452
all 9453
spec 1495 747 2918
spec 9454 9395 9455
spec 9439 9268 9456
spec 9423 9268 9457
imp 7982 7912
* 576 569
+ 9460 1
= 9461 780
imp 9462 89
imp 7987 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 7850 9468
imp 9469 89
imp 9459 9470
imp 9471 89
= 576 0
imp 9473 191
= 7 780
imp 9475 89
all 9476
imp 9477 89
* 747 5
+ 9479 1
= 9480 1523
imp 9481 89
imp 9478 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 7887 9487
imp 9488 89
imp 9474 9489
imp 9490 89
* 747 6
= 5488 9492
imp 9493 89
all 9494
imp 9495 89
imp 9491 9496
imp 7887 9497
= 894 942
imp 9499 89
imp 480 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 298 9505
imp 9506 89
imp 932 9507
imp 9508 89
= 5718 1497
imp 9510 89
all 9511
imp 9512 89
imp 9509 9513
imp 298 9514
all 9515
spec 1505 747 2918
spec 9516 569 9517
spec 9498 252 9518
= 169 1119
imp 9520 89
all 9521
imp 9522 89
imp 9523 3465
all 9524
all 9525
s 9199
= 5258 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 780
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 89
imp 9526 9541
imp 9542 89
imp 9543 89
imp 232 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
= 169 2581
imp 9553 89
all 9554
imp 9555 89
imp 9556 3527
all 9557
all 9558
* 1171 5
s 9560
= 722 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 112
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
imp 9574 89
imp 9559 9575
imp 9576 89
imp 9577 89
imp 232 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 302
imp 4005 302
all 9588
spec 1765 576 2918
mp 7887 9590 2918
spec 9589 780 9591
spec 9587 569 9592
mp 9552 9593 2918
mp 7850 9519 9594
mp 9472 9595 2918
mp 9407 9458 9596
spec 92 9268 2918
mp 9403 9597 9598
mp 9381 9398 9599
= 9396 9347
= 9372 1
imp 9602 9392
spec 110 9396 2918
spec 9603 9347 9604
* 252 569
* 576 780
* 569 9607
+ 569 9608
+ 9606 9609
= 1 9323
= 9323 1
+ 252 9607
+ 51 9613
* 569 9614
* 747 1523
+ 569 9616
+ 51 9617
* 576 9618
= 9619 1
+ 9606 9608
+ 569 9621
* 569 576
+ 9623 1
+ 576 9624
+ 9623 3445
= 9625 9626
+ 747 8
+ 5 7658
= 9628 9629
all 9630
spec 34 569 2918
spec 9631 9606 9632
spec 9627 9608 9633
* 569 51
* 569 9613
+ 9635 9636
* 576 51
* 576 9617
+ 9638 9639
= 9640 1
+ 569 9636
+ 576 9639
= 9643 3445
= 9639 1
+ 7918 9608
* 576 9616
+ 9460 9647
+ 1 9647
= 9648 9649
* 576 1
= 9651 4423
spec 66 569 2918
spec 9652 252 9653
refl 9646
law 9655
subst 9650 7918 9606 9654 9656
* 576 3359
+ 9460 9651
= 9658 9659
* 747 8
* 747 1
+ 9479 9662
= 9661 9663
all 9664
spec 74 569 2918
spec 9665 252 9666
spec 9660 9607 9667
subst 9645 9646 9621 9657 9668
refl 9642
law 9670
subst 9644 9636 9621 9669 9671
+ 1 9639
= 9640 9673
spec 53 569 2918
refl 9637
law 9676
subst 9674 9635 569 9675 9677
subst 9641 9642 9622 9672 9678
* 576 289
+ 9638 9651
= 9680 9681
spec 9665 51 9666
spec 9682 9613 9683
subst 9620 9637 9622 9679 9684
subst 9620 9622 9610 9634 9685
= 9323 9651
= 9254 1
+ 9613 51
+ 9617 51
= 9690 1
+ 51 9607
+ 252 9692
+ 569 289
+ 51 3359
= 9694 9695
+ 576 8
+ 5 3445
= 9697 9698
all 9699
spec 34 252 2918
spec 9700 51 9701
spec 9696 9607 9702
+ 9607 51
+ 252 9704
+ 9616 51
+ 569 9706
= 9707 3359
+ 9616 1
+ 1 9616
= 9709 9710
spec 15 9607 2918
spec 9711 51 9712
refl 9705
law 9714
subst 9708 9704 9692 9713 9715
+ 9617 1
+ 569 9709
= 9717 9718
+ 8438 1
= 9720 9697
all 9721
spec 23 252 2918
spec 9722 9607 9723
spec 9719 51 9724
subst 9691 9705 9693 9716 9725
subst 9691 9693 9614 9703 9726
s 9613
= 1 9690
+ 9613 0
s 9730
+ 9617 0
s 9732
= 9733 193
add0 9613
law 9735
refl 9731
law 9737
subst 9734 9730 9613 9736 9738
addS 9613 0
law 9740
subst 9691 9731 9728 9739 9741
refl 9689
law 9743
subst 9729 9689 9728 9742 9744
= 9254 193
= 9104 3359
* 1523 1
* 1 1523
= 9748 9749
spec 66 780 2918
spec 9750 576 9751
refl 9240
law 9753
subst 9747 9239 9607 9752 9754
refl 9346
law 9756
subst 9746 9240 9613 9755 9757
subst 9688 9728 9689 9745 9758
subst 9688 9689 9614 9727 9759
refl 9347
law 9761
subst 9687 9346 9614 9760 9762
subst 9612 9615 9610 9686 9763
subst 9611 9347 9610 9764 9762
+ 9606 569
+ 9766 9608
+ 9623 576
+ 9768 1
= 9769 9626
* 576 747
+ 9771 5
+ 9772 1
+ 9771 8
= 9773 9774
all 9775
spec 23 9606 2918
spec 9776 569 9777
spec 9770 9608 9778
+ 9766 9268
+ 9768 9260
= 9781 9769
= 9260 1
* 9607 569
* 9616 576
= 9785 1
* 569 780
* 576 9787
* 576 1523
* 747 9789
= 9790 1
* 9623 780
* 9771 1
* 576 9662
= 9793 9794
* 9479 1
* 747 59
= 9796 9797
all 9798
spec 86 569 2918
spec 9799 576 9800
spec 9795 780 9801
* 9460 780
* 747 576
* 9804 1523
= 9805 9749
* 1 747
= 9662 9807
spec 66 576 2918
spec 9808 569 9809
refl 9803
law 9811
subst 9806 9460 9623 9810 9812
= 1 9805
* 9804 1
* 747 9651
= 9815 9816
* 780 5
* 9818 1
* 780 59
= 9819 9820
all 9821
spec 86 576 2918
spec 9822 569 9823
spec 9817 780 9824
subst 9814 9803 9788 9825 9812
subst 9791 9803 9792 9813 9826
subst 9791 9792 9608 9802 9827
* 780 569
* 576 9829
* 1523 576
* 747 9831
= 9832 9662
spec 9750 569 9751
refl 9830
law 9835
subst 9833 9829 9787 9834 9836
* 9616 1
* 747 9748
= 9838 9839
spec 9822 780 9823
spec 9840 569 9841
subst 9786 9830 9788 9837 9842
subst 9786 9788 9608 9828 9843
= 9260 4423
refl 9268
law 9846
subst 9845 9239 9607 9752 9847
subst 9783 9784 9608 9844 9848
refl 9780
law 9850
subst 9782 9268 9608 9849 9851
+ 1 9260
= 9372 9853
= 9371 1
* 569 8368
+ 51 569
* 576 9857
= 9858 1
+ 569 9606
+ 1 576
= 3445 9861
spec 15 569 2918
spec 9862 9606 9863
+ 9635 7918
+ 9638 9460
= 9866 1
+ 569 7918
+ 576 9460
= 9869 3445
refl 9868
law 9871
subst 9870 7918 9606 9654 9872
+ 1 9460
= 9866 9874
refl 9865
law 9876
subst 9875 9635 569 9675 9877
subst 9867 9868 9860 9873 9878
spec 9682 252 9683
subst 9859 9865 9860 9879 9880
subst 9859 9860 9766 9864 9881
= 9371 9651
refl 9395
law 9884
subst 9883 620 8368 8395 9885
subst 9855 9856 9766 9882 9886
refl 9396
law 9888
subst 9854 9395 9766 9887 9889
subst 9602 9780 9767 9852 9890
subst 9602 9767 9610 9779 9891
subst 9602 9610 9347 9765 9892
mp 9601 9605 9893
mp 9377 9600 9894
mp 9332 9370 9895
mp 9332 9349 9896
= 9324 9323
imp 9898 89
all 9899
imp 9900 89
= 9339 9334
imp 9902 89
all 9903
imp 9904 89
imp 9343 9343
imp 9905 9906
s 9187
* 780 9908
+ 9909 1
= 9910 17
imp 9911 89
all 9912
imp 9913 89
= 9910 5
imp 9915 89
all 9916
imp 9917 89
imp 108 9918
imp 9914 9919
all 9920
spec 125 9347 2918
spec 9921 9347 9922
spec 9907 9318 9923
= 9347 9347
imp 9612 9343
spec 110 9347 2918
spec 9926 9347 9927
mp 9925 9928 9762
mp 9901 9924 9929
* 576 9101
+ 9931 1
= 9932 9271
imp 9933 89
all 9934
imp 9935 89
= 9324 9931
imp 9937 89
all 9938
imp 9939 89
* 747 9285
= 9339 9941
imp 9942 89
all 9943
imp 9944 89
+ 9941 1
= 9946 5
imp 9947 89
all 9948
imp 9949 89
imp 9950 9343
imp 9945 9951
* 569 9317
spec 9921 9953 9922
spec 9952 9318 9954
= 3445 576
imp 9956 89
all 9957
imp 9958 89
= 7658 747
imp 9960 89
all 9961
imp 9962 89
+ 9333 1
= 9964 5
imp 9965 89
all 9966
imp 9967 89
= 9339 9479
imp 9969 89
all 9970
imp 9971 89
imp 9968 9972
imp 9963 9973
+ 780 1
= 9975 780
imp 9976 89
all 9977
imp 9978 89
* 780 17
+ 9980 1
= 9981 9818
imp 9982 89
all 9983
imp 9984 89
imp 108 9985
imp 9979 9986
all 9987
+ 1523 1
= 9989 112
imp 9990 89
all 9991
imp 9992 89
* 1523 17
+ 9994 1
= 9995 148
imp 9996 89
all 9997
imp 9998 89
imp 108 9999
imp 9993 10000
all 10001
all 10002
spec 157 569 2918
spec 10003 569 10004
spec 9988 9346 10005
spec 9974 9317 10006
spec 92 569 2918
mp 9959 10007 10008
mp 9259 10009 2918
mp 9940 9955 10010
= 9953 9318
= 9931 1
imp 10013 9950
spec 110 9953 2918
spec 10014 9318 10015
* 17 569
* 17 9787
+ 10017 10018
= 1 9271
= 9271 1
* 17 780
+ 17 10022
* 10023 569
+ 112 4834
* 10025 576
= 10026 1
* 10022 569
+ 10017 10028
* 112 576
* 4834 576
+ 10030 10031
+ 10030 1
= 10032 10033
= 10031 1
* 17 9829
* 112 9831
= 10037 311
refl 10036
law 10039
subst 10038 9829 9787 9834 10040
* 4834 1
* 112 9748
= 10042 10043
all 4547
spec 86 17 2918
spec 10045 780 10046
spec 10044 569 10047
subst 10035 10036 10018 10041 10048
refl 10029
law 10050
subst 10034 10028 10018 10049 10051
* 10025 1
+ 311 10042
= 10053 10054
* 4684 1
+ 3638 59
= 10056 10057
all 10058
spec 80 17 2918
spec 10059 10022 10060
spec 10055 569 10061
subst 10027 10029 10019 10052 10062
= 9271 4423
= 9101 1
+ 51 780
* 10066 17
+ 51 1523
* 10068 112
= 10069 1
+ 2525 9980
* 1523 112
+ 6429 10072
= 10073 1
+ 17 9980
+ 112 10072
= 10076 113
spec 9750 17 9751
refl 10075
law 10079
subst 10077 9980 10022 10078 10080
+ 1 10072
= 10073 10082
spec 56 17 2918
refl 10071
law 10085
subst 10083 2525 17 10084 10086
subst 10074 10075 10023 10081 10087
* 10068 1
+ 55 9748
= 10089 10090
* 8330 1
+ 55 59
= 10092 10093
all 10094
spec 80 51 2918
spec 10095 780 10096
spec 10091 17 10097
subst 10070 10071 10023 10088 10098
= 9101 1306
= 1524 1
+ 780 51
+ 1 1523
= 9989 10103
spec 15 780 2918
spec 10104 51 10105
+ 1523 51
= 1 10107
= 10107 1
+ 780 0
s 10110
+ 1523 0
s 10112
= 10113 193
add0 780
law 10115
refl 10111
law 10117
subst 10114 10110 780 10116 10118
addS 780 0
law 10120
subst 10109 10111 968 10119 10121
refl 10102
law 10123
subst 10108 10102 968 10122 10124
subst 10101 10102 10066 10106 10125
refl 9317
law 10127
subst 10100 968 10066 10126 10128
subst 10065 10067 10023 10099 10129
refl 9318
law 10131
subst 10064 9317 10023 10130 10132
subst 10021 10024 10019 10063 10133
subst 10020 9318 10019 10134 10132
* 569 10023
* 576 10025
= 10137 1
* 569 17
* 569 10022
+ 10139 10140
* 576 4834
+ 3868 10142
= 10143 1
+ 10017 10140
+ 10030 10142
= 10146 10033
= 10142 1
* 10017 780
* 10030 1
* 112 9651
= 10150 10151
spec 10045 569 10046
spec 10152 780 10153
* 10139 780
* 3868 1523
= 10156 9749
spec 9652 17 9653
refl 10155
law 10159
subst 10157 10139 10017 10158 10160
= 1 10156
* 3868 1
* 576 311
= 10163 10164
spec 9799 17 9800
spec 10165 780 10166
subst 10162 10155 10140 10167 10160
subst 10148 10155 10149 10161 10168
subst 10148 10149 10018 10154 10169
refl 10145
law 10171
subst 10147 10140 10018 10170 10172
+ 1 10142
= 10143 10174
refl 10141
law 10176
subst 10175 10139 10017 10158 10177
subst 10144 10145 10019 10173 10178
* 576 113
+ 3868 9651
= 10180 10181
spec 9665 17 9666
spec 10182 10022 10183
subst 10138 10141 10019 10179 10184
= 9931 9651
refl 9953
law 10187
subst 10186 9317 10023 10130 10188
subst 10013 10136 10019 10185 10189
subst 10013 10019 9318 10135 10190
mp 10012 10016 10191
mp 9936 10011 10192
mp 9328 9930 10193
mp 9328 9897 10194
mp 9280 9322 10195
+ 17 9260
+ 10197 1
= 10198 9261
imp 10199 89
all 10200
imp 10201 89
= 9272 10197
imp 10203 89
all 10204
imp 10205 89
+ 112 9281
= 9291 10207
imp 10208 89
all 10209
imp 10210 89
+ 10207 1
= 10212 5
imp 10213 89
all 10214
imp 10215 89
imp 10216 9295
imp 10211 10217
* 1179 780
+ 10219 1
= 10220 17
imp 10221 89
all 10222
imp 10223 89
= 10220 5
imp 10225 89
all 10226
imp 10227 89
imp 108 10228
imp 10224 10229
all 10230
+ 5 9268
spec 125 9318 2918
spec 10231 10232 10233
spec 10218 9269 10234
imp 7533 1275
all 10236
all 10237
= 967 7537
imp 10239 89
all 10240
imp 10241 89
+ 7542 252
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 10250 89
imp 10238 10251
imp 10252 89
imp 10253 89
imp 232 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
* 9285 5
+ 10263 1
* 9148 5
+ 112 10265
= 10264 10266
imp 10267 89
all 10268
imp 10269 89
imp 9586 10270
imp 10262 10271
imp 1118 8978
imp 10273 89
imp 10274 89
imp 232 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
= 169 1110
imp 10284 89
all 10285
imp 10286 89
imp 10287 3799
all 10288
all 10289
* 1120 5
s 10291
= 722 10292
imp 10293 89
all 10294
imp 10295 89
* 1 10292
+ 10297 112
= 17 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10296 10303
imp 10304 89
imp 10305 89
imp 10290 10306
imp 10307 89
imp 10308 89
imp 232 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
* 1179 5
+ 10318 1
* 9186 5
+ 17 10320
= 10319 10321
imp 10322 89
all 10323
imp 10324 89
imp 10317 10325
imp 10283 10326
all 10327
imp 4374 1793
imp 10329 89
imp 10330 89
imp 232 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 1259 4062
all 10340
all 10341
imp 10342 1294
imp 10343 89
imp 10344 89
imp 232 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
* 356 569
* 10354 5
+ 10355 1
* 112 942
* 10357 5
+ 17 10358
= 10356 10359
imp 10360 89
all 10361
imp 10362 89
imp 10353 10363
imp 10339 10364
all 10365
all 10366
imp 1774 3383
all 10368
all 10369
imp 10370 1793
imp 10371 89
imp 10372 89
imp 232 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
* 7113 5
+ 10382 1
= 10383 1994
imp 10384 89
all 10385
imp 10386 89
imp 1305 10387
imp 10381 10388
all 10389
all 10390
all 10391
spec 2004 17 2918
spec 10392 576 10393
spec 10367 780 10394
spec 10328 5 10395
spec 10272 569 10396
mp 8775 10397 2918
mp 9552 10398 2918
mp 10206 10235 10399
= 113 1523
imp 10401 89
all 10402
imp 10403 89
+ 1523 5
= 10212 10405
imp 10406 89
all 10407
imp 10408 89
imp 9416 10409
imp 10404 10410
= 128 942
imp 10412 89
all 10413
imp 10414 89
+ 942 5
= 134 10416
imp 10417 89
all 10418
imp 10419 89
imp 108 10420
imp 10415 10421
all 10422
= 1044 112
imp 10424 89
all 10425
imp 10426 89
+ 252 17
+ 10428 1
= 10429 135
imp 10430 89
all 10431
imp 10432 89
imp 108 10433
imp 10427 10434
all 10435
all 10436
spec 144 5 2918
spec 10437 747 10438
spec 10423 9268 10439
spec 10411 9268 10440
mp 5682 10441 2918
mp 9403 10442 9598
mp 10202 10400 10443
mp 9276 10196 10444
mp 9267 9270 10445
intro 10446
dne 10447
intro 10448
imp 9108 89
+ 9285 1
= 10451 5
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
= 7 9285
imp 10457 89
all 10458
imp 10459 89
imp 10456 10460
spec 616 9317 2918
spec 10461 9240 10462
mp 10450 10463 2918
mp 9259 10449 10464
intro 10465
dne 10466
mp 9108 9253 10467
mp 9093 9100 10468
mp 9068 9089 10469
spec 9064 968 10470
spec 9019 1 10471
spec 8962 112 10472
mp 8802 10473 2918
mp 8932 10474 2918
mp 421 8918 10475
intro 10476
mp 5262 2918 2918
intro 10478
intro 10479
mp 8804 2918 10480
intro 10481
dne 10482
mp 5262 10477 10483
intro 10484
mp 5682 2918 2918
intro 10486
intro 10487
mp 8804 2918 10488
intro 10489
dne 10490
mp 5682 10485 10491
intro 10492
mp 8805 2918 2918
intro 10494
intro 10495
mp 8807 2918 10496
intro 10497
dne 10498
mp 8805 10493 10499
intro 10500
mp 8802 2918 2918
intro 10502
intro 10503
mp 8807 2918 10504
intro 10505
dne 10506
mp 8802 10501 10507
intro 10508
mp 8808 2918 2918
intro 10510
intro 10511
mp 8810 2918 10512
intro 10513
dne 10514
mp 8808 10509 10515
intro 10516
mp 8775 2918 2918
intro 10518
intro 10519
mp 8810 2918 10520
intro 10521
dne 10522
mp 8775 10517 10523
intro 10524
mp 8811 10525 2918
mp 8901 2918 10526
intro 10527
gen 10528
mp 8813 2918 10529
intro 10530
dne 10531
mp 8897 2918 10532
intro 10533
gen 10534
mp 8816 2918 10535
intro 10536
dne 10537
mp 8893 2918 10538
intro 10539
gen 10540
mp 8819 8889 10541
intro 10542
dne 10543
intro 10544
intro 10545
intro 10546
intro 10547
intro 10548
gen 10549
gen 10550
gen 10551
gen 10552
gen 10553
gen 10554
gen 10555
mp 2142 8748 10556
intro 10557
imp 2870 963
all 10559
all 10560
= 619 2876
imp 10562 89
all 10563
imp 10564 89
+ 2881 127
= 17 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 10573 89
imp 10561 10574
imp 10575 89
imp 10576 89
imp 232 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
* 2557 5
+ 10586 1
* 484 5
+ 17 10588
= 10587 10589
imp 10590 89
all 10591
imp 10592 89
imp 1831 10593
imp 10585 10594
all 10595
all 10596
imp 2002 10597
all 10598
imp 1947 1275
all 10600
all 10601
imp 10602 3095
imp 10603 89
imp 10604 89
imp 232 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 236 830
all 10614
all 10615
imp 10616 1349
imp 10617 89
imp 10618 89
imp 232 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
* 6458 5
+ 10628 1
* 0 112
* 10630 5
+ 17 10631
= 10629 10632
imp 10633 89
all 10634
imp 10635 89
imp 10627 10636
imp 10613 10637
all 10638
all 10639
ind 2002
* 51 252
* 10642 17
+ 10643 1
* 0 127
* 10645 17
+ 5 10646
= 10644 10647
imp 10648 89
all 10649
imp 10650 89
= 2017 1952
imp 10652 89
all 10653
imp 10654 89
+ 1957 569
= 17 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10655 10661
imp 10662 89
imp 10663 89
imp 10602 10664
imp 10665 89
imp 10666 89
imp 232 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 1947 963
all 10676
all 10677
= 967 1952
imp 10679 89
all 10680
imp 10681 89
+ 1957 252
= 17 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10682 10688
imp 10689 89
imp 10690 89
imp 10678 10691
imp 10692 89
imp 10693 89
imp 232 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10678 1966
imp 10703 89
imp 10704 89
imp 232 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 1450
imp 10702 10714
imp 1947 3298
all 10716
all 10717
imp 10718 3095
imp 10719 89
imp 10720 89
imp 232 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10718 1966
imp 10730 89
imp 10731 89
imp 232 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 104
imp 10729 10741
all 10742
imp 8593 1294
imp 10744 89
imp 10745 89
imp 232 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 104
imp 8604 10755
all 10756
all 10757
spec 1393 112 2918
spec 10758 51 10759
spec 10743 5 10760
spec 10715 112 10761
mp 10613 10762 2918
spec 1977 112 2918
mp 10675 10763 10764
subst 1414 5 112 10765 4520
* 10642 5
+ 10767 1
* 10645 5
+ 252 10769
= 10768 10770
imp 10771 89
all 10772
imp 10773 89
imp 4205 1361
spec 1363 17 2918
spec 10775 1 10776
mp 10627 10777 2918
subst 3599 1 51 10778 3601
* 6429 51
* 0 17
* 10781 51
+ 112 10782
= 10780 10783
* 6458 51
= 10785 1
* 10642 51
+ 10787 1
= 10788 5
imp 10789 89
all 10790
imp 10791 89
imp 10786 10792
spec 110 10780 2918
spec 10793 10783 10794
* 10630 51
+ 127 10796
= 1 10797
= 10797 1
= 10797 128
= 10796 1
* 0 51
spec 49 51 2918
= 10796 52
spec 49 17 2918
refl 10782
law 10806
subst 10804 10781 0 10805 10807
subst 10801 10802 0 10803 10808
refl 10783
law 10810
subst 10800 10782 0 10809 10811
subst 10799 4339 112 6585 10812
subst 10798 10783 112 10813 10811
* 112 51
spec 53 112 2918
= 10785 52
spec 56 112 2918
refl 10780
law 10819
subst 10817 6429 112 10818 10820
subst 10786 10815 112 10816 10821
subst 10786 112 10783 10814 10822
mp 10784 10795 10823
subst 10774 51 1 10779 10824
subst 10651 112 5 10766 10825
intro 10826
intro 10827
gen 10828
gen 10829
mp 10640 10641 10830
= 169 1017
imp 10832 89
all 10833
imp 10834 89
imp 10835 3298
all 10836
all 10837
s 1581
= 722 10839
imp 10840 89
all 10841
imp 10842 89
* 1 10839
+ 10844 112
= 17 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10843 10850
imp 10851 89
imp 10852 89
imp 10838 10853
imp 10854 89
imp 10855 89
imp 232 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
= 17 4365
imp 10865 89
imp 10864 10866
imp 10867 89
imp 10868 89
all 10869
imp 3036 3298
all 10871
all 10872
imp 10873 3056
imp 10874 89
imp 10875 89
imp 232 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 1843 3383
all 10885
all 10886
imp 10887 1904
imp 10888 89
imp 10889 89
imp 232 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 4402
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10884 10903
spec 4432 168 4433
spec 10904 5 10905
mp 10585 10906 2918
* 857 569
* 10908 17
+ 10909 1
* 7042 17
+ 112 10911
= 10910 10912
imp 10913 89
all 10914
imp 10915 89
imp 3301 3429
imp 10917 89
imp 10918 89
imp 232 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 10866
imp 10928 89
imp 10929 89
all 10930
imp 10835 963
all 10932
all 10933
= 619 10839
imp 10935 89
all 10936
imp 10937 89
+ 10844 127
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 89
imp 10934 10947
imp 10948 89
imp 10949 89
imp 232 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 1843 3298
all 10959
all 10960
imp 10961 1904
imp 10962 89
imp 10963 89
imp 232 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 3386 3728
imp 10973 89
imp 10974 89
imp 232 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 4402
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10972 10988
spec 4432 112 4433
spec 10989 5 10990
mp 10958 10991 2918
* 1570 576
* 10993 112
+ 10994 1
* 7079 112
+ 127 10996
= 10995 10997
imp 10998 89
all 10999
imp 11000 89
* 1008 747
* 11002 127
+ 11003 1
* 846 576
* 11005 127
+ 5 11006
= 11004 11007
imp 11008 89
all 11009
imp 11010 89
subst 7389 112 1318 2918 7398
* 11002 5
+ 11013 1
* 112 747
* 11005 5
+ 11015 11016
= 11014 11017
imp 11018 89
all 11019
imp 11020 89
refl 17
law 11022
subst 1395 17 4365 2918 11023
* 10993 1318
* 620 576
* 11026 576
* 11027 5
* 9606 576
* 11029 5
+ 11028 11030
+ 11025 11031
+ 11032 1
* 17 576
* 7079 1318
+ 11034 11035
+ 11036 11031
= 11033 11037
imp 11038 89
all 11039
imp 11040 89
* 11002 11034
+ 11042 5
+ 11043 1
* 11005 11034
+ 11015 11045
+ 11046 5
= 11044 11047
imp 11048 89
all 11049
imp 11050 89
+ 11042 1
= 11052 11046
imp 11053 89
all 11054
imp 11055 89
imp 11051 11056
* 618 569
* 11058 569
* 11059 1
* 127 252
* 11061 569
* 11062 1
+ 11060 11063
* 1012 780
* 11065 11015
+ 11066 5
+ 11067 1
= 11068 18
imp 11069 89
all 11070
imp 11071 89
+ 11066 1
= 11073 17
imp 11074 89
all 11075
imp 11076 89
imp 11072 11077
all 11078
* 7042 4365
+ 1318 11080
* 10908 4365
spec 166 11082 2918
spec 11079 11081 11083
spec 11057 11064 11084
* 11026 5
* 11086 576
* 216 576
* 11088 569
* 11089 1279
+ 11087 11090
+ 11091 1
= 11092 11037
imp 11093 89
all 11094
imp 11095 89
= 11033 11091
imp 11097 89
all 11098
imp 11099 89
* 846 747
* 11101 747
* 11102 17
* 9623 747
* 11104 17
+ 11103 11105
+ 11042 11106
+ 11107 1
* 11101 17
* 11109 747
* 216 747
* 11111 576
* 846 17
* 11112 11113
+ 11110 11114
= 11108 11115
imp 11116 89
all 11117
imp 11118 89
+ 11115 1
= 11120 5
imp 11121 89
all 11122
imp 11123 89
= 11108 5
imp 11125 89
all 11126
imp 11127 89
imp 11124 11128
imp 11119 11129
+ 11081 11064
* 1011 780
* 11132 780
* 11133 112
* 9771 780
* 11135 112
+ 11134 11136
+ 11066 11137
+ 11138 1
= 11139 17
imp 11140 89
all 11141
imp 11142 89
= 11139 5
imp 11144 89
all 11145
imp 11146 89
imp 108 11147
imp 11143 11148
all 11149
* 11058 1
* 11151 569
* 216 569
* 11153 252
* 11154 628
+ 11152 11155
+ 11082 11064
spec 125 11157 2918
spec 11150 11156 11158
spec 11130 11131 11159
= 11157 11156
= 11032 1
imp 11162 11128
spec 110 11157 2918
spec 11163 11156 11164
* 127 9606
* 1 11166
* 569 569
* 127 11168
* 1 11169
* 1 9606
* 1 11168
+ 11171 11172
+ 11171 11173
+ 11170 11174
+ 11167 11175
+ 11167 11176
= 1 11091
= 11091 1
+ 11170 11172
+ 11171 11171
+ 11167 11181
+ 11167 11182
+ 11180 11183
* 576 576
* 252 11185
* 5 11186
* 5 11185
+ 11187 11188
* 252 9623
* 5 11190
* 5 9623
+ 11192 11192
+ 11191 11193
+ 11191 11194
+ 11189 11195
= 11196 1
+ 11167 11174
+ 11167 11198
+ 11170 11199
+ 11192 11188
+ 11192 11201
+ 11191 11202
+ 11191 11203
+ 11187 11204
= 11205 1
+ 11170 11198
+ 11167 11207
+ 11187 11203
+ 11191 11209
+ 11191 1
= 11210 11211
+ 11187 11211
+ 11187 1
+ 11191 11214
= 11213 11215
* 747 747
* 569 11217
* 17 11218
+ 11219 8
+ 11219 1
+ 5 11221
= 11220 11222
all 11223
spec 34 11170 2918
spec 11224 11167 11225
spec 11216 11174 11226
refl 11208
law 11228
subst 11212 11207 11176 11227 11229
spec 11216 11198 11226
subst 11206 11208 11177 11230 11231
+ 11172 11183
+ 11170 11233
+ 11188 11195
+ 11187 11235
= 11236 11214
= 11235 1
+ 11172 11182
+ 11167 11239
+ 11188 11194
+ 11191 11241
= 11242 11211
= 11241 1
+ 11172 11181
+ 11167 11245
+ 11188 11193
+ 11191 11247
= 11248 11211
= 11247 1
+ 11172 11171
+ 11171 11251
+ 11188 11192
+ 11192 11253
+ 11192 1
= 11254 11255
+ 11188 1
+ 1 11188
= 11257 11258
spec 15 11172 2918
spec 11259 11171 11260
refl 11252
law 11262
subst 11256 11251 11173 11261 11263
+ 11188 11255
+ 11192 11257
= 11265 11266
* 17 11217
+ 11268 8
+ 11268 1
+ 5 11270
= 11269 11271
all 11272
spec 34 11172 2918
spec 11273 11171 11274
spec 11267 11171 11275
subst 11250 11252 11174 11264 11276
refl 11246
law 11278
subst 11249 11245 11174 11277 11279
+ 11188 11211
+ 11191 11257
= 11281 11282
spec 11273 11167 11274
spec 11283 11181 11284
subst 11244 11246 11198 11280 11285
refl 11240
law 11287
subst 11243 11239 11198 11286 11288
spec 11283 11182 11284
subst 11238 11240 11199 11289 11290
refl 11234
law 11292
subst 11237 11233 11199 11291 11293
+ 11189 1
+ 11187 11257
= 11295 11296
+ 11219 5
+ 11298 1
= 11299 11220
all 11300
spec 23 11170 2918
spec 11301 11172 11302
spec 11297 11183 11303
subst 11197 11234 11200 11294 11304
subst 11197 11200 11177 11232 11305
+ 11180 11155
+ 11189 11090
= 11308 11295
= 11090 1
+ 9606 9606
+ 1 4537
* 11311 11312
+ 9623 9623
+ 5 253
* 11314 11315
= 11316 1
+ 11167 11171
+ 11318 11318
+ 11191 11192
+ 11320 11320
= 11321 1
+ 11171 11318
+ 11167 11323
+ 11192 11320
+ 11191 11325
= 11326 11211
+ 11192 11211
+ 11191 11255
= 11328 11329
* 17 9771
+ 11331 8
+ 11331 1
+ 5 11333
= 11332 11334
all 11335
spec 34 11171 2918
spec 11336 11167 11337
spec 11330 11171 11338
refl 11324
law 11340
subst 11327 11323 11182 11339 11341
+ 11320 1
= 11343 11329
* 569 9771
* 17 11345
+ 11346 5
+ 11347 1
+ 11346 8
= 11348 11349
all 11350
spec 23 11167 2918
spec 11351 11171 11352
spec 11344 11318 11353
subst 11322 11324 11183 11342 11354
* 9606 11312
+ 11356 11356
* 9623 11315
+ 11358 11358
= 11359 1
+ 11318 11356
+ 11320 11358
= 11362 11343
= 11358 1
+ 11171 11167
+ 1 11192
= 11255 11366
spec 15 11171 2918
spec 11367 11167 11368
* 9606 1
* 9606 4537
+ 11370 11371
* 9623 5
* 9623 253
+ 11373 11374
= 11375 1
+ 11171 11371
+ 11192 11374
= 11378 11255
= 11374 1
* 127 569
* 1 11381
* 252 11382
* 252 576
* 5 11384
* 569 11385
= 11386 1
* 252 11381
* 1 11388
* 569 11384
* 5 11390
= 11391 59
= 11390 1
* 569 1
* 252 11394
= 11370 11395
* 569 5
* 11397 1
* 569 59
= 11398 11399
all 11400
spec 86 127 2918
spec 11401 252 11402
spec 11396 569 11403
* 7852 569
* 7918 576
= 11406 4423
= 11394 4400
spec 66 252 2918
spec 11408 127 11409
refl 11405
law 11411
subst 11407 7852 11061 11410 11412
= 1 11406
* 7918 1
* 569 3643
= 11415 11416
* 576 5
* 11418 1
* 576 59
= 11419 11420
all 11421
spec 86 252 2918
spec 11422 127 11423
spec 11417 569 11424
subst 11414 11405 11388 11425 11412
subst 11393 11405 11062 11413 11426
subst 11393 11062 11166 11404 11427
refl 11389
law 11429
subst 11392 11388 11166 11428 11430
* 4365 11381
* 1318 1
* 5 11394
= 11433 11434
spec 85 252 4533
spec 11435 11381 11436
* 3643 11381
* 11397 11384
* 1 11384
= 11439 11440
spec 11408 1 11409
refl 11438
law 11443
subst 11441 3643 4365 11442 11444
= 1 11439
spec 11422 1 11423
spec 11400 11381 11447
subst 11446 11438 11383 11448 11444
subst 11387 11438 11432 11445 11449
subst 11387 11432 11389 11437 11450
subst 11387 11389 11167 11431 11451
* 569 4537
* 252 11453
* 576 253
* 569 11455
= 11456 11394
= 11455 1
* 1 4445
* 5 2071
= 11460 59
spec 9652 127 9653
refl 11459
law 11463
subst 11461 4445 11381 11462 11464
* 4400 127
* 815 1
* 5 9651
= 11467 11468
spec 85 569 4533
spec 11469 127 11470
* 11394 127
* 11418 252
= 11473 4365
spec 9652 1 9653
refl 11472
law 11476
subst 11474 11394 4400 11475 11477
= 1 11473
spec 9799 1 9800
spec 11421 127 11480
subst 11479 11472 11453 11481 11477
subst 11458 11472 11466 11478 11482
subst 11458 11466 11459 11471 11483
subst 11458 11459 11382 11465 11484
refl 11454
law 11486
subst 11457 11453 11382 11485 11487
* 9623 1
* 569 9651
= 11489 11490
spec 11422 569 11423
spec 11491 4537 11492
subst 11380 11454 11383 11488 11493
subst 11380 11383 11167 11452 11494
refl 11377
law 11496
subst 11379 11371 11167 11495 11497
+ 1 11374
= 11375 11499
= 11373 1
* 252 4400
* 569 815
= 11503 1
* 4365 569
spec 11435 569 11436
* 3643 569
* 11397 576
= 11508 4423
refl 11507
law 11510
subst 11509 3643 4365 11442 11511
= 1 11508
spec 11400 569 11447
subst 11513 11507 11502 11514 11511
subst 11504 11507 11505 11512 11515
subst 11504 11505 11171 11506 11516
* 569 11418
= 11518 11394
refl 11395
law 11520
subst 11519 11394 4400 11475 11521
spec 11491 1 11492
subst 11501 11395 11502 11522 11523
subst 11501 11502 11171 11517 11524
refl 11372
law 11526
subst 11500 11370 11171 11525 11527
subst 11376 11377 11365 11498 11528
* 9623 8
+ 11373 11489
= 11530 11531
* 9771 8
* 9771 5
+ 11534 9793
= 11533 11535
all 11536
spec 74 9606 2918
spec 11537 1 11538
spec 11532 4537 11539
subst 11364 11372 11365 11529 11540
subst 11364 11365 11318 11369 11541
refl 11361
law 11543
subst 11363 11356 11318 11542 11544
+ 1 11358
= 11359 11546
refl 11357
law 11548
subst 11547 11356 11318 11542 11549
subst 11360 11361 11319 11545 11550
* 11314 1
+ 11489 11489
= 11552 11553
* 9772 1
+ 9793 59
= 11555 11556
all 11557
spec 80 9606 2918
spec 11558 9606 11559
spec 11554 11312 11560
subst 11317 11357 11319 11551 11561
subst 11317 11319 11183 11355 11562
* 11311 628
* 11314 1279
= 11565 11552
= 1279 1
* 4660 1
* 8368 5
= 11569 1
+ 55 3638
+ 218 4548
= 11572 1
+ 1 3638
+ 5 4548
= 11575 8
= 3643 4365
spec 66 127 2918
spec 11577 1 11578
refl 11574
law 11580
subst 11576 3638 4537 11579 11581
+ 1 4548
= 11572 11583
spec 56 1 2918
refl 11571
law 11586
subst 11584 55 1 11585 11587
subst 11573 11574 11312 11582 11588
* 8368 1
+ 55 3643
= 11590 11591
spec 10095 127 10096
spec 11592 1 11593
subst 11570 11571 11312 11589 11594
= 1279 64
= 620 1
= 1 4674
= 4674 1
s 6541
= 4217 193
add0 127
law 11602
refl 11600
law 11604
subst 11601 6541 127 11603 11605
addS 127 0
law 11607
subst 11599 11600 618 11606 11608
refl 4672
law 11610
subst 11598 4672 618 11609 11611
subst 11597 4672 4660 4677 11612
refl 628
law 11614
subst 11596 618 4660 11613 11615
subst 11567 11568 11312 11595 11616
refl 11564
law 11618
subst 11566 628 11312 11617 11619
* 1 1279
= 11090 11621
= 11089 1
+ 569 569
* 11624 252
+ 576 576
* 11626 569
= 11627 1
+ 7918 7918
+ 9460 9460
= 11630 1
+ 9606 7918
+ 9623 9460
= 11633 9624
refl 11632
law 11635
subst 11634 7918 9606 9654 11636
= 11630 9874
refl 11629
law 11639
subst 11638 7918 9606 9654 11640
subst 11631 11632 11311 11637 11641
* 11626 1
+ 9651 9651
= 11643 11644
+ 747 5
* 11646 1
+ 9662 59
= 11647 11648
all 11649
spec 80 569 2918
spec 11650 569 11651
spec 11645 252 11652
subst 11628 11629 11311 11642 11653
= 11089 4400
= 11088 1
+ 51 51
* 11657 569
* 11657 576
= 11659 1
* 51 569
+ 11661 11661
* 51 576
+ 11663 11663
= 11664 1
+ 569 11661
+ 576 11663
= 11667 3445
spec 56 569 2918
refl 11666
law 11670
subst 11668 11661 569 11669 11671
+ 1 11663
= 11664 11673
refl 11662
law 11675
subst 11674 11661 569 11669 11676
subst 11665 11666 11624 11672 11677
* 11657 1
+ 55 55
= 11679 11680
spec 10095 51 10096
spec 11681 569 11682
subst 11660 11662 11624 11678 11683
= 11088 4423
= 1 11657
= 11657 1
+ 51 0
s 11688
= 11689 193
add0 51
law 11691
refl 11689
law 11693
subst 11690 11688 51 11692 11694
addS 51 0
law 11696
subst 11687 11689 216 11695 11697
refl 11657
law 11699
subst 11686 11657 216 11698 11700
refl 11153
law 11702
subst 11685 216 11657 11701 11703
subst 11656 11658 11624 11684 11704
refl 11154
law 11706
subst 11655 11153 11624 11705 11707
subst 11623 11625 11311 11654 11708
refl 11155
law 11710
subst 11622 11154 11311 11709 11711
subst 11310 11564 11313 11620 11712
subst 11310 11313 11183 11563 11713
refl 11307
law 11715
subst 11309 11155 11183 11714 11716
+ 1 11090
= 11091 11718
= 11087 1
+ 11382 4400
* 11721 569
+ 11385 815
* 11723 576
= 11724 1
* 11382 569
* 4400 569
+ 11726 11727
* 11385 576
* 815 576
+ 11729 11730
= 11731 1
+ 11170 11727
+ 11187 11730
= 11734 11214
spec 11469 569 11470
refl 11733
law 11737
subst 11735 11727 11172 11736 11738
+ 1 11730
= 11731 11740
= 11729 1
* 11381 569
* 1 11743
* 11384 576
* 5 11745
= 11746 59
* 11384 1
* 252 9651
= 11748 11749
spec 11401 569 11402
spec 11750 569 11751
refl 11744
law 11753
subst 11747 11743 11169 11752 11754
* 11385 1
* 5 11748
= 11756 11757
spec 85 11381 4533
spec 11758 569 11759
subst 11742 11744 11170 11755 11760
refl 11728
law 11762
subst 11741 11726 11170 11761 11763
subst 11732 11733 11180 11739 11764
* 11723 1
+ 11756 11467
= 11766 11767
* 569 747
* 17 11769
+ 11770 5
* 11771 1
* 11770 1
+ 11773 59
= 11772 11774
all 11775
spec 80 11382 2918
spec 11776 4400 11777
spec 11768 569 11778
subst 11725 11728 11180 11765 11779
= 11087 4423
= 11086 1
+ 11381 569
* 11783 1
+ 11384 576
* 11785 5
= 11786 1
* 11381 1
+ 11788 11394
* 11384 5
+ 11790 11418
= 11791 1
+ 11382 11394
+ 11385 11418
+ 11385 1
= 11794 11795
refl 11793
law 11797
subst 11796 11394 4400 11475 11798
+ 1 11418
= 11791 11800
= 11790 1
* 127 4400
* 252 815
= 11804 1
* 4537 569
* 253 1
* 5 3643
= 11807 11808
spec 85 127 4533
spec 11809 569 11810
* 3638 569
* 4548 576
= 11813 4423
refl 11812
law 11815
subst 11814 3638 4537 11579 11816
= 1 11813
spec 11401 1 11402
spec 4551 569 11819
subst 11818 11812 11803 11820 11816
subst 11805 11812 11806 11817 11821
subst 11805 11806 11382 11811 11822
* 127 11394
* 252 11418
= 11825 3643
refl 11824
law 11827
subst 11826 11394 4400 11475 11828
spec 11750 1 11751
subst 11802 11824 11803 11829 11830
subst 11802 11803 11382 11823 11831
refl 11789
law 11833
subst 11801 11788 11382 11832 11834
subst 11792 11793 11721 11799 11835
* 11785 1
+ 11748 9651
= 11837 11838
+ 11769 5
* 11840 1
* 11769 1
+ 11842 59
= 11841 11843
all 11844
spec 80 11381 2918
spec 11845 569 11846
spec 11839 1 11847
subst 11787 11789 11721 11836 11848
= 11086 64
= 11026 1
* 4660 569
* 8368 576
= 11853 1
+ 569 11381
spec 9862 11381 9863
+ 11661 11381
+ 11663 11384
+ 1 11384
= 11858 11859
refl 11857
law 11861
subst 11860 11661 569 11669 11862
spec 11592 569 11593
subst 11854 11857 11855 11863 11864
subst 11854 11855 11783 11856 11865
= 11026 4423
refl 11058
law 11868
subst 11867 618 4660 11613 11869
subst 11851 11852 11783 11866 11870
refl 11151
law 11872
subst 11850 11058 11783 11871 11873
subst 11782 11784 11721 11849 11874
refl 11152
law 11876
subst 11781 11151 11721 11875 11877
subst 11720 11722 11180 11780 11878
refl 11156
law 11880
subst 11719 11152 11180 11879 11881
subst 11179 11307 11184 11717 11882
subst 11179 11184 11177 11306 11883
subst 11178 11156 11177 11884 11881
+ 11167 11180
+ 11182 11886
+ 11191 11189
+ 11194 11888
= 11889 1
+ 11181 11886
+ 11167 11891
+ 11193 11888
+ 11191 11893
= 11894 11211
= 11893 1
+ 11170 11173
+ 11167 11897
+ 11171 11898
+ 11187 11201
+ 11191 11900
+ 11192 11901
= 11902 1
+ 11171 11897
+ 11167 11904
+ 11192 11900
+ 11191 11906
= 11907 11211
+ 11192 11214
+ 11187 11255
= 11909 11910
spec 11336 11170 11337
spec 11911 11173 11912
refl 11905
law 11914
subst 11908 11904 11175 11913 11915
spec 11330 11897 11338
subst 11903 11905 11176 11916 11917
+ 11171 11886
+ 11171 11919
+ 11192 11888
+ 11192 11921
= 11922 11255
= 11921 1
+ 11171 11180
+ 11167 11925
+ 11192 11189
+ 11191 11927
= 11928 11211
spec 11911 11172 11912
refl 11926
law 11931
subst 11929 11925 11897 11930 11932
spec 11330 11180 11338
subst 11924 11926 11898 11933 11934
refl 11920
law 11936
subst 11923 11919 11898 11935 11937
+ 11193 1
+ 11192 11255
= 11939 11940
+ 11331 5
+ 11942 1
= 11943 11332
all 11944
spec 23 11171 2918
spec 11945 11171 11946
spec 11941 11886 11947
subst 11896 11920 11899 11938 11948
subst 11896 11899 11176 11918 11949
refl 11892
law 11951
subst 11895 11891 11176 11950 11952
+ 11194 1
+ 11191 11939
= 11954 11955
spec 11351 11181 11352
spec 11956 11886 11957
subst 11890 11892 11177 11953 11958
+ 11182 11064
+ 11194 11031
= 11961 11954
= 11031 1
+ 11180 11167
+ 11189 11191
= 11965 1
+ 11167 11172
+ 11170 11967
spec 11216 11172 11226
+ 11172 11167
+ 11170 11970
+ 11188 11191
+ 11187 11972
= 11973 11214
spec 11259 11167 11260
refl 11971
law 11976
subst 11974 11970 11967 11975 11977
spec 11297 11167 11303
subst 11966 11971 11968 11978 11979
subst 11966 11968 11886 11969 11980
+ 11180 11063
+ 11189 11030
= 11983 11295
= 11030 1
* 11166 1
* 11190 5
= 11987 1
* 127 11171
* 252 11192
= 11990 1
* 4537 9606
spec 11809 9606 11810
* 3638 9606
* 4548 9623
* 1 9623
= 11995 11996
refl 11994
law 11998
subst 11997 3638 4537 11579 11999
= 1 11995
spec 4551 9606 11819
subst 12001 11994 11989 12002 11999
subst 11991 11994 11992 12000 12003
subst 11991 11992 11167 11993 12004
* 127 11370
* 252 11373
= 12007 3643
refl 12006
law 12009
subst 12008 11370 11171 11525 12010
* 11190 1
* 252 11489
= 12012 12013
spec 11401 9606 11402
spec 12014 1 12015
subst 11988 12006 11989 12011 12016
subst 11988 11989 11167 12005 12017
= 11030 64
refl 11063
law 12020
subst 12019 11062 11166 11404 12021
subst 11985 11986 11167 12018 12022
refl 11982
law 12024
subst 11984 11063 11167 12023 12025
+ 1 11030
= 11031 12027
= 11028 1
+ 11169 11168
* 12030 1
+ 11186 11185
* 12032 5
= 12033 1
* 11169 1
* 11168 1
+ 12035 12036
* 11186 5
* 11185 5
+ 12038 12039
= 12040 1
+ 11170 12036
+ 11187 12039
= 12043 11214
= 12039 1
* 569 4400
* 576 815
= 12047 1
* 11394 569
* 11418 576
= 12050 4423
refl 12049
law 12052
subst 12051 11394 4400 11475 12053
= 1 12050
spec 11421 569 11480
subst 12055 12049 12046 12056 12053
subst 12048 12049 11727 12054 12057
subst 12048 11727 11172 11736 12058
* 569 11394
* 576 11418
= 12061 9651
refl 12060
law 12063
subst 12062 11394 4400 11475 12064
* 11185 1
* 576 9651
= 12066 12067
spec 9799 569 9800
spec 12068 1 12069
subst 12045 12060 12046 12065 12070
subst 12045 12046 11172 12059 12071
refl 12042
law 12073
subst 12044 12036 11172 12072 12074
+ 1 12039
= 12040 12076
= 12038 1
* 127 11172
* 252 11188
= 12080 1
* 4537 11168
spec 11809 11168 11810
* 3638 11168
* 4548 11185
* 1 11185
= 12085 12086
refl 12084
law 12088
subst 12087 3638 4537 11579 12089
= 1 12085
spec 4551 11168 11819
subst 12091 12084 12079 12092 12089
subst 12081 12084 12082 12090 12093
subst 12081 12082 11170 12083 12094
* 127 12036
* 252 12039
= 12097 3643
refl 12096
law 12099
subst 12098 12036 11172 12072 12100
* 11186 1
* 252 12066
= 12102 12103
spec 11401 11168 11402
spec 12104 1 12105
subst 12078 12096 12079 12101 12106
subst 12078 12079 11170 12095 12107
refl 12037
law 12109
subst 12077 12035 11170 12108 12110
subst 12041 12042 11180 12075 12111
* 12032 1
+ 12102 12066
= 12113 12114
+ 11218 5
* 12116 1
* 11218 1
+ 12118 59
= 12117 12119
all 12120
spec 80 11169 2918
spec 12121 11168 12122
spec 12115 1 12123
subst 12034 12037 11180 12112 12124
= 11028 64
= 11027 1
* 11783 569
* 11785 576
= 12129 1
+ 11743 11168
+ 11745 11185
+ 1 11185
= 12132 12133
refl 12131
law 12135
subst 12134 11743 11169 11752 12136
spec 11839 569 11847
subst 12130 12131 12030 12137 12138
= 11027 4423
refl 11059
law 12141
subst 12140 11058 11783 11871 12142
subst 12127 12128 12030 12139 12143
refl 11060
law 12145
subst 12126 11059 12030 12144 12146
subst 12029 12031 11180 12125 12147
refl 11064
law 12149
subst 12028 11060 11180 12148 12150
subst 11963 11982 11964 12026 12151
subst 11963 11964 11886 11981 12152
refl 11960
law 12154
subst 11962 11064 11886 12153 12155
+ 1 11031
= 11032 12157
= 11025 1
+ 11381 11624
* 12160 4365
+ 11384 11626
* 12162 1318
= 12163 1
* 11381 4365
* 11624 4365
+ 12165 12166
* 11384 1318
* 11626 1318
+ 12168 12169
= 12170 1
+ 11167 12166
+ 11191 12169
= 12173 11211
= 12169 1
* 569 4365
+ 12176 12176
* 576 1318
+ 12178 12178
= 12179 1
+ 11171 12176
+ 11192 12178
= 12182 11255
= 12178 1
* 1 7918
* 5 9460
= 12186 59
refl 12185
law 12188
subst 12187 7918 9606 9654 12189
* 4400 252
spec 11469 252 11470
* 11394 252
* 11418 569
= 12194 4400
refl 12193
law 12196
subst 12195 11394 4400 11475 12197
= 1 12194
spec 11421 252 11480
subst 12199 12193 12176 12200 12197
subst 12184 12193 12191 12198 12201
subst 12184 12191 12185 12192 12202
subst 12184 12185 11171 12190 12203
refl 12181
law 12205
subst 12183 12176 11171 12204 12206
+ 1 12178
= 12179 12208
refl 12177
law 12210
subst 12209 12176 11171 12204 12211
subst 12180 12181 11181 12207 12212
spec 11645 4365 11652
subst 12175 12177 11181 12213 12214
refl 12172
law 12216
subst 12174 12166 11181 12215 12217
+ 1 12169
= 12170 12219
= 12168 1
* 127 12176
* 252 12178
= 12223 3643
refl 12222
law 12225
subst 12224 12176 11171 12204 12226
spec 11750 4365 11751
subst 12221 12222 11989 12227 12228
subst 12221 11989 11167 12005 12229
refl 12167
law 12231
subst 12220 12165 11167 12230 12232
subst 12171 12172 11182 12218 12233
* 12162 1
+ 11748 11643
= 12235 12236
spec 11845 11624 11846
spec 12237 4365 12238
subst 12164 12167 11182 12234 12239
* 1 1318
= 11025 12241
= 10993 1
+ 51 4660
* 12244 569
+ 51 8368
* 12246 576
= 12247 1
+ 569 11783
+ 11384 1
+ 576 12250
+ 11384 3445
= 12251 12252
spec 9631 11381 9632
spec 12253 569 12254
+ 11661 11852
+ 11663 11853
= 12257 1
+ 569 11852
+ 576 11853
= 12260 3445
refl 12259
law 12262
subst 12261 11852 11783 11866 12263
+ 1 11853
= 12257 12265
refl 12256
law 12267
subst 12266 11661 569 11669 12268
subst 12258 12259 12249 12264 12269
* 12246 1
+ 55 11590
= 12271 12272
spec 10095 4660 10096
spec 12273 569 12274
subst 12248 12256 12249 12270 12275
subst 12248 12249 12160 12255 12276
= 10993 4423
= 1570 1
+ 4660 51
+ 8368 51
= 12281 1
+ 51 4672
+ 51 4674
= 12284 289
refl 12283
law 12286
subst 12285 4672 4660 4677 12287
+ 8368 1
= 12289 4618
spec 8334 127 8335
spec 12290 51 12291
subst 12282 12283 12244 12288 12292
s 4660
= 1 12281
+ 4660 0
s 12296
+ 8368 0
s 12298
= 12299 193
add0 4660
law 12301
refl 12297
law 12303
subst 12300 12296 4660 12302 12304
addS 4660 0
law 12306
subst 12282 12297 12294 12305 12307
refl 12280
law 12309
subst 12295 12280 12294 12308 12310
= 1570 193
refl 857
law 12313
subst 12312 618 4660 11613 12314
subst 12279 12294 12280 12311 12315
subst 12279 12280 12244 12293 12316
refl 10908
law 12318
subst 12278 857 12244 12317 12319
subst 12243 12245 12160 12277 12320
refl 11082
law 12322
subst 12242 10908 12160 12321 12323
subst 12159 12161 11182 12240 12324
refl 11157
law 12326
subst 12158 11082 11182 12325 12327
subst 11162 11960 11887 12156 12328
subst 11162 11887 11177 11959 12329
subst 11162 11177 11156 11885 12330
mp 11161 11165 12331
mp 11100 11160 12332
* 9606 5
+ 17 12334
* 12335 576
+ 11185 11168
* 12337 1279
+ 12336 12338
+ 12339 1
= 12340 11037
imp 12341 89
all 12342
imp 12343 89
= 11092 12339
imp 12345 89
all 12346
imp 12347 89
* 9623 17
+ 112 12349
* 12350 747
+ 11217 11185
* 12352 11113
+ 12351 12353
= 11120 12354
imp 12355 89
all 12356
imp 12357 89
+ 12354 1
= 12359 5
imp 12360 89
all 12361
imp 12362 89
imp 12363 11124
imp 12358 12364
* 11132 112
* 12366 780
* 216 780
* 12368 747
* 1011 112
* 12369 12370
+ 12367 12371
+ 12372 1
= 12373 17
imp 12374 89
all 12375
imp 12376 89
= 12373 5
imp 12378 89
all 12379
imp 12380 89
imp 108 12381
imp 12377 12382
all 12383
* 11061 1
+ 5 12385
* 12386 569
* 252 252
+ 11168 12388
* 12389 628
+ 12387 12390
spec 125 11156 2918
spec 12384 12391 12392
spec 12365 11131 12393
+ 11090 1
= 12395 12338
imp 12396 89
all 12397
imp 12398 89
+ 11087 1
= 12400 12336
imp 12401 89
all 12402
imp 12403 89
+ 11110 1
= 12405 12351
imp 12406 89
all 12407
imp 12408 89
+ 11114 1
= 12410 5
imp 12411 89
all 12412
imp 12413 89
+ 12351 5
= 11120 12415
imp 12416 89
all 12417
imp 12418 89
imp 12414 12419
imp 12409 12420
+ 12367 1
* 9771 112
+ 127 12423
* 12424 780
= 12422 12425
imp 12426 89
all 12427
imp 12428 89
+ 12367 17
+ 12430 1
+ 12425 5
= 12431 12432
imp 12433 89
all 12434
imp 12435 89
imp 108 12436
imp 12429 12437
all 12438
* 1017 1523
* 12440 127
* 12441 1523
+ 12442 1
= 12443 112
imp 12444 89
all 12445
imp 12446 89
+ 12442 17
+ 12448 1
= 12449 135
imp 12450 89
all 12451
imp 12452 89
imp 108 12453
imp 12447 12454
all 12455
all 12456
spec 144 11152 2918
spec 12457 12387 12458
spec 12439 11155 12459
spec 12421 12390 12460
+ 11086 1
= 12462 12335
imp 12463 89
all 12464
imp 12465 89
+ 11109 1
= 12467 12350
imp 12468 89
all 12469
imp 12470 89
* 12350 5
= 12405 12472
imp 12473 89
all 12474
imp 12475 89
imp 7662 12476
imp 12471 12477
+ 12366 1
= 12479 12424
imp 12480 89
all 12481
imp 12482 89
* 12366 17
+ 12484 1
* 12424 5
= 12485 12486
imp 12487 89
all 12488
imp 12489 89
imp 108 12490
imp 12483 12491
all 12492
+ 12441 1
= 12494 112
imp 12495 89
all 12496
imp 12497 89
* 12441 17
+ 12499 1
= 12500 148
imp 12501 89
all 12502
imp 12503 89
imp 108 12504
imp 12498 12505
all 12506
all 12507
spec 157 11151 2918
spec 12508 12386 12509
spec 12493 569 12510
spec 12478 569 12511
imp 10887 1861
imp 12513 89
imp 12514 89
imp 232 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 1528 3465
all 12524
all 12525
imp 12526 1547
imp 12527 89
imp 12528 89
imp 232 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
* 11101 5
+ 12538 1
+ 112 11373
= 12539 12540
imp 12541 89
all 12542
imp 12543 89
imp 10983 12544
imp 12537 12545
imp 947 3527
all 12547
all 12548
= 619 971
imp 12550 89
all 12551
imp 12552 89
+ 976 127
= 17 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
imp 12561 89
imp 12549 12562
imp 12563 89
imp 12564 89
imp 232 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
* 11132 5
+ 12574 1
+ 17 11534
= 12575 12576
imp 12577 89
all 12578
imp 12579 89
imp 3991 12580
imp 12573 12581
all 12582
spec 12583 5 2918
spec 12546 1 12584
mp 12523 12585 2918
mp 10927 12586 2918
mp 12466 12512 12587
mp 9959 12588 10008
mp 12404 12461 12589
+ 1279 1
= 12591 1279
imp 12592 89
all 12593
imp 12594 89
+ 11089 1
= 12596 12337
imp 12597 89
all 12598
imp 12599 89
+ 11112 1
= 12601 12352
imp 12602 89
all 12603
imp 12604 89
+ 11113 1
= 12606 5
imp 12607 89
all 12608
imp 12609 89
* 12352 5
= 12410 12611
imp 12612 89
all 12613
imp 12614 89
imp 12610 12615
imp 12605 12616
+ 12369 1
* 780 780
+ 12619 11217
= 12618 12620
imp 12621 89
all 12622
imp 12623 89
* 12369 17
+ 12625 1
* 12620 5
= 12626 12627
imp 12628 89
all 12629
imp 12630 89
imp 108 12631
imp 12624 12632
all 12633
* 216 1523
* 12635 780
+ 12636 1
= 12637 112
imp 12638 89
all 12639
imp 12640 89
* 12636 17
+ 12642 1
= 12643 148
imp 12644 89
all 12645
imp 12646 89
imp 108 12647
imp 12641 12648
all 12649
all 12650
spec 157 11154 2918
spec 12651 12389 12652
spec 12634 628 12653
spec 12617 628 12654
* 11111 5
+ 12656 1
+ 11217 397
= 12657 12658
imp 12659 89
all 12660
imp 12661 89
spec 1988 569 2918
spec 12662 252 12663
mp 12600 12655 12664
spec 92 628 2918
mp 12595 12665 12666
mp 12399 12590 12667
mp 12348 12394 12668
= 12391 11131
= 12339 1
imp 12671 12363
spec 110 12391 2918
spec 12672 11131 12673
* 127 12388
* 1 12675
* 1 12388
+ 11172 1318
+ 12677 12678
+ 11170 12679
+ 11167 12680
+ 12676 12681
= 1 11037
= 11037 1
+ 12677 1318
+ 12676 12685
+ 12686 11886
* 252 11168
* 5 12688
* 5 11168
+ 12690 11034
+ 12689 12691
+ 12692 11888
= 12693 1
+ 12685 11886
+ 12676 12695
+ 12691 11888
+ 12689 12697
+ 12689 1
= 12698 12699
= 12697 1
+ 11170 12678
+ 11167 12702
+ 12677 12703
+ 11188 11034
+ 11187 12705
+ 11191 12706
+ 12690 12707
= 12708 1
+ 12677 12702
+ 11167 12710
+ 12690 12706
+ 11191 12712
= 12713 11211
+ 12690 11214
+ 12690 1
+ 11187 12716
= 12715 12717
* 17 11185
+ 12719 8
+ 12719 1
+ 5 12721
= 12720 12722
all 12723
spec 34 12677 2918
spec 12724 11170 12725
spec 12718 12678 12726
refl 12711
law 12728
subst 12714 12710 12680 12727 12729
+ 12690 11211
+ 11191 12716
= 12731 12732
spec 12724 11167 12725
spec 12733 12702 12734
subst 12709 12711 12681 12730 12735
+ 1318 11886
+ 12677 12737
+ 11034 11888
+ 12690 12739
= 12740 12716
= 12739 1
+ 1318 11180
+ 11167 12743
+ 11034 11189
+ 11191 12745
= 12746 11211
= 12745 1
+ 1318 11172
+ 11170 12749
+ 11034 11188
+ 11187 12751
= 12752 11214
+ 11034 1
+ 1 11034
= 12754 12755
spec 15 1318 2918
spec 12756 11172 12757
refl 12750
law 12759
subst 12753 12749 12678 12758 12760
+ 11034 11214
+ 11187 12754
= 12762 12763
+ 11015 8
+ 11015 1
+ 5 12766
= 12765 12767
all 12768
spec 34 1318 2918
spec 12769 11170 12770
spec 12764 11172 12771
subst 12748 12750 12702 12761 12772
refl 12744
law 12774
subst 12747 12743 12702 12773 12775
+ 11034 11211
+ 11191 12754
= 12777 12778
spec 12769 11167 12770
spec 12779 11180 12780
subst 12742 12744 12703 12776 12781
refl 12738
law 12783
subst 12741 12737 12703 12782 12784
+ 12691 1
+ 12690 12754
= 12786 12787
+ 12719 5
+ 12789 1
= 12790 12720
all 12791
spec 23 12677 2918
spec 12792 1318 12793
spec 12788 11886 12794
subst 12701 12738 12704 12785 12795
subst 12701 12704 12681 12736 12796
refl 12696
law 12798
subst 12700 12695 12681 12797 12799
+ 12692 1
+ 12689 12786
= 12801 12802
* 569 11185
* 17 12804
+ 12805 5
+ 12806 1
+ 12805 8
= 12807 12808
all 12809
spec 23 12676 2918
spec 12810 12685 12811
spec 12803 11886 12812
subst 12694 12696 12682 12800 12813
+ 12686 11064
+ 12692 11031
= 12816 12801
refl 12815
law 12818
subst 12817 11064 11886 12153 12819
= 11037 12157
= 11036 1
+ 12676 12677
+ 1318 12823
+ 12689 12690
+ 11034 12825
= 12826 1
+ 1318 12677
+ 12676 12828
+ 11034 12690
+ 12689 12830
= 12831 12699
spec 12756 12677 12757
refl 12829
law 12834
subst 12832 12828 12685 12833 12835
+ 11034 12699
+ 12689 12754
= 12837 12838
spec 12769 12676 12770
spec 12839 12677 12840
subst 12827 12829 12686 12836 12841
= 11036 12754
= 11035 1
+ 11061 252
* 12845 4365
* 9766 1318
= 12847 1
* 11061 4365
* 252 4365
+ 12849 12850
* 9606 1318
* 569 1318
+ 12852 12853
= 12854 1
+ 12676 12850
+ 12689 12853
= 12857 12699
= 12853 1
* 4365 252
spec 11435 252 11436
* 3643 252
* 11397 569
= 12863 4400
refl 12862
law 12865
subst 12864 3643 4365 11442 12866
= 1 12863
spec 11400 252 11447
subst 12868 12862 12850 12869 12866
subst 12859 12862 12860 12867 12870
subst 12859 12860 12677 12861 12871
refl 12856
law 12873
subst 12858 12850 12677 12872 12874
+ 1 12853
= 12854 12876
= 12852 1
* 127 12677
* 252 12690
= 12880 1
* 4537 12388
spec 11809 12388 11810
* 3638 12388
* 4548 11168
= 12885 11172
refl 12884
law 12887
subst 12886 3638 4537 11579 12888
= 1 12885
spec 4551 12388 11819
subst 12890 12884 12879 12891 12888
subst 12881 12884 12882 12889 12892
subst 12881 12882 12676 12883 12893
* 127 12850
* 252 12853
= 12896 3643
refl 12895
law 12898
subst 12897 12850 12677 12872 12899
spec 11396 4365 11403
subst 12878 12895 12879 12900 12901
subst 12878 12879 12676 12894 12902
refl 12851
law 12904
subst 12877 12849 12676 12903 12905
subst 12855 12856 12823 12875 12906
* 9766 1
+ 11370 11394
= 12908 12909
+ 9623 5
* 12911 1
+ 11489 59
= 12912 12913
all 12914
spec 80 11061 2918
spec 12915 252 12916
spec 12910 4365 12917
subst 12848 12851 12823 12907 12918
= 11035 12241
= 7079 1
* 4660 252
* 8368 569
= 12923 1
+ 252 11061
spec 8377 11061 8378
+ 10642 11061
+ 11661 9606
+ 1 9606
= 12928 12929
spec 56 252 2918
refl 12927
law 12932
subst 12930 10642 252 12931 12933
spec 11592 252 11593
subst 12924 12927 12925 12934 12935
subst 12924 12925 12845 12926 12936
= 7079 4400
refl 7042
law 12939
subst 12938 618 4660 11613 12940
subst 12921 12922 12845 12937 12941
refl 11080
law 12943
subst 12920 7042 12845 12942 12944
subst 12844 12846 12823 12919 12945
refl 11081
law 12947
subst 12843 11080 12823 12946 12948
subst 12822 12824 12686 12842 12949
refl 11131
law 12951
subst 12821 11081 12686 12950 12952
subst 12684 12815 12687 12820 12953
subst 12684 12687 12682 12814 12954
subst 12683 11131 12682 12955 12952
+ 11167 1318
+ 12677 11172
+ 11170 12958
+ 12676 12959
+ 12957 12960
+ 11191 11034
+ 12690 11188
+ 11187 12963
+ 12689 12964
+ 12962 12965
= 12966 1
+ 12676 12680
+ 11167 12968
+ 11191 12699
+ 12689 11211
= 12970 12971
+ 11346 1
+ 5 12973
= 11349 12974
all 12975
spec 34 11167 2918
spec 12976 12676 12977
spec 12972 12680 12978
+ 1318 12960
+ 11167 12980
+ 11034 12965
+ 11191 12982
= 12983 11211
= 12982 1
+ 1318 12959
+ 12676 12986
+ 11034 12964
+ 12689 12988
= 12989 12699
= 12988 1
+ 1318 12958
+ 11170 12992
+ 11034 12963
+ 11187 12994
= 12995 11214
= 12994 1
+ 12677 12749
+ 12690 12751
= 12999 12716
refl 12998
law 13001
subst 13000 12749 12678 12758 13002
+ 11034 12716
= 13004 12787
spec 12769 12677 12770
spec 13005 11172 13006
subst 12997 12998 12679 13003 13007
refl 12993
law 13009
subst 12996 12992 12679 13008 13010
spec 12764 12958 12771
subst 12991 12993 12680 13011 13012
refl 12987
law 13014
subst 12990 12986 12680 13013 13015
spec 12839 12959 12840
subst 12985 12987 12968 13016 13017
refl 12981
law 13019
subst 12984 12980 12968 13018 13020
+ 12962 1
= 13022 12778
spec 11351 1318 11352
spec 13023 12960 13024
subst 12967 12981 12969 13021 13025
subst 12967 12969 12682 12979 13026
+ 12957 12390
+ 12962 12338
= 13029 13022
= 12338 1
+ 12388 11168
* 13032 11312
+ 11168 11185
* 13034 11315
= 13035 1
+ 12823 11180
+ 12825 11189
= 13038 1
+ 12677 11180
+ 12676 13040
+ 12690 11189
+ 12689 13042
= 13043 12699
spec 12718 11172 12726
refl 13041
law 13046
subst 13044 13040 12959 13045 13047
+ 12825 1
+ 12689 12716
= 13049 13050
spec 12810 12677 12811
spec 13051 11180 13052
subst 13039 13041 12960 13048 13053
* 12388 11312
* 11168 11312
+ 13055 13056
* 11168 11315
* 11185 11315
+ 13058 13059
= 13060 1
+ 12823 13056
+ 12825 13059
= 13063 13049
= 13059 1
+ 11172 11170
spec 11259 11170 11260
* 11168 4537
+ 12036 13068
* 11185 253
+ 12039 13070
= 13071 1
+ 11172 13068
+ 11188 13070
= 13074 11257
= 13070 1
* 569 11382
* 576 11385
= 13078 1
* 569 11381
* 1 13080
* 576 11384
* 5 13082
= 13083 59
= 13082 1
* 4445 569
* 2071 576
= 13087 4423
refl 13086
law 13089
subst 13088 4445 11381 11462 13090
= 1 13087
* 2071 1
* 576 3643
= 13093 13094
spec 9799 127 9800
spec 13095 569 13096
subst 13092 13086 13080 13097 13090
subst 13085 13086 11743 13091 13098
subst 13085 11743 11169 11752 13099
refl 13081
law 13101
subst 13084 13080 11169 13100 13102
* 4400 11381
spec 11469 11381 11470
* 11394 11381
* 11418 11384
= 13107 11440
refl 13106
law 13109
subst 13108 11394 4400 11475 13110
= 1 13107
spec 11421 11381 11480
subst 13112 13106 13077 13113 13110
subst 13079 13106 13104 13111 13114
subst 13079 13104 13081 13105 13115
subst 13079 13081 11170 13103 13116
* 569 11453
* 576 11455
= 13119 9651
refl 13118
law 13121
subst 13120 11453 11382 11485 13122
spec 12068 4537 12069
subst 13076 13118 13077 13123 13124
subst 13076 13077 11170 13117 13125
refl 13073
law 13127
subst 13075 13068 11170 13126 13128
+ 1 13070
= 13071 13130
refl 13069
law 13132
subst 13131 12036 11172 12072 13133
subst 13072 13073 13066 13129 13134
* 11185 8
+ 12039 12066
= 13136 13137
* 11217 8
* 11217 5
* 11217 1
+ 13140 13141
= 13139 13142
all 13143
spec 74 11168 2918
spec 13144 1 13145
spec 13138 4537 13146
subst 13065 13069 13066 13135 13147
subst 13065 13066 11180 13067 13148
refl 13062
law 13150
subst 13064 13056 11180 13149 13151
+ 1 13059
= 13060 13153
= 13058 1
+ 12677 12676
+ 1 12690
= 12716 13157
spec 15 12677 2918
spec 13158 12676 13159
* 12388 1
* 12388 4537
+ 13161 13162
* 11168 5
* 11168 253
+ 13164 13165
= 13166 1
+ 12677 13162
+ 12690 13165
= 13169 12716
= 13165 1
* 1 11061
* 252 13172
* 5 9606
* 569 13174
= 13175 1
* 252 11061
* 1 13177
* 569 9606
* 5 13179
= 13180 59
= 13179 1
* 11061 252
spec 11396 252 11403
* 7852 252
* 7918 569
= 13186 4400
refl 13185
law 13188
subst 13187 7852 11061 11410 13189
= 1 13186
spec 11417 252 11424
subst 13191 13185 13177 13192 13189
subst 13182 13185 13183 13190 13193
subst 13182 13183 12675 13184 13194
refl 13178
law 13196
subst 13181 13177 12675 13195 13197
* 4365 11061
spec 11435 11061 11436
* 3643 11061
* 11397 9606
= 13202 11171
refl 13201
law 13204
subst 13203 3643 4365 11442 13205
= 1 13202
spec 11400 11061 11447
subst 13207 13201 13173 13208 13205
subst 13176 13201 13199 13206 13209
subst 13176 13199 13178 13200 13210
subst 13176 13178 12676 13198 13211
* 252 4537
* 252 13213
* 569 253
* 569 13215
= 13216 11394
= 13215 1
* 1 7852
* 5 7918
= 13220 59
refl 13219
law 13222
subst 13221 7852 11061 11410 13223
* 4365 127
spec 11435 127 11436
* 3643 127
* 11397 252
= 13228 4365
refl 13227
law 13230
subst 13229 3643 4365 11442 13231
= 1 13228
spec 11400 127 11447
subst 13233 13227 13213 13234 13231
subst 13218 13227 13225 13232 13235
subst 13218 13225 13219 13226 13236
subst 13218 13219 13172 13224 13237
refl 13214
law 13239
subst 13217 13213 13172 13238 13240
= 12036 12060
spec 11422 252 11423
spec 13242 4537 13243
subst 13171 13214 13173 13241 13244
subst 13171 13173 12676 13212 13245
refl 13168
law 13247
subst 13170 13162 12676 13246 13248
+ 1 13165
= 13166 13250
= 13164 1
* 252 3643
* 569 11397
= 13254 11394
refl 13253
law 13256
subst 13255 3643 4365 11442 13257
spec 13242 1 13243
subst 13252 13253 12850 13258 13259
subst 13252 12850 12677 12872 13260
refl 13163
law 13262
subst 13251 13161 12677 13261 13263
subst 13167 13168 13156 13249 13264
* 11168 8
+ 13164 12036
= 13266 13267
all 13138
spec 74 12388 2918
spec 13269 1 13270
spec 13268 4537 13271
subst 13155 13163 13156 13265 13272
subst 13155 13156 12823 13160 13273
refl 13057
law 13275
subst 13154 13055 12823 13274 13276
subst 13061 13062 13037 13152 13277
* 13034 1
+ 12036 12066
= 13279 13280
+ 11185 5
* 13282 1
+ 12066 59
= 13283 13284
all 13285
spec 80 12388 2918
spec 13286 11168 13287
spec 13281 11312 13288
subst 13036 13057 13037 13278 13289
subst 13036 13037 12960 13054 13290
* 13032 628
* 13034 1279
= 13293 13279
refl 13292
law 13295
subst 13294 628 11312 11617 13296
= 12338 11621
+ 11185 1
= 13299 12133
spec 15 11168 2918
spec 13300 12388 13301
refl 12390
law 13303
subst 13298 12389 13032 13302 13304
subst 13031 13292 13033 13297 13305
subst 13031 13033 12960 13291 13306
refl 13028
law 13308
subst 13030 12390 12960 13307 13309
+ 1 12338
= 12339 13311
= 12336 1
+ 13172 5
* 13314 569
+ 13174 17
* 13316 576
= 13317 1
* 13172 569
+ 13319 1318
* 13174 576
+ 13321 11034
= 13322 12755
= 13321 1
* 1 11062
* 5 11029
= 13326 59
refl 13325
law 13328
subst 13327 11062 11166 11404 13329
* 13174 1
* 5 11370
= 13331 13332
spec 85 11061 4533
spec 13333 569 13334
subst 13324 13325 11167 13330 13335
refl 13320
law 13337
subst 13323 13319 11167 13336 13338
* 13316 1
+ 13331 70
= 13340 13341
* 17 9623
+ 13343 5
* 13344 1
* 13343 1
+ 13346 59
= 13345 13347
all 13348
spec 80 13172 2918
spec 13349 5 13350
spec 13342 569 13351
subst 13318 13320 12957 13339 13352
= 12336 4423
= 12335 1
+ 5 13172
= 25 42
spec 15 5 2918
spec 13357 13172 13358
= 12335 25
= 12334 1
* 127 4365
* 252 1318
= 13363 1
* 4537 252
spec 11809 252 11810
* 3638 252
* 4548 569
= 13368 4400
refl 13367
law 13370
subst 13369 3638 4537 11579 13371
= 1 13368
spec 4551 252 11819
subst 13373 13367 13362 13374 13371
subst 13364 13367 13365 13372 13375
subst 13364 13365 13172 13366 13376
* 127 3643
* 252 11397
= 13379 3643
refl 13378
law 13381
subst 13380 3643 4365 11442 13382
spec 11396 1 11403
subst 13361 13378 13362 13383 13384
subst 13361 13362 13172 13377 13385
refl 12386
law 13387
subst 13360 12385 13172 13386 13388
subst 13355 13356 13314 13359 13389
refl 12387
law 13391
subst 13354 12386 13314 13390 13392
subst 13313 13315 12957 13353 13393
refl 12391
law 13395
subst 13312 12387 12957 13394 13396
subst 12671 13028 12961 13310 13397
subst 12671 12961 12682 13027 13398
subst 12671 12682 11131 12956 13399
mp 12670 12674 13400
mp 12344 12669 13401
mp 11096 12333 13402
mp 11041 11085 13403
subst 11021 4365 17 11024 13404
subst 11011 1318 112 11012 13405
intro 13406
mp 10865 2918 2918
intro 13408
intro 13409
mp 10928 2918 13410
intro 13411
dne 13412
mp 10865 13407 13413
intro 13414
mp 10927 2918 2918
intro 13416
intro 13417
mp 10928 2918 13418
intro 13419
dne 13420
mp 10927 13415 13421
intro 13422
mp 10929 13423 2918
mp 11001 2918 13424
intro 13425
gen 13426
mp 10931 10992 13427
intro 13428
dne 13429
intro 13430
mp 10867 2918 13410
intro 13432
dne 13433
mp 10865 13431 13434
intro 13435
mp 10864 2918 2918
intro 13437
intro 13438
mp 10867 2918 13439
intro 13440
dne 13441
mp 10864 13436 13442
intro 13443
mp 10868 13444 2918
mp 10916 2918 13445
intro 13446
gen 13447
mp 10870 10907 13448
intro 13449
dne 13450
intro 13451
intro 13452
gen 13453
gen 13454
intro 13455
gen 13456
mp 10599 10831 13457
gen 13458
gen 13459
mp 2005 10558 13460
intro 13461
* 1951 17
+ 13463 1
= 13464 1983
imp 13465 89
all 13466
imp 13467 89
= 1981 13463
imp 13469 89
all 13470
imp 13471 89
* 216 112
* 13473 17
+ 13474 1
* 1979 112
= 13475 13476
imp 13477 89
all 13478
imp 13479 89
+ 13476 1
= 13481 5
imp 13482 89
all 13483
imp 13484 89
= 13475 5
imp 13486 89
all 13487
imp 13488 89
imp 13485 13489
imp 13480 13490
* 1 1
+ 397 13492
* 216 127
* 13494 112
+ 13495 1
= 13496 17
imp 13497 89
all 13498
imp 13499 89
= 13496 5
imp 13501 89
all 13502
imp 13503 89
imp 108 13504
imp 13500 13505
all 13506
* 216 1
* 13508 5
* 1951 1
spec 125 13510 2918
spec 13507 13509 13511
spec 13491 13493 13512
= 13510 13509
= 1980 1
imp 13515 13489
spec 110 13510 2918
spec 13516 13509 13517
+ 64 64
= 1 13463
= 13463 1
+ 1 1
* 13522 5
+ 5 5
* 13524 1
+ 59 59
= 13525 13526
spec 80 1 2918
spec 79 1 13528
spec 13527 5 13529
* 1 17
= 13463 13531
= 1951 1
* 11657 5
= 13534 1
+ 218 218
= 13536 1
+ 1 55
+ 5 218
= 13539 8
refl 13538
law 13541
subst 13540 55 1 11585 13542
+ 1 218
= 13536 13544
refl 11680
law 13546
subst 13545 55 1 11585 13547
subst 13537 13538 13522 13543 13548
spec 11681 1 11682
subst 13535 11680 13522 13549 13550
= 1951 64
refl 13508
law 13553
subst 13552 216 11657 11701 13554
subst 13533 11679 13522 13551 13555
refl 13509
law 13557
subst 13532 13508 13522 13556 13558
subst 13521 13523 13519 13530 13559
subst 13520 13509 13519 13560 13558
+ 17 17
* 13562 5
= 13563 1
+ 69 69
= 13565 1
+ 64 59
* 5 17
+ 13568 69
+ 13568 1
= 13569 13570
= 70 13531
spec 66 5 2918
spec 13572 1 13573
refl 13567
law 13575
subst 13571 59 64 13574 13576
+ 1 69
= 13565 13578
refl 13526
law 13580
subst 13579 59 64 13574 13581
subst 13566 13567 13519 13577 13582
* 13562 1
+ 70 70
= 13584 13585
* 135 1
+ 311 59
= 13587 13588
all 13589
spec 80 5 2918
spec 13590 5 13591
spec 13586 1 13592
subst 13564 13526 13519 13583 13593
= 1980 64
= 1979 1
* 11657 17
= 13597 1
+ 2525 2525
= 13599 1
+ 17 2525
= 13601 25
spec 56 5 2918
refl 13539
law 13604
subst 13602 218 5 13603 13605
+ 1 2525
= 13599 13607
refl 13536
law 13609
subst 13608 218 5 13603 13610
subst 13600 13539 13524 13606 13611
spec 11681 5 11682
subst 13598 13536 13524 13612 13613
= 1979 13531
refl 1951
law 13616
subst 13615 216 11657 11701 13617
subst 13596 13534 13524 13614 13618
refl 13510
law 13620
subst 13595 1951 13524 13619 13621
subst 13515 13525 13519 13594 13622
subst 13515 13519 13509 13561 13623
mp 13514 13518 13624
mp 13472 13513 13625
+ 397 1982
+ 13627 1
= 13628 1983
imp 13629 89
all 13630
imp 13631 89
= 13464 13627
imp 13633 89
all 13634
imp 13635 89
* 112 112
+ 1982 13637
= 13481 13638
imp 13639 89
all 13640
imp 13641 89
+ 13638 1
= 13643 5
imp 13644 89
all 13645
imp 13646 89
imp 13647 13485
imp 13642 13648
* 13473 127
+ 13650 1
= 13651 17
imp 13652 89
all 13653
imp 13654 89
= 13651 5
imp 13656 89
all 13657
imp 13658 89
imp 108 13659
imp 13655 13660
all 13661
+ 13492 397
spec 125 13509 2918
spec 13662 13663 13664
spec 13649 13493 13665
* 13473 5
+ 13667 1
+ 13637 397
= 13668 13669
imp 13670 89
all 13671
imp 13672 89
* 1951 8
+ 13674 13492
* 8 8
+ 397 13676
= 13675 13677
* 1979 18
+ 13679 1
* 18 18
+ 1982 13681
= 13680 13682
imp 13683 89
spec 13684 13492 2918
+ 13679 397
= 13686 1
+ 397 397
+ 64 13688
+ 64 13689
+ 13492 13690
= 1 13682
= 13682 1
+ 64 397
+ 64 13694
+ 13492 13695
+ 397 13696
+ 13568 1982
+ 13568 13698
+ 397 13699
+ 1982 13700
= 13701 1
+ 397 13695
+ 13492 13703
+ 1982 13699
+ 397 13705
+ 397 1
= 13706 13707
= 13705 1
+ 397 13694
+ 64 13710
+ 1982 13698
+ 13568 13712
= 13713 13570
+ 1982 13570
+ 1982 1
+ 13568 13716
= 13715 13717
+ 13637 8
+ 13637 1
+ 5 13720
= 13719 13721
all 13722
spec 34 397 2918
spec 13723 64 13724
spec 13718 397 13725
refl 13711
law 13727
subst 13714 13710 13689 13726 13728
spec 13718 13694 13725
subst 13709 13711 13690 13729 13730
refl 13704
law 13732
subst 13708 13703 13690 13731 13733
+ 1982 13707
+ 397 13716
= 13735 13736
spec 13723 13492 13724
spec 13737 13695 13738
subst 13702 13704 13691 13734 13739
= 13682 13716
= 13681 1
* 13 13
* 2433 2433
= 13744 1
+ 13492 64
+ 13746 13694
+ 397 13568
+ 13748 1
+ 397 13570
= 13749 13750
+ 1982 5
+ 13752 1
+ 1982 8
= 13753 13754
all 13755
spec 23 13492 2918
spec 13756 64 13757
spec 13751 13694 13758
* 1 13
* 5 13
+ 13760 13761
* 5 2433
* 17 2433
+ 13763 13764
= 13765 1
+ 13746 13761
+ 13748 13764
= 13768 13749
= 13764 1
+ 59 397
+ 69 1982
+ 1 1982
= 13772 13773
refl 13771
law 13775
subst 13774 59 64 13574 13776
* 112 8
+ 148 311
= 13778 13779
all 13780
spec 74 5 2918
spec 13781 1 13782
spec 72 5 13783
subst 13770 13771 13694 13777 13784
refl 13767
law 13786
subst 13769 13761 13694 13785 13787
+ 1 13764
= 13765 13789
* 5 8
+ 397 59
= 13791 13792
spec 74 1 2918
spec 73 1 13794
spec 13793 5 13795
refl 13762
law 13797
subst 13790 13760 13746 13796 13798
subst 13766 13767 13747 13788 13799
* 2433 1
+ 59 70
= 13801 13802
spec 79 5 13528
spec 13803 13 13804
subst 13745 13762 13747 13800 13805
subst 13745 13747 13696 13759 13806
* 13 8
* 2433 18
= 13809 13801
spec 13357 1 13358
refl 13808
law 13812
subst 13810 8 13 13811 13813
* 1 18
= 13681 13815
refl 13676
law 13817
subst 13816 8 13 13811 13818
subst 13742 13808 13743 13814 13819
subst 13742 13743 13696 13807 13820
refl 13677
law 13822
subst 13741 13676 13696 13821 13823
subst 13693 13697 13691 13740 13824
subst 13692 13677 13691 13825 13823
+ 13690 13492
+ 1982 1982
+ 13568 13828
+ 13568 13829
+ 13830 397
= 13831 1
+ 13492 13689
+ 64 13833
+ 13568 13707
= 13835 13750
* 17 112
+ 13837 8
+ 13837 1
+ 5 13839
= 13838 13840
all 13841
spec 34 64 2918
spec 13842 13492 13843
spec 13836 13689 13844
+ 13689 13492
+ 64 13846
+ 13829 397
+ 13568 13848
= 13849 13570
= 13848 1
+ 13492 13688
+ 64 13852
spec 13836 13688 13844
+ 13688 13492
+ 64 13855
+ 13828 397
+ 13568 13857
= 13858 13570
= 13857 1
+ 397 13663
spec 13737 397 13738
+ 397 13493
+ 1982 1983
= 13864 13716
= 13716 13773
spec 15 397 2918
spec 13866 13492 13867
refl 13863
law 13869
subst 13865 13493 13663 13868 13870
+ 13828 1
+ 1982 13716
= 13872 13873
+ 13637 5
+ 13875 1
= 13876 13719
all 13877
spec 23 397 2918
spec 13878 397 13879
spec 13874 13492 13880
subst 13860 13863 13861 13871 13881
subst 13860 13861 13852 13862 13882
refl 13856
law 13884
subst 13859 13855 13852 13883 13885
+ 13829 1
+ 13568 13872
= 13887 13888
+ 13837 5
+ 13890 1
= 13891 13838
all 13892
spec 23 64 2918
spec 13893 13688 13894
spec 13889 13492 13895
subst 13851 13856 13853 13886 13896
subst 13851 13853 13833 13854 13897
refl 13847
law 13899
subst 13850 13846 13833 13898 13900
+ 13830 1
+ 13568 13887
= 13902 13903
spec 13893 13689 13894
spec 13904 13492 13905
subst 13832 13847 13834 13901 13906
subst 13832 13834 13691 13845 13907
+ 1 397
= 13686 13909
= 13679 1
* 13524 13
* 13562 2433
= 13913 1
+ 13694 13694
+ 13698 13698
= 13916 1
+ 13698 1
= 13918 13717
spec 13893 397 13894
spec 13919 13694 13920
subst 13917 13711 13690 13729 13921
+ 13761 13761
+ 13764 13764
= 13924 1
+ 13694 13761
+ 13698 13764
= 13927 13918
refl 13926
law 13929
subst 13928 13761 13694 13785 13930
= 13924 13789
refl 13923
law 13933
subst 13932 13761 13694 13785 13934
subst 13925 13926 13915 13931 13935
spec 13586 13 13592
subst 13914 13923 13915 13936 13937
subst 13914 13915 13690 13922 13938
* 13524 8
* 13562 18
= 13941 13584
refl 13940
law 13943
subst 13942 8 13 13811 13944
= 13679 13815
refl 13674
law 13947
subst 13946 1951 13524 13619 13948
subst 13911 13940 13912 13945 13949
subst 13911 13912 13690 13939 13950
refl 13675
law 13952
subst 13910 13674 13690 13951 13953
subst 13687 13827 13691 13908 13954
subst 13687 13691 13677 13826 13955
mp 13678 13685 13956
intro 13957
subst 13673 8 17 2918 13958
mp 13642 2918 13959
intro 13960
gen 13961
mp 203 2918 13962
intro 13963
dne 13964
intro 13965
spec 8643 5 8645
mp 102 13967 8647
imp 345 480
spec 616 5 2918
spec 13969 1 13970
mp 200 13971 2918
mp 436 13968 13972
mp 204 13966 13973
mp 13636 13666 13974
= 13663 13493
= 13627 1
imp 13977 13647
spec 110 13663 2918
spec 13978 13493 13979
= 1 1983
refl 13493
law 13982
subst 13981 13493 13663 13868 13983
mp 13976 13980 13984
mp 13632 13975 13985
mp 13468 13626 13986
mp 1987 2918 13987
intro 13988
+ 13637 1982
= 13475 13990
imp 13991 89
all 13992
imp 13993 89
* 13494 5
+ 13995 1
* 127 127
+ 13997 397
= 13996 13998
imp 13999 89
all 14000
imp 14001 89
* 1979 25
+ 14003 13492
* 25 25
+ 1982 14005
= 14004 14006
* 13473 135
+ 14008 1
* 135 135
+ 13637 14010
= 14009 14011
imp 14012 89
spec 14013 13492 2918
+ 14008 397
= 14015 1
+ 13531 13828
+ 13531 14017
+ 13492 14018
= 1 14011
= 14011 1
+ 13531 1982
+ 13531 14022
+ 13492 14023
+ 1982 14024
* 5 112
+ 14026 13637
+ 14026 14027
+ 397 14028
+ 13637 14029
= 14030 1
+ 1982 14023
+ 13492 14032
+ 13637 14028
+ 397 14034
= 14035 13707
= 14034 1
+ 1982 14022
+ 13531 14038
+ 13637 14027
+ 14026 14040
+ 14026 1
= 14041 14042
+ 13637 14042
+ 14026 13720
= 14044 14045
+ 13997 8
+ 13997 1
+ 5 14048
= 14047 14049
all 14050
spec 34 1982 2918
spec 14051 13531 14052
spec 14046 1982 14053
refl 14039
law 14055
subst 14043 14038 14017 14054 14056
spec 14046 14022 14053
subst 14037 14039 14018 14057 14058
refl 14033
law 14060
subst 14036 14032 14018 14059 14061
+ 13637 13707
+ 397 13720
= 14063 14064
spec 14051 13492 14052
spec 14065 14023 14066
subst 14031 14033 14019 14062 14067
= 14011 13720
= 14010 1
* 42 42
* 6691 6691
= 14072 1
+ 13492 13531
+ 14074 14022
+ 397 14026
+ 14076 1
+ 397 14042
= 14077 14078
spec 13756 13531 13757
spec 14079 14022 14080
* 1 42
* 17 42
+ 14082 14083
* 5 6691
* 112 6691
+ 14085 14086
= 14087 1
+ 14074 14083
+ 14076 14086
= 14090 14077
= 14086 1
+ 70 1982
+ 148 13637
+ 1 13637
= 14094 14095
= 311 1306
spec 66 17 2918
spec 14097 1 14098
refl 14093
law 14100
subst 14096 70 13531 14099 14101
* 127 8
+ 1443 3638
= 14103 14104
all 14105
spec 74 17 2918
spec 14106 1 14107
spec 13780 17 14108
subst 14092 14093 14022 14102 14109
refl 14089
law 14111
subst 14091 14083 14022 14110 14112
+ 1 14086
= 14087 14114
spec 13793 17 13795
refl 14084
law 14117
subst 14115 14082 14074 14116 14118
subst 14088 14089 14075 14113 14119
* 6691 1
+ 59 311
= 14121 14122
spec 79 17 13528
spec 14123 42 14124
subst 14073 14084 14075 14120 14125
subst 14073 14075 14024 14081 14126
* 42 25
* 6691 135
= 14129 14121
spec 4632 1 4633
refl 14128
law 14132
subst 14130 25 42 14131 14133
* 1 135
= 14010 14135
refl 14005
law 14137
subst 14136 25 42 14131 14138
subst 14070 14128 14071 14134 14139
subst 14070 14071 14024 14127 14140
refl 14006
law 14142
subst 14069 14005 14024 14141 14143
subst 14021 14025 14019 14068 14144
subst 14020 14006 14019 14145 14143
+ 14018 13492
+ 13637 13637
+ 14026 14148
+ 14026 14149
+ 14150 397
= 14151 1
+ 13492 14017
+ 13531 14153
+ 14026 13707
= 14155 14078
* 17 127
+ 14157 8
+ 14157 1
+ 5 14159
= 14158 14160
all 14161
spec 34 13531 2918
spec 14162 13492 14163
spec 14156 14017 14164
+ 14017 13492
+ 13531 14166
+ 14149 397
+ 14026 14168
= 14169 14042
= 14168 1
+ 13492 13828
+ 13531 14172
spec 14156 13828 14164
+ 13828 13492
+ 13531 14175
+ 14148 397
+ 14026 14177
= 14178 14042
= 14177 1
+ 13492 1982
+ 1982 14181
spec 14065 1982 14066
+ 1982 13492
+ 1982 14184
+ 13637 13669
= 14186 13720
= 13720 14095
spec 15 1982 2918
spec 14188 13492 14189
refl 14185
law 14191
subst 14187 14184 14181 14190 14192
+ 14148 1
+ 13637 13720
= 14194 14195
+ 13997 5
+ 14197 1
= 14198 14047
all 14199
spec 23 1982 2918
spec 14200 1982 14201
spec 14196 13492 14202
subst 14180 14185 14182 14193 14203
subst 14180 14182 14172 14183 14204
refl 14176
law 14206
subst 14179 14175 14172 14205 14207
+ 14149 1
+ 14026 14194
= 14209 14210
+ 14157 5
+ 14212 1
= 14213 14158
all 14214
spec 23 13531 2918
spec 14215 13828 14216
spec 14211 13492 14217
subst 14171 14176 14173 14208 14218
subst 14171 14173 14153 14174 14219
refl 14167
law 14221
subst 14170 14166 14153 14220 14222
+ 14150 1
+ 14026 14209
= 14224 14225
spec 14215 14017 14216
spec 14226 13492 14227
subst 14152 14167 14154 14223 14228
subst 14152 14154 14019 14165 14229
= 14015 13909
= 14008 1
* 13562 42
+ 112 112
* 14234 6691
= 14235 1
+ 14022 14022
+ 14027 14027
= 14238 1
+ 14027 1
= 14240 14045
spec 14215 1982 14216
spec 14241 14022 14242
subst 14239 14039 14018 14057 14243
+ 14083 14083
+ 14086 14086
= 14246 1
+ 14022 14083
+ 14027 14086
= 14249 14240
refl 14248
law 14251
subst 14250 14083 14022 14110 14252
= 14246 14114
refl 14245
law 14255
subst 14254 14083 14022 14110 14256
subst 14247 14248 14237 14253 14257
* 14234 1
+ 311 311
= 14259 14260
spec 10059 17 10060
spec 14261 42 14262
subst 14236 14245 14237 14258 14263
subst 14236 14237 14018 14244 14264
* 13562 25
* 14234 135
= 14267 14259
refl 14266
law 14269
subst 14268 25 42 14131 14270
= 14008 14135
= 13473 1
* 11657 112
= 14274 1
+ 6429 6429
= 14276 1
+ 112 6429
= 14278 113
refl 13601
law 14280
subst 14279 2525 17 10084 14281
+ 1 6429
= 14276 14283
refl 13599
law 14285
subst 14284 2525 17 10084 14286
subst 14277 13601 13562 14282 14287
spec 11681 17 11682
subst 14275 13599 13562 14288 14289
= 13473 1306
refl 1979
law 14292
subst 14291 216 11657 11701 14293
subst 14273 13597 13562 14290 14294
refl 14003
law 14296
subst 14272 1979 13562 14295 14297
subst 14232 14266 14233 14271 14298
subst 14232 14233 14018 14265 14299
refl 14004
law 14301
subst 14231 14003 14018 14300 14302
subst 14016 14147 14019 14230 14303
subst 14016 14019 14006 14146 14304
mp 14007 14014 14305
intro 14306
subst 14002 25 5 2918 14307
mp 13994 2918 14308
intro 14309
gen 14310
mp 107 2918 14311
intro 14312
dne 14313
mp 1987 2918 14314
intro 14315
mp 200 13989 14316
intro 14317
dne 14318
gen 14319
gen 14320
mp 1989 13462 14321
intro 14322
imp 1947 1333
all 14324
all 14325
imp 14326 1966
imp 14327 89
imp 14328 89
imp 232 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
s 1992
+ 14338 1
= 14339 1952
imp 14340 89
all 14341
imp 14342 89
+ 1957 1992
= 17 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14343 14349
imp 14350 89
imp 14351 89
imp 14326 14352
imp 14353 89
imp 14354 89
imp 232 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 1360 14363
spec 887 1 2918
spec 886 0 14365
spec 14364 51 14366
spec 287 1 2918
mp 287 14367 14368
subst 14337 55 1 11585 14369
gen 14370
mp 1978 14323 14371
intro 14372
= 25 618
imp 14374 89
all 14375
imp 14376 89
= 2964 5
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14377 14382
imp 14383 89
imp 14384 89
imp 1915 14385
imp 14386 89
imp 14387 89
imp 1872 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 1941 14399
all 14400
imp 10835 830
all 14402
all 14403
imp 14404 10947
imp 14405 89
imp 14406 89
imp 232 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 10835 1888
all 14416
all 14417
imp 14418 10853
imp 14419 89
imp 14420 89
imp 232 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 302 89
imp 5078 14430
imp 14431 89
imp 14432 89
imp 14429 14433
imp 14434 89
imp 14435 89
imp 14415 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
ind 1941
imp 1774 1662
all 14449
all 14450
imp 14451 1793
imp 14452 89
imp 14453 89
imp 232 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 1774 1695
all 14463
all 14464
imp 14465 1820
imp 14466 89
imp 14467 89
imp 232 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 14433
imp 14477 89
imp 14478 89
imp 14462 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
spec 14445 0 2918
= 289 859
imp 14489 89
all 14490
imp 14491 89
+ 864 0
= 17 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14492 14498
imp 14499 89
imp 14500 89
imp 1665 14501
imp 14502 89
imp 14503 89
imp 232 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 850 1695
all 14513
all 14514
imp 14515 1244
imp 14516 89
imp 14517 89
imp 232 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
= 2 0
imp 14527 89
all 14528
imp 14529 89
imp 14530 14430
imp 14531 89
imp 14532 89
imp 14526 14533
imp 14534 89
imp 14535 89
imp 14512 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
spec 14485 0 2918
= 169 620
imp 14543 89
all 14544
imp 14545 89
imp 14546 1662
all 14547
all 14548
* 1094 5
s 14550
= 289 14551
imp 14552 89
all 14553
imp 14554 89
* 1 14551
+ 14556 0
= 17 14557
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 14555 14562
imp 14563 89
imp 14564 89
imp 14549 14565
imp 14566 89
imp 14567 89
imp 232 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14546 1695
all 14577
all 14578
= 217 14551
imp 14580 89
all 14581
imp 14582 89
+ 14556 51
= 17 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
imp 14591 89
imp 14579 14592
imp 14593 89
imp 14594 89
imp 232 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
= 289 51
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
imp 14530 14608
imp 14609 89
imp 14610 89
imp 14603 14611
imp 14612 89
imp 14613 89
imp 14576 14614
imp 14615 89
spec 14539 51 2918
imp 1676 89
all 14618
imp 740 1662
all 14620
all 14621
imp 14622 834
imp 14623 89
imp 14624 89
imp 232 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
spec 892 0 2918
spec 14636 193 14637
imp 14451 1820
imp 14639 89
imp 14640 89
imp 232 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 191
spec 1678 5 2918
spec 14650 1 14651
mp 1676 14652 2918
subst 14649 1 0 14653 2918
mp 14512 2918 14654
intro 14655
gen 14656
mp 14619 14638 14657
intro 14658
dne 14659
mp 14576 2918 14660
spec 1725 193 2918
mp 14603 2918 14662
spec 92 0 2918
mp 14530 2918 14664
spec 293 0 2918
mp 14607 14665 14666
intro 14667
mp 14610 14663 14668
intro 14669
mp 14613 14661 14670
intro 14671
mp 14616 14617 14672
intro 14673
mp 14541 14542 14674
intro 14675
mp 14487 14488 14676
intro 14677
mp 14447 14448 14678
imp 1528 830
all 14680
all 14681
= 619 1533
imp 14683 89
all 14684
imp 14685 89
+ 1538 127
= 17 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14686 14692
imp 14693 89
imp 14694 89
imp 14682 14695
imp 14696 89
imp 14697 89
imp 232 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 1528 1888
all 14707
all 14708
= 722 1533
imp 14710 89
all 14711
imp 14712 89
+ 1538 112
= 17 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
imp 14721 89
imp 14709 14722
imp 14723 89
imp 14724 89
imp 232 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
= 25 620
imp 14734 89
all 14735
imp 14736 89
= 3008 5
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14737 14742
imp 14743 89
imp 14744 89
imp 14733 14745
imp 14746 89
imp 14747 89
imp 14706 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 947 830
all 14760
all 14761
imp 14762 12562
imp 14763 89
imp 14764 89
imp 232 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 947 1888
all 14774
all 14775
imp 14776 2115
imp 14777 89
imp 14778 89
imp 232 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
= 25 846
imp 14788 89
all 14789
imp 14790 89
+ 1008 1
= 14792 5
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
imp 14799 89
imp 14787 14800
imp 14801 89
imp 14802 89
imp 14773 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
= 169 1164
imp 14815 89
all 14816
imp 14817 89
imp 14818 830
all 14819
all 14820
s 7495
= 619 14822
imp 14823 89
all 14824
imp 14825 89
* 1 14822
+ 14827 127
= 17 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14826 14833
imp 14834 89
imp 14835 89
imp 14821 14836
imp 14837 89
imp 14838 89
imp 232 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14818 1888
all 14848
all 14849
= 722 14822
imp 14851 89
all 14852
imp 14853 89
+ 14827 112
= 17 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 89
imp 14850 14863
imp 14864 89
imp 14865 89
imp 232 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
= 25 1011
imp 14875 89
all 14876
imp 14877 89
+ 1012 1
= 14879 5
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 89
imp 14874 14887
imp 14888 89
imp 14889 89
imp 14847 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
= 1 356
imp 14902 89
imp 966 12562
imp 14904 89
imp 14905 89
imp 232 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 947 2482
all 14915
all 14916
imp 14917 2115
imp 14918 89
imp 14919 89
imp 232 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 14800
imp 14929 89
imp 14930 89
imp 14914 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
spec 14899 17 2918
imp 1528 2337
all 14941
all 14942
imp 14943 14722
imp 14944 89
imp 14945 89
imp 232 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
= 113 620
imp 14955 89
all 14956
imp 14957 89
imp 14958 14742
imp 14959 89
imp 14960 89
imp 14954 14961
imp 14962 89
imp 14963 89
imp 1558 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
spec 14937 5 2918
spec 14967 1 2918
mp 1872 2918 2918
mp 1915 2918 2918
imp 1048 121
imp 9093 14974
spec 8489 112 8490
spec 14975 356 14976
mp 1919 14977 2918
spec 102 112 2918
mp 7212 14978 14979
mp 14377 2918 14980
imp 4629 89
= 967 5
imp 14983 89
all 14984
imp 14985 89
= 618 1
imp 14987 89
imp 14988 14741
imp 14986 14989
spec 210 356 2918
spec 14990 1 14991
mp 1923 14992 2918
= 1 618
refl 356
law 14995
subst 14994 356 1 2918 14996
mp 14902 2918 14997
intro 14998
mp 14982 14993 14999
mp 14381 14981 15000
intro 15001
mp 14384 14973 15002
intro 15003
mp 14387 14972 15004
intro 15005
mp 14390 14971 15006
intro 15007
mp 14969 14970 15008
intro 15009
mp 14939 14940 15010
intro 15011
mp 14901 2918 15012
intro 15013
* 5 1018
s 15015
+ 15016 1
= 15017 258
imp 15018 89
all 15019
imp 15020 89
+ 263 15015
= 127 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
imp 251 15029
imp 1528 15030
all 15031
all 15032
imp 15033 14722
imp 15034 89
imp 15035 89
imp 232 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
all 15045
* 5 969
s 15047
+ 15048 1
= 15049 258
imp 15050 89
all 15051
imp 15052 89
+ 263 15047
= 127 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 15053 15059
imp 15060 89
imp 251 15061
imp 740 15062
all 15063
all 15064
imp 15065 834
imp 15066 89
imp 15067 89
imp 232 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
spec 892 256 2918
spec 15079 618 15080
imp 2186 830
all 15082
all 15083
= 619 2191
imp 15085 89
all 15086
imp 15087 89
+ 2196 127
= 17 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15088 15094
imp 15095 89
imp 15096 89
imp 15084 15097
imp 15098 89
imp 15099 89
imp 232 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 2186 1888
all 15109
all 15110
= 722 2191
imp 15112 89
all 15113
imp 15114 89
+ 2196 112
= 17 15116
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 15115 15121
imp 15122 89
imp 15123 89
imp 15111 15124
imp 15125 89
imp 15126 89
imp 232 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
= 25 1017
imp 15136 89
all 15137
imp 15138 89
+ 1018 1
= 15140 5
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15139 15145
imp 15146 89
imp 15147 89
imp 15135 15148
imp 15149 89
imp 15150 89
imp 15108 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 14818 3204
all 15163
all 15164
imp 15165 14836
imp 15166 89
imp 15167 89
imp 232 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
* 5 2234
s 15177
+ 15178 1
= 15179 258
imp 15180 89
all 15181
imp 15182 89
+ 263 15177
= 127 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 15183 15189
imp 15190 89
imp 251 15191
imp 14818 15192
all 15193
all 15194
imp 15195 14863
imp 15196 89
imp 15197 89
imp 232 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 14887
imp 15207 89
imp 15208 89
imp 15176 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
spec 15160 356 2918
imp 14917 985
imp 15219 89
imp 15220 89
imp 232 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 947 15062
all 15230
all 15231
imp 15232 2115
imp 15233 89
imp 15234 89
imp 232 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
= 113 846
imp 15244 89
all 15245
imp 15246 89
imp 15247 14797
imp 15248 89
imp 15249 89
imp 15243 15250
imp 15251 89
imp 15252 89
imp 15229 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
spec 15215 5 2918
imp 14943 14695
imp 15260 89
imp 15261 89
imp 232 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15044 14745
imp 15271 89
imp 15272 89
imp 15270 15273
imp 15274 89
spec 15256 1 2918
mp 15270 2918 2918
mp 15044 2918 2918
= 5 618
imp 1450 121
spec 110 5 2918
spec 15280 618 15281
mp 15279 15282 2918
mp 14737 2918 15283
= 2964 857
imp 15285 89
all 15286
imp 15287 89
= 3008 1570
imp 15289 89
all 15290
imp 15291 89
imp 15243 2946
imp 15229 15293
imp 15292 15294
= 14792 1008
imp 15296 89
all 15297
imp 15298 89
imp 15206 186
imp 15176 15300
imp 15299 15301
all 15302
= 14879 1012
imp 15304 89
all 15305
imp 15306 89
imp 1774 5547
all 15308
all 15309
imp 15310 1793
imp 15311 89
imp 15312 89
imp 232 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
* 5 1160
s 15322
+ 15323 1
= 15324 258
imp 15325 89
all 15326
imp 15327 89
+ 263 15322
= 127 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 15328 15334
imp 15335 89
imp 251 15336
imp 1774 15337
all 15338
all 15339
imp 15340 1820
imp 15341 89
imp 15342 89
imp 232 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 186
imp 15321 15352
imp 15307 15353
all 15354
all 15355
= 15140 127
imp 15357 89
all 15358
imp 15359 89
imp 1774 9046
all 15361
all 15362
imp 15363 1793
imp 15364 89
imp 15365 89
imp 232 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 1832
imp 15360 15375
all 15376
all 15377
all 15378
spec 1838 356 2918
spec 15379 1094 15380
spec 15356 252 15381
spec 15303 5 15382
spec 15295 1 15383
spec 92 1094 2918
mp 15288 15384 15385
mp 15270 15386 2918
mp 15044 15387 2918
subst 436 5 618 2918 15388
mp 14741 15284 15389
intro 15390
mp 14744 15278 15391
intro 15392
mp 15272 15277 15393
intro 15394
mp 15275 15276 15395
intro 15396
mp 15258 15259 15397
intro 15398
mp 15217 15218 15399
intro 15400
mp 15162 2918 15401
intro 15402
gen 15403
mp 15046 15081 15404
intro 15405
dne 15406
mp 14901 2918 15407
intro 15408
mp 14903 15014 15409
intro 15410
dne 15411
intro 15412
mp 1923 2918 2918
intro 15414
intro 15415
mp 1925 2918 15416
intro 15417
dne 15418
mp 1923 15413 15419
intro 15420
mp 1919 2918 2918
intro 15422
intro 15423
mp 1925 2918 15424
intro 15425
dne 15426
mp 1919 15421 15427
intro 15428
mp 1926 2918 2918
intro 15430
intro 15431
mp 1928 2918 15432
intro 15433
dne 15434
mp 1926 15429 15435
intro 15436
intro 14973
intro 15438
mp 1928 2918 15439
intro 15440
dne 15441
mp 1915 15437 15442
intro 15443
mp 1929 2918 2918
intro 15445
intro 15446
mp 1931 2918 15447
intro 15448
dne 15449
mp 1929 15444 15450
intro 15451
intro 14972
intro 15453
mp 1931 2918 15454
intro 15455
dne 15456
mp 1872 15452 15457
intro 15458
mp 1932 15459 2918
mp 14901 2918 15460
intro 15461
gen 15462
mp 1934 2918 15463
intro 15464
dne 15465
mp 14814 2918 15466
intro 15467
gen 15468
mp 1937 2918 15469
intro 15470
dne 15471
mp 14759 2918 15472
intro 15473
gen 15474
mp 1940 2918 15475
intro 15476
dne 15477
intro 15478
gen 15479
mp 14401 14679 15480
gen 15481
mp 1943 14373 15482
intro 15483
imp 3355 10866
imp 15485 89
imp 15486 89
all 15487
imp 3440 4402
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 10864 15493
spec 4432 17 4433
spec 15494 5 15495
mp 1804 15496 2918
= 722 17
imp 15498 89
all 15499
imp 15500 89
s 11015
+ 15502 1
= 15503 5
imp 15504 89
all 15505
imp 15506 89
= 817 1318
imp 15508 89
all 15509
imp 15510 89
s 11034
+ 15512 1
= 15513 816
imp 15514 89
all 15515
imp 15516 89
* 17 747
s 15518
= 15503 15519
imp 15520 89
all 15521
imp 15522 89
+ 15519 1
= 15524 5
imp 15525 89
all 15526
imp 15527 89
imp 15528 15507
imp 15523 15529
* 127 780
s 15531
+ 15532 1
= 15533 17
imp 15534 89
all 15535
imp 15536 89
= 15533 5
imp 15538 89
all 15539
imp 15540 89
imp 108 15541
imp 15537 15542
all 15543
s 4400
spec 125 1319 2918
spec 15544 15545 15546
spec 15530 4365 15547
= 12754 815
imp 15549 89
all 15550
imp 15551 89
= 12766 5
imp 15553 89
all 15554
imp 15555 89
= 15503 6
imp 15557 89
all 15558
imp 15559 89
imp 15556 15560
spec 175 1318 2918
spec 15561 4400 15562
= 12766 69
imp 15564 89
all 15565
imp 15566 89
imp 7662 15567
imp 117 15568
= 7570 148
imp 15570 89
all 15571
imp 15572 89
imp 108 15573
imp 10427 15574
all 15575
all 15576
spec 157 5 2918
spec 15577 1 15578
spec 155 569 15579
spec 15569 569 15580
= 619 3303
imp 15582 89
all 15583
imp 15584 89
+ 3308 127
= 17 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15585 15591
imp 15592 89
imp 15593 89
imp 3416 15594
imp 15595 89
imp 15596 89
imp 232 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
= 967 3388
imp 15606 89
all 15607
imp 15608 89
+ 3393 252
= 17 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15609 15615
imp 15616 89
imp 15617 89
imp 3688 15618
imp 15619 89
imp 15620 89
imp 232 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 10983 121
imp 15629 15630
imp 3991 108
imp 3756 15632
all 15633
imp 3555 108
imp 3813 15635
all 15636
all 15637
= 3445 569
imp 15639 89
all 15640
imp 15641 89
imp 10342 1377
imp 15643 89
imp 15644 89
imp 232 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 1741
all 15654
all 15655
all 15656
imp 7662 15657
spec 1747 569 2918
spec 15658 252 15659
= 2514 569
imp 15661 89
all 15662
imp 15663 89
= 3445 1011
imp 15665 89
all 15666
imp 15667 89
= 7658 1017
imp 15669 89
all 15670
imp 15671 89
imp 2409 7662
imp 15672 15673
= 9975 17
imp 15675 89
all 15676
imp 15677 89
= 9975 5
imp 15679 89
all 15680
imp 15681 89
imp 108 15682
imp 15678 15683
all 15684
spec 125 569 2918
spec 15685 846 15686
spec 15674 252 15687
spec 102 569 2918
mp 15668 15688 15689
mp 15664 15690 2918
mp 15642 15660 15691
spec 15638 127 15692
spec 15634 5 15693
spec 15631 1 15694
mp 15605 15695 2918
mp 10927 15696 2918
mp 108 15581 15697
mp 9959 15698 10008
mp 15552 15563 15699
mp 15517 15548 15700
s 11418
+ 15702 1
= 15703 1318
imp 15704 89
all 15705
imp 15706 89
= 817 15702
imp 15708 89
all 15709
imp 15710 89
* 747 17
s 15712
= 15524 15713
imp 15714 89
all 15715
imp 15716 89
+ 15713 1
= 15718 5
imp 15719 89
all 15720
imp 15721 89
imp 15722 15528
imp 15717 15723
= 4801 17
imp 15725 89
all 15726
imp 15727 89
= 4801 5
imp 15729 89
all 15730
imp 15731 89
imp 108 15732
imp 15728 15733
all 15734
s 11394
spec 125 15545 2918
spec 15735 15736 15737
spec 15724 4365 15738
= 15545 15736
= 816 1
imp 15741 15528
spec 110 15545 2918
spec 15742 15736 15743
+ 51 4400
= 1 15702
= 15702 1
+ 4400 51
+ 815 1
+ 1 815
= 15749 15750
spec 15 4400 2918
spec 15751 51 15752
+ 815 51
= 1 15754
= 15754 1
+ 4400 0
s 15757
+ 815 0
s 15759
= 15760 193
add0 4400
law 15762
refl 15758
law 15764
subst 15761 15757 4400 15763 15765
addS 4400 0
law 15767
subst 15756 15758 15545 15766 15768
refl 15748
law 15770
subst 15755 15748 15545 15769 15771
= 15702 193
refl 15736
law 15774
subst 15773 11394 4400 11475 15775
subst 15747 15545 15748 15772 15776
subst 15747 15748 15745 15753 15777
subst 15746 15736 15745 15778 15775
subst 15741 15748 15745 15753 15772
subst 15741 15745 15736 15779 15780
mp 15740 15744 15781
mp 15711 15739 15782
+ 11397 1
= 15784 1318
imp 15785 89
all 15786
imp 15787 89
= 15703 11397
imp 15789 89
all 15790
imp 15791 89
* 576 17
= 15718 15793
imp 15794 89
all 15795
imp 15796 89
+ 15793 1
= 15798 5
imp 15799 89
all 15800
imp 15801 89
imp 15802 15722
imp 15797 15803
* 780 112
s 15805
+ 15806 1
= 15807 17
imp 15808 89
all 15809
imp 15810 89
= 15807 5
imp 15812 89
all 15813
imp 15814 89
imp 108 15815
imp 15811 15816
all 15817
spec 125 15736 2918
spec 15818 3643 15819
spec 15804 4365 15820
= 2405 576
imp 15822 89
all 15823
imp 15824 89
= 15718 11418
imp 15826 89
all 15827
imp 15828 89
imp 108 15829
imp 298 15830
imp 15825 15831
= 5258 747
imp 15833 89
all 15834
imp 15835 89
s 9980
+ 15837 1
= 15838 9479
imp 15839 89
all 15840
imp 15841 89
imp 108 15842
imp 298 15843
imp 15836 15844
all 15845
= 5488 112
imp 15847 89
all 15848
imp 15849 89
s 9994
+ 15851 1
= 15852 148
imp 15853 89
all 15854
imp 15855 89
imp 108 15856
imp 298 15857
imp 15850 15858
all 15859
all 15860
spec 1760 569 2918
spec 15861 252 15862
spec 15846 1 15863
spec 15832 1 15864
mp 15664 15865 2918
imp 10983 302
imp 3632 302
all 15868
spec 1765 252 2918
= 289 1017
imp 15871 89
all 15872
imp 15873 89
imp 2409 302
imp 15874 15875
spec 8656 846 8657
spec 15876 252 15877
= 2 576
imp 15879 89
all 15880
imp 15881 89
spec 3251 569 3252
mp 15882 15883 5057
mp 2064 15878 15884
mp 15664 15885 2918
mp 7846 15870 15886
spec 15869 127 15887
spec 15867 1 15888
mp 10927 15889 2918
mp 302 15866 15890
spec 92 1 2918
mp 92 15891 15892
mp 15792 15821 15893
= 11397 1
imp 15895 15802
spec 110 3643 2918
spec 15896 4365 15897
mp 11577 15898 11442
mp 15788 15894 15899
mp 15707 15783 15900
mp 15511 15701 15901
subst 15507 4365 17 11024 15902
subst 914 1318 112 11012 15903
intro 15904
mp 10865 15905 13413
intro 15906
mp 10927 15907 13421
intro 15908
mp 10929 15909 2918
mp 1484 2918 15910
intro 15911
gen 15912
mp 10931 10992 15913
intro 15914
dne 15915
intro 15916
mp 15485 2918 13410
intro 15918
dne 15919
mp 10865 15917 15920
intro 15921
mp 3355 2918 2918
intro 15923
intro 15924
mp 15485 2918 15925
intro 15926
dne 15927
mp 3355 15922 15928
intro 15929
mp 15486 15930 2918
mp 15501 2918 15931
intro 15932
gen 15933
mp 15488 15497 15934
intro 15935
dne 15936
intro 15937
intro 15938
intro 15939
gen 15940
gen 15941
gen 15942
gen 15943
gen 15944
mp 1839 15484 15945
intro 15946
imp 1255 302
all 15948
imp 1763 15949
all 15950
imp 1360 302
all 15952
ind 1763
imp 10627 1361
spec 1363 5 2918
spec 15955 1 15956
mp 1360 15957 2918
subst 3599 1 51 15958 3601
spec 92 51 2918
subst 302 51 1 15959 15960
intro 15961
gen 15962
mp 15953 15954 15963
imp 2811 3344
imp 15965 89
imp 15966 89
imp 232 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
= 5 4537
imp 15976 89
imp 15975 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 1831 15982
imp 4371 89
imp 4150 15984
all 15985
spec 1316 17 2918
spec 15986 5 15987
spec 15983 1 15988
mp 1255 15989 2918
mp 1307 2918 2918
intro 15991
intro 15992
mp 1309 2918 15993
intro 15994
dne 15995
subst 1414 5 1306 15996 4520
spec 309 1 2918
spec 308 112 15998
imp 15975 302
spec 16000 1 2918
mp 1305 2918 2918
intro 16002
intro 16003
mp 1309 2918 16004
intro 16005
dne 16006
mp 1305 16001 16007
mp 302 15999 16008
mp 417 16009 2918
subst 302 1306 5 15997 16010
mp 298 2918 16011
intro 16012
gen 16013
mp 1312 15990 16014
intro 16015
dne 16016
intro 16017
gen 16018
intro 16019
gen 16020
mp 15951 15964 16021
intro 16022
gen 16023
mp 1766 15947 16024
intro 16025
* 618 17
+ 16027 1
= 16028 148
imp 16029 89
all 16030
imp 16031 89
= 1750 16027
imp 16033 89
all 16034
imp 16035 89
* 620 112
= 2768 16037
imp 16038 89
all 16039
imp 16040 89
+ 16037 1
= 16042 5
imp 16043 89
all 16044
imp 16045 89
= 2768 5
imp 16047 89
all 16048
imp 16049 89
imp 16046 16050
imp 16041 16051
= 4447 17
imp 16053 89
all 16054
imp 16055 89
= 4447 5
imp 16057 89
all 16058
imp 16059 89
imp 108 16060
imp 16056 16061
all 16062
s 148
spec 125 16064 2918
spec 16063 1699 16065
spec 16052 70 16066
+ 146 51
+ 16068 1
= 16069 16027
imp 16070 89
all 16071
imp 16072 89
= 1750 16068
imp 16074 89
all 16075
imp 16076 89
+ 2766 51
= 2768 16078
imp 16079 89
all 16080
imp 16081 89
+ 16078 1
= 16083 5
imp 16084 89
all 16085
imp 16086 89
imp 16087 16050
imp 16082 16088
+ 148 51
spec 16063 16090 16065
spec 16089 1699 16091
= 16064 16090
= 1749 1
imp 16094 16050
spec 110 16064 2918
spec 16095 16090 16096
+ 51 14026
= 1 16068
= 16068 1
+ 14026 51
+ 1 14157
= 14159 16102
spec 15 14026 2918
spec 16103 51 16104
= 16068 8341
spec 4538 5 4539
refl 16090
law 16108
subst 16106 148 14026 16107 16109
subst 16100 16101 16098 16105 16110
subst 16099 16090 16098 16111 16109
s 14026
+ 14157 51
= 1 16114
= 16114 1
+ 14026 0
s 16117
+ 14157 0
s 16119
= 16120 193
add0 14026
law 16122
refl 16118
law 16124
subst 16121 16117 14026 16123 16125
addS 14026 0
law 16127
subst 16116 16118 16113 16126 16128
refl 16101
law 16130
subst 16115 16101 16113 16129 16131
= 1749 193
refl 16064
law 16134
subst 16133 148 14026 16107 16135
subst 16094 16113 16101 16132 16136
subst 16094 16101 16098 16105 16137
subst 16094 16098 16090 16112 16138
mp 16093 16097 16139
mp 16077 16092 16140
+ 146 17
+ 16142 1
= 16143 16027
imp 16144 89
all 16145
imp 16146 89
= 16069 16142
imp 16148 89
all 16149
imp 16150 89
+ 2766 112
= 16083 16152
imp 16153 89
all 16154
imp 16155 89
+ 16152 1
= 16157 5
imp 16158 89
all 16159
imp 16160 89
imp 16161 16087
imp 16156 16162
+ 4445 51
+ 16164 1
= 16165 17
imp 16166 89
all 16167
imp 16168 89
= 16165 5
imp 16170 89
all 16171
imp 16172 89
imp 108 16173
imp 16169 16174
all 16175
+ 148 5
spec 125 16090 2918
spec 16176 16177 16178
spec 16163 1699 16179
= 147 146
imp 16181 89
all 16182
imp 16183 89
+ 2766 1
= 16185 2766
imp 16186 89
all 16187
imp 16188 89
+ 2766 5
= 16083 16190
imp 16191 89
all 16192
imp 16193 89
imp 302 16194
imp 16189 16195
+ 4445 1
= 16197 4445
imp 16198 89
all 16199
imp 16200 89
+ 4445 17
+ 16202 1
+ 4445 5
= 16203 16204
imp 16205 89
all 16206
imp 16207 89
imp 108 16208
imp 16201 16209
all 16210
+ 2071 1
= 16212 112
imp 16213 89
all 16214
imp 16215 89
+ 2071 17
+ 16217 1
= 16218 135
imp 16219 89
all 16220
imp 16221 89
imp 108 16222
imp 16216 16223
all 16224
all 16225
spec 144 148 2918
spec 16226 148 16227
spec 16211 51 16228
spec 16196 5 16229
spec 92 148 2918
mp 16184 16230 16231
mp 298 16232 2918
mp 16151 16180 16233
= 16177 1699
= 16142 1
imp 16236 16161
spec 110 16177 2918
spec 16237 1699 16238
+ 5 14026
= 1 16027
= 16027 1
* 4604 5
* 4660 17
= 16244 1
+ 218 148
+ 2525 146
= 16247 1
+ 5 148
+ 17 146
= 16250 25
refl 16249
law 16252
subst 16251 148 14026 16107 16253
+ 1 146
= 16247 16255
refl 16246
law 16257
subst 16256 218 5 13603 16258
subst 16248 16249 16240 16254 16259
= 11568 11571
spec 10095 112 10096
spec 16261 5 16262
subst 16245 16246 16240 16260 16263
= 16027 13531
= 128 5113
spec 15 112 2918
spec 16266 51 16267
= 1 4672
= 4672 1
= 11600 193
refl 4639
law 16272
subst 16271 4339 112 6585 16273
addS 112 0
law 16275
subst 16270 4639 356 16274 16276
refl 4635
law 16278
subst 16269 4635 356 16277 16279
subst 14987 4635 4604 16268 16280
refl 1699
law 16282
subst 16265 356 4604 16281 16283
subst 16242 16243 16240 16264 16284
subst 16241 1699 16240 16285 16283
+ 14026 5
spec 16103 5 16104
= 16142 42
refl 16177
law 16290
subst 16289 148 14026 16107 16291
subst 16236 16287 16240 16288 16292
subst 16236 16240 1699 16286 16293
mp 16235 16239 16294
mp 16147 16234 16295
mp 16073 16141 16296
mp 16036 16067 16297
= 16042 1443
imp 16299 89
all 16300
imp 16301 89
imp 121 16302
imp 1770 16303
= 2017 252
imp 16305 89
all 16306
imp 16307 89
= 12606 4548
imp 16309 89
all 16310
imp 16311 89
imp 108 16312
imp 16308 16313
all 16314
= 2514 112
imp 16316 89
all 16317
imp 16318 89
= 2070 148
imp 16320 89
all 16321
imp 16322 89
imp 108 16323
imp 16319 16324
all 16325
all 16326
spec 157 356 2918
spec 16327 17 16328
spec 16315 5 16329
spec 16304 1 16330
mp 1484 16331 2918
mp 108 16332 2918
mp 16032 16298 16333
intro 16334
intro 16335
intro 16336
gen 16337
gen 16338
gen 16339
gen 16340
mp 1761 16026 16341
intro 16342
imp 1831 108
imp 1804 16344
all 16345
all 16346
imp 1744 16347
all 16348
imp 1089 89
imp 4194 16350
imp 16351 89
imp 16352 89
imp 232 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 10627 108
imp 16361 16362
all 16363
all 16364
ind 1744
spec 15280 1 15281
spec 4301 5 4302
mp 16361 16368 2918
subst 1414 5 51 16369 4520
= 51 1
refl 51
law 16372
subst 16371 51 1 10779 16373
subst 3599 51 5 16370 16374
mp 104 16367 16375
intro 16376
intro 16377
gen 16378
gen 16379
mp 16365 16366 16380
= 12754 112
imp 16382 89
all 16383
imp 16384 89
= 128 11034
imp 16386 89
all 16387
imp 16388 89
= 1044 11015
imp 16390 89
all 16391
imp 16392 89
imp 15556 1048
imp 16393 16394
spec 6596 1318 6597
spec 16395 17 16396
= 112 1318
imp 6728 1048
spec 110 112 2918
spec 16399 1318 16400
mp 16398 16401 2918
mp 16389 16397 16402
+ 1318 1
= 16404 112
imp 16405 89
all 16406
imp 16407 89
= 12754 1318
imp 16409 89
all 16410
imp 16411 89
= 12766 11034
imp 16413 89
all 16414
imp 16415 89
= 12754 5
imp 16417 89
all 16418
imp 16419 89
imp 16420 15556
imp 16416 16421
+ 15531 1
= 16423 17
imp 16424 89
all 16425
imp 16426 89
= 16423 5
imp 16428 89
all 16429
imp 16430 89
imp 108 16431
imp 16427 16432
all 16433
spec 125 1318 2918
spec 16434 4365 16435
spec 16422 17 16436
spec 15569 252 15580
spec 15634 5 2918
spec 15631 1 16439
mp 15605 16440 2918
mp 10927 16441 2918
mp 108 16438 16442
mp 15642 16443 2918
mp 16412 16437 16444
= 4365 17
= 1318 1
imp 16447 16420
spec 110 4365 2918
spec 16448 17 16449
mp 16446 16450 11024
mp 16408 16445 16451
mp 16385 16403 16452
intro 16453
mp 10865 16454 13413
intro 16455
mp 10927 16456 13421
intro 16457
mp 10929 16458 2918
mp 132 2918 16459
intro 16460
gen 16461
mp 10931 10992 16462
intro 16463
dne 16464
intro 16465
mp 10865 16466 15920
intro 16467
mp 3355 16468 15928
intro 16469
mp 15486 16470 2918
mp 117 2918 16471
intro 16472
gen 16473
mp 15488 15497 16474
intro 16475
dne 16476
intro 16477
intro 16478
gen 16479
gen 16480
intro 16481
gen 16482
mp 16349 16381 16483
intro 16484
gen 16485
gen 16486
mp 1748 16343 16487
intro 16488
imp 1725 14603
all 16490
imp 236 1695
all 16492
all 16493
imp 16494 276
imp 16495 89
imp 16496 89
imp 232 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
ind 1725
spec 287 51 2918
mp 16505 16506 16507
* 51 51
spec 56 51 2918
imp 740 1695
all 16511
all 16512
imp 16513 834
imp 16514 89
imp 16515 89
imp 232 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
s 10815
+ 16525 1
= 16526 859
imp 16527 89
all 16528
imp 16529 89
+ 864 10815
= 17 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16530 16536
imp 16537 89
imp 16538 89
imp 14515 16539
imp 16540 89
imp 16541 89
imp 232 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16524 16550
all 16551
spec 887 51 2918
spec 16552 1 16553
spec 16551 51 16554
mp 1725 16555 2918
subst 14526 16509 51 16510 16556
intro 16557
gen 16558
mp 16491 16508 16559
mp 1726 16489 16560
intro 16561
imp 1259 1662
all 16563
all 16564
imp 16565 1294
imp 16566 89
imp 16567 89
imp 232 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
* 1 0
= 5 16577
imp 16578 89
imp 16576 16579
imp 16580 89
imp 16581 89
all 16582
imp 2808 1662
all 16584
all 16585
imp 16586 3344
imp 16587 89
imp 16588 89
imp 232 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 16579
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 14649 16602
imp 16583 89
imp 1676 16604
all 16605
spec 1316 0 2918
spec 16606 5 16607
spec 16603 1 16608
mp 1676 16609 2918
mul0 1
law 16611
subst 1450 16577 0 16612 2918
intro 16613
mp 16578 2918 2918
intro 16615
intro 16616
mp 16580 2918 16617
intro 16618
dne 16619
mp 16578 16614 16620
intro 16621
mp 16576 2918 2918
intro 16623
intro 16624
mp 16580 2918 16625
intro 16626
dne 16627
mp 16576 16622 16628
intro 16629
mp 16581 16630 2918
mp 909 2918 16631
intro 16632
gen 16633
mp 16583 16610 16634
intro 16635
dne 16636
intro 16637
gen 16638
gen 16639
mp 1679 16562 16640
intro 16641
imp 14818 3298
all 16643
all 16644
imp 16645 14863
imp 16646 89
imp 16647 89
imp 232 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 4367
imp 16657 89
imp 16658 89
all 16659
imp 2466 3298
all 16661
all 16662
imp 16663 2502
imp 16664 89
imp 16665 89
imp 232 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 2186 3383
all 16675
all 16676
imp 16677 15124
imp 16678 89
imp 16679 89
imp 232 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16688 4402
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16674 16693
spec 4432 846 4433
spec 16694 1 16695
mp 1630 16696 2918
= 3359 127
imp 16698 89
all 16699
imp 16700 89
+ 9606 1
= 16702 576
imp 16703 89
all 16704
imp 16705 89
= 25 9606
imp 16707 89
all 16708
imp 16709 89
= 113 9623
imp 16711 89
all 16712
imp 16713 89
= 9624 5
imp 16715 89
all 16716
imp 16717 89
imp 16718 121
imp 16714 16719
spec 8489 11061 8490
spec 16720 569 16721
= 5 11061
spec 15280 11061 15281
= 1318 4400
refl 4365
law 16726
subst 16725 1 127 2918 16727
subst 1450 4365 11061 16728 2918
mp 16723 16724 16729
mp 16710 16722 16730
= 9624 747
imp 16732 89
all 16733
imp 16734 89
imp 7662 16718
imp 16735 16736
+ 9771 1
= 16738 17
imp 16739 89
all 16740
imp 16741 89
= 16738 5
imp 16743 89
all 16744
imp 16745 89
imp 108 16746
imp 16742 16747
all 16748
spec 125 11061 2918
spec 16749 569 16750
spec 16737 569 16751
= 7853 576
imp 16753 89
all 16754
imp 16755 89
= 16702 7852
imp 16757 89
all 16758
imp 16759 89
= 9624 7918
imp 16761 89
all 16762
imp 16763 89
= 7919 5
imp 16765 89
all 16766
imp 16767 89
imp 16768 16718
imp 16764 16769
spec 16749 1437 16750
spec 16770 569 16771
= 9624 11397
imp 16773 89
all 16774
imp 16775 89
imp 7609 16776
imp 5191 16777
= 15798 11418
imp 16779 89
all 16780
imp 16781 89
imp 108 16782
imp 9959 16783
all 16784
= 7658 112
imp 16786 89
all 16787
imp 16788 89
+ 15712 1
= 16790 148
imp 16791 89
all 16792
imp 16793 89
imp 108 16794
imp 16789 16795
all 16796
all 16797
spec 157 127 2918
spec 16798 127 16799
spec 16785 252 16800
spec 16778 112 16801
mp 5187 16802 6338
mp 16701 16803 2918
mp 16760 16772 16804
imp 7568 16754
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 2009 16810
imp 16811 89
imp 7851 16812
imp 16813 89
imp 7912 191
= 15784 747
imp 16816 89
imp 7917 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 7846 16822
imp 16823 89
imp 16815 16824
imp 16825 89
all 16817
imp 16827 89
imp 16826 16828
= 894 780
imp 16830 89
imp 480 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 298 16836
imp 16837 89
imp 932 16838
imp 16839 89
all 16831
imp 16841 89
imp 16840 16842
all 16843
spec 1479 569 2918
spec 16844 127 16845
spec 16829 112 16846
mp 16814 16847 2918
mp 16756 16805 16848
mp 16706 16752 16849
= 569 569
= 576 1
imp 16852 7662
spec 110 569 2918
spec 16853 569 16854
refl 569
law 16856
mp 16851 16855 16857
mp 9959 16850 16858
mp 16706 16731 16859
intro 16860
* 1017 569
+ 569 16862
+ 16863 1
+ 127 16862
= 16864 16865
imp 16866 89
all 16867
imp 16868 89
= 9720 532
imp 16870 89
all 16871
imp 16872 89
= 3445 252
imp 16874 89
all 16875
imp 16876 89
imp 16873 16877
+ 11646 1
= 16879 18
imp 16880 89
all 16881
imp 16882 89
= 7658 17
imp 16884 89
all 16885
imp 16886 89
imp 16883 16887
all 16888
spec 166 252 2918
spec 16889 112 16890
spec 16878 1025 16891
* 1018 569
+ 16893 1
= 16894 16865
imp 16895 89
all 16896
imp 16897 89
= 16864 16893
imp 16899 89
all 16900
imp 16901 89
* 968 576
+ 576 16903
+ 16904 1
* 969 576
= 16905 16906
imp 16907 89
all 16908
imp 16909 89
+ 16906 1
= 16911 5
imp 16912 89
all 16913
imp 16914 89
= 16905 5
imp 16916 89
all 16917
imp 16918 89
imp 16915 16919
imp 16910 16920
+ 112 1025
* 1524 747
+ 747 16923
+ 16924 1
= 16925 17
imp 16926 89
all 16927
imp 16928 89
= 16925 5
imp 16930 89
all 16931
imp 16932 89
imp 108 16933
imp 16929 16934
all 16935
* 1012 252
+ 252 1025
spec 125 16938 2918
spec 16936 16937 16939
spec 16921 16922 16940
= 16938 16937
= 16863 1
imp 16943 16919
spec 110 16938 2918
spec 16944 16937 16945
+ 252 11384
+ 252 16947
= 1 16893
= 16893 1
+ 51 576
+ 51 16951
* 16952 252
+ 51 747
+ 51 16954
* 16955 569
= 16956 1
* 16951 252
+ 10642 16958
* 16954 569
+ 11661 16960
= 16961 1
+ 252 16958
+ 569 16960
= 16964 3359
= 16960 1
+ 10642 2071
* 747 569
+ 11661 16968
= 16969 1
+ 252 2071
+ 569 16968
= 16972 3359
spec 9808 252 9809
refl 16971
law 16975
subst 16973 2071 11384 16974 16976
+ 1 16968
= 16969 16978
refl 16967
law 16980
subst 16979 10642 252 12931 16981
subst 16970 16971 16947 16977 16982
* 16954 1
+ 55 9662
= 16984 16985
spec 10095 576 10096
spec 16986 252 16987
subst 16966 16967 16947 16983 16988
refl 16963
law 16990
subst 16965 16958 16947 16989 16991
+ 1 16960
= 16961 16993
refl 16959
law 16995
subst 16994 10642 252 12931 16996
subst 16962 16963 16948 16992 16997
* 16955 1
+ 55 16984
= 16999 17000
spec 10095 16951 10096
spec 17001 252 17002
subst 16957 16959 16948 16998 17003
= 16893 4400
= 1018 1
+ 16951 51
+ 16954 51
= 17008 1
+ 576 51
+ 51 17010
+ 747 51
+ 51 17012
= 17013 289
+ 1 747
= 7658 17015
spec 15 576 2918
spec 17016 51 17017
refl 17011
law 17019
subst 17014 17010 16951 17018 17020
+ 16954 1
+ 51 7658
= 17022 17023
spec 8334 576 8335
spec 17024 51 17025
subst 17009 17011 16952 17021 17026
s 16951
= 1 17008
+ 16951 0
s 17030
+ 16954 0
s 17032
= 17033 193
add0 16951
law 17035
refl 17031
law 17037
subst 17034 17030 16951 17036 17038
addS 16951 0
law 17040
subst 17009 17031 17028 17039 17041
refl 17007
law 17043
subst 17029 17007 17028 17042 17044
= 1018 193
= 1017 1
= 1 17012
= 17012 1
s 4206
s 4248
= 17051 193
add0 576
law 17053
refl 17050
law 17055
subst 17052 4206 576 17054 17056
addS 576 0
law 17058
subst 17049 17050 1011 17057 17059
refl 17010
law 17061
subst 17048 17010 1011 17060 17062
subst 17047 17010 16951 17018 17063
refl 1012
law 17065
subst 17046 1011 16951 17064 17066
subst 17006 17028 17007 17045 17067
subst 17006 17007 16952 17027 17068
refl 16937
law 17070
subst 17005 1012 16952 17069 17071
subst 16950 16953 16948 17004 17072
subst 16949 16937 16948 17073 17071
= 16863 3359
= 16862 1
= 16862 4400
refl 1025
law 17078
subst 17077 1011 16951 17064 17079
subst 17076 16958 16947 16989 17080
refl 16938
law 17082
subst 17075 1025 16947 17081 17083
subst 16943 16948 16937 17074 17084
mp 16942 16946 17085
mp 16902 16941 17086
+ 16865 1
= 17088 16865
imp 17089 89
all 17090
imp 17091 89
+ 252 16903
= 16911 17093
imp 17094 89
all 17095
imp 17096 89
+ 17093 1
= 17098 5
imp 17099 89
all 17100
imp 17101 89
imp 17102 16915
imp 17097 17103
* 2234 747
+ 17105 1
= 17106 17
imp 17107 89
all 17108
imp 17109 89
= 17106 5
imp 17111 89
all 17112
imp 17113 89
imp 108 17114
imp 17110 17115
all 17116
spec 125 16937 2918
spec 17117 16922 17118
spec 17104 16922 17119
= 3359 112
imp 17121 89
all 17122
imp 17123 89
imp 17124 16898
imp 16898 17124
imp 17126 89
imp 17125 17127
= 1012 0
imp 17129 908
= 289 1018
imp 17131 89
all 17132
imp 17133 89
= 7 969
imp 17135 89
all 17136
imp 17137 89
* 1018 112
+ 17139 1
= 17140 16865
imp 17141 89
imp 17138 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17134 17147
imp 17148 89
imp 17130 17149
imp 17150 89
imp 2228 2045
* 969 127
+ 17153 1
= 17154 17093
imp 17155 89
imp 2238 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 2233 17161
imp 17162 89
imp 17152 17163
imp 17164 89
= 2239 17093
imp 17166 89
all 17167
imp 17168 89
imp 421 17169
imp 17169 421
imp 17171 89
imp 17170 17172
imp 17173 89
imp 17165 17174
imp 2233 17175
+ 569 16923
= 7831 17177
imp 17178 89
imp 7494 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 7490 17184
imp 17185 89
imp 7829 17186
imp 17187 89
= 7496 17177
imp 17189 89
all 17190
imp 17191 89
imp 204 17192
imp 17192 204
imp 17194 89
imp 17193 17195
imp 17196 89
imp 17188 17197
imp 7490 17198
all 17199
* 943 780
+ 576 17201
= 915 17202
imp 17203 89
imp 914 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 550 17209
imp 17210 89
imp 910 17211
imp 17212 89
= 1507 17202
imp 17214 89
all 17215
imp 17216 89
imp 204 17217
imp 17217 204
imp 17219 89
imp 17218 17220
imp 17221 89
imp 17213 17222
imp 550 17223
all 17224
all 17225
spec 1521 16922 2918
spec 17226 1012 17227
spec 17200 17 17228
spec 17176 252 17229
spec 293 1011 2918
mp 17134 17230 17231
mp 17151 17232 2918
mp 17125 2918 2918
intro 17234
intro 17235
mp 17128 17233 17236
intro 17237
dne 17238
mp 17124 17239 2918
mp 16898 17120 17240
= 16922 16922
= 16865 1
imp 17243 17102
spec 110 16922 2918
spec 17244 16922 17245
refl 16922
law 17247
mp 17242 17246 17248
mp 17092 17241 17249
mp 16898 17087 17250
mp 16869 16892 17251
mp 16701 16861 17252
intro 17253
= 2514 14822
imp 17255 89
all 17256
imp 17257 89
+ 14827 576
= 17 17259
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
imp 17258 17264
imp 17265 89
imp 17266 89
imp 16645 17267
imp 17268 89
imp 17269 89
imp 232 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 16677 15097
imp 17279 89
imp 17280 89
imp 232 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 16688 104
imp 17289 17290
imp 7444 3465
all 17292
all 17293
imp 17294 8764
imp 17295 89
imp 17296 89
imp 232 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17294 8791
imp 17306 89
imp 17307 89
imp 232 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 104
imp 17305 17317
all 17318
imp 3544 1377
imp 17320 89
imp 17321 89
imp 232 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 3555 104
imp 17330 17331
all 17332
all 17333
spec 1393 252 2918
spec 17334 1011 17335
spec 17319 1 17336
spec 17291 127 17337
mp 16656 17338 2918
mp 17278 17339 2918
mp 7389 17254 17340
intro 17341
mp 16657 2918 4899
intro 17343
dne 17344
mp 4366 17342 17345
intro 17346
mp 16656 2918 2918
intro 17348
intro 17349
mp 16657 2918 17350
intro 17351
dne 17352
mp 16656 17347 17353
intro 17354
mp 16658 17355 2918
mp 5222 2918 17356
intro 17357
gen 17358
mp 16660 16697 17359
intro 17360
dne 17361
intro 17362
gen 17363
intro 17364
intro 17365
intro 17366
intro 17367
gen 17368
gen 17369
gen 17370
gen 17371
gen 17372
gen 17373
mp 1646 16642 17374
intro 17375
all 917
imp 17377 89
= 1507 406
imp 17379 89
all 17380
imp 17381 89
= 147 1437
imp 17383 89
all 17384
imp 17385 89
= 2047 5
imp 17387 89
all 17388
imp 17389 89
imp 17390 4946
imp 17386 17391
= 16185 17
imp 17393 89
all 17394
imp 17395 89
= 16185 5
imp 17397 89
all 17398
imp 17399 89
imp 108 17400
imp 17396 17401
all 17402
spec 125 70 2918
spec 17403 69 17404
spec 17392 112 17405
= 113 112
imp 17407 89
all 17408
imp 17409 89
= 128 127
imp 17411 89
all 17412
imp 17413 89
= 147 1443
imp 17415 89
all 17416
imp 17417 89
imp 108 17418
imp 17414 17419
= 7570 4548
imp 17421 89
all 17422
imp 17423 89
imp 108 17424
imp 5187 17425
all 17426
+ 10139 1
= 17428 148
imp 17429 89
all 17430
imp 17431 89
imp 108 17432
imp 17124 17433
all 17434
all 17435
spec 157 17 2918
spec 17436 17 17437
spec 17427 1 17438
spec 17420 5 17439
spec 92 17 2918
mp 17410 17440 17441
mp 204 17442 2918
mp 17382 17406 17443
imp 2045 191
imp 1448 89
all 17446
imp 17447 89
imp 417 17448
imp 17449 89
imp 17445 17450
imp 17451 89
all 1446
imp 17453 89
imp 17452 17454
= 894 569
imp 17456 89
imp 480 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 298 17462
imp 17463 89
imp 932 17464
imp 17465 89
all 17457
imp 17467 89
imp 17466 17468
all 17469
spec 1479 112 2918
spec 17470 17 17471
spec 17455 5 17472
mp 926 17473 2918
mp 17378 17444 17474
intro 17475
mp 1512 2918 17476
= 619 127
imp 17478 89
all 17479
imp 17480 89
spec 181 112 2918
= 619 148
imp 17483 89
all 17484
imp 17485 89
= 967 146
imp 17487 89
all 17488
imp 17489 89
imp 4946 14986
imp 17490 17491
= 2017 17
imp 17493 89
all 17494
imp 17495 89
imp 108 2130
imp 17496 17497
all 17498
spec 125 356 2918
spec 17499 70 17500
spec 17492 112 17501
* 112 168
+ 17503 1
= 17504 148
imp 17505 89
all 17506
imp 17507 89
= 619 17503
imp 17509 89
all 17510
imp 17511 89
* 127 356
= 967 17513
imp 17514 89
all 17515
imp 17516 89
+ 17513 1
= 17518 5
imp 17519 89
all 17520
imp 17521 89
imp 17522 14986
imp 17517 17523
spec 17499 1497 17500
spec 17524 70 17525
* 127 6
= 967 17527
imp 17528 89
all 17529
imp 17530 89
imp 17452 17531
imp 417 17532
= 2017 1497
imp 17534 89
all 17535
imp 17536 89
imp 17466 17537
imp 298 17538
all 17539
spec 1505 112 2918
spec 17540 17 17541
spec 17533 5 17542
mp 550 17543 2918
mp 926 17544 2918
mp 17512 17526 17545
= 17518 1443
imp 17547 89
all 17548
imp 17549 89
imp 2946 17550
imp 17414 17551
spec 17427 6 17438
spec 17552 1 17553
mp 17410 17554 17441
imp 204 89
spec 616 1 2918
spec 615 5 17557
mp 17556 17558 2918
mp 186 17555 17559
mp 17508 17546 17560
mp 17486 17502 17561
mp 1511 17562 2918
mp 17481 17482 17563
intro 17564
dne 17565
intro 17566
mp 1513 17477 17567
intro 17568
intro 17569
intro 17570
gen 17571
gen 17572
gen 17573
gen 17574
mp 1522 17376 17575
intro 17576
mp 933 2918 2918
intro 17578
intro 17579
mp 935 2918 17580
intro 17581
dne 17582
mp 298 17583 2918
+ 5 406
s 17585
+ 17586 1
= 17587 17503
imp 17588 89
all 17589
imp 17590 89
= 619 17586
imp 17592 89
all 17593
imp 17594 89
+ 17 1437
s 17596
= 967 17597
imp 17598 89
all 17599
imp 17600 89
+ 17597 1
= 17602 5
imp 17603 89
all 17604
imp 17605 89
imp 17606 14986
imp 17601 17607
s 13578
spec 17499 17609 17500
spec 17608 1497 17610
= 356 17609
imp 14987 14986
spec 110 356 2918
spec 17613 17609 17614
= 618 193
= 502 1
+ 1 13568
= 1 17585
= 17585 8
spec 14097 5 14098
refl 13578
law 17622
subst 17620 69 13568 17621 17623
subst 17619 13578 17618 17624 17623
+ 1 13837
= 13839 17626
spec 15 13568 2918
spec 17627 1 17628
= 502 13
refl 894
law 17631
subst 17630 69 13568 17621 17632
subst 17617 13570 17618 17629 17633
subst 17617 17618 13578 17625 17634
= 1 502
subst 17636 894 112 2918 17632
subst 6728 894 13578 17635 17637
subst 17616 112 13578 17638 14996
mp 17612 17615 17639
mp 17595 17611 17640
+ 112 406
+ 17642 1
= 17643 17503
imp 17644 89
all 17645
imp 17646 89
= 17587 17642
imp 17648 89
all 17649
imp 17650 89
+ 127 1437
= 17602 17652
imp 17653 89
all 17654
imp 17655 89
+ 17652 1
= 17657 5
imp 17658 89
all 17659
imp 17660 89
imp 17661 17606
imp 17656 17662
+ 112 7852
s 17664
+ 17665 1
= 17666 17
imp 17667 89
all 17668
imp 17669 89
= 17666 5
imp 17671 89
all 17672
imp 17673 89
imp 108 17674
imp 17670 17675
all 17676
+ 17 69
spec 125 17609 2918
spec 17677 17678 17679
spec 17663 1497 17680
= 915 406
imp 17682 89
all 17683
imp 17684 89
= 169 127
imp 17686 89
all 17687
imp 17688 89
= 17602 4684
imp 17690 89
all 17691
imp 17692 89
imp 17390 17693
imp 17689 17694
+ 112 17
s 17696
+ 17697 1
= 17698 532
imp 17699 89
all 17700
imp 17701 89
imp 108 17702
imp 1436 17703
all 17704
spec 1495 1 2918
spec 1494 17 17706
spec 17705 69 17707
spec 17695 69 17708
mp 480 17709 2918
spec 92 69 2918
mp 17685 17710 17711
mp 17651 17681 17712
= 17678 1497
= 17642 1
imp 17715 17661
spec 110 17678 2918
spec 17716 1497 17717
+ 13568 17
= 1 17503
= 17503 1
* 17 8330
* 112 4602
= 17723 1
+ 17 13568
spec 4632 13568 4633
* 17 51
+ 17727 69
+ 10815 406
= 17729 1
= 17642 113
refl 17678
law 17732
subst 17731 69 13568 17621 17733
+ 1 406
= 17729 17735
spec 53 17 2918
refl 17728
law 17738
subst 17736 17727 17 17737 17739
subst 17730 17678 17725 17734 17740
* 112 289
+ 10815 311
= 17742 17743
spec 14106 51 14107
spec 17744 5 17745
subst 17724 17728 17725 17741 17746
subst 17724 17725 17719 17726 17747
= 17503 311
= 168 1
spec 13357 51 13358
= 1 4630
= 4630 1
= 4638 193
add0 5
law 17755
refl 8349
law 17757
subst 17754 6407 5 17756 17758
addS 5 0
law 17760
subst 17753 8349 6 17759 17761
refl 8344
law 17763
subst 17752 8344 6 17762 17764
subst 17750 8344 8330 17751 17765
refl 1497
law 17767
subst 17749 6 8330 17766 17768
subst 17721 17722 17719 17748 17769
subst 17720 1497 17719 17770 17768
subst 17715 17725 17719 17726 17734
subst 17715 17719 1497 17771 17772
mp 17714 17718 17773
mp 17647 17713 17774
mp 17591 17641 17775
intro 17776
mp 895 2918 2918
intro 17778
intro 17779
mp 897 2918 17780
intro 17781
dne 17782
mp 895 17777 17783
intro 17784
mp 480 2918 2918
intro 17786
intro 17787
mp 897 2918 17788
intro 17789
dne 17790
mp 480 17785 17791
intro 17792
mp 898 17793 2918
mp 17512 2918 17794
intro 17795
gen 17796
mp 900 17584 17797
intro 17798
dne 17799
intro 17800
intro 17801
gen 17802
gen 17803
gen 17804
mp 1506 17577 17805
intro 17806
= 1486 8446
imp 17808 89
all 17809
imp 17810 89
+ 4595 1
+ 620 112
= 17812 17813
imp 17814 89
all 17815
imp 17816 89
+ 17813 1
= 17818 5
imp 17819 89
all 17820
imp 17821 89
= 17812 5
imp 17823 89
all 17824
imp 17825 89
imp 17822 17826
imp 17817 17827
+ 2770 1
= 17829 17
imp 17830 89
all 17831
imp 17832 89
= 17829 5
imp 17834 89
all 17835
imp 17836 89
imp 108 17837
imp 17833 17838
all 17839
+ 356 5
s 135
spec 125 17842 2918
spec 17840 17841 17843
spec 17828 25 17844
= 17842 17841
= 1485 1
imp 17847 17826
spec 110 17842 2918
spec 17848 17841 17849
= 1 8446
s 128
= 619 17852
spec 11 112 2918
spec 17853 5 17854
refl 17841
law 17856
subst 17851 17841 17842 17855 17857
mp 17846 17850 17858
mp 17811 17845 17859
= 17818 4684
imp 17861 89
all 17862
imp 17863 89
imp 121 17864
imp 1770 17865
+ 846 17
+ 17867 1
= 17868 532
imp 17869 89
all 17870
imp 17871 89
imp 108 17872
imp 16308 17873
all 17874
+ 1011 17
+ 17876 1
= 17877 135
imp 17878 89
all 17879
imp 17880 89
imp 108 17881
imp 16319 17882
all 17883
all 17884
spec 144 356 2918
spec 17885 17 17886
spec 17875 5 17887
spec 17866 1 17888
mp 1484 17889 2918
mp 108 17890 2918
mp 8451 17860 17891
intro 17892
intro 17893
gen 17894
gen 17895
gen 17896
gen 17897
mp 1496 17807 17898
intro 17899
imp 1408 89
all 17901
imp 909 7389
= 1416 252
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 436 17908
imp 17909 89
imp 298 17910
imp 17911 89
imp 17903 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
spec 1431 17 2918
spec 17917 5 17918
spec 917 1 2918
= 2047 252
imp 17921 89
imp 1041 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 417 17927
imp 17928 89
imp 2046 17929
imp 17930 89
imp 2045 7389
+ 3638 5
= 17933 252
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 914 17938
imp 17939 89
imp 417 17940
imp 17941 89
imp 17932 17942
imp 17943 89
imp 17944 916
imp 17931 17945
= 7570 569
imp 17947 89
imp 7568 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
imp 2009 17953
imp 17954 89
imp 7564 17955
imp 17956 89
= 1 252
imp 7563 17958
+ 3643 5
= 17960 569
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 1041 17965
imp 17966 89
imp 2009 17967
imp 17968 89
imp 17959 17969
imp 17970 89
imp 17971 1445
imp 17957 17972
all 17973
= 915 576
imp 17975 89
imp 914 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 550 17981
imp 17982 89
imp 910 17983
imp 17984 89
= 1 569
imp 908 17986
= 1397 576
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 480 17992
imp 17993 89
imp 550 17994
imp 17995 89
imp 17987 17996
imp 17997 89
imp 17998 17456
imp 17985 17999
all 18000
all 18001
spec 1473 112 2918
spec 18002 17 18003
spec 17974 5 18004
spec 17946 1 18005
mp 926 18006 2918
mp 1408 18007 2918
mp 895 17920 18008
intro 18009
mp 17378 2918 18010
intro 18011
gen 18012
mp 17902 17919 18013
intro 18014
dne 18015
intro 18016
gen 18017
gen 18018
gen 18019
mp 1480 17900 18020
intro 18021
imp 908 89
imp 17944 919
imp 17931 18024
imp 417 18025
imp 17971 1448
imp 17957 18027
imp 2009 18028
all 18029
imp 17998 17459
imp 17985 18031
imp 550 18032
all 18033
all 18034
spec 1467 112 2918
spec 18035 17 18036
spec 18030 5 18037
spec 18026 1 18038
= 0 17
imp 18040 89
= 2 112
imp 18042 89
all 18043
imp 18044 89
spec 4967 17 4968
spec 97 17 2918
mp 18045 18046 18047
subst 191 0 17 2918 4973
mp 908 2918 18049
intro 18050
mp 18041 18048 18051
mp 550 18039 18052
mp 926 18053 2918
mp 1408 18054 2918
mp 897 18055 17780
intro 18056
dne 18057
mp 895 2918 18058
intro 18059
mp 1396 2918 2918
intro 18061
intro 18062
mp 1407 2918 18063
intro 18064
dne 18065
mp 908 18066 2918
spec 3 1 2918
= 406 1
* 0 5
spec 49 5 2918
= 406 13531
refl 69
law 18073
subst 18072 17 0 2918 18074
subst 18069 18070 0 18071 18075
subst 17630 69 0 18076 17632
subst 17617 2 1 18068 18077
subst 17617 1 112 18067 18078
mp 895 2918 18079
intro 18080
mp 18023 18060 18081
intro 18082
dne 18083
intro 18084
intro 18085
gen 18086
gen 18087
gen 18088
gen 18089
mp 1474 18022 18090
intro 18091
mp 923 2918 2918
intro 18093
intro 18094
mp 925 2918 18095
intro 18096
dne 18097
mp 550 18098 2918
= 502 127
imp 18100 89
imp 17689 18101
imp 18102 89
+ 3638 17
= 18104 252
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 17689 18109
imp 18110 89
imp 1436 18106
imp 18112 89
= 7853 569
imp 18114 89
imp 7568 18115
imp 18116 89
= 5 17
imp 18118 89
imp 1042 18119
+ 1437 5
= 18121 252
imp 18122 89
imp 568 18123
imp 18124 89
+ 7852 17
= 18126 569
imp 18127 89
imp 1093 18128
imp 18129 89
+ 4548 1
= 18131 569
imp 18132 89
imp 7568 18133
imp 18134 89
= 127 5
imp 18136 1451
imp 18137 89
imp 18135 18138
imp 18130 18139
= 619 576
imp 18141 89
all 18142
imp 18143 89
+ 7918 112
= 18145 576
imp 18146 89
imp 18144 18147
imp 18148 89
= 15784 576
imp 18150 89
imp 7917 18151
imp 18152 89
= 252 5
imp 1042 89
imp 18154 18155
imp 18156 89
imp 18153 18157
imp 18149 18158
all 18159
+ 9460 17
= 18161 747
imp 18162 89
imp 2543 18163
imp 18164 89
+ 11418 1
= 18166 747
imp 18167 89
imp 7987 18168
imp 18169 89
= 569 5
imp 18171 1451
imp 18172 89
imp 18170 18173
imp 18165 18174
all 18175
all 18176
+ 3923 17
= 18178 780
imp 18179 89
imp 5332 18180
imp 18181 89
= 9480 780
imp 18183 89
imp 9478 18184
imp 18185 89
imp 18186 1453
imp 18182 18187
all 18188
all 18189
all 18190
= 1438 1523
imp 18192 89
imp 1436 18193
imp 18194 89
= 1444 1523
imp 18196 89
imp 1041 18197
imp 18198 89
imp 18199 1453
imp 18195 18200
all 18201
all 18202
all 18203
all 18204
spec 1460 252 2918
spec 18205 127 18206
spec 18191 112 18207
spec 18177 5 18208
spec 18160 1 18209
spec 18140 17 18210
mp 18125 18211 2918
mp 18113 18212 2918
mp 18118 2918 2918
intro 18214
intro 18215
mp 18120 18213 18216
intro 18217
dne 18218
subst 18117 5 17 18219 2918
intro 18220
mp 1436 2918 2918
mp 18105 18222 2918
intro 18223
mp 18113 18221 18224
mp 1442 2918 18225
intro 18226
gen 18227
mp 18107 2918 18228
intro 18229
dne 18230
intro 18231
mp 18108 2918 2918
intro 18233
intro 18234
mp 18110 2918 18235
intro 18236
dne 18237
mp 18108 18232 18238
intro 18239
mp 17689 2918 2918
intro 18241
intro 18242
mp 18110 2918 18243
intro 18244
dne 18245
mp 17689 18240 18246
intro 18247
= 5 127
imp 2045 18249
imp 417 18111
imp 18251 89
imp 18250 18252
mp 18251 2918 2918
intro 18254
intro 18255
mp 18253 2918 18256
intro 18257
dne 18258
mp 417 18259 2918
mp 18111 18248 18260
intro 18261
mp 916 2918 2918
intro 18263
intro 18264
mp 918 2918 18265
intro 18266
dne 18267
mp 916 18262 18268
intro 18269
mp 914 2918 2918
intro 18271
intro 18272
mp 918 2918 18273
intro 18274
dne 18275
mp 914 18270 18276
intro 18277
mp 919 18278 2918
mp 18103 2918 18279
intro 18280
gen 18281
mp 921 18099 18282
intro 18283
dne 18284
intro 18285
intro 18286
intro 18287
gen 18288
gen 18289
gen 18290
gen 18291
mp 1468 18092 18292
intro 18293
= 252 193
imp 18295 89
all 18296
spec 395 127 2918
imp 1923 302
imp 3075 18299
spec 8656 168 8657
spec 18300 127 18301
spec 3251 17 3252
mp 18045 18303 18047
mp 3000 18302 18304
intro 18222
intro 18306
mp 1441 2918 18307
intro 18308
dne 18309
mp 1436 18305 18310
mp 2009 18298 18311
= 127 17
imp 1449 89
imp 18313 18314
imp 18315 89
* 193 127
+ 18317 112
= 18318 569
imp 18319 89
imp 9097 18320
imp 18321 89
* 193 17
+ 18323 5
= 18324 569
imp 18325 89
imp 173 18326
imp 18327 89
imp 1634 5144
imp 5137 18329
spec 214 127 2918
spec 18330 17 18331
= 722 168
imp 18333 89
all 18334
imp 18335 89
* 6 112
+ 18337 17
= 18338 576
+ 58 127
= 18340 576
imp 18341 421
imp 18339 18342
imp 18336 18343
= 619 356
imp 18345 89
all 18346
imp 18347 89
* 168 5
+ 18349 112
= 18350 747
* 168 1
+ 18352 252
= 18353 747
imp 18354 204
imp 18351 18355
imp 18348 18356
all 18357
= 967 618
imp 18359 89
all 18360
imp 18361 89
+ 1699 127
= 18363 780
= 644 780
imp 18365 204
imp 18364 18366
imp 18362 18367
all 18368
all 18369
= 626 1523
= 629 1523
imp 18372 204
imp 18371 18373
imp 624 18374
all 18375
all 18376
all 18377
= 626 942
= 629 942
imp 18380 204
imp 18379 18381
imp 624 18382
all 18383
all 18384
all 18385
all 18386
spec 638 569 2918
spec 18387 1 18388
spec 18378 5 18389
spec 18370 112 18390
spec 18358 17 18391
spec 18344 127 18392
mp 173 18393 2918
mp 18325 18394 2918
mp 18319 18395 2918
mp 10427 18332 18396
= 967 168
imp 18398 89
all 18399
imp 18400 89
* 6 252
+ 18402 127
= 18403 576
+ 58 17
= 18405 576
imp 18406 1634
imp 18404 18407
imp 18401 18408
= 2017 356
imp 18410 89
all 18411
imp 18412 89
+ 18349 252
= 18414 747
+ 18352 112
= 18416 747
imp 18417 204
imp 18415 18418
imp 18413 18419
all 18420
= 2514 618
imp 18422 89
all 18423
imp 18424 89
+ 1699 569
= 18426 780
imp 18427 18366
imp 18425 18428
all 18429
all 18430
spec 18378 112 18389
spec 18431 5 18432
spec 18421 127 18433
spec 18409 17 18434
mp 9097 18435 2918
mp 18319 18436 2918
mp 18325 18437 2918
mp 9093 18397 18438
mp 18313 2918 18439
+ 18317 5
= 18318 18441
= 5113 42
imp 18443 18313
= 4610 13
imp 18445 18154
all 18446
spec 46 112 2918
spec 18447 5 18448
spec 18444 18317 18449
= 18403 1
= 18338 18405
subst 17958 127 17 18439 6604
refl 18324
law 18454
subst 18452 17 127 18453 18455
= 1 18338
subst 18457 18324 569 2918 18455
subst 16852 18324 18441 18456 18458
subst 18451 569 18441 18459 2918
mp 18442 18450 18460
mp 1449 18440 18461
intro 18462
intro 18463
mp 18325 2918 2918
intro 18465
intro 18466
mp 18327 2918 18467
intro 18468
dne 18469
mp 18325 18464 18470
intro 18471
mp 173 2918 2918
intro 18473
intro 18474
mp 18327 2918 18475
intro 18476
dne 18477
mp 173 18472 18478
intro 18479
+ 1306 17
= 18481 576
imp 18482 89
imp 2946 18483
imp 18484 89
subst 18485 252 193 2918 2918
mp 18328 18480 18486
intro 18487
mp 18319 2918 2918
intro 18489
intro 18490
mp 18321 2918 18491
intro 18492
dne 18493
mp 18319 18488 18494
intro 18495
mp 9097 2918 2918
intro 18497
intro 18498
mp 18321 2918 18499
intro 18500
dne 18501
mp 9097 18496 18502
intro 18503
+ 4365 127
= 18505 576
imp 18506 89
imp 14986 18507
imp 18508 89
subst 18509 252 193 2918 2918
mp 18322 18504 18510
mp 18316 2918 18511
intro 18512
gen 18513
mp 18297 18312 18514
intro 18515
dne 18516
intro 18517
intro 18518
gen 18519
gen 18520
gen 18521
gen 18522
gen 18523
gen 18524
mp 1461 18294 18525
intro 18526
= 894 127
imp 18528 89
imp 480 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 302 18537
spec 906 5 2918
spec 18538 1 18539
mp 302 18540 4977
imp 17902 89
imp 17944 89
all 18543
imp 18544 89
spec 18543 1 2918
imp 919 17944
imp 1448 17971
all 18548
imp 17459 17998
all 18550
all 18551
spec 1412 112 2918
spec 18552 17 18553
spec 18549 5 18554
spec 18547 1 18555
mp 898 18556 2918
mp 1408 18546 18557
intro 18558
mp 18545 2918 18559
intro 18560
gen 18561
mp 900 2918 18562
intro 18563
dne 18564
mp 18542 2918 18565
intro 18566
gen 18567
mp 903 18541 18568
intro 18569
dne 18570
mp 1430 2918 18571
intro 18572
= 5 5
imp 191 18574
+ 59 17
= 18576 17
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 186 18581
imp 18582 89
imp 302 18583
imp 18584 89
imp 18575 18585
imp 18586 89
spec 1428 5 2918
intro 4520
mp 18575 2918 18589
mp 302 3575 2918
mp 3571 18591 3602
intro 18592
dne 18593
intro 18594
mp 18584 18590 18595
intro 18596
mp 18587 18588 18597
intro 18598
mp 1430 2918 18599
intro 18600
mp 192 18573 18601
intro 18602
dne 18603
gen 18604
gen 18605
mp 1432 18527 18606
intro 18607
spec 3573 17 3574
spec 8653 17 8658
mp 293 18610 8661
mp 480 18611 17791
mp 550 18609 18612
subst 1395 17 0 2918 11023
mp 18040 18613 18614
intro 18615
dne 18616
intro 18617
mp 1396 2918 18618
mp 480 2918 17791
spec 1399 5 2918
mp 895 18621 17783
intro 18622
mp 1401 18620 18623
intro 18624
intro 18625
mp 1405 18619 18626
intro 18627
intro 18628
gen 18629
gen 18630
gen 18631
gen 18632
mp 1413 18608 18633
intro 18634
imp 1807 1793
imp 18636 89
imp 18637 89
imp 232 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 1831 104
imp 18646 18647
all 18648
all 18649
imp 1392 18650
all 18651
imp 10616 16350
imp 18653 89
imp 18654 89
imp 232 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 10627 104
imp 18663 18664
all 18665
all 18666
ind 1392
spec 10775 5 10776
mp 18663 18669 2918
subst 1450 51 1 10779 18670
intro 18671
intro 18672
gen 18673
gen 18674
mp 18667 18668 18675
= 17 4537
imp 18677 89
imp 15975 18678
imp 18679 89
imp 18680 89
all 18681
imp 10934 10853
imp 18683 89
imp 18684 89
imp 232 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 10927 4367
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18693 18698
imp 850 3298
all 18700
all 18701
imp 18702 1244
imp 18703 89
imp 18704 89
imp 232 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 10754 4402
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18713 18718
all 18719
spec 1316 112 2918
spec 18720 17 18721
spec 18699 5 18722
mp 18646 18723 2918
= 112 17
= 10017 1
subst 1395 17 4365 13413 11023
= 10017 4400
imp 3301 15594
imp 18729 89
imp 18730 89
imp 232 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 3386 15618
imp 18740 89
imp 18741 89
imp 232 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 10983 1450
imp 18750 18751
imp 3991 104
imp 3492 18753
all 18754
spec 18755 5 2918
spec 18752 1 18756
= 112 253
imp 18758 89
imp 18739 18759
mp 18739 2918 2918
intro 18761
intro 18762
mp 18760 2918 18763
intro 18764
dne 18765
mp 18739 18757 18766
mp 10927 18767 13421
refl 253
law 18769
subst 18728 5 1 18768 18770
subst 18726 4365 17 18727 18771
mp 18758 2918 2918
intro 18773
intro 18774
mp 18760 2918 18775
intro 18776
dne 18777
subst 6728 253 17 18772 18778
mp 18725 2918 18779
intro 18780
gen 18781
mp 10931 10992 18782
intro 18783
dne 18784
mp 37 2918 18785
intro 18786
gen 18787
mp 18682 18724 18788
intro 18789
dne 18790
intro 18791
intro 18792
gen 18793
gen 18794
intro 18795
gen 18796
mp 18652 18676 18797
gen 18798
mp 1394 18635 18799
intro 18800
= 5 51
= 17 51
imp 6406 1042
imp 2539 18804
all 6457
= 569 519
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
imp 517 18811
imp 18812 89
= 569 674
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 673 18818
imp 18819 89
imp 18820 104
imp 18813 18821
all 18822
all 18823
all 18824
spec 687 5 2918
spec 18825 1 18826
spec 685 0 18827
spec 18806 17 18828
spec 18805 51 18829
mp 1348 18830 2918
mp 232 18831 2918
intro 18832
mp 1348 2918 2918
intro 18834
intro 18835
mp 1350 2918 18836
intro 18837
dne 18838
mp 1348 18833 18839
intro 18840
mp 1336 2918 2918
intro 18842
intro 18843
mp 1350 2918 18844
intro 18845
dne 18846
mp 1336 18841 18847
intro 18848
mp 1351 2918 2918
intro 18850
intro 18851
mp 1353 2918 18852
intro 18853
dne 18854
mp 1351 18849 18855
intro 18856
mp 232 2918 2918
intro 18858
intro 18859
mp 1353 2918 18860
intro 18861
dne 18862
mp 232 18857 18863
intro 18864
mp 1354 18865 2918
mp 18803 2918 18866
intro 18867
gen 18868
mp 1356 2918 18869
intro 18870
dne 18871
mp 18802 2918 18872
intro 18873
gen 18874
mp 1359 2918 18875
intro 18876
dne 18877
intro 18878
gen 18879
gen 18880
mp 1364 18801 18881
intro 18882
imp 18682 89
= 112 4365
imp 18885 89
imp 10927 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 2684 89
all 18892
= 252 244
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
imp 242 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
all 18903
spec 393 5 2918
spec 18904 1 18905
spec 391 112 18906
= 127 4400
imp 18908 89
imp 10983 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
spec 18912 1 2918
= 127 225
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 223 18920
imp 18921 89
= 569 955
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 954 18927
imp 18928 89
imp 5452 18929
imp 2808 18930
all 18931
all 18932
= 169 2813
imp 18934 89
all 18935
imp 18936 89
+ 2818 17
= 127 18938
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 18937 18943
imp 18944 89
imp 18945 89
imp 18933 18946
imp 18947 89
imp 18948 89
imp 18922 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
spec 10925 17 2918
= 217 2526
imp 18956 89
all 18957
imp 18958 89
+ 2531 51
= 112 18960
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 18959 18965
imp 18966 89
* 256 127
s 18968
= 1262 18969
imp 18970 89
all 18971
imp 18972 89
* 1 18969
+ 18974 1260
= 252 18975
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
imp 18973 18980
imp 18981 89
imp 804 18982
imp 1259 18983
all 18984
all 18985
imp 18986 18892
imp 18987 89
imp 18988 89
imp 18967 18989
imp 18990 89
spec 18952 5 2918
mp 18967 2918 2918
= 722 1017
imp 18994 89
all 18995
imp 18996 89
= 950 2558
imp 18998 89
all 18999
imp 19000 89
+ 2563 948
= 569 19002
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
imp 19001 19007
imp 19008 89
imp 6499 19009
imp 18997 19010
* 256 569
s 19012
= 3285 19013
imp 19014 89
all 19015
imp 19016 89
* 1 19013
+ 19018 3283
= 576 19019
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
imp 19017 19024
imp 19025 89
imp 585 19026
imp 1843 19027
all 19028
spec 19029 5 2918
spec 19011 1 19030
imp 7662 2946
imp 2543 19032
spec 2955 569 2956
spec 19033 846 19034
mp 1259 19035 2918
mp 15668 19036 15689
mp 1774 19031 19037
mp 804 19038 2918
intro 19039
intro 19040
gen 19041
gen 19042
mp 18986 2918 19043
mp 2684 19044 2918
intro 19045
mp 18988 18993 19046
intro 19047
mp 18991 18992 19048
intro 19049
mp 18954 18955 19050
intro 19051
mp 10927 2918 19052
* 1570 17
s 19054
= 1320 19055
imp 19056 89
all 19057
imp 19058 89
* 1 19055
+ 19060 1318
= 112 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 19059 19066
imp 19067 89
= 619 19055
imp 19069 89
all 19070
imp 19071 89
+ 19060 127
= 112 19073
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 19072 19078
imp 19079 89
* 1008 112
s 19081
= 967 19082
imp 19083 89
all 19084
imp 19085 89
* 1 19082
+ 19087 252
= 127 19088
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
imp 19086 19093
imp 19094 89
= 7 19082
imp 19096 89
all 19097
imp 19098 89
+ 19087 5
= 127 19100
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
imp 19099 19105
imp 19106 89
imp 19107 6728
imp 19095 19108
* 1012 127
s 19110
= 169 19111
imp 19112 89
all 19113
imp 19114 89
* 1 19111
+ 19116 17
= 252 19117
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 19115 19122
imp 19123 89
= 7 19111
imp 19125 89
all 19126
imp 19127 89
+ 19116 5
= 252 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19128 19134
imp 19135 89
imp 19136 104
imp 19124 19137
all 19138
spec 6503 618 6517
spec 19139 112 19140
spec 19109 4365 19141
mp 19080 19142 2918
= 967 620
imp 19144 89
all 19145
imp 19146 89
= 2017 846
imp 19148 89
all 19149
imp 19150 89
= 817 19082
imp 19152 89
all 19153
imp 19154 89
+ 19087 815
= 127 19156
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 19155 19161
imp 19162 89
imp 5206 19163
imp 19151 19164
imp 1774 18983
all 19166
spec 19167 127 2918
spec 19165 1 19168
spec 92 618 2918
mp 19147 19169 19170
mp 2684 19171 2918
mp 19068 19143 19172
mp 18885 19053 19173
intro 19174
mp 18888 18915 19175
intro 19176
mp 18914 2918 19177
intro 19178
gen 19179
mp 18893 18907 19180
intro 19181
dne 19182
intro 19183
mp 1243 2918 2918
intro 19185
intro 19186
mp 1245 2918 19187
intro 19188
dne 19189
mp 1243 19184 19190
intro 19191
mp 853 2918 2918
intro 19193
intro 19194
mp 1245 2918 19195
intro 19196
dne 19197
mp 853 19192 19198
intro 19199
mp 1246 2918 2918
intro 19201
intro 19202
mp 1248 2918 19203
intro 19204
dne 19205
mp 1246 19200 19206
intro 19207
mp 1248 2918 18860
intro 19209
dne 19210
mp 232 19208 19211
intro 19212
mp 1249 19213 2918
mp 18891 2918 19214
intro 19215
gen 19216
mp 1251 2918 19217
intro 19218
dne 19219
mp 18884 2918 19220
intro 19221
gen 19222
mp 1254 2918 19223
intro 19224
dne 19225
intro 19226
gen 19227
gen 19228
gen 19229
mp 1317 18883 19230
intro 19231
mp 186 2918 17559
intro 19233
dne 19234
intro 19235
gen 19236
gen 19237
mp 1231 19232 19238
intro 19239
= 722 846
imp 19241 89
all 19242
imp 19243 89
imp 19244 1210
all 19245
all 19246
all 19247
imp 19248 89
imp 1089 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 1223 19257
all 19258
= 722 0
imp 19260 89
all 19261
imp 19262 89
imp 7533 963
all 19264
all 19265
imp 19266 10251
imp 19267 89
imp 19268 89
imp 232 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
= 915 1523
imp 19278 89
imp 914 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
imp 550 19284
imp 19285 89
imp 910 19286
imp 19287 89
* 943 252
+ 17 19289
= 7592 19290
imp 19291 89
imp 7591 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 7587 19297
imp 19298 89
imp 7583 19299
imp 19300 89
imp 19301 1054
imp 19302 89
imp 19303 89
imp 19288 19304
imp 19305 89
imp 19306 89
imp 19277 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 1109 19318
imp 526 19319
imp 19263 19320
all 19321
all 19322
all 19323
imp 19324 89
imp 1348 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
ind 1223
* 168 0
s 19335
= 7 19336
imp 19337 89
all 19338
imp 19339 89
* 1 19336
+ 19341 5
= 0 19342
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 19340 19347
imp 19348 89
imp 19349 251
imp 236 19350
all 19351
all 19352
imp 19353 89
imp 1348 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 740 19350
all 19363
all 19364
imp 19365 89
imp 736 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
all 19374
= 0 749
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 746 19380
imp 19381 89
imp 19382 251
imp 740 19383
all 19384
all 19385
imp 19386 89
imp 736 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
all 19395
all 19396
spec 772 0 2918
spec 19397 0 19398
spec 19375 0 19399
spec 19362 1 19400
imp 19263 1210
all 19402
all 19403
all 19404
imp 19405 89
imp 1089 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
= 17 5321
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 5320 19419
imp 19420 89
imp 1109 2663
imp 526 19422
imp 19263 19423
all 19424
all 19425
all 19426
imp 19427 89
imp 19421 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
= 112 1082
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 1081 19441
imp 19442 89
= 569 1102
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 1100 19448
imp 19449 89
imp 19450 1208
imp 18813 19451
imp 19263 19452
all 19453
all 19454
all 19455
imp 19456 89
imp 19443 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
spec 19434 5 2918
spec 19460 1 2918
= 722 112
imp 19465 89
all 19466
imp 19467 89
spec 181 17 2918
= 619 0
imp 19470 89
all 19471
imp 19472 89
imp 97 1923
imp 19473 19474
= 967 17
imp 19476 89
all 19477
imp 19478 89
imp 108 14986
imp 19479 19480
all 19481
spec 125 168 2918
spec 19482 0 19483
spec 19475 17 19484
mp 19263 19485 2918
mp 18045 19486 18047
mp 19468 19469 19487
intro 19488
dne 19489
intro 19490
intro 19491
intro 19492
gen 19493
gen 19494
gen 19495
mp 19324 18834 19496
intro 19497
mp 19327 19464 19498
intro 19499
mp 19462 19463 19500
intro 19501
intro 19502
mp 19353 2918 2918
intro 19504
intro 19505
mp 19355 2918 19506
intro 19507
dne 19508
mp 19353 19503 19509
intro 19510
mp 19355 2918 18836
intro 19512
dne 19513
mp 1348 19511 19514
intro 19515
mp 19356 19516 2918
mp 19436 2918 19517
intro 19518
gen 19519
mp 19358 2918 19520
intro 19521
dne 19522
mp 19414 2918 19523
intro 19524
gen 19525
mp 19361 19401 19526
intro 19527
dne 19528
mp 19333 19334 19529
= 722 1011
imp 19531 89
all 19532
imp 19533 89
imp 19534 19423
all 19535
all 19536
all 19537
imp 19538 89
imp 19421 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 1109 5435
imp 526 19548
imp 18997 19549
all 19550
all 19551
all 19552
imp 19553 89
imp 5579 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
s 16027
= 7 19563
imp 19564 89
all 19565
imp 19566 89
* 1 19563
+ 19568 5
= 112 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 19567 19574
imp 19575 89
imp 19576 89
all 19577
spec 391 17 18906
= 2514 219
imp 19580 89
all 19581
imp 19582 89
+ 224 576
= 17 19584
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 19583 19589
imp 19590 89
= 722 968
imp 19592 89
all 19593
imp 19594 89
imp 19595 5674
all 19596
all 19597
all 19598
imp 19599 89
imp 19591 19600
imp 19601 89
imp 19602 89
all 19603
imp 19604 89
imp 19605 89
all 19606
imp 19607 89
imp 19318 89
all 19609
imp 1208 89
all 19611
imp 19612 89
imp 1007 2649
imp 19614 89
imp 19615 89
imp 2610 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
all 19630
spec 1076 569 2918
spec 19631 252 19632
spec 19613 1 19633
= 2405 219
imp 19635 89
all 19636
imp 19637 89
+ 224 747
= 17 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19638 19644
imp 19645 89
= 722 1524
imp 19647 89
all 19648
imp 19649 89
imp 19650 5877
all 19651
all 19652
all 19653
imp 19654 89
imp 19646 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 1843 757
all 19664
all 19665
imp 19666 89
imp 1903 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 789 251
imp 1528 19675
all 19676
all 19677
imp 19678 89
imp 14721 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
* 168 780
s 19688
= 7 19689
imp 19690 89
all 19691
imp 19692 89
* 1 19689
+ 19694 5
= 1523 19695
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 19693 19700
imp 19701 89
imp 19702 251
imp 740 19703
all 19704
all 19705
imp 19706 89
imp 736 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
all 19715
= 942 749
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 746 19721
imp 19722 89
imp 19723 251
imp 740 19724
all 19725
all 19726
imp 19727 89
imp 736 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
all 19736
all 19737
spec 772 112 2918
spec 19738 17 19739
spec 19716 618 19740
spec 19687 1 19741
= 5258 219
imp 19743 89
all 19744
imp 19745 89
+ 224 780
= 17 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19746 19752
imp 19753 89
= 722 943
imp 19755 89
all 19756
imp 19757 89
imp 19758 6073
all 19759
all 19760
all 19761
imp 19762 89
imp 19754 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
= 5488 219
imp 19772 89
all 19773
imp 19774 89
+ 224 1523
= 17 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19775 19781
imp 19782 89
= 722 1164
imp 19784 89
all 19785
imp 19786 89
= 915 2572
imp 19788 89
imp 914 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 550 19794
imp 19795 89
imp 910 19796
imp 19797 89
imp 19798 6235
imp 19799 89
imp 19800 89
imp 6208 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 1109 19812
imp 526 19813
imp 19787 19814
all 19815
all 19816
all 19817
imp 19818 89
imp 19783 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
= 112 19747
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
imp 19746 19832
imp 19833 89
imp 19450 6071
imp 18813 19835
imp 19758 19836
all 19837
all 19838
all 19839
imp 19840 89
imp 19834 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
spec 19825 5 2918
spec 19844 1 2918
s 10642
= 2405 19849
imp 19850 89
all 19851
imp 19852 89
* 1 19849
+ 19854 747
= 569 19855
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
imp 19853 19860
imp 19861 89
s 11661
= 7 19863
imp 19864 89
all 19865
imp 19866 89
* 1 19863
+ 19868 5
= 576 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19867 19874
imp 19875 89
imp 19876 6406
imp 15874 19877
spec 19665 0 2918
spec 19878 576 19879
spec 293 569 2918
mp 2064 19880 19881
mp 19862 19882 2918
mp 19646 2918 19883
= 17 780
imp 19885 89
* 618 780
s 19887
= 7 19888
imp 19889 89
all 19890
imp 19891 89
* 1 19888
+ 19893 5
= 1523 19894
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
imp 19892 19899
imp 19900 89
imp 19901 89
all 19902
* 168 1523
s 19904
= 7 19905
imp 19906 89
all 19907
imp 19908 89
* 1 19905
+ 19910 5
= 942 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
imp 19909 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
= 1163 244
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 242 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
all 19931
spec 393 747 2918
spec 19932 576 19933
spec 19921 17 19934
imp 5988 3298
all 19936
all 19937
imp 19938 6008
imp 19939 89
imp 19940 89
imp 232 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
* 2573 569
+ 17 19950
= 6041 19951
imp 19952 89
imp 6040 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 6036 19958
imp 19959 89
imp 6032 19960
imp 19961 89
imp 7568 6728
= 127 252
imp 5137 19964
imp 19965 89
imp 19963 19966
imp 19967 89
imp 19968 89
imp 19962 19969
imp 19970 89
imp 19971 89
imp 6030 19972
imp 19973 89
imp 19974 89
imp 19949 19975
imp 19976 89
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
* 1570 1523
s 19987
= 7 19988
imp 19989 89
all 19990
imp 19991 89
* 1 19988
+ 19993 5
= 942 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19992 19999
imp 20000 89
imp 20001 89
all 20002
* 168 942
s 20004
= 7 20005
imp 20006 89
all 20007
imp 20008 89
* 1 20005
+ 20010 5
= 1163 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 20009 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
= 1170 244
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 242 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
all 20031
spec 393 780 2918
spec 20032 747 20033
spec 20021 356 20034
imp 6177 3383
all 20036
all 20037
imp 20038 6197
imp 20039 89
imp 20040 89
imp 232 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
* 5348 576
+ 17 20050
= 6219 20051
imp 20052 89
imp 6218 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 6214 20058
imp 20059 89
imp 6210 20060
imp 20061 89
imp 7917 5144
= 252 569
imp 7609 20064
imp 20065 89
imp 20063 20066
imp 20067 89
imp 20068 89
imp 20062 20069
imp 20070 89
imp 20071 89
imp 19798 20072
imp 20073 89
imp 20074 89
imp 20049 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
= 5 112
v n23
s 20088
= 169 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 1275
all 20094
all 20095
s 5984
* 20097 5
s 20098
= 967 20099
imp 20100 89
all 20101
imp 20102 89
* 1 20099
+ 20104 252
= 17 20105
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 20103 20110
imp 20111 89
imp 20112 89
imp 20096 20113
imp 20114 89
imp 20115 89
imp 232 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
= 915 5347
imp 20125 89
imp 914 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
imp 550 20131
imp 20132 89
imp 910 20133
imp 20134 89
= 5796 0
imp 20136 191
= 289 5992
imp 20138 89
all 20139
imp 20140 89
= 7 6181
imp 20142 89
all 20143
imp 20144 89
+ 5993 1
* 5585 127
+ 17 20147
= 20146 20148
imp 20149 89
imp 20145 20150
imp 20151 89
imp 20152 89
all 20153
imp 20154 89
imp 20141 20155
imp 20156 89
imp 20137 20157
imp 20158 89
= 569 1
imp 914 20160
= 569 112
imp 692 20162
imp 20163 89
imp 20161 20164
imp 20165 89
imp 20166 89
imp 20159 20167
imp 20168 89
imp 20169 89
imp 20135 20170
imp 20171 89
imp 20172 89
imp 20124 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20093 3298
all 20185
all 20186
imp 20187 20113
imp 20188 89
imp 20189 89
imp 232 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
* 5585 569
+ 17 20199
= 20146 20200
imp 20201 89
imp 20145 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20141 20207
imp 20208 89
imp 20137 20209
imp 20210 89
imp 7568 1042
= 112 252
imp 5137 20213
imp 20214 89
imp 20212 20215
imp 20216 89
imp 20217 89
imp 20211 20218
imp 20219 89
imp 20220 89
imp 20135 20221
imp 20222 89
imp 20223 89
imp 20198 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
* 620 1523
s 20236
= 169 20237
imp 20238 89
all 20239
imp 20240 89
* 1 20237
+ 20242 17
= 942 20243
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 20241 20248
imp 20249 89
= 967 1163
imp 20251 89
all 20252
imp 20253 89
= 2017 1170
imp 20255 89
all 20256
imp 20257 89
* 846 942
s 20259
= 722 20260
imp 20261 89
all 20262
imp 20263 89
* 1 20260
+ 20265 112
= 1163 20266
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 20264 20271
imp 20272 89
* 1008 942
s 20274
= 7 20275
imp 20276 89
all 20277
imp 20278 89
* 1 20275
+ 20280 5
= 1163 20281
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 20279 20286
imp 20287 89
imp 20288 20235
imp 20273 20289
imp 20258 20290
= 2514 1119
imp 20292 89
all 20293
imp 20294 89
* 1011 1163
s 20296
= 169 20297
imp 20298 89
all 20299
imp 20300 89
* 1 20297
+ 20302 17
= 1170 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20301 20308
imp 20309 89
* 1012 1163
s 20311
= 7 20312
imp 20313 89
all 20314
imp 20315 89
* 1 20312
+ 20317 5
= 1170 20318
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 20316 20323
imp 20324 89
v n24
s 20326
= 169 20327
imp 20328 89
all 20329
imp 20330 89
imp 20331 963
all 20332
all 20333
s 6173
* 20335 5
s 20336
= 967 20337
imp 20338 89
all 20339
imp 20340 89
* 1 20337
+ 20342 252
= 17 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20341 20348
imp 20349 89
imp 20350 89
imp 20334 20351
imp 20352 89
imp 20353 89
imp 232 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
= 915 5584
imp 20363 89
imp 914 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 550 20369
imp 20370 89
imp 910 20371
imp 20372 89
= 5992 0
imp 20374 191
= 289 6181
imp 20376 89
all 20377
imp 20378 89
= 7 20097
imp 20380 89
all 20381
imp 20382 89
+ 6182 1
* 5788 252
+ 17 20385
= 20384 20386
imp 20387 89
imp 20383 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20379 20393
imp 20394 89
imp 20375 20395
imp 20396 89
imp 20397 1054
imp 20398 89
imp 20399 89
imp 20373 20400
imp 20401 89
imp 20402 89
imp 20362 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20325 20414
imp 20310 20415
imp 20295 20416
all 20417
= 722 2581
imp 20419 89
all 20420
imp 20421 89
* 356 1170
s 20423
= 169 20424
imp 20425 89
all 20426
imp 20427 89
* 1 20424
+ 20429 17
= 1119 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20428 20435
imp 20436 89
* 1094 1170
s 20438
= 7 20439
imp 20440 89
all 20441
imp 20442 89
* 1 20439
+ 20444 5
= 1119 20445
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 20443 20450
imp 20451 89
v n25
s 20453
= 169 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 963
all 20459
all 20460
s 20089
* 20462 5
s 20463
= 967 20464
imp 20465 89
all 20466
imp 20467 89
* 1 20464
+ 20469 252
= 17 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20468 20475
imp 20476 89
imp 20477 89
imp 20461 20478
imp 20479 89
imp 20480 89
imp 232 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
= 915 5787
imp 20490 89
imp 914 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 550 20496
imp 20497 89
imp 910 20498
imp 20499 89
= 6181 0
imp 20501 191
= 289 20097
imp 20503 89
all 20504
imp 20505 89
= 7 20335
imp 20507 89
all 20508
imp 20509 89
+ 20098 1
* 5984 252
+ 17 20512
= 20511 20513
imp 20514 89
imp 20510 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20506 20520
imp 20521 89
imp 20502 20522
imp 20523 89
imp 20524 1054
imp 20525 89
imp 20526 89
imp 20500 20527
imp 20528 89
imp 20529 89
imp 20489 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20452 20541
imp 20437 20542
imp 20422 20543
all 20544
all 20545
spec 20546 127 2918
spec 20418 5 20547
spec 20291 1 20548
mp 20254 20549 2918
mp 20250 20550 2918
mp 20001 20551 2918
subst 20235 1 17 2918 20552
subst 20184 5 112 2918 20553
intro 20554
= 722 7095
imp 20556 89
all 20557
imp 20558 89
+ 7100 112
= 576 20560
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 20559 20565
imp 20566 89
* 1008 576
s 20568
= 169 20569
imp 20570 89
all 20571
imp 20572 89
* 1 20569
+ 20574 17
= 747 20575
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 20573 20580
imp 20581 89
= 7 20569
imp 20583 89
all 20584
imp 20585 89
+ 20574 5
= 747 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 20586 20592
imp 20593 89
imp 20594 104
imp 20582 20595
* 1012 747
s 20597
= 169 20598
imp 20599 89
all 20600
imp 20601 89
* 1 20598
+ 20603 17
= 780 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20602 20609
imp 20610 89
= 7 20598
imp 20612 89
all 20613
imp 20614 89
+ 20603 5
= 780 20616
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
imp 20615 20621
imp 20622 89
imp 20623 104
imp 20611 20624
all 20625
* 356 780
s 20627
= 169 20628
imp 20629 89
all 20630
imp 20631 89
* 1 20628
+ 20633 17
= 1523 20634
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
imp 20632 20639
imp 20640 89
= 7 20628
imp 20642 89
all 20643
imp 20644 89
+ 20633 5
= 1523 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20645 20651
imp 20652 89
imp 20653 104
imp 20641 20654
all 20655
all 20656
= 942 519
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
imp 517 20662
imp 20663 89
= 942 674
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
imp 673 20669
imp 20670 89
imp 20671 104
imp 20664 20672
all 20673
all 20674
all 20675
spec 687 569 2918
spec 20676 252 20677
spec 20657 618 20678
spec 20626 1 20679
spec 20596 17 20680
= 3008 1164
imp 20682 89
all 20683
imp 20684 89
= 14792 1171
imp 20686 89
all 20687
imp 20688 89
imp 20288 20594
imp 20689 20690
* 168 1163
s 20692
= 7 20693
imp 20694 89
all 20695
imp 20696 89
* 1 20693
+ 20698 5
= 1170 20699
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 20697 20704
imp 20705 89
imp 20706 789
imp 7444 20707
all 20708
spec 20709 618 2918
spec 20691 1 20710
= 14792 6
imp 20712 89
all 20713
imp 20714 89
imp 2130 20715
spec 175 618 2918
spec 20716 942 20717
mp 20254 20718 2918
mp 20685 20711 20719
mp 20001 20720 2918
mp 7108 20681 20721
mp 20567 20722 2918
mp 1414 20555 20723
intro 20724
= 619 7080
imp 20726 89
all 20727
imp 20728 89
+ 7085 127
= 576 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
s 11005
= 722 20738
imp 20739 89
all 20740
imp 20741 89
* 1 20738
+ 20743 112
= 747 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20742 20749
imp 20750 89
= 7 20738
imp 20752 89
all 20753
imp 20754 89
+ 20743 5
= 747 20756
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 20755 20761
imp 20762 89
imp 20763 1450
imp 20751 20764
* 1011 747
s 20766
= 169 20767
imp 20768 89
all 20769
imp 20770 89
* 1 20767
+ 20772 17
= 780 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 20771 20778
imp 20779 89
= 7 20767
imp 20781 89
all 20782
imp 20783 89
+ 20772 5
= 780 20785
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 20784 20790
imp 20791 89
imp 20792 104
imp 20780 20793
all 20794
spec 20657 127 20678
spec 20795 5 20796
spec 20765 112 20797
= 967 1164
imp 20799 89
all 20800
imp 20801 89
= 2017 1171
imp 20803 89
all 20804
imp 20805 89
= 7 20260
imp 20807 89
all 20808
imp 20809 89
+ 20265 5
= 1163 20811
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 20810 20816
imp 20817 89
imp 20818 20763
imp 20806 20819
spec 20709 127 2918
spec 20820 5 20821
+ 1163 1
= 20823 1164
imp 20824 89
all 20825
imp 20826 89
+ 1170 1
= 20828 5
imp 20829 89
all 20830
imp 20831 89
imp 20832 2130
imp 20258 20833
imp 108 2518
imp 8893 20835
all 20836
spec 125 618 2918
spec 20837 942 20838
spec 20834 943 20839
mp 20254 20840 2918
spec 102 942 2918
mp 20827 20841 20842
mp 20802 20822 20843
mp 20250 20844 2918
mp 7093 20798 20845
mp 20737 20846 2918
mp 20087 20725 20847
mp 20086 2918 20848
intro 20849
gen 20850
mp 20003 20035 20851
intro 20852
dne 20853
mp 19986 2918 20854
intro 20855
gen 20856
mp 19903 19935 20857
intro 20858
dne 20859
intro 20860
imp 18155 1923
imp 692 20862
spec 210 17 2918
spec 20863 780 20864
imp 9097 692
spec 325 17 2918
spec 20866 780 20867
mp 19650 20868 2918
mp 10404 20865 20869
mp 19886 20870 2918
mp 5583 20861 20871
mp 5875 2918 20872
intro 20873
= 5 569
imp 5988 1275
all 20876
all 20877
imp 20878 6008
imp 20879 89
imp 20880 89
imp 232 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
* 2573 127
+ 17 20890
= 6041 20891
imp 20892 89
imp 6040 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 6036 20898
imp 20899 89
imp 6032 20900
imp 20901 89
imp 20902 6735
imp 20903 89
imp 20904 89
imp 6030 20905
imp 20906 89
imp 20907 89
imp 20889 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
subst 1414 5 569 2918 4520
imp 5988 4062
all 20921
all 20922
imp 20923 6008
imp 20924 89
imp 20925 89
imp 232 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
* 2573 942
+ 17 20935
= 6041 20936
imp 20937 89
imp 6040 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 6036 20943
imp 20944 89
imp 6032 20945
imp 20946 89
= 7 942
imp 20948 89
all 20949
imp 20950 89
imp 20951 1042
+ 942 1
= 20953 5
imp 20954 89
all 20955
imp 20956 89
= 112 1523
imp 20957 20958
imp 20959 89
imp 20952 20960
imp 20961 89
imp 20962 89
imp 20947 20963
imp 20964 89
imp 20965 89
imp 6030 20966
imp 20967 89
imp 20968 89
imp 20934 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
subst 3599 1 252 2918 3601
subst 20980 252 1 20981 2918
subst 20919 569 5 20920 20982
intro 20983
* 2234 127
s 20985
= 2017 20986
imp 20987 89
all 20988
imp 20989 89
* 1 20986
+ 20991 569
= 252 20992
imp 20993 89
all 20994
imp 20995 89
imp 20996 89
imp 20990 20997
imp 20998 89
= 7 20986
imp 21000 89
all 21001
imp 21002 89
+ 20991 5
= 252 21004
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 21003 21009
imp 21010 89
* 1160 252
s 21012
= 169 21013
imp 21014 89
all 21015
imp 21016 89
* 1 21013
+ 21018 17
= 569 21019
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 21017 21024
imp 21025 89
= 7 21013
imp 21027 89
all 21028
imp 21029 89
+ 21018 5
= 569 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21030 21036
imp 21037 89
imp 21038 104
imp 21026 21039
* 1165 569
s 21041
= 169 21042
imp 21043 89
all 21044
imp 21045 89
* 1 21042
+ 21047 17
= 576 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 21046 21053
imp 21054 89
= 7 21042
imp 21056 89
all 21057
imp 21058 89
+ 21047 5
= 576 21060
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 21059 21065
imp 21066 89
imp 21067 104
imp 21055 21068
all 21069
= 7 7114
imp 21071 89
all 21072
imp 21073 89
+ 7119 5
= 747 21075
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 21074 21080
imp 21081 89
imp 21082 104
imp 7127 21083
all 21084
all 21085
= 780 519
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
imp 517 21091
imp 21092 89
= 780 674
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 673 21098
imp 21099 89
imp 21100 104
imp 21093 21101
all 21102
all 21103
all 21104
spec 687 127 2918
spec 21105 112 21106
spec 21086 968 21107
spec 21070 1 21108
spec 21040 252 21109
s 6
* 21111 252
s 21112
= 169 21113
imp 21114 89
all 21115
imp 21116 89
* 1 21113
+ 21118 17
= 569 21119
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 21117 21124
imp 21125 89
subst 21126 17 780 2918 2918
mp 21011 21110 21127
mp 20999 21128 2918
mp 17958 20984 21129
intro 21130
* 1524 127
s 21132
= 2514 21133
imp 21134 89
all 21135
imp 21136 89
* 1 21133
+ 21138 576
= 252 21139
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
imp 21137 21144
imp 21145 89
= 169 21133
imp 21147 89
all 21148
imp 21149 89
+ 21138 17
= 252 21151
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 21150 21156
imp 21157 89
s 19289
= 722 21159
imp 21160 89
all 21161
imp 21162 89
* 1 21159
+ 21164 112
= 569 21165
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 21163 21170
imp 21171 89
= 7 21159
imp 21173 89
all 21174
imp 21175 89
+ 21164 5
= 569 21177
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
imp 21176 21182
imp 21183 89
imp 21184 1450
imp 21172 21185
* 1164 569
s 21187
= 169 21188
imp 21189 89
all 21190
imp 21191 89
* 1 21188
+ 21193 17
= 576 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21192 21199
imp 21200 89
= 7 21188
imp 21202 89
all 21203
imp 21204 89
+ 21193 5
= 576 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 21205 21211
imp 21212 89
imp 21213 104
imp 21201 21214
all 21215
spec 21086 780 21107
spec 21216 5 21217
spec 21186 569 21218
s 18402
= 722 21220
imp 21221 89
all 21222
imp 21223 89
* 1 21220
+ 21225 112
= 569 21226
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 21224 21231
imp 21232 89
subst 21233 17 780 2918 2918
mp 21158 21219 21234
s 16923
= 2514 21236
imp 21237 89
all 21238
imp 21239 89
* 1 21236
+ 21241 576
= 780 21242
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 21240 21247
imp 21248 89
= 5488 1524
imp 21250 89
all 21251
imp 21252 89
= 5718 943
imp 21254 89
all 21255
imp 21256 89
s 17201
= 7 21258
imp 21259 89
all 21260
imp 21261 89
* 1 21258
+ 21263 5
= 1523 21264
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
imp 21262 21269
imp 21270 89
imp 21271 21184
imp 21257 21272
imp 19918 585
imp 14818 21274
all 21275
spec 21276 780 2918
spec 21273 569 21277
spec 92 968 2918
mp 21253 21278 21279
mp 21249 21280 2918
mp 21146 21235 21281
mp 20875 21131 21282
mp 5875 2918 21283
intro 21284
mp 19886 20874 21285
intro 21286
dne 21287
intro 21288
intro 21289
intro 21290
gen 21291
gen 21292
gen 21293
mp 19654 19884 21294
intro 21295
mp 19657 19848 21296
intro 21297
mp 19846 19847 21298
intro 21299
intro 21300
mp 19666 2918 2918
intro 21302
intro 21303
mp 19668 2918 21304
intro 21305
dne 21306
mp 19666 21301 21307
intro 21308
mp 1903 2918 2918
intro 21310
intro 21311
mp 19668 2918 21312
intro 21313
dne 21314
mp 1903 21309 21315
intro 21316
mp 19669 21317 2918
mp 19827 2918 21318
intro 21319
gen 21320
mp 19671 2918 21321
intro 21322
dne 21323
mp 19771 2918 21324
intro 21325
gen 21326
mp 19674 19742 21327
intro 21328
dne 21329
mp 19663 2918 21330
intro 21331
gen 21332
mp 19610 19634 21333
intro 21334
dne 21335
mp 19608 2918 21336
intro 21337
gen 21338
mp 19578 19579 21339
intro 21340
dne 21341
intro 21342
mp 1214 2918 2918
intro 21344
intro 21345
mp 1216 2918 21346
intro 21347
dne 21348
mp 1214 21343 21349
intro 21350
mp 1089 2918 2918
intro 21352
intro 21353
mp 1216 2918 21354
intro 21355
dne 21356
mp 1089 21351 21357
intro 21358
mp 1217 21359 2918
mp 19562 2918 21360
intro 21361
gen 21362
mp 1219 2918 21363
intro 21364
dne 21365
mp 19547 2918 21366
intro 21367
gen 21368
mp 1222 2918 21369
intro 21370
dne 21371
intro 21372
gen 21373
mp 19259 19530 21374
gen 21375
gen 21376
gen 21377
mp 1227 19240 21378
intro 21379
imp 10835 1333
all 21381
all 21382
imp 21383 10853
imp 21384 89
imp 21385 89
imp 232 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
all 21395
spec 892 1 2918
spec 891 168 21397
= 967 14822
imp 21399 89
all 21400
imp 21401 89
+ 14827 252
= 17 21403
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
imp 21402 21408
imp 21409 89
imp 21410 89
imp 16645 21411
imp 21412 89
imp 21413 89
imp 232 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 17129 191
+ 1532 1
+ 17 16862
= 21424 21425
imp 21426 89
imp 17138 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 17134 21432
imp 21433 89
imp 21423 21434
imp 21435 89
imp 21436 20218
imp 21437 89
imp 21438 89
imp 17985 21439
imp 21440 89
imp 21441 89
imp 21422 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
all 21454
imp 21455 89
imp 298 18534
imp 21457 89
imp 932 21458
imp 21459 89
imp 21460 89
all 21461
= 894 252
imp 21463 89
imp 480 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
imp 298 21469
imp 21470 89
imp 932 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
spec 940 17 2918
spec 21476 1 21477
imp 16677 2205
imp 21479 89
imp 21480 89
imp 232 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
+ 17 16903
= 2239 21490
imp 21491 89
imp 2238 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 2233 21497
imp 21498 89
imp 2229 21499
imp 21500 89
imp 7917 1042
= 112 569
imp 7609 21503
imp 21504 89
imp 21502 21505
imp 21506 89
imp 21507 89
imp 21501 21508
imp 21509 89
imp 21510 89
imp 2227 21511
imp 21512 89
imp 21513 89
imp 21489 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 1595 89
all 21529
= 894 16922
imp 21531 89
imp 480 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
imp 298 21537
imp 21538 89
imp 932 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
+ 1 16027
spec 940 21545 2918
spec 21544 857 21546
= 967 7448
imp 21548 89
all 21549
imp 21550 89
+ 7453 252
= 17 21552
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
imp 21551 21557
imp 21558 89
imp 21559 89
imp 17294 21560
imp 21561 89
imp 21562 89
imp 232 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
= 915 780
imp 21572 89
imp 914 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 550 21578
imp 21579 89
imp 910 21580
imp 21581 89
+ 17 16923
= 7496 21583
imp 21584 89
imp 7494 21585
imp 21586 89
imp 21587 89
all 21588
imp 21589 89
imp 7490 21590
imp 21591 89
imp 7486 21592
imp 21593 89
imp 7987 1042
= 112 576
imp 7662 21596
imp 21597 89
imp 21595 21598
imp 21599 89
imp 21600 89
imp 21594 21601
imp 21602 89
imp 21603 89
imp 21582 21604
imp 21605 89
imp 21606 89
imp 21571 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 914 89
imp 7917 20160
imp 7609 16851
imp 21624 89
imp 21623 21625
imp 21626 89
imp 21627 89
imp 21501 21628
imp 21629 89
imp 21630 89
imp 2227 21631
imp 21632 89
imp 21633 89
imp 21489 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
spec 21619 112 2918
= 7570 576
imp 21647 89
imp 7568 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 2009 21653
imp 21654 89
imp 7564 21655
imp 21656 89
imp 7568 5144
= 252 252
imp 5137 21659
imp 21660 89
imp 21658 21661
imp 21662 89
imp 21663 89
imp 21436 21664
imp 21665 89
imp 21666 89
imp 21657 21667
imp 21668 89
imp 21669 89
imp 17278 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
spec 21643 17 2918
= 2017 971
imp 21680 89
all 21681
imp 21682 89
+ 976 569
= 17 21684
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
imp 21683 21689
imp 21690 89
imp 21691 89
imp 966 21692
imp 21693 89
imp 21694 89
imp 232 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
= 1024 16922
imp 21704 89
imp 1022 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 1016 21710
imp 21711 89
imp 1010 21712
imp 21713 89
imp 1041 6728
imp 1048 6601
imp 21716 89
imp 21715 21717
imp 21718 89
imp 21719 89
imp 21714 21720
imp 21721 89
imp 21722 89
imp 2058 21723
imp 21724 89
imp 21725 89
imp 21703 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
spec 21676 5 2918
imp 914 1042
= 112 112
imp 692 21734
imp 21735 89
imp 21733 21736
imp 21737 89
imp 21738 89
imp 1595 21739
imp 21740 89
imp 21741 89
imp 1569 21742
imp 21743 89
imp 21744 89
imp 1558 21745
imp 21746 89
spec 21729 1 2918
mp 1558 2918 2918
mp 1569 2918 2918
mp 1595 2918 2918
dne 18272
intro 21752
mp 21733 2918 21753
intro 7398
mp 21735 21754 21755
intro 21756
mp 21738 21751 21757
intro 21758
mp 21741 21750 21759
intro 21760
mp 21744 21749 21761
intro 21762
mp 21747 21748 21763
intro 21764
mp 21731 21732 21765
intro 21766
mp 21678 21679 21767
intro 21768
mp 21645 21646 21769
intro 21770
mp 21621 2918 21771
intro 21772
spec 21619 1 2918
imp 7568 1450
= 17 252
imp 5137 21776
imp 21777 89
imp 21775 21778
imp 21779 89
imp 21780 89
imp 21436 21781
imp 21782 89
imp 21783 89
imp 21657 21784
imp 21785 89
imp 21786 89
imp 17278 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
spec 21523 17 2918
imp 1041 104
imp 1048 18249
imp 21798 89
imp 21797 21799
imp 21800 89
imp 21801 89
imp 21714 21802
imp 21803 89
imp 21804 89
imp 2058 21805
imp 21806 89
imp 21807 89
imp 21703 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
spec 21793 5 2918
= 1 1
imp 914 21815
imp 692 1395
imp 21817 89
imp 21816 21818
imp 21819 89
imp 21820 89
imp 1595 21821
imp 21822 89
imp 21823 89
imp 1569 21824
imp 21825 89
imp 21826 89
imp 1558 21827
imp 21828 89
spec 21811 1 2918
intro 3601
mp 21816 2918 21831
spec 181 1 2918
imp 1048 186
imp 568 21834
imp 108 2946
imp 15501 21836
all 21837
spec 125 193 2918
spec 21838 112 21839
spec 21835 1 21840
mp 914 21841 2918
mp 692 21842 2918
mp 180 21833 21843
intro 21844
dne 21845
intro 21846
mp 21817 21832 21847
intro 21848
mp 21820 21751 21849
intro 21850
mp 21823 21750 21851
intro 21852
mp 21826 21749 21853
intro 21854
mp 21829 21830 21855
intro 21856
mp 21813 21814 21857
intro 21858
mp 21795 21796 21859
intro 21860
mp 21525 21774 21861
intro 21862
mp 21621 2918 21863
intro 21864
mp 21622 21773 21865
intro 21866
dne 21867
mp 21621 2918 21868
intro 21869
gen 21870
mp 21530 21547 21871
intro 21872
dne 21873
mp 21528 2918 21874
intro 21875
gen 21876
mp 21462 21478 21877
intro 21878
dne 21879
mp 21456 2918 21880
intro 21881
gen 21882
mp 21396 21398 21883
intro 21884
dne 21885
gen 21886
gen 21887
gen 21888
mp 1077 21380 21889
intro 21890
imp 908 191
imp 914 1509
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 550 21897
imp 21898 89
imp 21892 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 17452 89
all 21905
imp 21906 89
spec 21905 5 2918
imp 919 17931
imp 1448 17957
all 21910
imp 17459 17985
all 21912
all 21913
spec 930 112 2918
spec 21914 17 21915
spec 21911 5 21916
spec 21909 1 21917
mp 898 21918 2918
mp 926 21908 21919
intro 21920
mp 21907 2918 21921
intro 21922
gen 21923
mp 900 2918 21924
intro 21925
dne 21926
mp 21904 2918 21927
intro 21928
gen 21929
mp 903 18541 21930
intro 21931
dne 21932
mp 939 2918 21933
intro 21934
= 0 0
imp 191 21936
+ 1647 1
= 21938 17
imp 21939 89
imp 436 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 302 21945
imp 21946 89
imp 21937 21947
imp 21948 89
spec 937 0 2918
intro 4973
mp 21937 2918 21951
mp 21946 21952 18595
intro 21953
mp 21949 21950 21954
intro 21955
mp 939 2918 21956
intro 21957
mp 192 21935 21958
intro 21959
dne 21960
gen 21961
gen 21962
mp 941 21891 21963
intro 21964
mp 910 2918 18618
spec 920 1 2918
mp 898 21967 2918
intro 21968
intro 21969
mp 923 21966 21970
intro 21971
intro 21972
gen 21973
gen 21974
gen 21975
gen 21976
mp 931 21965 21977
intro 21978
spec 395 1 2918
mp 302 21980 2918
imp 21897 89
all 21982
imp 21983 89
imp 21469 89
all 21985
imp 21986 89
subst 1414 5 193 2918 4520
= 7 168
imp 21989 89
all 21990
imp 21991 89
+ 18352 5
= 21993 127
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
imp 22000 89
all 22001
spec 373 1 2918
spec 372 17 22003
= 7 618
imp 22005 89
all 22006
imp 22007 89
+ 1699 1
= 22009 252
imp 22010 89
imp 22008 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
= 7 620
imp 22020 89
all 22021
imp 22022 89
+ 625 1
= 22024 569
imp 22025 89
imp 22023 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
spec 22032 1 2918
imp 643 21995
imp 22036 89
spec 22014 5 2918
mp 643 2918 2918
mp 21994 22039 2918
intro 22040
mp 22037 22038 22041
intro 22042
mp 22016 22035 22043
intro 22044
mp 22034 2918 22045
intro 22046
gen 22047
mp 21996 2918 22048
intro 22049
dne 22050
intro 22051
mp 21997 2918 2918
intro 22053
intro 22054
mp 21999 2918 22055
intro 22056
dne 22057
mp 21997 22052 22058
intro 22059
mp 21992 2918 2918
intro 22061
intro 22062
mp 21999 2918 22063
intro 22064
dne 22065
mp 21992 22060 22066
intro 22067
mp 22000 22068 2918
mp 22019 2918 22069
intro 22070
gen 22071
mp 22002 22004 22072
intro 22073
dne 22074
subst 21987 193 5 21988 22075
mp 21984 2918 22076
intro 22077
gen 22078
mp 196 21981 22079
intro 22080
dne 22081
intro 22082
gen 22083
gen 22084
mp 907 21979 22085
intro 22086
imp 1255 89
all 22088
imp 22089 89
imp 891 22090
all 22091
imp 1360 89
all 22093
imp 22094 89
ind 891
spec 22093 51 2918
mp 287 22097 14368
intro 22098
mp 22095 22096 22099
imp 1831 89
all 22101
imp 22102 89
spec 22101 13531 2918
* 112 569
s 22105
+ 22106 1
= 22107 1779
imp 22108 89
all 22109
imp 22110 89
+ 1784 22105
= 17 22112
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
imp 22111 22117
imp 22118 89
imp 22119 89
imp 1807 22120
imp 22121 89
imp 22122 89
imp 232 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 1305 22131
s 10030
+ 22133 1
= 22134 859
imp 22135 89
all 22136
imp 22137 89
+ 864 10030
= 17 22139
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 22138 22144
imp 22145 89
imp 22146 89
imp 4139 22147
imp 22148 89
imp 22149 89
imp 232 22150
imp 22151 89
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 2757 22158
all 22159
spec 887 17 2918
spec 22160 5 22161
spec 22132 1 22162
mp 845 22163 2918
mp 884 22104 22164
intro 22165
mp 22103 2918 22166
intro 22167
gen 22168
mp 890 2918 22169
intro 22170
dne 22171
intro 22172
gen 22173
mp 22092 22100 22174
gen 22175
mp 893 22087 22176
intro 22177
s 11381
+ 22179 1
= 22180 1779
imp 22181 89
all 22182
imp 22183 89
+ 1784 11381
= 17 22185
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
imp 22184 22190
imp 22191 89
imp 22192 89
imp 1807 22193
imp 22194 89
imp 22195 89
imp 232 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
all 22202
imp 22203 89
s 11384
+ 22205 1
= 22206 10839
imp 22207 89
all 22208
imp 22209 89
+ 10844 11384
= 17 22211
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 22210 22216
imp 22217 89
imp 22218 89
imp 10934 22219
imp 22220 89
imp 22221 89
imp 232 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 6630 251
imp 10835 22231
all 22232
all 22233
imp 22234 89
imp 22218 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
all 22241
imp 585 251
imp 1843 22243
all 22244
all 22245
imp 22246 89
imp 1903 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
= 780 749
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 746 22260
imp 22261 89
imp 22262 251
imp 740 22263
all 22264
all 22265
imp 22266 89
imp 736 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
all 22275
all 22276
spec 772 5 2918
spec 22277 1 22278
spec 770 356 22279
spec 22255 14157 22280
s 11769
+ 22282 1
= 22283 1847
imp 22284 89
all 22285
imp 22286 89
+ 1852 11769
= 17 22288
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
imp 22287 22293
imp 22294 89
imp 22295 89
imp 10961 22296
imp 22297 89
imp 22298 89
imp 232 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 1528 3383
all 22308
all 22309
s 9607
+ 22311 1
= 22312 1533
imp 22313 89
all 22314
imp 22315 89
+ 1538 9607
= 17 22317
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
imp 22316 22322
imp 22323 89
imp 22324 89
imp 22310 22325
imp 22326 89
imp 22327 89
imp 232 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
= 112 225
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
imp 223 22341
imp 22342 89
= 252 3290
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
imp 3289 22348
imp 22349 89
imp 18900 22350
imp 1843 22351
all 22352
all 22353
= 112 22288
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 22287 22359
imp 22360 89
imp 22361 89
imp 22354 22362
imp 22363 89
imp 22364 89
imp 22343 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
spec 22334 5 2918
spec 22368 1 2918
= 217 6430
imp 22373 89
all 22374
imp 22375 89
+ 6435 51
= 127 22377
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
imp 22376 22382
imp 22383 89
imp 6484 6406
imp 2064 22385
spec 22233 0 2918
spec 22386 51 22387
spec 293 252 2918
mp 3188 22388 22389
mp 22384 22390 2918
mp 232 2918 22391
= 5 576
imp 22393 89
* 256 252
s 22395
= 950 22396
imp 22397 89
all 22398
imp 22399 89
* 1 22396
+ 22401 948
= 569 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 22400 22407
imp 22408 89
+ 256 1
= 22410 1017
imp 22411 89
all 22412
imp 22413 89
+ 1094 1
= 22415 968
imp 22416 89
all 22417
imp 22418 89
* 1094 569
s 22420
= 7 22421
imp 22422 89
all 22423
imp 22424 89
* 1 22421
+ 22426 5
= 576 22427
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
imp 22425 22432
imp 22433 89
imp 22434 1109
imp 22419 22435
imp 756 6630
imp 1528 22437
all 22438
spec 22439 6 2918
spec 22436 9807 22440
= 22415 6
imp 22442 89
all 22443
imp 22444 89
imp 2946 22445
spec 175 6 2918
spec 22446 576 22447
mp 2808 22448 2918
mp 22414 22441 22449
s 10354
= 7 22451
imp 22452 89
all 22453
imp 22454 89
* 1 22451
+ 22456 5
= 576 22457
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
imp 22455 22462
imp 22463 89
= 3285 22421
imp 22465 89
all 22466
imp 22467 89
+ 22426 3283
= 576 22469
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
imp 22468 22474
imp 22475 89
imp 22464 22476
imp 5332 22477
* 256 576
s 22479
= 3370 22480
imp 22481 89
all 22482
imp 22483 89
* 1 22480
+ 22485 3368
= 747 22486
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
imp 22484 22491
imp 22492 89
imp 756 22493
imp 3367 22494
all 22495
spec 22496 5 2918
spec 22478 1 22497
mp 2808 22498 2918
all 22439
imp 947 790
all 22501
all 22502
imp 681 22464
imp 19595 22504
imp 22503 22505
imp 19702 756
imp 14818 22507
all 22508
all 22509
imp 6630 756
imp 1528 22511
imp 22510 22512
all 22513
imp 19918 789
imp 568 22515
all 22516
all 22517
imp 585 789
imp 797 22519
imp 22518 22520
all 22521
all 22522
= 1523 578
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
imp 575 22528
imp 22529 89
imp 20018 22530
imp 568 22531
all 22532
all 22533
= 747 700
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 698 22539
imp 22540 89
imp 22541 19702
imp 797 22542
imp 22534 22543
all 22544
all 22545
all 22546
imp 20706 585
imp 568 22548
all 22549
all 22550
imp 804 19918
imp 797 22552
imp 22551 22553
all 22554
all 22555
all 22556
all 22557
= 1119 782
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 779 22563
imp 22564 89
imp 22565 585
imp 568 22566
all 22567
all 22568
= 1163 578
imp 22570 89
all 22571
imp 22572 89
imp 22573 89
imp 575 22574
imp 22575 89
imp 804 22576
imp 797 22577
imp 22569 22578
all 22579
all 22580
all 22581
all 22582
all 22583
spec 813 252 2918
spec 22584 127 22585
spec 22558 112 22586
spec 22547 17 22587
spec 22523 1011 22588
spec 22514 5 22589
spec 22506 1 22590
mp 22500 22591 2918
mp 10835 22592 2918
mp 251 22593 2918
mp 6630 22499 22594
mp 22409 22450 22595
intro 22596
imp 1451 2946
imp 121 22598
spec 210 5 2918
spec 22599 576 22600
= 722 6
imp 22602 89
all 22603
imp 22604 89
imp 22605 121
spec 325 5 2918
spec 22606 576 22607
mp 10835 22608 2918
mp 5445 22601 22609
mp 22394 22610 2918
mp 2808 22597 22611
mp 962 2918 22612
intro 22613
* 17 1523
s 22615
+ 22616 1
* 21111 127
s 22618
= 22617 22619
imp 22620 89
all 22621
imp 22622 89
* 1 22619
+ 22624 22615
= 252 22625
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
imp 22623 22630
imp 22631 89
subst 1414 5 576 2918 4520
s 17153
= 3285 22634
imp 22635 89
all 22636
imp 22637 89
* 1 22634
+ 22639 3283
= 252 22640
imp 22641 89
all 22642
imp 22643 89
imp 22644 89
imp 22638 22645
imp 22646 89
* 1017 112
s 22648
= 7 22649
imp 22650 89
all 22651
imp 22652 89
* 1 22649
+ 22654 5
= 127 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22653 22660
imp 22661 89
= 2514 22649
imp 22663 89
all 22664
imp 22665 89
+ 22654 576
= 127 22667
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 22666 22672
imp 22673 89
* 968 127
s 22675
= 2405 22676
imp 22677 89
all 22678
imp 22679 89
* 1 22676
+ 22681 747
= 252 22682
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 22680 22687
imp 22688 89
= 7 22676
imp 22690 89
all 22691
imp 22692 89
+ 22681 5
= 252 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 22693 22699
imp 22700 89
imp 22701 16852
imp 22689 22702
s 9123
= 169 22704
imp 22705 89
all 22706
imp 22707 89
* 1 22704
+ 22709 17
= 569 22710
imp 22711 89
all 22712
imp 22713 89
imp 22714 89
imp 22708 22715
imp 22716 89
= 7 22704
imp 22718 89
all 22719
imp 22720 89
+ 22709 5
= 569 22722
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 22721 22727
imp 22728 89
imp 22729 104
imp 22717 22730
all 22731
= 169 22451
imp 22733 89
all 22734
imp 22735 89
+ 22456 17
= 576 22737
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 22736 22742
imp 22743 89
imp 22464 104
imp 22744 22745
all 22746
all 22747
= 747 519
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 517 22753
imp 22754 89
= 747 674
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 673 22760
imp 22761 89
imp 22762 104
imp 22755 22763
all 22764
all 22765
all 22766
spec 687 112 2918
spec 22767 17 22768
spec 22748 576 22769
spec 22732 569 22770
spec 22703 1 22771
* 1017 252
s 22773
= 2514 22774
imp 22775 89
all 22776
imp 22777 89
* 1 22774
+ 22779 576
= 569 22780
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 22778 22785
imp 22786 89
= 2405 1017
imp 22788 89
all 22789
imp 22790 89
= 5258 968
imp 22792 89
all 22793
imp 22794 89
* 968 569
s 22796
= 7 22797
imp 22798 89
all 22799
imp 22800 89
* 1 22797
+ 22802 5
= 576 22803
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 22801 22808
imp 22809 89
imp 22810 22701
imp 22795 22811
spec 22439 576 2918
spec 22812 569 22813
spec 92 1011 2918
mp 22791 22814 22815
mp 22787 22816 2918
mp 22674 22772 22817
= 169 482
imp 22819 89
all 22820
imp 22821 89
* 1 482
+ 22823 17
= 252 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
imp 22822 22829
imp 22830 89
subst 22831 5 576 2918 2918
mp 22662 22818 22832
subst 22647 569 1 22833 2918
subst 22632 576 5 22633 22834
mp 962 2918 22835
intro 22836
mp 22394 22614 22837
intro 22838
dne 22839
intro 22840
intro 22841
gen 22842
gen 22843
mp 10934 2918 22844
mp 22218 22845 2918
intro 22846
mp 22221 22392 22847
intro 22848
mp 22224 22372 22849
intro 22850
mp 22370 22371 22851
intro 22852
intro 22853
mp 22234 2918 2918
intro 22855
intro 22856
mp 22236 2918 22857
intro 22858
dne 22859
mp 22234 22854 22860
intro 22861
mp 22218 2918 2918
intro 22863
intro 22864
mp 22236 2918 22865
intro 22866
dne 22867
mp 22218 22862 22868
intro 22869
mp 22237 22870 2918
mp 22336 2918 22871
intro 22872
gen 22873
mp 22239 2918 22874
intro 22875
dne 22876
mp 22307 2918 22877
intro 22878
gen 22879
mp 22242 22281 22880
intro 22881
dne 22882
intro 22883
mp 736 2918 2918
intro 22885
intro 22886
mp 835 2918 22887
intro 22888
dne 22889
mp 736 22884 22890
intro 22891
mp 833 2918 2918
intro 22893
intro 22894
mp 835 2918 22895
intro 22896
dne 22897
mp 833 22892 22898
intro 22899
mp 836 2918 2918
intro 22901
intro 22902
mp 838 2918 22903
intro 22904
dne 22905
mp 836 22900 22906
intro 22907
mp 838 2918 18860
intro 22909
dne 22910
mp 232 22908 22911
intro 22912
mp 839 22913 2918
mp 22230 2918 22914
intro 22915
gen 22916
mp 841 2918 22917
intro 22918
dne 22919
mp 22204 2918 22920
intro 22921
gen 22922
mp 844 2918 22923
intro 22924
dne 22925
intro 22926
gen 22927
gen 22928
gen 22929
mp 888 22178 22930
intro 22931
imp 21082 89
all 22933
imp 789 89
all 22935
imp 22936 89
= 1523 244
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 242 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
all 22947
spec 393 569 2918
spec 22948 252 22949
spec 22937 5 22950
* 618 747
s 22952
= 7 22953
imp 22954 89
all 22955
imp 22956 89
* 1 22953
+ 22958 5
= 780 22959
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
imp 22957 22964
imp 22965 89
s 11058
= 169 22967
imp 22968 89
all 22969
imp 22970 89
* 1 22967
+ 22972 17
= 576 22973
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
imp 22971 22978
imp 22979 89
= 7 22967
imp 22981 89
all 22982
imp 22983 89
+ 22972 5
= 576 22985
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
imp 22984 22990
imp 22991 89
imp 22992 104
imp 22980 22993
s 11026
= 169 22995
imp 22996 89
all 22997
imp 22998 89
* 1 22995
+ 23000 17
= 747 23001
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
imp 22999 23006
imp 23007 89
= 7 22995
imp 23009 89
all 23010
imp 23011 89
+ 23000 5
= 747 23013
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
imp 23012 23018
imp 23019 89
imp 23020 104
imp 23008 23021
all 23022
* 356 747
s 23024
= 169 23025
imp 23026 89
all 23027
imp 23028 89
* 1 23025
+ 23030 17
= 780 23031
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
imp 23029 23036
imp 23037 89
= 7 23025
imp 23039 89
all 23040
imp 23041 89
+ 23030 5
= 780 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
imp 23042 23048
imp 23049 89
imp 23050 104
imp 23038 23051
all 23052
all 23053
= 1523 519
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 517 23059
imp 23060 89
= 1523 674
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
imp 673 23066
imp 23067 89
imp 23068 104
imp 23061 23069
all 23070
all 23071
all 23072
spec 687 252 2918
spec 23073 127 23074
spec 23054 17 23075
spec 23023 1 23076
spec 22994 5 23077
= 722 127
imp 23079 89
all 23080
imp 23081 89
= 619 252
imp 23083 89
all 23084
imp 23085 89
imp 22966 22992
imp 23086 23087
imp 740 22507
all 23089
spec 23090 17 2918
spec 23088 1 23091
mp 23082 23092 2918
mp 21082 23093 2918
mp 6499 23078 23094
mp 2556 23095 2918
subst 22966 1 5 23096 2918
mp 7127 2918 23097
intro 23098
gen 23099
mp 22934 22951 23100
intro 23101
dne 23102
intro 23103
intro 23104
intro 23105
gen 23106
gen 23107
gen 23108
gen 23109
gen 23110
gen 23111
gen 23112
mp 814 22932 23113
intro 23114
imp 421 341
imp 302 23116
all 23117
= 10429 5
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
imp 23118 23123
imp 23124 89
imp 23125 89
imp 302 23126
imp 23127 89
imp 23128 89
all 23129
+ 569 112
+ 23131 1
= 23132 5
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
imp 344 23137
imp 23138 89
imp 23139 89
imp 302 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
spec 354 113 2918
spec 23145 5 23146
imp 1259 19675
all 23148
all 23149
imp 23150 89
imp 1376 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 756 707
imp 740 23160
all 23161
all 23162
imp 23163 89
all 23164
imp 7813 341
imp 302 23166
all 23167
imp 789 707
imp 1259 23169
all 23170
all 23171
imp 23172 89
all 23173
imp 23174 89
imp 5137 23175
imp 23168 23176
imp 302 23177
imp 19702 707
imp 568 23179
all 23180
all 23181
imp 23182 89
all 23183
imp 23184 89
imp 7609 23185
imp 344 23186
imp 302 23187
all 23188
= 942 578
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 575 23194
imp 23195 89
imp 23196 707
imp 568 23197
all 23198
all 23199
imp 23200 89
all 23201
imp 23202 89
imp 7662 23203
imp 344 23204
imp 302 23205
all 23206
all 23207
spec 720 127 2918
spec 23208 112 23209
spec 23189 17 23210
spec 23178 1 23211
mp 302 23212 2918
mp 23118 23213 2918
= 1044 10428
imp 23215 89
all 23216
imp 23217 89
= 3359 23131
imp 23219 89
all 23220
imp 23221 89
imp 23136 5137
imp 23222 23223
= 3445 17
imp 23225 89
all 23226
imp 23227 89
imp 108 7609
imp 23228 23229
all 23230
spec 125 127 2918
spec 23231 4684 23232
spec 23224 1 23233
= 4684 4684
spec 23216 5 2918
refl 4684
law 23237
mp 23235 23236 23238
intro 23239
mp 23218 23234 23240
mp 23122 23241 2918
mp 1048 23214 23242
= 967 2813
imp 23244 89
all 23245
imp 23246 89
+ 2818 252
= 17 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23247 23253
imp 23254 89
imp 2808 19703
all 23256
all 23257
imp 23258 89
imp 23255 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
s 16037
= 619 23268
imp 23269 89
all 23270
imp 23271 89
* 1 23268
+ 23273 127
= 5 23274
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
imp 23272 23279
imp 23280 89
= 127 6623
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 6621 23286
imp 23287 89
= 112 6623
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
imp 6621 23293
imp 23294 89
imp 23288 23295
imp 1259 23296
all 23297
all 23298
imp 23299 89
imp 23281 23300
imp 23301 89
imp 23302 89
all 23303
imp 7813 473
imp 302 23305
all 23306
imp 1634 554
imp 302 23308
all 23309
s 1583
= 169 23311
imp 23312 89
all 23313
imp 23314 89
* 1 23311
+ 23316 17
= 5 23317
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
imp 23315 23322
imp 23323 89
= 252 578
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
imp 575 23329
imp 23330 89
imp 23331 592
imp 2808 23332
all 23333
all 23334
imp 23335 89
imp 23324 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 337 23341
imp 23310 23342
imp 550 23343
imp 337 425
imp 302 23345
all 23346
= 5 2549
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
imp 2547 23352
imp 23353 89
= 569 749
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 746 23359
imp 23360 89
= 112 749
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 746 23366
imp 23367 89
imp 23361 23368
imp 568 23369
all 23370
all 23371
imp 23372 89
imp 23354 23373
imp 23374 89
imp 23375 89
all 23376
imp 23377 89
imp 421 23378
imp 23347 23379
imp 417 23380
all 23381
spec 608 1 2918
spec 607 5 23383
spec 23382 112 23384
spec 23344 17 23385
mp 298 23386 2918
mp 23307 23387 2918
= 23132 17
imp 23389 89
all 23390
imp 23391 89
= 113 23131
imp 23393 89
all 23394
imp 23395 89
+ 576 127
= 128 23397
imp 23398 89
all 23399
imp 23400 89
+ 23397 1
= 23402 5
imp 23403 89
all 23404
imp 23405 89
imp 23406 692
imp 23401 23407
spec 4955 10428 4956
spec 23408 5 23409
= 6838 10428
spec 23394 252 2918
spec 4632 252 4633
mp 23411 23412 23413
intro 23414
mp 23396 23410 23415
mp 23392 23416 2918
mp 117 23388 23417
= 2017 3303
imp 23419 89
all 23420
imp 23421 89
+ 3308 569
= 17 23423
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
imp 23422 23428
imp 23429 89
imp 19918 251
imp 3282 23431
all 23432
all 23433
imp 23434 89
imp 23430 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
all 23441
imp 23442 89
spec 23441 1 2918
imp 789 23295
imp 1259 23445
all 23446
all 23447
imp 23448 89
imp 23281 23449
imp 23450 89
spec 23262 17 2918
mp 23281 2918 2918
= 252 22457
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
imp 22455 23458
imp 23459 89
= 127 22457
imp 23461 89
all 23462
imp 23463 89
imp 23464 89
imp 22455 23465
imp 23466 89
imp 23460 23467
imp 2543 23468
= 252 749
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
imp 746 23474
imp 23475 89
imp 23361 23476
imp 3282 23477
all 23478
spec 23479 5 2918
spec 23469 1 23480
mp 1259 23481 2918
imp 20653 23460
imp 2543 23483
imp 19918 23361
imp 3282 23485
all 23486
spec 23487 5 2918
spec 23484 1 23488
mp 1259 23489 2918
mp 789 23490 2918
mp 23288 23482 23491
intro 23492
intro 23493
gen 23494
gen 23495
mp 23448 23453 23496
intro 23497
mp 23451 23452 23498
intro 23499
mp 23264 23444 23500
intro 23501
intro 23502
mp 23299 2918 2918
intro 23504
intro 23505
mp 23301 2918 23506
intro 23507
dne 23508
mp 23299 23503 23509
intro 23510
intro 23453
intro 23512
mp 23301 2918 23513
intro 23514
dne 23515
mp 23281 23511 23516
intro 23517
mp 23302 23518 2918
mp 23443 2918 23519
intro 23520
gen 23521
mp 23304 23418 23522
intro 23523
dne 23524
mp 23267 2918 23525
intro 23526
gen 23527
mp 23165 23243 23528
intro 23529
dne 23530
intro 23531
mp 23122 2918 2918
intro 23533
intro 23534
mp 23124 2918 23535
intro 23536
dne 23537
mp 23122 23532 23538
intro 23539
mp 23118 2918 2918
intro 23541
intro 23542
mp 23124 2918 23543
intro 23544
dne 23545
mp 23118 23540 23546
intro 23547
mp 23125 2918 2918
intro 23549
intro 23550
mp 23127 2918 23551
intro 23552
dne 23553
mp 23125 23548 23554
intro 23555
mp 302 2918 2918
intro 23557
intro 23558
mp 23127 2918 23559
intro 23560
dne 23561
mp 302 23556 23562
intro 23563
mp 23128 23564 2918
mp 23159 2918 23565
intro 23566
gen 23567
mp 23130 23147 23568
intro 23569
dne 23570
gen 23571
gen 23572
gen 23573
gen 23574
mp 773 23115 23575
intro 23576
imp 756 23295
imp 17689 23578
all 23579
all 23580
imp 23581 89
all 23582
imp 23583 89
imp 337 23584
all 23585
= 25 17
imp 23587 89
all 23588
imp 23589 89
spec 23585 5 2918
spec 92 5 2918
mp 23590 23591 23592
intro 23593
= 169 618
imp 23595 89
all 23596
imp 23597 89
imp 23598 23578
all 23599
all 23600
imp 23601 89
all 23602
imp 23603 89
imp 480 23604
imp 23585 23605
all 23606
= 2 17
imp 23608 89
all 23609
imp 23610 89
imp 236 708
all 23612
all 23613
imp 23614 89
all 23615
imp 23616 89
imp 23611 23617
ind 23585
= 0 244
imp 23620 89
all 23621
imp 23622 89
imp 23623 89
imp 242 23624
imp 23625 89
imp 6630 23626
imp 236 23627
all 23628
all 23629
spec 23615 0 2918
= 169 17
imp 23632 89
all 23633
imp 23634 89
spec 181 5 2918
imp 97 2946
imp 19263 23637
spec 2955 0 2956
spec 23638 5 23639
mp 236 23640 2918
spec 97 5 2918
mp 23611 23641 23642
mp 23635 23636 23643
intro 23644
dne 23645
intro 23646
intro 23647
gen 23648
gen 23649
mp 23630 23631 23650
intro 23651
intro 23652
mp 23618 23619 23653
mp 337 2918 2918
imp 789 592
imp 14546 23656
all 23657
all 23658
imp 23659 89
all 23660
imp 23661 89
imp 22464 89
all 23663
imp 756 89
all 23665
imp 23666 89
= 780 244
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
imp 242 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
all 23677
spec 393 252 2918
spec 23678 127 23679
spec 23667 5 23680
imp 19702 23368
imp 850 23682
all 23683
all 23684
imp 23685 89
all 23686
imp 23687 89
= 5 7049
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
imp 7047 23693
imp 23694 89
imp 23476 23368
imp 740 23696
all 23697
all 23698
imp 23699 89
imp 23695 23700
imp 23701 89
imp 23702 89
all 23703
= 59 569
imp 23705 89
all 23706
imp 23707 89
imp 7813 23708
imp 302 23709
all 23710
= 5 7086
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
imp 7084 23716
imp 23717 89
= 569 782
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 779 23723
imp 23724 89
= 112 782
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 779 23730
imp 23731 89
imp 23725 23732
imp 1259 23733
all 23734
all 23735
imp 23736 89
imp 23718 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 7813 23742
imp 23711 23743
imp 2009 23744
= 59 576
imp 23746 89
all 23747
imp 23748 89
imp 337 23749
imp 302 23750
all 23751
= 5 7120
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 7118 23757
imp 23758 89
= 576 19695
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 19693 23764
imp 23765 89
= 112 19695
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 19693 23771
imp 23772 89
imp 23766 23773
imp 568 23774
all 23775
all 23776
imp 23777 89
imp 23759 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 1634 23783
imp 23752 23784
imp 7846 23785
all 23786
= 747 578
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
imp 575 23792
imp 23793 89
imp 23794 592
imp 568 23795
all 23796
all 23797
imp 23798 89
imp 564 23799
imp 23800 89
imp 23801 89
all 23802
imp 23803 89
imp 337 23804
imp 557 23805
imp 550 23806
all 23807
all 23808
spec 608 5 2918
spec 23809 112 23810
spec 23787 17 23811
spec 23745 1 23812
mp 417 23813 2918
imp 2702 23708
imp 302 23815
spec 23816 1 2918
mp 302 23817 2918
= 128 569
imp 23819 89
all 23820
imp 23821 89
= 25 252
imp 23823 89
all 23824
imp 23825 89
imp 1048 108
imp 23826 23827
spec 124 112 8644
spec 23828 252 23829
mp 421 23830 2918
mp 23822 23831 2918
mp 1634 23818 23832
intro 23833
intro 23834
gen 23835
mp 428 23814 23836
= 3445 127
imp 23838 89
all 23839
imp 23840 89
imp 7662 108
imp 5445 23842
spec 124 569 8644
spec 23843 112 23844
* 618 576
s 23846
= 7 23847
imp 23848 89
all 23849
imp 23850 89
* 1 23847
+ 23852 5
= 747 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23851 23858
imp 23859 89
imp 23860 2429
imp 789 5282
all 23862
imp 22944 5512
all 23864
all 23865
spec 613 569 2918
spec 23866 252 23867
spec 23863 17 23868
spec 23861 1 23869
mp 22464 23870 2918
mp 2702 23845 23871
mp 23841 23872 2918
mp 421 23837 23873
imp 19918 23732
imp 1774 23875
all 23876
all 23877
imp 23878 89
all 23879
imp 23880 89
spec 23879 1 2918
= 5 252
imp 23883 89
= 569 23043
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
imp 23042 23889
imp 23890 89
= 127 23043
imp 23892 89
all 23893
imp 23894 89
imp 23895 89
imp 23042 23896
imp 23897 89
imp 23891 23898
imp 2361 23899
= 252 19695
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 19693 23905
imp 23906 89
imp 23766 23907
imp 2808 23908
all 23909
spec 23910 5 2918
spec 23900 1 23911
mp 740 23912 2918
* 356 1523
s 23914
= 7 23915
imp 23916 89
all 23917
imp 23918 89
* 1 23915
+ 23920 5
= 942 23921
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
imp 23919 23926
imp 23927 89
imp 23928 23891
imp 2361 23929
imp 20018 23766
imp 2808 23931
all 23932
spec 23933 5 2918
spec 23930 1 23934
mp 740 23935 2918
mp 19702 23936 2918
mp 23476 23913 23937
intro 23938
spec 22599 252 22600
spec 22606 252 22607
mp 850 23941 2918
mp 2369 23940 23942
mp 23884 23943 2918
mp 740 23939 23944
mp 23368 2918 23945
intro 23946
* 6 747
s 23948
= 169 23949
imp 23950 89
all 23951
imp 23952 89
* 1 23949
+ 23954 17
= 127 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
imp 23953 23960
imp 23961 89
subst 1414 5 252 2918 4520
* 846 780
s 23964
= 7 23965
imp 23966 89
all 23967
imp 23968 89
* 1 23965
+ 23970 5
= 1523 23971
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 23969 23976
imp 23977 89
= 127 20785
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 20784 23983
imp 23984 89
= 619 23965
imp 23986 89
all 23987
imp 23988 89
+ 23970 127
= 1523 23990
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
imp 23989 23995
imp 23996 89
* 1011 1523
s 23998
= 967 23999
imp 24000 89
all 24001
imp 24002 89
* 1 23999
+ 24004 252
= 942 24005
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 24003 24010
imp 24011 89
= 7 23999
imp 24013 89
all 24014
imp 24015 89
+ 24004 5
= 942 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24016 24022
imp 24023 89
imp 24024 6728
imp 24012 24025
* 1017 942
s 24027
= 169 24028
imp 24029 89
all 24030
imp 24031 89
* 1 24028
+ 24033 17
= 1163 24034
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
imp 24032 24039
imp 24040 89
= 7 24028
imp 24042 89
all 24043
imp 24044 89
+ 24033 5
= 1163 24046
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
imp 24045 24051
imp 24052 89
imp 24053 104
imp 24041 24054
all 24055
* 356 1163
s 24057
= 169 24058
imp 24059 89
all 24060
imp 24061 89
* 1 24058
+ 24063 17
= 1170 24064
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
imp 24062 24069
imp 24070 89
= 7 24058
imp 24072 89
all 24073
imp 24074 89
+ 24063 5
= 1170 24076
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
imp 24075 24081
imp 24082 89
imp 24083 104
imp 24071 24084
all 24085
all 24086
= 1119 519
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
imp 517 24092
imp 24093 89
= 1119 674
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 673 24099
imp 24100 89
imp 24101 104
imp 24094 24102
all 24103
all 24104
all 24105
spec 687 780 2918
spec 24106 747 24107
spec 24087 252 24108
spec 24056 112 24109
spec 24026 1 24110
mp 23997 24111 2918
mp 23978 24112 2918
subst 23985 112 1 24113 2918
intro 24114
* 6 1523
s 24116
= 169 24117
imp 24118 89
all 24119
imp 24120 89
* 1 24117
+ 24122 17
= 942 24123
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
imp 24121 24128
imp 24129 89
refl 252
law 24131
subst 17986 252 5 23963 24132
subst 24130 5 252 24133 2918
mp 23978 24115 24134
subst 23962 252 5 23963 24135
mp 23368 2918 24136
intro 24137
mp 23884 23947 24138
intro 24139
dne 24140
intro 24141
intro 24142
gen 24143
gen 24144
mp 23685 23882 24145
intro 24146
intro 24147
mp 23699 2918 2918
intro 24149
intro 24150
mp 23701 2918 24151
intro 24152
dne 24153
mp 23699 24148 24154
intro 24155
mp 23695 2918 2918
intro 24157
intro 24158
mp 23701 2918 24159
intro 24160
dne 24161
mp 23695 24156 24162
intro 24163
mp 23702 24164 2918
mp 23881 2918 24165
intro 24166
gen 24167
mp 23704 23874 24168
intro 24169
dne 24170
mp 23688 2918 24171
intro 24172
gen 24173
mp 23664 23681 24174
intro 24175
dne 24176
mp 23662 2918 24177
intro 24178
gen 24179
mp 23583 23655 24180
intro 24181
dne 24182
intro 24183
spec 8643 17 8645
mp 102 24185 8647
mp 480 24186 2918
mp 337 24184 24187
intro 24188
intro 24189
gen 24190
mp 23607 23654 24191
mp 23586 23594 24192
intro 24193
intro 24194
intro 24195
gen 24196
gen 24197
gen 24198
gen 24199
mp 721 23577 24200
intro 24201
+ 527 5
= 24203 252
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
imp 673 24208
imp 24209 89
+ 527 17
= 24211 252
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
imp 517 24216
imp 24217 89
= 722 7043
imp 24219 89
all 24220
imp 24221 89
* 7043 1
+ 24223 112
= 24224 569
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 24222 24229
imp 24230 89
+ 24223 5
= 24232 569
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
imp 7183 24237
imp 24238 89
imp 24239 1450
imp 24231 24240
* 7080 1
+ 24242 17
= 24243 576
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 7084 24248
imp 24249 89
= 7 7080
imp 24251 89
all 24252
imp 24253 89
+ 24242 5
= 24255 576
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
imp 24254 24260
imp 24261 89
imp 24262 104
imp 24250 24263
all 24264
= 644 747
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 643 24270
imp 24271 89
= 362 747
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
imp 360 24277
imp 24278 89
imp 24279 104
imp 24272 24280
all 24281
all 24282
spec 663 127 2918
spec 24283 237 24284
spec 24265 5 24285
spec 24241 1 24286
imp 7191 24239
* 571 1
+ 24289 5
= 24290 576
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
imp 575 24295
imp 24296 89
imp 585 24297
all 24298
= 747 244
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
imp 242 24304
imp 24305 89
= 376 747
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 242 24311
imp 24312 89
imp 24306 24313
all 24314
all 24315
spec 668 127 2918
spec 24316 112 24317
spec 24299 17 24318
spec 24288 5 24319
mp 526 24320 2918
mp 24218 24287 24321
spec 24288 1 24319
mp 681 24323 2918
mp 24210 24322 24324
intro 24325
intro 24326
gen 24327
gen 24328
gen 24329
gen 24330
gen 24331
mp 688 24202 24332
intro 24333
mp 242 2918 2918
intro 24335
intro 24336
mp 250 2918 24337
intro 24338
dne 24339
mp 242 2918 24340
mp 248 2918 2918
intro 24342
intro 24343
mp 250 2918 24344
intro 24345
dne 24346
spec 24213 1 2918
* 485 5
+ 24349 17
= 24350 1
subst 17958 127 244 2918 6604
= 24350 42
= 527 518
spec 66 238 2918
spec 24354 1 24355
refl 376
law 24357
subst 24353 375 243 24356 24358
subst 24351 244 127 24352 24359
mp 377 24348 24360
intro 24361
mp 24215 2918 24362
intro 24363
gen 24364
mp 247 24347 24365
intro 24366
dne 24367
mp 380 24341 24368
intro 24369
intro 24370
gen 24371
gen 24372
gen 24373
gen 24374
mp 669 24334 24375
intro 24376
imp 630 89
all 24378
+ 625 17
= 626 24380
= 5113 4631
imp 24382 6730
spec 18447 17 18448
spec 24383 625 24384
+ 2670 127
= 24386 1
* 620 1
+ 24388 112
+ 2670 112
= 24389 24390
imp 337 1450
imp 121 24392
spec 214 5 2918
spec 24393 1 24394
= 619 846
imp 24396 89
all 24397
imp 24398 89
+ 1279 112
= 24400 569
+ 24388 127
= 24402 569
imp 24403 204
imp 24401 24404
imp 24399 24405
= 967 1011
imp 24407 89
all 24408
imp 24409 89
+ 2812 127
= 24411 576
* 846 1
+ 24413 252
= 24414 576
imp 24415 204
imp 24412 24416
imp 24410 24417
all 24418
= 2017 1017
imp 24420 89
all 24421
imp 24422 89
+ 3302 252
= 24424 747
* 1011 1
+ 24426 17
= 24427 747
imp 24428 204
imp 24425 24429
imp 24423 24430
all 24431
all 24432
= 619 968
imp 24434 89
all 24435
imp 24436 89
+ 3387 112
= 24438 780
* 1017 1
+ 24440 17
= 24441 780
imp 24442 204
imp 24439 24443
imp 24437 24444
all 24445
all 24446
all 24447
all 18378
spec 638 252 2918
spec 24449 127 24450
spec 24448 17 24451
spec 24433 112 24452
spec 24419 1 24453
spec 24406 5 24454
mp 9068 24455 2918
mp 630 24456 2918
mp 627 24457 2918
mp 108 24395 24458
= 967 846
imp 24460 89
all 24461
imp 24462 89
= 24386 569
= 24389 569
imp 24465 337
imp 24464 24466
imp 24463 24467
= 2017 1011
imp 24469 89
all 24470
imp 24471 89
+ 2812 252
= 24473 576
+ 24413 127
= 24475 576
imp 24476 204
imp 24474 24477
imp 24472 24478
all 24479
= 2514 1017
imp 24481 89
all 24482
imp 24483 89
+ 3302 569
= 24485 747
imp 24486 24429
imp 24484 24487
all 24488
all 24489
spec 24448 112 24451
spec 24490 17 24491
spec 24480 5 24492
spec 24468 1 24493
mp 624 24494 2918
mp 627 24495 2918
mp 630 24496 2918
mp 204 24459 24497
subst 1414 5 1 24498 4520
subst 3599 1 5 24499 3601
refl 24380
law 24501
subst 24391 5 1 24500 24502
= 1 24400
refl 629
law 24505
subst 24504 629 252 2918 24506
subst 20160 629 24380 24503 24507
subst 24387 252 24380 24508 2918
mp 24381 24385 24509
mp 18725 2918 24510
intro 24511
gen 24512
mp 24379 2918 24513
intro 24514
dne 24515
mp 37 2918 24516
intro 24517
gen 24518
mp 647 2918 24519
intro 24520
dne 24521
intro 24522
mp 655 2918 2918
intro 24524
intro 24525
mp 657 2918 24526
intro 24527
dne 24528
mp 655 24523 24529
intro 24530
mp 360 2918 2918
intro 24532
intro 24533
mp 657 2918 24534
intro 24535
dne 24536
mp 360 24531 24537
intro 24538
mp 658 24539 2918
intro 24540
mp 648 2918 2918
intro 24542
intro 24543
mp 650 2918 24544
intro 24545
dne 24546
mp 648 24541 24547
intro 24548
intro 22039
intro 24550
mp 650 2918 24551
intro 24552
dne 24553
mp 643 24549 24554
intro 24555
mp 651 24556 2918
intro 24557
intro 24558
gen 24559
gen 24560
gen 24561
gen 24562
mp 664 24377 24563
intro 24564
s 24386
+ 24566 1
= 24567 24386
imp 24568 89
all 24569
imp 24570 89
spec 181 626 2918
+ 24400 1
= 24573 24386
imp 24574 89
all 24575
imp 24576 89
= 24567 24400
imp 24578 89
all 24579
imp 24580 89
+ 5192 252
s 24582
+ 24583 1
+ 11113 127
= 24584 24585
imp 24586 89
all 24587
imp 24588 89
+ 24585 1
= 24590 5
imp 24591 89
all 24592
imp 24593 89
= 24584 5
imp 24595 89
all 24596
imp 24597 89
imp 24594 24598
imp 24589 24599
* 1011 127
+ 24601 569
s 24602
+ 24603 1
= 24604 17
imp 24605 89
all 24606
imp 24607 89
= 24604 5
imp 24609 89
all 24610
imp 24611 89
imp 108 24612
imp 24608 24613
all 24614
s 626
spec 125 24616 2918
spec 24615 629 24617
spec 24600 626 24618
+ 2670 620
+ 24620 1
= 24621 24400
imp 24622 89
all 24623
imp 24624 89
= 24567 24620
imp 24626 89
all 24627
imp 24628 89
+ 5192 846
= 24584 24630
imp 24631 89
all 24632
imp 24633 89
+ 24630 1
= 24635 5
imp 24636 89
all 24637
imp 24638 89
imp 24639 24598
imp 24634 24640
+ 625 618
spec 24615 24642 24617
spec 24641 629 24643
+ 2670 618
+ 24645 1
= 24646 24620
imp 24647 89
all 24648
imp 24649 89
= 24567 24645
imp 24651 89
all 24652
imp 24653 89
+ 5192 620
= 24584 24655
imp 24656 89
all 24657
imp 24658 89
+ 24655 1
= 24660 5
imp 24661 89
all 24662
imp 24663 89
imp 24664 24598
imp 24659 24665
+ 625 356
spec 24615 24667 24617
spec 24666 24642 24668
= 24616 24667
= 24566 1
imp 24671 24598
spec 110 24616 2918
spec 24672 24667 24673
= 1 24645
addS 625 112
law 24676
refl 24667
law 24678
subst 24675 24667 24616 24677 24679
mp 24670 24674 24680
mp 24654 24669 24681
+ 2670 1
= 24683 2670
imp 24684 89
all 24685
imp 24686 89
+ 5192 1
= 24688 5192
imp 24689 89
all 24690
imp 24691 89
+ 5192 5
= 24660 24693
imp 24694 89
all 24695
imp 24696 89
imp 14986 24697
imp 24692 24698
+ 24601 1
= 24700 24601
imp 24701 89
all 24702
imp 24703 89
+ 24601 17
+ 24705 1
+ 24601 5
= 24706 24707
imp 24708 89
all 24709
imp 24710 89
imp 108 24711
imp 24704 24712
all 24713
+ 22773 1
= 24715 112
imp 24716 89
all 24717
imp 24718 89
+ 22773 17
+ 24720 1
= 24721 135
imp 24722 89
all 24723
imp 24724 89
imp 108 24725
imp 24719 24726
all 24727
all 24728
spec 144 625 2918
spec 24729 625 24730
spec 24714 356 24731
spec 24699 618 24732
spec 92 625 2918
mp 24687 24733 24734
mp 624 24735 2918
mp 24650 24682 24736
mp 24629 24644 24737
= 12591 24400
imp 24739 89
all 24740
imp 24741 89
= 24621 1279
imp 24743 89
all 24744
imp 24745 89
= 24635 11113
imp 24747 89
all 24748
imp 24749 89
imp 12610 24639
imp 24750 24751
+ 24601 1011
+ 24753 1
= 24754 17
imp 24755 89
all 24756
imp 24757 89
= 24754 5
imp 24759 89
all 24760
imp 24761 89
imp 108 24762
imp 24758 24763
all 24764
spec 125 24642 2918
spec 24765 628 24766
spec 24752 629 24767
* 620 168
+ 24769 1
= 24770 1279
imp 24771 89
all 24772
imp 24773 89
= 24621 24769
imp 24775 89
all 24776
imp 24777 89
* 846 356
= 24635 24779
imp 24780 89
all 24781
imp 24782 89
+ 24779 1
= 24784 5
imp 24785 89
all 24786
imp 24787 89
imp 24788 24639
imp 24783 24789
* 618 6
spec 24765 24791 24766
spec 24790 628 24792
= 24642 24791
= 24620 1
imp 24795 24639
spec 110 24642 2918
spec 24796 24791 24797
= 1 24769
mulS 618 5
law 24800
refl 24791
law 24802
subst 24799 24791 24642 24801 24803
mp 24794 24798 24804
mp 24778 24793 24805
= 24784 2812
imp 24807 89
all 24808
imp 24809 89
imp 2946 24810
imp 19151 24811
= 2514 1011
imp 24813 89
all 24814
imp 24815 89
= 2070 3302
imp 24817 89
all 24818
imp 24819 89
imp 108 24820
imp 24816 24821
all 24822
* 1017 17
+ 24824 1
= 24825 148
imp 24826 89
all 24827
imp 24828 89
imp 108 24829
imp 8897 24830
all 24831
all 24832
spec 157 618 2918
spec 24833 618 24834
spec 24823 6 24835
spec 24812 1 24836
mp 19147 24837 19170
mp 186 24838 2918
mp 24774 24806 24839
mp 24746 24768 24840
= 629 629
spec 24740 17 2918
mp 24842 24843 24506
intro 24844
mp 24742 24841 24845
mp 24625 24738 24846
mp 24581 24619 24847
= 629 626
= 24400 1
imp 24850 24594
spec 110 629 2918
spec 24851 626 24852
= 1 24386
refl 626
law 24855
subst 24854 626 252 2918 24856
subst 24850 252 626 24857 2918
mp 24849 24853 24858
mp 24577 24848 24859
mp 24571 24572 24860
intro 24861
mp 186 24862 17559
intro 24863
dne 24864
intro 24865
intro 24866
intro 24867
gen 24868
gen 24869
gen 24870
gen 24871
gen 24872
gen 24873
mp 639 24565 24874
intro 24875
imp 3599 89
spec 210 1 2918
spec 209 5 24878
imp 345 337
spec 206 5 2918
spec 24880 1 24881
mp 200 24882 2918
mp 204 24879 24883
subst 3599 1 5 2918 3601
mp 104 16367 24885
mp 108 2918 24886
intro 24887
mp 24877 24884 24888
intro 24889
gen 24890
gen 24891
mp 617 24876 24892
intro 24893
+ 5 243
= 24895 127
spec 23824 243 2918
* 5 485
+ 17 24898
= 24899 1
spec 13357 243 13358
subst 24900 244 127 24352 24901
mp 24896 24897 24902
intro 24903
mp 23826 2918 24904
intro 24905
gen 24906
mp 247 24347 24907
intro 24908
dne 24909
intro 24910
gen 24911
gen 24912
gen 24913
gen 24914
mp 614 24894 24915
intro 24916
* 21220 1
* 7043 17
s 24919
= 24918 24920
imp 24921 89
all 24922
imp 24923 89
imp 914 24924
all 24925
imp 24926 89
all 24927
imp 204 425
imp 302 24929
all 24930
* 6 569
s 24932
* 24933 1
* 22451 17
s 24935
= 24934 24936
imp 24937 89
all 24938
imp 24939 89
imp 480 24940
all 24941
imp 24942 89
all 24943
imp 24944 89
imp 24931 24945
imp 417 24946
spec 499 17 2918
spec 24947 5 24948
mp 550 24949 2918
mp 557 24950 2918
+ 7048 112
= 5 24952
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
imp 24222 24957
imp 24958 89
imp 756 23368
imp 740 24960
all 24961
all 24962
imp 24963 89
imp 24959 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
s 24349
* 484 252
+ 24971 17
* 24970 24972
+ 252 24973
= 24974 519
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 517 24979
imp 24980 89
* 7080 112
s 24982
* 7079 576
+ 24984 127
* 24983 24985
+ 576 24986
= 24987 578
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
imp 575 24992
imp 24993 89
imp 585 24994
imp 568 24995
all 24996
all 24997
imp 24998 89
imp 24981 24999
imp 25000 89
s 375
* 237 127
+ 25003 5
* 25002 25004
+ 127 25005
spec 24967 25006 2918
= 25 484
imp 25008 89
all 25009
imp 25010 89
imp 121 22605
spec 175 5 2918
spec 25012 237 25013
= 128 484
imp 25015 89
all 25016
imp 25017 89
spec 14975 237 14976
mp 1919 25019 2918
+ 6458 1
= 25021 484
imp 25022 89
all 25023
imp 25024 89
= 128 6458
imp 25026 89
all 25027
imp 25028 89
= 1044 10642
imp 25030 89
all 25031
imp 25032 89
+ 10642 1
= 25034 5
imp 25035 89
all 25036
imp 25037 89
imp 25038 1048
imp 25033 25039
spec 6596 6429 6597
spec 25040 237 25041
= 112 6429
spec 16399 6429 16400
= 1 6458
refl 6429
law 25046
subst 25045 6429 112 10818 25047
mp 25043 25044 25048
mp 25029 25042 25049
= 25034 625
imp 25051 89
all 25052
imp 25053 89
imp 1048 25054
imp 3075 25055
+ 2525 1
= 25057 1279
imp 25058 89
all 25059
imp 25060 89
imp 108 25061
imp 3150 25062
all 25063
= 25057 148
imp 25065 89
all 25066
imp 25067 89
imp 108 25068
imp 550 25069
all 25070
all 25071
spec 157 51 2918
spec 25072 168 25073
spec 25064 112 25074
spec 25056 112 25075
spec 293 17 2918
mp 3000 25076 25077
spec 92 112 2918
mp 17414 25078 25079
mp 25025 25050 25080
mp 25018 25020 25081
mp 25011 25014 25082
mp 517 2918 25083
* 1 25004
+ 25085 127
* 25086 238
+ 25087 5
= 25006 25088
spec 24976 25086 2918
s 527
* 25091 24972
+ 252 25092
* 1 24972
+ 25094 252
* 25095 485
+ 25096 17
= 25093 25097
s 24223
* 7042 569
+ 25100 5
* 25099 25101
+ 569 25102
* 1 25101
+ 25104 569
* 25105 7043
+ 25106 5
= 25103 25107
all 25108
s 24242
* 7079 17
+ 25111 5
* 25110 25112
+ 17 25113
* 1 25112
+ 25115 17
* 25116 7080
+ 25117 5
= 25114 25118
all 25119
all 25120
spec 512 237 2918
spec 25121 127 25122
spec 25109 5 25123
spec 25098 1 25124
mp 25089 25090 25125
intro 25126
mp 24978 25084 25127
intro 25128
mp 24981 2918 25129
= 24289 24986
imp 25131 89
all 25132
imp 25133 89
* 7114 1
= 25135 5
imp 25136 89
all 25137
imp 25138 89
= 11646 7120
imp 25140 89
all 25141
imp 25142 89
imp 25143 89
imp 7118 25144
imp 25145 89
imp 25139 25146
imp 7127 25147
+ 25100 112
* 24920 25149
= 169 22953
imp 25151 89
all 25152
imp 25153 89
+ 22958 17
= 780 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 25154 25160
imp 25161 89
* 22953 1
= 25163 5
imp 25164 89
all 25165
imp 25166 89
+ 780 5
= 25168 25155
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 25154 25173
imp 25174 89
imp 25167 25175
imp 25162 25176
all 25177
* 20628 1
= 25179 5
imp 25180 89
all 25181
imp 25182 89
= 10405 20634
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
imp 20632 25188
imp 25189 89
imp 25183 25190
imp 20641 25191
all 25192
all 25193
= 10416 519
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 517 25199
imp 25200 89
imp 531 25201
imp 20664 25202
all 25203
all 25204
all 25205
spec 545 569 2918
spec 25206 252 25207
spec 25194 5 25208
spec 25178 1 25209
spec 25148 25150 25210
mp 585 25211 2918
= 24289 24983
imp 25213 89
all 25214
imp 25215 89
* 20738 127
s 25217
= 25135 25218
imp 25219 89
all 25220
imp 25221 89
* 25218 5
= 25135 25223
imp 25224 89
all 25225
imp 25226 89
imp 25222 25227
= 25163 17
imp 25229 89
all 25230
imp 25231 89
= 25163 69
imp 25233 89
all 25234
imp 25235 89
imp 25232 25236
all 25237
spec 322 21220 2918
spec 25238 24920 25239
spec 25228 25149 25240
* 6 576
s 25242
* 25243 1
= 25244 25218
imp 25245 89
all 25246
imp 25247 89
imp 7568 25248
spec 25249 5 2918
mp 568 25250 2918
mp 25216 25241 25251
mp 25134 25212 25252
intro 25253
intro 25254
gen 25255
gen 25256
mp 24998 25130 25257
intro 25258
mp 25001 25007 25259
intro 25260
mp 24969 2918 25261
intro 25262
gen 25263
mp 24928 24951 25264
intro 25265
dne 25266
intro 25267
intro 25268
intro 25269
gen 25270
gen 25271
gen 25272
gen 25273
mp 609 24917 25274
intro 25275
mp 517 2918 2918
intro 25277
intro 25278
mp 525 2918 25279
intro 25280
dne 25281
mp 517 2918 25282
mp 523 2918 2918
intro 25284
intro 25285
mp 525 2918 25286
intro 25287
dne 25288
+ 569 17
= 25290 24952
imp 25291 89
all 25292
imp 25293 89
= 24223 17
imp 25295 89
all 25296
+ 576 112
= 25298 20730
imp 25299 89
all 25300
imp 25301 89
* 8 7043
+ 25303 112
= 25290 25304
spec 25300 8 2918
* 18 7080
+ 25307 127
= 4631 25308
* 5 7043
+ 25310 112
= 1 576
subst 25312 569 25311 2918 16857
* 17 7080
+ 25314 127
+ 25315 1
= 25316 25308
* 7080 5
= 1 25318
refl 24223
law 25320
subst 25319 24223 17 2918 25321
subst 1395 17 24223 25322 11023
+ 25315 25318
= 25324 1
* 5 11061
+ 253 112
+ 25326 25327
+ 5 25328
+ 4365 25329
+ 13172 25330
+ 1 25331
= 1 25308
= 25308 1
+ 25326 253
+ 5 25335
+ 4365 25336
+ 13172 25337
+ 1 25338
+ 25339 112
* 17 9606
+ 25341 10017
+ 17 25342
+ 1318 25343
+ 13174 25344
+ 5 25345
+ 25346 127
= 25347 1
+ 25338 112
+ 1 25349
+ 25345 127
+ 5 25351
= 25352 8
= 25351 1
+ 25337 112
+ 13172 25355
+ 25344 127
+ 13174 25357
+ 13174 1
= 25358 25359
= 25357 1
+ 25336 112
+ 4365 25362
+ 25343 127
+ 1318 25364
= 25365 16404
= 25364 1
+ 25335 112
+ 5 25368
+ 25342 127
+ 17 25370
= 25371 25
+ 25342 1
+ 10017 1
+ 25341 25374
= 25373 25375
* 112 9623
+ 25377 5
+ 25378 1
+ 25377 8
= 25379 25380
all 25381
spec 23 25326 2918
spec 25382 253 25383
spec 25376 112 25384
refl 25369
law 25386
subst 25372 25368 25328 25385 25387
+ 25343 1
+ 17 25373
= 25389 25390
+ 112 8
= 159 25392
all 25393
spec 23 5 2918
spec 25394 25335 25395
spec 25391 112 25396
subst 25367 25369 25329 25388 25397
refl 25363
law 25399
subst 25366 25362 25329 25398 25400
+ 25344 1
+ 1318 25389
= 25402 25403
+ 11034 5
+ 25405 1
+ 11034 8
= 25406 25407
all 25408
spec 23 4365 2918
spec 25409 25336 25410
spec 25404 112 25411
subst 25361 25363 25330 25401 25412
refl 25356
law 25414
subst 25360 25355 25330 25413 25415
+ 25345 1
+ 13174 25402
= 25417 25418
+ 13344 1
+ 13343 8
= 25420 25421
all 25422
spec 23 13172 2918
spec 25423 25337 25424
spec 25419 112 25425
subst 25354 25356 25331 25416 25426
refl 25350
law 25428
subst 25353 25349 25331 25427 25429
+ 25346 1
+ 5 25417
= 25431 25432
spec 23 1 2918
spec 22 25338 25434
spec 25433 112 25435
subst 25348 25350 25332 25430 25436
= 25308 5113
= 25307 1
+ 51 12845
* 13 25440
+ 51 9766
* 2433 25442
= 25443 1
+ 13172 4365
+ 1 25445
+ 25446 25336
+ 13174 1318
+ 5 25448
+ 25449 25343
= 25450 1
+ 25445 25336
+ 1 25452
+ 25448 25343
+ 5 25454
= 25455 8
+ 25448 1
+ 13174 16404
= 25457 25458
spec 25423 4365 25424
spec 25459 25336 25460
refl 25453
law 25462
subst 25456 25452 25338 25461 25463
+ 25449 1
+ 5 25457
= 25465 25466
spec 22 25445 25434
spec 25467 25336 25468
subst 25451 25453 25339 25464 25469
* 1 25440
* 5 25440
+ 25471 25472
* 5 25442
* 17 25442
+ 25474 25475
= 25476 1
+ 25446 25472
+ 25449 25475
= 25479 25465
= 25475 1
* 5 12845
+ 1680 25482
* 17 9766
+ 17727 25484
= 25485 1
+ 5 25482
+ 17 25484
= 25488 25
* 17 16702
+ 25341 70
= 25490 25491
spec 13781 11061 13782
spec 25492 252 25493
refl 25487
law 25495
subst 25489 25482 25335 25494 25496
+ 1 25484
= 25485 25498
refl 25483
law 25500
subst 25499 1680 5 4306 25501
subst 25486 25487 25336 25497 25502
* 17 289
+ 17727 70
= 25504 25505
spec 13781 51 13782
spec 25506 12845 25507
subst 25481 25483 25336 25503 25508
refl 25478
law 25510
subst 25480 25472 25336 25509 25511
+ 1 25475
= 25476 25513
= 25474 1
* 1 12845
+ 52 25516
* 5 9766
+ 1680 25518
= 25519 1
+ 1 25516
+ 5 25518
= 25522 8
* 5 16702
+ 13174 59
= 25524 25525
spec 73 11061 13794
spec 25526 252 25527
refl 25521
law 25529
subst 25523 25516 25445 25528 25530
+ 1 25518
= 25519 25532
spec 53 1 2918
refl 25517
law 25535
subst 25533 52 1 25534 25536
subst 25520 25521 25446 25531 25537
* 5 289
+ 1680 59
= 25539 25540
spec 73 51 13794
spec 25541 12845 25542
subst 25515 25517 25446 25538 25543
refl 25473
law 25545
subst 25514 25471 25446 25544 25546
subst 25477 25478 25447 25512 25547
spec 13803 25440 13804
subst 25444 25473 25447 25548 25549
subst 25444 25447 25339 25470 25550
* 13 7043
* 2433 7080
= 25553 13801
= 7080 1
+ 12845 51
+ 9766 51
= 25557 1
+ 11061 8368
+ 9606 289
+ 51 16702
= 25560 25561
+ 9623 8
+ 5 9624
= 25563 25564
all 25565
spec 34 11061 2918
spec 25566 51 25567
spec 25562 252 25568
+ 11061 4674
+ 9606 8380
= 25571 16702
refl 25570
law 25573
subst 25572 4674 8368 8379 25574
+ 9766 1
+ 9606 3359
= 25576 25577
+ 12911 1
= 25579 25563
all 25580
spec 23 11061 2918
spec 25581 252 25582
spec 25578 51 25583
subst 25558 25570 25559 25575 25584
subst 25558 25559 25440 25569 25585
s 12845
= 1 25557
+ 12845 0
s 25589
+ 9766 0
s 25591
= 25592 193
add0 12845
law 25594
refl 25590
law 25596
subst 25593 25589 12845 25595 25597
addS 12845 0
law 25599
subst 25558 25590 25587 25598 25600
refl 25556
law 25602
subst 25588 25556 25587 25601 25603
= 7080 193
refl 7043
law 25606
subst 25605 7042 12845 12942 25607
subst 25555 25587 25556 25604 25608
subst 25555 25556 25440 25586 25609
refl 25552
law 25611
subst 25554 7043 25440 25610 25612
= 25307 7085
refl 25303
law 25615
subst 25614 8 13 13811 25616
subst 25439 25552 25441 25613 25617
subst 25439 25441 25339 25551 25618
refl 25304
law 25620
subst 25438 25303 25339 25619 25621
subst 25334 25340 25332 25437 25622
subst 25333 25304 25332 25623 25621
+ 25329 25446
+ 10017 127
+ 25341 25626
+ 17 25627
+ 25628 25449
= 25629 1
+ 4365 25328
+ 13172 25631
+ 1 25632
+ 5 25633
+ 1318 25627
+ 13174 25635
+ 5 25636
+ 17 25637
= 25638 1
+ 5 25632
+ 1 25640
+ 17 25636
+ 5 25642
= 25643 8
= 25642 1
+ 5 25631
+ 13172 25646
+ 17 25635
+ 13174 25648
= 25649 25359
+ 17 16404
+ 1318 25
= 25651 25652
+ 5 113
= 25392 25654
all 25655
spec 34 5 2918
spec 25656 4365 25657
spec 25653 25328 25658
refl 25647
law 25660
subst 25650 25646 25330 25659 25661
+ 17 25359
+ 13174 25
= 25663 25664
spec 25656 13172 25657
spec 25665 25631 25666
subst 25645 25647 25331 25662 25667
refl 25641
law 25669
subst 25644 25640 25331 25668 25670
spec 25656 1 25657
spec 32 25632 25672
subst 25639 25641 25332 25671 25673
+ 25328 25446
+ 5 25675
+ 25627 25449
+ 17 25677
= 25678 25
= 25677 1
+ 4365 25327
+ 13172 25681
+ 1 25682
+ 25326 25683
+ 1318 25626
+ 13174 25685
+ 5 25686
+ 25341 25687
= 25688 1
+ 25326 25682
+ 1 25690
+ 25341 25686
+ 5 25692
= 25693 8
= 25692 1
+ 25326 25681
+ 13172 25696
+ 25341 25685
+ 13174 25698
= 25699 25359
+ 25341 16404
+ 25341 1
+ 1318 25702
= 25701 25703
+ 25377 1
+ 5 25705
= 25380 25706
all 25707
spec 34 25326 2918
spec 25708 4365 25709
spec 25704 25327 25710
refl 25697
law 25712
subst 25700 25696 25631 25711 25713
+ 25341 25359
+ 13174 25702
= 25715 25716
spec 25708 13172 25709
spec 25717 25681 25718
subst 25695 25697 25632 25714 25719
refl 25691
law 25721
subst 25694 25690 25632 25720 25722
+ 25341 8
+ 5 25702
= 25724 25725
spec 25708 1 25709
spec 25726 25682 25727
subst 25689 25691 25633 25723 25728
+ 25327 25446
+ 25326 25730
+ 25626 25449
+ 25341 25732
= 25733 25702
= 25732 1
+ 4365 112
+ 13172 25736
+ 1 25737
+ 253 25738
+ 1318 127
+ 13174 25740
+ 5 25741
+ 10017 25742
= 25743 1
+ 253 25737
+ 1 25745
+ 10017 25741
+ 5 25747
= 25748 8
= 25747 1
+ 253 25736
+ 13172 25751
+ 10017 25740
+ 13174 25753
= 25754 25359
+ 10017 16404
+ 1318 25374
= 25756 25757
+ 10030 8
+ 5 10033
= 25759 25760
all 25761
spec 34 253 2918
spec 25762 4365 25763
spec 25758 112 25764
refl 25752
law 25766
subst 25755 25751 25681 25765 25767
+ 10017 25359
+ 13174 25374
= 25769 25770
spec 25762 13172 25763
spec 25771 25736 25772
subst 25750 25752 25682 25768 25773
refl 25746
law 25775
subst 25749 25745 25682 25774 25776
+ 10017 8
+ 5 25374
= 25778 25779
spec 25762 1 25763
spec 25780 25737 25781
subst 25744 25746 25683 25777 25782
+ 112 25446
+ 253 25784
+ 127 25449
+ 10017 25786
= 25787 25374
= 25786 1
+ 112 25445
+ 1 25790
+ 127 25448
+ 5 25792
= 25793 8
= 25792 1
+ 112 4365
+ 13172 25796
+ 127 1318
+ 13174 25798
= 25799 25359
spec 16266 4365 16267
refl 25797
law 25802
subst 25800 25796 25736 25801 25803
+ 127 25359
+ 13174 128
= 25805 25806
+ 252 8
+ 5 1044
= 25808 25809
all 25810
spec 34 112 2918
spec 25811 13172 25812
spec 25807 4365 25813
subst 25795 25797 25737 25804 25814
refl 25791
law 25816
subst 25794 25790 25737 25815 25817
spec 25811 1 25812
spec 4667 25445 25819
subst 25789 25791 25738 25818 25820
refl 25785
law 25822
subst 25788 25784 25738 25821 25823
+ 25626 1
+ 10017 128
= 25825 25826
+ 10030 5
+ 25828 1
= 25829 25759
all 25830
spec 23 253 2918
spec 25831 112 25832
spec 25827 25446 25833
subst 25735 25785 25739 25824 25834
subst 25735 25739 25683 25783 25835
refl 25731
law 25837
subst 25734 25730 25683 25836 25838
+ 25627 1
+ 25341 25825
= 25840 25841
spec 25382 25327 25383
spec 25842 25446 25843
subst 25680 25731 25684 25839 25844
subst 25680 25684 25633 25729 25845
refl 25676
law 25847
subst 25679 25675 25633 25846 25848
+ 25628 1
+ 17 25840
= 25850 25851
spec 25394 25328 25395
spec 25852 25446 25853
subst 25630 25676 25634 25849 25854
subst 25630 25634 25332 25674 25855
+ 25329 24223
+ 25628 25318
= 25858 25850
= 25318 1
* 25440 1
* 25442 5
= 25862 1
* 12845 1
+ 55 25864
* 9766 5
+ 218 25866
= 25867 1
+ 1 25864
+ 5 25866
= 25870 8
= 25866 1
+ 12385 3643
+ 12334 11397
= 25874 1
+ 13172 3643
+ 13174 11397
= 25877 25359
refl 25876
law 25879
subst 25878 3643 4365 11442 25880
+ 1 11397
= 25874 25882
refl 25873
law 25884
subst 25883 12385 13172 13386 25885
subst 25875 25876 25445 25881 25886
spec 12910 1 12917
subst 25872 25873 25445 25887 25888
refl 25869
law 25890
subst 25871 25864 25445 25889 25891
+ 1 25866
= 25867 25893
refl 25865
law 25895
subst 25894 55 1 11585 25896
subst 25868 25869 25446 25892 25897
* 25442 1
+ 55 12908
= 25899 25900
spec 10095 12845 10096
spec 25901 1 25902
subst 25863 25865 25446 25898 25903
= 25318 64
subst 25905 7043 25440 25610 25321
subst 25860 25861 25446 25904 25906
refl 25857
law 25908
subst 25859 24223 25446 25907 25909
+ 1 25318
= 25324 25911
= 25315 1
= 25315 5113
= 25314 1
= 25314 70
refl 25310
law 25917
subst 25916 7043 25440 25610 25918
subst 25915 25472 25336 25509 25919
refl 25311
law 25921
subst 25914 25310 25336 25920 25922
subst 25913 25362 25329 25398 25923
+ 25311 24223
refl 25925
law 25926
subst 25912 25311 25329 25924 25927
subst 25325 25857 25625 25910 25928
subst 25325 25625 25332 25856 25929
subst 25325 25332 25304 25624 25930
subst 25317 24223 17 25323 25931
subst 25309 25311 569 25313 25932
mp 25305 25306 25933
intro 25934
mp 25302 2918 25935
intro 25936
gen 25937
mp 25297 2918 25938
intro 25939
dne 25940
mp 25294 2918 25941
intro 25942
gen 25943
mp 522 25289 25944
intro 25945
dne 25946
mp 536 25283 25947
intro 25948
intro 25949
intro 25950
gen 25951
gen 25952
gen 25953
gen 25954
gen 25955
mp 546 25276 25956
intro 25957
* 723 1438
+ 112 25959
= 25960 1
* 1 14026
* 1 13837
* 17 13637
* 1 25964
+ 17 13837
+ 5 25966
+ 25965 25967
+ 25963 25968
+ 25962 25969
+ 64 25970
* 5 1438
+ 25972 112
* 25973 618
+ 25974 17
= 1 25975
= 25975 1
+ 25965 25966
+ 25963 25978
+ 25962 25979
+ 64 25980
+ 25981 5
* 5 14157
* 5 1992
* 112 13997
* 5 25985
+ 112 1992
+ 25986 25987
+ 25984 25988
+ 25983 25989
+ 13568 25990
+ 25991 17
= 25992 1
+ 25980 5
+ 64 25994
+ 25990 17
+ 13568 25996
= 25997 13570
= 25996 1
+ 25979 5
+ 25962 26000
+ 25989 17
+ 25983 26002
+ 25983 1
= 26003 26004
= 26002 1
+ 25978 5
+ 25963 26007
+ 25988 17
+ 25984 26009
+ 25984 1
= 26010 26011
= 26009 1
+ 25966 5
+ 25965 26014
+ 25987 17
+ 25986 26016
+ 25986 1
= 26017 26018
= 26016 1
+ 5 13837
+ 17 26021
+ 112 25
+ 17 113
= 26023 26024
spec 4668 5 4669
spec 26025 13837 26026
+ 17 13890
+ 1992 17
+ 112 26029
= 26030 113
+ 1992 1
+ 1 1992
= 26032 26033
spec 15 13837 2918
spec 26034 5 26035
refl 26028
law 26037
subst 26031 13890 26021 26036 26038
+ 25987 1
+ 112 26032
= 26040 26041
spec 4687 13837 4688
spec 26042 5 26043
subst 26020 26028 26022 26039 26044
subst 26020 26022 25967 26027 26045
refl 26015
law 26047
subst 26019 26014 25967 26046 26048
+ 25988 1
+ 25986 26040
= 26050 26051
* 17 12675
+ 26053 5
+ 26054 1
+ 26053 8
= 26055 26056
all 26057
spec 23 25965 2918
spec 26058 25966 26059
spec 26052 5 26060
subst 26013 26015 25968 26049 26061
refl 26008
law 26063
subst 26012 26007 25968 26062 26064
+ 25989 1
+ 25984 26050
= 26066 26067
* 17 11061
+ 26069 5
+ 26070 1
+ 26069 8
= 26071 26072
all 26073
spec 23 25963 2918
spec 26074 25978 26075
spec 26068 5 26076
subst 26006 26008 25969 26065 26077
refl 26001
law 26079
subst 26005 26000 25969 26078 26080
+ 25990 1
+ 25983 26066
= 26082 26083
* 17 854
+ 26085 5
+ 26086 1
+ 26085 8
= 26087 26088
all 26089
spec 23 25962 2918
spec 26090 25979 26091
spec 26084 5 26092
subst 25999 26001 25970 26081 26093
refl 25995
law 26095
subst 25998 25994 25970 26094 26096
+ 25991 1
+ 13568 26082
= 26098 26099
spec 13893 25980 13894
spec 26100 5 26101
subst 25993 25995 25971 26097 26102
= 25975 42
= 25974 1
+ 25963 17
+ 64 26106
* 26107 4604
+ 25984 112
+ 13568 26109
* 26110 4660
= 26111 1
+ 64 25962
+ 26113 25979
+ 13568 25983
+ 26115 1
+ 13568 26004
= 26116 26117
spec 13893 25962 13894
spec 26118 25979 26119
* 64 4604
* 26106 4604
+ 26121 26122
* 13568 4660
* 26109 4660
+ 26124 26125
= 26126 1
+ 26113 26122
+ 26115 26125
= 26129 26116
= 26125 1
+ 25963 25965
+ 26132 25966
+ 25984 25986
+ 26134 1
+ 25984 26018
= 26135 26136
spec 26074 25965 26075
spec 26137 25966 26138
* 25963 4604
* 17 4604
+ 26140 26141
* 25984 4660
* 112 4660
+ 26143 26144
= 26145 1
+ 26132 26141
+ 26134 26144
= 26148 26135
= 26144 1
+ 17727 13837
+ 10815 1992
= 26152 26033
refl 26151
law 26154
subst 26153 17727 17 17737 26155
spec 17744 112 17745
subst 26150 26151 25966 26156 26157
refl 26147
law 26159
subst 26149 26141 25966 26158 26160
+ 1 26144
= 26145 26162
= 26143 1
* 25963 51
* 25963 112
+ 26165 26166
* 25984 51
* 25984 127
+ 26168 26169
= 26170 1
+ 25963 26166
+ 25984 26169
= 26173 26011
= 26169 1
* 13837 112
* 1 26176
* 1992 127
* 5 26178
= 26179 59
* 1992 1
* 112 3638
= 26181 26182
spec 10045 112 10046
spec 26183 112 26184
refl 26177
law 26186
subst 26180 26176 25964 26185 26187
* 25984 1
* 5 26181
= 26189 26190
spec 85 13837 4533
spec 26191 112 26192
subst 26175 26177 25965 26188 26193
refl 26172
law 26195
subst 26174 26166 25965 26194 26196
+ 1 26169
= 26170 26198
spec 53 25963 2918
refl 26167
law 26201
subst 26199 26165 25963 26200 26202
subst 26171 26172 26132 26197 26203
* 25984 289
+ 26168 26189
= 26205 26206
* 26069 8
* 26069 5
* 26069 1
+ 26209 26210
= 26208 26211
all 26212
spec 74 25963 2918
spec 26213 51 26214
spec 26207 112 26215
subst 26164 26167 26132 26204 26216
refl 26142
law 26218
subst 26163 26140 26132 26217 26219
subst 26146 26147 26133 26161 26220
* 26109 1
+ 26189 311
= 26222 26223
* 26070 1
+ 26210 59
= 26225 26226
all 26227
spec 80 25963 2918
spec 26228 17 26229
spec 26224 4604 26230
subst 26131 26142 26133 26221 26231
subst 26131 26133 25979 26139 26232
refl 26128
law 26234
subst 26130 26122 25979 26233 26235
+ 1 26125
= 26126 26237
= 26124 1
* 64 51
* 64 112
+ 26240 26241
* 13568 51
* 13568 127
+ 26243 26244
= 26245 1
+ 64 26241
+ 13568 26244
= 26248 13570
* 13568 1
* 5 70
= 26250 26251
spec 85 5 4533
spec 26252 112 26253
refl 26247
law 26255
subst 26249 26241 25962 26254 26256
+ 1 26244
= 26245 26258
spec 53 64 2918
refl 26242
law 26261
subst 26259 26240 64 26260 26262
subst 26246 26247 26113 26257 26263
* 13568 289
+ 26243 26250
= 26265 26266
* 13837 8
* 13837 5
* 13837 1
+ 26269 26270
= 26268 26271
all 26272
spec 74 64 2918
spec 26273 51 26274
spec 26267 112 26275
subst 26239 26242 26113 26264 26276
refl 26123
law 26278
subst 26238 26121 26113 26277 26279
subst 26127 26128 26114 26236 26280
* 26110 1
+ 26250 26222
= 26282 26283
* 13890 1
+ 26270 59
= 26285 26286
all 26287
spec 80 64 2918
spec 26288 26106 26289
spec 26284 4604 26290
subst 26112 26123 26114 26281 26291
subst 26112 26114 25981 26120 26292
* 26107 356
* 26110 618
= 26295 26282
refl 26294
law 26297
subst 26296 356 4604 16281 26298
* 1 618
= 25974 26300
= 25973 1
+ 64 25963
+ 26303 17
+ 13568 25984
+ 26305 1
+ 13568 26011
= 26306 26307
spec 13893 25963 13894
spec 26308 17 26309
= 25973 4631
= 25972 1
* 1 26021
* 5 25
+ 13568 59
= 26314 26315
spec 73 5 13794
spec 26316 13837 26317
= 25972 59
= 1438 1
= 1438 42
spec 4538 17 4539
refl 502
law 26323
subst 26321 406 13837 26322 26324
subst 26320 13890 26021 26036 26325
refl 505
law 26327
subst 26319 502 26021 26326 26328
subst 26312 26313 26303 26318 26329
refl 506
law 26331
subst 26311 505 26303 26330 26332
subst 26302 26304 26107 26310 26333
refl 507
law 26335
subst 26301 506 26107 26334 26336
subst 26105 26294 26108 26299 26337
subst 26105 26108 25981 26293 26338
refl 508
law 26340
subst 26104 507 25981 26339 26341
subst 25977 25982 25971 26103 26342
subst 25976 508 25971 26343 26341
+ 25965 26021
+ 25963 26345
+ 25962 26346
+ 64 26347
+ 17 26348
+ 17 1992
+ 25986 26350
+ 25984 26351
+ 25983 26352
+ 13568 26353
+ 112 26354
= 26355 1
+ 17 26347
+ 64 26357
+ 112 26353
+ 13568 26359
= 26360 13570
= 26359 1
+ 17 26346
+ 25962 26363
+ 112 26352
+ 25983 26365
= 26366 26004
= 26365 1
+ 17 26345
+ 25963 26369
+ 112 26351
+ 25984 26371
= 26372 26011
= 26371 1
+ 25965 26022
+ 112 26350
+ 25986 26376
= 26377 26018
refl 26375
law 26379
subst 26378 26022 25967 26027 26380
+ 112 26018
+ 25986 113
= 26382 26383
spec 4668 25965 4669
spec 26384 26021 26385
subst 26374 26375 25968 26381 26386
refl 26370
law 26388
subst 26373 26369 25968 26387 26389
+ 112 26011
+ 25984 113
= 26391 26392
spec 4668 25963 4669
spec 26393 26345 26394
subst 26368 26370 25969 26390 26395
refl 26364
law 26397
subst 26367 26363 25969 26396 26398
+ 112 26004
+ 25983 113
= 26400 26401
spec 4668 25962 4669
spec 26402 26346 26403
subst 26362 26364 25970 26399 26404
refl 26358
law 26406
subst 26361 26357 25970 26405 26407
+ 112 13570
+ 13568 113
= 26409 26410
spec 4668 64 4669
spec 26411 26347 26412
subst 26356 26358 25971 26408 26413
= 25960 113
= 25959 1
+ 1 1306
+ 51 26417
* 26418 26021
+ 5 4529
+ 51 26420
* 26421 26350
= 26422 1
+ 25962 26132
+ 64 26424
+ 26021 26425
+ 25983 26134
+ 13568 26427
+ 26350 26428
= 26429 1
+ 25965 13837
+ 25963 26431
+ 25962 26432
+ 64 26433
+ 5 26434
+ 25986 1992
+ 25984 26436
+ 25983 26437
+ 13568 26438
+ 17 26439
= 26440 1
+ 5 26433
+ 64 26442
+ 17 26438
+ 13568 26444
= 26445 13570
= 26444 1
+ 5 26432
+ 25962 26448
+ 17 26437
+ 25983 26450
= 26451 26004
= 26450 1
+ 5 26431
+ 25963 26454
+ 17 26436
+ 25984 26456
= 26457 26011
+ 17 26018
+ 25986 25
= 26459 26460
spec 25656 25965 25657
spec 26461 13837 26462
refl 26455
law 26464
subst 26458 26454 26345 26463 26465
+ 17 26011
+ 25984 25
= 26467 26468
spec 25656 25963 25657
spec 26469 26431 26470
subst 26453 26455 26346 26466 26471
refl 26449
law 26473
subst 26452 26448 26346 26472 26474
+ 17 26004
+ 25983 25
= 26476 26477
spec 25656 25962 25657
spec 26478 26432 26479
subst 26447 26449 26347 26475 26480
refl 26443
law 26482
subst 26446 26442 26347 26481 26483
+ 17 13570
+ 13568 25
= 26485 26486
spec 25656 64 25657
spec 26487 26433 26488
subst 26441 26443 26348 26484 26489
+ 13837 26425
+ 5 26491
+ 1992 26428
+ 17 26493
= 26494 25
= 26493 1
+ 13837 26424
+ 64 26497
+ 1992 26427
+ 13568 26499
= 26500 13570
= 26499 1
+ 13837 26132
+ 25962 26503
+ 1992 26134
+ 25983 26505
= 26506 26004
= 26505 1
+ 13837 25965
+ 25963 26509
+ 1992 25986
+ 25984 26511
= 26512 26011
spec 26034 25965 26035
refl 26510
law 26515
subst 26513 26509 26431 26514 26516
+ 1992 26011
+ 25984 26032
= 26518 26519
+ 11061 8
+ 11061 1
+ 5 26522
= 26521 26523
all 26524
spec 34 13837 2918
spec 26525 25963 26526
spec 26520 25965 26527
subst 26508 26510 26432 26517 26528
refl 26504
law 26530
subst 26507 26503 26432 26529 26531
+ 1992 26004
+ 25983 26032
= 26533 26534
spec 26525 25962 26526
spec 26535 26132 26536
subst 26502 26504 26433 26532 26537
refl 26498
law 26539
subst 26501 26497 26433 26538 26540
+ 1992 13570
+ 13568 26032
= 26542 26543
spec 26525 64 26526
spec 26544 26424 26545
subst 26496 26498 26434 26541 26546
refl 26492
law 26548
subst 26495 26491 26434 26547 26549
+ 26350 1
+ 17 26032
= 26551 26552
spec 25394 13837 25395
spec 26553 26425 26554
subst 26430 26492 26435 26550 26555
subst 26430 26435 26348 26490 26556
* 51 26021
* 26417 26021
+ 26558 26559
* 51 26350
* 26420 26350
+ 26561 26562
= 26563 1
+ 26021 26559
+ 26350 26562
= 26566 26551
= 26562 1
+ 25962 25965
+ 26303 26569
+ 25983 25986
+ 26305 26571
= 26572 1
+ 25963 26569
+ 64 26574
+ 25984 26571
+ 13568 26576
= 26577 13570
+ 25984 26004
+ 25983 26011
= 26579 26580
+ 26069 1
+ 5 26582
= 26072 26583
all 26584
spec 34 25963 2918
spec 26585 25962 26586
spec 26581 25965 26587
refl 26575
law 26589
subst 26578 26574 26424 26588 26590
spec 26308 26569 26309
subst 26573 26575 26425 26591 26592
* 1306 26021
+ 26313 26594
* 5 26350
* 4529 26350
+ 26596 26597
= 26598 1
+ 26303 26594
+ 26305 26597
= 26601 26306
= 26597 1
* 1306 5
* 1306 13837
+ 26604 26605
* 4529 17
* 4529 1992
+ 26607 26608
= 26609 1
+ 25962 26605
+ 25983 26608
= 26612 26004
= 26608 1
* 112 13837
* 1 26615
* 127 1992
* 5 26617
= 26618 59
= 26617 1
* 406 112
* 1437 127
= 26622 4537
refl 26621
law 26624
subst 26623 406 13837 26322 26625
= 1 26622
* 1437 1
* 127 311
= 26628 26629
spec 4552 17 4553
spec 26630 112 26631
subst 26627 26621 26615 26632 26625
subst 26620 26621 26176 26626 26633
subst 26620 26176 25964 26185 26634
refl 26616
law 26636
subst 26619 26615 25964 26635 26637
spec 4532 13837 4534
subst 26614 26616 25965 26638 26639
refl 26611
law 26641
subst 26613 26605 25965 26640 26642
+ 1 26608
= 26609 26644
= 26607 1
* 1 148
* 5 146
= 26648 59
refl 26647
law 26650
subst 26649 148 14026 16107 26651
spec 4532 5 4534
subst 26646 26647 25962 26652 26653
refl 26606
law 26655
subst 26645 26604 25962 26654 26656
subst 26610 26611 26569 26643 26657
* 4529 25
+ 26607 4530
= 26659 26660
* 17 252
* 26662 8
* 26662 5
* 26662 1
+ 26664 26665
= 26663 26666
all 26667
spec 74 1306 2918
spec 26668 5 26669
spec 26661 13837 26670
subst 26603 26606 26569 26658 26671
refl 26600
law 26673
subst 26602 26594 26569 26672 26674
+ 1 26597
= 26598 26676
refl 26595
law 26678
subst 26677 26313 26303 26318 26679
subst 26599 26600 26570 26675 26680
* 26420 1
+ 59 4530
= 26682 26683
spec 79 1306 13528
spec 26684 26021 26685
subst 26568 26595 26570 26681 26686
subst 26568 26570 26425 26593 26687
refl 26565
law 26689
subst 26567 26559 26425 26688 26690
+ 1 26562
= 26563 26692
= 26561 1
* 51 13837
+ 218 26695
* 51 1992
+ 2525 26697
= 26698 1
+ 5 26695
+ 17 26697
= 26701 25
spec 56 13837 2918
refl 26700
law 26704
subst 26702 26695 13837 26703 26705
+ 1 26697
= 26698 26707
refl 26696
law 26709
subst 26708 218 5 13603 26710
subst 26699 26700 26021 26706 26711
* 51 25
+ 2525 55
= 26713 26714
* 51 8
+ 218 55
= 26716 26717
all 26718
spec 74 51 2918
spec 26719 5 26720
spec 26715 13837 26721
subst 26694 26696 26021 26712 26722
refl 26560
law 26724
subst 26693 26558 26021 26723 26725
subst 26564 26565 26426 26691 26726
* 26421 1
+ 55 26682
= 26728 26729
spec 10095 26417 10096
spec 26730 26021 26731
subst 26423 26560 26426 26727 26732
subst 26423 26426 26348 26557 26733
* 26418 502
* 26421 1438
= 26736 26728
refl 26735
law 26738
subst 26737 502 26021 26326 26739
* 1 1438
= 25959 26741
= 723 1
+ 26417 51
+ 26420 51
= 26745 1
+ 51 1306
+ 1 26747
spec 8371 1306 8373
+ 1306 51
+ 1 26750
+ 4529 51
+ 5 26752
= 26753 8
+ 4529 1
+ 1 4529
= 26755 26756
spec 15 1306 2918
spec 26757 51 26758
refl 26751
law 26760
subst 26754 26750 26747 26759 26761
+ 26420 1
+ 5 26755
= 26763 26764
spec 22 1306 25434
spec 26765 51 26766
subst 26746 26751 26748 26762 26767
subst 26746 26748 26418 26749 26768
s 26417
= 1 26745
+ 26417 0
s 26772
+ 26420 0
s 26774
= 26775 193
add0 26417
law 26777
refl 26773
law 26779
subst 26776 26772 26417 26778 26780
addS 26417 0
law 26782
subst 26746 26773 26770 26781 26783
refl 26744
law 26785
subst 26771 26744 26770 26784 26786
= 723 193
= 625 1
* 4604 1
* 4660 5
= 26791 1
+ 55 311
+ 218 1443
= 26794 1
+ 1 311
+ 5 1443
= 26797 8
refl 26796
law 26799
subst 26798 311 1306 4540 26800
+ 1 1443
= 26794 26802
refl 26793
law 26804
subst 26803 55 1 11585 26805
subst 26795 26796 26417 26801 26806
spec 16261 1 16262
subst 26792 26793 26417 26807 26808
= 625 64
refl 361
law 26811
subst 26810 356 4604 16281 26812
subst 26789 26790 26417 26809 26813
refl 501
law 26815
subst 26788 361 26417 26814 26816
subst 26743 26770 26744 26787 26817
subst 26743 26744 26418 26769 26818
refl 503
law 26820
subst 26742 501 26418 26819 26821
subst 26416 26735 26419 26740 26822
subst 26416 26419 26348 26734 26823
refl 504
law 26825
subst 26415 503 26348 26824 26826
subst 25961 26349 25971 26414 26827
subst 25961 25971 508 26344 26828
gen 26829
gen 26830
gen 26831
gen 26832
mp 513 25958 26833
intro 26834
imp 480 24924
all 26836
imp 26837 89
all 26838
imp 26839 89
imp 204 26840
all 26841
spec 26841 1 2918
mp 92 26843 15892
intro 26844
imp 360 24924
all 26846
imp 26847 89
all 26848
imp 26849 89
imp 436 26850
imp 26841 26851
all 26852
= 7 0
imp 26854 89
all 26855
imp 26856 89
imp 26857 491
all 26858
imp 26859 89
all 26860
imp 26861 89
imp 97 26862
ind 26841
s 18337
* 26865 1
* 238 0
s 26867
= 26866 26868
imp 26869 89
all 26870
imp 26871 89
imp 26857 26872
all 26873
spec 26860 0 2918
imp 97 186
imp 236 26876
spec 21838 0 21839
spec 26877 1 26878
mp 26857 26879 2918
mp 97 26880 4970
mp 180 21833 26881
intro 26882
dne 26883
intro 26884
gen 26885
mp 26874 26875 26886
intro 26887
intro 26888
mp 26863 26864 26889
mp 436 13968 2918
mp 204 2918 26891
* 7080 17
s 26893
= 24934 26894
imp 26895 89
all 26896
imp 26897 89
imp 22008 26898
all 26899
imp 26900 89
all 26901
imp 26902 89
* 441 5
= 26904 25099
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
all 26909
* 571 5
= 26911 25110
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
all 26916
imp 26917 89
imp 914 26918
imp 17414 26919
imp 23711 26920
imp 2009 26921
imp 1634 23749
imp 302 26923
all 26924
* 742 5
s 25135
= 26926 26927
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 436 26934
imp 23826 26935
imp 26925 26936
imp 7846 26937
all 26938
= 59 747
imp 26940 89
all 26941
imp 26942 89
imp 421 26943
imp 302 26944
all 26945
* 775 5
* 23025 1
s 26948
= 26947 26949
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
imp 436 26956
imp 432 26957
imp 26946 26958
imp 7850 26959
all 26960
all 26961
spec 457 112 2918
spec 26962 17 26963
spec 26939 17 26964
spec 26922 5 26965
mp 417 26966 2918
mp 428 26967 2918
mp 17410 26968 17441
mp 797 26969 2918
* 20738 17
s 26971
= 25244 26972
imp 26973 89
all 26974
imp 26975 89
imp 22023 26976
all 26977
imp 26978 89
all 26979
imp 26980 89
= 7 846
imp 26982 89
all 26983
imp 26984 89
* 23949 1
* 20767 17
s 26987
= 26986 26988
imp 26989 89
all 26990
imp 26991 89
imp 26985 26992
all 26993
imp 26994 89
all 26995
imp 26996 89
* 127 26972
+ 26998 17
* 20738 26999
s 27000
= 25244 27001
imp 27002 89
all 27003
imp 27004 89
imp 22023 27005
all 27006
* 17 25099
+ 27008 1
spec 26995 27009 2918
* 775 1
= 27011 5
imp 27012 89
all 27013
imp 27014 89
s 25318
* 24983 27016
* 112 27016
+ 27018 5
* 7080 27019
s 27020
= 1 27001
* 20738 1
s 27023
* 127 27024
+ 27025 1
* 20738 27026
s 27027
* 25218 27024
= 27028 27029
* 20767 1
s 27031
* 5 27032
+ 27033 1
* 20767 27034
s 27035
* 20767 5
s 27037
* 27038 27032
= 27036 27039
all 27040
spec 468 7080 2918
spec 27041 112 27042
spec 27030 5 27043
refl 27021
law 27045
subst 27022 27021 27017 27044 27046
imp 7389 89
* 25218 26972
= 25244 27049
imp 27050 89
all 27051
imp 27052 89
* 20767 252
s 27054
= 27011 27055
imp 27056 89
all 27057
imp 27058 89
* 27055 5
= 27011 27060
imp 27061 89
all 27062
imp 27063 89
imp 27059 27064
= 25179 17
imp 27066 89
all 27067
imp 27068 89
= 25179 69
imp 27070 89
all 27071
imp 27072 89
imp 27069 27073
all 27074
* 193 569
s 27076
spec 322 27077 2918
spec 27075 24983 27078
spec 27065 27016 27079
= 26986 27055
imp 27081 89
all 27082
imp 27083 89
imp 7568 27084
spec 27085 1 2918
spec 209 127 24878
spec 325 1 2918
spec 324 127 27088
mp 22023 27089 2918
mp 7813 27087 27090
mp 27048 27091 2918
mp 1041 27086 27092
mp 25248 27080 27093
mp 27053 2918 27094
intro 27095
* 20767 112
s 27097
* 27055 27098
= 26986 27099
imp 27100 89
all 27101
imp 27102 89
subst 3599 1 127 2918 3601
s 11101
* 27105 1
= 27106 5
imp 27107 89
all 27108
imp 27109 89
* 27016 24983
= 1 27049
* 25218 1
* 1 25218
= 27113 27114
spec 66 24983 2918
spec 27115 27016 27116
refl 27017
law 27118
subst 27112 27017 27111 27117 27119
* 22995 1
= 27121 26972
imp 27122 89
all 27123
imp 27124 89
= 27106 27098
imp 27126 89
all 27127
imp 27128 89
* 27098 5
= 27106 27130
imp 27131 89
all 27132
imp 27133 89
imp 27129 27134
s 11132
* 27136 1
= 27137 17
imp 27138 89
all 27139
imp 27140 89
= 27137 69
imp 27142 89
all 27143
imp 27144 89
imp 27141 27145
all 27146
spec 322 22967 2918
spec 27147 27016 27148
spec 27135 24983 27149
* 22967 17
= 27151 27016
spec 27123 17 2918
mp 27152 27153 2918
intro 27154
mp 27125 27150 27155
subst 27110 27111 27017 27120 27156
subst 27103 127 1 27104 27157
mp 27053 2918 27158
intro 27159
mp 27048 27096 27160
intro 27161
dne 27162
subst 27015 27017 27021 27047 27163
intro 27164
gen 27165
mp 27007 27010 27166
intro 27167
mp 26997 2918 27168
intro 27169
gen 27170
mp 26907 2918 27171
intro 27172
dne 27173
mp 26981 2918 27174
intro 27175
gen 27176
mp 26910 26970 27177
intro 27178
dne 27179
mp 26903 2918 27180
intro 27181
gen 27182
mp 26839 26892 27183
intro 27184
dne 27185
intro 27186
intro 27187
gen 27188
mp 26853 26890 27189
mp 26842 26845 27190
intro 27191
intro 27192
gen 27193
gen 27194
mp 500 26835 27195
intro 27196
* 17 16064
+ 27198 5
* 112 27199
s 27200
= 27201 1
* 5 1982
* 1 27203
+ 13531 13568
+ 27204 27205
+ 51 27206
s 406
* 27208 16064
= 1 27209
= 27209 1
+ 51 13568
+ 51 13531
* 27212 27213
+ 51 13837
* 27215 16098
= 27216 1
+ 27204 13568
+ 27213 27218
* 5 25964
+ 27220 13837
+ 16098 27221
= 27222 1
+ 13531 27218
+ 51 27224
+ 14026 27221
+ 51 27226
= 27227 289
+ 27220 1
+ 14026 27229
+ 27220 14042
= 27230 27231
spec 14162 27204 14163
spec 27232 13568 27233
refl 27225
law 27235
subst 27228 27224 27206 27234 27236
+ 16098 1
+ 51 14042
= 27238 27239
spec 8334 13531 8335
spec 27240 27218 27241
subst 27223 27225 27207 27237 27242
* 51 27213
* 13568 27213
+ 27244 27245
* 51 16098
* 13837 16098
+ 27247 27248
= 27249 1
+ 27213 27245
+ 16098 27248
= 27252 27238
= 27248 1
+ 13568 27204
spec 17627 27204 17628
* 13568 13531
+ 26243 27257
* 13837 51
* 13837 14026
+ 27259 27260
= 27261 1
+ 13568 27257
+ 13837 27260
= 27264 13839
= 27260 1
* 1 1982
* 5 27267
* 5 13637
* 17 27269
= 27270 1
* 64 1982
spec 26252 1982 26253
* 59 1982
* 69 13637
* 1 13637
= 27275 27276
refl 27274
law 27278
subst 27277 59 64 13574 27279
= 1 27275
* 148 1
* 112 59
= 27282 27283
all 27284
spec 86 5 2918
spec 27285 1 27286
spec 84 1982 27287
subst 27281 27274 27268 27288 27279
subst 27271 27274 27272 27280 27289
subst 27271 27272 27204 27273 27290
* 17 13531
* 5 27292
* 112 14026
* 17 27294
= 27295 70
= 27294 1
* 13531 17
* 14026 1
* 5 311
= 27299 27300
spec 85 17 4533
spec 27301 17 27302
* 70 17
* 148 112
= 27305 1306
refl 27304
law 27307
subst 27306 70 13531 14099 27308
= 1 27305
spec 10045 1 10046
spec 27284 17 27311
subst 27310 27304 27292 27312 27308
subst 27297 27304 27298 27309 27313
subst 27297 27298 27267 27303 27314
refl 27293
law 27316
subst 27296 27292 27267 27315 27317
* 17 311
= 26270 27319
spec 27285 17 27286
spec 27320 13531 27321
subst 27266 27293 27268 27318 27322
subst 27266 27268 27204 27291 27323
refl 27263
law 27325
subst 27265 27257 27204 27324 27326
+ 1 27260
= 27261 27328
spec 53 13568 2918
refl 27258
law 27331
subst 27329 26243 13568 27330 27332
subst 27262 27263 27255 27327 27333
* 13837 289
+ 27259 26270
= 27335 27336
* 1992 8
+ 1993 26181
= 27338 27339
all 27340
spec 74 13568 2918
spec 27341 51 27342
spec 27337 13531 27343
subst 27254 27258 27255 27334 27344
subst 27254 27255 27218 27256 27345
refl 27251
law 27347
subst 27253 27245 27218 27346 27348
+ 1 27248
= 27249 27350
= 27247 1
* 51 13531
+ 16509 27353
* 51 14026
+ 16509 27355
= 27356 1
+ 51 27353
+ 51 27355
= 27359 289
spec 56 13531 2918
refl 27358
law 27362
subst 27360 27353 13531 27361 27363
+ 1 27355
= 27356 27365
refl 27354
law 27367
subst 27366 16509 51 16510 27368
subst 27357 27358 27213 27364 27369
* 51 289
+ 16509 55
= 27371 27372
spec 26719 51 26720
spec 27373 13531 27374
subst 27352 27354 27213 27370 27375
refl 27246
law 27377
subst 27351 27244 27213 27376 27378
subst 27250 27251 27219 27349 27379
* 27215 1
+ 55 26270
= 27381 27382
spec 10095 13568 10096
spec 27383 27213 27384
subst 27217 27246 27219 27380 27385
subst 27217 27219 27207 27243 27386
* 27212 459
* 27215 16064
= 27389 27381
= 16064 1
+ 13531 51
+ 1 14026
= 14042 27393
spec 15 13531 2918
spec 27394 51 27395
s 13531
= 1 16101
= 16101 1
+ 13531 0
s 27400
= 16118 193
add0 13531
law 27403
refl 27401
law 27405
subst 27402 27400 13531 27404 27406
addS 13531 0
law 27408
subst 27399 27401 27397 27407 27409
refl 27392
law 27411
subst 27398 27392 27397 27410 27412
= 16064 193
refl 459
law 27415
subst 27414 70 13531 14099 27416
subst 27391 27397 27392 27413 27417
subst 27391 27392 27213 27396 27418
refl 27388
law 27420
subst 27390 459 27213 27419 27421
* 1 16064
= 27209 27423
= 27208 1
+ 13568 51
spec 17627 51 17628
s 13568
+ 13837 51
= 1 27429
= 27429 1
+ 13568 0
s 27432
+ 13837 0
s 27434
= 27435 193
add0 13568
law 27437
refl 27433
law 27439
subst 27436 27432 13568 27438 27440
addS 13568 0
law 27442
subst 27431 27433 27428 27441 27443
refl 27426
law 27445
subst 27430 27426 27428 27444 27446
= 27208 193
refl 464
law 27449
subst 27448 69 13568 17621 27450
subst 27425 27428 27426 27447 27451
subst 27425 27426 27212 27427 27452
refl 465
law 27454
subst 27424 464 27212 27453 27455
subst 27211 27388 27214 27422 27456
subst 27211 27214 27207 27387 27457
subst 27210 465 27207 27458 27455
+ 27206 51
+ 14026 13837
+ 27220 27461
+ 27462 51
= 27463 1
+ 51 27205
+ 27204 27465
+ 27220 289
+ 51 27229
= 27467 27468
* 17 25985
+ 27470 8
+ 27470 1
+ 5 27472
= 27471 27473
all 27474
spec 34 27204 2918
spec 27475 51 27476
spec 27469 27205 27477
+ 27205 51
+ 27204 27479
+ 27461 51
+ 27220 27481
= 27482 27229
= 27481 1
+ 13531 27212
+ 14026 289
= 27486 27239
spec 14162 51 14163
spec 27487 13568 27488
+ 13531 27426
+ 14026 27429
= 27491 14042
refl 27490
law 27493
subst 27492 27426 27212 27427 27494
+ 27461 1
+ 14026 13839
= 27496 27497
spec 14215 13568 14216
spec 27498 51 27499
subst 27484 27490 27485 27495 27500
subst 27484 27485 27465 27489 27501
refl 27480
law 27503
subst 27483 27479 27465 27502 27504
+ 27462 1
+ 27220 27496
= 27506 27507
+ 27470 5
+ 27509 1
= 27510 27471
all 27511
spec 23 27204 2918
spec 27512 27205 27513
spec 27508 51 27514
subst 27464 27480 27466 27505 27515
subst 27464 27466 27207 27478 27516
s 27206
= 1 27463
+ 27206 0
s 27520
+ 27462 0
s 27522
= 27523 193
add0 27206
law 27525
refl 27521
law 27527
subst 27524 27520 27206 27526 27528
addS 27206 0
law 27530
subst 27464 27521 27518 27529 27531
refl 27460
law 27533
subst 27519 27460 27518 27532 27534
= 27201 193
= 27200 1
* 1 13568
+ 27538 5
+ 1 27539
* 17 27540
* 5 13837
+ 27542 17
+ 5 27543
* 112 27544
= 27545 1
* 17 27539
+ 70 27547
* 112 27543
+ 148 27549
= 27550 1
+ 13531 27547
+ 14026 27549
= 27553 14042
= 27549 1
* 17 27538
+ 27556 69
* 112 27542
+ 27558 406
= 27559 1
+ 27204 69
+ 27220 406
= 27562 27229
refl 27561
law 27564
subst 27563 69 13568 17621 27565
= 27559 17735
= 27558 1
* 17 13568
* 1 27569
* 5 26615
= 27571 59
= 26615 1
* 13568 17
spec 27320 17 27321
* 69 17
= 26621 1306
refl 27576
law 27578
subst 27577 69 13568 17621 27579
= 1 26621
* 406 1
* 112 70
= 27582 27583
spec 10045 5 10046
spec 27584 17 27585
subst 27581 27576 27569 27586 27579
subst 27573 27576 27574 27580 27587
subst 27573 27574 27203 27575 27588
refl 27570
law 27590
subst 27572 27569 27203 27589 27591
* 13531 13568
spec 27301 13568 27302
* 70 13568
* 148 13837
= 27596 25963
refl 27595
law 27598
subst 27597 70 13531 14099 27599
= 1 27596
spec 27284 13568 27311
subst 27601 27595 27556 27602 27599
subst 27568 27595 27593 27600 27603
subst 27568 27593 27570 27594 27604
subst 27568 27570 27204 27592 27605
refl 27557
law 27607
subst 27567 27556 27204 27606 27608
subst 27560 27561 27218 27566 27609
+ 27542 1
* 112 27611
+ 27558 311
= 27612 27613
spec 14106 27538 14107
spec 27614 5 27615
subst 27555 27557 27218 27610 27616
refl 27552
law 27618
subst 27554 27547 27218 27617 27619
+ 1 27549
= 27550 27621
refl 27548
law 27623
subst 27622 70 13531 14099 27624
subst 27551 27552 27224 27620 27625
spec 13780 27539 14108
subst 27546 27548 27224 27626 27627
subst 27546 27224 27206 27234 27628
= 27200 311
= 27199 1
+ 27539 1
+ 27543 5
= 27633 1
+ 27538 13
+ 27542 8
+ 5 27611
= 27636 27637
* 17 1992
+ 27639 8
+ 27639 1
+ 5 27641
= 27640 27642
all 27643
spec 34 27538 2918
spec 27644 1 27645
spec 27638 5 27646
+ 27538 8
+ 27542 18
= 27649 27611
refl 27648
law 27651
subst 27650 8 13 13811 27652
+ 27543 1
+ 27542 25
= 27654 27655
+ 27639 5
+ 27657 1
= 27658 27640
all 27659
spec 23 27538 2918
spec 27660 5 27661
spec 27656 1 27662
subst 27634 27648 27635 27653 27663
subst 27634 27635 27540 27647 27664
= 27199 13
= 27198 1
* 5 27213
* 17 16098
= 27669 1
+ 5 27538
spec 13357 27538 13358
* 5 13531
+ 1680 27673
* 17 14026
+ 17727 27675
= 27676 1
+ 5 27673
+ 17 27675
= 27679 25
= 27675 1
* 64 17
spec 26252 17 26253
* 59 17
* 69 112
= 27685 1306
refl 27684
law 27687
subst 27686 59 64 13574 27688
= 1 27685
spec 84 17 27287
subst 27690 27684 27673 27691 27688
subst 27681 27684 27682 27689 27692
subst 27681 27682 27538 27683 27693
refl 27678
law 27695
subst 27680 27673 27538 27694 27696
+ 1 27675
= 27676 27698
refl 27674
law 27700
subst 27699 1680 5 4306 27701
subst 27677 27678 27671 27697 27702
spec 25506 13531 25507
subst 27670 27674 27671 27703 27704
subst 27670 27671 27539 27672 27705
= 27198 70
refl 460
law 27708
subst 27707 459 27213 27419 27709
subst 27667 27668 27539 27706 27710
refl 461
law 27712
subst 27666 460 27539 27711 27713
subst 27631 27632 27540 27665 27714
refl 462
law 27716
subst 27630 461 27540 27715 27717
subst 27537 27541 27206 27629 27718
refl 463
law 27720
subst 27536 462 27206 27719 27721
subst 27202 27518 27460 27535 27722
subst 27202 27460 27207 27517 27723
subst 27202 27207 465 27459 27724
gen 27725
gen 27726
gen 27727
mp 469 27197 27728
intro 27729
* 22451 5
* 22967 1
s 27732
= 27731 27733
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
all 27738
imp 27739 89
= 58 252
imp 27741 89
all 27742
spec 23710 193 2918
spec 293 1 2918
mp 293 27744 27745
imp 692 186
imp 17689 27747
spec 21838 17 21839
spec 27748 112 27749
+ 193 5
= 27751 17
spec 478 5 2918
+ 6 17
= 27754 1
+ 51 13
+ 168 5
= 1 27757
= 27757 1
+ 4602 5
= 27760 1
+ 51 18
= 27762 289
refl 8332
law 27764
subst 27763 8 13 13811 27765
+ 4602 1
+ 51 25
= 27767 27768
spec 8334 5 8335
spec 27769 1 27770
subst 27761 8332 27756 27766 27771
= 27757 13
refl 7
law 27774
subst 27773 6 8330 17766 27775
subst 27759 8331 27756 27772 27776
subst 27758 7 27756 27777 27775
+ 289 5
spec 8333 5 8336
= 27754 42
refl 27751
law 27782
subst 27781 193 289 8362 27783
subst 27755 27779 27756 27780 27784
subst 27755 27756 7 27778 27785
subst 27755 7 17 2918 27786
mp 27752 27753 27787
intro 27788
mp 480 27750 27789
mp 2357 27790 2918
mp 914 27746 27791
* 23847 5
s 27121
= 27793 27794
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
* 22451 1
* 10354 10354
* 10354 27803
s 27804
= 27802 27805
imp 27806 89
all 27807
= 289 10354
imp 27809 89
all 27810
imp 27811 89
spec 404 437 2918
= 289 625
imp 27814 89
all 27815
imp 27816 89
imp 302 27817
imp 3075 27818
spec 309 168 2918
spec 27819 252 27820
mp 3000 27821 25077
mp 7846 27822 2918
mp 27812 27813 27823
* 620 747
s 27825
* 27826 5
s 27106
= 27827 27828
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
all 27833
imp 27834 89
* 618 23846
* 16027 27836
+ 27837 5
* 23847 27838
= 27839 27794
imp 27840 89
all 27841
imp 27842 89
* 356 10354
* 1699 27844
+ 27845 1
spec 27833 27846 2918
* 22451 27846
* 22967 27845
s 27849
= 27848 27850
spec 27841 27845 2918
= 27839 1
* 22451 27845
+ 27854 27802
* 23847 27837
+ 27856 27793
= 27857 1
+ 27854 27805
* 23846 23846
* 23846 27860
s 27861
+ 27856 27862
= 27863 1
* 570 27845
s 27865
+ 27854 27866
* 7113 27837
s 27868
+ 27856 27869
= 27870 1
+ 22451 570
* 27872 27845
s 27873
+ 23847 7113
* 27875 27837
s 27876
* 1 27837
s 27878
= 27877 27879
= 1 22995
= 22995 1
+ 356 168
* 27883 569
s 27884
+ 618 356
* 27886 576
s 27887
= 27888 1
+ 10354 570
s 27890
= 1 27875
+ 23847 1
+ 23846 1
s 27894
= 27893 27895
spec 11 10354 2918
spec 27896 570 27897
refl 27872
law 27899
subst 27892 27872 27891 27898 27900
= 27888 193
* 27886 1
+ 628 361
= 27903 27904
+ 620 5
* 27906 1
+ 24388 59
= 27907 27908
all 27909
spec 80 356 2918
spec 27910 168 27911
spec 27905 569 27912
refl 27885
law 27914
subst 27902 27884 27890 27913 27915
subst 27889 27891 27872 27901 27916
s 4423
= 22995 27918
s 8436
= 1 27886
addS 356 17
law 27922
refl 27883
law 27924
subst 27921 27883 27920 27923 27925
= 620 193
+ 618 112
= 1 27928
refl 8436
law 27930
subst 27929 8436 127 2918 27931
refl 618
law 27933
subst 27927 127 8436 27932 27934
subst 11597 27920 27883 27926 27935
refl 22967
law 27937
subst 27919 618 27883 27936 27938
subst 27882 27885 27872 27917 27939
subst 27881 22967 27872 27940 27938
refl 27874
law 27942
subst 27880 27872 22967 27941 27943
+ 27854 27865
s 27945
+ 27856 27868
s 27947
= 27948 193
= 1 27876
* 27875 1
* 23847 1
* 7113 1
+ 27952 27953
= 27951 27954
+ 27826 5
* 27956 1
* 27826 1
+ 27958 59
= 27957 27959
all 27960
spec 80 22451 2918
spec 27961 570 27962
spec 27955 27845 27963
refl 27873
law 27965
subst 27950 27873 27945 27964 27966
refl 27946
law 27968
subst 27949 27945 27873 27967 27969
addS 27854 27865
law 27971
subst 27871 27946 27874 27970 27972
subst 27871 27874 27850 27944 27973
+ 27856 193
= 27863 27975
= 1 27868
= 27868 1
* 168 1699
* 569 27844
* 27979 27980
* 576 27836
* 1 27982
= 27983 27861
* 356 16027
= 1 27985
= 27985 1
* 356 18349
* 356 17
* 618 27989
= 27990 628
refl 27988
law 27992
subst 27991 18349 569 2918 27993
+ 27542 14026
+ 13568 27995
+ 5 27996
= 1 27990
= 27990 1
+ 5 13568
* 4604 28000
* 4660 25966
= 28002 1
+ 28000 27995
+ 25966 1
+ 17 13839
= 28005 28006
spec 25394 13568 25395
spec 28007 27995 28008
* 51 28000
* 112 28000
+ 28010 28011
* 51 25966
* 127 25966
+ 28013 28014
= 28015 1
+ 28000 28011
+ 25966 28014
= 28018 28005
= 28014 1
+ 14026 27542
spec 16103 27542 16104
* 112 13568
+ 148 28023
* 127 13837
+ 146 28025
= 28026 1
+ 14026 28023
+ 14157 28025
= 28029 14159
= 28025 1
* 5 406
* 17 1437
= 28033 70
refl 28032
law 28035
subst 28034 406 13837 26322 28036
* 14026 17
* 14157 1
* 17 3638
= 28039 28040
spec 27285 112 27286
spec 28041 17 28042
* 148 17
* 146 112
= 28045 1306
refl 28044
law 28047
subst 28046 148 14026 16107 28048
= 1 28045
* 146 1
* 127 70
= 28051 28052
spec 4552 5 4553
spec 28053 17 28054
subst 28050 28044 28023 28055 28048
subst 28031 28044 28038 28049 28056
subst 28031 28038 28032 28043 28057
subst 28031 28032 27542 28037 28058
refl 28028
law 28060
subst 28030 28023 27542 28059 28061
+ 1 28025
= 28026 28063
refl 28024
law 28065
subst 28064 148 14026 16107 28066
subst 28027 28028 28021 28062 28067
* 127 25
+ 146 3638
= 28069 28070
* 252 8
+ 4548 3643
= 28072 28073
all 28074
spec 74 112 2918
spec 28075 5 28076
spec 28071 13568 28077
subst 28020 28024 28021 28068 28078
subst 28020 28021 27995 28022 28079
refl 28017
law 28081
subst 28019 28011 27995 28080 28082
+ 1 28014
= 28015 28084
= 28013 1
* 51 13568
+ 218 28087
+ 2525 26695
= 28089 1
+ 5 28087
+ 17 26695
= 28092 25
spec 56 13568 2918
refl 28091
law 28095
subst 28093 28087 13568 28094 28096
+ 1 26695
= 28089 28098
refl 28088
law 28100
subst 28099 218 5 13603 28101
subst 28090 28091 28000 28097 28102
spec 26715 13568 26721
subst 28086 28088 28000 28103 28104
refl 28012
law 28106
subst 28085 28010 28000 28105 28107
subst 28016 28017 28004 28083 28108
spec 16261 28000 16262
subst 28003 28012 28004 28109 28110
subst 28003 28004 27997 28009 28111
* 4604 18349
* 4660 27989
= 28114 11568
= 27989 1
* 4602 5
* 4604 17
= 28118 1
+ 218 69
+ 2525 406
= 28121 1
+ 5 69
+ 17 406
= 28124 25
refl 28123
law 28126
subst 28125 69 13568 17621 28127
= 28121 17735
refl 28120
law 28130
subst 28129 218 5 13603 28131
subst 28122 28123 28000 28128 28132
= 26790 26793
spec 10095 17 10096
spec 28134 5 28135
subst 28119 28120 28000 28133 28136
= 27989 13531
refl 18349
law 28139
subst 28138 168 4602 4650 28140
subst 28116 28117 28000 28137 28141
refl 28113
law 28143
subst 28115 18349 28000 28142 28144
* 1 27989
= 27990 28146
subst 28147 356 4604 16281 27993
subst 27999 28113 28001 28145 28148
subst 27999 28001 27997 28112 28149
subst 27998 27988 27997 28150 27993
* 4602 16240
+ 17 14157
* 4604 28153
= 28154 1
+ 13568 27542
+ 16240 28156
+ 13837 27639
+ 28153 28158
= 28159 1
+ 14026 28156
+ 5 28161
+ 14157 28158
+ 17 28163
= 28164 25
= 28163 1
+ 13568 28021
+ 14157 27639
+ 13837 28168
= 28169 13839
refl 28167
law 28171
subst 28170 28021 27995 28022 28172
+ 14157 13839
+ 13837 14159
= 28174 28175
+ 854 8
+ 854 1
+ 5 28178
= 28177 28179
all 28180
spec 34 14026 2918
spec 28181 13568 28182
spec 28176 27542 28183
subst 28166 28167 27996 28173 28184
refl 28162
law 28186
subst 28165 28161 27996 28185 28187
+ 28153 1
+ 17 14159
= 28189 28190
spec 25394 14026 25395
spec 28191 28156 28192
subst 28160 28162 27997 28188 28193
* 51 16240
* 17 16240
+ 28195 28196
* 51 28153
* 112 28153
+ 28198 28199
= 28200 1
+ 16240 28196
+ 28153 28199
= 28203 28189
= 28199 1
+ 69 27675
* 112 14157
+ 406 28207
= 28208 1
+ 13568 27675
+ 13837 28207
= 28211 13839
= 28207 1
* 13568 112
spec 27320 112 27321
* 406 127
= 28216 4537
refl 27685
law 28218
subst 28217 69 13568 17621 28219
= 1 28216
spec 27584 112 27585
subst 28221 27685 27675 28222 28219
subst 28213 27685 28214 28220 28223
subst 28213 28214 27542 28215 28224
refl 28210
law 28226
subst 28212 27675 27542 28225 28227
+ 1 28207
= 28208 28229
refl 28206
law 28231
subst 28230 69 13568 17621 28232
subst 28209 28210 28156 28228 28233
* 112 25
+ 406 311
= 28235 28236
spec 14106 5 14107
spec 28237 14026 28238
subst 28205 28206 28156 28234 28239
refl 28202
law 28241
subst 28204 28196 28156 28240 28242
+ 1 28199
= 28200 28244
= 28198 1
+ 218 27355
* 51 14157
+ 2525 28248
= 28249 1
+ 5 27355
+ 17 28248
= 28252 25
spec 56 14026 2918
refl 28251
law 28255
subst 28253 27355 14026 28254 28256
+ 1 28248
= 28249 28258
refl 28247
law 28260
subst 28259 218 5 13603 28261
subst 28250 28251 16240 28257 28262
spec 26715 14026 26721
subst 28246 28247 16240 28263 28264
refl 28197
law 28266
subst 28245 28195 16240 28265 28267
subst 28201 28202 28157 28243 28268
spec 28134 16240 28135
subst 28155 28197 28157 28269 28270
subst 28155 28157 27997 28194 28271
* 4602 1699
* 4604 16027
= 28274 26790
refl 28273
law 28276
subst 28275 1699 16240 16285 28277
* 1 16027
= 27985 28279
refl 27979
law 28281
subst 28280 168 4602 4650 28282
subst 27987 28273 28152 28278 28283
subst 27987 28152 27997 28272 28284
subst 27987 27997 27988 28151 28285
subst 27987 27988 10354 27994 28286
subst 27986 27979 10354 28287 28282
* 23846 1
= 28289 27861
= 1 27982
= 27982 1
* 569 356
* 28293 10354
* 576 618
* 28295 23846
* 1 23846
= 28296 28297
spec 9652 356 9653
refl 28294
law 28300
subst 28298 28293 10354 28299 28301
= 1 28296
* 28295 1
* 576 628
= 28304 28305
spec 9799 356 9800
spec 28306 10354 28307
subst 28303 28294 27980 28308 28301
subst 28292 28294 27803 28302 28309
refl 27980
law 28311
subst 28291 27980 27803 28310 28312
refl 27804
law 28314
subst 28290 27803 27980 28313 28315
subst 27984 10354 27979 28288 28316
* 16027 1
* 7113 28318
* 27985 9651
= 28319 28320
* 22952 59
* 625 9662
= 28322 28323
all 28324
* 2670 59
* 1279 70
= 28326 28327
all 28328
all 28329
spec 412 168 2918
spec 28330 569 28331
spec 28325 1699 28332
spec 28321 27844 28333
subst 27978 27981 27804 28317 28334
refl 27865
law 28336
subst 27977 27865 27804 28335 28337
refl 27859
law 28339
subst 27976 27804 27865 28338 28340
subst 27864 27867 27850 27974 28341
+ 27856 1
= 27857 28343
refl 27855
law 28345
subst 28344 27802 27805 2918 28346
subst 27858 27859 27850 28342 28347
+ 27837 1
* 23847 28349
+ 27856 27952
= 28350 28351
* 27826 8
+ 27827 27958
= 28353 28354
all 28355
spec 74 22451 2918
spec 28356 27845 28357
spec 28352 1 28358
subst 27853 27855 27850 28348 28359
mp 27851 27852 28360
intro 28361
mp 27843 27847 28362
intro 28363
mp 27835 2918 28364
intro 28365
gen 28366
mp 27808 27824 28367
intro 28368
dne 28369
mp 27801 2918 28370
intro 28371
gen 28372
mp 27743 27792 28373
intro 28374
dne 28375
mp 27740 2918 28376
intro 28377
gen 28378
mp 435 2918 28379
intro 28380
dne 28381
intro 28382
intro 28383
intro 28384
intro 28385
gen 28386
gen 28387
gen 28388
gen 28389
mp 458 27730 28390
intro 28391
* 1437 69
= 28393 1
* 112 83
* 112 69
* 127 28396
= 28397 1
* 112 26251
* 146 148
= 1 28400
spec 28053 70 28054
refl 408
law 28403
subst 28401 408 28399 28402 28404
= 28397 3638
= 28396 1
* 17 148
= 1 28408
= 28408 1
= 28408 70
refl 26251
law 28412
subst 28411 70 13531 14099 28413
subst 28410 27673 27538 27694 28414
subst 28409 26251 27538 28415 28413
* 17 64
= 28023 1
* 1 69
= 28032 59
refl 28419
law 28421
subst 28420 69 13568 17621 28422
* 13531 5
spec 27301 5 27302
* 70 5
= 28044 13531
refl 28426
law 28428
subst 28427 70 13531 14099 28429
= 1 28044
spec 27284 5 27311
subst 28431 28426 28417 28432 28429
subst 28418 28426 28424 28430 28433
subst 28418 28424 28419 28425 28434
subst 28418 28419 27538 28423 28435
= 28396 311
refl 83
law 28438
subst 28437 59 64 13574 28439
subst 28407 28417 27538 28436 28440
subst 28407 27538 26251 28416 28441
refl 28395
law 28443
subst 28406 83 26251 28442 28444
subst 28398 28399 408 28405 28445
spec 26630 59 26631
subst 28394 28395 408 28446 28447
gen 28448
gen 28449
gen 28450
gen 28451
mp 413 28392 28452
intro 28453
* 17 1982
s 28455
= 18352 28456
imp 28457 89
all 28458
imp 28459 89
s 59
* 6 28461
= 28462 399
spec 28458 28461 2918
s 64
* 193 28465
* 1 13492
s 28467
= 28466 28468
* 6 5
s 28470
* 21111 28471
= 28472 1
+ 13492 28467
+ 13492 28474
+ 13492 28475
+ 1 28476
+ 1 28477
+ 1 28478
+ 51 28479
+ 51 28480
* 193 193
* 193 28482
s 28483
* 6 6
* 6 28485
s 28486
= 1 28487
= 28487 1
+ 28480 51
+ 397 398
+ 397 28491
+ 397 28492
+ 5 28493
+ 5 28494
+ 5 28495
+ 51 28496
+ 28497 51
= 28498 1
+ 28479 51
+ 51 28500
+ 28496 51
+ 51 28502
= 28503 289
= 28502 1
+ 51 28478
+ 1 28506
spec 8371 28478 8373
+ 28478 51
+ 1 28509
+ 28495 51
+ 5 28511
= 28512 8
= 28511 1
+ 51 28477
+ 1 28515
spec 8371 28477 8373
+ 28477 51
+ 1 28518
+ 28494 51
+ 5 28520
= 28521 8
= 28520 1
+ 51 28476
+ 1 28524
spec 8371 28476 8373
+ 28476 51
+ 1 28527
+ 28493 51
+ 5 28529
= 28530 8
= 28529 1
+ 51 28475
+ 13492 28533
+ 397 289
+ 51 13707
= 28535 28536
+ 5 13716
= 13754 28538
all 28539
spec 34 13492 2918
spec 28540 51 28541
spec 28537 28475 28542
+ 28475 51
+ 13492 28544
+ 28492 51
+ 397 28546
= 28547 13707
= 28546 1
+ 51 28474
+ 13492 28550
spec 28537 28474 28542
+ 28474 51
+ 13492 28553
+ 28491 51
+ 397 28555
= 28556 13707
= 28555 1
+ 51 28467
+ 13492 28559
spec 28537 28467 28542
+ 28467 51
+ 13492 28562
+ 398 51
+ 397 28564
= 28565 13707
+ 398 1
+ 1 398
= 28567 28568
spec 15 28467 2918
spec 28569 51 28570
refl 28563
law 28572
subst 28566 28562 28559 28571 28573
+ 28491 1
+ 397 28567
= 28575 28576
spec 13756 28467 13757
spec 28577 51 28578
subst 28558 28563 28560 28574 28579
subst 28558 28560 28550 28561 28580
refl 28554
law 28582
subst 28557 28553 28550 28581 28583
+ 28492 1
+ 397 28575
= 28585 28586
spec 13756 28474 13757
spec 28587 51 28588
subst 28549 28554 28551 28584 28589
subst 28549 28551 28533 28552 28590
refl 28545
law 28592
subst 28548 28544 28533 28591 28593
+ 28493 1
+ 397 28585
= 28595 28596
spec 13756 28475 13757
spec 28597 51 28598
subst 28532 28545 28534 28594 28599
subst 28532 28534 28524 28543 28600
refl 28528
law 28602
subst 28531 28527 28524 28601 28603
+ 28494 1
+ 5 28595
= 28605 28606
spec 22 28476 25434
spec 28607 51 28608
subst 28523 28528 28525 28604 28609
subst 28523 28525 28515 28526 28610
refl 28519
law 28612
subst 28522 28518 28515 28611 28613
+ 28495 1
+ 5 28605
= 28615 28616
spec 22 28477 25434
spec 28617 51 28618
subst 28514 28519 28516 28614 28619
subst 28514 28516 28506 28517 28620
refl 28510
law 28622
subst 28513 28509 28506 28621 28623
+ 28496 1
+ 5 28615
= 28625 28626
spec 22 28478 25434
spec 28627 51 28628
subst 28505 28510 28507 28624 28629
subst 28505 28507 28480 28508 28630
refl 28501
law 28632
subst 28504 28500 28480 28631 28633
+ 28497 1
+ 51 28625
= 28635 28636
spec 8334 28479 8335
spec 28637 51 28638
subst 28499 28501 28481 28634 28639
s 28480
= 1 28498
+ 28480 0
s 28643
+ 28497 0
s 28645
= 28646 193
add0 28480
law 28648
refl 28644
law 28650
subst 28647 28643 28480 28649 28651
addS 28480 0
law 28653
subst 28499 28644 28641 28652 28654
refl 28490
law 28656
subst 28642 28490 28641 28655 28657
= 28487 193
= 28486 1
+ 1 13492
+ 1 28661
+ 51 28662
* 289 28663
+ 5 397
+ 5 28665
+ 51 28666
* 8330 28667
= 28668 1
+ 1 28475
+ 28663 28670
+ 5 28492
+ 28667 28672
= 28673 1
+ 28662 28670
+ 51 28675
+ 28666 28672
+ 51 28677
= 28678 289
= 28677 1
+ 28661 28670
+ 1 28681
+ 28665 28672
+ 5 28683
= 28684 8
= 28683 1
+ 13492 28670
+ 1 28687
+ 397 28672
+ 5 28689
= 28690 8
+ 397 8
+ 5 13707
= 28692 28693
spec 28540 1 28541
spec 28694 28475 28695
refl 28688
law 28697
subst 28691 28687 28477 28696 28698
+ 28665 1
= 28700 28693
spec 22 13492 25434
spec 28701 28670 28702
subst 28686 28688 28478 28699 28703
refl 28682
law 28705
subst 28685 28681 28478 28704 28706
+ 28666 1
+ 5 28700
= 28708 28709
spec 22 28661 25434
spec 28710 28670 28711
subst 28680 28682 28479 28707 28712
refl 28676
law 28714
subst 28679 28675 28479 28713 28715
+ 28667 1
+ 51 28708
= 28717 28718
spec 8334 28662 8335
spec 28719 28670 28720
subst 28674 28676 28480 28716 28721
* 51 28663
* 1 28663
+ 28723 28724
* 51 28667
* 5 28667
+ 28726 28727
= 28728 1
+ 28663 28724
+ 28667 28727
= 28731 28717
= 28727 1
* 1 28662
+ 52 28734
* 5 28666
+ 1680 28736
= 28737 1
+ 1 28734
+ 5 28736
= 28740 8
= 28736 1
* 1 28661
+ 13492 28743
* 5 28665
+ 397 28745
= 28746 13707
spec 13793 13492 13795
refl 28744
law 28749
subst 28747 28743 28474 28748 28750
spec 13793 28661 13795
subst 28742 28744 28475 28751 28752
refl 28739
law 28754
subst 28741 28734 28475 28753 28755
+ 1 28736
= 28737 28757
refl 28735
law 28759
subst 28758 52 1 25534 28760
subst 28738 28739 28670 28756 28761
spec 25541 28662 25542
subst 28733 28735 28670 28762 28763
refl 28730
law 28765
subst 28732 28724 28670 28764 28766
+ 1 28727
= 28728 28768
= 28726 1
* 51 28662
+ 16509 28771
* 51 28666
+ 16509 28773
= 28774 1
+ 51 28771
+ 51 28773
= 28777 289
= 28773 1
* 51 28661
+ 55 28780
* 51 28665
+ 218 28782
= 28783 1
+ 1 28780
+ 5 28782
= 28786 8
= 28782 1
* 51 13492
+ 55 28789
* 51 397
+ 218 28791
= 28792 1
+ 1 28789
+ 5 28791
= 28795 8
spec 56 13492 2918
refl 28794
law 28798
subst 28796 28789 13492 28797 28799
+ 1 28791
= 28792 28801
refl 28790
law 28803
subst 28802 55 1 11585 28804
subst 28793 28794 28661 28800 28805
spec 26719 1 26720
spec 26718 13492 28807
subst 28788 28790 28661 28806 28808
refl 28785
law 28810
subst 28787 28780 28661 28809 28811
+ 1 28782
= 28783 28813
refl 28781
law 28815
subst 28814 55 1 11585 28816
subst 28784 28785 28662 28812 28817
spec 26718 28661 28807
subst 28779 28781 28662 28818 28819
refl 28776
law 28821
subst 28778 28771 28662 28820 28822
+ 1 28773
= 28774 28824
refl 28772
law 28826
subst 28825 16509 51 16510 28827
subst 28775 28776 28663 28823 28828
spec 27373 28662 27374
subst 28770 28772 28663 28829 28830
refl 28725
law 28832
subst 28769 28723 28663 28831 28833
subst 28729 28730 28671 28767 28834
spec 10095 1 10096
spec 10094 28663 28836
subst 28669 28725 28671 28835 28837
subst 28669 28671 28480 28722 28838
* 289 28482
* 8330 28485
= 28841 10092
= 28485 1
* 289 289
* 8330 8330
= 28845 1
+ 289 28661
spec 8333 28661 8336
* 1 289
+ 27371 28849
* 51 8330
* 5 8330
+ 28851 28852
= 28853 1
+ 289 28849
+ 8330 28852
= 28856 8331
= 28852 1
+ 52 13492
+ 1680 397
= 28860 13909
refl 28859
law 28862
subst 28861 52 1 25534 28863
spec 25541 1 25542
subst 28858 28859 28661 28864 28865
refl 28855
law 28867
subst 28857 28849 28661 28866 28868
+ 1 28852
= 28853 28870
= 28851 1
+ 16509 218
= 28873 1
+ 51 55
+ 51 218
= 28876 289
refl 28875
law 28878
subst 28877 55 1 11585 28879
= 28873 13544
refl 27372
law 28882
subst 28881 16509 51 16510 28883
subst 28874 28875 289 28880 28884
spec 27373 1 27374
subst 28872 27372 289 28885 28886
refl 28850
law 28888
subst 28871 27371 289 28887 28889
subst 28854 28855 28847 28869 28890
spec 10094 289 28836
subst 28846 28850 28847 28891 28892
subst 28846 28847 28663 28848 28893
* 289 193
* 8330 6
= 28896 10092
refl 28895
law 28898
subst 28897 193 289 8362 28899
* 1 6
= 28485 28901
refl 28482
law 28903
subst 28902 193 289 8362 28904
subst 28843 28895 28844 28900 28905
subst 28843 28844 28663 28894 28906
refl 28840
law 28908
subst 28842 28482 28663 28907 28909
* 1 28485
= 28486 28911
refl 28483
law 28913
subst 28912 193 289 8362 28914
subst 28660 28840 28664 28910 28915
subst 28660 28664 28480 28839 28916
refl 28484
law 28918
subst 28659 28483 28480 28917 28919
subst 28489 28641 28490 28658 28920
subst 28489 28490 28481 28640 28921
subst 28488 28484 28481 28922 28919
+ 51 289
+ 51 28661
* 28924 28925
+ 51 8330
+ 51 28665
* 28927 28928
= 28929 1
+ 1 28670
+ 51 28931
+ 28925 28932
+ 5 28672
+ 51 28934
+ 28928 28935
= 28936 1
+ 28661 28932
+ 51 28938
+ 28665 28935
+ 51 28940
= 28941 289
= 28940 1
+ 13492 28932
+ 1 28944
+ 397 28935
+ 5 28946
= 28947 8
= 28946 1
+ 13492 28931
+ 51 28950
+ 397 28934
+ 51 28952
= 28953 289
= 28952 1
spec 28694 28670 28695
subst 28955 28688 28478 28699 28956
refl 28951
law 28958
subst 28954 28950 28478 28957 28959
spec 28537 28931 28542
subst 28949 28951 28506 28960 28961
refl 28945
law 28963
subst 28948 28944 28506 28962 28964
spec 28701 28932 28702
subst 28943 28945 28507 28965 28966
subst 28943 28507 28480 28508 28967
refl 28939
law 28969
subst 28942 28938 28480 28968 28970
+ 28928 1
+ 51 28700
= 28972 28973
spec 8334 28661 8335
spec 28974 28932 28975
subst 28937 28939 28481 28971 28976
* 51 28925
* 289 28925
+ 28978 28979
* 51 28928
* 8330 28928
+ 28981 28982
= 28983 1
+ 28925 28979
+ 28928 28982
= 28986 28972
= 28982 1
+ 1 28474
+ 28925 28989
+ 5 28491
+ 28928 28991
= 28992 1
+ 28661 28989
+ 51 28994
+ 28665 28991
+ 51 28996
= 28997 289
= 28996 1
+ 13492 28989
+ 1 29000
+ 397 28991
+ 5 29002
= 29003 8
spec 28694 28474 28695
refl 29001
law 29006
subst 29004 29000 28670 29005 29007
spec 28701 28989 28702
subst 28999 29001 28931 29008 29009
refl 28995
law 29011
subst 28998 28994 28931 29010 29012
spec 28974 28989 28975
subst 28993 28995 28932 29013 29014
* 1 28925
+ 28978 29016
* 5 28928
+ 28981 29018
= 29019 1
+ 28925 29016
+ 28928 29018
= 29022 28972
= 29018 1
+ 52 28743
+ 1680 28745
= 29026 1
+ 1 28743
+ 5 28745
= 29029 8
refl 29028
law 29031
subst 29030 28743 28474 28748 29032
+ 1 28745
= 29026 29034
refl 29025
law 29036
subst 29035 52 1 25534 29037
subst 29027 29028 28989 29033 29038
spec 25541 28661 25542
subst 29024 29025 28989 29039 29040
refl 29021
law 29042
subst 29023 29016 28989 29041 29043
+ 1 29018
= 29019 29045
= 28981 1
+ 16509 28780
+ 16509 28782
= 29049 1
+ 51 28780
+ 51 28782
= 29052 289
refl 29051
law 29054
subst 29053 28780 28661 28809 29055
= 29049 28813
refl 29048
law 29058
subst 29057 16509 51 16510 29059
subst 29050 29051 28925 29056 29060
spec 27373 28661 27374
subst 29047 29048 28925 29061 29062
refl 29017
law 29064
subst 29046 28978 28925 29063 29065
subst 29020 29021 28990 29044 29066
spec 10094 28925 28836
subst 28988 29017 28990 29067 29068
subst 28988 28990 28932 29015 29069
refl 28985
law 29071
subst 28987 28979 28932 29070 29072
+ 1 28982
= 28983 29074
refl 28980
law 29076
subst 29075 28978 28925 29063 29077
subst 28984 28985 28933 29073 29078
* 28927 1
+ 55 10092
= 29080 29081
spec 10095 289 10096
spec 29082 28925 29083
subst 28930 28980 28933 29079 29084
subst 28930 28933 28481 28977 29085
* 193 1
s 29087
* 28924 29088
* 28927 28471
= 29090 29080
= 28471 1
+ 28661 51
+ 28665 51
= 29094 1
+ 51 13492
+ 1 29096
spec 8371 13492 8373
+ 13492 51
+ 1 29099
+ 397 51
+ 5 29101
= 29102 8
= 13707 13909
spec 15 13492 2918
spec 29104 51 29105
refl 29100
law 29107
subst 29103 29099 29096 29106 29108
spec 28701 51 28702
subst 29095 29100 29097 29109 29110
subst 29095 29097 28925 29098 29111
s 28661
= 1 29094
+ 28661 0
s 29115
+ 28665 0
s 29117
= 29118 193
add0 28661
law 29120
refl 29116
law 29122
subst 29119 29115 28661 29121 29123
addS 28661 0
law 29125
subst 29095 29116 29113 29124 29126
refl 29093
law 29128
subst 29114 29093 29113 29127 29129
= 28471 193
= 28470 1
* 289 1
* 8330 5
= 29134 1
+ 55 13492
+ 218 397
= 29137 13909
refl 29136
law 29139
subst 29138 55 1 11585 29140
spec 10094 1 28836
subst 29135 29136 28661 29141 29142
= 28470 64
refl 29087
law 29145
subst 29144 193 289 8362 29146
subst 29132 29133 28661 29143 29147
refl 29088
law 29149
subst 29131 29087 28661 29148 29150
subst 29092 29113 29093 29130 29151
subst 29092 29093 28925 29112 29152
refl 29089
law 29154
subst 29091 29088 28925 29153 29155
* 1 28471
= 28472 29157
s 193
= 21111 1
+ 289 51
+ 8330 51
= 29162 1
+ 51 8341
+ 51 8344
= 29165 289
refl 29164
law 29167
subst 29166 8341 289 8343 29168
spec 8333 51 8336
subst 29163 29164 28924 29169 29170
s 289
= 1 29162
+ 289 0
s 29174
+ 8330 0
s 29176
= 29177 193
add0 289
law 29179
refl 29175
law 29181
subst 29178 29174 289 29180 29182
addS 289 0
law 29184
subst 29163 29175 29172 29183 29185
refl 29161
law 29187
subst 29173 29161 29172 29186 29188
= 21111 193
refl 29159
law 29191
subst 29190 193 289 8362 29192
subst 29160 29172 29161 29189 29193
subst 29160 29161 28924 29171 29194
* 29159 29088
refl 29196
law 29197
subst 29158 29159 28924 29195 29198
subst 28473 29089 28926 29156 29199
subst 28473 28926 28481 29086 29200
subst 28473 28481 28484 28923 29201
subst 28469 193 5 21988 29202
mp 28463 28464 29203
intro 29204
mp 28460 2918 29205
intro 29206
gen 29207
mp 196 21981 29208
intro 29209
dne 29210
intro 29211
gen 29212
mp 405 28454 29213
intro 29214
spec 198 1 2918
mp 192 29216 18593
intro 29217
gen 29218
mp 396 29215 29219
intro 29220
imp 383 89
all 29222
= 24203 17
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
imp 673 29228
imp 29229 89
imp 29230 89
all 29231
imp 29232 89
* 193 5
spec 373 29234 2918
spec 29233 17 29235
imp 6617 89
spec 6616 1 2918
imp 24210 681
* 438 1
+ 29240 5
= 29241 569
imp 29242 89
all 29243
imp 29244 89
imp 29245 89
imp 6621 29246
imp 29247 89
imp 29248 6630
all 29249
= 376 576
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 242 29255
imp 29256 89
imp 29257 6640
all 29258
all 29259
spec 387 112 2918
spec 29260 17 29261
spec 29250 5 29262
spec 29239 1 29263
mp 383 29264 2918
mp 251 29238 29265
intro 29266
mp 29237 2918 29267
intro 29268
gen 29269
mp 29223 29236 29270
intro 29271
dne 29272
gen 29273
gen 29274
gen 29275
mp 394 29221 29276
intro 29277
mp 382 2918 24337
intro 29279
dne 29280
mp 242 2918 29281
mp 380 2918 2918
intro 29283
intro 29284
mp 382 2918 29285
intro 29286
dne 29287
spec 521 1 2918
= 1 24350
subst 29290 376 127 2918 24358
subst 5144 376 244 24359 29291
mp 245 29289 29292
intro 29293
mp 523 2918 29294
intro 29295
gen 29296
mp 379 29288 29297
intro 29298
dne 29299
mp 248 29282 29300
intro 29301
intro 29302
gen 29303
gen 29304
gen 29305
gen 29306
mp 388 29278 29307
intro 29308
= 362 168
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
imp 360 29314
imp 29315 89
imp 29316 89
all 29317
imp 29318 89
imp 372 29319
all 29320
= 21993 0
imp 29322 89
all 29323
imp 29324 89
imp 29325 89
imp 21992 29326
imp 29327 89
imp 29328 89
all 29329
imp 29330 89
ind 372
+ 58 0
= 29333 0
imp 29334 89
all 29335
imp 29336 89
imp 29337 89
imp 293 29338
imp 29339 89
spec 29329 0 2918
mp 293 2918 27745
* 193 0
+ 29343 0
= 29344 0
spec 29335 0 2918
* 6 0
+ 29347 0
= 29348 1
mul0 193
law 29350
add0 29343
law 29352
subst 29349 29343 0 29351 29353
mp 29345 29346 29354
intro 29355
mp 29337 29342 29356
intro 29357
mp 29340 29341 29358
intro 29359
mp 29331 29332 29360
+ 628 5
= 29362 356
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
imp 22008 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
mp 366 2918 2918
intro 29373
intro 29374
mp 368 2918 29375
intro 29376
dne 29377
+ 24388 5
= 29379 618
imp 29380 89
all 29381
imp 29382 89
imp 29383 89
imp 22023 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
= 6 356
imp 29390 89
= 22410 618
imp 29392 89
all 29393
imp 29394 89
+ 628 168
= 29396 356
imp 29397 89
all 29398
imp 29399 89
imp 29400 89
imp 29395 29401
imp 29402 89
spec 29387 6 2918
imp 17750 89
= 22415 5
imp 29406 89
all 29407
imp 29408 89
imp 29405 29409
imp 2946 29410
spec 210 6 2918
spec 29411 356 29412
mp 23598 29413 2918
mp 29391 29414 2918
mp 29395 2918 29415
+ 361 6
= 29417 168
spec 29398 1 2918
+ 625 168
= 29420 1
s 362
s 24380
= 29423 193
refl 29422
law 29425
subst 29424 362 17 2918 29426
addS 361 5
law 29428
subst 29421 29422 168 29427 29429
mp 29418 29419 29430
intro 29431
mp 29400 29416 29432
intro 29433
mp 29403 29404 29434
intro 29435
mp 29389 2918 29436
intro 29437
+ 628 0
= 29439 356
imp 29440 89
all 29441
imp 29442 89
imp 29443 89
imp 3075 29444
imp 29445 89
spec 29387 0 2918
spec 293 112 2918
mp 3075 2918 29448
* 356 193
+ 29450 0
= 29451 168
spec 29441 193 2918
+ 24791 0
= 29454 1
+ 361 356
= 24642 1
+ 64 1
+ 64 168
= 29458 29459
= 1 168
refl 6
law 29462
subst 29461 6 356 2918 29463
subst 14994 356 6 29464 14996
+ 58 6
refl 29466
law 29467
subst 29460 6 356 29465 29468
subst 29457 29417 168 29430 29469
mulS 356 1
law 29471
add0 29450
law 29473
subst 29455 29450 29456 29472 29474
subst 29455 29456 168 29470 29475
mp 29452 29453 29476
intro 29477
mp 29443 29449 29478
intro 29479
mp 29446 29447 29480
intro 29481
mp 29389 2918 29482
intro 29483
mp 29391 29438 29484
intro 29485
dne 29486
mp 29389 2918 29487
intro 29488
gen 29489
mp 365 29378 29490
intro 29491
dne 29492
intro 29493
mp 368 2918 24534
intro 29495
dne 29496
mp 360 29494 29497
mp 29372 2918 29498
intro 29499
gen 29500
mp 371 2918 29501
intro 29502
dne 29503
intro 29504
gen 29505
mp 29321 29361 29506
gen 29507
mp 374 29309 29508
intro 29509
= 8 356
imp 29511 89
all 29512
imp 29513 89
imp 29514 341
imp 302 29515
all 29516
imp 29517 345
imp 29518 89
imp 29519 89
imp 302 29520
imp 29521 89
imp 29522 89
all 29523
imp 29524 89
imp 353 29525
all 29526
imp 2460 341
imp 302 29528
all 29529
imp 29530 200
imp 29531 89
imp 29532 89
imp 302 29533
imp 29534 89
imp 29535 89
all 29536
imp 29537 89
ind 353
= 59 168
imp 29540 89
all 29541
imp 29542 89
imp 2460 29543
imp 302 29544
all 29545
imp 102 89
imp 29546 29547
imp 29548 89
imp 29549 89
imp 293 29550
imp 29551 89
spec 29536 193 2918
= 289 0
imp 29554 89
all 29555
imp 29556 89
spec 181 0 2918
spec 8656 1 8657
spec 8655 0 29559
mp 302 29560 2918
mp 2460 29561 2918
mp 29557 29558 29562
intro 29563
dne 29564
intro 29565
intro 29566
gen 29567
mp 29546 2918 29568
mp 102 29569 8647
intro 29570
mp 29549 29342 29571
intro 29572
mp 29552 29553 29573
intro 29574
mp 29538 29539 29575
= 8 618
imp 29577 89
all 29578
imp 29579 89
imp 29580 341
imp 302 29581
all 29582
imp 692 89
imp 29583 29584
imp 29585 89
imp 29586 89
imp 302 29587
imp 29588 89
imp 29589 89
all 29590
imp 29591 89
* 5 168
= 289 29593
imp 29594 89
all 29595
imp 29596 89
* 17 356
= 59 29598
imp 29599 89
all 29600
imp 29601 89
imp 29514 29602
imp 302 29603
all 29604
= 113 29593
imp 29606 89
all 29607
imp 29608 89
imp 29609 89
imp 29605 29610
imp 29611 89
imp 29612 89
imp 29597 29613
imp 29614 89
spec 29590 28901 2918
spec 308 6 15998
mp 302 29617 2918
mp 2996 29618 3245
mp 29597 2918 29619
imp 29461 89
= 70 112
imp 29622 89
all 29623
imp 29624 89
= 70 148
imp 29626 89
all 29627
imp 29628 89
imp 29625 29629
spec 322 1 2918
spec 321 5 29631
spec 29630 168 29632
imp 421 473
imp 302 29634
spec 29635 1 2918
mp 302 29636 2918
spec 324 17 27088
spec 209 168 24878
mp 29514 29639 2918
mp 29621 29640 2918
mp 360 29638 29641
mp 337 29637 29642
mp 341 29633 29643
mp 29602 2918 29644
intro 29645
= 64 29593
spec 29600 5 2918
= 13531 29598
subst 3599 1 168 2918 3601
* 1 356
= 361 29651
spec 66 168 2918
spec 29652 5 29653
subst 29649 168 1 29650 29654
mp 29647 29648 29655
intro 29656
mp 29602 2918 29657
intro 29658
mp 29621 29646 29659
intro 29660
dne 29661
intro 29662
intro 29663
gen 29664
mp 29605 2918 29665
= 8 29593
imp 29667 89
all 29668
imp 29669 89
spec 4955 1 4956
spec 8488 28901 29671
mp 121 29672 2918
spec 332 1 2918
spec 331 6 29674
mp 2996 29675 3245
mp 29670 29673 29676
mp 29609 29666 29677
intro 29678
mp 29612 29620 29679
intro 29680
mp 29615 29616 29681
intro 29682
intro 29683
mp 121 2918 2918
intro 29685
intro 29686
mp 346 2918 29687
intro 29688
dne 29689
mp 121 29684 29690
intro 29691
mp 344 2918 2918
intro 29693
intro 29694
mp 346 2918 29695
intro 29696
dne 29697
mp 344 29692 29698
intro 29699
mp 347 2918 2918
intro 29701
intro 29702
mp 349 2918 29703
intro 29704
dne 29705
mp 347 29700 29706
intro 29707
mp 349 2918 23559
intro 29709
dne 29710
mp 302 29708 29711
intro 29712
mp 350 29713 2918
mp 29592 2918 29714
intro 29715
gen 29716
mp 352 2918 29717
intro 29718
dne 29719
intro 29720
gen 29721
mp 29527 29576 29722
gen 29723
mp 355 29510 29724
intro 29725
+ 17727 1
= 29727 69
imp 29728 89
all 29729
imp 29730 89
= 25 17727
imp 29732 89
all 29733
imp 29734 89
= 113 10815
imp 29736 89
all 29737
imp 29738 89
+ 10815 1
= 29740 5
imp 29741 89
all 29742
imp 29743 89
imp 29744 121
imp 29739 29745
spec 8489 1680 8490
spec 29746 59 29747
= 5 1680
spec 15280 1680 15281
= 1 17727
refl 1680
law 29752
subst 29751 1680 5 4306 29753
mp 29749 29750 29754
mp 29735 29748 29755
= 29740 148
imp 29757 89
all 29758
imp 29759 89
imp 302 29760
imp 17410 29761
all 17420
spec 15577 5 15578
spec 29763 51 29764
spec 29762 1 29765
mp 23590 29766 23592
mp 302 29767 2918
mp 29731 29756 29768
intro 29769
gen 29770
gen 29771
mp 333 29726 29772
intro 29773
+ 4630 1
= 29775 8344
imp 29776 89
all 29777
imp 29778 89
= 4685 18
imp 29780 89
all 29781
imp 29782 89
imp 29783 8486
all 29784
spec 166 5 2918
spec 29785 1 29786
spec 164 51 29787
= 169 8344
imp 29789 89
all 29790
imp 29791 89
= 29775 168
imp 29793 89
all 29794
imp 29795 89
+ 4635 1
= 29797 356
imp 29798 89
all 29799
imp 29800 89
= 29797 5
imp 29802 89
all 29803
imp 29804 89
imp 2946 29805
imp 29801 29806
+ 4672 1
= 29808 17
imp 29809 89
all 29810
imp 29811 89
= 29808 5
imp 29813 89
all 29814
imp 29815 89
imp 108 29816
imp 29812 29817
all 29818
spec 125 8344 2918
spec 29819 6 29820
spec 29807 8341 29821
= 8344 6
imp 17753 29805
spec 110 8344 2918
spec 29824 6 29825
subst 29461 6 8330 17766 29463
subst 17753 8330 6 29827 17751
mp 29823 29826 29828
mp 29796 29822 29829
= 7 8344
imp 29831 89
all 29832
imp 29833 89
imp 186 2946
imp 18336 29835
spec 2955 193 2956
spec 29836 8341 29837
mp 173 29838 2918
= 193 8341
imp 8340 186
spec 110 193 2918
spec 29841 8341 29842
subst 8345 8341 289 8343 8360
subst 8340 289 8341 29844 8362
mp 29840 29843 29845
mp 29834 29839 29846
mp 29792 29830 29847
mp 29779 29788 29848
intro 29849
gen 29850
gen 29851
mp 326 29774 29852
intro 29853
= 3638 406
imp 29855 89
all 29856
imp 29857 89
* 112 64
= 29859 69
spec 29856 64 2918
* 127 13568
= 29862 1
* 311 5
* 1443 17
= 29865 13531
refl 29864
law 29867
subst 29866 311 17 2918 29868
= 1 29865
spec 4547 5 4554
subst 29870 29864 29859 29871 29868
subst 29863 29864 69 29869 29872
mp 29860 29861 29873
intro 29874
mp 29858 2918 29875
intro 29876
gen 29877
mp 314 2918 29878
intro 29879
dne 29880
intro 29881
gen 29882
gen 29883
gen 29884
mp 323 29854 29885
intro 29886
+ 16509 1
= 29888 69
imp 29889 89
all 29890
imp 29891 89
= 289 16509
imp 29893 89
all 29894
imp 29895 89
= 29888 5
imp 29897 89
all 29898
imp 29899 89
imp 29900 302
imp 29896 29901
spec 8656 16509 8657
spec 29902 59 29903
= 51 16509
imp 16371 302
spec 110 51 2918
spec 29906 16509 29907
= 1 16509
refl 16509
law 29910
subst 29909 16509 51 16510 29911
mp 29905 29908 29912
mp 29896 29904 29913
= 29888 148
imp 29915 89
all 29916
imp 29917 89
imp 302 29918
imp 550 29919
= 25057 1443
imp 29921 89
all 29922
imp 29923 89
imp 108 29924
imp 417 29925
all 29926
spec 25072 5 25073
spec 29927 51 29928
spec 29920 1 29929
mp 298 29930 2918
mp 302 29931 2918
mp 29892 29914 29932
intro 29933
intro 29934
gen 29935
gen 29936
mp 310 29887 29937
intro 29938
gen 8661
mp 294 29939 29940
intro 29941
= 51 225
imp 29943 89
all 29944
imp 29945 89
imp 29946 89
imp 223 29947
imp 29948 89
= 51 244
imp 29950 89
all 29951
imp 29952 89
imp 29953 89
imp 242 29954
imp 29955 89
s 4529
+ 29957 1
= 29958 258
imp 29959 89
all 29960
imp 29961 89
+ 263 4529
= 51 29963
imp 29964 89
all 29965
imp 29966 89
imp 29967 89
imp 29962 29968
imp 29969 89
imp 29956 29970
imp 236 29971
all 29972
all 29973
imp 29949 89
imp 29974 29975
imp 29976 89
imp 29977 89
imp 29949 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
spec 285 51 2918
s 16509
= 217 29985
imp 29986 89
all 29987
imp 29988 89
* 1 29985
+ 29990 51
= 51 29991
imp 29992 89
all 29993
imp 29994 89
imp 29995 89
imp 29989 29996
imp 29997 89
* 168 51
s 29999
= 7 30000
imp 30001 89
all 30002
imp 30003 89
* 1 30000
+ 30005 5
= 51 30006
imp 30007 89
all 30008
imp 30009 89
imp 30010 89
imp 30004 30011
imp 30012 89
+ 16113 1
* 256 51
s 30015
= 30014 30016
imp 30017 89
all 30018
imp 30019 89
* 1 30016
+ 30021 14026
= 51 30022
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
imp 30020 30027
imp 30028 89
imp 30013 30029
imp 236 30030
all 30031
all 30032
imp 29998 89
imp 30033 30034
imp 30035 89
imp 30036 89
imp 29998 30037
imp 30038 89
spec 29981 51 2918
+ 216 0
= 30041 29985
spec 29987 0 2918
= 30041 1
= 1 29985
= 29985 1
= 29985 193
refl 29985
law 30048
subst 30047 16509 51 16510 30049
subst 30046 216 11657 11701 30050
subst 30045 29985 11657 30051 30049
+ 11657 0
add0 11657
law 30054
= 30041 8347
refl 30041
law 30057
subst 30056 216 11657 11701 30058
subst 30044 30053 11657 30055 30059
subst 30044 11657 29985 30052 30060
mp 30042 30043 30061
intro 30062
mp 29989 2918 30063
* 0 29985
+ 30065 51
= 51 30066
spec 29993 0 2918
= 1 30066
= 30066 1
+ 0 51
spec 3 51 2918
= 30066 8341
= 30065 1
* 0 11657
spec 49 11657 2918
= 30065 48
refl 30065
law 30078
subst 30077 29985 11657 30051 30079
subst 30074 30075 0 30076 30080
refl 30066
law 30082
subst 30073 30065 0 30081 30083
subst 30070 30071 51 30072 30084
subst 30069 30066 51 30085 30083
mp 30067 30068 30086
intro 30087
mp 29995 30064 30088
intro 30089
mp 29998 2918 30090
mp 30033 2918 23650
mp 29998 30092 30090
intro 30093
mp 30036 30091 30094
intro 30095
mp 30039 30040 30096
intro 30097
mp 29983 29984 30098
intro 30099
gen 30100
mp 288 29942 30101
intro 30102
spec 2955 1 2956
spec 21837 5 30104
spec 22599 1 22600
mp 108 30106 2918
mp 187 30107 2918
mp 186 30105 30108
mp 204 30109 2918
mp 23635 23636 30110
intro 30111
dne 30112
intro 30113
intro 30114
gen 30115
gen 30116
mp 215 30103 30117
intro 30118
mp 192 29216 2918
spec 1482 1 2918
+ 618 5
= 30122 1
= 1 133
refl 135
law 30125
subst 30124 135 17 2918 30126
subst 1395 17 135 30127 11023
= 30122 128
+ 51 4631
+ 112 193
+ 127 6
= 1 30132
= 30132 1
+ 127 8330
= 30135 1
+ 51 4684
= 30137 289
spec 16266 1 16267
refl 4663
law 30140
subst 30138 113 4631 30139 30141
+ 127 289
+ 51 128
= 30143 30144
spec 25811 51 25812
spec 30145 1 30146
subst 30136 4663 30130 30142 30147
= 30132 128
refl 30131
law 30150
subst 30149 193 289 8362 30151
subst 30134 4662 30130 30148 30152
subst 30133 30131 30130 30153 30151
+ 4604 1
+ 4660 5
= 30156 1
+ 4660 1
= 30158 30144
spec 8334 112 8335
spec 30159 1 30160
subst 30157 4663 30130 30142 30161
= 30122 13
refl 722
law 30164
subst 30163 356 4604 16281 30165
subst 30123 30155 30130 30162 30166
subst 30123 30130 30131 30154 30167
subst 30129 193 5 21988 30168
subst 30123 135 17 30128 30169
mp 15498 30121 30170
intro 30171
mp 1484 2918 30172
intro 30173
gen 30174
mp 196 30120 30175
intro 30176
dne 30177
mp 15501 2918 30178
intro 30179
= 112 113
subst 30181 0 1 3602 4345
subst 1042 25 5 2918 30182
mp 37 2918 30183
intro 30184
dne 30185
mp 15501 2918 30186
intro 30187
mp 192 30180 30188
intro 30189
dne 30190
mp 15501 2918 30191
intro 30192
gen 30193
mp 107 2918 30194
intro 30195
dne 30196
intro 30197
intro 30198
gen 30199
gen 30200
mp 211 30119 30201
intro 30202
= 8 168
imp 30204 89
all 30205
imp 30206 89
imp 1228 30207
all 30208
imp 206 30209
all 30210
imp 97 89
imp 30212 2460
all 30213
ind 206
mp 97 2918 4970
intro 30216
dne 30217
intro 30218
gen 30219
mp 30214 30215 30220
= 25 356
imp 30222 89
all 30223
imp 30224 89
spec 175 1 2918
spec 174 17 30226
imp 29584 421
spec 30228 1 2918
spec 9098 1 9099
mp 121 30230 2918
subst 1923 193 5 21988 30231
mp 15501 2918 30232
intro 30233
mp 345 30229 30234
mp 337 30227 30235
subst 29580 193 5 21988 30236
mp 30225 2918 30237
intro 30238
gen 30239
mp 196 30120 30240
intro 30241
dne 30242
mp 30207 2918 30243
intro 30244
spec 97 6 2918
subst 29514 0 1 3602 30246
mp 30207 2918 30247
intro 30248
mp 192 30245 30249
intro 30250
dne 30251
intro 30252
gen 30253
intro 30254
gen 30255
mp 30211 30221 30256
mp 207 30203 30257
intro 30258
= 193 0
imp 30260 89
= 6 193
imp 30262 89
all 30263
imp 30264 89
imp 30261 30265
imp 198 30266
all 30267
imp 21936 89
= 0 193
imp 30270 89
all 30271
imp 30272 89
imp 30269 30273
ind 198
mp 21936 2918 4973
intro 30276
dne 30277
intro 30278
mp 30274 30275 30279
= 193 193
spec 30263 1 2918
refl 193
law 30283
mp 30281 30282 30284
intro 30285
intro 30286
intro 30287
gen 30288
mp 30268 30280 30289
mp 199 30259 30290
intro 30291
mp 186 30105 2918
spec 110 1 2918
spec 109 5 30294
subst 1414 5 1 2918 4520
mp 3599 30295 30296
mp 204 30293 30297
mp 23635 23636 30298
intro 30299
intro 30300
gen 30301
gen 30302
mp 190 30292 30303
intro 30304
nz 1
law 30306
+ 5 193
= 30308 6407
+ 1 6
= 30310 8347
= 6 0
imp 30311 30312
+ 1 168
= 30314 13
= 168 5
imp 30315 30316
all 30317
spec 46 193 2918
spec 30318 0 30319
spec 30313 5 30320
+ 17 6
= 30322 1
= 1 4338
refl 6407
law 30325
subst 30324 6407 5 17756 30326
subst 27759 5 6407 30327 2918
+ 17 8330
= 30329 1
+ 17 289
= 30331 27768
spec 25656 51 25657
spec 30332 1 30333
subst 30330 8332 27756 27766 30334
= 30322 25
refl 30308
law 30337
subst 30336 193 289 8362 30338
subst 30323 8370 27756 30335 30339
subst 30323 27756 7 27778 30340
subst 30323 7 6407 30328 30341
mp 30309 30321 30342
mp 30260 30307 30343
mp 89 2918 30344
intro 30345
gen 30346
mp 179 2918 30347
intro 30348
dne 30349
intro 30350
gen 30351
mp 182 30305 30352
intro 30353
spec 18334 1 2918
= 17841 193
= 1 135
refl 25
law 30358
subst 30357 25 5 2918 30359
subst 1414 5 25 30360 4520
= 17841 1
+ 51 42
s 25
= 1 17842
= 17842 1
+ 42 51
+ 6691 51
= 30368 1
+ 1 4602
spec 8371 17 8373
+ 1 4630
+ 5 4635
= 30373 8
refl 30372
law 30375
subst 30374 4630 4602 4634 30376
= 6692 25654
spec 22 17 25434
spec 30378 51 30379
subst 30369 30372 30370 30377 30380
subst 30369 30370 30363 30371 30381
s 42
= 1 30368
+ 42 0
s 30385
+ 6691 0
s 30387
= 30388 193
add0 42
law 30390
refl 30386
law 30392
subst 30389 30385 42 30391 30393
addS 42 0
law 30395
subst 30369 30386 30383 30394 30396
refl 30367
law 30398
subst 30384 30367 30383 30397 30399
= 17842 193
refl 30364
law 30402
subst 30401 25 42 14131 30403
subst 30366 30383 30367 30400 30404
subst 30366 30367 30363 30382 30405
subst 30365 30364 30363 30406 30403
+ 4604 5
= 30408 1
+ 51 135
= 30410 289
refl 27768
law 30412
subst 30411 25 42 14131 30413
= 30155 4663
spec 8334 17 8335
spec 30415 1 30416
subst 30409 27768 30363 30414 30417
= 17841 13
refl 169
law 30420
subst 30419 168 4602 4650 30421
subst 30362 27767 30363 30418 30422
subst 30362 30363 30364 30407 30423
subst 30356 25 5 30361 30424
mp 170 30355 30425
intro 30426
mp 18336 2918 30427
intro 30428
gen 30429
mp 107 2918 30430
intro 30431
dne 30432
intro 30433
gen 30434
gen 30435
mp 176 30354 30436
intro 30437
spec 130 1 2918
+ 113 5
= 30440 18
= 4685 113
= 4684 112
imp 30442 30443
= 10429 8
= 10428 5
imp 30445 30446
all 30447
spec 40 113 2918
spec 30448 17 30449
spec 30444 5 30450
+ 4684 17
= 30452 1
+ 1 6691
+ 133 5
= 1 30455
= 30455 1
+ 4597 5
= 30458 1
+ 5 4631
spec 32 112 25672
+ 17 4684
= 30462 25
refl 25654
law 30464
subst 30463 113 4631 30139 30465
+ 17 128
= 6786 30467
spec 25394 112 25395
spec 30468 1 30469
subst 30459 25654 30460 30466 30470
subst 30459 30460 30454 30461 30471
= 30455 13
spec 16266 5 16267
refl 159
law 30475
subst 30473 135 6691 30474 30476
subst 30457 6692 30454 30472 30477
subst 30456 159 30454 30478 30476
+ 4631 5
+ 7192 17
= 30481 1
+ 1 135
+ 5 133
= 30484 8
refl 30483
law 30486
subst 30485 135 6691 30474 30487
= 7193 4666
spec 22 112 25434
spec 30489 5 30490
subst 30482 30483 30454 30488 30491
= 30452 42
refl 30440
law 30494
subst 30493 113 4631 30139 30495
subst 30453 30480 30454 30492 30496
subst 30453 30454 159 30479 30497
subst 30453 159 18 2918 30498
mp 30441 30451 30499
mp 114 30439 30500
intro 30501
mp 132 2918 30502
intro 30503
gen 30504
mp 162 2918 30505
intro 30506
dne 30507
intro 30508
gen 30509
gen 30510
gen 30511
mp 167 30438 30512
intro 30513
= 16185 146
imp 30515 89
all 30516
imp 30517 89
= 16197 2766
imp 30519 89
all 30520
imp 30521 89
+ 14026 3638
+ 2766 30523
= 30524 146
spec 30520 30523 2918
+ 14157 64
+ 4445 30527
= 30528 1306
= 1 25290
refl 532
law 30531
subst 30530 532 127 2918 30532
subst 17958 127 532 30533 6604
* 25290 5
+ 14157 30535
+ 4445 30536
* 25290 1
= 30537 30538
= 1 4684
refl 113
law 30541
subst 30540 113 17 2918 30542
subst 1395 17 113 30543 11023
= 30537 1
+ 14026 854
+ 4365 30546
+ 64 30547
* 532 113
* 25290 4684
= 1 30550
= 30550 1
* 5014 4631
* 5087 7192
= 30554 1
+ 64 14026
+ 4365 854
+ 30556 30557
+ 13568 14157
+ 1318 11381
+ 30559 30560
= 30561 1
+ 14026 30557
+ 64 30563
+ 14157 30560
+ 13568 30565
= 30566 13570
+ 14157 16404
+ 1318 14159
= 30568 30569
spec 28181 4365 28182
spec 30570 854 30571
refl 30564
law 30573
subst 30567 30563 30547 30572 30574
+ 30559 1
+ 13568 14159
= 30576 30577
spec 13893 14026 13894
spec 30578 30557 30579
subst 30562 30564 30548 30575 30580
* 5 4631
* 252 4631
+ 30582 30583
* 17 7192
* 569 7192
+ 30585 30586
= 30587 1
+ 30556 30583
+ 30559 30586
= 30590 30576
= 30586 1
+ 3643 2766
+ 11397 4445
= 30594 1
+ 4365 2766
+ 1318 4445
= 30597 16404
spec 11408 112 11409
refl 30596
law 30600
subst 30598 2766 854 30599 30601
+ 1 4445
= 30594 30603
refl 30593
law 30605
subst 30604 3643 4365 11442 30606
subst 30595 30596 30557 30602 30607
* 569 8
+ 11397 11394
= 30609 30610
* 576 8
+ 11418 9651
= 30612 30613
all 30614
spec 74 252 2918
spec 30615 1 30616
spec 30611 112 30617
subst 30592 30593 30557 30608 30618
refl 30589
law 30620
subst 30591 30583 30557 30619 30621
+ 1 30586
= 30587 30623
= 30585 1
+ 59 14026
+ 69 14157
= 30627 16102
refl 30626
law 30629
subst 30628 59 64 13574 30630
spec 72 112 13783
subst 30625 30626 30556 30631 30632
refl 30584
law 30634
subst 30624 30582 30556 30633 30635
subst 30588 30589 30558 30622 30636
* 5087 1
+ 70 11394
= 30638 30639
spec 13590 252 13591
spec 30640 4631 30641
subst 30555 30584 30558 30637 30642
subst 30555 30558 30548 30581 30643
* 5014 113
* 5087 4684
= 30646 30638
refl 30645
law 30648
subst 30647 113 4631 30139 30649
* 1 4684
= 30550 30651
spec 8377 5 8378
refl 30549
law 30654
subst 30652 532 5014 30653 30655
subst 30552 30645 30553 30650 30656
subst 30552 30553 30548 30644 30657
subst 30551 30549 30548 30658 30655
+ 4365 14026
+ 64 30660
+ 854 30661
+ 1318 14157
+ 13568 30663
+ 11381 30664
= 30665 1
+ 854 30660
+ 64 30667
+ 11381 30663
+ 13568 30669
= 30670 13570
= 30669 1
+ 854 14026
+ 4365 30673
+ 11381 14157
+ 1318 30675
= 30676 16404
+ 11381 1
+ 1 11381
= 30678 30679
spec 15 854 2918
spec 30680 14026 30681
refl 30674
law 30683
subst 30677 30673 30546 30682 30684
+ 11381 16404
+ 1318 30678
= 30686 30687
+ 11384 8
+ 5 12250
= 30689 30690
all 30691
spec 34 854 2918
spec 30692 4365 30693
spec 30688 14026 30694
subst 30672 30674 30547 30685 30695
refl 30668
law 30697
subst 30671 30667 30547 30696 30698
+ 11381 13570
+ 13568 30678
= 30700 30701
spec 30692 64 30693
spec 30702 30660 30703
subst 30666 30668 30548 30699 30704
* 532 1
+ 14026 30706
+ 854 30707
+ 11381 30536
= 30709 30678
= 30536 1
+ 64 4365
+ 14026 30712
+ 13568 1318
+ 14157 30714
= 30715 1
+ 14026 4365
+ 64 30717
+ 14157 1318
+ 13568 30719
= 30720 13570
spec 16103 4365 16104
refl 30718
law 30723
subst 30721 30717 30660 30722 30724
+ 14157 13570
= 30726 30577
spec 28181 64 28182
spec 30727 4365 30728
subst 30716 30718 30661 30725 30729
= 30536 14159
= 30535 1
* 5014 1
* 5087 5
= 30734 1
+ 59 3643
+ 69 11397
= 30737 1
+ 64 3643
+ 13568 11397
= 30740 13570
refl 30739
law 30742
subst 30741 3643 4365 11442 30743
= 30737 25882
refl 30736
law 30746
subst 30745 59 64 13574 30747
subst 30738 30739 30712 30744 30748
spec 30640 1 30641
subst 30735 30736 30712 30749 30750
= 30535 64
refl 30706
law 30753
subst 30752 532 5014 30653 30754
subst 30732 30733 30712 30751 30755
refl 30707
law 30757
subst 30731 30706 30712 30756 30758
subst 30711 30713 30661 30730 30759
refl 30708
law 30761
subst 30710 30707 30661 30760 30762
+ 1 30536
= 30537 30764
+ 2766 30707
refl 30766
law 30767
subst 30765 2766 854 30599 30768
subst 30545 30708 30662 30763 30769
subst 30545 30662 30548 30705 30770
subst 30545 30548 30549 30659 30771
subst 30539 113 17 30544 30772
subst 30529 532 127 30534 30773
mp 30525 30526 30774
intro 30775
mp 30522 2918 30776
intro 30777
gen 30778
mp 116 2918 30779
intro 30780
dne 30781
mp 30518 2918 30782
intro 30783
gen 30784
mp 131 2918 30785
intro 30786
dne 30787
intro 30788
intro 30789
gen 30790
gen 30791
gen 30792
gen 30793
mp 158 30514 30794
intro 30795
+ 4594 1
= 30797 133
imp 30798 89
all 30799
imp 30800 89
+ 2769 1
= 30802 4594
imp 30803 89
all 30804
imp 30805 89
+ 4594 8
= 30807 133
spec 30804 8 2918
+ 2769 18
= 30810 4631
+ 25290 1
= 30810 30812
= 30810 1
+ 5 4657
+ 1 30815
+ 532 113
+ 25290 4684
= 1 30818
= 30818 1
+ 5014 4631
+ 5087 7192
= 30822 1
+ 1 4657
+ 5 30824
spec 32 4657 25672
+ 252 4631
+ 5 30827
+ 569 7192
+ 17 30829
= 30830 25
= 30829 1
+ 1 4594
+ 5 2769
= 30834 8
spec 8377 112 8378
refl 30833
law 30837
subst 30835 4594 4657 30836 30838
spec 9700 1 9701
spec 4622 112 30840
subst 30832 30833 30824 30839 30841
refl 30828
law 30843
subst 30831 30827 30824 30842 30844
+ 17 3359
= 5088 30846
spec 25394 252 25395
spec 30847 4631 30848
subst 30823 30828 30825 30845 30849
subst 30823 30825 30816 30826 30850
+ 5014 113
+ 5087 4684
= 30853 5088
refl 30852
law 30855
subst 30854 113 4631 30139 30856
+ 1 4684
= 30818 30858
refl 30817
law 30860
subst 30859 532 5014 30653 30861
subst 30820 30852 30821 30857 30862
subst 30820 30821 30816 30851 30863
subst 30819 30817 30816 30864 30861
+ 4657 13
+ 127 569
+ 30867 2433
= 30868 1
+ 1 5014
+ 112 30870
+ 5 5087
+ 127 30872
= 30873 1
+ 112 5014
+ 1 30875
+ 127 5087
+ 5 30877
= 30878 8
+ 127 25
= 30880 30467
spec 25811 5 25812
spec 30881 252 30882
refl 30876
law 30884
subst 30879 30875 30815 30883 30885
spec 4667 5014 25819
subst 30874 30876 30816 30886 30887
+ 252 13
+ 112 30889
+ 569 2433
+ 127 30891
= 30892 128
= 30891 1
+ 1 532
+ 5 25290
= 30896 8
refl 30895
law 30898
subst 30897 532 5014 30653 30899
spec 4622 5 30840
subst 30894 30895 30870 30900 30901
refl 30890
law 30903
subst 30893 30889 30870 30902 30904
+ 30867 1
+ 127 3359
= 30906 30907
+ 532 1
= 30909 25808
all 30910
spec 23 112 2918
spec 30911 252 30912
spec 30908 13 30913
subst 30869 30890 30871 30905 30914
subst 30869 30871 30816 30888 30915
+ 4657 8
+ 30867 18
= 30918 30906
refl 30917
law 30920
subst 30919 8 13 13811 30921
+ 1 18
= 30810 30923
refl 30807
law 30925
subst 30924 4594 4657 30836 30926
subst 30814 30917 30866 30922 30927
subst 30814 30866 30816 30916 30928
subst 30814 30816 30817 30865 30929
subst 30813 113 17 30544 30930
subst 30811 532 127 30534 30931
mp 30808 30809 30932
intro 30933
mp 30806 2918 30934
intro 30935
gen 30936
mp 116 2918 30937
intro 30938
dne 30939
mp 30801 2918 30940
intro 30941
gen 30942
mp 131 2918 30943
intro 30944
dne 30945
intro 30946
intro 30947
gen 30948
gen 30949
gen 30950
gen 30951
mp 145 30796 30952
intro 30953
= 4665 17
spec 10425 8 2918
+ 252 18
= 30957 1
= 30957 13
= 1 10428
subst 30960 4684 112 2918 23238
subst 7389 112 4684 30961 7398
+ 1 7192
+ 10428 5
= 1 30964
= 30964 1
+ 6838 5
= 30967 1
+ 5 5113
spec 32 127 25672
+ 17 532
= 30971 25
spec 4611 1 4612
refl 4666
law 30974
subst 30972 128 5113 30973 30975
+ 17 1044
= 6839 30977
spec 25394 127 25395
spec 30978 1 30979
subst 30968 4666 30969 30976 30980
subst 30968 30969 30963 30970 30981
= 30964 13
spec 4611 5 4612
refl 4685
law 30985
subst 30983 4684 7192 30984 30986
subst 30966 7193 30963 30982 30987
subst 30965 4685 30963 30988 30986
+ 127 13
+ 252 2433
= 30991 1
+ 5 10428
= 30993 8
refl 30858
law 30995
subst 30994 4684 7192 30984 30996
spec 4623 1 4624
spec 25810 5 30998
subst 30992 30858 30963 30997 30999
= 30957 1044
refl 4665
law 31002
subst 31001 8 13 13811 31003
subst 30958 30990 30963 31000 31004
subst 30958 30963 4685 30989 31005
subst 30959 4684 112 30962 31006
subst 30958 113 17 30544 31007
mp 30955 30956 31008
intro 31009
mp 10427 2918 31010
intro 31011
gen 31012
mp 116 2918 31013
intro 31014
dne 31015
mp 8486 2918 31016
intro 31017
gen 31018
mp 116 2918 31019
intro 31020
dne 31021
intro 31022
intro 31023
gen 31024
gen 31025
gen 31026
mp 126 30954 31027
intro 31028
= 6407 1
spec 106 0 2918
= 4338 1
subst 31032 5 1 2918 17756
mp 31030 31031 31033
intro 31034
intro 31035
gen 31036
gen 31037
mp 111 31029 31038
intro 31039
= 8341 193
spec 100 51 2918
= 1 6
subst 31043 193 289 8362 30284
subst 8346 289 193 31044 8343
mp 31041 31042 31045
intro 31046
gen 31047
mp 103 31040 31048
intro 31049
spec 95 1 2918
mp 3 31051 18068
intro 31052
gen 31053
mp 98 31050 31054
intro 31055
= 8347 1
spec 90 0 2918
mp 31057 31058 8352
intro 31059
gen 31060
mp 93 31056 31061
intro 31062
* 69 193
* 5 193
* 17 31065
= 31064 31066
imp 84 31067
all 31068
* 59 0
* 5 16577
= 31070 31071
ind 84
* 69 0
= 31074 1
= 4987 70
= 1 1647
refl 16577
law 31078
subst 31077 16577 0 16612 31079
refl 1647
law 31081
subst 31076 0 16577 31080 31082
= 1 4987
mul0 5
law 31085
subst 31084 1647 0 31086 31082
subst 3571 1647 31071 31083 31087
mul0 59
law 31089
subst 31075 0 31071 31088 31090
mp 31072 31073 31091
* 406 6
= 31093 1
+ 82 69
* 406 5
+ 31096 406
= 31097 1
+ 83 69
+ 28396 406
= 31100 1
+ 59 5
* 17 31102
+ 69 17
* 112 31104
= 31105 311
= 1 1497
mulS 5 1
law 31108
refl 31065
law 31110
subst 31107 31065 31102 31109 31111
refl 31103
law 31113
subst 31106 31102 31065 31112 31114
= 1 31105
* 112 894
+ 28396 311
= 31117 31118
spec 14106 59 14107
spec 31119 5 31120
subst 31116 31103 31099 31121 31114
subst 31101 31103 31066 31115 31122
= 31097 17735
refl 31095
law 31125
subst 31124 82 83 2918 31126
subst 31098 31099 31066 31123 31127
mulS 69 1
law 31129
subst 31094 31095 31066 31128 31130
intro 31131
gen 31132
mp 31069 31092 31133
gen 31134
gen 31135
mp 87 31063 31136
intro 31137
* 17696 5
= 31139 1
* 5 17696
= 31141 1
+ 13531 64
+ 14026 13568
= 31144 1
+ 70 64
+ 148 13568
= 31147 1507
spec 66 1 2918
spec 65 5 31149
refl 31146
law 31151
subst 31148 64 59 31150 31152
= 31144 17618
spec 65 17 31149
refl 31143
law 31156
subst 31154 13531 70 31155 31157
subst 31145 31146 77 31153 31158
* 5 113
+ 14026 59
= 31160 31161
spec 73 17 13794
spec 31162 5 31163
subst 31142 31143 77 31159 31164
* 17696 1
* 1 17696
= 31166 31167
spec 66 18 2918
spec 31168 1 31169
subst 31140 13815 77 31165 31170
gen 31171
gen 31172
gen 31173
mp 81 31138 31174
intro 31175
* 17 30308
* 17 193
+ 69 31178
= 31177 31179
imp 72 31180
all 31181
* 5 8347
+ 59 1647
= 31183 31184
ind 72
* 17 6407
= 31187 1
= 69 1
+ 59 0
+ 69 0
= 31191 894
refl 31190
law 31193
subst 31192 0 1647 31087 31194
= 1 31191
add0 59
law 31197
subst 31196 31190 59 31198 31194
subst 31189 31190 31184 31195 31199
= 31187 70
refl 31183
law 31202
subst 31201 8347 1 8352 31203
subst 31188 59 31184 31200 31204
mp 31185 31186 31205
* 112 30322
= 31207 1
* 17 9
s 18
* 112 31210
= 31211 1
+ 68 17
* 112 18
+ 31214 112
= 31215 1
+ 71 17
+ 406 148
+ 31218 112
= 31219 1
+ 70 17
+ 69 31221
+ 148 112
+ 406 31223
= 31224 915
* 112 6
= 1 31226
mulS 17 1
law 31228
refl 31178
law 31230
subst 31227 31178 31221 31229 31231
refl 31222
law 31233
subst 31225 31221 31178 31232 31234
+ 31218 1
+ 406 1507
= 31236 31237
+ 18121 1
+ 1437 8
= 31239 31240
all 31241
spec 23 69 2918
spec 31242 70 31243
spec 31238 17 31244
subst 31220 31222 31179 31235 31245
= 31215 4631
refl 31213
law 31248
subst 31247 68 71 2918 31249
subst 31216 31217 31179 31246 31250
mulS 17 8
law 31252
subst 31212 31213 31179 31251 31253
= 31207 311
addS 5 1
law 31256
refl 31177
law 31258
subst 31255 30308 9 31257 31259
subst 31208 31209 31179 31254 31260
intro 31261
gen 31262
mp 31182 31206 31263
gen 31264
gen 31265
mp 75 31176 31266
intro 31267
= 31065 29234
imp 65 31269
all 31270
= 16577 48
ind 65
= 1647 1
= 1 18070
spec 49 1 2918
refl 48
law 31277
subst 31275 48 0 31276 31278
subst 31274 0 48 31279 16612
mp 31272 31273 31280
= 1497 1
= 31104 1
+ 64 5
* 6 17
= 1 31285
spec 62 1 2918
spec 61 5 31287
refl 29234
law 31289
subst 31286 29234 31284 31288 31290
= 31104 42
refl 31102
law 31293
subst 31292 59 64 2918 31294
subst 31283 31284 29234 31291 31295
subst 31282 31102 29234 31296 31109
intro 31297
gen 31298
mp 31271 31281 31299
gen 31300
mp 67 31268 31301
intro 31302
* 6 193
+ 31065 193
= 31304 31305
imp 61 31306
all 31307
+ 16577 0
= 29343 31309
ind 61
= 29347 1
+ 1647 0
= 1 31313
add0 16577
law 31315
refl 31309
law 31317
subst 31314 31309 16577 31316 31318
subst 3571 16577 31309 31319 31080
subst 31312 0 31309 31320 29351
mp 31310 31311 31321
* 168 6
= 31323 1
+ 18349 168
= 31325 1
+ 60 6
+ 69 5
+ 31328 168
= 31329 1
+ 60 5
s 31331
+ 31328 17
s 31333
= 31334 1
+ 31102 1
s 31336
+ 31104 5
s 31338
= 31339 1
+ 31102 193
+ 31104 6
= 31342 30310
refl 31341
law 31344
subst 31343 31102 31065 31112 31345
= 1 31342
addS 31102 1
law 31348
subst 31347 31341 31337 31349 31345
subst 31340 31341 31305 31346 31350
= 31334 193
+ 31328 1
+ 894 5
= 31353 31354
+ 502 1
+ 915 5
= 31356 31357
all 31358
spec 29 59 2918
spec 31359 1 31360
spec 31355 5 31361
refl 31332
law 31363
subst 31352 31331 31336 31362 31364
subst 31335 31337 31305 31351 31365
addS 60 5
law 31367
subst 31330 31332 31305 31366 31368
= 31325 30314
subst 31370 58 60 2918 29468
subst 31326 31327 31305 31369 31371
mulS 6 1
law 31373
subst 31324 29466 31305 31372 31374
intro 31375
gen 31376
mp 31308 31322 31377
gen 31378
mp 63 31303 31379
intro 31380
* 51 193
= 31382 193
imp 56 31383
all 31384
* 51 0
= 31386 0
ind 56
mul0 51
law 31389
mp 31387 31388 31390
* 51 6
= 31392 1
+ 55 51
+ 218 51
= 31395 1
+ 55 0
s 31397
+ 218 0
s 31399
= 31400 1
s 55
= 219 193
refl 31402
law 31404
subst 31403 55 1 2918 31405
= 31400 193
add0 55
law 31408
refl 31398
law 31410
subst 31407 31397 55 31409 31411
subst 31401 31402 193 31406 31412
addS 55 0
law 31414
subst 31396 31398 193 31413 31415
mulS 51 1
law 31417
subst 31393 31394 193 31416 31418
intro 31419
gen 31420
mp 31385 31391 31421
mp 57 31381 31422
intro 31423
= 1680 1
+ 16577 1
+ 1647 5
= 31427 1
= 31427 13
refl 31426
law 31430
subst 31429 16577 0 16612 31431
subst 31428 2 1 18068 31432
mulS 1 0
law 31434
subst 31425 31426 1 31433 31435
gen 31436
mp 54 31424 31437
intro 31438
* 0 193
= 31440 0
imp 49 31441
all 31442
* 0 0
= 31444 0
ind 49
mul0 0
law 31447
mp 31445 31446 31448
* 0 6
= 31450 1
+ 48 0
+ 18070 0
= 31453 1
add0 48
law 31455
subst 31454 48 0 2918 31456
mulS 0 1
law 31458
subst 31451 31452 0 31457 31459
intro 31460
gen 31461
mp 31443 31449 31462
mp 50 31439 31463
intro 31464
= 113 25
imp 31466 18725
= 128 8
imp 31468 18136
all 31469
spec 40 17 2918
spec 31470 5 31471
spec 31467 1 31472
= 135 1
= 6691 1
spec 14 5 8342
subst 31475 13 8 31476 2918
subst 31474 42 8 31477 14131
mp 36 31473 31478
intro 31479
gen 31480
gen 31481
gen 31482
mp 47 31465 31483
intro 31484
+ 17 193
= 31486 30308
imp 31487 37
imp 38 31488
all 31489
= 6407 8347
imp 31491 104
ind 38
subst 31032 8347 1 8352 2918
subst 1450 6407 1 31494 30327
intro 31495
mp 31492 31493 31496
= 30364 9
inj 25 8
law 31499
+ 112 6
= 31501 1
subst 31502 30308 9 31257 2918
= 1 31501
addS 17 1
law 31505
refl 31486
law 31507
subst 31504 31486 30364 31506 31508
subst 30366 31486 9 31503 31509
mp 31498 31500 31510
mp 36 2918 31511
intro 31512
intro 31513
gen 31514
mp 31490 31497 31515
gen 31516
gen 31517
mp 41 31485 31518
intro 31519
+ 112 18
= 31521 1
+ 17696 5
= 31523 1
= 2177 26024
spec 25394 17 25395
spec 31525 1 31526
= 31523 13
spec 4632 5 4633
refl 19
law 31530
subst 31528 18 2433 31529 31531
subst 31524 2434 31 31527 31532
= 1 31523
+ 17696 1
= 31535 26023
spec 4687 5 4688
spec 31536 1 31537
subst 31534 19 20 31538 31531
subst 31522 19 31 31533 31539
gen 31540
gen 31541
gen 31542
mp 35 31520 31543
intro 31544
+ 17 13
+ 135 17
= 1 31547
spec 4687 1 4688
spec 25393 5 31549
refl 26
law 31551
subst 31548 26 31546 31550 31552
= 31521 113
refl 20
law 31555
subst 31554 8 13 13811 31556
subst 31522 31546 26 31553 31557
subst 31524 20 26 31558 31538
gen 31559
gen 31560
gen 31561
mp 30 31545 31562
intro 31563
+ 18 193
+ 17 30308
= 31565 31566
imp 21 31567
all 31568
+ 8 0
+ 5 8347
= 31570 31571
ind 21
+ 18 0
= 31574 1
= 18 25
= 1 6407
refl 8347
law 31578
subst 31577 8347 1 8352 31579
refl 8
law 31581
subst 31576 1 8347 31580 31582
add0 8
law 31584
subst 31575 8 31571 31583 31585
mp 31572 31573 31586
+ 17696 6
= 31588 1
s 19
s 31523
= 31591 1
s 20
s 31521
= 31594 1
+ 17 9
+ 112 31210
= 31597 113
= 1 30322
subst 31599 30308 9 31257 30338
refl 31596
law 31601
subst 31598 9 30308 31600 31602
= 1 31597
addS 17 8
law 31605
subst 31604 31596 31593 31606 31602
subst 31595 31596 31566 31603 31607
= 31591 193
refl 31590
law 31610
subst 31609 19 20 2918 31611
subst 31592 31593 31566 31608 31612
addS 18 1
law 31614
subst 31589 31590 31566 31613 31615
intro 31616
gen 31617
mp 31569 31587 31618
gen 31619
gen 31620
mp 24 31564 31621
intro 31622
= 30308 27751
imp 14 31624
all 31625
= 8347 2
ind 14
= 1 5070
refl 2
law 31630
subst 31629 2 1 18068 31631
subst 31030 1 2 31632 8352
mp 31627 31628 31633
= 31210 1
s 13
= 1 27754
spec 11 1 2918
spec 10 5 31638
subst 31637 27751 31636 31639 27783
= 31210 193
refl 9
law 31642
subst 31641 8 13 2918 31643
subst 31635 31636 27751 31640 31644
subst 30323 9 27751 31645 31257
intro 31646
gen 31647
mp 31626 31634 31648
gen 31649
mp 16 31623 31650
intro 31651
+ 6 193
s 30308
= 31653 31654
imp 10 31655
all 31656
+ 193 0
= 31658 8348
ind 10
+ 6 0
= 31661 1
subst 30262 1 8347 31580 30284
add0 193
law 31664
subst 31662 193 8348 31663 31665
mp 31659 31660 31666
+ 168 6
= 31668 1
s 7
s 27757
= 31671 1
s 9
s 31210
= 31674 193
refl 31673
law 31676
subst 31675 9 30308 31600 31677
= 31671 193
refl 31670
law 31680
subst 31679 7 9 2918 31681
subst 31672 31673 31654 31678 31682
addS 6 1
law 31684
subst 31669 31670 31654 31683 31685
intro 31686
gen 31687
mp 31657 31667 31688
gen 31689
mp 12 31652 31690
intro 31691
+ 0 193
= 31693 193
imp 3 31694
all 31695
+ 0 0
= 31697 0
ind 3
add0 0
law 31700
mp 31698 31699 31701
+ 0 6
= 31703 1
s 2
s 5070
= 31706 193
refl 31705
law 31708
subst 31707 2 1 2918 31709
addS 0 1
law 31711
subst 31704 31705 193 31710 31712
intro 31713
gen 31714
mp 31696 31702 31715
mp 4 31692 31716"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 4 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ n0)) = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((Nat.succ (Nat.succ n0)) * n11) + n12) = (n10 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n7) → False)) → False) → (n8 = n11)) → ((((∀ n12 : Nat, (((n7 + n12) = n11) → False)) → False) → (n8 = n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ n3))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n3)))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n7) → False)) → False))) → (((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n8)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n8))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n10 = 0) → (n11 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n10) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n10) → False)) → False) → ((((n10 * n11) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ n0)) = 0) → (n12 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((Nat.succ (Nat.succ n0)) * n12) + n13) = (n11 + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n8) → False)) → False) → (n9 = n12)) → ((((∀ n13 : Nat, (((n8 + n13) = n12) → False)) → False) → (n9 = n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n2) * n5))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n1) → False)) → False))) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ n6))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n7) → False)) → False))) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n4) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n7))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n1))))) ∧ (((((Nat.succ (Nat.succ n0)) = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ n0)))) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ (Nat.succ n0)))) ∧ ((((Nat.succ (Nat.succ n0)) * n11) + n12) = (n10 + ((Nat.succ n0) * n7))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = n7)) → (n8 = n11)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n11)) → (n8 = n7)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ n3))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n3)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n1) + n8) = n7)))) → ((∃ n7 : Nat, ((n3 + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n0))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n8)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n8))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)))))))) ∧ ((((n10 = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n10)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n10)) ∧ (((n10 * n11) + n13) = n1))))) ∧ (((((Nat.succ (Nat.succ n0)) = 0) → (n12 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ n0)))) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ n0)))) ∧ ((((Nat.succ (Nat.succ n0)) * n12) + n13) = (n11 + ((Nat.succ n0) * n8))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = n8)) → (n9 = n12)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n12)) → (n9 = n8))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n2) * n5))) + n6)))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, ((n7 + n8) = n1)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ n6))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n6)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n1) + n8) = n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n4) + n7) = n1))))) → (((((Nat.succ n0) = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n0))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)))))))) → (∃ n7 : Nat, (((Nat.succ n1) + n7) = n6))))))))))))))))))) :=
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
