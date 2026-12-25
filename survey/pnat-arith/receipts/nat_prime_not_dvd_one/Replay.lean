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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 11 1
imp 26 7
all 27
imp 28 7
imp 29 7
imp 25 30
all 31"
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
= 8 17
imp 175 89
all 176
imp 177 89
imp 178 104
imp 108 179
all 180
all 181
+ 51 1
= 183 5
imp 184 89
all 185
imp 186 89
= 25 69
imp 188 89
all 189
imp 190 89
imp 187 191
all 192
all 193
= 70 5
imp 195 89
all 196
imp 197 89
imp 163 108
imp 198 199
all 200
all 201
= 48 5
imp 203 89
all 204
imp 205 89
imp 206 162
all 207
= 59 17
imp 209 89
all 210
imp 211 89
imp 212 104
imp 198 213
all 214
all 215
= 59 51
imp 217 89
all 218
imp 219 89
= 1 51
imp 220 221
all 222
= 51 1
s 51
+ 225 1
= 226 5
imp 227 89
all 228
imp 229 89
imp 224 89
imp 230 231
hyp
spec 160 51 233
spec 232 1 234
imp 221 89
= 1 5
imp 236 237
imp 212 238
all 239
imp 240 89
imp 230 241
mp 230 233 233
intro 243
intro 244
mp 242 233 245
intro 246
dne 247
mp 230 235 248
refl 1
law 250
subst 237 1 51 233 251
mp 224 249 252
intro 253
spec 222 1 233
mp 220 255 233
mp 221 254 256
intro 257
intro 258
gen 259
intro 260
spec 215 1 233
spec 214 51 262
mp 220 263 233
spec 92 1 233
mp 92 264 265
intro 266
gen 267
mp 223 261 268
intro 269
= 5 0
imp 271 89
= 8 112
imp 273 89
all 274
imp 275 89
= 17 1
imp 276 277
imp 121 278
spec 181 5 233
spec 279 1 280
* 112 1
= 282 5
imp 283 89
all 284
imp 285 89
imp 163 121
imp 286 287
spec 201 5 233
spec 288 1 289
mp 198 290 233
mp 163 291 233
mp 108 281 292
spec 201 1 233
spec 200 5 294
mp 212 295 233
mp 272 296 233
mp 178 293 297
mp 104 233 298
intro 299
= 1 17
refl 5
law 302
subst 301 5 0 233 303
subst 104 0 5 304 233
intro 305
= 48 17
imp 307 89
all 308
imp 309 89
spec 207 5 233
= 59 112
imp 312 89
all 313
imp 314 89
subst 315 1 0 233 233
mp 310 311 316
mp 271 306 317
subst 237 1 5 318 251
mp 104 233 319
intro 320
mp 163 300 321
intro 322
dne 323
mp 104 233 324
intro 325
subst 237 1 0 233 251
subst 277 0 1 327 233
intro 328
spec 207 1 233
subst 212 5 0 233 233
mp 206 330 331
mp 162 329 332
mp 104 233 333
intro 334
mp 272 326 335
intro 336
dne 337
intro 338
intro 339
gen 340
gen 341
mp 216 270 342
intro 343
spec 49 1 233
* 0 5
= 1 346
refl 48
law 348
subst 347 48 5 233 349
subst 277 48 0 345 350
mp 271 233 351
intro 352
gen 353
mp 205 233 354
intro 355
dne 356
intro 357
gen 358
mp 208 344 359
intro 360
+ 135 1
= 362 17
imp 363 89
all 364
imp 365 89
= 113 135
imp 367 89
all 368
imp 369 89
= 128 133
imp 371 89
all 372
imp 373 89
= 134 5
imp 375 89
all 376
imp 377 89
= 128 5
imp 379 89
all 380
imp 381 89
imp 378 382
imp 374 383
v n5
+ 385 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 5
imp 391 89
all 392
imp 393 89
imp 108 394
imp 390 395
all 396
spec 125 17 233
spec 397 70 398
spec 384 5 399
* 127 5
= 128 401
imp 402 89
all 403
imp 404 89
imp 187 405
spec 193 17 233
spec 406 1 407
= 0 1
imp 409 89
imp 410 187
imp 102 411
spec 173 0 233
spec 412 1 413
spec 102 1 233
mp 102 414 415
refl 0
law 417
subst 162 0 1 233 418
mp 162 233 419
intro 420
mp 410 416 421
mp 187 408 422
mp 370 400 423
= 135 1
imp 425 378
spec 110 70 233
spec 426 5 427
mp 195 428 233
mp 366 424 429
intro 430
* 17 0
mul0 17
law 433
= 135 282
refl 70
law 436
subst 435 1 0 233 437
subst 425 432 0 434 438
= 1 135
subst 440 70 5 233 437
subst 277 70 0 439 441
mp 271 233 442
intro 443
mp 163 431 444
mp 117 233 445
intro 446
gen 447
mp 197 233 448
intro 449
dne 450
intro 451
intro 452
gen 453
gen 454
mp 202 361 455
intro 456
* 17 51
+ 458 1
= 459 69
imp 460 89
all 461
imp 462 89
= 25 458
imp 464 89
all 465
imp 466 89
* 112 51
= 113 468
imp 469 89
all 470
imp 471 89
+ 468 1
= 473 5
imp 474 89
all 475
imp 476 89
imp 477 121
imp 472 478
= 128 17
imp 480 89
all 481
imp 482 89
imp 108 382
imp 483 484
all 485
* 5 51
spec 125 5 233
spec 486 487 488
spec 479 59 489
= 5 487
imp 277 121
spec 110 5 233
spec 492 487 493
= 1 458
spec 53 5 233
refl 487
law 497
subst 495 487 5 496 498
mp 491 494 499
mp 467 490 500
= 25 17
imp 502 89
all 503
imp 504 89
= 113 112
imp 506 89
all 507
imp 508 89
= 473 135
imp 510 89
all 511
imp 512 89
imp 187 513
imp 509 514
= 128 127
imp 516 89
all 517
imp 518 89
= 134 401
imp 520 89
all 521
imp 522 89
imp 108 523
imp 519 524
all 525
= 386 112
imp 527 89
all 528
imp 529 89
* 385 17
+ 531 1
= 532 135
imp 533 89
all 534
imp 535 89
imp 108 536
imp 530 537
all 538
all 539
spec 144 5 233
spec 540 5 541
spec 526 51 542
spec 515 1 543
spec 97 5 233
mp 505 544 545
mp 187 546 233
mp 463 501 547
intro 548
gen 549
gen 550
mp 194 457 551
intro 552
= 153 17
imp 554 89
all 555
imp 556 89
spec 150 5 233
s 112
+ 559 1
= 560 17
imp 561 89
all 562
imp 563 89
= 560 5
imp 565 89
all 566
imp 567 89
imp 108 568
imp 564 569
s 127
+ 571 1
= 572 17
imp 573 89
all 574
imp 575 89
= 572 5
imp 577 89
all 578
imp 579 89
imp 108 580
imp 576 581
all 582
spec 125 6 233
spec 583 1 584
spec 570 5 585
imp 277 89
imp 587 568
imp 121 588
spec 173 5 233
spec 589 1 590
mp 108 591 233
mp 158 592 233
mp 157 586 593
mp 178 594 233
mp 557 558 595
intro 596
dne 597
intro 598
intro 599
gen 600
gen 601
mp 182 553 602
intro 603
spec 169 1 233
mp 163 605 233
= 572 112
imp 607 89
all 608
imp 609 89
spec 608 1 233
+ 571 5
= 612 1
+ 112 5
= 1 112
+ 127 17
= 1 616
refl 614
law 618
subst 617 614 17 233 619
refl 17
law 621
subst 615 17 614 620 622
= 612 128
subst 301 5 164 233 303
+ 1 112
+ 51 626
+ 112 164
+ 127 6
= 1 629
= 629 1
+ 112 183
+ 51 5
+ 127 633
= 634 1
+ 51 113
+ 127 5
+ 51 637
= 638 183
+ 1 127
= 128 640
spec 15 112 233
spec 641 1 642
refl 636
law 644
subst 639 113 626 643 645
+ 127 183
+ 51 128
= 647 648
+ 385 8
+ 5 386
= 650 651
all 652
spec 34 112 233
spec 653 51 654
spec 649 1 655
subst 635 636 627 646 656
= 629 128
= 6 1
+ 1 51
spec 15 1 233
spec 14 51 661
+ 5 51
= 1 663
= 663 1
+ 1 0
s 666
+ 5 0
s 668
= 669 164
add0 1
law 671
refl 667
law 673
subst 670 666 1 672 674
addS 1 0
law 676
subst 665 667 164 675 677
refl 660
law 679
subst 664 660 164 678 680
subst 659 660 183 662 681
refl 628
law 683
subst 658 164 183 682 684
subst 631 632 627 657 685
subst 630 628 627 686 684
+ 51 112
+ 688 1
+ 51 127
+ 690 5
= 691 1
+ 690 1
= 693 648
+ 633 1
+ 51 8
= 695 696
all 697
spec 23 51 233
spec 698 112 699
spec 694 1 700
subst 692 636 627 646 701
= 612 13
= 571 1
+ 112 51
spec 641 51 642
+ 127 51
= 1 707
= 707 1
+ 112 0
s 710
+ 127 0
s 712
= 713 164
add0 112
law 715
refl 711
law 717
subst 714 710 112 716 718
addS 112 0
law 720
subst 709 711 559 719 721
refl 705
law 723
subst 708 705 559 722 724
subst 704 705 688 706 725
refl 560
law 727
subst 703 559 688 726 728
subst 613 689 627 702 729
subst 613 627 628 687 730
subst 624 164 5 625 731
subst 613 614 17 623 732
mp 561 611 733
intro 734
mp 610 233 735
intro 736
gen 737
mp 167 606 738
intro 739
dne 740
mp 564 233 741
intro 742
= 112 1
= 112 113
= 1 710
+ 17 0
add0 17
law 748
refl 747
law 750
subst 746 747 17 749 751
subst 745 0 1 327 752
subst 744 25 5 233 753
mp 37 233 754
intro 755
dne 756
mp 564 233 757
intro 758
mp 163 743 759
intro 760
dne 761
mp 564 233 762
intro 763
gen 764
mp 107 233 765
intro 766
dne 767
intro 768
intro 769
gen 770
gen 771
mp 174 604 772
intro 773
= 164 0
imp 775 89
= 6 164
imp 777 89
all 778
imp 779 89
imp 776 780
imp 169 781
all 782
= 0 0
imp 784 89
= 0 164
imp 786 89
all 787
imp 788 89
imp 785 789
ind 169
mp 784 233 418
intro 792
dne 793
intro 794
mp 790 791 795
= 164 164
spec 778 1 233
refl 164
law 799
mp 797 798 800
intro 801
intro 802
intro 803
gen 804
mp 783 796 805
mp 170 774 806
intro 807
mp 157 586 233
spec 110 1 233
spec 109 5 810
subst 301 5 1 233 303
mp 237 811 812
mp 178 809 813
mp 557 558 814
intro 815
intro 816
gen 817
gen 818
mp 161 808 819
intro 820
nz 1
law 822
+ 5 164
= 824 668
+ 1 6
= 826 666
= 6 0
imp 827 828
+ 1 152
= 830 13
= 152 5
imp 831 832
all 833
spec 46 164 233
spec 834 0 835
spec 829 5 836
+ 17 6
= 838 1
+ 152 5
= 840 1
= 1 747
add0 5
law 843
refl 668
law 845
subst 842 668 5 844 846
subst 841 5 668 847 233
+ 51 13
= 1 840
+ 51 17
+ 851 5
= 852 1
+ 51 18
= 854 183
= 25 42
spec 15 5 233
spec 856 1 857
refl 696
law 859
subst 855 8 13 858 860
+ 851 1
+ 51 25
= 862 863
spec 698 5 699
spec 864 1 865
subst 853 696 849 861 866
= 840 13
= 152 1
spec 856 51 857
+ 17 51
= 1 871
= 871 1
s 747
= 874 164
refl 669
law 876
subst 875 668 5 844 877
addS 5 0
law 879
subst 873 669 6 878 880
refl 663
law 882
subst 872 663 6 881 883
subst 869 663 633 870 884
refl 7
law 886
subst 868 6 633 885 887
subst 841 695 849 867 888
subst 850 7 849 889 887
+ 5 183
+ 17 633
= 892 1
+ 17 183
= 894 863
+ 112 8
+ 5 113
= 896 897
all 898
spec 34 5 233
spec 899 51 900
spec 895 1 901
subst 893 696 849 861 902
= 838 25
refl 824
law 905
subst 904 164 183 682 906
subst 839 891 849 903 907
subst 839 849 7 890 908
subst 839 7 668 848 909
mp 825 837 910
mp 775 823 911
mp 89 233 912
intro 913
gen 914
mp 148 233 915
intro 916
dne 917
intro 918
gen 919
mp 151 821 920
intro 921
* 385 112
+ 923 1
= 924 133
imp 925 89
all 926
imp 927 89
v n6
* 929 127
+ 930 1
= 931 923
imp 932 89
all 933
imp 934 89
* 5 112
* 127 1
+ 936 937
+ 923 938
= 939 133
spec 933 938 233
* 17 127
+ 942 64
+ 930 943
* 1 112
= 944 945
+ 385 5
= 1 385
+ 929 17
= 1 949
refl 947
law 951
subst 950 947 127 233 952
refl 127
law 954
subst 948 127 947 953 955
* 949 5
+ 942 957
+ 930 958
* 949 1
= 959 960
= 1 637
refl 113
law 963
subst 962 113 17 233 964
subst 615 17 113 965 622
= 959 1
* 1 385
* 112 385
+ 936 969
+ 968 970
+ 64 971
* 947 113
* 949 637
= 1 974
= 974 1
+ 5 385
* 977 626
+ 17 929
+ 5 127
* 979 980
= 981 1
+ 64 936
+ 968 969
+ 983 984
* 5 17
+ 986 942
* 5 929
* 127 929
+ 988 989
+ 987 990
= 991 1
+ 936 984
+ 64 993
+ 942 990
+ 986 995
+ 986 1
= 996 997
+ 988 1
+ 942 999
+ 942 1
+ 988 1001
= 1000 1002
+ 969 8
+ 969 1
+ 5 1005
= 1004 1006
all 1007
spec 34 936 233
spec 1008 968 1009
spec 1003 969 1010
refl 994
law 1012
subst 998 993 971 1011 1013
+ 987 1
+ 986 1001
= 1015 1016
* 17 112
+ 1018 5
+ 1019 1
+ 1018 8
= 1020 1021
all 1022
spec 23 64 233
spec 1023 936 1024
spec 1017 984 1025
subst 992 994 972 1014 1026
* 5 626
* 385 626
+ 1028 1029
* 17 980
* 929 980
+ 1031 1032
= 1033 1
+ 983 1029
+ 987 1032
= 1036 1015
= 1032 1
* 385 1
+ 1039 923
* 929 5
+ 1041 930
= 1042 1
+ 968 923
+ 988 930
= 1045 999
* 929 1
* 1 929
= 1047 1048
spec 66 385 233
spec 1049 112 1050
refl 1044
law 1052
subst 1046 923 969 1051 1053
+ 1 930
= 1042 1055
spec 1049 1 1050
refl 1040
law 1058
subst 1056 1039 968 1057 1059
subst 1043 1044 984 1054 1060
* 929 8
+ 1041 1047
= 1062 1063
v n7
* 1065 8
* 1065 5
* 1065 1
+ 1067 1068
= 1066 1069
all 1070
spec 74 385 233
spec 1071 1 1072
spec 1064 112 1073
subst 1038 1040 984 1061 1074
refl 1035
law 1076
subst 1037 1029 984 1075 1077
+ 1 1032
= 1033 1079
= 1031 1
+ 59 936
+ 69 942
+ 1 942
= 1083 1084
* 1 17
= 70 1086
spec 66 5 233
spec 1087 1 1088
refl 1082
law 1090
subst 1085 59 64 1089 1091
* 112 8
+ 135 282
= 1093 1094
all 1095
spec 74 5 233
spec 1096 1 1097
spec 72 112 1098
subst 1081 1082 983 1092 1099
refl 1030
law 1101
subst 1080 1028 983 1100 1102
subst 1034 1035 985 1078 1103
* 979 1
+ 70 1047
= 1105 1106
* 614 1
+ 282 59
= 1108 1109
all 1110
spec 80 5 233
spec 1111 385 1112
spec 1107 626 1113
subst 982 1030 985 1104 1114
subst 982 985 972 1027 1115
* 977 113
* 979 637
= 1118 1105
refl 1117
law 1120
subst 1119 113 626 643 1121
* 1 637
= 974 1123
+ 929 1
+ 1 929
= 1125 1126
spec 15 385 233
spec 1127 5 1128
refl 973
law 1130
subst 1124 947 977 1129 1131
subst 976 1117 978 1122 1132
subst 976 978 972 1116 1133
subst 975 973 972 1134 1131
+ 968 936
+ 64 1136
+ 969 1137
+ 988 942
+ 986 1139
+ 989 1140
= 1141 1
+ 969 1136
+ 64 1143
+ 989 1139
+ 986 1145
= 1146 997
= 1145 1
+ 969 936
+ 968 1149
+ 989 942
+ 988 1151
= 1152 999
+ 989 1
+ 1 989
= 1154 1155
spec 15 969 233
spec 1156 936 1157
refl 1150
law 1159
subst 1153 1149 970 1158 1160
+ 989 999
+ 988 1154
= 1162 1163
* 385 1065
+ 1165 8
+ 1165 1
+ 5 1167
= 1166 1168
all 1169
spec 34 969 233
spec 1170 968 1171
spec 1164 936 1172
subst 1148 1150 971 1161 1173
refl 1144
law 1175
subst 1147 1143 971 1174 1176
+ 989 997
+ 986 1154
= 1178 1179
spec 1170 64 1171
spec 1180 1136 1181
subst 1142 1144 972 1177 1182
* 947 1
+ 936 1184
+ 969 1185
+ 989 958
= 1187 1154
= 958 1
+ 64 968
+ 936 1190
+ 986 988
+ 942 1192
= 1193 1
+ 936 968
+ 64 1195
+ 942 988
+ 986 1197
= 1198 997
= 1001 1084
spec 15 936 233
spec 1200 968 1201
refl 1196
law 1203
subst 1199 1195 1136 1202 1204
+ 942 997
= 1206 1016
spec 1008 64 1009
spec 1207 968 1208
subst 1194 1196 1137 1205 1209
= 958 1001
= 957 1
* 977 1
* 979 5
= 1214 1
+ 59 1039
+ 69 1041
= 1217 1
+ 64 1039
+ 986 1041
= 1220 997
refl 1219
law 1222
subst 1221 1039 968 1057 1223
+ 1 1041
= 1217 1225
refl 1216
law 1227
subst 1226 59 64 1089 1228
subst 1218 1219 1190 1224 1229
spec 1107 1 1113
subst 1215 1216 1190 1230 1231
= 957 64
refl 1184
law 1234
subst 1233 947 977 1129 1235
subst 1212 1213 1190 1232 1236
refl 1185
law 1238
subst 1211 1184 1190 1237 1239
subst 1189 1191 1137 1210 1240
refl 1186
law 1242
subst 1188 1185 1137 1241 1243
+ 1 958
= 959 1245
+ 923 1185
refl 1247
law 1248
subst 1246 923 969 1051 1249
subst 967 1186 1138 1244 1250
subst 967 1138 972 1183 1251
subst 967 972 973 1135 1252
subst 961 113 17 966 1253
subst 946 947 127 956 1254
mp 940 941 1255
intro 1256
mp 935 233 1257
intro 1258
gen 1259
mp 116 233 1260
intro 1261
dne 1262
mp 928 233 1263
intro 1264
gen 1265
mp 131 233 1266
intro 1267
dne 1268
intro 1269
intro 1270
gen 1271
gen 1272
gen 1273
gen 1274
mp 145 922 1275
intro 1276
+ 127 8
= 1278 17
spec 528 8 233
+ 385 18
= 1281 1
= 1281 13
= 1 127
+ 385 17
= 1 1285
refl 637
law 1287
subst 1286 637 112 233 1288
refl 112
law 1290
subst 1284 112 637 1289 1291
+ 1 980
+ 637 1
+ 1285 5
= 1 1295
= 1295 1
+ 980 1
+ 17 385
+ 1299 5
= 1300 1
+ 5 640
spec 899 1 900
spec 32 127 1303
+ 5 128
+ 17 947
= 1306 25
+ 1 385
= 386 1308
spec 15 127 233
spec 1309 1 1310
refl 1305
law 1312
subst 1307 128 640 1311 1313
+ 1299 1
+ 17 386
= 1315 1316
+ 614 1
= 1318 896
all 1319
spec 23 5 233
spec 1320 127 1321
spec 1317 1 1322
subst 1301 1305 1302 1314 1323
subst 1301 1302 1293 1304 1324
= 1295 13
spec 1309 5 1310
refl 1294
law 1328
subst 1326 637 980 1327 1329
subst 1297 1298 1293 1325 1330
subst 1296 1294 1293 1331 1329
+ 127 13
+ 5 17
+ 385 1334
= 1335 1
+ 1 637
+ 5 1285
= 1338 8
refl 1337
law 1340
subst 1339 637 980 1327 1341
+ 929 8
+ 5 1125
= 1343 1344
all 1345
spec 34 127 233
spec 1346 1 1347
spec 652 5 1348
subst 1336 1337 1293 1342 1349
= 1281 386
refl 1278
law 1352
subst 1351 8 13 858 1353
subst 1282 1333 1293 1350 1354
subst 1282 1293 1294 1332 1355
subst 1283 637 112 1292 1356
subst 1282 113 17 966 1357
mp 1279 1280 1358
intro 1359
mp 530 233 1360
intro 1361
gen 1362
mp 116 233 1363
intro 1364
dne 1365
mp 483 233 1366
intro 1367
gen 1368
mp 116 233 1369
intro 1370
dne 1371
intro 1372
intro 1373
gen 1374
gen 1375
gen 1376
mp 126 1277 1377
intro 1378
= 668 1
spec 106 0 233
= 747 1
subst 1382 5 1 233 844
mp 1380 1381 1383
intro 1384
intro 1385
gen 1386
gen 1387
mp 111 1379 1388
intro 1389
spec 100 1 233
spec 3 1 233
mp 3 1391 1392
intro 1393
gen 1394
mp 103 1390 1395
intro 1396
= 666 1
spec 95 0 233
mp 1398 1399 672
intro 1400
gen 1401
mp 98 1397 1402
intro 1403
spec 90 1 233
spec 56 1 233
mp 56 1405 1406
intro 1407
gen 1408
mp 93 1404 1409
intro 1410
* 69 164
* 5 164
* 17 1413
= 1412 1414
imp 84 1415
all 1416
* 59 0
* 1 0
* 5 1419
= 1418 1420
ind 84
* 69 0
= 1423 1
* 5 0
= 432 70
= 1 1425
mul0 1
law 1428
refl 1419
law 1430
subst 1427 1419 0 1429 1431
refl 1425
law 1433
subst 1426 0 1419 1432 1434
= 1 432
mul0 5
law 1437
subst 1436 1425 0 1438 1434
subst 409 1425 1420 1435 1439
mul0 59
law 1441
subst 1424 0 1420 1440 1442
mp 1421 1422 1443
* 112 17
* 1445 6
= 1446 1
+ 82 69
* 1445 5
+ 1449 1445
= 1450 1
+ 83 69
* 112 69
+ 1453 1445
= 1454 1
+ 59 5
* 17 1456
+ 69 17
* 112 1458
= 1459 282
* 17 6
= 1 1461
mulS 5 1
law 1463
refl 1413
law 1465
subst 1462 1413 1456 1464 1466
refl 1457
law 1468
subst 1460 1456 1413 1467 1469
= 1 1459
+ 69 1
* 112 1472
+ 1453 282
= 1473 1474
* 127 8
+ 401 937
= 1476 1477
all 1478
spec 74 17 233
spec 1479 59 1480
spec 1475 5 1481
subst 1471 1457 1452 1482 1469
subst 1455 1457 1414 1470 1483
+ 1 1445
= 1450 1485
refl 1448
law 1487
subst 1486 82 83 233 1488
subst 1451 1452 1414 1484 1489
mulS 69 1
law 1491
subst 1447 1448 1414 1490 1492
intro 1493
gen 1494
mp 1417 1444 1495
gen 1496
gen 1497
mp 87 1411 1498
intro 1499
+ 112 17
* 1501 5
= 1502 1
* 1 18
* 5 1501
= 1505 1
+ 1086 64
+ 936 986
= 1508 1
+ 70 64
+ 135 986
= 1511 362
spec 66 1 233
spec 65 5 1513
refl 1510
law 1515
subst 1512 64 59 1514 1516
+ 1 986
= 1508 1518
spec 65 17 1513
refl 1507
law 1521
subst 1519 1086 70 1520 1522
subst 1509 1510 77 1517 1523
* 5 113
+ 936 59
= 1525 1526
spec 74 1 233
spec 73 17 1528
spec 1527 5 1529
subst 1506 1507 77 1524 1530
* 1501 1
* 1 1501
= 1532 1533
spec 66 18 233
spec 1534 1 1535
subst 1503 1504 77 1531 1536
gen 1537
gen 1538
gen 1539
mp 81 1500 1540
intro 1541
* 17 824
* 17 164
+ 69 1544
= 1543 1545
imp 72 1546
all 1547
* 5 666
+ 59 1425
= 1549 1550
ind 72
* 17 668
= 1553 1
= 69 1
+ 59 0
+ 69 0
= 1557 1472
refl 1556
law 1559
subst 1558 0 1425 1439 1560
= 1 1557
add0 59
law 1563
subst 1562 1556 59 1564 1560
subst 1555 1556 1550 1561 1565
= 1553 70
refl 1549
law 1568
subst 1567 666 1 672 1569
subst 1554 59 1550 1566 1570
mp 1551 1552 1571
* 112 838
= 1573 1
* 17 9
s 18
* 112 1576
= 1577 1
+ 68 17
* 112 18
+ 1580 112
= 1581 1
+ 71 17
+ 1445 135
+ 1584 112
= 1585 1
+ 70 17
+ 69 1587
+ 135 112
+ 1445 1589
+ 1445 1
= 1590 1591
* 112 6
= 1 1593
mulS 17 1
law 1595
refl 1544
law 1597
subst 1594 1544 1587 1596 1598
refl 1588
law 1600
subst 1592 1587 1544 1599 1601
+ 1584 1
+ 1445 362
= 1603 1604
* 127 112
+ 1606 5
+ 1607 1
+ 1606 8
= 1608 1609
all 1610
spec 23 69 233
spec 1611 70 1612
spec 1605 17 1613
subst 1586 1588 1545 1602 1614
= 1581 626
refl 1579
law 1617
subst 1616 68 71 233 1618
subst 1582 1583 1545 1615 1619
mulS 17 8
law 1621
subst 1578 1579 1545 1620 1622
= 1573 282
addS 5 1
law 1625
refl 1543
law 1627
subst 1624 824 9 1626 1628
subst 1574 1575 1545 1623 1629
intro 1630
gen 1631
mp 1548 1572 1632
gen 1633
gen 1634
mp 75 1542 1635
intro 1636
* 164 5
= 1413 1638
imp 65 1639
all 1640
= 1419 48
ind 65
= 1425 1
subst 347 48 0 345 349
subst 1644 0 48 1645 1429
mp 1642 1643 1646
= 1461 1
= 1458 1
+ 64 5
* 6 17
= 1 1651
spec 62 1 233
spec 61 5 1653
refl 1638
law 1655
subst 1652 1638 1650 1654 1656
= 1458 42
refl 1456
law 1659
subst 1658 59 64 233 1660
subst 1649 1650 1638 1657 1661
subst 1648 1456 1638 1662 1464
intro 1663
gen 1664
mp 1641 1647 1665
gen 1666
mp 67 1637 1667
intro 1668
* 6 164
+ 1413 164
= 1670 1671
imp 61 1672
all 1673
* 164 0
+ 1419 0
= 1675 1676
ind 61
* 6 0
= 1679 1
+ 1425 0
= 1 1681
add0 1419
law 1683
refl 1676
law 1685
subst 1682 1676 1419 1684 1686
subst 409 1419 1676 1687 1432
mul0 164
law 1689
subst 1680 0 1676 1688 1690
mp 1677 1678 1691
* 152 6
= 1693 1
+ 58 6
* 152 5
+ 1696 152
= 1697 1
+ 60 6
+ 69 5
+ 1700 152
= 1701 1
+ 60 5
s 1703
+ 1700 17
s 1705
= 1706 1
+ 1456 1
s 1708
+ 1458 5
s 1710
= 1711 1
+ 1456 164
+ 1458 6
= 1714 826
refl 1713
law 1716
subst 1715 1456 1413 1467 1717
= 1 1714
addS 1456 1
law 1720
subst 1719 1713 1709 1721 1717
subst 1712 1713 1671 1718 1722
= 1706 164
+ 1700 1
+ 1472 5
= 1725 1726
+ 1445 5
+ 1728 1
+ 1591 5
= 1729 1730
all 1731
spec 29 59 233
spec 1732 1 1733
spec 1727 5 1734
refl 1704
law 1736
subst 1724 1703 1708 1735 1737
subst 1707 1709 1671 1723 1738
addS 60 5
law 1740
subst 1702 1704 1671 1739 1741
= 1697 830
refl 1695
law 1744
subst 1743 58 60 233 1745
subst 1698 1699 1671 1742 1746
mulS 6 1
law 1748
subst 1694 1695 1671 1747 1749
intro 1750
gen 1751
mp 1674 1692 1752
gen 1753
mp 63 1669 1754
intro 1755
* 51 164
= 1757 164
imp 56 1758
all 1759
* 51 0
= 1761 0
ind 56
mul0 51
law 1764
mp 1762 1763 1765
* 51 6
= 1767 1
+ 55 51
* 51 5
+ 1770 51
= 1771 1
+ 55 0
s 1773
+ 1770 0
s 1775
= 1776 1
s 55
s 1770
= 1779 164
refl 1778
law 1781
subst 1780 55 1 233 1782
= 1776 164
add0 55
law 1785
refl 1774
law 1787
subst 1784 1773 55 1786 1788
subst 1777 1778 164 1783 1789
addS 55 0
law 1791
subst 1772 1774 164 1790 1792
mulS 51 1
law 1794
subst 1768 1769 164 1793 1795
intro 1796
gen 1797
mp 1760 1766 1798
mp 57 1756 1799
intro 1800
= 487 1
+ 1419 1
+ 1425 5
= 1804 1
= 1804 13
refl 1803
law 1807
subst 1806 1419 0 1429 1808
subst 1805 2 1 1392 1809
mulS 1 0
law 1811
subst 1802 1803 1 1810 1812
gen 1813
mp 54 1801 1814
intro 1815
* 0 164
= 1817 0
imp 49 1818
all 1819
* 0 0
= 1821 0
ind 49
mul0 0
law 1824
mp 1822 1823 1825
* 0 6
= 1827 1
+ 48 0
+ 346 0
= 1830 1
add0 48
law 1832
subst 1831 48 0 233 1833
mulS 0 1
law 1835
subst 1828 1829 0 1834 1836
intro 1837
gen 1838
mp 1820 1826 1839
mp 50 1816 1840
intro 1841
= 113 25
= 112 17
imp 1843 1844
= 128 8
= 127 5
imp 1846 1847
all 1848
spec 40 17 233
spec 1849 5 1850
spec 1845 1 1851
= 614 1
+ 5 112
= 1854 1
spec 14 5 661
subst 1855 13 8 1856 233
= 113 626
spec 15 17 233
spec 1858 1 1859
subst 1853 42 8 1857 1860
mp 36 1852 1861
intro 1862
gen 1863
gen 1864
gen 1865
mp 47 1842 1866
intro 1867
+ 17 164
= 1869 824
imp 1870 37
imp 38 1871
all 1872
= 668 666
imp 1874 104
ind 38
subst 1382 666 1 672 233
subst 277 668 1 1877 847
intro 1878
mp 1875 1876 1879
s 25
= 1881 9
inj 25 8
law 1883
s 614
= 1885 1
+ 112 6
= 1887 1
subst 1888 824 9 1626 233
= 1 1887
addS 17 1
law 1891
refl 1869
law 1893
subst 1890 1869 1881 1892 1894
subst 1886 1869 9 1889 1895
mp 1882 1884 1896
mp 36 233 1897
intro 1898
intro 1899
gen 1900
mp 1873 1880 1901
gen 1902
gen 1903
mp 41 1868 1904
intro 1905
+ 112 18
= 1907 1
+ 1501 5
= 1909 1
+ 1334 1
+ 17 112
+ 1912 1
+ 17 113
= 1913 1914
spec 1320 17 1321
spec 1915 1 1916
= 1909 13
spec 1858 5 1859
refl 19
law 1920
subst 1918 18 1334 1919 1921
subst 1910 1911 31 1917 1922
= 1 1909
+ 1501 1
+ 112 25
= 1925 1926
= 1294 1278
all 1928
spec 23 17 233
spec 1929 5 1930
spec 1927 1 1931
subst 1924 19 20 1932 1921
subst 1908 19 31 1923 1933
gen 1934
gen 1935
gen 1936
mp 35 1906 1937
intro 1938
+ 17 13
+ 614 17
= 1 1941
spec 1929 1 1930
spec 1319 5 1943
refl 26
law 1945
subst 1942 26 1940 1944 1946
= 1907 113
refl 20
law 1949
subst 1948 8 13 858 1950
subst 1908 1940 26 1947 1951
subst 1910 20 26 1952 1932
gen 1953
gen 1954
gen 1955
mp 30 1939 1956
intro 1957
+ 18 164
+ 17 824
= 1959 1960
imp 21 1961
all 1962
+ 8 0
+ 5 666
= 1964 1965
ind 21
+ 18 0
= 1968 1
= 18 25
= 1 668
refl 666
law 1972
subst 1971 666 1 672 1973
refl 8
law 1975
subst 1970 1 666 1974 1976
add0 8
law 1978
subst 1969 8 1965 1977 1979
mp 1966 1967 1980
+ 1501 6
= 1982 1
s 19
s 1909
= 1985 1
s 20
s 1907
= 1988 1
+ 17 9
+ 112 1576
= 1991 113
= 1 838
subst 1993 824 9 1626 906
refl 1990
law 1995
subst 1992 9 824 1994 1996
= 1 1991
addS 17 8
law 1999
subst 1998 1990 1987 2000 1996
subst 1989 1990 1960 1997 2001
= 1985 164
refl 1984
law 2004
subst 2003 19 20 233 2005
subst 1986 1987 1960 2002 2006
addS 18 1
law 2008
subst 1983 1984 1960 2007 2009
intro 2010
gen 2011
mp 1963 1981 2012
gen 2013
gen 2014
mp 24 1958 2015
intro 2016
+ 164 5
= 824 2018
imp 14 2019
all 2020
= 666 2
ind 14
+ 0 5
= 1 2024
refl 2
law 2026
subst 2025 2 1 1392 2027
subst 1380 1 2 2028 672
mp 2022 2023 2029
= 1576 1
s 13
+ 6 17
= 1 2033
spec 11 1 233
spec 10 5 2035
refl 2018
law 2037
subst 2034 2018 2032 2036 2038
= 1576 164
refl 9
law 2041
subst 2040 8 13 233 2042
subst 2031 2032 2018 2039 2043
subst 839 9 2018 2044 1626
intro 2045
gen 2046
mp 2021 2030 2047
gen 2048
mp 16 2017 2049
intro 2050
+ 6 164
s 824
= 2052 2053
imp 10 2054
all 2055
+ 164 0
= 2057 667
ind 10
+ 6 0
= 2060 1
subst 777 1 666 1974 800
add0 164
law 2063
subst 2061 164 667 2062 2064
mp 2058 2059 2065
+ 152 6
= 2067 1
s 7
s 840
= 2070 1
s 9
s 1576
= 2073 164
refl 2072
law 2075
subst 2074 9 824 1994 2076
= 2070 164
refl 2069
law 2079
subst 2078 7 9 233 2080
subst 2071 2072 2053 2077 2081
addS 6 1
law 2083
subst 2068 2069 2053 2082 2084
intro 2085
gen 2086
mp 2056 2066 2087
gen 2088
mp 12 2051 2089
intro 2090
+ 0 164
= 2092 164
imp 3 2093
all 2094
+ 0 0
= 2096 0
ind 3
add0 0
law 2099
mp 2097 2098 2100
+ 0 6
= 2102 1
s 2
s 2024
= 2105 164
refl 2104
law 2107
subst 2106 2 1 233 2108
addS 0 1
law 2110
subst 2103 2104 164 2109 2111
intro 2112
gen 2113
mp 2095 2101 2114
mp 4 2091 2115"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0))) → False))) :=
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
