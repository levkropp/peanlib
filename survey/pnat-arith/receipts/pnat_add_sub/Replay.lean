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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
+ 4 10
= 12 13
imp 14 6
all 15
imp 16 6
v n1
+ 18 2
+ 10 18
= 19 20
imp 17 21
+ 13 2
= 23 10
imp 24 6
all 25
imp 26 6
= 2 1
imp 27 28
imp 29 6
imp 22 30
imp 31 6
= 2 10
imp 32 33
imp 9 34
all 35
all 36
all 37"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
v n4
+ 72 1
= 73 57
imp 74 44
all 75
imp 76 44
+ 72 17
+ 78 1
+ 57 5
= 79 80
imp 81 44
all 82
imp 83 44
imp 53 84
imp 77 85
all 86
all 87
all 88
all 89
+ 5 17
= 8 91
+ 1 57
= 13 93
= 5 57
imp 94 95
hyp
spec 41 1 97
spec 40 17 98
spec 96 5 99
= 18 1
= 58 93
spec 15 17 97
spec 102 5 103
s 17
+ 105 1
+ 57 17
= 106 107
imp 108 44
all 109
imp 110 44
= 8 18
imp 111 112
+ 107 1
= 114 17
imp 115 44
all 116
imp 117 44
s 0
= 1 119
imp 118 120
imp 121 44
imp 113 122
mp 113 97 97
intro 124
intro 125
mp 123 97 126
intro 127
dne 128
+ 17 119
+ 130 1
= 131 107
imp 132 44
all 133
imp 134 44
= 106 130
imp 136 44
all 137
imp 138 44
s 57
+ 140 1
+ 57 119
= 141 142
imp 143 44
all 144
imp 145 44
+ 142 1
= 147 5
imp 148 44
all 149
imp 150 44
= 141 5
imp 152 44
all 153
imp 154 44
imp 151 155
imp 146 156
s 72
+ 158 1
= 159 17
imp 160 44
all 161
imp 162 44
= 159 5
imp 164 44
all 165
imp 166 44
imp 53 167
imp 163 168
all 169
+ 5 119
spec 70 6 97
spec 170 171 172
spec 157 18 173
= 6 171
= 105 1
imp 176 155
spec 55 6 97
spec 177 171 178
+ 119 5
= 1 130
= 25 37
spec 15 5 97
spec 182 119 183
refl 171
law 185
subst 181 171 180 184 186
= 130 1
+ 5 0
s 189
+ 17 0
s 191
s 1
= 192 193
add0 5
law 195
refl 190
law 197
subst 194 189 5 196 198
addS 5 0
law 200
subst 188 190 6 199 201
subst 181 171 6 202 186
subst 176 171 180 184 203
subst 176 180 171 187 204
mp 175 179 205
mp 139 174 206
+ 17 57
+ 208 1
= 209 107
imp 210 44
all 211
imp 212 44
= 131 208
imp 214 44
all 215
imp 216 44
+ 57 72
= 147 218
imp 219 44
all 220
imp 221 44
+ 218 1
= 223 5
imp 224 44
all 225
imp 226 44
imp 227 151
imp 222 228
+ 72 119
+ 230 1
= 231 17
imp 232 44
all 233
imp 234 44
= 231 5
imp 236 44
all 237
imp 238 44
imp 53 239
imp 235 240
all 241
spec 70 171 97
spec 242 91 243
spec 229 18 244
+ 119 1
= 246 57
imp 247 44
all 248
imp 249 44
= 25 17
imp 251 44
all 252
imp 253 44
= 58 57
imp 255 44
all 256
imp 257 44
= 246 5
imp 259 44
all 260
imp 261 44
= 147 80
imp 263 44
all 264
imp 265 44
imp 262 266
imp 258 267
= 73 72
imp 269 44
all 270
imp 271 44
+ 72 5
= 79 273
imp 274 44
all 275
imp 276 44
imp 53 277
imp 272 278
all 279
v n5
+ 281 1
= 282 57
imp 283 44
all 284
imp 285 44
+ 281 17
+ 287 1
= 288 80
imp 289 44
all 290
imp 291 44
imp 53 292
imp 286 293
all 294
all 295
spec 89 5 97
spec 296 5 297
spec 280 119 298
spec 268 17 299
spec 47 5 97
mp 254 300 301
mp 250 302 97
mp 217 245 303
= 91 18
= 208 1
imp 306 227
spec 55 91 97
spec 307 18 308
= 1 107
refl 18
law 311
subst 310 18 91 104 312
mp 305 309 313
mp 213 304 314
mp 135 207 315
mp 111 129 316
subst 101 18 91 104 317
mp 92 100 318
intro 319
intro 320
gen 321
gen 322
gen 323
intro 324
+ 281 57
+ 326 1
= 327 78
imp 328 44
all 329
imp 330 44
v n6
+ 332 72
+ 333 1
= 334 326
imp 335 44
all 336
imp 337 44
+ 326 8
= 339 78
spec 336 8 97
+ 333 18
= 342 93
+ 281 5
= 1 281
+ 332 17
= 1 346
refl 344
law 348
subst 347 344 72 97 349
refl 72
law 351
subst 345 72 344 350 352
+ 346 1
= 342 354
= 1 57
= 1 273
refl 58
law 358
subst 357 58 17 97 359
refl 17
law 361
subst 356 17 58 360 362
= 342 1
+ 57 281
+ 5 365
+ 1 366
+ 344 58
+ 346 273
= 1 369
= 369 1
+ 5 281
+ 372 93
+ 17 332
+ 5 72
+ 374 375
= 376 1
+ 1 365
+ 5 378
+ 57 8
+ 5 58
= 380 381
all 382
spec 29 5 97
spec 383 1 384
spec 27 365 385
+ 281 93
+ 5 387
+ 332 375
+ 17 389
= 390 25
= 389 1
+ 1 326
+ 5 333
= 394 8
+ 332 1
+ 1 332
= 396 397
spec 15 281 97
spec 398 57 399
refl 393
law 401
subst 395 326 365 400 402
+ 332 8
+ 5 396
= 404 405
v n7
+ 407 8
+ 407 1
+ 5 409
= 408 410
all 411
spec 29 281 97
spec 412 1 413
spec 406 57 414
subst 392 393 378 403 415
refl 388
law 417
subst 391 387 378 416 418
+ 374 1
+ 17 396
= 420 421
+ 80 1
= 423 380
all 424
spec 23 5 97
spec 425 281 426
spec 422 93 427
subst 377 388 379 419 428
subst 377 379 367 386 429
+ 372 58
+ 374 273
= 432 420
+ 1 72
= 73 434
spec 15 57 97
spec 435 1 436
refl 431
law 438
subst 433 58 93 437 439
+ 1 273
= 369 441
spec 398 5 399
refl 368
law 444
subst 442 344 372 443 445
subst 371 431 373 440 446
subst 371 373 367 430 447
subst 370 368 367 448 445
+ 365 13
+ 72 332
+ 451 91
= 452 1
+ 1 372
+ 57 454
+ 5 374
+ 72 456
= 457 1
+ 57 372
+ 1 459
+ 72 374
+ 5 461
= 462 8
+ 72 25
+ 17 73
= 464 465
+ 281 8
+ 5 282
= 467 468
all 469
spec 29 57 97
spec 470 5 471
spec 466 281 472
refl 460
law 474
subst 463 459 366 473 475
+ 72 8
+ 5 73
= 477 478
spec 470 1 471
spec 479 372 480
subst 458 460 367 476 481
+ 281 13
+ 57 483
+ 332 91
+ 72 485
= 486 73
= 485 1
+ 1 344
+ 5 346
= 490 8
refl 489
law 492
subst 491 344 372 443 493
spec 406 5 414
subst 488 489 454 494 495
refl 484
law 497
subst 487 483 454 496 498
+ 451 1
+ 72 396
= 500 501
+ 344 1
= 503 467
all 504
spec 23 57 97
spec 505 281 506
spec 502 13 507
subst 453 484 455 499 508
subst 453 455 367 482 509
+ 365 8
+ 451 18
= 512 500
spec 182 1 183
refl 511
law 515
subst 513 8 13 514 516
+ 1 18
= 342 518
refl 339
law 520
subst 519 326 365 400 521
subst 364 511 450 517 522
subst 364 450 367 510 523
subst 364 367 368 449 524
subst 355 58 17 363 525
subst 343 344 72 353 526
mp 340 341 527
intro 528
mp 338 97 529
intro 530
gen 531
mp 61 97 532
intro 533
dne 534
mp 331 97 535
intro 536
gen 537
mp 76 97 538
intro 539
dne 540
intro 541
intro 542
gen 543
gen 544
gen 545
gen 546
mp 90 325 547
intro 548
= 73 17
imp 550 44
all 551
imp 552 44
= 477 17
spec 284 8 97
+ 281 18
= 556 1
= 556 13
= 1 72
= 1 287
refl 273
law 561
subst 560 273 57 97 562
refl 57
law 564
subst 559 57 273 563 565
+ 1 375
+ 273 1
+ 287 5
= 1 569
= 569 1
+ 375 1
+ 17 281
+ 573 5
= 574 1
+ 5 434
spec 27 72 385
+ 17 344
= 578 25
+ 1 281
= 282 580
spec 15 72 97
spec 581 1 582
refl 478
law 584
subst 579 73 434 583 585
+ 573 1
+ 17 282
= 587 588
spec 425 72 426
spec 589 1 590
subst 575 478 576 586 591
subst 575 576 567 577 592
= 569 13
spec 581 5 582
refl 568
law 596
subst 594 273 375 595 597
subst 571 572 567 593 598
subst 570 568 567 599 597
+ 72 13
+ 281 91
= 602 1
+ 5 287
= 604 8
refl 441
law 606
subst 605 273 375 595 607
all 406
spec 29 72 97
spec 609 1 610
spec 469 5 611
subst 603 441 567 608 612
= 556 282
refl 477
law 615
subst 614 8 13 514 616
subst 557 601 567 613 617
subst 557 567 568 600 618
subst 558 273 57 566 619
subst 557 58 17 363 620
mp 554 555 621
intro 622
mp 286 97 623
intro 624
gen 625
mp 61 97 626
intro 627
dne 628
mp 553 97 629
intro 630
gen 631
mp 61 97 632
intro 633
dne 634
intro 635
intro 636
gen 637
gen 638
gen 639
mp 71 549 640
intro 641
= 189 1
spec 51 0 97
= 191 1
subst 645 5 1 97 196
mp 643 644 646
intro 647
intro 648
gen 649
gen 650
mp 56 642 651
intro 652
+ 1 0
= 654 1
spec 45 0 97
add0 1
law 657
mp 655 656 658
intro 659
gen 660
mp 48 653 661
intro 662
= 58 25
= 57 17
imp 664 665
= 73 8
= 72 5
imp 667 668
all 669
spec 35 17 97
spec 670 5 671
spec 666 1 672
= 80 1
+ 5 57
= 675 1
spec 15 1 97
spec 14 5 677
subst 676 13 8 678 97
spec 102 1 103
subst 674 37 8 679 680
mp 31 673 681
intro 682
gen 683
gen 684
gen 685
mp 42 663 686
intro 687
+ 17 193
+ 5 193
= 689 690
imp 691 32
imp 33 692
all 693
= 189 654
imp 695 49
ind 33
= 17 1
subst 645 654 1 658 97
= 1 191
refl 189
law 701
subst 700 189 5 196 702
subst 698 189 1 699 703
intro 704
mp 696 697 705
s 25
= 707 9
inj 25 8
law 709
s 80
= 711 1
+ 57 6
= 713 1
addS 5 1
law 715
subst 714 690 9 716 97
= 1 713
addS 17 1
law 719
refl 689
law 721
subst 718 689 707 720 722
subst 712 689 9 717 723
mp 708 710 724
mp 31 97 725
intro 726
intro 727
gen 728
mp 694 706 729
gen 730
gen 731
mp 36 688 732
intro 733
+ 57 18
= 735 1
+ 107 5
= 737 1
+ 91 1
+ 17 58
= 209 740
spec 425 17 426
spec 741 1 742
= 737 13
refl 19
law 745
subst 744 18 91 104 746
subst 738 739 26 743 747
= 1 737
+ 57 25
= 114 750
= 568 477
all 752
spec 23 17 97
spec 753 5 754
spec 751 1 755
subst 749 19 20 756 746
subst 736 19 26 748 757
gen 758
gen 759
gen 760
mp 30 734 761
intro 762
+ 18 193
+ 17 690
= 764 765
imp 21 766
all 767
+ 8 0
+ 5 654
= 769 770
ind 21
+ 18 0
= 773 1
= 18 25
= 1 189
refl 654
law 777
subst 776 654 1 658 778
refl 8
law 780
subst 775 1 654 779 781
add0 8
law 783
subst 774 8 770 782 784
mp 771 772 785
+ 107 6
= 787 1
s 19
s 737
= 790 1
s 20
s 735
= 793 1
+ 17 9
s 18
+ 57 796
= 797 58
+ 17 6
= 1 799
refl 690
law 801
subst 800 690 9 716 802
refl 795
law 804
subst 798 9 690 803 805
= 1 797
addS 17 8
law 808
subst 807 795 792 809 805
subst 794 795 765 806 810
= 790 193
refl 789
law 813
subst 812 19 20 97 814
subst 791 792 765 811 815
addS 18 1
law 817
subst 788 789 765 816 818
intro 819
gen 820
mp 768 786 821
gen 822
gen 823
mp 24 763 824
intro 825
+ 193 5
= 690 827
imp 14 828
all 829
= 654 2
ind 14
+ 0 5
= 1 833
spec 3 1 97
refl 2
law 836
subst 834 2 1 835 837
subst 643 1 2 838 658
mp 831 832 839
= 799 1
= 796 1
s 13
+ 6 17
= 1 844
spec 11 1 97
spec 10 5 846
refl 827
law 848
subst 845 827 843 847 849
= 796 193
refl 9
law 852
subst 851 8 13 97 853
subst 842 843 827 850 854
subst 841 9 827 855 716
intro 856
gen 857
mp 830 840 858
gen 859
mp 16 826 860
intro 861
+ 6 193
s 690
= 863 864
imp 10 865
all 866
+ 193 0
s 654
= 868 869
ind 10
+ 6 0
= 872 1
= 6 193
refl 193
law 875
subst 874 1 654 779 876
add0 193
law 878
subst 873 193 869 877 879
mp 870 871 880
+ 105 6
= 882 1
s 7
+ 105 5
s 885
= 886 1
s 9
s 796
= 889 193
refl 888
law 891
subst 890 9 690 803 892
= 886 193
refl 884
law 895
subst 894 7 9 97 896
subst 887 888 864 893 897
addS 6 1
law 899
subst 883 884 864 898 900
intro 901
gen 902
mp 867 881 903
gen 904
mp 12 862 905
intro 906
+ 0 193
= 908 193
imp 3 909
all 910
+ 0 0
= 912 0
ind 3
add0 0
law 915
mp 913 914 916
+ 0 6
= 918 1
s 2
s 833
= 921 193
refl 920
law 923
subst 922 2 1 97 924
addS 0 1
law 926
subst 919 920 193 925 927
intro 928
gen 929
mp 911 917 930
mp 4 907 931"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + n1)) → False)) → False) → ((n1 + n2) = (n0 + n1))) → ((((∀ n3 : Nat, ((((n0 + n1) + n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + n1))) → ((n1 + n2) = (n0 + n1))) ∧ ((∃ n3 : Nat, (((n0 + n1) + n3) = n1)) → (n2 = (Nat.succ 0)))) → (n2 = n0)))))) :=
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
