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
s 4
+ 10 2
v n2
= 11 12
imp 13 6
all 14
imp 15 6
s 1
+ 17 2
= 18 12
imp 19 6
all 20
imp 21 6
v n1
= 3 23
imp 22 24
+ 12 2
= 26 1
imp 27 6
all 28
imp 29 6
= 2 1
imp 30 31
imp 32 6
imp 25 33
imp 34 6
+ 4 2
= 36 23
imp 37 6
all 38
imp 39 6
imp 35 40
imp 16 41
imp 9 42
all 43
all 44
all 45"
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
= 5 1
= 25 5
bot
imp 38 39
all 40
imp 41 39
imp 37 42
all 43
all 44
v n3
+ 46 1
= 47 17
imp 48 39
all 49
imp 50 39
= 47 5
imp 52 39
all 53
imp 54 39
imp 42 55
imp 51 56
all 57
all 58
all 59
+ 46 5
+ 61 1
= 62 18
imp 63 39
all 64
imp 65 39
imp 66 51
all 67
all 68
all 69
s 17
+ 71 1
= 72 6
imp 73 39
all 74
imp 75 39
imp 42 76
all 77
all 78
imp 76 42
all 80
all 81
s 46
+ 83 1
= 84 6
imp 85 39
all 86
imp 87 39
v n4
s 89
+ 90 1
= 91 6
imp 92 39
all 93
imp 94 39
+ 89 1
= 96 5
imp 97 39
all 98
imp 99 39
imp 95 100
hyp
spec 81 17 102
spec 101 1 103
= 25 6
imp 105 39
all 106
imp 107 39
= 84 17
imp 109 39
all 110
imp 111 39
= 91 46
imp 113 39
all 114
imp 115 39
= 91 5
imp 117 39
all 118
imp 119 39
imp 55 120
imp 116 121
s 1
v n5
s 124
+ 125 1
= 126 17
imp 127 39
all 128
imp 129 39
= 126 5
imp 131 39
all 132
imp 133 39
imp 42 134
imp 130 135
all 136
spec 59 71 102
spec 137 5 138
spec 122 123 139
mp 112 140 102
= 5 123
= 17 1
imp 143 55
spec 44 5 102
spec 144 123 145
s 0
+ 147 1
= 1 6
= 6 1
+ 1 147
spec 15 1 102
spec 14 147 152
+ 5 147
= 1 154
= 154 1
+ 1 0
s 157
+ 5 0
s 159
= 160 123
add0 1
law 162
refl 158
law 164
subst 161 157 1 163 165
addS 1 0
law 167
subst 156 158 123 166 168
refl 151
law 170
subst 155 151 123 169 171
subst 150 151 148 153 172
refl 123
law 174
subst 149 123 148 173 175
+ 147 5
= 1 177
s 147
+ 179 1
= 180 17
imp 181 39
all 182
imp 183 39
= 148 5
imp 184 185
= 25 147
imp 187 39
all 188
imp 189 39
= 1 147
imp 190 191
imp 192 39
imp 186 193
mp 186 102 102
intro 195
intro 196
mp 194 102 197
intro 198
dne 199
= 180 83
imp 201 39
all 202
imp 203 39
= 180 90
imp 205 39
all 206
imp 207 39
= 180 5
imp 209 39
all 210
imp 211 39
imp 120 212
imp 208 213
imp 42 212
imp 184 215
all 216
spec 59 179 102
spec 217 71 218
spec 214 5 219
= 148 46
imp 221 39
all 222
imp 223 39
imp 185 39
all 225
imp 226 39
= 180 6
imp 228 39
all 229
imp 230 39
imp 227 231
spec 78 147 102
spec 232 17 233
mp 224 234 102
mp 204 220 235
mp 112 236 102
mp 184 200 237
refl 148
law 239
subst 178 148 5 238 240
subst 143 148 123 176 241
mp 142 146 242
mp 108 141 243
mp 88 104 244
intro 245
intro 246
intro 247
gen 248
gen 249
gen 250
intro 251
+ 17 147
+ 253 1
= 254 154
imp 255 39
all 256
imp 257 39
+ 89 5
+ 259 1
= 260 18
imp 261 39
all 262
imp 263 39
= 96 17
imp 265 39
all 266
imp 267 39
imp 264 268
all 269
spec 69 5 102
spec 270 1 271
spec 67 147 272
= 72 154
imp 274 39
all 275
imp 276 39
= 254 71
imp 278 39
all 279
imp 280 39
+ 46 147
+ 282 1
= 283 83
imp 284 39
all 285
imp 286 39
= 84 5
imp 288 39
all 289
imp 290 39
= 283 5
imp 292 39
all 293
imp 294 39
imp 291 295
imp 287 296
+ 89 147
+ 298 1
= 299 17
imp 300 39
all 301
imp 302 39
= 299 5
imp 304 39
all 305
imp 306 39
imp 42 307
imp 303 308
all 309
spec 59 154 102
spec 310 6 311
spec 297 151 312
= 154 6
= 253 1
imp 315 295
spec 44 154 102
spec 316 6 317
= 1 71
= 71 1
+ 1 17
= 25 321
spec 15 5 102
spec 322 147 323
= 1 253
+ 17 0
s 326
= 327 123
add0 5
law 329
refl 160
law 331
subst 328 159 5 330 332
addS 5 0
law 334
subst 315 160 6 333 335
refl 154
law 337
subst 325 154 6 336 338
subst 320 154 177 324 339
refl 6
law 341
subst 319 6 177 340 342
subst 315 177 6 343 324
mp 314 318 344
mp 281 313 345
= 7 154
imp 347 39
all 348
imp 349 39
= 84 71
imp 351 39
all 352
imp 353 39
= 72 5
imp 355 39
all 356
imp 357 39
imp 358 291
imp 354 359
= 91 17
imp 361 39
all 362
imp 363 39
imp 42 120
imp 364 365
all 366
spec 59 6 102
spec 367 123 368
spec 360 151 369
mp 76 370 102
= 123 151
imp 150 358
spec 44 123 102
spec 373 151 374
subst 155 151 148 153 171
subst 150 148 151 376 173
mp 372 375 377
mp 350 371 378
mp 277 346 379
mp 258 273 380
intro 381
gen 382
gen 383
mp 82 252 384
intro 385
spec 352 1 102
+ 83 5
= 388 123
= 1 17
= 1 61
refl 25
law 392
subst 391 25 5 102 393
refl 5
law 395
subst 390 5 25 394 396
= 388 1
+ 147 321
s 25
s 61
= 1 401
= 401 1
+ 321 147
+ 5 46
+ 405 147
= 406 1
+ 147 17
+ 1 408
+ 5 148
+ 147 8
= 410 411
spec 29 1 102
spec 28 147 413
spec 412 17 414
+ 1 253
+ 5 282
= 417 8
+ 1 46
= 47 419
spec 15 17 102
spec 420 147 421
refl 416
law 423
subst 418 253 408 422 424
+ 405 1
+ 5 47
= 426 427
spec 23 1 102
spec 22 17 429
spec 428 147 430
subst 407 416 409 425 431
subst 407 409 399 415 432
s 321
= 1 406
+ 321 0
s 436
+ 405 0
s 438
= 439 123
add0 321
law 441
refl 437
law 443
subst 440 436 321 442 444
addS 321 0
law 446
subst 407 437 434 445 447
refl 404
law 449
subst 435 404 434 448 450
= 401 123
spec 420 1 421
refl 400
law 454
subst 452 25 321 453 455
subst 403 434 404 451 456
subst 403 404 399 433 457
subst 402 400 399 458 455
+ 408 1
+ 147 46
+ 461 5
= 462 1
+ 147 25
+ 147 61
= 465 148
refl 464
law 467
subst 466 25 321 453 468
+ 461 1
+ 147 47
= 470 471
+ 177 1
= 473 411
all 474
spec 23 147 102
spec 475 17 476
spec 472 1 477
subst 463 464 399 469 478
= 388 13
= 83 1
= 1 282
= 282 1
+ 46 0
s 484
= 485 123
add0 17
law 487
refl 327
law 489
subst 486 326 17 488 490
addS 17 0
law 492
subst 483 327 71 491 493
refl 253
law 495
subst 482 253 71 494 496
subst 481 253 408 422 497
refl 72
law 499
subst 480 71 408 498 500
subst 398 460 399 479 501
subst 398 399 400 459 502
subst 389 25 5 397 503
mp 73 387 504
intro 505
mp 354 102 506
intro 507
gen 508
mp 41 102 509
intro 510
dne 511
intro 512
gen 513
gen 514
mp 79 386 515
intro 516
= 96 46
imp 518 39
all 519
imp 520 39
spec 519 1 102
+ 47 5
= 523 18
= 260 47
= 259 46
imp 525 526
+ 124 17
+ 528 1
= 529 8
= 528 5
imp 530 531
all 532
spec 35 47 102
spec 533 17 534
spec 527 5 535
+ 259 17
= 537 1
+ 1 405
+ 89 17
+ 540 5
= 1 541
= 541 1
+ 17 89
+ 544 5
= 545 1
+ 5 419
+ 46 8
= 548 427
all 549
spec 29 5 102
spec 550 1 551
spec 27 46 552
+ 17 259
= 554 25
+ 1 89
= 96 556
spec 15 46 102
spec 557 1 558
refl 427
law 560
subst 555 47 419 559 561
+ 544 1
+ 17 96
= 563 564
= 62 548
all 566
spec 23 5 102
spec 567 46 568
spec 565 1 569
subst 546 427 547 562 570
subst 546 547 539 553 571
= 541 13
spec 557 5 558
refl 62
law 575
subst 573 61 405 574 576
subst 543 426 539 572 577
subst 542 62 539 578 576
+ 419 5
+ 5 89
+ 581 17
= 582 1
+ 1 61
+ 5 540
= 585 8
refl 584
law 587
subst 586 61 405 574 588
+ 581 1
+ 5 96
= 590 591
spec 22 46 429
spec 592 5 593
subst 583 584 539 589 594
= 537 321
refl 523
law 597
subst 596 47 419 559 598
subst 538 580 539 595 599
subst 538 539 62 579 600
subst 538 62 18 102 601
mp 524 536 602
mp 48 522 603
intro 604
mp 521 102 605
intro 606
gen 607
mp 65 102 608
intro 609
dne 610
intro 611
gen 612
gen 613
gen 614
mp 70 517 615
intro 616
+ 124 1
= 618 46
imp 619 39
all 620
imp 621 39
+ 89 8
= 623 17
spec 620 8 102
+ 124 18
= 626 1
= 1 46
= 1 259
refl 47
law 630
subst 629 47 17 102 631
refl 17
law 633
subst 628 17 47 632 634
= 626 13
= 1 89
= 1 528
refl 259
law 639
subst 638 259 46 102 640
refl 46
law 642
subst 637 46 259 641 643
+ 1 581
+ 528 5
= 1 646
= 646 1
+ 17 124
+ 649 5
= 650 1
+ 5 556
spec 27 89 552
+ 124 5
+ 17 654
= 655 25
+ 1 124
= 618 657
spec 15 89 102
spec 658 1 659
refl 591
law 661
subst 656 96 556 660 662
+ 649 1
+ 17 618
= 664 665
spec 567 89 568
spec 666 1 667
subst 651 591 652 663 668
subst 651 652 645 653 669
= 646 13
spec 658 5 659
refl 260
law 673
subst 671 259 581 672 674
subst 648 590 645 670 675
subst 647 260 645 676 674
+ 89 13
+ 5 17
+ 124 679
= 680 1
+ 1 259
+ 5 528
= 683 8
refl 682
law 685
subst 684 259 581 672 686
+ 124 8
+ 5 618
= 688 689
v n6
+ 691 8
+ 691 1
+ 5 693
= 692 694
all 695
spec 29 89 102
spec 696 1 697
spec 690 5 698
subst 681 682 645 687 699
= 626 618
spec 322 1 323
refl 623
law 703
subst 701 8 13 702 704
subst 627 678 645 700 705
subst 627 645 260 677 706
subst 636 259 46 644 707
subst 627 47 17 635 708
mp 624 625 709
intro 710
mp 622 102 711
intro 712
gen 713
mp 50 102 714
intro 715
dne 716
mp 268 102 717
intro 718
gen 719
mp 50 102 720
intro 721
dne 722
intro 723
intro 724
gen 725
gen 726
gen 727
mp 60 617 728
intro 729
= 159 1
spec 40 0 102
= 326 1
subst 733 5 1 102 330
mp 731 732 734
intro 735
intro 736
gen 737
gen 738
mp 45 730 739
intro 740
+ 17 123
+ 5 123
= 742 743
imp 744 32
imp 33 745
all 746
= 159 157
imp 748 37
ind 33
subst 733 157 1 163 102
= 1 326
refl 159
law 753
subst 752 159 5 330 754
subst 143 159 1 751 755
intro 756
mp 749 750 757
= 400 9
inj 25 8
law 760
+ 46 6
= 762 1
addS 5 1
law 764
subst 763 743 9 765 102
= 1 762
addS 17 1
law 768
refl 742
law 770
subst 767 742 400 769 771
subst 403 742 9 766 772
mp 759 761 773
mp 31 102 774
intro 775
intro 776
gen 777
mp 747 758 778
gen 779
gen 780
mp 36 741 781
intro 782
+ 46 18
= 784 1
+ 46 17
+ 786 5
= 787 1
+ 679 1
+ 17 46
+ 790 1
+ 17 47
= 791 792
spec 567 17 568
spec 793 1 794
= 787 13
spec 420 5 421
refl 19
law 798
subst 796 18 679 797 799
subst 788 789 26 795 800
= 1 787
+ 786 1
+ 46 25
= 803 804
= 260 623
all 806
spec 23 17 102
spec 807 5 808
spec 805 1 809
subst 802 19 20 810 799
subst 785 19 26 801 811
gen 812
gen 813
gen 814
mp 30 783 815
intro 816
+ 18 123
+ 17 743
= 818 819
imp 21 820
all 821
+ 8 0
+ 5 157
= 823 824
ind 21
+ 18 0
= 827 1
= 18 25
= 1 159
refl 157
law 831
subst 830 157 1 163 832
refl 8
law 834
subst 829 1 157 833 835
add0 8
law 837
subst 828 8 824 836 838
mp 825 826 839
+ 786 6
= 841 1
s 19
s 787
= 844 1
s 20
s 784
= 847 1
+ 17 9
s 18
+ 46 850
= 851 47
+ 17 6
= 1 853
refl 743
law 855
subst 854 743 9 765 856
refl 849
law 858
subst 852 9 743 857 859
= 1 851
addS 17 8
law 862
subst 861 849 846 863 859
subst 848 849 819 860 864
= 844 123
refl 843
law 867
subst 866 19 20 102 868
subst 845 846 819 865 869
addS 18 1
law 871
subst 842 843 819 870 872
intro 873
gen 874
mp 822 840 875
gen 876
gen 877
mp 24 817 878
intro 879
+ 123 5
= 743 881
imp 14 882
all 883
= 157 2
ind 14
+ 0 5
= 1 887
spec 3 1 102
refl 2
law 890
subst 888 2 1 889 891
subst 731 1 2 892 163
mp 885 886 893
= 853 1
= 850 1
s 13
+ 6 17
= 1 898
spec 11 1 102
spec 10 5 900
refl 881
law 902
subst 899 881 897 901 903
= 850 123
refl 9
law 906
subst 905 8 13 102 907
subst 896 897 881 904 908
subst 895 9 881 909 765
intro 910
gen 911
mp 884 894 912
gen 913
mp 16 880 914
intro 915
+ 6 123
s 743
= 917 918
imp 10 919
all 920
+ 123 0
= 922 158
ind 10
+ 6 0
= 925 1
= 6 123
subst 927 1 157 833 175
add0 123
law 929
subst 926 123 158 928 930
mp 923 924 931
+ 71 6
= 933 1
s 7
+ 71 5
s 936
= 937 1
s 9
s 850
= 940 123
refl 939
law 942
subst 941 9 743 857 943
= 937 123
refl 935
law 946
subst 945 7 9 102 947
subst 938 939 918 944 948
addS 6 1
law 950
subst 934 935 918 949 951
intro 952
gen 953
mp 921 932 954
gen 955
mp 12 916 956
intro 957
+ 0 123
= 959 123
imp 3 960
all 961
+ 0 0
= 963 0
ind 3
add0 0
law 966
mp 964 965 967
+ 0 6
= 969 1
s 2
s 887
= 972 123
refl 971
law 974
subst 973 2 1 102 975
addS 0 1
law 977
subst 970 971 123 976 978
intro 979
gen 980
mp 962 968 981
mp 4 958 982"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = (Nat.succ 0)))) → (∃ n3 : Nat, ((n0 + n3) = n2)))))))) :=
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
