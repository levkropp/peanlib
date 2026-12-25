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
= 12 4
imp 13 6
all 14
imp 15 6
v n1
+ 17 2
= 18 10
imp 16 19
+ 4 2
= 21 10
imp 22 6
all 23
imp 24 6
= 2 1
imp 25 26
imp 27 6
imp 20 28
imp 29 6
= 18 4
imp 31 6
all 32
imp 33 6
imp 30 34
imp 9 35
all 36
all 37
all 38"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 77
all 93
imp 94 77
imp 86 95
all 96
all 97
= 1 0
imp 99 77
s 1
= 5 101
imp 102 77
all 103
imp 104 77
imp 100 105
all 106
imp 86 77
= 8 17
imp 109 77
all 110
imp 111 77
imp 108 112
all 113
all 114
imp 82 77
= 91 5
imp 117 77
all 118
imp 119 77
imp 116 120
imp 86 121
all 122
all 123
= 7 17
imp 125 77
all 126
imp 127 77
imp 108 128
all 129
all 130
v n3
+ 132 1
= 133 17
imp 134 77
all 135
imp 136 77
imp 137 77
= 8 132
imp 139 77
all 140
imp 141 77
hyp
= 13 17
spec 140 5 143
+ 5 17
= 146 1
= 91 132
imp 148 77
all 149
imp 150 77
imp 151 109
= 1 39
imp 137 153
imp 154 77
imp 152 155
mp 152 143 143
intro 157
intro 158
mp 156 143 159
intro 160
dne 161
v n4
+ 163 1
= 164 5
imp 165 77
all 166
imp 167 77
imp 168 77
= 7 163
imp 170 77
all 171
imp 172 77
imp 169 173
spec 130 17 143
spec 174 5 175
mp 138 176 143
mp 151 162 177
spec 15 1 143
spec 14 5 179
subst 147 8 17 178 180
mp 144 145 181
intro 182
mp 142 143 183
intro 184
= 8 163
imp 186 77
all 187
imp 188 77
= 1 5
mp 154 143 143
intro 191
intro 192
mp 156 143 193
intro 194
dne 195
mp 137 196 143
refl 1
law 198
subst 190 1 39 197 199
subst 189 39 1 200 143
mp 142 143 201
intro 202
mp 138 185 203
intro 204
dne 205
intro 206
intro 207
gen 208
gen 209
gen 210
intro 211
imp 190 77
spec 123 1 143
spec 122 5 214
= 133 5
imp 216 77
all 217
imp 218 77
imp 219 77
imp 220 142
spec 114 5 143
spec 221 1 222
mp 108 223 143
mp 112 215 224
= 17 1
imp 226 219
spec 88 5 143
spec 227 1 228
subst 190 1 5 143 199
mp 82 229 230
mp 86 143 231
intro 232
mp 213 225 233
intro 234
gen 235
gen 236
mp 131 212 237
intro 238
s 132
+ 240 1
= 241 17
imp 242 77
all 243
imp 244 77
spec 106 1 143
mp 100 246 143
s 163
+ 248 1
= 249 132
imp 250 77
all 251
imp 252 77
spec 251 1 143
+ 248 5
= 255 1
+ 132 5
= 1 132
+ 163 17
= 1 259
refl 257
law 261
subst 260 257 17 143 262
refl 17
law 264
subst 258 17 257 263 265
= 255 164
= 1 17
refl 5
law 269
subst 268 5 101 143 270
+ 1 132
+ 39 272
+ 132 101
+ 163 6
= 1 275
= 275 1
+ 39 1
+ 132 278
+ 39 5
+ 163 280
= 281 1
+ 39 133
+ 163 5
+ 39 284
= 285 278
+ 1 163
= 164 287
spec 15 132 143
spec 288 1 289
refl 283
law 291
subst 286 133 272 290 292
+ 163 278
+ 39 164
= 294 295
v n5
+ 297 8
+ 297 1
+ 5 299
= 298 300
all 301
spec 34 132 143
spec 302 39 303
spec 296 1 304
subst 282 283 273 293 305
= 275 164
= 6 1
+ 1 39
spec 14 39 179
+ 5 39
= 1 311
= 311 1
+ 1 0
s 314
+ 5 0
s 316
= 317 101
add0 1
law 319
refl 315
law 321
subst 318 314 1 320 322
addS 1 0
law 324
subst 313 315 101 323 325
refl 309
law 327
subst 312 309 101 326 328
subst 308 309 278 310 329
refl 274
law 331
subst 307 101 278 330 332
subst 277 279 273 306 333
subst 276 274 273 334 332
+ 39 132
+ 336 1
+ 39 163
+ 338 5
= 339 1
+ 338 1
= 341 295
+ 280 1
+ 39 8
= 343 344
all 345
spec 23 39 143
spec 346 132 347
spec 342 1 348
subst 340 283 273 293 349
= 255 13
= 248 1
+ 132 39
spec 288 39 289
+ 163 39
= 1 355
= 355 1
+ 132 0
s 358
+ 163 0
s 360
= 361 101
add0 132
law 363
refl 359
law 365
subst 362 358 132 364 366
addS 132 0
law 368
subst 357 359 240 367 369
refl 353
law 371
subst 356 353 240 370 372
subst 352 353 336 354 373
refl 241
law 375
subst 351 240 336 374 376
subst 256 337 273 350 377
subst 256 273 274 335 378
subst 267 101 5 271 379
subst 256 257 17 266 380
mp 242 254 381
intro 382
mp 253 143 383
intro 384
gen 385
mp 104 247 386
intro 387
dne 388
mp 245 143 389
intro 390
= 17 5
= 132 1
= 132 133
subst 190 1 0 143 199
= 1 358
+ 17 0
add0 17
law 398
refl 397
law 400
subst 396 397 17 399 401
subst 394 0 1 395 402
subst 393 25 5 143 403
mp 392 143 404
intro 405
dne 406
mp 245 143 407
intro 408
mp 100 391 409
intro 410
dne 411
mp 245 143 412
intro 413
gen 414
mp 85 143 415
intro 416
dne 417
intro 418
intro 419
gen 420
gen 421
mp 124 239 422
intro 423
imp 120 77
= 8 90
imp 426 77
all 427
imp 428 77
imp 425 429
all 430
imp 114 431
all 432
imp 80 77
= 8 0
imp 435 77
all 436
imp 437 77
imp 434 438
all 439
ind 114
spec 80 1 143
mp 80 143 442
intro 443
dne 444
intro 445
gen 446
mp 440 441 447
= 25 240
imp 449 77
all 450
imp 451 77
= 8 248
imp 453 77
all 454
imp 455 77
spec 97 1 143
spec 96 17 457
imp 169 189
spec 459 1 143
= 249 5
imp 461 77
all 462
imp 463 77
= 249 6
imp 465 77
all 466
imp 467 77
imp 168 468
spec 97 17 143
spec 469 1 470
mp 219 471 143
subst 464 101 5 271 472
mp 245 143 473
intro 474
mp 220 460 475
mp 142 458 476
subst 456 101 5 271 477
mp 452 143 478
intro 479
gen 480
mp 104 247 481
intro 482
dne 483
mp 429 143 484
intro 485
= 8 240
imp 487 77
all 488
imp 489 77
spec 80 6 143
subst 490 0 1 395 491
mp 429 143 492
intro 493
mp 100 486 494
intro 495
dne 496
intro 497
gen 498
intro 499
gen 500
mp 433 448 501
mp 115 424 502
intro 503
= 101 0
imp 505 77
= 6 101
imp 507 77
all 508
imp 509 77
imp 506 510
imp 106 511
all 512
= 0 0
imp 514 77
= 0 101
imp 516 77
all 517
imp 518 77
imp 515 519
ind 106
refl 0
law 522
mp 514 143 523
intro 524
dne 525
intro 526
mp 520 521 527
= 101 101
spec 508 1 143
refl 101
law 531
mp 529 530 532
intro 533
intro 534
intro 535
gen 536
mp 513 528 537
mp 107 504 538
intro 539
= 241 90
imp 541 77
all 542
imp 543 77
spec 542 1 143
+ 240 5
= 546 101
= 1 257
refl 25
law 549
subst 548 25 5 143 550
subst 268 5 25 551 270
= 546 1
+ 1 17
+ 39 554
s 25
s 257
= 1 557
= 557 1
+ 554 39
+ 5 132
+ 561 39
= 562 1
+ 39 17
+ 1 564
+ 5 278
= 566 344
spec 34 1 143
spec 33 39 568
spec 567 17 569
+ 17 39
+ 1 571
+ 5 353
= 573 8
= 133 272
spec 15 17 143
spec 575 39 576
refl 572
law 578
subst 574 571 564 577 579
+ 561 1
+ 5 133
= 581 582
spec 23 1 143
spec 22 17 584
spec 583 39 585
subst 563 572 565 580 586
subst 563 565 555 570 587
s 554
= 1 562
+ 554 0
s 591
+ 561 0
s 593
= 594 101
add0 554
law 596
refl 592
law 598
subst 595 591 554 597 599
addS 554 0
law 601
subst 563 592 589 600 602
refl 560
law 604
subst 590 560 589 603 605
= 557 101
spec 575 1 576
refl 556
law 609
subst 607 25 554 608 610
subst 559 589 560 606 611
subst 559 560 555 588 612
subst 558 556 555 613 610
+ 564 1
+ 336 5
= 616 1
+ 39 25
+ 39 257
= 619 278
refl 618
law 621
subst 620 25 554 608 622
= 337 283
spec 346 17 347
spec 624 1 625
subst 617 618 555 623 626
= 546 13
= 240 1
= 1 353
= 353 1
s 397
= 359 101
refl 632
law 634
subst 633 397 17 399 635
addS 17 0
law 637
subst 631 632 90 636 638
refl 571
law 640
subst 630 571 90 639 641
subst 629 571 564 577 642
refl 91
law 644
subst 628 90 564 643 645
subst 553 615 555 627 646
subst 553 555 556 614 647
subst 547 25 5 552 648
mp 92 545 649
intro 650
mp 544 143 651
intro 652
gen 653
mp 85 143 654
intro 655
dne 656
intro 657
gen 658
gen 659
mp 98 540 660
intro 661
= 316 1
spec 84 0 143
= 397 1
add0 5
law 666
subst 665 5 1 143 667
mp 663 664 668
intro 669
intro 670
gen 671
gen 672
mp 89 662 673
intro 674
spec 78 1 143
spec 3 1 143
mp 3 676 677
intro 678
gen 679
mp 81 675 680
intro 681
* 57 101
* 5 101
* 17 684
= 683 685
imp 72 686
all 687
* 47 0
* 1 0
* 5 690
= 689 691
ind 72
* 57 0
= 694 1
= 0 1
* 5 0
* 17 0
= 698 58
= 1 697
mul0 1
law 701
refl 690
law 703
subst 700 690 0 702 704
refl 697
law 706
subst 699 0 690 705 707
= 1 698
mul0 5
law 710
subst 709 697 0 711 707
subst 696 697 691 708 712
mul0 47
law 714
subst 695 0 691 713 715
mp 692 693 716
* 132 17
* 718 6
= 719 1
+ 70 57
* 718 5
+ 722 718
= 723 1
+ 71 57
* 132 57
+ 726 718
= 727 1
+ 47 5
* 17 729
+ 57 17
* 132 731
* 132 1
= 732 733
* 17 6
= 1 735
mulS 5 1
law 737
refl 684
law 739
subst 736 684 729 738 740
refl 730
law 742
subst 734 729 684 741 743
= 1 732
+ 57 1
* 132 746
+ 726 733
= 747 748
* 163 8
* 163 5
* 163 1
+ 751 752
= 750 753
all 754
spec 62 17 143
spec 755 47 756
spec 749 5 757
subst 745 730 725 758 743
subst 728 730 685 744 759
+ 1 718
= 723 761
refl 721
law 763
subst 762 70 71 143 764
subst 724 725 685 760 765
mulS 57 1
law 767
subst 720 721 685 766 768
intro 769
gen 770
mp 688 717 771
gen 772
gen 773
mp 75 682 774
intro 775
+ 132 17
* 777 5
= 778 1
* 1 18
* 5 777
= 781 1
* 1 17
+ 783 52
* 5 132
* 5 17
+ 785 786
= 787 1
+ 58 52
* 132 5
+ 790 786
+ 790 1
= 791 792
spec 54 1 143
spec 53 5 794
refl 789
law 796
subst 793 52 47 795 797
+ 1 786
= 787 799
spec 53 17 794
refl 784
law 802
subst 800 783 58 801 803
subst 788 789 65 798 804
* 5 133
+ 785 47
= 806 807
spec 62 1 143
spec 61 17 809
spec 808 5 810
subst 782 784 65 805 811
* 777 1
* 1 777
= 813 814
spec 54 18 143
spec 815 1 816
subst 779 780 65 812 817
gen 818
gen 819
gen 820
mp 69 776 821
intro 822
+ 5 101
* 17 824
* 17 101
+ 57 826
= 825 827
imp 60 828
all 829
* 5 314
+ 47 697
= 831 832
ind 60
* 17 316
= 835 1
= 57 1
+ 47 0
+ 57 0
= 839 746
refl 838
law 841
subst 840 0 697 712 842
= 1 839
add0 47
law 845
subst 844 838 47 846 842
subst 837 838 832 843 847
= 835 58
refl 831
law 850
subst 849 314 1 320 851
subst 836 47 832 848 852
mp 833 834 853
+ 17 6
* 132 855
= 856 1
* 17 9
s 18
* 132 859
= 860 1
+ 56 17
* 132 18
+ 863 132
= 864 1
+ 59 17
+ 718 790
+ 867 132
= 868 1
+ 58 17
+ 57 870
+ 790 132
+ 718 872
+ 718 1
= 873 874
* 132 6
= 1 876
mulS 17 1
law 878
refl 826
law 880
subst 877 826 870 879 881
refl 871
law 883
subst 875 870 826 882 884
+ 867 1
+ 718 792
= 886 887
* 163 132
+ 889 5
+ 890 1
+ 889 8
= 891 892
all 893
spec 23 57 143
spec 894 58 895
spec 888 17 896
subst 869 871 827 885 897
= 864 272
refl 862
law 900
subst 899 56 59 143 901
subst 865 866 827 898 902
mulS 17 8
law 904
subst 861 862 827 903 905
= 856 733
addS 5 1
law 908
refl 825
law 910
subst 907 824 9 909 911
subst 857 858 827 906 912
intro 913
gen 914
mp 830 854 915
gen 916
gen 917
mp 63 823 918
intro 919
* 101 5
= 684 921
imp 53 922
all 923
= 690 36
ind 53
= 697 1
* 0 5
= 1 928
spec 37 1 143
refl 36
law 931
subst 929 36 0 930 932
subst 927 0 36 933 702
mp 925 926 934
= 735 1
= 731 1
+ 52 5
* 6 17
= 1 939
spec 50 1 143
spec 49 5 941
refl 921
law 943
subst 940 921 938 942 944
= 731 554
refl 729
law 947
subst 946 47 52 143 948
subst 937 938 921 945 949
subst 936 729 921 950 738
intro 951
gen 952
mp 924 935 953
gen 954
mp 55 920 955
intro 956
* 6 101
+ 684 101
= 958 959
imp 49 960
all 961
* 101 0
+ 690 0
= 963 964
ind 49
* 6 0
= 967 1
+ 697 0
= 1 969
add0 690
law 971
refl 964
law 973
subst 970 964 690 972 974
subst 696 690 964 975 705
mul0 101
law 977
subst 968 0 964 976 978
mp 965 966 979
* 90 6
= 981 1
+ 46 6
* 90 5
+ 984 90
= 985 1
+ 48 6
+ 57 5
+ 988 90
= 989 1
+ 48 5
s 991
+ 988 17
s 993
= 994 1
+ 729 1
s 996
+ 731 5
s 998
= 999 1
+ 729 101
+ 731 6
+ 1 6
= 1002 1003
refl 1001
law 1005
subst 1004 729 684 741 1006
= 1 1002
addS 729 1
law 1009
subst 1008 1001 997 1010 1006
subst 1000 1001 959 1007 1011
= 994 101
+ 988 1
+ 746 5
= 1014 1015
+ 718 5
+ 1017 1
+ 874 5
= 1018 1019
all 1020
spec 29 47 143
spec 1021 1 1022
spec 1016 5 1023
refl 992
law 1025
subst 1013 991 996 1024 1026
subst 995 997 959 1012 1027
addS 48 5
law 1029
subst 990 992 959 1028 1030
+ 1 90
= 985 1032
refl 983
law 1034
subst 1033 46 48 143 1035
subst 986 987 959 1031 1036
mulS 6 1
law 1038
subst 982 983 959 1037 1039
intro 1040
gen 1041
mp 962 980 1042
gen 1043
mp 51 957 1044
intro 1045
* 39 101
= 1047 101
imp 44 1048
all 1049
* 39 0
= 1051 0
ind 44
mul0 39
law 1054
mp 1052 1053 1055
* 39 6
= 1057 1
+ 43 39
* 39 5
+ 1060 39
= 1061 1
+ 43 0
s 1063
+ 1060 0
s 1065
= 1066 1
s 43
s 1060
= 1069 101
refl 1068
law 1071
subst 1070 43 1 143 1072
= 1066 101
add0 43
law 1075
refl 1064
law 1077
subst 1074 1063 43 1076 1078
subst 1067 1068 101 1073 1079
addS 43 0
law 1081
subst 1062 1064 101 1080 1082
mulS 39 1
law 1084
subst 1058 1059 101 1083 1085
intro 1086
gen 1087
mp 1050 1056 1088
mp 45 1046 1089
intro 1090
* 5 39
= 1092 1
+ 690 1
+ 697 5
= 1095 1
= 1095 13
refl 1094
law 1098
subst 1097 690 0 702 1099
subst 1096 2 1 677 1100
mulS 1 0
law 1102
subst 1093 1094 1 1101 1103
gen 1104
mp 42 1091 1105
intro 1106
* 0 101
= 1108 0
imp 37 1109
all 1110
* 0 0
= 1112 0
ind 37
mul0 0
law 1115
mp 1113 1114 1116
* 0 6
= 1118 1
+ 36 0
+ 928 0
= 1121 1
add0 36
law 1123
subst 1122 36 0 143 1124
mulS 0 1
law 1126
subst 1119 1120 0 1125 1127
intro 1128
gen 1129
mp 1111 1117 1130
mp 38 1107 1131
intro 1132
+ 132 18
= 1134 1
+ 777 5
= 1136 1
+ 146 1
+ 17 132
+ 1139 1
+ 17 133
= 1140 1141
+ 257 1
+ 132 8
= 1143 1144
all 1145
spec 23 5 143
spec 1146 17 1147
spec 1142 1 1148
= 1136 13
spec 575 5 576
refl 19
law 1152
subst 1150 18 146 1151 1153
subst 1137 1138 31 1149 1154
= 1 1136
+ 777 1
+ 132 25
= 1157 1158
+ 284 1
+ 163 8
= 1160 1161
all 1162
spec 23 17 143
spec 1163 5 1164
spec 1159 1 1165
subst 1156 19 20 1166 1153
subst 1135 19 31 1155 1167
gen 1168
gen 1169
gen 1170
mp 35 1133 1171
intro 1172
+ 17 13
+ 257 17
= 1 1175
spec 1163 1 1164
spec 1145 5 1177
refl 26
law 1179
subst 1176 26 1174 1178 1180
= 1134 133
= 25 554
spec 15 5 143
spec 1183 1 1184
refl 20
law 1186
subst 1182 8 13 1185 1187
subst 1135 1174 26 1181 1188
subst 1137 20 26 1189 1166
gen 1190
gen 1191
gen 1192
mp 30 1173 1193
intro 1194
+ 18 101
+ 17 824
= 1196 1197
imp 21 1198
all 1199
+ 8 0
+ 5 314
= 1201 1202
ind 21
+ 18 0
= 1205 1
= 18 25
= 1 316
refl 314
law 1209
subst 1208 314 1 320 1210
refl 8
law 1212
subst 1207 1 314 1211 1213
add0 8
law 1215
subst 1206 8 1202 1214 1216
mp 1203 1204 1217
+ 777 6
= 1219 1
s 19
s 1136
= 1222 1
s 20
s 1134
= 1225 1
+ 17 9
+ 132 859
= 1228 133
= 1 855
refl 824
law 1231
subst 1230 824 9 909 1232
refl 1227
law 1234
subst 1229 9 824 1233 1235
= 1 1228
addS 17 8
law 1238
subst 1237 1227 1224 1239 1235
subst 1226 1227 1197 1236 1240
= 1222 101
refl 1221
law 1243
subst 1242 19 20 143 1244
subst 1223 1224 1197 1241 1245
addS 18 1
law 1247
subst 1220 1221 1197 1246 1248
intro 1249
gen 1250
mp 1200 1218 1251
gen 1252
gen 1253
mp 24 1195 1254
intro 1255
+ 101 5
= 824 1257
imp 14 1258
all 1259
= 314 2
ind 14
+ 0 5
= 1 1263
refl 2
law 1265
subst 1264 2 1 677 1266
subst 663 1 2 1267 320
mp 1261 1262 1268
= 855 1
= 859 1
s 13
+ 6 17
= 1 1273
spec 11 1 143
spec 10 5 1275
refl 1257
law 1277
subst 1274 1257 1272 1276 1278
= 859 101
refl 9
law 1281
subst 1280 8 13 143 1282
subst 1271 1272 1257 1279 1283
subst 1270 9 1257 1284 909
intro 1285
gen 1286
mp 1260 1269 1287
gen 1288
mp 16 1256 1289
intro 1290
+ 6 101
s 824
= 1292 1293
imp 10 1294
all 1295
+ 101 0
= 1297 315
ind 10
+ 6 0
= 1300 1
subst 507 1 314 1211 532
add0 101
law 1303
subst 1301 101 315 1302 1304
mp 1298 1299 1305
+ 90 6
= 1307 1
s 7
+ 90 5
s 1310
= 1311 1
s 9
s 859
= 1314 101
refl 1313
law 1316
subst 1315 9 824 1233 1317
= 1311 101
refl 1309
law 1320
subst 1319 7 9 143 1321
subst 1312 1313 1293 1318 1322
addS 6 1
law 1324
subst 1308 1309 1293 1323 1325
intro 1326
gen 1327
mp 1296 1306 1328
gen 1329
mp 12 1291 1330
intro 1331
+ 0 101
= 1333 101
imp 3 1334
all 1335
+ 0 0
= 1337 0
ind 3
add0 0
law 1340
mp 1338 1339 1341
+ 0 6
= 1343 1
s 2
s 1263
= 1346 101
refl 1345
law 1348
subst 1347 2 1 143 1349
addS 0 1
law 1351
subst 1344 1345 101 1350 1352
intro 1353
gen 1354
mp 1336 1342 1355
mp 4 1332 1356"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ 0)))) → (∃ n3 : Nat, ((n2 + n3) = n0))))))) :=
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
