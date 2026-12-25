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
  peanis_table% "v n4
z
= 0 1
v n1
v n5
= 3 4
v n0
v n2
= 6 7
bot
imp 8 9
imp 5 10
imp 11 9
imp 2 12
s 1
+ 14 6
= 15 4
imp 16 9
all 17
imp 18 9
= 3 0
v n3
= 6 21
imp 22 9
imp 20 23
imp 24 9
imp 19 25
imp 26 9
imp 13 27
imp 28 9
= 21 1
= 7 1
imp 30 31
= 15 0
imp 33 9
all 34
imp 35 9
+ 7 14
= 37 21
imp 36 38
imp 39 9
imp 32 40
imp 41 9
imp 30 9
imp 2 43
imp 44 9
imp 45 9
* 4 6
+ 3 47
* 4 21
+ 0 49
= 48 50
imp 46 51
imp 42 52
imp 29 53
all 54
all 55
all 56
all 57
all 58
all 59"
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
= 5 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 0
= 28 8
imp 92 86
all 93
imp 94 86
imp 91 95
all 96
all 97
v n3
+ 99 0
= 100 20
imp 101 86
all 102
imp 103 86
= 100 8
imp 105 86
all 106
imp 107 86
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 0
= 115 99
imp 116 86
all 117
imp 118 86
+ 114 20
+ 120 0
+ 99 8
= 121 122
imp 123 86
all 124
imp 125 86
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
s 20
+ 133 0
= 134 9
imp 135 86
all 136
imp 137 86
imp 95 138
all 139
all 140
= 10 8
imp 142 86
all 143
imp 144 86
imp 145 86
all 146
= 0 1
imp 148 86
s 0
= 8 150
imp 151 86
all 152
imp 153 86
imp 149 154
all 155
imp 95 86
= 11 20
imp 158 86
all 159
imp 160 86
imp 157 161
all 162
all 163
imp 91 86
= 134 8
imp 166 86
all 167
imp 168 86
imp 165 169
imp 95 170
all 171
all 172
imp 161 91
imp 95 174
all 175
all 176
= 10 20
imp 178 86
all 179
imp 180 86
imp 157 181
all 182
all 183
imp 169 86
imp 185 161
all 186
all 187
= 99 8
= 20 0
+ 99 20
= 191 11
imp 190 192
imp 189 193
all 194
all 195
all 196
all 197
+ 54 0
= 150 199
all 200
* 1 20
+ 202 0
= 8 203
imp 91 204
all 205
all 206
all 207
v n6
v n5
+ 209 210
= 211 20
+ 114 99
= 213 8
* 209 0
+ 215 114
* 210 0
+ 217 99
+ 216 218
+ 73 8
= 219 220
imp 214 221
imp 212 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
= 114 1
imp 231 86
+ 8 217
* 210 99
+ 114 234
= 233 235
hyp
= 199 210
imp 238 86
all 239
imp 240 86
= 8 114
= 0 99
imp 243 86
imp 242 244
imp 245 86
= 217 234
= 0 210
* 209 8
* 209 114
= 249 250
+ 0 249
+ 210 250
= 252 253
imp 251 254
imp 248 255
= 0 8
v n7
* 258 20
* 258 210
= 259 260
+ 0 259
+ 8 260
= 262 263
imp 261 264
imp 257 265
all 266
v n8
* 268 209
= 20 269
+ 8 269
= 45 271
imp 270 272
imp 257 273
all 274
all 275
= 20 99
+ 8 99
= 45 278
imp 277 279
imp 257 280
all 281
all 282
all 283
+ 20 114
+ 285 0
= 286 278
imp 287 86
all 288
imp 289 86
+ 278 0
= 291 285
imp 292 86
all 293
imp 294 86
= 286 8
imp 296 86
all 297
imp 298 86
= 11 285
imp 300 86
all 301
imp 302 86
= 278 0
imp 303 304
imp 299 305
spec 176 45 237
spec 306 278 307
s 285
+ 309 0
= 310 278
imp 311 86
all 312
imp 313 86
imp 314 86
+ 99 210
s 316
+ 317 0
= 318 8
imp 319 86
all 320
imp 321 86
imp 322 86
= 11 316
imp 324 86
all 325
imp 326 86
imp 323 327
spec 187 278 237
spec 328 45 329
+ 285 278
s 331
+ 332 0
= 333 331
imp 334 86
all 335
imp 336 86
+ 278 45
spec 146 338 237
+ 278 309
+ 340 0
= 341 331
imp 342 86
all 343
imp 344 86
= 333 340
imp 346 86
all 347
imp 348 86
+ 316 285
s 350
+ 351 0
+ 285 317
= 352 353
imp 354 86
all 355
imp 356 86
+ 353 0
= 358 8
imp 359 86
all 360
imp 361 86
= 352 8
imp 363 86
all 364
imp 365 86
imp 362 366
imp 357 367
+ 114 209
+ 369 316
s 370
+ 371 0
= 372 20
imp 373 86
all 374
imp 375 86
= 372 8
imp 377 86
all 378
imp 379 86
imp 95 380
imp 376 381
all 382
s 278
+ 45 384
s 338
spec 112 386 237
spec 383 385 387
spec 368 338 388
+ 386 1
= 390 385
spec 347 1 237
+ 332 1
= 393 0
* 54 8
* 54 20
* 54 99
+ 397 54
+ 396 398
+ 395 399
+ 58 400
= 0 340
= 340 0
* 1 8
* 1 99
+ 405 1
+ 396 406
+ 404 407
+ 58 408
+ 202 398
+ 395 410
+ 51 411
+ 409 412
+ 408 411
= 414 400
+ 54 1
= 416 54
* 1 114
+ 418 1
+ 397 419
+ 202 420
* 54 114
+ 422 54
+ 405 423
+ 396 424
+ 421 425
+ 397 423
+ 396 427
= 426 428
+ 58 421
+ 51 425
+ 430 431
+ 58 428
= 432 433
imp 429 434
imp 417 435
* 1 210
+ 437 1
+ 422 438
+ 405 439
* 54 210
+ 441 54
+ 418 442
+ 397 443
+ 440 444
= 445 8
+ 58 440
+ 51 444
+ 447 448
+ 58 8
= 449 450
imp 446 451
imp 417 452
all 453
= 416 20
* 1 209
+ 456 1
+ 441 457
+ 418 458
* 54 209
+ 460 54
+ 437 461
+ 422 462
+ 459 463
= 464 8
+ 58 459
+ 51 463
+ 466 467
= 468 220
imp 465 469
imp 455 470
all 471
all 472
* 1 258
+ 474 1
+ 460 475
+ 437 476
+ 477 99
= 478 8
+ 58 477
+ 51 99
+ 480 481
= 482 220
imp 479 483
imp 455 484
all 485
all 486
all 487
+ 58 114
+ 489 481
= 490 220
imp 214 491
imp 455 492
all 493
all 494
all 495
all 496
+ 54 210
= 498 20
+ 489 218
= 500 220
imp 214 501
imp 499 502
all 503
all 504
all 505
all 506
all 507
spec 229 54 237
spec 508 1 509
spec 497 408 510
spec 488 411 511
spec 473 54 512
spec 454 400 513
spec 436 0 514
spec 3 54 237
mp 417 515 516
+ 407 410
= 518 399
+ 1 54
= 520 54
+ 420 424
= 522 427
+ 51 420
+ 58 424
+ 524 525
+ 58 427
= 526 527
imp 523 528
imp 521 529
+ 439 443
= 531 8
+ 51 439
+ 58 443
+ 533 534
= 535 450
imp 532 536
imp 521 537
all 538
= 520 20
+ 458 462
= 541 8
+ 51 458
+ 58 462
+ 543 544
= 545 220
imp 542 546
imp 540 547
all 548
all 549
+ 476 99
= 551 8
+ 51 476
+ 58 99
+ 553 554
= 555 220
imp 552 556
imp 540 557
all 558
all 559
all 560
+ 51 114
+ 562 554
= 563 220
imp 214 564
imp 540 565
all 566
all 567
all 568
all 569
+ 1 210
= 571 20
+ 562 218
= 573 220
imp 214 574
imp 572 575
all 576
all 577
all 578
all 579
all 580
spec 229 1 237
spec 581 54 582
spec 570 407 583
spec 561 410 584
spec 550 54 585
spec 539 399 586
spec 530 8 587
spec 6 54 237
mp 521 588 589
+ 406 398
= 591 398
+ 419 423
= 593 423
+ 58 419
+ 51 423
+ 595 596
+ 58 423
= 597 598
imp 594 599
imp 417 600
+ 438 442
= 602 8
+ 58 438
+ 51 442
+ 604 605
= 606 450
imp 603 607
imp 417 608
all 609
+ 457 461
= 611 8
+ 58 457
+ 51 461
+ 613 614
= 615 220
imp 612 616
imp 455 617
all 618
all 619
+ 475 99
= 621 8
+ 58 475
+ 623 481
= 624 220
imp 622 625
imp 455 626
all 627
all 628
all 629
spec 497 406 510
spec 630 398 631
spec 620 54 632
spec 610 398 633
spec 601 20 634
mp 417 635 516
+ 51 1
+ 58 54
+ 637 638
= 639 638
imp 521 640
imp 521 641
= 520 8
= 639 450
imp 643 644
imp 521 645
all 646
= 639 220
imp 643 648
imp 540 649
all 650
all 651
+ 1 99
= 653 8
+ 637 554
= 655 220
imp 654 656
imp 540 657
all 658
all 659
all 660
spec 570 1 583
spec 661 54 662
spec 652 54 663
spec 647 54 664
spec 642 99 665
mp 521 666 589
mp 521 667 589
mp 592 636 668
mp 519 590 669
mp 415 517 670
= 384 412
= 45 409
+ 395 421
= 278 674
= 309 0
+ 674 0
= 340 677
imp 676 678
imp 675 679
= 285 8
= 317 0
= 353 11
imp 682 683
imp 681 684
all 685
= 316 8
+ 316 20
= 688 11
imp 190 689
imp 687 690
all 691
all 692
spec 197 45 237
spec 693 384 694
spec 686 409 695
spec 680 412 696
+ 202 406
+ 404 698
+ 58 699
+ 51 408
+ 700 701
+ 699 408
= 703 408
+ 405 419
+ 202 705
+ 706 421
= 707 421
+ 58 706
+ 51 421
+ 709 710
= 711 430
imp 708 712
imp 417 713
+ 418 438
+ 405 715
+ 716 440
= 717 8
+ 58 716
+ 51 440
+ 719 720
= 721 450
imp 718 722
imp 417 723
all 724
+ 437 457
+ 418 726
+ 727 459
= 728 8
+ 58 727
+ 51 459
+ 730 731
= 732 220
imp 729 733
imp 455 734
all 735
all 736
+ 456 475
+ 437 738
+ 739 99
= 740 8
+ 58 739
+ 742 481
= 743 220
imp 741 744
imp 455 745
all 746
all 747
all 748
spec 497 699 510
spec 749 408 750
spec 737 54 751
spec 725 408 752
spec 714 0 753
mp 417 754 516
+ 698 407
= 756 407
+ 1 1
= 758 1
+ 705 420
= 760 420
+ 51 705
+ 762 524
= 763 524
imp 761 764
imp 759 765
+ 715 439
= 767 8
+ 51 715
+ 769 533
+ 51 8
= 770 771
imp 768 772
imp 759 773
all 774
= 758 20
+ 726 458
= 777 8
+ 51 726
+ 779 543
= 780 220
imp 778 781
imp 776 782
all 783
all 784
+ 738 99
= 786 8
+ 51 738
+ 788 481
= 789 220
imp 787 790
imp 776 791
all 792
all 793
all 794
+ 562 481
= 796 220
imp 214 797
imp 776 798
all 799
all 800
all 801
all 802
spec 581 1 582
spec 803 698 804
spec 795 407 805
spec 785 1 806
spec 775 407 807
spec 766 8 808
spec 3 1 237
mp 759 809 810
+ 406 406
= 812 406
+ 419 419
= 814 419
+ 51 419
+ 816 595
= 817 595
imp 815 818
imp 521 819
+ 438 438
= 821 8
+ 51 438
+ 823 604
= 824 450
imp 822 825
imp 521 826
all 827
+ 457 457
= 829 8
+ 51 457
+ 831 613
= 832 220
imp 830 833
imp 540 834
all 835
all 836
+ 51 475
+ 838 554
= 839 220
imp 622 840
imp 540 841
all 842
all 843
all 844
spec 570 406 583
spec 845 406 846
spec 837 54 847
spec 828 406 848
spec 820 20 849
mp 521 850 589
+ 637 637
= 852 637
imp 759 853
imp 759 854
= 758 8
= 852 771
imp 856 857
imp 759 858
all 859
= 852 220
imp 856 861
imp 776 862
all 863
all 864
+ 637 481
= 866 220
imp 654 867
imp 776 868
all 869
all 870
all 871
spec 803 1 804
spec 872 1 873
spec 865 1 874
spec 860 1 875
spec 855 99 876
mp 759 877 810
mp 759 878 810
mp 813 851 879
mp 757 811 880
mp 704 755 881
= 20 701
= 0 700
+ 395 706
= 8 885
= 99 0
+ 885 0
= 278 888
imp 887 889
imp 886 890
= 114 0
= 285 11
imp 892 893
imp 40 894
all 895
spec 197 0 237
spec 196 20 897
spec 896 700 898
spec 891 701 899
= 0 885
= 885 0
add0 0
law 903
+ 0 699
+ 8 706
= 906 11
= 706 0
add0 1
law 909
+ 1 698
+ 1 705
= 912 5
= 705 0
+ 1 406
+ 1 419
= 916 5
= 419 0
= 419 2
spec 52 99 237
refl 406
law 921
subst 919 405 1 920 922
subst 918 758 1 910 923
refl 915
law 925
subst 917 406 1 924 926
+ 0 419
= 705 928
spec 52 20 237
refl 698
law 931
subst 929 202 1 930 932
subst 914 915 758 927 933
subst 914 758 1 910 934
refl 911
law 936
subst 913 698 1 935 937
+ 0 705
= 706 939
spec 52 8 237
refl 699
law 942
subst 940 404 1 941 943
subst 908 911 758 938 944
subst 908 758 1 910 945
refl 905
law 947
subst 907 699 1 946 948
+ 0 706
= 885 950
spec 59 0 237
refl 700
law 953
subst 951 58 0 952 954
subst 902 905 2 949 955
subst 902 2 0 904 956
subst 901 700 0 957 954
mp 884 900 958
+ 404 421
= 0 960
= 960 0
+ 1 20
spec 6 20 237
+ 1 408
+ 1 421
= 966 5
= 421 0
+ 1 407
+ 1 420
= 970 5
= 420 0
+ 20 1
add0 20
law 974
+ 20 406
+ 99 419
= 977 100
refl 976
law 979
subst 978 406 1 924 980
= 420 928
spec 59 20 237
refl 407
law 984
subst 982 396 20 983 985
subst 972 976 973 981 986
subst 972 973 20 975 987
refl 969
law 989
subst 971 407 20 988 990
+ 0 420
= 421 992
refl 408
law 994
subst 993 404 1 941 995
subst 968 969 963 991 996
subst 968 963 20 964 997
refl 965
law 999
subst 967 408 20 998 1000
+ 0 421
= 960 1002
spec 52 0 237
refl 701
law 1005
subst 1003 51 1 1004 1006
subst 962 965 963 1001 1007
subst 962 963 20 964 1008
subst 961 701 20 1009 1006
mp 883 959 1010
subst 304 702 409 882 1011
mp 673 697 1012
+ 54 278
+ 54 285
= 1015 0
+ 405 54
+ 202 1017
+ 404 1018
+ 51 1019
+ 397 1
+ 202 1021
+ 395 1022
+ 51 1023
+ 1020 1024
+ 1019 1023
= 1026 411
+ 418 54
+ 405 1028
+ 202 1029
+ 422 1
+ 405 1031
+ 396 1032
+ 1030 1033
= 1034 425
+ 51 1030
+ 51 1033
+ 1036 1037
= 1038 431
imp 1035 1039
imp 759 1040
+ 437 54
+ 418 1042
+ 405 1043
+ 441 1
+ 418 1045
+ 397 1046
+ 1044 1047
= 1048 8
+ 51 1044
+ 51 1047
+ 1050 1051
= 1052 771
imp 1049 1053
imp 759 1054
all 1055
+ 456 54
+ 437 1057
+ 418 1058
+ 460 1
+ 437 1060
+ 422 1061
+ 1059 1062
= 1063 8
+ 51 1059
+ 51 1062
+ 1065 1066
= 1067 220
imp 1064 1068
imp 776 1069
all 1070
all 1071
+ 474 54
+ 456 1073
+ 437 1074
+ 1075 99
= 1076 8
+ 51 1075
+ 1078 481
= 1079 220
imp 1077 1080
imp 776 1081
all 1082
all 1083
all 1084
spec 803 1019 804
spec 1085 1023 1086
spec 1072 1 1087
spec 1056 411 1088
spec 1041 0 1089
mp 759 1090 810
+ 1018 1022
= 1092 410
+ 1029 1032
= 1094 424
+ 51 1029
+ 58 1032
+ 1096 1097
= 1098 525
imp 1095 1099
imp 521 1100
+ 1043 1046
= 1102 8
+ 51 1043
+ 58 1046
+ 1104 1105
= 1106 450
imp 1103 1107
imp 521 1108
all 1109
+ 1058 1061
= 1111 8
+ 51 1058
+ 58 1061
+ 1113 1114
= 1115 220
imp 1112 1116
imp 540 1117
all 1118
all 1119
+ 1074 99
= 1121 8
+ 51 1074
+ 1123 554
= 1124 220
imp 1122 1125
imp 540 1126
all 1127
all 1128
all 1129
spec 570 1018 583
spec 1130 1022 1131
spec 1120 54 1132
spec 1110 410 1133
spec 1101 8 1134
mp 521 1135 589
+ 1017 1021
= 1137 398
+ 1028 1031
= 1139 423
+ 51 1028
+ 51 1031
+ 1141 1142
= 1143 596
imp 1140 1144
imp 759 1145
+ 1042 1045
= 1147 8
+ 51 1042
+ 51 1045
+ 1149 1150
= 1151 771
imp 1148 1152
imp 759 1153
all 1154
+ 1057 1060
= 1156 8
+ 51 1057
+ 51 1060
+ 1158 1159
= 1160 220
imp 1157 1161
imp 776 1162
all 1163
all 1164
+ 1073 99
= 1166 8
+ 51 1073
+ 1168 481
= 1169 220
imp 1167 1170
imp 776 1171
all 1172
all 1173
all 1174
spec 803 1017 804
spec 1175 1021 1176
spec 1165 1 1177
spec 1155 398 1178
spec 1146 20 1179
mp 759 1180 810
+ 51 54
+ 58 1
+ 1182 1183
= 1184 638
imp 417 1185
imp 521 1186
= 416 8
= 1184 450
imp 1188 1189
imp 521 1190
all 1191
= 1184 220
imp 1188 1193
imp 540 1194
all 1195
all 1196
+ 54 99
= 1198 8
+ 1182 554
= 1200 220
imp 1199 1201
imp 540 1202
all 1203
all 1204
all 1205
spec 570 54 583
spec 1206 1 1207
spec 1197 54 1208
spec 1192 54 1209
spec 1187 99 1210
mp 521 1211 589
mp 417 1212 516
mp 1138 1181 1213
mp 1093 1136 1214
mp 1027 1091 1215
= 278 1024
= 54 1020
+ 404 1030
= 54 1219
= 285 0
+ 1219 0
= 1015 1222
imp 1221 1223
imp 1220 1224
= 54 8
= 316 0
+ 54 316
= 1228 11
imp 1227 1229
imp 1226 1230
all 1231
+ 54 20
= 1233 11
imp 190 1234
imp 1226 1235
all 1236
all 1237
spec 197 54 237
spec 1238 278 1239
spec 1232 1020 1240
spec 1225 1024 1241
= 54 1019
= 54 0
+ 404 0
= 54 1245
imp 1244 1246
spec 207 0 237
spec 206 54 1248
spec 1247 1019 1249
= 54 1018
= 54 203
imp 1244 1252
+ 405 0
= 8 1254
imp 91 1255
all 1256
spec 207 8 237
spec 1257 54 1258
spec 1253 1018 1259
= 54 1017
= 54 1254
imp 1244 1262
+ 418 0
= 8 1264
imp 91 1265
all 1266
spec 207 20 237
spec 1267 54 1268
spec 1263 1017 1269
= 54 54
= 54 1264
imp 1244 1272
+ 437 0
= 8 1274
imp 91 1275
all 1276
spec 207 99 237
spec 1277 54 1278
spec 1273 54 1279
refl 54
law 1281
mp 1271 1280 1282
mp 1261 1270 1283
mp 1251 1260 1284
mp 1243 1250 1285
mp 1218 1242 1286
+ 395 698
+ 51 1288
+ 404 1022
+ 51 1290
+ 1289 1291
+ 1288 1290
= 1293 1023
+ 396 705
+ 202 1032
+ 1295 1296
= 1297 1033
+ 51 1295
+ 51 1296
+ 1299 1300
= 1301 1037
imp 1298 1302
imp 759 1303
+ 397 715
+ 405 1046
+ 1305 1306
= 1307 8
+ 51 1305
+ 51 1306
+ 1309 1310
= 1311 771
imp 1308 1312
imp 759 1313
all 1314
+ 422 726
+ 418 1061
+ 1316 1317
= 1318 8
+ 51 1316
+ 51 1317
+ 1320 1321
= 1322 220
imp 1319 1323
imp 776 1324
all 1325
all 1326
+ 441 738
+ 1328 99
= 1329 8
+ 51 1328
+ 1331 481
= 1332 220
imp 1330 1333
imp 776 1334
all 1335
all 1336
all 1337
spec 803 1288 804
spec 1338 1290 1339
spec 1327 1 1340
spec 1315 1023 1341
spec 1304 0 1342
mp 759 1343 810
+ 698 1022
= 1345 1022
+ 705 1032
= 1347 1032
+ 58 705
+ 51 1032
+ 1349 1350
= 1351 1097
imp 1348 1352
imp 417 1353
+ 715 1046
= 1355 8
+ 58 715
+ 51 1046
+ 1357 1358
= 1359 450
imp 1356 1360
imp 417 1361
all 1362
+ 726 1061
= 1364 8
+ 58 726
+ 51 1061
+ 1366 1367
= 1368 220
imp 1365 1369
imp 455 1370
all 1371
all 1372
+ 58 738
+ 1374 481
= 1375 220
imp 787 1376
imp 455 1377
all 1378
all 1379
all 1380
spec 497 698 510
spec 1381 1022 1382
spec 1373 54 1383
spec 1363 1022 1384
spec 1354 8 1385
mp 417 1386 516
+ 406 1021
= 1388 1021
+ 419 1031
= 1390 1031
+ 816 1142
= 1392 1142
imp 1391 1393
imp 759 1394
+ 438 1045
= 1396 8
+ 823 1150
= 1398 771
imp 1397 1399
imp 759 1400
all 1401
+ 457 1060
= 1403 8
+ 831 1159
= 1405 220
imp 1404 1406
imp 776 1407
all 1408
all 1409
+ 838 481
= 1411 220
imp 622 1412
imp 776 1413
all 1414
all 1415
all 1416
spec 803 406 804
spec 1417 1021 1418
spec 1410 1 1419
spec 1402 1021 1420
spec 1395 20 1421
mp 759 1422 810
+ 637 1183
= 1424 1183
imp 759 1425
imp 521 1426
= 1424 450
imp 856 1428
imp 521 1429
all 1430
= 1424 220
imp 856 1432
imp 540 1433
all 1434
all 1435
spec 661 1 662
spec 1436 54 1437
spec 1431 1 1438
spec 1427 99 1439
mp 521 1440 589
mp 759 1441 810
mp 1389 1423 1442
mp 1346 1387 1443
mp 1294 1344 1444
= 99 1291
= 8 1289
+ 404 1295
= 20 1448
+ 1448 0
= 285 1450
imp 892 1451
imp 1449 1452
= 210 0
= 316 11
imp 1454 1455
imp 189 1456
all 1457
= 114 8
= 120 11
imp 190 1460
imp 1459 1461
all 1462
all 1463
spec 197 8 237
spec 1464 99 1465
spec 1458 1289 1466
spec 1453 1291 1467
= 0 1448
= 1448 0
+ 1 8
spec 6 8 237
+ 1 1288
+ 1 1295
= 1474 5
= 1295 0
+ 8 1
add0 8
law 1478
+ 8 698
+ 20 705
= 1481 28
refl 1480
law 1483
subst 1482 698 1 935 1484
= 1295 939
spec 59 8 237
refl 1288
law 1488
subst 1486 395 8 1487 1489
subst 1476 1480 1477 1485 1490
subst 1476 1477 8 1479 1491
refl 1473
law 1493
subst 1475 1288 8 1492 1494
+ 0 1295
= 1448 1496
refl 1289
law 1498
subst 1497 51 1 1004 1499
subst 1470 1473 1471 1495 1500
subst 1470 1471 8 1472 1501
subst 1469 1289 8 1502 1499
mp 1447 1468 1503
+ 404 1296
= 0 1505
= 1505 0
spec 6 99 237
+ 1 1290
+ 1 1296
= 1510 5
= 1296 0
+ 1 1022
+ 1 1032
= 1514 5
= 1032 0
+ 1 1021
+ 1 1031
= 1518 5
= 1031 0
+ 99 1
add0 99
law 1522
= 1031 2
spec 59 99 237
refl 1021
law 1526
subst 1524 397 99 1525 1527
subst 1520 1521 99 1523 1528
refl 1517
law 1530
subst 1519 1021 99 1529 1531
+ 0 1031
= 1032 1533
refl 1022
law 1535
subst 1534 202 1 930 1536
subst 1516 1517 653 1532 1537
subst 1516 653 99 1508 1538
refl 1513
law 1540
subst 1515 1022 99 1539 1541
+ 0 1032
= 1296 1543
refl 1290
law 1545
subst 1544 404 1 941 1546
subst 1512 1513 653 1542 1547
subst 1512 653 99 1508 1548
refl 1509
law 1550
subst 1511 1290 99 1549 1551
+ 0 1296
= 1505 1553
refl 1291
law 1555
subst 1554 51 1 1004 1556
subst 1507 1509 653 1552 1557
subst 1507 653 99 1508 1558
subst 1506 1291 99 1559 1556
mp 1446 1504 1560
subst 1221 1292 1024 1445 1561
mp 1217 1287 1562
subst 1016 1025 412 1216 1563
spec 200 278 237
subst 676 1014 412 1564 1565
mp 672 1013 1566
subst 403 413 401 671 1567
refl 385
law 1569
subst 402 385 401 1568 1570
+ 51 699
+ 401 1572
+ 400 699
= 1574 400
+ 428 706
= 1576 428
+ 51 706
+ 433 1578
= 1579 433
imp 1577 1580
imp 417 1581
+ 422 442
+ 397 1583
+ 1584 716
= 1585 8
+ 58 1584
+ 51 716
+ 1587 1588
= 1589 450
imp 1586 1590
imp 417 1591
all 1592
+ 441 461
+ 422 1594
+ 1595 727
= 1596 8
+ 58 1595
+ 51 727
+ 1598 1599
= 1600 220
imp 1597 1601
imp 455 1602
all 1603
all 1604
* 54 258
+ 1606 54
+ 460 1607
+ 441 1608
+ 1609 99
= 1610 8
+ 58 1609
+ 1612 481
= 1613 220
imp 1611 1614
imp 455 1615
all 1616
all 1617
all 1618
spec 497 400 510
spec 1619 699 1620
spec 1605 54 1621
spec 1593 400 1622
spec 1582 0 1623
mp 417 1624 516
+ 399 698
= 1626 399
+ 427 705
= 1628 427
+ 527 762
= 1630 527
imp 1629 1631
imp 417 1632
+ 1583 715
= 1634 8
+ 58 1583
+ 1636 769
= 1637 450
imp 1635 1638
imp 417 1639
all 1640
+ 1594 726
= 1642 8
+ 58 1594
+ 1644 779
= 1645 220
imp 1643 1646
imp 455 1647
all 1648
all 1649
+ 1608 99
= 1651 8
+ 58 1608
+ 1653 481
= 1654 220
imp 1652 1655
imp 455 1656
all 1657
all 1658
all 1659
spec 497 399 510
spec 1660 698 1661
spec 1650 54 1662
spec 1641 399 1663
spec 1633 8 1664
mp 417 1665 516
+ 398 406
= 1667 398
+ 423 419
= 1669 423
+ 598 816
= 1671 598
imp 1670 1672
imp 417 1673
+ 442 438
= 1675 8
+ 58 442
+ 1677 823
= 1678 450
imp 1676 1679
imp 417 1680
all 1681
+ 461 457
= 1683 8
+ 58 461
+ 1685 831
= 1686 220
imp 1684 1687
imp 455 1688
all 1689
all 1690
+ 1607 99
= 1692 8
+ 58 1607
+ 1694 481
= 1695 220
imp 1693 1696
imp 455 1697
all 1698
all 1699
all 1700
spec 497 398 510
spec 1701 406 1702
spec 1691 54 1703
spec 1682 398 1704
spec 1674 20 1705
mp 417 1706 516
+ 638 637
= 1708 638
imp 417 1709
imp 417 1710
= 1708 450
imp 1188 1712
imp 417 1713
all 1714
= 1708 220
imp 1188 1716
imp 455 1717
all 1718
all 1719
+ 638 481
= 1721 220
imp 1199 1722
imp 455 1723
all 1724
all 1725
all 1726
spec 497 54 510
spec 1727 1 1728
spec 1720 54 1729
spec 1715 54 1730
spec 1711 99 1731
mp 417 1732 516
mp 417 1733 516
mp 1668 1707 1734
mp 1627 1666 1735
mp 1575 1625 1736
= 1 1572
= 386 401
+ 395 428
= 332 1740
= 1 0
+ 1740 0
= 393 1743
imp 1742 1744
imp 1741 1745
= 351 8
+ 351 1
= 1748 11
imp 1742 1749
imp 1747 1750
all 1751
= 371 8
+ 371 20
= 1754 11
imp 190 1755
imp 1753 1756
all 1757
all 1758
spec 197 386 237
spec 1759 1 1760
spec 1752 401 1761
spec 1746 1572 1762
= 332 0
+ 54 338
+ 54 331
= 1766 0
+ 396 1021
+ 395 1768
+ 58 1769
+ 1020 1770
+ 1019 1769
= 1772 400
+ 397 1031
+ 396 1774
+ 1030 1775
= 1776 428
+ 58 1775
+ 1036 1778
= 1779 433
imp 1777 1780
imp 521 1781
+ 422 1045
+ 397 1783
+ 1044 1784
= 1785 8
+ 58 1784
+ 1050 1787
= 1788 450
imp 1786 1789
imp 521 1790
all 1791
+ 441 1060
+ 422 1793
+ 1059 1794
= 1795 8
+ 58 1794
+ 1065 1797
= 1798 220
imp 1796 1799
imp 540 1800
all 1801
all 1802
+ 1078 554
= 1804 220
imp 1077 1805
imp 540 1806
all 1807
all 1808
all 1809
spec 570 1019 583
spec 1810 1769 1811
spec 1803 54 1812
spec 1792 400 1813
spec 1782 0 1814
mp 521 1815 589
+ 1018 1768
= 1817 399
+ 1029 1774
= 1819 427
+ 58 1774
+ 1096 1821
= 1822 527
imp 1820 1823
imp 521 1824
+ 1043 1783
= 1826 8
+ 58 1783
+ 1104 1828
= 1829 450
imp 1827 1830
imp 521 1831
all 1832
+ 1058 1793
= 1834 8
+ 58 1793
+ 1113 1836
= 1837 220
imp 1835 1838
imp 540 1839
all 1840
all 1841
spec 1130 1768 1131
spec 1842 54 1843
spec 1833 399 1844
spec 1825 8 1845
mp 521 1846 589
+ 58 1031
+ 1141 1848
= 1849 598
imp 1140 1850
imp 521 1851
+ 58 1045
+ 1149 1853
= 1854 450
imp 1148 1855
imp 521 1856
all 1857
+ 58 1060
+ 1158 1859
= 1860 220
imp 1157 1861
imp 540 1862
all 1863
all 1864
+ 1168 554
= 1866 220
imp 1167 1867
imp 540 1868
all 1869
all 1870
all 1871
spec 570 1017 583
spec 1872 1021 1873
spec 1865 54 1874
spec 1858 398 1875
spec 1852 20 1876
mp 521 1877 589
mp 1138 1878 1213
mp 1818 1847 1879
mp 1773 1816 1880
= 338 1770
= 331 0
= 1766 1222
imp 1883 1884
imp 1220 1885
= 350 0
+ 54 350
= 1888 11
imp 1887 1889
imp 1226 1890
all 1891
spec 1238 338 1239
spec 1892 1020 1893
spec 1886 1770 1894
mp 1218 1895 1286
+ 1024 409
+ 1023 408
= 1898 1769
+ 1033 421
= 1900 1775
+ 1037 430
= 1902 1778
imp 1901 1903
imp 521 1904
+ 1047 440
= 1906 8
+ 1051 447
= 1908 450
imp 1907 1909
imp 521 1910
all 1911
+ 1062 459
= 1913 8
+ 1066 466
= 1915 220
imp 1914 1916
imp 540 1917
all 1918
all 1919
+ 1606 1
+ 456 1921
+ 441 1922
+ 1923 99
= 1924 8
+ 51 1923
+ 1926 554
= 1927 220
imp 1925 1928
imp 540 1929
all 1930
all 1931
all 1932
spec 570 1023 583
spec 1933 408 1934
spec 1920 54 1935
spec 1912 1769 1936
spec 1905 0 1937
mp 521 1938 589
+ 1022 407
= 1940 1768
+ 1032 420
= 1942 1774
+ 1097 524
= 1944 1821
imp 1943 1945
imp 417 1946
+ 1046 439
= 1948 8
+ 1105 533
= 1950 450
imp 1949 1951
imp 417 1952
all 1953
+ 1061 458
= 1955 8
+ 1114 543
= 1957 220
imp 1956 1958
imp 455 1959
all 1960
all 1961
+ 1922 99
= 1963 8
+ 58 1922
+ 1965 481
= 1966 220
imp 1964 1967
imp 455 1968
all 1969
all 1970
all 1971
spec 497 1022 510
spec 1972 407 1973
spec 1962 54 1974
spec 1954 1768 1975
spec 1947 8 1976
mp 417 1977 516
+ 1021 406
= 1979 1021
+ 1031 419
= 1981 1031
+ 1142 595
= 1983 1848
imp 1982 1984
imp 521 1985
+ 1045 438
= 1987 8
+ 1150 604
= 1989 450
imp 1988 1990
imp 521 1991
all 1992
+ 1060 457
= 1994 8
+ 1159 613
= 1996 220
imp 1995 1997
imp 540 1998
all 1999
all 2000
+ 1921 99
= 2002 8
+ 51 1921
+ 2004 554
= 2005 220
imp 2003 2006
imp 540 2007
all 2008
all 2009
all 2010
spec 570 1021 583
spec 2011 406 2012
spec 2001 54 2013
spec 1993 1021 2014
spec 1986 20 2015
mp 521 2016 589
+ 1183 637
= 2018 1183
imp 759 2019
imp 417 2020
= 2018 450
imp 856 2022
imp 417 2023
all 2024
= 2018 220
imp 856 2026
imp 455 2027
all 2028
all 2029
+ 1183 481
= 2031 220
imp 654 2032
imp 455 2033
all 2034
all 2035
all 2036
spec 497 1 510
spec 2037 1 2038
spec 2030 54 2039
spec 2025 1 2040
spec 2021 99 2041
mp 417 2042 516
mp 759 2043 810
mp 1980 2017 2044
mp 1941 1978 2045
mp 1899 1939 2046
+ 404 1033
= 285 2048
+ 2048 0
= 331 2050
imp 304 2051
imp 2049 2052
= 350 11
imp 1221 2054
imp 687 2055
all 2056
= 369 8
+ 369 20
= 2059 11
imp 190 2060
imp 2058 2061
all 2062
all 2063
spec 197 278 237
spec 2064 45 2065
spec 2057 1024 2066
spec 2053 409 2067
mp 1217 2068 1562
mp 673 2069 1012
subst 1883 1897 1770 2047 2070
mp 1882 1896 2071
subst 1767 1771 401 1881 2072
spec 200 338 237
subst 1764 1765 401 2073 2074
mp 1739 1763 2075
= 1 699
= 1 1245
imp 1742 2078
spec 206 1 1248
spec 2079 699 2080
= 1 698
= 1 203
imp 1742 2083
spec 1257 1 1258
spec 2084 698 2085
= 1 406
= 1 1254
imp 1742 2088
spec 1267 1 1268
spec 2089 406 2090
= 1 1
= 1 1264
imp 1742 2093
spec 1277 1 1278
spec 2094 1 2095
refl 1
law 2097
mp 2092 2096 2098
mp 2087 2091 2099
mp 2082 2086 2100
mp 2077 2081 2101
mp 1738 2076 2102
subst 394 1573 401 1737 2103
subst 394 401 385 1571 2104
mp 391 392 2105
intro 2106
mp 349 389 2107
= 286 316
imp 2109 86
all 2110
imp 2111 86
+ 316 8
= 358 2113
imp 2114 86
all 2115
imp 2116 86
imp 322 2117
imp 2112 2118
+ 316 0
= 2120 369
imp 2121 86
all 2122
imp 2123 86
+ 688 0
+ 369 8
= 2125 2126
imp 2127 86
all 2128
imp 2129 86
imp 95 2130
imp 2124 2131
all 2132
+ 369 0
= 2134 99
imp 2135 86
all 2136
imp 2137 86
+ 2059 0
= 2139 122
imp 2140 86
all 2141
imp 2142 86
imp 95 2143
imp 2138 2144
all 2145
all 2146
spec 131 45 237
spec 2147 278 2148
spec 2133 384 2149
spec 2119 45 2150
= 100 114
imp 2152 86
all 2153
imp 2154 86
= 28 99
imp 2156 86
all 2157
imp 2158 86
= 115 8
imp 2160 86
all 2161
imp 2162 86
= 286 122
imp 2164 86
all 2165
imp 2166 86
imp 2163 2167
imp 2159 2168
+ 191 0
+ 114 8
= 2170 2171
imp 2172 86
all 2173
imp 2174 86
imp 95 2175
imp 2155 2176
all 2177
spec 131 0 237
spec 130 8 2179
spec 2178 20 2180
spec 2169 99 2181
spec 97 0 237
spec 96 8 2183
mp 257 2184 237
mp 161 2182 2185
imp 887 2163
spec 97 20 237
spec 2187 99 2188
mp 277 2189 237
mp 2155 2186 2190
mp 295 2151 2191
mp 314 2192 237
mp 345 2108 2193
mp 337 339 2194
intro 2195
mp 315 330 2196
mp 295 308 2197
+ 384 0
= 2199 285
imp 2200 86
all 2201
imp 2202 86
imp 2203 86
= 310 8
imp 2205 86
all 2206
imp 2207 86
imp 2208 86
imp 2209 303
spec 187 45 237
spec 2210 278 2211
+ 278 285
s 2213
+ 2214 0
= 2215 2213
imp 2216 86
all 2217
imp 2218 86
+ 45 278
spec 146 2220 237
+ 285 384
+ 2222 0
= 2223 2213
imp 2224 86
all 2225
imp 2226 86
= 2215 2222
imp 2228 86
all 2229
imp 2230 86
+ 285 316
s 2232
+ 2233 0
+ 316 309
= 2234 2235
imp 2236 86
all 2237
imp 2238 86
+ 2235 0
= 2240 8
imp 2241 86
all 2242
imp 2243 86
= 2234 8
imp 2245 86
all 2246
imp 2247 86
imp 2244 2248
imp 2239 2249
+ 316 369
s 2251
+ 2252 0
= 2253 20
imp 2254 86
all 2255
imp 2256 86
= 2253 8
imp 2258 86
all 2259
imp 2260 86
imp 95 2261
imp 2257 2262
all 2263
s 45
+ 278 2265
s 2220
spec 112 2267 237
spec 2264 2266 2268
spec 2250 2220 2269
+ 2267 1
= 2271 2266
spec 2229 1 237
+ 2214 1
= 2274 0
= 0 2222
= 2222 0
+ 396 1017
+ 404 2278
+ 58 2279
+ 1024 2280
+ 1023 2279
= 2282 400
+ 397 1028
+ 202 2284
+ 1033 2285
= 2286 428
+ 58 2285
+ 1037 2288
= 2289 433
imp 2287 2290
imp 521 2291
+ 422 1042
+ 405 2293
+ 1047 2294
= 2295 8
+ 58 2294
+ 1051 2297
= 2298 450
imp 2296 2299
imp 521 2300
all 2301
+ 441 1057
+ 418 2303
+ 1062 2304
= 2305 8
+ 58 2304
+ 1066 2307
= 2308 220
imp 2306 2309
imp 540 2310
all 2311
all 2312
spec 1933 2279 1934
spec 2313 54 2314
spec 2302 400 2315
spec 2292 0 2316
mp 521 2317 589
+ 1022 2278
= 2319 399
+ 1032 2284
= 2321 427
+ 51 2284
+ 1097 2323
= 2324 527
imp 2322 2325
imp 417 2326
+ 1046 2293
= 2328 8
+ 51 2293
+ 1105 2330
= 2331 450
imp 2329 2332
imp 417 2333
all 2334
+ 1061 2303
= 2336 8
+ 51 2303
+ 1114 2338
= 2339 220
imp 2337 2340
imp 455 2341
all 2342
all 2343
spec 1972 2278 1973
spec 2344 54 2345
spec 2335 399 2346
spec 2327 8 2347
mp 417 2348 516
+ 1021 1017
= 2350 398
+ 1031 1028
= 2352 423
+ 58 1028
+ 1142 2354
= 2355 598
imp 2353 2356
imp 521 2357
+ 1045 1042
= 2359 8
+ 58 1042
+ 1150 2361
= 2362 450
imp 2360 2363
imp 521 2364
all 2365
+ 1060 1057
= 2367 8
+ 58 1057
+ 1159 2369
= 2370 220
imp 2368 2371
imp 540 2372
all 2373
all 2374
spec 2011 1017 2012
spec 2375 54 2376
spec 2366 398 2377
spec 2358 20 2378
mp 521 2379 589
+ 1183 1182
= 2381 638
imp 521 2382
imp 417 2383
= 2381 450
imp 643 2385
imp 417 2386
all 2387
= 2381 220
imp 643 2389
imp 455 2390
all 2391
all 2392
spec 2037 54 2038
spec 2393 54 2394
spec 2388 54 2395
spec 2384 99 2396
mp 417 2397 516
mp 521 2398 589
mp 2351 2380 2399
mp 2320 2349 2400
mp 2283 2318 2401
= 2265 2280
= 384 0
= 2222 2050
imp 2404 2405
imp 2049 2406
= 2235 11
imp 676 2408
imp 687 2409
all 2410
spec 2064 2265 2065
spec 2411 1024 2412
spec 2407 2280 2413
mp 1217 2414 1562
+ 54 45
= 1014 0
+ 1020 409
+ 1019 408
= 2419 2279
+ 1030 421
= 2421 2285
+ 1036 430
= 2423 2288
imp 2422 2424
imp 521 2425
+ 1044 440
= 2427 8
+ 1050 447
= 2429 450
imp 2428 2430
imp 521 2431
all 2432
+ 1059 459
= 2434 8
+ 1065 466
= 2436 220
imp 2435 2437
imp 540 2438
all 2439
all 2440
spec 1810 408 1811
spec 2441 54 2442
spec 2433 2279 2443
spec 2426 0 2444
mp 521 2445 589
+ 1018 407
= 2447 2278
+ 1029 420
= 2449 2284
+ 1096 524
= 2451 2323
imp 2450 2452
imp 759 2453
+ 1043 439
= 2455 8
+ 1104 533
= 2457 771
imp 2456 2458
imp 759 2459
all 2460
+ 1058 458
= 2462 8
+ 1113 543
= 2464 220
imp 2463 2465
imp 776 2466
all 2467
all 2468
+ 1123 481
= 2470 220
imp 1122 2471
imp 776 2472
all 2473
all 2474
all 2475
spec 803 1018 804
spec 2476 407 2477
spec 2469 1 2478
spec 2461 2278 2479
spec 2454 8 2480
mp 759 2481 810
+ 1017 406
= 2483 1017
+ 1028 419
= 2485 1028
+ 1141 595
= 2487 2354
imp 2486 2488
imp 521 2489
+ 1042 438
= 2491 8
+ 1149 604
= 2493 450
imp 2492 2494
imp 521 2495
all 2496
+ 1057 457
= 2498 8
+ 1158 613
= 2500 220
imp 2499 2501
imp 540 2502
all 2503
all 2504
spec 1872 406 1873
spec 2505 54 2506
spec 2497 1017 2507
spec 2490 20 2508
mp 521 2509 589
+ 1182 637
= 2511 1182
imp 417 2512
imp 759 2513
= 2511 771
imp 1188 2515
imp 759 2516
all 2517
= 2511 220
imp 1188 2519
imp 776 2520
all 2521
all 2522
+ 1182 481
= 2524 220
imp 1199 2525
imp 776 2526
all 2527
all 2528
all 2529
spec 803 54 804
spec 2530 1 2531
spec 2523 1 2532
spec 2518 54 2533
spec 2514 99 2534
mp 759 2535 810
mp 417 2536 516
mp 2484 2510 2537
mp 2448 2482 2538
mp 2420 2446 2539
= 1014 1222
imp 304 2541
imp 1220 2542
= 1015 11
imp 1221 2544
imp 1226 2545
all 2546
spec 1238 45 1239
spec 2547 1020 2548
spec 2543 409 2549
mp 1218 2550 1286
mp 673 2551 1012
subst 2417 2418 2280 2540 2552
spec 200 45 237
subst 2404 2416 2280 2553 2554
mp 2403 2415 2555
subst 2277 2281 401 2402 2556
refl 2266
law 2558
subst 2276 2266 401 2557 2559
= 2267 401
= 2214 1740
= 2274 1743
imp 1742 2563
imp 2562 2564
= 2233 8
+ 2233 1
= 2567 11
imp 1742 2568
imp 2566 2569
all 2570
= 2252 8
+ 2252 20
= 2573 11
imp 190 2574
imp 2572 2575
all 2576
all 2577
spec 197 2267 237
spec 2578 1 2579
spec 2571 401 2580
spec 2565 1572 2581
= 2214 0
+ 54 2220
+ 54 2213
= 2585 0
= 2220 1770
= 2213 0
= 2585 1222
imp 2588 2589
imp 1220 2590
= 2232 0
+ 54 2232
= 2593 11
imp 2592 2594
imp 1226 2595
all 2596
spec 1238 2220 1239
spec 2597 1020 2598
spec 2591 1770 2599
mp 1218 2600 1286
+ 409 1024
+ 408 1023
= 2603 1769
+ 421 1033
= 2605 1775
+ 430 1037
= 2607 1778
imp 2606 2608
imp 417 2609
+ 440 1047
= 2611 8
+ 447 1051
= 2613 450
imp 2612 2614
imp 417 2615
all 2616
+ 459 1062
= 2618 8
+ 466 1066
= 2620 220
imp 2619 2621
imp 455 2622
all 2623
all 2624
spec 488 1023 511
spec 2625 54 2626
spec 2617 1769 2627
spec 2610 0 2628
mp 417 2629 516
+ 407 1022
= 2631 1768
+ 420 1032
= 2633 1774
+ 524 1097
= 2635 1821
imp 2634 2636
imp 521 2637
+ 439 1046
= 2639 8
+ 533 1105
= 2641 450
imp 2640 2642
imp 521 2643
all 2644
+ 458 1061
= 2646 8
+ 543 1114
= 2648 220
imp 2647 2649
imp 540 2650
all 2651
all 2652
spec 561 1022 584
spec 2653 54 2654
spec 2645 1768 2655
spec 2638 8 2656
mp 521 2657 589
+ 595 1142
= 2659 1848
imp 1391 2660
imp 417 2661
+ 604 1150
= 2663 450
imp 1397 2664
imp 417 2665
all 2666
+ 613 1159
= 2668 220
imp 1404 2669
imp 455 2670
all 2671
all 2672
spec 630 1021 631
spec 2673 54 2674
spec 2667 1021 2675
spec 2662 20 2676
mp 417 2677 516
mp 1389 2678 1442
mp 2632 2658 2679
mp 2604 2630 2680
= 2213 677
imp 1221 2682
imp 675 2683
= 2232 11
imp 1227 2685
imp 681 2686
all 2687
spec 693 278 694
spec 2688 409 2689
spec 2684 1024 2690
mp 673 2691 1012
mp 1217 2692 1562
subst 2588 2602 1770 2681 2693
mp 2587 2601 2694
subst 2586 1771 401 1881 2695
spec 200 2220 237
subst 2583 2584 401 2696 2697
mp 2561 2582 2698
mp 1738 2699 2102
subst 2275 1573 401 1737 2700
subst 2275 401 2266 2560 2701
mp 2272 2273 2702
intro 2703
mp 2231 2270 2704
= 2120 285
imp 2706 86
all 2707
imp 2708 86
+ 285 8
= 2240 2710
imp 2711 86
all 2712
imp 2713 86
imp 2208 2714
imp 2709 2715
= 2134 316
imp 2717 86
all 2718
imp 2719 86
= 2139 2113
imp 2721 86
all 2722
imp 2723 86
imp 95 2724
imp 2720 2725
all 2726
+ 210 258
+ 2728 0
= 2729 99
imp 2730 86
all 2731
imp 2732 86
+ 2728 20
+ 2734 0
= 2735 122
imp 2736 86
all 2737
imp 2738 86
imp 95 2739
imp 2733 2740
all 2741
all 2742
spec 131 278 237
spec 2743 45 2744
spec 2727 2265 2745
spec 2716 278 2746
+ 210 0
= 2748 8
imp 2749 86
all 2750
imp 2751 86
= 2120 21
imp 2753 86
all 2754
imp 2755 86
imp 2752 2756
imp 104 2757
= 2748 99
imp 2759 86
all 2760
imp 2761 86
+ 210 20
+ 2763 0
= 2764 122
imp 2765 86
all 2766
imp 2767 86
imp 95 2768
imp 2762 2769
all 2770
all 2771
spec 131 8 237
spec 2772 0 2773
spec 129 99 2774
spec 2758 20 2775
imp 190 108
spec 97 8 237
spec 2777 0 2778
refl 0
law 2780
subst 257 0 8 237 2781
mp 91 2779 2782
mp 95 2776 2783
= 99 20
imp 892 2752
spec 97 99 237
spec 2786 20 2787
refl 20
law 2789
subst 243 20 99 237 2790
mp 2785 2788 2791
mp 119 2784 2792
mp 290 2747 2793
mp 2203 2794 237
mp 2227 2705 2795
mp 2219 2221 2796
intro 2797
mp 2204 2212 2798
mp 290 2198 2799
intro 2800
intro 2801
gen 2802
gen 2803
gen 2804
gen 2805
spec 284 234 2806
spec 276 217 2807
spec 267 114 2808
spec 256 8 2809
mp 242 2810 237
mp 247 2811 237
intro 2812
= 249 215
refl 217
law 2815
subst 2814 0 99 237 2816
mp 247 2813 2817
intro 2818
mp 243 237 237
intro 2820
intro 2821
mp 245 237 2822
intro 2823
dne 2824
mp 243 2819 2825
intro 2826
mp 242 237 237
intro 2828
intro 2829
mp 245 237 2830
intro 2831
dne 2832
mp 242 2827 2833
intro 2834
= 8 210
= 0 20
imp 2837 86
imp 2836 2838
imp 2839 86
imp 231 2840
imp 241 246
imp 2842 86
imp 2841 2843
mp 2842 237 237
intro 2845
intro 2846
mp 2844 237 2847
intro 2848
dne 2849
mp 241 2850 237
mp 246 2835 2851
intro 2852
= 2748 1
imp 2854 86
all 2855
imp 2856 86
imp 2857 86
+ 209 0
= 2859 8
imp 2860 86
all 2861
imp 2862 86
imp 2863 86
= 10 209
imp 2865 86
all 2866
imp 2867 86
imp 2864 2868
spec 183 114 237
spec 2869 1 2870
= 11 1
imp 2872 86
all 2873
imp 2874 86
imp 2875 148
spec 176 0 237
spec 175 1 2877
= 199 8
imp 2879 86
all 2880
imp 2881 86
imp 2882 86
imp 2883 2875
spec 187 1 237
spec 2884 0 2885
s 1471
+ 2887 0
= 2888 1471
imp 2889 86
all 2890
imp 2891 86
spec 146 5 237
+ 8 54
+ 2894 0
= 2895 1471
imp 2896 86
all 2897
imp 2898 86
= 2888 2894
imp 2900 86
all 2901
imp 2902 86
s 963
+ 2904 0
+ 20 54
= 2905 2906
imp 2907 86
all 2908
imp 2909 86
+ 2906 0
= 2911 8
imp 2912 86
all 2913
imp 2914 86
= 2905 8
imp 2916 86
all 2917
imp 2918 86
imp 2915 2919
imp 2910 2920
s 653
+ 2922 0
= 2923 20
imp 2924 86
all 2925
imp 2926 86
= 2923 8
imp 2928 86
all 2929
imp 2930 86
imp 95 2931
imp 2927 2932
all 2933
+ 0 54
s 5
spec 112 2936 237
spec 2934 2935 2937
spec 2921 5 2938
+ 2936 1
= 2940 2935
spec 2901 1 237
+ 2887 1
= 2943 0
= 0 2894
= 2894 0
spec 2384 0 2396
mp 417 2947 516
mp 521 2948 589
= 54 1182
= 0 1183
+ 395 1
= 8 2952
+ 2952 0
= 2894 2954
imp 1244 2955
imp 2953 2956
= 2906 11
imp 1244 2958
imp 40 2959
all 2960
spec 196 54 897
spec 2961 1183 2962
spec 2957 1182 2963
= 0 2952
= 2952 0
= 2952 2
refl 1183
law 2968
subst 2967 58 0 952 2969
subst 2966 2 0 904 2970
subst 2965 1183 0 2971 2969
mp 2951 2964 2972
= 416 0
spec 2514 0 2534
mp 759 2975 810
mp 417 2976 516
= 1 637
+ 404 54
= 54 2979
+ 2979 0
= 416 2981
imp 1742 2982
imp 2980 2983
= 416 11
imp 1742 2985
imp 1226 2986
all 2987
spec 1238 1 1239
spec 2988 1182 2989
spec 2984 637 2990
spec 1247 54 1249
mp 1271 2992 1282
mp 2950 2991 2993
spec 2079 1 2080
mp 2092 2995 2098
mp 2978 2994 2996
subst 2974 2511 1182 2977 2997
spec 200 1 237
subst 1244 416 1182 2998 2999
mp 2950 2973 3000
subst 2946 2381 638 2949 3001
refl 2935
law 3003
subst 2945 2935 638 3002 3004
spec 1711 0 1731
mp 417 3006 516
mp 417 3007 516
= 2936 638
+ 395 54
= 2887 3010
+ 3010 0
= 2943 3012
imp 1742 3013
imp 3011 3014
= 2904 8
+ 2904 1
= 3017 11
imp 1742 3018
imp 3016 3019
all 3020
= 2922 8
+ 2922 20
= 3023 11
imp 190 3024
imp 3022 3025
all 3026
all 3027
spec 197 2936 237
spec 3028 1 3029
spec 3021 638 3030
spec 3015 637 3031
= 2887 0
+ 54 5
+ 54 1471
= 3035 0
spec 1187 0 1210
mp 521 3037 589
mp 417 3038 516
= 5 1183
= 1471 0
= 3035 2981
imp 3041 3042
imp 2980 3043
= 963 0
+ 54 963
= 3046 11
imp 3045 3047
imp 1226 3048
all 3049
spec 1238 5 1239
spec 3050 1182 3051
spec 3044 1183 3052
mp 2950 3053 2993
spec 1427 0 1439
mp 521 3055 589
mp 759 3056 810
+ 404 1
= 1 3058
+ 3058 0
= 1471 3060
imp 91 3061
imp 3059 3062
= 1 8
= 963 11
imp 190 3065
imp 3064 3066
all 3067
all 3068
spec 197 1 237
spec 3069 0 3070
spec 3068 637 3071
spec 3063 1183 3072
mp 2978 3073 2996
mp 2951 3074 2972
subst 3041 1424 1183 3057 3075
mp 3040 3054 3076
subst 3036 1184 638 3039 3077
spec 200 5 237
subst 3033 3034 638 3078 3079
mp 3009 3032 3080
mp 2978 3081 2996
subst 2944 1708 638 3008 3082
subst 2944 638 2935 3005 3083
mp 2941 2942 3084
intro 3085
mp 2903 2939 3086
= 28 1
imp 3088 86
all 3089
imp 3090 86
= 2911 1471
imp 3092 86
all 3093
imp 3094 86
imp 2882 3095
imp 3091 3096
= 100 1
imp 3098 86
all 3099
imp 3100 86
= 2170 1471
imp 3102 86
all 3103
imp 3104 86
imp 95 3105
imp 3101 3106
all 3107
spec 130 1 2179
spec 3108 54 3109
spec 3097 0 3110
mp 2875 3111 237
mp 2882 3112 237
mp 2899 3087 3113
mp 2892 2893 3114
intro 3115
mp 2883 2886 3116
mp 2875 2878 3117
= 10 1
imp 3119 86
all 3120
imp 3121 86
imp 3122 86
spec 187 0 237
spec 186 1 3124
= 199 1
imp 3126 86
all 3127
imp 3128 86
spec 146 1 237
= 199 9
imp 3131 86
all 3132
imp 3133 86
= 199 133
imp 3135 86
all 3136
imp 3137 86
imp 169 2882
imp 3138 3139
= 199 20
imp 3141 86
all 3142
imp 3143 86
imp 95 2882
imp 3144 3145
all 3146
spec 112 54 237
spec 3147 150 3148
spec 3140 1 3149
= 199 150
spec 3132 0 237
+ 54 8
= 3153 0
= 0 9
= 9 0
= 3153 2981
imp 91 3157
imp 2980 3158
spec 1238 0 1239
spec 1237 1182 3160
spec 3159 1183 3161
mp 2950 3162 2993
mp 2951 3163 2972
subst 3154 1184 638 3039 3164
spec 200 0 237
subst 3156 199 638 3165 3166
refl 150
law 3168
subst 3155 150 638 3167 3169
mp 2950 3162 3000
mp 2951 3171 2972
subst 3154 1184 638 3039 3172
subst 3154 638 150 3170 3173
mp 3151 3152 3174
intro 3175
mp 3134 3150 3176
mp 3122 3177 237
mp 3129 3130 3178
intro 3179
mp 3123 3125 3180
mp 89 3118 3181
intro 3182
gen 3183
spec 2876 114 3184
mp 2857 3185 237
mp 231 237 3186
intro 3187
mp 2858 2871 3188
mp 241 2853 3189
mp 236 237 3190
intro 3191
= 99 1
imp 3193 86
= 199 114
imp 3195 86
all 3196
imp 3197 86
= 2906 99
* 210 2906
= 3200 234
* 210 20
+ 3202 210
= 3200 3203
= 217 3202
= 20 209
+ 99 54
* 209 3207
= 3208 250
* 209 99
+ 3210 209
= 3208 3211
= 249 3210
+ 20 249
+ 0 250
= 3214 3215
imp 3213 3216
imp 3212 3217
imp 3209 3218
imp 3206 3219
imp 148 3220
= 8 258
+ 114 54
* 258 3223
= 3224 260
* 258 114
+ 3226 258
= 3224 3227
= 259 3226
+ 8 259
+ 0 260
= 3230 3231
imp 3229 3232
imp 3228 3233
imp 3225 3234
imp 3222 3235
imp 148 3236
all 3237
= 8 20
+ 210 54
* 268 3240
= 3241 269
* 268 210
+ 3243 20
= 3241 3244
* 268 99
= 3246 3243
+ 8 3246
+ 0 269
= 3248 3249
imp 3247 3250
imp 3245 3251
imp 3242 3252
imp 3239 3253
imp 148 3254
all 3255
all 3256
v n9
* 3258 258
= 99 3259
* 3258 209
+ 3261 20
= 99 3262
* 3258 114
= 3264 3261
+ 8 3264
+ 0 3259
= 3266 3267
imp 3265 3268
imp 3263 3269
imp 3260 3270
imp 3239 3271
imp 148 3272
all 3273
all 3274
all 3275
= 99 114
v n10
* 3278 258
+ 3279 20
= 99 3280
* 3278 210
= 3282 3279
+ 8 3282
+ 0 114
= 3284 3285
imp 3283 3286
imp 3281 3287
imp 3277 3288
imp 3239 3289
imp 148 3290
all 3291
all 3292
all 3293
all 3294
= 99 2763
v n11
* 3297 209
= 3298 210
+ 8 3298
= 3300 3285
imp 3299 3301
imp 3296 3302
imp 3277 3303
imp 3239 3304
imp 148 3305
all 3306
all 3307
all 3308
all 3309
all 3310
= 209 210
+ 8 209
= 3313 3285
imp 3312 3314
imp 3296 3315
imp 3277 3316
imp 3239 3317
imp 148 3318
all 3319
all 3320
all 3321
all 3322
all 3323
all 3324
+ 8 210
+ 3326 0
+ 20 258
= 3327 3328
imp 3329 86
all 3330
imp 3331 86
+ 3328 0
= 3333 3326
imp 3334 86
all 3335
imp 3336 86
+ 99 268
+ 3338 0
= 3339 8
imp 3340 86
all 3341
imp 3342 86
= 11 3338
imp 3344 86
all 3345
imp 3346 86
= 3328 0
imp 3347 3348
imp 3343 3349
spec 176 3313 237
spec 3350 3285 3351
s 3326
+ 3353 0
= 3354 3328
imp 3355 86
all 3356
imp 3357 86
imp 3358 86
+ 20 209
s 3360
+ 3361 0
= 3362 8
imp 3363 86
all 3364
imp 3365 86
imp 3366 86
= 11 3360
imp 3368 86
all 3369
imp 3370 86
imp 3367 3371
spec 187 3285 237
spec 3372 3313 3373
+ 316 114
+ 3375 209
+ 3376 3328
s 3377
+ 3378 0
= 3379 3377
imp 3380 86
all 3381
imp 3382 86
+ 285 99
+ 3384 210
+ 3385 3313
spec 146 3386 237
+ 209 99
+ 285 3388
+ 3389 258
+ 3390 3353
+ 3391 0
= 3392 3377
imp 3393 86
all 3394
imp 3395 86
= 3379 3391
imp 3397 86
all 3398
imp 3399 86
+ 369 210
+ 3401 258
+ 3402 3338
s 3403
+ 3404 0
+ 258 114
+ 316 3406
+ 3407 268
+ 3408 3361
= 3405 3409
imp 3410 86
all 3411
imp 3412 86
+ 3409 0
= 3414 8
imp 3415 86
all 3416
imp 3417 86
= 3405 8
imp 3419 86
all 3420
imp 3421 86
imp 3418 3422
imp 3413 3423
+ 2728 209
+ 3425 268
+ 114 3258
+ 3426 3427
s 3428
+ 3429 0
= 3430 20
imp 3431 86
all 3432
imp 3433 86
= 3430 8
imp 3435 86
all 3436
imp 3437 86
imp 95 3438
imp 3434 3439
all 3440
+ 278 2763
+ 3442 209
s 3285
+ 3443 3444
s 3386
spec 112 3446 237
spec 3441 3445 3447
spec 3424 3386 3448
+ 3446 0
= 3450 3445
spec 3398 0 237
+ 3378 8
= 3453 0
+ 397 1595
+ 396 3455
+ 395 3456
+ 58 3457
= 0 3391
= 3391 0
+ 418 1793
+ 397 3461
+ 396 3462
+ 395 3463
+ 51 3464
+ 422 1058
+ 405 3466
+ 202 3467
+ 404 3468
+ 58 3469
+ 3465 3470
+ 3464 3469
= 3472 3457
+ 460 1921
+ 437 3474
+ 422 3475
+ 397 3476
+ 396 3477
+ 441 1074
+ 418 3479
+ 405 3480
+ 202 3481
+ 3478 3482
+ 422 1609
+ 397 3484
+ 396 3485
= 3483 3486
+ 51 3478
+ 58 3482
+ 3488 3489
+ 58 3486
= 3490 3491
imp 3487 3492
imp 521 3493
* 54 268
+ 3495 1
+ 1606 3496
+ 456 3497
+ 441 3498
+ 422 3499
+ 397 3500
* 1 268
+ 3502 54
+ 474 3503
+ 460 3504
+ 437 3505
+ 418 3506
+ 405 3507
+ 3501 3508
= 3509 8
+ 51 3501
+ 58 3508
+ 3511 3512
= 3513 450
imp 3510 3514
imp 521 3515
all 3516
* 54 3258
+ 3518 1
+ 3495 3519
+ 474 3520
+ 460 3521
+ 441 3522
+ 422 3523
* 1 3258
+ 3525 54
+ 3502 3526
+ 1606 3527
+ 456 3528
+ 437 3529
+ 418 3530
+ 3524 3531
= 3532 8
+ 51 3524
+ 58 3531
+ 3534 3535
= 3536 220
imp 3533 3537
imp 540 3538
all 3539
all 3540
* 54 3278
+ 3542 1
+ 3518 3543
+ 3502 3544
+ 1606 3545
+ 460 3546
+ 441 3547
+ 3548 99
= 3549 8
+ 51 3548
+ 3551 554
= 3552 220
imp 3550 3553
imp 540 3554
all 3555
all 3556
all 3557
spec 570 3464 583
spec 3558 3469 3559
spec 3541 54 3560
spec 3517 3457 3561
spec 3494 0 3562
mp 521 3563 589
+ 3463 3468
= 3565 3456
+ 3477 3481
= 3567 3485
+ 58 3477
+ 51 3481
+ 3569 3570
+ 58 3485
= 3571 3572
imp 3568 3573
imp 417 3574
+ 3500 3507
= 3576 8
+ 58 3500
+ 51 3507
+ 3578 3579
= 3580 450
imp 3577 3581
imp 417 3582
all 3583
+ 3523 3530
= 3585 8
+ 58 3523
+ 51 3530
+ 3587 3588
= 3589 220
imp 3586 3590
imp 455 3591
all 3592
all 3593
+ 3547 99
= 3595 8
+ 58 3547
+ 3597 481
= 3598 220
imp 3596 3599
imp 455 3600
all 3601
all 3602
all 3603
spec 497 3463 510
spec 3604 3468 3605
spec 3594 54 3606
spec 3584 3456 3607
spec 3575 8 3608
mp 417 3609 516
+ 3462 3467
= 3611 3455
+ 3476 3480
= 3613 3484
+ 58 3476
+ 51 3480
+ 3615 3616
+ 58 3484
= 3617 3618
imp 3614 3619
imp 417 3620
+ 3499 3506
= 3622 8
+ 58 3499
+ 51 3506
+ 3624 3625
= 3626 450
imp 3623 3627
imp 417 3628
all 3629
+ 3522 3529
= 3631 8
+ 58 3522
+ 51 3529
+ 3633 3634
= 3635 220
imp 3632 3636
imp 455 3637
all 3638
all 3639
+ 3546 99
= 3641 8
+ 58 3546
+ 3643 481
= 3644 220
imp 3642 3645
imp 455 3646
all 3647
all 3648
all 3649
spec 497 3462 510
spec 3650 3467 3651
spec 3640 54 3652
spec 3630 3455 3653
spec 3621 20 3654
mp 417 3655 516
+ 3461 3466
= 3657 1595
+ 3475 3479
= 3659 1609
+ 58 3475
+ 51 3479
+ 3661 3662
= 3663 1612
imp 3660 3664
imp 417 3665
+ 3498 3505
= 3667 8
+ 58 3498
+ 51 3505
+ 3669 3670
= 3671 450
imp 3668 3672
imp 417 3673
all 3674
+ 3521 3528
= 3676 8
+ 58 3521
+ 51 3528
+ 3678 3679
= 3680 220
imp 3677 3681
imp 455 3682
all 3683
all 3684
+ 3545 99
= 3686 8
+ 58 3545
+ 3688 481
= 3689 220
imp 3687 3690
imp 455 3691
all 3692
all 3693
all 3694
spec 497 3461 510
spec 3695 3466 3696
spec 3685 54 3697
spec 3675 1595 3698
spec 3666 99 3699
mp 417 3700 516
+ 1793 1058
= 3702 1594
+ 3474 1074
= 3704 1608
+ 51 3474
+ 58 1074
+ 3706 3707
= 3708 1653
imp 3705 3709
imp 521 3710
+ 3497 3504
= 3712 8
+ 51 3497
+ 58 3504
+ 3714 3715
= 3716 450
imp 3713 3717
imp 521 3718
all 3719
+ 3520 3527
= 3721 8
+ 51 3520
+ 58 3527
+ 3723 3724
= 3725 220
imp 3722 3726
imp 540 3727
all 3728
all 3729
+ 3544 99
= 3731 8
+ 51 3544
+ 3733 554
= 3734 220
imp 3732 3735
imp 540 3736
all 3737
all 3738
all 3739
spec 570 1793 583
spec 3740 1058 3741
spec 3730 54 3742
spec 3720 1594 3743
spec 3711 114 3744
mp 521 3745 589
= 2367 461
+ 1921 1073
= 3748 1607
+ 58 1921
+ 3750 1168
= 3751 1694
imp 3749 3752
imp 417 3753
+ 3496 3503
= 3755 8
+ 58 3496
+ 51 3503
+ 3757 3758
= 3759 450
imp 3756 3760
imp 417 3761
all 3762
+ 3519 3526
= 3764 8
+ 58 3519
+ 51 3526
+ 3766 3767
= 3768 220
imp 3765 3769
imp 455 3770
all 3771
all 3772
+ 3543 99
= 3774 8
+ 58 3543
+ 3776 481
= 3777 220
imp 3775 3778
imp 455 3779
all 3780
all 3781
all 3782
spec 497 1060 510
spec 3783 1057 3784
spec 3773 54 3785
spec 3763 461 3786
spec 3754 210 3787
mp 417 3788 516
spec 2384 209 2396
mp 417 3790 516
mp 521 3791 589
mp 3747 3789 3792
mp 3703 3746 3793
mp 3658 3701 3794
mp 3612 3656 3795
mp 3566 3610 3796
mp 3473 3564 3797
= 3444 3470
= 3443 3465
+ 404 3478
= 3390 3801
= 3353 0
+ 3801 0
= 3391 3804
imp 3803 3805
imp 3802 3806
= 3408 8
= 3361 0
= 3409 11
imp 3809 3810
imp 3808 3811
all 3812
+ 268 210
+ 369 3814
+ 3815 3258
= 3816 8
+ 3816 20
= 3818 11
imp 190 3819
imp 3817 3820
all 3821
all 3822
spec 197 3443 237
spec 3823 3444 3824
spec 3813 3465 3825
spec 3807 3470 3826
= 3390 0
+ 397 459
+ 396 3829
+ 395 3830
+ 51 3831
+ 405 1317
+ 202 3833
+ 404 3834
+ 51 3835
+ 3832 3836
+ 3831 3835
= 3838 3464
+ 422 477
+ 397 3840
+ 396 3841
+ 437 1922
+ 418 3843
+ 405 3844
+ 202 3845
+ 3842 3846
= 3847 3478
+ 51 3842
+ 51 3846
+ 3849 3850
= 3851 3488
imp 3848 3852
imp 759 3853
+ 3502 1
+ 1606 3855
+ 456 3856
+ 441 3857
+ 422 3858
+ 397 3859
+ 474 3496
+ 456 3861
+ 437 3862
+ 418 3863
+ 405 3864
+ 3860 3865
= 3866 8
+ 51 3860
+ 51 3865
+ 3868 3869
= 3870 771
imp 3867 3871
imp 759 3872
all 3873
+ 3525 1
+ 3495 3875
+ 474 3876
+ 460 3877
+ 441 3878
+ 422 3879
+ 3502 3519
+ 474 3881
+ 456 3882
+ 437 3883
+ 418 3884
+ 3880 3885
= 3886 8
+ 51 3880
+ 51 3885
+ 3888 3889
= 3890 220
imp 3887 3891
imp 776 3892
all 3893
all 3894
* 1 3278
+ 3896 1
+ 3518 3897
+ 3502 3898
+ 1606 3899
+ 460 3900
+ 441 3901
+ 3902 99
= 3903 8
+ 51 3902
+ 3905 481
= 3906 220
imp 3904 3907
imp 776 3908
all 3909
all 3910
all 3911
spec 803 3831 804
spec 3912 3835 3913
spec 3895 1 3914
spec 3874 3464 3915
spec 3854 0 3916
mp 759 3917 810
+ 3830 3834
= 3919 3463
+ 3841 3845
= 3921 3477
+ 58 3841
+ 51 3845
+ 3923 3924
= 3925 3569
imp 3922 3926
imp 417 3927
+ 3859 3864
= 3929 8
+ 58 3859
+ 51 3864
+ 3931 3932
= 3933 450
imp 3930 3934
imp 417 3935
all 3936
+ 3879 3884
= 3938 8
+ 58 3879
+ 51 3884
+ 3940 3941
= 3942 220
imp 3939 3943
imp 455 3944
all 3945
all 3946
+ 3901 99
= 3948 8
+ 58 3901
+ 3950 481
= 3951 220
imp 3949 3952
imp 455 3953
all 3954
all 3955
all 3956
spec 497 3830 510
spec 3957 3834 3958
spec 3947 54 3959
spec 3937 3463 3960
spec 3928 8 3961
mp 417 3962 516
+ 3829 3833
= 3964 3462
+ 3840 3844
= 3966 3476
+ 58 3840
+ 51 3844
+ 3968 3969
= 3970 3615
imp 3967 3971
imp 417 3972
+ 3858 3863
= 3974 8
+ 58 3858
+ 51 3863
+ 3976 3977
= 3978 450
imp 3975 3979
imp 417 3980
all 3981
+ 3878 3883
= 3983 8
+ 58 3878
+ 51 3883
+ 3985 3986
= 3987 220
imp 3984 3988
imp 455 3989
all 3990
all 3991
+ 3900 99
= 3993 8
+ 58 3900
+ 3995 481
= 3996 220
imp 3994 3997
imp 455 3998
all 3999
all 4000
all 4001
spec 497 3829 510
spec 4002 3833 4003
spec 3992 54 4004
spec 3982 3462 4005
spec 3973 20 4006
mp 417 4007 516
+ 459 1317
= 4009 3461
+ 477 3843
= 4011 3475
+ 51 3843
+ 480 4013
= 4014 3661
imp 4012 4015
imp 417 4016
+ 3857 3862
= 4018 8
+ 58 3857
+ 51 3862
+ 4020 4021
= 4022 450
imp 4019 4023
imp 417 4024
all 4025
+ 3877 3882
= 4027 8
+ 58 3877
+ 51 3882
+ 4029 4030
= 4031 220
imp 4028 4032
imp 455 4033
all 4034
all 4035
+ 3899 99
= 4037 8
+ 58 3899
+ 4039 481
= 4040 220
imp 4038 4041
imp 455 4042
all 4043
all 4044
all 4045
spec 497 459 510
spec 4046 1317 4047
spec 4036 54 4048
spec 4026 3461 4049
spec 4017 99 4050
mp 417 4051 516
= 2646 1793
+ 476 1922
= 4054 3474
+ 51 1922
+ 553 4056
= 4057 3706
imp 4055 4058
imp 759 4059
+ 3856 3861
= 4061 8
+ 51 3856
+ 51 3861
+ 4063 4064
= 4065 771
imp 4062 4066
imp 759 4067
all 4068
+ 3876 3881
= 4070 8
+ 51 3876
+ 51 3881
+ 4072 4073
= 4074 220
imp 4071 4075
imp 776 4076
all 4077
all 4078
+ 3898 99
= 4080 8
+ 51 3898
+ 4082 481
= 4083 220
imp 4081 4084
imp 776 4085
all 4086
all 4087
all 4088
spec 803 458 804
spec 4089 1061 4090
spec 4079 1 4091
spec 4069 1793 4092
spec 4060 114 4093
mp 759 4094 810
= 1403 1060
+ 475 1921
= 4097 1921
+ 623 2004
= 4099 3750
imp 4098 4100
imp 417 4101
+ 3855 3496
= 4103 8
+ 58 3855
+ 51 3496
+ 4105 4106
= 4107 450
imp 4104 4108
imp 417 4109
all 4110
+ 3875 3519
= 4112 8
+ 58 3875
+ 51 3519
+ 4114 4115
= 4116 220
imp 4113 4117
imp 455 4118
all 4119
all 4120
+ 3897 99
= 4122 8
+ 58 3897
+ 4124 481
= 4125 220
imp 4123 4126
imp 455 4127
all 4128
all 4129
all 4130
spec 497 457 510
spec 4131 1060 4132
spec 4121 54 4133
spec 4111 1060 4134
spec 4102 210 4135
mp 417 4136 516
spec 1427 209 1439
mp 521 4138 589
mp 759 4139 810
mp 4096 4137 4140
mp 4053 4095 4141
mp 4010 4052 4142
mp 3965 4008 4143
mp 3920 3963 4144
mp 3839 3918 4145
= 209 3836
= 3442 3832
+ 404 3842
= 3389 4149
= 258 0
+ 4149 0
= 3390 4152
imp 4151 4153
imp 4150 4154
= 3407 8
= 268 0
= 3408 11
imp 4157 4158
imp 4156 4159
all 4160
= 3815 8
+ 3815 20
= 4163 11
imp 190 4164
imp 4162 4165
all 4166
all 4167
spec 197 3442 237
spec 4168 209 4169
spec 4161 3832 4170
spec 4155 3836 4171
= 3389 0
+ 397 727
+ 202 4174
+ 395 4175
+ 51 4176
+ 405 459
+ 396 4178
+ 404 4179
+ 51 4180
+ 4177 4181
+ 4176 4180
= 4183 3831
+ 422 739
+ 405 4185
+ 396 4186
+ 418 477
+ 397 4188
+ 202 4189
+ 4187 4190
= 4191 3842
+ 51 4187
+ 51 4190
+ 4193 4194
= 4195 3849
imp 4192 4196
imp 759 4197
+ 474 3855
+ 456 4199
+ 441 4200
+ 418 4201
+ 397 4202
+ 437 3857
+ 422 4204
+ 405 4205
+ 4203 4206
= 4207 8
+ 51 4203
+ 51 4206
+ 4209 4210
= 4211 771
imp 4208 4212
imp 759 4213
all 4214
+ 3502 3875
+ 474 4216
+ 460 4217
+ 437 4218
+ 422 4219
+ 456 3877
+ 441 4221
+ 418 4222
+ 4220 4223
= 4224 8
+ 51 4220
+ 51 4223
+ 4226 4227
= 4228 220
imp 4225 4229
imp 776 4230
all 4231
all 4232
+ 3525 3897
+ 3502 4234
+ 1606 4235
+ 456 4236
+ 441 4237
+ 4238 99
= 4239 8
+ 51 4238
+ 4241 481
= 4242 220
imp 4240 4243
imp 776 4244
all 4245
all 4246
all 4247
spec 803 4176 804
spec 4248 4180 4249
spec 4233 1 4250
spec 4215 3831 4251
spec 4198 0 4252
mp 759 4253 810
+ 4175 4179
= 4255 3830
+ 4186 4189
= 4257 3841
+ 58 4186
+ 51 4189
+ 4259 4260
= 4261 3923
imp 4258 4262
imp 417 4263
+ 4202 4205
= 4265 8
+ 58 4202
+ 51 4205
+ 4267 4268
= 4269 450
imp 4266 4270
imp 417 4271
all 4272
+ 4219 4222
= 4274 8
+ 58 4219
+ 51 4222
+ 4276 4277
= 4278 220
imp 4275 4279
imp 455 4280
all 4281
all 4282
+ 4237 99
= 4284 8
+ 58 4237
+ 4286 481
= 4287 220
imp 4285 4288
imp 455 4289
all 4290
all 4291
all 4292
spec 497 4175 510
spec 4293 4179 4294
spec 4283 54 4295
spec 4273 3830 4296
spec 4264 8 4297
mp 417 4298 516
+ 4174 4178
= 4300 3829
+ 4185 4188
= 4302 3840
+ 51 4185
+ 58 4188
+ 4304 4305
= 4306 3968
imp 4303 4307
imp 521 4308
+ 4201 4204
= 4310 8
+ 51 4201
+ 58 4204
+ 4312 4313
= 4314 450
imp 4311 4315
imp 521 4316
all 4317
+ 4218 4221
= 4319 8
+ 51 4218
+ 58 4221
+ 4321 4322
= 4323 220
imp 4320 4324
imp 540 4325
all 4326
all 4327
+ 4236 99
= 4329 8
+ 51 4236
+ 4331 554
= 4332 220
imp 4330 4333
imp 540 4334
all 4335
all 4336
all 4337
spec 570 4174 583
spec 4338 4178 4339
spec 4328 54 4340
spec 4318 3829 4341
spec 4309 20 4342
mp 521 4343 589
= 728 459
+ 739 477
= 4346 477
+ 51 477
+ 742 4348
= 4349 480
imp 4347 4350
imp 417 4351
+ 4200 3857
= 4353 8
+ 58 4200
+ 51 3857
+ 4355 4356
= 4357 450
imp 4354 4358
imp 417 4359
all 4360
+ 4217 3877
= 4362 8
+ 58 4217
+ 51 3877
+ 4364 4365
= 4366 220
imp 4363 4367
imp 455 4368
all 4369
all 4370
+ 4235 99
= 4372 8
+ 58 4235
+ 4374 481
= 4375 220
imp 4373 4376
imp 455 4377
all 4378
all 4379
all 4380
spec 497 727 510
spec 4381 459 4382
spec 4371 54 4383
spec 4361 459 4384
spec 4352 99 4385
mp 417 4386 516
= 777 458
+ 738 476
= 4389 476
+ 788 553
= 4391 553
imp 4390 4392
imp 759 4393
+ 4199 3856
= 4395 8
+ 51 4199
+ 4397 4063
= 4398 771
imp 4396 4399
imp 759 4400
all 4401
+ 4216 3876
= 4403 8
+ 51 4216
+ 4405 4072
= 4406 220
imp 4404 4407
imp 776 4408
all 4409
all 4410
+ 4234 99
= 4412 8
+ 51 4234
+ 4414 481
= 4415 220
imp 4413 4416
imp 776 4417
all 4418
all 4419
all 4420
spec 803 726 804
spec 4421 458 4422
spec 4411 1 4423
spec 4402 458 4424
spec 4394 114 4425
mp 759 4426 810
= 829 457
+ 475 475
= 4429 475
+ 838 623
= 4431 623
imp 4430 4432
imp 521 4433
+ 3855 3855
= 4435 8
+ 51 3855
+ 4437 4105
= 4438 450
imp 4436 4439
imp 521 4440
all 4441
+ 3875 3875
= 4443 8
+ 51 3875
+ 4445 4114
= 4446 220
imp 4444 4447
imp 540 4448
all 4449
all 4450
+ 51 3897
+ 4452 554
= 4453 220
imp 4123 4454
imp 540 4455
all 4456
all 4457
all 4458
spec 570 457 583
spec 4459 457 4460
spec 4451 54 4461
spec 4442 457 4462
spec 4434 210 4463
mp 521 4464 589
spec 855 209 876
mp 759 4466 810
mp 759 4467 810
mp 4428 4465 4468
mp 4388 4427 4469
mp 4345 4387 4470
mp 4301 4344 4471
mp 4256 4299 4472
mp 4184 4254 4473
= 2763 4181
= 278 4177
+ 404 4187
= 285 4477
= 3388 0
+ 4477 0
= 3389 4480
imp 4479 4481
imp 4478 4482
= 3406 0
= 3407 11
imp 4484 4485
imp 687 4486
all 4487
spec 2064 2763 2065
spec 4488 4177 4489
spec 4483 4181 4490
+ 405 727
+ 202 4492
+ 395 4493
+ 51 4494
+ 404 4175
+ 51 4496
+ 4495 4497
+ 4494 4496
= 4499 4176
+ 418 739
+ 405 4501
+ 396 4502
+ 202 4186
+ 4503 4504
= 4505 4187
+ 51 4503
+ 51 4504
+ 4507 4508
= 4509 4193
imp 4506 4510
imp 759 4511
+ 437 4200
+ 418 4513
+ 397 4514
+ 405 4202
+ 4515 4516
= 4517 8
+ 51 4515
+ 51 4516
+ 4519 4520
= 4521 771
imp 4518 4522
imp 759 4523
all 4524
+ 456 4217
+ 437 4526
+ 422 4527
+ 418 4219
+ 4528 4529
= 4530 8
+ 51 4528
+ 51 4529
+ 4532 4533
= 4534 220
imp 4531 4535
imp 776 4536
all 4537
all 4538
+ 474 4235
+ 456 4540
+ 441 4541
+ 4542 99
= 4543 8
+ 51 4542
+ 4545 481
= 4546 220
imp 4544 4547
imp 776 4548
all 4549
all 4550
all 4551
spec 803 4494 804
spec 4552 4496 4553
spec 4539 1 4554
spec 4525 4176 4555
spec 4512 0 4556
mp 759 4557 810
+ 4493 4175
= 4559 4175
+ 4502 4186
= 4561 4186
+ 58 4502
+ 51 4186
+ 4563 4564
= 4565 4259
imp 4562 4566
imp 417 4567
+ 4514 4202
= 4569 8
+ 58 4514
+ 51 4202
+ 4571 4572
= 4573 450
imp 4570 4574
imp 417 4575
all 4576
+ 4527 4219
= 4578 8
+ 58 4527
+ 51 4219
+ 4580 4581
= 4582 220
imp 4579 4583
imp 455 4584
all 4585
all 4586
+ 4541 99
= 4588 8
+ 58 4541
+ 4590 481
= 4591 220
imp 4589 4592
imp 455 4593
all 4594
all 4595
all 4596
spec 497 4493 510
spec 4597 4175 4598
spec 4587 54 4599
spec 4577 4175 4600
spec 4568 8 4601
mp 417 4602 516
+ 4492 4174
= 4604 4174
+ 4501 4185
= 4606 4185
+ 51 4501
+ 4608 4304
= 4609 4304
imp 4607 4610
imp 759 4611
+ 4513 4201
= 4613 8
+ 51 4513
+ 4615 4312
= 4616 771
imp 4614 4617
imp 759 4618
all 4619
+ 4526 4218
= 4621 8
+ 51 4526
+ 4623 4321
= 4624 220
imp 4622 4625
imp 776 4626
all 4627
all 4628
+ 4540 99
= 4630 8
+ 51 4540
+ 4632 481
= 4633 220
imp 4631 4634
imp 776 4635
all 4636
all 4637
all 4638
spec 803 4492 804
spec 4639 4174 4640
spec 4629 1 4641
spec 4620 4174 4642
spec 4612 20 4643
mp 759 4644 810
+ 727 727
= 4646 727
+ 739 739
= 4648 739
+ 51 739
+ 4650 742
= 4651 742
imp 4649 4652
imp 521 4653
+ 4200 4200
= 4655 8
+ 51 4200
+ 4657 4355
= 4658 450
imp 4656 4659
imp 521 4660
all 4661
+ 4217 4217
= 4663 8
+ 51 4217
+ 4665 4364
= 4666 220
imp 4664 4667
imp 540 4668
all 4669
all 4670
+ 51 4235
+ 4672 554
= 4673 220
imp 4373 4674
imp 540 4675
all 4676
all 4677
all 4678
spec 570 727 583
spec 4679 727 4680
spec 4671 54 4681
spec 4662 727 4682
spec 4654 99 4683
mp 521 4684 589
+ 726 726
= 4686 726
+ 738 738
= 4688 738
+ 788 788
= 4690 788
imp 4689 4691
imp 759 4692
+ 4199 4199
= 4694 8
+ 4397 4397
= 4696 771
imp 4695 4697
imp 759 4698
all 4699
+ 4216 4216
= 4701 8
+ 4405 4405
= 4703 220
imp 4702 4704
imp 776 4705
all 4706
all 4707
spec 4421 726 4422
spec 4708 1 4709
spec 4700 726 4710
spec 4693 114 4711
mp 759 4712 810
+ 838 838
= 4714 838
imp 4430 4715
imp 759 4716
+ 4437 4437
= 4718 771
imp 4436 4719
imp 759 4720
all 4721
+ 4445 4445
= 4723 220
imp 4444 4724
imp 776 4725
all 4726
all 4727
+ 4452 481
= 4729 220
imp 4123 4730
imp 776 4731
all 4732
all 4733
all 4734
spec 803 457 804
spec 4735 457 4736
spec 4728 1 4737
spec 4722 457 4738
spec 4717 210 4739
mp 759 4740 810
mp 4428 4741 4468
mp 4687 4713 4742
mp 4647 4685 4743
mp 4605 4645 4744
mp 4560 4603 4745
mp 4500 4558 4746
= 99 4497
= 8 4495
+ 404 4503
= 20 4750
+ 4750 0
= 285 4752
imp 892 4753
imp 4751 4754
spec 1458 4495 1466
spec 4755 4497 4756
= 0 4750
= 4750 0
+ 1 4494
+ 1 4503
= 4761 5
= 4503 0
+ 8 4493
+ 20 4502
= 4765 28
= 4502 0
+ 1 4492
+ 1 4501
= 4769 5
= 4501 0
+ 1 727
+ 1 739
= 4773 5
= 739 0
+ 1 726
+ 1 738
= 4777 5
= 738 0
+ 1 457
+ 1 475
= 4781 5
= 475 0
= 475 2
spec 52 209 237
refl 457
law 4786
subst 4784 456 1 4785 4787
subst 4783 758 1 910 4788
refl 4780
law 4790
subst 4782 457 1 4789 4791
+ 0 475
= 738 4793
spec 52 210 237
refl 726
law 4796
subst 4794 437 1 4795 4797
subst 4779 4780 758 4792 4798
subst 4779 758 1 910 4799
refl 4776
law 4801
subst 4778 726 1 4800 4802
+ 0 738
= 739 4804
spec 52 114 237
refl 727
law 4807
subst 4805 418 1 4806 4808
subst 4775 4776 758 4803 4809
subst 4775 758 1 910 4810
refl 4772
law 4812
subst 4774 727 1 4811 4813
+ 0 739
= 4501 4815
refl 4492
law 4817
subst 4816 405 1 920 4818
subst 4771 4772 758 4814 4819
subst 4771 758 1 910 4820
refl 4768
law 4822
subst 4770 4492 1 4821 4823
+ 0 4501
= 4502 4825
refl 4493
law 4827
subst 4826 202 1 930 4828
subst 4767 4768 758 4824 4829
subst 4767 758 1 910 4830
refl 4764
law 4832
subst 4766 4493 1 4831 4833
+ 0 4502
= 4503 4835
refl 4494
law 4837
subst 4836 395 8 1487 4838
subst 4763 4764 1477 4834 4839
subst 4763 1477 8 1479 4840
refl 4760
law 4842
subst 4762 4494 8 4841 4843
+ 0 4503
= 4750 4845
refl 4495
law 4847
subst 4846 51 1 1004 4848
subst 4759 4760 1471 4844 4849
subst 4759 1471 8 1472 4850
subst 4758 4495 8 4851 4848
mp 4749 4757 4852
+ 404 4504
= 0 4854
= 4854 0
+ 1 4496
+ 1 4504
= 4858 5
= 4504 0
+ 1 4175
+ 1 4186
= 4862 5
= 4186 0
+ 1 4174
+ 1 4185
= 4866 5
= 4185 0
+ 99 727
+ 114 739
= 4870 115
refl 4869
law 4872
subst 4871 727 1 4811 4873
= 4185 4815
refl 4174
law 4876
subst 4875 397 99 1525 4877
subst 4868 4869 1521 4874 4878
subst 4868 1521 99 1523 4879
refl 4865
law 4881
subst 4867 4174 99 4880 4882
+ 0 4185
= 4186 4884
refl 4175
law 4886
subst 4885 202 1 930 4887
subst 4864 4865 653 4883 4888
subst 4864 653 99 1508 4889
refl 4861
law 4891
subst 4863 4175 99 4890 4892
+ 0 4186
= 4504 4894
refl 4496
law 4896
subst 4895 404 1 941 4897
subst 4860 4861 653 4893 4898
subst 4860 653 99 1508 4899
refl 4857
law 4901
subst 4859 4496 99 4900 4902
+ 0 4504
= 4854 4904
refl 4497
law 4906
subst 4905 51 1 1004 4907
subst 4856 4857 653 4903 4908
subst 4856 653 99 1508 4909
subst 4855 4497 99 4910 4907
mp 4748 4853 4911
subst 1221 4498 4177 4747 4912
mp 4476 4491 4913
+ 202 4178
+ 404 4915
+ 51 4916
+ 396 4492
+ 404 4918
+ 51 4919
+ 4917 4920
+ 4916 4919
= 4922 4180
+ 405 4188
+ 202 4924
+ 397 4501
+ 202 4926
+ 4925 4927
= 4928 4190
+ 51 4925
+ 51 4927
+ 4930 4931
= 4932 4194
imp 4929 4933
imp 759 4934
+ 418 4204
+ 405 4936
+ 422 4513
+ 405 4938
+ 4937 4939
= 4940 8
+ 51 4937
+ 51 4939
+ 4942 4943
= 4944 771
imp 4941 4945
imp 759 4946
all 4947
+ 437 4221
+ 418 4949
+ 441 4526
+ 418 4951
+ 4950 4952
= 4953 8
+ 51 4950
+ 51 4952
+ 4955 4956
= 4957 220
imp 4954 4958
imp 776 4959
all 4960
all 4961
+ 474 3899
+ 456 4963
+ 437 4964
+ 4965 99
= 4966 8
+ 51 4965
+ 4968 481
= 4969 220
imp 4967 4970
imp 776 4971
all 4972
all 4973
all 4974
spec 803 4916 804
spec 4975 4919 4976
spec 4962 1 4977
spec 4948 4180 4978
spec 4935 0 4979
mp 759 4980 810
+ 4915 4918
= 4982 4179
+ 4924 4926
= 4984 4189
+ 51 4924
+ 51 4926
+ 4986 4987
= 4988 4260
imp 4985 4989
imp 759 4990
+ 4936 4938
= 4992 8
+ 51 4936
+ 51 4938
+ 4994 4995
= 4996 771
imp 4993 4997
imp 759 4998
all 4999
+ 4949 4951
= 5001 8
+ 51 4949
+ 51 4951
+ 5003 5004
= 5005 220
imp 5002 5006
imp 776 5007
all 5008
all 5009
+ 4964 99
= 5011 8
+ 51 4964
+ 5013 481
= 5014 220
imp 5012 5015
imp 776 5016
all 5017
all 5018
all 5019
spec 803 4915 804
spec 5020 4918 5021
spec 5010 1 5022
spec 5000 4179 5023
spec 4991 8 5024
mp 759 5025 810
+ 4178 4492
= 5027 4178
+ 4188 4501
= 5029 4188
+ 51 4188
+ 58 4501
+ 5031 5032
= 5033 4305
imp 5030 5034
imp 521 5035
+ 4204 4513
= 5037 8
+ 51 4204
+ 58 4513
+ 5039 5040
= 5041 450
imp 5038 5042
imp 521 5043
all 5044
+ 4221 4526
= 5046 8
+ 51 4221
+ 58 4526
+ 5048 5049
= 5050 220
imp 5047 5051
imp 540 5052
all 5053
all 5054
+ 4963 99
= 5056 8
+ 51 4963
+ 5058 554
= 5059 220
imp 5057 5060
imp 540 5061
all 5062
all 5063
all 5064
spec 570 4178 583
spec 5065 4492 5066
spec 5055 54 5067
spec 5045 4178 5068
spec 5036 20 5069
mp 521 5070 589
+ 459 727
= 5072 459
+ 477 739
= 5074 477
+ 4348 4650
= 5076 4348
imp 5075 5077
imp 759 5078
+ 3857 4200
= 5080 8
+ 4356 4657
= 5082 771
imp 5081 5083
imp 759 5084
all 5085
+ 3877 4217
= 5087 8
+ 4365 4665
= 5089 220
imp 5088 5090
imp 776 5091
all 5092
all 5093
+ 51 3899
+ 5095 481
= 5096 220
imp 4038 5097
imp 776 5098
all 5099
all 5100
all 5101
spec 803 459 804
spec 5102 727 5103
spec 5094 1 5104
spec 5086 459 5105
spec 5079 99 5106
mp 759 5107 810
+ 458 726
= 5109 458
+ 476 738
= 5111 476
+ 553 788
= 5113 553
imp 5112 5114
imp 759 5115
+ 3856 4199
= 5117 8
+ 4063 4397
= 5119 771
imp 5118 5120
imp 759 5121
all 5122
+ 3876 4216
= 5124 8
+ 4072 4405
= 5126 220
imp 5125 5127
imp 776 5128
all 5129
all 5130
spec 4089 726 4090
spec 5131 1 5132
spec 5123 458 5133
spec 5116 114 5134
mp 759 5135 810
+ 623 838
= 5137 623
imp 4430 5138
imp 417 5139
+ 4105 4437
= 5141 450
imp 4436 5142
imp 417 5143
all 5144
+ 4114 4445
= 5146 220
imp 4444 5147
imp 455 5148
all 5149
all 5150
spec 4131 457 4132
spec 5151 54 5152
spec 5145 457 5153
spec 5140 210 5154
mp 417 5155 516
mp 4428 5156 4468
mp 5110 5136 5157
mp 5073 5108 5158
mp 5028 5071 5159
mp 4983 5026 5160
mp 4923 4981 5161
= 20 4920
= 210 4917
+ 404 4925
= 209 5165
+ 5165 0
= 3388 5167
imp 887 5168
imp 5166 5169
= 258 8
= 3406 11
imp 892 5172
imp 5171 5173
all 5174
= 268 8
+ 268 20
= 5177 11
imp 190 5178
imp 5176 5179
all 5180
all 5181
spec 197 210 237
spec 5182 20 5183
spec 5175 4917 5184
spec 5170 4920 5185
= 0 5165
= 5165 0
spec 6 210 237
+ 1 4916
+ 1 4925
= 5191 5
= 4925 0
+ 1 4915
+ 1 4924
= 5195 5
= 4924 0
+ 1 4178
+ 1 4188
= 5199 5
= 4188 0
+ 1 459
+ 1 477
= 5203 5
= 477 0
+ 1 458
+ 1 476
= 5207 5
= 476 0
+ 210 1
add0 210
law 5211
+ 210 457
+ 209 475
= 5214 2859
refl 5213
law 5216
subst 5215 457 1 4789 5217
= 476 4793
spec 59 210 237
refl 458
law 5221
subst 5219 441 210 5220 5222
subst 5209 5213 5210 5218 5223
subst 5209 5210 210 5212 5224
refl 5206
law 5226
subst 5208 458 210 5225 5227
+ 0 476
= 477 5229
refl 459
law 5231
subst 5230 418 1 4806 5232
subst 5205 5206 571 5228 5233
subst 5205 571 210 5189 5234
refl 5202
law 5236
subst 5204 459 210 5235 5237
+ 0 477
= 4188 5239
refl 4178
law 5241
subst 5240 405 1 920 5242
subst 5201 5202 571 5238 5243
subst 5201 571 210 5189 5244
refl 5198
law 5246
subst 5200 4178 210 5245 5247
+ 0 4188
= 4924 5249
refl 4915
law 5251
subst 5250 202 1 930 5252
subst 5197 5198 571 5248 5253
subst 5197 571 210 5189 5254
refl 5194
law 5256
subst 5196 4915 210 5255 5257
+ 0 4924
= 4925 5259
refl 4916
law 5261
subst 5260 404 1 941 5262
subst 5193 5194 571 5258 5263
subst 5193 571 210 5189 5264
refl 5190
law 5266
subst 5192 4916 210 5265 5267
+ 0 4925
= 5165 5269
refl 4917
law 5271
subst 5270 51 1 1004 5272
subst 5188 5190 571 5268 5273
subst 5188 571 210 5189 5274
subst 5187 4917 210 5275 5272
mp 5164 5186 5276
+ 404 4927
= 0 5278
= 5278 0
+ 1 4919
+ 1 4927
= 5282 5
= 4927 0
+ 1 4918
+ 1 4926
= 5286 5
= 4926 0
+ 20 4492
+ 99 4501
= 5290 100
refl 5289
law 5292
subst 5291 4492 1 4821 5293
= 4926 4825
refl 4918
law 5296
subst 5295 396 20 983 5297
subst 5288 5289 973 5294 5298
subst 5288 973 20 975 5299
refl 5285
law 5301
subst 5287 4918 20 5300 5302
+ 0 4926
= 4927 5304
refl 4919
law 5306
subst 5305 404 1 941 5307
subst 5284 5285 963 5303 5308
subst 5284 963 20 964 5309
refl 5281
law 5311
subst 5283 4919 20 5310 5312
+ 0 4927
= 5278 5314
refl 4920
law 5316
subst 5315 51 1 1004 5317
subst 5280 5281 963 5313 5318
subst 5280 963 20 964 5319
subst 5279 4920 20 5320 5317
mp 5163 5277 5321
subst 4479 4921 4181 5162 5322
mp 4475 4914 5323
subst 4173 4182 3832 4474 5324
mp 4148 4172 5325
+ 404 3846
= 0 5327
= 5327 0
+ 1 209
spec 6 209 237
+ 1 3835
+ 1 3846
= 5333 5
= 3846 0
+ 1 3834
+ 1 3845
= 5337 5
= 3845 0
+ 1 3833
+ 1 3844
= 5341 5
= 3844 0
+ 1 1317
+ 1 3843
= 5345 5
= 3843 0
+ 1 1061
+ 1 1922
= 5349 5
= 1922 0
+ 1 1060
+ 1 1921
= 5353 5
= 1921 0
+ 209 1
add0 209
law 5357
= 1921 2
spec 59 209 237
refl 1060
law 5361
subst 5359 460 209 5360 5362
subst 5355 5356 209 5358 5363
refl 5352
law 5365
subst 5354 1060 209 5364 5366
+ 0 1921
= 1922 5368
refl 1061
law 5370
subst 5369 437 1 4795 5371
subst 5351 5352 5330 5367 5372
subst 5351 5330 209 5331 5373
refl 5348
law 5375
subst 5350 1061 209 5374 5376
+ 0 1922
= 3843 5378
refl 1317
law 5380
subst 5379 418 1 4806 5381
subst 5347 5348 5330 5377 5382
subst 5347 5330 209 5331 5383
refl 5344
law 5385
subst 5346 1317 209 5384 5386
+ 0 3843
= 3844 5388
refl 3833
law 5390
subst 5389 405 1 920 5391
subst 5343 5344 5330 5387 5392
subst 5343 5330 209 5331 5393
refl 5340
law 5395
subst 5342 3833 209 5394 5396
+ 0 3844
= 3845 5398
refl 3834
law 5400
subst 5399 202 1 930 5401
subst 5339 5340 5330 5397 5402
subst 5339 5330 209 5331 5403
refl 5336
law 5405
subst 5338 3834 209 5404 5406
+ 0 3845
= 3846 5408
refl 3835
law 5410
subst 5409 404 1 941 5411
subst 5335 5336 5330 5407 5412
subst 5335 5330 209 5331 5413
refl 5332
law 5415
subst 5334 3835 209 5414 5416
+ 0 3846
= 5327 5418
refl 3836
law 5420
subst 5419 51 1 1004 5421
subst 5329 5332 5330 5417 5422
subst 5329 5330 209 5331 5423
subst 5328 3836 209 5424 5421
mp 4147 5326 5425
subst 3828 3837 3465 4146 5426
mp 3800 3827 5427
+ 54 3285
+ 54 3326
= 5430 0
+ 405 1059
+ 202 5432
+ 404 5433
+ 51 5434
+ 405 1316
+ 202 5436
+ 404 5437
+ 58 5438
+ 5435 5439
+ 5434 5438
= 5441 3469
+ 418 1075
+ 405 5443
+ 202 5444
+ 418 1328
+ 405 5446
+ 202 5447
+ 5445 5448
= 5449 3482
+ 51 5445
+ 58 5448
+ 5451 5452
= 5453 3489
imp 5450 5454
imp 521 5455
+ 456 3504
+ 437 5457
+ 418 5458
+ 405 5459
+ 460 4199
+ 437 5461
+ 418 5462
+ 405 5463
+ 5460 5464
= 5465 8
+ 51 5460
+ 58 5464
+ 5467 5468
= 5469 450
imp 5466 5470
imp 521 5471
all 5472
+ 474 3527
+ 456 5474
+ 437 5475
+ 418 5476
+ 1606 4216
+ 456 5478
+ 437 5479
+ 418 5480
+ 5477 5481
= 5482 8
+ 51 5477
+ 58 5481
+ 5484 5485
= 5486 220
imp 5483 5487
imp 540 5488
all 5489
all 5490
+ 3896 54
+ 3525 5492
+ 3502 5493
+ 474 5494
+ 456 5495
+ 437 5496
+ 5497 99
= 5498 8
+ 51 5497
+ 5500 554
= 5501 220
imp 5499 5502
imp 540 5503
all 5504
all 5505
all 5506
spec 570 5434 583
spec 5507 5438 5508
spec 5491 54 5509
spec 5473 3469 5510
spec 5456 0 5511
mp 521 5512 589
+ 5433 5437
= 5514 3468
+ 5444 5447
= 5516 3481
+ 51 5444
+ 51 5447
+ 5518 5519
= 5520 3570
imp 5517 5521
imp 759 5522
+ 5459 5463
= 5524 8
+ 51 5459
+ 51 5463
+ 5526 5527
= 5528 771
imp 5525 5529
imp 759 5530
all 5531
+ 5476 5480
= 5533 8
+ 51 5476
+ 51 5480
+ 5535 5536
= 5537 220
imp 5534 5538
imp 776 5539
all 5540
all 5541
+ 5496 99
= 5543 8
+ 51 5496
+ 5545 481
= 5546 220
imp 5544 5547
imp 776 5548
all 5549
all 5550
all 5551
spec 803 5433 804
spec 5552 5437 5553
spec 5542 1 5554
spec 5532 3468 5555
spec 5523 8 5556
mp 759 5557 810
+ 5432 5436
= 5559 3467
+ 5443 5446
= 5561 3480
+ 51 5443
+ 51 5446
+ 5563 5564
= 5565 3616
imp 5562 5566
imp 759 5567
+ 5458 5462
= 5569 8
+ 51 5458
+ 51 5462
+ 5571 5572
= 5573 771
imp 5570 5574
imp 759 5575
all 5576
+ 5475 5479
= 5578 8
+ 51 5475
+ 51 5479
+ 5580 5581
= 5582 220
imp 5579 5583
imp 776 5584
all 5585
all 5586
+ 5495 99
= 5588 8
+ 51 5495
+ 5590 481
= 5591 220
imp 5589 5592
imp 776 5593
all 5594
all 5595
all 5596
spec 803 5432 804
spec 5597 5436 5598
spec 5587 1 5599
spec 5577 3467 5600
spec 5568 20 5601
mp 759 5602 810
+ 1059 1316
= 5604 3466
+ 1075 1328
= 5606 3479
+ 1078 1331
= 5608 3662
imp 5607 5609
imp 759 5610
+ 5457 5461
= 5612 8
+ 51 5457
+ 51 5461
+ 5614 5615
= 5616 771
imp 5613 5617
imp 759 5618
all 5619
+ 5474 5478
= 5621 8
+ 51 5474
+ 51 5478
+ 5623 5624
= 5625 220
imp 5622 5626
imp 776 5627
all 5628
all 5629
+ 5494 99
= 5631 8
+ 51 5494
+ 5633 481
= 5634 220
imp 5632 5635
imp 776 5636
all 5637
all 5638
all 5639
spec 803 1059 804
spec 5640 1316 5641
spec 5630 1 5642
spec 5620 3466 5643
spec 5611 99 5644
mp 759 5645 810
+ 1058 726
= 5647 1058
+ 1074 738
= 5649 1074
+ 1123 1374
= 5651 3707
imp 5650 5652
imp 521 5653
+ 3504 4199
= 5655 8
+ 51 3504
+ 58 4199
+ 5657 5658
= 5659 450
imp 5656 5660
imp 521 5661
all 5662
+ 3527 4216
= 5664 8
+ 51 3527
+ 58 4216
+ 5666 5667
= 5668 220
imp 5665 5669
imp 540 5670
all 5671
all 5672
+ 5493 99
= 5674 8
+ 51 5493
+ 5676 554
= 5677 220
imp 5675 5678
imp 540 5679
all 5680
all 5681
all 5682
spec 570 1058 583
spec 5683 726 5684
spec 5673 54 5685
spec 5663 1058 5686
spec 5654 114 5687
mp 521 5688 589
= 2498 1057
+ 1073 475
= 5691 1073
+ 1168 838
= 5693 1168
imp 5692 5694
imp 759 5695
+ 3503 3855
= 5697 8
+ 3758 4437
= 5699 771
imp 5698 5700
imp 759 5701
all 5702
+ 3526 3875
= 5704 8
+ 3767 4445
= 5706 220
imp 5705 5707
imp 776 5708
all 5709
all 5710
+ 5492 99
= 5712 8
+ 51 5492
+ 5714 481
= 5715 220
imp 5713 5716
imp 776 5717
all 5718
all 5719
all 5720
spec 803 1057 804
spec 5721 457 5722
spec 5711 1 5723
spec 5703 1057 5724
spec 5696 210 5725
mp 759 5726 810
spec 2514 209 2534
mp 759 5728 810
mp 417 5729 516
mp 5690 5727 5730
mp 5648 5689 5731
mp 5605 5646 5732
mp 5560 5603 5733
mp 5515 5558 5734
mp 5442 5513 5735
= 3285 5439
= 54 5435
+ 404 5445
= 54 5739
= 3326 0
+ 5739 0
= 5430 5742
imp 5741 5743
imp 5740 5744
= 3360 0
+ 54 3360
= 5747 11
imp 5746 5748
imp 1226 5749
all 5750
spec 1238 3285 1239
spec 5751 5435 5752
spec 5745 5439 5753
= 54 5434
spec 1247 5434 1249
= 54 5433
spec 1253 5433 1259
= 54 5432
spec 1263 5432 1269
= 54 1059
spec 1273 1059 1279
= 54 1058
= 54 1274
imp 1244 5764
+ 456 0
= 8 5766
imp 91 5767
all 5768
spec 207 114 237
spec 5769 54 5770
spec 5765 1058 5771
= 54 1057
= 54 5766
imp 1244 5774
+ 474 0
= 8 5776
imp 91 5777
all 5778
spec 207 210 237
spec 5779 54 5780
spec 5775 1057 5781
= 54 5776
imp 1244 5783
+ 3502 0
= 8 5785
imp 91 5786
all 5787
spec 207 209 237
spec 5788 54 5789
spec 5784 54 5790
mp 1271 5791 1282
mp 5773 5782 5792
mp 5763 5772 5793
mp 5761 5762 5794
mp 5759 5760 5795
mp 5757 5758 5796
mp 5755 5756 5797
mp 5738 5754 5798
+ 404 4493
+ 58 5800
+ 51 5438
+ 5801 5802
+ 5800 5438
= 5804 5438
+ 202 4502
+ 5806 5448
= 5807 5448
+ 58 5806
+ 51 5448
+ 5809 5810
= 5811 5452
imp 5808 5812
imp 417 5813
+ 405 4514
+ 5815 5464
= 5816 8
+ 58 5815
+ 51 5464
+ 5818 5819
= 5820 450
imp 5817 5821
imp 417 5822
all 5823
+ 418 4527
+ 5825 5481
= 5826 8
+ 58 5825
+ 51 5481
+ 5828 5829
= 5830 220
imp 5827 5831
imp 455 5832
all 5833
all 5834
+ 437 4541
+ 5836 99
= 5837 8
+ 58 5836
+ 5839 481
= 5840 220
imp 5838 5841
imp 455 5842
all 5843
all 5844
all 5845
spec 497 5800 510
spec 5846 5438 5847
spec 5835 54 5848
spec 5824 5438 5849
spec 5814 0 5850
mp 417 5851 516
+ 4493 5437
= 5853 5437
+ 4502 5447
= 5855 5447
+ 51 4502
+ 5857 5519
= 5858 5519
imp 5856 5859
imp 759 5860
+ 4514 5463
= 5862 8
+ 51 4514
+ 5864 5527
= 5865 771
imp 5863 5866
imp 759 5867
all 5868
+ 4527 5480
= 5870 8
+ 51 4527
+ 5872 5536
= 5873 220
imp 5871 5874
imp 776 5875
all 5876
all 5877
+ 51 4541
+ 5879 481
= 5880 220
imp 4589 5881
imp 776 5882
all 5883
all 5884
all 5885
spec 803 4493 804
spec 5886 5437 5887
spec 5878 1 5888
spec 5869 5437 5889
spec 5861 8 5890
mp 759 5891 810
+ 4492 5436
= 5893 5436
+ 4501 5446
= 5895 5446
+ 4608 5564
= 5897 5564
imp 5896 5898
imp 759 5899
+ 4513 5462
= 5901 8
+ 4615 5572
= 5903 771
imp 5902 5904
imp 759 5905
all 5906
+ 4526 5479
= 5908 8
+ 4623 5581
= 5910 220
imp 5909 5911
imp 776 5912
all 5913
all 5914
spec 4639 5436 4640
spec 5915 1 5916
spec 5907 5436 5917
spec 5900 20 5918
mp 759 5919 810
+ 727 1316
= 5921 1316
+ 739 1328
= 5923 1328
+ 4650 1331
= 5925 1331
imp 5924 5926
imp 759 5927
+ 4200 5461
= 5929 8
+ 4657 5615
= 5931 771
imp 5930 5932
imp 759 5933
all 5934
+ 4217 5478
= 5936 8
+ 4665 5624
= 5938 220
imp 5937 5939
imp 776 5940
all 5941
all 5942
+ 4672 481
= 5944 220
imp 4373 5945
imp 776 5946
all 5947
all 5948
all 5949
spec 803 727 804
spec 5950 1316 5951
spec 5943 1 5952
spec 5935 1316 5953
spec 5928 99 5954
mp 759 5955 810
+ 788 1374
= 5957 1374
imp 4689 5958
imp 521 5959
+ 4397 5658
= 5961 450
imp 4695 5962
imp 521 5963
all 5964
+ 4405 5667
= 5966 220
imp 4702 5967
imp 540 5968
all 5969
all 5970
+ 4414 554
= 5972 220
imp 4413 5973
imp 540 5974
all 5975
all 5976
all 5977
spec 570 726 583
spec 5978 726 5979
spec 5971 54 5980
spec 5965 726 5981
spec 5960 114 5982
mp 521 5983 589
mp 4687 5984 4742
mp 5922 5956 5985
mp 5894 5920 5986
mp 5854 5892 5987
mp 5805 5852 5988
= 114 5802
= 0 5801
+ 395 5806
= 8 5992
+ 5992 0
= 3326 5994
imp 1454 5995
imp 5993 5996
= 209 0
= 3360 11
imp 5998 5999
imp 40 6000
all 6001
spec 196 114 897
spec 6002 5801 6003
spec 5997 5802 6004
= 0 5992
= 5992 0
+ 0 5800
+ 8 5806
= 6009 11
= 5806 0
+ 1 4493
+ 1 4502
= 6013 5
refl 6012
law 6015
subst 6014 4493 1 4831 6016
= 5806 4835
refl 5800
law 6019
subst 6018 404 1 941 6020
subst 6011 6012 758 6017 6021
subst 6011 758 1 910 6022
refl 6008
law 6024
subst 6010 5800 1 6023 6025
+ 0 5806
= 5992 6027
refl 5801
law 6029
subst 6028 58 0 952 6030
subst 6007 6008 2 6026 6031
subst 6007 2 0 904 6032
subst 6006 5801 0 6033 6030
mp 5991 6005 6034
+ 404 5448
= 0 6036
= 6036 0
+ 1 114
spec 6 114 237
+ 1 5438
+ 1 5448
= 6042 5
= 5448 0
+ 1 5437
+ 1 5447
= 6046 5
= 5447 0
+ 1 5436
+ 1 5446
= 6050 5
= 5446 0
+ 1 1316
+ 1 1328
= 6054 5
= 1328 0
+ 114 1
add0 114
law 6058
+ 114 726
+ 210 738
= 6061 2748
refl 6060
law 6063
subst 6062 726 1 4800 6064
= 1328 4804
spec 59 114 237
refl 1316
law 6068
subst 6066 422 114 6067 6069
subst 6056 6060 6057 6065 6070
subst 6056 6057 114 6059 6071
refl 6053
law 6073
subst 6055 1316 114 6072 6074
+ 0 1328
= 5446 6076
refl 5436
law 6078
subst 6077 405 1 920 6079
subst 6052 6053 6039 6075 6080
subst 6052 6039 114 6040 6081
refl 6049
law 6083
subst 6051 5436 114 6082 6084
+ 0 5446
= 5447 6086
refl 5437
law 6088
subst 6087 202 1 930 6089
subst 6048 6049 6039 6085 6090
subst 6048 6039 114 6040 6091
refl 6045
law 6093
subst 6047 5437 114 6092 6094
+ 0 5447
= 5448 6096
refl 5438
law 6098
subst 6097 404 1 941 6099
subst 6044 6045 6039 6095 6100
subst 6044 6039 114 6040 6101
refl 6041
law 6103
subst 6043 5438 114 6102 6104
+ 0 5448
= 6036 6106
refl 5802
law 6108
subst 6107 51 1 1004 6109
subst 6038 6041 6039 6105 6110
subst 6038 6039 114 6040 6111
subst 6037 5802 114 6112 6109
mp 5990 6035 6113
subst 5741 5803 5439 5989 6114
mp 5737 5799 6115
subst 5431 5440 3470 5736 6116
spec 200 3285 237
subst 3803 5429 3470 6117 6118
mp 3799 5428 6119
subst 3460 3471 3458 3798 6120
refl 3445
law 6122
subst 3459 3445 3458 6121 6123
+ 51 3457
+ 6125 5801
+ 3457 5800
= 6127 3457
+ 3486 5806
= 6129 3486
+ 51 3486
+ 6131 5809
= 6132 3491
imp 6130 6133
imp 521 6134
+ 3495 54
+ 1606 6136
+ 460 6137
+ 441 6138
+ 422 6139
+ 397 6140
+ 6141 5815
= 6142 8
+ 51 6141
+ 6144 5818
= 6145 450
imp 6143 6146
imp 521 6147
all 6148
+ 3518 54
+ 3495 6150
+ 1606 6151
+ 460 6152
+ 441 6153
+ 422 6154
+ 6155 5825
= 6156 8
+ 51 6155
+ 6158 5828
= 6159 220
imp 6157 6160
imp 540 6161
all 6162
all 6163
+ 3542 54
+ 3518 6165
+ 3495 6166
+ 1606 6167
+ 460 6168
+ 441 6169
+ 6170 99
= 6171 8
+ 51 6170
+ 6173 554
= 6174 220
imp 6172 6175
imp 540 6176
all 6177
all 6178
all 6179
spec 570 3457 583
spec 6180 5800 6181
spec 6164 54 6182
spec 6149 3457 6183
spec 6135 0 6184
mp 521 6185 589
+ 3456 4493
= 6187 3456
+ 3485 4502
= 6189 3485
+ 3572 5857
= 6191 3572
imp 6190 6192
imp 417 6193
+ 6140 4514
= 6195 8
+ 58 6140
+ 6197 5864
= 6198 450
imp 6196 6199
imp 417 6200
all 6201
+ 6154 4527
= 6203 8
+ 58 6154
+ 6205 5872
= 6206 220
imp 6204 6207
imp 455 6208
all 6209
all 6210
+ 6169 99
= 6212 8
+ 58 6169
+ 6214 481
= 6215 220
imp 6213 6216
imp 455 6217
all 6218
all 6219
all 6220
spec 497 3456 510
spec 6221 4493 6222
spec 6211 54 6223
spec 6202 3456 6224
spec 6194 8 6225
mp 417 6226 516
+ 3455 4492
= 6228 3455
+ 3484 4501
= 6230 3484
+ 3618 4608
= 6232 3618
imp 6231 6233
imp 417 6234
+ 6139 4513
= 6236 8
+ 58 6139
+ 6238 4615
= 6239 450
imp 6237 6240
imp 417 6241
all 6242
+ 6153 4526
= 6244 8
+ 58 6153
+ 6246 4623
= 6247 220
imp 6245 6248
imp 455 6249
all 6250
all 6251
+ 6168 99
= 6253 8
+ 58 6168
+ 6255 481
= 6256 220
imp 6254 6257
imp 455 6258
all 6259
all 6260
all 6261
spec 497 3455 510
spec 6262 4492 6263
spec 6252 54 6264
spec 6243 3455 6265
spec 6235 20 6266
mp 417 6267 516
= 1596 1595
+ 1609 739
= 6270 1609
+ 1612 4650
= 6272 1612
imp 6271 6273
imp 417 6274
+ 6138 4200
= 6276 8
+ 58 6138
+ 6278 4657
= 6279 450
imp 6277 6280
imp 417 6281
all 6282
+ 6152 4217
= 6284 8
+ 58 6152
+ 6286 4665
= 6287 220
imp 6285 6288
imp 455 6289
all 6290
all 6291
+ 6167 99
= 6293 8
+ 58 6167
+ 6295 481
= 6296 220
imp 6294 6297
imp 455 6298
all 6299
all 6300
all 6301
spec 497 1595 510
spec 6302 727 6303
spec 6292 54 6304
spec 6283 1595 6305
spec 6275 99 6306
mp 417 6307 516
= 1642 1594
+ 1608 738
= 6310 1608
+ 1653 788
= 6312 1653
imp 6311 6313
imp 417 6314
+ 6137 4199
= 6316 8
+ 58 6137
+ 6318 4397
= 6319 450
imp 6317 6320
imp 417 6321
all 6322
+ 6151 4216
= 6324 8
+ 58 6151
+ 6326 4405
= 6327 220
imp 6325 6328
imp 455 6329
all 6330
all 6331
+ 6166 99
= 6333 8
+ 58 6166
+ 6335 481
= 6336 220
imp 6334 6337
imp 455 6338
all 6339
all 6340
all 6341
spec 497 1594 510
spec 6342 726 6343
spec 6332 54 6344
spec 6323 1594 6345
spec 6315 114 6346
mp 417 6347 516
= 1683 461
+ 1607 475
= 6350 1607
+ 1694 838
= 6352 1694
imp 6351 6353
imp 417 6354
+ 6136 3855
= 6356 8
+ 58 6136
+ 6358 4437
= 6359 450
imp 6357 6360
imp 417 6361
all 6362
+ 6150 3875
= 6364 8
+ 58 6150
+ 6366 4445
= 6367 220
imp 6365 6368
imp 455 6369
all 6370
all 6371
+ 6165 99
= 6373 8
+ 58 6165
+ 6375 481
= 6376 220
imp 6374 6377
imp 455 6378
all 6379
all 6380
all 6381
spec 497 461 510
spec 6382 457 6383
spec 6372 54 6384
spec 6363 461 6385
spec 6355 210 6386
mp 417 6387 516
spec 1711 209 1731
mp 417 6389 516
mp 417 6390 516
mp 6349 6388 6391
mp 6309 6348 6392
mp 6269 6308 6393
mp 6229 6268 6394
mp 6188 6227 6395
mp 6128 6186 6396
= 3446 6125
+ 404 3486
= 3378 6399
+ 6399 0
= 3453 6401
imp 91 6402
imp 6400 6403
= 3404 8
+ 3404 20
= 6406 11
imp 190 6407
imp 6405 6408
all 6409
= 3429 8
+ 3429 20
= 6412 11
imp 190 6413
imp 6411 6414
all 6415
all 6416
spec 197 3446 237
spec 6417 0 6418
spec 6410 6125 6419
spec 6404 5801 6420
= 3378 0
+ 54 3386
+ 54 3377
= 6424 0
+ 397 1794
+ 396 6426
+ 395 6427
+ 51 6428
+ 5435 6429
+ 5434 6428
= 6431 3457
+ 441 3474
+ 422 6433
+ 397 6434
+ 396 6435
+ 5445 6436
= 6437 3486
+ 51 6436
+ 5451 6439
= 6440 6131
imp 6438 6441
imp 759 6442
+ 460 3497
+ 441 6444
+ 422 6445
+ 397 6446
+ 5460 6447
= 6448 8
+ 51 6447
+ 5467 6450
= 6451 771
imp 6449 6452
imp 759 6453
all 6454
+ 1606 3520
+ 460 6456
+ 441 6457
+ 422 6458
+ 5477 6459
= 6460 8
+ 51 6459
+ 5484 6462
= 6463 220
imp 6461 6464
imp 776 6465
all 6466
all 6467
+ 5500 481
= 6469 220
imp 5499 6470
imp 776 6471
all 6472
all 6473
all 6474
spec 803 5434 804
spec 6475 6428 6476
spec 6468 1 6477
spec 6455 3457 6478
spec 6443 0 6479
mp 759 6480 810
+ 5433 6427
= 6482 3456
+ 5444 6435
= 6484 3485
+ 58 6435
+ 5518 6486
= 6487 3572
imp 6485 6488
imp 521 6489
+ 5459 6446
= 6491 8
+ 58 6446
+ 5526 6493
= 6494 450
imp 6492 6495
imp 521 6496
all 6497
+ 5476 6458
= 6499 8
+ 58 6458
+ 5535 6501
= 6502 220
imp 6500 6503
imp 540 6504
all 6505
all 6506
+ 5545 554
= 6508 220
imp 5544 6509
imp 540 6510
all 6511
all 6512
all 6513
spec 570 5433 583
spec 6514 6427 6515
spec 6507 54 6516
spec 6498 3456 6517
spec 6490 8 6518
mp 521 6519 589
+ 5432 6426
= 6521 3455
+ 5443 6434
= 6523 3484
+ 58 6434
+ 5563 6525
= 6526 3618
imp 6524 6527
imp 521 6528
+ 5458 6445
= 6530 8
+ 58 6445
+ 5571 6532
= 6533 450
imp 6531 6534
imp 521 6535
all 6536
+ 5475 6457
= 6538 8
+ 58 6457
+ 5580 6540
= 6541 220
imp 6539 6542
imp 540 6543
all 6544
all 6545
+ 5590 554
= 6547 220
imp 5589 6548
imp 540 6549
all 6550
all 6551
all 6552
spec 570 5432 583
spec 6553 6426 6554
spec 6546 54 6555
spec 6537 3455 6556
spec 6529 20 6557
mp 521 6558 589
= 1795 1595
+ 1075 6433
= 6561 1609
+ 58 6433
+ 1078 6563
= 6564 1612
imp 6562 6565
imp 521 6566
+ 5457 6444
= 6568 8
+ 58 6444
+ 5614 6570
= 6571 450
imp 6569 6572
imp 521 6573
all 6574
+ 5474 6456
= 6576 8
+ 58 6456
+ 5623 6578
= 6579 220
imp 6577 6580
imp 540 6581
all 6582
all 6583
+ 5633 554
= 6585 220
imp 5632 6586
imp 540 6587
all 6588
all 6589
all 6590
spec 570 1059 583
spec 6591 1794 6592
spec 6584 54 6593
spec 6575 1595 6594
spec 6567 99 6595
mp 521 6596 589
= 1834 1594
+ 1074 3474
= 6599 1608
+ 58 3474
+ 1123 6601
= 6602 1653
imp 6600 6603
imp 521 6604
+ 3504 3497
= 6606 8
+ 58 3497
+ 5657 6608
= 6609 450
imp 6607 6610
imp 521 6611
all 6612
+ 3527 3520
= 6614 8
+ 58 3520
+ 5666 6616
= 6617 220
imp 6615 6618
imp 540 6619
all 6620
all 6621
spec 5683 1793 5684
spec 6622 54 6623
spec 6613 1594 6624
spec 6605 114 6625
mp 521 6626 589
= 1156 461
+ 1073 1921
= 6629 1607
+ 1168 3750
= 6631 1694
imp 6630 6632
imp 521 6633
+ 3503 3496
= 6635 8
+ 3758 3757
= 6637 450
imp 6636 6638
imp 521 6639
all 6640
+ 3526 3519
= 6642 8
+ 3767 3766
= 6644 220
imp 6643 6645
imp 540 6646
all 6647
all 6648
+ 5714 554
= 6650 220
imp 5713 6651
imp 540 6652
all 6653
all 6654
all 6655
spec 570 1057 583
spec 6656 1060 6657
spec 6649 54 6658
spec 6641 461 6659
spec 6634 210 6660
mp 521 6661 589
spec 1187 209 1210
mp 521 6663 589
mp 417 6664 516
mp 6628 6662 6665
mp 6598 6627 6666
mp 6560 6597 6667
mp 6522 6559 6668
mp 6483 6520 6669
mp 6432 6481 6670
= 3386 6429
= 3377 0
= 6424 5742
imp 6673 6674
imp 5740 6675
= 3403 0
+ 54 3403
= 6678 11
imp 6677 6679
imp 1226 6680
all 6681
spec 1238 3386 1239
spec 6682 5435 6683
spec 6676 6429 6684
mp 5738 6685 5798
+ 422 458
+ 397 6687
+ 396 6688
+ 404 6689
+ 51 6690
+ 395 3834
+ 51 6692
+ 6691 6693
+ 6690 6692
= 6695 6428
+ 441 476
+ 422 6697
+ 397 6698
+ 202 6699
+ 396 3845
+ 6700 6701
= 6702 6436
+ 51 6700
+ 51 6701
+ 6704 6705
= 6706 6439
imp 6703 6707
imp 759 6708
+ 460 3856
+ 441 6710
+ 422 6711
+ 405 6712
+ 397 3864
+ 6713 6714
= 6715 8
+ 51 6713
+ 51 6714
+ 6717 6718
= 6719 771
imp 6716 6720
imp 759 6721
all 6722
+ 1606 3876
+ 460 6724
+ 441 6725
+ 418 6726
+ 422 3884
+ 6727 6728
= 6729 8
+ 51 6727
+ 51 6728
+ 6731 6732
= 6733 220
imp 6730 6734
imp 776 6735
all 6736
all 6737
+ 3495 3898
+ 1606 6739
+ 460 6740
+ 437 6741
+ 6742 99
= 6743 8
+ 51 6742
+ 6745 481
= 6746 220
imp 6744 6747
imp 776 6748
all 6749
all 6750
all 6751
spec 803 6690 804
spec 6752 6692 6753
spec 6738 1 6754
spec 6723 6428 6755
spec 6709 0 6756
mp 759 6757 810
+ 6689 3834
= 6759 6427
+ 6699 3845
= 6761 6435
+ 51 6699
+ 58 3845
+ 6763 6764
= 6765 6486
imp 6762 6766
imp 521 6767
+ 6712 3864
= 6769 8
+ 51 6712
+ 58 3864
+ 6771 6772
= 6773 450
imp 6770 6774
imp 521 6775
all 6776
+ 6726 3884
= 6778 8
+ 51 6726
+ 58 3884
+ 6780 6781
= 6782 220
imp 6779 6783
imp 540 6784
all 6785
all 6786
+ 6741 99
= 6788 8
+ 51 6741
+ 6790 554
= 6791 220
imp 6789 6792
imp 540 6793
all 6794
all 6795
all 6796
spec 570 6689 583
spec 6797 3834 6798
spec 6787 54 6799
spec 6777 6427 6800
spec 6768 8 6801
mp 521 6802 589
+ 6688 3833
= 6804 6426
+ 6698 3844
= 6806 6434
+ 58 6698
+ 6808 3969
= 6809 6525
imp 6807 6810
imp 417 6811
+ 6711 3863
= 6813 8
+ 58 6711
+ 6815 3977
= 6816 450
imp 6814 6817
imp 417 6818
all 6819
+ 6725 3883
= 6821 8
+ 58 6725
+ 6823 3986
= 6824 220
imp 6822 6825
imp 455 6826
all 6827
all 6828
+ 6740 99
= 6830 8
+ 58 6740
+ 6832 481
= 6833 220
imp 6831 6834
imp 455 6835
all 6836
all 6837
all 6838
spec 497 6688 510
spec 6839 3833 6840
spec 6829 54 6841
spec 6820 6426 6842
spec 6812 20 6843
mp 417 6844 516
+ 6687 1317
= 6846 1794
+ 6697 3843
= 6848 6433
+ 58 6697
+ 6850 4013
= 6851 6563
imp 6849 6852
imp 417 6853
+ 6710 3862
= 6855 8
+ 58 6710
+ 6857 4021
= 6858 450
imp 6856 6859
imp 417 6860
all 6861
+ 6724 3882
= 6863 8
+ 58 6724
+ 6865 4030
= 6866 220
imp 6864 6867
imp 455 6868
all 6869
all 6870
+ 6739 99
= 6872 8
+ 58 6739
+ 6874 481
= 6875 220
imp 6873 6876
imp 455 6877
all 6878
all 6879
all 6880
spec 497 6687 510
spec 6881 1317 6882
spec 6871 54 6883
spec 6862 1794 6884
spec 6854 99 6885
mp 417 6886 516
+ 58 476
+ 6888 4056
= 6889 6601
imp 4055 6890
imp 417 6891
+ 58 3856
+ 6893 4064
= 6894 450
imp 4062 6895
imp 417 6896
all 6897
+ 58 3876
+ 6899 4073
= 6900 220
imp 4071 6901
imp 455 6902
all 6903
all 6904
+ 58 3898
+ 6906 481
= 6907 220
imp 4081 6908
imp 455 6909
all 6910
all 6911
all 6912
spec 497 458 510
spec 6913 1061 6914
spec 6905 54 6915
spec 6898 1793 6916
spec 6892 114 6917
mp 417 6918 516
mp 4053 6919 4141
mp 6847 6887 6920
mp 6805 6845 6921
mp 6760 6803 6922
mp 6696 6758 6923
= 3313 6693
= 3385 6691
+ 404 6700
= 3376 6927
+ 6927 0
= 3377 6929
imp 3348 6930
imp 6928 6931
= 3402 8
= 3338 0
= 3403 11
imp 6934 6935
imp 6933 6936
all 6937
= 3426 8
+ 3426 20
= 6940 11
imp 190 6941
imp 6939 6942
all 6943
all 6944
spec 197 3385 237
spec 6945 3313 6946
spec 6938 6691 6947
spec 6932 6693 6948
= 3376 0
+ 397 1316
+ 396 6951
+ 404 6952
+ 51 6953
+ 6954 4917
+ 6953 4916
= 6956 6690
+ 422 1328
+ 397 6958
+ 202 6959
+ 6960 4925
= 6961 6700
+ 51 6960
+ 6963 4930
= 6964 6704
imp 6962 6965
imp 759 6966
+ 441 5461
+ 422 6968
+ 405 6969
+ 6970 4937
= 6971 8
+ 51 6970
+ 6973 4942
= 6974 771
imp 6972 6975
imp 759 6976
all 6977
+ 460 5478
+ 441 6979
+ 418 6980
+ 6981 4950
= 6982 8
+ 51 6981
+ 6984 4955
= 6985 220
imp 6983 6986
imp 776 6987
all 6988
all 6989
+ 3495 4234
+ 1606 6991
+ 460 6992
+ 437 6993
+ 6994 99
= 6995 8
+ 51 6994
+ 6997 481
= 6998 220
imp 6996 6999
imp 776 7000
all 7001
all 7002
all 7003
spec 803 6953 804
spec 7004 4916 7005
spec 6990 1 7006
spec 6978 6690 7007
spec 6967 0 7008
mp 759 7009 810
+ 6952 4915
= 7011 6689
+ 6959 4924
= 7013 6699
+ 51 6959
+ 7015 4986
= 7016 6763
imp 7014 7017
imp 759 7018
+ 6969 4936
= 7020 8
+ 51 6969
+ 7022 4994
= 7023 771
imp 7021 7024
imp 759 7025
all 7026
+ 6980 4949
= 7028 8
+ 51 6980
+ 7030 5003
= 7031 220
imp 7029 7032
imp 776 7033
all 7034
all 7035
+ 6993 99
= 7037 8
+ 51 6993
+ 7039 481
= 7040 220
imp 7038 7041
imp 776 7042
all 7043
all 7044
all 7045
spec 803 6952 804
spec 7046 4915 7047
spec 7036 1 7048
spec 7027 6689 7049
spec 7019 8 7050
mp 759 7051 810
+ 6951 4178
= 7053 6688
+ 6958 4188
= 7055 6698
+ 58 6958
+ 7057 5031
= 7058 6808
imp 7056 7059
imp 417 7060
+ 6968 4204
= 7062 8
+ 58 6968
+ 7064 5039
= 7065 450
imp 7063 7066
imp 417 7067
all 7068
+ 6979 4221
= 7070 8
+ 58 6979
+ 7072 5048
= 7073 220
imp 7071 7074
imp 455 7075
all 7076
all 7077
+ 6992 99
= 7079 8
+ 58 6992
+ 7081 481
= 7082 220
imp 7080 7083
imp 455 7084
all 7085
all 7086
all 7087
spec 497 6951 510
spec 7088 4178 7089
spec 7078 54 7090
spec 7069 6688 7091
spec 7061 20 7092
mp 417 7093 516
+ 1316 459
= 7095 6687
+ 1328 477
= 7097 6697
+ 58 1328
+ 7099 4348
= 7100 6850
imp 7098 7101
imp 417 7102
+ 5461 3857
= 7104 8
+ 58 5461
+ 7106 4356
= 7107 450
imp 7105 7108
imp 417 7109
all 7110
+ 5478 3877
= 7112 8
+ 58 5478
+ 7114 4365
= 7115 220
imp 7113 7116
imp 455 7117
all 7118
all 7119
+ 6991 99
= 7121 8
+ 58 6991
+ 7123 481
= 7124 220
imp 7122 7125
imp 455 7126
all 7127
all 7128
all 7129
spec 497 1316 510
spec 7130 459 7131
spec 7120 54 7132
spec 7111 6687 7133
spec 7103 99 7134
mp 417 7135 516
+ 1374 553
= 7137 6888
imp 4390 7138
imp 417 7139
+ 5658 4063
= 7141 450
imp 4396 7142
imp 417 7143
all 7144
+ 5667 4072
= 7146 220
imp 4404 7147
imp 455 7148
all 7149
all 7150
+ 58 4234
+ 7152 481
= 7153 220
imp 4413 7154
imp 455 7155
all 7156
all 7157
all 7158
spec 497 726 510
spec 7159 458 7160
spec 7151 54 7161
spec 7145 458 7162
spec 7140 114 7163
mp 417 7164 516
mp 4388 7165 4469
mp 7096 7136 7166
mp 7054 7094 7167
mp 7012 7052 7168
mp 6957 7010 7169
= 3384 6954
+ 404 6960
= 3375 7172
+ 7172 0
= 3376 7174
imp 5998 7175
imp 7173 7176
= 3401 8
= 3402 11
imp 4151 7179
imp 7178 7180
all 7181
= 3425 8
+ 3425 20
= 7184 11
imp 190 7185
imp 7183 7186
all 7187
all 7188
spec 197 3384 237
spec 7189 210 7190
spec 7182 6954 7191
spec 7177 4917 7192
= 3375 0
+ 396 5436
+ 404 7195
+ 51 7196
+ 7197 4497
+ 7196 4496
= 7199 6953
+ 397 5446
+ 202 7201
+ 7202 4504
= 7203 6960
+ 51 7202
+ 7205 4508
= 7206 6963
imp 7204 7207
imp 759 7208
+ 422 5462
+ 405 7210
+ 7211 4516
= 7212 8
+ 51 7211
+ 7214 4520
= 7215 771
imp 7213 7216
imp 759 7217
all 7218
+ 441 5479
+ 418 7220
+ 7221 4529
= 7222 8
+ 51 7221
+ 7224 4533
= 7225 220
imp 7223 7226
imp 776 7227
all 7228
all 7229
+ 474 6991
+ 460 7231
+ 437 7232
+ 7233 99
= 7234 8
+ 51 7233
+ 7236 481
= 7237 220
imp 7235 7238
imp 776 7239
all 7240
all 7241
all 7242
spec 803 7196 804
spec 7243 4496 7244
spec 7230 1 7245
spec 7219 6953 7246
spec 7209 0 7247
mp 759 7248 810
+ 7195 4175
= 7250 6952
+ 7201 4186
= 7252 6959
+ 51 7201
+ 7254 4564
= 7255 7015
imp 7253 7256
imp 759 7257
+ 7210 4202
= 7259 8
+ 51 7210
+ 7261 4572
= 7262 771
imp 7260 7263
imp 759 7264
all 7265
+ 7220 4219
= 7267 8
+ 51 7220
+ 7269 4581
= 7270 220
imp 7268 7271
imp 776 7272
all 7273
all 7274
+ 7232 99
= 7276 8
+ 51 7232
+ 7278 481
= 7279 220
imp 7277 7280
imp 776 7281
all 7282
all 7283
all 7284
spec 803 7195 804
spec 7285 4175 7286
spec 7275 1 7287
spec 7266 6952 7288
spec 7258 8 7289
mp 759 7290 810
+ 5436 4174
= 7292 6951
+ 5446 4185
= 7294 6958
+ 58 5446
+ 7296 4304
= 7297 7057
imp 7295 7298
imp 417 7299
+ 5462 4201
= 7301 8
+ 58 5462
+ 7303 4312
= 7304 450
imp 7302 7305
imp 417 7306
all 7307
+ 5479 4218
= 7309 8
+ 58 5479
+ 7311 4321
= 7312 220
imp 7310 7313
imp 455 7314
all 7315
all 7316
+ 7231 99
= 7318 8
+ 58 7231
+ 7320 481
= 7321 220
imp 7319 7322
imp 455 7323
all 7324
all 7325
all 7326
spec 497 5436 510
spec 7327 4174 7328
spec 7317 54 7329
spec 7308 6951 7330
spec 7300 20 7331
mp 417 7332 516
+ 1316 727
= 7334 1316
+ 1328 739
= 7336 1328
+ 1331 742
= 7338 7099
imp 7337 7339
imp 521 7340
+ 5461 4200
= 7342 8
+ 5615 4355
= 7344 450
imp 7343 7345
imp 521 7346
all 7347
+ 5478 4217
= 7349 8
+ 5624 4364
= 7351 220
imp 7350 7352
imp 540 7353
all 7354
all 7355
+ 51 6991
+ 7357 554
= 7358 220
imp 7122 7359
imp 540 7360
all 7361
all 7362
all 7363
spec 570 1316 583
spec 7364 727 7365
spec 7356 54 7366
spec 7348 1316 7367
spec 7341 99 7368
mp 521 7369 589
+ 1374 788
= 7371 1374
imp 4689 7372
imp 417 7373
+ 5658 4397
= 7375 450
imp 4695 7376
imp 417 7377
all 7378
+ 5667 4405
= 7380 220
imp 4702 7381
imp 455 7382
all 7383
all 7384
spec 7159 726 7160
spec 7385 54 7386
spec 7379 726 7387
spec 7374 114 7388
mp 417 7389 516
mp 4687 7390 4742
mp 7335 7370 7391
mp 7293 7333 7392
mp 7251 7291 7393
mp 7200 7249 7394
= 285 7197
+ 404 7202
= 316 7397
+ 7397 0
= 3375 7399
imp 892 7400
imp 7398 7401
= 3401 11
imp 1454 7403
imp 2058 7404
all 7405
= 2728 8
= 2734 11
imp 190 7408
imp 7407 7409
all 7410
all 7411
spec 197 285 237
spec 7412 99 7413
spec 7406 7197 7414
spec 7402 4497 7415
+ 4920 5802
+ 4919 5438
= 7418 7196
+ 4927 5448
= 7420 7202
+ 4931 5810
= 7422 7205
imp 7421 7423
imp 759 7424
+ 4939 5464
= 7426 8
+ 4943 5819
= 7428 771
imp 7427 7429
imp 759 7430
all 7431
+ 4952 5481
= 7433 8
+ 4956 5829
= 7435 220
imp 7434 7436
imp 776 7437
all 7438
all 7439
+ 460 4540
+ 437 7441
+ 7442 99
= 7443 8
+ 51 7442
+ 7445 481
= 7446 220
imp 7444 7447
imp 776 7448
all 7449
all 7450
all 7451
spec 803 4919 804
spec 7452 5438 7453
spec 7440 1 7454
spec 7432 7196 7455
spec 7425 0 7456
mp 759 7457 810
+ 4918 5437
= 7459 7195
+ 4926 5447
= 7461 7201
+ 4987 5519
= 7463 7254
imp 7462 7464
imp 759 7465
+ 4938 5463
= 7467 8
+ 4995 5527
= 7469 771
imp 7468 7470
imp 759 7471
all 7472
+ 4951 5480
= 7474 8
+ 5004 5536
= 7476 220
imp 7475 7477
imp 776 7478
all 7479
all 7480
+ 7441 99
= 7482 8
+ 51 7441
+ 7484 481
= 7485 220
imp 7483 7486
imp 776 7487
all 7488
all 7489
all 7490
spec 803 4918 804
spec 7491 5437 7492
spec 7481 1 7493
spec 7473 7195 7494
spec 7466 8 7495
mp 759 7496 810
+ 5032 5564
= 7498 7296
imp 5896 7499
imp 417 7500
+ 5040 5572
= 7502 450
imp 5902 7503
imp 417 7504
all 7505
+ 5049 5581
= 7507 220
imp 5909 7508
imp 455 7509
all 7510
all 7511
+ 58 4540
+ 7513 481
= 7514 220
imp 4631 7515
imp 455 7516
all 7517
all 7518
all 7519
spec 497 4492 510
spec 7520 5436 7521
spec 7512 54 7522
spec 7506 5436 7523
spec 7501 20 7524
mp 417 7525 516
mp 5894 7526 5986
mp 7460 7497 7527
mp 7419 7458 7528
= 99 5278
+ 5278 0
= 316 7531
imp 1454 7532
imp 7530 7533
= 369 11
imp 5998 7535
imp 1459 7536
all 7537
= 210 8
= 2763 11
imp 190 7540
imp 7539 7541
all 7542
all 7543
spec 197 20 237
spec 7544 114 7545
spec 7538 4920 7546
spec 7534 5802 7547
mp 5163 7548 5321
mp 5990 7549 6113
subst 1227 7417 7197 7529 7550
mp 7396 7416 7551
mp 4748 7552 4911
subst 7194 7198 6954 7395 7553
mp 7171 7193 7554
mp 5164 7555 5276
subst 6950 6955 6691 7170 7556
mp 6926 6949 7557
+ 4495 3836
+ 4494 3835
= 7560 6692
+ 4503 3846
= 7562 6701
+ 4507 3850
= 7564 6705
imp 7563 7565
imp 759 7566
+ 4515 3865
= 7568 8
+ 4519 3869
= 7570 771
imp 7569 7571
imp 759 7572
all 7573
+ 4528 3885
= 7575 8
+ 4532 3889
= 7577 220
imp 7576 7578
imp 776 7579
all 7580
all 7581
spec 4552 3835 4553
spec 7582 1 7583
spec 7574 6692 7584
spec 7567 0 7585
mp 759 7586 810
+ 4493 3834
= 7588 3834
+ 4502 3845
= 7590 3845
+ 4563 3924
= 7592 6764
imp 7591 7593
imp 417 7594
+ 4514 3864
= 7596 8
+ 4571 3932
= 7598 450
imp 7597 7599
imp 417 7600
all 7601
+ 4527 3884
= 7603 8
+ 4580 3941
= 7605 220
imp 7604 7606
imp 455 7607
all 7608
all 7609
spec 4597 3834 4598
spec 7610 54 7611
spec 7602 3834 7612
spec 7595 8 7613
mp 417 7614 516
+ 4492 3833
= 7616 3833
+ 4501 3844
= 7618 3844
+ 4608 3969
= 7620 3969
imp 7619 7621
imp 759 7622
+ 4513 3863
= 7624 8
+ 4615 3977
= 7626 771
imp 7625 7627
imp 759 7628
all 7629
+ 4526 3883
= 7631 8
+ 4623 3986
= 7633 220
imp 7632 7634
imp 776 7635
all 7636
all 7637
spec 4639 3833 4640
spec 7638 1 7639
spec 7630 3833 7640
spec 7623 20 7641
mp 759 7642 810
+ 727 1317
= 7644 1317
+ 739 3843
= 7646 3843
+ 4650 4013
= 7648 4013
imp 7647 7649
imp 759 7650
+ 4200 3862
= 7652 8
+ 4657 4021
= 7654 771
imp 7653 7655
imp 759 7656
all 7657
+ 4217 3882
= 7659 8
+ 4665 4030
= 7661 220
imp 7660 7662
imp 776 7663
all 7664
all 7665
spec 5950 1317 5951
spec 7666 1 7667
spec 7658 1317 7668
spec 7651 99 7669
mp 759 7670 810
= 1364 1061
+ 738 1922
= 7673 1922
+ 788 4056
= 7675 4056
imp 7674 7676
imp 759 7677
+ 4199 3861
= 7679 8
+ 4397 4064
= 7681 771
imp 7680 7682
imp 759 7683
all 7684
+ 4216 3881
= 7686 8
+ 4405 4073
= 7688 220
imp 7687 7689
imp 776 7690
all 7691
all 7692
spec 4421 1061 4422
spec 7693 1 7694
spec 7685 1061 7695
spec 7678 114 7696
mp 759 7697 810
+ 838 2004
= 7699 2004
imp 4098 7700
imp 759 7701
+ 4437 4106
= 7703 771
imp 4104 7704
imp 759 7705
all 7706
+ 4445 4115
= 7708 220
imp 4113 7709
imp 776 7710
all 7711
all 7712
spec 4735 1060 4736
spec 7713 1 7714
spec 7707 1060 7715
spec 7702 210 7716
mp 759 7717 810
mp 4096 7718 4140
mp 7672 7698 7719
mp 7645 7671 7720
mp 7617 7643 7721
mp 7589 7615 7722
mp 7561 7587 7723
= 3328 4752
imp 4151 7725
imp 4751 7726
= 3338 11
imp 4157 7728
imp 189 7729
all 7730
spec 1464 209 1465
spec 7731 4495 7732
spec 7727 3836 7733
mp 4749 7734 4852
mp 4147 7735 5425
subst 3348 7559 6693 7724 7736
mp 6925 7558 7737
subst 6673 6694 6429 6924 7738
mp 6672 6686 7739
subst 6425 6430 6125 6671 7740
spec 200 3386 237
subst 6422 6423 6125 7741 7742
mp 6398 6421 7743
mp 5991 7744 6034
subst 3454 6126 3458 6397 7745
subst 3454 3458 3445 6124 7746
mp 3451 3452 7747
intro 7748
mp 3400 3449 7749
+ 3390 0
= 7751 3376
imp 7752 86
all 7753
imp 7754 86
+ 3408 0
= 7756 3402
imp 7757 86
all 7758
imp 7759 86
+ 3402 8
= 3414 7761
imp 7762 86
all 7763
imp 7764 86
imp 3366 7765
imp 7760 7766
+ 3816 0
= 7768 3426
imp 7769 86
all 7770
imp 7771 86
+ 3818 0
+ 3426 8
= 7773 7774
imp 7775 86
all 7776
imp 7777 86
imp 95 7778
imp 7772 7779
all 7780
+ 3258 209
+ 2728 7782
+ 7783 3278
+ 7784 0
= 7785 99
imp 7786 86
all 7787
imp 7788 86
+ 7784 20
+ 7790 0
= 7791 122
imp 7792 86
all 7793
imp 7794 86
imp 95 7795
imp 7789 7796
all 7797
all 7798
spec 131 3443 237
spec 7799 3385 7800
spec 7781 3444 7801
spec 7767 3313 7802
+ 258 0
= 7804 209
imp 7805 86
all 7806
imp 7807 86
+ 3389 0
= 7809 3375
imp 7810 86
all 7811
imp 7812 86
+ 3407 0
= 7814 3401
imp 7815 86
all 7816
imp 7817 86
+ 268 0
= 7819 8
imp 7820 86
all 7821
imp 7822 86
+ 3401 8
= 7756 7824
imp 7825 86
all 7826
imp 7827 86
imp 7823 7828
imp 7818 7829
+ 3815 0
= 7831 3425
imp 7832 86
all 7833
imp 7834 86
+ 4163 0
+ 3425 8
= 7836 7837
imp 7838 86
all 7839
imp 7840 86
imp 95 7841
imp 7835 7842
all 7843
+ 7783 0
= 7845 99
imp 7846 86
all 7847
imp 7848 86
+ 7783 20
+ 7850 0
= 7851 122
imp 7852 86
all 7853
imp 7854 86
imp 95 7855
imp 7849 7856
all 7857
all 7858
spec 131 3442 237
spec 7859 3384 7860
spec 7844 209 7861
spec 7830 210 7862
+ 3388 0
= 7864 114
imp 7865 86
all 7866
imp 7867 86
+ 3406 0
= 7869 8
imp 7870 86
all 7871
imp 7872 86
= 7814 2126
imp 7874 86
all 7875
imp 7876 86
imp 7873 7877
imp 2124 7878
= 2134 2728
imp 7880 86
all 7881
imp 7882 86
+ 2728 8
= 2139 7884
imp 7885 86
all 7886
imp 7887 86
imp 95 7888
imp 7883 7889
all 7890
spec 2743 285 2744
spec 7891 2763 7892
spec 7879 99 7893
= 115 210
imp 7895 86
all 7896
imp 7897 86
= 2120 2171
imp 7899 86
all 7900
imp 7901 86
imp 2752 7902
imp 2155 7903
+ 210 8
= 121 7905
imp 7906 86
all 7907
imp 7908 86
imp 95 7909
imp 7898 7910
all 7911
spec 2772 20 2773
spec 7912 99 7913
spec 7904 114 7914
spec 2777 20 2778
mp 3239 7916 237
mp 2159 7915 7917
spec 2786 114 2787
mp 3277 7919 237
mp 7898 7918 7920
mp 2112 7894 7921
= 2763 99
imp 4479 7873
spec 97 2763 237
spec 7924 99 7925
= 0 114
refl 99
law 7928
subst 7927 99 2763 237 7929
mp 7923 7926 7930
mp 7868 7922 7931
mp 7813 7863 7932
imp 4151 7823
spec 97 209 237
spec 7934 210 7935
mp 3312 7936 237
mp 7808 7933 7937
mp 7755 7803 7938
mp 3358 7939 237
mp 3396 7750 7940
mp 3383 3387 7941
intro 7942
mp 3359 3374 7943
mp 3337 3352 7944
s 3328
+ 7946 0
= 7947 3326
imp 7948 86
all 7949
imp 7950 86
imp 7951 86
s 3338
+ 7953 0
= 7954 8
imp 7955 86
all 7956
imp 7957 86
imp 7958 86
imp 7959 3347
spec 187 3313 237
spec 7960 3285 7961
+ 963 114
+ 7963 3388
+ 7964 258
+ 7965 3326
s 7966
+ 7967 0
= 7968 7966
imp 7969 86
all 7970
imp 7971 86
+ 1471 99
+ 7973 2763
+ 7974 209
+ 7975 3285
spec 146 7976 237
+ 278 210
+ 7978 114
+ 7979 209
+ 7980 7946
+ 7981 0
= 7982 7966
imp 7983 86
all 7984
imp 7985 86
= 7968 7981
imp 7987 86
all 7988
imp 7989 86
+ 653 210
+ 7991 3406
+ 7992 268
+ 7993 3360
s 7994
+ 7995 0
+ 285 209
+ 7997 210
+ 7998 258
+ 7999 7953
= 7996 8000
imp 8001 86
all 8002
imp 8003 86
+ 8000 0
= 8005 8
imp 8006 86
all 8007
imp 8008 86
= 7996 8
imp 8010 86
all 8011
imp 8012 86
imp 8009 8013
imp 8004 8014
+ 6039 209
+ 8016 3814
+ 8017 3258
+ 99 258
+ 8018 8019
s 8020
+ 8021 0
= 8022 20
imp 8023 86
all 8024
imp 8025 86
= 8022 8
imp 8027 86
all 8028
imp 8029 86
imp 95 8030
imp 8026 8031
all 8032
+ 45 114
+ 8034 99
+ 8035 210
s 3313
+ 8036 8037
s 7976
spec 112 8039 237
spec 8033 8038 8040
spec 8015 7976 8041
+ 8039 1
= 8043 8038
spec 7988 1 237
+ 7967 1
= 8046 0
= 0 7981
= 7981 0
+ 58 6690
+ 418 462
+ 405 8051
+ 202 8052
+ 395 8053
+ 51 8054
+ 8050 8055
+ 6690 8054
= 8057 3457
+ 456 1607
+ 437 8059
+ 418 8060
+ 405 8061
+ 396 8062
+ 6700 8063
= 8064 3486
+ 58 6700
+ 51 8063
+ 8066 8067
= 8068 3491
imp 8065 8069
imp 417 8070
+ 474 6136
+ 456 8072
+ 437 8073
+ 418 8074
+ 397 8075
+ 6713 8076
= 8077 8
+ 58 6713
+ 51 8076
+ 8079 8080
= 8081 450
imp 8078 8082
imp 417 8083
all 8084
+ 3502 6150
+ 474 8086
+ 456 8087
+ 437 8088
+ 422 8089
+ 6727 8090
= 8091 8
+ 58 6727
+ 51 8090
+ 8093 8094
= 8095 220
imp 8092 8096
imp 455 8097
all 8098
all 8099
+ 58 6742
+ 8101 481
= 8102 220
imp 6744 8103
imp 455 8104
all 8105
all 8106
all 8107
spec 497 6690 510
spec 8108 8054 8109
spec 8100 54 8110
spec 8085 3457 8111
spec 8071 0 8112
mp 417 8113 516
+ 6689 8053
= 8115 3456
+ 6699 8062
= 8117 3485
+ 58 8062
+ 6763 8119
= 8120 3572
imp 8118 8121
imp 521 8122
+ 6712 8075
= 8124 8
+ 58 8075
+ 6771 8126
= 8127 450
imp 8125 8128
imp 521 8129
all 8130
+ 6726 8089
= 8132 8
+ 58 8089
+ 6780 8134
= 8135 220
imp 8133 8136
imp 540 8137
all 8138
all 8139
spec 6797 8053 6798
spec 8140 54 8141
spec 8131 3456 8142
spec 8123 8 8143
mp 521 8144 589
+ 6688 8052
= 8146 3455
+ 6698 8061
= 8148 3484
+ 51 8061
+ 6808 8150
= 8151 3618
imp 8149 8152
imp 417 8153
+ 6711 8074
= 8155 8
+ 51 8074
+ 6815 8157
= 8158 450
imp 8156 8159
imp 417 8160
all 8161
+ 6725 8088
= 8163 8
+ 51 8088
+ 6823 8165
= 8166 220
imp 8164 8167
imp 455 8168
all 8169
all 8170
spec 6839 8052 6840
spec 8171 54 8172
spec 8162 3455 8173
spec 8154 20 8174
mp 417 8175 516
+ 6687 8051
= 8177 1595
+ 6697 8060
= 8179 1609
+ 51 8060
+ 6850 8181
= 8182 1612
imp 8180 8183
imp 417 8184
+ 6710 8073
= 8186 8
+ 51 8073
+ 6857 8188
= 8189 450
imp 8187 8190
imp 417 8191
all 8192
+ 6724 8087
= 8194 8
+ 51 8087
+ 6865 8196
= 8197 220
imp 8195 8198
imp 455 8199
all 8200
all 8201
spec 6881 8051 6882
spec 8202 54 8203
spec 8193 1595 8204
spec 8185 99 8205
mp 417 8206 516
= 541 1594
+ 476 8059
= 8209 1608
+ 51 8059
+ 6888 8211
= 8212 1653
imp 8210 8213
imp 417 8214
+ 3856 8072
= 8216 8
+ 51 8072
+ 6893 8218
= 8219 450
imp 8217 8220
imp 417 8221
all 8222
+ 3876 8086
= 8224 8
+ 51 8086
+ 6899 8226
= 8227 220
imp 8225 8228
imp 455 8229
all 8230
all 8231
spec 6913 462 6914
spec 8232 54 8233
spec 8223 1594 8234
spec 8215 114 8235
mp 417 8236 516
= 611 461
+ 475 1607
= 8239 1607
+ 51 1607
+ 623 8241
= 8242 1694
imp 8240 8243
imp 417 8244
+ 3855 6136
= 8246 8
+ 51 6136
+ 4105 8248
= 8249 450
imp 8247 8250
imp 417 8251
all 8252
+ 3875 6150
= 8254 8
+ 51 6150
+ 4114 8256
= 8257 220
imp 8255 8258
imp 455 8259
all 8260
all 8261
spec 4131 461 4132
spec 8262 54 8263
spec 8253 461 8264
spec 8245 210 8265
mp 417 8266 516
spec 642 209 665
mp 521 8268 589
mp 521 8269 589
mp 8238 8267 8270
mp 8208 8237 8271
mp 8178 8207 8272
mp 8147 8176 8273
mp 8116 8145 8274
mp 8058 8114 8275
= 8037 8055
= 8036 8050
+ 395 6700
= 7980 8279
= 7946 0
+ 8279 0
= 7981 8282
imp 8281 8283
imp 8280 8284
= 7999 8
= 7953 0
= 8000 11
imp 8287 8288
imp 8286 8289
all 8290
+ 316 258
+ 8292 209
+ 8293 268
= 8294 8
+ 8294 20
= 8296 11
imp 190 8297
imp 8295 8298
all 8299
all 8300
spec 197 8036 237
spec 8301 8037 8302
spec 8291 8050 8303
spec 8285 8055 8304
= 7980 0
+ 58 6953
+ 8307 4917
+ 58 6960
+ 8309 4930
= 8310 8066
imp 6962 8311
imp 417 8312
+ 58 6970
+ 8314 4942
= 8315 450
imp 6972 8316
imp 417 8317
all 8318
+ 58 6981
+ 8320 4955
= 8321 220
imp 6983 8322
imp 455 8323
all 8324
all 8325
+ 58 6994
+ 8327 481
= 8328 220
imp 6996 8329
imp 455 8330
all 8331
all 8332
all 8333
spec 497 6953 510
spec 8334 4916 8335
spec 8326 54 8336
spec 8319 6690 8337
spec 8313 0 8338
mp 417 8339 516
mp 6957 8340 7169
= 8035 8307
+ 395 6960
= 7979 8343
+ 8343 0
= 7980 8345
imp 5998 8346
imp 8344 8347
= 7998 8
= 7999 11
imp 4151 8350
imp 8349 8351
all 8352
= 8293 8
+ 8293 20
= 8355 11
imp 190 8356
imp 8354 8357
all 8358
all 8359
spec 197 8035 237
spec 8360 210 8361
spec 8353 8307 8362
spec 8348 4917 8363
= 7979 0
+ 58 7196
+ 8366 4497
+ 58 7202
+ 8368 4508
= 8369 8309
imp 7204 8370
imp 417 8371
+ 58 7211
+ 8373 4520
= 8374 450
imp 7213 8375
imp 417 8376
all 8377
+ 58 7221
+ 8379 4533
= 8380 220
imp 7223 8381
imp 455 8382
all 8383
all 8384
+ 58 7233
+ 8386 481
= 8387 220
imp 7235 8388
imp 455 8389
all 8390
all 8391
all 8392
spec 497 7196 510
spec 8393 4496 8394
spec 8385 54 8395
spec 8378 6953 8396
spec 8372 0 8397
mp 417 8398 516
mp 7200 8399 7394
= 8034 8366
+ 395 7202
= 7978 8402
+ 8402 0
= 7979 8404
imp 892 8405
imp 8403 8406
= 7997 8
= 7998 11
imp 1454 8409
imp 8408 8410
all 8411
= 8292 8
+ 8292 20
= 8414 11
imp 190 8415
imp 8413 8416
all 8417
all 8418
spec 197 8034 237
spec 8419 99 8420
spec 8412 8366 8421
spec 8407 4497 8422
= 7978 0
+ 58 4919
+ 8425 5802
+ 58 4927
+ 8427 5810
= 8428 8368
imp 7421 8429
imp 417 8430
+ 58 4939
+ 8432 5819
= 8433 450
imp 7427 8434
imp 417 8435
all 8436
+ 58 4952
+ 8438 5829
= 8439 220
imp 7434 8440
imp 455 8441
all 8442
all 8443
+ 58 7442
+ 8445 481
= 8446 220
imp 7444 8447
imp 455 8448
all 8449
all 8450
all 8451
spec 497 4919 510
spec 8452 5438 8453
spec 8444 54 8454
spec 8437 7196 8455
spec 8431 0 8456
mp 417 8457 516
mp 7419 8458 7528
= 45 8425
+ 395 4927
= 278 8461
+ 8461 0
= 7978 8463
imp 1454 8464
imp 8462 8465
= 7997 11
imp 5998 8467
imp 681 8468
all 8469
spec 693 114 694
spec 8470 8425 8471
spec 8466 5802 8472
+ 5801 4920
+ 5800 4919
= 8475 4919
+ 5806 4927
= 8477 4927
+ 5809 4931
= 8479 8427
imp 8478 8480
imp 417 8481
+ 5815 4939
= 8483 8
+ 5818 4943
= 8485 450
imp 8484 8486
imp 417 8487
all 8488
+ 5825 4952
= 8490 8
+ 5828 4956
= 8492 220
imp 8491 8493
imp 455 8494
all 8495
all 8496
spec 5846 4919 5847
spec 8497 54 8498
spec 8489 4919 8499
spec 8482 0 8500
mp 417 8501 516
+ 4493 4918
= 8503 4918
+ 4502 4926
= 8505 4926
+ 5857 4987
= 8507 4987
imp 8506 8508
imp 759 8509
+ 4514 4938
= 8511 8
+ 5864 4995
= 8513 771
imp 8512 8514
imp 759 8515
all 8516
+ 4527 4951
= 8518 8
+ 5872 5004
= 8520 220
imp 8519 8521
imp 776 8522
all 8523
all 8524
spec 5886 4918 5887
spec 8525 1 8526
spec 8517 4918 8527
spec 8510 8 8528
mp 759 8529 810
+ 4492 4492
= 8531 4492
+ 4501 4501
= 8533 4501
+ 4608 5032
= 8535 5032
imp 8534 8536
imp 521 8537
+ 4513 4513
= 8539 8
+ 4615 5040
= 8541 450
imp 8540 8542
imp 521 8543
all 8544
+ 4526 4526
= 8546 8
+ 4623 5049
= 8548 220
imp 8547 8549
imp 540 8550
all 8551
all 8552
+ 4632 554
= 8554 220
imp 4631 8555
imp 540 8556
all 8557
all 8558
all 8559
spec 570 4492 583
spec 8560 4492 8561
spec 8553 54 8562
spec 8545 4492 8563
spec 8538 20 8564
mp 521 8565 589
+ 4650 4650
= 8567 4650
imp 4649 8568
imp 759 8569
+ 4657 4657
= 8571 771
imp 4656 8572
imp 759 8573
all 8574
+ 4665 4665
= 8576 220
imp 4664 8577
imp 776 8578
all 8579
all 8580
spec 5950 727 5951
spec 8581 1 8582
spec 8575 727 8583
spec 8570 99 8584
mp 759 8585 810
mp 4647 8586 4743
mp 8532 8566 8587
mp 8504 8530 8588
mp 8476 8502 8589
= 278 5994
imp 887 8591
imp 5993 8592
spec 896 5801 898
spec 8593 4920 8594
mp 5991 8595 6034
mp 5163 8596 5321
subst 304 8474 8425 8590 8597
mp 8460 8473 8598
mp 5990 8599 6113
subst 8424 8426 8366 8459 8600
mp 8401 8423 8601
mp 4748 8602 4911
subst 8365 8367 8307 8400 8603
mp 8342 8364 8604
mp 5164 8605 5276
subst 8306 8308 8050 8341 8606
mp 8278 8305 8607
+ 54 3313
+ 54 3328
= 8610 0
+ 5435 6693
+ 5434 6692
= 8613 8054
+ 5445 6701
= 8615 8063
+ 5451 6705
= 8617 8067
imp 8616 8618
imp 759 8619
+ 5460 6714
= 8621 8
+ 5467 6718
= 8623 771
imp 8622 8624
imp 759 8625
all 8626
+ 5477 6728
= 8628 8
+ 5484 6732
= 8630 220
imp 8629 8631
imp 776 8632
all 8633
all 8634
spec 6475 6692 6476
spec 8635 1 8636
spec 8627 8054 8637
spec 8620 0 8638
mp 759 8639 810
+ 5433 3834
= 8641 8053
+ 5444 3845
= 8643 8062
+ 5518 6764
= 8645 8119
imp 8644 8646
imp 521 8647
+ 5459 3864
= 8649 8
+ 5526 6772
= 8651 450
imp 8650 8652
imp 521 8653
all 8654
+ 5476 3884
= 8656 8
+ 5535 6781
= 8658 220
imp 8657 8659
imp 540 8660
all 8661
all 8662
spec 6514 3834 6515
spec 8663 54 8664
spec 8655 8053 8665
spec 8648 8 8666
mp 521 8667 589
+ 5432 3833
= 8669 8052
+ 5443 3844
= 8671 8061
+ 5563 3969
= 8673 8150
imp 8672 8674
imp 759 8675
+ 5458 3863
= 8677 8
+ 5571 3977
= 8679 771
imp 8678 8680
imp 759 8681
all 8682
+ 5475 3883
= 8684 8
+ 5580 3986
= 8686 220
imp 8685 8687
imp 776 8688
all 8689
all 8690
spec 5597 3833 5598
spec 8691 1 8692
spec 8683 8052 8693
spec 8676 20 8694
mp 759 8695 810
+ 1059 1317
= 8697 8051
+ 1075 3843
= 8699 8060
+ 1078 4013
= 8701 8181
imp 8700 8702
imp 759 8703
+ 5457 3862
= 8705 8
+ 5614 4021
= 8707 771
imp 8706 8708
imp 759 8709
all 8710
+ 5474 3882
= 8712 8
+ 5623 4030
= 8714 220
imp 8713 8715
imp 776 8716
all 8717
all 8718
spec 5640 1317 5641
spec 8719 1 8720
spec 8711 8051 8721
spec 8704 99 8722
mp 759 8723 810
= 1111 462
+ 1074 1922
= 8726 8059
+ 1123 4056
= 8728 8211
imp 8727 8729
imp 759 8730
+ 3504 3861
= 8732 8
+ 5657 4064
= 8734 771
imp 8733 8735
imp 759 8736
all 8737
+ 3527 3881
= 8739 8
+ 5666 4073
= 8741 220
imp 8740 8742
imp 776 8743
all 8744
all 8745
+ 5676 481
= 8747 220
imp 5675 8748
imp 776 8749
all 8750
all 8751
all 8752
spec 803 1058 804
spec 8753 1061 8754
spec 8746 1 8755
spec 8738 462 8756
spec 8731 114 8757
mp 759 8758 810
+ 1168 2004
= 8760 8241
imp 6630 8761
imp 759 8762
+ 3758 4106
= 8764 771
imp 6636 8765
imp 759 8766
all 8767
+ 3767 4115
= 8769 220
imp 6643 8770
imp 776 8771
all 8772
all 8773
spec 5721 1060 5722
spec 8774 1 8775
spec 8768 461 8776
spec 8763 210 8777
mp 759 8778 810
mp 6628 8779 6665
mp 8725 8759 8780
mp 8698 8724 8781
mp 8670 8696 8782
mp 8642 8668 8783
mp 8614 8640 8784
= 8610 5742
imp 3348 8786
imp 5740 8787
+ 54 3338
= 8789 11
imp 6934 8790
imp 1226 8791
all 8792
spec 1238 3313 1239
spec 8793 5435 8794
spec 8788 6693 8795
mp 5738 8796 5798
mp 6925 8797 7737
subst 8611 8612 8055 8785 8798
spec 200 3313 237
subst 8281 8609 8055 8799 8800
mp 8277 8608 8801
subst 8049 8056 3458 8276 8802
refl 8038
law 8804
subst 8048 8038 3458 8803 8805
+ 51 5800
+ 3458 8807
+ 51 5806
+ 3491 8809
= 8810 3491
imp 6130 8811
imp 417 8812
+ 58 6141
+ 51 5815
+ 8814 8815
= 8816 450
imp 6143 8817
imp 417 8818
all 8819
+ 58 6155
+ 51 5825
+ 8821 8822
= 8823 220
imp 6157 8824
imp 455 8825
all 8826
all 8827
+ 58 6170
+ 8829 481
= 8830 220
imp 6172 8831
imp 455 8832
all 8833
all 8834
all 8835
spec 497 3457 510
spec 8836 5800 8837
spec 8828 54 8838
spec 8820 3457 8839
spec 8813 0 8840
mp 417 8841 516
mp 6128 8842 6396
= 1 8807
= 8039 3458
+ 395 3486
= 7967 8846
+ 8846 0
= 8046 8848
imp 1742 8849
imp 8847 8850
= 7995 8
+ 7995 1
= 8853 11
imp 1742 8854
imp 8852 8855
all 8856
= 8021 8
+ 8021 20
= 8859 11
imp 190 8860
imp 8858 8861
all 8862
all 8863
spec 197 8039 237
spec 8864 1 8865
spec 8857 3458 8866
spec 8851 8807 8867
= 7967 0
+ 54 7976
+ 54 7966
= 8871 0
+ 58 6428
+ 5435 8873
+ 58 6436
+ 5451 8875
= 8876 3491
imp 6438 8877
imp 521 8878
+ 58 6447
+ 5467 8880
= 8881 450
imp 6449 8882
imp 521 8883
all 8884
+ 58 6459
+ 5484 8886
= 8887 220
imp 6461 8888
imp 540 8889
all 8890
all 8891
spec 5507 6428 5508
spec 8892 54 8893
spec 8885 3457 8894
spec 8879 0 8895
mp 521 8896 589
mp 6432 8897 6670
= 7976 8873
= 7966 0
= 8871 5742
imp 8900 8901
imp 5740 8902
= 7994 0
+ 54 7994
= 8905 11
imp 8904 8906
imp 1226 8907
all 8908
spec 1238 7976 1239
spec 8909 5435 8910
spec 8903 8873 8911
mp 5738 8912 5798
+ 3465 5439
+ 3464 5438
= 8915 6428
+ 3478 5448
= 8917 6436
+ 3488 5452
= 8919 8875
imp 8918 8920
imp 521 8921
+ 3501 5464
= 8923 8
+ 3511 5468
= 8925 450
imp 8924 8926
imp 521 8927
all 8928
+ 3524 5481
= 8930 8
+ 3534 5485
= 8932 220
imp 8931 8933
imp 540 8934
all 8935
all 8936
spec 3558 5438 3559
spec 8937 54 8938
spec 8929 6428 8939
spec 8922 0 8940
mp 521 8941 589
+ 3463 5437
= 8943 6427
+ 3477 5447
= 8945 6435
+ 3569 5519
= 8947 6486
imp 8946 8948
imp 417 8949
+ 3500 5463
= 8951 8
+ 3578 5527
= 8953 450
imp 8952 8954
imp 417 8955
all 8956
+ 3523 5480
= 8958 8
+ 3587 5536
= 8960 220
imp 8959 8961
imp 455 8962
all 8963
all 8964
spec 3604 5437 3605
spec 8965 54 8966
spec 8957 6427 8967
spec 8950 8 8968
mp 417 8969 516
+ 3462 5436
= 8971 6426
+ 3476 5446
= 8973 6434
+ 3615 5564
= 8975 6525
imp 8974 8976
imp 417 8977
+ 3499 5462
= 8979 8
+ 3624 5572
= 8981 450
imp 8980 8982
imp 417 8983
all 8984
+ 3522 5479
= 8986 8
+ 3633 5581
= 8988 220
imp 8987 8989
imp 455 8990
all 8991
all 8992
spec 3650 5436 3651
spec 8993 54 8994
spec 8985 6426 8995
spec 8978 20 8996
mp 417 8997 516
+ 3461 1316
= 8999 1794
+ 3475 1328
= 9001 6433
+ 3661 1331
= 9003 6563
imp 9002 9004
imp 417 9005
+ 3498 5461
= 9007 8
+ 3669 5615
= 9009 450
imp 9008 9010
imp 417 9011
all 9012
+ 3521 5478
= 9014 8
+ 3678 5624
= 9016 220
imp 9015 9017
imp 455 9018
all 9019
all 9020
spec 3695 1316 3696
spec 9021 54 9022
spec 9013 1794 9023
spec 9006 99 9024
mp 417 9025 516
+ 1793 726
= 9027 1793
+ 3474 738
= 9029 3474
+ 3706 1374
= 9031 6601
imp 9030 9032
imp 521 9033
+ 3497 4199
= 9035 8
+ 3714 5658
= 9037 450
imp 9036 9038
imp 521 9039
all 9040
+ 3520 4216
= 9042 8
+ 3723 5667
= 9044 220
imp 9043 9045
imp 540 9046
all 9047
all 9048
spec 3740 726 3741
spec 9049 54 9050
spec 9041 1793 9051
spec 9034 114 9052
mp 521 9053 589
= 1994 1060
+ 1921 475
= 9056 1921
+ 3750 838
= 9058 3750
imp 9057 9059
imp 417 9060
+ 3496 3855
= 9062 8
+ 3757 4437
= 9064 450
imp 9063 9065
imp 417 9066
all 9067
+ 3519 3875
= 9069 8
+ 3766 4445
= 9071 220
imp 9070 9072
imp 455 9073
all 9074
all 9075
spec 3783 457 3784
spec 9076 54 9077
spec 9068 1060 9078
spec 9061 210 9079
mp 417 9080 516
spec 2021 209 2041
mp 417 9082 516
mp 759 9083 810
mp 9055 9081 9084
mp 9028 9054 9085
mp 9000 9026 9086
mp 8972 8998 9087
mp 8944 8970 9088
mp 8916 8942 9089
= 7975 3465
= 7965 3801
= 7966 3804
imp 5741 9093
imp 9092 9094
= 7993 8
= 7994 11
imp 5746 9097
imp 9096 9098
all 9099
= 8018 8
+ 8018 20
= 9102 11
imp 190 9103
imp 9101 9104
all 9105
all 9106
spec 197 7975 237
spec 9107 3285 9108
spec 9100 3465 9109
spec 9095 5439 9110
= 7965 0
= 7974 3832
= 7964 4149
= 7965 4152
imp 4151 9115
imp 9114 9116
= 7992 8
= 7993 11
imp 4157 9119
imp 9118 9120
all 9121
= 8017 8
+ 8017 20
= 9124 11
imp 190 9125
imp 9123 9126
all 9127
all 9128
spec 197 7974 237
spec 9129 209 9130
spec 9122 3832 9131
spec 9117 3836 9132
= 7964 0
= 7973 4177
= 7963 4477
= 7964 4480
imp 4479 9137
imp 9136 9138
= 7991 8
= 7992 11
imp 4484 9141
imp 9140 9142
all 9143
= 8016 8
+ 8016 20
= 9146 11
imp 190 9147
imp 9145 9148
all 9149
all 9150
spec 197 7973 237
spec 9151 2763 9152
spec 9144 4177 9153
spec 9139 4181 9154
= 7963 0
= 1471 4495
= 963 4750
= 7963 4752
imp 892 9159
imp 9158 9160
= 7991 11
imp 1454 9162
imp 654 9163
all 9164
= 6039 8
+ 6039 20
= 9167 11
imp 190 9168
imp 9166 9169
all 9170
all 9171
spec 197 1471 237
spec 9172 99 9173
spec 9165 4495 9174
spec 9161 4497 9175
+ 8807 4495
+ 5800 4494
= 9178 4494
+ 5806 4503
= 9180 4503
+ 8809 4507
= 9182 4507
imp 9181 9183
imp 759 9184
+ 5815 4515
= 9186 8
+ 8815 4519
= 9188 771
imp 9187 9189
imp 759 9190
all 9191
+ 5825 4528
= 9193 8
+ 8822 4532
= 9195 220
imp 9194 9196
imp 776 9197
all 9198
all 9199
+ 51 5836
+ 9201 481
= 9202 220
imp 5838 9203
imp 776 9204
all 9205
all 9206
all 9207
spec 803 5800 804
spec 9208 4494 9209
spec 9200 1 9210
spec 9192 4494 9211
spec 9185 0 9212
mp 759 9213 810
+ 4493 4493
= 9215 4493
+ 4502 4502
= 9217 4502
+ 5857 4563
= 9219 4563
imp 9218 9220
imp 521 9221
+ 4514 4514
= 9223 8
+ 5864 4571
= 9225 450
imp 9224 9226
imp 521 9227
all 9228
+ 4527 4527
= 9230 8
+ 5872 4580
= 9232 220
imp 9231 9233
imp 540 9234
all 9235
all 9236
+ 5879 554
= 9238 220
imp 4589 9239
imp 540 9240
all 9241
all 9242
all 9243
spec 570 4493 583
spec 9244 4493 9245
spec 9237 54 9246
spec 9229 4493 9247
spec 9222 8 9248
mp 521 9249 589
+ 4608 4608
= 9251 4608
imp 8534 9252
imp 759 9253
+ 4615 4615
= 9255 771
imp 8540 9256
imp 759 9257
all 9258
+ 4623 4623
= 9260 220
imp 8547 9261
imp 776 9262
all 9263
all 9264
spec 4639 4492 4640
spec 9265 1 9266
spec 9259 4492 9267
spec 9254 20 9268
mp 759 9269 810
mp 8532 9270 8587
mp 9216 9250 9271
mp 9179 9214 9272
+ 404 5806
= 1 9274
+ 9274 0
= 963 9276
imp 190 9277
imp 9275 9278
= 653 11
imp 887 9280
imp 3064 9281
all 9282
spec 3069 8 3070
spec 9283 8807 9284
spec 9279 4495 9285
= 1 5800
spec 2079 5800 2080
= 1 4493
spec 2084 4493 2085
= 1 4492
spec 2089 4492 2090
= 1 727
spec 2094 727 2095
= 1 726
= 1 1274
imp 1742 9296
spec 5769 1 5770
spec 9297 726 9298
= 1 457
= 1 5766
imp 1742 9301
spec 5779 1 5780
spec 9302 457 9303
= 1 5776
imp 1742 9305
spec 5788 1 5789
spec 9306 1 9307
mp 2092 9308 2098
mp 9300 9304 9309
mp 9295 9299 9310
mp 9293 9294 9311
mp 9291 9292 9312
mp 9289 9290 9313
mp 9287 9288 9314
mp 8844 9286 9315
mp 4749 9316 4852
subst 3045 9177 4495 9273 9317
mp 9157 9176 9318
mp 4748 9319 4911
subst 9156 4498 4177 4747 9320
mp 9135 9155 9321
mp 4475 9322 5323
subst 9134 4182 3832 4474 9323
mp 9113 9133 9324
mp 4147 9325 5425
subst 9112 3837 3465 4146 9326
mp 9091 9111 9327
mp 5737 9328 6115
subst 8900 8914 8873 9090 9329
mp 8899 8913 9330
subst 8872 8874 3458 8898 9331
spec 200 7976 237
subst 8869 8870 3458 9332 9333
mp 8845 8868 9334
mp 8844 9335 9315
subst 8047 8808 3458 8843 9336
subst 8047 3458 8038 8806 9337
mp 8044 8045 9338
intro 9339
mp 7990 8042 9340
+ 7980 0
= 9342 7965
imp 9343 86
all 9344
imp 9345 86
+ 7999 0
= 9347 7993
imp 9348 86
all 9349
imp 9350 86
+ 7993 8
= 8005 9352
imp 9353 86
all 9354
imp 9355 86
imp 7958 9356
imp 9351 9357
+ 8294 0
= 9359 8018
imp 9360 86
all 9361
imp 9362 86
+ 8296 0
+ 8018 8
= 9364 9365
imp 9366 86
all 9367
imp 9368 86
imp 95 9369
imp 9363 9370
all 9371
+ 369 268
+ 9373 258
+ 9374 3258
+ 9375 0
= 9376 99
imp 9377 86
all 9378
imp 9379 86
+ 9375 20
+ 9381 0
= 9382 122
imp 9383 86
all 9384
imp 9385 86
imp 95 9386
imp 9380 9387
all 9388
all 9389
spec 131 8036 237
spec 9390 7975 9391
spec 9372 8037 9392
spec 9358 3285 9393
= 2859 258
imp 9395 86
all 9396
imp 9397 86
+ 7979 0
= 9399 7964
imp 9400 86
all 9401
imp 9402 86
+ 7998 0
= 9404 7992
imp 9405 86
all 9406
imp 9407 86
= 7804 8
imp 9409 86
all 9410
imp 9411 86
+ 7992 8
= 9347 9413
imp 9414 86
all 9415
imp 9416 86
imp 9412 9417
imp 9408 9418
+ 8293 0
= 9420 8017
imp 9421 86
all 9422
imp 9423 86
+ 8355 0
+ 8017 8
= 9425 9426
imp 9427 86
all 9428
imp 9429 86
imp 95 9430
imp 9424 9431
all 9432
+ 9374 0
= 9434 99
imp 9435 86
all 9436
imp 9437 86
+ 9374 20
+ 9439 0
= 9440 122
imp 9441 86
all 9442
imp 9443 86
imp 95 9444
imp 9438 9445
all 9446
all 9447
spec 131 8035 237
spec 9448 7974 9449
spec 9433 210 9450
spec 9419 209 9451
= 115 3388
imp 9453 86
all 9454
imp 9455 86
+ 7978 0
= 9457 7963
imp 9458 86
all 9459
imp 9460 86
+ 7997 0
= 9462 7991
imp 9463 86
all 9464
imp 9465 86
+ 7991 8
= 9404 9467
imp 9468 86
all 9469
imp 9470 86
imp 2752 9471
imp 9466 9472
+ 8292 0
= 9474 8016
imp 9475 86
all 9476
imp 9477 86
+ 8414 0
+ 8016 8
= 9479 9480
imp 9481 86
all 9482
imp 9483 86
imp 95 9484
imp 9478 9485
all 9486
+ 9373 0
= 9488 99
imp 9489 86
all 9490
imp 9491 86
+ 9373 20
+ 9493 0
= 9494 122
imp 9495 86
all 9496
imp 9497 86
imp 95 9498
imp 9492 9499
all 9500
all 9501
spec 131 8034 237
spec 9502 7973 9503
spec 9487 99 9504
spec 9473 2763 9505
= 2748 114
imp 9507 86
all 9508
imp 9509 86
= 291 963
imp 9511 86
all 9512
imp 9513 86
= 286 653
imp 9515 86
all 9516
imp 9517 86
+ 653 8
= 9462 9519
imp 9520 86
all 9521
imp 9522 86
imp 2863 9523
imp 9518 9524
= 2120 6039
imp 9526 86
all 9527
imp 9528 86
+ 6039 8
= 2125 9530
imp 9531 86
all 9532
imp 9533 86
imp 95 9534
imp 9529 9535
all 9536
spec 2147 1471 2148
spec 9537 114 9538
spec 9525 99 9539
= 286 1471
imp 9541 86
all 9542
imp 9543 86
imp 2163 9544
imp 3091 9545
spec 3108 20 3109
spec 9546 8 9547
spec 96 1 2183
mp 148 9549 237
mp 2875 9548 9550
spec 2187 8 2188
refl 8
law 9553
subst 2837 8 20 237 9554
mp 40 9552 9555
mp 104 9551 9556
mp 9514 9540 9557
= 114 99
imp 1454 2863
spec 97 114 237
spec 9560 99 9561
subst 7927 99 114 237 7929
mp 9559 9562 9563
mp 9510 9558 9564
mp 9461 9506 9565
spec 2786 2763 2787
mp 3296 9567 237
mp 9456 9566 9568
mp 9403 9452 9569
= 210 209
imp 5998 9412
spec 97 210 237
spec 9572 209 9573
= 0 258
refl 209
law 9576
subst 9575 209 210 237 9577
mp 9571 9574 9578
mp 9398 9570 9579
mp 9346 9394 9580
mp 7951 9581 237
mp 7986 9341 9582
mp 7972 7977 9583
intro 9584
mp 7952 7962 9585
mp 3332 7945 9586
intro 9587
intro 9588
intro 9589
intro 9590
intro 9591
gen 9592
gen 9593
gen 9594
gen 9595
gen 9596
gen 9597
gen 9598
spec 3325 217 9599
spec 3311 3202 9600
spec 3295 234 9601
spec 3276 3200 9602
spec 3257 210 9603
spec 3238 8 9604
spec 3221 114 9605
mp 231 9606 237
mp 2836 9607 237
mp 3201 9608 237
mp 3204 9609 237
mp 3205 9610 237
intro 9611
subst 2814 0 20 237 2816
mp 3205 9612 9613
intro 9614
= 3208 0
* 20 210
+ 9617 210
= 0 3211
+ 0 209
= 3211 9620
* 0 209
= 215 9622
spec 69 210 237
spec 9623 20 9624
refl 3203
law 9626
subst 9621 3202 9617 9625 9627
subst 9619 3203 9618 9628 9627
* 210 1233
* 209 1198
= 9631 0
+ 210 9617
= 2859 9620
spec 18 210 237
spec 9634 9617 9635
* 210 54
+ 9637 3202
* 209 54
+ 9639 3210
= 9640 0
+ 210 3202
+ 209 3210
= 9643 2859
refl 9642
law 9645
subst 9644 3202 9617 9625 9646
+ 0 3210
= 9640 9648
spec 56 210 237
refl 9638
law 9651
subst 9649 9637 210 9650 9652
subst 9641 9642 9633 9647 9653
* 209 199
+ 9639 215
= 9655 9656
* 258 11
* 258 8
* 258 0
+ 9659 9660
= 9658 9661
all 9662
spec 77 210 237
spec 9663 54 9664
spec 9657 20 9665
subst 9632 9638 9633 9654 9666
subst 9632 9633 9618 9636 9667
= 3208 215
+ 0 99
= 100 9670
spec 18 20 237
spec 9671 54 9672
refl 3200
law 9674
subst 9669 2906 1233 9673 9675
subst 9616 9630 9618 9668 9676
subst 9616 9618 3203 9629 9677
mp 3204 9615 9678
intro 9679
subst 9669 2906 99 237 9675
mp 3201 9680 9681
intro 9682
mp 2837 237 237
intro 9684
intro 9685
mp 2839 237 9686
intro 9687
dne 9688
mp 2837 9683 9689
intro 9690
mp 2836 237 237
intro 9692
intro 9693
mp 2839 237 9694
intro 9695
dne 9696
mp 2836 9691 9697
intro 9698
mp 2841 237 237
intro 9700
intro 9701
mp 2844 237 9702
intro 9703
dne 9704
mp 231 9705 237
mp 2840 9699 9706
intro 9707
= 20 1
imp 3193 9709
imp 3198 3199
imp 9711 86
imp 9710 9712
mp 9711 237 237
intro 9714
intro 9715
mp 9713 237 9716
intro 9717
dne 9718
mp 3198 9719 237
mp 3199 9708 9720
intro 9721
= 115 1
imp 9723 86
all 9724
imp 9725 86
imp 9726 86
imp 2752 86
= 10 210
imp 9729 86
all 9730
imp 9731 86
imp 9728 9732
spec 183 99 237
spec 9733 1 9734
spec 2876 99 3184
mp 9726 9736 237
mp 3193 237 9737
intro 9738
mp 9727 9735 9739
mp 3198 9722 9740
intro 9741
imp 231 3194
imp 9743 86
mp 231 237 237
mp 3193 9745 237
intro 9746
mp 9744 237 9747
intro 9748
mp 3194 9742 9749
mp 236 237 9750
intro 9751
mp 232 3192 9752
intro 9753
dne 9754
intro 9755
intro 9756
intro 9757
gen 9758
gen 9759
gen 9760
gen 9761
gen 9762
gen 9763
intro 9764
+ 9659 210
+ 249 114
+ 9766 9767
= 9768 0
* 211 0
+ 9770 213
+ 258 209
* 9772 8
+ 210 114
+ 9773 9774
= 9775 0
+ 73 213
* 99 8
+ 9778 9774
+ 9778 0
= 9779 9780
refl 9777
law 9782
subst 9781 213 8 237 9783
+ 67 9774
= 9775 9785
refl 9771
law 9787
subst 9786 211 20 237 9788
subst 9776 9777 220 9784 9789
* 0 210
+ 99 114
+ 9622 9792
+ 9791 9793
= 0 9775
+ 9791 9622
+ 9796 9792
* 8 209
* 8 258
+ 9798 9799
+ 9800 0
+ 9799 0
+ 9798 9802
= 9801 9803
* 20 258
+ 9805 8
+ 9806 0
+ 9805 11
= 9807 9808
all 9809
spec 26 9791 237
spec 9810 9622 9811
spec 9804 9792 9812
+ 9796 213
+ 9800 9774
= 9815 9801
+ 0 210
= 2748 9817
spec 18 114 237
spec 9818 99 9819
refl 9814
law 9821
subst 9816 213 9792 9820 9822
+ 0 9774
= 9775 9824
= 9773 0
+ 210 209
* 9827 0
+ 209 258
* 9829 8
= 9830 0
+ 217 215
+ 249 9659
= 9833 0
+ 9791 215
+ 9798 9659
+ 9798 0
= 9836 9837
* 0 258
= 9660 9839
spec 69 209 237
spec 9840 0 9841
refl 9835
law 9843
subst 9838 215 9622 9842 9844
+ 0 9659
= 9833 9846
spec 9623 0 9624
refl 9832
law 9849
subst 9847 217 9791 9848 9850
subst 9834 9835 9796 9845 9851
* 9829 0
+ 215 9660
= 9853 9854
+ 258 8
* 9856 0
+ 9660 62
= 9857 9858
all 9859
spec 83 210 237
spec 9860 209 9861
spec 9855 0 9862
subst 9831 9832 9796 9852 9863
= 9773 67
+ 0 258
= 7804 9866
spec 18 209 237
spec 9867 210 9868
refl 9770
law 9870
subst 9865 211 9827 9869 9871
subst 9826 9828 9796 9864 9872
subst 9825 9770 9796 9873 9788
subst 9776 9814 9797 9823 9874
subst 9776 9797 9794 9813 9875
subst 9795 9771 9794 9876 9788
+ 9622 114
+ 9791 99
+ 9878 9879
+ 9799 210
+ 9798 114
+ 9881 9882
= 9883 0
+ 9791 9792
+ 9622 9885
+ 9799 9837
= 9887 9803
* 20 268
+ 9889 11
+ 9889 0
+ 8 9891
= 9890 9892
all 9893
spec 37 9622 237
spec 9894 9791 9895
spec 9888 9792 9896
+ 114 9879
+ 9622 9898
+ 210 9882
+ 9799 9900
= 9901 9802
= 9900 0
+ 9791 213
+ 9798 9774
= 9905 9837
refl 9904
law 9907
subst 9906 213 9792 9820 9908
+ 210 9837
+ 9798 2748
= 9910 9911
+ 209 11
+ 8 2859
= 9913 9914
all 9915
spec 37 114 237
spec 9916 9791 9917
spec 9912 99 9918
subst 9903 9904 9885 9909 9919
refl 9899
law 9921
subst 9902 9898 9885 9920 9922
+ 9881 0
+ 9799 2748
= 9924 9925
+ 9889 8
+ 9927 0
= 9928 9890
all 9929
spec 26 9622 237
spec 9930 114 9931
spec 9926 9879 9932
subst 9884 9899 9886 9923 9933
subst 9884 9886 9794 9897 9934
+ 9878 218
+ 9881 9767
= 9937 9924
= 9767 3285
refl 218
law 9940
subst 9939 217 9791 9848 9941
refl 9936
law 9943
subst 9938 218 9879 9942 9944
+ 0 9767
= 9768 9946
= 9766 9817
refl 216
law 9949
subst 9948 215 9622 9842 9950
refl 219
law 9952
subst 9947 216 9878 9951 9953
subst 9769 9936 9880 9945 9954
subst 9769 9880 9794 9935 9955
subst 9769 9794 9771 9877 9956
subst 9769 9771 220 9790 9957
intro 9958
intro 9959
gen 9960
gen 9961
gen 9962
gen 9963
gen 9964
gen 9965
gen 9966
mp 230 9765 9967
intro 9968
+ 405 8
= 0 9970
= 9970 0
spec 6 0 237
= 9970 16
refl 203
law 9975
subst 9974 202 1 930 9976
subst 9972 5 0 9973 9977
subst 9971 203 0 9978 9976
subst 190 0 203 9979 237
intro 9980
gen 9981
gen 9982
gen 9983
mp 208 9969 9984
intro 9985
spec 18 0 237
spec 17 54 9987
s 2
s 1477
= 9990 150
refl 9989
law 9992
subst 9991 2 0 904 9993
addS 0 1
law 9995
subst 2946 9989 150 9994 9996
subst 2945 2935 150 9997 3004
subst 3156 2935 199 9988 9998
gen 9999
mp 201 9986 10000
intro 10001
= 213 0
+ 8 20
+ 20 99
= 10005 28
refl 10004
law 10007
subst 10006 20 0 237 10008
= 213 9670
refl 191
law 10011
subst 10010 99 8 237 10012
subst 10003 10004 11 10009 10013
intro 10014
intro 10015
gen 10016
gen 10017
gen 10018
gen 10019
mp 198 10002 10020
intro 10021
imp 161 86
spec 183 0 237
spec 182 8 10024
mp 10023 10025 237
mp 169 237 10026
intro 10027
dne 10028
intro 10029
gen 10030
gen 10031
mp 188 10022 10032
intro 10033
imp 257 86
spec 172 0 237
spec 171 8 10036
imp 108 86
= 11 99
imp 10039 86
all 10040
imp 10041 86
imp 10038 10042
spec 163 8 237
spec 10043 0 10044
mp 157 10045 237
mp 161 10037 10046
mp 95 237 2783
intro 10048
mp 10035 10047 10049
intro 10050
gen 10051
gen 10052
mp 184 10034 10053
intro 10054
= 134 20
imp 10056 86
all 10057
imp 10058 86
spec 146 8 237
s 99
+ 10061 0
= 10062 20
imp 10063 86
all 10064
imp 10065 86
= 10062 8
imp 10067 86
all 10068
imp 10069 86
imp 95 10070
imp 10066 10071
s 114
+ 10073 0
= 10074 20
imp 10075 86
all 10076
imp 10077 86
= 10074 8
imp 10079 86
all 10080
imp 10081 86
imp 95 10082
imp 10078 10083
all 10084
spec 112 9 237
spec 10085 0 10086
spec 10072 8 10087
imp 190 86
imp 10089 10070
imp 108 10090
spec 172 8 237
spec 10091 0 10092
mp 95 10093 237
mp 165 10094 237
mp 169 10088 10095
mp 161 10096 237
mp 10059 10060 10097
intro 10098
dne 10099
intro 10100
intro 10101
gen 10102
gen 10103
mp 177 10055 10104
intro 10105
spec 155 0 237
mp 149 10107 237
= 10074 99
imp 10109 86
all 10110
imp 10111 86
spec 10110 0 237
+ 10073 8
= 10114 0
= 0 120
refl 122
law 10117
subst 10116 122 20 237 10118
subst 243 20 122 10119 2790
= 10114 115
subst 2837 8 150 237 9554
+ 54 9670
+ 99 150
+ 114 9
= 0 10125
= 10125 0
+ 99 199
+ 114 3153
= 10129 0
+ 54 100
+ 54 2171
= 10132 199
= 115 3285
spec 18 99 237
spec 10134 0 10135
refl 10131
law 10137
subst 10133 100 9670 10136 10138
+ 114 199
+ 54 115
= 10140 10141
+ 210 11
+ 8 2748
= 10143 10144
all 10145
spec 37 99 237
spec 10146 54 10147
spec 10142 0 10148
subst 10130 10131 10123 10139 10149
= 10125 115
refl 10124
law 10152
subst 10151 150 199 9999 10153
subst 10127 10128 10123 10150 10154
subst 10126 10124 10123 10155 10153
+ 1198 0
+ 54 114
+ 10158 8
= 10159 0
+ 10158 0
= 10161 10141
+ 3153 0
+ 54 11
= 10163 10164
all 10165
spec 26 54 237
spec 10166 99 10167
spec 10162 0 10168
subst 10160 10131 10123 10139 10169
= 10114 16
= 10073 0
spec 10134 54 10135
= 0 3223
= 3223 0
s 1521
s 6057
= 10177 150
refl 10176
law 10179
subst 10178 1521 99 1523 10180
addS 99 1
law 10182
subst 10175 10176 10061 10181 10183
refl 3207
law 10185
subst 10174 3207 10061 10184 10186
subst 10172 3207 1198 10173 10187
refl 10062
law 10189
subst 10171 10061 1198 10188 10190
subst 10115 10157 10123 10170 10191
subst 10115 10123 10124 10156 10192
subst 10121 150 8 10122 10193
subst 10115 122 20 10120 10194
mp 10063 10113 10195
intro 10196
mp 10112 237 10197
intro 10198
gen 10199
mp 153 10108 10200
intro 10201
dne 10202
mp 10066 237 10203
intro 10204
= 99 100
subst 257 0 1 237 2781
= 0 1521
refl 973
law 10209
subst 10208 973 20 975 10210
subst 10206 1 0 10207 10211
subst 887 28 8 237 10212
mp 40 237 10213
intro 10214
dne 10215
mp 10066 237 10216
intro 10217
mp 149 10205 10218
intro 10219
dne 10220
mp 10066 237 10221
intro 10222
gen 10223
mp 94 237 10224
intro 10225
dne 10226
intro 10227
intro 10228
gen 10229
gen 10230
mp 173 10106 10231
intro 10232
= 11 133
imp 10234 86
all 10235
imp 10236 86
imp 185 10237
all 10238
imp 163 10239
all 10240
imp 89 86
imp 10242 2875
all 10243
ind 163
spec 89 0 237
mp 89 237 10246
intro 10247
dne 10248
intro 10249
gen 10250
mp 10244 10245 10251
= 28 10061
imp 10253 86
all 10254
imp 10255 86
= 11 10073
imp 10257 86
all 10258
imp 10259 86
spec 140 0 237
spec 139 20 10261
imp 2163 86
= 11 114
imp 10264 86
all 10265
imp 10266 86
imp 10263 10267
spec 10268 0 237
= 10074 9
imp 10270 86
all 10271
imp 10272 86
imp 2163 10273
spec 140 20 237
spec 10274 0 10275
mp 108 10276 237
subst 10082 150 8 10122 10277
mp 10066 237 10278
intro 10279
mp 10038 10269 10280
mp 10042 10262 10281
subst 10260 150 8 10122 10282
mp 10256 237 10283
intro 10284
gen 10285
mp 153 10108 10286
intro 10287
dne 10288
mp 10237 237 10289
intro 10290
= 11 10061
imp 10292 86
all 10293
imp 10294 86
spec 89 9 237
subst 10295 1 0 10207 10296
mp 10237 237 10297
intro 10298
mp 149 10291 10299
intro 10300
dne 10301
intro 10302
gen 10303
intro 10304
gen 10305
mp 10241 10252 10306
mp 164 10233 10307
intro 10308
= 150 1
imp 10310 86
= 9 150
imp 10312 86
all 10313
imp 10314 86
imp 10311 10315
imp 155 10316
all 10317
imp 2092 86
= 1 150
imp 10320 86
all 10321
imp 10322 86
imp 10319 10323
ind 155
mp 2092 237 2098
intro 10326
dne 10327
intro 10328
mp 10324 10325 10329
= 150 150
spec 10313 0 237
mp 10331 10332 3169
intro 10333
intro 10334
intro 10335
gen 10336
mp 10318 10330 10337
mp 156 10309 10338
intro 10339
nz 0
law 10341
+ 8 150
= 10343 1477
+ 0 9
= 10345 2
= 9 1
imp 10346 10347
+ 0 133
= 10349 16
= 133 8
imp 10350 10351
all 10352
spec 49 150 237
spec 10353 1 10354
spec 10348 8 10355
+ 20 9
= 10357 0
+ 133 8
= 10359 0
= 0 973
refl 1477
law 10362
subst 10361 1477 8 1479 10363
subst 10360 8 1477 10364 237
+ 54 16
= 0 10359
+ 1233 8
= 10368 0
+ 54 21
= 10370 199
= 28 45
spec 18 8 237
spec 10372 0 10373
refl 10164
law 10375
subst 10371 11 16 10374 10376
+ 1233 0
+ 54 28
= 10378 10379
spec 10166 8 10167
spec 10380 0 10381
subst 10369 10164 10366 10377 10382
= 10359 16
= 133 0
spec 10372 54 10373
= 0 2906
= 2906 0
s 973
= 10389 150
refl 9990
law 10391
subst 10390 1477 8 1479 10392
addS 8 1
law 10394
subst 10388 9990 9 10393 10395
refl 2894
law 10397
subst 10387 2894 9 10396 10398
subst 10385 2894 3153 10386 10399
refl 10
law 10401
subst 10384 9 3153 10400 10402
subst 10360 10163 10366 10383 10403
subst 10367 10 10366 10404 10402
+ 8 199
+ 20 3153
= 10407 0
+ 20 199
= 10409 10379
+ 99 11
+ 8 100
= 10411 10412
all 10413
spec 37 8 237
spec 10414 54 10415
spec 10410 0 10416
subst 10408 10164 10366 10377 10417
= 10357 28
refl 10343
law 10420
subst 10419 150 199 9999 10421
subst 10358 10406 10366 10418 10422
subst 10358 10366 10 10405 10423
subst 10358 10 1477 10365 10424
mp 10344 10356 10425
mp 10310 10342 10426
mp 86 237 10427
intro 10428
gen 10429
mp 144 237 10430
intro 10431
dne 10432
intro 10433
gen 10434
mp 147 10340 10435
intro 10436
= 10062 133
imp 10438 86
all 10439
imp 10440 86
spec 10439 0 237
+ 10061 8
= 10443 150
= 0 122
refl 28
law 10446
subst 10445 28 8 237 10447
subst 2837 8 28 10448 9554
= 10443 0
s 28
s 122
= 0 10452
= 10452 0
+ 45 54
+ 278 54
= 10456 0
+ 0 1233
= 10406 10164
spec 37 0 237
spec 36 54 10460
spec 10459 20 10461
+ 0 2906
+ 8 3207
= 10464 11
refl 10463
law 10466
subst 10465 2906 1233 9673 10467
= 291 10412
spec 26 0 237
spec 25 20 10470
spec 10469 54 10471
subst 10457 10463 10458 10468 10472
subst 10457 10458 2416 10462 10473
= 0 10456
+ 45 1
s 10476
+ 278 1
s 10478
= 10479 150
add0 45
law 10481
refl 10477
law 10483
subst 10480 10476 45 10482 10484
addS 45 1
law 10486
subst 10457 10477 2265 10485 10487
refl 10455
law 10489
subst 10475 10455 2265 10488 10490
= 10452 150
spec 9671 0 9672
refl 10451
law 10494
subst 10492 28 45 10493 10495
subst 10454 2265 10455 10491 10496
subst 10454 10455 2416 10474 10497
subst 10453 10451 2416 10498 10495
+ 1198 8
= 10500 0
+ 54 122
= 10502 199
refl 10379
law 10504
subst 10503 28 45 10493 10505
= 10157 10131
spec 10166 20 10167
spec 10507 0 10508
subst 10501 10379 2416 10506 10509
= 10443 16
= 10061 0
= 0 3207
= 3207 0
= 10176 150
refl 10389
law 10516
subst 10515 973 20 975 10517
addS 20 1
law 10519
subst 10514 10389 133 10518 10520
refl 2906
law 10522
subst 10513 2906 133 10521 10523
subst 10512 2906 1233 9673 10524
refl 134
law 10526
subst 10511 133 1233 10525 10527
subst 10450 10378 2416 10510 10528
subst 10450 2416 10451 10499 10529
subst 10444 28 8 10449 10530
mp 135 10442 10531
intro 10532
mp 10441 237 10533
intro 10534
gen 10535
mp 94 237 10536
intro 10537
dne 10538
intro 10539
gen 10540
gen 10541
mp 141 10437 10542
intro 10543
+ 210 99
+ 10545 0
= 10546 120
imp 10547 86
all 10548
imp 10549 86
+ 209 114
+ 10551 0
= 10552 10545
imp 10553 86
all 10554
imp 10555 86
+ 10545 11
= 10557 120
spec 10554 11 237
+ 10551 21
= 10560 9670
+ 209 20
= 0 10562
refl 7905
law 10564
subst 10563 7905 114 237 10565
refl 114
law 10567
subst 248 114 7905 10566 10568
+ 10562 0
= 10560 10570
= 0 2171
refl 100
law 10573
subst 10572 100 20 237 10574
subst 243 20 100 10575 2790
= 10560 0
+ 8 316
+ 0 10578
+ 7905 100
+ 10562 2171
= 0 10581
= 10581 0
+ 3326 9670
+ 8 114
+ 3360 10585
= 10586 0
+ 0 316
+ 8 10588
spec 10414 0 10415
spec 35 316 10590
+ 210 9670
+ 8 10592
+ 209 10585
+ 20 10594
= 10595 28
= 10594 0
+ 0 10545
+ 8 10551
= 10599 11
spec 9634 99 9635
refl 10598
law 10602
subst 10600 10545 316 10601 10603
+ 258 11
+ 8 7804
= 10605 10606
all 10607
spec 37 210 237
spec 10608 0 10609
spec 9915 99 10610
subst 10597 10598 10588 10604 10611
refl 10593
law 10613
subst 10596 10592 10588 10612 10614
+ 3360 0
+ 20 2859
= 10616 10617
+ 122 0
= 10619 10411
all 10620
spec 26 8 237
spec 10621 210 10622
spec 10618 9670 10623
subst 10587 10593 10589 10615 10624
subst 10587 10589 10579 10591 10625
+ 3326 100
+ 3360 2171
= 10628 10616
refl 10627
law 10630
subst 10629 100 9670 10136 10631
+ 0 2171
= 10581 10633
spec 9634 8 9635
refl 10580
law 10636
subst 10634 7905 3326 10635 10637
subst 10583 10627 10584 10632 10638
subst 10583 10584 10579 10626 10639
subst 10582 10580 10579 10640 10637
+ 316 16
+ 369 10004
= 10643 0
+ 0 3326
+ 99 10645
+ 8 3360
+ 114 10647
= 10648 0
+ 99 3326
+ 0 10650
+ 114 3360
+ 8 10652
= 10653 11
+ 114 28
+ 20 115
= 10655 10656
spec 10146 8 10147
spec 10657 210 10658
refl 10651
law 10660
subst 10654 10650 10578 10659 10661
+ 114 11
+ 8 115
= 10663 10664
spec 10146 0 10147
spec 10665 3326 10666
subst 10649 10651 10579 10662 10667
+ 210 16
+ 99 10669
+ 209 10004
+ 114 10671
= 10672 115
= 10671 0
+ 0 7905
+ 8 10562
= 10676 11
refl 10675
law 10678
subst 10677 7905 3326 10635 10679
spec 9915 8 10610
subst 10674 10675 10645 10680 10681
refl 10670
law 10683
subst 10673 10669 10645 10682 10684
+ 114 2859
= 2134 10686
+ 7905 0
= 10688 10143
all 10689
spec 26 99 237
spec 10690 210 10691
spec 10687 16 10692
subst 10644 10670 10646 10685 10693
subst 10644 10646 10579 10668 10694
+ 316 11
+ 369 21
= 10697 2134
refl 10696
law 10699
subst 10698 11 16 10374 10700
+ 0 21
= 10560 10702
refl 10557
law 10704
subst 10703 10545 316 10601 10705
subst 10577 10696 10642 10701 10706
subst 10577 10642 10579 10695 10707
subst 10577 10579 10580 10641 10708
subst 10571 100 20 10576 10709
subst 10561 7905 114 10569 10710
mp 10558 10559 10711
intro 10712
mp 10556 237 10713
intro 10714
gen 10715
mp 103 237 10716
intro 10717
dne 10718
mp 10550 237 10719
intro 10720
gen 10721
mp 118 237 10722
intro 10723
dne 10724
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
mp 132 10544 10731
intro 10732
= 115 20
imp 10734 86
all 10735
imp 10736 86
= 10663 20
spec 2760 11 237
+ 210 21
= 10740 0
= 10740 16
= 0 2763
refl 2171
law 10744
subst 10743 2171 99 237 10745
subst 7927 99 2171 10746 7929
+ 0 10585
+ 2171 0
+ 2763 8
= 0 10750
= 10750 0
+ 10585 0
+ 20 210
+ 10754 8
= 10755 0
+ 8 3285
spec 35 114 10590
+ 20 7905
= 10759 28
spec 9818 0 9819
refl 10664
law 10762
subst 10760 115 3285 10761 10763
+ 10754 0
+ 20 2748
= 10765 10766
spec 10621 114 10622
spec 10767 0 10768
subst 10756 10664 10757 10764 10769
subst 10756 10757 10748 10758 10770
= 10750 16
spec 9818 8 9819
refl 10749
law 10774
subst 10772 2171 10585 10773 10775
subst 10752 10753 10748 10771 10776
subst 10751 10749 10748 10777 10775
+ 114 16
+ 210 10004
= 10780 0
+ 8 2763
= 10782 11
refl 10633
law 10784
subst 10783 2171 10585 10773 10785
spec 9916 0 9917
spec 10145 8 10787
subst 10781 10633 10748 10786 10788
= 10740 2748
refl 10663
law 10791
subst 10790 11 16 10374 10792
subst 10741 10779 10748 10789 10793
subst 10741 10748 10749 10778 10794
subst 10742 2171 99 10747 10795
subst 10741 100 20 10576 10796
mp 10738 10739 10797
intro 10798
mp 2762 237 10799
intro 10800
gen 10801
mp 103 237 10802
intro 10803
dne 10804
mp 10737 237 10805
intro 10806
gen 10807
mp 103 237 10808
intro 10809
dne 10810
intro 10811
intro 10812
gen 10813
gen 10814
gen 10815
mp 113 10733 10816
intro 10817
= 1477 0
spec 93 1 237
= 973 0
subst 10821 8 0 237 1479
mp 10819 10820 10822
intro 10823
intro 10824
gen 10825
gen 10826
mp 98 10818 10827
intro 10828
spec 87 0 237
mp 6 10830 9973
intro 10831
gen 10832
mp 90 10829 10833
intro 10834
* 191 8
= 10836 0
* 0 21
* 8 191
= 10839 0
* 0 20
+ 10841 67
* 8 99
* 8 20
+ 10843 10844
= 10845 0
+ 73 67
+ 9778 10844
= 10848 9780
spec 69 0 237
spec 68 8 10850
refl 10847
law 10852
subst 10849 67 62 10851 10853
+ 0 10844
= 10845 10855
spec 68 20 10850
refl 10842
law 10858
subst 10856 10841 73 10857 10859
subst 10846 10847 80 10854 10860
* 8 100
+ 10843 62
= 10862 10863
spec 77 0 237
spec 76 20 10865
spec 10864 8 10866
subst 10840 10842 80 10861 10867
* 191 0
* 0 191
= 10869 10870
spec 69 21 237
spec 10871 0 10872
subst 10837 10838 80 10868 10873
gen 10874
gen 10875
gen 10876
mp 84 10835 10877
intro 10878
* 20 10343
* 20 150
+ 72 10881
= 10880 10882
imp 75 10883
all 10884
* 8 2
* 8 1
+ 62 10887
= 10886 10888
ind 75
* 20 1477
= 10891 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 10895 10896
* 20 1
= 0 10898
mul0 8
law 10900
refl 10887
law 10902
subst 10899 10887 1 10901 10903
refl 10894
law 10905
subst 10897 1 10887 10904 10906
= 0 10895
add0 62
law 10909
subst 10908 10894 62 10910 10906
subst 10893 10894 10888 10907 10911
= 10891 73
refl 10886
law 10914
subst 10913 2 0 904 10915
subst 10892 62 10888 10912 10916
mp 10889 10890 10917
* 99 10357
= 10919 0
* 20 12
s 21
* 99 10922
= 10923 0
+ 71 20
* 99 21
+ 10926 99
= 10927 0
+ 74 20
* 99 20
+ 10930 9778
+ 10931 99
= 10932 0
+ 73 20
+ 72 10934
+ 9778 99
+ 10930 10936
+ 10930 0
= 10937 10938
* 99 9
= 0 10940
mulS 20 0
law 10942
refl 10881
law 10944
subst 10941 10881 10934 10943 10945
refl 10935
law 10947
subst 10939 10934 10881 10946 10948
+ 10931 0
+ 10930 9780
= 10950 10951
* 114 99
+ 10953 8
+ 10954 0
+ 10953 11
= 10955 10956
all 10957
spec 26 72 237
spec 10958 73 10959
spec 10952 20 10960
subst 10933 10935 10882 10949 10961
= 10927 9670
refl 10925
law 10964
subst 10963 71 74 237 10965
subst 10928 10929 10882 10962 10966
mulS 20 11
law 10968
subst 10924 10925 10882 10967 10969
* 99 0
= 10919 10971
addS 8 0
law 10973
refl 10880
law 10975
subst 10972 10343 12 10974 10976
subst 10920 10921 10882 10970 10977
intro 10978
gen 10979
mp 10885 10918 10980
gen 10981
gen 10982
mp 78 10879 10983
intro 10984
* 8 150
* 150 8
= 10986 10987
imp 68 10988
all 10989
* 0 1
= 10991 51
ind 68
= 10887 0
= 0 404
refl 51
law 10996
subst 10995 51 1 1004 10997
mul0 0
law 10999
subst 10994 1 51 10998 11000
mp 10992 10993 11001
* 20 9
= 11003 0
+ 62 8
+ 72 20
= 11006 0
+ 67 8
* 9 20
= 0 11009
spec 65 0 237
spec 64 8 11011
refl 10987
law 11013
subst 11010 10987 11008 11012 11014
= 11006 45
refl 11005
law 11017
subst 11016 62 67 237 11018
subst 11007 11008 10987 11015 11019
mulS 8 0
law 11021
subst 11004 11005 10987 11020 11022
intro 11023
gen 11024
mp 10990 11002 11025
gen 11026
mp 70 10985 11027
intro 11028
* 9 150
+ 10986 150
= 11030 11031
imp 64 11032
all 11033
* 150 1
+ 10991 1
= 11035 11036
ind 64
* 9 1
= 11039 0
+ 10887 1
= 0 11041
add0 10991
law 11043
refl 11036
law 11045
subst 11042 11036 10991 11044 11046
= 0 10887
refl 10991
law 11049
subst 11048 10991 1 11000 11050
subst 1742 10991 11036 11047 11051
mul0 150
law 11053
subst 11040 1 11036 11052 11054
mp 11037 11038 11055
* 133 9
= 11057 0
+ 61 9
* 133 8
+ 11060 133
= 11061 0
+ 63 9
+ 72 8
+ 11064 133
= 11065 0
+ 63 8
s 11067
+ 11064 20
s 11069
= 11070 0
+ 11005 0
s 11072
+ 11006 8
s 11074
= 11075 0
+ 11005 150
+ 11006 9
= 11078 10345
= 0 11003
refl 10986
law 11081
subst 11080 10986 11005 11022 11082
refl 11077
law 11084
subst 11079 11005 10986 11083 11085
= 0 11078
addS 11005 0
law 11088
subst 11087 11077 11073 11089 11085
subst 11076 11077 11031 11086 11090
= 11070 150
+ 11064 0
+ 10896 8
= 11093 11094
+ 10930 8
+ 11096 0
+ 10938 8
= 11097 11098
all 11099
spec 32 62 237
spec 11100 0 11101
spec 11095 8 11102
refl 11068
law 11104
subst 11092 11067 11072 11103 11105
subst 11071 11073 11031 11091 11106
addS 63 8
law 11108
subst 11066 11068 11031 11107 11109
= 11061 10349
refl 11059
law 11112
subst 11111 61 63 237 11113
subst 11062 11063 11031 11110 11114
mulS 9 0
law 11116
subst 11058 11059 11031 11115 11117
intro 11118
gen 11119
mp 11034 11056 11120
gen 11121
mp 66 11029 11122
intro 11123
* 54 150
= 11125 150
imp 59 11126
all 11127
* 54 1
= 11129 1
ind 59
mul0 54
law 11132
mp 11130 11131 11133
* 54 9
= 11135 0
= 3010 0
s 1183
s 2952
= 11139 0
s 58
s 395
= 11142 150
refl 11141
law 11144
subst 11143 58 0 237 11145
= 11139 150
add0 58
law 11148
refl 11138
law 11150
subst 11147 1183 58 11149 11151
subst 11140 11141 150 11146 11152
addS 58 1
law 11154
subst 11137 11138 150 11153 11155
mulS 54 0
law 11157
subst 11136 638 150 11156 11158
intro 11159
gen 11160
mp 11128 11134 11161
mp 60 11124 11162
intro 11163
* 8 54
= 11165 0
+ 10991 0
+ 10887 8
= 11168 0
= 11168 16
refl 11167
law 11171
subst 11170 10991 1 11000 11172
subst 11169 5 0 9973 11173
mulS 0 1
law 11175
subst 11166 11167 0 11174 11176
gen 11177
mp 57 11164 11178
intro 11179
* 1 150
= 11181 1
imp 52 11182
all 11183
* 1 1
= 11185 1
ind 52
mul0 1
law 11188
mp 11186 11187 11189
* 1 9
= 11191 0
= 3058 0
add0 51
law 11194
subst 11193 51 1 237 11195
mulS 1 0
law 11197
subst 11192 637 1 11196 11198
intro 11199
gen 11200
mp 11184 11190 11201
mp 53 11180 11202
intro 11203
= 100 28
imp 11205 2785
= 115 11
imp 11207 1459
all 11208
spec 43 20 237
spec 11209 8 11210
spec 11206 0 11211
= 122 0
spec 17 8 9987
subst 304 16 11 11214 237
subst 11213 45 11 11215 10493
mp 39 11212 11216
intro 11217
gen 11218
gen 11219
gen 11220
mp 50 11204 11221
intro 11222
+ 20 150
= 11224 10343
imp 11225 40
imp 41 11226
all 11227
= 1477 2
imp 11229 91
ind 41
subst 10821 2 0 904 237
subst 190 1477 0 11232 10364
intro 11233
mp 11230 11231 11234
= 10451 12
inj 28 11
law 11237
+ 99 9
= 11239 0
subst 11240 10343 12 10974 237
= 0 11239
addS 20 0
law 11243
refl 11224
law 11245
subst 11242 11224 10451 11244 11246
subst 10454 11224 12 11241 11247
mp 11236 11238 11248
mp 39 237 11249
intro 11250
intro 11251
gen 11252
mp 11228 11235 11253
gen 11254
gen 11255
mp 44 11223 11256
intro 11257
+ 99 21
= 11259 0
+ 191 8
= 11261 0
+ 10004 0
+ 10005 0
+ 20 100
= 11264 11265
spec 10621 20 10622
spec 11266 0 11267
= 11261 16
spec 9671 8 9672
refl 22
law 11271
subst 11269 21 10004 11270 11272
subst 11262 11263 34 11268 11273
= 0 11261
+ 99 28
= 2170 11276
= 10749 10663
all 11278
spec 26 20 237
spec 11279 8 11280
spec 11277 0 11281
subst 11275 22 23 11282 11272
subst 11260 22 34 11274 11283
gen 11284
gen 11285
gen 11286
mp 38 11258 11287
intro 11288
+ 20 16
+ 122 20
= 0 11291
spec 11279 0 11280
spec 10620 8 11293
refl 29
law 11295
subst 11292 29 11290 11294 11296
= 11259 100
refl 23
law 11299
subst 11298 11 16 10374 11300
subst 11260 11290 29 11297 11301
subst 11262 23 29 11302 11282
gen 11303
gen 11304
gen 11305
mp 33 11289 11306
intro 11307
+ 21 150
+ 20 10343
= 11309 11310
imp 24 11311
all 11312
+ 11 1
+ 8 2
= 11314 11315
ind 24
+ 21 1
= 11318 0
= 21 28
= 0 1477
refl 2
law 11322
subst 11321 2 0 904 11323
refl 11
law 11325
subst 11320 0 2 11324 11326
add0 11
law 11328
subst 11319 11 11315 11327 11329
mp 11316 11317 11330
+ 191 9
= 11332 0
s 22
s 11261
= 11335 0
s 23
s 11259
= 11338 0
+ 20 12
+ 99 10922
= 11341 100
= 0 10357
subst 11343 10343 12 10974 10421
refl 11340
law 11345
subst 11342 12 10343 11344 11346
= 0 11341
addS 20 11
law 11349
subst 11348 11340 11337 11350 11346
subst 11339 11340 11310 11347 11351
= 11335 150
refl 11334
law 11354
subst 11353 22 23 237 11355
subst 11336 11337 11310 11352 11356
addS 21 0
law 11358
subst 11333 11334 11310 11357 11359
intro 11360
gen 11361
mp 11313 11331 11362
gen 11363
gen 11364
mp 27 11308 11365
intro 11366
+ 150 8
= 10343 11368
imp 17 11369
all 11370
= 2 5
ind 17
= 0 1471
refl 5
law 11375
subst 11374 5 0 9973 11376
subst 10819 0 5 11377 904
mp 11372 11373 11378
= 10922 0
s 16
+ 9 20
= 0 11382
spec 14 0 237
spec 13 8 11384
refl 11368
law 11386
subst 11383 11368 11381 11385 11387
= 10922 150
refl 12
law 11390
subst 11389 11 16 237 11391
subst 11380 11381 11368 11388 11392
subst 10358 12 11368 11393 10974
intro 11394
gen 11395
mp 11371 11379 11396
gen 11397
mp 19 11367 11398
intro 11399
+ 9 150
s 10343
= 11401 11402
imp 13 11403
all 11404
+ 150 1
= 11406 9989
ind 13
+ 9 1
= 11409 0
subst 10312 0 2 11324 3169
add0 150
law 11412
subst 11410 150 9989 11411 11413
mp 11407 11408 11414
+ 133 9
= 11416 0
s 10
s 10359
= 11419 0
s 12
s 10922
= 11422 150
refl 11421
law 11424
subst 11423 12 10343 11344 11425
= 11419 150
refl 11418
law 11428
subst 11427 10 12 237 11429
subst 11420 11421 11402 11426 11430
addS 9 0
law 11432
subst 11417 11418 11402 11431 11433
intro 11434
gen 11435
mp 11405 11415 11436
gen 11437
mp 15 11400 11438
intro 11439
+ 1 150
= 11441 150
imp 6 11442
all 11443
ind 6
mp 759 11445 910
+ 1 9
= 11447 0
= 2887 150
refl 2936
law 11450
subst 11449 5 0 237 11451
addS 1 0
law 11453
subst 11448 2936 150 11452 11454
intro 11455
gen 11456
mp 11444 11446 11457
mp 7 11440 11458
intro 11459
gen 904
mp 4 11460 11461"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 = 0) → (((n4 = n0) → ((n5 = n3) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((n4 = n1) → ((n5 = n2) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((n3 + (Nat.succ 0)) = n2)) → False)) → False) → (((((n1 = 0) → ((n2 = 0) → False)) → False) → False) → ((n4 + (n0 * n5)) = (n1 + (n0 * n2)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 = 0) → ((n4 = n0) ∧ (n5 = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((n4 = n1) ∧ (n5 = n2)))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((n3 + (Nat.succ 0)) = n2))) → ((((n1 = 0) ∧ (n2 = 0)) → False) → ((n4 + (n0 * n5)) = (n1 + (n0 * n2)))))))))))) :=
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
