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
= 4 2
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 2
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
= 3 2
imp 17 18
imp 15 19
all 20
imp 21 6
imp 9 22
imp 23 6"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 59 106
imp 445 83
all 446
imp 447 83
imp 448 83
imp 189 449
imp 291 450
all 451
= 1 17
imp 297 453
imp 448 454
all 455
imp 456 83
imp 314 457
imp 458 83
imp 452 459
imp 252 460
imp 314 461
all 462
all 463
= 287 286
imp 465 83
all 466
imp 467 83
= 59 286
imp 469 83
all 470
imp 471 83
= 1 286
imp 297 473
imp 472 474
all 475
imp 476 83
imp 468 477
imp 478 83
hyp
intro 480
= 8 51
imp 482 83
all 483
imp 484 83
imp 472 83
imp 485 486
imp 291 487
all 488
s 286
+ 490 1
* 286 286
= 491 492
imp 493 83
all 494
imp 495 83
= 491 230
imp 497 83
all 498
imp 499 83
imp 189 486
imp 291 501
all 502
imp 503 479
imp 500 504
imp 468 505
spec 463 286 480
spec 506 51 507
+ 286 0
= 509 286
spec 466 0 480
= 509 1
+ 51 51
= 1 513
= 513 1
+ 51 0
s 516
= 517 178
add0 51
law 519
refl 517
law 521
subst 518 516 51 520 522
addS 51 0
law 524
subst 515 517 286 523 525
refl 513
law 527
subst 514 513 286 526 528
refl 286
law 530
subst 473 286 513 529 531
+ 513 0
add0 513
law 534
+ 1 0
= 509 536
refl 509
law 538
subst 537 286 513 529 539
subst 512 533 513 535 540
subst 512 513 286 532 541
mp 510 511 542
intro 543
mp 468 508 544
+ 490 51
= 546 492
spec 494 51 480
= 546 1
+ 51 513
+ 51 550
= 1 492
= 492 1
* 513 513
= 554 1
+ 513 513
+ 513 1
+ 51 207
= 557 558
+ 51 5
+ 560 1
+ 51 8
= 561 562
all 563
spec 23 51 480
spec 564 51 565
spec 559 513 566
* 51 513
+ 568 568
= 569 1
+ 513 568
= 571 557
= 568 1
+ 208 208
= 574 1
+ 51 208
= 576 207
spec 56 51 480
refl 576
law 579
subst 577 208 51 578 580
+ 1 208
= 574 582
refl 574
law 584
subst 583 208 51 578 585
subst 575 576 513 581 586
* 51 207
+ 208 55
= 588 589
* 51 8
* 51 5
+ 592 55
= 591 593
all 594
spec 74 51 480
spec 595 51 596
spec 590 51 597
subst 573 574 513 587 598
refl 571
law 600
subst 572 568 513 599 601
+ 1 568
= 569 603
refl 569
law 605
subst 604 568 513 599 606
subst 570 571 556 602 607
* 513 1
+ 55 55
= 609 610
* 560 1
+ 55 59
= 612 613
all 614
spec 80 51 480
spec 615 51 616
spec 611 513 617
subst 555 569 556 608 618
subst 555 556 551 567 619
* 513 286
= 621 609
refl 621
law 623
subst 622 286 513 529 624
* 1 286
= 492 626
refl 492
law 628
subst 627 286 513 529 629
subst 553 621 554 625 630
subst 553 554 551 620 631
subst 552 492 551 632 629
+ 550 51
= 634 1
+ 513 51
+ 51 636
= 637 207
spec 559 51 566
refl 637
law 640
subst 638 636 550 639 641
+ 550 1
+ 51 557
= 643 644
spec 564 513 565
spec 645 51 646
subst 635 637 551 642 647
+ 1 51
= 546 649
= 490 1
s 513
= 1 636
= 636 1
s 533
= 655 178
refl 655
law 657
subst 656 533 513 535 658
addS 513 0
law 660
subst 654 655 652 659 661
refl 636
law 663
subst 653 636 652 662 664
= 490 178
refl 490
law 667
subst 666 286 513 529 668
subst 651 652 636 665 669
subst 651 636 550 639 670
refl 546
law 672
subst 650 490 550 671 673
subst 549 634 551 648 674
subst 549 551 492 633 675
mp 547 548 676
intro 677
mp 496 545 678
= 287 51
imp 680 83
all 681
imp 682 83
spec 166 51 480
imp 102 291
imp 314 685
all 686
spec 119 286 480
spec 687 1 688
spec 686 51 689
mp 291 690 480
mp 485 691 480
mp 683 684 692
intro 693
intro 694
intro 695
gen 696
mp 489 679 697
mp 479 481 698
intro 699
= 236 121
imp 701 83
all 702
imp 703 83
= 321 230
imp 705 83
all 706
imp 707 83
imp 708 83
imp 704 709
imp 710 83
imp 711 102
all 712
imp 713 449
imp 291 714
all 715
imp 716 83
imp 314 717
imp 718 83
imp 459 719
imp 719 459
imp 721 83
imp 720 722
spec 443 5 480
mp 721 480 480
intro 725
intro 726
mp 723 724 727
intro 728
dne 729
mp 314 480 480
= 8 106
imp 732 83
all 733
imp 734 83
= 59 121
imp 736 83
all 737
imp 738 83
imp 739 83
imp 735 740
imp 291 741
spec 742 1 480
mp 291 743 480
= 418 5
imp 745 83
all 746
imp 747 83
imp 748 83
imp 749 735
spec 225 5 480
spec 750 1 751
imp 711 83
all 753
spec 278 17 480
= 321 121
imp 756 83
all 757
imp 758 83
spec 166 106 480
* 256 256
+ 761 1
= 762 121
imp 763 83
all 764
imp 765 83
= 321 761
imp 767 83
all 768
imp 769 83
v n5
s 771
+ 772 1
* 320 320
= 773 774
imp 775 83
all 776
imp 777 83
+ 774 1
= 779 5
imp 780 83
all 781
imp 782 83
= 773 5
imp 784 83
all 785
imp 786 83
imp 783 787
imp 778 788
v n6
s 790
+ 791 1
= 792 17
imp 793 83
all 794
imp 795 83
= 792 5
imp 797 83
all 798
imp 799 83
imp 102 800
imp 796 801
all 802
* 153 153
spec 119 256 480
spec 803 804 805
spec 789 106 806
mp 770 807 480
= 762 227
imp 809 83
all 810
imp 811 83
= 779 408
imp 813 83
all 814
imp 815 83
= 409 5
imp 817 83
all 818
imp 819 83
imp 820 783
imp 816 821
* 772 772
+ 823 1
= 824 17
imp 825 83
all 826
imp 827 83
= 824 5
imp 829 83
all 830
imp 831 83
imp 102 832
imp 828 833
all 834
* 1 1
spec 119 804 480
spec 835 836 837
spec 822 106 838
= 321 17
imp 840 83
all 841
imp 842 83
= 321 5
imp 844 83
all 845
imp 846 83
= 779 69
imp 848 83
all 849
imp 850 83
imp 847 851
imp 843 852
= 773 106
imp 854 83
all 855
imp 856 83
* 772 17
+ 858 1
= 859 142
imp 860 83
all 861
imp 862 83
imp 102 863
imp 857 864
all 865
= 792 106
imp 867 83
all 868
imp 869 83
* 791 17
+ 871 1
= 872 142
imp 873 83
all 874
imp 875 83
imp 102 876
imp 870 877
all 878
all 879
spec 151 153 480
spec 880 1 881
spec 866 153 882
spec 853 1 883
= 418 17
imp 885 83
all 886
imp 887 83
imp 115 847
imp 325 889
= 773 17
imp 891 83
all 892
imp 893 83
imp 102 787
imp 894 895
all 896
spec 119 153 480
spec 897 5 898
spec 890 1 899
mp 888 900 480
= 236 771
imp 902 83
all 903
imp 904 83
= 773 230
imp 906 83
all 907
imp 908 83
imp 909 83
imp 905 910
imp 911 83
imp 912 115
spec 913 1 480
mp 711 914 480
mp 102 901 915
mp 748 884 916
mp 748 917 916
mp 812 839 918
mp 704 480 480
intro 920
intro 921
mp 710 480 922
intro 923
dne 924
mp 704 919 925
mp 766 808 926
mp 759 760 927
mp 83 480 928
intro 929
gen 930
mp 754 755 931
intro 932
dne 933
intro 934
mp 223 752 935
mp 189 744 936
mp 448 937 480
intro 938
intro 939
intro 940
gen 941
mp 716 731 942
intro 943
mp 719 730 944
intro 945
intro 946
intro 947
gen 948
gen 949
mp 464 700 950
intro 951
mp 291 480 480
intro 953
intro 954
mp 303 480 955
intro 956
dne 957
mp 291 480 958
imp 425 83
all 960
spec 278 5 480
= 287 106
imp 963 83
all 964
imp 965 83
= 1 106
imp 297 967
imp 739 968
all 969
imp 970 83
imp 966 971
imp 972 83
= 154 106
imp 974 83
all 975
imp 976 83
= 70 106
imp 978 83
all 979
imp 980 83
* 106 1
= 982 5
imp 983 83
all 984
imp 985 83
imp 748 305
imp 966 987
imp 986 988
spec 318 5 480
spec 989 17 990
mp 981 991 480
mp 314 992 480
= 7 106
imp 994 83
all 995
imp 996 83
= 418 153
imp 998 83
all 999
imp 1000 83
imp 171 748
imp 1001 1002
imp 102 847
imp 843 1004
all 1005
spec 119 6 480
spec 1006 178 1007
spec 1003 17 1008
= 418 6
imp 1010 83
all 1011
imp 1012 83
imp 115 1013
spec 160 5 480
spec 1014 1 1015
imp 711 115
spec 1017 1 480
mp 425 1018 480
mp 102 1016 1019
mp 158 1009 1020
= 7 121
imp 1022 83
all 1023
imp 1024 83
imp 711 1025
spec 354 17 480
mp 966 480 480
intro 1028
intro 1029
mp 972 480 1030
intro 1031
dne 1032
mp 966 1027 1033
spec 1026 1 1034
mp 425 1035 480
mp 997 1021 1036
mp 977 993 1037
mp 973 1038 480
mp 83 480 1039
intro 1040
gen 1041
mp 961 962 1042
intro 1043
dne 1044
intro 1045
intro 1046
intro 1047
gen 1048
mp 435 959 1049
intro 1050
intro 1051
mp 439 480 1052
spec 406 1 480
mp 291 1054 480
mp 305 1055 480
imp 912 102
all 1057
imp 1058 740
imp 291 1059
spec 1060 1 480
= 51 1
imp 1062 83
imp 1063 291
imp 384 1064
spec 195 51 480
spec 1065 1 1066
= 0 1
imp 1068 83
imp 1069 384
imp 91 1070
spec 195 0 480
spec 1071 1 1072
spec 91 1 480
mp 91 1073 1074
= 17 0
imp 1076 83
spec 379 1 480
spec 378 17 1078
= 64 17
spec 446 5 480
* 5 17
= 1082 1
= 1 69
* 1 17
= 70 1085
spec 66 5 480
spec 1086 1 1087
refl 59
law 1089
subst 1084 59 64 1088 1090
subst 1083 59 17 480 1091
mp 1080 1081 1092
intro 1093
mp 448 1079 1094
= 0 17
= 207 106
imp 1097 83
all 1098
imp 1099 83
imp 384 1069
spec 174 0 480
spec 1101 17 1102
= 207 286
imp 1104 83
all 1105
imp 1106 83
imp 291 384
imp 1107 1108
imp 102 384
imp 329 1110
all 1111
spec 119 51 480
spec 1112 286 1113
spec 1109 17 1114
spec 96 51 480
mp 1107 1115 1116
mp 966 1117 480
mp 1100 1103 1118
refl 17
law 1120
subst 967 17 0 480 1121
mp 1096 1119 1122
intro 1123
mp 1077 1095 1124
refl 0
law 1126
subst 176 0 1 480 1127
mp 176 1125 1128
intro 1129
mp 1069 1075 1130
mp 384 1067 1131
= 5 17
= 17 1
imp 1134 83
imp 748 1135
spec 174 5 480
spec 1136 17 1137
mp 977 1138 480
= 70 17
refl 1
law 1141
subst 298 1 51 480 1142
spec 53 5 480
subst 1140 51 1 1143 1144
subst 1084 59 5 1145 1090
subst 1134 59 17 480 1146
mp 1133 1139 1147
intro 1148
refl 51
law 1150
subst 296 51 1 480 1151
mp 296 1149 1152
intro 1153
mp 1063 1132 1154
mp 291 1061 1155
= 409 121
imp 1157 83
all 1158
imp 1159 83
* 106 106
+ 1161 1
= 1162 771
imp 1163 83
all 1164
imp 1165 83
imp 1166 913
= 409 790
imp 1168 83
all 1169
imp 1170 83
= 236 790
imp 1172 83
all 1173
imp 1174 83
= 792 230
imp 1176 83
all 1177
imp 1178 83
imp 1179 83
imp 1175 1180
imp 1181 83
imp 1182 102
imp 1171 1183
all 1184
spec 429 106 480
spec 1185 5 1186
spec 1167 1 1187
* 106 17
+ 1189 1
= 1190 121
imp 1191 83
all 1192
imp 1193 83
= 409 1189
imp 1195 83
all 1196
imp 1197 83
* 121 106
= 1162 1199
imp 1200 83
all 1201
imp 1202 83
+ 1199 1
= 1204 5
imp 1205 83
all 1206
imp 1207 83
= 1162 5
imp 1209 83
all 1210
imp 1211 83
imp 1208 1212
imp 1203 1213
* 121 121
+ 1215 1
= 1216 17
imp 1217 83
all 1218
imp 1219 83
= 1216 5
imp 1221 83
all 1222
imp 1223 83
imp 102 1224
imp 1220 1225
all 1226
spec 119 227 480
spec 1227 69 1228
spec 1214 106 1229
= 25 17
imp 1231 83
all 1232
imp 1233 83
= 25 106
imp 1235 83
all 1236
imp 1237 83
= 107 121
imp 1239 83
all 1240
imp 1241 83
* 121 5
= 1162 1243
imp 1244 83
all 1245
imp 1246 83
imp 115 1247
imp 1242 1248
= 122 771
imp 1250 83
all 1251
imp 1252 83
* 771 5
= 141 1254
imp 1255 83
all 1256
imp 1257 83
imp 102 1258
imp 1253 1259
all 1260
+ 771 1
= 1262 106
imp 1263 83
all 1264
imp 1265 83
* 771 17
+ 1267 1
= 1268 142
imp 1269 83
all 1270
imp 1271 83
imp 102 1272
imp 1266 1273
all 1274
all 1275
spec 151 5 480
spec 1276 17 1277
spec 1261 5 1278
spec 1249 5 1279
imp 111 83
= 122 5
imp 1282 83
all 1283
imp 1284 83
imp 1285 83
= 8 121
imp 1287 83
all 1288
imp 1289 83
imp 1286 1290
spec 191 17 480
spec 1291 5 1292
mp 1281 1293 480
mp 1238 1280 1294
spec 86 5 480
mp 1234 1295 1296
mp 1198 1230 1297
= 69 106
= 1189 1
imp 1300 1208
spec 104 69 480
spec 1301 106 1302
mp 1299 1303 480
mp 1194 1298 1304
mp 1160 1188 1305
mp 711 1306 480
intro 1307
gen 1308
mp 713 1156 1309
mp 448 1310 1094
mp 83 480 1311
intro 1312
all 1017
spec 1060 5 480
mp 314 1315 480
= 1162 121
imp 1317 83
all 1318
imp 1319 83
= 1216 771
imp 1321 83
all 1322
imp 1323 83
imp 912 1285
imp 1324 1325
spec 1185 17 1186
spec 1326 1 1327
= 1162 1189
imp 1329 83
all 1330
imp 1331 83
= 1216 1199
imp 1333 83
all 1334
imp 1335 83
imp 1208 1224
imp 1336 1337
* 771 771
+ 1339 1
= 1340 17
imp 1341 83
all 1342
imp 1343 83
= 1340 5
imp 1345 83
all 1346
imp 1347 83
imp 102 1348
imp 1344 1349
all 1350
spec 119 408 480
spec 1351 69 1352
spec 1338 106 1353
= 107 106
imp 1355 83
all 1356
imp 1357 83
= 122 121
imp 1359 83
all 1360
imp 1361 83
= 1216 1243
imp 1363 83
all 1364
imp 1365 83
imp 1285 1366
imp 1362 1367
= 1262 771
imp 1369 83
all 1370
imp 1371 83
= 1268 1254
imp 1373 83
all 1374
imp 1375 83
imp 102 1376
imp 1372 1377
all 1378
+ 790 1
= 1380 106
imp 1381 83
all 1382
imp 1383 83
* 790 17
+ 1385 1
= 1386 142
imp 1387 83
all 1388
imp 1389 83
imp 102 1390
imp 1384 1391
all 1392
all 1393
spec 151 17 480
spec 1394 17 1395
spec 1379 17 1396
spec 1368 5 1397
spec 86 17 480
mp 1358 1398 1399
mp 111 1400 480
mp 1332 1354 1401
mp 1194 1402 1304
mp 1320 1328 1403
mp 711 1404 480
intro 1405
gen 1406
mp 1314 1316 1407
mp 981 1408 480
mp 83 480 1409
intro 1410
mp 185 1313 1411
intro 1412
dne 1413
mp 83 480 1414
intro 1415
gen 1416
mp 294 480 1417
intro 1418
dne 1419
intro 1420
mp 219 480 480
intro 1422
intro 1423
mp 397 480 1424
intro 1425
dne 1426
mp 219 1421 1427
intro 1428
mp 397 480 955
intro 1430
dne 1431
mp 291 1429 1432
intro 1433
mp 398 480 480
intro 1435
intro 1436
mp 400 480 1437
intro 1438
dne 1439
mp 398 1434 1440
intro 1441
mp 295 480 480
intro 1443
intro 1444
mp 400 480 1445
intro 1446
dne 1447
mp 295 1442 1448
intro 1449
mp 401 1450 480
mp 83 480 1451
intro 1452
gen 1453
mp 403 1056 1454
intro 1455
dne 1456
intro 1457
dne 1458
intro 1459
mp 435 480 480
intro 1461
intro 1462
mp 437 480 1463
intro 1464
dne 1465
mp 435 1460 1466
intro 1467
mp 437 480 955
intro 1469
dne 1470
mp 291 1468 1471
intro 1472
mp 438 1473 480
intro 1474
mp 440 1053 1475
intro 1476
gen 1477
mp 444 952 1478
intro 1479
spec 225 1 480
spec 224 5 1481
= 418 106
imp 1483 83
all 1484
imp 1485 83
spec 166 17 480
+ 230 1
= 1488 106
imp 1489 83
all 1490
imp 1491 83
= 321 804
imp 1493 83
all 1494
imp 1495 83
+ 804 1
= 1497 5
imp 1498 83
all 1499
imp 1500 83
imp 1501 847
imp 1496 1502
* 178 178
spec 897 1504 898
spec 1503 17 1505
mp 422 480 480
intro 1507
intro 1508
mp 424 480 1509
intro 1510
dne 1511
mp 422 1506 1512
= 1488 408
imp 1514 83
all 1515
imp 1516 83
= 1497 1161
imp 1518 83
all 1519
imp 1520 83
imp 1212 1501
imp 1521 1522
= 762 17
imp 1524 83
all 1525
imp 1526 83
= 762 5
imp 1528 83
all 1529
imp 1530 83
imp 102 1531
imp 1527 1532
all 1533
spec 119 1504 480
spec 1534 227 1535
spec 1523 17 1536
= 1497 142
imp 1538 83
all 1539
imp 1540 83
imp 171 1541
imp 977 1542
= 418 121
imp 1544 83
all 1545
imp 1546 83
* 256 17
+ 1548 1
= 1549 1243
imp 1550 83
all 1551
imp 1552 83
imp 102 1553
imp 1547 1554
all 1555
* 320 17
+ 1557 1
= 1558 142
imp 1559 83
all 1560
imp 1561 83
imp 102 1562
imp 325 1563
all 1564
all 1565
spec 151 178 480
spec 1566 5 1567
spec 1556 178 1568
spec 1543 5 1569
mp 219 1570 480
mp 219 1571 480
mp 1517 1537 1572
mp 413 1573 480
mp 1492 1513 1574
mp 1486 1487 1575
intro 1576
mp 396 1482 1577
intro 1578
intro 1579
gen 1580
gen 1581
gen 1582
mp 430 1480 1583
intro 1584
spec 367 1 480
mp 291 1586 480
mp 305 1587 480
imp 997 83
imp 291 1589
imp 1590 83
imp 1591 83
imp 448 1592
imp 1593 83
imp 1594 83
all 1595
imp 1596 83
spec 1595 1 480
spec 378 5 1078
mp 295 1599 480
= 0 5
spec 1101 5 1102
spec 1109 5 1114
mp 1107 1603 1116
mp 314 1604 480
mp 329 1602 1605
refl 5
law 1607
subst 453 5 0 480 1608
mp 1601 1606 1609
intro 1610
mp 376 1600 1611
mp 176 1612 1128
intro 1613
mp 1069 1075 1614
mp 384 1067 1615
mp 296 480 1152
intro 1617
mp 1063 1616 1618
mp 291 480 1619
spec 195 1 480
spec 194 5 1621
spec 394 1 480
spec 393 5 1623
mp 295 1624 480
mp 376 1625 1611
mp 189 1622 1626
mp 356 1627 480
mp 219 1620 1628
intro 1629
mp 398 1443 1630
intro 1631
mp 401 1598 1632
intro 1633
intro 1634
mp 356 480 480
intro 1636
intro 1637
mp 358 480 1638
intro 1639
dne 1640
mp 356 1635 1641
intro 1642
mp 297 480 480
intro 1644
intro 1645
mp 358 480 1646
intro 1647
dne 1648
mp 297 1643 1649
intro 1650
mp 359 480 480
intro 1652
intro 1653
mp 361 480 1654
intro 1655
dne 1656
mp 359 1651 1657
intro 1658
mp 361 480 1445
intro 1660
dne 1661
mp 295 1659 1662
intro 1663
mp 362 1664 480
mp 1597 480 1665
intro 1666
gen 1667
mp 364 1588 1668
intro 1669
dne 1670
intro 1671
intro 1672
gen 1673
mp 407 1585 1674
intro 1675
+ 142 1
= 1677 17
imp 1678 83
all 1679
imp 1680 83
= 107 142
imp 1682 83
all 1683
imp 1684 83
= 122 140
imp 1686 83
all 1687
imp 1688 83
= 141 5
imp 1690 83
all 1691
imp 1692 83
imp 1693 1285
imp 1689 1694
= 1262 17
imp 1696 83
all 1697
imp 1698 83
= 1262 5
imp 1700 83
all 1701
imp 1702 83
imp 102 1703
imp 1699 1704
all 1705
spec 119 17 480
spec 1706 70 1707
spec 1695 5 1708
= 122 1243
imp 1710 83
all 1711
imp 1712 83
imp 384 1713
spec 390 17 480
spec 1714 1 1715
mp 176 480 1128
intro 1717
mp 1069 1075 1718
mp 384 1716 1719
mp 1685 1709 1720
= 142 1
imp 1722 1693
spec 104 70 480
spec 1723 5 1724
mp 280 1725 480
mp 1681 1721 1726
intro 1727
* 17 0
mul0 17
law 1730
= 142 982
refl 70
law 1733
subst 1732 1 0 480 1734
subst 1722 1729 0 1731 1735
= 1 142
subst 1737 70 5 480 1734
subst 1134 70 0 1736 1738
mp 375 480 1739
intro 1740
mp 177 1728 1741
mp 111 480 1742
intro 1743
gen 1744
mp 282 480 1745
intro 1746
dne 1747
intro 1748
intro 1749
gen 1750
gen 1751
mp 395 1676 1752
intro 1753
* 17 51
+ 1755 1
= 1756 69
imp 1757 83
all 1758
imp 1759 83
= 25 1755
imp 1761 83
all 1762
imp 1763 83
* 106 51
= 107 1765
imp 1766 83
all 1767
imp 1768 83
+ 1765 1
= 1770 5
imp 1771 83
all 1772
imp 1773 83
imp 1774 115
imp 1769 1775
= 122 17
imp 1777 83
all 1778
imp 1779 83
imp 102 1285
imp 1780 1781
all 1782
* 5 51
spec 119 5 480
spec 1783 1784 1785
spec 1776 59 1786
= 5 1784
imp 1134 115
spec 104 5 480
spec 1789 1784 1790
= 1 1755
refl 1784
law 1793
subst 1792 1784 5 1144 1794
mp 1788 1791 1795
mp 1764 1787 1796
= 1770 142
imp 1798 83
all 1799
imp 1800 83
imp 384 1801
imp 1358 1802
= 141 1243
imp 1804 83
all 1805
imp 1806 83
imp 102 1807
imp 1362 1808
all 1809
spec 1276 5 1277
spec 1810 51 1811
spec 1803 1 1812
mp 1234 1813 1296
mp 384 1814 480
mp 1760 1797 1815
intro 1816
gen 1817
gen 1818
mp 391 1754 1819
intro 1820
spec 373 1 480
subst 295 5 0 480 480
mp 372 1822 1823
mp 176 480 1824
intro 1825
intro 1826
intro 1827
gen 1828
gen 1829
mp 380 1821 1830
intro 1831
spec 49 1 480
* 0 5
= 1 1834
refl 48
law 1836
subst 1835 48 5 480 1837
subst 1134 48 0 1833 1838
mp 375 480 1839
intro 1840
gen 1841
mp 371 480 1842
intro 1843
dne 1844
intro 1845
gen 1846
mp 374 1832 1847
intro 1848
imp 453 83
imp 1850 83
imp 297 1851
imp 1852 83
imp 1853 83
imp 448 1854
imp 1855 83
imp 1856 83
all 1857
imp 1858 83
spec 1857 1 480
mp 356 1644 480
intro 1861
mp 359 1443 1862
intro 1863
mp 362 1860 1864
intro 1865
mp 1859 480 1866
intro 1867
dne 1868
intro 1869
intro 1870
gen 1871
mp 301 953 1872
intro 1873
mp 304 480 1874
intro 1875
dne 1876
intro 1877
intro 1878
gen 1879
mp 368 1849 1880
intro 1881
imp 425 997
imp 966 1883
spec 351 5 480
spec 1884 1 1885
mp 314 1886 480
mp 255 1887 480
intro 1888
gen 1889
intro 1890
gen 1891
mp 355 1882 1892
intro 1893
imp 115 83
imp 1895 997
spec 221 5 480
spec 1896 1 1897
= 154 17
imp 1899 83
all 1900
imp 1901 83
spec 166 5 480
= 409 17
imp 1904 83
all 1905
imp 1906 83
= 154 408
imp 1908 83
all 1909
imp 1910 83
= 418 1161
imp 1912 83
all 1913
imp 1914 83
imp 1212 748
imp 1915 1916
spec 1006 227 1007
spec 1917 5 1918
spec 347 5 480
mp 314 1920 480
mp 1911 1919 1921
= 409 227
imp 1923 83
all 1924
imp 1925 83
= 1162 408
imp 1927 83
all 1928
imp 1929 83
imp 820 1212
imp 1930 1931
spec 1227 836 1228
spec 1932 5 1933
= 1162 69
imp 1935 83
all 1936
imp 1937 83
imp 115 1938
imp 111 1939
spec 1276 1 1277
spec 149 5 1941
spec 1940 1 1942
mp 102 1943 480
mp 102 1944 480
mp 1926 1934 1945
mp 248 480 480
intro 1947
intro 1948
mp 254 480 1949
intro 1950
dne 1951
mp 248 1946 1952
mp 1907 1922 1953
mp 1902 1903 1954
intro 1955
mp 185 1898 1956
intro 1957
intro 1958
gen 1959
gen 1960
mp 352 1894 1961
intro 1962
s 592
+ 1964 1
= 1965 227
imp 1966 83
all 1967
imp 1968 83
= 7 1964
imp 1970 83
all 1971
imp 1972 83
* 51 17
s 1974
= 154 1975
imp 1976 83
all 1977
imp 1978 83
+ 1975 1
= 1980 5
imp 1981 83
all 1982
imp 1983 83
imp 1984 171
imp 1979 1985
imp 102 748
imp 888 1987
all 1988
s 55
spec 119 178 480
spec 1989 1990 1991
spec 1986 836 1992
= 178 1990
= 6 1
imp 1995 171
spec 104 178 480
spec 1996 1990 1997
= 1 1964
= 1964 1
spec 15 1 480
spec 14 51 2001
+ 5 51
= 1 2003
= 2003 1
s 536
+ 5 0
s 2007
= 2008 178
add0 1
law 2010
refl 2006
law 2012
subst 2009 536 1 2011 2013
addS 1 0
law 2015
subst 2005 2006 178 2014 2016
refl 649
law 2018
subst 2004 649 178 2017 2019
= 1964 178
spec 56 1 480
refl 1990
law 2023
subst 2021 55 1 2022 2024
subst 2000 178 649 2020 2025
subst 2000 649 207 2002 2026
subst 1999 1990 207 2027 2024
subst 1995 649 207 2002 2020
subst 1995 207 1990 2028 2029
mp 1994 1998 2030
mp 1973 1993 2031
= 1980 408
imp 2033 83
all 2034
imp 2035 83
imp 820 1984
imp 2036 2037
* 51 106
s 2039
+ 2040 1
= 2041 17
imp 2042 83
all 2043
imp 2044 83
= 2041 5
imp 2046 83
all 2047
imp 2048 83
imp 102 2049
imp 2045 2050
all 2051
spec 119 1990 480
spec 2052 836 2053
spec 2038 836 2054
= 1980 69
imp 2056 83
all 2057
imp 2058 83
imp 102 2059
imp 329 2060
imp 314 2061
= 1980 142
imp 2063 83
all 2064
imp 2065 83
imp 102 2066
imp 329 2067
imp 966 2068
all 2069
all 2070
spec 341 51 480
spec 2071 1 2072
spec 2070 1 2073
spec 2062 1 2074
mp 291 2075 480
spec 1109 1 1114
mp 1107 2077 1116
mp 291 2078 480
mp 384 2076 2079
spec 86 1 480
mp 86 2080 2081
mp 1969 2055 2082
= 836 836
= 227 1
imp 2085 820
spec 104 836 480
spec 2086 836 2087
refl 836
law 2089
mp 2084 2088 2090
mp 240 2083 2091
mp 1969 2032 2092
intro 2093
gen 2094
mp 348 1963 2095
intro 2096
= 331 1557
imp 2098 83
all 2099
imp 2100 83
* 771 106
s 2102
+ 2103 1
* 772 106
= 2104 2105
imp 2106 83
all 2107
imp 2108 83
+ 2105 1
= 2110 5
imp 2111 83
all 2112
imp 2113 83
= 2104 5
imp 2115 83
all 2116
imp 2117 83
imp 2114 2118
imp 2109 2119
* 790 121
s 2121
+ 2122 1
= 2123 17
imp 2124 83
all 2125
imp 2126 83
= 2123 5
imp 2128 83
all 2129
imp 2130 83
imp 102 2131
imp 2127 2132
all 2133
* 256 5
s 142
spec 119 2136 480
spec 2134 2135 2137
spec 2120 70 2138
+ 140 51
+ 2140 1
= 2141 1557
imp 2142 83
all 2143
imp 2144 83
= 331 2140
imp 2146 83
all 2147
imp 2148 83
+ 2102 51
= 2104 2150
imp 2151 83
all 2152
imp 2153 83
+ 2150 1
= 2155 5
imp 2156 83
all 2157
imp 2158 83
imp 2159 2118
imp 2154 2160
+ 142 51
spec 2134 2162 2137
spec 2161 2135 2163
= 2136 2162
= 330 1
imp 2166 2118
spec 104 2136 480
spec 2167 2162 2168
* 5 106
+ 51 2170
= 1 2140
= 2140 1
+ 2170 51
* 17 121
+ 2175 1
+ 1 2175
= 2176 2177
spec 15 2170 480
spec 2178 51 2179
= 2140 649
* 121 1
* 1 121
= 2182 2183
spec 66 106 480
spec 2184 5 2185
refl 2162
law 2187
subst 2181 142 2170 2186 2188
subst 2173 2174 2171 2180 2189
subst 2172 2162 2171 2190 2188
s 2170
+ 2175 51
= 1 2193
= 2193 1
+ 2170 0
s 2196
+ 2175 0
s 2198
= 2199 178
add0 2170
law 2201
refl 2197
law 2203
subst 2200 2196 2170 2202 2204
addS 2170 0
law 2206
subst 2195 2197 2192 2205 2207
refl 2174
law 2209
subst 2194 2174 2192 2208 2210
= 330 178
refl 2136
law 2213
subst 2212 142 2170 2186 2214
subst 2166 2192 2174 2211 2215
subst 2166 2174 2171 2180 2216
subst 2166 2171 2162 2191 2217
mp 2165 2169 2218
mp 2149 2164 2219
+ 140 17
+ 2221 1
= 2222 1557
imp 2223 83
all 2224
imp 2225 83
= 2141 2221
imp 2227 83
all 2228
imp 2229 83
+ 2102 106
= 2155 2231
imp 2232 83
all 2233
imp 2234 83
+ 2231 1
= 2236 5
imp 2237 83
all 2238
imp 2239 83
imp 2240 2159
imp 2235 2241
+ 2121 51
+ 2243 1
= 2244 17
imp 2245 83
all 2246
imp 2247 83
= 2244 5
imp 2249 83
all 2250
imp 2251 83
imp 102 2252
imp 2248 2253
all 2254
+ 142 5
spec 119 2162 480
spec 2255 2256 2257
spec 2242 2135 2258
= 141 140
imp 2260 83
all 2261
imp 2262 83
+ 2102 1
= 2264 2102
imp 2265 83
all 2266
imp 2267 83
+ 2102 5
= 2155 2269
imp 2270 83
all 2271
imp 2272 83
imp 384 2273
imp 2268 2274
+ 2121 1
= 2276 2121
imp 2277 83
all 2278
imp 2279 83
+ 2121 17
+ 2281 1
+ 2121 5
= 2282 2283
imp 2284 83
all 2285
imp 2286 83
imp 102 2287
imp 2280 2288
all 2289
v n7
* 2291 771
+ 2292 1
= 2293 106
imp 2294 83
all 2295
imp 2296 83
+ 2292 17
+ 2298 1
= 2299 129
imp 2300 83
all 2301
imp 2302 83
imp 102 2303
imp 2297 2304
all 2305
all 2306
spec 138 142 480
spec 2307 142 2308
spec 2290 51 2309
spec 2275 5 2310
spec 86 142 480
mp 2263 2311 2312
mp 329 2313 480
mp 2230 2259 2314
= 2256 2135
= 2221 1
imp 2317 2240
spec 104 2256 480
spec 2318 2135 2319
+ 5 2170
= 1 1557
= 1557 1
+ 51 106
* 2324 5
+ 51 121
* 2326 17
= 2327 1
+ 592 142
+ 1974 140
= 2330 1
+ 5 142
+ 17 140
= 2333 25
refl 2332
law 2335
subst 2334 142 2170 2186 2336
+ 1 140
= 2330 2338
spec 56 5 480
refl 2329
law 2341
subst 2339 592 5 2340 2342
subst 2331 2332 2321 2337 2343
* 2326 1
+ 55 2182
= 2345 2346
spec 615 106 616
spec 2347 5 2348
subst 2328 2329 2321 2344 2349
= 1557 1085
= 320 1
+ 106 51
+ 1 121
= 122 2354
spec 15 106 480
spec 2355 51 2356
+ 121 51
= 1 2358
= 2358 1
+ 106 0
s 2361
+ 121 0
s 2363
= 2364 178
add0 106
law 2366
refl 2362
law 2368
subst 2365 2361 106 2367 2369
addS 106 0
law 2371
subst 2360 2362 256 2370 2372
refl 2353
law 2374
subst 2359 2353 256 2373 2375
subst 2352 2353 2324 2357 2376
refl 2135
law 2378
subst 2351 256 2324 2377 2379
subst 2323 2325 2321 2350 2380
subst 2322 2135 2321 2381 2379
+ 2170 5
spec 2178 5 2179
= 2221 42
refl 2256
law 2386
subst 2385 142 2170 2186 2387
subst 2317 2383 2321 2384 2388
subst 2317 2321 2135 2382 2389
mp 2316 2320 2390
mp 2226 2315 2391
mp 2145 2220 2392
mp 2101 2139 2393
= 773 121
imp 2395 83
all 2396
imp 2397 83
= 2110 1243
imp 2399 83
all 2400
imp 2401 83
imp 115 2402
imp 2398 2403
= 792 771
imp 2405 83
all 2406
imp 2407 83
= 872 1254
imp 2409 83
all 2410
imp 2411 83
imp 102 2412
imp 2408 2413
all 2414
s 2291
+ 2416 1
= 2417 106
imp 2418 83
all 2419
imp 2420 83
* 2416 17
+ 2422 1
= 2423 142
imp 2424 83
all 2425
imp 2426 83
imp 102 2427
imp 2421 2428
all 2429
all 2430
spec 151 256 480
spec 2431 17 2432
spec 2415 5 2433
spec 2404 1 2434
mp 325 2435 480
mp 102 2436 480
mp 1562 2394 2437
intro 2438
intro 2439
intro 2440
gen 2441
gen 2442
gen 2443
gen 2444
mp 342 2097 2445
intro 2446
= 17 51
imp 2448 83
imp 1135 305
imp 2449 2450
imp 986 2451
spec 309 5 480
spec 2452 1 2453
mp 283 2454 480
= 51 5
imp 291 1063
spec 174 51 480
spec 2457 5 2458
mp 314 2459 480
subst 453 5 51 480 1608
mp 2456 2460 2461
intro 2462
mp 285 2455 2463
spec 1136 1 1137
mp 171 2465 480
mp 172 2464 2466
intro 2467
intro 2468
intro 2469
gen 2470
gen 2471
mp 319 2447 2472
intro 2473
mp 301 480 480
intro 2475
intro 2476
mp 303 480 2477
intro 2478
dne 2479
spec 300 5 2480
mp 283 2481 480
mp 285 2482 480
mp 98 480 2483
intro 2484
intro 2485
intro 2486
intro 2487
gen 2488
gen 2489
mp 310 2474 2490
intro 2491
= 236 153
imp 2493 83
all 2494
imp 2495 83
s 153
+ 2497 1
= 2498 230
imp 2499 83
all 2500
imp 2501 83
imp 2502 83
imp 2496 2503
imp 2504 83
imp 2505 83
all 2506
imp 2507 83
imp 278 2508
all 2509
= 236 0
imp 2511 83
all 2512
imp 2513 83
= 207 230
imp 2515 83
all 2516
imp 2517 83
imp 2518 83
imp 2514 2519
imp 2520 83
imp 2521 83
all 2522
imp 2523 83
ind 278
spec 2522 0 480
mp 215 2526 480
intro 2527
mp 2524 2525 2528
= 236 320
imp 2530 83
all 2531
imp 2532 83
s 320
+ 2534 1
= 2535 230
imp 2536 83
all 2537
imp 2538 83
imp 2539 83
imp 2533 2540
imp 2541 83
imp 2542 83
all 2543
imp 2544 83
imp 425 2545
spec 274 5 480
spec 2546 1 2547
mp 255 2548 480
mp 272 480 2549
intro 2550
gen 2551
mp 277 480 2552
intro 2553
dne 2554
intro 2555
gen 2556
mp 2510 2529 2557
mp 279 2492 2558
intro 2559
= 1488 153
imp 2561 83
all 2562
imp 2563 83
s 6
* 2565 2565
= 2498 2566
imp 2567 83
all 2568
imp 2569 83
imp 2570 83
imp 2564 2571
imp 2572 83
spec 270 178 480
* 2497 2497
= 7 2575
imp 2576 83
all 2577
imp 2578 83
imp 2579 83
imp 1501 2580
imp 2581 83
= 8 804
imp 2583 83
all 2584
imp 2585 83
= 230 1
imp 2586 2587
imp 1501 2588
spec 199 1504 480
spec 2589 6 2590
= 262 5
imp 2592 83
all 2593
imp 2594 83
imp 2595 83
= 8 256
imp 2597 83
all 2598
imp 2599 83
imp 2596 2600
spec 225 6 480
spec 2601 1504 2602
mp 2503 2603 480
mp 2564 2591 2604
mp 252 480 480
intro 2606
intro 2607
mp 254 480 2608
intro 2609
dne 2610
mp 252 2605 2611
spec 243 178 480
subst 2582 1504 6 2612 2613
mp 2573 2574 2614
intro 2615
mp 272 480 2616
intro 2617
spec 270 1 480
= 25 153
imp 2620 83
all 2621
imp 2622 83
imp 115 820
imp 413 2624
= 1162 17
imp 2626 83
all 2627
imp 2628 83
imp 102 1212
imp 2629 2630
all 2631
spec 119 836 480
spec 2632 5 2633
spec 2625 6 2634
mp 248 2635 1952
spec 96 5 480
mp 2623 2636 2637
mp 2496 480 2638
mp 2502 2639 480
intro 2640
mp 2505 2619 2641
intro 2642
mp 272 480 2643
intro 2644
mp 2503 2618 2645
intro 2646
dne 2647
intro 2648
gen 2649
gen 2650
mp 275 2560 2651
intro 2652
spec 86 836 480
mp 240 480 2654
spec 234 1 480
mp 234 2655 2656
intro 2657
gen 2658
mp 244 2653 2659
intro 2660
s 836
+ 1 1
+ 2662 2663
= 2664 1504
spec 232 2663 480
+ 5 5
+ 228 2667
= 2668 1
+ 1 836
+ 1 2670
+ 51 2671
= 1 230
* 207 207
* 560 560
= 2675 1
+ 207 2670
spec 564 1 565
spec 563 2670 2678
* 1 207
+ 588 2680
* 51 560
* 5 560
+ 2682 2683
= 2684 1
+ 207 2680
+ 560 2683
= 2687 561
= 2683 1
+ 52 836
+ 1784 227
+ 1 227
= 2691 2692
spec 53 1 480
refl 2690
law 2695
subst 2693 52 1 2694 2696
* 5 207
+ 1784 59
= 2698 2699
spec 74 1 480
spec 73 51 2701
spec 2700 1 2702
subst 2689 2690 2670 2697 2703
refl 2686
law 2705
subst 2688 2680 2670 2704 2706
+ 1 2683
= 2684 2708
= 2682 1
+ 208 592
= 2711 1
+ 51 55
+ 51 592
= 2714 207
refl 2713
law 2716
subst 2715 55 1 2022 2717
+ 1 592
= 2711 2719
refl 589
law 2721
subst 2720 208 51 578 2722
subst 2712 2713 207 2718 2723
spec 590 1 597
subst 2710 589 207 2724 2725
refl 2681
law 2727
subst 2709 588 207 2726 2728
subst 2685 2686 2677 2707 2729
spec 615 1 616
spec 614 207 2731
subst 2676 2681 2677 2730 2732
subst 2676 2677 2672 2679 2733
* 207 178
* 560 6
= 2736 612
refl 2735
law 2738
subst 2737 178 207 2029 2739
* 1 6
= 230 2741
refl 1504
law 2743
subst 2742 178 207 2029 2744
subst 2587 2735 2674 2740 2745
subst 2587 2674 2672 2734 2746
subst 2673 1504 2672 2747 2744
+ 51 836
+ 2749 2663
+ 51 227
+ 2751 2667
= 2752 1
+ 836 2663
+ 51 2754
+ 227 2667
+ 51 2756
= 2757 207
= 2756 1
+ 836 1
+ 1 2760
+ 227 5
+ 5 2762
= 2763 8
= 236 2692
spec 15 836 480
spec 2765 1 2766
refl 2761
law 2768
subst 2764 2760 2670 2767 2769
+ 227 8
+ 5 236
= 2771 2772
+ 408 8
+ 5 409
= 2774 2775
all 2776
spec 34 836 480
spec 2777 1 2778
spec 2773 1 2779
subst 2759 2761 2671 2770 2780
refl 2755
law 2782
subst 2758 2754 2671 2781 2783
+ 2751 1
+ 51 236
= 2785 2786
spec 564 836 565
spec 2787 2663 2788
subst 2753 2755 2672 2784 2789
+ 1 2667
= 2668 2791
= 228 1
+ 836 51
spec 2765 51 2766
+ 227 51
= 1 2796
= 2796 1
+ 836 0
s 2799
+ 227 0
s 2801
= 2802 178
add0 836
law 2804
refl 2800
law 2806
subst 2803 2799 836 2805 2807
addS 836 0
law 2809
subst 2798 2800 2662 2808 2810
refl 2794
law 2812
subst 2797 2794 2662 2811 2813
subst 2793 2794 2749 2795 2814
refl 2664
law 2816
subst 2792 2662 2749 2815 2817
subst 2669 2750 2672 2790 2818
subst 2669 2672 1504 2748 2819
mp 2665 2666 2820
intro 2821
gen 2822
mp 235 2661 2823
intro 2824
imp 189 83
spec 221 1 480
spec 220 5 2827
mp 2826 2828 480
mp 171 480 2829
intro 2830
dne 2831
intro 2832
gen 2833
gen 2834
mp 226 2825 2835
intro 2836
imp 1895 735
spec 191 5 480
spec 2838 1 2839
mp 185 2840 480
mp 189 1622 2841
spec 1789 1 1790
subst 298 1 5 480 1142
mp 98 2843 2844
mp 102 480 2845
intro 2846
mp 356 2842 2847
intro 2848
gen 2849
gen 2850
mp 222 2837 2851
intro 2852
+ 201 0
= 2854 0
spec 204 0 480
= 2854 1
+ 0 0
add0 0
law 2859
= 2854 536
mul0 0
law 2862
refl 2854
law 2864
subst 2861 201 0 2863 2865
subst 2857 2858 0 2860 2866
mp 2855 2856 2867
intro 2868
mp 206 480 2869
= 516 208
spec 210 0 480
= 516 1
= 1 208
refl 208
law 2875
subst 2874 208 51 578 2876
subst 2873 51 208 2877 520
mp 2871 2872 2878
intro 2879
mp 212 2870 2880
intro 2881
mp 215 2853 2882
intro 2883
spec 1006 1 1007
spec 1988 5 2885
imp 1135 748
imp 115 2887
spec 195 5 480
spec 2888 1 2889
mp 102 2890 480
mp 172 2891 480
mp 171 2886 2892
mp 189 2893 480
mp 1902 1903 2894
intro 2895
dne 2896
intro 2897
intro 2898
gen 2899
gen 2900
mp 200 2884 2901
intro 2902
spec 183 1 480
mp 177 2904 480
spec 323 1 480
+ 320 5
= 2907 1
= 1 127
refl 129
law 2910
subst 2909 129 17 480 2911
subst 967 17 129 2912 1121
= 2907 122
subst 453 5 178 480 1608
+ 1 106
+ 51 2916
+ 106 178
+ 121 6
= 1 2919
= 2919 1
+ 106 207
+ 121 560
= 2923 1
+ 51 107
+ 121 5
+ 51 2926
= 2927 207
spec 2355 1 2356
refl 2925
law 2930
subst 2928 107 2916 2929 2931
+ 121 207
+ 51 122
= 2933 2934
+ 771 8
+ 5 1262
= 2936 2937
all 2938
spec 34 106 480
spec 2939 51 2940
spec 2935 1 2941
subst 2924 2925 2917 2932 2942
= 2919 122
refl 2918
law 2945
subst 2944 178 207 2029 2946
subst 2921 2922 2917 2943 2947
subst 2920 2918 2917 2948 2946
+ 2324 1
+ 2326 5
= 2951 1
+ 2326 1
= 2953 2934
spec 564 106 565
spec 2954 1 2955
subst 2952 2925 2917 2932 2956
= 2907 13
refl 418
law 2959
subst 2958 256 2324 2377 2960
subst 2908 2950 2917 2957 2961
subst 2908 2917 2918 2949 2962
subst 2914 178 5 2915 2963
subst 2908 129 17 2913 2964
mp 885 2906 2965
intro 2966
mp 325 480 2967
intro 2968
gen 2969
mp 181 2905 2970
intro 2971
dne 2972
mp 888 480 2973
intro 2974
= 106 1
= 106 107
subst 298 1 0 480 1142
= 1 2361
+ 17 0
add0 17
law 2981
refl 2980
law 2983
subst 2979 2980 17 2982 2984
subst 2977 0 1 2978 2985
subst 2976 25 5 480 2986
mp 37 480 2987
intro 2988
dne 2989
mp 888 480 2990
intro 2991
mp 177 2975 2992
intro 2993
dne 2994
mp 888 480 2995
intro 2996
gen 2997
mp 101 480 2998
intro 2999
dne 3000
intro 3001
intro 3002
gen 3003
gen 3004
mp 196 2903 3005
intro 3006
= 8 153
imp 3008 83
all 3009
imp 3010 83
imp 223 3011
all 3012
imp 191 3013
all 3014
imp 91 83
= 8 0
imp 3017 83
all 3018
imp 3019 83
imp 3016 3020
all 3021
ind 191
mp 91 480 1074
intro 3024
dne 3025
intro 3026
gen 3027
mp 3022 3023 3028
= 25 256
imp 3030 83
all 3031
imp 3032 83
= 8 320
imp 3034 83
all 3035
imp 3036 83
spec 160 1 480
spec 159 17 3038
spec 1291 1 480
= 321 6
imp 3041 83
all 3042
imp 3043 83
imp 1285 3044
spec 160 17 480
spec 3045 1 3046
mp 115 3047 480
subst 847 178 5 2915 3048
mp 888 480 3049
intro 3050
mp 1895 3040 3051
mp 735 3039 3052
subst 3037 178 5 2915 3053
mp 3033 480 3054
intro 3055
gen 3056
mp 181 2905 3057
intro 3058
dne 3059
mp 3011 480 3060
intro 3061
spec 91 6 480
subst 2600 0 1 2978 3063
mp 3011 480 3064
intro 3065
mp 177 3062 3066
intro 3067
dne 3068
intro 3069
gen 3070
intro 3071
gen 3072
mp 3015 3029 3073
mp 192 3007 3074
intro 3075
= 178 0
imp 3077 83
= 6 178
imp 3079 83
all 3080
imp 3081 83
imp 3078 3082
imp 183 3083
all 3084
= 0 0
imp 3086 83
= 0 178
imp 3088 83
all 3089
imp 3090 83
imp 3087 3091
ind 183
mp 3086 480 1127
intro 3094
dne 3095
intro 3096
mp 3092 3093 3097
= 178 178
spec 3080 1 480
refl 178
law 3101
mp 3099 3100 3102
intro 3103
intro 3104
intro 3105
gen 3106
mp 3085 3098 3107
mp 184 3076 3108
intro 3109
mp 171 2886 480
spec 104 1 480
spec 103 5 3112
subst 453 5 1 480 1608
mp 298 3113 3114
mp 189 3111 3115
mp 1902 1903 3116
intro 3117
intro 3118
gen 3119
gen 3120
mp 175 3110 3121
intro 3122
nz 1
law 3124
+ 5 178
= 3126 2007
+ 1 6
= 3128 536
= 6 0
imp 3129 3130
+ 1 153
= 3132 13
= 153 5
imp 3133 3134
all 3135
spec 46 178 480
spec 3136 0 3137
spec 3131 5 3138
+ 17 6
= 3140 1
+ 153 5
= 3142 1
= 1 2980
add0 5
law 3145
refl 2007
law 3147
subst 3144 2007 5 3146 3148
subst 3143 5 2007 3149 480
+ 51 13
= 1 3142
+ 51 17
+ 3153 5
= 3154 1
+ 51 18
= 3156 207
= 25 42
spec 15 5 480
spec 3158 1 3159
refl 562
law 3161
subst 3157 8 13 3160 3162
+ 3153 1
+ 51 25
= 3164 3165
spec 564 5 565
spec 3166 1 3167
subst 3155 562 3151 3163 3168
= 3142 13
= 153 1
spec 3158 51 3159
+ 17 51
= 1 3173
= 3173 1
s 2980
= 3176 178
refl 2008
law 3178
subst 3177 2007 5 3146 3179
addS 5 0
law 3181
subst 3175 2008 6 3180 3182
refl 2003
law 3184
subst 3174 2003 6 3183 3185
subst 3171 2003 560 3172 3186
refl 7
law 3188
subst 3170 6 560 3187 3189
subst 3143 561 3151 3169 3190
subst 3152 7 3151 3191 3189
+ 5 207
+ 17 560
= 3194 1
+ 17 207
= 3196 3165
+ 106 8
+ 5 107
= 3198 3199
all 3200
spec 34 5 480
spec 3201 51 3202
spec 3197 1 3203
subst 3195 562 3151 3163 3204
= 3140 25
refl 3126
law 3207
subst 3206 178 207 2029 3208
subst 3141 3193 3151 3205 3209
subst 3141 3151 7 3192 3210
subst 3141 7 2007 3150 3211
mp 3127 3139 3212
mp 3077 3125 3213
mp 83 480 3214
intro 3215
gen 3216
mp 164 480 3217
intro 3218
dne 3219
intro 3220
gen 3221
mp 167 3123 3222
intro 3223
spec 999 1 480
+ 256 5
= 3226 178
= 1 129
refl 25
law 3229
subst 3228 25 5 480 3230
subst 453 5 25 3231 1608
= 3226 1
+ 51 42
s 25
s 129
= 1 3236
= 3236 1
+ 42 51
+ 5 106
+ 3240 51
= 3241 1
+ 1 3153
= 3193 562
spec 34 1 480
spec 33 51 3245
spec 3244 17 3246
+ 1 3173
+ 5 2353
= 3249 8
= 107 2916
spec 15 17 480
spec 3251 51 3252
refl 3248
law 3254
subst 3250 3173 3153 3253 3255
+ 3240 1
= 3257 3199
spec 23 1 480
spec 22 17 3259
spec 3258 51 3260
subst 3242 3248 3243 3256 3261
subst 3242 3243 3234 3247 3262
s 42
= 1 3241
+ 42 0
s 3266
+ 3240 0
s 3268
= 3269 178
add0 42
law 3271
refl 3267
law 3273
subst 3270 3266 42 3272 3274
addS 42 0
law 3276
subst 3242 3267 3264 3275 3277
refl 3239
law 3279
subst 3265 3239 3264 3278 3280
= 3236 178
spec 3251 1 3252
refl 3235
law 3284
subst 3282 25 42 3283 3285
subst 3238 3264 3239 3281 3286
subst 3238 3239 3234 3263 3287
subst 3237 3235 3234 3288 3285
+ 2324 5
= 3290 1
+ 51 129
= 3292 207
refl 3165
law 3294
subst 3293 25 42 3283 3295
= 2950 2925
spec 564 17 565
spec 3297 1 3298
subst 3291 3165 3234 3296 3299
= 3226 13
= 256 1
= 1 2353
= 2353 1
= 2362 178
refl 3176
law 3306
subst 3305 2980 17 2982 3307
addS 17 0
law 3309
subst 3304 3176 153 3308 3310
refl 3173
law 3312
subst 3303 3173 153 3311 3313
subst 3302 3173 3153 3253 3314
refl 154
law 3316
subst 3301 153 3153 3315 3317
subst 3233 3164 3234 3300 3318
subst 3233 3234 3235 3289 3319
subst 3227 25 5 3232 3320
mp 155 3225 3321
intro 3322
mp 1001 480 3323
intro 3324
gen 3325
mp 101 480 3326
intro 3327
dne 3328
intro 3329
gen 3330
gen 3331
mp 161 3224 3332
intro 3333
= 2264 140
imp 3335 83
all 3336
imp 3337 83
= 2276 2102
imp 3339 83
all 3340
imp 3341 83
+ 2170 2182
+ 2102 3343
= 3344 140
spec 3340 3343 480
+ 2175 64
+ 2121 3347
* 1 106
= 3348 3349
+ 771 5
= 1 771
+ 790 17
= 1 3353
refl 3351
law 3355
subst 3354 3351 121 480 3356
refl 121
law 3358
subst 3352 121 3351 3357 3359
* 3353 5
+ 2175 3361
+ 2121 3362
* 3353 1
= 3363 3364
= 1 2926
refl 107
law 3367
subst 3366 107 17 480 3368
subst 967 17 107 3369 1121
= 3363 1
* 1 771
* 106 771
+ 2170 3373
+ 3372 3374
+ 64 3375
* 3351 107
* 3353 2926
= 1 3378
= 3378 1
+ 5 771
* 3381 2916
+ 17 790
+ 5 121
* 3383 3384
= 3385 1
+ 64 2170
+ 3372 3373
+ 3387 3388
+ 1082 2175
* 5 790
* 121 790
+ 3391 3392
+ 3390 3393
= 3394 1
+ 2170 3388
+ 64 3396
+ 2175 3393
+ 1082 3398
+ 1082 1
= 3399 3400
+ 3391 1
+ 2175 3402
+ 3391 2176
= 3403 3404
+ 3373 8
+ 3373 1
+ 5 3407
= 3406 3408
all 3409
spec 34 2170 480
spec 3410 3372 3411
spec 3405 3373 3412
refl 3397
law 3414
subst 3401 3396 3375 3413 3415
+ 3390 1
+ 1082 2176
= 3417 3418
* 17 106
+ 3420 5
+ 3421 1
+ 3420 8
= 3422 3423
all 3424
spec 23 64 480
spec 3425 2170 3426
spec 3419 3388 3427
subst 3395 3397 3376 3416 3428
* 5 2916
* 771 2916
+ 3430 3431
* 17 3384
* 790 3384
+ 3433 3434
= 3435 1
+ 3387 3431
+ 3390 3434
= 3438 3417
= 3434 1
* 771 1
+ 3441 2102
* 790 5
+ 3443 2121
= 3444 1
+ 3372 2102
+ 3391 2121
= 3447 3402
* 790 1
* 1 790
= 3449 3450
spec 66 771 480
spec 3451 106 3452
refl 3446
law 3454
subst 3448 2102 3373 3453 3455
+ 1 2121
= 3444 3457
spec 3451 1 3452
refl 3442
law 3460
subst 3458 3441 3372 3459 3461
subst 3445 3446 3388 3456 3462
* 790 8
+ 3443 3449
= 3464 3465
* 2291 8
* 2291 5
* 2291 1
+ 3468 3469
= 3467 3470
all 3471
spec 74 771 480
spec 3472 1 3473
spec 3466 106 3474
subst 3440 3442 3388 3463 3475
refl 3437
law 3477
subst 3439 3431 3388 3476 3478
+ 1 3434
= 3435 3480
= 3433 1
+ 59 2170
+ 69 2175
= 3484 2177
refl 3483
law 3486
subst 3485 59 64 1088 3487
* 106 8
+ 142 982
= 3489 3490
all 3491
spec 74 5 480
spec 3492 1 3493
spec 72 106 3494
subst 3482 3483 3387 3488 3495
refl 3432
law 3497
subst 3481 3430 3387 3496 3498
subst 3436 3437 3389 3479 3499
* 3383 1
+ 70 3449
= 3501 3502
* 129 1
+ 982 59
= 3504 3505
all 3506
spec 80 5 480
spec 3507 771 3508
spec 3503 2916 3509
subst 3386 3432 3389 3500 3510
subst 3386 3389 3376 3429 3511
* 3381 107
* 3383 2926
= 3514 3501
refl 3513
law 3516
subst 3515 107 2916 2929 3517
* 1 2926
= 3378 3519
+ 1 790
= 1380 3521
spec 15 771 480
spec 3522 5 3523
refl 3377
law 3525
subst 3520 3351 3381 3524 3526
subst 3380 3513 3382 3518 3527
subst 3380 3382 3376 3512 3528
subst 3379 3377 3376 3529 3526
+ 3372 2170
+ 64 3531
+ 3373 3532
+ 3391 2175
+ 1082 3534
+ 3392 3535
= 3536 1
+ 3373 3531
+ 64 3538
+ 3392 3534
+ 1082 3540
= 3541 3400
= 3540 1
+ 3373 2170
+ 3372 3544
+ 3392 2175
+ 3391 3546
= 3547 3402
+ 3392 1
+ 1 3392
= 3549 3550
spec 15 3373 480
spec 3551 2170 3552
refl 3545
law 3554
subst 3548 3544 3374 3553 3555
+ 3392 3402
+ 3391 3549
= 3557 3558
* 771 2291
+ 3560 8
+ 3560 1
+ 5 3562
= 3561 3563
all 3564
spec 34 3373 480
spec 3565 3372 3566
spec 3559 2170 3567
subst 3543 3545 3375 3556 3568
refl 3539
law 3570
subst 3542 3538 3375 3569 3571
+ 3392 3400
+ 1082 3549
= 3573 3574
spec 3565 64 3566
spec 3575 3531 3576
subst 3537 3539 3376 3572 3577
* 3351 1
+ 2170 3579
+ 3373 3580
+ 3392 3362
= 3582 3549
= 3362 1
+ 64 3372
+ 2170 3585
+ 1082 3391
+ 2175 3587
= 3588 1
+ 2170 3372
+ 64 3590
+ 2175 3391
+ 1082 3592
= 3593 3400
spec 2178 3372 2179
refl 3591
law 3596
subst 3594 3590 3531 3595 3597
+ 2175 3400
= 3599 3418
spec 3410 64 3411
spec 3600 3372 3601
subst 3589 3591 3532 3598 3602
= 3362 2176
= 3361 1
* 3381 1
* 3383 5
= 3607 1
+ 59 3441
+ 69 3443
= 3610 1
+ 64 3441
+ 1082 3443
= 3613 3400
refl 3612
law 3615
subst 3614 3441 3372 3459 3616
+ 1 3443
= 3610 3618
refl 3609
law 3620
subst 3619 59 64 1088 3621
subst 3611 3612 3585 3617 3622
spec 3503 1 3509
subst 3608 3609 3585 3623 3624
= 3361 64
refl 3579
law 3627
subst 3626 3351 3381 3524 3628
subst 3605 3606 3585 3625 3629
refl 3580
law 3631
subst 3604 3579 3585 3630 3632
subst 3584 3586 3532 3603 3633
refl 3581
law 3635
subst 3583 3580 3532 3634 3636
+ 1 3362
= 3363 3638
+ 2102 3580
refl 3640
law 3641
subst 3639 2102 3373 3453 3642
subst 3371 3581 3533 3637 3643
subst 3371 3533 3376 3578 3644
subst 3371 3376 3377 3530 3645
subst 3365 107 17 3370 3646
subst 3350 3351 121 3360 3647
mp 3345 3346 3648
intro 3649
mp 3342 480 3650
intro 3651
gen 3652
mp 110 480 3653
intro 3654
dne 3655
mp 3338 480 3656
intro 3657
gen 3658
mp 125 480 3659
intro 3660
dne 3661
intro 3662
intro 3663
gen 3664
gen 3665
gen 3666
gen 3667
mp 152 3334 3668
intro 3669
+ 771 106
+ 3671 1
= 3672 127
imp 3673 83
all 3674
imp 3675 83
+ 790 121
+ 3677 1
= 3678 3671
imp 3679 83
all 3680
imp 3681 83
+ 3671 8
= 3683 127
spec 3680 8 480
+ 3677 18
= 3686 2916
+ 3353 1
= 3686 3688
= 3686 1
+ 106 771
+ 5 3691
+ 1 3692
+ 3351 107
+ 3353 2926
= 1 3695
= 3695 1
+ 3381 2916
+ 3383 3384
= 3699 1
+ 1 3691
+ 5 3701
spec 3201 1 3202
spec 32 3691 3703
+ 771 2916
+ 5 3705
+ 790 3384
+ 17 3707
= 3708 25
= 3707 1
+ 1 3671
+ 5 3677
= 3712 8
spec 3522 106 3523
refl 3711
law 3715
subst 3713 3671 3691 3714 3716
+ 790 8
+ 5 1380
= 3718 3719
+ 2291 8
+ 2291 1
+ 5 3722
= 3721 3723
all 3724
spec 34 771 480
spec 3725 1 3726
spec 3720 106 3727
subst 3710 3711 3701 3717 3728
refl 3706
law 3730
subst 3709 3705 3701 3729 3731
+ 3383 1
+ 17 1380
= 3733 3734
+ 129 1
= 3736 3198
all 3737
spec 23 5 480
spec 3738 771 3739
spec 3735 2916 3740
subst 3700 3706 3702 3732 3741
subst 3700 3702 3693 3704 3742
+ 3381 107
+ 3383 2926
= 3745 3733
refl 3744
law 3747
subst 3746 107 2916 2929 3748
+ 1 2926
= 3695 3750
refl 3694
law 3752
subst 3751 3351 3381 3524 3753
subst 3697 3744 3698 3749 3754
subst 3697 3698 3693 3743 3755
subst 3696 3694 3693 3756 3753
+ 3691 13
+ 121 790
+ 5 17
+ 3759 3760
= 3761 1
+ 1 3381
+ 106 3763
+ 5 3383
+ 121 3765
= 3766 1
+ 106 3381
+ 1 3768
+ 121 3383
+ 5 3770
= 3771 8
+ 121 25
+ 17 122
= 3773 3774
spec 2939 5 2940
spec 3775 771 3776
refl 3769
law 3778
subst 3772 3768 3692 3777 3779
+ 121 8
+ 5 122
= 3781 3782
spec 2939 1 2940
spec 3783 3381 3784
subst 3767 3769 3693 3780 3785
+ 771 13
+ 106 3787
+ 790 3760
+ 121 3789
= 3790 122
= 3789 1
+ 1 3351
+ 5 3353
= 3794 8
refl 3793
law 3796
subst 3795 3351 3381 3524 3797
spec 3720 5 3727
subst 3792 3793 3763 3798 3799
refl 3788
law 3801
subst 3791 3787 3763 3800 3802
+ 3759 1
+ 121 1380
= 3804 3805
+ 3351 1
= 3807 2936
all 3808
spec 23 106 480
spec 3809 771 3810
spec 3806 13 3811
subst 3762 3788 3764 3803 3812
subst 3762 3764 3693 3786 3813
+ 3691 8
+ 3759 18
= 3816 3804
refl 3815
law 3818
subst 3817 8 13 3160 3819
+ 1 18
= 3686 3821
refl 3683
law 3823
subst 3822 3671 3691 3714 3824
subst 3690 3815 3758 3820 3825
subst 3690 3758 3693 3814 3826
subst 3690 3693 3694 3757 3827
subst 3689 107 17 3370 3828
subst 3687 3351 121 3360 3829
mp 3684 3685 3830
intro 3831
mp 3682 480 3832
intro 3833
gen 3834
mp 110 480 3835
intro 3836
dne 3837
mp 3676 480 3838
intro 3839
gen 3840
mp 125 480 3841
intro 3842
dne 3843
intro 3844
intro 3845
gen 3846
gen 3847
gen 3848
gen 3849
mp 139 3670 3850
intro 3851
= 3781 17
spec 1264 8 480
+ 771 18
= 3855 1
= 3855 13
= 1 121
+ 771 17
= 1 3859
refl 2926
law 3861
subst 3860 2926 106 480 3862
refl 106
law 3864
subst 3858 106 2926 3863 3865
+ 1 3384
+ 2926 1
+ 3859 5
= 1 3869
= 3869 1
+ 3384 1
+ 17 771
+ 3873 5
= 3874 1
+ 5 2354
spec 32 121 3703
+ 17 3351
= 3878 25
+ 1 771
= 1262 3880
spec 15 121 480
spec 3881 1 3882
refl 3782
law 3884
subst 3879 122 2354 3883 3885
+ 3873 1
+ 17 1262
= 3887 3888
spec 3738 121 3739
spec 3889 1 3890
subst 3875 3782 3876 3886 3891
subst 3875 3876 3867 3877 3892
= 3869 13
spec 3881 5 3882
refl 3868
law 3896
subst 3894 2926 3384 3895 3897
subst 3871 3872 3867 3893 3898
subst 3870 3868 3867 3899 3897
+ 121 13
+ 771 3760
= 3902 1
+ 5 3859
= 3904 8
refl 3750
law 3906
subst 3905 2926 3384 3895 3907
all 3720
spec 34 121 480
spec 3909 1 3910
spec 2938 5 3911
subst 3903 3750 3867 3908 3912
= 3855 1262
refl 3781
law 3915
subst 3914 8 13 3160 3916
subst 3856 3901 3867 3913 3917
subst 3856 3867 3868 3900 3918
subst 3857 2926 106 3866 3919
subst 3856 107 17 3370 3920
mp 3853 3854 3921
intro 3922
mp 1266 480 3923
intro 3924
gen 3925
mp 110 480 3926
intro 3927
dne 3928
mp 1780 480 3929
intro 3930
gen 3931
mp 110 480 3932
intro 3933
dne 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
mp 120 3852 3940
intro 3941
= 2007 1
spec 100 0 480
= 2980 1
subst 3945 5 1 480 3146
mp 3943 3944 3946
intro 3947
intro 3948
gen 3949
gen 3950
mp 105 3942 3951
intro 3952
= 649 178
spec 94 51 480
= 1 6
subst 3956 178 207 2029 3102
subst 2005 207 178 3957 2002
mp 3954 3955 3958
intro 3959
gen 3960
mp 97 3953 3961
intro 3962
spec 89 1 480
spec 3 1 480
mp 3 3964 3965
intro 3966
gen 3967
mp 92 3963 3968
intro 3969
= 536 1
spec 84 0 480
mp 3971 3972 2011
intro 3973
gen 3974
mp 87 3970 3975
intro 3976
+ 106 17
* 3978 5
= 3979 1
* 1 18
* 5 3978
= 3982 1
+ 1085 64
+ 2170 1082
= 3985 1
+ 70 64
+ 142 1082
= 3988 1677
spec 66 1 480
spec 65 5 3990
refl 3987
law 3992
subst 3989 64 59 3991 3993
+ 1 1082
= 3985 3995
spec 65 17 3990
refl 3984
law 3998
subst 3996 1085 70 3997 3999
subst 3986 3987 77 3994 4000
* 5 107
+ 2170 59
= 4002 4003
spec 73 17 2701
spec 4004 5 4005
subst 3983 3984 77 4001 4006
* 3978 1
* 1 3978
= 4008 4009
spec 66 18 480
spec 4010 1 4011
subst 3980 3981 77 4007 4012
gen 4013
gen 4014
gen 4015
mp 81 3977 4016
intro 4017
* 17 3126
* 17 178
+ 69 4020
= 4019 4021
imp 72 4022
all 4023
* 5 536
* 5 0
+ 59 4026
= 4025 4027
ind 72
* 17 2007
= 4030 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4034 4035
= 1 1729
mul0 5
law 4038
refl 4026
law 4040
subst 4037 4026 0 4039 4041
refl 4033
law 4043
subst 4036 0 4026 4042 4044
= 1 4034
add0 59
law 4047
subst 4046 4033 59 4048 4044
subst 4032 4033 4027 4045 4049
= 4030 70
refl 4025
law 4052
subst 4051 536 1 2011 4053
subst 4031 59 4027 4050 4054
mp 4028 4029 4055
* 106 3140
= 4057 1
* 17 9
s 18
* 106 4060
= 4061 1
+ 68 17
* 106 18
+ 4064 106
= 4065 1
+ 71 17
+ 1189 142
+ 4068 106
= 4069 1
+ 70 17
+ 69 4071
+ 142 106
+ 1189 4073
= 4074 1190
* 106 6
= 1 4076
mulS 17 1
law 4078
refl 4020
law 4080
subst 4077 4020 4071 4079 4081
refl 4072
law 4083
subst 4075 4071 4020 4082 4084
+ 4068 1
+ 1189 1677
= 4086 4087
+ 1199 5
+ 4089 1
+ 1199 8
= 4090 4091
all 4092
spec 23 69 480
spec 4093 70 4094
spec 4088 17 4095
subst 4070 4072 4021 4085 4096
= 4065 2916
refl 4063
law 4099
subst 4098 68 71 480 4100
subst 4066 4067 4021 4097 4101
mulS 17 8
law 4103
subst 4062 4063 4021 4102 4104
= 4057 982
addS 5 1
law 4107
refl 4019
law 4109
subst 4106 3126 9 4108 4110
subst 4058 4059 4021 4105 4111
intro 4112
gen 4113
mp 4024 4056 4114
gen 4115
gen 4116
mp 75 4018 4117
intro 4118
* 5 178
* 178 5
= 4120 4121
imp 65 4122
all 4123
* 1 0
= 4125 48
ind 65
= 4026 1
subst 1835 48 0 1833 1837
mul0 1
law 4130
subst 4128 0 48 4129 4131
mp 4126 4127 4132
* 17 6
= 4134 1
+ 59 5
+ 69 17
= 4137 1
+ 64 5
* 6 17
= 1 4140
spec 62 1 480
spec 61 5 4142
refl 4121
law 4144
subst 4141 4121 4139 4143 4145
= 4137 42
refl 4136
law 4148
subst 4147 59 64 480 4149
subst 4138 4139 4121 4146 4150
mulS 5 1
law 4152
subst 4135 4136 4121 4151 4153
intro 4154
gen 4155
mp 4124 4133 4156
gen 4157
mp 67 4119 4158
intro 4159
* 6 178
+ 4120 178
= 4161 4162
imp 61 4163
all 4164
* 178 0
+ 4125 0
= 4166 4167
ind 61
* 6 0
= 4170 1
+ 4026 0
= 1 4172
add0 4125
law 4174
refl 4167
law 4176
subst 4173 4167 4125 4175 4177
= 1 4026
refl 4125
law 4180
subst 4179 4125 0 4131 4181
subst 1068 4125 4167 4178 4182
mul0 178
law 4184
subst 4171 0 4167 4183 4185
mp 4168 4169 4186
* 153 6
= 4188 1
+ 58 6
* 153 5
+ 4191 153
= 4192 1
+ 60 6
+ 69 5
+ 4195 153
= 4196 1
+ 60 5
s 4198
+ 4195 17
s 4200
= 4201 1
+ 4136 1
s 4203
+ 4137 5
s 4205
= 4206 1
+ 4136 178
+ 4137 6
= 4209 3128
= 1 4134
refl 4120
law 4212
subst 4211 4120 4136 4153 4213
refl 4208
law 4215
subst 4210 4136 4120 4214 4216
= 1 4209
addS 4136 1
law 4219
subst 4218 4208 4204 4220 4216
subst 4207 4208 4162 4217 4221
= 4201 178
+ 4195 1
+ 4035 5
= 4224 4225
+ 1189 5
+ 4227 1
+ 1190 5
= 4228 4229
all 4230
spec 29 59 480
spec 4231 1 4232
spec 4226 5 4233
refl 4199
law 4235
subst 4223 4198 4203 4234 4236
subst 4202 4204 4162 4222 4237
addS 60 5
law 4239
subst 4197 4199 4162 4238 4240
= 4192 3132
refl 4190
law 4243
subst 4242 58 60 480 4244
subst 4193 4194 4162 4241 4245
mulS 6 1
law 4247
subst 4189 4190 4162 4246 4248
intro 4249
gen 4250
mp 4165 4187 4251
gen 4252
mp 63 4160 4253
intro 4254
* 51 178
= 4256 178
imp 56 4257
all 4258
* 51 0
= 4260 0
ind 56
mul0 51
law 4263
mp 4261 4262 4264
* 51 6
= 4266 1
+ 55 51
+ 592 51
= 4269 1
+ 55 0
s 4271
+ 592 0
s 4273
= 4274 1
subst 2021 55 1 480 2024
= 4274 178
add0 55
law 4278
refl 4272
law 4280
subst 4277 4271 55 4279 4281
subst 4275 1990 178 4276 4282
addS 55 0
law 4284
subst 4270 4272 178 4283 4285
mulS 51 1
law 4287
subst 4267 4268 178 4286 4288
intro 4289
gen 4290
mp 4259 4265 4291
mp 57 4255 4292
intro 4293
= 1784 1
+ 4125 1
+ 4026 5
= 4297 1
= 4297 13
refl 4296
law 4300
subst 4299 4125 0 4131 4301
subst 4298 2 1 3965 4302
mulS 1 0
law 4304
subst 4295 4296 1 4303 4305
gen 4306
mp 54 4294 4307
intro 4308
* 0 178
= 4310 0
imp 49 4311
all 4312
= 201 0
ind 49
mp 4314 4315 2863
* 0 6
= 4317 1
+ 48 0
+ 1834 0
= 4320 1
add0 48
law 4322
subst 4321 48 0 480 4323
mulS 0 1
law 4325
subst 4318 4319 0 4324 4326
intro 4327
gen 4328
mp 4313 4316 4329
mp 50 4309 4330
intro 4331
= 107 25
= 106 17
imp 4333 4334
= 122 8
= 121 5
imp 4336 4337
all 4338
spec 40 17 480
spec 4339 5 4340
spec 4335 1 4341
= 129 1
= 3240 1
spec 14 5 2001
subst 4344 13 8 4345 480
subst 4343 42 8 4346 3283
mp 36 4342 4347
intro 4348
gen 4349
gen 4350
gen 4351
mp 47 4332 4352
intro 4353
+ 17 178
= 4355 3126
imp 4356 37
imp 38 4357
all 4358
= 2007 536
imp 4360 98
ind 38
subst 3945 536 1 2011 480
subst 1134 2007 1 4363 3149
intro 4364
mp 4361 4362 4365
= 3235 9
inj 25 8
law 4368
+ 106 6
= 4370 1
subst 4371 3126 9 4108 480
= 1 4370
addS 17 1
law 4374
refl 4355
law 4376
subst 4373 4355 3235 4375 4377
subst 3238 4355 9 4372 4378
mp 4367 4369 4379
mp 36 480 4380
intro 4381
intro 4382
gen 4383
mp 4359 4366 4384
gen 4385
gen 4386
mp 41 4354 4387
intro 4388
+ 106 18
= 4390 1
+ 3978 5
= 4392 1
+ 3760 1
+ 17 106
+ 4395 1
+ 17 107
= 4396 4397
spec 3738 17 3739
spec 4398 1 4399
= 4392 13
spec 3251 5 3252
refl 19
law 4403
subst 4401 18 3760 4402 4404
subst 4393 4394 31 4400 4405
= 1 4392
+ 3978 1
+ 106 25
= 4408 4409
= 3868 3781
all 4411
spec 23 17 480
spec 4412 5 4413
spec 4410 1 4414
subst 4407 19 20 4415 4404
subst 4391 19 31 4406 4416
gen 4417
gen 4418
gen 4419
mp 35 4389 4420
intro 4421
+ 17 13
+ 129 17
= 1 4424
spec 4412 1 4413
spec 3737 5 4426
refl 26
law 4428
subst 4425 26 4423 4427 4429
= 4390 107
refl 20
law 4432
subst 4431 8 13 3160 4433
subst 4391 4423 26 4430 4434
subst 4393 20 26 4435 4415
gen 4436
gen 4437
gen 4438
mp 30 4422 4439
intro 4440
+ 18 178
+ 17 3126
= 4442 4443
imp 21 4444
all 4445
+ 8 0
+ 5 536
= 4447 4448
ind 21
+ 18 0
= 4451 1
= 18 25
= 1 2007
refl 536
law 4455
subst 4454 536 1 2011 4456
refl 8
law 4458
subst 4453 1 536 4457 4459
add0 8
law 4461
subst 4452 8 4448 4460 4462
mp 4449 4450 4463
+ 3978 6
= 4465 1
s 19
s 4392
= 4468 1
s 20
s 4390
= 4471 1
+ 17 9
+ 106 4060
= 4474 107
= 1 3140
subst 4476 3126 9 4108 3208
refl 4473
law 4478
subst 4475 9 3126 4477 4479
= 1 4474
addS 17 8
law 4482
subst 4481 4473 4470 4483 4479
subst 4472 4473 4443 4480 4484
= 4468 178
refl 4467
law 4487
subst 4486 19 20 480 4488
subst 4469 4470 4443 4485 4489
addS 18 1
law 4491
subst 4466 4467 4443 4490 4492
intro 4493
gen 4494
mp 4446 4464 4495
gen 4496
gen 4497
mp 24 4441 4498
intro 4499
+ 178 5
= 3126 4501
imp 14 4502
all 4503
= 536 2
ind 14
+ 0 5
= 1 4507
refl 2
law 4509
subst 4508 2 1 3965 4510
subst 3943 1 2 4511 2011
mp 4505 4506 4512
= 4060 1
s 13
+ 6 17
= 1 4516
spec 11 1 480
spec 10 5 4518
refl 4501
law 4520
subst 4517 4501 4515 4519 4521
= 4060 178
refl 9
law 4524
subst 4523 8 13 480 4525
subst 4514 4515 4501 4522 4526
subst 3141 9 4501 4527 4108
intro 4528
gen 4529
mp 4504 4513 4530
gen 4531
mp 16 4500 4532
intro 4533
+ 6 178
s 3126
= 4535 4536
imp 10 4537
all 4538
+ 178 0
= 4540 2006
ind 10
+ 6 0
= 4543 1
subst 3079 1 536 4457 3102
add0 178
law 4546
subst 4544 178 2006 4545 4547
mp 4541 4542 4548
+ 153 6
= 4550 1
s 7
s 3142
= 4553 1
s 9
s 4060
= 4556 178
refl 4555
law 4558
subst 4557 9 3126 4477 4559
= 4553 178
refl 4552
law 4562
subst 4561 7 9 480 4563
subst 4554 4555 4536 4560 4564
addS 6 1
law 4566
subst 4551 4552 4536 4565 4567
intro 4568
gen 4569
mp 4539 4549 4570
gen 4571
mp 12 4534 4572
intro 4573
+ 0 178
= 4575 178
imp 3 4576
all 4577
= 2858 0
ind 3
mp 4579 4580 2860
+ 0 6
= 4582 1
s 2
s 4507
= 4585 178
refl 4584
law 4587
subst 4586 2 1 480 4588
addS 0 1
law 4590
subst 4583 4584 178 4589 4591
intro 4592
gen 4593
mp 4578 4581 4594
mp 4 4574 4595"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) :=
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
