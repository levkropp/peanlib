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
  peanis_table% "v n2
s 0
z
= 1 2
v n1
= 4 2
imp 3 5
s 2
v n0
+ 7 8
v n3
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 4
+ 17 8
v n4
s 19
= 18 20
imp 21 13
all 22
imp 23 13
* 11 0
+ 25 8
= 26 20
imp 27 13
imp 24 28
imp 29 13
imp 30 13
all 31
imp 32 13
imp 16 33
imp 34 13
imp 6 35
imp 36 13
= 8 11
imp 3 38
= 18 11
imp 40 13
all 41
imp 42 13
* 11 8
+ 44 4
= 45 20
imp 46 13
all 47
imp 48 13
imp 49 13
imp 43 50
imp 51 13
imp 16 52
imp 53 13
imp 39 54
imp 55 13
* 1 4
+ 8 57
= 58 11
imp 56 59
imp 37 60
all 61
all 62
all 63
all 64"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 193 98
imp 265 80
all 266
imp 267 80
= 17 0
= 5 0
imp 269 270
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 268 284
imp 285 80
imp 271 286
imp 287 80
= 1 98
imp 269 289
= 7 98
imp 291 80
all 292
imp 293 80
* 98 1
+ 295 5
= 296 113
imp 297 80
all 298
imp 299 80
imp 300 80
imp 294 301
imp 302 80
imp 268 303
imp 304 80
imp 290 305
imp 306 80
+ 66 1
= 308 98
imp 309 80
imp 294 310
imp 311 80
imp 307 312
imp 288 313
imp 268 314
all 315
all 316
all 317
all 318
imp 307 309
imp 288 320
all 321
all 322
all 323
all 324
* 230 17
+ 5 326
= 327 1
* 145 5
+ 329 1
= 145 0
= 1 230
imp 331 332
= 193 230
imp 334 80
all 335
imp 336 80
= 7 230
imp 338 80
all 339
imp 340 80
* 230 1
+ 342 5
= 343 207
imp 344 80
all 345
imp 346 80
imp 347 80
imp 341 348
imp 349 80
imp 337 350
imp 351 80
imp 333 352
imp 353 80
imp 331 270
= 7 207
imp 356 80
all 357
imp 358 80
+ 326 1
= 360 207
imp 361 80
imp 359 362
imp 363 80
imp 364 80
all 365
imp 366 80
imp 337 367
imp 368 80
imp 355 369
imp 370 80
= 230 0
imp 372 269
= 193 207
imp 374 80
all 375
imp 376 80
= 7 210
imp 378 80
all 379
imp 380 80
* 207 98
+ 382 1
= 383 210
imp 384 80
imp 381 385
imp 386 80
imp 387 80
all 388
imp 389 80
imp 377 390
imp 391 80
imp 373 392
imp 393 80
= 1 207
imp 372 395
+ 218 5
= 397 210
imp 398 80
all 399
imp 400 80
imp 401 80
imp 359 402
imp 403 80
imp 377 404
imp 405 80
imp 396 406
imp 407 80
imp 408 361
imp 394 409
= 207 0
imp 411 270
= 193 210
imp 413 80
all 414
imp 415 80
v n6
s 417
= 7 418
imp 419 80
all 420
imp 421 80
* 210 17
+ 423 1
= 424 418
imp 425 80
imp 422 426
imp 427 80
imp 428 80
all 429
imp 430 80
imp 416 431
imp 432 80
imp 412 433
imp 434 80
= 1 210
imp 411 436
* 210 1
+ 438 5
= 439 418
imp 440 80
all 441
imp 442 80
imp 443 80
imp 381 444
imp 445 80
imp 416 446
imp 447 80
imp 437 448
imp 449 80
+ 215 1
= 451 210
imp 450 452
imp 435 453
all 454
v n7
s 456
= 277 457
imp 458 80
imp 275 459
imp 460 80
imp 461 80
all 462
imp 463 80
imp 268 464
imp 465 80
imp 271 466
imp 467 80
= 1 418
imp 269 469
= 296 457
imp 471 80
all 472
imp 473 80
imp 474 80
imp 294 475
imp 476 80
imp 268 477
imp 478 80
imp 470 479
imp 480 80
= 308 418
imp 481 482
imp 468 483
all 484
all 485
hyp
spec 324 230 487
spec 486 145 488
spec 455 5 489
spec 410 1 490
mp 371 491 487
mp 354 492 487
* 5 17
+ 5 494
+ 1 495
+ 326 5
= 1 497
= 497 1
+ 495 1
* 17 98
+ 17 501
+ 502 5
= 503 1
+ 1 494
+ 5 505
+ 98 8
+ 5 99
= 507 508
all 509
spec 34 5 487
spec 510 1 511
spec 32 494 512
+ 494 1
+ 5 514
+ 501 5
+ 17 516
= 517 25
+ 501 1
+ 1 501
= 519 520
spec 15 494 487
spec 521 1 522
refl 515
law 524
subst 518 514 505 523 525
+ 502 1
+ 17 519
= 527 528
+ 121 1
= 530 507
all 531
spec 23 5 487
spec 532 494 533
spec 529 1 534
subst 504 515 506 526 535
subst 504 506 496 513 536
= 497 13
= 326 1
+ 51 17
* 540 5
+ 51 98
* 542 17
= 543 1
* 51 5
+ 545 66
* 51 17
+ 547 276
= 548 1
+ 5 66
+ 17 276
= 551 25
* 1 98
= 295 553
spec 63 17 487
spec 554 5 555
refl 550
law 557
subst 552 66 494 556 558
+ 1 276
= 548 560
spec 53 5 487
refl 546
law 563
subst 561 545 5 562 564
subst 549 550 495 559 565
* 542 1
+ 52 295
= 567 568
+ 51 5
* 570 1
+ 52 56
= 571 572
all 573
spec 77 51 487
spec 574 17 575
spec 569 5 576
subst 544 546 495 566 577
* 1 17
= 326 579
= 230 1
+ 17 51
+ 1 98
= 99 583
spec 15 17 487
spec 584 51 585
+ 98 51
= 1 587
= 587 1
+ 17 0
s 590
+ 98 0
s 592
= 593 170
add0 17
law 595
refl 591
law 597
subst 594 590 17 596 598
addS 17 0
law 600
subst 589 591 145 599 601
refl 582
law 603
subst 588 582 145 602 604
subst 581 582 540 586 605
refl 329
law 607
subst 580 145 540 606 608
subst 539 541 495 578 609
refl 330
law 611
subst 538 329 495 610 612
subst 499 500 496 537 613
subst 498 330 496 614 612
= 327 8
+ 1 329
refl 617
law 618
subst 616 329 495 610 619
subst 328 496 330 615 620
subst 328 330 230 493 621
intro 622
intro 623
gen 624
gen 625
gen 626
gen 627
intro 628
imp 269 80
= 193 113
imp 631 80
all 632
imp 633 80
= 98 0
imp 635 269
+ 236 1
= 637 209
imp 638 80
imp 245 639
imp 640 80
imp 641 80
all 642
imp 643 80
imp 634 644
imp 645 80
imp 636 646
imp 647 80
= 1 113
imp 635 649
* 113 1
+ 651 5
= 652 209
imp 653 80
all 654
imp 655 80
imp 656 80
imp 275 657
imp 658 80
imp 634 659
imp 660 80
imp 650 661
imp 662 80
imp 663 281
imp 648 664
imp 634 665
= 193 209
imp 667 80
all 668
imp 669 80
= 113 0
imp 671 270
= 7 417
imp 673 80
all 674
imp 675 80
* 209 17
+ 677 1
= 678 417
imp 679 80
imp 676 680
imp 681 80
imp 682 80
all 683
imp 684 80
imp 670 685
imp 686 80
imp 672 687
imp 688 80
= 1 209
imp 671 690
* 209 1
+ 692 5
= 693 417
imp 694 80
all 695
imp 696 80
imp 697 80
imp 245 698
imp 699 80
imp 670 700
imp 701 80
imp 691 702
imp 703 80
imp 704 251
imp 689 705
imp 670 706
all 707
= 277 456
imp 709 80
imp 275 710
imp 711 80
imp 712 80
all 713
imp 714 80
imp 268 715
imp 716 80
imp 271 717
imp 718 80
= 1 417
imp 269 720
= 296 456
imp 722 80
all 723
imp 724 80
imp 725 80
imp 294 726
imp 727 80
imp 268 728
imp 729 80
imp 721 730
imp 731 80
= 308 417
imp 733 80
imp 294 734
imp 735 80
imp 732 736
imp 719 737
imp 268 738
all 739
all 740
spec 318 98 487
spec 741 17 742
spec 708 5 743
spec 666 1 744
= 0 17
imp 746 80
= 2 98
imp 748 80
all 749
imp 750 80
= 0 1
imp 752 80
imp 753 197
imp 88 754
spec 187 0 487
spec 755 17 756
spec 88 17 487
mp 751 757 758
refl 0
law 760
subst 168 0 17 487 761
mp 269 487 762
intro 763
mp 747 759 764
mp 268 745 765
mp 288 766 487
mp 307 767 487
mp 309 487 487
intro 769
intro 770
mp 311 768 771
intro 772
dne 773
mp 309 487 774
intro 775
+ 276 5
= 777 1
mp 290 487 487
intro 779
intro 780
mp 306 487 781
intro 782
dne 783
mp 269 784 487
spec 3 1 487
= 777 13
= 276 1
* 0 5
spec 49 5 487
= 276 579
refl 66
law 792
subst 791 17 0 487 793
subst 788 789 0 790 794
refl 308
law 796
subst 787 66 0 795 797
subst 778 2 1 786 798
subst 778 1 98 785 799
mp 309 487 800
intro 801
mp 630 776 802
intro 803
dne 804
intro 805
intro 806
gen 807
gen 808
gen 809
gen 810
mp 325 629 811
intro 812
mp 285 487 487
intro 814
intro 815
mp 287 487 816
intro 817
dne 818
mp 268 819 487
= 146 113
imp 821 80
all 822
imp 823 80
= 777 113
imp 825 80
imp 824 826
imp 827 80
+ 651 17
= 829 209
imp 830 80
all 831
imp 832 80
imp 833 80
imp 824 834
imp 835 80
imp 235 831
imp 837 80
* 209 113
+ 839 1
= 840 417
imp 841 80
imp 676 842
imp 843 80
= 98 1
= 5 17
imp 846 80
imp 845 847
= 146 209
imp 849 80
all 850
imp 851 80
+ 236 5
= 853 209
imp 854 80
imp 852 855
imp 856 80
= 231 417
imp 858 80
all 859
imp 860 80
+ 839 17
= 862 417
imp 863 80
imp 861 864
imp 865 80
* 209 5
+ 867 1
= 868 417
imp 869 80
imp 676 870
imp 871 80
= 113 5
imp 873 254
imp 874 80
imp 872 875
imp 866 876
= 208 456
imp 878 80
all 879
imp 880 80
* 417 209
+ 882 98
= 883 456
imp 884 80
imp 881 885
imp 886 80
= 7 456
imp 888 80
all 889
imp 890 80
* 417 5
+ 892 1
= 893 456
imp 894 80
imp 891 895
imp 896 80
= 209 5
imp 845 80
imp 898 899
imp 900 80
imp 897 901
imp 887 902
all 903
v n8
= 231 905
imp 906 80
all 907
imp 908 80
* 456 417
+ 910 17
= 911 905
imp 912 80
imp 909 913
imp 914 80
= 7 905
imp 916 80
all 917
imp 918 80
* 456 5
+ 920 1
= 921 905
imp 922 80
imp 919 923
imp 924 80
= 417 5
imp 926 254
imp 927 80
imp 925 928
imp 915 929
all 930
all 931
v n9
= 231 933
imp 934 80
all 935
imp 936 80
* 905 98
+ 938 17
= 939 933
imp 940 80
imp 937 941
imp 942 80
= 7 933
imp 944 80
all 945
imp 946 80
* 905 5
+ 948 1
= 949 933
imp 950 80
imp 947 951
imp 952 80
imp 953 256
imp 943 954
all 955
all 956
all 957
v n10
= 237 959
imp 960 80
imp 235 961
imp 962 80
= 247 959
imp 964 80
imp 245 965
imp 966 80
imp 967 256
imp 963 968
all 969
all 970
all 971
all 972
spec 263 209 487
spec 973 113 974
spec 958 98 975
spec 932 5 976
spec 904 1 977
spec 877 17 978
mp 857 979 487
mp 838 980 487
mp 846 487 487
intro 982
intro 983
mp 848 981 984
intro 985
dne 986
subst 844 5 17 987 487
intro 988
mp 235 487 487
mp 830 990 487
intro 991
mp 838 989 992
mp 241 487 993
intro 994
gen 995
mp 832 487 996
intro 997
dne 998
intro 999
mp 833 487 487
intro 1001
intro 1002
mp 835 487 1003
intro 1004
dne 1005
mp 833 1000 1006
intro 1007
mp 824 487 487
intro 1009
intro 1010
mp 835 487 1011
intro 1012
dne 1013
mp 824 1008 1014
intro 1015
= 5 113
imp 635 1017
imp 634 836
imp 1019 80
imp 1018 1020
mp 1019 487 487
intro 1022
intro 1023
mp 1021 487 1024
intro 1025
dne 1026
mp 634 1027 487
mp 836 1016 1028
intro 1029
mp 278 487 487
intro 1031
intro 1032
mp 280 487 1033
intro 1034
dne 1035
mp 278 1030 1036
intro 1037
mp 275 487 487
intro 1039
intro 1040
mp 280 487 1041
intro 1042
dne 1043
mp 275 1038 1044
intro 1045
mp 281 1046 487
mp 828 487 1047
intro 1048
gen 1049
mp 283 820 1050
intro 1051
dne 1052
intro 1053
intro 1054
intro 1055
gen 1056
gen 1057
gen 1058
gen 1059
mp 319 813 1060
intro 1061
= 209 170
imp 1063 80
all 1064
spec 198 113 487
= 208 5
imp 1067 80
all 1068
imp 1069 80
imp 1070 197
imp 377 1071
= 193 17
imp 1073 80
all 1074
imp 1075 80
imp 94 197
imp 1076 1077
all 1078
spec 111 51 487
spec 1079 145 1080
spec 1072 113 1081
= 193 6
imp 1083 80
all 1084
imp 1085 80
imp 88 1086
spec 152 0 487
spec 1087 17 1088
mp 751 1089 758
mp 337 1082 1090
intro 990
intro 1092
mp 240 487 1093
intro 1094
dne 1095
mp 235 1091 1096
mp 670 1066 1097
= 113 17
imp 252 80
imp 1099 1100
imp 1101 80
= 208 6
imp 1103 80
all 1104
imp 1105 80
* 170 113
+ 1107 98
= 1108 417
imp 1109 80
imp 1106 1110
imp 1111 80
* 170 17
+ 1113 5
= 1114 417
imp 1115 80
imp 150 1116
imp 1117 80
= 99 209
imp 1119 80
all 1120
imp 1121 80
+ 209 1
= 1123 98
imp 1124 80
all 1125
imp 1126 80
+ 417 1
= 1128 5
imp 1129 80
all 1130
imp 1131 80
= 8 417
imp 1133 80
all 1134
imp 1135 80
= 209 1
imp 1136 1137
imp 1132 1138
spec 191 113 487
spec 1139 17 1140
= 231 145
imp 1142 80
all 1143
imp 1144 80
* 6 98
+ 1146 17
= 1147 456
+ 55 113
= 1149 456
= 8 113
imp 1151 80
all 1152
imp 1153 80
imp 1150 1154
imp 1148 1155
imp 1145 1156
= 208 230
imp 1158 80
all 1159
imp 1160 80
+ 329 98
= 1162 905
* 145 1
+ 1164 209
= 1165 905
imp 1166 181
imp 1163 1167
imp 1161 1168
all 1169
+ 210 1
= 1171 207
imp 1172 80
all 1173
imp 1174 80
* 230 5
+ 1176 113
= 1177 933
+ 342 17
= 1179 933
imp 1180 181
imp 1178 1181
imp 1175 1182
all 1183
all 1184
= 216 959
= 219 959
imp 1187 181
imp 1186 1188
imp 214 1189
all 1190
all 1191
all 1192
v n11
= 216 1194
= 219 1194
imp 1196 181
imp 1195 1197
imp 214 1198
all 1199
all 1200
all 1201
all 1202
spec 228 417 487
spec 1203 1 1204
spec 1193 5 1205
spec 1185 98 1206
spec 1170 17 1207
spec 1157 113 1208
mp 150 1209 487
mp 1115 1210 487
mp 1109 1211 487
mp 1127 1141 1212
= 1171 145
imp 1214 80
all 1215
imp 1216 80
* 6 209
+ 1218 113
= 1219 456
+ 55 17
= 1221 456
imp 1222 1136
imp 1220 1223
imp 1217 1224
+ 418 1
= 1226 230
imp 1227 80
all 1228
imp 1229 80
+ 329 209
= 1231 905
+ 1164 98
= 1233 905
imp 1234 181
imp 1232 1235
imp 1230 1236
all 1237
+ 457 1
= 1239 207
imp 1240 80
all 1241
imp 1242 80
+ 1176 417
= 1244 933
imp 1245 1181
imp 1243 1246
all 1247
all 1248
spec 1193 98 1205
spec 1249 5 1250
spec 1238 113 1251
spec 1225 17 1252
mp 1106 1253 487
mp 1109 1254 487
mp 1115 1255 487
mp 1122 1213 1256
mp 1099 487 1257
+ 1107 5
= 1108 1259
+ 1 113
= 1261 42
imp 1262 1099
+ 1 209
= 1264 13
imp 1265 898
all 1266
spec 46 98 487
spec 1267 5 1268
spec 1263 1107 1269
= 1219 1
= 456 1
= 1147 1221
refl 113
law 1274
subst 690 113 17 1257 1275
refl 1114
law 1277
subst 1273 17 113 1276 1278
= 1 1147
subst 1280 1114 417 487 1278
subst 1272 1114 1259 1279 1281
subst 1271 417 1259 1282 487
mp 1260 1270 1283
mp 252 1258 1284
intro 1285
intro 1286
mp 1115 487 487
intro 1288
intro 1289
mp 1117 487 1290
intro 1291
dne 1292
mp 1115 1287 1293
intro 1294
mp 150 487 487
intro 1296
intro 1297
mp 1117 487 1298
intro 1299
dne 1300
mp 150 1295 1301
intro 1302
= 231 5
imp 1304 80
all 1305
imp 1306 80
+ 553 17
= 1308 456
imp 1309 80
imp 1307 1310
imp 1311 80
subst 1312 209 170 487 487
mp 1118 1303 1313
intro 1314
mp 1109 487 487
intro 1316
intro 1317
mp 1111 487 1318
intro 1319
dne 1320
mp 1109 1315 1321
intro 1322
mp 1106 487 487
intro 1324
intro 1325
mp 1111 487 1326
intro 1327
dne 1328
mp 1106 1323 1329
intro 1330
= 1171 5
imp 1332 80
all 1333
imp 1334 80
* 1 209
+ 1336 113
= 1337 456
imp 1338 80
imp 1335 1339
imp 1340 80
subst 1341 209 170 487 487
mp 1112 1331 1342
mp 1102 487 1343
intro 1344
gen 1345
mp 1065 1098 1346
intro 1347
dne 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
gen 1354
gen 1355
gen 1356
mp 264 1062 1357
intro 1358
+ 423 113
s 1360
+ 1361 1
= 1362 1360
imp 1363 80
all 1364
imp 1365 80
spec 158 216 487
* 210 5
+ 1368 98
+ 1369 1
= 1370 1360
imp 1371 80
all 1372
imp 1373 80
= 1362 1369
imp 1375 80
all 1376
imp 1377 80
* 418 98
+ 1379 209
s 1380
+ 1381 1
* 418 17
+ 1383 113
= 1382 1384
imp 1385 80
all 1386
imp 1387 80
+ 1384 1
= 1389 5
imp 1390 80
all 1391
imp 1392 80
= 1382 5
imp 1394 80
all 1395
imp 1396 80
imp 1393 1397
imp 1388 1398
* 457 113
+ 1400 417
s 1401
+ 1402 1
= 1403 17
imp 1404 80
all 1405
imp 1406 80
= 1403 5
imp 1408 80
all 1409
imp 1410 80
imp 94 1411
imp 1407 1412
all 1413
s 216
spec 111 1415 487
spec 1414 219 1416
spec 1399 216 1417
+ 423 210
+ 1419 1
= 1420 1369
imp 1421 80
all 1422
imp 1423 80
= 1362 1419
imp 1425 80
all 1426
imp 1427 80
+ 1379 418
= 1382 1429
imp 1430 80
all 1431
imp 1432 80
+ 1429 1
= 1434 5
imp 1435 80
all 1436
imp 1437 80
imp 1438 1397
imp 1433 1439
+ 215 207
spec 1414 1441 1416
spec 1440 219 1442
+ 423 207
+ 1444 1
= 1445 1419
imp 1446 80
all 1447
imp 1448 80
= 1362 1444
imp 1450 80
all 1451
imp 1452 80
+ 1379 210
= 1382 1454
imp 1455 80
all 1456
imp 1457 80
+ 1454 1
= 1459 5
imp 1460 80
all 1461
imp 1462 80
imp 1463 1397
imp 1458 1464
+ 215 230
spec 1414 1466 1416
spec 1465 1441 1467
= 1415 1466
= 1361 1
imp 1470 1397
spec 96 1415 487
spec 1471 1466 1472
= 1 1444
addS 215 98
law 1475
refl 1466
law 1477
subst 1474 1466 1415 1476 1478
mp 1469 1473 1479
mp 1453 1468 1480
= 424 423
imp 1482 80
all 1483
imp 1484 80
+ 1379 1
= 1486 1379
imp 1487 80
all 1488
imp 1489 80
+ 1379 5
= 1459 1491
imp 1492 80
all 1493
imp 1494 80
imp 1335 1495
imp 1490 1496
+ 1400 1
= 1498 1400
imp 1499 80
all 1500
imp 1501 80
+ 1400 17
+ 1503 1
+ 1400 5
= 1504 1505
imp 1506 80
all 1507
imp 1508 80
imp 94 1509
imp 1502 1510
all 1511
s 905
* 1513 209
+ 1514 1
= 1515 98
imp 1516 80
all 1517
imp 1518 80
+ 1514 17
+ 1520 1
= 1521 121
imp 1522 80
all 1523
imp 1524 80
imp 94 1525
imp 1519 1526
all 1527
all 1528
spec 130 215 487
spec 1529 215 1530
spec 1512 230 1531
spec 1497 207 1532
spec 83 215 487
mp 1485 1533 1534
mp 214 1535 487
mp 1449 1481 1536
mp 1428 1443 1537
+ 1368 1
= 1539 1369
imp 1540 80
all 1541
imp 1542 80
= 1420 1368
imp 1544 80
all 1545
imp 1546 80
= 1434 1383
imp 1548 80
all 1549
imp 1550 80
+ 1383 1
= 1552 5
imp 1553 80
all 1554
imp 1555 80
imp 1556 1438
imp 1551 1557
+ 1400 457
+ 1559 1
= 1560 17
imp 1561 80
all 1562
imp 1563 80
= 1560 5
imp 1565 80
all 1566
imp 1567 80
imp 94 1568
imp 1564 1569
all 1570
spec 111 1441 487
spec 1571 218 1572
spec 1558 219 1573
* 210 145
+ 1575 1
= 1576 1368
imp 1577 80
all 1578
imp 1579 80
= 1420 1575
imp 1581 80
all 1582
imp 1583 80
* 418 230
= 1434 1585
imp 1586 80
all 1587
imp 1588 80
+ 1585 1
= 1590 5
imp 1591 80
all 1592
imp 1593 80
imp 1594 1438
imp 1589 1595
* 207 6
spec 1571 1597 1572
spec 1596 218 1598
= 1441 1597
= 1419 1
imp 1601 1438
spec 96 1441 487
spec 1602 1597 1603
= 1 1575
mulS 207 5
law 1606
refl 1597
law 1608
subst 1605 1597 1441 1607 1609
mp 1600 1604 1610
mp 1584 1599 1611
= 1171 210
imp 1613 80
all 1614
imp 1615 80
= 1226 418
imp 1617 80
all 1618
imp 1619 80
* 418 5
= 1590 1621
imp 1622 80
all 1623
imp 1624 80
imp 1307 1625
imp 1620 1626
= 1239 457
imp 1628 80
all 1629
imp 1630 80
* 457 17
+ 1632 1
* 457 5
= 1633 1634
imp 1635 80
all 1636
imp 1637 80
imp 94 1638
imp 1631 1639
all 1640
+ 1513 1
= 1642 98
imp 1643 80
all 1644
imp 1645 80
* 1513 17
+ 1647 1
= 1648 134
imp 1649 80
all 1650
imp 1651 80
imp 94 1652
imp 1646 1653
all 1654
all 1655
spec 143 207 487
spec 1656 207 1657
spec 1641 6 1658
spec 1627 1 1659
spec 83 207 487
mp 1616 1660 1661
mp 163 1662 487
mp 1580 1612 1663
mp 1547 1574 1664
= 219 219
spec 1541 17 487
refl 219
law 1668
mp 1666 1667 1669
intro 1670
mp 1543 1665 1671
mp 1424 1538 1672
mp 1378 1418 1673
= 219 216
= 1369 1
imp 1676 1393
spec 96 219 487
spec 1677 216 1678
= 1 1360
refl 216
law 1681
subst 1680 216 209 487 1682
subst 1676 209 216 1683 487
mp 1675 1679 1684
mp 1374 1674 1685
mp 1366 1367 1686
intro 1687
imp 181 80
spec 205 1 487
spec 204 5 1690
mp 1689 1691 487
mp 163 1688 1692
intro 1693
dne 1694
intro 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
gen 1701
gen 1702
gen 1703
mp 229 1359 1704
intro 1705
= 1 5
imp 1707 80
spec 187 1 487
spec 186 5 1709
imp 107 80
= 8 98
imp 1712 80
all 1713
imp 1714 80
imp 1711 1715
spec 183 5 487
spec 1716 1 1717
mp 177 1718 487
mp 181 1710 1719
imp 253 107
spec 96 5 487
spec 1721 1 1722
refl 1
law 1724
subst 1707 1 5 487 1725
mp 90 1723 1726
mp 94 487 1727
intro 1728
mp 1708 1720 1729
intro 1730
gen 1731
gen 1732
mp 206 1706 1733
intro 1734
spec 175 1 487
imp 197 753
spec 166 0 487
spec 1737 1 1738
mp 197 1739 487
subst 1707 1 0 487 1725
mp 752 1740 1741
intro 1742
mp 169 1736 1743
intro 1744
gen 1745
mp 199 1735 1746
intro 1747
= 146 17
imp 1749 80
all 1750
imp 1751 80
spec 158 5 487
= 231 17
imp 1754 80
all 1755
imp 1756 80
imp 94 1307
imp 1757 1758
= 208 17
imp 1760 80
all 1761
imp 1762 80
imp 94 1070
imp 1763 1764
all 1765
spec 111 6 487
spec 1766 1 1767
spec 1759 5 1768
imp 254 1307
imp 107 1770
spec 187 5 487
spec 1771 1 1772
mp 94 1773 487
mp 164 1774 487
mp 163 1769 1775
mp 181 1776 487
mp 1752 1753 1777
intro 1778
dne 1779
intro 1780
intro 1781
gen 1782
gen 1783
mp 192 1748 1784
intro 1785
mp 169 1736 487
= 208 98
imp 1788 80
all 1789
imp 1790 80
spec 1789 1 487
+ 207 5
= 1793 1
= 1 119
refl 121
law 1796
subst 1795 121 17 487 1797
refl 17
law 1799
subst 289 17 121 1798 1800
= 1793 114
= 1 17
refl 5
law 1804
subst 1803 5 170 487 1805
+ 51 583
+ 98 170
+ 113 6
= 1 1809
= 1809 1
+ 98 193
+ 113 570
= 1813 1
+ 51 99
+ 113 5
+ 51 1816
= 1817 193
= 114 1261
spec 15 98 487
spec 1819 1 1820
refl 1815
law 1822
subst 1818 99 583 1821 1823
+ 113 193
+ 51 114
= 1825 1826
+ 209 8
+ 5 1123
= 1828 1829
all 1830
spec 34 98 487
spec 1831 51 1832
spec 1827 1 1833
subst 1814 1815 1807 1824 1834
= 1809 114
= 6 1
+ 1 51
spec 15 1 487
spec 14 51 1839
+ 5 51
= 1 1841
= 1841 1
+ 1 0
s 1844
+ 5 0
s 1846
= 1847 170
add0 1
law 1849
refl 1845
law 1851
subst 1848 1844 1 1850 1852
addS 1 0
law 1854
subst 1843 1845 170 1853 1855
refl 1838
law 1857
subst 1842 1838 170 1856 1858
subst 1837 1838 193 1840 1859
refl 1808
law 1861
subst 1836 170 193 1860 1862
subst 1811 1812 1807 1835 1863
subst 1810 1808 1807 1864 1862
+ 542 1
+ 51 113
+ 1867 5
= 1868 1
+ 1867 1
= 1870 1826
+ 570 1
+ 51 8
= 1872 1873
all 1874
spec 23 51 487
spec 1875 98 1876
spec 1871 1 1877
subst 1869 1815 1807 1824 1878
= 1793 13
= 207 1
spec 1819 51 1820
+ 113 51
= 1 1883
= 1883 1
+ 113 0
s 1886
= 1887 170
add0 98
law 1889
refl 593
law 1891
subst 1888 592 98 1890 1892
addS 98 0
law 1894
subst 1885 593 230 1893 1895
refl 587
law 1897
subst 1884 587 230 1896 1898
subst 1881 587 542 1882 1899
refl 231
law 1901
subst 1880 230 542 1900 1902
subst 1794 1866 1807 1879 1903
subst 1794 1807 1808 1865 1904
subst 1802 170 5 1806 1905
subst 1794 121 17 1801 1906
mp 1754 1792 1907
intro 1908
mp 1791 487 1909
intro 1910
gen 1911
mp 173 1787 1912
intro 1913
dne 1914
mp 1757 487 1915
intro 1916
= 98 99
= 1 592
refl 590
law 1920
subst 1919 590 17 596 1921
subst 1918 0 1 1741 1922
subst 845 25 5 487 1923
mp 37 487 1924
intro 1925
dne 1926
mp 1757 487 1927
intro 1928
mp 169 1917 1929
intro 1930
dne 1931
mp 1757 487 1932
intro 1933
gen 1934
mp 93 487 1935
intro 1936
dne 1937
intro 1938
intro 1939
gen 1940
gen 1941
mp 188 1786 1942
intro 1943
imp 163 80
= 8 145
imp 1946 80
all 1947
imp 1948 80
imp 1945 1949
all 1950
imp 183 1951
all 1952
imp 88 80
= 8 0
imp 1955 80
all 1956
imp 1957 80
imp 1954 1958
all 1959
ind 183
spec 88 1 487
mp 88 487 1962
intro 1963
dne 1964
intro 1965
gen 1966
mp 1960 1961 1967
= 25 230
imp 1969 80
all 1970
imp 1971 80
= 8 207
imp 1973 80
all 1974
imp 1975 80
spec 152 1 487
spec 151 17 1977
= 114 5
imp 1979 80
all 1980
imp 1981 80
imp 1982 80
imp 1983 1154
spec 1984 1 487
imp 1982 1106
spec 152 17 487
spec 1986 1 1987
mp 107 1988 487
subst 1070 170 5 1806 1989
mp 1757 487 1990
intro 1991
mp 1711 1985 1992
mp 1715 1978 1993
subst 1976 170 5 1806 1994
mp 1972 487 1995
intro 1996
gen 1997
mp 173 1787 1998
intro 1999
dne 2000
mp 1949 487 2001
intro 2002
= 8 230
imp 2004 80
all 2005
imp 2006 80
spec 88 6 487
subst 2007 0 1 1741 2008
mp 1949 487 2009
intro 2010
mp 169 2003 2011
intro 2012
dne 2013
intro 2014
gen 2015
intro 2016
gen 2017
mp 1953 1968 2018
mp 184 1944 2019
intro 2020
= 170 0
imp 2022 80
= 6 170
imp 2024 80
all 2025
imp 2026 80
imp 2023 2027
imp 175 2028
all 2029
= 0 0
imp 2031 80
= 0 170
imp 2033 80
all 2034
imp 2035 80
imp 2032 2036
ind 175
mp 2031 487 761
intro 2039
dne 2040
intro 2041
mp 2037 2038 2042
= 170 170
spec 2025 1 487
refl 170
law 2046
mp 2044 2045 2047
intro 2048
intro 2049
intro 2050
gen 2051
mp 2030 2043 2052
mp 176 2021 2053
intro 2054
mp 163 1769 487
spec 96 1 487
spec 95 5 2057
subst 1803 5 1 487 1805
mp 1707 2058 2059
mp 181 2056 2060
mp 1752 1753 2061
intro 2062
intro 2063
gen 2064
gen 2065
mp 167 2055 2066
intro 2067
nz 1
law 2069
+ 5 170
= 2071 1846
+ 1 6
= 2073 1844
= 6 0
imp 2074 2075
+ 1 145
= 2077 13
= 145 5
imp 2078 2079
all 2080
spec 46 170 487
spec 2081 0 2082
spec 2076 5 2083
+ 17 6
= 2085 1
+ 145 5
= 2087 1
= 1 590
add0 5
law 2090
refl 1846
law 2092
subst 2089 1846 5 2091 2093
subst 2088 5 1846 2094 487
+ 51 13
= 1 2087
+ 540 5
= 2098 1
+ 51 18
= 2100 193
= 25 42
spec 15 5 487
spec 2102 1 2103
refl 1873
law 2105
subst 2101 8 13 2104 2106
+ 540 1
+ 51 25
= 2108 2109
spec 1875 5 1876
spec 2110 1 2111
subst 2099 1873 2096 2107 2112
= 2087 13
= 145 1
spec 2102 51 2103
= 1 582
= 582 1
= 591 170
refl 1847
law 2120
subst 2119 1846 5 2091 2121
addS 5 0
law 2123
subst 2118 1847 6 2122 2124
refl 1841
law 2126
subst 2117 1841 6 2125 2127
subst 2115 1841 570 2116 2128
refl 7
law 2130
subst 2114 6 570 2129 2131
subst 2088 1872 2096 2113 2132
subst 2097 7 2096 2133 2131
+ 5 193
+ 17 570
= 2136 1
+ 17 193
= 2138 2109
spec 510 51 511
spec 2139 1 2140
subst 2137 1873 2096 2107 2141
= 2085 25
refl 2071
law 2144
subst 2143 170 193 1860 2145
subst 2086 2135 2096 2142 2146
subst 2086 2096 7 2134 2147
subst 2086 7 1846 2095 2148
mp 2072 2084 2149
mp 2022 2070 2150
mp 80 487 2151
intro 2152
gen 2153
mp 156 487 2154
intro 2155
dne 2156
intro 2157
gen 2158
mp 159 2068 2159
intro 2160
spec 1143 1 487
+ 230 5
= 2163 170
= 1 121
refl 25
law 2166
subst 2165 25 5 487 2167
subst 1803 5 25 2168 1805
= 2163 1
+ 51 42
s 25
s 121
= 1 2173
= 2173 1
+ 42 51
+ 5 98
+ 2177 51
= 2178 1
+ 1 540
= 2135 1873
spec 34 1 487
spec 33 51 2182
spec 2181 17 2183
+ 1 582
+ 5 587
= 2186 8
refl 2185
law 2188
subst 2187 582 540 586 2189
+ 2177 1
= 2191 508
spec 23 1 487
spec 22 17 2193
spec 2192 51 2194
subst 2179 2185 2180 2190 2195
subst 2179 2180 2171 2184 2196
s 42
= 1 2178
+ 42 0
s 2200
+ 2177 0
s 2202
= 2203 170
add0 42
law 2205
refl 2201
law 2207
subst 2204 2200 42 2206 2208
addS 42 0
law 2210
subst 2179 2201 2198 2209 2211
refl 2176
law 2213
subst 2199 2176 2198 2212 2214
= 2173 170
spec 584 1 585
refl 2172
law 2218
subst 2216 25 42 2217 2219
subst 2175 2198 2176 2215 2220
subst 2175 2176 2171 2197 2221
subst 2174 2172 2171 2222 2219
+ 542 5
= 2224 1
+ 51 121
= 2226 193
refl 2109
law 2228
subst 2227 25 42 2217 2229
= 1866 1815
spec 1875 17 1876
spec 2231 1 2232
subst 2225 2109 2171 2230 2233
= 2163 13
refl 146
law 2236
subst 2235 145 540 606 2237
subst 2170 2108 2171 2234 2238
subst 2170 2171 2172 2223 2239
subst 2164 25 5 2169 2240
mp 147 2162 2241
intro 2242
mp 1145 487 2243
intro 2244
gen 2245
mp 93 487 2246
intro 2247
dne 2248
intro 2249
gen 2250
gen 2251
mp 153 2161 2252
intro 2253
* 209 98
+ 2255 1
= 2256 132
imp 2257 80
all 2258
imp 2259 80
* 417 113
+ 2261 1
= 2262 2255
imp 2263 80
all 2264
imp 2265 80
* 5 98
+ 2267 651
+ 2255 2268
= 2269 132
spec 2264 2268 487
* 17 113
+ 2272 61
+ 2261 2273
= 2274 553
+ 209 5
+ 417 17
= 1 2277
refl 2276
law 2279
subst 2278 2276 113 487 2280
subst 690 113 2276 2281 1275
* 2277 5
+ 2272 2283
+ 2261 2284
* 2277 1
= 2285 2286
= 1 1816
refl 99
law 2289
subst 2288 99 17 487 2290
subst 289 17 99 2291 1800
= 2285 1
* 98 209
+ 2267 2294
+ 1336 2295
+ 61 2296
* 2276 99
* 2277 1816
= 1 2299
= 2299 1
+ 5 209
* 2302 583
+ 17 417
+ 5 113
* 2304 2305
= 2306 1
+ 61 2267
+ 1336 2294
+ 2308 2309
+ 494 2272
* 5 417
* 113 417
+ 2312 2313
+ 2311 2314
= 2315 1
+ 2267 2309
+ 61 2317
+ 2272 2314
+ 494 2319
= 2320 514
+ 2312 1
+ 2272 2322
+ 2272 1
+ 2312 2324
= 2323 2325
+ 2294 8
+ 2294 1
+ 5 2328
= 2327 2329
all 2330
spec 34 2267 487
spec 2331 1336 2332
spec 2326 2294 2333
refl 2318
law 2335
subst 2321 2317 2296 2334 2336
+ 2311 1
+ 494 2324
= 2338 2339
+ 516 1
+ 501 8
= 2341 2342
all 2343
spec 23 61 487
spec 2344 2267 2345
spec 2340 2309 2346
subst 2316 2318 2297 2337 2347
* 5 583
* 209 583
+ 2349 2350
* 17 2305
* 417 2305
+ 2352 2353
= 2354 1
+ 2308 2350
+ 2311 2353
= 2357 2338
= 2353 1
+ 692 2255
+ 892 2261
= 2361 1
+ 1336 2255
+ 2312 2261
= 2364 2322
* 417 1
* 1 417
= 2366 2367
spec 63 209 487
spec 2368 98 2369
refl 2363
law 2371
subst 2365 2255 2294 2370 2372
+ 1 2261
= 2361 2374
spec 2368 1 2369
refl 2360
law 2377
subst 2375 692 1336 2376 2378
subst 2362 2363 2309 2373 2379
* 417 8
+ 892 2366
= 2381 2382
* 456 8
* 456 1
+ 920 2385
= 2384 2386
all 2387
spec 71 209 487
spec 2388 1 2389
spec 2383 98 2390
subst 2359 2360 2309 2380 2391
refl 2356
law 2393
subst 2358 2350 2309 2392 2394
+ 1 2353
= 2354 2396
= 2352 1
+ 56 2267
+ 66 2272
+ 1 2272
= 2400 2401
= 67 579
spec 63 5 487
spec 2403 1 2404
refl 2399
law 2406
subst 2402 56 61 2405 2407
* 98 8
+ 134 295
= 2409 2410
all 2411
spec 71 5 487
spec 2412 1 2413
spec 69 98 2414
subst 2398 2399 2308 2408 2415
refl 2351
law 2417
subst 2397 2349 2308 2416 2418
subst 2355 2356 2310 2395 2419
* 2304 1
+ 67 2366
= 2421 2422
* 121 1
+ 295 56
= 2424 2425
all 2426
spec 77 5 487
spec 2427 209 2428
spec 2423 583 2429
subst 2307 2351 2310 2420 2430
subst 2307 2310 2297 2348 2431
* 2302 99
* 2304 1816
= 2434 2421
refl 2433
law 2436
subst 2435 99 583 1821 2437
* 1 1816
= 2299 2439
+ 1 417
= 1128 2441
spec 15 209 487
spec 2442 5 2443
refl 2298
law 2445
subst 2440 2276 2302 2444 2446
subst 2301 2433 2303 2438 2447
subst 2301 2303 2297 2432 2448
subst 2300 2298 2297 2449 2446
+ 1336 2267
+ 61 2451
+ 2294 2452
+ 2312 2272
+ 494 2454
+ 2313 2455
= 2456 1
+ 2294 2451
+ 61 2458
+ 2313 2454
+ 494 2460
= 2461 514
= 2460 1
+ 2294 2267
+ 1336 2464
+ 2313 2272
+ 2312 2466
= 2467 2322
+ 2313 1
+ 1 2313
= 2469 2470
spec 15 2294 487
spec 2471 2267 2472
refl 2465
law 2474
subst 2468 2464 2295 2473 2475
+ 2313 2322
+ 2312 2469
= 2477 2478
* 209 456
+ 2480 8
+ 2480 1
+ 5 2482
= 2481 2483
all 2484
spec 34 2294 487
spec 2485 1336 2486
spec 2479 2267 2487
subst 2463 2465 2296 2476 2488
refl 2459
law 2490
subst 2462 2458 2296 2489 2491
+ 2313 514
+ 494 2469
= 2493 2494
spec 2485 61 2486
spec 2495 2451 2496
subst 2457 2459 2297 2492 2497
* 2276 1
+ 2267 2499
+ 2294 2500
+ 2313 2284
= 2502 2469
= 2284 1
+ 61 1336
+ 2267 2505
+ 494 2312
+ 2272 2507
= 2508 1
+ 2267 1336
+ 61 2510
+ 2272 2312
+ 494 2512
= 2513 514
= 2324 2401
spec 15 2267 487
spec 2515 1336 2516
refl 2511
law 2518
subst 2514 2510 2451 2517 2519
+ 2272 514
= 2521 2339
spec 2331 61 2332
spec 2522 1336 2523
subst 2509 2511 2452 2520 2524
= 2284 2324
= 2283 1
* 2302 1
* 2304 5
= 2529 1
+ 56 692
+ 66 892
= 2532 1
+ 61 692
+ 494 892
= 2535 514
refl 2534
law 2537
subst 2536 692 1336 2376 2538
+ 1 892
= 2532 2540
refl 2531
law 2542
subst 2541 56 61 2405 2543
subst 2533 2534 2505 2539 2544
spec 2423 1 2429
subst 2530 2531 2505 2545 2546
= 2283 61
refl 2499
law 2549
subst 2548 2276 2302 2444 2550
subst 2527 2528 2505 2547 2551
refl 2500
law 2553
subst 2526 2499 2505 2552 2554
subst 2504 2506 2452 2525 2555
refl 2501
law 2557
subst 2503 2500 2452 2556 2558
+ 1 2284
= 2285 2560
+ 2255 2500
refl 2562
law 2563
subst 2561 2255 2294 2370 2564
subst 2293 2501 2453 2559 2565
subst 2293 2453 2297 2498 2566
subst 2293 2297 2298 2450 2567
subst 2287 99 17 2292 2568
subst 2275 2276 113 2282 2569
mp 2270 2271 2570
intro 2571
mp 2266 487 2572
intro 2573
gen 2574
mp 102 487 2575
intro 2576
dne 2577
mp 2260 487 2578
intro 2579
gen 2580
mp 117 487 2581
intro 2582
dne 2583
intro 2584
intro 2585
gen 2586
gen 2587
gen 2588
gen 2589
mp 144 2254 2590
intro 2591
+ 209 98
+ 2593 1
= 2594 119
imp 2595 80
all 2596
imp 2597 80
+ 417 113
+ 2599 1
= 2600 2593
imp 2601 80
all 2602
imp 2603 80
+ 2593 8
= 2605 119
spec 2602 8 487
+ 2599 18
= 2608 583
+ 2277 1
= 2608 2610
= 2608 1
+ 98 209
+ 5 2613
+ 1 2614
+ 2276 99
+ 2277 1816
= 1 2617
= 2617 1
+ 2302 583
+ 2304 2305
= 2621 1
+ 1 2613
+ 5 2623
spec 32 2613 512
+ 209 583
+ 5 2626
+ 417 2305
+ 17 2628
= 2629 25
= 2628 1
+ 1 2593
+ 5 2599
= 2633 8
spec 2442 98 2443
refl 2632
law 2636
subst 2634 2593 2613 2635 2637
+ 417 8
+ 5 1128
= 2639 2640
+ 456 8
+ 456 1
+ 5 2643
= 2642 2644
all 2645
spec 34 209 487
spec 2646 1 2647
spec 2641 98 2648
subst 2631 2632 2623 2638 2649
refl 2627
law 2651
subst 2630 2626 2623 2650 2652
+ 2304 1
+ 17 1128
= 2654 2655
spec 532 209 533
spec 2656 583 2657
subst 2622 2627 2624 2653 2658
subst 2622 2624 2615 2625 2659
+ 2302 99
+ 2304 1816
= 2662 2654
refl 2661
law 2664
subst 2663 99 583 1821 2665
+ 1 1816
= 2617 2667
refl 2616
law 2669
subst 2668 2276 2302 2444 2670
subst 2619 2661 2620 2666 2671
subst 2619 2620 2615 2660 2672
subst 2618 2616 2615 2673 2670
+ 2613 13
+ 113 417
+ 5 17
+ 2676 2677
= 2678 1
+ 1 2302
+ 98 2680
+ 5 2304
+ 113 2682
= 2683 1
+ 98 2302
+ 1 2685
+ 113 2304
+ 5 2687
= 2688 8
+ 113 25
+ 17 114
= 2690 2691
spec 1831 5 1832
spec 2692 209 2693
refl 2686
law 2695
subst 2689 2685 2614 2694 2696
+ 113 8
+ 5 114
= 2698 2699
spec 1831 1 1832
spec 2700 2302 2701
subst 2684 2686 2615 2697 2702
+ 209 13
+ 98 2704
+ 417 2677
+ 113 2706
= 2707 114
= 2706 1
+ 1 2276
+ 5 2277
= 2711 8
refl 2710
law 2713
subst 2712 2276 2302 2444 2714
spec 2641 5 2648
subst 2709 2710 2680 2715 2716
refl 2705
law 2718
subst 2708 2704 2680 2717 2719
+ 2676 1
+ 113 1128
= 2721 2722
+ 2276 1
= 2724 1828
all 2725
spec 23 98 487
spec 2726 209 2727
spec 2723 13 2728
subst 2679 2705 2681 2720 2729
subst 2679 2681 2615 2703 2730
+ 2613 8
+ 2676 18
= 2733 2721
refl 2732
law 2735
subst 2734 8 13 2104 2736
+ 1 18
= 2608 2738
refl 2605
law 2740
subst 2739 2593 2613 2635 2741
subst 2612 2732 2675 2737 2742
subst 2612 2675 2615 2731 2743
subst 2612 2615 2616 2674 2744
subst 2611 99 17 2292 2745
subst 2609 2276 113 2282 2746
mp 2606 2607 2747
intro 2748
mp 2604 487 2749
intro 2750
gen 2751
mp 102 487 2752
intro 2753
dne 2754
mp 2598 487 2755
intro 2756
gen 2757
mp 117 487 2758
intro 2759
dne 2760
intro 2761
intro 2762
gen 2763
gen 2764
gen 2765
gen 2766
mp 131 2592 2767
intro 2768
= 114 17
imp 2770 80
all 2771
imp 2772 80
= 2698 17
spec 1125 8 487
+ 209 18
= 2776 1
= 2776 13
+ 209 17
= 1 2779
refl 1816
law 2781
subst 2780 1816 98 487 2782
refl 98
law 2784
subst 649 98 1816 2783 2785
+ 1 2305
+ 1816 1
+ 2779 5
= 1 2789
= 2789 1
+ 2305 1
+ 17 209
+ 2793 5
= 2794 1
+ 5 1261
spec 32 113 512
+ 17 2276
= 2798 25
= 1123 1264
spec 15 113 487
spec 2800 1 2801
refl 2699
law 2803
subst 2799 114 1261 2802 2804
+ 2793 1
+ 17 1123
= 2806 2807
spec 532 113 533
spec 2808 1 2809
subst 2795 2699 2796 2805 2810
subst 2795 2796 2787 2797 2811
= 2789 13
spec 2800 5 2801
refl 2788
law 2815
subst 2813 1816 2305 2814 2816
subst 2791 2792 2787 2812 2817
subst 2790 2788 2787 2818 2816
+ 113 13
+ 209 2677
= 2821 1
+ 5 2779
= 2823 8
refl 2667
law 2825
subst 2824 1816 2305 2814 2826
all 2641
spec 34 113 487
spec 2828 1 2829
spec 1830 5 2830
subst 2822 2667 2787 2827 2831
= 2776 1123
refl 2698
law 2834
subst 2833 8 13 2104 2835
subst 2777 2820 2787 2832 2836
subst 2777 2787 2788 2819 2837
subst 2778 1816 98 2786 2838
subst 2777 99 17 2292 2839
mp 2774 2775 2840
intro 2841
mp 1127 487 2842
intro 2843
gen 2844
mp 102 487 2845
intro 2846
dne 2847
mp 2773 487 2848
intro 2849
gen 2850
mp 102 487 2851
intro 2852
dne 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
mp 112 2769 2859
intro 2860
= 1846 1
spec 92 0 487
= 590 1
subst 2864 5 1 487 2091
mp 2862 2863 2865
intro 2866
intro 2867
gen 2868
gen 2869
mp 97 2861 2870
intro 2871
spec 86 1 487
mp 3 2873 786
intro 2874
gen 2875
mp 89 2872 2876
intro 2877
= 1844 1
spec 81 0 487
mp 2879 2880 1850
intro 2881
gen 2882
mp 84 2878 2883
intro 2884
+ 98 17
* 2886 5
= 2887 1
* 1 18
* 5 2886
= 2890 1
+ 579 61
+ 2267 494
= 2893 1
+ 67 61
+ 134 494
+ 134 1
= 2896 2897
spec 63 1 487
spec 62 5 2899
refl 2895
law 2901
subst 2898 61 56 2900 2902
= 2893 505
spec 62 17 2899
refl 2892
law 2906
subst 2904 579 67 2905 2907
subst 2894 2895 74 2903 2908
* 5 99
+ 2267 56
= 2910 2911
spec 71 1 487
spec 70 17 2913
spec 2912 5 2914
subst 2891 2892 74 2909 2915
* 2886 1
* 1 2886
= 2917 2918
spec 63 18 487
spec 2919 1 2920
subst 2888 2889 74 2916 2921
gen 2922
gen 2923
gen 2924
mp 78 2885 2925
intro 2926
* 17 2071
* 17 170
+ 66 2929
= 2928 2930
imp 69 2931
all 2932
* 5 1844
* 5 0
+ 56 2935
= 2934 2936
ind 69
* 17 1846
= 2939 1
= 66 1
+ 56 0
+ 66 0
= 2943 308
* 17 0
= 1 2945
mul0 5
law 2947
refl 2935
law 2949
subst 2946 2935 0 2948 2950
refl 2942
law 2952
subst 2944 0 2935 2951 2953
= 1 2943
add0 56
law 2956
subst 2955 2942 56 2957 2953
subst 2941 2942 2936 2954 2958
= 2939 67
refl 2934
law 2961
subst 2960 1844 1 1850 2962
subst 2940 56 2936 2959 2963
mp 2937 2938 2964
* 98 2085
= 2966 1
* 17 9
s 18
* 98 2969
= 2970 1
+ 65 17
* 98 18
+ 2973 98
= 2974 1
+ 68 17
+ 276 134
+ 2977 98
= 2978 1
+ 67 17
+ 66 2980
+ 134 98
+ 276 2982
= 2983 277
* 98 6
= 1 2985
mulS 17 1
law 2987
refl 2929
law 2989
subst 2986 2929 2980 2988 2990
refl 2981
law 2992
subst 2984 2980 2929 2991 2993
+ 2977 1
+ 276 2897
= 2995 2996
+ 853 1
+ 236 8
= 2998 2999
all 3000
spec 23 66 487
spec 3001 67 3002
spec 2997 17 3003
subst 2979 2981 2930 2994 3004
= 2974 583
refl 2972
law 3007
subst 3006 65 68 487 3008
subst 2975 2976 2930 3005 3009
mulS 17 8
law 3011
subst 2971 2972 2930 3010 3012
= 2966 295
addS 5 1
law 3015
refl 2928
law 3017
subst 3014 2071 9 3016 3018
subst 2967 2968 2930 3013 3019
intro 3020
gen 3021
mp 2933 2965 3022
gen 3023
gen 3024
mp 72 2927 3025
intro 3026
* 5 170
* 170 5
= 3028 3029
imp 62 3030
all 3031
* 1 0
= 3033 48
ind 62
= 2935 1
= 1 789
spec 49 1 487
refl 48
law 3039
subst 3037 48 0 3038 3040
mul0 1
law 3042
subst 3036 0 48 3041 3043
mp 3034 3035 3044
* 17 6
= 3046 1
+ 56 5
+ 66 17
= 3049 1
+ 61 5
* 6 17
= 1 3052
spec 59 1 487
spec 58 5 3054
refl 3029
law 3056
subst 3053 3029 3051 3055 3057
= 3049 42
refl 3048
law 3060
subst 3059 56 61 487 3061
subst 3050 3051 3029 3058 3062
mulS 5 1
law 3064
subst 3047 3048 3029 3063 3065
intro 3066
gen 3067
mp 3032 3045 3068
gen 3069
mp 64 3027 3070
intro 3071
* 6 170
+ 3028 170
= 3073 3074
imp 58 3075
all 3076
* 170 0
+ 3033 0
= 3078 3079
ind 58
* 6 0
= 3082 1
+ 2935 0
= 1 3084
add0 3033
law 3086
refl 3079
law 3088
subst 3085 3079 3033 3087 3089
= 1 2935
refl 3033
law 3092
subst 3091 3033 0 3043 3093
subst 752 3033 3079 3090 3094
mul0 170
law 3096
subst 3083 0 3079 3095 3097
mp 3080 3081 3098
* 145 6
= 3100 1
+ 55 6
+ 329 145
= 3103 1
+ 57 6
+ 66 5
+ 3106 145
= 3107 1
+ 57 5
s 3109
+ 3106 17
s 3111
= 3112 1
+ 3048 1
s 3114
+ 3049 5
s 3116
= 3117 1
+ 3048 170
+ 3049 6
= 3120 2073
= 1 3046
refl 3028
law 3123
subst 3122 3028 3048 3065 3124
refl 3119
law 3126
subst 3121 3048 3028 3125 3127
= 1 3120
addS 3048 1
law 3130
subst 3129 3119 3115 3131 3127
subst 3118 3119 3074 3128 3132
= 3112 170
+ 3106 1
+ 308 5
= 3135 3136
+ 777 1
+ 277 5
= 3138 3139
all 3140
spec 29 56 487
spec 3141 1 3142
spec 3137 5 3143
refl 3110
law 3145
subst 3134 3109 3114 3144 3146
subst 3113 3115 3074 3133 3147
addS 57 5
law 3149
subst 3108 3110 3074 3148 3150
= 3103 2077
refl 3102
law 3153
subst 3152 55 57 487 3154
subst 3104 3105 3074 3151 3155
mulS 6 1
law 3157
subst 3101 3102 3074 3156 3158
intro 3159
gen 3160
mp 3077 3099 3161
gen 3162
mp 60 3072 3163
intro 3164
* 51 170
= 3166 170
imp 53 3167
all 3168
* 51 0
= 3170 0
ind 53
mul0 51
law 3173
mp 3171 3172 3174
* 51 6
= 3176 1
+ 52 51
+ 545 51
= 3179 1
+ 52 0
s 3181
+ 545 0
s 3183
= 3184 1
s 52
s 545
= 3187 170
refl 3186
law 3189
subst 3188 52 1 487 3190
= 3184 170
add0 52
law 3193
refl 3182
law 3195
subst 3192 3181 52 3194 3196
subst 3185 3186 170 3191 3197
addS 52 0
law 3199
subst 3180 3182 170 3198 3200
mulS 51 1
law 3202
subst 3177 3178 170 3201 3203
intro 3204
gen 3205
mp 3169 3175 3206
mp 54 3165 3207
intro 3208
* 0 170
= 3210 0
imp 49 3211
all 3212
* 0 0
= 3214 0
ind 49
mul0 0
law 3217
mp 3215 3216 3218
* 0 6
= 3220 1
+ 48 0
+ 789 0
= 3223 1
add0 48
law 3225
subst 3224 48 0 487 3226
mulS 0 1
law 3228
subst 3221 3222 0 3227 3229
intro 3230
gen 3231
mp 3213 3219 3232
mp 50 3209 3233
intro 3234
= 99 25
= 98 17
imp 3236 3237
= 114 8
imp 3239 873
all 3240
spec 40 17 487
spec 3241 5 3242
spec 3238 1 3243
= 121 1
= 2177 1
spec 14 5 1839
subst 3246 13 8 3247 487
subst 3245 42 8 3248 2217
mp 36 3244 3249
intro 3250
gen 3251
gen 3252
gen 3253
mp 47 3235 3254
intro 3255
+ 17 170
= 3257 2071
imp 3258 37
imp 38 3259
all 3260
= 1846 1844
imp 3262 90
ind 38
subst 2864 1844 1 1850 487
subst 253 1846 1 3265 2094
intro 3266
mp 3263 3264 3267
= 2172 9
inj 25 8
law 3270
+ 98 6
= 3272 1
subst 3273 2071 9 3016 487
= 1 3272
addS 17 1
law 3276
refl 3257
law 3278
subst 3275 3257 2172 3277 3279
subst 2175 3257 9 3274 3280
mp 3269 3271 3281
mp 36 487 3282
intro 3283
intro 3284
gen 3285
mp 3261 3268 3286
gen 3287
gen 3288
mp 41 3256 3289
intro 3290
+ 98 18
= 3292 1
+ 2886 5
= 3294 1
+ 2677 1
+ 17 98
+ 3297 1
+ 17 99
= 3298 3299
spec 532 17 533
spec 3300 1 3301
= 3294 13
spec 584 5 585
refl 19
law 3305
subst 3303 18 2677 3304 3306
subst 3295 3296 31 3302 3307
= 1 3294
+ 2886 1
+ 98 25
= 3310 3311
= 2788 2698
all 3313
spec 23 17 487
spec 3314 5 3315
spec 3312 1 3316
subst 3309 19 20 3317 3306
subst 3293 19 31 3308 3318
gen 3319
gen 3320
gen 3321
mp 35 3291 3322
intro 3323
+ 17 13
+ 121 17
= 1 3326
spec 3314 1 3315
spec 531 5 3328
refl 26
law 3330
subst 3327 26 3325 3329 3331
= 3292 99
refl 20
law 3334
subst 3333 8 13 2104 3335
subst 3293 3325 26 3332 3336
subst 3295 20 26 3337 3317
gen 3338
gen 3339
gen 3340
mp 30 3324 3341
intro 3342
+ 18 170
+ 17 2071
= 3344 3345
imp 21 3346
all 3347
+ 8 0
+ 5 1844
= 3349 3350
ind 21
+ 18 0
= 3353 1
= 18 25
= 1 1846
refl 1844
law 3357
subst 3356 1844 1 1850 3358
refl 8
law 3360
subst 3355 1 1844 3359 3361
add0 8
law 3363
subst 3354 8 3350 3362 3364
mp 3351 3352 3365
+ 2886 6
= 3367 1
s 19
s 3294
= 3370 1
s 20
s 3292
= 3373 1
+ 17 9
+ 98 2969
= 3376 99
= 1 2085
subst 3378 2071 9 3016 2145
refl 3375
law 3380
subst 3377 9 2071 3379 3381
= 1 3376
addS 17 8
law 3384
subst 3383 3375 3372 3385 3381
subst 3374 3375 3345 3382 3386
= 3370 170
refl 3369
law 3389
subst 3388 19 20 487 3390
subst 3371 3372 3345 3387 3391
addS 18 1
law 3393
subst 3368 3369 3345 3392 3394
intro 3395
gen 3396
mp 3348 3366 3397
gen 3398
gen 3399
mp 24 3343 3400
intro 3401
+ 170 5
= 2071 3403
imp 14 3404
all 3405
= 1844 2
ind 14
+ 0 5
= 1 3409
refl 2
law 3411
subst 3410 2 1 786 3412
subst 2862 1 2 3413 1850
mp 3407 3408 3414
= 2969 1
s 13
+ 6 17
= 1 3418
spec 11 1 487
spec 10 5 3420
refl 3403
law 3422
subst 3419 3403 3417 3421 3423
= 2969 170
refl 9
law 3426
subst 3425 8 13 487 3427
subst 3416 3417 3403 3424 3428
subst 2086 9 3403 3429 3016
intro 3430
gen 3431
mp 3406 3415 3432
gen 3433
mp 16 3402 3434
intro 3435
+ 6 170
s 2071
= 3437 3438
imp 10 3439
all 3440
+ 170 0
= 3442 1845
ind 10
+ 6 0
= 3445 1
subst 2024 1 1844 3359 2047
add0 170
law 3448
subst 3446 170 1845 3447 3449
mp 3443 3444 3450
+ 145 6
= 3452 1
s 7
s 2087
= 3455 1
s 9
s 2969
= 3458 170
refl 3457
law 3460
subst 3459 9 2071 3379 3461
= 3455 170
refl 3454
law 3464
subst 3463 7 9 487 3465
subst 3456 3457 3438 3462 3466
addS 6 1
law 3468
subst 3453 3454 3438 3467 3469
intro 3470
gen 3471
mp 3441 3451 3472
gen 3473
mp 12 3436 3474
intro 3475
+ 0 170
= 3477 170
imp 3 3478
all 3479
+ 0 0
= 3481 0
ind 3
add0 0
law 3484
mp 3482 3483 3485
+ 0 6
= 3487 1
s 2
s 3409
= 3490 170
refl 3489
law 3492
subst 3491 2 1 487 3493
addS 0 1
law 3495
subst 3488 3489 170 3494 3496
intro 3497
gen 3498
mp 3480 3486 3499
mp 4 3476 3500"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ n1) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n1)) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n1)) → False)) → False) → (((((Nat.succ n1) * n2) + n4) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n1) = 0) → (n3 = (Nat.succ n0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n1)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n1)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n1) * n4) + n3) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False) → ((n3 + ((Nat.succ n1) * n2)) = (Nat.succ n0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ n1) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n1))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n1))) ∧ ((((Nat.succ n1) * n2) + n4) = (Nat.succ n0)))))) → (((((Nat.succ n1) = 0) → (n3 = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n1))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n1))) ∧ (∃ n4 : Nat, ((((Nat.succ n1) * n4) + n3) = (Nat.succ n0)))))) → ((n3 + ((Nat.succ n1) * n2)) = (Nat.succ n0)))))))) :=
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
