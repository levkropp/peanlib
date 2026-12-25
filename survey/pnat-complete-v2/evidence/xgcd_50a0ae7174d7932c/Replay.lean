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
* 0 1
+ 2 3
v n2
v n1
* 5 6
= 4 7
s 0
s 1
* 9 10
s 7
= 11 12
imp 8 13
imp 13 8
bot
imp 15 16
imp 14 17
imp 18 16
all 19
all 20
all 21
all 22"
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
s 99
* 231 150
s 72
= 232 233
* 99 0
+ 100 235
= 236 72
imp 234 237
imp 237 234
hyp
s 114
* 241 9
= 242 0
s 236
+ 114 8
* 114 8
+ 245 246
s 247
= 248 150
refl 244
law 250
subst 249 236 72 240 251
* 0 99
+ 253 99
+ 0 254
+ 54 255
= 0 248
= 248 0
+ 255 54
* 8 114
+ 260 114
+ 8 261
+ 262 54
= 263 0
+ 54 254
+ 0 265
+ 8 199
+ 54 11
= 267 268
spec 37 0 240
spec 36 54 270
spec 269 254 271
+ 254 54
+ 0 273
+ 261 54
+ 8 275
= 276 11
= 275 0
+ 54 99
+ 253 279
+ 260 199
+ 260 0
+ 54 282
= 281 283
* 20 210
+ 285 11
+ 285 0
+ 8 287
= 286 288
all 289
spec 37 253 240
spec 290 54 291
spec 284 99 292
+ 99 54
+ 253 294
+ 114 54
+ 260 296
= 297 282
+ 0 114
= 115 299
spec 18 99 240
spec 300 54 301
refl 295
law 303
subst 298 294 279 302 304
+ 261 0
+ 260 115
= 306 307
+ 285 8
+ 309 0
= 310 286
all 311
spec 26 253 240
spec 312 99 313
spec 308 54 314
subst 278 295 280 305 315
subst 278 280 265 293 316
refl 274
law 318
subst 277 273 265 317 319
+ 262 0
+ 8 306
= 321 322
spec 26 0 240
spec 25 254 324
spec 323 54 325
subst 264 274 266 320 326
subst 264 266 256 272 327
s 255
= 0 263
+ 255 1
s 331
+ 262 1
s 333
= 334 150
add0 255
law 336
refl 332
law 338
subst 335 331 255 337 339
addS 255 1
law 341
subst 264 332 329 340 342
refl 259
law 344
subst 330 259 329 343 345
= 247 0
+ 0 99
+ 348 253
+ 8 114
+ 350 260
= 351 0
+ 99 253
+ 0 353
+ 114 260
+ 8 355
= 356 11
spec 300 253 301
refl 354
law 359
subst 357 353 254 358 360
+ 350 0
+ 8 115
= 362 363
spec 25 99 324
spec 364 253 365
subst 352 354 255 361 366
+ 348 235
+ 350 246
= 369 362
* 114 0
* 0 114
= 371 372
spec 69 99 240
spec 373 0 374
refl 368
law 376
subst 370 235 253 375 377
+ 0 246
= 247 379
spec 300 0 301
refl 236
law 382
subst 380 100 348 381 383
subst 347 368 349 378 384
subst 347 349 255 367 385
subst 249 236 255 386 251
subst 258 329 259 346 387
subst 258 259 256 328 388
subst 257 244 256 389 251
* 279 199
+ 54 114
+ 54 8
* 392 393
= 394 0
+ 199 254
+ 393 0
= 397 268
all 398
spec 26 54 240
spec 399 0 400
spec 398 254 401
* 54 199
* 99 199
+ 403 404
* 54 393
* 114 393
+ 406 407
= 408 0
+ 199 404
+ 393 407
= 411 397
= 407 0
* 99 54
+ 414 235
* 114 54
+ 416 246
= 417 0
+ 99 235
+ 114 246
= 420 115
refl 419
law 422
subst 421 235 253 375 423
= 417 379
spec 56 99 240
refl 415
law 427
subst 425 414 99 426 428
subst 418 419 353 424 429
* 114 199
+ 416 371
= 431 432
* 210 11
* 210 8
+ 435 217
= 434 436
all 437
spec 77 99 240
spec 438 54 439
spec 433 0 440
subst 413 415 353 430 441
subst 413 353 254 358 442
refl 410
law 444
subst 412 404 254 443 445
+ 0 407
= 408 447
= 406 0
* 54 54
+ 450 58
* 54 8
+ 450 452
= 453 0
+ 54 58
+ 54 452
= 456 199
spec 59 0 240
refl 455
law 459
subst 457 58 0 458 460
+ 0 452
= 453 462
spec 59 54 240
refl 451
law 465
subst 463 450 54 464 466
subst 454 455 199 461 467
= 403 451
* 54 11
+ 452 58
= 470 471
all 472
spec 77 54 240
spec 473 54 474
spec 469 0 475
subst 449 451 199 468 476
refl 405
law 478
subst 448 403 199 477 479
subst 409 410 396 446 480
* 392 0
+ 58 371
= 482 483
* 393 0
+ 58 62
= 485 486
all 487
spec 83 54 240
spec 488 99 489
spec 484 199 490
subst 395 405 396 481 491
subst 395 396 256 402 492
* 279 150
* 392 9
= 495 482
= 9 0
+ 0 54
spec 18 0 240
spec 17 54 499
+ 8 54
= 0 501
= 501 0
s 2
+ 8 1
s 505
= 506 150
add0 0
law 508
refl 504
law 510
subst 507 2 0 509 511
addS 0 1
law 513
subst 503 504 150 512 514
refl 498
law 516
subst 502 498 150 515 517
subst 497 498 199 500 518
refl 494
law 520
subst 496 150 199 519 521
* 0 9
= 242 523
= 241 0
= 0 296
= 296 0
+ 99 1
s 528
+ 114 1
s 530
= 531 150
add0 99
law 533
refl 529
law 535
subst 532 528 99 534 536
addS 99 1
law 538
subst 527 529 231 537 539
refl 294
law 541
subst 526 294 231 540 542
subst 525 294 279 302 543
refl 232
law 545
subst 524 231 279 544 546
subst 243 494 391 522 547
subst 243 391 256 493 548
subst 243 256 244 390 549
subst 243 244 233 252 550
intro 551
mp 239 240 552
= 244 233
+ 16 246
s 555
* 99 20
s 557
= 556 558
= 555 557
imp 559 560
* 210 20
+ 16 562
s 563
* 114 99
s 565
= 564 566
= 563 565
imp 567 568
all 569
+ 16 20
s 571
* 210 114
s 573
= 572 574
= 571 573
imp 575 576
all 577
all 578
= 572 231
= 571 99
imp 580 581
all 582
all 583
all 584
+ 8 20
+ 586 99
= 115 587
imp 588 86
all 589
imp 590 86
+ 587 0
= 592 114
imp 593 86
all 594
imp 595 86
+ 20 99
+ 597 114
+ 598 0
= 599 8
imp 600 86
all 601
imp 602 86
= 11 598
imp 604 86
all 605
imp 606 86
= 587 0
imp 607 608
imp 603 609
spec 176 571 240
spec 610 99 611
+ 241 0
= 613 587
imp 614 86
all 615
imp 616 86
imp 617 86
s 210
+ 619 0
= 620 8
imp 621 86
all 622
imp 623 86
imp 624 86
= 11 210
imp 626 86
all 627
imp 628 86
imp 625 629
spec 187 99 240
spec 630 571 631
+ 241 587
s 633
+ 634 0
= 635 633
imp 636 86
all 637
imp 638 86
+ 231 571
spec 146 640 240
s 587
+ 642 241
+ 643 0
= 644 633
imp 645 86
all 646
imp 647 86
= 635 643
imp 649 86
all 650
imp 651 86
+ 619 598
s 653
+ 654 0
s 598
+ 656 619
= 655 657
imp 658 86
all 659
imp 660 86
+ 657 0
= 662 8
imp 663 86
all 664
imp 665 86
= 655 8
imp 667 86
all 668
imp 669 86
imp 666 670
imp 661 671
s 209
+ 99 114
+ 674 210
+ 673 675
s 676
+ 677 0
= 678 20
imp 679 86
all 680
imp 681 86
= 678 8
imp 683 86
all 684
imp 685 86
imp 95 686
imp 682 687
all 688
+ 572 231
s 640
spec 112 691 240
spec 689 690 692
spec 672 640 693
+ 691 1
= 695 690
spec 650 1 240
+ 634 1
= 698 0
* 54 20
* 54 99
s 54
+ 701 702
+ 700 703
+ 452 704
+ 58 705
= 0 643
= 643 0
* 1 99
+ 709 54
+ 700 710
+ 452 711
+ 58 712
* 1 8
+ 701 54
+ 202 715
+ 714 716
+ 51 717
+ 713 718
+ 712 717
= 720 705
+ 54 1
= 722 54
* 1 114
+ 724 54
+ 701 725
+ 700 726
* 54 114
+ 728 54
+ 709 729
+ 202 730
+ 727 731
+ 728 702
+ 701 733
+ 700 734
= 732 735
+ 58 727
+ 51 731
+ 737 738
+ 58 735
= 739 740
imp 736 741
imp 723 742
* 1 210
+ 744 54
+ 728 745
+ 701 746
* 54 210
+ 748 54
+ 724 749
+ 709 750
+ 747 751
= 752 8
+ 58 747
+ 51 751
+ 754 755
+ 58 8
= 756 757
imp 753 758
imp 723 759
all 760
= 722 20
* 1 209
+ 763 54
+ 748 764
+ 728 765
* 54 209
+ 767 54
+ 744 768
+ 724 769
+ 766 770
= 771 8
+ 58 766
+ 51 770
+ 773 774
= 775 220
imp 772 776
imp 762 777
all 778
all 779
v n7
* 1 781
+ 782 54
+ 767 783
+ 748 784
+ 785 99
= 786 8
+ 58 785
+ 51 99
+ 788 789
= 790 220
imp 787 791
imp 762 792
all 793
all 794
all 795
+ 58 114
+ 797 789
= 798 220
imp 214 799
imp 762 800
all 801
all 802
all 803
all 804
+ 54 210
= 806 20
+ 797 218
= 808 220
imp 214 809
imp 807 810
all 811
all 812
all 813
all 814
all 815
spec 229 54 240
spec 816 1 817
spec 805 712 818
spec 796 717 819
spec 780 54 820
spec 761 705 821
spec 743 0 822
spec 3 54 240
mp 723 823 824
+ 711 716
= 826 704
+ 726 730
= 828 734
+ 58 726
+ 51 730
+ 830 831
+ 58 734
= 832 833
imp 829 834
imp 723 835
+ 746 750
= 837 8
+ 58 746
+ 51 750
+ 839 840
= 841 757
imp 838 842
imp 723 843
all 844
+ 765 769
= 846 8
+ 58 765
+ 51 769
+ 848 849
= 850 220
imp 847 851
imp 762 852
all 853
all 854
+ 784 99
= 856 8
+ 58 784
+ 858 789
= 859 220
imp 857 860
imp 762 861
all 862
all 863
all 864
spec 805 711 818
spec 865 716 866
spec 855 54 867
spec 845 704 868
spec 836 8 869
mp 723 870 824
+ 710 715
= 872 703
+ 725 729
= 874 733
+ 58 725
+ 51 729
+ 876 877
+ 58 733
= 878 879
imp 875 880
imp 723 881
+ 745 749
= 883 8
+ 58 745
+ 51 749
+ 885 886
= 887 757
imp 884 888
imp 723 889
all 890
+ 764 768
= 892 8
+ 58 764
+ 51 768
+ 894 895
= 896 220
imp 893 897
imp 762 898
all 899
all 900
+ 783 99
= 902 8
+ 58 783
+ 904 789
= 905 220
imp 903 906
imp 762 907
all 908
all 909
all 910
spec 805 710 818
spec 911 715 912
spec 901 54 913
spec 891 703 914
spec 882 20 915
mp 723 916 824
+ 54 54
= 918 702
+ 1 54
= 920 54
+ 51 54
+ 58 54
+ 922 923
+ 58 702
= 924 925
imp 919 926
imp 921 927
= 918 8
= 924 757
imp 929 930
imp 921 931
all 932
= 920 20
= 924 220
imp 929 935
imp 934 936
all 937
all 938
= 279 8
+ 58 99
+ 922 941
= 942 220
imp 940 943
imp 934 944
all 945
all 946
all 947
+ 51 114
+ 949 941
= 950 220
imp 214 951
imp 934 952
all 953
all 954
all 955
all 956
+ 1 210
= 958 20
+ 949 218
= 960 220
imp 214 961
imp 959 962
all 963
all 964
all 965
all 966
all 967
spec 229 1 240
spec 968 54 969
spec 957 54 970
spec 948 54 971
spec 939 54 972
spec 933 702 973
spec 928 99 974
spec 6 54 240
mp 921 975 976
= 918 0
s 722
= 979 150
refl 979
law 981
subst 980 722 54 824 982
addS 54 1
law 984
subst 978 979 702 983 985
mp 919 977 986
mp 873 917 987
mp 827 871 988
mp 721 825 989
= 231 718
= 572 713
+ 452 727
= 642 993
+ 993 0
= 643 995
imp 525 996
imp 994 997
= 656 8
= 619 0
= 657 11
imp 1000 1001
imp 999 1002
all 1003
s 675
= 1005 8
+ 1005 20
= 1007 11
imp 190 1008
imp 1006 1009
all 1010
all 1011
spec 197 572 240
spec 1012 231 1013
spec 1004 713 1014
spec 998 718 1015
= 642 0
+ 54 571
+ 54 587
= 1019 0
+ 202 710
+ 714 1021
+ 51 1022
+ 709 1
+ 700 1024
+ 452 1025
+ 58 1026
+ 1023 1027
+ 1022 1026
= 1029 712
+ 709 725
+ 202 1031
+ 724 1
+ 701 1033
+ 700 1034
+ 1032 1035
= 1036 727
+ 51 1032
+ 58 1035
+ 1038 1039
= 1040 737
imp 1037 1041
imp 921 1042
+ 724 745
+ 709 1044
+ 744 1
+ 728 1046
+ 701 1047
+ 1045 1048
= 1049 8
+ 51 1045
+ 58 1048
+ 1051 1052
= 1053 757
imp 1050 1054
imp 921 1055
all 1056
+ 744 764
+ 724 1058
+ 763 1
+ 748 1060
+ 728 1061
+ 1059 1062
= 1063 8
+ 51 1059
+ 58 1062
+ 1065 1066
= 1067 220
imp 1064 1068
imp 934 1069
all 1070
all 1071
+ 763 783
+ 744 1073
+ 1074 99
= 1075 8
+ 51 1074
+ 1077 941
= 1078 220
imp 1076 1079
imp 934 1080
all 1081
all 1082
all 1083
spec 957 1022 970
spec 1084 1026 1085
spec 1072 54 1086
spec 1057 712 1087
spec 1043 0 1088
mp 921 1089 976
+ 1021 1025
= 1091 711
+ 1031 1034
= 1093 726
+ 51 1031
+ 58 1034
+ 1095 1096
= 1097 830
imp 1094 1098
imp 921 1099
+ 1044 1047
= 1101 8
+ 51 1044
+ 58 1047
+ 1103 1104
= 1105 757
imp 1102 1106
imp 921 1107
all 1108
+ 1058 1061
= 1110 8
+ 51 1058
+ 58 1061
+ 1112 1113
= 1114 220
imp 1111 1115
imp 934 1116
all 1117
all 1118
+ 1073 99
= 1120 8
+ 51 1073
+ 1122 941
= 1123 220
imp 1121 1124
imp 934 1125
all 1126
all 1127
all 1128
spec 957 1021 970
spec 1129 1025 1130
spec 1119 54 1131
spec 1109 711 1132
spec 1100 8 1133
mp 921 1134 976
+ 710 1024
= 1136 710
+ 725 1033
= 1138 725
+ 51 725
+ 58 1033
+ 1140 1141
= 1142 876
imp 1139 1143
imp 921 1144
+ 745 1046
= 1146 8
+ 51 745
+ 58 1046
+ 1148 1149
= 1150 757
imp 1147 1151
imp 921 1152
all 1153
+ 764 1060
= 1155 8
+ 51 764
+ 58 1060
+ 1157 1158
= 1159 220
imp 1156 1160
imp 934 1161
all 1162
all 1163
+ 51 783
+ 1165 941
= 1166 220
imp 903 1167
imp 934 1168
all 1169
all 1170
all 1171
spec 957 710 970
spec 1172 1024 1173
spec 1164 54 1174
spec 1154 710 1175
spec 1145 20 1176
mp 921 1177 976
+ 1 1
= 1179 1
+ 51 1
+ 922 1181
= 1182 922
imp 723 1183
imp 1180 1184
= 722 8
+ 51 8
= 1182 1187
imp 1186 1188
imp 1180 1189
all 1190
= 1179 20
= 1182 220
imp 1186 1193
imp 1192 1194
all 1195
all 1196
+ 922 789
= 1198 220
imp 940 1199
imp 1192 1200
all 1201
all 1202
all 1203
+ 949 789
= 1205 220
imp 214 1206
imp 1192 1207
all 1208
all 1209
all 1210
all 1211
spec 968 1 969
spec 1212 54 1213
spec 1204 1 1214
spec 1197 1 1215
spec 1191 54 1216
spec 1185 99 1217
spec 3 1 240
mp 1180 1218 1219
mp 723 1220 824
mp 1137 1178 1221
mp 1092 1135 1222
mp 1030 1090 1223
= 571 1027
= 54 1023
+ 714 1032
= 54 1227
+ 1227 0
= 1019 1229
imp 608 1230
imp 1228 1231
= 54 8
= 598 0
+ 54 598
= 1235 11
imp 1234 1236
imp 1233 1237
all 1238
+ 54 20
= 1240 11
imp 190 1241
imp 1233 1242
all 1243
all 1244
spec 197 54 240
spec 1245 571 1246
spec 1239 1023 1247
spec 1232 1027 1248
= 54 1022
= 54 0
+ 714 0
= 54 1252
imp 1251 1253
spec 207 0 240
spec 206 54 1255
spec 1254 1022 1256
= 54 1021
= 54 203
imp 1251 1259
+ 709 0
= 8 1261
imp 91 1262
all 1263
spec 207 8 240
spec 1264 54 1265
spec 1260 1021 1266
= 54 710
= 54 1261
imp 1251 1269
+ 724 0
= 8 1271
imp 91 1272
all 1273
spec 207 20 240
spec 1274 54 1275
spec 1270 710 1276
= 54 54
= 54 1271
imp 1251 1279
+ 744 0
= 8 1281
imp 91 1282
all 1283
spec 207 99 240
spec 1284 54 1285
spec 1280 54 1286
refl 54
law 1288
mp 1278 1287 1289
mp 1268 1277 1290
mp 1258 1267 1291
mp 1250 1257 1292
mp 1226 1249 1293
+ 202 1024
+ 452 1295
+ 58 1296
+ 714 1025
+ 51 1298
+ 1297 1299
+ 1296 1298
= 1301 1026
+ 709 1033
+ 700 1303
+ 202 1034
+ 1304 1305
= 1306 1035
+ 58 1304
+ 51 1305
+ 1308 1309
= 1310 1039
imp 1307 1311
imp 723 1312
+ 724 1046
+ 701 1314
+ 709 1047
+ 1315 1316
= 1317 8
+ 58 1315
+ 51 1316
+ 1319 1320
= 1321 757
imp 1318 1322
imp 723 1323
all 1324
+ 744 1060
+ 728 1326
+ 724 1061
+ 1327 1328
= 1329 8
+ 58 1327
+ 51 1328
+ 1331 1332
= 1333 220
imp 1330 1334
imp 762 1335
all 1336
all 1337
+ 782 1
+ 763 1339
+ 748 1340
+ 1341 99
= 1342 8
+ 58 1341
+ 1344 789
= 1345 220
imp 1343 1346
imp 762 1347
all 1348
all 1349
all 1350
spec 805 1296 818
spec 1351 1298 1352
spec 1338 54 1353
spec 1325 1026 1354
spec 1313 0 1355
mp 723 1356 824
+ 1295 1025
= 1358 1025
+ 1303 1034
= 1360 1034
+ 58 1303
+ 51 1034
+ 1362 1363
= 1364 1096
imp 1361 1365
imp 723 1366
+ 1314 1047
= 1368 8
+ 58 1314
+ 51 1047
+ 1370 1371
= 1372 757
imp 1369 1373
imp 723 1374
all 1375
+ 1326 1061
= 1377 8
+ 58 1326
+ 51 1061
+ 1379 1380
= 1381 220
imp 1378 1382
imp 762 1383
all 1384
all 1385
+ 1340 99
= 1387 8
+ 58 1340
+ 1389 789
= 1390 220
imp 1388 1391
imp 762 1392
all 1393
all 1394
all 1395
spec 805 1295 818
spec 1396 1025 1397
spec 1386 54 1398
spec 1376 1025 1399
spec 1367 8 1400
mp 723 1401 824
+ 1024 1024
= 1403 1024
+ 1033 1033
= 1405 1033
+ 51 1033
+ 1407 1141
= 1408 1141
imp 1406 1409
imp 921 1410
+ 1046 1046
= 1412 8
+ 51 1046
+ 1414 1149
= 1415 757
imp 1413 1416
imp 921 1417
all 1418
+ 1060 1060
= 1420 8
+ 51 1060
+ 1422 1158
= 1423 220
imp 1421 1424
imp 934 1425
all 1426
all 1427
+ 1339 99
= 1429 8
+ 51 1339
+ 1431 941
= 1432 220
imp 1430 1433
imp 934 1434
all 1435
all 1436
all 1437
spec 957 1024 970
spec 1438 1024 1439
spec 1428 54 1440
spec 1419 1024 1441
spec 1411 20 1442
mp 921 1443 976
+ 1181 1181
= 1445 1181
imp 1180 1446
imp 1180 1447
= 1179 8
= 1445 1187
imp 1449 1450
imp 1180 1451
all 1452
= 1445 220
imp 1449 1454
imp 1192 1455
all 1456
all 1457
+ 1 99
= 1459 8
+ 1181 789
= 1461 220
imp 1460 1462
imp 1192 1463
all 1464
all 1465
all 1466
spec 1212 1 1213
spec 1467 1 1468
spec 1458 1 1469
spec 1453 1 1470
spec 1448 99 1471
mp 1180 1472 1219
mp 1180 1473 1219
mp 1404 1444 1474
mp 1359 1402 1475
mp 1302 1357 1476
= 20 1299
= 16 1297
+ 452 1304
= 586 1480
= 99 0
+ 1480 0
= 587 1483
imp 1482 1484
imp 1481 1485
= 597 8
= 114 0
= 598 11
imp 1488 1489
imp 1487 1490
all 1491
= 674 8
+ 674 20
= 1494 11
imp 190 1495
imp 1493 1496
all 1497
all 1498
spec 197 16 240
spec 1499 20 1500
spec 1492 1297 1501
spec 1486 1299 1502
= 586 0
+ 714 1295
+ 58 1505
+ 51 1296
+ 1506 1507
+ 1505 1296
= 1509 1296
+ 202 1303
+ 1511 1304
= 1512 1304
+ 58 1511
+ 51 1304
+ 1514 1515
= 1516 1308
imp 1513 1517
imp 723 1518
+ 709 1314
+ 1520 1315
= 1521 8
+ 58 1520
+ 51 1315
+ 1523 1524
= 1525 757
imp 1522 1526
imp 723 1527
all 1528
+ 724 1326
+ 1530 1327
= 1531 8
+ 58 1530
+ 51 1327
+ 1533 1534
= 1535 220
imp 1532 1536
imp 762 1537
all 1538
all 1539
+ 744 1340
+ 1541 99
= 1542 8
+ 58 1541
+ 1544 789
= 1545 220
imp 1543 1546
imp 762 1547
all 1548
all 1549
all 1550
spec 805 1505 818
spec 1551 1296 1552
spec 1540 54 1553
spec 1529 1296 1554
spec 1519 0 1555
mp 723 1556 824
+ 1295 1295
= 1558 1295
+ 1303 1303
= 1560 1303
+ 51 1303
+ 1562 1362
= 1563 1362
imp 1561 1564
imp 921 1565
+ 1314 1314
= 1567 8
+ 51 1314
+ 1569 1370
= 1570 757
imp 1568 1571
imp 921 1572
all 1573
+ 1326 1326
= 1575 8
+ 51 1326
+ 1577 1379
= 1578 220
imp 1576 1579
imp 934 1580
all 1581
all 1582
+ 51 1340
+ 1584 941
= 1585 220
imp 1388 1586
imp 934 1587
all 1588
all 1589
all 1590
spec 957 1295 970
spec 1591 1295 1592
spec 1583 54 1593
spec 1574 1295 1594
spec 1566 8 1595
mp 921 1596 976
+ 1407 1407
= 1598 1407
imp 1406 1599
imp 1180 1600
+ 1414 1414
= 1602 1187
imp 1413 1603
imp 1180 1604
all 1605
+ 1422 1422
= 1607 220
imp 1421 1608
imp 1192 1609
all 1610
all 1611
+ 1431 789
= 1613 220
imp 1430 1614
imp 1192 1615
all 1616
all 1617
all 1618
spec 1212 1024 1213
spec 1619 1024 1620
spec 1612 1 1621
spec 1606 1024 1622
spec 1601 20 1623
mp 1180 1624 1219
mp 1404 1625 1474
mp 1559 1597 1626
mp 1510 1557 1627
= 8 1507
= 0 1506
+ 452 1511
= 8 1631
+ 1631 0
= 586 1633
imp 190 1634
imp 1632 1635
= 597 11
imp 1482 1637
imp 40 1638
all 1639
spec 197 0 240
spec 196 8 1641
spec 1640 1506 1642
spec 1636 1507 1643
= 0 1631
= 1631 0
+ 0 1505
+ 8 1511
= 1648 11
= 1511 0
add0 1
law 1651
+ 1 1295
+ 1 1303
= 1654 5
= 1303 0
+ 1 1024
+ 1 1033
= 1658 5
= 1033 0
= 1033 2
spec 52 99 240
refl 1024
law 1663
subst 1661 709 1 1662 1664
subst 1660 1179 1 1652 1665
refl 1657
law 1667
subst 1659 1024 1 1666 1668
+ 0 1033
= 1303 1670
spec 52 20 240
refl 1295
law 1673
subst 1671 202 1 1672 1674
subst 1656 1657 1179 1669 1675
subst 1656 1179 1 1652 1676
refl 1653
law 1678
subst 1655 1295 1 1677 1679
+ 0 1303
= 1511 1681
spec 52 8 240
refl 1505
law 1684
subst 1682 714 1 1683 1685
subst 1650 1653 1179 1680 1686
subst 1650 1179 1 1652 1687
refl 1647
law 1689
subst 1649 1505 1 1688 1690
+ 0 1511
= 1631 1692
refl 1506
law 1694
subst 1693 58 0 458 1695
subst 1646 1647 2 1691 1696
subst 1646 2 0 509 1697
subst 1645 1506 0 1698 1695
mp 1630 1644 1699
+ 714 1304
= 0 1701
= 1701 0
+ 1 8
spec 6 8 240
+ 1 1296
+ 1 1304
= 1707 5
= 1304 0
add0 8
law 1710
+ 8 1295
+ 20 1303
= 1713 28
refl 1712
law 1715
subst 1714 1295 1 1677 1716
= 1304 1681
spec 59 8 240
refl 1296
law 1720
subst 1718 452 8 1719 1721
subst 1709 1712 505 1717 1722
subst 1709 505 8 1711 1723
refl 1706
law 1725
subst 1708 1296 8 1724 1726
+ 0 1304
= 1701 1728
spec 52 0 240
refl 1507
law 1731
subst 1729 51 1 1730 1732
subst 1703 1706 1704 1727 1733
subst 1703 1704 8 1705 1734
subst 1702 1507 8 1735 1732
mp 1629 1700 1736
subst 1504 1508 1297 1628 1737
mp 1479 1503 1738
+ 714 1305
= 0 1740
= 1740 0
+ 1 20
spec 6 20 240
+ 1 1298
+ 1 1305
= 1746 5
= 1305 0
+ 1 1025
+ 1 1034
= 1750 5
= 1034 0
+ 20 1
add0 20
law 1754
+ 20 1024
+ 99 1033
= 1757 100
refl 1756
law 1759
subst 1758 1024 1 1666 1760
= 1034 1670
spec 59 20 240
refl 1025
law 1764
subst 1762 700 20 1763 1765
subst 1752 1756 1753 1761 1766
subst 1752 1753 20 1755 1767
refl 1749
law 1769
subst 1751 1025 20 1768 1770
+ 0 1034
= 1305 1772
refl 1298
law 1774
subst 1773 714 1 1683 1775
subst 1748 1749 1743 1771 1776
subst 1748 1743 20 1744 1777
refl 1745
law 1779
subst 1747 1298 20 1778 1780
+ 0 1305
= 1740 1782
refl 1299
law 1784
subst 1783 51 1 1730 1785
subst 1742 1745 1743 1781 1786
subst 1742 1743 20 1744 1787
subst 1741 1299 20 1788 1785
mp 1478 1739 1789
subst 608 1300 1027 1477 1790
mp 1225 1294 1791
subst 1020 1028 713 1224 1792
spec 200 571 240
subst 1017 1018 713 1793 1794
mp 992 1016 1795
= 392 0
+ 701 1
+ 202 1798
+ 714 1799
+ 51 1800
+ 1023 1801
+ 1022 1800
= 1803 717
+ 728 1
+ 709 1805
+ 202 1806
+ 1032 1807
= 1808 731
+ 51 1807
+ 1038 1810
= 1811 738
imp 1809 1812
imp 1180 1813
+ 748 1
+ 724 1815
+ 709 1816
+ 1045 1817
= 1818 8
+ 51 1817
+ 1051 1820
= 1821 1187
imp 1819 1822
imp 1180 1823
all 1824
+ 767 1
+ 744 1826
+ 724 1827
+ 1059 1828
= 1829 8
+ 51 1828
+ 1065 1831
= 1832 220
imp 1830 1833
imp 1192 1834
all 1835
all 1836
+ 1077 789
= 1838 220
imp 1076 1839
imp 1192 1840
all 1841
all 1842
all 1843
spec 1212 1022 1213
spec 1844 1800 1845
spec 1837 1 1846
spec 1825 717 1847
spec 1814 0 1848
mp 1180 1849 1219
+ 1021 1799
= 1851 716
+ 1031 1806
= 1853 730
+ 51 1806
+ 1095 1855
= 1856 831
imp 1854 1857
imp 1180 1858
+ 1044 1816
= 1860 8
+ 51 1816
+ 1103 1862
= 1863 1187
imp 1861 1864
imp 1180 1865
all 1866
+ 1058 1827
= 1868 8
+ 51 1827
+ 1112 1870
= 1871 220
imp 1869 1872
imp 1192 1873
all 1874
all 1875
+ 1122 789
= 1877 220
imp 1121 1878
imp 1192 1879
all 1880
all 1881
all 1882
spec 1212 1021 1213
spec 1883 1799 1884
spec 1876 1 1885
spec 1867 716 1886
spec 1859 8 1887
mp 1180 1888 1219
+ 710 1798
= 1890 715
+ 725 1805
= 1892 729
+ 51 1805
+ 1140 1894
= 1895 877
imp 1893 1896
imp 1180 1897
+ 745 1815
= 1899 8
+ 51 1815
+ 1148 1901
= 1902 1187
imp 1900 1903
imp 1180 1904
all 1905
+ 764 1826
= 1907 8
+ 51 1826
+ 1157 1909
= 1910 220
imp 1908 1911
imp 1192 1912
all 1913
all 1914
+ 1165 789
= 1916 220
imp 903 1917
imp 1192 1918
all 1919
all 1920
all 1921
spec 1212 710 1213
spec 1922 1798 1923
spec 1915 1 1924
spec 1906 715 1925
spec 1898 20 1926
mp 1180 1927 1219
+ 58 1
+ 922 1929
= 1930 923
imp 723 1931
imp 921 1932
= 1930 757
imp 1186 1934
imp 921 1935
all 1936
= 1930 220
imp 1186 1938
imp 934 1939
all 1940
all 1941
spec 948 1 971
spec 1942 54 1943
spec 1937 54 1944
spec 1933 99 1945
mp 921 1946 976
mp 723 1947 824
mp 1891 1928 1948
mp 1852 1889 1949
mp 1804 1850 1950
= 99 1801
= 392 1229
imp 1488 1953
imp 1228 1954
= 210 0
= 806 11
imp 1956 1957
imp 1233 1958
all 1959
spec 1245 99 1246
spec 1960 1023 1961
spec 1955 1801 1962
mp 1226 1963 1293
+ 714 1807
= 0 1965
= 1965 0
spec 6 99 240
+ 1 1800
+ 1 1807
= 1970 5
= 1807 0
+ 1 1799
+ 1 1806
= 1974 5
= 1806 0
+ 1 1798
+ 1 1805
= 1978 5
= 1805 0
= 1805 2
spec 59 99 240
refl 1798
law 1983
subst 1981 701 99 1982 1984
subst 1980 528 99 534 1985
refl 1977
law 1987
subst 1979 1798 99 1986 1988
+ 0 1805
= 1806 1990
refl 1799
law 1992
subst 1991 202 1 1672 1993
subst 1976 1977 1459 1989 1994
subst 1976 1459 99 1968 1995
refl 1973
law 1997
subst 1975 1799 99 1996 1998
+ 0 1806
= 1807 2000
refl 1800
law 2002
subst 2001 714 1 1683 2003
subst 1972 1973 1459 1999 2004
subst 1972 1459 99 1968 2005
refl 1969
law 2007
subst 1971 1800 99 2006 2008
+ 0 1807
= 1965 2010
refl 1801
law 2012
subst 2011 51 1 1730 2013
subst 1967 1969 1459 2009 2014
subst 1967 1459 99 1968 2015
subst 1966 1801 99 2016 2013
mp 1952 1964 2017
subst 1797 1802 718 1951 2018
spec 200 99 240
subst 525 279 718 2019 2020
mp 991 1796 2021
subst 708 719 706 990 2022
refl 690
law 2024
subst 707 690 706 2023 2025
+ 51 1505
+ 706 2027
+ 705 1505
= 2029 705
+ 735 1511
= 2031 735
+ 51 1511
+ 740 2033
= 2034 740
imp 2032 2035
imp 723 2036
+ 748 702
+ 728 2038
+ 701 2039
+ 2040 1520
= 2041 8
+ 58 2040
+ 51 1520
+ 2043 2044
= 2045 757
imp 2042 2046
imp 723 2047
all 2048
+ 767 702
+ 748 2050
+ 728 2051
+ 2052 1530
= 2053 8
+ 58 2052
+ 51 1530
+ 2055 2056
= 2057 220
imp 2054 2058
imp 762 2059
all 2060
all 2061
* 54 781
+ 2063 702
+ 767 2064
+ 748 2065
+ 2066 99
= 2067 8
+ 58 2066
+ 2069 789
= 2070 220
imp 2068 2071
imp 762 2072
all 2073
all 2074
all 2075
spec 805 705 818
spec 2076 1505 2077
spec 2062 54 2078
spec 2049 705 2079
spec 2037 0 2080
mp 723 2081 824
+ 704 1295
= 2083 704
+ 734 1303
= 2085 734
+ 833 1562
= 2087 833
imp 2086 2088
imp 723 2089
+ 2039 1314
= 2091 8
+ 58 2039
+ 2093 1569
= 2094 757
imp 2092 2095
imp 723 2096
all 2097
+ 2051 1326
= 2099 8
+ 58 2051
+ 2101 1577
= 2102 220
imp 2100 2103
imp 762 2104
all 2105
all 2106
+ 2065 99
= 2108 8
+ 58 2065
+ 2110 789
= 2111 220
imp 2109 2112
imp 762 2113
all 2114
all 2115
all 2116
spec 805 704 818
spec 2117 1295 2118
spec 2107 54 2119
spec 2098 704 2120
spec 2090 8 2121
mp 723 2122 824
+ 703 1024
= 2124 703
+ 733 1033
= 2126 733
+ 879 1407
= 2128 879
imp 2127 2129
imp 723 2130
+ 2038 1046
= 2132 8
+ 58 2038
+ 2134 1414
= 2135 757
imp 2133 2136
imp 723 2137
all 2138
+ 2050 1060
= 2140 8
+ 58 2050
+ 2142 1422
= 2143 220
imp 2141 2144
imp 762 2145
all 2146
all 2147
+ 2064 99
= 2149 8
+ 58 2064
+ 2151 789
= 2152 220
imp 2150 2153
imp 762 2154
all 2155
all 2156
all 2157
spec 805 703 818
spec 2158 1024 2159
spec 2148 54 2160
spec 2139 703 2161
spec 2131 20 2162
mp 723 2163 824
+ 702 1
= 2165 702
+ 925 1181
= 2167 925
imp 2166 2168
imp 723 2169
= 2165 8
= 2167 757
imp 2171 2172
imp 723 2173
all 2174
= 2167 220
imp 2171 2176
imp 762 2177
all 2178
all 2179
+ 702 99
= 2181 8
+ 925 789
= 2183 220
imp 2182 2184
imp 762 2185
all 2186
all 2187
all 2188
spec 805 702 818
spec 2189 1 2190
spec 2180 54 2191
spec 2175 702 2192
spec 2170 99 2193
mp 723 2194 824
spec 3 702 240
mp 2166 2195 2196
mp 2125 2164 2197
mp 2084 2123 2198
mp 2030 2082 2199
= 1 2027
= 691 706
+ 452 735
= 634 2203
= 1 0
+ 2203 0
= 698 2206
imp 2205 2207
imp 2204 2208
= 654 8
+ 654 1
= 2211 11
imp 2205 2212
imp 2210 2213
all 2214
= 677 8
+ 677 20
= 2217 11
imp 190 2218
imp 2216 2219
all 2220
all 2221
spec 197 691 240
spec 2222 1 2223
spec 2215 706 2224
spec 2209 2027 2225
= 634 0
+ 54 640
+ 54 633
= 2229 0
+ 700 715
+ 452 2231
+ 58 2232
+ 1023 2233
+ 1022 2232
= 2235 705
+ 701 729
+ 700 2237
+ 1032 2238
= 2239 735
+ 58 2238
+ 1038 2241
= 2242 740
imp 2240 2243
imp 921 2244
+ 728 749
+ 701 2246
+ 1045 2247
= 2248 8
+ 58 2247
+ 1051 2250
= 2251 757
imp 2249 2252
imp 921 2253
all 2254
+ 748 768
+ 728 2256
+ 1059 2257
= 2258 8
+ 58 2257
+ 1065 2260
= 2261 220
imp 2259 2262
imp 934 2263
all 2264
all 2265
spec 1084 2232 1085
spec 2266 54 2267
spec 2255 705 2268
spec 2245 0 2269
mp 921 2270 976
+ 1021 2231
= 2272 704
+ 1031 2237
= 2274 734
+ 58 2237
+ 1095 2276
= 2277 833
imp 2275 2278
imp 921 2279
+ 1044 2246
= 2281 8
+ 58 2246
+ 1103 2283
= 2284 757
imp 2282 2285
imp 921 2286
all 2287
+ 1058 2256
= 2289 8
+ 58 2256
+ 1112 2291
= 2292 220
imp 2290 2293
imp 934 2294
all 2295
all 2296
spec 1129 2231 1130
spec 2297 54 2298
spec 2288 704 2299
spec 2280 8 2300
mp 921 2301 976
+ 58 729
+ 1140 2303
= 2304 879
imp 875 2305
imp 921 2306
+ 58 749
+ 1148 2308
= 2309 757
imp 884 2310
imp 921 2311
all 2312
+ 58 768
+ 1157 2314
= 2315 220
imp 893 2316
imp 934 2317
all 2318
all 2319
spec 1172 715 1173
spec 2320 54 2321
spec 2313 703 2322
spec 2307 20 2323
mp 921 2324 976
mp 873 2325 987
mp 2273 2302 2326
mp 2236 2271 2327
= 640 2233
= 633 0
= 2229 1229
imp 2330 2331
imp 1228 2332
= 653 0
+ 54 653
= 2335 11
imp 2334 2336
imp 1233 2337
all 2338
spec 1245 640 1246
spec 2339 1023 2340
spec 2333 2233 2341
mp 1226 2342 1293
+ 718 1027
+ 717 1026
= 2345 2232
+ 731 1035
= 2347 2238
+ 738 1039
= 2349 2241
imp 2348 2350
imp 921 2351
+ 751 1048
= 2353 8
+ 755 1052
= 2355 757
imp 2354 2356
imp 921 2357
all 2358
+ 770 1062
= 2360 8
+ 774 1066
= 2362 220
imp 2361 2363
imp 934 2364
all 2365
all 2366
+ 2063 54
+ 763 2368
+ 744 2369
+ 2370 99
= 2371 8
+ 51 2370
+ 2373 941
= 2374 220
imp 2372 2375
imp 934 2376
all 2377
all 2378
all 2379
spec 957 717 970
spec 2380 1026 2381
spec 2367 54 2382
spec 2359 2232 2383
spec 2352 0 2384
mp 921 2385 976
+ 716 1025
= 2387 2231
+ 730 1034
= 2389 2237
+ 831 1096
= 2391 2276
imp 2390 2392
imp 921 2393
+ 750 1047
= 2395 8
+ 840 1104
= 2397 757
imp 2396 2398
imp 921 2399
all 2400
+ 769 1061
= 2402 8
+ 849 1113
= 2404 220
imp 2403 2405
imp 934 2406
all 2407
all 2408
+ 2369 99
= 2410 8
+ 51 2369
+ 2412 941
= 2413 220
imp 2411 2414
imp 934 2415
all 2416
all 2417
all 2418
spec 957 716 970
spec 2419 1025 2420
spec 2409 54 2421
spec 2401 2231 2422
spec 2394 8 2423
mp 921 2424 976
+ 715 1024
= 2426 715
+ 729 1033
= 2428 729
+ 877 1141
= 2430 2303
imp 2429 2431
imp 921 2432
+ 749 1046
= 2434 8
+ 886 1149
= 2436 757
imp 2435 2437
imp 921 2438
all 2439
+ 768 1060
= 2441 8
+ 895 1158
= 2443 220
imp 2442 2444
imp 934 2445
all 2446
all 2447
+ 2368 99
= 2449 8
+ 51 2368
+ 2451 941
= 2452 220
imp 2450 2453
imp 934 2454
all 2455
all 2456
all 2457
spec 957 715 970
spec 2458 1024 2459
spec 2448 54 2460
spec 2440 715 2461
spec 2433 20 2462
mp 921 2463 976
+ 923 1181
= 2465 923
imp 723 2466
imp 723 2467
= 2465 757
imp 1186 2469
imp 723 2470
all 2471
= 2465 220
imp 1186 2473
imp 762 2474
all 2475
all 2476
+ 923 789
= 2478 220
imp 940 2479
imp 762 2480
all 2481
all 2482
all 2483
spec 805 54 818
spec 2484 1 2485
spec 2477 54 2486
spec 2472 54 2487
spec 2468 99 2488
mp 723 2489 824
mp 723 2490 824
mp 2427 2464 2491
mp 2388 2425 2492
mp 2346 2386 2493
+ 714 731
= 241 2495
+ 2495 0
= 633 2497
imp 608 2498
imp 2496 2499
= 619 8
= 653 11
imp 1234 2502
imp 2501 2503
all 2504
= 673 8
+ 673 20
= 2507 11
imp 190 2508
imp 2506 2509
all 2510
all 2511
spec 197 231 240
spec 2512 571 2513
spec 2505 718 2514
spec 2500 1027 2515
mp 991 2516 2021
mp 1225 2517 1791
subst 2330 2344 2233 2494 2518
mp 2329 2343 2519
subst 2230 2234 706 2328 2520
spec 200 640 240
subst 2227 2228 706 2521 2522
mp 2202 2226 2523
= 1 1505
= 1 1252
imp 2205 2526
spec 206 1 1255
spec 2527 1505 2528
= 1 1295
= 1 203
imp 2205 2531
spec 1264 1 1265
spec 2532 1295 2533
= 1 1024
= 1 1261
imp 2205 2536
spec 1274 1 1275
spec 2537 1024 2538
= 1 1
= 1 1271
imp 2205 2541
spec 1284 1 1285
spec 2542 1 2543
refl 1
law 2545
mp 2540 2544 2546
mp 2535 2539 2547
mp 2530 2534 2548
mp 2525 2529 2549
mp 2201 2524 2550
subst 699 2028 706 2200 2551
subst 699 706 690 2026 2552
mp 696 697 2553
intro 2554
mp 652 694 2555
+ 642 0
= 2557 241
imp 2558 86
all 2559
imp 2560 86
+ 656 0
= 2562 619
imp 2563 86
all 2564
imp 2565 86
+ 619 8
= 662 2567
imp 2568 86
all 2569
imp 2570 86
imp 624 2571
imp 2566 2572
+ 1005 0
= 2574 673
imp 2575 86
all 2576
imp 2577 86
+ 1007 0
+ 673 8
= 2579 2580
imp 2581 86
all 2582
imp 2583 86
imp 95 2584
imp 2578 2585
all 2586
+ 114 210
+ 2588 209
s 2589
+ 2590 0
= 2591 99
imp 2592 86
all 2593
imp 2594 86
+ 2590 20
+ 2596 0
= 2597 122
imp 2598 86
all 2599
imp 2600 86
imp 95 2601
imp 2595 2602
all 2603
all 2604
spec 131 572 240
spec 2605 231 2606
spec 2587 231 2607
spec 2573 571 2608
= 2562 8
imp 2610 86
all 2611
imp 2612 86
imp 1017 2613
spec 97 572 240
spec 2614 231 2615
mp 580 2616 240
mp 2561 2609 2617
mp 617 2618 240
mp 648 2556 2619
mp 639 641 2620
intro 2621
mp 618 632 2622
mp 596 612 2623
= 2557 114
imp 2625 86
all 2626
imp 2627 86
imp 2628 86
imp 2613 86
imp 2630 607
spec 187 571 240
spec 2631 99 2632
+ 642 114
s 2634
+ 2635 0
= 2636 2634
imp 2637 86
all 2638
imp 2639 86
+ 572 99
spec 146 2641 240
+ 241 642
+ 2643 0
= 2644 2634
imp 2645 86
all 2646
imp 2647 86
= 2636 2643
imp 2649 86
all 2650
imp 2651 86
+ 656 210
s 2653
+ 2654 0
+ 619 656
= 2655 2656
imp 2657 86
all 2658
imp 2659 86
+ 2656 0
= 2661 8
imp 2662 86
all 2663
imp 2664 86
= 2655 8
imp 2666 86
all 2667
imp 2668 86
imp 2665 2669
imp 2660 2670
+ 1005 209
s 2672
+ 2673 0
= 2674 20
imp 2675 86
all 2676
imp 2677 86
= 2674 8
imp 2679 86
all 2680
imp 2681 86
imp 95 2682
imp 2678 2683
all 2684
+ 231 572
s 2641
spec 112 2687 240
spec 2685 2686 2688
spec 2671 2641 2689
+ 2687 1
= 2691 2686
spec 2650 1 240
+ 2635 1
= 2694 0
= 0 2643
= 2643 0
+ 718 713
+ 717 712
= 2699 705
+ 731 727
= 2701 735
+ 738 737
= 2703 740
imp 2702 2704
imp 921 2705
+ 751 747
= 2707 8
+ 755 754
= 2709 757
imp 2708 2710
imp 921 2711
all 2712
+ 770 766
= 2714 8
+ 774 773
= 2716 220
imp 2715 2717
imp 934 2718
all 2719
all 2720
spec 2380 712 2381
spec 2721 54 2722
spec 2713 705 2723
spec 2706 0 2724
mp 921 2725 976
+ 716 711
= 2727 704
+ 730 726
= 2729 734
+ 831 830
= 2731 833
imp 2730 2732
imp 921 2733
+ 750 746
= 2735 8
+ 840 839
= 2737 757
imp 2736 2738
imp 921 2739
all 2740
+ 769 765
= 2742 8
+ 849 848
= 2744 220
imp 2743 2745
imp 934 2746
all 2747
all 2748
spec 2419 711 2420
spec 2749 54 2750
spec 2741 704 2751
spec 2734 8 2752
mp 921 2753 976
+ 715 710
= 2755 703
+ 729 725
= 2757 733
+ 877 876
= 2759 879
imp 2758 2760
imp 921 2761
+ 749 745
= 2763 8
+ 886 885
= 2765 757
imp 2764 2766
imp 921 2767
all 2768
+ 768 764
= 2770 8
+ 895 894
= 2772 220
imp 2771 2773
imp 934 2774
all 2775
all 2776
spec 2458 710 2459
spec 2777 54 2778
spec 2769 703 2779
spec 2762 20 2780
mp 921 2781 976
+ 923 922
= 2783 925
imp 919 2784
imp 723 2785
= 2783 757
imp 929 2787
imp 723 2788
all 2789
= 2783 220
imp 929 2791
imp 762 2792
all 2793
all 2794
spec 2484 54 2485
spec 2795 54 2796
spec 2790 702 2797
spec 2786 99 2798
mp 723 2799 824
mp 919 2800 986
mp 2756 2782 2801
mp 2728 2754 2802
mp 2700 2726 2803
= 2643 2497
imp 1017 2805
imp 2496 2806
= 656 0
= 2656 11
imp 2808 2809
imp 2501 2810
all 2811
spec 2512 572 2513
spec 2812 718 2813
spec 2807 713 2814
mp 991 2815 2021
mp 992 2816 1795
subst 2697 2698 706 2804 2817
refl 2686
law 2819
subst 2696 2686 706 2818 2820
= 2687 706
= 2635 2203
= 2694 2206
imp 2205 2824
imp 2823 2825
= 2654 8
+ 2654 1
= 2828 11
imp 2205 2829
imp 2827 2830
all 2831
= 2673 8
+ 2673 20
= 2834 11
imp 190 2835
imp 2833 2836
all 2837
all 2838
spec 197 2687 240
spec 2839 1 2840
spec 2832 706 2841
spec 2826 2027 2842
= 2635 0
+ 54 2641
+ 54 2634
= 2846 0
= 2641 2233
= 2634 0
= 2846 1229
imp 2849 2850
imp 1228 2851
= 2653 0
+ 54 2653
= 2854 11
imp 2853 2855
imp 1233 2856
all 2857
spec 1245 2641 1246
spec 2858 1023 2859
spec 2852 2233 2860
mp 1226 2861 1293
+ 713 1801
+ 712 1800
= 2864 2232
+ 727 1807
= 2866 2238
+ 737 1810
= 2868 2241
imp 2867 2869
imp 723 2870
+ 747 1817
= 2872 8
+ 754 1820
= 2874 757
imp 2873 2875
imp 723 2876
all 2877
+ 766 1828
= 2879 8
+ 773 1831
= 2881 220
imp 2880 2882
imp 762 2883
all 2884
all 2885
spec 796 1800 819
spec 2886 54 2887
spec 2878 2232 2888
spec 2871 0 2889
mp 723 2890 824
+ 711 1799
= 2892 2231
+ 726 1806
= 2894 2237
+ 830 1855
= 2896 2276
imp 2895 2897
imp 723 2898
+ 746 1816
= 2900 8
+ 839 1862
= 2902 757
imp 2901 2903
imp 723 2904
all 2905
+ 765 1827
= 2907 8
+ 848 1870
= 2909 220
imp 2908 2910
imp 762 2911
all 2912
all 2913
spec 865 1799 866
spec 2914 54 2915
spec 2906 2231 2916
spec 2899 8 2917
mp 723 2918 824
+ 876 1894
= 2920 2303
imp 1893 2921
imp 723 2922
+ 885 1901
= 2924 757
imp 1900 2925
imp 723 2926
all 2927
+ 894 1909
= 2929 220
imp 1908 2930
imp 762 2931
all 2932
all 2933
spec 911 1798 912
spec 2934 54 2935
spec 2928 715 2936
spec 2923 20 2937
mp 723 2938 824
mp 1891 2939 1948
mp 2893 2919 2940
mp 2865 2891 2941
= 2634 995
imp 1488 2943
imp 994 2944
= 2653 11
imp 1956 2946
imp 999 2947
all 2948
spec 1012 99 1013
spec 2949 713 2950
spec 2945 1801 2951
mp 992 2952 1795
mp 1952 2953 2017
subst 2849 2863 2233 2942 2954
mp 2848 2862 2955
subst 2847 2234 706 2328 2956
spec 200 2641 240
subst 2844 2845 706 2957 2958
mp 2822 2843 2959
mp 2201 2960 2550
subst 2695 2028 706 2200 2961
subst 2695 706 2686 2821 2962
mp 2692 2693 2963
intro 2964
mp 2652 2690 2965
= 613 642
imp 2967 86
all 2968
imp 2969 86
= 620 656
imp 2971 86
all 2972
imp 2973 86
+ 656 8
= 2661 2975
imp 2976 86
all 2977
imp 2978 86
imp 2613 2979
imp 2974 2980
+ 673 0
= 2982 1005
imp 2983 86
all 2984
imp 2985 86
+ 2507 0
+ 1005 8
= 2987 2988
imp 2989 86
all 2990
imp 2991 86
imp 95 2992
imp 2986 2993
all 2994
s 781
+ 2996 0
= 2997 99
imp 2998 86
all 2999
imp 3000 86
+ 2996 20
+ 3002 0
= 3003 122
imp 3004 86
all 3005
imp 3006 86
imp 95 3007
imp 3001 3008
all 3009
all 3010
spec 131 231 240
spec 3011 572 3012
spec 2995 572 3013
spec 2981 99 3014
= 231 572
imp 525 624
spec 97 231 240
spec 3017 572 3018
= 0 642
refl 572
law 3021
subst 3020 572 231 240 3022
mp 3016 3019 3023
mp 2970 3015 3024
mp 2628 3025 240
mp 2648 2966 3026
mp 2640 2642 3027
intro 3028
mp 2629 2633 3029
mp 591 2624 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
spec 585 72 3036
spec 579 235 3037
spec 570 0 3038
spec 561 99 3039
mp 554 3040 240
intro 3041
refl 233
law 3043
subst 243 233 233 3044 240
= 0 242
subst 3046 232 256 549 546
subst 258 256 232 3047 389
subst 258 232 233 3045 3048
mp 554 3042 3049
intro 3050
mp 238 553 3051
intro 3052
gen 3053
gen 3054
gen 3055
gen 3056
intro 3057
* 781 8
+ 3059 210
* 209 8
+ 3061 114
+ 3060 3062
= 3063 0
* 211 0
+ 3065 213
+ 781 209
* 3067 8
+ 210 114
+ 3068 3069
= 3070 0
+ 73 213
* 99 8
+ 3073 3069
+ 3073 0
= 3074 3075
refl 3072
law 3077
subst 3076 213 8 240 3078
+ 67 3069
= 3070 3080
refl 3066
law 3082
subst 3081 211 20 240 3083
subst 3071 3072 220 3079 3084
* 0 210
* 0 209
+ 3087 674
+ 3086 3088
= 0 3070
+ 3086 3087
+ 3091 674
* 8 209
* 8 781
+ 3093 3094
+ 3095 0
+ 3094 0
+ 3093 3097
= 3096 3098
* 20 781
+ 3100 8
+ 3101 0
+ 3100 11
= 3102 3103
all 3104
spec 26 3086 240
spec 3105 3087 3106
spec 3099 674 3107
+ 3091 213
+ 3095 3069
= 3110 3096
+ 210 0
+ 0 210
= 3112 3113
spec 18 114 240
spec 3114 99 3115
refl 3109
law 3117
subst 3111 213 674 3116 3118
+ 0 3069
= 3070 3120
= 3068 0
+ 210 209
* 3123 0
+ 209 781
* 3125 8
= 3126 0
+ 217 215
+ 3061 3059
= 3129 0
+ 3086 215
+ 3093 3059
+ 3093 0
= 3132 3133
* 781 0
* 0 781
= 3135 3136
spec 69 209 240
spec 3137 0 3138
refl 3131
law 3140
subst 3134 215 3087 3139 3141
+ 0 3059
= 3129 3143
= 215 3087
spec 69 210 240
spec 3145 0 3146
refl 3128
law 3148
subst 3144 217 3086 3147 3149
subst 3130 3131 3091 3142 3150
* 3125 0
+ 215 3135
= 3152 3153
+ 781 8
* 3155 0
+ 3135 62
= 3156 3157
all 3158
spec 83 210 240
spec 3159 209 3160
spec 3154 0 3161
subst 3127 3128 3091 3151 3162
= 3068 67
+ 781 0
+ 0 781
= 3165 3166
spec 18 209 240
spec 3167 210 3168
refl 3065
law 3170
subst 3164 211 3123 3169 3171
subst 3122 3124 3091 3163 3172
subst 3121 3065 3091 3173 3083
subst 3071 3109 3092 3119 3174
subst 3071 3092 3089 3108 3175
subst 3090 3066 3089 3176 3083
+ 3087 114
+ 3086 99
+ 3178 3179
+ 3094 210
+ 3093 114
+ 3181 3182
= 3183 0
+ 3086 674
+ 3087 3185
+ 3094 3133
= 3187 3098
v n8
* 20 3189
+ 3190 11
+ 3190 0
+ 8 3192
= 3191 3193
all 3194
spec 37 3087 240
spec 3195 3086 3196
spec 3188 674 3197
+ 114 3179
+ 3087 3199
+ 210 3182
+ 3094 3201
= 3202 3097
= 3201 0
+ 3086 213
+ 3093 3069
= 3206 3133
refl 3205
law 3208
subst 3207 213 674 3116 3209
+ 210 3133
+ 3093 3112
= 3211 3212
+ 209 11
+ 209 0
+ 8 3215
= 3214 3216
all 3217
spec 37 114 240
spec 3218 3086 3219
spec 3213 99 3220
subst 3204 3205 3185 3210 3221
refl 3200
law 3223
subst 3203 3199 3185 3222 3224
+ 3181 0
+ 3094 3112
= 3226 3227
+ 3190 8
+ 3229 0
= 3230 3191
all 3231
spec 26 3087 240
spec 3232 114 3233
spec 3228 3179 3234
subst 3184 3200 3186 3225 3235
subst 3184 3186 3089 3198 3236
+ 3178 218
+ 3181 3062
= 3239 3226
= 3062 299
refl 218
law 3242
subst 3241 217 3086 3147 3243
refl 3238
law 3245
subst 3240 218 3179 3244 3246
+ 0 3062
= 3063 3248
= 3060 3113
refl 216
law 3251
subst 3250 215 3087 3139 3252
refl 219
law 3254
subst 3249 216 3178 3253 3255
subst 3064 3238 3180 3247 3256
subst 3064 3180 3089 3237 3257
subst 3064 3089 3066 3177 3258
subst 3064 3066 220 3085 3259
intro 3260
intro 3261
gen 3262
gen 3263
gen 3264
gen 3265
gen 3266
gen 3267
gen 3268
mp 230 3058 3269
intro 3270
+ 709 8
= 0 3272
= 3272 0
spec 6 0 240
= 3272 16
refl 203
law 3277
subst 3276 202 1 1672 3278
subst 3274 5 0 3275 3279
subst 3273 203 0 3280 3278
subst 190 0 203 3281 240
intro 3282
gen 3283
gen 3284
gen 3285
mp 208 3271 3286
intro 3287
gen 519
mp 201 3288 3289
intro 3290
= 213 0
= 597 28
refl 586
law 3294
subst 3293 20 0 240 3295
= 213 348
refl 191
law 3298
subst 3297 99 8 240 3299
subst 3292 586 11 3296 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 198 3291 3307
intro 3308
imp 161 86
spec 183 0 240
spec 182 8 3311
mp 3310 3312 240
mp 169 240 3313
intro 3314
dne 3315
intro 3316
gen 3317
gen 3318
mp 188 3309 3319
intro 3320
= 0 8
imp 3322 86
spec 172 0 240
spec 171 8 3324
imp 108 86
= 11 99
imp 3327 86
all 3328
imp 3329 86
imp 3326 3330
spec 163 8 240
spec 3331 0 3332
mp 157 3333 240
mp 161 3325 3334
imp 190 108
spec 97 8 240
spec 3336 0 3337
refl 0
law 3339
subst 3322 0 8 240 3340
mp 91 3338 3341
mp 95 240 3342
intro 3343
mp 3323 3335 3344
intro 3345
gen 3346
gen 3347
mp 184 3321 3348
intro 3349
= 134 20
imp 3351 86
all 3352
imp 3353 86
spec 146 8 240
+ 231 0
= 3356 20
imp 3357 86
all 3358
imp 3359 86
= 3356 8
imp 3361 86
all 3362
imp 3363 86
imp 95 3364
imp 3360 3365
= 613 20
imp 3367 86
all 3368
imp 3369 86
= 613 8
imp 3371 86
all 3372
imp 3373 86
imp 95 3374
imp 3370 3375
all 3376
spec 112 9 240
spec 3377 0 3378
spec 3366 8 3379
imp 190 86
imp 3381 3364
imp 108 3382
spec 172 8 240
spec 3383 0 3384
mp 95 3385 240
mp 165 3386 240
mp 169 3380 3387
mp 161 3388 240
mp 3354 3355 3389
intro 3390
dne 3391
intro 3392
intro 3393
gen 3394
gen 3395
mp 177 3350 3396
intro 3397
spec 155 0 240
mp 149 3399 240
= 613 99
imp 3401 86
all 3402
imp 3403 86
spec 3402 0 240
+ 241 8
= 3406 0
= 0 99
= 0 120
refl 122
law 3410
subst 3409 122 20 240 3411
refl 20
law 3413
subst 3408 20 122 3412 3414
= 3406 115
= 0 20
refl 8
law 3418
subst 3417 8 150 240 3419
+ 54 348
+ 99 150
+ 114 9
= 0 3423
= 3423 0
+ 99 199
+ 114 393
= 3427 0
+ 54 100
+ 54 245
= 3430 199
refl 3429
law 3432
subst 3431 100 348 381 3433
+ 114 199
+ 54 115
= 3435 3436
+ 210 11
+ 8 3112
= 3438 3439
all 3440
spec 37 99 240
spec 3441 54 3442
spec 3437 0 3443
subst 3428 3429 3421 3434 3444
= 3423 115
refl 3422
law 3447
subst 3446 150 199 519 3448
subst 3425 3426 3421 3445 3449
subst 3424 3422 3421 3450 3448
+ 279 0
+ 392 8
= 3453 0
+ 392 0
= 3455 3436
spec 399 99 400
spec 3456 0 3457
subst 3454 3429 3421 3434 3458
= 3406 16
refl 3356
law 3461
subst 3460 231 279 544 3462
subst 3407 3452 3421 3459 3463
subst 3407 3421 3422 3451 3464
subst 3416 150 8 3420 3465
subst 3407 122 20 3415 3466
mp 3357 3405 3467
intro 3468
mp 3404 240 3469
intro 3470
gen 3471
mp 153 3400 3472
intro 3473
dne 3474
mp 3360 240 3475
intro 3476
= 99 100
subst 3322 0 1 240 3340
= 0 528
refl 1753
law 3481
subst 3480 1753 20 1755 3482
subst 3478 1 0 3479 3483
subst 1482 28 8 240 3484
mp 40 240 3485
intro 3486
dne 3487
mp 3360 240 3488
intro 3489
mp 149 3477 3490
intro 3491
dne 3492
mp 3360 240 3493
intro 3494
gen 3495
mp 94 240 3496
intro 3497
dne 3498
intro 3499
intro 3500
gen 3501
gen 3502
mp 173 3398 3503
intro 3504
= 11 133
imp 3506 86
all 3507
imp 3508 86
imp 185 3509
all 3510
imp 163 3511
all 3512
imp 89 86
= 11 1
imp 3515 86
all 3516
imp 3517 86
imp 3514 3518
all 3519
ind 163
spec 89 0 240
mp 89 240 3522
intro 3523
dne 3524
intro 3525
gen 3526
mp 3520 3521 3527
= 28 231
imp 3529 86
all 3530
imp 3531 86
= 11 241
imp 3533 86
all 3534
imp 3535 86
spec 140 0 240
spec 139 20 3537
= 115 8
imp 3539 86
all 3540
imp 3541 86
imp 3542 86
= 11 114
imp 3544 86
all 3545
imp 3546 86
imp 3543 3547
spec 3548 0 240
= 613 9
imp 3550 86
all 3551
imp 3552 86
imp 3542 3553
spec 140 20 240
spec 3554 0 3555
mp 108 3556 240
subst 3374 150 8 3420 3557
mp 3360 240 3558
intro 3559
mp 3326 3549 3560
mp 3330 3538 3561
subst 3536 150 8 3420 3562
mp 3532 240 3563
intro 3564
gen 3565
mp 153 3400 3566
intro 3567
dne 3568
mp 3509 240 3569
intro 3570
= 11 231
imp 3572 86
all 3573
imp 3574 86
spec 89 9 240
subst 3575 1 0 3479 3576
mp 3509 240 3577
intro 3578
mp 149 3571 3579
intro 3580
dne 3581
intro 3582
gen 3583
intro 3584
gen 3585
mp 3513 3528 3586
mp 164 3505 3587
intro 3588
= 150 1
imp 3590 86
= 9 150
imp 3592 86
all 3593
imp 3594 86
imp 3591 3595
imp 155 3596
all 3597
imp 2540 86
= 1 150
imp 3600 86
all 3601
imp 3602 86
imp 3599 3603
ind 155
mp 2540 240 2546
intro 3606
dne 3607
intro 3608
mp 3604 3605 3609
= 150 150
spec 3593 0 240
refl 150
law 3613
mp 3611 3612 3614
intro 3615
intro 3616
intro 3617
gen 3618
mp 3598 3610 3619
mp 156 3589 3620
intro 3621
nz 0
law 3623
+ 8 150
= 3625 505
+ 0 9
= 3627 2
= 9 1
imp 3628 3629
+ 0 133
= 3631 16
= 133 8
imp 3632 3633
all 3634
spec 49 150 240
spec 3635 1 3636
spec 3630 8 3637
+ 20 9
= 3639 0
+ 133 8
= 3641 0
= 0 1753
refl 505
law 3644
subst 3643 505 8 1711 3645
subst 3642 8 505 3646 240
+ 54 16
= 0 3641
+ 1240 8
= 3650 0
+ 54 21
= 3652 199
= 28 45
spec 18 8 240
spec 3654 0 3655
refl 268
law 3657
subst 3653 11 16 3656 3658
+ 1240 0
+ 54 28
= 3660 3661
spec 399 8 400
spec 3662 0 3663
subst 3651 268 3648 3659 3664
= 3641 16
= 133 0
spec 3654 54 3655
+ 20 54
= 0 3669
= 3669 0
s 1753
= 3672 150
refl 506
law 3674
subst 3673 505 8 1711 3675
addS 8 1
law 3677
subst 3671 506 9 3676 3678
refl 501
law 3680
subst 3670 501 9 3679 3681
subst 3667 501 393 3668 3682
refl 10
law 3684
subst 3666 9 393 3683 3685
subst 3642 397 3648 3665 3686
subst 3649 10 3648 3687 3685
+ 20 393
= 3689 0
+ 20 199
= 3691 3661
+ 99 11
+ 8 100
= 3693 3694
all 3695
spec 37 8 240
spec 3696 54 3697
spec 3692 0 3698
subst 3690 268 3648 3659 3699
= 3639 28
refl 3625
law 3702
subst 3701 150 199 519 3703
subst 3640 267 3648 3700 3704
subst 3640 3648 10 3688 3705
subst 3640 10 505 3647 3706
mp 3626 3638 3707
mp 3590 3624 3708
mp 86 240 3709
intro 3710
gen 3711
mp 144 240 3712
intro 3713
dne 3714
intro 3715
gen 3716
mp 147 3622 3717
intro 3718
= 3356 133
imp 3720 86
all 3721
imp 3722 86
spec 3721 0 240
+ 231 8
= 3725 150
= 0 122
refl 28
law 3728
subst 3727 28 8 240 3729
subst 3417 8 28 3730 3419
= 3725 0
+ 54 45
s 28
s 122
= 0 3735
= 3735 0
+ 45 54
+ 8 99
+ 3739 54
= 3740 0
+ 0 1240
spec 269 20 271
+ 0 3669
+ 8 294
= 3745 11
= 100 348
spec 18 20 240
spec 3747 54 3748
refl 3744
law 3750
subst 3746 3669 1240 3749 3751
+ 3739 0
= 3753 3694
spec 25 20 324
spec 3754 54 3755
subst 3741 3744 3742 3752 3756
subst 3741 3742 3733 3743 3757
s 45
= 0 3740
+ 45 1
s 3761
+ 3739 1
s 3763
= 3764 150
add0 45
law 3766
refl 3762
law 3768
subst 3765 3761 45 3767 3769
addS 45 1
law 3771
subst 3741 3762 3759 3770 3772
refl 3738
law 3774
subst 3760 3738 3759 3773 3775
= 3735 150
spec 3747 0 3748
refl 3734
law 3779
subst 3777 28 45 3778 3780
subst 3737 3759 3738 3776 3781
subst 3737 3738 3733 3758 3782
subst 3736 3734 3733 3783 3780
+ 279 8
= 3785 0
+ 54 122
= 3787 199
refl 3661
law 3789
subst 3788 28 45 3778 3790
= 3452 3429
spec 399 20 400
spec 3792 0 3793
subst 3786 3661 3733 3791 3794
= 3725 16
= 231 0
= 0 294
= 294 0
= 529 150
refl 3672
law 3801
subst 3800 1753 20 1755 3802
addS 20 1
law 3804
subst 3799 3672 133 3803 3805
refl 3669
law 3807
subst 3798 3669 133 3806 3808
subst 3797 3669 1240 3749 3809
refl 134
law 3811
subst 3796 133 1240 3810 3812
subst 3732 3660 3733 3795 3813
subst 3732 3733 3734 3784 3814
subst 3726 28 8 3731 3815
mp 135 3724 3816
intro 3817
mp 3723 240 3818
intro 3819
gen 3820
mp 94 240 3821
intro 3822
dne 3823
intro 3824
gen 3825
gen 3826
mp 141 3719 3827
intro 3828
+ 210 99
+ 3830 0
= 3831 120
imp 3832 86
all 3833
imp 3834 86
+ 209 114
+ 3836 0
= 3837 3830
imp 3838 86
all 3839
imp 3840 86
+ 3830 11
= 3842 120
spec 3839 11 240
+ 3836 21
= 3845 348
+ 210 8
= 0 210
+ 209 20
= 0 3849
refl 3847
law 3851
subst 3850 3847 114 240 3852
refl 114
law 3854
subst 3848 114 3847 3853 3855
+ 3849 0
= 3845 3857
= 0 245
refl 100
law 3860
subst 3859 100 20 240 3861
subst 3408 20 100 3862 3414
= 3845 0
+ 99 210
+ 8 3865
+ 0 3866
+ 3847 100
+ 3849 245
= 0 3869
= 3869 0
+ 8 210
+ 3872 348
+ 20 209
+ 3874 350
= 3875 0
+ 0 3865
+ 8 3877
spec 3696 0 3697
spec 35 3865 3879
+ 210 348
+ 8 3881
+ 209 350
+ 20 3883
= 3884 28
= 3883 0
+ 0 3830
+ 8 3836
= 3888 11
+ 0 209
= 3215 3890
spec 18 210 240
spec 3891 99 3892
refl 3887
law 3894
subst 3889 3830 3865 3893 3895
+ 781 11
+ 8 3165
= 3897 3898
all 3899
spec 37 210 240
spec 3900 0 3901
spec 3217 99 3902
subst 3886 3887 3877 3896 3903
refl 3882
law 3905
subst 3885 3881 3877 3904 3906
+ 3874 0
+ 20 3215
= 3908 3909
+ 122 0
= 3911 3693
all 3912
spec 26 8 240
spec 3913 210 3914
spec 3910 348 3915
subst 3876 3882 3878 3907 3916
subst 3876 3878 3867 3880 3917
+ 3872 100
+ 3874 245
= 3920 3908
refl 3919
law 3922
subst 3921 100 348 381 3923
+ 0 245
= 3869 3925
spec 3891 8 3892
refl 3868
law 3928
subst 3926 3847 3872 3927 3929
subst 3871 3919 3873 3924 3930
subst 3871 3873 3867 3918 3931
subst 3870 3868 3867 3932 3929
+ 3865 16
+ 114 209
+ 3935 586
= 3936 0
+ 0 3872
+ 99 3938
+ 8 3874
+ 114 3940
= 3941 0
+ 99 3872
+ 0 3943
+ 114 3874
+ 8 3945
= 3946 11
+ 114 28
+ 20 115
= 3948 3949
spec 3441 8 3442
spec 3950 210 3951
refl 3944
law 3953
subst 3947 3943 3866 3952 3954
+ 114 11
= 3956 363
spec 3441 0 3442
spec 3957 3872 3958
subst 3942 3944 3867 3955 3959
+ 210 16
+ 99 3961
+ 209 586
+ 114 3963
= 3964 115
= 3963 0
+ 0 3847
+ 8 3849
= 3968 11
refl 3967
law 3970
subst 3969 3847 3872 3927 3971
spec 3217 8 3902
subst 3966 3967 3938 3972 3973
refl 3962
law 3975
subst 3965 3961 3938 3974 3976
+ 3935 0
+ 114 3215
= 3978 3979
+ 3847 0
= 3981 3438
all 3982
spec 26 99 240
spec 3983 210 3984
spec 3980 16 3985
subst 3937 3962 3939 3977 3986
subst 3937 3939 3867 3960 3987
+ 3865 11
+ 3935 21
= 3990 3978
refl 3989
law 3992
subst 3991 11 16 3656 3993
+ 0 21
= 3845 3995
refl 3842
law 3997
subst 3996 3830 3865 3893 3998
subst 3864 3989 3934 3994 3999
subst 3864 3934 3867 3988 4000
subst 3864 3867 3868 3933 4001
subst 3858 100 20 3863 4002
subst 3846 3847 114 3856 4003
mp 3843 3844 4004
intro 4005
mp 3841 240 4006
intro 4007
gen 4008
mp 103 240 4009
intro 4010
dne 4011
mp 3835 240 4012
intro 4013
gen 4014
mp 118 240 4015
intro 4016
dne 4017
intro 4018
intro 4019
gen 4020
gen 4021
gen 4022
gen 4023
mp 132 3829 4024
intro 4025
= 115 20
imp 4027 86
all 4028
imp 4029 86
= 3112 99
imp 4031 86
all 4032
imp 4033 86
= 3956 20
spec 4032 11 240
+ 210 21
= 4037 0
= 4037 16
= 0 114
+ 210 20
= 0 4041
refl 245
law 4043
subst 4042 245 99 240 4044
refl 99
law 4046
subst 4040 99 245 4045 4047
+ 0 350
+ 245 0
+ 4041 8
= 0 4051
= 4051 0
+ 20 210
+ 4054 8
= 4055 0
+ 8 299
spec 35 114 3879
+ 20 3847
= 4059 28
spec 3114 0 3115
refl 363
law 4062
subst 4060 115 299 4061 4063
+ 4054 0
+ 20 3112
= 4065 4066
spec 3913 114 3914
spec 4067 0 4068
subst 4056 363 4057 4064 4069
subst 4056 4057 4049 4058 4070
= 4051 16
spec 3114 8 3115
refl 4050
law 4074
subst 4072 245 350 4073 4075
subst 4053 362 4049 4071 4076
subst 4052 4050 4049 4077 4075
+ 114 16
+ 210 586
= 4080 0
+ 8 4041
= 4082 11
refl 3925
law 4084
subst 4083 245 350 4073 4085
spec 3218 0 3219
spec 3440 8 4087
subst 4081 3925 4049 4086 4088
= 4037 3112
refl 3956
law 4091
subst 4090 11 16 3656 4092
subst 4038 4079 4049 4089 4093
subst 4038 4049 4050 4078 4094
subst 4039 245 99 4048 4095
subst 4038 100 20 3863 4096
mp 4035 4036 4097
intro 4098
mp 4034 240 4099
intro 4100
gen 4101
mp 103 240 4102
intro 4103
dne 4104
mp 4030 240 4105
intro 4106
gen 4107
mp 103 240 4108
intro 4109
dne 4110
intro 4111
intro 4112
gen 4113
gen 4114
gen 4115
mp 113 4026 4116
intro 4117
= 505 0
spec 93 1 240
= 1753 0
subst 4121 8 0 240 1711
mp 4119 4120 4122
intro 4123
intro 4124
gen 4125
gen 4126
mp 98 4118 4127
intro 4128
spec 87 0 240
mp 6 4130 3275
intro 4131
gen 4132
mp 90 4129 4133
intro 4134
* 191 8
= 4136 0
* 0 21
* 8 191
= 4139 0
* 0 20
+ 4141 67
* 8 99
* 8 20
+ 4143 4144
= 4145 0
+ 73 67
+ 3073 4144
= 4148 3075
spec 69 0 240
spec 68 8 4150
refl 4147
law 4152
subst 4149 67 62 4151 4153
+ 0 4144
= 4145 4155
spec 68 20 4150
refl 4142
law 4158
subst 4156 4141 73 4157 4159
subst 4146 4147 80 4154 4160
* 8 100
+ 4143 62
= 4162 4163
spec 77 0 240
spec 76 20 4165
spec 4164 8 4166
subst 4140 4142 80 4161 4167
* 191 0
* 0 191
= 4169 4170
spec 69 21 240
spec 4171 0 4172
subst 4137 4138 80 4168 4173
gen 4174
gen 4175
gen 4176
mp 84 4135 4177
intro 4178
* 20 3625
* 20 150
+ 72 4181
= 4180 4182
imp 75 4183
all 4184
* 8 2
* 8 1
+ 62 4187
= 4186 4188
ind 75
* 20 505
= 4191 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 4195 4196
* 20 1
= 0 4198
mul0 8
law 4200
refl 4187
law 4202
subst 4199 4187 1 4201 4203
refl 4194
law 4205
subst 4197 1 4187 4204 4206
= 0 4195
add0 62
law 4209
subst 4208 4194 62 4210 4206
subst 4193 4194 4188 4207 4211
= 4191 73
refl 4186
law 4214
subst 4213 2 0 509 4215
subst 4192 62 4188 4212 4216
mp 4189 4190 4217
* 99 3639
= 4219 0
* 20 12
s 21
* 99 4222
= 4223 0
+ 71 20
* 99 21
+ 4226 99
= 4227 0
+ 74 20
+ 557 3073
+ 4230 99
= 4231 0
+ 73 20
+ 72 4233
+ 3073 99
+ 557 4235
+ 557 0
= 4236 4237
* 99 9
= 0 4239
mulS 20 0
law 4241
refl 4181
law 4243
subst 4240 4181 4233 4242 4244
refl 4234
law 4246
subst 4238 4233 4181 4245 4247
+ 4230 0
+ 557 3075
= 4249 4250
+ 565 8
+ 4252 0
+ 565 11
= 4253 4254
all 4255
spec 26 72 240
spec 4256 73 4257
spec 4251 20 4258
subst 4232 4234 4182 4248 4259
= 4227 348
refl 4225
law 4262
subst 4261 71 74 240 4263
subst 4228 4229 4182 4260 4264
mulS 20 11
law 4266
subst 4224 4225 4182 4265 4267
= 4219 235
addS 8 0
law 4270
refl 4180
law 4272
subst 4269 3625 12 4271 4273
subst 4220 4221 4182 4268 4274
intro 4275
gen 4276
mp 4185 4218 4277
gen 4278
gen 4279
mp 78 4179 4280
intro 4281
* 8 150
* 150 8
= 4283 4284
imp 68 4285
all 4286
* 0 1
= 4288 51
ind 68
= 4187 0
= 0 714
refl 51
law 4293
subst 4292 51 1 1730 4294
mul0 0
law 4296
subst 4291 1 51 4295 4297
mp 4289 4290 4298
* 20 9
= 4300 0
+ 62 8
+ 72 20
= 4303 0
+ 67 8
* 9 20
= 0 4306
spec 65 0 240
spec 64 8 4308
refl 4284
law 4310
subst 4307 4284 4305 4309 4311
= 4303 45
refl 4302
law 4314
subst 4313 62 67 240 4315
subst 4304 4305 4284 4312 4316
mulS 8 0
law 4318
subst 4301 4302 4284 4317 4319
intro 4320
gen 4321
mp 4287 4299 4322
gen 4323
mp 70 4282 4324
intro 4325
* 9 150
+ 4283 150
= 4327 4328
imp 64 4329
all 4330
* 150 1
+ 4288 1
= 4332 4333
ind 64
* 9 1
= 4336 0
+ 4187 1
= 0 4338
add0 4288
law 4340
refl 4333
law 4342
subst 4339 4333 4288 4341 4343
= 0 4187
refl 4288
law 4346
subst 4345 4288 1 4297 4347
subst 2205 4288 4333 4344 4348
mul0 150
law 4350
subst 4337 1 4333 4349 4351
mp 4334 4335 4352
* 133 9
= 4354 0
+ 61 9
* 133 8
+ 4357 133
= 4358 0
+ 63 9
+ 72 8
+ 4361 133
= 4362 0
+ 63 8
s 4364
+ 4361 20
s 4366
= 4367 0
+ 4302 0
s 4369
+ 4303 8
s 4371
= 4372 0
+ 4302 150
+ 4303 9
= 4375 3627
= 0 4300
refl 4283
law 4378
subst 4377 4283 4302 4319 4379
refl 4374
law 4381
subst 4376 4302 4283 4380 4382
= 0 4375
addS 4302 0
law 4385
subst 4384 4374 4370 4386 4382
subst 4373 4374 4328 4383 4387
= 4367 150
+ 4361 0
+ 4196 8
= 4390 4391
+ 557 8
+ 4393 0
+ 4237 8
= 4394 4395
all 4396
spec 32 62 240
spec 4397 0 4398
spec 4392 8 4399
refl 4365
law 4401
subst 4389 4364 4369 4400 4402
subst 4368 4370 4328 4388 4403
addS 63 8
law 4405
subst 4363 4365 4328 4404 4406
= 4358 3631
refl 4356
law 4409
subst 4408 61 63 240 4410
subst 4359 4360 4328 4407 4411
mulS 9 0
law 4413
subst 4355 4356 4328 4412 4414
intro 4415
gen 4416
mp 4331 4353 4417
gen 4418
mp 66 4326 4419
intro 4420
* 54 150
= 4422 150
imp 59 4423
all 4424
* 54 1
= 4426 1
ind 59
mul0 54
law 4429
mp 4427 4428 4430
* 54 9
= 4432 0
+ 452 54
= 4434 0
s 1929
+ 452 1
s 4437
= 4438 0
s 58
s 452
= 4441 150
refl 4440
law 4443
subst 4442 58 0 240 4444
= 4438 150
add0 58
law 4447
refl 4436
law 4449
subst 4446 1929 58 4448 4450
subst 4439 4440 150 4445 4451
addS 58 1
law 4453
subst 4435 4436 150 4452 4454
mulS 54 0
law 4456
subst 4433 923 150 4455 4457
intro 4458
gen 4459
mp 4425 4431 4460
mp 60 4421 4461
intro 4462
* 8 54
= 4464 0
+ 4288 0
+ 4187 8
= 4467 0
= 4467 16
refl 4466
law 4470
subst 4469 4288 1 4297 4471
subst 4468 5 0 3275 4472
mulS 0 1
law 4474
subst 4465 4466 0 4473 4475
gen 4476
mp 57 4463 4477
intro 4478
* 1 150
= 4480 1
imp 52 4481
all 4482
* 1 1
= 4484 1
ind 52
mul0 1
law 4487
mp 4485 4486 4488
* 1 9
= 4490 0
+ 714 1
= 4492 0
add0 51
law 4494
subst 4493 51 1 240 4495
mulS 1 0
law 4497
subst 4491 1181 1 4496 4498
intro 4499
gen 4500
mp 4483 4489 4501
mp 53 4479 4502
intro 4503
= 100 28
= 99 20
imp 4505 4506
= 115 11
= 114 8
imp 4508 4509
all 4510
spec 43 20 240
spec 4511 8 4512
spec 4507 0 4513
= 122 0
= 3739 0
spec 17 8 499
subst 4516 16 11 4517 240
subst 4515 45 11 4518 3778
mp 39 4514 4519
intro 4520
gen 4521
gen 4522
gen 4523
mp 50 4504 4524
intro 4525
+ 20 150
= 4527 3625
imp 4528 40
imp 41 4529
all 4530
= 505 2
imp 4532 91
ind 41
subst 4121 2 0 509 240
subst 190 505 0 4535 3646
intro 4536
mp 4533 4534 4537
= 3734 12
inj 28 11
law 4540
+ 99 9
= 4542 0
subst 4543 3625 12 4271 240
= 0 4542
addS 20 0
law 4546
refl 4527
law 4548
subst 4545 4527 3734 4547 4549
subst 3737 4527 12 4544 4550
mp 4539 4541 4551
mp 39 240 4552
intro 4553
intro 4554
gen 4555
mp 4531 4538 4556
gen 4557
gen 4558
mp 44 4526 4559
intro 4560
+ 99 21
= 4562 0
+ 191 8
= 4564 0
+ 586 0
+ 597 0
+ 20 100
= 4567 4568
spec 3913 20 3914
spec 4569 0 4570
= 4564 16
spec 3747 8 3748
refl 22
law 4574
subst 4572 21 586 4573 4575
subst 4565 4566 34 4571 4576
= 0 4564
+ 191 0
+ 99 28
= 4579 4580
= 4050 3956
all 4582
spec 26 20 240
spec 4583 8 4584
spec 4581 0 4585
subst 4578 22 23 4586 4575
subst 4563 22 34 4577 4587
gen 4588
gen 4589
gen 4590
mp 38 4561 4591
intro 4592
+ 20 16
+ 122 20
= 0 4595
spec 4583 0 4584
spec 3912 8 4597
refl 29
law 4599
subst 4596 29 4594 4598 4600
= 4562 100
refl 23
law 4603
subst 4602 11 16 3656 4604
subst 4563 4594 29 4601 4605
subst 4565 23 29 4606 4586
gen 4607
gen 4608
gen 4609
mp 33 4593 4610
intro 4611
+ 21 150
+ 20 3625
= 4613 4614
imp 24 4615
all 4616
+ 11 1
+ 8 2
= 4618 4619
ind 24
+ 21 1
= 4622 0
= 21 28
= 0 505
refl 2
law 4626
subst 4625 2 0 509 4627
refl 11
law 4629
subst 4624 0 2 4628 4630
add0 11
law 4632
subst 4623 11 4619 4631 4633
mp 4620 4621 4634
+ 191 9
= 4636 0
s 22
s 4564
= 4639 0
s 23
s 4562
= 4642 0
+ 20 12
+ 99 4222
= 4645 100
= 0 3639
subst 4647 3625 12 4271 3703
refl 4644
law 4649
subst 4646 12 3625 4648 4650
= 0 4645
addS 20 11
law 4653
subst 4652 4644 4641 4654 4650
subst 4643 4644 4614 4651 4655
= 4639 150
refl 4638
law 4658
subst 4657 22 23 240 4659
subst 4640 4641 4614 4656 4660
addS 21 0
law 4662
subst 4637 4638 4614 4661 4663
intro 4664
gen 4665
mp 4617 4635 4666
gen 4667
gen 4668
mp 27 4612 4669
intro 4670
+ 150 8
= 3625 4672
imp 17 4673
all 4674
= 2 5
ind 17
= 0 1704
refl 5
law 4679
subst 4678 5 0 3275 4680
subst 4119 0 5 4681 509
mp 4676 4677 4682
= 4222 0
s 16
+ 9 20
= 0 4686
spec 14 0 240
spec 13 8 4688
refl 4672
law 4690
subst 4687 4672 4685 4689 4691
= 4222 150
refl 12
law 4694
subst 4693 11 16 240 4695
subst 4684 4685 4672 4692 4696
subst 3640 12 4672 4697 4271
intro 4698
gen 4699
mp 4675 4683 4700
gen 4701
mp 19 4671 4702
intro 4703
+ 9 150
s 3625
= 4705 4706
imp 13 4707
all 4708
+ 150 1
= 4710 504
ind 13
+ 9 1
= 4713 0
subst 3592 0 2 4628 3614
add0 150
law 4716
subst 4714 150 504 4715 4717
mp 4711 4712 4718
+ 133 9
= 4720 0
s 10
s 3641
= 4723 0
s 12
s 4222
= 4726 150
refl 4725
law 4728
subst 4727 12 3625 4648 4729
= 4723 150
refl 4722
law 4732
subst 4731 10 12 240 4733
subst 4724 4725 4706 4730 4734
addS 9 0
law 4736
subst 4721 4722 4706 4735 4737
intro 4738
gen 4739
mp 4709 4719 4740
gen 4741
mp 15 4704 4742
intro 4743
+ 1 150
= 4745 150
imp 6 4746
all 4747
ind 6
mp 1180 4749 1652
+ 1 9
= 4751 0
s 5
s 1704
= 4754 150
refl 4753
law 4756
subst 4755 5 0 240 4757
addS 1 0
law 4759
subst 4752 4753 150 4758 4760
intro 4761
gen 4762
mp 4748 4750 4763
mp 7 4744 4764
intro 4765
gen 509
mp 4 4766 4767"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((Nat.succ n0) * (Nat.succ n3)) = (Nat.succ (n1 * n2)))) → (((((Nat.succ n0) * (Nat.succ n3)) = (Nat.succ (n1 * n2))) → (((n0 + n3) + (n0 * n3)) = (n1 * n2))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((Nat.succ n0) * (Nat.succ n3)) = (Nat.succ (n1 * n2)))) ∧ ((((Nat.succ n0) * (Nat.succ n3)) = (Nat.succ (n1 * n2))) → (((n0 + n3) + (n0 * n3)) = (n1 * n2)))))))) :=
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
