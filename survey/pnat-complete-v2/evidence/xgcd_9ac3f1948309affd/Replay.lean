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
  peanis_table% "v n5
s 0
v n1
s 2
* 1 3
v n4
v n0
s 6
* 5 7
+ 4 8
+ 0 5
+ 10 2
* 0 2
+ 11 12
* 5 6
+ 13 14
s 15
= 9 16
v n3
* 18 3
v n2
s 20
* 21 7
+ 19 22
+ 18 20
+ 24 6
* 18 2
+ 25 26
* 20 6
+ 27 28
s 29
= 23 30
bot
imp 31 32
imp 17 33
imp 34 32
all 35
all 36
all 37
all 38
all 39
all 40"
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
v n3
* 70 6
s 17
s 1
* 72 73
+ 71 74
+ 70 17
+ 76 1
* 70 5
+ 77 78
+ 79 58
s 80
= 75 81
v n5
s 83
* 84 6
v n4
* 86 73
+ 85 87
+ 83 86
+ 89 5
* 83 5
+ 90 91
* 86 1
+ 92 93
s 94
= 88 95
hyp
v n6
s 98
* 99 72
* 83 6
+ 100 101
= 102 1
* 1 86
* 5 83
+ 86 83
+ 105 106
+ 5 107
+ 104 108
+ 39 109
+ 98 83
+ 111 17
* 98 17
+ 112 113
+ 114 91
s 115
= 1 116
= 116 1
+ 109 39
* 17 98
+ 83 98
+ 120 121
+ 17 122
+ 105 123
+ 124 39
= 125 1
+ 39 108
+ 104 127
+ 39 1
+ 105 129
+ 105 1
+ 39 131
= 130 132
+ 120 8
+ 120 1
+ 5 135
= 134 136
all 137
spec 34 104 97
spec 138 39 139
spec 133 108 140
+ 108 39
+ 104 142
+ 123 39
+ 105 144
= 145 131
= 144 1
+ 39 107
+ 5 148
+ 17 129
+ 39 25
= 150 151
+ 70 8
+ 70 1
+ 5 154
= 153 155
all 156
spec 34 5 97
spec 157 39 158
spec 152 107 159
+ 107 39
+ 5 161
+ 122 39
+ 17 163
= 164 25
= 163 1
+ 39 106
+ 105 167
+ 120 129
+ 39 135
= 169 170
v n7
* 70 172
+ 173 8
+ 173 1
+ 5 175
= 174 176
all 177
spec 34 105 97
spec 178 39 179
spec 171 106 180
+ 106 39
+ 105 182
+ 121 39
+ 120 184
= 185 135
= 184 1
+ 39 83
+ 86 188
+ 83 129
+ 83 1
+ 39 191
= 190 192
+ 98 8
+ 98 1
+ 5 195
= 194 196
all 197
spec 34 86 97
spec 198 39 199
spec 193 83 200
+ 83 39
+ 86 202
+ 98 39
+ 83 204
= 205 191
+ 1 98
= 195 207
spec 15 83 97
spec 208 39 209
refl 203
law 211
subst 206 202 188 210 212
+ 121 1
+ 83 195
= 214 215
+ 98 5
+ 217 1
= 218 194
all 219
spec 23 86 97
spec 220 83 221
spec 216 39 222
subst 187 203 189 213 223
subst 187 189 167 201 224
refl 183
law 226
subst 186 182 167 225 227
+ 122 1
+ 120 214
= 229 230
+ 173 5
+ 232 1
= 233 174
all 234
spec 23 105 97
spec 235 106 236
spec 231 39 237
subst 166 183 168 228 238
subst 166 168 148 181 239
refl 162
law 241
subst 165 161 148 240 242
+ 123 1
+ 17 229
= 244 245
+ 70 5
+ 247 1
= 248 153
all 249
spec 23 5 97
spec 250 107 251
spec 246 39 252
subst 147 162 149 243 253
subst 147 149 127 160 254
refl 143
law 256
subst 146 142 127 255 257
+ 124 1
+ 105 244
= 259 260
+ 120 5
+ 262 1
= 263 134
all 264
spec 23 104 97
spec 265 108 266
spec 261 39 267
subst 126 143 128 258 268
subst 126 128 110 141 269
s 109
= 1 125
+ 109 0
s 273
+ 124 0
s 275
= 276 73
add0 109
law 278
refl 274
law 280
subst 277 273 109 279 281
addS 109 0
law 283
subst 126 274 271 282 284
refl 119
law 286
subst 272 119 271 285 287
= 116 73
= 115 1
+ 108 104
+ 123 105
= 292 1
+ 104 107
+ 5 294
+ 17 131
+ 105 25
= 296 297
spec 157 104 158
spec 298 107 299
+ 107 104
+ 5 301
+ 122 105
+ 17 303
= 304 25
= 303 1
+ 104 106
+ 105 307
+ 120 131
+ 105 135
= 309 310
spec 178 104 179
spec 311 106 312
+ 106 104
+ 105 314
+ 121 105
+ 120 316
= 317 135
= 316 1
+ 104 83
+ 86 320
+ 83 131
+ 105 191
= 322 323
spec 198 104 199
spec 324 83 325
+ 83 104
+ 86 327
+ 98 105
+ 83 329
= 330 191
spec 208 104 209
refl 328
law 333
subst 331 327 320 332 334
spec 216 104 222
subst 319 328 321 335 336
subst 319 321 307 326 337
refl 315
law 339
subst 318 314 307 338 340
spec 231 104 237
subst 306 315 308 341 342
subst 306 308 294 313 343
refl 302
law 345
subst 305 301 294 344 346
spec 246 104 252
subst 293 302 295 347 348
subst 293 295 109 300 349
+ 108 93
+ 123 91
= 352 244
* 83 1
* 1 83
= 354 355
spec 54 86 97
spec 356 1 357
refl 351
law 359
subst 353 93 104 358 360
+ 1 91
= 115 362
= 114 1
+ 5 106
+ 365 105
+ 17 121
+ 367 120
= 368 1
+ 106 105
+ 5 370
+ 121 120
+ 17 372
= 373 25
= 372 1
+ 105 83
+ 86 376
+ 83 135
+ 120 191
= 378 379
spec 198 105 199
spec 380 83 381
+ 83 105
+ 86 383
+ 98 120
+ 83 385
= 386 191
spec 208 105 209
refl 384
law 389
subst 387 383 376 388 390
spec 216 105 222
subst 375 384 377 391 392
subst 375 377 107 382 393
refl 371
law 395
subst 374 370 107 394 396
+ 367 1
+ 17 214
= 398 399
spec 250 106 251
spec 400 105 401
subst 369 371 108 397 402
+ 365 91
+ 367 113
= 405 398
* 98 1
* 1 98
= 407 408
spec 54 83 97
spec 409 5 410
refl 404
law 412
subst 406 91 105 411 413
+ 1 113
= 114 415
= 112 1
+ 106 5
+ 121 17
= 419 1
+ 5 83
+ 86 421
+ 83 25
+ 17 191
= 423 424
spec 198 5 199
spec 425 83 426
+ 83 5
+ 86 428
+ 98 17
+ 83 430
= 431 191
spec 208 5 209
refl 429
law 434
subst 432 428 421 433 435
spec 216 5 222
subst 420 429 422 436 437
subst 420 422 365 427 438
+ 1 17
= 112 440
spec 208 86 209
refl 90
law 443
subst 441 89 106 442 444
subst 417 418 365 439 445
refl 92
law 447
subst 416 90 365 446 448
subst 364 404 366 414 449
subst 364 366 108 403 450
refl 94
law 452
subst 363 92 108 451 453
subst 290 351 291 361 454
subst 290 291 109 350 455
refl 95
law 457
subst 289 94 109 456 458
subst 118 271 119 288 459
subst 118 119 110 270 460
subst 117 95 110 461 458
+ 5 376
+ 39 463
+ 104 86
+ 464 465
+ 120 98
+ 17 467
+ 39 468
+ 469 376
= 470 1
+ 463 465
+ 39 472
+ 468 376
+ 39 474
= 475 129
= 474 1
+ 376 465
+ 5 478
+ 467 376
+ 17 480
= 481 25
= 480 1
+ 83 465
+ 105 484
+ 98 376
+ 120 486
= 487 135
= 486 1
+ 104 89
+ 105 111
= 491 131
refl 490
law 493
subst 492 89 106 442 494
+ 98 131
+ 105 195
= 496 497
+ 172 8
+ 172 1
+ 5 500
= 499 501
all 502
spec 34 83 97
spec 503 104 504
spec 498 86 505
subst 489 490 307 495 506
refl 485
law 508
subst 488 484 307 507 509
+ 467 1
+ 120 195
= 511 512
spec 235 83 236
spec 513 465 514
subst 483 485 308 510 515
subst 483 308 294 313 516
refl 479
law 518
subst 482 478 294 517 519
+ 468 1
+ 17 511
= 521 522
spec 250 376 251
spec 523 465 524
subst 477 479 295 520 525
subst 477 295 109 300 526
refl 473
law 528
subst 476 472 109 527 529
+ 469 1
+ 39 521
= 531 532
+ 39 5
+ 534 1
+ 39 8
= 535 536
all 537
spec 23 39 97
spec 538 463 539
spec 533 465 540
subst 471 473 110 530 541
+ 464 87
+ 469 101
= 544 531
= 101 1
* 86 129
* 83 534
= 548 1
+ 86 104
+ 1 83
= 191 551
spec 15 86 97
spec 552 104 553
* 86 39
+ 555 93
* 83 39
+ 557 91
= 558 1
+ 86 93
+ 83 91
= 561 191
refl 560
law 563
subst 562 93 104 358 564
= 558 362
spec 41 86 97
refl 556
law 568
subst 566 555 86 567 569
subst 559 560 550 565 570
* 83 129
+ 557 354
= 572 573
* 98 8
* 98 5
+ 576 407
= 575 577
all 578
spec 62 86 97
spec 579 39 580
spec 574 1 581
subst 549 556 550 571 582
subst 549 550 465 554 583
= 101 354
= 6 1
+ 1 39
spec 15 1 97
spec 14 39 588
+ 5 39
= 1 590
= 590 1
+ 1 0
s 593
+ 5 0
s 595
= 596 73
add0 1
law 598
refl 594
law 600
subst 597 593 1 599 601
addS 1 0
law 603
subst 592 594 73 602 604
refl 587
law 606
subst 591 587 73 605 607
subst 586 587 129 589 608
refl 87
law 610
subst 585 73 129 609 611
subst 546 547 465 584 612
refl 543
law 614
subst 545 87 465 613 615
+ 1 101
= 102 617
= 100 1
* 188 534
+ 39 98
+ 39 17
* 621 622
= 623 1
+ 534 376
+ 622 1
= 626 151
spec 538 5 539
spec 627 376 628
* 39 534
+ 630 548
* 39 622
* 98 622
+ 632 633
= 634 1
+ 534 548
+ 622 633
= 637 626
= 633 1
* 98 39
+ 640 113
= 641 1
+ 98 113
= 643 195
refl 561
law 645
subst 644 91 105 411 646
= 641 415
spec 41 83 97
refl 558
law 650
subst 648 557 83 649 651
subst 642 561 383 647 652
* 98 129
+ 640 407
= 654 655
* 172 8
* 172 5
* 172 1
+ 658 659
= 657 660
all 661
spec 62 83 97
spec 662 39 663
spec 656 5 664
subst 639 558 383 653 665
subst 639 383 376 388 666
refl 636
law 668
subst 638 548 376 667 669
+ 1 633
= 634 671
= 632 1
* 39 39
* 39 5
+ 674 675
* 39 17
+ 674 677
= 678 1
+ 39 675
+ 39 677
= 681 129
spec 44 5 97
refl 680
law 684
subst 682 675 5 683 685
+ 1 677
= 678 687
spec 44 39 97
refl 676
law 690
subst 688 674 39 689 691
subst 679 680 534 686 692
* 39 129
+ 674 43
= 694 695
* 39 8
+ 675 43
= 697 698
all 699
spec 62 39 97
spec 700 39 701
spec 696 5 702
subst 673 676 534 693 703
refl 631
law 705
subst 672 630 534 704 706
subst 635 636 625 670 707
* 621 1
+ 43 407
= 709 710
* 534 1
+ 43 47
= 712 713
all 714
spec 68 39 97
spec 715 83 716
spec 711 534 717
subst 624 631 625 708 718
subst 624 625 464 629 719
* 188 6
* 621 72
= 722 709
= 72 1
= 25 440
spec 15 5 97
spec 725 39 726
+ 17 39
= 1 728
= 728 1
+ 17 0
s 731
= 732 73
add0 5
law 734
refl 596
law 736
subst 733 595 5 735 737
addS 5 0
law 739
subst 730 596 6 738 740
refl 590
law 742
subst 729 590 6 741 743
subst 724 590 534 727 744
refl 721
law 746
subst 723 6 534 745 747
* 1 72
= 100 749
= 99 1
= 1 204
= 204 1
+ 83 0
s 754
+ 98 0
s 756
= 757 73
add0 83
law 759
refl 755
law 761
subst 758 754 83 760 762
addS 83 0
law 764
subst 753 755 84 763 765
refl 202
law 767
subst 752 202 84 766 768
subst 751 202 188 210 769
refl 85
law 771
subst 750 84 188 770 772
subst 619 721 620 748 773
subst 619 620 464 720 774
refl 88
law 776
subst 618 85 464 775 777
subst 103 543 466 616 778
subst 103 466 110 542 779
subst 103 110 95 462 780
mp 96 97 781
* 86 72
s 70
* 784 6
+ 783 785
= 786 1
* 1 17
* 5 70
+ 17 70
+ 789 790
+ 788 791
+ 1 792
+ 39 793
+ 86 70
+ 795 5
* 86 17
+ 796 797
+ 798 78
s 799
= 1 800
= 800 1
+ 793 39
* 17 86
+ 70 86
+ 804 805
+ 789 806
+ 5 807
+ 808 39
= 809 1
+ 39 792
+ 1 811
+ 5 129
= 813 536
spec 34 1 97
spec 33 39 815
spec 814 792 816
+ 792 39
+ 1 818
+ 807 39
+ 5 820
= 821 8
= 820 1
+ 39 791
+ 788 824
+ 789 129
+ 789 1
+ 39 827
= 826 828
+ 804 8
+ 804 1
+ 5 831
= 830 832
all 833
spec 34 788 97
spec 834 39 835
spec 829 791 836
+ 791 39
+ 788 838
+ 806 39
+ 789 840
= 841 827
= 840 1
+ 39 790
+ 789 844
+ 804 129
+ 39 831
= 846 847
* 70 83
+ 849 8
+ 849 1
+ 5 851
= 850 852
all 853
spec 34 789 97
spec 854 39 855
spec 848 790 856
+ 790 39
+ 789 858
+ 805 39
+ 804 860
= 861 831
= 860 1
+ 39 70
+ 17 864
+ 70 129
+ 39 154
= 866 867
+ 86 8
+ 86 1
+ 5 870
= 869 871
all 872
spec 34 17 97
spec 873 39 874
spec 868 70 875
+ 70 39
+ 17 877
+ 86 39
+ 70 879
= 880 154
+ 1 86
= 870 882
spec 15 70 97
spec 883 39 884
refl 878
law 886
subst 881 877 864 885 887
+ 805 1
+ 70 870
= 889 890
+ 86 5
+ 892 1
= 893 869
all 894
spec 23 17 97
spec 895 70 896
spec 891 39 897
subst 863 878 865 888 898
subst 863 865 844 876 899
refl 859
law 901
subst 862 858 844 900 902
+ 806 1
+ 804 889
= 904 905
+ 849 5
+ 907 1
= 908 850
all 909
spec 23 789 97
spec 910 790 911
spec 906 39 912
subst 843 859 845 903 913
subst 843 845 824 857 914
refl 839
law 916
subst 842 838 824 915 917
+ 807 1
+ 789 904
= 919 920
+ 804 5
+ 922 1
= 923 830
all 924
spec 23 788 97
spec 925 791 926
spec 921 39 927
subst 823 839 825 918 928
subst 823 825 811 837 929
refl 819
law 931
subst 822 818 811 930 932
+ 808 1
+ 5 919
= 934 935
spec 23 1 97
spec 22 792 937
spec 936 39 938
subst 810 819 812 933 939
subst 810 812 794 817 940
s 793
= 1 809
+ 793 0
s 944
+ 808 0
s 946
= 947 73
add0 793
law 949
refl 945
law 951
subst 948 944 793 950 952
addS 793 0
law 954
subst 810 945 942 953 955
refl 803
law 957
subst 943 803 942 956 958
= 800 73
= 799 1
+ 1 791
+ 962 788
+ 5 806
+ 964 789
= 965 1
+ 791 788
+ 1 967
+ 806 789
+ 5 969
= 970 8
= 969 1
+ 788 790
+ 789 973
+ 804 827
+ 789 831
= 975 976
spec 854 788 855
spec 977 790 978
+ 790 788
+ 789 980
+ 805 789
+ 804 982
= 983 831
= 982 1
+ 788 70
+ 17 986
+ 70 827
+ 789 154
= 988 989
spec 873 788 874
spec 990 70 991
+ 70 788
+ 17 993
+ 86 789
+ 70 995
= 996 154
spec 883 788 884
refl 994
law 999
subst 997 993 986 998 1000
spec 891 788 897
subst 985 994 987 1001 1002
subst 985 987 973 992 1003
refl 981
law 1005
subst 984 980 973 1004 1006
spec 906 788 912
subst 972 981 974 1007 1008
subst 972 974 792 979 1009
refl 968
law 1011
subst 971 967 792 1010 1012
+ 964 1
+ 5 904
= 1014 1015
spec 22 791 937
spec 1016 788 1017
subst 966 968 793 1013 1018
+ 962 58
+ 964 78
= 1021 1014
* 70 1
* 1 70
= 1023 1024
spec 54 17 97
spec 1025 1 1026
refl 1020
law 1028
subst 1022 58 788 1027 1029
+ 1 78
= 799 1031
= 798 1
+ 1 790
+ 1034 789
+ 5 805
+ 1036 804
= 1037 1
+ 790 789
+ 1 1039
+ 805 804
+ 5 1041
= 1042 8
= 1041 1
+ 789 70
+ 17 1045
+ 70 831
+ 804 154
= 1047 1048
spec 873 789 874
spec 1049 70 1050
+ 70 789
+ 17 1052
+ 86 804
+ 70 1054
= 1055 154
spec 883 789 884
refl 1053
law 1058
subst 1056 1052 1045 1057 1059
spec 891 789 897
subst 1044 1053 1046 1060 1061
subst 1044 1046 791 1051 1062
refl 1040
law 1064
subst 1043 1039 791 1063 1065
+ 1036 1
+ 5 889
= 1067 1068
spec 22 790 937
spec 1069 789 1070
subst 1038 1040 962 1066 1071
+ 1034 78
+ 1036 797
= 1074 1067
= 93 104
spec 54 70 97
spec 1076 5 1077
refl 1073
law 1079
subst 1075 78 789 1078 1080
+ 1 797
= 798 1082
= 796 1
+ 790 1
+ 805 5
= 1086 1
+ 1 70
+ 17 1088
spec 873 1 874
spec 156 70 1090
+ 17 154
+ 70 892
= 1093 154
spec 883 1 884
refl 1092
law 1096
subst 1094 154 1088 1095 1097
spec 891 1 897
subst 1087 1092 1089 1098 1099
subst 1087 1089 1034 1091 1100
= 796 13
spec 883 17 884
refl 77
law 1104
subst 1102 76 790 1103 1105
subst 1084 1085 1034 1101 1106
refl 79
law 1108
subst 1083 77 1034 1107 1109
subst 1033 1073 1035 1081 1110
subst 1033 1035 962 1072 1111
refl 80
law 1113
subst 1032 79 962 1112 1114
subst 961 1020 963 1030 1115
subst 961 963 793 1019 1116
refl 81
law 1118
subst 960 80 793 1117 1119
subst 802 942 803 959 1120
subst 802 803 794 941 1121
subst 801 81 794 1122 1119
+ 788 17
+ 1 1124
+ 39 1125
+ 1045 1126
+ 804 86
+ 5 1045
+ 39 1129
+ 1128 1130
= 1131 1
+ 1 973
+ 39 1133
+ 789 1134
+ 789 805
+ 5 1136
+ 39 1137
+ 804 1138
= 1139 1
+ 789 1133
+ 39 1141
+ 804 1137
+ 39 1143
= 1144 129
= 1143 1
+ 1 974
+ 804 1136
+ 5 1148
= 1149 8
refl 1147
law 1151
subst 1150 974 792 979 1152
spec 854 1 855
spec 833 973 1154
subst 1146 1147 793 1153 1155
refl 1142
law 1157
subst 1145 1141 793 1156 1158
spec 848 1133 856
subst 1140 1142 794 1159 1160
+ 70 1126
+ 789 1162
+ 86 1130
+ 804 1164
= 1165 831
= 1164 1
+ 70 1125
+ 39 1168
+ 86 1129
+ 39 1170
= 1171 129
= 1170 1
+ 70 1124
+ 1 1174
+ 86 1045
+ 5 1176
= 1177 8
= 1176 1
+ 788 76
+ 789 795
= 1181 827
refl 1180
law 1183
subst 1182 76 790 1103 1184
+ 86 827
+ 789 870
= 1186 1187
+ 83 8
+ 5 191
= 1189 1190
all 1191
spec 34 70 97
spec 1192 788 1193
spec 1188 17 1194
subst 1179 1180 973 1185 1195
refl 1175
law 1197
subst 1178 1174 973 1196 1198
spec 1192 1 1193
spec 872 1124 1200
subst 1173 1175 1133 1199 1201
refl 1169
law 1203
subst 1172 1168 1133 1202 1204
+ 86 129
+ 39 870
= 1206 1207
spec 1192 39 1193
spec 1208 1125 1209
subst 1167 1169 1134 1205 1210
refl 1163
law 1212
subst 1166 1162 1134 1211 1213
+ 1128 1
+ 804 870
= 1215 1216
spec 910 70 911
spec 1217 1126 1218
subst 1132 1163 1135 1214 1219
subst 1132 1135 794 1161 1220
+ 1045 74
+ 1128 785
= 1223 1215
= 785 1
* 622 129
* 864 534
= 1227 1
+ 129 1124
spec 538 1 539
spec 537 1124 1230
* 17 129
+ 694 1232
* 70 534
+ 630 1234
= 1235 1
+ 129 1232
+ 534 1234
= 1238 535
= 1234 1
+ 17 788
= 154 1088
spec 15 17 97
spec 1242 788 1243
* 17 39
+ 1245 58
* 70 39
+ 1247 78
= 1248 1
+ 17 58
+ 70 78
= 1251 154
refl 1250
law 1253
subst 1252 58 788 1027 1254
= 1248 1031
spec 41 17 97
refl 1246
law 1258
subst 1256 1245 17 1257 1259
subst 1249 1250 1241 1255 1260
* 70 129
+ 1247 1023
= 1262 1263
* 86 8
* 86 5
+ 1266 93
= 1265 1267
all 1268
spec 62 17 97
spec 1269 39 1270
spec 1264 1 1271
subst 1240 1246 1241 1261 1272
subst 1240 1241 1124 1244 1273
refl 1237
law 1275
subst 1239 1232 1124 1274 1276
+ 1 1234
= 1235 1278
= 630 1
= 676 1
+ 39 43
= 680 129
spec 44 1 97
refl 1282
law 1285
subst 1283 43 1 1284 1286
+ 1 675
= 676 1288
refl 695
law 1290
subst 1289 674 39 689 1291
subst 1281 1282 129 1287 1292
spec 696 1 702
subst 1280 695 129 1293 1294
refl 1233
law 1296
subst 1279 694 129 1295 1297
subst 1236 1237 1229 1277 1298
* 864 1
+ 43 1023
= 1300 1301
spec 715 17 716
spec 1302 129 1303
subst 1228 1233 1229 1299 1304
subst 1228 1229 1126 1231 1305
* 622 73
* 864 6
= 1308 1300
refl 1307
law 1310
subst 1309 73 129 609 1311
* 1 6
= 785 1313
= 784 1
spec 1242 39 1243
= 1 877
= 877 1
+ 70 0
s 1319
= 1320 73
add0 17
law 1322
refl 732
law 1324
subst 1321 731 17 1323 1325
addS 17 0
law 1327
subst 1318 732 72 1326 1328
refl 728
law 1330
subst 1317 728 72 1329 1331
subst 1315 728 622 1316 1332
refl 74
law 1334
subst 1314 72 622 1333 1335
subst 1225 1307 1226 1312 1336
subst 1225 1226 1126 1306 1337
refl 1222
law 1339
subst 1224 74 1126 1338 1340
+ 1 785
= 786 1342
= 783 1
* 86 622
= 1345 1
+ 555 797
= 1347 1
+ 86 797
= 1349 870
refl 1251
law 1351
subst 1350 78 789 1078 1352
= 1347 1082
spec 41 70 97
refl 1248
law 1356
subst 1354 1247 70 1355 1357
subst 1348 1251 1052 1353 1358
= 547 556
* 83 8
+ 91 354
= 1361 1362
all 1363
spec 62 70 97
spec 1364 39 1365
spec 1360 5 1366
subst 1346 1248 1052 1359 1367
subst 1346 1052 1045 1057 1368
= 783 93
refl 71
law 1371
subst 1370 6 534 745 1372
subst 1344 1234 1045 1369 1373
refl 75
law 1375
subst 1343 71 1045 1374 1376
subst 787 1222 1127 1341 1377
subst 787 1127 794 1221 1378
subst 787 794 81 1123 1379
mp 82 782 1380
intro 1381
gen 1382
gen 1383
gen 1384
gen 1385
gen 1386
gen 1387
intro 1388
* 76 5
= 1390 1
* 1 18
* 5 76
= 1393 1
+ 788 52
* 5 17
+ 789 1396
= 1397 1
+ 58 52
+ 78 1396
+ 78 1
= 1400 1401
spec 54 1 97
spec 53 5 1403
refl 1399
law 1405
subst 1402 52 47 1404 1406
+ 1 1396
= 1397 1408
spec 53 17 1403
refl 1395
law 1411
subst 1409 788 58 1410 1412
subst 1398 1399 65 1407 1413
* 5 154
+ 789 47
= 1415 1416
spec 62 1 97
spec 61 17 1418
spec 1417 5 1419
subst 1394 1395 65 1414 1420
* 76 1
* 1 76
= 1422 1423
spec 54 18 97
spec 1424 1 1425
subst 1391 1392 65 1421 1426
gen 1427
gen 1428
gen 1429
mp 69 1389 1430
intro 1431
+ 5 73
* 17 1433
* 17 73
+ 57 1435
= 1434 1436
imp 60 1437
all 1438
* 5 593
* 5 0
+ 47 1441
= 1440 1442
ind 60
* 17 595
= 1445 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 1449 1450
* 17 0
= 1 1452
mul0 5
law 1454
refl 1441
law 1456
subst 1453 1441 0 1455 1457
refl 1448
law 1459
subst 1451 0 1441 1458 1460
= 1 1449
add0 47
law 1463
subst 1462 1448 47 1464 1460
subst 1447 1448 1442 1461 1465
= 1445 58
refl 1440
law 1468
subst 1467 593 1 599 1469
subst 1446 47 1442 1466 1470
mp 1443 1444 1471
+ 17 6
* 70 1473
= 1474 1
* 17 9
s 18
* 70 1477
= 1478 1
+ 56 17
* 70 18
+ 1481 70
= 1482 1
+ 59 17
* 70 17
+ 1485 78
+ 1486 70
= 1487 1
+ 58 17
+ 57 1489
+ 78 70
+ 1485 1491
+ 1485 1
= 1492 1493
= 1 71
mulS 17 1
law 1496
refl 1435
law 1498
subst 1495 1435 1489 1497 1499
refl 1490
law 1501
subst 1494 1489 1435 1500 1502
+ 1486 1
+ 1485 1401
= 1504 1505
* 86 70
+ 1507 5
+ 1508 1
+ 1507 8
= 1509 1510
all 1511
spec 23 57 97
spec 1512 58 1513
spec 1506 17 1514
subst 1488 1490 1436 1503 1515
= 1482 1088
refl 1480
law 1518
subst 1517 56 59 97 1519
subst 1483 1484 1436 1516 1520
mulS 17 8
law 1522
subst 1479 1480 1436 1521 1523
= 1474 1023
addS 5 1
law 1526
refl 1434
law 1528
subst 1525 1433 9 1527 1529
subst 1475 1476 1436 1524 1530
intro 1531
gen 1532
mp 1439 1472 1533
gen 1534
gen 1535
mp 63 1432 1536
intro 1537
* 5 73
* 73 5
= 1539 1540
imp 53 1541
all 1542
* 1 0
= 1544 36
ind 53
= 1441 1
* 0 5
= 1 1548
spec 37 1 97
refl 36
law 1551
subst 1549 36 0 1550 1552
mul0 1
law 1554
subst 1547 0 36 1553 1555
mp 1545 1546 1556
* 17 6
= 1558 1
+ 47 5
+ 57 17
= 1561 1
+ 52 5
* 6 17
= 1 1564
spec 50 1 97
spec 49 5 1566
refl 1540
law 1568
subst 1565 1540 1563 1567 1569
= 1561 440
refl 1560
law 1572
subst 1571 47 52 97 1573
subst 1562 1563 1540 1570 1574
mulS 5 1
law 1576
subst 1559 1560 1540 1575 1577
intro 1578
gen 1579
mp 1543 1557 1580
gen 1581
mp 55 1538 1582
intro 1583
* 6 73
+ 1539 73
= 1585 1586
imp 49 1587
all 1588
* 73 0
+ 1544 0
= 1590 1591
ind 49
* 6 0
= 1594 1
= 0 1
+ 1441 0
= 1 1597
add0 1544
law 1599
refl 1591
law 1601
subst 1598 1591 1544 1600 1602
= 1 1441
refl 1544
law 1605
subst 1604 1544 0 1555 1606
subst 1596 1544 1591 1603 1607
mul0 73
law 1609
subst 1595 0 1591 1608 1610
mp 1592 1593 1611
* 72 6
= 1613 1
+ 46 6
* 72 5
+ 1616 72
= 1617 1
+ 48 6
+ 57 5
+ 1620 72
= 1621 1
+ 48 5
s 1623
+ 1620 17
s 1625
= 1626 1
+ 1560 1
s 1628
+ 1561 5
s 1630
= 1631 1
+ 1560 73
+ 1561 6
+ 1 6
= 1634 1635
= 1 1558
refl 1539
law 1638
subst 1637 1539 1560 1577 1639
refl 1633
law 1641
subst 1636 1560 1539 1640 1642
= 1 1634
addS 1560 1
law 1645
subst 1644 1633 1629 1646 1642
subst 1632 1633 1586 1643 1647
= 1626 73
+ 1620 1
+ 1450 5
= 1650 1651
+ 1485 5
+ 1653 1
+ 1493 5
= 1654 1655
all 1656
spec 29 47 97
spec 1657 1 1658
spec 1652 5 1659
refl 1624
law 1661
subst 1649 1623 1628 1660 1662
subst 1627 1629 1586 1648 1663
addS 48 5
law 1665
subst 1622 1624 1586 1664 1666
+ 1 72
= 1617 1668
refl 1615
law 1670
subst 1669 46 48 97 1671
subst 1618 1619 1586 1667 1672
mulS 6 1
law 1674
subst 1614 1615 1586 1673 1675
intro 1676
gen 1677
mp 1589 1612 1678
gen 1679
mp 51 1584 1680
intro 1681
* 39 73
= 1683 73
imp 44 1684
all 1685
* 39 0
= 1687 0
ind 44
mul0 39
law 1690
mp 1688 1689 1691
* 39 6
= 1693 1
+ 43 39
+ 675 39
= 1696 1
+ 43 0
s 1698
+ 675 0
s 1700
= 1701 1
s 43
s 675
= 1704 73
refl 1703
law 1706
subst 1705 43 1 97 1707
= 1701 73
add0 43
law 1710
refl 1699
law 1712
subst 1709 1698 43 1711 1713
subst 1702 1703 73 1708 1714
addS 43 0
law 1716
subst 1697 1699 73 1715 1717
mulS 39 1
law 1719
subst 1694 1695 73 1718 1720
intro 1721
gen 1722
mp 1686 1692 1723
mp 45 1682 1724
intro 1725
* 5 39
= 1727 1
+ 1544 1
+ 1441 5
= 1730 1
spec 3 1 97
= 1730 13
refl 1729
law 1734
subst 1733 1544 0 1555 1735
subst 1731 2 1 1732 1736
mulS 1 0
law 1738
subst 1728 1729 1 1737 1739
gen 1740
mp 42 1726 1741
intro 1742
* 0 73
= 1744 0
imp 37 1745
all 1746
* 0 0
= 1748 0
ind 37
mul0 0
law 1751
mp 1749 1750 1752
* 0 6
= 1754 1
+ 36 0
+ 1548 0
= 1757 1
add0 36
law 1759
subst 1758 36 0 97 1760
mulS 0 1
law 1762
subst 1755 1756 0 1761 1763
intro 1764
gen 1765
mp 1747 1753 1766
mp 38 1743 1767
intro 1768
+ 70 18
= 1770 1
+ 76 5
= 1772 1
+ 5 17
+ 1774 1
= 1085 1092
spec 250 17 251
spec 1776 1 1777
= 1772 13
spec 1242 5 1243
refl 19
law 1781
subst 1779 18 1774 1780 1782
subst 1773 1775 31 1778 1783
= 1 1772
+ 70 25
= 77 1786
spec 895 5 896
spec 1787 1 1788
subst 1785 19 20 1789 1782
subst 1771 19 31 1784 1790
gen 1791
gen 1792
gen 1793
mp 35 1769 1794
intro 1795
+ 17 13
+ 247 17
= 1 1798
spec 895 1 896
spec 249 5 1800
refl 26
law 1802
subst 1799 26 1797 1801 1803
= 1770 154
spec 725 1 726
refl 20
law 1807
subst 1805 8 13 1806 1808
subst 1771 1797 26 1804 1809
subst 1773 20 26 1810 1789
gen 1811
gen 1812
gen 1813
mp 30 1796 1814
intro 1815
+ 18 73
+ 17 1433
= 1817 1818
imp 21 1819
all 1820
+ 8 0
+ 5 593
= 1822 1823
ind 21
+ 18 0
= 1826 1
= 18 25
= 1 595
refl 593
law 1830
subst 1829 593 1 599 1831
refl 8
law 1833
subst 1828 1 593 1832 1834
add0 8
law 1836
subst 1827 8 1823 1835 1837
mp 1824 1825 1838
+ 76 6
= 1840 1
s 19
s 1772
= 1843 1
s 20
s 1770
= 1846 1
+ 17 9
+ 70 1477
= 1849 154
= 1 1473
refl 1433
law 1852
subst 1851 1433 9 1527 1853
refl 1848
law 1855
subst 1850 9 1433 1854 1856
= 1 1849
addS 17 8
law 1859
subst 1858 1848 1845 1860 1856
subst 1847 1848 1818 1857 1861
= 1843 73
refl 1842
law 1864
subst 1863 19 20 97 1865
subst 1844 1845 1818 1862 1866
addS 18 1
law 1868
subst 1841 1842 1818 1867 1869
intro 1870
gen 1871
mp 1821 1839 1872
gen 1873
gen 1874
mp 24 1816 1875
intro 1876
+ 73 5
= 1433 1878
imp 14 1879
all 1880
= 593 2
ind 14
= 595 1
+ 0 5
= 1 1885
refl 2
law 1887
subst 1886 2 1 1732 1888
subst 1884 1 2 1889 599
mp 1882 1883 1890
= 1473 1
= 1477 1
s 13
+ 6 17
= 1 1895
spec 11 1 97
spec 10 5 1897
refl 1878
law 1899
subst 1896 1878 1894 1898 1900
= 1477 73
refl 9
law 1903
subst 1902 8 13 97 1904
subst 1893 1894 1878 1901 1905
subst 1892 9 1878 1906 1527
intro 1907
gen 1908
mp 1881 1891 1909
gen 1910
mp 16 1877 1911
intro 1912
+ 6 73
s 1433
= 1914 1915
imp 10 1916
all 1917
+ 73 0
= 1919 594
ind 10
+ 6 0
= 1922 1
= 6 73
refl 73
law 1925
subst 1924 1 593 1832 1926
add0 73
law 1928
subst 1923 73 594 1927 1929
mp 1920 1921 1930
+ 72 6
= 1932 1
s 7
+ 72 5
s 1935
= 1936 1
s 9
s 1477
= 1939 73
refl 1938
law 1941
subst 1940 9 1433 1854 1942
= 1936 73
refl 1934
law 1945
subst 1944 7 9 97 1946
subst 1937 1938 1915 1943 1947
addS 6 1
law 1949
subst 1933 1934 1915 1948 1950
intro 1951
gen 1952
mp 1918 1931 1953
gen 1954
mp 12 1913 1955
intro 1956
+ 0 73
= 1958 73
imp 3 1959
all 1960
+ 0 0
= 1962 0
ind 3
add0 0
law 1965
mp 1963 1964 1966
+ 0 6
= 1968 1
s 2
s 1885
= 1971 73
refl 1970
law 1973
subst 1972 2 1 97 1974
addS 0 1
law 1976
subst 1969 1970 73 1975 1977
intro 1978
gen 1979
mp 1961 1967 1980
mp 4 1957 1981"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5))) = (Nat.succ ((((n0 + n1) + n4) + (n0 * n4)) + (n1 * n5)))) → ((((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5))) = (Nat.succ ((((n2 + n3) + n5) + (n2 * n4)) + (n3 * n5)))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5))) = (Nat.succ ((((n0 + n1) + n4) + (n0 * n4)) + (n1 * n5)))) ∧ (((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5))) = (Nat.succ ((((n2 + n3) + n5) + (n2 * n4)) + (n3 * n5))))))))))) :=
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
