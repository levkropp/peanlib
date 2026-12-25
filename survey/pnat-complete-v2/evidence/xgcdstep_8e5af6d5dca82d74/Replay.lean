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
s 0
v n2
* 1 2
v n1
+ 3 4
v n4
s 6
= 5 7
z
= 4 9
s 9
v n0
+ 11 12
= 13 0
bot
imp 14 15
all 16
imp 17 15
= 13 2
imp 18 19
+ 0 12
= 21 11
imp 22 15
all 23
imp 24 15
= 12 9
imp 25 26
imp 27 15
imp 20 28
imp 29 15
+ 12 11
= 2 31
imp 30 32
imp 10 33
imp 8 34
all 35
all 36
all 37
all 38
all 39"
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
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 96 8
= 20 0
+ 96 20
= 177 11
imp 176 178
imp 175 179
all 180
all 181
all 182
all 183
+ 54 0
= 147 185
all 186
* 1 20
+ 188 0
= 8 189
imp 88 190
all 191
all 192
all 193
v n6
v n5
+ 195 196
= 197 20
+ 111 96
= 199 8
* 195 0
+ 201 111
* 196 0
+ 203 96
+ 202 204
+ 70 8
= 205 206
imp 200 207
imp 198 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
= 10 20
imp 217 83
all 218
imp 219 83
imp 154 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
= 185 20
= 96 0
+ 0 54
+ 8 54
= 0 231
hyp
spec 18 0 233
spec 17 54 234
refl 230
law 236
subst 232 230 185 235 237
+ 54 8
= 0 239
refl 185
law 241
subst 240 185 20 233 242
subst 229 185 230 238 243
intro 244
= 20 1
imp 246 83
= 185 96
imp 248 83
all 249
imp 250 83
imp 251 228
= 97 54
imp 253 83
all 254
imp 255 83
imp 256 145
imp 257 83
imp 252 258
mp 252 233 233
intro 260
intro 261
mp 259 233 262
intro 263
dne 264
mp 251 265 233
intro 266
= 185 8
imp 268 83
all 269
imp 270 83
imp 271 271
= 10 54
imp 273 83
all 274
imp 275 83
imp 276 83
spec 226 0 233
spec 225 54 278
s 231
+ 280 0
= 281 231
imp 282 83
all 283
imp 284 83
spec 143 230 233
+ 54 9
+ 287 0
= 288 231
imp 289 83
all 290
imp 291 83
= 281 287
imp 293 83
all 294
imp 295 83
+ 20 54
s 297
+ 298 0
+ 54 130
= 299 300
imp 301 83
all 302
imp 303 83
+ 300 0
= 305 8
imp 306 83
all 307
imp 308 83
= 299 8
imp 310 83
all 311
imp 312 83
imp 309 313
imp 304 314
+ 96 54
s 316
+ 317 0
= 318 20
imp 319 83
all 320
imp 321 83
= 318 8
imp 323 83
all 324
imp 325 83
imp 92 326
imp 322 327
all 328
+ 54 147
s 230
spec 109 331 233
spec 329 330 332
spec 315 230 333
+ 331 1
= 335 330
spec 294 1 233
+ 280 1
= 338 0
s 54
+ 55 340
= 0 287
= 287 0
+ 51 54
+ 55 54
+ 344 345
+ 54 54
= 347 340
+ 1 54
= 349 54
= 346 341
imp 348 351
imp 350 352
= 347 8
+ 55 8
= 346 355
imp 354 356
imp 350 357
all 358
= 349 20
= 346 206
imp 354 361
imp 360 362
all 363
all 364
+ 54 96
= 366 8
+ 55 96
+ 344 368
= 369 206
imp 367 370
imp 360 371
all 372
all 373
all 374
+ 51 111
+ 376 368
= 377 206
imp 200 378
imp 360 379
all 380
all 381
all 382
all 383
+ 1 196
= 385 20
+ 376 204
= 387 206
imp 200 388
imp 386 389
all 390
all 391
all 392
all 393
all 394
spec 215 1 233
spec 395 54 396
spec 384 54 397
spec 375 54 398
spec 365 54 399
spec 359 340 400
spec 353 0 401
spec 6 54 233
mp 350 402 403
= 347 0
+ 54 1
s 406
= 407 147
spec 3 54 233
refl 407
law 410
subst 408 406 54 409 411
addS 54 1
law 413
subst 405 407 340 412 414
mp 348 404 415
= 147 345
= 54 344
* 1 8
+ 419 54
= 54 420
= 9 0
+ 420 0
= 287 423
imp 422 424
imp 421 425
= 54 8
= 130 0
= 300 11
imp 428 429
imp 427 430
all 431
+ 54 20
= 433 11
imp 176 434
imp 427 435
all 436
all 437
spec 183 54 233
spec 438 147 439
spec 432 344 440
spec 426 345 441
= 54 0
= 406 0
+ 51 1
+ 344 445
= 406 54
+ 1 1
= 448 1
= 446 344
imp 447 450
imp 449 451
= 406 8
+ 51 8
= 446 454
imp 453 455
imp 449 456
all 457
= 448 20
= 446 206
imp 453 460
imp 459 461
all 462
all 463
+ 51 96
+ 344 465
= 466 206
imp 367 467
imp 459 468
all 469
all 470
all 471
+ 376 465
= 473 206
imp 200 474
imp 459 475
all 476
all 477
all 478
all 479
spec 395 1 396
spec 480 54 481
spec 472 1 482
spec 464 1 483
spec 458 54 484
spec 452 0 485
spec 3 1 233
mp 449 486 487
mp 447 488 409
= 1 445
= 1 0
= 406 423
imp 491 492
imp 421 493
= 406 11
imp 491 495
imp 427 496
all 497
spec 438 1 439
spec 498 344 499
spec 494 445 500
= 54 54
+ 419 0
= 54 503
imp 443 504
spec 193 0 233
spec 192 54 506
spec 505 54 507
refl 54
law 509
mp 502 508 510
mp 418 501 511
= 1 1
= 1 503
imp 491 514
spec 192 1 506
spec 515 1 516
refl 1
law 518
mp 513 517 519
mp 490 512 520
subst 444 446 344 489 521
spec 186 1 233
subst 443 406 344 522 523
mp 418 442 524
= 239 0
+ 55 1
+ 344 527
= 528 345
imp 447 529
imp 350 530
= 528 355
imp 453 532
imp 350 533
all 534
= 528 206
imp 453 536
imp 360 537
all 538
all 539
spec 375 1 398
spec 540 54 541
spec 535 54 542
spec 531 0 543
mp 350 544 403
mp 447 545 409
= 0 527
= 239 423
imp 88 548
imp 421 549
spec 438 0 439
spec 437 344 551
spec 550 527 552
mp 418 553 511
* 54 8
+ 555 1
= 0 556
= 556 0
add0 0
law 559
= 556 2
spec 56 0 233
refl 527
law 563
subst 561 55 0 562 564
subst 558 2 0 560 565
subst 557 527 0 566 564
mp 547 554 567
subst 526 528 345 546 568
spec 186 0 233
subst 422 185 345 569 570
mp 417 525 571
subst 343 346 341 416 572
refl 330
law 574
subst 342 330 341 573 575
+ 341 445
+ 340 1
= 578 340
= 577 341
imp 579 580
imp 447 581
= 578 8
= 577 355
imp 583 584
imp 447 585
all 586
= 406 20
= 577 206
imp 583 589
imp 588 590
all 591
all 592
+ 340 96
= 594 8
+ 341 465
= 596 206
imp 595 597
imp 588 598
all 599
all 600
all 601
+ 55 111
+ 603 465
= 604 206
imp 200 605
imp 588 606
all 607
all 608
all 609
all 610
+ 54 196
= 612 20
+ 603 204
= 614 206
imp 200 615
imp 613 616
all 617
all 618
all 619
all 620
all 621
spec 215 54 233
spec 622 1 623
spec 611 340 624
spec 602 1 625
spec 593 54 626
spec 587 340 627
spec 582 0 628
mp 447 629 409
spec 3 340 233
mp 579 630 631
= 331 341
+ 555 340
= 280 634
+ 634 0
= 338 636
imp 491 637
imp 635 638
= 298 8
+ 298 1
= 641 11
imp 491 642
imp 640 643
all 644
= 317 8
+ 317 20
= 647 11
imp 176 648
imp 646 649
all 650
all 651
spec 183 331 233
spec 652 1 653
spec 645 341 654
spec 639 445 655
= 280 0
+ 54 230
+ 54 231
= 659 0
= 230 345
= 231 0
= 659 423
imp 662 663
imp 421 664
= 297 0
+ 54 297
= 667 11
imp 666 668
imp 427 669
all 670
spec 438 230 439
spec 671 344 672
spec 665 345 673
mp 418 674 511
+ 527 344
= 676 345
imp 350 677
imp 447 678
= 349 8
= 676 355
imp 680 681
imp 447 682
all 683
= 676 206
imp 680 685
imp 588 686
all 687
all 688
+ 1 96
= 690 8
+ 527 465
= 692 206
imp 691 693
imp 588 694
all 695
all 696
all 697
spec 611 1 624
spec 698 54 699
spec 689 54 700
spec 684 54 701
spec 679 0 702
mp 447 703 409
mp 350 704 403
= 8 556
+ 556 0
= 231 707
imp 443 708
imp 706 709
= 297 11
imp 443 711
imp 40 712
all 713
spec 183 0 233
spec 182 54 715
spec 714 527 716
spec 710 344 717
mp 547 718 567
mp 418 719 511
subst 662 676 345 705 720
mp 661 675 721
subst 660 346 341 416 722
spec 186 230 233
subst 657 658 341 723 724
mp 633 656 725
mp 490 726 520
subst 339 577 341 632 727
subst 339 341 330 576 728
mp 336 337 729
intro 730
mp 296 334 731
imp 228 83
all 733
imp 734 83
= 305 21
imp 736 83
all 737
imp 738 83
imp 166 739
imp 735 740
+ 433 0
= 742 119
imp 743 83
all 744
imp 745 83
imp 92 746
imp 251 747
all 748
all 749
spec 128 54 233
spec 750 0 751
spec 749 147 752
spec 741 54 753
mp 271 754 233
mp 276 755 233
mp 292 732 756
mp 285 286 757
intro 758
mp 277 279 759
intro 760
gen 761
spec 272 20 762
mp 251 763 233
mp 251 267 764
intro 765
= 97 1
imp 767 83
all 768
imp 769 83
imp 770 83
= 112 8
imp 772 83
all 773
imp 774 83
imp 775 83
= 10 111
imp 777 83
all 778
imp 779 83
imp 776 780
spec 222 20 233
spec 781 1 782
= 11 1
imp 784 83
all 785
imp 786 83
imp 787 145
spec 173 0 233
spec 172 1 789
imp 271 83
imp 791 787
spec 226 1 233
spec 792 0 793
+ 1 8
s 795
+ 796 0
= 797 795
imp 798 83
all 799
imp 800 83
spec 143 5 233
+ 231 0
= 803 795
imp 804 83
all 805
imp 806 83
= 797 231
imp 808 83
all 809
imp 810 83
+ 1 20
s 812
+ 813 0
= 814 297
imp 815 83
all 816
imp 817 83
+ 297 0
= 819 8
imp 820 83
all 821
imp 822 83
= 814 8
imp 824 83
all 825
imp 826 83
imp 823 827
imp 818 828
s 690
+ 830 0
= 831 20
imp 832 83
all 833
imp 834 83
= 831 8
imp 836 83
all 837
imp 838 83
imp 92 839
imp 835 840
all 841
s 5
spec 109 843 233
spec 842 230 844
spec 829 5 845
+ 843 1
= 847 230
spec 809 1 233
+ 796 1
= 850 0
mp 418 719 524
subst 662 676 345 705 852
subst 232 230 345 853 237
+ 345 445
= 855 345
imp 447 856
imp 447 857
= 855 355
imp 453 859
imp 447 860
all 861
= 855 206
imp 453 863
imp 588 864
all 865
all 866
+ 345 465
= 868 206
imp 367 869
imp 588 870
all 871
all 872
all 873
spec 611 54 624
spec 874 1 875
spec 867 54 876
spec 862 54 877
spec 858 0 878
mp 447 879 409
mp 447 880 409
= 843 345
+ 555 54
= 796 883
+ 883 0
= 850 885
imp 491 886
imp 884 887
= 813 8
+ 813 1
= 890 11
imp 491 891
imp 889 892
all 893
= 830 8
+ 830 20
= 896 11
imp 176 897
imp 895 898
all 899
all 900
spec 183 843 233
spec 901 1 902
spec 894 345 903
spec 888 445 904
= 796 0
+ 54 5
+ 54 795
= 908 0
= 5 527
= 795 0
= 908 423
imp 911 912
imp 421 913
= 812 0
+ 54 812
= 916 11
imp 915 917
imp 427 918
all 919
spec 438 5 439
spec 920 344 921
spec 914 527 922
mp 418 923 511
+ 445 527
= 925 527
imp 449 926
imp 350 927
= 448 8
= 925 355
imp 929 930
imp 350 931
all 932
= 925 206
imp 929 934
imp 360 935
all 936
all 937
+ 445 368
= 939 206
imp 691 940
imp 360 941
all 942
all 943
all 944
spec 384 1 397
spec 945 1 946
spec 938 54 947
spec 933 1 948
spec 928 0 949
mp 350 950 403
mp 449 951 487
+ 419 1
= 1 953
+ 953 0
= 795 955
imp 88 956
imp 954 957
= 1 8
= 812 11
imp 176 960
imp 959 961
all 962
all 963
spec 183 1 233
spec 964 0 965
spec 963 445 966
spec 958 527 967
mp 490 968 520
mp 547 969 567
subst 911 925 527 952 970
mp 910 924 971
subst 909 528 345 546 972
spec 186 5 233
subst 906 907 345 973 974
mp 882 905 975
mp 490 976 520
subst 851 855 345 881 977
subst 851 345 230 854 978
mp 848 849 979
intro 980
mp 811 846 981
= 28 1
imp 983 83
all 984
imp 985 83
= 819 795
imp 987 83
all 988
imp 989 83
imp 271 990
imp 986 991
+ 177 0
= 993 795
imp 994 83
all 995
imp 996 83
imp 92 997
imp 770 998
all 999
spec 128 0 233
spec 127 1 1001
spec 1000 54 1002
spec 992 0 1003
mp 787 1004 233
mp 271 1005 233
mp 807 982 1006
mp 801 802 1007
intro 1008
mp 791 794 1009
mp 787 790 1010
= 10 1
imp 1012 83
all 1013
imp 1014 83
imp 1015 83
spec 225 1 278
= 185 1
imp 1018 83
all 1019
imp 1020 83
spec 143 1 233
= 185 9
imp 1023 83
all 1024
imp 1025 83
= 185 130
imp 1027 83
all 1028
imp 1029 83
imp 166 271
imp 1030 1031
imp 92 271
imp 735 1033
all 1034
spec 109 54 233
spec 1035 147 1036
spec 1032 1 1037
= 185 147
spec 1024 0 233
= 0 9
refl 147
law 1042
subst 1041 147 345 571 1043
mp 418 553 524
mp 547 1045 567
subst 526 528 345 546 1046
subst 526 345 147 1044 1047
mp 1039 1040 1048
intro 1049
mp 1026 1038 1050
mp 1015 1051 233
mp 1021 1022 1052
intro 1053
mp 1016 1017 1054
mp 86 1011 1055
intro 1056
gen 1057
spec 788 20 1058
mp 770 1059 233
mp 246 233 1060
intro 1061
mp 771 783 1062
mp 251 766 1063
intro 1064
s 96
* 1066 20
* 1066 1
= 1067 1068
= 1068 1
= 8 1
+ 1067 8
s 111
= 1072 1073
s 196
= 45 1075
* 1073 1
= 0 1077
= 1077 1
imp 1079 83
imp 1078 1080
imp 246 1081
imp 1076 1082
s 195
= 16 1084
* 1075 1
= 0 1086
= 1086 1
imp 1088 83
imp 1087 1089
imp 1071 1090
imp 1085 1091
all 1092
= 16 130
* 1084 1
= 0 1095
= 1095 1
imp 1097 83
imp 1096 1098
imp 1071 1099
imp 1094 1100
all 1101
all 1102
= 0 96
= 96 1
imp 1105 83
imp 1104 1106
imp 1071 1107
imp 1094 1108
all 1109
all 1110
all 1111
+ 8 20
+ 1113 1
+ 1114 111
+ 1115 1
s 1116
+ 1117 0
= 1118 1116
imp 1119 83
all 1120
imp 1121 83
+ 16 1
+ 1123 96
+ 1124 1
spec 143 1125 233
+ 1066 20
+ 1127 8
+ 1128 111
+ 1129 0
= 1130 1116
imp 1131 83
all 1132
imp 1133 83
= 1118 1129
imp 1135 83
all 1136
imp 1137 83
+ 20 96
+ 1139 1
+ 1140 196
+ 1141 1
s 1142
+ 1143 0
+ 1073 96
+ 1145 20
+ 1146 196
= 1144 1147
imp 1148 83
all 1149
imp 1150 83
+ 1147 0
= 1152 8
imp 1153 83
all 1154
imp 1155 83
= 1144 8
imp 1157 83
all 1158
imp 1159 83
imp 1156 1160
imp 1151 1161
+ 96 111
+ 1163 1
+ 1164 195
+ 1165 1
s 1166
+ 1167 0
= 1168 20
imp 1169 83
all 1170
imp 1171 83
= 1168 8
imp 1173 83
all 1174
imp 1175 83
imp 92 1176
imp 1172 1177
all 1178
+ 130 8
+ 1180 0
+ 1181 96
s 1125
spec 109 1183 233
spec 1179 1182 1184
spec 1162 1125 1185
+ 1183 20
= 1187 1182
spec 1136 20 233
+ 1117 96
= 1190 0
* 54 20
* 54 96
+ 1193 54
+ 1192 1194
+ 555 1195
+ 55 1196
= 0 1129
= 1129 0
* 1 96
+ 1200 54
+ 1192 1201
+ 555 1202
+ 55 1203
+ 1193 1
+ 188 1205
+ 419 1206
+ 51 1207
+ 1204 1208
+ 1203 1207
= 1210 1196
* 1 111
+ 1212 54
+ 1193 1213
+ 1192 1214
* 54 111
+ 1216 1
+ 1200 1217
+ 188 1218
+ 1215 1219
+ 1216 54
+ 1193 1221
+ 1192 1222
= 1220 1223
+ 55 1215
+ 51 1219
+ 1225 1226
+ 55 1223
= 1227 1228
imp 1224 1229
imp 447 1230
* 1 196
+ 1232 54
+ 1216 1233
+ 1193 1234
* 54 196
+ 1236 1
+ 1212 1237
+ 1200 1238
+ 1235 1239
= 1240 8
+ 55 1235
+ 51 1239
+ 1242 1243
= 1244 355
imp 1241 1245
imp 447 1246
all 1247
* 1 195
+ 1249 54
+ 1236 1250
+ 1216 1251
* 54 195
+ 1253 1
+ 1232 1254
+ 1212 1255
+ 1252 1256
= 1257 8
+ 55 1252
+ 51 1256
+ 1259 1260
= 1261 206
imp 1258 1262
imp 588 1263
all 1264
all 1265
v n7
* 1 1267
+ 1268 54
+ 1253 1269
+ 1236 1270
+ 1271 96
= 1272 8
+ 55 1271
+ 1274 465
= 1275 206
imp 1273 1276
imp 588 1277
all 1278
all 1279
all 1280
spec 611 1203 624
spec 1281 1207 1282
spec 1266 54 1283
spec 1248 1196 1284
spec 1231 0 1285
mp 447 1286 409
+ 1202 1206
= 1288 1195
+ 1214 1218
= 1290 1222
+ 55 1214
+ 51 1218
+ 1292 1293
+ 55 1222
= 1294 1295
imp 1291 1296
imp 447 1297
+ 1234 1238
= 1299 8
+ 55 1234
+ 51 1238
+ 1301 1302
= 1303 355
imp 1300 1304
imp 447 1305
all 1306
+ 1251 1255
= 1308 8
+ 55 1251
+ 51 1255
+ 1310 1311
= 1312 206
imp 1309 1313
imp 588 1314
all 1315
all 1316
+ 1270 96
= 1318 8
+ 55 1270
+ 1320 465
= 1321 206
imp 1319 1322
imp 588 1323
all 1324
all 1325
all 1326
spec 611 1202 624
spec 1327 1206 1328
spec 1317 54 1329
spec 1307 1195 1330
spec 1298 8 1331
mp 447 1332 409
+ 1201 1205
= 1334 1194
+ 1213 1217
= 1336 1221
+ 55 1213
+ 51 1217
+ 1338 1339
+ 55 1221
= 1340 1341
imp 1337 1342
imp 447 1343
+ 1233 1237
= 1345 8
+ 55 1233
+ 51 1237
+ 1347 1348
= 1349 355
imp 1346 1350
imp 447 1351
all 1352
+ 1250 1254
= 1354 8
+ 55 1250
+ 51 1254
+ 1356 1357
= 1358 206
imp 1355 1359
imp 588 1360
all 1361
all 1362
+ 1269 96
= 1364 8
+ 55 1269
+ 1366 465
= 1367 206
imp 1365 1368
imp 588 1369
all 1370
all 1371
all 1372
spec 611 1201 624
spec 1373 1205 1374
spec 1363 54 1375
spec 1353 1194 1376
spec 1344 20 1377
mp 447 1378 409
spec 531 96 543
mp 350 1380 403
mp 447 1381 409
mp 1335 1379 1382
mp 1289 1333 1383
mp 1211 1287 1384
= 96 1208
= 1181 1204
+ 555 1215
= 1128 1388
= 111 0
+ 1388 0
= 1129 1391
imp 1390 1392
imp 1389 1393
= 1146 8
= 196 0
= 1147 11
imp 1396 1397
imp 1395 1398
all 1399
+ 1075 111
+ 1401 96
= 1402 8
+ 1402 20
= 1404 11
imp 176 1405
imp 1403 1406
all 1407
all 1408
spec 183 1181 233
spec 1409 96 1410
spec 1400 1204 1411
spec 1394 1208 1412
= 1128 0
+ 51 1203
+ 1200 1
+ 188 1416
+ 419 1417
+ 55 1418
+ 1415 1419
+ 1203 1418
= 1421 1203
+ 1212 1
+ 1200 1423
+ 188 1424
+ 1215 1425
= 1426 1215
+ 51 1215
+ 55 1425
+ 1428 1429
= 1430 1225
imp 1427 1431
imp 350 1432
+ 1232 1
+ 1212 1434
+ 1200 1435
+ 1235 1436
= 1437 8
+ 51 1235
+ 55 1436
+ 1439 1440
= 1441 355
imp 1438 1442
imp 350 1443
all 1444
+ 1249 1
+ 1232 1446
+ 1212 1447
+ 1252 1448
= 1449 8
+ 51 1252
+ 55 1448
+ 1451 1452
= 1453 206
imp 1450 1454
imp 360 1455
all 1456
all 1457
+ 51 1271
+ 1459 368
= 1460 206
imp 1273 1461
imp 360 1462
all 1463
all 1464
all 1465
spec 384 1203 397
spec 1466 1418 1467
spec 1458 54 1468
spec 1445 1203 1469
spec 1433 0 1470
mp 350 1471 403
+ 1202 1417
= 1473 1202
+ 1214 1424
= 1475 1214
+ 51 1424
+ 1292 1477
= 1478 1292
imp 1476 1479
imp 447 1480
+ 1234 1435
= 1482 8
+ 51 1435
+ 1301 1484
= 1485 355
imp 1483 1486
imp 447 1487
all 1488
+ 1251 1447
= 1490 8
+ 51 1447
+ 1310 1492
= 1493 206
imp 1491 1494
imp 588 1495
all 1496
all 1497
spec 1327 1417 1328
spec 1498 54 1499
spec 1489 1202 1500
spec 1481 8 1501
mp 447 1502 409
+ 1201 1416
= 1504 1201
+ 1213 1423
= 1506 1213
+ 51 1423
+ 1338 1508
= 1509 1338
imp 1507 1510
imp 447 1511
+ 1233 1434
= 1513 8
+ 51 1434
+ 1347 1515
= 1516 355
imp 1514 1517
imp 447 1518
all 1519
+ 1250 1446
= 1521 8
+ 51 1446
+ 1356 1523
= 1524 206
imp 1522 1525
imp 588 1526
all 1527
all 1528
spec 1373 1416 1374
spec 1529 54 1530
spec 1520 1201 1531
spec 1512 20 1532
mp 447 1533 409
spec 452 96 485
mp 449 1535 487
mp 447 1536 409
mp 1505 1534 1537
mp 1474 1503 1538
mp 1422 1472 1539
= 0 1419
= 1180 1415
+ 419 1215
= 1127 1543
+ 1543 0
= 1128 1545
imp 88 1546
imp 1544 1547
= 1145 8
= 1146 11
imp 176 1550
imp 1549 1551
all 1552
= 1401 8
+ 1401 20
= 1555 11
imp 176 1556
imp 1554 1557
all 1558
all 1559
spec 183 1180 233
spec 1560 0 1561
spec 1553 1415 1562
spec 1548 1419 1563
= 1127 0
+ 419 1202
+ 51 1566
+ 555 1417
+ 51 1568
+ 1567 1569
+ 1566 1568
= 1571 1203
+ 188 1214
+ 1192 1424
+ 1573 1574
= 1575 1215
+ 51 1573
+ 51 1574
+ 1577 1578
= 1579 1428
imp 1576 1580
imp 449 1581
+ 1200 1234
+ 1193 1435
+ 1583 1584
= 1585 8
+ 51 1583
+ 51 1584
+ 1587 1588
= 1589 454
imp 1586 1590
imp 449 1591
all 1592
+ 1212 1251
+ 1216 1447
+ 1594 1595
= 1596 8
+ 51 1594
+ 51 1595
+ 1598 1599
= 1600 206
imp 1597 1601
imp 459 1602
all 1603
all 1604
+ 1232 1270
+ 1606 96
= 1607 8
+ 51 1606
+ 1609 465
= 1610 206
imp 1608 1611
imp 459 1612
all 1613
all 1614
all 1615
spec 480 1566 481
spec 1616 1568 1617
spec 1605 1 1618
spec 1593 1203 1619
spec 1582 0 1620
mp 449 1621 487
+ 51 1214
+ 55 1424
+ 1623 1624
= 1625 1292
imp 1476 1626
imp 350 1627
+ 51 1234
+ 55 1435
+ 1629 1630
= 1631 355
imp 1483 1632
imp 350 1633
all 1634
+ 51 1251
+ 55 1447
+ 1636 1637
= 1638 206
imp 1491 1639
imp 360 1640
all 1641
all 1642
+ 51 1270
+ 1644 368
= 1645 206
imp 1319 1646
imp 360 1647
all 1648
all 1649
all 1650
spec 384 1202 397
spec 1651 1417 1652
spec 1643 54 1653
spec 1635 1202 1654
spec 1628 8 1655
mp 350 1656 403
mp 1474 1657 1538
mp 1572 1622 1658
= 8 1569
= 130 1567
+ 419 1573
= 1066 1662
+ 1662 0
= 1127 1664
imp 176 1665
imp 1663 1666
= 1073 8
= 1145 11
imp 229 1669
imp 1668 1670
all 1671
= 1075 8
+ 1075 20
= 1674 11
imp 176 1675
imp 1673 1676
all 1677
all 1678
spec 183 130 233
spec 1679 8 1680
spec 1672 1567 1681
spec 1667 1569 1682
= 1066 0
= 366 0
+ 188 1201
+ 419 1686
+ 51 1687
+ 1192 1416
+ 419 1689
+ 51 1690
+ 1688 1691
+ 1687 1690
= 1693 1566
+ 1200 1213
+ 188 1695
+ 1193 1423
+ 188 1697
+ 1696 1698
= 1699 1573
+ 51 1696
+ 51 1698
+ 1701 1702
= 1703 1577
imp 1700 1704
imp 449 1705
+ 1212 1233
+ 1200 1707
+ 1216 1434
+ 1200 1709
+ 1708 1710
= 1711 8
+ 51 1708
+ 51 1710
+ 1713 1714
= 1715 454
imp 1712 1716
imp 449 1717
all 1718
+ 1232 1250
+ 1212 1720
+ 1236 1446
+ 1212 1722
+ 1721 1723
= 1724 8
+ 51 1721
+ 51 1723
+ 1726 1727
= 1728 206
imp 1725 1729
imp 459 1730
all 1731
all 1732
+ 1249 1269
+ 1232 1734
+ 1735 96
= 1736 8
+ 51 1735
+ 1738 465
= 1739 206
imp 1737 1740
imp 459 1741
all 1742
all 1743
all 1744
spec 480 1687 481
spec 1745 1690 1746
spec 1733 1 1747
spec 1719 1566 1748
spec 1706 0 1749
mp 449 1750 487
+ 1686 1689
= 1752 1202
+ 1695 1697
= 1754 1214
+ 51 1695
+ 51 1697
+ 1756 1757
= 1758 1623
imp 1755 1759
imp 449 1760
+ 1707 1709
= 1762 8
+ 51 1707
+ 51 1709
+ 1764 1765
= 1766 454
imp 1763 1767
imp 449 1768
all 1769
+ 1720 1722
= 1771 8
+ 51 1720
+ 51 1722
+ 1773 1774
= 1775 206
imp 1772 1776
imp 459 1777
all 1778
all 1779
+ 1734 96
= 1781 8
+ 51 1734
+ 1783 465
= 1784 206
imp 1782 1785
imp 459 1786
all 1787
all 1788
all 1789
spec 480 1686 481
spec 1790 1689 1791
spec 1780 1 1792
spec 1770 1202 1793
spec 1761 8 1794
mp 449 1795 487
+ 51 1213
+ 55 1423
+ 1797 1798
= 1799 1338
imp 1507 1800
imp 350 1801
+ 51 1233
+ 55 1434
+ 1803 1804
= 1805 355
imp 1514 1806
imp 350 1807
all 1808
+ 51 1250
+ 55 1446
+ 1810 1811
= 1812 206
imp 1522 1813
imp 360 1814
all 1815
all 1816
+ 51 1269
+ 1818 368
= 1819 206
imp 1365 1820
imp 360 1821
all 1822
all 1823
all 1824
spec 384 1201 397
spec 1825 1416 1826
spec 1817 54 1827
spec 1809 1201 1828
spec 1802 20 1829
mp 350 1830 403
mp 1505 1831 1537
mp 1753 1796 1832
mp 1694 1751 1833
= 20 1691
= 54 1688
+ 419 1696
= 54 1837
+ 1837 0
= 366 1839
imp 229 1840
imp 1838 1841
+ 54 111
= 1843 11
imp 1390 1844
imp 427 1845
all 1846
spec 438 20 439
spec 1847 1688 1848
spec 1842 1691 1849
= 54 1687
spec 505 1687 507
= 54 1686
= 54 189
imp 443 1854
+ 1200 0
= 8 1856
imp 88 1857
all 1858
spec 193 8 233
spec 1859 54 1860
spec 1855 1686 1861
= 54 1201
= 54 1856
imp 443 1864
+ 1212 0
= 8 1866
imp 88 1867
all 1868
spec 193 20 233
spec 1869 54 1870
spec 1865 1201 1871
= 54 1866
imp 443 1873
+ 1232 0
= 8 1875
imp 88 1876
all 1877
spec 193 96 233
spec 1878 54 1879
spec 1874 54 1880
mp 502 1881 510
mp 1863 1872 1882
mp 1853 1862 1883
mp 1851 1852 1884
mp 1836 1850 1885
+ 419 1698
= 0 1887
= 1887 0
spec 6 20 233
+ 1 1690
+ 1 1698
= 1892 5
= 1698 0
+ 1 1689
+ 1 1697
= 1896 5
= 1697 0
+ 20 1
add0 20
law 1900
+ 20 1416
+ 96 1423
= 1903 97
= 1423 0
add0 1
law 1906
= 1423 2
spec 52 96 233
refl 1416
law 1910
subst 1908 1200 1 1909 1911
subst 1905 448 1 1907 1912
refl 1902
law 1914
subst 1904 1416 1 1913 1915
+ 0 1423
= 1697 1917
spec 56 20 233
refl 1689
law 1920
subst 1918 1192 20 1919 1921
subst 1898 1902 1899 1916 1922
subst 1898 1899 20 1901 1923
refl 1895
law 1925
subst 1897 1689 20 1924 1926
+ 0 1697
= 1698 1928
spec 52 8 233
refl 1690
law 1931
subst 1929 419 1 1930 1932
subst 1894 1895 812 1927 1933
subst 1894 812 20 1890 1934
refl 1891
law 1936
subst 1893 1690 20 1935 1937
+ 0 1698
= 1887 1939
spec 52 0 233
refl 1691
law 1942
subst 1940 51 1 1941 1943
subst 1889 1891 812 1938 1944
subst 1889 812 20 1890 1945
subst 1888 1691 20 1946 1943
mp 1835 1886 1947
subst 1685 1692 1567 1834 1948
spec 186 20 233
subst 1684 433 1567 1949 1950
mp 1661 1683 1951
+ 419 1574
= 0 1953
= 1953 0
spec 6 8 233
+ 1 1568
+ 1 1574
= 1958 5
= 1574 0
+ 8 1
add0 8
law 1962
+ 8 1417
+ 20 1424
= 1965 28
= 1424 0
+ 1 1416
+ 1 1423
= 1969 5
refl 1968
law 1971
subst 1970 1416 1 1913 1972
= 1424 1917
spec 52 20 233
refl 1417
law 1976
subst 1974 188 1 1975 1977
subst 1967 1968 448 1973 1978
subst 1967 448 1 1907 1979
refl 1964
law 1981
subst 1966 1417 1 1980 1982
+ 0 1424
= 1574 1984
spec 56 8 233
refl 1568
law 1987
subst 1985 555 8 1986 1988
subst 1960 1964 1961 1983 1989
subst 1960 1961 8 1963 1990
refl 1957
law 1992
subst 1959 1568 8 1991 1993
+ 0 1574
= 1953 1995
refl 1569
law 1997
subst 1996 51 1 1941 1998
subst 1955 1957 795 1994 1999
subst 1955 795 8 1956 2000
subst 1954 1569 8 2001 1998
mp 1660 1952 2002
subst 1565 1570 1415 1659 2003
mp 1542 1564 2004
+ 555 1425
= 0 2006
= 2006 0
+ 0 1418
+ 8 1425
= 2010 11
= 1425 0
+ 1 1417
+ 1 1424
= 2014 5
refl 2013
law 2016
subst 2015 1417 1 1980 2017
= 1425 1984
refl 1418
law 2020
subst 2019 419 1 1930 2021
subst 2012 2013 448 2018 2022
subst 2012 448 1 1907 2023
refl 2009
law 2025
subst 2011 1418 1 2024 2026
+ 0 1425
= 2006 2028
refl 1419
law 2030
subst 2029 55 0 562 2031
subst 2008 2009 2 2027 2032
subst 2008 2 0 560 2033
subst 2007 1419 0 2034 2031
mp 1541 2005 2035
subst 1414 1420 1204 1540 2036
mp 1387 1413 2037
+ 419 1219
= 0 2039
= 2039 0
spec 6 96 233
+ 1 1207
+ 1 1219
= 2044 5
= 1219 0
+ 1 1206
+ 1 1218
= 2048 5
= 1218 0
+ 1 1205
+ 1 1217
= 2052 5
= 1217 0
+ 96 1
add0 96
law 2056
= 1217 2
spec 56 96 233
refl 1205
law 2060
subst 2058 1193 96 2059 2061
subst 2054 2055 96 2057 2062
refl 2051
law 2064
subst 2053 1205 96 2063 2065
+ 0 1217
= 1218 2067
refl 1206
law 2069
subst 2068 188 1 1975 2070
subst 2050 2051 690 2066 2071
subst 2050 690 96 2042 2072
refl 2047
law 2074
subst 2049 1206 96 2073 2075
+ 0 1218
= 1219 2077
refl 1207
law 2079
subst 2078 419 1 1930 2080
subst 2046 2047 690 2076 2081
subst 2046 690 96 2042 2082
refl 2043
law 2084
subst 2045 1207 96 2083 2085
+ 0 1219
= 2039 2087
refl 1208
law 2089
subst 2088 51 1 1941 2090
subst 2041 2043 690 2086 2091
subst 2041 690 96 2042 2092
subst 2040 1208 96 2093 2090
mp 1386 2038 2094
subst 1199 1209 1197 1385 2095
refl 1182
law 2097
subst 1198 1182 1197 2096 2098
+ 188 1194
+ 555 2100
+ 55 2101
+ 2102 1691
+ 2101 1690
= 2104 1196
+ 1200 1221
+ 1192 2106
+ 2107 1698
= 2108 1223
+ 55 2107
+ 2110 1702
= 2111 1228
imp 2109 2112
imp 447 2113
+ 1236 54
+ 1212 2115
+ 1193 2116
+ 2117 1710
= 2118 8
+ 55 2117
+ 2120 1714
= 2121 355
imp 2119 2122
imp 447 2123
all 2124
+ 1253 54
+ 1232 2126
+ 1216 2127
+ 2128 1723
= 2129 8
+ 55 2128
+ 2131 1727
= 2132 206
imp 2130 2133
imp 588 2134
all 2135
all 2136
* 54 1267
+ 2138 54
+ 1249 2139
+ 1236 2140
+ 2141 96
= 2142 8
+ 55 2141
+ 2144 465
= 2145 206
imp 2143 2146
imp 588 2147
all 2148
all 2149
all 2150
spec 611 2101 624
spec 2151 1690 2152
spec 2137 54 2153
spec 2125 1196 2154
spec 2114 0 2155
mp 447 2156 409
+ 2100 1689
= 2158 1195
+ 2106 1697
= 2160 1222
+ 55 2106
+ 2162 1757
= 2163 1295
imp 2161 2164
imp 447 2165
+ 2116 1709
= 2167 8
+ 55 2116
+ 2169 1765
= 2170 355
imp 2168 2171
imp 447 2172
all 2173
+ 2127 1722
= 2175 8
+ 55 2127
+ 2177 1774
= 2178 206
imp 2176 2179
imp 588 2180
all 2181
all 2182
+ 2140 96
= 2184 8
+ 55 2140
+ 2186 465
= 2187 206
imp 2185 2188
imp 588 2189
all 2190
all 2191
all 2192
spec 611 2100 624
spec 2193 1689 2194
spec 2183 54 2195
spec 2174 1195 2196
spec 2166 8 2197
mp 447 2198 409
+ 1194 1416
= 2200 1194
+ 1221 1423
= 2202 1221
+ 51 1221
+ 2204 1798
= 2205 1341
imp 2203 2206
imp 350 2207
+ 2115 1434
= 2209 8
+ 51 2115
+ 2211 1804
= 2212 355
imp 2210 2213
imp 350 2214
all 2215
+ 2126 1446
= 2217 8
+ 51 2126
+ 2219 1811
= 2220 206
imp 2218 2221
imp 360 2222
all 2223
all 2224
+ 2139 96
= 2226 8
+ 51 2139
+ 2228 368
= 2229 206
imp 2227 2230
imp 360 2231
all 2232
all 2233
all 2234
spec 384 1194 397
spec 2235 1416 2236
spec 2225 54 2237
spec 2216 1194 2238
spec 2208 20 2239
mp 350 2240 403
spec 858 96 878
mp 447 2242 409
mp 447 2243 409
mp 2201 2241 2244
mp 2159 2199 2245
mp 2105 2157 2246
= 1183 2102
+ 555 2107
= 1117 2249
+ 2249 0
= 1190 2251
imp 229 2252
imp 2250 2253
= 1143 8
+ 1143 111
= 2256 11
imp 1390 2257
imp 2255 2258
all 2259
= 1167 8
+ 1167 20
= 2262 11
imp 176 2263
imp 2261 2264
all 2265
all 2266
spec 183 1183 233
spec 2267 20 2268
spec 2260 2102 2269
spec 2254 1691 2270
= 1117 0
+ 54 1125
+ 54 1116
= 2274 0
+ 555 1206
+ 55 2276
+ 1688 2277
+ 1687 2276
= 2279 2101
+ 1192 1218
+ 1696 2281
= 2282 2107
+ 55 2281
+ 1701 2284
= 2285 2110
imp 2283 2286
imp 350 2287
+ 1193 1238
+ 1708 2289
= 2290 8
+ 55 2289
+ 1713 2292
= 2293 355
imp 2291 2294
imp 350 2295
all 2296
+ 1216 1255
+ 1721 2298
= 2299 8
+ 55 2298
+ 1726 2301
= 2302 206
imp 2300 2303
imp 360 2304
all 2305
all 2306
+ 1738 368
= 2308 206
imp 1737 2309
imp 360 2310
all 2311
all 2312
all 2313
spec 384 1687 397
spec 2314 2276 2315
spec 2307 54 2316
spec 2297 2101 2317
spec 2288 0 2318
mp 350 2319 403
+ 1686 1206
= 2321 2100
+ 1695 1218
= 2323 2106
+ 55 1218
+ 1756 2325
= 2326 2162
imp 2324 2327
imp 350 2328
+ 1707 1238
= 2330 8
+ 55 1238
+ 1764 2332
= 2333 355
imp 2331 2334
imp 350 2335
all 2336
+ 1720 1255
= 2338 8
+ 55 1255
+ 1773 2340
= 2341 206
imp 2339 2342
imp 360 2343
all 2344
all 2345
+ 1783 368
= 2347 206
imp 1782 2348
imp 360 2349
all 2350
all 2351
all 2352
spec 384 1686 397
spec 2353 1206 2354
spec 2346 54 2355
spec 2337 2100 2356
spec 2329 8 2357
mp 350 2358 403
+ 1797 1339
= 2360 2204
imp 1337 2361
imp 449 2362
+ 1803 1348
= 2364 454
imp 1346 2365
imp 449 2366
all 2367
+ 1810 1357
= 2369 206
imp 1355 2370
imp 459 2371
all 2372
all 2373
+ 1818 465
= 2375 206
imp 1365 2376
imp 459 2377
all 2378
all 2379
all 2380
spec 480 1201 481
spec 2381 1205 2382
spec 2374 1 2383
spec 2368 1194 2384
spec 2363 20 2385
mp 449 2386 487
mp 1335 2387 1382
mp 2322 2359 2388
mp 2280 2320 2389
= 1125 2277
= 1116 0
= 2274 1839
imp 2392 2393
imp 1838 2394
= 1142 0
+ 54 1142
= 2397 11
imp 2396 2398
imp 427 2399
all 2400
spec 438 1125 439
spec 2401 1688 2402
spec 2395 2277 2403
mp 1836 2404 1885
+ 51 1418
+ 2277 2406
+ 2276 1418
= 2408 2276
+ 2281 1425
= 2410 2281
+ 51 1425
+ 2284 2412
= 2413 2284
imp 2411 2414
imp 447 2415
+ 2289 1436
= 2417 8
+ 51 1436
+ 2292 2419
= 2420 355
imp 2418 2421
imp 447 2422
all 2423
+ 2298 1448
= 2425 8
+ 51 1448
+ 2301 2427
= 2428 206
imp 2426 2429
imp 588 2430
all 2431
all 2432
+ 2138 1
+ 1249 2434
+ 1236 2435
+ 2436 96
= 2437 8
+ 55 2436
+ 2439 465
= 2440 206
imp 2438 2441
imp 588 2442
all 2443
all 2444
all 2445
spec 611 2276 624
spec 2446 1418 2447
spec 2433 54 2448
spec 2424 2276 2449
spec 2416 0 2450
mp 447 2451 409
+ 1206 1417
= 2453 1206
+ 1218 1424
= 2455 1218
+ 2325 1477
= 2457 2325
imp 2456 2458
imp 447 2459
+ 1238 1435
= 2461 8
+ 2332 1484
= 2463 355
imp 2462 2464
imp 447 2465
all 2466
+ 1255 1447
= 2468 8
+ 2340 1492
= 2470 206
imp 2469 2471
imp 588 2472
all 2473
all 2474
+ 2435 96
= 2476 8
+ 55 2435
+ 2478 465
= 2479 206
imp 2477 2480
imp 588 2481
all 2482
all 2483
all 2484
spec 611 1206 624
spec 2485 1417 2486
spec 2475 54 2487
spec 2467 1206 2488
spec 2460 8 2489
mp 447 2490 409
+ 1205 1416
= 2492 1205
+ 1217 1423
= 2494 1217
+ 1339 1508
= 2496 1339
imp 2495 2497
imp 449 2498
+ 1237 1434
= 2500 8
+ 1348 1515
= 2502 454
imp 2501 2503
imp 449 2504
all 2505
+ 1254 1446
= 2507 8
+ 1357 1523
= 2509 206
imp 2508 2510
imp 459 2511
all 2512
all 2513
+ 2434 96
= 2515 8
+ 51 2434
+ 2517 465
= 2518 206
imp 2516 2519
imp 459 2520
all 2521
all 2522
all 2523
spec 480 1205 481
spec 2524 1416 2525
spec 2514 1 2526
spec 2506 1205 2527
spec 2499 20 2528
mp 449 2529 487
+ 527 445
= 2531 527
imp 449 2532
imp 447 2533
= 2531 355
imp 929 2535
imp 447 2536
all 2537
= 2531 206
imp 929 2539
imp 588 2540
all 2541
all 2542
spec 698 1 699
spec 2543 54 2544
spec 2538 1 2545
spec 2534 96 2546
mp 447 2547 409
mp 449 2548 487
mp 2493 2530 2549
mp 2454 2491 2550
mp 2409 2452 2551
= 1 2406
= 1124 2277
+ 555 2281
= 1115 2555
+ 2555 0
= 1116 2557
imp 491 2558
imp 2556 2559
= 1141 8
= 1142 11
imp 491 2562
imp 2561 2563
all 2564
= 1165 8
+ 1165 20
= 2567 11
imp 176 2568
imp 2566 2569
all 2570
all 2571
spec 183 1124 233
spec 2572 1 2573
spec 2565 2277 2574
spec 2560 2406 2575
= 1115 0
+ 55 1568
+ 2578 1208
+ 1568 1207
= 2580 2276
+ 1574 1219
= 2582 2281
+ 55 1574
+ 2584 1226
= 2585 2284
imp 2583 2586
imp 447 2587
+ 1584 1239
= 2589 8
+ 55 1584
+ 2591 1243
= 2592 355
imp 2590 2593
imp 447 2594
all 2595
+ 1595 1256
= 2597 8
+ 55 1595
+ 2599 1260
= 2600 206
imp 2598 2601
imp 588 2602
all 2603
all 2604
+ 1268 1
+ 1249 2606
+ 1236 2607
+ 2608 96
= 2609 8
+ 55 2608
+ 2611 465
= 2612 206
imp 2610 2613
imp 588 2614
all 2615
all 2616
all 2617
spec 611 1568 624
spec 2618 1207 2619
spec 2605 54 2620
spec 2596 2276 2621
spec 2588 0 2622
mp 447 2623 409
+ 1417 1206
= 2625 1206
+ 1424 1218
= 2627 1218
+ 1624 1293
= 2629 2325
imp 2628 2630
imp 447 2631
+ 1435 1238
= 2633 8
+ 1630 1302
= 2635 355
imp 2634 2636
imp 447 2637
all 2638
+ 1447 1255
= 2640 8
+ 1637 1311
= 2642 206
imp 2641 2643
imp 588 2644
all 2645
all 2646
+ 2607 96
= 2648 8
+ 55 2607
+ 2650 465
= 2651 206
imp 2649 2652
imp 588 2653
all 2654
all 2655
all 2656
spec 611 1417 624
spec 2657 1206 2658
spec 2647 54 2659
spec 2639 1206 2660
spec 2632 8 2661
mp 447 2662 409
+ 1416 1205
= 2664 1205
+ 1423 1217
= 2666 1217
+ 1508 1339
= 2668 1339
imp 2667 2669
imp 449 2670
+ 1434 1237
= 2672 8
+ 1515 1348
= 2674 454
imp 2673 2675
imp 449 2676
all 2677
+ 1446 1254
= 2679 8
+ 1523 1357
= 2681 206
imp 2680 2682
imp 459 2683
all 2684
all 2685
+ 2606 96
= 2687 8
+ 51 2606
+ 2689 465
= 2690 206
imp 2688 2691
imp 459 2692
all 2693
all 2694
all 2695
spec 480 1416 481
spec 2696 1205 2697
spec 2686 1 2698
spec 2678 1205 2699
spec 2671 20 2700
mp 449 2701 487
spec 928 96 949
mp 350 2703 403
mp 449 2704 487
mp 2665 2702 2705
mp 2626 2663 2706
mp 2581 2624 2707
= 1123 2578
+ 555 1574
= 1114 2710
+ 2710 0
= 1115 2712
imp 1390 2713
imp 2711 2714
= 1140 8
= 1141 11
imp 1396 2717
imp 2716 2718
all 2719
= 1164 8
+ 1164 20
= 2722 11
imp 176 2723
imp 2721 2724
all 2725
all 2726
spec 183 1123 233
spec 2727 96 2728
spec 2720 2578 2729
spec 2715 1208 2730
= 1114 0
+ 2578 2406
+ 1568 1418
= 2734 1568
+ 1574 1425
= 2736 1574
+ 2584 2412
= 2738 2584
imp 2737 2739
imp 447 2740
+ 1584 1436
= 2742 8
+ 2591 2419
= 2744 355
imp 2743 2745
imp 447 2746
all 2747
+ 1595 1448
= 2749 8
+ 2599 2427
= 2751 206
imp 2750 2752
imp 588 2753
all 2754
all 2755
spec 2618 1418 2619
spec 2756 54 2757
spec 2748 1568 2758
spec 2741 0 2759
mp 447 2760 409
+ 1417 1417
= 2762 1417
+ 1424 1424
= 2764 1424
+ 1624 1477
= 2766 1624
imp 2765 2767
imp 447 2768
+ 1435 1435
= 2770 8
+ 1630 1484
= 2772 355
imp 2771 2773
imp 447 2774
all 2775
+ 1447 1447
= 2777 8
+ 1637 1492
= 2779 206
imp 2778 2780
imp 588 2781
all 2782
all 2783
spec 2657 1417 2658
spec 2784 54 2785
spec 2776 1417 2786
spec 2769 8 2787
mp 447 2788 409
+ 1416 1416
= 2790 1416
+ 1423 1423
= 2792 1423
+ 1508 1508
= 2794 1508
imp 2793 2795
imp 449 2796
+ 1434 1434
= 2798 8
+ 1515 1515
= 2800 454
imp 2799 2801
imp 449 2802
all 2803
+ 1446 1446
= 2805 8
+ 1523 1523
= 2807 206
imp 2806 2808
imp 459 2809
all 2810
all 2811
spec 2696 1416 2697
spec 2812 1 2813
spec 2804 1416 2814
spec 2797 20 2815
mp 449 2816 487
+ 445 445
= 2818 445
imp 449 2819
imp 449 2820
= 2818 454
imp 929 2822
imp 449 2823
all 2824
= 2818 206
imp 929 2826
imp 459 2827
all 2828
all 2829
+ 445 465
= 2831 206
imp 691 2832
imp 459 2833
all 2834
all 2835
all 2836
spec 480 1 481
spec 2837 1 2838
spec 2830 1 2839
spec 2825 1 2840
spec 2821 96 2841
mp 449 2842 487
mp 449 2843 487
mp 2791 2817 2844
mp 2763 2789 2845
mp 2735 2761 2846
= 16 2578
= 1113 2710
= 1114 2712
imp 491 2850
imp 2849 2851
= 1139 8
= 1140 11
imp 491 2854
imp 2853 2855
all 2856
= 1163 8
+ 1163 20
= 2859 11
imp 176 2860
imp 2858 2861
all 2862
all 2863
spec 183 16 233
spec 2864 1 2865
spec 2857 2578 2866
spec 2852 2406 2867
= 1113 0
+ 1419 1569
+ 1418 1568
= 2871 1568
+ 1425 1574
= 2873 1574
+ 1429 1578
= 2875 2584
imp 2874 2876
imp 447 2877
+ 1436 1584
= 2879 8
+ 1440 1588
= 2881 355
imp 2880 2882
imp 447 2883
all 2884
+ 1448 1595
= 2886 8
+ 1452 1599
= 2888 206
imp 2887 2889
imp 588 2890
all 2891
all 2892
+ 1232 2607
+ 2894 96
= 2895 8
+ 55 2894
+ 2897 465
= 2898 206
imp 2896 2899
imp 588 2900
all 2901
all 2902
all 2903
spec 611 1418 624
spec 2904 1568 2905
spec 2893 54 2906
spec 2885 1568 2907
spec 2878 0 2908
mp 447 2909 409
+ 1477 1624
= 2911 1624
imp 2765 2912
imp 350 2913
+ 1484 1630
= 2915 355
imp 2771 2916
imp 350 2917
all 2918
+ 1492 1637
= 2920 206
imp 2778 2921
imp 360 2922
all 2923
all 2924
+ 51 2607
+ 2926 368
= 2927 206
imp 2649 2928
imp 360 2929
all 2930
all 2931
all 2932
spec 384 1417 397
spec 2933 1417 2934
spec 2925 54 2935
spec 2919 1417 2936
spec 2914 8 2937
mp 350 2938 403
mp 2763 2939 2845
mp 2872 2910 2940
= 8 2006
+ 2006 0
= 1113 2943
imp 176 2944
imp 2942 2945
= 1139 11
imp 229 2947
imp 40 2948
all 2949
spec 182 8 715
spec 2950 1419 2951
spec 2946 1569 2952
mp 1541 2953 2035
mp 1660 2954 2002
subst 2869 2870 2578 2941 2955
mp 2848 2868 2956
= 1 1418
spec 515 1418 516
= 1 1417
= 1 189
imp 491 2961
spec 1859 1 1860
spec 2962 1417 2963
= 1 1416
= 1 1856
imp 491 2966
spec 1869 1 1870
spec 2967 1416 2968
= 1 1866
imp 491 2970
spec 1878 1 1879
spec 2971 1 2972
mp 513 2973 519
mp 2965 2969 2974
mp 2960 2964 2975
mp 2958 2959 2976
mp 2553 2957 2977
subst 2732 2733 2578 2847 2978
mp 2709 2731 2979
mp 1386 2980 2094
subst 2577 2579 2277 2708 2981
mp 2554 2576 2982
mp 2553 2983 2977
subst 2392 2407 2277 2552 2984
mp 2391 2405 2985
subst 2275 2278 2102 2390 2986
spec 186 1125 233
subst 2272 2273 2102 2987 2988
mp 2248 2271 2989
mp 1835 2990 1947
subst 1191 2103 1197 2247 2991
subst 1191 1197 1182 2099 2992
mp 1188 1189 2993
intro 2994
mp 1138 1186 2995
= 112 1
imp 2997 83
all 2998
imp 2999 83
+ 1128 0
= 3001 1115
imp 3002 83
all 3003
imp 3004 83
+ 1146 0
= 3006 1141
imp 3007 83
all 3008
imp 3009 83
+ 196 0
= 3011 8
imp 3012 83
all 3013
imp 3014 83
+ 1141 8
= 1152 3016
imp 3017 83
all 3018
imp 3019 83
imp 3015 3020
imp 3010 3021
+ 1402 0
= 3023 1165
imp 3024 83
all 3025
imp 3026 83
+ 1404 0
+ 1165 8
= 3028 3029
imp 3030 83
all 3031
imp 3032 83
imp 92 3033
imp 3027 3034
all 3035
+ 1084 196
+ 3037 111
+ 3038 0
= 3039 96
imp 3040 83
all 3041
imp 3042 83
+ 3038 20
+ 3044 0
= 3045 119
imp 3046 83
all 3047
imp 3048 83
imp 92 3049
imp 3043 3050
all 3051
all 3052
spec 128 1181 233
spec 3053 1124 3054
spec 3036 96 3055
spec 3022 1 3056
= 11 111
imp 3058 83
all 3059
imp 3060 83
+ 1127 0
= 3062 1114
imp 3063 83
all 3064
imp 3065 83
+ 1145 0
= 3067 1140
imp 3068 83
all 3069
imp 3070 83
+ 1140 8
= 3006 3072
imp 3073 83
all 3074
imp 3075 83
imp 92 3076
imp 3071 3077
+ 1401 0
= 3079 1164
imp 3080 83
all 3081
imp 3082 83
+ 1555 0
+ 1164 8
= 3084 3085
imp 3086 83
all 3087
imp 3088 83
imp 92 3089
imp 3083 3090
all 3091
+ 3037 0
= 3093 96
imp 3094 83
all 3095
imp 3096 83
+ 3037 20
+ 3098 0
= 3099 119
imp 3100 83
all 3101
imp 3102 83
imp 92 3103
imp 3097 3104
all 3105
all 3106
spec 128 1180 233
spec 3107 1123 3108
spec 3092 0 3109
spec 3078 96 3110
+ 1066 0
= 3112 1113
imp 3113 83
all 3114
imp 3115 83
+ 1073 0
= 3117 1139
imp 3118 83
all 3119
imp 3120 83
+ 1139 8
= 3067 3122
imp 3123 83
all 3124
imp 3125 83
imp 105 3126
imp 3121 3127
+ 1075 0
= 3129 1163
imp 3130 83
all 3131
imp 3132 83
+ 1674 0
+ 1163 8
= 3134 3135
imp 3136 83
all 3137
imp 3138 83
imp 92 3139
imp 3133 3140
all 3141
+ 1084 0
= 3143 96
imp 3144 83
all 3145
imp 3146 83
+ 1084 20
+ 3148 0
= 3149 119
imp 3150 83
all 3151
imp 3152 83
imp 92 3153
imp 3147 3154
all 3155
all 3156
spec 128 130 233
spec 3157 16 3158
spec 3142 8 3159
spec 3128 1 3160
= 130 16
= 3117 8
imp 3163 83
all 3164
imp 3165 83
imp 1684 3166
spec 94 130 233
spec 3167 16 3168
= 0 1113
refl 16
law 3171
subst 3170 16 130 233 3172
mp 3162 3169 3173
mp 3116 3161 3174
imp 176 105
spec 94 8 233
spec 3176 1 3177
mp 1071 3178 233
mp 986 3175 3179
mp 3066 3111 3180
spec 94 0 233
spec 93 96 3182
mp 1104 3183 233
mp 3061 3181 3184
mp 3005 3057 3185
imp 1390 3015
spec 94 96 233
spec 3187 1 3188
mp 1105 3189 233
mp 3000 3186 3190
mp 1134 2996 3191
mp 1122 1126 3192
intro 3193
intro 3194
intro 3195
intro 3196
gen 3197
gen 3198
gen 3199
gen 3200
spec 1112 1068 3201
spec 1103 111 3202
spec 1093 8 3203
spec 1083 1067 3204
mp 1074 3205 233
mp 1071 3206 233
mp 1069 3207 233
mp 1070 3208 233
intro 3209
= 1077 0
* 366 1
mul0 366
law 3213
* 0 1
= 1077 3215
= 1073 0
+ 0 111
= 112 3218
spec 18 96 233
spec 3219 54 3220
+ 111 54
= 0 3222
= 3222 0
s 2055
+ 111 1
s 3226
= 3227 147
refl 3225
law 3229
subst 3228 2055 96 2057 3230
addS 96 1
law 3232
subst 3224 3225 1066 3231 3233
refl 316
law 3235
subst 3223 316 1066 3234 3236
subst 3217 316 366 3221 3237
refl 1068
law 3239
subst 3216 1066 366 3238 3240
subst 3211 3212 1 3214 3241
mp 1070 3210 3242
intro 3243
* 1073 96
* 1073 0
= 3245 3246
refl 1067
law 3248
subst 3247 20 1 233 3249
mp 1069 3244 3250
intro 3251
mp 247 1065 3252
mp 228 245 3253
intro 3254
intro 3255
intro 3256
gen 3257
gen 3258
gen 3259
gen 3260
gen 3261
intro 3262
imp 158 83
spec 222 0 233
spec 221 8 3265
mp 3264 3266 233
mp 166 233 3267
intro 3268
dne 3269
intro 3270
gen 3271
gen 3272
mp 227 3263 3273
intro 3274
= 0 8
imp 3276 83
spec 169 0 233
spec 168 8 3278
imp 105 83
= 11 96
imp 3281 83
all 3282
imp 3283 83
imp 3280 3284
spec 160 8 233
spec 3285 0 3286
mp 154 3287 233
mp 158 3279 3288
spec 3176 0 3177
refl 0
law 3291
subst 3276 0 8 233 3292
mp 88 3290 3293
mp 92 233 3294
intro 3295
mp 3277 3289 3296
intro 3297
gen 3298
gen 3299
mp 223 3275 3300
intro 3301
* 1267 8
+ 3303 196
* 195 8
+ 3305 111
+ 3304 3306
= 3307 0
* 197 0
+ 3309 199
+ 1267 195
* 3311 8
+ 196 111
+ 3312 3313
= 3314 0
+ 70 199
* 96 8
+ 3317 3313
+ 3317 0
= 3318 3319
refl 3316
law 3321
subst 3320 199 8 233 3322
+ 64 3313
= 3314 3324
refl 3310
law 3326
subst 3325 197 20 233 3327
subst 3315 3316 206 3323 3328
* 0 196
* 0 195
+ 3331 1163
+ 3330 3332
= 0 3314
+ 3330 3331
+ 3335 1163
* 8 195
* 8 1267
+ 3337 3338
+ 3339 0
+ 3338 0
+ 3337 3341
= 3340 3342
* 20 1267
+ 3344 8
+ 3345 0
+ 3344 11
= 3346 3347
all 3348
spec 26 3330 233
spec 3349 3331 3350
spec 3343 1163 3351
+ 3335 199
+ 3339 3313
= 3354 3340
+ 0 196
= 3011 3356
spec 18 111 233
spec 3357 96 3358
refl 3353
law 3360
subst 3355 199 1163 3359 3361
+ 0 3313
= 3314 3363
= 3312 0
+ 196 195
* 3366 0
+ 195 1267
* 3368 8
= 3369 0
+ 203 201
+ 3305 3303
= 3372 0
+ 3330 201
+ 3337 3303
+ 3337 0
= 3375 3376
* 1267 0
* 0 1267
= 3378 3379
spec 66 195 233
spec 3380 0 3381
refl 3374
law 3383
subst 3377 201 3331 3382 3384
+ 0 3303
= 3372 3386
= 201 3331
spec 66 196 233
spec 3388 0 3389
refl 3371
law 3391
subst 3387 203 3330 3390 3392
subst 3373 3374 3335 3385 3393
* 3368 0
+ 201 3378
= 3395 3396
+ 1267 8
* 3398 0
+ 3378 59
= 3399 3400
all 3401
spec 80 196 233
spec 3402 195 3403
spec 3397 0 3404
subst 3370 3371 3335 3394 3405
= 3312 64
+ 1267 0
+ 0 1267
= 3408 3409
spec 18 195 233
spec 3410 196 3411
refl 3309
law 3413
subst 3407 197 3366 3412 3414
subst 3365 3367 3335 3406 3415
subst 3364 3309 3335 3416 3327
subst 3315 3353 3336 3362 3417
subst 3315 3336 3333 3352 3418
subst 3334 3310 3333 3419 3327
+ 3331 111
+ 3330 96
+ 3421 3422
+ 3338 196
+ 3337 111
+ 3424 3425
= 3426 0
+ 3330 1163
+ 3331 3428
+ 3338 3376
= 3430 3342
v n8
* 20 3432
+ 3433 11
+ 3433 0
+ 8 3435
= 3434 3436
all 3437
spec 37 3331 233
spec 3438 3330 3439
spec 3431 1163 3440
+ 111 3422
+ 3331 3442
+ 196 3425
+ 3338 3444
= 3445 3341
= 3444 0
+ 3330 199
+ 3337 3313
= 3449 3376
refl 3448
law 3451
subst 3450 199 1163 3359 3452
+ 196 3376
+ 3337 3011
= 3454 3455
+ 195 11
+ 195 0
+ 8 3458
= 3457 3459
all 3460
spec 37 111 233
spec 3461 3330 3462
spec 3456 96 3463
subst 3447 3448 3428 3453 3464
refl 3443
law 3466
subst 3446 3442 3428 3465 3467
+ 3424 0
+ 3338 3011
= 3469 3470
+ 3433 8
+ 3472 0
= 3473 3434
all 3474
spec 26 3331 233
spec 3475 111 3476
spec 3471 3422 3477
subst 3427 3443 3429 3468 3478
subst 3427 3429 3333 3441 3479
+ 3421 204
+ 3424 3306
= 3482 3469
= 3306 3218
refl 204
law 3485
subst 3484 203 3330 3390 3486
refl 3481
law 3488
subst 3483 204 3422 3487 3489
+ 0 3306
= 3307 3491
= 3304 3356
refl 202
law 3494
subst 3493 201 3331 3382 3495
refl 205
law 3497
subst 3492 202 3421 3496 3498
subst 3308 3481 3423 3490 3499
subst 3308 3423 3333 3480 3500
subst 3308 3333 3310 3420 3501
subst 3308 3310 206 3329 3502
intro 3503
intro 3504
gen 3505
gen 3506
gen 3507
gen 3508
gen 3509
gen 3510
gen 3511
mp 216 3302 3512
intro 3513
+ 1200 8
= 0 3515
= 3515 0
spec 6 0 233
= 3515 16
refl 189
law 3520
subst 3519 188 1 1975 3521
subst 3517 5 0 3518 3522
subst 3516 189 0 3523 3521
subst 176 0 189 3524 233
intro 3525
gen 3526
gen 3527
gen 3528
mp 194 3514 3529
intro 3530
s 2
s 1961
= 3533 147
refl 3532
law 3535
subst 3534 2 0 560 3536
addS 0 1
law 3538
subst 662 3532 147 3537 3539
subst 232 230 147 3540 237
subst 422 230 185 235 3541
gen 3542
mp 187 3531 3543
intro 3544
= 199 0
= 1139 28
refl 1113
law 3548
subst 3547 20 0 233 3549
+ 0 96
= 199 3551
refl 177
law 3553
subst 3552 96 8 233 3554
subst 3546 1113 11 3550 3555
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
gen 3561
mp 184 3545 3562
intro 3563
= 131 20
imp 3565 83
all 3566
imp 3567 83
spec 143 8 233
= 3112 20
imp 3570 83
all 3571
imp 3572 83
= 3112 8
imp 3574 83
all 3575
imp 3576 83
imp 92 3577
imp 3573 3578
= 3117 20
imp 3580 83
all 3581
imp 3582 83
imp 92 3166
imp 3583 3584
all 3585
spec 109 9 233
spec 3586 0 3587
spec 3579 8 3588
imp 176 83
imp 3590 3577
imp 105 3591
spec 169 8 233
spec 3592 0 3593
mp 92 3594 233
mp 162 3595 233
mp 166 3589 3596
mp 158 3597 233
mp 3568 3569 3598
intro 3599
dne 3600
intro 3601
intro 3602
gen 3603
gen 3604
mp 174 3564 3605
intro 3606
spec 152 0 233
mp 146 3608 233
= 3117 96
imp 3610 83
all 3611
imp 3612 83
spec 3611 0 233
+ 1073 8
= 3615 0
= 0 117
refl 119
law 3618
subst 3617 119 20 233 3619
refl 20
law 3621
subst 1104 20 119 3620 3622
= 3615 112
= 0 20
refl 8
law 3626
subst 3625 8 147 233 3627
+ 54 3551
+ 96 147
+ 111 9
= 0 3631
= 3631 0
+ 96 185
+ 111 239
= 3635 0
+ 54 97
+ 111 8
+ 54 3638
= 3639 185
spec 3219 0 3220
refl 3637
law 3642
subst 3640 97 3551 3641 3643
+ 111 185
+ 54 112
= 3645 3646
+ 196 11
+ 8 3011
= 3648 3649
all 3650
spec 37 96 233
spec 3651 54 3652
spec 3647 0 3653
subst 3636 3637 3629 3644 3654
= 3631 112
refl 3630
law 3657
subst 3656 147 185 3542 3658
subst 3633 3634 3629 3655 3659
subst 3632 3630 3629 3660 3658
+ 366 0
+ 1843 8
= 3663 0
+ 1843 0
= 3665 3646
+ 239 0
+ 54 11
= 3667 3668
all 3669
spec 26 54 233
spec 3670 96 3671
spec 3666 0 3672
subst 3664 3637 3629 3644 3673
= 3615 16
refl 3112
law 3676
subst 3675 1066 366 3238 3677
subst 3616 3662 3629 3674 3678
subst 3616 3629 3630 3661 3679
subst 3624 147 8 3628 3680
subst 3616 119 20 3623 3681
mp 3570 3614 3682
intro 3683
mp 3613 233 3684
intro 3685
gen 3686
mp 150 3609 3687
intro 3688
dne 3689
mp 3573 233 3690
intro 3691
= 96 97
subst 3276 0 1 233 3292
= 0 2055
refl 1899
law 3696
subst 3695 1899 20 1901 3697
subst 3693 1 0 3694 3698
subst 229 28 8 233 3699
mp 40 233 3700
intro 3701
dne 3702
mp 3573 233 3703
intro 3704
mp 146 3692 3705
intro 3706
dne 3707
mp 3573 233 3708
intro 3709
gen 3710
mp 91 233 3711
intro 3712
dne 3713
intro 3714
intro 3715
gen 3716
gen 3717
mp 170 3607 3718
intro 3719
= 11 130
imp 3721 83
all 3722
imp 3723 83
imp 224 3724
all 3725
imp 160 3726
all 3727
imp 86 83
imp 3729 787
all 3730
ind 160
spec 86 0 233
mp 86 233 3733
intro 3734
dne 3735
intro 3736
gen 3737
mp 3731 3732 3738
= 28 1066
imp 3740 83
all 3741
imp 3742 83
= 11 1073
imp 3744 83
all 3745
imp 3746 83
spec 137 0 233
spec 136 20 3748
imp 776 3061
spec 3750 0 233
= 3117 9
imp 3752 83
all 3753
imp 3754 83
imp 775 3755
spec 137 20 233
spec 3756 0 3757
mp 105 3758 233
subst 3166 147 8 3628 3759
mp 3573 233 3760
intro 3761
mp 3280 3751 3762
mp 3284 3749 3763
subst 3747 147 8 3628 3764
mp 3743 233 3765
intro 3766
gen 3767
mp 150 3609 3768
intro 3769
dne 3770
mp 3724 233 3771
intro 3772
= 11 1066
imp 3774 83
all 3775
imp 3776 83
spec 86 9 233
subst 3777 1 0 3694 3778
mp 3724 233 3779
intro 3780
mp 146 3773 3781
intro 3782
dne 3783
intro 3784
gen 3785
intro 3786
gen 3787
mp 3728 3739 3788
mp 161 3720 3789
intro 3790
= 147 1
imp 3792 83
= 9 147
imp 3794 83
all 3795
imp 3796 83
imp 3793 3797
imp 152 3798
all 3799
imp 513 83
= 1 147
imp 3802 83
all 3803
imp 3804 83
imp 3801 3805
ind 152
mp 513 233 519
intro 3808
dne 3809
intro 3810
mp 3806 3807 3811
= 147 147
spec 3795 0 233
mp 3813 3814 1043
intro 3815
intro 3816
intro 3817
gen 3818
mp 3800 3812 3819
mp 153 3791 3820
intro 3821
nz 0
law 3823
+ 8 147
= 3825 1961
+ 0 9
= 3827 2
= 9 1
imp 3828 3829
+ 0 130
= 3831 16
= 130 8
imp 3832 3833
all 3834
spec 49 147 233
spec 3835 1 3836
spec 3830 8 3837
+ 20 9
= 3839 0
= 1180 0
= 0 1899
refl 1961
law 3843
subst 3842 1961 8 1963 3844
subst 3841 8 1961 3845 233
+ 54 16
= 0 1180
+ 433 8
= 3849 0
+ 54 21
= 3851 185
= 28 45
spec 18 8 233
spec 3853 0 3854
refl 3668
law 3856
subst 3852 11 16 3855 3857
+ 54 28
= 742 3859
spec 3670 8 3671
spec 3860 0 3861
subst 3850 3668 3847 3858 3862
= 1180 16
spec 3853 54 3854
= 0 297
s 1899
= 3867 147
refl 3533
law 3869
subst 3868 1961 8 1963 3870
addS 8 1
law 3872
subst 666 3533 9 3871 3873
refl 231
law 3875
subst 3866 231 9 3874 3876
subst 428 231 239 3865 3877
refl 10
law 3879
subst 3864 9 239 3878 3880
subst 3841 3667 3847 3863 3881
subst 3848 10 3847 3882 3880
+ 8 185
+ 20 239
= 3885 0
+ 20 185
= 3887 3859
+ 96 11
+ 8 97
= 3889 3890
all 3891
spec 37 8 233
spec 3892 54 3893
spec 3888 0 3894
subst 3886 3668 3847 3858 3895
= 3839 28
refl 3825
law 3898
subst 3897 147 185 3542 3899
subst 3840 3884 3847 3896 3900
subst 3840 3847 10 3883 3901
subst 3840 10 1961 3846 3902
mp 3826 3838 3903
mp 3792 3824 3904
mp 83 233 3905
intro 3906
gen 3907
mp 141 233 3908
intro 3909
dne 3910
intro 3911
gen 3912
mp 144 3822 3913
intro 3914
= 3112 130
imp 3916 83
all 3917
imp 3918 83
spec 3917 0 233
+ 1066 8
= 3921 147
= 0 119
refl 28
law 3924
subst 3923 28 8 233 3925
subst 3625 8 28 3926 3627
= 3921 0
+ 54 45
s 28
s 119
= 0 3931
= 3931 0
+ 45 54
+ 8 96
+ 3935 54
= 3936 0
+ 0 433
= 3884 3668
spec 37 0 233
spec 36 54 3940
spec 3939 20 3941
+ 0 297
+ 8 316
= 3944 11
= 97 3551
spec 18 20 233
spec 3946 54 3947
refl 3943
law 3949
subst 3945 297 433 3948 3950
+ 3935 0
= 3952 3890
spec 26 0 233
spec 25 20 3954
spec 3953 54 3955
subst 3937 3943 3938 3951 3956
subst 3937 3938 3929 3942 3957
s 45
= 0 3936
+ 45 1
s 3961
+ 3935 1
s 3963
= 3964 147
add0 45
law 3966
refl 3962
law 3968
subst 3965 3961 45 3967 3969
addS 45 1
law 3971
subst 3937 3962 3959 3970 3972
refl 3934
law 3974
subst 3960 3934 3959 3973 3975
= 3931 147
spec 3946 0 3947
refl 3930
law 3979
subst 3977 28 45 3978 3980
subst 3933 3959 3934 3976 3981
subst 3933 3934 3929 3958 3982
subst 3932 3930 3929 3983 3980
+ 366 8
= 3985 0
+ 54 119
= 3987 185
refl 3859
law 3989
subst 3988 28 45 3978 3990
= 3662 3637
spec 3670 20 3671
spec 3992 0 3993
subst 3986 3859 3929 3991 3994
= 3921 16
= 0 316
= 316 0
= 3225 147
refl 3867
law 4000
subst 3999 1899 20 1901 4001
addS 20 1
law 4003
subst 3998 3867 130 4002 4004
refl 297
law 4006
subst 3997 297 130 4005 4007
subst 1684 297 433 3948 4008
refl 131
law 4010
subst 3996 130 433 4009 4011
subst 3928 742 3929 3995 4012
subst 3928 3929 3930 3984 4013
subst 3922 28 8 3927 4014
mp 132 3920 4015
intro 4016
mp 3919 233 4017
intro 4018
gen 4019
mp 91 233 4020
intro 4021
dne 4022
intro 4023
gen 4024
gen 4025
mp 138 3915 4026
intro 4027
+ 196 96
+ 4029 0
= 4030 117
imp 4031 83
all 4032
imp 4033 83
+ 195 111
+ 4035 0
= 4036 4029
imp 4037 83
all 4038
imp 4039 83
+ 4029 11
= 4041 117
spec 4038 11 233
+ 4035 21
= 4044 3551
+ 196 8
= 0 196
+ 195 20
= 0 4048
refl 4046
law 4050
subst 4049 4046 111 233 4051
refl 111
law 4053
subst 4047 111 4046 4052 4054
+ 4048 0
= 4044 4056
= 0 3638
refl 97
law 4059
subst 4058 97 20 233 4060
subst 1104 20 97 4061 3622
= 4044 0
+ 96 196
+ 8 4064
+ 0 4065
+ 4046 97
+ 4048 3638
= 0 4068
= 4068 0
+ 8 196
+ 4071 3551
+ 20 195
+ 8 111
+ 4073 4074
= 4075 0
+ 0 4064
+ 8 4077
spec 3892 0 3893
spec 35 4064 4079
+ 196 3551
+ 8 4081
+ 195 4074
+ 20 4083
= 4084 28
= 4083 0
+ 0 4029
+ 8 4035
= 4088 11
+ 0 195
= 3458 4090
spec 18 196 233
spec 4091 96 4092
refl 4087
law 4094
subst 4089 4029 4064 4093 4095
+ 1267 11
+ 8 3408
= 4097 4098
all 4099
spec 37 196 233
spec 4100 0 4101
spec 3460 96 4102
subst 4086 4087 4077 4096 4103
refl 4082
law 4105
subst 4085 4081 4077 4104 4106
+ 4073 0
+ 20 3458
= 4108 4109
+ 119 0
= 4111 3889
all 4112
spec 26 8 233
spec 4113 196 4114
spec 4110 3551 4115
subst 4076 4082 4078 4107 4116
subst 4076 4078 4066 4080 4117
+ 4071 97
+ 4073 3638
= 4120 4108
refl 4119
law 4122
subst 4121 97 3551 3641 4123
+ 0 3638
= 4068 4125
spec 4091 8 4092
refl 4067
law 4128
subst 4126 4046 4071 4127 4129
subst 4070 4119 4072 4124 4130
subst 4070 4072 4066 4118 4131
subst 4069 4067 4066 4132 4129
+ 4064 16
+ 111 195
+ 4135 1113
= 4136 0
+ 0 4071
+ 96 4138
+ 8 4073
+ 111 4140
= 4141 0
+ 96 4071
+ 0 4143
+ 111 4073
+ 8 4145
= 4146 11
+ 111 28
+ 20 112
= 4148 4149
spec 3651 8 3652
spec 4150 196 4151
refl 4144
law 4153
subst 4147 4143 4065 4152 4154
+ 111 11
+ 8 112
= 4156 4157
spec 3651 0 3652
spec 4158 4071 4159
subst 4142 4144 4066 4155 4160
+ 196 16
+ 96 4162
+ 195 1113
+ 111 4164
= 4165 112
= 4164 0
+ 0 4046
+ 8 4048
= 4169 11
refl 4168
law 4171
subst 4170 4046 4071 4127 4172
spec 3460 8 4102
subst 4167 4168 4138 4173 4174
refl 4163
law 4176
subst 4166 4162 4138 4175 4177
+ 4135 0
+ 111 3458
= 4179 4180
+ 4046 0
= 4182 3648
all 4183
spec 26 96 233
spec 4184 196 4185
spec 4181 16 4186
subst 4137 4163 4139 4178 4187
subst 4137 4139 4066 4161 4188
+ 4064 11
+ 4135 21
= 4191 4179
refl 4190
law 4193
subst 4192 11 16 3855 4194
+ 0 21
= 4044 4196
refl 4041
law 4198
subst 4197 4029 4064 4093 4199
subst 4063 4190 4134 4195 4200
subst 4063 4134 4066 4189 4201
subst 4063 4066 4067 4133 4202
subst 4057 97 20 4062 4203
subst 4045 4046 111 4055 4204
mp 4042 4043 4205
intro 4206
mp 4040 233 4207
intro 4208
gen 4209
mp 100 233 4210
intro 4211
dne 4212
mp 4034 233 4213
intro 4214
gen 4215
mp 115 233 4216
intro 4217
dne 4218
intro 4219
intro 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 129 4028 4225
intro 4226
= 112 20
imp 4228 83
all 4229
imp 4230 83
= 3011 96
imp 4232 83
all 4233
imp 4234 83
= 4156 20
spec 4233 11 233
+ 196 21
= 4238 0
= 4238 16
= 0 111
+ 196 20
= 0 4242
refl 3638
law 4244
subst 4243 3638 96 233 4245
refl 96
law 4247
subst 4241 96 3638 4246 4248
+ 0 4074
+ 3638 0
+ 4242 8
= 0 4252
= 4252 0
+ 4074 0
+ 20 196
+ 4256 8
= 4257 0
+ 8 3218
spec 35 111 4079
+ 20 4046
= 4261 28
spec 3357 0 3358
refl 4157
law 4264
subst 4262 112 3218 4263 4265
+ 4256 0
+ 20 3011
= 4267 4268
spec 4113 111 4114
spec 4269 0 4270
subst 4258 4157 4259 4266 4271
subst 4258 4259 4250 4260 4272
= 4252 16
spec 3357 8 3358
refl 4251
law 4276
subst 4274 3638 4074 4275 4277
subst 4254 4255 4250 4273 4278
subst 4253 4251 4250 4279 4277
+ 111 16
+ 196 1113
= 4282 0
+ 8 4242
= 4284 11
refl 4125
law 4286
subst 4285 3638 4074 4275 4287
spec 3461 0 3462
spec 3650 8 4289
subst 4283 4125 4250 4288 4290
= 4238 3011
refl 4156
law 4293
subst 4292 11 16 3855 4294
subst 4239 4281 4250 4291 4295
subst 4239 4250 4251 4280 4296
subst 4240 3638 96 4249 4297
subst 4239 97 20 4062 4298
mp 4236 4237 4299
intro 4300
mp 4235 233 4301
intro 4302
gen 4303
mp 100 233 4304
intro 4305
dne 4306
mp 4231 233 4307
intro 4308
gen 4309
mp 100 233 4310
intro 4311
dne 4312
intro 4313
intro 4314
gen 4315
gen 4316
gen 4317
mp 110 4227 4318
intro 4319
= 1961 0
spec 90 1 233
= 1899 0
subst 4323 8 0 233 1963
mp 4321 4322 4324
intro 4325
intro 4326
gen 4327
gen 4328
mp 95 4320 4329
intro 4330
spec 84 0 233
mp 6 4332 3518
intro 4333
gen 4334
mp 87 4331 4335
intro 4336
* 177 8
= 4338 0
* 0 21
* 8 177
= 4341 0
* 0 20
+ 4343 64
* 8 96
* 8 20
+ 4345 4346
= 4347 0
+ 70 64
+ 3317 4346
= 4350 3319
spec 66 0 233
spec 65 8 4352
refl 4349
law 4354
subst 4351 64 59 4353 4355
+ 0 4346
= 4347 4357
spec 65 20 4352
refl 4344
law 4360
subst 4358 4343 70 4359 4361
subst 4348 4349 77 4356 4362
* 8 97
+ 4345 59
= 4364 4365
spec 74 0 233
spec 73 20 4367
spec 4366 8 4368
subst 4342 4344 77 4363 4369
* 177 0
* 0 177
= 4371 4372
spec 66 21 233
spec 4373 0 4374
subst 4339 4340 77 4370 4375
gen 4376
gen 4377
gen 4378
mp 81 4337 4379
intro 4380
* 20 3825
* 20 147
+ 69 4383
= 4382 4384
imp 72 4385
all 4386
* 8 2
* 8 1
+ 59 4389
= 4388 4390
ind 72
* 20 1961
= 4393 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4397 4398
* 20 1
= 0 4400
mul0 8
law 4402
refl 4389
law 4404
subst 4401 4389 1 4403 4405
refl 4396
law 4407
subst 4399 1 4389 4406 4408
= 0 4397
add0 59
law 4411
subst 4410 4396 59 4412 4408
subst 4395 4396 4390 4409 4413
= 4393 70
refl 4388
law 4416
subst 4415 2 0 560 4417
subst 4394 59 4390 4414 4418
mp 4391 4392 4419
* 96 3839
= 4421 0
* 20 12
s 21
* 96 4424
= 4425 0
+ 68 20
* 96 21
+ 4428 96
= 4429 0
+ 71 20
* 96 20
+ 4432 3317
+ 4433 96
= 4434 0
+ 70 20
+ 69 4436
+ 3317 96
+ 4432 4438
+ 4432 0
= 4439 4440
* 96 9
= 0 4442
mulS 20 0
law 4444
refl 4383
law 4446
subst 4443 4383 4436 4445 4447
refl 4437
law 4449
subst 4441 4436 4383 4448 4450
+ 4433 0
+ 4432 3319
= 4452 4453
* 111 96
+ 4455 8
+ 4456 0
+ 4455 11
= 4457 4458
all 4459
spec 26 69 233
spec 4460 70 4461
spec 4454 20 4462
subst 4435 4437 4384 4451 4463
= 4429 3551
refl 4427
law 4466
subst 4465 68 71 233 4467
subst 4430 4431 4384 4464 4468
mulS 20 11
law 4470
subst 4426 4427 4384 4469 4471
* 96 0
= 4421 4473
addS 8 0
law 4475
refl 4382
law 4477
subst 4474 3825 12 4476 4478
subst 4422 4423 4384 4472 4479
intro 4480
gen 4481
mp 4387 4420 4482
gen 4483
gen 4484
mp 75 4381 4485
intro 4486
* 8 147
* 147 8
= 4488 4489
imp 65 4490
all 4491
= 3215 51
ind 65
= 4389 0
= 0 419
refl 51
law 4497
subst 4496 51 1 1941 4498
mul0 0
law 4500
subst 4495 1 51 4499 4501
mp 4493 4494 4502
* 20 9
= 4504 0
+ 59 8
+ 69 20
= 4507 0
+ 64 8
* 9 20
= 0 4510
spec 62 0 233
spec 61 8 4512
refl 4489
law 4514
subst 4511 4489 4509 4513 4515
= 4507 45
refl 4506
law 4518
subst 4517 59 64 233 4519
subst 4508 4509 4489 4516 4520
mulS 8 0
law 4522
subst 4505 4506 4489 4521 4523
intro 4524
gen 4525
mp 4492 4503 4526
gen 4527
mp 67 4487 4528
intro 4529
* 9 147
+ 4488 147
= 4531 4532
imp 61 4533
all 4534
* 147 1
+ 3215 1
= 4536 4537
ind 61
* 9 1
= 4540 0
+ 4389 1
= 0 4542
add0 3215
law 4544
refl 4537
law 4546
subst 4543 4537 3215 4545 4547
= 0 4389
refl 3215
law 4550
subst 4549 3215 1 4501 4551
subst 491 3215 4537 4548 4552
mul0 147
law 4554
subst 4541 1 4537 4553 4555
mp 4538 4539 4556
* 130 9
= 4558 0
+ 58 9
* 130 8
+ 4561 130
= 4562 0
+ 60 9
+ 69 8
+ 4565 130
= 4566 0
+ 60 8
s 4568
+ 4565 20
s 4570
= 4571 0
+ 4506 0
s 4573
+ 4507 8
s 4575
= 4576 0
+ 4506 147
+ 4507 9
= 4579 3827
= 0 4504
refl 4488
law 4582
subst 4581 4488 4506 4523 4583
refl 4578
law 4585
subst 4580 4506 4488 4584 4586
= 0 4579
addS 4506 0
law 4589
subst 4588 4578 4574 4590 4586
subst 4577 4578 4532 4587 4591
= 4571 147
+ 4565 0
+ 4398 8
= 4594 4595
+ 4432 8
+ 4597 0
+ 4440 8
= 4598 4599
all 4600
spec 32 59 233
spec 4601 0 4602
spec 4596 8 4603
refl 4569
law 4605
subst 4593 4568 4573 4604 4606
subst 4572 4574 4532 4592 4607
addS 60 8
law 4609
subst 4567 4569 4532 4608 4610
= 4562 3831
refl 4560
law 4613
subst 4612 58 60 233 4614
subst 4563 4564 4532 4611 4615
mulS 9 0
law 4617
subst 4559 4560 4532 4616 4618
intro 4619
gen 4620
mp 4535 4557 4621
gen 4622
mp 63 4530 4623
intro 4624
* 54 147
= 4626 147
imp 56 4627
all 4628
* 54 1
= 4630 1
ind 56
mul0 54
law 4633
mp 4631 4632 4634
* 54 9
= 4636 0
= 883 0
s 527
s 556
= 4640 0
s 55
s 555
= 4643 147
refl 4642
law 4645
subst 4644 55 0 233 4646
= 4640 147
add0 55
law 4649
refl 4639
law 4651
subst 4648 527 55 4650 4652
subst 4641 4642 147 4647 4653
addS 55 1
law 4655
subst 4638 4639 147 4654 4656
mulS 54 0
law 4658
subst 4637 345 147 4657 4659
intro 4660
gen 4661
mp 4629 4635 4662
mp 57 4625 4663
intro 4664
* 1 147
= 4666 1
imp 52 4667
all 4668
* 1 1
= 4670 1
ind 52
mul0 1
law 4673
mp 4671 4672 4674
* 1 9
= 4676 0
= 953 0
add0 51
law 4679
subst 4678 51 1 233 4680
mulS 1 0
law 4682
subst 4677 445 1 4681 4683
intro 4684
gen 4685
mp 4669 4675 4686
mp 53 4665 4687
intro 4688
= 97 28
= 96 20
imp 4690 4691
= 112 11
= 111 8
imp 4693 4694
all 4695
spec 43 20 233
spec 4696 8 4697
spec 4692 0 4698
= 119 0
= 3935 0
spec 17 8 234
subst 4701 16 11 4702 233
subst 4700 45 11 4703 3978
mp 39 4699 4704
intro 4705
gen 4706
gen 4707
gen 4708
mp 50 4689 4709
intro 4710
+ 20 147
= 4712 3825
imp 4713 40
imp 41 4714
all 4715
= 1961 2
imp 4717 88
ind 41
subst 4323 2 0 560 233
subst 176 1961 0 4720 3845
intro 4721
mp 4718 4719 4722
= 3930 12
inj 28 11
law 4725
+ 96 9
= 4727 0
subst 4728 3825 12 4476 233
= 0 4727
addS 20 0
law 4731
refl 4712
law 4733
subst 4730 4712 3930 4732 4734
subst 3933 4712 12 4729 4735
mp 4724 4726 4736
mp 39 233 4737
intro 4738
intro 4739
gen 4740
mp 4716 4723 4741
gen 4742
gen 4743
mp 44 4711 4744
intro 4745
+ 96 21
= 4747 0
+ 177 8
= 4749 0
+ 1113 0
+ 1139 0
+ 20 97
= 4752 4753
spec 4113 20 4114
spec 4754 0 4755
= 4749 16
spec 3946 8 3947
refl 22
law 4759
subst 4757 21 1113 4758 4760
subst 4750 4751 34 4756 4761
= 0 4749
+ 96 28
= 993 4764
= 4251 4156
all 4766
spec 26 20 233
spec 4767 8 4768
spec 4765 0 4769
subst 4763 22 23 4770 4760
subst 4748 22 34 4762 4771
gen 4772
gen 4773
gen 4774
mp 38 4746 4775
intro 4776
+ 20 16
+ 119 20
= 0 4779
spec 4767 0 4768
spec 4112 8 4781
refl 29
law 4783
subst 4780 29 4778 4782 4784
= 4747 97
refl 23
law 4787
subst 4786 11 16 3855 4788
subst 4748 4778 29 4785 4789
subst 4750 23 29 4790 4770
gen 4791
gen 4792
gen 4793
mp 33 4777 4794
intro 4795
+ 21 147
+ 20 3825
= 4797 4798
imp 24 4799
all 4800
+ 11 1
+ 8 2
= 4802 4803
ind 24
+ 21 1
= 4806 0
= 21 28
= 0 1961
refl 2
law 4810
subst 4809 2 0 560 4811
refl 11
law 4813
subst 4808 0 2 4812 4814
add0 11
law 4816
subst 4807 11 4803 4815 4817
mp 4804 4805 4818
+ 177 9
= 4820 0
s 22
s 4749
= 4823 0
s 23
s 4747
= 4826 0
+ 20 12
+ 96 4424
= 4829 97
= 0 3839
subst 4831 3825 12 4476 3899
refl 4828
law 4833
subst 4830 12 3825 4832 4834
= 0 4829
addS 20 11
law 4837
subst 4836 4828 4825 4838 4834
subst 4827 4828 4798 4835 4839
= 4823 147
refl 4822
law 4842
subst 4841 22 23 233 4843
subst 4824 4825 4798 4840 4844
addS 21 0
law 4846
subst 4821 4822 4798 4845 4847
intro 4848
gen 4849
mp 4801 4819 4850
gen 4851
gen 4852
mp 27 4796 4853
intro 4854
+ 147 8
= 3825 4856
imp 17 4857
all 4858
= 2 5
ind 17
= 0 795
refl 5
law 4863
subst 4862 5 0 3518 4864
subst 4321 0 5 4865 560
mp 4860 4861 4866
= 4424 0
s 16
+ 9 20
= 0 4870
spec 14 0 233
spec 13 8 4872
refl 4856
law 4874
subst 4871 4856 4869 4873 4875
= 4424 147
refl 12
law 4878
subst 4877 11 16 233 4879
subst 4868 4869 4856 4876 4880
subst 3840 12 4856 4881 4476
intro 4882
gen 4883
mp 4859 4867 4884
gen 4885
mp 19 4855 4886
intro 4887
+ 9 147
s 3825
= 4889 4890
imp 13 4891
all 4892
+ 147 1
= 4894 3532
ind 13
+ 9 1
= 4897 0
subst 3794 0 2 4812 1043
add0 147
law 4900
subst 4898 147 3532 4899 4901
mp 4895 4896 4902
+ 130 9
= 4904 0
s 10
s 1180
= 4907 0
s 12
s 4424
= 4910 147
refl 4909
law 4912
subst 4911 12 3825 4832 4913
= 4907 147
refl 4906
law 4916
subst 4915 10 12 233 4917
subst 4908 4909 4890 4914 4918
addS 9 0
law 4920
subst 4905 4906 4890 4919 4921
intro 4922
gen 4923
mp 4893 4903 4924
gen 4925
mp 15 4888 4926
intro 4927
+ 1 147
= 4929 147
imp 6 4930
all 4931
ind 6
mp 449 4933 1907
+ 1 9
= 4935 0
= 796 147
refl 843
law 4938
subst 4937 5 0 233 4939
addS 1 0
law 4941
subst 4936 843 147 4940 4942
intro 4943
gen 4944
mp 4932 4934 4945
mp 7 4928 4946
intro 4947
gen 560
mp 4 4948 4949"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ n1) * n2) + n3) = (Nat.succ n0)) → ((n3 = 0) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((Nat.succ 0) + n4) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (n2 = (n4 + (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ n1) * n2) + n3) = (Nat.succ n0)) → ((n3 = 0) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0))) → (n2 = (n4 + (Nat.succ 0))))))))))) :=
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
