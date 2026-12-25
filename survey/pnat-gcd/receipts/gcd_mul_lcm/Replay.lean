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
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
* 3 1
= 38 14
imp 39 5
all 40
imp 41 5
* 9 1
= 43 14
imp 44 5
all 45
imp 46 5
* 16 1
= 48 14
imp 49 5
all 50
imp 51 5
= 2 14
imp 53 5
all 54
imp 55 5
imp 42 56
imp 52 57
all 58
imp 59 5
imp 47 60
imp 61 5
imp 62 5
imp 42 63
imp 64 5
* 9 0
= 15 66
imp 65 67
imp 37 68
all 69
all 70
all 71
all 72"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
+ 51 1
= 233 5
imp 234 86
all 235
imp 236 86
imp 237 199
all 238
= 233 6
imp 240 86
all 241
imp 242 86
all 243
s 114
= 7 245
imp 246 86
all 247
imp 248 86
* 245 1
+ 250 5
= 251 17
imp 252 86
all 253
imp 254 86
imp 255 86
imp 249 256
imp 257 86
imp 258 86
all 259
imp 260 86
all 261
all 262
= 7 114
imp 264 86
all 265
imp 266 86
+ 66 1
= 268 114
imp 269 86
imp 267 270
imp 271 86
imp 272 86
all 273
imp 274 86
imp 275 86
all 276
imp 277 86
imp 237 278
all 279
all 280
= 17 0
= 5 0
imp 282 283
= 233 114
imp 285 86
all 286
imp 287 86
= 7 129
imp 289 86
all 290
imp 291 86
* 114 17
+ 293 1
= 294 129
imp 295 86
imp 292 296
imp 297 86
imp 298 86
all 299
imp 300 86
imp 288 301
imp 302 86
imp 284 303
imp 304 86
imp 272 305
all 306
all 307
all 308
all 309
imp 283 193
= 233 17
imp 312 86
all 313
imp 314 86
imp 315 275
imp 316 86
imp 311 317
imp 318 86
imp 319 86
all 320
imp 321 86
all 322
all 323
= 25 66
imp 325 86
all 326
imp 327 86
imp 237 328
all 329
all 330
= 67 5
imp 332 86
all 333
imp 334 86
imp 194 110
imp 335 336
all 337
all 338
= 48 5
imp 340 86
all 341
imp 342 86
imp 343 193
all 344
= 56 17
imp 346 86
all 347
imp 348 86
imp 349 106
imp 335 350
all 351
all 352
* 129 1
= 354 17
imp 355 86
all 356
imp 357 86
* 114 1
= 359 17
imp 360 86
all 361
imp 362 86
v n5
* 364 1
= 365 5
imp 366 86
all 367
imp 368 86
= 354 5
imp 370 86
all 371
imp 372 86
= 359 5
imp 374 86
all 375
imp 376 86
imp 373 377
imp 369 378
all 379
imp 380 86
imp 363 381
imp 382 86
imp 383 86
imp 358 384
imp 385 86
imp 373 335
imp 369 387
all 388
imp 389 86
imp 377 390
imp 391 86
imp 392 86
imp 373 393
imp 394 86
imp 395 106
imp 386 396
all 397
all 398
all 399
all 400
= 7 17
imp 402 86
all 403
imp 404 86
imp 202 405
all 406
all 407
s 129
+ 409 1
s 364
= 410 411
imp 412 86
all 413
imp 414 86
* 409 5
+ 416 114
= 417 364
* 409 1
+ 419 17
= 420 364
imp 421 206
imp 418 422
imp 415 423
all 424
all 425
all 426
all 427
all 428
all 429
+ 245 1
= 431 364
imp 432 86
all 433
imp 434 86
* 129 114
+ 436 17
= 437 364
imp 438 86
imp 435 439
imp 440 86
= 7 364
imp 442 86
all 443
imp 444 86
* 129 5
+ 446 1
= 447 364
imp 448 86
imp 445 449
imp 450 86
= 114 5
= 17 1
imp 453 86
imp 452 454
imp 455 86
imp 451 456
imp 441 457
all 458
all 459
all 460
all 461
all 462
all 463
imp 282 193
+ 150 1
= 466 129
imp 467 86
imp 292 468
imp 469 86
imp 470 86
all 471
imp 472 86
imp 288 473
imp 474 86
imp 465 475
imp 476 86
imp 477 106
imp 305 478
all 479
all 480
all 481
all 482
= 466 17
imp 484 86
imp 292 485
imp 486 86
imp 487 86
all 488
imp 489 86
imp 288 490
imp 491 86
imp 465 492
imp 493 86
imp 494 332
imp 363 495
all 496
all 497
all 498
= 359 66
imp 500 86
all 501
imp 502 86
imp 363 503
all 504
all 505
all 506
imp 218 86
all 508
imp 509 86
imp 510 193
all 511
imp 349 349
imp 94 513
all 514
imp 515 86
imp 89 516
imp 517 86
imp 518 86
imp 94 519
imp 520 86
all 521
= 1 114
imp 282 523
+ 359 5
= 525 129
imp 526 86
all 527
imp 528 86
imp 529 86
imp 267 530
imp 531 86
imp 288 532
imp 533 86
imp 524 534
imp 535 86
imp 272 536
all 537
all 538
all 539
all 540
= 1 17
imp 283 542
+ 67 5
= 544 114
imp 545 86
all 546
imp 547 86
imp 548 86
imp 405 549
imp 550 86
imp 315 551
imp 552 86
imp 543 553
imp 554 86
imp 555 86
all 556
imp 557 86
all 558
all 559
imp 175 110
all 561
all 562
= 56 114
imp 564 86
all 565
imp 566 86
= 56 129
imp 568 86
all 569
imp 570 86
imp 567 349
imp 571 572
all 573
imp 574 86
imp 349 575
imp 576 86
imp 577 86
imp 567 578
imp 579 86
imp 571 349
imp 567 581
all 582
imp 583 86
imp 567 584
imp 585 86
imp 586 86
imp 349 587
imp 588 86
imp 580 589
all 590
all 591
all 592
= 359 18
imp 594 86
all 595
imp 596 86
imp 597 377
imp 363 598
all 599
all 600
all 601
imp 597 363
imp 377 603
all 604
all 605
all 606
+ 17 150
+ 0 359
= 608 609
imp 610 86
all 611
imp 612 86
imp 613 86
all 614
imp 615 86
imp 616 335
all 617
all 618
* 364 5
+ 129 620
+ 114 365
= 621 622
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
+ 114 620
+ 17 365
= 630 631
imp 632 86
all 633
imp 634 86
imp 635 86
all 636
imp 637 86
= 621 631
imp 639 86
all 640
imp 641 86
imp 642 86
all 643
imp 644 86
imp 638 645
imp 629 646
all 647
all 648
all 649
all 650
+ 114 446
+ 17 354
= 652 653
imp 654 86
all 655
imp 656 86
imp 657 86
all 658
imp 659 86
+ 17 446
+ 114 354
= 661 662
imp 663 86
all 664
imp 665 86
imp 666 86
all 667
imp 668 86
imp 660 669
all 670
all 671
all 672
= 354 114
imp 674 86
all 675
imp 676 86
imp 660 638
imp 677 678
all 679
all 680
all 681
all 682
imp 335 616
all 684
all 685
= 56 364
imp 687 86
all 688
imp 689 86
imp 690 349
imp 571 691
all 692
imp 693 86
imp 571 694
imp 695 86
imp 696 86
imp 567 697
imp 698 86
imp 567 691
all 700
imp 701 86
imp 571 702
imp 703 86
imp 704 86
imp 349 705
imp 706 86
imp 699 707
imp 629 708
all 709
all 710
all 711
all 712
imp 536 272
imp 305 714
imp 288 715
all 716
all 717
all 718
all 719
imp 536 269
imp 305 721
all 722
all 723
all 724
all 725
+ 129 359
= 608 727
imp 728 86
all 729
imp 730 86
imp 731 86
all 732
imp 733 86
imp 555 734
all 735
all 736
all 737
= 114 0
= 5 17
imp 739 740
= 233 129
imp 742 86
all 743
imp 744 86
= 171 129
imp 746 86
all 747
imp 748 86
+ 354 17
= 750 114
imp 751 86
all 752
imp 753 86
imp 754 86
imp 749 755
imp 756 86
imp 745 757
imp 758 86
imp 741 759
imp 760 86
imp 690 581
all 762
imp 763 86
imp 567 764
imp 765 86
imp 766 86
imp 571 767
imp 768 86
imp 707 769
imp 761 770
all 771
all 772
all 773
all 774
= 25 114
imp 776 86
all 777
imp 778 86
imp 580 86
all 780
imp 781 86
imp 779 782
all 783
all 784
all 785
all 782
all 787
imp 335 377
imp 363 789
all 790
all 791
all 792
* 293 1
= 794 150
imp 795 86
all 796
imp 797 86
imp 335 798
all 799
all 800
all 801
imp 282 86
imp 798 335
imp 803 804
all 805
all 806
all 807
= 359 364
imp 809 86
all 810
imp 811 86
= 359 129
imp 813 86
all 814
imp 815 86
v n6
= 56 817
imp 818 86
all 819
imp 820 86
imp 690 571
imp 821 822
all 823
imp 824 86
imp 816 825
imp 826 86
imp 827 86
imp 812 828
imp 829 86
* 17 364
= 56 831
imp 832 86
all 833
imp 834 86
* 17 129
= 56 836
imp 837 86
all 838
imp 839 86
* 17 114
= 56 841
imp 842 86
all 843
imp 844 86
imp 840 845
imp 835 846
imp 830 847
all 848
all 849
all 850
all 851
all 852
= 0 0
imp 854 193
= 233 0
imp 856 86
all 857
imp 858 86
= 7 0
imp 860 86
all 861
imp 862 86
* 0 5
+ 864 1
= 865 17
imp 866 86
imp 863 867
imp 868 86
imp 869 86
all 870
imp 871 86
imp 859 872
imp 873 86
imp 855 874
imp 875 86
imp 876 193
all 877
all 878
= 67 129
imp 880 86
all 881
imp 882 86
= 67 114
imp 884 86
all 885
imp 886 86
imp 571 567
imp 690 888
all 889
imp 890 86
imp 887 891
imp 892 86
imp 893 86
imp 883 894
imp 895 86
= 268 436
imp 897 86
imp 267 898
imp 899 86
imp 900 86
all 901
imp 902 86
imp 315 903
imp 904 86
imp 311 905
imp 906 86
imp 907 395
imp 896 908
all 909
all 910
all 911
all 912
* 364 129
= 466 914
imp 915 86
imp 292 916
imp 917 86
imp 918 86
all 919
imp 920 86
imp 288 921
imp 922 86
imp 465 923
imp 924 86
imp 925 86
all 926
* 817 364
= 268 928
imp 929 86
imp 267 930
imp 931 86
imp 932 86
all 933
imp 934 86
imp 315 935
imp 936 86
imp 311 937
imp 938 86
imp 939 86
all 940
imp 941 86
hyp
spec 323 293 943
spec 942 5 944
= 66 436
= 293 1
= 359 914
imp 948 86
all 949
imp 950 86
= 354 928
imp 952 86
all 953
imp 954 86
imp 739 193
= 447 928
imp 957 86
imp 445 958
imp 959 86
imp 960 86
all 961
imp 962 86
imp 745 963
imp 964 86
imp 956 965
imp 966 86
imp 967 948
imp 955 968
= 365 17
imp 970 86
all 971
imp 972 86
= 129 0
imp 974 193
= 233 364
imp 976 86
all 977
imp 978 86
= 7 817
imp 980 86
all 981
imp 982 86
+ 620 1
= 984 17
imp 985 86
imp 983 986
imp 987 86
imp 988 86
all 989
imp 990 86
imp 979 991
imp 992 86
imp 975 993
imp 994 86
imp 995 370
imp 973 996
all 997
spec 498 17 943
spec 998 436 999
spec 969 1 1000
= 354 817
imp 1002 86
all 1003
imp 1004 86
* 817 5
= 354 1006
imp 1007 86
all 1008
imp 1009 86
imp 1005 1010
= 365 66
imp 1012 86
all 1013
imp 1014 86
imp 973 1015
all 1016
spec 506 17 943
spec 1017 129 1018
spec 1011 114 1019
mp 812 943 943
intro 1021
intro 1022
mp 829 943 1023
intro 1024
dne 1025
mp 812 1020 1026
mp 951 1001 1027
mp 925 1028 943
= 293 359
* 817 1
= 1031 5
imp 1032 86
all 1033
imp 1034 86
imp 369 335
imp 1035 1036
all 1037
imp 1038 86
imp 373 1039
imp 1040 86
imp 1041 86
imp 369 1042
imp 1043 86
imp 369 377
imp 1035 1045
all 1046
imp 1047 86
imp 358 1048
imp 1049 86
imp 1050 86
imp 973 1051
imp 1052 86
= 1031 114
imp 1054 86
all 1055
imp 1056 86
= 365 114
imp 1058 86
all 1059
imp 1060 86
v n7
* 1062 1
= 1063 5
imp 1064 86
all 1065
imp 1066 86
imp 1035 373
imp 1067 1068
all 1069
imp 1070 86
imp 1061 1071
imp 1072 86
imp 1073 86
imp 1057 1074
imp 1075 86
imp 1035 335
imp 1067 1077
all 1078
imp 1079 86
imp 369 1080
imp 1081 86
imp 1082 86
imp 1035 1083
imp 1084 86
imp 1085 453
imp 1076 1086
= 1063 17
imp 1088 86
all 1089
imp 1090 86
= 1031 17
imp 1092 86
all 1093
imp 1094 86
v n8
* 1096 1
= 1097 5
imp 1098 86
all 1099
imp 1100 86
imp 1067 377
imp 1101 1102
all 1103
imp 1104 86
imp 1095 1105
imp 1106 86
imp 1107 86
imp 1091 1108
imp 1109 86
imp 1067 335
imp 1101 1111
all 1112
imp 1113 86
imp 1035 1114
imp 1115 86
imp 1116 86
imp 1067 1117
imp 1118 86
imp 1119 106
imp 1110 1120
all 1121
= 1097 17
imp 1123 86
all 1124
imp 1125 86
v n9
* 1127 1
= 1128 5
imp 1129 86
all 1130
imp 1131 86
imp 1132 378
all 1133
imp 1134 86
imp 363 1135
imp 1136 86
imp 1137 86
imp 1126 1138
imp 1139 86
imp 1132 387
all 1141
imp 1142 86
imp 377 1143
imp 1144 86
imp 1145 86
imp 1101 1146
imp 1147 86
imp 1148 106
imp 1140 1149
all 1150
all 1151
spec 400 129 943
spec 1152 114 1153
spec 1122 5 1154
spec 1087 1 1155
mp 1053 1156 943
= 354 364
imp 1158 86
all 1159
imp 1160 86
= 56 1062
imp 1162 86
all 1163
imp 1164 86
imp 821 690
imp 1165 1166
all 1167
imp 1168 86
imp 1161 1169
imp 1170 86
imp 1171 86
imp 1005 1172
imp 1173 86
imp 967 1085
imp 1174 1175
= 67 1062
imp 1177 86
all 1178
imp 1179 86
= 67 817
imp 1181 86
all 1182
imp 1183 86
= 56 1096
imp 1185 86
all 1186
imp 1187 86
imp 1165 567
imp 1188 1189
all 1190
imp 1191 86
imp 1184 1192
imp 1193 86
imp 1194 86
imp 1180 1195
imp 1196 86
* 1062 817
= 268 1198
imp 1199 86
imp 267 1200
imp 1201 86
imp 1202 86
all 1203
imp 1204 86
imp 315 1205
imp 1206 86
imp 311 1207
imp 1208 86
imp 1209 1119
imp 1197 1210
all 1211
= 67 1096
imp 1213 86
all 1214
imp 1215 86
= 56 1127
imp 1217 86
all 1218
imp 1219 86
imp 1220 888
all 1221
imp 1222 86
imp 887 1223
imp 1224 86
imp 1225 86
imp 1216 1226
imp 1227 86
* 1096 114
= 268 1229
imp 1230 86
imp 267 1231
imp 1232 86
imp 1233 86
all 1234
imp 1235 86
imp 315 1236
imp 1237 86
imp 311 1238
imp 1239 86
imp 1240 1148
imp 1228 1241
all 1242
all 1243
spec 912 129 943
spec 1244 114 1245
spec 1212 17 1246
spec 1176 1 1247
mp 830 1248 943
mp 925 1249 943
mp 1044 1157 1250
refl 66
law 1252
subst 1030 5 1 1251 1253
subst 947 67 436 1029 1254
mp 946 943 1255
intro 1256
gen 1257
mp 927 945 1258
intro 1259
dne 1260
intro 1261
intro 1262
gen 1263
gen 1264
gen 1265
gen 1266
intro 1267
imp 283 86
mp 893 943 943
intro 1270
intro 1271
mp 895 943 1272
intro 1273
dne 1274
mp 887 943 943
intro 1276
intro 1277
mp 892 1275 1278
intro 1279
dne 1280
spec 971 1 943
= 114 195
imp 1283 86
all 1284
spec 200 17 943
mp 803 1286 943
= 620 17
* 620 195
= 1289 222
* 817 17
* 1291 195
* 114 195
= 1292 1293
= 1291 114
imp 1294 1295
* 1062 114
* 1297 195
= 1298 223
= 1297 5
imp 1299 1300
all 1301
spec 231 620 943
spec 1302 17 1303
spec 1296 1 1304
* 1291 1
= 1306 359
* 1291 129
= 1308 1
* 364 150
* 817 148
= 1311 1
= 928 1
* 1 129
= 354 1314
spec 63 114 943
spec 1315 17 1316
= 1 436
imp 739 282
+ 436 1
= 1320 928
imp 1321 86
imp 445 1322
imp 1323 86
imp 1324 86
all 1325
imp 1326 86
imp 745 1327
imp 1328 86
imp 1319 1329
imp 1330 86
= 365 1198
imp 1332 86
all 1333
imp 1334 86
= 984 1198
imp 1336 86
imp 983 1337
imp 1338 86
imp 1339 86
all 1340
imp 1341 86
imp 979 1342
imp 1343 86
imp 975 1344
imp 1345 86
imp 1346 952
imp 1335 1347
= 364 0
imp 1349 193
= 233 817
imp 1351 86
all 1352
imp 1353 86
= 7 1062
imp 1355 86
all 1356
imp 1357 86
+ 1006 1
= 1359 17
imp 1360 86
imp 1358 1361
imp 1362 86
imp 1363 86
all 1364
imp 1365 86
imp 1354 1366
imp 1367 86
imp 1350 1368
imp 1369 86
imp 1370 366
imp 1095 1371
all 1372
spec 498 114 943
spec 1373 914 1374
spec 1348 17 1375
= 365 1062
imp 1377 86
all 1378
imp 1379 86
* 1062 5
= 365 1381
imp 1382 86
all 1383
imp 1384 86
imp 1380 1385
= 1031 66
imp 1387 86
all 1388
imp 1389 86
imp 1095 1390
all 1391
spec 506 114 943
spec 1392 364 1393
spec 1386 129 1394
mp 1005 943 943
intro 1396
intro 1397
mp 1173 943 1398
intro 1399
dne 1400
mp 1005 1395 1401
mp 955 1376 1402
mp 1331 1403 943
refl 293
law 1405
subst 1318 293 914 1404 1406
subst 1313 293 841 1317 1407
= 1311 1031
refl 1310
law 1410
subst 1409 150 129 943 1411
subst 1312 914 841 1408 1412
* 114 364
* 5 1414
= 1 1311
* 5 114
* 364 1417
* 817 836
= 1419 1
* 364 114
* 5 1421
* 817 129
* 17 1423
= 1424 67
* 1 817
= 1031 1426
spec 63 364 943
spec 1427 114 1428
refl 1422
law 1430
subst 1425 1421 1414 1429 1431
* 5 364
* 1433 114
* 17 817
* 1435 1
* 17 1031
= 1436 1437
* 150 1
* 114 56
= 1439 1440
all 1441
spec 83 5 943
spec 1442 364 1443
spec 1438 114 1444
* 620 114
= 1308 1314
spec 1427 5 1428
refl 1446
law 1449
subst 1447 620 1433 1448 1450
= 1 1308
* 817 67
= 1306 1453
* 1381 1
* 1062 56
= 1455 1456
all 1457
spec 83 364 943
spec 1458 5 1459
spec 1454 114 1460
subst 1452 1446 1418 1461 1450
subst 1420 1446 1434 1451 1462
subst 1420 1434 1422 1445 1463
subst 1420 1422 1415 1432 1464
spec 1315 5 1316
subst 1409 150 1417 1466 1411
subst 1312 1418 1415 1465 1467
subst 1416 1310 1415 1468 1411
* 1435 129
= 1470 1
subst 1471 1422 1415 1432 1445
subst 1309 1434 1415 1472 1451
subst 1309 1415 1310 1469 1473
subst 1309 1310 841 1413 1474
subst 1307 114 195 943 1475
mp 1290 1305 1476
mp 1288 943 1477
intro 1478
gen 1479
mp 1285 1287 1480
intro 1481
dne 1482
mp 370 1282 1483
intro 1484
mp 973 943 1485
intro 1486
gen 1487
mp 886 1281 1488
intro 1489
dne 1490
mp 373 943 1491
mp 883 943 943
intro 1493
intro 1494
mp 895 943 1495
intro 1496
dne 1497
spec 356 1 943
= 446 17
* 446 195
= 1501 222
* 364 17
* 1503 195
= 1504 1293
= 1503 114
imp 1505 1506
* 817 114
* 1508 195
= 1509 223
= 1508 5
imp 1510 1511
all 1512
spec 231 446 943
spec 1513 17 1514
spec 1507 1 1515
* 1503 1
= 1517 359
* 1503 129
= 1519 1
* 150 129
* 148 364
= 1522 1
* 1 364
= 1522 1524
refl 1521
law 1526
subst 1525 150 364 943 1527
subst 1523 914 841 1408 1528
* 114 129
* 5 1530
= 1 1522
* 1417 129
* 836 1
* 17 354
= 1534 1535
spec 1442 114 1443
spec 1536 129 1537
subst 1525 150 1417 1466 1527
subst 1523 1533 1531 1538 1539
subst 1532 1521 1531 1540 1527
* 5 129
* 1542 114
* 831 129
= 1544 1
* 5 436
* 17 914
= 1547 67
= 365 1524
spec 63 129 943
spec 1549 114 1550
refl 1546
law 1552
subst 1548 436 1530 1551 1553
* 831 1
* 17 365
= 1555 1556
spec 1442 129 1443
spec 1557 114 1558
subst 1545 1546 1531 1554 1559
= 1519 1314
spec 1549 5 1550
* 446 114
refl 1563
law 1564
subst 1561 446 1542 1562 1565
subst 1520 1543 1531 1560 1566
subst 1520 1531 1521 1541 1567
subst 1520 1521 841 1529 1568
subst 1518 114 195 943 1569
mp 1502 1516 1570
mp 1500 943 1571
intro 1572
gen 1573
mp 1285 1287 1574
intro 1575
dne 1576
mp 374 1499 1577
intro 1578
mp 358 943 1579
intro 1580
gen 1581
mp 882 1498 1582
intro 1583
dne 1584
mp 377 943 1585
= 365 1542
imp 1587 86
all 1588
= 365 1433
imp 1590 86
all 1591
imp 1592 86
* 5 817
= 365 1594
imp 1595 86
all 1596
imp 1597 86
= 365 817
imp 1599 86
all 1600
imp 1601 86
imp 1165 821
imp 1188 1603
all 1604
imp 1605 86
imp 1602 1606
imp 1607 86
imp 1608 86
imp 1380 1609
imp 1610 86
* 17 1062
= 56 1612
imp 1613 86
all 1614
imp 1615 86
= 56 1435
imp 1617 86
all 1618
imp 1619 86
imp 1620 835
imp 1616 1621
imp 1611 1622
= 1031 1096
imp 1624 86
all 1625
imp 1626 86
= 1031 1062
imp 1628 86
all 1629
imp 1630 86
imp 1188 1165
imp 1220 1632
all 1633
imp 1634 86
imp 1631 1635
imp 1636 86
imp 1637 86
imp 1627 1638
imp 1639 86
* 17 1096
= 56 1641
imp 1642 86
all 1643
imp 1644 86
imp 1616 1620
imp 1645 1646
imp 1640 1647
all 1648
= 359 1127
imp 1650 86
all 1651
imp 1652 86
= 359 1096
imp 1654 86
all 1655
imp 1656 86
v n10
= 56 1658
imp 1659 86
all 1660
imp 1661 86
imp 1220 571
imp 1662 1663
all 1664
imp 1665 86
imp 1657 1666
imp 1667 86
imp 1668 86
imp 1653 1669
imp 1670 86
* 17 1127
= 56 1672
imp 1673 86
all 1674
imp 1675 86
imp 1645 845
imp 1676 1677
imp 1671 1678
all 1679
all 1680
= 359 1658
imp 1682 86
all 1683
imp 1684 86
v n11
= 56 1686
imp 1687 86
all 1688
imp 1689 86
imp 1690 822
all 1691
imp 1692 86
imp 816 1693
imp 1694 86
imp 1695 86
imp 1685 1696
imp 1697 86
* 17 1658
= 56 1699
imp 1700 86
all 1701
imp 1702 86
imp 1703 846
imp 1698 1704
all 1705
all 1706
all 1707
spec 852 364 943
spec 1708 129 1709
spec 1681 114 1710
spec 1649 1 1711
spec 1623 129 1712
mp 1174 1713 943
spec 1427 1 1428
= 1 1006
refl 365
law 1717
subst 1716 365 5 943 1718
subst 453 365 1524 1715 1719
subst 1035 5 1524 1720 943
mp 1598 1714 1721
spec 1591 1 943
spec 1549 1 1550
mp 1315 1723 1724
intro 1725
mp 1593 1722 1726
spec 675 1 943
= 364 195
imp 1729 86
all 1730
imp 974 86
spec 200 129 943
mp 1732 1733 943
= 446 114
= 1501 1293
* 129 195
= 1504 1737
= 1503 129
imp 1738 1739
spec 1513 114 1514
spec 1740 1 1741
= 1517 354
* 1503 817
= 1744 1
* 914 5
* 928 17
= 1747 1
* 1198 5
* 1096 1062
* 1750 17
= 1751 1
* 1062 1006
* 1062 17
* 1096 1754
= 1755 1
* 1062 831
* 114 817
* 1096 1758
= 1759 1
* 1754 364
* 1229 817
= 1762 1426
refl 1761
law 1764
subst 1763 1754 114 943 1765
* 364 1062
* 17 1767
= 1 1762
= 1762 1
* 1612 364
* 114 1096
* 1772 817
= 1773 1
* 1062 364
* 17 1775
* 1096 817
* 114 1777
= 1778 359
* 1 1096
= 1097 1780
spec 63 1062 943
spec 1781 364 1782
refl 1776
law 1784
subst 1779 1775 1767 1783 1785
* 1772 1
* 114 1097
= 1787 1788
* 446 1
* 129 56
= 1790 1791
all 1792
spec 83 17 943
spec 1793 1062 1794
spec 1789 364 1795
subst 1774 1776 1768 1786 1796
spec 1781 17 1782
subst 1763 1754 1612 1798 1765
subst 1770 1771 1768 1797 1799
subst 1769 1761 1768 1800 1765
* 1229 1
* 1096 359
= 1802 1803
* 1127 5
* 1805 1
* 1127 56
= 1806 1807
all 1808
spec 83 1062 943
spec 1809 17 1810
spec 1804 364 1811
subst 1769 1761 1757 1812 1765
subst 1760 1761 1771 1799 1813
subst 1760 1771 1776 1796 1814
subst 1760 1776 1768 1786 1815
subst 1760 1768 1761 1801 1816
subst 1760 1761 1414 1766 1817
= 1755 1097
refl 1753
law 1820
subst 1819 1006 831 943 1821
subst 1756 1757 1414 1818 1822
* 817 1062
* 5 1824
= 1 1755
* 1062 1594
* 1096 1612
= 1828 1
* 5 1198
* 17 1750
= 1831 67
spec 1781 817 1782
refl 1830
law 1834
subst 1832 1198 1824 1833 1835
* 5 1062
* 1837 817
* 1641 1
* 17 1097
= 1839 1840
spec 1442 1062 1443
spec 1841 817 1842
* 1381 817
* 1096 17
* 1845 1062
* 1 1062
= 1846 1847
spec 1781 5 1782
refl 1844
law 1850
subst 1848 1381 1837 1849 1851
= 1 1846
* 1845 1
* 1096 67
= 1854 1855
spec 1809 5 1810
spec 1856 817 1857
subst 1853 1844 1827 1858 1851
subst 1829 1844 1838 1852 1859
subst 1829 1838 1830 1843 1860
subst 1829 1830 1825 1836 1861
= 1063 1847
spec 63 817 943
spec 1863 5 1864
subst 1819 1006 1594 1865 1821
subst 1756 1827 1825 1862 1866
subst 1826 1753 1825 1867 1821
* 1824 5
* 1062 1096
* 1870 17
= 1871 1
* 817 1837
* 1062 1641
= 1874 1
* 1594 1062
* 1612 1
* 17 1063
= 1877 1878
spec 1442 817 1443
spec 1879 1062 1880
* 1006 1062
* 1754 1096
= 1883 1780
refl 1882
law 1885
subst 1884 1006 1594 1865 1886
= 1 1883
* 1754 1
* 1062 67
= 1889 1890
* 1096 5
* 1892 1
* 1096 56
= 1893 1894
all 1895
spec 83 817 943
spec 1896 5 1897
spec 1891 1062 1898
subst 1888 1882 1873 1899 1886
subst 1875 1882 1876 1887 1900
subst 1875 1876 1825 1881 1901
* 817 1381
* 1062 1845
= 1904 1063
refl 1903
law 1906
subst 1905 1381 1837 1849 1907
* 1870 1
* 1062 1097
= 1909 1910
spec 1896 1062 1897
spec 1911 5 1912
subst 1872 1903 1873 1908 1913
subst 1872 1873 1825 1902 1914
* 1 17
= 1751 1916
refl 1749
law 1918
subst 1917 1198 1824 1833 1919
subst 1752 1869 1825 1915 1920
subst 1752 1825 1753 1868 1921
subst 1752 1753 1414 1823 1922
= 1747 1916
imp 1349 974
+ 928 1
= 1926 1750
imp 1927 86
imp 1358 1928
imp 1929 86
imp 1930 86
all 1931
imp 1932 86
imp 1354 1933
imp 1934 86
imp 1925 1935
imp 1936 86
= 1031 1750
imp 1938 86
all 1939
imp 1940 86
* 1127 1096
= 1063 1942
imp 1943 86
all 1944
imp 1945 86
= 817 0
imp 1947 193
= 233 1062
imp 1949 86
all 1950
imp 1951 86
= 7 1096
imp 1953 86
all 1954
imp 1955 86
+ 1381 1
= 1957 1942
imp 1958 86
imp 1956 1959
imp 1960 86
imp 1961 86
all 1962
imp 1963 86
imp 1952 1964
imp 1965 86
imp 1948 1966
imp 1967 86
imp 1968 1938
imp 1946 1969
= 1062 0
imp 1971 193
= 233 1096
imp 1973 86
all 1974
imp 1975 86
= 7 1127
imp 1977 86
all 1978
imp 1979 86
+ 1892 1
= 1981 17
imp 1982 86
imp 1980 1983
imp 1984 86
imp 1985 86
all 1986
imp 1987 86
imp 1976 1988
imp 1989 86
imp 1972 1990
imp 1991 86
imp 1992 1064
imp 1126 1993
all 1994
spec 498 364 943
spec 1995 1198 1996
spec 1970 129 1997
= 1063 1127
imp 1999 86
all 2000
imp 2001 86
= 1063 1805
imp 2003 86
all 2004
imp 2005 86
imp 2002 2006
= 1097 66
imp 2008 86
all 2009
imp 2010 86
imp 1126 2011
all 2012
spec 506 364 943
spec 2013 1062 2014
spec 2007 817 2015
mp 1627 943 943
intro 2017
intro 2018
mp 1639 943 2019
intro 2020
dne 2021
mp 1627 2016 2022
mp 1941 1998 2023
mp 1937 2024 943
refl 1746
law 2026
subst 1924 914 1198 2025 2027
subst 1748 1749 1414 1923 2028
* 129 364
* 5 2030
= 1 1747
* 2030 5
* 364 817
* 2034 17
= 2035 1
* 129 1433
* 364 1435
= 2038 1
* 1542 364
spec 1557 364 1558
* 446 364
= 1744 1426
refl 2042
law 2044
subst 2043 446 1542 1562 2045
= 1 1744
* 364 67
= 1517 2048
* 1006 1
* 817 56
= 2050 2051
all 2052
spec 83 129 943
spec 2053 5 2054
spec 2049 364 2055
subst 2047 2042 2037 2056 2045
subst 2039 2042 2040 2046 2057
subst 2039 2040 2031 2041 2058
* 129 620
* 364 1291
= 2061 365
refl 2060
law 2063
subst 2062 620 1433 1448 2064
* 2034 1
* 364 1031
= 2066 2067
spec 2053 364 2054
spec 2068 5 2069
subst 2036 2060 2037 2065 2070
subst 2036 2037 2031 2059 2071
spec 1427 129 1428
subst 1924 914 2030 2073 2027
subst 1748 2033 2031 2072 2074
subst 2032 1746 2031 2075 2027
subst 1745 2040 2031 2041 2046
subst 1745 2031 1746 2076 2077
subst 1745 1746 1414 2029 2078
subst 1743 364 195 943 2079
mp 1736 1742 2080
mp 1735 943 2081
intro 2082
gen 2083
mp 1731 1734 2084
intro 2085
dne 2086
mp 360 1728 2087
intro 2088
mp 677 943 2089
intro 2090
gen 2091
mp 1589 1727 2092
intro 2093
dne 2094
mp 363 943 2095
intro 2096
gen 2097
mp 368 943 2098
intro 2099
dne 2100
intro 2101
intro 2102
gen 2103
mp 389 1586 2104
intro 2105
mp 392 1492 2106
intro 2107
mp 395 943 2108
intro 2109
= 1 5
= 865 436
imp 2112 86
imp 863 2113
imp 2114 86
imp 2115 86
all 2116
imp 2117 86
imp 859 2118
imp 2119 86
imp 855 2120
imp 2121 86
= 865 914
imp 2123 86
imp 863 2124
imp 2125 86
imp 2126 86
all 2127
imp 2128 86
imp 859 2129
imp 2130 86
imp 855 2131
imp 2132 86
imp 2133 193
spec 878 293 943
spec 2134 1 2135
imp 193 283
* 5 17
+ 2138 1
= 2139 914
imp 2140 86
imp 405 2141
imp 2142 86
imp 2143 86
all 2144
imp 2145 86
imp 237 2146
imp 2147 86
imp 2137 2148
imp 2149 86
subst 2150 5 0 943 943
mp 2122 2136 2151
refl 1
law 2153
subst 2111 1 0 2152 2154
= 359 0
imp 2156 86
all 2157
imp 2158 86
imp 373 343
imp 369 2160
all 2161
imp 2162 86
imp 2159 2163
imp 2164 86
= 354 0
imp 2166 86
all 2167
imp 2168 86
spec 94 114 943
mp 2169 943 2170
spec 94 17 943
mp 2159 943 2172
imp 1005 1068
imp 335 369
imp 973 2175
all 2176
spec 792 17 943
spec 2177 129 2178
spec 2174 1 2179
mp 812 2180 1026
mp 369 2181 943
subst 349 17 0 943 2182
intro 2183
intro 2184
gen 2185
mp 2162 2173 2186
intro 2187
mp 2165 2171 2188
intro 2189
subst 1044 0 1 2155 2190
mp 395 943 2191
intro 2192
mp 1269 2110 2193
intro 2194
dne 2195
intro 2196
intro 2197
gen 2198
gen 2199
gen 2200
gen 2201
mp 913 1268 2202
intro 2203
mp 855 943 943
intro 2205
intro 2206
mp 875 943 2207
intro 2208
dne 2209
refl 0
law 2211
mp 854 2210 2212
intro 2213
gen 2214
gen 2215
mp 879 2204 2216
intro 2217
= 56 1758
imp 2219 86
all 2220
imp 2221 86
= 56 1414
imp 2223 86
all 2224
imp 2225 86
* 129 1062
= 56 2227
imp 2228 86
all 2229
imp 2230 86
* 129 817
= 56 2232
imp 2233 86
all 2234
imp 2235 86
imp 2236 349
imp 2231 2237
all 2238
imp 2239 86
imp 2226 2240
imp 2241 86
imp 2242 86
imp 2222 2243
imp 2244 86
imp 2245 86
all 2246
* 364 1096
= 56 2248
imp 2249 86
all 2250
imp 2251 86
imp 2252 572
all 2253
imp 2254 86
imp 349 2255
imp 2256 86
imp 2257 86
imp 2231 2258
imp 2259 86
imp 2260 86
all 2261
imp 2262 86
spec 787 1542 943
spec 2263 1417 2264
= 67 1530
imp 2266 86
all 2267
imp 2268 86
= 359 1414
imp 2270 86
all 2271
imp 2272 86
= 359 1758
imp 2274 86
all 2275
imp 2276 86
mp 2242 943 943
intro 2278
intro 2279
mp 2244 943 2280
intro 2281
dne 2282
mp 2239 943 943
intro 2284
intro 2285
mp 2241 2283 2286
intro 2287
dne 2288
spec 2238 17 2289
= 831 831
spec 2275 364 943
refl 831
law 2293
mp 2291 2292 2294
intro 2295
mp 2277 2290 2296
= 836 836
spec 2271 129 943
refl 836
law 2300
mp 2298 2299 2301
intro 2302
mp 2273 2297 2303
= 359 2030
imp 2305 86
all 2306
imp 2307 86
= 67 2030
imp 2309 86
all 2310
imp 2311 86
imp 377 373
imp 677 2313
spec 2177 5 2178
spec 2314 1530 2315
= 359 2232
imp 2317 86
all 2318
imp 2319 86
= 359 2227
imp 2321 86
all 2322
imp 2323 86
= 56 1767
imp 2325 86
all 2326
imp 2327 86
imp 2328 567
imp 2252 2329
= 67 2232
imp 2331 86
all 2332
imp 2333 86
all 2330
imp 2335 86
imp 2334 2336
= 67 2227
imp 2338 86
all 2339
imp 2340 86
imp 2337 86
imp 2342 86
imp 2341 2343
mp 2342 943 943
intro 2345
intro 2346
mp 2344 943 2347
intro 2348
dne 2349
mp 2335 943 943
intro 2351
intro 2352
mp 2337 2350 2353
intro 2354
dne 2355
spec 2330 17 2356
mp 2324 2357 943
mp 2320 2358 943
mp 363 2316 2359
= 56 2034
imp 2361 86
all 2362
imp 2363 86
= 1517 620
imp 2365 86
all 2366
imp 2367 86
imp 335 2368
= 1306 1006
imp 2370 86
all 2371
imp 2372 86
imp 335 2373
all 2374
spec 801 114 943
spec 2375 1 2376
spec 2369 129 2377
mp 1608 943 943
intro 2379
intro 2380
mp 1610 943 2381
intro 2382
dne 2383
mp 1605 943 943
intro 2385
intro 2386
mp 1607 2384 2387
intro 2388
dne 2389
spec 1604 1 2390
= 1790 2227
imp 2392 86
all 2393
imp 2394 86
imp 739 86
imp 2368 335
imp 1732 2397
imp 1349 86
imp 2373 335
imp 2399 2400
all 2401
spec 807 114 943
spec 2402 1 2403
spec 2398 817 2404
mp 2396 2405 943
= 1 446
refl 359
law 2408
subst 2407 359 5 943 2409
mp 2341 943 943
intro 2411
intro 2412
mp 2344 943 2413
intro 2414
dne 2415
subst 2252 5 359 2410 2416
mp 2395 2406 2417
mp 1165 2391 2418
= 1790 2232
imp 2420 86
all 2421
imp 2422 86
spec 2398 364 2404
mp 2396 2424 943
mp 2334 943 943
intro 2426
intro 2427
mp 2337 2350 2428
intro 2429
dne 2430
subst 2328 5 359 2410 2431
mp 2423 2425 2432
mp 821 2419 2433
mp 690 2378 2434
subst 2364 359 5 943 2435
mp 2312 2360 2436
mp 2308 943 2437
intro 2438
gen 2439
mp 376 2304 2440
intro 2441
dne 2442
mp 2269 943 2443
intro 2444
gen 2445
mp 2247 2265 2446
intro 2447
dne 2448
mp 845 943 2449
intro 2450
= 1 841
* 1 114
= 2453 0
refl 5
law 2455
subst 542 5 0 943 2456
spec 49 17 943
subst 2454 0 5 2457 2458
refl 2138
law 2460
subst 2452 2138 0 2459 2461
spec 94 1 943
subst 335 0 2138 2462 2463
mp 845 943 2464
intro 2465
mp 1269 2451 2466
intro 2467
dne 2468
intro 2469
intro 2470
intro 2471
gen 2472
gen 2473
gen 2474
gen 2475
gen 2476
mp 853 2218 2477
intro 2478
spec 361 1 943
= 129 195
imp 2481 86
all 2482
spec 200 114 943
mp 2396 2484 943
= 150 17
* 150 195
= 2487 222
* 148 195
= 2489 1293
= 148 114
imp 2490 2491
* 1421 195
= 2493 223
= 1421 5
imp 2494 2495
all 2496
spec 231 150 943
spec 2497 17 2498
spec 2492 1 2499
* 148 1
= 2501 359
* 436 5
* 914 17
= 2504 1
spec 1549 17 1550
subst 2505 148 836 2506 943
= 1 2504
* 1530 5
* 2030 17
= 2510 1
* 114 1542
* 129 831
= 2513 1
* 129 67
= 2501 2515
* 620 1
* 364 56
= 2517 2518
all 2519
spec 83 114 943
spec 2520 5 2521
spec 2516 129 2522
subst 1532 1521 2512 2523 1527
subst 2514 1521 1533 1539 2524
subst 2514 1533 1531 1538 2525
* 114 446
* 129 1503
= 2528 354
refl 2527
law 2530
subst 2529 446 1542 1562 2531
* 2030 1
* 129 365
= 2533 2534
spec 2520 129 2521
spec 2535 5 2536
subst 2511 2527 2512 2532 2537
subst 2511 2512 1531 2526 2538
= 2504 1916
refl 2503
law 2541
subst 2540 436 1530 1551 2542
subst 2505 2509 1531 2539 2543
subst 2508 2503 1531 2544 2542
subst 1523 1531 2503 2545 1540
subst 1523 2503 836 2507 2546
subst 2502 129 195 943 2547
mp 2488 2500 2548
mp 2486 943 2549
intro 2550
gen 2551
mp 2483 2485 2552
intro 2553
dne 2554
mp 332 2480 2555
intro 2556
mp 363 943 2557
intro 2558
gen 2559
mp 797 943 2560
intro 2561
dne 2562
intro 2563
intro 2564
gen 2565
gen 2566
gen 2567
mp 808 2479 2568
intro 2569
* 436 1
= 2571 148
imp 2572 86
all 2573
imp 2574 86
spec 2573 1 943
= 2503 1
* 114 67
* 129 150
= 2579 354
refl 2578
law 2581
subst 2580 67 5 943 2582
* 1 841
= 1 2579
= 2579 1
* 114 1916
* 129 1417
= 2588 1
* 1 293
= 1546 56
refl 2590
law 2592
subst 2591 293 841 1317 2593
* 2453 17
* 1542 1
* 5 354
= 2596 2597
spec 83 1 943
spec 82 114 2599
spec 2598 17 2600
* 359 17
= 1563 2453
spec 1315 1 1316
refl 2602
law 2605
subst 2603 359 2453 2604 2606
= 1 1563
spec 2520 1 2521
spec 1792 17 2609
subst 2608 2602 2587 2610 2606
subst 2589 2602 2595 2607 2611
subst 2589 2595 2590 2601 2612
subst 2589 2590 2584 2594 2613
= 359 2453
spec 63 17 943
spec 2615 1 2616
subst 2580 67 1916 2617 2582
subst 2586 2587 2584 2614 2618
subst 2585 2578 2584 2619 2582
* 841 1
= 2509 1
* 17 2453
= 2512 1
* 1916 114
* 1417 1
* 5 359
= 2626 2627
spec 82 17 2599
spec 2628 114 2629
* 67 114
= 1521 1314
refl 2631
law 2633
subst 2632 67 1916 2617 2634
= 1 1521
spec 1793 1 1794
spec 1441 114 2637
subst 2636 2631 2623 2638 2634
subst 2624 2631 2625 2635 2639
subst 2624 2625 2584 2630 2640
* 17 359
= 2527 359
refl 2642
law 2644
subst 2643 359 2453 2604 2645
* 1530 1
* 114 354
= 2647 2648
spec 1793 114 1794
spec 2649 1 2650
subst 2622 2642 2623 2646 2651
subst 2622 2623 2584 2641 2652
= 2503 61
refl 794
law 2655
subst 2654 293 841 1317 2656
subst 2577 2621 2584 2653 2657
subst 2577 2584 2578 2620 2658
subst 2577 2578 150 2583 2659
mp 795 2576 2660
intro 2661
mp 2575 943 2662
intro 2663
gen 2664
mp 334 943 2665
intro 2666
dne 2667
intro 2668
gen 2669
gen 2670
gen 2671
mp 802 2570 2672
intro 2673
= 1791 17
spec 1059 56 943
* 364 66
= 2677 1
* 1503 5
= 2679 1
= 2679 61
refl 1790
law 2682
subst 2681 446 114 943 2683
subst 2680 359 17 943 2684
= 1 2679
spec 2049 1 2055
subst 2686 1790 1791 2687 2683
subst 2678 1790 17 2685 2688
mp 2675 2676 2689
intro 2690
mp 1061 943 2691
intro 2692
gen 2693
mp 362 943 2694
intro 2695
dne 2696
mp 358 943 2697
intro 2698
gen 2699
mp 362 943 2700
intro 2701
dne 2702
intro 2703
intro 2704
gen 2705
gen 2706
gen 2707
mp 793 2674 2708
intro 2709
= 25 17
imp 2711 86
all 2712
imp 2713 86
= 115 114
imp 2715 86
all 2716
imp 2717 86
imp 690 572
all 2719
imp 2720 86
imp 349 2721
imp 2722 86
imp 2723 86
imp 571 2724
imp 2725 86
imp 2726 86
all 2727
imp 2728 86
imp 2718 2729
= 25 129
imp 2731 86
all 2732
imp 2733 86
imp 2734 782
all 2735
spec 785 5 943
spec 2736 5 2737
spec 2730 1 2738
spec 99 5 943
mp 2714 2739 2740
gen 2741
gen 2742
mp 788 2710 2743
intro 2744
= 25 245
imp 2746 86
all 2747
imp 2748 86
imp 2749 782
all 2750
all 2751
imp 785 2752
all 2753
= 25 0
imp 2755 86
all 2756
imp 2757 86
imp 2758 782
all 2759
all 2760
ind 785
imp 567 513
all 2763
imp 2764 86
imp 89 2765
imp 2766 86
imp 2767 86
imp 349 2768
imp 2769 86
spec 780 1 943
= 67 17
imp 2772 86
all 2773
imp 2774 86
imp 567 567
imp 349 2776
all 2777
imp 2778 86
imp 2775 2779
imp 2780 86
imp 2781 86
imp 335 2782
imp 2783 86
spec 511 5 943
mp 2758 2785 943
subst 542 5 0 2786 2456
spec 521 1 943
subst 2784 0 5 2787 2788
mp 2770 2771 2789
intro 2790
intro 2791
gen 2792
gen 2793
mp 2761 2762 2794
imp 282 2111
= 525 17
imp 2797 86
all 2798
imp 2799 86
imp 2800 86
imp 267 2801
imp 2802 86
imp 288 2803
imp 2804 86
imp 2796 2805
imp 2806 86
imp 2807 86
all 2808
spec 559 1 943
spec 558 5 2810
imp 769 86
all 2812
imp 2813 86
imp 707 86
all 2815
= 8 129
imp 2817 86
all 2818
imp 2819 86
= 25 364
imp 2821 86
all 2822
imp 2823 86
imp 2824 782
= 25 817
imp 2826 86
all 2827
imp 2828 86
imp 2829 782
all 2830
spec 2831 1 943
spec 2825 17 2832
= 7 409
imp 2834 86
all 2835
imp 2836 86
spec 562 1 943
spec 561 114 2838
= 115 409
imp 2840 86
all 2841
imp 2842 86
= 130 5
imp 2844 86
all 2845
imp 2846 86
imp 2847 188
imp 749 2848
= 431 17
imp 2850 86
all 2851
imp 2852 86
= 431 5
imp 2854 86
all 2855
imp 2856 86
imp 110 2857
imp 2853 2858
all 2859
spec 127 195 943
spec 2860 17 2861
spec 2849 245 2862
mp 2804 943 943
intro 2864
intro 2865
mp 2806 943 2866
intro 2867
dne 2868
= 0 17
imp 2870 86
= 2 114
imp 2872 86
all 2873
imp 2874 86
= 0 1
imp 2876 86
imp 2877 237
imp 104 2878
spec 212 0 943
spec 2879 17 2880
spec 104 17 943
mp 2875 2881 2882
subst 193 0 17 943 2212
mp 282 943 2884
intro 2885
mp 2871 2883 2886
mp 288 2869 2887
mp 267 943 943
intro 2889
intro 2890
mp 2802 2888 2891
intro 2892
dne 2893
mp 267 2863 2894
mp 2843 2895 943
mp 2837 2839 2896
mp 2820 2833 2897
imp 821 691
all 2899
imp 2900 86
imp 571 2901
imp 2902 86
imp 2903 86
imp 690 2904
imp 2905 86
imp 2906 86
all 2907
imp 2908 86
spec 2907 1 943
= 17 114
imp 974 2911
+ 365 114
= 2913 129
imp 2914 86
all 2915
imp 2916 86
imp 2917 86
imp 435 2918
imp 2919 86
imp 979 2920
imp 2921 86
imp 2912 2922
imp 2923 86
imp 821 349
imp 571 2925
all 2926
imp 2927 86
imp 690 2928
imp 2929 86
imp 2930 86
imp 567 2931
imp 2932 86
imp 2933 2906
imp 2924 2934
= 5 129
imp 1349 2936
= 171 817
imp 2938 86
all 2939
imp 2940 86
+ 1031 17
= 2942 364
imp 2943 86
all 2944
imp 2945 86
imp 2946 86
imp 2941 2947
imp 2948 86
imp 1354 2949
imp 2950 86
imp 2937 2951
imp 2952 86
imp 1165 349
imp 567 2954
all 2955
imp 2956 86
imp 821 2957
imp 2958 86
imp 2959 86
imp 349 2960
imp 2961 86
imp 1165 2925
all 2963
imp 2964 86
imp 690 2965
imp 2966 86
imp 2967 86
imp 821 2968
imp 2969 86
imp 2962 2970
imp 2953 2971
all 2972
imp 1947 740
= 171 1062
imp 2975 86
all 2976
imp 2977 86
+ 1063 17
= 2979 114
imp 2980 86
all 2981
imp 2982 86
imp 2983 86
imp 2978 2984
imp 2985 86
imp 1952 2986
imp 2987 86
imp 2974 2988
imp 2989 86
imp 1188 349
imp 567 2991
all 2992
imp 2993 86
imp 1165 2994
imp 2995 86
imp 2996 86
imp 349 2997
imp 2998 86
imp 1188 581
all 3000
imp 3001 86
imp 567 3002
imp 3003 86
imp 3004 86
imp 1165 3005
imp 3006 86
imp 2999 3007
imp 2990 3008
all 3009
all 3010
spec 774 114 943
spec 3011 17 3012
spec 2973 5 3013
spec 2935 1 3014
mp 761 3015 943
mp 707 3016 943
mp 769 2910 3017
intro 3018
mp 2909 943 3019
intro 3020
gen 3021
mp 2816 2898 3022
intro 3023
dne 3024
mp 2814 943 3025
intro 3026
gen 3027
mp 2809 2811 3028
intro 3029
dne 3030
mp 782 943 3031
intro 3032
subst 2784 0 5 2457 2788
mp 2770 2771 3034
intro 3035
mp 782 943 3036
intro 3037
mp 1269 3033 3038
intro 3039
dne 3040
intro 3041
gen 3042
gen 3043
intro 3044
gen 3045
mp 2754 2795 3046
mp 786 2745 3047
intro 3048
imp 690 2925
all 3050
imp 3051 86
imp 690 3052
imp 3053 86
imp 3054 86
imp 571 3055
imp 3056 86
imp 3057 2906
imp 821 572
all 3059
imp 3060 86
imp 349 3061
imp 3062 86
imp 3063 86
imp 690 3064
imp 3065 86
imp 567 2925
all 3067
imp 3068 86
imp 690 3069
imp 3070 86
imp 3071 86
imp 349 3072
imp 3073 86
imp 3066 3074
all 3075
spec 592 17 943
spec 3076 114 3077
spec 3058 1 3078
+ 129 365
= 630 3080
imp 3081 86
all 3082
imp 3083 86
imp 3084 86
all 3085
imp 3086 86
+ 129 1006
+ 364 1031
= 3088 3089
imp 3090 86
all 3091
imp 3092 86
imp 3093 86
all 3094
imp 3095 86
imp 2933 3057
imp 3096 3097
+ 364 1381
+ 114 1063
= 3099 3100
imp 3101 86
all 3102
imp 3103 86
imp 3104 86
all 3105
imp 3106 86
imp 690 2954
all 3108
imp 3109 86
imp 821 3110
imp 3111 86
imp 3112 86
imp 571 3113
imp 3114 86
imp 3115 2962
imp 3107 3116
all 3117
+ 129 1892
+ 114 1097
= 3119 3120
imp 3121 86
all 3122
imp 3123 86
imp 3124 86
all 3125
imp 3126 86
imp 571 2991
all 3128
imp 3129 86
imp 1165 3130
imp 3131 86
imp 3132 86
imp 567 3133
imp 3134 86
imp 3135 2999
imp 3127 3136
all 3137
all 3138
spec 712 114 943
spec 3139 5 3140
spec 3118 17 3141
spec 3098 1 3142
imp 974 523
+ 365 5
= 3145 129
imp 3146 86
all 3147
imp 3148 86
imp 3149 86
imp 445 3150
imp 3151 86
imp 979 3152
imp 3153 86
imp 3144 3154
imp 3155 86
+ 17 1006
= 3157 3089
imp 3158 86
all 3159
imp 3160 86
imp 3161 86
all 3162
imp 3163 86
imp 3156 3164
= 1 129
imp 283 3166
= 544 364
imp 3168 86
all 3169
imp 3170 86
imp 3171 86
imp 405 3172
imp 3173 86
imp 315 3174
imp 3175 86
imp 3167 3176
imp 3177 86
+ 817 359
= 608 3179
imp 3180 86
all 3181
imp 3182 86
imp 3183 86
all 3184
imp 3185 86
imp 3178 3186
all 3187
spec 737 17 943
spec 3188 114 3189
spec 3165 5 3190
mp 761 3191 943
mp 3087 3143 3192
mp 707 3193 943
mp 699 3079 3194
intro 3195
intro 3196
gen 3197
gen 3198
gen 3199
gen 3200
mp 775 3049 3201
intro 3202
imp 477 86
all 3204
= 268 364
imp 3206 86
imp 267 3207
imp 3208 86
imp 3209 86
all 3210
imp 3211 86
imp 315 3212
imp 3213 86
imp 311 3214
imp 3215 86
imp 3216 86
all 3217
imp 3218 86
spec 323 17 943
spec 3219 5 3220
+ 364 354
= 652 3222
imp 3223 86
all 3224
imp 3225 86
imp 3226 86
all 3227
imp 3228 86
spec 3227 1 943
+ 5 67
* 17 0
+ 114 3232
= 3231 3233
spec 729 0 943
= 608 1
+ 150 17
= 3237 1
* 114 0
+ 129 3239
= 1 3240
= 3240 1
+ 114 0
add0 114
law 3244
= 3240 130
mul0 17
law 3247
refl 3233
law 3249
subst 3246 3232 0 3248 3250
subst 3242 3243 114 3245 3251
subst 3241 3233 114 3252 3250
= 5 114
imp 282 3254
= 171 114
imp 3256 86
all 3257
imp 3258 86
+ 359 17
= 3260 129
imp 3261 86
all 3262
imp 3263 86
imp 3264 86
imp 3259 3265
imp 3266 86
imp 288 3267
imp 3268 86
imp 3255 3269
imp 3270 86
imp 739 283
= 149 364
imp 3273 86
imp 445 3274
imp 3275 86
imp 3276 86
all 3277
imp 3278 86
imp 745 3279
imp 3280 86
imp 3272 3281
imp 3282 86
imp 739 3166
+ 354 5
= 3285 364
imp 3286 86
all 3287
imp 3288 86
imp 3289 86
imp 292 3290
imp 3291 86
imp 745 3292
imp 3293 86
imp 3284 3294
imp 3295 86
imp 3296 467
imp 3283 3297
imp 974 283
+ 1503 1
= 3300 817
imp 3301 86
imp 983 3302
imp 3303 86
imp 3304 86
all 3305
imp 3306 86
imp 979 3307
imp 3308 86
imp 3299 3309
imp 3310 86
= 1 364
imp 974 3312
= 3145 817
imp 3314 86
all 3315
imp 3316 86
imp 3317 86
imp 445 3318
imp 3319 86
imp 979 3320
imp 3321 86
imp 3313 3322
imp 3323 86
imp 3324 448
imp 3311 3325
all 3326
= 294 1062
imp 3328 86
imp 292 3329
imp 3330 86
imp 3331 86
all 3332
imp 3333 86
imp 288 3334
imp 3335 86
imp 284 3336
imp 3337 86
= 1 817
imp 282 3339
= 525 1062
imp 3341 86
all 3342
imp 3343 86
imp 3344 86
imp 267 3345
imp 3346 86
imp 288 3347
imp 3348 86
imp 3340 3349
imp 3350 86
= 268 817
imp 3351 3352
imp 3338 3353
all 3354
all 3355
spec 725 114 943
spec 3356 17 3357
spec 3327 1 3358
spec 3298 5 3359
mp 477 3360 943
mp 3271 3361 943
subst 3238 114 3233 3253 3362
+ 1916 5
= 1 3237
= 3237 42
refl 544
law 3367
subst 3366 67 1916 2617 3368
subst 3365 544 3364 3369 3368
+ 5 1916
= 25 42
spec 15 5 943
spec 3372 1916 3373
= 608 25
refl 3231
law 3376
subst 3375 67 1916 2617 3377
subst 3236 3371 3364 3374 3378
subst 3236 3364 544 3370 3379
subst 3236 544 3233 3363 3380
mp 3234 3235 3381
intro 3382
mp 731 3230 3383
intro 3384
mp 3229 943 3385
intro 3386
gen 3387
mp 3205 3221 3388
intro 3389
dne 3390
intro 3391
gen 3392
gen 3393
gen 3394
mp 738 3203 3395
intro 3396
= 1320 364
imp 3398 86
imp 445 3399
imp 3400 86
imp 3401 86
all 3402
imp 3403 86
imp 745 3404
imp 3405 86
imp 1319 3406
imp 3407 86
imp 3296 298
imp 3408 3409
imp 745 3410
imp 3324 451
imp 3311 3412
imp 979 3413
all 3414
imp 3352 86
imp 267 3416
imp 3417 86
imp 3351 3418
imp 3338 3419
imp 288 3420
all 3421
all 3422
spec 719 114 943
spec 3423 17 3424
spec 3415 5 3425
spec 3411 1 3426
mp 288 3427 2887
mp 305 3428 943
mp 536 3429 943
mp 269 943 943
intro 3431
intro 3432
mp 271 3430 3433
intro 3434
dne 3435
mp 269 943 3436
intro 3437
+ 293 5
= 3439 1
mp 524 943 943
intro 3441
intro 3442
mp 535 943 3443
intro 3444
dne 3445
mp 282 3446 943
spec 3 1 943
= 3439 13
spec 49 5 943
= 293 1916
subst 3451 17 0 943 1253
subst 947 864 0 3450 3452
refl 268
law 3454
subst 3449 66 0 3453 3455
subst 3440 2 1 3448 3456
subst 3440 1 114 3447 3457
mp 269 943 3458
intro 3459
mp 803 3438 3460
intro 3461
dne 3462
intro 3463
intro 3464
gen 3465
gen 3466
gen 3467
gen 3468
mp 726 3397 3469
intro 3470
mp 302 943 943
intro 3472
intro 3473
mp 304 943 3474
intro 3475
dne 3476
mp 288 3477 943
= 3439 129
imp 3479 86
imp 749 3480
imp 3481 86
= 750 364
imp 3483 86
all 3484
imp 3485 86
imp 3486 86
imp 749 3487
imp 3488 86
imp 435 3484
imp 3490 86
+ 914 1
= 3492 817
imp 3493 86
imp 983 3494
imp 3495 86
= 114 1
imp 740 86
imp 3497 3498
= 171 364
imp 3500 86
all 3501
imp 3502 86
+ 436 5
= 3504 364
imp 3505 86
imp 3503 3506
imp 3507 86
= 431 817
imp 3509 86
all 3510
imp 3511 86
+ 914 17
= 3513 817
imp 3514 86
imp 3512 3515
imp 3516 86
= 984 817
imp 3518 86
imp 983 3519
imp 3520 86
= 129 5
imp 3522 454
imp 3523 86
imp 3521 3524
imp 3517 3525
= 410 1062
imp 3527 86
all 3528
imp 3529 86
+ 928 114
= 3531 1062
imp 3532 86
imp 3530 3533
imp 3534 86
= 1359 1062
imp 3536 86
imp 1358 3537
imp 3538 86
= 364 5
imp 3497 86
imp 3540 3541
imp 3542 86
imp 3539 3543
imp 3535 3544
all 3545
= 431 1096
imp 3547 86
all 3548
imp 3549 86
+ 1198 17
= 3551 1096
imp 3552 86
imp 3550 3553
imp 3554 86
= 1957 1096
imp 3556 86
imp 1956 3557
imp 3558 86
= 817 5
imp 3560 454
imp 3561 86
imp 3559 3562
imp 3555 3563
all 3564
all 3565
= 431 1127
imp 3567 86
all 3568
imp 3569 86
+ 1229 17
= 3571 1127
imp 3572 86
imp 3570 3573
imp 3574 86
= 1981 1127
imp 3576 86
imp 1980 3577
imp 3578 86
imp 3579 456
imp 3575 3580
all 3581
all 3582
all 3583
= 437 1658
imp 3585 86
imp 435 3586
imp 3587 86
= 447 1658
imp 3589 86
imp 445 3590
imp 3591 86
imp 3592 456
imp 3588 3593
all 3594
all 3595
all 3596
all 3597
spec 463 364 943
spec 3598 129 3599
spec 3584 114 3600
spec 3566 5 3601
spec 3546 1 3602
spec 3526 17 3603
mp 3508 3604 943
mp 3491 3605 943
mp 740 943 943
intro 3607
intro 3608
mp 3499 3606 3609
intro 3610
dne 3611
subst 3496 5 17 3612 943
intro 3613
mp 435 943 943
mp 3483 3615 943
intro 3616
mp 3491 3614 3617
mp 441 943 3618
intro 3619
gen 3620
mp 3485 943 3621
intro 3622
dne 3623
intro 3624
mp 3486 943 943
intro 3626
intro 3627
mp 3488 943 3628
intro 3629
dne 3630
mp 3486 3625 3631
intro 3632
mp 749 943 943
intro 3634
intro 3635
mp 3488 943 3636
intro 3637
dne 3638
mp 749 3633 3639
intro 3640
imp 739 2936
imp 745 3489
imp 3643 86
imp 3642 3644
mp 3643 943 943
intro 3646
intro 3647
mp 3645 943 3648
intro 3649
dne 3650
mp 745 3651 943
mp 3489 3641 3652
intro 3653
mp 295 943 943
intro 3655
intro 3656
mp 297 943 3657
intro 3658
dne 3659
mp 295 3654 3660
intro 3661
mp 292 943 943
intro 3663
intro 3664
mp 297 943 3665
intro 3666
dne 3667
mp 292 3662 3668
intro 3669
mp 298 3670 943
mp 3482 943 3671
intro 3672
gen 3673
mp 300 3478 3674
intro 3675
dne 3676
intro 3677
intro 3678
intro 3679
gen 3680
gen 3681
gen 3682
gen 3683
mp 720 3471 3684
intro 3685
+ 114 66
+ 0 67
= 3687 3688
imp 3689 86
all 3690
imp 3691 86
imp 3692 86
all 3693
imp 3694 86
spec 618 1 943
spec 617 5 3696
+ 129 66
= 3698 3688
imp 3699 86
all 3700
imp 3701 86
imp 3702 86
all 3703
imp 3704 86
+ 129 67
= 3687 3706
imp 3707 86
all 3708
imp 3709 86
imp 3710 86
all 3711
imp 3712 86
+ 129 150
+ 364 359
= 3714 3715
imp 3716 86
all 3717
imp 3718 86
imp 3719 86
all 3720
imp 3721 86
+ 364 150
+ 17 359
= 3723 3724
imp 3725 86
all 3726
imp 3727 86
imp 3728 86
all 3729
imp 3730 86
= 3714 3724
imp 3732 86
all 3733
imp 3734 86
imp 3735 86
all 3736
imp 3737 86
imp 3731 3738
imp 3722 3739
+ 364 446
= 3741 662
imp 3742 86
all 3743
imp 3744 86
imp 3745 86
all 3746
imp 3747 86
= 3741 653
imp 3749 86
all 3750
imp 3751 86
imp 3752 86
all 3753
imp 3754 86
imp 660 3755
imp 3748 3756
all 3757
spec 650 1 943
spec 649 5 3759
spec 3758 17 3760
spec 3740 0 3761
+ 114 67
= 3698 3763
imp 3764 86
all 3765
imp 3766 86
imp 3767 86
all 3768
imp 3769 86
= 608 3715
imp 3771 86
all 3772
imp 3773 86
imp 3774 86
all 3775
imp 3776 86
imp 3731 3777
spec 672 1 943
spec 671 17 3779
spec 3778 5 3780
= 67 364
imp 3782 86
all 3783
imp 3784 86
+ 364 1006
+ 17 1031
= 3786 3787
imp 3788 86
all 3789
imp 3790 86
imp 3791 86
all 3792
imp 3793 86
imp 3794 3731
imp 3785 3795
= 359 817
imp 3797 86
all 3798
imp 3799 86
+ 114 1381
+ 17 1063
= 3801 3802
imp 3803 86
all 3804
imp 3805 86
imp 3806 86
all 3807
imp 3808 86
imp 3809 660
imp 3800 3810
all 3811
spec 682 1 943
spec 681 114 3813
spec 3812 17 3814
spec 3796 5 3815
mp 696 943 943
intro 3817
intro 3818
mp 698 943 3819
intro 3820
dne 3821
mp 571 943 943
intro 3823
intro 3824
mp 695 3822 3825
intro 3826
dne 3827
mp 571 3816 3828
mp 629 3829 943
mp 3770 3781 3830
mp 3713 3762 3831
spec 685 1 943
spec 684 17 3833
mp 567 943 943
intro 3835
intro 3836
mp 698 943 3837
intro 3838
dne 3839
mp 567 3834 3840
mp 3705 3832 3841
mp 3695 3697 3842
mp 349 943 3843
mp 571 943 3828
imp 821 567
imp 690 3846
all 3847
imp 3848 86
imp 3785 3849
imp 3850 86
imp 3851 86
imp 883 3852
mp 3851 943 943
intro 3854
intro 3855
mp 3853 943 3856
intro 3857
dne 3858
mp 3848 943 943
intro 3860
intro 3861
mp 3850 3859 3862
intro 3863
dne 3864
spec 3847 1 3865
+ 364 66
= 3867 3688
imp 3868 86
all 3869
imp 3870 86
imp 3871 86
all 3872
imp 3873 86
spec 617 114 3696
= 3867 3706
imp 3876 86
all 3877
imp 3878 86
imp 3879 86
all 3880
imp 3881 86
+ 817 150
= 3883 3715
imp 3884 86
all 3885
imp 3886 86
imp 3887 86
all 3888
imp 3889 86
= 3883 3724
imp 3891 86
all 3892
imp 3893 86
imp 3894 86
all 3895
imp 3896 86
imp 3731 3897
imp 3890 3898
+ 1062 446
= 3900 662
imp 3901 86
all 3902
imp 3903 86
imp 3904 86
all 3905
imp 3906 86
= 3900 653
imp 3908 86
all 3909
imp 3910 86
imp 3911 86
all 3912
imp 3913 86
imp 660 3914
imp 3907 3915
all 3916
spec 649 114 3759
spec 3917 17 3918
spec 3899 0 3919
+ 364 67
= 3698 3921
imp 3922 86
all 3923
imp 3924 86
imp 3925 86
all 3926
imp 3927 86
spec 3778 114 3780
= 3099 3802
imp 3930 86
all 3931
imp 3932 86
imp 3933 86
all 3934
imp 3935 86
imp 3936 3731
imp 1184 3937
= 359 1062
imp 3939 86
all 3940
imp 3941 86
+ 114 1892
+ 17 1097
= 3943 3944
imp 3945 86
all 3946
imp 3947 86
imp 3948 86
all 3949
imp 3950 86
imp 3951 660
imp 3942 3952
all 3953
spec 681 129 3813
spec 3954 17 3955
spec 3938 114 3956
mp 690 3957 943
+ 129 1031
= 3786 3959
imp 3960 86
all 3961
imp 3962 86
imp 3963 86
all 3964
imp 3965 86
+ 817 1381
= 3967 3802
imp 3968 86
all 3969
imp 3970 86
imp 3971 86
all 3972
imp 3973 86
+ 17 1381
+ 817 1063
= 3975 3976
imp 3977 86
all 3978
imp 3979 86
imp 3980 86
all 3981
imp 3982 86
imp 3974 3983
+ 17 1892
= 3985 3120
imp 3986 86
all 3987
imp 3988 86
imp 3989 86
all 3990
imp 3991 86
imp 3951 3992
all 3993
spec 672 129 943
spec 3994 114 3995
spec 3984 17 3996
mp 3966 3997 943
mp 3096 3958 3998
mp 3928 3929 3999
mp 3882 3920 4000
mp 567 3834 943
mp 3705 4001 4002
mp 3874 3875 4003
mp 571 3866 4004
mp 690 4005 943
intro 4006
intro 4007
gen 4008
mp 701 3845 4009
intro 4010
mp 704 3844 4011
intro 4012
intro 4013
intro 4014
gen 4015
gen 4016
gen 4017
gen 4018
mp 713 3686 4019
intro 4020
+ 0 354
= 652 4022
imp 4023 86
all 4024
imp 4025 86
imp 4026 86
all 4027
imp 4028 86
+ 17 3239
= 4030 609
imp 4031 86
all 4032
imp 4033 86
spec 4027 0 943
+ 5 3232
= 4036 3688
spec 4032 1 943
= 4030 1
= 150 1
+ 0 150
= 1 4041
= 4041 1
+ 0 1916
spec 3 1916 943
= 4041 2
refl 3688
law 4047
subst 4046 67 1916 2617 4048
subst 4043 4044 1916 4045 4049
subst 4042 3688 1916 4050 4048
subst 4040 1916 3688 4051 2617
= 1 150
refl 67
law 4054
subst 4053 67 5 943 4055
subst 453 67 3688 4052 4056
+ 5 0
add0 5
law 4059
= 4030 25
refl 4036
law 4062
subst 4061 3232 0 3248 4063
subst 4039 4058 5 4060 4064
subst 4039 5 3688 4057 4065
mp 4037 4038 4066
intro 4067
mp 4034 4035 4068
intro 4069
mp 4029 943 4070
intro 4071
gen 4072
mp 334 943 4073
intro 4074
dne 4075
intro 4076
gen 4077
gen 4078
mp 686 4021 4079
intro 4080
+ 114 1031
= 3088 4082
imp 4083 86
all 4084
imp 4085 86
imp 4086 86
all 4087
imp 4088 86
+ 129 1063
= 3099 4090
imp 4091 86
all 4092
imp 4093 86
imp 4094 86
all 4095
imp 4096 86
+ 817 1892
+ 364 1097
= 4098 4099
imp 4100 86
all 4101
imp 4102 86
imp 4103 86
all 4104
imp 4105 86
* 1062 293
+ 364 4107
= 4108 4090
imp 4109 86
all 4110
imp 4111 86
spec 4104 66 943
* 817 66
+ 129 4114
+ 114 1453
= 4115 4116
spec 4110 67 943
= 4108 1
* 1291 5
+ 129 4120
* 1297 17
+ 364 4122
= 4123 1
+ 364 1291
= 4125 1
= 3088 1
+ 114 1306
* 1297 5
+ 129 4129
= 4130 1
* 1 1435
+ 4132 114
* 1062 150
+ 129 4134
= 1 4135
= 4135 1
+ 114 4132
+ 1 129
= 130 4139
spec 15 114 943
spec 4140 4132 4141
= 4135 130
= 4134 1
* 817 1916
* 1062 1417
= 4146 1
* 1 1291
* 5 1297
= 4149 56
spec 1863 17 1864
refl 4148
law 4152
subst 4150 1291 1435 4151 4153
* 1426 17
* 1837 1
* 5 1063
= 4156 4157
spec 82 817 2599
spec 4158 17 4159
* 1031 17
* 1381 114
= 4162 2453
spec 1863 1 1864
refl 4161
law 4165
subst 4163 1031 1426 4164 4166
= 1 4162
spec 1896 1 1897
spec 1457 17 4169
subst 4168 4161 4145 4170 4166
subst 4147 4161 4155 4167 4171
subst 4147 4155 4148 4160 4172
subst 4147 4148 4132 4154 4173
= 4134 1063
refl 1453
law 4176
subst 4175 67 1916 2617 4177
subst 4144 4145 4132 4174 4178
refl 4116
law 4180
subst 4143 1453 4132 4179 4181
subst 4137 4138 4133 4142 4182
subst 4136 4116 4133 4183 4181
= 4130 130
= 4129 1
* 114 1062
* 4187 5
= 4188 1
* 17 1426
* 114 1837
= 4191 1
* 1916 817
spec 2628 817 2629
* 67 817
* 150 1062
= 4196 1847
refl 4195
law 4198
subst 4197 67 1916 2617 4199
= 1 4196
spec 1441 817 2637
subst 4201 4195 4190 4202 4199
subst 4192 4195 4193 4200 4203
subst 4192 4193 4132 4194 4204
* 114 1381
= 4206 359
refl 1437
law 4208
subst 4207 1031 1426 4164 4209
* 4187 1
* 114 1063
= 4211 4212
spec 1793 817 1794
spec 4213 1 4214
subst 4189 1437 4190 4210 4215
subst 4189 4190 4132 4205 4216
= 4129 61
refl 1306
law 4219
subst 4218 1291 1435 4151 4220
subst 4186 1436 4132 4217 4221
refl 4128
law 4223
subst 4185 1306 4132 4222 4224
subst 4131 4138 4133 4142 4225
subst 4131 4133 4116 4184 4226
+ 129 61
= 3088 4228
= 1 1297
refl 1291
law 4231
subst 4230 1291 364 943 4232
refl 622
law 4234
subst 4229 364 1291 4233 4235
subst 4127 4128 4116 4227 4236
subst 4126 622 4116 4237 943
+ 364 1916
= 4123 4239
refl 4121
law 4241
subst 4240 1291 364 943 4242
subst 4124 621 4116 4238 4243
* 5 1435
+ 4245 129
= 1 4123
+ 129 4245
+ 364 1
+ 1 364
= 4249 4250
spec 15 129 943
spec 4251 4245 4252
= 4123 4249
= 4122 1
* 1435 5
* 4187 17
= 4257 1
* 17 1594
* 114 1612
= 4260 1
* 2138 817
= 2621 2642
spec 1442 17 1443
spec 4263 817 4264
* 66 817
* 293 1062
= 4267 1847
spec 2615 5 2616
refl 4266
law 4270
subst 4268 66 2138 4269 4271
= 1 4267
= 794 2578
spec 1793 5 1794
spec 4274 817 4275
subst 4273 4266 4259 4276 4271
subst 4261 4266 4262 4272 4277
subst 4261 4262 4245 4265 4278
* 17 1006
* 114 1754
= 4281 359
refl 4280
law 4283
subst 4282 1006 1594 1865 4284
spec 4213 5 4214
subst 4258 4280 4259 4285 4286
subst 4258 4259 4245 4279 4287
= 4122 1916
refl 4120
law 4290
subst 4289 1291 1435 4151 4291
subst 4255 4256 4245 4288 4292
subst 4254 4120 4245 4293 4242
subst 4124 4248 4246 4253 4294
subst 4247 4121 4246 4295 4242
= 4108 4249
= 4107 1
* 817 2138
* 1062 841
= 4300 1
* 5 1291
* 17 1297
= 4303 67
refl 4302
law 4305
subst 4304 1291 1435 4151 4306
* 1594 17
spec 1879 17 1880
* 1006 17
* 1754 114
= 4311 2453
refl 4310
law 4313
subst 4312 1006 1594 1865 4314
= 1 4311
spec 1891 17 1898
subst 4316 4310 4299 4317 4314
subst 4301 4310 4308 4315 4318
subst 4301 4308 4302 4309 4319
subst 4301 4302 4245 4307 4320
= 4107 1063
refl 4114
law 4323
subst 4322 66 2138 4269 4324
subst 4298 4299 4245 4321 4325
refl 4115
law 4327
subst 4297 4114 4245 4326 4328
subst 4119 4248 4246 4253 4329
subst 4119 4246 4121 4296 4330
subst 4119 4121 4116 4244 4331
mp 4117 4118 4332
intro 4333
mp 4112 4113 4334
intro 4335
mp 4106 943 4336
intro 4337
gen 4338
mp 625 943 4339
intro 4340
dne 4341
mp 4097 943 4342
intro 4343
gen 4344
mp 628 943 4345
intro 4346
dne 4347
mp 4089 943 4348
intro 4349
gen 4350
mp 676 943 4351
intro 4352
dne 4353
intro 4354
intro 4355
gen 4356
gen 4357
gen 4358
gen 4359
mp 683 4081 4360
intro 4361
spec 3094 1 943
= 653 652
spec 3082 5 943
+ 129 1503
= 1 4366
refl 652
law 4368
subst 4367 652 653 943 4369
mp 4364 4365 4370
intro 4371
mp 3084 4363 4372
intro 4373
mp 3096 943 4374
intro 4375
gen 4376
mp 656 943 4377
intro 4378
dne 4379
mp 3087 943 4380
intro 4381
gen 4382
mp 659 943 4383
intro 4384
dne 4385
intro 4386
gen 4387
gen 4388
gen 4389
mp 673 4362 4390
intro 4391
= 3786 4082
imp 4393 86
all 4394
imp 4395 86
imp 4396 86
all 4397
imp 4398 86
= 3967 4090
imp 4400 86
all 4401
imp 4402 86
imp 4403 86
all 4404
imp 4405 86
+ 1062 1892
= 4407 4099
imp 4408 86
all 4409
imp 4410 86
imp 4411 86
all 4412
imp 4413 86
+ 1096 1805
+ 817 1128
= 4415 4416
imp 4417 86
all 4418
imp 4419 86
imp 4420 86
all 4421
imp 4422 86
* 1096 135
+ 1062 4424
= 4425 4099
imp 4426 86
all 4427
imp 4428 86
spec 4421 137 943
* 1062 137
+ 817 4431
* 1062 25
+ 129 4433
= 4432 4434
spec 4427 25 943
= 4425 1
+ 817 1297
+ 4438 1381
* 1096 129
+ 1062 4440
+ 4441 1845
= 4442 1
+ 364 1754
+ 4444 1381
+ 817 1229
+ 4446 1845
= 4447 1
+ 3099 1754
+ 817 1845
+ 4450 1229
= 4451 1
+ 4090 1754
+ 364 1892
+ 4454 1229
= 4455 1
+ 1612 129
+ 1847 4457
* 1096 137
+ 364 4459
= 1 4460
= 4460 1
+ 1847 1612
+ 129 4463
* 5 1096
+ 4465 1772
+ 364 4466
= 4467 1
+ 129 1612
+ 1847 4469
+ 364 1772
+ 4465 4471
+ 4465 1
= 4472 4473
spec 4251 1612 4252
refl 4470
law 4476
subst 4474 4469 4457 4475 4477
+ 364 4473
+ 4465 4249
= 4479 4480
+ 817 8
+ 817 1
+ 5 4483
= 4482 4484
all 4485
spec 34 129 943
spec 4486 1847 4487
spec 4481 1612 4488
subst 4468 4470 4458 4478 4489
= 4460 4249
= 4459 1
* 1062 42
+ 5 114
* 1096 4494
= 4495 1
+ 1063 1754
+ 1892 1229
= 4498 1
+ 1847 1754
+ 4465 1229
= 4501 4473
refl 4500
law 4503
subst 4502 1754 1612 1798 4504
+ 1 1229
= 4498 4506
spec 1781 1 1782
refl 4497
law 4509
subst 4507 1063 1847 4508 4510
subst 4499 4500 4463 4505 4511
* 1096 8
+ 1892 1097
= 4513 4514
* 1127 8
+ 1805 1128
= 4516 4517
all 4518
spec 71 1062 943
spec 4519 1 4520
spec 4515 17 4521
subst 4496 4497 4463 4512 4522
= 4459 1097
+ 1 114
= 115 4525
spec 15 17 943
spec 4526 1 4527
refl 4433
law 4529
subst 4524 25 42 4528 4530
subst 4492 4493 4463 4523 4531
refl 4434
law 4533
subst 4491 4433 4463 4532 4534
subst 4462 4464 4458 4490 4535
subst 4461 4434 4458 4536 4534
+ 1847 129
+ 4538 1612
+ 4465 364
+ 4540 1772
= 4541 1
+ 4540 1
= 4543 4480
+ 1672 5
+ 4545 1
+ 1672 8
= 4546 4547
all 4548
spec 23 1847 943
spec 4549 129 4550
spec 4544 1612 4551
subst 4542 4470 4458 4478 4552
+ 4538 1754
+ 4540 1229
= 4555 4543
refl 4554
law 4557
subst 4556 1754 1612 1798 4558
= 4455 4506
= 4454 1
+ 129 1847
spec 4251 1847 4252
= 4454 4249
refl 4090
law 4565
subst 4564 1063 1847 4508 4566
subst 4561 4562 4538 4563 4567
refl 4453
law 4569
subst 4560 4090 4538 4568 4570
subst 4456 4554 4539 4559 4571
subst 4456 4539 4458 4553 4572
subst 4456 4458 4434 4537 4573
= 4451 4506
refl 4449
law 4576
subst 4575 3099 4090 943 4577
subst 4452 4453 4434 4574 4578
+ 1612 364
+ 1837 4580
= 1 4451
+ 1837 364
+ 4583 1612
+ 1641 817
+ 4585 1772
= 4586 1
+ 364 1612
+ 1837 4588
+ 817 1772
+ 1641 4590
+ 1641 1
= 4591 4592
+ 1 817
= 4483 4594
spec 15 364 943
spec 4595 1612 4596
refl 4589
law 4598
subst 4593 4588 4580 4597 4599
+ 4585 1
+ 1641 4483
= 4601 4602
* 114 1127
+ 4604 5
+ 4605 1
+ 4604 8
= 4606 4607
all 4608
spec 23 1837 943
spec 4609 364 4610
spec 4603 1612 4611
subst 4587 4589 4581 4600 4612
+ 4583 1754
+ 4585 1229
= 4615 4601
refl 4614
law 4617
subst 4616 1754 1612 1798 4618
= 4450 1
+ 364 1837
spec 4595 1837 4596
= 4450 4483
refl 3099
law 4624
subst 4623 1381 1837 1849 4625
subst 4620 4621 4583 4622 4626
subst 4575 3099 4583 4627 4577
subst 4452 4614 4584 4619 4628
subst 4452 4584 4581 4613 4629
subst 4582 4449 4581 4630 4577
+ 4580 1837
+ 1772 817
+ 4633 1641
= 4634 1
+ 1612 4583
+ 1772 4592
+ 1772 1
+ 1641 4638
= 4637 4639
* 129 1127
+ 4641 8
+ 4641 1
+ 5 4643
= 4642 4644
all 4645
spec 34 1612 943
spec 4646 1837 4647
spec 4640 364 4648
+ 1612 4621
+ 817 1641
+ 1772 4651
= 4652 4638
refl 4650
law 4654
subst 4653 4621 4583 4622 4655
+ 4633 1
+ 1772 4483
= 4657 4658
+ 4641 5
+ 4660 1
= 4661 4642
all 4662
spec 23 1612 943
spec 4663 364 4664
spec 4659 1837 4665
subst 4635 4650 4636 4656 4666
subst 4635 4636 4581 4649 4667
+ 4580 1381
+ 4633 1845
= 4670 4657
refl 4669
law 4672
subst 4671 1381 1837 1849 4673
+ 1 1845
= 4447 4675
= 4446 1
= 4446 4483
refl 4444
law 4679
subst 4678 1754 1612 1798 4680
subst 4677 4588 4580 4597 4681
refl 4445
law 4683
subst 4676 4444 4580 4682 4684
subst 4448 4669 4632 4674 4685
subst 4448 4632 4581 4668 4686
subst 4448 4581 4449 4631 4687
subst 4448 4449 4434 4579 4688
= 4442 4675
refl 4439
law 4691
subst 4690 4438 4444 943 4692
subst 4443 4445 4434 4689 4693
+ 4187 817
+ 1837 4695
= 1 4442
+ 4695 1837
* 129 1096
+ 4699 1062
+ 4700 1641
= 4701 1
+ 1837 817
+ 4187 4703
+ 4699 4592
+ 4699 1
+ 1641 4706
= 4705 4707
* 364 1127
+ 4709 8
+ 4709 1
+ 5 4711
= 4710 4712
all 4713
spec 34 4187 943
spec 4714 1837 4715
spec 4708 817 4716
+ 817 1837
+ 4187 4718
+ 1062 1641
+ 4699 4720
= 4721 4706
+ 1062 1
+ 1 1062
= 4723 4724
spec 15 817 943
spec 4725 1837 4726
refl 4719
law 4728
subst 4722 4718 4703 4727 4729
+ 4700 1
+ 4699 4723
= 4731 4732
+ 4709 5
+ 4734 1
= 4735 4710
all 4736
spec 23 4187 943
spec 4737 817 4738
spec 4733 1837 4739
subst 4702 4719 4704 4730 4740
subst 4702 4704 4696 4717 4741
+ 4695 1381
+ 4700 1845
= 4744 4731
refl 4743
law 4746
subst 4745 1381 1837 1849 4747
= 4441 1
+ 817 4187
spec 4725 4187 4726
= 4441 4723
spec 1781 114 1782
refl 4438
law 4754
subst 4752 1297 4187 4753 4755
subst 4749 4750 4695 4751 4756
subst 4690 4438 4695 4757 4692
subst 4443 4743 4698 4748 4758
subst 4443 4698 4696 4742 4759
subst 4697 4439 4696 4760 4692
+ 1837 4187
+ 817 4762
+ 1641 4699
+ 1062 4764
= 4765 1
+ 1837 4750
+ 1062 4699
+ 1641 4768
= 4769 4592
refl 4767
law 4771
subst 4770 4750 4695 4751 4772
+ 1062 4592
+ 1641 4723
= 4774 4775
+ 1096 8
+ 1096 1
+ 5 4778
= 4777 4779
all 4780
spec 34 817 943
spec 4781 1837 4782
spec 4776 4187 4783
subst 4766 4767 4696 4773 4784
= 4425 4723
= 4424 1
* 1062 4494
+ 17 129
* 1096 4789
= 4790 1
+ 1381 1297
+ 1845 4440
= 4793 1
+ 1837 1297
+ 1641 4440
= 4796 4592
refl 4795
law 4798
subst 4797 1297 4187 4753 4799
+ 1 4440
= 4793 4801
refl 4792
law 4803
subst 4802 1381 1837 1849 4804
subst 4794 4795 4762 4800 4805
* 1096 25
+ 1845 1097
= 4807 4808
spec 4519 5 4520
spec 4809 114 4810
subst 4791 4792 4762 4806 4811
= 4424 1097
spec 4140 5 4141
refl 4431
law 4815
subst 4813 137 4494 4814 4816
subst 4787 4788 4762 4812 4817
refl 4432
law 4819
subst 4786 4431 4762 4818 4820
subst 4437 4763 4696 4785 4821
subst 4437 4696 4439 4761 4822
subst 4437 4439 4434 4694 4823
mp 4435 4436 4824
intro 4825
mp 4429 4430 4826
intro 4827
mp 4423 943 4828
intro 4829
gen 4830
mp 4093 943 4831
intro 4832
dne 4833
mp 4414 943 4834
intro 4835
gen 4836
mp 4096 943 4837
intro 4838
dne 4839
mp 4406 943 4840
intro 4841
gen 4842
mp 625 943 4843
intro 4844
dne 4845
mp 4399 943 4846
intro 4847
gen 4848
mp 628 943 4849
intro 4850
dne 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 651 4392 4858
intro 4859
+ 114 148
= 354 4861
imp 4862 86
all 4863
imp 4864 86
= 354 148
imp 4866 86
all 4867
imp 4868 86
+ 129 5
= 365 4870
imp 4871 86
all 4872
imp 4873 86
= 365 129
imp 4875 86
all 4876
imp 4877 86
imp 4874 4878
imp 369 4879
= 1031 18
imp 4881 86
all 4882
imp 4883 86
imp 4884 1095
imp 1035 4885
all 4886
spec 606 114 943
spec 4887 17 4888
spec 4880 150 4889
= 150 150
spec 4867 5 943
refl 150
law 4893
mp 4891 4892 4894
intro 4895
mp 4869 4890 4896
= 359 608
spec 4863 1 943
= 446 1
= 1 4861
refl 608
law 4902
subst 4901 608 609 943 4903
+ 0 446
= 1 4905
= 4905 1
+ 0 2453
spec 3 2453 943
= 4905 2
refl 609
law 4911
subst 4910 359 2453 2604 4912
subst 4907 4908 2453 4909 4913
subst 4906 609 2453 4914 4912
subst 4900 2453 609 4915 2604
subst 4900 609 608 4904 4916
mp 4898 4899 4917
intro 4918
mp 4865 4897 4919
mp 677 943 4920
intro 4921
gen 4922
mp 612 943 4923
intro 4924
dne 4925
mp 363 943 4926
intro 4927
gen 4928
mp 615 943 4929
intro 4930
dne 4931
intro 4932
gen 4933
gen 4934
mp 619 4860 4935
intro 4936
+ 5 17
= 359 4938
imp 4939 86
all 4940
imp 4941 86
= 354 18
imp 4943 86
all 4944
imp 4945 86
imp 4946 373
imp 358 4947
= 365 18
imp 4949 86
all 4950
imp 4951 86
imp 4952 369
imp 973 4953
all 4954
spec 601 17 943
spec 4955 1 4956
spec 4948 5 4957
mp 377 4958 943
spec 3372 1 3373
subst 373 8 13 4960 943
mp 4942 4959 4961
intro 4962
intro 4963
gen 4964
gen 4965
gen 4966
mp 607 4937 4967
intro 4968
+ 114 17
= 354 4970
imp 4971 86
all 4972
+ 129 114
+ 4974 1
= 4975 129
imp 4976 86
all 4977
imp 4978 86
refl 17
law 4980
subst 523 17 0 943 4981
spec 94 129 943
subst 1035 0 17 4982 4983
intro 4984
= 115 0
imp 4986 86
all 4987
imp 4988 86
spec 511 17 943
+ 114 129
+ 4991 1
+ 0 129
= 4992 4993
imp 4994 86
all 4995
imp 4996 86
+ 4870 1
+ 0 5
= 4998 4999
imp 5000 86
all 5001
imp 5002 86
= 130 0
imp 5004 86
all 5005
imp 5006 86
imp 5003 5007
+ 364 5
+ 5009 1
= 5010 18
imp 5011 86
all 5012
imp 5013 86
= 4249 17
imp 5015 86
all 5016
imp 5017 86
imp 5014 5018
all 5019
spec 168 17 943
spec 5020 0 5021
spec 5008 114 5022
= 4975 4993
imp 5024 86
all 5025
imp 5026 86
= 4992 4974
imp 5028 86
all 5029
imp 5030 86
+ 129 364
+ 5032 1
+ 364 129
= 5033 5034
imp 5035 86
all 5036
imp 5037 86
+ 5034 1
= 5039 5
imp 5040 86
all 5041
imp 5042 86
= 5033 5
imp 5044 86
all 5045
imp 5046 86
imp 5043 5047
imp 5038 5048
+ 0 114
+ 364 817
+ 5051 1
= 5052 17
imp 5053 86
all 5054
imp 5055 86
= 5052 5
imp 5057 86
all 5058
imp 5059 86
imp 110 5060
imp 5056 5061
all 5062
+ 17 114
spec 127 5064 943
spec 5063 4970 5065
spec 5049 5050 5066
= 5064 4970
= 4991 1
imp 5069 5047
spec 112 5064 943
spec 5070 4970 5071
= 1 4974
spec 4140 17 4141
refl 4970
law 5075
subst 5073 4970 5064 5074 5076
mp 5068 5072 5077
mp 5031 5067 5078
= 130 4993
imp 5080 86
all 5081
imp 5082 86
= 5039 364
imp 5084 86
all 5085
imp 5086 86
= 4249 5
imp 5088 86
all 5089
imp 5090 86
imp 5091 5043
imp 5087 5092
+ 817 364
+ 5094 1
= 5095 17
imp 5096 86
all 5097
imp 5098 86
= 5095 5
imp 5100 86
all 5101
imp 5102 86
imp 110 5103
imp 5099 5104
all 5105
spec 127 4970 943
spec 5106 114 5107
spec 5093 5050 5108
mp 4979 5109 943
= 114 5050
= 129 1
imp 5112 5091
spec 112 114 943
spec 5113 5050 5114
= 1 4993
spec 3 114 943
refl 5050
law 5118
subst 5116 5050 114 5117 5119
mp 5111 5115 5120
mp 5083 5110 5121
mp 5027 5079 5122
mp 4997 5023 5123
mp 4989 4990 5124
mp 282 4985 5125
intro 5126
= 984 129
imp 5128 86
all 5129
imp 5130 86
= 4975 620
imp 5132 86
all 5133
imp 5134 86
= 5039 1291
imp 5136 86
all 5137
imp 5138 86
+ 1291 1
= 5140 5
imp 5141 86
all 5142
imp 5143 86
imp 5144 5043
imp 5139 5145
spec 5106 354 5107
spec 5146 114 5147
= 4970 354
= 4974 1
imp 5150 5043
spec 112 4970 943
spec 5151 354 5152
= 1 620
refl 354
law 5155
subst 5154 354 4970 943 5156
mp 5149 5153 5157
mp 5135 5148 5158
= 3300 129
imp 5160 86
all 5161
imp 5162 86
= 984 1503
imp 5164 86
all 5165
imp 5166 86
= 5140 1508
imp 5168 86
all 5169
imp 5170 86
+ 1508 1
= 5172 5
imp 5173 86
all 5174
imp 5175 86
imp 5176 5144
imp 5171 5177
+ 1297 1
= 5179 17
imp 5180 86
all 5181
imp 5182 86
= 5179 5
imp 5184 86
all 5185
imp 5186 86
imp 110 5187
imp 5183 5188
all 5189
spec 127 354 943
spec 5190 446 5191
spec 5178 114 5192
= 4249 364
imp 5194 86
all 5195
imp 5196 86
= 4483 817
imp 5198 86
all 5199
imp 5200 86
= 5140 1006
imp 5202 86
all 5203
imp 5204 86
imp 110 5205
imp 5201 5206
= 4723 1062
imp 5208 86
all 5209
imp 5210 86
+ 1754 1
= 5212 1381
imp 5213 86
all 5214
imp 5215 86
imp 110 5216
imp 5211 5217
all 5218
= 4778 114
imp 5220 86
all 5221
imp 5222 86
+ 1845 1
= 5224 150
imp 5225 86
all 5226
imp 5227 86
imp 110 5228
imp 5223 5229
all 5230
all 5231
spec 159 129 943
spec 5232 129 5233
spec 5219 1 5234
spec 5207 5 5235
spec 99 129 943
mp 5197 5236 5237
imp 123 86
= 8 114
imp 5240 86
all 5241
imp 5242 86
imp 5239 5243
spec 208 5 943
spec 5244 1 5245
mp 202 5246 943
mp 206 5238 5247
mp 5167 5193 5248
= 1503 1
imp 5250 5176
spec 112 446 943
spec 5251 114 5252
mp 1735 5253 943
mp 5163 5249 5254
mp 5131 5159 5255
mp 4979 5127 5256
mp 1061 943 5257
intro 5258
= 1031 129
imp 5260 86
all 5261
imp 5262 86
spec 5261 1 943
= 3080 4974
+ 1 1006
= 5266 4139
= 1006 129
imp 5267 5268
+ 1 1754
= 5270 13
= 1754 5
imp 5271 5272
all 5273
spec 46 365 943
spec 5274 114 5275
spec 5269 129 5276
= 3786 1
+ 1503 365
+ 1508 1006
= 5280 1
* 364 25
* 817 137
= 5283 1
= 5283 1031
refl 5282
law 5286
subst 5285 25 5 943 5287
subst 5284 620 4974 943 5288
= 1 5283
* 817 115
+ 1508 1031
= 5291 5292
* 1062 8
+ 1381 1063
= 5294 5295
all 5296
spec 71 364 943
spec 5297 17 5298
spec 5293 1 5299
subst 5290 5282 5279 5300 5287
subst 5281 5282 4974 5289 5301
= 3786 5266
= 1 1508
refl 1503
law 5305
subst 5304 1503 129 943 5306
refl 3080
law 5308
subst 5303 129 1503 5307 5309
subst 5278 5279 4974 5302 5310
mp 5265 5277 5311
mp 1058 5264 5312
intro 5313
mp 5263 943 5314
intro 5315
gen 5316
mp 109 943 5317
intro 5318
dne 5319
mp 1061 943 5320
intro 5321
mp 202 5259 5322
intro 5323
dne 5324
mp 1061 943 5325
intro 5326
gen 5327
mp 4973 943 5328
intro 5329
dne 5330
mp 358 943 5331
intro 5332
gen 5333
mp 362 943 5334
intro 5335
dne 5336
intro 5337
intro 5338
gen 5339
gen 5340
gen 5341
mp 602 4969 5342
intro 5343
mp 577 943 943
intro 5345
intro 5346
mp 579 943 5347
intro 5348
dne 5349
mp 349 943 943
intro 5351
intro 5352
mp 576 5350 5353
intro 5354
dne 5355
mp 349 943 5356
mp 579 943 3837
intro 5358
dne 5359
mp 567 943 5360
mp 890 943 943
intro 5362
intro 5363
mp 892 1275 5364
intro 5365
dne 5366
spec 889 1 5367
mp 571 5368 943
mp 567 5369 943
intro 5370
intro 5371
gen 5372
mp 583 5361 5373
intro 5374
mp 586 5357 5375
intro 5376
intro 5377
gen 5378
gen 5379
gen 5380
mp 593 5344 5381
intro 5382
+ 17 51
+ 5384 1
+ 5 51
= 5385 5386
imp 5387 86
all 5388
imp 5389 86
= 4998 18
imp 5391 86
all 5392
imp 5393 86
= 130 17
imp 5395 86
all 5396
imp 5397 86
imp 5394 5398
all 5399
spec 168 5 943
spec 5400 1 5401
spec 166 51 5402
= 171 5386
imp 5404 86
all 5405
imp 5406 86
= 5385 170
imp 5408 86
all 5409
imp 5410 86
+ 114 51
+ 5412 1
= 5413 245
imp 5414 86
all 5415
imp 5416 86
= 5413 5
imp 5418 86
all 5419
imp 5420 86
imp 2857 5421
imp 5417 5422
+ 1 51
+ 129 51
+ 5425 1
= 5426 17
imp 5427 86
all 5428
imp 5429 86
= 5426 5
imp 5431 86
all 5432
imp 5433 86
imp 110 5434
imp 5430 5435
all 5436
spec 127 5386 943
spec 5437 6 5438
spec 5423 5424 5439
= 5386 6
= 5384 1
imp 5442 5421
spec 112 5386 943
spec 5443 6 5444
+ 51 5
= 1 170
= 170 1
spec 3372 51 3373
= 1 5384
s 4058
+ 17 0
s 5452
= 5453 195
refl 5451
law 5455
subst 5454 4058 5 4060 5456
addS 5 0
law 5458
subst 5442 5451 6 5457 5459
refl 5386
law 5461
subst 5450 5386 6 5460 5462
subst 5448 5386 5446 5449 5463
refl 6
law 5465
subst 5447 6 5446 5464 5466
subst 5442 5446 6 5467 5449
mp 5441 5445 5468
mp 5411 5440 5469
= 7 5386
imp 5471 86
all 5472
imp 5473 86
= 431 170
imp 5475 86
all 5476
imp 5477 86
imp 188 2857
imp 5478 5479
= 410 17
imp 5481 86
all 5482
imp 5483 86
= 410 5
imp 5485 86
all 5486
imp 5487 86
imp 110 5488
imp 5484 5489
all 5490
spec 127 6 943
spec 5491 195 5492
spec 5480 5424 5493
mp 175 5494 943
= 195 5424
= 6 1
imp 5497 188
spec 112 195 943
spec 5498 5424 5499
= 1 5386
spec 15 1 943
spec 14 51 5502
refl 5424
law 5504
subst 5501 5424 233 5503 5505
= 5386 1
+ 1 0
s 5508
= 5451 195
add0 1
law 5511
refl 5509
law 5513
subst 5510 5508 1 5512 5514
addS 1 0
law 5516
subst 5507 5509 195 5515 5517
subst 5501 5424 195 5518 5505
subst 5497 5424 233 5503 5519
subst 5497 233 5424 5506 5520
mp 5496 5500 5521
mp 5474 5495 5522
mp 5407 5470 5523
mp 5390 5403 5524
intro 5525
gen 5526
gen 5527
mp 563 5383 5528
intro 5529
= 268 129
imp 5531 86
imp 267 5532
imp 5533 86
imp 5534 86
all 5535
imp 5536 86
imp 5537 86
all 5538
imp 5539 86
imp 237 5540
spec 280 5 943
spec 5541 1 5542
spec 2879 1 2880
spec 104 1 943
mp 104 5544 5545
subst 193 0 1 943 2212
mp 193 943 5547
intro 5548
mp 2877 5546 5549
mp 237 5543 5550
imp 536 86
all 5552
imp 5553 86
imp 3296 86
all 5555
imp 5556 86
spec 5555 1 943
imp 298 3296
imp 451 3324
all 5560
imp 3418 3351
all 5562
all 5563
spec 540 114 943
spec 5564 17 5565
spec 5561 5 5566
spec 5559 1 5567
mp 272 5568 943
mp 536 5558 5569
intro 5570
mp 5557 943 5571
intro 5572
gen 5573
mp 274 943 5574
intro 5575
dne 5576
mp 5554 943 5577
intro 5578
gen 5579
mp 277 5551 5580
intro 5581
dne 5582
mp 558 943 5583
intro 5584
= 5 5
imp 193 5586
+ 56 17
= 5588 17
imp 5589 86
all 5590
imp 5591 86
imp 5592 86
imp 188 5593
imp 5594 86
imp 237 5595
imp 5596 86
imp 5587 5597
imp 5598 86
spec 556 5 943
intro 2456
mp 5587 943 5601
imp 237 2877
spec 191 0 943
spec 5603 1 5604
mp 237 5605 943
subst 2111 1 0 943 2154
mp 2876 5606 5607
intro 5608
dne 5609
intro 5610
mp 5596 5602 5611
intro 5612
mp 5599 5600 5613
intro 5614
mp 558 943 5615
intro 5616
mp 194 5585 5617
intro 5618
dne 5619
gen 5620
gen 5621
mp 560 5530 5622
intro 5623
spec 5603 17 5604
= 233 170
imp 5626 86
all 5627
imp 5628 86
imp 188 237
imp 5629 5630
imp 110 237
imp 315 5632
all 5633
spec 127 51 943
spec 5634 195 5635
spec 5631 17 5636
imp 104 243
spec 177 0 943
spec 5638 1 5639
mp 104 5640 5545
mp 243 5637 5641
mp 271 943 2891
intro 5643
dne 5644
mp 267 5642 5645
mp 288 5625 5646
mp 2870 5647 4982
intro 5648
dne 5649
intro 5650
mp 524 943 5651
mp 267 943 5645
spec 527 5 943
mp 271 943 3433
intro 5655
dne 5656
mp 269 5654 5657
intro 5658
mp 529 5653 5659
intro 5660
intro 5661
mp 533 5652 5662
intro 5663
intro 5664
gen 5665
gen 5666
gen 5667
gen 5668
mp 541 5624 5669
intro 5670
mp 94 943 2463
spec 89 1 943
mp 89 943 5673
intro 943
intro 5675
gen 5676
mp 515 5674 5677
intro 5678
mp 518 5672 5679
intro 5680
gen 5681
mp 522 5671 5682
intro 5683
spec 216 1 943
spec 215 0 5685
mp 510 5686 943
mp 104 5687 5545
intro 5688
gen 5689
mp 512 5684 5690
intro 5691
= 354 293
imp 5693 86
all 5694
imp 5695 86
* 114 61
= 5697 66
spec 5694 61 943
* 129 2138
= 5700 1
* 359 5
* 446 17
= 5703 1916
refl 5702
law 5705
subst 5704 359 17 943 5706
= 1 5703
spec 1792 5 2609
subst 5708 5702 5697 5709 5706
subst 5701 5702 66 5707 5710
mp 5698 5699 5711
intro 5712
mp 5696 943 5713
intro 5714
gen 5715
mp 362 943 5716
intro 5717
dne 5718
intro 5719
gen 5720
gen 5721
gen 5722
mp 507 5692 5723
intro 5724
= 148 1
= 148 354
= 447 114
imp 5728 86
imp 445 5729
imp 5730 86
imp 5731 86
all 5732
imp 5733 86
imp 745 5734
imp 5735 86
imp 956 5736
imp 5737 86
= 149 114
imp 5739 86
imp 445 5740
imp 5741 86
imp 5742 86
all 5743
imp 5744 86
imp 745 5745
imp 5746 86
imp 3272 5747
imp 5748 86
imp 974 282
+ 1421 1
= 5751 129
imp 5752 86
imp 983 5753
imp 5754 86
imp 5755 86
all 5756
imp 5757 86
imp 979 5758
imp 5759 86
imp 5750 5760
imp 5761 86
imp 983 5129
imp 5763 86
imp 5764 86
all 5765
imp 5766 86
imp 979 5767
imp 5768 86
imp 975 5769
imp 5770 86
imp 5771 453
imp 5762 5772
imp 1349 283
= 5140 364
imp 5775 86
imp 1358 5776
imp 5777 86
imp 5778 86
all 5779
imp 5780 86
imp 1354 5781
imp 5782 86
imp 5774 5783
imp 5784 86
= 1359 364
imp 5786 86
imp 1358 5787
imp 5788 86
imp 5789 86
all 5790
imp 5791 86
imp 1354 5792
imp 5793 86
imp 1350 5794
imp 5795 86
imp 5796 106
imp 5785 5797
all 5798
= 294 817
imp 5800 86
imp 292 5801
imp 5802 86
imp 5803 86
all 5804
imp 5805 86
imp 288 5806
imp 5807 86
imp 284 5808
imp 5809 86
= 466 817
imp 5811 86
imp 292 5812
imp 5813 86
imp 5814 86
all 5815
imp 5816 86
imp 288 5817
imp 5818 86
imp 465 5819
imp 5820 86
imp 5821 106
imp 5810 5822
all 5823
all 5824
spec 482 17 943
spec 5825 114 5826
spec 5799 5 5827
spec 5773 1 5828
mp 5749 5829 943
+ 359 0
= 5831 17
imp 5832 86
imp 745 5833
imp 5834 86
imp 983 5161
imp 5836 86
imp 5837 86
all 5838
imp 5839 86
imp 979 5840
imp 5841 86
imp 3299 5842
imp 5843 86
imp 5731 5844
imp 5764 5785
all 5846
imp 3209 5810
all 5848
all 5849
spec 309 17 943
spec 5850 114 5851
spec 5847 1 5852
spec 5845 0 5853
= 0 114
imp 5855 86
= 2 129
imp 5857 86
all 5858
imp 5859 86
spec 2879 114 2880
spec 104 114 943
mp 5860 5861 5862
subst 193 0 114 943 2212
mp 739 943 5864
intro 5865
mp 5856 5863 5866
mp 745 943 5867
+ 446 0
= 5869 1
subst 2407 359 2453 2604 2409
+ 2453 0
add0 2453
law 5873
= 5869 5508
refl 5831
law 5876
subst 5875 359 2453 2604 5877
subst 5870 5872 2453 5874 5878
subst 5870 2453 359 5871 5879
subst 5870 359 17 943 5880
mp 5832 5868 5881
intro 5882
mp 5835 5854 5883
mp 5738 5830 5884
subst 5727 5 1 5885 4894
subst 5726 359 17 943 5886
mp 2486 943 5887
intro 5888
* 0 17
= 5890 1
= 864 1
= 864 61
refl 114
law 5894
subst 3166 114 0 943 5895
refl 48
law 5897
subst 5893 0 114 5896 5898
subst 5892 359 17 943 5899
= 1 864
spec 49 1 943
subst 5901 48 0 5902 5898
subst 5891 0 48 5903 3450
subst 5891 48 17 5900 5904
= 148 1916
subst 5906 114 0 943 4894
subst 5726 864 17 5905 5907
mp 2486 943 5908
intro 5909
mp 2396 5889 5910
intro 5911
dne 5912
mp 2486 943 5913
intro 5914
gen 5915
mp 362 943 5916
intro 5917
dne 5918
intro 5919
intro 5920
gen 5921
gen 5922
gen 5923
mp 499 5725 5924
intro 5925
mp 288 3477 2887
mp 3280 943 943
intro 5928
intro 5929
mp 3282 943 5930
intro 5931
dne 5932
mp 745 5933 5867
= 114 17
imp 5935 189
= 5751 817
imp 5937 86
imp 983 5938
imp 5939 86
= 129 114
imp 5941 454
imp 5942 86
imp 5940 5943
imp 3517 5944
spec 3546 17 3602
spec 5945 1 5946
mp 3508 5947 943
mp 3276 5948 943
mp 5935 943 943
intro 5950
intro 5951
mp 5936 5949 5952
intro 5953
dne 5954
intro 5955
mp 3273 943 943
intro 5957
intro 5958
mp 3275 943 5959
intro 5960
dne 5961
mp 3273 5956 5962
intro 5963
mp 445 943 943
intro 5965
intro 5966
mp 3275 943 5967
intro 5968
dne 5969
mp 445 5964 5970
intro 5971
mp 3276 5972 943
mp 5935 943 5973
intro 5974
gen 5975
mp 3278 5934 5976
intro 5977
dne 5978
intro 5979
mp 295 5980 3660
intro 5981
mp 292 5982 3668
intro 5983
mp 298 5984 943
mp 37 943 5985
intro 5986
gen 5987
mp 300 5927 5988
intro 5989
dne 5990
mp 106 943 5991
intro 5992
mp 465 943 943
intro 5994
intro 5995
mp 476 943 5996
intro 5997
dne 5998
mp 282 5999 943
subst 2111 1 0 6000 2154
mp 284 943 943
intro 6002
intro 6003
mp 304 943 6004
intro 6005
dne 6006
mp 282 6007 943
subst 453 0 1 6001 6008
mp 106 943 6009
intro 6010
mp 803 5993 6011
intro 6012
dne 6013
intro 6014
intro 6015
gen 6016
gen 6017
gen 6018
gen 6019
mp 483 5926 6020
intro 6021
spec 238 129 943
= 233 245
imp 6024 86
all 6025
imp 6026 86
= 233 409
imp 6028 86
all 6029
imp 6030 86
imp 5488 237
imp 6031 6032
spec 5634 170 5635
spec 6033 129 6034
spec 5638 17 5639
mp 2875 6036 2882
mp 6027 6035 6037
intro 3615
intro 6039
mp 440 943 6040
intro 6041
dne 6042
mp 435 6038 6043
mp 979 6023 6044
= 129 17
imp 452 86
imp 6046 6047
imp 6048 86
= 410 6
imp 6050 86
all 6051
imp 6052 86
* 195 129
+ 6054 114
= 6055 817
imp 6056 86
imp 6053 6057
imp 6058 86
* 195 17
+ 6060 5
= 6061 817
imp 6062 86
imp 175 6063
imp 6064 86
= 115 364
imp 6066 86
all 6067
imp 6068 86
= 4249 114
imp 6070 86
all 6071
imp 6072 86
= 4483 5
imp 6074 86
all 6075
imp 6076 86
= 8 817
imp 6078 86
all 6079
imp 6080 86
= 364 1
imp 6081 6082
imp 6077 6083
spec 216 129 943
spec 6084 17 6085
* 6 114
+ 6087 17
= 6088 1062
+ 55 129
= 6090 1062
imp 6091 2820
imp 6089 6092
imp 5478 6093
= 410 245
imp 6095 86
all 6096
imp 6097 86
* 170 5
+ 6099 114
= 6100 1096
* 170 1
+ 6102 364
= 6103 1096
imp 6104 206
imp 6101 6105
imp 6098 6106
all 6107
+ 411 1
= 6109 409
imp 6110 86
all 6111
imp 6112 86
* 245 5
+ 6114 129
= 6115 1127
+ 250 17
= 6117 1127
imp 6118 206
imp 6116 6119
imp 6113 6120
all 6121
all 6122
= 417 1658
= 420 1658
imp 6125 206
imp 6124 6126
imp 415 6127
all 6128
all 6129
all 6130
= 417 1686
= 420 1686
imp 6133 206
imp 6132 6134
imp 415 6135
all 6136
all 6137
all 6138
all 6139
spec 429 817 943
spec 6140 1 6141
spec 6131 5 6142
spec 6123 114 6143
spec 6108 17 6144
spec 6094 129 6145
mp 175 6146 943
mp 6062 6147 943
mp 6056 6148 943
mp 6073 6086 6149
= 6109 170
imp 6151 86
all 6152
imp 6153 86
* 6 364
+ 6155 129
= 6156 1062
+ 55 17
= 6158 1062
imp 6159 6081
imp 6157 6160
imp 6154 6161
s 817
+ 6163 1
= 6164 245
imp 6165 86
all 6166
imp 6167 86
+ 6099 364
= 6169 1096
+ 6102 114
= 6171 1096
imp 6172 206
imp 6170 6173
imp 6168 6174
all 6175
s 1062
+ 6177 1
= 6178 409
imp 6179 86
all 6180
imp 6181 86
+ 6114 817
= 6183 1127
imp 6184 6119
imp 6182 6185
all 6186
all 6187
spec 6131 114 6142
spec 6188 5 6189
spec 6176 129 6190
spec 6162 17 6191
mp 6053 6192 943
mp 6056 6193 943
mp 6062 6194 943
mp 6069 6150 6195
mp 6046 943 6196
+ 6054 5
= 6055 6198
= 4139 42
imp 6200 6046
= 4250 13
imp 6202 3540
all 6203
spec 46 114 943
spec 6204 5 6205
spec 6201 6054 6206
= 6156 1
= 1062 1
= 6088 6158
refl 129
law 6211
subst 3312 129 17 6196 6212
refl 6061
law 6214
subst 6210 17 129 6213 6215
= 1 6088
subst 6217 6061 817 943 6215
subst 6209 6061 6198 6216 6218
subst 6208 817 6198 6219 943
mp 6199 6207 6220
mp 452 6197 6221
intro 6222
intro 6223
mp 6062 943 943
intro 6225
intro 6226
mp 6064 943 6227
intro 6228
dne 6229
mp 6062 6224 6230
intro 6231
mp 175 943 943
intro 6233
intro 6234
mp 6064 943 6235
intro 6236
dne 6237
mp 175 6232 6238
intro 6239
+ 2453 17
= 6241 1062
imp 6242 86
imp 2857 6243
imp 6244 86
subst 6245 364 195 943 943
mp 6065 6240 6246
intro 6247
mp 6056 943 943
intro 6249
intro 6250
mp 6058 943 6251
intro 6252
dne 6253
mp 6056 6248 6254
intro 6255
mp 6053 943 943
intro 6257
intro 6258
mp 6058 943 6259
intro 6260
dne 6261
mp 6053 6256 6262
intro 6263
= 6109 5
imp 6265 86
all 6266
imp 6267 86
+ 1524 129
= 6269 1062
imp 6270 86
imp 6268 6271
imp 6272 86
subst 6273 364 195 943 943
mp 6059 6264 6274
mp 6049 943 6275
intro 6276
gen 6277
mp 1731 6045 6278
intro 6279
dne 6280
intro 6281
intro 6282
gen 6283
gen 6284
gen 6285
gen 6286
gen 6287
gen 6288
mp 464 6022 6289
intro 6290
* 411 17
+ 6292 129
s 6293
+ 6294 1
= 6295 6293
imp 6296 86
all 6297
imp 6298 86
spec 183 417 943
* 411 5
+ 6301 114
+ 6302 1
= 6303 6293
imp 6304 86
all 6305
imp 6306 86
= 6295 6302
imp 6308 86
all 6309
imp 6310 86
* 6163 114
+ 6312 364
s 6313
+ 6314 1
* 6163 17
+ 6316 129
= 6315 6317
imp 6318 86
all 6319
imp 6320 86
+ 6317 1
= 6322 5
imp 6323 86
all 6324
imp 6325 86
= 6315 5
imp 6327 86
all 6328
imp 6329 86
imp 6326 6330
imp 6321 6331
* 6177 129
+ 6333 817
s 6334
+ 6335 1
= 6336 17
imp 6337 86
all 6338
imp 6339 86
= 6336 5
imp 6341 86
all 6342
imp 6343 86
imp 110 6344
imp 6340 6345
all 6346
s 417
spec 127 6348 943
spec 6347 420 6349
spec 6332 417 6350
+ 6292 411
+ 6352 1
= 6353 6302
imp 6354 86
all 6355
imp 6356 86
= 6295 6352
imp 6358 86
all 6359
imp 6360 86
+ 6312 6163
= 6315 6362
imp 6363 86
all 6364
imp 6365 86
+ 6362 1
= 6367 5
imp 6368 86
all 6369
imp 6370 86
imp 6371 6330
imp 6366 6372
+ 416 409
spec 6347 6374 6349
spec 6373 420 6375
+ 6292 409
+ 6377 1
= 6378 6352
imp 6379 86
all 6380
imp 6381 86
= 6295 6377
imp 6383 86
all 6384
imp 6385 86
+ 6312 411
= 6315 6387
imp 6388 86
all 6389
imp 6390 86
+ 6387 1
= 6392 5
imp 6393 86
all 6394
imp 6395 86
imp 6396 6330
imp 6391 6397
+ 416 245
spec 6347 6399 6349
spec 6398 6374 6400
= 6348 6399
= 6294 1
imp 6403 6330
spec 112 6348 943
spec 6404 6399 6405
= 1 6377
addS 416 114
law 6408
refl 6399
law 6410
subst 6407 6399 6348 6409 6411
mp 6402 6406 6412
mp 6386 6401 6413
+ 6292 1
= 6415 6292
imp 6416 86
all 6417
imp 6418 86
+ 6312 1
= 6420 6312
imp 6421 86
all 6422
imp 6423 86
+ 6312 5
= 6392 6425
imp 6426 86
all 6427
imp 6428 86
imp 6268 6429
imp 6424 6430
+ 6333 1
= 6432 6333
imp 6433 86
all 6434
imp 6435 86
+ 6333 17
+ 6437 1
+ 6333 5
= 6438 6439
imp 6440 86
all 6441
imp 6442 86
imp 110 6443
imp 6436 6444
all 6445
s 1096
* 6447 364
+ 6448 1
= 6449 114
imp 6450 86
all 6451
imp 6452 86
+ 6448 17
+ 6454 1
= 6455 137
imp 6456 86
all 6457
imp 6458 86
imp 110 6459
imp 6453 6460
all 6461
all 6462
spec 146 416 943
spec 6463 416 6464
spec 6446 245 6465
spec 6431 409 6466
spec 99 416 943
mp 6419 6467 6468
mp 415 6469 943
mp 6382 6414 6470
mp 6361 6376 6471
+ 6301 1
= 6473 6302
imp 6474 86
all 6475
imp 6476 86
= 6353 6301
imp 6478 86
all 6479
imp 6480 86
= 6367 6316
imp 6482 86
all 6483
imp 6484 86
+ 6316 1
= 6486 5
imp 6487 86
all 6488
imp 6489 86
imp 6490 6371
imp 6485 6491
+ 6333 6177
+ 6493 1
= 6494 17
imp 6495 86
all 6496
imp 6497 86
= 6494 5
imp 6499 86
all 6500
imp 6501 86
imp 110 6502
imp 6498 6503
all 6504
spec 127 6374 943
spec 6505 419 6506
spec 6492 420 6507
* 411 170
+ 6509 1
= 6510 6301
imp 6511 86
all 6512
imp 6513 86
= 6353 6509
imp 6515 86
all 6516
imp 6517 86
* 6163 245
= 6367 6519
imp 6520 86
all 6521
imp 6522 86
+ 6519 1
= 6524 5
imp 6525 86
all 6526
imp 6527 86
imp 6528 6371
imp 6523 6529
* 409 6
spec 6505 6531 6506
spec 6530 419 6532
= 6374 6531
= 6352 1
imp 6535 6371
spec 112 6374 943
spec 6536 6531 6537
= 1 6509
mulS 409 5
law 6540
refl 6531
law 6542
subst 6539 6531 6374 6541 6543
mp 6534 6538 6544
mp 6518 6533 6545
= 6109 411
imp 6547 86
all 6548
imp 6549 86
= 6164 6163
imp 6551 86
all 6552
imp 6553 86
* 6163 5
= 6524 6555
imp 6556 86
all 6557
imp 6558 86
imp 2857 6559
imp 6554 6560
= 6178 6177
imp 6562 86
all 6563
imp 6564 86
* 6177 17
+ 6566 1
* 6177 5
= 6567 6568
imp 6569 86
all 6570
imp 6571 86
imp 110 6572
imp 6565 6573
all 6574
+ 6447 1
= 6576 114
imp 6577 86
all 6578
imp 6579 86
* 6447 17
+ 6581 1
= 6582 150
imp 6583 86
all 6584
imp 6585 86
imp 110 6586
imp 6580 6587
all 6588
all 6589
spec 159 409 943
spec 6590 409 6591
spec 6575 6 6592
spec 6561 1 6593
spec 99 409 943
mp 6550 6594 6595
mp 188 6596 943
mp 6514 6546 6597
mp 6481 6508 6598
= 420 420
spec 6475 17 943
refl 420
law 6602
mp 6600 6601 6603
intro 6604
mp 6477 6599 6605
mp 6357 6472 6606
mp 6311 6351 6607
= 420 417
= 6302 1
imp 6610 6326
spec 112 420 943
spec 6611 417 6612
= 1 6293
refl 417
law 6615
subst 6614 417 364 943 6616
subst 6610 364 417 6617 943
mp 6609 6613 6618
mp 6307 6608 6619
mp 6299 6300 6620
intro 6621
imp 206 86
spec 407 1 943
spec 406 5 6624
mp 6623 6625 943
mp 188 6622 6626
intro 6627
dne 6628
intro 6629
intro 6630
intro 6631
gen 6632
gen 6633
gen 6634
gen 6635
gen 6636
gen 6637
mp 430 6291 6638
intro 6639
imp 2111 86
spec 212 1 943
spec 211 5 6642
mp 206 6643 5247
imp 453 123
spec 112 5 943
spec 6645 1 6646
subst 2111 1 5 943 2154
mp 106 6647 6648
mp 110 943 6649
intro 6650
mp 6641 6644 6651
intro 6652
gen 6653
gen 6654
mp 408 6640 6655
intro 6656
imp 567 453
imp 377 6658
spec 352 5 943
spec 6659 1 6660
mp 383 943 943
intro 6662
intro 6663
mp 385 943 6664
intro 6665
dne 6666
mp 380 943 943
intro 6668
intro 6669
mp 382 6667 6670
intro 6671
dne 6672
spec 379 1 6673
mp 373 943 943
intro 6675
intro 6676
mp 394 943 6677
intro 6678
dne 6679
mp 373 6674 6680
mp 392 943 943
intro 6682
intro 6683
mp 394 943 6684
intro 6685
dne 6686
mp 377 943 943
intro 6688
intro 6689
mp 391 6687 6690
intro 6691
dne 6692
mp 377 6681 6693
mp 335 6661 6694
mp 389 943 943
intro 6696
intro 6697
mp 391 6687 6698
intro 6699
dne 6700
spec 388 5 6701
mp 358 943 943
intro 6703
intro 6704
mp 385 943 6705
intro 6706
dne 6707
mp 358 6702 6708
mp 363 943 943
intro 6710
intro 6711
mp 382 6667 6712
intro 6713
dne 6714
mp 363 6709 6715
mp 349 6695 6716
intro 6717
intro 6718
gen 6719
gen 6720
gen 6721
gen 6722
mp 401 6657 6723
intro 6724
imp 5243 453
imp 123 6726
spec 216 5 943
spec 6727 1 6728
imp 194 123
imp 377 6730
spec 338 5 943
spec 6731 1 6732
mp 335 6733 943
mp 194 6734 943
mp 110 6729 6735
spec 338 1 943
spec 337 5 6737
mp 349 6738 943
mp 1269 6739 943
mp 206 6736 6740
mp 106 943 6741
intro 6742
subst 106 0 5 2457 943
intro 6744
= 48 17
imp 6746 86
all 6747
imp 6748 86
spec 344 5 943
subst 567 1 0 943 943
mp 6749 6750 6751
mp 283 6745 6752
subst 2111 1 5 6753 2154
mp 106 943 6754
intro 6755
mp 194 6743 6756
intro 6757
dne 6758
mp 106 943 6759
intro 6760
subst 453 0 1 5607 943
intro 6762
spec 344 1 943
subst 349 5 0 943 943
mp 343 6764 6765
mp 193 6763 6766
mp 106 943 6767
intro 6768
mp 1269 6761 6769
intro 6770
dne 6771
intro 6772
intro 6773
gen 6774
gen 6775
mp 353 6725 6776
intro 6777
subst 5901 48 5 943 5898
subst 453 48 0 5902 6779
mp 283 943 6780
intro 6781
gen 6782
mp 342 943 6783
intro 6784
dne 6785
intro 6786
gen 6787
mp 345 6778 6788
intro 6789
all 485
imp 6791 86
= 115 150
imp 6793 86
all 6794
imp 6795 86
= 130 148
imp 6797 86
all 6798
imp 6799 86
= 149 5
imp 6801 86
all 6802
imp 6803 86
imp 6804 2847
imp 6800 6805
imp 110 5091
imp 5018 6807
all 6808
spec 127 17 943
spec 6809 67 6810
spec 6806 5 6811
= 130 446
imp 6813 86
all 6814
imp 6815 86
imp 237 6816
spec 330 17 943
spec 6817 1 6818
mp 237 6819 5550
mp 6796 6812 6820
imp 4040 6804
spec 112 67 943
spec 6822 5 6823
mp 332 6824 943
mp 6792 6821 6825
intro 6826
= 150 359
subst 6828 1 0 943 4055
subst 4040 3232 0 3248 6829
subst 453 67 0 6830 4056
mp 283 943 6831
intro 6832
mp 194 6827 6833
mp 119 943 6834
intro 6835
gen 6836
mp 334 943 6837
intro 6838
dne 6839
intro 6840
intro 6841
gen 6842
gen 6843
mp 339 6790 6844
intro 6845
* 17 51
+ 6847 1
= 6848 66
imp 6849 86
all 6850
imp 6851 86
= 25 6847
imp 6853 86
all 6854
imp 6855 86
* 114 51
= 115 6857
imp 6858 86
all 6859
imp 6860 86
+ 6857 1
= 6862 5
imp 6863 86
all 6864
imp 6865 86
imp 6866 123
imp 6861 6867
imp 110 2847
imp 5398 6869
all 6870
* 5 51
spec 127 5 943
spec 6871 6872 6873
spec 6868 56 6874
= 5 6872
spec 6645 6872 6646
= 1 6847
spec 53 5 943
refl 6872
law 6880
subst 6878 6872 5 6879 6881
mp 6876 6877 6882
mp 6856 6875 6883
= 6862 150
imp 6885 86
all 6886
imp 6887 86
imp 237 6888
imp 2718 6889
= 130 129
imp 6891 86
all 6892
imp 6893 86
= 149 446
imp 6895 86
all 6896
imp 6897 86
imp 110 6898
imp 6894 6899
all 6900
= 3300 150
imp 6902 86
all 6903
imp 6904 86
imp 110 6905
imp 6073 6906
all 6907
all 6908
spec 159 5 943
spec 6909 5 6910
spec 6901 51 6911
spec 6890 1 6912
mp 2714 6913 2740
mp 237 6914 943
mp 6852 6884 6915
intro 6916
gen 6917
gen 6918
mp 331 6846 6919
intro 6920
imp 3205 86
imp 451 86
all 6923
imp 6924 86
imp 745 6925
imp 6926 86
imp 956 6927
imp 6928 86
imp 6929 86
all 6930
imp 6931 86
spec 6930 5 943
imp 298 3408
imp 451 3311
all 6935
imp 3418 3338
all 6937
all 6938
spec 309 114 943
spec 6939 17 6940
spec 6936 5 6941
spec 6934 1 6942
mp 272 6943 943
mp 305 6933 6944
intro 6945
mp 6932 943 6946
intro 6947
gen 6948
mp 274 943 6949
intro 6950
dne 6951
mp 6922 943 6952
intro 6953
gen 6954
mp 277 5551 6955
intro 6956
dne 6957
mp 322 943 6958
intro 6959
imp 193 854
* 5 0
+ 6962 1
= 6963 17
imp 6964 86
imp 405 6965
imp 6966 86
imp 6967 86
all 6968
imp 6969 86
imp 237 6970
imp 6971 86
imp 6961 6972
imp 6973 86
spec 320 0 943
intro 2212
mp 6961 943 6976
mp 6971 6977 5611
intro 6978
mp 6974 6975 6979
intro 6980
mp 322 943 6981
intro 6982
mp 194 6960 6983
intro 6984
dne 6985
gen 6986
gen 6987
mp 324 6921 6988
intro 6989
mp 284 943 5651
spec 299 1 943
mp 272 6992 943
intro 6993
intro 6994
mp 302 6991 6995
intro 6996
intro 6997
gen 6998
gen 6999
gen 7000
gen 7001
mp 310 6990 7002
intro 7003
spec 238 1 943
mp 237 7005 943
imp 473 86
all 7007
imp 7008 86
imp 3212 86
all 7010
imp 7011 86
subst 542 5 195 943 2456
= 7 170
imp 7014 86
all 7015
imp 7016 86
+ 6102 5
= 7018 129
imp 7019 86
all 7020
imp 7021 86
imp 7022 86
imp 7017 7023
imp 7024 86
imp 7025 86
all 7026
spec 262 1 943
spec 261 17 7028
+ 6114 1
= 7030 364
imp 7031 86
imp 2837 7032
imp 7033 86
imp 7034 86
all 7035
imp 7036 86
imp 7037 86
all 7038
imp 7039 86
= 7 411
imp 7041 86
all 7042
imp 7043 86
+ 416 1
= 7045 817
imp 7046 86
imp 7044 7047
imp 7048 86
imp 7049 86
all 7050
imp 7051 86
imp 7052 86
all 7053
imp 7054 86
spec 7053 1 943
= 171 245
imp 7057 86
all 7058
imp 7059 86
imp 7060 7020
imp 7061 86
spec 7035 5 943
mp 7060 943 943
mp 7019 7064 943
intro 7065
mp 7062 7063 7066
intro 7067
mp 7037 7056 7068
intro 7069
mp 7055 943 7070
intro 7071
gen 7072
mp 7021 943 7073
intro 7074
dne 7075
intro 7076
mp 7022 943 943
intro 7078
intro 7079
mp 7024 943 7080
intro 7081
dne 7082
mp 7022 7077 7083
intro 7084
mp 7017 943 943
intro 7086
intro 7087
mp 7024 943 7088
intro 7089
dne 7090
mp 7017 7085 7091
intro 7092
mp 7025 7093 943
mp 7040 943 7094
intro 7095
gen 7096
mp 7027 7029 7097
intro 7098
dne 7099
subst 7012 195 5 7013 7100
mp 7009 943 7101
intro 7102
gen 7103
mp 198 7006 7104
intro 7105
dne 7106
intro 7107
gen 7108
gen 7109
mp 281 7004 7110
intro 7111
= 251 170
imp 7113 86
all 7114
imp 7115 86
imp 7116 86
imp 249 7117
imp 7118 86
imp 7119 86
all 7120
imp 7121 86
imp 261 7122
all 7123
= 7018 0
imp 7125 86
all 7126
imp 7127 86
imp 7128 86
imp 7017 7129
imp 7130 86
imp 7131 86
all 7132
imp 7133 86
ind 261
+ 55 0
= 7136 0
imp 7137 86
all 7138
imp 7139 86
imp 7140 86
imp 243 7141
imp 7142 86
spec 7132 0 943
spec 243 1 943
mp 243 943 7145
* 195 0
+ 7147 0
= 7148 0
spec 7138 0 943
* 6 0
+ 7151 0
= 7152 1
mul0 195
law 7154
add0 7147
law 7156
subst 7153 7147 0 7155 7157
mp 7149 7150 7158
intro 7159
mp 7140 7146 7160
intro 7161
mp 7143 7144 7162
intro 7163
mp 7134 7135 7164
+ 419 5
= 7166 245
imp 7167 86
all 7168
imp 7169 86
imp 7170 86
imp 2837 7171
imp 7172 86
imp 7173 86
all 7174
imp 7175 86
mp 255 943 943
intro 7177
intro 7178
mp 257 943 7179
intro 7180
dne 7181
* 411 1
+ 7183 5
= 7184 409
imp 7185 86
all 7186
imp 7187 86
imp 7188 86
imp 7044 7189
imp 7190 86
imp 7191 86
all 7192
imp 7193 86
= 6 245
imp 7195 86
s 170
+ 7197 1
= 7198 409
imp 7199 86
all 7200
imp 7201 86
+ 419 170
= 7203 245
imp 7204 86
all 7205
imp 7206 86
imp 7207 86
imp 7202 7208
imp 7209 86
spec 7192 6 943
= 171 409
imp 7212 86
all 7213
imp 7214 86
imp 5448 86
s 245
+ 7217 1
= 7218 5
imp 7219 86
all 7220
imp 7221 86
imp 7216 7222
imp 2857 7223
spec 212 6 943
spec 7224 245 7225
mp 7215 7226 943
mp 7196 7227 943
mp 7202 943 7228
+ 250 6
= 7230 170
spec 7205 1 943
+ 416 170
= 7233 1
s 251
+ 416 17
s 7236
= 7237 195
refl 7235
law 7239
subst 7238 251 17 943 7240
addS 250 5
law 7242
subst 7234 7235 170 7241 7243
mp 7231 7232 7244
intro 7245
mp 7207 7229 7246
intro 7247
mp 7210 7211 7248
intro 7249
mp 7194 943 7250
intro 7251
+ 419 0
= 7253 245
imp 7254 86
all 7255
imp 7256 86
imp 7257 86
imp 6031 7258
imp 7259 86
spec 7192 0 943
spec 243 114 943
mp 6031 943 7262
* 245 195
+ 7264 0
= 7265 170
spec 7255 195 943
+ 6531 0
= 7268 1
+ 250 245
= 6374 1
+ 61 1
+ 61 170
= 7272 7273
= 1 409
subst 5447 6 245 943 5466
refl 245
law 7277
subst 7275 245 6 7276 7278
+ 55 6
refl 7280
law 7281
subst 7274 6 245 7279 7282
subst 7271 7230 170 7244 7283
mulS 245 1
law 7285
add0 7264
law 7287
subst 7269 7264 7270 7286 7288
subst 7269 7270 170 7284 7289
mp 7266 7267 7290
intro 7291
mp 7257 7263 7292
intro 7293
mp 7260 7261 7294
intro 7295
mp 7194 943 7296
intro 7297
mp 7196 7252 7298
intro 7299
dne 7300
mp 7194 943 7301
intro 7302
gen 7303
mp 254 7182 7304
intro 7305
dne 7306
intro 7307
mp 249 943 943
intro 7309
intro 7310
mp 257 943 7311
intro 7312
dne 7313
mp 249 7308 7314
mp 7176 943 7315
intro 7316
gen 7317
mp 260 943 7318
intro 7319
dne 7320
intro 7321
gen 7322
mp 7124 7165 7323
gen 7324
mp 263 7112 7325
intro 7326
gen 5641
mp 244 7327 7328
intro 7329
spec 200 1 943
mp 194 7331 5609
intro 7332
gen 7333
mp 239 7330 7334
intro 7335
imp 119 86
= 223 222
= 115 129
imp 7339 86
all 7340
imp 7341 86
= 222 1293
imp 7343 2911
imp 7342 7344
= 1293 223
imp 7346 452
imp 5398 7347
all 7348
spec 228 5 943
spec 7349 17 7350
spec 7345 1 7351
imp 2847 86
imp 7353 2820
spec 208 17 943
spec 7354 5 7355
mp 7337 7356 943
mp 779 7352 7357
* 114 6
= 1 7359
refl 222
law 7361
subst 7360 222 223 943 7362
mp 7338 7358 7363
subst 542 5 17 7364 2456
mp 37 943 7365
intro 7366
= 1293 222
imp 7368 5935
imp 134 7369
= 1737 223
imp 7371 3522
imp 5018 7372
all 7373
spec 228 17 943
spec 7374 5 7375
spec 7370 1 7376
mp 119 7377 943
mp 224 7378 943
mp 37 943 7379
intro 7380
mp 7337 7367 7381
intro 7382
dne 7383
intro 7384
gen 7385
gen 7386
gen 7387
mp 232 7336 7388
intro 7389
* 1 6
= 7391 0
= 129 130
+ 129 0
= 1 7394
refl 3243
law 7396
subst 7395 3243 114 3245 7397
subst 7393 0 1 5607 7398
subst 5112 115 17 943 7399
intro 7400
= 7272 0
= 2139 0
imp 7403 193
spec 220 61 943
spec 7404 1 7405
+ 2138 5
= 7407 1
* 5 170
= 1 7409
mulS 1 5
law 7411
refl 7391
law 7413
subst 7410 7391 7272 7412 7414
subst 7408 7391 0 943 7415
mp 7402 7406 7416
mp 193 7401 7417
intro 7418
+ 7359 7391
+ 7359 0
= 7420 7421
+ 1 7409
= 7423 5508
= 7409 0
imp 7424 7425
* 17 245
+ 1 7427
= 7428 13
= 7427 5
imp 7429 7430
all 7431
spec 46 7391 943
spec 7432 0 7433
spec 7426 7359 7434
* 129 170
+ 7436 7409
= 7437 1
* 115 6
* 4870 170
= 7440 1
* 17 6
* 114 170
= 7443 1
+ 7436 0
= 1 7445
add0 7359
law 7447
refl 7421
law 7449
subst 7446 7421 7359 7448 7450
= 1 7436
refl 7359
law 7453
subst 7452 7359 7442 943 7454
subst 7444 7359 7421 7451 7455
* 1 170
= 7440 7457
refl 7439
law 7459
subst 7458 115 17 943 7460
subst 7441 7442 7421 7456 7461
+ 1417 114
+ 61 7463
+ 1 7464
= 1 7440
* 4525 5446
+ 5 129
+ 51 17
* 7468 7469
= 7470 1
+ 1 61
+ 7472 7463
+ 5 2138
+ 7474 1
+ 5 2139
= 7475 7476
spec 23 1 943
spec 22 61 7478
spec 7477 7463 7479
* 1 5446
* 114 5446
+ 7481 7482
* 5 7469
* 129 7469
+ 7484 7485
= 7486 1
+ 7472 7482
+ 7474 7485
= 7489 7475
= 7485 1
+ 114 1417
spec 4140 1417 4141
+ 6857 150
* 129 51
+ 7495 148
= 7496 1
+ 114 150
+ 129 148
= 7499 130
refl 7498
law 7501
subst 7500 150 1417 1466 7502
+ 1 148
= 7496 7504
spec 53 114 943
refl 7494
law 7507
subst 7505 6857 114 7506 7508
subst 7497 7498 7492 7503 7509
* 129 233
+ 7495 354
= 7511 7512
* 364 8
+ 620 365
= 7514 7515
all 7516
spec 71 114 943
spec 7517 51 7518
spec 7513 5 7519
subst 7491 7494 7492 7510 7520
subst 7491 7492 7463 7493 7521
refl 7488
law 7523
subst 7490 7482 7463 7522 7524
+ 1 7485
= 7486 7526
= 7484 1
+ 52 61
+ 6872 2138
+ 1 2138
= 7530 7531
spec 53 1 943
refl 7529
law 7534
subst 7532 52 1 7533 7535
* 5 233
+ 6872 56
= 7537 7538
spec 71 1 943
spec 70 51 7540
spec 7539 5 7541
subst 7528 7529 7472 7536 7542
refl 7483
law 7544
subst 7527 7481 7472 7543 7545
subst 7487 7488 7473 7525 7546
* 7468 1
+ 56 354
= 7548 7549
spec 77 1 943
spec 76 114 7551
spec 7550 5446 7552
subst 7471 7483 7473 7547 7553
subst 7471 7473 7465 7480 7554
* 4525 6
* 7468 170
= 7557 7548
refl 7556
law 7559
subst 7558 6 5446 5464 7560
spec 4140 1 4141
subst 7458 115 4525 7562 7460
subst 7441 7556 7467 7561 7563
subst 7441 7467 7465 7555 7564
subst 7466 7439 7465 7565 7460
+ 7463 7472
+ 836 129
+ 7568 7474
= 7569 1
+ 61 114
+ 1 7571
+ 1417 7572
+ 2138 129
+ 5 7574
+ 836 7575
= 7576 1
+ 1417 7571
+ 1 7578
+ 836 7574
+ 5 7580
= 7581 8
+ 836 2139
+ 836 1
+ 2138 7584
= 7583 7585
+ 1414 8
+ 1414 1
+ 5 7588
= 7587 7589
all 7590
spec 34 1417 943
spec 7591 61 7592
spec 7586 114 7593
refl 7579
law 7595
subst 7582 7578 7464 7594 7596
+ 836 8
+ 5 7584
= 7598 7599
spec 7591 1 7592
spec 7600 7571 7601
subst 7577 7579 7465 7597 7602
+ 114 7472
+ 1417 7604
+ 129 7474
+ 836 7606
= 7607 7584
= 7606 1
+ 114 61
+ 1 7610
+ 129 2138
+ 5 7612
= 7613 8
spec 4140 61 4141
refl 7611
law 7616
subst 7614 7610 7571 7615 7617
+ 129 8
+ 5 130
= 7619 7620
+ 364 8
+ 5 4249
= 7622 7623
all 7624
spec 34 114 943
spec 7625 1 7626
spec 7621 61 7627
subst 7609 7611 7572 7618 7628
refl 7605
law 7630
subst 7608 7604 7572 7629 7631
+ 7568 1
+ 836 130
= 7633 7634
+ 1414 5
+ 7636 1
= 7637 7587
all 7638
spec 23 1417 943
spec 7639 114 7640
spec 7635 7472 7641
subst 7570 7605 7573 7632 7642
subst 7570 7573 7465 7603 7643
+ 7463 7391
+ 7568 7409
= 7646 7633
= 7409 1
= 7409 56
subst 7649 6 5446 5464 7414
subst 7648 7481 7472 7543 7650
refl 7645
law 7652
subst 7647 7391 7472 7651 7653
= 7437 7423
= 7436 1
= 7436 354
subst 7657 6 5446 5464 7454
subst 7656 7482 7463 7522 7658
refl 7420
law 7660
subst 7655 7359 7463 7659 7661
subst 7438 7645 7567 7654 7662
subst 7438 7567 7465 7644 7663
subst 7438 7465 7439 7566 7664
subst 7438 7439 7421 7462 7665
mp 7422 7435 7666
mp 7392 7419 7667
mp 5935 943 7668
intro 7669
gen 7670
mp 118 943 7671
intro 7672
dne 7673
intro 7674
intro 7675
gen 7676
gen 7677
gen 7678
mp 229 7390 7679
intro 7680
+ 5 195
= 7682 0
= 195 0
imp 7683 7684
imp 219 7685
all 7686
= 5508 0
imp 7688 854
ind 219
mp 7689 7690 6976
= 9 0
nz 8
law 7693
s 18
= 7695 1
+ 17 6
= 1 7697
addS 5 1
law 7699
refl 7682
law 7701
subst 7698 7682 9 7700 7702
subst 7696 7682 0 943 7703
mp 7692 7694 7704
intro 7705
dne 7706
intro 7707
intro 7708
gen 7709
mp 7687 7691 7710
gen 7711
mp 221 7681 7712
intro 7713
= 171 17
imp 7715 86
all 7716
imp 7717 86
spec 183 5 943
spec 5491 1 5492
spec 2859 5 7720
imp 454 2857
imp 123 7722
spec 212 5 943
spec 7723 1 7724
mp 110 7725 943
mp 189 7726 943
mp 188 7721 7727
mp 206 7728 943
mp 7718 7719 7729
intro 7730
dne 7731
intro 7732
intro 7733
gen 7734
gen 7735
mp 217 7714 7736
intro 7737
mp 194 7331 943
= 410 114
imp 7740 86
all 7741
imp 7742 86
spec 7741 1 943
+ 409 5
= 7745 1
= 1 135
refl 137
law 7748
subst 7747 137 17 943 7749
subst 523 17 137 7750 4981
= 7745 130
+ 51 4525
+ 114 195
+ 129 6
= 1 7755
= 7755 1
+ 114 233
+ 129 5446
= 7759 1
+ 51 115
+ 51 4870
= 7762 233
refl 7761
law 7764
subst 7763 115 4525 7562 7765
+ 129 233
+ 51 130
= 7767 7768
spec 7625 51 7626
spec 7769 1 7770
subst 7760 7761 7753 7766 7771
= 7755 130
refl 7754
law 7774
subst 7773 195 233 5520 7775
subst 7757 7758 7753 7772 7776
subst 7756 7754 7753 7777 7775
+ 51 114
+ 7779 1
+ 51 129
+ 7781 5
= 7782 1
+ 7781 1
= 7784 7768
+ 5446 1
+ 51 8
= 7786 7787
all 7788
spec 23 51 943
spec 7789 114 7790
spec 7785 1 7791
subst 7783 7761 7753 7766 7792
= 7745 13
= 409 1
spec 4140 51 4141
= 1 5425
= 5425 1
s 3243
s 7394
= 7800 195
refl 7799
law 7802
subst 7801 3243 114 3245 7803
addS 114 0
law 7805
subst 7798 7799 245 7804 7806
refl 5412
law 7808
subst 7797 5412 245 7807 7809
subst 7795 5412 7779 7796 7810
refl 431
law 7812
subst 7794 245 7779 7811 7813
subst 7746 7780 7753 7793 7814
subst 7746 7753 7754 7778 7815
subst 7752 195 5 7013 7816
subst 7746 137 17 7751 7817
mp 2850 7744 7818
intro 7819
mp 7743 943 7820
intro 7821
gen 7822
mp 198 7739 7823
intro 7824
dne 7825
mp 2853 943 7826
intro 7827
= 114 115
= 1 3243
add0 17
law 7831
refl 5452
law 7833
subst 7830 5452 17 7832 7834
subst 7829 0 1 5607 7835
subst 3497 25 5 943 7836
mp 37 943 7837
intro 7838
dne 7839
mp 2853 943 7840
intro 7841
mp 194 7828 7842
intro 7843
dne 7844
mp 2853 943 7845
intro 7846
gen 7847
mp 109 943 7848
intro 7849
dne 7850
intro 7851
intro 7852
gen 7853
gen 7854
mp 213 7738 7855
intro 7856
imp 188 86
= 8 170
imp 7859 86
all 7860
imp 7861 86
imp 7858 7862
all 7863
imp 208 7864
all 7865
imp 104 86
imp 7867 510
all 7868
ind 208
mp 104 943 5545
intro 7871
dne 7872
intro 7873
gen 7874
mp 7869 7870 7875
= 8 409
imp 7877 86
all 7878
imp 7879 86
spec 177 1 943
spec 176 17 7881
spec 7354 1 943
imp 2847 6053
spec 177 17 943
spec 7884 1 7885
mp 123 7886 943
subst 5488 195 5 7013 7887
mp 2853 943 7888
intro 7889
mp 5239 7883 7890
mp 5243 7882 7891
subst 7880 195 5 7013 7892
mp 2749 943 7893
intro 7894
gen 7895
mp 198 7739 7896
intro 7897
dne 7898
mp 7862 943 7899
intro 7900
= 8 245
imp 7902 86
all 7903
imp 7904 86
spec 104 6 943
subst 7905 0 1 5607 7906
mp 7862 943 7907
intro 7908
mp 194 7901 7909
intro 7910
dne 7911
intro 7912
gen 7913
intro 7914
gen 7915
mp 7866 7876 7916
mp 209 7857 7917
intro 7918
imp 7684 86
= 6 195
imp 7921 86
all 7922
imp 7923 86
imp 7920 7924
imp 200 7925
all 7926
imp 854 86
= 0 195
imp 7929 86
all 7930
imp 7931 86
imp 7928 7932
ind 200
mp 854 943 2212
intro 7935
dne 7936
intro 7937
mp 7933 7934 7938
= 195 195
spec 7922 1 943
refl 195
law 7942
mp 7940 7941 7943
intro 7944
intro 7945
intro 7946
gen 7947
mp 7927 7939 7948
mp 201 7919 7949
intro 7950
mp 188 7721 943
spec 112 1 943
spec 111 5 7953
subst 542 5 1 943 2456
mp 2111 7954 7955
mp 206 7952 7956
mp 7718 7719 7957
intro 7958
intro 7959
gen 7960
gen 7961
mp 192 7951 7962
intro 7963
nz 1
law 7965
= 7682 4058
+ 1 6
= 7968 5508
= 6 0
imp 7969 7970
+ 1 170
= 7972 13
= 170 5
imp 7973 7974
all 7975
spec 46 195 943
spec 7976 0 7977
spec 7971 5 7978
= 7697 1
+ 170 5
= 7981 1
= 1 5452
refl 4058
law 7984
subst 7983 4058 5 4060 7985
subst 7982 5 4058 7986 943
+ 51 13
= 1 7981
+ 7469 5
= 7990 1
+ 51 18
= 7992 233
refl 7787
law 7994
subst 7993 8 13 4960 7995
+ 7469 1
+ 51 25
= 7997 7998
spec 7789 5 7790
spec 7999 1 8000
subst 7991 7787 7988 7996 8001
= 7981 13
refl 7
law 8004
subst 8003 6 5446 5464 8005
subst 7982 7786 7988 8002 8006
subst 7989 7 7988 8007 8005
+ 5 233
+ 17 5446
= 8010 1
+ 17 233
= 8012 7998
+ 114 8
+ 5 115
= 8014 8015
all 8016
spec 34 5 943
spec 8017 51 8018
spec 8013 1 8019
subst 8011 7787 7988 7996 8020
= 7697 25
subst 8022 195 233 5520 7702
subst 7980 8009 7988 8021 8023
subst 7980 7988 7 8008 8024
subst 7980 7 4058 7987 8025
mp 7967 7979 8026
mp 7684 7966 8027
mp 86 943 8028
intro 8029
gen 8030
mp 181 943 8031
intro 8032
dne 8033
intro 8034
gen 8035
mp 184 7964 8036
intro 8037
spec 5476 1 943
+ 245 5
= 8040 195
= 1 137
refl 25
law 8043
subst 8042 25 5 943 8044
subst 542 5 25 8045 2456
= 8040 1
+ 51 42
s 25
s 137
= 1 8050
= 8050 1
+ 42 51
+ 4494 51
= 8054 1
+ 1 7469
= 8009 7787
spec 34 1 943
spec 33 51 8058
spec 8057 17 8059
+ 1 5384
+ 5 5412
= 8062 8
spec 4526 51 4527
refl 8061
law 8065
subst 8063 5384 7469 8064 8066
+ 4494 1
= 8068 8015
spec 22 17 7478
spec 8069 51 8070
subst 8055 8061 8056 8067 8071
subst 8055 8056 8048 8060 8072
s 42
= 1 8054
+ 42 0
s 8076
+ 4494 0
s 8078
= 8079 195
add0 42
law 8081
refl 8077
law 8083
subst 8080 8076 42 8082 8084
addS 42 0
law 8086
subst 8055 8077 8074 8085 8087
refl 8053
law 8089
subst 8075 8053 8074 8088 8090
= 8050 195
refl 8049
law 8093
subst 8092 25 42 4528 8094
subst 8052 8074 8053 8091 8095
subst 8052 8053 8048 8073 8096
subst 8051 8049 8048 8097 8094
+ 7779 5
= 8099 1
+ 51 137
= 8101 233
refl 7998
law 8103
subst 8102 25 42 4528 8104
= 7780 7761
spec 7789 17 7790
spec 8106 1 8107
subst 8100 7998 8048 8105 8108
= 8040 13
= 245 1
= 1 5412
= 5412 1
= 7799 195
refl 5453
law 8115
subst 8114 5452 17 7832 8116
addS 17 0
law 8118
subst 8113 5453 170 8117 8119
refl 5384
law 8121
subst 8112 5384 170 8120 8122
subst 8111 5384 7469 8064 8123
refl 171
law 8125
subst 8110 170 7469 8124 8126
subst 8047 7997 8048 8109 8127
subst 8047 8048 8049 8098 8128
subst 8041 25 5 8046 8129
mp 172 8039 8130
intro 8131
mp 5478 943 8132
intro 8133
gen 8134
mp 109 943 8135
intro 8136
dne 8137
intro 8138
gen 8139
gen 8140
mp 178 8038 8141
intro 8142
spec 132 1 943
+ 115 5
= 8145 18
= 4998 115
= 4870 114
imp 8147 8148
+ 364 17
+ 8150 1
= 8151 8
= 8150 5
imp 8152 8153
all 8154
spec 40 115 943
spec 8155 17 8156
spec 8149 5 8157
+ 4870 17
= 8159 1
+ 1 4494
+ 135 5
= 1 8162
= 8162 1
+ 4789 5
= 8165 1
+ 5 4525
spec 8017 1 8018
spec 32 114 8168
+ 17 4870
= 8170 25
refl 8015
law 8172
subst 8171 115 4525 7562 8173
+ 4789 1
+ 17 130
= 8175 8176
= 161 8014
all 8178
spec 23 5 943
spec 8179 114 8180
spec 8177 1 8181
subst 8166 8015 8167 8174 8182
subst 8166 8167 8161 8169 8183
= 8162 13
refl 161
law 8186
subst 8185 137 4494 4814 8187
subst 8164 8068 8161 8184 8188
subst 8163 161 8161 8189 8187
+ 4525 5
+ 7468 17
= 8192 1
+ 1 137
+ 5 135
= 8195 8
refl 8194
law 8197
subst 8196 137 4494 4814 8198
+ 7468 1
= 8200 7620
spec 22 114 7478
spec 8201 5 8202
subst 8193 8194 8161 8199 8203
= 8159 42
refl 8145
law 8206
subst 8205 115 4525 7562 8207
subst 8160 8191 8161 8204 8208
subst 8160 8161 161 8190 8209
subst 8160 161 18 943 8210
mp 8146 8158 8211
mp 116 8144 8212
intro 8213
mp 134 943 8214
intro 8215
gen 8216
mp 164 943 8217
intro 8218
dne 8219
intro 8220
gen 8221
gen 8222
gen 8223
mp 169 8143 8224
intro 8225
= 5751 148
imp 8227 86
all 8228
imp 8229 86
+ 1423 1
= 8231 1421
imp 8232 86
all 8233
imp 8234 86
+ 1417 354
+ 1421 8236
= 8237 148
spec 8233 8236 943
+ 836 61
+ 1423 8240
= 8241 2453
+ 817 17
= 1 8243
refl 5009
law 8245
subst 8244 5009 129 943 8246
subst 3312 129 5009 8247 6212
* 8243 5
+ 836 8249
+ 1423 8250
* 8243 1
= 8251 8252
= 1 4870
refl 115
law 8255
subst 8254 115 17 943 8256
subst 523 17 115 8257 4981
= 8251 1
+ 1417 1414
+ 1524 8260
+ 61 8261
* 5009 115
* 8243 4870
= 1 8264
= 8264 1
+ 5 364
* 8267 4525
+ 17 817
* 8269 7468
= 8270 1
+ 61 1417
+ 1524 1414
+ 8272 8273
+ 2138 836
+ 1594 2232
+ 8275 8276
= 8277 1
+ 1417 8273
+ 61 8279
+ 836 8276
+ 2138 8281
= 8282 2139
+ 1594 1
+ 836 8284
+ 1594 7584
= 8285 8286
spec 7591 1524 7592
spec 8287 1414 8288
refl 8280
law 8290
subst 8283 8279 8261 8289 8291
+ 8275 1
= 8293 7585
+ 841 5
+ 8295 1
+ 841 8
= 8296 8297
all 8298
spec 23 61 943
spec 8299 1417 8300
spec 8294 8273 8301
subst 8278 8280 8262 8292 8302
* 5 4525
* 364 4525
+ 8304 8305
* 17 7468
* 817 7468
+ 8307 8308
= 8309 1
+ 8272 8305
+ 8275 8308
= 8312 8293
= 8308 1
+ 365 1421
+ 1006 1423
= 8316 1
+ 1524 1421
+ 1594 1423
= 8319 8284
refl 8318
law 8321
subst 8320 1421 1414 1429 8322
+ 1 1423
= 8316 8324
refl 8315
law 8326
subst 8325 365 1524 1715 8327
subst 8317 8318 8273 8323 8328
* 817 8
+ 1006 1031
= 8330 8331
spec 5297 1 5298
spec 8332 114 8333
subst 8314 8315 8273 8329 8334
refl 8311
law 8336
subst 8313 8305 8273 8335 8337
+ 1 8308
= 8309 8339
= 8307 1
+ 56 1417
+ 66 836
+ 1 836
= 8343 8344
= 67 1916
spec 63 5 943
spec 8346 1 8347
refl 8342
law 8349
subst 8345 56 61 8348 8350
* 114 8
+ 150 359
= 8352 8353
all 8354
spec 71 5 943
spec 8355 1 8356
spec 69 114 8357
subst 8341 8342 8272 8351 8358
refl 8306
law 8360
subst 8340 8304 8272 8359 8361
subst 8310 8311 8274 8338 8362
* 8269 1
+ 67 1031
= 8364 8365
* 137 1
+ 359 56
= 8367 8368
all 8369
spec 77 5 943
spec 8370 364 8371
spec 8366 4525 8372
subst 8271 8306 8274 8363 8373
subst 8271 8274 8262 8303 8374
* 8267 115
* 8269 4870
= 8377 8364
refl 8376
law 8379
subst 8378 115 4525 7562 8380
* 1 4870
= 8264 8382
spec 4595 5 4596
refl 8263
law 8385
subst 8383 5009 8267 8384 8386
subst 8266 8376 8268 8381 8387
subst 8266 8268 8262 8375 8388
subst 8265 8263 8262 8389 8386
+ 1524 1417
+ 61 8391
+ 1414 8392
+ 1594 836
+ 2138 8394
+ 2232 8395
= 8396 1
+ 1414 8391
+ 61 8398
+ 2232 8394
+ 2138 8400
= 8401 2139
= 8400 1
+ 1414 1417
+ 1524 8404
+ 2232 836
+ 1594 8406
= 8407 8284
+ 2232 1
+ 1 2232
= 8409 8410
spec 15 1414 943
spec 8411 1417 8412
refl 8405
law 8414
subst 8408 8404 8260 8413 8415
+ 2232 8284
+ 1594 8409
= 8417 8418
+ 1767 8
+ 1767 1
+ 5 8421
= 8420 8422
all 8423
spec 34 1414 943
spec 8424 1524 8425
spec 8419 1417 8426
subst 8403 8405 8261 8416 8427
refl 8399
law 8429
subst 8402 8398 8261 8428 8430
+ 2232 2139
+ 2138 8409
= 8432 8433
spec 8424 61 8425
spec 8434 8391 8435
subst 8397 8399 8262 8431 8436
* 5009 1
+ 1417 8438
+ 1414 8439
+ 2232 8250
= 8441 8409
= 8250 1
+ 61 1524
+ 1417 8444
+ 2138 1594
+ 836 8446
= 8447 1
+ 1417 1524
+ 61 8449
+ 836 1594
+ 2138 8451
= 8452 2139
= 7584 8344
spec 15 1417 943
spec 8454 1524 8455
refl 8450
law 8457
subst 8453 8449 8391 8456 8458
spec 7586 1524 7593
subst 8448 8450 8392 8459 8460
= 8250 7584
= 8249 1
* 8267 1
* 8269 5
= 8465 1
+ 56 365
+ 66 1006
= 8468 1
+ 61 365
+ 2138 1006
= 8471 2139
refl 8470
law 8473
subst 8472 365 1524 1715 8474
= 8468 5266
refl 8467
law 8477
subst 8476 56 61 8348 8478
subst 8469 8470 8444 8475 8479
spec 8366 1 8372
subst 8466 8467 8444 8480 8481
= 8249 61
refl 8438
law 8484
subst 8483 5009 8267 8384 8485
subst 8463 8464 8444 8482 8486
refl 8439
law 8488
subst 8462 8438 8444 8487 8489
subst 8443 8445 8392 8461 8490
refl 8440
law 8492
subst 8442 8439 8392 8491 8493
+ 1 8250
= 8251 8495
+ 1421 8439
refl 8497
law 8498
subst 8496 1421 1414 1429 8499
subst 8259 8440 8393 8494 8500
subst 8259 8393 8262 8437 8501
subst 8259 8262 8263 8390 8502
subst 8253 115 17 8258 8503
subst 8242 5009 129 8248 8504
mp 8238 8239 8505
intro 8506
mp 8235 943 8507
intro 8508
gen 8509
mp 118 943 8510
intro 8511
dne 8512
mp 8230 943 8513
intro 8514
gen 8515
mp 133 943 8516
intro 8517
dne 8518
intro 8519
intro 8520
gen 8521
gen 8522
gen 8523
gen 8524
mp 160 8226 8525
intro 8526
+ 364 114
+ 8528 1
= 8529 135
imp 8530 86
all 8531
imp 8532 86
+ 817 129
+ 8534 1
= 8535 8528
imp 8536 86
all 8537
imp 8538 86
+ 8528 8
= 8540 135
spec 8537 8 943
+ 8534 18
= 8543 4525
+ 8243 1
= 8543 8545
= 8543 1
+ 114 364
+ 5 8548
+ 1 8549
+ 5009 115
+ 8243 4870
= 1 8552
= 8552 1
+ 8267 4525
+ 8269 7468
= 8556 1
+ 1 8548
+ 5 8558
spec 32 8548 8168
+ 364 4525
+ 5 8561
+ 817 7468
+ 17 8563
= 8564 25
= 8563 1
+ 1 8528
+ 5 8534
= 8568 8
spec 4595 114 4596
refl 8567
law 8571
subst 8569 8528 8548 8570 8572
+ 1062 8
+ 5 4723
= 8574 8575
all 8576
spec 34 364 943
spec 8577 1 8578
spec 4485 114 8579
subst 8566 8567 8558 8573 8580
refl 8562
law 8582
subst 8565 8561 8558 8581 8583
+ 8269 1
+ 17 4483
= 8585 8586
spec 8179 364 8180
spec 8587 4525 8588
subst 8557 8562 8559 8584 8589
subst 8557 8559 8550 8560 8590
+ 8267 115
+ 8269 4870
= 8593 8585
refl 8592
law 8595
subst 8594 115 4525 7562 8596
+ 1 4870
= 8552 8598
refl 8551
law 8600
subst 8599 5009 8267 8384 8601
subst 8554 8592 8555 8597 8602
subst 8554 8555 8550 8591 8603
subst 8553 8551 8550 8604 8601
+ 8548 13
+ 129 817
+ 8607 4938
= 8608 1
+ 1 8267
+ 114 8610
+ 5 8269
+ 129 8612
= 8613 1
+ 114 8267
+ 1 8615
+ 129 8269
+ 5 8617
= 8618 8
+ 129 25
= 8620 8176
spec 7625 5 7626
spec 8621 364 8622
refl 8616
law 8624
subst 8619 8615 8549 8623 8625
spec 7621 8267 7627
subst 8614 8616 8550 8626 8627
+ 364 13
+ 114 8629
+ 817 4938
+ 129 8631
= 8632 130
= 8631 1
+ 1 5009
+ 5 8243
= 8636 8
refl 8635
law 8638
subst 8637 5009 8267 8384 8639
spec 4485 5 8579
subst 8634 8635 8610 8640 8641
refl 8630
law 8643
subst 8633 8629 8610 8642 8644
+ 8607 1
+ 129 4483
= 8646 8647
= 5010 7622
all 8649
spec 23 114 943
spec 8650 364 8651
spec 8648 13 8652
subst 8609 8630 8611 8645 8653
subst 8609 8611 8550 8628 8654
+ 8548 8
+ 8607 18
= 8657 8646
refl 8656
law 8659
subst 8658 8 13 4960 8660
+ 1 18
= 8543 8662
refl 8540
law 8664
subst 8663 8528 8548 8570 8665
subst 8547 8656 8606 8661 8666
subst 8547 8606 8550 8655 8667
subst 8547 8550 8551 8605 8668
subst 8546 115 17 8258 8669
subst 8544 5009 129 8248 8670
mp 8541 8542 8671
intro 8672
mp 8539 943 8673
intro 8674
gen 8675
mp 118 943 8676
intro 8677
dne 8678
mp 8533 943 8679
intro 8680
gen 8681
mp 133 943 8682
intro 8683
dne 8684
intro 8685
intro 8686
gen 8687
gen 8688
gen 8689
gen 8690
mp 147 8527 8691
intro 8692
= 7619 17
spec 6071 8 943
+ 364 18
= 8696 1
= 8696 13
= 1 8150
refl 4870
law 8700
subst 8699 4870 114 943 8701
subst 3166 114 4870 8702 5895
+ 1 7468
+ 8150 5
= 1 8705
= 8705 1
+ 17 364
+ 8708 5
= 8709 1
+ 5 4139
spec 32 129 8168
+ 17 5009
= 8713 25
spec 4251 1 4252
refl 7620
law 8716
subst 8714 130 4139 8715 8717
+ 8708 1
+ 17 4249
= 8719 8720
spec 8179 129 8180
spec 8721 1 8722
subst 8710 7620 8711 8718 8723
subst 8710 8711 8704 8712 8724
= 8705 13
spec 4251 5 4252
refl 4998
law 8728
subst 8726 4870 7468 8727 8729
subst 8707 8200 8704 8725 8730
subst 8706 4998 8704 8731 8729
+ 129 13
+ 364 4938
= 8734 1
+ 5 8150
= 8736 8
refl 8598
law 8738
subst 8737 4870 7468 8727 8739
spec 4486 1 4487
spec 7624 5 8741
subst 8735 8598 8704 8740 8742
= 8696 4249
refl 7619
law 8745
subst 8744 8 13 4960 8746
subst 8697 8733 8704 8743 8747
subst 8697 8704 4998 8732 8748
subst 8698 4870 114 8703 8749
subst 8697 115 17 8258 8750
mp 8694 8695 8751
intro 8752
mp 6073 943 8753
intro 8754
gen 8755
mp 118 943 8756
intro 8757
dne 8758
mp 5398 943 8759
intro 8760
gen 8761
mp 118 943 8762
intro 8763
dne 8764
intro 8765
intro 8766
gen 8767
gen 8768
gen 8769
mp 128 8693 8770
intro 8771
= 4058 1
spec 108 0 943
= 5452 1
subst 8775 5 1 943 4060
mp 8773 8774 8776
intro 8777
intro 8778
gen 8779
gen 8780
mp 113 8772 8781
intro 8782
spec 102 1 943
mp 3 8784 3448
intro 8785
gen 8786
mp 105 8783 8787
intro 8788
= 5508 1
spec 97 0 943
mp 8790 8791 5512
intro 8792
gen 8793
mp 100 8789 8794
intro 8795
* 1 0
= 8797 0
spec 92 0 943
mul0 1
law 8800
mp 8798 8799 8801
intro 8802
gen 8803
mp 95 8796 8804
intro 8805
spec 87 51 943
mp 53 8807 7533
intro 8808
gen 8809
mp 90 8806 8810
intro 8811
* 66 195
* 17 223
= 8813 8814
imp 81 8815
all 8816
* 56 0
* 5 8797
= 8818 8819
ind 81
* 66 0
= 8822 1
= 3232 67
= 1 6962
refl 8797
law 8826
subst 8825 8797 0 8801 8827
refl 6962
law 8829
subst 8824 0 8797 8828 8830
= 1 3232
mul0 5
law 8833
subst 8832 6962 0 8834 8830
subst 2876 6962 8819 8831 8835
mul0 56
law 8837
subst 8823 0 8819 8836 8838
mp 8820 8821 8839
* 293 6
= 8841 1
+ 79 66
* 293 5
+ 8844 293
= 8845 1
+ 80 66
* 114 66
+ 8848 293
= 8849 1
+ 56 5
* 17 8851
+ 66 17
* 114 8853
= 8854 359
= 1 7442
mulS 5 1
law 8857
refl 223
law 8859
subst 8856 223 8851 8858 8860
refl 8852
law 8862
subst 8855 8851 223 8861 8863
= 1 8854
* 114 268
+ 8848 359
= 8866 8867
* 129 8
+ 446 354
= 8869 8870
all 8871
spec 71 17 943
spec 8872 56 8873
spec 8868 5 8874
subst 8865 8852 8847 8875 8863
subst 8850 8852 8814 8864 8876
+ 1 293
= 8845 8878
refl 8843
law 8880
subst 8879 79 80 943 8881
subst 8846 8847 8814 8877 8882
mulS 66 1
law 8884
subst 8842 8843 8814 8883 8885
intro 8886
gen 8887
mp 8817 8840 8888
gen 8889
gen 8890
mp 84 8812 8891
intro 8892
* 4970 5
= 8894 1
* 1 18
* 5 4970
= 8897 1
+ 1916 61
+ 1417 2138
= 8900 1
+ 67 61
+ 150 2138
= 8903 466
spec 63 1 943
spec 62 5 8905
refl 8902
law 8907
subst 8904 61 56 8906 8908
= 8900 7531
spec 62 17 8905
refl 8899
law 8912
subst 8910 1916 67 8911 8913
subst 8901 8902 74 8909 8914
* 5 115
+ 1417 56
= 8916 8917
spec 70 17 7540
spec 8918 5 8919
subst 8898 8899 74 8915 8920
* 4970 1
* 1 4970
= 8922 8923
spec 63 18 943
spec 8924 1 8925
subst 8895 8896 74 8921 8926
gen 8927
gen 8928
gen 8929
mp 78 8893 8930
intro 8931
* 17 7682
+ 66 222
= 8933 8934
imp 69 8935
all 8936
* 5 5508
+ 56 6962
= 8938 8939
ind 69
* 17 4058
= 8942 1
= 66 1
+ 56 0
+ 66 0
= 8946 268
refl 8945
law 8948
subst 8947 0 6962 8835 8949
= 1 8946
add0 56
law 8952
subst 8951 8945 56 8953 8949
subst 8944 8945 8939 8950 8954
= 8942 67
refl 8938
law 8957
subst 8956 5508 1 5512 8958
subst 8943 56 8939 8955 8959
mp 8940 8941 8960
* 114 7697
= 8962 1
* 17 9
* 114 7695
= 8965 1
+ 65 17
* 114 18
+ 8968 114
= 8969 1
+ 68 17
+ 293 150
+ 8972 114
= 8973 1
+ 67 17
+ 66 8975
+ 150 114
+ 293 8977
= 8978 294
mulS 17 1
law 8980
subst 7360 222 8975 8981 7362
refl 8976
law 8983
subst 8979 8975 222 8982 8984
+ 8972 1
+ 293 466
= 8986 8987
+ 3504 1
+ 436 8
= 8989 8990
all 8991
spec 23 66 943
spec 8992 67 8993
spec 8988 17 8994
subst 8974 8976 8934 8985 8995
= 8969 4525
refl 8967
law 8998
subst 8997 65 68 943 8999
subst 8970 8971 8934 8996 9000
mulS 17 8
law 9002
subst 8966 8967 8934 9001 9003
= 8962 359
refl 8933
law 9006
subst 9005 7682 9 7700 9007
subst 8963 8964 8934 9004 9008
intro 9009
gen 9010
mp 8937 8961 9011
gen 9012
gen 9013
mp 72 8932 9014
intro 9015
* 195 5
= 223 9017
imp 62 9018
all 9019
= 8797 48
ind 62
= 6962 1
subst 9023 0 48 5903 8801
mp 9021 9022 9024
= 7442 1
= 8853 1
+ 61 5
* 6 17
= 1 9029
spec 59 1 943
spec 58 5 9031
refl 9017
law 9033
subst 9030 9017 9028 9032 9034
= 8853 42
refl 8851
law 9037
subst 9036 56 61 943 9038
subst 9027 9028 9017 9035 9039
subst 9026 8851 9017 9040 8858
intro 9041
gen 9042
mp 9020 9025 9043
gen 9044
mp 64 9016 9045
intro 9046
* 6 195
+ 223 195
= 9048 9049
imp 58 9050
all 9051
+ 8797 0
= 7147 9053
ind 58
= 7151 1
+ 6962 0
= 1 9057
add0 8797
law 9059
refl 9053
law 9061
subst 9058 9053 8797 9060 9062
subst 2876 8797 9053 9063 8828
subst 9056 0 9053 9064 7155
mp 9054 9055 9065
* 170 6
= 9067 1
+ 6099 170
= 9069 1
+ 57 6
+ 66 5
+ 9072 170
= 9073 1
+ 57 5
s 9075
+ 9072 17
s 9077
= 9078 1
+ 8851 1
s 9080
+ 8853 5
s 9082
= 9083 1
+ 8851 195
+ 8853 6
= 9086 7968
refl 9085
law 9088
subst 9087 8851 223 8861 9089
= 1 9086
addS 8851 1
law 9092
subst 9091 9085 9081 9093 9089
subst 9084 9085 9049 9090 9094
= 9078 195
+ 9072 1
+ 268 5
= 9097 9098
+ 3439 1
+ 294 5
= 9100 9101
all 9102
spec 29 56 943
spec 9103 1 9104
spec 9099 5 9105
refl 9076
law 9107
subst 9096 9075 9080 9106 9108
subst 9079 9081 9049 9095 9109
addS 57 5
law 9111
subst 9074 9076 9049 9110 9112
= 9069 7972
subst 9114 55 57 943 7282
subst 9070 9071 9049 9113 9115
mulS 6 1
law 9117
subst 9068 7280 9049 9116 9118
intro 9119
gen 9120
mp 9052 9066 9121
gen 9122
mp 60 9047 9123
intro 9124
= 6872 1
+ 8797 1
+ 6962 5
= 9128 1
= 9128 13
refl 9127
law 9131
subst 9130 8797 0 8801 9132
subst 9129 2 1 3448 9133
mulS 1 0
law 9135
subst 9126 9127 1 9134 9136
gen 9137
mp 54 9125 9138
intro 9139
* 0 195
= 9141 0
imp 49 9142
all 9143
* 0 0
= 9145 0
ind 49
mul0 0
law 9148
mp 9146 9147 9149
* 0 6
= 9151 1
+ 48 0
+ 864 0
= 9154 1
add0 48
law 9156
subst 9155 48 0 943 9157
mulS 0 1
law 9159
subst 9152 9153 0 9158 9160
intro 9161
gen 9162
mp 9144 9150 9163
mp 50 9140 9164
intro 9165
= 115 25
imp 9167 5935
= 130 8
imp 9169 3522
all 9170
spec 40 17 943
spec 9171 5 9172
spec 9168 1 9173
= 137 1
= 4494 1
spec 14 5 5502
subst 9176 13 8 9177 943
subst 9175 42 8 9178 4528
mp 36 9174 9179
intro 9180
gen 9181
gen 9182
gen 9183
mp 47 9166 9184
intro 9185
+ 17 195
= 9187 7682
imp 9188 37
imp 38 9189
all 9190
= 4058 5508
imp 9192 106
ind 38
subst 8775 5508 1 5512 943
subst 453 4058 1 9195 7986
intro 9196
mp 9193 9194 9197
= 8049 9
inj 25 8
law 9200
+ 114 6
= 9202 1
subst 9203 7682 9 7700 943
= 1 9202
addS 17 1
law 9206
refl 9187
law 9208
subst 9205 9187 8049 9207 9209
subst 8052 9187 9 9204 9210
mp 9199 9201 9211
mp 36 943 9212
intro 9213
intro 9214
gen 9215
mp 9191 9198 9216
gen 9217
gen 9218
mp 41 9186 9219
intro 9220
+ 114 18
= 9222 1
+ 4970 5
= 9224 1
+ 4938 1
+ 5064 1
+ 17 115
= 9227 9228
spec 8179 17 8180
spec 9229 1 9230
= 9224 13
spec 4526 5 4527
refl 19
law 9234
subst 9232 18 4938 9233 9235
subst 9225 9226 31 9231 9236
= 1 9224
+ 4970 1
+ 114 25
= 9239 9240
= 4998 7619
all 9242
spec 23 17 943
spec 9243 5 9244
spec 9241 1 9245
subst 9238 19 20 9246 9235
subst 9223 19 31 9237 9247
gen 9248
gen 9249
gen 9250
mp 35 9221 9251
intro 9252
+ 17 13
+ 137 17
= 1 9255
spec 9243 1 9244
spec 8178 5 9257
refl 26
law 9259
subst 9256 26 9254 9258 9260
= 9222 115
refl 20
law 9263
subst 9262 8 13 4960 9264
subst 9223 9254 26 9261 9265
subst 9225 20 26 9266 9246
gen 9267
gen 9268
gen 9269
mp 30 9253 9270
intro 9271
+ 18 195
+ 17 7682
= 9273 9274
imp 21 9275
all 9276
+ 8 0
+ 5 5508
= 9278 9279
ind 21
+ 18 0
= 9282 1
= 18 25
= 1 4058
refl 5508
law 9286
subst 9285 5508 1 5512 9287
refl 8
law 9289
subst 9284 1 5508 9288 9290
add0 8
law 9292
subst 9283 8 9279 9291 9293
mp 9280 9281 9294
+ 4970 6
= 9296 1
s 19
s 9224
= 9299 1
s 20
s 9222
= 9302 1
+ 17 9
+ 114 7695
= 9305 115
refl 9304
law 9307
subst 9306 9 7682 7703 9308
= 1 9305
addS 17 8
law 9311
subst 9310 9304 9301 9312 9308
subst 9303 9304 9274 9309 9313
= 9299 195
refl 9298
law 9316
subst 9315 19 20 943 9317
subst 9300 9301 9274 9314 9318
addS 18 1
law 9320
subst 9297 9298 9274 9319 9321
intro 9322
gen 9323
mp 9277 9295 9324
gen 9325
gen 9326
mp 24 9272 9327
intro 9328
+ 195 5
= 7682 9330
imp 14 9331
all 9332
= 5508 2
ind 14
= 1 4999
refl 2
law 9337
subst 9336 2 1 3448 9338
subst 8773 1 2 9339 5512
mp 9334 9335 9340
s 13
+ 6 17
= 1 9343
spec 11 1 943
spec 10 5 9345
refl 9330
law 9347
subst 9344 9330 9342 9346 9348
= 7695 195
refl 9
law 9351
subst 9350 8 13 943 9352
subst 7696 9342 9330 9349 9353
subst 7980 9 9330 9354 7700
intro 9355
gen 9356
mp 9333 9341 9357
gen 9358
mp 16 9329 9359
intro 9360
+ 6 195
s 7682
= 9362 9363
imp 10 9364
all 9365
+ 195 0
= 9367 5509
ind 10
+ 6 0
= 9370 1
subst 7921 1 5508 9288 7943
add0 195
law 9373
subst 9371 195 5509 9372 9374
mp 9368 9369 9375
+ 170 6
= 9377 1
s 7
s 7981
= 9380 1
s 9
s 7695
= 9383 195
refl 9382
law 9385
subst 9384 9 7682 7703 9386
= 9380 195
refl 9379
law 9389
subst 9388 7 9 943 9390
subst 9381 9382 9363 9387 9391
addS 6 1
law 9393
subst 9378 9379 9363 9392 9394
intro 9395
gen 9396
mp 9366 9376 9397
gen 9398
mp 12 9361 9399
intro 9400
+ 0 195
= 9402 195
imp 3 9403
all 9404
+ 0 0
= 9406 0
ind 3
add0 0
law 9409
mp 9407 9408 9410
+ 0 6
= 9412 1
s 2
s 4999
= 9415 195
refl 9414
law 9417
subst 9416 2 1 943 9418
addS 0 1
law 9420
subst 9413 9414 195 9419 9421
intro 9422
gen 9423
mp 9405 9411 9424
mp 4 9401 9425"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 3 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n2 * n3) = (n0 * n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((∃ n4 : Nat, ((n0 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → ((n2 * n3) = (n0 * n1)))))))) :=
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
