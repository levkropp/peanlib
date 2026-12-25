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
  peanis_table% "v n1
v n0
* 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n2
* 20 1
v n5
= 21 22
imp 23 5
all 24
imp 25 5
= 21 9
imp 27 5
all 28
imp 29 5
= 2 22
imp 31 5
all 32
imp 33 5
v n3
= 2 35
imp 36 5
all 37
imp 38 5
imp 34 39
imp 8 40
all 41
imp 42 5
imp 30 43
imp 44 5
imp 45 5
imp 26 46
imp 47 5
* 9 35
= 2 49
imp 50 5
all 51
imp 52 5
* 22 9
= 2 54
imp 55 5
all 56
imp 57 5
= 2 20
imp 59 5
all 60
imp 61 5
imp 58 62
imp 8 63
all 64
imp 65 5
imp 53 66
imp 67 5
imp 68 5
imp 34 69
imp 70 5
= 0 1
imp 71 72
imp 48 73
imp 19 74
all 75
all 76
all 77
all 78
all 79"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
= 70 137
imp 275 89
all 276
imp 277 89
= 70 122
imp 279 89
all 280
imp 281 89
v n5
= 59 283
imp 284 89
all 285
imp 286 89
= 59 137
imp 288 89
all 289
imp 290 89
= 59 122
imp 292 89
all 293
imp 294 89
imp 291 295
imp 287 296
all 297
imp 298 89
imp 282 299
imp 300 89
imp 301 89
imp 278 302
imp 303 89
imp 291 270
imp 287 305
all 306
imp 307 89
imp 295 308
imp 309 89
imp 310 89
imp 291 311
imp 312 89
imp 313 114
imp 304 314
all 315
all 316
all 317
all 318
* 122 1
= 320 17
imp 321 89
all 322
imp 323 89
= 320 69
imp 325 89
all 326
imp 327 89
imp 324 328
all 329
all 330
all 331
imp 226 89
all 333
imp 334 89
imp 335 201
all 336
imp 270 270
imp 102 338
all 339
imp 340 89
imp 92 341
imp 342 89
imp 343 89
imp 102 344
imp 345 89
all 346
imp 245 207
all 348
= 241 6
imp 350 89
all 351
imp 352 89
all 353
s 122
= 7 355
imp 356 89
all 357
imp 358 89
* 355 1
+ 360 5
= 361 17
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 368 89
all 369
imp 370 89
all 371
all 372
= 7 122
imp 374 89
all 375
imp 376 89
+ 69 1
= 378 122
imp 379 89
imp 377 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
imp 245 388
all 389
all 390
= 17 0
= 1 122
imp 392 393
= 241 122
imp 395 89
all 396
imp 397 89
+ 320 5
= 399 137
imp 400 89
all 401
imp 402 89
imp 403 89
imp 377 404
imp 405 89
imp 398 406
imp 407 89
imp 394 408
imp 409 89
imp 382 410
all 411
all 412
all 413
all 414
= 5 0
= 1 17
imp 416 417
= 241 17
imp 419 89
all 420
imp 421 89
= 7 17
imp 423 89
all 424
imp 425 89
+ 70 5
= 427 122
imp 428 89
all 429
imp 430 89
imp 431 89
imp 426 432
imp 433 89
imp 422 434
imp 435 89
imp 418 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
imp 183 118
all 444
all 445
imp 295 270
imp 291 447
all 448
imp 449 89
imp 270 450
imp 451 89
imp 452 89
imp 295 453
imp 454 89
imp 295 305
all 456
imp 457 89
imp 295 458
imp 459 89
imp 460 89
imp 270 461
imp 462 89
imp 455 463
all 464
all 465
all 466
= 320 18
imp 468 89
all 469
imp 470 89
= 320 5
imp 472 89
all 473
imp 474 89
imp 471 475
imp 324 476
all 477
all 478
all 479
imp 471 324
imp 475 481
all 482
all 483
all 484
+ 17 158
+ 0 320
= 486 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 256
all 495
all 496
* 283 5
+ 137 498
* 283 1
+ 122 500
= 499 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
+ 122 498
+ 17 500
= 509 510
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 499 510
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 517 524
imp 508 525
all 526
all 527
all 528
all 529
* 137 5
+ 122 531
* 137 1
+ 17 533
= 532 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
+ 17 531
+ 122 533
= 542 543
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 541 550
all 551
all 552
all 553
= 533 122
imp 555 89
all 556
imp 557 89
imp 541 517
imp 558 559
all 560
all 561
all 562
all 563
imp 256 494
all 565
all 566
imp 287 270
imp 291 568
all 569
imp 570 89
imp 291 571
imp 572 89
imp 573 89
imp 295 574
imp 575 89
imp 295 568
all 577
imp 578 89
imp 291 579
imp 580 89
imp 581 89
imp 270 582
imp 583 89
imp 576 584
imp 508 585
all 586
all 587
all 588
all 589
imp 392 416
= 7 137
imp 592 89
all 593
imp 594 89
* 122 17
+ 596 1
= 597 137
imp 598 89
imp 595 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 398 604
imp 605 89
imp 591 606
imp 607 89
imp 382 608
all 609
all 610
all 611
all 612
imp 416 201
imp 422 385
imp 615 89
imp 614 616
imp 617 89
imp 618 89
all 619
imp 620 89
all 621
all 622
imp 210 426
all 624
all 625
s 137
+ 627 1
s 283
= 628 629
imp 630 89
all 631
imp 632 89
* 627 5
+ 634 122
= 635 283
* 627 1
+ 637 17
= 638 283
imp 639 214
imp 636 640
imp 633 641
all 642
all 643
all 644
all 645
all 646
all 647
+ 355 1
= 649 283
imp 650 89
all 651
imp 652 89
* 137 122
+ 654 17
= 655 283
imp 656 89
imp 653 657
imp 658 89
= 7 283
imp 660 89
all 661
imp 662 89
+ 531 1
= 664 283
imp 665 89
imp 663 666
imp 667 89
= 122 5
= 17 1
imp 670 89
imp 669 671
imp 672 89
imp 668 673
imp 659 674
all 675
all 676
all 677
all 678
all 679
all 680
imp 410 382
imp 608 682
imp 398 683
all 684
all 685
all 686
all 687
imp 410 379
imp 608 689
all 690
all 691
all 692
all 693
+ 137 320
= 486 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 438 702
all 703
all 704
all 705
= 122 0
= 5 17
imp 707 708
= 241 137
imp 710 89
all 711
imp 712 89
= 179 137
imp 714 89
all 715
imp 716 89
+ 533 17
= 718 122
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 713 725
imp 726 89
imp 709 727
imp 728 89
imp 584 313
imp 729 730
all 731
all 732
all 733
all 734
= 25 122
imp 736 89
all 737
imp 738 89
imp 455 89
all 740
imp 741 89
imp 739 742
all 743
all 744
all 745
all 742
all 747
imp 256 475
imp 324 749
all 750
all 751
all 752
* 596 1
= 754 158
imp 755 89
all 756
imp 757 89
imp 256 758
all 759
all 760
all 761
imp 392 89
imp 758 256
imp 763 764
all 765
all 766
all 767
= 320 283
imp 769 89
all 770
imp 771 89
= 320 137
imp 773 89
all 774
imp 775 89
v n6
= 59 777
imp 778 89
all 779
imp 780 89
imp 287 291
imp 781 782
all 783
imp 784 89
imp 776 785
imp 786 89
imp 787 89
imp 772 788
imp 789 89
* 17 283
= 59 791
imp 792 89
all 793
imp 794 89
* 17 137
= 59 796
imp 797 89
all 798
imp 799 89
* 17 122
= 59 801
imp 802 89
all 803
imp 804 89
imp 800 805
imp 795 806
imp 790 807
all 808
all 809
all 810
all 811
all 812
imp 114 256
all 814
all 815
= 1 51
imp 270 817
imp 295 818
all 819
= 55 17
imp 821 89
all 822
imp 823 89
= 59 51
imp 825 89
all 826
imp 827 89
imp 270 828
imp 295 829
all 830
imp 831 89
imp 97 832
imp 833 89
imp 834 89
imp 824 835
imp 836 89
imp 820 837
all 838
all 839
imp 295 817
imp 270 841
all 842
= 59 596
imp 844 89
all 845
imp 846 89
imp 847 295
imp 295 847
imp 849 89
imp 848 850
imp 851 89
imp 843 852
all 853
all 854
all 855
imp 291 818
all 857
imp 820 858
imp 324 859
all 860
all 861
all 862
imp 287 841
all 864
= 59 654
imp 866 89
all 867
imp 868 89
imp 869 270
imp 287 870
all 871
imp 872 89
imp 847 873
imp 874 89
imp 875 89
imp 291 876
imp 877 89
imp 313 878
imp 865 879
all 880
all 881
all 882
all 883
* 283 137
= 59 885
imp 886 89
all 887
imp 888 89
imp 889 270
imp 781 890
all 891
imp 892 89
imp 869 893
imp 894 89
imp 895 89
imp 287 896
imp 897 89
= 70 283
imp 899 89
all 900
imp 901 89
= 70 654
imp 903 89
all 904
imp 905 89
imp 889 295
imp 781 907
all 908
imp 909 89
imp 906 910
imp 911 89
imp 912 89
imp 902 913
imp 914 89
= 320 777
imp 916 89
all 917
imp 918 89
= 320 885
imp 920 89
all 921
imp 922 89
v n7
= 59 924
imp 925 89
all 926
imp 927 89
* 777 283
= 59 929
imp 930 89
all 931
imp 932 89
imp 933 291
imp 928 934
all 935
imp 936 89
imp 923 937
imp 938 89
imp 939 89
imp 919 940
imp 941 89
imp 933 270
imp 928 943
all 944
imp 945 89
imp 889 946
imp 947 89
imp 948 89
imp 781 949
imp 950 89
imp 951 670
imp 942 952
= 70 924
imp 954 89
all 955
imp 956 89
= 70 929
imp 958 89
all 959
imp 960 89
v n8
= 59 962
imp 963 89
all 964
imp 965 89
* 924 777
= 59 967
imp 968 89
all 969
imp 970 89
imp 971 295
imp 966 972
all 973
imp 974 89
imp 961 975
imp 976 89
imp 977 89
imp 957 978
imp 979 89
imp 971 270
imp 966 981
all 982
imp 983 89
imp 933 984
imp 985 89
imp 986 89
imp 928 987
imp 988 89
imp 989 114
imp 980 990
all 991
= 70 962
imp 993 89
all 994
imp 995 89
v n9
= 59 997
imp 998 89
all 999
imp 1000 89
imp 1001 296
all 1002
imp 1003 89
imp 282 1004
imp 1005 89
imp 1006 89
imp 996 1007
imp 1008 89
imp 1001 305
all 1010
imp 1011 89
imp 295 1012
imp 1013 89
imp 1014 89
imp 966 1015
imp 1016 89
imp 1017 114
imp 1009 1018
all 1019
all 1020
hyp
spec 318 137 1022
spec 1021 596 1023
spec 992 5 1024
spec 953 1 1025
imp 287 295
imp 781 1027
all 1028
imp 1029 89
imp 278 1030
imp 1031 89
imp 1032 89
imp 902 1033
imp 1034 89
imp 291 817
imp 781 1036
all 1037
imp 287 817
imp 928 1039
all 1040
imp 781 270
imp 928 1042
all 1043
imp 1044 89
imp 287 1045
imp 1046 89
imp 1047 89
imp 781 1048
imp 1049 89
imp 1050 951
imp 1041 1051
imp 966 841
all 1053
imp 928 270
imp 966 1055
all 1056
imp 1057 89
imp 781 1058
imp 1059 89
imp 1060 89
imp 928 1061
imp 1062 89
* 777 17
= 59 1064
imp 1065 89
all 1066
imp 1067 89
* 924 122
= 59 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 270
imp 966 1074
all 1075
imp 1076 89
imp 1068 1077
imp 1078 89
imp 1079 89
imp 928 1080
imp 1081 89
imp 1063 1082
imp 1054 1083
all 1084
imp 1001 841
all 1086
imp 1001 870
all 1088
imp 1089 89
imp 847 1090
imp 1091 89
imp 1092 89
imp 966 1093
imp 1094 89
imp 1017 1095
imp 1087 1096
all 1097
all 1098
spec 883 137 1022
spec 1099 122 1100
spec 1085 17 1101
spec 1052 5 1102
mp 1038 1103 1022
mp 1035 1104 1022
mp 915 1026 1105
mp 898 1106 1022
intro 1107
intro 1108
intro 1109
gen 1110
gen 1111
gen 1112
gen 1113
gen 1114
intro 1115
mp 291 1022 1022
intro 1117
intro 1118
mp 312 1022 1119
intro 1120
dne 1121
mp 291 1022 1122
= 70 531
imp 1124 89
all 1125
imp 1126 89
imp 278 1127
spec 331 1 1022
spec 330 17 1129
spec 1128 5 1130
mp 310 1022 1022
intro 1132
intro 1133
mp 312 1022 1134
intro 1135
dne 1136
mp 295 1022 1022
intro 1138
intro 1139
mp 309 1137 1140
intro 1141
dne 1142
mp 295 1131 1143
mp 847 1022 1144
mp 1032 1022 1022
intro 1146
intro 1147
mp 1034 1022 1148
intro 1149
dne 1150
mp 1029 1022 1022
intro 1152
intro 1153
mp 1031 1151 1154
intro 1155
dne 1156
spec 1028 1 1157
mp 287 1158 1022
imp 869 291
imp 291 869
imp 1161 89
imp 1160 1162
imp 270 1036
all 1164
imp 270 1039
all 1166
imp 889 287
imp 287 889
imp 1169 89
imp 1168 1170
imp 1171 89
imp 1167 1172
imp 1068 781
imp 781 1068
imp 1175 89
imp 1174 1176
imp 1177 89
imp 843 1178
all 1179
spec 855 122 1022
spec 1180 17 1181
spec 1173 1 1182
= 70 777
imp 1184 89
all 1185
imp 1186 89
imp 928 818
all 1188
imp 1189 820
imp 1187 1190
spec 862 1 1022
spec 861 137 1192
spec 1191 17 1193
mp 287 1194 1022
mp 1038 1195 1022
mp 1165 1183 1196
mp 1160 1022 1022
intro 1198
intro 1199
mp 1163 1197 1200
intro 1201
dne 1202
mp 869 1203 1022
mp 291 1159 1204
intro 1205
intro 1206
gen 1207
mp 872 1145 1208
intro 1209
mp 875 1123 1210
intro 1211
intro 1212
intro 1213
gen 1214
gen 1215
gen 1216
gen 1217
mp 884 1116 1218
intro 1219
imp 291 841
spec 1221 1 1022
= 500 5
imp 1223 89
all 1224
imp 1225 89
imp 1226 256
imp 902 1227
spec 752 1 1022
spec 751 122 1229
spec 1228 17 1230
mp 291 1231 1022
mp 558 1232 1022
mp 295 1222 1233
mp 270 1234 1022
intro 1235
intro 1236
gen 1237
intro 1238
intro 1239
gen 1240
gen 1241
gen 1242
mp 863 1220 1243
intro 1244
* 17 51
spec 53 17 1022
= 59 158
imp 1248 89
all 1249
imp 1250 89
imp 295 828
imp 270 1252
all 1253
imp 1254 89
imp 824 1255
imp 1256 89
imp 1257 89
imp 97 1258
imp 1259 89
= 55 122
imp 1261 89
all 1262
imp 1263 89
imp 291 828
imp 295 1265
all 1266
imp 1267 89
imp 1264 1268
imp 1269 89
imp 1270 89
imp 824 1271
imp 1272 89
= 59 156
imp 1274 89
all 1275
imp 1276 89
* 137 51
= 59 1278
imp 1279 89
all 1280
imp 1281 89
imp 869 1282
imp 1277 1283
imp 1273 1284
= 55 137
imp 1286 89
all 1287
imp 1288 89
imp 287 828
imp 291 1290
all 1291
imp 1292 89
imp 1289 1293
imp 1294 89
imp 1295 89
imp 1264 1296
imp 1297 89
= 59 1246
imp 1299 89
all 1300
imp 1301 89
imp 800 1302
imp 805 1303
imp 1298 1304
all 1305
imp 781 291
imp 287 1307
all 1308
imp 1309 89
imp 772 1310
imp 1311 89
imp 1312 89
imp 776 1313
imp 1314 89
imp 795 805
imp 800 1316
imp 1315 1317
all 1318
all 1319
spec 812 1 1022
spec 811 5 1321
spec 1320 51 1322
spec 1306 17 1323
spec 1285 1 1324
spec 839 1 1022
spec 838 5 1326
mp 843 1327 1022
mp 1260 1325 1328
* 1 17
= 1330 70
spec 1249 17 1022
= 1 158
* 1 122
= 320 1334
spec 66 17 1022
spec 1335 1 1336
refl 70
law 1338
subst 1333 70 1330 1337 1339
mp 1331 1332 1340
intro 1341
mp 1251 1329 1342
mp 847 1343 1022
subst 256 1246 17 1247 1344
intro 1345
mp 848 1022 1346
mp 295 1131 1022
intro 1348
mp 849 1347 1349
intro 1350
intro 1351
gen 1352
gen 1353
gen 1354
mp 856 1245 1355
intro 1356
spec 97 5 1022
mp 824 1022 1358
spec 97 1 1022
mp 97 1022 1360
spec 815 1 1022
spec 814 51 1362
mp 295 1222 1022
mp 270 1364 1022
mp 817 1363 1365
intro 1366
intro 1367
gen 1368
mp 831 1361 1369
intro 1370
mp 834 1359 1371
intro 1372
intro 1373
gen 1374
gen 1375
mp 840 1357 1376
intro 1377
spec 92 5 1022
subst 475 5 1 1022 1379
intro 1380
gen 1381
gen 1382
mp 816 1378 1383
intro 1384
imp 416 89
* 122 777
= 59 1387
imp 1388 89
all 1389
imp 1390 89
* 122 283
= 59 1392
imp 1393 89
all 1394
imp 1395 89
* 137 924
= 59 1397
imp 1398 89
all 1399
imp 1400 89
* 137 777
= 59 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 270
imp 1401 1407
all 1408
imp 1409 89
imp 1396 1410
imp 1411 89
imp 1412 89
imp 1391 1413
imp 1414 89
imp 1415 89
all 1416
* 283 962
= 59 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 447
all 1423
imp 1424 89
imp 270 1425
imp 1426 89
imp 1427 89
imp 1401 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
* 5 122
* 5 137
spec 747 1435 1022
spec 1433 1434 1436
* 122 137
= 70 1438
imp 1439 89
all 1440
imp 1441 89
= 320 1392
imp 1443 89
all 1444
imp 1445 89
= 320 1387
imp 1447 89
all 1448
imp 1449 89
mp 1412 1022 1022
intro 1451
intro 1452
mp 1414 1022 1453
intro 1454
dne 1455
mp 1409 1022 1022
intro 1457
intro 1458
mp 1411 1456 1459
intro 1460
dne 1461
spec 1408 17 1462
= 791 791
spec 1448 283 1022
refl 791
law 1466
mp 1464 1465 1467
intro 1468
mp 1450 1463 1469
= 796 796
spec 1444 137 1022
refl 796
law 1473
mp 1471 1472 1474
intro 1475
mp 1446 1470 1476
* 137 283
= 320 1478
imp 1479 89
all 1480
imp 1481 89
= 70 1478
imp 1483 89
all 1484
imp 1485 89
= 533 5
imp 1487 89
all 1488
imp 1489 89
imp 475 1490
imp 558 1491
= 500 17
imp 1493 89
all 1494
imp 1495 89
imp 256 1226
imp 1496 1497
all 1498
spec 752 17 1022
spec 1499 5 1500
spec 1492 1438 1501
= 320 1402
imp 1503 89
all 1504
imp 1505 89
= 320 1397
imp 1507 89
all 1508
imp 1509 89
* 283 924
= 59 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 295
imp 1422 1516
= 70 1402
imp 1518 89
all 1519
imp 1520 89
all 1517
imp 1522 89
imp 1521 1523
= 70 1397
imp 1525 89
all 1526
imp 1527 89
imp 1524 89
imp 1529 89
imp 1528 1530
mp 1529 1022 1022
intro 1532
intro 1533
mp 1531 1022 1534
intro 1535
dne 1536
mp 1522 1022 1022
intro 1538
intro 1539
mp 1524 1537 1540
intro 1541
dne 1542
spec 1517 17 1543
mp 1510 1544 1022
mp 1506 1545 1022
mp 324 1502 1546
* 283 777
= 59 1548
imp 1549 89
all 1550
imp 1551 89
* 283 17
* 1553 1
= 1554 498
imp 1555 89
all 1556
imp 1557 89
imp 256 1558
* 1064 1
* 777 5
= 1560 1561
imp 1562 89
all 1563
imp 1564 89
imp 256 1565
all 1566
spec 761 122 1022
spec 1567 1 1568
spec 1559 137 1569
imp 928 781
imp 966 1571
= 500 777
imp 1573 89
all 1574
imp 1575 89
all 1572
imp 1577 89
imp 1576 1578
= 500 924
imp 1580 89
all 1581
imp 1582 89
imp 1579 89
imp 1584 89
imp 1583 1585
mp 1584 1022 1022
intro 1587
intro 1588
mp 1586 1022 1589
intro 1590
dne 1591
mp 1577 1022 1022
intro 1593
intro 1594
mp 1579 1592 1595
intro 1596
dne 1597
spec 1572 1 1598
* 531 1
= 1600 1397
imp 1601 89
all 1602
imp 1603 89
imp 707 89
= 137 0
imp 1606 89
imp 1558 256
imp 1607 1608
= 283 0
imp 1610 89
imp 1565 256
imp 1611 1612
all 1613
spec 767 122 1022
spec 1614 1 1615
spec 1609 777 1616
mp 1605 1617 1022
= 1 531
refl 320
law 1620
subst 1619 320 5 1022 1621
mp 1528 1022 1022
intro 1623
intro 1624
mp 1531 1022 1625
intro 1626
dne 1627
subst 1422 5 320 1622 1628
mp 1604 1618 1629
mp 928 1599 1630
= 1600 1402
imp 1632 89
all 1633
imp 1634 89
spec 1609 283 1616
mp 1605 1636 1022
mp 1521 1022 1022
intro 1638
intro 1639
mp 1524 1537 1640
intro 1641
dne 1642
subst 1515 5 320 1622 1643
mp 1635 1637 1644
mp 781 1631 1645
mp 287 1570 1646
subst 1552 320 5 1022 1647
mp 1486 1547 1648
mp 1482 1022 1649
intro 1650
gen 1651
mp 474 1477 1652
intro 1653
dne 1654
mp 1442 1022 1655
intro 1656
gen 1657
mp 1417 1437 1658
intro 1659
dne 1660
mp 805 1022 1661
intro 1662
* 5 17
= 1 801
= 1334 0
refl 5
law 1667
subst 417 5 0 1022 1668
spec 49 17 1022
subst 1666 0 5 1669 1670
refl 1664
law 1672
subst 1665 1664 0 1671 1673
spec 102 1 1022
subst 256 0 1664 1674 1675
mp 805 1022 1676
intro 1677
mp 1386 1663 1678
intro 1679
dne 1680
intro 1681
intro 1682
intro 1683
gen 1684
gen 1685
gen 1686
gen 1687
gen 1688
mp 813 1385 1689
intro 1690
spec 322 1 1022
= 137 203
imp 1693 89
all 1694
spec 208 122 1022
mp 1605 1696 1022
= 158 17
* 158 203
= 1699 230
* 156 203
* 122 203
= 1701 1702
= 156 122
imp 1703 1704
* 283 122
* 1706 203
= 1707 231
= 1706 5
imp 1708 1709
all 1710
spec 239 158 1022
spec 1711 17 1712
spec 1705 1 1713
* 156 1
= 1715 320
* 156 283
= 1717 1
* 654 5
* 885 17
= 1720 1
* 1 283
= 500 1722
spec 66 137 1022
spec 1723 17 1724
subst 1721 156 796 1725 1022
* 5 1438
= 1 1720
* 1438 5
* 1478 17
= 1730 1
* 122 1435
* 137 791
= 1733 1
* 1434 137
* 796 1
* 17 533
= 1736 1737
* 158 1
* 122 59
= 1739 1740
all 1741
spec 86 5 1022
spec 1742 122 1743
spec 1738 137 1744
* 158 137
= 1717 1722
* 1 137
= 533 1748
spec 66 122 1022
spec 1749 5 1750
refl 1746
law 1752
subst 1747 158 1434 1751 1753
= 1 1717
* 137 70
= 1715 1756
* 498 1
* 283 59
= 1758 1759
all 1760
spec 86 122 1022
spec 1761 5 1762
spec 1757 137 1763
subst 1755 1746 1732 1764 1753
subst 1734 1746 1735 1754 1765
subst 1734 1735 1727 1745 1766
* 122 531
* 137 1553
= 1769 533
spec 1723 5 1724
refl 1768
law 1772
subst 1770 531 1435 1771 1773
* 1478 1
* 137 500
= 1775 1776
spec 1761 137 1762
spec 1777 5 1778
subst 1731 1768 1732 1774 1779
subst 1731 1732 1727 1767 1780
= 1720 1330
spec 1723 122 1724
refl 1719
law 1784
subst 1782 654 1438 1783 1785
subst 1721 1729 1727 1781 1786
subst 1728 1719 1727 1787 1785
subst 1718 1735 1727 1745 1754
subst 1718 1727 1719 1788 1789
subst 1718 1719 796 1726 1790
subst 1716 137 203 1022 1791
mp 1700 1714 1792
mp 1698 1022 1793
intro 1794
gen 1795
mp 1695 1697 1796
intro 1797
dne 1798
mp 253 1692 1799
intro 1800
mp 324 1022 1801
intro 1802
gen 1803
mp 757 1022 1804
intro 1805
dne 1806
intro 1807
intro 1808
gen 1809
gen 1810
gen 1811
mp 768 1691 1812
intro 1813
* 654 1
= 1815 156
imp 1816 89
all 1817
imp 1818 89
spec 1817 1 1022
= 1719 1
* 122 70
* 137 158
= 1823 533
refl 1822
law 1825
subst 1824 70 5 1022 1826
* 1 801
= 1 1823
= 1823 1
* 122 1330
* 137 1434
= 1832 1
* 1 596
* 5 654
= 1835 59
spec 1749 17 1750
refl 1834
law 1838
subst 1836 596 801 1837 1839
* 1334 17
* 1435 1
* 5 533
= 1842 1843
spec 86 1 1022
spec 85 122 1845
spec 1844 17 1846
* 320 17
* 531 122
= 1849 1334
spec 1749 1 1750
refl 1848
law 1852
subst 1850 320 1334 1851 1853
= 1 1849
* 137 59
= 1600 1856
spec 1761 1 1762
spec 1857 17 1858
subst 1855 1848 1831 1859 1853
subst 1833 1848 1841 1854 1860
subst 1833 1841 1834 1847 1861
subst 1833 1834 1828 1840 1862
subst 1824 70 1330 1337 1826
subst 1830 1831 1828 1863 1864
subst 1829 1822 1828 1865 1826
* 801 1
= 1729 1
* 17 1334
= 1732 1
* 1330 122
* 1434 1
* 5 320
= 1872 1873
spec 85 17 1845
spec 1874 122 1875
* 70 122
= 1746 1748
refl 1877
law 1879
subst 1878 70 1330 1337 1880
= 1 1746
all 1857
spec 86 17 1022
spec 1883 1 1884
spec 1741 122 1885
subst 1882 1877 1869 1886 1880
subst 1870 1877 1871 1881 1887
subst 1870 1871 1828 1876 1888
* 17 320
= 1768 320
refl 1890
law 1892
subst 1891 320 1334 1851 1893
* 1438 1
* 122 533
= 1895 1896
spec 1883 122 1884
spec 1897 1 1898
subst 1868 1890 1869 1894 1899
subst 1868 1869 1828 1889 1900
= 1719 64
refl 754
law 1903
subst 1902 596 801 1837 1904
subst 1821 1867 1828 1901 1905
subst 1821 1828 1822 1866 1906
subst 1821 1822 158 1827 1907
mp 755 1820 1908
intro 1909
mp 1819 1022 1910
intro 1911
gen 1912
mp 255 1022 1913
intro 1914
dne 1915
intro 1916
gen 1917
gen 1918
gen 1919
mp 762 1814 1920
intro 1921
= 533 17
imp 1923 89
all 1924
imp 1925 89
= 500 122
imp 1927 89
all 1928
imp 1929 89
= 1856 17
spec 1928 59 1022
* 283 69
= 1933 1
* 1553 5
= 1935 1
= 1935 64
refl 1600
law 1938
subst 1937 531 122 1022 1939
subst 1936 320 17 1022 1940
= 1 1935
* 283 70
= 1554 1943
* 1561 1
* 777 59
= 1945 1946
all 1947
spec 86 137 1022
spec 1948 5 1949
spec 1944 1 1950
subst 1942 1600 1856 1951 1939
subst 1934 1600 17 1941 1952
mp 1931 1932 1953
intro 1954
mp 1930 1022 1955
intro 1956
gen 1957
mp 323 1022 1958
intro 1959
dne 1960
mp 1926 1022 1961
intro 1962
gen 1963
mp 323 1022 1964
intro 1965
dne 1966
intro 1967
intro 1968
gen 1969
gen 1970
gen 1971
mp 753 1922 1972
intro 1973
= 25 17
imp 1975 89
all 1976
imp 1977 89
= 123 122
imp 1979 89
all 1980
imp 1981 89
imp 287 447
all 1983
imp 1984 89
imp 270 1985
imp 1986 89
imp 1987 89
imp 291 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1982 1993
= 25 137
imp 1995 89
all 1996
imp 1997 89
imp 1998 742
all 1999
spec 745 5 1022
spec 2000 5 2001
spec 1994 1 2002
spec 107 5 1022
mp 1978 2003 2004
gen 2005
gen 2006
mp 748 1974 2007
intro 2008
= 25 355
imp 2010 89
all 2011
imp 2012 89
imp 2013 742
all 2014
all 2015
imp 745 2016
all 2017
= 25 0
imp 2019 89
all 2020
imp 2021 89
imp 2022 742
all 2023
all 2024
ind 745
imp 295 338
all 2027
imp 2028 89
imp 92 2029
imp 2030 89
imp 2031 89
imp 270 2032
imp 2033 89
spec 740 1 1022
= 70 17
imp 2036 89
all 2037
imp 2038 89
imp 295 295
imp 270 2040
all 2041
imp 2042 89
imp 2039 2043
imp 2044 89
imp 2045 89
imp 256 2046
imp 2047 89
spec 336 5 1022
mp 2022 2049 1022
subst 417 5 0 2050 1668
spec 346 1 1022
subst 2048 0 5 2051 2052
mp 2034 2035 2053
intro 2054
intro 2055
gen 2056
gen 2057
mp 2025 2026 2058
= 1 5
imp 392 2060
= 399 17
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 377 2066
imp 2067 89
imp 398 2068
imp 2069 89
imp 2061 2070
imp 2071 89
imp 2072 89
all 2073
spec 442 1 1022
spec 441 5 2075
imp 313 89
all 2077
imp 2078 89
imp 584 89
all 2080
= 8 137
imp 2082 89
all 2083
imp 2084 89
= 25 283
imp 2086 89
all 2087
imp 2088 89
imp 2089 742
= 25 777
imp 2091 89
all 2092
imp 2093 89
imp 2094 742
all 2095
spec 2096 1 1022
spec 2090 17 2097
= 7 627
imp 2099 89
all 2100
imp 2101 89
spec 445 1 1022
spec 444 122 2103
= 123 627
imp 2105 89
all 2106
imp 2107 89
= 138 5
imp 2109 89
all 2110
imp 2111 89
imp 2112 196
imp 717 2113
= 649 17
imp 2115 89
all 2116
imp 2117 89
= 649 5
imp 2119 89
all 2120
imp 2121 89
imp 118 2122
imp 2118 2123
all 2124
spec 135 203 1022
spec 2125 17 2126
spec 2114 355 2127
mp 2069 1022 1022
intro 2129
intro 2130
mp 2071 1022 2131
intro 2132
dne 2133
= 0 17
imp 2135 89
= 2 122
imp 2137 89
all 2138
imp 2139 89
= 0 1
imp 2141 89
imp 2142 245
imp 112 2143
spec 220 0 1022
spec 2144 17 2145
spec 112 17 1022
mp 2140 2146 2147
refl 0
law 2149
subst 201 0 17 1022 2150
mp 392 1022 2151
intro 2152
mp 2136 2148 2153
mp 398 2134 2154
mp 377 1022 1022
intro 2156
intro 2157
mp 2067 2155 2158
intro 2159
dne 2160
mp 377 2128 2161
mp 2108 2162 1022
mp 2102 2104 2163
mp 2085 2098 2164
imp 781 568
all 2166
imp 2167 89
imp 291 2168
imp 2169 89
imp 2170 89
imp 287 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
spec 2174 1 1022
= 17 122
imp 1606 2178
= 241 283
imp 2180 89
all 2181
imp 2182 89
+ 500 122
= 2184 137
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 653 2189
imp 2190 89
imp 2183 2191
imp 2192 89
imp 2179 2193
imp 2194 89
imp 291 1042
all 2196
imp 2197 89
imp 287 2198
imp 2199 89
imp 2200 89
imp 295 2201
imp 2202 89
imp 2203 2173
imp 2195 2204
= 5 137
imp 1610 2206
= 241 777
imp 2208 89
all 2209
imp 2210 89
= 179 777
imp 2212 89
all 2213
imp 2214 89
* 777 1
+ 2216 17
= 2217 283
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2211 2224
imp 2225 89
imp 2207 2226
imp 2227 89
imp 295 1055
all 2229
imp 2230 89
imp 781 2231
imp 2232 89
imp 2233 89
imp 270 2234
imp 2235 89
imp 2236 1050
imp 2228 2237
all 2238
= 777 0
imp 2240 708
= 241 924
imp 2242 89
all 2243
imp 2244 89
= 179 924
imp 2246 89
all 2247
imp 2248 89
* 924 1
+ 2250 17
= 2251 122
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2245 2258
imp 2259 89
imp 2241 2260
imp 2261 89
imp 966 270
imp 295 2263
all 2264
imp 2265 89
imp 928 2266
imp 2267 89
imp 2268 89
imp 270 2269
imp 2270 89
imp 966 305
all 2272
imp 2273 89
imp 295 2274
imp 2275 89
imp 2276 89
imp 928 2277
imp 2278 89
imp 2271 2279
imp 2262 2280
all 2281
all 2282
spec 734 122 1022
spec 2283 17 2284
spec 2239 5 2285
spec 2205 1 2286
mp 729 2287 1022
mp 584 2288 1022
mp 313 2177 2289
intro 2290
mp 2176 1022 2291
intro 2292
gen 2293
mp 2081 2165 2294
intro 2295
dne 2296
mp 2079 1022 2297
intro 2298
gen 2299
mp 2074 2076 2300
intro 2301
dne 2302
mp 742 1022 2303
intro 2304
subst 2048 0 5 1669 2052
mp 2034 2035 2306
intro 2307
mp 742 1022 2308
intro 2309
mp 1386 2305 2310
intro 2311
dne 2312
intro 2313
gen 2314
gen 2315
intro 2316
gen 2317
mp 2018 2059 2318
mp 746 2009 2319
intro 2320
imp 287 1042
all 2322
imp 2323 89
imp 287 2324
imp 2325 89
imp 2326 89
imp 291 2327
imp 2328 89
imp 2329 2173
imp 781 447
all 2331
imp 2332 89
imp 270 2333
imp 2334 89
imp 2335 89
imp 287 2336
imp 2337 89
imp 295 1042
all 2339
imp 2340 89
imp 287 2341
imp 2342 89
imp 2343 89
imp 270 2344
imp 2345 89
imp 2338 2346
all 2347
spec 466 17 1022
spec 2348 122 2349
spec 2330 1 2350
+ 137 500
= 509 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
+ 137 1561
+ 283 2216
= 2360 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2203 2329
imp 2368 2369
* 924 5
+ 283 2371
+ 122 2250
= 2372 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 287 1055
all 2381
imp 2382 89
imp 781 2383
imp 2384 89
imp 2385 89
imp 291 2386
imp 2387 89
imp 2388 2236
imp 2380 2389
all 2390
* 962 5
+ 137 2392
* 962 1
+ 122 2394
= 2393 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 291 2263
all 2403
imp 2404 89
imp 928 2405
imp 2406 89
imp 2407 89
imp 295 2408
imp 2409 89
imp 2410 2271
imp 2402 2411
all 2412
all 2413
spec 589 122 1022
spec 2414 5 2415
spec 2391 17 2416
spec 2370 1 2417
imp 1606 393
+ 500 5
= 2420 137
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 663 2425
imp 2426 89
imp 2183 2427
imp 2428 89
imp 2419 2429
imp 2430 89
+ 17 1561
= 2432 2361
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2431 2439
= 1 137
imp 416 2441
= 427 283
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 426 2447
imp 2448 89
imp 422 2449
imp 2450 89
imp 2442 2451
imp 2452 89
+ 777 320
= 486 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2453 2461
all 2462
spec 705 17 1022
spec 2463 122 2464
spec 2440 5 2465
mp 729 2466 1022
mp 2359 2418 2467
mp 584 2468 1022
mp 576 2351 2469
intro 2470
intro 2471
gen 2472
gen 2473
gen 2474
gen 2475
mp 735 2321 2476
intro 2477
imp 392 201
+ 158 1
= 2480 137
imp 2481 89
imp 595 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 398 2487
imp 2488 89
imp 2479 2489
imp 2490 89
imp 2491 89
all 2492
= 378 283
imp 2494 89
imp 377 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 422 2500
imp 2501 89
imp 614 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
spec 622 17 1022
spec 2507 5 2508
+ 283 533
= 532 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
spec 2515 1 1022
+ 5 70
* 17 0
+ 122 2520
= 2519 2521
spec 697 0 1022
= 486 1
+ 158 17
= 2525 1
* 122 0
+ 137 2527
= 1 2528
= 2528 1
+ 122 0
add0 122
law 2532
= 2528 138
mul0 17
law 2535
refl 2521
law 2537
subst 2534 2520 0 2536 2538
subst 2530 2531 122 2533 2539
subst 2529 2521 122 2540 2538
= 5 122
imp 392 2542
= 179 122
imp 2544 89
all 2545
imp 2546 89
+ 320 17
= 2548 137
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 398 2555
imp 2556 89
imp 2543 2557
imp 2558 89
imp 707 416
= 157 283
imp 2561 89
imp 663 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 713 2567
imp 2568 89
imp 2560 2569
imp 2570 89
imp 707 2441
+ 533 5
= 2573 283
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 595 2578
imp 2579 89
imp 713 2580
imp 2581 89
imp 2572 2582
imp 2583 89
imp 2584 2481
imp 2571 2585
imp 1606 416
= 7 777
imp 2588 89
all 2589
imp 2590 89
+ 1553 1
= 2592 777
imp 2593 89
imp 2591 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2183 2599
imp 2600 89
imp 2587 2601
imp 2602 89
= 1 283
imp 1606 2604
= 2420 777
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 663 2610
imp 2611 89
imp 2183 2612
imp 2613 89
imp 2605 2614
imp 2615 89
imp 2616 665
imp 2603 2617
all 2618
= 597 924
imp 2620 89
imp 595 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 398 2626
imp 2627 89
imp 591 2628
imp 2629 89
= 1 777
imp 392 2631
= 399 924
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 377 2637
imp 2638 89
imp 398 2639
imp 2640 89
imp 2632 2641
imp 2642 89
= 378 777
imp 2643 2644
imp 2630 2645
all 2646
all 2647
spec 693 122 1022
spec 2648 17 2649
spec 2619 1 2650
spec 2586 5 2651
mp 2491 2652 1022
mp 2559 2653 1022
subst 2526 122 2521 2541 2654
+ 1330 5
= 1 2525
= 2525 42
refl 427
law 2659
subst 2658 70 1330 1337 2660
subst 2657 427 2656 2661 2660
+ 5 1330
= 25 42
spec 15 5 1022
spec 2664 1330 2665
= 486 25
refl 2519
law 2668
subst 2667 70 1330 1337 2669
subst 2524 2663 2656 2666 2670
subst 2524 2656 427 2662 2671
subst 2524 427 2521 2655 2672
mp 2522 2523 2673
intro 2674
mp 699 2518 2675
intro 2676
mp 2517 1022 2677
intro 2678
gen 2679
mp 2493 2509 2680
intro 2681
dne 2682
intro 2683
gen 2684
gen 2685
gen 2686
mp 706 2478 2687
intro 2688
imp 707 392
+ 654 1
= 2691 283
imp 2692 89
imp 663 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 713 2698
imp 2699 89
imp 2690 2700
imp 2701 89
imp 2584 601
imp 2702 2703
imp 713 2704
imp 2616 668
imp 2603 2706
imp 2183 2707
all 2708
imp 2644 89
imp 377 2710
imp 2711 89
imp 2643 2712
imp 2630 2713
imp 398 2714
all 2715
all 2716
spec 687 122 1022
spec 2717 17 2718
spec 2709 5 2719
spec 2705 1 2720
mp 398 2721 2154
mp 608 2722 1022
mp 410 2723 1022
mp 379 1022 1022
intro 2725
intro 2726
mp 381 2724 2727
intro 2728
dne 2729
mp 379 1022 2730
intro 2731
+ 596 5
= 2733 1
mp 394 1022 1022
intro 2735
intro 2736
mp 409 1022 2737
intro 2738
dne 2739
mp 392 2740 1022
spec 3 1 1022
= 2733 13
= 596 1
* 0 5
spec 49 5 1022
= 596 1330
refl 69
law 2748
subst 2747 17 0 1022 2749
subst 2744 2745 0 2746 2750
refl 378
law 2752
subst 2743 69 0 2751 2753
subst 2734 2 1 2742 2754
subst 2734 1 122 2741 2755
mp 379 1022 2756
intro 2757
mp 763 2732 2758
intro 2759
dne 2760
intro 2761
intro 2762
gen 2763
gen 2764
gen 2765
gen 2766
mp 694 2689 2767
intro 2768
mp 605 1022 1022
intro 2770
intro 2771
mp 607 1022 2772
intro 2773
dne 2774
mp 398 2775 1022
= 2733 137
imp 2777 89
imp 717 2778
imp 2779 89
= 718 283
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 717 2785
imp 2786 89
imp 653 2782
imp 2788 89
+ 885 1
= 2790 777
imp 2791 89
imp 2591 2792
imp 2793 89
= 122 1
imp 708 89
imp 2795 2796
= 179 283
imp 2798 89
all 2799
imp 2800 89
+ 654 5
= 2802 283
imp 2803 89
imp 2801 2804
imp 2805 89
= 649 777
imp 2807 89
all 2808
imp 2809 89
+ 885 17
= 2811 777
imp 2812 89
imp 2810 2813
imp 2814 89
+ 498 1
= 2816 777
imp 2817 89
imp 2591 2818
imp 2819 89
= 137 5
imp 2821 671
imp 2822 89
imp 2820 2823
imp 2815 2824
= 628 924
imp 2826 89
all 2827
imp 2828 89
+ 929 122
= 2830 924
imp 2831 89
imp 2829 2832
imp 2833 89
= 7 924
imp 2835 89
all 2836
imp 2837 89
+ 1561 1
= 2839 924
imp 2840 89
imp 2838 2841
imp 2842 89
= 283 5
imp 2795 89
imp 2844 2845
imp 2846 89
imp 2843 2847
imp 2834 2848
all 2849
= 649 962
imp 2851 89
all 2852
imp 2853 89
+ 967 17
= 2855 962
imp 2856 89
imp 2854 2857
imp 2858 89
= 7 962
imp 2860 89
all 2861
imp 2862 89
+ 2371 1
= 2864 962
imp 2865 89
imp 2863 2866
imp 2867 89
= 777 5
imp 2869 671
imp 2870 89
imp 2868 2871
imp 2859 2872
all 2873
all 2874
= 649 997
imp 2876 89
all 2877
imp 2878 89
* 962 122
+ 2880 17
= 2881 997
imp 2882 89
imp 2879 2883
imp 2884 89
= 7 997
imp 2886 89
all 2887
imp 2888 89
+ 2392 1
= 2890 997
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 673
imp 2885 2895
all 2896
all 2897
all 2898
v n10
= 655 2900
imp 2901 89
imp 653 2902
imp 2903 89
= 664 2900
imp 2905 89
imp 663 2906
imp 2907 89
imp 2908 673
imp 2904 2909
all 2910
all 2911
all 2912
all 2913
spec 680 283 1022
spec 2914 137 2915
spec 2899 122 2916
spec 2875 5 2917
spec 2850 1 2918
spec 2825 17 2919
mp 2806 2920 1022
mp 2789 2921 1022
mp 708 1022 1022
intro 2923
intro 2924
mp 2797 2922 2925
intro 2926
dne 2927
subst 2794 5 17 2928 1022
intro 2929
mp 653 1022 1022
mp 2781 2931 1022
intro 2932
mp 2789 2930 2933
mp 659 1022 2934
intro 2935
gen 2936
mp 2783 1022 2937
intro 2938
dne 2939
intro 2940
mp 2784 1022 1022
intro 2942
intro 2943
mp 2786 1022 2944
intro 2945
dne 2946
mp 2784 2941 2947
intro 2948
mp 717 1022 1022
intro 2950
intro 2951
mp 2786 1022 2952
intro 2953
dne 2954
mp 717 2949 2955
intro 2956
imp 707 2206
imp 713 2787
imp 2959 89
imp 2958 2960
mp 2959 1022 1022
intro 2962
intro 2963
mp 2961 1022 2964
intro 2965
dne 2966
mp 713 2967 1022
mp 2787 2957 2968
intro 2969
mp 598 1022 1022
intro 2971
intro 2972
mp 600 1022 2973
intro 2974
dne 2975
mp 598 2970 2976
intro 2977
mp 595 1022 1022
intro 2979
intro 2980
mp 600 1022 2981
intro 2982
dne 2983
mp 595 2978 2984
intro 2985
mp 601 2986 1022
mp 2780 1022 2987
intro 2988
gen 2989
mp 603 2776 2990
intro 2991
dne 2992
intro 2993
intro 2994
intro 2995
gen 2996
gen 2997
gen 2998
gen 2999
mp 688 2769 3000
intro 3001
= 283 203
imp 3003 89
all 3004
spec 348 137 1022
= 241 355
imp 3007 89
all 3008
imp 3009 89
= 241 627
imp 3011 89
all 3012
imp 3013 89
= 628 5
imp 3015 89
all 3016
imp 3017 89
imp 3018 245
imp 3014 3019
imp 118 245
imp 422 3021
all 3022
spec 135 51 1022
spec 3023 178 3024
spec 3020 137 3025
imp 112 353
spec 185 0 1022
spec 3027 17 3028
mp 2140 3029 2147
mp 3010 3026 3030
intro 2931
intro 3032
mp 658 1022 3033
intro 3034
dne 3035
mp 653 3031 3036
mp 2183 3006 3037
= 137 17
imp 669 89
imp 3039 3040
imp 3041 89
= 628 6
imp 3043 89
all 3044
imp 3045 89
* 203 137
+ 3047 122
= 3048 777
imp 3049 89
imp 3046 3050
imp 3051 89
* 203 17
+ 3053 5
= 3054 777
imp 3055 89
imp 183 3056
imp 3057 89
= 123 283
imp 3059 89
all 3060
imp 3061 89
+ 283 1
= 3063 122
imp 3064 89
all 3065
imp 3066 89
+ 777 1
= 3068 5
imp 3069 89
all 3070
imp 3071 89
= 8 777
imp 3073 89
all 3074
imp 3075 89
= 283 1
imp 3076 3077
imp 3072 3078
spec 224 137 1022
spec 3079 17 3080
= 649 178
imp 3082 89
all 3083
imp 3084 89
* 6 122
+ 3086 17
= 3087 924
+ 58 137
= 3089 924
imp 3090 2085
imp 3088 3091
imp 3085 3092
= 628 355
imp 3094 89
all 3095
imp 3096 89
* 178 5
+ 3098 122
= 3099 962
* 178 1
+ 3101 283
= 3102 962
imp 3103 214
imp 3100 3104
imp 3097 3105
all 3106
+ 629 1
= 3108 627
imp 3109 89
all 3110
imp 3111 89
* 355 5
+ 3113 137
= 3114 997
+ 360 17
= 3116 997
imp 3117 214
imp 3115 3118
imp 3112 3119
all 3120
all 3121
= 635 2900
= 638 2900
imp 3124 214
imp 3123 3125
imp 633 3126
all 3127
all 3128
all 3129
v n11
= 635 3131
= 638 3131
imp 3133 214
imp 3132 3134
imp 633 3135
all 3136
all 3137
all 3138
all 3139
spec 647 777 1022
spec 3140 1 3141
spec 3130 5 3142
spec 3122 122 3143
spec 3107 17 3144
spec 3093 137 3145
mp 183 3146 1022
mp 3055 3147 1022
mp 3049 3148 1022
mp 3067 3081 3149
= 3108 178
imp 3151 89
all 3152
imp 3153 89
* 6 283
+ 3155 137
= 3156 924
+ 58 17
= 3158 924
imp 3159 3076
imp 3157 3160
imp 3154 3161
s 777
+ 3163 1
= 3164 355
imp 3165 89
all 3166
imp 3167 89
+ 3098 283
= 3169 962
+ 3101 122
= 3171 962
imp 3172 214
imp 3170 3173
imp 3168 3174
all 3175
s 924
+ 3177 1
= 3178 627
imp 3179 89
all 3180
imp 3181 89
+ 3113 777
= 3183 997
imp 3184 3118
imp 3182 3185
all 3186
all 3187
spec 3130 122 3142
spec 3188 5 3189
spec 3176 137 3190
spec 3162 17 3191
mp 3046 3192 1022
mp 3049 3193 1022
mp 3055 3194 1022
mp 3062 3150 3195
mp 3039 1022 3196
+ 3047 5
= 3048 3198
+ 1 137
= 3200 42
imp 3201 3039
+ 1 283
= 3203 13
imp 3204 2844
all 3205
spec 46 122 1022
spec 3206 5 3207
spec 3202 3047 3208
= 3156 1
= 924 1
= 3087 3158
refl 137
law 3213
subst 2604 137 17 3196 3214
refl 3054
law 3216
subst 3212 17 137 3215 3217
= 1 3087
subst 3219 3054 777 1022 3217
subst 3211 3054 3198 3218 3220
subst 3210 777 3198 3221 1022
mp 3199 3209 3222
mp 669 3197 3223
intro 3224
intro 3225
mp 3055 1022 1022
intro 3227
intro 3228
mp 3057 1022 3229
intro 3230
dne 3231
mp 3055 3226 3232
intro 3233
mp 183 1022 1022
intro 3235
intro 3236
mp 3057 1022 3237
intro 3238
dne 3239
mp 183 3234 3240
intro 3241
+ 1334 17
= 3243 924
imp 3244 89
imp 2122 3245
imp 3246 89
subst 3247 283 203 1022 1022
mp 3058 3242 3248
intro 3249
mp 3049 1022 1022
intro 3251
intro 3252
mp 3051 1022 3253
intro 3254
dne 3255
mp 3049 3250 3256
intro 3257
mp 3046 1022 1022
intro 3259
intro 3260
mp 3051 1022 3261
intro 3262
dne 3263
mp 3046 3258 3264
intro 3265
= 3108 5
imp 3267 89
all 3268
imp 3269 89
+ 1722 137
= 3271 924
imp 3272 89
imp 3270 3273
imp 3274 89
subst 3275 283 203 1022 1022
mp 3052 3266 3276
mp 3042 1022 3277
intro 3278
gen 3279
mp 3005 3038 3280
intro 3281
dne 3282
intro 3283
intro 3284
gen 3285
gen 3286
gen 3287
gen 3288
gen 3289
gen 3290
mp 681 3002 3291
intro 3292
* 629 17
+ 3294 137
s 3295
+ 3296 1
= 3297 3295
imp 3298 89
all 3299
imp 3300 89
spec 191 635 1022
* 629 5
+ 3303 122
+ 3304 1
= 3305 3295
imp 3306 89
all 3307
imp 3308 89
= 3297 3304
imp 3310 89
all 3311
imp 3312 89
* 3163 122
+ 3314 283
s 3315
+ 3316 1
* 3163 17
+ 3318 137
= 3317 3319
imp 3320 89
all 3321
imp 3322 89
+ 3319 1
= 3324 5
imp 3325 89
all 3326
imp 3327 89
= 3317 5
imp 3329 89
all 3330
imp 3331 89
imp 3328 3332
imp 3323 3333
* 3177 137
+ 3335 777
s 3336
+ 3337 1
= 3338 17
imp 3339 89
all 3340
imp 3341 89
= 3338 5
imp 3343 89
all 3344
imp 3345 89
imp 118 3346
imp 3342 3347
all 3348
s 635
spec 135 3350 1022
spec 3349 638 3351
spec 3334 635 3352
+ 3294 629
+ 3354 1
= 3355 3304
imp 3356 89
all 3357
imp 3358 89
= 3297 3354
imp 3360 89
all 3361
imp 3362 89
+ 3314 3163
= 3317 3364
imp 3365 89
all 3366
imp 3367 89
+ 3364 1
= 3369 5
imp 3370 89
all 3371
imp 3372 89
imp 3373 3332
imp 3368 3374
+ 634 627
spec 3349 3376 3351
spec 3375 638 3377
+ 3294 627
+ 3379 1
= 3380 3354
imp 3381 89
all 3382
imp 3383 89
= 3297 3379
imp 3385 89
all 3386
imp 3387 89
+ 3314 629
= 3317 3389
imp 3390 89
all 3391
imp 3392 89
+ 3389 1
= 3394 5
imp 3395 89
all 3396
imp 3397 89
imp 3398 3332
imp 3393 3399
+ 634 355
spec 3349 3401 3351
spec 3400 3376 3402
= 3350 3401
= 3296 1
imp 3405 3332
spec 120 3350 1022
spec 3406 3401 3407
= 1 3379
addS 634 122
law 3410
refl 3401
law 3412
subst 3409 3401 3350 3411 3413
mp 3404 3408 3414
mp 3388 3403 3415
+ 3294 1
= 3417 3294
imp 3418 89
all 3419
imp 3420 89
+ 3314 1
= 3422 3314
imp 3423 89
all 3424
imp 3425 89
+ 3314 5
= 3394 3427
imp 3428 89
all 3429
imp 3430 89
imp 3270 3431
imp 3426 3432
+ 3335 1
= 3434 3335
imp 3435 89
all 3436
imp 3437 89
+ 3335 17
+ 3439 1
+ 3335 5
= 3440 3441
imp 3442 89
all 3443
imp 3444 89
imp 118 3445
imp 3438 3446
all 3447
s 962
* 3449 283
+ 3450 1
= 3451 122
imp 3452 89
all 3453
imp 3454 89
+ 3450 17
+ 3456 1
= 3457 145
imp 3458 89
all 3459
imp 3460 89
imp 118 3461
imp 3455 3462
all 3463
all 3464
spec 154 634 1022
spec 3465 634 3466
spec 3448 355 3467
spec 3433 627 3468
spec 107 634 1022
mp 3421 3469 3470
mp 633 3471 1022
mp 3384 3416 3472
mp 3363 3378 3473
+ 3303 1
= 3475 3304
imp 3476 89
all 3477
imp 3478 89
= 3355 3303
imp 3480 89
all 3481
imp 3482 89
= 3369 3318
imp 3484 89
all 3485
imp 3486 89
+ 3318 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
imp 3492 3373
imp 3487 3493
+ 3335 3177
+ 3495 1
= 3496 17
imp 3497 89
all 3498
imp 3499 89
= 3496 5
imp 3501 89
all 3502
imp 3503 89
imp 118 3504
imp 3500 3505
all 3506
spec 135 3376 1022
spec 3507 637 3508
spec 3494 638 3509
* 629 178
+ 3511 1
= 3512 3303
imp 3513 89
all 3514
imp 3515 89
= 3355 3511
imp 3517 89
all 3518
imp 3519 89
* 3163 355
= 3369 3521
imp 3522 89
all 3523
imp 3524 89
+ 3521 1
= 3526 5
imp 3527 89
all 3528
imp 3529 89
imp 3530 3373
imp 3525 3531
* 627 6
spec 3507 3533 3508
spec 3532 637 3534
= 3376 3533
= 3354 1
imp 3537 3373
spec 120 3376 1022
spec 3538 3533 3539
= 1 3511
mulS 627 5
law 3542
refl 3533
law 3544
subst 3541 3533 3376 3543 3545
mp 3536 3540 3546
mp 3520 3535 3547
= 3108 629
imp 3549 89
all 3550
imp 3551 89
= 3164 3163
imp 3553 89
all 3554
imp 3555 89
* 3163 5
= 3526 3557
imp 3558 89
all 3559
imp 3560 89
imp 2122 3561
imp 3556 3562
= 3178 3177
imp 3564 89
all 3565
imp 3566 89
* 3177 17
+ 3568 1
* 3177 5
= 3569 3570
imp 3571 89
all 3572
imp 3573 89
imp 118 3574
imp 3567 3575
all 3576
+ 3449 1
= 3578 122
imp 3579 89
all 3580
imp 3581 89
* 3449 17
+ 3583 1
= 3584 158
imp 3585 89
all 3586
imp 3587 89
imp 118 3588
imp 3582 3589
all 3590
all 3591
spec 167 627 1022
spec 3592 627 3593
spec 3577 6 3594
spec 3563 1 3595
spec 107 627 1022
mp 3552 3596 3597
mp 196 3598 1022
mp 3516 3548 3599
mp 3483 3510 3600
= 638 638
spec 3477 17 1022
refl 638
law 3604
mp 3602 3603 3605
intro 3606
mp 3479 3601 3607
mp 3359 3474 3608
mp 3313 3353 3609
= 638 635
= 3304 1
imp 3612 3328
spec 120 638 1022
spec 3613 635 3614
= 1 3295
refl 635
law 3617
subst 3616 635 283 1022 3618
subst 3612 283 635 3619 1022
mp 3611 3615 3620
mp 3309 3610 3621
mp 3301 3302 3622
intro 3623
imp 214 89
spec 625 1 1022
spec 624 5 3626
mp 3625 3627 1022
mp 196 3624 3628
intro 3629
dne 3630
intro 3631
intro 3632
intro 3633
gen 3634
gen 3635
gen 3636
gen 3637
gen 3638
gen 3639
mp 648 3293 3640
intro 3641
imp 2060 89
spec 220 1 1022
spec 219 5 3644
imp 131 89
= 8 122
imp 3647 89
all 3648
imp 3649 89
imp 3646 3650
spec 216 5 1022
spec 3651 1 3652
mp 210 3653 1022
mp 214 3645 3654
imp 670 131
spec 120 5 1022
spec 3656 1 3657
refl 1
law 3659
subst 2060 1 5 1022 3660
mp 114 3658 3661
mp 118 1022 3662
intro 3663
mp 3643 3655 3664
intro 3665
gen 3666
gen 3667
mp 626 3642 3668
intro 3669
= 378 137
imp 3671 89
imp 377 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 245 3680
spec 390 5 1022
spec 3681 1 3682
spec 2144 1 2145
spec 112 1 1022
mp 112 3684 3685
subst 201 0 1 1022 2150
mp 201 1022 3687
intro 3688
mp 2142 3686 3689
mp 245 3683 3690
imp 2493 89
imp 707 201
imp 668 89
all 3694
imp 3695 89
imp 713 3696
imp 3697 89
imp 3693 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
spec 3701 5 1022
imp 601 2702
imp 668 2603
all 3706
imp 2712 2630
all 3708
all 3709
spec 612 122 1022
spec 3710 17 3711
spec 3707 5 3712
spec 3705 1 3713
mp 382 3714 1022
mp 608 3704 3715
intro 3716
mp 3703 1022 3717
intro 3718
gen 3719
mp 384 1022 3720
intro 3721
dne 3722
mp 3692 1022 3723
intro 3724
gen 3725
mp 387 3691 3726
intro 3727
dne 3728
mp 621 1022 3729
intro 3730
= 0 0
imp 201 3732
* 5 0
+ 3734 1
= 3735 17
imp 3736 89
imp 426 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 245 3742
imp 3743 89
imp 3733 3744
imp 3745 89
spec 619 0 1022
intro 2150
mp 3733 1022 3748
imp 245 2142
spec 199 0 1022
spec 3750 1 3751
mp 245 3752 1022
subst 2060 1 0 1022 3660
mp 2141 3753 3754
intro 3755
dne 3756
intro 3757
mp 3743 3749 3758
intro 3759
mp 3746 3747 3760
intro 3761
mp 621 1022 3762
intro 3763
mp 202 3731 3764
intro 3765
dne 3766
gen 3767
gen 3768
mp 623 3670 3769
intro 3770
spec 3750 17 3751
= 241 178
imp 3773 89
all 3774
imp 3775 89
imp 196 245
imp 3776 3777
spec 3023 203 3024
spec 3778 17 3779
spec 3027 1 3028
mp 112 3781 3685
mp 353 3780 3782
mp 381 1022 2158
intro 3784
dne 3785
mp 377 3783 3786
mp 398 3772 3787
refl 17
law 3789
subst 393 17 0 1022 3790
mp 2135 3788 3791
intro 3792
dne 3793
intro 3794
mp 591 1022 3795
spec 602 1 1022
mp 382 3797 1022
intro 3798
intro 3799
mp 605 3796 3800
intro 3801
intro 3802
gen 3803
gen 3804
gen 3805
gen 3806
mp 613 3771 3807
intro 3808
+ 122 69
+ 0 70
= 3810 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
spec 496 1 1022
spec 495 5 3819
+ 137 69
= 3821 3811
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
+ 137 70
= 3810 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
+ 137 158
+ 283 320
= 3837 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
+ 283 158
+ 17 320
= 3846 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
= 3837 3847
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3854 3861
imp 3845 3862
+ 283 531
= 3864 543
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 3864 534
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 541 3878
imp 3871 3879
all 3880
spec 529 1 1022
spec 528 5 3882
spec 3881 17 3883
spec 3863 0 3884
+ 122 70
= 3821 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
= 486 3838
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3854 3900
spec 553 1 1022
spec 552 17 3902
spec 3901 5 3903
+ 283 1561
+ 17 2216
= 3905 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 3854
imp 902 3914
+ 122 2371
+ 17 2250
= 3916 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 541
imp 919 3925
all 3926
spec 563 1 1022
spec 562 122 3928
spec 3927 17 3929
spec 3915 5 3930
mp 573 1022 1022
intro 3932
intro 3933
mp 575 1022 3934
intro 3935
dne 3936
mp 572 3937 1119
intro 3938
dne 3939
mp 291 3931 3940
mp 508 3941 1022
mp 3893 3904 3942
mp 3836 3885 3943
spec 566 1 1022
spec 565 17 3945
mp 575 1022 1140
intro 3947
dne 3948
mp 295 3946 3949
mp 3828 3944 3950
mp 3818 3820 3951
mp 270 1022 3952
mp 291 1022 3940
imp 781 295
imp 287 3955
all 3956
imp 3957 89
imp 902 3958
imp 3959 89
imp 3960 89
imp 278 3961
mp 3960 1022 1022
intro 3963
intro 3964
mp 3962 1022 3965
intro 3966
dne 3967
mp 3957 1022 1022
intro 3969
intro 3970
mp 3959 3968 3971
intro 3972
dne 3973
spec 3956 1 3974
+ 283 69
= 3976 3811
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
spec 495 122 3819
= 3976 3829
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
+ 777 158
= 3992 3838
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 3992 3847
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3854 4006
imp 3999 4007
+ 924 531
= 4009 543
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 4009 534
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 541 4023
imp 4016 4024
all 4025
spec 528 122 3882
spec 4026 17 4027
spec 4008 0 4028
+ 283 70
= 3821 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
spec 3901 122 3903
= 2372 3917
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 3854
imp 1187 4046
= 320 924
imp 4048 89
all 4049
imp 4050 89
+ 122 2392
+ 17 2394
= 4052 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 541
imp 4051 4061
all 4062
spec 562 137 3928
spec 4063 17 4064
spec 4047 122 4065
mp 287 4066 1022
+ 137 2216
= 3905 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
+ 777 2371
= 4076 3917
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
+ 17 2371
+ 777 2250
= 4084 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4083 4092
+ 17 2392
= 4094 2395
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4060 4101
all 4102
spec 553 137 1022
spec 4103 122 4104
spec 4093 17 4105
mp 4075 4106 1022
mp 2368 4067 4107
mp 4037 4038 4108
mp 3991 4029 4109
mp 295 3946 1022
mp 3828 4110 4111
mp 3983 3984 4112
mp 291 3975 4113
mp 287 4114 1022
intro 4115
intro 4116
gen 4117
mp 578 3954 4118
intro 4119
mp 581 3953 4120
intro 4121
intro 4122
intro 4123
gen 4124
gen 4125
gen 4126
gen 4127
mp 590 3809 4128
intro 4129
+ 0 533
= 532 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
+ 17 2527
= 4139 487
imp 4140 89
all 4141
imp 4142 89
spec 4136 0 1022
+ 5 2520
= 4145 3811
spec 4141 1 1022
= 4139 1
= 158 1
+ 0 158
= 1 4150
= 4150 1
+ 0 1330
spec 3 1330 1022
= 4150 2
refl 3811
law 4156
subst 4155 70 1330 1337 4157
subst 4152 4153 1330 4154 4158
subst 4151 3811 1330 4159 4157
subst 4149 1330 3811 4160 1337
subst 1333 70 5 1022 1339
subst 670 70 3811 4161 4162
+ 5 0
add0 5
law 4165
= 4139 25
refl 4145
law 4168
subst 4167 2520 0 2536 4169
subst 4148 4164 5 4166 4170
subst 4148 5 3811 4163 4171
mp 4146 4147 4172
intro 4173
mp 4143 4144 4174
intro 4175
mp 4138 1022 4176
intro 4177
gen 4178
mp 255 1022 4179
intro 4180
dne 4181
intro 4182
gen 4183
gen 4184
mp 567 4130 4185
intro 4186
+ 122 2216
= 2360 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
+ 137 2250
= 2372 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
+ 777 2392
+ 283 2394
= 4204 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
* 924 596
+ 283 4213
= 4214 4196
imp 4215 89
all 4216
imp 4217 89
spec 4210 69 1022
* 777 69
+ 137 4220
* 777 70
+ 122 4222
= 4221 4223
spec 4216 70 1022
= 4214 1
* 1064 5
+ 137 4227
* 1069 17
+ 283 4229
= 4230 1
+ 283 1064
= 4232 1
= 2360 1
+ 122 1560
* 1069 5
+ 137 4236
= 4237 1
* 17 777
* 1 4239
+ 4240 122
* 924 158
+ 137 4242
= 1 4243
= 4243 1
+ 122 4240
= 138 3200
spec 15 122 1022
spec 4247 4240 4248
= 4243 138
= 4242 1
* 777 1330
* 924 1434
= 4253 1
* 1 1064
* 5 1069
= 4256 59
* 1 924
= 2250 4258
spec 66 777 1022
spec 4259 17 4260
refl 4255
law 4262
subst 4257 1064 4239 4261 4263
* 1 777
* 4265 17
* 5 924
* 4267 1
* 5 2250
= 4268 4269
spec 85 777 1845
spec 4270 17 4271
* 2216 17
* 2371 122
= 4274 1334
spec 4259 1 4260
refl 4273
law 4277
subst 4275 2216 4265 4276 4278
= 1 4274
* 2371 1
* 924 59
= 4281 4282
* 2392 1
* 962 59
= 4284 4285
all 4286
spec 86 777 1022
spec 4287 1 4288
spec 4283 17 4289
subst 4280 4273 4252 4290 4278
subst 4254 4273 4266 4279 4291
subst 4254 4266 4255 4272 4292
subst 4254 4255 4240 4264 4293
= 4242 2250
refl 4222
law 4296
subst 4295 70 1330 1337 4297
subst 4251 4252 4240 4294 4298
refl 4223
law 4300
subst 4250 4222 4240 4299 4301
subst 4245 4246 4241 4249 4302
subst 4244 4223 4241 4303 4301
= 4237 138
= 4236 1
* 4239 1
* 122 924
* 4308 5
= 4309 1
* 17 4265
* 122 4267
= 4312 1
* 1330 777
spec 1874 777 1875
* 70 777
* 158 924
= 4317 4258
refl 4316
law 4319
subst 4318 70 1330 1337 4320
= 1 4317
spec 1741 777 1885
subst 4322 4316 4311 4323 4320
subst 4313 4316 4314 4321 4324
subst 4313 4314 4240 4315 4325
* 17 2216
* 122 2371
= 4328 320
refl 4327
law 4330
subst 4329 2216 4265 4276 4331
* 4308 1
* 122 2250
= 4333 4334
spec 1883 777 1884
spec 4335 1 4336
subst 4310 4327 4311 4332 4337
subst 4310 4311 4240 4326 4338
= 4236 64
refl 1560
law 4341
subst 4340 1064 4239 4261 4342
subst 4306 4307 4240 4339 4343
refl 4235
law 4345
subst 4305 1560 4240 4344 4346
subst 4238 4246 4241 4249 4347
subst 4238 4241 4223 4304 4348
+ 137 64
= 2360 4350
= 1 1069
refl 1064
law 4353
subst 4352 1064 283 1022 4354
refl 501
law 4356
subst 4351 283 1064 4355 4357
subst 4234 4235 4223 4349 4358
subst 4233 501 4223 4359 1022
+ 283 1330
= 4230 4361
refl 4228
law 4363
subst 4362 1064 283 1022 4364
subst 4231 499 4223 4360 4365
* 5 4239
+ 4367 137
= 1 4230
+ 137 4367
= 3063 3203
spec 15 137 1022
spec 4371 4367 4372
= 4230 3063
= 4229 1
* 4239 5
* 4308 17
= 4377 1
* 5 777
* 17 4379
* 17 924
* 122 4381
= 4382 1
* 1664 777
= 1867 1890
spec 1742 17 1743
spec 4385 777 4386
* 69 777
* 596 924
= 4389 4258
spec 1335 5 1336
refl 4388
law 4392
subst 4390 69 1664 4391 4393
= 1 4389
= 754 1822
spec 1883 5 1884
spec 4396 777 4397
subst 4395 4388 4380 4398 4393
subst 4383 4388 4384 4394 4399
subst 4383 4384 4367 4387 4400
* 17 1561
* 924 17
* 122 4403
= 4404 320
spec 4259 5 4260
refl 4402
law 4407
subst 4405 1561 4379 4406 4408
spec 4335 5 4336
subst 4378 4402 4380 4409 4410
subst 4378 4380 4367 4401 4411
= 4229 1330
refl 4227
law 4414
subst 4413 1064 4239 4261 4415
subst 4375 4376 4367 4412 4416
subst 4374 4227 4367 4417 4364
subst 4231 4370 4368 4373 4418
subst 4369 4228 4368 4419 4364
= 4214 3063
= 4213 1
* 777 1664
* 924 801
= 4424 1
* 5 1064
* 17 1069
= 4427 70
refl 4426
law 4429
subst 4428 1064 4239 4261 4430
* 4379 17
* 4381 1
* 17 2250
= 4433 4434
spec 1742 777 1743
spec 4435 17 4436
* 1561 17
* 4403 122
= 4439 1334
refl 4438
law 4441
subst 4440 1561 4379 4406 4442
= 1 4439
* 4403 1
* 924 70
= 4445 4446
spec 4287 5 4288
spec 4447 17 4448
subst 4444 4438 4423 4449 4442
subst 4425 4438 4432 4443 4450
subst 4425 4432 4426 4437 4451
subst 4425 4426 4367 4431 4452
= 4213 2250
refl 4220
law 4455
subst 4454 69 1664 4391 4456
subst 4422 4423 4367 4453 4457
refl 4221
law 4459
subst 4421 4220 4367 4458 4460
subst 4226 4370 4368 4373 4461
subst 4226 4368 4228 4420 4462
subst 4226 4228 4223 4366 4463
mp 4224 4225 4464
intro 4465
mp 4218 4219 4466
intro 4467
mp 4212 1022 4468
intro 4469
gen 4470
mp 504 1022 4471
intro 4472
dne 4473
mp 4203 1022 4474
intro 4475
gen 4476
mp 507 1022 4477
intro 4478
dne 4479
mp 4195 1022 4480
intro 4481
gen 4482
mp 557 1022 4483
intro 4484
dne 4485
intro 4486
intro 4487
gen 4488
gen 4489
gen 4490
gen 4491
mp 564 4187 4492
intro 4493
spec 2366 1 1022
= 534 532
spec 2354 5 1022
+ 137 1553
= 1 4498
refl 532
law 4500
subst 4499 532 534 1022 4501
mp 4496 4497 4502
intro 4503
mp 2356 4495 4504
intro 4505
mp 2368 1022 4506
intro 4507
gen 4508
mp 537 1022 4509
intro 4510
dne 4511
mp 2359 1022 4512
intro 4513
gen 4514
mp 540 1022 4515
intro 4516
dne 4517
intro 4518
gen 4519
gen 4520
gen 4521
mp 554 4494 4522
intro 4523
= 3905 4188
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
= 4076 4196
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
+ 924 2392
= 4539 4205
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
* 997 5
+ 962 4547
* 997 1
+ 777 4549
= 4548 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
* 962 143
+ 924 4558
= 4559 4205
imp 4560 89
all 4561
imp 4562 89
spec 4555 145 1022
* 924 145
+ 777 4565
* 924 25
+ 137 4567
= 4566 4568
spec 4561 25 1022
= 4559 1
+ 777 1069
+ 4572 2371
* 962 137
+ 924 4574
* 962 17
+ 4575 4576
= 4577 1
+ 283 4403
+ 4579 2371
+ 777 2880
+ 4581 4576
= 4582 1
+ 2372 4403
+ 777 4576
+ 4585 2880
= 4586 1
+ 4196 4403
+ 283 2392
+ 4589 2880
= 4590 1
+ 4381 137
+ 4258 4592
* 962 145
+ 283 4594
= 1 4595
= 4595 1
+ 4258 4381
+ 137 4598
* 5 962
* 122 962
+ 4600 4601
+ 283 4602
= 4603 1
+ 137 4381
+ 4258 4605
+ 283 4601
+ 4600 4607
+ 4600 1
= 4608 4609
spec 4371 4381 4372
refl 4606
law 4612
subst 4610 4605 4592 4611 4613
+ 283 4609
+ 4600 3063
= 4615 4616
+ 777 8
+ 5 3068
= 4618 4619
all 4620
spec 34 137 1022
spec 4621 4258 4622
spec 4617 4381 4623
subst 4604 4606 4593 4614 4624
= 4595 3063
= 4594 1
* 924 42
+ 5 122
* 962 4629
= 4630 1
+ 2250 4403
+ 2392 2880
= 4633 1
+ 4258 4403
+ 4600 2880
= 4636 4609
* 1 962
= 2394 4638
spec 66 924 1022
spec 4639 17 4640
refl 4635
law 4642
subst 4637 4403 4381 4641 4643
+ 1 2880
= 4633 4645
spec 4639 1 4640
refl 4632
law 4648
subst 4646 2250 4258 4647 4649
subst 4634 4635 4598 4644 4650
* 962 8
+ 2392 2394
= 4652 4653
* 997 8
+ 4547 4549
= 4655 4656
all 4657
spec 74 924 1022
spec 4658 1 4659
spec 4654 17 4660
subst 4631 4632 4598 4651 4661
= 4594 2394
+ 1 122
= 123 4664
spec 15 17 1022
spec 4665 1 4666
refl 4567
law 4668
subst 4663 25 42 4667 4669
subst 4627 4628 4598 4662 4670
refl 4568
law 4672
subst 4626 4567 4598 4671 4673
subst 4597 4599 4593 4625 4674
subst 4596 4568 4593 4675 4673
+ 4258 137
+ 4677 4381
+ 4600 283
+ 4679 4601
= 4680 1
+ 4679 1
= 4682 4616
* 17 997
+ 4684 5
+ 4685 1
+ 4684 8
= 4686 4687
all 4688
spec 23 4258 1022
spec 4689 137 4690
spec 4683 4381 4691
subst 4681 4606 4593 4614 4692
+ 4677 4403
+ 4679 2880
= 4695 4682
refl 4694
law 4697
subst 4696 4403 4381 4641 4698
= 4590 4645
= 4589 1
+ 137 4258
spec 4371 4258 4372
= 4589 3063
refl 4196
law 4705
subst 4704 2250 4258 4647 4706
subst 4701 4702 4677 4703 4707
refl 4588
law 4709
subst 4700 4196 4677 4708 4710
subst 4591 4694 4678 4699 4711
subst 4591 4678 4593 4693 4712
subst 4591 4593 4568 4676 4713
= 4586 4645
refl 4584
law 4716
subst 4715 2372 4196 1022 4717
subst 4587 4588 4568 4714 4718
+ 4381 283
+ 4267 4720
= 1 4586
+ 4267 283
+ 4723 4381
* 17 962
+ 4725 777
+ 4726 4601
= 4727 1
+ 283 4381
+ 4267 4729
+ 777 4601
+ 4725 4731
+ 4725 1
= 4732 4733
+ 1 777
= 3068 4735
spec 15 283 1022
spec 4736 4381 4737
refl 4730
law 4739
subst 4734 4729 4720 4738 4740
+ 4726 1
+ 4725 3068
= 4742 4743
* 122 997
+ 4745 5
+ 4746 1
+ 4745 8
= 4747 4748
all 4749
spec 23 4267 1022
spec 4750 283 4751
spec 4744 4381 4752
subst 4728 4730 4721 4741 4753
+ 4723 4403
+ 4726 2880
= 4756 4742
refl 4755
law 4758
subst 4757 4403 4381 4641 4759
= 4585 1
+ 283 4267
spec 4736 4267 4737
= 4585 3068
spec 4639 5 4640
refl 2372
law 4766
subst 4764 2371 4267 4765 4767
subst 4761 4762 4723 4763 4768
subst 4715 2372 4723 4769 4717
subst 4587 4755 4724 4760 4770
subst 4587 4724 4721 4754 4771
subst 4722 4584 4721 4772 4717
+ 4720 4267
+ 4601 777
+ 4775 4725
= 4776 1
+ 4381 4723
+ 4601 4733
+ 4601 1
+ 4725 4780
= 4779 4781
* 137 997
+ 4783 8
+ 4783 1
+ 5 4785
= 4784 4786
all 4787
spec 34 4381 1022
spec 4788 4267 4789
spec 4782 283 4790
+ 4381 4762
+ 777 4725
+ 4601 4793
= 4794 4780
refl 4792
law 4796
subst 4795 4762 4723 4763 4797
+ 4775 1
+ 4601 3068
= 4799 4800
+ 4783 5
+ 4802 1
= 4803 4784
all 4804
spec 23 4381 1022
spec 4805 283 4806
spec 4801 4267 4807
subst 4777 4792 4778 4798 4808
subst 4777 4778 4721 4791 4809
+ 4720 2371
+ 4775 4576
= 4812 4799
refl 4811
law 4814
subst 4813 2371 4267 4765 4815
+ 1 4576
= 4582 4817
= 4581 1
= 4581 3068
refl 4579
law 4821
subst 4820 4403 4381 4641 4822
subst 4819 4729 4720 4738 4823
refl 4580
law 4825
subst 4818 4579 4720 4824 4826
subst 4583 4811 4774 4816 4827
subst 4583 4774 4721 4810 4828
subst 4583 4721 4584 4773 4829
subst 4583 4584 4568 4719 4830
= 4577 4817
refl 4573
law 4833
subst 4832 4572 4579 1022 4834
subst 4578 4580 4568 4831 4835
+ 4308 777
+ 4267 4837
= 1 4577
+ 4837 4267
* 137 962
+ 4841 924
+ 4842 4725
= 4843 1
+ 4267 777
+ 4308 4845
+ 4841 4733
+ 4841 1
+ 4725 4848
= 4847 4849
* 283 997
+ 4851 8
+ 4851 1
+ 5 4853
= 4852 4854
all 4855
spec 34 4308 1022
spec 4856 4267 4857
spec 4850 777 4858
+ 777 4267
+ 4308 4860
+ 924 4725
+ 4841 4862
= 4863 4848
+ 924 1
+ 1 924
= 4865 4866
spec 15 777 1022
spec 4867 4267 4868
refl 4861
law 4870
subst 4864 4860 4845 4869 4871
+ 4842 1
+ 4841 4865
= 4873 4874
+ 4851 5
+ 4876 1
= 4877 4852
all 4878
spec 23 4308 1022
spec 4879 777 4880
spec 4875 4267 4881
subst 4844 4861 4846 4872 4882
subst 4844 4846 4838 4859 4883
+ 4837 2371
+ 4842 4576
= 4886 4873
refl 4885
law 4888
subst 4887 2371 4267 4765 4889
= 4575 1
+ 777 4308
spec 4867 4308 4868
= 4575 4865
spec 4639 122 4640
refl 4572
law 4896
subst 4894 1069 4308 4895 4897
subst 4891 4892 4837 4893 4898
subst 4832 4572 4837 4899 4834
subst 4578 4885 4840 4890 4900
subst 4578 4840 4838 4884 4901
subst 4839 4573 4838 4902 4834
+ 4267 4308
+ 777 4904
+ 4725 4841
+ 924 4906
= 4907 1
+ 4267 4892
+ 924 4841
+ 4725 4910
= 4911 4733
refl 4909
law 4913
subst 4912 4892 4837 4893 4914
+ 924 4733
+ 4725 4865
= 4916 4917
+ 962 8
+ 962 1
+ 5 4920
= 4919 4921
all 4922
spec 34 777 1022
spec 4923 4267 4924
spec 4918 4308 4925
subst 4908 4909 4838 4915 4926
= 4559 4865
= 4558 1
* 924 4629
+ 17 137
* 962 4931
= 4932 1
+ 2371 1069
+ 4576 4574
= 4935 1
+ 4267 1069
+ 4725 4574
= 4938 4733
refl 4937
law 4940
subst 4939 1069 4308 4895 4941
+ 1 4574
= 4935 4943
refl 4934
law 4945
subst 4944 2371 4267 4765 4946
subst 4936 4937 4904 4942 4947
* 962 25
+ 4576 2394
= 4949 4950
spec 4658 5 4659
spec 4951 122 4952
subst 4933 4934 4904 4948 4953
= 4558 2394
spec 4247 5 4248
refl 4565
law 4957
subst 4955 145 4629 4956 4958
subst 4929 4930 4904 4954 4959
refl 4566
law 4961
subst 4928 4565 4904 4960 4962
subst 4571 4905 4838 4927 4963
subst 4571 4838 4573 4903 4964
subst 4571 4573 4568 4836 4965
mp 4569 4570 4966
intro 4967
mp 4563 4564 4968
intro 4969
mp 4557 1022 4970
intro 4971
gen 4972
mp 4199 1022 4973
intro 4974
dne 4975
mp 4546 1022 4976
intro 4977
gen 4978
mp 4202 1022 4979
intro 4980
dne 4981
mp 4538 1022 4982
intro 4983
gen 4984
mp 504 1022 4985
intro 4986
dne 4987
mp 4531 1022 4988
intro 4989
gen 4990
mp 507 1022 4991
intro 4992
dne 4993
intro 4994
intro 4995
gen 4996
gen 4997
gen 4998
gen 4999
mp 530 4524 5000
intro 5001
+ 122 156
= 533 5003
imp 5004 89
all 5005
imp 5006 89
= 533 156
imp 5008 89
all 5009
imp 5010 89
+ 137 5
= 500 5012
imp 5013 89
all 5014
imp 5015 89
= 500 137
imp 5017 89
all 5018
imp 5019 89
imp 5016 5020
imp 1226 5021
= 2216 5
imp 5023 89
all 5024
imp 5025 89
= 2216 18
imp 5027 89
all 5028
imp 5029 89
= 2216 17
imp 5031 89
all 5032
imp 5033 89
imp 5030 5034
imp 5026 5035
all 5036
spec 484 122 1022
spec 5037 17 5038
spec 5022 158 5039
= 158 158
spec 5009 5 1022
refl 158
law 5043
mp 5041 5042 5044
intro 5045
mp 5011 5040 5046
= 320 486
spec 5005 1 1022
= 531 1
= 1 5003
refl 486
law 5052
subst 5051 486 487 1022 5053
+ 0 531
= 1 5055
= 5055 1
+ 0 1334
spec 3 1334 1022
= 5055 2
refl 487
law 5061
subst 5060 320 1334 1851 5062
subst 5057 5058 1334 5059 5063
subst 5056 487 1334 5064 5062
subst 5050 1334 487 5065 1851
subst 5050 487 486 5054 5066
mp 5048 5049 5067
intro 5068
mp 5007 5047 5069
mp 558 1022 5070
intro 5071
gen 5072
mp 490 1022 5073
intro 5074
dne 5075
mp 324 1022 5076
intro 5077
gen 5078
mp 493 1022 5079
intro 5080
dne 5081
intro 5082
gen 5083
gen 5084
mp 497 5002 5085
intro 5086
+ 5 17
= 320 5088
imp 5089 89
all 5090
imp 5091 89
= 533 18
imp 5093 89
all 5094
imp 5095 89
imp 5096 1490
imp 1926 5097
= 500 18
imp 5099 89
all 5100
imp 5101 89
imp 5102 1226
imp 1496 5103
all 5104
spec 479 17 1022
spec 5105 1 5106
spec 5098 5 5107
mp 475 5108 1022
spec 2664 1 2665
subst 1490 8 13 5110 1022
mp 5092 5109 5111
intro 5112
intro 5113
gen 5114
gen 5115
gen 5116
mp 485 5087 5117
intro 5118
+ 122 17
= 533 5120
imp 5121 89
all 5122
+ 137 122
+ 5124 1
= 5125 137
imp 5126 89
all 5127
imp 5128 89
spec 102 137 1022
subst 5026 0 17 3791 5130
intro 5131
= 123 0
imp 5133 89
all 5134
imp 5135 89
spec 336 17 1022
+ 122 137
+ 5138 1
+ 0 137
= 5139 5140
imp 5141 89
all 5142
imp 5143 89
+ 5012 1
+ 0 5
= 5145 5146
imp 5147 89
all 5148
imp 5149 89
= 138 0
imp 5151 89
all 5152
imp 5153 89
imp 5150 5154
+ 283 5
+ 5156 1
= 5157 18
imp 5158 89
all 5159
imp 5160 89
= 3063 17
imp 5162 89
all 5163
imp 5164 89
imp 5161 5165
all 5166
spec 176 17 1022
spec 5167 0 5168
spec 5155 122 5169
= 5125 5140
imp 5171 89
all 5172
imp 5173 89
= 5139 5124
imp 5175 89
all 5176
imp 5177 89
+ 137 283
+ 5179 1
+ 283 137
= 5180 5181
imp 5182 89
all 5183
imp 5184 89
+ 5181 1
= 5186 5
imp 5187 89
all 5188
imp 5189 89
= 5180 5
imp 5191 89
all 5192
imp 5193 89
imp 5190 5194
imp 5185 5195
+ 0 122
+ 283 777
+ 5198 1
= 5199 17
imp 5200 89
all 5201
imp 5202 89
= 5199 5
imp 5204 89
all 5205
imp 5206 89
imp 118 5207
imp 5203 5208
all 5209
+ 17 122
spec 135 5211 1022
spec 5210 5120 5212
spec 5196 5197 5213
= 5211 5120
= 5138 1
imp 5216 5194
spec 120 5211 1022
spec 5217 5120 5218
= 1 5124
spec 4247 17 4248
refl 5120
law 5222
subst 5220 5120 5211 5221 5223
mp 5215 5219 5224
mp 5178 5214 5225
= 138 5140
imp 5227 89
all 5228
imp 5229 89
= 5186 283
imp 5231 89
all 5232
imp 5233 89
= 3063 5
imp 5235 89
all 5236
imp 5237 89
imp 5238 5190
imp 5234 5239
+ 777 283
+ 5241 1
= 5242 17
imp 5243 89
all 5244
imp 5245 89
= 5242 5
imp 5247 89
all 5248
imp 5249 89
imp 118 5250
imp 5246 5251
all 5252
spec 135 5120 1022
spec 5253 122 5254
spec 5240 5197 5255
mp 5129 5256 1022
= 122 5197
= 137 1
imp 5259 5238
spec 120 122 1022
spec 5260 5197 5261
= 1 5140
spec 3 122 1022
refl 5197
law 5265
subst 5263 5197 122 5264 5266
mp 5258 5262 5267
mp 5230 5257 5268
mp 5174 5226 5269
mp 5144 5170 5270
mp 5136 5137 5271
mp 392 5132 5272
intro 5273
= 2816 137
imp 5275 89
all 5276
imp 5277 89
= 5125 498
imp 5279 89
all 5280
imp 5281 89
= 5186 1064
imp 5283 89
all 5284
imp 5285 89
+ 1064 1
= 5287 5
imp 5288 89
all 5289
imp 5290 89
imp 5291 5190
imp 5286 5292
spec 5253 533 5254
spec 5293 122 5294
= 5120 533
= 5124 1
imp 5297 5190
spec 120 5120 1022
spec 5298 533 5299
= 1 498
refl 533
law 5302
subst 5301 533 5120 1022 5303
mp 5296 5300 5304
mp 5282 5295 5305
= 2592 137
imp 5307 89
all 5308
imp 5309 89
= 2816 1553
imp 5311 89
all 5312
imp 5313 89
* 777 122
= 5287 5315
imp 5316 89
all 5317
imp 5318 89
+ 5315 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
imp 5324 5291
imp 5319 5325
+ 1069 1
= 5327 17
imp 5328 89
all 5329
imp 5330 89
= 5327 5
imp 5332 89
all 5333
imp 5334 89
imp 118 5335
imp 5331 5336
all 5337
spec 135 533 1022
spec 5338 531 5339
spec 5326 122 5340
= 3063 283
imp 5342 89
all 5343
imp 5344 89
= 3068 777
imp 5346 89
all 5347
imp 5348 89
= 5287 1561
imp 5350 89
all 5351
imp 5352 89
imp 118 5353
imp 5349 5354
= 4865 924
imp 5356 89
all 5357
imp 5358 89
+ 4403 1
= 5360 2371
imp 5361 89
all 5362
imp 5363 89
imp 118 5364
imp 5359 5365
all 5366
= 4920 122
imp 5368 89
all 5369
imp 5370 89
+ 4576 1
= 5372 158
imp 5373 89
all 5374
imp 5375 89
imp 118 5376
imp 5371 5377
all 5378
all 5379
spec 167 137 1022
spec 5380 137 5381
spec 5367 1 5382
spec 5355 5 5383
spec 107 137 1022
mp 5345 5384 5385
mp 214 5386 3654
mp 5314 5341 5387
= 531 122
= 1553 1
imp 5390 5324
spec 120 531 1022
spec 5391 122 5392
mp 5389 5393 1022
mp 5310 5388 5394
mp 5278 5306 5395
mp 5129 5274 5396
mp 1930 1022 5397
intro 5398
= 2216 137
imp 5400 89
all 5401
imp 5402 89
spec 5401 1 1022
= 2352 5124
+ 1 1561
= 5406 3200
= 1561 137
imp 5407 5408
+ 1 4403
= 5410 13
= 4403 5
imp 5411 5412
all 5413
spec 46 500 1022
spec 5414 122 5415
spec 5409 137 5416
= 3905 1
+ 1553 500
+ 5315 1561
= 5420 1
* 283 25
* 777 145
= 5423 1
= 5423 2216
refl 5422
law 5426
subst 5425 25 5 1022 5427
subst 5424 498 5124 1022 5428
= 1 5423
* 777 123
+ 5315 2216
= 5431 5432
* 924 8
+ 2371 2250
= 5434 5435
all 5436
spec 74 283 1022
spec 5437 17 5438
spec 5433 1 5439
subst 5430 5422 5419 5440 5427
subst 5421 5422 5124 5429 5441
= 3905 5406
= 1 5315
refl 1553
law 5445
subst 5444 1553 137 1022 5446
refl 2352
law 5448
subst 5443 137 1553 5447 5449
subst 5418 5419 5124 5442 5450
mp 5405 5417 5451
mp 1927 5404 5452
intro 5453
mp 5403 1022 5454
intro 5455
gen 5456
mp 117 1022 5457
intro 5458
dne 5459
mp 1930 1022 5460
intro 5461
mp 210 5399 5462
intro 5463
dne 5464
mp 1930 1022 5465
intro 5466
gen 5467
mp 5123 1022 5468
intro 5469
dne 5470
mp 1926 1022 5471
intro 5472
gen 5473
mp 323 1022 5474
intro 5475
dne 5476
intro 5477
intro 5478
gen 5479
gen 5480
gen 5481
mp 480 5119 5482
intro 5483
mp 452 1022 1022
intro 5485
intro 5486
mp 454 1022 5487
intro 5488
dne 5489
mp 270 1022 1022
intro 5491
intro 5492
mp 451 5490 5493
intro 5494
dne 5495
mp 270 1022 5496
mp 454 1022 1140
intro 5498
dne 5499
mp 295 1022 5500
mp 301 1022 1022
intro 5502
intro 5503
mp 303 1022 5504
intro 5505
dne 5506
mp 298 1022 1022
intro 5508
intro 5509
mp 300 5507 5510
intro 5511
dne 5512
spec 297 1 5513
mp 291 5514 1022
mp 295 5515 1022
intro 5516
intro 5517
gen 5518
mp 457 5501 5519
intro 5520
mp 460 5497 5521
intro 5522
intro 5523
gen 5524
gen 5525
gen 5526
mp 467 5484 5527
intro 5528
+ 17 51
+ 5530 1
+ 5 51
= 5531 5532
imp 5533 89
all 5534
imp 5535 89
= 5145 18
imp 5537 89
all 5538
imp 5539 89
= 138 17
imp 5541 89
all 5542
imp 5543 89
imp 5540 5544
all 5545
spec 176 5 1022
spec 5546 1 5547
spec 174 51 5548
= 179 5532
imp 5550 89
all 5551
imp 5552 89
= 5531 178
imp 5554 89
all 5555
imp 5556 89
+ 122 51
+ 5558 1
= 5559 355
imp 5560 89
all 5561
imp 5562 89
= 5559 5
imp 5564 89
all 5565
imp 5566 89
imp 2122 5567
imp 5563 5568
+ 1 51
+ 137 51
+ 5571 1
= 5572 17
imp 5573 89
all 5574
imp 5575 89
= 5572 5
imp 5577 89
all 5578
imp 5579 89
imp 118 5580
imp 5576 5581
all 5582
spec 135 5532 1022
spec 5583 6 5584
spec 5569 5570 5585
= 5532 6
= 5530 1
imp 5588 5567
spec 120 5532 1022
spec 5589 6 5590
+ 51 5
= 1 178
= 178 1
spec 2664 51 2665
= 1 5530
s 4164
+ 17 0
s 5598
= 5599 203
refl 5597
law 5601
subst 5600 4164 5 4166 5602
addS 5 0
law 5604
subst 5588 5597 6 5603 5605
refl 5532
law 5607
subst 5596 5532 6 5606 5608
subst 5594 5532 5592 5595 5609
refl 6
law 5611
subst 5593 6 5592 5610 5612
subst 5588 5592 6 5613 5595
mp 5587 5591 5614
mp 5557 5586 5615
= 7 5532
imp 5617 89
all 5618
imp 5619 89
imp 196 2122
imp 3085 5621
= 628 17
imp 5623 89
all 5624
imp 5625 89
imp 118 3018
imp 5626 5627
all 5628
spec 135 6 1022
spec 5629 203 5630
spec 5622 5570 5631
mp 183 5632 1022
= 203 5570
= 6 1
imp 5635 196
spec 120 203 1022
spec 5636 5570 5637
= 1 5532
spec 15 1 1022
spec 14 51 5640
refl 5570
law 5642
subst 5639 5570 241 5641 5643
= 5532 1
+ 1 0
s 5646
= 5597 203
add0 1
law 5649
refl 5647
law 5651
subst 5648 5646 1 5650 5652
addS 1 0
law 5654
subst 5645 5647 203 5653 5655
subst 5639 5570 203 5656 5643
subst 5635 5570 241 5641 5657
subst 5635 241 5570 5644 5658
mp 5634 5638 5659
mp 5620 5633 5660
mp 5553 5616 5661
mp 5536 5549 5662
intro 5663
gen 5664
gen 5665
mp 446 5529 5666
intro 5667
imp 410 89
all 5669
imp 5670 89
imp 2584 89
all 5672
imp 5673 89
spec 5672 1 1022
imp 601 2584
imp 668 2616
all 5677
imp 2712 2643
all 5679
all 5680
spec 414 122 1022
spec 5681 17 5682
spec 5678 5 5683
spec 5676 1 5684
mp 382 5685 1022
mp 410 5675 5686
intro 5687
mp 5674 1022 5688
intro 5689
gen 5690
mp 384 1022 5691
intro 5692
dne 5693
mp 5671 1022 5694
intro 5695
gen 5696
mp 387 3691 5697
intro 5698
dne 5699
mp 441 1022 5700
intro 5701
= 5 5
imp 201 5703
+ 59 17
= 5705 17
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 196 5710
imp 5711 89
imp 245 5712
imp 5713 89
imp 5704 5714
imp 5715 89
spec 439 5 1022
intro 1668
mp 5704 1022 5718
mp 5713 5719 3758
intro 5720
mp 5716 5717 5721
intro 5722
mp 441 1022 5723
intro 5724
mp 202 5702 5725
intro 5726
dne 5727
gen 5728
gen 5729
mp 443 5668 5730
intro 5731
mp 394 1022 3795
mp 377 1022 3786
spec 401 5 1022
mp 381 1022 2727
intro 5736
dne 5737
mp 379 5735 5738
intro 5739
mp 403 5734 5740
intro 5741
intro 5742
mp 407 5733 5743
intro 5744
intro 5745
gen 5746
gen 5747
gen 5748
gen 5749
mp 415 5732 5750
intro 5751
spec 348 1 1022
mp 245 5753 1022
imp 2487 89
all 5755
imp 5756 89
imp 2500 89
all 5758
imp 5759 89
subst 417 5 203 1022 1668
= 7 178
imp 5762 89
all 5763
imp 5764 89
+ 3101 5
= 5766 137
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
all 5774
spec 372 1 1022
spec 371 17 5776
+ 3113 1
= 5778 283
imp 5779 89
imp 2102 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
= 7 629
imp 5789 89
all 5790
imp 5791 89
+ 634 1
= 5793 777
imp 5794 89
imp 5792 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
spec 5801 1 1022
= 179 355
imp 5805 89
all 5806
imp 5807 89
imp 5808 5768
imp 5809 89
spec 5783 5 1022
mp 5808 1022 1022
mp 5767 5812 1022
intro 5813
mp 5810 5811 5814
intro 5815
mp 5785 5804 5816
intro 5817
mp 5803 1022 5818
intro 5819
gen 5820
mp 5769 1022 5821
intro 5822
dne 5823
intro 5824
mp 5770 1022 1022
intro 5826
intro 5827
mp 5772 1022 5828
intro 5829
dne 5830
mp 5770 5825 5831
intro 5832
mp 5765 1022 1022
intro 5834
intro 5835
mp 5772 1022 5836
intro 5837
dne 5838
mp 5765 5833 5839
intro 5840
mp 5773 5841 1022
mp 5788 1022 5842
intro 5843
gen 5844
mp 5775 5777 5845
intro 5846
dne 5847
subst 5760 203 5 5761 5848
mp 5757 1022 5849
intro 5850
gen 5851
mp 206 5754 5852
intro 5853
dne 5854
intro 5855
gen 5856
gen 5857
mp 391 5752 5858
intro 5859
= 361 178
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 359 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 371 5870
all 5871
= 5766 0
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5765 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
ind 371
+ 58 0
= 5884 0
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 353 5889
imp 5890 89
spec 5880 0 1022
spec 353 1 1022
mp 353 1022 5893
* 203 0
+ 5895 0
= 5896 0
spec 5886 0 1022
* 6 0
+ 5899 0
= 5900 1
mul0 203
law 5902
add0 5895
law 5904
subst 5901 5895 0 5903 5905
mp 5897 5898 5906
intro 5907
mp 5888 5894 5908
intro 5909
mp 5891 5892 5910
intro 5911
mp 5882 5883 5912
+ 637 5
= 5914 355
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 2102 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
mp 365 1022 1022
intro 5925
intro 5926
mp 367 1022 5927
intro 5928
dne 5929
* 629 1
+ 5931 5
= 5932 627
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5792 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
= 6 355
imp 5943 89
s 178
+ 5945 1
= 5946 627
imp 5947 89
all 5948
imp 5949 89
+ 637 178
= 5951 355
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
spec 5940 6 1022
= 179 627
imp 5960 89
all 5961
imp 5962 89
imp 5594 89
s 355
+ 5965 1
= 5966 5
imp 5967 89
all 5968
imp 5969 89
imp 5964 5970
imp 2122 5971
spec 220 6 1022
spec 5972 355 5973
mp 5963 5974 1022
mp 5944 5975 1022
mp 5950 1022 5976
+ 360 6
= 5978 178
spec 5953 1 1022
+ 634 178
= 5981 1
s 361
+ 634 17
s 5984
= 5985 203
refl 5983
law 5987
subst 5986 361 17 1022 5988
addS 360 5
law 5990
subst 5982 5983 178 5989 5991
mp 5979 5980 5992
intro 5993
mp 5955 5977 5994
intro 5995
mp 5958 5959 5996
intro 5997
mp 5942 1022 5998
intro 5999
+ 637 0
= 6001 355
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 3014 6006
imp 6007 89
spec 5940 0 1022
spec 353 122 1022
mp 3014 1022 6010
* 355 203
+ 6012 0
= 6013 178
spec 6003 203 1022
+ 3533 0
= 6016 1
+ 360 355
= 3376 1
+ 64 1
+ 64 178
= 6020 6021
= 1 627
subst 5593 6 355 1022 5612
refl 355
law 6025
subst 6023 355 6 6024 6026
+ 58 6
refl 6028
law 6029
subst 6022 6 355 6027 6030
subst 6019 5978 178 5992 6031
mulS 355 1
law 6033
add0 6012
law 6035
subst 6017 6012 6018 6034 6036
subst 6017 6018 178 6032 6037
mp 6014 6015 6038
intro 6039
mp 6005 6011 6040
intro 6041
mp 6008 6009 6042
intro 6043
mp 5942 1022 6044
intro 6045
mp 5944 6000 6046
intro 6047
dne 6048
mp 5942 1022 6049
intro 6050
gen 6051
mp 364 5930 6052
intro 6053
dne 6054
intro 6055
mp 359 1022 1022
intro 6057
intro 6058
mp 367 1022 6059
intro 6060
dne 6061
mp 359 6056 6062
mp 5924 1022 6063
intro 6064
gen 6065
mp 370 1022 6066
intro 6067
dne 6068
intro 6069
gen 6070
mp 5872 5913 6071
gen 6072
mp 373 5860 6073
intro 6074
gen 3782
mp 354 6075 6076
intro 6077
spec 208 1 1022
mp 202 6079 3756
intro 6080
gen 6081
mp 349 6078 6082
intro 6083
mp 102 1022 1675
spec 92 1 1022
mp 92 1022 6086
intro 1022
intro 6088
gen 6089
mp 340 6087 6090
intro 6091
mp 343 6085 6092
intro 6093
gen 6094
mp 347 6084 6095
intro 6096
spec 224 1 1022
spec 223 0 6098
mp 335 6099 1022
mp 112 6100 3685
intro 6101
gen 6102
mp 337 6097 6103
intro 6104
= 533 596
imp 6106 89
all 6107
imp 6108 89
* 122 64
= 6110 69
spec 6107 64 1022
* 137 1664
= 6113 1
* 320 5
* 531 17
= 6116 1330
refl 6115
law 6118
subst 6117 320 17 1022 6119
= 1 6116
spec 1857 5 1858
subst 6121 6115 6110 6122 6119
subst 6114 6115 69 6120 6123
mp 6111 6112 6124
intro 6125
mp 6109 1022 6126
intro 6127
gen 6128
mp 323 1022 6129
intro 6130
dne 6131
intro 6132
gen 6133
gen 6134
gen 6135
mp 332 6105 6136
intro 6137
imp 295 670
imp 475 6139
spec 273 5 1022
spec 6140 1 6141
mp 307 1022 1022
intro 6143
intro 6144
mp 309 1137 6145
intro 6146
dne 6147
spec 306 5 6148
mp 278 1022 1022
intro 6150
intro 6151
mp 303 1022 6152
intro 6153
dne 6154
mp 278 6149 6155
mp 282 1022 1022
intro 6157
intro 6158
mp 300 5507 6159
intro 6160
dne 6161
mp 282 6156 6162
mp 256 6142 6163
mp 291 5514 1122
mp 295 6165 1143
mp 270 6164 6166
intro 6167
intro 6168
gen 6169
gen 6170
gen 6171
gen 6172
mp 319 6138 6173
intro 6174
imp 3650 670
imp 131 6176
spec 224 5 1022
spec 6177 1 6178
imp 202 131
imp 475 6180
spec 259 5 1022
spec 6181 1 6182
mp 256 6183 1022
mp 202 6184 1022
mp 118 6179 6185
spec 259 1 1022
spec 258 5 6187
mp 270 6188 1022
mp 1386 6189 1022
mp 214 6186 6190
mp 114 1022 6191
intro 6192
subst 114 0 5 1669 1022
intro 6194
= 48 17
imp 6196 89
all 6197
imp 6198 89
spec 265 5 1022
subst 295 1 0 1022 1022
mp 6199 6200 6201
mp 416 6195 6202
subst 2060 1 5 6203 3660
mp 114 1022 6204
intro 6205
mp 202 6193 6206
intro 6207
dne 6208
mp 114 1022 6209
intro 6210
subst 670 0 1 3754 1022
intro 6212
spec 265 1 1022
subst 270 5 0 1022 1022
mp 264 6214 6215
mp 201 6213 6216
mp 114 1022 6217
intro 6218
mp 1386 6211 6219
intro 6220
dne 6221
intro 6222
intro 6223
gen 6224
gen 6225
mp 274 6175 6226
intro 6227
spec 49 1 1022
= 1 2745
refl 48
law 6231
subst 6230 48 5 1022 6232
subst 670 48 0 6229 6233
mp 416 1022 6234
intro 6235
gen 6236
mp 263 1022 6237
intro 6238
dne 6239
intro 6240
gen 6241
mp 266 6228 6242
intro 6243
= 2480 17
imp 6245 89
all 6246
imp 6247 89
= 123 158
imp 6249 89
all 6250
imp 6251 89
= 138 156
imp 6253 89
all 6254
imp 6255 89
= 157 5
imp 6257 89
all 6258
imp 6259 89
imp 6260 2112
imp 6256 6261
imp 118 5238
imp 5165 6263
all 6264
spec 135 17 1022
spec 6265 70 6266
spec 6262 5 6267
= 138 531
imp 6269 89
all 6270
imp 6271 89
imp 245 6272
spec 251 17 1022
spec 6273 1 6274
mp 245 6275 3690
mp 6252 6268 6276
imp 4149 6260
spec 120 70 1022
spec 6278 5 6279
mp 253 6280 1022
mp 6248 6277 6281
intro 6282
= 158 320
subst 6284 1 0 1022 1339
subst 4149 2520 0 2536 6285
subst 670 70 0 6286 4162
mp 416 1022 6287
intro 6288
mp 202 6283 6289
mp 127 1022 6290
intro 6291
gen 6292
mp 255 1022 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
gen 6299
mp 260 6244 6300
intro 6301
+ 1246 1
= 6303 69
imp 6304 89
all 6305
imp 6306 89
= 25 1246
imp 6308 89
all 6309
imp 6310 89
* 122 51
= 123 6312
imp 6313 89
all 6314
imp 6315 89
+ 6312 1
= 6317 5
imp 6318 89
all 6319
imp 6320 89
imp 6321 131
imp 6316 6322
imp 118 2112
imp 5544 6324
all 6325
* 5 51
spec 135 5 1022
spec 6326 6327 6328
spec 6323 59 6329
= 5 6327
spec 3656 6327 3657
= 1 1246
spec 53 5 1022
refl 6327
law 6335
subst 6333 6327 5 6334 6336
mp 6331 6332 6337
mp 6311 6330 6338
= 6317 158
imp 6340 89
all 6341
imp 6342 89
imp 245 6343
imp 1982 6344
= 138 137
imp 6346 89
all 6347
imp 6348 89
= 157 531
imp 6350 89
all 6351
imp 6352 89
imp 118 6353
imp 6349 6354
all 6355
= 2592 158
imp 6357 89
all 6358
imp 6359 89
imp 118 6360
imp 3067 6361
all 6362
all 6363
spec 167 5 1022
spec 6364 5 6365
spec 6356 51 6366
spec 6345 1 6367
mp 1978 6368 2004
mp 245 6369 1022
mp 6307 6339 6370
intro 6371
gen 6372
gen 6373
mp 252 6302 6374
intro 6375
imp 127 89
= 231 230
= 123 137
imp 6379 89
all 6380
imp 6381 89
= 230 1702
imp 6383 2178
imp 6382 6384
= 1702 231
imp 6386 669
imp 5544 6387
all 6388
spec 236 5 1022
spec 6389 17 6390
spec 6385 1 6391
imp 2112 89
imp 6393 2085
spec 216 17 1022
spec 6394 5 6395
mp 6377 6396 1022
mp 739 6392 6397
* 122 6
= 1 6399
refl 230
law 6401
subst 6400 230 231 1022 6402
mp 6378 6398 6403
subst 417 5 17 6404 1668
mp 37 1022 6405
intro 6406
= 1702 230
= 122 17
imp 6408 6409
imp 142 6410
* 137 203
= 6412 231
imp 6413 2821
imp 5165 6414
all 6415
spec 236 17 1022
spec 6416 5 6417
spec 6411 1 6418
mp 127 6419 1022
mp 232 6420 1022
mp 37 1022 6421
intro 6422
mp 6377 6407 6423
intro 6424
dne 6425
intro 6426
gen 6427
gen 6428
gen 6429
mp 240 6376 6430
intro 6431
* 1 6
= 6433 0
= 137 138
+ 137 0
= 1 6436
refl 2531
law 6438
subst 6437 2531 122 2533 6439
subst 6435 0 1 3754 6440
subst 5259 123 17 1022 6441
intro 6442
= 6020 0
+ 1664 1
= 6445 0
imp 6446 201
spec 228 64 1022
spec 6447 1 6448
+ 1664 5
= 6450 1
* 5 178
= 1 6452
mulS 1 5
law 6454
refl 6433
law 6456
subst 6453 6433 6020 6455 6457
subst 6451 6433 0 1022 6458
mp 6444 6449 6459
mp 201 6443 6460
intro 6461
+ 6399 6433
+ 6399 0
= 6463 6464
+ 1 6452
= 6466 5646
= 6452 0
imp 6467 6468
* 17 355
+ 1 6470
= 6471 13
= 6470 5
imp 6472 6473
all 6474
spec 46 6433 1022
spec 6475 0 6476
spec 6469 6399 6477
* 137 178
+ 6479 6452
= 6480 1
* 123 6
* 5012 178
= 6483 1
* 17 6
* 122 178
= 6486 1
+ 6479 0
= 1 6488
add0 6399
law 6490
refl 6464
law 6492
subst 6489 6464 6399 6491 6493
= 1 6479
refl 6399
law 6496
subst 6495 6399 6485 1022 6497
subst 6487 6399 6464 6494 6498
* 1 178
= 6483 6500
refl 6482
law 6502
subst 6501 123 17 1022 6503
subst 6484 6485 6464 6499 6504
+ 1434 122
+ 64 6506
+ 1 6507
= 1 6483
* 4664 5592
+ 5 137
+ 51 17
* 6511 6512
= 6513 1
+ 1 64
+ 6515 6506
+ 5 1664
+ 6517 1
+ 5 6445
= 6518 6519
spec 23 1 1022
spec 22 64 6521
spec 6520 6506 6522
* 1 5592
* 122 5592
+ 6524 6525
* 5 6512
* 137 6512
+ 6527 6528
= 6529 1
+ 6515 6525
+ 6517 6528
= 6532 6518
= 6528 1
+ 122 1434
spec 4247 1434 4248
+ 6312 158
+ 1278 156
= 6538 1
+ 122 158
+ 137 156
= 6541 138
refl 6540
law 6543
subst 6542 158 1434 1751 6544
+ 1 156
= 6538 6546
spec 53 122 1022
refl 6537
law 6549
subst 6547 6312 122 6548 6550
subst 6539 6540 6535 6545 6551
* 137 241
+ 1278 533
= 6553 6554
* 283 8
+ 498 500
= 6556 6557
all 6558
spec 74 122 1022
spec 6559 51 6560
spec 6555 5 6561
subst 6534 6537 6535 6552 6562
subst 6534 6535 6506 6536 6563
refl 6531
law 6565
subst 6533 6525 6506 6564 6566
+ 1 6528
= 6529 6568
= 6527 1
+ 52 64
+ 6327 1664
+ 1 1664
= 6572 6573
spec 53 1 1022
refl 6571
law 6576
subst 6574 52 1 6575 6577
* 5 241
+ 6327 59
= 6579 6580
spec 74 1 1022
spec 73 51 6582
spec 6581 5 6583
subst 6570 6571 6515 6578 6584
refl 6526
law 6586
subst 6569 6524 6515 6585 6587
subst 6530 6531 6516 6567 6588
* 6511 1
+ 59 533
= 6590 6591
spec 80 1 1022
spec 79 122 6593
spec 6592 5592 6594
subst 6514 6526 6516 6589 6595
subst 6514 6516 6508 6523 6596
* 4664 6
* 6511 178
= 6599 6590
refl 6598
law 6601
subst 6600 6 5592 5610 6602
spec 4247 1 4248
subst 6501 123 4664 6604 6503
subst 6484 6598 6510 6603 6605
subst 6484 6510 6508 6597 6606
subst 6509 6482 6508 6607 6503
+ 6506 6515
+ 796 137
+ 6610 6517
= 6611 1
+ 64 122
+ 1 6613
+ 1434 6614
+ 1664 137
+ 5 6616
+ 796 6617
= 6618 1
+ 1434 6613
+ 1 6620
+ 796 6616
+ 5 6622
= 6623 8
+ 796 6445
+ 796 1
+ 1664 6626
= 6625 6627
+ 1392 8
+ 1392 1
+ 5 6630
= 6629 6631
all 6632
spec 34 1434 1022
spec 6633 64 6634
spec 6628 122 6635
refl 6621
law 6637
subst 6624 6620 6507 6636 6638
+ 796 8
+ 5 6626
= 6640 6641
spec 6633 1 6634
spec 6642 6613 6643
subst 6619 6621 6508 6639 6644
+ 122 6515
+ 1434 6646
+ 137 6517
+ 796 6648
= 6649 6626
= 6648 1
+ 122 64
+ 1 6652
+ 137 1664
+ 5 6654
= 6655 8
spec 4247 64 4248
refl 6653
law 6658
subst 6656 6652 6613 6657 6659
+ 137 8
+ 5 138
= 6661 6662
+ 283 8
+ 5 3063
= 6664 6665
all 6666
spec 34 122 1022
spec 6667 1 6668
spec 6663 64 6669
subst 6651 6653 6614 6660 6670
refl 6647
law 6672
subst 6650 6646 6614 6671 6673
+ 6610 1
+ 796 138
= 6675 6676
+ 1392 5
+ 6678 1
= 6679 6629
all 6680
spec 23 1434 1022
spec 6681 122 6682
spec 6677 6515 6683
subst 6612 6647 6615 6674 6684
subst 6612 6615 6508 6645 6685
+ 6506 6433
+ 6610 6452
= 6688 6675
= 6452 1
= 6452 59
subst 6691 6 5592 5610 6457
subst 6690 6524 6515 6585 6692
refl 6687
law 6694
subst 6689 6433 6515 6693 6695
= 6480 6466
= 6479 1
= 6479 533
subst 6699 6 5592 5610 6497
subst 6698 6525 6506 6564 6700
refl 6463
law 6702
subst 6697 6399 6506 6701 6703
subst 6481 6687 6609 6696 6704
subst 6481 6609 6508 6686 6705
subst 6481 6508 6482 6608 6706
subst 6481 6482 6464 6505 6707
mp 6465 6478 6708
mp 6434 6462 6709
mp 6409 1022 6710
intro 6711
gen 6712
mp 126 1022 6713
intro 6714
dne 6715
intro 6716
intro 6717
gen 6718
gen 6719
gen 6720
mp 237 6432 6721
intro 6722
+ 5 203
= 6724 0
= 203 0
imp 6725 6726
imp 227 6727
all 6728
= 5646 0
imp 6730 3732
ind 227
mp 6731 6732 3748
= 9 0
nz 8
law 6735
s 18
= 6737 1
+ 17 6
= 1 6739
addS 5 1
law 6741
refl 6724
law 6743
subst 6740 6724 9 6742 6744
subst 6738 6724 0 1022 6745
mp 6734 6736 6746
intro 6747
dne 6748
intro 6749
intro 6750
gen 6751
mp 6729 6733 6752
gen 6753
mp 229 6723 6754
intro 6755
= 179 17
imp 6757 89
all 6758
imp 6759 89
spec 191 5 1022
spec 5629 1 5630
spec 2124 5 6762
imp 671 2122
imp 131 6764
spec 220 5 1022
spec 6765 1 6766
mp 118 6767 1022
mp 197 6768 1022
mp 196 6763 6769
mp 214 6770 1022
mp 6760 6761 6771
intro 6772
dne 6773
intro 6774
intro 6775
gen 6776
gen 6777
mp 225 6756 6778
intro 6779
mp 202 6079 1022
= 628 122
imp 6782 89
all 6783
imp 6784 89
spec 6783 1 1022
+ 627 5
= 6787 1
= 1 143
refl 145
law 6790
subst 6789 145 17 1022 6791
subst 393 17 145 6792 3790
= 6787 138
+ 51 4664
+ 122 203
+ 137 6
= 1 6797
= 6797 1
+ 122 241
+ 137 5592
= 6801 1
+ 51 123
+ 51 5012
= 6804 241
refl 6803
law 6806
subst 6805 123 4664 6604 6807
+ 137 241
+ 51 138
= 6809 6810
spec 6667 51 6668
spec 6811 1 6812
subst 6802 6803 6795 6808 6813
= 6797 138
refl 6796
law 6816
subst 6815 203 241 5658 6817
subst 6799 6800 6795 6814 6818
subst 6798 6796 6795 6819 6817
+ 51 122
+ 6821 1
+ 51 137
+ 6823 5
= 6824 1
+ 6823 1
= 6826 6810
+ 5592 1
+ 51 8
= 6828 6829
all 6830
spec 23 51 1022
spec 6831 122 6832
spec 6827 1 6833
subst 6825 6803 6795 6808 6834
= 6787 13
= 627 1
spec 4247 51 4248
= 1 5571
= 5571 1
s 2531
s 6436
= 6842 203
refl 6841
law 6844
subst 6843 2531 122 2533 6845
addS 122 0
law 6847
subst 6840 6841 355 6846 6848
refl 5558
law 6850
subst 6839 5558 355 6849 6851
subst 6837 5558 6821 6838 6852
refl 649
law 6854
subst 6836 355 6821 6853 6855
subst 6788 6822 6795 6835 6856
subst 6788 6795 6796 6820 6857
subst 6794 203 5 5761 6858
subst 6788 145 17 6793 6859
mp 2115 6786 6860
intro 6861
mp 6785 1022 6862
intro 6863
gen 6864
mp 206 6781 6865
intro 6866
dne 6867
mp 2118 1022 6868
intro 6869
= 122 123
= 1 2531
add0 17
law 6873
refl 5598
law 6875
subst 6872 5598 17 6874 6876
subst 6871 0 1 3754 6877
subst 2795 25 5 1022 6878
mp 37 1022 6879
intro 6880
dne 6881
mp 2118 1022 6882
intro 6883
mp 202 6870 6884
intro 6885
dne 6886
mp 2118 1022 6887
intro 6888
gen 6889
mp 117 1022 6890
intro 6891
dne 6892
intro 6893
intro 6894
gen 6895
gen 6896
mp 221 6780 6897
intro 6898
imp 196 89
= 8 178
imp 6901 89
all 6902
imp 6903 89
imp 6900 6904
all 6905
imp 216 6906
all 6907
imp 112 89
imp 6909 335
all 6910
ind 216
mp 112 1022 3685
intro 6913
dne 6914
intro 6915
gen 6916
mp 6911 6912 6917
= 8 627
imp 6919 89
all 6920
imp 6921 89
spec 185 1 1022
spec 184 17 6923
spec 6394 1 1022
imp 2112 3046
spec 185 17 1022
spec 6926 1 6927
mp 131 6928 1022
subst 3018 203 5 5761 6929
mp 2118 1022 6930
intro 6931
mp 3646 6925 6932
mp 3650 6924 6933
subst 6922 203 5 5761 6934
mp 2013 1022 6935
intro 6936
gen 6937
mp 206 6781 6938
intro 6939
dne 6940
mp 6904 1022 6941
intro 6942
= 8 355
imp 6944 89
all 6945
imp 6946 89
spec 112 6 1022
subst 6947 0 1 3754 6948
mp 6904 1022 6949
intro 6950
mp 202 6943 6951
intro 6952
dne 6953
intro 6954
gen 6955
intro 6956
gen 6957
mp 6908 6918 6958
mp 217 6899 6959
intro 6960
imp 6726 89
= 6 203
imp 6963 89
all 6964
imp 6965 89
imp 6962 6966
imp 208 6967
all 6968
imp 3732 89
= 0 203
imp 6971 89
all 6972
imp 6973 89
imp 6970 6974
ind 208
mp 3732 1022 2150
intro 6977
dne 6978
intro 6979
mp 6975 6976 6980
= 203 203
spec 6964 1 1022
refl 203
law 6984
mp 6982 6983 6985
intro 6986
intro 6987
intro 6988
gen 6989
mp 6969 6981 6990
mp 209 6961 6991
intro 6992
mp 196 6763 1022
spec 120 1 1022
spec 119 5 6995
subst 417 5 1 1022 1668
mp 2060 6996 6997
mp 214 6994 6998
mp 6760 6761 6999
intro 7000
intro 7001
gen 7002
gen 7003
mp 200 6993 7004
intro 7005
nz 1
law 7007
= 6724 4164
+ 1 6
= 7010 5646
= 6 0
imp 7011 7012
+ 1 178
= 7014 13
= 178 5
imp 7015 7016
all 7017
spec 46 203 1022
spec 7018 0 7019
spec 7013 5 7020
= 6739 1
+ 178 5
= 7023 1
= 1 5598
refl 4164
law 7026
subst 7025 4164 5 4166 7027
subst 7024 5 4164 7028 1022
+ 51 13
= 1 7023
+ 6512 5
= 7032 1
+ 51 18
= 7034 241
refl 6829
law 7036
subst 7035 8 13 5110 7037
+ 6512 1
+ 51 25
= 7039 7040
spec 6831 5 6832
spec 7041 1 7042
subst 7033 6829 7030 7038 7043
= 7023 13
refl 7
law 7046
subst 7045 6 5592 5610 7047
subst 7024 6828 7030 7044 7048
subst 7031 7 7030 7049 7047
+ 5 241
+ 17 5592
= 7052 1
+ 17 241
= 7054 7040
+ 122 8
+ 5 123
= 7056 7057
all 7058
spec 34 5 1022
spec 7059 51 7060
spec 7055 1 7061
subst 7053 6829 7030 7038 7062
= 6739 25
subst 7064 203 241 5658 6744
subst 7022 7051 7030 7063 7065
subst 7022 7030 7 7050 7066
subst 7022 7 4164 7029 7067
mp 7009 7021 7068
mp 6726 7008 7069
mp 89 1022 7070
intro 7071
gen 7072
mp 189 1022 7073
intro 7074
dne 7075
intro 7076
gen 7077
mp 192 7006 7078
intro 7079
spec 3083 1 1022
+ 355 5
= 7082 203
= 1 145
refl 25
law 7085
subst 7084 25 5 1022 7086
subst 417 5 25 7087 1668
= 7082 1
+ 51 42
s 25
s 145
= 1 7092
= 7092 1
+ 42 51
+ 4629 51
= 7096 1
+ 1 6512
= 7051 6829
spec 34 1 1022
spec 33 51 7100
spec 7099 17 7101
+ 1 5530
+ 5 5558
= 7104 8
spec 4665 51 4666
refl 7103
law 7107
subst 7105 5530 6512 7106 7108
+ 4629 1
= 7110 7057
spec 22 17 6521
spec 7111 51 7112
subst 7097 7103 7098 7109 7113
subst 7097 7098 7090 7102 7114
s 42
= 1 7096
+ 42 0
s 7118
+ 4629 0
s 7120
= 7121 203
add0 42
law 7123
refl 7119
law 7125
subst 7122 7118 42 7124 7126
addS 42 0
law 7128
subst 7097 7119 7116 7127 7129
refl 7095
law 7131
subst 7117 7095 7116 7130 7132
= 7092 203
refl 7091
law 7135
subst 7134 25 42 4667 7136
subst 7094 7116 7095 7133 7137
subst 7094 7095 7090 7115 7138
subst 7093 7091 7090 7139 7136
+ 6821 5
= 7141 1
+ 51 145
= 7143 241
refl 7040
law 7145
subst 7144 25 42 4667 7146
= 6822 6803
spec 6831 17 6832
spec 7148 1 7149
subst 7142 7040 7090 7147 7150
= 7082 13
= 355 1
= 1 5558
= 5558 1
= 6841 203
refl 5599
law 7157
subst 7156 5598 17 6874 7158
addS 17 0
law 7160
subst 7155 5599 178 7159 7161
refl 5530
law 7163
subst 7154 5530 178 7162 7164
subst 7153 5530 6512 7106 7165
refl 179
law 7167
subst 7152 178 6512 7166 7168
subst 7089 7039 7090 7151 7169
subst 7089 7090 7091 7140 7170
subst 7083 25 5 7088 7171
mp 180 7081 7172
intro 7173
mp 3085 1022 7174
intro 7175
gen 7176
mp 117 1022 7177
intro 7178
dne 7179
intro 7180
gen 7181
gen 7182
mp 186 7080 7183
intro 7184
spec 140 1 1022
+ 123 5
= 7187 18
= 5145 123
= 5012 122
imp 7189 7190
+ 283 17
+ 7192 1
= 7193 8
= 7192 5
imp 7194 7195
all 7196
spec 40 123 1022
spec 7197 17 7198
spec 7191 5 7199
+ 5012 17
= 7201 1
+ 1 4629
+ 143 5
= 1 7204
= 7204 1
+ 4931 5
= 7207 1
+ 5 4664
spec 7059 1 7060
spec 32 122 7210
+ 17 5012
= 7212 25
refl 7057
law 7214
subst 7213 123 4664 6604 7215
+ 4931 1
+ 17 138
= 7217 7218
= 169 7056
all 7220
spec 23 5 1022
spec 7221 122 7222
spec 7219 1 7223
subst 7208 7057 7209 7216 7224
subst 7208 7209 7203 7211 7225
= 7204 13
refl 169
law 7228
subst 7227 145 4629 4956 7229
subst 7206 7110 7203 7226 7230
subst 7205 169 7203 7231 7229
+ 4664 5
+ 6511 17
= 7234 1
+ 1 145
+ 5 143
= 7237 8
refl 7236
law 7239
subst 7238 145 4629 4956 7240
+ 6511 1
= 7242 6662
spec 22 122 6521
spec 7243 5 7244
subst 7235 7236 7203 7241 7245
= 7201 42
refl 7187
law 7248
subst 7247 123 4664 6604 7249
subst 7202 7233 7203 7246 7250
subst 7202 7203 169 7232 7251
subst 7202 169 18 1022 7252
mp 7188 7200 7253
mp 124 7186 7254
intro 7255
mp 142 1022 7256
intro 7257
gen 7258
mp 172 1022 7259
intro 7260
dne 7261
intro 7262
gen 7263
gen 7264
gen 7265
mp 177 7185 7266
intro 7267
+ 1706 1
= 7269 156
imp 7270 89
all 7271
imp 7272 89
* 777 137
+ 7274 1
= 7275 1706
imp 7276 89
all 7277
imp 7278 89
+ 1434 533
+ 1706 7280
= 7281 156
spec 7277 7280 1022
+ 796 64
+ 7274 7284
= 7285 1334
+ 777 17
= 1 7287
refl 5156
law 7289
subst 7288 5156 137 1022 7290
subst 2604 137 5156 7291 3214
* 7287 5
+ 796 7293
+ 7274 7294
* 7287 1
= 7295 7296
= 1 5012
refl 123
law 7299
subst 7298 123 17 1022 7300
subst 393 17 123 7301 3790
= 7295 1
+ 1434 1392
+ 1722 7304
+ 64 7305
* 5156 123
* 7287 5012
= 1 7308
= 7308 1
+ 5 283
* 7311 4664
+ 17 777
* 7313 6511
= 7314 1
+ 64 1434
+ 1722 1392
+ 7316 7317
+ 1664 796
+ 4379 1402
+ 7319 7320
= 7321 1
+ 1434 7317
+ 64 7323
+ 796 7320
+ 1664 7325
= 7326 6445
+ 4379 1
+ 796 7328
+ 4379 6626
= 7329 7330
spec 6633 1722 6634
spec 7331 1392 7332
refl 7324
law 7334
subst 7327 7323 7305 7333 7335
+ 7319 1
= 7337 6627
+ 801 5
+ 7339 1
+ 801 8
= 7340 7341
all 7342
spec 23 64 1022
spec 7343 1434 7344
spec 7338 7317 7345
subst 7322 7324 7306 7336 7346
* 5 4664
* 283 4664
+ 7348 7349
* 17 6511
* 777 6511
+ 7351 7352
= 7353 1
+ 7316 7349
+ 7319 7352
= 7356 7337
= 7352 1
+ 500 1706
+ 1561 7274
= 7360 1
+ 1722 1706
+ 4379 7274
= 7363 7328
= 2216 4265
spec 66 283 1022
spec 7365 122 7366
refl 7362
law 7368
subst 7364 1706 1392 7367 7369
+ 1 7274
= 7360 7371
spec 7365 1 7366
refl 7359
law 7374
subst 7372 500 1722 7373 7375
subst 7361 7362 7317 7370 7376
* 777 8
+ 1561 2216
= 7378 7379
spec 5437 1 5438
spec 7380 122 7381
subst 7358 7359 7317 7377 7382
refl 7355
law 7384
subst 7357 7349 7317 7383 7385
+ 1 7352
= 7353 7387
= 7351 1
+ 59 1434
+ 69 796
+ 1 796
= 7391 7392
= 70 1330
spec 66 5 1022
spec 7394 1 7395
refl 7390
law 7397
subst 7393 59 64 7396 7398
* 122 8
+ 158 320
= 7400 7401
all 7402
spec 74 5 1022
spec 7403 1 7404
spec 72 122 7405
subst 7389 7390 7316 7399 7406
refl 7350
law 7408
subst 7388 7348 7316 7407 7409
subst 7354 7355 7318 7386 7410
* 7313 1
+ 70 2216
= 7412 7413
* 145 1
+ 320 59
= 7415 7416
all 7417
spec 80 5 1022
spec 7418 283 7419
spec 7414 4664 7420
subst 7315 7350 7318 7411 7421
subst 7315 7318 7306 7347 7422
* 7311 123
* 7313 5012
= 7425 7412
refl 7424
law 7427
subst 7426 123 4664 6604 7428
* 1 5012
= 7308 7430
spec 4736 5 4737
refl 7307
law 7433
subst 7431 5156 7311 7432 7434
subst 7310 7424 7312 7429 7435
subst 7310 7312 7306 7423 7436
subst 7309 7307 7306 7437 7434
+ 1722 1434
+ 64 7439
+ 1392 7440
+ 4379 796
+ 1664 7442
+ 1402 7443
= 7444 1
+ 1392 7439
+ 64 7446
+ 1402 7442
+ 1664 7448
= 7449 6445
= 7448 1
+ 1392 1434
+ 1722 7452
+ 1402 796
+ 4379 7454
= 7455 7328
+ 1402 1
+ 1 1402
= 7457 7458
spec 15 1392 1022
spec 7459 1434 7460
refl 7453
law 7462
subst 7456 7452 7304 7461 7463
+ 1402 7328
+ 4379 7457
= 7465 7466
+ 1511 8
+ 1511 1
+ 5 7469
= 7468 7470
all 7471
spec 34 1392 1022
spec 7472 1722 7473
spec 7467 1434 7474
subst 7451 7453 7305 7464 7475
refl 7447
law 7477
subst 7450 7446 7305 7476 7478
+ 1402 6445
+ 1664 7457
= 7480 7481
spec 7472 64 7473
spec 7482 7439 7483
subst 7445 7447 7306 7479 7484
* 5156 1
+ 1434 7486
+ 1392 7487
+ 1402 7294
= 7489 7457
= 7294 1
+ 64 1722
+ 1434 7492
+ 1664 4379
+ 796 7494
= 7495 1
+ 1434 1722
+ 64 7497
+ 796 4379
+ 1664 7499
= 7500 6445
= 6626 7392
spec 15 1434 1022
spec 7502 1722 7503
refl 7498
law 7505
subst 7501 7497 7439 7504 7506
spec 6628 1722 6635
subst 7496 7498 7440 7507 7508
= 7294 6626
= 7293 1
* 7311 1
* 7313 5
= 7513 1
+ 59 500
+ 69 1561
= 7516 1
+ 64 500
+ 1664 1561
= 7519 6445
refl 7518
law 7521
subst 7520 500 1722 7373 7522
= 7516 5406
refl 7515
law 7525
subst 7524 59 64 7396 7526
subst 7517 7518 7492 7523 7527
spec 7414 1 7420
subst 7514 7515 7492 7528 7529
= 7293 64
refl 7486
law 7532
subst 7531 5156 7311 7432 7533
subst 7511 7512 7492 7530 7534
refl 7487
law 7536
subst 7510 7486 7492 7535 7537
subst 7491 7493 7440 7509 7538
refl 7488
law 7540
subst 7490 7487 7440 7539 7541
+ 1 7294
= 7295 7543
+ 1706 7487
refl 7545
law 7546
subst 7544 1706 1392 7367 7547
subst 7303 7488 7441 7542 7548
subst 7303 7441 7306 7485 7549
subst 7303 7306 7307 7438 7550
subst 7297 123 17 7302 7551
subst 7286 5156 137 7292 7552
mp 7282 7283 7553
intro 7554
mp 7279 1022 7555
intro 7556
gen 7557
mp 126 1022 7558
intro 7559
dne 7560
mp 7273 1022 7561
intro 7562
gen 7563
mp 141 1022 7564
intro 7565
dne 7566
intro 7567
intro 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 168 7268 7573
intro 7574
+ 283 122
+ 7576 1
= 7577 143
imp 7578 89
all 7579
imp 7580 89
+ 777 137
+ 7582 1
= 7583 7576
imp 7584 89
all 7585
imp 7586 89
+ 7576 8
= 7588 143
spec 7585 8 1022
+ 7582 18
= 7591 4664
+ 7287 1
= 7591 7593
= 7591 1
+ 122 283
+ 5 7596
+ 1 7597
+ 5156 123
+ 7287 5012
= 1 7600
= 7600 1
+ 7311 4664
+ 7313 6511
= 7604 1
+ 1 7596
+ 5 7606
spec 32 7596 7210
+ 283 4664
+ 5 7609
+ 777 6511
+ 17 7611
= 7612 25
= 7611 1
+ 1 7576
+ 5 7582
= 7616 8
spec 4736 122 4737
refl 7615
law 7619
subst 7617 7576 7596 7618 7620
+ 924 8
+ 5 4865
= 7622 7623
all 7624
spec 34 283 1022
spec 7625 1 7626
spec 4620 122 7627
subst 7614 7615 7606 7621 7628
refl 7610
law 7630
subst 7613 7609 7606 7629 7631
+ 7313 1
+ 17 3068
= 7633 7634
spec 7221 283 7222
spec 7635 4664 7636
subst 7605 7610 7607 7632 7637
subst 7605 7607 7598 7608 7638
+ 7311 123
+ 7313 5012
= 7641 7633
refl 7640
law 7643
subst 7642 123 4664 6604 7644
+ 1 5012
= 7600 7646
refl 7599
law 7648
subst 7647 5156 7311 7432 7649
subst 7602 7640 7603 7645 7650
subst 7602 7603 7598 7639 7651
subst 7601 7599 7598 7652 7649
+ 7596 13
+ 137 777
+ 7655 5088
= 7656 1
+ 1 7311
+ 122 7658
+ 5 7313
+ 137 7660
= 7661 1
+ 122 7311
+ 1 7663
+ 137 7313
+ 5 7665
= 7666 8
+ 137 25
= 7668 7218
spec 6667 5 6668
spec 7669 283 7670
refl 7664
law 7672
subst 7667 7663 7597 7671 7673
spec 6663 7311 6669
subst 7662 7664 7598 7674 7675
+ 283 13
+ 122 7677
+ 777 5088
+ 137 7679
= 7680 138
= 7679 1
+ 1 5156
+ 5 7287
= 7684 8
refl 7683
law 7686
subst 7685 5156 7311 7432 7687
spec 4620 5 7627
subst 7682 7683 7658 7688 7689
refl 7678
law 7691
subst 7681 7677 7658 7690 7692
+ 7655 1
+ 137 3068
= 7694 7695
= 5157 6664
all 7697
spec 23 122 1022
spec 7698 283 7699
spec 7696 13 7700
subst 7657 7678 7659 7693 7701
subst 7657 7659 7598 7676 7702
+ 7596 8
+ 7655 18
= 7705 7694
refl 7704
law 7707
subst 7706 8 13 5110 7708
+ 1 18
= 7591 7710
refl 7588
law 7712
subst 7711 7576 7596 7618 7713
subst 7595 7704 7654 7709 7714
subst 7595 7654 7598 7703 7715
subst 7595 7598 7599 7653 7716
subst 7594 123 17 7302 7717
subst 7592 5156 137 7292 7718
mp 7589 7590 7719
intro 7720
mp 7587 1022 7721
intro 7722
gen 7723
mp 126 1022 7724
intro 7725
dne 7726
mp 7581 1022 7727
intro 7728
gen 7729
mp 141 1022 7730
intro 7731
dne 7732
intro 7733
intro 7734
gen 7735
gen 7736
gen 7737
gen 7738
mp 155 7575 7739
intro 7740
= 6661 17
spec 3065 8 1022
+ 283 18
= 7744 1
= 7744 13
= 1 7192
refl 5012
law 7748
subst 7747 5012 122 1022 7749
refl 122
law 7751
subst 2441 122 5012 7750 7752
+ 1 6511
+ 7192 5
= 1 7755
= 7755 1
+ 17 283
+ 7758 5
= 7759 1
+ 5 3200
spec 32 137 7210
+ 17 5156
= 7763 25
spec 4371 1 4372
refl 6662
law 7766
subst 7764 138 3200 7765 7767
+ 7758 1
+ 17 3063
= 7769 7770
spec 7221 137 7222
spec 7771 1 7772
subst 7760 6662 7761 7768 7773
subst 7760 7761 7754 7762 7774
= 7755 13
spec 4371 5 4372
refl 5145
law 7778
subst 7776 5012 6511 7777 7779
subst 7757 7242 7754 7775 7780
subst 7756 5145 7754 7781 7779
+ 137 13
+ 283 5088
= 7784 1
+ 5 7192
= 7786 8
refl 7646
law 7788
subst 7787 5012 6511 7777 7789
spec 4621 1 4622
spec 6666 5 7791
subst 7785 7646 7754 7790 7792
= 7744 3063
refl 6661
law 7795
subst 7794 8 13 5110 7796
subst 7745 7783 7754 7793 7797
subst 7745 7754 5145 7782 7798
subst 7746 5012 122 7753 7799
subst 7745 123 17 7302 7800
mp 7742 7743 7801
intro 7802
mp 3067 1022 7803
intro 7804
gen 7805
mp 126 1022 7806
intro 7807
dne 7808
mp 5544 1022 7809
intro 7810
gen 7811
mp 126 1022 7812
intro 7813
dne 7814
intro 7815
intro 7816
gen 7817
gen 7818
gen 7819
mp 136 7741 7820
intro 7821
= 4164 1
spec 116 0 1022
= 5598 1
subst 7825 5 1 1022 4166
mp 7823 7824 7826
intro 7827
intro 7828
gen 7829
gen 7830
mp 121 7822 7831
intro 7832
spec 110 1 1022
mp 3 7834 2742
intro 7835
gen 7836
mp 113 7833 7837
intro 7838
= 5646 1
spec 105 0 1022
mp 7840 7841 5650
intro 7842
gen 7843
mp 108 7839 7844
intro 7845
* 1 0
= 7847 0
spec 100 0 1022
mul0 1
law 7850
mp 7848 7849 7851
intro 7852
gen 7853
mp 103 7846 7854
intro 7855
spec 95 1 1022
spec 56 1 1022
mp 56 7857 7858
intro 7859
gen 7860
mp 98 7856 7861
intro 7862
spec 90 51 1022
mp 53 7864 6575
intro 7865
gen 7866
mp 93 7863 7867
intro 7868
* 69 203
* 17 231
= 7870 7871
imp 84 7872
all 7873
* 59 0
* 5 7847
= 7875 7876
ind 84
* 69 0
= 7879 1
= 2520 70
= 1 3734
refl 7847
law 7883
subst 7882 7847 0 7851 7884
refl 3734
law 7886
subst 7881 0 7847 7885 7887
= 1 2520
mul0 5
law 7890
subst 7889 3734 0 7891 7887
subst 2141 3734 7876 7888 7892
mul0 59
law 7894
subst 7880 0 7876 7893 7895
mp 7877 7878 7896
* 596 6
= 7898 1
+ 82 69
* 596 5
+ 7901 596
= 7902 1
+ 83 69
* 122 69
+ 7905 596
= 7906 1
+ 59 5
* 17 7908
+ 69 17
* 122 7910
= 7911 320
= 1 6485
mulS 5 1
law 7914
refl 231
law 7916
subst 7913 231 7908 7915 7917
refl 7909
law 7919
subst 7912 7908 231 7918 7920
= 1 7911
* 122 378
+ 7905 320
= 7923 7924
* 137 8
+ 531 533
= 7926 7927
all 7928
spec 74 17 1022
spec 7929 59 7930
spec 7925 5 7931
subst 7922 7909 7904 7932 7920
subst 7907 7909 7871 7921 7933
+ 1 596
= 7902 7935
refl 7900
law 7937
subst 7936 82 83 1022 7938
subst 7903 7904 7871 7934 7939
mulS 69 1
law 7941
subst 7899 7900 7871 7940 7942
intro 7943
gen 7944
mp 7874 7897 7945
gen 7946
gen 7947
mp 87 7869 7948
intro 7949
* 5120 5
= 7951 1
* 1 18
* 5 5120
= 7954 1
+ 1330 64
+ 1434 1664
= 7957 1
+ 70 64
+ 158 1664
= 7960 2480
spec 66 1 1022
spec 65 5 7962
refl 7959
law 7964
subst 7961 64 59 7963 7965
= 7957 6573
spec 65 17 7962
refl 7956
law 7969
subst 7967 1330 70 7968 7970
subst 7958 7959 77 7966 7971
* 5 123
+ 1434 59
= 7973 7974
spec 73 17 6582
spec 7975 5 7976
subst 7955 7956 77 7972 7977
* 5120 1
* 1 5120
= 7979 7980
spec 66 18 1022
spec 7981 1 7982
subst 7952 7953 77 7978 7983
gen 7984
gen 7985
gen 7986
mp 81 7950 7987
intro 7988
* 17 6724
+ 69 230
= 7990 7991
imp 72 7992
all 7993
* 5 5646
+ 59 3734
= 7995 7996
ind 72
* 17 4164
= 7999 1
= 69 1
+ 59 0
+ 69 0
= 8003 378
refl 8002
law 8005
subst 8004 0 3734 7892 8006
= 1 8003
add0 59
law 8009
subst 8008 8002 59 8010 8006
subst 8001 8002 7996 8007 8011
= 7999 70
refl 7995
law 8014
subst 8013 5646 1 5650 8015
subst 8000 59 7996 8012 8016
mp 7997 7998 8017
* 122 6739
= 8019 1
* 17 9
* 122 6737
= 8022 1
+ 68 17
* 122 18
+ 8025 122
= 8026 1
+ 71 17
+ 596 158
+ 8029 122
= 8030 1
+ 70 17
+ 69 8032
+ 158 122
+ 596 8034
= 8035 597
mulS 17 1
law 8037
subst 6400 230 8032 8038 6402
refl 8033
law 8040
subst 8036 8032 230 8039 8041
+ 8029 1
+ 596 2480
= 8043 8044
+ 2802 1
+ 654 8
= 8046 8047
all 8048
spec 23 69 1022
spec 8049 70 8050
spec 8045 17 8051
subst 8031 8033 7991 8042 8052
= 8026 4664
refl 8024
law 8055
subst 8054 68 71 1022 8056
subst 8027 8028 7991 8053 8057
mulS 17 8
law 8059
subst 8023 8024 7991 8058 8060
= 8019 320
refl 7990
law 8063
subst 8062 6724 9 6742 8064
subst 8020 8021 7991 8061 8065
intro 8066
gen 8067
mp 7994 8018 8068
gen 8069
gen 8070
mp 75 7989 8071
intro 8072
* 203 5
= 231 8074
imp 65 8075
all 8076
= 7847 48
ind 65
= 3734 1
subst 6230 48 0 6229 6232
subst 8080 0 48 8081 7851
mp 8078 8079 8082
= 6485 1
= 7910 1
+ 64 5
* 6 17
= 1 8087
spec 62 1 1022
spec 61 5 8089
refl 8074
law 8091
subst 8088 8074 8086 8090 8092
= 7910 42
refl 7908
law 8095
subst 8094 59 64 1022 8096
subst 8085 8086 8074 8093 8097
subst 8084 7908 8074 8098 7915
intro 8099
gen 8100
mp 8077 8083 8101
gen 8102
mp 67 8073 8103
intro 8104
* 6 203
+ 231 203
= 8106 8107
imp 61 8108
all 8109
+ 7847 0
= 5895 8111
ind 61
= 5899 1
+ 3734 0
= 1 8115
add0 7847
law 8117
refl 8111
law 8119
subst 8116 8111 7847 8118 8120
subst 2141 7847 8111 8121 7885
subst 8114 0 8111 8122 5903
mp 8112 8113 8123
* 178 6
= 8125 1
+ 3098 178
= 8127 1
+ 60 6
+ 69 5
+ 8130 178
= 8131 1
+ 60 5
s 8133
+ 8130 17
s 8135
= 8136 1
+ 7908 1
s 8138
+ 7910 5
s 8140
= 8141 1
+ 7908 203
+ 7910 6
= 8144 7010
refl 8143
law 8146
subst 8145 7908 231 7918 8147
= 1 8144
addS 7908 1
law 8150
subst 8149 8143 8139 8151 8147
subst 8142 8143 8107 8148 8152
= 8136 203
+ 8130 1
+ 378 5
= 8155 8156
+ 2733 1
+ 597 5
= 8158 8159
all 8160
spec 29 59 1022
spec 8161 1 8162
spec 8157 5 8163
refl 8134
law 8165
subst 8154 8133 8138 8164 8166
subst 8137 8139 8107 8153 8167
addS 60 5
law 8169
subst 8132 8134 8107 8168 8170
= 8127 7014
subst 8172 58 60 1022 6030
subst 8128 8129 8107 8171 8173
mulS 6 1
law 8175
subst 8126 6028 8107 8174 8176
intro 8177
gen 8178
mp 8110 8124 8179
gen 8180
mp 63 8105 8181
intro 8182
* 51 203
= 8184 203
imp 56 8185
all 8186
* 51 0
= 8188 0
ind 56
mul0 51
law 8191
mp 8189 8190 8192
* 51 6
= 8194 1
+ 55 51
* 51 5
+ 8197 51
= 8198 1
+ 55 0
s 8200
+ 8197 0
s 8202
= 8203 1
s 55
s 8197
= 8206 203
refl 8205
law 8208
subst 8207 55 1 1022 8209
= 8203 203
add0 55
law 8212
refl 8201
law 8214
subst 8211 8200 55 8213 8215
subst 8204 8205 203 8210 8216
addS 55 0
law 8218
subst 8199 8201 203 8217 8219
mulS 51 1
law 8221
subst 8195 8196 203 8220 8222
intro 8223
gen 8224
mp 8187 8193 8225
mp 57 8183 8226
intro 8227
= 6327 1
+ 7847 1
+ 3734 5
= 8231 1
= 8231 13
refl 8230
law 8234
subst 8233 7847 0 7851 8235
subst 8232 2 1 2742 8236
mulS 1 0
law 8238
subst 8229 8230 1 8237 8239
gen 8240
mp 54 8228 8241
intro 8242
* 0 203
= 8244 0
imp 49 8245
all 8246
* 0 0
= 8248 0
ind 49
mul0 0
law 8251
mp 8249 8250 8252
* 0 6
= 8254 1
+ 48 0
+ 2745 0
= 8257 1
add0 48
law 8259
subst 8258 48 0 1022 8260
mulS 0 1
law 8262
subst 8255 8256 0 8261 8263
intro 8264
gen 8265
mp 8247 8253 8266
mp 50 8243 8267
intro 8268
= 123 25
imp 8270 6409
= 138 8
imp 8272 2821
all 8273
spec 40 17 1022
spec 8274 5 8275
spec 8271 1 8276
= 145 1
= 4629 1
spec 14 5 5640
subst 8279 13 8 8280 1022
subst 8278 42 8 8281 4667
mp 36 8277 8282
intro 8283
gen 8284
gen 8285
gen 8286
mp 47 8269 8287
intro 8288
+ 17 203
= 8290 6724
imp 8291 37
imp 38 8292
all 8293
= 4164 5646
imp 8295 114
ind 38
subst 7825 5646 1 5650 1022
subst 670 4164 1 8298 7028
intro 8299
mp 8296 8297 8300
= 7091 9
inj 25 8
law 8303
+ 122 6
= 8305 1
subst 8306 6724 9 6742 1022
= 1 8305
addS 17 1
law 8309
refl 8290
law 8311
subst 8308 8290 7091 8310 8312
subst 7094 8290 9 8307 8313
mp 8302 8304 8314
mp 36 1022 8315
intro 8316
intro 8317
gen 8318
mp 8294 8301 8319
gen 8320
gen 8321
mp 41 8289 8322
intro 8323
+ 122 18
= 8325 1
+ 5120 5
= 8327 1
+ 5088 1
+ 5211 1
+ 17 123
= 8330 8331
spec 7221 17 7222
spec 8332 1 8333
= 8327 13
spec 4665 5 4666
refl 19
law 8337
subst 8335 18 5088 8336 8338
subst 8328 8329 31 8334 8339
= 1 8327
+ 5120 1
+ 122 25
= 8342 8343
= 5145 6661
all 8345
spec 23 17 1022
spec 8346 5 8347
spec 8344 1 8348
subst 8341 19 20 8349 8338
subst 8326 19 31 8340 8350
gen 8351
gen 8352
gen 8353
mp 35 8324 8354
intro 8355
+ 17 13
+ 145 17
= 1 8358
spec 8346 1 8347
spec 7220 5 8360
refl 26
law 8362
subst 8359 26 8357 8361 8363
= 8325 123
refl 20
law 8366
subst 8365 8 13 5110 8367
subst 8326 8357 26 8364 8368
subst 8328 20 26 8369 8349
gen 8370
gen 8371
gen 8372
mp 30 8356 8373
intro 8374
+ 18 203
+ 17 6724
= 8376 8377
imp 21 8378
all 8379
+ 8 0
+ 5 5646
= 8381 8382
ind 21
+ 18 0
= 8385 1
= 18 25
= 1 4164
refl 5646
law 8389
subst 8388 5646 1 5650 8390
refl 8
law 8392
subst 8387 1 5646 8391 8393
add0 8
law 8395
subst 8386 8 8382 8394 8396
mp 8383 8384 8397
+ 5120 6
= 8399 1
s 19
s 8327
= 8402 1
s 20
s 8325
= 8405 1
+ 17 9
+ 122 6737
= 8408 123
refl 8407
law 8410
subst 8409 9 6724 6745 8411
= 1 8408
addS 17 8
law 8414
subst 8413 8407 8404 8415 8411
subst 8406 8407 8377 8412 8416
= 8402 203
refl 8401
law 8419
subst 8418 19 20 1022 8420
subst 8403 8404 8377 8417 8421
addS 18 1
law 8423
subst 8400 8401 8377 8422 8424
intro 8425
gen 8426
mp 8380 8398 8427
gen 8428
gen 8429
mp 24 8375 8430
intro 8431
+ 203 5
= 6724 8433
imp 14 8434
all 8435
= 5646 2
ind 14
= 1 5146
refl 2
law 8440
subst 8439 2 1 2742 8441
subst 7823 1 2 8442 5650
mp 8437 8438 8443
s 13
+ 6 17
= 1 8446
spec 11 1 1022
spec 10 5 8448
refl 8433
law 8450
subst 8447 8433 8445 8449 8451
= 6737 203
refl 9
law 8454
subst 8453 8 13 1022 8455
subst 6738 8445 8433 8452 8456
subst 7022 9 8433 8457 6742
intro 8458
gen 8459
mp 8436 8444 8460
gen 8461
mp 16 8432 8462
intro 8463
+ 6 203
s 6724
= 8465 8466
imp 10 8467
all 8468
+ 203 0
= 8470 5647
ind 10
+ 6 0
= 8473 1
subst 6963 1 5646 8391 6985
add0 203
law 8476
subst 8474 203 5647 8475 8477
mp 8471 8472 8478
+ 178 6
= 8480 1
s 7
s 7023
= 8483 1
s 9
s 6737
= 8486 203
refl 8485
law 8488
subst 8487 9 6724 6745 8489
= 8483 203
refl 8482
law 8492
subst 8491 7 9 1022 8493
subst 8484 8485 8466 8490 8494
addS 6 1
law 8496
subst 8481 8482 8466 8495 8497
intro 8498
gen 8499
mp 8469 8479 8500
gen 8501
mp 12 8464 8502
intro 8503
+ 0 203
= 8505 203
imp 3 8506
all 8507
+ 0 0
= 8509 0
ind 3
add0 0
law 8512
mp 8510 8511 8513
+ 0 6
= 8515 1
s 2
s 5146
= 8518 203
refl 8517
law 8520
subst 8519 2 1 1022 8521
addS 0 1
law 8523
subst 8516 8517 203 8522 8524
intro 8525
gen 8526
mp 8508 8514 8527
mp 4 8504 8528"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (n5 = (Nat.succ 0))))) → (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = (n1 * n2)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = (n1 * n2)) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (n5 = (Nat.succ 0))))) → (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = (n1 * n2))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = (n1 * n2))) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n3 = n4))))))))) :=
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
