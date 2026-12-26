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
  peanis_table% "v n11
v n10
v n9
+ 1 2
* 3 3
+ 4 1
+ 0 5
* 6 6
+ 7 0
v n8
v n7
v n6
+ 10 11
* 12 12
+ 13 10
+ 9 14
* 15 15
+ 16 9
+ 8 17
* 18 18
+ 19 8
v n5
v n4
v n3
+ 22 23
* 24 24
+ 25 22
+ 21 26
* 27 27
+ 28 21
v n2
v n1
v n0
+ 31 32
* 33 33
+ 34 31
+ 30 35
* 36 36
+ 37 30
+ 29 38
* 39 39
+ 40 29
= 20 41
= 0 21
= 1 22
= 2 23
= 9 30
= 10 31
= 11 32
bot
imp 48 49
imp 47 50
imp 51 49
imp 52 49
imp 46 53
imp 54 49
imp 55 49
imp 45 56
imp 57 49
imp 58 49
imp 44 59
imp 60 49
imp 61 49
imp 43 62
imp 63 49
imp 42 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
all 73
all 74
all 75
all 76
z
s 78
+ 79 32
= 80 10
imp 81 49
all 82
imp 83 49
= 80 22
imp 85 49
all 86
imp 87 49
= 80 23
imp 89 49
all 90
imp 91 49
= 80 30
imp 93 49
all 94
imp 95 49
imp 96 49
imp 92 97
imp 98 49
imp 99 49
imp 88 100
imp 101 49
imp 102 49
imp 84 103
imp 104 49
s 32
* 31 106
+ 107 78
= 108 30
imp 109 49
imp 96 110
imp 111 49
v n13
v n12
+ 114 0
* 115 115
+ 116 114
+ 113 117
* 118 118
+ 119 113
+ 2 9
* 121 121
+ 122 2
+ 1 123
* 124 124
+ 125 1
+ 120 126
* 127 127
+ 128 120
* 113 10
+ 130 114
+ 131 0
* 132 132
+ 133 131
+ 113 134
* 135 135
+ 136 113
* 0 10
+ 138 1
+ 9 9
* 140 140
+ 141 9
+ 139 142
* 143 143
+ 144 139
+ 137 145
* 146 146
+ 147 137
+ 129 148
* 149 149
+ 150 129
+ 21 22
* 152 152
+ 153 21
+ 11 154
* 155 155
+ 156 11
+ 30 31
* 158 158
+ 159 30
+ 23 160
* 161 161
+ 162 23
+ 157 163
* 164 164
+ 165 157
* 11 32
+ 167 21
+ 168 22
* 169 169
+ 170 168
+ 11 171
* 172 172
+ 173 11
* 22 32
+ 175 23
+ 31 31
* 177 177
+ 178 31
+ 176 179
* 180 180
+ 181 176
+ 174 182
* 183 183
+ 184 174
+ 166 185
* 186 186
+ 187 166
= 151 188
imp 112 49
imp 105 190
imp 191 49
imp 192 49
imp 189 193
imp 194 49
imp 195 49
all 196
imp 197 49
imp 198 49
all 199
imp 200 49
imp 201 49
all 202
imp 203 49
imp 204 49
all 205
imp 206 49
imp 207 49
all 208
imp 209 49
imp 210 49
all 211
imp 212 49
imp 213 49
all 214
imp 215 49
imp 112 216
imp 105 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
v n14
= 80 226
imp 227 49
all 228
imp 229 49
= 80 0
imp 231 49
all 232
imp 233 49
= 80 1
imp 235 49
all 236
imp 237 49
= 80 2
imp 239 49
all 240
imp 241 49
imp 242 49
imp 238 243
imp 244 49
imp 245 49
imp 234 246
imp 247 49
imp 248 49
imp 230 249
imp 250 49
s 31
+ 252 32
= 253 2
imp 254 49
all 255
imp 256 49
* 9 31
+ 258 32
= 259 2
imp 260 49
imp 257 261
imp 262 49
= 80 31
imp 264 49
all 265
imp 266 49
v n27
v n26
v n25
+ 269 270
* 271 271
+ 272 269
+ 268 273
* 274 274
+ 275 268
v n24
v n23
v n22
+ 278 279
* 280 280
+ 281 278
+ 277 282
* 283 283
+ 284 277
+ 276 285
* 286 286
+ 287 276
v n21
v n20
v n19
+ 290 291
* 292 292
+ 293 290
+ 289 294
* 295 295
+ 296 289
v n18
v n17
v n16
+ 299 300
* 301 301
+ 302 299
+ 298 303
* 304 304
+ 305 298
+ 297 306
* 307 307
+ 308 297
+ 288 309
* 310 310
+ 311 288
+ 11 21
* 313 313
+ 314 11
+ 10 315
* 316 316
+ 317 10
+ 23 30
* 319 319
+ 320 23
+ 22 321
* 322 322
+ 323 22
+ 318 324
* 325 325
+ 326 318
+ 129 327
* 328 328
+ 329 129
= 312 330
v n15
* 270 332
+ 333 277
* 268 332
+ 335 269
+ 270 336
* 337 337
+ 338 270
+ 334 339
* 340 340
+ 341 334
+ 279 226
* 343 343
+ 344 279
+ 268 345
* 346 346
+ 347 268
+ 342 348
* 349 349
+ 350 342
+ 291 290
* 352 352
+ 353 291
+ 298 354
* 355 355
+ 356 298
+ 300 299
* 358 358
+ 359 300
+ 289 360
* 361 361
+ 362 289
+ 357 363
* 364 364
+ 365 357
+ 351 366
* 367 367
+ 368 351
* 0 31
+ 370 1
* 113 31
+ 372 114
+ 0 373
* 374 374
+ 375 0
+ 371 376
* 377 377
+ 378 371
+ 9 32
* 380 380
+ 381 9
+ 113 382
* 383 383
+ 384 113
+ 379 385
* 386 386
+ 387 379
+ 21 11
* 389 389
+ 390 21
+ 22 391
* 392 392
+ 393 22
+ 30 23
* 395 395
+ 396 30
+ 10 397
* 398 398
+ 399 10
+ 394 400
* 401 401
+ 402 394
+ 388 403
* 404 404
+ 405 388
= 369 406
imp 267 49
imp 263 408
imp 409 49
imp 410 49
imp 251 411
imp 412 49
imp 413 49
imp 407 414
imp 415 49
imp 416 49
imp 331 417
imp 418 49
imp 419 49
all 420
imp 421 49
imp 422 49
all 423
imp 424 49
imp 425 49
all 426
imp 427 49
imp 428 49
all 429
imp 430 49
imp 431 49
all 432
imp 433 49
imp 434 49
all 435
imp 436 49
imp 437 49
all 438
imp 439 49
imp 440 49
all 441
imp 442 49
imp 443 49
all 444
imp 445 49
imp 446 49
all 447
imp 448 49
imp 449 49
all 450
imp 451 49
imp 452 49
all 453
imp 454 49
imp 455 49
all 456
imp 457 49
imp 458 49
all 459
imp 460 49
imp 267 461
imp 263 462
imp 251 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
= 10 188
imp 479 193
imp 480 49
imp 481 49
all 482
imp 483 49
imp 484 49
all 485
imp 486 49
imp 487 49
all 488
imp 489 49
imp 490 49
all 491
imp 492 49
imp 493 49
all 494
imp 495 49
imp 496 49
all 497
imp 498 49
imp 499 49
all 500
imp 501 49
= 1 188
imp 503 193
imp 504 49
imp 505 49
all 506
imp 507 49
imp 508 49
all 509
imp 510 49
imp 511 49
all 512
imp 513 49
imp 514 49
all 515
imp 516 49
imp 517 49
all 518
imp 519 49
imp 520 49
all 521
imp 522 49
imp 523 49
all 524
imp 525 49
s 22
+ 527 32
* 79 31
s 529
= 528 530
imp 531 49
all 532
imp 533 49
* 32 530
+ 535 22
= 30 536
imp 537 49
all 538
imp 539 49
imp 540 49
imp 534 541
imp 542 49
s 23
* 544 31
s 545
= 528 546
imp 547 49
all 548
imp 549 49
* 32 546
+ 551 22
= 30 552
imp 553 49
all 554
imp 555 49
imp 556 49
imp 550 557
imp 558 49
+ 544 32
= 560 11
imp 561 49
all 562
imp 563 49
s 30
+ 565 32
s 544
* 567 22
s 568
= 566 569
imp 570 49
all 571
imp 572 49
* 32 569
+ 574 30
= 21 575
imp 576 49
all 577
imp 578 49
imp 579 49
imp 573 580
imp 581 49
* 544 22
s 583
= 253 584
imp 585 49
all 586
imp 587 49
* 32 584
+ 589 31
= 21 590
imp 591 49
all 592
imp 593 49
imp 594 49
imp 588 595
imp 596 49
= 332 330
= 226 406
imp 599 414
imp 600 49
imp 601 49
imp 598 602
imp 603 49
imp 604 49
all 605
imp 606 49
imp 607 49
all 608
imp 609 49
imp 610 49
all 611
imp 612 49
imp 613 49
all 614
imp 615 49
imp 616 49
all 617
imp 618 49
imp 619 49
all 620
imp 621 49
imp 622 49
all 623
imp 624 49
imp 625 49
all 626
imp 627 49
imp 628 49
all 629
imp 630 49
imp 631 49
all 632
imp 633 49
imp 634 49
all 635
imp 636 49
imp 637 49
all 638
imp 639 49
imp 640 49
all 641
imp 642 49
imp 643 49
all 644
imp 645 49
imp 597 646
imp 582 647
imp 564 648
all 649
all 650
all 651
imp 652 49
imp 559 653
imp 654 49
imp 655 49
imp 543 656
imp 657 49
imp 658 49
imp 526 659
imp 660 49
imp 661 49
all 662
imp 663 49
imp 664 49
all 665
imp 666 49
imp 667 49
all 668
imp 669 49
imp 502 670
all 671
= 300 330
= 332 406
imp 674 414
imp 675 49
imp 676 49
imp 673 677
imp 678 49
imp 679 49
all 680
imp 681 49
imp 682 49
all 683
imp 684 49
imp 685 49
all 686
imp 687 49
imp 688 49
all 689
imp 690 49
imp 691 49
all 692
imp 693 49
imp 694 49
all 695
imp 696 49
imp 697 49
all 698
imp 699 49
imp 700 49
all 701
imp 702 49
imp 703 49
all 704
imp 705 49
imp 706 49
all 707
imp 708 49
imp 709 49
all 710
imp 711 49
imp 712 49
all 713
imp 714 49
imp 715 49
all 716
imp 717 49
imp 718 49
all 719
imp 720 49
s 21
+ 722 32
= 723 546
imp 724 49
all 725
imp 726 49
+ 551 21
= 30 728
imp 729 49
all 730
imp 731 49
imp 732 49
imp 727 733
imp 734 49
imp 735 653
imp 736 49
imp 737 49
imp 543 738
imp 739 49
imp 740 49
imp 526 741
imp 742 49
imp 743 49
all 744
imp 745 49
imp 746 49
all 747
imp 748 49
imp 749 49
all 750
imp 751 49
s 11
+ 753 32
= 754 546
imp 755 49
all 756
imp 757 49
+ 551 11
= 30 759
imp 760 49
all 761
imp 762 49
imp 763 49
imp 758 764
imp 765 49
imp 766 653
imp 767 49
imp 768 49
imp 543 769
imp 770 49
imp 771 49
imp 526 772
imp 773 49
imp 774 49
all 775
imp 776 49
imp 777 49
all 778
imp 779 49
imp 780 49
all 781
imp 782 49
imp 752 783
imp 721 784
all 785
all 786
all 787
= 80 9
imp 789 49
all 790
imp 791 49
* 10 106
+ 793 78
= 794 9
imp 795 49
imp 792 796
imp 797 49
+ 300 332
* 799 799
+ 800 300
+ 299 801
* 802 802
+ 803 299
+ 113 114
* 805 805
+ 806 113
+ 226 807
* 808 808
+ 809 226
+ 804 810
* 811 811
+ 812 804
+ 813 20
* 814 814
+ 815 813
s 816
+ 817 32
= 818 546
imp 819 49
all 820
imp 821 49
+ 551 816
= 30 823
imp 824 49
all 825
imp 826 49
imp 827 49
imp 822 828
imp 829 49
imp 830 653
imp 831 49
imp 832 49
imp 543 833
imp 834 49
imp 835 49
imp 526 836
imp 837 49
imp 838 49
all 839
imp 840 49
imp 841 49
all 842
imp 843 49
imp 844 49
all 845
imp 846 49
imp 847 49
all 848
imp 849 49
* 114 32
+ 851 0
+ 852 1
* 853 853
+ 854 852
+ 114 855
* 856 856
+ 857 114
* 1 32
+ 859 2
+ 10 10
* 861 861
+ 862 10
+ 860 863
* 864 864
+ 865 860
+ 858 866
* 867 867
+ 868 858
= 166 869
imp 850 870
imp 798 871
all 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
+ 226 113
* 886 886
+ 887 226
+ 332 888
* 889 889
+ 890 332
+ 306 891
* 892 892
+ 893 306
+ 0 1
* 895 895
+ 896 0
+ 114 897
* 898 898
+ 899 114
+ 9 10
* 901 901
+ 902 9
+ 2 903
* 904 904
+ 905 2
+ 900 906
* 907 907
+ 908 900
+ 894 909
* 910 910
+ 911 894
s 912
+ 913 32
= 914 546
imp 915 49
all 916
imp 917 49
+ 551 912
= 30 919
imp 920 49
all 921
imp 922 49
imp 923 49
imp 918 924
imp 925 49
imp 926 653
imp 927 49
imp 928 49
imp 543 929
imp 930 49
imp 931 49
imp 526 932
imp 933 49
imp 934 49
all 935
imp 936 49
imp 937 49
all 938
imp 939 49
imp 940 49
all 941
imp 942 49
imp 943 49
all 944
imp 945 49
* 300 11
+ 947 332
* 298 11
+ 949 299
+ 300 950
* 951 951
+ 952 300
+ 948 953
* 954 954
+ 955 948
+ 113 21
* 957 957
+ 958 113
+ 298 959
* 960 960
+ 961 298
+ 956 962
* 963 963
+ 964 956
+ 1 0
* 966 966
+ 967 1
+ 2 968
* 969 969
+ 970 2
+ 10 9
* 972 972
+ 973 10
+ 114 974
* 975 975
+ 976 114
+ 971 977
* 978 978
+ 979 971
+ 965 980
* 981 981
+ 982 965
s 983
+ 984 32
= 985 546
imp 986 49
all 987
imp 988 49
+ 551 983
= 30 990
imp 991 49
all 992
imp 993 49
imp 994 49
imp 989 995
imp 996 49
imp 997 653
imp 998 49
imp 999 49
imp 543 1000
imp 1001 49
imp 1002 49
imp 526 1003
imp 1004 49
imp 1005 49
all 1006
imp 1007 49
imp 1008 49
all 1009
imp 1010 49
imp 1011 49
all 1012
imp 1013 49
imp 1014 49
all 1015
imp 1016 49
imp 946 1017
imp 267 1018
imp 263 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
+ 332 226
* 1035 1035
+ 1036 332
+ 300 1037
* 1038 1038
+ 1039 300
+ 1040 120
* 1041 1041
+ 1042 1040
+ 126 318
* 1044 1044
+ 1045 126
+ 1043 1046
* 1047 1047
+ 1048 1043
s 1049
+ 1050 32
= 1051 546
imp 1052 49
all 1053
imp 1054 49
+ 551 1049
= 30 1056
imp 1057 49
all 1058
imp 1059 49
imp 1060 49
imp 1055 1061
imp 1062 49
imp 1063 653
imp 1064 49
imp 1065 49
imp 543 1066
imp 1067 49
imp 1068 49
imp 526 1069
imp 1070 49
imp 1071 49
all 1072
imp 1073 49
imp 1074 49
all 1075
imp 1076 49
imp 1077 49
all 1078
imp 1079 49
imp 1080 49
all 1081
imp 1082 49
= 80 11
imp 1084 49
all 1085
imp 1086 49
imp 96 408
imp 1088 49
imp 1089 49
imp 92 1090
imp 1091 49
imp 1092 49
imp 1087 1093
imp 1094 49
= 31 32
* 0 9
* 1 2
+ 1098 79
= 1097 1099
* 21 30
* 22 23
+ 1102 79
= 1101 1103
imp 1100 1104
* 21 31
+ 1106 175
* 1 11
+ 138 1108
= 1107 1109
* 23 31
* 30 32
+ 1111 1112
* 2 10
* 9 11
+ 1114 1115
= 1113 1116
imp 1117 49
imp 1110 1118
imp 1119 49
imp 1120 49
imp 1105 1121
imp 1122 49
imp 1123 49
imp 1096 1124
imp 1125 49
imp 1126 49
imp 1095 1127
imp 1128 49
imp 1083 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
imp 1083 49
all 1143
imp 1144 49
imp 1145 49
all 1146
imp 1147 49
imp 1148 49
all 1149
imp 1150 49
imp 1151 49
all 1152
imp 1153 49
imp 1154 49
all 1155
imp 1156 49
imp 1157 49
all 1158
imp 1159 49
imp 1095 1160
all 1161
all 1162
all 1163
all 1164
all 1165
all 1166
= 80 298
imp 1168 49
all 1169
imp 1170 49
= 80 332
imp 1172 49
all 1173
imp 1174 49
= 80 113
imp 1176 49
all 1177
imp 1178 49
imp 1179 49
imp 230 1180
imp 1181 49
imp 1182 49
imp 1175 1183
imp 1184 49
imp 1185 49
imp 1171 1186
imp 1187 49
+ 289 290
* 1189 1189
+ 1190 289
+ 279 1191
* 1192 1192
+ 1193 279
+ 298 299
* 1195 1195
+ 1196 298
+ 291 1197
* 1198 1198
+ 1199 291
+ 1194 1200
* 1201 1201
+ 1202 1194
+ 1203 1043
* 1204 1204
+ 1205 1203
s 1206
+ 1207 32
= 1208 546
imp 1209 49
all 1210
imp 1211 49
+ 551 1206
= 30 1213
imp 1214 49
all 1215
imp 1216 49
imp 1217 49
imp 1212 1218
imp 1219 49
imp 1220 653
imp 1221 49
imp 1222 49
imp 543 1223
imp 1224 49
imp 1225 49
imp 526 1226
imp 1227 49
imp 1228 49
all 1229
imp 1230 49
imp 1231 49
all 1232
imp 1233 49
imp 1234 49
all 1235
imp 1236 49
imp 1237 49
all 1238
imp 1239 49
+ 1203 1046
* 1241 1241
+ 1242 1203
s 1243
+ 1244 32
= 1245 546
imp 1246 49
all 1247
imp 1248 49
+ 551 1243
= 30 1250
imp 1251 49
all 1252
imp 1253 49
imp 1254 49
imp 1249 1255
imp 1256 49
imp 1257 653
imp 1258 49
imp 1259 49
imp 543 1260
imp 1261 49
imp 1262 49
imp 526 1263
imp 1264 49
imp 1265 49
all 1266
imp 1267 49
imp 1268 49
all 1269
imp 1270 49
imp 1271 49
all 1272
imp 1273 49
imp 1274 49
all 1275
imp 1276 49
imp 1277 42
imp 1240 1278
imp 1188 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
+ 78 78
* 1299 1299
+ 1300 78
+ 79 1301
* 1302 1302
+ 1303 79
+ 79 117
* 1305 1305
+ 1306 79
+ 1304 1307
* 1308 1308
+ 1309 1304
+ 1310 1046
* 1311 1311
+ 1312 1310
s 1313
+ 1314 32
= 1315 546
imp 1316 49
all 1317
imp 1318 49
+ 551 1313
= 30 1320
imp 1321 49
all 1322
imp 1323 49
imp 1324 49
imp 1319 1325
imp 1326 49
imp 1327 653
imp 1328 49
imp 1329 49
imp 543 1330
imp 1331 49
imp 1332 49
imp 526 1333
imp 1334 49
imp 1335 49
all 1336
imp 1337 49
imp 1338 49
all 1339
imp 1340 49
imp 1341 49
all 1342
imp 1343 49
imp 1344 49
all 1345
imp 1346 49
* 152 31
= 10 1348
* 319 31
= 11 1350
* 30 152
* 22 319
+ 1353 79
= 1352 1354
* 21 319
* 23 152
+ 1357 79
= 1356 1358
* 30 10
* 22 11
+ 1361 31
= 1360 1362
* 21 11
* 23 10
+ 1365 31
= 1364 1366
imp 1367 49
imp 1363 1368
imp 1369 49
imp 1370 49
imp 1359 1371
imp 1372 49
imp 1373 49
imp 1355 1374
imp 1375 49
imp 1376 49
imp 1351 1377
imp 1378 49
imp 1379 49
imp 1349 1380
imp 1381 49
imp 1382 49
imp 1104 1383
imp 1384 49
imp 1347 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
all 1392
all 1393
= 1112 9
imp 1395 49
all 1396
imp 1397 49
= 1112 10
imp 1399 49
all 1400
imp 1401 49
* 31 32
= 1403 2
imp 1404 49
all 1405
imp 1406 49
= 1403 9
imp 1408 49
all 1409
imp 1410 49
= 1403 23
imp 1412 49
all 1413
imp 1414 49
imp 1411 1415
imp 1407 1416
all 1417
imp 1418 49
imp 1402 1419
imp 1420 49
imp 1421 49
imp 1398 1422
imp 1423 49
imp 1347 1424
all 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
s 33
= 1434 253
all 1435
all 1436
+ 31 106
= 1434 1438
all 1439
all 1440
+ 23 32
* 23 32
+ 1442 1443
* 30 31
= 1444 1445
* 544 106
s 1445
= 1447 1448
imp 1446 1449
imp 1449 1446
imp 1451 49
imp 1450 1452
imp 1453 49
all 1454
all 1455
all 1456
all 1457
imp 1458 49
imp 1441 1459
imp 1460 49
imp 1461 49
imp 1437 1462
imp 1463 49
imp 1464 49
imp 1433 1465
imp 1466 49
imp 1467 49
imp 1394 1468
imp 1469 49
imp 1470 49
imp 1298 1471
imp 1472 49
imp 1473 49
imp 1167 1474
imp 1475 49
imp 1476 49
imp 1142 1477
imp 1478 49
imp 1479 49
imp 1034 1480
imp 1481 49
imp 1482 49
imp 885 1483
imp 1484 49
imp 1485 49
imp 788 1486
imp 1487 49
imp 1488 49
imp 672 1489
imp 1490 49
imp 1491 49
imp 478 1492
imp 1493 49
imp 1494 49
imp 225 1495
imp 1496 49
imp 1497 49
imp 77 1498
imp 1499 49"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 25 18
imp 104 89
all 105
imp 106 89
all 107
all 108
= 8 6
imp 110 89
all 111
imp 112 89
all 113
= 5 1
= 25 5
imp 116 89
all 117
imp 118 89
imp 115 119
all 120
all 121
v n3
+ 123 1
= 124 17
imp 125 89
all 126
imp 127 89
= 124 5
imp 129 89
all 130
imp 131 89
imp 119 132
imp 128 133
all 134
all 135
all 136
v n4
+ 138 1
= 139 123
imp 140 89
all 141
imp 142 89
+ 138 17
+ 144 1
+ 123 5
= 145 146
imp 147 89
all 148
imp 149 89
imp 119 150
imp 143 151
all 152
all 153
all 154
all 155
* 138 17
+ 157 1
* 123 5
= 158 159
imp 160 89
all 161
imp 162 89
imp 119 163
imp 143 164
all 165
all 166
all 167
all 168
+ 146 1
= 170 18
imp 171 89
all 172
imp 173 89
imp 174 128
all 175
all 176
all 177
s 17
+ 179 1
= 180 6
imp 181 89
all 182
imp 183 89
imp 119 184
all 185
all 186
= 7 5
imp 188 89
all 189
imp 190 89
imp 191 89
all 192
= 180 5
imp 194 89
all 195
imp 196 89
imp 115 89
imp 197 198
all 199
all 200
= 1 0
imp 202 89
s 1
= 5 204
imp 205 89
all 206
imp 207 89
imp 203 208
all 209
imp 119 89
= 8 17
imp 212 89
all 213
imp 214 89
imp 211 215
all 216
all 217
imp 198 197
imp 119 219
all 220
all 221
imp 215 115
imp 119 223
all 224
all 225
+ 138 123
s 227
+ 228 1
= 229 18
imp 230 89
all 231
imp 232 89
* 227 227
+ 234 138
s 235
+ 236 1
* 18 18
+ 238 17
= 237 239
imp 240 89
all 241
imp 242 89
imp 233 243
all 244
all 245
all 246
all 247
+ 123 17
* 249 249
+ 250 123
* 8 8
+ 252 5
= 251 253
= 249 8
imp 254 255
all 256
all 257
all 258
all 259
= 123 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 254 265
all 266
all 267
all 268
all 269
v n11
v n10
v n9
+ 272 273
* 274 274
+ 275 272
+ 271 276
* 277 277
+ 278 271
v n8
v n7
v n6
+ 281 282
* 283 283
+ 284 281
+ 280 285
* 286 286
+ 287 280
+ 279 288
* 289 289
+ 290 279
v n5
+ 292 235
* 293 293
+ 294 292
+ 17 253
* 296 296
+ 297 17
+ 295 298
* 299 299
+ 300 295
= 291 301
= 271 292
= 272 138
= 273 123
= 280 17
= 281 5
= 282 1
imp 308 89
imp 307 309
imp 310 89
imp 311 89
imp 306 312
imp 313 89
imp 314 89
imp 305 315
imp 316 89
imp 317 89
imp 304 318
imp 319 89
imp 320 89
imp 303 321
imp 322 89
imp 302 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
all 335
+ 51 1
= 337 281
imp 338 89
all 339
imp 340 89
= 337 138
imp 342 89
all 343
imp 344 89
= 337 123
imp 346 89
all 347
imp 348 89
= 337 17
imp 350 89
all 351
imp 352 89
imp 353 89
imp 349 354
imp 355 89
imp 356 89
imp 345 357
imp 358 89
imp 359 89
imp 341 360
imp 361 89
* 5 204
+ 363 0
= 364 17
imp 365 89
imp 353 366
imp 367 89
v n13
v n12
+ 370 271
* 371 371
+ 372 370
+ 369 373
* 374 374
+ 375 369
+ 273 280
* 377 377
+ 378 273
+ 272 379
* 380 380
+ 381 272
+ 376 382
* 383 383
+ 384 376
* 369 281
+ 386 370
+ 387 271
* 388 388
+ 389 387
+ 369 390
* 391 391
+ 392 369
* 271 281
+ 394 272
+ 280 280
* 396 396
+ 397 280
+ 395 398
* 399 399
+ 400 395
+ 393 401
* 402 402
+ 403 393
+ 385 404
* 405 405
+ 406 385
+ 292 138
* 408 408
+ 409 292
+ 282 410
* 411 411
+ 412 282
+ 123 239
* 414 414
+ 415 123
+ 413 416
* 417 417
+ 418 413
* 282 1
+ 420 292
+ 421 138
* 422 422
+ 423 421
+ 282 424
* 425 425
+ 426 282
* 138 1
+ 428 123
+ 5 5
* 430 430
+ 431 5
+ 429 432
* 433 433
+ 434 429
+ 427 435
* 436 436
+ 437 427
+ 419 438
* 439 439
+ 440 419
= 407 441
imp 368 89
imp 362 443
imp 444 89
imp 445 89
imp 442 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 368 469
imp 362 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
v n14
= 337 479
imp 480 89
all 481
imp 482 89
= 337 271
imp 484 89
all 485
imp 486 89
= 337 272
imp 488 89
all 489
imp 490 89
= 337 273
imp 492 89
all 493
imp 494 89
imp 495 89
imp 491 496
imp 497 89
imp 498 89
imp 487 499
imp 500 89
imp 501 89
imp 483 502
imp 503 89
= 7 273
imp 505 89
all 506
imp 507 89
* 280 5
+ 509 1
= 510 273
imp 511 89
imp 508 512
imp 513 89
= 337 5
imp 515 89
all 516
imp 517 89
v n27
v n26
v n25
+ 520 521
* 522 522
+ 523 520
+ 519 524
* 525 525
+ 526 519
v n24
v n23
v n22
+ 529 530
* 531 531
+ 532 529
+ 528 533
* 534 534
+ 535 528
+ 527 536
* 537 537
+ 538 527
v n21
v n20
v n19
+ 541 542
* 543 543
+ 544 541
+ 540 545
* 546 546
+ 547 540
v n18
v n17
v n16
+ 550 551
* 552 552
+ 553 550
+ 549 554
* 555 555
+ 556 549
+ 548 557
* 558 558
+ 559 548
+ 539 560
* 561 561
+ 562 539
+ 282 292
* 564 564
+ 565 282
+ 281 566
* 567 567
+ 568 281
+ 138 251
* 570 570
+ 571 138
+ 569 572
* 573 573
+ 574 569
+ 385 575
* 576 576
+ 577 385
= 563 578
v n15
* 521 580
+ 581 528
* 519 580
+ 583 520
+ 521 584
* 585 585
+ 586 521
+ 582 587
* 588 588
+ 589 582
+ 530 479
* 591 591
+ 592 530
+ 519 593
* 594 594
+ 595 519
+ 590 596
* 597 597
+ 598 590
+ 542 541
* 600 600
+ 601 542
+ 549 602
* 603 603
+ 604 549
+ 551 550
* 606 606
+ 607 551
+ 540 608
* 609 609
+ 610 540
+ 605 611
* 612 612
+ 613 605
+ 599 614
* 615 615
+ 616 599
* 271 5
+ 618 272
* 369 5
+ 620 370
+ 271 621
* 622 622
+ 623 271
+ 619 624
* 625 625
+ 626 619
+ 280 1
* 628 628
+ 629 280
+ 369 630
* 631 631
+ 632 369
+ 627 633
* 634 634
+ 635 627
+ 292 282
* 637 637
+ 638 292
+ 138 639
* 640 640
+ 641 138
+ 17 123
* 643 643
+ 644 17
+ 281 645
* 646 646
+ 647 281
+ 642 648
* 649 649
+ 650 642
+ 636 651
* 652 652
+ 653 636
= 617 654
imp 518 89
imp 514 656
imp 657 89
imp 658 89
imp 504 659
imp 660 89
imp 661 89
imp 655 662
imp 663 89
imp 664 89
imp 579 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 518 709
imp 514 710
imp 504 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
= 281 441
imp 727 446
imp 728 89
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
= 273 441
imp 751 446
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
s 123
+ 775 1
* 51 5
s 777
= 776 778
imp 779 89
all 780
imp 781 89
* 1 778
+ 783 123
= 17 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
= 776 0
imp 792 89
all 793
imp 794 89
s 775
* 796 138
s 797
= 180 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 17
= 292 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
* 775 138
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 292 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
= 580 578
= 479 654
imp 828 662
imp 829 89
imp 830 89
imp 827 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 826 875
imp 811 876
imp 795 877
all 878
all 879
all 880
imp 881 89
imp 791 882
imp 883 89
imp 884 89
imp 791 885
imp 886 89
imp 887 89
imp 774 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 750 896
all 897
= 272 441
imp 899 446
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 138
+ 923 1
= 924 778
imp 925 89
all 926
imp 927 89
+ 783 138
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
* 775 5
s 937
= 924 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 138
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
= 776 282
imp 952 89
all 953
imp 954 89
imp 955 877
all 956
all 957
all 958
imp 959 89
imp 951 960
imp 961 89
imp 962 89
imp 936 963
imp 964 89
imp 965 89
imp 922 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 750 977
all 978
= 337 6
imp 980 89
all 981
imp 982 89
all 983
= 337 69
imp 985 89
all 986
imp 987 89
imp 518 988
imp 353 989
all 990
all 991
* 123 1
= 993 17
imp 994 89
all 995
imp 996 89
= 993 69
imp 998 89
all 999
imp 1000 89
imp 997 1001
all 1002
all 1003
all 1004
imp 184 119
all 1006
all 1007
= 25 69
imp 1009 89
all 1010
imp 1011 89
imp 518 1012
all 1013
all 1014
= 8 123
imp 1016 89
all 1017
imp 1018 89
= 59 17
imp 1020 89
all 1021
imp 1022 89
imp 1019 1023
imp 518 1024
all 1025
imp 132 89
imp 1026 1027
imp 1028 89
imp 1029 89
imp 518 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
all 1035
all 1036
= 7 775
imp 1038 89
all 1039
imp 1040 89
* 775 1
+ 1042 5
= 1043 17
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
all 1053
all 1054
* 179 123
s 1056
= 7 1057
imp 1058 89
all 1059
imp 1060 89
* 1057 1
+ 1062 5
= 1063 138
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
* 1 1057
+ 1071 5
= 138 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1061 1077
imp 1078 89
imp 1070 1079
all 1080
all 1081
all 1082
all 1083
imp 1079 89
all 1085
imp 1086 89
all 1087
all 1088
all 1089
imp 518 208
all 1091
* 5 5
* 5 1093
s 1094
= 58 1095
imp 1096 89
all 1097
imp 1098 89
imp 518 1099
all 1100
* 123 17
* 1102 59
* 159 70
= 1103 1104
all 1105
all 1106
all 1107
all 1108
= 8 138
imp 1110 89
all 1111
imp 1112 89
= 59 292
imp 1114 89
all 1115
imp 1116 89
imp 1113 1117
imp 518 1118
all 1119
= 25 123
imp 1121 89
all 1122
imp 1123 89
= 7 17
imp 1125 89
all 1126
imp 1127 89
* 179 292
s 1129
* 1130 5
* 775 292
s 1132
* 1133 1
s 1134
= 1131 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1128 1142
imp 1124 1143
imp 1120 1144
imp 345 1145
all 1146
all 1147
all 1148
all 1149
s 70
* 5 1151
+ 1152 1
* 17 1153
s 1154
s 69
* 1156 1151
= 1155 1157
all 1158
all 1159
all 1160
= 59 123
imp 1162 89
all 1163
imp 1164 89
imp 215 1165
imp 518 1166
all 1167
= 7 123
imp 1169 89
all 1170
imp 1171 89
* 6 138
s 1173
* 1174 1
* 813 17
s 1176
= 1175 1177
imp 1178 89
all 1179
imp 1180 89
imp 1172 1181
all 1182
imp 1183 89
all 1184
imp 1185 89
imp 1168 1186
imp 353 1187
all 1188
all 1189
s 1042
+ 1102 5
* 1191 1192
+ 17 1193
* 1 1192
+ 1195 17
* 1196 775
+ 1197 5
= 1194 1198
all 1199
all 1200
all 1201
all 1202
= 180 813
imp 1204 89
all 1205
imp 1206 89
+ 818 17
= 292 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
* 813 1
= 1216 5
imp 1217 89
all 1218
imp 1219 89
+ 292 5
= 1221 1208
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1207 1226
imp 1227 89
imp 1220 1228
imp 1215 1229
all 1230
all 1231
all 1232
all 1233
all 1234
= 59 138
imp 1236 89
all 1237
imp 1238 89
imp 1019 1239
imp 518 1240
all 1241
= 5 1208
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1207 1247
imp 1248 89
= 180 292
imp 1250 89
all 1251
imp 1252 89
* 179 282
s 1254
= 7 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 5
= 281 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
= 123 1261
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1259 1273
imp 1274 89
imp 1268 1275
imp 1253 1276
all 1277
all 1278
imp 1279 89
imp 1249 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1019 1285
imp 1242 1286
imp 349 1287
all 1288
all 1289
all 1290
all 1291
imp 1079 1113
all 1293
all 1294
all 1295
all 1296
imp 211 1128
all 1298
all 1299
s 292
= 924 1301
imp 1302 89
all 1303
imp 1304 89
* 923 5
+ 1306 123
= 1307 292
* 923 1
+ 1309 17
= 1310 292
imp 1311 215
imp 1308 1312
imp 1305 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
= 180 775
imp 1321 89
all 1322
imp 1323 89
+ 1042 17
= 1325 138
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
= 1043 138
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1041 1337
imp 1338 89
imp 1339 115
imp 1332 1340
all 1341
all 1342
all 1343
all 1344
imp 1079 1070
all 1346
all 1347
all 1348
all 1349
imp 826 115
imp 1215 1351
all 1352
all 1353
all 1354
all 1355
all 1356
= 139 5
imp 1358 89
all 1359
imp 1360 89
* 179 138
s 1362
= 7 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 5
= 123 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1268 1376
imp 1253 1377
all 1378
all 1379
imp 1380 89
all 1381
imp 1382 89
imp 1361 1383
imp 1026 1384
imp 518 1385
all 1386
all 1387
all 1388
all 1389
s 1306
= 776 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 123
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
= 180 282
imp 1405 89
all 1406
imp 1407 89
* 179 281
s 1409
= 7 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 5
= 280 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
imp 1423 1079
imp 1408 1424
all 1425
all 1426
imp 1427 89
imp 1404 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
all 1436
all 1437
all 1438
all 1439
= 550 578
= 551 654
imp 1442 662
imp 1443 89
imp 1444 89
imp 1441 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
+ 1301 1
= 1490 938
imp 1491 89
all 1492
imp 1493 89
+ 943 292
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
imp 1502 960
imp 1503 89
imp 1504 89
imp 936 1505
imp 1506 89
imp 1507 89
imp 922 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
s 282
+ 1517 1
* 796 5
s 1519
= 1518 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 282
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
= 776 1517
imp 1534 89
all 1535
imp 1536 89
imp 1537 877
all 1538
all 1539
all 1540
imp 1541 89
imp 1533 1542
imp 1543 89
imp 1544 89
imp 936 1545
imp 1546 89
imp 1547 89
imp 922 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1516 1556
imp 1489 1557
all 1558
all 1559
all 1560
all 1561
= 551 578
= 580 654
imp 1564 662
imp 1565 89
imp 1566 89
imp 1563 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1516 89
all 1612
imp 1613 89
= 1518 938
imp 1615 89
all 1616
imp 1617 89
+ 943 282
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 960
imp 1627 89
imp 1628 89
imp 936 1629
imp 1630 89
imp 1631 89
imp 922 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1614 1643
imp 1611 1644
all 1645
all 1646
all 1647
= 1490 1520
imp 1649 89
all 1650
imp 1651 89
+ 1525 292
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 1542
imp 1661 89
imp 1662 89
imp 936 1663
imp 1664 89
imp 1665 89
imp 922 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1441 831
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
= 271 441
imp 1719 446
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
= 1490 778
imp 1743 89
all 1744
imp 1745 89
+ 783 292
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
= 776 281
imp 1755 89
all 1756
imp 1757 89
imp 1758 877
all 1759
all 1760
all 1761
imp 1762 89
imp 1404 1763
imp 1764 89
imp 1765 89
imp 1754 1766
imp 1767 89
imp 1768 89
imp 1742 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1718 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1674 1783
all 1784
all 1785
all 1786
+ 530 540
* 1788 1788
+ 1789 530
+ 529 1790
* 1791 1791
+ 1792 529
+ 542 549
* 1794 1794
+ 1795 542
+ 541 1796
* 1797 1797
+ 1798 541
+ 1793 1799
* 1800 1800
+ 1801 1793
+ 551 580
* 1803 1803
+ 1804 551
+ 550 1805
* 1806 1806
+ 1807 550
+ 369 370
* 1809 1809
+ 1810 369
+ 479 1811
* 1812 1812
+ 1813 479
+ 1808 1814
* 1815 1815
+ 1816 1808
+ 1802 1817
* 1818 1818
+ 1819 1802
+ 291 301
* 1821 1821
+ 1822 291
= 1820 1823
= 529 271
= 530 272
= 540 273
= 541 280
= 542 281
= 549 282
= 550 292
= 551 138
= 580 123
= 479 17
= 369 5
= 370 1
imp 1836 89
imp 1835 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1833 1843
imp 1844 89
imp 1845 89
imp 1832 1846
imp 1847 89
imp 1848 89
imp 1831 1849
imp 1850 89
imp 1851 89
imp 1830 1852
imp 1853 89
imp 1854 89
imp 1829 1855
imp 1856 89
imp 1857 89
imp 1828 1858
imp 1859 89
imp 1860 89
imp 1827 1861
imp 1862 89
imp 1863 89
imp 1826 1864
imp 1865 89
imp 1866 89
imp 1825 1867
imp 1868 89
imp 1824 1869
all 1870
all 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
all 1887
all 1888
all 1889
all 1890
all 1891
all 1892
all 1893
+ 521 528
* 1895 1895
+ 1896 521
+ 520 1897
* 1898 1898
+ 1899 520
+ 1900 1793
* 1901 1901
+ 1902 1900
+ 1799 1808
* 1904 1904
+ 1905 1799
+ 1903 1906
* 1907 1907
+ 1908 1903
= 1909 578
imp 1910 831
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 7 272
imp 1955 89
all 1956
imp 1957 89
* 273 5
+ 1959 1
= 1960 272
imp 1961 89
imp 1958 1962
imp 1963 89
* 370 5
+ 1965 271
* 479 5
+ 1967 369
+ 370 1968
* 1969 1969
+ 1970 370
+ 1966 1971
* 1972 1972
+ 1973 1966
+ 273 1
* 1975 1975
+ 1976 273
+ 479 1977
* 1978 1978
+ 1979 479
+ 1974 1980
* 1981 1981
+ 1982 1974
+ 282 281
* 1984 1984
+ 1985 282
+ 292 1986
* 1987 1987
+ 1988 292
+ 123 138
* 1990 1990
+ 1991 123
+ 280 1992
* 1993 1993
+ 1994 280
+ 1989 1995
* 1996 1996
+ 1997 1989
+ 1983 1998
* 1999 1999
+ 2000 1983
= 17 2001
imp 2002 89
imp 518 2003
imp 2004 89
imp 2005 89
imp 1964 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1954 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
all 2026
all 2027
= 776 292
imp 2029 89
all 2030
imp 2031 89
* 138 123
+ 2033 17
= 2034 292
imp 2035 89
imp 2032 2036
imp 2037 89
= 7 292
imp 2039 89
all 2040
imp 2041 89
* 138 5
+ 2043 1
= 2044 292
imp 2045 89
imp 2042 2046
imp 2047 89
imp 2048 265
imp 2038 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
+ 479 369
* 2057 2057
+ 2058 479
+ 580 2059
* 2060 2060
+ 2061 580
+ 557 2062
* 2063 2063
+ 2064 557
+ 271 272
* 2066 2066
+ 2067 271
+ 370 2068
* 2069 2069
+ 2070 370
+ 280 281
* 2072 2072
+ 2073 280
+ 273 2074
* 2075 2075
+ 2076 273
+ 2071 2077
* 2078 2078
+ 2079 2071
+ 2065 2080
* 2081 2081
+ 2082 2065
= 2083 441
imp 2084 446
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
= 337 280
imp 2108 89
all 2109
imp 2110 89
* 281 204
+ 2112 0
= 2113 280
imp 2114 89
imp 2111 2115
imp 2116 89
* 370 1
+ 2118 271
+ 2119 272
* 2120 2120
+ 2121 2119
+ 370 2122
* 2123 2123
+ 2124 370
* 272 1
+ 2126 273
+ 281 281
* 2128 2128
+ 2129 281
+ 2127 2130
* 2131 2131
+ 2132 2127
+ 2125 2133
* 2134 2134
+ 2135 2125
= 419 2136
imp 2137 89
imp 2117 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2107 2143
all 2144
all 2145
all 2146
all 2147
all 2148
all 2149
all 2150
all 2151
all 2152
all 2153
all 2154
all 2155
imp 936 882
imp 2157 89
imp 2158 89
imp 791 2159
imp 2160 89
imp 2161 89
imp 774 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 115
all 2171
all 2172
+ 1817 291
* 2174 2174
+ 2175 1817
s 2176
+ 2177 1
= 2178 938
imp 2179 89
all 2180
imp 2181 89
+ 943 2176
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 960
imp 2191 89
imp 2192 89
imp 936 2193
imp 2194 89
imp 2195 89
imp 922 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 2137
imp 2117 2211
all 2212
all 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
all 2220
all 2221
all 2222
all 2223
all 2224
s 2083
+ 2226 1
= 2227 938
imp 2228 89
all 2229
imp 2230 89
+ 943 2083
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 960
imp 2240 89
imp 2241 89
imp 936 2242
imp 2243 89
imp 2244 89
imp 922 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
* 551 282
+ 2260 580
* 549 282
+ 2262 550
+ 551 2263
* 2264 2264
+ 2265 551
+ 2261 2266
* 2267 2267
+ 2268 2261
+ 369 292
* 2270 2270
+ 2271 369
+ 549 2272
* 2273 2273
+ 2274 549
+ 2269 2275
* 2276 2276
+ 2277 2269
+ 272 271
* 2279 2279
+ 2280 272
+ 273 2281
* 2282 2282
+ 2283 273
+ 281 280
* 2285 2285
+ 2286 281
+ 370 2287
* 2288 2288
+ 2289 370
+ 2284 2290
* 2291 2291
+ 2292 2284
+ 2278 2293
* 2294 2294
+ 2295 2278
s 2296
+ 2297 1
= 2298 938
imp 2299 89
all 2300
imp 2301 89
+ 943 2296
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 960
imp 2311 89
imp 2312 89
imp 936 2313
imp 2314 89
imp 2315 89
imp 922 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2259 2330
imp 518 2331
imp 514 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
= 924 123
imp 2348 89
all 2349
imp 2350 89
s 144
+ 2352 1
= 2353 146
imp 2354 89
all 2355
imp 2356 89
imp 119 2357
imp 2351 2358
all 2359
all 2360
all 2361
all 2362
* 292 5
+ 2364 138
= 337 2365
imp 2366 89
all 2367
imp 2368 89
imp 353 354
imp 2370 89
imp 2371 89
imp 2369 2372
imp 2373 89
imp 2374 89
imp 341 2375
imp 2376 89
imp 362 2377
all 2378
all 2379
all 2380
all 2381
all 2382
all 2383
all 2384
= 5 5
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
* 282 123
* 292 138
+ 2395 51
= 2394 2396
* 282 429
* 421 138
+ 2399 51
= 2398 2400
imp 2397 2401
all 2402
all 2403
all 2404
all 2405
all 2406
all 2407
all 2408
* 282 5
* 421 5
+ 2410 2411
* 282 17
+ 2413 2364
= 2412 2414
* 429 5
+ 2043 2416
+ 157 159
= 2417 2418
imp 2419 89
imp 2415 2420
imp 2421 89
imp 368 2422
all 2423
all 2424
all 2425
all 2426
all 2427
all 2428
all 2429
= 370 1823
= 337 282
imp 2432 89
all 2433
imp 2434 89
imp 353 656
imp 2436 89
imp 2437 89
imp 349 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
* 271 280
* 272 273
+ 2445 51
= 2444 2446
* 292 17
+ 2033 51
= 2448 2449
imp 2447 2450
+ 2364 428
* 272 282
+ 394 2453
= 2452 2454
+ 159 70
* 273 281
* 280 282
+ 2457 2458
= 2456 2459
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 2451 2464
imp 2465 89
imp 2466 89
imp 115 2467
imp 2468 89
imp 2469 89
imp 2443 2470
imp 2471 89
imp 2472 89
imp 2431 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 750 2511
all 2512
imp 518 354
imp 2514 89
imp 2515 89
imp 2435 2516
imp 2517 89
imp 2518 89
imp 349 2519
imp 2520 89
imp 2443 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
= 1 5
imp 115 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
* 17 292
* 123 138
+ 2538 51
= 2537 2539
imp 2450 2540
all 2541
all 2542
all 2543
all 2544
all 2545
all 2546
* 281 138
* 282 292
+ 2549 51
= 2548 2550
* 2365 281
* 281 5
+ 2553 282
* 292 2554
+ 2555 51
= 2552 2556
imp 2551 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
+ 69 1
= 2567 123
imp 2568 89
imp 1172 2569
imp 2570 89
* 2365 17
* 292 1
+ 2572 2573
* 292 123
+ 2575 157
= 2574 2576
* 2554 17
* 281 1
+ 2578 2579
* 281 123
+ 2581 2413
= 2580 2582
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2571 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
all 2593
all 2594
= 337 292
imp 2596 89
all 2597
imp 2598 89
imp 345 89
imp 349 2600
imp 2601 89
imp 2602 89
imp 2111 2603
imp 2604 89
imp 2605 89
imp 2599 2606
imp 2607 89
= 17 123
* 619 369
* 271 621
+ 2611 51
= 2610 2612
* 138 281
* 292 282
+ 2615 51
= 2614 2616
imp 2613 2617
+ 157 2575
* 619 280
* 271 1
+ 2620 2621
= 2619 2622
+ 2413 2581
* 621 280
* 369 1
+ 2625 2626
= 2624 2627
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 2618 2632
imp 2633 89
imp 2634 89
imp 2609 2635
imp 2636 89
imp 2637 89
imp 2608 2638
imp 2639 89
imp 349 89
imp 345 2641
imp 2642 89
imp 2643 89
imp 2599 2644
imp 2645 89
imp 2646 89
imp 2111 2647
imp 2648 89
= 123 17
* 369 272
* 370 271
+ 2652 51
= 2651 2653
imp 2654 2551
* 369 273
* 370 280
+ 2656 2657
= 2582 2658
* 271 273
* 272 280
+ 2660 2661
= 2576 2662
imp 2663 89
imp 2659 2664
imp 2665 89
imp 2666 89
imp 2655 2667
imp 2668 89
imp 2669 89
imp 2650 2670
imp 2671 89
imp 2672 89
imp 2649 2673
imp 2674 89
imp 2640 2675
imp 514 2676
all 2677
all 2678
all 2679
all 2680
all 2681
all 2682
all 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
= 369 1823
imp 2692 2473
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2511 2730
imp 875 2731
all 2732
all 2733
* 1301 5
s 2735
= 924 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 138
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
= 776 280
imp 2750 89
all 2751
imp 2752 89
imp 2753 877
all 2754
all 2755
all 2756
imp 2757 89
imp 2749 2758
imp 2759 89
imp 2760 89
imp 791 2761
imp 2762 89
imp 2763 89
imp 774 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 2730
all 2773
all 2774
all 2775
+ 580 479
* 2777 2777
+ 2778 580
+ 551 2779
* 2780 2780
+ 2781 551
+ 2782 376
* 2783 2783
+ 2784 2782
+ 382 569
* 2786 2786
+ 2787 382
+ 2785 2788
* 2789 2789
+ 2790 2785
s 2791
+ 2792 1
= 2793 938
imp 2794 89
all 2795
imp 2796 89
+ 943 2791
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 960
imp 2806 89
imp 2807 89
imp 936 2808
imp 2809 89
imp 2810 89
imp 922 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 2472
all 2826
all 2827
all 2828
all 2829
all 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
all 2837
imp 2571 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 518 2844
all 2845
all 2846
+ 2413 292
= 337 2848
imp 2849 89
all 2850
imp 2851 89
imp 349 656
imp 2853 89
imp 2854 89
imp 2111 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 518 2860
imp 2649 2861
all 2862
all 2863
all 2864
all 2865
all 2866
all 2867
all 2868
all 2869
= 8 281
imp 2871 89
all 2872
imp 2873 89
imp 2825 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2874 2892
imp 2443 2893
all 2894
all 2895
all 2896
all 2897
all 2898
all 2899
all 2900
imp 2443 2892
all 2902
all 2903
all 2904
all 2905
all 2906
all 2907
= 337 549
imp 2909 89
all 2910
imp 2911 89
= 337 580
imp 2913 89
all 2914
imp 2915 89
= 337 369
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 483 2921
imp 2922 89
imp 2923 89
imp 2916 2924
imp 2925 89
imp 2926 89
imp 2912 2927
imp 2928 89
+ 369 1
= 2930 542
imp 2931 89
all 2932
imp 2933 89
+ 540 541
* 2935 2935
+ 2936 540
+ 530 2937
* 2938 2938
+ 2939 530
+ 549 550
* 2941 2941
+ 2942 549
+ 542 2943
* 2944 2944
+ 2945 542
+ 2940 2946
* 2947 2947
+ 2948 2940
+ 2949 2785
* 2950 2950
+ 2951 2949
s 2952
+ 2953 1
= 2954 938
imp 2955 89
all 2956
imp 2957 89
+ 943 2952
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 960
imp 2967 89
imp 2968 89
imp 936 2969
imp 2970 89
imp 2971 89
imp 922 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
+ 2949 2788
* 2987 2987
+ 2988 2949
s 2989
+ 2990 1
= 2991 938
imp 2992 89
all 2993
imp 2994 89
+ 943 2989
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 3003 960
imp 3004 89
imp 3005 89
imp 936 3006
imp 3007 89
imp 3008 89
imp 922 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 302
imp 2986 3024
imp 2934 3025
imp 2929 3026
all 3027
all 3028
all 3029
all 3030
all 3031
all 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
all 3039
all 3040
all 3041
all 3042
all 3043
all 3044
all 3045
imp 2929 3025
all 3047
all 3048
all 3049
all 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
+ 0 0
* 3066 3066
+ 3067 0
+ 51 3068
* 3069 3069
+ 3070 51
+ 51 373
* 3072 3072
+ 3073 51
+ 3071 3074
* 3075 3075
+ 3076 3071
+ 3077 2788
* 3078 3078
+ 3079 3077
s 3080
+ 3081 1
= 3082 938
imp 3083 89
all 3084
imp 3085 89
+ 943 3080
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 960
imp 3095 89
imp 3096 89
imp 936 3097
imp 3098 89
imp 3099 89
imp 922 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
* 408 5
= 281 3115
* 249 5
= 282 3117
* 17 408
* 138 249
+ 3120 51
= 3119 3121
* 292 249
* 123 408
+ 3124 51
= 3123 3125
* 17 281
* 138 282
+ 3128 5
= 3127 3129
* 123 281
+ 3131 5
= 2615 3132
imp 3133 89
imp 3130 3134
imp 3135 89
imp 3136 89
imp 3126 3137
imp 3138 89
imp 3139 89
imp 3122 3140
imp 3141 89
imp 3142 89
imp 3118 3143
imp 3144 89
imp 3145 89
imp 3116 3146
imp 3147 89
imp 3148 89
imp 2450 3149
imp 3150 89
imp 3114 3151
all 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
= 8 0
imp 3161 89
all 3162
imp 3163 89
imp 3164 202
all 3165
= 993 18
imp 3167 89
all 3168
imp 3169 89
= 993 5
imp 3171 89
all 3172
imp 3173 89
imp 3170 3174
imp 997 3175
all 3176
all 3177
all 3178
= 70 280
imp 3180 89
all 3181
imp 3182 89
= 70 281
imp 3184 89
all 3185
imp 3186 89
= 59 273
imp 3188 89
all 3189
imp 3190 89
= 59 280
imp 3192 89
all 3193
imp 3194 89
imp 3195 1165
imp 3191 3196
all 3197
imp 3198 89
imp 3187 3199
imp 3200 89
imp 3201 89
imp 3183 3202
imp 3203 89
imp 3114 3204
all 3205
all 3206
all 3207
all 3208
all 3209
all 3210
all 3211
all 3212
= 9 7
all 3214
all 3215
+ 5 204
= 9 3217
all 3218
all 3219
+ 124 993
= 3221 69
* 775 204
= 3223 1156
imp 3222 3224
imp 3224 3222
imp 3226 89
imp 3225 3227
imp 3228 89
all 3229
all 3230
all 3231
all 3232
imp 3233 89
imp 3220 3234
imp 3235 89
imp 3236 89
imp 3216 3237
imp 3238 89
imp 3239 89
imp 3213 3240
imp 3241 89
imp 3242 89
imp 3160 3243
imp 3244 89
imp 3245 89
imp 3065 3246
imp 3247 89
imp 3248 89
imp 2908 3249
imp 3250 89
imp 3251 89
imp 2838 3252
imp 3253 89
imp 3254 89
imp 2347 3255
imp 3256 89
imp 3257 89
imp 2225 3258
imp 3259 89
imp 3260 89
imp 1648 3261
imp 3262 89
imp 3263 89
imp 979 3264
imp 3265 89
imp 3266 89
imp 726 3267
imp 3268 89
imp 3269 89
imp 478 3270
imp 3271 89
hyp
mp 336 3273 3273
mp 478 3273 3273
mp 726 3273 3273
mp 979 3273 3273
mp 1648 3273 3273
mp 2225 3273 3273
mp 2347 3273 3273
mp 2838 3273 3273
mp 2908 3273 3273
mp 3065 3273 3273
mp 3160 3273 3273
mp 3213 3273 3273
mp 3216 3273 3273
mp 3220 3273 3273
mp 3233 3287 3273
intro 3288
mp 3236 3286 3289
intro 3290
mp 3239 3285 3291
intro 3292
mp 3242 3284 3293
intro 3294
mp 3245 3283 3295
intro 3296
mp 3248 3282 3297
intro 3298
mp 3251 3281 3299
intro 3300
mp 3254 3280 3301
intro 3302
mp 3257 3279 3303
intro 3304
mp 3260 3278 3305
intro 3306
mp 3263 3277 3307
intro 3308
mp 3266 3276 3309
intro 3310
mp 3269 3275 3311
intro 3312
mp 3272 3274 3313
intro 3314
intro 3315
* 923 6
= 3317 1
s 3221
+ 138 5
+ 3320 2043
s 3321
= 3322 204
refl 3319
law 3324
subst 3323 3221 69 3273 3325
* 1 123
+ 3327 123
+ 1 3328
+ 51 3329
= 1 3322
= 3322 1
+ 3329 51
* 5 138
+ 3334 138
+ 5 3335
+ 3336 51
= 3337 1
+ 51 3328
+ 1 3339
+ 5 337
+ 51 8
= 3341 3342
spec 34 1 3273
spec 33 51 3344
spec 3343 3328 3345
+ 3328 51
+ 1 3347
+ 3335 51
+ 5 3349
= 3350 8
= 3349 1
+ 51 123
+ 3327 3353
+ 3334 337
+ 3334 1
+ 51 3356
= 3355 3357
+ 2537 8
+ 2537 1
+ 5 3360
= 3359 3361
all 3362
spec 34 3327 3273
spec 3363 51 3364
spec 3358 123 3365
+ 123 51
+ 3327 3367
+ 138 51
+ 3334 3369
= 3370 3356
+ 1 138
= 139 3372
spec 15 123 3273
spec 3373 51 3374
refl 3368
law 3376
subst 3371 3367 3353 3375 3377
+ 3335 1
+ 3334 139
= 3379 3380
+ 2537 5
+ 3382 1
= 3383 3359
all 3384
spec 23 3327 3273
spec 3385 123 3386
spec 3381 51 3387
subst 3352 3368 3354 3378 3388
subst 3352 3354 3339 3366 3389
refl 3348
law 3391
subst 3351 3347 3339 3390 3392
+ 3336 1
+ 5 3379
= 3394 3395
spec 23 1 3273
spec 22 3328 3397
spec 3396 51 3398
subst 3338 3348 3340 3393 3399
subst 3338 3340 3330 3346 3400
s 3329
= 1 3337
+ 3329 0
s 3404
+ 3336 0
s 3406
= 3407 204
add0 3329
law 3409
refl 3405
law 3411
subst 3408 3404 3329 3410 3412
addS 3329 0
law 3414
subst 3338 3405 3402 3413 3415
refl 3333
law 3417
subst 3403 3333 3402 3416 3418
= 3321 1
+ 1 123
+ 3421 3327
+ 5 138
+ 3423 3334
= 3424 1
+ 123 3327
+ 1 3426
+ 138 3334
+ 5 3428
= 3429 8
spec 3373 3327 3374
refl 3427
law 3432
subst 3430 3426 3328 3431 3433
+ 3423 1
+ 5 139
= 3435 3436
spec 22 123 3397
spec 3437 3327 3438
subst 3425 3427 3329 3434 3439
+ 3421 993
+ 3423 2043
= 3442 3435
* 1 138
= 428 3444
spec 66 123 3273
spec 3445 1 3446
refl 3441
law 3448
subst 3443 993 3327 3447 3449
+ 1 2043
= 3321 3451
spec 3373 1 3374
refl 3221
law 3454
subst 3452 124 3421 3453 3455
subst 3420 3441 3422 3450 3456
subst 3420 3422 3329 3440 3457
subst 3323 3221 3329 3458 3325
subst 3332 3402 3333 3419 3459
subst 3332 3333 3330 3401 3460
subst 3331 3319 3330 3461 3325
* 3353 337
+ 51 138
+ 51 5
* 3464 3465
= 3466 1
+ 337 3328
+ 3465 1
= 3469 3342
all 3470
spec 23 51 3273
spec 3471 1 3472
spec 3470 3328 3473
* 51 337
* 123 337
+ 3475 3476
* 51 3465
* 138 3465
+ 3478 3479
= 3480 1
+ 337 3476
+ 3465 3479
= 3483 3469
= 3479 1
* 123 51
+ 3486 993
* 138 51
+ 3488 2043
= 3489 1
+ 123 993
+ 138 2043
= 3492 139
refl 3491
law 3494
subst 3493 993 3327 3447 3495
= 3489 3451
spec 53 123 3273
refl 3487
law 3499
subst 3497 3486 123 3498 3500
subst 3490 3491 3426 3496 3501
* 138 337
+ 3488 428
= 3503 3504
* 292 8
+ 2364 2573
= 3506 3507
all 3508
spec 74 123 3273
spec 3509 51 3510
spec 3505 1 3511
subst 3485 3487 3426 3502 3512
subst 3485 3426 3328 3431 3513
refl 3482
law 3515
subst 3484 3476 3328 3514 3516
+ 1 3479
= 3480 3518
= 3478 1
* 51 51
+ 3521 55
+ 3521 777
= 3523 1
+ 51 55
+ 51 777
= 3526 337
spec 56 1 3273
refl 3525
law 3529
subst 3527 55 1 3528 3530
+ 1 777
= 3523 3532
spec 56 51 3273
refl 3522
law 3535
subst 3533 3521 51 3534 3536
subst 3524 3525 337 3531 3537
= 3475 3522
* 51 8
+ 777 55
= 3540 3541
all 3542
spec 74 51 3273
spec 3543 51 3544
spec 3539 1 3545
subst 3520 3522 337 3538 3546
refl 3477
law 3548
subst 3519 3475 337 3547 3549
subst 3481 3482 3468 3517 3550
* 3464 1
+ 55 428
= 3552 3553
* 3465 1
+ 55 59
= 3555 3556
all 3557
spec 80 51 3273
spec 3558 123 3559
spec 3554 337 3560
subst 3467 3477 3468 3551 3561
subst 3467 3468 3330 3474 3562
* 3353 204
* 3464 6
= 3565 3552
= 6 1
+ 1 51
spec 15 1 3273
spec 14 51 3569
+ 5 51
= 1 3571
= 3571 1
+ 1 0
s 3574
+ 5 0
s 3576
= 3577 204
add0 1
law 3579
refl 3575
law 3581
subst 3578 3574 1 3580 3582
addS 1 0
law 3584
subst 3573 3575 204 3583 3585
refl 3568
law 3587
subst 3572 3568 204 3586 3588
subst 3567 3568 337 3570 3589
refl 3564
law 3591
subst 3566 204 337 3590 3592
* 1 6
= 3317 3594
= 923 1
= 1 3369
= 3369 1
+ 123 0
s 3599
+ 138 0
s 3601
= 3602 204
add0 123
law 3604
refl 3600
law 3606
subst 3603 3599 123 3605 3607
addS 123 0
law 3609
subst 3598 3600 775 3608 3610
refl 3367
law 3612
subst 3597 3367 775 3611 3613
subst 3596 3367 3353 3375 3614
refl 3223
law 3616
subst 3595 775 3353 3615 3617
subst 3318 3564 3463 3593 3618
subst 3318 3463 3330 3563 3619
subst 3318 3330 3319 3462 3620
subst 3318 3319 1156 3326 3621
intro 3622
mp 3225 3273 3623
+ 51 3221
+ 51 69
= 3625 3626
+ 1 3321
+ 1 1102
= 3628 3629
= 3321 1102
imp 3630 3631
+ 292 17
+ 3633 2448
+ 1 3634
= 3635 13
= 3634 5
imp 3636 3637
all 3638
spec 46 3221 3273
spec 3639 69 3640
spec 3632 51 3641
+ 51 3321
= 3643 1
s 1102
= 3645 1
* 5 17
+ 51 3647
+ 51 1102
= 1 3649
= 3649 337
= 993 3327
spec 66 17 3273
spec 3652 5 3653
refl 3626
law 3655
subst 3651 69 3647 3654 3656
subst 3650 3626 3648 3657 3656
+ 3647 51
* 17 123
+ 3660 1
+ 1 3660
= 3661 3662
spec 15 3647 3273
spec 3663 51 3664
s 3647
+ 3660 51
= 1 3667
= 3667 1
+ 3647 0
s 3670
+ 3660 0
s 3672
= 3673 204
add0 3647
law 3675
refl 3671
law 3677
subst 3674 3670 3647 3676 3678
addS 3647 0
law 3680
subst 3669 3671 3666 3679 3681
refl 3659
law 3683
subst 3668 3659 3666 3682 3684
= 3645 204
refl 1156
law 3687
subst 3686 69 3647 3654 3688
subst 3646 3666 3659 3685 3689
subst 3646 3659 3648 3665 3690
subst 3646 3648 3626 3658 3691
subst 3318 1156 3626 3692 3273
= 1 3317
subst 3694 3223 3330 3620 3617
= 3643 337
refl 3625
law 3697
subst 3696 3221 3329 3458 3698
subst 3644 3330 3223 3695 3699
subst 3644 3223 3626 3693 3700
mp 3627 3642 3701
intro 3702
mp 3226 3624 3703
intro 3704
gen 3705
gen 3706
gen 3707
gen 3708
mp 3233 3316 3709
intro 3710
s 18
= 3712 1
+ 51 13
+ 17 6
= 1 3715
= 3715 1
+ 17 3465
= 3718 1
+ 51 18
= 3720 337
= 25 42
spec 15 5 3273
spec 3722 1 3723
refl 3342
law 3725
subst 3721 8 13 3724 3726
+ 17 337
+ 51 25
= 3728 3729
+ 123 8
+ 5 124
= 3731 3732
all 3733
spec 34 5 3273
spec 3734 51 3735
spec 3730 1 3736
subst 3719 3342 3714 3727 3737
= 3715 25
refl 3217
law 3740
subst 3739 204 337 3590 3741
subst 3717 3341 3714 3738 3742
subst 3716 3217 3714 3743 3741
+ 13 51
+ 5 17
+ 3746 51
= 3747 1
+ 1 3465
spec 3343 5 3345
+ 1 3571
+ 17 51
+ 5 3752
= 3753 8
spec 3722 51 3723
refl 3751
law 3756
subst 3754 3571 3465 3755 3757
+ 3746 1
= 3759 31
spec 22 5 3397
spec 3760 51 3761
subst 3748 3751 3749 3758 3762
subst 3748 3749 3714 3750 3763
s 13
= 1 3747
+ 13 0
s 3767
+ 3746 0
s 3769
= 3770 204
add0 13
law 3772
refl 3768
law 3774
subst 3771 3767 13 3773 3775
addS 13 0
law 3777
subst 3748 3768 3765 3776 3778
refl 3745
law 3780
subst 3766 3745 3765 3779 3781
= 3712 204
refl 9
law 3784
subst 3783 8 13 3724 3785
subst 3713 3765 3745 3782 3786
subst 3713 3745 3714 3764 3787
subst 3713 3714 3217 3744 3788
gen 3789
gen 3790
mp 3220 3711 3791
intro 3792
+ 179 5
= 1 3794
= 3794 1
+ 51 17
+ 3797 5
= 3798 1
+ 3797 1
= 3800 3729
spec 3471 5 3472
spec 3801 1 3802
subst 3799 3342 3714 3727 3803
= 3794 13
= 179 1
= 1 3752
= 3752 1
+ 17 0
s 3809
= 3810 204
add0 5
law 3812
refl 3577
law 3814
subst 3811 3576 5 3813 3815
addS 5 0
law 3817
subst 3808 3577 6 3816 3818
refl 3571
law 3820
subst 3807 3571 6 3819 3821
subst 3806 3571 3465 3755 3822
refl 7
law 3824
subst 3805 6 3465 3823 3825
subst 3796 3469 3714 3804 3826
subst 3795 7 3714 3827 3825
subst 3713 3714 7 3828 3788
gen 3829
gen 3830
mp 3216 3793 3831
intro 3832
* 5 408
= 3834 281
spec 3181 408 3273
* 17 564
= 3837 1
= 1 280
refl 281
law 3840
subst 3839 281 3115 3273 3841
* 5 292
+ 3334 3843
* 564 17
= 1 3845
= 3845 1
+ 138 292
* 3848 5
* 637 17
= 3850 1
+ 2043 2364
+ 2448 2413
= 3853 1
+ 3334 2364
+ 2537 2413
= 3856 3360
* 1 282
= 420 3858
spec 66 292 3273
spec 3859 5 3860
refl 3855
law 3862
subst 3857 2364 3843 3861 3863
+ 1 2413
= 3853 3865
* 1 292
= 2573 3867
spec 66 138 3273
spec 3868 5 3869
refl 3852
law 3871
subst 3866 2043 3334 3870 3872
subst 3854 3855 3844 3864 3873
* 637 1
+ 2573 420
= 3875 3876
+ 282 5
* 3878 1
+ 420 59
= 3879 3880
all 3881
spec 80 138 3273
spec 3882 292 3883
spec 3877 5 3884
subst 3851 3852 3844 3874 3885
* 1 17
= 3845 3887
+ 282 1
+ 1 282
= 3889 3890
spec 15 292 3273
spec 3891 138 3892
refl 3115
law 3894
subst 3888 408 3848 3893 3895
subst 3847 3849 3844 3886 3896
subst 3846 3115 3844 3897 3895
* 5 3848
+ 292 1
* 17 3900
+ 2537 70
= 3901 3902
* 123 8
+ 159 993
= 3904 3905
all 3906
spec 74 5 3273
spec 3907 138 3908
spec 3903 292 3909
= 3837 70
refl 3834
law 3912
subst 3911 408 3848 3893 3913
subst 3838 3899 3844 3910 3914
subst 3838 3844 3115 3898 3915
subst 3838 3115 281 3842 3916
mp 3835 3836 3917
intro 3918
mp 3183 3273 3919
* 5 249
= 3921 282
spec 3185 249 3273
* 17 227
= 3924 1
= 1 281
refl 282
law 3927
subst 3926 282 3117 3273 3928
* 5 123
+ 3647 3930
* 227 17
= 1 3932
= 3932 1
* 643 5
* 1990 17
= 3936 1
+ 69 159
+ 1102 157
= 3939 1
+ 3647 159
+ 3660 157
= 3942 3661
spec 3445 5 3446
refl 3941
law 3945
subst 3943 159 3930 3944 3946
+ 1 157
= 3939 3948
refl 3938
law 3950
subst 3949 69 3647 3654 3951
subst 3940 3941 3931 3947 3952
* 1990 1
+ 993 428
= 3954 3955
* 3320 1
+ 428 59
= 3957 3958
all 3959
spec 80 17 3273
spec 3960 123 3961
spec 3956 5 3962
subst 3937 3938 3931 3953 3963
= 3932 3887
spec 3373 17 3374
refl 3117
law 3967
subst 3965 249 643 3966 3968
subst 3934 3935 3931 3964 3969
subst 3933 3117 3931 3970 3968
* 5 643
* 17 124
+ 3660 70
= 3973 3974
spec 3907 17 3908
spec 3975 123 3976
= 3924 70
refl 3921
law 3979
subst 3978 249 643 3966 3980
subst 3925 3972 3931 3977 3981
subst 3925 3931 3117 3971 3982
subst 3925 3117 282 3929 3983
mp 3922 3923 3984
intro 3985
mp 3187 3273 3986
* 282 280
+ 3988 123
= 59 3989
imp 3990 89
all 3991
imp 3992 89
= 59 3988
imp 3994 89
all 3995
imp 3996 89
* 281 273
= 70 3998
imp 3999 89
all 4000
imp 4001 89
+ 3998 5
= 70 4003
imp 4004 89
all 4005
imp 4006 89
= 70 5
imp 4008 89
all 4009
imp 4010 89
imp 4007 4011
imp 4002 4012
* 292 281
spec 3178 1 3273
spec 3177 4014 4015
spec 4013 17 4016
* 281 292
* 280 1
* 1 280
= 4019 4020
spec 66 281 3273
spec 4021 292 4022
= 70 273
imp 4024 89
all 4025
imp 4026 89
= 70 1959
imp 4028 89
all 4029
imp 4030 89
imp 4027 4031
spec 1004 1 3273
spec 1003 281 4033
spec 4032 292 4034
mp 3195 4035 3273
subst 4011 4018 4014 4023 4036
mp 3997 4017 4037
* 123 280
+ 4014 17
* 280 123
* 273 1
* 1 273
= 4042 4043
spec 66 280 3273
spec 4044 123 4045
= 70 272
imp 4047 89
all 4048
imp 4049 89
* 272 5
= 70 4051
imp 4052 89
all 4053
imp 4054 89
imp 4050 4055
spec 1003 280 4033
spec 4056 123 4057
mp 3191 4058 3273
subst 4011 4041 4039 4046 4059
subst 4011 4039 4040 3273 4060
mp 3993 4038 4061
intro 4062
intro 4063
gen 4064
mp 3198 3987 4065
intro 4066
mp 3201 3920 4067
intro 4068
intro 4069
mp 3133 3273 3273
intro 4071
intro 4072
mp 3135 3273 4073
intro 4074
dne 4075
mp 3133 4070 4076
intro 4077
mp 3130 3273 3273
intro 4079
intro 4080
mp 3135 3273 4081
intro 4082
dne 4083
mp 3130 4078 4084
intro 4085
mp 3136 3273 3273
intro 4087
intro 4088
mp 3138 3273 4089
intro 4090
dne 4091
mp 3136 4086 4092
intro 4093
mp 3126 3273 3273
intro 4095
intro 4096
mp 3138 3273 4097
intro 4098
dne 4099
mp 3126 4094 4100
intro 4101
mp 3139 3273 3273
intro 4103
intro 4104
mp 3141 3273 4105
intro 4106
dne 4107
mp 3139 4102 4108
intro 4109
mp 3122 3273 3273
intro 4111
intro 4112
mp 3141 3273 4113
intro 4114
dne 4115
mp 3122 4110 4116
intro 4117
mp 3142 3273 3273
intro 4119
intro 4120
mp 3144 3273 4121
intro 4122
dne 4123
mp 3142 4118 4124
intro 4125
mp 3118 3273 3273
intro 4127
intro 4128
mp 3144 3273 4129
intro 4130
dne 4131
mp 3118 4126 4132
intro 4133
mp 3145 3273 3273
intro 4135
intro 4136
mp 3147 3273 4137
intro 4138
dne 4139
mp 3145 4134 4140
intro 4141
mp 3116 3273 3273
intro 4143
intro 4144
mp 3147 3273 4145
intro 4146
dne 4147
mp 3116 4142 4148
intro 4149
mp 3148 3273 3273
intro 4151
intro 4152
mp 3150 3273 4153
intro 4154
dne 4155
mp 3148 4150 4156
intro 4157
mp 2450 3273 3273
intro 4159
intro 4160
mp 3150 3273 4161
intro 4162
dne 4163
mp 2450 4158 4164
intro 4165
+ 51 1811
* 4167 4167
+ 4168 51
+ 3071 4169
* 4170 4170
+ 4171 3071
+ 281 292
* 4173 4173
+ 4174 281
+ 280 4175
* 4176 4176
+ 4177 280
+ 279 4178
* 4179 4179
+ 4180 279
+ 4172 4181
* 4182 4182
+ 4183 4172
s 4184
+ 4185 1
= 4186 938
imp 4187 89
all 4188
imp 4189 89
+ 943 4184
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 960
imp 4199 89
imp 4200 89
imp 936 4201
imp 4202 89
imp 4203 89
imp 922 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
= 280 3845
= 281 3932
* 123 564
* 292 227
+ 4222 51
= 4221 4223
* 282 227
* 138 564
+ 4226 51
= 4225 4227
= 4039 4040
* 282 281
* 138 280
+ 4231 17
= 4230 4232
imp 4233 89
imp 4229 4234
imp 4235 89
imp 4236 89
imp 4228 4237
imp 4238 89
imp 4239 89
imp 4224 4240
imp 4241 89
imp 4242 89
imp 4220 4243
imp 4244 89
imp 4245 89
imp 4219 4246
imp 4247 89
imp 4248 89
imp 2397 4249
imp 4250 89
imp 4218 4251
+ 51 2059
* 4253 4253
+ 4254 51
+ 3071 4255
* 4256 4256
+ 4257 3071
+ 273 566
* 4259 4259
+ 4260 273
+ 2071 4261
* 4262 4262
+ 4263 2071
+ 4258 4264
* 4265 4265
+ 4266 4258
s 4267
+ 4268 1
= 4269 938
imp 4270 89
all 4271
imp 4272 89
+ 943 4267
= 17 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
imp 4281 960
imp 4282 89
imp 4283 89
imp 936 4284
imp 4285 89
imp 4286 89
imp 922 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 283 5
= 273 4302
= 280 3115
* 138 283
* 282 408
+ 4306 51
= 4305 4307
* 281 408
* 292 283
+ 4310 51
= 4309 4311
* 138 273
+ 3988 5
= 4313 4314
* 281 280
* 292 273
+ 4317 5
= 4316 4318
imp 4319 89
imp 4315 4320
imp 4321 89
imp 4322 89
imp 4312 4323
imp 4324 89
imp 4325 89
imp 4308 4326
imp 4327 89
imp 4328 89
imp 4304 4329
imp 4330 89
imp 4331 89
imp 4303 4332
imp 4333 89
imp 4334 89
imp 2551 4335
imp 4336 89
imp 4301 4337
all 4338
+ 51 2779
* 4340 4340
+ 4341 51
+ 3071 4342
* 4343 4343
+ 4344 3071
+ 376 569
* 4346 4346
+ 4347 376
+ 4345 4348
* 4349 4349
+ 4350 4345
s 4351
+ 4352 1
= 4353 938
imp 4354 89
all 4355
imp 4356 89
+ 943 4351
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 960
imp 4366 89
imp 4367 89
imp 936 4368
imp 4369 89
imp 4370 89
imp 922 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
* 280 17
* 281 282
+ 4387 51
= 4386 4388
* 2072 5
= 272 4390
+ 282 17
* 4392 5
= 273 4393
* 17 2072
* 281 4392
+ 4396 51
= 4395 4397
* 280 4392
* 282 2072
+ 4400 51
= 4399 4401
* 17 272
= 4403 4003
* 280 273
* 282 272
+ 4406 5
= 4405 4407
imp 4408 89
imp 4404 4409
imp 4410 89
imp 4411 89
imp 4402 4412
imp 4413 89
imp 4414 89
imp 4398 4415
imp 4416 89
imp 4417 89
imp 4394 4418
imp 4419 89
imp 4420 89
imp 4391 4421
imp 4422 89
imp 4423 89
imp 4389 4424
imp 4425 89
imp 4385 4426
all 4427
all 4428
+ 51 1805
* 4430 4430
+ 4431 51
+ 3071 4432
* 4433 4433
+ 4434 3071
+ 369 280
* 4436 4436
+ 4437 369
+ 479 4438
* 4439 4439
+ 4440 479
+ 4441 569
* 4442 4442
+ 4443 4441
+ 4435 4444
* 4445 4445
+ 4446 4435
s 4447
+ 4448 1
= 4449 938
imp 4450 89
all 4451
imp 4452 89
+ 943 4447
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
imp 4461 960
imp 4462 89
imp 4463 89
imp 936 4464
imp 4465 89
imp 4466 89
imp 922 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
* 273 17
+ 4041 51
= 4482 4483
* 377 5
= 271 4485
= 272 3117
* 17 377
* 280 249
+ 4489 51
= 4488 4490
* 273 249
* 123 377
+ 4493 51
= 4492 4494
* 17 271
* 280 272
+ 4497 5
= 4496 4498
* 273 272
* 123 271
+ 4501 5
= 4500 4502
imp 4503 89
imp 4499 4504
imp 4505 89
imp 4506 89
imp 4495 4507
imp 4508 89
imp 4509 89
imp 4491 4510
imp 4511 89
imp 4512 89
imp 4487 4513
imp 4514 89
imp 4515 89
imp 4486 4516
imp 4517 89
imp 4518 89
imp 4484 4519
imp 4520 89
imp 4481 4521
all 4522
all 4523
all 4524
+ 51 554
* 4526 4526
+ 4527 51
+ 3071 4528
* 4529 4529
+ 4530 3071
+ 580 379
* 4532 4532
+ 4533 580
+ 4534 569
* 4535 4535
+ 4536 4534
+ 4531 4537
* 4538 4538
+ 4539 4531
s 4540
+ 4541 1
= 4542 938
imp 4543 89
all 4544
imp 4545 89
+ 943 4540
= 17 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4546 4552
imp 4553 89
imp 4554 960
imp 4555 89
imp 4556 89
imp 936 4557
imp 4558 89
imp 4559 89
imp 922 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
* 272 17
= 4575 2449
+ 272 138
* 4577 5
= 370 4578
= 271 3117
* 17 4577
= 4581 3121
* 272 249
* 123 4577
+ 4584 51
= 4583 4585
* 17 370
* 138 271
+ 4588 5
= 4587 4589
* 272 271
* 123 370
+ 4592 5
= 4591 4593
imp 4594 89
imp 4590 4595
imp 4596 89
imp 4597 89
imp 4586 4598
imp 4599 89
imp 4600 89
imp 4582 4601
imp 4602 89
imp 4603 89
imp 4580 4604
imp 4605 89
imp 4606 89
imp 4579 4607
imp 4608 89
imp 4609 89
imp 4576 4610
imp 4611 89
imp 4574 4612
all 4613
all 4614
all 4615
all 4616
+ 51 2943
* 4618 4618
+ 4619 51
+ 3071 4620
* 4621 4621
+ 4622 3071
+ 4623 2788
* 4624 4624
+ 4625 4623
s 4626
+ 4627 1
= 4628 938
imp 4629 89
all 4630
imp 4631 89
+ 943 4626
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 960
imp 4641 89
imp 4642 89
imp 936 4643
imp 4644 89
imp 4645 89
imp 922 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
= 369 3115
= 370 3117
* 17 369
* 138 370
+ 4664 5
= 4663 4665
* 292 370
* 123 369
+ 4668 5
= 4667 4669
imp 4670 89
imp 4666 4671
imp 4672 89
imp 4673 89
imp 3126 4674
imp 4675 89
imp 4676 89
imp 3122 4677
imp 4678 89
imp 4679 89
imp 4662 4680
imp 4681 89
imp 4682 89
imp 4661 4683
imp 4684 89
imp 4685 89
imp 2450 4686
imp 4687 89
imp 4660 4688
all 4689
all 4690
all 4691
all 4692
all 4693
+ 542 271
* 4695 4695
+ 4696 542
+ 51 4697
* 4698 4698
+ 4699 51
+ 3071 4700
* 4701 4701
+ 4702 3071
+ 4703 2788
* 4704 4704
+ 4705 4703
s 4706
+ 4707 1
= 4708 938
imp 4709 89
all 4710
imp 4711 89
+ 943 4706
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 960
imp 4721 89
imp 4722 89
imp 936 4723
imp 4724 89
imp 4725 89
imp 922 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 479 3115
* 17 479
= 4742 3129
* 123 479
+ 4744 5
= 2615 4745
imp 4746 89
imp 4743 4747
imp 4748 89
imp 4749 89
imp 3126 4750
imp 4751 89
imp 4752 89
imp 3122 4753
imp 4754 89
imp 4755 89
imp 3118 4756
imp 4757 89
imp 4758 89
imp 4741 4759
imp 4760 89
imp 4761 89
imp 2450 4762
imp 4763 89
imp 4740 4764
all 4765
all 4766
all 4767
all 4768
all 4769
all 4770
spec 3159 281 3273
spec 4771 282 4772
spec 4694 292 4773
spec 4617 138 4774
spec 4525 123 4775
spec 4429 17 4776
spec 4339 5 4777
spec 4252 1 4778
mp 3114 4779 3273
mp 3151 4166 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
gen 4787
gen 4788
gen 4789
mp 3213 3833 4790
intro 4791
= 428 17
imp 4793 89
all 4794
imp 4795 89
= 428 249
imp 4797 89
all 4798
= 2573 123
imp 4800 89
all 4801
imp 4802 89
+ 227 1
= 4804 138
imp 4805 89
all 4806
imp 4807 89
= 17 0
= 420 5
imp 4810 89
all 4811
imp 4812 89
= 1 123
refl 17
law 4815
subst 4814 17 0 3273 4816
spec 92 138 3273
subst 4813 0 17 4817 4818
intro 4819
= 124 0
imp 4821 89
all 4822
imp 4823 89
spec 3165 17 3273
+ 1990 1
+ 0 138
= 4826 4827
imp 4828 89
all 4829
imp 4830 89
+ 3320 1
+ 0 5
= 4832 4833
imp 4834 89
all 4835
imp 4836 89
= 139 0
imp 4838 89
all 4839
imp 4840 89
imp 4837 4841
+ 1221 1
= 4843 18
imp 4844 89
all 4845
imp 4846 89
= 3900 17
imp 4848 89
all 4849
imp 4850 89
imp 4847 4851
all 4852
spec 177 17 3273
spec 4853 0 4854
spec 4842 123 4855
= 4804 4827
imp 4857 89
all 4858
imp 4859 89
= 4826 227
imp 4861 89
all 4862
imp 4863 89
+ 3848 1
= 4865 408
imp 4866 89
all 4867
imp 4868 89
+ 408 1
= 4870 5
imp 4871 89
all 4872
imp 4873 89
= 4865 5
imp 4875 89
all 4876
imp 4877 89
imp 4874 4878
imp 4869 4879
+ 0 123
+ 637 1
= 4882 17
imp 4883 89
all 4884
imp 4885 89
= 4882 5
imp 4887 89
all 4888
imp 4889 89
imp 119 4890
imp 4886 4891
all 4892
spec 136 643 3273
spec 4893 249 4894
spec 4880 4881 4895
= 643 249
= 1990 1
imp 4898 4878
spec 121 643 3273
spec 4899 249 4900
= 1 227
refl 249
law 4903
subst 4902 249 643 3966 4904
mp 4897 4901 4905
mp 4864 4896 4906
= 139 4827
imp 4908 89
all 4909
imp 4910 89
= 4870 292
imp 4912 89
all 4913
imp 4914 89
= 3900 5
imp 4916 89
all 4917
imp 4918 89
imp 4919 4874
imp 4915 4920
+ 564 1
= 4922 17
imp 4923 89
all 4924
imp 4925 89
= 4922 5
imp 4927 89
all 4928
imp 4929 89
imp 119 4930
imp 4926 4931
all 4932
spec 136 249 3273
spec 4933 123 4934
spec 4921 4881 4935
mp 4808 4936 3273
= 123 4881
= 138 1
imp 4939 4919
spec 121 123 3273
spec 4940 4881 4941
= 1 4827
spec 3 123 3273
refl 4881
law 4945
subst 4943 4881 123 4944 4946
mp 4938 4942 4947
mp 4911 4937 4948
mp 4860 4907 4949
mp 4831 4856 4950
mp 4824 4825 4951
mp 4809 4820 4952
intro 4953
+ 2364 1
= 4955 138
imp 4956 89
all 4957
imp 4958 89
= 4804 2364
imp 4960 89
all 4961
imp 4962 89
= 4870 2413
imp 4964 89
all 4965
imp 4966 89
+ 2413 1
= 4968 5
imp 4969 89
all 4970
imp 4971 89
imp 4972 4874
imp 4967 4973
spec 4933 428 4934
spec 4974 123 4975
= 249 428
= 227 1
imp 4978 4874
spec 121 249 3273
spec 4979 428 4980
= 1 2364
refl 428
law 4983
subst 4982 428 249 3273 4984
mp 4977 4981 4985
mp 4963 4976 4986
+ 2448 1
= 4988 138
imp 4989 89
all 4990
imp 4991 89
= 4955 2448
imp 4993 89
all 4994
imp 4995 89
= 4968 2394
imp 4997 89
all 4998
imp 4999 89
+ 2394 1
= 5001 5
imp 5002 89
all 5003
imp 5004 89
imp 5005 4972
imp 5000 5006
+ 2581 1
= 5008 17
imp 5009 89
all 5010
imp 5011 89
= 5008 5
imp 5013 89
all 5014
imp 5015 89
imp 119 5016
imp 5012 5017
all 5018
spec 136 428 3273
spec 5019 2043 5020
spec 5007 123 5021
= 3900 292
imp 5023 89
all 5024
imp 5025 89
= 3889 282
imp 5027 89
all 5028
imp 5029 89
= 4968 2410
imp 5031 89
all 5032
imp 5033 89
imp 119 5034
imp 5030 5035
+ 281 1
= 5037 281
imp 5038 89
all 5039
imp 5040 89
* 281 17
+ 5042 1
= 5043 2553
imp 5044 89
all 5045
imp 5046 89
imp 119 5047
imp 5041 5048
all 5049
= 628 123
imp 5051 89
all 5052
imp 5053 89
+ 4386 1
= 5055 159
imp 5056 89
all 5057
imp 5058 89
imp 119 5059
imp 5054 5060
all 5061
all 5062
spec 168 138 3273
spec 5063 138 5064
spec 5050 1 5065
spec 5036 5 5066
spec 97 138 3273
mp 5026 5067 5068
imp 1027 1019
spec 217 5 3273
spec 5070 1 5071
mp 211 5072 3273
mp 215 5069 5073
mp 4996 5022 5074
= 2043 123
= 2448 1
imp 5077 5005
spec 121 2043 3273
spec 5078 123 5079
mp 5076 5080 3273
mp 4992 5075 5081
mp 4959 4987 5082
mp 4808 4954 5083
mp 4803 3273 5084
intro 5085
= 420 138
imp 5087 89
all 5088
imp 5089 89
spec 5088 1 3273
+ 138 2573
= 5092 227
+ 1 2410
= 5094 3372
= 2410 138
imp 5095 5096
+ 1 5042
= 5098 13
= 5042 5
imp 5099 5100
all 5101
spec 46 2573 3273
spec 5102 123 5103
spec 5097 138 5104
+ 292 2410
= 5106 1
+ 2448 2573
+ 2394 2410
= 5109 1
* 292 25
* 282 146
= 5112 1
= 5112 420
refl 5111
law 5115
subst 5114 25 5 3273 5116
subst 5113 2364 227 3273 5117
= 1 5112
* 282 124
+ 2394 420
= 5120 5121
* 281 8
+ 2553 2579
= 5123 5124
all 5125
spec 74 292 3273
spec 5126 17 5127
spec 5122 1 5128
subst 5119 5111 5108 5129 5116
subst 5110 5111 227 5118 5130
= 5106 5094
= 1 2394
refl 2448
law 5134
subst 5133 2448 138 3273 5135
refl 5092
law 5137
subst 5132 138 2448 5136 5138
subst 5107 5108 227 5131 5139
mp 5093 5105 5140
mp 4800 5091 5141
intro 5142
mp 5090 3273 5143
intro 5144
gen 5145
mp 118 3273 5146
intro 5147
dne 5148
mp 4803 3273 5149
intro 5150
mp 211 5086 5151
intro 5152
dne 5153
mp 4803 3273 5154
intro 5155
gen 5156
mp 4799 3273 5157
intro 5158
dne 5159
mp 4796 3273 5160
intro 5161
gen 5162
mp 996 3273 5163
intro 5164
dne 5165
intro 5166
intro 5167
gen 5168
gen 5169
gen 5170
mp 3179 4792 5171
intro 5172
spec 225 1 3273
spec 224 0 5174
mp 3164 5175 3273
spec 102 1 3273
mp 102 5176 5177
intro 5178
gen 5179
mp 3166 5173 5180
intro 5181
* 0 0
+ 5183 51
= 3521 5184
imp 5185 2450
* 51 281
* 0 282
+ 5187 5188
= 2452 5189
* 0 281
* 51 282
+ 5191 5192
= 2456 5193
imp 5194 89
imp 5190 5195
imp 5196 89
imp 5197 89
imp 5186 5198
imp 5199 89
imp 5200 89
imp 115 5201
imp 5202 89
imp 5203 89
imp 2443 5204
imp 5205 89
= 4039 1
* 17 3115
* 123 3845
= 5209 1
* 3119 5
* 4221 17
= 5212 1
* 3121 5
* 4223 17
= 5215 1
* 138 3117
+ 5217 5
* 292 3932
+ 5219 17
+ 2573 17
= 5220 5221
refl 5218
law 5223
subst 5222 3117 282 3929 5224
* 17 138
* 5 5226
* 5 2538
+ 5227 5228
+ 5 5229
= 1 5220
= 5220 1
+ 5229 5
* 123 292
* 17 5234
* 138 292
* 17 5236
+ 5235 5237
+ 5238 17
= 5239 1
+ 5 5228
+ 5227 5241
+ 5235 25
+ 5235 1
+ 17 5244
= 5243 5245
* 123 3128
+ 5247 8
+ 5247 1
+ 5 5249
= 5248 5250
all 5251
spec 34 5227 3273
spec 5252 5 5253
spec 5246 5228 5254
+ 5228 5
+ 5227 5256
+ 5237 17
+ 5235 5258
= 5259 5244
+ 5237 1
+ 1 5237
= 5261 5262
spec 15 5228 3273
spec 5263 5 5264
refl 5257
law 5266
subst 5260 5256 5241 5265 5267
+ 5238 1
+ 5235 5261
= 5269 5270
+ 5247 5
+ 5272 1
= 5273 5248
all 5274
spec 23 5227 3273
spec 5275 5228 5276
spec 5271 5 5277
subst 5240 5257 5242 5268 5278
subst 5240 5242 5230 5255 5279
= 5220 42
= 5219 1
* 138 3931
+ 3660 5226
* 292 5284
= 5285 1
* 138 3647
* 138 3930
+ 5287 5288
* 292 3660
* 292 5226
+ 5290 5291
= 5292 1
+ 5227 5288
+ 5235 5291
= 5295 5244
= 5291 1
* 5 2033
* 17 2395
= 5299 70
spec 3868 123 3869
refl 5298
law 5302
subst 5300 2033 2538 5301 5303
* 3334 123
* 2537 1
* 17 2573
= 5306 5307
* 159 1
* 123 59
= 5309 5310
all 5311
spec 86 5 3273
spec 5312 138 5313
spec 5308 123 5314
* 2043 123
* 2448 138
= 5317 3444
refl 5316
law 5319
subst 5318 2043 3334 3870 5320
= 1 5317
* 2448 1
* 292 70
= 5323 5324
* 2410 1
* 282 59
= 5326 5327
all 5328
spec 86 138 3273
spec 5329 5 5330
spec 5325 123 5331
subst 5322 5316 5288 5332 5320
subst 5297 5316 5305 5321 5333
subst 5297 5305 5298 5315 5334
subst 5297 5298 5228 5304 5335
refl 5294
law 5337
subst 5296 5288 5228 5336 5338
+ 1 5291
= 5292 5340
= 5290 1
* 5 157
* 17 2575
= 5344 70
spec 3868 17 3869
refl 5343
law 5347
subst 5345 157 5226 5346 5348
* 3334 17
spec 5308 17 5314
* 2043 17
* 2448 123
= 5353 3327
refl 5352
law 5355
subst 5354 2043 3334 3870 5356
= 1 5353
spec 5325 17 5331
subst 5358 5352 5287 5359 5356
subst 5342 5352 5350 5357 5360
subst 5342 5350 5343 5351 5361
subst 5342 5343 5227 5349 5362
refl 5289
law 5364
subst 5341 5287 5227 5363 5365
subst 5293 5294 5229 5339 5366
* 292 3661
+ 5290 2573
= 5368 5369
* 282 8
+ 2410 420
= 5371 5372
all 5373
spec 74 138 3273
spec 5374 3647 5375
spec 5370 3930 5376
subst 5286 5289 5229 5367 5377
= 5219 2573
refl 5217
law 5380
subst 5379 3117 3931 3970 5381
subst 5282 5283 5229 5378 5382
subst 5281 5217 5229 5383 5224
subst 5232 5233 5230 5280 5384
subst 5231 5218 5230 5385 5224
+ 5226 2538
+ 51 5387
* 5388 5
+ 5234 5236
+ 51 5390
* 5391 17
= 5392 1
* 5387 5
+ 777 5394
* 51 17
* 5390 17
+ 5396 5397
= 5398 1
+ 5 5394
+ 17 5397
= 5401 25
= 5397 1
* 5226 5
* 2538 5
+ 5404 5405
* 5234 17
* 5236 17
+ 5407 5408
= 5409 1
+ 5227 5405
+ 5235 5408
= 5412 5244
= 5408 1
* 123 3334
* 138 2537
= 5416 1
* 3930 138
* 5226 1
* 17 428
= 5419 5420
spec 5312 123 5313
spec 5421 138 5422
* 159 138
* 157 292
= 5425 3867
refl 5424
law 5427
subst 5426 159 3930 3944 5428
= 1 5425
* 157 1
* 138 70
= 5431 5432
* 2364 1
* 292 59
= 5434 5435
all 5436
spec 86 123 3273
spec 5437 5 5438
spec 5433 138 5439
subst 5430 5424 5415 5440 5428
subst 5417 5424 5418 5429 5441
subst 5417 5418 5228 5423 5442
* 123 2043
* 138 2448
= 5445 428
refl 5444
law 5447
subst 5446 2043 3334 3870 5448
* 5236 1
* 138 2573
= 5450 5451
spec 5437 138 5438
spec 5452 5 5453
subst 5414 5444 5415 5449 5454
subst 5414 5415 5228 5443 5455
refl 5411
law 5457
subst 5413 5405 5228 5456 5458
+ 1 5408
= 5409 5460
= 5407 1
* 17 3334
* 123 2537
= 5464 1
* 3647 138
* 3660 1
* 17 993
= 5467 5468
spec 5312 17 5313
spec 5469 138 5470
* 69 138
* 1102 292
= 5473 3867
refl 5472
law 5475
subst 5474 69 3647 3654 5476
= 1 5473
* 1102 1
* 123 70
= 5479 5480
* 2043 1
* 138 59
= 5482 5483
all 5484
spec 86 17 3273
spec 5485 5 5486
spec 5481 138 5487
subst 5478 5472 5463 5488 5476
subst 5465 5472 5466 5477 5489
subst 5465 5466 5227 5471 5490
* 17 2043
* 123 2448
= 5493 993
refl 5492
law 5495
subst 5494 2043 3334 3870 5496
* 5234 1
* 123 2573
= 5498 5499
spec 5485 138 5486
spec 5500 5 5501
subst 5462 5492 5463 5497 5502
subst 5462 5463 5227 5491 5503
refl 5406
law 5505
subst 5461 5404 5227 5504 5506
subst 5410 5411 5229 5459 5507
* 5390 1
+ 5498 5450
= 5509 5510
* 3129 1
* 3128 1
+ 5513 59
= 5512 5514
all 5515
spec 80 5226 3273
spec 5516 2538 5517
spec 5511 5 5518
subst 5403 5406 5229 5508 5519
refl 5400
law 5521
subst 5402 5394 5229 5520 5522
+ 1 5397
= 5398 5524
spec 56 5 3273
refl 5395
law 5527
subst 5525 777 5 5526 5528
subst 5399 5400 5230 5523 5529
* 5391 1
+ 55 5509
= 5531 5532
spec 3558 5387 3559
spec 5533 5 5534
subst 5393 5395 5230 5530 5535
= 5215 3887
= 4223 1
+ 5387 51
+ 5390 51
= 5540 1
+ 51 2538
+ 5226 5542
+ 5234 337
+ 5234 1
+ 51 5545
= 5544 5546
+ 3128 8
+ 3128 1
+ 5 5549
= 5548 5550
all 5551
spec 34 5226 3273
spec 5552 51 5553
spec 5547 2538 5554
+ 5226 2539
+ 5236 51
+ 5234 5557
= 5558 5545
+ 5236 1
+ 1 5236
= 5560 5561
spec 15 2538 3273
spec 5562 51 5563
refl 5556
law 5565
subst 5559 2539 5542 5564 5566
+ 5390 1
+ 5234 5560
= 5568 5569
+ 3129 1
= 5571 5548
all 5572
spec 23 5226 3273
spec 5573 2538 5574
spec 5570 51 5575
subst 5541 5556 5543 5567 5576
subst 5541 5543 5388 5555 5577
= 4223 3568
= 4222 1
* 138 643
* 292 1990
= 5582 1
+ 157 2033
+ 2575 2395
= 5585 1
+ 5226 2033
+ 5234 2395
= 5588 5545
refl 5587
law 5590
subst 5589 2033 2538 5301 5591
+ 1 2395
= 5585 5593
refl 5584
law 5595
subst 5594 157 5226 5346 5596
subst 5586 5587 5387 5592 5597
* 292 124
+ 2575 2573
= 5599 5600
spec 5374 17 5375
spec 5601 123 5602
subst 5583 5584 5387 5598 5603
= 4222 2573
refl 3120
law 5606
subst 5605 249 643 3966 5607
subst 5580 5581 5387 5604 5608
refl 3121
law 5610
subst 5579 3120 5387 5609 5611
subst 5538 5539 5388 5578 5612
refl 5214
law 5614
subst 5537 3121 5388 5613 5615
subst 5216 5389 5230 5536 5616
subst 5216 5230 5218 5386 5617
subst 5216 5218 3129 5225 5618
= 5212 3887
refl 5211
law 5621
subst 5620 3119 3121 3273 5622
subst 5213 5214 3129 5619 5623
* 5 2537
+ 5227 5625
= 1 5212
+ 5226 2537
* 5628 5
* 123 282
+ 5234 5630
* 5631 17
= 5632 1
* 2537 5
+ 5404 5634
* 5630 17
+ 5407 5636
= 5637 1
+ 5227 5634
+ 5235 5636
= 5640 5244
= 5636 1
* 17 3843
* 17 282
* 123 5644
= 5645 1
* 3647 292
spec 5469 292 5470
* 69 292
* 1102 282
= 5650 3858
refl 5649
law 5652
subst 5651 69 3647 3654 5653
= 1 5650
spec 5481 292 5487
subst 5655 5649 5643 5656 5653
subst 5646 5649 5647 5654 5657
subst 5646 5647 5625 5648 5658
* 17 2364
* 123 2413
= 5661 993
refl 5660
law 5663
subst 5662 2364 3843 3861 5664
* 5630 1
* 123 420
= 5666 5667
spec 5485 292 5486
spec 5668 5 5669
subst 5642 5660 5643 5665 5670
subst 5642 5643 5625 5659 5671
refl 5639
law 5673
subst 5641 5634 5625 5672 5674
+ 1 5636
= 5637 5676
refl 5635
law 5678
subst 5677 5404 5227 5504 5679
subst 5638 5639 5626 5675 5680
* 5631 1
+ 5498 5666
= 5682 5683
spec 5516 2537 5517
spec 5684 5 5685
subst 5633 5635 5626 5681 5686
= 4221 1
* 17 3848
* 123 3900
+ 5234 993
= 5690 5691
* 138 8
+ 2043 428
= 5693 5694
all 5695
spec 74 17 3273
spec 5696 138 5697
spec 5692 292 5698
= 4221 993
refl 3119
law 5701
subst 5700 408 3848 3893 5702
subst 5688 5689 5628 5699 5703
subst 5620 3119 5628 5704 5622
subst 5213 5629 5626 5687 5705
subst 5627 5211 5626 5706 5622
* 17 3844
+ 2537 5644
* 123 5709
= 5710 1
+ 5463 5643
+ 5464 5645
= 5713 1
+ 5227 5643
+ 5235 5645
= 5716 5244
refl 5715
law 5718
subst 5717 5643 5625 5659 5719
+ 1 5645
= 5713 5721
refl 5712
law 5723
subst 5722 5463 5227 5491 5724
subst 5714 5715 5626 5720 5725
* 123 3360
+ 5464 993
= 5727 5728
spec 5696 3334 5697
spec 5729 3843 5730
subst 5711 5712 5626 5726 5731
= 5209 993
refl 5208
law 5734
subst 5733 3115 3844 3897 5735
subst 5210 5708 5626 5732 5736
subst 5210 5626 5211 5707 5737
subst 5210 5211 3129 5624 5738
= 4039 993
refl 3127
law 5741
subst 5740 281 3115 3273 5742
subst 5207 5208 3129 5739 5743
mp 3130 3273 5744
= 4230 1
* 292 3117
* 282 3932
= 5748 1
* 3123 5
* 4225 17
= 5751 1
* 3125 5
* 4227 17
= 5754 1
* 123 3115
+ 5756 5
* 138 3845
+ 5758 17
+ 428 17
= 5759 5760
refl 5757
law 5762
subst 5761 3115 281 3842 5763
* 5 5234
+ 5228 5765
+ 5 5766
= 1 5759
= 5759 1
+ 5766 5
* 17 3128
+ 5237 5771
+ 5772 17
= 5773 1
+ 5 5765
+ 5228 5775
+ 5237 25
+ 17 5261
= 5777 5778
* 123 2615
+ 5780 8
+ 5780 1
+ 5 5782
= 5781 5783
all 5784
spec 34 5228 3273
spec 5785 5 5786
spec 5779 5765 5787
+ 5765 5
+ 5228 5789
+ 5771 17
+ 5237 5791
= 5792 5261
+ 5771 1
+ 1 5771
= 5794 5795
spec 15 5765 3273
spec 5796 5 5797
refl 5790
law 5799
subst 5793 5789 5775 5798 5800
+ 5772 1
+ 5237 5794
= 5802 5803
+ 5780 5
+ 5805 1
= 5806 5781
all 5807
spec 23 5228 3273
spec 5808 5765 5809
spec 5804 5 5810
subst 5774 5790 5776 5801 5811
subst 5774 5776 5767 5788 5812
= 5759 42
= 5758 1
* 123 3844
* 138 5709
= 5817 1
* 123 3843
+ 5415 5819
* 138 5644
+ 5416 5821
= 5822 1
+ 5228 5819
+ 5237 5821
= 5825 5261
= 5821 1
* 3930 292
spec 5421 292 5422
* 159 292
* 157 282
= 5831 3858
refl 5830
law 5833
subst 5832 159 3930 3944 5834
= 1 5831
spec 5433 292 5439
subst 5836 5830 5819 5837 5834
subst 5827 5830 5828 5835 5838
subst 5827 5828 5765 5829 5839
refl 5824
law 5841
subst 5826 5819 5765 5840 5842
+ 1 5821
= 5822 5844
refl 5820
law 5846
subst 5845 5415 5228 5443 5847
subst 5823 5824 5766 5843 5848
* 138 3360
+ 5416 428
= 5850 5851
spec 3509 3334 3510
spec 5852 3843 5853
subst 5818 5820 5766 5849 5854
= 5758 428
refl 5756
law 5857
subst 5856 3115 3844 3897 5858
subst 5815 5816 5766 5855 5859
subst 5814 5756 5766 5860 5763
subst 5769 5770 5767 5813 5861
subst 5768 5757 5767 5862 5763
+ 2538 5234
+ 51 5864
* 5865 5
+ 5236 3128
+ 51 5867
* 5868 17
= 5869 1
* 5864 5
+ 777 5871
* 5867 17
+ 5396 5873
= 5874 1
+ 5 5871
+ 17 5873
= 5877 25
= 5873 1
* 5234 5
+ 5405 5880
* 3128 17
+ 5408 5882
= 5883 1
+ 5228 5880
+ 5237 5882
= 5886 5261
= 5882 1
* 123 2364
* 138 2413
= 5890 428
refl 5889
law 5892
subst 5891 2364 3843 3861 5893
* 138 420
= 5513 5895
spec 5437 292 5438
spec 5896 5 5897
subst 5888 5889 5819 5894 5898
subst 5888 5819 5765 5840 5899
refl 5885
law 5901
subst 5887 5880 5765 5900 5902
+ 1 5882
= 5883 5904
refl 5881
law 5906
subst 5905 5405 5228 5456 5907
subst 5884 5885 5766 5903 5908
* 5867 1
+ 5450 5513
= 5910 5911
+ 2615 5
* 5913 1
* 2615 1
+ 5915 59
= 5914 5916
all 5917
spec 80 2538 3273
spec 5918 5234 5919
spec 5912 5 5920
subst 5879 5881 5766 5909 5921
refl 5876
law 5923
subst 5878 5871 5766 5922 5924
+ 1 5873
= 5874 5926
refl 5872
law 5928
subst 5927 777 5 5526 5929
subst 5875 5876 5767 5925 5930
* 5868 1
+ 55 5910
= 5932 5933
spec 3558 5864 3559
spec 5934 5 5935
subst 5870 5872 5767 5931 5936
= 5754 3887
= 4227 1
+ 5864 51
+ 5867 51
= 5941 1
+ 51 5234
+ 2538 5943
+ 5236 337
+ 51 5560
= 5945 5946
+ 2615 8
+ 2615 1
+ 5 5949
= 5948 5950
all 5951
spec 34 2538 3273
spec 5952 51 5953
spec 5947 5234 5954
+ 5234 51
+ 2538 5956
+ 3128 51
+ 5236 5958
= 5959 5560
+ 1 3128
= 5549 5961
spec 15 5234 3273
spec 5962 51 5963
refl 5957
law 5965
subst 5960 5956 5943 5964 5966
+ 5867 1
+ 5236 5549
= 5968 5969
+ 5913 1
= 5971 5948
all 5972
spec 23 2538 3273
spec 5973 5234 5974
spec 5970 51 5975
subst 5942 5957 5944 5967 5976
subst 5942 5944 5865 5955 5977
= 4227 3568
= 4226 1
* 123 3848
* 138 3900
+ 5236 428
= 5982 5983
spec 3509 138 3510
spec 5984 292 5985
= 4226 428
refl 3124
law 5988
subst 5987 408 3848 3893 5989
subst 5980 5981 5864 5986 5990
refl 3125
law 5992
subst 5979 3124 5864 5991 5993
subst 5939 5940 5865 5978 5994
refl 5753
law 5996
subst 5938 3125 5865 5995 5997
subst 5755 5866 5767 5937 5998
subst 5755 5767 5757 5863 5999
subst 5755 5757 3132 5764 6000
= 5751 3887
refl 5750
law 6003
subst 6002 3123 3125 3273 6004
subst 5752 5753 3132 6001 6005
+ 5625 5765
= 1 5751
+ 2537 5234
* 6009 5
+ 5630 3128
* 6011 17
= 6012 1
+ 5634 5880
+ 5636 5882
= 6015 1
+ 5625 5880
* 17 5630
+ 6018 5882
+ 6018 1
= 6019 6020
refl 6017
law 6022
subst 6021 5880 5765 5900 6023
= 6015 5904
refl 6014
law 6026
subst 6025 5634 5625 5672 6027
subst 6016 6017 6007 6024 6028
* 6011 1
+ 5666 5513
= 6030 6031
+ 2614 5
* 6033 1
* 2614 1
+ 6035 59
= 6034 6036
all 6037
spec 80 2537 3273
spec 6038 5234 6039
spec 6032 5 6040
subst 6013 6014 6007 6029 6041
= 4225 1
* 292 643
* 282 1990
= 6045 1
+ 2448 2575
* 282 138
+ 2394 6048
= 6049 1
+ 2537 2575
+ 5630 6048
+ 5630 1
= 6052 6053
spec 3859 123 3860
refl 6051
law 6056
subst 6054 2575 5234 6055 6057
+ 1 6048
= 6049 6059
spec 3859 17 3860
refl 6047
law 6062
subst 6060 2448 2537 6061 6063
subst 6050 6051 6009 6058 6064
spec 5122 123 5128
subst 6046 6047 6009 6065 6066
= 4225 420
refl 3123
law 6069
subst 6068 249 643 3966 6070
subst 6043 6044 6009 6067 6071
subst 6002 3123 6009 6072 6004
subst 5752 6010 6007 6042 6073
subst 6008 5750 6007 6074 6004
* 292 3931
* 282 5284
= 6077 1
* 292 3647
* 292 3930
+ 6079 6080
* 282 3660
* 282 5226
+ 6082 6083
= 6084 1
+ 5625 6080
+ 6018 6083
= 6087 6020
= 6083 1
* 5 2575
* 17 6048
= 6091 70
refl 6090
law 6093
subst 6092 2575 5234 6055 6094
* 3843 123
* 5644 1
* 17 420
= 6097 6098
spec 5312 292 5313
spec 6099 123 6100
* 2364 123
* 2413 138
= 6103 3444
refl 6102
law 6105
subst 6104 2364 3843 3861 6106
= 1 6103
* 2413 1
* 282 70
= 6109 6110
* 2553 1
* 281 59
= 6112 6113
all 6114
spec 86 292 3273
spec 6115 5 6116
spec 6111 123 6117
subst 6108 6102 6080 6118 6106
subst 6089 6102 6096 6107 6119
subst 6089 6096 6090 6101 6120
subst 6089 6090 5765 6095 6121
refl 6086
law 6123
subst 6088 6080 5765 6122 6124
+ 1 6083
= 6084 6126
= 6082 1
* 5 2448
* 17 2394
= 6130 70
refl 6129
law 6132
subst 6131 2448 2537 6061 6133
* 3843 17
spec 6099 17 6100
* 2364 17
* 2413 123
= 6138 3327
refl 6137
law 6140
subst 6139 2364 3843 3861 6141
= 1 6138
spec 6111 17 6117
subst 6143 6137 6079 6144 6141
subst 6128 6137 6135 6142 6145
subst 6128 6135 6129 6136 6146
subst 6128 6129 5625 6134 6147
refl 6081
law 6149
subst 6127 6079 5625 6148 6150
subst 6085 6086 6007 6125 6151
* 282 3661
+ 6082 420
= 6153 6154
spec 5126 3647 5127
spec 6155 3930 6156
subst 6078 6081 6007 6152 6157
= 5748 420
refl 5747
law 6160
subst 6159 3117 3931 3970 6161
subst 5749 6076 6007 6158 6162
subst 5749 6007 5750 6075 6163
subst 5749 5750 3132 6006 6164
= 4230 420
refl 2615
law 6167
subst 6166 282 3117 3273 6168
subst 5746 5747 3132 6165 6169
mp 3133 5745 6170
intro 6171
mp 3136 4095 6172
intro 6173
mp 3139 4111 6174
intro 6175
mp 3142 4127 6176
intro 6177
mp 3145 4143 6178
intro 6179
mp 3148 4159 6180
intro 6181
intro 6182
+ 2575 2448
+ 6048 2394
= 6185 1
+ 2575 2449
+ 6048 2396
= 6188 1
= 1 4227
subst 6190 3125 5865 5995 5993
+ 5234 5542
+ 51 5236
+ 3128 6193
= 6194 1
+ 5234 2538
+ 51 6196
+ 3128 5236
+ 51 6198
= 6199 337
spec 5962 2538 5963
refl 6197
law 6202
subst 6200 6196 5864 6201 6203
+ 3128 337
+ 51 5549
= 6205 6206
+ 4014 8
+ 4014 1
+ 5 6209
= 6208 6210
all 6211
spec 34 5234 3273
spec 6212 51 6213
spec 6207 2538 6214
subst 6195 6197 5865 6204 6215
+ 5234 2449
+ 3128 2396
= 6218 5549
= 2396 1
= 2396 3568
refl 2449
law 6222
subst 6221 2033 2538 5301 6223
subst 6220 2539 5542 5564 6224
refl 6217
law 6226
subst 6219 2449 5542 6225 6227
+ 1 2396
= 6188 6229
refl 6187
law 6231
subst 6230 2575 5234 6055 6232
subst 6189 6217 6192 6228 6233
subst 6189 6192 5865 6216 6234
subst 6189 5865 3125 6191 6235
+ 6048 1
= 6185 6237
refl 6184
law 6239
subst 6238 2448 2449 3273 6240
subst 6186 6187 3125 6236 6241
= 1 6185
+ 5234 2537
spec 5962 2537 5963
+ 5234 2448
+ 3128 2394
= 6247 5549
refl 6246
law 6249
subst 6248 2448 2537 6061 6250
+ 1 2394
= 6185 6252
subst 6253 2575 5234 6055 6240
subst 6186 6246 6244 6251 6254
subst 6186 6244 6009 6245 6255
subst 6243 6184 6009 6256 6240
subst 6043 6009 6184 6257 6072
subst 6043 6184 3125 6242 6258
mp 3126 6183 6259
intro 6260
+ 2448 5226
+ 2394 5234
= 6263 1
+ 2449 5226
+ 2396 5234
= 6266 1
= 1 4223
subst 6268 3121 5388 5613 5611
+ 5542 5226
+ 6193 5234
= 6271 1
+ 2538 5226
+ 51 6273
+ 5236 5234
+ 51 6275
= 6276 337
spec 5562 5226 5563
refl 6274
law 6279
subst 6277 6273 5387 6278 6280
+ 6193 1
= 6282 5946
spec 3471 2538 3472
spec 6283 5226 6284
subst 6272 6274 5388 6281 6285
+ 1 5234
= 6266 6287
refl 6265
law 6289
subst 6288 2449 5542 6225 6290
subst 6267 6270 5388 6286 6291
subst 6267 5388 3121 6269 6292
= 6263 6287
refl 6262
law 6295
subst 6294 2448 2449 3273 6296
subst 6264 6265 3121 6293 6297
= 1 6263
+ 2537 5226
+ 1 5630
= 6053 6301
spec 15 2537 3273
spec 6302 5226 6303
subst 6294 2448 2537 6061 6296
subst 6264 6300 5628 6304 6305
subst 6299 6262 5628 6306 6296
subst 5688 5628 6262 6307 5704
subst 5688 6262 3121 6298 6308
mp 3122 6261 6309
intro 6310
= 281 1
* 0 280
+ 6313 5187
= 6314 1
= 2418 1
+ 159 69
+ 157 1102
= 6318 1
+ 3930 3647
+ 5226 1
+ 1 5226
= 6321 6322
spec 15 3930 3273
spec 6323 3647 6324
+ 3930 69
+ 5226 1102
= 6327 6321
refl 6326
law 6329
subst 6328 69 3647 3654 6330
= 6318 3629
refl 6317
law 6333
subst 6332 159 3930 3944 6334
subst 6319 6326 6320 6331 6335
subst 6319 6320 3931 6325 6336
subst 6319 3931 3117 3971 6337
+ 157 993
= 2418 6339
= 1 17
refl 5
law 6342
subst 6341 5 1 3273 6343
refl 2456
law 6345
subst 6340 1 5 6344 6346
subst 6316 6317 3117 6338 6347
= 1 2418
subst 6349 2456 5193 3273 6346
subst 6315 2456 3117 6348 6350
= 1 6314
+ 0 282
spec 3 282 3273
+ 0 5192
+ 0 5187
= 6356 2
spec 56 282 3273
refl 6355
law 6359
subst 6357 5192 282 6358 6360
+ 1 5187
= 6314 6362
spec 49 281 3273
refl 5193
law 6365
subst 6363 5191 0 6364 6366
subst 6315 6355 6353 6361 6367
subst 6315 6353 282 6354 6368
subst 6352 5193 282 6369 6366
subst 6312 5193 3117 6351 6370
mp 3118 6311 6371
intro 6372
= 280 1
* 51 280
+ 6375 5191
= 6376 1
= 2414 1
+ 2364 2043
+ 2413 2448
= 6380 1
+ 3843 3334
+ 5644 1
+ 1 5644
= 6383 6384
spec 15 3843 3273
spec 6385 3334 6386
+ 3843 2043
+ 5644 2448
= 6389 6383
refl 6388
law 6391
subst 6390 2043 3334 3870 6392
+ 1 2448
= 6380 6394
refl 6379
law 6396
subst 6395 2364 3843 3861 6397
subst 6381 6388 6382 6393 6398
subst 6381 6382 3844 6387 6399
subst 6381 3844 3115 3898 6400
+ 2413 2573
= 2414 6402
refl 2452
law 6404
subst 6403 1 5 6344 6405
subst 6378 6379 3115 6401 6406
= 1 2414
subst 6408 2452 5189 3273 6405
subst 6377 2452 3115 6407 6409
= 1 6376
+ 281 0
add0 281
law 6413
+ 281 5188
+ 280 5191
= 6416 628
spec 49 282 3273
refl 6415
law 6419
subst 6417 5188 0 6418 6420
+ 1 5191
= 6376 6422
spec 56 281 3273
refl 5189
law 6425
subst 6423 5187 281 6424 6426
subst 6377 6415 6412 6421 6427
subst 6377 6412 281 6414 6428
subst 6411 5189 281 6429 6426
subst 6374 5189 3115 6410 6430
mp 3116 6373 6431
intro 6432
= 3521 1
= 1 5184
= 5184 1
+ 0 51
spec 3 51 3273
= 5184 3568
mul0 0
law 6440
refl 5184
law 6442
subst 6439 5183 0 6441 6443
subst 6436 6437 51 6438 6444
subst 6435 5184 51 6445 6443
subst 6434 51 5184 6446 3534
mp 5185 3273 6447
mp 2450 6433 6448
intro 6449
mp 5194 3273 3273
intro 6451
intro 6452
mp 5196 3273 6453
intro 6454
dne 6455
mp 5194 6450 6456
intro 6457
mp 5190 3273 3273
intro 6459
intro 6460
mp 5196 3273 6461
intro 6462
dne 6463
mp 5190 6458 6464
intro 6465
mp 5197 3273 3273
intro 6467
intro 6468
mp 5199 3273 6469
intro 6470
dne 6471
mp 5197 6466 6472
intro 6473
mp 5186 3273 3273
intro 6475
intro 6476
mp 5199 3273 6477
intro 6478
dne 6479
mp 5186 6474 6480
intro 6481
mp 5200 3273 3273
intro 6483
intro 6484
mp 5202 3273 6485
intro 6486
dne 6487
mp 5200 6482 6488
intro 6489
mp 115 3273 3273
intro 6491
intro 6492
mp 5202 3273 6493
intro 6494
dne 6495
mp 115 6490 6496
intro 6497
mp 5203 3273 3273
intro 6499
intro 6500
mp 5205 3273 6501
intro 6502
dne 6503
mp 5203 6498 6504
intro 6505
mp 2443 3273 3273
intro 6507
intro 6508
mp 5205 3273 6509
intro 6510
dne 6511
mp 2443 6506 6512
intro 6513
imp 345 2855
imp 6515 89
imp 6516 89
imp 341 6517
imp 6518 89
imp 5185 2397
= 6402 6376
= 6339 6314
imp 6522 89
imp 6521 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 262 6529
imp 6530 89
imp 6531 89
imp 6519 6532
imp 6533 89
imp 4218 6534
imp 2599 2438
imp 6536 89
imp 6537 89
imp 2111 6538
imp 6539 89
imp 5185 2551
+ 2553 420
* 51 273
+ 6543 6313
= 6542 6544
* 0 273
+ 6546 6375
= 2452 6547
imp 6548 89
imp 6545 6549
imp 6550 89
imp 6551 89
imp 6541 6552
imp 6553 89
imp 6554 89
imp 115 6555
imp 6556 89
imp 6557 89
imp 6540 6558
imp 6559 89
imp 4301 6560
all 6561
imp 495 2441
imp 6563 89
imp 5185 4389
+ 509 2579
* 51 272
+ 6567 6546
= 6566 6568
+ 2410 70
* 0 272
+ 6571 6543
= 6570 6572
imp 6573 89
imp 6569 6574
imp 6575 89
imp 6576 89
imp 6565 6577
imp 6578 89
imp 6579 89
imp 115 6580
imp 6581 89
imp 6582 89
imp 6564 6583
imp 6584 89
imp 4385 6585
all 6586
all 6587
imp 491 2441
imp 6589 89
imp 5185 4484
+ 1959 4019
* 51 271
+ 6593 6571
= 6592 6594
* 0 271
+ 6596 6567
= 2456 6597
imp 6598 89
imp 6595 6599
imp 6600 89
imp 6601 89
imp 6591 6602
imp 6603 89
imp 6604 89
imp 115 6605
imp 6606 89
imp 6607 89
imp 6590 6608
imp 6609 89
imp 4481 6610
all 6611
all 6612
all 6613
imp 487 2441
imp 6615 89
imp 5185 4576
+ 4051 428
* 51 370
+ 6619 6596
= 6618 6620
* 0 370
+ 6622 6593
= 2456 6623
imp 6624 89
imp 6621 6625
imp 6626 89
imp 6627 89
imp 6617 6628
imp 6629 89
imp 6630 89
imp 115 6631
imp 6632 89
imp 6633 89
imp 6616 6634
imp 6635 89
imp 4574 6636
all 6637
all 6638
all 6639
all 6640
* 51 369
+ 6642 6622
= 2452 6643
* 0 369
+ 6645 6619
= 2456 6646
imp 6647 89
imp 6644 6648
imp 6649 89
imp 6650 89
imp 5186 6651
imp 6652 89
imp 6653 89
imp 115 6654
imp 6655 89
imp 6656 89
imp 2443 6657
imp 6658 89
imp 4660 6659
all 6660
all 6661
all 6662
all 6663
all 6664
* 51 479
+ 6666 5188
= 2452 6667
* 0 479
+ 6669 5192
= 2456 6670
imp 6671 89
imp 6668 6672
imp 6673 89
imp 6674 89
imp 5186 6675
imp 6676 89
imp 6677 89
imp 115 6678
imp 6679 89
imp 6680 89
imp 2443 6681
imp 6682 89
imp 4740 6683
all 6684
all 6685
all 6686
all 6687
all 6688
all 6689
imp 3114 5206
all 6691
all 6692
all 6693
all 6694
all 6695
all 6696
all 6697
+ 3071 376
* 6699 6699
+ 6700 3071
+ 6701 2788
* 6702 6702
+ 6703 6701
s 6704
+ 6705 1
= 6706 938
imp 6707 89
all 6708
imp 6709 89
+ 943 6704
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 960
imp 6719 89
imp 6720 89
imp 936 6721
imp 6722 89
imp 6723 89
imp 922 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 6375 5184
imp 6739 2450
+ 5191 2458
= 2456 6741
imp 6742 89
imp 5190 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 115 6749
imp 6750 89
imp 6751 89
imp 2443 6752
imp 6753 89
imp 6738 6754
all 6755
all 6756
all 6757
all 6758
all 6759
all 6760
all 6761
all 6762
+ 0 479
* 6764 6764
+ 6765 0
+ 51 6766
* 6767 6767
+ 6768 51
+ 6769 376
* 6770 6770
+ 6771 6769
+ 6772 2788
* 6773 6773
+ 6774 6772
s 6775
+ 6776 1
= 6777 938
imp 6778 89
all 6779
imp 6780 89
+ 943 6775
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 960
imp 6790 89
imp 6791 89
imp 936 6792
imp 6793 89
imp 6794 89
imp 922 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
+ 6546 51
= 6375 6810
imp 6811 2450
imp 5190 2461
imp 6813 89
imp 6814 89
imp 6812 6815
imp 6816 89
imp 6817 89
imp 115 6818
imp 6819 89
imp 6820 89
imp 2443 6821
imp 6822 89
imp 6809 6823
all 6824
all 6825
all 6826
all 6827
all 6828
all 6829
all 6830
all 6831
all 6832
+ 4342 376
* 6834 6834
+ 6835 4342
+ 6836 2788
* 6837 6837
+ 6838 6836
s 6839
+ 6840 1
= 6841 938
imp 6842 89
all 6843
imp 6844 89
+ 943 6839
= 17 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6845 6851
imp 6852 89
imp 6853 960
imp 6854 89
imp 6855 89
imp 936 6856
imp 6857 89
imp 6858 89
imp 922 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
= 6375 2446
imp 6874 2450
+ 5187 2453
= 2452 6876
imp 6877 2461
imp 6878 89
imp 6879 89
imp 6875 6880
imp 6881 89
imp 6882 89
imp 115 6883
imp 6884 89
imp 6885 89
imp 2443 6886
imp 6887 89
imp 6873 6888
all 6889
all 6890
all 6891
all 6892
all 6893
all 6894
all 6895
all 6896
all 6897
all 6898
spec 2837 51 3273
spec 6899 0 6900
spec 6833 0 6901
spec 6763 51 6902
spec 6698 281 6903
spec 6690 282 6904
spec 6665 292 6905
spec 6641 138 6906
spec 6614 123 6907
spec 6588 17 6908
spec 6562 5 6909
spec 6535 1 6910
mp 3114 6911 3273
mp 5206 6514 6912
intro 6913
gen 6914
gen 6915
gen 6916
gen 6917
gen 6918
gen 6919
gen 6920
gen 6921
mp 3160 5182 6922
intro 6923
= 2930 369
imp 6925 89
all 6926
imp 6927 89
= 337 542
imp 6929 89
all 6930
imp 6931 89
= 337 551
imp 6933 89
all 6934
imp 6935 89
imp 483 89
imp 2916 6937
imp 6938 89
imp 6939 89
imp 6936 6940
imp 6941 89
imp 6942 89
imp 6932 6943
imp 6944 89
+ 479 1
= 6946 479
imp 6947 89
all 6948
imp 6949 89
s 1820
+ 6951 1
= 6952 938
imp 6953 89
all 6954
imp 6955 89
+ 943 1820
= 17 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 960
imp 6965 89
imp 6966 89
imp 936 6967
imp 6968 89
imp 6969 89
imp 922 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
+ 1802 4181
* 6985 6985
+ 6986 1802
s 6987
+ 6988 1
= 6989 938
imp 6990 89
all 6991
imp 6992 89
+ 943 6987
= 17 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 960
imp 7002 89
imp 7003 89
imp 936 7004
imp 7005 89
imp 7006 89
imp 922 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
* 25 25
+ 7022 17
+ 123 7023
* 7024 7024
+ 7025 123
+ 413 7026
* 7027 7027
+ 7028 413
= 2080 7029
imp 7021 7030
imp 6984 7031
imp 6950 7032
imp 6945 7033
= 337 541
imp 7035 89
all 7036
imp 7037 89
= 337 550
imp 7039 89
all 7040
imp 7041 89
imp 2916 89
imp 6936 7043
imp 7044 89
imp 7045 89
imp 7042 7046
imp 7047 89
imp 7048 89
imp 7038 7049
imp 7050 89
+ 580 1
= 7052 580
imp 7053 89
all 7054
imp 7055 89
+ 536 548
* 7057 7057
+ 7058 536
+ 7059 2065
* 7060 7060
+ 7061 7059
s 7062
+ 7063 1
= 7064 938
imp 7065 89
all 7066
imp 7067 89
+ 943 7062
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7068 7074
imp 7075 89
imp 7076 960
imp 7077 89
imp 7078 89
imp 936 7079
imp 7080 89
imp 7081 89
imp 922 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
+ 7059 4264
* 7097 7097
+ 7098 7059
s 7099
+ 7100 1
= 7101 938
imp 7102 89
all 7103
imp 7104 89
+ 943 7099
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 960
imp 7114 89
imp 7115 89
imp 936 7116
imp 7117 89
imp 7118 89
imp 922 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
+ 138 253
* 7134 7134
+ 7135 138
+ 569 7136
* 7137 7137
+ 7138 569
= 385 7139
imp 7133 7140
imp 7096 7141
imp 7056 7142
imp 7051 7143
all 7144
= 337 540
imp 7146 89
all 7147
imp 7148 89
imp 6936 89
imp 7042 7150
imp 7151 89
imp 7152 89
imp 2912 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
+ 551 1
= 7159 551
imp 7160 89
all 7161
imp 7162 89
+ 528 529
* 7164 7164
+ 7165 528
+ 521 7166
* 7167 7167
+ 7168 521
+ 7169 2940
* 7170 7170
+ 7171 7169
+ 2946 2782
* 7173 7173
+ 7174 2946
+ 7172 7175
* 7176 7176
+ 7177 7172
s 7178
+ 7179 1
= 7180 938
imp 7181 89
all 7182
imp 7183 89
+ 943 7178
= 17 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7184 7190
imp 7191 89
imp 7192 960
imp 7193 89
imp 7194 89
imp 936 7195
imp 7196 89
imp 7197 89
imp 922 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
+ 7172 4348
* 7213 7213
+ 7214 7172
s 7215
+ 7216 1
= 7217 938
imp 7218 89
all 7219
imp 7220 89
+ 943 7215
= 17 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7221 7227
imp 7228 89
imp 7229 960
imp 7230 89
imp 7231 89
imp 936 7232
imp 7233 89
imp 7234 89
imp 922 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
+ 1814 279
* 7250 7250
+ 7251 1814
+ 288 298
* 7253 7253
+ 7254 288
= 7252 7255
imp 7249 7256
imp 7212 7257
imp 7163 7258
imp 7158 7259
all 7260
all 7261
= 337 530
imp 7263 89
all 7264
imp 7265 89
imp 7042 89
imp 2912 7267
imp 7268 89
imp 7269 89
imp 6932 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
+ 550 1
= 7276 550
imp 7277 89
all 7278
imp 7279 89
s 1909
+ 7281 1
= 7282 938
imp 7283 89
all 7284
imp 7285 89
+ 943 1909
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 960
imp 7295 89
imp 7296 89
imp 936 7297
imp 7298 89
imp 7299 89
imp 922 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
+ 1903 4444
* 7315 7315
+ 7316 1903
s 7317
+ 7318 1
= 7319 938
imp 7320 89
all 7321
imp 7322 89
+ 943 7317
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 960
imp 7332 89
imp 7333 89
imp 936 7334
imp 7335 89
imp 7336 89
imp 922 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
+ 2062 2071
* 7352 7352
+ 7353 2062
+ 280 123
* 7355 7355
+ 7356 280
+ 273 7357
* 7358 7358
+ 7359 273
+ 7360 298
* 7361 7361
+ 7362 7360
= 7354 7363
imp 7351 7364
imp 7314 7365
imp 7280 7366
imp 7275 7367
all 7368
all 7369
all 7370
= 337 529
imp 7372 89
all 7373
imp 7374 89
imp 2912 89
imp 6932 7376
imp 7377 89
imp 7378 89
imp 7038 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
+ 549 1
= 7385 549
imp 7386 89
all 7387
imp 7388 89
s 563
+ 7390 1
= 7391 938
imp 7392 89
all 7393
imp 7394 89
+ 943 563
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7403 960
imp 7404 89
imp 7405 89
imp 936 7406
imp 7407 89
imp 7408 89
imp 922 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
+ 539 4537
* 7424 7424
+ 7425 539
s 7426
+ 7427 1
= 7428 938
imp 7429 89
all 7430
imp 7431 89
+ 943 7426
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 960
imp 7441 89
imp 7442 89
imp 936 7443
imp 7444 89
imp 7445 89
imp 922 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
+ 272 235
* 7461 7461
+ 7462 272
+ 7463 298
* 7464 7464
+ 7465 7463
= 2785 7466
imp 7460 7467
imp 7423 7468
imp 7389 7469
imp 7384 7470
all 7471
all 7472
all 7473
all 7474
= 337 528
imp 7476 89
all 7477
imp 7478 89
imp 6932 89
imp 7038 7480
imp 7481 89
imp 7482 89
imp 7149 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
+ 542 1
= 7489 542
imp 7490 89
all 7491
imp 7492 89
v n28
+ 519 520
* 7495 7495
+ 7496 519
+ 7494 7497
* 7498 7498
+ 7499 7494
+ 7500 7169
* 7501 7501
+ 7502 7500
+ 7503 2949
* 7504 7504
+ 7505 7503
s 7506
+ 7507 1
= 7508 938
imp 7509 89
all 7510
imp 7511 89
+ 943 7506
= 17 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7520 960
imp 7521 89
imp 7522 89
imp 936 7523
imp 7524 89
imp 7525 89
imp 922 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
+ 7503 2788
* 7541 7541
+ 7542 7503
s 7543
+ 7544 1
= 7545 938
imp 7546 89
all 7547
imp 7548 89
+ 943 7543
= 17 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
imp 7557 960
imp 7558 89
imp 7559 89
imp 936 7560
imp 7561 89
imp 7562 89
imp 922 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
= 1817 301
imp 7577 7578
imp 7540 7579
imp 7493 7580
imp 7488 7581
all 7582
all 7583
all 7584
all 7585
all 7586
= 337 521
imp 7588 89
all 7589
imp 7590 89
imp 7038 89
imp 7149 7592
imp 7593 89
imp 7594 89
imp 7266 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
+ 541 1
= 7601 541
imp 7602 89
all 7603
imp 7604 89
v n29
+ 7494 519
* 7607 7607
+ 7608 7494
+ 7606 7609
* 7610 7610
+ 7611 7606
+ 7612 1900
* 7613 7613
+ 7614 7612
+ 541 4697
* 7616 7616
+ 7617 541
+ 1793 7618
* 7619 7619
+ 7620 1793
+ 7615 7621
* 7622 7622
+ 7623 7615
s 7624
+ 7625 1
= 7626 938
imp 7627 89
all 7628
imp 7629 89
+ 943 7624
= 17 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 7638 960
imp 7639 89
imp 7640 89
imp 936 7641
imp 7642 89
imp 7643 89
imp 922 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
+ 7615 2788
* 7659 7659
+ 7660 7615
s 7661
+ 7662 1
= 7663 938
imp 7664 89
all 7665
imp 7666 89
+ 943 7661
= 17 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7667 7673
imp 7674 89
imp 7675 960
imp 7676 89
imp 7677 89
imp 936 7678
imp 7679 89
imp 7680 89
imp 922 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
+ 479 282
* 7696 7696
+ 7697 479
+ 580 7698
* 7699 7699
+ 7700 580
+ 557 7701
* 7702 7702
+ 7703 557
= 7704 301
imp 7695 7705
imp 7658 7706
imp 7605 7707
imp 7600 7708
all 7709
all 7710
all 7711
all 7712
all 7713
all 7714
= 337 520
imp 7716 89
all 7717
imp 7718 89
imp 7149 89
imp 7266 7720
imp 7721 89
imp 7722 89
imp 7375 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
+ 540 1
= 7729 540
imp 7730 89
all 7731
imp 7732 89
v n30
+ 7606 7494
* 7735 7735
+ 7736 7606
+ 7734 7737
* 7738 7738
+ 7739 7734
+ 7740 527
* 7741 7741
+ 7742 7740
+ 540 373
* 7744 7744
+ 7745 540
+ 536 7746
* 7747 7747
+ 7748 536
+ 7743 7749
* 7750 7750
+ 7751 7743
s 7752
+ 7753 1
= 7754 938
imp 7755 89
all 7756
imp 7757 89
+ 943 7752
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 960
imp 7767 89
imp 7768 89
imp 936 7769
imp 7770 89
imp 7771 89
imp 922 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
+ 7743 2788
* 7787 7787
+ 7788 7743
s 7789
+ 7790 1
= 7791 938
imp 7792 89
all 7793
imp 7794 89
+ 943 7789
= 17 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 960
imp 7804 89
imp 7805 89
imp 936 7806
imp 7807 89
imp 7808 89
imp 922 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
+ 551 285
* 7824 7824
+ 7825 551
+ 2946 7826
* 7827 7827
+ 7828 2946
= 7829 301
imp 7823 7830
imp 7786 7831
imp 7733 7832
imp 7728 7833
all 7834
all 7835
all 7836
all 7837
all 7838
all 7839
all 7840
= 337 519
imp 7842 89
all 7843
imp 7844 89
imp 7266 89
imp 7375 7846
imp 7847 89
imp 7848 89
imp 7479 7849
imp 7850 89
imp 7851 89
imp 7845 7852
imp 7853 89
+ 530 1
= 7855 530
imp 7856 89
all 7857
imp 7858 89
v n31
+ 7734 7606
* 7861 7861
+ 7862 7734
+ 7860 7863
* 7864 7864
+ 7865 7860
+ 7866 7500
* 7867 7867
+ 7868 7866
+ 7169 376
* 7870 7870
+ 7871 7169
+ 7869 7872
* 7873 7873
+ 7874 7869
s 7875
+ 7876 1
= 7877 938
imp 7878 89
all 7879
imp 7880 89
+ 943 7875
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 960
imp 7890 89
imp 7891 89
imp 936 7892
imp 7893 89
imp 7894 89
imp 922 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
+ 7869 2788
* 7910 7910
+ 7911 7869
s 7912
+ 7913 1
= 7914 938
imp 7915 89
all 7916
imp 7917 89
+ 943 7912
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 960
imp 7927 89
imp 7928 89
imp 936 7929
imp 7930 89
imp 7931 89
imp 922 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
+ 1799 288
* 7947 7947
+ 7948 1799
= 7949 301
imp 7946 7950
imp 7909 7951
imp 7859 7952
imp 7854 7953
all 7954
all 7955
all 7956
all 7957
all 7958
all 7959
all 7960
all 7961
= 337 7494
imp 7963 89
all 7964
imp 7965 89
imp 7375 89
imp 7479 7967
imp 7968 89
imp 7969 89
imp 7591 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
+ 529 1
= 7976 529
imp 7977 89
all 7978
imp 7979 89
v n32
+ 7860 7734
* 7982 7982
+ 7983 7860
+ 7981 7984
* 7985 7985
+ 7986 7981
+ 7987 7612
* 7988 7988
+ 7989 7987
+ 521 479
* 7991 7991
+ 7992 521
+ 520 7993
* 7994 7994
+ 7995 520
+ 7996 376
* 7997 7997
+ 7998 7996
+ 7990 7999
* 8000 8000
+ 8001 7990
s 8002
+ 8003 1
= 8004 938
imp 8005 89
all 8006
imp 8007 89
+ 943 8002
= 17 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 960
imp 8017 89
imp 8018 89
imp 936 8019
imp 8020 89
imp 8021 89
imp 922 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
+ 7990 2788
* 8037 8037
+ 8038 7990
s 8039
+ 8040 1
= 8041 938
imp 8042 89
all 8043
imp 8044 89
+ 943 8039
= 17 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 8053 960
imp 8054 89
imp 8055 89
imp 936 8056
imp 8057 89
imp 8058 89
imp 922 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
+ 541 273
* 8074 8074
+ 8075 541
+ 540 8076
* 8077 8077
+ 8078 540
+ 8079 288
* 8080 8080
+ 8081 8079
= 8082 301
imp 8073 8083
imp 8036 8084
imp 7980 8085
imp 7975 8086
all 8087
all 8088
all 8089
all 8090
all 8091
all 8092
all 8093
all 8094
all 8095
= 337 7606
imp 8097 89
all 8098
imp 8099 89
imp 7479 89
imp 7591 8101
imp 8102 89
imp 8103 89
imp 7719 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
+ 528 1
= 8110 528
imp 8111 89
all 8112
imp 8113 89
v n33
+ 7981 7860
* 8116 8116
+ 8117 7981
+ 8115 8118
* 8119 8119
+ 8120 8115
+ 8121 7740
* 8122 8122
+ 8123 8121
+ 519 2779
* 8125 8125
+ 8126 519
+ 8127 376
* 8128 8128
+ 8129 8127
+ 8124 8130
* 8131 8131
+ 8132 8124
s 8133
+ 8134 1
= 8135 938
imp 8136 89
all 8137
imp 8138 89
+ 943 8133
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
imp 8147 960
imp 8148 89
imp 8149 89
imp 936 8150
imp 8151 89
imp 8152 89
imp 922 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
+ 8124 2788
* 8168 8168
+ 8169 8124
s 8170
+ 8171 1
= 8172 938
imp 8173 89
all 8174
imp 8175 89
+ 943 8170
= 17 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 960
imp 8185 89
imp 8186 89
imp 936 8187
imp 8188 89
imp 8189 89
imp 922 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
+ 530 276
* 8205 8205
+ 8206 530
+ 8207 288
* 8208 8208
+ 8209 8207
= 8210 301
imp 8204 8211
imp 8167 8212
imp 8114 8213
imp 8109 8214
all 8215
all 8216
all 8217
all 8218
all 8219
all 8220
all 8221
all 8222
all 8223
all 8224
= 337 7734
imp 8226 89
all 8227
imp 8228 89
imp 7591 89
imp 7719 8230
imp 8231 89
imp 8232 89
imp 7845 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
+ 521 1
= 8239 521
imp 8240 89
all 8241
imp 8242 89
v n34
+ 8115 7981
* 8245 8245
+ 8246 8115
+ 8244 8247
* 8248 8248
+ 8249 8244
+ 8250 7866
* 8251 8251
+ 8252 8250
+ 8253 2785
* 8254 8254
+ 8255 8253
s 8256
+ 8257 1
= 8258 938
imp 8259 89
all 8260
imp 8261 89
+ 943 8256
= 17 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 8270 960
imp 8271 89
imp 8272 89
imp 936 8273
imp 8274 89
imp 8275 89
imp 922 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
+ 8253 2788
* 8291 8291
+ 8292 8253
s 8293
+ 8294 1
= 8295 938
imp 8296 89
all 8297
imp 8298 89
+ 943 8293
= 17 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8299 8305
imp 8306 89
imp 8307 960
imp 8308 89
imp 8309 89
imp 936 8310
imp 8311 89
imp 8312 89
imp 922 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 302
imp 8290 8328
imp 8243 8329
imp 8238 8330
all 8331
all 8332
all 8333
all 8334
all 8335
all 8336
all 8337
all 8338
all 8339
all 8340
all 8341
= 337 7860
imp 8343 89
all 8344
imp 8345 89
imp 7845 2921
imp 8347 89
imp 8348 89
imp 7966 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
= 2930 520
imp 8355 89
all 8356
imp 8357 89
v n35
+ 8244 8115
* 8360 8360
+ 8361 8244
+ 8359 8362
* 8363 8363
+ 8364 8359
+ 7860 550
* 8366 8366
+ 8367 7860
+ 7981 8368
* 8369 8369
+ 8370 7981
+ 8365 8371
* 8372 8372
+ 8373 8365
+ 8374 2785
* 8375 8375
+ 8376 8374
s 8377
+ 8378 1
= 8379 938
imp 8380 89
all 8381
imp 8382 89
+ 943 8377
= 17 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 8391 960
imp 8392 89
imp 8393 89
imp 936 8394
imp 8395 89
imp 8396 89
imp 922 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
+ 8374 2788
* 8412 8412
+ 8413 8374
s 8414
+ 8415 1
= 8416 938
imp 8417 89
all 8418
imp 8419 89
+ 943 8414
= 17 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
imp 8428 960
imp 8429 89
imp 8430 89
imp 936 8431
imp 8432 89
imp 8433 89
imp 922 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 302
imp 8411 8449
imp 8358 8450
imp 8354 8451
all 8452
all 8453
all 8454
all 8455
all 8456
all 8457
all 8458
all 8459
all 8460
all 8461
all 8462
all 8463
= 337 7981
imp 8465 89
all 8466
imp 8467 89
imp 8100 2924
imp 8469 89
imp 8470 89
imp 8468 8471
imp 8472 89
= 2930 519
imp 8474 89
all 8475
imp 8476 89
v n36
+ 8359 8244
* 8479 8479
+ 8480 8359
+ 8478 8481
* 8482 8482
+ 8483 8478
+ 8115 2943
* 8485 8485
+ 8486 8115
+ 8484 8487
* 8488 8488
+ 8489 8484
+ 8490 2785
* 8491 8491
+ 8492 8490
s 8493
+ 8494 1
= 8495 938
imp 8496 89
all 8497
imp 8498 89
+ 943 8493
= 17 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8499 8505
imp 8506 89
imp 8507 960
imp 8508 89
imp 8509 89
imp 936 8510
imp 8511 89
imp 8512 89
imp 922 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
+ 8490 2788
* 8528 8528
+ 8529 8490
s 8530
+ 8531 1
= 8532 938
imp 8533 89
all 8534
imp 8535 89
+ 943 8530
= 17 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
imp 8544 960
imp 8545 89
imp 8546 89
imp 936 8547
imp 8548 89
imp 8549 89
imp 922 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 302
imp 8527 8565
imp 8477 8566
imp 8473 8567
all 8568
all 8569
all 8570
all 8571
all 8572
all 8573
all 8574
all 8575
all 8576
all 8577
all 8578
all 8579
all 8580
= 337 8115
imp 8582 89
all 8583
imp 8584 89
imp 8585 2927
imp 8586 89
= 2930 7494
imp 8588 89
all 8589
imp 8590 89
v n37
+ 8478 8359
* 8593 8593
+ 8594 8478
+ 8592 8595
* 8596 8596
+ 8597 8592
+ 8598 2946
* 8599 8599
+ 8600 8598
+ 8601 2785
* 8602 8602
+ 8603 8601
s 8604
+ 8605 1
= 8606 938
imp 8607 89
all 8608
imp 8609 89
+ 943 8604
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8610 8616
imp 8617 89
imp 8618 960
imp 8619 89
imp 8620 89
imp 936 8621
imp 8622 89
imp 8623 89
imp 922 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
+ 8601 2788
* 8639 8639
+ 8640 8601
s 8641
+ 8642 1
= 8643 938
imp 8644 89
all 8645
imp 8646 89
+ 943 8641
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 960
imp 8656 89
imp 8657 89
imp 936 8658
imp 8659 89
imp 8660 89
imp 922 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 302
imp 8638 8676
imp 8591 8677
imp 8587 8678
all 8679
all 8680
all 8681
all 8682
all 8683
all 8684
all 8685
all 8686
all 8687
all 8688
all 8689
all 8690
all 8691
all 8692
= 337 8244
imp 8694 89
all 8695
imp 8696 89
imp 8697 2927
imp 8698 89
= 2930 7606
imp 8700 89
all 8701
imp 8702 89
v n38
+ 8592 541
* 8705 8705
+ 8706 8592
+ 8704 8707
* 8708 8708
+ 8709 8704
+ 8710 2946
* 8711 8711
+ 8712 8710
+ 8713 2785
* 8714 8714
+ 8715 8713
s 8716
+ 8717 1
= 8718 938
imp 8719 89
all 8720
imp 8721 89
+ 943 8716
= 17 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8722 8728
imp 8729 89
imp 8730 960
imp 8731 89
imp 8732 89
imp 936 8733
imp 8734 89
imp 8735 89
imp 922 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
+ 8713 2788
* 8751 8751
+ 8752 8713
s 8753
+ 8754 1
= 8755 938
imp 8756 89
all 8757
imp 8758 89
+ 943 8753
= 17 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 8767 960
imp 8768 89
imp 8769 89
imp 936 8770
imp 8771 89
imp 8772 89
imp 922 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 302
imp 8750 8788
imp 8703 8789
imp 8699 8790
all 8791
all 8792
all 8793
all 8794
all 8795
all 8796
all 8797
all 8798
all 8799
all 8800
all 8801
all 8802
all 8803
all 8804
all 8805
= 337 8359
imp 8807 89
all 8808
imp 8809 89
imp 8810 2927
imp 8811 89
= 2930 7734
imp 8813 89
all 8814
imp 8815 89
v n39
+ 8817 2937
* 8818 8818
+ 8819 8817
+ 8820 2946
* 8821 8821
+ 8822 8820
+ 8823 2785
* 8824 8824
+ 8825 8823
s 8826
+ 8827 1
= 8828 938
imp 8829 89
all 8830
imp 8831 89
+ 943 8826
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8840 960
imp 8841 89
imp 8842 89
imp 936 8843
imp 8844 89
imp 8845 89
imp 922 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
+ 8823 2788
* 8861 8861
+ 8862 8823
s 8863
+ 8864 1
= 8865 938
imp 8866 89
all 8867
imp 8868 89
+ 943 8863
= 17 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8869 8875
imp 8876 89
imp 8877 960
imp 8878 89
imp 8879 89
imp 936 8880
imp 8881 89
imp 8882 89
imp 922 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 302
imp 8860 8898
imp 8816 8899
imp 8812 8900
all 8901
all 8902
all 8903
all 8904
all 8905
all 8906
all 8907
all 8908
all 8909
all 8910
all 8911
all 8912
all 8913
all 8914
all 8915
all 8916
= 2930 7860
imp 8918 89
all 8919
imp 8920 89
imp 8921 3025
imp 2929 8922
all 8923
all 8924
all 8925
all 8926
all 8927
all 8928
all 8929
all 8930
all 8931
all 8932
all 8933
all 8934
all 8935
all 8936
all 8937
all 8938
all 8939
spec 3045 370 3273
spec 8940 550 8941
spec 8917 551 8942
spec 8806 580 8943
spec 8693 479 8944
spec 8581 369 8945
spec 8464 370 8946
spec 8342 271 8947
spec 8225 272 8948
spec 8096 273 8949
spec 7962 280 8950
spec 7841 281 8951
spec 7715 282 8952
spec 7587 292 8953
spec 7475 138 8954
spec 7371 123 8955
spec 7262 17 8956
spec 7145 5 8957
spec 7034 1 8958
mp 2929 8959 3273
spec 97 370 3273
mp 6928 8960 8961
mp 2986 8962 3273
mp 3023 8963 3273
intro 8964
intro 8965
intro 8966
gen 8967
gen 8968
gen 8969
gen 8970
gen 8971
gen 8972
gen 8973
gen 8974
gen 8975
gen 8976
gen 8977
gen 8978
gen 8979
gen 8980
gen 8981
gen 8982
gen 8983
gen 8984
mp 3065 6924 8985
intro 8986
s 542
= 2930 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 3025
imp 2929 8993
all 8994
all 8995
all 8996
all 8997
all 8998
all 8999
all 9000
all 9001
all 9002
all 9003
all 9004
all 9005
all 9006
all 9007
all 9008
all 9009
all 9010
all 9011
imp 3045 9012
all 9013
= 2930 0
imp 9015 89
all 9016
imp 9017 89
imp 9018 3025
imp 2929 9019
all 9020
all 9021
all 9022
all 9023
all 9024
all 9025
all 9026
all 9027
all 9028
all 9029
all 9030
all 9031
all 9032
all 9033
all 9034
all 9035
all 9036
all 9037
ind 3045
= 337 0
imp 9040 89
all 9041
imp 9042 89
spec 192 0 3273
= 6946 5
imp 9045 89
all 9046
imp 9047 89
imp 9048 518
imp 483 9049
imp 119 518
imp 353 9051
all 9052
spec 136 51 3273
spec 9053 370 9054
spec 9050 0 9055
mp 2926 3273 3273
intro 9057
intro 9058
mp 2928 3273 9059
intro 9060
dne 9061
mp 2923 3273 3273
intro 9063
intro 9064
mp 2925 9062 9065
intro 9066
dne 9067
mp 2920 3273 3273
intro 9069
intro 9070
mp 2922 9068 9071
intro 9072
dne 9073
mp 2920 9056 9074
mp 9018 9075 3273
mp 9043 9044 9076
intro 9077
dne 9078
intro 9079
intro 9080
intro 9081
intro 9082
gen 9083
gen 9084
gen 9085
gen 9086
gen 9087
gen 9088
gen 9089
gen 9090
gen 9091
gen 9092
gen 9093
gen 9094
gen 9095
gen 9096
gen 9097
gen 9098
gen 9099
gen 9100
mp 9038 9039 9101
= 7 580
imp 9103 89
all 9104
imp 9105 89
+ 1967 1
= 9107 580
imp 9108 89
imp 9106 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
= 2567 551
imp 9117 89
imp 1172 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 518 9126
spec 2846 369 3273
spec 9127 370 9128
mp 2920 9129 9074
= 2080 419
= 385 575
+ 271 370
* 9133 9133
+ 9134 271
+ 272 9135
* 9136 9136
+ 9137 272
+ 280 273
* 9139 9139
+ 9140 280
+ 369 9141
* 9142 9142
+ 9143 369
+ 9138 9144
* 9145 9145
+ 9146 9138
= 9147 651
= 370 282
= 369 281
imp 305 89
imp 306 9151
imp 9152 89
imp 9153 89
imp 9150 9154
imp 9155 89
imp 9156 89
imp 9149 9157
imp 9158 89
imp 9159 89
imp 303 9160
imp 9161 89
imp 9162 89
imp 304 9163
imp 9164 89
+ 1 1811
* 9166 9166
+ 9167 1
+ 9168 279
* 9169 9169
+ 9170 9168
+ 288 295
* 9172 9172
+ 9173 288
= 9171 9174
= 1 479
refl 369
law 9177
subst 9176 369 281 3273 9178
+ 1 370
* 9180 9180
+ 9181 1
+ 280 9182
* 9183 9183
+ 9184 280
+ 9185 279
* 9186 9186
+ 9187 9185
= 9188 9174
= 1 369
refl 370
law 9191
subst 9190 370 282 3273 9192
* 5037 5037
+ 9194 281
+ 280 9195
* 9196 9196
+ 9197 280
+ 9198 279
* 9199 9199
+ 9200 9198
= 9201 9174
= 1 370
refl 271
law 9204
subst 9203 271 292 3273 9205
+ 1 276
* 9207 9207
+ 9208 1
+ 288 9209
* 9210 9210
+ 9211 288
= 9212 9174
= 1 271
refl 272
law 9215
subst 9214 272 138 3273 9216
+ 1 273
* 9218 9218
+ 9219 1
+ 292 9220
* 9221 9221
+ 9222 292
+ 288 9223
* 9224 9224
+ 9225 288
= 9226 9174
= 1 272
refl 273
law 9229
subst 9228 273 123 3273 9230
* 139 139
+ 9232 138
+ 292 9233
* 9234 9234
+ 9235 292
+ 288 9236
* 9237 9237
+ 9238 288
= 9239 9174
= 1 273
refl 280
law 9242
subst 9241 280 17 3273 9243
refl 575
law 9245
subst 9240 17 280 9244 9246
subst 9227 123 273 9231 9247
subst 9213 138 272 9217 9248
subst 9202 292 271 9206 9249
subst 9189 282 370 9193 9250
subst 9175 281 369 9179 9251
intro 9252
mp 305 3273 3273
intro 9254
intro 9255
mp 9152 3273 9256
intro 9257
dne 9258
mp 305 9253 9259
intro 9260
mp 306 3273 3273
intro 9262
intro 9263
mp 9152 3273 9264
intro 9265
dne 9266
mp 306 9261 9267
intro 9268
mp 9153 3273 3273
intro 9270
intro 9271
mp 9155 3273 9272
intro 9273
dne 9274
mp 9153 9269 9275
intro 9276
mp 9150 3273 3273
intro 9278
intro 9279
mp 9155 3273 9280
intro 9281
dne 9282
mp 9150 9277 9283
intro 9284
mp 9156 3273 3273
intro 9286
intro 9287
mp 9158 3273 9288
intro 9289
dne 9290
mp 9156 9285 9291
intro 9292
mp 9149 3273 3273
intro 9294
intro 9295
mp 9158 3273 9296
intro 9297
dne 9298
mp 9149 9293 9299
intro 9300
mp 9159 3273 3273
intro 9302
intro 9303
mp 9161 3273 9304
intro 9305
dne 9306
mp 9159 9301 9307
intro 9308
mp 303 3273 3273
intro 9310
intro 9311
mp 9161 3273 9312
intro 9313
dne 9314
mp 303 9309 9315
intro 9316
mp 9162 3273 3273
intro 9318
intro 9319
mp 9164 3273 9320
intro 9321
dne 9322
mp 9162 9317 9323
intro 9324
mp 304 3273 3273
intro 9326
intro 9327
mp 9164 3273 9328
intro 9329
dne 9330
mp 304 9325 9331
intro 9332
= 9135 639
imp 9334 89
imp 304 9335
= 9138 642
+ 370 369
* 9338 9338
+ 9339 370
+ 271 9340
* 9341 9341
+ 9342 271
* 3900 3900
+ 9344 292
= 9343 9345
= 9340 1
imp 9347 89
imp 303 9348
imp 9349 89
imp 9346 9350
+ 369 479
* 9352 9352
+ 9353 369
+ 370 9354
* 9355 9355
+ 9356 370
= 9357 253
= 370 5
= 9354 1
imp 9360 89
imp 9359 9361
imp 9362 89
imp 9358 9363
all 9364
+ 369 17
* 9366 9366
+ 9367 369
= 9368 253
imp 1835 263
imp 9370 89
imp 9369 9371
all 9372
all 9373
spec 269 272 3273
spec 9374 9135 9375
spec 9365 138 9376
spec 9351 639 9377
= 9144 648
imp 9379 89
imp 9337 9380
+ 273 272
* 9382 9382
+ 9383 273
+ 479 9384
* 9385 9385
+ 9386 479
+ 9343 9387
* 9388 9388
+ 9389 9343
+ 1989 1
* 9391 9391
+ 9392 1989
= 9390 9393
= 9343 1989
= 9387 1
imp 9396 89
imp 9395 9397
imp 9398 89
imp 9394 9399
+ 580 2281
* 9401 9401
+ 9402 580
+ 9357 9403
* 9404 9404
+ 9405 9357
= 9406 253
= 9357 5
= 9403 1
imp 9409 89
imp 9408 9410
imp 9411 89
imp 9407 9412
all 9413
+ 479 580
* 9415 9415
+ 9416 479
+ 369 9417
* 9418 9418
+ 9419 369
+ 9420 17
* 9421 9421
+ 9422 9420
= 9423 253
= 9420 5
imp 9425 263
imp 9426 89
imp 9424 9427
all 9428
all 9429
spec 269 9138 3273
spec 9430 9144 9431
spec 9414 642 9432
spec 9400 648 9433
mp 9148 9434 3273
mp 9337 3273 3273
intro 9436
intro 9437
mp 9381 9435 9438
intro 9439
dne 9440
mp 9337 9378 9441
mp 9336 9442 9328
intro 9443
dne 9444
mp 304 3273 9445
imp 9149 89
imp 303 9447
* 3889 3889
+ 9449 282
= 9340 9450
= 369 1
imp 9452 89
imp 9149 9453
imp 9454 89
imp 9451 9455
= 9354 253
= 479 1
imp 9458 89
imp 1835 9459
imp 9460 89
imp 9457 9461
all 9462
+ 479 17
* 9464 9464
+ 9465 479
= 9466 253
= 479 5
imp 9468 263
imp 9469 89
imp 9467 9470
all 9471
all 9472
spec 269 271 3273
spec 9473 370 9474
spec 9463 292 9475
spec 9456 282 9476
mp 9334 3273 3273
intro 9478
intro 9479
mp 9336 9442 9480
intro 9481
dne 9482
mp 9334 9477 9483
mp 9448 9484 9312
intro 9485
dne 9486
mp 303 3273 9487
mp 9448 9484 9296
intro 9489
dne 9490
mp 9149 3273 9491
= 9141 645
imp 9493 89
imp 9150 9494
= 9387 630
= 479 280
= 9384 1
imp 9498 89
imp 9497 9499
imp 9500 89
imp 9496 9501
= 9403 253
= 580 5
= 2281 1
imp 9505 89
imp 9504 9506
imp 9507 89
imp 9503 9508
all 9509
+ 551 17
* 9511 9511
+ 9512 551
= 9513 253
= 551 5
imp 9515 263
imp 9516 89
imp 9514 9517
all 9518
all 9519
spec 269 369 3273
spec 9520 9141 9521
spec 9510 281 9522
spec 9502 645 9523
mp 9379 3273 3273
intro 9525
intro 9526
mp 9381 9435 9527
intro 9528
dne 9529
mp 9379 9524 9530
mp 9495 9531 9280
intro 9532
dne 9533
mp 9150 3273 9534
* 124 124
+ 9536 123
= 9384 9537
= 272 1
imp 9539 89
imp 305 9540
imp 9541 89
imp 9538 9542
= 2281 253
= 272 5
= 271 1
imp 9546 89
imp 9545 9547
imp 9548 89
imp 9544 9549
all 9550
+ 271 17
* 9552 9552
+ 9553 271
= 9554 253
= 271 5
imp 9556 263
imp 9557 89
imp 9555 9558
all 9559
all 9560
spec 269 280 3273
spec 9561 273 9562
spec 9551 17 9563
spec 9543 123 9564
mp 9493 3273 3273
intro 9566
intro 9567
mp 9495 9531 9568
intro 9569
dne 9570
mp 9493 9565 9571
mp 9152 9572 9264
intro 9573
dne 9574
mp 306 3273 9575
mp 9152 9572 9256
intro 9577
dne 9578
mp 305 9576 9579
intro 9580
mp 9153 9535 9581
intro 9582
mp 9156 9492 9583
intro 9584
mp 9159 9488 9585
intro 9586
mp 9162 9446 9587
intro 9588
mp 9165 9333 9589
intro 9590
* 530 282
+ 9592 540
* 528 282
+ 9594 529
+ 530 9595
* 9596 9596
+ 9597 530
+ 9593 9598
* 9599 9599
+ 9600 9593
+ 542 292
* 9602 9602
+ 9603 542
+ 528 9604
* 9605 9605
+ 9606 528
+ 9601 9607
* 9608 9608
+ 9609 9601
+ 9610 2293
* 9611 9611
+ 9612 9610
s 9613
+ 9614 1
= 9615 938
imp 9616 89
all 9617
imp 9618 89
+ 943 9613
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 960
imp 9628 89
imp 9629 89
imp 936 9630
imp 9631 89
imp 9632 89
imp 922 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
+ 580 608
* 9648 9648
+ 9649 580
+ 549 9354
* 9651 9651
+ 9652 549
+ 9650 9653
* 9654 9654
+ 9655 9650
+ 9610 9656
* 9657 9657
+ 9658 9610
s 9659
+ 9660 1
= 9661 938
imp 9662 89
all 9663
imp 9664 89
+ 943 9659
= 17 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9665 9671
imp 9672 89
imp 9673 960
imp 9674 89
imp 9675 89
imp 936 9676
imp 9677 89
imp 9678 89
imp 922 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
= 8 540
imp 9694 89
all 9695
imp 9696 89
* 549 17
+ 9698 550
= 337 9699
imp 9700 89
all 9701
imp 9702 89
imp 2916 656
imp 9704 89
imp 9705 89
imp 7038 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
* 542 123
+ 9712 549
= 337 9713
imp 9714 89
all 9715
imp 9716 89
imp 6936 354
imp 9718 89
imp 9719 89
imp 7149 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
= 25 530
imp 9726 89
all 9727
imp 9728 89
* 529 281
+ 9730 530
* 521 281
+ 9732 528
+ 529 9733
* 9734 9734
+ 9735 529
+ 9731 9736
* 9737 9737
+ 9738 9731
+ 541 282
* 9740 9740
+ 9741 541
+ 521 9742
* 9743 9743
+ 9744 521
+ 9739 9745
* 9746 9746
+ 9747 9739
+ 550 549
* 9749 9749
+ 9750 550
+ 551 9751
* 9752 9752
+ 9753 551
+ 542 9417
* 9755 9755
+ 9756 542
+ 9754 9757
* 9758 9758
+ 9759 9754
+ 9748 9760
* 9761 9761
+ 9762 9748
s 9763
+ 9764 1
= 9765 938
imp 9766 89
all 9767
imp 9768 89
+ 943 9763
= 17 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
imp 9777 960
imp 9778 89
imp 9779 89
imp 936 9780
imp 9781 89
imp 9782 89
imp 922 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
+ 280 292
* 9798 9798
+ 9799 280
+ 369 9800
* 9801 9801
+ 9802 369
+ 9138 9803
* 9804 9804
+ 9805 9138
+ 9748 9806
* 9807 9807
+ 9808 9748
s 9809
+ 9810 1
= 9811 938
imp 9812 89
all 9813
imp 9814 89
+ 943 9809
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9815 9821
imp 9822 89
imp 9823 960
imp 9824 89
imp 9825 89
imp 936 9826
imp 9827 89
imp 9828 89
imp 922 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
+ 280 9537
* 9844 9844
+ 9845 280
+ 1989 9846
* 9847 9847
+ 9848 1989
= 9390 9849
imp 9843 9850
imp 9797 9851
imp 9729 9852
imp 9725 9853
* 541 138
+ 9855 542
= 337 9856
imp 9857 89
all 9858
imp 9859 89
imp 7042 2641
imp 9861 89
imp 9862 89
imp 7266 9863
imp 9864 89
imp 9865 89
imp 9860 9866
imp 9867 89
= 124 529
imp 9869 89
all 9870
imp 9871 89
* 528 280
+ 9873 529
* 520 280
+ 9875 521
+ 528 9876
* 9877 9877
+ 9878 528
+ 9874 9879
* 9880 9880
+ 9881 9874
+ 540 281
* 9883 9883
+ 9884 540
+ 520 9885
* 9886 9886
+ 9887 520
+ 9882 9888
* 9889 9889
+ 9890 9882
+ 549 542
* 9892 9892
+ 9893 549
+ 550 9894
* 9895 9895
+ 9896 550
+ 580 551
* 9898 9898
+ 9899 580
+ 541 9900
* 9901 9901
+ 9902 541
+ 9897 9903
* 9904 9904
+ 9905 9897
+ 9891 9906
* 9907 9907
+ 9908 9891
s 9909
+ 9910 1
= 9911 938
imp 9912 89
all 9913
imp 9914 89
+ 943 9909
= 17 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9915 9921
imp 9922 89
imp 9923 960
imp 9924 89
imp 9925 89
imp 936 9926
imp 9927 89
imp 9928 89
imp 922 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
+ 479 566
* 9944 9944
+ 9945 479
+ 9343 9946
* 9947 9947
+ 9948 9343
+ 9891 9949
* 9950 9950
+ 9951 9891
s 9952
+ 9953 1
= 9954 938
imp 9955 89
all 9956
imp 9957 89
+ 943 9952
= 17 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
imp 9966 960
imp 9967 89
imp 9968 89
imp 936 9969
imp 9970 89
imp 9971 89
imp 922 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
+ 282 2287
* 9987 9987
+ 9988 282
+ 273 253
* 9990 9990
+ 9991 273
+ 9989 9992
* 9993 9993
+ 9994 9989
= 9406 9995
imp 9986 9996
imp 9943 9997
imp 9872 9998
imp 9868 9999
all 10000
* 540 292
+ 10002 541
= 337 10003
imp 10004 89
all 10005
imp 10006 89
imp 2912 2600
imp 10008 89
imp 10009 89
imp 7375 10010
imp 10011 89
imp 10012 89
imp 10007 10013
imp 10014 89
= 139 528
imp 10016 89
all 10017
imp 10018 89
* 521 273
+ 10020 528
* 519 273
+ 10022 520
+ 521 10023
* 10024 10024
+ 10025 521
+ 10021 10026
* 10027 10027
+ 10028 10021
+ 530 280
* 10030 10030
+ 10031 530
+ 519 10032
* 10033 10033
+ 10034 519
+ 10029 10035
* 10036 10036
+ 10037 10029
+ 10038 614
* 10039 10039
+ 10040 10038
s 10041
+ 10042 1
= 10043 938
imp 10044 89
all 10045
imp 10046 89
+ 943 10041
= 17 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 960
imp 10056 89
imp 10057 89
imp 936 10058
imp 10059 89
imp 10060 89
imp 922 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
+ 9357 569
* 10076 10076
+ 10077 9357
+ 10038 10078
* 10079 10079
+ 10080 10038
s 10081
+ 10082 1
= 10083 938
imp 10084 89
all 10085
imp 10086 89
+ 943 10081
= 17 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10087 10093
imp 10094 89
imp 10095 960
imp 10096 89
imp 10097 89
imp 936 10098
imp 10099 89
imp 10100 89
imp 922 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
+ 551 9135
* 10116 10116
+ 10117 551
+ 9420 10118
* 10119 10119
+ 10120 9420
+ 281 9141
* 10122 10122
+ 10123 281
+ 10124 298
* 10125 10125
+ 10126 10124
= 10121 10127
imp 10115 10128
imp 10075 10129
imp 10019 10130
imp 10015 10131
all 10132
all 10133
= 337 9593
imp 10135 89
all 10136
imp 10137 89
imp 2599 89
imp 6932 10139
imp 10140 89
imp 10141 89
imp 7479 10142
imp 10143 89
imp 10144 89
imp 10138 10145
imp 10146 89
= 3900 521
imp 10148 89
all 10149
imp 10150 89
* 520 272
+ 10152 521
* 7494 272
+ 10154 519
+ 520 10155
* 10156 10156
+ 10157 520
+ 10153 10158
* 10159 10159
+ 10160 10153
+ 529 273
* 10162 10162
+ 10163 529
+ 7494 10164
* 10165 10165
+ 10166 7494
+ 10161 10167
* 10168 10168
+ 10169 10161
+ 541 540
* 10171 10171
+ 10172 541
+ 542 10173
* 10174 10174
+ 10175 542
+ 530 9751
* 10177 10177
+ 10178 530
+ 10176 10179
* 10180 10180
+ 10181 10176
+ 10170 10182
* 10183 10183
+ 10184 10170
s 10185
+ 10186 1
= 10187 938
imp 10188 89
all 10189
imp 10190 89
+ 943 10185
= 17 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10191 10197
imp 10198 89
imp 10199 960
imp 10200 89
imp 10201 89
imp 936 10202
imp 10203 89
imp 10204 89
imp 922 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
+ 479 280
* 10220 10220
+ 10221 479
+ 369 10222
* 10223 10223
+ 10224 369
+ 10225 569
* 10226 10226
+ 10227 10225
+ 10170 10228
* 10229 10229
+ 10230 10170
s 10231
+ 10232 1
= 10233 938
imp 10234 89
all 10235
imp 10236 89
+ 943 10231
= 17 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 10245 960
imp 10246 89
imp 10247 89
imp 936 10248
imp 10249 89
imp 10250 89
imp 922 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
+ 479 9900
* 10266 10266
+ 10267 479
+ 550 9340
* 10269 10269
+ 10270 550
+ 10268 10271
* 10272 10272
+ 10273 10268
+ 273 123
* 10275 10275
+ 10276 273
+ 280 10277
* 10278 10278
+ 10279 280
+ 10280 298
* 10281 10281
+ 10282 10280
= 10274 10283
imp 10265 10284
imp 10219 10285
imp 10151 10286
imp 10147 10287
all 10288
all 10289
all 10290
= 337 9731
imp 10292 89
all 10293
imp 10294 89
imp 2435 89
imp 7038 10296
imp 10297 89
imp 10298 89
imp 7591 10299
imp 10300 89
imp 10301 89
imp 10295 10302
imp 10303 89
= 3889 520
imp 10305 89
all 10306
imp 10307 89
* 519 271
+ 10309 520
* 7606 271
+ 10311 7494
+ 519 10312
* 10313 10313
+ 10314 519
+ 10310 10315
* 10316 10316
+ 10317 10310
+ 528 272
* 10319 10319
+ 10320 528
+ 7606 10321
* 10322 10322
+ 10323 7606
+ 10318 10324
* 10325 10325
+ 10326 10318
+ 540 530
* 10328 10328
+ 10329 540
+ 541 10330
* 10331 10331
+ 10332 541
+ 529 9894
* 10334 10334
+ 10335 529
+ 10333 10336
* 10337 10337
+ 10338 10333
+ 10327 10339
* 10340 10340
+ 10341 10327
s 10342
+ 10343 1
= 10344 938
imp 10345 89
all 10346
imp 10347 89
+ 943 10342
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10348 10354
imp 10355 89
imp 10356 960
imp 10357 89
imp 10358 89
imp 936 10359
imp 10360 89
imp 10361 89
imp 922 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
+ 479 379
* 10377 10377
+ 10378 479
+ 10379 569
* 10380 10380
+ 10381 10379
+ 10327 10382
* 10383 10383
+ 10384 10327
s 10385
+ 10386 1
= 10387 938
imp 10388 89
all 10389
imp 10390 89
+ 943 10385
= 17 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10391 10397
imp 10398 89
imp 10399 960
imp 10400 89
imp 10401 89
imp 936 10402
imp 10403 89
imp 10404 89
imp 922 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
+ 273 235
* 10420 10420
+ 10421 273
+ 10422 298
* 10423 10423
+ 10424 10422
= 9656 10425
imp 10419 10426
imp 10376 10427
imp 10308 10428
imp 10304 10429
all 10430
all 10431
all 10432
all 10433
= 337 9874
imp 10435 89
all 10436
imp 10437 89
imp 341 89
imp 7149 10439
imp 10440 89
imp 10441 89
imp 7719 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
= 5037 519
imp 10448 89
all 10449
imp 10450 89
* 7494 370
+ 10452 519
* 7734 370
+ 10454 7606
+ 7494 10455
* 10456 10456
+ 10457 7494
+ 10453 10458
* 10459 10459
+ 10460 10453
+ 521 271
* 10462 10462
+ 10463 521
+ 7734 10464
* 10465 10465
+ 10466 7734
+ 10461 10467
* 10468 10468
+ 10469 10461
+ 530 529
* 10471 10471
+ 10472 530
+ 540 10473
* 10474 10474
+ 10475 540
+ 528 602
* 10477 10477
+ 10478 528
+ 10476 10479
* 10480 10480
+ 10481 10476
+ 10470 10482
* 10483 10483
+ 10484 10470
s 10485
+ 10486 1
= 10487 938
imp 10488 89
all 10489
imp 10490 89
+ 943 10485
= 17 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10491 10497
imp 10498 89
imp 10499 960
imp 10500 89
imp 10501 89
imp 936 10502
imp 10503 89
imp 10504 89
imp 922 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
+ 10470 2788
* 10520 10520
+ 10521 10470
s 10522
+ 10523 1
= 10524 938
imp 10525 89
all 10526
imp 10527 89
+ 943 10522
= 17 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 10528 10534
imp 10535 89
imp 10536 960
imp 10537 89
imp 10538 89
imp 936 10539
imp 10540 89
imp 10541 89
imp 922 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
= 9760 301
imp 10556 10557
imp 10519 10558
imp 10451 10559
imp 10447 10560
all 10561
all 10562
all 10563
all 10564
all 10565
= 337 10021
imp 10567 89
all 10568
imp 10569 89
imp 2111 89
imp 7266 10571
imp 10572 89
imp 10573 89
imp 7845 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
= 628 7494
imp 10580 89
all 10581
imp 10582 89
* 7606 369
+ 10584 7494
* 7860 369
+ 10586 7734
+ 7606 10587
* 10588 10588
+ 10589 7606
+ 10585 10590
* 10591 10591
+ 10592 10585
+ 520 370
* 10594 10594
+ 10595 520
+ 7860 10596
* 10597 10597
+ 10598 7860
+ 10593 10599
* 10600 10600
+ 10601 10593
+ 529 528
* 10603 10603
+ 10604 529
+ 530 10605
* 10606 10606
+ 10607 530
+ 541 271
* 10609 10609
+ 10610 541
+ 521 10611
* 10612 10612
+ 10613 521
+ 10608 10614
* 10615 10615
+ 10616 10608
+ 10602 10617
* 10618 10618
+ 10619 10602
s 10620
+ 10621 1
= 10622 938
imp 10623 89
all 10624
imp 10625 89
+ 943 10620
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 960
imp 10635 89
imp 10636 89
imp 936 10637
imp 10638 89
imp 10639 89
imp 922 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
+ 10602 2788
* 10655 10655
+ 10656 10602
s 10657
+ 10658 1
= 10659 938
imp 10660 89
all 10661
imp 10662 89
+ 943 10657
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 960
imp 10672 89
imp 10673 89
imp 936 10674
imp 10675 89
imp 10676 89
imp 922 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
+ 580 282
* 10692 10692
+ 10693 580
+ 541 10694
* 10695 10695
+ 10696 541
+ 9897 10697
* 10698 10698
+ 10699 9897
= 10700 301
imp 10691 10701
imp 10654 10702
imp 10583 10703
imp 10579 10704
all 10705
all 10706
all 10707
all 10708
all 10709
all 10710
= 337 10153
imp 10712 89
all 10713
imp 10714 89
imp 7375 496
imp 10716 89
imp 10717 89
imp 7966 10718
imp 10719 89
imp 10720 89
imp 10715 10721
imp 10722 89
= 1975 7606
imp 10724 89
all 10725
imp 10726 89
* 7734 479
+ 10728 7606
* 7981 479
+ 10730 7860
+ 7734 10731
* 10732 10732
+ 10733 7734
+ 10729 10734
* 10735 10735
+ 10736 10729
+ 519 369
* 10738 10738
+ 10739 519
+ 7981 10740
* 10741 10741
+ 10742 7981
+ 10737 10743
* 10744 10744
+ 10745 10737
+ 528 521
* 10747 10747
+ 10748 528
+ 529 10749
* 10750 10750
+ 10751 529
+ 520 373
* 10753 10753
+ 10754 520
+ 10752 10755
* 10756 10756
+ 10757 10752
+ 10746 10758
* 10759 10759
+ 10760 10746
s 10761
+ 10762 1
= 10763 938
imp 10764 89
all 10765
imp 10766 89
+ 943 10761
= 17 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10767 10773
imp 10774 89
imp 10775 960
imp 10776 89
imp 10777 89
imp 936 10778
imp 10779 89
imp 10780 89
imp 922 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
+ 10746 2788
* 10796 10796
+ 10797 10746
s 10798
+ 10799 1
= 10800 938
imp 10801 89
all 10802
imp 10803 89
+ 943 10798
= 17 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
imp 10812 960
imp 10813 89
imp 10814 89
imp 936 10815
imp 10816 89
imp 10817 89
imp 922 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
+ 540 285
* 10833 10833
+ 10834 540
+ 605 10835
* 10836 10836
+ 10837 605
= 10838 301
imp 10832 10839
imp 10795 10840
imp 10727 10841
imp 10723 10842
all 10843
all 10844
all 10845
all 10846
all 10847
all 10848
all 10849
= 337 10310
imp 10851 89
all 10852
imp 10853 89
imp 491 89
imp 7479 10855
imp 10856 89
imp 10857 89
imp 8100 10858
imp 10859 89
imp 10860 89
imp 10854 10861
imp 10862 89
+ 272 1
= 10864 7734
imp 10865 89
all 10866
imp 10867 89
* 7860 580
+ 10869 7734
* 8115 580
+ 10871 7981
+ 7860 10872
* 10873 10873
+ 10874 7860
+ 10870 10875
* 10876 10876
+ 10877 10870
+ 7494 479
* 10879 10879
+ 10880 7494
+ 8115 10881
* 10882 10882
+ 10883 8115
+ 10878 10884
* 10885 10885
+ 10886 10878
+ 521 520
* 10888 10888
+ 10889 521
+ 528 10890
* 10891 10891
+ 10892 528
+ 10893 376
* 10894 10894
+ 10895 10893
+ 10887 10896
* 10897 10897
+ 10898 10887
s 10899
+ 10900 1
= 10901 938
imp 10902 89
all 10903
imp 10904 89
+ 943 10899
= 17 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10905 10911
imp 10912 89
imp 10913 960
imp 10914 89
imp 10915 89
imp 936 10916
imp 10917 89
imp 10918 89
imp 922 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
+ 10887 2788
* 10934 10934
+ 10935 10887
s 10936
+ 10937 1
= 10938 938
imp 10939 89
all 10940
imp 10941 89
+ 943 10936
= 17 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10950 960
imp 10951 89
imp 10952 89
imp 936 10953
imp 10954 89
imp 10955 89
imp 922 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
+ 10176 288
* 10971 10971
+ 10972 10176
= 10973 301
imp 10970 10974
imp 10933 10975
imp 10868 10976
imp 10863 10977
all 10978
all 10979
all 10980
all 10981
all 10982
all 10983
all 10984
all 10985
= 337 10453
imp 10987 89
all 10988
imp 10989 89
imp 487 89
imp 7591 10991
imp 10992 89
imp 10993 89
imp 8229 10994
imp 10995 89
imp 10996 89
imp 10990 10997
imp 10998 89
+ 271 1
= 11000 7860
imp 11001 89
all 11002
imp 11003 89
* 7981 551
+ 11005 7860
* 8244 551
+ 11007 8115
+ 7981 11008
* 11009 11009
+ 11010 7981
+ 11006 11011
* 11012 11012
+ 11013 11006
+ 7606 580
* 11015 11015
+ 11016 7606
+ 8244 11017
* 11018 11018
+ 11019 8244
+ 11014 11020
* 11021 11021
+ 11022 11014
+ 520 479
* 11024 11024
+ 11025 520
+ 521 11026
* 11027 11027
+ 11028 521
+ 11029 376
* 11030 11030
+ 11031 11029
+ 11023 11032
* 11033 11033
+ 11034 11023
s 11035
+ 11036 1
= 11037 938
imp 11038 89
all 11039
imp 11040 89
+ 943 11035
= 17 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 960
imp 11050 89
imp 11051 89
imp 936 11052
imp 11053 89
imp 11054 89
imp 922 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
+ 11023 2788
* 11070 11070
+ 11071 11023
s 11072
+ 11073 1
= 11074 938
imp 11075 89
all 11076
imp 11077 89
+ 943 11072
= 17 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11078 11084
imp 11085 89
imp 11086 960
imp 11087 89
imp 11088 89
imp 936 11089
imp 11090 89
imp 11091 89
imp 922 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
+ 540 273
* 11107 11107
+ 11108 540
+ 541 11109
* 11110 11110
+ 11111 541
+ 11112 288
* 11113 11113
+ 11114 11112
= 11115 301
imp 11106 11116
imp 11069 11117
imp 11004 11118
imp 10999 11119
all 11120
all 11121
all 11122
all 11123
all 11124
all 11125
all 11126
all 11127
all 11128
= 337 10585
imp 11130 89
all 11131
imp 11132 89
= 337 370
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 7719 11138
imp 11139 89
imp 11140 89
imp 8346 11141
imp 11142 89
imp 11143 89
imp 11133 11144
imp 11145 89
+ 370 1
= 11147 7981
imp 11148 89
all 11149
imp 11150 89
* 8115 550
+ 11152 7981
* 8359 550
+ 11154 8244
+ 8115 11155
* 11156 11156
+ 11157 8115
+ 11153 11158
* 11159 11159
+ 11160 11153
+ 7734 551
* 11162 11162
+ 11163 7734
+ 8359 11164
* 11165 11165
+ 11166 8359
+ 11161 11167
* 11168 11168
+ 11169 11161
+ 520 2779
* 11171 11171
+ 11172 520
+ 11173 376
* 11174 11174
+ 11175 11173
+ 11170 11176
* 11177 11177
+ 11178 11170
s 11179
+ 11180 1
= 11181 938
imp 11182 89
all 11183
imp 11184 89
+ 943 11179
= 17 11186
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
imp 11185 11191
imp 11192 89
imp 11193 960
imp 11194 89
imp 11195 89
imp 936 11196
imp 11197 89
imp 11198 89
imp 922 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
+ 11170 2788
* 11214 11214
+ 11215 11170
s 11216
+ 11217 1
= 11218 938
imp 11219 89
all 11220
imp 11221 89
+ 943 11216
= 17 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11222 11228
imp 11229 89
imp 11230 960
imp 11231 89
imp 11232 89
imp 936 11233
imp 11234 89
imp 11235 89
imp 922 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
+ 540 276
* 11251 11251
+ 11252 540
+ 11253 288
* 11254 11254
+ 11255 11253
= 11256 301
imp 11250 11257
imp 11213 11258
imp 11151 11259
imp 11146 11260
all 11261
all 11262
all 11263
all 11264
all 11265
all 11266
all 11267
all 11268
all 11269
all 11270
= 337 10729
imp 11272 89
all 11273
imp 11274 89
imp 8468 8349
imp 11276 89
imp 11277 89
imp 11275 11278
imp 11279 89
= 2930 8115
imp 11281 89
all 11282
imp 11283 89
* 8244 549
+ 11285 8115
* 8478 549
+ 11287 8359
+ 8244 11288
* 11289 11289
+ 11290 8244
+ 11286 11291
* 11292 11292
+ 11293 11286
+ 8478 8368
* 11295 11295
+ 11296 8478
+ 11294 11297
* 11298 11298
+ 11299 11294
+ 11300 2785
* 11301 11301
+ 11302 11300
s 11303
+ 11304 1
= 11305 938
imp 11306 89
all 11307
imp 11308 89
+ 943 11303
= 17 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
imp 11317 960
imp 11318 89
imp 11319 89
imp 936 11320
imp 11321 89
imp 11322 89
imp 922 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
+ 11300 2788
* 11338 11338
+ 11339 11300
s 11340
+ 11341 1
= 11342 938
imp 11343 89
all 11344
imp 11345 89
+ 943 11340
= 17 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 960
imp 11355 89
imp 11356 89
imp 936 11357
imp 11358 89
imp 11359 89
imp 922 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 302
imp 11337 11375
imp 11284 11376
imp 11280 11377
all 11378
all 11379
all 11380
all 11381
all 11382
all 11383
all 11384
all 11385
all 11386
all 11387
all 11388
= 337 10870
imp 11390 89
all 11391
imp 11392 89
imp 7966 2921
imp 11394 89
imp 11395 89
imp 8585 11396
imp 11397 89
imp 11398 89
imp 11393 11399
imp 11400 89
= 2930 8244
imp 11402 89
all 11403
imp 11404 89
* 8359 542
+ 11406 8244
* 8592 542
+ 11408 8478
+ 8359 11409
* 11410 11410
+ 11411 8359
+ 11407 11412
* 11413 11413
+ 11414 11407
+ 7981 550
* 11416 11416
+ 11417 7981
+ 8592 11418
* 11419 11419
+ 11420 8592
+ 11415 11421
* 11422 11422
+ 11423 11415
+ 11424 2785
* 11425 11425
+ 11426 11424
s 11427
+ 11428 1
= 11429 938
imp 11430 89
all 11431
imp 11432 89
+ 943 11427
= 17 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
imp 11441 960
imp 11442 89
imp 11443 89
imp 936 11444
imp 11445 89
imp 11446 89
imp 922 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
+ 11424 2788
* 11462 11462
+ 11463 11424
s 11464
+ 11465 1
= 11466 938
imp 11467 89
all 11468
imp 11469 89
+ 943 11464
= 17 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11470 11476
imp 11477 89
imp 11478 960
imp 11479 89
imp 11480 89
imp 936 11481
imp 11482 89
imp 11483 89
imp 922 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 302
imp 11461 11499
imp 11405 11500
imp 11401 11501
all 11502
all 11503
all 11504
all 11505
all 11506
all 11507
all 11508
all 11509
all 11510
all 11511
all 11512
all 11513
= 337 11006
imp 11515 89
all 11516
imp 11517 89
imp 8697 2924
imp 11519 89
imp 11520 89
imp 11518 11521
imp 11522 89
= 2930 8359
imp 11524 89
all 11525
imp 11526 89
* 8478 541
+ 11528 8359
* 8704 541
+ 11530 8592
+ 8478 11531
* 11532 11532
+ 11533 8478
+ 11529 11534
* 11535 11535
+ 11536 11529
+ 8704 2943
* 11538 11538
+ 11539 8704
+ 11537 11540
* 11541 11541
+ 11542 11537
+ 11543 2785
* 11544 11544
+ 11545 11543
s 11546
+ 11547 1
= 11548 938
imp 11549 89
all 11550
imp 11551 89
+ 943 11546
= 17 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11552 11558
imp 11559 89
imp 11560 960
imp 11561 89
imp 11562 89
imp 936 11563
imp 11564 89
imp 11565 89
imp 922 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
+ 11543 2788
* 11581 11581
+ 11582 11543
s 11583
+ 11584 1
= 11585 938
imp 11586 89
all 11587
imp 11588 89
+ 943 11583
= 17 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
imp 11597 960
imp 11598 89
imp 11599 89
imp 936 11600
imp 11601 89
imp 11602 89
imp 922 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 302
imp 11580 11618
imp 11527 11619
imp 11523 11620
all 11621
all 11622
all 11623
all 11624
all 11625
all 11626
all 11627
all 11628
all 11629
all 11630
all 11631
all 11632
all 11633
= 337 11153
imp 11635 89
all 11636
imp 11637 89
imp 11638 2927
imp 11639 89
= 2930 8478
imp 11641 89
all 11642
imp 11643 89
* 8592 540
+ 11645 8478
* 8817 540
+ 11647 8704
+ 8592 11648
* 11649 11649
+ 11650 8592
+ 11646 11651
* 11652 11652
+ 11653 11646
+ 11654 2946
* 11655 11655
+ 11656 11654
+ 11657 2785
* 11658 11658
+ 11659 11657
s 11660
+ 11661 1
= 11662 938
imp 11663 89
all 11664
imp 11665 89
+ 943 11660
= 17 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11666 11672
imp 11673 89
imp 11674 960
imp 11675 89
imp 11676 89
imp 936 11677
imp 11678 89
imp 11679 89
imp 922 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
+ 11657 2788
* 11695 11695
+ 11696 11657
s 11697
+ 11698 1
= 11699 938
imp 11700 89
all 11701
imp 11702 89
+ 943 11697
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11711 960
imp 11712 89
imp 11713 89
imp 936 11714
imp 11715 89
imp 11716 89
imp 922 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 302
imp 11694 11732
imp 11644 11733
imp 11640 11734
all 11735
all 11736
all 11737
all 11738
all 11739
all 11740
all 11741
all 11742
all 11743
all 11744
all 11745
all 11746
all 11747
all 11748
= 337 11286
imp 11750 89
all 11751
imp 11752 89
imp 11753 2927
imp 11754 89
= 2930 8592
imp 11756 89
all 11757
imp 11758 89
* 8704 530
+ 11760 8592
+ 8704 541
* 11762 11762
+ 11763 8704
+ 11761 11764
* 11765 11765
+ 11766 11761
+ 11767 2946
* 11768 11768
+ 11769 11767
+ 11770 2785
* 11771 11771
+ 11772 11770
s 11773
+ 11774 1
= 11775 938
imp 11776 89
all 11777
imp 11778 89
+ 943 11773
= 17 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
imp 11787 960
imp 11788 89
imp 11789 89
imp 936 11790
imp 11791 89
imp 11792 89
imp 922 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
+ 11770 2788
* 11808 11808
+ 11809 11770
s 11810
+ 11811 1
= 11812 938
imp 11813 89
all 11814
imp 11815 89
+ 943 11810
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 11824 960
imp 11825 89
imp 11826 89
imp 936 11827
imp 11828 89
imp 11829 89
imp 922 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 302
imp 11807 11845
imp 11759 11846
imp 11755 11847
all 11848
all 11849
all 11850
all 11851
all 11852
all 11853
all 11854
all 11855
all 11856
all 11857
all 11858
all 11859
all 11860
all 11861
all 11862
* 542 5
+ 11864 549
= 337 11407
imp 11866 89
all 11867
imp 11868 89
imp 11869 2927
imp 11870 89
= 2930 8704
imp 11872 89
all 11873
imp 11874 89
* 8817 529
+ 11876 8704
+ 11877 2937
* 11878 11878
+ 11879 11877
+ 11880 2946
* 11881 11881
+ 11882 11880
+ 11883 2785
* 11884 11884
+ 11885 11883
s 11886
+ 11887 1
= 11888 938
imp 11889 89
all 11890
imp 11891 89
+ 943 11886
= 17 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
imp 11900 960
imp 11901 89
imp 11902 89
imp 936 11903
imp 11904 89
imp 11905 89
imp 922 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
+ 11883 2788
* 11921 11921
+ 11922 11883
s 11923
+ 11924 1
= 11925 938
imp 11926 89
all 11927
imp 11928 89
+ 943 11923
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11929 11935
imp 11936 89
imp 11937 960
imp 11938 89
imp 11939 89
imp 936 11940
imp 11941 89
imp 11942 89
imp 922 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 302
imp 11920 11958
imp 11875 11959
imp 11871 11960
all 11961
all 11962
all 11963
all 11964
all 11965
all 11966
all 11967
all 11968
all 11969
all 11970
all 11971
all 11972
all 11973
all 11974
all 11975
all 11976
= 2930 8817
imp 11978 89
all 11979
imp 11980 89
imp 11981 3025
imp 2929 11982
all 11983
all 11984
all 11985
all 11986
all 11987
all 11988
all 11989
all 11990
all 11991
all 11992
all 11993
all 11994
all 11995
all 11996
all 11997
all 11998
all 11999
* 550 5
+ 12001 551
spec 12000 12002 3273
spec 11977 550 12003
spec 11863 11865 12004
spec 11749 542 12005
spec 11634 479 12006
spec 11514 1 12007
spec 11389 272 12008
spec 11271 271 12009
spec 11129 370 12010
spec 10986 369 12011
spec 10850 280 12012
spec 10711 273 12013
spec 10566 138 12014
spec 10434 292 12015
spec 10291 282 12016
spec 10134 281 12017
spec 10001 17 12018
spec 9854 123 12019
imp 6936 656
imp 12021 89
imp 12022 89
imp 7149 12023
imp 12024 89
imp 12025 89
imp 9717 12026
imp 12027 89
imp 518 12028
imp 7158 12029
* 541 17
+ 12031 542
= 337 12032
imp 12033 89
all 12034
imp 12035 89
imp 7042 656
imp 12037 89
imp 12038 89
imp 7266 12039
imp 12040 89
imp 12041 89
imp 12036 12042
imp 12043 89
imp 518 12044
imp 7275 12045
all 12046
imp 6932 2641
imp 12048 89
imp 12049 89
imp 7038 12050
imp 12051 89
imp 12052 89
imp 7375 12053
imp 12054 89
* 540 17
+ 12056 541
= 337 12057
imp 12058 89
all 12059
imp 12060 89
imp 7375 2855
imp 12062 89
imp 12063 89
imp 12061 12064
imp 12065 89
imp 518 12066
imp 12055 12067
all 12068
all 12069
imp 7149 2644
imp 12071 89
imp 12072 89
imp 7479 12073
imp 12074 89
* 530 17
+ 12076 540
= 337 12077
imp 12078 89
all 12079
imp 12080 89
imp 7479 2855
imp 12082 89
imp 12083 89
imp 12081 12084
imp 12085 89
imp 518 12086
imp 12075 12087
all 12088
all 12089
all 12090
imp 7591 2647
imp 12092 89
* 529 17
+ 12094 292
= 337 12095
imp 12096 89
all 12097
imp 12098 89
imp 7591 2855
imp 12100 89
imp 12101 89
imp 12099 12102
imp 12103 89
imp 518 12104
imp 12093 12105
all 12106
all 12107
all 12108
all 12109
imp 7719 2647
imp 12111 89
imp 7719 2855
imp 12113 89
imp 12114 89
imp 2852 12115
imp 12116 89
imp 518 12117
imp 12112 12118
all 12119
all 12120
all 12121
all 12122
all 12123
imp 7845 2647
imp 12125 89
imp 7845 2855
imp 12127 89
imp 12128 89
imp 2852 12129
imp 12130 89
imp 518 12131
imp 12126 12132
all 12133
all 12134
all 12135
all 12136
all 12137
all 12138
spec 2869 542 3273
spec 12139 549 12140
spec 12124 550 12141
spec 12110 551 12142
spec 12091 580 12143
spec 12070 479 12144
spec 12047 5 12145
spec 12030 1 12146
mp 7051 12147 3273
= 0 1
imp 12149 89
imp 12150 518
imp 102 12151
spec 221 0 3273
spec 12152 1 12153
mp 102 12154 5177
refl 0
law 12156
subst 202 0 1 3273 12157
mp 202 3273 12158
intro 12159
mp 12150 12155 12160
mp 518 12148 12161
mp 9711 12020 12162
s 540
= 7 12164
imp 12165 89
all 12166
imp 12167 89
spec 1007 1 3273
spec 1006 541 12169
= 7052 12164
imp 12171 89
all 12172
imp 12173 89
= 180 551
imp 12175 89
all 12176
imp 12177 89
= 7159 5
imp 12179 89
all 12180
imp 12181 89
imp 12182 197
imp 12178 12183
s 541
= 776 17
imp 12186 89
all 12187
imp 12188 89
= 776 5
imp 12190 89
all 12191
imp 12192 89
imp 119 12193
imp 12189 12194
all 12195
spec 136 204 3273
spec 12196 479 12197
spec 12184 12185 12198
mp 9106 3273 3273
intro 12200
intro 12201
mp 9110 3273 12202
intro 12203
dne 12204
mp 9106 12199 12205
mp 12174 12206 3273
mp 12168 12170 12207
mp 9697 12163 12208
= 7 551
imp 12210 89
all 12211
imp 12212 89
* 580 17
+ 12214 1
= 12215 551
imp 12216 89
imp 12213 12217
imp 12218 89
+ 541 292
* 12220 12220
+ 12221 541
+ 521 12222
* 12223 12223
+ 12224 521
+ 9739 12225
* 12226 12226
+ 12227 9739
+ 12228 9760
* 12229 12229
+ 12230 12228
s 12231
+ 12232 1
= 12233 938
imp 12234 89
all 12235
imp 12236 89
+ 943 12231
= 17 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12237 12243
imp 12244 89
imp 12245 960
imp 12246 89
imp 12247 89
imp 936 12248
imp 12249 89
imp 12250 89
imp 922 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 7212 12265
imp 518 12266
imp 12219 12267
= 7 550
imp 12269 89
all 12270
imp 12271 89
* 551 5
+ 12273 1
= 12274 550
imp 12275 89
imp 12272 12276
imp 12277 89
* 520 282
+ 12279 521
+ 528 12280
* 12281 12281
+ 12282 528
+ 9595 12283
* 12284 12284
+ 12285 9595
+ 540 292
* 12287 12287
+ 12288 540
+ 520 12289
* 12290 12290
+ 12291 520
+ 12286 12292
* 12293 12293
+ 12294 12286
+ 12295 9906
* 12296 12296
+ 12297 12295
s 12298
+ 12299 1
= 12300 938
imp 12301 89
all 12302
imp 12303 89
+ 943 12298
= 17 12305
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 12304 12310
imp 12311 89
imp 12312 960
imp 12313 89
imp 12314 89
imp 936 12315
imp 12316 89
imp 12317 89
imp 922 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 7314 12332
imp 518 12333
imp 12278 12334
all 12335
= 7 549
imp 12337 89
all 12338
imp 12339 89
+ 12001 1
= 12341 549
imp 12342 89
imp 12340 12343
imp 12344 89
+ 550 281
* 12346 12346
+ 12347 550
+ 549 12348
* 12349 12349
+ 12350 549
+ 548 12351
* 12352 12352
+ 12353 548
+ 539 12354
* 12355 12355
+ 12356 539
s 12357
+ 12358 1
= 12359 938
imp 12360 89
all 12361
imp 12362 89
+ 943 12357
= 17 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12363 12369
imp 12370 89
imp 12371 960
imp 12372 89
imp 12373 89
imp 936 12374
imp 12375 89
imp 12376 89
imp 922 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
* 521 282
+ 12392 528
* 519 282
+ 12394 520
+ 521 12395
* 12396 12396
+ 12397 521
+ 12393 12398
* 12399 12399
+ 12400 12393
+ 530 292
* 12402 12402
+ 12403 530
+ 519 12404
* 12405 12405
+ 12406 519
+ 12401 12407
* 12408 12408
+ 12409 12401
+ 281 550
* 12411 12411
+ 12412 281
+ 540 12413
* 12414 12414
+ 12415 540
+ 605 12416
* 12417 12417
+ 12418 605
+ 12410 12419
* 12420 12420
+ 12421 12410
s 12422
+ 12423 1
= 12424 938
imp 12425 89
all 12426
imp 12427 89
+ 943 12422
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 960
imp 12437 89
imp 12438 89
imp 936 12439
imp 12440 89
imp 12441 89
imp 922 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12391 12456
imp 518 12457
imp 12345 12458
all 12459
all 12460
= 7 542
imp 12462 89
all 12463
imp 12464 89
* 549 5
+ 12466 1
= 12467 542
imp 12468 89
imp 12465 12469
imp 12470 89
+ 542 2074
* 12472 12472
+ 12473 542
+ 2940 12474
* 12475 12475
+ 12476 2940
+ 7503 12477
* 12478 12478
+ 12479 7503
s 12480
+ 12481 1
= 12482 938
imp 12483 89
all 12484
imp 12485 89
+ 943 12480
= 17 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12486 12492
imp 12493 89
imp 12494 960
imp 12495 89
imp 12496 89
imp 936 12497
imp 12498 89
imp 12499 89
imp 922 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
* 7494 282
+ 12515 519
+ 520 12516
* 12517 12517
+ 12518 520
+ 12280 12519
* 12520 12520
+ 12521 12280
+ 529 292
* 12523 12523
+ 12524 529
+ 7494 12525
* 12526 12526
+ 12527 7494
+ 12522 12528
* 12529 12529
+ 12530 12522
+ 530 2287
* 12532 12532
+ 12533 530
+ 10176 12534
* 12535 12535
+ 12536 10176
+ 12531 12537
* 12538 12538
+ 12539 12531
s 12540
+ 12541 1
= 12542 938
imp 12543 89
all 12544
imp 12545 89
+ 943 12540
= 17 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12554 960
imp 12555 89
imp 12556 89
imp 936 12557
imp 12558 89
imp 12559 89
imp 922 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12514 12574
imp 518 12575
imp 12471 12576
all 12577
all 12578
all 12579
= 7 541
imp 12581 89
all 12582
imp 12583 89
+ 11864 1
= 12585 541
imp 12586 89
imp 12584 12587
imp 12588 89
+ 1793 2077
* 12590 12590
+ 12591 1793
+ 7615 12592
* 12593 12593
+ 12594 7615
s 12595
+ 12596 1
= 12597 938
imp 12598 89
all 12599
imp 12600 89
+ 943 12595
= 17 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
imp 12609 960
imp 12610 89
imp 12611 89
imp 936 12612
imp 12613 89
imp 12614 89
imp 922 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
* 7606 282
+ 12630 7494
+ 519 12631
* 12632 12632
+ 12633 519
+ 12395 12634
* 12635 12635
+ 12636 12395
+ 528 292
* 12638 12638
+ 12639 528
+ 7606 12640
* 12641 12641
+ 12642 7606
+ 12637 12643
* 12644 12644
+ 12645 12637
+ 273 10330
* 12647 12647
+ 12648 273
+ 529 2287
* 12650 12650
+ 12651 529
+ 12649 12652
* 12653 12653
+ 12654 12649
+ 12646 12655
* 12656 12656
+ 12657 12646
s 12658
+ 12659 1
= 12660 938
imp 12661 89
all 12662
imp 12663 89
+ 943 12658
= 17 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12664 12670
imp 12671 89
imp 12672 960
imp 12673 89
imp 12674 89
imp 936 12675
imp 12676 89
imp 12677 89
imp 922 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12629 12692
imp 518 12693
imp 12589 12694
all 12695
all 12696
all 12697
all 12698
= 7 540
imp 12700 89
all 12701
imp 12702 89
* 541 5
+ 12704 1
= 12705 540
imp 12706 89
imp 12703 12707
imp 12708 89
+ 529 272
* 12710 12710
+ 12711 529
+ 528 12712
* 12713 12713
+ 12714 528
+ 12715 2077
* 12716 12716
+ 12717 12715
+ 7743 12718
* 12719 12719
+ 12720 7743
s 12721
+ 12722 1
= 12723 938
imp 12724 89
all 12725
imp 12726 89
+ 943 12721
= 17 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 12734 89
imp 12735 960
imp 12736 89
imp 12737 89
imp 936 12738
imp 12739 89
imp 12740 89
imp 922 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
* 7734 282
+ 12756 7606
+ 7494 12757
* 12758 12758
+ 12759 7494
+ 12516 12760
* 12761 12761
+ 12762 12516
+ 521 292
* 12764 12764
+ 12765 521
+ 7734 12766
* 12767 12767
+ 12768 7734
+ 12763 12769
* 12770 12770
+ 12771 12763
+ 272 529
* 12773 12773
+ 12774 272
+ 273 12775
* 12776 12776
+ 12777 273
+ 528 2287
* 12779 12779
+ 12780 528
+ 12778 12781
* 12782 12782
+ 12783 12778
+ 12772 12784
* 12785 12785
+ 12786 12772
s 12787
+ 12788 1
= 12789 938
imp 12790 89
all 12791
imp 12792 89
+ 943 12787
= 17 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 12793 12799
imp 12800 89
imp 12801 960
imp 12802 89
imp 12803 89
imp 936 12804
imp 12805 89
imp 12806 89
imp 922 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12755 12821
imp 518 12822
imp 12709 12823
all 12824
all 12825
all 12826
all 12827
all 12828
= 7 530
imp 12830 89
all 12831
imp 12832 89
* 540 5
+ 12834 1
= 12835 530
imp 12836 89
imp 12833 12837
imp 12838 89
+ 521 2068
* 12840 12840
+ 12841 521
+ 12842 2077
* 12843 12843
+ 12844 12842
+ 7869 12845
* 12846 12846
+ 12847 7869
s 12848
+ 12849 1
= 12850 938
imp 12851 89
all 12852
imp 12853 89
+ 943 12848
= 17 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12862 960
imp 12863 89
imp 12864 89
imp 936 12865
imp 12866 89
imp 12867 89
imp 922 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
* 7860 282
+ 12883 7734
+ 7606 12884
* 12885 12885
+ 12886 7606
+ 12631 12887
* 12888 12888
+ 12889 12631
+ 520 292
* 12891 12891
+ 12892 520
+ 7860 12893
* 12894 12894
+ 12895 7860
+ 12890 12896
* 12897 12897
+ 12898 12890
+ 521 2287
* 12900 12900
+ 12901 521
+ 2284 12902
* 12903 12903
+ 12904 2284
+ 12899 12905
* 12906 12906
+ 12907 12899
s 12908
+ 12909 1
= 12910 938
imp 12911 89
all 12912
imp 12913 89
+ 943 12908
= 17 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
imp 12922 960
imp 12923 89
imp 12924 89
imp 936 12925
imp 12926 89
imp 12927 89
imp 922 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12882 12942
imp 518 12943
imp 12839 12944
all 12945
all 12946
all 12947
all 12948
all 12949
all 12950
= 7 529
imp 12952 89
all 12953
imp 12954 89
* 530 5
+ 12956 1
= 12957 529
imp 12958 89
imp 12955 12959
imp 12960 89
+ 7990 2080
* 12962 12962
+ 12963 7990
s 12964
+ 12965 1
= 12966 938
imp 12967 89
all 12968
imp 12969 89
+ 943 12964
= 17 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12970 12976
imp 12977 89
imp 12978 960
imp 12979 89
imp 12980 89
imp 936 12981
imp 12982 89
imp 12983 89
imp 922 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
* 7981 282
+ 12999 7860
+ 7734 13000
* 13001 13001
+ 13002 7734
+ 12757 13003
* 13004 13004
+ 13005 12757
+ 519 292
* 13007 13007
+ 13008 519
+ 7981 13009
* 13010 13010
+ 13011 7981
+ 13006 13012
* 13013 13013
+ 13014 13006
+ 13015 2293
* 13016 13016
+ 13017 13015
s 13018
+ 13019 1
= 13020 938
imp 13021 89
all 13022
imp 13023 89
+ 943 13018
= 17 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13024 13030
imp 13031 89
imp 13032 960
imp 13033 89
imp 13034 89
imp 936 13035
imp 13036 89
imp 13037 89
imp 922 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 12998 13052
imp 518 13053
imp 12961 13054
all 13055
all 13056
all 13057
all 13058
all 13059
all 13060
all 13061
= 510 528
imp 13063 89
imp 508 13064
imp 13065 89
+ 7606 369
* 13067 13067
+ 13068 7606
+ 7734 13069
* 13070 13070
+ 13071 7734
+ 8121 13072
* 13073 13073
+ 13074 8121
+ 13075 2080
* 13076 13076
+ 13077 13075
s 13078
+ 13079 1
= 13080 938
imp 13081 89
all 13082
imp 13083 89
+ 943 13078
= 17 13085
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 13084 13090
imp 13091 89
imp 13092 960
imp 13093 89
imp 13094 89
imp 936 13095
imp 13096 89
imp 13097 89
imp 922 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
* 8115 282
+ 13113 7981
+ 7860 13114
* 13115 13115
+ 13116 7860
+ 12884 13117
* 13118 13118
+ 13119 12884
+ 8115 2272
* 13121 13121
+ 13122 8115
+ 13120 13123
* 13124 13124
+ 13125 13120
+ 13126 2293
* 13127 13127
+ 13128 13126
s 13129
+ 13130 1
= 13131 938
imp 13132 89
all 13133
imp 13134 89
+ 943 13129
= 17 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 13143 960
imp 13144 89
imp 13145 89
imp 936 13146
imp 13147 89
imp 13148 89
imp 922 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13112 13163
imp 518 13164
imp 13066 13165
all 13166
all 13167
all 13168
all 13169
all 13170
all 13171
all 13172
all 13173
+ 7860 2059
* 13175 13175
+ 13176 7860
+ 8250 13177
* 13178 13178
+ 13179 8250
+ 13180 2080
* 13181 13181
+ 13182 13180
s 13183
+ 13184 1
= 13185 938
imp 13186 89
all 13187
imp 13188 89
+ 943 13183
= 17 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
imp 13197 960
imp 13198 89
imp 13199 89
imp 936 13200
imp 13201 89
imp 13202 89
imp 922 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
* 8244 282
+ 13218 8115
+ 7981 13219
* 13220 13220
+ 13221 7981
+ 13000 13222
* 13223 13223
+ 13224 13000
+ 8244 2272
* 13226 13226
+ 13227 8244
+ 13225 13228
* 13229 13229
+ 13230 13225
+ 13231 2293
* 13232 13232
+ 13233 13231
s 13234
+ 13235 1
= 13236 938
imp 13237 89
all 13238
imp 13239 89
+ 943 13234
= 17 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
imp 13248 960
imp 13249 89
imp 13250 89
imp 936 13251
imp 13252 89
imp 13253 89
imp 922 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13217 13268
imp 518 13269
imp 514 13270
all 13271
all 13272
all 13273
all 13274
all 13275
all 13276
all 13277
all 13278
all 13279
+ 8365 2062
* 13281 13281
+ 13282 8365
+ 13283 2080
* 13284 13284
+ 13285 13283
s 13286
+ 13287 1
= 13288 938
imp 13289 89
all 13290
imp 13291 89
+ 943 13286
= 17 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
imp 13300 960
imp 13301 89
imp 13302 89
imp 936 13303
imp 13304 89
imp 13305 89
imp 922 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
+ 13113 580
* 8359 282
+ 13322 8244
+ 8115 13323
* 13324 13324
+ 13325 8115
+ 13321 13326
* 13327 13327
+ 13328 13321
+ 8359 2272
* 13330 13330
+ 13331 8359
+ 13329 13332
* 13333 13333
+ 13334 13329
+ 13335 2293
* 13336 13336
+ 13337 13335
s 13338
+ 13339 1
= 13340 938
imp 13341 89
all 13342
imp 13343 89
+ 943 13338
= 17 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13344 13350
imp 13351 89
imp 13352 960
imp 13353 89
imp 13354 89
imp 936 13355
imp 13356 89
imp 13357 89
imp 922 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13320 13372
imp 518 13373
imp 514 13374
all 13375
all 13376
all 13377
all 13378
all 13379
all 13380
all 13381
all 13382
all 13383
all 13384
+ 8359 551
* 13386 13386
+ 13387 8359
+ 8478 13388
* 13389 13389
+ 13390 8478
+ 13391 2062
* 13392 13392
+ 13393 13391
+ 13394 2080
* 13395 13395
+ 13396 13394
s 13397
+ 13398 1
= 13399 938
imp 13400 89
all 13401
imp 13402 89
+ 943 13397
= 17 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 960
imp 13412 89
imp 13413 89
imp 936 13414
imp 13415 89
imp 13416 89
imp 922 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
* 8478 282
+ 13432 8359
+ 551 13433
* 13434 13434
+ 13435 551
+ 2261 13436
* 13437 13437
+ 13438 2261
+ 8478 2272
* 13440 13440
+ 13441 8478
+ 13439 13442
* 13443 13443
+ 13444 13439
+ 13445 2293
* 13446 13446
+ 13447 13445
s 13448
+ 13449 1
= 13450 938
imp 13451 89
all 13452
imp 13453 89
+ 943 13448
= 17 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
imp 13462 960
imp 13463 89
imp 13464 89
imp 936 13465
imp 13466 89
imp 13467 89
imp 922 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13431 13482
imp 518 13483
imp 514 13484
all 13485
all 13486
all 13487
all 13488
all 13489
all 13490
all 13491
all 13492
all 13493
all 13494
all 13495
+ 8592 554
* 13497 13497
+ 13498 8592
+ 13499 2062
* 13500 13500
+ 13501 13499
+ 13502 2080
* 13503 13503
+ 13504 13502
s 13505
+ 13506 1
= 13507 938
imp 13508 89
all 13509
imp 13510 89
+ 943 13505
= 17 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 960
imp 13520 89
imp 13521 89
imp 936 13522
imp 13523 89
imp 13524 89
imp 922 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
* 8592 282
+ 13540 550
+ 551 13541
* 13542 13542
+ 13543 551
+ 2261 13544
* 13545 13545
+ 13546 2261
+ 8592 2272
* 13548 13548
+ 13549 8592
+ 13547 13550
* 13551 13551
+ 13552 13547
+ 13553 2293
* 13554 13554
+ 13555 13553
s 13556
+ 13557 1
= 13558 938
imp 13559 89
all 13560
imp 13561 89
+ 943 13556
= 17 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13562 13568
imp 13569 89
imp 13570 960
imp 13571 89
imp 13572 89
imp 936 13573
imp 13574 89
imp 13575 89
imp 922 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13539 13590
imp 518 13591
imp 514 13592
all 13593
all 13594
all 13595
all 13596
all 13597
all 13598
all 13599
all 13600
all 13601
all 13602
all 13603
all 13604
spec 2346 542 3273
spec 13605 549 13606
spec 13496 550 13607
spec 13385 551 13608
spec 13280 580 13609
spec 13174 479 13610
spec 13062 369 13611
spec 12951 370 13612
spec 12829 271 13613
spec 12699 272 13614
spec 12580 273 13615
spec 12461 280 13616
spec 12336 5 13617
spec 12268 1 13618
mp 9111 13619 3273
mp 518 13620 12161
mp 7096 13621 3273
mp 9693 12209 13622
+ 7059 2080
* 13624 13624
+ 13625 7059
s 13626
+ 13627 1
= 13628 938
imp 13629 89
all 13630
imp 13631 89
+ 943 13626
= 17 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13632 13638
imp 13639 89
imp 13640 960
imp 13641 89
imp 13642 89
imp 936 13643
imp 13644 89
imp 13645 89
imp 922 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
+ 7172 385
* 13661 13661
+ 13662 7172
s 13663
+ 13664 1
= 13665 938
imp 13666 89
all 13667
imp 13668 89
+ 943 13663
= 17 13670
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 13677 960
imp 13678 89
imp 13679 89
imp 936 13680
imp 13681 89
imp 13682 89
imp 922 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
+ 12228 9147
* 13698 13698
+ 13699 12228
s 13700
+ 13701 1
= 13702 938
imp 13703 89
all 13704
imp 13705 89
+ 943 13700
= 17 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 960
imp 13715 89
imp 13716 89
imp 936 13717
imp 13718 89
imp 13719 89
imp 922 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13697 13734
imp 518 13735
imp 12219 13736
+ 1903 7252
* 13738 13738
+ 13739 1903
s 13740
+ 13741 1
= 13742 938
imp 13743 89
all 13744
imp 13745 89
+ 943 13740
= 17 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
imp 13754 960
imp 13755 89
imp 13756 89
imp 936 13757
imp 13758 89
imp 13759 89
imp 922 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
+ 12295 9390
* 13775 13775
+ 13776 12295
s 13777
+ 13778 1
= 13779 938
imp 13780 89
all 13781
imp 13782 89
+ 943 13777
= 17 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
imp 13791 960
imp 13792 89
imp 13793 89
imp 936 13794
imp 13795 89
imp 13796 89
imp 922 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13774 13811
imp 518 13812
imp 12278 13813
all 13814
+ 271 281
* 13816 13816
+ 13817 271
+ 370 13818
* 13819 13819
+ 13820 370
+ 2062 13821
* 13822 13822
+ 13823 2062
+ 539 13824
* 13825 13825
+ 13826 539
s 13827
+ 13828 1
= 13829 938
imp 13830 89
all 13831
imp 13832 89
+ 943 13827
= 17 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13833 13839
imp 13840 89
imp 13841 960
imp 13842 89
imp 13843 89
imp 936 13844
imp 13845 89
imp 13846 89
imp 922 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
+ 281 271
* 13862 13862
+ 13863 281
+ 580 13864
* 13865 13865
+ 13866 580
+ 9357 13867
* 13868 13868
+ 13869 9357
+ 12410 13870
* 13871 13871
+ 13872 12410
s 13873
+ 13874 1
= 13875 938
imp 13876 89
all 13877
imp 13878 89
+ 943 13873
= 17 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 13887 960
imp 13888 89
imp 13889 89
imp 936 13890
imp 13891 89
imp 13892 89
imp 922 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13861 13907
imp 518 13908
imp 12345 13909
all 13910
all 13911
+ 369 2074
* 13913 13913
+ 13914 369
+ 2782 13915
* 13916 13916
+ 13917 2782
+ 7503 13918
* 13919 13919
+ 13920 7503
s 13921
+ 13922 1
= 13923 938
imp 13924 89
all 13925
imp 13926 89
+ 943 13921
= 17 13928
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 13927 13933
imp 13934 89
imp 13935 960
imp 13936 89
imp 13937 89
imp 936 13938
imp 13939 89
imp 13940 89
imp 922 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
+ 551 2287
* 13956 13956
+ 13957 551
+ 9420 13958
* 13959 13959
+ 13960 9420
+ 12531 13961
* 13962 13962
+ 13963 12531
s 13964
+ 13965 1
= 13966 938
imp 13967 89
all 13968
imp 13969 89
+ 943 13964
= 17 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13970 13976
imp 13977 89
imp 13978 960
imp 13979 89
imp 13980 89
imp 936 13981
imp 13982 89
imp 13983 89
imp 922 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13955 13998
imp 518 13999
imp 12471 14000
all 14001
all 14002
all 14003
+ 1808 2077
* 14005 14005
+ 14006 1808
+ 7615 14007
* 14008 14008
+ 14009 7615
s 14010
+ 14011 1
= 14012 938
imp 14013 89
all 14014
imp 14015 89
+ 943 14010
= 17 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14016 14022
imp 14023 89
imp 14024 960
imp 14025 89
imp 14026 89
imp 936 14027
imp 14028 89
imp 14029 89
imp 922 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
+ 273 9900
* 14045 14045
+ 14046 273
+ 550 2287
* 14048 14048
+ 14049 550
+ 14047 14050
* 14051 14051
+ 14052 14047
+ 12646 14053
* 14054 14054
+ 14055 12646
s 14056
+ 14057 1
= 14058 938
imp 14059 89
all 14060
imp 14061 89
+ 943 14056
= 17 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14062 14068
imp 14069 89
imp 14070 960
imp 14071 89
imp 14072 89
imp 936 14073
imp 14074 89
imp 14075 89
imp 922 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14044 14090
imp 518 14091
imp 12589 14092
all 14093
all 14094
all 14095
all 14096
+ 550 272
* 14098 14098
+ 14099 550
+ 549 14100
* 14101 14101
+ 14102 549
+ 14103 2077
* 14104 14104
+ 14105 14103
+ 7743 14106
* 14107 14107
+ 14108 7743
s 14109
+ 14110 1
= 14111 938
imp 14112 89
all 14113
imp 14114 89
+ 943 14109
= 17 14116
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 14115 14121
imp 14122 89
imp 14123 960
imp 14124 89
imp 14125 89
imp 936 14126
imp 14127 89
imp 14128 89
imp 922 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
+ 272 550
* 14144 14144
+ 14145 272
+ 273 14146
* 14147 14147
+ 14148 273
+ 549 2287
* 14150 14150
+ 14151 549
+ 14149 14152
* 14153 14153
+ 14154 14149
+ 12772 14155
* 14156 14156
+ 14157 12772
s 14158
+ 14159 1
= 14160 938
imp 14161 89
all 14162
imp 14163 89
+ 943 14158
= 17 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14164 14170
imp 14171 89
imp 14172 960
imp 14173 89
imp 14174 89
imp 936 14175
imp 14176 89
imp 14177 89
imp 922 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14143 14192
imp 518 14193
imp 12709 14194
all 14195
all 14196
all 14197
all 14198
all 14199
+ 542 2068
* 14201 14201
+ 14202 542
+ 14203 2077
* 14204 14204
+ 14205 14203
+ 7869 14206
* 14207 14207
+ 14208 7869
s 14209
+ 14210 1
= 14211 938
imp 14212 89
all 14213
imp 14214 89
+ 943 14209
= 17 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 14215 14221
imp 14222 89
imp 14223 960
imp 14224 89
imp 14225 89
imp 936 14226
imp 14227 89
imp 14228 89
imp 922 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
+ 542 2287
* 14244 14244
+ 14245 542
+ 2284 14246
* 14247 14247
+ 14248 2284
+ 12899 14249
* 14250 14250
+ 14251 12899
s 14252
+ 14253 1
= 14254 938
imp 14255 89
all 14256
imp 14257 89
+ 943 14252
= 17 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14258 14264
imp 14265 89
imp 14266 960
imp 14267 89
imp 14268 89
imp 936 14269
imp 14270 89
imp 14271 89
imp 922 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14243 14286
imp 518 14287
imp 12839 14288
all 14289
all 14290
all 14291
all 14292
all 14293
all 14294
spec 13062 281 13611
spec 14295 282 14296
spec 14200 292 14297
spec 14097 138 14298
spec 14004 123 14299
spec 13912 17 14300
spec 13815 5 14301
spec 13737 1 14302
mp 9111 14303 3273
mp 518 14304 12161
mp 13660 14305 3273
mp 9647 13623 14306
mp 9148 9591 14307
mp 9132 3273 14308
intro 14309
+ 1967 0
= 14311 580
imp 14312 89
imp 2916 14313
imp 14314 89
= 17 204
imp 14316 89
all 14317
= 5 0
imp 14319 89
spec 209 5 3273
= 7159 0
imp 14322 89
all 14323
imp 14324 89
= 7276 5
imp 14326 89
all 14327
imp 14328 89
imp 14329 518
imp 7042 14330
spec 9053 580 9054
spec 14331 0 14332
mp 7048 3273 3273
intro 14334
intro 14335
mp 7050 3273 14336
intro 14337
dne 14338
mp 7045 3273 3273
intro 14340
intro 14341
mp 7047 14339 14342
intro 14343
dne 14344
mp 6936 3273 3273
intro 14346
intro 14347
mp 7044 14345 14348
intro 14349
dne 14350
mp 6936 14333 14351
= 580 0
= 551 1
imp 14354 14329
spec 121 580 3273
spec 14355 0 14356
* 479 0
+ 14358 0
* 580 0
+ 14360 0
= 14361 1
mp 14312 3273 3273
intro 14363
intro 14364
mp 14314 3273 14365
intro 14366
dne 14367
* 580 1
+ 14369 0
= 14361 14370
subst 6341 5 0 3273 6343
refl 14359
law 14373
subst 14371 0 5 14372 14374
subst 14362 14311 580 14368 14375
= 1 14361
add0 0
law 14378
= 14361 3574
mul0 479
law 14381
subst 14380 14358 0 14382 14374
subst 14362 3066 0 14379 14383
subst 14377 14359 0 14384 14374
subst 12149 14359 580 14376 14385
subst 202 0 580 14386 12157
mp 14353 14357 14387
mp 14325 14352 14388
mp 9043 9044 14389
intro 14390
mp 14320 14321 14391
= 7252 9174
* 580 204
+ 14394 0
= 14395 551
imp 14396 89
imp 6936 14397
imp 14398 89
= 7354 1
* 541 1
+ 14401 542
+ 14402 549
* 14403 14403
+ 14404 14402
+ 541 14405
* 14406 14406
+ 14407 541
* 549 1
+ 14409 550
+ 580 580
* 14411 14411
+ 14412 580
+ 14410 14413
* 14414 14414
+ 14415 14410
+ 14408 14416
* 14417 14417
+ 14418 14408
+ 2077 413
* 14420 14420
+ 14421 2077
= 1 14422
* 551 204
+ 14424 0
= 14425 550
imp 14426 89
imp 7042 14427
imp 14428 89
* 540 1
+ 14430 541
+ 14431 542
* 14432 14432
+ 14433 14431
+ 540 14434
* 14435 14435
+ 14436 540
* 542 1
+ 14438 549
+ 551 551
* 14440 14440
+ 14441 551
+ 14439 14442
* 14443 14443
+ 14444 14439
+ 14437 14445
* 14446 14446
+ 14447 14437
= 14422 14448
imp 13774 14449
imp 14429 14450
* 550 204
+ 14452 0
= 14453 549
imp 14454 89
imp 2912 14455
imp 14456 89
+ 271 282
* 14458 14458
+ 14459 271
+ 370 14460
* 14461 14461
+ 14462 370
+ 2062 14463
* 14464 14464
+ 14465 2062
+ 539 14466
* 14467 14467
+ 14468 539
s 14469
+ 14470 1
= 14471 938
imp 14472 89
all 14473
imp 14474 89
+ 943 14469
= 17 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14483 960
imp 14484 89
imp 14485 89
imp 936 14486
imp 14487 89
imp 14488 89
imp 922 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
* 3878 3878
+ 14504 282
+ 281 14505
* 14506 14506
+ 14507 281
+ 382 14508
* 14509 14509
+ 14510 382
* 530 1
+ 14512 540
+ 14513 541
* 14514 14514
+ 14515 14513
+ 530 14516
* 14517 14517
+ 14518 530
+ 550 550
* 14520 14520
+ 14521 550
+ 14402 14522
* 14523 14523
+ 14524 14402
+ 14519 14525
* 14526 14526
+ 14527 14519
= 14511 14528
imp 14503 14529
imp 14457 14530
all 14531
* 549 204
+ 14533 0
= 14534 542
imp 14535 89
imp 6932 14536
imp 14537 89
+ 369 285
* 14539 14539
+ 14540 369
+ 2782 14541
* 14542 14542
+ 14543 2782
+ 7503 14544
* 14545 14545
+ 14546 7503
s 14547
+ 14548 1
= 14549 938
imp 14550 89
all 14551
imp 14552 89
+ 943 14547
= 17 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14561 960
imp 14562 89
imp 14563 89
imp 936 14564
imp 14565 89
imp 14566 89
imp 922 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
+ 280 239
* 14582 14582
+ 14583 280
+ 279 14584
* 14585 14585
+ 14586 279
* 529 1
+ 14588 530
+ 14589 540
* 14590 14590
+ 14591 14589
+ 529 14592
* 14593 14593
+ 14594 529
+ 549 549
* 14596 14596
+ 14597 549
+ 14431 14598
* 14599 14599
+ 14600 14431
+ 14595 14601
* 14602 14602
+ 14603 14595
= 14587 14604
imp 14581 14605
imp 14538 14606
all 14607
all 14608
* 542 204
+ 14610 0
= 14611 541
imp 14612 89
imp 7038 14613
imp 14614 89
+ 1808 288
* 14616 14616
+ 14617 1808
+ 7615 14618
* 14619 14619
+ 14620 7615
s 14621
+ 14622 1
= 14623 938
imp 14624 89
all 14625
imp 14626 89
+ 943 14621
= 17 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14627 14633
imp 14634 89
imp 14635 960
imp 14636 89
imp 14637 89
imp 936 14638
imp 14639 89
imp 14640 89
imp 922 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
+ 2071 416
* 14656 14656
+ 14657 2071
* 528 1
+ 14659 529
+ 14660 530
* 14661 14661
+ 14662 14660
+ 528 14663
* 14664 14664
+ 14665 528
+ 542 542
* 14667 14667
+ 14668 542
+ 14513 14669
* 14670 14670
+ 14671 14513
+ 14666 14672
* 14673 14673
+ 14674 14666
= 14658 14675
imp 14655 14676
imp 14615 14677
all 14678
all 14679
all 14680
* 541 204
+ 14682 0
= 14683 540
imp 14684 89
imp 7149 14685
imp 14686 89
+ 550 273
* 14688 14688
+ 14689 550
+ 549 14690
* 14691 14691
+ 14692 549
+ 14693 288
* 14694 14694
+ 14695 14693
+ 7743 14696
* 14697 14697
+ 14698 7743
s 14699
+ 14700 1
= 14701 938
imp 14702 89
all 14703
imp 14704 89
+ 943 14699
= 17 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 14705 14711
imp 14712 89
imp 14713 960
imp 14714 89
imp 14715 89
imp 936 14716
imp 14717 89
imp 14718 89
imp 922 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
+ 370 138
* 14734 14734
+ 14735 370
+ 369 14736
* 14737 14737
+ 14738 369
+ 14739 416
* 14740 14740
+ 14741 14739
* 521 1
+ 14743 528
+ 14744 529
* 14745 14745
+ 14746 14744
+ 521 14747
* 14748 14748
+ 14749 521
+ 541 541
* 14751 14751
+ 14752 541
+ 14589 14753
* 14754 14754
+ 14755 14589
+ 14750 14756
* 14757 14757
+ 14758 14750
= 14742 14759
imp 14733 14760
imp 14687 14761
all 14762
all 14763
all 14764
all 14765
* 540 204
+ 14767 0
= 14768 530
imp 14769 89
imp 7266 14770
imp 14771 89
+ 542 276
* 14773 14773
+ 14774 542
+ 14775 288
* 14776 14776
+ 14777 14775
+ 7869 14778
* 14779 14779
+ 14780 7869
s 14781
+ 14782 1
= 14783 938
imp 14784 89
all 14785
imp 14786 89
+ 943 14781
= 17 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14787 14793
imp 14794 89
imp 14795 960
imp 14796 89
imp 14797 89
imp 936 14798
imp 14799 89
imp 14800 89
imp 922 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
+ 479 410
* 14816 14816
+ 14817 479
+ 14818 416
* 14819 14819
+ 14820 14818
* 520 1
+ 14822 521
+ 14823 528
* 14824 14824
+ 14825 14823
+ 520 14826
* 14827 14827
+ 14828 520
+ 540 540
* 14830 14830
+ 14831 540
+ 14660 14832
* 14833 14833
+ 14834 14660
+ 14829 14835
* 14836 14836
+ 14837 14829
= 14821 14838
imp 14815 14839
imp 14772 14840
all 14841
all 14842
all 14843
all 14844
all 14845
* 530 204
+ 14847 0
= 14848 529
imp 14849 89
imp 7375 14850
imp 14851 89
+ 7990 291
* 14853 14853
+ 14854 7990
s 14855
+ 14856 1
= 14857 938
imp 14858 89
all 14859
imp 14860 89
+ 943 14855
= 17 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
imp 14869 960
imp 14870 89
imp 14871 89
imp 936 14872
imp 14873 89
imp 14874 89
imp 922 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
* 519 1
+ 14890 520
+ 14891 521
* 14892 14892
+ 14893 14891
+ 519 14894
* 14895 14895
+ 14896 519
+ 530 530
* 14898 14898
+ 14899 530
+ 14744 14900
* 14901 14901
+ 14902 14744
+ 14897 14903
* 14904 14904
+ 14905 14897
= 419 14906
imp 14889 14907
imp 14852 14908
all 14909
all 14910
all 14911
all 14912
all 14913
all 14914
= 2113 528
imp 14916 89
imp 2111 14917
imp 14918 89
+ 7606 370
* 14920 14920
+ 14921 7606
+ 7734 14922
* 14923 14923
+ 14924 7734
+ 8121 14925
* 14926 14926
+ 14927 8121
+ 14928 291
* 14929 14929
+ 14930 14928
s 14931
+ 14932 1
= 14933 938
imp 14934 89
all 14935
imp 14936 89
+ 943 14931
= 17 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14937 14943
imp 14944 89
imp 14945 960
imp 14946 89
imp 14947 89
imp 936 14948
imp 14949 89
imp 14950 89
imp 922 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
* 7494 1
+ 14966 519
+ 14967 520
* 14968 14968
+ 14969 14967
+ 7494 14970
* 14971 14971
+ 14972 7494
+ 14823 2130
* 14974 14974
+ 14975 14823
+ 14973 14976
* 14977 14977
+ 14978 14973
= 419 14979
imp 14965 14980
imp 14919 14981
all 14982
all 14983
all 14984
all 14985
all 14986
all 14987
all 14988
+ 7860 1811
* 14990 14990
+ 14991 7860
+ 8250 14992
* 14993 14993
+ 14994 8250
+ 14995 291
* 14996 14996
+ 14997 14995
s 14998
+ 14999 1
= 15000 938
imp 15001 89
all 15002
imp 15003 89
+ 943 14998
= 17 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15004 15010
imp 15011 89
imp 15012 960
imp 15013 89
imp 15014 89
imp 936 15015
imp 15016 89
imp 15017 89
imp 922 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
* 7606 1
+ 15033 7494
+ 15034 519
* 15035 15035
+ 15036 15034
+ 7606 15037
* 15038 15038
+ 15039 7606
+ 14891 2130
* 15041 15041
+ 15042 14891
+ 15040 15043
* 15044 15044
+ 15045 15040
= 419 15046
imp 15032 15047
imp 2117 15048
all 15049
all 15050
all 15051
all 15052
all 15053
all 15054
all 15055
all 15056
+ 8365 1814
* 15058 15058
+ 15059 8365
+ 15060 291
* 15061 15061
+ 15062 15060
s 15063
+ 15064 1
= 15065 938
imp 15066 89
all 15067
imp 15068 89
+ 943 15063
= 17 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15069 15075
imp 15076 89
imp 15077 960
imp 15078 89
imp 15079 89
imp 936 15080
imp 15081 89
imp 15082 89
imp 922 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
* 7734 1
+ 15098 7606
+ 15099 7494
* 15100 15100
+ 15101 15099
+ 7734 15102
* 15103 15103
+ 15104 7734
+ 14966 273
+ 15106 2130
* 15107 15107
+ 15108 15106
+ 15105 15109
* 15110 15110
+ 15111 15105
= 419 15112
imp 15097 15113
imp 2117 15114
all 15115
all 15116
all 15117
all 15118
all 15119
all 15120
all 15121
all 15122
all 15123
+ 8359 580
* 15125 15125
+ 15126 8359
+ 8478 15127
* 15128 15128
+ 15129 8478
+ 15130 1814
* 15131 15131
+ 15132 15130
+ 15133 291
* 15134 15134
+ 15135 15133
s 15136
+ 15137 1
= 15138 938
imp 15139 89
all 15140
imp 15141 89
+ 943 15136
= 17 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15142 15148
imp 15149 89
imp 15150 960
imp 15151 89
imp 15152 89
imp 936 15153
imp 15154 89
imp 15155 89
imp 922 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
* 7860 1
+ 15171 7734
+ 15172 272
* 15173 15173
+ 15174 15172
+ 7860 15175
* 15176 15176
+ 15177 7860
+ 15178 2133
* 15179 15179
+ 15180 15178
= 419 15181
imp 15170 15182
imp 2117 15183
all 15184
all 15185
all 15186
all 15187
all 15188
all 15189
all 15190
all 15191
all 15192
all 15193
+ 8592 1805
* 15195 15195
+ 15196 8592
+ 15197 1814
* 15198 15198
+ 15199 15197
+ 15200 291
* 15201 15201
+ 15202 15200
s 15203
+ 15204 1
= 15205 938
imp 15206 89
all 15207
imp 15208 89
+ 943 15203
= 17 15210
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 15209 15215
imp 15216 89
imp 15217 960
imp 15218 89
imp 15219 89
imp 936 15220
imp 15221 89
imp 15222 89
imp 922 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
* 7981 1
+ 15238 271
+ 15239 272
* 15240 15240
+ 15241 15239
+ 7981 15242
* 15243 15243
+ 15244 7981
+ 15245 2133
* 15246 15246
+ 15247 15245
= 419 15248
imp 15237 15249
imp 2117 15250
all 15251
all 15252
all 15253
all 15254
all 15255
all 15256
all 15257
all 15258
all 15259
all 15260
all 15261
spec 2224 541 3273
spec 15262 542 15263
spec 15194 549 15264
spec 15124 550 15265
spec 15057 551 15266
spec 14989 580 15267
spec 14915 280 15268
spec 14846 281 15269
spec 14766 282 15270
spec 14681 292 15271
spec 14609 138 15272
spec 14532 123 15273
spec 14451 1 15274
mp 14399 15275 3273
mp 13697 15276 3273
refl 9174
law 15278
subst 14423 9174 14419 15277 15279
= 7354 14448
imp 7314 15281
imp 14429 15282
+ 550 282
* 15284 15284
+ 15285 550
+ 549 15286
* 15287 15287
+ 15288 549
+ 548 15289
* 15290 15290
+ 15291 548
+ 539 15292
* 15293 15293
+ 15294 539
s 15295
+ 15296 1
= 15297 938
imp 15298 89
all 15299
imp 15300 89
+ 943 15295
= 17 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 15301 15307
imp 15308 89
imp 15309 960
imp 15310 89
imp 15311 89
imp 936 15312
imp 15313 89
imp 15314 89
imp 922 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
+ 370 5
* 15330 15330
+ 15331 370
+ 369 15332
* 15333 15333
+ 15334 369
+ 2782 15335
* 15336 15336
+ 15337 2782
= 15338 14528
imp 15329 15339
imp 14457 15340
all 15341
+ 542 285
* 15343 15343
+ 15344 542
+ 2940 15345
* 15346 15346
+ 15347 2940
+ 7503 15348
* 15349 15349
+ 15350 7503
s 15351
+ 15352 1
= 15353 938
imp 15354 89
all 15355
imp 15356 89
+ 943 15351
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 15365 960
imp 15366 89
imp 15367 89
imp 936 15368
imp 15369 89
imp 15370 89
imp 922 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
+ 479 239
* 15386 15386
+ 15387 479
+ 1808 15388
* 15389 15389
+ 15390 1808
= 15391 14604
imp 15385 15392
imp 14538 15393
all 15394
all 15395
+ 1793 288
* 15397 15397
+ 15398 1793
+ 7615 15399
* 15400 15400
+ 15401 7615
s 15402
+ 15403 1
= 15404 938
imp 15405 89
all 15406
imp 15407 89
+ 943 15402
= 17 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15408 15414
imp 15415 89
imp 15416 960
imp 15417 89
imp 15418 89
imp 936 15419
imp 15420 89
imp 15421 89
imp 922 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
+ 557 416
* 15437 15437
+ 15438 557
= 15439 14675
imp 15436 15440
imp 14615 15441
all 15442
all 15443
all 15444
+ 528 10164
* 15446 15446
+ 15447 528
+ 15448 288
* 15449 15449
+ 15450 15448
+ 7743 15451
* 15452 15452
+ 15453 7743
s 15454
+ 15455 1
= 15456 938
imp 15457 89
all 15458
imp 15459 89
+ 943 15454
= 17 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15460 15466
imp 15467 89
imp 15468 960
imp 15469 89
imp 15470 89
imp 936 15471
imp 15472 89
imp 15473 89
imp 922 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
+ 549 138
* 15489 15489
+ 15490 549
+ 542 15491
* 15492 15492
+ 15493 542
+ 15494 416
* 15495 15495
+ 15496 15494
= 15497 14759
imp 15488 15498
imp 14687 15499
all 15500
all 15501
all 15502
all 15503
+ 521 276
* 15505 15505
+ 15506 521
+ 15507 288
* 15508 15508
+ 15509 15507
+ 7869 15510
* 15511 15511
+ 15512 7869
s 15513
+ 15514 1
= 15515 938
imp 15516 89
all 15517
imp 15518 89
+ 943 15513
= 17 15520
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15519 15525
imp 15526 89
imp 15527 960
imp 15528 89
imp 15529 89
imp 936 15530
imp 15531 89
imp 15532 89
imp 922 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
+ 541 410
* 15548 15548
+ 15549 541
+ 15550 416
* 15551 15551
+ 15552 15550
= 15553 14838
imp 15547 15554
imp 14772 15555
all 15556
all 15557
all 15558
all 15559
all 15560
spec 14915 479 15268
spec 15561 369 15562
spec 15504 370 15563
spec 15445 271 15564
spec 15396 272 15565
spec 15342 273 15566
spec 15283 1 15567
mp 14399 15568 3273
mp 7212 15569 3273
subst 14400 14419 9174 15280 15570
intro 15571
* 551 1
+ 15573 0
= 15574 550
imp 15575 89
imp 7042 15576
imp 15577 89
subst 15578 17 204 3273 3273
mp 14399 15572 15579
mp 14393 3273 15580
intro 15581
gen 15582
mp 14318 14392 15583
intro 15584
dne 15585
intro 15586
subst 12219 1 0 3273 3273
mp 14315 15587 15588
mp 9132 3273 15589
intro 15590
mp 203 14310 15591
intro 15592
dne 15593
mp 9132 3273 15594
intro 15595
gen 15596
mp 9113 3273 15597
intro 15598
dne 15599
mp 9131 3273 15600
intro 15601
gen 15602
mp 9116 9130 15603
intro 15604
dne 15605
intro 15606
intro 15607
intro 15608
intro 15609
gen 15610
gen 15611
gen 15612
gen 15613
gen 15614
gen 15615
gen 15616
gen 15617
gen 15618
gen 15619
gen 15620
gen 15621
gen 15622
gen 15623
gen 15624
gen 15625
gen 15626
gen 15627
intro 15628
gen 15629
mp 9014 9102 15630
mp 3046 8987 15631
intro 15632
+ 369 271
* 15634 15634
+ 15635 369
+ 479 15636
* 15637 15637
+ 15638 479
+ 1808 15639
* 15640 15640
+ 15641 1808
+ 15642 2788
* 15643 15643
+ 15644 15642
s 15645
+ 15646 1
= 15647 938
imp 15648 89
all 15649
imp 15650 89
+ 943 15645
= 17 15652
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
imp 15651 15657
imp 15658 89
imp 15659 960
imp 15660 89
imp 15661 89
imp 936 15662
imp 15663 89
imp 15664 89
imp 922 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 215 15697
imp 6519 15698
+ 580 373
* 15700 15700
+ 15701 580
+ 557 15702
* 15703 15703
+ 15704 557
+ 15705 2788
* 15706 15706
+ 15707 15705
s 15708
+ 15709 1
= 15710 938
imp 15711 89
all 15712
imp 15713 89
+ 943 15708
= 17 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 15714 15720
imp 15721 89
imp 15722 960
imp 15723 89
imp 15724 89
imp 936 15725
imp 15726 89
imp 15727 89
imp 922 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 1019 15760
imp 6540 15761
all 15762
+ 2946 376
* 15764 15764
+ 15765 2946
+ 15766 2788
* 15767 15767
+ 15768 15766
s 15769
+ 15770 1
= 15771 938
imp 15772 89
all 15773
imp 15774 89
+ 943 15769
= 17 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15775 15781
imp 15782 89
imp 15783 960
imp 15784 89
imp 15785 89
imp 936 15786
imp 15787 89
imp 15788 89
imp 922 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 1113 15821
imp 6564 15822
all 15823
all 15824
= 8 292
imp 15826 89
all 15827
imp 15828 89
+ 542 479
* 15830 15830
+ 15831 542
+ 541 15832
* 15833 15833
+ 15834 541
+ 15835 376
* 15836 15836
+ 15837 15835
+ 15838 2788
* 15839 15839
+ 15840 15838
s 15841
+ 15842 1
= 15843 938
imp 15844 89
all 15845
imp 15846 89
+ 943 15841
= 17 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15847 15853
imp 15854 89
imp 15855 960
imp 15856 89
imp 15857 89
imp 936 15858
imp 15859 89
imp 15860 89
imp 922 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15829 15893
imp 6590 15894
all 15895
all 15896
all 15897
= 8 282
imp 15899 89
all 15900
imp 15901 89
+ 540 2779
* 15903 15903
+ 15904 540
+ 15905 376
* 15906 15906
+ 15907 15905
+ 15908 2788
* 15909 15909
+ 15910 15908
s 15911
+ 15912 1
= 15913 938
imp 15914 89
all 15915
imp 15916 89
+ 943 15911
= 17 15918
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15917 15923
imp 15924 89
imp 15925 960
imp 15926 89
imp 15927 89
imp 936 15928
imp 15929 89
imp 15930 89
imp 922 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15902 15963
imp 6616 15964
all 15965
all 15966
all 15967
all 15968
spec 2900 1 3273
spec 2899 292 15970
spec 15969 138 15971
spec 15898 123 15972
spec 15825 17 15973
spec 15763 5 15974
spec 15699 1 15975
mp 2443 15976 3273
spec 97 1 3273
mp 97 15977 15978
intro 15979
gen 15980
gen 15981
gen 15982
gen 15983
gen 15984
gen 15985
mp 2908 15633 15986
intro 15987
s 281
= 8 15989
imp 15990 89
all 15991
imp 15992 89
imp 15993 2892
imp 2443 15994
all 15995
all 15996
all 15997
all 15998
all 15999
all 16000
imp 2900 16001
all 16002
imp 3164 2892
imp 2443 16004
all 16005
all 16006
all 16007
all 16008
all 16009
all 16010
ind 2900
spec 9053 1 9054
spec 9052 0 16013
mp 2440 3273 3273
intro 16015
intro 16016
mp 2442 3273 16017
intro 16018
dne 16019
mp 2437 3273 3273
intro 16021
intro 16022
mp 2439 16020 16023
intro 16024
dne 16025
mp 518 3273 3273
intro 16027
intro 16028
mp 2436 16026 16029
intro 16030
dne 16031
mp 518 16014 16032
mp 3164 16033 3273
mp 9043 9044 16034
intro 16035
dne 16036
intro 16037
intro 16038
gen 16039
gen 16040
gen 16041
gen 16042
gen 16043
gen 16044
mp 16011 16012 16045
= 2567 138
imp 16047 89
imp 1172 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 518 16056
spec 2846 5 3273
spec 16057 1 16058
mp 518 16059 16032
+ 1817 2788
* 16061 16061
+ 16062 1817
s 16063
+ 16064 1
= 16065 938
imp 16066 89
all 16067
imp 16068 89
+ 943 16063
= 17 16070
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 16069 16075
imp 16076 89
imp 16077 960
imp 16078 89
imp 16079 89
imp 936 16080
imp 16081 89
imp 16082 89
imp 922 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
+ 2065 2788
* 16116 16116
+ 16117 2065
s 16118
+ 16119 1
= 16120 938
imp 16121 89
all 16122
imp 16123 89
+ 943 16118
= 17 16125
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 16124 16130
imp 16131 89
imp 16132 960
imp 16133 89
imp 16134 89
imp 936 16135
imp 16136 89
imp 16137 89
imp 922 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
* 551 370
+ 16171 580
* 549 370
+ 16173 550
+ 551 16174
* 16175 16175
+ 16176 551
+ 16172 16177
* 16178 16178
+ 16179 16172
+ 549 15636
* 16181 16181
+ 16182 549
+ 16180 16183
* 16184 16184
+ 16185 16180
+ 16186 2788
* 16187 16187
+ 16188 16186
s 16189
+ 16190 1
= 16191 938
imp 16192 89
all 16193
imp 16194 89
+ 943 16189
= 17 16196
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 16195 16201
imp 16202 89
imp 16203 960
imp 16204 89
imp 16205 89
imp 936 16206
imp 16207 89
imp 16208 89
imp 922 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
= 8 273
imp 16241 89
all 16242
imp 16243 89
+ 2581 282
= 337 16245
imp 16246 89
all 16247
imp 16248 89
imp 345 656
imp 16250 89
imp 16251 89
imp 495 16252
imp 16253 89
imp 16254 89
imp 16249 16255
imp 16256 89
= 8 272
imp 16258 89
all 16259
imp 16260 89
* 550 369
+ 16262 551
* 542 369
+ 16264 549
+ 550 16265
* 16266 16266
+ 16267 550
+ 16263 16268
* 16269 16269
+ 16270 16263
+ 479 271
* 16272 16272
+ 16273 479
+ 542 16274
* 16275 16275
+ 16276 542
+ 16271 16277
* 16278 16278
+ 16279 16271
+ 16280 2788
* 16281 16281
+ 16282 16280
s 16283
+ 16284 1
= 16285 938
imp 16286 89
all 16287
imp 16288 89
+ 943 16283
= 17 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16289 16295
imp 16296 89
imp 16297 960
imp 16298 89
imp 16299 89
imp 936 16300
imp 16301 89
imp 16302 89
imp 922 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16261 16335
imp 16257 16336
* 280 138
+ 16338 281
= 337 16339
imp 16340 89
all 16341
imp 16342 89
imp 491 2438
imp 16344 89
imp 16345 89
imp 16343 16346
imp 16347 89
= 8 271
imp 16349 89
all 16350
imp 16351 89
* 549 479
+ 16353 550
* 541 479
+ 16355 542
+ 549 16356
* 16357 16357
+ 16358 549
+ 16354 16359
* 16360 16360
+ 16361 16354
+ 541 373
* 16363 16363
+ 16364 541
+ 16362 16365
* 16366 16366
+ 16367 16362
+ 16368 2788
* 16369 16369
+ 16370 16368
s 16371
+ 16372 1
= 16373 938
imp 16374 89
all 16375
imp 16376 89
+ 943 16371
= 17 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16377 16383
imp 16384 89
imp 16385 960
imp 16386 89
imp 16387 89
imp 936 16388
imp 16389 89
imp 16390 89
imp 922 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16352 16423
imp 16348 16424
all 16425
* 273 292
+ 16427 280
= 337 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 2441
imp 16433 89
= 8 370
imp 16435 89
all 16436
imp 16437 89
* 542 580
+ 16439 549
* 540 580
+ 16441 541
+ 542 16442
* 16443 16443
+ 16444 542
+ 16440 16445
* 16446 16446
+ 16447 16440
+ 16448 376
* 16449 16449
+ 16450 16448
+ 16451 2788
* 16452 16452
+ 16453 16451
s 16454
+ 16455 1
= 16456 938
imp 16457 89
all 16458
imp 16459 89
+ 943 16454
= 17 16461
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 16460 16466
imp 16467 89
imp 16468 960
imp 16469 89
imp 16470 89
imp 936 16471
imp 16472 89
imp 16473 89
imp 922 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 16438 16506
imp 16434 16507
all 16508
all 16509
+ 2453 273
= 337 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 2441
imp 16516 89
= 8 369
imp 16518 89
all 16519
imp 16520 89
* 541 551
+ 16522 542
+ 541 479
* 16524 16524
+ 16525 541
+ 16523 16526
* 16527 16527
+ 16528 16523
+ 16529 376
* 16530 16530
+ 16531 16529
+ 16532 2788
* 16533 16533
+ 16534 16532
s 16535
+ 16536 1
= 16537 938
imp 16538 89
all 16539
imp 16540 89
+ 943 16535
= 17 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 16541 16547
imp 16548 89
imp 16549 960
imp 16550 89
imp 16551 89
imp 936 16552
imp 16553 89
imp 16554 89
imp 922 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16521 16587
imp 16517 16588
all 16589
all 16590
all 16591
= 337 395
imp 16593 89
all 16594
imp 16595 89
imp 16596 2441
imp 16597 89
= 8 479
imp 16599 89
all 16600
imp 16601 89
* 540 550
+ 16603 541
+ 16604 2779
* 16605 16605
+ 16606 16604
+ 16607 376
* 16608 16608
+ 16609 16607
+ 16610 2788
* 16611 16611
+ 16612 16610
s 16613
+ 16614 1
= 16615 938
imp 16616 89
all 16617
imp 16618 89
+ 943 16613
= 17 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16619 16625
imp 16626 89
imp 16627 960
imp 16628 89
imp 16629 89
imp 936 16630
imp 16631 89
imp 16632 89
imp 922 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16602 16665
imp 16598 16666
all 16667
all 16668
all 16669
all 16670
= 8 580
imp 16672 89
all 16673
imp 16674 89
imp 16675 2892
imp 2443 16676
all 16677
all 16678
all 16679
all 16680
all 16681
spec 16682 2365 3273
spec 16671 292 16683
spec 16592 2554 16684
spec 16510 281 16685
spec 16426 17 16686
spec 16337 1 16687
imp 2599 2600
imp 16689 89
imp 16690 89
imp 2435 16691
imp 16692 89
imp 16693 89
imp 495 16694
imp 16695 89
imp 518 16257
imp 16696 16697
imp 2435 10139
imp 16699 89
imp 16700 89
imp 341 16701
imp 16702 89
imp 16703 89
imp 491 16704
imp 16705 89
+ 4386 281
= 337 16707
imp 16708 89
all 16709
imp 16710 89
imp 2599 656
imp 16712 89
imp 16713 89
imp 491 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
imp 518 16719
imp 16706 16720
all 16721
imp 341 2641
imp 16723 89
imp 16724 89
imp 2111 16725
imp 16726 89
imp 16727 89
imp 487 16728
imp 16729 89
+ 4482 280
= 337 16731
imp 16732 89
all 16733
imp 16734 89
imp 487 2855
imp 16736 89
imp 16737 89
imp 16735 16738
imp 16739 89
imp 518 16740
imp 16730 16741
all 16742
all 16743
imp 495 2644
imp 16745 89
imp 16746 89
imp 11137 16747
imp 16748 89
+ 4575 273
= 337 16750
imp 16751 89
all 16752
imp 16753 89
imp 11137 2855
imp 16755 89
imp 16756 89
imp 16754 16757
imp 16758 89
imp 518 16759
imp 16749 16760
all 16761
all 16762
all 16763
imp 2920 2647
imp 16765 89
* 271 17
+ 16767 292
= 337 16768
imp 16769 89
all 16770
imp 16771 89
imp 2920 2855
imp 16773 89
imp 16774 89
imp 16772 16775
imp 16776 89
imp 518 16777
imp 16766 16778
all 16779
all 16780
all 16781
all 16782
imp 483 2647
imp 16784 89
imp 483 2855
imp 16786 89
imp 16787 89
imp 2852 16788
imp 16789 89
imp 518 16790
imp 16785 16791
all 16792
all 16793
all 16794
all 16795
all 16796
imp 2916 2647
imp 16798 89
imp 2916 2855
imp 16800 89
imp 16801 89
imp 2852 16802
imp 16803 89
imp 518 16804
imp 16799 16805
all 16806
all 16807
all 16808
all 16809
all 16810
all 16811
spec 2869 281 3273
spec 16812 282 16813
spec 16797 292 16814
spec 16783 138 16815
spec 16764 123 16816
spec 16744 17 16817
spec 16722 5 16818
spec 16698 1 16819
mp 2649 16820 3273
mp 518 16821 12161
mp 2860 16688 16822
s 273
= 7 16824
imp 16825 89
all 16826
imp 16827 89
spec 1006 280 12169
= 124 16824
imp 16830 89
all 16831
imp 16832 89
= 180 138
imp 16834 89
all 16835
imp 16836 89
imp 1361 197
imp 16837 16838
s 280
spec 12196 17 12197
spec 16839 16840 16841
mp 1172 3273 3273
intro 16843
intro 16844
mp 2570 3273 16845
intro 16846
dne 16847
mp 1172 16842 16848
mp 16833 16849 3273
mp 16828 16829 16850
mp 16244 16823 16851
+ 7175 2788
* 16853 16853
+ 16854 7175
s 16855
+ 16856 1
= 16857 938
imp 16858 89
all 16859
imp 16860 89
+ 943 16855
= 17 16862
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 16861 16867
imp 16868 89
imp 16869 960
imp 16870 89
imp 16871 89
imp 936 16872
imp 16873 89
imp 16874 89
imp 922 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
+ 1906 2788
* 16908 16908
+ 16909 1906
s 16910
+ 16911 1
= 16912 938
imp 16913 89
all 16914
imp 16915 89
+ 943 16910
= 17 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 16916 16922
imp 16923 89
imp 16924 960
imp 16925 89
imp 16926 89
imp 936 16927
imp 16928 89
imp 16929 89
imp 922 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
+ 560 2788
* 16963 16963
+ 16964 560
s 16965
+ 16966 1
= 16967 938
imp 16968 89
all 16969
imp 16970 89
+ 943 16965
= 17 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
imp 16979 960
imp 16980 89
imp 16981 89
imp 936 16982
imp 16983 89
imp 16984 89
imp 922 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 3023 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
+ 1802 2788
* 17036 17036
+ 17037 1802
s 17038
+ 17039 1
= 17040 938
imp 17041 89
all 17042
imp 17043 89
+ 943 17038
= 17 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17044 17050
imp 17051 89
imp 17052 960
imp 17053 89
imp 17054 89
imp 936 17055
imp 17056 89
imp 17057 89
imp 922 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
+ 7059 2788
* 17091 17091
+ 17092 7059
s 17093
+ 17094 1
= 17095 938
imp 17096 89
all 17097
imp 17098 89
+ 943 17093
= 17 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17099 17105
imp 17106 89
imp 17107 960
imp 17108 89
imp 17109 89
imp 936 17110
imp 17111 89
imp 17112 89
imp 922 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
+ 7172 2788
* 17146 17146
+ 17147 7172
s 17148
+ 17149 1
= 17150 938
imp 17151 89
all 17152
imp 17153 89
+ 943 17148
= 17 17155
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17154 17160
imp 17161 89
imp 17162 960
imp 17163 89
imp 17164 89
imp 936 17165
imp 17166 89
imp 17167 89
imp 922 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
+ 369 379
* 17201 17201
+ 17202 369
+ 17203 569
* 17204 17204
+ 17205 17203
+ 7059 17206
* 17207 17207
+ 17208 7059
s 17209
+ 17210 1
= 17211 938
imp 17212 89
all 17213
imp 17214 89
+ 943 17209
= 17 17216
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 17215 17221
imp 17222 89
imp 17223 960
imp 17224 89
imp 17225 89
imp 936 17226
imp 17227 89
imp 17228 89
imp 922 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
spec 17198 123 3273
+ 370 4438
* 17260 17260
+ 17261 370
+ 17262 569
* 17263 17263
+ 17264 17262
+ 1802 17265
* 17266 17266
+ 17267 1802
s 17268
+ 17269 1
= 17270 938
imp 17271 89
all 17272
imp 17273 89
+ 943 17268
= 17 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17274 17280
imp 17281 89
imp 17282 960
imp 17283 89
imp 17284 89
imp 936 17285
imp 17286 89
imp 17287 89
imp 922 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
spec 17256 138 3273
+ 9343 569
* 17316 17316
+ 17317 9343
+ 2949 17318
* 17319 17319
+ 17320 2949
s 17321
+ 17322 1
= 17323 938
imp 17324 89
all 17325
imp 17326 89
+ 943 17321
= 17 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17327 17333
imp 17334 89
imp 17335 960
imp 17336 89
imp 17337 89
imp 936 17338
imp 17339 89
imp 17340 89
imp 922 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
spec 17312 292 3273
+ 369 566
* 17366 17366
+ 17367 369
+ 9138 17368
* 17369 17369
+ 17370 9138
+ 560 17371
* 17372 17372
+ 17373 560
s 17374
+ 17375 1
= 17376 938
imp 17377 89
all 17378
imp 17379 89
+ 943 17374
= 17 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 17388 960
imp 17389 89
imp 17390 89
imp 936 17391
imp 17392 89
imp 17393 89
imp 922 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
spec 17362 282 3273
+ 370 4175
* 17416 17416
+ 17417 370
+ 2284 17418
* 17419 17419
+ 17420 2284
+ 1906 17421
* 17422 17422
+ 17423 1906
s 17424
+ 17425 1
= 17426 938
imp 17427 89
all 17428
imp 17429 89
+ 943 17424
= 17 17431
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
imp 17430 17436
imp 17437 89
imp 17438 960
imp 17439 89
imp 17440 89
imp 936 17441
imp 17442 89
imp 17443 89
imp 922 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
spec 17412 5 3273
+ 280 9384
* 17463 17463
+ 17464 280
+ 271 1986
* 17466 17466
+ 17467 271
+ 17465 17468
* 17469 17469
+ 17470 17465
+ 7175 17471
* 17472 17472
+ 17473 7175
s 17474
+ 17475 1
= 17476 938
imp 17477 89
all 17478
imp 17479 89
+ 943 17474
= 17 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17480 17486
imp 17487 89
imp 17488 960
imp 17489 89
imp 17490 89
imp 936 17491
imp 17492 89
imp 17493 89
imp 922 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
spec 17459 17 3273
+ 272 639
* 17510 17510
+ 17511 272
+ 10124 17512
* 17513 17513
+ 17514 10124
+ 2065 17515
* 17516 17516
+ 17517 2065
s 17518
+ 17519 1
= 17520 938
imp 17521 89
all 17522
imp 17523 89
+ 943 17518
= 17 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17524 17530
imp 17531 89
imp 17532 960
imp 17533 89
imp 17534 89
imp 936 17535
imp 17536 89
imp 17537 89
imp 922 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
spec 17506 1 3273
+ 7503 9906
* 17551 17551
+ 17552 7503
= 17553 578
* 520 530
+ 17555 521
* 7494 530
+ 17557 519
+ 520 17558
* 17559 17559
+ 17560 520
+ 17556 17561
* 17562 17562
+ 17563 17556
+ 529 540
* 17565 17565
+ 17566 529
+ 7494 17567
* 17568 17568
+ 17569 7494
+ 17564 17570
* 17571 17571
+ 17572 17564
+ 17573 1906
* 17574 17574
+ 17575 17573
= 17576 654
imp 17577 662
imp 17578 89
imp 17579 89
imp 17554 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
+ 7615 614
* 17625 17625
+ 17626 7615
= 17627 578
* 519 529
+ 17629 520
* 7606 529
+ 17631 7494
+ 519 17632
* 17633 17633
+ 17634 519
+ 17630 17635
* 17636 17636
+ 17637 17630
+ 528 530
* 17639 17639
+ 17640 528
+ 7606 17641
* 17642 17642
+ 17643 7606
+ 17638 17644
* 17645 17645
+ 17646 17638
+ 17647 560
* 17648 17648
+ 17649 17647
= 17650 654
imp 17651 662
imp 17652 89
imp 17653 89
imp 17628 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
+ 479 370
* 17699 17699
+ 17700 479
+ 542 17701
* 17702 17702
+ 17703 542
+ 16271 17704
* 17705 17705
+ 17706 16271
+ 17707 291
* 17708 17708
+ 17709 17707
s 17710
+ 17711 1
= 17712 938
imp 17713 89
all 17714
imp 17715 89
+ 943 17710
= 17 17717
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 17716 17722
imp 17723 89
imp 17724 960
imp 17725 89
imp 17726 89
imp 936 17727
imp 17728 89
imp 17729 89
imp 922 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17741 17505
imp 17698 17742
+ 7743 10182
* 17744 17744
+ 17745 7743
= 17746 578
imp 17747 1567
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
+ 1906 2293
* 17792 17792
+ 17793 1906
s 17794
+ 17795 1
= 17796 938
imp 17797 89
all 17798
imp 17799 89
+ 943 17794
= 17 17801
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
imp 17800 17806
imp 17807 89
imp 17808 960
imp 17809 89
imp 17810 89
imp 936 17811
imp 17812 89
imp 17813 89
imp 922 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 1614 17825
imp 17791 17826
all 17827
+ 2657 271
* 479 280
+ 17830 369
+ 370 17831
* 17832 17832
+ 17833 370
+ 17829 17834
* 17835 17835
+ 17836 17829
+ 273 281
* 17838 17838
+ 17839 273
+ 479 17840
* 17841 17841
+ 17842 479
+ 17837 17843
* 17844 17844
+ 17845 17837
+ 17846 419
* 17847 17847
+ 17848 17846
* 3848 3848
+ 17850 138
+ 123 17851
* 17852 17852
+ 17853 123
* 3746 3746
+ 17855 5
+ 282 17856
* 17857 17857
+ 17858 282
+ 17854 17859
* 17860 17860
+ 17861 17854
+ 7252 17862
* 17863 17863
+ 17864 7252
spec 1647 17865 3273
spec 17828 17849 17866
spec 17743 1 17867
+ 16840 1
= 17869 272
imp 17870 89
all 17871
imp 17872 89
* 273 280
+ 17874 281
= 17875 272
imp 17876 89
imp 17873 17877
imp 17878 89
imp 487 10855
imp 17880 89
imp 17881 89
imp 11137 17882
imp 17883 89
imp 17884 89
imp 2916 17885
imp 17886 89
imp 11137 10991
imp 17888 89
imp 17889 89
imp 2920 17890
imp 17891 89
imp 17892 89
imp 6936 17893
imp 17894 89
= 7 271
imp 17896 89
all 17897
imp 17898 89
+ 2445 1
= 17900 271
imp 17901 89
imp 17899 17902
imp 17903 89
+ 528 479
* 17905 17905
+ 17906 528
+ 7606 17907
* 17908 17908
+ 17909 7606
+ 17638 17910
* 17911 17911
+ 17912 17638
+ 17913 560
* 17914 17914
+ 17915 17913
= 17916 654
imp 17917 662
imp 17918 89
imp 17919 89
imp 17628 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 518 17964
imp 17904 17965
imp 17895 17966
imp 2920 11138
imp 17968 89
imp 17969 89
imp 483 17970
imp 17971 89
imp 17972 89
imp 7042 17973
imp 17974 89
= 7 370
imp 17976 89
all 17977
imp 17978 89
+ 618 1
= 17980 370
imp 17981 89
imp 17979 17982
imp 17983 89
* 7494 580
+ 17985 519
* 7734 580
+ 17987 7606
+ 7494 17988
* 17989 17989
+ 17990 7494
+ 17986 17991
* 17992 17992
+ 17993 17986
+ 7734 7993
* 17995 17995
+ 17996 7734
+ 17994 17997
* 17998 17998
+ 17999 17994
+ 18000 2949
* 18001 18001
+ 18002 18000
= 18003 654
imp 18004 662
imp 18005 89
imp 18006 89
imp 17747 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 518 18051
imp 17984 18052
imp 17975 18053
all 18054
= 7 369
imp 18056 89
all 18057
imp 18058 89
+ 1965 1
= 18060 369
imp 18061 89
imp 18059 18062
imp 18063 89
+ 549 551
* 18065 18065
+ 18066 549
+ 529 18067
* 18068 18068
+ 18069 529
+ 10333 18070
* 18071 18071
+ 18072 10333
+ 7869 18073
* 18074 18074
+ 18075 7869
= 18076 578
* 7606 580
+ 18078 7494
+ 7606 10870
* 18080 18080
+ 18081 7606
+ 18079 18082
* 18083 18083
+ 18084 18079
+ 7860 11026
* 18086 18086
+ 18087 7860
+ 18085 18088
* 18089 18089
+ 18090 18085
+ 551 549
* 18092 18092
+ 18093 551
+ 541 18094
* 18095 18095
+ 18096 541
+ 1793 18097
* 18098 18098
+ 18099 1793
+ 18091 18100
* 18101 18101
+ 18102 18091
= 18103 654
imp 18104 662
imp 18105 89
imp 18106 89
imp 18077 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 518 18151
imp 18064 18152
imp 2929 18153
all 18154
all 18155
= 7 479
imp 18157 89
all 18158
imp 18159 89
+ 620 1
= 18161 479
imp 18162 89
imp 18160 18163
imp 18164 89
+ 528 554
* 18166 18166
+ 18167 528
+ 10476 18168
* 18169 18169
+ 18170 10476
+ 7990 18171
* 18172 18172
+ 18173 7990
= 18174 578
* 7981 580
+ 18176 7860
+ 7734 18177
* 18178 18178
+ 18179 7734
+ 17988 18180
* 18181 18181
+ 18182 17988
+ 519 479
* 18184 18184
+ 18185 519
+ 7981 18186
* 18187 18187
+ 18188 7981
+ 18183 18189
* 18190 18190
+ 18191 18183
+ 536 611
* 18193 18193
+ 18194 536
+ 18192 18195
* 18196 18196
+ 18197 18192
= 18198 654
imp 18199 662
imp 18200 89
imp 18201 89
imp 18175 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 518 18246
imp 18165 18247
imp 6945 18248
all 18249
all 18250
all 18251
+ 10608 557
* 18253 18253
+ 18254 10608
+ 8124 18255
* 18256 18256
+ 18257 8124
= 18258 578
+ 549 7166
* 18260 18260
+ 18261 549
+ 530 608
* 18263 18263
+ 18264 530
+ 18262 18265
* 18266 18266
+ 18267 18262
+ 10887 18268
* 18269 18269
+ 18270 10887
= 18271 654
imp 18272 662
imp 18273 89
imp 18274 89
imp 18259 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 518 18319
imp 9111 18320
imp 7051 18321
all 18322
all 18323
all 18324
all 18325
* 580 5
+ 18327 1
= 18328 551
imp 18329 89
imp 12213 18330
imp 18331 89
+ 528 542
* 18333 18333
+ 18334 528
+ 529 18335
* 18336 18336
+ 18337 529
+ 18338 557
* 18339 18339
+ 18340 18338
+ 8253 18341
* 18342 18342
+ 18343 8253
= 18344 578
* 8244 580
+ 18346 8115
+ 7981 18347
* 18348 18348
+ 18349 7981
+ 18177 18350
* 18351 18351
+ 18352 18177
+ 7606 479
* 18354 18354
+ 18355 7606
+ 8244 18356
* 18357 18357
+ 18358 8244
+ 18353 18359
* 18360 18360
+ 18361 18353
+ 542 528
* 18363 18363
+ 18364 542
+ 549 18365
* 18366 18366
+ 18367 549
+ 529 608
* 18369 18369
+ 18370 529
+ 18368 18371
* 18372 18372
+ 18373 18368
+ 18362 18374
* 18375 18375
+ 18376 18362
= 18377 654
imp 18378 662
imp 18379 89
imp 18380 89
imp 18345 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 518 18425
imp 18332 18426
imp 7158 18427
all 18428
all 18429
all 18430
all 18431
all 18432
+ 8365 7987
* 18434 18434
+ 18435 8365
+ 528 545
* 18437 18437
+ 18438 528
+ 18439 557
* 18440 18440
+ 18441 18439
+ 18436 18442
* 18443 18443
+ 18444 18436
= 18445 578
* 8359 580
+ 18447 8244
+ 8115 18448
* 18449 18449
+ 18450 8115
+ 10872 18451
* 18452 18452
+ 18453 10872
+ 7734 479
* 18455 18455
+ 18456 7734
+ 8359 18457
* 18458 18458
+ 18459 8359
+ 18454 18460
* 18461 18461
+ 18462 18454
+ 528 608
* 18464 18464
+ 18465 528
+ 605 18466
* 18467 18467
+ 18468 605
+ 18463 18469
* 18470 18470
+ 18471 18463
= 18472 654
imp 18473 662
imp 18474 89
imp 18475 89
imp 18446 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 518 18520
imp 12278 18521
imp 7275 18522
all 18523
all 18524
all 18525
all 18526
all 18527
all 18528
+ 8484 8121
* 18530 18530
+ 18531 8484
+ 18532 560
* 18533 18533
+ 18534 18532
= 18535 578
* 8478 580
+ 18537 8359
+ 8244 18538
* 18539 18539
+ 18540 8244
+ 18347 18541
* 18542 18542
+ 18543 18347
+ 7860 479
* 18545 18545
+ 18546 7860
+ 8478 18547
* 18548 18548
+ 18549 8478
+ 18544 18550
* 18551 18551
+ 18552 18544
+ 18553 614
* 18554 18554
+ 18555 18553
= 18556 654
imp 18557 662
imp 18558 89
imp 18559 89
imp 18536 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 518 18604
imp 12345 18605
imp 7384 18606
all 18607
all 18608
all 18609
all 18610
all 18611
all 18612
all 18613
imp 7038 496
imp 18615 89
imp 18616 89
imp 7149 18617
imp 18618 89
imp 18619 89
imp 7479 18620
imp 18621 89
= 510 542
imp 18623 89
imp 508 18624
imp 18625 89
+ 8115 530
* 18627 18627
+ 18628 8115
+ 8244 18629
* 18630 18630
+ 18631 8244
+ 8598 18632
* 18633 18633
+ 18634 8598
+ 18635 560
* 18636 18636
+ 18637 18635
= 18638 578
* 8592 580
+ 18640 8478
+ 8359 18641
* 18642 18642
+ 18643 8359
+ 18448 18644
* 18645 18645
+ 18646 18448
+ 8592 593
* 18648 18648
+ 18649 8592
+ 18647 18650
* 18651 18651
+ 18652 18647
+ 18653 614
* 18654 18654
+ 18655 18653
= 18656 654
imp 18657 662
imp 18658 89
imp 18659 89
imp 18639 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 518 18704
imp 18626 18705
imp 18622 18706
all 18707
all 18708
all 18709
all 18710
all 18711
all 18712
all 18713
all 18714
imp 7266 499
imp 18716 89
imp 18717 89
imp 7591 18718
imp 18719 89
+ 8592 8478
* 18721 18721
+ 18722 8592
+ 8704 18723
* 18724 18724
+ 18725 8704
+ 8359 533
* 18727 18727
+ 18728 8359
+ 18726 18729
* 18730 18730
+ 18731 18726
+ 18732 560
* 18733 18733
+ 18734 18732
= 18735 578
* 8704 580
+ 18737 8592
+ 8478 18738
* 18739 18739
+ 18740 8478
+ 18538 18741
* 18742 18742
+ 18743 18538
+ 8704 593
* 18745 18745
+ 18746 8704
+ 18744 18747
* 18748 18748
+ 18749 18744
+ 18750 614
* 18751 18751
+ 18752 18750
= 18753 654
imp 18754 662
imp 18755 89
imp 18756 89
imp 18736 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 518 18801
imp 514 18802
imp 18720 18803
all 18804
all 18805
all 18806
all 18807
all 18808
all 18809
all 18810
all 18811
all 18812
imp 7719 502
imp 18814 89
+ 8704 8592
* 18816 18816
+ 18817 8704
+ 8817 18818
* 18819 18819
+ 18820 8817
+ 18821 536
* 18822 18822
+ 18823 18821
+ 18824 560
* 18825 18825
+ 18826 18824
= 18827 578
+ 18640 528
* 8817 580
+ 18830 8704
+ 8592 18831
* 18832 18832
+ 18833 8592
+ 18829 18834
* 18835 18835
+ 18836 18829
+ 8817 593
* 18838 18838
+ 18839 8817
+ 18837 18840
* 18841 18841
+ 18842 18837
+ 18843 614
* 18844 18844
+ 18845 18843
= 18846 654
imp 18847 662
imp 18848 89
imp 18849 89
imp 18828 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 518 18894
imp 514 18895
imp 18815 18896
all 18897
all 18898
all 18899
all 18900
all 18901
all 18902
all 18903
all 18904
all 18905
all 18906
imp 7845 502
imp 18908 89
v n40
+ 8817 521
* 18911 18911
+ 18912 8817
+ 18910 18913
* 18914 18914
+ 18915 18910
+ 18916 536
* 18917 18917
+ 18918 18916
+ 18919 560
* 18920 18920
+ 18921 18919
= 18922 578
* 18910 580
+ 18924 8817
+ 521 18925
* 18926 18926
+ 18927 521
+ 582 18928
* 18929 18929
+ 18930 582
+ 18910 593
* 18932 18932
+ 18933 18910
+ 18931 18934
* 18935 18935
+ 18936 18931
+ 18937 614
* 18938 18938
+ 18939 18937
= 18940 654
imp 18941 662
imp 18942 89
imp 18943 89
imp 18923 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 518 18988
imp 514 18989
imp 18909 18990
all 18991
all 18992
all 18993
all 18994
all 18995
all 18996
all 18997
all 18998
all 18999
all 19000
all 19001
imp 7966 502
imp 19003 89
v n41
+ 19005 524
* 19006 19006
+ 19007 19005
+ 19008 536
* 19009 19009
+ 19010 19008
+ 19011 560
* 19012 19012
+ 19013 19011
= 19014 578
* 19005 580
+ 19016 520
+ 521 19017
* 19018 19018
+ 19019 521
+ 582 19020
* 19021 19021
+ 19022 582
+ 19005 593
* 19024 19024
+ 19025 19005
+ 19023 19026
* 19027 19027
+ 19028 19023
+ 19029 614
* 19030 19030
+ 19031 19029
= 19032 654
imp 19033 662
imp 19034 89
imp 19035 89
imp 19015 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 518 19080
imp 514 19081
imp 19004 19082
all 19083
all 19084
all 19085
all 19086
all 19087
all 19088
all 19089
all 19090
all 19091
all 19092
all 19093
all 19094
spec 725 479 3273
spec 19095 369 19096
spec 19002 370 19097
spec 18907 271 19098
spec 18813 272 19099
spec 18715 273 19100
spec 18614 123 19101
spec 18529 138 19102
spec 18433 292 19103
spec 18326 282 19104
spec 18252 5 19105
spec 18156 17 19106
spec 18055 280 19107
spec 17967 281 19108
mp 17887 19109 3273
mp 17879 19110 3273
= 0 281
imp 19112 89
= 2 280
imp 19114 89
all 19115
imp 19116 89
spec 12152 281 12153
spec 102 281 3273
mp 19117 19118 19119
= 281 0
subst 202 0 281 3273 12157
mp 19121 3273 19122
intro 19123
mp 19113 19120 19124
mp 2111 19111 19125
mp 17624 17868 19126
mp 16220 19127 3273
mp 17549 17550 19128
intro 19129
mp 17508 17509 19130
intro 19131
mp 17461 17462 19132
intro 19133
mp 17414 17415 19134
intro 19135
mp 17364 17365 19136
intro 19137
mp 17314 17315 19138
intro 19139
mp 17258 17259 19140
intro 19141
mp 17200 3273 19142
intro 19143
gen 19144
mp 16222 3273 19145
intro 19146
dne 19147
mp 17145 3273 19148
intro 19149
gen 19150
mp 16225 3273 19151
intro 19152
dne 19153
mp 17090 3273 19154
intro 19155
gen 19156
mp 16228 3273 19157
intro 19158
dne 19159
mp 17035 3273 19160
intro 19161
gen 19162
mp 16231 3273 19163
intro 19164
dne 19165
mp 17017 3273 19166
intro 19167
gen 19168
mp 16234 3273 19169
intro 19170
dne 19171
mp 16962 3273 19172
intro 19173
gen 19174
mp 16237 3273 19175
intro 19176
dne 19177
mp 16907 3273 19178
intro 19179
gen 19180
mp 16240 16852 19181
intro 19182
dne 19183
mp 16170 3273 19184
intro 19185
+ 69 0
= 19187 123
imp 19188 89
imp 349 19189
imp 19190 89
imp 4919 518
imp 2599 19192
spec 9053 123 9054
spec 19193 0 19194
mp 2646 3273 3273
intro 19196
intro 19197
mp 2648 3273 19198
intro 19199
dne 19200
mp 2643 3273 3273
intro 19202
intro 19203
mp 2645 19201 19204
intro 19205
dne 19206
mp 345 3273 3273
intro 19208
intro 19209
mp 2642 19207 19210
intro 19211
dne 19212
mp 345 19195 19213
= 123 0
spec 4940 0 4941
* 17 0
+ 19217 0
* 123 0
+ 19219 0
= 19220 1
mp 19188 3273 3273
intro 19222
intro 19223
mp 19190 3273 19224
intro 19225
dne 19226
+ 993 0
= 19220 19228
refl 19218
law 19230
subst 19229 0 5 14372 19231
subst 19221 19187 123 19227 19232
= 1 19220
= 19220 3574
mul0 17
law 19236
subst 19235 19217 0 19237 19231
subst 19221 3066 0 14379 19238
subst 19234 19218 0 19239 19231
subst 12149 19218 123 19233 19240
subst 202 0 123 19241 12157
mp 19215 19216 19242
mp 4841 19214 19243
mp 9043 9044 19244
intro 19245
mp 14320 14321 19246
+ 549 379
* 19248 19248
+ 19249 549
+ 19250 569
* 19251 19251
+ 19252 19250
+ 2065 19253
* 19254 19254
+ 19255 2065
s 19256
+ 19257 1
= 19258 938
imp 19259 89
all 19260
imp 19261 89
+ 943 19256
= 17 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19262 19268
imp 19269 89
imp 19270 960
imp 19271 89
imp 19272 89
imp 936 19273
imp 19274 89
imp 19275 89
imp 922 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
spec 16905 280 3273
* 550 273
+ 19307 551
+ 19308 280
* 19309 19309
+ 19310 19308
+ 550 19311
* 19312 19312
+ 19313 550
+ 19314 569
* 19315 19315
+ 19316 19314
+ 1817 19317
* 19318 19318
+ 19319 1817
s 19320
+ 19321 1
= 19322 938
imp 19323 89
all 19324
imp 19325 89
+ 943 19320
= 17 19327
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 19326 19332
imp 19333 89
imp 19334 960
imp 19335 89
imp 19336 89
imp 936 19337
imp 19338 89
imp 19339 89
imp 922 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
+ 4019 281
spec 19303 19367 3273
* 551 280
+ 19369 580
+ 19370 479
* 19371 19371
+ 19372 19370
+ 551 19373
* 19374 19374
+ 19375 551
+ 19376 569
* 19377 19377
+ 19378 19376
+ 2785 19379
* 19380 19380
+ 19381 2785
s 19382
+ 19383 1
= 19384 938
imp 19385 89
all 19386
imp 19387 89
+ 943 19382
= 17 19389
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
imp 19388 19394
imp 19395 89
imp 19396 960
imp 19397 89
imp 19398 89
imp 936 19399
imp 19400 89
imp 19401 89
imp 922 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
spec 19364 282 3273
* 580 281
+ 19427 479
+ 19428 369
* 19429 19429
+ 19430 19428
+ 580 19431
* 19432 19432
+ 19433 580
+ 387 566
* 19435 19435
+ 19436 387
+ 19434 19437
* 19438 19438
+ 19439 19434
+ 7354 19440
* 19441 19441
+ 19442 7354
s 19443
+ 19444 1
= 19445 938
imp 19446 89
all 19447
imp 19448 89
+ 943 19443
= 17 19450
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
imp 19449 19455
imp 19456 89
imp 19457 960
imp 19458 89
imp 19459 89
imp 936 19460
imp 19461 89
imp 19462 89
imp 922 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
spec 19423 421 3273
* 479 282
+ 19485 369
+ 19486 370
* 19487 19487
+ 19488 19486
+ 479 19489
* 19490 19490
+ 19491 479
* 370 282
+ 19493 271
+ 273 292
* 19495 19495
+ 19496 273
+ 19494 19497
* 19498 19498
+ 19499 19494
+ 19492 19500
* 19501 19501
+ 19502 19492
+ 7252 19503
* 19504 19504
+ 19505 7252
s 19506
+ 19507 1
= 19508 938
imp 19509 89
all 19510
imp 19511 89
+ 943 19506
= 17 19513
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
imp 19512 19518
imp 19519 89
imp 19520 960
imp 19521 89
imp 19522 89
imp 936 19523
imp 19524 89
imp 19525 89
imp 922 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
spec 19481 123 3273
* 369 292
+ 19545 370
+ 19546 271
* 19547 19547
+ 19548 19546
+ 369 19549
* 19550 19550
+ 19551 369
* 271 292
+ 19553 272
+ 19554 398
* 19555 19555
+ 19556 19554
+ 19552 19557
* 19558 19558
+ 19559 19552
+ 385 19560
* 19561 19561
+ 19562 385
s 19563
+ 19564 1
= 19565 938
imp 19566 89
all 19567
imp 19568 89
+ 943 19563
= 17 19570
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 19569 19575
imp 19576 89
imp 19577 960
imp 19578 89
imp 19579 89
imp 936 19580
imp 19581 89
imp 19582 89
imp 922 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
spec 19541 123 3273
* 549 272
+ 19599 550
+ 19600 551
* 19601 19601
+ 19602 19600
+ 549 19603
* 19604 19604
+ 19605 549
* 551 272
+ 19607 580
+ 369 369
* 19609 19609
+ 19610 369
+ 19608 19611
* 19612 19612
+ 19613 19608
+ 19606 19614
* 19615 19615
+ 19616 19606
+ 2065 19617
* 19618 19618
+ 19619 2065
= 19620 441
imp 19621 446
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
* 370 138
+ 19645 271
+ 19646 272
* 19647 19647
+ 19648 19646
+ 370 19649
* 19650 19650
+ 19651 370
* 272 138
+ 19653 273
+ 19654 2130
* 19655 19655
+ 19656 19654
+ 19652 19657
* 19658 19658
+ 19659 19652
+ 2080 19660
* 19661 19661
+ 19662 2080
s 19663
+ 19664 1
= 19665 778
imp 19666 89
all 19667
imp 19668 89
+ 783 19663
= 17 19670
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
imp 19669 19675
imp 19676 89
= 19665 938
imp 19678 89
all 19679
imp 19680 89
+ 943 19663
= 17 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19681 19687
imp 19688 89
imp 19689 960
imp 19690 89
imp 19691 89
imp 19677 19692
imp 19693 89
imp 19694 89
imp 19644 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
+ 19367 282
* 19707 19707
+ 19708 19367
+ 280 19709
* 19710 19710
+ 19711 280
+ 123 123
* 19713 19713
+ 19714 123
+ 421 19715
* 19716 19716
+ 19717 421
+ 19712 19718
* 19719 19719
+ 19720 19712
+ 9174 19721
* 19722 19722
+ 19723 9174
spec 19595 19724 3273
+ 272 272
* 19726 19726
+ 19727 272
+ 387 19728
* 19729 19729
+ 19730 387
+ 19434 19731
* 19732 19732
+ 19733 19434
+ 7354 19734
* 19735 19735
+ 19736 7354
= 19737 441
imp 19738 446
imp 19739 89
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
spec 978 19724 3273
* 123 204
+ 19763 0
= 19764 138
imp 19765 89
imp 345 19766
imp 19767 89
* 138 204
+ 19769 0
= 19770 292
imp 19771 89
imp 2599 19772
imp 19773 89
* 551 281
+ 19775 580
+ 19776 479
* 19777 19777
+ 19778 19776
+ 551 19779
* 19780 19780
+ 19781 551
* 479 281
+ 19783 369
+ 271 271
* 19785 19785
+ 19786 271
+ 19784 19787
* 19788 19788
+ 19789 19784
+ 19782 19790
* 19791 19791
+ 19792 19782
+ 2785 19793
* 19794 19794
+ 19795 2785
= 19796 441
imp 19797 446
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19774 19820
imp 16706 19821
imp 341 354
imp 19823 89
imp 19824 89
imp 2111 19825
imp 19826 89
imp 19827 89
imp 487 19828
imp 19829 89
= 364 282
imp 19831 89
imp 353 19832
imp 19833 89
+ 1808 4441
* 19835 19835
+ 19836 1808
* 550 281
+ 19838 551
+ 19839 580
* 19840 19840
+ 19841 19839
+ 550 19842
* 19843 19843
+ 19844 550
+ 19428 398
* 19846 19846
+ 19847 19428
+ 19845 19848
* 19849 19849
+ 19850 19845
+ 19837 19851
* 19852 19852
+ 19853 19837
= 19854 441
imp 19855 446
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 19834 19878
imp 19830 19879
all 19880
imp 495 357
imp 19882 89
imp 19883 89
imp 11137 19884
imp 19885 89
+ 557 4534
* 19887 19887
+ 19888 557
* 549 281
+ 19890 550
+ 19891 551
* 19892 19892
+ 19893 19891
+ 549 19894
* 19895 19895
+ 19896 549
+ 19776 398
* 19898 19898
+ 19899 19776
+ 19897 19900
* 19901 19901
+ 19902 19897
+ 19889 19903
* 19904 19904
+ 19905 19889
= 19906 441
imp 19907 446
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 368 19930
imp 19886 19931
all 19932
all 19933
imp 2920 360
imp 19935 89
+ 2946 382
* 19937 19937
+ 19938 2946
* 542 281
+ 19940 549
+ 19941 550
* 19942 19942
+ 19943 19941
+ 542 19944
* 19945 19945
+ 19946 542
+ 19838 272
+ 19948 398
* 19949 19949
+ 19950 19948
+ 19947 19951
* 19952 19952
+ 19953 19947
+ 19939 19954
* 19955 19955
+ 19956 19939
= 19957 441
imp 19958 446
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 368 19981
imp 19936 19982
all 19983
all 19984
all 19985
imp 483 360
imp 19987 89
+ 7618 382
* 19989 19989
+ 19990 7618
* 541 281
+ 19992 542
+ 19993 271
* 19994 19994
+ 19995 19993
+ 541 19996
* 19997 19997
+ 19998 541
+ 19999 401
* 20000 20000
+ 20001 19999
+ 19991 20002
* 20003 20003
+ 20004 19991
= 20005 441
imp 20006 446
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 368 20029
imp 19988 20030
all 20031
all 20032
all 20033
all 20034
imp 2916 360
imp 20036 89
+ 7746 382
* 20038 20038
+ 20039 7746
* 540 281
+ 20041 370
+ 20042 271
* 20043 20043
+ 20044 20042
+ 540 20045
* 20046 20046
+ 20047 540
+ 20048 401
* 20049 20049
+ 20050 20048
+ 20040 20051
* 20052 20052
+ 20053 20040
= 20054 441
imp 20055 446
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
imp 368 20078
imp 20037 20079
all 20080
all 20081
all 20082
all 20083
all 20084
spec 477 280 3273
spec 20085 281 20086
spec 20035 282 20087
spec 19986 292 20088
spec 19934 138 20089
spec 19881 123 20090
spec 19822 1 20091
mp 16696 20092 3273
+ 428 0
= 20094 292
imp 20095 89
imp 2599 20096
imp 20097 89
subst 20098 17 204 3273 3273
mp 19768 20093 20099
mp 19761 19762 20100
mp 19706 19725 20101
intro 20102
mp 19597 19598 20103
intro 20104
mp 19543 19544 20105
intro 20106
mp 19483 19484 20107
intro 20108
mp 19425 19426 20109
intro 20110
mp 19366 19368 20111
intro 20112
mp 19305 19306 20113
intro 20114
mp 16907 3273 20115
intro 20116
gen 20117
mp 14318 19247 20118
intro 20119
dne 20120
intro 20121
= 7 138
imp 20123 89
all 20124
imp 20125 89
+ 1102 1
= 20127 138
imp 20128 89
imp 20126 20129
imp 20130 89
subst 20131 1 0 3273 3273
mp 19191 20122 20132
mp 16170 3273 20133
intro 20134
mp 203 19186 20135
intro 20136
dne 20137
mp 16170 3273 20138
intro 20139
gen 20140
mp 2840 3273 20141
intro 20142
dne 20143
mp 16115 3273 20144
intro 20145
gen 20146
mp 2843 16060 20147
intro 20148
dne 20149
intro 20150
intro 20151
gen 20152
gen 20153
gen 20154
gen 20155
gen 20156
gen 20157
intro 20158
gen 20159
mp 16003 16046 20160
mp 2901 15988 20161
intro 20162
s 3066
+ 20164 1
= 20165 2848
imp 20166 89
all 20167
imp 20168 89
= 337 20164
imp 20170 89
all 20171
imp 20172 89
= 20165 5
imp 20174 89
all 20175
imp 20176 89
imp 20177 518
imp 20173 20178
spec 9053 20164 9054
spec 20179 2365 20180
= 51 20164
= 51 1
imp 20183 518
spec 121 51 3273
spec 20184 20164 20185
= 1 20164
= 20164 204
refl 20164
law 20189
subst 20188 3066 0 14379 20190
subst 20187 20164 51 20191 20190
mp 20182 20186 20192
mp 20173 20181 20193
+ 292 2413
+ 20195 1
= 20196 2848
imp 20197 89
all 20198
imp 20199 89
= 20165 20195
imp 20201 89
all 20202
imp 20203 89
+ 282 2581
= 20165 20205
imp 20206 89
all 20207
imp 20208 89
+ 20205 1
= 20210 5
imp 20211 89
all 20212
imp 20213 89
imp 20214 20177
imp 20209 20215
= 20165 17
imp 20217 89
all 20218
imp 20219 89
imp 119 20177
imp 20220 20221
all 20222
+ 138 2364
spec 136 20164 3273
spec 20223 20224 20225
spec 20216 2365 20226
= 2 2413
imp 20228 89
all 20229
imp 20230 89
= 20165 3878
imp 20232 89
all 20233
imp 20234 89
imp 102 20235
imp 2435 20236
+ 0 17
s 20238
+ 20239 1
+ 281 5
= 20240 20241
imp 20242 89
all 20243
imp 20244 89
imp 119 20245
imp 341 20246
all 20247
= 20240 146
imp 20249 89
all 20250
imp 20251 89
imp 119 20252
imp 349 20253
all 20254
all 20255
spec 2362 0 3273
spec 20256 138 20257
spec 20248 0 20258
spec 20237 2364 20259
mp 2599 3273 3273
intro 20261
intro 20262
mp 2645 19201 20263
intro 20264
dne 20265
mp 2599 20260 20266
spec 102 2364 3273
mp 20231 20267 20268
mp 20204 20227 20269
= 20224 2365
= 20195 1
imp 20272 20214
spec 121 20224 3273
spec 20273 2365 20274
+ 3843 138
= 1 2848
+ 1 292
= 2848 20278
refl 2365
law 20280
subst 20279 2364 3843 3861 20281
subst 20277 2365 20276 20282 20281
+ 138 3843
= 3900 20278
spec 15 138 3273
spec 20285 3843 20286
= 20195 3900
refl 20224
law 20289
subst 20288 2364 3843 3861 20290
subst 20272 20284 20276 20287 20291
subst 20272 20276 2365 20283 20292
mp 20271 20275 20293
mp 20200 20270 20294
mp 20169 20194 20295
mp 2852 3273 20296
mp 2111 3273 3273
intro 20298
intro 20299
mp 2648 3273 20300
intro 20301
dne 20302
mp 2111 3273 20303
mp 349 3273 3273
intro 20305
intro 20306
mp 2642 19207 20307
intro 20308
dne 20309
mp 349 3273 20310
mp 518 20311 3273
intro 20312
mp 2854 20304 20313
intro 20314
mp 2857 20297 20315
intro 20316
intro 20317
intro 20318
gen 20319
gen 20320
gen 20321
gen 20322
gen 20323
gen 20324
gen 20325
gen 20326
mp 2870 20163 20327
intro 20328
spec 1091 1 3273
mp 518 20330 3273
+ 159 1
= 20332 138
imp 20333 89
imp 20126 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
= 2567 292
imp 20343 89
imp 1172 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
subst 6341 5 204 3273 6343
= 7 179
imp 20354 89
all 20355
imp 20356 89
* 179 1
+ 20358 5
= 20359 138
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20357 20364
imp 20365 89
imp 20366 89
all 20367
spec 1054 1 3273
spec 1053 17 20369
= 7 923
imp 20371 89
all 20372
imp 20373 89
+ 937 1
= 20375 292
imp 20376 89
imp 20374 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
= 7 1301
imp 20386 89
all 20387
imp 20388 89
+ 1306 1
= 20390 282
imp 20391 89
imp 20389 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
spec 20398 1 3273
imp 1324 20361
imp 20402 89
spec 20380 5 3273
mp 1324 3273 3273
mp 20360 20405 3273
intro 20406
mp 20403 20404 20407
intro 20408
mp 20382 20401 20409
intro 20410
mp 20400 3273 20411
intro 20412
gen 20413
mp 20362 3273 20414
intro 20415
dne 20416
intro 20417
mp 20363 3273 3273
intro 20419
intro 20420
mp 20365 3273 20421
intro 20422
dne 20423
mp 20363 20418 20424
intro 20425
mp 20357 3273 3273
intro 20427
intro 20428
mp 20365 3273 20429
intro 20430
dne 20431
mp 20357 20426 20432
intro 20433
mp 20366 20434 3273
mp 20385 3273 20435
intro 20436
gen 20437
mp 20368 20370 20438
intro 20439
dne 20440
subst 20352 204 5 20353 20441
mp 20342 3273 20442
intro 20443
gen 20444
mp 207 20331 20445
intro 20446
dne 20447
intro 20448
gen 20449
gen 20450
mp 2847 20329 20451
intro 20452
* 370 273
* 271 272
+ 20455 51
= 20454 20456
imp 20457 2397
+ 2657 394
= 2414 20459
+ 2661 2457
= 2418 20461
imp 20462 89
imp 20460 20463
imp 20464 89
imp 20465 89
imp 20458 20466
imp 20467 89
imp 20468 89
imp 37 20469
imp 20470 89
imp 20471 89
imp 362 20472
imp 20473 89
= 7178 1823
imp 20475 2473
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
all 20511
= 2178 1391
imp 20513 89
all 20514
imp 20515 89
+ 1396 2176
= 17 20517
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
imp 20516 20522
imp 20523 89
imp 20524 1763
imp 20525 89
imp 20526 89
imp 791 20527
imp 20528 89
imp 20529 89
imp 774 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
= 1909 1823
imp 20539 2473
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
all 20575
imp 20576 89
imp 20538 20577
spec 2775 1 3273
spec 2774 578 20579
spec 20578 5 20580
mp 2819 20581 3273
= 138 123
* 479 271
* 369 370
+ 20585 51
= 20584 20586
* 280 292
= 20588 4388
imp 20587 20589
+ 16338 2581
* 479 272
+ 20592 2656
= 20591 20593
+ 6048 2575
* 370 272
+ 20596 2660
= 20595 20597
imp 20598 89
imp 20594 20599
imp 20600 89
imp 20601 89
imp 20590 20602
imp 20603 89
imp 20604 89
imp 20583 20605
imp 20606 89
imp 20607 89
imp 16696 20608
imp 20609 89
= 292 138
* 580 370
* 479 369
+ 20613 51
= 20612 20614
* 273 282
* 280 281
+ 20617 51
= 20616 20618
imp 20615 20619
+ 16427 16338
* 580 271
+ 20622 20592
= 20621 20623
+ 4018 6048
* 369 271
+ 20626 20596
= 20625 20627
imp 20628 89
imp 20624 20629
imp 20630 89
imp 20631 89
imp 20620 20632
imp 20633 89
imp 20634 89
imp 20611 20635
imp 20636 89
imp 20637 89
imp 16706 20638
imp 20639 89
imp 341 10296
imp 20641 89
imp 20642 89
imp 2111 20643
imp 20644 89
imp 20645 89
imp 487 20646
imp 20647 89
= 282 292
* 551 369
* 580 479
+ 20651 51
= 20650 20652
* 272 281
+ 17874 51
= 20654 20655
imp 20653 20656
+ 2453 16427
+ 16171 20622
= 20658 20659
+ 2458 4018
* 479 370
+ 20662 20626
= 20661 20663
imp 20664 89
imp 20660 20665
imp 20666 89
imp 20667 89
imp 20657 20668
imp 20669 89
imp 20670 89
imp 20649 20671
imp 20672 89
imp 20673 89
imp 20648 20674
imp 20675 89
imp 2111 10439
imp 20677 89
imp 20678 89
imp 495 20679
imp 20680 89
imp 20681 89
imp 11137 20682
imp 20683 89
= 281 282
* 550 479
* 551 580
+ 20687 51
= 20686 20688
imp 20689 2447
+ 16262 16171
= 2454 20691
* 580 369
+ 20693 20662
= 2459 20694
imp 20695 89
imp 20692 20696
imp 20697 89
imp 20698 89
imp 20690 20699
imp 20700 89
imp 20701 89
imp 20685 20702
imp 20703 89
imp 20704 89
imp 20684 20705
imp 20706 89
imp 495 10571
imp 20708 89
imp 20709 89
imp 491 20710
imp 20711 89
imp 20712 89
imp 2920 20713
imp 20714 89
= 280 281
* 549 580
* 550 551
+ 20718 51
= 20717 20719
imp 20720 20457
+ 16353 16262
= 20459 20722
* 551 479
+ 20724 20693
= 20461 20725
imp 20726 89
imp 20723 20727
imp 20728 89
imp 20729 89
imp 20721 20730
imp 20731 89
imp 20732 89
imp 20716 20733
imp 20734 89
imp 20735 89
imp 20715 20736
imp 20737 89
= 273 280
* 542 551
* 549 550
+ 20741 51
= 20740 20742
imp 20743 2654
+ 16439 16353
= 2658 20745
* 550 580
+ 20747 20724
= 2662 20748
imp 20749 89
imp 20746 20750
imp 20751 89
imp 20752 89
imp 20744 20753
imp 20754 89
imp 20755 89
imp 20739 20756
imp 20757 89
imp 20758 89
imp 504 20759
imp 20760 89
= 272 273
* 541 550
* 542 549
+ 20764 51
= 20763 20765
imp 20766 20587
+ 16522 16439
= 20593 20768
* 549 551
+ 20770 20747
= 20597 20771
imp 20772 89
imp 20769 20773
imp 20774 89
imp 20775 89
imp 20767 20776
imp 20777 89
imp 20778 89
imp 20762 20779
imp 20780 89
imp 20781 89
imp 17887 20782
imp 20783 89
= 271 272
* 540 549
* 541 542
+ 20787 51
= 20786 20788
imp 20789 20615
+ 16603 16522
= 20623 20791
* 542 550
+ 20793 20770
= 20627 20794
imp 20795 89
imp 20792 20796
imp 20797 89
imp 20798 89
imp 20790 20799
imp 20800 89
imp 20801 89
imp 20785 20802
imp 20803 89
imp 20804 89
imp 17895 20805
imp 20806 89
= 370 271
* 530 542
* 540 541
+ 20810 51
= 20809 20811
imp 20812 20653
* 530 549
+ 20814 16603
= 20659 20815
* 541 549
+ 20817 20793
= 20663 20818
imp 20819 89
imp 20816 20820
imp 20821 89
imp 20822 89
imp 20813 20823
imp 20824 89
imp 20825 89
imp 20808 20826
imp 20827 89
imp 20828 89
imp 17975 20829
imp 20830 89
= 369 370
* 529 541
* 530 540
+ 20834 51
= 20833 20835
imp 20836 20689
* 529 542
+ 20838 20814
= 20691 20839
* 540 542
+ 20841 20817
= 20694 20842
imp 20843 89
imp 20840 20844
imp 20845 89
imp 20846 89
imp 20837 20847
imp 20848 89
imp 20849 89
imp 20832 20850
imp 20851 89
imp 20852 89
imp 2929 20853
imp 20854 89
= 479 369
* 528 540
* 529 530
+ 20858 51
= 20857 20859
imp 20860 20720
* 528 541
+ 20862 20838
= 20722 20863
* 530 541
+ 20865 20841
= 20725 20866
imp 20867 89
imp 20864 20868
imp 20869 89
imp 20870 89
imp 20861 20871
imp 20872 89
imp 20873 89
imp 20856 20874
imp 20875 89
imp 20876 89
imp 6945 20877
imp 20878 89
= 580 479
* 521 530
* 528 529
+ 20882 51
= 20881 20883
imp 20884 20743
* 521 540
+ 20886 20862
= 20745 20887
* 529 540
+ 20889 20865
= 20748 20890
imp 20891 89
imp 20888 20892
imp 20893 89
imp 20894 89
imp 20885 20895
imp 20896 89
imp 20897 89
imp 20880 20898
imp 20899 89
imp 20900 89
imp 7051 20901
imp 20902 89
= 271 521
= 272 528
= 273 529
= 280 530
= 281 540
= 282 541
= 292 542
= 138 549
= 123 550
= 17 551
= 5 580
imp 9176 89
imp 20914 20915
imp 20916 89
imp 20917 89
imp 20913 20918
imp 20919 89
imp 20920 89
imp 20912 20921
imp 20922 89
imp 20923 89
imp 20911 20924
imp 20925 89
imp 20926 89
imp 20910 20927
imp 20928 89
imp 20929 89
imp 20909 20930
imp 20931 89
imp 20932 89
imp 20908 20933
imp 20934 89
imp 20935 89
imp 20907 20936
imp 20937 89
imp 20938 89
imp 20906 20939
imp 20940 89
imp 20941 89
imp 20905 20942
imp 20943 89
imp 20944 89
imp 20904 20945
imp 20946 89
imp 2912 12039
imp 20948 89
imp 20949 89
imp 7149 20950
imp 20951 89
* 520 529
* 521 528
+ 20954 51
= 20953 20955
imp 20956 20766
+ 16522 14438
+ 17555 20886
= 20958 20959
* 550 1
+ 20770 20961
* 528 530
+ 20963 20889
= 20962 20964
imp 20965 89
imp 20960 20966
imp 20967 89
imp 20968 89
imp 20957 20969
imp 20970 89
imp 20971 89
imp 14354 20972
imp 20973 89
imp 20974 89
imp 20952 20975
imp 20976 89
imp 2912 2516
imp 20978 89
imp 20979 89
imp 7149 20980
imp 20981 89
+ 14401 11864
= 20983 20959
+ 14409 12001
= 20985 20964
imp 20986 89
imp 20984 20987
imp 20988 89
imp 20989 89
imp 20957 20990
imp 20991 89
imp 20992 89
imp 2529 20993
imp 20994 89
imp 20995 89
imp 20982 20996
imp 20997 89
imp 518 357
imp 20999 89
imp 21000 89
imp 7149 21001
imp 21002 89
= 14401 20765
imp 20956 21004
+ 12031 11864
= 21006 20959
+ 9698 64
= 21008 20964
imp 21009 89
imp 21007 21010
imp 21011 89
imp 21012 89
imp 21005 21013
imp 21014 89
imp 21015 89
imp 37 21016
imp 21017 89
imp 21018 89
imp 21003 21019
imp 21020 89
imp 7149 360
imp 21022 89
* 541 123
+ 14438 51
= 21024 21025
imp 20956 21026
+ 3887 159
= 21028 20964
imp 21029 89
imp 21007 21030
imp 21031 89
imp 21032 89
imp 21027 21033
imp 21034 89
imp 21035 89
imp 37 21036
imp 21037 89
imp 21038 89
imp 21023 21039
imp 21040 89
+ 3444 51
= 21024 21042
imp 20956 21043
+ 12031 64
= 21045 20959
= 2418 20964
imp 21047 89
imp 21046 21048
imp 21049 89
imp 21050 89
imp 21044 21051
imp 21052 89
imp 21053 89
imp 37 21054
imp 21055 89
imp 21056 89
imp 21023 21057
imp 21058 89
imp 518 360
imp 21060 89
= 3327 2396
imp 20956 21062
+ 3887 2364
= 21064 20959
imp 21065 21048
imp 21066 89
imp 21067 89
imp 21063 21068
imp 21069 89
imp 21070 89
imp 37 21071
imp 21072 89
imp 21073 89
imp 21061 21074
imp 21075 89
imp 20956 2397
+ 17555 14743
= 2414 21078
+ 20963 14588
= 2418 21080
imp 21081 89
imp 21079 21082
imp 21083 89
imp 21084 89
imp 21077 21085
imp 21086 89
imp 21087 89
imp 37 21088
imp 21089 89
imp 21090 89
imp 362 21091
imp 21092 89
+ 14822 9732
= 2414 21094
+ 14659 9730
= 2418 21096
imp 21097 89
imp 21095 21098
imp 21099 89
imp 21100 89
imp 21077 21101
imp 21102 89
imp 21103 89
imp 37 21104
imp 21105 89
imp 21106 89
imp 362 21107
imp 21108 89
= 14822 20955
imp 21110 2397
+ 9875 9732
= 2414 21112
* 1 281
+ 9873 21114
= 2418 21115
imp 21116 89
imp 21113 21117
imp 21118 89
imp 21119 89
imp 21111 21120
imp 21121 89
imp 21122 89
imp 37 21123
imp 21124 89
imp 21125 89
imp 362 21126
imp 21127 89
* 520 273
+ 14743 51
= 21129 21130
imp 21131 2397
+ 4020 2457
= 2418 21133
imp 21134 89
imp 21113 21135
imp 21136 89
imp 21137 89
imp 21132 21138
imp 21139 89
imp 21140 89
imp 37 21141
imp 21142 89
imp 21143 89
imp 362 21144
imp 21145 89
* 1 272
+ 21147 51
= 21129 21148
imp 21149 2397
+ 9875 21114
= 2414 21151
imp 21152 20463
imp 21153 89
imp 21154 89
imp 21150 21155
imp 21156 89
imp 21157 89
imp 37 21158
imp 21159 89
imp 21160 89
imp 362 21161
imp 21162 89
= 4043 20456
imp 21164 2397
+ 4020 394
= 2414 21166
imp 21167 20463
imp 21168 89
imp 21169 89
imp 21165 21170
imp 21171 89
imp 21172 89
imp 37 21173
imp 21174 89
imp 21175 89
imp 362 21176
imp 21177 89
subst 21178 271 521 3273 3273
subst 21163 272 528 3273 21179
subst 21146 273 529 3273 21180
subst 21128 280 530 3273 21181
subst 21109 281 540 3273 21182
subst 21093 282 541 3273 21183
subst 21076 292 542 3273 21184
subst 21059 138 549 3273 21185
subst 21041 123 550 3273 21186
subst 21021 17 551 3273 21187
subst 20998 5 580 3273 21188
subst 20977 1 479 3273 21189
intro 21190
mp 9176 3273 3273
intro 21192
intro 21193
mp 20916 3273 21194
intro 21195
dne 21196
mp 9176 21191 21197
intro 21198
mp 20914 3273 3273
intro 21200
intro 21201
mp 20916 3273 21202
intro 21203
dne 21204
mp 20914 21199 21205
intro 21206
mp 20917 3273 3273
intro 21208
intro 21209
mp 20919 3273 21210
intro 21211
dne 21212
mp 20917 21207 21213
intro 21214
mp 20913 3273 3273
intro 21216
intro 21217
mp 20919 3273 21218
intro 21219
dne 21220
mp 20913 21215 21221
intro 21222
mp 20920 3273 3273
intro 21224
intro 21225
mp 20922 3273 21226
intro 21227
dne 21228
mp 20920 21223 21229
intro 21230
mp 20912 3273 3273
intro 21232
intro 21233
mp 20922 3273 21234
intro 21235
dne 21236
mp 20912 21231 21237
intro 21238
mp 20923 3273 3273
intro 21240
intro 21241
mp 20925 3273 21242
intro 21243
dne 21244
mp 20923 21239 21245
intro 21246
mp 20911 3273 3273
intro 21248
intro 21249
mp 20925 3273 21250
intro 21251
dne 21252
mp 20911 21247 21253
intro 21254
mp 20926 3273 3273
intro 21256
intro 21257
mp 20928 3273 21258
intro 21259
dne 21260
mp 20926 21255 21261
intro 21262
mp 20910 3273 3273
intro 21264
intro 21265
mp 20928 3273 21266
intro 21267
dne 21268
mp 20910 21263 21269
intro 21270
mp 20929 3273 3273
intro 21272
intro 21273
mp 20931 3273 21274
intro 21275
dne 21276
mp 20929 21271 21277
intro 21278
mp 20909 3273 3273
intro 21280
intro 21281
mp 20931 3273 21282
intro 21283
dne 21284
mp 20909 21279 21285
intro 21286
mp 20932 3273 3273
intro 21288
intro 21289
mp 20934 3273 21290
intro 21291
dne 21292
mp 20932 21287 21293
intro 21294
mp 20908 3273 3273
intro 21296
intro 21297
mp 20934 3273 21298
intro 21299
dne 21300
mp 20908 21295 21301
intro 21302
mp 20935 3273 3273
intro 21304
intro 21305
mp 20937 3273 21306
intro 21307
dne 21308
mp 20935 21303 21309
intro 21310
mp 20907 3273 3273
intro 21312
intro 21313
mp 20937 3273 21314
intro 21315
dne 21316
mp 20907 21311 21317
intro 21318
mp 20938 3273 3273
intro 21320
intro 21321
mp 20940 3273 21322
intro 21323
dne 21324
mp 20938 21319 21325
intro 21326
mp 20906 3273 3273
intro 21328
intro 21329
mp 20940 3273 21330
intro 21331
dne 21332
mp 20906 21327 21333
intro 21334
mp 20941 3273 3273
intro 21336
intro 21337
mp 20943 3273 21338
intro 21339
dne 21340
mp 20941 21335 21341
intro 21342
mp 20905 3273 3273
intro 21344
intro 21345
mp 20943 3273 21346
intro 21347
dne 21348
mp 20905 21343 21349
intro 21350
mp 20944 3273 3273
intro 21352
intro 21353
mp 20946 3273 21354
intro 21355
dne 21356
mp 20944 21351 21357
intro 21358
mp 20904 3273 3273
intro 21360
intro 21361
mp 20946 3273 21362
intro 21363
dne 21364
mp 20904 21359 21365
intro 21366
= 1823 7178
+ 2080 419
* 21369 21369
+ 21370 2080
* 7159 7159
+ 21372 551
+ 550 21373
* 21374 21374
+ 21375 550
+ 1799 21376
* 21377 21377
+ 21378 1799
+ 1903 21379
* 21380 21380
+ 21381 1903
= 21371 21382
= 370 520
imp 20913 198
imp 21385 89
imp 21386 89
imp 20912 21387
imp 21388 89
imp 21389 89
imp 20911 21390
imp 21391 89
imp 21392 89
imp 20910 21393
imp 21394 89
imp 21395 89
imp 20909 21396
imp 21397 89
imp 21398 89
imp 20908 21399
imp 21400 89
imp 21401 89
imp 20907 21402
imp 21403 89
imp 21404 89
imp 20906 21405
imp 21406 89
imp 21407 89
imp 20905 21408
imp 21409 89
imp 21410 89
imp 20904 21411
imp 21412 89
imp 21413 89
imp 21384 21414
imp 21415 89
imp 21383 21416
+ 549 253
* 21418 21418
+ 21419 549
+ 548 21420
* 21421 21421
+ 21422 548
+ 539 21423
* 21424 21424
+ 21425 539
= 578 21426
= 369 519
imp 265 89
imp 20911 21429
imp 21430 89
imp 21431 89
imp 20910 21432
imp 21433 89
imp 21434 89
imp 20909 21435
imp 21436 89
imp 21437 89
imp 20908 21438
imp 21439 89
imp 21440 89
imp 20907 21441
imp 21442 89
imp 21443 89
imp 20906 21444
imp 21445 89
imp 21446 89
imp 20905 21447
imp 21448 89
imp 21449 89
imp 20904 21450
imp 21451 89
imp 21452 89
imp 21384 21453
imp 21454 89
imp 21455 89
imp 21428 21456
imp 21457 89
imp 21427 21458
all 21459
+ 7252 9174
* 21461 21461
+ 21462 7252
+ 2940 298
* 21464 21464
+ 21465 2940
+ 7503 21466
* 21467 21467
+ 21468 7503
= 21463 21469
= 479 7494
= 292 17
= 138 5
= 123 1
imp 21474 89
imp 21473 21475
imp 21476 89
imp 21477 89
imp 21472 21478
imp 21479 89
imp 21480 89
imp 20909 21481
imp 21482 89
imp 21483 89
imp 20908 21484
imp 21485 89
imp 21486 89
imp 20907 21487
imp 21488 89
imp 21489 89
imp 20906 21490
imp 21491 89
imp 21492 89
imp 20905 21493
imp 21494 89
imp 21495 89
imp 20904 21496
imp 21497 89
imp 21498 89
imp 21384 21499
imp 21500 89
imp 21501 89
imp 21428 21502
imp 21503 89
imp 21504 89
imp 21471 21505
imp 21506 89
imp 21470 21507
all 21508
all 21509
+ 7354 14422
* 21511 21511
+ 21512 7354
+ 530 123
* 21514 21514
+ 21515 530
+ 529 21516
* 21517 21517
+ 21518 529
+ 21519 298
* 21520 21520
+ 21521 21519
+ 7615 21522
* 21523 21523
+ 21524 7615
= 21513 21525
= 580 7606
= 281 123
= 282 17
= 292 5
imp 4939 89
imp 21530 21531
imp 21532 89
imp 21533 89
imp 21529 21534
imp 21535 89
imp 21536 89
imp 21528 21537
imp 21538 89
imp 21539 89
imp 20907 21540
imp 21541 89
imp 21542 89
imp 20906 21543
imp 21544 89
imp 21545 89
imp 20905 21546
imp 21547 89
imp 21548 89
imp 20904 21549
imp 21550 89
imp 21551 89
imp 21384 21552
imp 21553 89
imp 21554 89
imp 21428 21555
imp 21556 89
imp 21557 89
imp 21471 21558
imp 21559 89
imp 21560 89
imp 21527 21561
imp 21562 89
imp 21526 21563
all 21564
all 21565
all 21566
+ 528 235
* 21568 21568
+ 21569 528
+ 21570 298
* 21571 21571
+ 21572 21570
+ 7743 21573
* 21574 21574
+ 21575 7743
= 2791 21576
= 551 7734
= 273 138
= 280 123
= 281 17
= 282 5
= 292 1
imp 21583 89
imp 21582 21584
imp 21585 89
imp 21586 89
imp 21581 21587
imp 21588 89
imp 21589 89
imp 21580 21590
imp 21591 89
imp 21592 89
imp 21579 21593
imp 21594 89
imp 21595 89
imp 20905 21596
imp 21597 89
imp 21598 89
imp 20904 21599
imp 21600 89
imp 21601 89
imp 21384 21602
imp 21603 89
imp 21604 89
imp 21428 21605
imp 21606 89
imp 21607 89
imp 21471 21608
imp 21609 89
imp 21610 89
imp 21527 21611
imp 21612 89
imp 21613 89
imp 21578 21614
imp 21615 89
imp 21577 21616
all 21617
all 21618
all 21619
all 21620
+ 7869 301
* 21622 21622
+ 21623 7869
= 2176 21624
= 550 7860
imp 323 89
imp 21384 21627
imp 21628 89
imp 21629 89
imp 21428 21630
imp 21631 89
imp 21632 89
imp 21471 21633
imp 21634 89
imp 21635 89
imp 21527 21636
imp 21637 89
imp 21638 89
imp 21578 21639
imp 21640 89
imp 21641 89
imp 21626 21642
imp 21643 89
imp 21625 21644
all 21645
all 21646
all 21647
all 21648
all 21649
+ 7494 282
* 21651 21651
+ 21652 7494
+ 7606 21653
* 21654 21654
+ 21655 7606
+ 7987 21656
* 21657 21657
+ 21658 7987
+ 21659 301
* 21660 21660
+ 21661 21659
= 2083 21662
= 549 7981
= 369 282
= 370 292
= 271 138
= 272 123
= 273 17
= 280 5
imp 6312 89
imp 21670 21671
imp 21672 89
imp 21673 89
imp 21669 21674
imp 21675 89
imp 21676 89
imp 21668 21677
imp 21678 89
imp 21679 89
imp 21667 21680
imp 21681 89
imp 21682 89
imp 21666 21683
imp 21684 89
imp 21685 89
imp 21665 21686
imp 21687 89
imp 21688 89
imp 21471 21689
imp 21690 89
imp 21691 89
imp 21527 21692
imp 21693 89
imp 21694 89
imp 21578 21695
imp 21696 89
imp 21697 89
imp 21626 21698
imp 21699 89
imp 21700 89
imp 21664 21701
imp 21702 89
imp 21663 21703
all 21704
all 21705
all 21706
all 21707
all 21708
all 21709
+ 7175 385
* 21711 21711
+ 21712 7175
+ 7734 285
* 21714 21714
+ 21715 7734
+ 8121 21716
* 21717 21717
+ 21718 8121
+ 21719 301
* 21720 21720
+ 21721 21719
= 21713 21722
= 542 8115
= 580 281
= 479 282
= 369 292
= 370 138
= 271 123
= 272 17
= 273 5
imp 6374 89
imp 21731 21732
imp 21733 89
imp 21734 89
imp 21730 21735
imp 21736 89
imp 21737 89
imp 21729 21738
imp 21739 89
imp 21740 89
imp 21728 21741
imp 21742 89
imp 21743 89
imp 21727 21744
imp 21745 89
imp 21746 89
imp 21726 21747
imp 21748 89
imp 21749 89
imp 21725 21750
imp 21751 89
imp 21752 89
imp 21578 21753
imp 21754 89
imp 21755 89
imp 21626 21756
imp 21757 89
imp 21758 89
imp 21664 21759
imp 21760 89
imp 21761 89
imp 21724 21762
imp 21763 89
imp 21723 21764
all 21765
all 21766
all 21767
all 21768
all 21769
all 21770
all 21771
+ 1906 7252
* 21773 21773
+ 21774 1906
+ 8250 288
* 21776 21776
+ 21777 8250
+ 21778 301
* 21779 21779
+ 21780 21778
= 21775 21781
= 541 8244
= 550 280
= 551 281
= 580 282
= 479 292
= 369 138
= 370 123
= 271 17
= 273 1
imp 21791 89
imp 9545 21792
imp 21793 89
imp 21794 89
imp 21790 21795
imp 21796 89
imp 21797 89
imp 21789 21798
imp 21799 89
imp 21800 89
imp 21788 21801
imp 21802 89
imp 21803 89
imp 21787 21804
imp 21805 89
imp 21806 89
imp 21786 21807
imp 21808 89
imp 21809 89
imp 21785 21810
imp 21811 89
imp 21812 89
imp 21784 21813
imp 21814 89
imp 21815 89
imp 21664 21816
imp 21817 89
imp 21818 89
imp 21724 21819
imp 21820 89
imp 21821 89
imp 21783 21822
imp 21823 89
imp 21782 21824
all 21825
all 21826
all 21827
all 21828
all 21829
all 21830
all 21831
all 21832
+ 560 7354
* 21834 21834
+ 21835 560
+ 8244 273
* 21837 21837
+ 21838 8244
+ 8359 21839
* 21840 21840
+ 21841 8359
+ 21842 288
* 21843 21843
+ 21844 21842
+ 21845 301
* 21846 21846
+ 21847 21845
= 21836 21848
= 540 8359
= 542 273
= 549 280
= 550 281
= 551 282
= 580 292
= 479 138
= 369 123
= 370 17
imp 9556 9540
imp 21859 89
imp 21860 89
imp 21858 21861
imp 21862 89
imp 21863 89
imp 21857 21864
imp 21865 89
imp 21866 89
imp 21856 21867
imp 21868 89
imp 21869 89
imp 21855 21870
imp 21871 89
imp 21872 89
imp 21854 21873
imp 21874 89
imp 21875 89
imp 21853 21876
imp 21877 89
imp 21878 89
imp 21852 21879
imp 21880 89
imp 21881 89
imp 21851 21882
imp 21883 89
imp 21884 89
imp 21783 21885
imp 21886 89
imp 21887 89
imp 21850 21888
imp 21889 89
imp 21849 21890
all 21891
all 21892
all 21893
all 21894
all 21895
all 21896
all 21897
all 21898
all 21899
+ 8478 276
* 21901 21901
+ 21902 8478
+ 21903 288
* 21904 21904
+ 21905 21903
+ 21906 301
* 21907 21907
+ 21908 21906
= 2952 21909
= 530 8478
= 540 272
= 541 273
= 542 280
= 549 281
= 550 282
= 551 292
= 580 138
= 479 123
= 369 17
imp 9359 9547
imp 21921 89
imp 21922 89
imp 21920 21923
imp 21924 89
imp 21925 89
imp 21919 21926
imp 21927 89
imp 21928 89
imp 21918 21929
imp 21930 89
imp 21931 89
imp 21917 21932
imp 21933 89
imp 21934 89
imp 21916 21935
imp 21936 89
imp 21937 89
imp 21915 21938
imp 21939 89
imp 21940 89
imp 21914 21941
imp 21942 89
imp 21943 89
imp 21913 21944
imp 21945 89
imp 21946 89
imp 21912 21947
imp 21948 89
imp 21949 89
imp 21911 21950
imp 21951 89
imp 21910 21952
all 21953
all 21954
all 21955
all 21956
all 21957
all 21958
all 21959
all 21960
all 21961
all 21962
+ 580 17701
* 21964 21964
+ 21965 580
+ 557 21966
* 21967 21967
+ 21968 557
+ 7059 21969
* 21970 21970
+ 21971 7059
= 21972 1823
= 528 271
= 529 272
= 530 273
= 540 280
= 541 281
= 542 282
= 549 292
= 550 138
= 551 123
= 580 17
imp 9468 1837
imp 21984 89
imp 21985 89
imp 21983 21986
imp 21987 89
imp 21988 89
imp 21982 21989
imp 21990 89
imp 21991 89
imp 21981 21992
imp 21993 89
imp 21994 89
imp 21980 21995
imp 21996 89
imp 21997 89
imp 21979 21998
imp 21999 89
imp 22000 89
imp 21978 22001
imp 22002 89
imp 22003 89
imp 21977 22004
imp 22005 89
imp 22006 89
imp 21976 22007
imp 22008 89
imp 22009 89
imp 21975 22010
imp 22011 89
imp 22012 89
imp 21974 22013
imp 22014 89
imp 21973 22015
all 22016
all 22017
all 22018
all 22019
all 22020
all 22021
all 22022
all 22023
all 22024
all 22025
all 22026
all 22027
+ 551 1811
* 22029 22029
+ 22030 551
+ 2946 22031
* 22032 22032
+ 22033 2946
+ 7172 22034
* 22035 22035
+ 22036 7172
= 22037 1823
= 521 271
= 528 272
= 529 273
= 530 280
= 540 281
= 541 282
= 542 292
= 549 138
= 550 123
= 551 17
imp 22048 1840
imp 22049 89
imp 22050 89
imp 22047 22051
imp 22052 89
imp 22053 89
imp 22046 22054
imp 22055 89
imp 22056 89
imp 22045 22057
imp 22058 89
imp 22059 89
imp 22044 22060
imp 22061 89
imp 22062 89
imp 22043 22063
imp 22064 89
imp 22065 89
imp 22042 22066
imp 22067 89
imp 22068 89
imp 22041 22069
imp 22070 89
imp 22071 89
imp 22040 22072
imp 22073 89
imp 22074 89
imp 22039 22075
imp 22076 89
imp 22038 22077
all 22078
all 22079
all 22080
all 22081
all 22082
all 22083
all 22084
all 22085
all 22086
all 22087
all 22088
all 22089
all 22090
+ 1799 1814
* 22092 22092
+ 22093 1799
+ 1903 22094
* 22095 22095
+ 22096 1903
= 22097 1823
= 520 271
= 521 272
= 528 273
= 529 280
= 530 281
= 540 282
= 541 292
= 542 138
= 549 123
imp 22107 1843
imp 22108 89
imp 22109 89
imp 22106 22110
imp 22111 89
imp 22112 89
imp 22105 22113
imp 22114 89
imp 22115 89
imp 22104 22116
imp 22117 89
imp 22118 89
imp 22103 22119
imp 22120 89
imp 22121 89
imp 22102 22122
imp 22123 89
imp 22124 89
imp 22101 22125
imp 22126 89
imp 22127 89
imp 22100 22128
imp 22129 89
imp 22130 89
imp 22099 22131
imp 22132 89
imp 22098 22133
all 22134
all 22135
all 22136
all 22137
all 22138
all 22139
all 22140
all 22141
all 22142
all 22143
all 22144
all 22145
all 22146
all 22147
+ 541 580
* 22149 22149
+ 22150 541
+ 540 22151
* 22152 22152
+ 22153 540
+ 22154 1814
* 22155 22155
+ 22156 22154
+ 539 22157
* 22158 22158
+ 22159 539
= 22160 1823
= 519 271
= 520 272
= 521 273
= 528 280
= 529 281
= 530 282
= 540 292
= 541 138
imp 22169 1846
imp 22170 89
imp 22171 89
imp 22168 22172
imp 22173 89
imp 22174 89
imp 22167 22175
imp 22176 89
imp 22177 89
imp 22166 22178
imp 22179 89
imp 22180 89
imp 22165 22181
imp 22182 89
imp 22183 89
imp 22164 22184
imp 22185 89
imp 22186 89
imp 22163 22187
imp 22188 89
imp 22189 89
imp 22162 22190
imp 22191 89
imp 22161 22192
all 22193
all 22194
all 22195
all 22196
all 22197
all 22198
all 22199
all 22200
all 22201
all 22202
all 22203
all 22204
all 22205
all 22206
all 22207
+ 530 1805
* 22209 22209
+ 22210 530
+ 22211 1814
* 22212 22212
+ 22213 22211
+ 7503 22214
* 22215 22215
+ 22216 7503
= 22217 1823
= 7494 271
= 519 272
= 520 273
= 521 280
= 528 281
= 529 282
= 530 292
imp 22225 1849
imp 22226 89
imp 22227 89
imp 22224 22228
imp 22229 89
imp 22230 89
imp 22223 22231
imp 22232 89
imp 22233 89
imp 22222 22234
imp 22235 89
imp 22236 89
imp 22221 22237
imp 22238 89
imp 22239 89
imp 22220 22240
imp 22241 89
imp 22242 89
imp 22219 22243
imp 22244 89
imp 22218 22245
all 22246
all 22247
all 22248
all 22249
all 22250
all 22251
all 22252
all 22253
all 22254
all 22255
all 22256
all 22257
all 22258
all 22259
all 22260
all 22261
+ 7615 1817
* 22263 22263
+ 22264 7615
= 22265 1823
= 7606 271
= 7494 272
= 519 273
= 520 280
= 521 281
= 528 282
imp 22272 1852
imp 22273 89
imp 22274 89
imp 22271 22275
imp 22276 89
imp 22277 89
imp 22270 22278
imp 22279 89
imp 22280 89
imp 22269 22281
imp 22282 89
imp 22283 89
imp 22268 22284
imp 22285 89
imp 22286 89
imp 22267 22287
imp 22288 89
imp 22266 22289
all 22290
all 22291
all 22292
all 22293
all 22294
all 22295
all 22296
all 22297
all 22298
all 22299
all 22300
all 22301
all 22302
all 22303
all 22304
all 22305
all 22306
+ 520 549
* 22308 22308
+ 22309 520
+ 519 22310
* 22311 22311
+ 22312 519
+ 7740 22313
* 22314 22314
+ 22315 7740
+ 22316 1817
* 22317 22317
+ 22318 22316
= 22319 1823
= 7734 271
= 7606 272
= 7494 273
= 519 280
= 520 281
imp 22325 1855
imp 22326 89
imp 22327 89
imp 22324 22328
imp 22329 89
imp 22330 89
imp 22323 22331
imp 22332 89
imp 22333 89
imp 22322 22334
imp 22335 89
imp 22336 89
imp 22321 22337
imp 22338 89
imp 22320 22339
all 22340
all 22341
all 22342
all 22343
all 22344
all 22345
all 22346
all 22347
all 22348
all 22349
all 22350
all 22351
all 22352
all 22353
all 22354
all 22355
all 22356
all 22357
+ 7494 1796
* 22359 22359
+ 22360 7494
+ 7866 22361
* 22362 22362
+ 22363 7866
+ 22364 1817
* 22365 22365
+ 22366 22364
= 22367 1823
= 7860 271
= 7734 272
= 7606 273
= 7494 280
imp 22372 1858
imp 22373 89
imp 22374 89
imp 22371 22375
imp 22376 89
imp 22377 89
imp 22370 22378
imp 22379 89
imp 22380 89
imp 22369 22381
imp 22382 89
imp 22368 22383
all 22384
all 22385
all 22386
all 22387
all 22388
all 22389
all 22390
all 22391
all 22392
all 22393
all 22394
all 22395
all 22396
all 22397
all 22398
all 22399
all 22400
all 22401
all 22402
+ 7987 1799
* 22404 22404
+ 22405 7987
+ 22406 1817
* 22407 22407
+ 22408 22406
= 22409 1823
= 7981 271
= 7860 272
= 7734 273
imp 22413 1861
imp 22414 89
imp 22415 89
imp 22412 22416
imp 22417 89
imp 22418 89
imp 22411 22419
imp 22420 89
imp 22410 22421
all 22422
all 22423
all 22424
all 22425
all 22426
all 22427
all 22428
all 22429
all 22430
all 22431
all 22432
all 22433
all 22434
all 22435
all 22436
all 22437
all 22438
all 22439
all 22440
all 22441
+ 7981 540
* 22443 22443
+ 22444 7981
+ 8115 22445
* 22446 22446
+ 22447 8115
+ 22448 1799
* 22449 22449
+ 22450 22448
+ 22451 1817
* 22452 22452
+ 22453 22451
= 22454 1823
= 8115 271
= 7981 272
imp 22457 1864
imp 22458 89
imp 22459 89
imp 22456 22460
imp 22461 89
imp 22455 22462
all 22463
all 22464
all 22465
all 22466
all 22467
all 22468
all 22469
all 22470
all 22471
all 22472
all 22473
all 22474
all 22475
all 22476
all 22477
all 22478
all 22479
all 22480
all 22481
all 22482
all 22483
+ 8244 1790
* 22485 22485
+ 22486 8244
+ 22487 1799
* 22488 22488
+ 22489 22487
+ 22490 1817
* 22491 22491
+ 22492 22490
= 22493 1823
= 8244 271
imp 22495 1867
imp 22496 89
imp 22494 22497
all 22498
all 22499
all 22500
all 22501
all 22502
all 22503
all 22504
all 22505
all 22506
all 22507
all 22508
all 22509
all 22510
all 22511
all 22512
all 22513
all 22514
all 22515
all 22516
all 22517
all 22518
all 22519
spec 1893 271 3273
spec 22520 272 22521
spec 22484 273 22522
spec 22442 280 22523
spec 22403 281 22524
spec 22358 282 22525
spec 22307 292 22526
spec 22262 138 22527
spec 22208 123 22528
spec 22148 17 22529
spec 22091 5 22530
spec 22028 1 22531
spec 1881 521 22532
spec 21963 528 22533
spec 21900 529 22534
spec 21833 530 22535
spec 21772 540 22536
spec 21710 541 22537
spec 21650 542 22538
spec 21621 549 22539
spec 21567 550 22540
spec 21510 551 22541
spec 21460 580 22542
spec 21417 479 22543
= 1 1909
refl 7178
law 22546
subst 22545 7178 1823 3273 22547
mp 21368 22544 22548
mp 20947 21367 22549
intro 22550
mp 2472 3273 3273
intro 22552
intro 22553
mp 20476 3273 22554
intro 22555
dne 22556
mp 2472 22551 22557
intro 22558
mp 20475 3273 3273
intro 22560
intro 22561
mp 20476 3273 22562
intro 22563
dne 22564
mp 20475 22559 22565
intro 22566
mp 20477 22567 3273
mp 20903 3273 22568
intro 22569
gen 22570
mp 20479 3273 22571
intro 22572
dne 22573
mp 20879 3273 22574
intro 22575
gen 22576
mp 20482 3273 22577
intro 22578
dne 22579
mp 20855 3273 22580
intro 22581
gen 22582
mp 20485 3273 22583
intro 22584
dne 22585
mp 20831 3273 22586
intro 22587
gen 22588
mp 20488 3273 22589
intro 22590
dne 22591
mp 20807 3273 22592
intro 22593
gen 22594
mp 20491 3273 22595
intro 22596
dne 22597
mp 20784 3273 22598
intro 22599
gen 22600
mp 20494 3273 22601
intro 22602
dne 22603
mp 20761 3273 22604
intro 22605
gen 22606
mp 20497 3273 22607
intro 22608
dne 22609
mp 20738 3273 22610
intro 22611
gen 22612
mp 20500 3273 22613
intro 22614
dne 22615
mp 20707 3273 22616
intro 22617
gen 22618
mp 20503 3273 22619
intro 22620
dne 22621
mp 20676 3273 22622
intro 22623
gen 22624
mp 20506 3273 22625
intro 22626
dne 22627
mp 20640 3273 22628
intro 22629
gen 22630
mp 20509 3273 22631
intro 22632
dne 22633
mp 20610 3273 22634
intro 22635
gen 22636
mp 20512 20582 22637
intro 22638
dne 22639
mp 2675 3273 22640
intro 22641
gen 22642
mp 2821 3273 22643
intro 22644
dne 22645
mp 20474 3273 22646
intro 22647
gen 22648
mp 2824 3273 22649
intro 22650
dne 22651
intro 22652
gen 22653
gen 22654
gen 22655
gen 22656
gen 22657
gen 22658
gen 22659
gen 22660
gen 22661
gen 22662
gen 22663
gen 22664
mp 2838 20453 22665
intro 22666
s 1301
* 22668 5
s 22669
= 924 22670
imp 22671 89
all 22672
imp 22673 89
* 1 22670
+ 22675 138
= 17 22676
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
imp 22674 22681
imp 22682 89
= 776 16840
imp 22684 89
all 22685
imp 22686 89
imp 22687 877
all 22688
all 22689
all 22690
imp 22691 89
imp 22683 22692
imp 22693 89
imp 22694 89
imp 791 22695
imp 22696 89
imp 22697 89
imp 774 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 2730
all 22707
all 22708
imp 2775 22709
all 22710
imp 2170 2730
all 22712
all 22713
ind 2775
imp 1754 882
imp 22716 89
imp 22717 89
imp 791 22718
imp 22719 89
imp 22720 89
imp 774 22721
imp 22722 89
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
imp 22729 262
spec 2172 5 3273
spec 22730 1 22731
mp 2170 22732 3273
subst 6341 5 1 22733 6343
= 479 1823
imp 22735 2473
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
spec 2512 17 3273
mp 774 22774 3273
intro 22775
mp 881 3273 3273
intro 22777
intro 22778
mp 2157 3273 22779
intro 22780
dne 22781
mp 881 22776 22782
intro 22783
mp 936 3273 3273
intro 22785
intro 22786
mp 2157 3273 22787
intro 22788
dne 22789
mp 936 22784 22790
intro 22791
mp 2158 3273 3273
intro 22793
intro 22794
mp 2160 3273 22795
intro 22796
dne 22797
mp 2158 22792 22798
intro 22799
mp 791 3273 3273
intro 22801
intro 22802
mp 2160 3273 22803
intro 22804
dne 22805
mp 791 22800 22806
intro 22807
mp 2161 3273 3273
intro 22809
intro 22810
mp 2163 3273 22811
intro 22812
dne 22813
mp 2161 22808 22814
intro 22815
mp 774 3273 3273
intro 22817
intro 22818
mp 2163 3273 22819
intro 22820
dne 22821
mp 774 22816 22822
intro 22823
mp 2164 22824 3273
mp 22773 3273 22825
intro 22826
gen 22827
mp 2166 3273 22828
intro 22829
dne 22830
mp 2730 3273 22831
intro 22832
gen 22833
mp 2169 3273 22834
intro 22835
dne 22836
subst 2511 1 5 22734 22837
intro 22838
gen 22839
gen 22840
mp 22714 22715 22841
imp 1563 831
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
all 22884
imp 22885 89
* 1517 5
s 22887
= 776 22888
imp 22889 89
all 22890
imp 22891 89
* 1 22888
+ 22893 123
= 17 22894
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
imp 22892 22899
imp 22900 89
= 776 273
imp 22902 89
all 22903
imp 22904 89
imp 22905 877
all 22906
all 22907
all 22908
imp 22909 89
imp 22901 22910
imp 22911 89
imp 22912 89
imp 936 22913
imp 22914 89
imp 22915 89
imp 922 22916
imp 22917 89
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 22886 22925
imp 22926 89
imp 22927 89
all 22928
= 549 578
imp 22930 831
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 22974 1778
imp 22975 89
imp 22976 89
all 22977
imp 22978 89
imp 1556 22979
all 22980
spec 1786 5 3273
spec 22981 1 22982
spec 1784 17 22983
mp 22706 22984 3273
= 580 1823
imp 22986 2473
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 23009 89
all 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 2511 23024
imp 1718 23025
spec 2733 17 3273
spec 23026 1 23027
mp 22886 23028 3273
* 15989 5
s 23030
= 924 23031
imp 23032 89
all 23033
imp 23034 89
* 1 23031
+ 23036 138
= 17 23037
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
imp 23035 23042
imp 23043 89
= 776 272
imp 23045 89
all 23046
imp 23047 89
imp 23048 877
all 23049
all 23050
all 23051
imp 23052 89
imp 23044 23053
imp 23054 89
imp 23055 89
imp 791 23056
imp 23057 89
imp 23058 89
imp 774 23059
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 2730
* 16840 5
s 23069
= 924 23070
imp 23071 89
all 23072
imp 23073 89
* 1 23070
+ 23075 138
= 17 23076
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
imp 23074 23081
imp 23082 89
= 776 271
imp 23084 89
all 23085
imp 23086 89
imp 23087 877
all 23088
all 23089
all 23090
imp 23091 89
imp 23083 23092
imp 23093 89
imp 23094 89
imp 791 23095
imp 23096 89
imp 23097 89
imp 774 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 2730
all 23107
spec 23108 1 3273
spec 23068 5 23109
mp 22924 23110 3273
mp 2511 23029 23111
intro 23112
mp 22924 3273 3273
intro 23114
intro 23115
mp 22926 3273 23116
intro 23117
dne 23118
mp 22924 23113 23119
intro 23120
mp 22886 3273 3273
intro 23122
intro 23123
mp 22926 3273 23124
intro 23125
dne 23126
mp 22886 23121 23127
intro 23128
mp 22927 23129 3273
mp 22773 3273 23130
intro 23131
gen 23132
mp 22929 22985 23133
intro 23134
dne 23135
intro 23136
gen 23137
gen 23138
intro 23139
gen 23140
mp 22711 22842 23141
mp 2776 22667 23142
intro 23143
= 551 1823
imp 23145 2473
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
= 550 1823
imp 23184 2473
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
= 549 1823
imp 23223 2473
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
= 542 1823
imp 23262 2473
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
= 541 1823
imp 23301 2473
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
= 540 1823
imp 23340 2473
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 23375 89
all 23376
imp 23377 89
= 530 1823
imp 23379 2473
imp 23380 89
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
= 529 1823
imp 23418 2473
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
= 528 1823
imp 23457 2473
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
= 521 1823
imp 23496 2473
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
imp 23525 89
all 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
= 520 1823
imp 23535 2473
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
= 519 1823
imp 23574 2473
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
= 7494 1823
imp 23613 2473
imp 23614 89
imp 23615 89
all 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
all 23649
imp 23650 89
= 7606 1823
imp 23652 2473
imp 23653 89
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
= 7734 1823
imp 23691 2473
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
= 7860 1823
imp 23730 2473
imp 23731 89
imp 23732 89
all 23733
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
= 7981 1823
imp 23769 2473
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
= 8115 1823
imp 23808 2473
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
= 8244 1823
imp 23847 2473
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
all 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
= 8359 1823
imp 23886 2473
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
= 8478 1823
imp 23925 2473
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
= 8592 1823
imp 23964 2473
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
= 8704 1823
imp 24003 2473
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
= 8817 1823
imp 24042 2473
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
* 529 369
+ 24081 530
= 271 24082
= 272 529
* 521 369
+ 24085 528
= 273 24086
= 280 521
= 281 541
= 282 370
= 292 551
= 138 550
= 123 549
= 17 542
= 5 479
= 1 580
imp 24096 89
imp 24095 24097
imp 24098 89
imp 24099 89
imp 24094 24100
imp 24101 89
imp 24102 89
imp 24093 24103
imp 24104 89
imp 24105 89
imp 24092 24106
imp 24107 89
imp 24108 89
imp 24091 24109
imp 24110 89
imp 24111 89
imp 24090 24112
imp 24113 89
imp 24114 89
imp 24089 24115
imp 24116 89
imp 24117 89
imp 24088 24118
imp 24119 89
imp 24120 89
imp 24087 24121
imp 24122 89
imp 24123 89
imp 24084 24124
imp 24125 89
imp 24126 89
imp 24083 24127
imp 24128 89
imp 2916 7150
imp 24130 89
imp 24131 89
imp 7038 24132
imp 24133 89
imp 24134 89
imp 7042 24135
imp 24136 89
= 479 580
* 24082 521
* 529 24086
+ 24140 51
= 24139 24141
* 551 542
* 550 549
+ 24144 51
= 24143 24145
imp 24142 24146
+ 20724 20747
* 24082 541
* 529 370
+ 24149 24150
= 24148 24151
+ 16353 16439
* 24086 541
* 521 370
+ 24154 24155
= 24153 24156
imp 24157 89
imp 24152 24158
imp 24159 89
imp 24160 89
imp 24147 24161
imp 24162 89
imp 24163 89
imp 24138 24164
imp 24165 89
imp 24166 89
imp 24137 24167
imp 24168 89
= 8704 21909
* 8478 280
= 24171 2446
imp 24172 2450
* 8478 281
+ 24174 2453
= 2452 24175
imp 24176 2461
imp 24177 89
imp 24178 89
imp 24173 24179
imp 24180 89
imp 24181 89
imp 115 24182
imp 24183 89
imp 24184 89
imp 2443 24185
imp 24186 89
imp 24187 89
imp 24170 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
spec 24078 521 3273
= 8592 21848
* 8359 280
* 8244 273
+ 24227 51
= 24226 24228
imp 24229 2450
* 8359 281
+ 24231 13218
= 2452 24232
imp 24233 2461
imp 24234 89
imp 24235 89
imp 24230 24236
imp 24237 89
imp 24238 89
imp 115 24239
imp 24240 89
imp 24241 89
imp 2443 24242
imp 24243 89
imp 24244 89
imp 24225 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
spec 24221 528 3273
= 8478 21781
* 8244 280
* 8115 7981
+ 24281 51
= 24280 24282
imp 24283 2450
* 8244 281
+ 24285 13113
= 2452 24286
* 7981 281
+ 24288 2458
= 2456 24289
imp 24290 89
imp 24287 24291
imp 24292 89
imp 24293 89
imp 24284 24294
imp 24295 89
imp 24296 89
imp 115 24297
imp 24298 89
imp 24299 89
imp 2443 24300
imp 24301 89
imp 24302 89
imp 24279 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
spec 24275 529 3273
= 8359 21722
* 8115 7734
* 7981 7860
+ 24336 51
= 24335 24337
imp 24338 2450
* 8115 281
+ 24340 12999
= 2452 24341
* 7860 281
+ 24343 12756
= 2456 24344
imp 24345 89
imp 24342 24346
imp 24347 89
imp 24348 89
imp 24339 24349
imp 24350 89
imp 24351 89
imp 115 24352
imp 24353 89
imp 24354 89
imp 2443 24355
imp 24356 89
imp 24357 89
imp 24334 24358
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
spec 24330 530 3273
= 8244 21662
* 7981 7606
* 7860 7734
+ 24388 51
= 24387 24389
imp 24390 2450
* 7981 7494
+ 24392 12883
= 2452 24393
* 7734 7494
+ 24395 12630
= 2456 24396
imp 24397 89
imp 24394 24398
imp 24399 89
imp 24400 89
imp 24391 24401
imp 24402 89
imp 24403 89
imp 115 24404
imp 24405 89
imp 24406 89
imp 2443 24407
imp 24408 89
imp 24409 89
imp 24386 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
spec 24382 540 3273
= 8115 21624
* 7860 7494
* 7734 7606
+ 24437 51
= 24436 24438
imp 24439 2450
* 7860 519
* 7734 520
+ 24441 24442
= 2452 24443
* 7606 519
* 7494 520
+ 24445 24446
= 2456 24447
imp 24448 89
imp 24444 24449
imp 24450 89
imp 24451 89
imp 24440 24452
imp 24453 89
imp 24454 89
imp 115 24455
imp 24456 89
imp 24457 89
imp 2443 24458
imp 24459 89
imp 24460 89
imp 24435 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
spec 24431 541 3273
= 7981 21576
imp 7591 2441
imp 24484 89
* 7734 519
* 7606 7494
+ 24487 51
= 24486 24488
* 528 17
= 24490 2449
imp 24489 24491
* 528 5
+ 24493 428
* 7606 521
+ 24442 24495
= 24494 24496
* 519 521
+ 24446 24498
= 2456 24499
imp 24500 89
imp 24497 24501
imp 24502 89
imp 24503 89
imp 24492 24504
imp 24505 89
imp 24506 89
imp 115 24507
imp 24508 89
imp 24509 89
imp 24485 24510
imp 24511 89
imp 24512 89
imp 24483 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
spec 24479 542 3273
= 7860 21525
imp 7479 2441
imp 24533 89
* 7606 520
* 7494 519
+ 24536 51
= 24535 24537
* 530 123
+ 24539 51
= 12094 24540
imp 24538 24541
* 529 5
+ 24543 14512
* 7494 528
+ 24495 24545
= 24544 24546
* 520 528
+ 24498 24548
= 2456 24549
imp 24550 89
imp 24547 24551
imp 24552 89
imp 24553 89
imp 24542 24554
imp 24555 89
imp 24556 89
imp 115 24557
imp 24558 89
imp 24559 89
imp 24534 24560
imp 24561 89
imp 24562 89
imp 24532 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
all 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
spec 24528 549 3273
= 7734 21469
imp 7375 2441
imp 24580 89
* 7494 521
* 519 520
+ 24583 51
= 24582 24584
= 12076 20811
imp 24585 24586
+ 12956 14430
+ 24545 17629
= 24588 24589
+ 12704 70
* 521 529
+ 24548 24592
= 24591 24593
imp 24594 89
imp 24590 24595
imp 24596 89
imp 24597 89
imp 24587 24598
imp 24599 89
imp 24600 89
imp 115 24601
imp 24602 89
imp 24603 89
imp 24581 24604
imp 24605 89
imp 24606 89
imp 24579 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
spec 24575 550 3273
= 7606 21426
imp 6932 2438
imp 24621 89
imp 24622 89
imp 7266 24623
imp 24624 89
* 519 528
* 520 521
+ 24627 51
= 24626 24628
imp 24629 20789
+ 12834 14401
+ 17629 17555
= 24631 24632
+ 11864 14409
+ 24592 20963
= 24634 24635
imp 24636 89
imp 24633 24637
imp 24638 89
imp 24639 89
imp 24630 24640
imp 24641 89
imp 24642 89
imp 115 24643
imp 24644 89
imp 24645 89
imp 24625 24646
imp 24647 89
imp 24648 89
imp 24620 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
spec 24616 551 3273
= 7494 21382
imp 20977 89
imp 24659 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
spec 24655 580 3273
= 519 7178
imp 20903 89
imp 24667 24668
imp 24669 89
spec 24663 479 3273
mp 24667 3273 3273
s 369
+ 24673 1
= 24674 540
imp 24675 89
all 24676
imp 24677 89
* 541 369
+ 24679 370
= 24680 540
imp 24681 89
imp 24678 24682
imp 24683 89
* 540 479
+ 24685 1
= 24686 530
imp 24687 89
imp 12833 24688
imp 24689 89
imp 6936 7267
imp 24691 89
imp 24692 89
imp 7149 24693
imp 24694 89
imp 24695 89
imp 2912 24696
imp 24697 89
= 580 551
* 528 479
+ 24700 529
* 24701 520
* 520 479
+ 24703 521
* 528 24704
+ 24705 51
= 24702 24706
* 550 541
* 549 542
+ 24709 51
= 24708 24710
imp 24707 24711
+ 20747 20770
* 24701 540
+ 24714 14659
= 24713 24715
+ 16439 16522
* 24704 540
+ 24718 14822
= 24717 24719
imp 24720 89
imp 24716 24721
imp 24722 89
imp 24723 89
imp 24712 24724
imp 24725 89
imp 24726 89
imp 24699 24727
imp 24728 89
imp 24729 89
imp 24698 24730
imp 24731 89
= 551 580
= 20768 20959
= 20771 20964
imp 24735 89
imp 24734 24736
imp 24737 89
imp 24738 89
imp 20957 24739
imp 24740 89
imp 24741 89
imp 24733 24742
imp 24743 89
imp 24744 89
imp 7158 24745
imp 24746 89
imp 24732 24747
imp 24690 24748
imp 7042 7376
imp 24750 89
imp 24751 89
imp 7266 24752
imp 24753 89
imp 24754 89
imp 6932 24755
imp 24756 89
= 551 550
* 521 5
+ 24759 528
* 24760 519
* 519 5
+ 24762 520
* 521 24763
+ 24764 51
= 24761 24765
* 549 540
* 542 541
+ 24768 51
= 24767 24769
imp 24766 24770
+ 20770 20793
* 24760 530
+ 24773 14743
= 24772 24774
+ 16522 16603
* 24763 530
+ 24777 14890
= 24776 24778
imp 24779 89
imp 24775 24780
imp 24781 89
imp 24782 89
imp 24771 24783
imp 24784 89
imp 24785 89
imp 24758 24786
imp 24787 89
imp 24788 89
imp 24757 24789
imp 24790 89
= 550 551
= 20791 24632
= 20794 24635
imp 24794 89
imp 24793 24795
imp 24796 89
imp 24797 89
imp 24630 24798
imp 24799 89
imp 24800 89
imp 24792 24801
imp 24802 89
imp 24803 89
imp 7275 24804
imp 24805 89
imp 24791 24806
imp 12961 24807
all 24808
= 7 528
imp 24810 89
all 24811
imp 24812 89
+ 24543 1
= 24814 528
imp 24815 89
imp 24813 24816
imp 24817 89
imp 349 7480
imp 24819 89
imp 24820 89
imp 7375 24821
imp 24822 89
imp 24823 89
imp 7038 24824
imp 24825 89
= 17 549
* 520 5
+ 24828 521
* 24829 7494
* 7494 5
+ 24831 519
* 520 24832
+ 24833 51
= 24830 24834
* 542 530
* 541 540
+ 24837 51
= 24836 24838
imp 24835 24839
* 542 17
+ 24841 20817
* 24829 529
+ 24843 14822
= 24842 24844
+ 12056 20814
* 24832 529
+ 24847 14966
= 24846 24848
imp 24849 89
imp 24845 24850
imp 24851 89
imp 24852 89
imp 24840 24853
imp 24854 89
imp 24855 89
imp 24827 24856
imp 24857 89
imp 24858 89
imp 24826 24859
imp 24860 89
= 549 17
imp 24585 20812
+ 20814 12056
= 24864 24589
+ 20817 24841
= 24866 24593
imp 24867 89
imp 24865 24868
imp 24869 89
imp 24870 89
imp 24863 24871
imp 24872 89
imp 24873 89
imp 24862 24874
imp 24875 89
imp 24876 89
imp 12055 24877
imp 24878 89
imp 24861 24879
imp 24818 24880
all 24881
all 24882
= 7 521
imp 24884 89
all 24885
imp 24886 89
+ 24493 1
= 24888 521
imp 24889 89
imp 24887 24890
imp 24891 89
imp 7479 2603
imp 24893 89
imp 24894 89
imp 7149 24895
imp 24896 89
* 24763 7606
* 7606 5
+ 24899 7494
* 519 24900
+ 24901 51
= 24898 24902
* 541 529
* 540 530
+ 24905 51
= 24904 24906
imp 24903 24907
* 540 123
+ 12031 24909
* 24763 528
+ 24911 14890
= 24910 24912
* 529 123
+ 12076 24914
* 24900 528
+ 24916 15033
= 24915 24917
imp 24918 89
imp 24913 24919
imp 24920 89
imp 24921 89
imp 24908 24922
imp 24923 89
imp 24924 89
imp 2609 24925
imp 24926 89
imp 24927 89
imp 24897 24928
imp 24929 89
imp 24538 20836
+ 24914 12076
= 24932 24546
+ 24909 12031
= 24934 24549
imp 24935 89
imp 24933 24936
imp 24937 89
imp 24938 89
imp 24931 24939
imp 24940 89
imp 24941 89
imp 2650 24942
imp 24943 89
imp 24944 89
imp 12075 24945
imp 24946 89
imp 24930 24947
imp 24892 24948
all 24949
all 24950
all 24951
= 7 520
imp 24953 89
all 24954
imp 24955 89
+ 24759 1
= 24957 520
imp 24958 89
imp 24956 24959
imp 24960 89
imp 7591 2603
imp 24962 89
imp 24963 89
imp 2599 24964
imp 24965 89
* 24832 7734
* 7734 5
+ 24968 7606
* 7494 24969
+ 24970 51
= 24967 24971
* 138 528
* 530 529
+ 24974 51
= 24973 24975
imp 24972 24976
+ 157 24539
* 24832 521
+ 24979 14966
= 24978 24980
* 528 123
+ 12094 24982
* 24969 521
+ 24984 15098
= 24983 24985
imp 24986 89
imp 24981 24987
imp 24988 89
imp 24989 89
imp 24977 24990
imp 24991 89
imp 24992 89
imp 2609 24993
imp 24994 89
imp 24995 89
imp 24966 24996
imp 24997 89
* 528 138
= 24999 20859
imp 24489 25000
+ 24982 12094
= 25002 24496
+ 24539 157
= 25004 24499
imp 25005 89
imp 25003 25006
imp 25007 89
imp 25008 89
imp 25001 25009
imp 25010 89
imp 25011 89
imp 2650 25012
imp 25013 89
imp 25014 89
imp 12093 25015
imp 25016 89
imp 24998 25017
imp 24961 25018
all 25019
all 25020
all 25021
all 25022
= 7 519
imp 25024 89
all 25025
imp 25026 89
+ 24828 1
= 25028 519
imp 25029 89
imp 25027 25030
imp 25031 89
imp 7719 2603
imp 25033 89
imp 25034 89
imp 2599 25035
imp 25036 89
* 24900 7860
* 7860 5
+ 25039 7734
* 7606 25040
+ 25041 51
= 25038 25042
* 138 521
* 292 528
+ 25045 51
= 25044 25046
imp 25043 25047
* 24900 520
+ 25049 15033
= 2619 25050
* 521 123
+ 24490 25052
* 25040 520
+ 25054 15171
= 25053 25055
imp 25056 89
imp 25051 25057
imp 25058 89
imp 25059 89
imp 25048 25060
imp 25061 89
imp 25062 89
imp 2609 25063
imp 25064 89
imp 25065 89
imp 25037 25066
imp 25067 89
* 521 138
* 528 292
+ 25070 51
= 25069 25071
imp 24439 25072
+ 25052 24490
= 25074 24443
= 2576 24447
imp 25076 89
imp 25075 25077
imp 25078 89
imp 25079 89
imp 25073 25080
imp 25081 89
imp 25082 89
imp 2650 25083
imp 25084 89
imp 25085 89
imp 12112 25086
imp 25087 89
imp 25068 25088
imp 25032 25089
all 25090
all 25091
all 25092
all 25093
all 25094
= 7 7494
imp 25096 89
all 25097
imp 25098 89
+ 24762 1
= 25100 7494
imp 25101 89
imp 25099 25102
imp 25103 89
imp 7845 2603
imp 25105 89
imp 25106 89
imp 2599 25107
imp 25108 89
* 24969 7981
* 7981 5
+ 25111 7860
* 7734 25112
+ 25113 51
= 25110 25114
* 138 520
= 25116 2616
imp 25115 25117
* 24969 519
+ 25119 15098
= 2619 25120
* 520 123
+ 2413 25122
* 25112 519
+ 25124 15238
= 25123 25125
imp 25126 89
imp 25121 25127
imp 25128 89
imp 25129 89
imp 25118 25130
imp 25131 89
imp 25132 89
imp 2609 25133
imp 25134 89
imp 25135 89
imp 25109 25136
imp 25137 89
* 520 138
= 25139 2550
imp 24390 25140
+ 25122 2413
+ 24392 24441
= 25142 25143
+ 24395 24445
= 2576 25145
imp 25146 89
imp 25144 25147
imp 25148 89
imp 25149 89
imp 25141 25150
imp 25151 89
imp 25152 89
imp 2650 25153
imp 25154 89
imp 25155 89
imp 12126 25156
imp 25157 89
imp 25138 25158
imp 25104 25159
all 25160
all 25161
all 25162
all 25163
all 25164
all 25165
= 7 7606
imp 25167 89
all 25168
imp 25169 89
+ 24831 1
= 25171 7606
imp 25172 89
imp 25170 25173
imp 25174 89
* 25040 8115
* 8115 5
+ 25177 7981
* 7860 25178
+ 25179 51
= 25176 25180
imp 25181 2617
* 25040 7494
+ 25183 15171
= 2619 25184
* 25178 7494
* 8115 1
+ 25186 25187
= 2624 25188
imp 25189 89
imp 25185 25190
imp 25191 89
imp 25192 89
imp 25182 25193
imp 25194 89
imp 25195 89
imp 2609 25196
imp 25197 89
imp 25198 89
imp 2608 25199
imp 25200 89
imp 24338 2551
* 8115 7606
+ 25203 24392
= 2582 25204
* 7860 7606
+ 25206 24395
= 2576 25207
imp 25208 89
imp 25205 25209
imp 25210 89
imp 25211 89
imp 25202 25212
imp 25213 89
imp 25214 89
imp 2650 25215
imp 25216 89
imp 25217 89
imp 2649 25218
imp 25219 89
imp 25201 25220
imp 25175 25221
all 25222
all 25223
all 25224
all 25225
all 25226
all 25227
all 25228
= 510 7734
imp 25230 89
imp 508 25231
imp 25232 89
* 25112 8244
* 8244 5
+ 25235 8115
* 7981 25236
+ 25237 51
= 25234 25238
imp 25239 2617
* 25112 280
+ 25241 15238
= 2619 25242
* 25236 280
* 8244 1
+ 25244 25245
= 2624 25246
imp 25247 89
imp 25243 25248
imp 25249 89
imp 25250 89
imp 25240 25251
imp 25252 89
imp 25253 89
imp 2609 25254
imp 25255 89
imp 25256 89
imp 2608 25257
imp 25258 89
* 8244 7860
= 25260 24282
imp 25261 2551
* 8244 7734
* 8115 280
+ 25263 25264
= 2582 25265
* 7981 7734
* 7860 280
+ 25267 25268
= 2576 25269
imp 25270 89
imp 25266 25271
imp 25272 89
imp 25273 89
imp 25262 25274
imp 25275 89
imp 25276 89
imp 2650 25277
imp 25278 89
imp 25279 89
imp 2649 25280
imp 25281 89
imp 25259 25282
imp 25233 25283
all 25284
all 25285
all 25286
all 25287
all 25288
all 25289
all 25290
all 25291
* 25178 8359
* 8359 5
+ 25294 8244
* 8115 25295
+ 25296 51
= 25293 25297
imp 25298 2617
* 25178 280
+ 25300 25187
= 2619 25301
* 25295 280
* 8359 1
+ 25303 25304
= 2624 25305
imp 25306 89
imp 25302 25307
imp 25308 89
imp 25309 89
imp 25299 25310
imp 25311 89
imp 25312 89
imp 2609 25313
imp 25314 89
imp 25315 89
imp 2608 25316
imp 25317 89
* 8359 7981
* 8244 8115
+ 25320 51
= 25319 25321
imp 25322 2551
* 8359 273
+ 25324 24280
= 2582 25325
* 8115 273
* 7981 280
+ 25327 25328
= 2576 25329
imp 25330 89
imp 25326 25331
imp 25332 89
imp 25333 89
imp 25323 25334
imp 25335 89
imp 25336 89
imp 2650 25337
imp 25338 89
imp 25339 89
imp 2649 25340
imp 25341 89
imp 25318 25342
imp 514 25343
all 25344
all 25345
all 25346
all 25347
all 25348
all 25349
all 25350
all 25351
all 25352
+ 25235 272
* 25354 8478
* 8478 5
+ 25356 8359
* 8244 25357
+ 25358 51
= 25355 25359
imp 25360 2617
* 25354 280
+ 25362 25245
= 2619 25363
* 25357 280
* 8478 1
+ 25365 25366
= 2624 25367
imp 25368 89
imp 25364 25369
imp 25370 89
imp 25371 89
imp 25361 25372
imp 25373 89
imp 25374 89
imp 2609 25375
imp 25376 89
imp 25377 89
imp 2608 25378
imp 25379 89
* 8478 272
* 8359 8244
+ 25382 51
= 25381 25383
imp 25384 2551
* 8478 273
+ 25386 24226
= 2582 25387
+ 24227 2661
= 2576 25389
imp 25390 89
imp 25388 25391
imp 25392 89
imp 25393 89
imp 25385 25394
imp 25395 89
imp 25396 89
imp 2650 25397
imp 25398 89
imp 25399 89
imp 2649 25400
imp 25401 89
imp 25380 25402
imp 514 25403
all 25404
all 25405
all 25406
all 25407
all 25408
all 25409
all 25410
all 25411
all 25412
all 25413
* 619 8592
* 8592 5
+ 25416 8478
* 271 25417
+ 25418 51
= 25415 25419
imp 25420 2617
* 25417 280
* 8592 1
+ 25422 25423
= 2624 25424
imp 25425 89
imp 2623 25426
imp 25427 89
imp 25428 89
imp 25421 25429
imp 25430 89
imp 25431 89
imp 2609 25432
imp 25433 89
imp 25434 89
imp 2608 25435
imp 25436 89
* 8592 272
* 8478 271
+ 25439 51
= 25438 25440
imp 25441 2551
* 8592 273
+ 25443 24171
= 2582 25444
imp 25445 2664
imp 25446 89
imp 25447 89
imp 25442 25448
imp 25449 89
imp 25450 89
imp 2650 25451
imp 25452 89
imp 25453 89
imp 2649 25454
imp 25455 89
imp 25437 25456
imp 514 25457
all 25458
all 25459
all 25460
all 25461
all 25462
all 25463
all 25464
all 25465
all 25466
all 25467
all 25468
* 619 8704
* 8704 5
+ 25471 370
* 271 25472
+ 25473 51
= 25470 25474
imp 25475 2617
* 25472 280
* 8704 1
+ 25477 25478
= 2624 25479
imp 25480 89
imp 2623 25481
imp 25482 89
imp 25483 89
imp 25476 25484
imp 25485 89
imp 25486 89
imp 2609 25487
imp 25488 89
imp 25489 89
imp 2608 25490
imp 25491 89
* 8704 272
= 25493 2653
imp 25494 2551
* 8704 273
+ 25496 2657
= 2582 25497
imp 25498 2664
imp 25499 89
imp 25500 89
imp 25495 25501
imp 25502 89
imp 25503 89
imp 2650 25504
imp 25505 89
imp 25506 89
imp 2649 25507
imp 25508 89
imp 25492 25509
imp 514 25510
all 25511
all 25512
all 25513
all 25514
all 25515
all 25516
all 25517
all 25518
all 25519
all 25520
all 25521
all 25522
spec 2690 521 3273
spec 25523 528 25524
spec 25469 529 25525
spec 25414 530 25526
spec 25353 540 25527
spec 25292 541 25528
spec 25229 542 25529
spec 25166 549 25530
spec 25095 550 25531
spec 25023 551 25532
spec 24952 580 25533
spec 24883 479 25534
spec 24809 369 25535
spec 24749 370 25536
mp 24684 25537 3273
mp 24169 25538 3273
mp 20903 24672 25539
intro 25540
mp 24670 24671 25541
intro 25542
mp 24665 24666 25543
intro 25544
mp 24657 24658 25545
intro 25546
mp 24618 24619 25547
intro 25548
mp 24577 24578 25549
intro 25550
mp 24530 24531 25551
intro 25552
mp 24481 24482 25553
intro 25554
mp 24433 24434 25555
intro 25556
mp 24384 24385 25557
intro 25558
mp 24332 24333 25559
intro 25560
mp 24277 24278 25561
intro 25562
mp 24223 24224 25563
intro 25564
intro 25565
imp 2912 12026
imp 25567 89
= 580 1
+ 20747 14409
* 528 369
+ 24714 25571
= 25570 25572
+ 16439 14401
* 520 369
+ 24718 25575
= 25574 25576
imp 25577 89
imp 25573 25578
imp 25579 89
imp 25580 89
imp 24712 25581
imp 25582 89
imp 25583 89
imp 25569 25584
imp 25585 89
imp 25586 89
imp 25568 25587
imp 25588 89
imp 7149 2516
imp 25590 89
imp 25591 89
imp 2912 25592
imp 25593 89
+ 20961 12466
= 25595 25572
+ 14438 12704
= 25597 25576
imp 25598 89
imp 25596 25599
imp 25600 89
imp 25601 89
imp 24712 25602
imp 25603 89
imp 25604 89
imp 2529 25605
imp 25606 89
imp 25607 89
imp 25594 25608
imp 25609 89
imp 2912 21001
imp 25611 89
= 20961 24710
imp 24707 25613
* 550 17
+ 25615 12466
= 25616 25572
+ 24841 64
= 25618 25576
imp 25619 89
imp 25617 25620
imp 25621 89
imp 25622 89
imp 25614 25623
imp 25624 89
imp 25625 89
imp 37 25626
imp 25627 89
imp 25628 89
imp 25612 25629
imp 25630 89
imp 2912 360
imp 25632 89
* 550 123
+ 14409 51
= 25634 25635
imp 24707 25636
= 21028 25576
imp 25638 89
imp 25617 25639
imp 25640 89
imp 25641 89
imp 25637 25642
imp 25643 89
imp 25644 89
imp 37 25645
imp 25646 89
imp 25647 89
imp 25633 25648
imp 25649 89
= 25634 21042
imp 24707 25651
+ 25615 64
= 25653 25572
= 2418 25576
imp 25655 89
imp 25654 25656
imp 25657 89
imp 25658 89
imp 25652 25659
imp 25660 89
imp 25661 89
imp 37 25662
imp 25663 89
imp 25664 89
imp 25633 25665
imp 25666 89
imp 24707 21062
= 21064 25572
imp 25669 25656
imp 25670 89
imp 25671 89
imp 25668 25672
imp 25673 89
imp 25674 89
imp 37 25675
imp 25676 89
imp 25677 89
imp 21061 25678
imp 25679 89
imp 24707 2397
= 2414 24715
= 2418 24719
imp 25683 89
imp 25682 25684
imp 25685 89
imp 25686 89
imp 25681 25687
imp 25688 89
imp 25689 89
imp 37 25690
imp 25691 89
imp 25692 89
imp 362 25693
imp 25694 89
* 24701 1
* 528 281
+ 25696 25697
= 2414 25698
* 24704 1
* 520 281
+ 25700 25701
= 2418 25702
imp 25703 89
imp 25699 25704
imp 25705 89
imp 25706 89
imp 25681 25707
imp 25708 89
imp 25709 89
imp 37 25710
imp 25711 89
imp 25712 89
imp 362 25713
imp 25714 89
= 25696 24706
imp 25716 2397
* 24701 280
+ 25718 25697
= 2414 25719
* 24704 280
+ 25721 21114
= 2418 25722
imp 25723 89
imp 25720 25724
imp 25725 89
imp 25726 89
imp 25717 25727
imp 25728 89
imp 25729 89
imp 37 25730
imp 25731 89
imp 25732 89
imp 362 25733
imp 25734 89
* 24701 273
+ 14659 51
= 25736 25737
imp 25738 2397
imp 25720 21135
imp 25740 89
imp 25741 89
imp 25739 25742
imp 25743 89
imp 25744 89
imp 37 25745
imp 25746 89
imp 25747 89
imp 362 25748
imp 25749 89
= 25736 21148
imp 25751 2397
+ 25718 21114
= 2414 25753
imp 25754 20463
imp 25755 89
imp 25756 89
imp 25752 25757
imp 25758 89
imp 25759 89
imp 37 25760
imp 25761 89
imp 25762 89
imp 362 25763
imp 25764 89
subst 21178 271 24082 3273 3273
subst 25765 272 529 3273 25766
subst 25750 273 24086 3273 25767
subst 25735 280 521 3273 25768
subst 25715 281 541 3273 25769
subst 25695 282 370 3273 25770
subst 25680 292 551 3273 25771
subst 25667 138 550 3273 25772
subst 25650 123 549 3273 25773
subst 25631 17 542 3273 25774
subst 25610 5 479 3273 25775
subst 25589 1 580 3273 25776
mp 24169 25566 25777
intro 25778
mp 24096 3273 3273
intro 25780
intro 25781
mp 24098 3273 25782
intro 25783
dne 25784
mp 24096 25779 25785
intro 25786
mp 24095 3273 3273
intro 25788
intro 25789
mp 24098 3273 25790
intro 25791
dne 25792
mp 24095 25787 25793
intro 25794
mp 24099 3273 3273
intro 25796
intro 25797
mp 24101 3273 25798
intro 25799
dne 25800
mp 24099 25795 25801
intro 25802
mp 24094 3273 3273
intro 25804
intro 25805
mp 24101 3273 25806
intro 25807
dne 25808
mp 24094 25803 25809
intro 25810
mp 24102 3273 3273
intro 25812
intro 25813
mp 24104 3273 25814
intro 25815
dne 25816
mp 24102 25811 25817
intro 25818
mp 24093 3273 3273
intro 25820
intro 25821
mp 24104 3273 25822
intro 25823
dne 25824
mp 24093 25819 25825
intro 25826
mp 24105 3273 3273
intro 25828
intro 25829
mp 24107 3273 25830
intro 25831
dne 25832
mp 24105 25827 25833
intro 25834
mp 24092 3273 3273
intro 25836
intro 25837
mp 24107 3273 25838
intro 25839
dne 25840
mp 24092 25835 25841
intro 25842
mp 24108 3273 3273
intro 25844
intro 25845
mp 24110 3273 25846
intro 25847
dne 25848
mp 24108 25843 25849
intro 25850
mp 24091 3273 3273
intro 25852
intro 25853
mp 24110 3273 25854
intro 25855
dne 25856
mp 24091 25851 25857
intro 25858
mp 24111 3273 3273
intro 25860
intro 25861
mp 24113 3273 25862
intro 25863
dne 25864
mp 24111 25859 25865
intro 25866
mp 24090 3273 3273
intro 25868
intro 25869
mp 24113 3273 25870
intro 25871
dne 25872
mp 24090 25867 25873
intro 25874
mp 24114 3273 3273
intro 25876
intro 25877
mp 24116 3273 25878
intro 25879
dne 25880
mp 24114 25875 25881
intro 25882
mp 24089 3273 3273
intro 25884
intro 25885
mp 24116 3273 25886
intro 25887
dne 25888
mp 24089 25883 25889
intro 25890
mp 24117 3273 3273
intro 25892
intro 25893
mp 24119 3273 25894
intro 25895
dne 25896
mp 24117 25891 25897
intro 25898
mp 24088 3273 3273
intro 25900
intro 25901
mp 24119 3273 25902
intro 25903
dne 25904
mp 24088 25899 25905
intro 25906
mp 24120 3273 3273
intro 25908
intro 25909
mp 24122 3273 25910
intro 25911
dne 25912
mp 24120 25907 25913
intro 25914
mp 24087 3273 3273
intro 25916
intro 25917
mp 24122 3273 25918
intro 25919
dne 25920
mp 24087 25915 25921
intro 25922
mp 24123 3273 3273
intro 25924
intro 25925
mp 24125 3273 25926
intro 25927
dne 25928
mp 24123 25923 25929
intro 25930
mp 24084 3273 3273
intro 25932
intro 25933
mp 24125 3273 25934
intro 25935
dne 25936
mp 24084 25931 25937
intro 25938
mp 24126 3273 3273
intro 25940
intro 25941
mp 24128 3273 25942
intro 25943
dne 25944
mp 24126 25939 25945
intro 25946
mp 24083 3273 3273
intro 25948
intro 25949
mp 24128 3273 25950
intro 25951
dne 25952
mp 24083 25947 25953
intro 25954
+ 529 24086
* 25956 25956
+ 25957 529
+ 24082 25958
* 25959 25959
+ 25960 24082
+ 541 370
* 25962 25962
+ 25963 541
+ 521 25964
* 25965 25965
+ 25966 521
+ 25961 25967
* 25968 25968
+ 25969 25961
+ 25970 9760
* 25971 25971
+ 25972 25970
= 1823 25973
+ 528 24704
* 25975 25975
+ 25976 528
+ 24701 25977
* 25978 25978
+ 25979 24701
+ 540 369
* 25981 25981
+ 25982 540
+ 520 25983
* 25984 25984
+ 25985 520
+ 25980 25986
* 25987 25987
+ 25988 25980
* 7052 7052
+ 25990 580
+ 541 25991
* 25992 25992
+ 25993 541
+ 9897 25994
* 25995 25995
+ 25996 9897
+ 25989 25997
* 25998 25998
+ 25999 25989
= 21371 26000
= 370 24701
= 271 528
= 272 24704
= 273 520
= 280 540
= 281 369
= 282 550
= 292 549
= 138 542
= 123 541
= 17 580
imp 26012 198
imp 26013 89
imp 26014 89
imp 26011 26015
imp 26016 89
imp 26017 89
imp 26010 26018
imp 26019 89
imp 26020 89
imp 26009 26021
imp 26022 89
imp 26023 89
imp 26008 26024
imp 26025 89
imp 26026 89
imp 26007 26027
imp 26028 89
imp 26029 89
imp 26006 26030
imp 26031 89
imp 26032 89
imp 26005 26033
imp 26034 89
imp 26035 89
imp 26004 26036
imp 26037 89
imp 26038 89
imp 26003 26039
imp 26040 89
imp 26041 89
imp 26002 26042
imp 26043 89
imp 26001 26044
+ 540 253
* 26046 26046
+ 26047 540
+ 605 26048
* 26049 26049
+ 26050 605
+ 599 26051
* 26052 26052
+ 26053 599
= 578 26054
= 369 582
= 370 521
= 271 584
= 272 519
= 273 530
= 280 479
= 281 549
= 282 542
= 292 541
= 138 540
imp 26065 21429
imp 26066 89
imp 26067 89
imp 26064 26068
imp 26069 89
imp 26070 89
imp 26063 26071
imp 26072 89
imp 26073 89
imp 26062 26074
imp 26075 89
imp 26076 89
imp 26061 26077
imp 26078 89
imp 26079 89
imp 26060 26080
imp 26081 89
imp 26082 89
imp 26059 26083
imp 26084 89
imp 26085 89
imp 26058 26086
imp 26087 89
imp 26088 89
imp 26057 26089
imp 26090 89
imp 26091 89
imp 26056 26092
imp 26093 89
imp 26055 26094
all 26095
* 520 551
+ 26097 521
* 7494 551
+ 26099 519
+ 520 26100
* 26101 26101
+ 26102 520
+ 26098 26103
* 26104 26104
+ 26105 26098
+ 529 580
* 26107 26107
+ 26108 529
+ 7494 26109
* 26110 26110
+ 26111 7494
+ 26106 26112
* 26113 26113
+ 26114 26106
+ 10176 298
* 26116 26116
+ 26117 10176
+ 26115 26118
* 26119 26119
+ 26120 26115
= 21463 26121
= 479 26098
= 369 520
= 370 26100
= 271 7494
= 273 580
= 280 542
= 282 540
imp 26129 21481
imp 26130 89
imp 26131 89
imp 24089 26132
imp 26133 89
imp 26134 89
imp 26128 26135
imp 26136 89
imp 26137 89
imp 26127 26138
imp 26139 89
imp 26140 89
imp 24084 26141
imp 26142 89
imp 26143 89
imp 26126 26144
imp 26145 89
imp 26146 89
imp 26125 26147
imp 26148 89
imp 26149 89
imp 26124 26150
imp 26151 89
imp 26152 89
imp 26123 26153
imp 26154 89
imp 26122 26155
all 26156
all 26157
* 519 550
+ 26159 520
* 7606 550
+ 26161 7494
+ 519 26162
* 26163 26163
+ 26164 519
+ 26160 26165
* 26166 26166
+ 26167 26160
+ 528 551
* 26169 26169
+ 26170 528
+ 7606 26171
* 26172 26172
+ 26173 7606
+ 26168 26174
* 26175 26175
+ 26176 26168
+ 540 123
* 26178 26178
+ 26179 540
+ 541 26180
* 26181 26181
+ 26182 541
+ 26183 298
* 26184 26184
+ 26185 26183
+ 26177 26186
* 26187 26187
+ 26188 26177
= 21513 26189
= 580 26160
= 479 519
= 369 26162
= 370 7606
= 272 551
= 273 541
imp 26006 21540
imp 26197 89
imp 26198 89
imp 26196 26199
imp 26200 89
imp 26201 89
imp 26195 26202
imp 26203 89
imp 26204 89
imp 26003 26205
imp 26206 89
imp 26207 89
imp 26194 26208
imp 26209 89
imp 26210 89
imp 26193 26211
imp 26212 89
imp 26213 89
imp 26192 26214
imp 26215 89
imp 26216 89
imp 26191 26217
imp 26218 89
imp 26190 26219
all 26220
all 26221
all 26222
* 7494 549
+ 26224 519
* 7734 549
+ 26226 7606
+ 7494 26227
* 26228 26228
+ 26229 7494
+ 26225 26230
* 26231 26231
+ 26232 26225
+ 521 550
* 26234 26234
+ 26235 521
+ 7734 26236
* 26237 26237
+ 26238 7734
+ 26233 26239
* 26240 26240
+ 26241 26233
+ 540 235
* 26243 26243
+ 26244 540
+ 26245 298
* 26246 26246
+ 26247 26245
+ 26242 26248
* 26249 26249
+ 26250 26242
= 2791 26251
= 551 26225
= 580 7494
= 479 26227
= 369 7734
= 271 550
= 272 540
imp 26258 21596
imp 26259 89
imp 26260 89
imp 26257 26261
imp 26262 89
imp 26263 89
imp 26057 26264
imp 26265 89
imp 26266 89
imp 26256 26267
imp 26268 89
imp 26269 89
imp 26255 26270
imp 26271 89
imp 26272 89
imp 26254 26273
imp 26274 89
imp 26275 89
imp 26253 26276
imp 26277 89
imp 26252 26278
all 26279
all 26280
all 26281
all 26282
* 7606 542
+ 26284 7494
* 7860 542
+ 26286 7734
+ 7606 26287
* 26288 26288
+ 26289 7606
+ 26285 26290
* 26291 26291
+ 26292 26285
+ 7860 22310
* 26294 26294
+ 26295 7860
+ 26293 26296
* 26297 26297
+ 26298 26293
+ 26299 301
* 26300 26300
+ 26301 26299
= 2176 26302
= 550 26285
= 551 7606
= 580 26287
= 479 7860
= 370 549
imp 26308 21627
imp 26309 89
imp 26310 89
imp 26124 26311
imp 26312 89
imp 26313 89
imp 26307 26314
imp 26315 89
imp 26316 89
imp 26306 26317
imp 26318 89
imp 26319 89
imp 26305 26320
imp 26321 89
imp 26322 89
imp 26304 26323
imp 26324 89
imp 26303 26325
all 26326
all 26327
all 26328
all 26329
all 26330
* 7734 541
+ 26332 7606
* 7981 541
+ 26334 7860
+ 7734 26335
* 26336 26336
+ 26337 7734
+ 26333 26338
* 26339 26339
+ 26340 26333
+ 519 282
* 26342 26342
+ 26343 519
+ 7981 26344
* 26345 26345
+ 26346 7981
+ 26341 26347
* 26348 26348
+ 26349 26341
+ 26350 301
* 26351 26351
+ 26352 26350
= 2083 26353
= 549 26333
= 550 7734
= 551 26335
= 580 7981
imp 26192 21689
imp 26359 89
imp 26360 89
imp 26358 26361
imp 26362 89
imp 26363 89
imp 26357 26364
imp 26365 89
imp 26366 89
imp 26356 26367
imp 26368 89
imp 26369 89
imp 26355 26370
imp 26371 89
imp 26354 26372
all 26373
all 26374
all 26375
all 26376
all 26377
all 26378
* 7860 540
+ 26380 7734
* 8115 540
+ 26382 7981
+ 7860 26383
* 26384 26384
+ 26385 7860
+ 26381 26386
* 26387 26387
+ 26388 26381
+ 8115 285
* 26390 26390
+ 26391 8115
+ 26389 26392
* 26393 26393
+ 26394 26389
+ 26395 301
* 26396 26396
+ 26397 26395
= 21713 26398
= 542 26381
= 549 7860
= 550 26383
= 551 8115
imp 26403 21753
imp 26404 89
imp 26405 89
imp 26402 26406
imp 26407 89
imp 26408 89
imp 26401 26409
imp 26410 89
imp 26411 89
imp 26400 26412
imp 26413 89
imp 26399 26414
all 26415
all 26416
all 26417
all 26418
all 26419
all 26420
all 26421
* 7981 530
+ 26423 7860
* 8244 530
+ 26425 8115
+ 7981 26426
* 26427 26427
+ 26428 7981
+ 26424 26429
* 26430 26430
+ 26431 26424
+ 26432 288
* 26433 26433
+ 26434 26432
+ 26435 301
* 26436 26436
+ 26437 26435
= 21775 26438
= 541 26424
= 542 7981
= 549 26426
imp 26442 21816
imp 26443 89
imp 26444 89
imp 26441 26445
imp 26446 89
imp 26447 89
imp 26440 26448
imp 26449 89
imp 26439 26450
all 26451
all 26452
all 26453
all 26454
all 26455
all 26456
all 26457
all 26458
* 8115 529
+ 26460 7981
+ 8115 273
* 26462 26462
+ 26463 8115
+ 26461 26464
* 26465 26465
+ 26466 26461
+ 26467 288
* 26468 26468
+ 26469 26467
+ 26470 301
* 26471 26471
+ 26472 26470
= 21836 26473
= 540 26461
= 541 8115
imp 26476 21885
imp 26477 89
imp 26478 89
imp 26475 26479
imp 26480 89
imp 26474 26481
all 26482
all 26483
all 26484
all 26485
all 26486
all 26487
all 26488
all 26489
all 26490
* 8244 528
+ 26492 8115
+ 26493 276
* 26494 26494
+ 26495 26493
+ 26496 288
* 26497 26497
+ 26498 26496
+ 26499 301
* 26500 26500
+ 26501 26499
= 2952 26502
= 530 26493
imp 26504 21950
imp 26505 89
imp 26503 26506
all 26507
all 26508
all 26509
all 26510
all 26511
all 26512
all 26513
all 26514
all 26515
all 26516
spec 1881 24082 22532
spec 26517 529 26518
spec 26491 24086 26519
spec 26459 521 26520
spec 26422 541 26521
spec 26379 370 26522
spec 26331 551 26523
spec 26283 550 26524
spec 26223 549 26525
spec 26158 542 26526
spec 26096 479 26527
spec 26045 580 26528
= 21371 1
= 1 519
refl 520
law 26532
subst 26531 520 1823 3273 26533
subst 26530 520 25973 3273 26534
mp 25974 26529 26535
mp 24129 25955 26536
intro 26537
mp 23536 3273 22554
intro 26539
dne 26540
mp 2472 26538 26541
intro 26542
mp 23535 3273 3273
intro 26544
intro 26545
mp 23536 3273 26546
intro 26547
dne 26548
mp 23535 26543 26549
intro 26550
mp 23537 26551 3273
mp 24080 3273 26552
intro 26553
gen 26554
mp 23539 3273 26555
intro 26556
dne 26557
mp 24041 3273 26558
intro 26559
gen 26560
mp 23542 3273 26561
intro 26562
dne 26563
mp 24002 3273 26564
intro 26565
gen 26566
mp 23545 3273 26567
intro 26568
dne 26569
mp 23963 3273 26570
intro 26571
gen 26572
mp 23548 3273 26573
intro 26574
dne 26575
mp 23924 3273 26576
intro 26577
gen 26578
mp 23551 3273 26579
intro 26580
dne 26581
mp 23885 3273 26582
intro 26583
gen 26584
mp 23554 3273 26585
intro 26586
dne 26587
mp 23846 3273 26588
intro 26589
gen 26590
mp 23557 3273 26591
intro 26592
dne 26593
mp 23807 3273 26594
intro 26595
gen 26596
mp 23560 3273 26597
intro 26598
dne 26599
mp 23768 3273 26600
intro 26601
gen 26602
mp 23563 3273 26603
intro 26604
dne 26605
mp 23729 3273 26606
intro 26607
gen 26608
mp 23566 3273 26609
intro 26610
dne 26611
mp 23690 3273 26612
intro 26613
gen 26614
mp 23569 3273 26615
intro 26616
dne 26617
mp 23651 3273 26618
intro 26619
gen 26620
mp 23572 3273 26621
intro 26622
dne 26623
intro 26624
mp 657 3273 16029
intro 26626
dne 26627
mp 518 26625 26628
intro 26629
mp 514 3273 3273
intro 26631
intro 26632
mp 657 3273 26633
intro 26634
dne 26635
mp 514 26630 26636
intro 26637
mp 658 3273 3273
intro 26639
intro 26640
mp 660 3273 26641
intro 26642
dne 26643
mp 658 26638 26644
intro 26645
mp 504 3273 3273
intro 26647
intro 26648
mp 660 3273 26649
intro 26650
dne 26651
mp 504 26646 26652
intro 26653
mp 661 3273 3273
intro 26655
intro 26656
mp 829 3273 26657
intro 26658
dne 26659
mp 661 26654 26660
intro 26661
mp 828 3273 3273
intro 26663
intro 26664
mp 829 3273 26665
intro 26666
dne 26667
mp 828 26662 26668
intro 26669
mp 830 3273 3273
intro 26671
intro 26672
mp 832 3273 26673
intro 26674
dne 26675
mp 830 26670 26676
intro 26677
mp 827 3273 3273
intro 26679
intro 26680
mp 832 3273 26681
intro 26682
dne 26683
mp 827 26678 26684
intro 26685
mp 833 26686 3273
mp 23612 3273 26687
intro 26688
gen 26689
mp 835 3273 26690
intro 26691
dne 26692
mp 23573 3273 26693
intro 26694
gen 26695
mp 838 3273 26696
intro 26697
dne 26698
mp 23534 3273 26699
intro 26700
gen 26701
mp 841 3273 26702
intro 26703
dne 26704
mp 23495 3273 26705
intro 26706
gen 26707
mp 844 3273 26708
intro 26709
dne 26710
mp 23456 3273 26711
intro 26712
gen 26713
mp 847 3273 26714
intro 26715
dne 26716
mp 23417 3273 26717
intro 26718
gen 26719
mp 850 3273 26720
intro 26721
dne 26722
mp 23378 3273 26723
intro 26724
gen 26725
mp 853 3273 26726
intro 26727
dne 26728
mp 23339 3273 26729
intro 26730
gen 26731
mp 856 3273 26732
intro 26733
dne 26734
mp 23300 3273 26735
intro 26736
gen 26737
mp 859 3273 26738
intro 26739
dne 26740
mp 23261 3273 26741
intro 26742
gen 26743
mp 862 3273 26744
intro 26745
dne 26746
mp 23222 3273 26747
intro 26748
gen 26749
mp 865 3273 26750
intro 26751
dne 26752
mp 23183 3273 26753
intro 26754
gen 26755
mp 868 3273 26756
intro 26757
dne 26758
mp 23024 3273 26759
intro 26760
gen 26761
mp 871 3273 26762
intro 26763
dne 26764
mp 22773 3273 26765
intro 26766
gen 26767
mp 874 3273 26768
intro 26769
dne 26770
intro 26771
intro 26772
gen 26773
gen 26774
mp 2734 23144 26775
intro 26776
imp 2435 16255
imp 26778 89
imp 518 2600
imp 26780 89
imp 26781 89
imp 2435 26782
imp 26783 89
imp 26784 89
imp 495 26785
imp 26786 89
imp 26779 26787
imp 341 16346
imp 26789 89
imp 341 2516
imp 26791 89
imp 26792 89
imp 491 26793
imp 26794 89
imp 26790 26795
all 26796
imp 2111 2441
imp 26798 89
imp 2111 2516
imp 26800 89
imp 26801 89
imp 349 26802
imp 26803 89
imp 26799 26804
all 26805
all 26806
imp 495 2516
imp 26808 89
imp 26809 89
imp 349 26810
imp 26811 89
imp 6564 26812
all 26813
all 26814
all 26815
imp 491 2516
imp 26817 89
imp 26818 89
imp 349 26819
imp 26820 89
imp 6590 26821
all 26822
all 26823
all 26824
all 26825
spec 2527 138 3273
spec 26826 292 26827
spec 26816 282 26828
spec 26807 281 26829
spec 26797 17 26830
spec 26788 123 26831
mp 2608 26832 3273
mp 2649 3273 26833
imp 21474 4814
spec 2535 138 3273
spec 2534 292 26836
spec 2533 282 26837
spec 2532 281 26838
spec 2531 17 26839
spec 26835 123 26840
mp 2609 26841 3273
mp 2650 3273 26842
* 292 280
+ 4230 51
= 26844 26845
imp 26846 20589
* 282 273
+ 4316 51
= 26848 26849
imp 26850 20619
all 26851
+ 4405 51
= 5042 26853
= 3127 20655
imp 26854 26855
all 26856
all 26857
* 273 123
+ 26859 51
= 4386 26860
* 17 280
* 123 273
+ 26863 51
= 26862 26864
imp 26861 26865
all 26866
all 26867
all 26868
= 4482 2449
* 17 273
= 26871 2539
imp 26870 26872
all 26873
all 26874
all 26875
all 26876
spec 2546 138 3273
spec 26877 292 26878
spec 26869 282 26879
spec 26858 281 26880
spec 26852 17 26881
spec 26847 123 26882
* 370 17
+ 26884 271
* 26885 479
* 479 17
+ 26887 369
* 370 26888
+ 26889 51
= 26886 26890
imp 20587 26891
* 621 580
+ 18327 479
* 369 26894
+ 26895 51
= 26893 26896
imp 20615 26897
all 26898
* 1968 551
+ 12273 580
* 479 26901
+ 26902 51
= 26900 26903
imp 20653 26904
all 26905
all 26906
* 26894 550
* 580 12002
+ 26909 51
= 26908 26910
imp 20689 26911
all 26912
all 26913
all 26914
* 549 138
= 26916 20719
+ 12273 138
* 26918 549
+ 12466 550
* 551 26920
+ 26921 51
= 26919 26922
imp 26917 26923
all 26924
all 26925
all 26926
all 26927
* 542 138
* 549 292
+ 26930 51
= 26929 26931
* 2365 542
* 292 11865
+ 26934 51
= 26933 26935
imp 26932 26936
all 26937
all 26938
all 26939
all 26940
all 26941
= 9855 2550
* 2365 541
+ 12704 282
* 292 26945
+ 26946 51
= 26944 26947
imp 26943 26948
all 26949
all 26950
all 26951
all 26952
all 26953
all 26954
spec 2565 369 3273
spec 26955 370 26956
spec 26942 271 26957
spec 26928 272 26958
spec 26915 273 26959
spec 26907 280 26960
spec 26899 5 26961
spec 26892 1 26962
mp 2654 26963 3273
mp 2613 3273 26964
mp 2617 26883 26965
intro 26966
mp 2655 3273 26967
= 20591 1
+ 2581 16338
= 26970 1
= 2622 2662
= 2627 2658
imp 26973 89
imp 26972 26974
+ 4482 1
= 26976 272
imp 26977 89
imp 1958 26978
imp 26979 89
* 26885 273
+ 26981 2118
= 26982 20597
* 26888 273
* 479 1
+ 26984 26985
= 26986 20593
imp 26987 89
imp 26983 26988
imp 26989 89
imp 26980 26990
+ 4051 1
= 26992 271
imp 26993 89
imp 17899 26994
imp 26995 89
* 621 272
+ 26997 2626
= 26998 20627
* 26894 272
+ 27000 14369
= 27001 20623
imp 27002 89
imp 26999 27003
imp 27004 89
imp 26996 27005
all 27006
= 2567 370
imp 27008 89
imp 1172 27009
imp 27010 89
* 1968 17
+ 27012 26985
* 369 17
+ 20662 27014
= 27013 27015
* 26901 17
+ 27017 15573
+ 16171 12214
= 27018 27019
imp 27020 89
imp 27016 27021
imp 27022 89
imp 27011 27023
all 27024
all 27025
* 26894 17
+ 27027 14369
* 580 123
+ 27029 26887
= 27028 27030
* 12002 17
+ 27032 20961
* 551 17
+ 25634 27034
= 27033 27035
imp 27036 89
imp 27031 27037
imp 27038 89
imp 2571 27039
all 27040
all 27041
all 27042
* 26918 17
+ 27044 15573
* 551 123
+ 27046 157
= 27045 27047
* 26920 17
+ 27049 14409
* 549 123
+ 27051 25615
= 27050 27052
imp 27053 89
imp 27048 27054
imp 27055 89
imp 2571 27056
all 27057
all 27058
all 27059
all 27060
* 11865 17
+ 27062 14438
+ 9712 9698
= 27063 27064
imp 27065 89
imp 2577 27066
imp 27067 89
imp 2571 27068
all 27069
all 27070
all 27071
all 27072
all 27073
* 26945 17
+ 27075 14401
+ 21024 2413
= 27076 27077
imp 27078 89
imp 2577 27079
imp 27080 89
imp 2571 27081
all 27082
all 27083
all 27084
all 27085
all 27086
all 27087
spec 2594 369 3273
spec 27088 370 27089
spec 27074 271 27090
spec 27061 272 27091
spec 27043 273 27092
spec 27026 280 27093
spec 27007 5 27094
spec 26991 1 27095
mp 514 27096 3273
mp 26973 3273 3273
intro 27098
intro 27099
mp 26975 27097 27100
intro 27101
dne 27102
subst 26971 2627 2658 27103 3273
+ 5644 3131
= 1 26970
+ 5644 2581
+ 3131 16338
+ 3131 1
= 27108 27109
spec 4021 123 4022
refl 27107
law 27112
subst 27110 2581 3131 27111 27113
+ 1 16338
= 26970 27115
= 2579 21114
spec 66 282 3273
spec 27117 17 27118
refl 2624
law 27120
subst 27116 2413 5644 27119 27121
subst 26971 27107 27105 27114 27122
subst 27106 2624 27105 27123 27121
+ 3131 5644
+ 4231 1
+ 1 4231
= 27126 27127
spec 15 3131 3273
spec 27128 5644 27129
+ 3131 2413
+ 4231 2581
= 27132 27126
refl 27131
law 27134
subst 27133 2413 5644 27119 27135
+ 1 2581
= 20591 27137
refl 2582
law 27139
subst 27138 2581 3131 27111 27140
subst 26969 27131 27125 27136 27141
subst 26969 27125 27105 27130 27142
subst 26969 27105 2624 27124 27143
subst 26969 2624 2658 27104 27144
mp 2659 3273 27145
= 20595 1
+ 2575 6048
= 27148 1
mp 26972 3273 3273
intro 27150
intro 27151
mp 26975 27097 27152
intro 27153
dne 27154
subst 27149 2622 2662 27155 3273
+ 5226 5234
= 1 27148
+ 5226 2575
+ 5234 6048
= 27160 5545
refl 27159
law 27162
subst 27161 2575 5234 6055 27163
= 27148 6059
refl 2619
law 27166
subst 27165 157 5226 5346 27167
subst 27149 27159 27157 27164 27168
subst 27158 2619 27157 27169 27167
+ 5234 5226
spec 5962 5226 5963
+ 5234 157
+ 3128 2575
= 27174 5549
refl 27173
law 27176
subst 27175 157 5226 5346 27177
+ 1 2575
= 20595 27179
refl 2576
law 27181
subst 27180 2575 5234 6055 27182
subst 27147 27173 27171 27178 27183
subst 27147 27171 27157 27172 27184
subst 27147 27157 2619 27170 27185
subst 27147 2619 2662 27156 27186
mp 2663 27146 27187
intro 27188
mp 2666 26968 27189
intro 27190
mp 2669 26843 27191
intro 27192
mp 2672 26834 27193
intro 27194
intro 27195
mp 2628 3273 3273
intro 27197
intro 27198
mp 2630 3273 27199
intro 27200
dne 27201
mp 2628 27196 27202
intro 27203
mp 2623 3273 3273
intro 27205
intro 27206
mp 2630 3273 27207
intro 27208
dne 27209
mp 2623 27204 27210
intro 27211
mp 2631 3273 3273
intro 27213
intro 27214
mp 2633 3273 27215
intro 27216
dne 27217
mp 2631 27212 27218
intro 27219
mp 2618 3273 3273
intro 27221
intro 27222
mp 2633 3273 27223
intro 27224
dne 27225
mp 2618 27220 27226
intro 27227
mp 2634 3273 3273
intro 27229
intro 27230
mp 2636 3273 27231
intro 27232
dne 27233
mp 2634 27228 27234
intro 27235
mp 2609 3273 3273
intro 27237
intro 27238
mp 2636 3273 27239
intro 27240
dne 27241
mp 2609 27236 27242
intro 27243
mp 2637 3273 3273
intro 27245
intro 27246
mp 2639 3273 27247
intro 27248
dne 27249
mp 2637 27244 27250
intro 27251
mp 2608 3273 3273
intro 27253
intro 27254
mp 2639 3273 27255
intro 27256
dne 27257
mp 2608 27252 27258
intro 27259
mp 2640 27260 3273
intro 27261
intro 27262
gen 27263
gen 27264
gen 27265
gen 27266
gen 27267
gen 27268
gen 27269
gen 27270
gen 27271
gen 27272
gen 27273
gen 27274
gen 27275
gen 27276
mp 2691 26777 27277
intro 27278
* 2848 123
+ 27280 2410
= 27281 1
* 292 2567
+ 27283 157
* 282 1192
+ 27285 2575
+ 420 2575
= 27286 27287
mp 2568 3273 3273
intro 27289
intro 27290
mp 2570 3273 27291
intro 27292
dne 27293
refl 27284
law 27295
subst 27288 2567 123 27294 27296
+ 5625 5226
+ 3867 27298
= 1 27286
= 27286 1
+ 3867 5625
+ 27302 5226
* 5 282
+ 27304 6018
+ 27305 1
+ 27304 6020
= 27306 27307
+ 3127 5
+ 27309 1
+ 3127 8
= 27310 27311
all 27312
spec 23 3867 3273
spec 27313 5625 27314
spec 27308 5226 27315
+ 27302 157
+ 27305 2575
= 27318 27306
refl 27317
law 27320
subst 27319 157 5226 5346 27321
= 27286 27179
= 27285 1
+ 1 3647
* 292 27325
+ 5 3660
* 282 27327
= 27328 1
+ 2573 6079
+ 2410 6082
= 27331 1
+ 3867 6079
+ 27304 6082
+ 27304 1
= 27334 27335
refl 27333
law 27337
subst 27336 6079 5625 6148 27338
+ 1 6082
= 27331 27340
spec 3859 1 3860
refl 27330
law 27343
subst 27341 2573 3867 27342 27344
subst 27332 27333 27302 27339 27345
spec 5126 1 5127
spec 5373 3647 27347
subst 27329 27330 27302 27346 27348
= 27285 420
= 1192 1
+ 3647 1
spec 3663 1 3664
= 1192 13
refl 2567
law 27355
subst 27354 69 3647 3654 27356
subst 27351 27352 27325 27353 27357
refl 27283
law 27359
subst 27350 2567 27325 27358 27360
subst 27324 27326 27302 27349 27361
subst 27323 27283 27302 27362 27296
subst 27301 27317 27303 27322 27363
subst 27301 27303 27299 27316 27364
subst 27300 27284 27299 27365 27296
+ 27298 3867
+ 6018 5234
+ 27368 27304
= 27369 1
+ 3867 5226
+ 5625 27371
+ 6018 27335
= 27373 27307
* 123 2614
+ 27375 8
+ 27375 1
+ 5 27377
= 27376 27378
all 27379
spec 34 5625 3273
spec 27380 3867 27381
spec 27374 5226 27382
+ 5226 3867
+ 5625 27384
+ 5234 27304
+ 6018 27386
= 27387 6020
= 5545 6287
spec 15 5226 3273
spec 27389 3867 27390
refl 27385
law 27392
subst 27388 27384 27371 27391 27393
+ 27368 1
+ 6018 5545
= 27395 27396
+ 27375 5
+ 27398 1
= 27399 27376
all 27400
spec 23 5625 3273
spec 27401 5226 27402
spec 27397 3867 27403
subst 27370 27385 27372 27394 27404
subst 27370 27372 27299 27383 27405
+ 27298 2573
+ 27368 2410
= 27408 27395
refl 27407
law 27410
subst 27409 2573 3867 27342 27411
= 27281 5094
= 27280 1
* 20276 17
+ 5644 292
* 27416 123
= 27417 1
+ 6135 157
* 5644 123
+ 27420 2575
= 27421 1
+ 5625 157
+ 6018 2575
= 27424 6020
refl 27423
law 27426
subst 27425 157 5226 5346 27427
= 27421 27179
= 27420 1
subst 27430 6129 5625 6134 6136
refl 27419
law 27432
subst 27429 6135 5625 27431 27433
subst 27422 27423 27298 27428 27434
* 27416 1
+ 6097 2573
= 27436 27437
* 3132 1
* 3131 1
+ 27440 59
= 27439 27441
all 27442
spec 80 3843 3273
spec 27443 138 27444
spec 27438 17 27445
subst 27418 27419 27298 27435 27446
= 27280 3327
refl 2572
law 27449
subst 27448 2365 20276 20282 27450
subst 27414 27415 27298 27447 27451
refl 2574
law 27453
subst 27413 2572 27298 27452 27454
subst 27282 27407 27367 27412 27455
subst 27282 27367 27299 27406 27456
subst 27282 27299 27284 27366 27457
subst 27282 27284 2576 27297 27458
mp 2577 3273 27459
* 16707 123
+ 27461 509
= 27462 1
* 281 2567
+ 27464 2413
* 280 1192
+ 27466 2581
+ 4019 2581
= 27467 27468
refl 27465
law 27470
subst 27469 2567 123 27294 27471
* 5 3127
+ 27473 5644
+ 21114 27474
= 1 27467
= 27467 1
+ 21114 27473
+ 27478 5644
* 5 280
* 17 4039
+ 27480 27481
+ 27482 1
+ 27481 1
+ 27480 27484
= 27483 27485
+ 26871 5
+ 27487 1
+ 26871 8
= 27488 27489
all 27490
spec 23 21114 3273
spec 27491 27473 27492
spec 27486 5644 27493
+ 27478 2413
+ 27482 2581
= 27496 27483
refl 27495
law 27498
subst 27497 2413 5644 27119 27499
= 27467 27137
= 27466 1
* 281 27325
* 280 27327
= 27504 1
* 281 3647
+ 2579 27506
* 280 3660
+ 509 27508
= 27509 1
+ 21114 27506
+ 27480 27508
+ 27480 1
= 27512 27513
= 27508 1
* 5 5042
* 17 4041
= 27517 70
spec 4021 17 4022
refl 27516
law 27520
subst 27518 5042 3127 27519 27521
* 5 281
* 27523 17
* 26862 1
* 17 4019
= 27525 27526
spec 5312 281 5313
spec 27527 17 27528
* 2553 17
* 4386 123
= 27531 3327
spec 4021 5 4022
refl 27530
law 27534
subst 27532 2553 27523 27533 27535
= 1 27531
* 4386 1
* 280 70
= 27538 27539
* 1959 1
* 273 59
= 27541 27542
all 27543
spec 86 281 3273
spec 27544 5 27545
spec 27540 17 27546
subst 27537 27530 27506 27547 27535
subst 27515 27530 27524 27536 27548
subst 27515 27524 27516 27529 27549
subst 27515 27516 27473 27522 27550
refl 27511
law 27552
subst 27514 27506 27473 27551 27553
+ 1 27508
= 27509 27555
spec 4021 1 4022
refl 27507
law 27558
subst 27556 2579 21114 27557 27559
subst 27510 27511 27478 27554 27560
* 280 8
+ 509 4019
= 27562 27563
* 273 8
+ 1959 4042
= 27565 27566
all 27567
spec 74 281 3273
spec 27568 1 27569
spec 27564 3647 27570
subst 27505 27507 27478 27561 27571
= 27466 4019
refl 27464
law 27574
subst 27573 2567 27325 27358 27575
subst 27502 27503 27478 27572 27576
subst 27501 27464 27478 27577 27471
subst 27477 27495 27479 27500 27578
subst 27477 27479 27475 27494 27579
subst 27476 27465 27475 27580 27471
+ 27474 21114
+ 27481 3131
+ 27583 27480
= 27584 1
+ 21114 5644
+ 27473 27586
+ 27481 27513
= 27588 27485
* 123 4313
+ 27590 8
+ 27590 1
+ 5 27592
= 27591 27593
all 27594
spec 34 27473 3273
spec 27595 21114 27596
spec 27589 5644 27597
+ 5644 21114
+ 27473 27599
+ 3131 27480
+ 27481 27601
= 27602 27484
+ 1 3131
= 27109 27604
spec 15 5644 3273
spec 27605 21114 27606
refl 27600
law 27608
subst 27603 27599 27586 27607 27609
+ 27583 1
+ 27481 27109
= 27611 27612
+ 27590 5
+ 27614 1
= 27615 27591
all 27616
spec 23 27473 3273
spec 27617 5644 27618
spec 27613 21114 27619
subst 27585 27600 27587 27610 27620
subst 27585 27587 27475 27598 27621
+ 27474 2579
+ 27583 509
= 27624 27611
refl 27623
law 27626
subst 27625 2579 21114 27557 27627
+ 1 509
= 27462 27629
= 27461 1
+ 27523 282
* 27632 17
+ 26862 281
* 27634 123
= 27635 1
+ 27524 2413
* 26862 123
+ 27638 2581
= 27639 1
+ 27473 2413
+ 27481 2581
= 27642 27484
refl 27641
law 27644
subst 27643 2413 5644 27119 27645
= 27639 27137
= 27638 1
subst 27648 27516 27473 27522 27529
refl 27637
law 27650
subst 27647 27524 27473 27649 27651
subst 27640 27641 27474 27646 27652
* 27634 1
+ 27525 2579
= 27654 27655
+ 26863 5
* 27657 1
* 26863 1
+ 27659 59
= 27658 27660
all 27661
spec 80 27523 3273
spec 27662 282 27663
spec 27656 17 27664
subst 27636 27637 27474 27653 27665
= 27461 3327
+ 1 281
= 16707 27668
refl 2554
law 27670
subst 27669 2553 27523 27533 27671
refl 2578
law 27673
subst 27667 2554 27632 27672 27674
subst 27631 27633 27474 27666 27675
refl 2580
law 27677
subst 27630 2578 27474 27676 27678
subst 27463 27623 27582 27628 27679
subst 27463 27582 27475 27622 27680
subst 27463 27475 27465 27581 27681
subst 27463 27465 2582 27472 27682
mp 2583 27460 27683
intro 27684
intro 27685
gen 27686
gen 27687
gen 27688
gen 27689
gen 27690
gen 27691
gen 27692
gen 27693
mp 2595 27279 27694
intro 27695
* 2848 280
= 27697 1
* 2364 281
+ 2614 27699
* 2413 280
+ 26844 27701
= 27702 1
+ 2548 27699
+ 20588 27701
= 27705 1
+ 2550 27699
+ 4388 27701
= 27708 1
* 5 4014
+ 27710 2615
+ 51 27711
* 282 16707
+ 27713 51
= 1 27714
= 27714 1
+ 27711 51
* 17 3988
+ 27718 4230
+ 27719 51
= 27720 1
+ 51 2615
+ 27710 27722
+ 27718 337
+ 27718 1
+ 51 27725
= 27724 27726
* 123 3998
+ 27728 8
+ 27728 1
+ 5 27730
= 27729 27731
all 27732
spec 34 27710 3273
spec 27733 51 27734
spec 27727 2615 27735
+ 27710 2616
+ 27718 26845
= 27738 27725
+ 4230 1
+ 1 4230
= 27740 27741
spec 15 2615 3273
spec 27742 51 27743
refl 27737
law 27745
subst 27739 2616 27722 27744 27746
+ 27719 1
+ 27718 27740
= 27748 27749
+ 27728 5
+ 27751 1
= 27752 27729
all 27753
spec 23 27710 3273
spec 27754 2615 27755
spec 27750 51 27756
subst 27721 27737 27723 27747 27757
subst 27721 27723 27712 27736 27758
= 27714 3568
= 27713 1
* 292 27632
* 282 27634
= 27763 1
* 292 27523
+ 27765 2615
* 282 26862
+ 27767 4230
= 27768 27741
= 27767 1
* 3843 281
spec 6099 281 6100
= 27701 4020
refl 27699
law 27774
subst 27773 2364 3843 3861 27775
= 1 27701
spec 6111 281 6117
subst 27777 27699 27765 27778 27775
subst 27770 27699 27771 27776 27779
subst 27770 27771 27710 27772 27780
refl 27766
law 27782
subst 27769 27765 27710 27781 27783
+ 26862 1
* 282 27785
+ 27767 420
= 27786 27787
spec 5126 27523 5127
spec 27788 282 27789
subst 27764 27766 27711 27784 27790
= 27713 420
refl 2555
law 27793
subst 27792 2554 27632 27672 27794
subst 27761 27762 27711 27791 27795
refl 2556
law 27797
subst 27760 2555 27711 27796 27798
subst 27716 27717 27712 27759 27799
subst 27715 2556 27712 27800 27798
+ 27722 27710
+ 51 4230
+ 27803 27718
= 27804 1
+ 2615 27710
+ 51 27806
+ 4230 27718
+ 51 27808
= 27809 337
spec 27742 27710 27743
refl 27807
law 27812
subst 27810 27806 27711 27811 27813
+ 27803 1
+ 51 27740
= 27815 27816
spec 3471 2615 3472
spec 27817 27710 27818
subst 27805 27807 27712 27814 27819
+ 27722 27699
+ 27803 27701
= 27822 27815
= 27701 1
subst 27824 27771 27710 27772 27776
refl 27821
law 27826
subst 27823 27699 27710 27825 27827
+ 1 27701
= 27708 27829
= 4388 1
= 4388 3568
spec 27117 292 27118
refl 2550
law 27834
subst 27832 2549 2615 27833 27835
subst 27831 2616 27722 27744 27836
refl 27707
law 27838
subst 27830 2550 27722 27837 27839
subst 27709 27821 27802 27828 27840
subst 27709 27802 27712 27820 27841
subst 27709 27712 2556 27801 27842
= 27705 27829
refl 27704
law 27845
subst 27844 2548 2550 3273 27846
subst 27706 27707 2556 27843 27847
+ 27710 2614
= 1 27705
+ 2614 27710
+ 26844 1
+ 1 26844
= 27852 27853
spec 15 2614 3273
spec 27854 27710 27855
= 27702 27852
refl 27700
law 27858
subst 27857 27699 27710 27825 27859
spec 4021 138 4022
subst 27844 2548 2614 27861 27846
subst 27706 27700 27851 27860 27862
subst 27706 27851 27849 27856 27863
subst 27850 27704 27849 27864 27846
subst 27703 27851 27849 27856 27860
subst 27703 27849 27704 27865 27866
subst 27703 27704 2556 27848 27867
= 1 27702
subst 27869 27700 27849 27866 27859
* 20276 281
* 27416 280
= 27872 1
+ 27771 2614
* 5644 280
+ 27875 26844
= 27876 27853
refl 27874
law 27878
subst 27877 27771 27710 27772 27879
spec 27438 281 27445
subst 27873 27874 27849 27880 27881
= 27697 4020
refl 2552
law 27884
subst 27883 2365 20276 20282 27885
subst 27698 27871 27849 27882 27886
subst 27698 27849 27700 27870 27887
subst 27698 27700 2556 27868 27888
intro 27889
gen 27890
gen 27891
gen 27892
gen 27893
gen 27894
gen 27895
gen 27896
gen 27897
mp 2566 27696 27898
intro 27899
= 5630 1
= 2394 1
= 1 5557
refl 2539
law 27904
subst 27903 2539 5542 5564 27905
subst 6220 5542 2539 27906 6225
subst 27902 2449 2539 27907 3273
subst 5133 2448 2537 6061 5135
subst 27901 2448 2539 27908 27909
intro 27910
gen 27911
gen 27912
gen 27913
gen 27914
gen 27915
gen 27916
mp 2547 27900 27917
intro 27918
intro 6344
gen 27920
gen 27921
gen 27922
gen 27923
gen 27924
gen 27925
mp 2536 27919 27926
intro 27927
mp 2439 16020 20307
intro 27929
dne 27930
mp 349 3273 27931
mp 2435 3273 3273
intro 27933
intro 27934
mp 2442 3273 27935
intro 27936
dne 27937
mp 2435 3273 27938
mp 518 3273 16032
mp 353 3273 3273
intro 27941
intro 27942
mp 2436 16026 27943
intro 27944
dne 27945
mp 353 27940 27946
intro 27947
mp 2515 27939 27948
intro 27949
mp 2518 27932 27950
intro 27951
intro 27952
gen 27953
gen 27954
gen 27955
gen 27956
gen 27957
gen 27958
mp 2528 27928 27959
intro 27960
+ 550 276
* 27962 27962
+ 27963 550
+ 27964 288
* 27965 27965
+ 27966 27964
+ 27967 301
* 27968 27968
+ 27969 27967
= 549 27970
* 550 280
= 27972 2446
imp 27973 2450
+ 19838 2453
= 2452 27975
imp 27976 2461
imp 27977 89
imp 27978 89
imp 27974 27979
imp 27980 89
imp 27981 89
imp 115 27982
imp 27983 89
imp 27984 89
imp 2443 27985
imp 27986 89
imp 27987 89
imp 27971 27988
imp 27989 89
imp 27990 89
all 27991
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
spec 23298 282 3273
+ 580 273
* 28025 28025
+ 28026 580
+ 551 28027
* 28028 28028
+ 28029 551
+ 28030 288
* 28031 28031
+ 28032 28030
+ 28033 301
* 28034 28034
+ 28035 28033
= 550 28036
* 580 273
+ 28038 51
= 19369 28039
imp 28040 2450
* 580 282
+ 19775 28042
= 2452 28043
imp 28044 2461
imp 28045 89
imp 28046 89
imp 28041 28047
imp 28048 89
imp 28049 89
imp 115 28050
imp 28051 89
imp 28052 89
imp 2443 28053
imp 28054 89
imp 28055 89
imp 28037 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
all 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
all 28071
imp 28072 89
imp 28073 89
all 28074
imp 28075 89
imp 28076 89
all 28077
imp 28078 89
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
all 28086
imp 28087 89
spec 28021 292 3273
+ 2062 288
* 28090 28090
+ 28091 2062
+ 28092 301
* 28093 28093
+ 28094 28092
= 551 28095
* 580 280
= 28097 20614
imp 28098 2450
+ 19427 19485
= 2452 28100
+ 386 2458
= 2456 28102
imp 28103 89
imp 28101 28104
imp 28105 89
imp 28106 89
imp 28099 28107
imp 28108 89
imp 28109 89
imp 115 28110
imp 28111 89
imp 28112 89
imp 2443 28113
imp 28114 89
imp 28115 89
imp 28096 28116
imp 28117 89
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
all 28122
imp 28123 89
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
all 28128
imp 28129 89
imp 28130 89
all 28131
imp 28132 89
imp 28133 89
all 28134
imp 28135 89
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
all 28140
imp 28141 89
imp 28142 89
all 28143
imp 28144 89
spec 28086 138 3273
+ 271 285
* 28147 28147
+ 28148 271
+ 1814 28149
* 28150 28150
+ 28151 1814
+ 28152 301
* 28153 28153
+ 28154 28152
= 580 28155
imp 20587 2450
* 369 282
+ 19783 28158
= 2452 28159
* 370 281
* 271 282
+ 28161 28162
= 2456 28163
imp 28164 89
imp 28160 28165
imp 28166 89
imp 28167 89
imp 28157 28168
imp 28169 89
imp 28170 89
imp 115 28171
imp 28172 89
imp 28173 89
imp 2443 28174
imp 28175 89
imp 28176 89
imp 28156 28177
imp 28178 89
imp 28179 89
all 28180
imp 28181 89
imp 28182 89
all 28183
imp 28184 89
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
all 28189
imp 28190 89
imp 28191 89
all 28192
imp 28193 89
imp 28194 89
all 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
spec 28143 123 3273
+ 273 282
* 28205 28205
+ 28206 273
+ 272 28207
* 28208 28208
+ 28209 272
+ 376 28210
* 28211 28211
+ 28212 376
+ 28213 301
* 28214 28214
+ 28215 28213
= 479 28216
imp 2654 2450
+ 2656 19493
= 2452 28219
+ 2660 2453
= 2456 28221
imp 28222 89
imp 28220 28223
imp 28224 89
imp 28225 89
imp 28218 28226
imp 28227 89
imp 28228 89
imp 115 28229
imp 28230 89
imp 28231 89
imp 2443 28232
imp 28233 89
imp 28234 89
imp 28217 28235
imp 28236 89
imp 28237 89
all 28238
imp 28239 89
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
imp 28246 89
all 28247
imp 28248 89
imp 28249 89
all 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
all 28256
imp 28257 89
spec 28201 17 3273
+ 2080 301
* 28260 28260
+ 28261 2080
= 369 28262
imp 20457 2450
= 2452 20459
= 2456 20461
imp 28266 89
imp 28265 28267
imp 28268 89
imp 28269 89
imp 28264 28270
imp 28271 89
imp 28272 89
imp 115 28273
imp 28274 89
imp 28275 89
imp 2443 28276
imp 28277 89
imp 28278 89
imp 28263 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
spec 28256 5 3273
+ 271 235
* 28301 28301
+ 28302 271
+ 28303 298
* 28304 28304
+ 28305 28303
+ 291 28306
* 28307 28307
+ 28308 291
= 370 28309
imp 11137 2441
imp 28311 89
= 16767 2449
imp 2447 28313
+ 618 428
= 28315 2454
imp 28316 2461
imp 28317 89
imp 28318 89
imp 28314 28319
imp 28320 89
imp 28321 89
imp 115 28322
imp 28323 89
imp 28324 89
imp 28312 28325
imp 28326 89
imp 28327 89
imp 28310 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 28333 89
all 28334
imp 28335 89
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
all 28340
imp 28341 89
imp 28342 89
all 28343
imp 28344 89
spec 28297 282 3273
+ 19654 123
* 28347 28347
+ 28348 19654
+ 272 28349
* 28350 28350
+ 28351 272
+ 28352 298
* 28353 28353
+ 28354 28352
+ 2788 28355
* 28356 28356
+ 28357 2788
= 271 28358
* 19654 123
+ 28360 51
= 4575 28361
imp 20656 28362
* 19654 1
+ 4051 28364
= 28365 20658
= 2456 20661
imp 28367 89
imp 28366 28368
imp 28369 89
imp 28370 89
imp 28363 28371
imp 28372 89
imp 28373 89
imp 115 28374
imp 28375 89
imp 28376 89
imp 6616 28377
imp 28378 89
imp 28379 89
imp 28359 28380
imp 28381 89
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
spec 28343 421 3273
+ 26859 280
+ 28396 281
* 28397 28397
+ 28398 28396
+ 273 28399
* 28400 28400
+ 28401 273
+ 28402 298
* 28403 28403
+ 28404 28402
+ 14422 28405
* 28406 28406
+ 28407 14422
= 272 28408
* 28396 281
+ 28410 51
= 4482 28411
imp 20619 28412
* 28396 1
+ 1959 28414
= 28415 20621
+ 2553 70
= 28417 20625
imp 28418 89
imp 28416 28419
imp 28420 89
imp 28421 89
imp 28413 28422
imp 28423 89
imp 28424 89
imp 115 28425
imp 28426 89
imp 28427 89
imp 6590 28428
imp 28429 89
imp 28430 89
imp 28409 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
spec 28392 138 3273
+ 16707 282
* 28444 28444
+ 28445 16707
+ 280 28446
* 28447 28447
+ 28448 280
+ 2848 253
* 28450 28450
+ 28451 2848
+ 28449 28452
* 28453 28453
+ 28454 28449
+ 9174 28455
* 28456 28456
+ 28457 9174
= 273 28458
imp 16249 2438
imp 28460 89
imp 28461 89
imp 495 28462
imp 28463 89
* 280 2848
* 16707 282
+ 28466 51
= 28465 28467
imp 20589 28468
* 16707 1
+ 509 28470
= 28471 20591
* 2848 1
+ 2410 28473
= 28474 20595
imp 28475 89
imp 28472 28476
imp 28477 89
imp 28478 89
imp 28469 28479
imp 28480 89
imp 28481 89
imp 115 28482
imp 28483 89
imp 28484 89
imp 28464 28485
imp 28486 89
imp 28487 89
imp 28459 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
all 28494
imp 28495 89
spec 28440 429 3273
+ 2554 292
* 28498 28498
+ 28499 2554
+ 281 28500
* 28501 28501
+ 28502 281
+ 2365 7023
* 28504 28504
+ 28505 2365
+ 28503 28506
* 28507 28507
+ 28508 28503
+ 575 28509
* 28510 28510
+ 28511 575
= 280 28512
imp 2852 2855
imp 28514 89
imp 28515 89
imp 2111 28516
imp 28517 89
* 281 2365
* 2554 292
+ 28520 51
= 28519 28521
imp 2551 28522
* 2554 1
+ 5042 28524
= 28525 2582
* 2365 1
+ 2448 28527
= 28528 2576
imp 28529 89
imp 28526 28530
imp 28531 89
imp 28532 89
imp 28523 28533
imp 28534 89
imp 28535 89
imp 262 28536
imp 28537 89
imp 28538 89
imp 28518 28539
imp 28540 89
imp 28541 89
imp 28513 28542
imp 28543 89
imp 28544 89
all 28545
imp 28546 89
spec 28494 5 3273
imp 2422 89
imp 2402 28549
imp 28550 89
imp 28551 89
imp 2386 28552
imp 28553 89
imp 28554 89
imp 2377 28555
imp 28556 89
imp 28557 89
imp 727 28558
imp 28559 89
spec 28545 5 3273
mp 727 3273 3273
+ 2410 292
= 337 28563
imp 28564 89
all 28565
imp 28566 89
imp 349 2641
imp 28568 89
imp 28569 89
imp 28567 28570
imp 28571 89
imp 28572 89
imp 2111 28573
imp 28574 89
imp 2649 28575
imp 2599 354
imp 28577 89
imp 28578 89
imp 2435 28579
imp 28580 89
imp 28581 89
imp 495 28582
imp 28583 89
= 337 2554
imp 28585 89
all 28586
imp 28587 89
imp 28588 2372
imp 28589 89
imp 28590 89
imp 495 28591
imp 28592 89
imp 28584 28593
all 28594
imp 341 357
imp 28596 89
imp 28597 89
imp 491 28598
imp 28599 89
+ 509 281
= 337 28601
imp 28602 89
all 28603
imp 28604 89
imp 28605 2372
imp 28606 89
imp 28607 89
imp 491 28608
imp 28609 89
imp 28600 28610
all 28611
all 28612
imp 487 360
imp 28614 89
+ 1959 138
= 337 28616
imp 28617 89
all 28618
imp 28619 89
imp 28620 2372
imp 28621 89
imp 28622 89
imp 487 28623
imp 28624 89
imp 28615 28625
all 28626
all 28627
all 28628
imp 11137 360
imp 28630 89
imp 11137 2375
imp 28632 89
imp 28631 28633
all 28634
all 28635
all 28636
all 28637
imp 2920 2375
imp 28639 89
imp 19936 28640
all 28641
all 28642
all 28643
all 28644
all 28645
spec 2384 282 3273
spec 28646 292 28647
spec 28638 138 28648
spec 28629 123 28649
spec 28613 17 28650
spec 28595 5 28651
spec 28576 1 28652
mp 362 28653 3273
mp 2377 3273 28654
= 17 17
spec 2392 282 3273
spec 2391 292 28657
spec 2390 138 28658
spec 2389 123 28659
spec 2388 17 28660
spec 2387 5 28661
spec 28656 1 28662
mp 2386 3273 28663
+ 2573 138
* 281 28665
+ 2579 282
* 28667 292
+ 28668 51
= 28666 28669
imp 2551 28670
* 280 421
* 19367 282
+ 28673 51
= 28672 28674
imp 20589 28675
all 28676
* 273 28667
+ 4042 280
* 28679 281
+ 28680 51
= 28678 28681
imp 20619 28682
all 28683
all 28684
* 272 123
= 28686 20655
+ 4019 123
* 272 28688
* 2127 280
+ 28690 51
= 28689 28691
imp 28687 28692
all 28693
all 28694
all 28695
* 271 123
+ 19653 51
= 28697 28698
* 271 429
+ 2621 272
* 28701 138
+ 28702 51
= 28700 28703
imp 28699 28704
all 28705
all 28706
all 28707
all 28708
* 370 123
= 28710 2396
* 370 429
+ 2118 292
* 28713 138
+ 28714 51
= 28712 28715
imp 28711 28716
all 28717
all 28718
all 28719
all 28720
all 28721
spec 2408 282 3273
spec 28722 292 28723
spec 28709 138 28724
spec 28696 123 28725
spec 28685 17 28726
spec 28677 5 28727
spec 28671 1 28728
mp 2397 28729 3273
intro 28730
mp 2402 3273 28731
* 17 204
+ 28733 0
= 28734 123
imp 28735 89
imp 349 28736
imp 28737 89
* 28667 17
+ 5042 28739
= 28740 2582
* 28665 17
+ 2448 28742
= 28743 2576
imp 28744 89
imp 28741 28745
imp 28746 89
imp 28738 28747
= 364 138
imp 28749 89
imp 353 28750
imp 28751 89
* 19367 5
+ 509 28753
+ 16338 2553
= 28754 28755
+ 6048 2364
= 2412 28757
imp 28758 89
imp 28756 28759
imp 28760 89
imp 28752 28761
all 28762
* 28679 5
+ 1959 28764
+ 4482 509
= 28765 28766
* 28667 5
+ 2553 28768
+ 5042 2410
= 28769 28770
imp 28771 89
imp 28767 28772
imp 28773 89
imp 368 28774
all 28775
all 28776
* 2127 5
+ 4051 28778
+ 4575 1959
= 28779 28780
* 28688 5
+ 509 28782
+ 4386 159
= 28783 28784
imp 28785 89
imp 28781 28786
imp 28787 89
imp 368 28788
all 28789
all 28790
all 28791
* 28701 5
+ 618 28793
+ 16767 4051
= 28794 28795
imp 28796 2420
imp 28797 89
imp 368 28798
all 28799
all 28800
all 28801
all 28802
* 28713 5
+ 1965 28804
+ 26884 2364
= 28805 28806
imp 28807 2420
imp 28808 89
imp 368 28809
all 28810
all 28811
all 28812
all 28813
all 28814
spec 2429 282 3273
spec 28815 292 28816
spec 28803 138 28817
spec 28792 123 28818
spec 28777 17 28819
spec 28763 5 28820
spec 28748 1 28821
mp 368 28822 3273
mp 2415 3273 3273
intro 28824
intro 28825
mp 2421 28823 28826
intro 28827
dne 28828
mp 2415 3273 28829
mp 2419 3273 3273
intro 28831
intro 28832
mp 2421 28823 28833
intro 28834
dne 28835
mp 2419 28830 28836
intro 28837
mp 2422 28732 28838
intro 28839
mp 28551 28664 28840
intro 28841
mp 28554 28655 28842
intro 28843
mp 28557 28562 28844
intro 28845
mp 28560 28561 28846
intro 28847
mp 28547 28548 28848
intro 28849
mp 28496 28497 28850
intro 28851
mp 28442 28443 28852
intro 28853
mp 28394 28395 28854
intro 28855
mp 28345 28346 28856
intro 28857
mp 28299 28300 28858
intro 28859
mp 28258 28259 28860
intro 28861
mp 28203 28204 28862
intro 28863
mp 28145 28146 28864
intro 28865
mp 28088 28089 28866
intro 28867
mp 28023 28024 28868
intro 28869
intro 28870
mp 368 3273 3273
intro 28872
intro 28873
mp 444 3273 28874
intro 28875
dne 28876
mp 368 28871 28877
intro 28878
mp 362 3273 3273
intro 28880
intro 28881
mp 444 3273 28882
intro 28883
dne 28884
mp 362 28879 28885
intro 28886
mp 445 3273 3273
intro 28888
intro 28889
mp 728 3273 28890
intro 28891
dne 28892
mp 445 28887 28893
intro 28894
intro 28562
intro 28896
mp 728 3273 28897
intro 28898
dne 28899
mp 727 28895 28900
intro 28901
mp 729 28902 3273
mp 23300 3273 28903
intro 28904
gen 28905
mp 731 3273 28906
intro 28907
dne 28908
mp 23261 3273 28909
intro 28910
gen 28911
mp 734 3273 28912
intro 28913
dne 28914
mp 23222 3273 28915
intro 28916
gen 28917
mp 737 3273 28918
intro 28919
dne 28920
mp 23183 3273 28921
intro 28922
gen 28923
mp 740 3273 28924
intro 28925
dne 28926
mp 23024 3273 28927
intro 28928
gen 28929
mp 743 3273 28930
intro 28931
dne 28932
mp 22773 3273 28933
intro 28934
gen 28935
mp 746 3273 28936
intro 28937
dne 28938
mp 2730 3273 28939
intro 28940
gen 28941
mp 749 3273 28942
intro 28943
dne 28944
intro 28945
gen 28946
mp 2513 27961 28947
intro 28948
+ 5042 2578
= 28950 1
* 282 364
+ 28952 2364
* 17 6
+ 28954 0
* 281 28955
+ 28956 2413
+ 2579 2413
= 28957 28958
mp 365 3273 3273
intro 28960
intro 28961
mp 367 3273 28962
intro 28963
dne 28964
refl 28953
law 28966
subst 28959 364 17 28965 28967
* 1 27304
+ 3843 27304
+ 28969 28970
= 1 28957
= 28957 1
+ 28969 27304
+ 28974 3843
+ 27473 3127
+ 28976 5644
= 28977 1
+ 27304 3843
+ 28969 28979
+ 3127 5644
+ 27473 28981
+ 27473 1
= 28982 28983
+ 3127 1
+ 1 3127
= 28985 28986
spec 15 27304 3273
spec 28987 3843 28988
refl 28980
law 28990
subst 28984 28979 28970 28989 28991
+ 28976 1
+ 27473 28985
= 28993 28994
+ 27481 5
+ 28996 1
+ 27481 8
= 28997 28998
all 28999
spec 23 28969 3273
spec 29000 27304 29001
spec 28995 3843 29002
subst 28978 28980 28971 28992 29003
+ 28974 2364
+ 28976 2413
= 29006 28993
refl 29005
law 29008
subst 29007 2364 3843 3861 29009
= 28957 3865
= 28956 1
+ 64 5
* 282 29013
+ 3647 17
* 281 29015
= 29016 1
* 282 64
+ 29018 2410
+ 27506 5042
= 29020 1
+ 28969 2410
+ 27473 5042
= 29023 28983
spec 27117 5 27118
refl 29022
law 29026
subst 29024 2410 27304 29025 29027
= 29020 5098
= 27506 1
* 1 2410
= 27516 59
refl 29031
law 29033
subst 29032 2410 27304 29025 29034
* 3858 5
* 27523 1
* 5 2579
= 29037 29038
spec 86 1 3273
spec 85 282 29040
spec 29039 5 29041
* 420 5
= 27530 3887
spec 27117 1 27118
refl 29043
law 29046
subst 29044 420 3858 29045 29047
= 1 27530
* 509 1
* 280 59
= 29050 29051
all 29052
spec 86 282 3273
spec 29053 1 29054
spec 6114 5 29055
subst 29049 29043 29018 29056 29047
subst 29030 29043 29036 29048 29057
subst 29030 29036 29031 29042 29058
subst 29030 29031 28969 29035 29059
refl 29019
law 29061
subst 29029 29018 28969 29060 29062
subst 29021 29022 28974 29028 29063
* 281 27352
+ 27506 2579
= 29065 29066
all 27564
spec 74 282 3273
spec 29068 64 29069
spec 29067 5 29070
subst 29017 29019 28974 29064 29071
= 28956 2579
= 28955 1
+ 29013 0
add0 29013
law 29076
= 28955 3574
= 28954 1
* 5 337
* 17 3465
= 29081 1
+ 5 64
spec 3722 64 3723
* 5 51
+ 29085 59
* 17 51
+ 29087 69
= 29088 1
+ 5 59
+ 17 69
= 29091 25
= 70 3887
spec 66 5 3273
spec 29093 1 29094
refl 29090
law 29096
subst 29092 59 64 29095 29097
+ 1 69
= 29088 29099
spec 53 5 3273
refl 29086
law 29102
subst 29100 29085 5 29101 29103
subst 29089 29090 29083 29098 29104
* 17 337
+ 29087 70
= 29106 29107
spec 3907 51 3908
spec 29108 1 29109
subst 29082 29086 29083 29105 29110
subst 29082 29083 29013 29084 29111
= 28954 70
refl 363
law 29114
subst 29113 204 337 3590 29115
subst 29079 29080 29013 29112 29116
refl 364
law 29118
subst 29078 363 29013 29117 29119
subst 29074 29075 29013 29077 29120
refl 28952
law 29122
subst 29073 364 29013 29121 29123
subst 29012 29014 28974 29072 29124
subst 29011 28952 28974 29125 28967
subst 28973 29005 28975 29010 29126
subst 28973 28975 28971 29004 29127
subst 28972 28953 28971 29128 28967
+ 28969 3843
+ 27304 29130
+ 3127 27474
= 29132 1
+ 3127 28983
= 29134 28994
+ 4039 8
+ 4039 1
+ 5 29137
= 29136 29138
all 29139
spec 34 27304 3273
spec 29140 28969 29141
spec 29135 3843 29142
subst 29133 28980 28971 28992 29143
+ 27304 2411
+ 3127 2578
= 29146 28985
= 2578 1
+ 3858 292
* 29149 5
= 27633 1
+ 29036 2364
= 27637 1
+ 28969 2364
= 27641 28983
refl 29154
law 29156
subst 29155 2364 3843 3861 29157
= 27637 3865
= 27524 1
subst 29160 29031 28969 29035 29042
refl 29152
law 29162
subst 29159 29036 28969 29161 29163
subst 29153 29154 29130 29158 29164
* 27632 1
+ 29037 420
= 29166 29167
+ 26862 5
* 29169 1
+ 27525 59
= 29170 29171
all 29172
spec 80 3858 3273
spec 29173 292 29174
spec 29168 5 29175
subst 29151 29152 29130 29165 29176
= 2578 3887
= 2554 3890
refl 421
law 29180
subst 29179 420 3858 29045 29181
refl 2411
law 29183
subst 29178 421 29149 29182 29184
subst 29148 29150 29130 29177 29185
refl 29145
law 29187
subst 29147 2411 29130 29186 29188
+ 1 2578
= 28950 29190
refl 2412
law 29192
subst 29191 2410 27304 29025 29193
subst 28951 29145 29131 29189 29194
subst 28951 29131 28971 29144 29195
subst 28951 28971 28953 29129 29196
subst 28951 28953 2414 28968 29197
mp 2415 3273 29198
+ 2448 2572
= 29200 1
* 138 364
+ 29202 159
* 292 28955
+ 29204 157
+ 2573 157
= 29205 29206
refl 29203
law 29208
subst 29207 364 17 28965 29209
* 1 3334
+ 3930 3334
+ 29211 29212
= 1 29205
= 29205 1
+ 29211 3334
+ 29216 3930
+ 5625 2537
+ 29218 5226
= 29219 1
+ 3334 3930
+ 29211 29221
+ 5625 6300
+ 5625 1
= 29223 29224
+ 1 2537
= 3360 29226
spec 15 3334 3273
spec 29227 3930 29228
refl 29222
law 29230
subst 29225 29221 29212 29229 29231
+ 29218 1
+ 5625 3360
= 29233 29234
+ 6018 5
+ 29236 1
+ 6018 8
= 29237 29238
all 29239
spec 23 29211 3273
spec 29240 3334 29241
spec 29235 3930 29242
subst 29220 29222 29213 29232 29243
+ 29216 159
+ 29218 157
= 29246 29233
refl 29245
law 29248
subst 29247 159 3930 3944 29249
= 29205 3948
= 29204 1
* 138 29013
* 292 29015
= 29254 1
* 138 64
+ 29256 2043
+ 6079 2448
= 29258 1
+ 29211 2043
+ 5625 2448
= 29261 29224
refl 29260
law 29263
subst 29262 2043 3334 3870 29264
= 29258 6394
= 6079 1
* 1 2043
= 6129 59
refl 29268
law 29270
subst 29269 2043 3334 3870 29271
* 3444 5
* 3843 1
* 5 2573
= 29274 29275
spec 85 138 29040
spec 29276 5 29277
* 428 5
= 6137 3887
spec 3868 1 3869
refl 29279
law 29282
subst 29280 428 3444 29281 29283
= 1 6137
spec 5329 1 5330
spec 5436 5 29286
subst 29285 29279 29256 29287 29283
subst 29267 29279 29273 29284 29288
subst 29267 29273 29268 29278 29289
subst 29267 29268 29211 29272 29290
refl 29257
law 29292
subst 29266 29256 29211 29291 29293
subst 29259 29260 29216 29265 29294
* 292 27352
+ 6079 2573
= 29296 29297
spec 5374 64 5375
spec 29298 5 29299
subst 29255 29257 29216 29295 29300
= 29204 2573
refl 29202
law 29303
subst 29302 364 29013 29121 29304
subst 29252 29253 29216 29301 29305
subst 29251 29202 29216 29306 29209
subst 29215 29245 29217 29250 29307
subst 29215 29217 29213 29244 29308
subst 29214 29203 29213 29309 29209
+ 29211 3930
+ 3334 29311
+ 2537 27298
= 29313 1
+ 2537 29224
= 29315 29234
+ 5630 8
+ 5 6053
= 29317 29318
all 29319
spec 34 3334 3273
spec 29320 29211 29321
spec 29316 3930 29322
subst 29314 29222 29213 29232 29323
+ 3334 2416
+ 2537 2572
= 29326 3360
= 2572 1
+ 3444 123
* 29329 5
= 27415 1
+ 29273 159
= 27419 1
+ 29211 159
= 27423 29224
refl 29334
law 29336
subst 29335 159 3930 3944 29337
= 27419 3948
= 6135 1
subst 29340 29268 29211 29272 29278
refl 29332
law 29342
subst 29339 29273 29211 29341 29343
subst 29333 29334 29311 29338 29344
* 20276 1
+ 29274 428
= 29346 29347
+ 5644 5
* 29349 1
+ 6097 59
= 29350 29351
all 29352
spec 80 3444 3273
spec 29353 123 29354
spec 29348 5 29355
subst 29331 29332 29311 29345 29356
= 2572 3887
= 2365 3372
refl 429
law 29360
subst 29359 428 3444 29281 29361
refl 2416
law 29363
subst 29358 429 29329 29362 29364
subst 29328 29330 29311 29357 29365
refl 29325
law 29367
subst 29327 2416 29311 29366 29368
+ 1 2572
= 29200 29370
refl 2417
law 29372
subst 29371 2043 3334 3870 29373
subst 29201 29325 29312 29369 29374
subst 29201 29312 29213 29324 29375
subst 29201 29213 29203 29310 29376
subst 29201 29203 2418 29210 29377
mp 2419 29199 29378
intro 29379
intro 29380
gen 29381
gen 29382
gen 29383
gen 29384
gen 29385
gen 29386
gen 29387
mp 2430 28949 29388
intro 29389
= 28519 1
* 282 428
+ 2394 29392
* 281 2364
+ 2548 29394
= 29395 1
+ 2396 29392
+ 2550 29394
= 29398 1
* 1 3128
+ 29400 5236
+ 51 29401
= 1 28521
= 28521 1
+ 29401 51
= 27717 1
+ 29400 6193
+ 27710 337
+ 27710 1
+ 51 29409
= 29408 29410
+ 27718 8
+ 5 27725
= 29412 29413
all 29414
spec 34 29400 3273
spec 29415 51 29416
spec 29411 5236 29417
+ 29400 5557
= 27737 29409
+ 1 2615
= 5949 29421
spec 15 5236 3273
spec 29422 51 29423
refl 29419
law 29425
subst 29420 5557 6193 29424 29426
+ 27711 1
+ 27710 5949
= 29428 29429
+ 27718 5
+ 29431 1
= 29432 29412
all 29433
spec 23 29400 3273
spec 29434 5236 29435
spec 29430 51 29436
subst 29406 29419 29407 29427 29437
subst 29406 29407 29402 29418 29438
= 28521 3568
= 28520 1
* 29149 138
* 27632 292
= 29443 1
* 3858 138
+ 29445 2395
* 27523 292
+ 29447 2549
= 29448 1
+ 29400 2395
+ 27710 2549
= 29451 29409
spec 3859 138 3860
refl 29450
law 29454
subst 29452 2395 5236 29453 29455
+ 1 2549
= 29448 29457
= 29447 1
* 1 6048
* 5 4018
= 29461 59
spec 27117 138 27118
refl 29460
law 29464
subst 29462 6048 3128 29463 29465
spec 29039 138 29041
subst 29459 29460 29400 29466 29467
refl 29446
law 29469
subst 29458 29445 29400 29468 29470
subst 29449 29450 29401 29456 29471
spec 29168 138 29175
subst 29444 29446 29401 29472 29473
= 28520 3867
refl 2399
law 29476
subst 29475 421 29149 29182 29477
subst 29441 29442 29401 29474 29478
refl 2400
law 29480
subst 29440 2399 29401 29479 29481
subst 29404 29405 29402 29439 29482
subst 29403 2400 29402 29483 29481
+ 6193 29400
= 27802 1
+ 5236 29400
+ 51 29487
= 27807 337
spec 29422 29400 29423
refl 29488
law 29491
subst 29489 29487 29401 29490 29492
+ 27722 1
+ 51 5949
= 29494 29495
spec 3471 5236 3472
spec 29496 29400 29497
subst 29486 29488 29402 29493 29498
+ 6193 29392
+ 27722 29394
= 29501 29494
= 29394 1
* 282 3444
* 281 3843
= 29505 1
* 420 138
* 2553 292
= 29508 3867
refl 29507
law 29510
subst 29509 420 3858 29045 29511
= 1 29508
spec 6114 138 29055
subst 29513 29507 29504 29514 29511
subst 29506 29507 29445 29512 29515
subst 29506 29445 29460 29467 29516
subst 29506 29460 29400 29466 29517
= 29394 2579
refl 29392
law 29520
subst 29519 428 3444 29281 29521
subst 29503 29504 29400 29518 29522
refl 29500
law 29524
subst 29502 29392 29400 29523 29525
+ 1 29394
= 29398 29527
= 2550 1
= 2550 3568
refl 2396
law 29531
subst 29530 2395 5236 29453 29532
subst 29529 5557 6193 29424 29533
refl 29397
law 29535
subst 29528 2396 6193 29534 29536
subst 29399 29500 29485 29526 29537
subst 29399 29485 29402 29499 29538
subst 29399 29402 2400 29484 29539
= 29395 29527
refl 29393
law 29542
subst 29541 2394 2396 3273 29543
subst 29396 29397 2400 29540 29544
+ 29400 5630
= 1 29395
+ 5630 29400
+ 2614 1
+ 1 2614
= 29549 29550
spec 15 5630 3273
spec 29551 29400 29552
+ 5630 29392
+ 2614 29394
= 29555 29549
refl 29554
law 29557
subst 29556 29392 29400 29523 29558
spec 27117 123 27118
subst 29541 2394 5630 29560 29543
subst 29396 29554 29548 29559 29561
subst 29396 29548 29546 29553 29562
subst 29547 29393 29546 29563 29543
* 282 29329
* 281 20276
= 29566 1
+ 29504 2394
+ 29505 2548
= 29569 1
+ 29400 2394
+ 27710 2548
= 29572 29409
refl 29571
law 29574
subst 29573 2394 5630 29560 29575
+ 1 2548
= 29569 29577
refl 29568
law 29579
subst 29578 29504 29400 29518 29580
subst 29570 29571 29546 29576 29581
+ 3843 1
* 281 29583
+ 29505 2579
= 29584 29585
spec 29068 3444 29069
spec 29586 123 29587
subst 29567 29568 29546 29582 29588
= 28519 2579
refl 2398
law 29591
subst 29590 429 29329 29362 29592
subst 29391 29565 29546 29589 29593
subst 29391 29546 29393 29564 29594
subst 29391 29393 2400 29545 29595
intro 29596
gen 29597
gen 29598
gen 29599
gen 29600
gen 29601
gen 29602
gen 29603
mp 2409 29390 29604
intro 29605
gen 6343
gen 29607
gen 29608
gen 29609
gen 29610
gen 29611
gen 29612
mp 2393 29606 29613
intro 29614
mp 341 3273 3273
intro 29616
intro 29617
mp 361 3273 29618
intro 29619
dne 29620
mp 341 3273 29621
= 20165 2365
imp 29623 89
all 29624
imp 29625 89
spec 20179 429 20180
mp 20173 29627 20193
+ 20224 1
= 29629 2365
imp 29630 89
all 29631
imp 29632 89
= 20165 20224
imp 29634 89
all 29635
imp 29636 89
= 20196 5
imp 29638 89
all 29639
imp 29640 89
imp 29641 20177
imp 20204 29642
+ 123 428
spec 20223 29644 20225
spec 29643 429 29645
= 2 2364
imp 29647 89
all 29648
imp 29649 89
= 20165 1221
imp 29651 89
all 29652
imp 29653 89
imp 102 29654
imp 2599 29655
= 20240 3878
imp 29657 89
all 29658
imp 29659 89
imp 119 29660
imp 2435 29661
all 29662
spec 20256 123 20257
spec 29663 0 29664
spec 29656 428 29665
mp 359 3273 3273
intro 29667
intro 29668
mp 361 3273 29669
intro 29670
dne 29671
mp 358 29672 19210
intro 29673
dne 29674
mp 345 29666 29675
spec 102 428 3273
mp 29650 29676 29677
mp 29637 29646 29678
= 29644 429
= 20224 1
imp 29681 29641
spec 121 29644 3273
spec 29682 429 29683
= 1 2365
subst 29685 429 29329 29362 29361
+ 123 3444
spec 3373 3444 3374
= 20224 139
refl 29644
law 29690
subst 29689 428 3444 29281 29691
subst 29681 29687 29329 29688 29692
subst 29681 29329 429 29686 29693
mp 29680 29684 29694
mp 29633 29679 29695
mp 29626 29628 29696
mp 2369 3273 29697
mp 356 3273 3273
intro 29699
intro 29700
mp 358 29672 29701
intro 29702
dne 29703
mp 355 29704 27943
intro 29705
dne 29706
mp 353 3273 29707
mp 353 29708 29707
intro 29709
mp 2371 29698 29710
intro 29711
mp 2374 29622 29712
intro 29713
intro 29714
gen 29715
gen 29716
gen 29717
gen 29718
gen 29719
gen 29720
gen 29721
mp 2385 29615 29722
intro 29723
+ 923 17
+ 29725 1
= 29726 146
imp 29727 89
all 29728
imp 29729 89
= 2353 29725
imp 29731 89
all 29732
imp 29733 89
+ 292 123
s 29735
+ 29736 1
+ 1301 123
= 29737 29738
imp 29739 89
all 29740
imp 29741 89
+ 29738 1
= 29743 5
imp 29744 89
all 29745
imp 29746 89
= 29737 5
imp 29748 89
all 29749
imp 29750 89
imp 29747 29751
imp 29742 29752
+ 282 138
s 29754
+ 29755 1
= 29756 17
imp 29757 89
all 29758
imp 29759 89
= 29756 5
imp 29761 89
all 29762
imp 29763 89
imp 119 29764
imp 29760 29765
all 29766
+ 775 5
s 146
spec 136 29769 3273
spec 29767 29768 29770
spec 29753 25 29771
= 29769 29768
= 2352 1
imp 29774 29751
spec 121 29769 3273
spec 29775 29768 29776
= 1 29725
s 139
= 924 29779
spec 11 123 3273
spec 29780 5 29781
refl 29768
law 29783
subst 29778 29768 29769 29782 29784
mp 29773 29777 29785
mp 29734 29772 29786
= 1490 138
imp 29788 89
all 29789
imp 29790 89
= 29743 3320
imp 29792 89
all 29793
imp 29794 89
imp 132 29795
imp 29791 29796
= 1518 292
imp 29798 89
all 29799
imp 29800 89
+ 1517 17
+ 29802 1
= 29803 1221
imp 29804 89
all 29805
imp 29806 89
imp 119 29807
imp 29801 29808
all 29809
+ 15989 1
= 29811 123
imp 29812 89
all 29813
imp 29814 89
+ 15989 17
+ 29816 1
= 29817 146
imp 29818 89
all 29819
imp 29820 89
imp 119 29821
imp 29815 29822
all 29823
all 29824
spec 155 775 3273
spec 29825 17 29826
spec 29810 5 29827
spec 29797 1 29828
mp 2351 29829 3273
mp 119 29830 3273
mp 29730 29787 29831
intro 29832
intro 29833
gen 29834
gen 29835
gen 29836
gen 29837
mp 2363 29724 29838
intro 29839
+ 550 19941
* 29841 29841
+ 29842 550
+ 19839 29843
* 29844 29844
+ 29845 19839
+ 542 7698
* 29847 29847
+ 29848 542
+ 29846 29849
* 29850 29850
+ 29851 29846
+ 29852 9147
* 29853 29853
+ 29854 29852
s 29855
+ 29856 1
= 29857 938
imp 29858 89
all 29859
imp 29860 89
+ 943 29855
= 17 29862
imp 29863 89
all 29864
imp 29865 89
imp 29866 89
imp 29861 29867
imp 29868 89
imp 29869 960
imp 29870 89
imp 29871 89
imp 936 29872
imp 29873 89
imp 29874 89
imp 922 29875
imp 29876 89
imp 29877 89
all 29878
imp 29879 89
imp 29880 89
all 29881
imp 29882 89
imp 29883 89
all 29884
imp 29885 89
imp 29886 89
all 29887
imp 29888 89
* 549 280
+ 29890 550
* 541 280
+ 29892 542
+ 549 29893
* 29894 29894
+ 29895 549
+ 29891 29896
* 29897 29897
+ 29898 29891
+ 580 281
* 29900 29900
+ 29901 580
+ 541 29902
* 29903 29903
+ 29904 541
+ 29899 29905
* 29906 29906
+ 29907 29899
+ 29908 9390
* 29909 29909
+ 29910 29908
s 29911
+ 29912 1
= 29913 938
imp 29914 89
all 29915
imp 29916 89
+ 943 29911
= 17 29918
imp 29919 89
all 29920
imp 29921 89
imp 29922 89
imp 29917 29923
imp 29924 89
imp 29925 960
imp 29926 89
imp 29927 89
imp 936 29928
imp 29929 89
imp 29930 89
imp 922 29931
imp 29932 89
imp 29933 89
all 29934
imp 29935 89
imp 29936 89
all 29937
imp 29938 89
imp 29939 89
all 29940
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
spec 209 1 3273
mp 203 29946 3273
* 542 273
+ 29948 549
* 540 273
+ 29950 541
+ 542 29951
* 29952 29952
+ 29953 542
+ 29949 29954
* 29955 29955
+ 29956 29949
+ 551 280
* 29958 29958
+ 29959 551
+ 540 29960
* 29961 29961
+ 29962 540
+ 29957 29963
* 29964 29964
+ 29965 29957
+ 29966 9406
* 29967 29967
+ 29968 29966
s 29969
+ 29970 1
= 29971 938
imp 29972 89
all 29973
imp 29974 89
+ 943 29969
= 17 29976
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
imp 29975 29981
imp 29982 89
imp 29983 960
imp 29984 89
imp 29985 89
imp 936 29986
imp 29987 89
imp 29988 89
imp 922 29989
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
imp 30000 89
all 30001
imp 30002 89
+ 7869 7172
* 30004 30004
+ 30005 7869
= 30006 578
imp 30007 831
imp 30008 89
imp 30009 89
all 30010
imp 30011 89
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
imp 30018 89
all 30019
imp 30020 89
imp 30021 89
all 30022
imp 30023 89
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
all 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
all 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
imp 30039 89
all 30040
imp 30041 89
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
all 30046
imp 30047 89
imp 30048 89
all 30049
imp 30050 89
= 370 441
imp 30052 446
imp 30053 89
imp 30054 89
all 30055
imp 30056 89
imp 30057 89
all 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
all 30064
imp 30065 89
imp 30066 89
all 30067
imp 30068 89
imp 30069 89
all 30070
imp 30071 89
imp 30072 89
all 30073
imp 30074 89
= 1518 778
imp 30076 89
all 30077
imp 30078 89
+ 783 282
= 17 30080
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
imp 30079 30085
imp 30086 89
imp 30087 1766
imp 30088 89
imp 30089 89
imp 30075 30090
imp 30091 89
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30051 30099
imp 30100 89
imp 30101 89
all 30102
s 21713
+ 30104 1
= 30105 1520
imp 30106 89
all 30107
imp 30108 89
+ 1525 21713
= 17 30110
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 30109 30115
imp 30116 89
imp 30117 1542
imp 30118 89
imp 30119 89
imp 1754 30120
imp 30121 89
imp 30122 89
imp 1742 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
s 21775
+ 30132 1
= 30133 1520
imp 30134 89
all 30135
imp 30136 89
+ 1525 21775
= 17 30138
imp 30139 89
all 30140
imp 30141 89
imp 30142 89
imp 30137 30143
imp 30144 89
imp 30145 1542
imp 30146 89
imp 30147 89
imp 30087 30148
imp 30149 89
imp 30150 89
imp 30075 30151
imp 30152 89
imp 30153 89
all 30154
imp 30155 89
imp 30156 89
all 30157
imp 30158 89
+ 7990 1903
* 30160 30160
+ 30161 7990
= 30162 578
imp 30163 831
imp 30164 89
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
all 30169
imp 30170 89
imp 30171 89
all 30172
imp 30173 89
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
all 30178
imp 30179 89
imp 30180 89
all 30181
imp 30182 89
imp 30183 89
all 30184
imp 30185 89
imp 30186 89
all 30187
imp 30188 89
imp 30189 89
all 30190
imp 30191 89
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
all 30199
imp 30200 89
imp 30201 89
all 30202
imp 30203 89
imp 30204 89
all 30205
imp 30206 89
= 369 441
imp 30208 446
imp 30209 89
imp 30210 89
all 30211
imp 30212 89
imp 30213 89
all 30214
imp 30215 89
imp 30216 89
all 30217
imp 30218 89
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
all 30223
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
imp 30228 89
all 30229
imp 30230 89
= 29811 778
imp 30232 89
all 30233
imp 30234 89
+ 783 281
= 17 30236
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
imp 30235 30241
imp 30242 89
imp 30243 1766
imp 30244 89
imp 30245 89
imp 30231 30246
imp 30247 89
imp 30248 89
all 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
imp 30254 89
imp 30207 30255
imp 30256 89
imp 30257 89
all 30258
imp 30259 89
imp 30159 30260
s 21836
+ 30262 1
= 30263 1520
imp 30264 89
all 30265
imp 30266 89
+ 1525 21836
= 17 30268
imp 30269 89
all 30270
imp 30271 89
imp 30272 89
imp 30267 30273
imp 30274 89
imp 30275 1542
imp 30276 89
imp 30277 89
imp 936 30278
imp 30279 89
imp 30280 89
imp 922 30281
imp 30282 89
imp 30283 89
all 30284
imp 30285 89
imp 30286 89
all 30287
imp 30288 89
+ 8124 539
* 30290 30290
+ 30291 8124
= 30292 578
imp 30293 831
imp 30294 89
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
all 30299
imp 30300 89
imp 30301 89
all 30302
imp 30303 89
imp 30304 89
all 30305
imp 30306 89
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
all 30311
imp 30312 89
imp 30313 89
all 30314
imp 30315 89
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
all 30320
imp 30321 89
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
all 30326
imp 30327 89
imp 30328 89
all 30329
imp 30330 89
imp 30331 89
all 30332
imp 30333 89
imp 30334 89
all 30335
imp 30336 89
imp 30337 1778
imp 30338 89
imp 30339 89
all 30340
imp 30341 89
imp 30289 30342
all 30343
spec 1786 2791 3273
spec 30344 17 30345
spec 30261 1 30346
= 30133 938
imp 30348 89
all 30349
imp 30350 89
+ 943 21775
= 17 30352
imp 30353 89
all 30354
imp 30355 89
imp 30356 89
imp 30351 30357
imp 30358 89
imp 30359 960
imp 30360 89
imp 30361 89
imp 30087 30362
imp 30363 89
imp 30364 89
imp 30075 30365
imp 30366 89
imp 30367 89
all 30368
imp 30369 89
imp 30370 89
all 30371
imp 30372 89
subst 30373 5 204 3273 3273
mp 30131 30347 30374
* 541 272
+ 30376 542
* 530 272
+ 30378 540
+ 541 30379
* 30380 30380
+ 30381 541
+ 30377 30382
* 30383 30383
+ 30384 30377
+ 530 14690
* 30386 30386
+ 30387 530
+ 30385 30388
* 30389 30389
+ 30390 30385
+ 30391 10121
* 30392 30392
+ 30393 30391
s 30394
+ 30395 1
= 30396 938
imp 30397 89
all 30398
imp 30399 89
+ 943 30394
= 17 30401
imp 30402 89
all 30403
imp 30404 89
imp 30405 89
imp 30400 30406
imp 30407 89
imp 30408 960
imp 30409 89
imp 30410 89
imp 936 30411
imp 30412 89
imp 30413 89
imp 922 30414
imp 30415 89
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
all 30423
imp 30424 89
imp 30425 89
all 30426
imp 30427 89
+ 550 11865
* 30429 30429
+ 30430 550
+ 12002 30431
* 30432 30432
+ 30433 12002
* 6946 6946
+ 30435 479
+ 542 30436
* 30437 30437
+ 30438 542
+ 30434 30439
* 30440 30440
+ 30441 30434
+ 30442 9147
* 30443 30443
+ 30444 30442
= 17 30445
imp 30446 89
imp 518 30447
imp 30448 89
imp 30449 89
imp 9111 30450
imp 30451 89
imp 30452 89
all 30453
imp 30454 89
imp 30455 89
all 30456
+ 12704 542
+ 549 30458
* 30459 30459
+ 30460 549
+ 26920 30461
* 30462 30462
+ 30463 26920
+ 30464 25994
* 30465 30465
+ 30466 30464
+ 30467 9390
* 30468 30468
+ 30469 30467
= 17 30470
imp 30471 89
imp 518 30472
imp 30473 89
imp 30474 89
imp 18332 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30207 30483
+ 528 26109
* 30485 30485
+ 30486 528
+ 527 30487
* 30488 30488
+ 30489 527
+ 8124 30490
* 30491 30491
+ 30492 8124
= 30493 578
imp 30494 831
imp 30495 89
imp 30496 89
all 30497
imp 30498 89
imp 30499 89
all 30500
imp 30501 89
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
all 30506
imp 30507 89
imp 30508 89
all 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
all 30518
imp 30519 89
imp 30520 89
all 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
all 30533
imp 30534 89
imp 30535 89
all 30536
imp 30537 89
+ 12834 541
+ 542 30539
* 30540 30540
+ 30541 542
+ 11865 30542
* 30543 30543
+ 30544 11865
+ 540 21373
* 30546 30546
+ 30547 540
+ 30545 30548
* 30549 30549
+ 30550 30545
+ 123 271
* 30552 30552
+ 30553 123
+ 580 30554
* 30555 30555
+ 30556 580
+ 9357 30557
* 30558 30558
+ 30559 9357
+ 30551 30560
* 30561 30561
+ 30562 30551
= 17 30563
imp 30564 89
imp 518 30565
imp 30566 89
imp 30567 89
imp 12278 30568
imp 30569 89
imp 30570 89
all 30571
imp 30572 89
imp 30573 89
all 30574
imp 30575 89
imp 30538 30576
all 30577
+ 521 1805
* 30579 30579
+ 30580 521
+ 7500 30581
* 30582 30582
+ 30583 7500
+ 8253 30584
* 30585 30585
+ 30586 8253
= 30587 578
imp 30588 831
imp 30589 89
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
all 30594
imp 30595 89
imp 30596 89
all 30597
imp 30598 89
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
all 30603
imp 30604 89
imp 30605 89
all 30606
imp 30607 89
imp 30608 89
all 30609
imp 30610 89
imp 30611 89
all 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
all 30627
imp 30628 89
imp 30629 89
all 30630
imp 30631 89
+ 12956 540
+ 541 30633
* 30634 30634
+ 30635 541
+ 30458 30636
* 30637 30637
+ 30638 30458
* 7276 7276
+ 30640 550
+ 530 30641
* 30642 30642
+ 30643 530
+ 30639 30644
* 30645 30645
+ 30646 30639
+ 551 1992
* 30648 30648
+ 30649 551
+ 9420 30650
* 30651 30651
+ 30652 9420
+ 30647 30653
* 30654 30654
+ 30655 30647
= 17 30656
imp 30657 89
imp 518 30658
imp 30659 89
imp 30660 89
imp 12345 30661
imp 30662 89
imp 30663 89
all 30664
imp 30665 89
imp 30666 89
all 30667
imp 30668 89
imp 30632 30669
all 30670
all 30671
+ 7612 1808
* 30673 30673
+ 30674 7612
+ 18436 30675
* 30676 30676
+ 30677 18436
= 30678 578
imp 30679 831
imp 30680 89
imp 30681 89
all 30682
imp 30683 89
imp 30684 89
all 30685
imp 30686 89
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
all 30694
imp 30695 89
imp 30696 89
all 30697
imp 30698 89
imp 30699 89
all 30700
imp 30701 89
imp 30702 89
all 30703
imp 30704 89
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
all 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
all 30715
imp 30716 89
imp 30717 89
all 30718
imp 30719 89
imp 30720 89
all 30721
imp 30722 89
+ 24543 530
+ 540 30724
* 30725 30725
+ 30726 540
+ 30539 30727
* 30728 30728
+ 30729 30539
* 7385 7385
+ 30731 549
+ 529 30732
* 30733 30733
+ 30734 529
+ 30730 30735
* 30736 30736
+ 30737 30730
+ 292 9900
* 30739 30739
+ 30740 292
+ 550 1992
* 30742 30742
+ 30743 550
+ 30741 30744
* 30745 30745
+ 30746 30741
+ 30738 30747
* 30748 30748
+ 30749 30738
= 17 30750
imp 30751 89
imp 518 30752
imp 30753 89
imp 30754 89
imp 12471 30755
imp 30756 89
imp 30757 89
all 30758
imp 30759 89
imp 30760 89
all 30761
imp 30762 89
imp 30723 30763
all 30764
all 30765
all 30766
+ 7606 549
* 30768 30768
+ 30769 7606
+ 7734 30770
* 30771 30771
+ 30772 7734
+ 30773 1808
* 30774 30774
+ 30775 30773
+ 18532 30776
* 30777 30777
+ 30778 18532
= 30779 578
imp 30780 831
imp 30781 89
imp 30782 89
all 30783
imp 30784 89
imp 30785 89
all 30786
imp 30787 89
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
all 30801
imp 30802 89
imp 30803 89
all 30804
imp 30805 89
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
all 30813
imp 30814 89
imp 30815 89
all 30816
imp 30817 89
imp 30818 89
all 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
+ 24493 529
+ 530 30825
* 30826 30826
+ 30827 530
+ 30633 30828
* 30829 30829
+ 30830 30633
* 7489 7489
+ 30832 542
+ 528 30833
* 30834 30834
+ 30835 528
+ 30831 30836
* 30837 30837
+ 30838 30831
+ 282 550
* 30840 30840
+ 30841 282
+ 292 30842
* 30843 30843
+ 30844 292
+ 549 1992
* 30846 30846
+ 30847 549
+ 30845 30848
* 30849 30849
+ 30850 30845
+ 30839 30851
* 30852 30852
+ 30853 30839
= 17 30854
imp 30855 89
imp 518 30856
imp 30857 89
imp 30858 89
imp 12589 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30824 30867
all 30868
all 30869
all 30870
all 30871
+ 8598 8250
* 30873 30873
+ 30874 8598
+ 7860 1796
* 30876 30876
+ 30877 7860
+ 30878 1808
* 30879 30879
+ 30880 30878
+ 30875 30881
* 30882 30882
+ 30883 30875
= 30884 578
imp 30885 831
imp 30886 89
imp 30887 89
all 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
all 30894
imp 30895 89
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
all 30906
imp 30907 89
imp 30908 89
all 30909
imp 30910 89
imp 30911 89
all 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
imp 30920 89
all 30921
imp 30922 89
imp 30923 89
all 30924
imp 30925 89
imp 30926 89
all 30927
imp 30928 89
+ 529 24760
* 30930 30930
+ 30931 529
+ 30724 30932
* 30933 30933
+ 30934 30724
* 7601 7601
+ 30936 541
+ 521 30937
* 30938 30938
+ 30939 521
+ 30935 30940
* 30941 30941
+ 30942 30935
+ 542 1992
* 30944 30944
+ 30945 542
+ 1989 30946
* 30947 30947
+ 30948 1989
+ 30943 30949
* 30950 30950
+ 30951 30943
= 17 30952
imp 30953 89
imp 518 30954
imp 30955 89
imp 30956 89
imp 12709 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
all 30963
imp 30964 89
imp 30929 30965
all 30966
all 30967
all 30968
all 30969
all 30970
+ 18726 8365
* 30972 30972
+ 30973 18726
+ 30974 1906
* 30975 30975
+ 30976 30974
= 30977 578
imp 30978 831
imp 30979 89
imp 30980 89
all 30981
imp 30982 89
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
all 30987
imp 30988 89
imp 30989 89
all 30990
imp 30991 89
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
all 30996
imp 30997 89
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
all 31002
imp 31003 89
imp 31004 89
all 31005
imp 31006 89
imp 31007 89
all 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
+ 528 24829
* 31023 31023
+ 31024 528
+ 30825 31025
* 31026 31026
+ 31027 30825
* 7729 7729
+ 31029 540
+ 520 31030
* 31031 31031
+ 31032 520
+ 31028 31033
* 31034 31034
+ 31035 31028
+ 31036 1998
* 31037 31037
+ 31038 31036
= 17 31039
imp 31040 89
imp 518 31041
imp 31042 89
imp 31043 89
imp 12839 31044
imp 31045 89
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
imp 31022 31052
all 31053
all 31054
all 31055
all 31056
all 31057
all 31058
+ 8359 540
* 31060 31060
+ 31061 8359
+ 8478 31062
* 31063 31063
+ 31064 8478
+ 18821 31065
* 31066 31066
+ 31067 18821
+ 31068 1906
* 31069 31069
+ 31070 31068
= 31071 578
imp 31072 831
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
all 31087
imp 31088 89
imp 31089 89
all 31090
imp 31091 89
imp 31092 89
all 31093
imp 31094 89
imp 31095 89
all 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 31113 89
all 31114
imp 31115 89
= 1960 529
imp 31117 89
imp 1958 31118
imp 31119 89
+ 521 24763
* 31121 31121
+ 31122 521
+ 24760 31123
* 31124 31124
+ 31125 24760
+ 519 1977
* 31127 31127
+ 31128 519
+ 31126 31129
* 31130 31130
+ 31131 31126
+ 31132 1998
* 31133 31133
+ 31134 31132
= 17 31135
imp 31136 89
imp 518 31137
imp 31138 89
imp 31139 89
imp 31120 31140
imp 31141 89
imp 31142 89
all 31143
imp 31144 89
imp 31145 89
all 31146
imp 31147 89
imp 31116 31148
all 31149
all 31150
all 31151
all 31152
all 31153
all 31154
all 31155
+ 8817 8704
* 31157 31157
+ 31158 8817
+ 18910 31159
* 31160 31160
+ 31161 18910
+ 8592 1790
* 31163 31163
+ 31164 8592
+ 31162 31165
* 31166 31166
+ 31167 31162
+ 31168 1906
* 31169 31169
+ 31170 31168
= 31171 578
imp 31172 831
imp 31173 89
imp 31174 89
all 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
all 31184
imp 31185 89
imp 31186 89
all 31187
imp 31188 89
imp 31189 89
all 31190
imp 31191 89
imp 31192 89
all 31193
imp 31194 89
imp 31195 89
all 31196
imp 31197 89
imp 31198 89
all 31199
imp 31200 89
imp 31201 89
all 31202
imp 31203 89
imp 31204 89
all 31205
imp 31206 89
imp 31207 89
all 31208
imp 31209 89
imp 31210 89
all 31211
imp 31212 89
imp 31213 89
all 31214
imp 31215 89
+ 520 24832
* 31217 31217
+ 31218 520
+ 24829 31219
* 31220 31220
+ 31221 24829
+ 7494 1977
* 31223 31223
+ 31224 7494
+ 31222 31225
* 31226 31226
+ 31227 31222
+ 31228 1998
* 31229 31229
+ 31230 31228
= 17 31231
imp 31232 89
imp 518 31233
imp 31234 89
imp 31235 89
imp 1964 31236
imp 31237 89
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
imp 31216 31244
all 31245
all 31246
all 31247
all 31248
all 31249
all 31250
all 31251
all 31252
+ 18910 8817
* 31254 31254
+ 31255 18910
+ 19005 31256
* 31257 31257
+ 31258 19005
+ 31259 1793
* 31260 31260
+ 31261 31259
+ 31262 1906
* 31263 31263
+ 31264 31262
= 31265 578
imp 31266 831
imp 31267 89
imp 31268 89
all 31269
imp 31270 89
imp 31271 89
all 31272
imp 31273 89
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
all 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
imp 31283 89
all 31284
imp 31285 89
imp 31286 89
all 31287
imp 31288 89
imp 31289 89
all 31290
imp 31291 89
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
all 31296
imp 31297 89
imp 31298 89
all 31299
imp 31300 89
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
+ 24762 271
+ 519 24900
* 31312 31312
+ 31313 519
+ 31311 31314
* 31315 31315
+ 31316 31311
+ 7606 1977
* 31318 31318
+ 31319 7606
+ 31317 31320
* 31321 31321
+ 31322 31317
+ 31323 1998
* 31324 31324
+ 31325 31323
= 17 31326
imp 31327 89
imp 518 31328
imp 31329 89
imp 31330 89
imp 1964 31331
imp 31332 89
imp 31333 89
all 31334
imp 31335 89
imp 31336 89
all 31337
imp 31338 89
imp 31310 31339
all 31340
all 31341
all 31342
all 31343
all 31344
all 31345
all 31346
all 31347
all 31348
v n42
+ 19005 528
* 31351 31351
+ 31352 19005
+ 31350 31353
* 31354 31354
+ 31355 31350
+ 31356 1793
* 31357 31357
+ 31358 31356
+ 31359 1906
* 31360 31360
+ 31361 31359
= 31362 578
imp 31363 831
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
all 31369
imp 31370 89
imp 31371 89
all 31372
imp 31373 89
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
all 31381
imp 31382 89
imp 31383 89
all 31384
imp 31385 89
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
imp 31392 89
all 31393
imp 31394 89
imp 31395 89
all 31396
imp 31397 89
imp 31398 89
all 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
all 31405
imp 31406 89
+ 370 24969
* 31408 31408
+ 31409 370
+ 1966 31410
* 31411 31411
+ 31412 1966
+ 7734 1977
* 31414 31414
+ 31415 7734
+ 31413 31416
* 31417 31417
+ 31418 31413
+ 31419 1998
* 31420 31420
+ 31421 31419
= 17 31422
imp 31423 89
imp 518 31424
imp 31425 89
imp 31426 89
imp 1964 31427
imp 31428 89
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31407 31435
all 31436
all 31437
all 31438
all 31439
all 31440
all 31441
all 31442
all 31443
all 31444
all 31445
v n43
+ 31447 1897
* 31448 31448
+ 31449 31447
+ 31450 1793
* 31451 31451
+ 31452 31450
+ 31453 1906
* 31454 31454
+ 31455 31453
= 31456 578
imp 31457 831
imp 31458 89
imp 31459 89
all 31460
imp 31461 89
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
all 31466
imp 31467 89
imp 31468 89
all 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
all 31481
imp 31482 89
imp 31483 89
all 31484
imp 31485 89
imp 31486 89
all 31487
imp 31488 89
imp 31489 89
all 31490
imp 31491 89
imp 31492 89
all 31493
imp 31494 89
imp 31495 89
all 31496
imp 31497 89
imp 31498 89
all 31499
imp 31500 89
+ 25039 369
+ 370 31502
* 31503 31503
+ 31504 370
+ 1966 31505
* 31506 31506
+ 31507 1966
+ 7860 1977
* 31509 31509
+ 31510 7860
+ 31508 31511
* 31512 31512
+ 31513 31508
+ 31514 1998
* 31515 31515
+ 31516 31514
= 17 31517
imp 31518 89
imp 518 31519
imp 31520 89
imp 31521 89
imp 1964 31522
imp 31523 89
imp 31524 89
all 31525
imp 31526 89
imp 31527 89
all 31528
imp 31529 89
imp 31501 31530
all 31531
all 31532
all 31533
all 31534
all 31535
all 31536
all 31537
all 31538
all 31539
all 31540
all 31541
spec 2027 550 3273
spec 31542 551 31543
spec 31446 580 31544
spec 31349 479 31545
spec 31253 369 31546
spec 31156 370 31547
spec 31059 271 31548
spec 30971 272 31549
spec 30872 273 31550
spec 30767 280 31551
spec 30672 281 31552
spec 30578 282 31553
spec 30484 1 31554
mp 30051 31555 3273
* 540 271
+ 31557 541
* 529 271
+ 31559 530
+ 540 31560
* 31561 31561
+ 31562 540
+ 31558 31563
* 31564 31564
+ 31565 31558
+ 549 272
* 31567 31567
+ 31568 549
+ 529 31569
* 31570 31570
+ 31571 529
+ 31566 31572
* 31573 31573
+ 31574 31566
+ 31575 10274
* 31576 31576
+ 31577 31575
s 31578
+ 31579 1
= 31580 938
imp 31581 89
all 31582
imp 31583 89
+ 943 31578
= 17 31585
imp 31586 89
all 31587
imp 31588 89
imp 31589 89
imp 31584 31590
imp 31591 89
imp 31592 960
imp 31593 89
imp 31594 89
imp 936 31595
imp 31596 89
imp 31597 89
imp 922 31598
imp 31599 89
imp 31600 89
all 31601
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
imp 31609 89
all 31610
imp 31611 89
* 530 370
+ 31613 540
* 528 370
+ 31615 529
+ 530 31616
* 31617 31617
+ 31618 530
+ 31614 31619
* 31620 31620
+ 31621 31614
+ 528 4697
* 31623 31623
+ 31624 528
+ 31622 31625
* 31626 31626
+ 31627 31622
+ 31628 9656
* 31629 31629
+ 31630 31628
s 31631
+ 31632 1
= 31633 938
imp 31634 89
all 31635
imp 31636 89
+ 943 31631
= 17 31638
imp 31639 89
all 31640
imp 31641 89
imp 31642 89
imp 31637 31643
imp 31644 89
imp 31645 960
imp 31646 89
imp 31647 89
imp 936 31648
imp 31649 89
imp 31650 89
imp 922 31651
imp 31652 89
imp 31653 89
all 31654
imp 31655 89
imp 31656 89
all 31657
imp 31658 89
imp 31659 89
all 31660
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
= 580 441
imp 31666 446
imp 31667 89
imp 31668 89
all 31669
imp 31670 89
imp 31671 89
all 31672
imp 31673 89
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
all 31678
imp 31679 89
imp 31680 89
all 31681
imp 31682 89
imp 31683 89
all 31684
imp 31685 89
imp 31686 89
all 31687
imp 31688 89
+ 16824 1
= 31690 778
imp 31691 89
all 31692
imp 31693 89
+ 783 273
= 17 31695
imp 31696 89
all 31697
imp 31698 89
imp 31699 89
imp 31694 31700
imp 31701 89
imp 31702 31595
imp 31703 89
imp 31704 89
imp 31689 31705
imp 31706 89
imp 31707 89
all 31708
imp 31709 89
imp 31710 89
all 31711
imp 31712 89
imp 31713 89
all 31714
imp 31715 89
spec 31663 292 3273
= 479 441
imp 31718 446
imp 31719 89
imp 31720 89
all 31721
imp 31722 89
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
imp 31729 89
all 31730
imp 31731 89
imp 31732 89
all 31733
imp 31734 89
imp 31735 89
all 31736
imp 31737 89
imp 31738 89
all 31739
imp 31740 89
= 17869 778
imp 31742 89
all 31743
imp 31744 89
+ 783 280
= 17 31746
imp 31747 89
all 31748
imp 31749 89
imp 31750 89
imp 31745 31751
imp 31752 89
= 30396 22888
imp 31754 89
all 31755
imp 31756 89
+ 22893 30394
= 17 31758
imp 31759 89
all 31760
imp 31761 89
imp 31762 89
imp 31757 31763
imp 31764 89
imp 31765 22910
imp 31766 89
imp 31767 89
imp 31753 31768
imp 31769 89
imp 31770 89
imp 31741 31771
imp 31772 89
imp 31773 89
all 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
spec 31714 123 3273
= 776 23031
imp 31781 89
all 31782
imp 31783 89
+ 23036 123
= 17 31785
imp 31786 89
all 31787
imp 31788 89
imp 31789 89
imp 31784 31790
imp 31791 89
imp 31792 23053
imp 31793 89
imp 31794 89
imp 31702 31795
imp 31796 89
imp 31797 89
imp 31689 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
all 31804
imp 31805 89
+ 549 12032
* 31807 31807
+ 31808 549
+ 9699 31809
* 31810 31810
+ 31811 9699
+ 580 5
* 31813 31813
+ 31814 580
+ 541 31815
* 31816 31816
+ 31817 541
+ 31812 31818
* 31819 31819
+ 31820 31812
+ 31821 9390
* 31822 31822
+ 31823 31821
= 31824 1
+ 29846 30439
* 31826 31826
+ 31827 29846
+ 31828 9147
* 31829 31829
+ 31830 31828
+ 29899 31818
* 31832 31832
+ 31833 29899
+ 31834 9390
* 31835 31835
+ 31836 31834
+ 29899 25994
* 31838 31838
+ 31839 29899
+ 31840 9390
* 31841 31841
+ 31842 31840
= 31837 31843
subst 3926 282 1 3273 3928
refl 31831
law 31846
subst 31844 1 282 31845 31847
+ 549 14402
* 31849 31849
+ 31850 549
+ 14410 31851
* 31852 31852
+ 31853 14410
+ 31854 31818
* 31855 31855
+ 31856 31854
+ 31857 9390
* 31858 31858
+ 31859 31857
= 31824 31860
subst 3839 281 5 3273 3841
refl 30445
law 31863
subst 31861 5 281 31862 31864
subst 31825 31831 29855 31848 31865
subst 21474 30445 29855 31866 3273
intro 31867
mp 308 3273 3273
intro 31869
intro 31870
mp 310 3273 31871
intro 31872
dne 31873
mp 308 31868 31874
intro 31875
mp 307 3273 3273
intro 31877
intro 31878
mp 310 3273 31879
intro 31880
dne 31881
mp 307 31876 31882
intro 31883
= 29811 580
imp 31885 89
all 31886
imp 31887 89
+ 19783 282
= 31889 580
imp 31890 89
imp 31888 31891
imp 31892 89
= 17869 551
imp 31894 89
all 31895
imp 31896 89
+ 28097 281
= 31898 551
imp 31899 89
imp 31897 31900
imp 31901 89
imp 306 21671
imp 31903 89
imp 12219 31904
imp 31902 31905
= 31690 550
imp 31907 89
all 31908
imp 31909 89
* 551 273
+ 31911 280
= 31912 550
imp 31913 89
imp 31910 31914
imp 31915 89
imp 12278 21734
imp 31916 31917
all 31918
= 776 549
imp 31920 89
all 31921
imp 31922 89
* 550 272
+ 31924 17
= 31925 549
imp 31926 89
imp 31923 31927
imp 31928 89
imp 9545 263
imp 31930 89
imp 12345 31931
imp 31929 31932
all 31933
all 31934
= 776 542
imp 31936 89
all 31937
imp 31938 89
+ 27051 17
= 31940 542
imp 31941 89
imp 31939 31942
imp 31943 89
imp 12471 265
imp 31944 31945
all 31946
all 31947
all 31948
= 2034 541
imp 31950 89
imp 2032 31951
imp 31952 89
= 2044 541
imp 31954 89
imp 2042 31955
imp 31956 89
imp 31957 265
imp 31953 31958
all 31959
all 31960
all 31961
all 31962
spec 2055 580 3273
spec 31963 479 31964
spec 31949 281 31965
spec 31935 282 31966
spec 31919 5 31967
spec 31906 1 31968
mp 31893 31969 3273
mp 9111 31970 3273
mp 311 31884 31971
subst 31806 17 29855 31972 3273
mp 31779 31780 31973
intro 31974
mp 31716 31717 31975
intro 31976
intro 31977
mp 30446 3273 3273
intro 31979
intro 31980
mp 30448 3273 31981
intro 31982
dne 31983
mp 30446 31978 31984
intro 31985
mp 30448 3273 16029
intro 31987
dne 31988
mp 518 31986 31989
intro 31990
mp 30449 3273 3273
intro 31992
intro 31993
mp 30451 3273 31994
intro 31995
dne 31996
mp 30449 31991 31997
intro 31998
mp 9111 3273 3273
intro 32000
intro 32001
mp 30451 3273 32002
intro 32003
dne 32004
mp 9111 31999 32005
intro 32006
mp 30452 32007 3273
mp 31665 3273 32008
intro 32009
gen 32010
mp 30454 3273 32011
intro 32012
dne 32013
mp 31612 3273 32014
intro 32015
gen 32016
mp 30457 31556 32017
intro 32018
dne 32019
intro 32020
mp 30098 3273 3273
intro 32022
intro 32023
mp 30100 3273 32024
intro 32025
dne 32026
mp 30098 32021 32027
intro 32028
mp 30051 3273 3273
intro 32030
intro 32031
mp 30100 3273 32032
intro 32033
dne 32034
mp 30051 32029 32035
intro 32036
mp 30101 32037 3273
mp 30428 3273 32038
intro 32039
gen 32040
mp 30103 30375 32041
intro 32042
dne 32043
mp 30003 3273 32044
intro 32045
gen 32046
mp 207 29947 32047
intro 32048
dne 32049
mp 29945 3273 32050
intro 32051
* 271 204
+ 32053 0
= 32054 370
imp 32055 89
imp 11137 32056
imp 32057 89
+ 15573 580
+ 32059 479
* 32060 32060
+ 32061 32059
+ 551 32062
* 32063 32063
+ 32064 551
+ 26985 369
+ 32066 19787
* 32067 32067
+ 32068 32066
+ 32065 32069
* 32070 32070
+ 32071 32065
= 2788 32072
imp 32073 89
imp 32058 32074
imp 32075 89
imp 32076 89
all 32077
= 2952 441
imp 32079 446
imp 32080 89
imp 32081 89
all 32082
imp 32083 89
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
imp 32096 89
all 32097
imp 32098 89
imp 32099 89
all 32100
imp 32101 89
+ 369 281
* 32103 32103
+ 32104 369
+ 479 32105
* 32106 32106
+ 32107 479
+ 1808 32108
* 32109 32109
+ 32110 1808
+ 1802 32111
* 32112 32112
+ 32113 1802
= 32114 441
imp 32115 446
imp 32116 89
imp 32117 89
all 32118
imp 32119 89
imp 32120 89
all 32121
imp 32122 89
imp 32123 89
all 32124
imp 32125 89
imp 32126 89
all 32127
imp 32128 89
imp 32129 89
all 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
imp 32135 89
all 32136
imp 32137 89
* 370 204
+ 32139 0
= 32140 369
imp 32141 89
imp 2920 32142
imp 32143 89
* 20241 20241
+ 32145 281
+ 280 32146
* 32147 32147
+ 32148 280
+ 279 32149
* 32150 32150
+ 32151 279
+ 20961 551
+ 32153 580
* 32154 32154
+ 32155 32153
+ 550 32156
* 32157 32157
+ 32158 550
+ 14369 479
+ 370 370
* 32161 32161
+ 32162 370
+ 32160 32163
* 32164 32164
+ 32165 32160
+ 32159 32166
* 32167 32167
+ 32168 32159
= 32152 32169
imp 32170 89
imp 32144 32171
imp 32172 89
imp 32173 89
all 32174
imp 32175 89
imp 32138 32176
+ 580 2074
* 32178 32178
+ 32179 580
+ 557 32180
* 32181 32181
+ 32182 557
+ 7059 32183
* 32184 32184
+ 32185 7059
= 32186 441
imp 32187 446
imp 32188 89
imp 32189 89
all 32190
imp 32191 89
imp 32192 89
all 32193
imp 32194 89
imp 32195 89
all 32196
imp 32197 89
imp 32198 89
all 32199
imp 32200 89
imp 32201 89
all 32202
imp 32203 89
imp 32204 89
all 32205
imp 32206 89
imp 32207 89
all 32208
imp 32209 89
* 369 204
+ 32211 0
= 32212 479
imp 32213 89
imp 483 32214
imp 32215 89
+ 273 239
* 32217 32217
+ 32218 273
+ 2071 32219
* 32220 32220
+ 32221 2071
+ 14410 551
* 32223 32223
+ 32224 14410
+ 549 32225
* 32226 32226
+ 32227 549
+ 32059 19611
* 32229 32229
+ 32230 32059
+ 32228 32231
* 32232 32232
+ 32233 32228
= 32222 32234
imp 32235 89
imp 32216 32236
imp 32237 89
imp 32238 89
all 32239
imp 32240 89
imp 32210 32241
all 32242
+ 2946 2077
* 32244 32244
+ 32245 2946
+ 7172 32246
* 32247 32247
+ 32248 7172
= 32249 441
imp 32250 446
imp 32251 89
imp 32252 89
all 32253
imp 32254 89
imp 32255 89
all 32256
imp 32257 89
imp 32258 89
all 32259
imp 32260 89
imp 32261 89
all 32262
imp 32263 89
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
imp 32270 89
all 32271
imp 32272 89
* 479 204
+ 32274 0
= 32275 580
imp 32276 89
imp 2916 32277
imp 32278 89
+ 376 416
* 32280 32280
+ 32281 376
+ 14439 550
* 32283 32283
+ 32284 14439
+ 542 32285
* 32286 32286
+ 32287 542
+ 479 479
* 32289 32289
+ 32290 479
+ 32153 32291
* 32292 32292
+ 32293 32153
+ 32288 32294
* 32295 32295
+ 32296 32288
= 32282 32297
imp 32298 89
imp 32279 32299
imp 32300 89
imp 32301 89
all 32302
imp 32303 89
imp 32273 32304
all 32305
all 32306
+ 542 272
* 32308 32308
+ 32309 542
+ 541 32310
* 32311 32311
+ 32312 541
+ 32313 2077
* 32314 32314
+ 32315 32313
+ 1903 32316
* 32317 32317
+ 32318 1903
= 32319 441
imp 32320 446
imp 32321 89
imp 32322 89
all 32323
imp 32324 89
imp 32325 89
all 32326
imp 32327 89
imp 32328 89
all 32329
imp 32330 89
imp 32331 89
all 32332
imp 32333 89
imp 32334 89
all 32335
imp 32336 89
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
all 32341
imp 32342 89
+ 369 138
* 32344 32344
+ 32345 369
+ 479 32346
* 32347 32347
+ 32348 479
+ 32349 416
* 32350 32350
+ 32351 32349
= 32352 14419
imp 32353 89
imp 14399 32354
imp 32355 89
imp 32356 89
all 32357
imp 32358 89
imp 32343 32359
all 32360
all 32361
all 32362
+ 540 2068
* 32364 32364
+ 32365 540
+ 32366 2077
* 32367 32367
+ 32368 32366
+ 539 32369
* 32370 32370
+ 32371 539
= 32372 441
imp 32373 446
imp 32374 89
imp 32375 89
all 32376
imp 32377 89
imp 32378 89
all 32379
imp 32380 89
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
all 32391
imp 32392 89
imp 32393 89
all 32394
imp 32395 89
+ 580 410
* 32397 32397
+ 32398 580
+ 32399 416
* 32400 32400
+ 32401 32399
= 32402 14448
imp 32403 89
imp 14429 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 32396 32409
all 32410
all 32411
all 32412
all 32413
+ 7503 2080
* 32415 32415
+ 32416 7503
= 32417 441
imp 32418 446
imp 32419 89
imp 32420 89
all 32421
imp 32422 89
imp 32423 89
all 32424
imp 32425 89
imp 32426 89
all 32427
imp 32428 89
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
all 32436
imp 32437 89
imp 32438 89
all 32439
imp 32440 89
= 419 14528
imp 32442 89
imp 14457 32443
imp 32444 89
imp 32445 89
all 32446
imp 32447 89
imp 32441 32448
all 32449
all 32450
all 32451
all 32452
all 32453
+ 521 369
* 32455 32455
+ 32456 521
+ 520 32457
* 32458 32458
+ 32459 520
+ 7612 32460
* 32461 32461
+ 32462 7612
+ 32463 2080
* 32464 32464
+ 32465 32463
= 32466 441
imp 32467 446
imp 32468 89
imp 32469 89
all 32470
imp 32471 89
imp 32472 89
all 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
imp 32478 89
all 32479
imp 32480 89
imp 32481 89
all 32482
imp 32483 89
imp 32484 89
all 32485
imp 32486 89
imp 32487 89
all 32488
imp 32489 89
= 2113 542
imp 32491 89
imp 2111 32492
imp 32493 89
+ 14431 2130
* 32495 32495
+ 32496 14431
+ 14595 32497
* 32498 32498
+ 32499 14595
= 419 32500
imp 32501 89
imp 32494 32502
imp 32503 89
imp 32504 89
all 32505
imp 32506 89
imp 32490 32507
all 32508
all 32509
all 32510
all 32511
all 32512
all 32513
+ 519 2059
* 32515 32515
+ 32516 519
+ 7740 32517
* 32518 32518
+ 32519 7740
+ 32520 2080
* 32521 32521
+ 32522 32520
= 32523 441
imp 32524 446
imp 32525 89
imp 32526 89
all 32527
imp 32528 89
imp 32529 89
all 32530
imp 32531 89
imp 32532 89
all 32533
imp 32534 89
imp 32535 89
all 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
imp 32541 89
all 32542
imp 32543 89
imp 32544 89
all 32545
imp 32546 89
+ 14513 2130
* 32548 32548
+ 32549 14513
+ 14666 32550
* 32551 32551
+ 32552 14666
= 419 32553
imp 32554 89
imp 2117 32555
imp 32556 89
imp 32557 89
all 32558
imp 32559 89
imp 32547 32560
all 32561
all 32562
all 32563
all 32564
all 32565
all 32566
all 32567
+ 7866 2062
* 32569 32569
+ 32570 7866
+ 32571 2080
* 32572 32572
+ 32573 32571
= 32574 441
imp 32575 446
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
imp 32586 89
all 32587
imp 32588 89
imp 32589 89
all 32590
imp 32591 89
imp 32592 89
all 32593
imp 32594 89
imp 32595 89
all 32596
imp 32597 89
+ 14588 273
+ 32599 2130
* 32600 32600
+ 32601 32599
+ 14750 32602
* 32603 32603
+ 32604 14750
= 419 32605
imp 32606 89
imp 2117 32607
imp 32608 89
imp 32609 89
all 32610
imp 32611 89
imp 32598 32612
all 32613
all 32614
all 32615
all 32616
all 32617
all 32618
all 32619
all 32620
+ 7860 551
* 32622 32622
+ 32623 7860
+ 7981 32624
* 32625 32625
+ 32626 7981
+ 32627 2062
* 32628 32628
+ 32629 32627
+ 32630 2080
* 32631 32631
+ 32632 32630
= 32633 441
imp 32634 446
imp 32635 89
imp 32636 89
all 32637
imp 32638 89
imp 32639 89
all 32640
imp 32641 89
imp 32642 89
all 32643
imp 32644 89
imp 32645 89
all 32646
imp 32647 89
imp 32648 89
all 32649
imp 32650 89
imp 32651 89
all 32652
imp 32653 89
imp 32654 89
all 32655
imp 32656 89
+ 14823 272
* 32658 32658
+ 32659 14823
+ 520 32660
* 32661 32661
+ 32662 520
+ 32663 2133
* 32664 32664
+ 32665 32663
= 419 32666
imp 32667 89
imp 2117 32668
imp 32669 89
imp 32670 89
all 32671
imp 32672 89
imp 32657 32673
all 32674
all 32675
all 32676
all 32677
all 32678
all 32679
all 32680
all 32681
all 32682
+ 8115 554
* 32684 32684
+ 32685 8115
+ 32686 2062
* 32687 32687
+ 32688 32686
+ 32689 2080
* 32690 32690
+ 32691 32689
= 32692 441
imp 32693 446
imp 32694 89
imp 32695 89
all 32696
imp 32697 89
imp 32698 89
all 32699
imp 32700 89
imp 32701 89
all 32702
imp 32703 89
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 32710 89
all 32711
imp 32712 89
imp 32713 89
all 32714
imp 32715 89
+ 14890 271
+ 32717 272
* 32718 32718
+ 32719 32717
+ 519 32720
* 32721 32721
+ 32722 519
+ 32723 2133
* 32724 32724
+ 32725 32723
= 419 32726
imp 32727 89
imp 2117 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
imp 32716 32733
all 32734
all 32735
all 32736
all 32737
all 32738
all 32739
all 32740
all 32741
all 32742
all 32743
spec 2155 580 3273
spec 32744 479 32745
spec 32683 369 32746
spec 32621 370 32747
spec 32568 271 32748
spec 32514 272 32749
spec 32454 273 32750
spec 32414 280 32751
spec 32363 281 32752
spec 32307 282 32753
spec 32243 292 32754
spec 32177 138 32755
= 1 2791
= 2227 778
imp 32758 89
all 32759
imp 32760 89
+ 783 2083
= 17 32762
imp 32763 89
all 32764
imp 32765 89
imp 32766 89
imp 32761 32767
imp 32768 89
imp 32769 882
imp 32770 89
imp 32771 89
imp 936 32772
imp 32773 89
imp 32774 89
imp 922 32775
imp 32776 89
imp 32777 89
all 32778
imp 32779 89
imp 32780 89
all 32781
imp 32782 89
= 30105 778
imp 32784 89
all 32785
imp 32786 89
+ 783 21713
= 17 32788
imp 32789 89
all 32790
imp 32791 89
imp 32792 89
imp 32787 32793
imp 32794 89
imp 32795 882
imp 32796 89
imp 32797 89
imp 791 32798
imp 32799 89
imp 32800 89
imp 774 32801
imp 32802 89
imp 32803 89
all 32804
imp 32805 89
imp 32806 89
all 32807
imp 32808 89
= 2791 1
imp 32809 32810
spec 2172 21513 3273
spec 32811 5 32812
= 30105 938
imp 32814 89
all 32815
imp 32816 89
+ 943 21713
= 17 32818
imp 32819 89
all 32820
imp 32821 89
imp 32822 89
imp 32817 32823
imp 32824 89
imp 32825 960
imp 32826 89
imp 32827 89
imp 1754 32828
imp 32829 89
imp 32830 89
imp 1742 32831
imp 32832 89
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
subst 32839 1 0 3273 3273
mp 32783 32813 32840
refl 21513
law 32842
subst 32757 21513 5 32841 32843
intro 3273
mp 959 3273 3273
intro 32846
intro 32847
mp 2240 3273 32848
intro 32849
dne 32850
mp 959 32845 32851
intro 32852
mp 2239 3273 3273
intro 32854
intro 32855
mp 2240 3273 32856
intro 32857
dne 32858
mp 2239 32853 32859
intro 32860
mp 2241 3273 3273
intro 32862
intro 32863
mp 2243 3273 32864
intro 32865
dne 32866
mp 2241 32861 32867
intro 32868
mp 2243 3273 22787
intro 32870
dne 32871
mp 936 32869 32872
intro 32873
mp 2244 3273 3273
intro 32875
intro 32876
mp 2246 3273 32877
intro 32878
dne 32879
mp 2244 32874 32880
intro 32881
mp 922 3273 3273
intro 32883
intro 32884
mp 2246 3273 32885
intro 32886
dne 32887
mp 922 32882 32888
intro 32889
mp 2247 32890 3273
mp 922 3273 32891
intro 32892
gen 32893
mp 2249 3273 32894
intro 32895
dne 32896
mp 774 3273 32897
intro 32898
gen 32899
mp 2252 3273 32900
intro 32901
dne 32902
subst 750 5 21513 32844 32903
mp 32102 32756 32904
= 138 204
imp 19215 89
imp 32906 32907
imp 32908 89
subst 518 123 0 3273 3273
mp 9043 9044 32910
intro 32911
dne 32912
intro 32913
mp 19215 3273 3273
intro 32915
intro 32916
mp 32908 3273 32917
intro 32918
dne 32919
mp 19215 32914 32920
intro 32921
mp 32906 3273 3273
intro 32923
intro 32924
mp 32908 3273 32925
intro 32926
dne 32927
mp 32906 32922 32928
intro 32929
= 924 370
imp 32931 89
all 32932
imp 32933 89
* 271 138
+ 32935 123
= 32936 370
imp 32937 89
imp 32934 32938
imp 32939 89
= 1490 369
imp 32941 89
all 32942
imp 32943 89
* 370 292
+ 32945 138
= 32946 369
imp 32947 89
imp 32944 32948
imp 32949 89
* 370 6
+ 32951 1
= 32952 369
imp 32953 89
imp 18059 32954
imp 32955 89
= 292 6
imp 32957 21531
imp 32958 89
imp 32956 32959
imp 32950 32960
= 1518 479
imp 32962 89
all 32963
imp 32964 89
+ 28158 292
= 32966 479
imp 32967 89
imp 32965 32968
imp 32969 89
imp 18165 21586
imp 32970 32971
all 32972
= 776 580
imp 32974 89
all 32975
imp 32976 89
+ 19783 17
= 32978 580
imp 32979 89
imp 32977 32980
imp 32981 89
imp 307 263
imp 32983 89
imp 9111 32984
imp 32982 32985
all 32986
all 32987
= 776 551
imp 32989 89
all 32990
imp 32991 89
+ 27029 17
= 32993 551
imp 32994 89
imp 32992 32995
imp 32996 89
imp 18332 265
imp 32997 32998
all 32999
all 33000
all 33001
= 2034 550
imp 33003 89
imp 2032 33004
imp 33005 89
= 2044 550
imp 33007 89
imp 2042 33008
imp 33009 89
imp 33010 265
imp 33006 33011
all 33012
all 33013
all 33014
all 33015
spec 2055 370 3273
spec 33016 271 33017
spec 33002 138 33018
spec 32988 123 33019
spec 32973 204 33020
spec 32961 0 33021
mp 32940 33022 3273
mp 32058 33023 3273
mp 32909 32930 33024
intro 33025
mp 32073 3273 3273
intro 33027
intro 33028
mp 32075 3273 33029
intro 33030
dne 33031
mp 32073 33026 33032
intro 33033
mp 32058 3273 3273
intro 33035
intro 33036
mp 32075 3273 33037
intro 33038
dne 33039
mp 32058 33034 33040
intro 33041
mp 32076 33042 3273
mp 30003 3273 33043
intro 33044
gen 33045
mp 32078 32905 33046
intro 33047
dne 33048
mp 29945 3273 33049
intro 33050
mp 203 32052 33051
intro 33052
dne 33053
mp 29945 3273 33054
intro 33055
gen 33056
mp 2255 3273 33057
intro 33058
dne 33059
mp 29889 3273 33060
intro 33061
gen 33062
mp 2258 3273 33063
intro 33064
dne 33065
intro 33066
intro 33067
intro 33068
gen 33069
gen 33070
gen 33071
gen 33072
gen 33073
gen 33074
gen 33075
gen 33076
gen 33077
gen 33078
gen 33079
gen 33080
gen 33081
gen 33082
mp 2347 29840 33083
intro 33084
+ 621 271
* 33086 33086
+ 33087 621
+ 369 33088
* 33089 33089
+ 33090 369
+ 619 398
* 33092 33092
+ 33093 619
+ 33091 33094
* 33095 33095
+ 33096 33091
= 575 33097
+ 26888 370
* 33099 33099
+ 33100 26888
+ 479 33101
* 33102 33102
+ 33103 479
+ 273 273
* 33105 33105
+ 33106 273
+ 26885 33107
* 33108 33108
+ 33109 26885
+ 33104 33110
* 33111 33111
+ 33112 33104
= 9174 33113
+ 27029 479
+ 33115 369
* 33116 33116
+ 33117 33115
+ 580 33118
* 33119 33119
+ 33120 580
* 369 123
+ 33122 370
+ 33123 19728
* 33124 33124
+ 33125 33123
+ 33121 33126
* 33127 33127
+ 33128 33121
= 14422 33129
+ 7743 7059
* 33131 33131
+ 33132 7743
= 33133 578
imp 33134 831
imp 33135 89
imp 33136 89
all 33137
imp 33138 89
imp 33139 89
all 33140
imp 33141 89
imp 33142 89
all 33143
imp 33144 89
imp 33145 89
all 33146
imp 33147 89
imp 33148 89
all 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 33157 89
all 33158
imp 33159 89
imp 33160 89
all 33161
imp 33162 89
imp 33163 89
all 33164
imp 33165 89
imp 33166 89
all 33167
imp 33168 89
imp 33169 89
all 33170
imp 33171 89
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
all 33176
imp 33177 89
imp 33178 30099
imp 33179 89
imp 33180 89
all 33181
= 2227 1520
imp 33183 89
all 33184
imp 33185 89
+ 1525 2083
= 17 33187
imp 33188 89
all 33189
imp 33190 89
imp 33191 89
imp 33186 33192
imp 33193 89
imp 33194 1542
imp 33195 89
imp 33196 89
imp 1754 33197
imp 33198 89
imp 33199 89
imp 1742 33200
imp 33201 89
imp 33202 89
all 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
imp 30087 30120
imp 33209 89
imp 33210 89
imp 30075 33211
imp 33212 89
imp 33213 89
all 33214
imp 33215 89
imp 33216 89
all 33217
imp 33218 89
imp 30051 30255
imp 33220 89
imp 33221 89
all 33222
imp 33223 89
imp 33219 33224
imp 936 30148
imp 33226 89
imp 33227 89
imp 922 33228
imp 33229 89
imp 33230 89
all 33231
imp 33232 89
imp 33233 89
all 33234
imp 33235 89
imp 30207 1778
imp 33237 89
imp 33238 89
all 33239
imp 33240 89
imp 33236 33241
all 33242
spec 1786 21513 3273
spec 33243 17 33244
spec 33225 1 33245
imp 30087 32828
imp 33247 89
imp 33248 89
imp 30075 33249
imp 33250 89
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
subst 33257 5 204 3273 3273
mp 33208 33246 33258
* 551 138
+ 33260 580
+ 33261 479
* 33262 33262
+ 33263 33261
+ 551 33264
* 33265 33265
+ 33266 551
* 479 138
+ 33268 369
+ 33269 19787
* 33270 33270
+ 33271 33269
+ 33267 33272
* 33273 33273
+ 33274 33267
= 2788 33275
+ 551 26920
* 33277 33277
+ 33278 551
+ 26901 33279
* 33280 33280
+ 33281 26901
* 2930 2930
+ 33283 369
+ 549 33284
* 33285 33285
+ 33286 549
+ 33282 33287
* 33288 33288
+ 33289 33282
+ 33290 2293
* 33291 33291
+ 33292 33290
= 17 33293
imp 33294 89
imp 518 33295
imp 33296 89
imp 33297 89
imp 18165 33298
imp 33299 89
imp 33300 89
all 33301
imp 33302 89
imp 33303 89
all 33304
imp 30457 89
imp 30051 33306
+ 530 580
* 33308 33308
+ 33309 530
+ 529 33310
* 33311 33311
+ 33312 529
+ 1900 33313
* 33314 33314
+ 33315 1900
+ 7990 33316
* 33317 33317
+ 33318 7990
= 33319 578
imp 33320 831
imp 33321 89
imp 33322 89
all 33323
imp 33324 89
imp 33325 89
all 33326
imp 33327 89
imp 33328 89
all 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
imp 33334 89
all 33335
imp 33336 89
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 33346 89
all 33347
imp 33348 89
imp 33349 89
all 33350
imp 33351 89
imp 33352 89
all 33353
imp 33354 89
imp 33355 89
all 33356
imp 33357 89
imp 33358 89
all 33359
imp 33360 89
imp 33361 89
all 33362
imp 33363 89
+ 123 272
* 33365 33365
+ 33366 123
+ 479 33367
* 33368 33368
+ 33369 479
+ 9343 33370
* 33371 33371
+ 33372 9343
+ 30467 33373
* 33374 33374
+ 33375 30467
= 17 33376
imp 33377 89
imp 518 33378
imp 33379 89
imp 33380 89
imp 18332 33381
imp 33382 89
imp 33383 89
all 33384
imp 33385 89
imp 33386 89
all 33387
imp 33388 89
imp 33364 33389
all 33390
+ 528 1805
* 33392 33392
+ 33393 528
+ 527 33394
* 33395 33395
+ 33396 527
+ 8124 33397
* 33398 33398
+ 33399 8124
= 33400 578
imp 33401 831
imp 33402 89
imp 33403 89
all 33404
imp 33405 89
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
all 33410
imp 33411 89
imp 33412 89
all 33413
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 33421 89
all 33422
imp 33423 89
imp 33424 89
all 33425
imp 33426 89
imp 33427 89
all 33428
imp 33429 89
imp 33430 89
all 33431
imp 33432 89
imp 33433 89
all 33434
imp 33435 89
imp 33436 89
all 33437
imp 33438 89
imp 33439 89
all 33440
imp 33441 89
imp 33442 89
all 33443
imp 33444 89
+ 580 1992
* 33446 33446
+ 33447 580
+ 9357 33448
* 33449 33449
+ 33450 9357
+ 30551 33451
* 33452 33452
+ 33453 30551
= 17 33454
imp 33455 89
imp 518 33456
imp 33457 89
imp 33458 89
imp 12278 33459
imp 33460 89
imp 33461 89
all 33462
imp 33463 89
imp 33464 89
all 33465
imp 33466 89
imp 33445 33467
all 33468
all 33469
+ 7500 1808
* 33471 33471
+ 33472 7500
+ 8253 33473
* 33474 33474
+ 33475 8253
= 33476 578
imp 33477 831
imp 33478 89
imp 33479 89
all 33480
imp 33481 89
imp 33482 89
all 33483
imp 33484 89
imp 33485 89
all 33486
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
imp 33491 89
all 33492
imp 33493 89
imp 33494 89
all 33495
imp 33496 89
imp 33497 89
all 33498
imp 33499 89
imp 33500 89
all 33501
imp 33502 89
imp 33503 89
all 33504
imp 33505 89
imp 33506 89
all 33507
imp 33508 89
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
all 33513
imp 33514 89
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
+ 292 9417
* 33522 33522
+ 33523 292
+ 33524 30650
* 33525 33525
+ 33526 33524
+ 30647 33527
* 33528 33528
+ 33529 30647
= 17 33530
imp 33531 89
imp 518 33532
imp 33533 89
imp 33534 89
imp 12345 33535
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
imp 33540 89
all 33541
imp 33542 89
imp 33521 33543
all 33544
all 33545
all 33546
+ 7494 549
* 33548 33548
+ 33549 7494
+ 7606 33550
* 33551 33551
+ 33552 7606
+ 33553 1808
* 33554 33554
+ 33555 33553
+ 18436 33556
* 33557 33557
+ 33558 18436
= 33559 578
imp 33560 831
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
imp 33565 89
all 33566
imp 33567 89
imp 33568 89
all 33569
imp 33570 89
imp 33571 89
all 33572
imp 33573 89
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
all 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
imp 33598 89
all 33599
imp 33600 89
imp 33601 89
all 33602
imp 33603 89
+ 282 551
* 33605 33605
+ 33606 282
+ 292 33607
* 33608 33608
+ 33609 292
+ 33610 30744
* 33611 33611
+ 33612 33610
+ 30738 33613
* 33614 33614
+ 33615 30738
= 17 33616
imp 33617 89
imp 518 33618
imp 33619 89
imp 33620 89
imp 12471 33621
imp 33622 89
imp 33623 89
all 33624
imp 33625 89
imp 33626 89
all 33627
imp 33628 89
imp 33604 33629
all 33630
all 33631
all 33632
all 33633
+ 7734 1796
* 33635 33635
+ 33636 7734
+ 33637 1808
* 33638 33638
+ 33639 33637
+ 18532 33640
* 33641 33641
+ 33642 18532
= 33643 578
imp 33644 831
imp 33645 89
imp 33646 89
all 33647
imp 33648 89
imp 33649 89
all 33650
imp 33651 89
imp 33652 89
all 33653
imp 33654 89
imp 33655 89
all 33656
imp 33657 89
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
all 33662
imp 33663 89
imp 33664 89
all 33665
imp 33666 89
imp 33667 89
all 33668
imp 33669 89
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
all 33677
imp 33678 89
imp 33679 89
all 33680
imp 33681 89
imp 33682 89
all 33683
imp 33684 89
imp 33685 89
all 33686
imp 33687 89
+ 1989 30848
* 33689 33689
+ 33690 1989
+ 30839 33691
* 33692 33692
+ 33693 30839
= 17 33694
imp 33695 89
imp 518 33696
imp 33697 89
imp 33698 89
imp 12589 33699
imp 33700 89
imp 33701 89
all 33702
imp 33703 89
imp 33704 89
all 33705
imp 33706 89
imp 33688 33707
all 33708
all 33709
all 33710
all 33711
all 33712
+ 30875 1906
* 33714 33714
+ 33715 30875
= 33716 578
imp 33717 831
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
imp 33722 89
all 33723
imp 33724 89
imp 33725 89
all 33726
imp 33727 89
imp 33728 89
all 33729
imp 33730 89
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
all 33735
imp 33736 89
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 33743 89
all 33744
imp 33745 89
imp 33746 89
all 33747
imp 33748 89
imp 33749 89
all 33750
imp 33751 89
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
imp 33758 89
all 33759
imp 33760 89
+ 30943 1998
* 33762 33762
+ 33763 30943
= 17 33764
imp 33765 89
imp 518 33766
imp 33767 89
imp 33768 89
imp 12709 33769
imp 33770 89
imp 33771 89
all 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33761 33777
all 33778
all 33779
all 33780
all 33781
all 33782
all 33783
+ 8244 540
* 33785 33785
+ 33786 8244
+ 8359 33787
* 33788 33788
+ 33789 8359
+ 18726 33790
* 33791 33791
+ 33792 18726
+ 33793 1906
* 33794 33794
+ 33795 33793
= 33796 578
imp 33797 831
imp 33798 89
imp 33799 89
all 33800
imp 33801 89
imp 33802 89
all 33803
imp 33804 89
imp 33805 89
all 33806
imp 33807 89
imp 33808 89
all 33809
imp 33810 89
imp 33811 89
all 33812
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
imp 33817 89
all 33818
imp 33819 89
imp 33820 89
all 33821
imp 33822 89
imp 33823 89
all 33824
imp 33825 89
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 33835 89
all 33836
imp 33837 89
imp 33838 89
all 33839
imp 33840 89
= 1960 530
imp 33842 89
imp 1958 33843
imp 33844 89
+ 520 1977
* 33846 33846
+ 33847 520
+ 31028 33848
* 33849 33849
+ 33850 31028
+ 33851 1998
* 33852 33852
+ 33853 33851
= 17 33854
imp 33855 89
imp 518 33856
imp 33857 89
imp 33858 89
imp 33845 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 33841 33867
all 33868
all 33869
all 33870
all 33871
all 33872
all 33873
all 33874
+ 8478 1790
* 33876 33876
+ 33877 8478
+ 18821 33878
* 33879 33879
+ 33880 18821
+ 33881 1906
* 33882 33882
+ 33883 33881
= 33884 578
imp 33885 831
imp 33886 89
imp 33887 89
all 33888
imp 33889 89
imp 33890 89
all 33891
imp 33892 89
imp 33893 89
all 33894
imp 33895 89
imp 33896 89
all 33897
imp 33898 89
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
all 33903
imp 33904 89
imp 33905 89
all 33906
imp 33907 89
imp 33908 89
all 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
all 33918
imp 33919 89
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
all 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 1964 31140
imp 33930 89
imp 33931 89
all 33932
imp 33933 89
imp 33934 89
all 33935
imp 33936 89
imp 33929 33937
all 33938
all 33939
all 33940
all 33941
all 33942
all 33943
all 33944
all 33945
+ 31162 1793
* 33947 33947
+ 33948 31162
+ 33949 1906
* 33950 33950
+ 33951 33949
= 33952 578
imp 33953 831
imp 33954 89
imp 33955 89
all 33956
imp 33957 89
imp 33958 89
all 33959
imp 33960 89
imp 33961 89
all 33962
imp 33963 89
imp 33964 89
all 33965
imp 33966 89
imp 33967 89
all 33968
imp 33969 89
imp 33970 89
all 33971
imp 33972 89
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
all 33977
imp 33978 89
imp 33979 89
all 33980
imp 33981 89
imp 33982 89
all 33983
imp 33984 89
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
all 33989
imp 33990 89
imp 33991 89
all 33992
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
+ 24828 271
+ 33998 31219
* 33999 33999
+ 34000 33998
+ 34001 31225
* 34002 34002
+ 34003 34001
+ 34004 1998
* 34005 34005
+ 34006 34004
= 17 34007
imp 34008 89
imp 518 34009
imp 34010 89
imp 34011 89
imp 1964 34012
imp 34013 89
imp 34014 89
all 34015
imp 34016 89
imp 34017 89
all 34018
imp 34019 89
imp 33997 34020
all 34021
all 34022
all 34023
all 34024
all 34025
all 34026
all 34027
all 34028
all 34029
+ 18910 528
* 34031 34031
+ 34032 18910
+ 19005 34033
* 34034 34034
+ 34035 19005
+ 34036 1793
* 34037 34037
+ 34038 34036
+ 34039 1906
* 34040 34040
+ 34041 34039
= 34042 578
imp 34043 831
imp 34044 89
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
all 34049
imp 34050 89
imp 34051 89
all 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
all 34058
imp 34059 89
imp 34060 89
all 34061
imp 34062 89
imp 34063 89
all 34064
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
imp 34069 89
all 34070
imp 34071 89
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
all 34082
imp 34083 89
imp 34084 89
all 34085
imp 34086 89
+ 370 24900
* 34088 34088
+ 34089 370
+ 1966 34090
* 34091 34091
+ 34092 1966
+ 34093 31320
* 34094 34094
+ 34095 34093
+ 34096 1998
* 34097 34097
+ 34098 34096
= 17 34099
imp 34100 89
imp 518 34101
imp 34102 89
imp 34103 89
imp 1964 34104
imp 34105 89
imp 34106 89
all 34107
imp 34108 89
imp 34109 89
all 34110
imp 34111 89
imp 34087 34112
all 34113
all 34114
all 34115
all 34116
all 34117
all 34118
all 34119
all 34120
all 34121
all 34122
+ 31350 1897
* 34124 34124
+ 34125 31350
+ 34126 1793
* 34127 34127
+ 34128 34126
+ 34129 1906
* 34130 34130
+ 34131 34129
= 34132 578
imp 34133 831
imp 34134 89
imp 34135 89
all 34136
imp 34137 89
imp 34138 89
all 34139
imp 34140 89
imp 34141 89
all 34142
imp 34143 89
imp 34144 89
all 34145
imp 34146 89
imp 34147 89
all 34148
imp 34149 89
imp 34150 89
all 34151
imp 34152 89
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
all 34157
imp 34158 89
imp 34159 89
all 34160
imp 34161 89
imp 34162 89
all 34163
imp 34164 89
imp 34165 89
all 34166
imp 34167 89
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
all 34172
imp 34173 89
imp 34174 89
all 34175
imp 34176 89
+ 24968 369
+ 370 34178
* 34179 34179
+ 34180 370
+ 1966 34181
* 34182 34182
+ 34183 1966
+ 34184 31416
* 34185 34185
+ 34186 34184
+ 34187 1998
* 34188 34188
+ 34189 34187
= 17 34190
imp 34191 89
imp 518 34192
imp 34193 89
imp 34194 89
imp 1964 34195
imp 34196 89
imp 34197 89
all 34198
imp 34199 89
imp 34200 89
all 34201
imp 34202 89
imp 34177 34203
all 34204
all 34205
all 34206
all 34207
all 34208
all 34209
all 34210
all 34211
all 34212
all 34213
all 34214
spec 2027 551 3273
spec 34215 580 34216
spec 34123 479 34217
spec 34030 369 34218
spec 33946 370 34219
spec 33875 271 34220
spec 33784 272 34221
spec 33713 273 34222
spec 33634 280 34223
spec 33547 281 34224
spec 33470 282 34225
spec 33391 292 34226
spec 33307 1 34227
mp 33178 34228 3273
* 550 292
+ 34230 551
+ 34231 580
* 34232 34232
+ 34233 34231
+ 550 34234
* 34235 34235
+ 34236 550
* 580 292
+ 34238 479
+ 34239 32163
* 34240 34240
+ 34241 34239
+ 34237 34242
* 34243 34243
+ 34244 34237
= 291 34245
+ 2263 551
* 34247 34247
+ 34248 2263
+ 549 34249
* 34250 34250
+ 34251 549
+ 2261 19611
* 34253 34253
+ 34254 2261
+ 34252 34255
* 34256 34256
+ 34257 34252
= 2080 34258
= 1517 5
imp 34260 12150
imp 34261 89
subst 518 1 0 12158 3273
mp 9043 9044 34263
intro 34264
dne 34265
intro 34266
mp 12149 3273 3273
intro 34268
intro 34269
mp 34261 3273 34270
intro 34271
dne 34272
mp 12149 34267 34273
intro 34274
mp 34260 3273 3273
intro 34276
intro 34277
mp 34261 3273 34278
intro 34279
dne 34280
mp 34260 34275 34281
intro 34282
* 369 1517
+ 34284 0
= 34285 479
imp 34286 89
imp 483 34287
imp 34288 89
* 479 15989
+ 34290 0
= 34291 580
imp 34292 89
imp 2916 34293
imp 34294 89
+ 26887 1
= 34296 580
imp 34297 89
imp 9106 34298
imp 34299 89
= 15989 17
imp 34301 12150
imp 34302 89
imp 34300 34303
imp 34295 34304
* 580 16840
+ 34306 0
= 34307 551
imp 34308 89
imp 6936 34309
imp 34310 89
= 16840 5
imp 34312 12150
imp 34313 89
imp 18332 34314
imp 34311 34315
all 34316
= 776 550
imp 34318 89
all 34319
imp 34320 89
* 551 16824
+ 34322 17
= 34323 550
imp 34324 89
imp 34321 34325
imp 34326 89
= 16824 5
imp 34328 263
imp 34329 89
imp 12278 34330
imp 34327 34331
all 34332
all 34333
+ 25634 17
= 34335 549
imp 34336 89
imp 31923 34337
imp 34338 89
imp 12345 265
imp 34339 34340
all 34341
all 34342
all 34343
= 2034 542
imp 34345 89
imp 2032 34346
imp 34347 89
= 2044 542
imp 34349 89
imp 2042 34350
imp 34351 89
imp 34352 265
imp 34348 34353
all 34354
all 34355
all 34356
all 34357
spec 2055 479 3273
spec 34358 369 34359
spec 34344 1517 34360
spec 34334 0 34361
spec 34317 5 34362
spec 34305 1 34363
mp 34289 34364 3273
mp 18165 34365 3273
mp 34262 34283 34366
intro 34367
mp 33294 3273 3273
intro 34369
intro 34370
mp 33296 3273 34371
intro 34372
dne 34373
mp 33294 34368 34374
intro 34375
mp 33296 3273 16029
intro 34377
dne 34378
mp 518 34376 34379
intro 34380
mp 33297 3273 3273
intro 34382
intro 34383
mp 33299 3273 34384
intro 34385
dne 34386
mp 33297 34381 34387
intro 34388
mp 18165 3273 3273
intro 34390
intro 34391
mp 33299 3273 34392
intro 34393
dne 34394
mp 18165 34389 34395
intro 34396
mp 33300 34397 3273
mp 34259 3273 34398
intro 34399
gen 34400
mp 33302 3273 34401
intro 34402
dne 34403
mp 34246 3273 34404
intro 34405
gen 34406
mp 33305 34229 34407
intro 34408
dne 34409
intro 34410
mp 33179 3273 32024
intro 34412
dne 34413
mp 30098 34411 34414
intro 34415
mp 33178 3273 3273
intro 34417
intro 34418
mp 33179 3273 34419
intro 34420
dne 34421
mp 33178 34416 34422
intro 34423
mp 33180 34424 3273
mp 33276 3273 34425
intro 34426
gen 34427
mp 33182 33259 34428
intro 34429
dne 34430
mp 33130 3273 34431
intro 34432
gen 34433
mp 207 29947 34434
intro 34435
dne 34436
mp 33114 3273 34437
intro 34438
* 272 204
+ 34440 0
= 34441 271
imp 34442 89
imp 487 34443
imp 34444 89
+ 32160 369
* 34446 34446
+ 34447 32160
+ 580 34448
* 34449 34449
+ 34450 580
+ 2626 370
+ 34452 19728
* 34453 34453
+ 34454 34452
+ 34451 34455
* 34456 34456
+ 34457 34451
= 14422 34458
imp 34459 89
imp 34445 34460
imp 34461 89
imp 34462 89
all 34463
= 21836 441
imp 34465 446
imp 34466 89
imp 34467 89
all 34468
imp 34469 89
imp 34470 89
all 34471
imp 34472 89
imp 34473 89
all 34474
imp 34475 89
imp 34476 89
all 34477
imp 34478 89
imp 34479 89
all 34480
imp 34481 89
imp 34482 89
all 34483
imp 34484 89
imp 34485 89
all 34486
imp 34487 89
+ 370 281
* 34489 34489
+ 34490 370
+ 369 34491
* 34492 34492
+ 34493 369
+ 2782 34494
* 34495 34495
+ 34496 2782
+ 2949 34497
* 34498 34498
+ 34499 2949
= 34500 441
imp 34501 446
imp 34502 89
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
all 34507
imp 34508 89
imp 34509 89
all 34510
imp 34511 89
imp 34512 89
all 34513
imp 34514 89
imp 34515 89
all 34516
imp 34517 89
imp 34518 89
all 34519
imp 34520 89
imp 34521 89
all 34522
imp 34523 89
= 14511 32072
imp 34525 89
imp 32058 34526
imp 34527 89
imp 34528 89
all 34529
imp 34530 89
imp 34524 34531
+ 479 2074
* 34533 34533
+ 34534 479
+ 1808 34535
* 34536 34536
+ 34537 1808
+ 1802 34538
* 34539 34539
+ 34540 1802
= 34541 441
imp 34542 446
imp 34543 89
imp 34544 89
all 34545
imp 34546 89
imp 34547 89
all 34548
imp 34549 89
imp 34550 89
all 34551
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
all 34557
imp 34558 89
imp 34559 89
all 34560
imp 34561 89
imp 34562 89
all 34563
imp 34564 89
= 14587 32169
imp 34566 89
imp 32144 34567
imp 34568 89
imp 34569 89
all 34570
imp 34571 89
imp 34565 34572
all 34573
+ 557 2077
* 34575 34575
+ 34576 557
+ 7059 34577
* 34578 34578
+ 34579 7059
= 34580 441
imp 34581 446
imp 34582 89
imp 34583 89
all 34584
imp 34585 89
imp 34586 89
all 34587
imp 34588 89
imp 34589 89
all 34590
imp 34591 89
imp 34592 89
all 34593
imp 34594 89
imp 34595 89
all 34596
imp 34597 89
imp 34598 89
all 34599
imp 34600 89
imp 34601 89
all 34602
imp 34603 89
= 14658 32234
imp 34605 89
imp 32216 34606
imp 34607 89
imp 34608 89
all 34609
imp 34610 89
imp 34604 34611
all 34612
all 34613
+ 542 31569
* 34615 34615
+ 34616 542
+ 34617 2077
* 34618 34618
+ 34619 34617
+ 7172 34620
* 34621 34621
+ 34622 7172
= 34623 441
imp 34624 446
imp 34625 89
imp 34626 89
all 34627
imp 34628 89
imp 34629 89
all 34630
imp 34631 89
imp 34632 89
all 34633
imp 34634 89
imp 34635 89
all 34636
imp 34637 89
imp 34638 89
all 34639
imp 34640 89
imp 34641 89
all 34642
imp 34643 89
imp 34644 89
all 34645
imp 34646 89
= 14742 32297
imp 34648 89
imp 32279 34649
imp 34650 89
imp 34651 89
all 34652
imp 34653 89
imp 34647 34654
all 34655
all 34656
all 34657
+ 541 2068
* 34659 34659
+ 34660 541
+ 34661 2077
* 34662 34662
+ 34663 34661
+ 1903 34664
* 34665 34665
+ 34666 1903
= 34667 441
imp 34668 446
imp 34669 89
imp 34670 89
all 34671
imp 34672 89
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
all 34677
imp 34678 89
imp 34679 89
all 34680
imp 34681 89
imp 34682 89
all 34683
imp 34684 89
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
all 34689
imp 34690 89
= 14821 14419
imp 34692 89
imp 14399 34693
imp 34694 89
imp 34695 89
all 34696
imp 34697 89
imp 34691 34698
all 34699
all 34700
all 34701
all 34702
+ 539 2080
* 34704 34704
+ 34705 539
= 34706 441
imp 34707 446
imp 34708 89
imp 34709 89
all 34710
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 34718 89
all 34719
imp 34720 89
imp 34721 89
all 34722
imp 34723 89
imp 34724 89
all 34725
imp 34726 89
imp 34727 89
all 34728
imp 34729 89
= 419 14448
imp 34731 89
imp 14429 34732
imp 34733 89
imp 34734 89
all 34735
imp 34736 89
imp 34730 34737
all 34738
all 34739
all 34740
all 34741
all 34742
+ 528 369
* 34744 34744
+ 34745 528
+ 521 34746
* 34747 34747
+ 34748 521
+ 7500 34749
* 34750 34750
+ 34751 7500
+ 34752 2080
* 34753 34753
+ 34754 34752
= 34755 441
imp 34756 446
imp 34757 89
imp 34758 89
all 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
imp 34764 89
all 34765
imp 34766 89
imp 34767 89
all 34768
imp 34769 89
imp 34770 89
all 34771
imp 34772 89
imp 34773 89
all 34774
imp 34775 89
imp 34776 89
all 34777
imp 34778 89
= 2113 549
imp 34780 89
imp 2111 34781
imp 34782 89
+ 14402 2130
* 34784 34784
+ 34785 14402
+ 14519 34786
* 34787 34787
+ 34788 14519
= 419 34789
imp 34790 89
imp 34783 34791
imp 34792 89
imp 34793 89
all 34794
imp 34795 89
imp 34779 34796
all 34797
all 34798
all 34799
all 34800
all 34801
all 34802
+ 520 2059
* 34804 34804
+ 34805 520
+ 7612 34806
* 34807 34807
+ 34808 7612
+ 34809 2080
* 34810 34810
+ 34811 34809
= 34812 441
imp 34813 446
imp 34814 89
imp 34815 89
all 34816
imp 34817 89
imp 34818 89
all 34819
imp 34820 89
imp 34821 89
all 34822
imp 34823 89
imp 34824 89
all 34825
imp 34826 89
imp 34827 89
all 34828
imp 34829 89
imp 34830 89
all 34831
imp 34832 89
imp 34833 89
all 34834
imp 34835 89
imp 2117 32502
imp 34837 89
imp 34838 89
all 34839
imp 34840 89
imp 34836 34841
all 34842
all 34843
all 34844
all 34845
all 34846
all 34847
all 34848
+ 7740 2062
* 34850 34850
+ 34851 7740
+ 34852 2080
* 34853 34853
+ 34854 34852
= 34855 441
imp 34856 446
imp 34857 89
imp 34858 89
all 34859
imp 34860 89
imp 34861 89
all 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
imp 34867 89
all 34868
imp 34869 89
imp 34870 89
all 34871
imp 34872 89
imp 34873 89
all 34874
imp 34875 89
imp 34876 89
all 34877
imp 34878 89
+ 14512 273
+ 34880 2130
* 34881 34881
+ 34882 34880
+ 14666 34883
* 34884 34884
+ 34885 14666
= 419 34886
imp 34887 89
imp 2117 34888
imp 34889 89
imp 34890 89
all 34891
imp 34892 89
imp 34879 34893
all 34894
all 34895
all 34896
all 34897
all 34898
all 34899
all 34900
all 34901
+ 7860 11164
* 34903 34903
+ 34904 7860
+ 34905 2062
* 34906 34906
+ 34907 34905
+ 34908 2080
* 34909 34909
+ 34910 34908
= 34911 441
imp 34912 446
imp 34913 89
imp 34914 89
all 34915
imp 34916 89
imp 34917 89
all 34918
imp 34919 89
imp 34920 89
all 34921
imp 34922 89
imp 34923 89
all 34924
imp 34925 89
imp 34926 89
all 34927
imp 34928 89
imp 34929 89
all 34930
imp 34931 89
imp 34932 89
all 34933
imp 34934 89
+ 14744 272
* 34936 34936
+ 34937 14744
+ 521 34938
* 34939 34939
+ 34940 521
+ 34941 2133
* 34942 34942
+ 34943 34941
= 419 34944
imp 34945 89
imp 2117 34946
imp 34947 89
imp 34948 89
all 34949
imp 34950 89
imp 34935 34951
all 34952
all 34953
all 34954
all 34955
all 34956
all 34957
all 34958
all 34959
all 34960
+ 7981 554
* 34962 34962
+ 34963 7981
+ 34964 2062
* 34965 34965
+ 34966 34964
+ 34967 2080
* 34968 34968
+ 34969 34967
= 34970 441
imp 34971 446
imp 34972 89
imp 34973 89
all 34974
imp 34975 89
imp 34976 89
all 34977
imp 34978 89
imp 34979 89
all 34980
imp 34981 89
imp 34982 89
all 34983
imp 34984 89
imp 34985 89
all 34986
imp 34987 89
imp 34988 89
all 34989
imp 34990 89
imp 34991 89
all 34992
imp 34993 89
+ 14822 271
+ 34995 272
* 34996 34996
+ 34997 34995
+ 520 34998
* 34999 34999
+ 35000 520
+ 35001 2133
* 35002 35002
+ 35003 35001
= 419 35004
imp 35005 89
imp 2117 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
imp 34994 35011
all 35012
all 35013
all 35014
all 35015
all 35016
all 35017
all 35018
all 35019
all 35020
all 35021
spec 2155 479 3273
spec 35022 369 35023
spec 34961 370 35024
spec 34902 271 35025
spec 34849 272 35026
spec 34803 273 35027
spec 34743 280 35028
spec 34703 281 35029
spec 34658 282 35030
spec 34614 292 35031
spec 34574 138 35032
spec 34532 123 35033
= 1 21513
= 2178 778
imp 35036 89
all 35037
imp 35038 89
+ 783 2176
= 17 35040
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
imp 35039 35045
imp 35046 89
imp 35047 882
imp 35048 89
imp 35049 89
imp 936 35050
imp 35051 89
imp 35052 89
imp 922 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 35058 89
all 35059
imp 35060 89
imp 791 32772
imp 35062 89
imp 35063 89
imp 774 35064
imp 35065 89
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
all 35070
imp 35071 89
= 21513 1
imp 35072 35073
spec 2172 21463 3273
spec 35074 5 35075
imp 1754 2242
imp 35077 89
imp 35078 89
imp 1742 35079
imp 35080 89
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
all 35085
imp 35086 89
subst 35087 1 0 3273 3273
mp 35061 35076 35088
refl 21463
law 35090
subst 35035 21463 5 35089 35091
mp 2191 3273 32848
intro 35093
dne 35094
mp 959 32845 35095
intro 35096
mp 2190 3273 3273
intro 35098
intro 35099
mp 2191 3273 35100
intro 35101
dne 35102
mp 2190 35097 35103
intro 35104
mp 2192 3273 3273
intro 35106
intro 35107
mp 2194 3273 35108
intro 35109
dne 35110
mp 2192 35105 35111
intro 35112
mp 2194 3273 22787
intro 35114
dne 35115
mp 936 35113 35116
intro 35117
mp 2195 3273 3273
intro 35119
intro 35120
mp 2197 3273 35121
intro 35122
dne 35123
mp 2195 35118 35124
intro 35125
mp 2197 3273 32885
intro 35127
dne 35128
mp 922 35126 35129
intro 35130
mp 2198 35131 3273
mp 922 3273 35132
intro 35133
gen 35134
mp 2200 3273 35135
intro 35136
dne 35137
mp 774 3273 35138
intro 35139
gen 35140
mp 2203 3273 35141
intro 35142
dne 35143
subst 750 5 21463 35092 35144
mp 34488 35034 35145
= 775 204
= 0 0
imp 35148 89
imp 35147 35149
imp 35150 89
= 2788 1
+ 26901 479
* 35153 35153
+ 35154 26901
+ 551 35155
* 35156 35156
+ 35157 551
+ 1968 19787
* 35159 35159
+ 35160 1968
+ 35158 35161
* 35162 35162
+ 35163 35158
= 35164 32072
= 1 138
refl 123
law 35167
subst 35166 123 1 3273 35168
refl 34458
law 35170
subst 35165 1 123 35169 35171
subst 35152 34458 33129 35172 3273
intro 35173
= 3353 337
= 3372 13
imp 35176 21473
= 20278 13
imp 35178 21530
all 35179
spec 46 123 3273
spec 35180 1 35181
spec 35177 51 35182
= 3464 1
subst 3596 204 337 3590 3273
= 1 923
refl 775
law 35187
subst 35186 775 3353 3615 35188
subst 35184 775 337 35185 35189
mp 35175 35183 35190
mp 21474 35174 35191
intro 35192
mp 35148 3273 3273
intro 35194
intro 35195
mp 35150 3273 35196
intro 35197
dne 35198
mp 35148 35193 35199
intro 35200
mp 35147 3273 3273
intro 35202
intro 35203
mp 35150 3273 35204
intro 35205
dne 35206
mp 35147 35201 35207
intro 35208
* 272 775
+ 35210 0
= 35211 271
imp 35212 89
imp 487 35213
imp 35214 89
* 271 923
+ 35216 0
= 35217 370
imp 35218 89
imp 11137 35219
imp 35220 89
* 271 6
+ 35222 1
= 35223 370
imp 35224 89
imp 17979 35225
imp 35226 89
= 923 6
imp 35228 12150
imp 35229 89
imp 35227 35230
imp 35221 35231
* 370 1301
+ 35233 0
= 35234 369
imp 35235 89
imp 2920 35236
imp 35237 89
= 1301 5
imp 35239 12150
imp 35240 89
imp 18064 35241
imp 35238 35242
all 35243
= 776 479
imp 35245 89
all 35246
imp 35247 89
+ 34284 17
= 35249 479
imp 35250 89
imp 35248 35251
imp 35252 89
imp 34260 263
imp 35254 89
imp 18165 35255
imp 35253 35256
all 35257
all 35258
* 479 123
+ 35260 17
= 35261 580
imp 35262 89
imp 32977 35263
imp 35264 89
imp 9111 265
imp 35265 35266
all 35267
all 35268
all 35269
= 2034 551
imp 35271 89
imp 2032 35272
imp 35273 89
= 2044 551
imp 35275 89
imp 2042 35276
imp 35277 89
imp 35278 265
imp 35274 35279
all 35280
all 35281
all 35282
all 35283
spec 2055 271 3273
spec 35284 272 35285
spec 35270 775 35286
spec 35259 0 35287
spec 35244 204 35288
spec 35232 0 35289
mp 35215 35290 3273
mp 34445 35291 3273
mp 35151 35209 35292
intro 35293
mp 34459 3273 3273
intro 35295
intro 35296
mp 34461 3273 35297
intro 35298
dne 35299
mp 34459 35294 35300
intro 35301
mp 34445 3273 3273
intro 35303
intro 35304
mp 34461 3273 35305
intro 35306
dne 35307
mp 34445 35302 35308
intro 35309
mp 34462 35310 3273
mp 33130 3273 35311
intro 35312
gen 35313
mp 34464 35146 35314
intro 35315
dne 35316
mp 33114 3273 35317
intro 35318
mp 203 34439 35319
intro 35320
dne 35321
mp 33114 3273 35322
intro 35323
gen 35324
mp 2206 3273 35325
intro 35326
dne 35327
mp 33098 3273 35328
intro 35329
gen 35330
mp 2209 3273 35331
intro 35332
dne 35333
intro 35334
intro 35335
gen 35336
gen 35337
gen 35338
gen 35339
gen 35340
gen 35341
gen 35342
gen 35343
gen 35344
gen 35345
gen 35346
gen 35347
gen 35348
mp 2225 33085 35349
intro 35350
s 5396
= 1490 35352
imp 35353 89
all 35354
imp 35355 89
* 1 35352
+ 35357 292
= 123 35358
imp 35359 89
all 35360
imp 35361 89
imp 35362 89
imp 35356 35363
imp 35364 89
= 7 35352
imp 35366 89
all 35367
imp 35368 89
+ 35357 5
= 123 35370
imp 35371 89
all 35372
imp 35373 89
imp 35374 89
imp 35369 35375
imp 35376 89
imp 35377 4939
imp 35365 35378
* 51 123
s 35380
= 180 35381
imp 35382 89
all 35383
imp 35384 89
* 1 35381
+ 35386 17
= 138 35387
imp 35388 89
all 35389
imp 35390 89
imp 35391 89
imp 35385 35392
imp 35393 89
= 7 35381
imp 35395 89
all 35396
imp 35397 89
+ 35386 5
= 138 35399
imp 35400 89
all 35401
imp 35402 89
imp 35403 89
imp 35398 35404
imp 35405 89
imp 35406 115
imp 35394 35407
all 35408
= 282 1208
imp 35410 89
all 35411
imp 35412 89
imp 35413 89
imp 1207 35414
imp 35415 89
= 282 819
imp 35417 89
all 35418
imp 35419 89
imp 35420 89
imp 817 35421
imp 35422 89
imp 35423 115
imp 35416 35424
all 35425
all 35426
all 35427
spec 1356 5 3273
spec 35428 1 35429
spec 1354 0 35430
spec 35409 123 35431
spec 35379 17 35432
mp 936 35433 3273
mp 791 35434 3273
intro 35435
mp 881 35436 22782
intro 35437
mp 936 35438 22790
intro 35439
mp 2158 35440 22798
intro 35441
mp 791 35442 22806
intro 35443
mp 2161 35444 22814
intro 35445
mp 774 35446 22822
intro 35447
mp 2164 35448 3273
mp 2650 3273 35449
intro 35450
gen 35451
mp 2166 3273 35452
intro 35453
dne 35454
mp 37 3273 35455
intro 35456
gen 35457
mp 2169 3273 35458
intro 35459
dne 35460
intro 35461
gen 35462
gen 35463
mp 2173 35351 35464
intro 35465
* 280 204
+ 35467 0
= 35468 273
imp 35469 89
imp 495 35470
imp 35471 89
+ 34452 271
* 35473 35473
+ 35474 34452
+ 369 35475
* 35476 35476
+ 35477 369
+ 28701 398
* 35479 35479
+ 35480 28701
+ 35478 35481
* 35482 35482
+ 35483 35478
= 575 35484
imp 35485 89
imp 35472 35486
imp 35487 89
imp 35488 89
all 35489
imp 35490 89
* 273 204
+ 35492 0
= 35493 272
imp 35494 89
imp 491 35495
imp 35496 89
+ 32066 370
* 35498 35498
+ 35499 32066
+ 479 35500
* 35501 35501
+ 35502 479
+ 2119 33107
* 35504 35504
+ 35505 2119
+ 35503 35506
* 35507 35507
+ 35508 35503
= 9174 35509
imp 35510 89
imp 35497 35511
imp 35512 89
imp 35513 89
all 35514
imp 35515 89
imp 34464 89
imp 32078 89
= 291 32169
imp 35519 89
imp 32144 35520
imp 35521 89
imp 35522 89
all 35523
imp 35524 89
= 2080 32234
imp 35526 89
imp 32216 35527
imp 35528 89
imp 35529 89
all 35530
imp 35531 89
= 385 32297
imp 35533 89
imp 32279 35534
imp 35535 89
imp 35536 89
all 35537
imp 35538 89
= 282 549
= 292 550
= 138 551
= 123 580
= 17 479
= 5 369
= 421 271
= 138 272
= 429 273
= 5 280
= 5 281
imp 35550 89
imp 35549 35551
imp 35552 89
imp 35553 89
imp 35548 35554
imp 35555 89
imp 35556 89
imp 35547 35557
imp 35558 89
imp 35559 89
imp 35546 35560
imp 35561 89
imp 35562 89
imp 24090 35563
imp 35564 89
imp 35565 89
imp 35545 35566
imp 35567 89
imp 35568 89
imp 35544 35569
imp 35570 89
imp 35571 89
imp 35543 35572
imp 35573 89
imp 35574 89
imp 35542 35575
imp 35576 89
imp 35577 89
imp 35541 35578
imp 35579 89
imp 35580 89
imp 35540 35581
imp 35582 89
spec 35537 1 3273
+ 3594 0
= 35585 580
imp 35586 89
imp 518 35587
imp 35588 89
imp 29074 89
imp 349 35590
imp 35591 89
= 28955 123
imp 35593 89
imp 349 35594
imp 35595 89
subst 35596 282 549 3273 3273
subst 35596 292 550 3273 35597
subst 35596 138 551 3273 35598
subst 35596 123 580 3273 35599
subst 35592 17 479 3273 35600
subst 35589 5 369 3273 35601
mp 32216 3273 35602
+ 11865 550
* 35604 35604
+ 35605 11865
+ 542 35606
* 35607 35607
+ 35608 542
+ 1 1
* 35610 35610
+ 35611 1
+ 12002 35612
* 35613 35613
+ 35614 12002
+ 35609 35615
* 35616 35616
+ 35617 35609
= 385 35618
+ 17 17
* 35620 35620
+ 35621 17
+ 12002 35622
* 35623 35623
+ 35624 12002
+ 35609 35625
* 35626 35626
+ 35627 35609
= 385 35628
+ 12341 35622
* 35630 35630
+ 35631 12341
+ 35609 35632
* 35633 35633
+ 35634 35609
= 385 35635
+ 11865 1
* 35637 35637
+ 35638 11865
+ 542 35639
* 35640 35640
+ 35641 542
+ 64 138
+ 35643 35622
* 35644 35644
+ 35645 35643
+ 35642 35646
* 35647 35647
+ 35648 35642
= 385 35649
+ 12585 292
* 35651 35651
+ 35652 12585
+ 542 35653
* 35654 35654
+ 35655 542
+ 2365 35622
* 35657 35657
+ 35658 2365
+ 35656 35659
* 35660 35660
+ 35661 35656
= 385 35662
+ 64 282
+ 35664 292
* 35665 35665
+ 35666 35664
+ 1 35667
* 35668 35668
+ 35669 1
+ 35670 35659
* 35671 35671
+ 35672 35670
= 385 35673
+ 1 373
* 35675 35675
+ 35676 1
+ 35677 382
* 35678 35678
+ 35679 35677
+ 28503 35659
* 35681 35681
+ 35682 28503
= 35680 35683
subst 3926 282 370 3273 3928
subst 9190 370 282 35685 9192
+ 1 271
* 35687 35687
+ 35688 1
+ 281 35689
* 35690 35690
+ 35691 281
+ 35692 382
* 35693 35693
+ 35694 35692
= 35695 35683
= 1 2554
subst 35697 421 271 3273 29181
subst 9203 271 421 35698 9205
+ 2554 1
* 35700 35700
+ 35701 2554
+ 281 35702
* 35703 35703
+ 35704 281
+ 35705 382
* 35706 35706
+ 35707 35705
= 35708 35683
= 1 292
refl 138
law 35711
subst 35710 138 272 3273 35712
subst 9214 272 138 35713 9216
+ 1 379
* 35715 35715
+ 35716 1
+ 28503 35717
* 35718 35718
+ 35719 28503
= 35720 35683
subst 29685 429 273 3273 29361
subst 9228 273 429 35722 9230
+ 1 280
* 35724 35724
+ 35725 1
+ 2365 35726
* 35727 35727
+ 35728 2365
+ 28503 35729
* 35730 35730
+ 35731 28503
= 35732 35683
subst 6341 5 280 3273 6343
subst 9241 280 5 35734 9243
= 28509 35683
subst 6341 5 281 3273 6343
subst 3839 281 5 35737 3841
refl 438
law 35739
subst 35736 5 281 35738 35740
subst 35733 5 280 35735 35741
subst 35721 429 273 35723 35742
subst 35709 138 272 35714 35743
subst 35696 421 271 35699 35744
subst 35684 282 370 35686 35745
subst 35674 282 549 3273 35746
subst 35663 292 550 3273 35747
subst 35650 138 551 3273 35748
subst 35636 123 580 3273 35749
subst 35629 17 479 3273 35750
subst 35619 5 369 3273 35751
mp 35526 35603 35752
intro 35753
mp 35529 35584 35754
intro 35755
intro 35756
mp 35550 3273 3273
intro 35758
intro 35759
mp 35552 3273 35760
intro 35761
dne 35762
mp 35550 35757 35763
intro 35764
mp 35549 3273 3273
intro 35766
intro 35767
mp 35552 3273 35768
intro 35769
dne 35770
mp 35549 35765 35771
intro 35772
mp 35553 3273 3273
intro 35774
intro 35775
mp 35555 3273 35776
intro 35777
dne 35778
mp 35553 35773 35779
intro 35780
mp 35548 3273 3273
intro 35782
intro 35783
mp 35555 3273 35784
intro 35785
dne 35786
mp 35548 35781 35787
intro 35788
mp 35556 3273 3273
intro 35790
intro 35791
mp 35558 3273 35792
intro 35793
dne 35794
mp 35556 35789 35795
intro 35796
mp 35547 3273 3273
intro 35798
intro 35799
mp 35558 3273 35800
intro 35801
dne 35802
mp 35547 35797 35803
intro 35804
mp 35559 3273 3273
intro 35806
intro 35807
mp 35561 3273 35808
intro 35809
dne 35810
mp 35559 35805 35811
intro 35812
mp 35546 3273 3273
intro 35814
intro 35815
mp 35561 3273 35816
intro 35817
dne 35818
mp 35546 35813 35819
intro 35820
mp 35562 3273 3273
intro 35822
intro 35823
mp 35564 3273 35824
intro 35825
dne 35826
mp 35562 35821 35827
intro 35828
mp 35564 3273 25870
intro 35830
dne 35831
mp 24090 35829 35832
intro 35833
mp 35565 3273 3273
intro 35835
intro 35836
mp 35567 3273 35837
intro 35838
dne 35839
mp 35565 35834 35840
intro 35841
mp 35545 3273 3273
intro 35843
intro 35844
mp 35567 3273 35845
intro 35846
dne 35847
mp 35545 35842 35848
intro 35849
mp 35568 3273 3273
intro 35851
intro 35852
mp 35570 3273 35853
intro 35854
dne 35855
mp 35568 35850 35856
intro 35857
mp 35544 3273 3273
intro 35859
intro 35860
mp 35570 3273 35861
intro 35862
dne 35863
mp 35544 35858 35864
intro 35865
mp 35571 3273 3273
intro 35867
intro 35868
mp 35573 3273 35869
intro 35870
dne 35871
mp 35571 35866 35872
intro 35873
mp 35543 3273 3273
intro 35875
intro 35876
mp 35573 3273 35877
intro 35878
dne 35879
mp 35543 35874 35880
intro 35881
mp 35574 3273 3273
intro 35883
intro 35884
mp 35576 3273 35885
intro 35886
dne 35887
mp 35574 35882 35888
intro 35889
mp 35542 3273 3273
intro 35891
intro 35892
mp 35576 3273 35893
intro 35894
dne 35895
mp 35542 35890 35896
intro 35897
mp 35577 3273 3273
intro 35899
intro 35900
mp 35579 3273 35901
intro 35902
dne 35903
mp 35577 35898 35904
intro 35905
mp 35541 3273 3273
intro 35907
intro 35908
mp 35579 3273 35909
intro 35910
dne 35911
mp 35541 35906 35912
intro 35913
mp 35580 3273 3273
intro 35915
intro 35916
mp 35582 3273 35917
intro 35918
dne 35919
mp 35580 35914 35920
intro 35921
mp 35540 3273 3273
intro 35923
intro 35924
mp 35582 3273 35925
intro 35926
dne 35927
mp 35540 35922 35928
intro 35929
= 441 2083
+ 575 35683
* 35932 35932
+ 35933 575
+ 272 1977
* 35935 35935
+ 35936 272
+ 376 35937
* 35938 35938
+ 35939 376
+ 7175 35940
* 35941 35941
+ 35942 7175
= 35934 35943
= 281 542
= 2554 370
= 292 271
= 2365 272
= 17 273
imp 35949 263
imp 35950 89
imp 35951 89
imp 35948 35952
imp 35953 89
imp 35954 89
imp 35947 35955
imp 35956 89
imp 35957 89
imp 35946 35958
imp 35959 89
imp 35960 89
imp 26007 35961
imp 35962 89
imp 35963 89
imp 35544 35964
imp 35965 89
imp 35966 89
imp 35543 35967
imp 35968 89
imp 35969 89
imp 35542 35970
imp 35971 89
imp 35972 89
imp 35541 35973
imp 35974 89
imp 35975 89
imp 35540 35976
imp 35977 89
imp 35978 89
imp 35945 35979
imp 35980 89
imp 35944 35981
+ 2848 19715
* 35983 35983
+ 35984 2848
+ 28449 35985
* 35986 35986
+ 35987 28449
+ 9174 35988
* 35989 35989
+ 35990 9174
+ 271 253
* 35992 35992
+ 35993 271
+ 1814 35994
* 35995 35995
+ 35996 1814
+ 1906 35997
* 35998 35998
+ 35999 1906
= 35991 36000
= 280 541
= 16707 369
= 2848 271
imp 261 21475
imp 36005 89
imp 36006 89
imp 36004 36007
imp 36008 89
imp 36009 89
imp 24090 36010
imp 36011 89
imp 36012 89
imp 36003 36013
imp 36014 89
imp 36015 89
imp 26061 36016
imp 36017 89
imp 36018 89
imp 35543 36019
imp 36020 89
imp 36021 89
imp 35542 36022
imp 36023 89
imp 36024 89
imp 35541 36025
imp 36026 89
imp 36027 89
imp 35540 36028
imp 36029 89
imp 36030 89
imp 35945 36031
imp 36032 89
imp 36033 89
imp 36002 36034
imp 36035 89
imp 36001 36036
all 36037
+ 138 138
* 36039 36039
+ 36040 138
+ 16245 36041
* 36042 36042
+ 36043 16245
+ 28402 36044
* 36045 36045
+ 36046 28402
+ 14422 36047
* 36048 36048
+ 36049 14422
+ 2062 298
* 36051 36051
+ 36052 2062
+ 560 36053
* 36054 36054
+ 36055 560
= 36050 36056
= 273 540
= 28396 479
= 16245 17
imp 21473 21531
imp 36061 89
imp 36062 89
imp 36060 36063
imp 36064 89
imp 36065 89
imp 26007 36066
imp 36067 89
imp 36068 89
imp 36059 36069
imp 36070 89
imp 36071 89
imp 26127 36072
imp 36073 89
imp 36074 89
imp 35542 36075
imp 36076 89
imp 36077 89
imp 35541 36078
imp 36079 89
imp 36080 89
imp 35540 36081
imp 36082 89
imp 36083 89
imp 35945 36084
imp 36085 89
imp 36086 89
imp 36002 36087
imp 36088 89
imp 36089 89
imp 36058 36090
imp 36091 89
imp 36057 36092
all 36093
all 36094
+ 19654 280
* 36096 36096
+ 36097 19654
+ 272 36098
* 36099 36099
+ 36100 272
+ 292 292
* 36102 36102
+ 36103 292
+ 16339 36104
* 36105 36105
+ 36106 16339
+ 36101 36107
* 36108 36108
+ 36109 36101
+ 2788 36110
* 36111 36111
+ 36112 2788
+ 580 123
* 36114 36114
+ 36115 580
+ 551 36116
* 36117 36117
+ 36118 551
+ 36119 298
* 36120 36120
+ 36121 36119
+ 2949 36122
* 36123 36123
+ 36124 2949
= 36113 36125
= 272 530
= 19654 580
= 16339 17
imp 21530 21584
imp 36130 89
imp 36131 89
imp 36129 36132
imp 36133 89
imp 36134 89
imp 21580 36135
imp 36136 89
imp 36137 89
imp 36128 36138
imp 36139 89
imp 36140 89
imp 26195 36141
imp 36142 89
imp 36143 89
imp 35541 36144
imp 36145 89
imp 36146 89
imp 35540 36147
imp 36148 89
imp 36149 89
imp 35945 36150
imp 36151 89
imp 36152 89
imp 36002 36153
imp 36154 89
imp 36155 89
imp 36058 36156
imp 36157 89
imp 36158 89
imp 36127 36159
imp 36160 89
imp 36126 36161
all 36162
all 36163
all 36164
+ 19554 273
* 36166 36166
+ 36167 19554
+ 271 36168
* 36169 36169
+ 36170 271
+ 282 282
* 36172 36172
+ 36173 282
+ 16428 36174
* 36175 36175
+ 36176 16428
+ 36171 36177
* 36178 36178
+ 36179 36171
+ 291 36180
* 36181 36181
+ 36182 291
+ 550 235
* 36184 36184
+ 36185 550
+ 36186 298
* 36187 36187
+ 36188 36186
+ 1802 36189
* 36190 36190
+ 36191 1802
= 36183 36192
= 271 529
= 19554 138
= 16428 17
imp 21582 309
imp 36197 89
imp 36198 89
imp 36196 36199
imp 36200 89
imp 36201 89
imp 305 36202
imp 36203 89
imp 36204 89
imp 36195 36205
imp 36206 89
imp 36207 89
imp 26257 36208
imp 36209 89
imp 36210 89
imp 35540 36211
imp 36212 89
imp 36213 89
imp 35945 36214
imp 36215 89
imp 36216 89
imp 36002 36217
imp 36218 89
imp 36219 89
imp 36058 36220
imp 36221 89
imp 36222 89
imp 36127 36223
imp 36224 89
imp 36225 89
imp 36194 36226
imp 36227 89
imp 36193 36228
all 36229
all 36230
all 36231
all 36232
+ 19494 272
* 36234 36234
+ 36235 19494
+ 370 36236
* 36237 36237
+ 36238 370
+ 16511 2130
* 36240 36240
+ 36241 16511
+ 36239 36242
* 36243 36243
+ 36244 36239
+ 2080 36245
* 36246 36246
+ 36247 2080
+ 7059 301
* 36249 36249
+ 36250 7059
= 36248 36251
= 370 528
= 19494 138
= 16511 17
imp 307 21671
imp 36256 89
imp 36257 89
imp 36255 36258
imp 36259 89
imp 36260 89
imp 21668 36261
imp 36262 89
imp 36263 89
imp 36254 36264
imp 36265 89
imp 36266 89
imp 21666 36267
imp 36268 89
imp 36269 89
imp 35945 36270
imp 36271 89
imp 36272 89
imp 36002 36273
imp 36274 89
imp 36275 89
imp 36058 36276
imp 36277 89
imp 36278 89
imp 36127 36279
imp 36280 89
imp 36281 89
imp 36194 36282
imp 36283 89
imp 36284 89
imp 36253 36285
imp 36286 89
imp 36252 36287
all 36288
all 36289
all 36290
all 36291
all 36292
+ 540 282
* 36294 36294
+ 36295 540
+ 530 36296
* 36297 36297
+ 36298 530
+ 7169 36299
* 36300 36300
+ 36301 7169
+ 36302 301
* 36303 36303
+ 36304 36302
= 407 36305
= 369 521
= 280 282
= 387 138
= 395 17
imp 21670 21732
imp 36311 89
imp 36312 89
imp 36310 36313
imp 36314 89
imp 36315 89
imp 21729 36316
imp 36317 89
imp 36318 89
imp 36309 36319
imp 36320 89
imp 36321 89
imp 21727 36322
imp 36323 89
imp 36324 89
imp 36308 36325
imp 36326 89
imp 36327 89
imp 36058 36328
imp 36329 89
imp 36330 89
imp 36127 36331
imp 36332 89
imp 36333 89
imp 36194 36334
imp 36335 89
imp 36336 89
imp 36253 36337
imp 36338 89
imp 36339 89
imp 36307 36340
imp 36341 89
imp 36306 36342
all 36343
all 36344
all 36345
all 36346
all 36347
all 36348
+ 17831 370
* 36350 36350
+ 36351 17831
+ 479 36352
* 36353 36353
+ 36354 479
+ 17829 33107
* 36356 36356
+ 36357 17829
+ 36355 36358
* 36359 36359
+ 36360 36355
+ 7252 36361
* 36362 36362
+ 36363 7252
+ 529 285
* 36365 36365
+ 36366 529
+ 1900 36367
* 36368 36368
+ 36369 1900
+ 36370 301
* 36371 36371
+ 36372 36370
= 36364 36373
= 479 520
= 272 281
= 273 282
= 17831 138
= 17829 17
imp 21731 21792
imp 36380 89
imp 36381 89
imp 36379 36382
imp 36383 89
imp 36384 89
imp 21789 36385
imp 36386 89
imp 36387 89
imp 36378 36388
imp 36389 89
imp 36390 89
imp 21787 36391
imp 36392 89
imp 36393 89
imp 36377 36394
imp 36395 89
imp 36396 89
imp 36376 36397
imp 36398 89
imp 36399 89
imp 36194 36400
imp 36401 89
imp 36402 89
imp 36253 36403
imp 36404 89
imp 36405 89
imp 36307 36406
imp 36407 89
imp 36408 89
imp 36375 36409
imp 36410 89
imp 36374 36411
all 36412
all 36413
all 36414
all 36415
all 36416
all 36417
all 36418
+ 28038 479
+ 36420 369
* 36421 36421
+ 36422 36420
+ 580 36423
* 36424 36424
+ 36425 580
+ 2656 370
+ 36427 19728
* 36428 36428
+ 36429 36427
+ 36426 36430
* 36431 36431
+ 36432 36426
+ 7354 36433
* 36434 36434
+ 36435 7354
+ 527 288
* 36437 36437
+ 36438 527
+ 36439 301
* 36440 36440
+ 36441 36439
= 36436 36442
= 580 519
= 370 280
= 271 281
= 272 282
= 36420 138
= 36427 17
imp 9545 9540
imp 36450 89
imp 36451 89
imp 36449 36452
imp 36453 89
imp 36454 89
imp 21857 36455
imp 36456 89
imp 36457 89
imp 36448 36458
imp 36459 89
imp 36460 89
imp 21855 36461
imp 36462 89
imp 36463 89
imp 36447 36464
imp 36465 89
imp 36466 89
imp 36446 36467
imp 36468 89
imp 36469 89
imp 36445 36470
imp 36471 89
imp 36472 89
imp 36307 36473
imp 36474 89
imp 36475 89
imp 36375 36476
imp 36477 89
imp 36478 89
imp 36444 36479
imp 36480 89
imp 36443 36481
all 36482
all 36483
all 36484
all 36485
all 36486
all 36487
all 36488
all 36489
+ 19608 479
* 36491 36491
+ 36492 19608
+ 551 36493
* 36494 36494
+ 36495 551
+ 20592 369
+ 36497 19787
* 36498 36498
+ 36499 36497
+ 36496 36500
* 36501 36501
+ 36502 36496
+ 2785 36503
* 36504 36504
+ 36505 2785
+ 519 273
* 36507 36507
+ 36508 519
+ 7494 36509
* 36510 36510
+ 36511 7494
+ 36512 288
* 36513 36513
+ 36514 36512
+ 36515 301
* 36516 36516
+ 36517 36515
= 36506 36518
= 551 7494
= 479 273
= 369 280
= 370 281
= 271 282
= 19608 138
= 36497 17
imp 9556 9547
imp 36527 89
imp 36528 89
imp 36526 36529
imp 36530 89
imp 36531 89
imp 21919 36532
imp 36533 89
imp 36534 89
imp 36525 36535
imp 36536 89
imp 36537 89
imp 21917 36538
imp 36539 89
imp 36540 89
imp 36524 36541
imp 36542 89
imp 36543 89
imp 36523 36544
imp 36545 89
imp 36546 89
imp 36522 36547
imp 36548 89
imp 36549 89
imp 36521 36550
imp 36551 89
imp 36552 89
imp 36444 36553
imp 36554 89
imp 36555 89
imp 36520 36556
imp 36557 89
imp 36519 36558
all 36559
all 36560
all 36561
all 36562
all 36563
all 36564
all 36565
all 36566
all 36567
* 550 271
+ 36569 551
+ 36570 580
* 36571 36571
+ 36572 36570
+ 550 36573
* 36574 36574
+ 36575 550
+ 20622 479
+ 36577 32163
* 36578 36578
+ 36579 36577
+ 36576 36580
* 36581 36581
+ 36582 36576
+ 1817 36583
* 36584 36584
+ 36585 1817
+ 7606 276
* 36587 36587
+ 36588 7606
+ 36589 288
* 36590 36590
+ 36591 36589
+ 36592 301
* 36593 36593
+ 36594 36592
= 36586 36595
= 550 7606
= 551 272
= 580 273
= 36570 138
= 36577 17
imp 9359 1837
imp 36602 89
imp 36603 89
imp 36601 36604
imp 36605 89
imp 36606 89
imp 1833 36607
imp 36608 89
imp 36609 89
imp 36600 36610
imp 36611 89
imp 36612 89
imp 1831 36613
imp 36614 89
imp 36615 89
imp 9149 36616
imp 36617 89
imp 36618 89
imp 9150 36619
imp 36620 89
imp 36621 89
imp 9497 36622
imp 36623 89
imp 36624 89
imp 36599 36625
imp 36626 89
imp 36627 89
imp 36598 36628
imp 36629 89
imp 36630 89
imp 36597 36631
imp 36632 89
imp 36596 36633
all 36634
all 36635
all 36636
all 36637
all 36638
all 36639
all 36640
all 36641
all 36642
all 36643
+ 16174 551
* 36645 36645
+ 36646 16174
+ 549 36647
* 36648 36648
+ 36649 549
+ 16172 19611
* 36651 36651
+ 36652 16172
+ 36650 36653
* 36654 36654
+ 36655 36650
+ 2065 36656
* 36657 36657
+ 36658 2065
= 36659 1823
= 549 271
= 550 272
= 551 273
= 580 280
= 479 281
= 16174 138
= 16172 17
imp 1835 9453
imp 36668 89
imp 36669 89
imp 36667 36670
imp 36671 89
imp 36672 89
imp 21982 36673
imp 36674 89
imp 36675 89
imp 36666 36676
imp 36677 89
imp 36678 89
imp 21980 36679
imp 36680 89
imp 36681 89
imp 21665 36682
imp 36683 89
imp 36684 89
imp 36665 36685
imp 36686 89
imp 36687 89
imp 36664 36688
imp 36689 89
imp 36690 89
imp 36663 36691
imp 36692 89
imp 36693 89
imp 36662 36694
imp 36695 89
imp 36696 89
imp 36661 36697
imp 36698 89
imp 36660 36699
all 36700
all 36701
all 36702
all 36703
all 36704
all 36705
all 36706
all 36707
all 36708
all 36709
all 36710
+ 16265 550
* 36712 36712
+ 36713 16265
+ 542 36714
* 36715 36715
+ 36716 542
+ 16263 17701
* 36718 36718
+ 36719 16263
+ 36717 36720
* 36721 36721
+ 36722 36717
+ 7175 36723
* 36724 36724
+ 36725 7175
= 36726 1823
= 542 271
= 549 272
= 550 273
= 551 280
= 16265 138
= 16263 17
imp 36733 21986
imp 36734 89
imp 36735 89
imp 22047 36736
imp 36737 89
imp 36738 89
imp 36732 36739
imp 36740 89
imp 36741 89
imp 22045 36742
imp 36743 89
imp 36744 89
imp 21726 36745
imp 36746 89
imp 36747 89
imp 21725 36748
imp 36749 89
imp 36750 89
imp 36731 36751
imp 36752 89
imp 36753 89
imp 36730 36754
imp 36755 89
imp 36756 89
imp 36729 36757
imp 36758 89
imp 36759 89
imp 36728 36760
imp 36761 89
imp 36727 36762
all 36763
all 36764
all 36765
all 36766
all 36767
all 36768
all 36769
all 36770
all 36771
all 36772
all 36773
all 36774
+ 16356 549
* 36776 36776
+ 36777 16356
+ 541 36778
* 36779 36779
+ 36780 541
+ 16354 1811
* 36782 36782
+ 36783 16354
+ 36781 36784
* 36785 36785
+ 36786 36781
+ 1906 36787
* 36788 36788
+ 36789 1906
= 36790 1823
= 541 271
= 542 272
= 549 273
= 16356 138
= 16354 17
imp 36796 1840
imp 36797 89
imp 36798 89
imp 22107 36799
imp 36800 89
imp 36801 89
imp 36795 36802
imp 36803 89
imp 36804 89
imp 22105 36805
imp 36806 89
imp 36807 89
imp 21786 36808
imp 36809 89
imp 36810 89
imp 21785 36811
imp 36812 89
imp 36813 89
imp 21784 36814
imp 36815 89
imp 36816 89
imp 36794 36817
imp 36818 89
imp 36819 89
imp 36793 36820
imp 36821 89
imp 36822 89
imp 36792 36823
imp 36824 89
imp 36791 36825
all 36826
all 36827
all 36828
all 36829
all 36830
all 36831
all 36832
all 36833
all 36834
all 36835
all 36836
all 36837
all 36838
+ 16442 542
* 36840 36840
+ 36841 16442
+ 540 36842
* 36843 36843
+ 36844 540
+ 36845 1814
* 36846 36846
+ 36847 36845
+ 560 36848
* 36849 36849
+ 36850 560
= 36851 1823
= 540 271
= 541 272
= 16442 138
= 542 123
imp 36856 1843
imp 36857 89
imp 36858 89
imp 36855 36859
imp 36860 89
imp 36861 89
imp 22168 36862
imp 36863 89
imp 36864 89
imp 21854 36865
imp 36866 89
imp 36867 89
imp 21853 36868
imp 36869 89
imp 36870 89
imp 21852 36871
imp 36872 89
imp 36873 89
imp 21851 36874
imp 36875 89
imp 36876 89
imp 36854 36877
imp 36878 89
imp 36879 89
imp 36853 36880
imp 36881 89
imp 36852 36882
all 36883
all 36884
all 36885
all 36886
all 36887
all 36888
all 36889
all 36890
all 36891
all 36892
all 36893
all 36894
all 36895
all 36896
* 530 551
+ 36898 540
+ 36899 580
* 36900 36900
+ 36901 36899
+ 530 36902
* 36903 36903
+ 36904 530
+ 36905 1814
* 36906 36906
+ 36907 36905
+ 2949 36908
* 36909 36909
+ 36910 2949
= 36911 1823
= 530 271
= 36899 138
imp 36914 1846
imp 36915 89
imp 36916 89
imp 22225 36917
imp 36918 89
imp 36919 89
imp 21916 36920
imp 36921 89
imp 36922 89
imp 21915 36923
imp 36924 89
imp 36925 89
imp 21914 36926
imp 36927 89
imp 36928 89
imp 21913 36929
imp 36930 89
imp 36931 89
imp 21912 36932
imp 36933 89
imp 36934 89
imp 36913 36935
imp 36936 89
imp 36912 36937
all 36938
all 36939
all 36940
all 36941
all 36942
all 36943
all 36944
all 36945
all 36946
all 36947
all 36948
all 36949
all 36950
all 36951
all 36952
+ 529 1805
* 36954 36954
+ 36955 529
+ 36956 1814
* 36957 36957
+ 36958 36956
+ 1802 36959
* 36960 36960
+ 36961 1802
= 36962 1823
= 529 292
imp 36964 1849
imp 36965 89
imp 36966 89
imp 1830 36967
imp 36968 89
imp 36969 89
imp 1829 36970
imp 36971 89
imp 36972 89
imp 1828 36973
imp 36974 89
imp 36975 89
imp 1827 36976
imp 36977 89
imp 36978 89
imp 1826 36979
imp 36980 89
imp 36981 89
imp 1825 36982
imp 36983 89
imp 36963 36984
all 36985
all 36986
all 36987
all 36988
all 36989
all 36990
all 36991
all 36992
all 36993
all 36994
all 36995
all 36996
all 36997
all 36998
all 36999
all 37000
+ 7059 1817
* 37002 37002
+ 37003 7059
= 37004 1823
imp 21979 1852
imp 37006 89
imp 37007 89
imp 21978 37008
imp 37009 89
imp 37010 89
imp 21977 37011
imp 37012 89
imp 37013 89
imp 21976 37014
imp 37015 89
imp 37016 89
imp 21975 37017
imp 37018 89
imp 37019 89
imp 21974 37020
imp 37021 89
imp 37005 37022
all 37023
all 37024
all 37025
all 37026
all 37027
all 37028
all 37029
all 37030
all 37031
all 37032
all 37033
all 37034
all 37035
all 37036
all 37037
all 37038
all 37039
+ 540 549
* 37041 37041
+ 37042 540
+ 530 37043
* 37044 37044
+ 37045 530
+ 7169 37046
* 37047 37047
+ 37048 7169
+ 37049 1817
* 37050 37050
+ 37051 37049
= 37052 1823
imp 22043 1855
imp 37054 89
imp 37055 89
imp 22042 37056
imp 37057 89
imp 37058 89
imp 22041 37059
imp 37060 89
imp 37061 89
imp 22040 37062
imp 37063 89
imp 37064 89
imp 22039 37065
imp 37066 89
imp 37053 37067
all 37068
all 37069
all 37070
all 37071
all 37072
all 37073
all 37074
all 37075
all 37076
all 37077
all 37078
all 37079
all 37080
all 37081
all 37082
all 37083
all 37084
all 37085
+ 529 1796
* 37087 37087
+ 37088 529
+ 1900 37089
* 37090 37090
+ 37091 1900
+ 37092 1817
* 37093 37093
+ 37094 37092
= 37095 1823
imp 22102 1858
imp 37097 89
imp 37098 89
imp 22101 37099
imp 37100 89
imp 37101 89
imp 22100 37102
imp 37103 89
imp 37104 89
imp 22099 37105
imp 37106 89
imp 37096 37107
all 37108
all 37109
all 37110
all 37111
all 37112
all 37113
all 37114
all 37115
all 37116
all 37117
all 37118
all 37119
all 37120
all 37121
all 37122
all 37123
all 37124
all 37125
all 37126
+ 527 1799
* 37128 37128
+ 37129 527
+ 37130 1817
* 37131 37131
+ 37132 37130
= 37133 1823
imp 22164 1861
imp 37135 89
imp 37136 89
imp 22163 37137
imp 37138 89
imp 37139 89
imp 22162 37140
imp 37141 89
imp 37134 37142
all 37143
all 37144
all 37145
all 37146
all 37147
all 37148
all 37149
all 37150
all 37151
all 37152
all 37153
all 37154
all 37155
all 37156
all 37157
all 37158
all 37159
all 37160
all 37161
all 37162
+ 519 540
* 37164 37164
+ 37165 519
+ 7494 37166
* 37167 37167
+ 37168 7494
+ 37169 1799
* 37170 37170
+ 37171 37169
+ 37172 1817
* 37173 37173
+ 37174 37172
= 37175 1823
imp 22220 1864
imp 37177 89
imp 37178 89
imp 22219 37179
imp 37180 89
imp 37176 37181
all 37182
all 37183
all 37184
all 37185
all 37186
all 37187
all 37188
all 37189
all 37190
all 37191
all 37192
all 37193
all 37194
all 37195
all 37196
all 37197
all 37198
all 37199
all 37200
all 37201
all 37202
+ 7606 1790
* 37204 37204
+ 37205 7606
+ 37206 1799
* 37207 37207
+ 37208 37206
+ 37209 1817
* 37210 37210
+ 37211 37209
= 37212 1823
imp 22267 1867
imp 37214 89
imp 37213 37215
all 37216
all 37217
all 37218
all 37219
all 37220
all 37221
all 37222
all 37223
all 37224
all 37225
all 37226
all 37227
all 37228
all 37229
all 37230
all 37231
all 37232
all 37233
all 37234
all 37235
all 37236
all 37237
spec 1893 282 3273
spec 37238 292 37239
spec 37203 138 37240
spec 37163 123 37241
spec 37127 17 37242
spec 37086 5 37243
spec 37040 282 37244
spec 37001 421 37245
spec 36953 138 37246
spec 36897 429 37247
spec 36839 5 37248
spec 36775 5 37249
spec 36711 549 37250
spec 36644 550 37251
spec 36568 551 37252
spec 36490 580 37253
spec 36419 479 37254
spec 36349 369 37255
spec 36293 370 37256
spec 36233 271 37257
spec 36165 272 37258
spec 36095 273 37259
spec 36038 280 37260
spec 35982 281 37261
= 1 21713
refl 2083
law 37264
subst 37263 2083 441 3273 37265
mp 35931 37262 37266
mp 35583 35930 37267
intro 37268
mp 368 37269 28877
intro 37270
mp 362 37271 28885
intro 37272
mp 2085 3273 28890
intro 37274
dne 37275
mp 445 37273 37276
intro 37277
mp 2084 3273 3273
intro 37279
intro 37280
mp 2085 3273 37281
intro 37282
dne 37283
mp 2084 37278 37284
intro 37285
mp 2086 37286 3273
mp 35539 3273 37287
intro 37288
gen 37289
mp 2088 3273 37290
intro 37291
dne 37292
mp 35532 3273 37293
intro 37294
gen 37295
mp 2091 3273 37296
intro 37297
dne 37298
mp 35525 3273 37299
intro 37300
gen 37301
mp 2094 3273 37302
intro 37303
dne 37304
mp 35518 3273 37305
intro 37306
gen 37307
mp 2097 3273 37308
intro 37309
dne 37310
mp 35517 3273 37311
intro 37312
gen 37313
mp 2100 3273 37314
intro 37315
dne 37316
mp 35516 3273 37317
intro 37318
gen 37319
mp 2103 3273 37320
intro 37321
dne 37322
mp 35491 3273 37323
intro 37324
gen 37325
mp 2106 3273 37326
intro 37327
dne 37328
intro 37329
gen 37330
gen 37331
gen 37332
gen 37333
gen 37334
gen 37335
gen 37336
gen 37337
gen 37338
gen 37339
gen 37340
gen 37341
mp 2156 35466 37342
intro 37343
= 292 204
imp 37345 89
all 37346
spec 1091 138 3273
= 337 775
imp 37349 89
all 37350
imp 37351 89
= 337 923
imp 37353 89
all 37354
imp 37355 89
= 924 5
imp 37357 89
all 37358
imp 37359 89
imp 37360 518
imp 37356 37361
spec 9053 179 9054
spec 37362 138 37363
= 2 123
imp 37365 89
all 37366
imp 37367 89
imp 102 983
spec 186 0 3273
spec 37369 17 37370
spec 102 17 3273
mp 37368 37371 37372
mp 37352 37364 37373
mp 2032 3273 3273
intro 37375
intro 37376
mp 2037 3273 37377
intro 37378
dne 37379
mp 2032 37374 37380
mp 2599 37348 37381
= 138 17
imp 261 89
imp 37383 37384
imp 37385 89
= 924 6
imp 37387 89
all 37388
imp 37389 89
* 204 138
+ 37391 123
= 37392 282
imp 37393 89
imp 37390 37394
imp 37395 89
* 204 17
+ 37397 5
= 37398 282
imp 37399 89
imp 184 37400
imp 37401 89
= 124 292
imp 37403 89
all 37404
imp 37405 89
= 3900 123
imp 37407 89
all 37408
imp 37409 89
= 3889 5
imp 37411 89
all 37412
imp 37413 89
imp 15902 21583
imp 37414 37415
spec 225 138 3273
spec 37416 17 37417
= 776 179
imp 37419 89
all 37420
imp 37421 89
* 6 123
+ 37423 17
= 37424 281
+ 58 138
= 37426 281
imp 37427 1113
imp 37425 37428
imp 37422 37429
= 924 775
imp 37431 89
all 37432
imp 37433 89
* 179 5
+ 37435 123
= 37436 280
+ 20358 292
= 37438 280
imp 37439 215
imp 37437 37440
imp 37434 37441
all 37442
= 1490 923
imp 37444 89
all 37445
imp 37446 89
+ 937 138
= 37448 273
= 1325 273
imp 37450 215
imp 37449 37451
imp 37447 37452
all 37453
all 37454
= 1307 272
= 1310 272
imp 37457 215
imp 37456 37458
imp 1305 37459
all 37460
all 37461
all 37462
= 1307 271
= 1310 271
imp 37465 215
imp 37464 37466
imp 1305 37467
all 37468
all 37469
all 37470
all 37471
spec 1319 282 3273
spec 37472 1 37473
spec 37463 5 37474
spec 37455 123 37475
spec 37443 17 37476
spec 37430 138 37477
mp 184 37478 3273
mp 37399 37479 3273
mp 37393 37480 3273
mp 37410 37418 37481
= 1490 179
imp 37483 89
all 37484
imp 37485 89
* 6 292
+ 37487 138
= 37488 281
+ 58 17
= 37490 281
imp 37491 15902
imp 37489 37492
imp 37486 37493
= 1518 775
imp 37495 89
all 37496
imp 37497 89
+ 37435 292
= 37499 280
+ 20358 123
= 37501 280
imp 37502 215
imp 37500 37503
imp 37498 37504
all 37505
= 29811 923
imp 37507 89
all 37508
imp 37509 89
+ 937 282
= 37511 273
imp 37512 37451
imp 37510 37513
all 37514
all 37515
spec 37463 123 37474
spec 37516 5 37517
spec 37506 138 37518
spec 37494 17 37519
mp 37390 37520 3273
mp 37393 37521 3273
mp 37399 37522 3273
mp 37406 37482 37523
mp 37383 3273 37524
+ 37391 5
= 37392 37526
= 3372 42
imp 37528 37383
spec 35180 5 35181
spec 37529 37391 37530
= 37488 1
= 37424 37490
subst 35710 138 17 37524 35712
refl 37398
law 37535
subst 37533 17 138 37534 37536
= 1 37424
subst 37538 37398 282 3273 37536
subst 6312 37398 37526 37537 37539
subst 37532 282 37526 37540 3273
mp 37527 37531 37541
mp 261 37525 37542
intro 37543
intro 37544
mp 37399 3273 3273
intro 37546
intro 37547
mp 37401 3273 37548
intro 37549
dne 37550
mp 37399 37545 37551
intro 37552
mp 184 3273 3273
intro 37554
intro 37555
mp 37401 3273 37556
intro 37557
dne 37558
mp 184 37553 37559
intro 37560
+ 3327 17
= 37562 281
imp 37563 89
imp 12193 37564
imp 37565 89
subst 37566 292 204 3273 3273
mp 37402 37561 37567
intro 37568
mp 37393 3273 3273
intro 37570
intro 37571
mp 37395 3273 37572
intro 37573
dne 37574
mp 37393 37569 37575
intro 37576
mp 37390 3273 3273
intro 37578
intro 37579
mp 37395 3273 37580
intro 37581
dne 37582
mp 37390 37577 37583
intro 37584
= 1490 5
imp 37586 89
all 37587
imp 37588 89
+ 3867 138
= 37590 281
imp 37591 89
imp 37589 37592
imp 37593 89
subst 37594 292 204 3273 3273
mp 37396 37585 37595
mp 37386 3273 37596
intro 37597
gen 37598
mp 37347 37382 37599
intro 37600
dne 37601
intro 37602
intro 37603
gen 37604
gen 37605
gen 37606
gen 37607
gen 37608
gen 37609
mp 2056 37344 37610
intro 37611
+ 369 26894
* 37613 37613
+ 37614 369
+ 621 37615
* 37616 37616
+ 37617 621
* 10864 10864
+ 37619 272
+ 580 37620
* 37621 37621
+ 37622 580
+ 37618 37623
* 37624 37624
+ 37625 37618
+ 273 17851
* 37627 37627
+ 37628 273
+ 9989 37629
* 37630 37630
+ 37631 9989
+ 37626 37632
* 37633 37633
+ 37634 37626
= 123 37635
imp 37636 89
imp 518 37637
imp 37638 89
imp 37639 89
imp 26996 37640
imp 37641 89
imp 37642 89
all 37643
imp 37644 89
imp 37645 89
all 37646
imp 37647 89
+ 479 26901
* 37649 37649
+ 37650 479
+ 1968 37651
* 37652 37652
+ 37653 1968
* 11000 11000
+ 37655 271
+ 551 37656
* 37657 37657
+ 37658 551
+ 37654 37659
* 37660 37660
+ 37661 37654
+ 37662 17515
* 37663 37663
+ 37664 37662
= 138 37665
imp 37666 89
imp 518 37667
imp 37668 89
imp 37669 89
imp 17984 37670
imp 37671 89
imp 37672 89
all 37673
imp 37674 89
imp 37675 89
all 37676
imp 37677 89
+ 580 12002
* 37679 37679
+ 37680 580
+ 26894 37681
* 37682 37682
+ 37683 26894
* 11147 11147
+ 37685 370
+ 550 37686
* 37687 37687
+ 37688 550
+ 37684 37689
* 37690 37690
+ 37691 37684
+ 37692 17471
* 37693 37693
+ 37694 37692
= 292 37695
imp 37696 89
imp 518 37697
imp 37698 89
imp 37699 89
imp 18064 37700
imp 37701 89
imp 37702 89
all 37703
imp 37704 89
imp 37705 89
all 37706
imp 37707 89
= 282 33293
imp 37709 89
imp 518 37710
imp 37711 89
imp 37712 89
imp 18165 37713
imp 37714 89
imp 37715 89
all 37716
imp 37717 89
imp 37718 89
all 37719
imp 37720 89
= 281 30445
imp 37722 89
imp 518 37723
imp 37724 89
imp 37725 89
imp 9111 37726
imp 37727 89
imp 37728 89
all 37729
imp 37730 89
imp 37731 89
all 37732
imp 37733 89
= 280 30470
imp 37735 89
imp 518 37736
imp 37737 89
imp 37738 89
imp 18332 37739
imp 37740 89
imp 37741 89
all 37742
imp 37743 89
imp 37744 89
all 37745
imp 37746 89
+ 30551 9406
* 37748 37748
+ 37749 30551
= 273 37750
imp 37751 89
imp 518 37752
imp 37753 89
imp 37754 89
imp 12278 37755
imp 37756 89
imp 37757 89
all 37758
imp 37759 89
imp 37760 89
all 37761
imp 37762 89
+ 30647 10121
* 37764 37764
+ 37765 30647
= 272 37766
imp 37767 89
imp 518 37768
imp 37769 89
imp 37770 89
imp 12345 37771
imp 37772 89
imp 37773 89
all 37774
imp 37775 89
imp 37776 89
all 37777
imp 37778 89
+ 30738 10274
* 37780 37780
+ 37781 30738
= 271 37782
imp 37783 89
imp 518 37784
imp 37785 89
imp 37786 89
imp 12471 37787
imp 37788 89
imp 37789 89
all 37790
imp 37791 89
imp 37792 89
all 37793
imp 37794 89
+ 30839 9656
* 37796 37796
+ 37797 30839
= 370 37798
imp 37799 89
imp 518 37800
imp 37801 89
imp 37802 89
imp 12589 37803
imp 37804 89
imp 37805 89
all 37806
imp 37807 89
imp 37808 89
all 37809
imp 37810 89
+ 30943 9760
* 37812 37812
+ 37813 30943
= 369 37814
imp 37815 89
imp 518 37816
imp 37817 89
imp 37818 89
imp 12709 37819
imp 37820 89
imp 37821 89
all 37822
imp 37823 89
imp 37824 89
all 37825
imp 37826 89
+ 31036 9906
* 37828 37828
+ 37829 31036
= 479 37830
imp 37831 89
imp 518 37832
imp 37833 89
imp 37834 89
imp 12839 37835
imp 37836 89
imp 37837 89
all 37838
imp 37839 89
imp 37840 89
all 37841
imp 37842 89
* 7855 7855
+ 37844 530
+ 519 37845
* 37846 37846
+ 37847 519
+ 31126 37848
* 37849 37849
+ 37850 31126
+ 37851 614
* 37852 37852
+ 37853 37851
= 580 37854
imp 37855 89
imp 518 37856
imp 37857 89
imp 37858 89
imp 12961 37859
imp 37860 89
imp 37861 89
all 37862
imp 37863 89
imp 37864 89
all 37865
imp 37866 89
* 7976 7976
+ 37868 529
+ 7494 37869
* 37870 37870
+ 37871 7494
+ 31222 37872
* 37873 37873
+ 37874 31222
+ 37875 10182
* 37876 37876
+ 37877 37875
= 551 37878
imp 37879 89
imp 518 37880
imp 37881 89
imp 37882 89
imp 24818 37883
imp 37884 89
imp 37885 89
all 37886
imp 37887 89
imp 37888 89
all 37889
imp 37890 89
= 123 551
imp 26012 89
imp 37892 37893
imp 37894 89
imp 37895 89
imp 24092 37896
imp 37897 89
imp 37898 89
imp 26009 37899
imp 37900 89
imp 37901 89
imp 26063 37902
imp 37903 89
imp 37904 89
imp 24089 37905
imp 37906 89
imp 37907 89
imp 26006 37908
imp 37909 89
imp 37910 89
imp 26060 37911
imp 37912 89
imp 37913 89
imp 24084 37914
imp 37915 89
imp 37916 89
imp 26003 37917
imp 37918 89
imp 37919 89
imp 26057 37920
imp 37921 89
imp 37922 89
imp 26124 37923
imp 37924 89
+ 12076 1
= 37926 529
imp 37927 89
imp 12955 37928
imp 37929 89
* 521 17
+ 37931 528
* 519 17
+ 37933 520
+ 521 37934
* 37935 37935
+ 37936 521
+ 37932 37937
* 37938 37938
+ 37939 37932
+ 37940 37848
* 37941 37941
+ 37942 37940
+ 37943 614
* 37944 37944
+ 37945 37943
= 580 37946
imp 37947 89
imp 518 37948
imp 37949 89
imp 37950 89
imp 37930 37951
imp 37952 89
imp 37953 89
all 37954
imp 37955 89
spec 37889 5 3273
spec 37954 1 3273
+ 3887 5
= 37959 529
imp 37960 89
imp 197 37961
imp 37962 89
= 180 272
imp 37964 89
all 37965
imp 37966 89
+ 4482 5
= 37968 1
imp 37969 89
imp 37967 37970
imp 37971 89
= 37968 272
imp 37973 89
imp 37967 37974
imp 37975 89
subst 37976 369 520 3273 3273
subst 37976 370 521 3273 37977
subst 37976 271 528 3273 37978
subst 37976 272 529 3273 37979
subst 37972 273 530 3273 37980
subst 37963 280 540 3273 37981
mp 12839 3273 37982
+ 530 5
* 37984 37984
+ 37985 530
+ 519 37986
* 37987 37987
+ 37988 519
+ 37940 37989
* 37990 37990
+ 37991 37940
+ 1 550
* 37993 37993
+ 37994 1
+ 540 37995
* 37996 37996
+ 37997 540
+ 605 37998
* 37999 37999
+ 38000 605
+ 37992 38001
* 38002 38002
+ 38003 37992
= 580 38004
+ 540 9537
* 38006 38006
+ 38007 540
+ 605 38008
* 38009 38009
+ 38010 605
+ 37992 38011
* 38012 38012
+ 38013 37992
= 580 38014
+ 1 602
* 38016 38016
+ 38017 1
+ 540 1992
* 38019 38019
+ 38020 540
+ 38018 38021
* 38022 38022
+ 38023 38018
+ 37992 38024
* 38025 38025
+ 38026 37992
= 580 38027
+ 1 541
* 38029 38029
+ 38030 1
+ 292 38031
* 38032 38032
+ 38033 292
+ 38034 38021
* 38035 38035
+ 38036 38034
+ 37992 38037
* 38038 38038
+ 38039 37992
= 580 38040
+ 292 9450
* 38042 38042
+ 38043 292
+ 38044 38021
* 38045 38045
+ 38046 38044
+ 37992 38047
* 38048 38048
+ 38049 37992
= 580 38050
+ 1 1992
* 38052 38052
+ 38053 1
+ 1989 38054
* 38055 38055
+ 38056 1989
+ 37992 38057
* 38058 38058
+ 38059 37992
= 580 38060
* 13 13
+ 38062 1
+ 519 38063
* 38064 38064
+ 38065 519
+ 37940 38066
* 38067 38067
+ 38068 37940
+ 38069 1998
* 38070 38070
+ 38071 38069
= 580 38072
+ 273 5
* 38074 38074
+ 38075 273
+ 519 38076
* 38077 38077
+ 38078 519
+ 37940 38079
* 38080 38080
+ 38081 37940
+ 38082 1998
* 38083 38083
+ 38084 38082
= 580 38085
+ 37931 1
+ 38087 37937
* 38088 38088
+ 38089 38087
+ 38090 38079
* 38091 38091
+ 38092 38090
+ 38093 1998
* 38094 38094
+ 38095 38093
= 580 38096
+ 3887 271
+ 1 37934
* 38099 38099
+ 38100 1
+ 38098 38101
* 38102 38102
+ 38103 38098
+ 38104 38079
* 38105 38105
+ 38106 38104
+ 38107 1998
* 38108 38108
+ 38109 38107
= 580 38110
+ 37933 1
+ 370 38112
* 38113 38113
+ 38114 370
+ 26885 38115
* 38116 38116
+ 38117 26885
+ 38118 38079
* 38119 38119
+ 38120 38118
+ 38121 1998
* 38122 38122
+ 38123 38121
= 580 38124
+ 3887 369
+ 370 38126
* 38127 38127
+ 38128 370
+ 26885 38129
* 38130 38130
+ 38131 26885
+ 1 38076
* 38133 38133
+ 38134 1
+ 38132 38135
* 38136 38136
+ 38137 38132
+ 38138 1998
* 38139 38139
+ 38140 38138
= 580 38141
subst 38142 369 520 3273 3273
subst 38125 370 521 3273 38143
subst 38111 271 528 3273 38144
subst 38097 272 529 3273 38145
subst 38086 273 530 3273 38146
subst 38073 280 540 3273 38147
subst 38061 281 541 3273 38148
subst 38051 282 542 3273 38149
subst 38041 292 549 3273 38150
subst 38028 138 550 3273 38151
subst 38015 123 551 3273 38152
subst 38005 17 580 3273 38153
mp 37831 16027 38154
intro 38155
mp 37834 37983 38156
intro 38157
mp 37837 37958 38158
intro 38159
mp 37956 37957 38160
intro 38161
intro 38162
mp 26012 3273 3273
intro 38164
intro 38165
mp 37894 3273 38166
intro 38167
dne 38168
mp 26012 38163 38169
intro 38170
mp 37892 3273 3273
intro 38172
intro 38173
mp 37894 3273 38174
intro 38175
dne 38176
mp 37892 38171 38177
intro 38178
mp 37895 3273 3273
intro 38180
intro 38181
mp 37897 3273 38182
intro 38183
dne 38184
mp 37895 38179 38185
intro 38186
mp 37897 3273 25838
intro 38188
dne 38189
mp 24092 38187 38190
intro 38191
mp 37898 3273 3273
intro 38193
intro 38194
mp 37900 3273 38195
intro 38196
dne 38197
mp 37898 38192 38198
intro 38199
mp 26009 3273 3273
intro 38201
intro 38202
mp 37900 3273 38203
intro 38204
dne 38205
mp 26009 38200 38206
intro 38207
mp 37901 3273 3273
intro 38209
intro 38210
mp 37903 3273 38211
intro 38212
dne 38213
mp 37901 38208 38214
intro 38215
mp 26063 3273 3273
intro 38217
intro 38218
mp 37903 3273 38219
intro 38220
dne 38221
mp 26063 38216 38222
intro 38223
mp 37904 3273 3273
intro 38225
intro 38226
mp 37906 3273 38227
intro 38228
dne 38229
mp 37904 38224 38230
intro 38231
mp 37906 3273 25886
intro 38233
dne 38234
mp 24089 38232 38235
intro 38236
mp 37907 3273 3273
intro 38238
intro 38239
mp 37909 3273 38240
intro 38241
dne 38242
mp 37907 38237 38243
intro 38244
mp 26006 3273 3273
intro 38246
intro 38247
mp 37909 3273 38248
intro 38249
dne 38250
mp 26006 38245 38251
intro 38252
mp 37910 3273 3273
intro 38254
intro 38255
mp 37912 3273 38256
intro 38257
dne 38258
mp 37910 38253 38259
intro 38260
mp 26060 3273 3273
intro 38262
intro 38263
mp 37912 3273 38264
intro 38265
dne 38266
mp 26060 38261 38267
intro 38268
mp 37913 3273 3273
intro 38270
intro 38271
mp 37915 3273 38272
intro 38273
dne 38274
mp 37913 38269 38275
intro 38276
mp 37915 3273 25934
intro 38278
dne 38279
mp 24084 38277 38280
intro 38281
mp 37916 3273 3273
intro 38283
intro 38284
mp 37918 3273 38285
intro 38286
dne 38287
mp 37916 38282 38288
intro 38289
mp 26003 3273 3273
intro 38291
intro 38292
mp 37918 3273 38293
intro 38294
dne 38295
mp 26003 38290 38296
intro 38297
mp 37919 3273 3273
intro 38299
intro 38300
mp 37921 3273 38301
intro 38302
dne 38303
mp 37919 38298 38304
intro 38305
mp 26057 3273 3273
intro 38307
intro 38308
mp 37921 3273 38309
intro 38310
dne 38311
mp 26057 38306 38312
intro 38313
mp 37922 3273 3273
intro 38315
intro 38316
mp 37924 3273 38317
intro 38318
dne 38319
mp 37922 38314 38320
intro 38321
mp 26124 3273 3273
intro 38323
intro 38324
mp 37924 3273 38325
intro 38326
dne 38327
mp 26124 38322 38328
intro 38329
= 578 1909
+ 549 30641
* 38332 38332
+ 38333 549
+ 548 38334
* 38335 38335
+ 38336 548
+ 539 38337
* 38338 38338
+ 38339 539
= 21463 38340
imp 24092 21475
imp 38342 89
imp 38343 89
imp 26009 38344
imp 38345 89
imp 38346 89
imp 26063 38347
imp 38348 89
imp 38349 89
imp 24089 38350
imp 38351 89
imp 38352 89
imp 26006 38353
imp 38354 89
imp 38355 89
imp 26060 38356
imp 38357 89
imp 38358 89
imp 24084 38359
imp 38360 89
imp 38361 89
imp 26003 38362
imp 38363 89
imp 38364 89
imp 26057 38365
imp 38366 89
imp 38367 89
imp 26124 38368
imp 38369 89
imp 38370 89
imp 26192 38371
imp 38372 89
imp 38341 38373
+ 542 253
* 38375 38375
+ 38376 542
+ 2940 38377
* 38378 38378
+ 38379 2940
+ 7503 38380
* 38381 38381
+ 38382 7503
= 21513 38383
imp 26063 21534
imp 38385 89
imp 38386 89
imp 24089 38387
imp 38388 89
imp 38389 89
imp 26006 38390
imp 38391 89
imp 38392 89
imp 26060 38393
imp 38394 89
imp 38395 89
imp 24084 38396
imp 38397 89
imp 38398 89
imp 26003 38399
imp 38400 89
imp 38401 89
imp 26057 38402
imp 38403 89
imp 38404 89
imp 26124 38405
imp 38406 89
imp 38407 89
imp 26192 38408
imp 38409 89
imp 38410 89
imp 26254 38411
imp 38412 89
imp 38384 38413
all 38414
+ 1793 298
* 38416 38416
+ 38417 1793
+ 7615 38418
* 38419 38419
+ 38420 7615
= 2791 38421
imp 26006 21590
imp 38423 89
imp 38424 89
imp 26060 38425
imp 38426 89
imp 38427 89
imp 24084 38428
imp 38429 89
imp 38430 89
imp 26003 38431
imp 38432 89
imp 38433 89
imp 26057 38434
imp 38435 89
imp 38436 89
imp 26124 38437
imp 38438 89
imp 38439 89
imp 26192 38440
imp 38441 89
imp 38442 89
imp 26254 38443
imp 38444 89
imp 38445 89
imp 26305 38446
imp 38447 89
imp 38422 38448
all 38449
all 38450
+ 529 123
* 38452 38452
+ 38453 529
+ 528 38454
* 38455 38455
+ 38456 528
+ 38457 298
* 38458 38458
+ 38459 38457
+ 7743 38460
* 38461 38461
+ 38462 7743
= 2176 38463
imp 24084 318
imp 38465 89
imp 38466 89
imp 26003 38467
imp 38468 89
imp 38469 89
imp 26057 38470
imp 38471 89
imp 38472 89
imp 26124 38473
imp 38474 89
imp 38475 89
imp 26192 38476
imp 38477 89
imp 38478 89
imp 26254 38479
imp 38480 89
imp 38481 89
imp 26305 38482
imp 38483 89
imp 38484 89
imp 26356 38485
imp 38486 89
imp 38464 38487
all 38488
all 38489
all 38490
+ 521 235
* 38492 38492
+ 38493 521
+ 38494 298
* 38495 38495
+ 38496 38494
+ 7869 38497
* 38498 38498
+ 38499 7869
= 2083 38500
imp 26057 21683
imp 38502 89
imp 38503 89
imp 26124 38504
imp 38505 89
imp 38506 89
imp 26192 38507
imp 38508 89
imp 38509 89
imp 26254 38510
imp 38511 89
imp 38512 89
imp 26305 38513
imp 38514 89
imp 38515 89
imp 26356 38516
imp 38517 89
imp 38518 89
imp 26401 38519
imp 38520 89
imp 38501 38521
all 38522
all 38523
all 38524
all 38525
+ 7990 301
* 38527 38527
+ 38528 7990
= 21713 38529
imp 26192 21747
imp 38531 89
imp 38532 89
imp 26254 38533
imp 38534 89
imp 38535 89
imp 26305 38536
imp 38537 89
imp 38538 89
imp 26356 38539
imp 38540 89
imp 38541 89
imp 26401 38542
imp 38543 89
imp 38544 89
imp 26441 38545
imp 38546 89
imp 38530 38547
all 38548
all 38549
all 38550
all 38551
all 38552
+ 7606 282
* 38554 38554
+ 38555 7606
+ 7734 38556
* 38557 38557
+ 38558 7734
+ 8121 38559
* 38560 38560
+ 38561 8121
+ 38562 301
* 38563 38563
+ 38564 38562
= 21775 38565
imp 26305 21810
imp 38567 89
imp 38568 89
imp 26356 38569
imp 38570 89
imp 38571 89
imp 26401 38572
imp 38573 89
imp 38574 89
imp 26441 38575
imp 38576 89
imp 38577 89
imp 26476 38578
imp 38579 89
imp 38566 38580
all 38581
all 38582
all 38583
all 38584
all 38585
all 38586
+ 7860 285
* 38588 38588
+ 38589 7860
+ 8250 38590
* 38591 38591
+ 38592 8250
+ 38593 301
* 38594 38594
+ 38595 38593
= 21836 38596
= 540 8244
imp 26401 21879
imp 38599 89
imp 38600 89
imp 26441 38601
imp 38602 89
imp 38603 89
imp 26476 38604
imp 38605 89
imp 38606 89
imp 38598 38607
imp 38608 89
imp 38597 38609
all 38610
all 38611
all 38612
all 38613
all 38614
all 38615
all 38616
+ 8365 288
* 38618 38618
+ 38619 8365
+ 38620 301
* 38621 38621
+ 38622 38620
= 2952 38623
= 530 8359
imp 26476 21944
imp 38626 89
imp 38627 89
imp 38598 38628
imp 38629 89
imp 38630 89
imp 38625 38631
imp 38632 89
imp 38624 38633
all 38634
all 38635
all 38636
all 38637
all 38638
all 38639
all 38640
all 38641
+ 8359 273
* 38643 38643
+ 38644 8359
+ 8478 38645
* 38646 38646
+ 38647 8478
+ 38648 288
* 38649 38649
+ 38650 38648
+ 38651 301
* 38652 38652
+ 38653 38651
= 1820 38654
= 529 8478
imp 38625 1864
imp 38657 89
imp 38658 89
imp 38656 38659
imp 38660 89
imp 38655 38661
all 38662
all 38663
all 38664
all 38665
all 38666
all 38667
all 38668
all 38669
all 38670
+ 8592 276
* 38672 38672
+ 38673 8592
+ 38674 288
* 38675 38675
+ 38676 38674
+ 38677 301
* 38678 38678
+ 38679 38677
= 7062 38680
= 528 8592
imp 9468 9453
imp 38683 89
imp 38684 89
imp 21983 38685
imp 38686 89
imp 38687 89
imp 21982 38688
imp 38689 89
imp 38690 89
imp 21981 38691
imp 38692 89
imp 38693 89
imp 21980 38694
imp 38695 89
imp 38696 89
imp 21979 38697
imp 38698 89
imp 38699 89
imp 21978 38700
imp 38701 89
imp 38702 89
imp 21977 38703
imp 38704 89
imp 38705 89
imp 21976 38706
imp 38707 89
imp 38708 89
imp 21975 38709
imp 38710 89
imp 38711 89
imp 38682 38712
imp 38713 89
imp 38681 38714
all 38715
all 38716
all 38717
all 38718
all 38719
all 38720
all 38721
all 38722
all 38723
all 38724
imp 9504 9459
imp 38726 89
imp 38727 89
imp 22048 38728
imp 38729 89
imp 38730 89
imp 22047 38731
imp 38732 89
imp 38733 89
imp 22046 38734
imp 38735 89
imp 38736 89
imp 22045 38737
imp 38738 89
imp 38739 89
imp 22044 38740
imp 38741 89
imp 38742 89
imp 22043 38743
imp 38744 89
imp 38745 89
imp 22042 38746
imp 38747 89
imp 38748 89
imp 22041 38749
imp 38750 89
imp 38751 89
imp 22040 38752
imp 38753 89
imp 38754 89
imp 22039 38755
imp 38756 89
imp 20475 38757
all 38758
all 38759
all 38760
all 38761
all 38762
all 38763
all 38764
all 38765
all 38766
all 38767
all 38768
+ 551 370
* 38770 38770
+ 38771 551
+ 550 38772
* 38773 38773
+ 38774 550
+ 1799 38775
* 38776 38776
+ 38777 1799
+ 1903 38778
* 38779 38779
+ 38780 1903
= 38781 1823
= 550 17
imp 9515 1837
imp 38784 89
imp 38785 89
imp 38783 38786
imp 38787 89
imp 38788 89
imp 22107 38789
imp 38790 89
imp 38791 89
imp 22106 38792
imp 38793 89
imp 38794 89
imp 22105 38795
imp 38796 89
imp 38797 89
imp 22104 38798
imp 38799 89
imp 38800 89
imp 22103 38801
imp 38802 89
imp 38803 89
imp 22102 38804
imp 38805 89
imp 38806 89
imp 22101 38807
imp 38808 89
imp 38809 89
imp 22100 38810
imp 38811 89
imp 38812 89
imp 22099 38813
imp 38814 89
imp 38782 38815
all 38816
all 38817
all 38818
all 38819
all 38820
all 38821
all 38822
all 38823
all 38824
all 38825
all 38826
all 38827
+ 549 1811
* 38829 38829
+ 38830 549
+ 548 38831
* 38832 38832
+ 38833 548
+ 539 38834
* 38835 38835
+ 38836 539
= 38837 1823
imp 24862 1840
imp 38839 89
imp 38840 89
imp 36856 38841
imp 38842 89
imp 38843 89
imp 22169 38844
imp 38845 89
imp 38846 89
imp 22168 38847
imp 38848 89
imp 38849 89
imp 22167 38850
imp 38851 89
imp 38852 89
imp 22166 38853
imp 38854 89
imp 38855 89
imp 22165 38856
imp 38857 89
imp 38858 89
imp 22164 38859
imp 38860 89
imp 38861 89
imp 22163 38862
imp 38863 89
imp 38864 89
imp 22162 38865
imp 38866 89
imp 38838 38867
all 38868
all 38869
all 38870
all 38871
all 38872
all 38873
all 38874
all 38875
all 38876
all 38877
all 38878
all 38879
all 38880
+ 2940 1814
* 38882 38882
+ 38883 2940
+ 7503 38884
* 38885 38885
+ 38886 7503
= 38887 1823
= 540 138
= 541 123
imp 38890 1843
imp 38891 89
imp 38892 89
imp 38889 38893
imp 38894 89
imp 38895 89
imp 22225 38896
imp 38897 89
imp 38898 89
imp 22224 38899
imp 38900 89
imp 38901 89
imp 22223 38902
imp 38903 89
imp 38904 89
imp 22222 38905
imp 38906 89
imp 38907 89
imp 22221 38908
imp 38909 89
imp 38910 89
imp 22220 38911
imp 38912 89
imp 38913 89
imp 22219 38914
imp 38915 89
imp 38888 38916
all 38917
all 38918
all 38919
all 38920
all 38921
all 38922
all 38923
all 38924
all 38925
all 38926
all 38927
all 38928
all 38929
all 38930
+ 33313 1814
* 38932 38932
+ 38933 33313
+ 7615 38934
* 38935 38935
+ 38936 7615
= 38937 1823
= 530 138
imp 38939 1846
imp 38940 89
imp 38941 89
imp 36964 38942
imp 38943 89
imp 38944 89
imp 22272 38945
imp 38946 89
imp 38947 89
imp 22271 38948
imp 38949 89
imp 38950 89
imp 22270 38951
imp 38952 89
imp 38953 89
imp 22269 38954
imp 38955 89
imp 38956 89
imp 22268 38957
imp 38958 89
imp 38959 89
imp 22267 38960
imp 38961 89
imp 38938 38962
all 38963
all 38964
all 38965
all 38966
all 38967
all 38968
all 38969
all 38970
all 38971
all 38972
all 38973
all 38974
all 38975
all 38976
all 38977
+ 33394 1814
* 38979 38979
+ 38980 33394
+ 7743 38981
* 38982 38982
+ 38983 7743
= 38984 1823
= 521 282
= 528 292
imp 38987 1849
imp 38988 89
imp 38989 89
imp 38986 38990
imp 38991 89
imp 38992 89
imp 22325 38993
imp 38994 89
imp 38995 89
imp 22324 38996
imp 38997 89
imp 38998 89
imp 22323 38999
imp 39000 89
imp 39001 89
imp 22322 39002
imp 39003 89
imp 39004 89
imp 22321 39005
imp 39006 89
imp 38985 39007
all 39008
all 39009
all 39010
all 39011
all 39012
all 39013
all 39014
all 39015
all 39016
all 39017
all 39018
all 39019
all 39020
all 39021
all 39022
all 39023
+ 7869 1817
* 39025 39025
+ 39026 7869
= 39027 1823
= 519 281
= 520 282
imp 39030 1852
imp 39031 89
imp 39032 89
imp 39029 39033
imp 39034 89
imp 39035 89
imp 22372 39036
imp 39037 89
imp 39038 89
imp 22371 39039
imp 39040 89
imp 39041 89
imp 22370 39042
imp 39043 89
imp 39044 89
imp 22369 39045
imp 39046 89
imp 39028 39047
all 39048
all 39049
all 39050
all 39051
all 39052
all 39053
all 39054
all 39055
all 39056
all 39057
all 39058
all 39059
all 39060
all 39061
all 39062
all 39063
all 39064
+ 7987 33553
* 39066 39066
+ 39067 7987
+ 39068 1817
* 39069 39069
+ 39070 39068
= 39071 1823
= 7606 280
= 7494 281
imp 39074 1855
imp 39075 89
imp 39076 89
imp 39073 39077
imp 39078 89
imp 39079 89
imp 22413 39080
imp 39081 89
imp 39082 89
imp 22412 39083
imp 39084 89
imp 39085 89
imp 22411 39086
imp 39087 89
imp 39072 39088
all 39089
all 39090
all 39091
all 39092
all 39093
all 39094
all 39095
all 39096
all 39097
all 39098
all 39099
all 39100
all 39101
all 39102
all 39103
all 39104
all 39105
all 39106
+ 8121 33637
* 39108 39108
+ 39109 8121
+ 39110 1817
* 39111 39111
+ 39112 39110
= 39113 1823
= 7860 273
= 7734 280
imp 39116 1858
imp 39117 89
imp 39118 89
imp 39115 39119
imp 39120 89
imp 39121 89
imp 22457 39122
imp 39123 89
imp 39124 89
imp 22456 39125
imp 39126 89
imp 39114 39127
all 39128
all 39129
all 39130
all 39131
all 39132
all 39133
all 39134
all 39135
all 39136
all 39137
all 39138
all 39139
all 39140
all 39141
all 39142
all 39143
all 39144
all 39145
all 39146
+ 8250 1799
* 39148 39148
+ 39149 8250
+ 39150 1817
* 39151 39151
+ 39152 39150
= 39153 1823
= 8115 272
= 7981 273
imp 39156 1861
imp 39157 89
imp 39158 89
imp 39155 39159
imp 39160 89
imp 39161 89
imp 22495 39162
imp 39163 89
imp 39154 39164
all 39165
all 39166
all 39167
all 39168
all 39169
all 39170
all 39171
all 39172
all 39173
all 39174
all 39175
all 39176
all 39177
all 39178
all 39179
all 39180
all 39181
all 39182
all 39183
all 39184
+ 33790 1799
* 39186 39186
+ 39187 33790
+ 39188 1817
* 39189 39189
+ 39190 39188
= 39191 1823
= 8359 271
= 8244 272
imp 39194 1864
imp 39195 89
imp 39196 89
imp 39193 39197
imp 39198 89
imp 39192 39199
all 39200
all 39201
all 39202
all 39203
all 39204
all 39205
all 39206
all 39207
all 39208
all 39209
all 39210
all 39211
all 39212
all 39213
all 39214
all 39215
all 39216
all 39217
all 39218
all 39219
all 39220
+ 33878 1799
* 39222 39222
+ 39223 33878
+ 39224 1817
* 39225 39225
+ 39226 39224
= 39227 1823
= 8478 271
imp 39229 1867
imp 39230 89
imp 39228 39231
all 39232
all 39233
all 39234
all 39235
all 39236
all 39237
all 39238
all 39239
all 39240
all 39241
all 39242
all 39243
all 39244
all 39245
all 39246
all 39247
all 39248
all 39249
all 39250
all 39251
all 39252
all 39253
spec 1893 369 3273
spec 39254 370 39255
spec 39221 271 39256
spec 39185 272 39257
spec 39147 273 39258
spec 39107 280 39259
spec 39065 281 39260
spec 39024 282 39261
spec 38978 292 39262
spec 38931 138 39263
spec 38881 123 39264
spec 38828 17 39265
spec 38769 520 39266
spec 38725 521 39267
spec 38671 528 39268
spec 38642 529 39269
spec 38617 530 39270
spec 38587 540 39271
spec 38553 541 39272
spec 38526 542 39273
spec 38491 549 39274
spec 38451 550 39275
spec 38415 551 39276
spec 38374 580 39277
= 1 563
refl 1909
law 39280
subst 39279 1909 578 3273 39281
mp 38331 39278 39282
mp 37925 38330 39283
intro 39284
mp 518 39285 26628
intro 39286
mp 514 39287 26636
intro 39288
mp 658 39289 26644
intro 39290
mp 504 39291 26652
intro 39292
mp 661 39293 26660
intro 39294
mp 828 39295 26668
intro 39296
mp 1911 3273 26673
intro 39298
dne 39299
mp 830 39297 39300
intro 39301
mp 1910 3273 3273
intro 39303
intro 39304
mp 1911 3273 39305
intro 39306
dne 39307
mp 1910 39302 39308
intro 39309
mp 1912 39310 3273
mp 37891 3273 39311
intro 39312
gen 39313
mp 1914 3273 39314
intro 39315
dne 39316
mp 37867 3273 39317
intro 39318
gen 39319
mp 1917 3273 39320
intro 39321
dne 39322
mp 37843 3273 39323
intro 39324
gen 39325
mp 1920 3273 39326
intro 39327
dne 39328
mp 37827 3273 39329
intro 39330
gen 39331
mp 1923 3273 39332
intro 39333
dne 39334
mp 37811 3273 39335
intro 39336
gen 39337
mp 1926 3273 39338
intro 39339
dne 39340
mp 37795 3273 39341
intro 39342
gen 39343
mp 1929 3273 39344
intro 39345
dne 39346
mp 37779 3273 39347
intro 39348
gen 39349
mp 1932 3273 39350
intro 39351
dne 39352
mp 37763 3273 39353
intro 39354
gen 39355
mp 1935 3273 39356
intro 39357
dne 39358
mp 37747 3273 39359
intro 39360
gen 39361
mp 1938 3273 39362
intro 39363
dne 39364
mp 37734 3273 39365
intro 39366
gen 39367
mp 1941 3273 39368
intro 39369
dne 39370
mp 37721 3273 39371
intro 39372
gen 39373
mp 1944 3273 39374
intro 39375
dne 39376
mp 37708 3273 39377
intro 39378
gen 39379
mp 1947 3273 39380
intro 39381
dne 39382
mp 37678 3273 39383
intro 39384
gen 39385
mp 1950 3273 39386
intro 39387
dne 39388
mp 37648 3273 39389
intro 39390
gen 39391
mp 1953 3273 39392
intro 39393
dne 39394
intro 39395
gen 39396
gen 39397
gen 39398
gen 39399
gen 39400
gen 39401
gen 39402
gen 39403
gen 39404
gen 39405
gen 39406
gen 39407
gen 39408
mp 2028 37612 39409
intro 39410
= 1790 276
imp 39412 89
imp 1825 39413
= 1793 279
= 536 37686
= 528 370
= 533 1
imp 39418 89
imp 39417 39419
imp 39420 89
imp 39416 39421
= 7169 253
= 521 5
= 7166 1
imp 39425 89
imp 39424 39426
imp 39427 89
imp 39423 39428
all 39429
+ 520 17
* 39431 39431
+ 39432 520
= 39433 253
= 520 5
imp 39435 263
imp 39436 89
imp 39434 39437
all 39438
all 39439
spec 269 529 3273
spec 39440 1790 39441
spec 39430 271 39442
spec 39422 276 39443
= 1799 288
imp 39445 89
imp 39415 39446
= 1802 291
+ 2071 1
* 39449 39449
+ 39450 2071
= 7059 39451
= 536 2071
= 548 1
imp 39454 89
imp 39453 39455
imp 39456 89
imp 39452 39457
= 7172 253
= 7169 5
= 2940 1
imp 39461 89
imp 39460 39462
imp 39463 89
imp 39459 39464
all 39465
+ 1900 17
* 39467 39467
+ 39468 1900
= 39469 253
= 1900 5
imp 39471 263
imp 39472 89
imp 39470 39473
all 39474
all 39475
spec 269 1793 3273
spec 39476 1799 39477
spec 39466 279 39478
spec 39458 288 39479
imp 7578 89
imp 39448 39481
+ 2080 1
* 39483 39483
+ 39484 2080
= 7062 39485
= 7059 2080
= 2065 1
imp 39488 89
imp 39487 39489
imp 39490 89
imp 39486 39491
= 7178 253
= 7172 5
= 7175 1
imp 39495 89
imp 39494 39496
imp 39497 89
imp 39493 39498
all 39499
+ 1903 17
* 39501 39501
+ 39502 1903
= 39503 253
= 1903 5
imp 39505 263
imp 39506 89
imp 39504 39507
all 39508
all 39509
spec 269 1802 3273
spec 39510 1817 39511
spec 39500 291 39512
spec 39492 301 39513
mp 1824 39514 3273
mp 39448 3273 3273
intro 39516
intro 39517
mp 39482 39515 39518
intro 39519
dne 39520
mp 39448 39480 39521
mp 39415 3273 3273
intro 39523
intro 39524
mp 39447 39522 39525
intro 39526
dne 39527
mp 39415 39444 39528
mp 1825 3273 3273
intro 39530
intro 39531
mp 39414 39529 39532
intro 39533
dne 39534
mp 1825 3273 39535
imp 1827 89
imp 1826 39537
= 533 37656
= 530 1
imp 39540 89
imp 1825 39541
imp 39542 89
imp 39539 39543
= 7166 253
= 528 5
= 529 1
imp 39547 89
imp 39546 39548
imp 39549 89
imp 39545 39550
all 39551
+ 521 17
* 39553 39553
+ 39554 521
= 39555 253
imp 39424 263
imp 39557 89
imp 39556 39558
all 39559
all 39560
spec 269 530 3273
spec 39561 540 39562
spec 39552 272 39563
spec 39544 273 39564
mp 39412 3273 3273
intro 39566
intro 39567
mp 39414 39529 39568
intro 39569
dne 39570
mp 39412 39565 39571
mp 1826 3273 3273
intro 39573
intro 39574
mp 39538 39572 39575
intro 39576
dne 39577
mp 1826 3273 39578
mp 1827 3273 3273
intro 39580
intro 39581
mp 39538 39572 39582
intro 39583
dne 39584
mp 1827 3273 39585
= 1796 285
imp 39587 89
imp 1828 39588
= 548 1977
= 545 1
imp 39591 89
imp 1827 39592
imp 39593 89
imp 39590 39594
= 2940 253
= 530 5
= 2937 1
imp 39598 89
imp 39597 39599
imp 39600 89
imp 39596 39601
all 39602
+ 529 17
* 39604 39604
+ 39605 529
= 39606 253
= 529 5
imp 39608 263
imp 39609 89
imp 39607 39610
all 39611
all 39612
spec 269 541 3273
spec 39613 1796 39614
spec 39603 280 39615
spec 39595 285 39616
mp 39445 3273 3273
intro 39618
intro 39619
mp 39447 39522 39620
intro 39621
dne 39622
mp 39445 39617 39623
mp 1828 3273 3273
intro 39625
intro 39626
mp 39589 39624 39627
intro 39628
dne 39629
mp 1828 3273 39630
imp 1830 89
imp 1829 39632
= 545 630
= 542 1
imp 39635 89
imp 1828 39636
imp 39637 89
imp 39634 39638
= 2937 253
= 540 5
= 541 1
imp 39642 89
imp 39641 39643
imp 39644 89
imp 39640 39645
all 39646
+ 530 17
* 39648 39648
+ 39649 530
= 39650 253
imp 39597 263
imp 39652 89
imp 39651 39653
all 39654
all 39655
spec 269 542 3273
spec 39656 549 39657
spec 39647 281 39658
spec 39639 282 39659
mp 39587 3273 3273
intro 39661
intro 39662
mp 39589 39624 39663
intro 39664
dne 39665
mp 39587 39660 39666
mp 1829 3273 3273
intro 39668
intro 39669
mp 39633 39667 39670
intro 39671
dne 39672
mp 1829 3273 39673
mp 1830 3273 3273
intro 39675
intro 39676
mp 39633 39667 39677
intro 39678
dne 39679
mp 1830 3273 39680
= 1805 235
imp 39682 89
imp 1831 39683
= 1808 295
= 557 9450
= 554 1
imp 39687 89
imp 1830 39688
imp 39689 89
imp 39686 39690
= 2946 253
= 542 5
= 2943 1
imp 39694 89
imp 39693 39695
imp 39696 89
imp 39692 39697
all 39698
+ 541 17
* 39700 39700
+ 39701 541
= 39702 253
= 541 5
imp 39704 263
imp 39705 89
imp 39703 39706
all 39707
all 39708
spec 269 550 3273
spec 39709 1805 39710
spec 39699 292 39711
spec 39691 235 39712
= 1814 298
imp 39714 89
imp 39685 39715
+ 413 1
* 39717 39717
+ 39718 413
= 2065 39719
= 557 413
= 2062 1
imp 39722 89
imp 39721 39723
imp 39724 89
imp 39720 39725
= 7175 253
= 2946 5
= 2782 1
imp 39729 89
imp 39728 39730
imp 39731 89
imp 39727 39732
all 39733
+ 1799 17
* 39735 39735
+ 39736 1799
= 39737 253
= 1799 5
imp 39739 263
imp 39740 89
imp 39738 39741
all 39742
all 39743
spec 269 1808 3273
spec 39744 1814 39745
spec 39734 295 39746
spec 39726 298 39747
mp 7578 3273 3273
intro 39749
intro 39750
mp 39482 39515 39751
intro 39752
dne 39753
mp 7578 39748 39754
mp 39685 3273 3273
intro 39756
intro 39757
mp 39716 39755 39758
intro 39759
dne 39760
mp 39685 39713 39761
mp 1831 3273 3273
intro 39763
intro 39764
mp 39684 39762 39765
intro 39766
dne 39767
mp 1831 3273 39768
imp 1833 89
imp 1832 39770
= 554 9345
imp 14354 89
imp 1831 39773
imp 39774 89
imp 39772 39775
= 2943 253
= 549 5
= 550 1
imp 39779 89
imp 39778 39780
imp 39781 89
imp 39777 39782
all 39783
+ 542 17
* 39785 39785
+ 39786 542
= 39787 253
imp 39693 263
imp 39789 89
imp 39788 39790
all 39791
all 39792
spec 269 551 3273
spec 39793 580 39794
spec 39784 138 39795
spec 39776 123 39796
mp 39682 3273 3273
intro 39798
intro 39799
mp 39684 39762 39800
intro 39801
dne 39802
mp 39682 39797 39803
mp 1832 3273 3273
intro 39805
intro 39806
mp 39771 39804 39807
intro 39808
dne 39809
mp 1832 3273 39810
mp 1833 3273 3273
intro 39812
intro 39813
mp 39771 39804 39814
intro 39815
dne 39816
mp 1833 3273 39817
= 1811 253
imp 39819 89
imp 1834 39820
= 2062 9537
= 2059 1
imp 39823 89
imp 1833 39824
imp 39825 89
imp 39822 39826
= 2782 253
= 2779 1
imp 39829 89
imp 9515 39830
imp 39831 89
imp 39828 39832
all 39833
+ 550 17
* 39835 39835
+ 39836 550
= 39837 253
= 550 5
imp 39839 263
imp 39840 89
imp 39838 39841
all 39842
all 39843
spec 269 479 3273
spec 39844 1811 39845
spec 39834 17 39846
spec 39827 253 39847
mp 39714 3273 3273
intro 39849
intro 39850
mp 39716 39755 39851
intro 39852
dne 39853
mp 39714 39848 39854
mp 1834 3273 3273
intro 39856
intro 39857
mp 39821 39855 39858
intro 39859
dne 39860
mp 1834 3273 39861
= 2059 7023
imp 1834 9453
imp 39864 89
imp 39863 39865
= 2779 253
imp 39867 38727
all 39868
spec 9520 370 9521
spec 39869 5 39870
spec 39866 1 39871
mp 39819 3273 3273
intro 39873
intro 39874
mp 39821 39855 39875
intro 39876
dne 39877
mp 39819 39872 39878
mp 1835 3273 3273
intro 39880
intro 39881
mp 1838 39879 39882
intro 39883
dne 39884
mp 1835 3273 39885
mp 1836 3273 3273
intro 39887
intro 39888
mp 1838 39879 39889
intro 39890
dne 39891
mp 1836 39886 39892
intro 39893
mp 1839 39862 39894
intro 39895
mp 1842 39818 39896
intro 39897
mp 1845 39811 39898
intro 39899
mp 1848 39769 39900
intro 39901
mp 1851 39681 39902
intro 39903
mp 1854 39674 39904
intro 39905
mp 1857 39631 39906
intro 39907
mp 1860 39586 39908
intro 39909
mp 1863 39579 39910
intro 39911
mp 1866 39536 39912
intro 39913
intro 39914
gen 39915
gen 39916
gen 39917
gen 39918
gen 39919
gen 39920
gen 39921
gen 39922
gen 39923
gen 39924
gen 39925
gen 39926
gen 39927
gen 39928
gen 39929
gen 39930
gen 39931
gen 39932
gen 39933
gen 39934
gen 39935
gen 39936
gen 39937
gen 39938
mp 1894 39411 39939
intro 39940
= 776 2736
imp 39942 89
all 39943
imp 39944 89
+ 2741 123
= 17 39946
imp 39947 89
all 39948
imp 39949 89
imp 39950 89
imp 39945 39951
imp 39952 89
imp 39953 2758
imp 39954 89
imp 39955 89
imp 30087 39956
imp 39957 89
imp 39958 89
imp 30075 39959
imp 39960 89
imp 39961 89
all 39962
imp 39963 89
imp 39964 89
all 39965
imp 39966 89
imp 39967 89
imp 22974 39968
imp 39969 89
imp 39970 89
all 39971
imp 39972 89
= 542 578
imp 39974 831
imp 39975 89
imp 39976 89
all 39977
imp 39978 89
imp 39979 89
all 39980
imp 39981 89
imp 39982 89
all 39983
imp 39984 89
imp 39985 89
all 39986
imp 39987 89
imp 39988 89
all 39989
imp 39990 89
imp 39991 89
all 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
imp 39997 89
all 39998
imp 39999 89
imp 40000 89
all 40001
imp 40002 89
imp 40003 89
all 40004
imp 40005 89
imp 40006 89
all 40007
imp 40008 89
imp 40009 89
all 40010
imp 40011 89
imp 40012 89
all 40013
imp 40014 89
imp 40015 89
all 40016
imp 40017 89
imp 30243 22913
imp 40019 89
imp 40020 89
imp 30231 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
imp 40026 89
all 40027
imp 40028 89
imp 40029 89
imp 40018 40030
imp 40031 89
imp 40032 89
all 40033
imp 40034 89
* 923 17
s 40036
= 7 40037
imp 40038 89
all 40039
imp 40040 89
* 1 40037
+ 40042 5
= 123 40043
imp 40044 89
all 40045
imp 40046 89
imp 40047 89
imp 40041 40048
imp 40049 89
imp 40050 89
all 40051
= 292 1072
imp 40053 89
all 40054
imp 40055 89
imp 40056 89
imp 1061 40057
imp 40058 89
imp 40059 89
all 40060
imp 40061 89
all 40062
spec 1089 5 3273
spec 40063 1 40064
spec 1087 17 40065
= 541 578
imp 40067 831
imp 40068 89
imp 40069 89
all 40070
imp 40071 89
imp 40072 89
all 40073
imp 40074 89
imp 40075 89
all 40076
imp 40077 89
imp 40078 89
all 40079
imp 40080 89
imp 40081 89
all 40082
imp 40083 89
imp 40084 89
all 40085
imp 40086 89
imp 40087 89
all 40088
imp 40089 89
imp 40090 89
all 40091
imp 40092 89
imp 40093 89
all 40094
imp 40095 89
imp 40096 89
all 40097
imp 40098 89
imp 40099 89
all 40100
imp 40101 89
imp 40102 89
all 40103
imp 40104 89
imp 40105 89
all 40106
imp 40107 89
imp 40108 89
all 40109
imp 40110 89
imp 31753 31795
imp 40112 89
imp 40113 89
imp 31741 40114
imp 40115 89
imp 40116 89
all 40117
imp 40118 89
imp 40119 89
all 40120
imp 40121 89
imp 40122 89
imp 40111 40123
imp 40124 89
imp 40125 89
all 40126
imp 40127 89
spec 40126 1 3273
s 923
* 40130 17
s 40131
= 1518 40132
imp 40133 89
all 40134
imp 40135 89
* 1 40132
+ 40137 282
= 123 40138
imp 40139 89
all 40140
imp 40141 89
imp 40142 89
imp 40136 40143
imp 40144 89
= 924 923
imp 40146 89
all 40147
imp 40148 89
= 1490 1301
imp 40150 89
all 40151
imp 40152 89
* 22668 123
s 40154
= 29811 40155
imp 40156 89
all 40157
imp 40158 89
* 1 40155
+ 40160 281
= 138 40161
imp 40162 89
all 40163
imp 40164 89
imp 40165 89
imp 40159 40166
imp 40167 89
* 1301 123
s 40169
= 7 40170
imp 40171 89
all 40172
imp 40173 89
* 1 40170
+ 40175 5
= 138 40176
imp 40177 89
all 40178
imp 40179 89
imp 40180 89
imp 40174 40181
imp 40182 89
imp 40183 40111
imp 40168 40184
imp 40153 40185
= 1518 1517
imp 40187 89
all 40188
imp 40189 89
s 1517
* 40191 138
s 40192
= 180 40193
imp 40194 89
all 40195
imp 40196 89
* 1 40193
+ 40198 17
= 292 40199
imp 40200 89
all 40201
imp 40202 89
imp 40203 89
imp 40197 40204
imp 40205 89
* 1517 138
s 40207
= 7 40208
imp 40209 89
all 40210
imp 40211 89
* 1 40208
+ 40213 5
= 292 40214
imp 40215 89
all 40216
imp 40217 89
imp 40218 89
imp 40212 40219
imp 40220 89
imp 40221 875
imp 40206 40222
imp 40190 40223
all 40224
= 776 15989
imp 40226 89
all 40227
imp 40228 89
* 796 292
s 40230
= 180 40231
imp 40232 89
all 40233
imp 40234 89
* 1 40231
+ 40236 17
= 282 40237
imp 40238 89
all 40239
imp 40240 89
imp 40241 89
imp 40235 40242
imp 40243 89
= 7 1133
imp 40245 89
all 40246
imp 40247 89
* 1 1133
+ 40249 5
= 282 40250
imp 40251 89
all 40252
imp 40253 89
imp 40254 89
imp 40248 40255
imp 40256 89
imp 40257 875
imp 40244 40258
imp 40229 40259
all 40260
all 40261
spec 40262 123 3273
spec 40225 292 40263
spec 40186 1 40264
spec 97 775 3273
mp 40149 40265 40266
mp 40145 40267 3273
mp 40050 40268 3273
mp 40018 3273 40269
= 138 30080
imp 40271 89
all 40272
imp 40273 89
imp 40274 89
imp 30079 40275
imp 40276 89
= 180 2736
imp 40278 89
all 40279
imp 40280 89
+ 2741 17
= 138 40282
imp 40283 89
all 40284
imp 40285 89
imp 40286 89
imp 40281 40287
imp 40288 89
= 281 804
imp 40290 89
all 40291
imp 40292 89
imp 40293 89
imp 802 40294
imp 40295 89
= 281 819
imp 40297 89
all 40298
imp 40299 89
imp 40300 89
imp 817 40301
imp 40302 89
imp 40303 875
imp 40296 40304
imp 2753 40305
all 40306
all 40307
all 40308
imp 40309 89
imp 40289 40310
imp 40311 89
imp 40312 89
imp 40277 40313
imp 40314 89
imp 40315 89
imp 30075 40316
imp 40317 89
imp 40318 89
all 40319
imp 40320 89
spec 40027 17 3273
imp 1758 40259
all 40323
all 40324
all 40325
imp 40326 89
imp 40050 40327
imp 40328 89
imp 40329 89
imp 35365 40330
imp 40331 89
imp 40332 89
imp 1742 40333
imp 40334 89
spec 40319 5 3273
mp 1742 3273 3273
mp 35365 3273 3273
mp 40050 3273 3273
= 924 16840
imp 40340 89
all 40341
imp 40342 89
* 40130 282
s 40344
= 776 40345
imp 40346 89
all 40347
imp 40348 89
* 1 40345
+ 40350 123
= 281 40351
imp 40352 89
all 40353
imp 40354 89
imp 40355 89
imp 40349 40356
imp 40357 89
* 923 282
s 40359
= 7 40360
imp 40361 89
all 40362
imp 40363 89
* 1 40360
+ 40365 5
= 281 40366
imp 40367 89
all 40368
imp 40369 89
imp 40370 89
imp 40364 40371
imp 40372 89
imp 40373 22886
imp 40358 40374
imp 40343 40375
= 1490 16824
imp 40377 89
all 40378
imp 40379 89
* 22668 281
s 40381
= 180 40382
imp 40383 89
all 40384
imp 40385 89
* 1 40382
+ 40387 17
= 280 40388
imp 40389 89
all 40390
imp 40391 89
imp 40392 89
imp 40386 40393
imp 40394 89
* 1301 281
s 40396
= 7 40397
imp 40398 89
all 40399
imp 40400 89
* 1 40397
+ 40402 5
= 280 40403
imp 40404 89
all 40405
imp 40406 89
imp 40407 89
imp 40401 40408
imp 40409 89
imp 40410 875
imp 40395 40411
imp 40380 40412
all 40413
s 272
= 776 40415
imp 40416 89
all 40417
imp 40418 89
* 796 280
s 40420
= 180 40421
imp 40422 89
all 40423
imp 40424 89
* 1 40421
+ 40426 17
= 273 40427
imp 40428 89
all 40429
imp 40430 89
imp 40431 89
imp 40425 40432
imp 40433 89
* 775 280
s 40435
= 7 40436
imp 40437 89
all 40438
imp 40439 89
* 1 40436
+ 40441 5
= 273 40442
imp 40443 89
all 40444
imp 40445 89
imp 40446 89
imp 40440 40447
imp 40448 89
imp 40449 875
imp 40434 40450
imp 40419 40451
all 40452
all 40453
spec 40454 17 3273
spec 40414 5 40455
spec 40376 1 40456
= 5037 15989
imp 40458 89
all 40459
imp 40460 89
= 924 280
imp 40462 89
all 40463
imp 40464 89
= 628 5
imp 40466 89
all 40467
imp 40468 89
imp 40469 37360
imp 40465 40470
= 1490 17
imp 40472 89
all 40473
imp 40474 89
imp 119 37589
imp 40475 40476
all 40477
spec 136 179 3273
spec 40478 282 40479
spec 40471 1517 40480
mp 1758 40481 3273
spec 113 282 3273
mp 40461 40482 40483
mp 40229 40457 40484
mp 40244 40485 3273
mp 40257 40486 3273
intro 40487
intro 40488
intro 40489
gen 40490
gen 40491
gen 40492
mp 40326 40339 40493
intro 40494
mp 40329 40338 40495
intro 40496
mp 40332 40337 40497
intro 40498
mp 40335 40336 40499
intro 40500
mp 40321 40322 40501
intro 40502
mp 40029 40270 40503
intro 40504
mp 40032 40129 40505
intro 40506
mp 40128 3273 40507
intro 40508
gen 40509
mp 40052 40066 40510
intro 40511
dne 40512
intro 40513
mp 1541 3273 3273
intro 40515
intro 40516
mp 1661 3273 40517
intro 40518
dne 40519
mp 1541 40514 40520
intro 40521
mp 1660 3273 3273
intro 40523
intro 40524
mp 1661 3273 40525
intro 40526
dne 40527
mp 1660 40522 40528
intro 40529
mp 1662 3273 3273
intro 40531
intro 40532
mp 1664 3273 40533
intro 40534
dne 40535
mp 1662 40530 40536
intro 40537
mp 1664 3273 22787
intro 40539
dne 40540
mp 936 40538 40541
intro 40542
mp 1665 3273 3273
intro 40544
intro 40545
mp 1667 3273 40546
intro 40547
dne 40548
mp 1665 40543 40549
intro 40550
mp 1667 3273 32885
intro 40552
dne 40553
mp 922 40551 40554
intro 40555
mp 1668 40556 3273
mp 40035 3273 40557
intro 40558
gen 40559
mp 1670 3273 40560
intro 40561
dne 40562
mp 39973 3273 40563
intro 40564
gen 40565
mp 1673 3273 40566
intro 40567
dne 40568
intro 40569
gen 40570
gen 40571
gen 40572
mp 1787 39941 40573
intro 40574
= 29811 938
imp 40576 89
all 40577
imp 40578 89
+ 943 281
= 17 40580
imp 40581 89
all 40582
imp 40583 89
imp 40584 89
imp 40579 40585
imp 40586 89
imp 40587 960
imp 40588 89
imp 40589 89
imp 1754 40590
imp 40591 89
imp 40592 89
imp 1742 40593
imp 40594 89
imp 40595 89
all 40596
imp 40597 89
imp 40598 89
all 40599
imp 40600 89
imp 40601 89
all 40602
imp 40603 89
spec 40602 204 3273
= 550 654
imp 40606 662
imp 40607 89
imp 40608 89
imp 22930 40609
imp 40610 89
imp 40611 89
all 40612
imp 40613 89
imp 40614 89
all 40615
imp 40616 89
imp 40617 89
all 40618
imp 40619 89
imp 40620 89
all 40621
imp 40622 89
imp 40623 89
all 40624
imp 40625 89
imp 40626 89
all 40627
imp 40628 89
imp 40629 89
all 40630
imp 40631 89
imp 40632 89
all 40633
imp 40634 89
imp 40635 89
all 40636
imp 40637 89
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
all 40642
imp 40643 89
imp 40644 89
all 40645
imp 40646 89
imp 40647 89
all 40648
imp 40649 89
imp 40650 89
all 40651
imp 40652 89
imp 1754 1629
imp 40654 89
imp 40655 89
imp 1742 40656
imp 40657 89
imp 40658 89
all 40659
imp 40660 89
imp 40661 89
all 40662
imp 40663 89
= 29811 1520
imp 40665 89
all 40666
imp 40667 89
+ 1525 281
= 17 40669
imp 40670 89
all 40671
imp 40672 89
imp 40673 89
imp 40668 40674
imp 40675 89
imp 40676 1542
imp 40677 89
imp 40678 89
imp 1754 40679
imp 40680 89
imp 40681 89
imp 1742 40682
imp 40683 89
imp 40684 89
all 40685
imp 40686 89
imp 40687 89
all 40688
imp 40689 89
imp 40664 40690
imp 40653 40691
= 549 654
imp 40693 662
imp 40694 89
imp 40695 89
imp 39974 40696
imp 40697 89
imp 40698 89
all 40699
imp 40700 89
imp 40701 89
all 40702
imp 40703 89
imp 40704 89
all 40705
imp 40706 89
imp 40707 89
all 40708
imp 40709 89
imp 40710 89
all 40711
imp 40712 89
imp 40713 89
all 40714
imp 40715 89
imp 40716 89
all 40717
imp 40718 89
imp 40719 89
all 40720
imp 40721 89
imp 40722 89
all 40723
imp 40724 89
imp 40725 89
all 40726
imp 40727 89
imp 40728 89
all 40729
imp 40730 89
imp 40731 89
all 40732
imp 40733 89
imp 40734 89
all 40735
imp 40736 89
imp 40737 89
all 40738
imp 40739 89
imp 936 40590
imp 40741 89
imp 40742 89
imp 922 40743
imp 40744 89
imp 40745 89
all 40746
imp 40747 89
imp 40748 89
all 40749
imp 40750 89
= 17869 1520
imp 40752 89
all 40753
imp 40754 89
+ 1525 280
= 17 40756
imp 40757 89
all 40758
imp 40759 89
imp 40760 89
imp 40755 40761
imp 40762 89
imp 40763 1542
imp 40764 89
imp 40765 89
imp 936 40766
imp 40767 89
imp 40768 89
imp 922 40769
imp 40770 89
imp 40771 89
all 40772
imp 40773 89
imp 40774 89
all 40775
imp 40776 89
imp 40751 40777
imp 40740 40778
all 40779
imp 40067 1445
imp 40781 89
imp 40782 89
all 40783
imp 40784 89
imp 40785 89
all 40786
imp 40787 89
imp 40788 89
all 40789
imp 40790 89
imp 40791 89
all 40792
imp 40793 89
imp 40794 89
all 40795
imp 40796 89
imp 40797 89
all 40798
imp 40799 89
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
all 40804
imp 40805 89
imp 40806 89
all 40807
imp 40808 89
imp 40809 89
all 40810
imp 40811 89
imp 40812 89
all 40813
imp 40814 89
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
all 40819
imp 40820 89
imp 40821 89
all 40822
imp 40823 89
= 31690 1520
imp 40825 89
all 40826
imp 40827 89
+ 1525 273
= 17 40829
imp 40830 89
all 40831
imp 40832 89
imp 40833 89
imp 40828 40834
imp 40835 89
imp 40836 1542
imp 40837 89
imp 40838 89
imp 936 40839
imp 40840 89
imp 40841 89
imp 922 40842
imp 40843 89
imp 40844 89
all 40845
imp 40846 89
imp 40847 89
all 40848
imp 40849 89
imp 1516 40850
imp 40824 40851
all 40852
all 40853
spec 1561 123 3273
spec 40854 17 40855
spec 40780 5 40856
spec 40692 1 40857
mp 1489 40858 3273
mp 1516 40859 3273
mp 1556 40605 40860
intro 40861
mp 40604 3273 40862
intro 40863
gen 40864
mp 1613 3273 40865
intro 40866
dne 40867
intro 40868
intro 40869
gen 40870
gen 40871
gen 40872
mp 1648 40575 40873
intro 40874
* 40130 5
s 40876
= 29811 40877
imp 40878 89
all 40879
imp 40880 89
* 1 40877
+ 40882 281
= 17 40883
imp 40884 89
all 40885
imp 40886 89
imp 40887 89
imp 40881 40888
imp 40889 89
imp 40229 877
all 40891
all 40892
all 40893
imp 40894 89
imp 40890 40895
imp 40896 89
imp 40897 89
imp 1754 40898
imp 40899 89
imp 40900 89
imp 1742 40901
imp 40902 89
imp 40903 89
all 40904
imp 40905 89
imp 40906 89
all 40907
imp 40908 89
= 17869 22670
imp 40910 89
all 40911
imp 40912 89
+ 22675 280
= 17 40914
imp 40915 89
all 40916
imp 40917 89
imp 40918 89
imp 40913 40919
imp 40920 89
imp 40921 22692
imp 40922 89
imp 40923 89
imp 30087 40924
imp 40925 89
imp 40926 89
imp 30075 40927
imp 40928 89
imp 40929 89
all 40930
imp 40931 89
imp 40932 89
all 40933
imp 40934 89
= 180 15989
imp 40936 89
all 40937
imp 40938 89
= 7 1130
imp 40940 89
all 40941
imp 40942 89
* 1 1130
+ 40944 5
= 282 40945
imp 40946 89
all 40947
imp 40948 89
imp 40949 89
imp 40943 40950
imp 40951 89
imp 40952 1079
imp 40939 40953
all 40954
all 40955
imp 40956 89
imp 40921 40957
imp 40958 89
imp 40959 89
all 40960
imp 40961 89
imp 40962 89
all 40963
* 40191 5
s 40965
= 776 40966
imp 40967 89
all 40968
imp 40969 89
* 1 40966
+ 40971 123
= 17 40972
imp 40973 89
all 40974
imp 40975 89
imp 40976 89
imp 40970 40977
imp 40978 89
= 180 16840
imp 40980 89
all 40981
imp 40982 89
imp 1268 1079
imp 40983 40984
all 40985
all 40986
imp 40987 89
imp 40979 40988
imp 40989 89
imp 40990 89
all 40991
imp 40992 89
imp 40993 89
all 40994
imp 40995 89
= 273 1416
imp 40997 89
all 40998
imp 40999 89
imp 41000 89
imp 1414 41001
imp 41002 89
imp 41003 1079
imp 1408 41004
all 41005
all 41006
imp 41007 89
imp 1404 41008
imp 41009 89
imp 41010 89
all 41011
imp 41012 89
imp 41013 89
all 41014
imp 41015 89
all 41016
all 41017
spec 1439 5 3273
spec 41018 1 41019
spec 1437 179 41020
spec 40996 292 41021
= 31690 40966
imp 41023 89
all 41024
imp 41025 89
+ 40971 273
= 17 41027
imp 41028 89
all 41029
imp 41030 89
imp 41031 89
imp 41026 41032
imp 41033 89
= 776 16824
imp 41035 89
all 41036
imp 41037 89
imp 41038 877
all 41039
all 41040
all 41041
imp 41042 89
imp 41034 41043
imp 41044 89
imp 41045 89
imp 30243 41046
imp 41047 89
imp 41048 89
imp 30231 41049
imp 41050 89
imp 41051 89
all 41052
imp 41053 89
imp 41054 89
all 41055
imp 41056 89
+ 40415 1
s 15989
* 41059 5
s 41060
= 41058 41061
imp 41062 89
all 41063
imp 41064 89
* 1 41061
+ 41066 272
= 17 41067
imp 41068 89
all 41069
imp 41070 89
imp 41071 89
imp 41065 41072
imp 41073 89
imp 40419 877
all 41075
all 41076
all 41077
imp 41078 89
imp 41074 41079
imp 41080 89
imp 41081 89
imp 31753 41082
imp 41083 89
imp 41084 89
imp 31741 41085
imp 41086 89
imp 41087 89
all 41088
imp 41089 89
imp 41090 89
all 41091
imp 41092 89
= 123 30236
imp 41094 89
all 41095
imp 41096 89
imp 41097 89
imp 30235 41098
imp 41099 89
= 123 41027
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
imp 41026 41105
imp 41106 89
= 282 804
imp 41108 89
all 41109
imp 41110 89
imp 41111 89
imp 802 41112
imp 41113 89
imp 35423 875
imp 41114 41115
imp 41038 41116
all 41117
all 41118
all 41119
imp 41120 89
imp 41107 41121
imp 41122 89
imp 41123 89
imp 41100 41124
imp 41125 89
imp 41126 89
imp 30231 41127
imp 41128 89
imp 41129 89
all 41130
imp 41131 89
spec 41091 5 3273
spec 41130 1 3273
mp 30075 3273 3273
= 1518 35381
imp 41136 89
all 41137
imp 41138 89
+ 35386 282
= 138 41140
imp 41141 89
all 41142
imp 41143 89
imp 41144 89
imp 41139 41145
imp 41146 89
= 337 1301
imp 41148 89
all 41149
imp 41150 89
= 337 1517
imp 41152 89
all 41153
imp 41154 89
* 51 138
s 41156
= 7 41157
imp 41158 89
all 41159
imp 41160 89
* 1 41157
+ 41162 5
= 292 41163
imp 41164 89
all 41165
imp 41166 89
imp 41167 89
imp 41161 41168
imp 41169 89
imp 41170 35377
imp 41155 41171
spec 40955 0 3273
spec 41172 292 41173
= 0 923
imp 41175 89
= 2 1301
imp 41177 89
all 41178
imp 41179 89
spec 12152 923 12153
spec 102 923 3273
mp 41180 41181 41182
= 923 0
nz 138
law 41185
subst 202 0 923 3273 12157
mp 41184 41186 41187
intro 41188
mp 41176 41183 41189
mp 41151 41174 41190
mp 41147 41191 3273
mp 30087 3273 41192
mp 40921 3273 3273
= 17 281
imp 41195 89
* 775 282
s 41197
= 7 41198
imp 41199 89
all 41200
imp 41201 89
* 1 41198
+ 41203 5
= 281 41204
imp 41205 89
all 41206
imp 41207 89
imp 41208 89
imp 41202 41209
imp 41210 89
* 796 282
s 41212
= 180 41213
imp 41214 89
all 41215
imp 41216 89
* 1 41213
+ 41218 17
= 281 41219
imp 41220 89
all 41221
imp 41222 89
imp 41223 89
imp 41217 41224
imp 41225 89
= 924 273
imp 41227 89
all 41228
imp 41229 89
* 40130 281
s 41231
= 776 41232
imp 41233 89
all 41234
imp 41235 89
* 1 41232
+ 41237 123
= 280 41238
imp 41239 89
all 41240
imp 41241 89
imp 41242 89
imp 41236 41243
imp 41244 89
* 923 281
s 41246
= 7 41247
imp 41248 89
all 41249
imp 41250 89
* 1 41247
+ 41252 5
= 280 41253
imp 41254 89
all 41255
imp 41256 89
imp 41257 89
imp 41251 41258
imp 41259 89
imp 41260 22886
imp 41245 41261
imp 41230 41262
= 1490 272
imp 41264 89
all 41265
imp 41266 89
* 22668 280
s 41268
= 180 41269
imp 41270 89
all 41271
imp 41272 89
* 1 41269
+ 41274 17
= 273 41275
imp 41276 89
all 41277
imp 41278 89
imp 41279 89
imp 41273 41280
imp 41281 89
* 1301 280
s 41283
= 7 41284
imp 41285 89
all 41286
imp 41287 89
* 1 41284
+ 41289 5
= 273 41290
imp 41291 89
all 41292
imp 41293 89
imp 41294 89
imp 41288 41295
imp 41296 89
imp 41297 875
imp 41282 41298
imp 41267 41299
all 41300
* 796 273
s 41302
= 180 41303
imp 41304 89
all 41305
imp 41306 89
* 1 41303
+ 41308 17
= 272 41309
imp 41310 89
all 41311
imp 41312 89
imp 41313 89
imp 41307 41314
imp 41315 89
* 775 273
s 41317
= 7 41318
imp 41319 89
all 41320
imp 41321 89
* 1 41318
+ 41323 5
= 272 41324
imp 41325 89
all 41326
imp 41327 89
imp 41328 89
imp 41322 41329
imp 41330 89
imp 41331 875
imp 41316 41332
imp 23087 41333
all 41334
all 41335
spec 41336 17 3273
spec 41301 5 41337
spec 41263 1 41338
mp 2753 41339 3273
= 7 41232
imp 41341 89
all 41342
imp 41343 89
+ 41237 5
= 280 41345
imp 41346 89
all 41347
imp 41348 89
imp 41349 89
imp 41344 41350
imp 41351 89
imp 41352 89
all 41353
* 179 280
s 41355
= 7 41356
imp 41357 89
all 41358
imp 41359 89
* 1 41356
+ 41361 5
= 273 41362
imp 41363 89
all 41364
imp 41365 89
imp 41366 89
imp 41360 41367
imp 41368 89
imp 41369 89
all 41370
imp 41371 89
= 272 1072
imp 41373 89
all 41374
imp 41375 89
imp 41376 89
imp 1061 41377
imp 41378 89
imp 41379 89
all 41380
imp 41381 89
all 41382
spec 1089 282 3273
spec 41383 292 41384
spec 41372 179 41385
= 7 41269
imp 41387 89
all 41388
imp 41389 89
+ 41274 5
= 273 41391
imp 41392 89
all 41393
imp 41394 89
imp 41395 89
imp 41390 41396
imp 41397 89
* 40130 292
s 41399
= 776 41400
imp 41401 89
all 41402
imp 41403 89
* 1 41400
+ 41405 123
= 282 41406
imp 41407 89
all 41408
imp 41409 89
imp 41410 89
imp 41404 41411
imp 41412 89
= 7 41400
imp 41414 89
all 41415
imp 41416 89
+ 41405 5
= 282 41418
imp 41419 89
all 41420
imp 41421 89
imp 41422 89
imp 41417 41423
imp 41424 89
* 22668 282
s 41426
= 180 41427
imp 41428 89
all 41429
imp 41430 89
* 1 41427
+ 41432 17
= 281 41433
imp 41434 89
all 41435
imp 41436 89
imp 41437 89
imp 41431 41438
imp 41439 89
= 7 41427
imp 41441 89
all 41442
imp 41443 89
+ 41432 5
= 281 41445
imp 41446 89
all 41447
imp 41448 89
imp 41449 89
imp 41444 41450
imp 41451 89
imp 41452 115
imp 41440 41453
* 40191 281
s 41455
= 180 41456
imp 41457 89
all 41458
imp 41459 89
* 1 41456
+ 41461 17
= 280 41462
imp 41463 89
all 41464
imp 41465 89
imp 41466 89
imp 41460 41467
imp 41468 89
= 7 41456
imp 41470 89
all 41471
imp 41472 89
+ 41461 5
= 280 41474
imp 41475 89
all 41476
imp 41477 89
imp 41478 89
imp 41473 41479
imp 41480 89
imp 41481 115
imp 41469 41482
all 41483
= 180 40436
imp 41485 89
all 41486
imp 41487 89
+ 40441 17
= 273 41489
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
imp 41488 41494
imp 41495 89
imp 40449 115
imp 41496 41497
all 41498
all 41499
= 272 1208
imp 41501 89
all 41502
imp 41503 89
imp 41504 89
imp 1207 41505
imp 41506 89
= 272 819
imp 41508 89
all 41509
imp 41510 89
imp 41511 89
imp 817 41512
imp 41513 89
imp 41514 115
imp 41507 41515
all 41516
all 41517
all 41518
spec 1356 292 3273
spec 41519 138 41520
spec 41500 775 41521
spec 41484 1 41522
spec 41454 17 41523
+ 40130 1
= 41525 16824
imp 41526 89
all 41527
imp 41528 89
+ 22668 1
= 41530 40415
imp 41531 89
all 41532
imp 41533 89
imp 41398 41452
imp 41534 41535
s 271
= 180 41537
imp 41538 89
all 41539
imp 41540 89
* 179 273
s 41542
= 7 41543
imp 41544 89
all 41545
imp 41546 89
* 1 41543
+ 41548 5
= 272 41549
imp 41550 89
all 41551
imp 41552 89
imp 41553 89
imp 41547 41554
imp 41555 89
imp 41556 1423
imp 41541 41557
all 41558
spec 41559 775 3273
spec 41536 1 41560
= 41530 6
imp 41562 89
all 41563
imp 41564 89
imp 37589 41565
spec 186 775 3273
spec 41566 280 41567
mp 41230 41568 3273
mp 41529 41561 41569
mp 41352 41570 3273
mp 41425 41524 41571
mp 41413 41572 3273
subst 41398 1 17 41573 3273
mp 41245 3273 41574
intro 41575
gen 41576
mp 41354 41386 41577
intro 41578
dne 41579
mp 41226 41340 41580
imp 41260 89
all 41582
spec 41372 17 41385
= 180 41247
imp 41585 89
all 41586
imp 41587 89
+ 41252 17
= 280 41589
imp 41590 89
all 41591
imp 41592 89
imp 41593 89
imp 41588 41594
imp 41595 89
* 923 292
s 41597
= 180 41598
imp 41599 89
all 41600
imp 41601 89
* 1 41598
+ 41603 17
= 282 41604
imp 41605 89
all 41606
imp 41607 89
imp 41608 89
imp 41602 41609
imp 41610 89
= 7 41598
imp 41612 89
all 41613
imp 41614 89
+ 41603 5
= 282 41616
imp 41617 89
all 41618
imp 41619 89
imp 41620 89
imp 41615 41621
imp 41622 89
* 1301 282
s 41624
= 180 41625
imp 41626 89
all 41627
imp 41628 89
* 1 41625
+ 41630 17
= 281 41631
imp 41632 89
all 41633
imp 41634 89
imp 41635 89
imp 41629 41636
imp 41637 89
= 7 41625
imp 41639 89
all 41640
imp 41641 89
+ 41630 5
= 281 41643
imp 41644 89
all 41645
imp 41646 89
imp 41647 89
imp 41642 41648
imp 41649 89
imp 41650 115
imp 41638 41651
* 1517 281
s 41653
= 180 41654
imp 41655 89
all 41656
imp 41657 89
* 1 41654
+ 41659 17
= 280 41660
imp 41661 89
all 41662
imp 41663 89
imp 41664 89
imp 41658 41665
imp 41666 89
= 7 41654
imp 41668 89
all 41669
imp 41670 89
+ 41659 5
= 280 41672
imp 41673 89
all 41674
imp 41675 89
imp 41676 89
imp 41671 41677
imp 41678 89
imp 41679 115
imp 41667 41680
all 41681
spec 41500 123 41521
spec 41682 1 41683
spec 41652 5 41684
= 924 16824
imp 41686 89
all 41687
imp 41688 89
= 1490 40415
imp 41690 89
all 41691
imp 41692 89
imp 41297 41650
imp 41693 41694
spec 41559 123 3273
spec 41695 1 41696
= 1975 16824
imp 41698 89
all 41699
imp 41700 89
= 10864 5
imp 41702 89
all 41703
imp 41704 89
imp 41705 37589
imp 41267 41706
= 1518 17
imp 41708 89
all 41709
imp 41710 89
= 1518 5
imp 41712 89
all 41713
imp 41714 89
imp 119 41715
imp 41711 41716
all 41717
spec 136 775 3273
spec 41718 280 41719
spec 41707 16840 41720
mp 41230 41721 3273
spec 113 280 3273
mp 41701 41722 41723
mp 41689 41697 41724
mp 41260 41725 3273
mp 41623 41685 41726
mp 41611 41727 3273
subst 41297 1 5 41728 3273
mp 41596 3273 41729
intro 41730
gen 41731
mp 41583 41584 41732
intro 41733
dne 41734
mp 41211 41581 41735
intro 41736
= 124 280
imp 41738 89
all 41739
imp 41740 89
imp 21475 37360
imp 1361 41742
spec 221 17 3273
spec 41743 281 41744
imp 37390 1361
spec 1007 17 3273
spec 41746 281 41747
mp 22687 41748 3273
mp 41741 41745 41749
mp 41196 41750 3273
mp 2753 41737 41751
mp 875 3273 41752
intro 41753
= 479 578
imp 41755 1567
imp 41756 89
imp 41757 89
all 41758
imp 41759 89
imp 41760 89
all 41761
imp 41762 89
imp 41763 89
all 41764
imp 41765 89
imp 41766 89
all 41767
imp 41768 89
imp 41769 89
all 41770
imp 41771 89
imp 41772 89
all 41773
imp 41774 89
imp 41775 89
all 41776
imp 41777 89
imp 41778 89
all 41779
imp 41780 89
imp 41781 89
all 41782
imp 41783 89
imp 41784 89
all 41785
imp 41786 89
imp 41787 89
all 41788
imp 41789 89
imp 41790 89
all 41791
imp 41792 89
imp 41793 89
all 41794
imp 41795 89
imp 41796 89
all 41797
imp 41798 89
s 16840
* 41800 138
s 41801
= 180 41802
imp 41803 89
all 41804
imp 41805 89
* 1 41802
+ 41807 17
= 292 41808
imp 41809 89
all 41810
imp 41811 89
imp 41812 89
imp 41806 41813
imp 41814 89
+ 41537 1
= 41816 41802
imp 41817 89
all 41818
imp 41819 89
+ 41807 271
= 292 41821
imp 41822 89
all 41823
imp 41824 89
imp 41825 89
imp 41820 41826
imp 41827 89
s 370
+ 41829 1
s 16824
* 41831 292
s 41832
= 41830 41833
imp 41834 89
all 41835
imp 41836 89
* 1 41833
+ 41838 370
= 282 41839
imp 41840 89
all 41841
imp 41842 89
imp 41843 89
imp 41837 41844
imp 41845 89
= 7 41833
imp 41847 89
all 41848
imp 41849 89
+ 41838 5
= 282 41851
imp 41852 89
all 41853
imp 41854 89
imp 41855 89
imp 41850 41856
imp 41857 89
imp 41858 9546
imp 41846 41859
s 40415
* 41861 282
s 41862
= 180 41863
imp 41864 89
all 41865
imp 41866 89
* 1 41863
+ 41868 17
= 281 41869
imp 41870 89
all 41871
imp 41872 89
imp 41873 89
imp 41867 41874
imp 41875 89
= 7 41863
imp 41877 89
all 41878
imp 41879 89
+ 41868 5
= 281 41881
imp 41882 89
all 41883
imp 41884 89
imp 41885 89
imp 41880 41886
imp 41887 89
imp 41888 115
imp 41876 41889
all 41890
* 775 281
s 41892
= 180 41893
imp 41894 89
all 41895
imp 41896 89
* 1 41893
+ 41898 17
= 280 41899
imp 41900 89
all 41901
imp 41902 89
imp 41903 89
imp 41897 41904
imp 41905 89
= 7 41893
imp 41907 89
all 41908
imp 41909 89
+ 41898 5
= 280 41911
imp 41912 89
all 41913
imp 41914 89
imp 41915 89
imp 41910 41916
imp 41917 89
imp 41918 115
imp 41906 41919
all 41920
all 41921
= 273 1208
imp 41923 89
all 41924
imp 41925 89
imp 41926 89
imp 1207 41927
imp 41928 89
= 273 819
imp 41930 89
all 41931
imp 41932 89
imp 41933 89
imp 817 41934
imp 41935 89
imp 41936 115
imp 41929 41937
all 41938
all 41939
all 41940
spec 1356 138 3273
spec 41941 123 41942
spec 41922 15989 41943
spec 41891 272 41944
spec 41860 5 41945
mp 41828 41946 3273
s 6
* 41948 292
s 41949
= 776 41950
imp 41951 89
all 41952
imp 41953 89
* 1 41950
+ 41955 123
= 282 41956
imp 41957 89
all 41958
imp 41959 89
imp 41960 89
imp 41954 41961
imp 41962 89
subst 41963 17 281 3273 3273
mp 41815 41947 41964
= 521 578
imp 41966 831
imp 41967 89
imp 41968 89
all 41969
imp 41970 89
imp 41971 89
all 41972
imp 41973 89
imp 41974 89
all 41975
imp 41976 89
imp 41977 89
all 41978
imp 41979 89
imp 41980 89
all 41981
imp 41982 89
imp 41983 89
all 41984
imp 41985 89
imp 41986 89
all 41987
imp 41988 89
imp 41989 89
all 41990
imp 41991 89
imp 41992 89
all 41993
imp 41994 89
imp 41995 89
all 41996
imp 41997 89
imp 41998 89
all 41999
imp 42000 89
imp 42001 89
all 42002
imp 42003 89
imp 42004 89
all 42005
imp 42006 89
imp 42007 89
all 42008
imp 42009 89
* 16840 138
s 42011
= 7 42012
imp 42013 89
all 42014
imp 42015 89
* 1 42012
+ 42017 5
= 292 42018
imp 42019 89
all 42020
imp 42021 89
imp 42022 89
imp 42016 42023
imp 42024 89
= 41058 42012
imp 42026 89
all 42027
imp 42028 89
+ 42017 272
= 292 42030
imp 42031 89
all 42032
imp 42033 89
imp 42034 89
imp 42029 42035
imp 42036 89
* 16824 292
s 42038
= 41816 42039
imp 42040 89
all 42041
imp 42042 89
* 1 42039
+ 42044 271
= 282 42045
imp 42046 89
all 42047
imp 42048 89
imp 42049 89
imp 42043 42050
imp 42051 89
= 7 42039
imp 42053 89
all 42054
imp 42055 89
+ 42044 5
= 282 42057
imp 42058 89
all 42059
imp 42060 89
imp 42061 89
imp 42056 42062
imp 42063 89
imp 42064 9539
imp 42052 42065
* 40415 282
s 42067
= 180 42068
imp 42069 89
all 42070
imp 42071 89
* 1 42068
+ 42073 17
= 281 42074
imp 42075 89
all 42076
imp 42077 89
imp 42078 89
imp 42072 42079
imp 42080 89
= 7 42068
imp 42082 89
all 42083
imp 42084 89
+ 42073 5
= 281 42086
imp 42087 89
all 42088
imp 42089 89
imp 42090 89
imp 42085 42091
imp 42092 89
imp 42093 115
imp 42081 42094
all 42095
spec 41922 281 41943
spec 42096 273 42097
spec 42066 1 42098
* 16840 282
s 42100
= 41058 42101
imp 42102 89
all 42103
imp 42104 89
* 1 42101
+ 42106 272
= 281 42107
imp 42108 89
all 42109
imp 42110 89
imp 42111 89
imp 42105 42112
imp 42113 89
= 17869 16840
imp 42115 89
all 42116
imp 42117 89
= 31690 16824
imp 42119 89
all 42120
imp 42121 89
* 16824 281
s 42123
= 7 42124
imp 42125 89
all 42126
imp 42127 89
* 1 42124
+ 42129 5
= 280 42130
imp 42131 89
all 42132
imp 42133 89
imp 42134 89
imp 42128 42135
imp 42136 89
imp 42137 42064
imp 42122 42138
= 180 40415
imp 42140 89
all 42141
imp 42142 89
imp 41369 1268
imp 42143 42144
all 42145
spec 42146 281 3273
spec 42139 273 42147
spec 97 15989 3273
mp 42118 42148 42149
mp 42114 42150 3273
mp 42037 42099 42151
s 37487
= 180 42153
imp 42154 89
all 42155
imp 42156 89
* 1 42153
+ 42158 17
= 282 42159
imp 42160 89
all 42161
imp 42162 89
imp 42163 89
imp 42157 42164
imp 42165 89
subst 42166 17 281 3273 3273
mp 42025 42152 42167
subst 42010 273 1 42168 3273
subst 41799 272 5 41965 42169
mp 875 3273 42170
intro 42171
mp 41196 41754 42172
intro 42173
dne 42174
intro 42175
intro 42176
intro 42177
gen 42178
gen 42179
gen 42180
mp 22691 41194 42181
intro 42182
mp 40923 41193 42183
intro 42184
mp 40926 41135 42185
intro 42186
mp 40929 41134 42187
intro 42188
mp 41132 41133 42189
intro 42190
intro 42191
mp 40956 3273 3273
intro 42193
intro 42194
mp 40958 3273 42195
intro 42196
dne 42197
mp 40956 42192 42198
intro 42199
intro 41194
intro 42201
mp 40958 3273 42202
intro 42203
dne 42204
mp 40921 42200 42205
intro 42206
mp 40959 42207 3273
mp 41093 3273 42208
intro 42209
gen 42210
mp 40961 3273 42211
intro 42212
dne 42213
mp 41057 3273 42214
intro 42215
gen 42216
mp 40964 41022 42217
intro 42218
dne 42219
intro 42220
mp 1503 3273 32848
intro 42222
dne 42223
mp 959 42221 42224
intro 42225
mp 1502 3273 3273
intro 42227
intro 42228
mp 1503 3273 42229
intro 42230
dne 42231
mp 1502 42226 42232
intro 42233
mp 1504 3273 3273
intro 42235
intro 42236
mp 1506 3273 42237
intro 42238
dne 42239
mp 1504 42234 42240
intro 42241
mp 1506 3273 22787
intro 42243
dne 42244
mp 936 42242 42245
intro 42246
mp 1507 3273 3273
intro 42248
intro 42249
mp 1509 3273 42250
intro 42251
dne 42252
mp 1507 42247 42253
intro 42254
mp 1509 3273 32885
intro 42256
dne 42257
mp 922 42255 42258
intro 42259
mp 1510 42260 3273
mp 40935 3273 42261
intro 42262
gen 42263
mp 1512 3273 42264
intro 42265
dne 42266
mp 40909 3273 42267
intro 42268
gen 42269
mp 1515 3273 42270
intro 42271
dne 42272
intro 42273
intro 42274
gen 42275
gen 42276
gen 42277
gen 42278
mp 1562 40875 42279
intro 42280
imp 1113 1023
imp 518 42282
all 42283
+ 3633 1
= 42285 5
imp 42286 89
all 42287
imp 42288 89
imp 42289 89
imp 42284 42290
imp 42291 89
imp 42292 89
imp 518 42293
imp 42294 89
imp 42295 89
all 42296
+ 282 123
+ 42298 1
= 42299 5
imp 42300 89
all 42301
imp 42302 89
imp 42303 89
imp 1026 42304
imp 42305 89
imp 42306 89
imp 518 42307
imp 42308 89
imp 42309 89
all 42310
imp 42311 89
spec 1036 124 3273
spec 42312 5 42313
= 180 281
imp 42315 89
all 42316
imp 42317 89
imp 41369 1079
imp 42318 42319
all 42320
all 42321
imp 42322 89
imp 2749 42323
imp 42324 89
imp 42325 89
all 42326
imp 42327 89
imp 42328 89
all 42329
imp 42330 89
imp 1423 1376
imp 1408 42332
all 42333
all 42334
imp 42335 89
all 42336
imp 15829 1023
imp 518 42338
all 42339
imp 41369 1376
imp 42318 42341
all 42342
all 42343
imp 42344 89
all 42345
imp 42346 89
imp 37414 42347
imp 42340 42348
imp 518 42349
= 5037 5
imp 42351 89
all 42352
imp 42353 89
imp 41556 1376
imp 1253 42355
all 42356
all 42357
imp 42358 89
all 42359
imp 42360 89
imp 42354 42361
imp 1026 42362
imp 518 42363
all 42364
= 271 1261
imp 42366 89
all 42367
imp 42368 89
imp 42369 89
imp 1259 42370
imp 42371 89
imp 42372 1376
imp 1253 42373
all 42374
all 42375
imp 42376 89
all 42377
imp 42378 89
imp 40469 42379
imp 1026 42380
imp 518 42381
all 42382
all 42383
spec 1389 138 3273
spec 42384 123 42385
spec 42365 17 42386
spec 42350 1 42387
mp 518 42388 3273
mp 42284 42389 3273
= 3900 3633
imp 42391 89
all 42392
imp 42393 89
= 3889 42298
imp 42395 89
all 42396
imp 42397 89
imp 42303 37414
imp 42398 42399
= 5037 17
imp 42401 89
all 42402
imp 42403 89
imp 119 42354
imp 42404 42405
all 42406
spec 136 138 3273
spec 42407 3320 42408
spec 42400 1 42409
= 3320 3320
spec 42392 5 3273
refl 3320
law 42413
mp 42411 42412 42414
intro 42415
mp 42394 42410 42416
mp 42289 42417 3273
mp 4919 42390 42418
= 1490 22888
imp 42420 89
all 42421
imp 42422 89
+ 22893 292
= 17 42424
imp 42425 89
all 42426
imp 42427 89
imp 42428 89
imp 42423 42429
imp 42430 89
= 180 280
imp 42432 89
all 42433
imp 42434 89
imp 41556 1079
imp 42435 42436
all 42437
all 42438
imp 42439 89
imp 42431 42440
imp 42441 89
imp 42442 89
all 42443
imp 42444 89
imp 42445 89
all 42446
imp 42447 89
= 924 40170
imp 42449 89
all 42450
imp 42451 89
+ 40175 138
= 5 42453
imp 42454 89
all 42455
imp 42456 89
imp 42457 89
imp 42452 42458
imp 42459 89
= 138 40945
imp 42461 89
all 42462
imp 42463 89
imp 42464 89
imp 40943 42465
imp 42466 89
= 123 40945
imp 42468 89
all 42469
imp 42470 89
imp 42471 89
imp 40943 42472
imp 42473 89
imp 42467 42474
imp 42318 42475
all 42476
all 42477
imp 42478 89
imp 42460 42479
imp 42480 89
imp 42481 89
all 42482
imp 15829 1165
imp 518 42484
all 42485
imp 15902 1239
imp 518 42487
all 42488
= 180 40208
imp 42490 89
all 42491
imp 42492 89
+ 40213 17
= 5 42494
imp 42495 89
all 42496
imp 42497 89
imp 42498 89
imp 42493 42499
imp 42500 89
= 292 1261
imp 42502 89
all 42503
imp 42504 89
imp 42505 89
imp 1259 42506
imp 42507 89
imp 42508 1275
imp 42435 42509
all 42510
all 42511
imp 42512 89
imp 42501 42513
imp 42514 89
imp 42515 89
all 42516
imp 42517 89
imp 1019 42518
imp 42489 42519
imp 349 42520
imp 1019 1117
imp 518 42522
all 42523
= 180 1133
imp 42525 89
all 42526
imp 42527 89
+ 40249 17
= 5 42529
imp 42530 89
all 42531
imp 42532 89
imp 42533 89
imp 42528 42534
imp 42535 89
= 282 1416
imp 42537 89
all 42538
imp 42539 89
imp 42540 89
imp 1414 42541
imp 42542 89
= 123 1416
imp 42544 89
all 42545
imp 42546 89
imp 42547 89
imp 1414 42548
imp 42549 89
imp 42543 42550
imp 1253 42551
all 42552
all 42553
imp 42554 89
imp 42536 42555
imp 42556 89
imp 42557 89
all 42558
imp 42559 89
imp 1113 42560
imp 42524 42561
imp 345 42562
all 42563
spec 1291 1 3273
spec 1290 5 42565
spec 42564 123 42566
spec 42521 17 42567
mp 353 42568 3273
mp 42486 42569 3273
= 42299 17
imp 42571 89
all 42572
imp 42573 89
= 124 42298
imp 42575 89
all 42576
imp 42577 89
+ 281 138
= 139 42579
imp 42580 89
all 42581
imp 42582 89
+ 42579 1
= 42584 5
imp 42585 89
all 42586
imp 42587 89
imp 42588 1361
imp 42583 42589
imp 119 4919
imp 4851 42591
all 42592
spec 136 17 3273
spec 42593 3633 42594
spec 42590 5 42595
+ 17 292
= 42597 3633
spec 42576 292 3273
= 124 3421
spec 15 17 3273
spec 42600 292 42601
mp 42598 42599 42602
intro 42603
mp 42578 42596 42604
mp 42574 42605 3273
mp 128 42570 42606
= 1518 23031
imp 42608 89
all 42609
imp 42610 89
+ 23036 282
= 17 42612
imp 42613 89
all 42614
imp 42615 89
imp 42616 89
imp 42611 42617
imp 42618 89
= 180 273
imp 42620 89
all 42621
imp 42622 89
* 179 272
s 42624
= 7 42625
imp 42626 89
all 42627
imp 42628 89
* 1 42625
+ 42630 5
= 271 42631
imp 42632 89
all 42633
imp 42634 89
imp 42635 89
imp 42629 42636
imp 42637 89
imp 42638 1079
imp 42623 42639
all 42640
all 42641
imp 42642 89
imp 42619 42643
imp 42644 89
imp 42645 89
all 42646
imp 42647 89
imp 42648 89
all 42649
imp 42650 89
spec 42649 1 3273
imp 41369 42474
imp 42318 42653
all 42654
all 42655
imp 42656 89
imp 42460 42657
imp 42658 89
spec 42443 17 3273
mp 42460 3273 3273
= 292 41204
imp 42662 89
all 42663
imp 42664 89
imp 42665 89
imp 41202 42666
imp 42667 89
= 138 41204
imp 42669 89
all 42670
imp 42671 89
imp 42672 89
imp 41202 42673
imp 42674 89
imp 42668 42675
imp 2753 42676
= 292 1416
imp 42678 89
all 42679
imp 42680 89
imp 42681 89
imp 1414 42682
imp 42683 89
imp 42543 42684
imp 42623 42685
all 42686
spec 42687 5 3273
spec 42677 1 42688
mp 42318 42689 3273
imp 41331 42668
imp 2753 42691
imp 42638 42543
imp 42623 42693
all 42694
spec 42695 5 3273
spec 42692 1 42696
mp 42318 42697 3273
mp 41369 42698 3273
mp 42467 42690 42699
intro 42700
intro 42701
gen 42702
gen 42703
mp 42656 42661 42704
intro 42705
mp 42659 42660 42706
intro 42707
mp 42445 42652 42708
intro 42709
intro 42710
mp 42478 3273 3273
intro 42712
intro 42713
mp 42480 3273 42714
intro 42715
dne 42716
mp 42478 42711 42717
intro 42718
intro 42661
intro 42720
mp 42480 3273 42721
intro 42722
dne 42723
mp 42460 42719 42724
intro 42725
mp 42481 42726 3273
mp 42651 3273 42727
intro 42728
gen 42729
mp 42483 42607 42730
intro 42731
dne 42732
mp 42448 3273 42733
intro 42734
gen 42735
mp 42337 42419 42736
intro 42737
dne 42738
intro 42739
mp 42289 3273 3273
intro 42741
intro 42742
mp 42291 3273 42743
intro 42744
dne 42745
mp 42289 42740 42746
intro 42747
mp 42284 3273 3273
intro 42749
intro 42750
mp 42291 3273 42751
intro 42752
dne 42753
mp 42284 42748 42754
intro 42755
mp 42292 3273 3273
intro 42757
intro 42758
mp 42294 3273 42759
intro 42760
dne 42761
mp 42292 42756 42762
intro 42763
mp 42294 3273 16029
intro 42765
dne 42766
mp 518 42764 42767
intro 42768
mp 42295 42769 3273
mp 42331 3273 42770
intro 42771
gen 42772
mp 42297 42314 42773
intro 42774
dne 42775
gen 42776
gen 42777
gen 42778
gen 42779
mp 1440 42281 42780
intro 42781
imp 1423 42474
imp 16837 42783
all 42784
all 42785
imp 42786 89
all 42787
imp 42788 89
imp 1019 42789
all 42790
= 25 17
imp 42792 89
all 42793
imp 42794 89
spec 42790 5 3273
spec 97 5 3273
mp 42795 42796 42797
intro 42798
= 180 923
imp 42800 89
all 42801
imp 42802 89
imp 42803 42783
all 42804
all 42805
imp 42806 89
all 42807
imp 42808 89
imp 1172 42809
imp 42790 42810
all 42811
= 2 17
imp 42813 89
all 42814
imp 42815 89
= 180 0
imp 42817 89
all 42818
imp 42819 89
imp 42820 1377
all 42821
all 42822
imp 42823 89
all 42824
imp 42825 89
imp 42816 42826
ind 42790
= 0 1072
imp 42829 89
all 42830
imp 42831 89
imp 42832 89
imp 1061 42833
imp 42834 89
imp 40952 42835
imp 42820 42836
all 42837
all 42838
spec 42824 0 3273
= 180 17
imp 42841 89
all 42842
imp 42843 89
spec 192 5 3273
imp 102 12193
imp 795 42846
= 924 17
imp 42848 89
all 42849
imp 42850 89
imp 119 37360
imp 42851 42852
all 42853
spec 136 6 3273
spec 42854 0 42855
spec 42847 5 42856
mp 42820 42857 3273
spec 102 5 3273
mp 42816 42858 42859
mp 42844 42845 42860
intro 42861
dne 42862
intro 42863
intro 42864
gen 42865
gen 42866
mp 42839 42840 42867
intro 42868
intro 42869
mp 42827 42828 42870
mp 1019 3273 3273
= 180 1301
imp 42873 89
all 42874
imp 42875 89
imp 41369 1275
imp 42876 42877
all 42878
all 42879
imp 42880 89
all 42881
imp 42882 89
imp 41211 89
all 42884
imp 1423 89
all 42886
imp 42887 89
= 273 1072
imp 42889 89
all 42890
imp 42891 89
imp 42892 89
imp 1061 42893
imp 42894 89
imp 42895 89
all 42896
imp 42897 89
all 42898
spec 1089 292 3273
spec 42899 138 42900
spec 42888 5 42901
= 180 1517
imp 42903 89
all 42904
imp 42905 89
imp 41556 42550
imp 42906 42907
all 42908
all 42909
imp 42910 89
all 42911
imp 42912 89
= 5 41604
imp 42914 89
all 42915
imp 42916 89
imp 42917 89
imp 41602 42918
imp 42919 89
imp 42684 42550
imp 1408 42921
all 42922
all 42923
imp 42924 89
imp 42920 42925
imp 42926 89
imp 42927 89
all 42928
= 59 282
imp 42930 89
all 42931
imp 42932 89
imp 15829 42933
imp 518 42934
all 42935
= 5 41631
imp 42937 89
all 42938
imp 42939 89
imp 42940 89
imp 41629 42941
imp 42942 89
= 282 41362
imp 42944 89
all 42945
imp 42946 89
imp 42947 89
imp 41360 42948
imp 42949 89
= 123 41362
imp 42951 89
all 42952
imp 42953 89
imp 42954 89
imp 41360 42955
imp 42956 89
imp 42950 42957
imp 42318 42958
all 42959
all 42960
imp 42961 89
imp 42943 42962
imp 42963 89
imp 42964 89
all 42965
imp 42966 89
imp 15829 42967
imp 42936 42968
imp 2599 42969
= 59 281
imp 42971 89
all 42972
imp 42973 89
imp 1019 42974
imp 518 42975
all 42976
= 5 41899
imp 42978 89
all 42979
imp 42980 89
imp 42981 89
imp 41897 42982
imp 42983 89
= 281 41549
imp 42985 89
all 42986
imp 42987 89
imp 42988 89
imp 41547 42989
imp 42990 89
= 123 41549
imp 42992 89
all 42993
imp 42994 89
imp 42995 89
imp 41547 42996
imp 42997 89
imp 42991 42998
imp 1253 42999
all 43000
all 43001
imp 43002 89
imp 42984 43003
imp 43004 89
imp 43005 89
all 43006
imp 43007 89
imp 15902 43008
imp 42977 43009
imp 2435 43010
all 43011
= 280 1261
imp 43013 89
all 43014
imp 43015 89
imp 43016 89
imp 1259 43017
imp 43018 89
imp 43019 1275
imp 1253 43020
all 43021
all 43022
imp 43023 89
imp 1249 43024
imp 43025 89
imp 43026 89
all 43027
imp 43028 89
imp 1019 43029
imp 1242 43030
imp 349 43031
all 43032
all 43033
spec 1291 5 3273
spec 43034 123 43035
spec 43012 17 43036
spec 42970 1 43037
mp 345 43038 3273
imp 2874 42933
imp 518 43040
spec 43041 1 3273
mp 518 43042 3273
= 139 282
imp 43044 89
all 43045
imp 43046 89
= 25 292
imp 43048 89
all 43049
imp 43050 89
imp 4919 119
imp 43051 43052
spec 136 1 3273
spec 135 123 43054
spec 43053 292 43055
mp 1113 43056 3273
mp 43047 43057 3273
mp 15902 43043 43058
intro 43059
intro 43060
gen 43061
mp 1120 43039 43062
= 5037 138
imp 43064 89
all 43065
imp 43066 89
= 25 280
imp 43068 89
all 43069
imp 43070 89
imp 40469 119
imp 43071 43072
spec 135 282 43054
spec 43073 123 43074
= 8 280
imp 43076 89
all 43077
imp 43078 89
imp 41260 43079
imp 41369 16244
all 43081
imp 41379 16261
all 43083
all 43084
spec 1296 282 3273
spec 43085 292 43086
spec 43082 17 43087
spec 43080 1 43088
mp 41211 43089 3273
mp 2874 43075 43090
mp 43067 43091 3273
mp 1113 43063 43092
imp 42638 42957
imp 40939 43094
all 43095
all 43096
imp 43097 89
all 43098
imp 43099 89
spec 43098 1 3273
= 5 292
imp 43102 89
= 282 40442
imp 43104 89
all 43105
imp 43106 89
imp 43107 89
imp 40440 43108
imp 43109 89
= 138 40442
imp 43111 89
all 43112
imp 43113 89
imp 43114 89
imp 40440 43115
imp 43116 89
imp 43110 43117
imp 1758 43118
= 292 41549
imp 43120 89
all 43121
imp 43122 89
imp 43123 89
imp 41547 43124
imp 43125 89
imp 42991 43126
imp 42435 43127
all 43128
spec 43129 5 3273
spec 43119 1 43130
mp 1408 43131 3273
* 775 272
s 43133
= 7 43134
imp 43135 89
all 43136
imp 43137 89
* 1 43134
+ 43139 5
= 271 43140
imp 43141 89
all 43142
imp 43143 89
imp 43144 89
imp 43138 43145
imp 43146 89
imp 43147 43110
imp 1758 43148
* 179 271
s 43150
= 7 43151
imp 43152 89
all 43153
imp 43154 89
* 1 43151
+ 43156 5
= 370 43157
imp 43158 89
all 43159
imp 43160 89
imp 43161 89
imp 43155 43162
imp 43163 89
imp 43164 42991
imp 42435 43165
all 43166
spec 43167 5 3273
spec 43149 1 43168
mp 1408 43169 3273
mp 41556 43170 3273
mp 42684 43132 43171
intro 43172
= 25 282
imp 43174 89
all 43175
imp 43176 89
imp 263 12193
imp 132 43178
spec 221 5 3273
spec 43179 292 43180
= 776 6
imp 43182 89
all 43183
imp 43184 89
imp 43185 132
spec 1007 5 3273
spec 43186 292 43187
mp 42906 43188 3273
mp 43177 43181 43189
mp 43103 43190 3273
mp 1408 43173 43191
mp 42550 3273 43192
intro 43193
* 6 280
s 43195
= 180 43196
imp 43197 89
all 43198
imp 43199 89
* 1 43196
+ 43201 17
= 138 43202
imp 43203 89
all 43204
imp 43205 89
imp 43206 89
imp 43200 43207
imp 43208 89
subst 6341 5 292 3273 6343
* 1517 273
s 43211
= 7 43212
imp 43213 89
all 43214
imp 43215 89
* 1 43212
+ 43217 5
= 272 43218
imp 43219 89
all 43220
imp 43221 89
imp 43222 89
imp 43216 43223
imp 43224 89
* 15989 280
s 43226
= 7 43227
imp 43228 89
all 43229
imp 43230 89
* 1 43227
+ 43232 5
= 138 43233
imp 43234 89
all 43235
imp 43236 89
imp 43237 89
imp 43231 43238
imp 43239 89
= 924 43212
imp 43241 89
all 43242
imp 43243 89
+ 43217 138
= 272 43245
imp 43246 89
all 43247
imp 43248 89
imp 43249 89
imp 43244 43250
imp 43251 89
* 15989 272
s 43253
= 1490 43254
imp 43255 89
all 43256
imp 43257 89
* 1 43254
+ 43259 292
= 271 43260
imp 43261 89
all 43262
imp 43263 89
imp 43264 89
imp 43258 43265
imp 43266 89
= 7 43254
imp 43268 89
all 43269
imp 43270 89
+ 43259 5
= 271 43272
imp 43273 89
all 43274
imp 43275 89
imp 43276 89
imp 43271 43277
imp 43278 89
imp 43279 4939
imp 43267 43280
* 16840 271
s 43282
= 180 43283
imp 43284 89
all 43285
imp 43286 89
* 1 43283
+ 43288 17
= 370 43289
imp 43290 89
all 43291
imp 43292 89
imp 43293 89
imp 43287 43294
imp 43295 89
= 7 43283
imp 43297 89
all 43298
imp 43299 89
+ 43288 5
= 370 43301
imp 43302 89
all 43303
imp 43304 89
imp 43305 89
imp 43300 43306
imp 43307 89
imp 43308 115
imp 43296 43309
all 43310
* 775 370
s 43312
= 180 43313
imp 43314 89
all 43315
imp 43316 89
* 1 43313
+ 43318 17
= 369 43319
imp 43320 89
all 43321
imp 43322 89
imp 43323 89
imp 43317 43324
imp 43325 89
= 7 43313
imp 43327 89
all 43328
imp 43329 89
+ 43318 5
= 369 43331
imp 43332 89
all 43333
imp 43334 89
imp 43335 89
imp 43330 43336
imp 43337 89
imp 43338 115
imp 43326 43339
all 43340
all 43341
= 479 1208
imp 43343 89
all 43344
imp 43345 89
imp 43346 89
imp 1207 43347
imp 43348 89
= 479 819
imp 43350 89
all 43351
imp 43352 89
imp 43353 89
imp 817 43354
imp 43355 89
imp 43356 115
imp 43349 43357
all 43358
all 43359
all 43360
spec 1356 273 3273
spec 43361 280 43362
spec 43342 292 43363
spec 43311 123 43364
spec 43281 1 43365
mp 43252 43366 3273
mp 43225 43367 3273
subst 43240 123 1 43368 3273
intro 43369
* 6 272
s 43371
= 180 43372
imp 43373 89
all 43374
imp 43375 89
* 1 43372
+ 43377 17
= 271 43378
imp 43379 89
all 43380
imp 43381 89
imp 43382 89
imp 43376 43383
imp 43384 89
= 1 282
refl 292
law 43387
subst 43386 292 5 43210 43388
subst 43385 5 292 43389 3273
mp 43225 43370 43390
subst 43209 292 5 43210 43391
mp 42550 3273 43392
intro 43393
mp 43103 43194 43394
intro 43395
dne 43396
intro 43397
intro 43398
gen 43399
gen 43400
mp 42910 43101 43401
intro 43402
intro 43403
mp 42924 3273 3273
intro 43405
intro 43406
mp 42926 3273 43407
intro 43408
dne 43409
mp 42924 43404 43410
intro 43411
mp 42920 3273 3273
intro 43413
intro 43414
mp 42926 3273 43415
intro 43416
dne 43417
mp 42920 43412 43418
intro 43419
mp 42927 43420 3273
mp 43100 3273 43421
intro 43422
gen 43423
mp 42929 43093 43424
intro 43425
dne 43426
mp 42913 3273 43427
intro 43428
gen 43429
mp 42885 42902 43430
intro 43431
dne 43432
mp 42883 3273 43433
intro 43434
gen 43435
mp 42788 42872 43436
intro 43437
dne 43438
intro 43439
= 25 179
imp 43441 89
all 43442
imp 43443 89
imp 197 119
imp 43444 43445
spec 135 204 43054
spec 43446 17 43447
spec 113 1 3273
mp 113 43448 43449
mp 1172 43450 3273
mp 1019 43440 43451
intro 43452
intro 43453
gen 43454
mp 42812 42871 43455
mp 42791 42799 43456
intro 43457
intro 43458
intro 43459
gen 43460
gen 43461
gen 43462
gen 43463
mp 1390 42782 43464
intro 43465
+ 1216 5
= 43467 292
imp 43468 89
all 43469
imp 43470 89
imp 43471 89
imp 817 43472
imp 43473 89
+ 1216 17
= 43475 292
imp 43476 89
all 43477
imp 43478 89
imp 43479 89
imp 1207 43480
imp 43481 89
= 776 41598
imp 43483 89
all 43484
imp 43485 89
* 41598 1
+ 43487 123
= 43488 282
imp 43489 89
all 43490
imp 43491 89
imp 43492 89
imp 43486 43493
imp 43494 89
+ 43487 5
= 43496 282
imp 43497 89
all 43498
imp 43499 89
imp 43500 89
imp 41615 43501
imp 43502 89
imp 43503 262
imp 43495 43504
* 41625 1
+ 43506 17
= 43507 281
imp 43508 89
all 43509
imp 43510 89
imp 43511 89
imp 41629 43512
imp 43513 89
+ 43506 5
= 43515 281
imp 43516 89
all 43517
imp 43518 89
imp 43519 89
imp 41642 43520
imp 43521 89
imp 43522 115
imp 43514 43523
all 43524
= 1325 280
imp 43526 89
all 43527
imp 43528 89
imp 43529 89
imp 1324 43530
imp 43531 89
= 1043 280
imp 43533 89
all 43534
imp 43535 89
imp 43536 89
imp 1041 43537
imp 43538 89
imp 43539 115
imp 43532 43540
all 43541
all 43542
spec 1344 138 3273
spec 43543 1056 43544
spec 43525 5 43545
spec 43505 1 43546
imp 41623 43503
* 1255 1
+ 43549 5
= 43550 281
imp 43551 89
all 43552
imp 43553 89
imp 43554 89
imp 1259 43555
imp 43556 89
imp 1268 43557
all 43558
= 280 1072
imp 43560 89
all 43561
imp 43562 89
imp 43563 89
imp 1061 43564
imp 43565 89
= 1063 280
imp 43567 89
all 43568
imp 43569 89
imp 43570 89
imp 1061 43571
imp 43572 89
imp 43566 43573
all 43574
all 43575
spec 1349 138 3273
spec 43576 123 43577
spec 43559 17 43578
spec 43548 5 43579
mp 1215 43580 3273
mp 43482 43547 43581
spec 43548 1 43579
mp 826 43583 3273
mp 43474 43582 43584
intro 43585
intro 43586
gen 43587
gen 43588
gen 43589
gen 43590
gen 43591
mp 1357 43466 43592
intro 43593
mp 1061 3273 3273
intro 43595
intro 43596
mp 1078 3273 43597
intro 43598
dne 43599
mp 1061 3273 43600
mp 1076 3273 3273
intro 43602
intro 43603
mp 1078 3273 43604
intro 43605
dne 43606
spec 43477 1 3273
* 813 5
+ 43609 17
= 43610 1
subst 35710 138 1072 3273 35712
= 43610 42
= 1216 818
spec 66 1057 3273
spec 43614 1 43615
refl 1063
law 43617
subst 43613 1062 1071 43616 43618
subst 43611 1072 138 43612 43619
mp 1064 43608 43620
intro 43621
mp 43479 3273 43622
intro 43623
gen 43624
mp 1075 43607 43625
intro 43626
dne 43627
mp 1067 43601 43628
intro 43629
intro 43630
gen 43631
gen 43632
gen 43633
gen 43634
mp 1350 43594 43635
intro 43636
imp 1311 89
all 43638
+ 1306 17
= 1307 43640
= 3372 3421
imp 43642 20583
spec 35180 17 35181
spec 43643 1306 43644
* 1301 17
+ 43646 138
= 43647 1
* 1301 1
+ 43649 123
+ 43646 123
= 43650 43651
imp 1019 262
imp 132 43653
spec 225 5 3273
spec 43654 1 43655
= 776 1301
imp 43657 89
all 43658
imp 43659 89
= 924 1517
imp 43661 89
all 43662
imp 43663 89
+ 2735 123
= 43665 282
+ 43649 138
= 43667 282
imp 43668 215
imp 43666 43669
imp 43664 43670
= 1490 15989
imp 43672 89
all 43673
imp 43674 89
+ 22887 138
= 43676 281
* 1517 1
+ 43678 292
= 43679 281
imp 43680 215
imp 43677 43681
imp 43675 43682
all 43683
= 1518 16840
imp 43685 89
all 43686
imp 43687 89
+ 23030 292
= 43689 280
* 15989 1
+ 43691 17
= 43692 280
imp 43693 215
imp 43690 43694
imp 43688 43695
all 43696
all 43697
+ 23069 123
= 43699 273
* 16840 1
+ 43701 17
= 43702 273
imp 43703 215
imp 43700 43704
imp 41689 43705
all 43706
all 43707
all 43708
all 37463
spec 1319 292 3273
spec 43710 138 43711
spec 43709 17 43712
spec 43698 123 43713
spec 43684 1 43714
spec 43671 5 43715
mp 43660 43716 3273
mp 1311 43717 3273
mp 1308 43718 3273
mp 119 43656 43719
= 1490 1517
imp 43721 89
all 43722
imp 43723 89
= 43647 282
= 43650 282
imp 43726 1019
imp 43725 43727
imp 43724 43728
= 1518 15989
imp 43730 89
all 43731
imp 43732 89
+ 22887 292
= 43734 281
+ 43678 138
= 43736 281
imp 43737 215
imp 43735 43738
imp 43733 43739
all 43740
= 29811 16840
imp 43742 89
all 43743
imp 43744 89
+ 23030 282
= 43746 280
imp 43747 43694
imp 43745 43748
all 43749
all 43750
spec 43709 123 43712
spec 43751 17 43752
spec 43741 5 43753
spec 43729 1 43754
mp 1305 43755 3273
mp 1308 43756 3273
mp 1311 43757 3273
mp 215 43720 43758
subst 6341 5 1 43759 6343
refl 1
law 43761
subst 2529 1 5 43760 43762
refl 43640
law 43764
subst 43652 5 1 43763 43765
= 1 43665
refl 1310
law 43768
subst 43767 1310 292 3273 43769
subst 308 1310 43640 43766 43770
subst 43648 292 43640 43771 3273
mp 43641 43645 43772
mp 2650 3273 43773
intro 43774
gen 43775
mp 43639 3273 43776
intro 43777
dne 43778
mp 37 3273 43779
intro 43780
gen 43781
mp 1328 3273 43782
intro 43783
dne 43784
intro 43785
mp 1336 3273 3273
intro 43787
intro 43788
mp 1338 3273 43789
intro 43790
dne 43791
mp 1336 43786 43792
intro 43793
mp 1041 3273 3273
intro 43795
intro 43796
mp 1338 3273 43797
intro 43798
dne 43799
mp 1041 43794 43800
intro 43801
mp 1339 43802 3273
intro 43803
mp 1329 3273 3273
intro 43805
intro 43806
mp 1331 3273 43807
intro 43808
dne 43809
mp 1329 43804 43810
intro 43811
intro 20405
intro 43813
mp 1331 3273 43814
intro 43815
dne 43816
mp 1324 43812 43817
intro 43818
mp 1332 43819 3273
intro 43820
intro 43821
gen 43822
gen 43823
gen 43824
gen 43825
mp 1345 43637 43826
intro 43827
s 43647
+ 43829 1
= 43830 43647
imp 43831 89
all 43832
imp 43833 89
spec 192 1307 3273
+ 43665 1
= 43836 43647
imp 43837 89
all 43838
imp 43839 89
= 43830 43665
imp 43841 89
all 43842
imp 43843 89
* 1517 123
+ 43845 292
s 43846
+ 43847 1
* 1517 17
+ 43849 138
= 43848 43850
imp 43851 89
all 43852
imp 43853 89
+ 43850 1
= 43855 5
imp 43856 89
all 43857
imp 43858 89
= 43848 5
imp 43860 89
all 43861
imp 43862 89
imp 43859 43863
imp 43854 43864
* 15989 138
+ 43866 282
s 43867
+ 43868 1
= 43869 17
imp 43870 89
all 43871
imp 43872 89
= 43869 5
imp 43874 89
all 43875
imp 43876 89
imp 119 43877
imp 43873 43878
all 43879
s 1307
spec 136 43881 3273
spec 43880 1310 43882
spec 43865 1307 43883
+ 43646 1301
+ 43885 1
= 43886 43665
imp 43887 89
all 43888
imp 43889 89
= 43830 43885
imp 43891 89
all 43892
imp 43893 89
+ 43845 1517
= 43848 43895
imp 43896 89
all 43897
imp 43898 89
+ 43895 1
= 43900 5
imp 43901 89
all 43902
imp 43903 89
imp 43904 43863
imp 43899 43905
+ 1306 923
spec 43880 43907 43882
spec 43906 1310 43908
+ 43646 923
+ 43910 1
= 43911 43885
imp 43912 89
all 43913
imp 43914 89
= 43830 43910
imp 43916 89
all 43917
imp 43918 89
+ 43845 1301
= 43848 43920
imp 43921 89
all 43922
imp 43923 89
+ 43920 1
= 43925 5
imp 43926 89
all 43927
imp 43928 89
imp 43929 43863
imp 43924 43930
+ 1306 775
spec 43880 43932 43882
spec 43931 43907 43933
= 43881 43932
= 43829 1
imp 43936 43863
spec 121 43881 3273
spec 43937 43932 43938
= 1 43910
addS 1306 123
law 43941
refl 43932
law 43943
subst 43940 43932 43881 43942 43944
mp 43935 43939 43945
mp 43919 43934 43946
+ 43646 1
= 43948 43646
imp 43949 89
all 43950
imp 43951 89
+ 43845 1
= 43953 43845
imp 43954 89
all 43955
imp 43956 89
+ 43845 5
= 43925 43958
imp 43959 89
all 43960
imp 43961 89
imp 37589 43962
imp 43957 43963
+ 43866 1
= 43965 43866
imp 43966 89
all 43967
imp 43968 89
+ 43866 17
+ 43970 1
+ 43866 5
= 43971 43972
imp 43973 89
all 43974
imp 43975 89
imp 119 43976
imp 43969 43977
all 43978
* 16840 292
+ 43980 1
= 43981 123
imp 43982 89
all 43983
imp 43984 89
+ 43980 17
+ 43986 1
= 43987 146
imp 43988 89
all 43989
imp 43990 89
imp 119 43991
imp 43985 43992
all 43993
all 43994
spec 155 1306 3273
spec 43995 1306 43996
spec 43979 775 43997
spec 43964 923 43998
spec 97 1306 3273
mp 43952 43999 44000
mp 1305 44001 3273
mp 43915 43947 44002
mp 43894 43909 44003
+ 2735 1
= 44005 43665
imp 44006 89
all 44007
imp 44008 89
= 43886 2735
imp 44010 89
all 44011
imp 44012 89
= 43900 43849
imp 44014 89
all 44015
imp 44016 89
+ 43849 1
= 44018 5
imp 44019 89
all 44020
imp 44021 89
imp 44022 43904
imp 44017 44023
+ 43866 15989
+ 44025 1
= 44026 17
imp 44027 89
all 44028
imp 44029 89
= 44026 5
imp 44031 89
all 44032
imp 44033 89
imp 119 44034
imp 44030 44035
all 44036
spec 136 43907 3273
spec 44037 1309 44038
spec 44024 1310 44039
* 1301 179
+ 44041 1
= 44042 2735
imp 44043 89
all 44044
imp 44045 89
= 43886 44041
imp 44047 89
all 44048
imp 44049 89
* 1517 775
= 43900 44051
imp 44052 89
all 44053
imp 44054 89
+ 44051 1
= 44056 5
imp 44057 89
all 44058
imp 44059 89
imp 44060 43904
imp 44055 44061
spec 44037 3317 44038
spec 44062 1309 44063
= 43907 3317
= 43885 1
imp 44066 43904
spec 121 43907 3273
spec 44067 3317 44068
= 1 44041
mulS 923 5
law 44071
refl 3317
law 44073
subst 44070 3317 43907 44072 44074
mp 44065 44069 44075
mp 44050 44064 44076
= 44056 22887
imp 44078 89
all 44079
imp 44080 89
imp 12193 44081
imp 40190 44082
= 29811 15989
imp 44084 89
all 44085
imp 44086 89
* 15989 17
+ 44088 1
= 44089 23030
imp 44090 89
all 44091
imp 44092 89
imp 119 44093
imp 44087 44094
all 44095
= 17869 123
imp 44097 89
all 44098
imp 44099 89
* 16840 17
+ 44101 1
= 44102 159
imp 44103 89
all 44104
imp 44105 89
imp 119 44106
imp 44100 44107
all 44108
all 44109
spec 168 923 3273
spec 44110 923 44111
spec 44096 6 44112
spec 44083 1 44113
spec 97 923 3273
mp 40153 44114 44115
mp 197 44116 3273
mp 44046 44077 44117
mp 44013 44040 44118
= 1310 1310
spec 44007 17 3273
mp 44120 44121 43769
intro 44122
mp 44009 44119 44123
mp 43890 44004 44124
mp 43844 43884 44125
= 1310 1307
= 43665 1
imp 44128 43859
spec 121 1310 3273
spec 44129 1307 44130
= 1 43647
refl 1307
law 44133
subst 44132 1307 292 3273 44134
subst 44128 292 1307 44135 3273
mp 44127 44131 44136
mp 43840 44126 44137
mp 43834 43835 44138
intro 44139
imp 215 89
spec 1299 1 3273
spec 1298 5 44142
mp 44141 44143 3273
mp 197 44140 44144
intro 44145
dne 44146
intro 44147
intro 44148
intro 44149
gen 44150
gen 44151
gen 44152
gen 44153
gen 44154
gen 44155
mp 1320 43828 44156
intro 44157
imp 2529 89
spec 221 1 3273
spec 220 5 44160
mp 215 44161 5073
imp 262 132
spec 121 5 3273
spec 44163 1 44164
subst 2529 1 5 3273 43762
mp 115 44165 44166
mp 119 3273 44167
intro 44168
mp 44159 44162 44169
intro 44170
gen 44171
gen 44172
mp 1300 44158 44173
intro 44174
+ 5 1071
= 44176 138
spec 43049 1071 3273
* 5 813
+ 17 44179
= 44180 1
spec 3722 1071 3723
subst 44181 1072 138 43612 44182
mp 44177 44178 44183
intro 44184
mp 43051 3273 44185
intro 44186
gen 44187
mp 1075 43607 44188
intro 44189
dne 44190
intro 44191
gen 44192
gen 44193
gen 44194
gen 44195
mp 1297 44175 44196
intro 44197
* 42153 1
* 41598 17
s 44200
= 44199 44201
imp 44202 89
all 44203
imp 44204 89
imp 20126 44205
all 44206
imp 44207 89
all 44208
imp 215 1117
imp 518 44210
all 44211
* 6 282
s 44213
* 44214 1
* 41198 17
s 44216
= 44215 44217
imp 44218 89
all 44219
imp 44220 89
imp 1172 44221
all 44222
imp 44223 89
all 44224
imp 44225 89
imp 44212 44226
imp 345 44227
spec 1189 17 3273
spec 44228 5 44229
mp 349 44230 3273
mp 1242 44231 3273
+ 41603 123
= 5 44233
imp 44234 89
all 44235
imp 44236 89
imp 44237 89
imp 43486 44238
imp 44239 89
imp 1423 42550
imp 1408 44241
all 44242
all 44243
imp 44244 89
imp 44240 44245
imp 44246 89
imp 44247 89
all 44248
imp 44249 89
s 43609
* 812 292
+ 44252 17
* 44251 44253
+ 292 44254
= 44255 1208
imp 44256 89
all 44257
imp 44258 89
imp 44259 89
imp 1207 44260
imp 44261 89
* 41625 123
s 44263
* 41624 281
+ 44265 138
* 44264 44266
+ 281 44267
= 44268 1261
imp 44269 89
all 44270
imp 44271 89
imp 44272 89
imp 1259 44273
imp 44274 89
imp 1268 44275
imp 1253 44276
all 44277
all 44278
imp 44279 89
imp 44262 44280
imp 44281 89
s 1062
* 1056 138
+ 44284 5
* 44283 44285
+ 138 44286
spec 44248 44287 3273
= 25 812
imp 44289 89
all 44290
imp 44291 89
imp 132 43185
spec 186 5 3273
spec 44293 1056 44294
= 139 812
imp 44296 89
all 44297
imp 44298 89
= 25 138
imp 44300 89
all 44301
imp 44302 89
imp 4919 132
imp 37406 44304
= 139 17
imp 44306 89
all 44307
imp 44308 89
imp 119 1361
imp 44309 44310
all 44311
spec 136 5 3273
spec 44312 123 44313
spec 44305 1056 44314
mp 44303 44315 3273
+ 41156 1
= 44317 812
imp 44318 89
all 44319
imp 44320 89
= 139 41156
imp 44322 89
all 44323
imp 44324 89
* 51 292
= 3900 44326
imp 44327 89
all 44328
imp 44329 89
+ 44326 1
= 44331 5
imp 44332 89
all 44333
imp 44334 89
imp 44335 4919
imp 44330 44336
= 3889 17
imp 44338 89
all 44339
imp 44340 89
imp 119 37414
imp 44341 44342
all 44343
spec 136 123 3273
spec 44344 35380 44345
spec 44337 1056 44346
= 123 35380
spec 4940 35380 4941
= 1 41156
spec 56 123 3273
refl 35380
law 44352
subst 44350 35380 123 44351 44353
mp 44348 44349 44354
mp 44325 44347 44355
= 139 138
imp 44357 89
all 44358
imp 44359 89
= 44331 1306
imp 44361 89
all 44362
imp 44363 89
imp 4919 44364
imp 37356 44365
+ 5396 1
= 44367 2735
imp 44368 89
all 44369
imp 44370 89
imp 119 44371
imp 41151 44372
all 44373
= 44367 159
imp 44375 89
all 44376
imp 44377 89
imp 119 44378
imp 349 44379
all 44380
all 44381
spec 168 51 3273
spec 44382 179 44383
spec 44374 123 44384
spec 44366 123 44385
spec 983 17 3273
mp 37352 44386 44387
spec 97 123 3273
mp 44360 44388 44389
mp 44321 44356 44390
mp 44299 44316 44391
mp 44292 44295 44392
mp 1207 3273 44393
* 1 44285
+ 44395 138
* 44396 1057
+ 44397 5
= 44287 44398
spec 44257 44396 3273
s 1216
* 44401 44253
+ 292 44402
* 1 44253
+ 44404 292
* 44405 813
+ 44406 17
= 44403 44407
s 43487
* 41597 282
+ 44410 5
* 44409 44411
+ 282 44412
* 1 44411
+ 44414 282
* 44415 41598
+ 44416 5
= 44413 44417
all 44418
s 43506
* 41624 17
+ 44421 5
* 44420 44422
+ 17 44423
* 1 44422
+ 44425 17
* 44426 41625
+ 44427 5
= 44424 44428
all 44429
all 44430
spec 1202 1056 3273
spec 44431 138 44432
spec 44419 5 44433
spec 44408 1 44434
mp 44399 44400 44435
intro 44436
mp 44259 44394 44437
intro 44438
mp 44262 3273 44439
= 43549 44267
imp 44441 89
all 44442
imp 44443 89
* 41893 1
= 44445 5
imp 44446 89
all 44447
imp 44448 89
+ 280 5
= 44450 41899
imp 44451 89
all 44452
imp 44453 89
imp 44454 89
imp 41897 44455
imp 44456 89
imp 44449 44457
imp 41906 44458
+ 44410 123
* 44201 44460
* 923 280
s 44462
= 180 44463
imp 44464 89
all 44465
imp 44466 89
* 1 44463
+ 44468 17
= 273 44469
imp 44470 89
all 44471
imp 44472 89
imp 44473 89
imp 44467 44474
imp 44475 89
* 44463 1
= 44477 5
imp 44478 89
all 44479
imp 44480 89
= 38074 44469
imp 44482 89
all 44483
imp 44484 89
imp 44485 89
imp 44467 44486
imp 44487 89
imp 44481 44488
imp 44476 44489
all 44490
= 180 41318
imp 44492 89
all 44493
imp 44494 89
+ 41323 17
= 272 44496
imp 44497 89
all 44498
imp 44499 89
imp 44500 89
imp 44495 44501
imp 44502 89
* 41318 1
= 44504 5
imp 44505 89
all 44506
imp 44507 89
+ 272 5
= 44509 44496
imp 44510 89
all 44511
imp 44512 89
imp 44513 89
imp 44495 44514
imp 44515 89
imp 44508 44516
imp 44503 44517
all 44518
all 44519
= 271 1208
imp 44521 89
all 44522
imp 44523 89
imp 44524 89
imp 1207 44525
imp 44526 89
+ 271 5
= 44528 1208
imp 44529 89
all 44530
imp 44531 89
imp 44532 89
imp 1207 44533
imp 44534 89
imp 1220 44535
imp 44527 44536
all 44537
all 44538
all 44539
spec 1234 282 3273
spec 44540 292 44541
spec 44520 5 44542
spec 44491 1 44543
spec 44459 44461 44544
mp 1268 44545 3273
= 43549 44264
imp 44547 89
all 44548
imp 44549 89
* 41654 138
s 44551
= 44445 44552
imp 44553 89
all 44554
imp 44555 89
* 44552 5
= 44445 44557
imp 44558 89
all 44559
imp 44560 89
imp 44556 44561
= 44477 17
imp 44563 89
all 44564
imp 44565 89
= 44477 69
imp 44567 89
all 44568
imp 44569 89
imp 44566 44570
all 44571
spec 1004 42153 3273
spec 44572 44201 44573
spec 44562 44460 44574
= 7 282
imp 44576 89
all 44577
imp 44578 89
* 6 281
s 44580
* 44581 1
= 44582 44552
imp 44583 89
all 44584
imp 44585 89
imp 44579 44586
spec 44587 5 3273
mp 1253 44588 3273
mp 44550 44575 44589
mp 44444 44546 44590
intro 44591
intro 44592
gen 44593
gen 44594
mp 44279 44440 44595
intro 44596
mp 44282 44288 44597
intro 44598
mp 44250 3273 44599
intro 44600
gen 44601
mp 44209 44232 44602
intro 44603
dne 44604
intro 44605
intro 44606
intro 44607
gen 44608
gen 44609
gen 44610
gen 44611
mp 1292 44198 44612
intro 44613
mp 1207 3273 3273
intro 44615
intro 44616
mp 1214 3273 44617
intro 44618
dne 44619
mp 1207 3273 44620
mp 1212 3273 3273
intro 44622
intro 44623
mp 1214 3273 44624
intro 44625
dne 44626
= 4392 44233
imp 44628 89
all 44629
imp 44630 89
= 43487 17
imp 44632 89
all 44633
+ 281 123
+ 41630 138
= 44635 44636
imp 44637 89
all 44638
imp 44639 89
* 8 41598
+ 44641 123
= 4392 44642
spec 44638 8 3273
* 18 41625
+ 44645 138
= 3421 44646
* 5 41598
+ 44648 123
subst 3926 282 44649 3273 3928
* 17 41625
+ 44651 138
+ 44652 1
= 44653 44646
* 41625 5
= 1 44655
refl 43487
law 44657
subst 44656 43487 17 3273 44658
subst 4814 17 43487 44659 4816
+ 44652 44655
= 44661 1
* 1 5236
* 5 5236
+ 3843 123
+ 44664 44665
+ 5 44666
+ 3867 44667
+ 44663 44668
+ 1 44669
= 1 44646
= 44646 1
+ 44664 3843
+ 5 44673
+ 3867 44674
+ 44663 44675
+ 1 44676
+ 44677 123
* 5 2615
* 17 2615
+ 44680 5644
+ 17 44681
+ 27304 44682
+ 44679 44683
+ 5 44684
+ 44685 138
= 44686 1
+ 44676 123
+ 1 44688
+ 44684 138
+ 5 44690
= 44691 8
= 44690 1
+ 44675 123
+ 44663 44694
+ 44683 138
+ 44679 44696
+ 44679 1
= 44697 44698
= 44696 1
+ 44674 123
+ 3867 44701
+ 44682 138
+ 27304 44703
= 44704 27335
= 44703 1
+ 44673 123
+ 5 44707
+ 44681 138
+ 17 44709
= 44710 25
+ 44681 1
+ 44680 6383
= 44712 44713
* 123 4230
+ 44715 5
+ 44716 1
+ 44715 8
= 44717 44718
all 44719
spec 23 44664 3273
spec 44720 3843 44721
spec 44714 123 44722
refl 44708
law 44724
subst 44711 44707 44666 44723 44725
+ 44682 1
+ 17 44712
= 44727 44728
= 170 3731
all 44730
spec 23 5 3273
spec 44731 44673 44732
spec 44729 123 44733
subst 44706 44708 44667 44726 44734
refl 44702
law 44736
subst 44705 44701 44667 44735 44737
+ 44683 1
+ 27304 44727
= 44739 44740
spec 27313 44674 27314
spec 44741 123 44742
subst 44700 44702 44668 44738 44743
refl 44695
law 44745
subst 44699 44694 44668 44744 44746
+ 44684 1
+ 44679 44739
= 44748 44749
* 17 4230
+ 44751 5
+ 44752 1
+ 44751 8
= 44753 44754
all 44755
spec 23 44663 3273
spec 44756 44675 44757
spec 44750 123 44758
subst 44693 44695 44669 44747 44759
refl 44689
law 44761
subst 44692 44688 44669 44760 44762
+ 44685 1
+ 5 44748
= 44764 44765
spec 22 44676 3397
spec 44766 123 44767
subst 44687 44689 44670 44763 44768
= 44646 3372
= 44645 1
+ 5236 292
+ 51 44772
* 13 44773
+ 2615 282
+ 51 44775
* 3746 44776
= 44777 1
+ 44663 3867
+ 1 44779
+ 44780 44674
+ 44679 27304
+ 5 44782
+ 44783 44682
= 44784 1
+ 44779 44674
+ 1 44786
+ 44782 44682
+ 5 44788
= 44789 8
+ 44782 1
+ 44679 27335
= 44791 44792
spec 44756 3867 44757
spec 44793 44674 44794
refl 44787
law 44796
subst 44790 44786 44676 44795 44797
+ 44783 1
+ 5 44791
= 44799 44800
spec 22 44779 3397
spec 44801 44674 44802
subst 44785 44787 44677 44798 44803
* 1 44773
* 5 44773
+ 44805 44806
* 5 44776
* 17 44776
+ 44808 44809
= 44810 1
+ 44780 44806
+ 44783 44809
= 44813 44799
= 44809 1
* 5 44772
+ 29085 44816
* 17 44775
+ 29087 44818
= 44819 1
+ 5 44816
+ 17 44818
= 44822 25
* 17 5949
+ 44680 70
= 44824 44825
spec 3907 5236 3908
spec 44826 292 44827
refl 44821
law 44829
subst 44823 44816 44673 44828 44830
+ 1 44818
= 44819 44832
refl 44817
law 44834
subst 44833 29085 5 29101 44835
subst 44820 44821 44674 44831 44836
spec 29108 44772 29109
subst 44815 44817 44674 44837 44838
refl 44812
law 44840
subst 44814 44806 44674 44839 44841
+ 1 44809
= 44810 44843
= 44808 1
* 1 44772
+ 52 44846
* 5 44775
+ 29085 44848
= 44849 1
+ 1 44846
+ 5 44848
= 44852 8
* 5 5949
+ 44679 59
= 44854 44855
spec 74 1 3273
spec 73 5236 44857
spec 44856 292 44858
refl 44851
law 44860
subst 44853 44846 44779 44859 44861
+ 1 44848
= 44849 44863
spec 53 1 3273
refl 44847
law 44866
subst 44864 52 1 44865 44867
subst 44850 44851 44780 44862 44868
= 29080 29086
spec 73 51 44857
spec 44870 44772 44871
subst 44845 44847 44780 44869 44872
refl 44807
law 44874
subst 44844 44805 44780 44873 44875
subst 44811 44812 44781 44842 44876
* 3746 1
+ 59 70
= 44878 44879
spec 80 1 3273
spec 79 5 44881
spec 44880 44773 44882
subst 44778 44807 44781 44877 44883
subst 44778 44781 44677 44804 44884
* 13 41598
* 3746 41625
= 44887 44878
= 41625 1
+ 44772 51
+ 44775 51
= 44891 1
+ 51 292
+ 5236 44893
+ 2615 337
= 44895 29495
+ 4230 8
+ 5 27740
= 44897 44898
all 44899
spec 34 5236 3273
spec 44900 51 44901
spec 44896 292 44902
+ 292 51
+ 5236 44904
+ 282 51
+ 2615 44906
= 44907 5949
spec 3891 51 3892
refl 44905
law 44910
subst 44908 44904 44893 44909 44911
+ 44775 1
+ 2615 3889
= 44913 44914
+ 4230 5
+ 44916 1
= 44917 44897
all 44918
spec 23 5236 3273
spec 44919 292 44920
spec 44915 51 44921
subst 44892 44905 44894 44912 44922
subst 44892 44894 44773 44903 44923
s 44772
= 1 44891
+ 44772 0
s 44927
+ 44775 0
s 44929
= 44930 204
add0 44772
law 44932
refl 44928
law 44934
subst 44931 44927 44772 44933 44935
addS 44772 0
law 44937
subst 44892 44928 44925 44936 44938
refl 44890
law 44940
subst 44926 44890 44925 44939 44941
= 41625 204
= 41624 1
* 3464 292
* 44893 282
= 44946 1
+ 292 5236
spec 3891 5236 3892
+ 44326 5236
+ 5192 2615
= 44951 29421
spec 56 292 3273
refl 44950
law 44954
subst 44952 44326 292 44953 44955
* 44893 1
+ 55 2573
= 44957 44958
spec 3558 138 3559
spec 44959 292 44960
subst 44947 44950 44948 44956 44961
subst 44947 44948 44772 44949 44962
= 41624 3858
= 1301 1
spec 20285 51 20286
= 1 44904
= 44904 1
+ 292 0
s 44969
= 44970 204
add0 138
law 44972
refl 3602
law 44974
subst 44971 3601 138 44973 44975
addS 138 0
law 44977
subst 44968 3602 923 44976 44978
refl 3369
law 44980
subst 44967 3369 923 44979 44981
subst 44965 3369 3464 44966 44982
refl 41597
law 44984
subst 44964 923 3464 44983 44985
subst 44944 44945 44772 44963 44986
refl 41598
law 44988
subst 44943 41597 44772 44987 44989
subst 44889 44925 44890 44942 44990
subst 44889 44890 44773 44924 44991
refl 44886
law 44993
subst 44888 41598 44773 44992 44994
= 44645 41630
refl 44641
law 44997
subst 44996 8 13 3724 44998
subst 44771 44886 44774 44995 44999
subst 44771 44774 44677 44885 45000
refl 44642
law 45002
subst 44770 44641 44677 45001 45003
subst 44672 44678 44670 44769 45004
subst 44671 44642 44670 45005 45003
+ 44667 44780
+ 5644 138
+ 44680 45008
+ 17 45009
+ 45010 44783
= 45011 1
+ 3867 44666
+ 44663 45013
+ 1 45014
+ 5 45015
+ 27304 45009
+ 44679 45017
+ 5 45018
+ 17 45019
= 45020 1
+ 5 45014
+ 1 45022
+ 17 45018
+ 5 45024
= 45025 8
= 45024 1
+ 5 45013
+ 44663 45028
+ 17 45017
+ 44679 45030
= 45031 44698
+ 17 27335
+ 27304 25
= 45033 45034
spec 3734 3867 3735
spec 45035 44666 45036
refl 45029
law 45038
subst 45032 45028 44668 45037 45039
+ 17 44698
+ 44679 25
= 45041 45042
spec 3734 44663 3735
spec 45043 45013 45044
subst 45027 45029 44669 45040 45045
refl 45023
law 45047
subst 45026 45022 44669 45046 45048
spec 3734 1 3735
spec 32 45014 45050
subst 45021 45023 44670 45049 45051
+ 44666 44780
+ 5 45053
+ 45009 44783
+ 17 45055
= 45056 25
= 45055 1
+ 3867 44665
+ 44663 45059
+ 1 45060
+ 44664 45061
+ 27304 45008
+ 44679 45063
+ 5 45064
+ 44680 45065
= 45066 1
+ 44664 45060
+ 1 45068
+ 44680 45064
+ 5 45070
= 45071 8
= 45070 1
+ 44664 45059
+ 44663 45074
+ 44680 45063
+ 44679 45076
= 45077 44698
+ 44680 27335
+ 44680 1
+ 27304 45080
= 45079 45081
+ 44715 1
+ 5 45083
= 44718 45084
all 45085
spec 34 44664 3273
spec 45086 3867 45087
spec 45082 44665 45088
refl 45075
law 45090
subst 45078 45074 45013 45089 45091
+ 44680 44698
+ 44679 45080
= 45093 45094
spec 45086 44663 45087
spec 45095 45059 45096
subst 45073 45075 45014 45092 45097
refl 45069
law 45099
subst 45072 45068 45014 45098 45100
+ 44680 8
+ 5 45080
= 45102 45103
spec 45086 1 45087
spec 45104 45060 45105
subst 45067 45069 45015 45101 45106
+ 44665 44780
+ 44664 45108
+ 45008 44783
+ 44680 45110
= 45111 45080
= 45110 1
+ 3867 123
+ 44663 45114
+ 1 45115
+ 3843 45116
+ 27304 138
+ 44679 45118
+ 5 45119
+ 5644 45120
= 45121 1
+ 3843 45115
+ 1 45123
+ 5644 45119
+ 5 45125
= 45126 8
= 45125 1
+ 3843 45114
+ 44663 45129
+ 5644 45118
+ 44679 45131
= 45132 44698
+ 5644 27335
+ 27304 6383
= 45134 45135
+ 3131 8
+ 5 27109
= 45137 45138
all 45139
spec 34 3843 3273
spec 45140 3867 45141
spec 45136 123 45142
refl 45130
law 45144
subst 45133 45129 45059 45143 45145
+ 5644 44698
+ 44679 6383
= 45147 45148
spec 45140 44663 45141
spec 45149 45114 45150
subst 45128 45130 45060 45146 45151
refl 45124
law 45153
subst 45127 45123 45060 45152 45154
+ 5644 8
+ 5 6383
= 45156 45157
spec 45140 1 45141
spec 45158 45115 45159
subst 45122 45124 45061 45155 45160
+ 123 44780
+ 3843 45162
+ 138 44783
+ 5644 45164
= 45165 6383
= 45164 1
+ 123 44779
+ 1 45168
+ 138 44782
+ 5 45170
= 45171 8
= 45170 1
+ 123 3867
+ 44663 45174
+ 138 27304
+ 44679 45176
= 45177 44698
spec 3373 3867 3374
refl 45175
law 45180
subst 45178 45174 45114 45179 45181
+ 138 44698
+ 44679 139
= 45183 45184
+ 292 8
+ 5 3900
= 45186 45187
all 45188
spec 34 123 3273
spec 45189 44663 45190
spec 45185 3867 45191
subst 45173 45175 45115 45182 45192
refl 45169
law 45194
subst 45172 45168 45115 45193 45195
+ 138 8
= 45197 3436
spec 45189 1 45190
spec 45198 44779 45199
subst 45167 45169 45116 45196 45200
refl 45163
law 45202
subst 45166 45162 45116 45201 45203
+ 45008 1
+ 5644 139
= 45205 45206
+ 3132 1
= 45208 45137
all 45209
spec 23 3843 3273
spec 45210 123 45211
spec 45207 44780 45212
subst 45113 45163 45117 45204 45213
subst 45113 45117 45061 45161 45214
refl 45109
law 45216
subst 45112 45108 45061 45215 45217
+ 45009 1
+ 44680 45205
= 45219 45220
spec 44720 44665 44721
spec 45221 44780 45222
subst 45058 45109 45062 45218 45223
subst 45058 45062 45015 45107 45224
refl 45054
law 45226
subst 45057 45053 45015 45225 45227
+ 45010 1
+ 17 45219
= 45229 45230
spec 44731 44666 44732
spec 45231 44780 45232
subst 45012 45054 45016 45228 45233
subst 45012 45016 44670 45052 45234
+ 44667 43487
+ 45010 44655
= 45237 45229
= 44655 1
* 44773 1
* 44776 5
= 45241 1
* 44772 1
+ 55 45243
* 44775 5
+ 777 45245
= 45246 1
+ 1 45243
+ 5 45245
= 45249 8
= 45245 1
+ 5450 2573
* 2615 5
+ 45253 2410
= 45254 1
+ 44663 2573
+ 44679 2410
= 45257 44698
refl 45256
law 45259
subst 45258 2573 3867 27342 45260
= 45254 5094
= 45253 1
* 138 3867
* 292 27304
= 45265 1
* 3444 292
spec 29276 292 29277
* 428 292
* 2364 282
= 45270 3858
refl 45269
law 45272
subst 45271 428 3444 29281 45273
= 1 45270
spec 5436 292 29286
subst 45275 45269 45264 45276 45273
subst 45266 45269 45267 45274 45277
subst 45266 45267 44663 45268 45278
* 292 2410
= 45280 2573
refl 5451
law 45282
subst 45281 2573 3867 27342 45283
* 292 420
= 5915 45285
spec 5329 292 5330
spec 45286 1 45287
subst 45263 5451 45264 45284 45288
subst 45263 45264 44663 45279 45289
refl 45252
law 45291
subst 45262 5450 44663 45290 45292
subst 45255 45256 44779 45261 45293
* 44775 1
+ 5915 420
= 45295 45296
* 44916 1
* 4230 1
+ 45299 59
= 45298 45300
all 45301
spec 80 5236 3273
spec 45302 292 45303
spec 45297 1 45304
subst 45251 45252 44779 45294 45305
refl 45248
law 45307
subst 45250 45243 44779 45306 45308
+ 1 45245
= 45246 45310
refl 45244
law 45312
subst 45311 55 1 3528 45313
subst 45247 45248 44780 45309 45314
* 44776 1
+ 55 45295
= 45316 45317
spec 3558 44772 3559
spec 45318 1 45319
subst 45242 45244 44780 45315 45320
= 44655 64
subst 45322 41598 44773 44992 44658
subst 45239 45240 44780 45321 45323
refl 45236
law 45325
subst 45238 43487 44780 45324 45326
+ 1 44655
= 44661 45328
= 44652 1
= 44652 3372
= 44651 1
= 44651 70
refl 44648
law 45334
subst 45333 41598 44773 44992 45335
subst 45332 44806 44674 44839 45336
refl 44649
law 45338
subst 45331 44648 44674 45337 45339
subst 45330 44701 44667 44735 45340
+ 44649 43487
refl 45342
law 45343
subst 45329 44649 44667 45341 45344
subst 44662 45236 45007 45327 45345
subst 44662 45007 44670 45235 45346
subst 44662 44670 44642 45006 45347
subst 44654 43487 17 44660 45348
subst 44647 44649 282 44650 45349
mp 44643 44644 45350
intro 45351
mp 44640 3273 45352
intro 45353
gen 45354
mp 44634 3273 45355
intro 45356
dne 45357
mp 44631 3273 45358
intro 45359
gen 45360
mp 1211 44627 45361
intro 45362
dne 45363
mp 1225 44621 45364
intro 45365
intro 45366
intro 45367
gen 45368
gen 45369
gen 45370
gen 45371
gen 45372
mp 1235 44614 45373
intro 45374
* 1391 2034
+ 123 45376
= 45377 1
* 1 3930
* 1 3660
* 123 123
* 17 45381
* 1 45382
+ 17 3660
+ 5 45384
+ 45383 45385
+ 45380 45386
+ 45379 45387
+ 64 45388
* 5 2034
+ 45390 123
* 45391 923
+ 45392 17
= 1 45393
= 45393 1
+ 45383 45384
+ 45380 45396
+ 45379 45397
+ 64 45398
+ 45399 5
* 138 138
* 123 45401
* 5 45402
+ 123 2538
+ 45403 45404
+ 5228 45405
+ 5227 45406
+ 3647 45407
+ 45408 17
= 45409 1
+ 45398 5
+ 64 45411
+ 45407 17
+ 3647 45413
= 45414 27352
= 45413 1
+ 45397 5
+ 45379 45417
+ 45406 17
+ 5227 45419
+ 5227 1
= 45420 45421
= 45419 1
+ 45396 5
+ 45380 45424
+ 45405 17
+ 5228 45426
+ 5228 1
= 45427 45428
= 45426 1
+ 45384 5
+ 45383 45431
+ 45404 17
+ 45403 45433
+ 45403 1
= 45434 45435
= 45433 1
+ 17 27327
+ 123 25
+ 17 124
= 45439 45440
all 45198
spec 34 17 3273
spec 45442 5 45443
spec 45441 3660 45444
+ 3660 5
+ 17 45446
+ 2538 17
+ 123 45448
= 45449 124
+ 2538 1
+ 1 2538
= 45451 45452
spec 15 3660 3273
spec 45453 5 45454
refl 45447
law 45456
subst 45450 45446 27327 45455 45457
+ 45404 1
+ 123 45451
= 45459 45460
= 4832 45197
all 45462
spec 23 17 3273
spec 45463 3660 45464
spec 45461 5 45465
subst 45437 45447 45438 45458 45466
subst 45437 45438 45385 45445 45467
refl 45432
law 45469
subst 45436 45431 45385 45468 45470
+ 45405 1
+ 45403 45459
= 45472 45473
* 292 292
* 138 45475
* 17 45476
+ 45477 5
+ 45478 1
+ 45477 8
= 45479 45480
all 45481
spec 23 45383 3273
spec 45482 45384 45483
spec 45474 5 45484
subst 45430 45432 45386 45471 45485
refl 45425
law 45487
subst 45429 45424 45386 45486 45488
+ 45406 1
+ 5228 45472
= 45490 45491
+ 5237 5
+ 45493 1
+ 5237 8
= 45494 45495
all 45496
spec 23 45380 3273
spec 45497 45396 45498
spec 45492 5 45499
subst 45423 45425 45387 45489 45500
refl 45418
law 45502
subst 45422 45417 45387 45501 45503
+ 45407 1
+ 5227 45490
= 45505 45506
+ 5235 5
+ 45508 1
+ 5235 8
= 45509 45510
all 45511
spec 23 45379 3273
spec 45512 45397 45513
spec 45507 5 45514
subst 45416 45418 45388 45504 45515
refl 45412
law 45517
subst 45415 45411 45388 45516 45518
+ 45408 1
+ 3647 45505
= 45520 45521
+ 45446 1
+ 3660 8
= 45523 45524
all 45525
spec 23 64 3273
spec 45526 45398 45527
spec 45522 5 45528
subst 45410 45412 45389 45519 45529
= 45393 42
= 45392 1
+ 45380 17
+ 64 45533
* 45534 3353
+ 5228 123
+ 3647 45536
* 45537 3464
= 45538 1
+ 64 45379
+ 45540 45397
+ 3647 5227
+ 45542 1
+ 3647 45421
= 45543 45544
spec 45526 45379 45527
spec 45545 45397 45546
* 64 3353
* 45533 3353
+ 45548 45549
* 3647 3464
* 45536 3464
+ 45551 45552
= 45553 1
+ 45540 45549
+ 45542 45552
= 45556 45543
= 45552 1
+ 45380 45383
+ 45559 45384
+ 5228 45403
+ 45561 1
+ 5228 45435
= 45562 45563
spec 45497 45383 45498
spec 45564 45384 45565
* 45380 3353
* 17 3353
+ 45567 45568
* 5228 3464
* 123 3464
+ 45570 45571
= 45572 1
+ 45559 45568
+ 45561 45571
= 45575 45562
= 45571 1
+ 29087 3660
+ 3486 2538
= 45579 45452
spec 53 17 3273
refl 45578
law 45582
subst 45580 29087 17 45581 45583
= 3476 3487
spec 5696 51 5697
spec 45585 123 45586
subst 45577 45578 45384 45584 45587
refl 45574
law 45589
subst 45576 45568 45384 45588 45590
+ 1 45571
= 45572 45592
= 45570 1
* 45380 51
* 45380 123
+ 45595 45596
* 5228 51
* 5228 138
+ 45598 45599
= 45600 1
+ 45380 45596
+ 5228 45599
= 45603 45428
= 45599 1
* 3660 123
* 1 45606
* 2538 138
* 5 45608
= 45609 59
* 2538 1
* 123 428
= 45611 45612
spec 5485 123 5486
spec 45613 123 45614
refl 45607
law 45616
subst 45610 45606 45382 45615 45617
* 5228 1
* 5 45611
= 45619 45620
spec 85 3660 29040
spec 45621 123 45622
subst 45605 45607 45383 45618 45623
refl 45602
law 45625
subst 45604 45596 45383 45624 45626
+ 1 45599
= 45600 45628
spec 53 45380 3273
refl 45597
law 45631
subst 45629 45595 45380 45630 45632
subst 45601 45602 45559 45627 45633
* 5228 337
+ 45598 45619
= 45635 45636
* 5237 8
* 5237 5
* 5237 1
+ 45639 45640
= 45638 45641
all 45642
spec 74 45380 3273
spec 45643 51 45644
spec 45637 123 45645
subst 45594 45597 45559 45634 45646
refl 45569
law 45648
subst 45593 45567 45559 45647 45649
subst 45573 45574 45560 45591 45650
* 45536 1
+ 45619 993
= 45652 45653
* 45493 1
+ 45640 59
= 45655 45656
all 45657
spec 80 45380 3273
spec 45658 17 45659
spec 45654 3353 45660
subst 45558 45569 45560 45651 45661
subst 45558 45560 45397 45566 45662
refl 45555
law 45664
subst 45557 45549 45397 45663 45665
+ 1 45552
= 45553 45667
= 45551 1
* 64 51
* 64 123
+ 45670 45671
* 3647 51
+ 45673 5466
= 45674 1
+ 64 45671
+ 3647 5466
= 45677 27352
* 3647 1
* 5 70
= 45679 45680
spec 85 5 29040
spec 45681 123 45682
refl 45676
law 45684
subst 45678 45671 45379 45683 45685
+ 1 5466
= 45674 45687
spec 53 64 3273
refl 45672
law 45690
subst 45688 45670 64 45689 45691
subst 45675 45676 45540 45686 45692
* 3647 337
+ 45673 45679
= 45694 45695
* 3660 8
* 3660 5
+ 45698 5467
= 45697 45699
all 45700
spec 74 64 3273
spec 45701 51 45702
spec 45696 123 45703
subst 45669 45672 45540 45693 45704
refl 45550
law 45706
subst 45668 45548 45540 45705 45707
subst 45554 45555 45541 45666 45708
* 45537 1
+ 45679 45652
= 45710 45711
* 45446 1
+ 5467 59
= 45713 45714
all 45715
spec 80 64 3273
spec 45716 45533 45717
spec 45712 3353 45718
subst 45539 45550 45541 45709 45719
subst 45539 45541 45399 45547 45720
* 45534 775
* 45537 923
= 45723 45710
refl 45722
law 45725
subst 45724 775 3353 3615 45726
* 1 923
= 45392 45728
= 45391 1
+ 64 45380
+ 45731 17
+ 3647 5228
+ 45733 1
+ 3647 45428
= 45734 45735
spec 45526 45380 45527
spec 45736 17 45737
= 45391 3421
= 45390 1
* 1 27327
* 5 25
+ 3647 59
= 45742 45743
spec 73 5 44857
spec 45744 3660 45745
= 45390 59
= 2034 1
= 2034 42
spec 3445 17 3446
refl 1192
law 45751
subst 45749 1102 3660 45750 45752
subst 45748 45446 27327 45455 45753
refl 1195
law 45755
subst 45747 1192 27327 45754 45756
subst 45740 45741 45731 45746 45757
refl 1196
law 45759
subst 45739 1195 45731 45758 45760
subst 45730 45732 45534 45738 45761
refl 1197
law 45763
subst 45729 1196 45534 45762 45764
subst 45532 45722 45535 45727 45765
subst 45532 45535 45399 45721 45766
refl 1198
law 45768
subst 45531 1197 45399 45767 45769
subst 45395 45400 45389 45530 45770
subst 45394 1198 45389 45771 45769
+ 45383 27327
+ 45380 45773
+ 45379 45774
+ 64 45775
+ 17 45776
+ 17 2538
+ 45403 45778
+ 5228 45779
+ 5227 45780
+ 3647 45781
+ 123 45782
= 45783 1
+ 17 45775
+ 64 45785
+ 123 45781
+ 3647 45787
= 45788 27352
= 45787 1
+ 17 45774
+ 45379 45791
+ 123 45780
+ 5227 45793
= 45794 45421
= 45793 1
+ 17 45773
+ 45380 45797
+ 123 45779
+ 5228 45799
= 45800 45428
= 45799 1
+ 45383 45438
+ 123 45778
+ 45403 45804
= 45805 45435
refl 45803
law 45807
subst 45806 45438 45385 45445 45808
+ 123 45435
+ 45403 124
= 45810 45811
spec 45442 45383 45443
spec 45812 27327 45813
subst 45802 45803 45386 45809 45814
refl 45798
law 45816
subst 45801 45797 45386 45815 45817
+ 123 45428
+ 5228 124
= 45819 45820
spec 45442 45380 45443
spec 45821 45773 45822
subst 45796 45798 45387 45818 45823
refl 45792
law 45825
subst 45795 45791 45387 45824 45826
+ 123 45421
+ 5227 124
= 45828 45829
spec 45442 45379 45443
spec 45830 45774 45831
subst 45790 45792 45388 45827 45832
refl 45786
law 45834
subst 45789 45785 45388 45833 45835
+ 123 27352
+ 3647 124
= 45837 45838
spec 45442 64 45443
spec 45839 45775 45840
subst 45784 45786 45389 45836 45841
= 45377 124
= 45376 1
+ 1 3327
+ 51 45845
* 45846 27327
+ 5 3334
+ 51 45848
* 45849 45778
= 45850 1
+ 45379 45559
+ 64 45852
+ 27327 45853
+ 5227 45561
+ 3647 45855
+ 45778 45856
= 45857 1
+ 45383 3660
+ 45380 45859
+ 45379 45860
+ 64 45861
+ 5 45862
+ 45403 2538
+ 5228 45864
+ 5227 45865
+ 3647 45866
+ 17 45867
= 45868 1
+ 5 45861
+ 64 45870
+ 17 45866
+ 3647 45872
= 45873 27352
= 45872 1
+ 5 45860
+ 45379 45876
+ 17 45865
+ 5227 45878
= 45879 45421
= 45878 1
+ 5 45859
+ 45380 45882
+ 17 45864
+ 5228 45884
= 45885 45428
+ 17 45435
+ 45403 25
= 45887 45888
spec 3734 45383 3735
spec 45889 3660 45890
refl 45883
law 45892
subst 45886 45882 45773 45891 45893
+ 17 45428
+ 5228 25
= 45895 45896
spec 3734 45380 3735
spec 45897 45859 45898
subst 45881 45883 45774 45894 45899
refl 45877
law 45901
subst 45880 45876 45774 45900 45902
+ 17 45421
+ 5227 25
= 45904 45905
spec 3734 45379 3735
spec 45906 45860 45907
subst 45875 45877 45775 45903 45908
refl 45871
law 45910
subst 45874 45870 45775 45909 45911
+ 17 27352
+ 3647 25
= 45913 45914
spec 3734 64 3735
spec 45915 45861 45916
subst 45869 45871 45776 45912 45917
+ 3660 45853
+ 5 45919
+ 2538 45856
+ 17 45921
= 45922 25
= 45921 1
+ 3660 45852
+ 64 45925
+ 2538 45855
+ 3647 45927
= 45928 27352
= 45927 1
+ 3660 45559
+ 45379 45931
+ 2538 45561
+ 5227 45933
= 45934 45421
= 45933 1
+ 3660 45383
+ 45380 45937
+ 2538 45403
+ 5228 45939
= 45940 45428
spec 45453 45383 45454
refl 45938
law 45943
subst 45941 45937 45859 45942 45944
+ 2538 45428
+ 5228 45451
= 45946 45947
+ 5236 8
+ 5 5560
= 45949 45950
all 45951
spec 34 3660 3273
spec 45952 45380 45953
spec 45948 45383 45954
subst 45936 45938 45860 45945 45955
refl 45932
law 45957
subst 45935 45931 45860 45956 45958
+ 2538 45421
+ 5227 45451
= 45960 45961
spec 45952 45379 45953
spec 45962 45559 45963
subst 45930 45932 45861 45959 45964
refl 45926
law 45966
subst 45929 45925 45861 45965 45967
+ 2538 27352
+ 3647 45451
= 45969 45970
spec 45952 64 45953
spec 45971 45852 45972
subst 45924 45926 45862 45968 45973
refl 45920
law 45975
subst 45923 45919 45862 45974 45976
+ 45778 1
+ 17 45451
= 45978 45979
spec 44731 3660 44732
spec 45980 45853 45981
subst 45858 45920 45863 45977 45982
subst 45858 45863 45776 45918 45983
* 51 27327
* 45845 27327
+ 45985 45986
* 51 45778
* 45848 45778
+ 45988 45989
= 45990 1
+ 27327 45986
+ 45778 45989
= 45993 45978
= 45989 1
+ 45379 45383
+ 45731 45996
+ 5227 45403
+ 45733 45998
= 45999 1
+ 45380 45996
+ 64 46001
+ 5228 45998
+ 3647 46003
= 46004 27352
+ 5228 45421
+ 5227 45428
= 46006 46007
+ 5 5261
= 45495 46009
all 46010
spec 34 45380 3273
spec 46011 45379 46012
spec 46008 45383 46013
refl 46002
law 46015
subst 46005 46001 45852 46014 46016
spec 45736 45996 45737
subst 46000 46002 45853 46017 46018
* 3327 27327
+ 45741 46020
* 5 45778
* 3334 45778
+ 46022 46023
= 46024 1
+ 45731 46020
+ 45733 46023
= 46027 45734
= 46023 1
* 3327 5
* 3327 3660
+ 46030 46031
* 3334 2538
+ 5350 46033
= 46034 1
+ 45379 46031
+ 5227 46033
= 46037 45421
= 46033 1
* 123 3660
* 1 46040
* 138 2538
* 5 46042
= 46043 59
= 46042 1
* 1102 123
* 2033 138
= 46047 3444
refl 46046
law 46049
subst 46048 1102 3660 45750 46050
= 1 46047
* 2033 1
* 138 993
= 46053 46054
spec 5437 17 5438
spec 46055 123 46056
subst 46052 46046 46040 46057 46050
subst 46045 46046 45606 46051 46058
subst 46045 45606 45382 45615 46059
refl 46041
law 46061
subst 46044 46040 45382 46060 46062
* 3334 1
* 5 428
= 46064 46065
spec 85 123 29040
spec 46066 3660 46067
subst 46039 46041 45383 46063 46068
refl 46036
law 46070
subst 46038 46031 45383 46069 46071
+ 1 46033
= 46034 46073
= 5350 1
* 1 159
= 5343 59
refl 46076
law 46078
subst 46077 159 3930 3944 46079
spec 46066 5 46067
subst 46075 46076 45379 46080 46081
refl 46032
law 46083
subst 46074 46030 45379 46082 46084
subst 46035 46036 45996 46072 46085
* 3334 25
+ 5350 46064
= 46087 46088
* 2537 8
+ 5634 5306
= 46090 46091
all 46092
spec 74 3327 3273
spec 46093 5 46094
spec 46089 3660 46095
subst 46029 46032 45996 46086 46096
refl 46026
law 46098
subst 46028 46020 45996 46097 46099
+ 1 46023
= 46024 46101
refl 46021
law 46103
subst 46102 45741 45731 45746 46104
subst 46025 46026 45997 46100 46105
* 45848 1
+ 59 46064
= 46107 46108
spec 79 3327 44881
spec 46109 27327 46110
subst 45995 46021 45997 46106 46111
subst 45995 45997 45853 46019 46112
refl 45992
law 46114
subst 45994 45986 45853 46113 46115
+ 1 45989
= 45990 46117
= 45988 1
* 51 3660
+ 777 46120
* 51 2538
+ 5396 46122
= 46123 1
+ 5 46120
+ 17 46122
= 46126 25
spec 56 3660 3273
refl 46125
law 46129
subst 46127 46120 3660 46128 46130
+ 1 46122
= 46123 46132
refl 46121
law 46134
subst 46133 777 5 5526 46135
subst 46124 46125 27327 46131 46136
* 51 25
+ 5396 55
= 46138 46139
spec 3543 5 3544
spec 46140 3660 46141
subst 46119 46121 27327 46137 46142
refl 45987
law 46144
subst 46118 45985 27327 46143 46145
subst 45991 45992 45854 46116 46146
* 45849 1
+ 55 46107
= 46148 46149
spec 3558 45845 3559
spec 46150 27327 46151
subst 45851 45987 45854 46147 46152
subst 45851 45854 45776 45984 46153
* 45846 1192
* 45849 2034
= 46156 46148
refl 46155
law 46158
subst 46157 1192 27327 45754 46159
* 1 2034
= 45376 46161
= 1391 1
+ 45845 51
+ 45848 51
= 46165 1
+ 51 3327
+ 1 46167
spec 3343 3327 3345
+ 3327 51
+ 1 46170
+ 3334 51
+ 5 46172
= 46173 8
+ 1 3334
= 3356 46175
spec 15 3327 3273
spec 46176 51 46177
refl 46171
law 46179
subst 46174 46170 46167 46178 46180
+ 45848 1
+ 5 3356
= 46182 46183
spec 22 3327 3397
spec 46184 51 46185
subst 46166 46171 46168 46181 46186
subst 46166 46168 45846 46169 46187
s 45845
= 1 46165
+ 45845 0
s 46191
+ 45848 0
s 46193
= 46194 204
add0 45845
law 46196
refl 46192
law 46198
subst 46195 46191 45845 46197 46199
addS 45845 0
law 46201
subst 46166 46192 46189 46200 46202
refl 46164
law 46204
subst 46190 46164 46189 46203 46205
= 1391 204
= 1306 1
* 3353 1
* 3464 5
= 46210 1
+ 55 993
+ 777 2043
= 46213 1
+ 1 993
+ 5 2043
= 46216 8
refl 46215
law 46218
subst 46217 993 3327 3447 46219
= 46213 3451
refl 46212
law 46222
subst 46221 55 1 3528 46223
subst 46214 46215 45845 46220 46224
spec 3554 1 3560
subst 46211 46212 45845 46225 46226
= 1306 64
refl 1042
law 46229
subst 46228 775 3353 3615 46230
subst 46208 46209 45845 46227 46231
refl 1191
law 46233
subst 46207 1042 45845 46232 46234
subst 46163 46189 46164 46206 46235
subst 46163 46164 45846 46188 46236
refl 1193
law 46238
subst 46162 1191 45846 46237 46239
subst 45844 46155 45847 46160 46240
subst 45844 45847 45776 46154 46241
refl 1194
law 46243
subst 45843 1193 45776 46242 46244
subst 45378 45777 45389 45842 46245
subst 45378 45389 1198 45772 46246
gen 46247
gen 46248
gen 46249
gen 46250
mp 1203 45375 46251
intro 46252
imp 1172 44205
all 46254
imp 46255 89
all 46256
imp 46257 89
imp 215 46258
all 46259
spec 46259 1 3273
mp 97 46261 15978
intro 46262
imp 1041 44205
all 46264
imp 46265 89
all 46266
imp 46267 89
imp 1128 46268
imp 46259 46269
all 46270
= 7 0
imp 46272 89
all 46273
imp 46274 89
imp 46275 1181
all 46276
imp 46277 89
all 46278
imp 46279 89
imp 102 46280
ind 46259
s 37423
* 46283 1
* 1057 0
s 46285
= 46284 46286
imp 46287 89
all 46288
imp 46289 89
imp 46275 46290
all 46291
spec 46278 0 3273
spec 192 1 3273
imp 102 197
imp 42820 46295
spec 12196 0 12197
spec 46296 1 46297
mp 46275 46298 3273
mp 102 46299 5177
mp 191 46294 46300
intro 46301
dne 46302
intro 46303
gen 46304
mp 46292 46293 46305
intro 46306
intro 46307
mp 46281 46282 46308
spec 43446 5 43447
mp 113 46310 43449
mp 1128 46311 3273
mp 215 3273 46312
* 41625 17
s 46314
= 44215 46315
imp 46316 89
all 46317
imp 46318 89
imp 20374 46319
all 46320
imp 46321 89
all 46322
imp 46323 89
* 1133 5
= 46325 44409
imp 46326 89
all 46327
imp 46328 89
imp 46329 89
all 46330
= 180 123
imp 46332 89
all 46333
imp 46334 89
= 124 123
imp 46336 89
all 46337
imp 46338 89
* 1255 5
= 46340 44420
imp 46341 89
all 46342
imp 46343 89
imp 46344 89
all 46345
imp 46346 89
imp 20126 46347
imp 44360 46348
imp 42936 46349
imp 2599 46350
imp 15902 42974
imp 518 46352
all 46353
* 1410 5
s 44445
= 46355 46356
imp 46357 89
all 46358
imp 46359 89
imp 46360 89
all 46361
imp 46362 89
imp 1128 46363
imp 43051 46364
imp 46354 46365
imp 2435 46366
all 46367
imp 1113 3195
imp 518 46369
all 46370
* 41356 5
* 40436 1
s 46373
= 46372 46374
imp 46375 89
all 46376
imp 46377 89
imp 46378 89
all 46379
imp 46380 89
imp 1128 46381
imp 1124 46382
imp 46371 46383
imp 341 46384
all 46385
all 46386
spec 1149 123 3273
spec 46387 17 46388
spec 46368 17 46389
spec 46351 5 46390
mp 345 46391 3273
mp 1120 46392 3273
spec 97 17 3273
mp 46339 46393 46394
mp 46335 46395 3273
* 41654 17
s 46397
= 44582 46398
imp 46399 89
all 46400
imp 46401 89
imp 20389 46402
all 46403
imp 46404 89
all 46405
imp 46406 89
= 7 1517
imp 46408 89
all 46409
imp 46410 89
* 43196 1
* 43227 17
s 46413
= 46412 46414
imp 46415 89
all 46416
imp 46417 89
imp 46411 46418
all 46419
imp 46420 89
all 46421
imp 46422 89
* 138 46398
+ 46424 17
* 41654 46425
s 46426
= 44582 46427
imp 46428 89
all 46429
imp 46430 89
imp 20389 46431
all 46432
* 17 44409
+ 46434 1
spec 46421 46435 3273
* 41356 1
= 46437 5
imp 46438 89
all 46439
imp 46440 89
s 44655
* 44264 46442
* 123 46442
+ 46444 5
* 41625 46445
s 46446
= 1 46427
* 41654 1
s 46449
* 138 46450
+ 46451 1
* 41654 46452
s 46453
* 44552 46450
= 46454 46455
* 43227 1
s 46457
* 5 46458
+ 46459 1
* 43227 46460
s 46461
* 43227 5
s 46463
* 46464 46458
= 46462 46465
all 46466
spec 1160 41625 3273
spec 46467 123 46468
spec 46456 5 46469
refl 46447
law 46471
subst 46448 46447 46443 46470 46472
imp 35166 89
* 44552 46398
= 44582 46475
imp 46476 89
all 46477
imp 46478 89
* 43227 292
s 46480
= 46437 46481
imp 46482 89
all 46483
imp 46484 89
* 46481 5
= 46437 46486
imp 46487 89
all 46488
imp 46489 89
imp 46485 46490
= 44504 17
imp 46492 89
all 46493
imp 46494 89
= 44504 69
imp 46496 89
all 46497
imp 46498 89
imp 46495 46499
all 46500
* 204 282
s 46502
spec 1004 46503 3273
spec 46501 44264 46504
spec 46491 46442 46505
= 46412 46481
imp 46507 89
all 46508
imp 46509 89
imp 44579 46510
spec 46511 1 3273
spec 220 138 44160
spec 1006 138 12169
mp 20389 46514 3273
mp 15829 46513 46515
mp 46474 46516 3273
mp 2042 46512 46517
mp 44586 46506 46518
mp 46479 3273 46519
intro 46520
* 43227 123
s 46522
* 46481 46523
= 46412 46524
imp 46525 89
all 46526
imp 46527 89
subst 2529 1 138 3273 43762
* 1517 280
s 46530
* 46531 1
= 46532 5
imp 46533 89
all 46534
imp 46535 89
* 46442 44264
= 1 46475
* 44552 1
* 1 44552
= 46539 46540
spec 66 44264 3273
spec 46541 46442 46542
refl 46443
law 46544
subst 46538 46443 46537 46543 46545
* 40397 1
= 46547 46398
imp 46548 89
all 46549
imp 46550 89
= 46532 46523
imp 46552 89
all 46553
imp 46554 89
* 46523 5
= 46532 46556
imp 46557 89
all 46558
imp 46559 89
imp 46555 46560
* 15989 273
s 46562
* 46563 1
= 46564 17
imp 46565 89
all 46566
imp 46567 89
= 46564 69
imp 46569 89
all 46570
imp 46571 89
imp 46568 46572
all 46573
spec 1004 40360 3273
spec 46574 46442 46575
spec 46561 44264 46576
* 40360 17
= 46578 46442
spec 46549 17 3273
mp 46579 46580 3273
intro 46581
mp 46551 46577 46582
subst 46536 46537 46443 46546 46583
subst 46528 138 1 46529 46584
mp 46479 3273 46585
intro 46586
mp 46474 46521 46587
intro 46588
dne 46589
subst 46441 46443 46447 46473 46590
intro 46591
gen 46592
mp 46433 46436 46593
intro 46594
mp 46423 3273 46595
intro 46596
gen 46597
mp 46328 3273 46598
intro 46599
dne 46600
mp 46407 3273 46601
intro 46602
gen 46603
mp 46331 46396 46604
intro 46605
dne 46606
mp 46324 3273 46607
intro 46608
gen 46609
mp 46257 46313 46610
intro 46611
dne 46612
intro 46613
intro 46614
gen 46615
mp 46271 46309 46616
mp 46260 46263 46617
intro 46618
intro 46619
gen 46620
gen 46621
mp 1190 46253 46622
intro 46623
s 159
* 17 46625
+ 46626 5
* 123 46627
s 46628
= 46629 1
* 17 17
* 5 46631
* 1 46632
+ 3887 3647
+ 46633 46634
+ 51 46635
* 3645 46625
= 1 46637
= 46637 1
+ 51 3887
* 3648 46640
+ 51 3660
+ 51 3930
* 46642 46643
= 46644 1
+ 46633 3647
+ 46640 46646
* 5 45382
+ 46648 3660
+ 46643 46649
= 46650 1
+ 3887 46646
+ 51 46652
+ 3930 46649
+ 51 46654
= 46655 337
+ 46648 1
+ 3930 46657
+ 3930 1
+ 46648 46659
= 46658 46660
+ 5226 8
+ 5 6321
= 46662 46663
all 46664
spec 34 3887 3273
spec 46665 46633 46666
spec 46661 3647 46667
refl 46653
law 46669
subst 46656 46652 46635 46668 46670
+ 46643 1
+ 51 46659
= 46672 46673
spec 3471 3887 3472
spec 46674 46646 46675
subst 46651 46653 46636 46671 46676
* 51 46640
* 3647 46640
+ 46678 46679
* 51 46643
* 3660 46643
+ 46681 46682
= 46683 1
+ 46640 46679
+ 46643 46682
= 46686 46672
= 46682 1
+ 3647 46633
spec 3663 46633 3664
* 3647 3887
+ 45673 46691
* 3660 51
* 3660 3930
+ 46693 46694
= 46695 1
+ 3647 46691
+ 3660 46694
= 46698 3661
= 46694 1
* 1 46631
* 5 46701
* 5 45381
* 17 46703
= 46704 1
* 64 46631
spec 45681 46631 45682
* 59 46631
* 69 45381
* 1 45381
= 46709 46710
refl 46708
law 46712
subst 46711 59 64 29095 46713
= 1 46709
spec 5312 1 5313
spec 84 46631 46716
subst 46715 46708 46702 46717 46713
subst 46705 46708 46706 46714 46718
subst 46705 46706 46633 46707 46719
* 17 3887
* 5 46721
* 123 3930
* 17 46723
= 46724 70
= 46723 1
* 3887 17
* 3930 1
* 5 993
= 46728 46729
spec 85 17 29040
spec 46730 17 46731
* 70 17
* 159 123
= 46734 3327
spec 3652 1 3653
refl 46733
law 46737
subst 46735 70 3887 46736 46738
= 1 46734
spec 5485 1 5486
spec 5311 17 46741
subst 46740 46733 46721 46742 46738
subst 46726 46733 46727 46739 46743
subst 46726 46727 46701 46732 46744
refl 46722
law 46746
subst 46725 46721 46701 46745 46747
spec 5469 3887 5470
subst 46700 46722 46702 46748 46749
subst 46700 46702 46633 46720 46750
refl 46697
law 46752
subst 46699 46691 46633 46751 46753
+ 1 46694
= 46695 46755
spec 53 3647 3273
refl 46692
law 46758
subst 46756 45673 3647 46757 46759
subst 46696 46697 46689 46754 46760
* 3660 337
+ 46693 5467
= 46762 46763
* 2538 8
+ 5405 45611
= 46765 46766
all 46767
spec 74 3647 3273
spec 46768 51 46769
spec 46764 3887 46770
subst 46688 46692 46689 46761 46771
subst 46688 46689 46646 46690 46772
refl 46685
law 46774
subst 46687 46679 46646 46773 46775
+ 1 46682
= 46683 46777
= 46681 1
* 51 3887
+ 3521 46780
* 51 3930
+ 3521 46782
= 46783 1
+ 51 46780
+ 51 46782
= 46786 337
spec 56 3887 3273
refl 46785
law 46789
subst 46787 46780 3887 46788 46790
+ 1 46782
= 46783 46792
refl 46781
law 46794
subst 46793 3521 51 3534 46795
subst 46784 46785 46640 46791 46796
spec 3539 3887 3545
subst 46779 46781 46640 46797 46798
refl 46680
law 46800
subst 46778 46678 46640 46799 46801
subst 46684 46685 46647 46776 46802
* 46642 1
+ 55 5467
= 46804 46805
spec 3558 3647 3559
spec 46806 46640 46807
subst 46645 46680 46647 46803 46808
subst 46645 46647 46636 46677 46809
* 3648 1151
* 46642 46625
= 46812 46804
= 46625 1
+ 3887 51
+ 1 3930
= 46659 46816
spec 15 3887 3273
spec 46817 51 46818
s 3887
+ 3930 51
= 1 46821
= 46821 1
+ 3887 0
s 46824
+ 3930 0
s 46826
= 46827 204
add0 3887
law 46829
refl 46825
law 46831
subst 46828 46824 3887 46830 46832
addS 3887 0
law 46834
subst 46823 46825 46820 46833 46835
refl 46815
law 46837
subst 46822 46815 46820 46836 46838
= 46625 204
refl 1151
law 46841
subst 46840 70 3887 46736 46842
subst 46814 46820 46815 46839 46843
subst 46814 46815 46640 46819 46844
refl 46811
law 46846
subst 46813 1151 46640 46845 46847
* 1 46625
= 46637 46849
refl 1157
law 46851
subst 46850 1156 3648 3691 46852
subst 46639 46811 46641 46848 46853
subst 46639 46641 46636 46810 46854
subst 46638 1157 46636 46855 46852
+ 46635 51
+ 3930 3660
+ 46648 46858
+ 46859 51
= 46860 1
+ 51 46634
+ 46633 46862
+ 46648 337
+ 51 46657
= 46864 46865
* 17 45402
+ 46867 8
+ 46867 1
+ 5 46869
= 46868 46870
all 46871
spec 34 46633 3273
spec 46872 51 46873
spec 46866 46634 46874
+ 46634 51
+ 46633 46876
+ 46858 51
+ 46648 46878
= 46879 46657
= 46878 1
+ 3887 3648
+ 3930 337
= 46883 46673
spec 46665 51 46666
spec 46884 3647 46885
+ 3887 3659
+ 3930 3667
= 46888 46659
refl 46887
law 46890
subst 46889 3659 3648 3665 46891
+ 46858 1
+ 3930 3661
= 46893 46894
+ 5226 5
+ 46896 1
= 46897 46662
all 46898
spec 23 3887 3273
spec 46899 3647 46900
spec 46895 51 46901
subst 46881 46887 46882 46892 46902
subst 46881 46882 46862 46886 46903
refl 46877
law 46905
subst 46880 46876 46862 46904 46906
+ 46859 1
+ 46648 46893
= 46908 46909
+ 46867 5
+ 46911 1
= 46912 46868
all 46913
spec 23 46633 3273
spec 46914 46634 46915
spec 46910 51 46916
subst 46861 46877 46863 46907 46917
subst 46861 46863 46636 46875 46918
s 46635
= 1 46860
+ 46635 0
s 46922
+ 46859 0
s 46924
= 46925 204
add0 46635
law 46927
refl 46923
law 46929
subst 46926 46922 46635 46928 46930
addS 46635 0
law 46932
subst 46861 46923 46920 46931 46933
refl 46857
law 46935
subst 46921 46857 46920 46934 46936
= 46629 204
= 46628 1
* 1 3647
+ 46940 5
+ 1 46941
* 17 46942
* 5 3660
+ 46944 17
+ 5 46945
* 123 46946
= 46947 1
* 17 46941
+ 70 46949
* 123 46945
+ 159 46951
= 46952 1
+ 3887 46949
+ 3930 46951
= 46955 46659
= 46951 1
* 17 46940
+ 46958 69
* 123 46944
+ 46960 1102
= 46961 1
+ 46633 69
+ 46648 1102
= 46964 46657
refl 46963
law 46966
subst 46965 69 3647 3654 46967
= 46961 3629
= 46960 1
* 17 3647
* 1 46971
* 5 46040
= 46973 59
= 46040 1
* 3647 17
spec 5469 17 5470
* 69 17
= 46046 3327
refl 46978
law 46980
subst 46979 69 3647 3654 46981
= 1 46046
spec 5481 17 5487
subst 46983 46978 46971 46984 46981
subst 46975 46978 46976 46982 46985
subst 46975 46976 46632 46977 46986
refl 46972
law 46988
subst 46974 46971 46632 46987 46989
* 3887 3647
spec 46730 3647 46731
* 70 3647
* 159 3660
= 46994 45380
refl 46993
law 46996
subst 46995 70 3887 46736 46997
= 1 46994
spec 5311 3647 46741
subst 46999 46993 46958 47000 46997
subst 46970 46993 46991 46998 47001
subst 46970 46991 46972 46992 47002
subst 46970 46972 46633 46990 47003
refl 46959
law 47005
subst 46969 46958 46633 47004 47006
subst 46962 46963 46646 46968 47007
+ 46944 1
* 123 47009
+ 46960 993
= 47010 47011
spec 5696 46940 5697
spec 47012 5 47013
subst 46957 46959 46646 47008 47014
refl 46954
law 47016
subst 46956 46949 46646 47015 47017
+ 1 46951
= 46952 47019
refl 46950
law 47021
subst 47020 70 3887 46736 47022
subst 46953 46954 46652 47018 47023
spec 5696 1 5697
spec 3906 46941 47025
subst 46948 46950 46652 47024 47026
subst 46948 46652 46635 46668 47027
= 46628 993
= 46627 1
+ 46941 1
+ 46945 5
= 47032 1
+ 46940 13
+ 46944 8
+ 5 47009
= 47035 47036
* 17 2538
+ 47038 8
+ 47038 1
+ 5 47040
= 47039 47041
all 47042
spec 34 46940 3273
spec 47043 1 47044
spec 47037 5 47045
+ 46940 8
+ 46944 18
= 47048 47009
refl 47047
law 47050
subst 47049 8 13 3724 47051
+ 46945 1
+ 46944 25
= 47053 47054
+ 47038 5
+ 47056 1
= 47057 47039
all 47058
spec 23 46940 3273
spec 47059 5 47060
spec 47055 1 47061
subst 47033 47047 47034 47052 47062
subst 47033 47034 46942 47046 47063
= 46627 13
= 46626 1
* 5 46640
* 17 46643
= 47068 1
+ 5 46940
spec 3722 46940 3723
* 5 3887
+ 29085 47072
* 17 3930
+ 29087 47074
= 47075 1
+ 5 47072
+ 17 47074
= 47078 25
= 47074 1
* 64 17
spec 45681 17 45682
* 59 17
* 69 123
= 47084 3327
refl 47083
law 47086
subst 47085 59 64 29095 47087
= 1 47084
spec 84 17 46716
subst 47089 47083 47072 47090 47087
subst 47080 47083 47081 47088 47091
subst 47080 47081 46940 47082 47092
refl 47077
law 47094
subst 47079 47072 46940 47093 47095
+ 1 47074
= 47075 47097
refl 47073
law 47099
subst 47098 29085 5 29101 47100
subst 47076 47077 47070 47096 47101
spec 29108 3887 29109
subst 47069 47073 47070 47102 47103
subst 47069 47070 46941 47071 47104
= 46626 70
refl 1152
law 47107
subst 47106 1151 46640 46845 47108
subst 47066 47067 46941 47105 47109
refl 1153
law 47111
subst 47065 1152 46941 47110 47112
subst 47030 47031 46942 47064 47113
refl 1154
law 47115
subst 47029 1153 46942 47114 47116
subst 46939 46943 46635 47028 47117
refl 1155
law 47119
subst 46938 1154 46635 47118 47120
subst 46630 46920 46857 46937 47121
subst 46630 46857 46636 46919 47122
subst 46630 46636 1157 46856 47123
gen 47124
gen 47125
gen 47126
mp 1161 46624 47127
intro 47128
* 41198 5
* 40360 1
s 47131
= 47130 47132
imp 47133 89
all 47134
imp 47135 89
imp 47136 89
all 47137
imp 47138 89
= 58 292
imp 47140 89
all 47141
spec 42935 204 3273
spec 983 1 3273
mp 983 47143 47144
= 124 138
imp 47146 89
all 47147
imp 47148 89
spec 16839 123 16841
+ 204 5
= 47151 17
spec 1170 5 3273
+ 6 17
= 47154 1
+ 337 5
spec 3470 5 3473
= 47154 42
refl 47151
law 47159
subst 47158 204 337 3590 47160
subst 47155 47156 3714 47157 47161
subst 47155 3714 7 3828 47162
subst 47155 7 17 3273 47163
mp 47152 47153 47164
intro 47165
mp 1172 47150 47166
mp 47149 47167 3273
mp 20126 47145 47168
* 41247 5
s 46547
= 47170 47171
imp 47172 89
all 47173
imp 47174 89
imp 47175 89
all 47176
imp 47177 89
* 41198 1
* 41197 41197
* 41197 47180
s 47181
= 47179 47182
imp 47183 89
all 47184
= 337 41197
imp 47186 89
all 47187
imp 47188 89
spec 1100 1129 3273
= 337 1306
imp 47191 89
all 47192
imp 47193 89
imp 518 47194
imp 37356 47195
spec 991 179 3273
spec 47196 292 47197
mp 37352 47198 44387
mp 2435 47199 3273
mp 47189 47190 47200
* 41284 5
s 46532
= 47202 47203
imp 47204 89
all 47205
imp 47206 89
imp 47207 89
all 47208
imp 47209 89
* 923 41246
* 40036 47211
+ 47212 5
* 41247 47213
= 47214 47171
imp 47215 89
all 47216
imp 47217 89
* 775 41197
* 937 47219
+ 47220 1
spec 47208 47221 3273
* 41198 47221
* 40360 47220
s 47224
= 47223 47225
spec 47216 47220 3273
= 47214 1
* 41198 47220
+ 47229 47179
* 41247 47212
+ 47231 47170
= 47232 1
+ 47229 47182
* 41246 41246
* 41246 47235
s 47236
+ 47231 47237
= 47238 1
* 1254 47220
s 47240
+ 47229 47241
* 41892 47212
s 47243
+ 47231 47244
= 47245 1
+ 41198 1254
* 47247 47220
s 47248
+ 41247 41892
* 47250 47212
s 47251
* 1 47212
s 47253
= 47252 47254
= 1 40397
= 40397 1
+ 775 179
* 47258 282
s 47259
+ 923 775
* 47261 281
s 47262
= 47263 1
+ 41197 1254
s 47265
= 1 47250
+ 41247 1
+ 41246 1
s 47269
= 47268 47270
spec 11 41197 3273
spec 47271 1254 47272
refl 47247
law 47274
subst 47267 47247 47266 47273 47275
= 47263 204
* 47261 1
+ 1309 1042
= 47278 47279
+ 1301 5
* 47281 1
+ 43649 59
= 47282 47283
all 47284
spec 80 775 3273
spec 47285 179 47286
spec 47280 282 47287
refl 47260
law 47289
subst 47277 47259 47265 47288 47290
subst 47264 47266 47247 47276 47291
s 21114
= 40397 47293
+ 775 17
s 47295
= 1 47261
addS 775 17
law 47298
refl 47258
law 47300
subst 47297 47258 47296 47299 47301
= 1301 204
+ 923 123
= 1 47304
refl 47295
law 47306
subst 47305 47295 138 3273 47307
refl 923
law 47309
subst 47303 138 47295 47308 47310
subst 44965 47296 47258 47302 47311
refl 40360
law 47313
subst 47294 923 47258 47312 47314
subst 47257 47260 47247 47292 47315
subst 47256 40360 47247 47316 47314
refl 47249
law 47318
subst 47255 47247 40360 47317 47319
+ 47229 47240
s 47321
+ 47231 47243
s 47323
= 47324 204
= 1 47251
* 47250 1
* 41247 1
* 41892 1
+ 47328 47329
= 47327 47330
+ 41284 5
* 47332 1
* 41284 1
+ 47334 59
= 47333 47335
all 47336
spec 80 41198 3273
spec 47337 1254 47338
spec 47331 47220 47339
refl 47248
law 47341
subst 47326 47248 47321 47340 47342
refl 47322
law 47344
subst 47325 47321 47248 47343 47345
addS 47229 47240
law 47347
subst 47246 47322 47249 47346 47348
subst 47246 47249 47225 47320 47349
+ 47231 204
= 47238 47351
= 1 47243
= 47243 1
* 179 937
* 282 47219
* 47355 47356
* 281 47211
* 1 47358
= 47359 47236
* 775 40036
= 1 47361
= 47361 1
* 775 37435
* 775 17
* 923 47365
= 47366 1309
refl 47364
law 47368
subst 47367 37435 282 3273 47369
+ 46944 3930
+ 3647 47371
+ 5 47372
= 1 47366
= 47366 1
+ 5 3647
* 3353 47376
* 3464 45384
= 47378 1
+ 47376 47371
+ 45384 1
+ 17 3661
= 47381 47382
spec 44731 3647 44732
spec 47383 47371 47384
* 51 47376
* 123 47376
+ 47386 47387
* 51 45384
* 138 45384
+ 47389 47390
= 47391 1
+ 47376 47387
+ 45384 47390
= 47394 47381
= 47390 1
+ 3930 46944
spec 6323 46944 6324
* 123 3647
+ 159 47399
* 138 3660
+ 157 47401
= 47402 1
+ 3930 47399
+ 5226 47401
= 47405 6321
= 47401 1
* 5 1102
* 17 2033
= 47409 70
refl 47408
law 47411
subst 47410 1102 3660 45750 47412
* 3930 17
spec 5421 17 5422
* 159 17
* 157 123
= 47417 3327
refl 47416
law 47419
subst 47418 159 3930 3944 47420
= 1 47417
spec 5433 17 5439
subst 47422 47416 47399 47423 47420
subst 47407 47416 47414 47421 47424
subst 47407 47414 47408 47415 47425
subst 47407 47408 46944 47413 47426
refl 47404
law 47428
subst 47406 47399 46944 47427 47429
+ 1 47401
= 47402 47431
refl 47400
law 47433
subst 47432 159 3930 3944 47434
subst 47403 47404 47397 47430 47435
* 138 25
+ 157 428
= 47437 47438
spec 3509 5 3510
spec 47439 3647 47440
subst 47396 47400 47397 47436 47441
subst 47396 47397 47371 47398 47442
refl 47393
law 47444
subst 47395 47387 47371 47443 47445
+ 1 47390
= 47391 47447
= 47389 1
* 51 3647
+ 777 47450
+ 5396 46120
= 47452 1
+ 5 47450
+ 17 46120
= 47455 25
spec 56 3647 3273
refl 47454
law 47458
subst 47456 47450 3647 47457 47459
+ 1 46120
= 47452 47461
refl 47451
law 47463
subst 47462 777 5 5526 47464
subst 47453 47454 47376 47460 47465
spec 46140 3647 46141
subst 47449 47451 47376 47466 47467
refl 47388
law 47469
subst 47448 47386 47376 47468 47470
subst 47392 47393 47380 47446 47471
spec 3554 47376 3560
subst 47379 47388 47380 47472 47473
subst 47379 47380 47373 47385 47474
* 3353 37435
* 3464 47365
= 47477 3552
= 47365 1
* 3797 5
* 3353 17
= 47481 1
+ 777 69
+ 5396 1102
= 47484 1
+ 5 69
+ 17 1102
= 47487 25
refl 47486
law 47489
subst 47488 69 3647 3654 47490
= 47484 3629
refl 47483
law 47493
subst 47492 777 5 5526 47494
subst 47485 47486 47376 47491 47495
= 46209 46212
spec 3558 17 3559
spec 47497 5 47498
subst 47482 47483 47376 47496 47499
= 47365 3887
= 775 1
spec 42600 51 42601
= 1 3367
= 3367 1
= 3600 204
add0 17
law 47507
refl 3810
law 47509
subst 47506 3809 17 47508 47510
addS 17 0
law 47512
subst 47505 3810 179 47511 47513
refl 3752
law 47515
subst 47504 3752 179 47514 47516
subst 47502 3752 3797 47503 47517
refl 37435
law 47519
subst 47501 179 3797 47518 47520
subst 47479 47480 47376 47500 47521
refl 47476
law 47523
subst 47478 37435 47376 47522 47524
* 1 47365
= 47366 47526
subst 47527 775 3353 3615 47369
subst 47375 47476 47377 47525 47528
subst 47375 47377 47373 47475 47529
subst 47374 47364 47373 47530 47369
+ 5 3930
* 3797 47532
+ 17 5226
* 3353 47534
= 47535 1
+ 3647 46944
+ 47532 47537
+ 3660 47038
+ 47534 47539
= 47540 1
+ 3930 47537
+ 5 47542
+ 5226 47539
+ 17 47544
= 47545 25
= 47544 1
+ 3647 47397
+ 5226 47038
+ 3660 47549
= 47550 3661
refl 47548
law 47552
subst 47551 47397 47371 47398 47553
+ 5226 3661
+ 3660 6321
= 47555 47556
+ 5234 8
+ 5 5545
= 47558 47559
all 47560
spec 34 3930 3273
spec 47561 3647 47562
spec 47557 46944 47563
subst 47547 47548 47372 47554 47564
refl 47543
law 47566
subst 47546 47542 47372 47565 47567
+ 47534 1
+ 17 6321
= 47569 47570
spec 44731 3930 44732
spec 47571 47537 47572
subst 47541 47543 47373 47568 47573
* 51 47532
* 17 47532
+ 47575 47576
* 51 47534
* 123 47534
+ 47578 47579
= 47580 1
+ 47532 47576
+ 47534 47579
= 47583 47569
= 47579 1
+ 69 47074
* 123 5226
+ 1102 47587
= 47588 1
+ 3647 47074
+ 3660 47587
= 47591 3661
= 47587 1
* 3647 123
spec 5469 123 5470
* 1102 138
= 47596 3444
refl 47084
law 47598
subst 47597 69 3647 3654 47599
= 1 47596
spec 5481 123 5487
subst 47601 47084 47074 47602 47599
subst 47593 47084 47594 47600 47603
subst 47593 47594 46944 47595 47604
refl 47590
law 47606
subst 47592 47074 46944 47605 47607
+ 1 47587
= 47588 47609
refl 47586
law 47611
subst 47610 69 3647 3654 47612
subst 47589 47590 47537 47608 47613
* 123 25
+ 1102 993
= 47615 47616
spec 5696 5 5697
spec 47617 3930 47618
subst 47585 47586 47537 47614 47619
refl 47582
law 47621
subst 47584 47576 47537 47620 47622
+ 1 47579
= 47580 47624
= 47578 1
+ 777 46782
* 51 5226
+ 5396 47628
= 47629 1
+ 5 46782
+ 17 47628
= 47632 25
spec 56 3930 3273
refl 47631
law 47635
subst 47633 46782 3930 47634 47636
+ 1 47628
= 47629 47638
refl 47627
law 47640
subst 47639 777 5 5526 47641
subst 47630 47631 47532 47637 47642
spec 46140 3930 46141
subst 47626 47627 47532 47643 47644
refl 47577
law 47646
subst 47625 47575 47532 47645 47647
subst 47581 47582 47538 47623 47648
spec 47497 47532 47498
subst 47536 47577 47538 47649 47650
subst 47536 47538 47373 47574 47651
* 3797 937
* 3353 40036
= 47654 46209
= 40036 1
* 3353 5
* 3464 17
= 47658 1
+ 777 159
+ 5396 157
= 47661 1
+ 5 159
+ 17 157
= 47664 25
refl 47663
law 47666
subst 47665 159 3930 3944 47667
= 47661 3948
refl 47660
law 47670
subst 47669 777 5 5526 47671
subst 47662 47663 47532 47668 47672
spec 3554 5 3560
subst 47659 47660 47532 47673 47674
= 40036 3887
refl 937
law 47677
subst 47676 775 3353 3615 47678
subst 47656 47657 47532 47675 47679
refl 47653
law 47681
subst 47655 937 47532 47680 47682
* 1 40036
= 47361 47684
refl 47355
law 47686
subst 47685 179 3797 47518 47687
subst 47363 47653 47533 47683 47688
subst 47363 47533 47373 47652 47689
subst 47363 47373 47364 47531 47690
subst 47363 47364 41197 47370 47691
subst 47362 47355 41197 47692 47687
* 41246 1
= 47694 47236
= 1 47358
= 47358 1
* 282 775
* 47698 41197
* 281 923
* 47700 41246
* 1 41246
= 47701 47702
spec 27117 775 27118
refl 47699
law 47705
subst 47703 47698 41197 47704 47706
= 1 47701
* 47700 1
* 281 1309
= 47709 47710
spec 29053 775 29054
spec 47711 41197 47712
subst 47708 47699 47356 47713 47706
subst 47697 47699 47180 47707 47714
refl 47356
law 47716
subst 47696 47356 47180 47715 47717
refl 47181
law 47719
subst 47695 47180 47356 47718 47720
subst 47360 41197 47355 47693 47721
* 40036 1
* 41892 47723
* 47361 2579
= 47724 47725
* 44462 59
* 1306 4019
= 47727 47728
all 47729
* 43646 59
* 2735 70
= 47731 47732
all 47733
all 47734
spec 1108 179 3273
spec 47735 282 47736
spec 47730 937 47737
spec 47726 47219 47738
subst 47354 47357 47181 47722 47739
refl 47240
law 47741
subst 47353 47240 47181 47740 47742
refl 47234
law 47744
subst 47352 47181 47240 47743 47745
subst 47239 47242 47225 47350 47746
+ 47231 1
= 47232 47748
refl 47230
law 47750
subst 47749 47179 47182 3273 47751
subst 47233 47234 47225 47747 47752
+ 47212 1
* 41247 47754
+ 47231 47328
= 47755 47756
* 41284 8
+ 47202 47334
= 47758 47759
all 47760
spec 74 41198 3273
spec 47761 47220 47762
spec 47757 1 47763
subst 47228 47230 47225 47753 47764
mp 47226 47227 47765
intro 47766
mp 47218 47222 47767
intro 47768
mp 47210 3273 47769
intro 47770
gen 47771
mp 47185 47201 47772
intro 47773
dne 47774
mp 47178 3273 47775
intro 47776
gen 47777
mp 47142 47169 47778
intro 47779
dne 47780
mp 47139 3273 47781
intro 47782
gen 47783
mp 1127 3273 47784
intro 47785
dne 47786
intro 47787
intro 47788
intro 47789
intro 47790
gen 47791
gen 47792
gen 47793
gen 47794
mp 1150 47129 47795
intro 47796
* 2033 69
= 47798 1
* 123 83
* 123 69
* 138 47801
= 47802 1
* 123 45680
* 157 159
= 1 47805
spec 5433 70 5439
refl 1104
law 47808
subst 47806 1104 47804 47807 47809
= 47802 428
= 47801 1
* 17 159
= 1 47813
= 47813 1
= 47813 70
refl 45680
law 47817
subst 47816 70 3887 46736 47818
subst 47815 47072 46940 47093 47819
subst 47814 45680 46940 47820 47818
* 17 64
= 47399 1
* 1 69
= 47408 59
refl 47824
law 47826
subst 47825 69 3647 3654 47827
* 3887 5
spec 46730 5 46731
* 70 5
= 47416 3887
refl 47831
law 47833
subst 47832 70 3887 46736 47834
= 1 47416
spec 5311 5 46741
subst 47836 47831 47822 47837 47834
subst 47823 47831 47829 47835 47838
subst 47823 47829 47824 47830 47839
subst 47823 47824 46940 47828 47840
= 47801 993
refl 83
law 47843
subst 47842 59 64 29095 47844
subst 47812 47822 46940 47841 47845
subst 47812 46940 45680 47821 47846
refl 47800
law 47848
subst 47811 83 45680 47847 47849
subst 47803 47804 1104 47810 47850
spec 46055 59 46056
subst 47799 47800 1104 47851 47852
gen 47853
gen 47854
gen 47855
gen 47856
mp 1109 47797 47857
intro 47858
* 17 46631
s 47860
= 20358 47861
imp 47862 89
all 47863
imp 47864 89
s 59
* 6 47866
= 47867 1095
spec 47863 47866 3273
s 64
* 204 47870
* 1 1
* 1 47872
s 47873
= 47871 47874
* 6 5
s 47876
* 41948 47877
= 47878 1
+ 47872 47873
+ 47872 47880
+ 47872 47881
+ 1 47882
+ 1 47883
+ 1 47884
+ 51 47885
+ 51 47886
* 204 204
* 204 47888
s 47889
* 6 6
* 6 47891
s 47892
= 1 47893
= 47893 1
+ 47886 51
+ 1093 1094
+ 1093 47897
+ 1093 47898
+ 5 47899
+ 5 47900
+ 5 47901
+ 51 47902
+ 47903 51
= 47904 1
+ 47885 51
+ 51 47906
+ 47902 51
+ 51 47908
= 47909 337
= 47908 1
+ 51 47884
+ 1 47912
spec 3343 47884 3345
+ 47884 51
+ 1 47915
+ 47901 51
+ 5 47917
= 47918 8
= 47917 1
+ 51 47883
+ 1 47921
spec 3343 47883 3345
+ 47883 51
+ 1 47924
+ 47900 51
+ 5 47926
= 47927 8
= 47926 1
+ 51 47882
+ 1 47930
spec 3343 47882 3345
+ 47882 51
+ 1 47933
+ 47899 51
+ 5 47935
= 47936 8
= 47935 1
+ 51 47881
+ 47872 47939
+ 1093 337
+ 1093 1
+ 51 47942
= 47941 47943
+ 46631 8
+ 46631 1
+ 5 47946
= 47945 47947
all 47948
spec 34 47872 3273
spec 47949 51 47950
spec 47944 47881 47951
+ 47881 51
+ 47872 47953
+ 47898 51
+ 1093 47955
= 47956 47942
= 47955 1
+ 51 47880
+ 47872 47959
spec 47944 47880 47951
+ 47880 51
+ 47872 47962
+ 47897 51
+ 1093 47964
= 47965 47942
= 47964 1
+ 51 47873
+ 47872 47968
spec 47944 47873 47951
+ 47873 51
+ 47872 47971
+ 1094 51
+ 1093 47973
= 47974 47942
+ 1094 1
+ 1 1094
= 47976 47977
spec 15 47873 3273
spec 47978 51 47979
refl 47972
law 47981
subst 47975 47971 47968 47980 47982
+ 47897 1
+ 1093 47976
= 47984 47985
+ 46631 5
+ 47987 1
= 47988 47945
all 47989
spec 23 47872 3273
spec 47990 47873 47991
spec 47986 51 47992
subst 47967 47972 47969 47983 47993
subst 47967 47969 47959 47970 47994
refl 47963
law 47996
subst 47966 47962 47959 47995 47997
+ 47898 1
+ 1093 47984
= 47999 48000
spec 47990 47880 47991
spec 48001 51 48002
subst 47958 47963 47960 47998 48003
subst 47958 47960 47939 47961 48004
refl 47954
law 48006
subst 47957 47953 47939 48005 48007
+ 47899 1
+ 1093 47999
= 48009 48010
spec 47990 47881 47991
spec 48011 51 48012
subst 47938 47954 47940 48008 48013
subst 47938 47940 47930 47952 48014
refl 47934
law 48016
subst 47937 47933 47930 48015 48017
+ 47900 1
+ 5 48009
= 48019 48020
spec 22 47882 3397
spec 48021 51 48022
subst 47929 47934 47931 48018 48023
subst 47929 47931 47921 47932 48024
refl 47925
law 48026
subst 47928 47924 47921 48025 48027
+ 47901 1
+ 5 48019
= 48029 48030
spec 22 47883 3397
spec 48031 51 48032
subst 47920 47925 47922 48028 48033
subst 47920 47922 47912 47923 48034
refl 47916
law 48036
subst 47919 47915 47912 48035 48037
+ 47902 1
+ 5 48029
= 48039 48040
spec 22 47884 3397
spec 48041 51 48042
subst 47911 47916 47913 48038 48043
subst 47911 47913 47886 47914 48044
refl 47907
law 48046
subst 47910 47906 47886 48045 48047
+ 47903 1
+ 51 48039
= 48049 48050
spec 3471 47885 3472
spec 48051 51 48052
subst 47905 47907 47887 48048 48053
s 47886
= 1 47904
+ 47886 0
s 48057
+ 47903 0
s 48059
= 48060 204
add0 47886
law 48062
refl 48058
law 48064
subst 48061 48057 47886 48063 48065
addS 47886 0
law 48067
subst 47905 48058 48055 48066 48068
refl 47896
law 48070
subst 48056 47896 48055 48069 48071
= 47893 204
= 47892 1
+ 1 47872
+ 1 48075
+ 51 48076
* 337 48077
+ 5 1093
+ 5 48079
+ 51 48080
* 3465 48081
= 48082 1
+ 1 47881
+ 48077 48084
+ 5 47898
+ 48081 48086
= 48087 1
+ 48076 48084
+ 51 48089
+ 48080 48086
+ 51 48091
= 48092 337
= 48091 1
+ 48075 48084
+ 1 48095
+ 48079 48086
+ 5 48097
= 48098 8
= 48097 1
+ 47872 48084
+ 1 48101
+ 1093 48086
+ 5 48103
= 48104 8
+ 1093 8
+ 5 47942
= 48106 48107
spec 47949 1 47950
spec 48108 47881 48109
refl 48102
law 48111
subst 48105 48101 47883 48110 48112
+ 48079 1
= 48114 48107
spec 22 47872 3397
spec 48115 48084 48116
subst 48100 48102 47884 48113 48117
refl 48096
law 48119
subst 48099 48095 47884 48118 48120
+ 48080 1
+ 5 48114
= 48122 48123
spec 22 48075 3397
spec 48124 48084 48125
subst 48094 48096 47885 48121 48126
refl 48090
law 48128
subst 48093 48089 47885 48127 48129
+ 48081 1
+ 51 48122
= 48131 48132
spec 3471 48076 3472
spec 48133 48084 48134
subst 48088 48090 47886 48130 48135
* 51 48077
* 1 48077
+ 48137 48138
* 51 48081
* 5 48081
+ 48140 48141
= 48142 1
+ 48077 48138
+ 48081 48141
= 48145 48131
= 48141 1
* 1 48076
+ 52 48148
* 5 48080
+ 29085 48150
= 48151 1
+ 1 48148
+ 5 48150
= 48154 8
= 48150 1
* 1 48075
+ 47872 48157
* 5 48079
+ 1093 48159
= 48160 47942
* 5 8
+ 1093 59
= 48162 48163
spec 73 1 44857
spec 48164 47872 48165
refl 48158
law 48167
subst 48161 48157 47880 48166 48168
spec 48164 48075 48165
subst 48156 48158 47881 48169 48170
refl 48153
law 48172
subst 48155 48148 47881 48171 48173
+ 1 48150
= 48151 48175
refl 48149
law 48177
subst 48176 52 1 44865 48178
subst 48152 48153 48084 48174 48179
spec 44870 48076 44871
subst 48147 48149 48084 48180 48181
refl 48144
law 48183
subst 48146 48138 48084 48182 48184
+ 1 48141
= 48142 48186
= 48140 1
* 51 48076
+ 3521 48189
* 51 48080
+ 3521 48191
= 48192 1
+ 51 48189
+ 51 48191
= 48195 337
= 48191 1
* 51 48075
+ 55 48198
* 51 48079
+ 777 48200
= 48201 1
+ 1 48198
+ 5 48200
= 48204 8
= 48200 1
* 51 47872
+ 55 48207
* 51 1093
+ 777 48209
= 48210 1
+ 1 48207
+ 5 48209
= 48213 8
spec 56 47872 3273
refl 48212
law 48216
subst 48214 48207 47872 48215 48217
+ 1 48209
= 48210 48219
refl 48208
law 48221
subst 48220 55 1 3528 48222
subst 48211 48212 48075 48218 48223
spec 3543 1 3544
spec 3542 47872 48225
subst 48206 48208 48075 48224 48226
refl 48203
law 48228
subst 48205 48198 48075 48227 48229
+ 1 48200
= 48201 48231
refl 48199
law 48233
subst 48232 55 1 3528 48234
subst 48202 48203 48076 48230 48235
spec 3542 48075 48225
subst 48197 48199 48076 48236 48237
refl 48194
law 48239
subst 48196 48189 48076 48238 48240
+ 1 48191
= 48192 48242
refl 48190
law 48244
subst 48243 3521 51 3534 48245
subst 48193 48194 48077 48241 48246
spec 3539 48076 3545
subst 48188 48190 48077 48247 48248
refl 48139
law 48250
subst 48187 48137 48077 48249 48251
subst 48143 48144 48085 48185 48252
spec 3558 1 3559
spec 3557 48077 48254
subst 48083 48139 48085 48253 48255
subst 48083 48085 47886 48136 48256
* 337 47888
* 3465 47891
= 48259 3555
= 47891 1
* 337 337
* 3465 3465
= 48263 1
+ 337 48075
spec 3470 48075 3473
* 1 337
+ 3475 48267
* 5 3465
+ 3478 48269
= 48270 1
+ 337 48267
+ 3465 48269
= 48273 3469
= 48269 1
+ 52 47872
+ 29085 1093
+ 1 1093
= 48277 48278
refl 48276
law 48280
subst 48279 52 1 44865 48281
spec 44870 1 44871
subst 48275 48276 48075 48282 48283
refl 48272
law 48285
subst 48274 48267 48075 48284 48286
+ 1 48269
= 48270 48288
refl 48268
law 48290
subst 48289 3475 337 3547 48291
subst 48271 48272 48265 48287 48292
spec 3557 337 48254
subst 48264 48268 48265 48293 48294
subst 48264 48265 48077 48266 48295
* 337 204
* 3465 6
= 48298 3555
refl 48297
law 48300
subst 48299 204 337 3590 48301
= 47891 3594
refl 47888
law 48304
subst 48303 204 337 3590 48305
subst 48261 48297 48262 48302 48306
subst 48261 48262 48077 48296 48307
refl 48258
law 48309
subst 48260 47888 48077 48308 48310
* 1 47891
= 47892 48312
refl 47889
law 48314
subst 48313 204 337 3590 48315
subst 48074 48258 48078 48311 48316
subst 48074 48078 47886 48257 48317
refl 47890
law 48319
subst 48073 47889 47886 48318 48320
subst 47895 48055 47896 48072 48321
subst 47895 47896 47887 48054 48322
subst 47894 47890 47887 48323 48320
+ 51 337
+ 51 48075
* 48325 48326
+ 51 3465
+ 51 48079
* 48328 48329
= 48330 1
+ 1 48084
+ 51 48332
+ 48326 48333
+ 5 48086
+ 51 48335
+ 48329 48336
= 48337 1
+ 48075 48333
+ 51 48339
+ 48079 48336
+ 51 48341
= 48342 337
= 48341 1
+ 47872 48333
+ 1 48345
+ 1093 48336
+ 5 48347
= 48348 8
= 48347 1
+ 47872 48332
+ 51 48351
+ 1093 48335
+ 51 48353
= 48354 337
= 48353 1
spec 48108 48084 48109
subst 48356 48102 47884 48113 48357
refl 48352
law 48359
subst 48355 48351 47884 48358 48360
spec 47944 48332 47951
subst 48350 48352 47912 48361 48362
refl 48346
law 48364
subst 48349 48345 47912 48363 48365
spec 48115 48333 48116
subst 48344 48346 47913 48366 48367
subst 48344 47913 47886 47914 48368
refl 48340
law 48370
subst 48343 48339 47886 48369 48371
+ 48329 1
+ 51 48114
= 48373 48374
spec 3471 48075 3472
spec 48375 48333 48376
subst 48338 48340 47887 48372 48377
* 51 48326
* 337 48326
+ 48379 48380
* 51 48329
* 3465 48329
+ 48382 48383
= 48384 1
+ 48326 48380
+ 48329 48383
= 48387 48373
= 48383 1
+ 1 47880
+ 48326 48390
+ 5 47897
+ 48329 48392
= 48393 1
+ 48075 48390
+ 51 48395
+ 48079 48392
+ 51 48397
= 48398 337
= 48397 1
+ 47872 48390
+ 1 48401
+ 1093 48392
+ 5 48403
= 48404 8
spec 48108 47880 48109
refl 48402
law 48407
subst 48405 48401 48084 48406 48408
spec 48115 48390 48116
subst 48400 48402 48332 48409 48410
refl 48396
law 48412
subst 48399 48395 48332 48411 48413
spec 48375 48390 48376
subst 48394 48396 48333 48414 48415
* 1 48326
+ 48379 48417
* 5 48329
+ 48382 48419
= 48420 1
+ 48326 48417
+ 48329 48419
= 48423 48373
= 48419 1
+ 52 48157
+ 29085 48159
= 48427 1
+ 1 48157
+ 5 48159
= 48430 8
refl 48429
law 48432
subst 48431 48157 47880 48166 48433
+ 1 48159
= 48427 48435
refl 48426
law 48437
subst 48436 52 1 44865 48438
subst 48428 48429 48390 48434 48439
spec 44870 48075 44871
subst 48425 48426 48390 48440 48441
refl 48422
law 48443
subst 48424 48417 48390 48442 48444
+ 1 48419
= 48420 48446
= 48382 1
+ 3521 48198
+ 3521 48200
= 48450 1
+ 51 48198
+ 51 48200
= 48453 337
refl 48452
law 48455
subst 48454 48198 48075 48227 48456
= 48450 48231
refl 48449
law 48459
subst 48458 3521 51 3534 48460
subst 48451 48452 48326 48457 48461
spec 3539 48075 3545
subst 48448 48449 48326 48462 48463
refl 48418
law 48465
subst 48447 48379 48326 48464 48466
subst 48421 48422 48391 48445 48467
spec 3557 48326 48254
subst 48389 48418 48391 48468 48469
subst 48389 48391 48333 48416 48470
refl 48386
law 48472
subst 48388 48380 48333 48471 48473
+ 1 48383
= 48384 48475
refl 48381
law 48477
subst 48476 48379 48326 48464 48478
subst 48385 48386 48334 48474 48479
* 48328 1
+ 55 3555
= 48481 48482
spec 3558 337 3559
spec 48483 48326 48484
subst 48331 48381 48334 48480 48485
subst 48331 48334 47887 48378 48486
* 204 1
s 48488
* 48325 48489
* 48328 47877
= 48491 48481
= 47877 1
+ 48075 51
+ 48079 51
= 48495 1
+ 51 47872
+ 1 48497
spec 3343 47872 3345
+ 47872 51
+ 1 48500
+ 1093 51
+ 5 48502
= 48503 8
= 47942 48278
spec 15 47872 3273
spec 48505 51 48506
refl 48501
law 48508
subst 48504 48500 48497 48507 48509
spec 48115 51 48116
subst 48496 48501 48498 48510 48511
subst 48496 48498 48326 48499 48512
s 48075
= 1 48495
+ 48075 0
s 48516
+ 48079 0
s 48518
= 48519 204
add0 48075
law 48521
refl 48517
law 48523
subst 48520 48516 48075 48522 48524
addS 48075 0
law 48526
subst 48496 48517 48514 48525 48527
refl 48494
law 48529
subst 48515 48494 48514 48528 48530
= 47877 204
= 47876 1
* 337 1
* 3465 5
= 48535 1
+ 55 47872
+ 777 1093
= 48538 48278
refl 48537
law 48540
subst 48539 55 1 3528 48541
spec 3557 1 48254
subst 48536 48537 48075 48542 48543
= 47876 64
refl 48488
law 48546
subst 48545 204 337 3590 48547
subst 48533 48534 48075 48544 48548
refl 48489
law 48550
subst 48532 48488 48075 48549 48551
subst 48493 48514 48494 48531 48552
subst 48493 48494 48326 48513 48553
refl 48490
law 48555
subst 48492 48489 48326 48554 48556
* 1 47877
= 47878 48558
s 204
= 41948 1
+ 337 51
+ 3465 51
= 48563 1
+ 51 3568
+ 51 3571
= 48566 337
refl 48565
law 48568
subst 48567 3568 337 3570 48569
spec 3470 51 3473
subst 48564 48565 48325 48570 48571
s 337
= 1 48563
+ 337 0
s 48575
+ 3465 0
s 48577
= 48578 204
add0 337
law 48580
refl 48576
law 48582
subst 48579 48575 337 48581 48583
addS 337 0
law 48585
subst 48564 48576 48573 48584 48586
refl 48562
law 48588
subst 48574 48562 48573 48587 48589
= 41948 204
refl 48560
law 48592
subst 48591 204 337 3590 48593
subst 48561 48573 48562 48590 48594
subst 48561 48562 48325 48572 48595
* 48560 48489
refl 48597
law 48598
subst 48559 48560 48325 48596 48599
subst 47879 48490 48327 48557 48600
subst 47879 48327 47887 48487 48601
subst 47879 47887 47890 48324 48602
subst 47875 204 5 20353 48603
mp 47868 47869 48604
intro 48605
mp 47865 3273 48606
intro 48607
gen 48608
mp 207 20331 48609
intro 48610
dne 48611
intro 48612
gen 48613
mp 1101 47859 48614
intro 48615
imp 518 12150
spec 200 0 3273
spec 48617 1 48618
mp 518 48619 3273
subst 2529 1 0 3273 43762
mp 12149 48620 48621
intro 48622
mp 203 29946 48623
intro 48624
gen 48625
mp 1092 48616 48626
intro 48627
imp 1070 89
all 48629
= 43467 17
imp 48631 89
all 48632
imp 48633 89
imp 48634 89
imp 817 48635
imp 48636 89
imp 48637 89
all 48638
imp 48639 89
* 204 5
spec 1054 48641 3273
spec 48640 17 48642
imp 826 89
all 48644
imp 48645 89
spec 48644 1 3273
imp 43474 826
* 1130 1
+ 48649 5
= 48650 282
imp 48651 89
all 48652
imp 48653 89
imp 48654 89
imp 40943 48655
imp 48656 89
imp 48657 40952
all 48658
= 1063 281
imp 48660 89
all 48661
imp 48662 89
imp 48663 89
imp 1061 48664
imp 48665 89
= 281 1072
imp 48667 89
all 48668
imp 48669 89
imp 48670 89
imp 1061 48671
imp 48672 89
imp 48666 48673
all 48674
all 48675
spec 1083 123 3273
spec 48676 17 48677
spec 48659 5 48678
spec 48648 1 48679
mp 1070 48680 3273
mp 1079 48647 48681
intro 48682
mp 48646 3273 48683
intro 48684
gen 48685
mp 48630 48643 48686
intro 48687
dne 48688
gen 48689
gen 48690
gen 48691
mp 1090 48628 48692
intro 48693
mp 1069 3273 43597
intro 48695
dne 48696
mp 1061 3273 48697
mp 1067 3273 3273
intro 48699
intro 48700
mp 1069 3273 48701
intro 48702
dne 48703
spec 1210 1 3273
= 1 43610
subst 48706 1063 138 3273 43618
subst 21583 1063 1072 43619 48707
mp 1073 48705 48708
intro 48709
mp 1212 3273 48710
intro 48711
gen 48712
mp 1066 48704 48713
intro 48714
dne 48715
mp 1076 48698 48716
intro 48717
intro 48718
gen 48719
gen 48720
gen 48721
gen 48722
mp 1084 48694 48723
intro 48724
= 1043 179
imp 48726 89
all 48727
imp 48728 89
imp 48729 89
imp 1041 48730
imp 48731 89
imp 48732 89
all 48733
imp 48734 89
imp 1053 48735
all 48736
= 20359 0
imp 48738 89
all 48739
imp 48740 89
imp 48741 89
imp 20357 48742
imp 48743 89
imp 48744 89
all 48745
imp 48746 89
ind 1053
+ 58 0
= 48749 0
imp 48750 89
all 48751
imp 48752 89
imp 48753 89
imp 983 48754
imp 48755 89
spec 48745 0 3273
mp 983 3273 47144
* 204 0
+ 48759 0
= 48760 0
spec 48751 0 3273
* 6 0
+ 48763 0
= 48764 1
mul0 204
law 48766
add0 48759
law 48768
subst 48765 48759 0 48767 48769
mp 48761 48762 48770
intro 48771
mp 48753 48758 48772
intro 48773
mp 48756 48757 48774
intro 48775
mp 48747 48748 48776
+ 1309 5
= 48778 775
imp 48779 89
all 48780
imp 48781 89
imp 48782 89
imp 20374 48783
imp 48784 89
imp 48785 89
all 48786
imp 48787 89
mp 1047 3273 3273
intro 48789
intro 48790
mp 1049 3273 48791
intro 48792
dne 48793
+ 43649 5
= 48795 923
imp 48796 89
all 48797
imp 48798 89
imp 48799 89
imp 20389 48800
imp 48801 89
imp 48802 89
all 48803
imp 48804 89
= 6 775
imp 48806 89
s 179
+ 48808 1
= 48809 923
imp 48810 89
all 48811
imp 48812 89
+ 1309 179
= 48814 775
imp 48815 89
all 48816
imp 48817 89
imp 48818 89
imp 48813 48819
imp 48820 89
spec 48803 6 3273
imp 3806 89
+ 796 1
= 48824 5
imp 48825 89
all 48826
imp 48827 89
imp 48823 48828
imp 12193 48829
spec 221 6 3273
spec 48830 775 48831
mp 42803 48832 3273
mp 48807 48833 3273
mp 48813 3273 48834
+ 1042 6
= 48836 179
spec 48816 1 3273
+ 1306 179
= 48839 1
s 1043
s 43640
= 48842 204
refl 48841
law 48844
subst 48843 1043 17 3273 48845
addS 1042 5
law 48847
subst 48840 48841 179 48846 48848
mp 48837 48838 48849
intro 48850
mp 48818 48835 48851
intro 48852
mp 48821 48822 48853
intro 48854
mp 48805 3273 48855
intro 48856
+ 1309 0
= 48858 775
imp 48859 89
all 48860
imp 48861 89
imp 48862 89
imp 37356 48863
imp 48864 89
spec 48803 0 3273
spec 983 123 3273
mp 37356 3273 48867
+ 3223 0
= 48869 179
spec 48860 204 3273
+ 3317 0
= 48872 1
+ 1042 775
= 43907 1
+ 64 1
+ 64 179
= 48876 48877
= 1 179
refl 6
law 48880
subst 48879 6 775 3273 48881
subst 35186 775 6 48882 35188
+ 58 6
refl 48884
law 48885
subst 48878 6 775 48883 48886
subst 48875 48836 179 48849 48887
mulS 775 1
law 48889
add0 3223
law 48891
subst 48873 3223 48874 48890 48892
subst 48873 48874 179 48888 48893
mp 48870 48871 48894
intro 48895
mp 48862 48868 48896
intro 48897
mp 48865 48866 48898
intro 48899
mp 48805 3273 48900
intro 48901
mp 48807 48857 48902
intro 48903
dne 48904
mp 48805 3273 48905
intro 48906
gen 48907
mp 1046 48794 48908
intro 48909
dne 48910
intro 48911
mp 1049 3273 43797
intro 48913
dne 48914
mp 1041 48912 48915
mp 48788 3273 48916
intro 48917
gen 48918
mp 1052 3273 48919
intro 48920
dne 48921
intro 48922
gen 48923
mp 48737 48777 48924
gen 48925
mp 1055 48725 48926
intro 48927
= 8 775
imp 48929 89
all 48930
imp 48931 89
imp 48932 1023
imp 518 48933
all 48934
imp 48935 1027
imp 48936 89
imp 48937 89
imp 518 48938
imp 48939 89
imp 48940 89
all 48941
imp 48942 89
imp 1035 48943
all 48944
imp 3164 1023
imp 518 48946
all 48947
imp 48948 211
imp 48949 89
imp 48950 89
imp 518 48951
imp 48952 89
imp 48953 89
all 48954
imp 48955 89
ind 1035
= 59 179
imp 48958 89
all 48959
imp 48960 89
imp 3164 48961
imp 518 48962
all 48963
imp 113 89
imp 48964 48965
imp 48966 89
imp 48967 89
imp 983 48968
imp 48969 89
spec 48954 204 3273
mp 518 16014 3273
mp 3164 48972 3273
mp 9043 9044 48973
intro 48974
dne 48975
intro 48976
intro 48977
gen 48978
mp 48964 3273 48979
mp 113 48980 43449
intro 48981
mp 48967 48758 48982
intro 48983
mp 48970 48971 48984
intro 48985
mp 48956 48957 48986
= 8 923
imp 48988 89
all 48989
imp 48990 89
imp 48991 1023
imp 518 48992
all 48993
imp 1361 89
imp 48994 48995
imp 48996 89
imp 48997 89
imp 518 48998
imp 48999 89
imp 49000 89
all 49001
imp 49002 89
* 5 179
= 337 49004
imp 49005 89
all 49006
imp 49007 89
* 17 775
= 59 49009
imp 49010 89
all 49011
imp 49012 89
imp 48932 49013
imp 518 49014
all 49015
= 124 49004
imp 49017 89
all 49018
imp 49019 89
imp 49020 89
imp 49016 49021
imp 49022 89
imp 49023 89
imp 49008 49024
imp 49025 89
spec 49001 3594 3273
= 337 179
imp 49028 89
all 49029
imp 49030 89
spec 991 1 3273
spec 990 6 49032
mp 518 49033 3273
spec 983 5 3273
mp 49031 49034 49035
mp 49008 3273 49036
imp 48879 89
= 70 123
imp 49039 89
all 49040
imp 49041 89
= 70 159
imp 49043 89
all 49044
imp 49045 89
imp 49042 49046
spec 1003 5 4033
spec 49047 179 49048
imp 1113 1165
imp 518 49050
spec 49051 1 3273
mp 518 49052 3273
spec 1006 17 12169
spec 220 179 44160
mp 48932 49055 3273
mp 49038 49056 3273
mp 1041 49054 49057
mp 1019 49053 49058
mp 1023 49049 49059
mp 49013 3273 49060
intro 49061
= 64 49004
spec 49011 5 3273
= 3887 49009
subst 2529 1 179 3273 43762
* 1 775
= 1042 49067
spec 66 179 3273
spec 49068 5 49069
subst 49065 179 1 49066 49070
mp 49063 49064 49071
intro 49072
mp 49013 3273 49073
intro 49074
mp 49038 49062 49075
intro 49076
dne 49077
intro 49078
intro 49079
gen 49080
mp 49016 3273 49081
= 8 49004
imp 49083 89
all 49084
imp 49085 89
spec 42593 1 42594
spec 44311 3594 49087
mp 132 49088 3273
spec 1014 1 3273
spec 1013 6 49090
mp 49031 49091 49035
mp 49086 49089 49092
mp 49020 49082 49093
intro 49094
mp 49023 49037 49095
intro 49096
mp 49026 49027 49097
intro 49098
intro 49099
mp 132 3273 3273
intro 49101
intro 49102
mp 1028 3273 49103
intro 49104
dne 49105
mp 132 49100 49106
intro 49107
mp 1026 3273 3273
intro 49109
intro 49110
mp 1028 3273 49111
intro 49112
dne 49113
mp 1026 49108 49114
intro 49115
mp 1029 3273 3273
intro 49117
intro 49118
mp 1031 3273 49119
intro 49120
dne 49121
mp 1029 49116 49122
intro 49123
mp 1031 3273 16029
intro 49125
dne 49126
mp 518 49124 49127
intro 49128
mp 1032 49129 3273
mp 49003 3273 49130
intro 49131
gen 49132
mp 1034 3273 49133
intro 49134
dne 49135
intro 49136
gen 49137
mp 48945 48987 49138
gen 49139
mp 1037 48928 49140
intro 49141
+ 29087 1
= 49143 69
imp 49144 89
all 49145
imp 49146 89
= 25 29087
imp 49148 89
all 49149
imp 49150 89
= 124 3486
imp 49152 89
all 49153
imp 49154 89
+ 3486 1
= 49156 5
imp 49157 89
all 49158
imp 49159 89
imp 49160 132
imp 49155 49161
spec 44312 29085 44313
spec 49162 59 49163
= 5 29085
spec 44163 29085 44164
= 1 29087
refl 29085
law 49168
subst 49167 29085 5 29101 49169
mp 49165 49166 49170
mp 49151 49164 49171
= 49156 159
imp 49173 89
all 49174
imp 49175 89
imp 518 49176
imp 46339 49177
= 158 2043
imp 49179 89
all 49180
imp 49181 89
imp 119 49182
imp 44360 49183
all 49184
= 4988 159
imp 49186 89
all 49187
imp 49188 89
imp 119 49189
imp 37410 49190
all 49191
all 49192
spec 168 5 3273
spec 49193 5 49194
spec 49185 51 49195
spec 49178 1 49196
mp 42795 49197 42797
mp 518 49198 3273
mp 49147 49172 49199
intro 49200
gen 49201
gen 49202
mp 1015 49142 49203
intro 49204
+ 3752 1
= 49206 3571
imp 49207 89
all 49208
imp 49209 89
= 4832 18
imp 49211 89
all 49212
imp 49213 89
imp 49214 44309
all 49215
spec 177 5 3273
spec 49216 1 49217
spec 175 51 49218
= 180 3571
imp 49220 89
all 49221
imp 49222 89
= 49206 179
imp 49224 89
all 49225
imp 49226 89
+ 3367 1
= 49228 775
imp 49229 89
all 49230
imp 49231 89
= 49228 5
imp 49233 89
all 49234
imp 49235 89
imp 12193 49236
imp 49232 49237
+ 3369 1
= 49239 17
imp 49240 89
all 49241
imp 49242 89
= 49239 5
imp 49244 89
all 49245
imp 49246 89
imp 119 49247
imp 49243 49248
all 49249
spec 136 3571 3273
spec 49250 6 49251
spec 49238 3568 49252
= 3571 6
imp 3808 49236
spec 121 3571 3273
spec 49255 6 49256
subst 48879 6 3465 3823 48881
subst 3808 3465 6 49258 3755
mp 49254 49257 49259
mp 49227 49253 49260
= 7 3571
imp 49262 89
all 49263
imp 49264 89
imp 197 12193
imp 37422 49266
spec 42854 204 42855
spec 49267 3568 49268
mp 184 49269 3273
= 204 3568
imp 3567 197
spec 121 204 3273
spec 49272 3568 49273
subst 3572 3568 337 3570 3588
subst 3567 337 3568 49275 3590
mp 49271 49274 49276
mp 49265 49270 49277
mp 49223 49261 49278
mp 49210 49219 49279
intro 49280
gen 49281
gen 49282
mp 1008 49205 49283
intro 49284
= 428 1102
imp 49286 89
all 49287
imp 49288 89
* 123 64
= 49290 69
spec 49287 64 3273
= 5287 1
* 993 5
= 5352 3887
refl 49294
law 49296
subst 49295 993 17 3273 49297
= 1 5352
spec 5437 1 5438
spec 5484 5 49300
subst 49299 49294 49290 49301 49297
subst 49293 49294 69 49298 49302
mp 49291 49292 49303
intro 49304
mp 49289 3273 49305
intro 49306
gen 49307
mp 996 3273 49308
intro 49309
dne 49310
intro 49311
gen 49312
gen 49313
gen 49314
mp 1005 49285 49315
intro 49316
+ 3521 1
= 49318 69
imp 49319 89
all 49320
imp 49321 89
= 337 3521
imp 49323 89
all 49324
imp 49325 89
= 49318 5
imp 49327 89
all 49328
imp 49329 89
imp 49330 518
imp 49326 49331
spec 9053 3521 9054
spec 49332 59 49333
= 51 3521
spec 20184 3521 20185
= 1 3521
refl 3521
law 49338
subst 49337 3521 51 3534 49339
mp 49335 49336 49340
mp 49326 49334 49341
= 49318 159
imp 49343 89
all 49344
imp 49345 89
imp 518 49346
imp 349 49347
= 44367 2043
imp 49349 89
all 49350
imp 49351 89
imp 119 49352
imp 345 49353
all 49354
spec 44382 5 44383
spec 49355 51 49356
spec 49348 1 49357
mp 353 49358 3273
mp 518 49359 3273
mp 49322 49342 49360
intro 49361
intro 49362
gen 49363
gen 49364
mp 992 49317 49365
intro 49366
spec 37369 1 37370
mp 102 49368 5177
gen 49369
mp 984 49367 49370
intro 49371
spec 975 0 3273
spec 897 1 3273
mp 750 49374 3273
mp 896 49373 49375
intro 49376
intro 49377
gen 49378
mp 979 49372 49379
intro 49380
= 280 441
imp 49382 446
imp 49383 89
imp 49384 89
all 49385
imp 49386 89
imp 49387 89
all 49388
imp 49389 89
imp 49390 89
all 49391
imp 49392 89
imp 49393 89
all 49394
imp 49395 89
imp 49396 89
all 49397
imp 49398 89
imp 49399 89
all 49400
imp 49401 89
imp 49402 89
all 49403
imp 49404 89
= 180 778
imp 49406 89
all 49407
imp 49408 89
+ 783 17
= 17 49410
imp 49411 89
all 49412
imp 49413 89
imp 49414 89
imp 49409 49415
imp 49416 89
imp 49417 882
imp 49418 89
imp 49419 89
imp 49417 49420
imp 49421 89
imp 49422 89
imp 49405 49423
imp 49424 89
imp 49425 89
all 49426
imp 49427 89
spec 894 1 3273
= 7 778
imp 49430 89
all 49431
imp 49432 89
+ 783 5
= 5 49434
imp 49435 89
all 49436
imp 49437 89
imp 49438 89
imp 49433 49439
imp 49440 89
= 138 804
imp 49442 89
all 49443
imp 49444 89
imp 49445 89
imp 802 49446
imp 49447 89
= 138 819
imp 49449 89
all 49450
imp 49451 89
imp 49452 89
imp 817 49453
imp 49454 89
imp 49455 875
imp 49448 49456
imp 795 49457
all 49458
all 49459
all 49460
imp 49461 89
imp 49441 49462
imp 49463 89
imp 49464 89
imp 49441 49465
imp 49466 89
imp 49467 89
imp 750 49468
imp 49469 89
spec 49426 1 3273
mp 750 3273 3273
s 55
= 1 778
= 778 1
= 778 204
refl 49473
law 49477
subst 49476 55 1 3528 49478
subst 49475 204 3568 3589 49479
subst 49475 3568 337 3570 49480
subst 49474 49473 337 49481 49478
subst 3567 337 49473 49482 3590
spec 97 204 3273
subst 197 204 49473 49483 49484
mp 49433 3273 49485
* 0 49473
+ 49487 1
= 1 49488
spec 49436 0 3273
* 0 778
+ 49491 5
= 1 49492
= 49492 1
spec 3 1 3273
= 49492 13
= 49491 1
* 0 337
spec 49 337 3273
= 49491 48
refl 49487
law 49501
subst 49500 49473 337 49481 49502
subst 49497 49498 0 49499 49503
refl 49488
law 49505
subst 49496 49487 0 49504 49506
subst 49494 2 1 49495 49507
subst 49493 49488 1 49508 49506
mp 49489 49490 49509
intro 49510
mp 49438 49486 49511
intro 49512
mp 49441 3273 49513
= 776 123
imp 49515 89
all 49516
imp 49517 89
spec 192 17 3273
= 924 0
imp 49520 89
all 49521
imp 49522 89
imp 102 37360
imp 49523 49524
spec 40478 0 40479
spec 49525 17 49526
mp 795 49527 3273
mp 37368 49528 37372
mp 49518 49519 49529
intro 49530
dne 49531
intro 49532
intro 49533
intro 49534
gen 49535
gen 49536
gen 49537
mp 49461 49514 49538
intro 49539
mp 49464 49514 49540
intro 49541
mp 49467 49472 49542
intro 49543
mp 49470 49471 49544
intro 49545
mp 49428 49429 49546
intro 49547
intro 49548
gen 49549
mp 898 49381 49550
intro 49551
+ 10755 382
* 49553 49553
+ 49554 10755
+ 49555 575
* 49556 49556
+ 49557 49555
= 1909 49558
+ 25989 9906
* 49560 49560
+ 49561 25989
+ 24828 370
+ 271 49563
* 49564 49564
+ 49565 271
+ 619 49566
* 49567 49567
+ 49568 619
+ 520 630
* 49570 49570
+ 49571 520
+ 49569 49572
* 49573 49573
+ 49574 49569
+ 49575 651
* 49576 49576
+ 49577 49575
= 49562 49578
imp 18909 659
imp 49580 89
imp 49581 89
imp 49579 49582
imp 49583 89
imp 49584 89
imp 49559 49585
imp 49586 89
imp 49587 89
all 49588
imp 49589 89
imp 49590 89
all 49591
imp 49592 89
imp 49593 89
all 49594
imp 49595 89
imp 49596 89
all 49597
imp 49598 89
imp 49599 89
all 49600
imp 49601 89
imp 49602 89
all 49603
imp 49604 89
imp 49605 89
all 49606
imp 49607 89
imp 49608 89
all 49609
imp 49610 89
imp 49611 89
all 49612
imp 49613 89
imp 49614 89
all 49615
imp 49616 89
imp 49617 89
all 49618
imp 49619 89
imp 49620 89
all 49621
imp 49622 89
imp 49623 89
all 49624
imp 49625 89
spec 707 369 3273
+ 528 271
* 49628 49628
+ 49629 528
+ 521 49630
* 49631 49631
+ 49632 521
+ 49633 382
* 49634 49634
+ 49635 49633
+ 49636 575
* 49637 49637
+ 49638 49636
= 7178 49639
+ 271 24760
* 49641 49641
+ 49642 271
+ 619 49643
* 49644 49644
+ 49645 619
+ 521 630
* 49647 49647
+ 49648 521
+ 49646 49649
* 49650 49650
+ 49651 49646
+ 49652 651
* 49653 49653
+ 49654 49652
= 25973 49655
imp 18815 659
imp 49657 89
imp 49658 89
imp 49656 49659
imp 49660 89
imp 49661 89
imp 49640 49662
imp 49663 89
imp 49664 89
all 49665
imp 49666 89
imp 49667 89
all 49668
imp 49669 89
imp 49670 89
all 49671
imp 49672 89
imp 49673 89
all 49674
imp 49675 89
imp 49676 89
all 49677
imp 49678 89
imp 49679 89
all 49680
imp 49681 89
imp 49682 89
all 49683
imp 49684 89
imp 49685 89
all 49686
imp 49687 89
imp 49688 89
all 49689
imp 49690 89
imp 49691 89
all 49692
imp 49693 89
imp 49694 89
all 49695
imp 49696 89
imp 49697 89
all 49698
imp 49699 89
spec 49624 370 3273
+ 536 382
* 49702 49702
+ 49703 536
+ 49704 575
* 49705 49705
+ 49706 49704
= 7062 49707
+ 12956 272
+ 49709 30828
* 49710 49710
+ 49711 49709
+ 528 630
* 49713 49713
+ 49714 528
+ 49712 49715
* 49716 49716
+ 49717 49712
+ 49718 651
* 49719 49719
+ 49720 49718
= 31631 49721
imp 7591 502
imp 49723 89
imp 49724 659
imp 49725 89
imp 49726 89
imp 49722 49727
imp 49728 89
imp 49729 89
imp 49708 49730
imp 49731 89
imp 49732 89
all 49733
imp 49734 89
imp 49735 89
all 49736
imp 49737 89
imp 49738 89
all 49739
imp 49740 89
imp 49741 89
all 49742
imp 49743 89
imp 49744 89
all 49745
imp 49746 89
imp 49747 89
all 49748
imp 49749 89
imp 49750 89
all 49751
imp 49752 89
imp 49753 89
all 49754
imp 49755 89
imp 49756 89
all 49757
imp 49758 89
imp 49759 89
all 49760
imp 49761 89
imp 49762 89
all 49763
imp 49764 89
spec 49698 271 3273
+ 541 379
* 49767 49767
+ 49768 541
+ 1793 49769
* 49770 49770
+ 49771 1793
+ 49772 575
* 49773 49773
+ 49774 49772
= 1820 49775
+ 529 630
* 49777 49777
+ 49778 529
+ 30730 49779
* 49780 49780
+ 49781 30730
+ 49782 651
* 49783 49783
+ 49784 49782
= 31578 49785
imp 7149 499
imp 49787 89
imp 49788 89
imp 7479 49789
imp 49790 89
imp 49791 659
imp 49792 89
imp 49793 89
imp 49786 49794
imp 49795 89
imp 49796 89
imp 49776 49797
imp 49798 89
imp 49799 89
all 49800
imp 49801 89
imp 49802 89
all 49803
imp 49804 89
imp 49805 89
all 49806
imp 49807 89
imp 49808 89
all 49809
imp 49810 89
imp 49811 89
all 49812
imp 49813 89
imp 49814 89
all 49815
imp 49816 89
imp 49817 89
all 49818
imp 49819 89
imp 49820 89
all 49821
imp 49822 89
imp 49823 89
all 49824
imp 49825 89
imp 49826 89
all 49827
imp 49828 89
spec 49763 272 3273
+ 549 280
* 49831 49831
+ 49832 549
+ 542 49833
* 49834 49834
+ 49835 542
+ 2940 49836
* 49837 49837
+ 49838 2940
+ 49839 575
* 49840 49840
+ 49841 49839
= 2952 49842
+ 530 630
* 49844 49844
+ 49845 530
+ 30639 49846
* 49847 49847
+ 49848 30639
+ 49849 651
* 49850 49850
+ 49851 49849
= 30394 49852
imp 6932 496
imp 49854 89
imp 49855 89
imp 7038 49856
imp 49857 89
imp 49858 89
imp 7375 49859
imp 49860 89
= 510 549
imp 49862 89
imp 508 49863
imp 49864 89
imp 49865 656
imp 49866 89
imp 49867 89
imp 49861 49868
imp 49869 89
imp 49870 89
imp 49853 49871
imp 49872 89
imp 49873 89
imp 49843 49874
imp 49875 89
imp 49876 89
all 49877
imp 49878 89
imp 49879 89
all 49880
imp 49881 89
imp 49882 89
all 49883
imp 49884 89
imp 49885 89
all 49886
imp 49887 89
imp 49888 89
all 49889
imp 49890 89
imp 49891 89
all 49892
imp 49893 89
imp 49894 89
all 49895
imp 49896 89
imp 49897 89
all 49898
imp 49899 89
imp 49900 89
all 49901
imp 49902 89
spec 49827 273 3273
+ 560 575
* 49905 49905
+ 49906 560
= 21836 49907
+ 30551 651
* 49909 49909
+ 49910 30551
= 29969 49911
imp 12278 656
imp 49913 89
imp 49914 89
imp 7275 49915
imp 49916 89
imp 49917 89
imp 49912 49918
imp 49919 89
imp 49920 89
imp 49908 49921
imp 49922 89
imp 49923 89
all 49924
imp 49925 89
imp 49926 89
all 49927
imp 49928 89
imp 49929 89
all 49930
imp 49931 89
imp 49932 89
all 49933
imp 49934 89
imp 49935 89
all 49936
imp 49937 89
imp 49938 89
all 49939
imp 49940 89
imp 49941 89
all 49942
imp 49943 89
imp 49944 89
all 49945
imp 49946 89
spec 49901 280 3273
+ 9946 572
* 49949 49949
+ 49950 9946
+ 1906 49951
* 49952 49952
+ 49953 1906
= 21775 49954
+ 479 645
* 49956 49956
+ 49957 479
+ 642 49958
* 49959 49959
+ 49960 642
+ 30467 49961
* 49962 49962
+ 49963 30467
= 29911 49964
imp 18332 656
imp 49966 89
imp 49967 89
imp 7158 49968
imp 49969 89
imp 49970 89
imp 49965 49971
imp 49972 89
imp 49973 89
imp 49955 49974
imp 49975 89
imp 49976 89
all 49977
imp 49978 89
imp 49979 89
all 49980
imp 49981 89
imp 49982 89
all 49983
imp 49984 89
imp 49985 89
all 49986
imp 49987 89
imp 49988 89
all 49989
imp 49990 89
imp 49991 89
all 49992
imp 49993 89
imp 49994 89
all 49995
imp 49996 89
spec 49945 281 3273
+ 370 292
* 49999 49999
+ 50000 370
+ 369 50001
* 50002 50002
+ 50003 369
+ 50004 572
* 50005 50005
+ 50006 50004
+ 7175 50007
* 50008 50008
+ 50009 7175
= 21713 50010
+ 292 370
* 50012 50012
+ 50013 292
+ 138 50014
* 50015 50015
+ 50016 138
+ 369 645
* 50018 50018
+ 50019 369
+ 50017 50020
* 50021 50021
+ 50022 50017
+ 30442 50023
* 50024 50024
+ 50025 30442
= 29855 50026
imp 9111 656
imp 50028 89
imp 50029 89
imp 7051 50030
imp 50031 89
imp 50032 89
imp 50027 50033
imp 50034 89
imp 50035 89
imp 50011 50036
imp 50037 89
imp 50038 89
all 50039
imp 50040 89
imp 50041 89
all 50042
imp 50043 89
imp 50044 89
all 50045
imp 50046 89
imp 50047 89
all 50048
imp 50049 89
imp 50050 89
all 50051
imp 50052 89
imp 50053 89
all 50054
imp 50055 89
spec 49995 282 3273
+ 2071 572
* 50058 50058
+ 50059 2071
+ 2065 50060
* 50061 50061
+ 50062 2065
= 2083 50063
+ 138 2281
* 50065 50065
+ 50066 138
+ 370 645
* 50068 50068
+ 50069 370
+ 50067 50070
* 50071 50071
+ 50072 50067
+ 33290 50073
* 50074 50074
+ 50075 33290
= 2296 50076
imp 18165 656
imp 50078 89
imp 50079 89
imp 6945 50080
imp 50081 89
imp 50082 89
imp 50077 50083
imp 50084 89
imp 50085 89
imp 50064 50086
imp 50087 89
imp 50088 89
all 50089
imp 50090 89
imp 50091 89
all 50092
imp 50093 89
imp 50094 89
all 50095
imp 50096 89
imp 50097 89
all 50098
imp 50099 89
imp 50100 89
all 50101
imp 50102 89
spec 50054 292 3273
+ 280 251
* 50105 50105
+ 50106 280
+ 279 50107
* 50108 50108
+ 50109 279
+ 1817 50110
* 50111 50111
+ 50112 1817
= 2176 50113
+ 580 34231
* 50115 50115
+ 50116 580
+ 34239 50117
* 50118 50118
+ 50119 34239
+ 550 14736
* 50121 50121
+ 50122 550
+ 50120 50123
* 50124 50124
+ 50125 50120
+ 50126 17471
* 50127 50127
+ 50128 50126
+ 271 645
* 50130 50130
+ 50131 271
+ 17465 50132
* 50133 50133
+ 50134 17465
+ 37692 50135
* 50136 50136
+ 50137 37692
= 50129 50138
imp 18064 656
imp 50140 89
imp 50141 89
imp 2929 50142
imp 50143 89
imp 50144 89
imp 50139 50145
imp 50146 89
imp 50147 89
imp 50114 50148
imp 50149 89
imp 50150 89
all 50151
imp 50152 89
imp 50153 89
all 50154
imp 50155 89
imp 50156 89
all 50157
imp 50158 89
imp 50159 89
all 50160
imp 50161 89
spec 50101 138 3273
* 4392 4392
+ 50164 282
+ 281 50165
* 50166 50166
+ 50167 281
+ 382 50168
* 50169 50169
+ 50170 382
+ 2785 50171
* 50172 50172
+ 50173 2785
= 2791 50174
+ 479 33261
* 50176 50176
+ 50177 479
+ 33269 50178
* 50179 50179
+ 50180 33269
+ 271 123
* 50182 50182
+ 50183 271
+ 551 50184
* 50185 50185
+ 50186 551
+ 50181 50187
* 50188 50188
+ 50189 50181
+ 50190 17515
* 50191 50191
+ 50192 50190
+ 17 282
* 50194 50194
+ 50195 17
+ 272 50196
* 50197 50197
+ 50198 272
+ 10124 50199
* 50200 50200
+ 50201 10124
+ 37662 50202
* 50203 50203
+ 50204 37662
= 50193 50205
imp 17984 656
imp 50207 89
imp 50208 89
imp 17975 50209
imp 50210 89
imp 50211 89
imp 50206 50212
imp 50213 89
imp 50214 89
imp 50175 50215
imp 50216 89
imp 50217 89
all 50218
imp 50219 89
imp 50220 89
all 50221
imp 50222 89
imp 50223 89
all 50224
imp 50225 89
spec 50160 123 3273
= 21513 21513
+ 369 33115
* 50229 50229
+ 50230 369
+ 33123 50231
* 50232 50232
+ 50233 33123
+ 272 17
* 50235 50235
+ 50236 272
+ 580 50237
* 50238 50238
+ 50239 580
+ 50234 50240
* 50241 50241
+ 50242 50234
+ 50243 37632
* 50244 50244
+ 50245 50243
= 50246 37635
imp 26996 656
imp 50248 89
imp 50249 89
imp 17895 50250
imp 50251 89
imp 50252 89
imp 50247 50253
imp 50254 89
imp 50255 89
imp 50228 50256
imp 50257 89
imp 50258 89
all 50259
imp 50260 89
imp 50261 89
all 50262
imp 50263 89
spec 50224 17 3273
= 21463 21463
+ 370 26888
* 50267 50267
+ 50268 370
+ 26885 50269
* 50270 50270
+ 50271 26885
+ 479 38076
* 50273 50273
+ 50274 479
+ 50272 50275
* 50276 50276
+ 50277 50272
+ 50278 1998
* 50279 50279
+ 50280 50278
+ 50272 1980
* 50282 50282
+ 50283 50272
+ 50284 1998
* 50285 50285
+ 50286 50284
= 50281 50287
imp 26980 656
imp 50289 89
imp 50290 89
imp 17887 50291
imp 50292 89
imp 50293 89
imp 50288 50294
imp 50295 89
imp 50296 89
imp 50266 50297
imp 50298 89
imp 50299 89
all 50300
imp 50301 89
spec 50262 5 3273
= 578 578
= 654 654
imp 50305 662
imp 50306 89
imp 50307 89
imp 50304 50308
imp 50309 89
spec 50300 1 3273
refl 578
law 50312
mp 50304 3273 50313
refl 654
law 50315
mp 50305 3273 50316
mp 518 26631 3273
intro 50318
mp 658 26647 50319
intro 50320
mp 661 50317 50321
intro 50322
mp 50307 50314 50323
intro 50324
mp 50310 50311 50325
intro 50326
mp 50302 50303 50327
intro 50328
mp 50264 50265 50329
intro 50330
mp 50226 50227 50331
intro 50332
mp 50162 50163 50333
intro 50334
mp 50103 50104 50335
intro 50336
mp 50056 50057 50337
intro 50338
mp 49997 49998 50339
intro 50340
mp 49947 49948 50341
intro 50342
mp 49903 49904 50343
intro 50344
mp 49829 49830 50345
intro 50346
mp 49765 49766 50347
intro 50348
mp 49700 49701 50349
intro 50350
mp 49626 49627 50351
intro 50352
intro 50353
intro 50354
intro 50355
gen 50356
gen 50357
gen 50358
gen 50359
gen 50360
gen 50361
gen 50362
gen 50363
gen 50364
gen 50365
gen 50366
gen 50367
gen 50368
gen 50369
mp 726 49552 50370
intro 50371
+ 370 410
* 50373 50373
+ 50374 370
+ 50375 416
* 50376 50376
+ 50377 50375
+ 28713 138
* 50379 50379
+ 50380 28713
+ 370 50381
* 50382 50382
+ 50383 370
+ 50384 435
* 50385 50385
+ 50386 50384
+ 50378 50387
* 50388 50388
+ 50389 50378
= 36248 50390
imp 19936 443
imp 50392 89
imp 50393 89
imp 50391 50394
imp 50395 89
imp 50396 89
all 50397
imp 50398 89
imp 50399 89
all 50400
imp 50401 89
imp 50402 89
all 50403
imp 50404 89
imp 50405 89
all 50406
imp 50407 89
imp 50408 89
all 50409
imp 50410 89
imp 50411 89
all 50412
imp 50413 89
spec 467 282 3273
* 4577 4577
+ 50416 272
+ 271 50417
* 50418 50418
+ 50419 271
+ 50420 416
* 50421 50421
+ 50422 50420
+ 28701 138
* 50424 50424
+ 50425 28701
+ 271 50426
* 50427 50427
+ 50428 271
+ 50429 435
* 50430 50430
+ 50431 50429
+ 50423 50432
* 50433 50433
+ 50434 50423
= 36183 50435
imp 28631 443
imp 50437 89
imp 50438 89
imp 50436 50439
imp 50440 89
imp 50441 89
all 50442
imp 50443 89
imp 50444 89
all 50445
imp 50446 89
imp 50447 89
all 50448
imp 50449 89
imp 50450 89
all 50451
imp 50452 89
imp 50453 89
all 50454
imp 50455 89
spec 50412 292 3273
+ 382 416
* 50458 50458
+ 50459 382
+ 2127 280
* 50461 50461
+ 50462 2127
+ 272 50463
* 50464 50464
+ 50465 272
+ 28688 432
* 50467 50467
+ 50468 28688
+ 50466 50469
* 50470 50470
+ 50471 50466
+ 50460 50472
* 50473 50473
+ 50474 50460
= 36113 50475
imp 28615 443
imp 50477 89
imp 50478 89
imp 50476 50479
imp 50480 89
imp 50481 89
all 50482
imp 50483 89
imp 50484 89
all 50485
imp 50486 89
imp 50487 89
all 50488
imp 50489 89
imp 50490 89
all 50491
imp 50492 89
spec 50454 138 3273
+ 282 239
* 50495 50495
+ 50496 282
+ 2077 50497
* 50498 50498
+ 50499 2077
+ 28679 281
* 50501 50501
+ 50502 28679
+ 273 50503
* 50504 50504
+ 50505 273
+ 28667 432
* 50507 50507
+ 50508 28667
+ 50506 50509
* 50510 50510
+ 50511 50506
+ 50500 50512
* 50513 50513
+ 50514 50500
= 36050 50515
imp 28600 443
imp 50517 89
imp 50518 89
imp 50516 50519
imp 50520 89
imp 50521 89
all 50522
imp 50523 89
imp 50524 89
all 50525
imp 50526 89
imp 50527 89
all 50528
imp 50529 89
spec 50491 123 3273
* 3320 3320
+ 50532 138
+ 292 50533
* 50534 50534
+ 50535 292
+ 288 50536
* 50537 50537
+ 50538 288
+ 421 432
* 50540 50540
+ 50541 421
+ 19712 50542
* 50543 50543
+ 50544 19712
+ 50539 50545
* 50546 50546
+ 50547 50539
= 35991 50548
imp 28752 89
imp 28584 50550
imp 50551 89
imp 50552 89
imp 50549 50553
imp 50554 89
imp 50555 89
all 50556
imp 50557 89
imp 50558 89
all 50559
imp 50560 89
spec 50528 17 3273
+ 28667 292
* 50563 50563
+ 50564 28667
+ 281 50565
* 50566 50566
+ 50567 281
+ 28665 35622
* 50569 50569
+ 50570 28665
+ 50568 50571
* 50572 50572
+ 50573 50568
+ 575 50574
* 50575 50575
+ 50576 575
= 35934 50577
imp 28738 89
imp 2649 50579
imp 50580 89
imp 50581 89
imp 50578 50582
imp 50583 89
imp 50584 89
all 50585
imp 50586 89
spec 50559 5 3273
= 441 441
imp 50589 446
imp 50590 89
spec 50585 1 3273
refl 441
law 50593
mp 50589 3273 50594
mp 368 28880 3273
intro 50596
mp 445 50595 50597
intro 50598
mp 50591 50592 50599
intro 50600
mp 50587 50588 50601
intro 50602
mp 50561 50562 50603
intro 50604
mp 50530 50531 50605
intro 50606
mp 50493 50494 50607
intro 50608
mp 50456 50457 50609
intro 50610
mp 50414 50415 50611
intro 50612
intro 50613
intro 50614
gen 50615
gen 50616
gen 50617
gen 50618
gen 50619
gen 50620
gen 50621
mp 478 50372 50622
intro 50623
= 276 235
imp 50625 89
imp 303 50626
= 279 295
= 2071 9450
= 2068 1
imp 50630 89
imp 9149 50631
imp 50632 89
imp 50629 50633
= 376 253
= 373 1
imp 50636 89
imp 1835 50637
imp 50638 89
imp 50635 50639
all 50640
spec 9473 276 9474
spec 50641 292 50642
spec 50634 235 50643
= 288 298
imp 50645 89
imp 50628 50646
= 2080 39719
= 2071 413
= 2077 1
imp 50650 89
imp 50649 50651
imp 50652 89
imp 50648 50653
= 385 253
= 376 5
= 382 1
imp 50657 89
imp 50656 50658
imp 50659 89
imp 50655 50660
all 50661
+ 1814 17
* 50663 50663
+ 50664 1814
= 50665 253
= 1814 5
imp 50667 263
imp 50668 89
imp 50666 50669
all 50670
all 50671
spec 269 279 3273
spec 50672 288 50673
spec 50662 295 50674
spec 50654 298 50675
mp 302 50676 3273
mp 50628 3273 3273
intro 50678
intro 50679
mp 50647 50677 50680
intro 50681
dne 50682
mp 50628 50644 50683
mp 50627 50684 9312
intro 50685
dne 50686
mp 303 3273 50687
imp 304 9151
= 2068 9345
imp 303 9540
imp 50691 89
imp 50690 50692
= 373 253
imp 50694 21922
all 50695
spec 9374 273 9375
spec 50696 138 50697
spec 50693 123 50698
mp 50625 3273 3273
intro 50700
intro 50701
mp 50627 50684 50702
intro 50703
dne 50704
mp 50625 50699 50705
mp 50689 50706 9328
intro 50707
dne 50708
mp 304 3273 50709
mp 50689 50706 9256
intro 50711
dne 50712
mp 305 3273 50713
= 285 253
imp 50715 89
imp 306 50716
= 2077 9537
= 2074 1
imp 50719 89
imp 305 50720
imp 50721 89
imp 50718 50722
= 382 253
= 379 1
imp 50725 89
imp 9545 50726
imp 50727 89
imp 50724 50728
all 50729
spec 9561 285 9562
spec 50730 17 50731
spec 50723 253 50732
mp 50645 3273 3273
intro 50734
intro 50735
mp 50647 50677 50736
intro 50737
dne 50738
mp 50645 50733 50739
mp 50717 50740 9264
intro 50741
dne 50742
mp 306 3273 50743
= 2074 7023
imp 50745 31904
= 379 253
imp 50747 21734
all 50748
= 50237 253
imp 50750 31931
all 50751
all 50752
spec 269 281 3273
spec 50753 282 50754
spec 50749 5 50755
spec 50746 1 50756
mp 50715 3273 3273
intro 50758
intro 50759
mp 50717 50740 50760
intro 50761
dne 50762
mp 50715 50757 50763
mp 310 50764 31879
intro 50765
dne 50766
mp 307 3273 50767
mp 310 50764 31871
intro 50769
dne 50770
mp 308 50768 50771
intro 50772
mp 311 50744 50773
intro 50774
mp 314 50714 50775
intro 50776
mp 317 50710 50777
intro 50778
mp 320 50688 50779
intro 50780
intro 50781
gen 50782
gen 50783
gen 50784
gen 50785
gen 50786
gen 50787
gen 50788
gen 50789
gen 50790
gen 50791
gen 50792
gen 50793
mp 336 50624 50794
intro 50795
mp 261 3273 3273
= 249 124
= 3421 13
imp 50799 261
all 35177
spec 46 17 3273
spec 50801 1 50802
spec 50800 123 50803
= 13 3320
subst 35166 123 5 3273 35168
subst 6341 5 123 50806 6343
refl 124
law 50808
subst 50805 123 5 50807 50809
subst 4978 8 124 50810 3273
mp 50798 50804 50811
mp 262 50797 50812
intro 50813
intro 50814
+ 250 5
= 251 50816
spec 37529 250 37530
= 235 1
+ 47872 17
+ 234 17
= 50820 50821
= 1 18
subst 4902 249 8 3273 4904
refl 8
law 50825
subst 50823 8 249 50824 50826
refl 50816
law 50828
subst 50822 249 8 50827 50829
subst 50819 253 50816 50830 3273
mp 50817 50818 50831
mp 261 50815 50832
intro 50833
= 235 7023
= 227 25
imp 50835 50836
= 410 253
= 408 8
imp 50838 50839
all 50840
= 50165 253
= 4392 8
imp 50842 50843
all 50844
all 50845
spec 259 123 3273
spec 50846 17 50847
spec 50841 5 50848
spec 50837 1 50849
mp 254 50850 3273
mp 255 50834 50851
intro 50852
gen 50853
gen 50854
gen 50855
gen 50856
mp 270 50796 50857
intro 50858
= 4804 18
imp 50860 89
all 50861
imp 50862 89
imp 50863 89
= 253 251
s 239
+ 50866 1
= 50867 235
imp 50868 89
all 50869
imp 50870 89
s 251
+ 50872 1
= 50873 5
imp 50874 89
all 50875
imp 50876 89
= 239 1
imp 50878 89
imp 50877 50879
spec 200 253 3273
spec 50880 251 50881
+ 3712 1
= 50883 227
imp 50884 89
all 50885
imp 50886 89
s 249
+ 50888 1
= 50889 1221
imp 50890 89
all 50891
imp 50892 89
* 1221 1221
+ 50894 292
= 50873 50895
imp 50896 89
all 50897
imp 50898 89
imp 50893 50899
= 29737 18
imp 50901 89
all 50902
imp 50903 89
* 29735 29735
+ 50905 292
s 50906
+ 50907 1
= 50908 239
imp 50909 89
all 50910
imp 50911 89
imp 50904 50912
all 50913
all 50914
spec 247 5 3273
spec 50915 1 50916
spec 245 123 50917
spec 50900 17 50918
= 8 249
imp 50920 89
= 19 227
imp 50922 89
all 50923
imp 50924 89
+ 249 1
= 50926 5
imp 50927 89
all 50928
imp 50929 89
= 18 1
imp 50931 89
= 50889 5
imp 50933 89
all 50934
imp 50935 89
imp 50932 50936
imp 50930 50937
spec 221 8 3273
spec 50938 249 50939
imp 4874 89
= 8 408
imp 50942 89
all 50943
imp 50944 89
imp 50941 50945
spec 217 249 3273
spec 50946 8 50947
mp 50864 50948 3273
mp 50925 50940 50949
subst 50823 8 249 3273 50826
mp 255 3273 50951
intro 50952
mp 50921 50950 50953
mp 50887 50919 50954
mp 50871 50882 50955
= 1 235
refl 251
law 50958
subst 50957 251 253 3273 50959
mp 50865 50956 50960
mp 89 3273 50961
intro 50962
s 410
+ 50964 1
= 50965 5
imp 50966 89
all 50967
imp 50968 89
imp 50819 89
imp 50969 50970
spec 200 251 3273
spec 50971 253 50972
s 408
+ 50974 1
= 50975 146
imp 50976 89
all 50977
imp 50978 89
* 146 146
+ 50980 123
= 50965 50981
imp 50982 89
all 50983
imp 50984 89
imp 50979 50985
s 564
+ 50987 1
= 50988 18
imp 50989 89
all 50990
imp 50991 89
s 566
+ 50993 1
= 50994 239
imp 50995 89
all 50996
imp 50997 89
imp 50992 50998
all 50999
s 44635
+ 51001 1
= 51002 18
imp 51003 89
all 51004
imp 51005 89
* 44635 44635
+ 51007 281
s 51008
+ 51009 1
= 51010 239
imp 51011 89
all 51012
imp 51013 89
imp 51006 51014
all 51015
all 51016
spec 247 123 3273
spec 51017 17 51018
spec 51000 5 51019
spec 50986 1 51020
imp 255 89
imp 4978 89
= 50975 5
imp 51024 89
all 51025
imp 51026 89
imp 51023 51027
imp 4874 51028
spec 221 249 3273
spec 51029 8 51030
mp 50863 51031 3273
mp 51022 51032 3273
mp 233 51021 51033
mp 243 50973 51034
mp 254 51035 3273
mp 89 3273 51036
intro 51037
mp 50864 50963 51038
intro 51039
dne 51040
intro 51041
dne 51042
intro 51043
gen 51044
gen 51045
gen 51046
gen 51047
mp 260 50859 51048
intro 51049
+ 234 227
s 51051
+ 51052 1
= 51053 239
imp 51054 89
all 51055
imp 51056 89
= 237 51052
imp 51058 89
all 51059
imp 51060 89
+ 409 408
s 51062
= 50965 51063
imp 51064 89
all 51065
imp 51066 89
+ 51063 1
= 51068 5
imp 51069 89
all 51070
imp 51071 89
imp 51072 50969
imp 51067 51073
= 50994 17
imp 51075 89
all 51076
imp 51077 89
= 50994 5
imp 51079 89
all 51080
imp 51081 89
imp 119 51082
imp 51078 51083
all 51084
+ 250 249
s 51086
spec 136 50872 3273
spec 51085 51087 51088
spec 51074 253 51089
+ 235 1
= 51091 51051
imp 51092 89
all 51093
imp 51094 89
+ 410 1
= 51096 5
imp 51097 89
all 51098
imp 51099 89
= 50965 6
imp 51101 89
all 51102
imp 51103 89
imp 51100 51104
spec 186 251 3273
spec 51105 51086 51106
= 139 227
imp 51108 89
all 51109
imp 51110 89
+ 234 1
= 51112 234
imp 51113 89
all 51114
imp 51115 89
+ 409 1
= 51117 409
imp 51118 89
all 51119
imp 51120 89
+ 409 5
= 51096 51122
imp 51123 89
all 51124
imp 51125 89
imp 4919 51126
imp 51121 51127
+ 565 1
= 51129 565
imp 51130 89
all 51131
imp 51132 89
+ 565 17
+ 51134 1
+ 565 5
= 51135 51136
imp 51137 89
all 51138
imp 51139 89
imp 119 51140
imp 51133 51141
all 51142
+ 284 1
= 51144 123
imp 51145 89
all 51146
imp 51147 89
+ 284 17
+ 51149 1
= 51150 146
imp 51151 89
all 51152
imp 51153 89
imp 119 51154
imp 51148 51155
all 51156
all 51157
spec 155 250 3273
spec 51158 250 51159
spec 51143 123 51160
spec 51128 249 51161
spec 97 250 3273
mp 51116 51162 51163
= 3900 1221
imp 51165 89
all 51166
imp 51167 89
spec 108 123 3273
spec 51168 17 51169
mp 51111 51164 51170
mp 51095 51107 51171
mp 51061 51090 51172
* 228 228
+ 51174 1
= 51175 239
imp 51176 89
all 51177
imp 51178 89
= 51053 51174
imp 51180 89
all 51181
imp 51182 89
* 50974 50974
= 51068 51184
imp 51185 89
all 51186
imp 51187 89
+ 51184 1
= 51189 5
imp 51190 89
all 51191
imp 51192 89
imp 51193 51072
imp 51188 51194
+ 565 564
s 51196
+ 51197 1
= 51198 17
imp 51199 89
all 51200
imp 51201 89
= 51198 5
imp 51203 89
all 51204
imp 51205 89
imp 119 51206
imp 51202 51207
all 51208
* 50888 50888
spec 136 51087 3273
spec 51209 51210 51211
spec 51195 253 51212
+ 51087 249
= 51214 51210
spec 51181 249 3273
+ 51052 227
= 51217 1
+ 123 45381
+ 123 51219
+ 3660 51220
+ 3660 51221
+ 46631 51222
+ 17 51223
+ 17 51224
+ 51 51225
= 1 51174
= 51174 1
+ 51 643
* 51229 51229
+ 51 1990
* 51231 51231
= 51232 1
+ 3660 51219
+ 3660 51234
+ 46631 51235
+ 17 51236
+ 51229 51237
+ 138 45401
+ 2538 51239
+ 2538 51240
+ 45381 51241
+ 123 51242
+ 51231 51243
= 51244 1
+ 643 51237
+ 51 51246
+ 1990 51243
+ 51 51248
= 51249 337
= 51248 1
+ 123 51237
+ 17 51252
+ 138 51243
+ 123 51254
= 51255 124
= 51254 1
+ 123 51236
+ 17 51258
+ 138 51242
+ 123 51260
= 51261 124
= 51260 1
+ 123 51235
+ 46631 51264
+ 138 51241
+ 45381 51266
+ 45381 1
= 51267 51268
= 51266 1
+ 123 51234
+ 3660 51271
+ 138 51240
+ 2538 51273
= 51274 45451
+ 138 45451
+ 2538 139
= 51276 51277
spec 45189 3660 45190
spec 51278 51219 51279
refl 51272
law 51281
subst 51275 51271 51221 51280 51282
spec 51278 51234 51279
subst 51270 51272 51222 51283 51284
refl 51265
law 51286
subst 51269 51264 51222 51285 51287
+ 138 51268
+ 45381 139
= 51289 51290
spec 45189 46631 45190
spec 51291 51235 51292
subst 51263 51265 51223 51288 51293
refl 51259
law 51295
subst 51262 51258 51223 51294 51296
+ 138 124
+ 123 139
= 51298 51299
spec 45189 17 45190
spec 51300 51236 51301
subst 51257 51259 51224 51297 51302
refl 51253
law 51304
subst 51256 51252 51224 51303 51305
= 4826 51299
spec 45463 123 45464
spec 51307 51237 51308
subst 51251 51253 51225 51306 51309
refl 51247
law 51311
subst 51250 51246 51225 51310 51312
+ 51231 1
+ 51 4826
= 51314 51315
spec 3471 643 3472
spec 51316 51237 51317
subst 51245 51247 51226 51313 51318
* 51 51229
* 643 51229
+ 51320 51321
* 51 51231
* 1990 51231
+ 51323 51324
= 51325 1
+ 51229 51321
+ 51231 51324
= 51328 51314
= 51324 1
+ 46631 3660
+ 17 51331
+ 51332 51234
+ 45381 2538
+ 123 51334
+ 51335 51240
= 51336 1
+ 51331 51234
+ 17 51338
+ 51334 51240
+ 123 51340
= 51341 124
+ 51334 1
+ 45381 45451
= 51343 51344
+ 45401 5
+ 51346 1
+ 45401 8
= 51347 51348
all 51349
spec 23 46631 3273
spec 51350 3660 51351
spec 51345 51234 51352
refl 51339
law 51354
subst 51342 51338 51236 51353 51355
+ 51335 1
+ 123 51343
= 51357 51358
spec 45463 51331 45464
spec 51359 51234 51360
subst 51337 51339 51237 51356 51361
* 17 51229
* 123 51229
+ 51363 51364
* 123 51231
* 138 51231
+ 51366 51367
= 51368 1
+ 51332 51364
+ 51335 51367
= 51371 51357
= 51367 1
+ 3660 45381
+ 123 51374
spec 51278 45381 51279
* 123 643
+ 3486 51377
* 138 1990
+ 3488 51379
= 51380 1
+ 123 51377
+ 138 51379
= 51383 139
= 51379 1
+ 1102 45381
+ 2033 45401
+ 1 45401
= 51387 51388
refl 51386
law 51390
subst 51389 1102 3660 45750 51391
* 138 124
+ 2033 428
= 51393 51394
spec 3509 17 3510
spec 51395 123 51396
subst 51385 51386 51374 51392 51397
refl 51382
law 51399
subst 51384 51377 51374 51398 51400
+ 1 51379
= 51380 51402
refl 51378
law 51404
subst 51403 3486 123 3498 51405
subst 51381 51382 51375 51401 51406
spec 3505 643 3511
subst 51373 51378 51375 51407 51408
subst 51373 51375 51234 51376 51409
refl 51370
law 51411
subst 51372 51364 51234 51410 51412
+ 1 51367
= 51368 51414
= 51366 1
* 17 643
+ 29087 51417
* 123 1990
+ 3486 51419
= 51420 1
+ 17 51417
+ 123 51419
= 51423 124
* 123 124
+ 45381 993
= 51425 51426
spec 5696 17 5697
spec 51427 123 51428
refl 51422
law 51430
subst 51424 51417 51331 51429 51431
+ 1 51419
= 51420 51433
refl 51418
law 51435
subst 51434 29087 17 45581 51436
subst 51421 51422 51332 51432 51437
spec 45585 643 45586
subst 51416 51418 51332 51438 51439
refl 51365
law 51441
subst 51415 51363 51332 51440 51442
subst 51369 51370 51333 51413 51443
spec 3956 51229 3962
subst 51330 51365 51333 51444 51445
subst 51330 51333 51237 51362 51446
refl 51327
law 51448
subst 51329 51321 51237 51447 51449
+ 1 51324
= 51325 51451
= 51323 1
* 51 643
+ 3521 51454
* 51 1990
+ 3521 51456
= 51457 1
+ 51 51454
+ 51 51456
= 51460 337
= 51456 1
+ 5396 35380
+ 35380 41156
= 51464 1
+ 17 35380
+ 123 41156
= 51467 124
refl 51466
law 51469
subst 51468 35380 123 44351 51470
+ 1 41156
= 51464 51472
spec 56 17 3273
refl 51463
law 51475
subst 51473 5396 17 51474 51476
subst 51465 51466 643 51471 51477
* 51 124
+ 35380 55
= 51479 51480
spec 3543 17 3544
spec 51481 123 51482
subst 51462 51463 643 51478 51483
refl 51459
law 51485
subst 51461 51454 643 51484 51486
+ 1 51456
= 51457 51488
refl 51455
law 51490
subst 51489 3521 51 3534 51491
subst 51458 51459 51229 51487 51492
spec 3539 643 3545
subst 51453 51455 51229 51493 51494
refl 51322
law 51496
subst 51452 51320 51229 51495 51497
subst 51326 51327 51238 51450 51498
* 51231 1
+ 55 3954
= 51500 51501
spec 3558 643 3559
spec 51502 51229 51503
subst 51233 51322 51238 51499 51504
subst 51233 51238 51226 51319 51505
* 51229 50888
* 51231 228
= 51508 51500
= 228 1
+ 643 51
+ 1990 51
= 51512 1
+ 17 3353
+ 123 337
+ 51 124
= 51515 51516
spec 45442 51 45443
spec 51517 123 51518
+ 17 3367
+ 123 3369
= 51521 124
refl 51520
law 51523
subst 51522 3367 3353 3375 51524
spec 51307 51 51308
subst 51513 51520 51514 51525 51526
subst 51513 51514 51229 51519 51527
s 643
= 1 51512
+ 643 0
s 51531
+ 1990 0
s 51533
= 51534 204
add0 643
law 51536
refl 51532
law 51538
subst 51535 51531 643 51537 51539
addS 643 0
law 51541
subst 51513 51532 51529 51540 51542
refl 51511
law 51544
subst 51530 51511 51529 51543 51545
= 228 204
refl 50888
law 51548
subst 51547 249 643 3966 51549
subst 51510 51529 51511 51546 51550
subst 51510 51511 51229 51528 51551
refl 51507
law 51553
subst 51509 50888 51229 51552 51554
* 1 228
= 51174 51556
refl 51210
law 51558
subst 51557 50888 51229 51552 51559
subst 51228 51507 51230 51555 51560
subst 51228 51230 51226 51506 51561
subst 51227 51210 51226 51562 51559
+ 51 51237
+ 51564 643
+ 51 51243
+ 51566 1990
= 51567 1
+ 51237 643
+ 51 51569
+ 51243 1990
+ 51 51571
= 51572 337
= 51571 1
+ 51236 643
+ 17 51575
+ 51242 1990
+ 123 51577
= 51578 124
= 51577 1
+ 17 51222
+ 46631 51581
+ 45381 124
+ 123 51268
= 51583 51584
+ 45401 1
+ 5 51586
= 51348 51587
all 51588
spec 34 46631 3273
spec 51589 17 51590
spec 51585 51222 51591
+ 51235 643
+ 46631 51593
+ 51241 1990
+ 45381 51595
= 51596 51268
= 51595 1
+ 17 51221
+ 3660 51599
+ 2538 124
= 51601 45460
spec 45952 17 45953
spec 51602 51221 51603
+ 51234 643
+ 3660 51605
+ 51240 1990
+ 2538 51607
= 51608 45451
= 51607 1
+ 17 51220
+ 3660 51611
spec 51602 51220 51603
+ 51219 643
+ 3660 51614
+ 51239 1990
+ 2538 51616
= 51617 45451
= 51616 1
+ 17 51219
+ 123 51620
spec 51300 51219 51301
+ 45381 643
+ 123 51623
+ 45401 1990
+ 138 51625
= 51626 139
= 51625 1
+ 45381 123
+ 17 51629
+ 45401 138
+ 123 51631
= 51632 124
= 51586 51388
spec 15 45381 3273
spec 51634 123 51635
refl 51630
law 51637
subst 51633 51629 51219 51636 51638
+ 45401 124
+ 123 51586
= 51640 51641
+ 45475 8
+ 45475 1
+ 5 51644
= 51643 51645
all 51646
spec 34 45381 3273
spec 51647 17 51648
spec 51642 123 51649
subst 51628 51630 51620 51639 51650
refl 51624
law 51652
subst 51627 51623 51620 51651 51653
+ 51239 1
+ 138 51586
= 51655 51656
= 4843 45186
all 51658
spec 23 123 3273
spec 51659 45381 51660
spec 51657 643 51661
subst 51619 51624 51621 51654 51662
subst 51619 51621 51611 51622 51663
refl 51615
law 51665
subst 51618 51614 51611 51664 51666
+ 51240 1
+ 2538 51655
= 51668 51669
+ 5236 5
+ 51671 1
= 51672 45949
all 51673
spec 23 3660 3273
spec 51674 51219 51675
spec 51670 643 51676
subst 51610 51615 51612 51667 51677
subst 51610 51612 51599 51613 51678
refl 51606
law 51680
subst 51609 51605 51599 51679 51681
+ 51241 1
+ 2538 51668
= 51683 51684
spec 51674 51234 51675
spec 51685 643 51686
subst 51598 51606 51600 51682 51687
subst 51598 51600 51581 51604 51688
refl 51594
law 51690
subst 51597 51593 51581 51689 51691
+ 51242 1
+ 45381 51683
= 51693 51694
spec 51350 51235 51351
spec 51695 643 51696
subst 51580 51594 51582 51692 51697
subst 51580 51582 51224 51592 51698
refl 51576
law 51700
subst 51579 51575 51224 51699 51701
+ 51243 1
+ 123 51693
= 51703 51704
spec 45463 51236 45464
spec 51705 643 51706
subst 51574 51576 51225 51702 51707
refl 51570
law 51709
subst 51573 51569 51225 51708 51710
+ 51566 1
+ 51 51703
= 51712 51713
spec 3471 51237 3472
spec 51714 643 51715
subst 51568 51570 51226 51711 51716
+ 51564 249
+ 51566 227
= 51719 51712
refl 51718
law 51721
subst 51720 249 643 3966 51722
+ 1 227
= 51217 51724
= 51052 1
+ 51237 51
+ 51243 51
= 51728 1
+ 51 51236
+ 17 51730
spec 51517 51236 51518
+ 51236 51
+ 17 51733
+ 51242 51
+ 123 51735
= 51736 124
= 51735 1
+ 51 51235
+ 46631 51739
+ 45381 337
+ 51 51268
= 51741 51742
spec 51589 51 51590
spec 51743 51235 51744
+ 51235 51
+ 46631 51746
+ 51241 51
+ 45381 51748
= 51749 51268
= 51748 1
+ 51 51234
+ 3660 51752
+ 2538 337
+ 51 45451
= 51754 51755
spec 45952 51 45953
spec 51756 51234 51757
+ 51234 51
+ 3660 51759
+ 51240 51
+ 2538 51761
= 51762 45451
= 51761 1
+ 51 51219
+ 3660 51765
spec 51756 51219 51757
+ 51219 51
+ 3660 51768
+ 51239 51
+ 2538 51770
= 51771 45451
= 51770 1
+ 51 45381
+ 123 51774
+ 138 337
+ 51 139
= 51776 51777
spec 45189 51 45190
spec 51778 45381 51779
+ 45381 51
+ 123 51781
+ 45401 51
+ 138 51783
= 51784 139
spec 51634 51 51635
refl 51782
law 51787
subst 51785 51781 51774 51786 51788
spec 51657 51 51661
subst 51773 51782 51775 51789 51790
subst 51773 51775 51765 51780 51791
refl 51769
law 51793
subst 51772 51768 51765 51792 51794
spec 51670 51 51676
subst 51764 51769 51766 51795 51796
subst 51764 51766 51752 51767 51797
refl 51760
law 51799
subst 51763 51759 51752 51798 51800
spec 51685 51 51686
subst 51751 51760 51753 51801 51802
subst 51751 51753 51739 51758 51803
refl 51747
law 51805
subst 51750 51746 51739 51804 51806
spec 51695 51 51696
subst 51738 51747 51740 51807 51808
subst 51738 51740 51730 51745 51809
refl 51734
law 51811
subst 51737 51733 51730 51810 51812
spec 51705 51 51706
subst 51729 51734 51731 51813 51814
subst 51729 51731 51564 51732 51815
s 51237
= 1 51728
+ 51237 0
s 51819
+ 51243 0
s 51821
= 51822 204
add0 51237
law 51824
refl 51820
law 51826
subst 51823 51819 51237 51825 51827
addS 51237 0
law 51829
subst 51729 51820 51817 51828 51830
refl 51727
law 51832
subst 51818 51727 51817 51831 51833
= 51052 204
= 51051 1
+ 3660 51374
+ 46631 51837
+ 51838 643
+ 2538 45401
+ 2538 51840
+ 45381 51841
+ 51842 1990
= 51843 1
+ 17 51235
+ 46631 51845
spec 51585 51235 51591
+ 51837 643
+ 46631 51848
+ 51841 1990
+ 45381 51850
= 51851 51268
= 51850 1
+ 17 51234
+ 3660 51854
spec 51602 51234 51603
+ 51374 643
+ 3660 51857
+ 51840 1990
+ 2538 51859
= 51860 45451
= 51859 1
+ 3660 51620
spec 51602 51219 51603
+ 3660 51623
+ 2538 51625
= 51866 45451
refl 51865
law 51868
subst 51867 51623 51620 51651 51869
+ 51840 1
+ 2538 51586
= 51871 51872
spec 51674 45381 51675
spec 51873 643 51874
subst 51862 51865 51863 51870 51875
subst 51862 51863 51854 51864 51876
refl 51858
law 51878
subst 51861 51857 51854 51877 51879
+ 51841 1
+ 2538 51871
= 51881 51882
spec 51674 51374 51675
spec 51883 643 51884
subst 51853 51858 51855 51880 51885
subst 51853 51855 51845 51856 51886
refl 51849
law 51888
subst 51852 51848 51845 51887 51889
+ 51842 1
+ 45381 51881
= 51891 51892
spec 51350 51837 51351
spec 51893 643 51894
subst 51844 51849 51846 51890 51895
subst 51844 51846 51237 51847 51896
+ 51838 249
+ 51842 227
= 51899 51891
refl 51898
law 51901
subst 51900 249 643 3966 51902
= 51051 51724
= 234 1
= 1991 1
+ 51331 51374
spec 51345 51374 51352
+ 51417 51377
+ 51419 51379
= 51910 1
+ 51331 51377
+ 51334 51379
= 51913 51343
refl 51912
law 51915
subst 51914 51377 51374 51398 51916
= 51910 51402
refl 51909
law 51919
subst 51918 51417 51331 51429 51920
subst 51911 51912 51907 51917 51921
spec 3956 643 3962
subst 51906 51909 51907 51922 51923
subst 51906 51907 51838 51908 51924
* 643 249
* 1990 227
= 51927 3954
refl 51926
law 51929
subst 51928 249 643 3966 51930
* 1 227
= 234 51932
refl 250
law 51934
subst 51933 249 643 3966 51935
subst 51905 51926 644 51931 51936
subst 51905 644 51838 51925 51937
refl 51086
law 51939
subst 51904 250 51838 51938 51940
subst 51836 51898 51839 51903 51941
subst 51836 51839 51237 51897 51942
refl 51087
law 51944
subst 51835 51086 51237 51943 51945
subst 51726 51817 51727 51834 51946
subst 51726 51727 51564 51816 51947
refl 51214
law 51949
subst 51725 51087 51564 51948 51950
subst 51218 51718 51565 51723 51951
subst 51218 51565 51226 51717 51952
subst 51218 51226 51210 51563 51953
mp 51215 51216 51954
intro 51955
mp 51183 51213 51956
+ 238 1
= 51958 239
imp 51959 89
all 51960
imp 51961 89
= 51175 238
imp 51963 89
all 51964
imp 51965 89
= 51189 250
imp 51967 89
all 51968
imp 51969 89
+ 250 1
= 51971 5
imp 51972 89
all 51973
imp 51974 89
imp 51975 51193
imp 51970 51976
* 50987 50987
+ 51978 1
= 51979 17
imp 51980 89
all 51981
imp 51982 89
= 51979 5
imp 51984 89
all 51985
imp 51986 89
imp 119 51987
imp 51983 51988
all 51989
spec 136 51210 3273
spec 51990 252 51991
spec 51977 253 51992
= 50975 249
imp 51994 89
all 51995
imp 51996 89
= 51189 3117
imp 51998 89
all 51999
imp 52000 89
imp 51027 52001
imp 51997 52002
= 50988 227
imp 52004 89
all 52005
imp 52006 89
* 50987 17
+ 52008 1
* 227 5
= 52009 52010
imp 52011 89
all 52012
imp 52013 89
imp 119 52014
imp 52007 52015
all 52016
s 283
+ 52018 1
= 52019 123
imp 52020 89
all 52021
imp 52022 89
* 52018 17
+ 52024 1
= 52025 159
imp 52026 89
all 52027
imp 52028 89
imp 119 52029
imp 52023 52030
all 52031
all 52032
spec 168 50888 3273
spec 52033 8 52034
spec 52017 50888 52035
spec 52003 8 52036
mp 233 52037 3273
mp 233 52038 3273
mp 51966 51993 52039
= 51971 50816
imp 52041 89
all 52042
imp 52043 89
spec 108 252 3273
spec 52044 5 52045
mp 51962 52040 52046
mp 51179 51957 52047
mp 51057 51173 52048
intro 52049
gen 52050
gen 52051
gen 52052
gen 52053
mp 248 51050 52054
intro 52055
spec 42854 1 42855
spec 12195 5 52057
spec 43179 1 43180
mp 119 52059 3273
mp 198 52060 3273
mp 197 52058 52061
mp 215 52062 3273
mp 42844 42845 52063
intro 52064
dne 52065
intro 52066
intro 52067
gen 52068
gen 52069
mp 226 52056 52070
intro 52071
spec 2349 1 3273
+ 923 5
= 52074 1
= 1 144
refl 146
law 52077
subst 52076 146 17 3273 52078
subst 4814 17 146 52079 4816
= 52074 139
+ 51 3421
+ 123 204
+ 138 6
= 1 52084
= 52084 1
+ 138 3465
= 52087 1
+ 51 3320
= 52089 337
refl 51516
law 52091
subst 52090 124 3421 3453 52092
spec 51778 1 51779
subst 52088 51516 52082 52093 52094
= 52084 139
refl 52083
law 52097
subst 52096 204 337 3590 52098
subst 52086 51515 52082 52095 52099
subst 52085 52083 52082 52100 52098
+ 3353 1
+ 3464 5
= 52103 1
+ 3464 1
= 52105 51777
spec 3471 123 3472
spec 52106 1 52107
subst 52104 51516 52082 52093 52108
= 52074 13
refl 776
law 52111
subst 52110 775 3353 3615 52112
subst 52075 52102 52082 52109 52113
subst 52075 52082 52083 52101 52114
subst 52081 204 5 20353 52115
subst 52075 146 17 52080 52116
mp 12186 52073 52117
intro 52118
mp 2351 3273 52119
intro 52120
gen 52121
mp 207 29947 52122
intro 52123
dne 52124
mp 12189 3273 52125
intro 52126
= 123 124
= 1 3599
refl 3809
law 52130
subst 52129 3809 17 47508 52131
subst 52128 0 1 48621 52132
subst 21474 25 5 3273 52133
mp 37 3273 52134
intro 52135
dne 52136
mp 12189 3273 52137
intro 52138
mp 203 52127 52139
intro 52140
dne 52141
mp 12189 3273 52142
intro 52143
gen 52144
mp 118 3273 52145
intro 52146
dne 52147
intro 52148
intro 52149
gen 52150
gen 52151
mp 222 52072 52152
intro 52153
imp 197 89
= 8 179
imp 52156 89
all 52157
imp 52158 89
imp 52155 52159
all 52160
imp 217 52161
all 52162
imp 102 89
imp 52164 3164
all 52165
ind 217
mp 102 3273 5177
intro 52168
dne 52169
intro 52170
gen 52171
mp 52166 52167 52172
= 25 775
imp 52174 89
all 52175
imp 52176 89
spec 186 1 3273
spec 185 17 52178
imp 48995 1113
spec 52180 1 3273
imp 1361 37390
spec 186 17 3273
spec 52182 1 52183
mp 132 52184 3273
subst 37360 204 5 20353 52185
mp 12189 3273 52186
intro 52187
mp 1027 52181 52188
mp 1019 52179 52189
subst 48991 204 5 20353 52190
mp 52177 3273 52191
intro 52192
gen 52193
mp 207 29947 52194
intro 52195
dne 52196
mp 52159 3273 52197
intro 52198
spec 102 6 3273
subst 48932 0 1 48621 52200
mp 52159 3273 52201
intro 52202
mp 203 52199 52203
intro 52204
dne 52205
intro 52206
gen 52207
intro 52208
gen 52209
mp 52163 52173 52210
mp 218 52154 52211
intro 52212
= 204 0
imp 52214 89
= 6 204
imp 52216 89
all 52217
imp 52218 89
imp 52215 52219
imp 209 52220
all 52221
= 0 204
imp 52223 89
all 52224
imp 52225 89
imp 35149 52226
ind 209
mp 35148 3273 12157
intro 52229
dne 52230
intro 52231
mp 52227 52228 52232
= 204 204
spec 52217 1 3273
refl 204
law 52236
mp 52234 52235 52237
intro 52238
intro 52239
intro 52240
gen 52241
mp 52222 52233 52242
mp 210 52213 52243
intro 52244
mp 197 52058 3273
spec 121 1 3273
spec 120 5 52247
mp 2529 52248 6344
mp 215 52246 52249
mp 42844 42845 52250
intro 52251
intro 52252
gen 52253
gen 52254
mp 201 52245 52255
intro 52256
nz 1
law 52258
= 3217 3576
+ 1 6
= 52261 3574
= 6 0
imp 52262 52263
+ 1 179
= 52265 13
= 179 5
imp 52266 52267
all 52268
spec 46 204 3273
spec 52269 0 52270
spec 52264 5 52271
= 1 3809
refl 3576
law 52274
subst 52273 3576 5 3813 52275
subst 3796 5 3576 52276 3273
subst 3717 3714 7 3828 3743
subst 3717 7 3576 52277 52278
mp 52260 52272 52279
mp 52214 52259 52280
mp 89 3273 52281
intro 52282
gen 52283
mp 190 3273 52284
intro 52285
dne 52286
intro 52287
gen 52288
mp 193 52257 52289
intro 52290
spec 37420 1 3273
= 29768 204
= 1 146
refl 25
law 52295
subst 52294 25 5 3273 52296
subst 6341 5 25 52297 6343
= 29768 1
+ 51 42
s 25
= 1 29769
= 29769 1
+ 42 51
+ 5 123
+ 52305 51
= 52306 1
+ 1 3797
spec 3343 17 3345
+ 1 3752
+ 5 3367
= 52311 8
refl 52310
law 52313
subst 52312 3752 3797 47503 52314
+ 52305 1
= 52316 3732
spec 22 17 3397
spec 52317 51 52318
subst 52307 52310 52308 52315 52319
subst 52307 52308 52300 52309 52320
s 42
= 1 52306
+ 42 0
s 52324
+ 52305 0
s 52326
= 52327 204
add0 42
law 52329
refl 52325
law 52331
subst 52328 52324 42 52330 52332
addS 42 0
law 52334
subst 52307 52325 52322 52333 52335
refl 52304
law 52337
subst 52323 52304 52322 52336 52338
= 29769 204
spec 42600 1 42601
refl 52301
law 52342
subst 52340 25 42 52341 52343
subst 52303 52322 52304 52339 52344
subst 52303 52304 52300 52321 52345
subst 52302 52301 52300 52346 52343
+ 3353 5
= 52348 1
+ 51 146
= 52350 337
refl 3729
law 52352
subst 52351 25 42 52341 52353
= 52102 51516
spec 3471 17 3472
spec 52355 1 52356
subst 52349 3729 52300 52354 52357
= 29768 13
refl 180
law 52360
subst 52359 179 3797 47518 52361
subst 52299 3800 52300 52358 52362
subst 52299 52300 52301 52347 52363
subst 52293 25 5 52298 52364
mp 181 52292 52365
intro 52366
mp 37422 3273 52367
intro 52368
gen 52369
mp 118 3273 52370
intro 52371
dne 52372
intro 52373
gen 52374
gen 52375
mp 187 52291 52376
intro 52377
spec 141 1 3273
+ 124 5
= 52380 18
= 4832 124
= 3320 123
imp 52382 52383
= 42285 8
= 3633 5
imp 52385 52386
all 52387
spec 40 124 3273
spec 52388 17 52389
spec 52384 5 52390
+ 3320 17
= 52392 1
+ 1 52305
+ 144 5
= 1 52395
= 52395 1
+ 17 138
+ 52398 5
= 52399 1
+ 5 3421
spec 32 123 45050
+ 17 3320
= 52403 25
refl 3732
law 52405
subst 52404 124 3421 3453 52406
+ 52398 1
+ 17 139
= 52408 52409
spec 44731 123 44732
spec 52410 1 52411
subst 52400 3732 52401 52407 52412
subst 52400 52401 52394 52402 52413
= 52395 13
spec 3373 5 3374
refl 170
law 52417
subst 52415 146 52305 52416 52418
subst 52397 52316 52394 52414 52419
subst 52396 170 52394 52420 52418
+ 3421 5
+ 3423 17
= 52423 1
+ 1 146
+ 5 144
= 52426 8
refl 52425
law 52428
subst 52427 146 52305 52416 52429
spec 3437 5 3438
subst 52424 52425 52394 52430 52431
= 52392 42
refl 52380
law 52434
subst 52433 124 3421 3453 52435
subst 52393 52422 52394 52432 52436
subst 52393 52394 170 52421 52437
subst 52393 170 18 3273 52438
mp 52381 52391 52439
mp 125 52379 52440
intro 52441
mp 143 3273 52442
intro 52443
gen 52444
mp 173 3273 52445
intro 52446
dne 52447
intro 52448
gen 52449
gen 52450
gen 52451
mp 178 52378 52452
intro 52453
+ 2575 1
= 52455 157
imp 52456 89
all 52457
imp 52458 89
= 6237 2575
imp 52460 89
all 52461
imp 52462 89
+ 3930 428
+ 2575 52464
= 52465 157
spec 52461 52464 3273
+ 5226 64
+ 6048 52468
= 52469 3327
= 1 4392
refl 1221
law 52472
subst 52471 1221 138 3273 52473
subst 35710 138 1221 52474 35712
+ 5226 4393
+ 6048 52476
* 4392 1
= 52477 52478
= 1 3320
subst 52480 124 17 3273 50809
subst 4814 17 124 52481 4816
= 52477 1
+ 3930 5234
+ 3867 52484
+ 64 52485
* 1221 124
* 4392 3320
= 1 52488
= 52488 1
+ 5 292
* 52491 3421
* 50194 3423
= 52493 1
+ 64 3930
+ 3867 5234
+ 52495 52496
+ 3647 5226
+ 27304 3128
+ 52498 52499
= 52500 1
+ 3930 52496
+ 64 52502
+ 5226 52499
+ 3647 52504
= 52505 27352
+ 5226 27335
+ 27304 6321
= 52507 52508
spec 47561 3867 47562
spec 52509 5234 52510
refl 52503
law 52512
subst 52506 52502 52485 52511 52513
+ 52498 1
+ 3647 6321
= 52515 52516
spec 45526 3930 45527
spec 52517 52496 52518
subst 52501 52503 52486 52514 52519
* 5 3421
* 292 3421
+ 52521 52522
* 17 3423
* 282 3423
+ 52524 52525
= 52526 1
+ 52495 52522
+ 52498 52525
= 52529 52515
= 52525 1
+ 2573 2575
+ 2410 6048
= 52533 1
+ 3867 2575
+ 27304 6048
= 52536 27335
refl 52535
law 52538
subst 52537 2575 5234 6055 52539
= 52533 6059
refl 52532
law 52542
subst 52541 2573 3867 27342 52543
subst 52534 52535 52496 52540 52544
spec 5373 123 27347
subst 52531 52532 52496 52545 52546
refl 52528
law 52548
subst 52530 52522 52496 52547 52549
+ 1 52525
= 52526 52551
= 52524 1
+ 59 3930
+ 69 5226
= 52555 6322
refl 52554
law 52557
subst 52556 59 64 29095 52558
spec 3907 1 3908
spec 72 123 52560
subst 52553 52554 52495 52559 52561
refl 52523
law 52563
subst 52552 52521 52495 52562 52564
subst 52527 52528 52497 52550 52565
* 50194 1
+ 70 420
= 52567 52568
* 146 1
+ 993 59
= 52570 52571
all 52572
spec 80 5 3273
spec 52573 292 52574
spec 52569 3421 52575
subst 52494 52523 52497 52566 52576
subst 52494 52497 52486 52520 52577
* 52491 124
* 50194 3320
= 52580 52567
refl 52579
law 52582
subst 52581 124 3421 3453 52583
* 1 3320
= 52488 52585
spec 3891 5 3892
refl 52487
law 52588
subst 52586 1221 52491 52587 52589
subst 52490 52579 52492 52584 52590
subst 52490 52492 52486 52578 52591
subst 52489 52487 52486 52592 52589
+ 3867 3930
+ 64 52594
+ 5234 52595
+ 27304 5226
+ 3647 52597
+ 3128 52598
= 52599 1
+ 5234 52594
+ 64 52601
+ 3128 52597
+ 3647 52603
= 52604 27352
= 52603 1
+ 5234 3930
+ 3867 52607
+ 3128 5226
+ 27304 52609
= 52610 27335
spec 5962 3930 5963
refl 52608
law 52613
subst 52611 52607 52484 52612 52614
+ 3128 27335
+ 27304 5549
= 52616 52617
spec 6212 3867 6213
spec 52618 3930 52619
subst 52606 52608 52485 52615 52620
refl 52602
law 52622
subst 52605 52601 52485 52621 52623
+ 3128 27352
+ 3647 5549
= 52625 52626
spec 6212 64 6213
spec 52627 52594 52628
subst 52600 52602 52486 52624 52629
* 1221 1
+ 3930 52631
+ 5234 52632
+ 3128 52476
= 52634 5549
= 52476 1
+ 64 3867
+ 3930 52637
+ 3647 27304
+ 5226 52639
= 52640 1
+ 3930 3867
+ 64 52642
+ 5226 27304
+ 3647 52644
= 52645 27352
spec 6323 3867 6324
refl 52643
law 52648
subst 52646 52642 52594 52647 52649
+ 5226 27352
= 52651 52516
spec 47561 64 47562
spec 52652 3867 52653
subst 52641 52643 52595 52650 52654
= 52476 6321
= 4393 1
* 52491 1
* 50194 5
= 52659 1
+ 59 2573
+ 69 2410
= 52662 1
+ 64 2573
+ 3647 2410
= 52665 27352
refl 52664
law 52667
subst 52666 2573 3867 27342 52668
= 52662 5094
refl 52661
law 52671
subst 52670 59 64 29095 52672
subst 52663 52664 52637 52669 52673
spec 52569 1 52575
subst 52660 52661 52637 52674 52675
= 4393 64
refl 52631
law 52678
subst 52677 1221 52491 52587 52679
subst 52657 52658 52637 52676 52680
refl 52632
law 52682
subst 52656 52631 52637 52681 52683
subst 52636 52638 52595 52655 52684
refl 52633
law 52686
subst 52635 52632 52595 52685 52687
+ 1 52476
= 52477 52689
+ 2575 52632
refl 52691
law 52692
subst 52690 2575 5234 6055 52693
subst 52483 52633 52596 52688 52694
subst 52483 52596 52486 52630 52695
subst 52483 52486 52487 52593 52696
subst 52479 124 17 52482 52697
subst 52470 1221 138 52475 52698
mp 52466 52467 52699
intro 52700
mp 52463 3273 52701
intro 52702
gen 52703
mp 127 3273 52704
intro 52705
dne 52706
mp 52459 3273 52707
intro 52708
gen 52709
mp 142 3273 52710
intro 52711
dne 52712
intro 52713
intro 52714
gen 52715
gen 52716
gen 52717
gen 52718
mp 169 52454 52719
intro 52720
+ 29735 1
= 52722 144
imp 52723 89
all 52724
imp 52725 89
+ 29754 1
= 52727 29735
imp 52728 89
all 52729
imp 52730 89
+ 29735 8
= 52732 144
spec 52729 8 3273
+ 29754 18
= 52735 3421
+ 4392 1
= 52735 52737
= 52735 1
+ 123 292
+ 5 52740
+ 1 52741
+ 1221 124
+ 4392 3320
= 1 52744
= 52744 1
+ 52491 3421
+ 50194 3423
= 52748 1
+ 1 52740
+ 5 52750
spec 32 52740 45050
+ 292 3421
+ 5 52753
+ 282 3423
+ 17 52755
= 52756 25
= 52755 1
+ 1 29735
+ 5 29754
= 52760 8
spec 3891 123 3892
refl 52759
law 52763
subst 52761 29735 52740 52762 52764
+ 282 8
+ 5 3889
= 52766 52767
+ 281 8
+ 5 5037
= 52769 52770
all 52771
spec 34 292 3273
spec 52772 1 52773
spec 52768 123 52774
subst 52758 52759 52750 52765 52775
refl 52754
law 52777
subst 52757 52753 52750 52776 52778
+ 50194 1
+ 17 3889
= 52780 52781
spec 44731 292 44732
spec 52782 3421 52783
subst 52749 52754 52751 52779 52784
subst 52749 52751 52742 52752 52785
+ 52491 124
+ 50194 3320
= 52788 52780
refl 52787
law 52790
subst 52789 124 3421 3453 52791
+ 1 3320
= 52744 52793
refl 52743
law 52795
subst 52794 1221 52491 52587 52796
subst 52746 52787 52747 52792 52797
subst 52746 52747 52742 52786 52798
subst 52745 52743 52742 52799 52796
+ 52740 13
+ 138 282
+ 52802 3746
= 52803 1
+ 1 52491
+ 123 52805
+ 5 50194
+ 138 52807
= 52808 1
+ 123 52491
+ 1 52810
+ 138 50194
+ 5 52812
= 52813 8
+ 138 25
= 52815 52409
spec 45189 5 45190
spec 52816 292 52817
refl 52811
law 52819
subst 52814 52810 52741 52818 52820
spec 45198 52491 45199
subst 52809 52811 52742 52821 52822
+ 292 13
+ 123 52824
+ 282 3746
+ 138 52826
= 52827 139
= 52826 1
+ 1 1221
+ 5 4392
= 52831 8
refl 52830
law 52833
subst 52832 1221 52491 52587 52834
spec 52768 5 52774
subst 52829 52830 52805 52835 52836
refl 52825
law 52838
subst 52828 52824 52805 52837 52839
+ 52802 1
+ 138 3889
= 52841 52842
spec 51659 292 51660
spec 52843 13 52844
subst 52804 52825 52806 52840 52845
subst 52804 52806 52742 52823 52846
+ 52740 8
+ 52802 18
= 52849 52841
refl 52848
law 52851
subst 52850 8 13 3724 52852
+ 1 18
= 52735 52854
refl 52732
law 52856
subst 52855 29735 52740 52762 52857
subst 52739 52848 52801 52853 52858
subst 52739 52801 52742 52847 52859
subst 52739 52742 52743 52800 52860
subst 52738 124 17 52482 52861
subst 52736 1221 138 52475 52862
mp 52733 52734 52863
intro 52864
mp 52731 3273 52865
intro 52866
gen 52867
mp 127 3273 52868
intro 52869
dne 52870
mp 52726 3273 52871
intro 52872
gen 52873
mp 142 3273 52874
intro 52875
dne 52876
intro 52877
intro 52878
gen 52879
gen 52880
gen 52881
gen 52882
mp 156 52721 52883
intro 52884
= 45197 17
spec 37408 8 3273
+ 292 18
= 52888 1
= 52888 13
= 1 3633
subst 52891 3320 123 3273 42414
subst 35166 123 3320 52892 35168
+ 1 3423
+ 3633 5
= 1 52895
= 52895 1
+ 42597 5
= 52898 1
+ 5 3372
spec 32 138 45050
+ 17 1221
= 52902 25
spec 20285 1 20286
refl 3436
law 52905
subst 52903 139 3372 52904 52906
+ 42597 1
+ 17 3900
= 52908 52909
spec 44731 138 44732
spec 52910 1 52911
subst 52899 3436 52900 52907 52912
subst 52899 52900 52894 52901 52913
= 52895 13
spec 20285 5 20286
refl 4832
law 52917
subst 52915 3320 3423 52916 52918
subst 52897 3435 52894 52914 52919
subst 52896 4832 52894 52920 52918
+ 138 13
+ 292 3746
= 52923 1
+ 5 3633
= 52925 8
refl 52793
law 52927
subst 52926 3320 3423 52916 52928
all 52768
spec 34 138 3273
spec 52930 1 52931
spec 45188 5 52932
subst 52924 52793 52894 52929 52933
= 52888 3900
refl 45197
law 52936
subst 52935 8 13 3724 52937
subst 52889 52922 52894 52934 52938
subst 52889 52894 4832 52921 52939
subst 52890 3320 123 52893 52940
subst 52889 124 17 52482 52941
mp 52886 52887 52942
intro 52943
mp 37410 3273 52944
intro 52945
gen 52946
mp 127 3273 52947
intro 52948
dne 52949
mp 44309 3273 52950
intro 52951
gen 52952
mp 127 3273 52953
intro 52954
dne 52955
intro 52956
intro 52957
gen 52958
gen 52959
gen 52960
mp 137 52885 52961
intro 52962
= 3576 1
spec 117 0 3273
= 3809 1
subst 52966 5 1 3273 3813
mp 52964 52965 52967
intro 52968
intro 52969
gen 52970
gen 52971
mp 122 52963 52972
intro 52973
= 3568 204
spec 111 51 3273
= 1 6
subst 52977 204 337 3590 52237
subst 3573 337 204 52978 3570
mp 52975 52976 52979
intro 52980
gen 52981
mp 114 52974 52982
intro 52983
= 8 8
spec 105 1 3273
mp 52985 52986 50826
intro 52987
gen 52988
gen 52989
mp 109 52984 52990
intro 52991
spec 100 1 3273
mp 3 52993 49495
intro 52994
gen 52995
mp 103 52992 52996
intro 52997
= 3574 1
spec 95 0 3273
mp 52999 53000 3580
intro 53001
gen 53002
mp 98 52998 53003
intro 53004
* 1 0
= 53006 0
spec 90 0 3273
mul0 1
law 53009
mp 53007 53008 53010
intro 53011
gen 53012
mp 93 53005 53013
intro 53014
* 69 204
* 17 363
= 53016 53017
imp 84 53018
all 53019
* 59 0
* 5 53006
= 53021 53022
ind 84
* 69 0
= 53025 1
* 5 0
= 19217 70
= 1 53027
refl 53006
law 53030
subst 53029 53006 0 53010 53031
refl 53027
law 53033
subst 53028 0 53006 53032 53034
= 1 19217
mul0 5
law 53037
subst 53036 53027 0 53038 53034
subst 12149 53027 53022 53035 53039
mul0 59
law 53041
subst 53026 0 53022 53040 53042
mp 53023 53024 53043
* 1102 6
= 53045 1
+ 82 69
* 1102 5
+ 53048 1102
= 53049 1
+ 83 69
+ 47801 1102
= 53052 1
+ 59 5
* 17 53054
+ 69 17
* 123 53056
= 53057 993
= 1 28954
mulS 5 1
law 53060
subst 53059 363 53054 53061 29115
refl 53055
law 53063
subst 53058 53054 363 53062 53064
= 1 53057
* 123 2567
+ 47801 993
= 53067 53068
spec 5696 59 5697
spec 53069 5 53070
subst 53066 53055 53051 53071 53064
subst 53053 53055 53017 53065 53072
= 53049 3629
refl 53047
law 53075
subst 53074 82 83 3273 53076
subst 53050 53051 53017 53073 53077
mulS 69 1
law 53079
subst 53046 53047 53017 53078 53080
intro 53081
gen 53082
mp 53020 53044 53083
gen 53084
gen 53085
mp 87 53015 53086
intro 53087
= 3117 1
* 1 18
= 3921 1
+ 3887 64
= 6320 1
+ 70 64
+ 159 3647
= 53095 20332
spec 66 1 3273
spec 65 5 53097
refl 53094
law 53099
subst 53096 64 59 53098 53100
= 6320 27325
spec 65 17 53097
refl 53092
law 53104
subst 53102 3887 70 53103 53105
subst 53093 53094 77 53101 53106
* 5 124
+ 3930 59
= 53108 53109
spec 73 17 44857
spec 53110 5 53111
subst 53091 53092 77 53107 53112
* 249 1
* 1 249
= 53114 53115
spec 66 18 3273
spec 53116 1 53117
subst 53089 53090 77 53113 53118
gen 53119
gen 53120
gen 53121
mp 81 53088 53122
intro 53123
* 17 3217
+ 69 28733
= 53125 53126
imp 72 53127
all 53128
* 5 3574
+ 59 53027
= 53130 53131
ind 72
* 17 3576
= 53134 1
= 69 1
+ 59 0
= 19187 2567
refl 53137
law 53139
subst 53138 0 53027 53039 53140
= 1 19187
add0 59
law 53143
subst 53142 53137 59 53144 53140
subst 53136 53137 53131 53141 53145
= 53134 70
refl 53130
law 53148
subst 53147 3574 1 3580 53149
subst 53135 59 53131 53146 53150
mp 53132 53133 53151
* 123 3715
= 53153 1
* 17 9
* 123 3712
= 53156 1
+ 68 17
* 123 18
+ 53159 123
= 53160 1
+ 71 17
+ 1102 159
+ 53163 123
= 53164 1
+ 70 17
+ 69 53166
+ 159 123
+ 1102 53168
= 53169 20127
* 123 6
= 1 53171
mulS 17 1
law 53173
refl 28733
law 53175
subst 53172 28733 53166 53174 53176
refl 53167
law 53178
subst 53170 53166 28733 53177 53179
+ 53163 1
+ 1102 20332
= 53181 53182
+ 2033 5
+ 53184 1
+ 2033 8
= 53185 53186
all 53187
spec 23 69 3273
spec 53188 70 53189
spec 53183 17 53190
subst 53165 53167 53126 53180 53191
= 53160 3421
refl 53158
law 53194
subst 53193 68 71 3273 53195
subst 53161 53162 53126 53192 53196
mulS 17 8
law 53198
subst 53157 53158 53126 53197 53199
= 53153 993
addS 5 1
law 53202
refl 53125
law 53204
subst 53201 3217 9 53203 53205
subst 53154 53155 53126 53200 53206
intro 53207
gen 53208
mp 53129 53152 53209
gen 53210
gen 53211
mp 75 53124 53212
intro 53213
= 363 48641
imp 65 53215
all 53216
= 53006 48
ind 65
= 53027 1
* 0 5
= 1 53221
spec 49 1 3273
refl 48
law 53224
subst 53222 48 0 53223 53225
subst 53220 0 48 53226 53010
mp 53218 53219 53227
= 53056 1
* 6 17
= 1 53230
spec 62 1 3273
spec 61 5 53232
refl 48641
law 53234
subst 53231 48641 29013 53233 53235
= 53056 42
refl 53054
law 53238
subst 53237 59 64 3273 53239
subst 53229 29013 48641 53236 53240
subst 29079 53054 48641 53241 53061
intro 53242
gen 53243
mp 53217 53228 53244
gen 53245
mp 67 53214 53246
intro 53247
* 6 204
+ 363 204
= 53249 53250
imp 61 53251
all 53252
+ 53006 0
= 48759 53254
ind 61
= 48763 1
+ 53027 0
= 1 53258
add0 53006
law 53260
refl 53254
law 53262
subst 53259 53254 53006 53261 53263
subst 12149 53006 53254 53264 53032
subst 53257 0 53254 53265 48767
mp 53255 53256 53266
* 179 6
= 53268 1
+ 37435 179
= 53270 1
+ 60 6
+ 69 5
+ 53273 179
= 53274 1
+ 60 5
s 53276
+ 53273 17
s 53278
= 53279 1
+ 53054 1
s 53281
+ 53056 5
s 53283
= 53284 1
+ 53054 204
+ 53056 6
= 53287 52261
refl 53286
law 53289
subst 53288 53054 363 53062 53290
= 1 53287
addS 53054 1
law 53293
subst 53292 53286 53282 53294 53290
subst 53285 53286 53250 53291 53295
= 53279 204
+ 53273 1
+ 2567 5
= 53298 53299
+ 1192 1
+ 20127 5
= 53301 53302
all 53303
spec 29 59 3273
spec 53304 1 53305
spec 53300 5 53306
refl 53277
law 53308
subst 53297 53276 53281 53307 53309
subst 53280 53282 53250 53296 53310
addS 60 5
law 53312
subst 53275 53277 53250 53311 53313
= 53270 52265
subst 53315 58 60 3273 48886
subst 53271 53272 53250 53314 53316
mulS 6 1
law 53318
subst 53269 48884 53250 53317 53319
intro 53320
gen 53321
mp 53253 53267 53322
gen 53323
mp 63 53248 53324
intro 53325
* 51 204
= 53327 204
imp 56 53328
all 53329
* 51 0
= 53331 0
ind 56
mul0 51
law 53334
mp 53332 53333 53335
* 51 6
= 53337 1
+ 55 51
+ 777 51
= 53340 1
+ 55 0
s 53342
+ 777 0
s 53344
= 53345 1
subst 49476 55 1 3273 49478
= 53345 204
add0 55
law 53349
refl 53343
law 53351
subst 53348 53342 55 53350 53352
subst 53346 49473 204 53347 53353
addS 55 0
law 53355
subst 53341 53343 204 53354 53356
mulS 51 1
law 53358
subst 53338 53339 204 53357 53359
intro 53360
gen 53361
mp 53330 53336 53362
mp 57 53326 53363
intro 53364
= 29085 1
+ 53006 1
+ 53027 5
= 53368 1
= 53368 13
refl 53367
law 53371
subst 53370 53006 0 53010 53372
subst 53369 2 1 49495 53373
mulS 1 0
law 53375
subst 53366 53367 1 53374 53376
gen 53377
mp 54 53365 53378
intro 53379
* 0 204
= 53381 0
imp 49 53382
all 53383
= 5183 0
ind 49
mp 53385 53386 6441
* 0 6
= 53388 1
+ 48 0
+ 53221 0
= 53391 1
add0 48
law 53393
subst 53392 48 0 3273 53394
mulS 0 1
law 53396
subst 53389 53390 0 53395 53397
intro 53398
gen 53399
mp 53384 53387 53400
mp 50 53380 53401
intro 53402
= 124 25
imp 53404 2650
= 139 8
imp 53406 21473
all 53407
spec 40 17 3273
spec 53408 5 53409
spec 53405 1 53410
= 146 1
= 52305 1
spec 14 5 3569
subst 53413 13 8 53414 3273
subst 53412 42 8 53415 52341
mp 36 53411 53416
intro 53417
gen 53418
gen 53419
gen 53420
mp 47 53403 53421
intro 53422
+ 17 204
= 53424 3217
imp 53425 37
imp 38 53426
all 53427
= 3576 3574
imp 53429 115
ind 38
subst 52966 3574 1 3580 3273
subst 262 3576 1 53432 52276
intro 53433
mp 53430 53431 53434
= 52301 9
inj 25 8
law 53437
+ 123 6
= 53439 1
subst 53440 3217 9 53203 3273
= 1 53439
addS 17 1
law 53443
refl 53424
law 53445
subst 53442 53424 52301 53444 53446
subst 52303 53424 9 53441 53447
mp 53436 53438 53448
mp 36 3273 53449
intro 53450
intro 53451
gen 53452
mp 53428 53435 53453
gen 53454
gen 53455
mp 41 53423 53456
intro 53457
+ 123 18
= 53459 1
+ 249 5
= 53461 1
+ 643 1
= 53463 45440
spec 44731 17 44732
spec 53464 1 53465
= 53461 13
spec 42600 5 42601
refl 19
law 53469
subst 53467 18 3746 53468 53470
subst 53462 3759 31 53466 53471
= 1 53461
= 50926 45439
spec 45463 5 45464
spec 53474 1 53475
subst 53473 19 20 53476 53470
subst 53460 19 31 53472 53477
gen 53478
gen 53479
gen 53480
mp 35 53458 53481
intro 53482
+ 17 13
+ 146 17
= 1 53485
spec 45463 1 45464
spec 44730 5 53487
refl 26
law 53489
subst 53486 26 53484 53488 53490
= 53459 124
refl 20
law 53493
subst 53492 8 13 3724 53494
subst 53460 53484 26 53491 53495
subst 53462 20 26 53496 53476
gen 53497
gen 53498
gen 53499
mp 30 53483 53500
intro 53501
+ 18 204
+ 17 3217
= 53503 53504
imp 21 53505
all 53506
+ 8 0
+ 5 3574
= 53508 53509
ind 21
+ 18 0
= 53512 1
= 18 25
= 1 3576
refl 3574
law 53516
subst 53515 3574 1 3580 53517
subst 53514 1 3574 53518 50826
add0 8
law 53520
subst 53513 8 53509 53519 53521
mp 53510 53511 53522
+ 249 6
= 53524 1
s 19
s 53461
= 53527 1
s 20
s 53459
= 53530 1
+ 17 9
+ 123 3712
= 53533 124
subst 3716 3217 9 53203 3741
refl 53532
law 53536
subst 53534 9 3217 53535 53537
= 1 53533
addS 17 8
law 53540
subst 53539 53532 53529 53541 53537
subst 53531 53532 53504 53538 53542
= 53527 204
refl 53526
law 53545
subst 53544 19 20 3273 53546
subst 53528 53529 53504 53543 53547
addS 18 1
law 53549
subst 53525 53526 53504 53548 53550
intro 53551
gen 53552
mp 53507 53523 53553
gen 53554
gen 53555
mp 24 53502 53556
intro 53557
= 3217 47151
imp 14 53559
all 53560
= 3574 2
ind 14
= 1 4833
refl 2
law 53565
subst 53564 2 1 49495 53566
subst 52964 1 2 53567 3580
mp 53562 53563 53568
= 1 47154
spec 11 1 3273
spec 10 5 53571
subst 53570 47151 3765 53572 47160
subst 3783 8 13 3273 3785
subst 3713 3765 47151 53573 53574
subst 3717 9 47151 53575 53203
intro 53576
gen 53577
mp 53561 53569 53578
gen 53579
mp 16 53558 53580
intro 53581
+ 6 204
s 3217
= 53583 53584
imp 10 53585
all 53586
+ 204 0
= 53588 3575
ind 10
+ 6 0
= 53591 1
subst 52216 1 3574 53518 52237
add0 204
law 53594
subst 53592 204 3575 53593 53595
mp 53589 53590 53596
+ 179 6
= 53598 1
s 7
s 3794
= 53601 1
s 9
s 3712
= 53604 204
refl 53603
law 53606
subst 53605 9 3217 53535 53607
= 53601 204
refl 53600
law 53610
subst 53609 7 9 3273 53611
subst 53602 53603 53584 53608 53612
addS 6 1
law 53614
subst 53599 53600 53584 53613 53615
intro 53616
gen 53617
mp 53587 53597 53618
gen 53619
mp 12 53582 53620
intro 53621
+ 0 204
= 53623 204
imp 3 53624
all 53625
= 3066 0
ind 3
mp 53627 53628 14379
+ 0 6
= 53630 1
s 2
s 4833
= 53633 204
refl 53632
law 53635
subst 53634 2 1 3273 53636
addS 0 1
law 53638
subst 53631 53632 204 53637 53639
intro 53640
gen 53641
mp 53626 53629 53642
mp 4 53622 53643"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 3
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 3
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 5
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part26.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 3 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 3 result20
    (link Peanis.Theory.pa target part20.rest 3 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 1 result24
    (link Peanis.Theory.pa target part24.rest 5 result25
    (link Peanis.Theory.pa target part25.rest 1 result26 bodyOk)))))))))))))))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
