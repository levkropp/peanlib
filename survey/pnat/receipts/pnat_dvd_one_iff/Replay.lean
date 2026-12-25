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
s 0
v n0
* 1 2
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
s 2
= 11 5
imp 10 12
imp 12 10
imp 14 7
imp 13 15
imp 16 7
all 17"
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
= 55 5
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
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 59 51
imp 214 89
all 215
imp 216 89
= 1 51
imp 217 218
all 219
= 154 51
= 58 51
imp 222 89
all 223
imp 224 89
imp 221 225
imp 225 221
hyp
spec 219 154 228
mp 225 229 228
intro 230
mp 227 228 231
* 154 51
= 233 51
spec 223 51 228
* 6 51
= 236 1
spec 53 154 228
subst 237 154 51 228 238
mp 234 235 239
intro 240
intro 241
mp 226 232 242
intro 243
gen 244
intro 245
spec 212 1 228
spec 211 51 247
mp 217 248 228
spec 92 1 228
mp 92 249 250
intro 251
gen 252
mp 220 246 253
intro 254
= 5 0
imp 256 89
= 8 112
imp 258 89
all 259
imp 260 89
= 17 1
imp 261 262
imp 121 263
spec 178 5 228
spec 264 1 265
* 112 1
= 267 5
imp 268 89
all 269
imp 270 89
imp 153 121
imp 271 272
spec 198 5 228
spec 273 1 274
mp 195 275 228
mp 153 276 228
mp 108 266 277
spec 198 1 228
spec 197 5 279
mp 209 280 228
mp 257 281 228
mp 175 278 282
mp 104 228 283
intro 284
= 1 5
= 1 17
refl 5
law 288
subst 287 5 0 228 289
subst 104 0 5 290 228
intro 291
= 48 17
imp 293 89
all 294
imp 295 89
spec 204 5 228
= 59 112
imp 298 89
all 299
imp 300 89
subst 301 1 0 228 228
mp 296 297 302
mp 256 292 303
refl 1
law 305
subst 286 1 5 304 306
mp 104 228 307
intro 308
mp 153 285 309
intro 310
dne 311
mp 104 228 312
intro 313
subst 286 1 0 228 306
subst 262 0 1 315 228
intro 316
spec 204 1 228
subst 209 5 0 228 228
mp 203 318 319
mp 152 317 320
mp 104 228 321
intro 322
mp 257 314 323
intro 324
dne 325
intro 326
intro 327
gen 328
gen 329
mp 213 255 330
intro 331
spec 49 1 228
* 0 5
= 1 334
refl 48
law 336
subst 335 48 5 228 337
subst 262 48 0 333 338
mp 256 228 339
intro 340
gen 341
mp 202 228 342
intro 343
dne 344
intro 345
gen 346
mp 205 332 347
intro 348
+ 135 1
= 350 17
imp 351 89
all 352
imp 353 89
= 113 135
imp 355 89
all 356
imp 357 89
= 128 133
imp 359 89
all 360
imp 361 89
= 134 5
imp 363 89
all 364
imp 365 89
= 128 5
imp 367 89
all 368
imp 369 89
imp 366 370
imp 362 371
v n5
+ 373 1
= 374 17
imp 375 89
all 376
imp 377 89
= 374 5
imp 379 89
all 380
imp 381 89
imp 108 382
imp 378 383
all 384
spec 125 17 228
spec 385 70 386
spec 372 5 387
* 127 5
= 128 389
imp 390 89
all 391
imp 392 89
imp 184 393
spec 190 17 228
spec 394 1 395
= 0 1
imp 397 89
imp 398 184
imp 102 399
spec 170 0 228
spec 400 1 401
spec 102 1 228
mp 102 402 403
refl 0
law 405
subst 152 0 1 228 406
mp 152 228 407
intro 408
mp 398 404 409
mp 184 396 410
mp 358 388 411
= 135 1
imp 413 366
spec 110 70 228
spec 414 5 415
mp 192 416 228
mp 354 412 417
intro 418
* 17 0
mul0 17
law 421
= 135 267
refl 70
law 424
subst 423 1 0 228 425
subst 413 420 0 422 426
= 1 135
subst 428 70 5 228 425
subst 262 70 0 427 429
mp 256 228 430
intro 431
mp 153 419 432
mp 117 228 433
intro 434
gen 435
mp 194 228 436
intro 437
dne 438
intro 439
intro 440
gen 441
gen 442
mp 199 349 443
intro 444
* 17 51
+ 446 1
= 447 69
imp 448 89
all 449
imp 450 89
= 25 446
imp 452 89
all 453
imp 454 89
* 112 51
= 113 456
imp 457 89
all 458
imp 459 89
+ 456 1
= 461 5
imp 462 89
all 463
imp 464 89
imp 465 121
imp 460 466
= 128 17
imp 468 89
all 469
imp 470 89
imp 108 370
imp 471 472
all 473
* 5 51
spec 125 5 228
spec 474 475 476
spec 467 59 477
= 5 475
imp 262 121
spec 110 5 228
spec 480 475 481
= 1 446
spec 53 5 228
refl 475
law 485
subst 483 475 5 484 486
mp 479 482 487
mp 455 478 488
= 25 17
imp 490 89
all 491
imp 492 89
= 113 112
imp 494 89
all 495
imp 496 89
= 461 135
imp 498 89
all 499
imp 500 89
imp 184 501
imp 497 502
= 128 127
imp 504 89
all 505
imp 506 89
= 134 389
imp 508 89
all 509
imp 510 89
imp 108 511
imp 507 512
all 513
= 374 112
imp 515 89
all 516
imp 517 89
* 373 17
+ 519 1
= 520 135
imp 521 89
all 522
imp 523 89
imp 108 524
imp 518 525
all 526
all 527
spec 144 5 228
spec 528 5 529
spec 514 51 530
spec 503 1 531
spec 97 5 228
mp 493 532 533
mp 184 534 228
mp 451 489 535
intro 536
gen 537
gen 538
mp 191 445 539
intro 540
= 163 17
imp 542 89
all 543
imp 544 89
spec 150 5 228
s 112
+ 547 1
= 548 17
imp 549 89
all 550
imp 551 89
= 548 5
imp 553 89
all 554
imp 555 89
imp 108 556
imp 552 557
s 127
+ 559 1
= 560 17
imp 561 89
all 562
imp 563 89
= 560 5
imp 565 89
all 566
imp 567 89
imp 108 568
imp 564 569
all 570
spec 125 6 228
spec 571 1 572
spec 558 5 573
imp 262 89
imp 575 556
imp 121 576
spec 170 5 228
spec 577 1 578
mp 108 579 228
mp 161 580 228
mp 167 574 581
mp 175 582 228
mp 545 546 583
intro 584
dne 585
intro 586
intro 587
gen 588
gen 589
mp 179 541 590
intro 591
spec 159 1 228
mp 153 593 228
= 560 112
imp 595 89
all 596
imp 597 89
spec 596 1 228
+ 559 5
= 600 1
+ 112 5
= 1 112
+ 127 17
= 1 604
refl 602
law 606
subst 605 602 17 228 607
refl 17
law 609
subst 603 17 602 608 610
= 600 128
subst 287 5 154 228 289
+ 1 112
+ 51 614
+ 112 154
+ 127 6
= 1 617
= 617 1
+ 112 180
+ 51 5
+ 127 621
= 622 1
+ 51 113
+ 127 5
+ 51 625
= 626 180
+ 1 127
= 128 628
spec 15 112 228
spec 629 1 630
refl 624
law 632
subst 627 113 614 631 633
+ 127 180
+ 51 128
= 635 636
+ 373 8
+ 5 374
= 638 639
all 640
spec 34 112 228
spec 641 51 642
spec 637 1 643
subst 623 624 615 634 644
= 617 128
= 6 1
+ 1 51
spec 15 1 228
spec 14 51 649
+ 5 51
= 1 651
= 651 1
+ 1 0
s 654
+ 5 0
s 656
= 657 154
add0 1
law 659
refl 655
law 661
subst 658 654 1 660 662
addS 1 0
law 664
subst 653 655 154 663 665
refl 648
law 667
subst 652 648 154 666 668
subst 647 648 180 650 669
refl 616
law 671
subst 646 154 180 670 672
subst 619 620 615 645 673
subst 618 616 615 674 672
+ 51 112
+ 676 1
+ 51 127
+ 678 5
= 679 1
+ 678 1
= 681 636
+ 621 1
+ 51 8
= 683 684
all 685
spec 23 51 228
spec 686 112 687
spec 682 1 688
subst 680 624 615 634 689
= 600 13
= 559 1
+ 112 51
spec 629 51 630
+ 127 51
= 1 695
= 695 1
+ 112 0
s 698
+ 127 0
s 700
= 701 154
add0 112
law 703
refl 699
law 705
subst 702 698 112 704 706
addS 112 0
law 708
subst 697 699 547 707 709
refl 693
law 711
subst 696 693 547 710 712
subst 692 693 676 694 713
refl 548
law 715
subst 691 547 676 714 716
subst 601 677 615 690 717
subst 601 615 616 675 718
subst 612 154 5 613 719
subst 601 602 17 611 720
mp 549 599 721
intro 722
mp 598 228 723
intro 724
gen 725
mp 157 594 726
intro 727
dne 728
mp 552 228 729
intro 730
= 112 1
= 112 113
= 1 698
+ 17 0
add0 17
law 736
refl 735
law 738
subst 734 735 17 737 739
subst 733 0 1 315 740
subst 732 25 5 228 741
mp 37 228 742
intro 743
dne 744
mp 552 228 745
intro 746
mp 153 731 747
intro 748
dne 749
mp 552 228 750
intro 751
gen 752
mp 107 228 753
intro 754
dne 755
intro 756
intro 757
gen 758
gen 759
mp 171 592 760
intro 761
= 154 0
imp 763 89
= 6 154
imp 765 89
all 766
imp 767 89
imp 764 768
imp 159 769
all 770
= 0 0
imp 772 89
= 0 154
imp 774 89
all 775
imp 776 89
imp 773 777
ind 159
mp 772 228 406
intro 780
dne 781
intro 782
mp 778 779 783
= 154 154
spec 766 1 228
refl 154
law 787
mp 785 786 788
intro 789
intro 790
intro 791
gen 792
mp 771 784 793
mp 160 762 794
intro 795
nz 1
law 797
+ 5 154
= 799 656
+ 1 6
= 801 654
= 6 0
imp 802 803
+ 1 162
= 805 13
= 162 5
imp 806 807
all 808
spec 46 154 228
spec 809 0 810
spec 804 5 811
+ 17 6
= 813 1
+ 162 5
= 815 1
= 1 735
add0 5
law 818
refl 656
law 820
subst 817 656 5 819 821
subst 816 5 656 822 228
+ 51 13
= 1 815
+ 51 17
+ 826 5
= 827 1
+ 51 18
= 829 180
= 25 42
spec 15 5 228
spec 831 1 832
refl 684
law 834
subst 830 8 13 833 835
+ 826 1
+ 51 25
= 837 838
spec 686 5 687
spec 839 1 840
subst 828 684 824 836 841
= 815 13
= 162 1
spec 831 51 832
+ 17 51
= 1 846
= 846 1
s 735
= 849 154
refl 657
law 851
subst 850 656 5 819 852
addS 5 0
law 854
subst 848 657 6 853 855
refl 651
law 857
subst 847 651 6 856 858
subst 844 651 621 845 859
refl 7
law 861
subst 843 6 621 860 862
subst 816 683 824 842 863
subst 825 7 824 864 862
+ 5 180
+ 17 621
= 867 1
+ 17 180
= 869 838
+ 112 8
+ 5 113
= 871 872
all 873
spec 34 5 228
spec 874 51 875
spec 870 1 876
subst 868 684 824 836 877
= 813 25
refl 799
law 880
subst 879 154 180 670 881
subst 814 866 824 878 882
subst 814 824 7 865 883
subst 814 7 656 823 884
mp 800 812 885
mp 763 798 886
mp 89 228 887
intro 888
gen 889
mp 148 228 890
intro 891
dne 892
intro 893
gen 894
mp 151 796 895
intro 896
* 373 112
+ 898 1
= 899 133
imp 900 89
all 901
imp 902 89
v n6
* 904 127
+ 905 1
= 906 898
imp 907 89
all 908
imp 909 89
* 5 112
* 127 1
+ 911 912
+ 898 913
= 914 133
spec 908 913 228
* 17 127
+ 917 64
+ 905 918
* 1 112
= 919 920
+ 373 5
= 1 373
+ 904 17
= 1 924
refl 922
law 926
subst 925 922 127 228 927
refl 127
law 929
subst 923 127 922 928 930
* 924 5
+ 917 932
+ 905 933
* 924 1
= 934 935
= 1 625
refl 113
law 938
subst 937 113 17 228 939
subst 603 17 113 940 610
= 934 1
* 1 373
* 112 373
+ 911 944
+ 943 945
+ 64 946
* 922 113
* 924 625
= 1 949
= 949 1
+ 5 373
* 952 614
+ 17 904
+ 5 127
* 954 955
= 956 1
+ 64 911
+ 943 944
+ 958 959
* 5 17
+ 961 917
* 5 904
* 127 904
+ 963 964
+ 962 965
= 966 1
+ 911 959
+ 64 968
+ 917 965
+ 961 970
+ 961 1
= 971 972
+ 963 1
+ 917 974
+ 917 1
+ 963 976
= 975 977
+ 944 8
+ 944 1
+ 5 980
= 979 981
all 982
spec 34 911 228
spec 983 943 984
spec 978 944 985
refl 969
law 987
subst 973 968 946 986 988
+ 962 1
+ 961 976
= 990 991
* 17 112
+ 993 5
+ 994 1
+ 993 8
= 995 996
all 997
spec 23 64 228
spec 998 911 999
spec 992 959 1000
subst 967 969 947 989 1001
* 5 614
* 373 614
+ 1003 1004
* 17 955
* 904 955
+ 1006 1007
= 1008 1
+ 958 1004
+ 962 1007
= 1011 990
= 1007 1
* 373 1
+ 1014 898
* 904 5
+ 1016 905
= 1017 1
+ 943 898
+ 963 905
= 1020 974
* 904 1
* 1 904
= 1022 1023
spec 66 373 228
spec 1024 112 1025
refl 1019
law 1027
subst 1021 898 944 1026 1028
+ 1 905
= 1017 1030
spec 1024 1 1025
refl 1015
law 1033
subst 1031 1014 943 1032 1034
subst 1018 1019 959 1029 1035
* 904 8
+ 1016 1022
= 1037 1038
v n7
* 1040 8
* 1040 5
* 1040 1
+ 1042 1043
= 1041 1044
all 1045
spec 74 373 228
spec 1046 1 1047
spec 1039 112 1048
subst 1013 1015 959 1036 1049
refl 1010
law 1051
subst 1012 1004 959 1050 1052
+ 1 1007
= 1008 1054
= 1006 1
+ 59 911
+ 69 917
+ 1 917
= 1058 1059
* 1 17
= 70 1061
spec 66 5 228
spec 1062 1 1063
refl 1057
law 1065
subst 1060 59 64 1064 1066
* 112 8
+ 135 267
= 1068 1069
all 1070
spec 74 5 228
spec 1071 1 1072
spec 72 112 1073
subst 1056 1057 958 1067 1074
refl 1005
law 1076
subst 1055 1003 958 1075 1077
subst 1009 1010 960 1053 1078
* 954 1
+ 70 1022
= 1080 1081
* 602 1
+ 267 59
= 1083 1084
all 1085
spec 80 5 228
spec 1086 373 1087
spec 1082 614 1088
subst 957 1005 960 1079 1089
subst 957 960 947 1002 1090
* 952 113
* 954 625
= 1093 1080
refl 1092
law 1095
subst 1094 113 614 631 1096
* 1 625
= 949 1098
+ 904 1
+ 1 904
= 1100 1101
spec 15 373 228
spec 1102 5 1103
refl 948
law 1105
subst 1099 922 952 1104 1106
subst 951 1092 953 1097 1107
subst 951 953 947 1091 1108
subst 950 948 947 1109 1106
+ 943 911
+ 64 1111
+ 944 1112
+ 963 917
+ 961 1114
+ 964 1115
= 1116 1
+ 944 1111
+ 64 1118
+ 964 1114
+ 961 1120
= 1121 972
= 1120 1
+ 944 911
+ 943 1124
+ 964 917
+ 963 1126
= 1127 974
+ 964 1
+ 1 964
= 1129 1130
spec 15 944 228
spec 1131 911 1132
refl 1125
law 1134
subst 1128 1124 945 1133 1135
+ 964 974
+ 963 1129
= 1137 1138
* 373 1040
+ 1140 8
+ 1140 1
+ 5 1142
= 1141 1143
all 1144
spec 34 944 228
spec 1145 943 1146
spec 1139 911 1147
subst 1123 1125 946 1136 1148
refl 1119
law 1150
subst 1122 1118 946 1149 1151
+ 964 972
+ 961 1129
= 1153 1154
spec 1145 64 1146
spec 1155 1111 1156
subst 1117 1119 947 1152 1157
* 922 1
+ 911 1159
+ 944 1160
+ 964 933
= 1162 1129
= 933 1
+ 64 943
+ 911 1165
+ 961 963
+ 917 1167
= 1168 1
+ 911 943
+ 64 1170
+ 917 963
+ 961 1172
= 1173 972
= 976 1059
spec 15 911 228
spec 1175 943 1176
refl 1171
law 1178
subst 1174 1170 1111 1177 1179
+ 917 972
= 1181 991
spec 983 64 984
spec 1182 943 1183
subst 1169 1171 1112 1180 1184
= 933 976
= 932 1
* 952 1
* 954 5
= 1189 1
+ 59 1014
+ 69 1016
= 1192 1
+ 64 1014
+ 961 1016
= 1195 972
refl 1194
law 1197
subst 1196 1014 943 1032 1198
+ 1 1016
= 1192 1200
refl 1191
law 1202
subst 1201 59 64 1064 1203
subst 1193 1194 1165 1199 1204
spec 1082 1 1088
subst 1190 1191 1165 1205 1206
= 932 64
refl 1159
law 1209
subst 1208 922 952 1104 1210
subst 1187 1188 1165 1207 1211
refl 1160
law 1213
subst 1186 1159 1165 1212 1214
subst 1164 1166 1112 1185 1215
refl 1161
law 1217
subst 1163 1160 1112 1216 1218
+ 1 933
= 934 1220
+ 898 1160
refl 1222
law 1223
subst 1221 898 944 1026 1224
subst 942 1161 1113 1219 1225
subst 942 1113 947 1158 1226
subst 942 947 948 1110 1227
subst 936 113 17 941 1228
subst 921 922 127 931 1229
mp 915 916 1230
intro 1231
mp 910 228 1232
intro 1233
gen 1234
mp 116 228 1235
intro 1236
dne 1237
mp 903 228 1238
intro 1239
gen 1240
mp 131 228 1241
intro 1242
dne 1243
intro 1244
intro 1245
gen 1246
gen 1247
gen 1248
gen 1249
mp 145 897 1250
intro 1251
+ 127 8
= 1253 17
spec 516 8 228
+ 373 18
= 1256 1
= 1256 13
= 1 127
+ 373 17
= 1 1260
refl 625
law 1262
subst 1261 625 112 228 1263
refl 112
law 1265
subst 1259 112 625 1264 1266
+ 1 955
+ 625 1
+ 1260 5
= 1 1270
= 1270 1
+ 955 1
+ 17 373
+ 1274 5
= 1275 1
+ 5 628
spec 874 1 875
spec 32 127 1278
+ 5 128
+ 17 922
= 1281 25
+ 1 373
= 374 1283
spec 15 127 228
spec 1284 1 1285
refl 1280
law 1287
subst 1282 128 628 1286 1288
+ 1274 1
+ 17 374
= 1290 1291
+ 602 1
= 1293 871
all 1294
spec 23 5 228
spec 1295 127 1296
spec 1292 1 1297
subst 1276 1280 1277 1289 1298
subst 1276 1277 1268 1279 1299
= 1270 13
spec 1284 5 1285
refl 1269
law 1303
subst 1301 625 955 1302 1304
subst 1272 1273 1268 1300 1305
subst 1271 1269 1268 1306 1304
+ 127 13
+ 5 17
+ 373 1309
= 1310 1
+ 1 625
+ 5 1260
= 1313 8
refl 1312
law 1315
subst 1314 625 955 1302 1316
+ 904 8
+ 5 1100
= 1318 1319
all 1320
spec 34 127 228
spec 1321 1 1322
spec 640 5 1323
subst 1311 1312 1268 1317 1324
= 1256 374
refl 1253
law 1327
subst 1326 8 13 833 1328
subst 1257 1308 1268 1325 1329
subst 1257 1268 1269 1307 1330
subst 1258 625 112 1267 1331
subst 1257 113 17 941 1332
mp 1254 1255 1333
intro 1334
mp 518 228 1335
intro 1336
gen 1337
mp 116 228 1338
intro 1339
dne 1340
mp 471 228 1341
intro 1342
gen 1343
mp 116 228 1344
intro 1345
dne 1346
intro 1347
intro 1348
gen 1349
gen 1350
gen 1351
mp 126 1252 1352
intro 1353
= 656 1
spec 106 0 228
= 735 1
subst 1357 5 1 228 819
mp 1355 1356 1358
intro 1359
intro 1360
gen 1361
gen 1362
mp 111 1354 1363
intro 1364
spec 100 1 228
spec 3 1 228
mp 3 1366 1367
intro 1368
gen 1369
mp 103 1365 1370
intro 1371
= 654 1
spec 95 0 228
mp 1373 1374 660
intro 1375
gen 1376
mp 98 1372 1377
intro 1378
spec 90 1 228
spec 56 1 228
mp 56 1380 1381
intro 1382
gen 1383
mp 93 1379 1384
intro 1385
* 69 154
* 5 154
* 17 1388
= 1387 1389
imp 84 1390
all 1391
* 59 0
* 1 0
* 5 1394
= 1393 1395
ind 84
* 69 0
= 1398 1
* 5 0
= 420 70
= 1 1400
mul0 1
law 1403
refl 1394
law 1405
subst 1402 1394 0 1404 1406
refl 1400
law 1408
subst 1401 0 1394 1407 1409
= 1 420
mul0 5
law 1412
subst 1411 1400 0 1413 1409
subst 397 1400 1395 1410 1414
mul0 59
law 1416
subst 1399 0 1395 1415 1417
mp 1396 1397 1418
* 112 17
* 1420 6
= 1421 1
+ 82 69
* 1420 5
+ 1424 1420
= 1425 1
+ 83 69
* 112 69
+ 1428 1420
= 1429 1
+ 59 5
* 17 1431
+ 69 17
* 112 1433
= 1434 267
* 17 6
= 1 1436
mulS 5 1
law 1438
refl 1388
law 1440
subst 1437 1388 1431 1439 1441
refl 1432
law 1443
subst 1435 1431 1388 1442 1444
= 1 1434
+ 69 1
* 112 1447
+ 1428 267
= 1448 1449
* 127 8
+ 389 912
= 1451 1452
all 1453
spec 74 17 228
spec 1454 59 1455
spec 1450 5 1456
subst 1446 1432 1427 1457 1444
subst 1430 1432 1389 1445 1458
+ 1 1420
= 1425 1460
refl 1423
law 1462
subst 1461 82 83 228 1463
subst 1426 1427 1389 1459 1464
mulS 69 1
law 1466
subst 1422 1423 1389 1465 1467
intro 1468
gen 1469
mp 1392 1419 1470
gen 1471
gen 1472
mp 87 1386 1473
intro 1474
+ 112 17
* 1476 5
= 1477 1
* 1 18
* 5 1476
= 1480 1
+ 1061 64
+ 911 961
= 1483 1
+ 70 64
+ 135 961
= 1486 350
spec 66 1 228
spec 65 5 1488
refl 1485
law 1490
subst 1487 64 59 1489 1491
+ 1 961
= 1483 1493
spec 65 17 1488
refl 1482
law 1496
subst 1494 1061 70 1495 1497
subst 1484 1485 77 1492 1498
* 5 113
+ 911 59
= 1500 1501
spec 74 1 228
spec 73 17 1503
spec 1502 5 1504
subst 1481 1482 77 1499 1505
* 1476 1
* 1 1476
= 1507 1508
spec 66 18 228
spec 1509 1 1510
subst 1478 1479 77 1506 1511
gen 1512
gen 1513
gen 1514
mp 81 1475 1515
intro 1516
* 17 799
* 17 154
+ 69 1519
= 1518 1520
imp 72 1521
all 1522
* 5 654
+ 59 1400
= 1524 1525
ind 72
* 17 656
= 1528 1
= 69 1
+ 59 0
+ 69 0
= 1532 1447
refl 1531
law 1534
subst 1533 0 1400 1414 1535
= 1 1532
add0 59
law 1538
subst 1537 1531 59 1539 1535
subst 1530 1531 1525 1536 1540
= 1528 70
refl 1524
law 1543
subst 1542 654 1 660 1544
subst 1529 59 1525 1541 1545
mp 1526 1527 1546
* 112 813
= 1548 1
* 17 9
s 18
* 112 1551
= 1552 1
+ 68 17
* 112 18
+ 1555 112
= 1556 1
+ 71 17
+ 1420 135
+ 1559 112
= 1560 1
+ 70 17
+ 69 1562
+ 135 112
+ 1420 1564
+ 1420 1
= 1565 1566
* 112 6
= 1 1568
mulS 17 1
law 1570
refl 1519
law 1572
subst 1569 1519 1562 1571 1573
refl 1563
law 1575
subst 1567 1562 1519 1574 1576
+ 1559 1
+ 1420 350
= 1578 1579
* 127 112
+ 1581 5
+ 1582 1
+ 1581 8
= 1583 1584
all 1585
spec 23 69 228
spec 1586 70 1587
spec 1580 17 1588
subst 1561 1563 1520 1577 1589
= 1556 614
refl 1554
law 1592
subst 1591 68 71 228 1593
subst 1557 1558 1520 1590 1594
mulS 17 8
law 1596
subst 1553 1554 1520 1595 1597
= 1548 267
addS 5 1
law 1600
refl 1518
law 1602
subst 1599 799 9 1601 1603
subst 1549 1550 1520 1598 1604
intro 1605
gen 1606
mp 1523 1547 1607
gen 1608
gen 1609
mp 75 1517 1610
intro 1611
* 154 5
= 1388 1613
imp 65 1614
all 1615
= 1394 48
ind 65
= 1400 1
subst 335 48 0 333 337
subst 1619 0 48 1620 1404
mp 1617 1618 1621
= 1436 1
= 1433 1
+ 64 5
* 6 17
= 1 1626
spec 62 1 228
spec 61 5 1628
refl 1613
law 1630
subst 1627 1613 1625 1629 1631
= 1433 42
refl 1431
law 1634
subst 1633 59 64 228 1635
subst 1624 1625 1613 1632 1636
subst 1623 1431 1613 1637 1439
intro 1638
gen 1639
mp 1616 1622 1640
gen 1641
mp 67 1612 1642
intro 1643
* 6 154
+ 1388 154
= 1645 1646
imp 61 1647
all 1648
* 154 0
+ 1394 0
= 1650 1651
ind 61
* 6 0
= 1654 1
+ 1400 0
= 1 1656
add0 1394
law 1658
refl 1651
law 1660
subst 1657 1651 1394 1659 1661
subst 397 1394 1651 1662 1407
mul0 154
law 1664
subst 1655 0 1651 1663 1665
mp 1652 1653 1666
* 162 6
= 1668 1
+ 58 6
* 162 5
+ 1671 162
= 1672 1
+ 60 6
+ 69 5
+ 1675 162
= 1676 1
+ 60 5
s 1678
+ 1675 17
s 1680
= 1681 1
+ 1431 1
s 1683
+ 1433 5
s 1685
= 1686 1
+ 1431 154
+ 1433 6
= 1689 801
refl 1688
law 1691
subst 1690 1431 1388 1442 1692
= 1 1689
addS 1431 1
law 1695
subst 1694 1688 1684 1696 1692
subst 1687 1688 1646 1693 1697
= 1681 154
+ 1675 1
+ 1447 5
= 1700 1701
+ 1420 5
+ 1703 1
+ 1566 5
= 1704 1705
all 1706
spec 29 59 228
spec 1707 1 1708
spec 1702 5 1709
refl 1679
law 1711
subst 1699 1678 1683 1710 1712
subst 1682 1684 1646 1698 1713
addS 60 5
law 1715
subst 1677 1679 1646 1714 1716
= 1672 805
refl 1670
law 1719
subst 1718 58 60 228 1720
subst 1673 1674 1646 1717 1721
mulS 6 1
law 1723
subst 1669 1670 1646 1722 1724
intro 1725
gen 1726
mp 1649 1667 1727
gen 1728
mp 63 1644 1729
intro 1730
* 51 154
= 1732 154
imp 56 1733
all 1734
* 51 0
= 1736 0
ind 56
mul0 51
law 1739
mp 1737 1738 1740
* 51 6
= 1742 1
+ 55 51
* 51 5
+ 1745 51
= 1746 1
+ 55 0
s 1748
+ 1745 0
s 1750
= 1751 1
s 55
s 1745
= 1754 154
refl 1753
law 1756
subst 1755 55 1 228 1757
= 1751 154
add0 55
law 1760
refl 1749
law 1762
subst 1759 1748 55 1761 1763
subst 1752 1753 154 1758 1764
addS 55 0
law 1766
subst 1747 1749 154 1765 1767
mulS 51 1
law 1769
subst 1743 1744 154 1768 1770
intro 1771
gen 1772
mp 1735 1741 1773
mp 57 1731 1774
intro 1775
= 475 1
+ 1394 1
+ 1400 5
= 1779 1
= 1779 13
refl 1778
law 1782
subst 1781 1394 0 1404 1783
subst 1780 2 1 1367 1784
mulS 1 0
law 1786
subst 1777 1778 1 1785 1787
gen 1788
mp 54 1776 1789
intro 1790
* 0 154
= 1792 0
imp 49 1793
all 1794
* 0 0
= 1796 0
ind 49
mul0 0
law 1799
mp 1797 1798 1800
* 0 6
= 1802 1
+ 48 0
+ 334 0
= 1805 1
add0 48
law 1807
subst 1806 48 0 228 1808
mulS 0 1
law 1810
subst 1803 1804 0 1809 1811
intro 1812
gen 1813
mp 1795 1801 1814
mp 50 1791 1815
intro 1816
= 113 25
= 112 17
imp 1818 1819
= 128 8
= 127 5
imp 1821 1822
all 1823
spec 40 17 228
spec 1824 5 1825
spec 1820 1 1826
= 602 1
+ 5 112
= 1829 1
spec 14 5 649
subst 1830 13 8 1831 228
= 113 614
spec 15 17 228
spec 1833 1 1834
subst 1828 42 8 1832 1835
mp 36 1827 1836
intro 1837
gen 1838
gen 1839
gen 1840
mp 47 1817 1841
intro 1842
+ 17 154
= 1844 799
imp 1845 37
imp 38 1846
all 1847
= 656 654
imp 1849 104
ind 38
subst 1357 654 1 660 228
subst 262 656 1 1852 822
intro 1853
mp 1850 1851 1854
s 25
= 1856 9
inj 25 8
law 1858
s 602
= 1860 1
+ 112 6
= 1862 1
subst 1863 799 9 1601 228
= 1 1862
addS 17 1
law 1866
refl 1844
law 1868
subst 1865 1844 1856 1867 1869
subst 1861 1844 9 1864 1870
mp 1857 1859 1871
mp 36 228 1872
intro 1873
intro 1874
gen 1875
mp 1848 1855 1876
gen 1877
gen 1878
mp 41 1843 1879
intro 1880
+ 112 18
= 1882 1
+ 1476 5
= 1884 1
+ 1309 1
+ 17 112
+ 1887 1
+ 17 113
= 1888 1889
spec 1295 17 1296
spec 1890 1 1891
= 1884 13
spec 1833 5 1834
refl 19
law 1895
subst 1893 18 1309 1894 1896
subst 1885 1886 31 1892 1897
= 1 1884
+ 1476 1
+ 112 25
= 1900 1901
= 1269 1253
all 1903
spec 23 17 228
spec 1904 5 1905
spec 1902 1 1906
subst 1899 19 20 1907 1896
subst 1883 19 31 1898 1908
gen 1909
gen 1910
gen 1911
mp 35 1881 1912
intro 1913
+ 17 13
+ 602 17
= 1 1916
spec 1904 1 1905
spec 1294 5 1918
refl 26
law 1920
subst 1917 26 1915 1919 1921
= 1882 113
refl 20
law 1924
subst 1923 8 13 833 1925
subst 1883 1915 26 1922 1926
subst 1885 20 26 1927 1907
gen 1928
gen 1929
gen 1930
mp 30 1914 1931
intro 1932
+ 18 154
+ 17 799
= 1934 1935
imp 21 1936
all 1937
+ 8 0
+ 5 654
= 1939 1940
ind 21
+ 18 0
= 1943 1
= 18 25
= 1 656
refl 654
law 1947
subst 1946 654 1 660 1948
refl 8
law 1950
subst 1945 1 654 1949 1951
add0 8
law 1953
subst 1944 8 1940 1952 1954
mp 1941 1942 1955
+ 1476 6
= 1957 1
s 19
s 1884
= 1960 1
s 20
s 1882
= 1963 1
+ 17 9
+ 112 1551
= 1966 113
= 1 813
subst 1968 799 9 1601 881
refl 1965
law 1970
subst 1967 9 799 1969 1971
= 1 1966
addS 17 8
law 1974
subst 1973 1965 1962 1975 1971
subst 1964 1965 1935 1972 1976
= 1960 154
refl 1959
law 1979
subst 1978 19 20 228 1980
subst 1961 1962 1935 1977 1981
addS 18 1
law 1983
subst 1958 1959 1935 1982 1984
intro 1985
gen 1986
mp 1938 1956 1987
gen 1988
gen 1989
mp 24 1933 1990
intro 1991
+ 154 5
= 799 1993
imp 14 1994
all 1995
= 654 2
ind 14
+ 0 5
= 1 1999
refl 2
law 2001
subst 2000 2 1 1367 2002
subst 1355 1 2 2003 660
mp 1997 1998 2004
= 1551 1
s 13
+ 6 17
= 1 2008
spec 11 1 228
spec 10 5 2010
refl 1993
law 2012
subst 2009 1993 2007 2011 2013
= 1551 154
refl 9
law 2016
subst 2015 8 13 228 2017
subst 2006 2007 1993 2014 2018
subst 814 9 1993 2019 1601
intro 2020
gen 2021
mp 1996 2005 2022
gen 2023
mp 16 1992 2024
intro 2025
+ 6 154
s 799
= 2027 2028
imp 10 2029
all 2030
+ 154 0
= 2032 655
ind 10
+ 6 0
= 2035 1
subst 765 1 654 1949 788
add0 154
law 2038
subst 2036 154 655 2037 2039
mp 2033 2034 2040
+ 162 6
= 2042 1
s 7
s 815
= 2045 1
s 9
s 1551
= 2048 154
refl 2047
law 2050
subst 2049 9 799 1969 2051
= 2045 154
refl 2044
law 2054
subst 2053 7 9 228 2055
subst 2046 2047 2028 2052 2056
addS 6 1
law 2058
subst 2043 2044 2028 2057 2059
intro 2060
gen 2061
mp 2031 2041 2062
gen 2063
mp 12 2026 2064
intro 2065
+ 0 154
= 2067 154
imp 3 2068
all 2069
+ 0 0
= 2071 0
ind 3
add0 0
law 2074
mp 2072 2073 2075
+ 0 6
= 2077 1
s 2
s 1999
= 2080 154
refl 2079
law 2082
subst 2081 2 1 228 2083
addS 0 1
law 2085
subst 2078 2079 154 2084 2086
intro 2087
gen 2088
mp 2070 2076 2089
mp 4 2066 2090"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) * n1) = (Nat.succ 0)) → False)) → False) → ((Nat.succ n0) = (Nat.succ 0))) → ((((Nat.succ n0) = (Nat.succ 0)) → ((∀ n1 : Nat, ((((Nat.succ n0) * n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) * n1) = (Nat.succ 0))) → ((Nat.succ n0) = (Nat.succ 0))) ∧ (((Nat.succ n0) = (Nat.succ 0)) → (∃ n1 : Nat, (((Nat.succ n0) * n1) = (Nat.succ 0)))))) :=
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
