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
  peanis_table% "v n0
s 0
z
= 1 2
bot
imp 3 4
all 5"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
+ 51 1
= 140 6
imp 141 89
all 142
imp 143 89
all 144
s 1
= 0 146
= 140 5
imp 148 89
all 149
imp 150 89
= 0 1
imp 152 89
imp 151 153
hyp
spec 138 0 155
spec 154 146 156
spec 144 1 155
mp 144 157 158
= 1 6
refl 146
law 161
subst 160 146 0 155 162
mp 147 159 163
intro 164
gen 165
intro 166
imp 92 144
spec 124 0 155
spec 168 1 169
spec 92 1 155
mp 92 170 171
gen 172
mp 145 167 173
intro 174
= 118 17
imp 176 89
all 177
imp 178 89
spec 130 5 155
= 8 17
imp 181 89
all 182
imp 183 89
s 102
+ 185 1
= 186 17
imp 187 89
all 188
imp 189 89
= 186 5
imp 191 89
all 192
imp 193 89
imp 98 194
imp 190 195
v n4
s 197
+ 198 1
= 199 17
imp 200 89
all 201
imp 202 89
= 199 5
imp 204 89
all 205
imp 206 89
imp 98 207
imp 203 208
all 209
spec 115 6 155
spec 210 1 211
spec 196 5 212
mp 135 213 155
= 1 5
spec 100 1 155
spec 99 5 216
= 1 17
refl 5
law 219
subst 218 5 1 155 220
mp 215 217 221
mp 184 214 222
mp 179 180 223
intro 224
intro 225
gen 226
gen 227
mp 139 175 228
intro 229
= 146 0
nz 1
law 232
+ 5 146
+ 5 0
= 234 235
+ 1 6
+ 1 0
= 237 238
= 6 0
imp 239 240
+ 1 117
= 242 13
= 117 5
imp 243 244
all 245
spec 46 146 155
spec 246 0 247
spec 241 5 248
+ 17 6
= 250 1
+ 117 5
= 252 1
+ 17 0
= 1 254
add0 5
law 256
refl 235
law 258
subst 255 235 5 257 259
subst 253 5 235 260 155
+ 51 13
= 1 252
+ 51 5
+ 264 1
+ 51 17
+ 266 5
= 267 1
+ 51 8
+ 51 18
= 270 140
= 25 42
spec 15 5 155
spec 272 1 273
refl 269
law 275
subst 271 8 13 274 276
+ 266 1
+ 51 25
= 278 279
= 265 269
all 281
spec 23 51 155
spec 282 5 283
spec 280 1 284
subst 268 269 262 277 285
= 252 13
= 117 1
+ 5 51
spec 272 51 273
+ 17 51
= 1 291
= 291 1
s 235
s 254
= 295 146
refl 294
law 297
subst 296 235 5 257 298
addS 5 0
law 300
subst 293 294 6 299 301
refl 289
law 303
subst 292 289 6 302 304
subst 288 289 264 290 305
refl 7
law 307
subst 287 6 264 306 308
subst 253 265 262 286 309
subst 263 7 262 310 308
+ 5 140
+ 17 264
= 313 1
+ 17 140
= 315 279
+ 102 8
+ 5 103
= 317 318
all 319
spec 34 5 155
spec 320 51 321
spec 316 1 322
subst 314 269 262 277 323
= 250 25
= 6 1
+ 1 51
spec 15 1 155
spec 14 51 328
= 1 289
= 289 1
s 238
= 294 146
add0 1
law 334
refl 332
law 336
subst 333 238 1 335 337
addS 1 0
law 339
subst 331 332 146 338 340
refl 327
law 342
subst 330 327 146 341 343
subst 326 327 140 329 344
refl 234
law 346
subst 325 146 140 345 347
subst 251 312 262 324 348
subst 251 262 7 311 349
subst 251 7 235 261 350
mp 236 249 351
mp 231 233 352
mp 89 155 353
intro 354
gen 355
mp 128 155 356
intro 357
dne 358
intro 359
gen 360
mp 131 230 361
intro 362
= 186 117
imp 364 89
all 365
imp 366 89
spec 365 1 155
+ 185 5
= 369 146
+ 102 5
= 1 371
refl 25
law 373
subst 372 25 5 155 374
subst 218 5 25 375 220
= 369 1
+ 51 42
s 25
s 371
= 1 380
= 380 1
+ 42 51
+ 5 102
+ 384 51
= 385 1
+ 1 266
= 312 269
spec 34 1 155
spec 33 51 389
spec 388 17 390
+ 1 291
+ 102 51
+ 5 393
= 394 8
+ 1 102
= 103 396
spec 15 17 155
spec 397 51 398
refl 392
law 400
subst 395 291 266 399 401
+ 384 1
= 403 318
spec 23 1 155
spec 22 17 405
spec 404 51 406
subst 386 392 387 402 407
subst 386 387 378 391 408
s 42
= 1 385
+ 42 0
s 412
+ 384 0
s 414
= 415 146
add0 42
law 417
refl 413
law 419
subst 416 412 42 418 420
addS 42 0
law 422
subst 386 413 410 421 423
refl 383
law 425
subst 411 383 410 424 426
= 380 146
spec 397 1 398
refl 379
law 430
subst 428 25 42 429 431
subst 382 410 383 427 432
subst 382 383 378 409 433
subst 381 379 378 434 431
+ 51 102
+ 436 5
= 437 1
+ 51 371
= 439 140
refl 279
law 441
subst 440 25 42 429 442
+ 436 1
+ 51 103
= 444 445
spec 282 17 283
spec 446 1 447
subst 438 279 378 443 448
= 369 13
= 185 1
= 1 393
= 393 1
+ 102 0
s 454
= 455 146
add0 17
law 457
refl 295
law 459
subst 456 254 17 458 460
addS 17 0
law 462
subst 453 295 117 461 463
refl 291
law 465
subst 452 291 117 464 466
subst 451 291 266 399 467
refl 118
law 469
subst 450 117 266 468 470
subst 377 278 378 449 471
subst 377 378 379 435 472
subst 370 25 5 376 473
mp 119 368 474
intro 475
mp 367 155 476
intro 477
gen 478
mp 97 155 479
intro 480
dne 481
intro 482
gen 483
gen 484
mp 125 363 485
intro 486
+ 197 1
= 488 17
imp 489 89
all 490
imp 491 89
v n5
+ 493 1
= 494 102
imp 495 89
all 496
imp 497 89
+ 197 8
= 499 17
spec 496 8 155
+ 493 18
= 502 1
= 1 102
+ 197 5
= 1 505
refl 103
law 507
subst 506 103 17 155 508
refl 17
law 510
subst 504 17 103 509 511
= 502 13
= 1 197
+ 493 17
= 1 515
refl 505
law 517
subst 516 505 102 155 518
refl 102
law 520
subst 514 102 505 519 521
+ 5 197
+ 1 523
+ 505 1
+ 515 5
= 1 526
= 526 1
+ 523 1
+ 17 493
+ 530 5
= 531 1
+ 1 197
+ 5 533
spec 320 1 321
spec 32 197 535
+ 5 488
+ 493 5
+ 17 538
= 539 25
+ 1 493
= 494 541
spec 15 197 155
spec 542 1 543
refl 537
law 545
subst 540 488 533 544 546
+ 530 1
+ 17 494
= 548 549
+ 371 1
= 551 317
all 552
spec 23 5 155
spec 553 197 554
spec 550 1 555
subst 532 537 534 547 556
subst 532 534 524 536 557
= 526 13
spec 542 5 543
refl 525
law 561
subst 559 505 523 560 562
subst 528 529 524 558 563
subst 527 525 524 564 562
+ 197 13
+ 5 17
+ 493 567
= 568 1
+ 1 505
+ 5 515
= 571 8
refl 570
law 573
subst 572 505 523 560 574
+ 493 8
+ 5 494
= 576 577
v n6
+ 579 8
+ 579 1
+ 5 581
= 580 582
all 583
spec 34 197 155
spec 584 1 585
spec 578 5 586
subst 569 570 524 575 587
= 502 494
refl 499
law 590
subst 589 8 13 274 591
subst 503 566 524 588 592
subst 503 524 525 565 593
subst 513 505 102 522 594
subst 503 103 17 512 595
mp 500 501 596
intro 597
mp 498 155 598
intro 599
gen 600
mp 106 155 601
intro 602
dne 603
mp 492 155 604
intro 605
gen 606
mp 106 155 607
intro 608
dne 609
intro 610
intro 611
gen 612
gen 613
gen 614
mp 116 487 615
intro 616
= 235 1
spec 96 0 155
= 254 1
subst 620 5 1 155 257
mp 618 619 621
intro 622
intro 623
gen 624
gen 625
mp 101 617 626
intro 627
spec 90 1 155
spec 3 1 155
mp 3 629 630
intro 631
gen 632
mp 93 628 633
intro 634
* 69 146
* 5 146
* 17 637
= 636 638
imp 84 639
all 640
* 59 0
* 1 0
* 5 643
= 642 644
ind 84
* 69 0
= 647 1
* 5 0
* 17 0
= 650 70
= 1 649
mul0 1
law 653
refl 643
law 655
subst 652 643 0 654 656
refl 649
law 658
subst 651 0 643 657 659
= 1 650
mul0 5
law 662
subst 661 649 0 663 659
subst 152 649 644 660 664
mul0 59
law 666
subst 648 0 644 665 667
mp 645 646 668
* 102 17
* 670 6
= 671 1
+ 82 69
* 670 5
+ 674 670
= 675 1
+ 83 69
* 102 69
+ 678 670
= 679 1
+ 59 5
* 17 681
+ 69 17
* 102 683
* 102 1
= 684 685
* 17 6
= 1 687
mulS 5 1
law 689
refl 637
law 691
subst 688 637 681 690 692
refl 682
law 694
subst 686 681 637 693 695
= 1 684
+ 69 1
* 102 698
+ 678 685
= 699 700
* 197 8
* 197 5
* 197 1
+ 703 704
= 702 705
all 706
spec 74 17 155
spec 707 59 708
spec 701 5 709
subst 697 682 677 710 695
subst 680 682 638 696 711
+ 1 670
= 675 713
refl 673
law 715
subst 714 82 83 155 716
subst 676 677 638 712 717
mulS 69 1
law 719
subst 672 673 638 718 720
intro 721
gen 722
mp 641 669 723
gen 724
gen 725
mp 87 635 726
intro 727
+ 102 17
* 729 5
= 730 1
* 1 18
* 5 729
= 733 1
* 1 17
+ 735 64
* 5 102
* 5 17
+ 737 738
= 739 1
+ 70 64
* 102 5
+ 742 738
+ 742 1
= 743 744
spec 66 1 155
spec 65 5 746
refl 741
law 748
subst 745 64 59 747 749
+ 1 738
= 739 751
spec 65 17 746
refl 736
law 754
subst 752 735 70 753 755
subst 740 741 77 750 756
* 5 103
+ 737 59
= 758 759
spec 74 1 155
spec 73 17 761
spec 760 5 762
subst 734 736 77 757 763
* 729 1
* 1 729
= 765 766
spec 66 18 155
spec 767 1 768
subst 731 732 77 764 769
gen 770
gen 771
gen 772
mp 81 728 773
intro 774
* 17 234
* 17 146
+ 69 777
= 776 778
imp 72 779
all 780
* 5 238
+ 59 649
= 782 783
ind 72
* 17 235
= 786 1
= 69 1
+ 59 0
+ 69 0
= 790 698
refl 789
law 792
subst 791 0 649 664 793
= 1 790
add0 59
law 796
subst 795 789 59 797 793
subst 788 789 783 794 798
= 786 70
refl 782
law 801
subst 800 238 1 335 802
subst 787 59 783 799 803
mp 784 785 804
* 102 250
= 806 1
* 17 9
s 18
* 102 809
= 810 1
+ 68 17
* 102 18
+ 813 102
= 814 1
+ 71 17
+ 670 742
+ 817 102
= 818 1
+ 70 17
+ 69 820
+ 742 102
+ 670 822
+ 670 1
= 823 824
* 102 6
= 1 826
mulS 17 1
law 828
refl 777
law 830
subst 827 777 820 829 831
refl 821
law 833
subst 825 820 777 832 834
+ 817 1
+ 670 744
= 836 837
* 197 102
+ 839 5
+ 840 1
+ 839 8
= 841 842
all 843
spec 23 69 155
spec 844 70 845
spec 838 17 846
subst 819 821 778 835 847
= 814 396
refl 812
law 850
subst 849 68 71 155 851
subst 815 816 778 848 852
mulS 17 8
law 854
subst 811 812 778 853 855
= 806 685
addS 5 1
law 858
refl 776
law 860
subst 857 234 9 859 861
subst 807 808 778 856 862
intro 863
gen 864
mp 781 805 865
gen 866
gen 867
mp 75 775 868
intro 869
* 146 5
= 637 871
imp 65 872
all 873
= 643 48
ind 65
= 649 1
* 0 5
= 1 878
spec 49 1 155
refl 48
law 881
subst 879 48 0 880 882
subst 877 0 48 883 654
mp 875 876 884
= 687 1
= 683 1
+ 64 5
* 6 17
= 1 889
spec 62 1 155
spec 61 5 891
refl 871
law 893
subst 890 871 888 892 894
= 683 42
refl 681
law 897
subst 896 59 64 155 898
subst 887 888 871 895 899
subst 886 681 871 900 690
intro 901
gen 902
mp 874 885 903
gen 904
mp 67 870 905
intro 906
* 6 146
+ 637 146
= 908 909
imp 61 910
all 911
* 146 0
+ 643 0
= 913 914
ind 61
* 6 0
= 917 1
+ 649 0
= 1 919
add0 643
law 921
refl 914
law 923
subst 920 914 643 922 924
subst 152 643 914 925 657
mul0 146
law 927
subst 918 0 914 926 928
mp 915 916 929
* 117 6
= 931 1
+ 58 6
* 117 5
+ 934 117
= 935 1
+ 60 6
+ 69 5
+ 938 117
= 939 1
+ 60 5
s 941
+ 938 17
s 943
= 944 1
+ 681 1
s 946
+ 683 5
s 948
= 949 1
+ 681 146
+ 683 6
= 952 237
refl 951
law 954
subst 953 681 637 693 955
= 1 952
addS 681 1
law 958
subst 957 951 947 959 955
subst 950 951 909 956 960
= 944 146
+ 938 1
+ 698 5
= 963 964
+ 670 5
+ 966 1
+ 824 5
= 967 968
all 969
spec 29 59 155
spec 970 1 971
spec 965 5 972
refl 942
law 974
subst 962 941 946 973 975
subst 945 947 909 961 976
addS 60 5
law 978
subst 940 942 909 977 979
= 935 242
refl 933
law 982
subst 981 58 60 155 983
subst 936 937 909 980 984
mulS 6 1
law 986
subst 932 933 909 985 987
intro 988
gen 989
mp 912 930 990
gen 991
mp 63 907 992
intro 993
* 51 146
= 995 146
imp 56 996
all 997
* 51 0
= 999 0
ind 56
mul0 51
law 1002
mp 1000 1001 1003
* 51 6
= 1005 1
+ 55 51
* 51 5
+ 1008 51
= 1009 1
+ 55 0
s 1011
+ 1008 0
s 1013
= 1014 1
s 55
s 1008
= 1017 146
refl 1016
law 1019
subst 1018 55 1 155 1020
= 1014 146
add0 55
law 1023
refl 1012
law 1025
subst 1022 1011 55 1024 1026
subst 1015 1016 146 1021 1027
addS 55 0
law 1029
subst 1010 1012 146 1028 1030
mulS 51 1
law 1032
subst 1006 1007 146 1031 1033
intro 1034
gen 1035
mp 998 1004 1036
mp 57 994 1037
intro 1038
* 5 51
= 1040 1
+ 643 1
+ 649 5
= 1043 1
= 1043 13
refl 1042
law 1046
subst 1045 643 0 654 1047
subst 1044 2 1 630 1048
mulS 1 0
law 1050
subst 1041 1042 1 1049 1051
gen 1052
mp 54 1039 1053
intro 1054
* 0 146
= 1056 0
imp 49 1057
all 1058
* 0 0
= 1060 0
ind 49
mul0 0
law 1063
mp 1061 1062 1064
* 0 6
= 1066 1
+ 48 0
+ 878 0
= 1069 1
add0 48
law 1071
subst 1070 48 0 155 1072
mulS 0 1
law 1074
subst 1067 1068 0 1073 1075
intro 1076
gen 1077
mp 1059 1065 1078
mp 50 1055 1079
intro 1080
= 103 25
= 102 17
imp 1082 1083
= 488 8
= 197 5
imp 1085 1086
all 1087
spec 40 17 155
spec 1088 5 1089
spec 1084 1 1090
= 371 1
= 384 1
spec 14 5 328
subst 1093 13 8 1094 155
subst 1092 42 8 1095 429
mp 36 1091 1096
intro 1097
gen 1098
gen 1099
gen 1100
mp 47 1081 1101
intro 1102
+ 17 146
= 1104 234
imp 1105 37
imp 38 1106
all 1107
= 235 238
imp 1109 94
ind 38
= 17 1
subst 620 238 1 335 155
subst 1112 235 1 1113 260
intro 1114
mp 1110 1111 1115
= 379 9
inj 25 8
law 1118
+ 102 6
= 1120 1
subst 1121 234 9 859 155
= 1 1120
addS 17 1
law 1124
refl 1104
law 1126
subst 1123 1104 379 1125 1127
subst 382 1104 9 1122 1128
mp 1117 1119 1129
mp 36 155 1130
intro 1131
intro 1132
gen 1133
mp 1108 1116 1134
gen 1135
gen 1136
mp 41 1103 1137
intro 1138
+ 102 18
= 1140 1
+ 729 5
= 1142 1
+ 567 1
+ 17 102
+ 1145 1
+ 17 103
= 1146 1147
spec 553 17 554
spec 1148 1 1149
= 1142 13
spec 397 5 398
refl 19
law 1153
subst 1151 18 567 1152 1154
subst 1143 1144 31 1150 1155
= 1 1142
+ 729 1
+ 102 25
= 1158 1159
= 525 499
all 1161
spec 23 17 155
spec 1162 5 1163
spec 1160 1 1164
subst 1157 19 20 1165 1154
subst 1141 19 31 1156 1166
gen 1167
gen 1168
gen 1169
mp 35 1139 1170
intro 1171
+ 17 13
+ 371 17
= 1 1174
spec 1162 1 1163
spec 552 5 1176
refl 26
law 1178
subst 1175 26 1173 1177 1179
= 1140 103
refl 20
law 1182
subst 1181 8 13 274 1183
subst 1141 1173 26 1180 1184
subst 1143 20 26 1185 1165
gen 1186
gen 1187
gen 1188
mp 30 1172 1189
intro 1190
+ 18 146
+ 17 234
= 1192 1193
imp 21 1194
all 1195
+ 8 0
+ 5 238
= 1197 1198
ind 21
+ 18 0
= 1201 1
= 18 25
= 1 235
refl 238
law 1205
subst 1204 238 1 335 1206
refl 8
law 1208
subst 1203 1 238 1207 1209
add0 8
law 1211
subst 1202 8 1198 1210 1212
mp 1199 1200 1213
+ 729 6
= 1215 1
s 19
s 1142
= 1218 1
s 20
s 1140
= 1221 1
+ 17 9
+ 102 809
= 1224 103
= 1 250
subst 1226 234 9 859 347
refl 1223
law 1228
subst 1225 9 234 1227 1229
= 1 1224
addS 17 8
law 1232
subst 1231 1223 1220 1233 1229
subst 1222 1223 1193 1230 1234
= 1218 146
refl 1217
law 1237
subst 1236 19 20 155 1238
subst 1219 1220 1193 1235 1239
addS 18 1
law 1241
subst 1216 1217 1193 1240 1242
intro 1243
gen 1244
mp 1196 1214 1245
gen 1246
gen 1247
mp 24 1191 1248
intro 1249
+ 146 5
= 234 1251
imp 14 1252
all 1253
= 238 2
ind 14
+ 0 5
= 1 1257
refl 2
law 1259
subst 1258 2 1 630 1260
subst 618 1 2 1261 335
mp 1255 1256 1262
= 809 1
s 13
+ 6 17
= 1 1266
spec 11 1 155
spec 10 5 1268
refl 1251
law 1270
subst 1267 1251 1265 1269 1271
= 809 146
refl 9
law 1274
subst 1273 8 13 155 1275
subst 1264 1265 1251 1272 1276
subst 251 9 1251 1277 859
intro 1278
gen 1279
mp 1254 1263 1280
gen 1281
mp 16 1250 1282
intro 1283
+ 6 146
s 234
= 1285 1286
imp 10 1287
all 1288
+ 146 0
= 1290 332
ind 10
+ 6 0
= 1293 1
= 6 146
subst 1295 1 238 1207 162
add0 146
law 1297
subst 1294 146 332 1296 1298
mp 1291 1292 1299
+ 117 6
= 1301 1
s 7
s 252
= 1304 1
s 9
s 809
= 1307 146
refl 1306
law 1309
subst 1308 9 234 1227 1310
= 1304 146
refl 1303
law 1313
subst 1312 7 9 155 1314
subst 1305 1306 1286 1311 1315
addS 6 1
law 1317
subst 1302 1303 1286 1316 1318
intro 1319
gen 1320
mp 1289 1300 1321
gen 1322
mp 12 1284 1323
intro 1324
+ 0 146
= 1326 146
imp 3 1327
all 1328
+ 0 0
= 1330 0
ind 3
add0 0
law 1333
mp 1331 1332 1334
+ 0 6
= 1336 1
s 2
s 1257
= 1339 146
refl 1338
law 1341
subst 1340 2 1 155 1342
addS 0 1
law 1344
subst 1337 1338 146 1343 1345
intro 1346
gen 1347
mp 1329 1335 1348
mp 4 1325 1349"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) :=
  exportedNegative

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
