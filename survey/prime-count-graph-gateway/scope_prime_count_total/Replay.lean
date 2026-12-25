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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
all 140"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
= 169 0
imp 232 89
all 233
imp 234 89
* 168 112
s 236
= 7 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 5
= 127 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
s 51
+ 251 1
= 252 17
imp 253 89
all 254
imp 255 89
= 59 112
imp 257 89
all 258
imp 259 89
= 1 51
imp 261 89
= 1 17
imp 262 263
imp 260 264
all 265
imp 266 89
imp 256 267
imp 268 89
s 6
+ 270 1
s 168
* 272 112
s 273
= 271 274
imp 275 89
all 276
imp 277 89
* 1 274
+ 279 6
= 127 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
imp 269 287
imp 269 89
= 7 274
imp 290 89
all 291
imp 292 89
+ 279 5
= 127 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 289 301
imp 302 89
imp 288 303
imp 304 89
imp 250 305
imp 235 306
all 307
all 308
imp 231 89
imp 309 310
imp 311 89
imp 312 89
imp 231 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 318 89
all 319
imp 320 89
= 216 6
imp 322 89
all 323
imp 324 89
all 325
= 216 17
imp 327 89
all 328
imp 329 89
= 216 5
imp 331 89
all 332
imp 333 89
= 216 69
imp 335 89
all 336
imp 337 89
imp 334 338
imp 330 339
all 340
all 341
* 112 1
= 343 17
imp 344 89
all 345
imp 346 89
= 343 69
imp 348 89
all 349
imp 350 89
imp 347 351
all 352
all 353
all 354
imp 173 108
all 356
all 357
= 25 69
imp 359 89
all 360
imp 361 89
imp 334 362
all 363
all 364
= 8 112
imp 366 89
all 367
imp 368 89
= 59 17
imp 370 89
all 371
imp 372 89
imp 369 373
imp 334 374
all 375
imp 121 89
imp 376 377
imp 378 89
imp 379 89
imp 334 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
s 112
= 7 388
imp 389 89
all 390
imp 391 89
* 388 1
+ 393 5
= 394 17
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
all 402
imp 403 89
all 404
all 405
* 237 1
+ 407 5
= 408 127
imp 409 89
all 410
imp 411 89
imp 412 89
imp 241 413
imp 414 89
imp 415 250
all 416
all 417
all 418
all 419
imp 250 89
all 421
imp 422 89
all 423
all 424
all 425
imp 334 197
all 427
* 5 5
* 5 429
s 430
= 58 431
imp 432 89
all 433
imp 434 89
imp 334 435
all 436
* 112 17
* 438 59
* 148 70
= 439 440
all 441
all 442
all 443
all 444
= 216 127
imp 446 89
all 447
imp 448 89
= 8 127
imp 450 89
all 451
imp 452 89
v n5
= 59 454
imp 455 89
all 456
imp 457 89
imp 453 458
imp 334 459
all 460
= 25 112
imp 462 89
all 463
imp 464 89
= 7 17
imp 466 89
all 467
imp 468 89
* 168 454
s 470
* 471 5
* 388 454
s 473
* 474 1
s 475
= 472 476
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 469 483
imp 465 484
imp 461 485
imp 449 486
all 487
all 488
all 489
all 490
s 70
* 5 492
+ 493 1
* 17 494
s 495
s 69
* 497 492
= 496 498
all 499
all 500
all 501
imp 204 260
imp 334 503
all 504
= 7 112
imp 506 89
all 507
imp 508 89
* 6 127
s 510
* 511 1
* 388 127
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 330 526
all 527
all 528
s 393
+ 438 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 388
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 169 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 454 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 454 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 216 112
imp 576 89
all 577
imp 578 89
= 59 127
imp 580 89
all 581
imp 582 89
imp 369 583
imp 334 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 169 454
imp 594 89
all 595
imp 596 89
v n6
* 168 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 112 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 369 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 250 453
all 639
all 640
all 641
all 642
imp 200 469
all 644
all 645
s 127
+ 647 1
s 454
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 112
= 655 454
* 647 1
+ 657 17
= 658 454
imp 659 204
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 169 388
imp 669 89
all 670
imp 671 89
+ 393 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 394 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 392 685
imp 686 89
imp 687 104
imp 680 688
all 689
all 690
all 691
all 692
imp 250 415
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 454 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 104
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 128 5
imp 718 89
all 719
imp 720 89
* 168 127
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 112 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 376 744
imp 334 745
all 746
all 747
all 748
all 749
+ 388 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 112
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 169 598
imp 766 89
all 767
imp 768 89
* 168 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 250
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 168 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 169 112
imp 823 89
all 824
imp 825 89
= 454 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 306
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 231 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 169 859
imp 860 89
all 861
imp 862 89
imp 863 306
all 864
all 865
s 647
* 867 5
s 868
= 751 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 112
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 866 883
imp 884 89
imp 885 89
imp 231 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 289 894
imp 858 895
all 896
all 897
s 388
+ 899 1
= 900 869
imp 901 89
all 902
imp 903 89
+ 874 388
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 89
imp 866 913
imp 914 89
imp 915 89
imp 231 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 269 924
imp 858 925
all 926
all 927
imp 858 89
all 929
imp 930 89
imp 894 89
all 932
imp 933 89
imp 931 934
all 935
= 751 218
imp 937 89
all 938
imp 939 89
+ 223 112
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 309 949
imp 950 89
imp 951 89
imp 231 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
ind 931
hyp
spec 961 0 965
mp 321 966 965
intro 967
mp 963 964 968
s 605
= 169 970
imp 971 89
all 972
imp 973 89
imp 974 306
all 975
all 976
s 649
* 978 5
s 979
= 751 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 977 994
imp 995 89
imp 996 89
imp 231 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
spec 1006 1 965
= 169 605
imp 1010 89
all 1011
imp 1012 89
imp 1013 306
all 1014
all 1015
* 649 5
s 1017
= 751 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 112
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
imp 1016 1032
imp 1033 89
imp 1034 89
imp 231 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
= 252 112
imp 1044 89
all 1045
imp 1046 89
= 1 112
imp 262 1048
imp 583 1049
all 1050
imp 1051 89
imp 1047 1052
imp 1053 89
imp 1054 89
imp 1055 1005
imp 1043 1056
spec 897 5 965
spec 1057 1 1058
mp 858 1059 965
mp 289 1060 965
mp 894 1009 1061
intro 1062
mp 1008 965 1063
intro 1064
spec 1006 193 965
= 900 980
imp 1067 89
all 1068
imp 1069 89
+ 985 388
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
imp 1078 89
imp 977 1079
imp 1080 89
imp 1081 89
imp 231 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1054 1090
imp 1043 1091
spec 927 5 965
spec 1092 1 1093
mp 858 1094 965
mp 269 1095 965
mp 924 1066 1096
intro 1097
mp 1008 965 1098
intro 1099
mp 289 1065 1100
intro 1101
dne 1102
mp 1008 965 1103
intro 1104
gen 1105
mp 930 965 1106
intro 1107
dne 1108
intro 1109
gen 1110
mp 936 969 1111
intro 1112
+ 867 1
= 1114 980
imp 1115 89
all 1116
imp 1117 89
+ 985 647
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 89
imp 977 1127
imp 1128 89
imp 1129 89
imp 231 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
s 776
= 169 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 306
all 1144
all 1145
+ 978 1
s 859
* 1148 5
s 1149
= 1147 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 649
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1146 1164
imp 1165 89
imp 1166 89
imp 231 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
= 7 471
imp 1176 89
all 1177
imp 1178 89
* 1 471
+ 1180 5
= 598 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 250
imp 1143 1189
all 1190
all 1191
imp 1192 89
imp 1163 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
s 970
* 1201 5
s 1202
= 751 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 112
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
s 809
= 169 1217
imp 1218 89
all 1219
imp 1220 89
imp 614 250
imp 1221 1222
all 1223
all 1224
imp 1225 89
imp 1216 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
= 809 778
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 775 1239
imp 1240 89
imp 1241 250
imp 769 1242
all 1243
all 1244
imp 1245 89
imp 765 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
all 1254
all 1255
spec 801 5 965
spec 1256 1 1257
spec 799 388 1258
spec 1234 168 1259
imp 1221 306
all 1261
all 1262
+ 1148 1
= 1264 1203
imp 1265 89
all 1266
imp 1267 89
+ 1208 859
= 17 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1276 89
imp 1263 1277
imp 1278 89
imp 1279 89
imp 231 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
v n10
s 1289
= 169 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 306
all 1295
all 1296
+ 1201 1
s 1139
* 1299 5
s 1300
= 1298 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 970
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1297 1315
imp 1316 89
imp 1317 89
imp 231 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
= 252 598
imp 1327 89
all 1328
imp 1329 89
= 59 605
imp 1331 89
all 1332
imp 1333 89
= 1 598
imp 262 1335
imp 1334 1336
all 1337
imp 1338 89
imp 1330 1339
imp 1340 89
imp 1341 1163
imp 1341 89
+ 649 1
= 1344 1150
imp 1345 89
all 1346
imp 1347 89
+ 1155 454
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1343 1356
imp 1357 89
imp 1342 1358
imp 1359 89
= 112 224
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 222 1365
imp 1366 89
= 454 243
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 241 1372
imp 1373 89
= 454 280
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 278 1379
imp 1380 89
imp 269 1381
= 454 294
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 293 1387
imp 1388 89
imp 289 1389
imp 1390 89
imp 1382 1391
imp 1392 89
imp 1374 1393
imp 1221 1394
all 1395
all 1396
= 112 1269
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1268 1402
imp 1403 89
imp 1404 89
imp 1397 1405
imp 1406 89
imp 1407 89
imp 1367 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
spec 1324 5 965
spec 1411 1 965
* 51 112
s 1416
= 216 1417
imp 1418 89
all 1419
imp 1420 89
* 1 1417
+ 1422 0
= 127 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
= 216 859
imp 1431 89
all 1432
imp 1433 89
= 216 970
imp 1435 89
all 1436
imp 1437 89
* 51 127
s 1439
= 7 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 5
= 454 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
* 51 17
s 1454
= 7 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 5
= 112 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1453 1468
imp 1438 1469
spec 1191 0 965
spec 1470 0 1471
spec 325 454 965
mp 1434 1472 1473
mp 1430 1474 965
mp 231 965 1475
= 5 605
imp 1477 89
= 169 776
imp 1479 89
all 1480
imp 1481 89
* 272 454
s 1483
= 271 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 6
= 598 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
+ 272 1
= 1498 1139
imp 1499 89
all 1500
imp 1501 89
= 900 1217
imp 1503 89
all 1504
imp 1505 89
* 899 598
s 1507
= 7 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 5
= 605 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
* 899 127
s 1522
= 7 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 5
= 454 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1521 1536
imp 1506 1537
imp 785 1188
imp 1294 1539
all 1540
spec 1541 6 965
spec 1538 193 1542
= 751 5
imp 1544 89
all 1545
imp 1546 89
= 900 6
imp 1548 89
all 1549
imp 1550 89
imp 1547 1551
spec 175 6 965
spec 1552 605 1553
mp 1482 1554 965
mp 1502 1543 1555
imp 269 1497
= 7 1484
imp 1558 89
all 1559
imp 1560 89
+ 1489 5
= 598 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 289 1569
imp 1570 89
imp 1557 1571
= 751 809
imp 1573 89
all 1574
imp 1575 89
* 388 598
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 605 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
= 271 1508
imp 1592 89
all 1593
imp 1594 89
+ 1513 6
= 605 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1595 1601
imp 1602 89
imp 1054 1603
imp 1055 1521
imp 1605 89
imp 1604 1606
imp 1607 89
imp 1591 1608
imp 1576 1609
= 169 1289
imp 1611 89
all 1612
imp 1613 89
* 272 605
s 1615
= 271 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 6
= 776 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 269 1629
= 7 1616
imp 1631 89
all 1632
imp 1633 89
+ 1621 5
= 776 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 289 1642
imp 1643 89
imp 1630 1644
imp 1645 89
imp 785 1646
imp 1614 1647
all 1648
spec 1649 5 965
spec 1610 1 1650
mp 1482 1651 965
all 1541
v n11
s 1654
= 169 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 819
all 1660
all 1661
= 751 1217
imp 1663 89
all 1664
imp 1665 89
imp 710 1591
imp 1666 1667
imp 1662 1668
v n12
s 1670
= 169 1671
imp 1672 89
all 1673
imp 1674 89
* 168 809
s 1676
= 7 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 5
= 1289 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 785
imp 1675 1691
all 1692
all 1693
imp 1188 785
imp 1294 1695
imp 1694 1696
all 1697
* 168 1289
s 1699
= 7 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 5
= 1654 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 818
imp 597 1714
all 1715
all 1716
imp 614 818
imp 826 1718
imp 1717 1719
all 1720
all 1721
* 168 1654
s 1723
= 7 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 5
= 1670 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
= 1289 607
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 604 1742
imp 1743 89
imp 1737 1744
imp 597 1745
all 1746
all 1747
= 776 729
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 727 1753
imp 1754 89
imp 1755 1690
imp 826 1756
imp 1748 1757
all 1758
all 1759
all 1760
* 168 1670
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
v n13
* 1 1763
+ 1769 5
= 1768 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1767 1775
imp 1776 89
imp 1777 614
imp 597 1778
all 1779
all 1780
imp 833 1713
imp 826 1782
imp 1781 1783
all 1784
all 1785
all 1786
all 1787
v n14
= 1789 811
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 808 1794
imp 1795 89
imp 1796 614
imp 597 1797
all 1798
all 1799
= 1670 607
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 604 1805
imp 1806 89
imp 833 1807
imp 826 1808
imp 1800 1809
all 1810
all 1811
all 1812
all 1813
all 1814
spec 842 454 965
spec 1815 127 1816
spec 1788 112 1817
spec 1761 17 1818
spec 1722 970 1819
spec 1698 5 1820
spec 1669 1 1821
mp 1653 1822 965
mp 1143 1823 965
mp 250 1824 965
mp 1188 1652 1825
mp 1557 965 965
intro 1827
intro 1828
mp 1572 1826 1829
intro 1830
dne 1831
mp 269 1832 965
mp 1497 1556 1833
intro 1834
mp 288 965 1835
spec 1538 1 1542
mp 1502 1837 1555
mp 1570 965 965
intro 1839
intro 1840
mp 1572 1826 1841
intro 1842
dne 1843
mp 289 1844 965
mp 1569 1838 1845
intro 1846
mp 302 1836 1847
intro 1848
intro 1849
= 25 776
imp 1851 89
all 1852
imp 1853 89
= 17 1
imp 1855 89
imp 1856 1547
imp 121 1857
spec 210 5 965
spec 1858 605 1859
= 751 6
imp 1861 89
all 1862
imp 1863 89
imp 1864 121
spec 357 5 965
spec 1865 605 1866
mp 1143 1867 965
mp 1854 1860 1868
mp 1478 1869 965
mp 1482 1850 1870
mp 305 965 1871
intro 1872
= 252 5
imp 1874 89
all 1875
imp 1876 89
= 1 5
imp 262 1878
imp 373 1879
all 1880
imp 1881 89
imp 1877 1882
imp 1883 89
* 270 127
s 1885
= 1498 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 168
= 454 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1884 1899
imp 1884 89
= 169 1886
imp 1902 89
all 1903
imp 1904 89
+ 1891 17
= 454 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1901 1913
imp 1914 89
imp 1900 1915
imp 1916 89
refl 5
law 1918
subst 263 5 605 965 1919
= 252 809
imp 1921 89
all 1922
imp 1923 89
= 59 1289
imp 1925 89
all 1926
imp 1927 89
= 1 809
imp 262 1929
imp 1928 1930
all 1931
imp 1932 89
imp 1924 1933
imp 1934 89
s 1217
* 1936 127
s 1937
= 271 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 6
= 454 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1935 1951
imp 1935 89
= 7 1938
imp 1954 89
all 1955
imp 1956 89
+ 1943 5
= 454 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1953 1965
imp 1966 89
imp 1952 1967
imp 1968 89
* 1139 112
s 1970
= 7 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 5
= 127 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
+ 970 1
= 1985 1971
imp 1986 89
all 1987
imp 1988 89
+ 1976 605
= 127 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
+ 1139 1
* 1217 127
s 1999
= 1998 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 776
= 454 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
= 7 2000
imp 2014 89
all 2015
imp 2016 89
+ 2005 5
= 454 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
= 605 1
imp 2025 2026
imp 2013 2027
* 1290 454
s 2029
= 169 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 17
= 598 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
= 7 2030
imp 2044 89
all 2045
imp 2046 89
+ 2035 5
= 598 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 104
imp 2043 2056
all 2057
= 169 1578
imp 2059 89
all 2060
imp 2061 89
+ 1583 17
= 605 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 1591 104
imp 2070 2071
all 2072
all 2073
= 776 548
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 546 2079
imp 2080 89
= 776 703
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 702 2086
imp 2087 89
imp 2088 104
imp 2081 2089
all 2090
all 2091
all 2092
spec 716 112 965
spec 2093 17 2094
spec 2074 605 2095
spec 2058 598 2096
spec 2028 1 2097
* 1139 454
s 2099
= 1985 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 605
= 598 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
= 1998 1139
imp 2114 89
all 2115
imp 2116 89
+ 1217 1
= 2118 1217
imp 2119 89
all 2120
imp 2121 89
* 1217 598
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 5
= 605 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 2025
imp 2122 2138
spec 1541 605 965
spec 2139 598 2140
spec 92 970 965
mp 2117 2141 2142
mp 2113 2143 965
mp 1997 2098 2144
= 169 511
imp 2146 89
all 2147
imp 2148 89
* 1 511
+ 2150 17
= 454 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
subst 2158 5 605 965 965
mp 1984 2145 2159
subst 1969 598 1 2160 965
subst 1917 605 5 1920 2161
mp 305 965 2162
intro 2163
mp 1478 1873 2164
intro 2165
dne 2166
intro 2167
intro 2168
gen 2169
gen 2170
mp 1146 965 2171
mp 1163 2172 965
intro 2173
mp 1166 1476 2174
intro 2175
mp 1169 1415 2176
intro 2177
mp 1413 1414 2178
intro 2179
intro 2180
intro 965
mp 1342 965 2182
mp 1341 965 965
intro 2184
dne 2185
intro 2186
mp 1357 2183 2187
intro 2188
mp 1360 2181 2189
intro 2190
mp 1192 965 965
intro 2192
intro 2193
mp 1194 965 2194
intro 2195
dne 2196
mp 1192 2191 2197
intro 2198
mp 1163 965 965
intro 2200
intro 2201
mp 1194 965 2202
intro 2203
dne 2204
mp 1163 2199 2205
intro 2206
mp 1195 2207 965
mp 1326 965 2208
intro 2209
gen 2210
mp 1197 965 2211
intro 2212
dne 2213
mp 1288 965 2214
intro 2215
gen 2216
mp 1200 1260 2217
intro 2218
dne 2219
intro 2220
mp 765 965 965
intro 2222
intro 2223
mp 848 965 2224
intro 2225
dne 2226
mp 765 2221 2227
intro 2228
mp 846 965 965
intro 2230
intro 2231
mp 848 965 2232
intro 2233
dne 2234
mp 846 2229 2235
intro 2236
mp 849 965 965
intro 2238
intro 2239
mp 851 965 2240
intro 2241
dne 2242
mp 849 2237 2243
intro 2244
mp 231 965 965
intro 2246
intro 2247
mp 851 965 2248
intro 2249
dne 2250
mp 231 2245 2251
intro 2252
mp 852 2253 965
mp 1175 965 2254
intro 2255
gen 2256
mp 854 965 2257
intro 2258
dne 2259
mp 1138 965 2260
intro 2261
gen 2262
mp 857 965 2263
intro 2264
dne 2265
intro 2266
intro 2267
gen 2268
gen 2269
mp 928 1113 2270
intro 2271
= 648 980
imp 2273 89
all 2274
imp 2275 89
+ 985 127
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 977 2285
imp 2286 89
imp 2287 89
imp 231 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 1356 89
imp 1146 2297
imp 2298 89
imp 2299 89
imp 231 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 1356 1193
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
spec 1234 17 1259
+ 859 1
= 2317 1203
imp 2318 89
all 2319
imp 2320 89
+ 1208 598
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 1263 2330
imp 2331 89
imp 2332 89
imp 231 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 1985 1301
imp 2342 89
all 2343
imp 2344 89
+ 1306 605
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2353 89
imp 1297 2354
imp 2355 89
imp 2356 89
imp 231 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 112 2322
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2321 2370
imp 2371 89
imp 2372 89
imp 1397 2373
imp 2374 89
imp 2375 89
imp 1367 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
spec 2363 5 965
spec 2379 1 965
mp 1356 2172 965
intro 2384
mp 2299 1476 2385
intro 2386
mp 2302 2383 2387
intro 2388
mp 2381 2382 2389
intro 2390
intro 2391
mp 1342 965 2187
mp 1357 2393 2182
intro 2394
mp 1360 2392 2395
intro 2396
mp 2309 965 2194
intro 2398
dne 2399
mp 1192 2397 2400
intro 2401
mp 1356 965 965
intro 2403
intro 2404
mp 2309 965 2405
intro 2406
dne 2407
mp 1356 2402 2408
intro 2409
mp 2310 2410 965
mp 2365 965 2411
intro 2412
gen 2413
mp 2312 965 2414
intro 2415
dne 2416
mp 2341 965 2417
intro 2418
gen 2419
mp 2315 2316 2420
intro 2421
dne 2422
intro 2423
mp 765 2424 2227
intro 2425
mp 846 2426 2235
intro 2427
mp 849 2428 2243
intro 2429
mp 231 2430 2251
intro 2431
mp 852 2432 965
mp 2308 965 2433
intro 2434
gen 2435
mp 854 965 2436
intro 2437
dne 2438
mp 2296 965 2439
intro 2440
gen 2441
mp 857 965 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
mp 898 2272 2449
intro 2450
* 388 605
s 2452
= 7 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 5
= 776 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
all 2467
imp 818 89
all 2469
imp 2470 89
= 1289 243
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 241 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
all 2481
spec 425 598 965
spec 2482 454 2483
spec 2471 5 2484
= 169 2453
imp 2486 89
all 2487
imp 2488 89
+ 2458 17
= 776 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
* 647 776
s 2498
= 7 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 5
= 809 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
= 169 474
imp 2513 89
all 2514
imp 2515 89
* 1 474
+ 2517 17
= 598 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
= 7 474
imp 2526 89
all 2527
imp 2528 89
+ 2517 5
= 598 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
* 647 598
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 605 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 7 2539
imp 2553 89
all 2554
imp 2555 89
+ 2544 5
= 605 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
imp 2564 104
imp 2552 2565
* 649 605
s 2567
= 169 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 17
= 776 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 7 2568
imp 2582 89
all 2583
imp 2584 89
+ 2573 5
= 776 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 104
imp 2581 2594
all 2595
* 388 776
s 2597
= 169 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 17
= 809 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
= 7 2598
imp 2612 89
all 2613
imp 2614 89
+ 2603 5
= 809 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 104
imp 2611 2624
all 2625
all 2626
= 1289 548
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 546 2632
imp 2633 89
= 1289 703
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 702 2639
imp 2640 89
imp 2641 104
imp 2634 2642
all 2643
all 2644
all 2645
spec 716 454 965
spec 2646 127 2647
spec 2627 17 2648
spec 2596 1 2649
spec 2566 5 2650
= 751 127
imp 2652 89
all 2653
imp 2654 89
= 648 454
imp 2656 89
all 2657
imp 2658 89
imp 2512 2564
imp 2659 2660
imp 769 1691
all 2662
spec 2663 17 965
spec 2661 1 2664
mp 2655 2665 965
mp 2466 2666 965
mp 2537 2651 2667
mp 2525 2668 965
subst 2512 1 5 2669 965
mp 2497 965 2670
intro 2671
gen 2672
mp 2468 2485 2673
intro 2674
dne 2675
intro 2676
intro 2677
intro 2678
gen 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
gen 2685
mp 843 2451 2686
intro 2687
imp 453 373
imp 334 2689
all 2690
+ 454 17
+ 2692 1
= 2693 5
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 334 2701
imp 2702 89
imp 2703 89
all 2704
+ 598 112
+ 2706 1
= 2707 5
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 376 2712
imp 2713 89
imp 2714 89
imp 334 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
spec 386 113 965
spec 2720 5 2721
= 648 1018
imp 2723 89
all 2724
imp 2725 89
+ 1023 127
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 818 250
imp 1013 2735
all 2736
all 2737
imp 2738 89
imp 2734 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 785 736
imp 769 2748
all 2749
all 2750
imp 2751 89
all 2752
+ 454 1
= 2754 5
imp 2755 89
all 2756
imp 2757 89
= 8 454
imp 2759 89
all 2760
imp 2761 89
imp 2762 373
imp 334 2763
all 2764
+ 598 1
= 2766 5
imp 2767 89
all 2768
imp 2769 89
imp 818 736
imp 1013 2771
all 2772
all 2773
imp 2774 89
all 2775
imp 2776 89
imp 2770 2777
imp 2765 2778
imp 334 2779
+ 605 1
= 2781 5
imp 2782 89
all 2783
imp 2784 89
imp 1690 736
imp 597 2786
all 2787
all 2788
imp 2789 89
all 2790
imp 2791 89
imp 2785 2792
imp 376 2793
imp 334 2794
all 2795
+ 776 1
= 2797 5
imp 2798 89
all 2799
imp 2800 89
= 1654 607
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 604 2806
imp 2807 89
imp 2808 736
imp 597 2809
all 2810
all 2811
imp 2812 89
all 2813
imp 2814 89
imp 2801 2815
imp 376 2816
imp 334 2817
all 2818
all 2819
spec 749 127 965
spec 2820 112 2821
spec 2796 17 2822
spec 2780 1 2823
mp 334 2824 965
mp 2691 2825 965
= 2754 2692
imp 2827 89
all 2828
imp 2829 89
= 2766 2706
imp 2831 89
all 2832
imp 2833 89
imp 2711 2770
imp 2834 2835
= 2781 17
imp 2837 89
all 2838
imp 2839 89
imp 108 2785
imp 2840 2841
all 2842
+ 127 5
spec 125 127 965
spec 2843 2844 2845
spec 2836 1 2846
= 2844 2844
spec 2828 5 965
refl 2844
law 2850
mp 2848 2849 2851
intro 2852
mp 2830 2847 2853
mp 2697 2854 965
mp 2758 2826 2855
* 859 5
s 2857
= 1344 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 454
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 1690 250
imp 1482 2872
all 2873
all 2874
imp 2875 89
imp 2871 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
* 649 112
s 2885
= 648 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 127
= 5 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
= 127 1181
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 1179 2904
imp 2905 89
= 112 1181
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1179 2911
imp 2912 89
imp 2906 2913
imp 1013 2914
all 2915
all 2916
imp 2917 89
imp 2899 2918
imp 2919 89
imp 2920 89
all 2921
imp 2762 260
imp 334 2923
all 2924
= 8 598
imp 2926 89
all 2927
imp 2928 89
imp 2929 583
imp 334 2930
all 2931
* 859 127
s 2933
= 169 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 17
= 5 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
= 454 607
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 604 2952
imp 2953 89
imp 2954 621
imp 1482 2955
all 2956
all 2957
imp 2958 89
imp 2947 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 369 2964
imp 2932 2965
imp 579 2966
imp 369 458
imp 334 2968
all 2969
= 5 2518
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2516 2975
imp 2976 89
= 598 778
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 775 2982
imp 2983 89
= 112 778
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 775 2989
imp 2990 89
imp 2984 2991
imp 597 2992
all 2993
all 2994
imp 2995 89
imp 2977 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 453 3001
imp 2970 3002
imp 449 3003
all 3004
spec 637 1 965
spec 636 5 3006
spec 3005 112 3007
spec 2967 17 3008
mp 330 3009 965
mp 2925 3010 965
= 2707 17
imp 3012 89
all 3013
imp 3014 89
= 113 2706
imp 3016 89
all 3017
imp 3018 89
+ 605 127
= 128 3020
imp 3021 89
all 3022
imp 3023 89
+ 3020 1
= 3025 5
imp 3026 89
all 3027
imp 3028 89
imp 3029 721
imp 3024 3030
= 2754 17
imp 3032 89
all 3033
imp 3034 89
imp 108 2758
imp 3035 3036
all 3037
spec 125 17 965
spec 3038 2692 3039
spec 3031 5 3040
+ 17 454
= 3042 2692
spec 3017 454 965
+ 1 112
= 113 3045
spec 15 17 965
spec 3046 454 3047
mp 3043 3044 3048
intro 3049
mp 3019 3041 3050
mp 3015 3051 965
mp 117 3011 3052
* 970 5
s 3054
= 2317 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 598
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
= 169 809
imp 3069 89
all 3070
imp 3071 89
imp 1713 250
imp 3072 3073
all 3074
all 3075
imp 3076 89
imp 3068 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
spec 3083 1 965
imp 818 2913
imp 1013 3087
all 3088
all 3089
imp 3090 89
imp 2899 3091
imp 3092 89
spec 2879 17 965
mp 2899 965 965
= 751 776
imp 3096 89
all 3097
imp 3098 89
= 454 1584
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 1582 3104
imp 3105 89
= 127 1584
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 1582 3111
imp 3112 89
imp 3106 3113
imp 3099 3114
= 454 778
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 775 3120
imp 3121 89
imp 2984 3122
imp 3072 3123
all 3124
spec 3125 5 965
spec 3115 1 3126
mp 1013 3127 965
* 388 809
s 3129
= 7 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 5
= 1289 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 3106
imp 3099 3144
imp 1713 2984
imp 3072 3146
all 3147
spec 3148 5 965
spec 3145 1 3149
mp 1013 3150 965
mp 818 3151 965
mp 2906 3128 3152
intro 3153
intro 3154
gen 3155
gen 3156
mp 3090 3095 3157
intro 3158
mp 3093 3094 3159
intro 3160
mp 2881 3086 3161
intro 3162
intro 3163
mp 2917 965 965
intro 3165
intro 3166
mp 2919 965 3167
intro 3168
dne 3169
mp 2917 3164 3170
intro 3171
intro 3095
intro 3173
mp 2919 965 3174
intro 3175
dne 3176
mp 2899 3172 3177
intro 3178
mp 2920 3179 965
mp 3085 965 3180
intro 3181
gen 3182
mp 2922 3053 3183
intro 3184
dne 3185
mp 2884 965 3186
intro 3187
gen 3188
mp 2753 2856 3189
intro 3190
dne 3191
intro 3192
mp 2697 965 965
intro 3194
intro 3195
mp 2699 965 3196
intro 3197
dne 3198
mp 2697 3193 3199
intro 3200
mp 2691 965 965
intro 3202
intro 3203
mp 2699 965 3204
intro 3205
dne 3206
mp 2691 3201 3207
intro 3208
mp 2700 965 965
intro 3210
intro 3211
mp 2702 965 3212
intro 3213
dne 3214
mp 2700 3209 3215
intro 3216
mp 334 965 965
intro 3218
intro 3219
mp 2702 965 3220
intro 3221
dne 3222
mp 334 3217 3223
intro 3224
mp 2703 3225 965
mp 2747 965 3226
intro 3227
gen 3228
mp 2705 2722 3229
intro 3230
dne 3231
gen 3232
gen 3233
gen 3234
gen 3235
mp 802 2688 3236
intro 3237
= 169 127
imp 3239 89
all 3240
imp 3241 89
imp 785 2913
imp 3242 3243
all 3244
all 3245
imp 3246 89
all 3247
imp 3248 89
imp 369 3249
all 3250
= 25 17
imp 3252 89
all 3253
imp 3254 89
spec 3250 5 965
spec 92 5 965
mp 3255 3256 3257
intro 3258
= 169 647
imp 3260 89
all 3261
imp 3262 89
imp 3263 3243
all 3264
all 3265
imp 3266 89
all 3267
imp 3268 89
imp 509 3269
imp 3250 3270
all 3271
= 2 17
imp 3273 89
all 3274
imp 3275 89
imp 235 737
all 3277
all 3278
imp 3279 89
all 3280
imp 3281 89
imp 3276 3282
ind 3250
= 0 243
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 241 3289
imp 3290 89
imp 1188 3291
imp 235 3292
all 3293
all 3294
spec 3280 0 965
= 169 17
imp 3297 89
all 3298
imp 3299 89
spec 181 5 965
= 751 0
imp 3302 89
all 3303
imp 3304 89
imp 97 1547
imp 3305 3306
= 648 17
imp 3308 89
all 3309
imp 3310 89
= 648 5
imp 3312 89
all 3313
imp 3314 89
imp 108 3315
imp 3311 3316
all 3317
spec 125 6 965
spec 3318 0 3319
spec 3307 5 3320
mp 235 3321 965
spec 97 5 965
mp 3276 3322 3323
mp 3300 3301 3324
intro 3325
dne 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 3295 3296 3331
intro 3332
intro 3333
mp 3283 3284 3334
mp 369 965 965
= 169 649
imp 3337 89
all 3338
imp 3339 89
imp 818 621
imp 3340 3341
all 3342
all 3343
imp 3344 89
all 3345
imp 3346 89
imp 1591 89
all 3348
imp 785 89
all 3350
imp 3351 89
= 809 243
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 241 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
all 3362
spec 425 454 965
spec 3363 127 3364
spec 3352 5 3365
imp 1690 2991
imp 863 3367
all 3368
all 3369
imp 3370 89
all 3371
imp 3372 89
* 647 454
s 3374
= 169 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 17
= 5 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3122 2991
imp 769 3389
all 3390
all 3391
imp 3392 89
imp 3388 3393
imp 3394 89
imp 3395 89
all 3396
= 216 454
imp 3398 89
all 3399
imp 3400 89
= 59 598
imp 3402 89
all 3403
imp 3404 89
imp 2762 3405
imp 334 3406
all 3407
* 649 598
s 3409
= 169 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 17
= 5 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
= 598 811
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 808 3428
imp 3429 89
= 112 811
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 808 3435
imp 3436 89
imp 3430 3437
imp 1013 3438
all 3439
all 3440
imp 3441 89
imp 3423 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 2762 3447
imp 3408 3448
imp 3401 3449
= 216 598
imp 3451 89
all 3452
imp 3453 89
imp 369 1334
imp 334 3455
all 3456
= 5 2490
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 2489 3462
imp 3463 89
= 605 1683
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 1681 3469
imp 3470 89
= 112 1683
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 1681 3476
imp 3477 89
imp 3471 3478
imp 597 3479
all 3480
all 3481
imp 3482 89
imp 3464 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 2929 3488
imp 3457 3489
imp 3454 3490
all 3491
= 776 607
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 604 3497
imp 3498 89
imp 3499 621
imp 597 3500
all 3501
all 3502
imp 3503 89
imp 593 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 369 3509
imp 586 3510
imp 579 3511
all 3512
all 3513
spec 637 5 965
spec 3514 112 3515
spec 3492 17 3516
spec 3450 1 3517
mp 449 3518 965
= 8 605
imp 3520 89
all 3521
imp 3522 89
imp 3523 3405
imp 334 3524
spec 3525 1 965
mp 334 3526 965
= 128 598
imp 3528 89
all 3529
imp 3530 89
= 25 454
imp 3532 89
all 3533
imp 3534 89
imp 2758 108
imp 3535 3536
spec 125 1 965
spec 124 112 3538
spec 3537 454 3539
mp 453 3540 965
mp 3531 3541 965
mp 2929 3527 3542
intro 3543
intro 3544
gen 3545
mp 461 3519 3546
= 2781 127
imp 3548 89
all 3549
imp 3550 89
imp 2801 108
imp 1854 3552
spec 124 598 3538
spec 3553 112 3554
* 647 605
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 776 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
= 8 776
imp 3571 89
all 3572
imp 3573 89
imp 3570 3574
= 8 809
imp 3576 89
all 3577
imp 3578 89
imp 818 3579
all 3580
= 8 1289
imp 3582 89
all 3583
imp 3584 89
imp 2478 3585
all 3586
all 3587
spec 642 598 965
spec 3588 454 3589
spec 3581 17 3590
spec 3575 1 3591
mp 1591 3592 965
mp 3523 3555 3593
mp 3551 3594 965
mp 453 3547 3595
imp 1713 3437
imp 974 3597
all 3598
all 3599
imp 3600 89
all 3601
imp 3602 89
spec 3601 1 965
= 5 454
imp 3605 89
= 751 605
imp 3607 89
all 3608
imp 3609 89
= 598 2616
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 2615 3615
imp 3616 89
= 127 2616
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 2615 3622
imp 3623 89
imp 3617 3624
imp 3610 3625
= 454 1683
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 1681 3631
imp 3632 89
imp 3471 3633
imp 1482 3634
all 3635
spec 3636 5 965
spec 3626 1 3637
mp 769 3638 965
* 388 1289
s 3640
= 7 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 5
= 1654 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 3617
imp 3610 3655
imp 1737 3471
imp 1482 3657
all 3658
spec 3659 5 965
spec 3656 1 3660
mp 769 3661 965
mp 1690 3662 965
mp 3122 3639 3663
intro 3664
= 25 598
imp 3666 89
all 3667
imp 3668 89
spec 1858 454 1859
spec 1865 454 1866
mp 863 3671 965
mp 3669 3670 3672
mp 3606 3673 965
mp 769 3665 3674
mp 2991 965 3675
intro 3676
* 6 776
s 3678
= 169 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 17
= 127 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
subst 263 5 454 965 1919
* 859 809
s 3694
= 7 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 5
= 1289 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
* 970 776
s 3709
= 7 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 5
= 127 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
= 648 3695
imp 3724 89
all 3725
imp 3726 89
+ 3700 127
= 1289 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
* 970 1289
s 3736
= 1344 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 454
= 1654 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
= 7 3737
imp 3751 89
all 3752
imp 3753 89
+ 3742 5
= 1654 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
= 127 1
imp 3762 3763
imp 3750 3764
* 1139 1654
s 3766
= 169 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 17
= 1670 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 7 3767
imp 3781 89
all 3782
imp 3783 89
+ 3772 5
= 1670 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 3792 104
imp 3780 3793
all 3794
* 388 1670
s 3796
= 169 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 17
= 1768 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 7 3797
imp 3811 89
all 3812
imp 3813 89
+ 3802 5
= 1768 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 104
imp 3810 3823
all 3824
all 3825
= 1789 548
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 546 3831
imp 3832 89
= 1789 703
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 702 3838
imp 3839 89
imp 3840 104
imp 3833 3841
all 3842
all 3843
all 3844
spec 716 809 965
spec 3845 776 3846
spec 3826 454 3847
spec 3795 112 3848
spec 3765 1 3849
mp 3735 3850 965
mp 3708 3851 965
subst 3723 112 1 3852 965
intro 3853
* 6 1289
s 3855
= 169 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 17
= 1654 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
refl 454
law 3870
subst 1335 454 5 3693 3871
subst 3869 5 454 3872 965
mp 3708 3854 3873
subst 3692 454 5 3693 3874
mp 2991 965 3875
intro 3876
mp 3606 3677 3877
intro 3878
dne 3879
intro 3880
intro 3881
gen 3882
gen 3883
mp 3370 3604 3884
intro 3885
intro 3886
mp 3392 965 965
intro 3888
intro 3889
mp 3394 965 3890
intro 3891
dne 3892
mp 3392 3887 3893
intro 3894
mp 3388 965 965
intro 3896
intro 3897
mp 3394 965 3898
intro 3899
dne 3900
mp 3388 3895 3901
intro 3902
mp 3395 3903 965
mp 3603 965 3904
intro 3905
gen 3906
mp 3397 3596 3907
intro 3908
dne 3909
mp 3373 965 3910
intro 3911
gen 3912
mp 3349 3366 3913
intro 3914
dne 3915
mp 3347 965 3916
intro 3917
gen 3918
mp 3248 3336 3919
intro 3920
dne 3921
intro 3922
= 25 168
imp 3924 89
all 3925
imp 3926 89
imp 186 108
imp 3927 3928
spec 124 193 3538
spec 3929 17 3930
spec 102 1 965
mp 102 3931 3932
mp 509 3933 965
mp 369 3923 3934
intro 3935
intro 3936
gen 3937
mp 3272 3335 3938
mp 3251 3259 3939
intro 3940
intro 3941
intro 3942
gen 3943
gen 3944
gen 3945
gen 3946
mp 750 3238 3947
intro 3948
+ 556 5
= 3950 454
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 702 3955
imp 3956 89
+ 556 17
= 3958 454
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 546 3963
imp 3964 89
= 751 3375
imp 3966 89
all 3967
imp 3968 89
* 3375 1
+ 3970 112
= 3971 598
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 7 3375
imp 3979 89
all 3980
imp 3981 89
+ 3970 5
= 3983 598
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3982 3988
imp 3989 89
imp 3990 1855
imp 3978 3991
* 3410 1
+ 3993 17
= 3994 605
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3414 3999
imp 4000 89
= 7 3410
imp 4002 89
all 4003
imp 4004 89
+ 3993 5
= 4006 605
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 104
imp 4001 4014
all 4015
= 673 776
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 672 4021
imp 4022 89
= 394 776
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 392 4028
imp 4029 89
imp 4030 104
imp 4023 4031
all 4032
all 4033
spec 692 127 965
spec 4034 236 4035
spec 4016 5 4036
spec 3992 1 4037
+ 3380 5
= 598 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 3982 4044
imp 4045 89
imp 4046 3990
* 600 1
+ 4048 5
= 4049 605
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 604 4054
imp 4055 89
imp 614 4056
all 4057
= 776 243
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 241 4063
imp 4064 89
= 408 776
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 241 4070
imp 4071 89
imp 4065 4072
all 4073
all 4074
spec 697 127 965
spec 4075 112 4076
spec 4058 17 4077
spec 4047 5 4078
mp 555 4079 965
mp 3965 4038 4080
spec 4047 1 4078
mp 710 4082 965
mp 3957 4081 4083
intro 4084
intro 4085
gen 4086
gen 4087
gen 4088
gen 4089
gen 4090
mp 717 3949 4091
intro 4092
mp 241 965 965
intro 4094
intro 4095
mp 249 965 4096
intro 4097
dne 4098
mp 241 965 4099
mp 247 965 965
intro 4101
intro 4102
mp 249 965 4103
intro 4104
dne 4105
spec 3960 1 965
* 514 5
+ 4108 17
= 4109 1
= 1 454
refl 127
law 4112
subst 4111 127 243 965 4113
= 4109 42
= 556 547
spec 66 237 965
spec 4116 1 4117
refl 408
law 4119
subst 4115 407 242 4118 4120
subst 4110 243 127 4114 4121
mp 409 4107 4122
intro 4123
mp 3962 965 4124
intro 4125
gen 4126
mp 246 4106 4127
intro 4128
dne 4129
mp 412 4100 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 698 4093 4137
intro 4138
imp 659 89
all 4140
= 112 17
+ 654 17
= 655 4143
+ 1 127
= 4145 3045
= 127 112
imp 4146 4147
+ 1 454
= 4149 13
= 454 5
imp 4150 4151
all 4152
spec 46 112 965
spec 4153 17 4154
spec 4148 654 4155
* 649 17
+ 4157 127
= 4158 1
= 598 1
* 649 1
+ 4161 112
+ 4157 112
= 4162 4163
imp 369 1855
imp 121 4165
spec 214 5 965
spec 4166 1 4167
= 751 649
imp 4169 89
all 4170
imp 4171 89
= 648 859
imp 4173 89
all 4174
imp 4175 89
+ 1017 112
= 4177 598
+ 4161 127
= 4179 598
imp 4180 204
imp 4178 4181
imp 4176 4182
= 1344 970
imp 4184 89
all 4185
imp 4186 89
+ 2857 127
= 4188 605
* 859 1
+ 4190 454
= 4191 605
imp 4192 204
imp 4189 4193
imp 4187 4194
all 4195
= 2317 1139
imp 4197 89
all 4198
imp 4199 89
+ 3054 454
= 4201 776
* 970 1
+ 4203 17
= 4204 776
imp 4205 204
imp 4202 4206
imp 4200 4207
all 4208
all 4209
= 648 1217
imp 4211 89
all 4212
imp 4213 89
* 1139 5
+ 4215 112
= 4216 809
* 1139 1
+ 4218 17
= 4219 809
imp 4220 204
imp 4217 4221
imp 4214 4222
all 4223
all 4224
all 4225
= 655 1289
= 658 1289
imp 4228 204
imp 4227 4229
imp 653 4230
all 4231
all 4232
all 4233
all 4234
spec 667 454 965
spec 4235 127 4236
spec 4226 17 4237
spec 4210 112 4238
spec 4196 1 4239
spec 4183 5 4240
mp 4172 4241 965
mp 659 4242 965
mp 656 4243 965
mp 108 4168 4244
= 1344 859
imp 4246 89
all 4247
imp 4248 89
= 4158 598
= 4162 598
imp 4251 369
imp 4250 4252
imp 4249 4253
= 2317 970
imp 4255 89
all 4256
imp 4257 89
+ 2857 454
= 4259 605
+ 4190 127
= 4261 605
imp 4262 204
imp 4260 4263
imp 4258 4264
all 4265
= 1985 1139
imp 4267 89
all 4268
imp 4269 89
+ 3054 598
= 4271 776
imp 4272 4206
imp 4270 4273
all 4274
all 4275
spec 4226 112 4237
spec 4276 17 4277
spec 4266 5 4278
spec 4254 1 4279
mp 653 4280 965
mp 656 4281 965
mp 659 4282 965
mp 204 4245 4283
subst 263 5 1 4284 1919
refl 1
law 4286
subst 1878 1 5 4285 4287
refl 4143
law 4289
subst 4164 5 1 4288 4290
= 1 4177
refl 658
law 4293
subst 4292 658 454 965 4294
subst 4160 658 4143 4291 4295
subst 4159 454 4143 4296 965
mp 4144 4156 4297
mp 4142 965 4298
intro 4299
gen 4300
mp 4141 965 4301
intro 4302
dne 4303
mp 37 965 4304
intro 4305
gen 4306
mp 676 965 4307
intro 4308
dne 4309
intro 4310
mp 684 965 965
intro 4312
intro 4313
mp 686 965 4314
intro 4315
dne 4316
mp 684 4311 4317
intro 4318
mp 392 965 965
intro 4320
intro 4321
mp 686 965 4322
intro 4323
dne 4324
mp 392 4319 4325
intro 4326
mp 687 4327 965
intro 4328
mp 677 965 965
intro 4330
intro 4331
mp 679 965 4332
intro 4333
dne 4334
mp 677 4329 4335
intro 4336
mp 672 965 965
intro 4338
intro 4339
mp 679 965 4340
intro 4341
dne 4342
mp 672 4337 4343
intro 4344
mp 680 4345 965
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 693 4139 4352
intro 4353
s 4158
+ 4355 1
= 4356 4158
imp 4357 89
all 4358
imp 4359 89
spec 181 655 965
+ 4177 1
= 4362 4158
imp 4363 89
all 4364
imp 4365 89
= 4356 4177
imp 4367 89
all 4368
imp 4369 89
* 859 112
+ 4371 454
s 4372
+ 4373 1
* 859 17
+ 4375 127
= 4374 4376
imp 4377 89
all 4378
imp 4379 89
+ 4376 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
= 4374 5
imp 4386 89
all 4387
imp 4388 89
imp 4385 4389
imp 4380 4390
* 970 127
+ 4392 598
s 4393
+ 4394 1
= 4395 17
imp 4396 89
all 4397
imp 4398 89
= 4395 5
imp 4400 89
all 4401
imp 4402 89
imp 108 4403
imp 4399 4404
all 4405
s 655
spec 125 4407 965
spec 4406 658 4408
spec 4391 655 4409
+ 4157 649
+ 4411 1
= 4412 4177
imp 4413 89
all 4414
imp 4415 89
= 4356 4411
imp 4417 89
all 4418
imp 4419 89
+ 4371 859
= 4374 4421
imp 4422 89
all 4423
imp 4424 89
+ 4421 1
= 4426 5
imp 4427 89
all 4428
imp 4429 89
imp 4430 4389
imp 4425 4431
+ 654 647
spec 4406 4433 4408
spec 4432 658 4434
+ 4157 647
+ 4436 1
= 4437 4411
imp 4438 89
all 4439
imp 4440 89
= 4356 4436
imp 4442 89
all 4443
imp 4444 89
+ 4371 649
= 4374 4446
imp 4447 89
all 4448
imp 4449 89
+ 4446 1
= 4451 5
imp 4452 89
all 4453
imp 4454 89
imp 4455 4389
imp 4450 4456
+ 654 388
spec 4406 4458 4408
spec 4457 4433 4459
= 4407 4458
= 4355 1
imp 4462 4389
spec 110 4407 965
spec 4463 4458 4464
= 1 4436
addS 654 112
law 4467
refl 4458
law 4469
subst 4466 4458 4407 4468 4470
mp 4461 4465 4471
mp 4445 4460 4472
+ 4157 1
= 4474 4157
imp 4475 89
all 4476
imp 4477 89
+ 4371 1
= 4479 4371
imp 4480 89
all 4481
imp 4482 89
= 1344 5
imp 4484 89
all 4485
imp 4486 89
+ 4371 5
= 4451 4488
imp 4489 89
all 4490
imp 4491 89
imp 4487 4492
imp 4483 4493
+ 4392 1
= 4495 4392
imp 4496 89
all 4497
imp 4498 89
+ 4392 17
+ 4500 1
+ 4392 5
= 4501 4502
imp 4503 89
all 4504
imp 4505 89
imp 108 4506
imp 4499 4507
all 4508
+ 2099 1
= 4510 112
imp 4511 89
all 4512
imp 4513 89
+ 2099 17
+ 4515 1
= 4516 135
imp 4517 89
all 4518
imp 4519 89
imp 108 4520
imp 4514 4521
all 4522
all 4523
spec 144 654 965
spec 4524 654 4525
spec 4509 388 4526
spec 4494 647 4527
spec 92 654 965
mp 4478 4528 4529
mp 653 4530 965
mp 4441 4473 4531
mp 4420 4435 4532
+ 1017 1
= 4534 4177
imp 4535 89
all 4536
imp 4537 89
= 4412 1017
imp 4539 89
all 4540
imp 4541 89
= 4426 4375
imp 4543 89
all 4544
imp 4545 89
+ 4375 1
= 4547 5
imp 4548 89
all 4549
imp 4550 89
imp 4551 4430
imp 4546 4552
+ 4392 970
+ 4554 1
= 4555 17
imp 4556 89
all 4557
imp 4558 89
= 4555 5
imp 4560 89
all 4561
imp 4562 89
imp 108 4563
imp 4559 4564
all 4565
spec 125 4433 965
spec 4566 657 4567
spec 4553 658 4568
* 649 168
+ 4570 1
= 4571 1017
imp 4572 89
all 4573
imp 4574 89
= 4412 4570
imp 4576 89
all 4577
imp 4578 89
* 859 388
= 4426 4580
imp 4581 89
all 4582
imp 4583 89
+ 4580 1
= 4585 5
imp 4586 89
all 4587
imp 4588 89
imp 4589 4430
imp 4584 4590
* 647 6
spec 4566 4592 4567
spec 4591 657 4593
= 4433 4592
= 4411 1
imp 4596 4430
spec 110 4433 965
spec 4597 4592 4598
= 1 4570
mulS 647 5
law 4601
refl 4592
law 4603
subst 4600 4592 4433 4602 4604
mp 4595 4599 4605
mp 4579 4594 4606
= 1344 649
imp 4608 89
all 4609
imp 4610 89
= 2317 859
imp 4612 89
all 4613
imp 4614 89
= 4585 2857
imp 4616 89
all 4617
imp 4618 89
imp 1547 4619
imp 4615 4620
= 1985 970
imp 4622 89
all 4623
imp 4624 89
* 970 17
+ 4626 1
= 4627 3054
imp 4628 89
all 4629
imp 4630 89
imp 108 4631
imp 4625 4632
all 4633
= 1998 112
imp 4635 89
all 4636
imp 4637 89
* 1139 17
+ 4639 1
= 4640 148
imp 4641 89
all 4642
imp 4643 89
imp 108 4644
imp 4638 4645
all 4646
all 4647
spec 157 647 965
spec 4648 647 4649
spec 4634 6 4650
spec 4621 1 4651
spec 92 647 965
mp 4611 4652 4653
mp 186 4654 965
mp 4575 4607 4655
mp 4542 4569 4656
= 658 658
spec 4536 17 965
mp 4658 4659 4294
intro 4660
mp 4538 4657 4661
mp 4416 4533 4662
mp 4370 4410 4663
= 658 655
= 4177 1
imp 4666 4385
spec 110 658 965
spec 4667 655 4668
= 1 4158
refl 655
law 4671
subst 4670 655 454 965 4672
subst 4666 454 655 4673 965
mp 4665 4669 4674
mp 4366 4664 4675
mp 4360 4361 4676
intro 4677
imp 204 89
spec 645 1 965
spec 644 5 4680
mp 4679 4681 965
mp 186 4678 4682
intro 4683
dne 4684
intro 4685
intro 4686
intro 4687
gen 4688
gen 4689
gen 4690
gen 4691
gen 4692
gen 4693
mp 668 4354 4694
intro 4695
imp 1878 89
spec 210 1 965
spec 209 5 4698
imp 377 369
spec 206 5 965
spec 4700 1 4701
mp 200 4702 965
mp 204 4699 4703
imp 1855 121
spec 110 5 965
spec 4705 1 4706
subst 1878 1 5 965 4287
mp 104 4707 4708
mp 108 965 4709
intro 4710
mp 4697 4704 4711
intro 4712
gen 4713
gen 4714
mp 646 4696 4715
intro 4716
+ 5 242
= 4718 127
spec 3533 242 965
* 5 514
+ 17 4721
= 4722 1
= 25 42
spec 15 5 965
spec 4724 242 4725
subst 4723 243 127 4114 4726
mp 4719 4720 4727
intro 4728
mp 3535 965 4729
intro 4730
gen 4731
mp 246 4106 4732
intro 4733
dne 4734
intro 4735
gen 4736
gen 4737
gen 4738
gen 4739
mp 643 4717 4740
intro 4741
= 7 127
imp 4743 89
all 4744
imp 4745 89
* 6 454
s 4747
* 4748 1
* 3375 17
s 4750
= 4749 4751
imp 4752 89
all 4753
imp 4754 89
imp 4746 4755
all 4756
imp 4757 89
all 4758
imp 204 458
imp 334 4760
all 4761
* 6 598
s 4763
* 4764 1
* 1578 17
s 4766
= 4765 4767
imp 4768 89
all 4769
imp 4770 89
imp 509 4771
all 4772
imp 4773 89
all 4774
imp 4775 89
imp 4762 4776
imp 449 4777
spec 528 17 965
spec 4778 5 4779
mp 579 4780 965
mp 586 4781 965
+ 3380 112
= 5 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 3969 4788
imp 4789 89
imp 785 2991
imp 769 4791
all 4792
all 4793
imp 4794 89
imp 4790 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
s 4108
* 513 454
+ 4802 17
* 4801 4803
+ 454 4804
= 4805 548
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 546 4810
imp 4811 89
* 3410 112
s 4813
* 3409 605
+ 4815 127
* 4814 4816
+ 605 4817
= 4818 607
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 604 4823
imp 4824 89
imp 614 4825
imp 597 4826
all 4827
all 4828
imp 4829 89
imp 4812 4830
imp 4831 89
s 407
* 236 127
+ 4834 5
* 4833 4835
+ 127 4836
spec 4798 4837 965
= 25 513
imp 4839 89
all 4840
imp 4841 89
imp 121 1864
spec 175 5 965
spec 4843 236 4844
= 128 513
imp 4846 89
all 4847
imp 4848 89
= 25 127
imp 4850 89
all 4851
imp 4852 89
= 113 454
imp 4854 89
all 4855
imp 4856 89
imp 2758 121
imp 4857 4858
= 128 17
imp 4860 89
all 4861
imp 4862 89
imp 108 721
imp 4863 4864
all 4865
spec 125 5 965
spec 4866 112 4867
spec 4859 236 4868
mp 4853 4869 965
+ 1439 1
= 4871 513
imp 4872 89
all 4873
imp 4874 89
= 128 1439
imp 4876 89
all 4877
imp 4878 89
* 51 454
= 2754 4880
imp 4881 89
all 4882
imp 4883 89
+ 4880 1
= 4885 5
imp 4886 89
all 4887
imp 4888 89
imp 4889 2758
imp 4884 4890
= 2766 17
imp 4892 89
all 4893
imp 4894 89
imp 108 2770
imp 4895 4896
all 4897
spec 125 112 965
spec 4898 1416 4899
spec 4891 236 4900
= 112 1416
imp 3763 2758
spec 110 112 965
spec 4903 1416 4904
= 1 1439
spec 56 112 965
refl 1416
law 4908
subst 4906 1416 112 4907 4909
mp 4902 4905 4910
mp 4879 4901 4911
= 128 127
imp 4913 89
all 4914
imp 4915 89
= 216 388
imp 4917 89
all 4918
imp 4919 89
= 216 647
imp 4921 89
all 4922
imp 4923 89
= 4885 654
imp 4925 89
all 4926
imp 4927 89
imp 2758 4928
imp 4924 4929
= 216 649
imp 4931 89
all 4932
imp 4933 89
+ 1454 1
= 4935 1017
imp 4936 89
all 4937
imp 4938 89
imp 108 4939
imp 4934 4940
all 4941
= 4935 148
imp 4943 89
all 4944
imp 4945 89
imp 108 4946
imp 579 4947
all 4948
all 4949
spec 157 51 965
spec 4950 168 4951
spec 4942 112 4952
spec 4930 112 4953
spec 325 17 965
mp 4920 4954 4955
spec 92 112 965
mp 4916 4956 4957
mp 4875 4912 4958
mp 4849 4870 4959
mp 4842 4845 4960
mp 546 965 4961
* 1 4835
+ 4963 127
* 4964 237
+ 4965 5
= 4837 4966
spec 4807 4964 965
s 556
* 4969 4803
+ 454 4970
* 1 4803
+ 4972 454
* 4973 514
+ 4974 17
= 4971 4975
s 3970
* 3374 598
+ 4978 5
* 4977 4979
+ 598 4980
* 1 4979
+ 4982 598
* 4983 3375
+ 4984 5
= 4981 4985
all 4986
s 3993
* 3409 17
+ 4989 5
* 4988 4990
+ 17 4991
* 1 4990
+ 4993 17
* 4994 3410
+ 4995 5
= 4992 4996
all 4997
all 4998
spec 541 236 965
spec 4999 127 5000
spec 4987 5 5001
spec 4976 1 5002
mp 4967 4968 5003
intro 5004
mp 4809 4962 5005
intro 5006
mp 4812 965 5007
= 4048 4817
imp 5009 89
all 5010
imp 5011 89
* 2453 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
+ 776 5
= 5018 2490
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 2489 5023
imp 5024 89
imp 5017 5025
imp 2497 5026
+ 4978 112
* 4751 5028
= 169 2499
imp 5030 89
all 5031
imp 5032 89
+ 2504 17
= 809 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5033 5039
imp 5040 89
* 2499 1
= 5042 5
imp 5043 89
all 5044
imp 5045 89
+ 809 5
= 5047 5034
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5033 5052
imp 5053 89
imp 5046 5054
imp 5041 5055
all 5056
= 169 3130
imp 5058 89
all 5059
imp 5060 89
+ 3135 17
= 1289 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
* 3130 1
= 5070 5
imp 5071 89
all 5072
imp 5073 89
+ 1289 5
= 5075 5062
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5061 5080
imp 5081 89
imp 5074 5082
imp 5069 5083
all 5084
all 5085
= 1654 548
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 546 5091
imp 5092 89
+ 1654 5
= 5094 548
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 546 5099
imp 5100 89
imp 560 5101
imp 5093 5102
all 5103
all 5104
all 5105
spec 574 598 965
spec 5106 454 5107
spec 5086 5 5108
spec 5057 1 5109
spec 5027 5029 5110
mp 614 5111 965
= 4048 4814
imp 5113 89
all 5114
imp 5115 89
* 859 605
s 5117
* 5118 127
s 5119
= 5013 5120
imp 5121 89
all 5122
imp 5123 89
* 5120 5
= 5013 5125
imp 5126 89
all 5127
imp 5128 89
imp 5124 5129
= 5042 17
imp 5131 89
all 5132
imp 5133 89
= 5042 69
imp 5135 89
all 5136
imp 5137 89
imp 5134 5138
all 5139
spec 354 4748 965
spec 5140 4751 5141
spec 5130 5028 5142
= 7 598
imp 5144 89
all 5145
imp 5146 89
* 6 605
s 5148
* 5149 1
= 5150 5120
imp 5151 89
all 5152
imp 5153 89
imp 5147 5154
spec 5155 5 965
mp 597 5156 965
mp 5116 5143 5157
mp 5012 5112 5158
intro 5159
intro 5160
gen 5161
gen 5162
mp 4829 5008 5163
intro 5164
mp 4832 4838 5165
intro 5166
mp 4800 965 5167
intro 5168
gen 5169
mp 4759 4782 5170
intro 5171
dne 5172
intro 5173
intro 5174
intro 5175
gen 5176
gen 5177
gen 5178
gen 5179
mp 638 4742 5180
intro 5181
mp 546 965 965
intro 5183
intro 5184
mp 554 965 5185
intro 5186
dne 5187
mp 546 965 5188
mp 552 965 965
intro 5190
intro 5191
mp 554 965 5192
intro 5193
dne 5194
+ 598 17
= 5196 4783
imp 5197 89
all 5198
imp 5199 89
= 3970 17
imp 5201 89
all 5202
+ 605 112
+ 3415 127
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
* 8 3375
+ 5210 112
= 5196 5211
spec 5207 8 965
* 18 3410
+ 5214 127
= 3045 5215
* 5 3375
+ 5217 112
= 1 605
refl 598
law 5220
subst 5219 598 5218 965 5221
* 17 3410
+ 5223 127
+ 5224 1
= 5225 5215
* 3410 5
= 1 5227
refl 3970
law 5229
subst 5228 3970 17 965 5230
refl 17
law 5232
subst 1048 17 3970 5231 5233
+ 5224 5227
= 5235 1
* 127 454
* 1 5237
* 1 454
* 5 5237
* 5 454
+ 5241 112
+ 5240 5242
+ 5 5243
+ 5239 5244
+ 5238 5245
+ 1 5246
= 1 5215
= 5215 1
+ 5240 5241
+ 5 5250
+ 5239 5251
+ 5238 5252
+ 1 5253
+ 5254 112
* 454 598
* 5 5256
* 5 598
* 17 5256
* 17 598
+ 5259 5260
+ 17 5261
+ 5258 5262
+ 5257 5263
+ 5 5264
+ 5265 127
= 5266 1
+ 5253 112
+ 1 5268
+ 5264 127
+ 5 5270
= 5271 8
= 5270 1
+ 5252 112
+ 5238 5274
+ 5263 127
+ 5257 5276
+ 5257 1
= 5277 5278
= 5276 1
+ 5251 112
+ 5239 5281
+ 5262 127
+ 5258 5283
+ 5258 1
= 5284 5285
= 5283 1
+ 5250 112
+ 5 5288
+ 5261 127
+ 17 5290
= 5291 25
+ 5261 1
+ 5260 1
+ 5259 5294
= 5293 5295
* 598 605
* 112 5297
+ 5298 5
+ 5299 1
+ 5298 8
= 5300 5301
all 5302
spec 23 5240 965
spec 5303 5241 5304
spec 5296 112 5305
refl 5289
law 5307
subst 5292 5288 5243 5306 5308
+ 5262 1
+ 17 5293
= 5310 5311
+ 112 8
= 159 5313
all 5314
spec 23 5 965
spec 5315 5250 5316
spec 5312 112 5317
subst 5287 5289 5244 5309 5318
refl 5282
law 5320
subst 5286 5281 5244 5319 5321
+ 5263 1
+ 5258 5310
= 5323 5324
* 17 605
+ 5326 5
+ 5327 1
+ 5326 8
= 5328 5329
all 5330
spec 23 5239 965
spec 5331 5251 5332
spec 5325 112 5333
subst 5280 5282 5245 5322 5334
refl 5275
law 5336
subst 5279 5274 5245 5335 5337
+ 5264 1
+ 5257 5323
= 5339 5340
* 17 5297
+ 5342 5
+ 5343 1
+ 5342 8
= 5344 5345
all 5346
spec 23 5238 965
spec 5347 5252 5348
spec 5341 112 5349
subst 5273 5275 5246 5338 5350
refl 5269
law 5352
subst 5272 5268 5246 5351 5353
+ 5265 1
+ 5 5339
= 5355 5356
spec 23 1 965
spec 22 5253 5358
spec 5357 112 5359
subst 5267 5269 5247 5354 5360
= 5215 4145
= 5214 1
+ 5237 454
+ 51 5364
* 13 5365
+ 5 17
+ 5256 598
+ 51 5368
* 5367 5369
= 5370 1
+ 5238 5239
+ 1 5372
+ 5373 5251
+ 5257 5258
+ 5 5375
+ 5376 5262
= 5377 1
+ 5372 5251
+ 1 5379
+ 5375 5262
+ 5 5381
= 5382 8
+ 5375 1
+ 5257 5285
= 5384 5385
spec 5347 5239 5348
spec 5386 5251 5387
refl 5380
law 5389
subst 5383 5379 5253 5388 5390
+ 5376 1
+ 5 5384
= 5392 5393
spec 22 5372 5358
spec 5394 5251 5395
subst 5378 5380 5254 5391 5396
* 1 5365
* 5 5365
+ 5398 5399
* 5 5369
* 17 5369
+ 5401 5402
= 5403 1
+ 5373 5399
+ 5376 5402
= 5406 5392
= 5402 1
* 5 51
* 5 5364
+ 5409 5410
* 17 51
* 17 5368
+ 5412 5413
= 5414 1
+ 5 5410
+ 17 5413
= 5417 25
+ 5256 1
* 17 5419
+ 5259 70
= 5420 5421
* 112 8
+ 148 343
= 5423 5424
all 5425
spec 74 5 965
spec 5426 5237 5427
spec 5422 454 5428
refl 5416
law 5430
subst 5418 5410 5250 5429 5431
+ 1 5413
= 5414 5433
spec 53 5 965
refl 5411
law 5436
subst 5434 5409 5 5435 5437
subst 5415 5416 5251 5432 5438
* 17 216
+ 5412 70
= 5440 5441
spec 5426 51 5427
spec 5442 5364 5443
subst 5408 5411 5251 5439 5444
refl 5405
law 5446
subst 5407 5399 5251 5445 5447
+ 1 5402
= 5403 5449
= 5401 1
* 1 5364
+ 52 5452
* 5 5368
+ 5409 5454
= 5455 1
+ 1 5452
+ 5 5454
= 5458 8
* 5 5419
+ 5257 59
= 5460 5461
spec 74 1 965
spec 73 5237 5463
spec 5462 454 5464
refl 5457
law 5466
subst 5459 5452 5372 5465 5467
+ 1 5454
= 5455 5469
spec 53 1 965
refl 5453
law 5472
subst 5470 52 1 5471 5473
subst 5456 5457 5373 5468 5474
* 5 216
+ 5409 59
= 5476 5477
spec 73 51 5463
spec 5478 5364 5479
subst 5451 5453 5373 5475 5480
refl 5400
law 5482
subst 5450 5398 5373 5481 5483
subst 5404 5405 5374 5448 5484
* 5367 1
+ 59 70
= 5486 5487
spec 80 1 965
spec 79 5 5489
spec 5488 5365 5490
subst 5371 5400 5374 5485 5491
subst 5371 5374 5254 5397 5492
* 13 3375
* 5367 3410
= 5495 5486
= 3410 1
+ 5364 51
+ 5368 51
= 5499 1
+ 51 454
+ 5237 5501
+ 5256 216
+ 51 5419
= 5503 5504
+ 5297 8
+ 5297 1
+ 5 5507
= 5506 5508
all 5509
spec 34 5237 965
spec 5510 51 5511
spec 5505 454 5512
+ 454 51
+ 5237 5514
+ 598 51
+ 5256 5516
= 5517 5419
+ 1 598
= 2766 5519
spec 15 454 965
spec 5520 51 5521
refl 5515
law 5523
subst 5518 5514 5501 5522 5524
+ 5368 1
+ 5256 2766
= 5526 5527
+ 5297 5
+ 5529 1
= 5530 5506
all 5531
spec 23 5237 965
spec 5532 454 5533
spec 5528 51 5534
subst 5500 5515 5502 5525 5535
subst 5500 5502 5365 5513 5536
s 5364
= 1 5499
+ 5364 0
s 5540
+ 5368 0
s 5542
= 5543 193
add0 5364
law 5545
refl 5541
law 5547
subst 5544 5540 5364 5546 5548
addS 5364 0
law 5550
subst 5500 5541 5538 5549 5551
refl 5498
law 5553
subst 5539 5498 5538 5552 5554
= 3410 193
= 3409 1
+ 51 127
* 5558 454
* 5501 598
= 5560 1
+ 454 5237
spec 5520 5237 5521
+ 4880 5237
* 51 598
+ 5565 5256
+ 1 5256
= 5566 5567
spec 56 454 965
refl 5564
law 5570
subst 5568 4880 454 5569 5571
* 5501 1
* 454 1
+ 55 5574
= 5573 5575
+ 51 5
* 5577 1
+ 55 59
= 5578 5579
all 5580
spec 80 51 965
spec 5581 127 5582
spec 5576 454 5583
subst 5561 5564 5562 5572 5584
subst 5561 5562 5364 5563 5585
* 1 598
= 3409 5587
= 649 1
+ 127 51
= 2754 4149
spec 15 127 965
spec 5591 51 5592
= 1 5514
= 5514 1
+ 127 0
s 5596
+ 454 0
s 5598
= 5599 193
add0 127
law 5601
refl 5597
law 5603
subst 5600 5596 127 5602 5604
addS 127 0
law 5606
subst 5595 5597 647 5605 5607
refl 5590
law 5609
subst 5594 5590 647 5608 5610
subst 5589 5590 5558 5593 5611
refl 3374
law 5613
subst 5588 647 5558 5612 5614
subst 5557 5559 5364 5586 5615
refl 3375
law 5617
subst 5556 3374 5364 5616 5618
subst 5497 5538 5498 5555 5619
subst 5497 5498 5365 5537 5620
refl 5494
law 5622
subst 5496 3375 5365 5621 5623
= 5214 3415
spec 4724 1 4725
refl 5210
law 5627
subst 5625 8 13 5626 5628
subst 5363 5494 5366 5624 5629
subst 5363 5366 5254 5493 5630
refl 5211
law 5632
subst 5362 5210 5254 5631 5633
subst 5249 5255 5247 5361 5634
subst 5248 5211 5247 5635 5633
+ 5244 5373
+ 5260 127
+ 5259 5638
+ 17 5639
+ 5640 5376
= 5641 1
+ 5239 5243
+ 5238 5643
+ 1 5644
+ 5 5645
+ 5258 5639
+ 5257 5647
+ 5 5648
+ 17 5649
= 5650 1
+ 5 5644
+ 1 5652
+ 17 5648
+ 5 5654
= 5655 8
= 5654 1
+ 5 5643
+ 5238 5658
+ 17 5647
+ 5257 5660
= 5661 5278
+ 17 5285
+ 5258 25
= 5663 5664
+ 5 113
= 5313 5666
all 5667
spec 34 5 965
spec 5668 5239 5669
spec 5665 5243 5670
refl 5659
law 5672
subst 5662 5658 5245 5671 5673
+ 17 5278
+ 5257 25
= 5675 5676
spec 5668 5238 5669
spec 5677 5643 5678
subst 5657 5659 5246 5674 5679
refl 5653
law 5681
subst 5656 5652 5246 5680 5682
spec 5668 1 5669
spec 32 5644 5684
subst 5651 5653 5247 5683 5685
+ 5243 5373
+ 5 5687
+ 5639 5376
+ 17 5689
= 5690 25
= 5689 1
+ 5239 5242
+ 5238 5693
+ 1 5694
+ 5240 5695
+ 5258 5638
+ 5257 5697
+ 5 5698
+ 5259 5699
= 5700 1
+ 5240 5694
+ 1 5702
+ 5259 5698
+ 5 5704
= 5705 8
= 5704 1
+ 5240 5693
+ 5238 5708
+ 5259 5697
+ 5257 5710
= 5711 5278
+ 5259 5285
+ 5259 1
+ 5258 5714
= 5713 5715
+ 5298 1
+ 5 5717
= 5301 5718
all 5719
spec 34 5240 965
spec 5720 5239 5721
spec 5716 5242 5722
refl 5709
law 5724
subst 5712 5708 5643 5723 5725
+ 5259 5278
+ 5257 5714
= 5727 5728
spec 5720 5238 5721
spec 5729 5693 5730
subst 5707 5709 5644 5726 5731
refl 5703
law 5733
subst 5706 5702 5644 5732 5734
+ 5259 8
+ 5 5714
= 5736 5737
spec 5720 1 5721
spec 5738 5694 5739
subst 5701 5703 5645 5735 5740
+ 5242 5373
+ 5240 5742
+ 5638 5376
+ 5259 5744
= 5745 5714
= 5744 1
+ 5239 112
+ 5238 5748
+ 1 5749
+ 5241 5750
+ 5258 127
+ 5257 5752
+ 5 5753
+ 5260 5754
= 5755 1
+ 5241 5749
+ 1 5757
+ 5260 5753
+ 5 5759
= 5760 8
= 5759 1
+ 5241 5748
+ 5238 5763
+ 5260 5752
+ 5257 5765
= 5766 5278
+ 5260 5285
+ 5258 5294
= 5768 5769
* 112 605
+ 5771 8
+ 5771 1
+ 5 5773
= 5772 5774
all 5775
spec 34 5241 965
spec 5776 5239 5777
spec 5770 112 5778
refl 5764
law 5780
subst 5767 5763 5693 5779 5781
+ 5260 5278
+ 5257 5294
= 5783 5784
spec 5776 5238 5777
spec 5785 5748 5786
subst 5762 5764 5694 5782 5787
refl 5758
law 5789
subst 5761 5757 5694 5788 5790
+ 5260 8
+ 5 5294
= 5792 5793
spec 5776 1 5777
spec 5794 5749 5795
subst 5756 5758 5695 5791 5796
+ 112 5373
+ 5241 5798
+ 127 5376
+ 5260 5800
= 5801 5294
= 5800 1
+ 112 5372
+ 1 5804
+ 127 5375
+ 5 5806
= 5807 8
= 5806 1
+ 112 5239
+ 5238 5810
+ 127 5258
+ 5257 5812
= 5813 5278
= 128 4145
spec 15 112 965
spec 5815 5239 5816
refl 5811
law 5818
subst 5814 5810 5748 5817 5819
+ 127 5278
+ 5257 128
= 5821 5822
+ 454 8
+ 5 2754
= 5824 5825
all 5826
spec 34 112 965
spec 5827 5238 5828
spec 5823 5239 5829
subst 5809 5811 5749 5820 5830
refl 5805
law 5832
subst 5808 5804 5749 5831 5833
+ 127 8
+ 5 128
= 5835 5836
spec 5827 1 5828
spec 5837 5372 5838
subst 5803 5805 5750 5834 5839
refl 5799
law 5841
subst 5802 5798 5750 5840 5842
+ 5638 1
+ 5260 128
= 5844 5845
+ 5771 5
+ 5847 1
= 5848 5772
all 5849
spec 23 5241 965
spec 5850 112 5851
spec 5846 5373 5852
subst 5747 5799 5751 5843 5853
subst 5747 5751 5695 5797 5854
refl 5743
law 5856
subst 5746 5742 5695 5855 5857
+ 5639 1
+ 5259 5844
= 5859 5860
spec 5303 5242 5304
spec 5861 5373 5862
subst 5692 5743 5696 5858 5863
subst 5692 5696 5645 5741 5864
refl 5688
law 5866
subst 5691 5687 5645 5865 5867
+ 5640 1
+ 17 5859
= 5869 5870
spec 5315 5243 5316
spec 5871 5373 5872
subst 5642 5688 5646 5868 5873
subst 5642 5646 5247 5686 5874
+ 5244 3970
+ 5640 5227
= 5877 5869
= 5227 1
* 5365 1
* 5369 5
= 5881 1
* 5364 1
+ 55 5883
* 5368 5
+ 217 5885
= 5886 1
+ 1 5883
+ 5 5885
= 5889 8
= 5885 1
* 5237 1
+ 5892 5574
* 5256 5
* 598 5
+ 5894 5895
= 5896 1
+ 5238 5574
+ 5257 5895
= 5899 5278
* 598 1
= 5901 5587
spec 66 454 965
spec 5902 1 5903
refl 5898
law 5905
subst 5900 5574 5239 5904 5906
+ 1 5895
= 5896 5908
= 5894 1
* 127 5239
* 454 5258
= 5912 1
* 1 127
* 5914 454
* 5241 1
* 5 5574
= 5916 5917
spec 86 1 965
spec 85 127 5919
spec 5918 454 5920
* 127 1
* 5922 454
* 454 5
* 5924 598
= 5925 5587
= 5574 5239
spec 66 127 965
spec 5927 1 5928
refl 5923
law 5930
subst 5926 5922 5914 5929 5931
= 1 5925
* 5924 1
* 454 59
= 5934 5935
* 5895 1
* 598 59
= 5937 5938
all 5939
spec 86 127 965
spec 5940 1 5941
spec 5936 454 5942
subst 5933 5923 5911 5943 5931
subst 5913 5923 5915 5932 5944
subst 5913 5915 5238 5921 5945
* 127 5574
* 454 5895
= 5948 5574
refl 5947
law 5950
subst 5949 5574 5239 5904 5951
* 5256 1
* 454 5901
= 5953 5954
spec 5940 454 5941
spec 5955 1 5956
subst 5910 5947 5911 5952 5957
subst 5910 5911 5238 5946 5958
refl 5893
law 5960
subst 5909 5892 5238 5959 5961
subst 5897 5898 5372 5907 5962
* 5368 1
+ 5953 5901
= 5964 5965
* 5529 1
* 5297 1
+ 5968 59
= 5967 5969
all 5970
spec 80 5237 965
spec 5971 454 5972
spec 5966 1 5973
subst 5891 5893 5372 5963 5974
refl 5888
law 5976
subst 5890 5883 5372 5975 5977
+ 1 5885
= 5886 5979
spec 56 1 965
refl 5884
law 5982
subst 5980 55 1 5981 5983
subst 5887 5888 5373 5978 5984
* 5369 1
+ 55 5964
= 5986 5987
spec 5581 5364 5582
spec 5988 1 5989
subst 5882 5884 5373 5985 5990
= 5227 64
subst 5992 3375 5365 5621 5230
subst 5879 5880 5373 5991 5993
refl 5876
law 5995
subst 5878 3970 5373 5994 5996
+ 1 5227
= 5235 5998
= 5224 1
= 5224 4145
= 5223 1
= 5223 70
refl 5217
law 6004
subst 6003 3375 5365 5621 6005
subst 6002 5399 5251 5445 6006
refl 5218
law 6008
subst 6001 5217 5251 6007 6009
subst 6000 5281 5244 5319 6010
+ 5218 3970
refl 6012
law 6013
subst 5999 5218 5244 6011 6014
subst 5236 5876 5637 5997 6015
subst 5236 5637 5247 5875 6016
subst 5236 5247 5211 5636 6017
subst 5226 3970 17 5234 6018
subst 5216 5218 598 5222 6019
mp 5212 5213 6020
intro 6021
mp 5209 965 6022
intro 6023
gen 6024
mp 5203 965 6025
intro 6026
dne 6027
mp 5200 965 6028
intro 6029
gen 6030
mp 551 5195 6031
intro 6032
dne 6033
mp 565 5189 6034
intro 6035
intro 6036
intro 6037
gen 6038
gen 6039
gen 6040
gen 6041
gen 6042
mp 575 5182 6043
intro 6044
* 127 112
+ 6046 17
* 752 6047
+ 112 6048
= 6049 1
* 5 112
* 1 6051
* 17 112
* 1 6053
* 112 112
* 17 6055
* 1 6056
+ 17 6053
+ 5 6058
+ 6057 6059
+ 6054 6060
+ 6052 6061
+ 64 6062
* 5 6047
+ 6064 112
* 6065 647
+ 6066 17
= 1 6067
= 6067 1
+ 6057 6058
+ 6054 6070
+ 6052 6071
+ 64 6072
+ 6073 5
* 5 17
* 17 127
* 5 6076
* 112 127
* 5 6078
* 127 127
* 112 6080
* 5 6081
+ 112 6078
+ 6082 6083
+ 6079 6084
+ 6077 6085
+ 6075 6086
+ 6087 17
= 6088 1
+ 6072 5
+ 64 6090
+ 6086 17
+ 6075 6092
+ 6075 1
= 6093 6094
= 6092 1
+ 6071 5
+ 6052 6097
+ 6085 17
+ 6077 6099
+ 6077 1
= 6100 6101
= 6099 1
+ 6070 5
+ 6054 6104
+ 6084 17
+ 6079 6106
+ 6079 1
= 6107 6108
= 6106 1
+ 6058 5
+ 6057 6111
+ 6083 17
+ 6082 6113
+ 6082 1
= 6114 6115
= 6113 1
+ 5 6053
+ 17 6118
+ 112 25
+ 17 113
= 6120 6121
all 5837
spec 34 17 965
spec 6123 5 6124
spec 6122 6053 6125
+ 6053 5
+ 17 6127
+ 6078 17
+ 112 6129
= 6130 113
+ 6078 1
+ 1 6078
= 6132 6133
spec 15 6053 965
spec 6134 5 6135
refl 6128
law 6137
subst 6131 6127 6118 6136 6138
+ 6083 1
+ 112 6132
= 6140 6141
+ 2844 1
= 6143 5835
all 6144
spec 23 17 965
spec 6145 6053 6146
spec 6142 5 6147
subst 6117 6128 6119 6139 6148
subst 6117 6119 6059 6126 6149
refl 6112
law 6151
subst 6116 6111 6059 6150 6152
+ 6084 1
+ 6082 6140
= 6154 6155
* 454 454
* 127 6157
* 17 6158
+ 6159 5
+ 6160 1
+ 6159 8
= 6161 6162
all 6163
spec 23 6057 965
spec 6164 6058 6165
spec 6156 5 6166
subst 6110 6112 6060 6153 6167
refl 6105
law 6169
subst 6109 6104 6060 6168 6170
+ 6085 1
+ 6079 6154
= 6172 6173
* 17 5237
+ 6175 5
+ 6176 1
+ 6175 8
= 6177 6178
all 6179
spec 23 6054 965
spec 6180 6070 6181
spec 6174 5 6182
subst 6103 6105 6061 6171 6183
refl 6098
law 6185
subst 6102 6097 6061 6184 6186
+ 6086 1
+ 6077 6172
= 6188 6189
* 112 454
* 17 6191
+ 6192 5
+ 6193 1
+ 6192 8
= 6194 6195
all 6196
spec 23 6052 965
spec 6197 6071 6198
spec 6190 5 6199
subst 6096 6098 6062 6187 6200
refl 6091
law 6202
subst 6095 6090 6062 6201 6203
+ 6087 1
+ 6075 6188
= 6205 6206
+ 6127 1
+ 6053 8
= 6208 6209
all 6210
spec 23 64 965
spec 6211 6072 6212
spec 6207 5 6213
subst 6089 6091 6063 6204 6214
= 6067 42
= 6066 1
+ 6054 17
+ 64 6218
+ 51 112
* 6219 6220
+ 6079 112
+ 6075 6222
* 6223 5558
= 6224 1
+ 64 6052
+ 6226 6071
+ 6075 6077
+ 6228 1
+ 6075 6101
= 6229 6230
spec 6211 6052 6212
spec 6231 6071 6232
* 64 6220
* 6218 6220
+ 6234 6235
* 6075 5558
* 6222 5558
+ 6237 6238
= 6239 1
+ 6226 6235
+ 6228 6238
= 6242 6229
= 6238 1
+ 6054 6057
+ 6245 6058
+ 6079 6082
+ 6247 1
+ 6079 6115
= 6248 6249
spec 6180 6057 6181
spec 6250 6058 6251
* 6054 6220
* 17 6220
+ 6253 6254
* 6079 5558
* 112 5558
+ 6256 6257
= 6258 1
+ 6245 6254
+ 6247 6257
= 6261 6248
= 6257 1
+ 5412 6053
* 112 51
+ 6265 6078
= 6266 6133
spec 53 17 965
refl 6264
law 6269
subst 6267 5412 17 6268 6270
* 112 216
+ 6265 343
= 6272 6273
* 127 8
* 127 5
+ 6276 5922
= 6275 6277
all 6278
spec 74 17 965
spec 6279 51 6280
spec 6274 112 6281
subst 6263 6264 6058 6271 6282
refl 6260
law 6284
subst 6262 6254 6058 6283 6285
+ 1 6257
= 6258 6287
= 6256 1
* 6054 51
* 6054 112
+ 6290 6291
* 6079 51
* 6079 127
+ 6293 6294
= 6295 1
+ 6054 6291
+ 6079 6294
= 6298 6108
= 6294 1
* 6053 112
* 1 6301
* 6078 127
* 5 6303
= 6304 59
* 6078 1
* 112 5922
= 6306 6307
* 6276 1
* 127 59
= 6309 6310
all 6311
spec 86 17 965
spec 6312 112 6313
spec 6308 112 6314
refl 6302
law 6316
subst 6305 6301 6056 6315 6317
* 6079 1
* 5 6306
= 6319 6320
spec 85 6053 5919
spec 6321 112 6322
subst 6300 6302 6057 6318 6323
refl 6297
law 6325
subst 6299 6291 6057 6324 6326
+ 1 6294
= 6295 6328
spec 53 6054 965
refl 6292
law 6331
subst 6329 6290 6054 6330 6332
subst 6296 6297 6245 6327 6333
* 6079 216
+ 6293 6319
= 6335 6336
* 6175 8
* 6175 5
* 6175 1
+ 6339 6340
= 6338 6341
all 6342
spec 74 6054 965
spec 6343 51 6344
spec 6337 112 6345
subst 6289 6292 6245 6334 6346
refl 6255
law 6348
subst 6288 6253 6245 6347 6349
subst 6259 6260 6246 6286 6350
* 6222 1
+ 6319 343
= 6352 6353
* 6176 1
+ 6340 59
= 6355 6356
all 6357
spec 80 6054 965
spec 6358 17 6359
spec 6354 6220 6360
subst 6244 6255 6246 6351 6361
subst 6244 6246 6071 6252 6362
refl 6241
law 6364
subst 6243 6235 6071 6363 6365
+ 1 6238
= 6239 6367
= 6237 1
* 64 51
* 64 112
+ 6370 6371
* 6075 51
* 6075 127
+ 6373 6374
= 6375 1
+ 64 6371
+ 6075 6374
= 6378 6094
* 6075 1
* 5 70
= 6380 6381
spec 85 5 5919
spec 6382 112 6383
refl 6377
law 6385
subst 6379 6371 6052 6384 6386
+ 1 6374
= 6375 6388
spec 53 64 965
refl 6372
law 6391
subst 6389 6370 64 6390 6392
subst 6376 6377 6226 6387 6393
* 6075 216
+ 6373 6380
= 6395 6396
* 6053 8
* 6053 5
* 6053 1
+ 6399 6400
= 6398 6401
all 6402
spec 74 64 965
spec 6403 51 6404
spec 6397 112 6405
subst 6369 6372 6226 6394 6406
refl 6236
law 6408
subst 6368 6234 6226 6407 6409
subst 6240 6241 6227 6366 6410
* 6223 1
+ 6380 6352
= 6412 6413
* 6127 1
+ 6400 59
= 6415 6416
all 6417
spec 80 64 965
spec 6418 6218 6419
spec 6414 6220 6420
subst 6225 6236 6227 6411 6421
subst 6225 6227 6073 6233 6422
* 6219 388
* 6223 647
= 6425 6412
= 647 1
+ 112 51
spec 5815 51 5816
= 1 5590
= 5590 1
+ 112 0
s 6432
= 5597 193
add0 112
law 6435
refl 6433
law 6437
subst 6434 6432 112 6436 6438
addS 112 0
law 6440
subst 6431 6433 388 6439 6441
refl 6428
law 6443
subst 6430 6428 388 6442 6444
subst 6427 6428 6220 6429 6445
refl 6424
law 6447
subst 6426 388 6220 6446 6448
* 1 647
= 6066 6450
= 6065 1
+ 64 6054
+ 6453 17
+ 6075 6079
+ 6455 1
+ 6075 6108
= 6456 6457
spec 6211 6054 6212
spec 6458 17 6459
= 6065 3045
= 6064 1
* 1 6118
* 5 25
+ 6075 59
= 6464 6465
spec 73 5 5463
spec 6466 6053 6467
= 6064 59
= 6047 1
= 6047 42
= 5922 5914
spec 66 112 965
spec 6472 17 6473
refl 531
law 6475
subst 6471 438 6053 6474 6476
subst 6470 6127 6118 6136 6477
refl 534
law 6479
subst 6469 531 6118 6478 6480
subst 6462 6463 6453 6468 6481
refl 535
law 6483
subst 6461 534 6453 6482 6484
subst 6452 6454 6219 6460 6485
refl 536
law 6487
subst 6451 535 6219 6486 6488
subst 6217 6424 6221 6449 6489
subst 6217 6221 6073 6423 6490
refl 537
law 6492
subst 6216 536 6073 6491 6493
subst 6069 6074 6063 6215 6494
subst 6068 537 6063 6495 6493
+ 6057 6118
+ 6054 6497
+ 6052 6498
+ 64 6499
+ 17 6500
+ 17 6078
+ 6082 6502
+ 6079 6503
+ 6077 6504
+ 6075 6505
+ 112 6506
= 6507 1
+ 17 6499
+ 64 6509
+ 112 6505
+ 6075 6511
= 6512 6094
= 6511 1
+ 17 6498
+ 6052 6515
+ 112 6504
+ 6077 6517
= 6518 6101
= 6517 1
+ 17 6497
+ 6054 6521
+ 112 6503
+ 6079 6523
= 6524 6108
= 6523 1
+ 6057 6119
+ 112 6502
+ 6082 6528
= 6529 6115
refl 6527
law 6531
subst 6530 6119 6059 6126 6532
+ 112 6115
+ 6082 113
= 6534 6535
spec 6123 6057 6124
spec 6536 6118 6537
subst 6526 6527 6060 6533 6538
refl 6522
law 6540
subst 6525 6521 6060 6539 6541
+ 112 6108
+ 6079 113
= 6543 6544
spec 6123 6054 6124
spec 6545 6497 6546
subst 6520 6522 6061 6542 6547
refl 6516
law 6549
subst 6519 6515 6061 6548 6550
+ 112 6101
+ 6077 113
= 6552 6553
spec 6123 6052 6124
spec 6554 6498 6555
subst 6514 6516 6062 6551 6556
refl 6510
law 6558
subst 6513 6509 6062 6557 6559
+ 112 6094
+ 6075 113
= 6561 6562
spec 6123 64 6124
spec 6563 6499 6564
subst 6508 6510 6063 6560 6565
= 6049 113
= 6048 1
* 1 112
+ 1 6569
+ 51 6570
* 6571 6118
* 5 127
+ 5 6573
+ 51 6574
* 6575 6502
= 6576 1
+ 6052 6245
+ 64 6578
+ 6118 6579
+ 6077 6247
+ 6075 6581
+ 6502 6582
= 6583 1
+ 6057 6053
+ 6054 6585
+ 6052 6586
+ 64 6587
+ 5 6588
+ 6082 6078
+ 6079 6590
+ 6077 6591
+ 6075 6592
+ 17 6593
= 6594 1
+ 5 6587
+ 64 6596
+ 17 6592
+ 6075 6598
= 6599 6094
= 6598 1
+ 5 6586
+ 6052 6602
+ 17 6591
+ 6077 6604
= 6605 6101
= 6604 1
+ 5 6585
+ 6054 6608
+ 17 6590
+ 6079 6610
= 6611 6108
+ 17 6115
+ 6082 25
= 6613 6614
spec 5668 6057 5669
spec 6615 6053 6616
refl 6609
law 6618
subst 6612 6608 6497 6617 6619
+ 17 6108
+ 6079 25
= 6621 6622
spec 5668 6054 5669
spec 6623 6585 6624
subst 6607 6609 6498 6620 6625
refl 6603
law 6627
subst 6606 6602 6498 6626 6628
+ 17 6101
+ 6077 25
= 6630 6631
spec 5668 6052 5669
spec 6632 6586 6633
subst 6601 6603 6499 6629 6634
refl 6597
law 6636
subst 6600 6596 6499 6635 6637
+ 17 6094
+ 6075 25
= 6639 6640
spec 5668 64 5669
spec 6641 6587 6642
subst 6595 6597 6500 6638 6643
+ 6053 6579
+ 5 6645
+ 6078 6582
+ 17 6647
= 6648 25
= 6647 1
+ 6053 6578
+ 64 6651
+ 6078 6581
+ 6075 6653
= 6654 6094
= 6653 1
+ 6053 6245
+ 6052 6657
+ 6078 6247
+ 6077 6659
= 6660 6101
= 6659 1
+ 6053 6057
+ 6054 6663
+ 6078 6082
+ 6079 6665
= 6666 6108
spec 6134 6057 6135
refl 6664
law 6669
subst 6667 6663 6585 6668 6670
+ 6078 6108
+ 6079 6132
= 6672 6673
+ 5237 8
+ 5237 1
+ 5 6676
= 6675 6677
all 6678
spec 34 6053 965
spec 6679 6054 6680
spec 6674 6057 6681
subst 6662 6664 6586 6671 6682
refl 6658
law 6684
subst 6661 6657 6586 6683 6685
+ 6078 6101
+ 6077 6132
= 6687 6688
spec 6679 6052 6680
spec 6689 6245 6690
subst 6656 6658 6587 6686 6691
refl 6652
law 6693
subst 6655 6651 6587 6692 6694
+ 6078 6094
+ 6075 6132
= 6696 6697
spec 6679 64 6680
spec 6698 6578 6699
subst 6650 6652 6588 6695 6700
refl 6646
law 6702
subst 6649 6645 6588 6701 6703
+ 6502 1
+ 17 6132
= 6705 6706
spec 5315 6053 5316
spec 6707 6579 6708
subst 6584 6646 6589 6704 6709
subst 6584 6589 6500 6644 6710
* 51 6118
* 6570 6118
+ 6712 6713
* 51 6502
* 6574 6502
+ 6715 6716
= 6717 1
+ 6118 6713
+ 6502 6716
= 6720 6705
= 6716 1
+ 6052 6057
+ 6453 6723
+ 6077 6082
+ 6455 6725
= 6726 1
+ 6054 6723
+ 64 6728
+ 6079 6725
+ 6075 6730
= 6731 6094
+ 6079 6101
+ 6077 6108
= 6733 6734
+ 6175 1
+ 5 6736
= 6178 6737
all 6738
spec 34 6054 965
spec 6739 6052 6740
spec 6735 6057 6741
refl 6729
law 6743
subst 6732 6728 6578 6742 6744
spec 6458 6723 6459
subst 6727 6729 6579 6745 6746
* 6569 6118
+ 6463 6748
* 5 6502
* 6573 6502
+ 6750 6751
= 6752 1
+ 6453 6748
+ 6455 6751
= 6755 6456
= 6751 1
* 6569 5
* 6569 6053
+ 6758 6759
* 6573 17
* 6573 6078
+ 6761 6762
= 6763 1
+ 6052 6759
+ 6077 6762
= 6766 6101
= 6762 1
* 112 6053
* 1 6769
* 127 6078
* 5 6771
= 6772 59
= 6771 1
* 438 112
* 6046 127
= 6776 5914
refl 6775
law 6778
subst 6777 438 6053 6474 6779
= 1 6776
* 6046 1
* 127 343
= 6782 6783
all 5936
spec 86 112 965
spec 6785 17 6786
spec 6784 112 6787
subst 6781 6775 6769 6788 6779
subst 6774 6775 6301 6780 6789
subst 6774 6301 6056 6315 6790
refl 6770
law 6792
subst 6773 6769 6056 6791 6793
* 6573 1
* 5 5922
= 6795 6796
spec 85 112 5919
spec 6797 6053 6798
subst 6768 6770 6057 6794 6799
refl 6765
law 6801
subst 6767 6759 6057 6800 6802
+ 1 6762
= 6763 6804
= 6761 1
* 1 148
* 5 146
= 6808 59
spec 6472 5 6473
refl 6807
law 6811
subst 6809 148 6051 6810 6812
spec 6797 5 6798
subst 6806 6807 6052 6813 6814
refl 6760
law 6816
subst 6805 6758 6052 6815 6817
subst 6764 6765 6723 6803 6818
* 6573 25
+ 6761 6795
= 6820 6821
* 17 454
* 6823 8
* 6823 5
* 6823 1
+ 6825 6826
= 6824 6827
all 6828
spec 74 6569 965
spec 6829 5 6830
spec 6822 6053 6831
subst 6757 6760 6723 6819 6832
refl 6754
law 6834
subst 6756 6748 6723 6833 6835
+ 1 6751
= 6752 6837
refl 6749
law 6839
subst 6838 6463 6453 6468 6840
subst 6753 6754 6724 6836 6841
* 6574 1
+ 59 6795
= 6843 6844
spec 79 6569 5489
spec 6845 6118 6846
subst 6722 6749 6724 6842 6847
subst 6722 6724 6579 6747 6848
refl 6719
law 6850
subst 6721 6713 6579 6849 6851
+ 1 6716
= 6717 6853
= 6715 1
* 51 6053
+ 217 6856
* 51 6078
+ 1454 6858
= 6859 1
+ 5 6856
+ 17 6858
= 6862 25
spec 56 6053 965
refl 6861
law 6865
subst 6863 6856 6053 6864 6866
+ 1 6858
= 6859 6868
spec 56 5 965
refl 6857
law 6871
subst 6869 217 5 6870 6872
subst 6860 6861 6118 6867 6873
* 51 25
+ 1454 55
= 6875 6876
* 51 8
+ 217 55
= 6878 6879
all 6880
spec 74 51 965
spec 6881 5 6882
spec 6877 6053 6883
subst 6855 6857 6118 6874 6884
refl 6714
law 6886
subst 6854 6712 6118 6885 6887
subst 6718 6719 6580 6852 6888
* 6575 1
+ 55 6843
= 6890 6891
spec 5581 6570 5582
spec 6892 6118 6893
subst 6577 6714 6580 6889 6894
subst 6577 6580 6500 6711 6895
* 6571 531
* 6575 6047
= 6898 6890
refl 6897
law 6900
subst 6899 531 6118 6478 6901
* 1 6047
= 6048 6903
= 752 1
+ 6570 51
+ 6574 51
= 6907 1
+ 51 6569
+ 1 6909
+ 5 216
+ 51 8
= 6911 6912
spec 34 1 965
spec 33 51 6914
spec 6913 6569 6915
+ 6569 51
+ 1 6917
+ 6573 51
+ 5 6919
= 6920 8
+ 6573 1
+ 1 6573
= 6922 6923
spec 15 6569 965
spec 6924 51 6925
refl 6918
law 6927
subst 6921 6917 6909 6926 6928
+ 6574 1
+ 5 6922
= 6930 6931
spec 22 6569 5358
spec 6932 51 6933
subst 6908 6918 6910 6929 6934
subst 6908 6910 6571 6916 6935
s 6570
= 1 6907
+ 6570 0
s 6939
+ 6574 0
s 6941
= 6942 193
add0 6570
law 6944
refl 6940
law 6946
subst 6943 6939 6570 6945 6947
addS 6570 0
law 6949
subst 6908 6940 6937 6948 6950
refl 6906
law 6952
subst 6938 6906 6937 6951 6953
= 752 193
= 654 1
* 6220 1
* 5558 5
= 6958 1
+ 55 343
+ 217 6276
= 6961 1
+ 1 343
+ 5 6276
= 6964 8
spec 6472 1 6473
refl 6963
law 6967
subst 6965 343 6569 6966 6968
+ 1 6276
= 6961 6970
refl 6960
law 6972
subst 6971 55 1 5981 6973
subst 6962 6963 6570 6969 6974
* 5558 1
+ 55 5922
= 6976 6977
spec 5581 112 5582
spec 6978 1 6979
subst 6959 6960 6570 6975 6980
= 654 64
refl 393
law 6983
subst 6982 388 6220 6446 6984
subst 6956 6957 6570 6981 6985
refl 530
law 6987
subst 6955 393 6570 6986 6988
subst 6905 6937 6906 6954 6989
subst 6905 6906 6571 6936 6990
refl 532
law 6992
subst 6904 530 6571 6991 6993
subst 6568 6897 6572 6902 6994
subst 6568 6572 6500 6896 6995
refl 533
law 6997
subst 6567 532 6500 6996 6998
subst 6050 6501 6063 6566 6999
subst 6050 6063 537 6496 7000
gen 7001
gen 7002
gen 7003
gen 7004
mp 542 6045 7005
intro 7006
imp 509 4755
all 7008
imp 7009 89
all 7010
imp 7011 89
imp 204 7012
all 7013
spec 7013 1 965
spec 92 1 965
mp 92 7015 7016
intro 7017
imp 392 4755
all 7019
imp 7020 89
all 7021
imp 7022 89
imp 469 7023
imp 7013 7024
all 7025
= 7 0
imp 7027 89
all 7028
imp 7029 89
imp 7030 520
all 7031
imp 7032 89
all 7033
imp 7034 89
imp 97 7035
ind 7013
* 6 112
s 7038
* 7039 1
* 237 0
s 7041
= 7040 7042
imp 7043 89
all 7044
imp 7045 89
imp 7030 7046
all 7047
spec 7033 0 965
spec 181 1 965
imp 97 186
imp 235 7051
= 751 17
imp 7053 89
all 7054
imp 7055 89
imp 108 1547
imp 7056 7057
all 7058
spec 125 193 965
spec 7059 0 7060
spec 7052 1 7061
mp 7030 7062 965
spec 97 1 965
mp 97 7063 7064
mp 180 7050 7065
intro 7066
dne 7067
intro 7068
gen 7069
mp 7048 7049 7070
intro 7071
intro 7072
mp 7036 7037 7073
spec 3929 5 3930
mp 102 7075 3932
mp 469 7076 965
mp 204 965 7077
= 7 647
imp 7079 89
all 7080
imp 7081 89
* 3410 17
s 7083
= 4765 7084
imp 7085 89
all 7086
imp 7087 89
imp 7082 7088
all 7089
imp 7090 89
all 7091
imp 7092 89
* 474 5
= 7094 4977
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
= 113 112
imp 7101 89
all 7102
imp 7103 89
* 600 5
= 7105 4988
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 4746 7112
imp 4916 7113
imp 3408 7114
imp 3401 7115
imp 2929 1334
imp 334 7117
all 7118
* 771 5
s 5013
= 7120 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 469 7128
imp 3535 7129
imp 7119 7130
imp 3454 7131
all 7132
= 216 605
imp 7134 89
all 7135
imp 7136 89
= 59 776
imp 7138 89
all 7139
imp 7140 89
imp 453 7141
imp 334 7142
all 7143
* 804 5
* 2598 1
s 7146
= 7145 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 469 7154
imp 465 7155
imp 7144 7156
imp 7137 7157
all 7158
all 7159
spec 490 112 965
spec 7160 17 7161
spec 7133 17 7162
spec 7116 5 7163
mp 449 7164 965
mp 461 7165 965
spec 92 17 965
mp 7104 7166 7167
mp 826 7168 965
= 7 649
imp 7170 89
all 7171
imp 7172 89
* 5118 17
s 7174
= 5150 7175
imp 7176 89
all 7177
imp 7178 89
imp 7173 7179
all 7180
imp 7181 89
all 7182
imp 7183 89
= 7 859
imp 7185 89
all 7186
imp 7187 89
* 3679 1
* 3710 17
s 7190
= 7189 7191
imp 7192 89
all 7193
imp 7194 89
imp 7188 7195
all 7196
imp 7197 89
all 7198
imp 7199 89
* 127 7175
+ 7201 17
* 5118 7202
s 7203
= 5150 7204
imp 7205 89
all 7206
imp 7207 89
imp 7173 7208
all 7209
* 17 4977
+ 7211 1
spec 7198 7212 965
* 804 1
= 7214 5
imp 7215 89
all 7216
imp 7217 89
s 5227
* 4814 7219
* 112 7219
+ 7221 5
* 3410 7222
s 7223
= 1 7204
* 5118 1
s 7226
* 127 7227
+ 7228 1
* 5118 7229
s 7230
* 5120 7227
= 7231 7232
* 3710 1
s 7234
* 5 7235
+ 7236 1
* 3710 7237
s 7238
* 3710 5
s 7240
* 7241 7235
= 7239 7242
all 7243
spec 501 3410 965
spec 7244 112 7245
spec 7233 5 7246
refl 7224
law 7248
subst 7225 7224 7220 7247 7249
= 1 127
imp 7251 89
* 5120 7175
= 5150 7253
imp 7254 89
all 7255
imp 7256 89
* 3710 454
s 7258
= 7214 7259
imp 7260 89
all 7261
imp 7262 89
* 7259 5
= 7214 7264
imp 7265 89
all 7266
imp 7267 89
imp 7263 7268
= 5070 17
imp 7270 89
all 7271
imp 7272 89
= 5070 69
imp 7274 89
all 7275
imp 7276 89
imp 7273 7277
all 7278
* 193 598
s 7280
spec 354 7281 965
spec 7279 4814 7282
spec 7269 7219 7283
= 7 454
imp 7285 89
all 7286
imp 7287 89
= 7189 7259
imp 7289 89
all 7290
imp 7291 89
imp 5147 7292
spec 7293 1 965
spec 209 127 4698
spec 357 1 965
spec 356 127 7296
mp 7173 7297 965
mp 2762 7295 7298
mp 7252 7299 965
mp 7288 7294 7300
mp 5154 7284 7301
mp 7257 965 7302
intro 7303
* 3710 112
s 7305
* 7259 7306
= 7189 7307
imp 7308 89
all 7309
imp 7310 89
subst 1878 1 127 965 4287
* 859 776
s 7313
* 7314 1
= 7315 5
imp 7316 89
all 7317
imp 7318 89
* 7219 4814
= 1 7253
* 5120 1
* 1 5120
= 7322 7323
spec 66 4814 965
spec 7324 7219 7325
refl 7220
law 7327
subst 7321 7220 7320 7326 7328
* 2568 1
= 7330 7175
imp 7331 89
all 7332
imp 7333 89
= 7315 7306
imp 7335 89
all 7336
imp 7337 89
* 7306 5
= 7315 7339
imp 7340 89
all 7341
imp 7342 89
imp 7338 7343
* 970 809
s 7345
* 7346 1
= 7347 17
imp 7348 89
all 7349
imp 7350 89
= 7347 69
imp 7352 89
all 7353
imp 7354 89
imp 7351 7355
all 7356
spec 354 2539 965
spec 7357 7219 7358
spec 7344 4814 7359
* 2539 17
= 7361 7219
spec 7332 17 965
mp 7362 7363 965
intro 7364
mp 7334 7360 7365
subst 7319 7320 7220 7329 7366
subst 7311 127 1 7312 7367
mp 7257 965 7368
intro 7369
mp 7252 7304 7370
intro 7371
dne 7372
subst 7218 7220 7224 7250 7373
intro 7374
gen 7375
mp 7210 7213 7376
intro 7377
mp 7200 965 7378
intro 7379
gen 7380
mp 7097 965 7381
intro 7382
dne 7383
mp 7184 965 7384
intro 7385
gen 7386
mp 7100 7169 7387
intro 7388
dne 7389
mp 7093 965 7390
intro 7391
gen 7392
mp 7011 7078 7393
intro 7394
dne 7395
intro 7396
intro 7397
gen 7398
mp 7026 7074 7399
mp 7014 7018 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 529 7007 7405
intro 7406
s 148
* 17 7408
+ 7409 5
* 112 7410
s 7411
= 7412 1
* 17 17
* 5 7414
* 1 7415
* 1 17
+ 7417 6075
+ 7416 7418
+ 51 7419
s 438
* 7421 7408
= 1 7422
= 7422 1
+ 51 6075
+ 51 7417
* 7425 7426
+ 51 6053
+ 51 6051
* 7428 7429
= 7430 1
+ 7416 6075
+ 7426 7432
* 5 6056
+ 7434 6053
+ 7429 7435
= 7436 1
+ 7417 7432
+ 51 7438
+ 6051 7435
+ 51 7440
= 7441 216
+ 7434 1
+ 6051 7443
+ 6051 1
+ 7434 7445
= 7444 7446
+ 6076 8
+ 6076 1
+ 5 7449
= 7448 7450
all 7451
spec 34 7417 965
spec 7452 7416 7453
spec 7447 6075 7454
refl 7439
law 7456
subst 7442 7438 7419 7455 7457
+ 7429 1
+ 51 7445
= 7459 7460
+ 5577 1
= 7462 6912
all 7463
spec 23 51 965
spec 7464 7417 7465
spec 7461 7432 7466
subst 7437 7439 7420 7458 7467
* 51 7426
* 6075 7426
+ 7469 7470
* 51 7429
* 6053 7429
+ 7472 7473
= 7474 1
+ 7426 7470
+ 7429 7473
= 7477 7459
= 7473 1
+ 6075 7416
+ 6053 1
+ 1 6053
= 7481 7482
spec 15 6075 965
spec 7483 7416 7484
* 6075 7417
+ 6373 7486
* 6053 51
* 6053 6051
+ 7488 7489
= 7490 1
+ 6075 7486
+ 6053 7489
= 7493 7481
= 7489 1
* 1 7414
* 5 7496
* 5 6055
* 17 7498
= 7499 1
* 64 7414
spec 6382 7414 6383
* 59 7414
* 69 6055
* 1 6055
= 7504 7505
= 70 7417
spec 66 5 965
spec 7507 1 7508
refl 7503
law 7510
subst 7506 59 64 7509 7511
= 1 7504
* 148 1
* 112 59
= 7514 7515
all 7516
spec 86 5 965
spec 7517 1 7518
spec 84 7414 7519
subst 7513 7503 7497 7520 7511
subst 7500 7503 7501 7512 7521
subst 7500 7501 7416 7502 7522
* 17 7417
* 5 7524
* 112 6051
* 17 7526
= 7527 70
= 7526 1
* 7417 17
* 6051 1
* 5 343
= 7531 7532
spec 85 17 5919
spec 7533 17 7534
* 70 17
* 148 112
= 7537 6569
= 343 6569
spec 66 17 965
spec 7539 1 7540
refl 7536
law 7542
subst 7538 70 7417 7541 7543
= 1 7537
spec 6312 1 6313
spec 7516 17 7546
subst 7545 7536 7524 7547 7543
subst 7529 7536 7530 7544 7548
subst 7529 7530 7496 7535 7549
refl 7525
law 7551
subst 7528 7524 7496 7550 7552
* 17 343
= 6400 7554
spec 7517 17 7518
spec 7555 7417 7556
subst 7495 7525 7497 7553 7557
subst 7495 7497 7416 7523 7558
refl 7492
law 7560
subst 7494 7486 7416 7559 7561
+ 1 7489
= 7490 7563
spec 53 6075 965
refl 7487
law 7566
subst 7564 6373 6075 7565 7567
subst 7491 7492 7480 7562 7568
* 6053 216
+ 7488 6400
= 7570 7571
* 6078 8
* 6078 5
+ 7574 6306
= 7573 7575
all 7576
spec 74 6075 965
spec 7577 51 7578
spec 7572 7417 7579
subst 7479 7487 7480 7569 7580
subst 7479 7480 7432 7485 7581
refl 7476
law 7583
subst 7478 7470 7432 7582 7584
+ 1 7473
= 7474 7586
= 7472 1
* 51 51
* 51 7417
+ 7589 7590
* 51 6051
+ 7589 7592
= 7593 1
+ 51 7590
+ 51 7592
= 7596 216
spec 56 7417 965
refl 7595
law 7599
subst 7597 7590 7417 7598 7600
+ 1 7592
= 7593 7602
spec 56 51 965
refl 7591
law 7605
subst 7603 7589 51 7604 7606
subst 7594 7595 7426 7601 7607
* 51 216
+ 7589 55
= 7609 7610
spec 6881 51 6882
spec 7611 7417 7612
subst 7588 7591 7426 7608 7613
refl 7471
law 7615
subst 7587 7469 7426 7614 7616
subst 7475 7476 7433 7585 7617
* 7428 1
+ 55 6400
= 7619 7620
spec 5581 6075 5582
spec 7621 7426 7622
subst 7431 7471 7433 7618 7623
subst 7431 7433 7420 7468 7624
* 7425 492
* 7428 7408
= 7627 7619
= 7408 1
+ 7417 51
+ 1 6051
= 7445 7631
spec 15 7417 965
spec 7632 51 7633
s 7417
+ 6051 51
= 1 7636
= 7636 1
+ 7417 0
s 7639
+ 6051 0
s 7641
= 7642 193
add0 7417
law 7644
refl 7640
law 7646
subst 7643 7639 7417 7645 7647
addS 7417 0
law 7649
subst 7638 7640 7635 7648 7650
refl 7630
law 7652
subst 7637 7630 7635 7651 7653
= 7408 193
refl 492
law 7656
subst 7655 70 7417 7541 7657
subst 7629 7635 7630 7654 7658
subst 7629 7630 7426 7634 7659
refl 7626
law 7661
subst 7628 492 7426 7660 7662
* 1 7408
= 7422 7664
= 7421 1
+ 6075 51
spec 7483 51 7484
s 6075
+ 6053 51
= 1 7670
= 7670 1
+ 6075 0
s 7673
+ 6053 0
s 7675
= 7676 193
add0 6075
law 7678
refl 7674
law 7680
subst 7677 7673 6075 7679 7681
addS 6075 0
law 7683
subst 7672 7674 7669 7682 7684
refl 7667
law 7686
subst 7671 7667 7669 7685 7687
= 7421 193
spec 7539 5 7540
refl 497
law 7691
subst 7689 69 6075 7690 7692
subst 7666 7669 7667 7688 7693
subst 7666 7667 7425 7668 7694
refl 498
law 7696
subst 7665 497 7425 7695 7697
subst 7424 7626 7427 7663 7698
subst 7424 7427 7420 7625 7699
subst 7423 498 7420 7700 7697
+ 7419 51
+ 6051 6053
+ 7434 7703
+ 7704 51
= 7705 1
+ 51 7418
+ 7416 7707
+ 7434 216
+ 51 7443
= 7709 7710
* 17 6081
+ 7712 8
+ 7712 1
+ 5 7714
= 7713 7715
all 7716
spec 34 7416 965
spec 7717 51 7718
spec 7711 7418 7719
+ 7418 51
+ 7416 7721
+ 7703 51
+ 7434 7723
= 7724 7443
= 7723 1
+ 7417 7425
+ 6051 216
= 7728 7460
spec 7452 51 7453
spec 7729 6075 7730
+ 7417 7667
+ 6051 7670
= 7733 7445
refl 7732
law 7735
subst 7734 7667 7425 7668 7736
+ 7703 1
+ 6051 7481
= 7738 7739
+ 6076 5
+ 7741 1
= 7742 7448
all 7743
spec 23 7417 965
spec 7744 6075 7745
spec 7740 51 7746
subst 7726 7732 7727 7737 7747
subst 7726 7727 7707 7731 7748
refl 7722
law 7750
subst 7725 7721 7707 7749 7751
+ 7704 1
+ 7434 7738
= 7753 7754
+ 7712 5
+ 7756 1
= 7757 7713
all 7758
spec 23 7416 965
spec 7759 7418 7760
spec 7755 51 7761
subst 7706 7722 7708 7752 7762
subst 7706 7708 7420 7720 7763
s 7419
= 1 7705
+ 7419 0
s 7767
+ 7704 0
s 7769
= 7770 193
add0 7419
law 7772
refl 7768
law 7774
subst 7771 7767 7419 7773 7775
addS 7419 0
law 7777
subst 7706 7768 7765 7776 7778
refl 7702
law 7780
subst 7766 7702 7765 7779 7781
= 7412 193
= 7411 1
* 1 6075
+ 7785 5
+ 1 7786
* 17 7787
* 5 6053
+ 7789 17
+ 5 7790
* 112 7791
= 7792 1
* 17 7786
+ 70 7794
* 112 7790
+ 148 7796
= 7797 1
+ 7417 7794
+ 6051 7796
= 7800 7445
= 7796 1
* 17 7785
+ 7803 69
* 112 7789
+ 7805 438
= 7806 1
+ 7416 69
+ 7434 438
= 7809 7443
refl 7808
law 7811
subst 7810 69 6075 7690 7812
+ 1 438
= 7806 7814
= 7805 1
* 17 6075
* 1 7817
* 5 6769
= 7819 59
= 6769 1
* 6075 17
spec 7555 17 7556
* 69 17
= 6775 6569
refl 7824
law 7826
subst 7825 69 6075 7690 7827
= 1 6775
* 438 1
* 112 70
= 7830 7831
spec 6312 5 6313
spec 7832 17 7833
subst 7829 7824 7817 7834 7827
subst 7821 7824 7822 7828 7835
subst 7821 7822 7415 7823 7836
refl 7818
law 7838
subst 7820 7817 7415 7837 7839
* 7417 6075
spec 7533 6075 7534
* 70 6075
* 148 6053
= 7844 6054
refl 7843
law 7846
subst 7845 70 7417 7541 7847
= 1 7844
spec 7516 6075 7546
subst 7849 7843 7803 7850 7847
subst 7816 7843 7841 7848 7851
subst 7816 7841 7818 7842 7852
subst 7816 7818 7416 7840 7853
refl 7804
law 7855
subst 7815 7803 7416 7854 7856
subst 7807 7808 7432 7813 7857
+ 7789 1
* 112 7859
+ 7805 343
= 7860 7861
spec 6279 7785 6280
spec 7862 5 7863
subst 7802 7804 7432 7858 7864
refl 7799
law 7866
subst 7801 7794 7432 7865 7867
+ 1 7796
= 7797 7869
refl 7795
law 7871
subst 7870 70 7417 7541 7872
subst 7798 7799 7438 7868 7873
spec 6279 1 6280
spec 5425 7786 7875
subst 7793 7795 7438 7874 7876
subst 7793 7438 7419 7455 7877
= 7411 343
= 7410 1
+ 7786 1
+ 7790 5
= 7882 1
+ 7785 13
+ 7789 8
+ 5 7859
= 7885 7886
* 17 6078
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 7785 965
spec 7893 1 7894
spec 7887 5 7895
+ 7785 8
+ 7789 18
= 7898 7859
refl 7897
law 7900
subst 7899 8 13 5626 7901
+ 7790 1
+ 7789 25
= 7903 7904
+ 7888 5
+ 7906 1
= 7907 7889
all 7908
spec 23 7785 965
spec 7909 5 7910
spec 7905 1 7911
subst 7883 7897 7884 7902 7912
subst 7883 7884 7787 7896 7913
= 7410 13
= 7409 1
* 5 7426
* 17 7429
= 7918 1
+ 5 7785
spec 4724 7785 4725
* 5 7417
+ 5409 7922
* 17 6051
+ 5412 7924
= 7925 1
+ 5 7922
+ 17 7924
= 7928 25
= 7924 1
* 64 17
spec 6382 17 6383
* 59 17
* 69 112
= 7934 6569
refl 7933
law 7936
subst 7935 59 64 7509 7937
= 1 7934
spec 84 17 7519
subst 7939 7933 7922 7940 7937
subst 7930 7933 7931 7938 7941
subst 7930 7931 7785 7932 7942
refl 7927
law 7944
subst 7929 7922 7785 7943 7945
+ 1 7924
= 7925 7947
refl 7923
law 7949
subst 7948 5409 5 5435 7950
subst 7926 7927 7920 7946 7951
spec 5442 7417 5443
subst 7919 7923 7920 7952 7953
subst 7919 7920 7786 7921 7954
= 7409 70
refl 493
law 7957
subst 7956 492 7426 7660 7958
subst 7916 7917 7786 7955 7959
refl 494
law 7961
subst 7915 493 7786 7960 7962
subst 7880 7881 7787 7914 7963
refl 495
law 7965
subst 7879 494 7787 7964 7966
subst 7784 7788 7419 7878 7967
refl 496
law 7969
subst 7783 495 7419 7968 7970
subst 7413 7765 7702 7782 7971
subst 7413 7702 7420 7764 7972
subst 7413 7420 498 7701 7973
gen 7974
gen 7975
gen 7976
mp 502 7407 7977
intro 7978
* 1578 5
* 2539 1
s 7981
= 7980 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
= 58 454
imp 7990 89
all 7991
spec 3407 193 965
spec 325 1 965
mp 325 7993 7994
= 113 127
imp 7996 89
all 7997
imp 7998 89
imp 721 186
imp 3242 8000
spec 7059 17 7060
spec 8001 112 8002
+ 193 5
= 8004 17
spec 507 5 965
+ 6 17
= 8007 1
+ 51 13
+ 168 5
= 1 8010
= 8010 1
+ 51 17
+ 8013 5
= 8014 1
+ 51 18
= 8016 216
refl 6912
law 8018
subst 8017 8 13 5626 8019
+ 8013 1
+ 51 25
= 8021 8022
spec 7464 5 7465
spec 8023 1 8024
subst 8015 6912 8009 8020 8025
= 8010 13
= 168 1
+ 5 51
spec 4724 51 4725
+ 17 51
= 1 8031
= 8031 1
+ 5 0
s 8034
+ 17 0
s 8036
= 8037 193
add0 5
law 8039
refl 8035
law 8041
subst 8038 8034 5 8040 8042
addS 5 0
law 8044
subst 8033 8035 6 8043 8045
refl 8029
law 8047
subst 8032 8029 6 8046 8048
subst 8028 8029 5577 8030 8049
refl 7
law 8051
subst 8027 6 5577 8050 8052
subst 8012 7462 8009 8026 8053
subst 8011 7 8009 8054 8052
+ 216 5
spec 7464 1 7465
spec 7463 5 8057
= 8007 42
= 6 1
+ 1 51
spec 15 1 965
spec 14 51 8062
= 1 8029
= 8029 1
+ 1 0
s 8066
= 8035 193
add0 1
law 8069
refl 8067
law 8071
subst 8068 8066 1 8070 8072
addS 1 0
law 8074
subst 8065 8067 193 8073 8075
refl 8061
law 8077
subst 8064 8061 193 8076 8078
subst 8060 8061 216 8063 8079
refl 8004
law 8081
subst 8059 193 216 8080 8082
subst 8008 8056 8009 8058 8083
subst 8008 8009 7 8055 8084
subst 8008 7 17 965 8085
mp 8005 8006 8086
intro 8087
mp 509 8003 8088
mp 7999 8089 965
mp 4746 7995 8090
* 3557 5
s 7330
= 8092 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
* 1578 1
* 1577 1577
* 1577 8102
s 8103
= 8101 8104
imp 8105 89
all 8106
= 216 1577
imp 8108 89
all 8109
imp 8110 89
spec 436 470 965
= 216 654
imp 8113 89
all 8114
imp 8115 89
imp 334 8116
imp 4924 8117
spec 341 168 965
spec 8118 454 8119
mp 4920 8120 4955
mp 3454 8121 965
mp 8111 8112 8122
* 649 776
s 8124
* 8125 5
s 7315
= 8126 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
* 647 17
* 647 3556
* 8135 8136
+ 8137 5
* 3557 8138
= 8139 8093
imp 8140 89
all 8141
imp 8142 89
* 388 5
* 388 1577
* 8144 8145
+ 8146 1
spec 8132 8147 965
* 1578 8147
* 2539 8146
s 8150
= 8149 8151
spec 8141 8146 965
= 8139 1
* 1578 8146
+ 8155 8101
* 3557 8137
+ 8157 8092
= 8158 1
+ 8155 8104
* 3556 3556
* 3556 8161
s 8162
+ 8157 8163
= 8164 1
* 599 8146
s 8166
+ 8155 8167
* 2452 8137
s 8169
+ 8157 8170
= 8171 1
+ 1578 599
* 8173 8146
s 8174
+ 3557 2452
* 8176 8137
s 8177
* 1 8137
s 8179
= 8178 8180
= 1 2568
= 2568 1
+ 388 168
* 8184 598
s 8185
+ 647 388
* 8187 605
s 8188
= 8189 1
+ 1577 599
s 8191
= 1 8176
+ 3557 1
+ 3556 1
s 8195
= 8194 8196
spec 11 1577 965
spec 8197 599 8198
refl 8173
law 8200
subst 8193 8173 8192 8199 8201
= 8189 193
* 8187 1
+ 657 393
= 8204 8205
+ 649 5
* 8207 1
+ 4161 59
= 8208 8209
all 8210
spec 80 388 965
spec 8211 168 8212
spec 8206 598 8213
refl 8186
law 8215
subst 8203 8185 8191 8214 8216
subst 8190 8192 8173 8202 8217
* 1 605
s 8219
= 2568 8220
+ 388 17
s 8222
= 1 8187
addS 388 17
law 8225
refl 8184
law 8227
subst 8224 8184 8223 8226 8228
= 649 193
+ 647 112
= 1 8231
refl 8222
law 8233
subst 8232 8222 127 965 8234
refl 647
law 8236
subst 8230 127 8222 8235 8237
subst 5589 8223 8184 8229 8238
refl 2539
law 8240
subst 8221 647 8184 8239 8241
subst 8183 8186 8173 8218 8242
subst 8182 2539 8173 8243 8241
refl 8175
law 8245
subst 8181 8173 2539 8244 8246
+ 8155 8166
s 8248
+ 8157 8169
s 8250
= 8251 193
= 1 8177
* 8176 1
* 3557 1
* 2452 1
+ 8255 8256
= 8254 8257
+ 8125 5
* 8259 1
* 8125 1
+ 8261 59
= 8260 8262
all 8263
spec 80 1578 965
spec 8264 599 8265
spec 8258 8146 8266
refl 8174
law 8268
subst 8253 8174 8248 8267 8269
refl 8249
law 8271
subst 8252 8248 8174 8270 8272
addS 8155 8166
law 8274
subst 8172 8249 8175 8273 8275
subst 8172 8175 8151 8247 8276
+ 8157 193
= 8164 8278
= 1 8169
= 8169 1
* 168 8144
* 598 8145
* 8282 8283
* 605 8136
* 1 8285
= 8286 8162
* 388 8135
= 1 8288
= 8288 1
* 168 5
* 388 8291
* 388 17
* 647 8293
= 8294 657
refl 8292
law 8296
subst 8295 8291 598 965 8297
+ 7789 6051
+ 6075 8299
+ 5 8300
= 1 8294
= 8294 1
+ 5 6075
* 6220 8304
* 5558 6058
= 8306 1
+ 8304 8299
+ 6058 1
+ 17 7481
= 8309 8310
spec 5315 6075 5316
spec 8311 8299 8312
* 51 8304
* 112 8304
+ 8314 8315
* 51 6058
* 127 6058
+ 8317 8318
= 8319 1
+ 8304 8315
+ 6058 8318
= 8322 8309
= 8318 1
+ 6051 7789
+ 1 6076
= 7449 8326
spec 15 6051 965
spec 8327 7789 8328
* 112 6075
+ 148 8330
* 127 6053
+ 146 8332
= 8333 1
+ 6051 8330
+ 6076 8332
= 8336 7449
= 8332 1
* 5 438
* 17 6046
= 8340 70
refl 8339
law 8342
subst 8341 438 6053 6474 8343
* 6051 17
* 6076 1
* 17 5922
= 8346 8347
spec 7517 112 7518
spec 8348 17 8349
* 148 17
* 146 112
= 8352 6569
refl 8351
law 8354
subst 8353 148 6051 6810 8355
= 1 8352
* 146 1
* 127 70
= 8358 8359
spec 6785 5 6786
spec 8360 17 8361
subst 8357 8351 8330 8362 8355
subst 8338 8351 8345 8356 8363
subst 8338 8345 8339 8350 8364
subst 8338 8339 7789 8344 8365
refl 8335
law 8367
subst 8337 8330 7789 8366 8368
+ 1 8332
= 8333 8370
refl 8331
law 8372
subst 8371 148 6051 6810 8373
subst 8334 8335 8325 8369 8374
* 127 25
+ 146 5922
= 8376 8377
* 454 8
+ 5924 5574
= 8379 8380
all 8381
spec 74 112 965
spec 8382 5 8383
spec 8378 6075 8384
subst 8324 8331 8325 8375 8385
subst 8324 8325 8299 8329 8386
refl 8321
law 8388
subst 8323 8315 8299 8387 8389
+ 1 8318
= 8319 8391
= 8317 1
* 51 6075
+ 217 8394
+ 1454 6856
= 8396 1
+ 5 8394
+ 17 6856
= 8399 25
spec 56 6075 965
refl 8398
law 8402
subst 8400 8394 6075 8401 8403
+ 1 6856
= 8396 8405
refl 8395
law 8407
subst 8406 217 5 6870 8408
subst 8397 8398 8304 8404 8409
spec 6877 6075 6883
subst 8393 8395 8304 8410 8411
refl 8316
law 8413
subst 8392 8314 8304 8412 8414
subst 8320 8321 8308 8390 8415
spec 6978 8304 6979
subst 8307 8316 8308 8416 8417
subst 8307 8308 8301 8313 8418
* 6220 8291
* 5558 8293
= 8421 6976
= 8293 1
* 8013 5
* 6220 17
= 8425 1
+ 217 69
+ 1454 438
= 8428 1
+ 5 69
+ 17 438
= 8431 25
refl 8430
law 8433
subst 8432 69 6075 7690 8434
= 8428 7814
refl 8427
law 8437
subst 8436 217 5 6870 8438
subst 8429 8430 8304 8435 8439
= 6957 6960
spec 5581 17 5582
spec 8441 5 8442
subst 8426 8427 8304 8440 8443
= 8293 7417
= 388 1
spec 3046 51 3047
= 1 6428
= 6428 1
= 6433 193
add0 17
law 8451
refl 8037
law 8453
subst 8450 8036 17 8452 8454
addS 17 0
law 8456
subst 8449 8037 168 8455 8457
refl 8031
law 8459
subst 8448 8031 168 8458 8460
subst 8446 8031 8013 8447 8461
refl 8291
law 8463
subst 8445 168 8013 8462 8464
subst 8423 8424 8304 8444 8465
refl 8420
law 8467
subst 8422 8291 8304 8466 8468
* 1 8293
= 8294 8470
subst 8471 388 6220 6446 8297
subst 8303 8420 8305 8469 8472
subst 8303 8305 8301 8419 8473
subst 8302 8292 8301 8474 8297
+ 5 6051
* 8013 8476
+ 17 6076
* 6220 8478
= 8479 1
+ 6075 7789
+ 8476 8481
+ 6053 7888
+ 8478 8483
= 8484 1
+ 6051 8481
+ 5 8486
+ 6076 8483
+ 17 8488
= 8489 25
= 8488 1
+ 6075 8325
+ 6076 7888
+ 6053 8493
= 8494 7481
refl 8492
law 8496
subst 8495 8325 8299 8329 8497
+ 6076 7481
+ 6053 7449
= 8499 8500
+ 6191 8
+ 6191 1
+ 5 8503
= 8502 8504
all 8505
spec 34 6051 965
spec 8506 6075 8507
spec 8501 7789 8508
subst 8491 8492 8300 8498 8509
refl 8487
law 8511
subst 8490 8486 8300 8510 8512
+ 8478 1
+ 17 7449
= 8514 8515
spec 5315 6051 5316
spec 8516 8481 8517
subst 8485 8487 8301 8513 8518
* 51 8476
* 17 8476
+ 8520 8521
* 51 8478
* 112 8478
+ 8523 8524
= 8525 1
+ 8476 8521
+ 8478 8524
= 8528 8514
= 8524 1
+ 69 7924
* 112 6076
+ 438 8532
= 8533 1
+ 6075 7924
+ 6053 8532
= 8536 7481
= 8532 1
* 6075 112
spec 7555 112 7556
* 438 127
= 8541 5914
refl 7934
law 8543
subst 8542 69 6075 7690 8544
= 1 8541
spec 7832 112 7833
subst 8546 7934 7924 8547 8544
subst 8538 7934 8539 8545 8548
subst 8538 8539 7789 8540 8549
refl 8535
law 8551
subst 8537 7924 7789 8550 8552
+ 1 8532
= 8533 8554
refl 8531
law 8556
subst 8555 69 6075 7690 8557
subst 8534 8535 8481 8553 8558
* 112 25
+ 438 343
= 8560 8561
spec 6279 5 6280
spec 8562 6051 8563
subst 8530 8531 8481 8559 8564
refl 8527
law 8566
subst 8529 8521 8481 8565 8567
+ 1 8524
= 8525 8569
= 8523 1
+ 217 7592
* 51 6076
+ 1454 8573
= 8574 1
+ 5 7592
+ 17 8573
= 8577 25
spec 56 6051 965
refl 8576
law 8580
subst 8578 7592 6051 8579 8581
+ 1 8573
= 8574 8583
refl 8572
law 8585
subst 8584 217 5 6870 8586
subst 8575 8576 8476 8582 8587
spec 6877 6051 6883
subst 8571 8572 8476 8588 8589
refl 8522
law 8591
subst 8570 8520 8476 8590 8592
subst 8526 8527 8482 8568 8593
spec 8441 8476 8442
subst 8480 8522 8482 8594 8595
subst 8480 8482 8301 8519 8596
* 8013 8144
* 6220 8135
= 8599 6957
= 8135 1
* 6220 5
* 5558 17
= 8603 1
+ 217 148
+ 1454 146
= 8606 1
+ 5 148
+ 17 146
= 8609 25
refl 8608
law 8611
subst 8610 148 6051 6810 8612
+ 1 146
= 8606 8614
refl 8605
law 8616
subst 8615 217 5 6870 8617
subst 8607 8608 8476 8613 8618
spec 6978 5 6979
subst 8604 8605 8476 8619 8620
= 8135 7417
refl 8144
law 8623
subst 8622 388 6220 6446 8624
subst 8601 8602 8476 8621 8625
refl 8598
law 8627
subst 8600 8144 8476 8626 8628
* 1 8135
= 8288 8630
refl 8282
law 8632
subst 8631 168 8013 8462 8633
subst 8290 8598 8477 8629 8634
subst 8290 8477 8301 8597 8635
subst 8290 8301 8292 8475 8636
subst 8290 8292 1577 8298 8637
subst 8289 8282 1577 8638 8633
* 3556 1
= 8640 8162
= 1 8285
= 8285 1
* 598 388
* 8644 1577
* 605 647
* 8646 3556
* 1 3556
= 8647 8648
* 605 1
= 8650 8219
spec 66 598 965
spec 8651 388 8652
refl 8645
law 8654
subst 8649 8644 1577 8653 8655
= 1 8647
* 8646 1
* 605 657
= 8658 8659
* 776 5
* 8661 1
* 776 59
= 8662 8663
all 8664
spec 86 598 965
spec 8665 388 8666
spec 8660 1577 8667
subst 8657 8645 8283 8668 8655
subst 8643 8645 8102 8656 8669
refl 8283
law 8671
subst 8642 8283 8102 8670 8672
refl 8103
law 8674
subst 8641 8102 8283 8673 8675
subst 8287 1577 8282 8639 8676
* 8135 1
* 2452 8678
* 8288 8650
= 8679 8680
* 2498 59
* 776 1
* 654 8683
= 8682 8684
all 8685
* 4157 59
* 1017 70
= 8687 8688
all 8689
all 8690
spec 444 168 965
spec 8691 598 8692
spec 8686 8144 8693
spec 8681 8145 8694
subst 8281 8284 8103 8677 8695
refl 8166
law 8697
subst 8280 8166 8103 8696 8698
refl 8160
law 8700
subst 8279 8103 8166 8699 8701
subst 8165 8168 8151 8277 8702
+ 8157 1
= 8158 8704
refl 8156
law 8706
subst 8705 8101 8104 965 8707
subst 8159 8160 8151 8703 8708
+ 8137 1
* 3557 8710
+ 8157 8255
= 8711 8712
* 8125 8
+ 8126 8261
= 8714 8715
all 8716
spec 74 1578 965
spec 8717 8146 8718
spec 8713 1 8719
subst 8154 8156 8151 8709 8720
mp 8152 8153 8721
intro 8722
mp 8143 8148 8723
intro 8724
mp 8134 965 8725
intro 8726
gen 8727
mp 8107 8123 8728
intro 8729
dne 8730
mp 8100 965 8731
intro 8732
gen 8733
mp 7992 8091 8734
intro 8735
dne 8736
mp 7989 965 8737
intro 8738
gen 8739
mp 468 965 8740
intro 8741
dne 8742
intro 8743
intro 8744
intro 8745
intro 8746
gen 8747
gen 8748
gen 8749
gen 8750
mp 491 7979 8751
intro 8752
* 6046 69
= 8754 1
* 112 83
* 112 69
* 127 8757
= 8758 1
* 112 6381
* 146 148
= 1 8761
spec 8360 70 8361
refl 440
law 8764
subst 8762 440 8760 8763 8765
= 8758 5922
= 8757 1
* 17 148
= 1 8769
= 8769 1
= 8769 70
refl 6381
law 8773
subst 8772 70 7417 7541 8774
subst 8771 7922 7785 7943 8775
subst 8770 6381 7785 8776 8774
* 17 64
= 8330 1
* 1 69
= 8339 59
refl 8780
law 8782
subst 8781 69 6075 7690 8783
* 7417 5
spec 7533 5 7534
* 70 5
= 8351 7417
refl 8787
law 8789
subst 8788 70 7417 7541 8790
= 1 8351
spec 7516 5 7546
subst 8792 8787 8778 8793 8790
subst 8779 8787 8785 8791 8794
subst 8779 8785 8780 8786 8795
subst 8779 8780 7785 8784 8796
= 8757 343
refl 83
law 8799
subst 8798 59 64 7509 8800
subst 8768 8778 7785 8797 8801
subst 8768 7785 6381 8777 8802
refl 8756
law 8804
subst 8767 83 6381 8803 8805
subst 8759 8760 440 8766 8806
spec 6784 59 6787
subst 8755 8756 440 8807 8808
gen 8809
gen 8810
gen 8811
gen 8812
mp 445 8753 8813
intro 8814
spec 427 1 965
mp 334 8816 965
* 168 1
* 17 7414
s 8819
= 8818 8820
imp 8821 89
all 8822
imp 8823 89
s 59
* 6 8825
= 8826 431
spec 8822 8825 965
s 64
* 193 8829
* 1 1
* 1 8831
s 8832
= 8830 8833
subst 263 5 193 965 1919
* 6 5
s 8836
* 270 8837
= 8838 1
+ 8831 8832
+ 8831 8840
+ 8831 8841
+ 1 8842
+ 1 8843
+ 1 8844
+ 51 8845
+ 51 8846
* 193 193
* 193 8848
s 8849
* 6 6
* 6 8851
s 8852
= 1 8853
= 8853 1
+ 8846 51
+ 429 430
+ 429 8857
+ 429 8858
+ 5 8859
+ 5 8860
+ 5 8861
+ 51 8862
+ 8863 51
= 8864 1
+ 8845 51
+ 51 8866
+ 8862 51
+ 51 8868
= 8869 216
= 8868 1
+ 51 8844
+ 1 8872
spec 6913 8844 6915
+ 8844 51
+ 1 8875
+ 8861 51
+ 5 8877
= 8878 8
= 8877 1
+ 51 8843
+ 1 8881
spec 6913 8843 6915
+ 8843 51
+ 1 8884
+ 8860 51
+ 5 8886
= 8887 8
= 8886 1
+ 51 8842
+ 1 8890
spec 6913 8842 6915
+ 8842 51
+ 1 8893
+ 8859 51
+ 5 8895
= 8896 8
= 8895 1
+ 51 8841
+ 8831 8899
+ 429 216
+ 429 1
+ 51 8902
= 8901 8903
+ 7414 8
+ 7414 1
+ 5 8906
= 8905 8907
all 8908
spec 34 8831 965
spec 8909 51 8910
spec 8904 8841 8911
+ 8841 51
+ 8831 8913
+ 8858 51
+ 429 8915
= 8916 8902
= 8915 1
+ 51 8840
+ 8831 8919
spec 8904 8840 8911
+ 8840 51
+ 8831 8922
+ 8857 51
+ 429 8924
= 8925 8902
= 8924 1
+ 51 8832
+ 8831 8928
spec 8904 8832 8911
+ 8832 51
+ 8831 8931
+ 430 51
+ 429 8933
= 8934 8902
+ 430 1
+ 1 430
= 8936 8937
spec 15 8832 965
spec 8938 51 8939
refl 8932
law 8941
subst 8935 8931 8928 8940 8942
+ 8857 1
+ 429 8936
= 8944 8945
+ 7414 5
+ 8947 1
= 8948 8905
all 8949
spec 23 8831 965
spec 8950 8832 8951
spec 8946 51 8952
subst 8927 8932 8929 8943 8953
subst 8927 8929 8919 8930 8954
refl 8923
law 8956
subst 8926 8922 8919 8955 8957
+ 8858 1
+ 429 8944
= 8959 8960
spec 8950 8840 8951
spec 8961 51 8962
subst 8918 8923 8920 8958 8963
subst 8918 8920 8899 8921 8964
refl 8914
law 8966
subst 8917 8913 8899 8965 8967
+ 8859 1
+ 429 8959
= 8969 8970
spec 8950 8841 8951
spec 8971 51 8972
subst 8898 8914 8900 8968 8973
subst 8898 8900 8890 8912 8974
refl 8894
law 8976
subst 8897 8893 8890 8975 8977
+ 8860 1
+ 5 8969
= 8979 8980
spec 22 8842 5358
spec 8981 51 8982
subst 8889 8894 8891 8978 8983
subst 8889 8891 8881 8892 8984
refl 8885
law 8986
subst 8888 8884 8881 8985 8987
+ 8861 1
+ 5 8979
= 8989 8990
spec 22 8843 5358
spec 8991 51 8992
subst 8880 8885 8882 8988 8993
subst 8880 8882 8872 8883 8994
refl 8876
law 8996
subst 8879 8875 8872 8995 8997
+ 8862 1
+ 5 8989
= 8999 9000
spec 22 8844 5358
spec 9001 51 9002
subst 8871 8876 8873 8998 9003
subst 8871 8873 8846 8874 9004
refl 8867
law 9006
subst 8870 8866 8846 9005 9007
+ 8863 1
+ 51 8999
= 9009 9010
spec 7464 8845 7465
spec 9011 51 9012
subst 8865 8867 8847 9008 9013
s 8846
= 1 8864
+ 8846 0
s 9017
+ 8863 0
s 9019
= 9020 193
add0 8846
law 9022
refl 9018
law 9024
subst 9021 9017 8846 9023 9025
addS 8846 0
law 9027
subst 8865 9018 9015 9026 9028
refl 8856
law 9030
subst 9016 8856 9015 9029 9031
= 8853 193
= 8852 1
+ 1 8831
+ 1 9035
+ 51 9036
* 216 9037
+ 5 429
+ 5 9039
+ 51 9040
* 5577 9041
= 9042 1
+ 1 8841
+ 9037 9044
+ 5 8858
+ 9041 9046
= 9047 1
+ 9036 9044
+ 51 9049
+ 9040 9046
+ 51 9051
= 9052 216
= 9051 1
+ 9035 9044
+ 1 9055
+ 9039 9046
+ 5 9057
= 9058 8
= 9057 1
+ 8831 9044
+ 1 9061
+ 429 9046
+ 5 9063
= 9064 8
+ 429 8
+ 5 8902
= 9066 9067
spec 8909 1 8910
spec 9068 8841 9069
refl 9062
law 9071
subst 9065 9061 8843 9070 9072
+ 9039 1
= 9074 9067
spec 22 8831 5358
spec 9075 9044 9076
subst 9060 9062 8844 9073 9077
refl 9056
law 9079
subst 9059 9055 8844 9078 9080
+ 9040 1
+ 5 9074
= 9082 9083
spec 22 9035 5358
spec 9084 9044 9085
subst 9054 9056 8845 9081 9086
refl 9050
law 9088
subst 9053 9049 8845 9087 9089
+ 9041 1
+ 51 9082
= 9091 9092
spec 7464 9036 7465
spec 9093 9044 9094
subst 9048 9050 8846 9090 9095
* 51 9037
* 1 9037
+ 9097 9098
* 51 9041
* 5 9041
+ 9100 9101
= 9102 1
+ 9037 9098
+ 9041 9101
= 9105 9091
= 9101 1
* 1 9036
+ 52 9108
* 5 9040
+ 5409 9110
= 9111 1
+ 1 9108
+ 5 9110
= 9114 8
= 9110 1
* 1 9035
+ 8831 9117
* 5 9039
+ 429 9119
= 9120 8902
* 5 8
+ 429 59
= 9122 9123
spec 73 1 5463
spec 9124 8831 9125
refl 9118
law 9127
subst 9121 9117 8840 9126 9128
spec 9124 9035 9125
subst 9116 9118 8841 9129 9130
refl 9113
law 9132
subst 9115 9108 8841 9131 9133
+ 1 9110
= 9111 9135
refl 9109
law 9137
subst 9136 52 1 5471 9138
subst 9112 9113 9044 9134 9139
spec 5478 9036 5479
subst 9107 9109 9044 9140 9141
refl 9104
law 9143
subst 9106 9098 9044 9142 9144
+ 1 9101
= 9102 9146
= 9100 1
* 51 9036
+ 7589 9149
* 51 9040
+ 7589 9151
= 9152 1
+ 51 9149
+ 51 9151
= 9155 216
= 9151 1
* 51 9035
+ 55 9158
* 51 9039
+ 217 9160
= 9161 1
+ 1 9158
+ 5 9160
= 9164 8
= 9160 1
* 51 8831
+ 55 9167
* 51 429
+ 217 9169
= 9170 1
+ 1 9167
+ 5 9169
= 9173 8
spec 56 8831 965
refl 9172
law 9176
subst 9174 9167 8831 9175 9177
+ 1 9169
= 9170 9179
refl 9168
law 9181
subst 9180 55 1 5981 9182
subst 9171 9172 9035 9178 9183
spec 6881 1 6882
spec 6880 8831 9185
subst 9166 9168 9035 9184 9186
refl 9163
law 9188
subst 9165 9158 9035 9187 9189
+ 1 9160
= 9161 9191
refl 9159
law 9193
subst 9192 55 1 5981 9194
subst 9162 9163 9036 9190 9195
spec 6880 9035 9185
subst 9157 9159 9036 9196 9197
refl 9154
law 9199
subst 9156 9149 9036 9198 9200
+ 1 9151
= 9152 9202
refl 9150
law 9204
subst 9203 7589 51 7604 9205
subst 9153 9154 9037 9201 9206
spec 7611 9036 7612
subst 9148 9150 9037 9207 9208
refl 9099
law 9210
subst 9147 9097 9037 9209 9211
subst 9103 9104 9045 9145 9212
spec 5581 1 5582
spec 5580 9037 9214
subst 9043 9099 9045 9213 9215
subst 9043 9045 8846 9096 9216
* 216 8848
* 5577 8851
= 9219 5578
= 8851 1
* 216 216
* 5577 5577
= 9223 1
+ 216 9035
spec 7463 9035 8057
* 1 216
+ 7609 9227
* 51 5577
* 5 5577
+ 9229 9230
= 9231 1
+ 216 9227
+ 5577 9230
= 9234 7462
= 9230 1
+ 52 8831
+ 5409 429
+ 1 429
= 9238 9239
refl 9237
law 9241
subst 9240 52 1 5471 9242
spec 5478 1 5479
subst 9236 9237 9035 9243 9244
refl 9233
law 9246
subst 9235 9227 9035 9245 9247
+ 1 9230
= 9231 9249
= 9229 1
+ 7589 217
= 9252 1
+ 51 55
+ 51 217
= 9255 216
refl 9254
law 9257
subst 9256 55 1 5981 9258
+ 1 217
= 9252 9260
refl 7610
law 9262
subst 9261 7589 51 7604 9263
subst 9253 9254 216 9259 9264
spec 7611 1 7612
subst 9251 7610 216 9265 9266
refl 9228
law 9268
subst 9250 7609 216 9267 9269
subst 9232 9233 9225 9248 9270
spec 5580 216 9214
subst 9224 9228 9225 9271 9272
subst 9224 9225 9037 9226 9273
* 216 193
* 5577 6
= 9276 5578
refl 9275
law 9278
subst 9277 193 216 8080 9279
* 1 6
= 8851 9281
refl 8848
law 9283
subst 9282 193 216 8080 9284
subst 9221 9275 9222 9280 9285
subst 9221 9222 9037 9274 9286
refl 9218
law 9288
subst 9220 8848 9037 9287 9289
* 1 8851
= 8852 9291
refl 8849
law 9293
subst 9292 193 216 8080 9294
subst 9034 9218 9038 9290 9295
subst 9034 9038 8846 9217 9296
refl 8850
law 9298
subst 9033 8849 8846 9297 9299
subst 8855 9015 8856 9032 9300
subst 8855 8856 8847 9014 9301
subst 8854 8850 8847 9302 9299
+ 51 216
+ 51 9035
* 9304 9305
+ 51 5577
+ 51 9039
* 9307 9308
= 9309 1
+ 1 9044
+ 51 9311
+ 9305 9312
+ 5 9046
+ 51 9314
+ 9308 9315
= 9316 1
+ 9035 9312
+ 51 9318
+ 9039 9315
+ 51 9320
= 9321 216
= 9320 1
+ 8831 9312
+ 1 9324
+ 429 9315
+ 5 9326
= 9327 8
= 9326 1
+ 8831 9311
+ 51 9330
+ 429 9314
+ 51 9332
= 9333 216
= 9332 1
spec 9068 9044 9069
subst 9335 9062 8844 9073 9336
refl 9331
law 9338
subst 9334 9330 8844 9337 9339
spec 8904 9311 8911
subst 9329 9331 8872 9340 9341
refl 9325
law 9343
subst 9328 9324 8872 9342 9344
spec 9075 9312 9076
subst 9323 9325 8873 9345 9346
subst 9323 8873 8846 8874 9347
refl 9319
law 9349
subst 9322 9318 8846 9348 9350
+ 9308 1
+ 51 9074
= 9352 9353
spec 7464 9035 7465
spec 9354 9312 9355
subst 9317 9319 8847 9351 9356
* 51 9305
* 216 9305
+ 9358 9359
* 51 9308
* 5577 9308
+ 9361 9362
= 9363 1
+ 9305 9359
+ 9308 9362
= 9366 9352
= 9362 1
+ 1 8840
+ 9305 9369
+ 5 8857
+ 9308 9371
= 9372 1
+ 9035 9369
+ 51 9374
+ 9039 9371
+ 51 9376
= 9377 216
= 9376 1
+ 8831 9369
+ 1 9380
+ 429 9371
+ 5 9382
= 9383 8
spec 9068 8840 9069
refl 9381
law 9386
subst 9384 9380 9044 9385 9387
spec 9075 9369 9076
subst 9379 9381 9311 9388 9389
refl 9375
law 9391
subst 9378 9374 9311 9390 9392
spec 9354 9369 9355
subst 9373 9375 9312 9393 9394
* 1 9305
+ 9358 9396
* 5 9308
+ 9361 9398
= 9399 1
+ 9305 9396
+ 9308 9398
= 9402 9352
= 9398 1
+ 52 9117
+ 5409 9119
= 9406 1
+ 1 9117
+ 5 9119
= 9409 8
refl 9408
law 9411
subst 9410 9117 8840 9126 9412
+ 1 9119
= 9406 9414
refl 9405
law 9416
subst 9415 52 1 5471 9417
subst 9407 9408 9369 9413 9418
spec 5478 9035 5479
subst 9404 9405 9369 9419 9420
refl 9401
law 9422
subst 9403 9396 9369 9421 9423
+ 1 9398
= 9399 9425
= 9361 1
+ 7589 9158
+ 7589 9160
= 9429 1
+ 51 9158
+ 51 9160
= 9432 216
refl 9431
law 9434
subst 9433 9158 9035 9187 9435
= 9429 9191
refl 9428
law 9438
subst 9437 7589 51 7604 9439
subst 9430 9431 9305 9436 9440
spec 7611 9035 7612
subst 9427 9428 9305 9441 9442
refl 9397
law 9444
subst 9426 9358 9305 9443 9445
subst 9400 9401 9370 9424 9446
spec 5580 9305 9214
subst 9368 9397 9370 9447 9448
subst 9368 9370 9312 9395 9449
refl 9365
law 9451
subst 9367 9359 9312 9450 9452
+ 1 9362
= 9363 9454
refl 9360
law 9456
subst 9455 9358 9305 9443 9457
subst 9364 9365 9313 9453 9458
* 9307 1
+ 55 5578
= 9460 9461
spec 5581 216 5582
spec 9462 9305 9463
subst 9310 9360 9313 9459 9464
subst 9310 9313 8847 9357 9465
* 193 1
s 9467
* 9304 9468
* 9307 8837
= 9470 9460
= 8837 1
+ 9035 51
+ 9039 51
= 9474 1
+ 51 8831
+ 1 9476
spec 6913 8831 6915
+ 8831 51
+ 1 9479
+ 429 51
+ 5 9481
= 9482 8
= 8902 9239
spec 15 8831 965
spec 9484 51 9485
refl 9480
law 9487
subst 9483 9479 9476 9486 9488
spec 9075 51 9076
subst 9475 9480 9477 9489 9490
subst 9475 9477 9305 9478 9491
s 9035
= 1 9474
+ 9035 0
s 9495
+ 9039 0
s 9497
= 9498 193
add0 9035
law 9500
refl 9496
law 9502
subst 9499 9495 9035 9501 9503
addS 9035 0
law 9505
subst 9475 9496 9493 9504 9506
refl 9473
law 9508
subst 9494 9473 9493 9507 9509
= 8837 193
= 8836 1
* 216 1
* 5577 5
= 9514 1
+ 55 8831
+ 217 429
= 9517 9239
refl 9516
law 9519
subst 9518 55 1 5981 9520
spec 5580 1 9214
subst 9515 9516 9035 9521 9522
= 8836 64
refl 9467
law 9525
subst 9524 193 216 8080 9526
subst 9512 9513 9035 9523 9527
refl 9468
law 9529
subst 9511 9467 9035 9528 9530
subst 9472 9493 9473 9510 9531
subst 9472 9473 9305 9492 9532
refl 9469
law 9534
subst 9471 9468 9305 9533 9535
* 1 8837
= 8838 9537
s 193
= 270 1
+ 216 51
+ 5577 51
= 9542 1
+ 51 8061
+ 51 8029
= 9545 216
refl 9544
law 9547
subst 9546 8061 216 8063 9548
spec 7463 51 8057
subst 9543 9544 9304 9549 9550
s 216
= 1 9542
+ 216 0
s 9554
+ 5577 0
s 9556
= 9557 193
add0 216
law 9559
refl 9555
law 9561
subst 9558 9554 216 9560 9562
addS 216 0
law 9564
subst 9543 9555 9552 9563 9565
refl 9541
law 9567
subst 9553 9541 9552 9566 9568
= 270 193
refl 9539
law 9571
subst 9570 193 216 8080 9572
subst 9540 9552 9541 9569 9573
subst 9540 9541 9304 9551 9574
* 9539 9468
refl 9576
law 9577
subst 9538 9539 9304 9575 9578
subst 8839 9469 9306 9536 9579
subst 8839 9306 8847 9466 9580
subst 8839 8847 8850 9303 9581
subst 8834 193 5 8835 9582
mp 8827 8828 9583
intro 9584
mp 8824 965 9585
intro 9586
gen 9587
mp 196 8817 9588
intro 9589
dne 9590
intro 9591
gen 9592
mp 437 8815 9593
intro 9594
spec 198 1 965
= 0 1
imp 9597 89
imp 334 9598
spec 189 0 965
spec 9599 1 9600
mp 334 9601 965
subst 1878 1 0 965 4287
mp 9597 9602 9603
intro 9604
mp 192 9596 9605
intro 9606
gen 9607
mp 428 9595 9608
intro 9609
imp 415 89
all 9611
= 3950 17
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 702 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
* 193 5
spec 405 9623 965
spec 9622 17 9624
imp 710 89
all 9626
imp 9627 89
spec 9626 1 965
imp 3957 710
* 471 1
+ 9631 5
= 9632 598
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 1179 9637
imp 9638 89
imp 9639 1188
all 9640
= 408 605
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 241 9646
imp 9647 89
= 605 243
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 241 9653
imp 9654 89
imp 9648 9655
all 9656
all 9657
spec 419 112 965
spec 9658 17 9659
spec 9641 5 9660
spec 9630 1 9661
mp 415 9662 965
mp 250 9629 9663
intro 9664
mp 9628 965 9665
intro 9666
gen 9667
mp 9612 9625 9668
intro 9669
dne 9670
gen 9671
gen 9672
gen 9673
mp 426 9610 9674
intro 9675
mp 414 965 4096
intro 9677
dne 9678
mp 241 965 9679
mp 412 965 965
intro 9681
intro 9682
mp 414 965 9683
intro 9684
dne 9685
spec 550 1 965
= 454 1
= 1 4109
subst 9689 408 127 965 4120
subst 9688 408 243 4121 9690
mp 244 9687 9691
intro 9692
mp 552 965 9693
intro 9694
gen 9695
mp 411 9686 9696
intro 9697
dne 9698
mp 247 9680 9699
intro 9700
intro 9701
gen 9702
gen 9703
gen 9704
gen 9705
mp 420 9676 9706
intro 9707
= 394 168
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 392 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 404 9718
all 9719
= 7 168
imp 9721 89
all 9722
imp 9723 89
+ 8818 5
= 9725 0
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
ind 404
+ 58 0
= 9737 0
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 325 9742
imp 9743 89
spec 9733 0 965
mp 325 965 7994
* 193 0
+ 9747 0
= 9748 0
spec 9739 0 965
* 6 0
+ 9751 0
= 9752 1
mul0 193
law 9754
add0 9747
law 9756
subst 9753 9747 0 9755 9757
mp 9749 9750 9758
intro 9759
mp 9741 9746 9760
intro 9761
mp 9744 9745 9762
intro 9763
mp 9735 9736 9764
+ 657 5
= 9766 388
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 7082 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
mp 398 965 965
intro 9777
intro 9778
mp 400 965 9779
intro 9780
dne 9781
+ 4161 5
= 9783 647
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 7173 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
= 6 388
imp 9794 89
= 1498 647
imp 9796 89
all 9797
imp 9798 89
+ 657 168
= 9800 388
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
spec 9791 6 965
imp 8028 89
= 900 5
imp 9810 89
all 9811
imp 9812 89
imp 9809 9813
imp 1547 9814
spec 210 6 965
spec 9815 388 9816
mp 3263 9817 965
mp 9795 9818 965
mp 9799 965 9819
+ 393 6
= 9821 168
spec 9802 1 965
+ 654 168
= 9824 1
s 394
s 4143
= 9827 193
refl 9826
law 9829
subst 9828 394 17 965 9830
addS 393 5
law 9832
subst 9825 9826 168 9831 9833
mp 9822 9823 9834
intro 9835
mp 9804 9820 9836
intro 9837
mp 9807 9808 9838
intro 9839
mp 9793 965 9840
intro 9841
+ 657 0
= 9843 388
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 4924 9848
imp 9849 89
spec 9791 0 965
spec 325 112 965
mp 4924 965 9852
* 388 193
+ 9854 0
= 9855 168
spec 9845 193 965
+ 4592 0
= 9858 1
+ 393 388
= 4433 1
+ 64 1
+ 64 168
= 9862 9863
= 1 647
= 1 168
refl 6
law 9867
subst 9866 6 388 965 9868
refl 388
law 9870
subst 9865 388 6 9869 9871
+ 58 6
refl 9873
law 9874
subst 9864 6 388 9872 9875
subst 9861 9821 168 9834 9876
mulS 388 1
law 9878
add0 9854
law 9880
subst 9859 9854 9860 9879 9881
subst 9859 9860 168 9877 9882
mp 9856 9857 9883
intro 9884
mp 9847 9853 9885
intro 9886
mp 9850 9851 9887
intro 9888
mp 9793 965 9889
intro 9890
mp 9795 9842 9891
intro 9892
dne 9893
mp 9793 965 9894
intro 9895
gen 9896
mp 397 9782 9897
intro 9898
dne 9899
intro 9900
mp 400 965 4322
intro 9902
dne 9903
mp 392 9901 9904
mp 9776 965 9905
intro 9906
gen 9907
mp 403 965 9908
intro 9909
dne 9910
intro 9911
gen 9912
mp 9720 9765 9913
gen 9914
mp 406 9708 9915
intro 9916
= 8 388
imp 9918 89
all 9919
imp 9920 89
imp 9921 373
imp 334 9922
all 9923
imp 9924 377
imp 9925 89
imp 9926 89
imp 334 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 385 9932
all 9933
= 8 0
imp 9935 89
all 9936
imp 9937 89
imp 9938 373
imp 334 9939
all 9940
imp 9941 200
imp 9942 89
imp 9943 89
imp 334 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
ind 385
= 59 168
imp 9951 89
all 9952
imp 9953 89
imp 9938 9954
imp 334 9955
all 9956
imp 102 89
imp 9957 9958
imp 9959 89
imp 9960 89
imp 325 9961
imp 9962 89
spec 9947 193 965
= 216 0
imp 9965 89
all 9966
imp 9967 89
spec 181 0 965
imp 108 334
imp 330 9970
all 9971
spec 125 51 965
spec 9972 1 9973
spec 9971 0 9974
mp 334 9975 965
mp 9938 9976 965
mp 9968 9969 9977
intro 9978
dne 9979
intro 9980
intro 9981
gen 9982
mp 9957 965 9983
mp 102 9984 3932
intro 9985
mp 9960 9746 9986
intro 9987
mp 9963 9964 9988
intro 9989
mp 9949 9950 9990
= 8 647
imp 9992 89
all 9993
imp 9994 89
imp 9995 373
imp 334 9996
all 9997
imp 721 89
imp 9998 9999
imp 10000 89
imp 10001 89
imp 334 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
* 5 168
= 216 10008
imp 10009 89
all 10010
imp 10011 89
* 17 388
= 59 10013
imp 10014 89
all 10015
imp 10016 89
imp 9921 10017
imp 334 10018
all 10019
= 113 10008
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10020 10025
imp 10026 89
imp 10027 89
imp 10012 10028
imp 10029 89
spec 10005 9281 965
= 216 168
imp 10032 89
all 10033
imp 10034 89
spec 341 1 965
spec 340 6 10036
mp 334 10037 965
spec 325 5 965
mp 10035 10038 10039
mp 10012 965 10040
imp 9866 89
= 70 112
imp 10043 89
all 10044
imp 10045 89
= 70 148
imp 10047 89
all 10048
imp 10049 89
imp 10046 10050
spec 354 1 965
spec 353 5 10052
spec 10051 168 10053
imp 453 260
imp 334 10055
spec 10056 1 965
mp 334 10057 965
spec 356 17 7296
spec 209 168 4698
mp 9921 10060 965
mp 10042 10061 965
mp 392 10059 10062
mp 369 10058 10063
mp 373 10054 10064
mp 10017 965 10065
intro 10066
= 64 10008
spec 10015 5 965
= 7417 10013
subst 1878 1 168 965 4287
* 1 388
= 393 10072
spec 66 168 965
spec 10073 5 10074
subst 10070 168 1 10071 10075
mp 10068 10069 10076
intro 10077
mp 10017 965 10078
intro 10079
mp 10042 10067 10080
intro 10081
dne 10082
intro 10083
intro 10084
gen 10085
mp 10020 965 10086
= 8 10008
imp 10088 89
all 10089
imp 10090 89
spec 3038 1 3039
spec 4865 9281 10092
mp 121 10093 965
spec 364 1 965
spec 363 6 10095
mp 10035 10096 10039
mp 10091 10094 10097
mp 10024 10087 10098
intro 10099
mp 10027 10041 10100
intro 10101
mp 10030 10031 10102
intro 10103
intro 10104
mp 121 965 965
intro 10106
intro 10107
mp 378 965 10108
intro 10109
dne 10110
mp 121 10105 10111
intro 10112
mp 376 965 965
intro 10114
intro 10115
mp 378 965 10116
intro 10117
dne 10118
mp 376 10113 10119
intro 10120
mp 379 965 965
intro 10122
intro 10123
mp 381 965 10124
intro 10125
dne 10126
mp 379 10121 10127
intro 10128
mp 381 965 3220
intro 10130
dne 10131
mp 334 10129 10132
intro 10133
mp 382 10134 965
mp 10007 965 10135
intro 10136
gen 10137
mp 384 965 10138
intro 10139
dne 10140
intro 10141
gen 10142
mp 9934 9991 10143
gen 10144
mp 387 9917 10145
intro 10146
+ 5412 1
= 10148 69
imp 10149 89
all 10150
imp 10151 89
= 25 5412
imp 10153 89
all 10154
imp 10155 89
= 113 6265
imp 10157 89
all 10158
imp 10159 89
+ 6265 1
= 10161 5
imp 10162 89
all 10163
imp 10164 89
imp 10165 121
imp 10160 10166
spec 4866 5409 4867
spec 10167 59 10168
= 5 5409
spec 4705 5409 4706
= 1 5412
refl 5409
law 10173
subst 10172 5409 5 5435 10174
mp 10170 10171 10175
mp 10156 10169 10176
= 10161 148
imp 10178 89
all 10179
imp 10180 89
imp 334 10181
imp 7104 10182
= 147 6276
imp 10184 89
all 10185
imp 10186 89
imp 108 10187
imp 4916 10188
all 10189
= 2754 112
imp 10191 89
all 10192
imp 10193 89
* 454 17
+ 10195 1
= 10196 148
imp 10197 89
all 10198
imp 10199 89
imp 108 10200
imp 10194 10201
all 10202
all 10203
spec 157 5 965
spec 10204 5 10205
spec 10190 51 10206
spec 10183 1 10207
mp 3255 10208 3257
mp 334 10209 965
mp 10152 10177 10210
intro 10211
gen 10212
gen 10213
mp 365 10147 10214
intro 10215
+ 8031 1
= 10217 8029
imp 10218 89
all 10219
imp 10220 89
= 6143 18
imp 10222 89
all 10223
imp 10224 89
imp 10225 4863
all 10226
spec 166 5 965
spec 10227 1 10228
spec 164 51 10229
= 169 8029
imp 10231 89
all 10232
imp 10233 89
= 10217 168
imp 10235 89
all 10236
imp 10237 89
+ 6428 1
= 10239 388
imp 10240 89
all 10241
imp 10242 89
= 10239 5
imp 10244 89
all 10245
imp 10246 89
imp 1547 10247
imp 10243 10248
+ 5590 1
= 10250 17
imp 10251 89
all 10252
imp 10253 89
= 10250 5
imp 10255 89
all 10256
imp 10257 89
imp 108 10258
imp 10254 10259
all 10260
spec 125 8029 965
spec 10261 6 10262
spec 10249 8061 10263
= 8029 6
imp 8033 10247
spec 110 8029 965
spec 10266 6 10267
subst 9866 6 5577 8050 9868
subst 8033 5577 6 10269 8030
mp 10265 10268 10270
mp 10238 10264 10271
= 7 8029
imp 10273 89
all 10274
imp 10275 89
= 751 168
imp 10277 89
all 10278
imp 10279 89
imp 186 1547
imp 10280 10281
spec 3318 193 3319
spec 10282 8061 10283
mp 173 10284 965
= 193 8061
imp 8060 186
spec 110 193 965
spec 10287 8061 10288
subst 8064 8061 216 8063 8078
subst 8060 216 8061 10290 8080
mp 10286 10289 10291
mp 10276 10285 10292
mp 10234 10272 10293
mp 10221 10230 10294
intro 10295
gen 10296
gen 10297
mp 358 10216 10298
intro 10299
= 5922 438
imp 10301 89
all 10302
imp 10303 89
* 112 64
= 10305 69
spec 10302 64 965
* 127 6075
= 10308 1
* 343 5
* 6276 17
= 10311 7417
refl 10310
law 10313
subst 10312 343 17 965 10314
= 1 10311
spec 6785 1 6786
spec 6311 5 10317
subst 10316 10310 10305 10318 10314
subst 10309 10310 69 10315 10319
mp 10306 10307 10320
intro 10321
mp 10304 965 10322
intro 10323
gen 10324
mp 346 965 10325
intro 10326
dne 10327
intro 10328
gen 10329
gen 10330
gen 10331
mp 355 10300 10332
intro 10333
+ 7589 1
= 10335 69
imp 10336 89
all 10337
imp 10338 89
= 216 7589
imp 10340 89
all 10341
imp 10342 89
= 10335 5
imp 10344 89
all 10345
imp 10346 89
imp 10347 334
imp 10343 10348
spec 9972 7589 9973
spec 10349 59 10350
= 51 7589
= 51 1
imp 10353 334
spec 110 51 965
spec 10354 7589 10355
= 1 7589
refl 7589
law 10358
subst 10357 7589 51 7604 10359
mp 10352 10356 10360
mp 10343 10351 10361
= 10335 148
imp 10363 89
all 10364
imp 10365 89
imp 334 10366
imp 579 10367
= 4935 6276
imp 10369 89
all 10370
imp 10371 89
imp 108 10372
imp 449 10373
all 10374
spec 4950 5 4951
spec 10375 51 10376
spec 10368 1 10377
mp 330 10378 965
mp 334 10379 965
mp 10339 10362 10380
intro 10381
intro 10382
gen 10383
gen 10384
mp 342 10334 10385
intro 10386
imp 97 325
spec 175 0 965
spec 10388 1 10389
mp 97 10390 7064
gen 10391
mp 326 10387 10392
intro 10393
= 0 224
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 222 10399
imp 10400 89
= 0 280
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 278 10406
imp 10407 89
imp 269 10408
= 0 294
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 293 10414
imp 10415 89
imp 289 10416
imp 10417 89
imp 10409 10418
imp 10419 89
imp 3291 10420
imp 235 10421
all 10422
all 10423
imp 10401 89
imp 10424 10425
imp 10426 89
imp 10427 89
imp 10401 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
spec 319 0 965
* 51 0
s 10435
= 216 10436
imp 10437 89
all 10438
imp 10439 89
* 1 10436
+ 10441 0
= 0 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10440 10447
imp 10448 89
* 168 0
s 10450
= 7 10451
imp 10452 89
all 10453
imp 10454 89
* 1 10451
+ 10456 5
= 0 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10455 10462
imp 10463 89
* 272 0
s 10465
= 271 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 6
= 0 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
imp 269 10479
= 7 10466
imp 10481 89
all 10482
imp 10483 89
+ 10471 5
= 0 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 289 10492
imp 10493 89
imp 10480 10494
imp 10495 89
imp 10464 10496
imp 235 10497
all 10498
all 10499
imp 10449 89
imp 10500 10501
imp 10502 89
imp 10503 89
imp 10449 10504
imp 10505 89
spec 10431 0 965
+ 51 0
= 10508 10436
spec 10438 0 965
= 10508 1
= 1 10436
= 10436 193
mul0 51
law 10514
refl 10436
law 10516
subst 10513 10435 0 10515 10517
subst 10512 10436 51 10518 10517
add0 51
law 10520
subst 10511 51 10436 10519 10521
mp 10509 10510 10522
intro 10523
mp 10440 965 10524
* 0 10436
+ 10526 0
= 0 10527
spec 10444 0 965
= 1 10527
= 10527 1
+ 0 0
add0 0
law 10533
= 10527 8066
= 10526 1
* 0 51
spec 49 51 965
= 10526 48
refl 10526
law 10540
subst 10539 10436 51 10518 10541
subst 10536 10537 0 10538 10542
refl 10527
law 10544
subst 10535 10526 0 10543 10545
subst 10531 10532 0 10534 10546
subst 10530 10527 0 10547 10545
mp 10528 10529 10548
intro 10549
mp 10446 10525 10550
intro 10551
mp 10449 965 10552
mp 10500 965 3331
mp 10449 10554 10552
intro 10555
mp 10503 10553 10556
intro 10557
mp 10506 10507 10558
intro 10559
mp 10433 10434 10560
intro 10561
mp 321 10394 10562
intro 10563
spec 3318 1 3319
spec 7058 5 10565
spec 1858 1 1859
mp 108 10567 965
mp 187 10568 965
mp 186 10566 10569
mp 204 10570 965
mp 3300 3301 10571
intro 10572
dne 10573
intro 10574
intro 10575
gen 10576
gen 10577
mp 215 10564 10578
intro 10579
mp 192 9596 965
= 648 112
imp 10582 89
all 10583
imp 10584 89
spec 10583 1 965
+ 647 5
= 10587 1
= 1 133
refl 135
law 10590
subst 10589 135 17 965 10591
subst 1048 17 135 10592 5233
= 10587 128
+ 51 3045
+ 112 193
+ 127 6
= 1 10597
= 10597 1
+ 112 216
+ 127 5577
= 10601 1
+ 51 113
+ 51 2844
= 10604 216
spec 5815 1 5816
refl 10603
law 10607
subst 10605 113 3045 10606 10608
+ 127 216
+ 51 128
= 10610 10611
spec 5827 51 5828
spec 10612 1 10613
subst 10602 10603 10595 10609 10614
= 10597 128
refl 10596
law 10617
subst 10616 193 216 8080 10618
subst 10599 10600 10595 10615 10619
subst 10598 10596 10595 10620 10618
+ 6220 1
+ 5558 5
= 10623 1
+ 5558 1
= 10625 10611
spec 7464 112 7465
spec 10626 1 10627
subst 10624 10603 10595 10609 10628
= 10587 13
refl 751
law 10631
subst 10630 388 6220 6446 10632
subst 10588 10622 10595 10629 10633
subst 10588 10595 10596 10621 10634
subst 10594 193 5 8835 10635
subst 10588 135 17 10593 10636
mp 7053 10586 10637
intro 10638
mp 10585 965 10639
intro 10640
gen 10641
mp 196 10581 10642
intro 10643
dne 10644
mp 7056 965 10645
intro 10646
= 112 1
= 112 113
= 1 6432
refl 8036
law 10651
subst 10650 8036 17 8452 10652
subst 10649 0 1 9603 10653
subst 10648 25 5 965 10654
mp 37 965 10655
intro 10656
dne 10657
mp 7056 965 10658
intro 10659
mp 192 10647 10660
intro 10661
dne 10662
mp 7056 965 10663
intro 10664
gen 10665
mp 107 965 10666
intro 10667
dne 10668
intro 10669
intro 10670
gen 10671
gen 10672
mp 211 10580 10673
intro 10674
imp 186 89
= 8 168
imp 10677 89
all 10678
imp 10679 89
imp 10676 10680
all 10681
imp 206 10682
all 10683
imp 97 89
imp 10685 9938
all 10686
ind 206
mp 97 965 7064
intro 10689
dne 10690
intro 10691
gen 10692
mp 10687 10688 10693
= 25 388
imp 10695 89
all 10696
imp 10697 89
spec 175 1 965
spec 174 17 10699
imp 9999 453
spec 10701 1 965
= 648 6
imp 10703 89
all 10704
imp 10705 89
imp 721 10706
spec 175 17 965
spec 10707 1 10708
mp 121 10709 965
subst 3315 193 5 8835 10710
mp 7056 965 10711
intro 10712
mp 377 10702 10713
mp 369 10700 10714
subst 9995 193 5 8835 10715
mp 10698 965 10716
intro 10717
gen 10718
mp 196 10581 10719
intro 10720
dne 10721
mp 10680 965 10722
intro 10723
spec 97 6 965
subst 9921 0 1 9603 10725
mp 10680 965 10726
intro 10727
mp 192 10724 10728
intro 10729
dne 10730
intro 10731
gen 10732
intro 10733
gen 10734
mp 10684 10694 10735
mp 207 10675 10736
intro 10737
= 193 0
imp 10739 89
= 6 193
imp 10741 89
all 10742
imp 10743 89
imp 10740 10744
imp 198 10745
all 10746
= 0 0
imp 10748 89
= 0 193
imp 10750 89
all 10751
imp 10752 89
imp 10749 10753
ind 198
refl 0
law 10756
mp 10748 965 10757
intro 10758
dne 10759
intro 10760
mp 10754 10755 10761
= 193 193
spec 10742 1 965
refl 193
law 10765
mp 10763 10764 10766
intro 10767
intro 10768
intro 10769
gen 10770
mp 10747 10762 10771
mp 199 10738 10772
intro 10773
mp 186 10566 965
spec 110 1 965
spec 109 5 10776
subst 263 5 1 965 1919
mp 1878 10777 10778
mp 204 10775 10779
mp 3300 3301 10780
intro 10781
intro 10782
gen 10783
gen 10784
mp 190 10774 10785
intro 10786
nz 1
law 10788
+ 5 193
= 10790 8034
+ 1 6
= 10792 8066
= 6 0
imp 10793 10794
+ 1 168
= 10796 13
= 168 5
imp 10797 10798
all 10799
spec 46 193 965
spec 10800 0 10801
spec 10795 5 10802
+ 17 6
= 10804 1
= 1 8036
refl 8034
law 10807
subst 10806 8034 5 8040 10808
subst 8012 5 8034 10809 965
+ 17 5577
= 10811 1
+ 17 216
= 10813 8022
spec 5668 51 5669
spec 10814 1 10815
subst 10812 6912 8009 8020 10816
= 10804 25
refl 10790
law 10819
subst 10818 193 216 8080 10820
subst 10805 6911 8009 10817 10821
subst 10805 8009 7 8055 10822
subst 10805 7 8034 10810 10823
mp 10791 10803 10824
mp 10739 10789 10825
mp 89 965 10826
intro 10827
gen 10828
mp 179 965 10829
intro 10830
dne 10831
intro 10832
gen 10833
mp 182 10787 10834
intro 10835
spec 10278 1 965
+ 388 5
= 10838 193
= 1 135
refl 25
law 10841
subst 10840 25 5 965 10842
subst 263 5 25 10843 1919
= 10838 1
+ 51 42
s 25
s 135
= 1 10848
= 10848 1
+ 42 51
+ 5 112
+ 10852 51
= 10853 1
+ 1 8013
spec 6913 17 6915
+ 1 8031
+ 5 6428
= 10858 8
refl 10857
law 10860
subst 10859 8031 8013 8447 10861
+ 10852 1
= 10863 5666
spec 22 17 5358
spec 10864 51 10865
subst 10854 10857 10855 10862 10866
subst 10854 10855 10846 10856 10867
s 42
= 1 10853
+ 42 0
s 10871
+ 10852 0
s 10873
= 10874 193
add0 42
law 10876
refl 10872
law 10878
subst 10875 10871 42 10877 10879
addS 42 0
law 10881
subst 10854 10872 10869 10880 10882
refl 10851
law 10884
subst 10870 10851 10869 10883 10885
= 10848 193
spec 3046 1 3047
refl 10847
law 10889
subst 10887 25 42 10888 10890
subst 10850 10869 10851 10886 10891
subst 10850 10851 10846 10868 10892
subst 10849 10847 10846 10893 10890
+ 6220 5
= 10895 1
+ 51 135
= 10897 216
refl 8022
law 10899
subst 10898 25 42 10888 10900
= 10622 10603
spec 7464 17 7465
spec 10902 1 10903
subst 10896 8022 10846 10901 10904
= 10838 13
refl 169
law 10907
subst 10906 168 8013 8462 10908
subst 10845 8021 10846 10905 10909
subst 10845 10846 10847 10894 10910
subst 10839 25 5 10844 10911
mp 170 10837 10912
intro 10913
mp 10280 965 10914
intro 10915
gen 10916
mp 107 965 10917
intro 10918
dne 10919
intro 10920
gen 10921
gen 10922
mp 176 10836 10923
intro 10924
spec 130 1 965
+ 113 5
= 10927 18
= 6143 113
= 2844 112
imp 10929 10930
= 2693 8
= 2692 5
imp 10932 10933
all 10934
spec 40 113 965
spec 10935 17 10936
spec 10931 5 10937
+ 2844 17
= 10939 1
+ 1 10852
+ 133 5
= 1 10942
= 10942 1
+ 17 127
+ 10945 5
= 10946 1
+ 5 3045
spec 32 112 5684
+ 17 2844
= 10950 25
refl 5666
law 10952
subst 10951 113 3045 10606 10953
+ 10945 1
+ 17 128
= 10955 10956
spec 5315 112 5316
spec 10957 1 10958
subst 10947 5666 10948 10954 10959
subst 10947 10948 10941 10949 10960
= 10942 13
spec 5815 5 5816
refl 159
law 10964
subst 10962 135 10852 10963 10965
subst 10944 10863 10941 10961 10966
subst 10943 159 10941 10967 10965
+ 3045 5
+ 5 127
+ 10970 17
= 10971 1
+ 1 135
+ 5 133
= 10974 8
refl 10973
law 10976
subst 10975 135 10852 10963 10977
+ 10970 1
= 10979 5836
spec 22 112 5358
spec 10980 5 10981
subst 10972 10973 10941 10978 10982
= 10939 42
refl 10927
law 10985
subst 10984 113 3045 10606 10986
subst 10940 10969 10941 10983 10987
subst 10940 10941 159 10968 10988
subst 10940 159 18 965 10989
mp 10928 10938 10990
mp 114 10926 10991
intro 10992
mp 132 965 10993
intro 10994
gen 10995
mp 162 965 10996
intro 10997
dne 10998
intro 10999
gen 11000
gen 11001
gen 11002
mp 167 10925 11003
intro 11004
* 454 112
+ 11006 1
= 11007 146
imp 11008 89
all 11009
imp 11010 89
* 598 127
+ 11012 1
= 11013 11006
imp 11014 89
all 11015
imp 11016 89
+ 6051 5922
+ 11006 11018
= 11019 146
spec 11015 11018 965
+ 6076 64
+ 11012 11022
= 11023 6569
= 1 5196
refl 561
law 11026
subst 11025 561 127 965 11027
subst 4111 127 561 11028 4113
* 5196 5
+ 6076 11030
+ 11012 11031
* 5196 1
= 11032 11033
= 1 2844
refl 113
law 11036
subst 11035 113 17 965 11037
subst 1048 17 113 11038 5233
= 11032 1
+ 6051 6191
+ 5239 11041
+ 64 11042
* 561 113
* 5196 2844
= 1 11045
= 11045 1
+ 5 454
* 11048 3045
+ 17 598
* 11050 10970
= 11051 1
+ 64 6051
+ 5239 6191
+ 11053 11054
+ 6075 6076
* 127 598
+ 5258 11057
+ 11056 11058
= 11059 1
+ 6051 11054
+ 64 11061
+ 6076 11058
+ 6075 11063
= 11064 6094
+ 6076 5285
+ 5258 7449
= 11066 11067
spec 8506 5239 8507
spec 11068 6191 11069
refl 11062
law 11071
subst 11065 11061 11042 11070 11072
+ 11056 1
+ 6075 7449
= 11074 11075
spec 6211 6051 6212
spec 11076 11054 11077
subst 11060 11062 11043 11073 11078
* 5 3045
* 454 3045
+ 11080 11081
* 17 10970
* 598 10970
+ 11083 11084
= 11085 1
+ 11053 11081
+ 11056 11084
= 11088 11074
= 11084 1
+ 5574 11006
+ 5895 11012
= 11092 1
+ 5239 11006
+ 5258 11012
= 11095 5285
spec 5902 112 5903
refl 11094
law 11098
subst 11096 11006 6191 11097 11099
+ 1 11012
= 11092 11101
refl 11091
law 11103
subst 11102 5574 5239 5904 11104
subst 11093 11094 11054 11100 11105
* 598 8
+ 5895 5901
= 11107 11108
* 605 8
* 605 5
+ 11111 8650
= 11110 11112
all 11113
spec 74 454 965
spec 11114 1 11115
spec 11109 112 11116
subst 11090 11091 11054 11106 11117
refl 11087
law 11119
subst 11089 11081 11054 11118 11120
+ 1 11084
= 11085 11122
= 11083 1
+ 59 6051
+ 69 6076
= 11126 8326
refl 11125
law 11128
subst 11127 59 64 7509 11129
spec 5426 1 5427
spec 72 112 11131
subst 11124 11125 11053 11130 11132
refl 11082
law 11134
subst 11123 11080 11053 11133 11135
subst 11086 11087 11055 11121 11136
* 11050 1
+ 70 5901
= 11138 11139
* 135 1
+ 343 59
= 11141 11142
all 11143
spec 80 5 965
spec 11144 454 11145
spec 11140 3045 11146
subst 11052 11082 11055 11137 11147
subst 11052 11055 11043 11079 11148
* 11048 113
* 11050 2844
= 11151 11138
refl 11150
law 11153
subst 11152 113 3045 10606 11154
* 1 2844
= 11045 11156
spec 5520 5 5521
refl 11044
law 11159
subst 11157 561 11048 11158 11160
subst 11047 11150 11049 11155 11161
subst 11047 11049 11043 11149 11162
subst 11046 11044 11043 11163 11160
+ 5239 6051
+ 64 11165
+ 6191 11166
+ 5258 6076
+ 6075 11168
+ 11057 11169
= 11170 1
+ 6191 11165
+ 64 11172
+ 11057 11168
+ 6075 11174
= 11175 6094
= 11174 1
+ 6191 6051
+ 5239 11178
+ 11057 6076
+ 5258 11180
= 11181 5285
+ 11057 1
+ 1 11057
= 11183 11184
spec 15 6191 965
spec 11185 6051 11186
refl 11179
law 11188
subst 11182 11178 11041 11187 11189
+ 11057 5285
+ 5258 11183
= 11191 11192
* 454 605
+ 11194 8
+ 11194 1
+ 5 11196
= 11195 11197
all 11198
spec 34 6191 965
spec 11199 5239 11200
spec 11193 6051 11201
subst 11177 11179 11042 11190 11202
refl 11173
law 11204
subst 11176 11172 11042 11203 11205
+ 11057 6094
+ 6075 11183
= 11207 11208
spec 11199 64 11200
spec 11209 11165 11210
subst 11171 11173 11043 11206 11211
* 561 1
+ 6051 11213
+ 6191 11214
+ 11057 11031
= 11216 11183
= 11031 1
+ 64 5239
+ 6051 11219
+ 6075 5258
+ 6076 11221
= 11222 1
+ 6051 5239
+ 64 11224
+ 6076 5258
+ 6075 11226
= 11227 6094
spec 8327 5239 8328
refl 11225
law 11230
subst 11228 11224 11165 11229 11231
+ 6076 6094
= 11233 11075
spec 8506 64 8507
spec 11234 5239 11235
subst 11223 11225 11166 11232 11236
= 11031 7449
= 11030 1
* 11048 1
* 11050 5
= 11241 1
+ 59 5574
+ 69 5895
= 11244 1
+ 64 5574
+ 6075 5895
= 11247 6094
refl 11246
law 11249
subst 11248 5574 5239 5904 11250
= 11244 5908
refl 11243
law 11253
subst 11252 59 64 7509 11254
subst 11245 11246 11219 11251 11255
spec 11140 1 11146
subst 11242 11243 11219 11256 11257
= 11030 64
refl 11213
law 11260
subst 11259 561 11048 11158 11261
subst 11239 11240 11219 11258 11262
refl 11214
law 11264
subst 11238 11213 11219 11263 11265
subst 11218 11220 11166 11237 11266
refl 11215
law 11268
subst 11217 11214 11166 11267 11269
+ 1 11031
= 11032 11271
+ 11006 11214
refl 11273
law 11274
subst 11272 11006 6191 11097 11275
subst 11040 11215 11167 11270 11276
subst 11040 11167 11043 11212 11277
subst 11040 11043 11044 11164 11278
subst 11034 113 17 11039 11279
subst 11024 561 127 11029 11280
mp 11020 11021 11281
intro 11282
mp 11017 965 11283
intro 11284
gen 11285
mp 116 965 11286
intro 11287
dne 11288
mp 11011 965 11289
intro 11290
gen 11291
mp 131 965 11292
intro 11293
dne 11294
intro 11295
intro 11296
gen 11297
gen 11298
gen 11299
gen 11300
mp 158 11005 11301
intro 11302
+ 454 112
+ 11304 1
= 11305 133
imp 11306 89
all 11307
imp 11308 89
+ 598 127
+ 11310 1
= 11311 11304
imp 11312 89
all 11313
imp 11314 89
+ 11304 8
= 11316 133
spec 11313 8 965
+ 11310 18
= 11319 3045
+ 5196 1
= 11319 11321
= 11319 1
+ 112 454
+ 5 11324
+ 1 11325
+ 561 113
+ 5196 2844
= 1 11328
= 11328 1
+ 11048 3045
+ 11050 10970
= 11332 1
+ 1 11324
+ 5 11334
spec 32 11324 5684
+ 454 3045
+ 5 11337
+ 598 10970
+ 17 11339
= 11340 25
= 11339 1
+ 1 11304
+ 5 11310
= 11344 8
spec 5520 112 5521
refl 11343
law 11347
subst 11345 11304 11324 11346 11348
+ 598 8
+ 5 2766
= 11350 11351
+ 605 8
+ 5 2781
= 11353 11354
all 11355
spec 34 454 965
spec 11356 1 11357
spec 11352 112 11358
subst 11342 11343 11334 11349 11359
refl 11338
law 11361
subst 11341 11337 11334 11360 11362
+ 11050 1
+ 17 2766
= 11364 11365
spec 5315 454 5316
spec 11366 3045 11367
subst 11333 11338 11335 11363 11368
subst 11333 11335 11326 11336 11369
+ 11048 113
+ 11050 2844
= 11372 11364
refl 11371
law 11374
subst 11373 113 3045 10606 11375
+ 1 2844
= 11328 11377
refl 11327
law 11379
subst 11378 561 11048 11158 11380
subst 11330 11371 11331 11376 11381
subst 11330 11331 11326 11370 11382
subst 11329 11327 11326 11383 11380
+ 11324 13
+ 127 598
+ 11386 5367
= 11387 1
+ 1 11048
+ 112 11389
+ 5 11050
+ 127 11391
= 11392 1
+ 112 11048
+ 1 11394
+ 127 11050
+ 5 11396
= 11397 8
+ 127 25
= 11399 10956
spec 5827 5 5828
spec 11400 454 11401
refl 11395
law 11403
subst 11398 11394 11325 11402 11404
spec 5837 11048 5838
subst 11393 11395 11326 11405 11406
+ 454 13
+ 112 11408
+ 598 5367
+ 127 11410
= 11411 128
= 11410 1
+ 1 561
+ 5 5196
= 11415 8
refl 11414
law 11417
subst 11416 561 11048 11158 11418
spec 11352 5 11358
subst 11413 11414 11389 11419 11420
refl 11409
law 11422
subst 11412 11408 11389 11421 11423
+ 11386 1
+ 127 2766
= 11425 11426
+ 561 1
= 11428 5824
all 11429
spec 23 112 965
spec 11430 454 11431
spec 11427 13 11432
subst 11388 11409 11390 11424 11433
subst 11388 11390 11326 11407 11434
+ 11324 8
+ 11386 18
= 11437 11425
refl 11436
law 11439
subst 11438 8 13 5626 11440
+ 1 18
= 11319 11442
refl 11316
law 11444
subst 11443 11304 11324 11346 11445
subst 11323 11436 11385 11441 11446
subst 11323 11385 11326 11435 11447
subst 11323 11326 11327 11384 11448
subst 11322 113 17 11039 11449
subst 11320 561 127 11029 11450
mp 11317 11318 11451
intro 11452
mp 11315 965 11453
intro 11454
gen 11455
mp 116 965 11456
intro 11457
dne 11458
mp 11309 965 11459
intro 11460
gen 11461
mp 131 965 11462
intro 11463
dne 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
mp 145 11303 11471
intro 11472
= 5835 17
spec 10192 8 965
+ 454 18
= 11476 1
= 11476 13
= 1 2692
subst 11479 2844 112 965 2851
refl 112
law 11481
subst 7251 112 2844 11480 11482
+ 1 10970
+ 2692 5
= 1 11485
= 11485 1
+ 3042 5
= 11488 1
+ 5 4145
spec 32 127 5684
+ 17 561
= 11492 25
spec 5591 1 5592
refl 5836
law 11495
subst 11493 128 4145 11494 11496
+ 3042 1
+ 17 2754
= 11498 11499
spec 5315 127 5316
spec 11500 1 11501
subst 11489 5836 11490 11497 11502
subst 11489 11490 11484 11491 11503
= 11485 13
spec 5591 5 5592
refl 6143
law 11507
subst 11505 2844 10970 11506 11508
subst 11487 10979 11484 11504 11509
subst 11486 6143 11484 11510 11508
+ 127 13
+ 454 5367
= 11513 1
+ 5 2692
= 11515 8
refl 11377
law 11517
subst 11516 2844 10970 11506 11518
all 11352
spec 34 127 965
spec 11520 1 11521
spec 5826 5 11522
subst 11514 11377 11484 11519 11523
= 11476 2754
refl 5835
law 11526
subst 11525 8 13 5626 11527
subst 11477 11512 11484 11524 11528
subst 11477 11484 6143 11511 11529
subst 11478 2844 112 11483 11530
subst 11477 113 17 11039 11531
mp 11474 11475 11532
intro 11533
mp 10194 965 11534
intro 11535
gen 11536
mp 116 965 11537
intro 11538
dne 11539
mp 4863 965 11540
intro 11541
gen 11542
mp 116 965 11543
intro 11544
dne 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
mp 126 11473 11551
intro 11552
= 8034 1
spec 106 0 965
= 8036 1
subst 11556 5 1 965 8040
mp 11554 11555 11557
intro 11558
intro 11559
gen 11560
gen 11561
mp 111 11553 11562
intro 11563
= 8061 193
spec 100 51 965
= 1 6
subst 11567 193 216 8080 10766
subst 8065 216 193 11568 8063
mp 11565 11566 11569
intro 11570
gen 11571
mp 103 11564 11572
intro 11573
spec 95 1 965
spec 3 1 965
mp 3 11575 11576
intro 11577
gen 11578
mp 98 11574 11579
intro 11580
= 8066 1
spec 90 0 965
mp 11582 11583 8070
intro 11584
gen 11585
mp 93 11581 11586
intro 11587
* 69 193
* 5 193
* 17 11590
= 11589 11591
imp 84 11592
all 11593
* 59 0
* 1 0
* 5 11596
= 11595 11597
ind 84
* 69 0
= 11600 1
* 5 0
* 17 0
= 11603 70
= 1 11602
mul0 1
law 11606
refl 11596
law 11608
subst 11605 11596 0 11607 11609
refl 11602
law 11611
subst 11604 0 11596 11610 11612
= 1 11603
mul0 5
law 11615
subst 11614 11602 0 11616 11612
subst 9597 11602 11597 11613 11617
mul0 59
law 11619
subst 11601 0 11597 11618 11620
mp 11598 11599 11621
* 438 6
= 11623 1
+ 82 69
* 438 5
+ 11626 438
= 11627 1
+ 83 69
+ 8757 438
= 11630 1
+ 59 5
* 17 11632
+ 69 17
* 112 11634
= 11635 343
* 17 6
= 1 11637
mulS 5 1
law 11639
refl 11590
law 11641
subst 11638 11590 11632 11640 11642
refl 11633
law 11644
subst 11636 11632 11590 11643 11645
= 1 11635
+ 69 1
* 112 11648
+ 8757 343
= 11649 11650
spec 6279 59 6280
spec 11651 5 11652
subst 11647 11633 11629 11653 11645
subst 11631 11633 11591 11646 11654
= 11627 7814
refl 11625
law 11657
subst 11656 82 83 965 11658
subst 11628 11629 11591 11655 11659
mulS 69 1
law 11661
subst 11624 11625 11591 11660 11662
intro 11663
gen 11664
mp 11594 11622 11665
gen 11666
gen 11667
mp 87 11588 11668
intro 11669
+ 112 17
* 11671 5
= 11672 1
* 1 18
* 5 11671
= 11675 1
+ 7417 64
+ 6051 6075
= 11678 1
+ 70 64
+ 148 6075
+ 148 1
= 11681 11682
spec 66 1 965
spec 65 5 11684
refl 11680
law 11686
subst 11683 64 59 11685 11687
+ 1 6075
= 11678 11689
spec 65 17 11684
refl 11677
law 11692
subst 11690 7417 70 11691 11693
subst 11679 11680 77 11688 11694
* 5 113
+ 6051 59
= 11696 11697
spec 73 17 5463
spec 11698 5 11699
subst 11676 11677 77 11695 11700
* 11671 1
* 1 11671
= 11702 11703
spec 66 18 965
spec 11704 1 11705
subst 11673 11674 77 11701 11706
gen 11707
gen 11708
gen 11709
mp 81 11670 11710
intro 11711
* 17 10790
* 17 193
+ 69 11714
= 11713 11715
imp 72 11716
all 11717
* 5 8066
+ 59 11602
= 11719 11720
ind 72
* 17 8034
= 11723 1
= 69 1
+ 59 0
+ 69 0
= 11727 11648
refl 11726
law 11729
subst 11728 0 11602 11617 11730
= 1 11727
add0 59
law 11733
subst 11732 11726 59 11734 11730
subst 11725 11726 11720 11731 11735
= 11723 70
refl 11719
law 11738
subst 11737 8066 1 8070 11739
subst 11724 59 11720 11736 11740
mp 11721 11722 11741
* 112 10804
= 11743 1
* 17 9
s 18
* 112 11746
= 11747 1
+ 68 17
* 112 18
+ 11750 112
= 11751 1
+ 71 17
+ 438 148
+ 11754 112
= 11755 1
+ 70 17
+ 69 11757
+ 148 112
+ 438 11759
+ 438 1
= 11760 11761
* 112 6
= 1 11763
mulS 17 1
law 11765
refl 11714
law 11767
subst 11764 11714 11757 11766 11768
refl 11758
law 11770
subst 11762 11757 11714 11769 11771
+ 11754 1
+ 438 11682
= 11773 11774
+ 6046 5
+ 11776 1
+ 6046 8
= 11777 11778
all 11779
spec 23 69 965
spec 11780 70 11781
spec 11775 17 11782
subst 11756 11758 11715 11772 11783
= 11751 3045
refl 11749
law 11786
subst 11785 68 71 965 11787
subst 11752 11753 11715 11784 11788
mulS 17 8
law 11790
subst 11748 11749 11715 11789 11791
= 11743 343
addS 5 1
law 11794
refl 11713
law 11796
subst 11793 10790 9 11795 11797
subst 11744 11745 11715 11792 11798
intro 11799
gen 11800
mp 11718 11742 11801
gen 11802
gen 11803
mp 75 11712 11804
intro 11805
= 11590 9623
imp 65 11807
all 11808
= 11596 48
ind 65
= 11602 1
* 0 5
= 1 11813
spec 49 1 965
refl 48
law 11816
subst 11814 48 0 11815 11817
subst 11812 0 48 11818 11607
mp 11810 11811 11819
= 11637 1
= 11634 1
+ 64 5
* 6 17
= 1 11824
spec 62 1 965
spec 61 5 11826
refl 9623
law 11828
subst 11825 9623 11823 11827 11829
= 11634 42
refl 11632
law 11832
subst 11831 59 64 965 11833
subst 11822 11823 9623 11830 11834
subst 11821 11632 9623 11835 11640
intro 11836
gen 11837
mp 11809 11820 11838
gen 11839
mp 67 11806 11840
intro 11841
* 6 193
+ 11590 193
= 11843 11844
imp 61 11845
all 11846
+ 11596 0
= 9747 11848
ind 61
= 9751 1
+ 11602 0
= 1 11852
add0 11596
law 11854
refl 11848
law 11856
subst 11853 11848 11596 11855 11857
subst 9597 11596 11848 11858 11610
subst 11851 0 11848 11859 9755
mp 11849 11850 11860
* 168 6
= 11862 1
+ 8291 168
= 11864 1
+ 60 6
+ 69 5
+ 11867 168
= 11868 1
+ 60 5
s 11870
+ 11867 17
s 11872
= 11873 1
+ 11632 1
s 11875
+ 11634 5
s 11877
= 11878 1
+ 11632 193
+ 11634 6
= 11881 10792
refl 11880
law 11883
subst 11882 11632 11590 11643 11884
= 1 11881
addS 11632 1
law 11887
subst 11886 11880 11876 11888 11884
subst 11879 11880 11844 11885 11889
= 11873 193
+ 11867 1
+ 11648 5
= 11892 11893
+ 531 1
+ 11761 5
= 11895 11896
all 11897
spec 29 59 965
spec 11898 1 11899
spec 11894 5 11900
refl 11871
law 11902
subst 11891 11870 11875 11901 11903
subst 11874 11876 11844 11890 11904
addS 60 5
law 11906
subst 11869 11871 11844 11905 11907
= 11864 10796
subst 11909 58 60 965 9875
subst 11865 11866 11844 11908 11910
mulS 6 1
law 11912
subst 11863 9873 11844 11911 11913
intro 11914
gen 11915
mp 11847 11861 11916
gen 11917
mp 63 11842 11918
intro 11919
* 51 193
= 11921 193
imp 56 11922
all 11923
= 10435 0
ind 56
mp 11925 11926 10515
* 51 6
= 11928 1
+ 55 51
+ 217 51
= 11931 1
+ 55 0
s 11933
+ 217 0
s 11935
= 11936 1
s 55
= 218 193
refl 11938
law 11940
subst 11939 55 1 965 11941
= 11936 193
add0 55
law 11944
refl 11934
law 11946
subst 11943 11933 55 11945 11947
subst 11937 11938 193 11942 11948
addS 55 0
law 11950
subst 11932 11934 193 11949 11951
mulS 51 1
law 11953
subst 11929 11930 193 11952 11954
intro 11955
gen 11956
mp 11924 11927 11957
mp 57 11920 11958
intro 11959
= 5409 1
+ 11596 1
+ 11602 5
= 11963 1
= 11963 13
refl 11962
law 11966
subst 11965 11596 0 11607 11967
subst 11964 2 1 11576 11968
mulS 1 0
law 11970
subst 11961 11962 1 11969 11971
gen 11972
mp 54 11960 11973
intro 11974
* 0 193
= 11976 0
imp 49 11977
all 11978
* 0 0
= 11980 0
ind 49
mul0 0
law 11983
mp 11981 11982 11984
* 0 6
= 11986 1
+ 48 0
+ 11813 0
= 11989 1
add0 48
law 11991
subst 11990 48 0 965 11992
mulS 0 1
law 11994
subst 11987 11988 0 11993 11995
intro 11996
gen 11997
mp 11979 11985 11998
mp 50 11975 11999
intro 12000
= 113 25
imp 12002 4142
= 128 8
= 127 5
imp 12004 12005
all 12006
spec 40 17 965
spec 12007 5 12008
spec 12003 1 12009
= 135 1
= 10852 1
spec 14 5 8062
subst 12012 13 8 12013 965
subst 12011 42 8 12014 10888
mp 36 12010 12015
intro 12016
gen 12017
gen 12018
gen 12019
mp 47 12001 12020
intro 12021
+ 17 193
= 12023 10790
imp 12024 37
imp 38 12025
all 12026
= 8034 8066
imp 12028 104
ind 38
subst 11556 8066 1 8070 965
subst 1855 8034 1 12031 10809
intro 12032
mp 12029 12030 12033
= 10847 9
inj 25 8
law 12036
+ 112 6
= 12038 1
subst 12039 10790 9 11795 965
= 1 12038
addS 17 1
law 12042
refl 12023
law 12044
subst 12041 12023 10847 12043 12045
subst 10850 12023 9 12040 12046
mp 12035 12037 12047
mp 36 965 12048
intro 12049
intro 12050
gen 12051
mp 12027 12034 12052
gen 12053
gen 12054
mp 41 12022 12055
intro 12056
+ 112 18
= 12058 1
+ 11671 5
= 12060 1
+ 5367 1
+ 17 112
+ 12063 1
= 12064 6121
spec 5315 17 5316
spec 12065 1 12066
= 12060 13
spec 3046 5 3047
refl 19
law 12070
subst 12068 18 5367 12069 12071
subst 12061 12062 31 12067 12072
= 1 12060
+ 11671 1
= 12075 6120
spec 6145 5 6146
spec 12076 1 12077
subst 12074 19 20 12078 12071
subst 12059 19 31 12073 12079
gen 12080
gen 12081
gen 12082
mp 35 12057 12083
intro 12084
+ 17 13
+ 135 17
= 1 12087
spec 6145 1 6146
spec 5314 5 12089
refl 26
law 12091
subst 12088 26 12086 12090 12092
= 12058 113
refl 20
law 12095
subst 12094 8 13 5626 12096
subst 12059 12086 26 12093 12097
subst 12061 20 26 12098 12078
gen 12099
gen 12100
gen 12101
mp 30 12085 12102
intro 12103
+ 18 193
+ 17 10790
= 12105 12106
imp 21 12107
all 12108
+ 8 0
+ 5 8066
= 12110 12111
ind 21
+ 18 0
= 12114 1
= 18 25
= 1 8034
refl 8066
law 12118
subst 12117 8066 1 8070 12119
refl 8
law 12121
subst 12116 1 8066 12120 12122
add0 8
law 12124
subst 12115 8 12111 12123 12125
mp 12112 12113 12126
+ 11671 6
= 12128 1
s 19
s 12060
= 12131 1
s 20
s 12058
= 12134 1
+ 17 9
+ 112 11746
= 12137 113
= 1 10804
subst 12139 10790 9 11795 10820
refl 12136
law 12141
subst 12138 9 10790 12140 12142
= 1 12137
addS 17 8
law 12145
subst 12144 12136 12133 12146 12142
subst 12135 12136 12106 12143 12147
= 12131 193
refl 12130
law 12150
subst 12149 19 20 965 12151
subst 12132 12133 12106 12148 12152
addS 18 1
law 12154
subst 12129 12130 12106 12153 12155
intro 12156
gen 12157
mp 12109 12127 12158
gen 12159
gen 12160
mp 24 12104 12161
intro 12162
= 10790 8004
imp 14 12164
all 12165
= 8066 2
ind 14
+ 0 5
= 1 12169
refl 2
law 12171
subst 12170 2 1 11576 12172
subst 11554 1 2 12173 8070
mp 12167 12168 12174
= 11746 1
s 13
= 1 8007
spec 11 1 965
spec 10 5 12179
subst 12178 8004 12177 12180 8082
= 11746 193
refl 9
law 12183
subst 12182 8 13 965 12184
subst 12176 12177 8004 12181 12185
subst 10805 9 8004 12186 11795
intro 12187
gen 12188
mp 12166 12175 12189
gen 12190
mp 16 12163 12191
intro 12192
+ 6 193
s 10790
= 12194 12195
imp 10 12196
all 12197
+ 193 0
= 12199 8067
ind 10
+ 6 0
= 12202 1
subst 10741 1 8066 12120 10766
add0 193
law 12205
subst 12203 193 8067 12204 12206
mp 12200 12201 12207
+ 168 6
= 12209 1
s 7
s 8010
= 12212 1
s 9
s 11746
= 12215 193
refl 12214
law 12217
subst 12216 9 10790 12140 12218
= 12212 193
refl 12211
law 12221
subst 12220 7 9 965 12222
subst 12213 12214 12195 12219 12223
addS 6 1
law 12225
subst 12210 12211 12195 12224 12226
intro 12227
gen 12228
mp 12198 12208 12229
gen 12230
mp 12 12193 12231
intro 12232
+ 0 193
= 12234 193
imp 3 12235
all 12236
= 10532 0
ind 3
mp 12238 12239 10534
+ 0 6
= 12241 1
s 2
s 12169
= 12244 193
refl 12243
law 12246
subst 12245 2 1 965 12247
addS 0 1
law 12249
subst 12242 12243 193 12248 12250
intro 12251
gen 12252
mp 12237 12240 12253
mp 4 12233 12254"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) :=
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
