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
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
* 9 10
= 11 3
v n0
* 0 13
v n1
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
* 15 13
v n12
v n11
+ 25 26
= 24 27
bot
imp 28 29
all 30
imp 31 29
= 24 9
imp 33 29
all 34
imp 35 29
s 3
= 13 37
imp 36 38
imp 32 39
all 40
+ 0 1
= 24 42
imp 43 29
all 44
imp 45 29
= 24 10
imp 47 29
all 48
imp 49 29
imp 50 38
imp 46 51
all 52
v n3
* 54 13
= 55 10
imp 56 29
all 57
imp 58 29
v n4
= 55 60
imp 61 29
all 62
imp 63 29
= 24 60
imp 65 29
all 66
imp 67 29
imp 50 68
imp 36 69
all 70
imp 71 29
imp 64 72
imp 73 29
imp 74 29
imp 59 75
imp 76 29
+ 37 13
= 78 54
imp 79 29
all 80
imp 81 29
v n2
* 83 15
= 84 60
* 83 13
= 86 54
+ 5 6
= 24 88
imp 89 29
all 90
imp 91 29
= 24 54
imp 93 29
all 94
imp 95 29
imp 96 38
imp 92 97
all 98
imp 87 99
imp 85 100
imp 82 101
imp 77 102
imp 53 103
imp 41 104
imp 23 105
imp 12 106
imp 8 107
imp 4 108
all 109
all 110
all 111
all 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119"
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
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 766
all 813
imp 768 814
imp 398 815
all 816
all 817
all 818
= 25 69
imp 820 89
all 821
imp 822 89
imp 264 823
all 824
all 825
imp 202 118
imp 429 827
all 828
all 829
= 48 5
imp 831 89
all 832
imp 833 89
imp 834 201
all 835
imp 249 114
imp 429 837
all 838
all 839
imp 776 765
all 841
= 69 137
= 70 122
imp 844 768
imp 843 845
imp 315 846
imp 738 847
all 848
all 849
all 850
all 851
all 852
= 260 69
imp 854 89
all 855
imp 856 89
imp 264 857
imp 340 858
all 859
all 860
imp 334 89
imp 862 201
imp 99 863
all 864
all 865
imp 406 402
imp 398 867
all 868
all 869
all 870
= 69 0
+ 122 17
= 59 873
imp 874 89
all 875
imp 876 89
imp 249 89
imp 368 878
imp 879 89
imp 877 880
imp 872 881
all 882
all 883
all 884
* 725 433
= 886 0
= 594 0
+ 725 137
+ 889 5
+ 433 122
+ 891 17
= 890 892
+ 433 137
= 59 894
imp 895 89
all 896
imp 897 89
v n7
+ 899 725
= 59 900
imp 901 89
all 902
imp 903 89
imp 877 904
imp 898 905
imp 893 906
imp 872 907
imp 888 908
imp 887 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
v n8
* 918 899
= 919 0
* 918 5
* 725 17
+ 921 922
+ 923 122
* 899 5
* 433 17
+ 925 926
+ 927 137
= 924 928
* 900 122
= 59 930
imp 931 89
all 932
imp 933 89
v n9
+ 935 918
* 936 17
= 59 937
imp 938 89
all 939
imp 940 89
imp 898 941
imp 934 942
imp 929 943
imp 888 944
imp 887 945
imp 920 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
v n12
v n11
+ 957 958
= 59 959
imp 960 89
all 961
imp 962 89
v n13
+ 964 957
= 59 965
imp 966 89
all 967
imp 968 89
= 59 899
imp 970 89
all 971
imp 972 89
imp 973 765
imp 969 974
hyp
spec 975 1 976
* 959 17
= 59 978
imp 979 89
all 980
imp 981 89
imp 982 963
imp 963 982
imp 984 89
imp 983 985
imp 372 765
imp 249 987
all 988
* 965 122
= 59 990
imp 991 89
all 992
imp 993 89
imp 994 969
imp 969 994
imp 996 89
imp 995 997
imp 998 89
imp 989 999
v n14
+ 1001 964
* 1002 17
= 59 1003
imp 1004 89
all 1005
imp 1006 89
= 59 1002
imp 1008 89
all 1009
imp 1010 89
imp 1007 1011
imp 1011 1007
imp 1013 89
imp 1012 1014
imp 1015 89
imp 799 1016
all 1017
v n10
+ 958 1019
spec 811 1020 976
spec 1018 5 1021
spec 1000 1 1022
imp 372 797
all 1024
= 70 137
imp 1026 89
all 1027
imp 1028 89
imp 507 766
all 1030
imp 1031 768
imp 1029 1032
spec 818 1 976
spec 817 17 1034
spec 1033 5 1035
mp 368 1036 976
= 158 137
= 536 433
= 469 725
imp 1040 89
all 1041
imp 1042 89
= 469 433
imp 1044 89
all 1045
imp 1046 89
imp 729 507
imp 973 1048
all 1049
imp 1050 89
imp 1047 1051
imp 1052 89
imp 1053 89
imp 1043 1054
imp 1055 89
= 436 899
imp 1057 89
all 1058
imp 1059 89
= 436 725
imp 1061 89
all 1062
imp 1063 89
= 59 918
imp 1065 89
all 1066
imp 1067 89
imp 973 729
imp 1068 1069
all 1070
imp 1071 89
imp 1064 1072
imp 1073 89
imp 1074 89
imp 1060 1075
imp 1076 89
= 260 433
imp 1078 89
all 1079
imp 1080 89
= 594 725
imp 1044 1031
imp 1082 1083
imp 1081 1084
imp 1077 1085
* 725 1
= 1087 918
imp 1088 89
all 1089
imp 1090 89
= 1087 899
imp 1092 89
all 1093
imp 1094 89
= 59 935
imp 1096 89
all 1097
imp 1098 89
imp 1068 973
imp 1099 1100
all 1101
imp 1102 89
imp 1095 1103
imp 1104 89
imp 1105 89
imp 1091 1106
imp 1107 89
= 260 725
imp 1109 89
all 1110
imp 1111 89
= 434 899
imp 1061 768
imp 1113 1114
imp 1112 1115
imp 1108 1116
all 1117
= 316 935
imp 1119 89
all 1120
imp 1121 89
= 316 918
imp 1123 89
all 1124
imp 1125 89
= 59 1019
imp 1127 89
all 1128
imp 1129 89
imp 1099 372
imp 1130 1131
all 1132
imp 1133 89
imp 1126 1134
imp 1135 89
imp 1136 89
imp 1122 1137
imp 1138 89
= 69 918
= 70 899
imp 1141 768
imp 1140 1142
imp 315 1143
imp 1139 1144
all 1145
all 1146
= 316 1019
imp 1148 89
all 1149
imp 1150 89
= 59 958
imp 1152 89
all 1153
imp 1154 89
imp 1155 730
all 1156
imp 1157 89
imp 724 1158
imp 1159 89
imp 1160 89
imp 1151 1161
imp 1162 89
= 69 935
imp 1164 845
imp 315 1165
imp 1163 1166
all 1167
all 1168
all 1169
spec 852 433 976
spec 1170 137 1171
spec 1147 122 1172
spec 1118 17 1173
spec 1086 5 1174
mp 1056 1175 976
mp 653 1176 976
mp 1039 1177 976
mp 1038 1178 976
mp 1025 1037 1179
mp 799 1023 1180
mp 983 976 976
intro 1182
intro 1183
mp 986 1181 1184
intro 1185
dne 1186
+ 918 899
= 59 1188
imp 1189 89
all 1190
imp 1191 89
+ 1019 935
* 1193 122
= 59 1194
imp 1195 89
all 1196
imp 1197 89
* 958 5
* 935 17
+ 1199 1200
+ 1201 725
* 1019 5
* 918 17
+ 1203 1204
+ 1205 899
= 1202 1206
* 899 725
= 1208 0
* 935 918
= 1210 0
* 958 1019
= 1212 0
* 957 958
= 1214 0
* 1019 935
= 1216 0
* 957 17
* 1019 122
+ 1218 1219
+ 1220 899
* 958 17
* 935 122
+ 1222 1223
+ 1224 918
= 1221 1225
* 1020 137
= 59 1227
imp 1228 89
all 1229
imp 1230 89
= 59 936
imp 1232 89
all 1233
imp 1234 89
imp 1235 994
imp 1231 1236
imp 1226 1237
imp 920 1238
imp 1217 1239
imp 1215 1240
* 964 957
= 1242 0
* 964 5
* 958 137
+ 1244 1245
+ 1246 918
* 957 5
* 1019 137
+ 1248 1249
+ 1250 935
= 1247 1251
* 959 433
= 59 1253
imp 1254 89
all 1255
imp 1256 89
= 59 1193
imp 1258 89
all 1259
imp 1260 89
imp 1261 1007
imp 1257 1262
imp 1252 1263
imp 1211 1264
imp 1213 1265
imp 1243 1266
all 1267
* 1001 964
= 1269 0
* 1001 5
+ 1271 1218
+ 1272 935
+ 1244 1222
+ 1274 1019
= 1273 1275
= 59 1020
imp 1277 89
all 1278
imp 1279 89
v n15
+ 1281 1001
* 1282 17
= 59 1283
imp 1284 89
all 1285
imp 1286 89
imp 1280 1287
imp 994 1288
imp 1276 1289
imp 1217 1290
imp 1215 1291
imp 1270 1292
all 1293
all 1294
* 1281 1001
= 1296 0
* 958 122
= 1298 0
* 1281 5
* 964 17
+ 1300 1301
+ 1302 122
+ 1272 958
= 1303 1304
* 1002 122
= 59 1306
imp 1307 89
all 1308
imp 1309 89
+ 957 137
= 59 1311
imp 1312 89
all 1313
imp 1314 89
v n16
+ 1316 1281
* 1317 17
= 59 1318
imp 1319 89
all 1320
imp 1321 89
imp 1315 1322
imp 1310 1323
imp 1305 1324
imp 1299 1325
imp 1243 1326
imp 1297 1327
all 1328
all 1329
all 1330
* 1316 1281
= 1332 0
* 1316 5
* 1001 17
+ 1334 1335
+ 1336 122
+ 1302 137
= 1337 1338
* 1282 122
= 59 1340
imp 1341 89
all 1342
imp 1343 89
v n17
+ 1345 1316
* 1346 17
= 59 1347
imp 1348 89
all 1349
imp 1350 89
imp 898 1351
imp 1344 1352
imp 1339 1353
imp 888 1354
imp 1270 1355
imp 1333 1356
all 1357
all 1358
all 1359
all 1360
* 1345 1316
= 1362 0
* 1281 433
= 1364 0
* 1345 5
* 1281 17
+ 1366 1367
+ 1368 122
+ 1334 926
+ 1370 137
= 1369 1371
+ 1316 725
* 1373 122
= 59 1374
imp 1375 89
all 1376
imp 1377 89
v n18
+ 1379 1345
* 1380 17
= 59 1381
imp 1382 89
all 1383
imp 1384 89
imp 898 1385
imp 1378 1386
imp 1372 1387
imp 888 1388
imp 1365 1389
imp 1363 1390
all 1391
all 1392
all 1393
all 1394
all 1395
* 1379 1345
= 1397 0
* 1379 5
+ 1399 922
+ 1400 122
+ 1366 926
+ 1402 137
= 1401 1403
v n19
+ 1405 1379
* 1406 17
= 59 1407
imp 1408 89
all 1409
imp 1410 89
imp 898 1411
imp 934 1412
imp 1404 1413
imp 888 1414
imp 887 1415
imp 1398 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
* 1405 899
= 1424 0
* 1405 5
+ 1426 922
+ 1427 122
= 1428 928
v n20
+ 1430 918
* 1431 17
= 59 1432
imp 1433 89
all 1434
imp 1435 89
imp 898 1436
imp 934 1437
imp 1429 1438
imp 888 1439
imp 887 1440
imp 1425 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
spec 955 958 976
spec 1449 1019 1450
spec 1423 935 1451
spec 1396 918 1452
spec 1361 899 1453
spec 1331 725 1454
spec 1295 17 1455
spec 1268 5 1456
spec 1241 1 1457
mp 1213 1458 976
mp 1211 1459 976
mp 1209 1460 976
mp 1207 1461 976
* 17 936
* 122 1193
= 1464 1
* 17 918
* 17 935
+ 1466 1467
= 1 1194
= 1194 1
+ 918 935
* 1471 17
+ 935 1019
* 1473 122
= 1474 1
+ 1204 1200
+ 1223 1219
= 1477 1
+ 1466 1200
* 122 935
+ 1480 1219
+ 1480 1
= 1481 1482
* 1019 1
* 1 1019
= 1484 1485
spec 66 935 976
spec 1486 17 1487
refl 1479
law 1489
subst 1483 1200 1467 1488 1490
+ 1 1219
= 1477 1492
* 935 1
* 1 935
= 1494 1495
spec 66 918 976
spec 1496 17 1497
refl 1476
law 1499
subst 1493 1204 1466 1498 1500
subst 1478 1479 1468 1491 1501
* 1473 1
+ 1494 1484
= 1503 1504
+ 1019 5
* 1506 1
+ 1484 59
= 1507 1508
all 1509
spec 80 918 976
spec 1510 935 1511
spec 1505 17 1512
subst 1475 1476 1468 1502 1513
* 1 122
= 1194 1515
+ 1019 1
+ 1 1019
= 1517 1518
spec 15 935 976
spec 1519 918 1520
refl 937
law 1522
subst 1516 936 1471 1521 1523
subst 1470 1472 1468 1514 1524
subst 1469 937 1468 1525 1523
* 17 1471
+ 935 1
* 122 1528
+ 1480 316
= 1529 1530
* 137 8
+ 467 469
= 1532 1533
all 1534
spec 74 17 976
spec 1535 918 1536
spec 1531 935 1537
= 1464 316
refl 1463
law 1540
subst 1539 936 1471 1521 1541
subst 1465 1527 1468 1538 1542
subst 1465 1468 937 1526 1543
= 70 467
imp 1545 89
all 1546
imp 1547 89
imp 1029 1548
spec 795 1 976
spec 794 17 1550
spec 1549 936 1551
mp 368 1552 976
subst 429 1463 937 1544 1553
mp 1198 1462 1554
mp 1192 1555 976
mp 982 1187 1556
mp 963 977 1557
= 1 594
* 1 137
= 469 1560
spec 66 122 976
spec 1561 17 1562
refl 536
law 1564
subst 1559 536 749 1563 1565
spec 1549 122 1551
mp 368 1567 976
subst 429 749 536 1566 1568
subst 429 536 433 976 1569
mp 729 1558 1570
intro 1571
intro 1572
gen 1573
intro 1574
intro 1575
intro 1576
intro 1577
intro 1578
intro 1579
intro 1580
intro 1581
intro 1582
intro 1583
gen 1584
gen 1585
gen 1586
gen 1587
gen 1588
gen 1589
gen 1590
gen 1591
gen 1592
gen 1593
gen 1594
intro 1595
+ 921 925
* 1188 5
+ 1200 1204
= 1599 1
* 5 899
* 5 918
+ 1601 1602
= 1 937
= 937 1
+ 899 918
* 1606 5
= 1472 1
+ 925 921
= 1476 1
+ 1601 921
+ 1466 1
= 1479 1612
spec 1496 5 1497
refl 1611
law 1615
subst 1613 921 1602 1614 1616
+ 1 1200
= 1476 1618
* 918 1
* 1 918
= 1620 1621
spec 66 899 976
spec 1622 5 1623
refl 1609
law 1625
subst 1619 925 1601 1624 1626
subst 1610 1611 1603 1617 1627
* 1471 1
+ 1620 1494
= 1629 1630
+ 935 5
* 1632 1
+ 1494 59
= 1633 1634
all 1635
spec 80 899 976
spec 1636 918 1637
spec 1631 5 1638
subst 1608 1609 1603 1628 1639
* 1 17
= 937 1641
+ 1 935
= 1528 1643
spec 15 918 976
spec 1644 899 1645
refl 1598
law 1647
subst 1642 1188 1606 1646 1648
subst 1605 1607 1603 1640 1649
subst 1604 1598 1603 1650 1648
+ 1602 1601
+ 1467 1
+ 1 1467
= 1653 1654
spec 15 1602 976
spec 1655 1601 1656
+ 1602 925
+ 1467 1204
= 1659 1653
refl 1658
law 1661
subst 1660 925 1601 1624 1662
+ 1 1204
= 1599 1664
refl 1597
law 1666
subst 1665 921 1602 1614 1667
subst 1600 1658 1652 1663 1668
subst 1600 1652 1603 1657 1669
subst 1600 1603 1598 1651 1670
* 899 122
* 725 122
+ 1672 1673
= 59 1674
imp 1675 89
all 1676
imp 1677 89
* 922 926
= 1679 0
* 921 925
= 1681 0
* 1200 1204
= 1683 0
* 1672 1673
= 1685 0
* 433 137
= 1687 0
+ 1200 1672
+ 1689 137
+ 1204 1673
+ 1691 433
= 1690 1692
* 918 137
* 899 137
+ 1694 1695
= 59 1696
imp 1697 89
all 1698
imp 1699 89
+ 725 433
= 59 1701
imp 1702 89
all 1703
imp 1704 89
+ 1219 1223
= 59 1706
imp 1707 89
all 1708
imp 1709 89
imp 1705 1710
imp 1700 1711
imp 1693 1712
imp 1688 1713
imp 1686 1714
imp 1684 1715
* 1219 1223
= 1717 0
* 1694 1695
= 1719 0
* 725 5
= 1721 0
+ 1219 1694
+ 1723 5
+ 1223 1695
+ 1725 725
= 1724 1726
* 935 433
* 918 433
+ 1728 1729
= 59 1730
imp 1731 89
all 1732
imp 1733 89
+ 899 17
= 59 1735
imp 1736 89
all 1737
imp 1738 89
+ 1245 1249
= 59 1740
imp 1741 89
all 1742
imp 1743 89
imp 1739 1744
imp 1734 1745
imp 1727 1746
imp 1722 1747
imp 1720 1748
imp 1718 1749
all 1750
* 1245 1249
= 1752 0
* 1728 1729
= 1754 0
+ 1245 1728
+ 1756 5
+ 1249 1729
+ 1758 17
= 1757 1759
* 1019 725
* 935 725
+ 1761 1762
= 59 1763
imp 1764 89
all 1765
imp 1766 89
* 957 433
* 958 433
+ 1768 1769
= 59 1770
imp 1771 89
all 1772
imp 1773 89
imp 877 1774
imp 1767 1775
imp 1760 1776
imp 872 1777
imp 1755 1778
imp 1753 1779
all 1780
all 1781
* 1768 1769
= 1783 0
* 1761 122
= 1785 0
+ 1768 1761
+ 1787 5
+ 1769 122
+ 1789 17
= 1788 1790
* 958 899
+ 1792 137
= 59 1793
imp 1794 89
all 1795
imp 1796 89
* 964 725
* 957 725
+ 1798 1799
= 59 1800
imp 1801 89
all 1802
imp 1803 89
imp 877 1804
imp 1797 1805
imp 1791 1806
imp 872 1807
imp 1786 1808
imp 1784 1809
all 1810
all 1811
all 1812
* 1798 1799
= 1814 0
+ 1798 137
+ 1816 5
+ 1799 122
+ 1818 17
= 1817 1819
* 1001 899
* 964 899
+ 1821 1822
= 59 1823
imp 1824 89
all 1825
imp 1826 89
imp 877 1827
imp 898 1828
imp 1820 1829
imp 872 1830
imp 888 1831
imp 1815 1832
all 1833
all 1834
all 1835
all 1836
* 1821 433
= 1838 0
+ 1821 137
+ 1840 5
= 1841 892
* 1281 918
+ 1843 725
= 59 1844
imp 1845 89
all 1846
imp 1847 89
imp 877 1848
imp 898 1849
imp 1842 1850
imp 872 1851
imp 888 1852
imp 1839 1853
all 1854
all 1855
all 1856
all 1857
all 1858
spec 916 921 976
spec 1859 925 1860
spec 1837 922 1861
spec 1813 926 1862
spec 1782 137 1863
spec 1751 122 1864
spec 1716 1 1865
= 1683 1
* 5 5
* 919 1868
* 17 17
* 1210 1870
= 1871 1
* 0 1868
spec 49 1868 976
* 1 1870
= 1871 1875
refl 1869
law 1877
subst 1876 919 0 976 1878
subst 1872 1873 0 1874 1879
* 899 918
* 5 1881
* 5 1882
= 1 1871
* 1881 1868
* 918 935
* 1886 1870
= 1887 1
* 5 1602
* 899 1889
* 17 1467
* 918 1891
= 1892 1
* 899 1602
* 5 1894
* 918 1467
* 17 1896
= 1897 70
= 1896 1
* 1601 918
* 1466 1
* 17 1620
= 1901 1902
* 158 1
* 122 59
= 1904 1905
all 1906
spec 86 5 976
spec 1907 899 1908
spec 1903 918 1909
* 925 918
* 1204 935
= 1912 1495
refl 1911
law 1914
subst 1913 925 1601 1624 1915
= 1 1912
* 1204 1
* 918 70
= 1918 1919
* 935 5
* 1921 1
* 935 59
= 1922 1923
all 1924
spec 86 899 976
spec 1925 5 1926
spec 1920 918 1927
subst 1917 1911 1894 1928 1915
subst 1899 1911 1900 1916 1929
subst 1899 1900 1882 1910 1930
refl 1895
law 1932
subst 1898 1894 1882 1931 1933
* 1601 1602
spec 1903 1602 1909
* 925 1602
* 1204 1467
* 1 1467
= 1938 1939
refl 1937
law 1941
subst 1940 925 1601 1624 1942
= 1 1938
spec 1920 1602 1927
subst 1944 1937 1890 1945 1942
subst 1893 1937 1935 1943 1946
subst 1893 1935 1895 1936 1947
subst 1893 1895 1883 1934 1948
* 918 1868
* 899 1950
* 935 1870
* 918 1952
= 1953 1620
= 1952 1
* 5 921
* 17 1200
= 1957 70
refl 1956
law 1959
subst 1958 921 1602 1614 1960
* 1602 5
* 1467 1
* 17 1494
= 1963 1964
spec 1907 918 1908
spec 1965 5 1966
* 921 5
* 1200 17
= 1969 1641
refl 1968
law 1971
subst 1970 921 1602 1614 1972
= 1 1969
* 1200 1
* 935 70
= 1975 1976
* 1203 1
* 1019 59
= 1978 1979
all 1980
spec 86 918 976
spec 1981 5 1982
spec 1977 5 1983
subst 1974 1968 1950 1984 1972
subst 1955 1968 1962 1973 1985
subst 1955 1962 1956 1967 1986
subst 1955 1956 1889 1961 1987
refl 1951
law 1989
subst 1954 1950 1889 1988 1990
* 1886 1
* 918 1494
= 1992 1993
spec 1925 918 1926
spec 1994 1868 1995
subst 1888 1951 1890 1991 1996
subst 1888 1890 1883 1949 1997
spec 1496 899 1497
subst 1876 919 1881 1999 1878
subst 1872 1885 1883 1998 2000
subst 1884 1869 1883 2001 1878
* 1602 1601
* 1467 1466
= 2004 1
* 918 1601
* 5 2006
* 935 1466
* 17 2008
= 2009 70
= 2008 1
* 5 919
* 17 1210
= 2013 70
refl 2012
law 2015
subst 2014 919 1881 1999 2016
* 1602 899
spec 1965 899 1966
* 921 899
* 1200 918
= 2021 1621
refl 2020
law 2023
subst 2022 921 1602 1614 2024
= 1 2021
spec 1977 899 1983
subst 2026 2020 2006 2027 2024
subst 2011 2020 2018 2025 2028
subst 2011 2018 2012 2019 2029
subst 2011 2012 1882 2017 2030
refl 2007
law 2032
subst 2010 2006 1882 2031 2033
spec 1965 1601 1966
subst 2005 2007 1883 2034 2035
* 1602 925
* 1467 1204
= 2038 1963
refl 2037
law 2040
subst 2039 925 1601 1624 2041
* 1 1204
= 1683 2043
refl 1681
law 2045
subst 2044 921 1602 1614 2046
subst 1867 2037 2003 2042 2047
subst 1867 2003 1883 2036 2048
subst 1867 1883 1869 2002 2049
subst 1867 1869 0 1880 2050
mp 1682 1866 2051
= 1685 1
* 886 1870
* 122 122
* 1208 2055
= 2056 1
* 0 1870
spec 49 1870 976
* 1 2055
= 2056 2060
refl 2054
law 2062
subst 2061 886 0 976 2063
subst 2057 2058 0 2059 2064
* 433 725
* 17 2066
* 17 2067
= 1 2056
* 2066 1870
* 725 899
* 2071 2055
= 2072 1
* 17 725
* 17 2074
* 433 2075
* 122 899
* 122 2077
* 725 2078
= 2079 1
* 433 2074
* 17 2081
* 725 2077
* 122 2083
= 2084 316
= 2083 1
* 739 725
* 122 725
* 2088 1
* 122 1087
= 2089 2090
* 467 1
* 137 59
= 2092 2093
all 2094
spec 86 17 976
spec 2095 433 2096
spec 2091 725 2097
* 926 725
* 1673 899
* 1 899
= 2100 2101
* 1 725
= 1087 2103
spec 66 433 976
spec 2104 17 2105
refl 2099
law 2107
subst 2102 926 739 2106 2108
= 1 2100
* 1673 1
* 725 316
= 2111 2112
* 925 1
* 899 59
= 2114 2115
all 2116
spec 86 433 976
spec 2117 17 2118
spec 2113 725 2119
subst 2110 2099 2081 2120 2108
subst 2086 2099 2087 2109 2121
subst 2086 2087 2067 2098 2122
refl 2082
law 2124
subst 2085 2081 2067 2123 2125
* 739 2074
spec 2091 2074 2097
* 926 2074
* 1673 2077
* 1 2077
= 2130 2131
refl 2129
law 2133
subst 2132 926 739 2106 2134
= 1 2130
spec 2113 2074 2119
subst 2136 2129 2076 2137 2134
subst 2080 2129 2127 2135 2138
subst 2080 2127 2082 2128 2139
subst 2080 2082 2068 2126 2140
* 725 1870
* 433 2142
* 899 2055
* 725 2144
= 2145 1087
= 2144 1
* 17 922
* 122 1672
= 2149 316
* 899 1
= 2151 2101
spec 66 725 976
spec 2152 17 2153
refl 2148
law 2155
subst 2150 922 2074 2154 2156
* 2074 17
* 2077 1
* 122 2151
= 2159 2160
spec 2095 725 2096
spec 2161 17 2162
* 922 17
* 1672 122
= 2165 1515
refl 2164
law 2167
subst 2166 922 2074 2154 2168
= 1 2165
* 1672 1
* 899 316
= 2171 2172
* 921 1
* 918 59
= 2174 2175
all 2176
spec 86 725 976
spec 2177 17 2178
spec 2173 17 2179
subst 2170 2164 2142 2180 2168
subst 2147 2164 2158 2169 2181
subst 2147 2158 2148 2163 2182
subst 2147 2148 2075 2157 2183
refl 2143
law 2185
subst 2146 2142 2075 2184 2186
* 2071 1
* 725 2151
= 2188 2189
spec 2117 725 2118
spec 2190 1870 2191
subst 2073 2143 2076 2187 2192
subst 2073 2076 2068 2141 2193
spec 2152 433 2153
subst 2061 886 2066 2195 2063
subst 2057 2070 2068 2194 2196
subst 2069 2054 2068 2197 2063
* 2074 739
* 2077 2088
= 2200 1
* 725 739
* 17 2202
* 899 2088
* 122 2204
= 2205 316
= 2204 1
* 17 886
* 122 1208
= 2209 316
refl 2208
law 2211
subst 2210 886 2066 2195 2212
* 2074 433
spec 2161 433 2162
* 922 433
* 1672 725
= 2217 2103
refl 2216
law 2219
subst 2218 922 2074 2154 2220
= 1 2217
spec 2173 433 2179
subst 2222 2216 2202 2223 2220
subst 2207 2216 2214 2221 2224
subst 2207 2214 2208 2215 2225
subst 2207 2208 2067 2213 2226
refl 2203
law 2228
subst 2206 2202 2067 2227 2229
spec 2161 739 2162
subst 2201 2203 2068 2230 2231
* 2074 926
* 2077 1673
= 2234 2159
refl 2233
law 2236
subst 2235 926 739 2106 2237
* 1 1673
= 1685 2239
refl 1679
law 2241
subst 2240 922 2074 2154 2242
subst 2053 2233 2199 2238 2243
subst 2053 2199 2068 2232 2244
subst 2053 2068 2054 2198 2245
subst 2053 2054 0 2065 2246
mp 1680 2052 2247
mp 888 2248 976
mp 929 2249 976
* 1701 17
+ 922 926
= 930 1
+ 739 2074
= 1 1674
= 1674 1
+ 2074 739
+ 2077 1
+ 1 2077
= 2258 2259
spec 15 2074 976
spec 2260 739 2261
+ 2074 926
+ 2077 1673
= 2264 2258
refl 2263
law 2266
subst 2265 926 739 2106 2267
+ 1 1673
= 1674 2269
refl 2252
law 2271
subst 2270 922 2074 2154 2272
subst 2256 2263 2257 2268 2273
subst 2256 2257 2254 2262 2274
subst 2255 2252 2254 2275 2272
+ 433 725
* 2277 17
+ 725 899
* 2279 122
= 2280 1
+ 926 922
+ 1673 1672
= 2283 1
+ 739 922
+ 2088 1672
+ 2088 1
= 2286 2287
refl 2285
law 2289
subst 2288 922 2074 2154 2290
+ 1 1672
= 2283 2292
refl 2282
law 2294
subst 2293 926 739 2106 2295
subst 2284 2285 2254 2291 2296
* 2279 1
+ 1087 2151
= 2298 2299
+ 899 5
* 2301 1
+ 2151 59
= 2302 2303
all 2304
spec 80 433 976
spec 2305 725 2306
spec 2300 17 2307
subst 2281 2282 2254 2297 2308
= 930 1515
+ 899 1
+ 1 899
= 2311 2312
spec 15 725 976
spec 2313 433 2314
refl 2251
law 2316
subst 2310 1701 2277 2315 2317
subst 2253 2278 2254 2309 2318
subst 2253 2254 2252 2276 2319
subst 429 2251 2252 2320 976
mp 1678 2250 2321
mp 898 2322 976
subst 429 1597 1598 1671 2323
intro 2324
intro 2325
intro 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
gen 2333
gen 2334
gen 2335
gen 2336
gen 2337
gen 2338
mp 956 1596 2339
intro 2340
= 725 0
imp 2342 89
= 433 0
+ 889 122
= 59 2345
imp 2346 89
all 2347
imp 2348 89
+ 899 433
+ 2350 17
= 59 2351
imp 2352 89
all 2353
imp 2354 89
= 70 918
imp 2356 89
all 2357
imp 2358 89
+ 918 5
= 70 2360
imp 2361 89
all 2362
imp 2363 89
imp 429 2364
imp 2359 2365
spec 870 1 976
spec 869 725 2367
spec 2366 433 2368
= 59 2350
imp 2370 89
all 2371
imp 2372 89
imp 2364 2359
imp 429 2374
spec 415 1 976
spec 414 725 2376
spec 2375 137 2377
imp 372 89
imp 507 2379
imp 507 89
imp 729 2381
imp 2382 89
imp 1705 2383
imp 1688 2384
imp 973 878
imp 2386 89
imp 1739 2387
imp 1722 2388
all 2389
spec 884 137 976
spec 2390 122 2391
spec 2385 1 2392
mp 888 2393 976
mp 898 2394 976
mp 507 976 976
intro 2396
intro 2397
mp 2380 2395 2398
intro 2399
dne 2400
mp 507 2378 2401
+ 918 725
+ 2403 5
= 70 2404
imp 2405 89
all 2406
imp 2407 89
= 70 2403
imp 2409 89
all 2410
imp 2411 89
imp 2408 2412
imp 429 2413
spec 414 889 2376
spec 2414 5 2415
= 536 0
+ 137 122
= 59 2418
imp 2419 89
all 2420
imp 2421 89
imp 368 89
imp 372 2423
imp 2424 89
imp 2422 2425
imp 2417 2426
= 467 0
+ 433 17
= 59 2429
imp 2430 89
all 2431
imp 2432 89
imp 507 878
imp 2434 89
imp 2433 2435
imp 2428 2436
all 2437
spec 884 17 976
spec 2438 5 2439
spec 2427 1 2440
mp 872 2441 976
mp 877 2442 976
mp 249 976 976
intro 2444
intro 2445
mp 879 2443 2446
intro 2447
dne 2448
mp 249 2416 2449
mp 2355 2450 976
mp 2373 2402 2451
mp 973 2369 2452
mp 729 2453 976
intro 2454
= 1 2351
refl 890
law 2457
subst 2456 890 892 976 2458
subst 429 892 890 2459 976
mp 2355 2455 2460
intro 2461
= 59 889
imp 2463 89
all 2464
imp 2465 89
= 70 2350
imp 2467 89
all 2468
imp 2469 89
+ 2350 5
= 70 2471
imp 2472 89
all 2473
imp 2474 89
imp 429 2475
imp 2470 2476
spec 869 891 2367
spec 2477 17 2478
imp 1141 89
all 2480
imp 2481 89
= 70 2301
imp 2483 89
all 2484
imp 2485 89
imp 429 2486
imp 2482 2487
spec 869 433 2367
spec 2488 122 2489
mp 729 2490 976
mp 372 976 976
intro 2492
intro 2493
mp 2380 2395 2494
intro 2495
dne 2496
mp 372 2491 2497
mp 2466 2479 2498
mp 368 976 976
intro 2500
intro 2501
mp 879 2443 2502
intro 2503
dne 2504
mp 368 2499 2505
mp 2349 2462 2506
intro 2507
= 1 725
refl 433
law 2510
subst 2509 433 0 976 2511
spec 102 1 976
subst 429 0 433 2512 2513
mp 729 2508 2514
intro 2515
= 2151 0
= 899 0
imp 2518 89
imp 2519 201
imp 2517 2520
spec 865 725 976
spec 2521 433 2522
mp 887 2523 976
mp 2343 2524 976
mp 2344 2516 2525
mp 904 976 2526
intro 2527
mp 973 2369 976
imp 2486 2482
imp 429 2530
spec 414 433 2376
spec 2531 122 2532
mp 372 2533 2497
imp 2475 2470
imp 429 2535
spec 414 891 2376
spec 2536 17 2537
mp 368 2538 2505
mp 2349 2539 976
mp 2466 2534 2540
mp 729 2529 2541
intro 2542
subst 429 890 892 976 976
mp 2349 2543 2544
intro 2545
imp 429 2408
imp 2412 2547
spec 869 889 2367
spec 2548 5 2549
spec 2366 137 2368
mp 973 2551 976
mp 507 2552 2401
mp 2373 2550 2553
mp 249 2554 2449
mp 2355 2546 2555
intro 2556
= 1 899
refl 725
law 2559
subst 2558 725 0 976 2560
subst 429 0 725 2561 2513
mp 973 2557 2562
mp 904 976 2563
intro 2564
mp 2343 2528 2565
intro 2566
dne 2567
intro 2568
intro 2569
intro 2570
intro 2571
intro 2572
intro 2573
gen 2574
gen 2575
gen 2576
gen 2577
gen 2578
gen 2579
gen 2580
mp 917 2341 2581
intro 2582
= 873 1
+ 17 0
add0 17
law 2586
= 873 123
refl 18
law 2589
subst 2588 5 0 976 2590
subst 2584 2585 17 2587 2591
subst 429 18 17 2592 976
mp 368 976 2593
refl 5
law 2595
subst 335 5 0 976 2596
subst 429 0 5 2597 2513
mp 249 2594 2598
intro 2599
intro 2600
= 316 0
imp 647 89
imp 2603 201
imp 2602 2604
spec 865 17 976
spec 2605 5 2606
mp 872 2607 976
mp 711 2608 976
mp 334 2601 2609
mp 880 976 2610
intro 2611
refl 17
law 2613
subst 310 17 0 976 2614
subst 429 0 17 2615 2513
mp 368 976 2616
+ 0 5
spec 3 5 976
= 873 42
subst 2620 17 0 976 2590
subst 2584 2618 5 2619 2621
subst 429 18 5 2622 976
mp 249 2617 2623
intro 2624
mp 880 976 2625
intro 2626
mp 711 2612 2627
intro 2628
dne 2629
intro 2630
intro 2631
gen 2632
gen 2633
gen 2634
mp 885 2583 2635
intro 2636
= 469 873
imp 2638 89
all 2639
imp 2640 89
= 469 17
imp 2642 89
all 2643
= 436 2418
imp 2645 89
all 2646
imp 2647 89
= 1532 873
spec 2646 8 976
* 433 18
= 2651 1
+ 926 434
= 2653 1
= 435 138
refl 479
law 2656
subst 2655 469 17 976 2657
+ 1 434
= 2653 2659
refl 1533
law 2661
subst 2660 467 122 976 2662
subst 2654 479 873 2658 2663
* 433 25
+ 926 436
= 2665 2666
* 725 8
+ 1721 1087
= 2668 2669
all 2670
spec 74 137 976
spec 2671 5 2672
spec 2667 1 2673
subst 2652 1533 873 2664 2674
mp 2649 2650 2675
intro 2676
mp 2648 976 2677
intro 2678
gen 2679
mp 2644 976 2680
intro 2681
dne 2682
mp 2641 976 2683
intro 2684
gen 2685
mp 397 976 2686
intro 2687
dne 2688
intro 2689
intro 2690
gen 2691
gen 2692
gen 2693
mp 871 2637 2694
intro 2695
= 0 59
= 0 1
imp 2698 89
imp 264 2699
spec 199 0 976
spec 2700 59 2701
= 260 158
imp 2703 89
all 2704
imp 2705 89
imp 264 2706
imp 315 2707
spec 860 5 976
spec 2708 1 2709
= 0 5
imp 2711 89
= 2 17
imp 2713 89
all 2714
imp 2715 89
imp 2699 264
imp 112 2717
spec 220 0 976
spec 2718 5 2719
spec 112 5 976
mp 2716 2720 2721
refl 0
law 2723
subst 201 0 5 976 2724
mp 334 976 2725
intro 2726
mp 2712 2722 2727
mp 340 2710 2728
spec 2718 1 2719
spec 112 1 976
mp 112 2730 2731
subst 201 0 1 976 2724
mp 201 976 2733
intro 2734
mp 2699 2732 2735
mp 264 2729 2736
mp 857 2702 2737
= 1 69
refl 59
law 2740
subst 2739 59 0 976 2741
mp 2697 2738 2742
intro 2743
dne 2744
mp 201 976 2745
intro 2746
mp 201 976 976
intro 2748
mp 202 2747 2749
intro 2750
dne 2751
intro 2752
intro 2753
gen 2754
gen 2755
mp 866 2696 2756
intro 2757
* 51 51
+ 2759 1
= 2760 69
imp 2761 89
all 2762
imp 2763 89
= 260 2759
imp 2765 89
all 2766
imp 2767 89
= 2760 5
imp 2769 89
all 2770
imp 2771 89
imp 2772 264
imp 2768 2773
imp 118 264
imp 340 2775
all 2776
spec 135 51 976
spec 2777 2759 2778
spec 2774 59 2779
= 51 2759
= 51 1
imp 2782 264
spec 120 51 976
spec 2783 2759 2784
= 1 2759
spec 56 51 976
refl 2759
law 2788
subst 2786 2759 51 2787 2789
mp 2781 2785 2790
mp 2768 2780 2791
= 2760 158
imp 2793 89
all 2794
imp 2795 89
imp 264 2796
imp 315 2797
* 51 17
+ 2799 1
= 2800 467
imp 2801 89
all 2802
imp 2803 89
imp 118 2804
imp 653 2805
all 2806
= 2800 158
imp 2808 89
all 2809
imp 2810 89
imp 118 2811
imp 315 2812
all 2813
all 2814
spec 167 51 976
spec 2815 5 2816
spec 2807 51 2817
spec 2798 1 2818
mp 340 2819 976
mp 264 2820 976
mp 2764 2792 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 861 2758 2826
intro 2827
spec 841 1 976
* 137 51
= 2092 2830
imp 2831 89
all 2832
imp 2833 89
= 137 0
imp 2835 89
* 926 1
= 2837 434
imp 2838 89
all 2839
imp 2840 89
imp 2841 429
imp 2836 2842
imp 2344 89
* 922 1
= 2845 1721
imp 2846 89
all 2847
imp 2848 89
imp 2849 429
imp 2844 2850
all 2851
spec 715 122 976
spec 2852 1 2853
spec 2843 51 2854
= 0 122
spec 2700 122 2701
mp 653 2857 976
= 1 137
refl 122
law 2860
subst 2859 122 0 976 2861
mp 2856 2858 2862
intro 2863
mp 2603 2855 2864
= 2837 5
imp 2866 89
all 2867
imp 2868 89
* 122 51
= 1 2830
spec 53 122 976
refl 2870
law 2873
subst 2871 2870 122 2872 2874
= 2092 433
imp 2876 89
all 2877
imp 2878 89
= 2092 725
imp 2880 89
all 2881
imp 2882 89
mp 1053 976 976
intro 2884
intro 2885
mp 1055 976 2886
intro 2887
dne 2888
mp 1050 976 976
intro 2890
intro 2891
mp 1052 2889 2892
intro 2893
dne 2894
spec 1049 316 2895
imp 429 2841
imp 429 2849
all 2898
spec 709 122 976
spec 2899 1 2900
spec 2897 17 2901
mp 368 2902 976
subst 2869 536 433 976 2903
mp 2883 2896 2904
spec 2897 5 2901
mp 249 2906 976
subst 2869 158 137 976 2907
mp 2879 2905 2908
subst 2869 122 2870 2875 2909
mp 2834 2865 2910
mp 776 2829 2911
intro 2912
intro 2913
gen 2914
intro 2915
intro 2916
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
gen 2922
gen 2923
mp 853 2828 2924
intro 2925
spec 839 1 976
spec 838 51 2927
mp 776 2928 976
spec 97 1 976
mp 97 2929 2930
intro 2931
gen 2932
mp 842 2926 2933
intro 2934
= 8 122
imp 2936 89
all 2937
imp 2938 89
imp 2939 610
imp 131 2940
spec 224 5 976
spec 2941 1 2942
imp 202 131
imp 406 2944
spec 829 5 976
spec 2945 1 2946
mp 429 2947 976
mp 202 2948 976
mp 118 2943 2949
spec 829 1 976
spec 828 5 2951
mp 249 2952 976
mp 862 2953 976
mp 214 2950 2954
mp 114 976 2955
intro 2956
= 1 5
subst 114 0 5 2597 976
intro 2959
= 48 17
imp 2961 89
all 2962
imp 2963 89
spec 835 5 976
subst 368 1 0 976 976
mp 2964 2965 2966
mp 334 2960 2967
refl 1
law 2969
subst 2958 1 5 2968 2970
mp 114 976 2971
intro 2972
mp 202 2957 2973
intro 2974
dne 2975
mp 114 976 2976
intro 2977
subst 2958 1 0 976 2970
subst 610 0 1 2979 976
intro 2980
spec 835 1 976
subst 249 5 0 976 976
mp 834 2982 2983
mp 201 2981 2984
mp 114 976 2985
intro 2986
mp 862 2978 2987
intro 2988
dne 2989
intro 2990
intro 2991
gen 2992
gen 2993
mp 840 2935 2994
intro 2995
spec 49 1 976
* 0 5
= 1 2998
refl 48
law 3000
subst 2999 48 5 976 3001
subst 610 48 0 2997 3002
mp 334 976 3003
intro 3004
gen 3005
mp 833 976 3006
intro 3007
dne 3008
intro 3009
gen 3010
mp 836 2996 3011
intro 3012
+ 158 1
= 3014 17
imp 3015 89
all 3016
imp 3017 89
= 123 158
imp 3019 89
all 3020
imp 3021 89
= 138 156
imp 3023 89
all 3024
imp 3025 89
= 157 5
imp 3027 89
all 3028
imp 3029 89
= 138 5
imp 3031 89
all 3032
imp 3033 89
imp 3030 3034
imp 3026 3035
+ 433 1
= 3037 17
imp 3038 89
all 3039
imp 3040 89
= 3037 5
imp 3042 89
all 3043
imp 3044 89
imp 118 3045
imp 3041 3046
all 3047
spec 135 17 976
spec 3048 70 3049
spec 3036 5 3050
= 138 467
imp 3052 89
all 3053
imp 3054 89
imp 264 3055
spec 825 17 976
spec 3056 1 3057
mp 264 3058 2736
mp 3022 3051 3059
= 158 1
imp 3061 3030
spec 120 70 976
spec 3062 5 3063
mp 426 3064 976
mp 3018 3060 3065
intro 3066
* 17 0
mul0 17
law 3069
= 158 316
refl 70
law 3072
subst 3071 1 0 976 3073
subst 3061 3068 0 3070 3074
= 1 158
subst 3076 70 5 976 3073
subst 610 70 0 3075 3077
mp 334 976 3078
intro 3079
mp 202 3067 3080
mp 127 976 3081
intro 3082
gen 3083
mp 428 976 3084
intro 3085
dne 3086
intro 3087
intro 3088
gen 3089
gen 3090
mp 830 3013 3091
intro 3092
* 17 51
+ 3094 1
= 3095 69
imp 3096 89
all 3097
imp 3098 89
= 25 3094
imp 3100 89
all 3101
imp 3102 89
= 123 2870
imp 3104 89
all 3105
imp 3106 89
+ 2870 1
= 3108 5
imp 3109 89
all 3110
imp 3111 89
imp 3112 131
imp 3107 3113
= 138 17
imp 3115 89
all 3116
imp 3117 89
imp 118 3034
imp 3118 3119
all 3120
* 5 51
spec 135 5 976
spec 3121 3122 3123
spec 3114 59 3124
= 5 3122
imp 610 131
spec 120 5 976
spec 3127 3122 3128
= 1 3094
spec 53 5 976
refl 3122
law 3132
subst 3130 3122 5 3131 3133
mp 3126 3129 3134
mp 3103 3125 3135
= 25 17
imp 3137 89
all 3138
imp 3139 89
= 123 122
imp 3141 89
all 3142
imp 3143 89
= 3108 158
imp 3145 89
all 3146
imp 3147 89
imp 264 3148
imp 3144 3149
= 138 137
imp 3151 89
all 3152
imp 3153 89
= 157 467
imp 3155 89
all 3156
imp 3157 89
imp 118 3158
imp 3154 3159
all 3160
= 3037 122
imp 3162 89
all 3163
imp 3164 89
+ 926 1
= 3166 158
imp 3167 89
all 3168
imp 3169 89
imp 118 3170
imp 3165 3171
all 3172
all 3173
spec 167 5 976
spec 3174 5 3175
spec 3161 51 3176
spec 3150 1 3177
spec 107 5 976
mp 3140 3178 3179
mp 264 3180 976
mp 3099 3136 3181
intro 3182
gen 3183
gen 3184
mp 826 3093 3185
intro 3186
spec 1024 1 976
= 70 433
imp 3189 89
all 3190
imp 3191 89
= 436 5
imp 3193 89
all 3194
imp 3195 89
imp 3196 429
imp 3192 3197
spec 700 1 976
spec 699 122 3199
spec 3198 17 3200
mp 372 3201 976
mp 494 3202 976
mp 368 3188 3203
mp 249 3204 976
intro 3205
intro 3206
gen 3207
intro 3208
intro 3209
gen 3210
gen 3211
gen 3212
mp 819 3187 3213
intro 3214
spec 53 17 976
= 59 158
imp 3217 89
all 3218
imp 3219 89
imp 368 776
imp 249 3221
all 3222
imp 3223 89
imp 772 3224
imp 3225 89
imp 3226 89
imp 97 3227
imp 3228 89
= 55 122
imp 3230 89
all 3231
imp 3232 89
imp 372 776
imp 368 3234
all 3235
imp 3236 89
imp 3233 3237
imp 3238 89
imp 3239 89
imp 772 3240
imp 3241 89
= 59 156
imp 3243 89
all 3244
imp 3245 89
= 59 594
imp 3247 89
all 3248
imp 3249 89
= 59 2830
imp 3251 89
all 3252
imp 3253 89
imp 3250 3254
imp 3246 3255
imp 3242 3256
= 55 137
imp 3258 89
all 3259
imp 3260 89
imp 507 776
imp 372 3262
all 3263
imp 3264 89
imp 3261 3265
imp 3266 89
imp 3267 89
imp 3233 3268
imp 3269 89
= 59 3094
imp 3271 89
all 3272
imp 3273 89
imp 748 3274
imp 753 3275
imp 3270 3276
all 3277
imp 729 372
imp 507 3279
all 3280
imp 3281 89
imp 720 3282
imp 3283 89
imp 3284 89
imp 724 3285
imp 3286 89
imp 743 753
imp 748 3288
imp 3287 3289
all 3290
all 3291
spec 760 1 976
spec 759 5 3293
spec 3292 51 3294
spec 3278 17 3295
spec 3257 1 3296
spec 787 1 976
spec 786 5 3298
mp 799 3299 976
mp 3229 3297 3300
= 1641 70
spec 3218 17 976
= 316 1515
spec 66 17 976
spec 3304 1 3305
subst 3076 70 1641 3306 3073
mp 3302 3303 3307
intro 3308
mp 3220 3301 3309
mp 803 3310 976
subst 429 3094 17 3216 3311
intro 3312
mp 804 976 3313
spec 1549 5 1551
mp 368 3315 976
intro 3316
mp 805 3314 3317
intro 3318
intro 3319
gen 3320
gen 3321
gen 3322
mp 812 3215 3323
intro 3324
= 469 536
imp 3326 89
all 3327
imp 3328 89
* 122 64
= 3330 69
spec 3327 64 976
* 5 17
* 137 3333
= 3334 1
* 316 5
* 467 17
= 3337 1641
refl 3336
law 3339
subst 3338 316 17 976 3340
= 1 3337
* 434 1
* 433 59
= 3343 3344
all 3345
spec 86 122 976
spec 3346 1 3347
spec 2094 5 3348
subst 3342 3336 3330 3349 3340
subst 3335 3336 69 3341 3350
mp 3331 3332 3351
intro 3352
mp 3329 976 3353
intro 3354
gen 3355
mp 397 976 3356
intro 3357
dne 3358
intro 3359
gen 3360
gen 3361
gen 3362
mp 796 3325 3363
intro 3364
spec 97 5 976
mp 772 976 3366
mp 97 976 2930
spec 763 1 976
spec 762 51 3369
mp 368 3188 976
mp 249 3371 976
mp 765 3370 3372
intro 3373
intro 3374
gen 3375
mp 779 3368 3376
intro 3377
mp 782 3367 3378
intro 3379
intro 3380
gen 3381
gen 3382
mp 788 3365 3383
intro 3384
spec 92 5 976
subst 406 5 1 976 3386
intro 3387
gen 3388
gen 3389
mp 764 3385 3390
intro 3391
= 59 2088
imp 3393 89
all 3394
imp 3395 89
* 122 433
= 59 3397
imp 3398 89
all 3399
imp 3400 89
* 137 899
= 59 3402
imp 3403 89
all 3404
imp 3405 89
* 137 725
= 59 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 249
imp 3406 3412
all 3413
imp 3414 89
imp 3401 3415
imp 3416 89
imp 3417 89
imp 3396 3418
imp 3419 89
imp 3420 89
all 3421
* 433 918
= 59 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 373
all 3428
imp 3429 89
imp 249 3430
imp 3431 89
imp 3432 89
imp 3406 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
* 5 122
* 5 137
spec 695 3440 976
spec 3438 3439 3441
* 122 137
= 70 3443
imp 3444 89
all 3445
imp 3446 89
= 316 3397
imp 3448 89
all 3449
imp 3450 89
= 316 2088
imp 3452 89
all 3453
imp 3454 89
mp 3417 976 976
intro 3456
intro 3457
mp 3419 976 3458
intro 3459
dne 3460
mp 3414 976 976
intro 3462
intro 3463
mp 3416 3461 3464
intro 3465
dne 3466
spec 3413 17 3467
= 739 739
spec 3453 433 976
refl 739
law 3471
mp 3469 3470 3472
intro 3473
mp 3455 3468 3474
= 744 744
spec 3449 137 976
refl 744
law 3478
mp 3476 3477 3479
intro 3480
mp 3451 3475 3481
* 137 433
= 316 3483
imp 3484 89
all 3485
imp 3486 89
= 70 3483
imp 3488 89
all 3489
imp 3490 89
= 469 5
imp 3492 89
all 3493
imp 3494 89
imp 406 3495
imp 494 3496
= 436 17
imp 3498 89
all 3499
imp 3500 89
imp 429 3196
imp 3501 3502
all 3503
spec 700 17 976
spec 3504 5 3505
spec 3497 3443 3506
= 316 3407
imp 3508 89
all 3509
imp 3510 89
= 316 3402
imp 3512 89
all 3513
imp 3514 89
* 433 899
= 59 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 368
imp 3427 3521
= 70 3407
imp 3523 89
all 3524
imp 3525 89
all 3522
imp 3527 89
imp 3526 3528
= 70 3402
imp 3530 89
all 3531
imp 3532 89
imp 3529 89
imp 3534 89
imp 3533 3535
mp 3534 976 976
intro 3537
intro 3538
mp 3536 976 3539
intro 3540
dne 3541
mp 3527 976 976
intro 3543
intro 3544
mp 3529 3542 3545
intro 3546
dne 3547
spec 3522 17 3548
mp 3515 3549 976
mp 3511 3550 976
mp 398 3507 3551
= 59 2066
imp 3553 89
all 3554
imp 3555 89
spec 2897 137 2901
mp 1074 976 976
intro 3558
intro 3559
mp 1076 976 3560
intro 3561
dne 3562
mp 1071 976 976
intro 3564
intro 3565
mp 1073 3563 3566
intro 3567
dne 3568
spec 1070 1 3569
= 2092 3402
imp 3571 89
all 3572
imp 3573 89
spec 2843 725 2854
mp 2603 3575 976
= 1 467
refl 316
law 3578
subst 3577 316 5 976 3579
mp 3533 976 976
intro 3581
intro 3582
mp 3536 976 3583
intro 3584
dne 3585
subst 3427 5 316 3580 3586
mp 3574 3576 3587
mp 973 3570 3588
= 2092 3407
imp 3590 89
all 3591
imp 3592 89
spec 2843 433 2854
mp 2603 3594 976
mp 3526 976 976
intro 3596
intro 3597
mp 3529 3542 3598
intro 3599
dne 3600
subst 3520 5 316 3580 3601
mp 3593 3595 3602
mp 729 3589 3603
mp 507 3557 3604
subst 3556 316 5 976 3605
mp 3491 3552 3606
mp 3487 976 3607
intro 3608
gen 3609
mp 405 3482 3610
intro 3611
dne 3612
mp 3447 976 3613
intro 3614
gen 3615
mp 3422 3442 3616
intro 3617
dne 3618
mp 753 976 3619
intro 3620
= 1 749
= 1515 0
spec 49 17 976
subst 3623 0 5 2597 3624
refl 3333
law 3626
subst 3622 3333 0 3625 3627
subst 429 0 3333 3628 2513
mp 753 976 3629
intro 3630
mp 862 3621 3631
intro 3632
dne 3633
intro 3634
intro 3635
intro 3636
gen 3637
gen 3638
gen 3639
gen 3640
gen 3641
mp 761 3392 3642
intro 3643
spec 396 1 976
= 137 203
imp 3646 89
all 3647
spec 208 122 976
mp 2603 3649 976
= 158 17
* 158 203
= 3652 230
* 156 203
* 122 203
= 3654 3655
= 156 122
imp 3656 3657
* 433 122
* 3659 203
= 3660 231
= 3659 5
imp 3661 3662
all 3663
spec 239 158 976
spec 3664 17 3665
spec 3658 1 3666
* 156 1
= 3668 316
* 156 433
= 3670 1
* 594 5
* 1687 17
= 3673 1
* 1 433
= 436 3675
spec 66 137 976
spec 3676 17 3677
subst 3674 156 744 3678 976
* 5 3443
= 1 3673
* 3443 5
* 3483 17
= 3683 1
* 122 3440
* 137 739
= 3686 1
* 3439 137
* 744 1
* 17 469
= 3689 3690
spec 1907 122 1908
spec 3691 137 3692
* 158 137
= 3670 3675
spec 1561 5 1562
refl 3694
law 3697
subst 3695 158 3439 3696 3698
= 1 3670
* 137 70
= 3668 3701
spec 3346 5 3347
spec 3702 137 3703
subst 3700 3694 3685 3704 3698
subst 3687 3694 3688 3699 3705
subst 3687 3688 3680 3693 3706
* 122 467
* 137 926
= 3709 469
spec 3676 5 3677
refl 3708
law 3712
subst 3710 467 3440 3711 3713
* 3483 1
* 137 436
= 3715 3716
spec 3346 137 3347
spec 3717 5 3718
subst 3684 3708 3685 3714 3719
subst 3684 3685 3680 3707 3720
= 3673 1641
spec 3676 122 3677
refl 3672
law 3724
subst 3722 594 3443 3723 3725
subst 3674 3682 3680 3721 3726
subst 3681 3672 3680 3727 3725
subst 3671 3688 3680 3693 3699
subst 3671 3680 3672 3728 3729
subst 3671 3672 744 3679 3730
subst 3669 137 203 976 3731
mp 3653 3667 3732
mp 3651 976 3733
intro 3734
gen 3735
mp 3648 3650 3736
intro 3737
dne 3738
mp 426 3645 3739
intro 3740
mp 398 976 3741
intro 3742
gen 3743
mp 705 976 3744
intro 3745
dne 3746
intro 3747
intro 3748
gen 3749
gen 3750
gen 3751
mp 716 3644 3752
intro 3753
* 594 1
= 3755 156
imp 3756 89
all 3757
imp 3758 89
spec 3757 1 976
= 3672 1
* 122 70
* 137 158
= 3763 469
refl 3762
law 3765
subst 3764 70 5 976 3766
* 1 749
= 1 3763
= 3763 1
* 122 1641
* 137 3439
= 3772 1
* 1 536
* 5 594
= 3775 59
refl 3774
law 3777
subst 3776 536 749 1563 3778
* 1515 17
* 3440 1
* 5 469
= 3781 3782
spec 86 1 976
spec 85 122 3784
spec 3783 17 3785
* 316 17
* 467 122
= 3788 1515
spec 1561 1 1562
refl 3787
law 3791
subst 3789 316 1515 3790 3792
= 1 3788
spec 2094 17 3348
subst 3794 3787 3771 3795 3792
subst 3773 3787 3780 3793 3796
subst 3773 3780 3774 3786 3797
subst 3773 3774 3768 3779 3798
subst 3764 70 1641 3306 3766
subst 3770 3771 3768 3799 3800
subst 3769 3762 3768 3801 3766
* 749 1
= 3682 1
* 17 1515
= 3685 1
* 1641 122
* 3439 1
* 5 316
= 3808 3809
spec 85 17 3784
spec 3810 122 3811
* 70 122
= 3694 1560
refl 3813
law 3815
subst 3814 70 1641 3306 3816
= 1 3694
spec 2095 1 2096
spec 1906 122 3819
subst 3818 3813 3805 3820 3816
subst 3806 3813 3807 3817 3821
subst 3806 3807 3768 3812 3822
* 17 316
= 3708 316
refl 3824
law 3826
subst 3825 316 1515 3790 3827
* 3443 1
* 122 469
= 3829 3830
spec 2095 122 2096
spec 3831 1 3832
subst 3804 3824 3805 3828 3833
subst 3804 3805 3768 3823 3834
= 3672 64
refl 702
law 3837
subst 3836 536 749 1563 3838
subst 3761 3803 3768 3835 3839
subst 3761 3768 3762 3802 3840
subst 3761 3762 158 3767 3841
mp 703 3760 3842
intro 3843
mp 3759 976 3844
intro 3845
gen 3846
mp 428 976 3847
intro 3848
dne 3849
intro 3850
gen 3851
gen 3852
gen 3853
mp 710 3754 3854
intro 3855
imp 2644 89
= 436 122
imp 3858 89
all 3859
imp 3860 89
= 2093 17
spec 3859 59 976
* 433 69
= 3864 1
* 926 5
= 3866 1
= 3866 64
refl 2092
law 3869
subst 3868 467 122 976 3870
subst 3867 316 17 976 3871
= 1 3866
* 433 70
= 2837 3874
* 1721 1
* 725 59
= 3876 3877
all 3878
spec 86 137 976
spec 3879 5 3880
spec 3875 1 3881
subst 3873 2092 2093 3882 3870
subst 3865 2092 17 3872 3883
mp 3862 3863 3884
intro 3885
mp 3861 976 3886
intro 3887
gen 3888
mp 397 976 3889
intro 3890
dne 3891
mp 3857 976 3892
intro 3893
gen 3894
mp 397 976 3895
intro 3896
dne 3897
intro 3898
intro 3899
gen 3900
gen 3901
gen 3902
mp 701 3856 3903
intro 3904
imp 507 373
all 3906
imp 3907 89
imp 249 3908
imp 3909 89
imp 3910 89
imp 372 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3144 3916
= 25 137
imp 3918 89
all 3919
imp 3920 89
imp 3921 690
all 3922
spec 693 5 976
spec 3923 5 3924
spec 3917 1 3925
mp 3140 3926 3179
gen 3927
gen 3928
mp 696 3905 3929
intro 3930
= 25 272
imp 3932 89
all 3933
imp 3934 89
imp 3935 690
all 3936
all 3937
imp 693 3938
all 3939
= 25 0
imp 3941 89
all 3942
imp 3943 89
imp 3944 690
all 3945
all 3946
ind 693
imp 368 250
all 3949
imp 3950 89
imp 92 3951
imp 3952 89
imp 3953 89
imp 249 3954
imp 3955 89
spec 688 1 976
= 70 17
imp 3958 89
all 3959
imp 3960 89
imp 368 368
imp 249 3962
all 3963
imp 3964 89
imp 3961 3965
imp 3966 89
imp 3967 89
imp 429 3968
imp 3969 89
spec 244 5 976
mp 3944 3971 976
subst 335 5 0 3972 2596
spec 258 1 976
subst 3970 0 5 3973 3974
mp 3956 3957 3975
intro 3976
intro 3977
gen 3978
gen 3979
mp 3947 3948 3980
imp 309 2958
= 317 17
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 294 3987
imp 3988 89
imp 315 3989
imp 3990 89
imp 3982 3991
imp 3992 89
imp 3993 89
all 3994
spec 360 1 976
spec 359 5 3996
imp 677 89
all 3998
imp 3999 89
imp 524 89
all 4001
= 8 137
imp 4003 89
all 4004
imp 4005 89
= 25 433
imp 4007 89
all 4008
imp 4009 89
imp 4010 690
= 25 725
imp 4012 89
all 4013
imp 4014 89
imp 4015 690
all 4016
spec 4017 1 976
spec 4011 17 4018
= 7 567
imp 4020 89
all 4021
imp 4022 89
spec 363 1 976
spec 362 122 4024
= 123 567
imp 4026 89
all 4027
imp 4028 89
imp 3034 196
imp 657 4030
= 589 17
imp 4032 89
all 4033
imp 4034 89
= 589 5
imp 4036 89
all 4037
imp 4038 89
imp 118 4039
imp 4035 4040
all 4041
spec 135 203 976
spec 4042 17 4043
spec 4031 272 4044
mp 3990 976 976
intro 4046
intro 4047
mp 3992 976 4048
intro 4049
dne 4050
= 0 17
imp 4052 89
= 2 122
imp 4054 89
all 4055
imp 4056 89
spec 2718 17 2719
spec 112 17 976
mp 4057 4058 4059
subst 201 0 17 976 2724
mp 309 976 4061
intro 4062
mp 4053 4060 4063
mp 315 4051 4064
mp 294 976 976
intro 4066
intro 4067
mp 3988 4065 4068
intro 4069
dne 4070
mp 294 4045 4071
mp 4029 4072 976
mp 4023 4025 4073
mp 4006 4019 4074
imp 729 508
all 4076
imp 4077 89
imp 372 4078
imp 4079 89
imp 4080 89
imp 507 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
spec 4084 1 976
= 17 122
imp 2835 4088
+ 436 122
= 4090 137
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 593 4095
imp 4096 89
imp 1081 4097
imp 4098 89
imp 4089 4099
imp 4100 89
imp 729 249
imp 372 4102
all 4103
imp 4104 89
imp 507 4105
imp 4106 89
imp 4107 89
imp 368 4108
imp 4109 89
imp 4110 4083
imp 4101 4111
= 5 137
imp 2344 4113
= 179 725
imp 4115 89
all 4116
imp 4117 89
+ 1087 17
= 4119 433
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 1112 4126
imp 4127 89
imp 4114 4128
imp 4129 89
imp 973 249
imp 368 4131
all 4132
imp 4133 89
imp 729 4134
imp 4135 89
imp 4136 89
imp 249 4137
imp 4138 89
imp 973 4102
all 4140
imp 4141 89
imp 507 4142
imp 4143 89
imp 4144 89
imp 729 4145
imp 4146 89
imp 4139 4147
imp 4130 4148
all 4149
imp 2342 648
= 260 899
imp 4152 89
all 4153
imp 4154 89
= 179 899
imp 4156 89
all 4157
imp 4158 89
+ 2151 17
= 4160 122
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4155 4167
imp 4168 89
imp 4151 4169
imp 4170 89
imp 1068 249
imp 368 4172
all 4173
imp 4174 89
imp 973 4175
imp 4176 89
imp 4177 89
imp 249 4178
imp 4179 89
imp 1068 382
all 4181
imp 4182 89
imp 368 4183
imp 4184 89
imp 4185 89
imp 973 4186
imp 4187 89
imp 4180 4188
imp 4171 4189
all 4190
all 4191
spec 682 122 976
spec 4192 17 4193
spec 4150 5 4194
spec 4112 1 4195
mp 669 4196 976
mp 524 4197 976
mp 677 4087 4198
intro 4199
mp 4086 976 4200
intro 4201
gen 4202
mp 4002 4075 4203
intro 4204
dne 4205
mp 4000 976 4206
intro 4207
gen 4208
mp 3995 3997 4209
intro 4210
dne 4211
mp 690 976 4212
intro 4213
subst 3970 0 5 2597 3974
mp 3956 3957 4215
intro 4216
mp 690 976 4217
intro 4218
mp 862 4214 4219
intro 4220
dne 4221
intro 4222
gen 4223
gen 4224
intro 4225
gen 4226
mp 3940 3981 4227
mp 694 3931 4228
intro 4229
imp 507 4102
all 4231
imp 4232 89
imp 507 4233
imp 4234 89
imp 4235 89
imp 372 4236
imp 4237 89
imp 4238 4083
imp 729 373
all 4240
imp 4241 89
imp 249 4242
imp 4243 89
imp 4244 89
imp 507 4245
imp 4246 89
imp 368 4102
all 4248
imp 4249 89
imp 507 4250
imp 4251 89
imp 4252 89
imp 249 4253
imp 4254 89
imp 4247 4255
all 4256
spec 393 17 976
spec 4257 122 4258
spec 4239 1 4259
+ 137 436
= 445 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
+ 137 1721
+ 433 1087
= 4269 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4110 4238
imp 4277 4278
+ 433 925
+ 122 2151
= 4280 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 507 4131
all 4289
imp 4290 89
imp 729 4291
imp 4292 89
imp 4293 89
imp 372 4294
imp 4295 89
imp 4296 4139
imp 4288 4297
all 4298
+ 137 921
+ 122 1620
= 4300 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 372 4172
all 4309
imp 4310 89
imp 973 4311
imp 4312 89
imp 4313 89
imp 368 4314
imp 4315 89
imp 4316 4180
imp 4308 4317
all 4318
all 4319
spec 529 122 976
spec 4320 5 4321
spec 4299 17 4322
spec 4279 1 4323
imp 2835 310
+ 436 5
= 4326 137
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 603 4331
imp 4332 89
imp 1081 4333
imp 4334 89
imp 4325 4335
imp 4336 89
+ 17 1721
= 4338 4270
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4337 4345
imp 334 2859
= 345 433
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 344 4352
imp 4353 89
imp 340 4354
imp 4355 89
imp 4347 4356
imp 4357 89
+ 725 316
= 417 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4358 4366
all 4367
spec 645 17 976
spec 4368 122 4369
spec 4346 5 4370
mp 669 4371 976
mp 4268 4324 4372
mp 524 4373 976
mp 516 4260 4374
intro 4375
intro 4376
gen 4377
gen 4378
gen 4379
gen 4380
mp 683 4230 4381
intro 4382
imp 309 201
= 3014 137
imp 4385 89
imp 535 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 315 4391
imp 4392 89
imp 4384 4393
imp 4394 89
imp 4395 89
all 4396
= 295 433
imp 4398 89
imp 294 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 340 4404
imp 4405 89
imp 554 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
spec 562 17 976
spec 4411 5 4412
+ 433 469
= 468 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
spec 4419 1 976
+ 5 70
+ 122 3068
= 4423 4424
spec 637 0 976
= 417 1
+ 158 17
= 4428 1
* 122 0
+ 137 4430
= 1 4431
= 4431 1
+ 122 0
add0 122
law 4435
= 4431 138
refl 4424
law 4438
subst 4437 3068 0 3070 4439
subst 4433 4434 122 4436 4440
subst 4432 4424 122 4441 4439
= 5 122
imp 309 4443
= 179 122
imp 4445 89
all 4446
imp 4447 89
+ 316 17
= 4449 137
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 315 4456
imp 4457 89
imp 4444 4458
imp 4459 89
imp 647 334
= 157 433
imp 4462 89
imp 603 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 653 4468
imp 4469 89
imp 4461 4470
imp 4471 89
imp 647 2859
+ 469 5
= 4474 433
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 535 4479
imp 4480 89
imp 653 4481
imp 4482 89
imp 4473 4483
imp 4484 89
imp 4485 4385
imp 4472 4486
imp 2835 334
= 7 725
imp 4489 89
all 4490
imp 4491 89
= 3166 725
imp 4493 89
imp 4492 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 1081 4499
imp 4500 89
imp 4488 4501
imp 4502 89
= 1 433
imp 2835 4504
= 4326 725
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 603 4510
imp 4511 89
imp 1081 4512
imp 4513 89
imp 4505 4514
imp 4515 89
imp 4516 605
imp 4503 4517
all 4518
= 537 899
imp 4520 89
imp 535 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 315 4526
imp 4527 89
imp 531 4528
imp 4529 89
imp 309 2509
= 317 899
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 294 4536
imp 4537 89
imp 315 4538
imp 4539 89
imp 4531 4540
imp 4541 89
= 295 725
imp 4542 4543
imp 4530 4544
all 4545
all 4546
spec 633 122 976
spec 4547 17 4548
spec 4519 1 4549
spec 4487 5 4550
mp 4395 4551 976
mp 4460 4552 976
subst 4429 122 4424 4442 4553
+ 1641 5
= 1 4428
= 4428 42
refl 345
law 4558
subst 4557 70 1641 3306 4559
subst 4556 345 4555 4560 4559
+ 5 1641
= 25 42
spec 15 5 976
spec 4563 1641 4564
= 417 25
refl 4423
law 4567
subst 4566 70 1641 3306 4568
subst 4427 4562 4555 4565 4569
subst 4427 4555 345 4561 4570
subst 4427 345 4424 4554 4571
mp 4425 4426 4572
intro 4573
mp 639 4422 4574
intro 4575
mp 4421 976 4576
intro 4577
gen 4578
mp 4397 4413 4579
intro 4580
dne 4581
intro 4582
gen 4583
gen 4584
gen 4585
mp 646 4383 4586
intro 4587
imp 647 309
+ 594 1
= 4590 433
imp 4591 89
imp 603 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 653 4597
imp 4598 89
imp 4589 4599
imp 4600 89
imp 4485 541
imp 4601 4602
imp 653 4603
imp 4516 608
imp 4503 4605
imp 1081 4606
all 4607
imp 4543 89
imp 294 4609
imp 4610 89
imp 4542 4611
imp 4530 4612
imp 315 4613
all 4614
all 4615
spec 627 122 976
spec 4616 17 4617
spec 4608 5 4618
spec 4604 1 4619
mp 315 4620 4064
mp 548 4621 976
mp 328 4622 976
mp 296 976 976
intro 4624
intro 4625
mp 298 4623 4626
intro 4627
dne 4628
mp 296 976 4629
intro 4630
+ 536 5
= 4632 1
mp 311 976 976
intro 4634
intro 4635
mp 327 976 4636
intro 4637
dne 4638
mp 309 4639 976
spec 3 1 976
= 4632 13
= 536 1
spec 49 5 976
= 536 1641
refl 69
law 4646
subst 4645 17 0 976 4647
subst 4643 2998 0 4644 4648
refl 295
law 4650
subst 4642 69 0 4649 4651
subst 4633 2 1 4641 4652
subst 4633 1 122 4640 4653
mp 296 976 4654
intro 4655
mp 711 4631 4656
intro 4657
dne 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
gen 4664
mp 634 4588 4665
intro 4666
mp 545 976 976
intro 4668
intro 4669
mp 547 976 4670
intro 4671
dne 4672
mp 315 4673 976
= 4632 137
imp 4675 89
imp 657 4676
imp 4677 89
= 658 433
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 657 4683
imp 4684 89
imp 593 4680
imp 4686 89
+ 1687 1
= 4688 725
imp 4689 89
imp 4492 4690
imp 4691 89
= 122 1
imp 648 89
imp 4693 4694
= 179 433
imp 4696 89
all 4697
imp 4698 89
+ 594 5
= 4700 433
imp 4701 89
imp 4699 4702
imp 4703 89
= 589 725
imp 4705 89
all 4706
imp 4707 89
+ 1687 17
= 4709 725
imp 4710 89
imp 4708 4711
imp 4712 89
+ 434 1
= 4714 725
imp 4715 89
imp 4492 4716
imp 4717 89
= 137 5
imp 4719 611
imp 4720 89
imp 4718 4721
imp 4713 4722
= 568 899
imp 4724 89
all 4725
imp 4726 89
+ 886 122
= 4728 899
imp 4729 89
imp 4727 4730
imp 4731 89
= 7 899
imp 4733 89
all 4734
imp 4735 89
+ 1721 1
= 4737 899
imp 4738 89
imp 4736 4739
imp 4740 89
= 433 5
imp 4693 89
imp 4742 4743
imp 4744 89
imp 4741 4745
imp 4732 4746
all 4747
= 589 918
imp 4749 89
all 4750
imp 4751 89
+ 1208 17
= 4753 918
imp 4754 89
imp 4752 4755
imp 4756 89
= 7 918
imp 4758 89
all 4759
imp 4760 89
+ 925 1
= 4762 918
imp 4763 89
imp 4761 4764
imp 4765 89
= 725 5
imp 4767 611
imp 4768 89
imp 4766 4769
imp 4757 4770
all 4771
all 4772
= 589 935
imp 4774 89
all 4775
imp 4776 89
* 918 122
+ 4778 17
= 4779 935
imp 4780 89
imp 4777 4781
imp 4782 89
= 7 935
imp 4784 89
all 4785
imp 4786 89
+ 921 1
= 4788 935
imp 4789 89
imp 4787 4790
imp 4791 89
imp 4792 613
imp 4783 4793
all 4794
all 4795
all 4796
= 595 1019
imp 4798 89
imp 593 4799
imp 4800 89
= 604 1019
imp 4802 89
imp 603 4803
imp 4804 89
imp 4805 613
imp 4801 4806
all 4807
all 4808
all 4809
all 4810
spec 620 433 976
spec 4811 137 4812
spec 4797 122 4813
spec 4773 5 4814
spec 4748 1 4815
spec 4723 17 4816
mp 4704 4817 976
mp 4687 4818 976
mp 648 976 976
intro 4820
intro 4821
mp 4695 4819 4822
intro 4823
dne 4824
subst 4692 5 17 4825 976
intro 4826
mp 593 976 976
mp 4679 4828 976
intro 4829
mp 4687 4827 4830
mp 599 976 4831
intro 4832
gen 4833
mp 4681 976 4834
intro 4835
dne 4836
intro 4837
mp 4682 976 976
intro 4839
intro 4840
mp 4684 976 4841
intro 4842
dne 4843
mp 4682 4838 4844
intro 4845
mp 657 976 976
intro 4847
intro 4848
mp 4684 976 4849
intro 4850
dne 4851
mp 657 4846 4852
intro 4853
imp 647 4113
imp 653 4685
imp 4856 89
imp 4855 4857
mp 4856 976 976
intro 4859
intro 4860
mp 4858 976 4861
intro 4862
dne 4863
mp 653 4864 976
mp 4685 4854 4865
intro 4866
mp 538 976 976
intro 4868
intro 4869
mp 540 976 4870
intro 4871
dne 4872
mp 538 4867 4873
intro 4874
mp 535 976 976
intro 4876
intro 4877
mp 540 976 4878
intro 4879
dne 4880
mp 535 4875 4881
intro 4882
mp 541 4883 976
mp 4678 976 4884
intro 4885
gen 4886
mp 543 4674 4887
intro 4888
dne 4889
intro 4890
intro 4891
intro 4892
gen 4893
gen 4894
gen 4895
gen 4896
mp 628 4667 4897
intro 4898
= 433 203
imp 4900 89
all 4901
spec 265 137 976
= 260 272
imp 4904 89
all 4905
imp 4906 89
= 260 567
imp 4908 89
all 4909
imp 4910 89
= 568 5
imp 4912 89
all 4913
imp 4914 89
imp 4915 264
imp 4911 4916
spec 2777 178 2778
spec 4917 137 4918
imp 112 270
spec 185 0 976
spec 4920 17 4921
mp 4057 4922 4059
mp 4907 4919 4923
intro 4828
intro 4925
mp 598 976 4926
intro 4927
dne 4928
mp 593 4924 4929
mp 1081 4903 4930
= 137 17
imp 609 89
imp 4932 4933
imp 4934 89
= 568 6
imp 4936 89
all 4937
imp 4938 89
* 203 137
+ 4940 122
= 4941 725
imp 4942 89
imp 4939 4943
imp 4944 89
* 203 17
+ 4946 5
= 4947 725
imp 4948 89
imp 183 4949
imp 4950 89
= 123 433
imp 4952 89
all 4953
imp 4954 89
+ 725 1
= 4956 5
imp 4957 89
all 4958
imp 4959 89
= 8 725
imp 4961 89
all 4962
imp 4963 89
= 433 1
imp 4964 4965
imp 4960 4966
spec 224 137 976
spec 4967 17 4968
= 589 178
imp 4970 89
all 4971
imp 4972 89
* 6 122
+ 4974 17
= 4975 899
+ 58 137
= 4977 899
imp 4978 4006
imp 4976 4979
imp 4973 4980
= 568 272
imp 4982 89
all 4983
imp 4984 89
* 178 5
+ 4986 122
= 4987 918
* 178 1
+ 4989 433
= 4990 918
imp 4991 214
imp 4988 4992
imp 4985 4993
all 4994
+ 569 1
= 4996 567
imp 4997 89
all 4998
imp 4999 89
* 272 5
+ 5001 137
= 5002 935
+ 277 17
= 5004 935
imp 5005 214
imp 5003 5006
imp 5000 5007
all 5008
all 5009
= 575 1019
= 578 1019
imp 5012 214
imp 5011 5013
imp 573 5014
all 5015
all 5016
all 5017
= 575 958
= 578 958
imp 5020 214
imp 5019 5021
imp 573 5022
all 5023
all 5024
all 5025
all 5026
spec 587 725 976
spec 5027 1 5028
spec 5018 5 5029
spec 5010 122 5030
spec 4995 17 5031
spec 4981 137 5032
mp 183 5033 976
mp 4948 5034 976
mp 4942 5035 976
mp 3165 4969 5036
= 4996 178
imp 5038 89
all 5039
imp 5040 89
* 6 433
+ 5042 137
= 5043 899
+ 58 17
= 5045 899
imp 5046 4964
imp 5044 5047
imp 5041 5048
s 725
+ 5050 1
= 5051 272
imp 5052 89
all 5053
imp 5054 89
+ 4986 433
= 5056 918
+ 4989 122
= 5058 918
imp 5059 214
imp 5057 5060
imp 5055 5061
all 5062
s 899
+ 5064 1
= 5065 567
imp 5066 89
all 5067
imp 5068 89
+ 5001 725
= 5070 935
imp 5071 5006
imp 5069 5072
all 5073
all 5074
spec 5018 122 5029
spec 5075 5 5076
spec 5063 137 5077
spec 5049 17 5078
mp 4939 5079 976
mp 4942 5080 976
mp 4948 5081 976
mp 4955 5037 5082
mp 4932 976 5083
+ 4940 5
= 4941 5085
+ 1 137
= 5087 42
imp 5088 4932
+ 1 433
= 5090 13
imp 5091 4742
all 5092
spec 46 122 976
spec 5093 5 5094
spec 5089 4940 5095
= 5043 1
= 899 1
= 4975 5045
refl 137
law 5100
subst 4504 137 17 5083 5101
refl 4947
law 5103
subst 5099 17 137 5102 5104
= 1 4975
subst 5106 4947 725 976 5104
subst 5098 4947 5085 5105 5107
subst 5097 725 5085 5108 976
mp 5086 5096 5109
mp 609 5084 5110
intro 5111
intro 5112
mp 4948 976 976
intro 5114
intro 5115
mp 4950 976 5116
intro 5117
dne 5118
mp 4948 5113 5119
intro 5120
mp 183 976 976
intro 5122
intro 5123
mp 4950 976 5124
intro 5125
dne 5126
mp 183 5121 5127
intro 5128
+ 1515 17
= 5130 899
imp 5131 89
imp 4039 5132
imp 5133 89
subst 5134 433 203 976 976
mp 4951 5129 5135
intro 5136
mp 4942 976 976
intro 5138
intro 5139
mp 4944 976 5140
intro 5141
dne 5142
mp 4942 5137 5143
intro 5144
mp 4939 976 976
intro 5146
intro 5147
mp 4944 976 5148
intro 5149
dne 5150
mp 4939 5145 5151
intro 5152
= 4996 5
imp 5154 89
all 5155
imp 5156 89
+ 3675 137
= 5158 899
imp 5159 89
imp 5157 5160
imp 5161 89
subst 5162 433 203 976 976
mp 4945 5153 5163
mp 4935 976 5164
intro 5165
gen 5166
mp 4902 4931 5167
intro 5168
dne 5169
intro 5170
intro 5171
gen 5172
gen 5173
gen 5174
gen 5175
gen 5176
gen 5177
mp 621 4899 5178
intro 5179
* 569 17
+ 5181 137
s 5182
+ 5183 1
= 5184 5182
imp 5185 89
all 5186
imp 5187 89
spec 191 575 976
* 569 5
+ 5190 122
+ 5191 1
= 5192 5182
imp 5193 89
all 5194
imp 5195 89
= 5184 5191
imp 5197 89
all 5198
imp 5199 89
* 5050 122
+ 5201 433
s 5202
+ 5203 1
* 5050 17
+ 5205 137
= 5204 5206
imp 5207 89
all 5208
imp 5209 89
+ 5206 1
= 5211 5
imp 5212 89
all 5213
imp 5214 89
= 5204 5
imp 5216 89
all 5217
imp 5218 89
imp 5215 5219
imp 5210 5220
* 5064 137
+ 5222 725
s 5223
+ 5224 1
= 5225 17
imp 5226 89
all 5227
imp 5228 89
= 5225 5
imp 5230 89
all 5231
imp 5232 89
imp 118 5233
imp 5229 5234
all 5235
s 575
spec 135 5237 976
spec 5236 578 5238
spec 5221 575 5239
+ 5181 569
+ 5241 1
= 5242 5191
imp 5243 89
all 5244
imp 5245 89
= 5184 5241
imp 5247 89
all 5248
imp 5249 89
+ 5201 5050
= 5204 5251
imp 5252 89
all 5253
imp 5254 89
+ 5251 1
= 5256 5
imp 5257 89
all 5258
imp 5259 89
imp 5260 5219
imp 5255 5261
+ 574 567
spec 5236 5263 5238
spec 5262 578 5264
+ 5181 567
+ 5266 1
= 5267 5241
imp 5268 89
all 5269
imp 5270 89
= 5184 5266
imp 5272 89
all 5273
imp 5274 89
+ 5201 569
= 5204 5276
imp 5277 89
all 5278
imp 5279 89
+ 5276 1
= 5281 5
imp 5282 89
all 5283
imp 5284 89
imp 5285 5219
imp 5280 5286
+ 574 272
spec 5236 5288 5238
spec 5287 5263 5289
= 5237 5288
= 5183 1
imp 5292 5219
spec 120 5237 976
spec 5293 5288 5294
= 1 5266
addS 574 122
law 5297
refl 5288
law 5299
subst 5296 5288 5237 5298 5300
mp 5291 5295 5301
mp 5275 5290 5302
+ 5181 1
= 5304 5181
imp 5305 89
all 5306
imp 5307 89
+ 5201 1
= 5309 5201
imp 5310 89
all 5311
imp 5312 89
+ 5201 5
= 5281 5314
imp 5315 89
all 5316
imp 5317 89
imp 5157 5318
imp 5313 5319
+ 5222 1
= 5321 5222
imp 5322 89
all 5323
imp 5324 89
+ 5222 17
+ 5326 1
+ 5222 5
= 5327 5328
imp 5329 89
all 5330
imp 5331 89
imp 118 5332
imp 5325 5333
all 5334
s 918
* 5336 433
+ 5337 1
= 5338 122
imp 5339 89
all 5340
imp 5341 89
+ 5337 17
+ 5343 1
= 5344 145
imp 5345 89
all 5346
imp 5347 89
imp 118 5348
imp 5342 5349
all 5350
all 5351
spec 154 574 976
spec 5352 574 5353
spec 5335 272 5354
spec 5320 567 5355
spec 107 574 976
mp 5308 5356 5357
mp 573 5358 976
mp 5271 5303 5359
mp 5250 5265 5360
+ 5190 1
= 5362 5191
imp 5363 89
all 5364
imp 5365 89
= 5242 5190
imp 5367 89
all 5368
imp 5369 89
= 5256 5205
imp 5371 89
all 5372
imp 5373 89
+ 5205 1
= 5375 5
imp 5376 89
all 5377
imp 5378 89
imp 5379 5260
imp 5374 5380
+ 5222 5064
+ 5382 1
= 5383 17
imp 5384 89
all 5385
imp 5386 89
= 5383 5
imp 5388 89
all 5389
imp 5390 89
imp 118 5391
imp 5387 5392
all 5393
spec 135 5263 976
spec 5394 577 5395
spec 5381 578 5396
* 569 178
+ 5398 1
= 5399 5190
imp 5400 89
all 5401
imp 5402 89
= 5242 5398
imp 5404 89
all 5405
imp 5406 89
* 5050 272
= 5256 5408
imp 5409 89
all 5410
imp 5411 89
+ 5408 1
= 5413 5
imp 5414 89
all 5415
imp 5416 89
imp 5417 5260
imp 5412 5418
* 567 6
spec 5394 5420 5395
spec 5419 577 5421
= 5263 5420
= 5241 1
imp 5424 5260
spec 120 5263 976
spec 5425 5420 5426
= 1 5398
mulS 567 5
law 5429
refl 5420
law 5431
subst 5428 5420 5263 5430 5432
mp 5423 5427 5433
mp 5407 5422 5434
= 4996 569
imp 5436 89
all 5437
imp 5438 89
= 5051 5050
imp 5440 89
all 5441
imp 5442 89
* 5050 5
= 5413 5444
imp 5445 89
all 5446
imp 5447 89
imp 4039 5448
imp 5443 5449
= 5065 5064
imp 5451 89
all 5452
imp 5453 89
* 5064 17
+ 5455 1
* 5064 5
= 5456 5457
imp 5458 89
all 5459
imp 5460 89
imp 118 5461
imp 5454 5462
all 5463
+ 5336 1
= 5465 122
imp 5466 89
all 5467
imp 5468 89
* 5336 17
+ 5470 1
= 5471 158
imp 5472 89
all 5473
imp 5474 89
imp 118 5475
imp 5469 5476
all 5477
all 5478
spec 167 567 976
spec 5479 567 5480
spec 5464 6 5481
spec 5450 1 5482
spec 107 567 976
mp 5439 5483 5484
mp 196 5485 976
mp 5403 5435 5486
mp 5370 5397 5487
= 578 578
spec 5364 17 976
refl 578
law 5491
mp 5489 5490 5492
intro 5493
mp 5366 5488 5494
mp 5246 5361 5495
mp 5200 5240 5496
= 578 575
= 5191 1
imp 5499 5215
spec 120 578 976
spec 5500 575 5501
= 1 5182
refl 575
law 5504
subst 5503 575 433 976 5505
subst 5499 433 575 5506 976
mp 5498 5502 5507
mp 5196 5497 5508
mp 5188 5189 5509
intro 5510
imp 214 89
spec 565 1 976
spec 564 5 5513
mp 5512 5514 976
mp 196 5511 5515
intro 5516
dne 5517
intro 5518
intro 5519
intro 5520
gen 5521
gen 5522
gen 5523
gen 5524
gen 5525
gen 5526
mp 588 5180 5527
intro 5528
imp 2958 89
spec 220 1 976
spec 219 5 5531
imp 131 89
imp 5533 2939
spec 216 5 976
spec 5534 1 5535
mp 210 5536 976
mp 214 5532 5537
spec 3127 1 3128
subst 2958 1 5 976 2970
mp 114 5539 5540
mp 118 976 5541
intro 5542
mp 5530 5538 5543
intro 5544
gen 5545
gen 5546
mp 566 5529 5547
intro 5548
= 295 137
imp 5550 89
imp 294 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 264 5559
spec 307 5 976
spec 5560 1 5561
mp 264 5562 2736
imp 4397 89
imp 647 201
imp 608 89
all 5566
imp 5567 89
imp 653 5568
imp 5569 89
imp 5565 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
spec 5573 5 976
imp 541 4601
imp 608 4503
all 5578
imp 4611 4530
all 5580
all 5581
spec 552 122 976
spec 5582 17 5583
spec 5579 5 5584
spec 5577 1 5585
mp 299 5586 976
mp 548 5576 5587
intro 5588
mp 5575 976 5589
intro 5590
gen 5591
mp 301 976 5592
intro 5593
dne 5594
mp 5564 976 5595
intro 5596
gen 5597
mp 304 5563 5598
intro 5599
dne 5600
mp 561 976 5601
intro 5602
= 0 0
imp 201 5604
* 5 0
+ 5606 1
= 5607 17
imp 5608 89
imp 344 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 264 5614
imp 5615 89
imp 5605 5616
imp 5617 89
spec 559 0 976
intro 2724
mp 5605 976 5620
spec 2700 1 2701
mp 264 5622 976
mp 2698 5623 2979
intro 5624
dne 5625
intro 5626
mp 5615 5621 5627
intro 5628
mp 5618 5619 5629
intro 5630
mp 561 976 5631
intro 5632
mp 202 5603 5633
intro 5634
dne 5635
gen 5636
gen 5637
mp 563 5549 5638
intro 5639
spec 2700 17 2701
= 260 178
imp 5642 89
all 5643
imp 5644 89
imp 196 264
imp 5645 5646
spec 2777 203 2778
spec 5647 17 5648
spec 4920 1 4921
mp 112 5650 2731
mp 270 5649 5651
mp 298 976 4068
intro 5653
dne 5654
mp 294 5652 5655
mp 315 5641 5656
mp 4052 5657 2615
intro 5658
dne 5659
intro 5660
mp 531 976 5661
spec 542 1 976
mp 299 5663 976
intro 5664
intro 5665
mp 545 5662 5666
intro 5667
intro 5668
gen 5669
gen 5670
gen 5671
gen 5672
mp 553 5640 5673
intro 5674
+ 122 69
+ 0 70
= 5676 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
spec 431 1 976
spec 430 5 5685
+ 137 69
= 5687 5677
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
+ 137 70
= 5676 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
+ 137 158
+ 433 316
= 5703 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
+ 433 158
+ 17 316
= 5712 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
= 5703 5713
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5720 5727
imp 5711 5728
+ 433 467
= 5730 479
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
= 5730 470
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 477 5744
imp 5737 5745
all 5746
spec 465 1 976
spec 464 5 5748
spec 5747 17 5749
spec 5729 0 5750
+ 122 70
= 5687 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
= 417 5704
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5720 5766
spec 489 1 976
spec 488 17 5768
spec 5767 5 5769
+ 433 1721
+ 17 1087
= 5771 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 5720
imp 3192 5780
= 316 725
imp 5782 89
all 5783
imp 5784 89
+ 122 925
+ 17 2151
= 5786 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 477
imp 5785 5795
all 5796
spec 499 1 976
spec 498 122 5798
spec 5797 17 5799
spec 5781 5 5800
mp 513 976 976
intro 5802
intro 5803
mp 515 976 5804
intro 5805
dne 5806
mp 512 5807 2494
intro 5808
dne 5809
mp 372 5801 5810
mp 444 5811 976
mp 5759 5770 5812
mp 5702 5751 5813
spec 502 1 976
spec 501 17 5815
mp 515 976 2502
intro 5817
dne 5818
mp 368 5816 5819
mp 5694 5814 5820
mp 5684 5686 5821
mp 249 976 5822
mp 372 976 5810
imp 729 368
imp 507 5825
all 5826
imp 5827 89
imp 3192 5828
imp 5829 89
imp 5830 89
imp 1029 5831
mp 5830 976 976
intro 5833
intro 5834
mp 5832 976 5835
intro 5836
dne 5837
mp 5827 976 976
intro 5839
intro 5840
mp 5829 5838 5841
intro 5842
dne 5843
spec 5826 1 5844
+ 433 69
= 5846 5677
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
spec 430 122 5685
= 5846 5695
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
+ 725 158
= 5862 5704
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
= 5862 5713
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5720 5876
imp 5869 5877
+ 899 467
= 5879 479
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
= 5879 470
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 477 5893
imp 5886 5894
all 5895
spec 464 122 5748
spec 5896 17 5897
spec 5878 0 5898
+ 433 70
= 5687 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
spec 5767 122 5769
= 70 725
imp 5909 89
all 5910
imp 5911 89
= 4280 5787
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 5720
imp 5912 5920
= 316 899
imp 5922 89
all 5923
imp 5924 89
+ 122 921
+ 17 1620
= 5926 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 477
imp 5925 5935
all 5936
spec 498 137 5798
spec 5937 17 5938
spec 5921 122 5939
mp 507 5940 976
+ 137 1087
= 5771 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
+ 725 925
= 5950 5787
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
+ 17 925
+ 725 2151
= 5958 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5957 5966
+ 17 921
= 5968 4301
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5934 5975
all 5976
spec 489 137 976
spec 5977 122 5978
spec 5967 17 5979
mp 5949 5980 976
mp 4277 5941 5981
mp 5907 5908 5982
mp 5861 5899 5983
mp 368 5816 976
mp 5694 5984 5985
mp 5853 5854 5986
mp 372 5845 5987
mp 507 5988 976
intro 5989
intro 5990
gen 5991
mp 518 5824 5992
intro 5993
mp 521 5823 5994
intro 5995
intro 5996
intro 5997
gen 5998
gen 5999
gen 6000
gen 6001
mp 530 5675 6002
intro 6003
+ 0 469
= 468 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
+ 17 4430
= 6013 418
imp 6014 89
all 6015
imp 6016 89
spec 6010 0 976
+ 5 3068
= 6019 5677
spec 6015 1 976
= 6013 1
+ 0 158
= 1 6023
= 6023 1
+ 0 1641
spec 3 1641 976
= 6023 2
refl 5677
law 6029
subst 6028 70 1641 3306 6030
subst 6025 6026 1641 6027 6031
subst 6024 5677 1641 6032 6030
subst 3061 1641 5677 6033 3306
subst 610 70 5677 6034 3077
+ 5 0
add0 5
law 6037
= 6013 25
refl 6019
law 6040
subst 6039 3068 0 3070 6041
subst 6022 6036 5 6038 6042
subst 6022 5 5677 6035 6043
mp 6020 6021 6044
intro 6045
mp 6017 6018 6046
intro 6047
mp 6012 976 6048
intro 6049
gen 6050
mp 428 976 6051
intro 6052
dne 6053
intro 6054
gen 6055
gen 6056
mp 503 6004 6057
intro 6058
+ 122 1087
= 4269 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
+ 137 2151
= 4280 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
+ 725 921
+ 433 1620
= 6076 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
* 899 536
+ 433 6085
= 6086 6068
imp 6087 89
all 6088
imp 6089 89
spec 6082 69 976
* 725 69
+ 137 6092
* 725 70
+ 122 6094
= 6093 6095
spec 6088 70 976
= 6086 1
* 922 5
+ 137 6099
* 1672 17
+ 433 6101
= 6102 1
+ 433 922
= 6104 1
= 4269 1
+ 122 2845
* 1672 5
+ 137 6108
= 6109 1
* 1 2074
+ 6111 122
* 899 158
+ 137 6113
= 1 6114
= 6114 1
+ 122 6111
= 138 5087
spec 15 122 976
spec 6118 6111 6119
= 6114 138
= 6113 1
* 725 1641
* 899 3439
= 6124 1
* 1 922
* 5 1672
= 6127 59
refl 6126
law 6129
subst 6128 922 2074 2154 6130
* 2103 17
* 1601 1
* 5 2151
= 6133 6134
spec 85 725 3784
spec 6135 17 6136
* 1087 17
* 925 122
= 6139 1515
spec 2152 1 2153
refl 6138
law 6142
subst 6140 1087 2103 6141 6143
= 1 6139
spec 2177 1 2178
spec 2116 17 6146
subst 6145 6138 6123 6147 6143
subst 6125 6138 6132 6144 6148
subst 6125 6132 6126 6137 6149
subst 6125 6126 6111 6131 6150
= 6113 2151
refl 6094
law 6153
subst 6152 70 1641 3306 6154
subst 6122 6123 6111 6151 6155
refl 6095
law 6157
subst 6121 6094 6111 6156 6158
subst 6116 6117 6112 6120 6159
subst 6115 6095 6112 6160 6158
= 6109 138
= 6108 1
* 2074 1
* 2077 5
= 6165 1
* 17 2103
* 122 1601
= 6168 1
* 1641 725
spec 3810 725 3811
* 70 725
* 158 899
= 6173 2101
refl 6172
law 6175
subst 6174 70 1641 3306 6176
= 1 6173
spec 1906 725 3819
subst 6178 6172 6167 6179 6176
subst 6169 6172 6170 6177 6180
subst 6169 6170 6111 6171 6181
* 17 1087
* 122 925
= 6184 316
refl 6183
law 6186
subst 6185 1087 2103 6141 6187
spec 2161 1 2162
subst 6166 6183 6167 6188 6189
subst 6166 6167 6111 6182 6190
= 6108 64
refl 2845
law 6193
subst 6192 922 2074 2154 6194
subst 6163 6164 6111 6191 6195
refl 6107
law 6197
subst 6162 2845 6111 6196 6198
subst 6110 6117 6112 6120 6199
subst 6110 6112 6095 6161 6200
+ 137 64
= 4269 6202
= 1 1672
refl 922
law 6205
subst 6204 922 433 976 6206
refl 437
law 6208
subst 6203 433 922 6207 6209
subst 6106 6107 6095 6201 6210
subst 6105 437 6095 6211 976
+ 433 1641
= 6102 6213
refl 6100
law 6215
subst 6214 922 433 976 6216
subst 6103 435 6095 6212 6217
* 5 2074
+ 6219 137
= 1 6102
+ 137 6219
= 3037 5090
spec 15 137 976
spec 6223 6219 6224
= 6102 3037
= 6101 1
* 2074 5
* 2077 17
= 6229 1
* 5 725
* 17 6231
* 17 899
* 122 6233
= 6234 1
* 3333 725
= 3803 3824
spec 1907 17 1908
spec 6237 725 6238
* 69 725
* 536 899
= 6241 2101
spec 3304 5 3305
refl 6240
law 6244
subst 6242 69 3333 6243 6245
= 1 6241
= 702 3762
spec 2095 5 2096
spec 6248 725 6249
subst 6247 6240 6232 6250 6245
subst 6235 6240 6236 6246 6251
subst 6235 6236 6219 6239 6252
* 17 1721
* 899 17
* 122 6255
= 6256 316
spec 2152 5 2153
refl 6254
law 6259
subst 6257 1721 6231 6258 6260
spec 2161 5 2162
subst 6230 6254 6232 6261 6262
subst 6230 6232 6219 6253 6263
= 6101 1641
refl 6099
law 6266
subst 6265 922 2074 2154 6267
subst 6227 6228 6219 6264 6268
subst 6226 6099 6219 6269 6216
subst 6103 6222 6220 6225 6270
subst 6221 6100 6220 6271 6216
= 6086 3037
= 6085 1
* 725 3333
* 899 749
= 6276 1
* 5 922
* 17 1672
= 6279 70
refl 6278
law 6281
subst 6280 922 2074 2154 6282
* 6231 17
* 6233 1
* 17 2151
= 6285 6286
spec 1907 725 1908
spec 6287 17 6288
* 1721 17
* 6255 122
= 6291 1515
refl 6290
law 6293
subst 6292 1721 6231 6258 6294
= 1 6291
* 6255 1
* 899 70
= 6297 6298
spec 2177 5 2178
spec 6299 17 6300
subst 6296 6290 6275 6301 6294
subst 6277 6290 6284 6295 6302
subst 6277 6284 6278 6289 6303
subst 6277 6278 6219 6283 6304
= 6085 2151
refl 6092
law 6307
subst 6306 69 3333 6243 6308
subst 6274 6275 6219 6305 6309
refl 6093
law 6311
subst 6273 6092 6219 6310 6312
subst 6098 6222 6220 6225 6313
subst 6098 6220 6100 6272 6314
subst 6098 6100 6095 6218 6315
mp 6096 6097 6316
intro 6317
mp 6090 6091 6318
intro 6319
mp 6084 976 6320
intro 6321
gen 6322
mp 440 976 6323
intro 6324
dne 6325
mp 6075 976 6326
intro 6327
gen 6328
mp 443 976 6329
intro 6330
dne 6331
mp 6067 976 6332
intro 6333
gen 6334
mp 493 976 6335
intro 6336
dne 6337
intro 6338
intro 6339
gen 6340
gen 6341
gen 6342
gen 6343
mp 500 6059 6344
intro 6345
spec 4275 1 976
= 470 468
spec 4263 5 976
+ 137 926
= 1 6350
refl 468
law 6352
subst 6351 468 470 976 6353
mp 6348 6349 6354
intro 6355
mp 4265 6347 6356
intro 6357
mp 4277 976 6358
intro 6359
gen 6360
mp 473 976 6361
intro 6362
dne 6363
mp 4268 976 6364
intro 6365
gen 6366
mp 476 976 6367
intro 6368
dne 6369
intro 6370
gen 6371
gen 6372
gen 6373
mp 490 6346 6374
intro 6375
= 5771 6060
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
= 5950 6068
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
+ 899 921
= 6391 6077
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
+ 918 1921
+ 725 1494
= 6399 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
* 918 143
+ 899 6408
= 6409 6077
imp 6410 89
all 6411
imp 6412 89
spec 6405 145 976
* 899 145
+ 725 6415
* 899 25
+ 137 6417
= 6416 6418
spec 6411 25 976
= 6409 1
+ 725 1672
+ 6422 925
+ 899 1694
+ 6424 1204
= 6425 1
+ 433 6255
+ 6427 925
+ 725 4778
+ 6429 1204
= 6430 1
+ 4280 6255
+ 725 1204
+ 6433 4778
= 6434 1
+ 6068 6255
+ 433 921
+ 6437 4778
= 6438 1
+ 6233 137
+ 2101 6440
* 918 145
+ 433 6442
= 1 6443
= 6443 1
+ 2101 6233
+ 137 6446
* 122 918
+ 1602 6448
+ 433 6449
= 6450 1
+ 137 6233
+ 2101 6452
+ 433 6448
+ 1602 6454
+ 1602 1
= 6455 6456
spec 6223 6233 6224
refl 6453
law 6459
subst 6457 6452 6440 6458 6460
+ 433 6456
+ 1602 3037
= 6462 6463
+ 725 8
+ 5 4956
= 6465 6466
all 6467
spec 34 137 976
spec 6468 2101 6469
spec 6464 6233 6470
subst 6451 6453 6441 6461 6471
= 6443 3037
= 6442 1
* 899 42
+ 5 122
* 918 6476
= 6477 1
+ 2151 6255
+ 921 4778
= 6480 1
+ 2101 6255
+ 1602 4778
= 6483 6456
spec 1622 17 1623
refl 6482
law 6486
subst 6484 6255 6233 6485 6487
+ 1 4778
= 6480 6489
spec 1622 1 1623
refl 6479
law 6492
subst 6490 2151 2101 6491 6493
subst 6481 6482 6446 6488 6494
* 918 8
+ 921 1620
= 6496 6497
* 935 8
+ 1921 1494
= 6499 6500
all 6501
spec 74 899 976
spec 6502 1 6503
spec 6498 17 6504
subst 6478 6479 6446 6495 6505
= 6442 1620
+ 1 122
= 123 6508
spec 15 17 976
spec 6509 1 6510
refl 6417
law 6512
subst 6507 25 42 6511 6513
subst 6474 6475 6446 6506 6514
refl 6418
law 6516
subst 6473 6417 6446 6515 6517
subst 6445 6447 6441 6472 6518
subst 6444 6418 6441 6519 6517
+ 2101 137
+ 6521 6233
+ 1602 433
+ 6523 6448
= 6524 1
+ 6523 1
= 6526 6463
+ 1467 5
+ 6528 1
+ 1467 8
= 6529 6530
all 6531
spec 23 2101 976
spec 6532 137 6533
spec 6527 6233 6534
subst 6525 6453 6441 6461 6535
+ 6521 6255
+ 6523 4778
= 6538 6526
refl 6537
law 6540
subst 6539 6255 6233 6485 6541
= 6438 6489
= 6437 1
+ 137 2101
spec 6223 2101 6224
= 6437 3037
refl 6068
law 6548
subst 6547 2151 2101 6491 6549
subst 6544 6545 6521 6546 6550
refl 6436
law 6552
subst 6543 6068 6521 6551 6553
subst 6439 6537 6522 6542 6554
subst 6439 6522 6441 6536 6555
subst 6439 6441 6418 6520 6556
= 6434 6489
refl 6432
law 6559
subst 6558 4280 6068 976 6560
subst 6435 6436 6418 6557 6561
+ 6233 433
+ 1601 6563
= 1 6434
+ 1601 433
+ 6566 6233
+ 1466 725
+ 6568 6448
= 6569 1
+ 433 6233
+ 1601 6571
+ 725 6448
+ 1466 6573
= 6574 1612
+ 1 725
= 4956 6576
spec 15 433 976
spec 6577 6233 6578
refl 6572
law 6580
subst 6575 6571 6563 6579 6581
+ 6568 1
+ 1466 4956
= 6583 6584
+ 1480 5
+ 6586 1
+ 1480 8
= 6587 6588
all 6589
spec 23 1601 976
spec 6590 433 6591
spec 6585 6233 6592
subst 6570 6572 6564 6582 6593
+ 6566 6255
+ 6568 4778
= 6596 6583
refl 6595
law 6598
subst 6597 6255 6233 6485 6599
= 6433 1
+ 433 1601
spec 6577 1601 6578
= 6433 4956
refl 4280
law 6605
subst 6604 925 1601 1624 6606
subst 6601 6602 6566 6603 6607
subst 6558 4280 6566 6608 6560
subst 6435 6595 6567 6600 6609
subst 6435 6567 6564 6594 6610
subst 6565 6432 6564 6611 6560
+ 6563 1601
+ 6448 725
+ 6614 1466
= 6615 1
+ 6233 6566
+ 6448 1612
+ 6448 1
+ 1466 6619
= 6618 6620
* 137 935
+ 6622 8
+ 6622 1
+ 5 6624
= 6623 6625
all 6626
spec 34 6233 976
spec 6627 1601 6628
spec 6621 433 6629
+ 6233 6602
+ 725 1466
+ 6448 6632
= 6633 6619
refl 6631
law 6635
subst 6634 6602 6566 6603 6636
+ 6614 1
+ 6448 4956
= 6638 6639
+ 6622 5
+ 6641 1
= 6642 6623
all 6643
spec 23 6233 976
spec 6644 433 6645
spec 6640 1601 6646
subst 6616 6631 6617 6637 6647
subst 6616 6617 6564 6630 6648
+ 6563 925
+ 6614 1204
= 6651 6638
refl 6650
law 6653
subst 6652 925 1601 1624 6654
= 6430 1664
= 6429 1
= 6429 4956
refl 6427
law 6659
subst 6658 6255 6233 6485 6660
subst 6657 6571 6563 6579 6661
refl 6428
law 6663
subst 6656 6427 6563 6662 6664
subst 6431 6650 6613 6655 6665
subst 6431 6613 6564 6649 6666
subst 6431 6564 6432 6612 6667
subst 6431 6432 6418 6562 6668
= 6425 1664
refl 6423
law 6671
subst 6670 6422 6427 976 6672
subst 6426 6428 6418 6669 6673
+ 2077 725
+ 1601 6675
= 1 6425
+ 6675 1601
* 137 918
+ 6679 899
+ 6680 1466
= 6681 1
+ 1601 725
+ 2077 6683
+ 6679 1612
+ 6679 1
+ 1466 6686
= 6685 6687
* 433 935
+ 6689 8
+ 6689 1
+ 5 6691
= 6690 6692
all 6693
spec 34 2077 976
spec 6694 1601 6695
spec 6688 725 6696
+ 725 1601
+ 2077 6698
+ 899 1466
+ 6679 6700
= 6701 6686
spec 2313 1601 2314
refl 6699
law 6704
subst 6702 6698 6683 6703 6705
+ 6680 1
+ 6679 2311
= 6707 6708
+ 6689 5
+ 6710 1
= 6711 6690
all 6712
spec 23 2077 976
spec 6713 725 6714
spec 6709 1601 6715
subst 6682 6699 6684 6706 6716
subst 6682 6684 6676 6697 6717
+ 6675 925
+ 6680 1204
= 6720 6707
refl 6719
law 6722
subst 6721 925 1601 1624 6723
= 6424 1
+ 725 2077
spec 2313 2077 2314
= 6424 2311
spec 1622 122 1623
refl 6422
law 6730
subst 6728 1672 2077 6729 6731
subst 6725 6726 6675 6727 6732
subst 6670 6422 6675 6733 6672
subst 6426 6719 6678 6724 6734
subst 6426 6678 6676 6718 6735
subst 6677 6423 6676 6736 6672
+ 1601 2077
+ 725 6738
+ 1466 6679
+ 899 6740
= 6741 1
+ 1601 6726
+ 899 6679
+ 1466 6744
= 6745 1612
refl 6743
law 6747
subst 6746 6726 6675 6727 6748
+ 899 1612
+ 1466 2311
= 6750 6751
+ 918 8
+ 918 1
+ 5 6754
= 6753 6755
all 6756
spec 34 725 976
spec 6757 1601 6758
spec 6752 2077 6759
subst 6742 6743 6676 6749 6760
= 6409 2311
= 6408 1
* 899 6476
+ 17 137
* 918 6765
= 6766 1
+ 925 1672
+ 1204 1694
= 6769 1
+ 1601 1672
+ 1466 1694
= 6772 1612
refl 6771
law 6774
subst 6773 1672 2077 6729 6775
+ 1 1694
= 6769 6777
refl 6768
law 6779
subst 6778 925 1601 1624 6780
subst 6770 6771 6738 6776 6781
* 918 25
+ 1204 1620
= 6783 6784
spec 6502 5 6503
spec 6785 122 6786
subst 6767 6768 6738 6782 6787
= 6408 1620
spec 6118 5 6119
refl 6415
law 6791
subst 6789 145 6476 6790 6792
subst 6763 6764 6738 6788 6793
refl 6416
law 6795
subst 6762 6415 6738 6794 6796
subst 6421 6739 6676 6761 6797
subst 6421 6676 6423 6737 6798
subst 6421 6423 6418 6674 6799
mp 6419 6420 6800
intro 6801
mp 6413 6414 6802
intro 6803
mp 6407 976 6804
intro 6805
gen 6806
mp 6071 976 6807
intro 6808
dne 6809
mp 6398 976 6810
intro 6811
gen 6812
mp 6074 976 6813
intro 6814
dne 6815
mp 6390 976 6816
intro 6817
gen 6818
mp 440 976 6819
intro 6820
dne 6821
mp 6383 976 6822
intro 6823
gen 6824
mp 443 976 6825
intro 6826
dne 6827
intro 6828
intro 6829
gen 6830
gen 6831
gen 6832
gen 6833
mp 466 6376 6834
intro 6835
+ 122 156
= 469 6837
imp 6838 89
all 6839
imp 6840 89
= 469 156
imp 6842 89
all 6843
imp 6844 89
+ 137 5
= 436 6846
imp 6847 89
all 6848
imp 6849 89
= 436 137
imp 6851 89
all 6852
imp 6853 89
imp 6850 6854
imp 3196 6855
= 1087 5
imp 6857 89
all 6858
imp 6859 89
= 1087 18
imp 6861 89
all 6862
imp 6863 89
= 1087 17
imp 6865 89
all 6866
imp 6867 89
imp 6864 6868
imp 6860 6869
all 6870
spec 415 122 976
spec 6871 17 6872
spec 6856 158 6873
= 158 158
spec 6843 5 976
refl 158
law 6877
mp 6875 6876 6878
intro 6879
mp 6845 6874 6880
= 316 417
spec 6839 1 976
= 467 1
= 1 6837
refl 417
law 6886
subst 6885 417 418 976 6887
+ 0 467
= 1 6889
= 6889 1
+ 0 1515
spec 3 1515 976
= 6889 2
refl 418
law 6895
subst 6894 316 1515 3790 6896
subst 6891 6892 1515 6893 6897
subst 6890 418 1515 6898 6896
subst 6884 1515 418 6899 3790
subst 6884 418 417 6888 6900
mp 6882 6883 6901
intro 6902
mp 6841 6881 6903
mp 494 976 6904
intro 6905
gen 6906
mp 421 976 6907
intro 6908
dne 6909
mp 398 976 6910
intro 6911
gen 6912
mp 424 976 6913
intro 6914
dne 6915
intro 6916
gen 6917
gen 6918
mp 432 6836 6919
intro 6920
+ 5 17
= 316 6922
imp 6923 89
all 6924
imp 6925 89
= 469 18
imp 6927 89
all 6928
imp 6929 89
imp 6930 3495
imp 3857 6931
= 436 18
imp 6933 89
all 6934
imp 6935 89
imp 6936 3196
imp 3501 6937
all 6938
spec 410 17 976
spec 6939 1 6940
spec 6932 5 6941
mp 406 6942 976
spec 4563 1 4564
subst 3495 8 13 6944 976
mp 6926 6943 6945
intro 6946
intro 6947
gen 6948
gen 6949
gen 6950
mp 416 6921 6951
intro 6952
+ 2418 1
= 6954 137
imp 6955 89
all 6956
imp 6957 89
spec 102 137 976
subst 6860 0 17 2615 6959
intro 6960
= 123 0
imp 6962 89
all 6963
imp 6964 89
spec 244 17 976
+ 122 137
+ 6967 1
+ 0 137
= 6968 6969
imp 6970 89
all 6971
imp 6972 89
+ 6846 1
= 6974 2618
imp 6975 89
all 6976
imp 6977 89
= 138 0
imp 6979 89
all 6980
imp 6981 89
imp 6978 6982
+ 433 5
+ 6984 1
= 6985 18
imp 6986 89
all 6987
imp 6988 89
imp 6989 3041
all 6990
spec 176 17 976
spec 6991 0 6992
spec 6983 122 6993
= 6954 6969
imp 6995 89
all 6996
imp 6997 89
= 6968 2418
imp 6999 89
all 7000
imp 7001 89
+ 137 433
+ 7003 1
= 7004 894
imp 7005 89
all 7006
imp 7007 89
+ 894 1
= 7009 5
imp 7010 89
all 7011
imp 7012 89
= 7004 5
imp 7014 89
all 7015
imp 7016 89
imp 7013 7017
imp 7008 7018
+ 0 122
+ 2277 1
= 7021 17
imp 7022 89
all 7023
imp 7024 89
= 7021 5
imp 7026 89
all 7027
imp 7028 89
imp 118 7029
imp 7025 7030
all 7031
+ 17 122
spec 135 7033 976
spec 7032 873 7034
spec 7019 7020 7035
= 7033 873
= 6967 1
imp 7038 7017
spec 120 7033 976
spec 7039 873 7040
= 1 2418
spec 6118 17 6119
refl 873
law 7044
subst 7042 873 7033 7043 7045
mp 7037 7041 7046
mp 7002 7036 7047
= 138 6969
imp 7049 89
all 7050
imp 7051 89
= 7009 433
imp 7053 89
all 7054
imp 7055 89
imp 3045 7013
imp 7056 7057
+ 1701 1
= 7059 17
imp 7060 89
all 7061
imp 7062 89
= 7059 5
imp 7064 89
all 7065
imp 7066 89
imp 118 7067
imp 7063 7068
all 7069
spec 135 873 976
spec 7070 122 7071
spec 7058 7020 7072
mp 6958 7073 976
= 122 7020
= 137 1
imp 7076 3045
spec 120 122 976
spec 7077 7020 7078
= 1 6969
spec 3 122 976
refl 7020
law 7082
subst 7080 7020 122 7081 7083
mp 7075 7079 7084
mp 7052 7074 7085
mp 6998 7048 7086
mp 6973 6994 7087
mp 6965 6966 7088
mp 309 6961 7089
intro 7090
= 4714 137
imp 7092 89
all 7093
imp 7094 89
= 6954 434
imp 7096 89
all 7097
imp 7098 89
= 7009 922
imp 7100 89
all 7101
imp 7102 89
+ 922 1
= 7104 5
imp 7105 89
all 7106
imp 7107 89
imp 7108 7013
imp 7103 7109
spec 7070 469 7071
spec 7110 122 7111
= 873 469
= 2418 1
imp 7114 7013
spec 120 873 976
spec 7115 469 7116
= 1 434
refl 469
law 7119
subst 7118 469 873 976 7120
mp 7113 7117 7121
mp 7099 7112 7122
= 3166 137
imp 7124 89
all 7125
imp 7126 89
= 4714 926
imp 7128 89
all 7129
imp 7130 89
= 7104 1673
imp 7132 89
all 7133
imp 7134 89
+ 1673 1
= 7136 5
imp 7137 89
all 7138
imp 7139 89
imp 7140 7108
imp 7135 7141
+ 1672 1
= 7143 17
imp 7144 89
all 7145
imp 7146 89
= 7143 5
imp 7148 89
all 7149
imp 7150 89
imp 118 7151
imp 7147 7152
all 7153
spec 135 469 976
spec 7154 467 7155
spec 7142 122 7156
= 3037 433
imp 7158 89
all 7159
imp 7160 89
= 4956 725
imp 7162 89
all 7163
imp 7164 89
= 7104 1721
imp 7166 89
all 7167
imp 7168 89
imp 118 7169
imp 7165 7170
= 2311 899
imp 7172 89
all 7173
imp 7174 89
+ 6255 1
= 7176 925
imp 7177 89
all 7178
imp 7179 89
imp 118 7180
imp 7175 7181
all 7182
= 6754 122
imp 7184 89
all 7185
imp 7186 89
+ 1204 1
= 7188 158
imp 7189 89
all 7190
imp 7191 89
imp 118 7192
imp 7187 7193
all 7194
all 7195
spec 167 137 976
spec 7196 137 7197
spec 7183 1 7198
spec 7171 5 7199
spec 107 137 976
mp 7161 7200 7201
mp 214 7202 5537
mp 7131 7157 7203
= 467 122
= 926 1
imp 7206 7140
spec 120 467 976
spec 7207 122 7208
mp 7205 7209 976
mp 7127 7204 7210
mp 7095 7123 7211
mp 6958 7091 7212
mp 3861 976 7213
intro 7214
= 1087 137
imp 7216 89
all 7217
imp 7218 89
spec 7217 1 976
= 4261 2418
+ 1 1721
= 7222 5087
= 1721 137
imp 7223 7224
+ 1 6255
= 7226 13
= 6255 5
imp 7227 7228
all 7229
spec 46 436 976
spec 7230 122 7231
spec 7225 137 7232
= 5771 1
+ 1673 1721
= 7235 1
* 725 145
= 7237 1
= 7237 1087
refl 2665
law 7240
subst 7239 25 5 976 7241
subst 7238 434 2418 976 7242
= 1 7237
* 725 123
+ 1673 1087
= 7245 7246
* 899 8
+ 925 2151
= 7248 7249
all 7250
spec 74 433 976
spec 7251 17 7252
spec 7247 1 7253
subst 7244 2665 2666 7254 7241
subst 7236 2665 2418 7243 7255
= 5771 7222
= 1 1673
refl 926
law 7259
subst 7258 926 137 976 7260
refl 4261
law 7262
subst 7257 137 926 7261 7263
subst 7234 2666 2418 7256 7264
mp 7221 7233 7265
mp 3858 7220 7266
intro 7267
mp 7219 976 7268
intro 7269
gen 7270
mp 117 976 7271
intro 7272
dne 7273
mp 3861 976 7274
intro 7275
mp 210 7215 7276
intro 7277
dne 7278
mp 3861 976 7279
intro 7280
gen 7281
mp 2640 976 7282
intro 7283
dne 7284
mp 3857 976 7285
intro 7286
gen 7287
mp 397 976 7288
intro 7289
dne 7290
intro 7291
intro 7292
gen 7293
gen 7294
gen 7295
mp 411 6953 7296
intro 7297
mp 378 976 976
intro 7299
intro 7300
mp 380 976 7301
intro 7302
dne 7303
mp 377 7304 2446
intro 7305
dne 7306
mp 249 976 7307
mp 380 976 2502
intro 7309
dne 7310
mp 368 976 7311
imp 372 368
imp 507 7313
imp 844 89
all 7315
imp 7316 89
all 7314
imp 7318 89
imp 7317 7319
imp 7320 89
imp 7321 89
imp 1029 7322
mp 7321 976 976
intro 7324
intro 7325
mp 7323 976 7326
intro 7327
dne 7328
mp 7318 976 976
intro 7330
intro 7331
mp 7320 7329 7332
intro 7333
dne 7334
spec 7314 1 7335
mp 372 7336 976
mp 368 7337 976
intro 7338
intro 7339
gen 7340
mp 384 7312 7341
intro 7342
mp 387 7308 7343
intro 7344
intro 7345
gen 7346
gen 7347
gen 7348
mp 394 7298 7349
intro 7350
+ 17 51
+ 7352 1
+ 5 51
= 7353 7354
imp 7355 89
all 7356
imp 7357 89
= 6974 18
imp 7359 89
all 7360
imp 7361 89
imp 7362 3118
all 7363
spec 176 5 976
spec 7364 1 7365
spec 174 51 7366
= 179 7354
imp 7368 89
all 7369
imp 7370 89
= 7353 178
imp 7372 89
all 7373
imp 7374 89
+ 122 51
+ 7376 1
= 7377 272
imp 7378 89
all 7379
imp 7380 89
= 7377 5
imp 7382 89
all 7383
imp 7384 89
imp 4039 7385
imp 7381 7386
+ 1 51
+ 137 51
+ 7389 1
= 7390 17
imp 7391 89
all 7392
imp 7393 89
= 7390 5
imp 7395 89
all 7396
imp 7397 89
imp 118 7398
imp 7394 7399
all 7400
spec 135 7354 976
spec 7401 6 7402
spec 7387 7388 7403
= 7354 6
= 7352 1
imp 7406 7385
spec 120 7354 976
spec 7407 6 7408
+ 51 5
= 1 178
= 178 1
spec 4563 51 4564
= 1 7352
s 6036
s 2585
= 7416 203
refl 7415
law 7418
subst 7417 6036 5 6038 7419
addS 5 0
law 7421
subst 7406 7415 6 7420 7422
refl 7354
law 7424
subst 7414 7354 6 7423 7425
subst 7412 7354 7410 7413 7426
refl 6
law 7428
subst 7411 6 7410 7427 7429
subst 7406 7410 6 7430 7413
mp 7405 7409 7431
mp 7375 7404 7432
= 7 7354
imp 7434 89
all 7435
imp 7436 89
imp 196 4039
imp 4973 7438
= 568 17
imp 7440 89
all 7441
imp 7442 89
imp 118 4915
imp 7443 7444
all 7445
spec 135 6 976
spec 7446 203 7447
spec 7439 7388 7448
mp 183 7449 976
= 203 7388
= 6 1
imp 7452 196
spec 120 203 976
spec 7453 7388 7454
= 1 7354
spec 15 1 976
spec 14 51 7457
refl 7388
law 7459
subst 7456 7388 260 7458 7460
= 7354 1
+ 1 0
s 7463
= 7415 203
add0 1
law 7466
refl 7464
law 7468
subst 7465 7463 1 7467 7469
addS 1 0
law 7471
subst 7462 7464 203 7470 7472
subst 7456 7388 203 7473 7460
subst 7452 7388 260 7458 7474
subst 7452 260 7388 7461 7475
mp 7451 7455 7476
mp 7437 7450 7477
mp 7371 7433 7478
mp 7358 7367 7479
intro 7480
gen 7481
gen 7482
mp 364 7351 7483
intro 7484
imp 328 89
all 7486
imp 7487 89
imp 4485 89
all 7489
imp 7490 89
spec 7489 1 976
imp 541 4485
imp 608 4516
all 7494
imp 4611 4542
all 7496
all 7497
spec 332 122 976
spec 7498 17 7499
spec 7495 5 7500
spec 7493 1 7501
mp 299 7502 976
mp 328 7492 7503
intro 7504
mp 7491 976 7505
intro 7506
gen 7507
mp 301 976 7508
intro 7509
dne 7510
mp 7488 976 7511
intro 7512
gen 7513
mp 304 5563 7514
intro 7515
dne 7516
mp 359 976 7517
intro 7518
= 5 5
imp 201 7520
+ 59 17
= 7522 17
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 196 7527
imp 7528 89
imp 264 7529
imp 7530 89
imp 7521 7531
imp 7532 89
spec 357 5 976
intro 2596
mp 7521 976 7535
mp 7530 7536 5627
intro 7537
mp 7533 7534 7538
intro 7539
mp 359 976 7540
intro 7541
mp 202 7519 7542
intro 7543
dne 7544
gen 7545
gen 7546
mp 361 7485 7547
intro 7548
mp 311 976 5661
mp 294 976 5655
spec 319 5 976
mp 298 976 4626
intro 7553
dne 7554
mp 296 7552 7555
intro 7556
mp 321 7551 7557
intro 7558
intro 7559
mp 325 7550 7560
intro 7561
intro 7562
gen 7563
gen 7564
gen 7565
gen 7566
mp 333 7549 7567
intro 7568
spec 265 1 976
mp 264 7570 976
imp 4391 89
all 7572
imp 7573 89
imp 4404 89
all 7575
imp 7576 89
subst 335 5 203 976 2596
= 7 178
imp 7579 89
all 7580
imp 7581 89
+ 4989 5
= 7583 137
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7582 7588
imp 7589 89
imp 7590 89
all 7591
spec 289 1 976
spec 288 17 7593
+ 5001 1
= 7595 433
imp 7596 89
imp 4023 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
= 7 569
imp 7606 89
all 7607
imp 7608 89
+ 574 1
= 7610 725
imp 7611 89
imp 7609 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
spec 7618 1 976
= 179 272
imp 7622 89
all 7623
imp 7624 89
imp 7625 7585
imp 7626 89
spec 7600 5 976
mp 7625 976 976
mp 7584 7629 976
intro 7630
mp 7627 7628 7631
intro 7632
mp 7602 7621 7633
intro 7634
mp 7620 976 7635
intro 7636
gen 7637
mp 7586 976 7638
intro 7639
dne 7640
intro 7641
mp 7587 976 976
intro 7643
intro 7644
mp 7589 976 7645
intro 7646
dne 7647
mp 7587 7642 7648
intro 7649
mp 7582 976 976
intro 7651
intro 7652
mp 7589 976 7653
intro 7654
dne 7655
mp 7582 7650 7656
intro 7657
mp 7590 7658 976
mp 7605 976 7659
intro 7660
gen 7661
mp 7592 7594 7662
intro 7663
dne 7664
subst 7577 203 5 7578 7665
mp 7574 976 7666
intro 7667
gen 7668
mp 206 7571 7669
intro 7670
dne 7671
intro 7672
gen 7673
gen 7674
mp 308 7569 7675
intro 7676
= 278 178
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 276 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 288 7687
all 7688
= 7583 0
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7582 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
ind 288
+ 58 0
= 7701 0
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 270 7706
imp 7707 89
spec 7697 0 976
spec 270 1 976
mp 270 976 7710
* 203 0
+ 7712 0
= 7713 0
spec 7703 0 976
* 6 0
+ 7716 0
= 7717 1
mul0 203
law 7719
add0 7712
law 7721
subst 7718 7712 0 7720 7722
mp 7714 7715 7723
intro 7724
mp 7705 7711 7725
intro 7726
mp 7708 7709 7727
intro 7728
mp 7699 7700 7729
+ 577 5
= 7731 272
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 4023 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
mp 282 976 976
intro 7742
intro 7743
mp 284 976 7744
intro 7745
dne 7746
* 569 1
+ 7748 5
= 7749 567
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7609 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
= 6 272
imp 7760 89
s 178
+ 7762 1
= 7763 567
imp 7764 89
all 7765
imp 7766 89
+ 577 178
= 7768 272
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
spec 7757 6 976
= 179 567
imp 7777 89
all 7778
imp 7779 89
imp 7412 89
s 272
+ 7782 1
= 7783 5
imp 7784 89
all 7785
imp 7786 89
imp 7781 7787
imp 4039 7788
spec 220 6 976
spec 7789 272 7790
mp 7780 7791 976
mp 7761 7792 976
mp 7767 976 7793
+ 277 6
= 7795 178
spec 7770 1 976
+ 574 178
= 7798 1
s 278
+ 574 17
s 7801
= 7802 203
refl 7800
law 7804
subst 7803 278 17 976 7805
addS 277 5
law 7807
subst 7799 7800 178 7806 7808
mp 7796 7797 7809
intro 7810
mp 7772 7794 7811
intro 7812
mp 7775 7776 7813
intro 7814
mp 7759 976 7815
intro 7816
+ 577 0
= 7818 272
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 4911 7823
imp 7824 89
spec 7757 0 976
spec 270 122 976
mp 4911 976 7827
* 272 203
+ 7829 0
= 7830 178
spec 7820 203 976
+ 5420 0
= 7833 1
+ 277 272
= 5263 1
+ 64 1
+ 64 178
= 7837 7838
= 1 567
subst 7411 6 272 976 7429
refl 272
law 7842
subst 7840 272 6 7841 7843
+ 58 6
refl 7845
law 7846
subst 7839 6 272 7844 7847
subst 7836 7795 178 7809 7848
mulS 272 1
law 7850
add0 7829
law 7852
subst 7834 7829 7835 7851 7853
subst 7834 7835 178 7849 7854
mp 7831 7832 7855
intro 7856
mp 7822 7828 7857
intro 7858
mp 7825 7826 7859
intro 7860
mp 7759 976 7861
intro 7862
mp 7761 7817 7863
intro 7864
dne 7865
mp 7759 976 7866
intro 7867
gen 7868
mp 281 7747 7869
intro 7870
dne 7871
intro 7872
mp 276 976 976
intro 7874
intro 7875
mp 284 976 7876
intro 7877
dne 7878
mp 276 7873 7879
mp 7741 976 7880
intro 7881
gen 7882
mp 287 976 7883
intro 7884
dne 7885
intro 7886
gen 7887
mp 7689 7730 7888
gen 7889
mp 290 7677 7890
intro 7891
gen 5651
mp 271 7892 7893
intro 7894
spec 208 1 976
mp 202 7896 5625
intro 7897
gen 7898
mp 266 7895 7899
intro 7900
mp 102 976 2513
spec 92 1 976
mp 92 976 7903
intro 976
intro 7905
gen 7906
mp 252 7904 7907
intro 7908
mp 255 7902 7909
intro 7910
gen 7911
mp 259 7901 7912
intro 7913
spec 224 1 976
spec 223 0 7915
mp 243 7916 976
mp 112 7917 2731
intro 7918
gen 7919
mp 245 7914 7920
intro 7921
imp 127 89
= 231 230
= 123 137
imp 7925 89
all 7926
imp 7927 89
= 230 3655
imp 7929 4088
imp 7928 7930
= 3655 231
imp 7932 609
imp 3118 7933
all 7934
spec 236 5 976
spec 7935 17 7936
spec 7931 1 7937
imp 3034 89
imp 7939 4006
spec 216 17 976
spec 7940 5 7941
mp 7923 7942 976
mp 687 7938 7943
* 122 6
= 1 7945
refl 230
law 7947
subst 7946 230 231 976 7948
mp 7924 7944 7949
subst 335 5 17 7950 2596
mp 37 976 7951
intro 7952
= 3655 230
= 122 17
imp 7954 7955
imp 142 7956
* 137 203
= 7958 231
imp 7959 4719
imp 3041 7960
all 7961
spec 236 17 976
spec 7962 5 7963
spec 7957 1 7964
mp 127 7965 976
mp 232 7966 976
mp 37 976 7967
intro 7968
mp 7923 7953 7969
intro 7970
dne 7971
intro 7972
gen 7973
gen 7974
gen 7975
mp 240 7922 7976
intro 7977
* 1 6
= 7979 0
= 137 138
+ 137 0
= 1 7982
refl 4434
law 7984
subst 7983 4434 122 4436 7985
subst 7981 0 1 2979 7986
subst 7076 123 17 976 7987
intro 7988
= 7837 0
+ 3333 1
= 7991 0
imp 7992 201
spec 228 64 976
spec 7993 1 7994
+ 3333 5
= 7996 1
* 5 178
= 1 7998
mulS 1 5
law 8000
refl 7979
law 8002
subst 7999 7979 7837 8001 8003
subst 7997 7979 0 976 8004
mp 7990 7995 8005
mp 201 7989 8006
intro 8007
+ 7945 7979
+ 7945 0
= 8009 8010
+ 1 7998
= 8012 7463
= 7998 0
imp 8013 8014
* 17 272
+ 1 8016
= 8017 13
= 8016 5
imp 8018 8019
all 8020
spec 46 7979 976
spec 8021 0 8022
spec 8015 7945 8023
* 137 178
+ 8025 7998
= 8026 1
* 123 6
* 6846 178
= 8029 1
* 17 6
* 122 178
= 8032 1
+ 8025 0
= 1 8034
add0 7945
law 8036
refl 8010
law 8038
subst 8035 8010 7945 8037 8039
= 1 8025
refl 7945
law 8042
subst 8041 7945 8031 976 8043
subst 8033 7945 8010 8040 8044
* 1 178
= 8029 8046
refl 8028
law 8048
subst 8047 123 17 976 8049
subst 8030 8031 8010 8045 8050
+ 3439 122
+ 64 8052
+ 1 8053
= 1 8029
* 6508 7410
+ 5 137
+ 51 17
* 8057 8058
= 8059 1
+ 1 64
+ 8061 8052
+ 5 3333
+ 8063 1
+ 5 7991
= 8064 8065
spec 23 1 976
spec 22 64 8067
spec 8066 8052 8068
* 1 7410
* 122 7410
+ 8070 8071
* 5 8058
* 137 8058
+ 8073 8074
= 8075 1
+ 8061 8071
+ 8063 8074
= 8078 8064
= 8074 1
+ 122 3439
spec 6118 3439 6119
+ 2870 158
+ 2830 156
= 8084 1
+ 122 158
+ 137 156
= 8087 138
refl 8086
law 8089
subst 8088 158 3439 3696 8090
+ 1 156
= 8084 8092
refl 8083
law 8094
subst 8093 2870 122 2872 8095
subst 8085 8086 8081 8091 8096
* 137 260
+ 2830 469
= 8098 8099
* 433 8
+ 434 436
= 8101 8102
all 8103
spec 74 122 976
spec 8104 51 8105
spec 8100 5 8106
subst 8080 8083 8081 8097 8107
subst 8080 8081 8052 8082 8108
refl 8077
law 8110
subst 8079 8071 8052 8109 8111
+ 1 8074
= 8075 8113
= 8073 1
+ 52 64
+ 3122 3333
+ 1 3333
= 8117 8118
spec 53 1 976
refl 8116
law 8121
subst 8119 52 1 8120 8122
* 5 260
+ 3122 59
= 8124 8125
spec 74 1 976
spec 73 51 8127
spec 8126 5 8128
subst 8115 8116 8061 8123 8129
refl 8072
law 8131
subst 8114 8070 8061 8130 8132
subst 8076 8077 8062 8112 8133
* 8057 1
+ 59 469
= 8135 8136
spec 80 1 976
spec 79 122 8138
spec 8137 7410 8139
subst 8060 8072 8062 8134 8140
subst 8060 8062 8054 8069 8141
* 6508 6
* 8057 178
= 8144 8135
refl 8143
law 8146
subst 8145 6 7410 7427 8147
spec 6118 1 6119
subst 8047 123 6508 8149 8049
subst 8030 8143 8056 8148 8150
subst 8030 8056 8054 8142 8151
subst 8055 8028 8054 8152 8049
+ 8052 8061
+ 744 137
+ 8155 8063
= 8156 1
+ 64 122
+ 1 8158
+ 3439 8159
+ 3333 137
+ 5 8161
+ 744 8162
= 8163 1
+ 3439 8158
+ 1 8165
+ 744 8161
+ 5 8167
= 8168 8
+ 744 7991
+ 744 1
+ 3333 8171
= 8170 8172
+ 3397 8
+ 3397 1
+ 5 8175
= 8174 8176
all 8177
spec 34 3439 976
spec 8178 64 8179
spec 8173 122 8180
refl 8166
law 8182
subst 8169 8165 8053 8181 8183
+ 744 8
+ 5 8171
= 8185 8186
spec 8178 1 8179
spec 8187 8158 8188
subst 8164 8166 8054 8184 8189
+ 122 8061
+ 3439 8191
+ 137 8063
+ 744 8193
= 8194 8171
= 8193 1
+ 122 64
+ 1 8197
+ 137 3333
+ 5 8199
= 8200 8
spec 6118 64 6119
refl 8198
law 8203
subst 8201 8197 8158 8202 8204
+ 137 8
+ 5 138
= 8206 8207
+ 433 8
+ 5 3037
= 8209 8210
all 8211
spec 34 122 976
spec 8212 1 8213
spec 8208 64 8214
subst 8196 8198 8159 8205 8215
refl 8192
law 8217
subst 8195 8191 8159 8216 8218
+ 8155 1
+ 744 138
= 8220 8221
+ 3397 5
+ 8223 1
= 8224 8174
all 8225
spec 23 3439 976
spec 8226 122 8227
spec 8222 8061 8228
subst 8157 8192 8160 8219 8229
subst 8157 8160 8054 8190 8230
+ 8052 7979
+ 8155 7998
= 8233 8220
= 7998 1
= 7998 59
subst 8236 6 7410 7427 8003
subst 8235 8070 8061 8130 8237
refl 8232
law 8239
subst 8234 7979 8061 8238 8240
= 8026 8012
= 8025 1
= 8025 469
subst 8244 6 7410 7427 8043
subst 8243 8071 8052 8109 8245
refl 8009
law 8247
subst 8242 7945 8052 8246 8248
subst 8027 8232 8154 8241 8249
subst 8027 8154 8054 8231 8250
subst 8027 8054 8028 8153 8251
subst 8027 8028 8010 8051 8252
mp 8011 8024 8253
mp 7980 8008 8254
mp 7955 976 8255
intro 8256
gen 8257
mp 126 976 8258
intro 8259
dne 8260
intro 8261
intro 8262
gen 8263
gen 8264
gen 8265
mp 237 7978 8266
intro 8267
+ 5 203
= 8269 0
= 203 0
imp 8270 8271
imp 227 8272
all 8273
= 7463 0
imp 8275 5604
ind 227
mp 8276 8277 5620
= 9 0
nz 8
law 8280
s 18
= 8282 1
+ 17 6
= 1 8284
addS 5 1
law 8286
refl 8269
law 8288
subst 8285 8269 9 8287 8289
subst 8283 8269 0 976 8290
mp 8279 8281 8291
intro 8292
dne 8293
intro 8294
intro 8295
gen 8296
mp 8274 8278 8297
gen 8298
mp 229 8268 8299
intro 8300
= 179 17
imp 8302 89
all 8303
imp 8304 89
spec 191 5 976
spec 7446 1 7447
spec 4041 5 8307
imp 611 4039
imp 131 8309
spec 220 5 976
spec 8310 1 8311
mp 118 8312 976
mp 197 8313 976
mp 196 8308 8314
mp 214 8315 976
mp 8305 8306 8316
intro 8317
dne 8318
intro 8319
intro 8320
gen 8321
gen 8322
mp 225 8301 8323
intro 8324
mp 202 7896 976
= 568 122
imp 8327 89
all 8328
imp 8329 89
spec 8328 1 976
+ 567 5
= 8332 1
= 1 143
refl 145
law 8335
subst 8334 145 17 976 8336
subst 310 17 145 8337 2614
= 8332 138
+ 51 6508
+ 122 203
+ 137 6
= 1 8342
= 8342 1
+ 122 260
+ 137 7410
= 8346 1
+ 51 123
+ 51 6846
= 8349 260
refl 8348
law 8351
subst 8350 123 6508 8149 8352
+ 137 260
+ 51 138
= 8354 8355
spec 8212 51 8213
spec 8356 1 8357
subst 8347 8348 8340 8353 8358
= 8342 138
refl 8341
law 8361
subst 8360 203 260 7475 8362
subst 8344 8345 8340 8359 8363
subst 8343 8341 8340 8364 8362
+ 51 122
+ 8366 1
+ 51 137
+ 8368 5
= 8369 1
+ 8368 1
= 8371 8355
+ 7410 1
+ 51 8
= 8373 8374
all 8375
spec 23 51 976
spec 8376 122 8377
spec 8372 1 8378
subst 8370 8348 8340 8353 8379
= 8332 13
= 567 1
spec 6118 51 6119
= 1 7389
= 7389 1
s 4434
s 7982
= 8387 203
refl 8386
law 8389
subst 8388 4434 122 4436 8390
addS 122 0
law 8392
subst 8385 8386 272 8391 8393
refl 7376
law 8395
subst 8384 7376 272 8394 8396
subst 8382 7376 8366 8383 8397
refl 589
law 8399
subst 8381 272 8366 8398 8400
subst 8333 8367 8340 8380 8401
subst 8333 8340 8341 8365 8402
subst 8339 203 5 7578 8403
subst 8333 145 17 8338 8404
mp 4032 8331 8405
intro 8406
mp 8330 976 8407
intro 8408
gen 8409
mp 206 8326 8410
intro 8411
dne 8412
mp 4035 976 8413
intro 8414
= 122 123
= 1 4434
refl 2585
law 8418
subst 8417 2585 17 2587 8419
subst 8416 0 1 2979 8420
subst 4693 25 5 976 8421
mp 37 976 8422
intro 8423
dne 8424
mp 4035 976 8425
intro 8426
mp 202 8415 8427
intro 8428
dne 8429
mp 4035 976 8430
intro 8431
gen 8432
mp 117 976 8433
intro 8434
dne 8435
intro 8436
intro 8437
gen 8438
gen 8439
mp 221 8325 8440
intro 8441
imp 196 89
= 8 178
imp 8444 89
all 8445
imp 8446 89
imp 8443 8447
all 8448
imp 216 8449
all 8450
imp 112 89
imp 8452 243
all 8453
ind 216
mp 112 976 2731
intro 8456
dne 8457
intro 8458
gen 8459
mp 8454 8455 8460
= 8 567
imp 8462 89
all 8463
imp 8464 89
spec 185 1 976
spec 184 17 8466
spec 7940 1 976
imp 3034 4939
spec 185 17 976
spec 8469 1 8470
mp 131 8471 976
subst 4915 203 5 7578 8472
mp 4035 976 8473
intro 8474
mp 5533 8468 8475
mp 2939 8467 8476
subst 8465 203 5 7578 8477
mp 3935 976 8478
intro 8479
gen 8480
mp 206 8326 8481
intro 8482
dne 8483
mp 8447 976 8484
intro 8485
= 8 272
imp 8487 89
all 8488
imp 8489 89
spec 112 6 976
subst 8490 0 1 2979 8491
mp 8447 976 8492
intro 8493
mp 202 8486 8494
intro 8495
dne 8496
intro 8497
gen 8498
intro 8499
gen 8500
mp 8451 8461 8501
mp 217 8442 8502
intro 8503
imp 8271 89
= 6 203
imp 8506 89
all 8507
imp 8508 89
imp 8505 8509
imp 208 8510
all 8511
imp 5604 89
= 0 203
imp 8514 89
all 8515
imp 8516 89
imp 8513 8517
ind 208
mp 5604 976 2724
intro 8520
dne 8521
intro 8522
mp 8518 8519 8523
= 203 203
spec 8507 1 976
refl 203
law 8527
mp 8525 8526 8528
intro 8529
intro 8530
intro 8531
gen 8532
mp 8512 8524 8533
mp 209 8504 8534
intro 8535
mp 196 8308 976
spec 120 1 976
spec 119 5 8538
subst 335 5 1 976 2596
mp 2958 8539 8540
mp 214 8537 8541
mp 8305 8306 8542
intro 8543
intro 8544
gen 8545
gen 8546
mp 200 8536 8547
intro 8548
nz 1
law 8550
= 8269 6036
+ 1 6
= 8553 7463
= 6 0
imp 8554 8555
+ 1 178
= 8557 13
= 178 5
imp 8558 8559
all 8560
spec 46 203 976
spec 8561 0 8562
spec 8556 5 8563
= 8284 1
+ 178 5
= 8566 1
= 1 2585
refl 6036
law 8569
subst 8568 6036 5 6038 8570
subst 8567 5 6036 8571 976
+ 51 13
= 1 8566
+ 8058 5
= 8575 1
+ 51 18
= 8577 260
refl 8374
law 8579
subst 8578 8 13 6944 8580
+ 8058 1
+ 51 25
= 8582 8583
spec 8376 5 8377
spec 8584 1 8585
subst 8576 8374 8573 8581 8586
= 8566 13
refl 7
law 8589
subst 8588 6 7410 7427 8590
subst 8567 8373 8573 8587 8591
subst 8574 7 8573 8592 8590
+ 5 260
+ 17 7410
= 8595 1
+ 17 260
= 8597 8583
+ 122 8
+ 5 123
= 8599 8600
all 8601
spec 34 5 976
spec 8602 51 8603
spec 8598 1 8604
subst 8596 8374 8573 8581 8605
= 8284 25
subst 8607 203 260 7475 8289
subst 8565 8594 8573 8606 8608
subst 8565 8573 7 8593 8609
subst 8565 7 6036 8572 8610
mp 8552 8564 8611
mp 8271 8551 8612
mp 89 976 8613
intro 8614
gen 8615
mp 189 976 8616
intro 8617
dne 8618
intro 8619
gen 8620
mp 192 8549 8621
intro 8622
spec 4971 1 976
+ 272 5
= 8625 203
= 1 145
refl 25
law 8628
subst 8627 25 5 976 8629
subst 335 5 25 8630 2596
= 8625 1
+ 51 42
s 25
s 145
= 1 8635
= 8635 1
+ 42 51
+ 6476 51
= 8639 1
+ 1 8058
= 8594 8374
spec 34 1 976
spec 33 51 8643
spec 8642 17 8644
+ 1 7352
+ 5 7376
= 8647 8
spec 6509 51 6510
refl 8646
law 8650
subst 8648 7352 8058 8649 8651
+ 6476 1
= 8653 8600
spec 22 17 8067
spec 8654 51 8655
subst 8640 8646 8641 8652 8656
subst 8640 8641 8633 8645 8657
s 42
= 1 8639
+ 42 0
s 8661
+ 6476 0
s 8663
= 8664 203
add0 42
law 8666
refl 8662
law 8668
subst 8665 8661 42 8667 8669
addS 42 0
law 8671
subst 8640 8662 8659 8670 8672
refl 8638
law 8674
subst 8660 8638 8659 8673 8675
= 8635 203
refl 8634
law 8678
subst 8677 25 42 6511 8679
subst 8637 8659 8638 8676 8680
subst 8637 8638 8633 8658 8681
subst 8636 8634 8633 8682 8679
+ 8366 5
= 8684 1
+ 51 145
= 8686 260
refl 8583
law 8688
subst 8687 25 42 6511 8689
= 8367 8348
spec 8376 17 8377
spec 8691 1 8692
subst 8685 8583 8633 8690 8693
= 8625 13
= 272 1
= 1 7376
= 7376 1
= 8386 203
refl 7416
law 8700
subst 8699 2585 17 2587 8701
addS 17 0
law 8703
subst 8698 7416 178 8702 8704
refl 7352
law 8706
subst 8697 7352 178 8705 8707
subst 8696 7352 8058 8649 8708
refl 179
law 8710
subst 8695 178 8058 8709 8711
subst 8632 8582 8633 8694 8712
subst 8632 8633 8634 8683 8713
subst 8626 25 5 8631 8714
mp 180 8624 8715
intro 8716
mp 4973 976 8717
intro 8718
gen 8719
mp 117 976 8720
intro 8721
dne 8722
intro 8723
gen 8724
gen 8725
mp 186 8623 8726
intro 8727
spec 140 1 976
+ 123 5
= 8730 18
= 6974 123
= 6846 122
imp 8732 8733
+ 2429 1
= 8735 8
= 2429 5
imp 8736 8737
all 8738
spec 40 123 976
spec 8739 17 8740
spec 8734 5 8741
+ 6846 17
= 8743 1
+ 1 6476
+ 143 5
= 1 8746
= 8746 1
+ 6765 5
= 8749 1
+ 5 6508
spec 8602 1 8603
spec 32 122 8752
+ 17 6846
= 8754 25
refl 8600
law 8756
subst 8755 123 6508 8149 8757
+ 6765 1
+ 17 138
= 8759 8760
= 169 8599
all 8762
spec 23 5 976
spec 8763 122 8764
spec 8761 1 8765
subst 8750 8600 8751 8758 8766
subst 8750 8751 8745 8753 8767
= 8746 13
refl 169
law 8770
subst 8769 145 6476 6790 8771
subst 8748 8653 8745 8768 8772
subst 8747 169 8745 8773 8771
+ 6508 5
+ 8057 17
= 8776 1
+ 1 145
+ 5 143
= 8779 8
refl 8778
law 8781
subst 8780 145 6476 6790 8782
+ 8057 1
= 8784 8207
spec 22 122 8067
spec 8785 5 8786
subst 8777 8778 8745 8783 8787
= 8743 42
refl 8730
law 8790
subst 8789 123 6508 8149 8791
subst 8744 8775 8745 8788 8792
subst 8744 8745 169 8774 8793
subst 8744 169 18 976 8794
mp 8731 8742 8795
mp 124 8729 8796
intro 8797
mp 142 976 8798
intro 8799
gen 8800
mp 172 976 8801
intro 8802
dne 8803
intro 8804
gen 8805
gen 8806
gen 8807
mp 177 8728 8808
intro 8809
+ 3659 1
= 8811 156
imp 8812 89
all 8813
imp 8814 89
* 725 137
+ 8816 1
= 8817 3659
imp 8818 89
all 8819
imp 8820 89
+ 3439 469
+ 3659 8822
= 8823 156
spec 8819 8822 976
+ 744 64
+ 8816 8826
= 8827 1515
+ 725 17
= 1 8829
refl 6984
law 8831
subst 8830 6984 137 976 8832
subst 4504 137 6984 8833 5101
* 8829 5
+ 744 8835
+ 8816 8836
* 8829 1
= 8837 8838
= 1 6846
refl 123
law 8841
subst 8840 123 17 976 8842
subst 310 17 123 8843 2614
= 8837 1
+ 3439 3397
+ 3675 8846
+ 64 8847
* 6984 123
* 8829 6846
= 1 8850
= 8850 1
+ 5 433
* 8853 6508
+ 17 725
* 8855 8057
= 8856 1
+ 64 3439
+ 3675 3397
+ 8858 8859
+ 3333 744
+ 6231 3407
+ 8861 8862
= 8863 1
+ 3439 8859
+ 64 8865
+ 744 8862
+ 3333 8867
= 8868 7991
+ 6231 1
+ 744 8870
+ 6231 8171
= 8871 8872
spec 8178 3675 8179
spec 8873 3397 8874
refl 8866
law 8876
subst 8869 8865 8847 8875 8877
+ 8861 1
= 8879 8172
+ 749 5
+ 8881 1
+ 749 8
= 8882 8883
all 8884
spec 23 64 976
spec 8885 3439 8886
spec 8880 8859 8887
subst 8864 8866 8848 8878 8888
* 5 6508
* 433 6508
+ 8890 8891
* 17 8057
* 725 8057
+ 8893 8894
= 8895 1
+ 8858 8891
+ 8861 8894
= 8898 8879
= 8894 1
+ 436 3659
+ 1721 8816
= 8902 1
+ 3675 3659
+ 6231 8816
= 8905 8870
spec 2104 122 2105
refl 8904
law 8908
subst 8906 3659 3397 8907 8909
+ 1 8816
= 8902 8911
spec 2104 1 2105
refl 8901
law 8914
subst 8912 436 3675 8913 8915
subst 8903 8904 8859 8910 8916
spec 7251 1 7252
spec 2670 122 8918
subst 8900 8901 8859 8917 8919
refl 8897
law 8921
subst 8899 8891 8859 8920 8922
+ 1 8894
= 8895 8924
= 8893 1
+ 59 3439
+ 69 744
+ 1 744
= 8928 8929
= 70 1641
spec 66 5 976
spec 8931 1 8932
refl 8927
law 8934
subst 8930 59 64 8933 8935
* 122 8
+ 158 316
= 8937 8938
all 8939
spec 74 5 976
spec 8940 1 8941
spec 72 122 8942
subst 8926 8927 8858 8936 8943
refl 8892
law 8945
subst 8925 8890 8858 8944 8946
subst 8896 8897 8860 8923 8947
* 8855 1
+ 70 1087
= 8949 8950
* 145 1
+ 316 59
= 8952 8953
all 8954
spec 80 5 976
spec 8955 433 8956
spec 8951 6508 8957
subst 8857 8892 8860 8948 8958
subst 8857 8860 8848 8889 8959
* 8853 123
* 8855 6846
= 8962 8949
refl 8961
law 8964
subst 8963 123 6508 8149 8965
* 1 6846
= 8850 8967
spec 6577 5 6578
refl 8849
law 8970
subst 8968 6984 8853 8969 8971
subst 8852 8961 8854 8966 8972
subst 8852 8854 8848 8960 8973
subst 8851 8849 8848 8974 8971
+ 3675 3439
+ 64 8976
+ 3397 8977
+ 6231 744
+ 3333 8979
+ 3407 8980
= 8981 1
+ 3397 8976
+ 64 8983
+ 3407 8979
+ 3333 8985
= 8986 7991
= 8985 1
+ 3397 3439
+ 3675 8989
+ 3407 744
+ 6231 8991
= 8992 8870
+ 3407 1
+ 1 3407
= 8994 8995
spec 15 3397 976
spec 8996 3439 8997
refl 8990
law 8999
subst 8993 8989 8846 8998 9000
+ 3407 8870
+ 6231 8994
= 9002 9003
+ 3516 8
+ 3516 1
+ 5 9006
= 9005 9007
all 9008
spec 34 3397 976
spec 9009 3675 9010
spec 9004 3439 9011
subst 8988 8990 8847 9001 9012
refl 8984
law 9014
subst 8987 8983 8847 9013 9015
+ 3407 7991
+ 3333 8994
= 9017 9018
spec 9009 64 9010
spec 9019 8976 9020
subst 8982 8984 8848 9016 9021
* 6984 1
+ 3439 9023
+ 3397 9024
+ 3407 8836
= 9026 8994
= 8836 1
+ 64 3675
+ 3439 9029
+ 3333 6231
+ 744 9031
= 9032 1
+ 3439 3675
+ 64 9034
+ 744 6231
+ 3333 9036
= 9037 7991
= 8171 8929
spec 15 3439 976
spec 9039 3675 9040
refl 9035
law 9042
subst 9038 9034 8976 9041 9043
spec 8173 3675 8180
subst 9033 9035 8977 9044 9045
= 8836 8171
= 8835 1
* 8853 1
* 8855 5
= 9050 1
+ 59 436
+ 69 1721
= 9053 1
+ 64 436
+ 3333 1721
= 9056 7991
refl 9055
law 9058
subst 9057 436 3675 8913 9059
= 9053 7222
refl 9052
law 9062
subst 9061 59 64 8933 9063
subst 9054 9055 9029 9060 9064
spec 8951 1 8957
subst 9051 9052 9029 9065 9066
= 8835 64
refl 9023
law 9069
subst 9068 6984 8853 8969 9070
subst 9048 9049 9029 9067 9071
refl 9024
law 9073
subst 9047 9023 9029 9072 9074
subst 9028 9030 8977 9046 9075
refl 9025
law 9077
subst 9027 9024 8977 9076 9078
+ 1 8836
= 8837 9080
+ 3659 9024
refl 9082
law 9083
subst 9081 3659 3397 8907 9084
subst 8845 9025 8978 9079 9085
subst 8845 8978 8848 9022 9086
subst 8845 8848 8849 8975 9087
subst 8839 123 17 8844 9088
subst 8828 6984 137 8834 9089
mp 8824 8825 9090
intro 9091
mp 8821 976 9092
intro 9093
gen 9094
mp 126 976 9095
intro 9096
dne 9097
mp 8815 976 9098
intro 9099
gen 9100
mp 141 976 9101
intro 9102
dne 9103
intro 9104
intro 9105
gen 9106
gen 9107
gen 9108
gen 9109
mp 168 8810 9110
intro 9111
+ 891 1
= 9113 143
imp 9114 89
all 9115
imp 9116 89
+ 889 1
= 9118 891
imp 9119 89
all 9120
imp 9121 89
+ 891 8
= 9123 143
spec 9120 8 976
+ 889 18
= 9126 6508
+ 8829 1
= 9126 9128
= 9126 1
+ 122 433
+ 5 9131
+ 1 9132
+ 6984 123
+ 8829 6846
= 1 9135
= 9135 1
+ 8853 6508
+ 8855 8057
= 9139 1
+ 1 9131
+ 5 9141
spec 32 9131 8752
+ 433 6508
+ 5 9144
+ 725 8057
+ 17 9146
= 9147 25
= 9146 1
+ 1 891
+ 5 889
= 9151 8
spec 6577 122 6578
refl 9150
law 9154
subst 9152 891 9131 9153 9155
+ 899 8
+ 5 2311
= 9157 9158
all 9159
spec 34 433 976
spec 9160 1 9161
spec 6467 122 9162
subst 9149 9150 9141 9156 9163
refl 9145
law 9165
subst 9148 9144 9141 9164 9166
+ 8855 1
+ 17 4956
= 9168 9169
spec 8763 433 8764
spec 9170 6508 9171
subst 9140 9145 9142 9167 9172
subst 9140 9142 9133 9143 9173
+ 8853 123
+ 8855 6846
= 9176 9168
refl 9175
law 9178
subst 9177 123 6508 8149 9179
+ 1 6846
= 9135 9181
refl 9134
law 9183
subst 9182 6984 8853 8969 9184
subst 9137 9175 9138 9180 9185
subst 9137 9138 9133 9174 9186
subst 9136 9134 9133 9187 9184
+ 9131 13
+ 137 725
+ 9190 6922
= 9191 1
+ 1 8853
+ 122 9193
+ 5 8855
+ 137 9195
= 9196 1
+ 122 8853
+ 1 9198
+ 137 8855
+ 5 9200
= 9201 8
+ 137 25
= 9203 8760
spec 8212 5 8213
spec 9204 433 9205
refl 9199
law 9207
subst 9202 9198 9132 9206 9208
spec 8208 8853 8214
subst 9197 9199 9133 9209 9210
+ 433 13
+ 122 9212
+ 725 6922
+ 137 9214
= 9215 138
= 9214 1
+ 1 6984
+ 5 8829
= 9219 8
refl 9218
law 9221
subst 9220 6984 8853 8969 9222
spec 6467 5 9162
subst 9217 9218 9193 9223 9224
refl 9213
law 9226
subst 9216 9212 9193 9225 9227
+ 9190 1
+ 137 4956
= 9229 9230
= 6985 8209
all 9232
spec 23 122 976
spec 9233 433 9234
spec 9231 13 9235
subst 9192 9213 9194 9228 9236
subst 9192 9194 9133 9211 9237
+ 9131 8
+ 9190 18
= 9240 9229
refl 9239
law 9242
subst 9241 8 13 6944 9243
+ 1 18
= 9126 9245
refl 9123
law 9247
subst 9246 891 9131 9153 9248
subst 9130 9239 9189 9244 9249
subst 9130 9189 9133 9238 9250
subst 9130 9133 9134 9188 9251
subst 9129 123 17 8844 9252
subst 9127 6984 137 8834 9253
mp 9124 9125 9254
intro 9255
mp 9122 976 9256
intro 9257
gen 9258
mp 126 976 9259
intro 9260
dne 9261
mp 9117 976 9262
intro 9263
gen 9264
mp 141 976 9265
intro 9266
dne 9267
intro 9268
intro 9269
gen 9270
gen 9271
gen 9272
gen 9273
mp 155 9112 9274
intro 9275
= 8206 17
spec 3163 8 976
+ 433 18
= 9279 1
= 9279 13
= 1 2429
refl 6846
law 9283
subst 9282 6846 122 976 9284
subst 2859 122 6846 9285 2861
+ 1 8057
+ 2429 5
= 1 9288
= 9288 1
+ 17 433
+ 9291 5
= 9292 1
+ 5 5087
spec 32 137 8752
+ 17 6984
= 9296 25
spec 6223 1 6224
refl 8207
law 9299
subst 9297 138 5087 9298 9300
+ 9291 1
+ 17 3037
= 9302 9303
spec 8763 137 8764
spec 9304 1 9305
subst 9293 8207 9294 9301 9306
subst 9293 9294 9287 9295 9307
= 9288 13
spec 6223 5 6224
refl 6974
law 9311
subst 9309 6846 8057 9310 9312
subst 9290 8784 9287 9308 9313
subst 9289 6974 9287 9314 9312
+ 137 13
+ 433 6922
= 9317 1
+ 5 2429
= 9319 8
refl 9181
law 9321
subst 9320 6846 8057 9310 9322
spec 6468 1 6469
spec 8211 5 9324
subst 9318 9181 9287 9323 9325
= 9279 3037
refl 8206
law 9328
subst 9327 8 13 6944 9329
subst 9280 9316 9287 9326 9330
subst 9280 9287 6974 9315 9331
subst 9281 6846 122 9286 9332
subst 9280 123 17 8844 9333
mp 9277 9278 9334
intro 9335
mp 3165 976 9336
intro 9337
gen 9338
mp 126 976 9339
intro 9340
dne 9341
mp 3118 976 9342
intro 9343
gen 9344
mp 126 976 9345
intro 9346
dne 9347
intro 9348
intro 9349
gen 9350
gen 9351
gen 9352
mp 136 9276 9353
intro 9354
= 6036 1
spec 116 0 976
= 2585 1
subst 9358 5 1 976 6038
mp 9356 9357 9359
intro 9360
intro 9361
gen 9362
gen 9363
mp 121 9355 9364
intro 9365
spec 110 1 976
mp 3 9367 4641
intro 9368
gen 9369
mp 113 9366 9370
intro 9371
= 7463 1
spec 105 0 976
mp 9373 9374 7467
intro 9375
gen 9376
mp 108 9372 9377
intro 9378
* 1 0
= 9380 0
spec 100 0 976
mul0 1
law 9383
mp 9381 9382 9384
intro 9385
gen 9386
mp 103 9379 9387
intro 9388
spec 95 1 976
spec 56 1 976
mp 56 9390 9391
intro 9392
gen 9393
mp 98 9389 9394
intro 9395
spec 90 51 976
mp 53 9397 8120
intro 9398
gen 9399
mp 93 9396 9400
intro 9401
* 69 203
* 17 231
= 9403 9404
imp 84 9405
all 9406
* 59 0
* 5 9380
= 9408 9409
ind 84
* 69 0
= 9412 1
= 3068 70
= 1 5606
refl 9380
law 9416
subst 9415 9380 0 9384 9417
refl 5606
law 9419
subst 9414 0 9380 9418 9420
= 1 3068
mul0 5
law 9423
subst 9422 5606 0 9424 9420
subst 2698 5606 9409 9421 9425
mul0 59
law 9427
subst 9413 0 9409 9426 9428
mp 9410 9411 9429
* 536 6
= 9431 1
+ 82 69
* 536 5
+ 9434 536
= 9435 1
+ 83 69
* 122 69
+ 9438 536
= 9439 1
+ 59 5
* 17 9441
+ 69 17
* 122 9443
= 9444 316
= 1 8031
mulS 5 1
law 9447
refl 231
law 9449
subst 9446 231 9441 9448 9450
refl 9442
law 9452
subst 9445 9441 231 9451 9453
= 1 9444
* 122 295
+ 9438 316
= 9456 9457
spec 1535 59 1536
spec 9458 5 9459
subst 9455 9442 9437 9460 9453
subst 9440 9442 9404 9454 9461
+ 1 536
= 9435 9463
refl 9433
law 9465
subst 9464 82 83 976 9466
subst 9436 9437 9404 9462 9467
mulS 69 1
law 9469
subst 9432 9433 9404 9468 9470
intro 9471
gen 9472
mp 9407 9430 9473
gen 9474
gen 9475
mp 87 9402 9476
intro 9477
* 873 5
= 9479 1
* 1 18
* 5 873
= 9482 1
+ 1641 64
+ 3439 3333
= 9485 1
+ 70 64
+ 158 3333
= 9488 3014
spec 66 1 976
spec 65 5 9490
refl 9487
law 9492
subst 9489 64 59 9491 9493
= 9485 8118
spec 65 17 9490
refl 9484
law 9497
subst 9495 1641 70 9496 9498
subst 9486 9487 77 9494 9499
* 5 123
+ 3439 59
= 9501 9502
spec 73 17 8127
spec 9503 5 9504
subst 9483 9484 77 9500 9505
* 873 1
* 1 873
= 9507 9508
spec 66 18 976
spec 9509 1 9510
subst 9480 9481 77 9506 9511
gen 9512
gen 9513
gen 9514
mp 81 9478 9515
intro 9516
* 17 8269
+ 69 230
= 9518 9519
imp 72 9520
all 9521
* 5 7463
+ 59 5606
= 9523 9524
ind 72
* 17 6036
= 9527 1
= 69 1
+ 59 0
+ 69 0
= 9531 295
refl 9530
law 9533
subst 9532 0 5606 9425 9534
= 1 9531
add0 59
law 9537
subst 9536 9530 59 9538 9534
subst 9529 9530 9524 9535 9539
= 9527 70
refl 9523
law 9542
subst 9541 7463 1 7467 9543
subst 9528 59 9524 9540 9544
mp 9525 9526 9545
* 122 8284
= 9547 1
* 17 9
* 122 8282
= 9550 1
+ 68 17
* 122 18
+ 9553 122
= 9554 1
+ 71 17
+ 536 158
+ 9557 122
= 9558 1
+ 70 17
+ 69 9560
+ 158 122
+ 536 9562
= 9563 537
mulS 17 1
law 9565
subst 7946 230 9560 9566 7948
refl 9561
law 9568
subst 9564 9560 230 9567 9569
+ 9557 1
+ 536 3014
= 9571 9572
+ 4700 1
+ 594 8
= 9574 9575
all 9576
spec 23 69 976
spec 9577 70 9578
spec 9573 17 9579
subst 9559 9561 9519 9570 9580
= 9554 6508
refl 9552
law 9583
subst 9582 68 71 976 9584
subst 9555 9556 9519 9581 9585
mulS 17 8
law 9587
subst 9551 9552 9519 9586 9588
= 9547 316
refl 9518
law 9591
subst 9590 8269 9 8287 9592
subst 9548 9549 9519 9589 9593
intro 9594
gen 9595
mp 9522 9546 9596
gen 9597
gen 9598
mp 75 9517 9599
intro 9600
* 203 5
= 231 9602
imp 65 9603
all 9604
= 9380 48
ind 65
= 5606 1
subst 2999 48 0 2997 3001
subst 9608 0 48 9609 9384
mp 9606 9607 9610
= 8031 1
= 9443 1
+ 64 5
* 6 17
= 1 9615
spec 62 1 976
spec 61 5 9617
refl 9602
law 9619
subst 9616 9602 9614 9618 9620
= 9443 42
refl 9441
law 9623
subst 9622 59 64 976 9624
subst 9613 9614 9602 9621 9625
subst 9612 9441 9602 9626 9448
intro 9627
gen 9628
mp 9605 9611 9629
gen 9630
mp 67 9601 9631
intro 9632
* 6 203
+ 231 203
= 9634 9635
imp 61 9636
all 9637
+ 9380 0
= 7712 9639
ind 61
= 7716 1
+ 5606 0
= 1 9643
add0 9380
law 9645
refl 9639
law 9647
subst 9644 9639 9380 9646 9648
subst 2698 9380 9639 9649 9418
subst 9642 0 9639 9650 7720
mp 9640 9641 9651
* 178 6
= 9653 1
+ 4986 178
= 9655 1
+ 60 6
+ 69 5
+ 9658 178
= 9659 1
+ 60 5
s 9661
+ 9658 17
s 9663
= 9664 1
+ 9441 1
s 9666
+ 9443 5
s 9668
= 9669 1
+ 9441 203
+ 9443 6
= 9672 8553
refl 9671
law 9674
subst 9673 9441 231 9451 9675
= 1 9672
addS 9441 1
law 9678
subst 9677 9671 9667 9679 9675
subst 9670 9671 9635 9676 9680
= 9664 203
+ 9658 1
+ 295 5
= 9683 9684
+ 4632 1
+ 537 5
= 9686 9687
all 9688
spec 29 59 976
spec 9689 1 9690
spec 9685 5 9691
refl 9662
law 9693
subst 9682 9661 9666 9692 9694
subst 9665 9667 9635 9681 9695
addS 60 5
law 9697
subst 9660 9662 9635 9696 9698
= 9655 8557
subst 9700 58 60 976 7847
subst 9656 9657 9635 9699 9701
mulS 6 1
law 9703
subst 9654 7845 9635 9702 9704
intro 9705
gen 9706
mp 9638 9652 9707
gen 9708
mp 63 9633 9709
intro 9710
* 51 203
= 9712 203
imp 56 9713
all 9714
* 51 0
= 9716 0
ind 56
mul0 51
law 9719
mp 9717 9718 9720
* 51 6
= 9722 1
+ 55 51
* 51 5
+ 9725 51
= 9726 1
+ 55 0
s 9728
+ 9725 0
s 9730
= 9731 1
s 55
s 9725
= 9734 203
refl 9733
law 9736
subst 9735 55 1 976 9737
= 9731 203
add0 55
law 9740
refl 9729
law 9742
subst 9739 9728 55 9741 9743
subst 9732 9733 203 9738 9744
addS 55 0
law 9746
subst 9727 9729 203 9745 9747
mulS 51 1
law 9749
subst 9723 9724 203 9748 9750
intro 9751
gen 9752
mp 9715 9721 9753
mp 57 9711 9754
intro 9755
= 3122 1
+ 9380 1
+ 5606 5
= 9759 1
= 9759 13
refl 9758
law 9762
subst 9761 9380 0 9384 9763
subst 9760 2 1 4641 9764
mulS 1 0
law 9766
subst 9757 9758 1 9765 9767
gen 9768
mp 54 9756 9769
intro 9770
* 0 203
= 9772 0
imp 49 9773
all 9774
* 0 0
= 9776 0
ind 49
mul0 0
law 9779
mp 9777 9778 9780
* 0 6
= 9782 1
+ 48 0
+ 2998 0
= 9785 1
add0 48
law 9787
subst 9786 48 0 976 9788
mulS 0 1
law 9790
subst 9783 9784 0 9789 9791
intro 9792
gen 9793
mp 9775 9781 9794
mp 50 9771 9795
intro 9796
= 123 25
imp 9798 7955
= 138 8
imp 9800 4719
all 9801
spec 40 17 976
spec 9802 5 9803
spec 9799 1 9804
= 145 1
= 6476 1
spec 14 5 7457
subst 9807 13 8 9808 976
subst 9806 42 8 9809 6511
mp 36 9805 9810
intro 9811
gen 9812
gen 9813
gen 9814
mp 47 9797 9815
intro 9816
+ 17 203
= 9818 8269
imp 9819 37
imp 38 9820
all 9821
= 6036 7463
imp 9823 114
ind 38
subst 9358 7463 1 7467 976
subst 610 6036 1 9826 8571
intro 9827
mp 9824 9825 9828
= 8634 9
inj 25 8
law 9831
+ 122 6
= 9833 1
subst 9834 8269 9 8287 976
= 1 9833
addS 17 1
law 9837
refl 9818
law 9839
subst 9836 9818 8634 9838 9840
subst 8637 9818 9 9835 9841
mp 9830 9832 9842
mp 36 976 9843
intro 9844
intro 9845
gen 9846
mp 9822 9829 9847
gen 9848
gen 9849
mp 41 9817 9850
intro 9851
+ 122 18
= 9853 1
+ 873 5
= 9855 1
+ 6922 1
+ 7033 1
+ 17 123
= 9858 9859
spec 8763 17 8764
spec 9860 1 9861
= 9855 13
spec 6509 5 6510
refl 19
law 9865
subst 9863 18 6922 9864 9866
subst 9856 9857 31 9862 9867
= 1 9855
+ 873 1
+ 122 25
= 9870 9871
= 6974 8206
all 9873
spec 23 17 976
spec 9874 5 9875
spec 9872 1 9876
subst 9869 19 20 9877 9866
subst 9854 19 31 9868 9878
gen 9879
gen 9880
gen 9881
mp 35 9852 9882
intro 9883
+ 17 13
+ 145 17
= 1 9886
spec 9874 1 9875
spec 8762 5 9888
refl 26
law 9890
subst 9887 26 9885 9889 9891
= 9853 123
refl 20
law 9894
subst 9893 8 13 6944 9895
subst 9854 9885 26 9892 9896
subst 9856 20 26 9897 9877
gen 9898
gen 9899
gen 9900
mp 30 9884 9901
intro 9902
+ 18 203
+ 17 8269
= 9904 9905
imp 21 9906
all 9907
+ 8 0
+ 5 7463
= 9909 9910
ind 21
+ 18 0
= 9913 1
= 18 25
= 1 6036
refl 7463
law 9917
subst 9916 7463 1 7467 9918
refl 8
law 9920
subst 9915 1 7463 9919 9921
add0 8
law 9923
subst 9914 8 9910 9922 9924
mp 9911 9912 9925
+ 873 6
= 9927 1
s 19
s 9855
= 9930 1
s 20
s 9853
= 9933 1
+ 17 9
+ 122 8282
= 9936 123
refl 9935
law 9938
subst 9937 9 8269 8290 9939
= 1 9936
addS 17 8
law 9942
subst 9941 9935 9932 9943 9939
subst 9934 9935 9905 9940 9944
= 9930 203
refl 9929
law 9947
subst 9946 19 20 976 9948
subst 9931 9932 9905 9945 9949
addS 18 1
law 9951
subst 9928 9929 9905 9950 9952
intro 9953
gen 9954
mp 9908 9926 9955
gen 9956
gen 9957
mp 24 9903 9958
intro 9959
+ 203 5
= 8269 9961
imp 14 9962
all 9963
= 7463 2
ind 14
= 1 2618
refl 2
law 9968
subst 9967 2 1 4641 9969
subst 9356 1 2 9970 7467
mp 9965 9966 9971
s 13
+ 6 17
= 1 9974
spec 11 1 976
spec 10 5 9976
refl 9961
law 9978
subst 9975 9961 9973 9977 9979
= 8282 203
refl 9
law 9982
subst 9981 8 13 976 9983
subst 8283 9973 9961 9980 9984
subst 8565 9 9961 9985 8287
intro 9986
gen 9987
mp 9964 9972 9988
gen 9989
mp 16 9960 9990
intro 9991
+ 6 203
s 8269
= 9993 9994
imp 10 9995
all 9996
+ 203 0
= 9998 7464
ind 10
+ 6 0
= 10001 1
subst 8506 1 7463 9919 8528
add0 203
law 10004
subst 10002 203 7464 10003 10005
mp 9999 10000 10006
+ 178 6
= 10008 1
s 7
s 8566
= 10011 1
s 9
s 8282
= 10014 203
refl 10013
law 10016
subst 10015 9 8269 8290 10017
= 10011 203
refl 10010
law 10020
subst 10019 7 9 976 10021
subst 10012 10013 9994 10018 10022
addS 6 1
law 10024
subst 10009 10010 9994 10023 10025
intro 10026
gen 10027
mp 9997 10007 10028
gen 10029
mp 12 9992 10030
intro 10031
+ 0 203
= 10033 203
imp 3 10034
all 10035
+ 0 0
= 10037 0
ind 3
add0 0
law 10040
mp 10038 10039 10041
+ 0 6
= 10043 1
s 2
s 2618
= 10046 203
refl 10045
law 10048
subst 10047 2 1 976 10049
addS 0 1
law 10051
subst 10044 10045 203 10050 10052
intro 10053
gen 10054
mp 10036 10042 10055
mp 4 10032 10056"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 14 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n0 + n1)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n6) → False)) → False) → (n11 = (Nat.succ 0))))) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n2 + n3)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n7) → False)) → False) → (n11 = (Nat.succ 0))))) → (((((∀ n11 : Nat, (((n8 * n11) = n6) → False)) → False) → (((((∀ n11 : Nat, (((n8 * n11) = n7) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n6) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n0 + n1))) → ((∃ n12 : Nat, ((n11 * n12) = n6)) → (n11 = (Nat.succ 0))))) → ((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n2 + n3))) → ((∃ n12 : Nat, ((n11 * n12) = n7)) → (n11 = (Nat.succ 0))))) → (((∃ n11 : Nat, ((n8 * n11) = n6)) ∧ ((∃ n11 : Nat, ((n8 * n11) = n7)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n6)) → ((∃ n12 : Nat, ((n11 * n12) = n7)) → (∃ n12 : Nat, ((n11 * n12) = n8))))))) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) :=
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
