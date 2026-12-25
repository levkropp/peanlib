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
v n1
* 0 1
z
= 2 3
v n0
* 1 5
v n3
+ 7 0
= 6 8
bot
imp 9 10
all 11
imp 12 10
= 6 7
imp 14 10
all 15
imp 16 10
= 6 0
imp 18 10
all 19
imp 20 10
imp 21 10
imp 17 22
imp 23 10
imp 13 24
imp 4 25
all 26
all 27
all 28"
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
* 51 1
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
= 7 5
imp 132 80
all 133
imp 134 80
imp 135 80
all 136
s 17
+ 138 1
= 139 5
imp 140 80
all 141
imp 142 80
imp 90 80
imp 143 144
all 145
all 146
= 1 0
imp 148 80
s 1
= 5 150
imp 151 80
all 152
imp 153 80
imp 149 154
all 155
imp 144 143
imp 94 157
all 158
all 159
+ 51 1
= 161 17
imp 162 80
all 163
imp 164 80
= 161 5
imp 166 80
all 167
imp 168 80
= 161 66
imp 170 80
all 171
imp 172 80
imp 169 173
imp 165 174
all 175
all 176
= 5 0
imp 178 80
imp 179 148
imp 79 180
all 181
all 182
= 17 0
imp 184 80
= 56 98
imp 186 80
all 187
imp 188 80
= 56 17
imp 190 80
all 191
imp 192 80
imp 193 80
imp 189 194
imp 195 80
hyp
= 67 5
imp 198 80
all 199
imp 200 80
+ 98 17
= 202 1
+ 17 0
add0 17
law 205
= 202 99
refl 18
law 208
subst 207 5 0 197 209
subst 203 204 17 206 210
subst 201 18 17 211 197
mp 189 197 212
= 1 17
refl 5
law 215
subst 214 5 0 197 216
spec 83 1 197
subst 201 0 5 217 218
mp 193 213 219
intro 220
intro 221
= 66 0
* 98 1
= 224 0
= 98 0
imp 226 80
imp 227 148
imp 225 228
spec 182 17 197
spec 229 5 230
mp 223 231 197
mp 185 232 197
mp 178 222 233
mp 196 197 234
intro 235
= 1 98
refl 17
law 238
subst 237 17 0 197 239
subst 201 0 17 240 218
mp 189 197 241
+ 0 5
spec 3 5 197
= 202 42
subst 245 17 0 197 209
subst 203 243 5 244 246
subst 201 18 5 247 197
mp 193 242 248
intro 249
mp 196 197 250
intro 251
mp 185 236 252
intro 253
dne 254
intro 255
intro 256
gen 257
gen 258
gen 259
intro 260
= 0 56
= 0 1
imp 263 80
imp 169 264
spec 146 0 197
spec 265 56 266
= 161 98
imp 268 80
all 269
imp 270 80
= 161 121
imp 272 80
all 273
imp 274 80
imp 169 275
imp 271 276
spec 176 5 197
spec 277 1 278
= 0 5
imp 280 80
= 2 17
imp 282 80
all 283
imp 284 80
imp 264 169
imp 88 286
spec 159 0 197
spec 287 5 288
spec 88 5 197
mp 285 289 290
refl 0
law 292
subst 148 0 5 197 293
mp 178 197 294
intro 295
mp 281 291 296
mp 165 279 297
spec 287 1 288
spec 88 1 197
mp 88 299 300
subst 148 0 1 197 293
mp 148 197 302
intro 303
mp 264 301 304
mp 169 298 305
mp 173 267 306
= 1 66
refl 56
law 309
subst 308 56 0 197 310
mp 262 307 311
intro 312
dne 313
mp 148 197 314
intro 315
mp 148 197 197
intro 317
mp 149 316 318
intro 319
dne 320
intro 321
intro 322
gen 323
gen 324
mp 183 261 325
intro 326
* 51 51
+ 328 1
= 329 66
imp 330 80
all 331
imp 332 80
= 161 328
imp 334 80
all 335
imp 336 80
= 329 5
imp 338 80
all 339
imp 340 80
imp 341 169
imp 337 342
imp 94 169
imp 165 344
all 345
spec 111 51 197
spec 346 328 347
spec 343 56 348
= 51 328
= 51 1
imp 351 169
spec 96 51 197
spec 352 328 353
= 1 328
spec 53 51 197
refl 328
law 357
subst 355 328 51 356 358
mp 350 354 359
mp 337 349 360
= 329 121
imp 362 80
all 363
imp 364 80
imp 169 365
imp 271 366
= 161 113
imp 368 80
all 369
imp 370 80
* 51 17
+ 372 1
* 113 5
= 373 374
imp 375 80
all 376
imp 377 80
imp 94 378
imp 371 379
all 380
= 373 121
imp 382 80
all 383
imp 384 80
imp 94 385
imp 271 386
all 387
all 388
spec 130 51 197
spec 389 5 390
spec 381 51 391
spec 367 1 392
mp 165 393 197
mp 169 394 197
mp 333 361 395
intro 396
intro 397
gen 398
gen 399
mp 177 327 400
intro 401
s 98
+ 403 1
= 404 17
imp 405 80
all 406
imp 407 80
spec 155 1 197
mp 149 409 197
s 113
+ 411 1
= 412 98
imp 413 80
all 414
imp 415 80
spec 414 1 197
+ 411 5
= 418 1
+ 98 5
+ 113 17
= 1 421
refl 420
law 423
subst 422 420 17 197 424
subst 237 17 420 425 239
= 418 114
subst 214 5 150 197 216
+ 1 98
+ 51 429
+ 98 150
+ 113 6
= 1 432
= 432 1
+ 98 161
+ 51 5
+ 113 436
= 437 1
+ 51 99
+ 113 5
+ 51 440
= 441 161
+ 1 113
= 114 443
spec 15 98 197
spec 444 1 445
refl 439
law 447
subst 442 99 429 446 448
+ 113 161
+ 51 114
= 450 451
v n5
+ 453 8
+ 453 1
+ 5 455
= 454 456
all 457
spec 34 98 197
spec 458 51 459
spec 452 1 460
subst 438 439 430 449 461
= 432 114
= 6 1
+ 1 51
spec 15 1 197
spec 14 51 466
+ 5 51
= 1 468
= 468 1
+ 1 0
s 471
+ 5 0
s 473
= 474 150
add0 1
law 476
refl 472
law 478
subst 475 471 1 477 479
addS 1 0
law 481
subst 470 472 150 480 482
refl 465
law 484
subst 469 465 150 483 485
subst 464 465 161 467 486
refl 431
law 488
subst 463 150 161 487 489
subst 434 435 430 462 490
subst 433 431 430 491 489
+ 51 98
+ 493 1
+ 51 113
+ 495 5
= 496 1
+ 495 1
= 498 451
+ 436 1
+ 51 8
= 500 501
all 502
spec 23 51 197
spec 503 98 504
spec 499 1 505
subst 497 439 430 449 506
= 418 13
= 411 1
+ 98 51
spec 444 51 445
+ 113 51
= 1 512
= 512 1
+ 98 0
s 515
+ 113 0
s 517
= 518 150
add0 98
law 520
refl 516
law 522
subst 519 515 98 521 523
addS 98 0
law 525
subst 514 516 403 524 526
refl 510
law 528
subst 513 510 403 527 529
subst 509 510 493 511 530
refl 404
law 532
subst 508 403 493 531 533
subst 419 494 430 507 534
subst 419 430 431 492 535
subst 427 150 5 428 536
subst 419 420 17 426 537
mp 405 417 538
intro 539
mp 416 197 540
intro 541
gen 542
mp 153 410 543
intro 544
dne 545
mp 408 197 546
intro 547
= 98 1
= 98 99
= 1 5
refl 1
law 552
subst 551 1 0 197 553
= 1 515
refl 204
law 556
subst 555 204 17 206 557
subst 550 0 1 554 558
subst 549 25 5 197 559
mp 37 197 560
intro 561
dne 562
mp 408 197 563
intro 564
mp 149 548 565
intro 566
dne 567
mp 408 197 568
intro 569
gen 570
mp 93 197 571
intro 572
dne 573
intro 574
intro 575
gen 576
gen 577
mp 160 402 578
intro 579
= 150 0
imp 581 80
= 6 150
imp 583 80
all 584
imp 585 80
imp 582 586
imp 155 587
all 588
= 0 0
imp 590 80
= 0 150
imp 592 80
all 593
imp 594 80
imp 591 595
ind 155
mp 590 197 293
intro 598
dne 599
intro 600
mp 596 597 601
= 150 150
spec 584 1 197
refl 150
law 605
mp 603 604 606
intro 607
intro 608
intro 609
gen 610
mp 589 602 611
mp 156 580 612
intro 613
= 139 17
imp 615 80
all 616
imp 617 80
spec 136 5 197
= 8 17
imp 620 80
all 621
imp 622 80
= 404 5
imp 624 80
all 625
imp 626 80
imp 94 627
imp 408 628
= 412 17
imp 630 80
all 631
imp 632 80
= 412 5
imp 634 80
all 635
imp 636 80
imp 94 637
imp 633 638
all 639
spec 111 6 197
spec 640 1 641
spec 629 5 642
mp 143 643 197
spec 96 1 197
spec 95 5 645
subst 214 5 1 197 216
mp 551 646 647
mp 623 644 648
mp 618 619 649
intro 650
intro 651
gen 652
gen 653
mp 147 614 654
intro 655
nz 1
law 657
+ 5 150
= 659 473
+ 1 6
= 661 471
= 6 0
imp 662 663
+ 1 138
= 665 13
= 138 5
imp 666 667
all 668
spec 46 150 197
spec 669 0 670
spec 664 5 671
+ 17 6
= 673 1
+ 138 5
= 675 1
= 1 204
add0 5
law 678
refl 473
law 680
subst 677 473 5 679 681
subst 676 5 473 682 197
+ 51 13
= 1 675
+ 51 17
+ 686 5
= 687 1
+ 51 18
= 689 161
= 25 42
spec 15 5 197
spec 691 1 692
refl 501
law 694
subst 690 8 13 693 695
+ 686 1
+ 51 25
= 697 698
spec 503 5 504
spec 699 1 700
subst 688 501 684 696 701
= 675 13
= 138 1
spec 691 51 692
+ 17 51
= 1 706
= 706 1
s 204
= 709 150
refl 474
law 711
subst 710 473 5 679 712
addS 5 0
law 714
subst 708 474 6 713 715
refl 468
law 717
subst 707 468 6 716 718
subst 704 468 436 705 719
refl 7
law 721
subst 703 6 436 720 722
subst 676 500 684 702 723
subst 685 7 684 724 722
+ 5 161
+ 17 436
= 727 1
+ 17 161
= 729 698
+ 98 8
+ 5 99
= 731 732
all 733
spec 34 5 197
spec 734 51 735
spec 730 1 736
subst 728 501 684 696 737
= 673 25
refl 659
law 740
subst 739 150 161 487 741
subst 674 726 684 738 742
subst 674 684 7 725 743
subst 674 7 473 683 744
mp 660 672 745
mp 581 658 746
mp 80 197 747
intro 748
gen 749
mp 134 197 750
intro 751
dne 752
intro 753
gen 754
mp 137 656 755
intro 756
* 453 98
+ 758 1
= 759 119
imp 760 80
all 761
imp 762 80
v n6
* 764 113
+ 765 1
= 766 758
imp 767 80
all 768
imp 769 80
* 5 98
* 113 1
+ 771 772
+ 758 773
= 774 119
spec 768 773 197
* 17 113
+ 777 61
+ 765 778
* 1 98
= 779 780
+ 453 5
= 1 453
+ 764 17
= 1 784
refl 782
law 786
subst 785 782 113 197 787
refl 113
law 789
subst 783 113 782 788 790
* 784 5
+ 777 792
+ 765 793
* 784 1
= 794 795
= 1 440
refl 99
law 798
subst 797 99 17 197 799
subst 237 17 99 800 239
= 794 1
* 1 453
* 98 453
+ 771 804
+ 803 805
+ 61 806
* 782 99
* 784 440
= 1 809
= 809 1
+ 5 453
* 812 429
+ 17 764
+ 5 113
* 814 815
= 816 1
+ 61 771
+ 803 804
+ 818 819
* 5 17
+ 821 777
* 5 764
* 113 764
+ 823 824
+ 822 825
= 826 1
+ 771 819
+ 61 828
+ 777 825
+ 821 830
+ 821 1
= 831 832
+ 823 1
+ 777 834
+ 777 1
+ 823 836
= 835 837
+ 804 8
+ 804 1
+ 5 840
= 839 841
all 842
spec 34 771 197
spec 843 803 844
spec 838 804 845
refl 829
law 847
subst 833 828 806 846 848
+ 822 1
+ 821 836
= 850 851
* 17 98
+ 853 5
+ 854 1
+ 853 8
= 855 856
all 857
spec 23 61 197
spec 858 771 859
spec 852 819 860
subst 827 829 807 849 861
* 5 429
* 453 429
+ 863 864
* 17 815
* 764 815
+ 866 867
= 868 1
+ 818 864
+ 822 867
= 871 850
= 867 1
* 453 1
+ 874 758
* 764 5
+ 876 765
= 877 1
+ 803 758
+ 823 765
= 880 834
* 764 1
* 1 764
= 882 883
spec 63 453 197
spec 884 98 885
refl 879
law 887
subst 881 758 804 886 888
+ 1 765
= 877 890
spec 884 1 885
refl 875
law 893
subst 891 874 803 892 894
subst 878 879 819 889 895
* 764 8
+ 876 882
= 897 898
v n7
* 900 8
* 900 5
* 900 1
+ 902 903
= 901 904
all 905
spec 71 453 197
spec 906 1 907
spec 899 98 908
subst 873 875 819 896 909
refl 870
law 911
subst 872 864 819 910 912
+ 1 867
= 868 914
= 866 1
+ 56 771
+ 66 777
+ 1 777
= 918 919
* 1 17
= 67 921
spec 63 5 197
spec 922 1 923
refl 917
law 925
subst 920 56 61 924 926
* 98 8
+ 121 224
= 928 929
all 930
spec 71 5 197
spec 931 1 932
spec 69 98 933
subst 916 917 818 927 934
refl 865
law 936
subst 915 863 818 935 937
subst 869 870 820 913 938
* 814 1
+ 67 882
= 940 941
* 420 1
+ 224 56
= 943 944
all 945
spec 77 5 197
spec 946 453 947
spec 942 429 948
subst 817 865 820 939 949
subst 817 820 807 862 950
* 812 99
* 814 440
= 953 940
refl 952
law 955
subst 954 99 429 446 956
* 1 440
= 809 958
+ 764 1
+ 1 764
= 960 961
spec 15 453 197
spec 962 5 963
refl 808
law 965
subst 959 782 812 964 966
subst 811 952 813 957 967
subst 811 813 807 951 968
subst 810 808 807 969 966
+ 803 771
+ 61 971
+ 804 972
+ 823 777
+ 821 974
+ 824 975
= 976 1
+ 804 971
+ 61 978
+ 824 974
+ 821 980
= 981 832
= 980 1
+ 804 771
+ 803 984
+ 824 777
+ 823 986
= 987 834
+ 824 1
+ 1 824
= 989 990
spec 15 804 197
spec 991 771 992
refl 985
law 994
subst 988 984 805 993 995
+ 824 834
+ 823 989
= 997 998
* 453 900
+ 1000 8
+ 1000 1
+ 5 1002
= 1001 1003
all 1004
spec 34 804 197
spec 1005 803 1006
spec 999 771 1007
subst 983 985 806 996 1008
refl 979
law 1010
subst 982 978 806 1009 1011
+ 824 832
+ 821 989
= 1013 1014
spec 1005 61 1006
spec 1015 971 1016
subst 977 979 807 1012 1017
* 782 1
+ 771 1019
+ 804 1020
+ 824 793
= 1022 989
= 793 1
+ 61 803
+ 771 1025
+ 821 823
+ 777 1027
= 1028 1
+ 771 803
+ 61 1030
+ 777 823
+ 821 1032
= 1033 832
= 836 919
spec 15 771 197
spec 1035 803 1036
refl 1031
law 1038
subst 1034 1030 971 1037 1039
+ 777 832
= 1041 851
spec 843 61 844
spec 1042 803 1043
subst 1029 1031 972 1040 1044
= 793 836
= 792 1
* 812 1
* 814 5
= 1049 1
+ 56 874
+ 66 876
= 1052 1
+ 61 874
+ 821 876
= 1055 832
refl 1054
law 1057
subst 1056 874 803 892 1058
+ 1 876
= 1052 1060
refl 1051
law 1062
subst 1061 56 61 924 1063
subst 1053 1054 1025 1059 1064
spec 942 1 948
subst 1050 1051 1025 1065 1066
= 792 61
refl 1019
law 1069
subst 1068 782 812 964 1070
subst 1047 1048 1025 1067 1071
refl 1020
law 1073
subst 1046 1019 1025 1072 1074
subst 1024 1026 972 1045 1075
refl 1021
law 1077
subst 1023 1020 972 1076 1078
+ 1 793
= 794 1080
+ 758 1020
refl 1082
law 1083
subst 1081 758 804 886 1084
subst 802 1021 973 1079 1085
subst 802 973 807 1018 1086
subst 802 807 808 970 1087
subst 796 99 17 801 1088
subst 781 782 113 791 1089
mp 775 776 1090
intro 1091
mp 770 197 1092
intro 1093
gen 1094
mp 102 197 1095
intro 1096
dne 1097
mp 763 197 1098
intro 1099
gen 1100
mp 117 197 1101
intro 1102
dne 1103
intro 1104
intro 1105
gen 1106
gen 1107
gen 1108
gen 1109
mp 131 757 1110
intro 1111
= 114 17
imp 1113 80
all 1114
imp 1115 80
= 455 98
imp 1117 80
all 1118
imp 1119 80
+ 113 8
= 1121 17
spec 1118 8 197
+ 453 18
= 1124 1
= 1124 13
= 1 113
+ 453 17
= 1 1128
refl 440
law 1130
subst 1129 440 98 197 1131
refl 98
law 1133
subst 1127 98 440 1132 1134
+ 1 815
+ 440 1
+ 1128 5
= 1 1138
= 1138 1
+ 815 1
+ 17 453
+ 1142 5
= 1143 1
+ 5 443
spec 734 1 735
spec 32 113 1146
+ 5 114
+ 17 782
= 1149 25
+ 1 453
= 455 1151
spec 15 113 197
spec 1152 1 1153
refl 1148
law 1155
subst 1150 114 443 1154 1156
+ 1142 1
+ 17 455
= 1158 1159
+ 420 1
= 1161 731
all 1162
spec 23 5 197
spec 1163 113 1164
spec 1160 1 1165
subst 1144 1148 1145 1157 1166
subst 1144 1145 1136 1147 1167
= 1138 13
spec 1152 5 1153
refl 1137
law 1171
subst 1169 440 815 1170 1172
subst 1140 1141 1136 1168 1173
subst 1139 1137 1136 1174 1172
+ 113 13
+ 5 17
+ 453 1177
= 1178 1
+ 1 440
+ 5 1128
= 1181 8
refl 1180
law 1183
subst 1182 440 815 1170 1184
+ 764 8
+ 5 960
= 1186 1187
all 1188
spec 34 113 197
spec 1189 1 1190
spec 457 5 1191
subst 1179 1180 1136 1185 1192
= 1124 455
refl 1121
law 1195
subst 1194 8 13 693 1196
subst 1125 1176 1136 1193 1197
subst 1125 1136 1137 1175 1198
subst 1126 440 98 1135 1199
subst 1125 99 17 801 1200
mp 1122 1123 1201
intro 1202
mp 1120 197 1203
intro 1204
gen 1205
mp 102 197 1206
intro 1207
dne 1208
mp 1116 197 1209
intro 1210
gen 1211
mp 102 197 1212
intro 1213
dne 1214
intro 1215
intro 1216
gen 1217
gen 1218
gen 1219
mp 112 1112 1220
intro 1221
= 473 1
spec 92 0 197
= 204 1
subst 1225 5 1 197 679
mp 1223 1224 1226
intro 1227
intro 1228
gen 1229
gen 1230
mp 97 1222 1231
intro 1232
spec 86 1 197
spec 3 1 197
mp 3 1234 1235
intro 1236
gen 1237
mp 89 1233 1238
intro 1239
* 1 0
= 1241 0
spec 81 0 197
mul0 1
law 1244
mp 1242 1243 1245
intro 1246
gen 1247
mp 84 1240 1248
intro 1249
* 202 5
= 1251 1
* 1 18
* 5 202
= 1254 1
+ 921 61
+ 771 821
= 1257 1
+ 67 61
+ 121 821
+ 121 1
= 1260 1261
spec 63 1 197
spec 62 5 1263
refl 1259
law 1265
subst 1262 61 56 1264 1266
+ 1 821
= 1257 1268
spec 62 17 1263
refl 1256
law 1271
subst 1269 921 67 1270 1272
subst 1258 1259 74 1267 1273
* 5 99
+ 771 56
= 1275 1276
spec 71 1 197
spec 70 17 1278
spec 1277 5 1279
subst 1255 1256 74 1274 1280
* 202 1
* 1 202
= 1282 1283
spec 63 18 197
spec 1284 1 1285
subst 1252 1253 74 1281 1286
gen 1287
gen 1288
gen 1289
mp 78 1250 1290
intro 1291
* 17 659
* 17 150
+ 66 1294
= 1293 1295
imp 69 1296
all 1297
* 5 471
* 5 0
+ 56 1300
= 1299 1301
ind 69
* 17 473
= 1304 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1308 1309
* 17 0
= 1 1311
mul0 5
law 1313
refl 1300
law 1315
subst 1312 1300 0 1314 1316
refl 1307
law 1318
subst 1310 0 1300 1317 1319
= 1 1308
add0 56
law 1322
subst 1321 1307 56 1323 1319
subst 1306 1307 1301 1320 1324
= 1304 67
refl 1299
law 1327
subst 1326 471 1 477 1328
subst 1305 56 1301 1325 1329
mp 1302 1303 1330
* 98 673
= 1332 1
* 17 9
s 18
* 98 1335
= 1336 1
+ 65 17
* 98 18
+ 1339 98
= 1340 1
+ 68 17
* 98 17
+ 1343 121
+ 1344 98
= 1345 1
+ 67 17
+ 66 1347
+ 121 98
+ 1343 1349
+ 1343 1
= 1350 1351
* 98 6
= 1 1353
mulS 17 1
law 1355
refl 1294
law 1357
subst 1354 1294 1347 1356 1358
refl 1348
law 1360
subst 1352 1347 1294 1359 1361
+ 1344 1
+ 1343 1261
= 1363 1364
* 113 98
+ 1366 5
+ 1367 1
+ 1366 8
= 1368 1369
all 1370
spec 23 66 197
spec 1371 67 1372
spec 1365 17 1373
subst 1346 1348 1295 1362 1374
= 1340 429
refl 1338
law 1377
subst 1376 65 68 197 1378
subst 1341 1342 1295 1375 1379
mulS 17 8
law 1381
subst 1337 1338 1295 1380 1382
= 1332 224
addS 5 1
law 1385
refl 1293
law 1387
subst 1384 659 9 1386 1388
subst 1333 1334 1295 1383 1389
intro 1390
gen 1391
mp 1298 1331 1392
gen 1393
gen 1394
mp 72 1292 1395
intro 1396
* 5 150
* 150 5
= 1398 1399
imp 62 1400
all 1401
= 1241 48
ind 62
= 1300 1
* 0 5
= 1 1406
spec 49 1 197
refl 48
law 1409
subst 1407 48 0 1408 1410
subst 1405 0 48 1411 1245
mp 1403 1404 1412
* 17 6
= 1414 1
+ 56 5
+ 66 17
= 1417 1
+ 61 5
* 6 17
= 1 1420
spec 59 1 197
spec 58 5 1422
refl 1399
law 1424
subst 1421 1399 1419 1423 1425
= 1417 42
refl 1416
law 1428
subst 1427 56 61 197 1429
subst 1418 1419 1399 1426 1430
mulS 5 1
law 1432
subst 1415 1416 1399 1431 1433
intro 1434
gen 1435
mp 1402 1413 1436
gen 1437
mp 64 1397 1438
intro 1439
* 6 150
+ 1398 150
= 1441 1442
imp 58 1443
all 1444
* 150 0
+ 1241 0
= 1446 1447
ind 58
* 6 0
= 1450 1
+ 1300 0
= 1 1452
add0 1241
law 1454
refl 1447
law 1456
subst 1453 1447 1241 1455 1457
= 1 1300
refl 1241
law 1460
subst 1459 1241 0 1245 1461
subst 263 1241 1447 1458 1462
mul0 150
law 1464
subst 1451 0 1447 1463 1465
mp 1448 1449 1466
* 138 6
= 1468 1
+ 55 6
* 138 5
+ 1471 138
= 1472 1
+ 57 6
+ 66 5
+ 1475 138
= 1476 1
+ 57 5
s 1478
+ 1475 17
s 1480
= 1481 1
+ 1416 1
s 1483
+ 1417 5
s 1485
= 1486 1
+ 1416 150
+ 1417 6
= 1489 661
= 1 1414
refl 1398
law 1492
subst 1491 1398 1416 1433 1493
refl 1488
law 1495
subst 1490 1416 1398 1494 1496
= 1 1489
addS 1416 1
law 1499
subst 1498 1488 1484 1500 1496
subst 1487 1488 1442 1497 1501
= 1481 150
+ 1475 1
+ 1309 5
= 1504 1505
+ 1343 5
+ 1507 1
+ 1351 5
= 1508 1509
all 1510
spec 29 56 197
spec 1511 1 1512
spec 1506 5 1513
refl 1479
law 1515
subst 1503 1478 1483 1514 1516
subst 1482 1484 1442 1502 1517
addS 57 5
law 1519
subst 1477 1479 1442 1518 1520
= 1472 665
refl 1470
law 1523
subst 1522 55 57 197 1524
subst 1473 1474 1442 1521 1525
mulS 6 1
law 1527
subst 1469 1470 1442 1526 1528
intro 1529
gen 1530
mp 1445 1467 1531
gen 1532
mp 60 1440 1533
intro 1534
* 51 150
= 1536 150
imp 53 1537
all 1538
* 51 0
= 1540 0
ind 53
mul0 51
law 1543
mp 1541 1542 1544
* 51 6
= 1546 1
+ 52 51
* 51 5
+ 1549 51
= 1550 1
+ 52 0
s 1552
+ 1549 0
s 1554
= 1555 1
s 52
s 1549
= 1558 150
refl 1557
law 1560
subst 1559 52 1 197 1561
= 1555 150
add0 52
law 1564
refl 1553
law 1566
subst 1563 1552 52 1565 1567
subst 1556 1557 150 1562 1568
addS 52 0
law 1570
subst 1551 1553 150 1569 1571
mulS 51 1
law 1573
subst 1547 1548 150 1572 1574
intro 1575
gen 1576
mp 1539 1545 1577
mp 54 1535 1578
intro 1579
* 0 150
= 1581 0
imp 49 1582
all 1583
* 0 0
= 1585 0
ind 49
mul0 0
law 1588
mp 1586 1587 1589
* 0 6
= 1591 1
+ 48 0
+ 1406 0
= 1594 1
add0 48
law 1596
subst 1595 48 0 197 1597
mulS 0 1
law 1599
subst 1592 1593 0 1598 1600
intro 1601
gen 1602
mp 1584 1590 1603
mp 50 1580 1604
intro 1605
= 99 25
= 98 17
imp 1607 1608
= 114 8
= 113 5
imp 1610 1611
all 1612
spec 40 17 197
spec 1613 5 1614
spec 1609 1 1615
= 420 1
+ 5 98
= 1618 1
spec 14 5 466
subst 1619 13 8 1620 197
= 99 429
spec 15 17 197
spec 1622 1 1623
subst 1617 42 8 1621 1624
mp 36 1616 1625
intro 1626
gen 1627
gen 1628
gen 1629
mp 47 1606 1630
intro 1631
+ 17 150
= 1633 659
imp 1634 37
imp 38 1635
all 1636
= 473 471
imp 1638 90
ind 38
= 17 1
subst 1225 471 1 477 197
subst 1641 473 1 1642 682
intro 1643
mp 1639 1640 1644
s 25
= 1646 9
inj 25 8
law 1648
s 420
= 1650 1
+ 98 6
= 1652 1
subst 1653 659 9 1386 197
= 1 1652
addS 17 1
law 1656
refl 1633
law 1658
subst 1655 1633 1646 1657 1659
subst 1651 1633 9 1654 1660
mp 1647 1649 1661
mp 36 197 1662
intro 1663
intro 1664
gen 1665
mp 1637 1645 1666
gen 1667
gen 1668
mp 41 1632 1669
intro 1670
+ 98 18
= 1672 1
+ 202 5
= 1674 1
+ 1177 1
+ 17 98
+ 1677 1
+ 17 99
= 1678 1679
spec 1163 17 1164
spec 1680 1 1681
= 1674 13
spec 1622 5 1623
refl 19
law 1685
subst 1683 18 1177 1684 1686
subst 1675 1676 31 1682 1687
= 1 1674
+ 202 1
+ 98 25
= 1690 1691
= 1137 1121
all 1693
spec 23 17 197
spec 1694 5 1695
spec 1692 1 1696
subst 1689 19 20 1697 1686
subst 1673 19 31 1688 1698
gen 1699
gen 1700
gen 1701
mp 35 1671 1702
intro 1703
+ 17 13
+ 420 17
= 1 1706
spec 1694 1 1695
spec 1162 5 1708
refl 26
law 1710
subst 1707 26 1705 1709 1711
= 1672 99
refl 20
law 1714
subst 1713 8 13 693 1715
subst 1673 1705 26 1712 1716
subst 1675 20 26 1717 1697
gen 1718
gen 1719
gen 1720
mp 30 1704 1721
intro 1722
+ 18 150
+ 17 659
= 1724 1725
imp 21 1726
all 1727
+ 8 0
+ 5 471
= 1729 1730
ind 21
+ 18 0
= 1733 1
= 18 25
= 1 473
refl 471
law 1737
subst 1736 471 1 477 1738
refl 8
law 1740
subst 1735 1 471 1739 1741
add0 8
law 1743
subst 1734 8 1730 1742 1744
mp 1731 1732 1745
+ 202 6
= 1747 1
s 19
s 1674
= 1750 1
s 20
s 1672
= 1753 1
+ 17 9
+ 98 1335
= 1756 99
= 1 673
subst 1758 659 9 1386 741
refl 1755
law 1760
subst 1757 9 659 1759 1761
= 1 1756
addS 17 8
law 1764
subst 1763 1755 1752 1765 1761
subst 1754 1755 1725 1762 1766
= 1750 150
refl 1749
law 1769
subst 1768 19 20 197 1770
subst 1751 1752 1725 1767 1771
addS 18 1
law 1773
subst 1748 1749 1725 1772 1774
intro 1775
gen 1776
mp 1728 1746 1777
gen 1778
gen 1779
mp 24 1723 1780
intro 1781
+ 150 5
= 659 1783
imp 14 1784
all 1785
= 471 2
ind 14
= 1 243
refl 2
law 1790
subst 1789 2 1 1235 1791
subst 1223 1 2 1792 477
mp 1787 1788 1793
= 1335 1
s 13
+ 6 17
= 1 1797
spec 11 1 197
spec 10 5 1799
refl 1783
law 1801
subst 1798 1783 1796 1800 1802
= 1335 150
refl 9
law 1805
subst 1804 8 13 197 1806
subst 1795 1796 1783 1803 1807
subst 674 9 1783 1808 1386
intro 1809
gen 1810
mp 1786 1794 1811
gen 1812
mp 16 1782 1813
intro 1814
+ 6 150
s 659
= 1816 1817
imp 10 1818
all 1819
+ 150 0
= 1821 472
ind 10
+ 6 0
= 1824 1
subst 583 1 471 1739 606
add0 150
law 1827
subst 1825 150 472 1826 1828
mp 1822 1823 1829
+ 138 6
= 1831 1
s 7
s 675
= 1834 1
s 9
s 1335
= 1837 150
refl 1836
law 1839
subst 1838 9 659 1759 1840
= 1834 150
refl 1833
law 1843
subst 1842 7 9 197 1844
subst 1835 1836 1817 1841 1845
addS 6 1
law 1847
subst 1832 1833 1817 1846 1848
intro 1849
gen 1850
mp 1820 1830 1851
gen 1852
mp 12 1815 1853
intro 1854
+ 0 150
= 1856 150
imp 3 1857
all 1858
+ 0 0
= 1860 0
ind 3
add0 0
law 1863
mp 1861 1862 1864
+ 0 6
= 1866 1
s 2
s 243
= 1869 150
refl 1868
law 1871
subst 1870 2 1 197 1872
addS 0 1
law 1874
subst 1867 1868 150 1873 1875
intro 1876
gen 1877
mp 1859 1865 1878
mp 4 1855 1879"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = 0) → (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = 0) → ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))))))) :=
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
