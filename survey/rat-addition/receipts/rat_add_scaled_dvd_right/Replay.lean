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
  peanis_table% "v n8
v n7
* 0 1
z
= 2 3
v n6
v n5
* 5 6
= 7 3
v n4
v n3
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n9
+ 26 0
* 27 15
= 25 28
bot
imp 29 30
all 31
imp 32 30
+ 6 9
= 25 34
imp 35 30
all 36
imp 37 30
+ 1 5
* 39 10
= 25 40
imp 41 30
all 42
imp 43 30
imp 38 44
imp 33 45
imp 23 46
imp 12 47
imp 8 48
imp 4 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 154 5
imp 168 86
all 169
imp 170 86
imp 101 86
imp 171 172
all 173
all 174
= 1 0
imp 176 86
s 1
= 5 178
imp 179 86
all 180
imp 181 86
imp 177 182
all 183
imp 105 86
= 8 17
imp 186 86
all 187
imp 188 86
imp 185 189
all 190
all 191
imp 172 171
imp 105 193
all 194
all 195
imp 189 101
imp 105 197
all 198
all 199
+ 51 1
= 201 17
imp 202 86
all 203
imp 204 86
= 201 5
imp 206 86
all 207
imp 208 86
= 201 66
imp 210 86
all 211
imp 212 86
imp 209 213
imp 205 214
all 215
all 216
= 5 0
imp 218 86
imp 219 176
imp 85 220
all 221
all 222
* 109 1
= 224 17
imp 225 86
all 226
imp 227 86
= 224 5
imp 229 86
all 230
imp 231 86
= 224 18
imp 233 86
all 234
imp 235 86
imp 232 236
imp 228 237
all 238
all 239
all 240
= 66 0
+ 109 17
= 56 243
imp 244 86
all 245
imp 246 86
= 56 109
imp 248 86
all 249
imp 250 86
= 56 17
imp 252 86
all 253
imp 254 86
imp 255 86
imp 251 256
imp 257 86
imp 247 258
imp 242 259
all 260
all 261
all 262
= 8 0
imp 264 86
all 265
imp 266 86
imp 267 176
all 268
imp 236 232
imp 228 270
all 271
all 272
all 273
imp 236 228
imp 232 275
all 276
all 277
all 278
v n6
v n5
* 280 281
= 282 0
* 124 109
= 284 0
+ 280 124
+ 286 5
+ 281 109
+ 288 17
= 287 289
+ 281 124
= 56 291
imp 292 86
all 293
imp 294 86
v n7
+ 296 280
= 56 297
imp 298 86
all 299
imp 300 86
imp 247 301
imp 295 302
imp 290 303
imp 242 304
imp 285 305
imp 283 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
= 67 5
imp 315 86
all 316
imp 317 86
* 280 17
* 281 17
+ 319 320
+ 280 281
* 322 17
* 296 109
* 280 109
+ 324 325
= 326 1
* 17 281
* 17 280
+ 328 329
* 297 109
= 1 331
= 331 1
+ 281 280
* 334 17
+ 280 296
* 336 109
= 337 1
+ 320 319
+ 325 324
= 340 1
+ 328 319
* 109 280
+ 343 324
+ 343 1
= 344 345
* 296 1
* 1 296
= 347 348
hyp
spec 63 280 350
spec 349 17 351
refl 342
law 353
subst 346 319 329 352 354
+ 1 324
= 340 356
* 280 1
* 1 280
= 358 359
spec 63 281 350
spec 360 17 361
refl 339
law 363
subst 357 320 328 362 364
subst 341 342 330 355 365
* 336 1
+ 358 347
= 367 368
+ 296 5
* 370 1
+ 347 56
= 371 372
all 373
spec 77 281 350
spec 374 280 375
spec 369 17 376
subst 338 339 330 366 377
* 1 109
= 331 379
+ 296 1
+ 1 296
= 381 382
spec 15 280 350
spec 383 281 384
refl 323
law 386
subst 380 322 334 385 387
subst 333 335 330 378 388
subst 332 323 330 389 387
+ 329 328
* 109 296
+ 392 1
+ 1 392
= 393 394
spec 15 329 350
spec 395 328 396
+ 329 320
+ 392 325
= 399 393
refl 398
law 401
subst 400 320 328 362 402
+ 1 325
= 326 404
refl 321
law 406
subst 405 319 329 352 407
subst 327 398 391 403 408
subst 327 391 330 397 409
subst 327 330 323 390 410
v n9
* 412 17
v n8
* 414 17
+ 413 415
= 56 416
imp 417 86
all 418
imp 419 86
* 414 5
+ 319 421
+ 422 109
* 296 5
+ 320 424
+ 425 124
= 423 426
* 421 424
= 428 0
* 319 320
= 430 0
* 324 325
= 432 0
* 413 415
= 434 0
* 281 124
= 436 0
+ 324 413
+ 438 124
+ 325 415
+ 440 281
= 439 441
v n10
* 443 109
* 412 109
+ 444 445
= 56 446
imp 447 86
all 448
imp 449 86
= 56 322
imp 451 86
all 452
imp 453 86
* 414 124
* 296 124
+ 455 456
= 56 457
imp 458 86
all 459
imp 460 86
imp 454 461
imp 450 462
imp 442 463
imp 437 464
imp 435 465
imp 433 466
* 455 456
= 468 0
* 444 445
= 470 0
* 280 5
= 472 0
+ 455 444
+ 474 5
+ 456 445
+ 476 280
= 475 477
v n11
* 479 124
* 443 124
+ 480 481
= 56 482
imp 483 86
all 484
imp 485 86
+ 296 17
= 56 487
imp 488 86
all 489
imp 490 86
* 412 281
* 414 281
+ 492 493
= 56 494
imp 495 86
all 496
imp 497 86
imp 491 498
imp 486 499
imp 478 500
imp 473 501
imp 471 502
imp 469 503
all 504
* 492 493
= 506 0
* 480 481
= 508 0
+ 492 480
+ 510 5
+ 493 481
+ 512 17
= 511 513
v n12
* 515 281
* 479 281
+ 516 517
= 56 518
imp 519 86
all 520
imp 521 86
* 443 280
* 412 280
+ 523 524
= 56 525
imp 526 86
all 527
imp 528 86
imp 247 529
imp 522 530
imp 514 531
imp 242 532
imp 509 533
imp 507 534
all 535
all 536
* 523 524
= 538 0
* 516 109
= 540 0
+ 523 516
+ 542 5
+ 524 109
+ 544 17
= 543 545
v n13
* 547 280
+ 548 124
= 56 549
imp 550 86
all 551
imp 552 86
* 479 296
* 443 296
+ 554 555
= 56 556
imp 557 86
all 558
imp 559 86
imp 247 560
imp 553 561
imp 546 562
imp 242 563
imp 541 564
imp 539 565
all 566
all 567
all 568
* 554 555
= 570 0
+ 554 124
+ 572 5
+ 555 109
+ 574 17
= 573 575
* 515 414
* 479 414
+ 577 578
= 56 579
imp 580 86
all 581
imp 582 86
imp 247 583
imp 295 584
imp 576 585
imp 242 586
imp 285 587
imp 571 588
all 589
all 590
all 591
all 592
* 577 281
= 594 0
+ 577 124
+ 596 5
= 597 289
* 547 412
+ 599 280
= 56 600
imp 601 86
all 602
imp 603 86
imp 247 604
imp 295 605
imp 598 606
imp 242 607
imp 285 608
imp 595 609
all 610
all 611
all 612
all 613
all 614
spec 313 319 350
spec 615 320 616
spec 593 421 617
spec 569 424 618
spec 537 124 619
spec 505 109 620
spec 467 1 621
= 432 1
* 17 17
* 282 624
* 296 280
* 109 109
* 626 627
= 628 1
* 0 624
spec 49 624 350
* 1 627
= 628 632
refl 625
law 634
subst 633 282 0 350 635
subst 629 630 0 631 636
* 281 280
* 17 638
* 17 639
= 1 628
* 638 624
* 280 296
* 643 627
= 644 1
* 17 329
* 281 646
* 109 392
* 280 648
= 649 1
* 281 329
* 17 651
* 280 392
* 109 653
= 654 224
= 653 1
* 328 280
* 343 1
* 109 358
= 658 659
* 124 5
* 661 1
* 124 56
= 662 663
all 664
spec 83 17 350
spec 665 281 666
spec 660 280 667
* 320 280
* 325 296
= 670 348
refl 669
law 672
subst 671 320 328 362 673
= 1 670
* 325 1
* 280 224
= 676 677
* 424 1
* 296 56
= 679 680
all 681
spec 83 281 350
spec 682 17 683
spec 678 280 684
subst 675 669 651 685 673
subst 656 669 657 674 686
subst 656 657 639 668 687
refl 652
law 689
subst 655 651 639 688 690
* 328 329
spec 660 329 667
* 320 329
* 325 392
* 1 392
= 695 696
refl 694
law 698
subst 697 320 328 362 699
= 1 695
spec 678 329 684
subst 701 694 647 702 699
subst 650 694 692 700 703
subst 650 692 652 693 704
subst 650 652 640 691 705
* 280 624
* 281 707
* 296 627
* 280 709
= 710 358
= 709 1
* 17 319
* 109 324
= 714 224
refl 713
law 716
subst 715 319 329 352 717
* 329 17
* 392 1
* 109 347
= 720 721
spec 665 280 666
spec 722 17 723
* 319 17
* 324 109
= 726 379
refl 725
law 728
subst 727 319 329 352 729
= 1 726
* 324 1
* 296 224
= 732 733
* 421 1
* 414 56
= 735 736
all 737
spec 83 280 350
spec 738 17 739
spec 734 17 740
subst 731 725 707 741 729
subst 712 725 719 730 742
subst 712 719 713 724 743
subst 712 713 646 718 744
refl 708
law 746
subst 711 707 646 745 747
* 643 1
* 280 347
= 749 750
spec 682 280 683
spec 751 624 752
subst 645 708 647 748 753
subst 645 647 640 706 754
spec 349 281 351
subst 633 282 638 756 635
subst 629 642 640 755 757
subst 641 625 640 758 635
* 329 328
* 392 343
= 761 1
* 280 328
* 17 763
* 296 343
* 109 765
= 766 224
= 765 1
* 17 282
* 109 626
= 770 224
refl 769
law 772
subst 771 282 638 756 773
* 329 281
spec 722 281 723
* 319 281
* 324 280
= 778 359
refl 777
law 780
subst 779 319 329 352 781
= 1 778
spec 734 281 740
subst 783 777 763 784 781
subst 768 777 775 782 785
subst 768 775 769 776 786
subst 768 769 639 774 787
refl 764
law 789
subst 767 763 639 788 790
spec 722 328 723
subst 762 764 640 791 792
* 329 320
* 392 325
= 795 720
refl 794
law 797
subst 796 320 328 362 798
* 1 325
= 432 800
refl 430
law 802
subst 801 319 329 352 803
subst 623 794 760 799 804
subst 623 760 640 793 805
subst 623 640 625 759 806
subst 623 625 0 637 807
mp 431 622 808
= 434 1
* 414 296
* 5 5
* 811 812
* 412 414
* 814 624
= 815 1
* 0 812
spec 49 812 350
* 1 624
= 815 819
refl 813
law 821
subst 820 811 0 350 822
subst 816 817 0 818 823
* 296 414
* 5 825
* 5 826
= 1 815
* 825 812
* 414 412
* 830 624
= 831 1
* 5 414
* 5 833
* 296 834
* 17 412
* 17 836
* 414 837
= 838 1
* 296 833
* 5 840
* 414 836
* 17 842
= 843 67
= 842 1
* 5 296
* 846 414
* 17 414
* 848 1
* 414 1
* 17 850
= 849 851
* 132 1
* 109 56
= 853 854
all 855
spec 83 5 350
spec 856 296 857
spec 852 414 858
* 424 414
* 415 412
* 1 412
= 861 862
* 1 414
= 850 864
spec 63 296 350
spec 865 5 866
refl 860
law 868
subst 863 424 846 867 869
= 1 861
* 415 1
* 414 67
= 872 873
* 412 5
* 875 1
* 412 56
= 876 877
all 878
spec 83 296 350
spec 879 5 880
spec 874 414 881
subst 871 860 840 882 869
subst 845 860 847 870 883
subst 845 847 826 859 884
refl 841
law 886
subst 844 840 826 885 887
* 846 833
spec 852 833 858
* 424 833
* 415 836
* 1 836
= 892 893
refl 891
law 895
subst 894 424 846 867 896
= 1 892
spec 874 833 881
subst 898 891 835 899 896
subst 839 891 889 897 900
subst 839 889 841 890 901
subst 839 841 827 888 902
* 414 812
* 296 904
* 412 624
* 414 906
= 907 850
= 906 1
* 5 421
* 17 413
= 911 67
* 412 1
= 913 862
spec 63 414 350
spec 914 5 915
refl 910
law 917
subst 912 421 833 916 918
* 833 5
* 836 1
* 17 913
= 921 922
spec 856 414 857
spec 923 5 924
* 421 5
* 413 17
* 1 17
= 927 928
refl 926
law 930
subst 929 421 833 916 931
= 1 927
* 413 1
* 412 67
= 934 935
* 443 5
* 937 1
* 443 56
= 938 939
all 940
spec 83 414 350
spec 941 5 942
spec 936 5 943
subst 933 926 904 944 931
subst 909 926 920 932 945
subst 909 920 910 925 946
subst 909 910 834 919 947
refl 905
law 949
subst 908 904 834 948 950
* 830 1
* 414 913
= 952 953
spec 879 414 880
spec 954 812 955
subst 832 905 835 951 956
subst 832 835 827 903 957
spec 914 296 915
subst 820 811 825 959 822
subst 816 829 827 958 960
subst 828 813 827 961 822
* 833 846
* 836 848
= 964 1
* 414 846
* 5 966
* 412 848
* 17 968
= 969 67
= 968 1
* 5 811
* 17 814
= 973 67
refl 972
law 975
subst 974 811 825 959 976
* 833 296
spec 923 296 924
* 421 296
* 413 414
= 981 864
refl 980
law 983
subst 982 421 833 916 984
= 1 981
spec 936 296 943
subst 986 980 966 987 984
subst 971 980 978 985 988
subst 971 978 972 979 989
subst 971 972 826 977 990
refl 967
law 992
subst 970 966 826 991 993
spec 923 846 924
subst 965 967 827 994 995
* 833 424
* 836 415
= 998 921
refl 997
law 1000
subst 999 424 846 867 1001
* 1 415
= 434 1003
refl 428
law 1005
subst 1004 421 833 916 1006
subst 810 997 963 1002 1007
subst 810 963 827 996 1008
subst 810 827 813 962 1009
subst 810 813 0 824 1010
mp 429 809 1011
mp 285 1012 350
= 439 1
+ 421 319
+ 1015 109
+ 413 324
+ 1017 124
= 1018 1
+ 424 320
+ 1020 124
+ 415 325
+ 1022 281
= 1023 1
+ 328 124
+ 846 1025
= 1 441
= 441 1
+ 846 328
+ 1029 124
+ 848 343
+ 1031 1
+ 848 345
= 1032 1033
* 109 412
+ 1035 5
+ 1036 1
+ 1035 8
= 1037 1038
all 1039
spec 23 846 350
spec 1040 328 1041
spec 1034 124 1042
+ 1 281
= 441 1044
= 440 1
+ 328 846
+ 1 343
= 345 1048
spec 15 328 350
spec 1049 846 1050
+ 328 424
+ 343 415
= 1053 345
refl 1052
law 1055
subst 1054 424 846 867 1056
+ 1 415
= 440 1058
refl 425
law 1060
subst 1059 320 328 362 1061
subst 1046 1052 1047 1057 1062
subst 1046 1047 1029 1051 1063
refl 426
law 1065
subst 1045 425 1029 1064 1066
subst 1028 1030 1026 1043 1067
subst 1027 426 1026 1068 1066
= 1023 1044
= 1022 1
+ 846 320
+ 848 325
+ 848 1
= 1073 1074
refl 1072
law 1076
subst 1075 320 328 362 1077
= 1022 404
refl 1020
law 1080
subst 1079 424 846 867 1081
subst 1071 1072 1029 1078 1082
refl 1021
law 1084
subst 1070 1020 1029 1083 1085
subst 1024 1030 1026 1043 1086
subst 1024 1026 426 1069 1087
subst 1019 1021 426 1088 350
+ 329 109
+ 833 1090
= 1 1018
+ 833 329
+ 1093 109
+ 836 392
+ 1095 1
+ 836 393
= 1096 1097
* 109 443
+ 1099 5
+ 1100 1
+ 1099 8
= 1101 1102
all 1103
spec 23 833 350
spec 1104 329 1105
spec 1098 109 1106
+ 1 124
= 1018 1108
= 1017 1
+ 833 319
+ 836 324
+ 836 1
= 1112 1113
refl 1111
law 1115
subst 1114 319 329 352 1116
= 1017 356
refl 1015
law 1119
subst 1118 421 833 916 1120
subst 1110 1111 1093 1117 1121
refl 1016
law 1123
subst 1109 1015 1093 1122 1124
subst 1019 1094 1091 1107 1125
subst 1092 1016 1091 1126 1124
= 439 1108
= 438 1
+ 329 833
spec 395 833 396
+ 329 421
+ 392 413
= 1133 393
refl 1132
law 1135
subst 1134 421 833 916 1136
+ 1 413
= 438 1138
refl 422
law 1140
subst 1139 319 329 352 1141
subst 1129 1132 1130 1137 1142
subst 1129 1130 1093 1131 1143
refl 423
law 1145
subst 1128 422 1093 1144 1146
subst 1014 1094 1091 1107 1147
subst 1014 1091 1016 1127 1148
subst 1014 1016 426 1089 1149
mp 427 1013 1150
+ 414 296
* 1152 5
+ 421 424
+ 412 414
* 1155 17
= 1156 1
+ 846 833
= 1 416
= 416 1
+ 833 846
+ 1 836
= 1113 1162
spec 15 833 350
spec 1163 846 1164
+ 833 424
+ 836 415
= 1167 1113
refl 1166
law 1169
subst 1168 424 846 867 1170
= 416 1058
refl 1154
law 1173
subst 1172 421 833 916 1174
subst 1160 1166 1161 1171 1175
subst 1160 1161 1158 1165 1176
subst 1159 1154 1158 1177 1174
+ 296 414
* 1179 5
+ 414 412
* 1181 17
= 1182 1
+ 424 421
+ 415 413
= 1185 1
+ 846 421
+ 848 413
= 1188 1074
refl 1187
law 1190
subst 1189 421 833 916 1191
= 1185 1138
refl 1184
law 1194
subst 1193 424 846 867 1195
subst 1186 1187 1158 1192 1196
* 1181 1
+ 850 913
= 1198 1199
+ 412 5
* 1201 1
+ 913 56
= 1202 1203
all 1204
spec 77 296 350
spec 1205 414 1206
spec 1200 5 1207
subst 1183 1184 1158 1197 1208
= 1156 928
+ 412 1
+ 1 412
= 1211 1212
spec 15 414 350
spec 1213 296 1214
refl 1153
law 1216
subst 1210 1152 1179 1215 1217
subst 1157 1180 1158 1209 1218
subst 1157 1158 1154 1178 1219
subst 318 1153 1154 1220 350
mp 420 1151 1221
mp 295 1222 350
subst 318 321 323 411 1223
intro 1224
intro 1225
intro 1226
intro 1227
intro 1228
intro 1229
gen 1230
gen 1231
gen 1232
gen 1233
gen 1234
gen 1235
gen 1236
gen 1237
gen 1238
intro 1239
= 280 0
imp 1241 86
= 281 0
= 56 280
imp 1244 86
all 1245
imp 1246 86
+ 286 109
= 56 1248
imp 1249 86
all 1250
imp 1251 86
+ 296 281
+ 1253 17
= 56 1254
imp 1255 86
all 1256
imp 1257 86
= 56 296
imp 1259 86
all 1260
imp 1261 86
= 67 414
imp 1263 86
all 1264
imp 1265 86
+ 414 5
= 67 1267
imp 1268 86
all 1269
imp 1270 86
imp 318 1271
imp 1266 1272
spec 240 1 350
spec 239 280 1274
spec 1273 281 1275
= 56 1253
imp 1277 86
all 1278
imp 1279 86
= 56 281
imp 1281 86
all 1282
imp 1283 86
imp 1271 1266
imp 318 1285
spec 278 1 350
spec 277 280 1287
spec 1286 124 1288
= 56 124
imp 1290 86
all 1291
imp 1292 86
imp 1293 86
imp 1284 1294
imp 1284 86
imp 1247 1296
imp 1297 86
imp 454 1298
imp 437 1299
imp 1262 256
imp 1301 86
imp 491 1302
imp 473 1303
all 1304
spec 262 124 350
spec 1305 109 1306
spec 1300 1 1307
mp 285 1308 350
mp 295 1309 350
mp 1284 350 350
intro 1311
intro 1312
mp 1295 1310 1313
intro 1314
dne 1315
mp 1284 1289 1316
+ 414 280
+ 1318 5
= 67 1319
imp 1320 86
all 1321
imp 1322 86
= 67 1318
imp 1324 86
all 1325
imp 1326 86
imp 1323 1327
imp 318 1328
spec 277 286 1287
spec 1329 5 1330
* 109 17
= 1332 0
+ 124 109
= 56 1334
imp 1335 86
all 1336
imp 1337 86
imp 251 86
imp 1293 1339
imp 1340 86
imp 1338 1341
imp 1333 1342
= 661 0
+ 281 17
= 56 1345
imp 1346 86
all 1347
imp 1348 86
imp 1284 256
imp 1350 86
imp 1349 1351
imp 1344 1352
all 1353
spec 262 17 350
spec 1354 5 1355
spec 1343 1 1356
mp 242 1357 350
mp 247 1358 350
mp 255 350 350
intro 1360
intro 1361
mp 257 1359 1362
intro 1363
dne 1364
mp 255 1331 1365
mp 1258 1366 350
mp 1280 1317 1367
mp 1262 1276 1368
mp 1247 1369 350
intro 1370
= 1 1254
refl 287
law 1373
subst 1372 287 289 350 1374
subst 318 289 287 1375 350
mp 1258 1371 1376
intro 1377
= 56 286
imp 1379 86
all 1380
imp 1381 86
= 67 1253
imp 1383 86
all 1384
imp 1385 86
+ 1253 5
= 67 1387
imp 1388 86
all 1389
imp 1390 86
imp 318 1391
imp 1386 1392
spec 239 288 1274
spec 1393 17 1394
= 67 296
imp 1396 86
all 1397
imp 1398 86
= 67 370
imp 1400 86
all 1401
imp 1402 86
imp 318 1403
imp 1399 1404
spec 239 281 1274
spec 1405 109 1406
mp 1247 1407 350
mp 1293 350 350
intro 1409
intro 1410
mp 1295 1310 1411
intro 1412
dne 1413
mp 1293 1408 1414
mp 1382 1395 1415
mp 251 350 350
intro 1417
intro 1418
mp 257 1359 1419
intro 1420
dne 1421
mp 251 1416 1422
mp 1252 1378 1423
intro 1424
= 1 280
refl 281
law 1427
subst 1426 281 0 350 1428
spec 89 1 350
subst 318 0 281 1429 1430
mp 1247 1425 1431
intro 1432
= 347 0
= 296 0
imp 1435 86
imp 1436 176
imp 1434 1437
spec 222 280 350
spec 1438 281 1439
mp 283 1440 350
mp 1242 1441 350
mp 1243 1433 1442
mp 301 350 1443
intro 1444
mp 1262 1276 350
imp 1403 1399
imp 318 1447
spec 277 281 1287
spec 1448 109 1449
mp 1293 1450 1414
imp 1391 1386
imp 318 1452
spec 277 288 1287
spec 1453 17 1454
mp 251 1455 1422
mp 1252 1456 350
mp 1382 1451 1457
mp 1247 1446 1458
intro 1459
subst 318 287 289 350 350
mp 1252 1460 1461
intro 1462
imp 318 1323
imp 1327 1464
spec 239 286 1274
spec 1465 5 1466
spec 1273 124 1275
mp 1262 1468 350
mp 1284 1469 1316
mp 1280 1467 1470
mp 255 1471 1365
mp 1258 1463 1472
intro 1473
= 1 296
refl 280
law 1476
subst 1475 280 0 350 1477
subst 318 0 280 1478 1430
mp 1262 1474 1479
mp 301 350 1480
intro 1481
mp 1242 1445 1482
intro 1483
dne 1484
intro 1485
intro 1486
intro 1487
intro 1488
intro 1489
intro 1490
gen 1491
gen 1492
gen 1493
gen 1494
gen 1495
gen 1496
gen 1497
mp 314 1240 1498
intro 1499
+ 5 17
= 224 1501
imp 1502 86
all 1503
imp 1504 86
* 124 1
= 1506 17
imp 1507 86
all 1508
imp 1509 86
= 1506 18
imp 1511 86
all 1512
imp 1513 86
= 1506 5
imp 1515 86
all 1516
imp 1517 86
imp 1514 1518
imp 1510 1519
* 281 1
= 1521 17
imp 1522 86
all 1523
imp 1524 86
= 1521 18
imp 1526 86
all 1527
imp 1528 86
= 1521 5
imp 1530 86
all 1531
imp 1532 86
imp 1529 1533
imp 1525 1534
all 1535
spec 273 17 350
spec 1536 1 1537
spec 1520 5 1538
mp 232 1539 350
= 25 42
spec 15 5 350
spec 1541 1 1542
subst 1518 8 13 1543 350
mp 1505 1540 1544
intro 1545
intro 1546
gen 1547
gen 1548
gen 1549
mp 279 1500 1550
intro 1551
= 1506 243
imp 1553 86
all 1554
= 1521 109
imp 1556 86
all 1557
imp 1558 86
+ 1334 1
= 1560 124
imp 1561 86
all 1562
imp 1563 86
= 17 0
= 358 5
imp 1566 86
all 1567
imp 1568 86
= 1 109
refl 17
law 1571
subst 1570 17 0 350 1572
spec 89 124 350
subst 1569 0 17 1573 1574
intro 1575
= 110 0
imp 1577 86
all 1578
imp 1579 86
spec 268 17 350
+ 109 124
+ 1582 1
+ 0 124
= 1583 1584
imp 1585 86
all 1586
imp 1587 86
+ 124 5
+ 1589 1
+ 0 5
= 1590 1591
imp 1592 86
all 1593
imp 1594 86
= 125 0
imp 1596 86
all 1597
imp 1598 86
imp 1595 1599
+ 281 5
+ 1601 1
= 1602 18
imp 1603 86
all 1604
imp 1605 86
+ 281 1
= 1607 17
imp 1608 86
all 1609
imp 1610 86
imp 1606 1611
all 1612
spec 151 17 350
spec 1613 0 1614
spec 1600 109 1615
= 1560 1584
imp 1617 86
all 1618
imp 1619 86
= 1583 1334
imp 1621 86
all 1622
imp 1623 86
+ 124 281
+ 1625 1
= 1626 291
imp 1627 86
all 1628
imp 1629 86
+ 291 1
= 1631 5
imp 1632 86
all 1633
imp 1634 86
= 1626 5
imp 1636 86
all 1637
imp 1638 86
imp 1635 1639
imp 1630 1640
+ 0 109
+ 334 1
= 1643 17
imp 1644 86
all 1645
imp 1646 86
= 1643 5
imp 1648 86
all 1649
imp 1650 86
imp 105 1651
imp 1647 1652
all 1653
+ 17 109
spec 122 1655 350
spec 1654 243 1656
spec 1641 1642 1657
= 1655 243
= 1582 1
imp 1660 1639
spec 107 1655 350
spec 1661 243 1662
= 1 1334
= 125 1108
spec 15 109 350
spec 1665 17 1666
refl 243
law 1668
subst 1664 243 1655 1667 1669
mp 1659 1663 1670
mp 1624 1658 1671
= 125 1584
imp 1673 86
all 1674
imp 1675 86
= 1631 281
imp 1677 86
all 1678
imp 1679 86
= 1607 5
imp 1681 86
all 1682
imp 1683 86
imp 1684 1635
imp 1680 1685
+ 322 1
= 1687 17
imp 1688 86
all 1689
imp 1690 86
= 1687 5
imp 1692 86
all 1693
imp 1694 86
imp 105 1695
imp 1691 1696
all 1697
spec 122 243 350
spec 1698 109 1699
spec 1686 1642 1700
mp 1564 1701 350
= 109 1642
= 124 1
imp 1704 1684
spec 107 109 350
spec 1705 1642 1706
= 1 1584
spec 3 109 350
refl 1642
law 1710
subst 1708 1642 109 1709 1711
mp 1703 1707 1712
mp 1676 1702 1713
mp 1620 1672 1714
mp 1588 1616 1715
mp 1580 1581 1716
mp 1565 1576 1717
intro 1718
* 281 5
+ 1720 1
= 1721 124
imp 1722 86
all 1723
imp 1724 86
= 1560 1720
imp 1726 86
all 1727
imp 1728 86
= 1631 319
imp 1730 86
all 1731
imp 1732 86
+ 319 1
= 1734 5
imp 1735 86
all 1736
imp 1737 86
imp 1738 1635
imp 1733 1739
spec 1698 1506 1699
spec 1740 109 1741
= 243 1506
= 1334 1
imp 1744 1635
spec 107 243 350
spec 1745 1506 1746
= 1 1720
refl 1506
law 1749
subst 1748 1506 243 350 1750
mp 1743 1747 1751
mp 1729 1742 1752
+ 320 1
= 1754 124
imp 1755 86
all 1756
imp 1757 86
= 1721 320
imp 1759 86
all 1760
imp 1761 86
= 1734 325
imp 1763 86
all 1764
imp 1765 86
+ 325 1
= 1767 5
imp 1768 86
all 1769
imp 1770 86
imp 1771 1738
imp 1766 1772
+ 324 1
= 1774 17
imp 1775 86
all 1776
imp 1777 86
= 1774 5
imp 1779 86
all 1780
imp 1781 86
imp 105 1782
imp 1778 1783
all 1784
spec 122 1506 350
spec 1785 661 1786
spec 1773 109 1787
= 1607 281
imp 1789 86
all 1790
imp 1791 86
+ 280 1
= 1793 280
imp 1794 86
all 1795
imp 1796 86
= 1734 472
imp 1798 86
all 1799
imp 1800 86
imp 105 1801
imp 1797 1802
= 381 296
imp 1804 86
all 1805
imp 1806 86
* 296 17
+ 1808 1
= 1809 424
imp 1810 86
all 1811
imp 1812 86
imp 105 1813
imp 1807 1814
all 1815
+ 414 1
= 1817 109
imp 1818 86
all 1819
imp 1820 86
+ 415 1
= 1822 132
imp 1823 86
all 1824
imp 1825 86
imp 105 1826
imp 1821 1827
all 1828
all 1829
spec 141 124 350
spec 1830 124 1831
spec 1816 1 1832
spec 1803 5 1833
spec 94 124 350
mp 1792 1834 1835
imp 118 86
= 8 109
imp 1838 86
all 1839
imp 1840 86
imp 1837 1841
spec 191 5 350
spec 1842 1 1843
mp 185 1844 350
mp 189 1836 1845
mp 1762 1788 1846
= 661 109
= 320 1
imp 1849 1771
spec 107 661 350
spec 1850 109 1851
mp 1848 1852 350
mp 1758 1847 1853
mp 1725 1753 1854
mp 1564 1719 1855
mp 1559 350 1856
intro 1857
= 358 124
imp 1859 86
all 1860
imp 1861 86
spec 1860 1 350
+ 124 1521
= 1864 1334
+ 1 472
= 1866 1108
= 472 124
imp 1867 1868
+ 1 1808
= 1870 13
= 1808 5
imp 1871 1872
all 1873
spec 46 1521 350
spec 1874 109 1875
spec 1869 124 1876
+ 281 472
= 1878 1
+ 320 1521
+ 325 472
= 1881 1
* 281 25
* 280 143
= 1884 1
= 1884 358
refl 1883
law 1887
subst 1886 25 5 350 1888
subst 1885 1720 1334 350 1889
= 1 1884
* 280 110
+ 325 358
= 1892 1893
* 296 8
+ 424 347
= 1895 1896
all 1897
spec 71 281 350
spec 1898 17 1899
spec 1894 1 1900
subst 1891 1883 1880 1901 1888
subst 1882 1883 1334 1890 1902
= 1878 1866
= 1 325
refl 320
law 1906
subst 1905 320 124 350 1907
refl 1864
law 1909
subst 1904 124 320 1908 1910
subst 1879 1880 1334 1903 1911
mp 1865 1877 1912
mp 1556 1863 1913
intro 1914
mp 1862 350 1915
intro 1916
gen 1917
mp 104 350 1918
intro 1919
dne 1920
mp 1559 350 1921
intro 1922
mp 185 1858 1923
intro 1924
dne 1925
mp 1559 350 1926
intro 1927
gen 1928
mp 1555 350 1929
intro 1930
dne 1931
mp 1510 350 1932
intro 1933
gen 1934
mp 227 350 1935
intro 1936
dne 1937
intro 1938
intro 1939
gen 1940
gen 1941
gen 1942
mp 274 1552 1943
intro 1944
spec 199 1 350
spec 198 0 1946
mp 267 1947 350
spec 99 1 350
mp 99 1948 1949
intro 1950
gen 1951
mp 269 1945 1952
intro 1953
imp 1565 86
= 243 1
+ 17 0
add0 17
law 1958
= 243 110
refl 18
law 1961
subst 1960 5 0 350 1962
subst 1956 1957 17 1959 1963
subst 318 18 17 1964 350
mp 251 350 1965
= 1 17
refl 5
law 1968
subst 1967 5 0 350 1969
subst 318 0 5 1970 1430
mp 255 1966 1971
intro 1972
intro 1973
= 224 0
= 109 0
imp 1976 86
imp 1977 176
imp 1975 1978
spec 222 17 350
spec 1979 5 1980
mp 242 1981 350
mp 1955 1982 350
mp 218 1974 1983
mp 258 350 1984
intro 1985
subst 318 0 17 1573 1430
mp 251 350 1987
spec 3 5 350
= 243 42
subst 1990 17 0 350 1962
subst 1956 1591 5 1989 1991
subst 318 18 5 1992 350
mp 255 1988 1993
intro 1994
mp 258 350 1995
intro 1996
mp 1955 1986 1997
intro 1998
dne 1999
intro 2000
intro 2001
gen 2002
gen 2003
gen 2004
mp 263 1954 2005
intro 2006
imp 1555 86
= 1521 1334
imp 2009 86
all 2010
imp 2011 86
* 124 8
= 2013 243
spec 2010 8 350
* 281 18
= 2016 1
+ 661 1506
+ 320 1720
= 2019 1
+ 109 1506
+ 124 1720
= 2022 125
refl 2021
law 2024
subst 2023 1506 17 350 2025
+ 1 1720
= 2019 2027
refl 2018
law 2029
subst 2028 661 109 350 2030
subst 2020 2021 243 2026 2031
= 1883 1880
* 280 8
+ 472 358
= 2034 2035
all 2036
spec 71 124 350
spec 2037 5 2038
spec 2033 1 2039
subst 2017 2018 243 2032 2040
mp 2014 2015 2041
intro 2042
mp 2012 350 2043
intro 2044
gen 2045
mp 1509 350 2046
intro 2047
dne 2048
mp 2008 350 2049
intro 2050
gen 2051
mp 227 350 2052
intro 2053
dne 2054
intro 2055
intro 2056
gen 2057
gen 2058
gen 2059
mp 241 2007 2060
intro 2061
= 0 56
= 0 1
imp 2064 86
imp 209 2065
spec 174 0 350
spec 2066 56 2067
= 201 109
imp 2069 86
all 2070
imp 2071 86
= 201 132
imp 2073 86
all 2074
imp 2075 86
imp 209 2076
imp 2072 2077
spec 216 5 350
spec 2078 1 2079
= 0 5
imp 2081 86
= 2 17
imp 2083 86
all 2084
imp 2085 86
imp 2065 209
imp 99 2087
spec 195 0 350
spec 2088 5 2089
spec 99 5 350
mp 2086 2090 2091
refl 0
law 2093
subst 176 0 5 350 2094
mp 218 350 2095
intro 2096
mp 2082 2092 2097
mp 205 2080 2098
spec 2088 1 2089
mp 99 2100 1949
subst 176 0 1 350 2094
mp 176 350 2102
intro 2103
mp 2065 2101 2104
mp 209 2099 2105
mp 213 2068 2106
= 1 66
refl 56
law 2109
subst 2108 56 0 350 2110
mp 2063 2107 2111
intro 2112
dne 2113
mp 176 350 2114
intro 2115
mp 176 350 350
intro 2117
mp 177 2116 2118
intro 2119
dne 2120
intro 2121
intro 2122
gen 2123
gen 2124
mp 223 2062 2125
intro 2126
* 51 51
+ 2128 1
= 2129 66
imp 2130 86
all 2131
imp 2132 86
= 201 2128
imp 2134 86
all 2135
imp 2136 86
= 2129 5
imp 2138 86
all 2139
imp 2140 86
imp 2141 209
imp 2137 2142
imp 105 209
imp 205 2144
all 2145
spec 122 51 350
spec 2146 2128 2147
spec 2143 56 2148
= 51 2128
= 51 1
imp 2151 209
spec 107 51 350
spec 2152 2128 2153
= 1 2128
spec 53 51 350
refl 2128
law 2157
subst 2155 2128 51 2156 2158
mp 2150 2154 2159
mp 2137 2149 2160
= 2129 132
imp 2162 86
all 2163
imp 2164 86
imp 209 2165
imp 2072 2166
= 201 124
imp 2168 86
all 2169
imp 2170 86
* 51 17
+ 2172 1
= 2173 661
imp 2174 86
all 2175
imp 2176 86
imp 105 2177
imp 2171 2178
all 2179
= 2173 132
imp 2181 86
all 2182
imp 2183 86
imp 105 2184
imp 2072 2185
all 2186
all 2187
spec 141 51 350
spec 2188 5 2189
spec 2180 51 2190
spec 2167 1 2191
mp 205 2192 350
mp 209 2193 350
mp 2133 2161 2194
intro 2195
intro 2196
gen 2197
gen 2198
mp 217 2127 2199
intro 2200
= 154 17
imp 2202 86
all 2203
imp 2204 86
spec 166 5 350
s 109
+ 2207 1
= 2208 17
imp 2209 86
all 2210
imp 2211 86
= 2208 5
imp 2213 86
all 2214
imp 2215 86
imp 105 2216
imp 2212 2217
s 124
+ 2219 1
= 2220 17
imp 2221 86
all 2222
imp 2223 86
= 2220 5
imp 2225 86
all 2226
imp 2227 86
imp 105 2228
imp 2224 2229
all 2230
spec 122 6 350
spec 2231 1 2232
spec 2218 5 2233
= 17 1
imp 2235 86
imp 2236 2216
imp 118 2237
spec 195 5 350
spec 2238 1 2239
mp 105 2240 350
mp 172 2241 350
mp 171 2234 2242
mp 189 2243 350
mp 2205 2206 2244
intro 2245
dne 2246
intro 2247
intro 2248
gen 2249
gen 2250
mp 200 2201 2251
intro 2252
spec 183 1 350
mp 177 2254 350
= 2220 109
imp 2256 86
all 2257
imp 2258 86
spec 2257 1 350
+ 2219 5
= 2261 1
+ 124 17
= 1 2263
refl 143
law 2265
subst 2264 143 17 350 2266
subst 1570 17 143 2267 1572
= 2261 125
subst 1967 5 178 350 1969
+ 1 109
+ 51 2271
+ 109 178
+ 124 6
= 1 2274
= 2274 1
+ 109 201
+ 51 5
+ 124 2278
= 2279 1
+ 51 110
+ 51 1589
= 2282 201
spec 1665 1 1666
refl 2281
law 2285
subst 2283 110 2271 2284 2286
+ 124 201
+ 51 125
= 2288 2289
+ 281 8
+ 5 1607
= 2291 2292
all 2293
spec 34 109 350
spec 2294 51 2295
spec 2290 1 2296
subst 2280 2281 2272 2287 2297
= 2274 125
= 6 1
+ 1 51
spec 15 1 350
spec 14 51 2302
+ 5 51
= 1 2304
= 2304 1
+ 1 0
s 2307
+ 5 0
s 2309
= 2310 178
add0 1
law 2312
refl 2308
law 2314
subst 2311 2307 1 2313 2315
addS 1 0
law 2317
subst 2306 2308 178 2316 2318
refl 2301
law 2320
subst 2305 2301 178 2319 2321
subst 2300 2301 201 2303 2322
refl 2273
law 2324
subst 2299 178 201 2323 2325
subst 2276 2277 2272 2298 2326
subst 2275 2273 2272 2327 2325
+ 51 109
+ 2329 1
+ 51 124
+ 2331 5
= 2332 1
+ 2331 1
= 2334 2289
+ 2278 1
+ 51 8
= 2336 2337
all 2338
spec 23 51 350
spec 2339 109 2340
spec 2335 1 2341
subst 2333 2281 2272 2287 2342
= 2261 13
= 2219 1
+ 109 51
spec 1665 51 1666
+ 124 51
= 1 2348
= 2348 1
+ 109 0
s 2351
+ 124 0
s 2353
= 2354 178
add0 109
law 2356
refl 2352
law 2358
subst 2355 2351 109 2357 2359
addS 109 0
law 2361
subst 2350 2352 2207 2360 2362
refl 2346
law 2364
subst 2349 2346 2207 2363 2365
subst 2345 2346 2329 2347 2366
refl 2208
law 2368
subst 2344 2207 2329 2367 2369
subst 2262 2330 2272 2343 2370
subst 2262 2272 2273 2328 2371
subst 2269 178 5 2270 2372
subst 2262 143 17 2268 2373
mp 2209 2260 2374
intro 2375
mp 2259 350 2376
intro 2377
gen 2378
mp 181 2255 2379
intro 2380
dne 2381
mp 2212 350 2382
intro 2383
= 109 1
= 109 110
= 1 5
refl 1
law 2388
subst 2387 1 0 350 2389
= 1 2351
refl 1957
law 2392
subst 2391 1957 17 1959 2393
subst 2386 0 1 2390 2394
subst 2385 25 5 350 2395
mp 37 350 2396
intro 2397
dne 2398
mp 2212 350 2399
intro 2400
mp 177 2384 2401
intro 2402
dne 2403
mp 2212 350 2404
intro 2405
gen 2406
mp 104 350 2407
intro 2408
dne 2409
intro 2410
intro 2411
gen 2412
gen 2413
mp 196 2253 2414
intro 2415
imp 171 86
= 8 153
imp 2418 86
all 2419
imp 2420 86
imp 2417 2421
all 2422
imp 191 2423
all 2424
imp 99 86
imp 2426 267
all 2427
ind 191
mp 99 350 1949
intro 2430
dne 2431
intro 2432
gen 2433
mp 2428 2429 2434
= 25 2207
imp 2436 86
all 2437
imp 2438 86
= 8 2219
imp 2440 86
all 2441
imp 2442 86
spec 160 1 350
spec 159 17 2444
= 125 5
imp 2446 86
all 2447
imp 2448 86
imp 2449 86
= 8 124
imp 2451 86
all 2452
imp 2453 86
imp 2450 2454
spec 2455 1 350
= 2220 6
imp 2457 86
all 2458
imp 2459 86
imp 2449 2460
spec 160 17 350
spec 2461 1 2462
mp 118 2463 350
subst 2228 178 5 2270 2464
mp 2212 350 2465
intro 2466
mp 1837 2456 2467
mp 1841 2445 2468
subst 2443 178 5 2270 2469
mp 2439 350 2470
intro 2471
gen 2472
mp 181 2255 2473
intro 2474
dne 2475
mp 2421 350 2476
intro 2477
= 8 2207
imp 2479 86
all 2480
imp 2481 86
spec 99 6 350
subst 2482 0 1 2390 2483
mp 2421 350 2484
intro 2485
mp 177 2478 2486
intro 2487
dne 2488
intro 2489
gen 2490
intro 2491
gen 2492
mp 2425 2435 2493
mp 192 2416 2494
intro 2495
= 178 0
imp 2497 86
= 6 178
imp 2499 86
all 2500
imp 2501 86
imp 2498 2502
imp 183 2503
all 2504
= 0 0
imp 2506 86
= 0 178
imp 2508 86
all 2509
imp 2510 86
imp 2507 2511
ind 183
mp 2506 350 2094
intro 2514
dne 2515
intro 2516
mp 2512 2513 2517
= 178 178
spec 2500 1 350
refl 178
law 2521
mp 2519 2520 2522
intro 2523
intro 2524
intro 2525
gen 2526
mp 2505 2518 2527
mp 184 2496 2528
intro 2529
mp 171 2234 350
spec 107 1 350
spec 106 5 2532
subst 1967 5 1 350 1969
mp 2387 2533 2534
mp 189 2531 2535
mp 2205 2206 2536
intro 2537
intro 2538
gen 2539
gen 2540
mp 175 2530 2541
intro 2542
nz 1
law 2544
+ 5 178
= 2546 2309
+ 1 6
= 2548 2307
= 6 0
imp 2549 2550
+ 1 153
= 2552 13
= 153 5
imp 2553 2554
all 2555
spec 46 178 350
spec 2556 0 2557
spec 2551 5 2558
+ 17 6
= 2560 1
+ 153 5
= 2562 1
= 1 1957
add0 5
law 2565
refl 2309
law 2567
subst 2564 2309 5 2566 2568
subst 2563 5 2309 2569 350
+ 51 13
= 1 2562
+ 51 17
+ 2573 5
= 2574 1
+ 51 18
= 2576 201
refl 2337
law 2578
subst 2577 8 13 1543 2579
+ 2573 1
+ 51 25
= 2581 2582
spec 2339 5 2340
spec 2583 1 2584
subst 2575 2337 2571 2580 2585
= 2562 13
= 153 1
spec 1541 51 1542
+ 17 51
= 1 2590
= 2590 1
s 1957
= 2593 178
refl 2310
law 2595
subst 2594 2309 5 2566 2596
addS 5 0
law 2598
subst 2592 2310 6 2597 2599
refl 2304
law 2601
subst 2591 2304 6 2600 2602
subst 2588 2304 2278 2589 2603
refl 7
law 2605
subst 2587 6 2278 2604 2606
subst 2563 2336 2571 2586 2607
subst 2572 7 2571 2608 2606
+ 5 201
+ 17 2278
= 2611 1
+ 17 201
= 2613 2582
+ 109 8
+ 5 110
= 2615 2616
all 2617
spec 34 5 350
spec 2618 51 2619
spec 2614 1 2620
subst 2612 2337 2571 2580 2621
= 2560 25
refl 2546
law 2624
subst 2623 178 201 2323 2625
subst 2561 2610 2571 2622 2626
subst 2561 2571 7 2609 2627
subst 2561 7 2309 2570 2628
mp 2547 2559 2629
mp 2497 2545 2630
mp 86 350 2631
intro 2632
gen 2633
mp 164 350 2634
intro 2635
dne 2636
intro 2637
gen 2638
mp 167 2543 2639
intro 2640
= 2208 153
imp 2642 86
all 2643
imp 2644 86
spec 2643 1 350
+ 2207 5
= 2647 178
= 1 143
refl 25
law 2650
subst 2649 25 5 350 2651
subst 1967 5 25 2652 1969
= 2647 1
+ 51 42
s 25
s 143
= 1 2657
= 2657 1
+ 42 51
+ 5 109
+ 2661 51
= 2662 1
+ 1 2573
= 2610 2337
spec 34 1 350
spec 33 51 2666
spec 2665 17 2667
+ 1 2590
+ 5 2346
= 2670 8
= 110 2271
spec 15 17 350
spec 2672 51 2673
refl 2669
law 2675
subst 2671 2590 2573 2674 2676
+ 2661 1
= 2678 2616
spec 23 1 350
spec 22 17 2680
spec 2679 51 2681
subst 2663 2669 2664 2677 2682
subst 2663 2664 2655 2668 2683
s 42
= 1 2662
+ 42 0
s 2687
+ 2661 0
s 2689
= 2690 178
add0 42
law 2692
refl 2688
law 2694
subst 2691 2687 42 2693 2695
addS 42 0
law 2697
subst 2663 2688 2685 2696 2698
refl 2660
law 2700
subst 2686 2660 2685 2699 2701
= 2657 178
spec 2672 1 2673
refl 2656
law 2705
subst 2703 25 42 2704 2706
subst 2659 2685 2660 2702 2707
subst 2659 2660 2655 2684 2708
subst 2658 2656 2655 2709 2706
+ 2329 5
= 2711 1
+ 51 143
= 2713 201
refl 2582
law 2715
subst 2714 25 42 2704 2716
= 2330 2281
spec 2339 17 2340
spec 2718 1 2719
subst 2712 2582 2655 2717 2720
= 2647 13
= 2207 1
= 1 2346
= 2346 1
= 2352 178
refl 2593
law 2727
subst 2726 1957 17 1959 2728
addS 17 0
law 2730
subst 2725 2593 153 2729 2731
refl 2590
law 2733
subst 2724 2590 153 2732 2734
subst 2723 2590 2573 2674 2735
refl 154
law 2737
subst 2722 153 2573 2736 2738
subst 2654 2581 2655 2721 2739
subst 2654 2655 2656 2710 2740
subst 2648 25 5 2653 2741
mp 155 2646 2742
intro 2743
mp 2645 350 2744
intro 2745
gen 2746
mp 104 350 2747
intro 2748
dne 2749
intro 2750
gen 2751
gen 2752
mp 161 2641 2753
intro 2754
spec 127 1 350
+ 110 5
= 2757 18
= 1590 110
= 1589 109
imp 2759 2760
+ 1345 1
= 2762 8
= 1345 5
imp 2763 2764
all 2765
spec 40 110 350
spec 2766 17 2767
spec 2761 5 2768
+ 1589 17
= 2770 1
+ 1 2661
+ 2263 5
= 1 2773
= 2773 1
+ 17 124
+ 2776 5
= 2777 1
+ 5 2271
spec 2618 1 2619
spec 32 109 2780
+ 17 1589
= 2782 25
refl 2616
law 2784
subst 2783 110 2271 2284 2785
+ 2776 1
+ 17 125
= 2787 2788
= 144 2615
all 2790
spec 23 5 350
spec 2791 109 2792
spec 2789 1 2793
subst 2778 2616 2779 2786 2794
subst 2778 2779 2772 2781 2795
= 2773 13
spec 1665 5 1666
refl 144
law 2799
subst 2797 143 2661 2798 2800
subst 2775 2678 2772 2796 2801
subst 2774 144 2772 2802 2800
+ 2271 5
+ 5 124
+ 2805 17
= 2806 1
+ 1 143
+ 5 2263
= 2809 8
refl 2808
law 2811
subst 2810 143 2661 2798 2812
+ 2805 1
+ 5 125
= 2814 2815
spec 22 109 2680
spec 2816 5 2817
subst 2807 2808 2772 2813 2818
= 2770 42
refl 2757
law 2821
subst 2820 110 2271 2284 2822
subst 2771 2804 2772 2819 2823
subst 2771 2772 144 2803 2824
subst 2771 144 18 350 2825
mp 2758 2769 2826
mp 111 2756 2827
intro 2828
mp 129 350 2829
intro 2830
gen 2831
mp 147 350 2832
intro 2833
dne 2834
intro 2835
gen 2836
gen 2837
gen 2838
mp 152 2755 2839
intro 2840
* 281 109
+ 2842 1
= 2843 130
imp 2844 86
all 2845
imp 2846 86
* 280 124
+ 2848 1
= 2849 2842
imp 2850 86
all 2851
imp 2852 86
* 5 109
+ 2854 1506
+ 2842 2855
= 2856 130
spec 2851 2855 350
* 17 124
+ 2859 61
+ 2848 2860
= 2861 379
= 1 281
+ 280 17
= 1 2864
refl 1601
law 2866
subst 2865 1601 124 350 2867
refl 124
law 2869
subst 2863 124 1601 2868 2870
* 2864 5
+ 2859 2872
+ 2848 2873
* 2864 1
= 2874 2875
= 1 1589
refl 110
law 2878
subst 2877 110 17 350 2879
subst 1570 17 110 2880 1572
= 2874 1
* 1 281
* 109 281
+ 2854 2884
+ 2883 2885
+ 61 2886
* 1601 110
* 2864 1589
= 1 2889
= 2889 1
+ 5 281
* 2892 2271
+ 17 280
* 2894 2805
= 2895 1
+ 61 2854
+ 2883 2884
+ 2897 2898
* 5 17
+ 2900 2859
* 5 280
* 124 280
+ 2902 2903
+ 2901 2904
= 2905 1
+ 2854 2898
+ 61 2907
+ 2859 2904
+ 2900 2909
+ 2900 1
= 2910 2911
+ 2902 1
+ 2859 2913
+ 2859 1
+ 2902 2915
= 2914 2916
+ 2884 8
+ 2884 1
+ 5 2919
= 2918 2920
all 2921
spec 34 2854 350
spec 2922 2883 2923
spec 2917 2884 2924
refl 2908
law 2926
subst 2912 2907 2886 2925 2927
+ 2901 1
+ 2900 2915
= 2929 2930
* 17 109
+ 2932 5
+ 2933 1
+ 2932 8
= 2934 2935
all 2936
spec 23 61 350
spec 2937 2854 2938
spec 2931 2898 2939
subst 2906 2908 2887 2928 2940
* 5 2271
* 281 2271
+ 2942 2943
* 17 2805
* 280 2805
+ 2945 2946
= 2947 1
+ 2897 2943
+ 2901 2946
= 2950 2929
= 2946 1
+ 1521 2842
+ 472 2848
= 2954 1
+ 2883 2842
+ 2902 2848
= 2957 2913
spec 360 109 361
refl 2956
law 2960
subst 2958 2842 2884 2959 2961
+ 1 2848
= 2954 2963
spec 360 1 361
refl 2953
law 2966
subst 2964 1521 2883 2965 2967
subst 2955 2956 2898 2962 2968
spec 1898 1 1899
spec 2036 109 2970
subst 2952 2953 2898 2969 2971
refl 2949
law 2973
subst 2951 2943 2898 2972 2974
+ 1 2946
= 2947 2976
= 2945 1
+ 56 2854
+ 66 2859
+ 1 2859
= 2980 2981
= 67 928
spec 63 5 350
spec 2983 1 2984
refl 2979
law 2986
subst 2982 56 61 2985 2987
* 109 8
+ 132 224
= 2989 2990
all 2991
spec 71 5 350
spec 2992 1 2993
spec 69 109 2994
subst 2978 2979 2897 2988 2995
refl 2944
law 2997
subst 2977 2942 2897 2996 2998
subst 2948 2949 2899 2975 2999
* 2894 1
+ 67 358
= 3001 3002
* 143 1
+ 224 56
= 3004 3005
all 3006
spec 77 5 350
spec 3007 281 3008
spec 3003 2271 3009
subst 2896 2944 2899 3000 3010
subst 2896 2899 2887 2941 3011
* 2892 110
* 2894 1589
= 3014 3001
refl 3013
law 3016
subst 3015 110 2271 2284 3017
* 1 1589
= 2889 3019
+ 1 280
= 1793 3021
spec 15 281 350
spec 3022 5 3023
refl 2888
law 3025
subst 3020 1601 2892 3024 3026
subst 2891 3013 2893 3018 3027
subst 2891 2893 2887 3012 3028
subst 2890 2888 2887 3029 3026
+ 2883 2854
+ 61 3031
+ 2884 3032
+ 2902 2859
+ 2900 3034
+ 2903 3035
= 3036 1
+ 2884 3031
+ 61 3038
+ 2903 3034
+ 2900 3040
= 3041 2911
= 3040 1
+ 2884 2854
+ 2883 3044
+ 2903 2859
+ 2902 3046
= 3047 2913
+ 2903 1
+ 1 2903
= 3049 3050
spec 15 2884 350
spec 3051 2854 3052
refl 3045
law 3054
subst 3048 3044 2885 3053 3055
+ 2903 2913
+ 2902 3049
= 3057 3058
* 281 296
+ 3060 8
+ 3060 1
+ 5 3062
= 3061 3063
all 3064
spec 34 2884 350
spec 3065 2883 3066
spec 3059 2854 3067
subst 3043 3045 2886 3056 3068
refl 3039
law 3070
subst 3042 3038 2886 3069 3071
+ 2903 2911
+ 2900 3049
= 3073 3074
spec 3065 61 3066
spec 3075 3031 3076
subst 3037 3039 2887 3072 3077
* 1601 1
+ 2854 3079
+ 2884 3080
+ 2903 2873
= 3082 3049
= 2873 1
+ 61 2883
+ 2854 3085
+ 2900 2902
+ 2859 3087
= 3088 1
+ 2854 2883
+ 61 3090
+ 2859 2902
+ 2900 3092
= 3093 2911
= 2915 2981
spec 15 2854 350
spec 3095 2883 3096
refl 3091
law 3098
subst 3094 3090 3031 3097 3099
+ 2859 2911
= 3101 2930
spec 2922 61 2923
spec 3102 2883 3103
subst 3089 3091 3032 3100 3104
= 2873 2915
= 2872 1
* 2892 1
* 2894 5
= 3109 1
+ 56 1521
+ 66 472
= 3112 1
+ 61 1521
+ 2900 472
= 3115 2911
refl 3114
law 3117
subst 3116 1521 2883 2965 3118
= 3112 1866
refl 3111
law 3121
subst 3120 56 61 2985 3122
subst 3113 3114 3085 3119 3123
spec 3003 1 3009
subst 3110 3111 3085 3124 3125
= 2872 61
refl 3079
law 3128
subst 3127 1601 2892 3024 3129
subst 3107 3108 3085 3126 3130
refl 3080
law 3132
subst 3106 3079 3085 3131 3133
subst 3084 3086 3032 3105 3134
refl 3081
law 3136
subst 3083 3080 3032 3135 3137
+ 1 2873
= 2874 3139
+ 2842 3080
refl 3141
law 3142
subst 3140 2842 2884 2959 3143
subst 2882 3081 3033 3138 3144
subst 2882 3033 2887 3078 3145
subst 2882 2887 2888 3030 3146
subst 2876 110 17 2881 3147
subst 2862 1601 124 2871 3148
mp 2857 2858 3149
intro 3150
mp 2853 350 3151
intro 3152
gen 3153
mp 113 350 3154
intro 3155
dne 3156
mp 2847 350 3157
intro 3158
gen 3159
mp 128 350 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
gen 3167
gen 3168
mp 142 2841 3169
intro 3170
= 125 17
imp 3172 86
all 3173
imp 3174 86
= 1607 109
imp 3176 86
all 3177
imp 3178 86
+ 124 8
= 3180 17
spec 3177 8 350
+ 281 18
= 3183 1
= 3183 13
= 1 124
= 1 1345
refl 1589
law 3188
subst 3187 1589 109 350 3189
refl 109
law 3191
subst 3186 109 1589 3190 3192
+ 1 2805
+ 1345 5
= 1 3195
= 3195 1
+ 17 281
+ 3198 5
= 3199 1
+ 5 1108
spec 32 124 2780
+ 17 1601
= 3203 25
= 1607 1044
spec 15 124 350
spec 3205 1 3206
refl 2815
law 3208
subst 3204 125 1108 3207 3209
+ 3198 1
+ 17 1607
= 3211 3212
spec 2791 124 2792
spec 3213 1 3214
subst 3200 2815 3201 3210 3215
subst 3200 3201 3194 3202 3216
= 3195 13
spec 3205 5 3206
refl 1590
law 3220
subst 3218 1589 2805 3219 3221
subst 3197 2814 3194 3217 3222
subst 3196 1590 3194 3223 3221
+ 124 13
+ 281 1501
= 3226 1
+ 1 1589
+ 5 1345
= 3229 8
refl 3228
law 3231
subst 3230 1589 2805 3219 3232
+ 280 8
+ 5 1793
= 3234 3235
all 3236
spec 34 124 350
spec 3237 1 3238
spec 2293 5 3239
subst 3227 3228 3194 3233 3240
= 3183 1607
refl 3180
law 3243
subst 3242 8 13 1543 3244
subst 3184 3225 3194 3241 3245
subst 3184 3194 1590 3224 3246
subst 3185 1589 109 3193 3247
subst 3184 110 17 2881 3248
mp 3181 3182 3249
intro 3250
mp 3179 350 3251
intro 3252
gen 3253
mp 113 350 3254
intro 3255
dne 3256
mp 3175 350 3257
intro 3258
gen 3259
mp 113 350 3260
intro 3261
dne 3262
intro 3263
intro 3264
gen 3265
gen 3266
gen 3267
mp 123 3171 3268
intro 3269
= 2309 1
spec 103 0 350
= 1957 1
subst 3273 5 1 350 2566
mp 3271 3272 3274
intro 3275
intro 3276
gen 3277
gen 3278
mp 108 3270 3279
intro 3280
spec 97 1 350
spec 3 1 350
mp 3 3282 3283
intro 3284
gen 3285
mp 100 3281 3286
intro 3287
= 2307 1
spec 92 0 350
mp 3289 3290 2313
intro 3291
gen 3292
mp 95 3288 3293
intro 3294
* 1 0
= 3296 0
spec 87 0 350
mul0 1
law 3299
mp 3297 3298 3300
intro 3301
gen 3302
mp 90 3295 3303
intro 3304
* 66 178
* 5 178
* 17 3307
= 3306 3308
imp 81 3309
all 3310
* 56 0
* 5 3296
= 3312 3313
ind 81
* 66 0
= 3316 1
* 5 0
* 17 0
= 3319 67
= 1 3318
refl 3296
law 3322
subst 3321 3296 0 3300 3323
refl 3318
law 3325
subst 3320 0 3296 3324 3326
= 1 3319
mul0 5
law 3329
subst 3328 3318 0 3330 3326
subst 2064 3318 3313 3327 3331
mul0 56
law 3333
subst 3317 0 3313 3332 3334
mp 3314 3315 3335
* 1332 6
= 3337 1
+ 79 66
* 1332 5
+ 3340 1332
= 3341 1
+ 80 66
* 109 66
+ 3344 1332
= 3345 1
+ 56 5
* 17 3347
+ 66 17
* 109 3349
= 3350 224
* 17 6
= 1 3352
mulS 5 1
law 3354
refl 3307
law 3356
subst 3353 3307 3347 3355 3357
refl 3348
law 3359
subst 3351 3347 3307 3358 3360
= 1 3350
+ 66 1
* 109 3363
+ 3344 224
= 3364 3365
= 2013 2018
all 3367
spec 71 17 350
spec 3368 56 3369
spec 3366 5 3370
subst 3362 3348 3343 3371 3360
subst 3346 3348 3308 3361 3372
+ 1 1332
= 3341 3374
refl 3339
law 3376
subst 3375 79 80 350 3377
subst 3342 3343 3308 3373 3378
mulS 66 1
law 3380
subst 3338 3339 3308 3379 3381
intro 3382
gen 3383
mp 3311 3336 3384
gen 3385
gen 3386
mp 84 3305 3387
intro 3388
* 243 5
= 3390 1
* 1 18
* 5 243
= 3393 1
+ 928 61
+ 2854 2900
= 3396 1
+ 67 61
+ 132 2900
+ 132 1
= 3399 3400
spec 63 1 350
spec 62 5 3402
refl 3398
law 3404
subst 3401 61 56 3403 3405
+ 1 2900
= 3396 3407
spec 62 17 3402
refl 3395
law 3410
subst 3408 928 67 3409 3411
subst 3397 3398 74 3406 3412
* 5 110
+ 2854 56
= 3414 3415
spec 71 1 350
spec 70 17 3417
spec 3416 5 3418
subst 3394 3395 74 3413 3419
* 243 1
* 1 243
= 3421 3422
spec 63 18 350
spec 3423 1 3424
subst 3391 3392 74 3420 3425
gen 3426
gen 3427
gen 3428
mp 78 3389 3429
intro 3430
* 17 2546
* 17 178
+ 66 3433
= 3432 3434
imp 69 3435
all 3436
* 5 2307
+ 56 3318
= 3438 3439
ind 69
* 17 2309
= 3442 1
= 66 1
+ 56 0
+ 66 0
= 3446 3363
refl 3445
law 3448
subst 3447 0 3318 3331 3449
= 1 3446
add0 56
law 3452
subst 3451 3445 56 3453 3449
subst 3444 3445 3439 3450 3454
= 3442 67
refl 3438
law 3457
subst 3456 2307 1 2313 3458
subst 3443 56 3439 3455 3459
mp 3440 3441 3460
* 109 2560
= 3462 1
* 17 9
s 18
* 109 3465
= 3466 1
+ 65 17
* 109 18
+ 3469 109
= 3470 1
+ 68 17
+ 1332 132
+ 3473 109
= 3474 1
+ 67 17
+ 66 3476
+ 132 109
+ 1332 3478
+ 1332 1
= 3479 3480
* 109 6
= 1 3482
mulS 17 1
law 3484
refl 3433
law 3486
subst 3483 3433 3476 3485 3487
refl 3477
law 3489
subst 3481 3476 3433 3488 3490
+ 3473 1
+ 1332 3400
= 3492 3493
+ 284 5
+ 3495 1
+ 284 8
= 3496 3497
all 3498
spec 23 66 350
spec 3499 67 3500
spec 3494 17 3501
subst 3475 3477 3434 3491 3502
= 3470 2271
refl 3468
law 3505
subst 3504 65 68 350 3506
subst 3471 3472 3434 3503 3507
mulS 17 8
law 3509
subst 3467 3468 3434 3508 3510
= 3462 224
addS 5 1
law 3513
refl 3432
law 3515
subst 3512 2546 9 3514 3516
subst 3463 3464 3434 3511 3517
intro 3518
gen 3519
mp 3437 3461 3520
gen 3521
gen 3522
mp 72 3431 3523
intro 3524
* 178 5
= 3307 3526
imp 62 3527
all 3528
= 3296 48
ind 62
= 3318 1
* 0 5
= 1 3533
spec 49 1 350
refl 48
law 3536
subst 3534 48 0 3535 3537
subst 3532 0 48 3538 3300
mp 3530 3531 3539
= 3352 1
= 3349 1
+ 61 5
* 6 17
= 1 3544
spec 59 1 350
spec 58 5 3546
refl 3526
law 3548
subst 3545 3526 3543 3547 3549
= 3349 42
refl 3347
law 3552
subst 3551 56 61 350 3553
subst 3542 3543 3526 3550 3554
subst 3541 3347 3526 3555 3355
intro 3556
gen 3557
mp 3529 3540 3558
gen 3559
mp 64 3525 3560
intro 3561
* 6 178
+ 3307 178
= 3563 3564
imp 58 3565
all 3566
* 178 0
+ 3296 0
= 3568 3569
ind 58
* 6 0
= 3572 1
+ 3318 0
= 1 3574
add0 3296
law 3576
refl 3569
law 3578
subst 3575 3569 3296 3577 3579
subst 2064 3296 3569 3580 3324
mul0 178
law 3582
subst 3573 0 3569 3581 3583
mp 3570 3571 3584
* 153 6
= 3586 1
+ 55 6
* 153 5
+ 3589 153
= 3590 1
+ 57 6
+ 66 5
+ 3593 153
= 3594 1
+ 57 5
s 3596
+ 3593 17
s 3598
= 3599 1
+ 3347 1
s 3601
+ 3349 5
s 3603
= 3604 1
+ 3347 178
+ 3349 6
= 3607 2548
refl 3606
law 3609
subst 3608 3347 3307 3358 3610
= 1 3607
addS 3347 1
law 3613
subst 3612 3606 3602 3614 3610
subst 3605 3606 3564 3611 3615
= 3599 178
+ 3593 1
+ 3363 5
= 3618 3619
+ 1332 5
+ 3621 1
+ 3480 5
= 3622 3623
all 3624
spec 29 56 350
spec 3625 1 3626
spec 3620 5 3627
refl 3597
law 3629
subst 3617 3596 3601 3628 3630
subst 3600 3602 3564 3616 3631
addS 57 5
law 3633
subst 3595 3597 3564 3632 3634
= 3590 2552
refl 3588
law 3637
subst 3636 55 57 350 3638
subst 3591 3592 3564 3635 3639
mulS 6 1
law 3641
subst 3587 3588 3564 3640 3642
intro 3643
gen 3644
mp 3567 3585 3645
gen 3646
mp 60 3562 3647
intro 3648
* 51 178
= 3650 178
imp 53 3651
all 3652
* 51 0
= 3654 0
ind 53
mul0 51
law 3657
mp 3655 3656 3658
* 51 6
= 3660 1
+ 52 51
* 51 5
+ 3663 51
= 3664 1
+ 52 0
s 3666
+ 3663 0
s 3668
= 3669 1
s 52
s 3663
= 3672 178
refl 3671
law 3674
subst 3673 52 1 350 3675
= 3669 178
add0 52
law 3678
refl 3667
law 3680
subst 3677 3666 52 3679 3681
subst 3670 3671 178 3676 3682
addS 52 0
law 3684
subst 3665 3667 178 3683 3685
mulS 51 1
law 3687
subst 3661 3662 178 3686 3688
intro 3689
gen 3690
mp 3653 3659 3691
mp 54 3649 3692
intro 3693
* 0 178
= 3695 0
imp 49 3696
all 3697
* 0 0
= 3699 0
ind 49
mul0 0
law 3702
mp 3700 3701 3703
* 0 6
= 3705 1
+ 48 0
+ 3533 0
= 3708 1
add0 48
law 3710
subst 3709 48 0 350 3711
mulS 0 1
law 3713
subst 3706 3707 0 3712 3714
intro 3715
gen 3716
mp 3698 3704 3717
mp 50 3694 3718
intro 3719
= 110 25
= 109 17
imp 3721 3722
= 125 8
= 124 5
imp 3724 3725
all 3726
spec 40 17 350
spec 3727 5 3728
spec 3723 1 3729
= 143 1
= 2661 1
spec 14 5 2302
subst 3732 13 8 3733 350
subst 3731 42 8 3734 2704
mp 36 3730 3735
intro 3736
gen 3737
gen 3738
gen 3739
mp 47 3720 3740
intro 3741
+ 17 178
= 3743 2546
imp 3744 37
imp 38 3745
all 3746
= 2309 2307
imp 3748 101
ind 38
subst 3273 2307 1 2313 350
subst 2235 2309 1 3751 2569
intro 3752
mp 3749 3750 3753
= 2656 9
inj 25 8
law 3756
+ 109 6
= 3758 1
subst 3759 2546 9 3514 350
= 1 3758
addS 17 1
law 3762
refl 3743
law 3764
subst 3761 3743 2656 3763 3765
subst 2659 3743 9 3760 3766
mp 3755 3757 3767
mp 36 350 3768
intro 3769
intro 3770
gen 3771
mp 3747 3754 3772
gen 3773
gen 3774
mp 41 3742 3775
intro 3776
+ 109 18
= 3778 1
+ 243 5
= 3780 1
+ 1501 1
+ 1655 1
+ 17 110
= 3783 3784
spec 2791 17 2792
spec 3785 1 3786
= 3780 13
spec 2672 5 2673
refl 19
law 3790
subst 3788 18 1501 3789 3791
subst 3781 3782 31 3787 3792
= 1 3780
+ 243 1
+ 109 25
= 3795 3796
= 1590 3180
all 3798
spec 23 17 350
spec 3799 5 3800
spec 3797 1 3801
subst 3794 19 20 3802 3791
subst 3779 19 31 3793 3803
gen 3804
gen 3805
gen 3806
mp 35 3777 3807
intro 3808
+ 17 13
+ 143 17
= 1 3811
spec 3799 1 3800
spec 2790 5 3813
refl 26
law 3815
subst 3812 26 3810 3814 3816
= 3778 110
refl 20
law 3819
subst 3818 8 13 1543 3820
subst 3779 3810 26 3817 3821
subst 3781 20 26 3822 3802
gen 3823
gen 3824
gen 3825
mp 30 3809 3826
intro 3827
+ 18 178
+ 17 2546
= 3829 3830
imp 21 3831
all 3832
+ 8 0
+ 5 2307
= 3834 3835
ind 21
+ 18 0
= 3838 1
= 18 25
= 1 2309
refl 2307
law 3842
subst 3841 2307 1 2313 3843
refl 8
law 3845
subst 3840 1 2307 3844 3846
add0 8
law 3848
subst 3839 8 3835 3847 3849
mp 3836 3837 3850
+ 243 6
= 3852 1
s 19
s 3780
= 3855 1
s 20
s 3778
= 3858 1
+ 17 9
+ 109 3465
= 3861 110
= 1 2560
subst 3863 2546 9 3514 2625
refl 3860
law 3865
subst 3862 9 2546 3864 3866
= 1 3861
addS 17 8
law 3869
subst 3868 3860 3857 3870 3866
subst 3859 3860 3830 3867 3871
= 3855 178
refl 3854
law 3874
subst 3873 19 20 350 3875
subst 3856 3857 3830 3872 3876
addS 18 1
law 3878
subst 3853 3854 3830 3877 3879
intro 3880
gen 3881
mp 3833 3851 3882
gen 3883
gen 3884
mp 24 3828 3885
intro 3886
+ 178 5
= 2546 3888
imp 14 3889
all 3890
= 2307 2
ind 14
= 1 1591
refl 2
law 3895
subst 3894 2 1 3283 3896
subst 3271 1 2 3897 2313
mp 3892 3893 3898
= 3465 1
s 13
+ 6 17
= 1 3902
spec 11 1 350
spec 10 5 3904
refl 3888
law 3906
subst 3903 3888 3901 3905 3907
= 3465 178
refl 9
law 3910
subst 3909 8 13 350 3911
subst 3900 3901 3888 3908 3912
subst 2561 9 3888 3913 3514
intro 3914
gen 3915
mp 3891 3899 3916
gen 3917
mp 16 3887 3918
intro 3919
+ 6 178
s 2546
= 3921 3922
imp 10 3923
all 3924
+ 178 0
= 3926 2308
ind 10
+ 6 0
= 3929 1
subst 2499 1 2307 3844 2522
add0 178
law 3932
subst 3930 178 2308 3931 3933
mp 3927 3928 3934
+ 153 6
= 3936 1
s 7
s 2562
= 3939 1
s 9
s 3465
= 3942 178
refl 3941
law 3944
subst 3943 9 2546 3864 3945
= 3939 178
refl 3938
law 3948
subst 3947 7 9 350 3949
subst 3940 3941 3922 3946 3950
addS 6 1
law 3952
subst 3937 3938 3922 3951 3953
intro 3954
gen 3955
mp 3925 3935 3956
gen 3957
mp 12 3920 3958
intro 3959
+ 0 178
= 3961 178
imp 3 3962
all 3963
+ 0 0
= 3965 0
ind 3
add0 0
law 3968
mp 3966 3967 3969
+ 0 6
= 3971 1
s 2
s 1591
= 3974 178
refl 3973
law 3976
subst 3975 2 1 350 3977
addS 0 1
law 3979
subst 3972 3973 178 3978 3980
intro 3981
gen 3982
mp 3964 3970 3983
mp 4 3960 3984"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n7) + (n2 * n6)) + n5) = (((n1 * n7) + (n3 * n6)) + n4)) → (((∀ n9 : Nat, (((n8 * n9) = ((n0 + n1) * n7)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = (n4 + n5)) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = ((n2 + n3) * n6)) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n7) + (n2 * n6)) + n5) = (((n1 * n7) + (n3 * n6)) + n4)) → ((∃ n9 : Nat, ((n8 * n9) = ((n0 + n1) * n7))) → ((∃ n9 : Nat, ((n8 * n9) = (n4 + n5))) → (∃ n9 : Nat, ((n8 * n9) = ((n2 + n3) * n6)))))))))))))))))) :=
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
