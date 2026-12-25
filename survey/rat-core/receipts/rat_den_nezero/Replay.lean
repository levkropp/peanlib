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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 2 0
imp 10 6
imp 9 11
all 12"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
s 17
+ 118 1
= 119 5
imp 120 90
all 121
imp 122 90
imp 88 90
imp 123 124
all 125
all 126
= 0 1
+ 51 1
= 129 5
imp 130 90
all 131
imp 132 90
imp 128 90
imp 133 134
hyp
spec 126 0 136
spec 135 1 137
mp 133 138 136
= 1 5
refl 1
law 141
subst 140 1 0 136 142
mp 128 139 143
intro 144
intro 145
gen 146
intro 147
= 119 17
imp 149 90
all 150
imp 151 90
spec 116 5 136
= 8 17
imp 154 90
all 155
imp 156 90
s 97
+ 158 1
= 159 17
imp 160 90
all 161
imp 162 90
= 159 5
imp 164 90
all 165
imp 166 90
imp 93 167
imp 163 168
v n4
s 170
+ 171 1
= 172 17
imp 173 90
all 174
imp 175 90
= 172 5
imp 177 90
all 178
imp 179 90
imp 93 180
imp 176 181
all 182
spec 110 6 136
spec 183 1 184
spec 169 5 185
mp 123 186 136
spec 95 1 136
spec 94 5 188
= 1 17
refl 5
law 191
subst 190 5 1 136 192
mp 140 189 193
mp 157 187 194
mp 152 153 195
intro 196
intro 197
gen 198
gen 199
mp 127 148 200
intro 201
s 1
= 203 0
nz 1
law 205
+ 5 203
+ 5 0
= 207 208
+ 1 6
+ 1 0
= 210 211
= 6 0
imp 212 213
+ 1 118
= 215 13
= 118 5
imp 216 217
all 218
spec 46 203 136
spec 219 0 220
spec 214 5 221
+ 17 6
= 223 1
+ 118 5
= 225 1
+ 17 0
= 1 227
add0 5
law 229
refl 208
law 231
subst 228 208 5 230 232
subst 226 5 208 233 136
+ 51 13
= 1 225
+ 51 5
+ 237 1
+ 51 17
+ 239 5
= 240 1
+ 51 8
+ 51 18
= 243 129
= 25 42
spec 15 5 136
spec 245 1 246
refl 242
law 248
subst 244 8 13 247 249
+ 239 1
+ 51 25
= 251 252
= 238 242
all 254
spec 23 51 136
spec 255 5 256
spec 253 1 257
subst 241 242 235 250 258
= 225 13
= 118 1
+ 5 51
spec 245 51 246
+ 17 51
= 1 264
= 264 1
s 208
s 227
= 268 203
refl 267
law 270
subst 269 208 5 230 271
addS 5 0
law 273
subst 266 267 6 272 274
refl 262
law 276
subst 265 262 6 275 277
subst 261 262 237 263 278
refl 7
law 280
subst 260 6 237 279 281
subst 226 238 235 259 282
subst 236 7 235 283 281
+ 5 129
+ 17 237
= 286 1
+ 17 129
= 288 252
+ 97 8
+ 5 98
= 290 291
all 292
spec 34 5 136
spec 293 51 294
spec 289 1 295
subst 287 242 235 250 296
= 223 25
= 6 1
+ 1 51
spec 15 1 136
spec 14 51 301
= 1 262
= 262 1
s 211
= 267 203
add0 1
law 307
refl 305
law 309
subst 306 211 1 308 310
addS 1 0
law 312
subst 304 305 203 311 313
refl 300
law 315
subst 303 300 203 314 316
subst 299 300 129 302 317
refl 207
law 319
subst 298 203 129 318 320
subst 224 285 235 297 321
subst 224 235 7 284 322
subst 224 7 208 234 323
mp 209 222 324
mp 204 206 325
mp 90 136 326
intro 327
gen 328
mp 114 136 329
intro 330
dne 331
intro 332
gen 333
mp 117 202 334
intro 335
+ 170 1
= 337 17
imp 338 90
all 339
imp 340 90
v n5
+ 342 1
= 343 97
imp 344 90
all 345
imp 346 90
+ 170 8
= 348 17
spec 345 8 136
+ 342 18
= 351 1
= 1 97
+ 170 5
= 1 354
refl 98
law 356
subst 355 98 17 136 357
refl 17
law 359
subst 353 17 98 358 360
= 351 13
= 1 170
+ 342 17
= 1 364
refl 354
law 366
subst 365 354 97 136 367
refl 97
law 369
subst 363 97 354 368 370
+ 5 170
+ 1 372
+ 354 1
+ 364 5
= 1 375
= 375 1
+ 372 1
+ 17 342
+ 379 5
= 380 1
+ 1 170
+ 5 382
spec 293 1 294
spec 32 170 384
+ 5 337
+ 342 5
+ 17 387
= 388 25
+ 1 342
= 343 390
spec 15 170 136
spec 391 1 392
refl 386
law 394
subst 389 337 382 393 395
+ 379 1
+ 17 343
= 397 398
+ 97 5
+ 400 1
= 401 290
all 402
spec 23 5 136
spec 403 170 404
spec 399 1 405
subst 381 386 383 396 406
subst 381 383 373 385 407
= 375 13
spec 391 5 392
refl 374
law 411
subst 409 354 372 410 412
subst 377 378 373 408 413
subst 376 374 373 414 412
+ 170 13
+ 5 17
+ 342 417
= 418 1
+ 1 354
+ 5 364
= 421 8
refl 420
law 423
subst 422 354 372 410 424
+ 342 8
+ 5 343
= 426 427
v n6
+ 429 8
+ 429 1
+ 5 431
= 430 432
all 433
spec 34 170 136
spec 434 1 435
spec 428 5 436
subst 419 420 373 425 437
= 351 343
refl 348
law 440
subst 439 8 13 247 441
subst 352 416 373 438 442
subst 352 373 374 415 443
subst 362 354 97 371 444
subst 352 98 17 361 445
mp 349 350 446
intro 447
mp 347 136 448
intro 449
gen 450
mp 101 136 451
intro 452
dne 453
mp 341 136 454
intro 455
gen 456
mp 101 136 457
intro 458
dne 459
intro 460
intro 461
gen 462
gen 463
gen 464
mp 111 336 465
intro 466
= 208 1
spec 91 0 136
= 227 1
subst 470 5 1 136 230
mp 468 469 471
intro 472
intro 473
gen 474
gen 475
mp 96 467 476
intro 477
* 69 203
* 5 203
* 17 480
= 479 481
imp 84 482
all 483
* 59 0
* 1 0
* 5 486
= 485 487
ind 84
* 69 0
= 490 1
* 5 0
* 17 0
= 493 70
= 1 492
mul0 1
law 496
refl 486
law 498
subst 495 486 0 497 499
refl 492
law 501
subst 494 0 486 500 502
= 1 493
mul0 5
law 505
subst 504 492 0 506 502
subst 128 492 487 503 507
mul0 59
law 509
subst 491 0 487 508 510
mp 488 489 511
* 97 17
* 513 6
= 514 1
+ 82 69
* 513 5
+ 517 513
= 518 1
+ 83 69
* 97 69
+ 521 513
= 522 1
+ 59 5
* 17 524
+ 69 17
* 97 526
* 97 1
= 527 528
* 17 6
= 1 530
mulS 5 1
law 532
refl 480
law 534
subst 531 480 524 533 535
refl 525
law 537
subst 529 524 480 536 538
= 1 527
+ 69 1
* 97 541
+ 521 528
= 542 543
* 170 8
* 170 5
* 170 1
+ 546 547
= 545 548
all 549
spec 74 17 136
spec 550 59 551
spec 544 5 552
subst 540 525 520 553 538
subst 523 525 481 539 554
+ 1 513
= 518 556
refl 516
law 558
subst 557 82 83 136 559
subst 519 520 481 555 560
mulS 69 1
law 562
subst 515 516 481 561 563
intro 564
gen 565
mp 484 512 566
gen 567
gen 568
mp 87 478 569
intro 570
+ 97 17
* 572 5
= 573 1
* 1 18
* 5 572
= 576 1
* 1 17
+ 578 64
* 5 97
* 5 17
+ 580 581
= 582 1
+ 70 64
* 97 5
+ 585 581
+ 585 1
= 586 587
spec 66 1 136
spec 65 5 589
refl 584
law 591
subst 588 64 59 590 592
+ 1 581
= 582 594
spec 65 17 589
refl 579
law 597
subst 595 578 70 596 598
subst 583 584 77 593 599
* 5 98
+ 580 59
= 601 602
spec 74 1 136
spec 73 17 604
spec 603 5 605
subst 577 579 77 600 606
* 572 1
* 1 572
= 608 609
spec 66 18 136
spec 610 1 611
subst 574 575 77 607 612
gen 613
gen 614
gen 615
mp 81 571 616
intro 617
* 17 207
* 17 203
+ 69 620
= 619 621
imp 72 622
all 623
* 5 211
+ 59 492
= 625 626
ind 72
* 17 208
= 629 1
= 69 1
+ 59 0
+ 69 0
= 633 541
refl 632
law 635
subst 634 0 492 507 636
= 1 633
add0 59
law 639
subst 638 632 59 640 636
subst 631 632 626 637 641
= 629 70
refl 625
law 644
subst 643 211 1 308 645
subst 630 59 626 642 646
mp 627 628 647
* 97 223
= 649 1
* 17 9
s 18
* 97 652
= 653 1
+ 68 17
* 97 18
+ 656 97
= 657 1
+ 71 17
+ 513 585
+ 660 97
= 661 1
+ 70 17
+ 69 663
+ 585 97
+ 513 665
+ 513 1
= 666 667
* 97 6
= 1 669
mulS 17 1
law 671
refl 620
law 673
subst 670 620 663 672 674
refl 664
law 676
subst 668 663 620 675 677
+ 660 1
+ 513 587
= 679 680
* 170 97
+ 682 5
+ 683 1
+ 682 8
= 684 685
all 686
spec 23 69 136
spec 687 70 688
spec 681 17 689
subst 662 664 621 678 690
+ 1 97
= 657 692
refl 655
law 694
subst 693 68 71 136 695
subst 658 659 621 691 696
mulS 17 8
law 698
subst 654 655 621 697 699
= 649 528
addS 5 1
law 702
refl 619
law 704
subst 701 207 9 703 705
subst 650 651 621 700 706
intro 707
gen 708
mp 624 648 709
gen 710
gen 711
mp 75 618 712
intro 713
* 203 5
= 480 715
imp 65 716
all 717
= 486 48
ind 65
= 492 1
* 0 5
= 1 722
spec 49 1 136
refl 48
law 725
subst 723 48 0 724 726
subst 721 0 48 727 497
mp 719 720 728
= 530 1
= 526 1
+ 64 5
* 6 17
= 1 733
spec 62 1 136
spec 61 5 735
refl 715
law 737
subst 734 715 732 736 738
= 526 42
refl 524
law 741
subst 740 59 64 136 742
subst 731 732 715 739 743
subst 730 524 715 744 533
intro 745
gen 746
mp 718 729 747
gen 748
mp 67 714 749
intro 750
* 6 203
+ 480 203
= 752 753
imp 61 754
all 755
* 203 0
+ 486 0
= 757 758
ind 61
* 6 0
= 761 1
+ 492 0
= 1 763
add0 486
law 765
refl 758
law 767
subst 764 758 486 766 768
subst 128 486 758 769 500
mul0 203
law 771
subst 762 0 758 770 772
mp 759 760 773
* 118 6
= 775 1
+ 58 6
* 118 5
+ 778 118
= 779 1
+ 60 6
+ 69 5
+ 782 118
= 783 1
+ 60 5
s 785
+ 782 17
s 787
= 788 1
+ 524 1
s 790
+ 526 5
s 792
= 793 1
+ 524 203
+ 526 6
= 796 210
refl 795
law 798
subst 797 524 480 536 799
= 1 796
addS 524 1
law 802
subst 801 795 791 803 799
subst 794 795 753 800 804
= 788 203
+ 782 1
+ 541 5
= 807 808
+ 513 5
+ 810 1
+ 667 5
= 811 812
all 813
spec 29 59 136
spec 814 1 815
spec 809 5 816
refl 786
law 818
subst 806 785 790 817 819
subst 789 791 753 805 820
addS 60 5
law 822
subst 784 786 753 821 823
= 779 215
refl 777
law 826
subst 825 58 60 136 827
subst 780 781 753 824 828
mulS 6 1
law 830
subst 776 777 753 829 831
intro 832
gen 833
mp 756 774 834
gen 835
mp 63 751 836
intro 837
* 51 203
= 839 203
imp 56 840
all 841
* 51 0
= 843 0
ind 56
mul0 51
law 846
mp 844 845 847
* 51 6
= 849 1
+ 55 51
* 51 5
+ 852 51
= 853 1
+ 55 0
s 855
+ 852 0
s 857
= 858 1
s 55
s 852
= 861 203
refl 860
law 863
subst 862 55 1 136 864
= 858 203
add0 55
law 867
refl 856
law 869
subst 866 855 55 868 870
subst 859 860 203 865 871
addS 55 0
law 873
subst 854 856 203 872 874
mulS 51 1
law 876
subst 850 851 203 875 877
intro 878
gen 879
mp 842 848 880
mp 57 838 881
intro 882
* 5 51
= 884 1
+ 486 1
+ 492 5
= 887 1
spec 3 1 136
= 887 13
refl 886
law 891
subst 890 486 0 497 892
subst 888 2 1 889 893
mulS 1 0
law 895
subst 885 886 1 894 896
gen 897
mp 54 883 898
intro 899
* 0 203
= 901 0
imp 49 902
all 903
* 0 0
= 905 0
ind 49
mul0 0
law 908
mp 906 907 909
* 0 6
= 911 1
+ 48 0
+ 722 0
= 914 1
add0 48
law 916
subst 915 48 0 136 917
mulS 0 1
law 919
subst 912 913 0 918 920
intro 921
gen 922
mp 904 910 923
mp 50 900 924
intro 925
= 98 25
= 97 17
imp 927 928
= 337 8
= 170 5
imp 930 931
all 932
spec 40 17 136
spec 933 5 934
spec 929 1 935
= 400 1
+ 5 97
= 938 1
spec 14 5 301
subst 939 13 8 940 136
= 98 692
spec 15 17 136
spec 942 1 943
subst 937 42 8 941 944
mp 36 936 945
intro 946
gen 947
gen 948
gen 949
mp 47 926 950
intro 951
+ 17 203
= 953 207
imp 954 37
imp 38 955
all 956
= 208 211
imp 958 88
ind 38
= 17 1
subst 470 211 1 308 136
subst 961 208 1 962 233
intro 963
mp 959 960 964
s 25
= 966 9
inj 25 8
law 968
s 400
= 970 1
+ 97 6
= 972 1
subst 973 207 9 703 136
= 1 972
addS 17 1
law 976
refl 953
law 978
subst 975 953 966 977 979
subst 971 953 9 974 980
mp 967 969 981
mp 36 136 982
intro 983
intro 984
gen 985
mp 957 965 986
gen 987
gen 988
mp 41 952 989
intro 990
+ 97 18
= 992 1
+ 572 5
= 994 1
+ 417 1
+ 17 97
+ 997 1
+ 17 98
= 998 999
spec 403 17 404
spec 1000 1 1001
= 994 13
spec 942 5 943
refl 19
law 1005
subst 1003 18 417 1004 1006
subst 995 996 31 1002 1007
= 1 994
+ 572 1
+ 97 25
= 1010 1011
= 374 348
all 1013
spec 23 17 136
spec 1014 5 1015
spec 1012 1 1016
subst 1009 19 20 1017 1006
subst 993 19 31 1008 1018
gen 1019
gen 1020
gen 1021
mp 35 991 1022
intro 1023
+ 17 13
+ 400 17
= 1 1026
spec 1014 1 1015
spec 402 5 1028
refl 26
law 1030
subst 1027 26 1025 1029 1031
= 992 98
refl 20
law 1034
subst 1033 8 13 247 1035
subst 993 1025 26 1032 1036
subst 995 20 26 1037 1017
gen 1038
gen 1039
gen 1040
mp 30 1024 1041
intro 1042
+ 18 203
+ 17 207
= 1044 1045
imp 21 1046
all 1047
+ 8 0
+ 5 211
= 1049 1050
ind 21
+ 18 0
= 1053 1
= 18 25
= 1 208
refl 211
law 1057
subst 1056 211 1 308 1058
refl 8
law 1060
subst 1055 1 211 1059 1061
add0 8
law 1063
subst 1054 8 1050 1062 1064
mp 1051 1052 1065
+ 572 6
= 1067 1
s 19
s 994
= 1070 1
s 20
s 992
= 1073 1
+ 17 9
+ 97 652
= 1076 98
= 1 223
subst 1078 207 9 703 320
refl 1075
law 1080
subst 1077 9 207 1079 1081
= 1 1076
addS 17 8
law 1084
subst 1083 1075 1072 1085 1081
subst 1074 1075 1045 1082 1086
= 1070 203
refl 1069
law 1089
subst 1088 19 20 136 1090
subst 1071 1072 1045 1087 1091
addS 18 1
law 1093
subst 1068 1069 1045 1092 1094
intro 1095
gen 1096
mp 1048 1066 1097
gen 1098
gen 1099
mp 24 1043 1100
intro 1101
+ 203 5
= 207 1103
imp 14 1104
all 1105
= 211 2
ind 14
+ 0 5
= 1 1109
refl 2
law 1111
subst 1110 2 1 889 1112
subst 468 1 2 1113 308
mp 1107 1108 1114
= 652 1
s 13
+ 6 17
= 1 1118
spec 11 1 136
spec 10 5 1120
refl 1103
law 1122
subst 1119 1103 1117 1121 1123
= 652 203
refl 9
law 1126
subst 1125 8 13 136 1127
subst 1116 1117 1103 1124 1128
subst 224 9 1103 1129 703
intro 1130
gen 1131
mp 1106 1115 1132
gen 1133
mp 16 1102 1134
intro 1135
+ 6 203
s 207
= 1137 1138
imp 10 1139
all 1140
+ 203 0
= 1142 305
ind 10
+ 6 0
= 1145 1
= 6 203
refl 203
law 1148
subst 1147 1 211 1059 1149
add0 203
law 1151
subst 1146 203 305 1150 1152
mp 1143 1144 1153
+ 118 6
= 1155 1
s 7
s 225
= 1158 1
s 9
s 652
= 1161 203
refl 1160
law 1163
subst 1162 9 207 1079 1164
= 1158 203
refl 1157
law 1167
subst 1166 7 9 136 1168
subst 1159 1160 1138 1165 1169
addS 6 1
law 1171
subst 1156 1157 1138 1170 1172
intro 1173
gen 1174
mp 1141 1154 1175
gen 1176
mp 12 1136 1177
intro 1178
+ 0 203
= 1180 203
imp 3 1181
all 1182
+ 0 0
= 1184 0
ind 3
add0 0
law 1187
mp 1185 1186 1188
+ 0 6
= 1190 1
s 2
s 1109
= 1193 203
refl 1192
law 1195
subst 1194 2 1 136 1196
addS 0 1
law 1198
subst 1191 1192 203 1197 1199
intro 1200
gen 1201
mp 1183 1189 1202
mp 4 1179 1203"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((n0 = 0) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((n0 = 0) → False))) :=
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
