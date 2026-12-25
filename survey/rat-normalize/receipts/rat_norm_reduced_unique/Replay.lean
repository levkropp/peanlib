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
v n5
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
v n3
= 2 20
imp 21 5
all 22
imp 23 5
v n2
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
+ 15 1
= 33 20
imp 34 5
all 35
imp 36 5
= 33 0
imp 38 5
all 39
imp 40 5
* 20 1
* 0 25
= 42 43
= 20 0
= 25 1
imp 46 5
imp 45 47
imp 48 5
imp 44 49
imp 41 50
imp 37 51
imp 32 52
imp 19 53
all 54
all 55
all 56
all 57"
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
= 7 17
imp 241 89
all 242
imp 243 89
imp 210 244
all 245
all 246
imp 196 89
imp 248 214
all 249
all 250
s 137
+ 252 1
= 253 122
imp 254 89
all 255
imp 256 89
+ 51 1
= 258 17
imp 259 89
all 260
imp 261 89
s 156
+ 263 1
= 264 158
imp 265 89
all 266
imp 267 89
imp 118 268
imp 262 269
imp 257 270
all 271
all 272
all 273
all 274
= 258 122
imp 276 89
all 277
imp 278 89
= 69 70
imp 280 114
imp 279 281
all 282
all 283
all 284
= 258 5
imp 286 89
all 287
imp 288 89
= 25 69
imp 290 89
all 291
imp 292 89
imp 289 293
all 294
all 295
= 70 5
imp 297 89
all 298
imp 299 89
imp 202 118
imp 300 301
all 302
all 303
= 48 5
imp 305 89
all 306
imp 307 89
imp 308 201
all 309
= 59 17
imp 311 89
all 312
imp 313 89
imp 314 114
imp 300 315
all 316
all 317
imp 226 89
all 319
imp 320 89
imp 321 201
all 322
imp 314 314
imp 102 324
all 325
imp 326 89
imp 92 327
imp 328 89
imp 329 89
imp 102 330
imp 331 89
all 332
imp 289 207
all 334
= 258 6
imp 336 89
all 337
imp 338 89
all 339
s 122
= 7 341
imp 342 89
all 343
imp 344 89
* 341 1
+ 346 5
= 347 17
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
imp 354 89
all 355
imp 356 89
all 357
all 358
= 7 122
imp 360 89
all 361
imp 362 89
+ 69 1
= 364 122
imp 365 89
imp 363 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 289 374
all 375
all 376
= 17 0
= 1 122
imp 378 379
* 122 1
+ 381 5
= 382 137
imp 383 89
all 384
imp 385 89
imp 386 89
imp 363 387
imp 388 89
imp 279 389
imp 390 89
imp 380 391
imp 392 89
imp 368 393
all 394
all 395
all 396
all 397
= 5 0
= 1 17
imp 399 400
+ 70 5
= 402 122
imp 403 89
all 404
imp 405 89
imp 406 89
imp 244 407
imp 408 89
imp 262 409
imp 410 89
imp 401 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
imp 183 118
all 419
all 420
= 59 122
imp 422 89
all 423
imp 424 89
= 59 137
imp 426 89
all 427
imp 428 89
imp 425 314
imp 429 430
all 431
imp 432 89
imp 314 433
imp 434 89
imp 435 89
imp 425 436
imp 437 89
imp 429 314
imp 425 439
all 440
imp 441 89
imp 425 442
imp 443 89
imp 444 89
imp 314 445
imp 446 89
imp 438 447
all 448
all 449
all 450
= 381 17
imp 452 89
all 453
imp 454 89
= 381 18
imp 456 89
all 457
imp 458 89
= 381 5
imp 460 89
all 461
imp 462 89
imp 459 463
imp 455 464
all 465
all 466
all 467
imp 459 455
imp 463 469
all 470
all 471
all 472
+ 17 158
+ 0 381
= 474 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 482 300
all 483
all 484
v n5
* 486 5
+ 137 487
* 486 1
+ 122 489
= 488 490
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
+ 122 487
+ 17 489
= 498 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
= 488 499
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 506 513
imp 497 514
all 515
all 516
all 517
all 518
* 137 5
+ 122 520
* 137 1
+ 17 522
= 521 523
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
+ 17 520
+ 122 522
= 531 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 530 539
all 540
all 541
all 542
= 522 122
imp 544 89
all 545
imp 546 89
imp 530 506
imp 547 548
all 549
all 550
all 551
all 552
imp 300 482
all 554
all 555
= 59 486
imp 557 89
all 558
imp 559 89
imp 560 314
imp 429 561
all 562
imp 563 89
imp 429 564
imp 565 89
imp 566 89
imp 425 567
imp 568 89
imp 425 561
all 570
imp 571 89
imp 429 572
imp 573 89
imp 574 89
imp 314 575
imp 576 89
imp 569 577
imp 497 578
all 579
all 580
all 581
all 582
imp 378 399
= 7 137
imp 585 89
all 586
imp 587 89
* 122 17
+ 589 1
= 590 137
imp 591 89
imp 588 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 279 597
imp 598 89
imp 584 599
imp 600 89
imp 368 601
all 602
all 603
all 604
all 605
imp 399 201
imp 262 371
imp 608 89
imp 607 609
imp 610 89
imp 611 89
all 612
imp 613 89
all 614
all 615
s 486
= 253 617
imp 618 89
all 619
imp 620 89
* 252 5
+ 622 122
= 623 486
* 252 1
+ 625 17
= 626 486
imp 627 214
imp 624 628
imp 621 629
all 630
all 631
all 632
all 633
all 634
all 635
+ 341 1
= 637 486
imp 638 89
all 639
imp 640 89
* 137 122
+ 642 17
= 643 486
imp 644 89
imp 641 645
imp 646 89
= 7 486
imp 648 89
all 649
imp 650 89
+ 520 1
= 652 486
imp 653 89
imp 651 654
imp 655 89
= 122 5
= 17 1
imp 658 89
imp 657 659
imp 660 89
imp 656 661
imp 647 662
all 663
all 664
all 665
all 666
all 667
all 668
imp 393 368
imp 601 670
imp 279 671
all 672
all 673
all 674
all 675
imp 393 365
imp 601 677
all 678
all 679
all 680
all 681
+ 137 381
= 474 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 413 690
all 691
all 692
all 693
= 122 0
= 5 17
imp 695 696
= 258 137
imp 698 89
all 699
imp 700 89
= 179 137
imp 702 89
all 703
imp 704 89
+ 522 17
= 706 122
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 701 713
imp 714 89
imp 697 715
imp 716 89
imp 560 439
all 718
imp 719 89
imp 425 720
imp 721 89
imp 722 89
imp 429 723
imp 724 89
imp 577 725
imp 717 726
all 727
all 728
all 729
all 730
= 25 122
imp 732 89
all 733
imp 734 89
imp 438 89
all 736
imp 737 89
imp 735 738
all 739
all 740
all 741
all 738
all 743
imp 300 463
imp 455 745
all 746
all 747
all 748
* 589 1
= 750 158
imp 751 89
all 752
imp 753 89
imp 300 754
all 755
all 756
all 757
imp 378 89
imp 754 300
imp 759 760
all 761
all 762
all 763
= 381 486
imp 765 89
all 766
imp 767 89
= 381 137
imp 769 89
all 770
imp 771 89
v n6
= 59 773
imp 774 89
all 775
imp 776 89
imp 560 429
imp 777 778
all 779
imp 780 89
imp 772 781
imp 782 89
imp 783 89
imp 768 784
imp 785 89
* 17 486
= 59 787
imp 788 89
all 789
imp 790 89
* 17 137
= 59 792
imp 793 89
all 794
imp 795 89
* 17 122
= 59 797
imp 798 89
all 799
imp 800 89
imp 796 801
imp 791 802
imp 786 803
all 804
all 805
all 806
all 807
all 808
imp 114 300
all 810
all 811
= 1 51
imp 314 813
imp 425 814
all 815
= 55 17
imp 817 89
all 818
imp 819 89
= 59 51
imp 821 89
all 822
imp 823 89
imp 314 824
imp 425 825
all 826
imp 827 89
imp 97 828
imp 829 89
imp 830 89
imp 820 831
imp 832 89
imp 816 833
all 834
all 835
= 381 69
imp 837 89
all 838
imp 839 89
imp 455 840
all 841
all 842
all 843
imp 425 813
imp 314 845
all 846
= 59 589
imp 848 89
all 849
imp 850 89
imp 851 425
imp 425 851
imp 853 89
imp 852 854
imp 855 89
imp 847 856
all 857
all 858
all 859
imp 429 813
imp 560 861
all 862
= 158 70
= 522 5
imp 865 89
all 866
imp 867 89
imp 864 868
imp 863 869
all 870
all 871
all 872
all 873
imp 816 847
all 875
all 876
hyp
= 797 69
* 122 137
= 880 381
= 137 1
imp 881 882
imp 701 883
= 258 486
imp 885 89
all 886
imp 887 89
= 520 522
imp 889 114
imp 888 890
all 891
spec 284 17 878
spec 892 122 893
spec 884 5 894
mp 279 895 878
= 880 1
= 642 1
* 5 17
= 1 589
* 1 122
= 381 901
spec 66 17 878
spec 902 5 903
refl 69
law 905
subst 900 69 899 904 906
= 642 522
= 122 1
imp 429 909
imp 868 910
spec 317 17 878
spec 911 1 912
= 69 381
imp 560 813
imp 429 915
all 916
imp 777 813
imp 560 918
all 919
= 589 522
imp 921 868
imp 920 922
v n7
= 59 924
imp 925 89
all 926
imp 927 89
imp 928 813
imp 777 929
all 930
= 520 489
= 489 5
imp 933 89
all 934
imp 935 89
imp 932 936
imp 931 937
all 938
imp 928 861
all 940
= 487 70
* 773 1
= 943 5
imp 944 89
all 945
imp 946 89
imp 942 947
imp 941 948
all 949
all 950
spec 873 17 878
spec 951 122 952
spec 939 5 953
spec 923 1 954
imp 777 814
all 956
imp 314 918
all 958
imp 957 959
spec 876 122 878
spec 960 17 961
mp 863 962 878
mp 917 955 963
= 589 1
= 1 520
refl 381
law 967
subst 966 381 899 878 968
subst 965 899 381 969 904
mp 914 964 970
mp 463 913 971
= 901 899
imp 425 861
all 974
* 5 137
= 976 70
imp 977 300
imp 975 978
imp 914 463
imp 917 980
all 981
spec 873 1 878
spec 872 5 983
spec 982 122 984
spec 979 17 985
imp 429 814
all 987
imp 314 861
all 989
imp 988 990
spec 876 5 878
spec 991 1 992
mp 816 993 878
mp 847 986 994
= 976 1
* 1 137
= 522 997
spec 66 122 878
spec 998 1 999
subst 966 381 901 1000 968
subst 996 381 899 878 1001
mp 973 995 1002
mp 425 972 1003
refl 589
law 1005
subst 908 17 1 1004 1006
subst 898 381 899 878 1007
subst 898 899 69 907 1008
= 1 642
spec 998 17 999
subst 1010 589 797 1011 1006
subst 897 589 69 1009 1012
mp 879 896 1013
mp 657 878 1014
mp 658 1015 1004
intro 1016
intro 1017
intro 1018
intro 1019
intro 1020
intro 1021
gen 1022
gen 1023
gen 1024
gen 1025
intro 1026
imp 429 845
spec 1028 1 878
mp 425 1029 878
mp 314 1030 878
intro 1031
intro 1032
gen 1033
intro 1034
gen 1035
gen 1036
mp 877 1027 1037
intro 1038
* 5 122
= 522 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 868
imp 868 1044
imp 1046 89
imp 1045 1047
imp 314 915
all 1049
imp 796 314
imp 314 796
imp 1052 89
imp 1051 1053
imp 1054 89
imp 1050 1055
spec 859 1 878
spec 858 17 1057
spec 1056 122 1058
mp 863 1059 878
mp 1045 878 878
intro 1061
intro 1062
mp 1048 1060 1063
intro 1064
dne 1065
* 1 17
= 158 1067
spec 1042 5 878
= 156 1
spec 902 1 903
subst 1070 70 1067 1071 878
mp 1068 1069 1072
intro 1073
mp 1044 1066 1074
intro 1075
intro 1076
gen 1077
gen 1078
gen 1079
gen 1080
mp 874 1039 1081
intro 1082
* 17 51
spec 53 17 878
= 59 158
imp 1086 89
all 1087
imp 1088 89
imp 425 824
imp 314 1090
all 1091
imp 1092 89
imp 820 1093
imp 1094 89
imp 1095 89
imp 97 1096
imp 1097 89
= 55 122
imp 1099 89
all 1100
imp 1101 89
imp 429 824
imp 425 1103
all 1104
imp 1105 89
imp 1102 1106
imp 1107 89
imp 1108 89
imp 820 1109
imp 1110 89
= 59 156
imp 1112 89
all 1113
imp 1114 89
= 59 642
imp 1116 89
all 1117
imp 1118 89
* 137 51
= 59 1120
imp 1121 89
all 1122
imp 1123 89
imp 1119 1124
imp 1115 1125
imp 1111 1126
= 55 137
imp 1128 89
all 1129
imp 1130 89
imp 560 824
imp 429 1132
all 1133
imp 1134 89
imp 1131 1135
imp 1136 89
imp 1137 89
imp 1102 1138
imp 1139 89
= 59 1084
imp 1141 89
all 1142
imp 1143 89
imp 796 1144
imp 801 1145
imp 1140 1146
all 1147
imp 777 429
imp 560 1149
all 1150
imp 1151 89
imp 768 1152
imp 1153 89
imp 1154 89
imp 772 1155
imp 1156 89
imp 791 801
imp 796 1158
imp 1157 1159
all 1160
all 1161
spec 808 1 878
spec 807 5 1163
spec 1162 51 1164
spec 1148 17 1165
spec 1127 1 1166
spec 835 1 878
spec 834 5 1168
mp 847 1169 878
mp 1098 1167 1170
= 1067 70
spec 1087 17 878
= 1 158
refl 70
law 1175
subst 1174 70 1067 1071 1176
mp 1172 1173 1177
intro 1178
mp 1089 1171 1179
mp 851 1180 878
subst 300 1084 17 1085 1181
intro 1182
mp 852 878 1183
= 70 137
imp 1185 89
all 1186
imp 1187 89
= 70 520
imp 1189 89
all 1190
imp 1191 89
imp 1188 1192
spec 843 1 878
spec 842 17 1194
spec 1193 5 1195
mp 425 1196 878
intro 1197
mp 853 1184 1198
intro 1199
intro 1200
gen 1201
gen 1202
gen 1203
mp 860 1083 1204
intro 1205
= 522 589
imp 1207 89
all 1208
imp 1209 89
* 122 64
= 1211 69
spec 1208 64 878
* 137 899
= 1214 1
* 381 5
* 520 17
= 1217 1067
refl 1216
law 1219
subst 1218 381 17 878 1220
= 1 1217
* 520 1
* 137 59
= 1223 1224
* 487 1
* 486 59
= 1226 1227
all 1228
spec 86 122 878
spec 1229 1 1230
spec 1225 5 1231
subst 1222 1216 1211 1232 1220
subst 1215 1216 69 1221 1233
mp 1212 1213 1234
intro 1235
mp 1210 878 1236
intro 1237
gen 1238
mp 454 878 1239
intro 1240
dne 1241
intro 1242
gen 1243
gen 1244
gen 1245
mp 844 1206 1246
intro 1247
spec 97 5 878
mp 820 878 1249
spec 97 1 878
mp 97 878 1251
spec 811 1 878
spec 810 51 1253
mp 813 1254 1031
intro 1255
intro 1256
gen 1257
mp 827 1252 1258
intro 1259
mp 830 1250 1260
intro 1261
intro 1262
gen 1263
gen 1264
mp 836 1248 1265
intro 1266
spec 92 5 878
subst 463 5 1 878 1268
intro 1269
gen 1270
gen 1271
mp 812 1267 1272
intro 1273
imp 399 89
* 122 773
= 59 1276
imp 1277 89
all 1278
imp 1279 89
* 122 486
= 59 1281
imp 1282 89
all 1283
imp 1284 89
* 137 924
= 59 1286
imp 1287 89
all 1288
imp 1289 89
* 137 773
= 59 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 314
imp 1290 1296
all 1297
imp 1298 89
imp 1285 1299
imp 1300 89
imp 1301 89
imp 1280 1302
imp 1303 89
imp 1304 89
all 1305
v n8
* 486 1307
= 59 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 430
all 1313
imp 1314 89
imp 314 1315
imp 1316 89
imp 1317 89
imp 1290 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
spec 743 976 878
spec 1323 1040 1324
= 70 880
imp 1326 89
all 1327
imp 1328 89
= 381 1281
imp 1330 89
all 1331
imp 1332 89
= 381 1276
imp 1334 89
all 1335
imp 1336 89
mp 1301 878 878
intro 1338
intro 1339
mp 1303 878 1340
intro 1341
dne 1342
mp 1298 878 878
intro 1344
intro 1345
mp 1300 1343 1346
intro 1347
dne 1348
spec 1297 17 1349
= 787 787
spec 1335 486 878
refl 787
law 1353
mp 1351 1352 1354
intro 1355
mp 1337 1350 1356
= 792 792
spec 1331 137 878
refl 792
law 1360
mp 1358 1359 1361
intro 1362
mp 1333 1357 1363
* 137 486
= 381 1365
imp 1366 89
all 1367
imp 1368 89
= 70 1365
imp 1370 89
all 1371
imp 1372 89
imp 463 868
imp 547 1374
= 489 17
imp 1376 89
all 1377
imp 1378 89
imp 300 936
imp 1379 1380
all 1381
spec 748 17 878
spec 1382 5 1383
spec 1375 880 1384
= 381 1291
imp 1386 89
all 1387
imp 1388 89
= 381 1286
imp 1390 89
all 1391
imp 1392 89
* 486 924
= 59 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 425
imp 1312 1399
= 70 1291
imp 1401 89
all 1402
imp 1403 89
all 1400
imp 1405 89
imp 1404 1406
= 70 1286
imp 1408 89
all 1409
imp 1410 89
imp 1407 89
imp 1412 89
imp 1411 1413
mp 1412 878 878
intro 1415
intro 1416
mp 1414 878 1417
intro 1418
dne 1419
mp 1405 878 878
intro 1421
intro 1422
mp 1407 1420 1423
intro 1424
dne 1425
spec 1400 17 1426
mp 1393 1427 878
mp 1389 1428 878
mp 455 1385 1429
* 486 773
= 59 1431
imp 1432 89
all 1433
imp 1434 89
* 486 17
* 1436 1
= 1437 487
imp 1438 89
all 1439
imp 1440 89
imp 300 1441
* 773 17
* 1443 1
* 773 5
= 1444 1445
imp 1446 89
all 1447
imp 1448 89
imp 300 1449
all 1450
spec 757 122 878
spec 1451 1 1452
spec 1442 137 1453
= 59 1307
imp 1455 89
all 1456
imp 1457 89
imp 928 777
imp 1458 1459
= 489 773
imp 1461 89
all 1462
imp 1463 89
all 1460
imp 1465 89
imp 1464 1466
= 489 924
imp 1468 89
all 1469
imp 1470 89
imp 1467 89
imp 1472 89
imp 1471 1473
mp 1472 878 878
intro 1475
intro 1476
mp 1474 878 1477
intro 1478
dne 1479
mp 1465 878 878
intro 1481
intro 1482
mp 1467 1480 1483
intro 1484
dne 1485
spec 1460 1 1486
= 1223 1286
imp 1488 89
all 1489
imp 1490 89
imp 695 89
= 137 0
imp 1493 89
imp 1441 300
imp 1494 1495
= 486 0
imp 1497 89
imp 1449 300
imp 1498 1499
all 1500
spec 763 122 878
spec 1501 1 1502
spec 1496 773 1503
mp 1492 1504 878
subst 966 381 5 878 968
mp 1411 878 878
intro 1507
intro 1508
mp 1414 878 1509
intro 1510
dne 1511
subst 1312 5 381 1506 1512
mp 1491 1505 1513
mp 928 1487 1514
= 1223 1291
imp 1516 89
all 1517
imp 1518 89
spec 1496 486 1503
mp 1492 1520 878
mp 1404 878 878
intro 1522
intro 1523
mp 1407 1420 1524
intro 1525
dne 1526
subst 1398 5 381 1506 1527
mp 1519 1521 1528
mp 777 1515 1529
mp 560 1454 1530
subst 1435 381 5 878 1531
mp 1373 1430 1532
mp 1369 878 1533
intro 1534
gen 1535
mp 462 1364 1536
intro 1537
dne 1538
mp 1329 878 1539
intro 1540
gen 1541
mp 1306 1325 1542
intro 1543
dne 1544
mp 801 878 1545
intro 1546
= 1 797
= 901 0
refl 5
law 1550
subst 400 5 0 878 1551
spec 49 17 878
subst 1549 0 5 1552 1553
refl 899
law 1555
subst 1548 899 0 1554 1556
spec 102 1 878
subst 300 0 899 1557 1558
mp 801 878 1559
intro 1560
mp 1275 1547 1561
intro 1562
dne 1563
intro 1564
intro 1565
intro 1566
gen 1567
gen 1568
gen 1569
gen 1570
gen 1571
mp 809 1274 1572
intro 1573
spec 453 1 878
= 137 203
imp 1576 89
all 1577
spec 208 122 878
mp 1492 1579 878
= 158 17
* 158 203
= 1582 230
* 156 203
* 122 203
= 1584 1585
= 156 122
imp 1586 1587
* 486 122
* 1589 203
= 1590 231
= 1589 5
imp 1591 1592
all 1593
spec 239 158 878
spec 1594 17 1595
spec 1588 1 1596
* 156 1
= 1598 381
* 156 486
= 1600 1
* 642 5
* 486 137
* 1603 17
= 1604 1
* 1 486
= 489 1606
spec 66 137 878
spec 1607 17 1608
subst 1605 156 792 1609 878
* 5 880
= 1 1604
* 880 5
* 1365 17
= 1614 1
* 122 976
* 137 787
= 1617 1
* 1040 137
* 792 1
* 17 522
= 1620 1621
* 158 1
* 122 59
= 1623 1624
all 1625
spec 86 5 878
spec 1626 122 1627
spec 1622 137 1628
* 158 137
= 1600 1606
spec 998 5 999
refl 1630
law 1633
subst 1631 158 1040 1632 1634
= 1 1600
* 137 70
= 1598 1637
spec 1229 5 1230
spec 1638 137 1639
subst 1636 1630 1616 1640 1634
subst 1618 1630 1619 1635 1641
subst 1618 1619 1611 1629 1642
* 122 520
* 137 1436
= 1645 522
spec 1607 5 1608
refl 1644
law 1648
subst 1646 520 976 1647 1649
* 1365 1
* 137 489
= 1651 1652
spec 1229 137 1230
spec 1653 5 1654
subst 1615 1644 1616 1650 1655
subst 1615 1616 1611 1643 1656
= 1604 1067
spec 1607 122 1608
refl 1602
law 1660
subst 1658 642 880 1659 1661
subst 1605 1613 1611 1657 1662
subst 1612 1602 1611 1663 1661
subst 1601 1619 1611 1629 1635
subst 1601 1611 1602 1664 1665
subst 1601 1602 792 1610 1666
subst 1599 137 203 878 1667
mp 1583 1597 1668
mp 1581 878 1669
intro 1670
gen 1671
mp 1578 1580 1672
intro 1673
dne 1674
mp 297 1575 1675
intro 1676
mp 455 878 1677
intro 1678
gen 1679
mp 753 878 1680
intro 1681
dne 1682
intro 1683
intro 1684
gen 1685
gen 1686
gen 1687
mp 764 1574 1688
intro 1689
* 642 1
= 1691 156
imp 1692 89
all 1693
imp 1694 89
spec 1693 1 878
= 1602 1
* 122 70
* 137 158
= 1699 522
refl 1698
law 1701
subst 1700 70 5 878 1702
* 1 797
= 1 1699
= 1699 1
* 122 1067
* 137 1040
= 1708 1
* 1 589
* 5 642
= 1711 59
refl 1710
law 1713
subst 1712 589 797 1011 1714
* 901 17
* 976 1
* 5 522
= 1717 1718
spec 86 1 878
spec 85 122 1720
spec 1719 17 1721
* 381 17
* 520 122
= 1724 901
refl 1723
law 1726
subst 1725 381 901 1000 1727
= 1 1724
spec 1225 17 1231
subst 1729 1723 1707 1730 1727
subst 1709 1723 1716 1728 1731
subst 1709 1716 1710 1722 1732
subst 1709 1710 1704 1715 1733
subst 1700 70 1067 1071 1702
subst 1706 1707 1704 1734 1735
subst 1705 1698 1704 1736 1702
* 797 1
= 1613 1
* 17 901
= 1616 1
* 1067 122
* 1040 1
* 5 381
= 1743 1744
spec 85 17 1720
spec 1745 122 1746
* 70 122
= 1630 997
refl 1748
law 1750
subst 1749 70 1067 1071 1751
= 1 1630
all 1225
spec 86 17 878
spec 1754 1 1755
spec 1625 122 1756
subst 1753 1748 1740 1757 1751
subst 1741 1748 1742 1752 1758
subst 1741 1742 1704 1747 1759
* 17 381
= 1644 381
refl 1761
law 1763
subst 1762 381 901 1000 1764
* 880 1
* 122 522
= 1766 1767
spec 1754 122 1755
spec 1768 1 1769
subst 1739 1761 1740 1765 1770
subst 1739 1740 1704 1760 1771
= 1602 64
refl 750
law 1774
subst 1773 589 797 1011 1775
subst 1697 1738 1704 1772 1776
subst 1697 1704 1698 1737 1777
subst 1697 1698 158 1703 1778
mp 751 1696 1779
intro 1780
mp 1695 878 1781
intro 1782
gen 1783
mp 299 878 1784
intro 1785
dne 1786
intro 1787
gen 1788
gen 1789
gen 1790
mp 758 1690 1791
intro 1792
= 522 17
imp 1794 89
all 1795
imp 1796 89
= 489 122
imp 1798 89
all 1799
imp 1800 89
= 1224 17
spec 1799 59 878
* 486 69
= 1804 1
* 1436 5
= 1806 1
= 1806 64
refl 1223
law 1809
subst 1808 520 122 878 1810
subst 1807 381 17 878 1811
= 1 1806
* 486 70
= 1437 1814
* 1445 1
* 773 59
= 1816 1817
all 1818
spec 86 137 878
spec 1819 5 1820
spec 1815 1 1821
subst 1813 1223 1224 1822 1810
subst 1805 1223 17 1812 1823
mp 1802 1803 1824
intro 1825
mp 1801 878 1826
intro 1827
gen 1828
mp 454 878 1829
intro 1830
dne 1831
mp 1797 878 1832
intro 1833
gen 1834
mp 454 878 1835
intro 1836
dne 1837
intro 1838
intro 1839
gen 1840
gen 1841
gen 1842
mp 749 1793 1843
intro 1844
= 25 17
imp 1846 89
all 1847
imp 1848 89
= 123 122
imp 1850 89
all 1851
imp 1852 89
imp 560 430
all 1854
imp 1855 89
imp 314 1856
imp 1857 89
imp 1858 89
imp 429 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1853 1864
= 25 137
imp 1866 89
all 1867
imp 1868 89
imp 1869 738
all 1870
spec 741 5 878
spec 1871 5 1872
spec 1865 1 1873
spec 107 5 878
mp 1849 1874 1875
gen 1876
gen 1877
mp 744 1845 1878
intro 1879
= 25 341
imp 1881 89
all 1882
imp 1883 89
imp 1884 738
all 1885
all 1886
imp 741 1887
all 1888
= 25 0
imp 1890 89
all 1891
imp 1892 89
imp 1893 738
all 1894
all 1895
ind 741
imp 425 324
all 1898
imp 1899 89
imp 92 1900
imp 1901 89
imp 1902 89
imp 314 1903
imp 1904 89
spec 736 1 878
= 70 17
imp 1907 89
all 1908
imp 1909 89
imp 425 425
imp 314 1911
all 1912
imp 1913 89
imp 1910 1914
imp 1915 89
imp 1916 89
imp 300 1917
imp 1918 89
spec 322 5 878
mp 1893 1920 878
subst 400 5 0 1921 1551
spec 332 1 878
subst 1919 0 5 1922 1923
mp 1905 1906 1924
intro 1925
intro 1926
gen 1927
gen 1928
mp 1896 1897 1929
= 1 5
imp 378 1931
= 382 17
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 363 1937
imp 1938 89
imp 279 1939
imp 1940 89
imp 1932 1941
imp 1942 89
imp 1943 89
all 1944
spec 417 1 878
spec 416 5 1946
imp 725 89
all 1948
imp 1949 89
imp 577 89
all 1951
= 8 137
imp 1953 89
all 1954
imp 1955 89
= 25 486
imp 1957 89
all 1958
imp 1959 89
imp 1960 738
= 25 773
imp 1962 89
all 1963
imp 1964 89
imp 1965 738
all 1966
spec 1967 1 878
spec 1961 17 1968
= 7 252
imp 1970 89
all 1971
imp 1972 89
spec 420 1 878
spec 419 122 1974
= 123 252
imp 1976 89
all 1977
imp 1978 89
= 138 5
imp 1980 89
all 1981
imp 1982 89
imp 1983 196
imp 705 1984
= 637 17
imp 1986 89
all 1987
imp 1988 89
= 637 5
imp 1990 89
all 1991
imp 1992 89
imp 118 1993
imp 1989 1994
all 1995
spec 135 203 878
spec 1996 17 1997
spec 1985 341 1998
mp 1940 878 878
intro 2000
intro 2001
mp 1942 878 2002
intro 2003
dne 2004
= 0 17
imp 2006 89
= 2 122
imp 2008 89
all 2009
imp 2010 89
= 0 1
imp 2012 89
imp 2013 289
imp 112 2014
spec 220 0 878
spec 2015 17 2016
spec 112 17 878
mp 2011 2017 2018
refl 0
law 2020
subst 201 0 17 878 2021
mp 378 878 2022
intro 2023
mp 2007 2019 2024
mp 279 2005 2025
mp 363 878 878
intro 2027
intro 2028
mp 1938 2026 2029
intro 2030
dne 2031
mp 363 1999 2032
mp 1979 2033 878
mp 1973 1975 2034
mp 1956 1969 2035
imp 777 561
all 2037
imp 2038 89
imp 429 2039
imp 2040 89
imp 2041 89
imp 560 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
spec 2045 1 878
= 17 122
imp 1493 2049
+ 489 122
= 2051 137
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 641 2056
imp 2057 89
imp 888 2058
imp 2059 89
imp 2050 2060
imp 2061 89
imp 777 314
imp 429 2063
all 2064
imp 2065 89
imp 560 2066
imp 2067 89
imp 2068 89
imp 425 2069
imp 2070 89
imp 2071 2044
imp 2062 2072
= 5 137
imp 1497 2074
= 258 773
imp 2076 89
all 2077
imp 2078 89
= 179 773
imp 2080 89
all 2081
imp 2082 89
+ 943 17
= 2084 486
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2083 2089
imp 2090 89
imp 2079 2091
imp 2092 89
imp 2075 2093
imp 2094 89
imp 928 314
imp 425 2096
all 2097
imp 2098 89
imp 777 2099
imp 2100 89
imp 2101 89
imp 314 2102
imp 2103 89
imp 928 2063
all 2105
imp 2106 89
imp 560 2107
imp 2108 89
imp 2109 89
imp 777 2110
imp 2111 89
imp 2104 2112
imp 2095 2113
all 2114
= 773 0
imp 2116 696
= 258 924
imp 2118 89
all 2119
imp 2120 89
= 179 924
imp 2122 89
all 2123
imp 2124 89
* 924 1
+ 2126 17
= 2127 122
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2121 2134
imp 2135 89
imp 2117 2136
imp 2137 89
imp 1458 314
imp 425 2139
all 2140
imp 2141 89
imp 928 2142
imp 2143 89
imp 2144 89
imp 314 2145
imp 2146 89
imp 1458 439
all 2148
imp 2149 89
imp 425 2150
imp 2151 89
imp 2152 89
imp 928 2153
imp 2154 89
imp 2147 2155
imp 2138 2156
all 2157
all 2158
spec 730 122 878
spec 2159 17 2160
spec 2115 5 2161
spec 2073 1 2162
mp 717 2163 878
mp 577 2164 878
mp 725 2048 2165
intro 2166
mp 2047 878 2167
intro 2168
gen 2169
mp 1952 2036 2170
intro 2171
dne 2172
mp 1950 878 2173
intro 2174
gen 2175
mp 1945 1947 2176
intro 2177
dne 2178
mp 738 878 2179
intro 2180
subst 1919 0 5 1552 1923
mp 1905 1906 2182
intro 2183
mp 738 878 2184
intro 2185
mp 1275 2181 2186
intro 2187
dne 2188
intro 2189
gen 2190
gen 2191
intro 2192
gen 2193
mp 1889 1930 2194
mp 742 1880 2195
intro 2196
imp 560 2063
all 2198
imp 2199 89
imp 560 2200
imp 2201 89
imp 2202 89
imp 429 2203
imp 2204 89
imp 2205 2044
imp 777 430
all 2207
imp 2208 89
imp 314 2209
imp 2210 89
imp 2211 89
imp 560 2212
imp 2213 89
imp 425 2063
all 2215
imp 2216 89
imp 560 2217
imp 2218 89
imp 2219 89
imp 314 2220
imp 2221 89
imp 2214 2222
all 2223
spec 450 17 878
spec 2224 122 2225
spec 2206 1 2226
+ 137 489
= 498 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
+ 137 1445
+ 486 943
= 2236 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2071 2205
imp 2244 2245
* 924 5
+ 486 2247
+ 122 2126
= 2248 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 560 2096
all 2257
imp 2258 89
imp 777 2259
imp 2260 89
imp 2261 89
imp 429 2262
imp 2263 89
imp 2264 2104
imp 2256 2265
all 2266
* 1307 5
+ 137 2268
* 1307 1
+ 122 2270
= 2269 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 429 2139
all 2279
imp 2280 89
imp 928 2281
imp 2282 89
imp 2283 89
imp 425 2284
imp 2285 89
imp 2286 2147
imp 2278 2287
all 2288
all 2289
spec 582 122 878
spec 2290 5 2291
spec 2267 17 2292
spec 2246 1 2293
imp 1493 379
+ 489 5
= 2296 137
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 651 2301
imp 2302 89
imp 888 2303
imp 2304 89
imp 2295 2305
imp 2306 89
+ 17 1445
= 2308 2237
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2307 2315
= 1 137
imp 399 2317
= 402 486
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 244 2323
imp 2324 89
imp 262 2325
imp 2326 89
imp 2318 2327
imp 2328 89
+ 773 381
= 474 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2329 2337
all 2338
spec 693 17 878
spec 2339 122 2340
spec 2316 5 2341
mp 717 2342 878
mp 2235 2294 2343
mp 577 2344 878
mp 569 2227 2345
intro 2346
intro 2347
gen 2348
gen 2349
gen 2350
gen 2351
mp 731 2197 2352
intro 2353
imp 378 201
+ 158 1
= 2356 137
imp 2357 89
imp 588 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 279 2363
imp 2364 89
imp 2355 2365
imp 2366 89
imp 2367 89
all 2368
= 364 486
imp 2370 89
imp 363 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 262 2376
imp 2377 89
imp 607 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
spec 615 17 878
spec 2383 5 2384
+ 486 522
= 521 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
spec 2391 1 878
+ 5 70
* 17 0
+ 122 2396
= 2395 2397
spec 685 0 878
= 474 1
+ 158 17
= 2401 1
* 122 0
+ 137 2403
= 1 2404
= 2404 1
+ 122 0
add0 122
law 2408
= 2404 138
mul0 17
law 2411
refl 2397
law 2413
subst 2410 2396 0 2412 2414
subst 2406 2407 122 2409 2415
subst 2405 2397 122 2416 2414
= 5 122
imp 378 2418
= 179 122
imp 2420 89
all 2421
imp 2422 89
+ 381 17
= 2424 137
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 279 2431
imp 2432 89
imp 2419 2433
imp 2434 89
imp 695 399
= 157 486
imp 2437 89
imp 651 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 701 2443
imp 2444 89
imp 2436 2445
imp 2446 89
imp 695 2317
+ 522 5
= 2449 486
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 588 2454
imp 2455 89
imp 701 2456
imp 2457 89
imp 2448 2458
imp 2459 89
imp 2460 2357
imp 2447 2461
imp 1493 399
= 7 773
imp 2464 89
all 2465
imp 2466 89
+ 1436 1
= 2468 773
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 888 2475
imp 2476 89
imp 2463 2477
imp 2478 89
= 1 486
imp 1493 2480
= 2296 773
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 651 2486
imp 2487 89
imp 888 2488
imp 2489 89
imp 2481 2490
imp 2491 89
imp 2492 653
imp 2479 2493
all 2494
= 590 924
imp 2496 89
imp 588 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 279 2502
imp 2503 89
imp 584 2504
imp 2505 89
= 1 773
imp 378 2507
= 382 924
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 363 2513
imp 2514 89
imp 279 2515
imp 2516 89
imp 2508 2517
imp 2518 89
= 364 773
imp 2519 2520
imp 2506 2521
all 2522
all 2523
spec 681 122 878
spec 2524 17 2525
spec 2495 1 2526
spec 2462 5 2527
mp 2367 2528 878
mp 2435 2529 878
subst 2402 122 2397 2417 2530
+ 1067 5
= 1 2401
= 2401 42
refl 402
law 2535
subst 2534 70 1067 1071 2536
subst 2533 402 2532 2537 2536
+ 5 1067
= 25 42
spec 15 5 878
spec 2540 1067 2541
= 474 25
refl 2395
law 2544
subst 2543 70 1067 1071 2545
subst 2400 2539 2532 2542 2546
subst 2400 2532 402 2538 2547
subst 2400 402 2397 2531 2548
mp 2398 2399 2549
intro 2550
mp 687 2394 2551
intro 2552
mp 2393 878 2553
intro 2554
gen 2555
mp 2369 2385 2556
intro 2557
dne 2558
intro 2559
gen 2560
gen 2561
gen 2562
mp 694 2354 2563
intro 2564
imp 695 378
+ 642 1
= 2567 486
imp 2568 89
imp 651 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 701 2574
imp 2575 89
imp 2566 2576
imp 2577 89
imp 2460 594
imp 2578 2579
imp 701 2580
imp 2492 656
imp 2479 2582
imp 888 2583
all 2584
imp 2520 89
imp 363 2586
imp 2587 89
imp 2519 2588
imp 2506 2589
imp 279 2590
all 2591
all 2592
spec 675 122 878
spec 2593 17 2594
spec 2585 5 2595
spec 2581 1 2596
mp 279 2597 2025
mp 601 2598 878
mp 393 2599 878
mp 365 878 878
intro 2601
intro 2602
mp 367 2600 2603
intro 2604
dne 2605
mp 365 878 2606
intro 2607
+ 589 5
= 2609 1
mp 380 878 878
intro 2611
intro 2612
mp 392 878 2613
intro 2614
dne 2615
mp 378 2616 878
spec 3 1 878
= 2609 13
* 0 5
spec 49 5 878
= 589 1067
subst 2622 17 0 878 906
subst 965 2620 0 2621 2623
refl 364
law 2625
subst 2619 69 0 2624 2626
subst 2610 2 1 2618 2627
subst 2610 1 122 2617 2628
mp 365 878 2629
intro 2630
mp 759 2608 2631
intro 2632
dne 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
gen 2639
mp 682 2565 2640
intro 2641
mp 598 878 878
intro 2643
intro 2644
mp 600 878 2645
intro 2646
dne 2647
mp 279 2648 878
= 2609 137
imp 2650 89
imp 705 2651
imp 2652 89
= 706 486
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 705 2658
imp 2659 89
imp 641 2655
imp 2661 89
+ 1603 1
= 2663 773
imp 2664 89
imp 2467 2665
imp 2666 89
imp 696 89
imp 909 2668
= 179 486
imp 2670 89
all 2671
imp 2672 89
+ 642 5
= 2674 486
imp 2675 89
imp 2673 2676
imp 2677 89
= 637 773
imp 2679 89
all 2680
imp 2681 89
+ 1603 17
= 2683 773
imp 2684 89
imp 2682 2685
imp 2686 89
+ 487 1
= 2688 773
imp 2689 89
imp 2467 2690
imp 2691 89
= 137 5
imp 2693 659
imp 2694 89
imp 2692 2695
imp 2687 2696
= 253 924
imp 2698 89
all 2699
imp 2700 89
* 773 486
+ 2702 122
= 2703 924
imp 2704 89
imp 2701 2705
imp 2706 89
= 7 924
imp 2708 89
all 2709
imp 2710 89
+ 1445 1
= 2712 924
imp 2713 89
imp 2711 2714
imp 2715 89
= 486 5
imp 909 89
imp 2717 2718
imp 2719 89
imp 2716 2720
imp 2707 2721
all 2722
= 637 1307
imp 2724 89
all 2725
imp 2726 89
* 924 773
+ 2728 17
= 2729 1307
imp 2730 89
imp 2727 2731
imp 2732 89
= 7 1307
imp 2734 89
all 2735
imp 2736 89
+ 2247 1
= 2738 1307
imp 2739 89
imp 2737 2740
imp 2741 89
= 773 5
imp 2743 659
imp 2744 89
imp 2742 2745
imp 2733 2746
all 2747
all 2748
v n9
= 637 2750
imp 2751 89
all 2752
imp 2753 89
* 1307 122
+ 2755 17
= 2756 2750
imp 2757 89
imp 2754 2758
imp 2759 89
= 7 2750
imp 2761 89
all 2762
imp 2763 89
+ 2268 1
= 2765 2750
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 661
imp 2760 2770
all 2771
all 2772
all 2773
v n10
= 643 2775
imp 2776 89
imp 641 2777
imp 2778 89
= 652 2775
imp 2780 89
imp 651 2781
imp 2782 89
imp 2783 661
imp 2779 2784
all 2785
all 2786
all 2787
all 2788
spec 668 486 878
spec 2789 137 2790
spec 2774 122 2791
spec 2749 5 2792
spec 2723 1 2793
spec 2697 17 2794
mp 2678 2795 878
mp 2662 2796 878
mp 696 878 878
intro 2798
intro 2799
mp 2669 2797 2800
intro 2801
dne 2802
subst 2667 5 17 2803 878
intro 2804
mp 641 878 878
mp 2654 2806 878
intro 2807
mp 2662 2805 2808
mp 647 878 2809
intro 2810
gen 2811
mp 2656 878 2812
intro 2813
dne 2814
intro 2815
mp 2657 878 878
intro 2817
intro 2818
mp 2659 878 2819
intro 2820
dne 2821
mp 2657 2816 2822
intro 2823
mp 705 878 878
intro 2825
intro 2826
mp 2659 878 2827
intro 2828
dne 2829
mp 705 2824 2830
intro 2831
imp 695 2074
imp 701 2660
imp 2834 89
imp 2833 2835
mp 2834 878 878
intro 2837
intro 2838
mp 2836 878 2839
intro 2840
dne 2841
mp 701 2842 878
mp 2660 2832 2843
intro 2844
mp 591 878 878
intro 2846
intro 2847
mp 593 878 2848
intro 2849
dne 2850
mp 591 2845 2851
intro 2852
mp 588 878 878
intro 2854
intro 2855
mp 593 878 2856
intro 2857
dne 2858
mp 588 2853 2859
intro 2860
mp 594 2861 878
mp 2653 878 2862
intro 2863
gen 2864
mp 596 2649 2865
intro 2866
dne 2867
intro 2868
intro 2869
intro 2870
gen 2871
gen 2872
gen 2873
gen 2874
mp 676 2642 2875
intro 2876
= 486 203
imp 2878 89
all 2879
spec 334 137 878
= 258 341
imp 2882 89
all 2883
imp 2884 89
= 258 252
imp 2886 89
all 2887
imp 2888 89
= 253 5
imp 2890 89
all 2891
imp 2892 89
imp 2893 289
imp 2889 2894
imp 118 289
imp 262 2896
all 2897
spec 135 51 878
spec 2898 178 2899
spec 2895 137 2900
imp 112 339
spec 185 0 878
spec 2902 17 2903
mp 2011 2904 2018
mp 2885 2901 2905
intro 2806
intro 2907
mp 646 878 2908
intro 2909
dne 2910
mp 641 2906 2911
mp 888 2881 2912
= 137 17
imp 657 89
imp 2914 2915
imp 2916 89
= 253 6
imp 2918 89
all 2919
imp 2920 89
* 203 137
+ 2922 122
= 2923 773
imp 2924 89
imp 2921 2925
imp 2926 89
* 203 17
+ 2928 5
= 2929 773
imp 2930 89
imp 183 2931
imp 2932 89
= 123 486
imp 2934 89
all 2935
imp 2936 89
+ 486 1
= 2938 122
imp 2939 89
all 2940
imp 2941 89
+ 773 1
= 2943 5
imp 2944 89
all 2945
imp 2946 89
= 8 773
imp 2948 89
all 2949
imp 2950 89
= 486 1
imp 2951 2952
imp 2947 2953
spec 224 137 878
spec 2954 17 2955
= 637 178
imp 2957 89
all 2958
imp 2959 89
* 6 122
+ 2961 17
= 2962 924
+ 58 137
= 2964 924
imp 2965 1956
imp 2963 2966
imp 2960 2967
= 253 341
imp 2969 89
all 2970
imp 2971 89
* 178 5
+ 2973 122
= 2974 1307
* 178 1
+ 2976 486
= 2977 1307
imp 2978 214
imp 2975 2979
imp 2972 2980
all 2981
+ 617 1
= 2983 252
imp 2984 89
all 2985
imp 2986 89
* 341 5
+ 2988 137
= 2989 2750
+ 346 17
= 2991 2750
imp 2992 214
imp 2990 2993
imp 2987 2994
all 2995
all 2996
= 623 2775
= 626 2775
imp 2999 214
imp 2998 3000
imp 621 3001
all 3002
all 3003
all 3004
v n11
= 623 3006
= 626 3006
imp 3008 214
imp 3007 3009
imp 621 3010
all 3011
all 3012
all 3013
all 3014
spec 635 773 878
spec 3015 1 3016
spec 3005 5 3017
spec 2997 122 3018
spec 2982 17 3019
spec 2968 137 3020
mp 183 3021 878
mp 2930 3022 878
mp 2924 3023 878
mp 2942 2956 3024
= 2983 178
imp 3026 89
all 3027
imp 3028 89
* 6 486
+ 3030 137
= 3031 924
+ 58 17
= 3033 924
imp 3034 2951
imp 3032 3035
imp 3029 3036
s 773
+ 3038 1
= 3039 341
imp 3040 89
all 3041
imp 3042 89
+ 2973 486
= 3044 1307
+ 2976 122
= 3046 1307
imp 3047 214
imp 3045 3048
imp 3043 3049
all 3050
s 924
+ 3052 1
= 3053 252
imp 3054 89
all 3055
imp 3056 89
+ 2988 773
= 3058 2750
imp 3059 2993
imp 3057 3060
all 3061
all 3062
spec 3005 122 3017
spec 3063 5 3064
spec 3051 137 3065
spec 3037 17 3066
mp 2921 3067 878
mp 2924 3068 878
mp 2930 3069 878
mp 2937 3025 3070
mp 2914 878 3071
+ 2922 5
= 2923 3073
+ 1 137
= 3075 42
imp 3076 2914
+ 1 486
= 3078 13
imp 3079 2717
all 3080
spec 46 122 878
spec 3081 5 3082
spec 3077 2922 3083
= 3031 1
= 924 1
= 2962 3033
refl 137
law 3088
subst 2480 137 17 3071 3089
refl 2929
law 3091
subst 3087 17 137 3090 3092
= 1 2962
subst 3094 2929 773 878 3092
subst 3086 2929 3073 3093 3095
subst 3085 773 3073 3096 878
mp 3074 3084 3097
mp 657 3072 3098
intro 3099
intro 3100
mp 2930 878 878
intro 3102
intro 3103
mp 2932 878 3104
intro 3105
dne 3106
mp 2930 3101 3107
intro 3108
mp 183 878 878
intro 3110
intro 3111
mp 2932 878 3112
intro 3113
dne 3114
mp 183 3109 3115
intro 3116
+ 901 17
= 3118 924
imp 3119 89
imp 1993 3120
imp 3121 89
subst 3122 486 203 878 878
mp 2933 3117 3123
intro 3124
mp 2924 878 878
intro 3126
intro 3127
mp 2926 878 3128
intro 3129
dne 3130
mp 2924 3125 3131
intro 3132
mp 2921 878 878
intro 3134
intro 3135
mp 2926 878 3136
intro 3137
dne 3138
mp 2921 3133 3139
intro 3140
= 2983 5
imp 3142 89
all 3143
imp 3144 89
+ 1606 137
= 3146 924
imp 3147 89
imp 3145 3148
imp 3149 89
subst 3150 486 203 878 878
mp 2927 3141 3151
mp 2917 878 3152
intro 3153
gen 3154
mp 2880 2913 3155
intro 3156
dne 3157
intro 3158
intro 3159
gen 3160
gen 3161
gen 3162
gen 3163
gen 3164
gen 3165
mp 669 2877 3166
intro 3167
* 617 17
+ 3169 137
s 3170
+ 3171 1
= 3172 3170
imp 3173 89
all 3174
imp 3175 89
spec 191 623 878
* 617 5
+ 3178 122
+ 3179 1
= 3180 3170
imp 3181 89
all 3182
imp 3183 89
= 3172 3179
imp 3185 89
all 3186
imp 3187 89
* 3038 122
+ 3189 486
s 3190
+ 3191 1
* 3038 17
+ 3193 137
= 3192 3194
imp 3195 89
all 3196
imp 3197 89
+ 3194 1
= 3199 5
imp 3200 89
all 3201
imp 3202 89
= 3192 5
imp 3204 89
all 3205
imp 3206 89
imp 3203 3207
imp 3198 3208
* 3052 137
+ 3210 773
s 3211
+ 3212 1
= 3213 17
imp 3214 89
all 3215
imp 3216 89
= 3213 5
imp 3218 89
all 3219
imp 3220 89
imp 118 3221
imp 3217 3222
all 3223
s 623
spec 135 3225 878
spec 3224 626 3226
spec 3209 623 3227
+ 3169 617
+ 3229 1
= 3230 3179
imp 3231 89
all 3232
imp 3233 89
= 3172 3229
imp 3235 89
all 3236
imp 3237 89
+ 3189 3038
= 3192 3239
imp 3240 89
all 3241
imp 3242 89
+ 3239 1
= 3244 5
imp 3245 89
all 3246
imp 3247 89
imp 3248 3207
imp 3243 3249
+ 622 252
spec 3224 3251 3226
spec 3250 626 3252
+ 3169 252
+ 3254 1
= 3255 3229
imp 3256 89
all 3257
imp 3258 89
= 3172 3254
imp 3260 89
all 3261
imp 3262 89
+ 3189 617
= 3192 3264
imp 3265 89
all 3266
imp 3267 89
+ 3264 1
= 3269 5
imp 3270 89
all 3271
imp 3272 89
imp 3273 3207
imp 3268 3274
+ 622 341
spec 3224 3276 3226
spec 3275 3251 3277
= 3225 3276
= 3171 1
imp 3280 3207
spec 120 3225 878
spec 3281 3276 3282
= 1 3254
addS 622 122
law 3285
refl 3276
law 3287
subst 3284 3276 3225 3286 3288
mp 3279 3283 3289
mp 3263 3278 3290
+ 3169 1
= 3292 3169
imp 3293 89
all 3294
imp 3295 89
+ 3189 1
= 3297 3189
imp 3298 89
all 3299
imp 3300 89
+ 3189 5
= 3269 3302
imp 3303 89
all 3304
imp 3305 89
imp 3145 3306
imp 3301 3307
+ 3210 1
= 3309 3210
imp 3310 89
all 3311
imp 3312 89
+ 3210 17
+ 3314 1
+ 3210 5
= 3315 3316
imp 3317 89
all 3318
imp 3319 89
imp 118 3320
imp 3313 3321
all 3322
s 1307
* 3324 486
+ 3325 1
= 3326 122
imp 3327 89
all 3328
imp 3329 89
+ 3325 17
+ 3331 1
= 3332 145
imp 3333 89
all 3334
imp 3335 89
imp 118 3336
imp 3330 3337
all 3338
all 3339
spec 154 622 878
spec 3340 622 3341
spec 3323 341 3342
spec 3308 252 3343
spec 107 622 878
mp 3296 3344 3345
mp 621 3346 878
mp 3259 3291 3347
mp 3238 3253 3348
+ 3178 1
= 3350 3179
imp 3351 89
all 3352
imp 3353 89
= 3230 3178
imp 3355 89
all 3356
imp 3357 89
= 3244 3193
imp 3359 89
all 3360
imp 3361 89
+ 3193 1
= 3363 5
imp 3364 89
all 3365
imp 3366 89
imp 3367 3248
imp 3362 3368
+ 3210 3052
+ 3370 1
= 3371 17
imp 3372 89
all 3373
imp 3374 89
= 3371 5
imp 3376 89
all 3377
imp 3378 89
imp 118 3379
imp 3375 3380
all 3381
spec 135 3251 878
spec 3382 625 3383
spec 3369 626 3384
* 617 178
+ 3386 1
= 3387 3178
imp 3388 89
all 3389
imp 3390 89
= 3230 3386
imp 3392 89
all 3393
imp 3394 89
* 3038 341
= 3244 3396
imp 3397 89
all 3398
imp 3399 89
+ 3396 1
= 3401 5
imp 3402 89
all 3403
imp 3404 89
imp 3405 3248
imp 3400 3406
* 252 6
spec 3382 3408 3383
spec 3407 625 3409
= 3251 3408
= 3229 1
imp 3412 3248
spec 120 3251 878
spec 3413 3408 3414
= 1 3386
mulS 252 5
law 3417
refl 3408
law 3419
subst 3416 3408 3251 3418 3420
mp 3411 3415 3421
mp 3395 3410 3422
= 2983 617
imp 3424 89
all 3425
imp 3426 89
= 3039 3038
imp 3428 89
all 3429
imp 3430 89
* 3038 5
= 3401 3432
imp 3433 89
all 3434
imp 3435 89
imp 1993 3436
imp 3431 3437
= 3053 3052
imp 3439 89
all 3440
imp 3441 89
* 3052 17
+ 3443 1
* 3052 5
= 3444 3445
imp 3446 89
all 3447
imp 3448 89
imp 118 3449
imp 3442 3450
all 3451
+ 3324 1
= 3453 122
imp 3454 89
all 3455
imp 3456 89
* 3324 17
+ 3458 1
= 3459 158
imp 3460 89
all 3461
imp 3462 89
imp 118 3463
imp 3457 3464
all 3465
all 3466
spec 167 252 878
spec 3467 252 3468
spec 3452 6 3469
spec 3438 1 3470
spec 107 252 878
mp 3427 3471 3472
mp 196 3473 878
mp 3391 3423 3474
mp 3358 3385 3475
= 626 626
spec 3352 17 878
refl 626
law 3479
mp 3477 3478 3480
intro 3481
mp 3354 3476 3482
mp 3234 3349 3483
mp 3188 3228 3484
= 626 623
= 3179 1
imp 3487 3203
spec 120 626 878
spec 3488 623 3489
= 1 3170
refl 623
law 3492
subst 3491 623 486 878 3493
subst 3487 486 623 3494 878
mp 3486 3490 3495
mp 3184 3485 3496
mp 3176 3177 3497
intro 3498
imp 214 89
spec 246 1 878
spec 245 5 3501
mp 3500 3502 878
mp 196 3499 3503
intro 3504
dne 3505
intro 3506
intro 3507
intro 3508
gen 3509
gen 3510
gen 3511
gen 3512
gen 3513
gen 3514
mp 636 3168 3515
intro 3516
= 364 137
imp 3518 89
imp 363 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 289 3527
spec 376 5 878
spec 3528 1 3529
spec 2015 1 2016
spec 112 1 878
mp 112 3531 3532
subst 201 0 1 878 2021
mp 201 878 3534
intro 3535
mp 2013 3533 3536
mp 289 3530 3537
imp 2369 89
imp 695 201
imp 656 89
all 3541
imp 3542 89
imp 701 3543
imp 3544 89
imp 3540 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
spec 3548 5 878
imp 594 2578
imp 656 2479
all 3553
imp 2588 2506
all 3555
all 3556
spec 605 122 878
spec 3557 17 3558
spec 3554 5 3559
spec 3552 1 3560
mp 368 3561 878
mp 601 3551 3562
intro 3563
mp 3550 878 3564
intro 3565
gen 3566
mp 370 878 3567
intro 3568
dne 3569
mp 3539 878 3570
intro 3571
gen 3572
mp 373 3538 3573
intro 3574
dne 3575
mp 614 878 3576
intro 3577
= 0 0
imp 201 3579
* 5 0
+ 3581 1
= 3582 17
imp 3583 89
imp 244 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 289 3589
imp 3590 89
imp 3580 3591
imp 3592 89
spec 612 0 878
intro 2021
mp 3580 878 3595
imp 289 2013
spec 199 0 878
spec 3597 1 3598
mp 289 3599 878
refl 1
law 3601
subst 1931 1 0 878 3602
mp 2012 3600 3603
intro 3604
dne 3605
intro 3606
mp 3590 3596 3607
intro 3608
mp 3593 3594 3609
intro 3610
mp 614 878 3611
intro 3612
mp 202 3578 3613
intro 3614
dne 3615
gen 3616
gen 3617
mp 616 3517 3618
intro 3619
spec 3597 17 3598
= 258 178
imp 3622 89
all 3623
imp 3624 89
imp 196 289
imp 3625 3626
spec 2898 203 2899
spec 3627 17 3628
spec 2902 1 2903
mp 112 3630 3532
mp 339 3629 3631
mp 367 878 2029
intro 3633
dne 3634
mp 363 3632 3635
mp 279 3621 3636
refl 17
law 3638
subst 379 17 0 878 3639
mp 2006 3637 3640
intro 3641
dne 3642
intro 3643
mp 584 878 3644
spec 595 1 878
mp 368 3646 878
intro 3647
intro 3648
mp 598 3645 3649
intro 3650
intro 3651
gen 3652
gen 3653
gen 3654
gen 3655
mp 606 3620 3656
intro 3657
+ 122 69
+ 0 70
= 3659 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
spec 484 1 878
spec 483 5 3668
+ 137 69
= 3670 3660
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 137 70
= 3659 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
+ 137 158
+ 486 381
= 3686 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
+ 486 158
+ 17 381
= 3695 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
= 3686 3696
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3703 3710
imp 3694 3711
+ 486 520
= 3713 532
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 3713 523
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 530 3727
imp 3720 3728
all 3729
spec 518 1 878
spec 517 5 3731
spec 3730 17 3732
spec 3712 0 3733
+ 122 70
= 3670 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 474 3687
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3703 3749
spec 542 1 878
spec 541 17 3751
spec 3750 5 3752
= 70 486
imp 3754 89
all 3755
imp 3756 89
+ 486 1445
+ 17 943
= 3758 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 3703
imp 3757 3767
= 381 773
imp 3769 89
all 3770
imp 3771 89
+ 122 2247
+ 17 2126
= 3773 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 530
imp 3772 3782
all 3783
spec 552 1 878
spec 551 122 3785
spec 3784 17 3786
spec 3768 5 3787
mp 566 878 878
intro 3789
intro 3790
mp 568 878 3791
intro 3792
dne 3793
mp 429 878 878
intro 3795
intro 3796
mp 565 3794 3797
intro 3798
dne 3799
mp 429 3788 3800
mp 497 3801 878
mp 3742 3753 3802
mp 3685 3734 3803
spec 555 1 878
spec 554 17 3805
mp 425 878 878
intro 3807
intro 3808
mp 568 878 3809
intro 3810
dne 3811
mp 425 3806 3812
mp 3677 3804 3813
mp 3667 3669 3814
mp 314 878 3815
mp 429 878 3800
imp 777 425
imp 560 3818
all 3819
imp 3820 89
imp 3757 3821
imp 3822 89
imp 3823 89
imp 1188 3824
mp 3823 878 878
intro 3826
intro 3827
mp 3825 878 3828
intro 3829
dne 3830
mp 3820 878 878
intro 3832
intro 3833
mp 3822 3831 3834
intro 3835
dne 3836
spec 3819 1 3837
+ 486 69
= 3839 3660
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
spec 483 122 3668
= 3839 3678
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
+ 773 158
= 3855 3687
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 3855 3696
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3703 3869
imp 3862 3870
+ 924 520
= 3872 532
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 3872 523
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 530 3886
imp 3879 3887
all 3888
spec 517 122 3731
spec 3889 17 3890
spec 3871 0 3891
+ 486 70
= 3670 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
spec 3750 122 3752
= 70 773
imp 3902 89
all 3903
imp 3904 89
= 2248 3774
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 3703
imp 3905 3913
= 381 924
imp 3915 89
all 3916
imp 3917 89
+ 122 2268
+ 17 2270
= 3919 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 530
imp 3918 3928
all 3929
spec 551 137 3785
spec 3930 17 3931
spec 3914 122 3932
mp 560 3933 878
+ 137 943
= 3758 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
+ 773 2247
= 3943 3774
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
+ 17 2247
+ 773 2126
= 3951 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3950 3959
+ 17 2268
= 3961 2271
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3927 3968
all 3969
spec 542 137 878
spec 3970 122 3971
spec 3960 17 3972
mp 3942 3973 878
mp 2244 3934 3974
mp 3900 3901 3975
mp 3854 3892 3976
mp 425 3806 878
mp 3677 3977 3978
mp 3846 3847 3979
mp 429 3838 3980
mp 560 3981 878
intro 3982
intro 3983
gen 3984
mp 571 3817 3985
intro 3986
mp 574 3816 3987
intro 3988
intro 3989
intro 3990
gen 3991
gen 3992
gen 3993
gen 3994
mp 583 3658 3995
intro 3996
+ 0 522
= 521 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 17 2403
= 4006 475
imp 4007 89
all 4008
imp 4009 89
spec 4003 0 878
+ 5 2396
= 4012 3660
spec 4008 1 878
= 4006 1
= 158 1
+ 0 158
= 1 4017
= 4017 1
+ 0 1067
spec 3 1067 878
= 4017 2
refl 3660
law 4023
subst 4022 70 1067 1071 4024
subst 4019 4020 1067 4021 4025
subst 4018 3660 1067 4026 4024
subst 4016 1067 3660 4027 1071
subst 1174 70 5 878 1176
subst 658 70 3660 4028 4029
+ 5 0
add0 5
law 4032
= 4006 25
refl 4012
law 4035
subst 4034 2396 0 2412 4036
subst 4015 4031 5 4033 4037
subst 4015 5 3660 4030 4038
mp 4013 4014 4039
intro 4040
mp 4010 4011 4041
intro 4042
mp 4005 878 4043
intro 4044
gen 4045
mp 299 878 4046
intro 4047
dne 4048
intro 4049
gen 4050
gen 4051
mp 556 3997 4052
intro 4053
+ 122 943
= 2236 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
+ 137 2126
= 2248 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
+ 773 2268
+ 486 2270
= 4071 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
* 924 589
+ 486 4080
= 4081 4063
imp 4082 89
all 4083
imp 4084 89
spec 4077 69 878
* 773 69
+ 137 4087
* 773 70
+ 122 4089
= 4088 4090
spec 4083 70 878
= 4081 1
* 1443 5
+ 137 4094
* 924 122
* 4096 17
+ 486 4097
= 4098 1
+ 486 1443
= 4100 1
= 2236 1
+ 122 1444
* 4096 5
+ 137 4104
= 4105 1
* 17 773
* 1 4107
+ 4108 122
* 924 158
+ 137 4110
= 1 4111
= 4111 1
+ 122 4108
= 138 3075
spec 15 122 878
spec 4115 4108 4116
= 4111 138
= 4110 1
* 773 1067
* 924 1040
= 4121 1
* 1 1443
* 5 4096
= 4124 59
* 1 924
= 2126 4126
spec 66 773 878
spec 4127 17 4128
refl 4123
law 4130
subst 4125 1443 4107 4129 4131
* 1 773
* 4133 17
* 5 924
* 4135 1
* 5 2126
= 4136 4137
spec 85 773 1720
spec 4138 17 4139
* 943 17
* 2247 122
= 4142 901
spec 4127 1 4128
refl 4141
law 4145
subst 4143 943 4133 4144 4146
= 1 4142
* 2247 1
* 924 59
= 4149 4150
* 2268 1
* 1307 59
= 4152 4153
all 4154
spec 86 773 878
spec 4155 1 4156
spec 4151 17 4157
subst 4148 4141 4120 4158 4146
subst 4122 4141 4134 4147 4159
subst 4122 4134 4123 4140 4160
subst 4122 4123 4108 4132 4161
= 4110 2126
refl 4089
law 4164
subst 4163 70 1067 1071 4165
subst 4119 4120 4108 4162 4166
refl 4090
law 4168
subst 4118 4089 4108 4167 4169
subst 4113 4114 4109 4117 4170
subst 4112 4090 4109 4171 4169
= 4105 138
= 4104 1
* 4107 1
* 122 924
* 4176 5
= 4177 1
* 17 4133
* 122 4135
= 4180 1
* 1067 773
spec 1745 773 1746
* 70 773
* 158 924
= 4185 4126
refl 4184
law 4187
subst 4186 70 1067 1071 4188
= 1 4185
spec 1625 773 1756
subst 4190 4184 4179 4191 4188
subst 4181 4184 4182 4189 4192
subst 4181 4182 4108 4183 4193
* 17 943
* 122 2247
= 4196 381
refl 4195
law 4198
subst 4197 943 4133 4144 4199
* 4176 1
* 122 2126
= 4201 4202
spec 1754 773 1755
spec 4203 1 4204
subst 4178 4195 4179 4200 4205
subst 4178 4179 4108 4194 4206
= 4104 64
refl 1444
law 4209
subst 4208 1443 4107 4129 4210
subst 4174 4175 4108 4207 4211
refl 4103
law 4213
subst 4173 1444 4108 4212 4214
subst 4106 4114 4109 4117 4215
subst 4106 4109 4090 4172 4216
+ 137 64
= 2236 4218
= 1 4096
refl 1443
law 4221
subst 4220 1443 486 878 4222
refl 490
law 4224
subst 4219 486 1443 4223 4225
subst 4102 4103 4090 4217 4226
subst 4101 490 4090 4227 878
+ 486 1067
= 4098 4229
refl 4095
law 4231
subst 4230 1443 486 878 4232
subst 4099 488 4090 4228 4233
* 5 4107
+ 4235 137
= 1 4098
+ 137 4235
= 2938 3078
spec 15 137 878
spec 4239 4235 4240
= 4098 2938
= 4097 1
* 4107 5
* 4176 17
= 4245 1
* 5 773
* 17 4247
* 17 924
* 122 4249
= 4250 1
* 899 773
= 1738 1761
spec 1626 17 1627
spec 4253 773 4254
* 69 773
* 589 924
= 4257 4126
refl 4256
law 4259
subst 4258 69 899 904 4260
= 1 4257
= 750 1698
spec 1754 5 1755
spec 4263 773 4264
subst 4262 4256 4248 4265 4260
subst 4251 4256 4252 4261 4266
subst 4251 4252 4235 4255 4267
* 17 1445
* 924 17
* 122 4270
= 4271 381
spec 4127 5 4128
refl 4269
law 4274
subst 4272 1445 4247 4273 4275
spec 4203 5 4204
subst 4246 4269 4248 4276 4277
subst 4246 4248 4235 4268 4278
= 4097 1067
refl 4094
law 4281
subst 4280 1443 4107 4129 4282
subst 4243 4244 4235 4279 4283
subst 4242 4094 4235 4284 4232
subst 4099 4238 4236 4241 4285
subst 4237 4095 4236 4286 4232
= 4081 2938
= 4080 1
* 773 899
* 924 797
= 4291 1
* 5 1443
* 17 4096
= 4294 70
refl 4293
law 4296
subst 4295 1443 4107 4129 4297
* 4247 17
* 4249 1
* 17 2126
= 4300 4301
spec 1626 773 1627
spec 4302 17 4303
* 1445 17
* 4270 122
= 4306 901
refl 4305
law 4308
subst 4307 1445 4247 4273 4309
= 1 4306
* 4270 1
* 924 70
= 4312 4313
spec 4155 5 4156
spec 4314 17 4315
subst 4311 4305 4290 4316 4309
subst 4292 4305 4299 4310 4317
subst 4292 4299 4293 4304 4318
subst 4292 4293 4235 4298 4319
= 4080 2126
refl 4087
law 4322
subst 4321 69 899 904 4323
subst 4289 4290 4235 4320 4324
refl 4088
law 4326
subst 4288 4087 4235 4325 4327
subst 4093 4238 4236 4241 4328
subst 4093 4236 4095 4287 4329
subst 4093 4095 4090 4234 4330
mp 4091 4092 4331
intro 4332
mp 4085 4086 4333
intro 4334
mp 4079 878 4335
intro 4336
gen 4337
mp 493 878 4338
intro 4339
dne 4340
mp 4070 878 4341
intro 4342
gen 4343
mp 496 878 4344
intro 4345
dne 4346
mp 4062 878 4347
intro 4348
gen 4349
mp 546 878 4350
intro 4351
dne 4352
intro 4353
intro 4354
gen 4355
gen 4356
gen 4357
gen 4358
mp 553 4054 4359
intro 4360
spec 2242 1 878
= 523 521
spec 2230 5 878
+ 137 1436
= 1 4365
refl 521
law 4367
subst 4366 521 523 878 4368
mp 4363 4364 4369
intro 4370
mp 2232 4362 4371
intro 4372
mp 2244 878 4373
intro 4374
gen 4375
mp 526 878 4376
intro 4377
dne 4378
mp 2235 878 4379
intro 4380
gen 4381
mp 529 878 4382
intro 4383
dne 4384
intro 4385
gen 4386
gen 4387
gen 4388
mp 543 4361 4389
intro 4390
= 3758 4055
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
= 3943 4063
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
+ 924 2268
= 4406 4072
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
* 2750 5
+ 1307 4414
* 2750 1
+ 773 4416
= 4415 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
* 1307 143
+ 924 4425
= 4426 4072
imp 4427 89
all 4428
imp 4429 89
spec 4422 145 878
* 924 145
+ 773 4432
* 924 25
+ 137 4434
= 4433 4435
spec 4428 25 878
= 4426 1
+ 773 4096
+ 4439 2247
* 1307 137
+ 924 4441
* 1307 17
+ 4442 4443
= 4444 1
+ 486 4270
+ 4446 2247
+ 773 2755
+ 4448 4443
= 4449 1
+ 2248 4270
+ 773 4443
+ 4452 2755
= 4453 1
+ 4063 4270
+ 486 2268
+ 4456 2755
= 4457 1
+ 4249 137
+ 4126 4459
* 1307 145
+ 486 4461
= 1 4462
= 4462 1
+ 4126 4249
+ 137 4465
* 5 1307
* 122 1307
+ 4467 4468
+ 486 4469
= 4470 1
+ 137 4249
+ 4126 4472
+ 486 4468
+ 4467 4474
+ 4467 1
= 4475 4476
spec 4239 4249 4240
refl 4473
law 4479
subst 4477 4472 4459 4478 4480
+ 486 4476
+ 4467 2938
= 4482 4483
+ 773 8
+ 5 2943
= 4485 4486
all 4487
spec 34 137 878
spec 4488 4126 4489
spec 4484 4249 4490
subst 4471 4473 4460 4481 4491
= 4462 2938
= 4461 1
* 924 42
+ 5 122
* 1307 4496
= 4497 1
+ 2126 4270
+ 2268 2755
= 4500 1
+ 4126 4270
+ 4467 2755
= 4503 4476
* 1 1307
= 2270 4505
spec 66 924 878
spec 4506 17 4507
refl 4502
law 4509
subst 4504 4270 4249 4508 4510
+ 1 2755
= 4500 4512
spec 4506 1 4507
refl 4499
law 4515
subst 4513 2126 4126 4514 4516
subst 4501 4502 4465 4511 4517
* 1307 8
+ 2268 2270
= 4519 4520
* 2750 8
+ 4414 4416
= 4522 4523
all 4524
spec 74 924 878
spec 4525 1 4526
spec 4521 17 4527
subst 4498 4499 4465 4518 4528
= 4461 2270
+ 1 122
= 123 4531
spec 15 17 878
spec 4532 1 4533
refl 4434
law 4535
subst 4530 25 42 4534 4536
subst 4494 4495 4465 4529 4537
refl 4435
law 4539
subst 4493 4434 4465 4538 4540
subst 4464 4466 4460 4492 4541
subst 4463 4435 4460 4542 4540
+ 4126 137
+ 4544 4249
+ 4467 486
+ 4546 4468
= 4547 1
+ 4546 1
= 4549 4483
* 17 2750
+ 4551 5
+ 4552 1
+ 4551 8
= 4553 4554
all 4555
spec 23 4126 878
spec 4556 137 4557
spec 4550 4249 4558
subst 4548 4473 4460 4481 4559
+ 4544 4270
+ 4546 2755
= 4562 4549
refl 4561
law 4564
subst 4563 4270 4249 4508 4565
= 4457 4512
= 4456 1
+ 137 4126
spec 4239 4126 4240
= 4456 2938
refl 4063
law 4572
subst 4571 2126 4126 4514 4573
subst 4568 4569 4544 4570 4574
refl 4455
law 4576
subst 4567 4063 4544 4575 4577
subst 4458 4561 4545 4566 4578
subst 4458 4545 4460 4560 4579
subst 4458 4460 4435 4543 4580
= 4453 4512
refl 4451
law 4583
subst 4582 2248 4063 878 4584
subst 4454 4455 4435 4581 4585
+ 4249 486
+ 4135 4587
= 1 4453
+ 4135 486
+ 4590 4249
* 17 1307
+ 4592 773
+ 4593 4468
= 4594 1
+ 486 4249
+ 4135 4596
+ 773 4468
+ 4592 4598
+ 4592 1
= 4599 4600
+ 1 773
= 2943 4602
spec 15 486 878
spec 4603 4249 4604
refl 4597
law 4606
subst 4601 4596 4587 4605 4607
+ 4593 1
+ 4592 2943
= 4609 4610
* 122 2750
+ 4612 5
+ 4613 1
+ 4612 8
= 4614 4615
all 4616
spec 23 4135 878
spec 4617 486 4618
spec 4611 4249 4619
subst 4595 4597 4588 4608 4620
+ 4590 4270
+ 4593 2755
= 4623 4609
refl 4622
law 4625
subst 4624 4270 4249 4508 4626
= 4452 1
+ 486 4135
spec 4603 4135 4604
= 4452 2943
spec 4506 5 4507
refl 2248
law 4633
subst 4631 2247 4135 4632 4634
subst 4628 4629 4590 4630 4635
subst 4582 2248 4590 4636 4584
subst 4454 4622 4591 4627 4637
subst 4454 4591 4588 4621 4638
subst 4589 4451 4588 4639 4584
+ 4587 4135
+ 4468 773
+ 4642 4592
= 4643 1
+ 4249 4590
+ 4468 4600
+ 4468 1
+ 4592 4647
= 4646 4648
* 137 2750
+ 4650 8
+ 4650 1
+ 5 4652
= 4651 4653
all 4654
spec 34 4249 878
spec 4655 4135 4656
spec 4649 486 4657
+ 4249 4629
+ 773 4592
+ 4468 4660
= 4661 4647
refl 4659
law 4663
subst 4662 4629 4590 4630 4664
+ 4642 1
+ 4468 2943
= 4666 4667
+ 4650 5
+ 4669 1
= 4670 4651
all 4671
spec 23 4249 878
spec 4672 486 4673
spec 4668 4135 4674
subst 4644 4659 4645 4665 4675
subst 4644 4645 4588 4658 4676
+ 4587 2247
+ 4642 4443
= 4679 4666
refl 4678
law 4681
subst 4680 2247 4135 4632 4682
+ 1 4443
= 4449 4684
= 4448 1
= 4448 2943
refl 4446
law 4688
subst 4687 4270 4249 4508 4689
subst 4686 4596 4587 4605 4690
refl 4447
law 4692
subst 4685 4446 4587 4691 4693
subst 4450 4678 4641 4683 4694
subst 4450 4641 4588 4677 4695
subst 4450 4588 4451 4640 4696
subst 4450 4451 4435 4586 4697
= 4444 4684
refl 4440
law 4700
subst 4699 4439 4446 878 4701
subst 4445 4447 4435 4698 4702
+ 4176 773
+ 4135 4704
= 1 4444
+ 4704 4135
* 137 1307
+ 4708 924
+ 4709 4592
= 4710 1
+ 4135 773
+ 4176 4712
+ 4708 4600
+ 4708 1
+ 4592 4715
= 4714 4716
* 486 2750
+ 4718 8
+ 4718 1
+ 5 4720
= 4719 4721
all 4722
spec 34 4176 878
spec 4723 4135 4724
spec 4717 773 4725
+ 773 4135
+ 4176 4727
+ 924 4592
+ 4708 4729
= 4730 4715
+ 924 1
+ 1 924
= 4732 4733
spec 15 773 878
spec 4734 4135 4735
refl 4728
law 4737
subst 4731 4727 4712 4736 4738
+ 4709 1
+ 4708 4732
= 4740 4741
+ 4718 5
+ 4743 1
= 4744 4719
all 4745
spec 23 4176 878
spec 4746 773 4747
spec 4742 4135 4748
subst 4711 4728 4713 4739 4749
subst 4711 4713 4705 4726 4750
+ 4704 2247
+ 4709 4443
= 4753 4740
refl 4752
law 4755
subst 4754 2247 4135 4632 4756
= 4442 1
+ 773 4176
spec 4734 4176 4735
= 4442 4732
spec 4506 122 4507
refl 4439
law 4763
subst 4761 4096 4176 4762 4764
subst 4758 4759 4704 4760 4765
subst 4699 4439 4704 4766 4701
subst 4445 4752 4707 4757 4767
subst 4445 4707 4705 4751 4768
subst 4706 4440 4705 4769 4701
+ 4135 4176
+ 773 4771
+ 4592 4708
+ 924 4773
= 4774 1
+ 4135 4759
+ 924 4708
+ 4592 4777
= 4778 4600
refl 4776
law 4780
subst 4779 4759 4704 4760 4781
+ 924 4600
+ 4592 4732
= 4783 4784
+ 1307 8
+ 1307 1
+ 5 4787
= 4786 4788
all 4789
spec 34 773 878
spec 4790 4135 4791
spec 4785 4176 4792
subst 4775 4776 4705 4782 4793
= 4426 4732
= 4425 1
* 924 4496
+ 17 137
* 1307 4798
= 4799 1
+ 2247 4096
+ 4443 4441
= 4802 1
+ 4135 4096
+ 4592 4441
= 4805 4600
refl 4804
law 4807
subst 4806 4096 4176 4762 4808
+ 1 4441
= 4802 4810
refl 4801
law 4812
subst 4811 2247 4135 4632 4813
subst 4803 4804 4771 4809 4814
* 1307 25
+ 4443 2270
= 4816 4817
spec 4525 5 4526
spec 4818 122 4819
subst 4800 4801 4771 4815 4820
= 4425 2270
spec 4115 5 4116
refl 4432
law 4824
subst 4822 145 4496 4823 4825
subst 4796 4797 4771 4821 4826
refl 4433
law 4828
subst 4795 4432 4771 4827 4829
subst 4438 4772 4705 4794 4830
subst 4438 4705 4440 4770 4831
subst 4438 4440 4435 4703 4832
mp 4436 4437 4833
intro 4834
mp 4430 4431 4835
intro 4836
mp 4424 878 4837
intro 4838
gen 4839
mp 4066 878 4840
intro 4841
dne 4842
mp 4413 878 4843
intro 4844
gen 4845
mp 4069 878 4846
intro 4847
dne 4848
mp 4405 878 4849
intro 4850
gen 4851
mp 493 878 4852
intro 4853
dne 4854
mp 4398 878 4855
intro 4856
gen 4857
mp 496 878 4858
intro 4859
dne 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
gen 4866
mp 519 4391 4867
intro 4868
+ 122 156
= 522 4870
imp 4871 89
all 4872
imp 4873 89
= 522 156
imp 4875 89
all 4876
imp 4877 89
+ 137 5
= 489 4879
imp 4880 89
all 4881
imp 4882 89
= 489 137
imp 4884 89
all 4885
imp 4886 89
imp 4883 4887
imp 936 4888
= 943 18
imp 4890 89
all 4891
imp 4892 89
= 943 17
imp 4894 89
all 4895
imp 4896 89
imp 4893 4897
imp 947 4898
all 4899
spec 472 122 878
spec 4900 17 4901
spec 4889 158 4902
= 158 158
spec 4876 5 878
refl 158
law 4906
mp 4904 4905 4907
intro 4908
mp 4878 4903 4909
= 381 474
spec 4872 1 878
= 520 1
= 1 4870
refl 474
law 4915
subst 4914 474 475 878 4916
+ 0 520
= 1 4918
= 4918 1
+ 0 901
spec 3 901 878
= 4918 2
refl 475
law 4924
subst 4923 381 901 1000 4925
subst 4920 4921 901 4922 4926
subst 4919 475 901 4927 4925
subst 4913 901 475 4928 1000
subst 4913 475 474 4917 4929
mp 4911 4912 4930
intro 4931
mp 4874 4910 4932
mp 547 878 4933
intro 4934
gen 4935
mp 478 878 4936
intro 4937
dne 4938
mp 455 878 4939
intro 4940
gen 4941
mp 481 878 4942
intro 4943
dne 4944
intro 4945
gen 4946
gen 4947
mp 485 4869 4948
intro 4949
+ 5 17
= 381 4951
imp 4952 89
all 4953
imp 4954 89
= 522 18
imp 4956 89
all 4957
imp 4958 89
imp 4959 868
imp 1797 4960
= 489 18
imp 4962 89
all 4963
imp 4964 89
imp 4965 936
imp 1379 4966
all 4967
spec 467 17 878
spec 4968 1 4969
spec 4961 5 4970
mp 463 4971 878
spec 2540 1 2541
subst 868 8 13 4973 878
mp 4955 4972 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
mp 473 4950 4980
intro 4981
+ 122 17
= 522 4983
imp 4984 89
all 4985
+ 137 122
+ 4987 1
= 4988 137
imp 4989 89
all 4990
imp 4991 89
spec 102 137 878
subst 947 0 17 3640 4993
intro 4994
= 123 0
imp 4996 89
all 4997
imp 4998 89
spec 322 17 878
+ 122 137
+ 5001 1
+ 0 137
= 5002 5003
imp 5004 89
all 5005
imp 5006 89
+ 4879 1
+ 0 5
= 5008 5009
imp 5010 89
all 5011
imp 5012 89
= 138 0
imp 5014 89
all 5015
imp 5016 89
imp 5013 5017
+ 486 5
+ 5019 1
= 5020 18
imp 5021 89
all 5022
imp 5023 89
= 2938 17
imp 5025 89
all 5026
imp 5027 89
imp 5024 5028
all 5029
spec 176 17 878
spec 5030 0 5031
spec 5018 122 5032
= 4988 5003
imp 5034 89
all 5035
imp 5036 89
= 5002 4987
imp 5038 89
all 5039
imp 5040 89
+ 137 486
+ 5042 1
+ 486 137
= 5043 5044
imp 5045 89
all 5046
imp 5047 89
+ 5044 1
= 5049 5
imp 5050 89
all 5051
imp 5052 89
= 5043 5
imp 5054 89
all 5055
imp 5056 89
imp 5053 5057
imp 5048 5058
+ 0 122
+ 486 773
+ 5061 1
= 5062 17
imp 5063 89
all 5064
imp 5065 89
= 5062 5
imp 5067 89
all 5068
imp 5069 89
imp 118 5070
imp 5066 5071
all 5072
+ 17 122
spec 135 5074 878
spec 5073 4983 5075
spec 5059 5060 5076
= 5074 4983
= 5001 1
imp 5079 5057
spec 120 5074 878
spec 5080 4983 5081
= 1 4987
spec 4115 17 4116
refl 4983
law 5085
subst 5083 4983 5074 5084 5086
mp 5078 5082 5087
mp 5041 5077 5088
= 138 5003
imp 5090 89
all 5091
imp 5092 89
= 5049 486
imp 5094 89
all 5095
imp 5096 89
= 2938 5
imp 5098 89
all 5099
imp 5100 89
imp 5101 5053
imp 5097 5102
+ 773 486
+ 5104 1
= 5105 17
imp 5106 89
all 5107
imp 5108 89
= 5105 5
imp 5110 89
all 5111
imp 5112 89
imp 118 5113
imp 5109 5114
all 5115
spec 135 4983 878
spec 5116 122 5117
spec 5103 5060 5118
mp 4992 5119 878
= 122 5060
imp 882 5101
spec 120 122 878
spec 5122 5060 5123
= 1 5003
spec 3 122 878
refl 5060
law 5127
subst 5125 5060 122 5126 5128
mp 5121 5124 5129
mp 5093 5120 5130
mp 5037 5089 5131
mp 5007 5033 5132
mp 4999 5000 5133
mp 378 4995 5134
intro 5135
= 2688 137
imp 5137 89
all 5138
imp 5139 89
= 4988 487
imp 5141 89
all 5142
imp 5143 89
= 5049 1443
imp 5145 89
all 5146
imp 5147 89
+ 1443 1
= 5149 5
imp 5150 89
all 5151
imp 5152 89
imp 5153 5053
imp 5148 5154
spec 5116 522 5117
spec 5155 122 5156
= 4983 522
= 4987 1
imp 5159 5053
spec 120 4983 878
spec 5160 522 5161
= 1 487
refl 522
law 5164
subst 5163 522 4983 878 5165
mp 5158 5162 5166
mp 5144 5157 5167
= 2468 137
imp 5169 89
all 5170
imp 5171 89
= 2688 1436
imp 5173 89
all 5174
imp 5175 89
* 773 122
= 5149 5177
imp 5178 89
all 5179
imp 5180 89
+ 5177 1
= 5182 5
imp 5183 89
all 5184
imp 5185 89
imp 5186 5153
imp 5181 5187
+ 4096 1
= 5189 17
imp 5190 89
all 5191
imp 5192 89
= 5189 5
imp 5194 89
all 5195
imp 5196 89
imp 118 5197
imp 5193 5198
all 5199
spec 135 522 878
spec 5200 520 5201
spec 5188 122 5202
= 2938 486
imp 5204 89
all 5205
imp 5206 89
= 2943 773
imp 5208 89
all 5209
imp 5210 89
= 5149 1445
imp 5212 89
all 5213
imp 5214 89
imp 118 5215
imp 5211 5216
= 4732 924
imp 5218 89
all 5219
imp 5220 89
+ 4270 1
= 5222 2247
imp 5223 89
all 5224
imp 5225 89
imp 118 5226
imp 5221 5227
all 5228
= 4787 122
imp 5230 89
all 5231
imp 5232 89
+ 4443 1
= 5234 158
imp 5235 89
all 5236
imp 5237 89
imp 118 5238
imp 5233 5239
all 5240
all 5241
spec 167 137 878
spec 5242 137 5243
spec 5229 1 5244
spec 5217 5 5245
spec 107 137 878
mp 5207 5246 5247
imp 131 89
= 8 122
imp 5250 89
all 5251
imp 5252 89
imp 5249 5253
spec 216 5 878
spec 5254 1 5255
mp 210 5256 878
mp 214 5248 5257
mp 5176 5203 5258
= 520 122
= 1436 1
imp 5261 5186
spec 120 520 878
spec 5262 122 5263
mp 5260 5264 878
mp 5172 5259 5265
mp 5140 5168 5266
mp 4992 5136 5267
mp 1801 878 5268
intro 5269
= 943 137
imp 5271 89
all 5272
imp 5273 89
spec 5272 1 878
= 2228 4987
+ 1 1445
= 5277 3075
= 1445 137
imp 5278 5279
+ 1 4270
= 5281 13
= 4270 5
imp 5282 5283
all 5284
spec 46 489 878
spec 5285 122 5286
spec 5280 137 5287
= 3758 1
+ 1436 489
+ 5177 1445
= 5291 1
* 486 25
* 773 145
= 5294 1
= 5294 943
refl 5293
law 5297
subst 5296 25 5 878 5298
subst 5295 487 4987 878 5299
= 1 5294
* 773 123
+ 5177 943
= 5302 5303
* 924 8
+ 2247 2126
= 5305 5306
all 5307
spec 74 486 878
spec 5308 17 5309
spec 5304 1 5310
subst 5301 5293 5290 5311 5298
subst 5292 5293 4987 5300 5312
= 3758 5277
= 1 5177
refl 1436
law 5316
subst 5315 1436 137 878 5317
refl 2228
law 5319
subst 5314 137 1436 5318 5320
subst 5289 5290 4987 5313 5321
mp 5276 5288 5322
mp 1798 5275 5323
intro 5324
mp 5274 878 5325
intro 5326
gen 5327
mp 117 878 5328
intro 5329
dne 5330
mp 1801 878 5331
intro 5332
mp 210 5270 5333
intro 5334
dne 5335
mp 1801 878 5336
intro 5337
gen 5338
mp 4986 878 5339
intro 5340
dne 5341
mp 1797 878 5342
intro 5343
gen 5344
mp 454 878 5345
intro 5346
dne 5347
intro 5348
intro 5349
gen 5350
gen 5351
gen 5352
mp 468 4982 5353
intro 5354
mp 435 878 878
intro 5356
intro 5357
mp 437 878 5358
intro 5359
dne 5360
mp 314 878 878
intro 5362
intro 5363
mp 434 5361 5364
intro 5365
dne 5366
mp 314 878 5367
mp 437 878 3809
intro 5369
dne 5370
mp 425 878 5371
imp 429 425
imp 560 5373
= 70 122
imp 5375 89
all 5376
imp 5377 89
all 5374
imp 5379 89
imp 5378 5380
imp 5381 89
imp 5382 89
imp 1188 5383
mp 5382 878 878
intro 5385
intro 5386
mp 5384 878 5387
intro 5388
dne 5389
mp 5379 878 878
intro 5391
intro 5392
mp 5381 5390 5393
intro 5394
dne 5395
spec 5374 1 5396
mp 429 5397 878
mp 425 5398 878
intro 5399
intro 5400
gen 5401
mp 441 5372 5402
intro 5403
mp 444 5368 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
mp 451 5355 5410
intro 5411
+ 17 51
+ 5413 1
+ 5 51
= 5414 5415
imp 5416 89
all 5417
imp 5418 89
= 5008 18
imp 5420 89
all 5421
imp 5422 89
= 138 17
imp 5424 89
all 5425
imp 5426 89
imp 5423 5427
all 5428
spec 176 5 878
spec 5429 1 5430
spec 174 51 5431
= 179 5415
imp 5433 89
all 5434
imp 5435 89
= 5414 178
imp 5437 89
all 5438
imp 5439 89
+ 122 51
+ 5441 1
= 5442 341
imp 5443 89
all 5444
imp 5445 89
= 5442 5
imp 5447 89
all 5448
imp 5449 89
imp 1993 5450
imp 5446 5451
+ 1 51
+ 137 51
+ 5454 1
= 5455 17
imp 5456 89
all 5457
imp 5458 89
= 5455 5
imp 5460 89
all 5461
imp 5462 89
imp 118 5463
imp 5459 5464
all 5465
spec 135 5415 878
spec 5466 6 5467
spec 5452 5453 5468
= 5415 6
= 5413 1
imp 5471 5450
spec 120 5415 878
spec 5472 6 5473
+ 51 5
= 1 178
= 178 1
spec 2540 51 2541
= 1 5413
s 4031
+ 17 0
s 5481
= 5482 203
refl 5480
law 5484
subst 5483 4031 5 4033 5485
addS 5 0
law 5487
subst 5471 5480 6 5486 5488
refl 5415
law 5490
subst 5479 5415 6 5489 5491
subst 5477 5415 5475 5478 5492
refl 6
law 5494
subst 5476 6 5475 5493 5495
subst 5471 5475 6 5496 5478
mp 5470 5474 5497
mp 5440 5469 5498
= 7 5415
imp 5500 89
all 5501
imp 5502 89
imp 196 1993
imp 2960 5504
= 253 17
imp 5506 89
all 5507
imp 5508 89
imp 118 2893
imp 5509 5510
all 5511
spec 135 6 878
spec 5512 203 5513
spec 5505 5453 5514
mp 183 5515 878
= 203 5453
= 6 1
imp 5518 196
spec 120 203 878
spec 5519 5453 5520
= 1 5415
spec 15 1 878
spec 14 51 5523
refl 5453
law 5525
subst 5522 5453 258 5524 5526
= 5415 1
+ 1 0
s 5529
= 5480 203
add0 1
law 5532
refl 5530
law 5534
subst 5531 5529 1 5533 5535
addS 1 0
law 5537
subst 5528 5530 203 5536 5538
subst 5522 5453 203 5539 5526
subst 5518 5453 258 5524 5540
subst 5518 258 5453 5527 5541
mp 5517 5521 5542
mp 5503 5516 5543
mp 5436 5499 5544
mp 5419 5432 5545
intro 5546
gen 5547
gen 5548
mp 421 5412 5549
intro 5550
imp 393 89
all 5552
imp 5553 89
imp 2460 89
all 5555
imp 5556 89
spec 5555 1 878
imp 594 2460
imp 656 2492
all 5560
imp 2588 2519
all 5562
all 5563
spec 397 122 878
spec 5564 17 5565
spec 5561 5 5566
spec 5559 1 5567
mp 368 5568 878
mp 393 5558 5569
intro 5570
mp 5557 878 5571
intro 5572
gen 5573
mp 370 878 5574
intro 5575
dne 5576
mp 5554 878 5577
intro 5578
gen 5579
mp 373 3538 5580
intro 5581
dne 5582
mp 416 878 5583
intro 5584
= 5 5
imp 201 5586
+ 59 17
= 5588 17
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 196 5593
imp 5594 89
imp 289 5595
imp 5596 89
imp 5587 5597
imp 5598 89
spec 414 5 878
intro 1551
mp 5587 878 5601
mp 5596 5602 3607
intro 5603
mp 5599 5600 5604
intro 5605
mp 416 878 5606
intro 5607
mp 202 5585 5608
intro 5609
dne 5610
gen 5611
gen 5612
mp 418 5551 5613
intro 5614
mp 380 878 3644
mp 363 878 3635
spec 384 5 878
mp 367 878 2603
intro 5619
dne 5620
mp 365 5618 5621
intro 5622
mp 386 5617 5623
intro 5624
intro 5625
mp 390 5616 5626
intro 5627
intro 5628
gen 5629
gen 5630
gen 5631
gen 5632
mp 398 5615 5633
intro 5634
spec 334 1 878
mp 289 5636 878
imp 2363 89
all 5638
imp 5639 89
imp 2376 89
all 5641
imp 5642 89
subst 400 5 203 878 1551
= 7 178
imp 5645 89
all 5646
imp 5647 89
+ 2976 5
= 5649 137
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 89
all 5657
spec 358 1 878
spec 357 17 5659
+ 2988 1
= 5661 486
imp 5662 89
imp 1973 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
= 7 617
imp 5672 89
all 5673
imp 5674 89
+ 622 1
= 5676 773
imp 5677 89
imp 5675 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
spec 5684 1 878
= 179 341
imp 5688 89
all 5689
imp 5690 89
imp 5691 5651
imp 5692 89
spec 5666 5 878
mp 5691 878 878
mp 5650 5695 878
intro 5696
mp 5693 5694 5697
intro 5698
mp 5668 5687 5699
intro 5700
mp 5686 878 5701
intro 5702
gen 5703
mp 5652 878 5704
intro 5705
dne 5706
intro 5707
mp 5653 878 878
intro 5709
intro 5710
mp 5655 878 5711
intro 5712
dne 5713
mp 5653 5708 5714
intro 5715
mp 5648 878 878
intro 5717
intro 5718
mp 5655 878 5719
intro 5720
dne 5721
mp 5648 5716 5722
intro 5723
mp 5656 5724 878
mp 5671 878 5725
intro 5726
gen 5727
mp 5658 5660 5728
intro 5729
dne 5730
subst 5643 203 5 5644 5731
mp 5640 878 5732
intro 5733
gen 5734
mp 206 5637 5735
intro 5736
dne 5737
intro 5738
gen 5739
gen 5740
mp 377 5635 5741
intro 5742
= 347 178
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 345 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 357 5753
all 5754
= 5649 0
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5648 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
ind 357
+ 58 0
= 5767 0
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 339 5772
imp 5773 89
spec 5763 0 878
spec 339 1 878
mp 339 878 5776
* 203 0
+ 5778 0
= 5779 0
spec 5769 0 878
* 6 0
+ 5782 0
= 5783 1
mul0 203
law 5785
add0 5778
law 5787
subst 5784 5778 0 5786 5788
mp 5780 5781 5789
intro 5790
mp 5771 5777 5791
intro 5792
mp 5774 5775 5793
intro 5794
mp 5765 5766 5795
+ 625 5
= 5797 341
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 1973 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
mp 351 878 878
intro 5808
intro 5809
mp 353 878 5810
intro 5811
dne 5812
* 617 1
+ 5814 5
= 5815 252
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5675 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
= 6 341
imp 5826 89
s 178
+ 5828 1
= 5829 252
imp 5830 89
all 5831
imp 5832 89
+ 625 178
= 5834 341
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
spec 5823 6 878
= 179 252
imp 5843 89
all 5844
imp 5845 89
imp 5477 89
s 341
+ 5848 1
= 5849 5
imp 5850 89
all 5851
imp 5852 89
imp 5847 5853
imp 1993 5854
spec 220 6 878
spec 5855 341 5856
mp 5846 5857 878
mp 5827 5858 878
mp 5833 878 5859
+ 346 6
= 5861 178
spec 5836 1 878
+ 622 178
= 5864 1
s 347
+ 622 17
s 5867
= 5868 203
refl 5866
law 5870
subst 5869 347 17 878 5871
addS 346 5
law 5873
subst 5865 5866 178 5872 5874
mp 5862 5863 5875
intro 5876
mp 5838 5860 5877
intro 5878
mp 5841 5842 5879
intro 5880
mp 5825 878 5881
intro 5882
+ 625 0
= 5884 341
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 2889 5889
imp 5890 89
spec 5823 0 878
spec 339 122 878
mp 2889 878 5893
* 341 203
+ 5895 0
= 5896 178
spec 5886 203 878
+ 3408 0
= 5899 1
+ 346 341
= 3251 1
+ 64 1
+ 64 178
= 5903 5904
= 1 252
subst 5476 6 341 878 5495
refl 341
law 5908
subst 5906 341 6 5907 5909
+ 58 6
refl 5911
law 5912
subst 5905 6 341 5910 5913
subst 5902 5861 178 5875 5914
mulS 341 1
law 5916
add0 5895
law 5918
subst 5900 5895 5901 5917 5919
subst 5900 5901 178 5915 5920
mp 5897 5898 5921
intro 5922
mp 5888 5894 5923
intro 5924
mp 5891 5892 5925
intro 5926
mp 5825 878 5927
intro 5928
mp 5827 5883 5929
intro 5930
dne 5931
mp 5825 878 5932
intro 5933
gen 5934
mp 350 5813 5935
intro 5936
dne 5937
intro 5938
mp 345 878 878
intro 5940
intro 5941
mp 353 878 5942
intro 5943
dne 5944
mp 345 5939 5945
mp 5807 878 5946
intro 5947
gen 5948
mp 356 878 5949
intro 5950
dne 5951
intro 5952
gen 5953
mp 5755 5796 5954
gen 5955
mp 359 5743 5956
intro 5957
gen 3631
mp 340 5958 5959
intro 5960
spec 208 1 878
mp 202 5962 3605
intro 5963
gen 5964
mp 335 5961 5965
intro 5966
mp 102 878 1558
spec 92 1 878
mp 92 878 5969
intro 878
intro 5971
gen 5972
mp 326 5970 5973
intro 5974
mp 329 5968 5975
intro 5976
gen 5977
mp 333 5967 5978
intro 5979
spec 224 1 878
spec 223 0 5981
mp 321 5982 878
mp 112 5983 3532
intro 5984
gen 5985
mp 323 5980 5986
intro 5987
imp 5253 658
imp 131 5989
spec 224 5 878
spec 5990 1 5991
imp 202 131
imp 463 5993
spec 303 5 878
spec 5994 1 5995
mp 300 5996 878
mp 202 5997 878
mp 118 5992 5998
spec 303 1 878
spec 302 5 6000
mp 314 6001 878
mp 1275 6002 878
mp 214 5999 6003
mp 114 878 6004
intro 6005
subst 114 0 5 1552 878
intro 6007
= 48 17
imp 6009 89
all 6010
imp 6011 89
spec 309 5 878
subst 425 1 0 878 878
mp 6012 6013 6014
mp 399 6008 6015
subst 1931 1 5 6016 3602
mp 114 878 6017
intro 6018
mp 202 6006 6019
intro 6020
dne 6021
mp 114 878 6022
intro 6023
subst 658 0 1 3603 878
intro 6025
spec 309 1 878
subst 314 5 0 878 878
mp 308 6027 6028
mp 201 6026 6029
mp 114 878 6030
intro 6031
mp 1275 6024 6032
intro 6033
dne 6034
intro 6035
intro 6036
gen 6037
gen 6038
mp 318 5988 6039
intro 6040
spec 49 1 878
= 1 2620
refl 48
law 6044
subst 6043 48 5 878 6045
subst 658 48 0 6042 6046
mp 399 878 6047
intro 6048
gen 6049
mp 307 878 6050
intro 6051
dne 6052
intro 6053
gen 6054
mp 310 6041 6055
intro 6056
= 2356 17
imp 6058 89
all 6059
imp 6060 89
= 123 158
imp 6062 89
all 6063
imp 6064 89
= 138 156
imp 6066 89
all 6067
imp 6068 89
= 157 5
imp 6070 89
all 6071
imp 6072 89
imp 6073 1983
imp 6069 6074
imp 118 5101
imp 5028 6076
all 6077
spec 135 17 878
spec 6078 70 6079
spec 6075 5 6080
= 138 520
imp 6082 89
all 6083
imp 6084 89
imp 289 6085
spec 295 17 878
spec 6086 1 6087
mp 289 6088 3537
mp 6065 6081 6089
imp 4016 6073
spec 120 70 878
spec 6091 5 6092
mp 297 6093 878
mp 6061 6090 6094
intro 6095
= 158 381
subst 6097 1 0 878 1176
subst 4016 2396 0 2412 6098
subst 658 70 0 6099 4029
mp 399 878 6100
intro 6101
mp 202 6096 6102
mp 127 878 6103
intro 6104
gen 6105
mp 299 878 6106
intro 6107
dne 6108
intro 6109
intro 6110
gen 6111
gen 6112
mp 304 6057 6113
intro 6114
+ 1084 1
= 6116 69
imp 6117 89
all 6118
imp 6119 89
= 25 1084
imp 6121 89
all 6122
imp 6123 89
* 122 51
= 123 6125
imp 6126 89
all 6127
imp 6128 89
+ 6125 1
= 6130 5
imp 6131 89
all 6132
imp 6133 89
imp 6134 131
imp 6129 6135
imp 118 1983
imp 5427 6137
all 6138
* 5 51
spec 135 5 878
spec 6139 6140 6141
spec 6136 59 6142
= 5 6140
imp 658 131
spec 120 5 878
spec 6145 6140 6146
= 1 1084
spec 53 5 878
refl 6140
law 6150
subst 6148 6140 5 6149 6151
mp 6144 6147 6152
mp 6124 6143 6153
= 6130 158
imp 6155 89
all 6156
imp 6157 89
imp 289 6158
imp 1853 6159
= 138 137
imp 6161 89
all 6162
imp 6163 89
= 157 520
imp 6165 89
all 6166
imp 6167 89
imp 118 6168
imp 6164 6169
all 6170
= 2468 158
imp 6172 89
all 6173
imp 6174 89
imp 118 6175
imp 2942 6176
all 6177
all 6178
spec 167 5 878
spec 6179 5 6180
spec 6171 51 6181
spec 6160 1 6182
mp 1849 6183 1875
mp 289 6184 878
mp 6120 6154 6185
intro 6186
gen 6187
gen 6188
mp 296 6115 6189
intro 6190
imp 244 89
spec 250 1 878
spec 249 5 6193
= 1067 899
s 1040
+ 6196 1
= 6197 797
imp 6198 89
all 6199
imp 6200 89
s 792
+ 6202 1
= 6203 5
imp 6204 89
all 6205
imp 6206 89
= 1040 1
imp 6208 89
imp 6207 6209
spec 199 1067 878
spec 6210 899 6211
= 6203 158
imp 6213 89
all 6214
imp 6215 89
imp 1983 6216
imp 701 6217
imp 2423 6218
= 637 137
imp 6220 89
all 6221
imp 6222 89
s 589
+ 6224 1
= 6225 520
imp 6226 89
all 6227
imp 6228 89
imp 118 6229
imp 262 6230
imp 6223 6231
all 6232
spec 274 1 878
spec 273 5 6234
spec 6233 17 6235
spec 6219 17 6236
mp 244 6237 878
mp 279 6238 878
spec 107 17 878
mp 1853 6239 6240
mp 6201 6212 6241
= 797 1
subst 965 70 1067 1071 878
subst 6243 69 1067 6244 907
subst 1548 899 1067 6245 1556
mp 6195 6242 6246
intro 6247
mp 6192 6194 6248
mp 118 5992 6249
imp 1993 89
imp 6251 5253
spec 250 5 878
spec 6252 1 6253
= 899 1067
s 797
+ 6256 1
= 6257 1040
imp 6258 89
all 6259
imp 6260 89
s 880
+ 6262 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
imp 6243 89
imp 6267 6268
spec 199 899 878
spec 6269 1067 6270
= 6263 69
imp 6272 89
all 6273
imp 6274 89
imp 1983 6275
imp 701 6276
imp 1989 6277
= 2983 122
imp 6279 89
all 6280
imp 6281 89
s 1436
+ 6283 1
= 6284 158
imp 6285 89
all 6286
imp 6287 89
imp 118 6288
imp 262 6289
imp 6282 6290
all 6291
all 6292
spec 274 5 878
spec 6293 1 6294
spec 272 17 6295
spec 6278 17 6296
mp 196 6297 878
mp 279 6298 878
mp 1853 6299 6240
mp 6261 6271 6300
mp 6255 6301 6245
intro 6302
mp 248 6254 6303
mp 214 6250 6304
intro 6305
intro 6306
gen 6307
gen 6308
gen 6309
mp 285 6191 6310
intro 6311
* 252 17
+ 6313 1
= 6314 158
imp 6315 89
all 6316
imp 6317 89
= 264 6313
imp 6319 89
all 6320
imp 6321 89
s 1589
+ 6323 1
* 617 122
= 6324 6325
imp 6326 89
all 6327
imp 6328 89
+ 6325 1
= 6330 5
imp 6331 89
all 6332
imp 6333 89
= 6324 5
imp 6335 89
all 6336
imp 6337 89
imp 6334 6338
imp 6329 6339
* 773 137
s 6341
+ 6342 1
= 6343 17
imp 6344 89
all 6345
imp 6346 89
= 6343 5
imp 6348 89
all 6349
imp 6350 89
imp 118 6351
imp 6347 6352
all 6353
s 158
spec 135 6355 878
spec 6354 2988 6356
spec 6340 70 6357
+ 156 51
+ 6359 1
= 6360 6313
imp 6361 89
all 6362
imp 6363 89
= 264 6359
imp 6365 89
all 6366
imp 6367 89
+ 1589 51
= 6324 6369
imp 6370 89
all 6371
imp 6372 89
+ 6369 1
= 6374 5
imp 6375 89
all 6376
imp 6377 89
imp 6378 6338
imp 6373 6379
+ 158 51
spec 6354 6381 6356
spec 6380 2988 6382
= 6355 6381
= 263 1
imp 6385 6338
spec 120 6355 878
spec 6386 6381 6387
+ 51 1040
= 1 6359
= 6359 1
+ 1040 51
+ 792 1
+ 1 792
= 6393 6394
spec 15 1040 878
spec 6395 51 6396
= 6359 5453
refl 6381
law 6399
subst 6398 158 1040 1632 6400
subst 6391 6392 6389 6397 6401
subst 6390 6381 6389 6402 6400
+ 792 51
= 1 6404
= 6404 1
+ 1040 0
s 6407
+ 792 0
s 6409
= 6410 203
add0 1040
law 6412
refl 6408
law 6414
subst 6411 6407 1040 6413 6415
addS 1040 0
law 6417
subst 6406 6408 6196 6416 6418
refl 6392
law 6420
subst 6405 6392 6196 6419 6421
= 263 203
refl 6355
law 6424
subst 6423 158 1040 1632 6425
subst 6385 6196 6392 6422 6426
subst 6385 6392 6389 6397 6427
subst 6385 6389 6381 6403 6428
mp 6384 6388 6429
mp 6368 6383 6430
+ 156 17
+ 6432 1
= 6433 6313
imp 6434 89
all 6435
imp 6436 89
= 6360 6432
imp 6438 89
all 6439
imp 6440 89
+ 1589 122
= 6374 6442
imp 6443 89
all 6444
imp 6445 89
+ 6442 1
= 6447 5
imp 6448 89
all 6449
imp 6450 89
imp 6451 6378
imp 6446 6452
+ 6341 51
+ 6454 1
= 6455 17
imp 6456 89
all 6457
imp 6458 89
= 6455 5
imp 6460 89
all 6461
imp 6462 89
imp 118 6463
imp 6459 6464
all 6465
+ 158 5
spec 135 6381 878
spec 6466 6467 6468
spec 6453 2988 6469
= 157 156
imp 6471 89
all 6472
imp 6473 89
+ 1589 1
= 6475 1589
imp 6476 89
all 6477
imp 6478 89
+ 1589 5
= 6374 6480
imp 6481 89
all 6482
imp 6483 89
imp 289 6484
imp 6479 6485
+ 6341 1
= 6487 6341
imp 6488 89
all 6489
imp 6490 89
+ 6341 17
+ 6492 1
+ 6341 5
= 6493 6494
imp 6495 89
all 6496
imp 6497 89
imp 118 6498
imp 6491 6499
all 6500
* 924 486
+ 6502 1
= 6503 122
imp 6504 89
all 6505
imp 6506 89
+ 6502 17
+ 6508 1
= 6509 145
imp 6510 89
all 6511
imp 6512 89
imp 118 6513
imp 6507 6514
all 6515
all 6516
spec 154 158 878
spec 6517 158 6518
spec 6501 51 6519
spec 6486 5 6520
spec 107 158 878
mp 6474 6521 6522
mp 262 6523 878
mp 6441 6470 6524
= 6467 2988
= 6432 1
imp 6527 6451
spec 120 6467 878
spec 6528 2988 6529
+ 5 1040
= 1 6313
= 6313 1
+ 51 122
* 6534 5
+ 51 137
* 6536 17
= 6537 1
* 51 5
+ 6539 158
* 51 17
+ 6541 156
= 6542 1
+ 5 158
+ 17 156
= 6545 25
refl 6544
law 6547
subst 6546 158 1040 1632 6548
+ 1 156
= 6542 6550
spec 56 5 878
refl 6540
law 6553
subst 6551 6539 5 6552 6554
subst 6543 6544 6531 6549 6555
* 6536 1
+ 55 522
= 6557 6558
* 5475 1
+ 55 59
= 6560 6561
all 6562
spec 80 51 878
spec 6563 122 6564
spec 6559 5 6565
subst 6538 6540 6531 6556 6566
= 6313 1067
= 252 1
spec 4115 51 4116
= 1 5454
= 5454 1
s 2407
+ 137 0
s 6574
= 6575 203
refl 6573
law 6577
subst 6576 2407 122 2409 6578
addS 122 0
law 6580
subst 6572 6573 341 6579 6581
refl 5441
law 6583
subst 6571 5441 341 6582 6584
subst 6569 5441 6534 6570 6585
refl 2988
law 6587
subst 6568 341 6534 6586 6588
subst 6533 6535 6531 6567 6589
subst 6532 2988 6531 6590 6588
+ 1040 5
spec 6395 5 6396
= 6432 42
refl 6467
law 6595
subst 6594 158 1040 1632 6596
subst 6527 6592 6531 6593 6597
subst 6527 6531 2988 6591 6598
mp 6526 6530 6599
mp 6437 6525 6600
mp 6364 6431 6601
mp 6322 6358 6602
= 2983 137
imp 6604 89
all 6605
imp 6606 89
= 6330 520
imp 6608 89
all 6609
imp 6610 89
imp 131 6611
imp 6607 6612
= 3039 486
imp 6614 89
all 6615
imp 6616 89
= 3363 487
imp 6618 89
all 6619
imp 6620 89
imp 118 6621
imp 6617 6622
all 6623
= 3053 122
imp 6625 89
all 6626
imp 6627 89
= 3444 158
imp 6629 89
all 6630
imp 6631 89
imp 118 6632
imp 6628 6633
all 6634
all 6635
spec 167 341 878
spec 6636 17 6637
spec 6624 5 6638
spec 6613 1 6639
mp 257 6640 878
mp 118 6641 878
mp 6318 6603 6642
intro 6643
intro 6644
intro 6645
gen 6646
gen 6647
gen 6648
gen 6649
mp 275 6312 6650
intro 6651
mp 196 878 3503
intro 6653
dne 6654
intro 6655
gen 6656
gen 6657
mp 251 6652 6658
intro 6659
imp 1931 89
spec 220 1 878
spec 219 5 6662
mp 214 6663 5257
spec 6145 1 6146
subst 1931 1 5 878 3602
mp 114 6665 6666
mp 118 878 6667
intro 6668
mp 6661 6664 6669
intro 6670
gen 6671
gen 6672
mp 247 6660 6673
intro 6674
imp 127 89
= 231 230
= 123 137
imp 6678 89
all 6679
imp 6680 89
= 230 1585
imp 6682 2049
imp 6681 6683
= 1585 231
imp 6685 657
imp 5427 6686
all 6687
spec 236 5 878
spec 6688 17 6689
spec 6684 1 6690
imp 1983 89
imp 6692 1956
spec 216 17 878
spec 6693 5 6694
mp 6676 6695 878
mp 735 6691 6696
* 122 6
= 1 6698
refl 230
law 6700
subst 6699 230 231 878 6701
mp 6677 6697 6702
subst 400 5 17 6703 1551
mp 37 878 6704
intro 6705
= 1585 230
= 122 17
imp 6707 6708
imp 142 6709
* 137 203
= 6711 231
imp 6712 2693
imp 5028 6713
all 6714
spec 236 17 878
spec 6715 5 6716
spec 6710 1 6717
mp 127 6718 878
mp 232 6719 878
mp 37 878 6720
intro 6721
mp 6676 6706 6722
intro 6723
dne 6724
intro 6725
gen 6726
gen 6727
gen 6728
mp 240 6675 6729
intro 6730
* 1 6
= 6732 0
= 137 138
= 1 6574
refl 2407
law 6736
subst 6735 2407 122 2409 6737
subst 6734 0 1 3603 6738
subst 882 123 17 878 6739
intro 6740
= 5903 0
+ 899 1
= 6743 0
imp 6744 201
spec 228 64 878
spec 6745 1 6746
+ 899 5
= 6748 1
* 5 178
= 1 6750
mulS 1 5
law 6752
refl 6732
law 6754
subst 6751 6732 5903 6753 6755
subst 6749 6732 0 878 6756
mp 6742 6747 6757
mp 201 6741 6758
intro 6759
+ 6698 6732
+ 6698 0
= 6761 6762
+ 1 6750
= 6764 5529
= 6750 0
imp 6765 6766
* 17 341
+ 1 6768
= 6769 13
= 6768 5
imp 6770 6771
all 6772
spec 46 6732 878
spec 6773 0 6774
spec 6767 6698 6775
* 137 178
+ 6777 6750
= 6778 1
* 123 6
* 4879 178
= 6781 1
* 17 6
* 122 178
= 6784 1
+ 6777 0
= 1 6786
add0 6698
law 6788
refl 6762
law 6790
subst 6787 6762 6698 6789 6791
= 1 6777
refl 6698
law 6794
subst 6793 6698 6783 878 6795
subst 6785 6698 6762 6792 6796
* 1 178
= 6781 6798
refl 6780
law 6800
subst 6799 123 17 878 6801
subst 6782 6783 6762 6797 6802
+ 1040 122
+ 64 6804
+ 1 6805
= 1 6781
* 4531 5475
+ 5 137
+ 51 17
* 6809 6810
= 6811 1
+ 1 64
+ 6813 6804
+ 5 899
+ 6815 1
+ 5 6743
= 6816 6817
spec 23 1 878
spec 22 64 6819
spec 6818 6804 6820
* 1 5475
* 122 5475
+ 6822 6823
* 5 6810
* 137 6810
+ 6825 6826
= 6827 1
+ 6813 6823
+ 6815 6826
= 6830 6816
= 6826 1
+ 122 1040
spec 4115 1040 4116
+ 6125 158
+ 1120 156
= 6836 1
+ 122 158
+ 137 156
= 6839 138
refl 6838
law 6841
subst 6840 158 1040 1632 6842
= 6836 6550
spec 53 122 878
refl 6835
law 6846
subst 6844 6125 122 6845 6847
subst 6837 6838 6833 6843 6848
* 137 258
+ 1120 522
= 6850 6851
* 486 8
+ 487 489
= 6853 6854
all 6855
spec 74 122 878
spec 6856 51 6857
spec 6852 5 6858
subst 6832 6835 6833 6849 6859
subst 6832 6833 6804 6834 6860
refl 6829
law 6862
subst 6831 6823 6804 6861 6863
+ 1 6826
= 6827 6865
= 6825 1
+ 52 64
+ 6140 899
+ 1 899
= 6869 6870
spec 53 1 878
refl 6868
law 6873
subst 6871 52 1 6872 6874
* 5 258
+ 6140 59
= 6876 6877
spec 74 1 878
spec 73 51 6879
spec 6878 5 6880
subst 6867 6868 6813 6875 6881
refl 6824
law 6883
subst 6866 6822 6813 6882 6884
subst 6828 6829 6814 6864 6885
* 6809 1
+ 59 522
= 6887 6888
spec 80 1 878
spec 79 122 6890
spec 6889 5475 6891
subst 6812 6824 6814 6886 6892
subst 6812 6814 6806 6821 6893
* 4531 6
* 6809 178
= 6896 6887
refl 6895
law 6898
subst 6897 6 5475 5493 6899
spec 4115 1 4116
subst 6799 123 4531 6901 6801
subst 6782 6895 6808 6900 6902
subst 6782 6808 6806 6894 6903
subst 6807 6780 6806 6904 6801
+ 6804 6813
+ 792 137
+ 6907 6815
= 6908 1
+ 64 122
+ 1 6910
+ 1040 6911
+ 899 137
+ 5 6913
+ 792 6914
= 6915 1
+ 1040 6910
+ 1 6917
+ 792 6913
+ 5 6919
= 6920 8
+ 792 6743
+ 899 6393
= 6922 6923
+ 1281 8
+ 1281 1
+ 5 6926
= 6925 6927
all 6928
spec 34 1040 878
spec 6929 64 6930
spec 6924 122 6931
refl 6918
law 6933
subst 6921 6917 6805 6932 6934
+ 792 8
+ 5 6393
= 6936 6937
spec 6929 1 6930
spec 6938 6910 6939
subst 6916 6918 6806 6935 6940
+ 122 6813
+ 1040 6942
+ 137 6815
+ 792 6944
= 6945 6393
= 6944 1
+ 122 64
+ 1 6948
+ 137 899
+ 5 6950
= 6951 8
spec 4115 64 4116
refl 6949
law 6954
subst 6952 6948 6910 6953 6955
+ 137 8
+ 5 138
= 6957 6958
+ 486 8
+ 5 2938
= 6960 6961
all 6962
spec 34 122 878
spec 6963 1 6964
spec 6959 64 6965
subst 6947 6949 6911 6956 6966
refl 6943
law 6968
subst 6946 6942 6911 6967 6969
+ 6907 1
+ 792 138
= 6971 6972
+ 1281 5
+ 6974 1
= 6975 6925
all 6976
spec 23 1040 878
spec 6977 122 6978
spec 6973 6813 6979
subst 6909 6943 6912 6970 6980
subst 6909 6912 6806 6941 6981
+ 6804 6732
+ 6907 6750
= 6984 6971
= 6750 1
= 6750 59
subst 6987 6 5475 5493 6755
subst 6986 6822 6813 6882 6988
refl 6983
law 6990
subst 6985 6732 6813 6989 6991
= 6778 6764
= 6777 1
= 6777 522
subst 6995 6 5475 5493 6795
subst 6994 6823 6804 6861 6996
refl 6761
law 6998
subst 6993 6698 6804 6997 6999
subst 6779 6983 6906 6992 7000
subst 6779 6906 6806 6982 7001
subst 6779 6806 6780 6905 7002
subst 6779 6780 6762 6803 7003
mp 6763 6776 7004
mp 6733 6760 7005
mp 6708 878 7006
intro 7007
gen 7008
mp 126 878 7009
intro 7010
dne 7011
intro 7012
intro 7013
gen 7014
gen 7015
gen 7016
mp 237 6731 7017
intro 7018
+ 5 203
= 7020 0
= 203 0
imp 7021 7022
imp 227 7023
all 7024
= 5529 0
imp 7026 3579
ind 227
mp 7027 7028 3595
= 9 0
nz 8
law 7031
s 18
= 7033 1
+ 17 6
= 1 7035
addS 5 1
law 7037
refl 7020
law 7039
subst 7036 7020 9 7038 7040
subst 7034 7020 0 878 7041
mp 7030 7032 7042
intro 7043
dne 7044
intro 7045
intro 7046
gen 7047
mp 7025 7029 7048
gen 7049
mp 229 7019 7050
intro 7051
= 179 17
imp 7053 89
all 7054
imp 7055 89
spec 191 5 878
spec 5512 1 5513
spec 1995 5 7058
imp 659 1993
imp 131 7060
spec 220 5 878
spec 7061 1 7062
mp 118 7063 878
mp 197 7064 878
mp 196 7059 7065
mp 214 7066 878
mp 7056 7057 7067
intro 7068
dne 7069
intro 7070
intro 7071
gen 7072
gen 7073
mp 225 7052 7074
intro 7075
mp 202 5962 878
spec 255 1 878
+ 252 5
= 7079 1
= 1 143
refl 145
law 7082
subst 7081 145 17 878 7083
subst 379 17 145 7084 3639
= 7079 138
+ 51 4531
+ 122 203
+ 137 6
= 1 7089
= 7089 1
+ 122 258
+ 137 5475
= 7093 1
+ 51 123
+ 51 4879
= 7096 258
refl 7095
law 7098
subst 7097 123 4531 6901 7099
+ 137 258
+ 51 138
= 7101 7102
spec 6963 51 6964
spec 7103 1 7104
subst 7094 7095 7087 7100 7105
= 7089 138
refl 7088
law 7108
subst 7107 203 258 5541 7109
subst 7091 7092 7087 7106 7110
subst 7090 7088 7087 7111 7109
+ 6534 1
+ 6536 5
= 7114 1
+ 6536 1
= 7116 7102
+ 5475 1
+ 51 8
= 7118 7119
all 7120
spec 23 51 878
spec 7121 122 7122
spec 7117 1 7123
subst 7115 7095 7087 7100 7124
= 7079 13
refl 637
law 7127
subst 7126 341 6534 6586 7128
subst 7080 7113 7087 7125 7129
subst 7080 7087 7088 7112 7130
subst 7086 203 5 5644 7131
subst 7080 145 17 7085 7132
mp 1986 7078 7133
intro 7134
mp 257 878 7135
intro 7136
gen 7137
mp 206 7077 7138
intro 7139
dne 7140
mp 1989 878 7141
intro 7142
= 122 123
= 1 2407
add0 17
law 7146
refl 5481
law 7148
subst 7145 5481 17 7147 7149
subst 7144 0 1 3603 7150
subst 909 25 5 878 7151
mp 37 878 7152
intro 7153
dne 7154
mp 1989 878 7155
intro 7156
mp 202 7143 7157
intro 7158
dne 7159
mp 1989 878 7160
intro 7161
gen 7162
mp 117 878 7163
intro 7164
dne 7165
intro 7166
intro 7167
gen 7168
gen 7169
mp 221 7076 7170
intro 7171
= 8 178
imp 7173 89
all 7174
imp 7175 89
imp 248 7176
all 7177
imp 216 7178
all 7179
imp 112 89
imp 7181 321
all 7182
ind 216
mp 112 878 3532
intro 7185
dne 7186
intro 7187
gen 7188
mp 7183 7184 7189
= 8 252
imp 7191 89
all 7192
imp 7193 89
spec 185 1 878
spec 184 17 7195
spec 6693 1 878
imp 1983 2921
spec 185 17 878
spec 7198 1 7199
mp 131 7200 878
subst 2893 203 5 5644 7201
mp 1989 878 7202
intro 7203
mp 5249 7197 7204
mp 5253 7196 7205
subst 7194 203 5 5644 7206
mp 1884 878 7207
intro 7208
gen 7209
mp 206 7077 7210
intro 7211
dne 7212
mp 7176 878 7213
intro 7214
= 8 341
imp 7216 89
all 7217
imp 7218 89
spec 112 6 878
subst 7219 0 1 3603 7220
mp 7176 878 7221
intro 7222
mp 202 7215 7223
intro 7224
dne 7225
intro 7226
gen 7227
intro 7228
gen 7229
mp 7180 7190 7230
mp 217 7172 7231
intro 7232
imp 7022 89
= 6 203
imp 7235 89
all 7236
imp 7237 89
imp 7234 7238
imp 208 7239
all 7240
imp 3579 89
= 0 203
imp 7243 89
all 7244
imp 7245 89
imp 7242 7246
ind 208
mp 3579 878 2021
intro 7249
dne 7250
intro 7251
mp 7247 7248 7252
= 203 203
spec 7236 1 878
refl 203
law 7256
mp 7254 7255 7257
intro 7258
intro 7259
intro 7260
gen 7261
mp 7241 7253 7262
mp 209 7233 7263
intro 7264
mp 196 7059 878
spec 120 1 878
spec 119 5 7267
subst 400 5 1 878 1551
mp 1931 7268 7269
mp 214 7266 7270
mp 7056 7057 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 200 7265 7276
intro 7277
nz 1
law 7279
= 7020 4031
+ 1 6
= 7282 5529
= 6 0
imp 7283 7284
+ 1 178
= 7286 13
= 178 5
imp 7287 7288
all 7289
spec 46 203 878
spec 7290 0 7291
spec 7285 5 7292
= 7035 1
+ 178 5
= 7295 1
= 1 5481
refl 4031
law 7298
subst 7297 4031 5 4033 7299
subst 7296 5 4031 7300 878
+ 51 13
= 1 7295
+ 6810 5
= 7304 1
+ 51 18
= 7306 258
refl 7119
law 7308
subst 7307 8 13 4973 7309
+ 6810 1
+ 51 25
= 7311 7312
spec 7121 5 7122
spec 7313 1 7314
subst 7305 7119 7302 7310 7315
= 7295 13
refl 7
law 7318
subst 7317 6 5475 5493 7319
subst 7296 7118 7302 7316 7320
subst 7303 7 7302 7321 7319
+ 5 258
+ 17 5475
= 7324 1
+ 17 258
= 7326 7312
+ 122 8
+ 5 123
= 7328 7329
all 7330
spec 34 5 878
spec 7331 51 7332
spec 7327 1 7333
subst 7325 7119 7302 7310 7334
= 7035 25
subst 7336 203 258 5541 7040
subst 7294 7323 7302 7335 7337
subst 7294 7302 7 7322 7338
subst 7294 7 4031 7301 7339
mp 7281 7293 7340
mp 7022 7280 7341
mp 89 878 7342
intro 7343
gen 7344
mp 189 878 7345
intro 7346
dne 7347
intro 7348
gen 7349
mp 192 7278 7350
intro 7351
spec 2958 1 878
+ 341 5
= 7354 203
= 1 145
refl 25
law 7357
subst 7356 25 5 878 7358
subst 400 5 25 7359 1551
= 7354 1
+ 51 42
s 25
s 145
= 1 7364
= 7364 1
+ 42 51
+ 4496 51
= 7368 1
+ 1 6810
= 7323 7119
spec 34 1 878
spec 33 51 7372
spec 7371 17 7373
+ 1 5413
+ 5 5441
= 7376 8
spec 4532 51 4533
refl 7375
law 7379
subst 7377 5413 6810 7378 7380
+ 4496 1
= 7382 7329
spec 22 17 6819
spec 7383 51 7384
subst 7369 7375 7370 7381 7385
subst 7369 7370 7362 7374 7386
s 42
= 1 7368
+ 42 0
s 7390
+ 4496 0
s 7392
= 7393 203
add0 42
law 7395
refl 7391
law 7397
subst 7394 7390 42 7396 7398
addS 42 0
law 7400
subst 7369 7391 7388 7399 7401
refl 7367
law 7403
subst 7389 7367 7388 7402 7404
= 7364 203
refl 7363
law 7407
subst 7406 25 42 4534 7408
subst 7366 7388 7367 7405 7409
subst 7366 7367 7362 7387 7410
subst 7365 7363 7362 7411 7408
+ 6534 5
= 7413 1
+ 51 145
= 7415 258
refl 7312
law 7417
subst 7416 25 42 4534 7418
= 7113 7095
spec 7121 17 7122
spec 7420 1 7421
subst 7414 7312 7362 7419 7422
= 7354 13
= 341 1
= 1 5441
= 5441 1
= 6573 203
refl 5482
law 7429
subst 7428 5481 17 7147 7430
addS 17 0
law 7432
subst 7427 5482 178 7431 7433
refl 5413
law 7435
subst 7426 5413 178 7434 7436
subst 7425 5413 6810 7378 7437
refl 179
law 7439
subst 7424 178 6810 7438 7440
subst 7361 7311 7362 7423 7441
subst 7361 7362 7363 7412 7442
subst 7355 25 5 7360 7443
mp 180 7353 7444
intro 7445
mp 2960 878 7446
intro 7447
gen 7448
mp 117 878 7449
intro 7450
dne 7451
intro 7452
gen 7453
gen 7454
mp 186 7352 7455
intro 7456
spec 140 1 878
+ 123 5
= 7459 18
= 5008 123
= 4879 122
imp 7461 7462
+ 486 17
+ 7464 1
= 7465 8
= 7464 5
imp 7466 7467
all 7468
spec 40 123 878
spec 7469 17 7470
spec 7463 5 7471
+ 4879 17
= 7473 1
+ 1 4496
+ 143 5
= 1 7476
= 7476 1
+ 4798 5
= 7479 1
+ 5 4531
spec 7331 1 7332
spec 32 122 7482
+ 17 4879
= 7484 25
refl 7329
law 7486
subst 7485 123 4531 6901 7487
+ 4798 1
+ 17 138
= 7489 7490
= 169 7328
all 7492
spec 23 5 878
spec 7493 122 7494
spec 7491 1 7495
subst 7480 7329 7481 7488 7496
subst 7480 7481 7475 7483 7497
= 7476 13
refl 169
law 7500
subst 7499 145 4496 4823 7501
subst 7478 7382 7475 7498 7502
subst 7477 169 7475 7503 7501
+ 4531 5
+ 6809 17
= 7506 1
+ 1 145
+ 5 143
= 7509 8
refl 7508
law 7511
subst 7510 145 4496 4823 7512
+ 6809 1
= 7514 6958
spec 22 122 6819
spec 7515 5 7516
subst 7507 7508 7475 7513 7517
= 7473 42
refl 7459
law 7520
subst 7519 123 4531 6901 7521
subst 7474 7505 7475 7518 7522
subst 7474 7475 169 7504 7523
subst 7474 169 18 878 7524
mp 7460 7472 7525
mp 124 7458 7526
intro 7527
mp 142 878 7528
intro 7529
gen 7530
mp 172 878 7531
intro 7532
dne 7533
intro 7534
gen 7535
gen 7536
gen 7537
mp 177 7457 7538
intro 7539
= 6475 156
imp 7541 89
all 7542
imp 7543 89
= 6487 1589
imp 7545 89
all 7546
imp 7547 89
+ 1040 522
+ 1589 7549
= 7550 156
spec 7546 7549 878
+ 792 64
+ 6341 7553
= 7554 901
+ 773 17
= 1 7556
refl 5019
law 7558
subst 7557 5019 137 878 7559
subst 2480 137 5019 7560 3089
* 7556 5
+ 792 7562
+ 6341 7563
* 7556 1
= 7564 7565
= 1 4879
refl 123
law 7568
subst 7567 123 17 878 7569
subst 379 17 123 7570 3639
= 7564 1
+ 1040 1281
+ 1606 7573
+ 64 7574
* 5019 123
* 7556 4879
= 1 7577
= 7577 1
+ 5 486
* 7580 4531
+ 17 773
* 7582 6809
= 7583 1
+ 64 1040
+ 1606 1281
+ 7585 7586
+ 899 792
+ 4247 1291
+ 7588 7589
= 7590 1
+ 1040 7586
+ 64 7592
+ 792 7589
+ 899 7594
= 7595 6743
+ 4247 1
+ 792 7597
+ 4247 6393
= 7598 7599
spec 6929 1606 6930
spec 7600 1281 7601
refl 7593
law 7603
subst 7596 7592 7574 7602 7604
+ 7588 1
= 7606 6923
+ 797 5
+ 7608 1
+ 797 8
= 7609 7610
all 7611
spec 23 64 878
spec 7612 1040 7613
spec 7607 7586 7614
subst 7591 7593 7575 7605 7615
* 5 4531
* 486 4531
+ 7617 7618
* 17 6809
* 773 6809
+ 7620 7621
= 7622 1
+ 7585 7618
+ 7588 7621
= 7625 7606
= 7621 1
+ 489 1589
+ 1445 6341
= 7629 1
+ 1606 1589
+ 4247 6341
= 7632 7597
= 943 4133
spec 66 486 878
spec 7634 122 7635
refl 7631
law 7637
subst 7633 1589 1281 7636 7638
+ 1 6341
= 7629 7640
spec 7634 1 7635
refl 7628
law 7643
subst 7641 489 1606 7642 7644
subst 7630 7631 7586 7639 7645
* 773 8
+ 1445 943
= 7647 7648
spec 5308 1 5309
spec 7649 122 7650
subst 7627 7628 7586 7646 7651
refl 7624
law 7653
subst 7626 7618 7586 7652 7654
+ 1 7621
= 7622 7656
= 7620 1
+ 59 1040
+ 69 792
= 7660 6394
= 70 1067
spec 66 5 878
spec 7662 1 7663
refl 7659
law 7665
subst 7661 59 64 7664 7666
* 122 8
+ 158 381
= 7668 7669
all 7670
spec 74 5 878
spec 7671 1 7672
spec 72 122 7673
subst 7658 7659 7585 7667 7674
refl 7619
law 7676
subst 7657 7617 7585 7675 7677
subst 7623 7624 7587 7655 7678
* 7582 1
+ 70 943
= 7680 7681
* 145 1
+ 381 59
= 7683 7684
all 7685
spec 80 5 878
spec 7686 486 7687
spec 7682 4531 7688
subst 7584 7619 7587 7679 7689
subst 7584 7587 7575 7616 7690
* 7580 123
* 7582 4879
= 7693 7680
refl 7692
law 7695
subst 7694 123 4531 6901 7696
* 1 4879
= 7577 7698
spec 4603 5 4604
refl 7576
law 7701
subst 7699 5019 7580 7700 7702
subst 7579 7692 7581 7697 7703
subst 7579 7581 7575 7691 7704
subst 7578 7576 7575 7705 7702
+ 1606 1040
+ 64 7707
+ 1281 7708
+ 4247 792
+ 899 7710
+ 1291 7711
= 7712 1
+ 1281 7707
+ 64 7714
+ 1291 7710
+ 899 7716
= 7717 6743
= 7716 1
+ 1281 1040
+ 1606 7720
+ 1291 792
+ 4247 7722
= 7723 7597
+ 1291 1
+ 1 1291
= 7725 7726
spec 15 1281 878
spec 7727 1040 7728
refl 7721
law 7730
subst 7724 7720 7573 7729 7731
+ 1291 7597
+ 4247 7725
= 7733 7734
+ 1394 8
+ 1394 1
+ 5 7737
= 7736 7738
all 7739
spec 34 1281 878
spec 7740 1606 7741
spec 7735 1040 7742
subst 7719 7721 7574 7732 7743
refl 7715
law 7745
subst 7718 7714 7574 7744 7746
+ 1291 6743
+ 899 7725
= 7748 7749
spec 7740 64 7741
spec 7750 7707 7751
subst 7713 7715 7575 7747 7752
* 5019 1
+ 1040 7754
+ 1281 7755
+ 1291 7563
= 7757 7725
= 7563 1
+ 64 1606
+ 1040 7760
+ 899 4247
+ 792 7762
= 7763 1
+ 1040 1606
+ 64 7765
+ 792 4247
+ 899 7767
= 7768 6743
spec 6395 1606 6396
refl 7766
law 7771
subst 7769 7765 7707 7770 7772
spec 6924 1606 6931
subst 7764 7766 7708 7773 7774
= 7563 6393
= 7562 1
* 7580 1
* 7582 5
= 7779 1
+ 59 489
+ 69 1445
= 7782 1
+ 64 489
+ 899 1445
= 7785 6743
refl 7784
law 7787
subst 7786 489 1606 7642 7788
= 7782 5277
refl 7781
law 7791
subst 7790 59 64 7664 7792
subst 7783 7784 7760 7789 7793
spec 7682 1 7688
subst 7780 7781 7760 7794 7795
= 7562 64
refl 7754
law 7798
subst 7797 5019 7580 7700 7799
subst 7777 7778 7760 7796 7800
refl 7755
law 7802
subst 7776 7754 7760 7801 7803
subst 7759 7761 7708 7775 7804
refl 7756
law 7806
subst 7758 7755 7708 7805 7807
+ 1 7563
= 7564 7809
+ 1589 7755
refl 7811
law 7812
subst 7810 1589 1281 7636 7813
subst 7572 7756 7709 7808 7814
subst 7572 7709 7575 7753 7815
subst 7572 7575 7576 7706 7816
subst 7566 123 17 7571 7817
subst 7555 5019 137 7561 7818
mp 7551 7552 7819
intro 7820
mp 7548 878 7821
intro 7822
gen 7823
mp 126 878 7824
intro 7825
dne 7826
mp 7544 878 7827
intro 7828
gen 7829
mp 141 878 7830
intro 7831
dne 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
mp 168 7540 7839
intro 7840
+ 486 122
+ 7842 1
= 7843 143
imp 7844 89
all 7845
imp 7846 89
+ 773 137
+ 7848 1
= 7849 7842
imp 7850 89
all 7851
imp 7852 89
+ 7842 8
= 7854 143
spec 7851 8 878
+ 7848 18
= 7857 4531
+ 7556 1
= 7857 7859
= 7857 1
+ 122 486
+ 5 7862
+ 1 7863
+ 5019 123
+ 7556 4879
= 1 7866
= 7866 1
+ 7580 4531
+ 7582 6809
= 7870 1
+ 1 7862
+ 5 7872
spec 32 7862 7482
+ 486 4531
+ 5 7875
+ 773 6809
+ 17 7877
= 7878 25
= 7877 1
+ 1 7842
+ 5 7848
= 7882 8
spec 4603 122 4604
refl 7881
law 7885
subst 7883 7842 7862 7884 7886
+ 924 8
+ 5 4732
= 7888 7889
all 7890
spec 34 486 878
spec 7891 1 7892
spec 4487 122 7893
subst 7880 7881 7872 7887 7894
refl 7876
law 7896
subst 7879 7875 7872 7895 7897
+ 7582 1
+ 17 2943
= 7899 7900
spec 7493 486 7494
spec 7901 4531 7902
subst 7871 7876 7873 7898 7903
subst 7871 7873 7864 7874 7904
+ 7580 123
+ 7582 4879
= 7907 7899
refl 7906
law 7909
subst 7908 123 4531 6901 7910
+ 1 4879
= 7866 7912
refl 7865
law 7914
subst 7913 5019 7580 7700 7915
subst 7868 7906 7869 7911 7916
subst 7868 7869 7864 7905 7917
subst 7867 7865 7864 7918 7915
+ 7862 13
+ 137 773
+ 7921 4951
= 7922 1
+ 1 7580
+ 122 7924
+ 5 7582
+ 137 7926
= 7927 1
+ 122 7580
+ 1 7929
+ 137 7582
+ 5 7931
= 7932 8
+ 137 25
= 7934 7490
spec 6963 5 6964
spec 7935 486 7936
refl 7930
law 7938
subst 7933 7929 7863 7937 7939
spec 6959 7580 6965
subst 7928 7930 7864 7940 7941
+ 486 13
+ 122 7943
+ 773 4951
+ 137 7945
= 7946 138
= 7945 1
+ 1 5019
+ 5 7556
= 7950 8
refl 7949
law 7952
subst 7951 5019 7580 7700 7953
spec 4487 5 7893
subst 7948 7949 7924 7954 7955
refl 7944
law 7957
subst 7947 7943 7924 7956 7958
+ 7921 1
+ 137 2943
= 7960 7961
= 5020 6960
all 7963
spec 23 122 878
spec 7964 486 7965
spec 7962 13 7966
subst 7923 7944 7925 7959 7967
subst 7923 7925 7864 7942 7968
+ 7862 8
+ 7921 18
= 7971 7960
refl 7970
law 7973
subst 7972 8 13 4973 7974
+ 1 18
= 7857 7976
refl 7854
law 7978
subst 7977 7842 7862 7884 7979
subst 7861 7970 7920 7975 7980
subst 7861 7920 7864 7969 7981
subst 7861 7864 7865 7919 7982
subst 7860 123 17 7571 7983
subst 7858 5019 137 7561 7984
mp 7855 7856 7985
intro 7986
mp 7853 878 7987
intro 7988
gen 7989
mp 126 878 7990
intro 7991
dne 7992
mp 7847 878 7993
intro 7994
gen 7995
mp 141 878 7996
intro 7997
dne 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
gen 8004
mp 155 7841 8005
intro 8006
= 6957 17
spec 2940 8 878
+ 486 18
= 8010 1
= 8010 13
= 1 7464
refl 4879
law 8014
subst 8013 4879 122 878 8015
refl 122
law 8017
subst 2317 122 4879 8016 8018
+ 1 6809
+ 7464 5
= 1 8021
= 8021 1
+ 17 486
+ 8024 5
= 8025 1
+ 5 3075
spec 32 137 7482
+ 17 5019
= 8029 25
spec 4239 1 4240
refl 6958
law 8032
subst 8030 138 3075 8031 8033
+ 8024 1
+ 17 2938
= 8035 8036
spec 7493 137 7494
spec 8037 1 8038
subst 8026 6958 8027 8034 8039
subst 8026 8027 8020 8028 8040
= 8021 13
spec 4239 5 4240
refl 5008
law 8044
subst 8042 4879 6809 8043 8045
subst 8023 7514 8020 8041 8046
subst 8022 5008 8020 8047 8045
+ 137 13
+ 486 4951
= 8050 1
+ 5 7464
= 8052 8
refl 7912
law 8054
subst 8053 4879 6809 8043 8055
spec 4488 1 4489
spec 6962 5 8057
subst 8051 7912 8020 8056 8058
= 8010 2938
refl 6957
law 8061
subst 8060 8 13 4973 8062
subst 8011 8049 8020 8059 8063
subst 8011 8020 5008 8048 8064
subst 8012 4879 122 8019 8065
subst 8011 123 17 7571 8066
mp 8008 8009 8067
intro 8068
mp 2942 878 8069
intro 8070
gen 8071
mp 126 878 8072
intro 8073
dne 8074
mp 5427 878 8075
intro 8076
gen 8077
mp 126 878 8078
intro 8079
dne 8080
intro 8081
intro 8082
gen 8083
gen 8084
gen 8085
mp 136 8007 8086
intro 8087
= 4031 1
spec 116 0 878
= 5481 1
subst 8091 5 1 878 4033
mp 8089 8090 8092
intro 8093
intro 8094
gen 8095
gen 8096
mp 121 8088 8097
intro 8098
spec 110 1 878
mp 3 8100 2618
intro 8101
gen 8102
mp 113 8099 8103
intro 8104
= 5529 1
spec 105 0 878
mp 8106 8107 5533
intro 8108
gen 8109
mp 108 8105 8110
intro 8111
* 1 0
= 8113 0
spec 100 0 878
mul0 1
law 8116
mp 8114 8115 8117
intro 8118
gen 8119
mp 103 8112 8120
intro 8121
spec 95 1 878
spec 56 1 878
mp 56 8123 8124
intro 8125
gen 8126
mp 98 8122 8127
intro 8128
spec 90 51 878
mp 53 8130 6872
intro 8131
gen 8132
mp 93 8129 8133
intro 8134
* 69 203
* 17 231
= 8136 8137
imp 84 8138
all 8139
* 59 0
* 5 8113
= 8141 8142
ind 84
* 69 0
= 8145 1
= 2396 70
= 1 3581
refl 8113
law 8149
subst 8148 8113 0 8117 8150
refl 3581
law 8152
subst 8147 0 8113 8151 8153
= 1 2396
mul0 5
law 8156
subst 8155 3581 0 8157 8153
subst 2012 3581 8142 8154 8158
mul0 59
law 8160
subst 8146 0 8142 8159 8161
mp 8143 8144 8162
* 589 6
= 8164 1
+ 82 69
* 589 5
+ 8167 589
= 8168 1
+ 83 69
* 122 69
+ 8171 589
= 8172 1
+ 59 5
* 17 8174
+ 69 17
* 122 8176
= 8177 381
= 1 6783
mulS 5 1
law 8180
refl 231
law 8182
subst 8179 231 8174 8181 8183
refl 8175
law 8185
subst 8178 8174 231 8184 8186
= 1 8177
* 122 364
+ 8171 381
= 8189 8190
* 137 8
+ 520 522
= 8192 8193
all 8194
spec 74 17 878
spec 8195 59 8196
spec 8191 5 8197
subst 8188 8175 8170 8198 8186
subst 8173 8175 8137 8187 8199
+ 1 589
= 8168 8201
refl 8166
law 8203
subst 8202 82 83 878 8204
subst 8169 8170 8137 8200 8205
mulS 69 1
law 8207
subst 8165 8166 8137 8206 8208
intro 8209
gen 8210
mp 8140 8163 8211
gen 8212
gen 8213
mp 87 8135 8214
intro 8215
* 4983 5
= 8217 1
* 1 18
* 5 4983
= 8220 1
+ 1067 64
+ 1040 899
= 8223 1
+ 70 64
+ 158 899
= 8226 2356
spec 66 1 878
spec 65 5 8228
refl 8225
law 8230
subst 8227 64 59 8229 8231
= 8223 6870
spec 65 17 8228
refl 8222
law 8235
subst 8233 1067 70 8234 8236
subst 8224 8225 77 8232 8237
* 5 123
+ 1040 59
= 8239 8240
spec 73 17 6879
spec 8241 5 8242
subst 8221 8222 77 8238 8243
* 4983 1
* 1 4983
= 8245 8246
spec 66 18 878
spec 8247 1 8248
subst 8218 8219 77 8244 8249
gen 8250
gen 8251
gen 8252
mp 81 8216 8253
intro 8254
* 17 7020
+ 69 230
= 8256 8257
imp 72 8258
all 8259
* 5 5529
+ 59 3581
= 8261 8262
ind 72
* 17 4031
= 8265 1
= 69 1
+ 59 0
+ 69 0
= 8269 364
refl 8268
law 8271
subst 8270 0 3581 8158 8272
= 1 8269
add0 59
law 8275
subst 8274 8268 59 8276 8272
subst 8267 8268 8262 8273 8277
= 8265 70
refl 8261
law 8280
subst 8279 5529 1 5533 8281
subst 8266 59 8262 8278 8282
mp 8263 8264 8283
* 122 7035
= 8285 1
* 17 9
* 122 7033
= 8288 1
+ 68 17
* 122 18
+ 8291 122
= 8292 1
+ 71 17
+ 589 158
+ 8295 122
= 8296 1
+ 70 17
+ 69 8298
+ 158 122
+ 589 8300
= 8301 590
mulS 17 1
law 8303
subst 6699 230 8298 8304 6701
refl 8299
law 8306
subst 8302 8298 230 8305 8307
+ 8295 1
+ 589 2356
= 8309 8310
+ 2674 1
+ 642 8
= 8312 8313
all 8314
spec 23 69 878
spec 8315 70 8316
spec 8311 17 8317
subst 8297 8299 8257 8308 8318
= 8292 4531
refl 8290
law 8321
subst 8320 68 71 878 8322
subst 8293 8294 8257 8319 8323
mulS 17 8
law 8325
subst 8289 8290 8257 8324 8326
= 8285 381
refl 8256
law 8329
subst 8328 7020 9 7038 8330
subst 8286 8287 8257 8327 8331
intro 8332
gen 8333
mp 8260 8284 8334
gen 8335
gen 8336
mp 75 8255 8337
intro 8338
* 203 5
= 231 8340
imp 65 8341
all 8342
= 8113 48
ind 65
= 3581 1
subst 6043 48 0 6042 6045
subst 8346 0 48 8347 8117
mp 8344 8345 8348
= 6783 1
= 8176 1
+ 64 5
* 6 17
= 1 8353
spec 62 1 878
spec 61 5 8355
refl 8340
law 8357
subst 8354 8340 8352 8356 8358
= 8176 42
refl 8174
law 8361
subst 8360 59 64 878 8362
subst 8351 8352 8340 8359 8363
subst 8350 8174 8340 8364 8181
intro 8365
gen 8366
mp 8343 8349 8367
gen 8368
mp 67 8339 8369
intro 8370
* 6 203
+ 231 203
= 8372 8373
imp 61 8374
all 8375
+ 8113 0
= 5778 8377
ind 61
= 5782 1
+ 3581 0
= 1 8381
add0 8113
law 8383
refl 8377
law 8385
subst 8382 8377 8113 8384 8386
subst 2012 8113 8377 8387 8151
subst 8380 0 8377 8388 5786
mp 8378 8379 8389
* 178 6
= 8391 1
+ 2973 178
= 8393 1
+ 60 6
+ 69 5
+ 8396 178
= 8397 1
+ 60 5
s 8399
+ 8396 17
s 8401
= 8402 1
+ 8174 1
s 8404
+ 8176 5
s 8406
= 8407 1
+ 8174 203
+ 8176 6
= 8410 7282
refl 8409
law 8412
subst 8411 8174 231 8184 8413
= 1 8410
addS 8174 1
law 8416
subst 8415 8409 8405 8417 8413
subst 8408 8409 8373 8414 8418
= 8402 203
+ 8396 1
+ 364 5
= 8421 8422
+ 2609 1
+ 590 5
= 8424 8425
all 8426
spec 29 59 878
spec 8427 1 8428
spec 8423 5 8429
refl 8400
law 8431
subst 8420 8399 8404 8430 8432
subst 8403 8405 8373 8419 8433
addS 60 5
law 8435
subst 8398 8400 8373 8434 8436
= 8393 7286
subst 8438 58 60 878 5913
subst 8394 8395 8373 8437 8439
mulS 6 1
law 8441
subst 8392 5911 8373 8440 8442
intro 8443
gen 8444
mp 8376 8390 8445
gen 8446
mp 63 8371 8447
intro 8448
* 51 203
= 8450 203
imp 56 8451
all 8452
* 51 0
= 8454 0
ind 56
mul0 51
law 8457
mp 8455 8456 8458
* 51 6
= 8460 1
+ 55 51
+ 6539 51
= 8463 1
+ 55 0
s 8465
+ 6539 0
s 8467
= 8468 1
s 55
s 6539
= 8471 203
refl 8470
law 8473
subst 8472 55 1 878 8474
= 8468 203
add0 55
law 8477
refl 8466
law 8479
subst 8476 8465 55 8478 8480
subst 8469 8470 203 8475 8481
addS 55 0
law 8483
subst 8464 8466 203 8482 8484
mulS 51 1
law 8486
subst 8461 8462 203 8485 8487
intro 8488
gen 8489
mp 8453 8459 8490
mp 57 8449 8491
intro 8492
= 6140 1
+ 8113 1
+ 3581 5
= 8496 1
= 8496 13
refl 8495
law 8499
subst 8498 8113 0 8117 8500
subst 8497 2 1 2618 8501
mulS 1 0
law 8503
subst 8494 8495 1 8502 8504
gen 8505
mp 54 8493 8506
intro 8507
* 0 203
= 8509 0
imp 49 8510
all 8511
* 0 0
= 8513 0
ind 49
mul0 0
law 8516
mp 8514 8515 8517
* 0 6
= 8519 1
+ 48 0
+ 2620 0
= 8522 1
add0 48
law 8524
subst 8523 48 0 878 8525
mulS 0 1
law 8527
subst 8520 8521 0 8526 8528
intro 8529
gen 8530
mp 8512 8518 8531
mp 50 8508 8532
intro 8533
= 123 25
imp 8535 6708
= 138 8
imp 8537 2693
all 8538
spec 40 17 878
spec 8539 5 8540
spec 8536 1 8541
= 145 1
= 4496 1
spec 14 5 5523
subst 8544 13 8 8545 878
subst 8543 42 8 8546 4534
mp 36 8542 8547
intro 8548
gen 8549
gen 8550
gen 8551
mp 47 8534 8552
intro 8553
+ 17 203
= 8555 7020
imp 8556 37
imp 38 8557
all 8558
= 4031 5529
imp 8560 114
ind 38
subst 8091 5529 1 5533 878
subst 658 4031 1 8563 7300
intro 8564
mp 8561 8562 8565
= 7363 9
inj 25 8
law 8568
+ 122 6
= 8570 1
subst 8571 7020 9 7038 878
= 1 8570
addS 17 1
law 8574
refl 8555
law 8576
subst 8573 8555 7363 8575 8577
subst 7366 8555 9 8572 8578
mp 8567 8569 8579
mp 36 878 8580
intro 8581
intro 8582
gen 8583
mp 8559 8566 8584
gen 8585
gen 8586
mp 41 8554 8587
intro 8588
+ 122 18
= 8590 1
+ 4983 5
= 8592 1
+ 4951 1
+ 5074 1
+ 17 123
= 8595 8596
spec 7493 17 7494
spec 8597 1 8598
= 8592 13
spec 4532 5 4533
refl 19
law 8602
subst 8600 18 4951 8601 8603
subst 8593 8594 31 8599 8604
= 1 8592
+ 4983 1
+ 122 25
= 8607 8608
= 5008 6957
all 8610
spec 23 17 878
spec 8611 5 8612
spec 8609 1 8613
subst 8606 19 20 8614 8603
subst 8591 19 31 8605 8615
gen 8616
gen 8617
gen 8618
mp 35 8589 8619
intro 8620
+ 17 13
+ 145 17
= 1 8623
spec 8611 1 8612
spec 7492 5 8625
refl 26
law 8627
subst 8624 26 8622 8626 8628
= 8590 123
refl 20
law 8631
subst 8630 8 13 4973 8632
subst 8591 8622 26 8629 8633
subst 8593 20 26 8634 8614
gen 8635
gen 8636
gen 8637
mp 30 8621 8638
intro 8639
+ 18 203
+ 17 7020
= 8641 8642
imp 21 8643
all 8644
+ 8 0
+ 5 5529
= 8646 8647
ind 21
+ 18 0
= 8650 1
= 18 25
= 1 4031
refl 5529
law 8654
subst 8653 5529 1 5533 8655
refl 8
law 8657
subst 8652 1 5529 8656 8658
add0 8
law 8660
subst 8651 8 8647 8659 8661
mp 8648 8649 8662
+ 4983 6
= 8664 1
s 19
s 8592
= 8667 1
s 20
s 8590
= 8670 1
+ 17 9
+ 122 7033
= 8673 123
refl 8672
law 8675
subst 8674 9 7020 7041 8676
= 1 8673
addS 17 8
law 8679
subst 8678 8672 8669 8680 8676
subst 8671 8672 8642 8677 8681
= 8667 203
refl 8666
law 8684
subst 8683 19 20 878 8685
subst 8668 8669 8642 8682 8686
addS 18 1
law 8688
subst 8665 8666 8642 8687 8689
intro 8690
gen 8691
mp 8645 8663 8692
gen 8693
gen 8694
mp 24 8640 8695
intro 8696
+ 203 5
= 7020 8698
imp 14 8699
all 8700
= 5529 2
ind 14
= 1 5009
refl 2
law 8705
subst 8704 2 1 2618 8706
subst 8089 1 2 8707 5533
mp 8702 8703 8708
s 13
+ 6 17
= 1 8711
spec 11 1 878
spec 10 5 8713
refl 8698
law 8715
subst 8712 8698 8710 8714 8716
= 7033 203
refl 9
law 8719
subst 8718 8 13 878 8720
subst 7034 8710 8698 8717 8721
subst 7294 9 8698 8722 7038
intro 8723
gen 8724
mp 8701 8709 8725
gen 8726
mp 16 8697 8727
intro 8728
+ 6 203
s 7020
= 8730 8731
imp 10 8732
all 8733
+ 203 0
= 8735 5530
ind 10
+ 6 0
= 8738 1
subst 7235 1 5529 8656 7257
add0 203
law 8741
subst 8739 203 5530 8740 8742
mp 8736 8737 8743
+ 178 6
= 8745 1
s 7
s 7295
= 8748 1
s 9
s 7033
= 8751 203
refl 8750
law 8753
subst 8752 9 7020 7041 8754
= 8748 203
refl 8747
law 8757
subst 8756 7 9 878 8758
subst 8749 8750 8731 8755 8759
addS 6 1
law 8761
subst 8746 8747 8731 8760 8762
intro 8763
gen 8764
mp 8734 8744 8765
gen 8766
mp 12 8729 8767
intro 8768
+ 0 203
= 8770 203
imp 3 8771
all 8772
+ 0 0
= 8774 0
ind 3
add0 0
law 8777
mp 8775 8776 8778
+ 0 6
= 8780 1
s 2
s 5009
= 8783 203
refl 8782
law 8785
subst 8784 2 1 878 8786
addS 0 1
law 8788
subst 8781 8782 203 8787 8789
intro 8790
gen 8791
mp 8773 8779 8792
mp 4 8769 8793"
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
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 9 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n0 * n3) = (n2 * n1)) → (((n0 = n2) → ((n1 = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (((n0 * n3) = (n2 * n1)) → ((n0 = n2) ∧ (n1 = n3))))))))))) :=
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
