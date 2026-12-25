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
  peanis_table% "v n6
v n1
* 0 1
v n2
v n4
* 3 4
+ 2 5
s 6
v n0
+ 7 8
v n5
* 10 1
v n3
* 12 4
+ 11 13
= 9 14
bot
imp 15 16
all 17
imp 18 16
+ 6 8
= 20 14
imp 21 16
all 22
imp 23 16
+ 14 8
= 25 6
imp 26 16
all 27
imp 28 16
imp 29 16
imp 30 16
imp 24 31
imp 32 16
imp 19 33
imp 33 19
imp 35 16
imp 34 36
imp 37 16
all 38
all 39
all 40
all 41
all 42
all 43"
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
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 1 0
imp 137 89
s 1
= 5 139
imp 140 89
all 141
imp 142 89
imp 138 143
all 144
imp 103 89
= 8 17
imp 147 89
all 148
imp 149 89
imp 146 150
all 151
all 152
imp 99 89
= 123 5
imp 155 89
all 156
imp 157 89
imp 154 158
imp 103 159
all 160
all 161
= 7 17
imp 163 89
all 164
imp 165 89
imp 146 166
all 167
all 168
v n6
* 170 5
v n4
* 17 172
+ 171 173
+ 174 1
v n5
* 176 5
* 107 172
+ 177 178
= 175 179
imp 180 89
all 181
imp 182 89
+ 179 1
= 184 174
imp 185 89
all 186
imp 187 89
imp 188 89
imp 189 89
imp 183 190
imp 191 89
s 174
+ 193 1
= 194 179
imp 195 89
all 196
imp 197 89
imp 192 198
imp 198 192
hyp
= 175 193
imp 202 89
all 203
imp 204 89
v n7
* 206 17
* 107 176
+ 207 208
+ 209 1
s 209
= 210 211
imp 212 89
all 213
imp 214 89
+ 211 1
= 216 5
imp 217 89
all 218
imp 219 89
= 210 5
imp 221 89
all 222
imp 223 89
imp 220 224
imp 215 225
* 172 1
* 17 107
+ 227 228
v n8
* 230 107
* 172 170
+ 231 232
+ 233 1
= 234 17
imp 235 89
all 236
imp 237 89
= 234 5
imp 239 89
all 240
imp 241 89
imp 103 242
imp 238 243
all 244
* 176 1
* 5 107
+ 246 247
s 248
spec 120 248 201
spec 245 249 250
spec 226 229 251
spec 97 248 201
mp 205 252 253
mp 198 254 201
mp 183 201 255
= 194 174
imp 257 89
all 258
imp 259 89
spec 135 248 201
* 170 17
* 172 176
+ 262 263
= 216 264
imp 265 89
all 266
imp 267 89
+ 264 1
= 269 5
imp 270 89
all 271
imp 272 89
imp 273 220
imp 268 274
s 233
+ 276 1
= 277 17
imp 278 89
all 279
imp 280 89
= 277 5
imp 282 89
all 283
imp 284 89
imp 103 285
imp 281 286
all 287
spec 120 249 201
spec 288 229 289
spec 275 248 290
mp 198 291 201
mp 188 292 201
mp 260 261 293
intro 294
mp 189 256 295
intro 296
intro 297
mp 200 201 298
imp 273 89
= 7 264
imp 301 89
all 302
imp 303 89
imp 300 304
spec 168 229 201
spec 305 248 306
mp 189 201 201
intro 308
intro 309
mp 191 201 310
intro 311
dne 312
mp 189 307 313
intro 314
mp 199 299 315
intro 316
gen 317
gen 318
gen 319
gen 320
gen 321
gen 322
intro 323
= 1 5
imp 325 89
spec 161 1 201
spec 160 5 327
imp 116 89
= 8 107
imp 330 89
all 331
imp 332 89
imp 329 333
spec 152 5 201
spec 334 1 335
mp 146 336 201
mp 150 328 337
= 17 1
imp 339 116
spec 105 5 201
spec 340 1 341
refl 1
law 343
subst 325 1 5 201 344
mp 99 342 345
mp 103 201 346
intro 347
mp 326 338 348
intro 349
gen 350
gen 351
mp 169 324 352
intro 353
s 107
+ 355 1
= 356 17
imp 357 89
all 358
imp 359 89
spec 144 1 201
mp 138 361 201
s 172
+ 363 1
= 364 107
imp 365 89
all 366
imp 367 89
spec 366 1 201
+ 363 5
= 370 1
+ 107 5
= 1 107
+ 172 17
= 1 374
refl 372
law 376
subst 375 372 17 201 377
refl 17
law 379
subst 373 17 372 378 380
+ 172 1
= 370 382
= 1 17
refl 5
law 385
subst 384 5 139 201 386
+ 1 107
+ 51 388
+ 107 139
+ 172 6
= 1 391
= 391 1
+ 51 1
+ 107 394
+ 51 5
+ 172 396
= 397 1
+ 51 108
+ 172 5
+ 51 400
= 401 394
+ 1 172
= 382 403
spec 15 107 201
spec 404 1 405
refl 399
law 407
subst 402 108 388 406 408
+ 172 394
+ 51 382
= 410 411
+ 176 8
+ 176 1
+ 5 414
= 413 415
all 416
spec 34 107 201
spec 417 51 418
spec 412 1 419
subst 398 399 389 409 420
= 391 382
= 6 1
+ 1 51
spec 15 1 201
spec 14 51 425
+ 5 51
= 1 427
= 427 1
+ 1 0
s 430
+ 5 0
s 432
= 433 139
add0 1
law 435
refl 431
law 437
subst 434 430 1 436 438
addS 1 0
law 440
subst 429 431 139 439 441
refl 424
law 443
subst 428 424 139 442 444
subst 423 424 394 426 445
refl 390
law 447
subst 422 139 394 446 448
subst 393 395 389 421 449
subst 392 390 389 450 448
+ 51 107
+ 452 1
+ 51 172
+ 454 5
= 455 1
+ 454 1
= 457 411
+ 396 1
+ 51 8
= 459 460
all 461
spec 23 51 201
spec 462 107 463
spec 458 1 464
subst 456 399 389 409 465
= 370 13
= 363 1
+ 107 51
spec 404 51 405
+ 172 51
= 1 471
= 471 1
+ 107 0
s 474
+ 172 0
s 476
= 477 139
add0 107
law 479
refl 475
law 481
subst 478 474 107 480 482
addS 107 0
law 484
subst 473 475 355 483 485
refl 469
law 487
subst 472 469 355 486 488
subst 468 469 452 470 489
refl 356
law 491
subst 467 355 452 490 492
subst 371 453 389 466 493
subst 371 389 390 451 494
subst 383 139 5 387 495
subst 371 372 17 381 496
mp 357 369 497
intro 498
mp 368 201 499
intro 500
gen 501
mp 142 362 502
intro 503
dne 504
mp 360 201 505
intro 506
= 107 1
= 107 108
subst 325 1 0 201 344
= 1 474
+ 17 0
add0 17
law 513
refl 512
law 515
subst 511 512 17 514 516
subst 509 0 1 510 517
subst 508 25 5 201 518
mp 37 201 519
intro 520
dne 521
mp 360 201 522
intro 523
mp 138 507 524
intro 525
dne 526
mp 360 201 527
intro 528
gen 529
mp 102 201 530
intro 531
dne 532
intro 533
intro 534
gen 535
gen 536
mp 162 354 537
intro 538
imp 158 89
= 8 122
imp 541 89
all 542
imp 543 89
imp 540 544
all 545
imp 152 546
all 547
imp 92 89
= 8 0
imp 550 89
all 551
imp 552 89
imp 549 553
all 554
ind 152
spec 92 1 201
mp 92 201 557
intro 558
dne 559
intro 560
gen 561
mp 555 556 562
= 25 355
imp 564 89
all 565
imp 566 89
= 8 363
imp 568 89
all 569
imp 570 89
spec 129 1 201
spec 128 17 572
= 382 5
imp 574 89
all 575
imp 576 89
imp 577 89
= 8 172
imp 579 89
all 580
imp 581 89
imp 578 582
spec 583 1 201
= 364 5
imp 585 89
all 586
imp 587 89
= 364 6
imp 589 89
all 590
imp 591 89
imp 577 592
spec 129 17 201
spec 593 1 594
mp 116 595 201
subst 588 139 5 387 596
mp 360 201 597
intro 598
mp 329 584 599
mp 333 573 600
subst 571 139 5 387 601
mp 567 201 602
intro 603
gen 604
mp 142 362 605
intro 606
dne 607
mp 544 201 608
intro 609
= 8 355
imp 611 89
all 612
imp 613 89
spec 92 6 201
subst 614 0 1 510 615
mp 544 201 616
intro 617
mp 138 610 618
intro 619
dne 620
intro 621
gen 622
intro 623
gen 624
mp 548 563 625
mp 153 539 626
intro 627
= 139 0
imp 629 89
= 6 139
imp 631 89
all 632
imp 633 89
imp 630 634
imp 144 635
all 636
= 0 0
imp 638 89
= 0 139
imp 640 89
all 641
imp 642 89
imp 639 643
ind 144
refl 0
law 646
mp 638 201 647
intro 648
dne 649
intro 650
mp 644 645 651
= 139 139
spec 632 1 201
refl 139
law 655
mp 653 654 656
intro 657
intro 658
intro 659
gen 660
mp 637 652 661
mp 145 628 662
intro 663
nz 1
law 665
+ 5 139
= 667 432
+ 1 6
= 669 430
= 6 0
imp 670 671
+ 1 122
= 673 13
= 122 5
imp 674 675
all 676
spec 46 139 201
spec 677 0 678
spec 672 5 679
+ 17 6
= 681 1
+ 122 5
= 683 1
= 1 512
add0 5
law 686
refl 432
law 688
subst 685 432 5 687 689
subst 684 5 432 690 201
+ 51 13
= 1 683
+ 51 17
+ 694 5
= 695 1
+ 51 18
= 697 394
= 25 42
spec 15 5 201
spec 699 1 700
refl 460
law 702
subst 698 8 13 701 703
+ 694 1
+ 51 25
= 705 706
spec 462 5 463
spec 707 1 708
subst 696 460 692 704 709
= 683 13
= 122 1
spec 699 51 700
+ 17 51
= 1 714
= 714 1
s 512
= 717 139
refl 433
law 719
subst 718 432 5 687 720
addS 5 0
law 722
subst 716 433 6 721 723
refl 427
law 725
subst 715 427 6 724 726
subst 712 427 396 713 727
refl 7
law 729
subst 711 6 396 728 730
subst 684 459 692 710 731
subst 693 7 692 732 730
+ 5 394
+ 17 396
= 735 1
+ 17 394
= 737 706
+ 107 8
+ 5 108
= 739 740
all 741
spec 34 5 201
spec 742 51 743
spec 738 1 744
subst 736 460 692 704 745
= 681 25
refl 667
law 748
subst 747 139 394 446 749
subst 682 734 692 746 750
subst 682 692 7 733 751
subst 682 7 432 691 752
mp 668 680 753
mp 629 666 754
mp 89 201 755
intro 756
gen 757
mp 133 201 758
intro 759
dne 760
intro 761
gen 762
mp 136 664 763
intro 764
= 356 122
imp 766 89
all 767
imp 768 89
spec 767 1 201
+ 355 5
= 771 139
= 1 372
refl 25
law 774
subst 773 25 5 201 775
subst 384 5 25 776 386
= 771 1
+ 51 42
s 25
s 372
= 1 781
= 781 1
+ 42 51
+ 5 107
+ 785 51
= 786 1
+ 1 694
= 734 460
spec 34 1 201
spec 33 51 790
spec 789 17 791
+ 1 714
+ 5 469
= 794 8
= 108 388
spec 15 17 201
spec 796 51 797
refl 793
law 799
subst 795 714 694 798 800
+ 785 1
= 802 740
spec 23 1 201
spec 22 17 804
spec 803 51 805
subst 787 793 788 801 806
subst 787 788 779 792 807
s 42
= 1 786
+ 42 0
s 811
+ 785 0
s 813
= 814 139
add0 42
law 816
refl 812
law 818
subst 815 811 42 817 819
addS 42 0
law 821
subst 787 812 809 820 822
refl 784
law 824
subst 810 784 809 823 825
= 781 139
spec 796 1 797
refl 780
law 829
subst 827 25 42 828 830
subst 783 809 784 826 831
subst 783 784 779 808 832
subst 782 780 779 833 830
+ 452 5
= 835 1
+ 51 372
= 837 394
refl 706
law 839
subst 838 25 42 828 840
= 453 399
spec 462 17 463
spec 842 1 843
subst 836 706 779 841 844
= 771 13
= 355 1
= 1 469
= 469 1
= 475 139
refl 717
law 851
subst 850 512 17 514 852
addS 17 0
law 854
subst 849 717 122 853 855
refl 714
law 857
subst 848 714 122 856 858
subst 847 714 694 798 859
refl 123
law 861
subst 846 122 694 860 862
subst 778 705 779 845 863
subst 778 779 780 834 864
subst 772 25 5 777 865
mp 124 770 866
intro 867
mp 769 201 868
intro 869
gen 870
mp 102 201 871
intro 872
dne 873
intro 874
gen 875
gen 876
mp 130 765 877
intro 878
= 382 17
imp 880 89
all 881
imp 882 89
= 414 107
imp 884 89
all 885
imp 886 89
+ 172 8
= 888 17
spec 885 8 201
+ 176 18
= 891 1
= 1 400
refl 108
law 894
subst 893 108 17 201 895
subst 373 17 108 896 380
= 891 13
= 1 172
+ 176 17
= 1 900
refl 400
law 902
subst 901 400 107 201 903
refl 107
law 905
subst 899 107 400 904 906
+ 5 172
+ 1 908
+ 400 1
+ 900 5
= 1 911
= 911 1
+ 908 1
+ 17 176
+ 915 5
= 916 1
+ 5 403
spec 742 1 743
spec 32 172 919
+ 5 382
+ 176 5
+ 17 922
= 923 25
+ 1 176
= 414 925
spec 15 172 201
spec 926 1 927
refl 921
law 929
subst 924 382 403 928 930
+ 915 1
+ 17 414
= 932 933
+ 372 1
= 935 739
all 936
spec 23 5 201
spec 937 172 938
spec 934 1 939
subst 917 921 918 931 940
subst 917 918 909 920 941
= 911 13
spec 926 5 927
refl 910
law 945
subst 943 400 908 944 946
subst 913 914 909 942 947
subst 912 910 909 948 946
+ 172 13
+ 5 17
+ 176 951
= 952 1
+ 1 400
+ 5 900
= 955 8
refl 954
law 957
subst 956 400 908 944 958
+ 170 8
+ 170 1
+ 5 961
= 960 962
all 963
spec 34 172 201
spec 964 1 965
spec 416 5 966
subst 953 954 909 959 967
= 891 414
refl 888
law 970
subst 969 8 13 701 971
subst 892 950 909 968 972
subst 892 909 910 949 973
subst 898 400 107 907 974
subst 892 108 17 897 975
mp 889 890 976
intro 977
mp 887 201 978
intro 979
gen 980
mp 111 201 981
intro 982
dne 983
mp 883 201 984
intro 985
gen 986
mp 111 201 987
intro 988
dne 989
intro 990
intro 991
gen 992
gen 993
gen 994
mp 121 879 995
intro 996
= 432 1
spec 101 0 201
= 512 1
subst 1000 5 1 201 687
mp 998 999 1001
intro 1002
intro 1003
gen 1004
gen 1005
mp 106 997 1006
intro 1007
= 424 139
spec 95 51 201
= 1 6
subst 1011 139 394 446 656
subst 429 394 139 1012 426
mp 1009 1010 1013
intro 1014
gen 1015
mp 98 1008 1016
intro 1017
spec 90 1 201
spec 3 1 201
mp 3 1019 1020
intro 1021
gen 1022
mp 93 1018 1023
intro 1024
* 69 139
* 5 139
* 17 1027
= 1026 1028
imp 84 1029
all 1030
* 59 0
* 1 0
* 5 1033
= 1032 1034
ind 84
* 69 0
= 1037 1
= 0 1
* 5 0
* 17 0
= 1041 70
= 1 1040
mul0 1
law 1044
refl 1033
law 1046
subst 1043 1033 0 1045 1047
refl 1040
law 1049
subst 1042 0 1033 1048 1050
= 1 1041
mul0 5
law 1053
subst 1052 1040 0 1054 1050
subst 1039 1040 1034 1051 1055
mul0 59
law 1057
subst 1038 0 1034 1056 1058
mp 1035 1036 1059
* 107 17
* 1061 6
= 1062 1
+ 82 69
* 1061 5
+ 1065 1061
= 1066 1
+ 83 69
* 107 69
+ 1069 1061
= 1070 1
+ 59 5
* 17 1072
+ 69 17
* 107 1074
* 107 1
= 1075 1076
* 17 6
= 1 1078
mulS 5 1
law 1080
refl 1027
law 1082
subst 1079 1027 1072 1081 1083
refl 1073
law 1085
subst 1077 1072 1027 1084 1086
= 1 1075
+ 69 1
* 107 1089
+ 1069 1076
= 1090 1091
* 172 8
* 172 5
+ 1094 227
= 1093 1095
all 1096
spec 74 17 201
spec 1097 59 1098
spec 1092 5 1099
subst 1088 1073 1068 1100 1086
subst 1071 1073 1028 1087 1101
+ 1 1061
= 1066 1103
refl 1064
law 1105
subst 1104 82 83 201 1106
subst 1067 1068 1028 1102 1107
mulS 69 1
law 1109
subst 1063 1064 1028 1108 1110
intro 1111
gen 1112
mp 1031 1060 1113
gen 1114
gen 1115
mp 87 1025 1116
intro 1117
+ 107 17
* 1119 5
= 1120 1
* 1 18
* 5 1119
= 1123 1
* 1 17
+ 1125 64
* 5 17
+ 247 1127
= 1128 1
+ 70 64
* 107 5
+ 1131 1127
+ 1131 1
= 1132 1133
spec 66 1 201
spec 65 5 1135
refl 1130
law 1137
subst 1134 64 59 1136 1138
+ 1 1127
= 1128 1140
spec 65 17 1135
refl 1126
law 1143
subst 1141 1125 70 1142 1144
subst 1129 1130 77 1139 1145
* 5 108
+ 247 59
= 1147 1148
spec 74 1 201
spec 73 17 1150
spec 1149 5 1151
subst 1124 1126 77 1146 1152
* 1119 1
* 1 1119
= 1154 1155
spec 66 18 201
spec 1156 1 1157
subst 1121 1122 77 1153 1158
gen 1159
gen 1160
gen 1161
mp 81 1118 1162
intro 1163
* 17 667
* 17 139
+ 69 1166
= 1165 1167
imp 72 1168
all 1169
* 5 430
+ 59 1040
= 1171 1172
ind 72
* 17 432
= 1175 1
= 69 1
+ 59 0
+ 69 0
= 1179 1089
refl 1178
law 1181
subst 1180 0 1040 1055 1182
= 1 1179
add0 59
law 1185
subst 1184 1178 59 1186 1182
subst 1177 1178 1172 1183 1187
= 1175 70
refl 1171
law 1190
subst 1189 430 1 436 1191
subst 1176 59 1172 1188 1192
mp 1173 1174 1193
* 107 681
= 1195 1
* 17 9
s 18
* 107 1198
= 1199 1
+ 68 17
* 107 18
+ 1202 107
= 1203 1
+ 71 17
+ 1061 1131
+ 1206 107
= 1207 1
+ 70 17
+ 69 1209
+ 1131 107
+ 1061 1211
+ 1061 1
= 1212 1213
* 107 6
= 1 1215
mulS 17 1
law 1217
refl 1166
law 1219
subst 1216 1166 1209 1218 1220
refl 1210
law 1222
subst 1214 1209 1166 1221 1223
+ 1206 1
+ 1061 1133
= 1225 1226
* 172 107
+ 1228 5
+ 1229 1
+ 1228 8
= 1230 1231
all 1232
spec 23 69 201
spec 1233 70 1234
spec 1227 17 1235
subst 1208 1210 1167 1224 1236
= 1203 388
refl 1201
law 1239
subst 1238 68 71 201 1240
subst 1204 1205 1167 1237 1241
mulS 17 8
law 1243
subst 1200 1201 1167 1242 1244
= 1195 1076
addS 5 1
law 1247
refl 1165
law 1249
subst 1246 667 9 1248 1250
subst 1196 1197 1167 1245 1251
intro 1252
gen 1253
mp 1170 1194 1254
gen 1255
gen 1256
mp 75 1164 1257
intro 1258
* 139 5
= 1027 1260
imp 65 1261
all 1262
= 1033 48
ind 65
= 1040 1
* 0 5
= 1 1267
spec 49 1 201
refl 48
law 1270
subst 1268 48 0 1269 1271
subst 1266 0 48 1272 1045
mp 1264 1265 1273
= 1078 1
= 1074 1
+ 64 5
* 6 17
= 1 1278
spec 62 1 201
spec 61 5 1280
refl 1260
law 1282
subst 1279 1260 1277 1281 1283
= 1074 42
refl 1072
law 1286
subst 1285 59 64 201 1287
subst 1276 1277 1260 1284 1288
subst 1275 1072 1260 1289 1081
intro 1290
gen 1291
mp 1263 1274 1292
gen 1293
mp 67 1259 1294
intro 1295
* 6 139
+ 1027 139
= 1297 1298
imp 61 1299
all 1300
* 139 0
+ 1033 0
= 1302 1303
ind 61
* 6 0
= 1306 1
+ 1040 0
= 1 1308
add0 1033
law 1310
refl 1303
law 1312
subst 1309 1303 1033 1311 1313
subst 1039 1033 1303 1314 1048
mul0 139
law 1316
subst 1307 0 1303 1315 1317
mp 1304 1305 1318
* 122 6
= 1320 1
+ 58 6
* 122 5
+ 1323 122
= 1324 1
+ 60 6
+ 69 5
+ 1327 122
= 1328 1
+ 60 5
s 1330
+ 1327 17
s 1332
= 1333 1
+ 1072 1
s 1335
+ 1074 5
s 1337
= 1338 1
+ 1072 139
+ 1074 6
= 1341 669
refl 1340
law 1343
subst 1342 1072 1027 1084 1344
= 1 1341
addS 1072 1
law 1347
subst 1346 1340 1336 1348 1344
subst 1339 1340 1298 1345 1349
= 1333 139
+ 1327 1
+ 1089 5
= 1352 1353
+ 1061 5
+ 1355 1
+ 1213 5
= 1356 1357
all 1358
spec 29 59 201
spec 1359 1 1360
spec 1354 5 1361
refl 1331
law 1363
subst 1351 1330 1335 1362 1364
subst 1334 1336 1298 1350 1365
addS 60 5
law 1367
subst 1329 1331 1298 1366 1368
= 1324 673
refl 1322
law 1371
subst 1370 58 60 201 1372
subst 1325 1326 1298 1369 1373
mulS 6 1
law 1375
subst 1321 1322 1298 1374 1376
intro 1377
gen 1378
mp 1301 1319 1379
gen 1380
mp 63 1296 1381
intro 1382
* 51 139
= 1384 139
imp 56 1385
all 1386
* 51 0
= 1388 0
ind 56
mul0 51
law 1391
mp 1389 1390 1392
* 51 6
= 1394 1
+ 55 51
* 51 5
+ 1397 51
= 1398 1
+ 55 0
s 1400
+ 1397 0
s 1402
= 1403 1
s 55
s 1397
= 1406 139
refl 1405
law 1408
subst 1407 55 1 201 1409
= 1403 139
add0 55
law 1412
refl 1401
law 1414
subst 1411 1400 55 1413 1415
subst 1404 1405 139 1410 1416
addS 55 0
law 1418
subst 1399 1401 139 1417 1419
mulS 51 1
law 1421
subst 1395 1396 139 1420 1422
intro 1423
gen 1424
mp 1387 1393 1425
mp 57 1383 1426
intro 1427
* 5 51
= 1429 1
+ 1033 1
+ 1040 5
= 1432 1
= 1432 13
refl 1431
law 1435
subst 1434 1033 0 1045 1436
subst 1433 2 1 1020 1437
mulS 1 0
law 1439
subst 1430 1431 1 1438 1440
gen 1441
mp 54 1428 1442
intro 1443
* 0 139
= 1445 0
imp 49 1446
all 1447
* 0 0
= 1449 0
ind 49
mul0 0
law 1452
mp 1450 1451 1453
* 0 6
= 1455 1
+ 48 0
+ 1267 0
= 1458 1
add0 48
law 1460
subst 1459 48 0 201 1461
mulS 0 1
law 1463
subst 1456 1457 0 1462 1464
intro 1465
gen 1466
mp 1448 1454 1467
mp 50 1444 1468
intro 1469
= 108 25
= 107 17
imp 1471 1472
= 382 8
= 172 5
imp 1474 1475
all 1476
spec 40 17 201
spec 1477 5 1478
spec 1473 1 1479
= 372 1
= 785 1
spec 14 5 425
subst 1482 13 8 1483 201
subst 1481 42 8 1484 828
mp 36 1480 1485
intro 1486
gen 1487
gen 1488
gen 1489
mp 47 1470 1490
intro 1491
+ 17 139
= 1493 667
imp 1494 37
imp 38 1495
all 1496
= 432 430
imp 1498 99
ind 38
subst 1000 430 1 436 201
subst 339 432 1 1501 690
intro 1502
mp 1499 1500 1503
= 780 9
inj 25 8
law 1506
+ 107 6
= 1508 1
subst 1509 667 9 1248 201
= 1 1508
addS 17 1
law 1512
refl 1493
law 1514
subst 1511 1493 780 1513 1515
subst 783 1493 9 1510 1516
mp 1505 1507 1517
mp 36 201 1518
intro 1519
intro 1520
gen 1521
mp 1497 1504 1522
gen 1523
gen 1524
mp 41 1492 1525
intro 1526
+ 107 18
= 1528 1
+ 1119 5
= 1530 1
+ 951 1
+ 17 107
+ 1533 1
+ 17 108
= 1534 1535
spec 937 17 938
spec 1536 1 1537
= 1530 13
spec 796 5 797
refl 19
law 1541
subst 1539 18 951 1540 1542
subst 1531 1532 31 1538 1543
= 1 1530
+ 1119 1
+ 107 25
= 1546 1547
= 910 888
all 1549
spec 23 17 201
spec 1550 5 1551
spec 1548 1 1552
subst 1545 19 20 1553 1542
subst 1529 19 31 1544 1554
gen 1555
gen 1556
gen 1557
mp 35 1527 1558
intro 1559
+ 17 13
+ 372 17
= 1 1562
spec 1550 1 1551
spec 936 5 1564
refl 26
law 1566
subst 1563 26 1561 1565 1567
= 1528 108
refl 20
law 1570
subst 1569 8 13 701 1571
subst 1529 1561 26 1568 1572
subst 1531 20 26 1573 1553
gen 1574
gen 1575
gen 1576
mp 30 1560 1577
intro 1578
+ 18 139
+ 17 667
= 1580 1581
imp 21 1582
all 1583
+ 8 0
+ 5 430
= 1585 1586
ind 21
+ 18 0
= 1589 1
= 18 25
= 1 432
refl 430
law 1593
subst 1592 430 1 436 1594
refl 8
law 1596
subst 1591 1 430 1595 1597
add0 8
law 1599
subst 1590 8 1586 1598 1600
mp 1587 1588 1601
+ 1119 6
= 1603 1
s 19
s 1530
= 1606 1
s 20
s 1528
= 1609 1
+ 17 9
+ 107 1198
= 1612 108
= 1 681
subst 1614 667 9 1248 749
refl 1611
law 1616
subst 1613 9 667 1615 1617
= 1 1612
addS 17 8
law 1620
subst 1619 1611 1608 1621 1617
subst 1610 1611 1581 1618 1622
= 1606 139
refl 1605
law 1625
subst 1624 19 20 201 1626
subst 1607 1608 1581 1623 1627
addS 18 1
law 1629
subst 1604 1605 1581 1628 1630
intro 1631
gen 1632
mp 1584 1602 1633
gen 1634
gen 1635
mp 24 1579 1636
intro 1637
+ 139 5
= 667 1639
imp 14 1640
all 1641
= 430 2
ind 14
+ 0 5
= 1 1645
refl 2
law 1647
subst 1646 2 1 1020 1648
subst 998 1 2 1649 436
mp 1643 1644 1650
= 1198 1
s 13
+ 6 17
= 1 1654
spec 11 1 201
spec 10 5 1656
refl 1639
law 1658
subst 1655 1639 1653 1657 1659
= 1198 139
refl 9
law 1662
subst 1661 8 13 201 1663
subst 1652 1653 1639 1660 1664
subst 682 9 1639 1665 1248
intro 1666
gen 1667
mp 1642 1651 1668
gen 1669
mp 16 1638 1670
intro 1671
+ 6 139
s 667
= 1673 1674
imp 10 1675
all 1676
+ 139 0
= 1678 431
ind 10
+ 6 0
= 1681 1
subst 631 1 430 1595 656
add0 139
law 1684
subst 1682 139 431 1683 1685
mp 1679 1680 1686
+ 122 6
= 1688 1
s 7
s 683
= 1691 1
s 9
s 1198
= 1694 139
refl 1693
law 1696
subst 1695 9 667 1615 1697
= 1691 139
refl 1690
law 1700
subst 1699 7 9 201 1701
subst 1692 1693 1674 1698 1702
addS 6 1
law 1704
subst 1689 1690 1674 1703 1705
intro 1706
gen 1707
mp 1677 1687 1708
gen 1709
mp 12 1672 1710
intro 1711
+ 0 139
= 1713 139
imp 3 1714
all 1715
+ 0 0
= 1717 0
ind 3
add0 0
law 1720
mp 1718 1719 1721
+ 0 6
= 1723 1
s 2
s 1645
= 1726 139
refl 1725
law 1728
subst 1727 2 1 201 1729
addS 0 1
law 1731
subst 1724 1725 139 1730 1732
intro 1733
gen 1734
mp 1716 1722 1735
mp 4 1712 1736"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False) → ((((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False) → ((((∀ n6 : Nat, (((((n1 * n5) + (n3 * n2)) + n6) = ((n0 * n5) + (n4 * n2))) → False)) → False) → False) → False)) → False)) → ((((((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False) → ((((∀ n6 : Nat, (((((n1 * n5) + (n3 * n2)) + n6) = ((n0 * n5) + (n4 * n2))) → False)) → False) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2)))) → ((∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))) ∧ ((∃ n6 : Nat, ((((n1 * n5) + (n3 * n2)) + n6) = ((n0 * n5) + (n4 * n2)))) → False))) ∧ (((∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))) ∧ ((∃ n6 : Nat, ((((n1 * n5) + (n3 * n2)) + n6) = ((n0 * n5) + (n4 * n2)))) → False)) → (∃ n6 : Nat, (((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2)))))))))))) :=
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
