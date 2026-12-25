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
  peanis_table% "v n3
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
v n1
* 14 1
v n6
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
z
s 38
+ 39 1
= 40 0
imp 41 5
all 42
imp 43 5
v n2
* 45 14
= 46 9
* 45 1
= 48 0
= 15 0
imp 50 5
all 51
imp 52 5
= 15 45
imp 54 5
all 55
imp 56 5
= 1 39
imp 57 58
imp 53 59
all 60
imp 49 61
imp 47 62
imp 44 63
imp 37 64
all 65
all 66
all 67
all 68
all 69"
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
s 17
+ 146 1
= 147 6
imp 148 89
all 149
imp 150 89
imp 108 151
all 152
all 153
= 7 5
imp 155 89
all 156
imp 157 89
imp 158 89
all 159
= 147 5
imp 161 89
all 162
imp 163 89
imp 104 89
imp 164 165
all 166
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 108 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 165 164
imp 108 186
all 187
all 188
imp 182 104
imp 108 190
all 191
all 192
= 8 0
imp 194 169
all 195
all 196
* 17 171
* 5 171
= 198 199
imp 200 37
imp 117 201
all 202
all 203
all 204
all 201
all 206
all 207
+ 51 1
= 209 5
imp 210 89
all 211
imp 212 89
= 25 69
imp 214 89
all 215
imp 216 89
imp 213 217
all 218
all 219
= 70 5
imp 221 89
all 222
imp 223 89
imp 170 108
imp 224 225
all 226
all 227
= 48 5
imp 229 89
all 230
imp 231 89
imp 232 169
all 233
= 59 17
imp 235 89
all 236
imp 237 89
imp 238 104
imp 224 239
all 240
all 241
= 59 51
imp 243 89
all 244
imp 245 89
= 1 51
imp 246 247
all 248
= 17 0
imp 250 89
* 112 17
* 252 1
= 253 135
imp 254 89
all 255
imp 256 89
imp 257 224
imp 251 258
all 259
all 260
all 261
imp 224 257
all 263
all 264
all 265
hyp
spec 248 1 267
* 127 5
* 269 1
* 127 51
= 270 271
imp 272 89
all 273
imp 274 89
= 112 0
imp 276 89
= 127 0
imp 278 89
v n5
* 280 17
* 281 1
* 280 5
= 282 283
imp 284 89
all 285
imp 286 89
imp 287 224
imp 279 288
= 280 0
imp 290 89
v n6
* 292 17
* 293 1
* 292 5
= 294 295
imp 296 89
all 297
imp 298 89
imp 299 224
imp 291 300
all 301
spec 261 112 267
spec 302 1 303
spec 289 51 304
= 0 112
= 209 127
imp 307 89
all 308
imp 309 89
= 0 1
imp 311 89
imp 213 312
spec 167 0 267
spec 313 112 314
mp 310 315 267
= 1 127
refl 112
law 318
subst 317 112 0 267 319
mp 306 316 320
intro 321
mp 277 305 322
= 282 5
imp 324 89
all 325
imp 326 89
* 112 51
= 1 271
spec 53 112 267
refl 328
law 331
subst 329 328 112 330 332
= 270 280
imp 334 89
all 335
imp 336 89
= 270 292
imp 338 89
all 339
imp 340 89
v n7
= 59 342
imp 343 89
all 344
imp 345 89
= 59 292
imp 347 89
all 348
imp 349 89
= 59 280
imp 351 89
all 352
imp 353 89
imp 350 354
imp 346 355
* 112 1
* 127 1
= 358 280
imp 359 89
all 360
imp 361 89
all 356
imp 363 89
imp 362 364
= 358 292
imp 366 89
all 367
imp 368 89
imp 365 89
imp 370 89
imp 369 371
mp 370 267 267
intro 373
intro 374
mp 372 267 375
intro 376
dne 377
mp 363 267 267
intro 379
intro 380
mp 365 378 381
intro 382
dne 383
spec 356 357 384
= 59 112
imp 386 89
all 387
imp 388 89
imp 224 287
imp 224 299
all 391
spec 265 112 267
spec 392 1 393
spec 390 17 394
mp 389 395 267
subst 327 252 280 267 396
mp 341 385 397
spec 390 5 394
mp 238 399 267
subst 327 135 127 267 400
mp 337 398 401
subst 327 112 328 333 402
mp 275 323 403
mp 246 268 404
intro 405
intro 406
gen 407
intro 408
intro 409
intro 410
intro 411
gen 412
gen 413
gen 414
gen 415
gen 416
intro 417
* 127 112
* 419 1
= 420 133
imp 421 89
all 422
imp 423 89
spec 422 1 267
* 419 5
= 426 1
* 112 70
* 127 135
= 429 358
refl 428
law 431
subst 430 70 5 267 432
* 17 112
* 1 434
= 1 429
= 429 1
* 1 17
* 112 438
* 5 112
* 127 440
= 441 1
* 1 252
* 5 419
= 444 59
* 1 127
= 358 446
spec 66 112 267
spec 447 17 448
refl 443
law 450
subst 445 252 434 449 451
* 1 112
* 453 17
* 5 127
* 455 1
* 5 358
= 456 457
spec 86 1 267
spec 85 112 459
spec 458 17 460
* 357 17
* 269 112
= 463 453
spec 447 1 448
refl 462
law 466
subst 464 357 453 465 467
= 1 463
* 127 59
= 270 470
* 283 1
* 280 59
= 472 473
all 474
spec 86 112 267
spec 475 1 476
spec 471 17 477
subst 469 462 439 478 467
subst 442 462 454 468 479
subst 442 454 443 461 480
subst 442 443 435 452 481
= 357 453
spec 66 17 267
spec 483 1 484
subst 430 70 438 485 432
subst 437 439 435 482 486
subst 436 428 435 487 432
* 434 1
* 112 127
* 490 5
= 491 1
* 17 453
* 112 455
= 494 1
* 438 112
* 440 1
* 5 357
= 497 498
spec 85 17 459
spec 499 112 500
* 70 112
* 135 127
= 503 446
refl 502
law 505
subst 504 70 438 485 506
= 1 503
* 135 1
* 112 59
= 509 510
all 471
spec 86 17 267
spec 512 1 513
spec 511 112 514
subst 508 502 493 515 506
subst 495 502 496 507 516
subst 495 496 435 501 517
* 17 357
* 112 269
= 520 357
refl 519
law 522
subst 521 357 453 465 523
* 490 1
* 112 358
= 525 526
spec 512 112 513
spec 527 1 528
subst 492 519 493 524 529
subst 492 493 435 518 530
= 426 64
refl 253
law 533
subst 532 252 434 449 534
subst 427 489 435 531 535
subst 427 435 428 488 536
subst 427 428 135 433 537
mp 254 425 538
intro 539
mp 424 267 540
intro 541
gen 542
mp 223 267 543
intro 544
dne 545
intro 546
gen 547
gen 548
gen 549
mp 266 418 550
intro 551
= 357 17
imp 553 89
all 554
imp 555 89
spec 554 1 267
= 127 171
imp 558 89
all 559
spec 176 112 267
mp 277 561 267
= 135 17
* 135 171
= 564 198
* 133 171
* 112 171
= 566 567
= 133 112
imp 568 569
* 280 112
* 571 171
= 572 199
= 571 5
imp 573 574
all 575
spec 207 135 267
spec 576 17 577
spec 570 1 578
* 133 1
= 580 357
* 133 280
= 582 1
* 17 127
* 280 127
* 585 17
= 586 1
* 280 1
* 1 280
= 588 589
spec 66 127 267
spec 590 17 591
subst 587 133 584 592 267
* 5 490
= 1 586
* 127 280
* 596 17
= 597 1
* 17 280
* 127 599
= 600 1
* 440 127
* 584 1
* 17 358
= 603 604
all 511
spec 86 5 267
spec 606 112 607
spec 605 127 608
= 582 589
spec 447 5 448
refl 503
law 612
subst 610 135 440 611 613
= 1 582
* 127 70
= 580 616
spec 475 5 476
spec 617 127 618
subst 615 503 494 619 613
subst 601 503 602 614 620
subst 601 602 594 609 621
* 127 281
= 623 358
spec 590 5 591
refl 520
law 626
subst 624 269 455 625 627
* 596 1
* 127 588
= 629 630
spec 475 127 476
spec 631 5 632
subst 598 520 494 628 633
subst 598 494 594 622 634
= 586 438
spec 590 112 591
refl 426
law 638
subst 636 419 490 637 639
subst 587 491 594 635 640
subst 595 426 594 641 639
subst 583 602 594 609 614
subst 583 594 426 642 643
subst 583 426 584 593 644
subst 581 127 171 267 645
mp 565 579 646
mp 563 267 647
intro 648
gen 649
mp 560 562 650
intro 651
dne 652
mp 221 557 653
intro 654
mp 556 267 655
intro 656
gen 657
mp 256 267 658
intro 659
dne 660
intro 661
intro 662
gen 663
gen 664
gen 665
mp 262 552 666
intro 667
spec 241 1 267
spec 240 51 669
mp 246 670 267
spec 92 1 267
mp 92 671 672
intro 673
gen 674
mp 249 668 675
intro 676
= 5 0
imp 678 89
= 8 112
imp 680 89
all 681
imp 682 89
= 17 1
imp 683 684
imp 121 685
spec 192 5 267
spec 686 1 687
= 357 5
imp 689 89
all 690
imp 691 89
imp 170 121
imp 692 693
spec 227 5 267
spec 694 1 695
mp 224 696 267
mp 170 697 267
mp 108 688 698
spec 227 1 267
spec 226 5 700
mp 238 701 267
mp 679 702 267
mp 182 699 703
mp 104 267 704
intro 705
= 1 5
= 1 17
refl 5
law 709
subst 708 5 0 267 710
subst 104 0 5 711 267
intro 712
= 48 17
imp 714 89
all 715
imp 716 89
spec 233 5 267
subst 389 1 0 267 267
mp 717 718 719
mp 678 713 720
refl 1
law 722
subst 707 1 5 721 723
mp 104 267 724
intro 725
mp 170 706 726
intro 727
dne 728
mp 104 267 729
intro 730
subst 707 1 0 267 723
subst 684 0 1 732 267
intro 733
spec 233 1 267
subst 238 5 0 267 267
mp 232 735 736
mp 169 734 737
mp 104 267 738
intro 739
mp 679 731 740
intro 741
dne 742
intro 743
intro 744
gen 745
gen 746
mp 242 677 747
intro 748
spec 49 1 267
* 0 5
= 1 751
refl 48
law 753
subst 752 48 5 267 754
subst 684 48 0 750 755
mp 678 267 756
intro 757
gen 758
mp 231 267 759
intro 760
dne 761
intro 762
gen 763
mp 234 749 764
intro 765
+ 135 1
= 767 17
imp 768 89
all 769
imp 770 89
= 113 135
imp 772 89
all 773
imp 774 89
= 128 133
imp 776 89
all 777
imp 778 89
= 134 5
imp 780 89
all 781
imp 782 89
= 128 5
imp 784 89
all 785
imp 786 89
imp 783 787
imp 779 788
+ 280 1
= 790 17
imp 791 89
all 792
imp 793 89
= 790 5
imp 795 89
all 796
imp 797 89
imp 108 798
imp 794 799
all 800
spec 125 17 267
spec 801 70 802
spec 789 5 803
= 128 269
imp 805 89
all 806
imp 807 89
imp 213 808
spec 219 17 267
spec 809 1 810
imp 312 213
imp 102 812
spec 188 0 267
spec 813 1 814
spec 102 1 267
mp 102 815 816
refl 0
law 818
subst 169 0 1 267 819
mp 169 267 820
intro 821
mp 312 817 822
mp 213 811 823
mp 775 804 824
= 135 1
imp 826 783
spec 110 70 267
spec 827 5 828
mp 221 829 267
mp 771 825 830
intro 831
* 17 0
mul0 17
law 834
= 135 357
refl 70
law 837
subst 836 1 0 267 838
subst 826 833 0 835 839
= 1 135
subst 841 70 5 267 838
subst 684 70 0 840 842
mp 678 267 843
intro 844
mp 170 832 845
mp 117 267 846
intro 847
gen 848
mp 223 267 849
intro 850
dne 851
intro 852
intro 853
gen 854
gen 855
mp 228 766 856
intro 857
* 17 51
+ 859 1
= 860 69
imp 861 89
all 862
imp 863 89
= 25 859
imp 865 89
all 866
imp 867 89
= 113 328
imp 869 89
all 870
imp 871 89
+ 328 1
= 873 5
imp 874 89
all 875
imp 876 89
imp 877 121
imp 872 878
= 128 17
imp 880 89
all 881
imp 882 89
imp 108 787
imp 883 884
all 885
* 5 51
spec 125 5 267
spec 886 887 888
spec 879 59 889
= 5 887
imp 684 121
spec 110 5 267
spec 892 887 893
= 1 859
spec 53 5 267
refl 887
law 897
subst 895 887 5 896 898
mp 891 894 899
mp 868 890 900
= 25 17
imp 902 89
all 903
imp 904 89
= 113 112
imp 906 89
all 907
imp 908 89
= 873 135
imp 910 89
all 911
imp 912 89
imp 213 913
imp 909 914
= 128 127
imp 916 89
all 917
imp 918 89
= 134 269
imp 920 89
all 921
imp 922 89
imp 108 923
imp 919 924
all 925
= 790 112
imp 927 89
all 928
imp 929 89
+ 281 1
= 931 135
imp 932 89
all 933
imp 934 89
imp 108 935
imp 930 936
all 937
all 938
spec 144 5 267
spec 939 5 940
spec 926 51 941
spec 915 1 942
spec 97 5 267
mp 905 943 944
mp 213 945 267
mp 864 901 946
intro 947
gen 948
gen 949
mp 220 858 950
intro 951
imp 117 89
= 199 198
= 25 112
imp 955 89
all 956
imp 957 89
= 113 127
imp 959 89
all 960
imp 961 89
= 198 567
= 17 112
imp 963 964
imp 962 965
= 567 199
= 112 5
imp 967 968
imp 883 969
all 970
spec 204 5 267
spec 971 17 972
spec 966 1 973
imp 787 89
= 8 127
imp 976 89
all 977
imp 978 89
imp 975 979
spec 184 17 267
spec 980 5 981
mp 953 982 267
mp 958 974 983
* 112 6
= 1 985
refl 198
law 987
subst 986 198 199 267 988
mp 954 984 989
subst 708 5 17 990 710
mp 37 267 991
intro 992
= 567 198
= 112 17
imp 994 995
imp 132 996
* 127 171
= 998 199
= 127 5
imp 999 1000
imp 794 1001
all 1002
spec 204 17 267
spec 1003 5 1004
spec 997 1 1005
mp 117 1006 267
mp 200 1007 267
mp 37 267 1008
intro 1009
mp 953 993 1010
intro 1011
dne 1012
intro 1013
gen 1014
gen 1015
gen 1016
mp 208 952 1017
intro 1018
* 1 6
= 1020 0
= 127 1
= 127 128
+ 127 0
= 1 1024
+ 112 0
add0 112
law 1027
refl 1026
law 1029
subst 1025 1026 112 1028 1030
subst 1023 0 1 732 1031
subst 1022 113 17 267 1032
intro 1033
+ 64 1
= 1035 0
* 5 17
+ 1037 1
= 1038 0
imp 1039 169
spec 196 64 267
spec 1040 1 1041
+ 1037 5
= 1043 1
* 5 146
= 1 1045
mulS 1 5
law 1047
refl 1020
law 1049
subst 1046 1020 1035 1048 1050
subst 1044 1020 0 267 1051
mp 1036 1042 1052
mp 169 1034 1053
intro 1054
+ 985 1020
+ 985 0
= 1056 1057
+ 1 1045
+ 1 0
= 1059 1060
= 1045 0
imp 1061 1062
s 112
* 17 1064
+ 1 1065
= 1066 13
= 1065 5
imp 1067 1068
all 1069
spec 46 1020 267
spec 1070 0 1071
spec 1063 985 1072
* 127 146
+ 1074 1045
= 1075 1
* 113 6
+ 127 5
* 1078 146
= 1079 1
* 17 6
* 112 146
= 1082 1
+ 1074 0
= 1 1084
add0 985
law 1086
refl 1057
law 1088
subst 1085 1057 985 1087 1089
= 1 1074
refl 985
law 1092
subst 1091 985 1081 267 1093
subst 1083 985 1057 1090 1094
* 1 146
= 1079 1096
refl 1077
law 1098
subst 1097 113 17 267 1099
subst 1080 1081 1057 1095 1100
+ 440 112
+ 64 1102
+ 1 1103
= 1 1079
+ 1 112
+ 51 5
* 1106 1107
+ 5 127
+ 51 17
* 1109 1110
= 1111 1
+ 1 64
+ 1113 1102
+ 5 1037
+ 1115 1
+ 5 1038
= 1116 1117
spec 23 1 267
spec 22 64 1119
spec 1118 1102 1120
* 1 1107
* 112 1107
+ 1122 1123
* 5 1110
* 127 1110
+ 1125 1126
= 1127 1
+ 1113 1123
+ 1115 1126
= 1130 1116
= 1126 1
+ 112 440
+ 1 127
= 128 1134
spec 15 112 267
spec 1135 440 1136
+ 328 135
+ 271 133
= 1139 1
+ 112 135
+ 127 133
= 1142 128
refl 1141
law 1144
subst 1143 135 440 611 1145
+ 1 133
= 1139 1147
refl 1138
law 1149
subst 1148 328 112 330 1150
subst 1140 1141 1133 1146 1151
* 127 209
+ 271 358
= 1153 1154
* 280 8
+ 283 588
= 1156 1157
all 1158
spec 74 112 267
spec 1159 51 1160
spec 1155 5 1161
subst 1132 1138 1133 1152 1162
subst 1132 1133 1102 1137 1163
refl 1129
law 1165
subst 1131 1123 1102 1164 1166
+ 1 1126
= 1127 1168
= 1125 1
+ 52 64
+ 887 1037
+ 1 1037
= 1172 1173
spec 53 1 267
refl 1171
law 1176
subst 1174 52 1 1175 1177
* 5 209
+ 887 59
= 1179 1180
spec 74 1 267
spec 73 51 1182
spec 1181 5 1183
subst 1170 1171 1113 1178 1184
refl 1124
law 1186
subst 1169 1122 1113 1185 1187
subst 1128 1129 1114 1167 1188
* 1109 1
+ 59 358
= 1190 1191
spec 80 1 267
spec 79 112 1193
spec 1192 1107 1194
subst 1112 1124 1114 1189 1195
subst 1112 1114 1104 1121 1196
* 1106 6
* 1109 146
= 1199 1190
= 146 1
+ 5 51
= 25 42
spec 15 5 267
spec 1203 51 1204
+ 17 51
= 1 1206
= 1206 1
+ 5 0
s 1209
+ 17 0
s 1211
= 1212 171
add0 5
law 1214
refl 1210
law 1216
subst 1213 1209 5 1215 1217
addS 5 0
law 1219
subst 1208 1210 6 1218 1220
refl 1202
law 1222
subst 1207 1202 6 1221 1223
subst 1201 1202 1107 1205 1224
refl 1198
law 1226
subst 1200 6 1107 1225 1227
spec 1135 1 1136
subst 1097 113 1106 1229 1099
subst 1080 1198 1108 1228 1230
subst 1080 1108 1104 1197 1231
subst 1105 1077 1104 1232 1099
+ 1102 1113
+ 584 127
+ 1235 1115
= 1236 1
+ 64 112
+ 1 1238
+ 440 1239
+ 1037 127
+ 5 1241
+ 584 1242
= 1243 1
+ 440 1238
+ 1 1245
+ 584 1241
+ 5 1247
= 1248 8
+ 584 1038
+ 584 1
+ 1037 1251
= 1250 1252
* 112 280
+ 1254 8
+ 1254 1
+ 5 1256
= 1255 1257
all 1258
spec 34 440 267
spec 1259 64 1260
spec 1253 112 1261
refl 1246
law 1263
subst 1249 1245 1103 1262 1264
+ 584 8
+ 5 1251
= 1266 1267
spec 1259 1 1260
spec 1268 1238 1269
subst 1244 1246 1104 1265 1270
+ 112 1113
+ 440 1272
+ 127 1115
+ 584 1274
= 1275 1251
= 1274 1
+ 112 64
+ 1 1278
+ 127 1037
+ 5 1280
= 1281 8
spec 1135 64 1136
refl 1279
law 1284
subst 1282 1278 1238 1283 1285
+ 127 8
+ 5 128
= 1287 1288
+ 280 8
+ 5 790
= 1290 1291
all 1292
spec 34 112 267
spec 1293 1 1294
spec 1289 64 1295
subst 1277 1279 1239 1286 1296
refl 1273
law 1298
subst 1276 1272 1239 1297 1299
+ 1235 1
+ 584 128
= 1301 1302
+ 1254 5
+ 1304 1
= 1305 1255
all 1306
spec 23 440 267
spec 1307 112 1308
spec 1303 1113 1309
subst 1237 1273 1240 1300 1310
subst 1237 1240 1104 1271 1311
+ 1102 1020
+ 1235 1045
= 1314 1301
= 1045 1
= 1045 59
subst 1317 6 1107 1225 1050
subst 1316 1122 1113 1185 1318
refl 1313
law 1320
subst 1315 1020 1113 1319 1321
= 1075 1059
= 1074 1
= 1074 358
subst 1325 6 1107 1225 1093
subst 1324 1123 1102 1164 1326
refl 1056
law 1328
subst 1323 985 1102 1327 1329
subst 1076 1313 1234 1322 1330
subst 1076 1234 1104 1312 1331
subst 1076 1104 1077 1233 1332
subst 1076 1077 1057 1101 1333
mp 1058 1073 1334
mp 1021 1055 1335
mp 995 267 1336
intro 1337
gen 1338
mp 116 267 1339
intro 1340
dne 1341
intro 1342
intro 1343
gen 1344
gen 1345
gen 1346
mp 205 1019 1347
intro 1348
+ 5 171
= 1350 0
= 171 0
imp 1351 1352
imp 195 1353
all 1354
= 1060 0
= 0 0
imp 1356 1357
ind 195
intro 819
mp 1358 1359 1360
= 9 0
nz 8
law 1363
s 18
= 1365 1
+ 17 6
= 1 1367
addS 5 1
law 1369
refl 1350
law 1371
subst 1368 1350 9 1370 1372
subst 1366 1350 0 267 1373
mp 1362 1364 1374
intro 1375
dne 1376
intro 1377
intro 1378
gen 1379
mp 1355 1361 1380
gen 1381
mp 197 1349 1382
intro 1383
= 147 17
imp 1385 89
all 1386
imp 1387 89
spec 159 5 267
+ 1064 1
= 1390 17
imp 1391 89
all 1392
imp 1393 89
= 1390 5
imp 1395 89
all 1396
imp 1397 89
imp 108 1398
imp 1394 1399
s 127
+ 1401 1
= 1402 17
imp 1403 89
all 1404
imp 1405 89
= 1402 5
imp 1407 89
all 1408
imp 1409 89
imp 108 1410
imp 1406 1411
all 1412
spec 125 6 267
spec 1413 1 1414
spec 1400 5 1415
imp 684 89
imp 1417 1398
imp 121 1418
spec 188 5 267
spec 1419 1 1420
mp 108 1421 267
mp 165 1422 267
mp 164 1416 1423
mp 182 1424 267
mp 1388 1389 1425
intro 1426
dne 1427
intro 1428
intro 1429
gen 1430
gen 1431
mp 193 1384 1432
intro 1433
spec 176 1 267
mp 170 1435 267
= 1402 112
imp 1437 89
all 1438
imp 1439 89
spec 1438 1 267
+ 1401 5
= 1442 1
+ 112 5
= 1 112
+ 127 17
= 1 1446
refl 1444
law 1448
subst 1447 1444 17 267 1449
refl 17
law 1451
subst 1445 17 1444 1450 1452
= 1442 128
subst 708 5 171 267 710
+ 51 1106
+ 112 171
+ 127 6
= 1 1458
= 1458 1
+ 112 209
+ 127 1107
= 1462 1
+ 51 113
+ 51 1078
= 1465 209
refl 1464
law 1467
subst 1466 113 1106 1229 1468
+ 127 209
+ 51 128
= 1470 1471
spec 1293 51 1294
spec 1472 1 1473
subst 1463 1464 1456 1469 1474
= 1458 128
= 6 1
+ 1 51
spec 15 1 267
spec 14 51 1479
= 1 1202
= 1202 1
s 1060
= 1210 171
add0 1
law 1485
refl 1483
law 1487
subst 1484 1060 1 1486 1488
addS 1 0
law 1490
subst 1482 1483 171 1489 1491
refl 1478
law 1493
subst 1481 1478 171 1492 1494
subst 1477 1478 209 1480 1495
refl 1457
law 1497
subst 1476 171 209 1496 1498
subst 1460 1461 1456 1475 1499
subst 1459 1457 1456 1500 1498
+ 51 112
+ 1502 1
+ 51 127
+ 1504 5
= 1505 1
+ 1504 1
= 1507 1471
+ 1107 1
+ 51 8
= 1509 1510
all 1511
spec 23 51 267
spec 1512 112 1513
spec 1508 1 1514
subst 1506 1464 1456 1469 1515
= 1442 13
= 1401 1
+ 112 51
spec 1135 51 1136
+ 127 51
= 1 1521
= 1521 1
s 1026
s 1024
= 1525 171
refl 1524
law 1527
subst 1526 1026 112 1028 1528
addS 112 0
law 1530
subst 1523 1524 1064 1529 1531
refl 1519
law 1533
subst 1522 1519 1064 1532 1534
subst 1518 1519 1502 1520 1535
refl 1390
law 1537
subst 1517 1064 1502 1536 1538
subst 1443 1503 1456 1516 1539
subst 1443 1456 1457 1501 1540
subst 1454 171 5 1455 1541
subst 1443 1444 17 1453 1542
mp 1391 1441 1543
intro 1544
mp 1440 267 1545
intro 1546
gen 1547
mp 174 1436 1548
intro 1549
dne 1550
mp 1394 267 1551
intro 1552
= 112 1
= 112 113
= 1 1026
add0 17
law 1557
refl 1211
law 1559
subst 1556 1211 17 1558 1560
subst 1555 0 1 732 1561
subst 1554 25 5 267 1562
mp 37 267 1563
intro 1564
dne 1565
mp 1394 267 1566
intro 1567
mp 170 1553 1568
intro 1569
dne 1570
mp 1394 267 1571
intro 1572
gen 1573
mp 107 267 1574
intro 1575
dne 1576
intro 1577
intro 1578
gen 1579
gen 1580
mp 189 1434 1581
intro 1582
imp 164 89
= 8 146
imp 1585 89
all 1586
imp 1587 89
imp 1584 1588
all 1589
imp 184 1590
all 1591
imp 102 89
imp 194 89
all 1594
imp 1595 89
imp 1593 1596
all 1597
ind 184
mp 102 267 816
intro 1600
dne 1601
intro 1602
gen 1603
mp 1598 1599 1604
= 25 1064
imp 1606 89
all 1607
imp 1608 89
= 8 1401
imp 1610 89
all 1611
imp 1612 89
spec 153 1 267
spec 152 17 1614
imp 121 89
spec 980 1 267
= 1402 6
imp 1618 89
all 1619
imp 1620 89
imp 787 1621
spec 153 17 267
spec 1622 1 1623
mp 121 1624 267
subst 1410 171 5 1455 1625
mp 1394 267 1626
intro 1627
mp 1616 1617 1628
mp 683 1615 1629
subst 1613 171 5 1455 1630
mp 1609 267 1631
intro 1632
gen 1633
mp 174 1436 1634
intro 1635
dne 1636
mp 1588 267 1637
intro 1638
= 8 1064
imp 1640 89
all 1641
imp 1642 89
spec 102 6 267
subst 1643 0 1 732 1644
mp 1588 267 1645
intro 1646
mp 170 1639 1647
intro 1648
dne 1649
intro 1650
gen 1651
intro 1652
gen 1653
mp 1592 1605 1654
mp 185 1583 1655
intro 1656
imp 1352 89
= 6 171
imp 1659 89
all 1660
imp 1661 89
imp 1658 1662
imp 176 1663
all 1664
imp 1357 89
= 0 171
imp 1667 89
all 1668
imp 1669 89
imp 1666 1670
ind 176
mp 1357 267 819
intro 1673
dne 1674
intro 1675
mp 1671 1672 1676
= 171 171
spec 1660 1 267
refl 171
law 1680
mp 1678 1679 1681
intro 1682
intro 1683
intro 1684
gen 1685
mp 1665 1677 1686
mp 177 1657 1687
intro 1688
mp 164 1416 267
spec 110 1 267
spec 109 5 1691
subst 708 5 1 267 710
mp 707 1692 1693
mp 182 1690 1694
mp 1388 1389 1695
intro 1696
intro 1697
gen 1698
gen 1699
mp 168 1689 1700
intro 1701
nz 1
law 1703
= 1350 1209
+ 1 6
= 1706 1060
= 6 0
imp 1707 1708
+ 1 146
= 1710 13
= 146 5
imp 1711 1712
all 1713
spec 46 171 267
spec 1714 0 1715
spec 1709 5 1716
= 1367 1
+ 146 5
= 1719 1
= 1 1211
refl 1209
law 1722
subst 1721 1209 5 1215 1723
subst 1720 5 1209 1724 267
+ 51 13
= 1 1719
+ 1110 5
= 1728 1
+ 51 18
= 1730 209
spec 1203 1 1204
refl 1510
law 1733
subst 1731 8 13 1732 1734
+ 1110 1
+ 51 25
= 1736 1737
spec 1512 5 1513
spec 1738 1 1739
subst 1729 1510 1726 1735 1740
= 1719 13
refl 7
law 1743
subst 1742 6 1107 1225 1744
subst 1720 1509 1726 1741 1745
subst 1727 7 1726 1746 1744
+ 5 209
+ 17 1107
= 1749 1
+ 17 209
= 1751 1737
+ 112 8
+ 5 113
= 1753 1754
all 1755
spec 34 5 267
spec 1756 51 1757
spec 1752 1 1758
subst 1750 1510 1726 1735 1759
= 1367 25
subst 1761 171 209 1496 1372
subst 1718 1748 1726 1760 1762
subst 1718 1726 7 1747 1763
subst 1718 7 1209 1725 1764
mp 1705 1717 1765
mp 1352 1704 1766
mp 89 267 1767
intro 1768
gen 1769
mp 157 267 1770
intro 1771
dne 1772
intro 1773
gen 1774
mp 160 1702 1775
intro 1776
= 1390 146
imp 1778 89
all 1779
imp 1780 89
spec 1779 1 267
+ 1064 5
= 1783 171
= 1 1444
refl 25
law 1786
subst 1785 25 5 267 1787
subst 708 5 25 1788 710
= 1783 1
+ 51 42
s 25
s 1444
= 1 1793
= 1793 1
+ 42 51
+ 5 112
+ 1797 51
= 1798 1
+ 1 1110
= 1748 1510
spec 34 1 267
spec 33 51 1802
spec 1801 17 1803
+ 1 1206
+ 5 1519
= 1806 8
= 113 1106
spec 15 17 267
spec 1808 51 1809
refl 1805
law 1811
subst 1807 1206 1110 1810 1812
+ 1797 1
= 1814 1754
spec 22 17 1119
spec 1815 51 1816
subst 1799 1805 1800 1813 1817
subst 1799 1800 1791 1804 1818
s 42
= 1 1798
+ 42 0
s 1822
+ 1797 0
s 1824
= 1825 171
add0 42
law 1827
refl 1823
law 1829
subst 1826 1822 42 1828 1830
addS 42 0
law 1832
subst 1799 1823 1820 1831 1833
refl 1796
law 1835
subst 1821 1796 1820 1834 1836
= 1793 171
spec 1808 1 1809
refl 1792
law 1840
subst 1838 25 42 1839 1841
subst 1795 1820 1796 1837 1842
subst 1795 1796 1791 1819 1843
subst 1794 1792 1791 1844 1841
+ 1502 5
= 1846 1
+ 51 1444
= 1848 209
refl 1737
law 1850
subst 1849 25 42 1839 1851
= 1503 1464
spec 1512 17 1513
spec 1853 1 1854
subst 1847 1737 1791 1852 1855
= 1783 13
= 1064 1
= 1 1519
= 1519 1
= 1524 171
refl 1212
law 1862
subst 1861 1211 17 1558 1863
addS 17 0
law 1865
subst 1860 1212 146 1864 1866
refl 1206
law 1868
subst 1859 1206 146 1867 1869
subst 1858 1206 1110 1810 1870
refl 147
law 1872
subst 1857 146 1110 1871 1873
subst 1790 1736 1791 1856 1874
subst 1790 1791 1792 1845 1875
subst 1784 25 5 1789 1876
mp 148 1782 1877
intro 1878
mp 1781 267 1879
intro 1880
gen 1881
mp 107 267 1882
intro 1883
dne 1884
intro 1885
gen 1886
gen 1887
mp 154 1777 1888
intro 1889
+ 571 1
= 1891 133
imp 1892 89
all 1893
imp 1894 89
* 292 127
+ 1896 1
= 1897 571
imp 1898 89
all 1899
imp 1900 89
+ 440 358
+ 571 1902
= 1903 133
spec 1899 1902 267
+ 584 64
+ 1896 1906
= 1907 453
+ 280 5
= 1 280
+ 292 17
= 1 1911
refl 1909
law 1913
subst 1912 1909 127 267 1914
refl 127
law 1916
subst 1910 127 1909 1915 1917
* 1911 5
+ 584 1919
+ 1896 1920
* 1911 1
= 1921 1922
= 1 1078
refl 113
law 1925
subst 1924 113 17 267 1926
subst 1445 17 113 1927 1452
= 1921 1
+ 440 1254
+ 589 1930
+ 64 1931
* 1909 113
* 1911 1078
= 1 1934
= 1934 1
+ 5 280
* 1937 1106
+ 17 292
* 1939 1109
= 1940 1
+ 64 440
+ 589 1254
+ 1942 1943
+ 1037 584
* 5 292
* 127 292
+ 1946 1947
+ 1945 1948
= 1949 1
+ 440 1943
+ 64 1951
+ 584 1948
+ 1037 1953
= 1954 1038
+ 1946 1
+ 584 1956
+ 1946 1251
= 1957 1958
spec 1259 589 1260
spec 1959 1254 1960
refl 1952
law 1962
subst 1955 1951 1931 1961 1963
+ 1945 1
= 1965 1252
+ 434 5
+ 1967 1
+ 434 8
= 1968 1969
all 1970
spec 23 64 267
spec 1971 440 1972
spec 1966 1943 1973
subst 1950 1952 1932 1964 1974
* 5 1106
* 280 1106
+ 1976 1977
* 17 1109
* 292 1109
+ 1979 1980
= 1981 1
+ 1942 1977
+ 1945 1980
= 1984 1965
= 1980 1
+ 588 571
+ 295 1896
= 1988 1
+ 589 571
+ 1946 1896
= 1991 1956
* 292 1
* 1 292
= 1993 1994
spec 66 280 267
spec 1995 112 1996
refl 1990
law 1998
subst 1992 571 1254 1997 1999
+ 1 1896
= 1988 2001
spec 1995 1 1996
refl 1987
law 2004
subst 2002 588 589 2003 2005
subst 1989 1990 1943 2000 2006
* 292 8
+ 295 1993
= 2008 2009
* 342 8
* 342 5
* 342 1
+ 2012 2013
= 2011 2014
all 2015
spec 74 280 267
spec 2016 1 2017
spec 2010 112 2018
subst 1986 1987 1943 2007 2019
refl 1983
law 2021
subst 1985 1977 1943 2020 2022
+ 1 1980
= 1981 2024
= 1979 1
+ 59 440
+ 69 584
+ 1 584
= 2028 2029
= 70 438
spec 66 5 267
spec 2031 1 2032
refl 2027
law 2034
subst 2030 59 64 2033 2035
* 112 8
+ 135 357
= 2037 2038
all 2039
spec 74 5 267
spec 2040 1 2041
spec 72 112 2042
subst 2026 2027 1942 2036 2043
refl 1978
law 2045
subst 2025 1976 1942 2044 2046
subst 1982 1983 1944 2023 2047
* 1939 1
+ 70 1993
= 2049 2050
* 1444 1
+ 357 59
= 2052 2053
all 2054
spec 80 5 267
spec 2055 280 2056
spec 2051 1106 2057
subst 1941 1978 1944 2048 2058
subst 1941 1944 1932 1975 2059
* 1937 113
* 1939 1078
= 2062 2049
refl 2061
law 2064
subst 2063 113 1106 1229 2065
* 1 1078
= 1934 2067
+ 292 1
+ 1 292
= 2069 2070
spec 15 280 267
spec 2071 5 2072
refl 1933
law 2074
subst 2068 1909 1937 2073 2075
subst 1936 2061 1938 2066 2076
subst 1936 1938 1932 2060 2077
subst 1935 1933 1932 2078 2075
+ 589 440
+ 64 2080
+ 1254 2081
+ 1946 584
+ 1037 2083
+ 1947 2084
= 2085 1
+ 1254 2080
+ 64 2087
+ 1947 2083
+ 1037 2089
= 2090 1038
= 2089 1
+ 1254 440
+ 589 2093
+ 1947 584
+ 1946 2095
= 2096 1956
+ 1947 1
+ 1 1947
= 2098 2099
spec 15 1254 267
spec 2100 440 2101
refl 2094
law 2103
subst 2097 2093 1930 2102 2104
+ 1947 1956
+ 1946 2098
= 2106 2107
* 280 342
+ 2109 8
+ 2109 1
+ 5 2111
= 2110 2112
all 2113
spec 34 1254 267
spec 2114 589 2115
spec 2108 440 2116
subst 2092 2094 1931 2105 2117
refl 2088
law 2119
subst 2091 2087 1931 2118 2120
+ 1947 1038
+ 1037 2098
= 2122 2123
spec 2114 64 2115
spec 2124 2080 2125
subst 2086 2088 1932 2121 2126
* 1909 1
+ 440 2128
+ 1254 2129
+ 1947 1920
= 2131 2098
= 1920 1
+ 64 589
+ 440 2134
+ 1037 1946
+ 584 2136
= 2137 1
+ 440 589
+ 64 2139
+ 584 1946
+ 1037 2141
= 2142 1038
= 1251 2029
spec 15 440 267
spec 2144 589 2145
refl 2140
law 2147
subst 2143 2139 2080 2146 2148
spec 1253 589 1261
subst 2138 2140 2081 2149 2150
= 1920 1251
= 1919 1
* 1937 1
* 1939 5
= 2155 1
+ 59 588
+ 69 295
= 2158 1
+ 64 588
+ 1037 295
= 2161 1038
refl 2160
law 2163
subst 2162 588 589 2003 2164
+ 1 295
= 2158 2166
refl 2157
law 2168
subst 2167 59 64 2033 2169
subst 2159 2160 2134 2165 2170
spec 2051 1 2057
subst 2156 2157 2134 2171 2172
= 1919 64
refl 2128
law 2175
subst 2174 1909 1937 2073 2176
subst 2153 2154 2134 2173 2177
refl 2129
law 2179
subst 2152 2128 2134 2178 2180
subst 2133 2135 2081 2151 2181
refl 2130
law 2183
subst 2132 2129 2081 2182 2184
+ 1 1920
= 1921 2186
+ 571 2129
refl 2188
law 2189
subst 2187 571 1254 1997 2190
subst 1929 2130 2082 2185 2191
subst 1929 2082 1932 2127 2192
subst 1929 1932 1933 2079 2193
subst 1923 113 17 1928 2194
subst 1908 1909 127 1918 2195
mp 1904 1905 2196
intro 2197
mp 1901 267 2198
intro 2199
gen 2200
mp 116 267 2201
intro 2202
dne 2203
mp 1895 267 2204
intro 2205
gen 2206
mp 131 267 2207
intro 2208
dne 2209
intro 2210
intro 2211
gen 2212
gen 2213
gen 2214
gen 2215
mp 145 1890 2216
intro 2217
= 1287 17
spec 928 8 267
+ 280 18
= 2221 1
= 2221 13
+ 280 17
= 1 2224
refl 1078
law 2226
subst 2225 1078 112 267 2227
subst 317 112 1078 2228 319
+ 1 1109
+ 1078 1
+ 2224 5
= 1 2232
= 2232 1
+ 1109 1
+ 17 280
+ 2236 5
= 2237 1
+ 5 1134
spec 1756 1 1757
spec 32 127 2240
+ 17 1909
= 2242 25
+ 1 280
= 790 2244
spec 15 127 267
spec 2245 1 2246
refl 1288
law 2248
subst 2243 128 1134 2247 2249
+ 2236 1
+ 17 790
= 2251 2252
+ 1444 1
= 2254 1753
all 2255
spec 23 5 267
spec 2256 127 2257
spec 2253 1 2258
subst 2238 1288 2239 2250 2259
subst 2238 2239 2230 2241 2260
= 2232 13
spec 2245 5 2246
refl 2231
law 2264
subst 2262 1078 1109 2263 2265
subst 2234 2235 2230 2261 2266
subst 2233 2231 2230 2267 2265
+ 127 13
+ 5 17
+ 280 2270
= 2271 1
+ 1 1078
+ 5 2224
= 2274 8
refl 2273
law 2276
subst 2275 1078 1109 2263 2277
+ 292 8
+ 5 2069
= 2279 2280
all 2281
spec 34 127 267
spec 2282 1 2283
spec 1292 5 2284
subst 2272 2273 2230 2278 2285
= 2221 790
refl 1287
law 2288
subst 2287 8 13 1732 2289
subst 2222 2269 2230 2286 2290
subst 2222 2230 2231 2268 2291
subst 2223 1078 112 2229 2292
subst 2222 113 17 1928 2293
mp 2219 2220 2294
intro 2295
mp 930 267 2296
intro 2297
gen 2298
mp 116 267 2299
intro 2300
dne 2301
mp 883 267 2302
intro 2303
gen 2304
mp 116 267 2305
intro 2306
dne 2307
intro 2308
intro 2309
gen 2310
gen 2311
gen 2312
mp 126 2218 2313
intro 2314
= 1209 1
spec 106 0 267
= 1211 1
subst 2318 5 1 267 1215
mp 2316 2317 2319
intro 2320
intro 2321
gen 2322
gen 2323
mp 111 2315 2324
intro 2325
spec 100 1 267
spec 3 1 267
mp 3 2327 2328
intro 2329
gen 2330
mp 103 2326 2331
intro 2332
= 1060 1
spec 95 0 267
mp 2334 2335 1486
intro 2336
gen 2337
mp 98 2333 2338
intro 2339
spec 90 1 267
spec 56 1 267
mp 56 2341 2342
intro 2343
gen 2344
mp 93 2340 2345
intro 2346
* 69 171
* 17 199
= 2348 2349
imp 84 2350
all 2351
* 59 0
* 1 0
* 5 2354
= 2353 2355
ind 84
* 69 0
= 2358 1
* 5 0
= 833 70
= 1 2360
mul0 1
law 2363
refl 2354
law 2365
subst 2362 2354 0 2364 2366
refl 2360
law 2368
subst 2361 0 2354 2367 2369
= 1 833
mul0 5
law 2372
subst 2371 2360 0 2373 2369
subst 311 2360 2355 2370 2374
mul0 59
law 2376
subst 2359 0 2355 2375 2377
mp 2356 2357 2378
* 252 6
= 2380 1
+ 82 69
* 252 5
+ 2383 252
= 2384 1
+ 83 69
* 112 69
+ 2387 252
= 2388 1
+ 59 5
* 17 2390
+ 69 17
* 112 2392
= 2393 357
= 1 1081
mulS 5 1
law 2396
refl 199
law 2398
subst 2395 199 2390 2397 2399
refl 2391
law 2401
subst 2394 2390 199 2400 2402
= 1 2393
+ 69 1
* 112 2405
+ 2387 357
= 2406 2407
* 127 8
+ 269 358
= 2409 2410
all 2411
spec 74 17 267
spec 2412 59 2413
spec 2408 5 2414
subst 2404 2391 2386 2415 2402
subst 2389 2391 2349 2403 2416
+ 1 252
= 2384 2418
refl 2382
law 2420
subst 2419 82 83 267 2421
subst 2385 2386 2349 2417 2422
mulS 69 1
law 2424
subst 2381 2382 2349 2423 2425
intro 2426
gen 2427
mp 2352 2379 2428
gen 2429
gen 2430
mp 87 2347 2431
intro 2432
+ 112 17
* 2434 5
= 2435 1
* 1 18
* 5 2434
= 2438 1
+ 438 64
+ 440 1037
= 2441 1
+ 70 64
+ 135 1037
= 2444 767
spec 66 1 267
spec 65 5 2446
refl 2443
law 2448
subst 2445 64 59 2447 2449
= 2441 1173
spec 65 17 2446
refl 2440
law 2453
subst 2451 438 70 2452 2454
subst 2442 2443 77 2450 2455
* 5 113
+ 440 59
= 2457 2458
spec 73 17 1182
spec 2459 5 2460
subst 2439 2440 77 2456 2461
* 2434 1
* 1 2434
= 2463 2464
spec 66 18 267
spec 2465 1 2466
subst 2436 2437 77 2462 2467
gen 2468
gen 2469
gen 2470
mp 81 2433 2471
intro 2472
* 17 1350
+ 69 198
= 2474 2475
imp 72 2476
all 2477
* 5 1060
+ 59 2360
= 2479 2480
ind 72
* 17 1209
= 2483 1
= 69 1
+ 59 0
+ 69 0
= 2487 2405
refl 2486
law 2489
subst 2488 0 2360 2374 2490
= 1 2487
add0 59
law 2493
subst 2492 2486 59 2494 2490
subst 2485 2486 2480 2491 2495
= 2483 70
refl 2479
law 2498
subst 2497 1060 1 1486 2499
subst 2484 59 2480 2496 2500
mp 2481 2482 2501
* 112 1367
= 2503 1
* 17 9
* 112 1365
= 2506 1
+ 68 17
* 112 18
+ 2509 112
= 2510 1
+ 71 17
+ 252 135
+ 2513 112
= 2514 1
+ 70 17
+ 69 2516
+ 135 112
+ 252 2518
+ 252 1
= 2519 2520
mulS 17 1
law 2522
subst 986 198 2516 2523 988
refl 2517
law 2525
subst 2521 2516 198 2524 2526
+ 2513 1
+ 252 767
= 2528 2529
+ 419 5
+ 2531 1
+ 419 8
= 2532 2533
all 2534
spec 23 69 267
spec 2535 70 2536
spec 2530 17 2537
subst 2515 2517 2475 2527 2538
= 2510 1106
refl 2508
law 2541
subst 2540 68 71 267 2542
subst 2511 2512 2475 2539 2543
mulS 17 8
law 2545
subst 2507 2508 2475 2544 2546
= 2503 357
refl 2474
law 2549
subst 2548 1350 9 1370 2550
subst 2504 2505 2475 2547 2551
intro 2552
gen 2553
mp 2478 2502 2554
gen 2555
gen 2556
mp 75 2473 2557
intro 2558
* 171 5
= 199 2560
imp 65 2561
all 2562
= 2354 48
ind 65
= 2360 1
subst 752 48 0 750 754
subst 2566 0 48 2567 2364
mp 2564 2565 2568
= 1081 1
= 2392 1
+ 64 5
* 6 17
= 1 2573
spec 62 1 267
spec 61 5 2575
refl 2560
law 2577
subst 2574 2560 2572 2576 2578
= 2392 42
refl 2390
law 2581
subst 2580 59 64 267 2582
subst 2571 2572 2560 2579 2583
subst 2570 2390 2560 2584 2397
intro 2585
gen 2586
mp 2563 2569 2587
gen 2588
mp 67 2559 2589
intro 2590
* 6 171
+ 199 171
= 2592 2593
imp 61 2594
all 2595
* 171 0
+ 2354 0
= 2597 2598
ind 61
* 6 0
= 2601 1
+ 2360 0
= 1 2603
add0 2354
law 2605
refl 2598
law 2607
subst 2604 2598 2354 2606 2608
subst 311 2354 2598 2609 2367
mul0 171
law 2611
subst 2602 0 2598 2610 2612
mp 2599 2600 2613
* 146 6
= 2615 1
+ 58 6
* 146 5
+ 2618 146
= 2619 1
+ 60 6
+ 69 5
+ 2622 146
= 2623 1
+ 60 5
s 2625
+ 2622 17
s 2627
= 2628 1
+ 2390 1
s 2630
+ 2392 5
s 2632
= 2633 1
+ 2390 171
+ 2392 6
= 2636 1706
refl 2635
law 2638
subst 2637 2390 199 2400 2639
= 1 2636
addS 2390 1
law 2642
subst 2641 2635 2631 2643 2639
subst 2634 2635 2593 2640 2644
= 2628 171
+ 2622 1
+ 2405 5
= 2647 2648
+ 252 5
+ 2650 1
+ 2520 5
= 2651 2652
all 2653
spec 29 59 267
spec 2654 1 2655
spec 2649 5 2656
refl 2626
law 2658
subst 2646 2625 2630 2657 2659
subst 2629 2631 2593 2645 2660
addS 60 5
law 2662
subst 2624 2626 2593 2661 2663
= 2619 1710
refl 2617
law 2666
subst 2665 58 60 267 2667
subst 2620 2621 2593 2664 2668
mulS 6 1
law 2670
subst 2616 2617 2593 2669 2671
intro 2672
gen 2673
mp 2596 2614 2674
gen 2675
mp 63 2591 2676
intro 2677
* 51 171
= 2679 171
imp 56 2680
all 2681
* 51 0
= 2683 0
ind 56
mul0 51
law 2686
mp 2684 2685 2687
* 51 6
= 2689 1
+ 55 51
* 51 5
+ 2692 51
= 2693 1
+ 55 0
s 2695
+ 2692 0
s 2697
= 2698 1
s 55
s 2692
= 2701 171
refl 2700
law 2703
subst 2702 55 1 267 2704
= 2698 171
add0 55
law 2707
refl 2696
law 2709
subst 2706 2695 55 2708 2710
subst 2699 2700 171 2705 2711
addS 55 0
law 2713
subst 2694 2696 171 2712 2714
mulS 51 1
law 2716
subst 2690 2691 171 2715 2717
intro 2718
gen 2719
mp 2682 2688 2720
mp 57 2678 2721
intro 2722
= 887 1
+ 2354 1
+ 2360 5
= 2726 1
= 2726 13
refl 2725
law 2729
subst 2728 2354 0 2364 2730
subst 2727 2 1 2328 2731
mulS 1 0
law 2733
subst 2724 2725 1 2732 2734
gen 2735
mp 54 2723 2736
intro 2737
* 0 171
= 2739 0
imp 49 2740
all 2741
* 0 0
= 2743 0
ind 49
mul0 0
law 2746
mp 2744 2745 2747
* 0 6
= 2749 1
+ 48 0
+ 751 0
= 2752 1
add0 48
law 2754
subst 2753 48 0 267 2755
mulS 0 1
law 2757
subst 2750 2751 0 2756 2758
intro 2759
gen 2760
mp 2742 2748 2761
mp 50 2738 2762
intro 2763
= 113 25
imp 2765 995
= 128 8
imp 2767 1000
all 2768
spec 40 17 267
spec 2769 5 2770
spec 2766 1 2771
= 1444 1
= 1797 1
spec 14 5 1479
subst 2774 13 8 2775 267
subst 2773 42 8 2776 1839
mp 36 2772 2777
intro 2778
gen 2779
gen 2780
gen 2781
mp 47 2764 2782
intro 2783
+ 17 171
= 2785 1350
imp 2786 37
imp 38 2787
all 2788
= 1209 1060
imp 2790 104
ind 38
subst 2318 1060 1 1486 267
subst 684 1209 1 2793 1724
intro 2794
mp 2791 2792 2795
= 1792 9
inj 25 8
law 2798
+ 112 6
= 2800 1
subst 2801 1350 9 1370 267
= 1 2800
addS 17 1
law 2804
refl 2785
law 2806
subst 2803 2785 1792 2805 2807
subst 1795 2785 9 2802 2808
mp 2797 2799 2809
mp 36 267 2810
intro 2811
intro 2812
gen 2813
mp 2789 2796 2814
gen 2815
gen 2816
mp 41 2784 2817
intro 2818
+ 112 18
= 2820 1
+ 2434 5
= 2822 1
+ 2270 1
+ 17 112
+ 2825 1
+ 17 113
= 2826 2827
spec 2256 17 2257
spec 2828 1 2829
= 2822 13
spec 1808 5 1809
refl 19
law 2833
subst 2831 18 2270 2832 2834
subst 2823 2824 31 2830 2835
= 1 2822
+ 2434 1
+ 112 25
= 2838 2839
= 2231 1287
all 2841
spec 23 17 267
spec 2842 5 2843
spec 2840 1 2844
subst 2837 19 20 2845 2834
subst 2821 19 31 2836 2846
gen 2847
gen 2848
gen 2849
mp 35 2819 2850
intro 2851
+ 17 13
+ 1444 17
= 1 2854
spec 2842 1 2843
spec 2255 5 2856
refl 26
law 2858
subst 2855 26 2853 2857 2859
= 2820 113
refl 20
law 2862
subst 2861 8 13 1732 2863
subst 2821 2853 26 2860 2864
subst 2823 20 26 2865 2845
gen 2866
gen 2867
gen 2868
mp 30 2852 2869
intro 2870
+ 18 171
+ 17 1350
= 2872 2873
imp 21 2874
all 2875
+ 8 0
+ 5 1060
= 2877 2878
ind 21
+ 18 0
= 2881 1
= 18 25
= 1 1209
refl 1060
law 2885
subst 2884 1060 1 1486 2886
refl 8
law 2888
subst 2883 1 1060 2887 2889
add0 8
law 2891
subst 2882 8 2878 2890 2892
mp 2879 2880 2893
+ 2434 6
= 2895 1
s 19
s 2822
= 2898 1
s 20
s 2820
= 2901 1
+ 17 9
+ 112 1365
= 2904 113
refl 2903
law 2906
subst 2905 9 1350 1373 2907
= 1 2904
addS 17 8
law 2910
subst 2909 2903 2900 2911 2907
subst 2902 2903 2873 2908 2912
= 2898 171
refl 2897
law 2915
subst 2914 19 20 267 2916
subst 2899 2900 2873 2913 2917
addS 18 1
law 2919
subst 2896 2897 2873 2918 2920
intro 2921
gen 2922
mp 2876 2894 2923
gen 2924
gen 2925
mp 24 2871 2926
intro 2927
+ 171 5
= 1350 2929
imp 14 2930
all 2931
= 1060 2
ind 14
+ 0 5
= 1 2935
refl 2
law 2937
subst 2936 2 1 2328 2938
subst 2316 1 2 2939 1486
mp 2933 2934 2940
s 13
+ 6 17
= 1 2943
spec 11 1 267
spec 10 5 2945
refl 2929
law 2947
subst 2944 2929 2942 2946 2948
= 1365 171
refl 9
law 2951
subst 2950 8 13 267 2952
subst 1366 2942 2929 2949 2953
subst 1718 9 2929 2954 1370
intro 2955
gen 2956
mp 2932 2941 2957
gen 2958
mp 16 2928 2959
intro 2960
+ 6 171
s 1350
= 2962 2963
imp 10 2964
all 2965
+ 171 0
= 2967 1483
ind 10
+ 6 0
= 2970 1
subst 1659 1 1060 2887 1681
add0 171
law 2973
subst 2971 171 1483 2972 2974
mp 2968 2969 2975
+ 146 6
= 2977 1
s 7
s 1719
= 2980 1
s 9
s 1365
= 2983 171
refl 2982
law 2985
subst 2984 9 1350 1373 2986
= 2980 171
refl 2979
law 2989
subst 2988 7 9 267 2990
subst 2981 2982 2963 2987 2991
addS 6 1
law 2993
subst 2978 2979 2963 2992 2994
intro 2995
gen 2996
mp 2966 2976 2997
gen 2998
mp 12 2961 2999
intro 3000
+ 0 171
= 3002 171
imp 3 3003
all 3004
+ 0 0
= 3006 0
ind 3
add0 0
law 3009
mp 3007 3008 3010
+ 0 6
= 3012 1
s 2
s 2935
= 3015 171
refl 3014
law 3017
subst 3016 2 1 267 3018
addS 0 1
law 3020
subst 3013 3014 171 3019 3021
intro 3022
gen 3023
mp 3005 3011 3024
mp 4 3001 3025"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) :=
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
