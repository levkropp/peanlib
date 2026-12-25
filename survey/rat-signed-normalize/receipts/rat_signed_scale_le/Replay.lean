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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
v n1
* 10 11
v n4
= 12 13
* 10 2
= 15 4
+ 10 2
= 17 11
imp 18 6
all 19
imp 20 6
v n5
+ 22 2
= 23 13
imp 24 6
all 25
imp 26 6
imp 21 27
imp 27 21
imp 29 6
imp 28 30
imp 31 6
imp 16 32
imp 14 33
imp 9 34
all 35
all 36
all 37
all 38
all 39"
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
= 8 5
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
+ 113 17
+ 119 1
+ 98 5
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
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 1 0
imp 160 80
s 1
= 5 162
imp 163 80
all 164
imp 165 80
imp 161 166
all 167
imp 94 80
= 8 17
imp 170 80
all 171
imp 172 80
imp 169 173
all 174
all 175
imp 90 80
= 146 5
imp 178 80
all 179
imp 180 80
imp 177 181
imp 94 182
all 183
all 184
= 7 17
imp 186 80
all 187
imp 188 80
imp 169 189
all 190
all 191
imp 181 80
imp 193 173
all 194
all 195
s 113
+ 197 1
= 198 98
imp 199 80
all 200
imp 201 80
+ 51 1
= 203 17
imp 204 80
all 205
imp 206 80
s 132
+ 208 1
= 209 134
imp 210 80
all 211
imp 212 80
imp 94 213
imp 207 214
imp 202 215
all 216
all 217
all 218
all 219
v n5
+ 221 1
= 222 113
imp 223 80
all 224
imp 225 80
imp 226 94
imp 94 226
hyp
v n6
+ 230 1
= 231 5
imp 232 80
all 233
imp 234 80
* 1 17
* 5 98
= 237 1
= 1 134
* 98 1
* 1 98
= 240 241
spec 63 17 229
spec 242 1 243
refl 67
law 245
subst 239 67 236 244 246
subst 238 67 98 229 247
* 17 113
= 8 249
imp 250 80
all 251
imp 252 80
* 5 17
* 17 98
= 255 1
* 98 17
= 1 257
spec 242 5 243
refl 66
law 260
subst 258 66 254 259 261
subst 256 66 113 229 262
= 99 98
imp 264 80
all 265
imp 266 80
= 114 5
imp 268 80
all 269
imp 270 80
* 98 113
+ 272 1
= 273 66
imp 274 80
all 275
imp 276 80
imp 271 277
imp 103 278
= 222 98
imp 280 80
all 281
imp 282 80
* 221 17
+ 284 1
= 285 134
imp 286 80
all 287
imp 288 80
imp 94 289
imp 283 290
all 291
all 292
spec 143 5 229
spec 293 1 294
spec 141 17 295
spec 279 17 296
mp 94 297 229
spec 83 17 229
mp 267 298 299
subst 253 254 113 263 300
subst 235 236 98 248 301
intro 302
mp 228 229 303
imp 189 80
spec 195 1 229
spec 194 5 306
= 198 113
imp 308 80
all 309
imp 310 80
spec 158 98 229
= 198 221
imp 313 80
all 314
imp 315 80
s 221
+ 317 1
= 318 230
imp 319 80
all 320
imp 321 80
= 318 5
imp 323 80
all 324
imp 325 80
imp 235 326
imp 322 327
s 230
+ 329 1
= 330 17
imp 331 80
all 332
imp 333 80
= 330 5
imp 335 80
all 336
imp 337 80
imp 94 338
imp 334 339
all 340
s 98
spec 111 342 229
spec 341 113 343
spec 328 98 344
= 7 272
imp 346 80
all 347
imp 348 80
= 203 98
imp 350 80
all 351
imp 352 80
= 146 98
imp 354 80
all 355
imp 356 80
= 203 113
imp 358 80
all 359
imp 360 80
s 249
+ 362 1
= 363 134
imp 364 80
all 365
imp 366 80
imp 271 367
imp 361 368
imp 357 369
+ 342 1
= 371 113
imp 372 80
all 373
imp 374 80
s 257
+ 376 1
* 113 5
= 377 378
imp 379 80
all 380
imp 381 80
imp 94 382
imp 207 383
imp 375 384
all 385
spec 219 1 229
spec 218 5 387
spec 386 17 388
spec 370 17 389
mp 189 390 229
mp 353 391 229
mp 267 392 299
subst 349 236 98 248 393
subst 326 254 113 263 394
mp 316 345 395
mp 226 396 229
mp 311 312 397
intro 398
mp 305 307 399
intro 400
mp 227 304 401
intro 402
intro 403
intro 404
intro 405
gen 406
gen 407
gen 408
gen 409
gen 410
intro 411
* 197 17
+ 413 1
= 414 134
imp 415 80
all 416
imp 417 80
= 209 413
imp 419 80
all 420
imp 421 80
* 221 98
s 423
+ 424 1
* 317 98
= 425 426
imp 427 80
all 428
imp 429 80
+ 426 1
= 431 5
imp 432 80
all 433
imp 434 80
= 425 5
imp 436 80
all 437
imp 438 80
imp 435 439
imp 430 440
* 230 113
s 442
+ 443 1
= 444 17
imp 445 80
all 446
imp 447 80
= 444 5
imp 449 80
all 450
imp 451 80
imp 94 452
imp 448 453
all 454
* 342 5
s 134
spec 111 457 229
spec 455 456 458
spec 441 67 459
+ 132 51
+ 461 1
= 462 413
imp 463 80
all 464
imp 465 80
= 209 461
imp 467 80
all 468
imp 469 80
+ 423 51
= 425 471
imp 472 80
all 473
imp 474 80
+ 471 1
= 476 5
imp 477 80
all 478
imp 479 80
imp 480 439
imp 475 481
+ 134 51
spec 455 483 458
spec 482 456 484
= 457 483
= 208 1
imp 487 439
spec 96 457 229
spec 488 483 489
+ 51 237
= 1 461
= 461 1
+ 237 51
+ 249 1
+ 1 249
= 495 496
spec 15 237 229
spec 497 51 498
+ 1 51
= 461 500
* 113 1
* 1 113
= 502 503
spec 63 98 229
spec 504 5 505
refl 483
law 507
subst 501 134 237 506 508
subst 493 494 491 499 509
subst 492 483 491 510 508
s 237
+ 249 51
= 1 513
= 513 1
+ 237 0
s 516
+ 249 0
s 518
= 519 162
add0 237
law 521
refl 517
law 523
subst 520 516 237 522 524
addS 237 0
law 526
subst 515 517 512 525 527
refl 494
law 529
subst 514 494 512 528 530
= 208 162
refl 457
law 533
subst 532 134 237 506 534
subst 487 512 494 531 535
subst 487 494 491 499 536
subst 487 491 483 511 537
mp 486 490 538
mp 470 485 539
+ 132 17
+ 541 1
= 542 413
imp 543 80
all 544
imp 545 80
= 462 541
imp 547 80
all 548
imp 549 80
+ 423 98
= 476 551
imp 552 80
all 553
imp 554 80
+ 551 1
= 556 5
imp 557 80
all 558
imp 559 80
imp 560 480
imp 555 561
+ 442 51
+ 563 1
= 564 17
imp 565 80
all 566
imp 567 80
= 564 5
imp 569 80
all 570
imp 571 80
imp 94 572
imp 568 573
all 574
+ 134 5
spec 111 483 229
spec 575 576 577
spec 562 456 578
= 133 132
imp 580 80
all 581
imp 582 80
+ 423 1
= 584 423
imp 585 80
all 586
imp 587 80
= 203 5
imp 589 80
all 590
imp 591 80
+ 423 5
= 476 593
imp 594 80
all 595
imp 596 80
imp 592 597
imp 588 598
+ 442 1
= 600 442
imp 601 80
all 602
imp 603 80
+ 442 17
+ 605 1
+ 442 5
= 606 607
imp 608 80
all 609
imp 610 80
imp 94 611
imp 604 612
all 613
v n7
* 615 221
+ 616 1
= 617 98
imp 618 80
all 619
imp 620 80
+ 616 17
+ 622 1
= 623 121
imp 624 80
all 625
imp 626 80
imp 94 627
imp 621 628
all 629
all 630
spec 130 134 229
spec 631 134 632
spec 614 51 633
spec 599 5 634
spec 83 134 229
mp 583 635 636
mp 207 637 229
mp 550 579 638
= 576 456
= 541 1
imp 641 560
spec 96 576 229
spec 642 456 643
+ 5 237
= 1 413
= 413 1
+ 51 98
* 648 5
+ 51 113
* 650 17
= 651 1
* 51 5
+ 653 134
* 51 17
+ 655 132
= 656 1
+ 5 134
+ 17 132
= 659 25
refl 658
law 661
subst 660 134 237 506 662
+ 1 132
= 656 664
spec 53 5 229
refl 654
law 667
subst 665 653 5 666 668
subst 657 658 645 663 669
* 650 1
+ 52 502
= 671 672
+ 51 5
* 674 1
+ 52 56
= 675 676
all 677
spec 77 51 229
spec 678 98 679
spec 673 5 680
subst 652 654 645 670 681
= 413 236
= 197 1
+ 98 51
+ 1 113
= 114 686
spec 15 98 229
spec 687 51 688
+ 113 51
= 1 690
= 690 1
+ 98 0
s 693
+ 113 0
s 695
= 696 162
add0 98
law 698
refl 694
law 700
subst 697 693 98 699 701
addS 98 0
law 703
subst 692 694 342 702 704
refl 685
law 706
subst 691 685 342 705 707
subst 684 685 648 689 708
refl 456
law 710
subst 683 342 648 709 711
subst 647 649 645 682 712
subst 646 456 645 713 711
+ 237 5
spec 497 5 498
= 541 42
refl 576
law 718
subst 717 134 237 506 719
subst 641 715 645 716 720
subst 641 645 456 714 721
mp 640 644 722
mp 546 639 723
mp 466 540 724
mp 422 460 725
= 318 113
imp 727 80
all 728
imp 729 80
= 431 378
imp 731 80
all 732
imp 733 80
imp 107 734
imp 730 735
= 330 221
imp 737 80
all 738
imp 739 80
* 329 17
+ 741 1
* 221 5
= 742 743
imp 744 80
all 745
imp 746 80
imp 94 747
imp 740 748
all 749
s 615
+ 751 1
= 752 98
imp 753 80
all 754
imp 755 80
* 751 17
+ 757 1
= 758 134
imp 759 80
all 760
imp 761 80
imp 94 762
imp 756 763
all 764
all 765
spec 143 342 229
spec 766 17 767
spec 750 5 768
spec 736 1 769
mp 202 770 229
mp 94 771 229
mp 418 726 772
intro 773
intro 774
intro 775
gen 776
gen 777
gen 778
gen 779
mp 220 412 780
intro 781
imp 173 80
spec 191 1 229
spec 190 5 784
mp 783 785 229
mp 181 229 786
intro 787
dne 788
intro 789
gen 790
gen 791
mp 196 782 792
intro 793
= 1 5
imp 795 80
spec 184 1 229
spec 183 5 797
imp 107 80
= 8 98
imp 800 80
all 801
imp 802 80
imp 799 803
spec 175 5 229
spec 804 1 805
mp 169 806 229
mp 173 798 807
= 17 1
imp 809 107
spec 96 5 229
spec 810 1 811
refl 1
law 813
subst 795 1 5 229 814
mp 90 812 815
mp 94 229 816
intro 817
mp 796 808 818
intro 819
gen 820
gen 821
mp 192 794 822
intro 823
= 371 17
imp 825 80
all 826
imp 827 80
spec 167 1 229
mp 161 829 229
spec 200 1 229
+ 197 5
= 832 1
= 1 98
= 1 119
refl 121
law 836
subst 835 121 17 229 837
refl 17
law 839
subst 834 17 121 838 840
= 832 114
= 1 17
refl 5
law 844
subst 843 5 162 229 845
+ 1 98
+ 51 847
+ 98 162
+ 113 6
= 1 850
= 850 1
+ 98 203
+ 113 674
= 854 1
+ 51 99
+ 113 5
+ 51 857
= 858 203
spec 687 1 688
refl 856
law 861
subst 859 99 847 860 862
+ 113 203
+ 51 114
= 864 865
+ 221 8
+ 5 222
= 867 868
all 869
spec 34 98 229
spec 870 51 871
spec 866 1 872
subst 855 856 848 863 873
= 850 114
= 6 1
spec 15 1 229
spec 14 51 877
+ 5 51
= 1 879
= 879 1
+ 1 0
s 882
+ 5 0
s 884
= 885 162
add0 1
law 887
refl 883
law 889
subst 886 882 1 888 890
addS 1 0
law 892
subst 881 883 162 891 893
refl 500
law 895
subst 880 500 162 894 896
subst 876 500 203 878 897
refl 849
law 899
subst 875 162 203 898 900
subst 852 853 848 874 901
subst 851 849 848 902 900
+ 648 1
+ 650 5
= 905 1
+ 650 1
= 907 865
+ 674 1
+ 51 8
= 909 910
all 911
spec 23 51 229
spec 912 98 913
spec 908 1 914
subst 906 856 848 863 915
= 832 13
refl 371
law 918
subst 917 342 648 709 919
subst 833 904 848 916 920
subst 833 848 849 903 921
subst 842 162 5 846 922
subst 833 121 17 841 923
mp 825 831 924
intro 925
mp 202 229 926
intro 927
gen 928
mp 165 830 929
intro 930
dne 931
mp 828 229 932
intro 933
= 98 1
= 98 99
subst 795 1 0 229 814
= 1 693
+ 17 0
add0 17
law 940
refl 939
law 942
subst 938 939 17 941 943
subst 936 0 1 937 944
subst 935 25 5 229 945
mp 37 229 946
intro 947
dne 948
mp 828 229 949
intro 950
mp 161 934 951
intro 952
dne 953
mp 828 229 954
intro 955
gen 956
mp 93 229 957
intro 958
dne 959
intro 960
intro 961
gen 962
gen 963
mp 185 824 964
intro 965
= 8 145
imp 967 80
all 968
imp 969 80
imp 193 970
all 971
imp 175 972
all 973
imp 88 80
= 8 0
imp 976 80
all 977
imp 978 80
imp 975 979
all 980
ind 175
spec 88 1 229
mp 88 229 983
intro 984
dne 985
intro 986
gen 987
mp 981 982 988
= 25 342
imp 990 80
all 991
imp 992 80
= 8 197
imp 994 80
all 995
imp 996 80
spec 152 1 229
spec 151 17 998
imp 271 80
= 8 113
imp 1001 80
all 1002
imp 1003 80
imp 1000 1004
spec 1005 1 229
= 198 5
imp 1007 80
all 1008
imp 1009 80
= 198 6
imp 1011 80
all 1012
imp 1013 80
imp 271 1014
spec 152 17 229
spec 1015 1 1016
mp 107 1017 229
subst 1010 162 5 846 1018
mp 828 229 1019
intro 1020
mp 799 1006 1021
mp 803 999 1022
subst 997 162 5 846 1023
mp 993 229 1024
intro 1025
gen 1026
mp 165 830 1027
intro 1028
dne 1029
mp 970 229 1030
intro 1031
= 8 342
imp 1033 80
all 1034
imp 1035 80
spec 88 6 229
subst 1036 0 1 937 1037
mp 970 229 1038
intro 1039
mp 161 1032 1040
intro 1041
dne 1042
intro 1043
gen 1044
intro 1045
gen 1046
mp 974 989 1047
mp 176 966 1048
intro 1049
= 162 0
imp 1051 80
= 6 162
imp 1053 80
all 1054
imp 1055 80
imp 1052 1056
imp 167 1057
all 1058
= 0 0
imp 1060 80
= 0 162
imp 1062 80
all 1063
imp 1064 80
imp 1061 1065
ind 167
refl 0
law 1068
mp 1060 229 1069
intro 1070
dne 1071
intro 1072
mp 1066 1067 1073
= 162 162
spec 1054 1 229
refl 162
law 1077
mp 1075 1076 1078
intro 1079
intro 1080
intro 1081
gen 1082
mp 1059 1074 1083
mp 168 1050 1084
intro 1085
nz 1
law 1087
+ 5 162
= 1089 884
+ 1 6
= 1091 882
= 6 0
imp 1092 1093
+ 1 145
= 1095 13
= 145 5
imp 1096 1097
all 1098
spec 46 162 229
spec 1099 0 1100
spec 1094 5 1101
+ 17 6
= 1103 1
+ 145 5
= 1105 1
= 1 939
add0 5
law 1108
refl 884
law 1110
subst 1107 884 5 1109 1111
subst 1106 5 884 1112 229
+ 51 13
= 1 1105
+ 51 17
+ 1116 5
= 1117 1
+ 51 18
= 1119 203
= 25 42
spec 15 5 229
spec 1121 1 1122
refl 910
law 1124
subst 1120 8 13 1123 1125
+ 1116 1
+ 51 25
= 1127 1128
spec 912 5 913
spec 1129 1 1130
subst 1118 910 1114 1126 1131
= 1105 13
= 145 1
spec 1121 51 1122
+ 17 51
= 1 1136
= 1136 1
s 939
= 1139 162
refl 885
law 1141
subst 1140 884 5 1109 1142
addS 5 0
law 1144
subst 1138 885 6 1143 1145
refl 879
law 1147
subst 1137 879 6 1146 1148
subst 1134 879 674 1135 1149
refl 7
law 1151
subst 1133 6 674 1150 1152
subst 1106 909 1114 1132 1153
subst 1115 7 1114 1154 1152
+ 5 203
+ 17 674
= 1157 1
+ 17 203
= 1159 1128
+ 98 8
+ 5 99
= 1161 1162
all 1163
spec 34 5 229
spec 1164 51 1165
spec 1160 1 1166
subst 1158 910 1114 1126 1167
= 1103 25
refl 1089
law 1170
subst 1169 162 203 898 1171
subst 1104 1156 1114 1168 1172
subst 1104 1114 7 1155 1173
subst 1104 7 884 1113 1174
mp 1090 1102 1175
mp 1051 1088 1176
mp 80 229 1177
intro 1178
gen 1179
mp 156 229 1180
intro 1181
dne 1182
intro 1183
gen 1184
mp 159 1086 1185
intro 1186
= 371 145
imp 1188 80
all 1189
imp 1190 80
spec 1189 1 229
+ 342 5
= 1193 162
= 1 121
refl 25
law 1196
subst 1195 25 5 229 1197
subst 843 5 25 1198 845
= 1193 1
+ 51 42
s 25
s 121
= 1 1203
= 1203 1
+ 42 51
+ 5 98
+ 1207 51
= 1208 1
+ 1 1116
= 1156 910
spec 34 1 229
spec 33 51 1212
spec 1211 17 1213
+ 1 1136
+ 5 685
= 1216 8
= 99 847
spec 15 17 229
spec 1218 51 1219
refl 1215
law 1221
subst 1217 1136 1116 1220 1222
+ 1207 1
= 1224 1162
spec 23 1 229
spec 22 17 1226
spec 1225 51 1227
subst 1209 1215 1210 1223 1228
subst 1209 1210 1201 1214 1229
s 42
= 1 1208
+ 42 0
s 1233
+ 1207 0
s 1235
= 1236 162
add0 42
law 1238
refl 1234
law 1240
subst 1237 1233 42 1239 1241
addS 42 0
law 1243
subst 1209 1234 1231 1242 1244
refl 1206
law 1246
subst 1232 1206 1231 1245 1247
= 1203 162
spec 1218 1 1219
refl 1202
law 1251
subst 1249 25 42 1250 1252
subst 1205 1231 1206 1248 1253
subst 1205 1206 1201 1230 1254
subst 1204 1202 1201 1255 1252
+ 648 5
= 1257 1
+ 51 121
= 1259 203
refl 1128
law 1261
subst 1260 25 42 1250 1262
= 904 856
spec 912 17 913
spec 1264 1 1265
subst 1258 1128 1201 1263 1266
= 1193 13
= 342 1
= 1 685
= 685 1
= 694 162
refl 1139
law 1273
subst 1272 939 17 941 1274
addS 17 0
law 1276
subst 1271 1139 145 1275 1277
refl 1136
law 1279
subst 1270 1136 145 1278 1280
subst 1269 1136 1116 1220 1281
refl 146
law 1283
subst 1268 145 1116 1282 1284
subst 1200 1127 1201 1267 1285
subst 1200 1201 1202 1256 1286
subst 1194 25 5 1199 1287
mp 147 1192 1288
intro 1289
mp 1191 229 1290
intro 1291
gen 1292
mp 93 229 1293
intro 1294
dne 1295
intro 1296
gen 1297
gen 1298
mp 153 1187 1299
intro 1300
= 584 132
imp 1302 80
all 1303
imp 1304 80
= 600 423
imp 1306 80
all 1307
imp 1308 80
+ 237 502
+ 423 1310
= 1311 132
spec 1307 1310 229
+ 249 61
+ 442 1314
= 1315 241
+ 221 5
= 1 221
+ 230 17
= 1 1319
refl 1317
law 1321
subst 1320 1317 113 229 1322
refl 113
law 1324
subst 1318 113 1317 1323 1325
* 1319 5
+ 249 1327
+ 442 1328
* 1319 1
= 1329 1330
= 1 857
refl 99
law 1333
subst 1332 99 17 229 1334
subst 834 17 99 1335 840
= 1329 1
* 1 221
* 98 221
+ 237 1339
+ 1338 1340
+ 61 1341
* 1317 99
* 1319 857
= 1 1344
= 1344 1
+ 5 221
* 1347 847
+ 17 230
+ 5 113
* 1349 1350
= 1351 1
+ 61 237
+ 1338 1339
+ 1353 1354
+ 254 249
* 5 230
* 113 230
+ 1357 1358
+ 1356 1359
= 1360 1
+ 237 1354
+ 61 1362
+ 249 1359
+ 254 1364
+ 254 1
= 1365 1366
+ 1357 1
+ 249 1368
+ 1357 495
= 1369 1370
+ 1339 8
+ 1339 1
+ 5 1373
= 1372 1374
all 1375
spec 34 237 229
spec 1376 1338 1377
spec 1371 1339 1378
refl 1363
law 1380
subst 1367 1362 1341 1379 1381
+ 1356 1
+ 254 495
= 1383 1384
+ 255 5
+ 1386 1
+ 255 8
= 1387 1388
all 1389
spec 23 61 229
spec 1390 237 1391
spec 1385 1354 1392
subst 1361 1363 1342 1382 1393
* 5 847
* 221 847
+ 1395 1396
* 17 1350
* 230 1350
+ 1398 1399
= 1400 1
+ 1353 1396
+ 1356 1399
= 1403 1383
= 1399 1
* 221 1
+ 1406 423
* 230 5
+ 1408 442
= 1409 1
+ 1338 423
+ 1357 442
= 1412 1368
* 230 1
* 1 230
= 1414 1415
spec 63 221 229
spec 1416 98 1417
refl 1411
law 1419
subst 1413 423 1339 1418 1420
+ 1 442
= 1409 1422
spec 1416 1 1417
refl 1407
law 1425
subst 1423 1406 1338 1424 1426
subst 1410 1411 1354 1421 1427
* 230 8
+ 1408 1414
= 1429 1430
* 615 8
* 615 5
* 615 1
+ 1433 1434
= 1432 1435
all 1436
spec 71 221 229
spec 1437 1 1438
spec 1431 98 1439
subst 1405 1407 1354 1428 1440
refl 1402
law 1442
subst 1404 1396 1354 1441 1443
+ 1 1399
= 1400 1445
= 1398 1
+ 56 237
+ 66 249
= 1449 496
= 67 236
spec 63 5 229
spec 1451 1 1452
refl 1448
law 1454
subst 1450 56 61 1453 1455
* 98 8
+ 134 240
= 1457 1458
all 1459
spec 71 5 229
spec 1460 1 1461
spec 69 98 1462
subst 1447 1448 1353 1456 1463
refl 1397
law 1465
subst 1446 1395 1353 1464 1466
subst 1401 1402 1355 1444 1467
* 1349 1
+ 67 1414
= 1469 1470
* 121 1
+ 240 56
= 1472 1473
all 1474
spec 77 5 229
spec 1475 221 1476
spec 1471 847 1477
subst 1352 1397 1355 1468 1478
subst 1352 1355 1342 1394 1479
* 1347 99
* 1349 857
= 1482 1469
refl 1481
law 1484
subst 1483 99 847 860 1485
* 1 857
= 1344 1487
+ 1 230
= 231 1489
spec 15 221 229
spec 1490 5 1491
refl 1343
law 1493
subst 1488 1317 1347 1492 1494
subst 1346 1481 1348 1486 1495
subst 1346 1348 1342 1480 1496
subst 1345 1343 1342 1497 1494
+ 1338 237
+ 61 1499
+ 1339 1500
+ 1357 249
+ 254 1502
+ 1358 1503
= 1504 1
+ 1339 1499
+ 61 1506
+ 1358 1502
+ 254 1508
= 1509 1366
= 1508 1
+ 1339 237
+ 1338 1512
+ 1358 249
+ 1357 1514
= 1515 1368
+ 1358 1
+ 1 1358
= 1517 1518
spec 15 1339 229
spec 1519 237 1520
refl 1513
law 1522
subst 1516 1512 1340 1521 1523
+ 1358 1368
+ 1357 1517
= 1525 1526
* 221 615
+ 1528 8
+ 1528 1
+ 5 1530
= 1529 1531
all 1532
spec 34 1339 229
spec 1533 1338 1534
spec 1527 237 1535
subst 1511 1513 1341 1524 1536
refl 1507
law 1538
subst 1510 1506 1341 1537 1539
+ 1358 1366
+ 254 1517
= 1541 1542
spec 1533 61 1534
spec 1543 1499 1544
subst 1505 1507 1342 1540 1545
* 1317 1
+ 237 1547
+ 1339 1548
+ 1358 1328
= 1550 1517
= 1328 1
+ 61 1338
+ 237 1553
+ 254 1357
+ 249 1555
= 1556 1
+ 237 1338
+ 61 1558
+ 249 1357
+ 254 1560
= 1561 1366
spec 497 1338 498
refl 1559
law 1564
subst 1562 1558 1499 1563 1565
+ 249 1366
= 1567 1384
spec 1376 61 1377
spec 1568 1338 1569
subst 1557 1559 1500 1566 1570
= 1328 495
= 1327 1
* 1347 1
* 1349 5
= 1575 1
+ 56 1406
+ 66 1408
= 1578 1
+ 61 1406
+ 254 1408
= 1581 1366
refl 1580
law 1583
subst 1582 1406 1338 1424 1584
+ 1 1408
= 1578 1586
refl 1577
law 1588
subst 1587 56 61 1453 1589
subst 1579 1580 1553 1585 1590
spec 1471 1 1477
subst 1576 1577 1553 1591 1592
= 1327 61
refl 1547
law 1595
subst 1594 1317 1347 1492 1596
subst 1573 1574 1553 1593 1597
refl 1548
law 1599
subst 1572 1547 1553 1598 1600
subst 1552 1554 1500 1571 1601
refl 1549
law 1603
subst 1551 1548 1500 1602 1604
+ 1 1328
= 1329 1606
+ 423 1548
refl 1608
law 1609
subst 1607 423 1339 1418 1610
subst 1337 1549 1501 1605 1611
subst 1337 1501 1342 1546 1612
subst 1337 1342 1343 1498 1613
subst 1331 99 17 1336 1614
subst 1316 1317 113 1326 1615
mp 1312 1313 1616
intro 1617
mp 1309 229 1618
intro 1619
gen 1620
mp 102 229 1621
intro 1622
dne 1623
mp 1305 229 1624
intro 1625
gen 1626
mp 117 229 1627
intro 1628
dne 1629
intro 1630
intro 1631
gen 1632
gen 1633
gen 1634
gen 1635
mp 144 1301 1636
intro 1637
+ 221 98
+ 1639 1
= 1640 119
imp 1641 80
all 1642
imp 1643 80
+ 230 113
+ 1645 1
= 1646 1639
imp 1647 80
all 1648
imp 1649 80
+ 1639 8
= 1651 119
spec 1648 8 229
+ 1645 18
= 1654 847
+ 1319 1
= 1654 1656
= 1654 1
+ 98 221
+ 5 1659
+ 1 1660
+ 1317 99
+ 1319 857
= 1 1663
= 1663 1
+ 1347 847
+ 1349 1350
= 1667 1
+ 1 1659
+ 5 1669
spec 1164 1 1165
spec 32 1659 1671
+ 221 847
+ 5 1673
+ 230 1350
+ 17 1675
= 1676 25
= 1675 1
+ 1 1639
+ 5 1645
= 1680 8
spec 1490 98 1491
refl 1679
law 1683
subst 1681 1639 1659 1682 1684
+ 230 8
+ 5 231
= 1686 1687
+ 615 8
+ 615 1
+ 5 1690
= 1689 1691
all 1692
spec 34 221 229
spec 1693 1 1694
spec 1688 98 1695
subst 1678 1679 1669 1685 1696
refl 1674
law 1698
subst 1677 1673 1669 1697 1699
+ 1349 1
+ 17 231
= 1701 1702
+ 121 1
= 1704 1161
all 1705
spec 23 5 229
spec 1706 221 1707
spec 1703 847 1708
subst 1668 1674 1670 1700 1709
subst 1668 1670 1661 1672 1710
+ 1347 99
+ 1349 857
= 1713 1701
refl 1712
law 1715
subst 1714 99 847 860 1716
+ 1 857
= 1663 1718
refl 1662
law 1720
subst 1719 1317 1347 1492 1721
subst 1665 1712 1666 1717 1722
subst 1665 1666 1661 1711 1723
subst 1664 1662 1661 1724 1721
+ 1659 13
+ 113 230
+ 5 17
+ 1727 1728
= 1729 1
+ 1 1347
+ 98 1731
+ 5 1349
+ 113 1733
= 1734 1
+ 98 1347
+ 1 1736
+ 113 1349
+ 5 1738
= 1739 8
+ 113 25
+ 17 114
= 1741 1742
spec 870 5 871
spec 1743 221 1744
refl 1737
law 1746
subst 1740 1736 1660 1745 1747
+ 113 8
+ 5 114
= 1749 1750
spec 870 1 871
spec 1751 1347 1752
subst 1735 1737 1661 1748 1753
+ 221 13
+ 98 1755
+ 230 1728
+ 113 1757
= 1758 114
= 1757 1
+ 1 1317
+ 5 1319
= 1762 8
refl 1761
law 1764
subst 1763 1317 1347 1492 1765
spec 1688 5 1695
subst 1760 1761 1731 1766 1767
refl 1756
law 1769
subst 1759 1755 1731 1768 1770
+ 1727 1
+ 113 231
= 1772 1773
+ 1317 1
= 1775 867
all 1776
spec 23 98 229
spec 1777 221 1778
spec 1774 13 1779
subst 1730 1756 1732 1771 1780
subst 1730 1732 1661 1754 1781
+ 1659 8
+ 1727 18
= 1784 1772
refl 1783
law 1786
subst 1785 8 13 1123 1787
+ 1 18
= 1654 1789
refl 1651
law 1791
subst 1790 1639 1659 1682 1792
subst 1658 1783 1726 1788 1793
subst 1658 1726 1661 1782 1794
subst 1658 1661 1662 1725 1795
subst 1657 99 17 1336 1796
subst 1655 1317 113 1326 1797
mp 1652 1653 1798
intro 1799
mp 1650 229 1800
intro 1801
gen 1802
mp 102 229 1803
intro 1804
dne 1805
mp 1644 229 1806
intro 1807
gen 1808
mp 117 229 1809
intro 1810
dne 1811
intro 1812
intro 1813
gen 1814
gen 1815
gen 1816
gen 1817
mp 131 1638 1818
intro 1819
= 114 17
imp 1821 80
all 1822
imp 1823 80
= 1749 17
spec 281 8 229
+ 221 18
= 1827 1
= 1827 13
= 1 113
+ 221 17
= 1 1831
refl 857
law 1833
subst 1832 857 98 229 1834
refl 98
law 1836
subst 1830 98 857 1835 1837
+ 1 1350
+ 857 1
+ 1831 5
= 1 1841
= 1841 1
+ 1350 1
+ 17 221
+ 1845 5
= 1846 1
+ 5 686
spec 32 113 1671
+ 17 1317
= 1850 25
+ 1 221
= 222 1852
spec 15 113 229
spec 1853 1 1854
refl 1750
law 1856
subst 1851 114 686 1855 1857
+ 1845 1
+ 17 222
= 1859 1860
spec 1706 113 1707
spec 1861 1 1862
subst 1847 1750 1848 1858 1863
subst 1847 1848 1839 1849 1864
= 1841 13
spec 1853 5 1854
refl 1840
law 1868
subst 1866 857 1350 1867 1869
subst 1843 1844 1839 1865 1870
subst 1842 1840 1839 1871 1869
+ 113 13
+ 221 1728
= 1874 1
+ 5 1831
= 1876 8
refl 1718
law 1878
subst 1877 857 1350 1867 1879
all 1688
spec 34 113 229
spec 1881 1 1882
spec 869 5 1883
subst 1875 1718 1839 1880 1884
= 1827 222
refl 1749
law 1887
subst 1886 8 13 1123 1888
subst 1828 1873 1839 1885 1889
subst 1828 1839 1840 1872 1890
subst 1829 857 98 1838 1891
subst 1828 99 17 1336 1892
mp 1825 1826 1893
intro 1894
mp 283 229 1895
intro 1896
gen 1897
mp 102 229 1898
intro 1899
dne 1900
mp 1824 229 1901
intro 1902
gen 1903
mp 102 229 1904
intro 1905
dne 1906
intro 1907
intro 1908
gen 1909
gen 1910
gen 1911
mp 112 1820 1912
intro 1913
= 884 1
spec 92 0 229
= 939 1
subst 1917 5 1 229 1109
mp 1915 1916 1918
intro 1919
intro 1920
gen 1921
gen 1922
mp 97 1914 1923
intro 1924
spec 86 1 229
spec 3 1 229
mp 3 1926 1927
intro 1928
gen 1929
mp 89 1925 1930
intro 1931
= 882 1
spec 81 0 229
mp 1933 1934 888
intro 1935
gen 1936
mp 84 1932 1937
intro 1938
+ 98 17
* 1940 5
= 1941 1
* 1 18
* 5 1940
= 1944 1
+ 236 61
+ 237 254
= 1947 1
+ 67 61
+ 134 254
+ 134 1
= 1950 1951
spec 63 1 229
spec 62 5 1953
refl 1949
law 1955
subst 1952 61 56 1954 1956
+ 1 254
= 1947 1958
spec 62 17 1953
refl 1946
law 1961
subst 1959 236 67 1960 1962
subst 1948 1949 74 1957 1963
* 5 99
+ 237 56
= 1965 1966
spec 71 1 229
spec 70 17 1968
spec 1967 5 1969
subst 1945 1946 74 1964 1970
* 1940 1
* 1 1940
= 1972 1973
spec 63 18 229
spec 1974 1 1975
subst 1942 1943 74 1971 1976
gen 1977
gen 1978
gen 1979
mp 78 1939 1980
intro 1981
* 17 1089
* 17 162
+ 66 1984
= 1983 1985
imp 69 1986
all 1987
* 5 882
* 5 0
+ 56 1990
= 1989 1991
ind 69
* 17 884
= 1994 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1998 1999
* 17 0
= 1 2001
mul0 5
law 2003
refl 1990
law 2005
subst 2002 1990 0 2004 2006
refl 1997
law 2008
subst 2000 0 1990 2007 2009
= 1 1998
add0 56
law 2012
subst 2011 1997 56 2013 2009
subst 1996 1997 1991 2010 2014
= 1994 67
refl 1989
law 2017
subst 2016 882 1 888 2018
subst 1995 56 1991 2015 2019
mp 1992 1993 2020
* 98 1103
= 2022 1
* 17 9
s 18
* 98 2025
= 2026 1
+ 65 17
* 98 18
+ 2029 98
= 2030 1
+ 68 17
+ 257 134
+ 2033 98
= 2034 1
+ 67 17
+ 66 2036
+ 134 98
+ 257 2038
+ 257 1
= 2039 2040
* 98 6
= 1 2042
mulS 17 1
law 2044
refl 1984
law 2046
subst 2043 1984 2036 2045 2047
refl 2037
law 2049
subst 2041 2036 1984 2048 2050
+ 2033 1
+ 257 1951
= 2052 2053
* 113 98
+ 2055 5
+ 2056 1
+ 2055 8
= 2057 2058
all 2059
spec 23 66 229
spec 2060 67 2061
spec 2054 17 2062
subst 2035 2037 1985 2051 2063
= 2030 847
refl 2028
law 2066
subst 2065 65 68 229 2067
subst 2031 2032 1985 2064 2068
mulS 17 8
law 2070
subst 2027 2028 1985 2069 2071
= 2022 240
addS 5 1
law 2074
refl 1983
law 2076
subst 2073 1089 9 2075 2077
subst 2023 2024 1985 2072 2078
intro 2079
gen 2080
mp 1988 2021 2081
gen 2082
gen 2083
mp 72 1982 2084
intro 2085
* 5 162
* 162 5
= 2087 2088
imp 62 2089
all 2090
* 1 0
= 2092 48
ind 62
= 1990 1
* 0 5
= 1 2096
spec 49 1 229
refl 48
law 2099
subst 2097 48 0 2098 2100
mul0 1
law 2102
subst 2095 0 48 2101 2103
mp 2093 2094 2104
* 17 6
= 2106 1
+ 56 5
+ 66 17
= 2109 1
+ 61 5
* 6 17
= 1 2112
spec 59 1 229
spec 58 5 2114
refl 2088
law 2116
subst 2113 2088 2111 2115 2117
= 2109 42
refl 2108
law 2120
subst 2119 56 61 229 2121
subst 2110 2111 2088 2118 2122
mulS 5 1
law 2124
subst 2107 2108 2088 2123 2125
intro 2126
gen 2127
mp 2091 2105 2128
gen 2129
mp 64 2086 2130
intro 2131
* 6 162
+ 2087 162
= 2133 2134
imp 58 2135
all 2136
* 162 0
+ 2092 0
= 2138 2139
ind 58
* 6 0
= 2142 1
= 0 1
+ 1990 0
= 1 2145
add0 2092
law 2147
refl 2139
law 2149
subst 2146 2139 2092 2148 2150
= 1 1990
refl 2092
law 2153
subst 2152 2092 0 2103 2154
subst 2144 2092 2139 2151 2155
mul0 162
law 2157
subst 2143 0 2139 2156 2158
mp 2140 2141 2159
* 145 6
= 2161 1
+ 55 6
* 145 5
+ 2164 145
= 2165 1
+ 57 6
+ 66 5
+ 2168 145
= 2169 1
+ 57 5
s 2171
+ 2168 17
s 2173
= 2174 1
+ 2108 1
s 2176
+ 2109 5
s 2178
= 2179 1
+ 2108 162
+ 2109 6
= 2182 1091
= 1 2106
refl 2087
law 2185
subst 2184 2087 2108 2125 2186
refl 2181
law 2188
subst 2183 2108 2087 2187 2189
= 1 2182
addS 2108 1
law 2192
subst 2191 2181 2177 2193 2189
subst 2180 2181 2134 2190 2194
= 2174 162
+ 2168 1
+ 1999 5
= 2197 2198
+ 257 5
+ 2200 1
+ 2040 5
= 2201 2202
all 2203
spec 29 56 229
spec 2204 1 2205
spec 2199 5 2206
refl 2172
law 2208
subst 2196 2171 2176 2207 2209
subst 2175 2177 2134 2195 2210
addS 57 5
law 2212
subst 2170 2172 2134 2211 2213
= 2165 1095
refl 2163
law 2216
subst 2215 55 57 229 2217
subst 2166 2167 2134 2214 2218
mulS 6 1
law 2220
subst 2162 2163 2134 2219 2221
intro 2222
gen 2223
mp 2137 2160 2224
gen 2225
mp 60 2132 2226
intro 2227
* 51 162
= 2229 162
imp 53 2230
all 2231
* 51 0
= 2233 0
ind 53
mul0 51
law 2236
mp 2234 2235 2237
* 51 6
= 2239 1
+ 52 51
+ 653 51
= 2242 1
+ 52 0
s 2244
+ 653 0
s 2246
= 2247 1
s 52
s 653
= 2250 162
refl 2249
law 2252
subst 2251 52 1 229 2253
= 2247 162
add0 52
law 2256
refl 2245
law 2258
subst 2255 2244 52 2257 2259
subst 2248 2249 162 2254 2260
addS 52 0
law 2262
subst 2243 2245 162 2261 2263
mulS 51 1
law 2265
subst 2240 2241 162 2264 2266
intro 2267
gen 2268
mp 2232 2238 2269
mp 54 2228 2270
intro 2271
* 0 162
= 2273 0
imp 49 2274
all 2275
* 0 0
= 2277 0
ind 49
mul0 0
law 2280
mp 2278 2279 2281
* 0 6
= 2283 1
+ 48 0
+ 2096 0
= 2286 1
add0 48
law 2288
subst 2287 48 0 229 2289
mulS 0 1
law 2291
subst 2284 2285 0 2290 2292
intro 2293
gen 2294
mp 2276 2282 2295
mp 50 2272 2296
intro 2297
= 99 25
= 98 17
imp 2299 2300
= 114 8
= 113 5
imp 2302 2303
all 2304
spec 40 17 229
spec 2305 5 2306
spec 2301 1 2307
= 121 1
= 1207 1
spec 14 5 877
subst 2310 13 8 2311 229
subst 2309 42 8 2312 1250
mp 36 2308 2313
intro 2314
gen 2315
gen 2316
gen 2317
mp 47 2298 2318
intro 2319
+ 17 162
= 2321 1089
imp 2322 37
imp 38 2323
all 2324
= 884 882
imp 2326 90
ind 38
subst 1917 882 1 888 229
subst 809 884 1 2329 1112
intro 2330
mp 2327 2328 2331
= 1202 9
inj 25 8
law 2334
+ 98 6
= 2336 1
subst 2337 1089 9 2075 229
= 1 2336
addS 17 1
law 2340
refl 2321
law 2342
subst 2339 2321 1202 2341 2343
subst 1205 2321 9 2338 2344
mp 2333 2335 2345
mp 36 229 2346
intro 2347
intro 2348
gen 2349
mp 2325 2332 2350
gen 2351
gen 2352
mp 41 2320 2353
intro 2354
+ 98 18
= 2356 1
+ 1940 5
= 2358 1
+ 1728 1
+ 17 98
+ 2361 1
+ 17 99
= 2362 2363
spec 1706 17 1707
spec 2364 1 2365
= 2358 13
spec 1218 5 1219
refl 19
law 2369
subst 2367 18 1728 2368 2370
subst 2359 2360 31 2366 2371
= 1 2358
+ 1940 1
+ 98 25
= 2374 2375
= 1840 1749
all 2377
spec 23 17 229
spec 2378 5 2379
spec 2376 1 2380
subst 2373 19 20 2381 2370
subst 2357 19 31 2372 2382
gen 2383
gen 2384
gen 2385
mp 35 2355 2386
intro 2387
+ 17 13
+ 121 17
= 1 2390
spec 2378 1 2379
spec 1705 5 2392
refl 26
law 2394
subst 2391 26 2389 2393 2395
= 2356 99
refl 20
law 2398
subst 2397 8 13 1123 2399
subst 2357 2389 26 2396 2400
subst 2359 20 26 2401 2381
gen 2402
gen 2403
gen 2404
mp 30 2388 2405
intro 2406
+ 18 162
+ 17 1089
= 2408 2409
imp 21 2410
all 2411
+ 8 0
+ 5 882
= 2413 2414
ind 21
+ 18 0
= 2417 1
= 18 25
= 1 884
refl 882
law 2421
subst 2420 882 1 888 2422
refl 8
law 2424
subst 2419 1 882 2423 2425
add0 8
law 2427
subst 2418 8 2414 2426 2428
mp 2415 2416 2429
+ 1940 6
= 2431 1
s 19
s 2358
= 2434 1
s 20
s 2356
= 2437 1
+ 17 9
+ 98 2025
= 2440 99
= 1 1103
subst 2442 1089 9 2075 1171
refl 2439
law 2444
subst 2441 9 1089 2443 2445
= 1 2440
addS 17 8
law 2448
subst 2447 2439 2436 2449 2445
subst 2438 2439 2409 2446 2450
= 2434 162
refl 2433
law 2453
subst 2452 19 20 229 2454
subst 2435 2436 2409 2451 2455
addS 18 1
law 2457
subst 2432 2433 2409 2456 2458
intro 2459
gen 2460
mp 2412 2430 2461
gen 2462
gen 2463
mp 24 2407 2464
intro 2465
+ 162 5
= 1089 2467
imp 14 2468
all 2469
= 882 2
ind 14
+ 0 5
= 1 2473
refl 2
law 2475
subst 2474 2 1 1927 2476
subst 1915 1 2 2477 888
mp 2471 2472 2478
= 2025 1
s 13
+ 6 17
= 1 2482
spec 11 1 229
spec 10 5 2484
refl 2467
law 2486
subst 2483 2467 2481 2485 2487
= 2025 162
refl 9
law 2490
subst 2489 8 13 229 2491
subst 2480 2481 2467 2488 2492
subst 1104 9 2467 2493 2075
intro 2494
gen 2495
mp 2470 2479 2496
gen 2497
mp 16 2466 2498
intro 2499
+ 6 162
s 1089
= 2501 2502
imp 10 2503
all 2504
+ 162 0
= 2506 883
ind 10
+ 6 0
= 2509 1
subst 1053 1 882 2423 1078
add0 162
law 2512
subst 2510 162 883 2511 2513
mp 2507 2508 2514
+ 145 6
= 2516 1
s 7
s 1105
= 2519 1
s 9
s 2025
= 2522 162
refl 2521
law 2524
subst 2523 9 1089 2443 2525
= 2519 162
refl 2518
law 2528
subst 2527 7 9 229 2529
subst 2520 2521 2502 2526 2530
addS 6 1
law 2532
subst 2517 2518 2502 2531 2533
intro 2534
gen 2535
mp 2505 2515 2536
gen 2537
mp 12 2500 2538
intro 2539
+ 0 162
= 2541 162
imp 3 2542
all 2543
+ 0 0
= 2545 0
ind 3
add0 0
law 2548
mp 2546 2547 2549
+ 0 6
= 2551 1
s 2
s 2473
= 2554 162
refl 2553
law 2556
subst 2555 2 1 229 2557
addS 0 1
law 2559
subst 2552 2553 162 2558 2560
intro 2561
gen 2562
mp 2544 2550 2563
mp 4 2540 2564"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (((∃ n5 : Nat, ((n3 + n5) = n4)) → (∃ n5 : Nat, ((n0 + n5) = n1))) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
