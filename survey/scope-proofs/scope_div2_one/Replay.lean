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
s 1
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
= 21 1
imp 22 9
imp 19 23
imp 24 9
imp 25 9
all 26
imp 27 9
imp 12 28
imp 29 9
imp 6 30
imp 31 9
imp 32 5
all 33"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
s 189
= 319 0
= 0 0
imp 320 321
= 190 319
imp 323 76
all 324
imp 325 76
= 7 319
imp 327 76
all 328
imp 329 76
* 319 0
+ 331 1
= 332 189
imp 333 76
imp 330 334
imp 335 76
imp 336 76
all 337
imp 338 76
imp 326 339
imp 340 76
imp 322 341
imp 342 76
imp 320 164
* 319 5
+ 345 1
= 346 189
imp 347 76
imp 330 348
imp 349 76
imp 350 76
all 351
imp 352 76
imp 326 353
imp 354 76
imp 344 355
imp 356 76
imp 320 263
* 319 17
+ 359 1
= 360 189
imp 361 76
imp 330 362
imp 363 76
imp 364 76
all 365
imp 366 76
imp 326 367
imp 368 76
imp 358 369
imp 370 76
imp 357 86
imp 371 372
all 373
= 274 189
imp 375 76
imp 272 376
imp 377 76
imp 378 76
all 379
imp 380 76
imp 268 381
imp 382 76
imp 264 383
imp 384 76
= 287 189
imp 386 76
imp 272 387
imp 388 76
imp 389 76
all 390
imp 391 76
imp 268 392
imp 393 76
imp 286 394
imp 395 76
imp 396 86
imp 385 397
all 398
all 399
hyp
spec 303 189 401
spec 400 319 402
spec 374 1 403
spec 373 0 404
mp 357 405 401
+ 319 1
= 407 319
imp 408 76
all 409
imp 410 76
+ 331 189
= 412 189
imp 413 76
imp 411 414
imp 415 76
imp 336 343
imp 350 371
all 418
= 309 189
imp 420 76
imp 308 421
imp 422 76
imp 423 385
all 424
all 425
spec 317 189 401
spec 426 319 427
spec 419 0 428
spec 417 189 429
spec 79 319 401
mp 411 401 431
= 412 1
+ 0 189
spec 3 189 401
+ 1 189
= 412 436
= 331 1
+ 189 189
* 439 0
mul0 439
law 441
* 1 0
= 331 443
= 1 439
= 439 1
+ 189 0
s 447
= 448 166
add0 189
law 450
refl 448
law 452
subst 449 447 189 451 453
addS 189 0
law 455
subst 446 448 319 454 456
refl 439
law 458
subst 445 439 319 457 459
refl 331
law 461
subst 444 319 439 460 462
subst 438 440 0 442 463
refl 412
law 465
subst 437 331 0 464 466
subst 433 434 189 435 467
mp 413 432 468
intro 469
mp 416 430 470
mp 343 406 471
intro 472
gen 473
intro 474
= 0 17
= 0 1
imp 477 76
imp 194 478
spec 162 0 401
spec 479 17 480
= 190 6
imp 482 76
all 483
imp 484 76
= 190 141
imp 486 76
all 487
imp 488 76
imp 159 194
imp 489 490
= 190 17
imp 492 76
all 493
imp 494 76
imp 90 194
imp 495 496
all 497
spec 107 189 401
spec 498 166 499
spec 491 17 500
imp 84 485
spec 148 0 401
spec 502 1 503
spec 84 1 401
mp 84 504 505
mp 485 501 506
mp 308 401 401
intro 508
intro 509
mp 312 401 510
intro 511
dne 512
mp 308 507 513
mp 268 481 514
= 1 94
refl 17
law 517
subst 516 17 0 401 518
mp 476 515 519
intro 520
dne 521
intro 522
mp 264 401 523
spec 279 1 401
mp 313 525 401
intro 526
intro 527
mp 282 524 528
intro 529
intro 530
gen 531
gen 532
gen 533
gen 534
mp 318 475 535
intro 536
imp 262 76
mp 282 401 401
intro 539
intro 540
mp 284 401 541
intro 542
dne 543
imp 476 76
= 2 94
imp 546 76
all 547
imp 548 76
imp 478 194
imp 84 550
spec 183 0 401
spec 551 17 552
spec 84 17 401
mp 549 553 554
refl 0
law 556
subst 164 0 17 401 557
mp 262 401 558
intro 559
mp 545 555 560
mp 268 544 561
= 129 206
imp 563 76
imp 242 564
imp 565 76
imp 566 76
all 567
= 190 109
imp 569 76
all 570
imp 571 76
= 94 0
imp 573 263
imp 568 76
imp 572 575
imp 576 76
imp 574 577
mp 576 401 401
intro 579
intro 580
mp 578 401 581
intro 582
dne 583
= 0 94
imp 585 76
= 2 109
imp 587 76
all 588
imp 589 76
spec 551 94 552
spec 84 94 401
mp 590 591 592
subst 164 0 94 401 557
mp 573 401 594
intro 595
mp 586 593 596
mp 572 584 597
= 94 17
imp 599 160
= 142 206
imp 601 76
all 602
imp 603 76
+ 233 5
= 605 206
imp 606 76
imp 604 607
imp 608 76
v n6
= 228 610
imp 611 76
all 612
imp 613 76
* 206 109
+ 615 17
= 616 610
imp 617 76
imp 614 618
imp 619 76
= 7 610
imp 621 76
all 622
imp 623 76
* 206 94
+ 625 1
= 626 610
imp 627 76
imp 624 628
imp 629 76
= 109 94
imp 631 251
imp 632 76
imp 630 633
imp 620 634
v n7
= 205 636
imp 637 76
all 638
imp 639 76
* 610 206
+ 641 94
= 642 636
imp 643 76
imp 640 644
imp 645 76
= 7 636
imp 647 76
all 648
imp 649 76
* 610 5
+ 651 1
= 652 636
imp 653 76
imp 650 654
imp 655 76
= 206 5
= 94 1
imp 658 76
imp 657 659
imp 660 76
imp 656 661
imp 646 662
all 663
v n8
= 228 665
imp 666 76
all 667
imp 668 76
* 636 610
+ 670 17
= 671 665
imp 672 76
imp 669 673
imp 674 76
= 7 665
imp 676 76
all 677
imp 678 76
* 636 5
+ 680 1
= 681 665
imp 682 76
imp 679 683
imp 684 76
= 610 5
imp 686 251
imp 687 76
imp 685 688
imp 675 689
all 690
all 691
v n9
= 228 693
imp 694 76
all 695
imp 696 76
* 665 94
+ 698 17
= 699 693
imp 700 76
imp 697 701
imp 702 76
= 7 693
imp 704 76
all 705
imp 706 76
* 665 5
+ 708 1
= 709 693
imp 710 76
imp 707 711
imp 712 76
imp 713 253
imp 703 714
all 715
all 716
all 717
v n10
= 234 719
imp 720 76
imp 232 721
imp 722 76
= 244 719
imp 724 76
imp 242 725
imp 726 76
imp 727 253
imp 723 728
all 729
all 730
all 731
all 732
spec 260 206 401
spec 733 109 734
spec 718 94 735
spec 692 5 736
spec 664 17 737
spec 635 1 738
mp 609 739 401
mp 566 740 401
mp 599 401 401
intro 742
intro 743
mp 600 741 744
intro 745
dne 746
intro 747
mp 563 401 401
intro 749
intro 750
mp 565 401 751
intro 752
dne 753
mp 563 748 754
intro 755
mp 242 401 401
intro 757
intro 758
mp 565 401 759
intro 760
dne 761
mp 242 756 762
intro 763
mp 566 764 401
mp 599 401 765
intro 766
gen 767
mp 568 598 768
intro 769
dne 770
intro 771
mp 275 401 401
intro 773
intro 774
mp 277 401 775
intro 776
dne 777
mp 275 772 778
intro 779
mp 272 401 401
intro 781
intro 782
mp 277 401 783
intro 784
dne 785
mp 272 780 786
intro 787
mp 278 788 401
mp 37 401 789
intro 790
gen 791
mp 280 562 792
intro 793
dne 794
mp 86 401 795
intro 796
= 1 5
mp 286 401 401
intro 799
intro 800
mp 297 401 801
intro 802
dne 803
mp 262 804 401
refl 1
law 806
subst 798 1 0 805 807
mp 264 401 401
intro 809
intro 810
mp 284 401 811
intro 812
dne 813
mp 262 814 401
subst 250 0 1 808 815
mp 86 401 816
intro 817
mp 538 797 818
intro 819
dne 820
intro 821
intro 822
gen 823
gen 824
gen 825
gen 826
mp 304 537 827
intro 828
= 206 166
imp 830 76
all 831
= 190 206
imp 833 76
all 834
imp 835 76
spec 195 109 401
= 190 227
imp 838 76
all 839
imp 840 76
= 190 204
imp 842 76
all 843
imp 844 76
= 205 5
imp 846 76
all 847
imp 848 76
imp 849 194
imp 845 850
spec 498 141 499
spec 851 109 852
spec 502 17 503
mp 549 854 554
mp 841 853 855
mp 232 401 401
intro 857
intro 858
mp 237 401 859
intro 860
dne 861
mp 232 856 862
mp 836 837 863
= 109 17
imp 249 76
imp 865 866
imp 867 76
= 205 6
imp 869 76
all 870
imp 871 76
* 166 109
+ 873 94
= 874 610
imp 875 76
imp 872 876
imp 877 76
* 166 17
+ 879 5
= 880 610
imp 881 76
imp 146 882
imp 883 76
= 95 206
imp 885 76
all 886
imp 887 76
+ 206 1
= 889 94
imp 890 76
all 891
imp 892 76
+ 610 1
= 894 5
imp 895 76
all 896
imp 897 76
= 8 610
imp 899 76
all 900
imp 901 76
= 206 1
imp 902 903
imp 898 904
spec 187 109 401
spec 905 17 906
= 228 141
imp 908 76
all 909
imp 910 76
* 6 94
+ 912 17
= 913 636
+ 51 109
= 915 636
= 8 109
imp 917 76
all 918
imp 919 76
imp 916 920
imp 914 921
imp 911 922
= 205 227
imp 924 76
all 925
imp 926 76
* 141 5
+ 928 94
= 929 665
* 141 1
+ 931 206
= 932 665
imp 933 177
imp 930 934
imp 927 935
all 936
+ 207 1
= 938 204
imp 939 76
all 940
imp 941 76
* 227 5
+ 943 109
= 944 693
* 227 1
+ 946 17
= 947 693
imp 948 177
imp 945 949
imp 942 950
all 951
all 952
= 213 719
= 216 719
imp 955 177
imp 954 956
imp 211 957
all 958
all 959
all 960
v n11
= 213 962
= 216 962
imp 964 177
imp 963 965
imp 211 966
all 967
all 968
all 969
all 970
spec 225 610 401
spec 971 1 972
spec 961 5 973
spec 953 94 974
spec 937 17 975
spec 923 109 976
mp 146 977 401
mp 881 978 401
mp 875 979 401
mp 893 907 980
= 938 141
imp 982 76
all 983
imp 984 76
* 6 206
+ 986 109
= 987 636
+ 51 17
= 989 636
imp 990 902
imp 988 991
imp 985 992
s 610
+ 994 1
= 995 227
imp 996 76
all 997
imp 998 76
+ 928 206
= 1000 665
+ 931 94
= 1002 665
imp 1003 177
imp 1001 1004
imp 999 1005
all 1006
s 636
+ 1008 1
= 1009 204
imp 1010 76
all 1011
imp 1012 76
+ 943 610
= 1014 693
imp 1015 949
imp 1013 1016
all 1017
all 1018
spec 961 94 973
spec 1019 5 1020
spec 1007 109 1021
spec 993 17 1022
mp 872 1023 401
mp 875 1024 401
mp 881 1025 401
mp 888 981 1026
mp 865 401 1027
+ 873 5
= 874 1029
+ 1 109
= 1031 42
imp 1032 865
+ 1 206
= 1034 13
imp 1035 657
all 1036
spec 46 94 401
spec 1037 5 1038
spec 1033 873 1039
= 987 1
= 636 1
= 913 989
= 1 206
refl 109
law 1045
subst 1044 109 17 1027 1046
refl 880
law 1048
subst 1043 17 109 1047 1049
= 1 913
subst 1051 880 610 401 1049
subst 1042 880 1029 1050 1052
subst 1041 610 1029 1053 401
mp 1030 1040 1054
mp 249 1028 1055
intro 1056
intro 1057
mp 881 401 401
intro 1059
intro 1060
mp 883 401 1061
intro 1062
dne 1063
mp 881 1058 1064
intro 1065
mp 146 401 401
intro 1067
intro 1068
mp 883 401 1069
intro 1070
dne 1071
mp 146 1066 1072
intro 1073
= 228 5
imp 1075 76
all 1076
imp 1077 76
* 1 94
+ 1079 17
= 1080 636
imp 1081 76
imp 1078 1082
imp 1083 76
subst 1084 206 166 401 401
mp 884 1074 1085
intro 1086
mp 875 401 401
intro 1088
intro 1089
mp 877 401 1090
intro 1091
dne 1092
mp 875 1087 1093
intro 1094
mp 872 401 401
intro 1096
intro 1097
mp 877 401 1098
intro 1099
dne 1100
mp 872 1095 1101
intro 1102
= 938 5
imp 1104 76
all 1105
imp 1106 76
* 1 206
+ 1108 109
= 1109 636
imp 1110 76
imp 1107 1111
imp 1112 76
subst 1113 206 166 401 401
mp 878 1103 1114
mp 868 401 1115
intro 1116
gen 1117
mp 832 864 1118
intro 1119
dne 1120
intro 1121
intro 1122
gen 1123
gen 1124
gen 1125
gen 1126
gen 1127
gen 1128
mp 261 829 1129
intro 1130
* 207 17
+ 1132 109
s 1133
+ 1134 1
= 1135 1133
imp 1136 76
all 1137
imp 1138 76
spec 154 213 401
* 207 5
+ 1141 94
+ 1142 1
= 1143 1133
imp 1144 76
all 1145
imp 1146 76
= 1135 1142
imp 1148 76
all 1149
imp 1150 76
* 994 94
+ 1152 206
s 1153
+ 1154 1
* 994 17
+ 1156 109
= 1155 1157
imp 1158 76
all 1159
imp 1160 76
+ 1157 1
= 1162 5
imp 1163 76
all 1164
imp 1165 76
= 1155 5
imp 1167 76
all 1168
imp 1169 76
imp 1166 1170
imp 1161 1171
* 1008 109
+ 1173 610
s 1174
+ 1175 1
= 1176 17
imp 1177 76
all 1178
imp 1179 76
= 1176 5
imp 1181 76
all 1182
imp 1183 76
imp 90 1184
imp 1180 1185
all 1186
s 213
spec 107 1188 401
spec 1187 216 1189
spec 1172 213 1190
+ 1132 207
+ 1192 1
= 1193 1142
imp 1194 76
all 1195
imp 1196 76
= 1135 1192
imp 1198 76
all 1199
imp 1200 76
+ 1152 994
= 1155 1202
imp 1203 76
all 1204
imp 1205 76
+ 1202 1
= 1207 5
imp 1208 76
all 1209
imp 1210 76
imp 1211 1170
imp 1206 1212
+ 212 204
spec 1187 1214 1189
spec 1213 216 1215
+ 1132 204
+ 1217 1
= 1218 1192
imp 1219 76
all 1220
imp 1221 76
= 1135 1217
imp 1223 76
all 1224
imp 1225 76
+ 1152 207
= 1155 1227
imp 1228 76
all 1229
imp 1230 76
+ 1227 1
= 1232 5
imp 1233 76
all 1234
imp 1235 76
imp 1236 1170
imp 1231 1237
+ 212 227
spec 1187 1239 1189
spec 1238 1214 1240
= 1188 1239
= 1134 1
imp 1243 1170
spec 92 1188 401
spec 1244 1239 1245
= 1 1217
addS 212 94
law 1248
refl 1239
law 1250
subst 1247 1239 1188 1249 1251
mp 1242 1246 1252
mp 1226 1241 1253
+ 1132 1
= 1255 1132
imp 1256 76
all 1257
imp 1258 76
+ 1152 1
= 1260 1152
imp 1261 76
all 1262
imp 1263 76
+ 1152 5
= 1232 1265
imp 1266 76
all 1267
imp 1268 76
imp 1107 1269
imp 1264 1270
+ 1173 1
= 1272 1173
imp 1273 76
all 1274
imp 1275 76
+ 1173 17
+ 1277 1
+ 1173 5
= 1278 1279
imp 1280 76
all 1281
imp 1282 76
imp 90 1283
imp 1276 1284
all 1285
s 665
* 1287 206
+ 1288 1
= 1289 94
imp 1290 76
all 1291
imp 1292 76
+ 1288 17
+ 1294 1
= 1295 117
imp 1296 76
all 1297
imp 1298 76
imp 90 1299
imp 1293 1300
all 1301
all 1302
spec 126 212 401
spec 1303 212 1304
spec 1286 227 1305
spec 1271 204 1306
spec 79 212 401
mp 1259 1307 1308
mp 211 1309 401
mp 1222 1254 1310
mp 1201 1216 1311
+ 1141 1
= 1313 1142
imp 1314 76
all 1315
imp 1316 76
= 1193 1141
imp 1318 76
all 1319
imp 1320 76
= 1207 1156
imp 1322 76
all 1323
imp 1324 76
+ 1156 1
= 1326 5
imp 1327 76
all 1328
imp 1329 76
imp 1330 1211
imp 1325 1331
+ 1173 1008
+ 1333 1
= 1334 17
imp 1335 76
all 1336
imp 1337 76
= 1334 5
imp 1339 76
all 1340
imp 1341 76
imp 90 1342
imp 1338 1343
all 1344
spec 107 1214 401
spec 1345 215 1346
spec 1332 216 1347
* 207 141
+ 1349 1
= 1350 1141
imp 1351 76
all 1352
imp 1353 76
= 1193 1349
imp 1355 76
all 1356
imp 1357 76
* 994 227
= 1207 1359
imp 1360 76
all 1361
imp 1362 76
+ 1359 1
= 1364 5
imp 1365 76
all 1366
imp 1367 76
imp 1368 1211
imp 1363 1369
* 204 6
spec 1345 1371 1346
spec 1370 215 1372
= 1214 1371
= 1192 1
imp 1375 1211
spec 92 1214 401
spec 1376 1371 1377
= 1 1349
mulS 204 5
law 1380
refl 1371
law 1382
subst 1379 1371 1214 1381 1383
mp 1374 1378 1384
mp 1358 1373 1385
= 938 207
imp 1387 76
all 1388
imp 1389 76
= 995 994
imp 1391 76
all 1392
imp 1393 76
* 994 5
= 1364 1395
imp 1396 76
all 1397
imp 1398 76
imp 1078 1399
imp 1394 1400
= 1009 1008
imp 1402 76
all 1403
imp 1404 76
* 1008 17
+ 1406 1
* 1008 5
= 1407 1408
imp 1409 76
all 1410
imp 1411 76
imp 90 1412
imp 1405 1413
all 1414
+ 1287 1
= 1416 94
imp 1417 76
all 1418
imp 1419 76
* 1287 17
+ 1421 1
= 1422 130
imp 1423 76
all 1424
imp 1425 76
imp 90 1426
imp 1420 1427
all 1428
all 1429
spec 139 204 401
spec 1430 204 1431
spec 1415 6 1432
spec 1401 1 1433
spec 79 204 401
mp 1390 1434 1435
mp 159 1436 401
mp 1354 1386 1437
mp 1321 1348 1438
= 216 216
spec 1315 17 401
refl 216
law 1442
mp 1440 1441 1443
intro 1444
mp 1317 1439 1445
mp 1197 1312 1446
mp 1151 1191 1447
= 216 213
= 1142 1
imp 1450 1166
spec 92 216 401
spec 1451 213 1452
= 1 1133
refl 213
law 1455
subst 1454 213 206 401 1456
subst 1450 206 213 1457 401
mp 1449 1453 1458
mp 1147 1448 1459
mp 1139 1140 1460
intro 1461
imp 177 76
spec 202 1 401
spec 201 5 1464
mp 1463 1465 401
mp 159 1462 1466
intro 1467
dne 1468
intro 1469
intro 1470
intro 1471
gen 1472
gen 1473
gen 1474
gen 1475
gen 1476
gen 1477
mp 226 1131 1478
intro 1479
imp 798 76
spec 183 1 401
spec 182 5 1482
imp 103 76
= 8 94
imp 1485 76
all 1486
imp 1487 76
imp 1484 1488
spec 179 5 401
spec 1489 1 1490
mp 173 1491 401
mp 177 1483 1492
imp 250 103
spec 92 5 401
spec 1494 1 1495
subst 798 1 5 401 807
mp 86 1496 1497
mp 90 401 1498
intro 1499
mp 1481 1493 1500
intro 1501
gen 1502
gen 1503
mp 203 1480 1504
intro 1505
spec 171 1 401
spec 479 1 480
mp 194 1508 401
subst 798 1 0 401 807
mp 477 1509 1510
intro 1511
mp 165 1507 1512
intro 1513
gen 1514
mp 196 1506 1515
intro 1516
= 142 17
imp 1518 76
all 1519
imp 1520 76
spec 154 5 401
= 228 17
imp 1523 76
all 1524
imp 1525 76
imp 90 1078
imp 1526 1527
= 205 17
imp 1529 76
all 1530
imp 1531 76
imp 90 849
imp 1532 1533
all 1534
spec 107 6 401
spec 1535 1 1536
spec 1528 5 1537
imp 251 1078
imp 103 1539
spec 183 5 401
spec 1540 1 1541
mp 90 1542 401
mp 160 1543 401
mp 159 1538 1544
mp 177 1545 401
mp 1521 1522 1546
intro 1547
dne 1548
intro 1549
intro 1550
gen 1551
gen 1552
mp 188 1517 1553
intro 1554
mp 165 1507 401
= 205 94
imp 1557 76
all 1558
imp 1559 76
spec 1558 1 401
+ 204 5
= 1562 1
= 1 115
refl 117
law 1565
subst 1564 117 17 401 1566
subst 516 17 117 1567 518
= 1562 110
= 1 17
refl 5
law 1571
subst 1570 5 166 401 1572
+ 1 94
+ 189 1574
+ 94 166
+ 109 6
= 1 1577
= 1577 1
+ 94 190
+ 189 5
+ 109 1581
= 1582 1
+ 189 95
+ 109 5
+ 189 1585
= 1586 190
= 110 1031
spec 15 94 401
spec 1588 1 1589
refl 1584
law 1591
subst 1587 95 1574 1590 1592
+ 109 190
+ 189 110
= 1594 1595
+ 206 8
+ 5 889
= 1597 1598
all 1599
spec 34 94 401
spec 1600 189 1601
spec 1596 1 1602
subst 1583 1584 1575 1593 1603
= 1577 110
= 6 1
spec 15 1 401
spec 14 189 1607
+ 5 189
= 1 1609
= 1609 1
+ 1 0
s 1612
+ 5 0
s 1614
= 1615 166
add0 1
law 1617
refl 1613
law 1619
subst 1616 1612 1 1618 1620
addS 1 0
law 1622
subst 1611 1613 166 1621 1623
refl 436
law 1625
subst 1610 436 166 1624 1626
subst 1606 436 190 1608 1627
refl 1576
law 1629
subst 1605 166 190 1628 1630
subst 1579 1580 1575 1604 1631
subst 1578 1576 1575 1632 1630
+ 189 94
+ 1634 1
+ 189 109
+ 1636 5
= 1637 1
+ 1636 1
= 1639 1595
+ 1581 1
+ 189 8
= 1641 1642
all 1643
spec 23 189 401
spec 1644 94 1645
spec 1640 1 1646
subst 1638 1584 1575 1593 1647
= 1562 13
= 204 1
+ 94 189
spec 1588 189 1589
+ 109 189
= 1 1653
= 1653 1
+ 94 0
s 1656
+ 109 0
s 1658
= 1659 166
add0 94
law 1661
refl 1657
law 1663
subst 1660 1656 94 1662 1664
addS 94 0
law 1666
subst 1655 1657 227 1665 1667
refl 1651
law 1669
subst 1654 1651 227 1668 1670
subst 1650 1651 1634 1652 1671
refl 228
law 1673
subst 1649 227 1634 1672 1674
subst 1563 1635 1575 1648 1675
subst 1563 1575 1576 1633 1676
subst 1569 166 5 1573 1677
subst 1563 117 17 1568 1678
mp 1523 1561 1679
intro 1680
mp 1560 401 1681
intro 1682
gen 1683
mp 169 1556 1684
intro 1685
dne 1686
mp 1526 401 1687
intro 1688
= 94 95
= 1 1656
+ 17 0
add0 17
law 1693
refl 1692
law 1695
subst 1691 1692 17 1694 1696
subst 1690 0 1 1510 1697
subst 658 25 5 401 1698
mp 37 401 1699
intro 1700
dne 1701
mp 1526 401 1702
intro 1703
mp 165 1689 1704
intro 1705
dne 1706
mp 1526 401 1707
intro 1708
gen 1709
mp 89 401 1710
intro 1711
dne 1712
intro 1713
intro 1714
gen 1715
gen 1716
mp 184 1555 1717
intro 1718
imp 159 76
= 8 141
imp 1721 76
all 1722
imp 1723 76
imp 1720 1724
all 1725
imp 179 1726
all 1727
imp 84 76
= 8 0
imp 1730 76
all 1731
imp 1732 76
imp 1729 1733
all 1734
ind 179
mp 84 401 505
intro 1737
dne 1738
intro 1739
gen 1740
mp 1735 1736 1741
= 25 227
imp 1743 76
all 1744
imp 1745 76
= 8 204
imp 1747 76
all 1748
imp 1749 76
spec 148 1 401
spec 147 17 1751
= 110 5
imp 1753 76
all 1754
imp 1755 76
imp 1756 76
imp 1757 920
spec 1758 1 401
imp 1756 872
spec 148 17 401
spec 1760 1 1761
mp 103 1762 401
subst 849 166 5 1573 1763
mp 1526 401 1764
intro 1765
mp 1484 1759 1766
mp 1488 1752 1767
subst 1750 166 5 1573 1768
mp 1746 401 1769
intro 1770
gen 1771
mp 169 1556 1772
intro 1773
dne 1774
mp 1724 401 1775
intro 1776
= 8 227
imp 1778 76
all 1779
imp 1780 76
spec 84 6 401
subst 1781 0 1 1510 1782
mp 1724 401 1783
intro 1784
mp 165 1777 1785
intro 1786
dne 1787
intro 1788
gen 1789
intro 1790
gen 1791
mp 1728 1742 1792
mp 180 1719 1793
intro 1794
= 166 0
imp 1796 76
= 6 166
imp 1798 76
all 1799
imp 1800 76
imp 1797 1801
imp 171 1802
all 1803
imp 321 76
= 0 166
imp 1806 76
all 1807
imp 1808 76
imp 1805 1809
ind 171
mp 321 401 557
intro 1812
dne 1813
intro 1814
mp 1810 1811 1815
= 166 166
spec 1799 1 401
refl 166
law 1819
mp 1817 1818 1820
intro 1821
intro 1822
intro 1823
gen 1824
mp 1804 1816 1825
mp 172 1795 1826
intro 1827
mp 159 1538 401
spec 92 1 401
spec 91 5 1830
subst 1570 5 1 401 1572
mp 798 1831 1832
mp 177 1829 1833
mp 1521 1522 1834
intro 1835
intro 1836
gen 1837
gen 1838
mp 163 1828 1839
intro 1840
nz 1
law 1842
+ 5 166
= 1844 1614
+ 1 6
= 1846 1612
= 6 0
imp 1847 1848
+ 1 141
= 1850 13
= 141 5
imp 1851 1852
all 1853
spec 46 166 401
spec 1854 0 1855
spec 1849 5 1856
+ 17 6
= 1858 1
+ 141 5
= 1860 1
= 1 1692
add0 5
law 1863
refl 1614
law 1865
subst 1862 1614 5 1864 1866
subst 1861 5 1614 1867 401
+ 189 13
= 1 1860
+ 189 17
+ 1871 5
= 1872 1
+ 189 18
= 1874 190
= 25 42
spec 15 5 401
spec 1876 1 1877
refl 1642
law 1879
subst 1875 8 13 1878 1880
+ 1871 1
+ 189 25
= 1882 1883
spec 1644 5 1645
spec 1884 1 1885
subst 1873 1642 1869 1881 1886
= 1860 13
= 141 1
spec 1876 189 1877
+ 17 189
= 1 1891
= 1891 1
s 1692
= 1894 166
refl 1615
law 1896
subst 1895 1614 5 1864 1897
addS 5 0
law 1899
subst 1893 1615 6 1898 1900
refl 1609
law 1902
subst 1892 1609 6 1901 1903
subst 1889 1609 1581 1890 1904
refl 7
law 1906
subst 1888 6 1581 1905 1907
subst 1861 1641 1869 1887 1908
subst 1870 7 1869 1909 1907
+ 5 190
+ 17 1581
= 1912 1
+ 17 190
= 1914 1883
+ 94 8
+ 5 95
= 1916 1917
all 1918
spec 34 5 401
spec 1919 189 1920
spec 1915 1 1921
subst 1913 1642 1869 1881 1922
= 1858 25
refl 1844
law 1925
subst 1924 166 190 1628 1926
subst 1859 1911 1869 1923 1927
subst 1859 1869 7 1910 1928
subst 1859 7 1614 1868 1929
mp 1845 1857 1930
mp 1796 1843 1931
mp 76 401 1932
intro 1933
gen 1934
mp 152 401 1935
intro 1936
dne 1937
intro 1938
gen 1939
mp 155 1841 1940
intro 1941
spec 909 1 401
+ 227 5
= 1944 166
= 1 117
refl 25
law 1947
subst 1946 25 5 401 1948
subst 1570 5 25 1949 1572
= 1944 1
+ 189 42
s 25
s 117
= 1 1954
= 1954 1
+ 42 189
+ 5 94
+ 1958 189
= 1959 1
+ 1 1871
= 1911 1642
spec 34 1 401
spec 33 189 1963
spec 1962 17 1964
+ 1 1891
+ 5 1651
= 1967 8
= 95 1574
spec 15 17 401
spec 1969 189 1970
refl 1966
law 1972
subst 1968 1891 1871 1971 1973
+ 1958 1
= 1975 1917
spec 23 1 401
spec 22 17 1977
spec 1976 189 1978
subst 1960 1966 1961 1974 1979
subst 1960 1961 1952 1965 1980
s 42
= 1 1959
+ 42 0
s 1984
+ 1958 0
s 1986
= 1987 166
add0 42
law 1989
refl 1985
law 1991
subst 1988 1984 42 1990 1992
addS 42 0
law 1994
subst 1960 1985 1982 1993 1995
refl 1957
law 1997
subst 1983 1957 1982 1996 1998
= 1954 166
spec 1969 1 1970
refl 1953
law 2002
subst 2000 25 42 2001 2003
subst 1956 1982 1957 1999 2004
subst 1956 1957 1952 1981 2005
subst 1955 1953 1952 2006 2003
+ 1634 5
= 2008 1
+ 189 117
= 2010 190
refl 1883
law 2012
subst 2011 25 42 2001 2013
= 1635 1584
spec 1644 17 1645
spec 2015 1 2016
subst 2009 1883 1952 2014 2017
= 1944 13
= 227 1
= 1 1651
= 1651 1
= 1657 166
refl 1894
law 2024
subst 2023 1692 17 1694 2025
addS 17 0
law 2027
subst 2022 1894 141 2026 2028
refl 1891
law 2030
subst 2021 1891 141 2029 2031
subst 2020 1891 1871 1971 2032
refl 142
law 2034
subst 2019 141 1871 2033 2035
subst 1951 1882 1952 2018 2036
subst 1951 1952 1953 2007 2037
subst 1945 25 5 1950 2038
mp 143 1943 2039
intro 2040
mp 911 401 2041
intro 2042
gen 2043
mp 89 401 2044
intro 2045
dne 2046
intro 2047
gen 2048
gen 2049
mp 149 1942 2050
intro 2051
= 626 128
imp 2053 76
all 2054
imp 2055 76
* 610 109
+ 2057 1
= 2058 625
imp 2059 76
all 2060
imp 2061 76
* 5 94
* 109 1
+ 2063 2064
+ 625 2065
= 2066 128
spec 2060 2065 401
* 17 109
+ 2069 57
+ 2057 2070
= 2071 1079
+ 206 5
+ 610 17
= 1 2074
refl 2073
law 2076
subst 2075 2073 109 401 2077
subst 1044 109 2073 2078 1046
* 2074 5
+ 2069 2080
+ 2057 2081
* 2074 1
= 2082 2083
= 1 1585
refl 95
law 2086
subst 2085 95 17 401 2087
subst 516 17 95 2088 518
= 2082 1
* 94 206
+ 2063 2091
+ 1108 2092
+ 57 2093
* 2073 95
* 2074 1585
= 1 2096
= 2096 1
+ 5 206
* 2099 1574
+ 17 610
+ 5 109
* 2101 2102
= 2103 1
+ 57 2063
+ 1108 2091
+ 2105 2106
* 5 17
+ 2108 2069
* 5 610
* 109 610
+ 2110 2111
+ 2109 2112
= 2113 1
+ 2063 2106
+ 57 2115
+ 2069 2112
+ 2108 2117
+ 2108 1
= 2118 2119
+ 2110 1
+ 2069 2121
+ 2069 1
+ 2110 2123
= 2122 2124
+ 2091 8
+ 2091 1
+ 5 2127
= 2126 2128
all 2129
spec 34 2063 401
spec 2130 1108 2131
spec 2125 2091 2132
refl 2116
law 2134
subst 2120 2115 2093 2133 2135
+ 2109 1
+ 2108 2123
= 2137 2138
* 17 94
+ 2140 5
+ 2141 1
+ 2140 8
= 2142 2143
all 2144
spec 23 57 401
spec 2145 2063 2146
spec 2139 2106 2147
subst 2114 2116 2094 2136 2148
* 5 1574
* 206 1574
+ 2150 2151
* 17 2102
* 610 2102
+ 2153 2154
= 2155 1
+ 2105 2151
+ 2109 2154
= 2158 2137
= 2154 1
* 206 1
+ 2161 625
+ 651 2057
= 2163 1
+ 1108 625
+ 2110 2057
= 2166 2121
* 610 1
* 1 610
= 2168 2169
spec 59 206 401
spec 2170 94 2171
refl 2165
law 2173
subst 2167 625 2091 2172 2174
+ 1 2057
= 2163 2176
spec 2170 1 2171
refl 2162
law 2179
subst 2177 2161 1108 2178 2180
subst 2164 2165 2106 2175 2181
* 610 8
+ 651 2168
= 2183 2184
* 636 8
* 636 1
+ 680 2187
= 2186 2188
all 2189
spec 67 206 401
spec 2190 1 2191
spec 2185 94 2192
subst 2160 2162 2106 2182 2193
refl 2157
law 2195
subst 2159 2151 2106 2194 2196
+ 1 2154
= 2155 2198
= 2153 1
+ 52 2063
+ 62 2069
+ 1 2069
= 2202 2203
* 1 17
= 63 2205
spec 59 5 401
spec 2206 1 2207
refl 2201
law 2209
subst 2204 52 57 2208 2210
* 94 8
* 94 1
+ 130 2213
= 2212 2214
all 2215
spec 67 5 401
spec 2216 1 2217
spec 65 94 2218
subst 2200 2201 2105 2211 2219
refl 2152
law 2221
subst 2199 2150 2105 2220 2222
subst 2156 2157 2107 2197 2223
* 2101 1
+ 63 2168
= 2225 2226
* 117 1
+ 2213 52
= 2228 2229
all 2230
spec 73 5 401
spec 2231 206 2232
spec 2227 1574 2233
subst 2104 2152 2107 2224 2234
subst 2104 2107 2094 2149 2235
* 2099 95
* 2101 1585
= 2238 2225
refl 2237
law 2240
subst 2239 95 1574 1590 2241
* 1 1585
= 2096 2243
+ 1 610
= 894 2245
spec 15 206 401
spec 2246 5 2247
refl 2095
law 2249
subst 2244 2073 2099 2248 2250
subst 2098 2237 2100 2242 2251
subst 2098 2100 2094 2236 2252
subst 2097 2095 2094 2253 2250
+ 1108 2063
+ 57 2255
+ 2091 2256
+ 2110 2069
+ 2108 2258
+ 2111 2259
= 2260 1
+ 2091 2255
+ 57 2262
+ 2111 2258
+ 2108 2264
= 2265 2119
= 2264 1
+ 2091 2063
+ 1108 2268
+ 2111 2069
+ 2110 2270
= 2271 2121
+ 2111 1
+ 1 2111
= 2273 2274
spec 15 2091 401
spec 2275 2063 2276
refl 2269
law 2278
subst 2272 2268 2092 2277 2279
+ 2111 2121
+ 2110 2273
= 2281 2282
* 206 636
+ 2284 8
+ 2284 1
+ 5 2286
= 2285 2287
all 2288
spec 34 2091 401
spec 2289 1108 2290
spec 2283 2063 2291
subst 2267 2269 2093 2280 2292
refl 2263
law 2294
subst 2266 2262 2093 2293 2295
+ 2111 2119
+ 2108 2273
= 2297 2298
spec 2289 57 2290
spec 2299 2255 2300
subst 2261 2263 2094 2296 2301
* 2073 1
+ 2063 2303
+ 2091 2304
+ 2111 2081
= 2306 2273
= 2081 1
+ 57 1108
+ 2063 2309
+ 2108 2110
+ 2069 2311
= 2312 1
+ 2063 1108
+ 57 2314
+ 2069 2110
+ 2108 2316
= 2317 2119
= 2123 2203
spec 15 2063 401
spec 2319 1108 2320
refl 2315
law 2322
subst 2318 2314 2255 2321 2323
+ 2069 2119
= 2325 2138
spec 2130 57 2131
spec 2326 1108 2327
subst 2313 2315 2256 2324 2328
= 2081 2123
= 2080 1
* 2099 1
* 2101 5
= 2333 1
+ 52 2161
+ 62 651
= 2336 1
+ 57 2161
+ 2108 651
= 2339 2119
refl 2338
law 2341
subst 2340 2161 1108 2178 2342
+ 1 651
= 2336 2344
refl 2335
law 2346
subst 2345 52 57 2208 2347
subst 2337 2338 2309 2343 2348
spec 2227 1 2233
subst 2334 2335 2309 2349 2350
= 2080 57
refl 2303
law 2353
subst 2352 2073 2099 2248 2354
subst 2331 2332 2309 2351 2355
refl 2304
law 2357
subst 2330 2303 2309 2356 2358
subst 2308 2310 2256 2329 2359
refl 2305
law 2361
subst 2307 2304 2256 2360 2362
+ 1 2081
= 2082 2364
+ 625 2304
refl 2366
law 2367
subst 2365 625 2091 2172 2368
subst 2090 2305 2257 2363 2369
subst 2090 2257 2094 2302 2370
subst 2090 2094 2095 2254 2371
subst 2084 95 17 2089 2372
subst 2072 2073 109 2079 2373
mp 2067 2068 2374
intro 2375
mp 2062 401 2376
intro 2377
gen 2378
mp 98 401 2379
intro 2380
dne 2381
mp 2056 401 2382
intro 2383
gen 2384
mp 113 401 2385
intro 2386
dne 2387
intro 2388
intro 2389
gen 2390
gen 2391
gen 2392
gen 2393
mp 140 2052 2394
intro 2395
+ 206 94
+ 2397 1
= 2398 115
imp 2399 76
all 2400
imp 2401 76
+ 610 109
+ 2403 1
= 2404 2397
imp 2405 76
all 2406
imp 2407 76
+ 2397 8
= 2409 115
spec 2406 8 401
+ 2403 18
= 2412 1574
+ 2074 1
= 2412 2414
= 2412 1
+ 94 206
+ 5 2417
+ 1 2418
+ 2073 95
+ 2074 1585
= 1 2421
= 2421 1
+ 2099 1574
+ 2101 2102
= 2425 1
+ 1 2417
+ 5 2427
spec 1919 1 1920
spec 32 2417 2429
+ 206 1574
+ 5 2431
+ 610 2102
+ 17 2433
= 2434 25
= 2433 1
+ 1 2397
+ 5 2403
= 2438 8
spec 2246 94 2247
refl 2437
law 2441
subst 2439 2397 2417 2440 2442
+ 610 8
+ 5 894
= 2444 2445
+ 636 8
+ 636 1
+ 5 2448
= 2447 2449
all 2450
spec 34 206 401
spec 2451 1 2452
spec 2446 94 2453
subst 2436 2437 2427 2443 2454
refl 2432
law 2456
subst 2435 2431 2427 2455 2457
+ 2101 1
+ 17 894
= 2459 2460
+ 117 1
= 2462 1916
all 2463
spec 23 5 401
spec 2464 206 2465
spec 2461 1574 2466
subst 2426 2432 2428 2458 2467
subst 2426 2428 2419 2430 2468
+ 2099 95
+ 2101 1585
= 2471 2459
refl 2470
law 2473
subst 2472 95 1574 1590 2474
+ 1 1585
= 2421 2476
refl 2420
law 2478
subst 2477 2073 2099 2248 2479
subst 2423 2470 2424 2475 2480
subst 2423 2424 2419 2469 2481
subst 2422 2420 2419 2482 2479
+ 2417 13
+ 109 610
+ 5 17
+ 2485 2486
= 2487 1
+ 1 2099
+ 94 2489
+ 5 2101
+ 109 2491
= 2492 1
+ 94 2099
+ 1 2494
+ 109 2101
+ 5 2496
= 2497 8
+ 109 25
+ 17 110
= 2499 2500
spec 1600 5 1601
spec 2501 206 2502
refl 2495
law 2504
subst 2498 2494 2418 2503 2505
+ 109 8
+ 5 110
= 2507 2508
spec 1600 1 1601
spec 2509 2099 2510
subst 2493 2495 2419 2506 2511
+ 206 13
+ 94 2513
+ 610 2486
+ 109 2515
= 2516 110
= 2515 1
+ 1 2073
+ 5 2074
= 2520 8
refl 2519
law 2522
subst 2521 2073 2099 2248 2523
spec 2446 5 2453
subst 2518 2519 2489 2524 2525
refl 2514
law 2527
subst 2517 2513 2489 2526 2528
+ 2485 1
+ 109 894
= 2530 2531
+ 2073 1
= 2533 1597
all 2534
spec 23 94 401
spec 2535 206 2536
spec 2532 13 2537
subst 2488 2514 2490 2529 2538
subst 2488 2490 2419 2512 2539
+ 2417 8
+ 2485 18
= 2542 2530
refl 2541
law 2544
subst 2543 8 13 1878 2545
+ 1 18
= 2412 2547
refl 2409
law 2549
subst 2548 2397 2417 2440 2550
subst 2416 2541 2484 2546 2551
subst 2416 2484 2419 2540 2552
subst 2416 2419 2420 2483 2553
subst 2415 95 17 2089 2554
subst 2413 2073 109 2079 2555
mp 2410 2411 2556
intro 2557
mp 2408 401 2558
intro 2559
gen 2560
mp 98 401 2561
intro 2562
dne 2563
mp 2402 401 2564
intro 2565
gen 2566
mp 113 401 2567
intro 2568
dne 2569
intro 2570
intro 2571
gen 2572
gen 2573
gen 2574
gen 2575
mp 127 2396 2576
intro 2577
= 110 17
imp 2579 76
all 2580
imp 2581 76
= 2507 17
spec 891 8 401
+ 206 18
= 2585 1
= 2585 13
= 1 109
+ 206 17
= 1 2589
refl 1585
law 2591
subst 2590 1585 94 401 2592
refl 94
law 2594
subst 2588 94 1585 2593 2595
+ 1 2102
+ 1585 1
+ 2589 5
= 1 2599
= 2599 1
+ 2102 1
+ 17 206
+ 2603 5
= 2604 1
+ 5 1031
spec 32 109 2429
+ 17 2073
= 2608 25
= 889 1034
spec 15 109 401
spec 2610 1 2611
refl 2508
law 2613
subst 2609 110 1031 2612 2614
+ 2603 1
+ 17 889
= 2616 2617
spec 2464 109 2465
spec 2618 1 2619
subst 2605 2508 2606 2615 2620
subst 2605 2606 2597 2607 2621
= 2599 13
spec 2610 5 2611
refl 2598
law 2625
subst 2623 1585 2102 2624 2626
subst 2601 2602 2597 2622 2627
subst 2600 2598 2597 2628 2626
+ 109 13
+ 206 2486
= 2631 1
+ 5 2589
= 2633 8
refl 2476
law 2635
subst 2634 1585 2102 2624 2636
all 2446
spec 34 109 401
spec 2638 1 2639
spec 1599 5 2640
subst 2632 2476 2597 2637 2641
= 2585 889
refl 2507
law 2644
subst 2643 8 13 1878 2645
subst 2586 2630 2597 2642 2646
subst 2586 2597 2598 2629 2647
subst 2587 1585 94 2596 2648
subst 2586 95 17 2089 2649
mp 2583 2584 2650
intro 2651
mp 893 401 2652
intro 2653
gen 2654
mp 98 401 2655
intro 2656
dne 2657
mp 2582 401 2658
intro 2659
gen 2660
mp 98 401 2661
intro 2662
dne 2663
intro 2664
intro 2665
gen 2666
gen 2667
gen 2668
mp 108 2578 2669
intro 2670
= 1614 1
spec 88 0 401
= 1692 1
subst 2674 5 1 401 1864
mp 2672 2673 2675
intro 2676
intro 2677
gen 2678
gen 2679
mp 93 2671 2680
intro 2681
spec 82 1 401
spec 3 1 401
mp 3 2683 2684
intro 2685
gen 2686
mp 85 2682 2687
intro 2688
= 1612 1
spec 77 0 401
mp 2690 2691 1618
intro 2692
gen 2693
mp 80 2689 2694
intro 2695
+ 94 17
* 2697 5
= 2698 1
* 1 18
* 5 2697
= 2701 1
+ 2205 57
+ 2063 2108
= 2704 1
+ 63 57
+ 130 2108
= 2707 287
spec 59 1 401
spec 58 5 2709
refl 2706
law 2711
subst 2708 57 52 2710 2712
+ 1 2108
= 2704 2714
spec 58 17 2709
refl 2703
law 2717
subst 2715 2205 63 2716 2718
subst 2705 2706 70 2713 2719
* 5 95
+ 2063 52
= 2721 2722
spec 67 1 401
spec 66 17 2724
spec 2723 5 2725
subst 2702 2703 70 2720 2726
* 2697 1
* 1 2697
= 2728 2729
spec 59 18 401
spec 2730 1 2731
subst 2699 2700 70 2727 2732
gen 2733
gen 2734
gen 2735
mp 74 2696 2736
intro 2737
* 17 1844
* 17 166
+ 62 2740
= 2739 2741
imp 65 2742
all 2743
* 5 1612
* 5 0
+ 52 2746
= 2745 2747
ind 65
* 17 1614
= 2750 1
= 62 1
+ 52 0
+ 62 0
= 2754 309
* 17 0
= 1 2756
mul0 5
law 2758
refl 2746
law 2760
subst 2757 2746 0 2759 2761
refl 2753
law 2763
subst 2755 0 2746 2762 2764
= 1 2754
add0 52
law 2767
subst 2766 2753 52 2768 2764
subst 2752 2753 2747 2765 2769
= 2750 63
refl 2745
law 2772
subst 2771 1612 1 1618 2773
subst 2751 52 2747 2770 2774
mp 2748 2749 2775
* 94 1858
= 2777 1
* 17 9
s 18
* 94 2780
= 2781 1
+ 61 17
* 94 18
+ 2784 94
= 2785 1
+ 64 17
+ 273 130
+ 2788 94
= 2789 1
+ 63 17
+ 62 2791
+ 130 94
+ 273 2793
= 2794 274
* 94 6
= 1 2796
mulS 17 1
law 2798
refl 2740
law 2800
subst 2797 2740 2791 2799 2801
refl 2792
law 2803
subst 2795 2791 2740 2802 2804
+ 2788 1
+ 273 287
= 2806 2807
+ 605 1
+ 233 8
= 2809 2810
all 2811
spec 23 62 401
spec 2812 63 2813
spec 2808 17 2814
subst 2790 2792 2741 2805 2815
= 2785 1574
refl 2783
law 2818
subst 2817 61 64 401 2819
subst 2786 2787 2741 2816 2820
mulS 17 8
law 2822
subst 2782 2783 2741 2821 2823
= 2777 2213
addS 5 1
law 2826
refl 2739
law 2828
subst 2825 1844 9 2827 2829
subst 2778 2779 2741 2824 2830
intro 2831
gen 2832
mp 2744 2776 2833
gen 2834
gen 2835
mp 68 2738 2836
intro 2837
* 5 166
* 166 5
= 2839 2840
imp 58 2841
all 2842
= 443 48
ind 58
= 2746 1
* 0 5
= 1 2847
spec 49 1 401
refl 48
law 2850
subst 2848 48 0 2849 2851
mul0 1
law 2853
subst 2846 0 48 2852 2854
mp 2844 2845 2855
* 17 6
= 2857 1
+ 52 5
+ 62 17
= 2860 1
+ 57 5
* 6 17
= 1 2863
spec 55 1 401
spec 54 5 2865
refl 2840
law 2867
subst 2864 2840 2862 2866 2868
= 2860 42
refl 2859
law 2871
subst 2870 52 57 401 2872
subst 2861 2862 2840 2869 2873
mulS 5 1
law 2875
subst 2858 2859 2840 2874 2876
intro 2877
gen 2878
mp 2843 2856 2879
gen 2880
mp 60 2838 2881
intro 2882
* 6 166
+ 2839 166
= 2884 2885
imp 54 2886
all 2887
* 166 0
+ 443 0
= 2889 2890
ind 54
* 6 0
= 2893 1
+ 2746 0
= 1 2895
add0 443
law 2897
refl 2890
law 2899
subst 2896 2890 443 2898 2900
= 1 2746
refl 443
law 2903
subst 2902 443 0 2854 2904
subst 477 443 2890 2901 2905
mul0 166
law 2907
subst 2894 0 2890 2906 2908
mp 2891 2892 2909
* 141 6
= 2911 1
+ 51 6
+ 928 141
= 2914 1
+ 53 6
+ 62 5
+ 2917 141
= 2918 1
+ 53 5
s 2920
+ 2917 17
s 2922
= 2923 1
+ 2859 1
s 2925
+ 2860 5
s 2927
= 2928 1
+ 2859 166
+ 2860 6
= 2931 1846
= 1 2857
refl 2839
law 2934
subst 2933 2839 2859 2876 2935
refl 2930
law 2937
subst 2932 2859 2839 2936 2938
= 1 2931
addS 2859 1
law 2941
subst 2940 2930 2926 2942 2938
subst 2929 2930 2885 2939 2943
= 2923 166
+ 2917 1
+ 309 5
= 2946 2947
+ 273 5
+ 2949 1
+ 274 5
= 2950 2951
all 2952
spec 29 52 401
spec 2953 1 2954
spec 2948 5 2955
refl 2921
law 2957
subst 2945 2920 2925 2956 2958
subst 2924 2926 2885 2944 2959
addS 53 5
law 2961
subst 2919 2921 2885 2960 2962
= 2914 1850
refl 2913
law 2965
subst 2964 51 53 401 2966
subst 2915 2916 2885 2963 2967
mulS 6 1
law 2969
subst 2912 2913 2885 2968 2970
intro 2971
gen 2972
mp 2888 2910 2973
gen 2974
mp 56 2883 2975
intro 2976
* 0 166
= 2978 0
imp 49 2979
all 2980
* 0 0
= 2982 0
ind 49
mul0 0
law 2985
mp 2983 2984 2986
* 0 6
= 2988 1
+ 48 0
+ 2847 0
= 2991 1
add0 48
law 2993
subst 2992 48 0 401 2994
mulS 0 1
law 2996
subst 2989 2990 0 2995 2997
intro 2998
gen 2999
mp 2981 2987 3000
mp 50 2977 3001
intro 3002
= 95 25
imp 3004 599
= 110 8
= 109 5
imp 3006 3007
all 3008
spec 40 17 401
spec 3009 5 3010
spec 3005 1 3011
= 117 1
= 1958 1
spec 14 5 1607
subst 3014 13 8 3015 401
subst 3013 42 8 3016 2001
mp 36 3012 3017
intro 3018
gen 3019
gen 3020
gen 3021
mp 47 3003 3022
intro 3023
+ 17 166
= 3025 1844
imp 3026 37
imp 38 3027
all 3028
= 1614 1612
imp 3030 86
ind 38
subst 2674 1612 1 1618 401
subst 250 1614 1 3033 1867
intro 3034
mp 3031 3032 3035
= 1953 9
inj 25 8
law 3038
+ 94 6
= 3040 1
subst 3041 1844 9 2827 401
= 1 3040
addS 17 1
law 3044
refl 3025
law 3046
subst 3043 3025 1953 3045 3047
subst 1956 3025 9 3042 3048
mp 3037 3039 3049
mp 36 401 3050
intro 3051
intro 3052
gen 3053
mp 3029 3036 3054
gen 3055
gen 3056
mp 41 3024 3057
intro 3058
+ 94 18
= 3060 1
+ 2697 5
= 3062 1
+ 2486 1
+ 17 94
+ 3065 1
+ 17 95
= 3066 3067
spec 2464 17 2465
spec 3068 1 3069
= 3062 13
spec 1969 5 1970
refl 19
law 3073
subst 3071 18 2486 3072 3074
subst 3063 3064 31 3070 3075
= 1 3062
+ 2697 1
+ 94 25
= 3078 3079
= 2598 2507
all 3081
spec 23 17 401
spec 3082 5 3083
spec 3080 1 3084
subst 3077 19 20 3085 3074
subst 3061 19 31 3076 3086
gen 3087
gen 3088
gen 3089
mp 35 3059 3090
intro 3091
+ 17 13
+ 117 17
= 1 3094
spec 3082 1 3083
spec 2463 5 3096
refl 26
law 3098
subst 3095 26 3093 3097 3099
= 3060 95
refl 20
law 3102
subst 3101 8 13 1878 3103
subst 3061 3093 26 3100 3104
subst 3063 20 26 3105 3085
gen 3106
gen 3107
gen 3108
mp 30 3092 3109
intro 3110
+ 18 166
+ 17 1844
= 3112 3113
imp 21 3114
all 3115
+ 8 0
+ 5 1612
= 3117 3118
ind 21
+ 18 0
= 3121 1
= 18 25
= 1 1614
refl 1612
law 3125
subst 3124 1612 1 1618 3126
refl 8
law 3128
subst 3123 1 1612 3127 3129
add0 8
law 3131
subst 3122 8 3118 3130 3132
mp 3119 3120 3133
+ 2697 6
= 3135 1
s 19
s 3062
= 3138 1
s 20
s 3060
= 3141 1
+ 17 9
+ 94 2780
= 3144 95
= 1 1858
subst 3146 1844 9 2827 1926
refl 3143
law 3148
subst 3145 9 1844 3147 3149
= 1 3144
addS 17 8
law 3152
subst 3151 3143 3140 3153 3149
subst 3142 3143 3113 3150 3154
= 3138 166
refl 3137
law 3157
subst 3156 19 20 401 3158
subst 3139 3140 3113 3155 3159
addS 18 1
law 3161
subst 3136 3137 3113 3160 3162
intro 3163
gen 3164
mp 3116 3134 3165
gen 3166
gen 3167
mp 24 3111 3168
intro 3169
+ 166 5
= 1844 3171
imp 14 3172
all 3173
= 1612 2
ind 14
+ 0 5
= 1 3177
refl 2
law 3179
subst 3178 2 1 2684 3180
subst 2672 1 2 3181 1618
mp 3175 3176 3182
= 2780 1
s 13
+ 6 17
= 1 3186
spec 11 1 401
spec 10 5 3188
refl 3171
law 3190
subst 3187 3171 3185 3189 3191
= 2780 166
refl 9
law 3194
subst 3193 8 13 401 3195
subst 3184 3185 3171 3192 3196
subst 1859 9 3171 3197 2827
intro 3198
gen 3199
mp 3174 3183 3200
gen 3201
mp 16 3170 3202
intro 3203
+ 6 166
s 1844
= 3205 3206
imp 10 3207
all 3208
+ 166 0
= 3210 1613
ind 10
+ 6 0
= 3213 1
subst 1798 1 1612 3127 1820
add0 166
law 3216
subst 3214 166 1613 3215 3217
mp 3211 3212 3218
+ 141 6
= 3220 1
s 7
s 1860
= 3223 1
s 9
s 2780
= 3226 166
refl 3225
law 3228
subst 3227 9 1844 3147 3229
= 3223 166
refl 3222
law 3232
subst 3231 7 9 401 3233
subst 3224 3225 3206 3230 3234
addS 6 1
law 3236
subst 3221 3222 3206 3235 3237
intro 3238
gen 3239
mp 3209 3219 3240
gen 3241
mp 12 3204 3242
intro 3243
+ 0 166
= 3245 166
imp 3 3246
all 3247
+ 0 0
= 3249 0
ind 3
add0 0
law 3252
mp 3250 3251 3253
+ 0 6
= 3255 1
s 2
s 3177
= 3258 166
refl 3257
law 3260
subst 3259 2 1 401 3261
addS 0 1
law 3263
subst 3256 3257 166 3262 3264
intro 3265
gen 3266
mp 3248 3254 3267
mp 4 3244 3268"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ 0)))))) → (n0 = 0))) :=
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
