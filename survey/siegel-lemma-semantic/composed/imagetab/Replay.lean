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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
= 32 14
imp 82 10
all 83
imp 84 10
= 32 4
imp 86 10
all 87
imp 88 10
z
s 90
+ 91 2
v n5
* 91 93
s 94
= 92 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 90
= 26 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
v n10
s 109
+ 110 2
v n15
s 112
* 113 93
s 114
= 111 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 109
= 26 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
+ 5 2
v n19
= 129 130
imp 131 10
all 132
imp 133 10
v n11
* 5 135
s 136
= 3 137
imp 138 10
all 139
imp 140 10
v n12
* 2 137
+ 143 0
= 142 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 141 149
imp 150 10
v n9
* 5 152
s 153
= 25 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 14
= 109 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
s 5
* 168 152
s 169
= 32 170
imp 171 10
all 172
imp 173 10
* 2 170
+ 175 6
= 109 176
imp 177 10
all 178
imp 179 10
imp 180 10
imp 174 181
imp 182 10
v n17
s 184
= 3 185
imp 186 10
all 187
imp 188 10
v n16
s 190
* 191 6
+ 192 14
= 2 193
imp 194 10
imp 189 195
imp 196 10
imp 183 197
imp 167 198
imp 151 199
imp 134 200
all 201
all 202
all 203
all 204
imp 205 10
imp 128 206
imp 207 10
imp 208 10
imp 108 209
imp 210 10
v n18
= 25 212
imp 213 10
all 214
imp 215 10
* 24 93
s 217
= 32 218
imp 219 10
all 220
imp 221 10
* 2 218
+ 223 6
= 26 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 222 229
imp 230 10
* 91 6
s 232
= 92 233
imp 234 10
all 235
imp 236 10
* 2 233
+ 238 90
= 14 239
imp 240 10
all 241
imp 242 10
imp 243 10
imp 237 244
imp 245 10
s 130
* 247 6
s 248
= 3 249
imp 250 10
all 251
imp 252 10
* 2 249
+ 254 0
= 14 255
imp 256 10
all 257
imp 258 10
imp 259 10
imp 253 260
imp 261 10
v n20
= 32 263
imp 264 10
all 265
imp 266 10
* 1 4
s 268
= 25 269
imp 270 10
all 271
imp 272 10
* 2 269
+ 274 14
= 93 275
imp 276 10
all 277
imp 278 10
imp 279 10
imp 273 280
imp 281 10
v n26
* 135 283
+ 284 33
s 285
v n30
* 286 287
s 288
= 129 289
imp 290 10
all 291
imp 292 10
v n31
* 2 289
+ 295 4
= 294 296
imp 297 10
all 298
imp 299 10
imp 300 10
imp 293 301
imp 302 10
v n28
* 286 304
s 305
= 3 306
imp 307 10
all 308
imp 309 10
v n29
* 2 306
+ 312 0
= 311 313
imp 314 10
all 315
imp 316 10
imp 317 10
imp 310 318
imp 319 10
s 33
* 321 212
s 322
= 25 323
imp 324 10
all 325
imp 326 10
* 2 323
+ 328 14
= 130 329
imp 330 10
all 331
imp 332 10
imp 333 10
imp 327 334
imp 335 10
+ 14 2
v n24
= 337 338
imp 339 10
all 340
imp 341 10
+ 6 2
v n23
= 343 344
imp 342 345
+ 338 2
= 347 14
imp 348 10
all 349
imp 350 10
= 2 90
imp 351 352
imp 353 10
imp 346 354
imp 355 10
* 0 6
* 14 2
+ 357 358
= 4 359
imp 360 10
imp 356 361
imp 362 10
imp 363 10
imp 336 364
imp 365 10
imp 366 10
imp 320 367
imp 368 10
imp 369 10
imp 303 370
imp 371 10
imp 372 10
all 373
imp 374 10
imp 375 10
all 376
imp 377 10
imp 378 10
all 379
imp 380 10
imp 381 10
all 382
imp 383 10
+ 14 6
s 385
+ 386 2
s 1
* 388 4
s 389
= 387 390
imp 391 10
all 392
imp 393 10
* 2 390
+ 395 385
= 93 396
imp 397 10
all 398
imp 399 10
imp 400 10
imp 394 401
imp 402 10
imp 403 10
imp 384 404
imp 405 10
imp 406 10
imp 282 407
imp 408 10
imp 409 10
all 410
imp 411 10
imp 412 10
all 413
imp 414 10
imp 267 415
all 416
imp 417 10
imp 262 418
imp 419 10
imp 420 10
imp 246 421
imp 422 10
imp 423 10
all 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 231 429
imp 216 430
all 431
all 432
s 152
+ 434 2
s 192
= 435 436
imp 437 10
all 438
imp 439 10
* 2 436
+ 441 152
= 14 442
imp 443 10
all 444
imp 445 10
imp 446 10
imp 440 447
imp 448 10
= 129 263
imp 450 10
all 451
imp 452 10
* 5 33
s 454
= 3 455
imp 456 10
all 457
imp 458 10
* 2 455
+ 460 0
= 40 461
imp 462 10
all 463
imp 464 10
imp 465 10
imp 459 466
imp 467 10
* 5 93
s 469
= 25 470
imp 471 10
all 472
imp 473 10
* 2 470
+ 475 14
= 26 476
imp 477 10
all 478
imp 479 10
imp 480 10
imp 474 481
imp 482 10
* 168 93
s 484
= 32 485
imp 486 10
all 487
imp 488 10
* 2 485
+ 490 6
= 26 491
imp 492 10
all 493
imp 494 10
imp 495 10
imp 489 496
imp 497 10
* 130 212
* 499 184
s 500
= 3 501
imp 502 10
all 503
imp 504 10
* 212 184
* 506 190
s 507
* 508 6
+ 509 14
= 2 510
imp 511 10
imp 505 512
imp 513 10
imp 498 514
imp 483 515
imp 468 516
imp 453 517
all 518
all 519
all 520
all 521
imp 522 10
imp 449 523
imp 524 10
imp 525 10
imp 246 526
imp 527 10
imp 528 10
imp 433 529
imp 530 10
imp 531 10
imp 211 532
imp 533 10
imp 534 10
all 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
imp 543 10
all 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 549 10
all 550
imp 551 10
imp 552 10
all 553
imp 554 10
imp 555 10
all 556
imp 557 10
imp 558 10
imp 89 559
imp 560 10
imp 561 10
all 562
imp 563 10
imp 85 564
all 565
= 25 93
imp 567 10
all 568
imp 569 10
= 32 26
imp 571 10
all 572
imp 573 10
* 185 93
s 575
= 111 576
imp 577 10
all 578
imp 579 10
* 2 576
+ 581 109
= 26 582
imp 583 10
all 584
imp 585 10
imp 586 10
imp 580 587
imp 588 10
v n21
= 129 590
imp 591 10
all 592
imp 593 10
= 3 247
imp 595 10
all 596
imp 597 10
s 212
* 599 6
+ 600 14
= 2 601
imp 602 10
imp 598 603
imp 604 10
imp 183 605
imp 167 606
imp 151 607
imp 594 608
all 609
all 610
all 611
all 612
imp 613 10
imp 589 614
imp 615 10
imp 616 10
imp 108 617
imp 618 10
= 25 263
imp 620 10
all 621
imp 622 10
s 590
* 624 6
s 625
= 3 626
imp 627 10
all 628
imp 629 10
* 2 626
+ 631 0
= 14 632
imp 633 10
all 634
imp 635 10
imp 636 10
imp 630 637
imp 638 10
v n22
= 32 640
imp 641 10
all 642
imp 643 10
* 135 304
+ 645 33
s 646
v n32
* 647 648
s 649
= 129 650
imp 651 10
all 652
imp 653 10
v n33
* 2 650
+ 656 4
= 655 657
imp 658 10
all 659
imp 660 10
imp 661 10
imp 654 662
imp 663 10
* 647 287
s 665
= 3 666
imp 667 10
all 668
imp 669 10
* 2 666
+ 671 0
= 294 672
imp 673 10
all 674
imp 675 10
imp 676 10
imp 670 677
imp 678 10
= 337 283
imp 680 10
all 681
imp 682 10
v n25
= 343 684
imp 683 685
+ 283 2
= 687 14
imp 688 10
all 689
imp 690 10
imp 691 352
imp 692 10
imp 686 693
imp 694 10
imp 695 361
imp 696 10
imp 697 10
imp 336 698
imp 699 10
imp 700 10
imp 679 701
imp 702 10
imp 703 10
imp 664 704
imp 705 10
imp 706 10
all 707
imp 708 10
imp 709 10
all 710
imp 711 10
imp 712 10
all 713
imp 714 10
imp 715 10
all 716
imp 717 10
imp 718 404
imp 719 10
imp 720 10
imp 282 721
imp 722 10
imp 723 10
all 724
imp 725 10
imp 726 10
all 727
imp 728 10
imp 644 729
all 730
imp 731 10
imp 639 732
imp 733 10
imp 734 10
imp 246 735
imp 736 10
imp 737 10
all 738
imp 739 10
imp 740 10
all 741
imp 742 10
imp 231 743
imp 623 744
all 745
all 746
s 600
= 435 748
imp 749 10
all 750
imp 751 10
* 2 748
+ 753 152
= 14 754
imp 755 10
all 756
imp 757 10
imp 758 10
imp 752 759
imp 760 10
= 129 640
imp 762 10
all 763
imp 764 10
* 590 263
* 766 130
s 767
= 3 768
imp 769 10
all 770
imp 771 10
* 263 130
* 773 212
s 774
* 775 6
+ 776 14
= 2 777
imp 778 10
imp 772 779
imp 780 10
imp 498 781
imp 483 782
imp 468 783
imp 765 784
all 785
all 786
all 787
all 788
imp 789 10
imp 761 790
imp 791 10
imp 792 10
imp 246 793
imp 794 10
imp 795 10
imp 747 796
imp 797 10
imp 798 10
imp 619 799
imp 800 10
imp 801 10
all 802
imp 803 10
imp 804 10
all 805
imp 806 10
imp 807 10
all 808
imp 809 10
imp 810 10
all 811
imp 812 10
imp 813 10
all 814
imp 815 10
imp 816 10
all 817
imp 818 10
imp 819 10
all 820
imp 821 10
imp 822 10
all 823
imp 824 10
imp 825 10
imp 574 826
imp 827 10
imp 64 828
imp 570 829
all 830
all 831
imp 832 10
all 833
imp 834 10
imp 835 10
all 836
imp 837 10
imp 566 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
imp 81 849"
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
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
+ 122 1
= 146 18
imp 147 76
all 148
imp 149 76
imp 150 104
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 76
all 158
imp 159 76
imp 95 160
all 161
all 162
= 7 5
imp 164 76
all 165
imp 166 76
imp 167 76
all 168
= 1 0
imp 170 76
s 1
= 5 172
imp 173 76
all 174
imp 175 76
imp 171 176
all 177
imp 95 76
= 8 17
imp 180 76
all 181
imp 182 76
imp 179 183
all 184
all 185
imp 91 76
= 156 5
imp 188 76
all 189
imp 190 76
imp 187 191
imp 95 192
all 193
all 194
imp 183 91
imp 95 196
all 197
all 198
s 99
+ 200 1
s 114
* 202 5
s 203
= 201 204
imp 205 76
all 206
imp 207 76
* 1 204
+ 209 99
= 17 210
imp 211 76
all 212
imp 213 76
imp 214 76
imp 208 215
imp 216 76
v n6
= 156 218
imp 219 76
all 220
imp 221 76
v n7
* 155 223
s 224
= 7 225
imp 226 76
all 227
imp 228 76
v n8
* 1 225
+ 231 5
= 230 232
imp 233 76
all 234
imp 235 76
imp 236 76
imp 229 237
imp 238 76
* 155 99
s 240
= 7 241
imp 242 76
all 243
imp 244 76
* 1 241
+ 246 5
= 114 247
imp 248 76
all 249
imp 250 76
imp 251 76
imp 245 252
imp 253 76
imp 239 254
imp 222 255
all 256
all 257
imp 258 76
imp 217 259
imp 260 76
imp 261 76
all 262
imp 263 76
imp 264 76
all 265
imp 266 76
all 267
all 268
all 269
all 270
imp 271 267
all 272
all 273
all 274
all 275
imp 160 95
all 277
all 278
s 0
+ 280 1
= 281 6
imp 282 76
all 283
imp 284 76
all 285
= 7 200
imp 287 76
all 288
imp 289 76
* 200 1
+ 291 5
= 292 17
imp 293 76
all 294
imp 295 76
imp 296 76
imp 290 297
imp 298 76
imp 299 76
all 300
imp 301 76
all 302
all 303
* 241 1
+ 305 5
= 306 114
imp 307 76
all 308
imp 309 76
imp 310 76
imp 245 311
imp 312 76
imp 313 254
all 314
all 315
all 316
all 317
imp 254 76
all 319
imp 320 76
all 321
all 322
all 323
= 7 17
imp 325 76
all 326
imp 327 76
imp 179 328
all 329
all 330
+ 202 1
v n5
s 333
= 332 334
imp 335 76
all 336
imp 337 76
+ 203 99
= 339 333
* 202 1
+ 341 17
= 342 333
imp 343 183
imp 340 344
imp 338 345
all 346
all 347
all 348
all 349
all 350
all 351
= 156 200
imp 353 76
all 354
imp 355 76
+ 291 17
= 357 114
imp 358 76
all 359
imp 360 76
imp 361 76
imp 356 362
imp 363 76
= 292 114
imp 365 76
all 366
imp 367 76
imp 368 76
imp 290 369
imp 370 76
imp 371 91
imp 364 372
all 373
all 374
all 375
all 376
imp 254 313
all 378
all 379
all 380
all 381
* 200 114
s 383
= 156 384
imp 385 76
all 386
imp 387 76
* 1 384
+ 389 17
= 333 390
imp 391 76
all 392
imp 393 76
imp 394 76
imp 388 395
imp 396 76
= 7 384
imp 398 76
all 399
imp 400 76
+ 389 5
= 333 402
imp 403 76
all 404
imp 405 76
imp 406 76
imp 401 407
imp 408 76
imp 409 91
imp 397 410
all 411
all 412
all 413
all 414
all 415
= 156 333
imp 417 76
all 418
imp 419 76
* 155 230
s 421
= 7 422
imp 423 76
all 424
imp 425 76
v n9
* 1 422
+ 428 5
= 427 429
imp 430 76
all 431
imp 432 76
imp 433 76
imp 426 434
imp 435 76
* 155 218
s 437
= 7 438
imp 439 76
all 440
imp 441 76
* 1 438
+ 443 5
= 223 444
imp 445 76
all 446
imp 447 76
imp 448 76
imp 442 449
imp 450 76
imp 436 451
imp 420 452
all 453
all 454
= 156 99
imp 456 76
all 457
imp 458 76
* 155 114
s 460
= 7 461
imp 462 76
all 463
imp 464 76
* 1 461
+ 466 5
= 333 467
imp 468 76
all 469
imp 470 76
imp 471 76
imp 465 472
imp 473 76
imp 474 451
imp 459 475
imp 455 476
all 477
all 478
all 479
all 480
all 481
all 482
all 483
= 7 114
imp 485 76
all 486
imp 487 76
* 280 333
s 489
= 281 490
imp 491 76
all 492
imp 493 76
* 1 490
+ 495 0
= 218 496
imp 497 76
all 498
imp 499 76
imp 500 76
imp 494 501
imp 502 76
v n10
s 504
+ 505 1
v n15
s 507
* 508 333
s 509
= 506 510
imp 511 76
all 512
imp 513 76
* 1 510
+ 515 504
= 218 516
imp 517 76
all 518
imp 519 76
imp 520 76
imp 514 521
imp 522 76
v n19
= 332 524
imp 525 76
all 526
imp 527 76
v n11
* 202 529
s 530
= 201 531
imp 532 76
all 533
imp 534 76
v n12
* 1 531
+ 537 99
= 536 538
imp 539 76
all 540
imp 541 76
imp 542 76
imp 535 543
imp 544 76
* 202 427
s 546
= 156 547
imp 548 76
all 549
imp 550 76
* 1 547
+ 552 17
= 504 553
imp 554 76
all 555
imp 556 76
imp 557 76
imp 551 558
imp 559 76
s 202
* 561 427
s 562
= 7 563
imp 564 76
all 565
imp 566 76
* 1 563
+ 568 5
= 504 569
imp 570 76
all 571
imp 572 76
imp 573 76
imp 567 574
imp 575 76
v n17
s 577
= 201 578
imp 579 76
all 580
imp 581 76
v n16
s 583
* 584 5
+ 585 17
= 1 586
imp 587 76
imp 582 588
imp 589 76
imp 576 590
imp 560 591
imp 545 592
imp 528 593
all 594
all 595
all 596
all 597
imp 598 76
imp 523 599
imp 600 76
imp 601 76
imp 503 602
imp 603 76
v n18
= 156 605
imp 606 76
all 607
imp 608 76
* 155 333
s 610
= 7 611
imp 612 76
all 613
imp 614 76
* 1 611
+ 616 5
= 218 617
imp 618 76
all 619
imp 620 76
imp 621 76
imp 615 622
imp 623 76
* 280 5
s 625
= 281 626
imp 627 76
all 628
imp 629 76
* 1 626
+ 631 0
= 17 632
imp 633 76
all 634
imp 635 76
imp 636 76
imp 630 637
imp 638 76
s 524
* 640 5
s 641
= 201 642
imp 643 76
all 644
imp 645 76
* 1 642
+ 647 99
= 17 648
imp 649 76
all 650
imp 651 76
imp 652 76
imp 646 653
imp 654 76
v n20
= 7 656
imp 657 76
all 658
imp 659 76
v n26
* 529 661
+ 662 223
s 663
v n30
* 664 665
s 666
= 332 667
imp 668 76
all 669
imp 670 76
v n31
* 1 667
+ 673 114
= 672 674
imp 675 76
all 676
imp 677 76
imp 678 76
imp 671 679
imp 680 76
v n28
* 664 682
s 683
= 201 684
imp 685 76
all 686
imp 687 76
v n29
* 1 684
+ 690 99
= 689 691
imp 692 76
all 693
imp 694 76
imp 695 76
imp 688 696
imp 697 76
s 223
* 699 605
s 700
= 156 701
imp 702 76
all 703
imp 704 76
* 1 701
+ 706 17
= 524 707
imp 708 76
all 709
imp 710 76
imp 711 76
imp 705 712
imp 713 76
v n24
= 25 715
imp 716 76
all 717
imp 718 76
v n23
= 8 720
imp 719 721
+ 715 1
= 723 17
imp 724 76
all 725
imp 726 76
imp 727 170
imp 728 76
imp 722 729
imp 730 76
+ 135 63
= 114 732
imp 733 76
imp 731 734
imp 735 76
imp 736 76
imp 714 737
imp 738 76
imp 739 76
imp 698 740
imp 741 76
imp 742 76
imp 681 743
imp 744 76
imp 745 76
all 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
imp 754 76
all 755
imp 756 76
s 18
+ 758 1
s 200
* 760 114
s 761
= 759 762
imp 763 76
all 764
imp 765 76
* 1 762
+ 767 18
= 333 768
imp 769 76
all 770
imp 771 76
imp 772 76
imp 766 773
imp 774 76
imp 775 76
imp 757 776
imp 777 76
imp 778 76
imp 397 779
imp 780 76
imp 781 76
all 782
imp 783 76
imp 784 76
all 785
imp 786 76
imp 660 787
all 788
imp 789 76
imp 655 790
imp 791 76
imp 792 76
imp 639 793
imp 794 76
imp 795 76
all 796
imp 797 76
imp 798 76
all 799
imp 800 76
imp 624 801
imp 609 802
all 803
all 804
s 427
+ 806 1
s 585
= 807 808
imp 809 76
all 810
imp 811 76
* 1 808
+ 813 427
= 17 814
imp 815 76
all 816
imp 817 76
imp 818 76
imp 812 819
imp 820 76
= 332 656
imp 822 76
all 823
imp 824 76
* 202 223
s 826
= 201 827
imp 828 76
all 829
imp 830 76
* 1 827
+ 832 99
= 230 833
imp 834 76
all 835
imp 836 76
imp 837 76
imp 831 838
imp 839 76
* 202 333
s 841
= 156 842
imp 843 76
all 844
imp 845 76
* 1 842
+ 847 17
= 218 848
imp 849 76
all 850
imp 851 76
imp 852 76
imp 846 853
imp 854 76
* 561 333
s 856
= 7 857
imp 858 76
all 859
imp 860 76
* 1 857
+ 862 5
= 218 863
imp 864 76
all 865
imp 866 76
imp 867 76
imp 861 868
imp 869 76
* 524 605
* 871 577
s 872
= 201 873
imp 874 76
all 875
imp 876 76
* 605 577
* 878 583
s 879
* 880 5
+ 881 17
= 1 882
imp 883 76
imp 877 884
imp 885 76
imp 870 886
imp 855 887
imp 840 888
imp 825 889
all 890
all 891
all 892
all 893
imp 894 76
imp 821 895
imp 896 76
imp 897 76
imp 639 898
imp 899 76
imp 900 76
imp 805 901
imp 902 76
imp 903 76
imp 604 904
imp 905 76
imp 906 76
all 907
imp 908 76
imp 909 76
all 910
imp 911 76
imp 912 76
all 913
imp 914 76
imp 915 76
all 916
imp 917 76
imp 918 76
all 919
imp 920 76
imp 921 76
all 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 927 76
all 928
imp 929 76
imp 930 76
imp 488 931
imp 932 76
imp 933 76
all 934
imp 935 76
imp 328 936
all 937
= 7 218
imp 939 76
all 940
imp 941 76
* 578 333
s 943
= 506 944
imp 945 76
all 946
imp 947 76
* 1 944
+ 949 504
= 218 950
imp 951 76
all 952
imp 953 76
imp 954 76
imp 948 955
imp 956 76
v n21
= 332 958
imp 959 76
all 960
imp 961 76
= 201 640
imp 963 76
all 964
imp 965 76
s 605
* 967 5
+ 968 17
= 1 969
imp 970 76
imp 966 971
imp 972 76
imp 576 973
imp 560 974
imp 545 975
imp 962 976
all 977
all 978
all 979
all 980
imp 981 76
imp 957 982
imp 983 76
imp 984 76
imp 503 985
imp 986 76
= 156 656
imp 988 76
all 989
imp 990 76
s 958
* 992 5
s 993
= 201 994
imp 995 76
all 996
imp 997 76
* 1 994
+ 999 99
= 17 1000
imp 1001 76
all 1002
imp 1003 76
imp 1004 76
imp 998 1005
imp 1006 76
v n22
= 7 1008
imp 1009 76
all 1010
imp 1011 76
* 529 682
+ 1013 223
s 1014
v n32
* 1015 1016
s 1017
= 332 1018
imp 1019 76
all 1020
imp 1021 76
v n33
* 1 1018
+ 1024 114
= 1023 1025
imp 1026 76
all 1027
imp 1028 76
imp 1029 76
imp 1022 1030
imp 1031 76
* 1015 665
s 1033
= 201 1034
imp 1035 76
all 1036
imp 1037 76
* 1 1034
+ 1039 99
= 672 1040
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
imp 1038 1045
imp 1046 76
= 25 661
imp 1048 76
all 1049
imp 1050 76
v n25
= 8 1052
imp 1051 1053
+ 661 1
= 1055 17
imp 1056 76
all 1057
imp 1058 76
imp 1059 170
imp 1060 76
imp 1054 1061
imp 1062 76
imp 1063 734
imp 1064 76
imp 1065 76
imp 714 1066
imp 1067 76
imp 1068 76
imp 1047 1069
imp 1070 76
imp 1071 76
imp 1032 1072
imp 1073 76
imp 1074 76
all 1075
imp 1076 76
imp 1077 76
all 1078
imp 1079 76
imp 1080 76
all 1081
imp 1082 76
imp 1083 76
all 1084
imp 1085 76
imp 1086 776
imp 1087 76
imp 1088 76
imp 397 1089
imp 1090 76
imp 1091 76
all 1092
imp 1093 76
imp 1094 76
all 1095
imp 1096 76
imp 1012 1097
all 1098
imp 1099 76
imp 1007 1100
imp 1101 76
imp 1102 76
imp 639 1103
imp 1104 76
imp 1105 76
all 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
imp 624 1111
imp 991 1112
all 1113
all 1114
s 968
= 807 1116
imp 1117 76
all 1118
imp 1119 76
* 1 1116
+ 1121 427
= 17 1122
imp 1123 76
all 1124
imp 1125 76
imp 1126 76
imp 1120 1127
imp 1128 76
= 332 1008
imp 1130 76
all 1131
imp 1132 76
* 958 656
* 1134 524
s 1135
= 201 1136
imp 1137 76
all 1138
imp 1139 76
* 656 524
* 1141 605
s 1142
* 1143 5
+ 1144 17
= 1 1145
imp 1146 76
imp 1140 1147
imp 1148 76
imp 870 1149
imp 855 1150
imp 840 1151
imp 1133 1152
all 1153
all 1154
all 1155
all 1156
imp 1157 76
imp 1129 1158
imp 1159 76
imp 1160 76
imp 639 1161
imp 1162 76
imp 1163 76
imp 1115 1164
imp 1165 76
imp 1166 76
imp 987 1167
imp 1168 76
imp 1169 76
all 1170
imp 1171 76
imp 1172 76
all 1173
imp 1174 76
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1181 76
all 1182
imp 1183 76
imp 1184 76
all 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1193 76
imp 942 1194
imp 1195 76
imp 254 1196
imp 420 1197
all 1198
all 1199
imp 1200 76
all 1201
imp 1202 76
imp 1203 76
all 1204
imp 1205 76
imp 938 1206
all 1207
imp 271 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 584 333
s 1219
= 506 1220
imp 1221 76
all 1222
imp 1223 76
* 1 1220
+ 1225 504
= 218 1226
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
imp 1224 1231
imp 1232 76
= 201 967
imp 1234 76
all 1235
imp 1236 76
* 578 5
+ 1238 17
= 1 1239
imp 1240 76
imp 1237 1241
imp 1242 76
imp 576 1243
imp 560 1244
imp 545 1245
imp 825 1246
all 1247
all 1248
all 1249
all 1250
imp 1251 76
imp 1233 1252
imp 1253 76
imp 1254 76
imp 503 1255
imp 1256 76
= 156 524
imp 1258 76
all 1259
imp 1260 76
s 656
* 1262 5
s 1263
= 201 1264
imp 1265 76
all 1266
imp 1267 76
* 1 1264
+ 1269 99
= 17 1270
imp 1271 76
all 1272
imp 1273 76
imp 1274 76
imp 1268 1275
imp 1276 76
= 7 958
imp 1278 76
all 1279
imp 1280 76
v n27
* 529 1282
+ 1283 223
s 1284
* 1285 672
s 1286
= 332 1287
imp 1288 76
all 1289
imp 1290 76
* 1 1287
+ 1292 114
= 1016 1293
imp 1294 76
all 1295
imp 1296 76
imp 1297 76
imp 1291 1298
imp 1299 76
* 1285 689
s 1301
= 201 1302
imp 1303 76
all 1304
imp 1305 76
* 1 1302
+ 1307 99
= 665 1308
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
imp 1306 1313
imp 1314 76
= 25 1052
imp 1316 76
all 1317
imp 1318 76
= 8 715
imp 1319 1320
+ 1052 1
= 1322 17
imp 1323 76
all 1324
imp 1325 76
imp 1326 170
imp 1327 76
imp 1321 1328
imp 1329 76
imp 1330 734
imp 1331 76
imp 1332 76
imp 714 1333
imp 1334 76
imp 1335 76
imp 1315 1336
imp 1337 76
imp 1338 76
imp 1300 1339
imp 1340 76
imp 1341 76
all 1342
imp 1343 76
imp 1344 76
all 1345
imp 1346 76
imp 1347 76
all 1348
imp 1349 76
imp 1350 76
all 1351
imp 1352 76
imp 1353 776
imp 1354 76
imp 1355 76
imp 397 1356
imp 1357 76
imp 1358 76
all 1359
imp 1360 76
imp 1361 76
all 1362
imp 1363 76
imp 1281 1364
all 1365
imp 1366 76
imp 1277 1367
imp 1368 76
imp 1369 76
imp 639 1370
imp 1371 76
imp 1372 76
all 1373
imp 1374 76
imp 1375 76
all 1376
imp 1377 76
imp 624 1378
imp 1261 1379
all 1380
all 1381
s 1238
= 807 1383
imp 1384 76
all 1385
imp 1386 76
* 1 1383
+ 1388 427
= 17 1389
imp 1390 76
all 1391
imp 1392 76
imp 1393 76
imp 1387 1394
imp 1395 76
= 201 1143
imp 1397 76
all 1398
imp 1399 76
* 873 5
+ 1401 17
= 1 1402
imp 1403 76
imp 1400 1404
imp 1405 76
imp 870 1406
imp 855 1407
imp 840 1408
imp 962 1409
all 1410
all 1411
all 1412
all 1413
imp 1414 76
imp 1396 1415
imp 1416 76
imp 1417 76
imp 639 1418
imp 1419 76
imp 1420 76
imp 1382 1421
imp 1422 76
imp 1423 76
imp 1257 1424
imp 1425 76
imp 1426 76
all 1427
imp 1428 76
imp 1429 76
all 1430
imp 1431 76
imp 1432 76
all 1433
imp 1434 76
imp 1435 76
all 1436
imp 1437 76
imp 1438 76
all 1439
imp 1440 76
imp 1441 76
all 1442
imp 1443 76
imp 1444 76
all 1445
imp 1446 76
imp 1447 76
all 1448
imp 1449 76
imp 1450 76
imp 488 1451
imp 1452 76
imp 1453 76
all 1454
imp 1455 76
imp 328 1456
all 1457
* 967 333
s 1459
= 506 1460
imp 1461 76
all 1462
imp 1463 76
* 1 1460
+ 1465 504
= 218 1466
imp 1467 76
all 1468
imp 1469 76
imp 1470 76
imp 1464 1471
imp 1472 76
= 201 1262
imp 1474 76
all 1475
imp 1476 76
+ 641 17
= 1 1478
imp 1479 76
imp 1477 1480
imp 1481 76
imp 576 1482
imp 560 1483
imp 545 1484
imp 1133 1485
all 1486
all 1487
all 1488
all 1489
imp 1490 76
imp 1473 1491
imp 1492 76
imp 1493 76
imp 503 1494
imp 1495 76
= 156 958
imp 1497 76
all 1498
imp 1499 76
s 1008
* 1501 5
s 1502
= 201 1503
imp 1504 76
all 1505
imp 1506 76
* 1 1503
+ 1508 99
= 17 1509
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 1507 1514
imp 1515 76
= 7 720
imp 1517 76
all 1518
imp 1519 76
* 529 689
+ 1521 223
s 1522
* 1523 1023
s 1524
= 332 1525
imp 1526 76
all 1527
imp 1528 76
v n34
* 1 1525
+ 1531 114
= 1530 1532
imp 1533 76
all 1534
imp 1535 76
imp 1536 76
imp 1529 1537
imp 1538 76
* 1523 672
s 1540
= 201 1541
imp 1542 76
all 1543
imp 1544 76
* 1 1541
+ 1546 99
= 1016 1547
imp 1548 76
all 1549
imp 1550 76
imp 1551 76
imp 1545 1552
imp 1553 76
= 25 1282
imp 1555 76
all 1556
imp 1557 76
= 8 661
imp 1558 1559
+ 1282 1
= 1561 17
imp 1562 76
all 1563
imp 1564 76
imp 1565 170
imp 1566 76
imp 1560 1567
imp 1568 76
imp 1569 734
imp 1570 76
imp 1571 76
imp 714 1572
imp 1573 76
imp 1574 76
imp 1554 1575
imp 1576 76
imp 1577 76
imp 1539 1578
imp 1579 76
imp 1580 76
all 1581
imp 1582 76
imp 1583 76
all 1584
imp 1585 76
imp 1586 76
all 1587
imp 1588 76
imp 1589 76
all 1590
imp 1591 76
imp 1592 776
imp 1593 76
imp 1594 76
imp 397 1595
imp 1596 76
imp 1597 76
all 1598
imp 1599 76
imp 1600 76
all 1601
imp 1602 76
imp 1520 1603
all 1604
imp 1605 76
imp 1516 1606
imp 1607 76
imp 1608 76
imp 639 1609
imp 1610 76
imp 1611 76
all 1612
imp 1613 76
imp 1614 76
all 1615
imp 1616 76
imp 624 1617
imp 1500 1618
all 1619
all 1620
= 807 642
imp 1622 76
all 1623
imp 1624 76
+ 647 427
= 17 1626
imp 1627 76
all 1628
imp 1629 76
imp 1630 76
imp 1625 1631
imp 1632 76
= 332 720
imp 1634 76
all 1635
imp 1636 76
* 1008 958
* 1638 656
s 1639
= 201 1640
imp 1641 76
all 1642
imp 1643 76
* 1136 5
+ 1645 17
= 1 1646
imp 1647 76
imp 1644 1648
imp 1649 76
imp 870 1650
imp 855 1651
imp 840 1652
imp 1637 1653
all 1654
all 1655
all 1656
all 1657
imp 1658 76
imp 1633 1659
imp 1660 76
imp 1661 76
imp 639 1662
imp 1663 76
imp 1664 76
imp 1621 1665
imp 1666 76
imp 1667 76
imp 1496 1668
imp 1669 76
imp 1670 76
all 1671
imp 1672 76
imp 1673 76
all 1674
imp 1675 76
imp 1676 76
all 1677
imp 1678 76
imp 1679 76
all 1680
imp 1681 76
imp 1682 76
all 1683
imp 1684 76
imp 1685 76
all 1686
imp 1687 76
imp 1688 76
all 1689
imp 1690 76
imp 1691 76
all 1692
imp 1693 76
imp 1694 76
imp 942 1695
imp 1696 76
imp 254 1697
imp 420 1698
all 1699
all 1700
imp 1701 76
all 1702
imp 1703 76
imp 1704 76
all 1705
imp 1706 76
imp 1458 1707
all 1708
imp 271 1709
imp 962 593
all 1711
all 1712
all 1713
all 1714
imp 1715 76
imp 957 1716
imp 1717 76
imp 1718 76
imp 503 1719
imp 1720 76
imp 1047 740
imp 1722 76
imp 1723 76
imp 1032 1724
imp 1725 76
imp 1726 76
all 1727
imp 1728 76
imp 1729 76
all 1730
imp 1731 76
imp 1732 76
all 1733
imp 1734 76
imp 1735 76
all 1736
imp 1737 76
imp 1738 776
imp 1739 76
imp 1740 76
imp 397 1741
imp 1742 76
imp 1743 76
all 1744
imp 1745 76
imp 1746 76
all 1747
imp 1748 76
imp 1012 1749
all 1750
imp 1751 76
imp 1007 1752
imp 1753 76
imp 1754 76
imp 639 1755
imp 1756 76
imp 1757 76
all 1758
imp 1759 76
imp 1760 76
all 1761
imp 1762 76
imp 624 1763
imp 991 1764
all 1765
all 1766
* 1134 577
s 1768
= 201 1769
imp 1770 76
all 1771
imp 1772 76
* 1141 583
s 1774
* 1775 5
+ 1776 17
= 1 1777
imp 1778 76
imp 1773 1779
imp 1780 76
imp 870 1781
imp 855 1782
imp 840 1783
imp 1133 1784
all 1785
all 1786
all 1787
all 1788
imp 1789 76
imp 1129 1790
imp 1791 76
imp 1792 76
imp 639 1793
imp 1794 76
imp 1795 76
imp 1767 1796
imp 1797 76
imp 1798 76
imp 1721 1799
imp 1800 76
imp 1801 76
all 1802
imp 1803 76
imp 1804 76
all 1805
imp 1806 76
imp 1807 76
all 1808
imp 1809 76
imp 1810 76
all 1811
imp 1812 76
imp 1813 76
all 1814
imp 1815 76
imp 1816 76
all 1817
imp 1818 76
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
all 1823
imp 1824 76
imp 1825 76
imp 488 1826
imp 1827 76
imp 1828 76
all 1829
imp 1830 76
imp 328 1831
all 1832
* 640 333
s 1834
= 506 1835
imp 1836 76
all 1837
imp 1838 76
* 1 1835
+ 1840 504
= 218 1841
imp 1842 76
all 1843
imp 1844 76
imp 1845 76
imp 1839 1846
imp 1847 76
imp 1637 976
all 1849
all 1850
all 1851
all 1852
imp 1853 76
imp 1848 1854
imp 1855 76
imp 1856 76
imp 503 1857
imp 1858 76
= 156 1008
imp 1860 76
all 1861
imp 1862 76
s 720
* 1864 5
s 1865
= 201 1866
imp 1867 76
all 1868
imp 1869 76
* 1 1866
+ 1871 99
= 17 1872
imp 1873 76
all 1874
imp 1875 76
imp 1876 76
imp 1870 1877
imp 1878 76
= 7 715
imp 1880 76
all 1881
imp 1882 76
* 529 665
+ 1884 223
s 1885
* 1886 1530
s 1887
= 332 1888
imp 1889 76
all 1890
imp 1891 76
v n35
* 1 1888
+ 1894 114
= 1893 1895
imp 1896 76
all 1897
imp 1898 76
imp 1899 76
imp 1892 1900
imp 1901 76
* 1886 1016
s 1903
= 201 1904
imp 1905 76
all 1906
imp 1907 76
* 1 1904
+ 1909 99
= 1023 1910
imp 1911 76
all 1912
imp 1913 76
imp 1914 76
imp 1908 1915
imp 1916 76
imp 1917 1069
imp 1918 76
imp 1919 76
imp 1902 1920
imp 1921 76
imp 1922 76
all 1923
imp 1924 76
imp 1925 76
all 1926
imp 1927 76
imp 1928 76
all 1929
imp 1930 76
imp 1931 76
all 1932
imp 1933 76
imp 1934 776
imp 1935 76
imp 1936 76
imp 397 1937
imp 1938 76
imp 1939 76
all 1940
imp 1941 76
imp 1942 76
all 1943
imp 1944 76
imp 1883 1945
all 1946
imp 1947 76
imp 1879 1948
imp 1949 76
imp 1950 76
imp 639 1951
imp 1952 76
imp 1953 76
all 1954
imp 1955 76
imp 1956 76
all 1957
imp 1958 76
imp 624 1959
imp 1863 1960
all 1961
all 1962
= 807 1264
imp 1964 76
all 1965
imp 1966 76
+ 1269 427
= 17 1968
imp 1969 76
all 1970
imp 1971 76
imp 1972 76
imp 1967 1973
imp 1974 76
= 332 715
imp 1976 76
all 1977
imp 1978 76
* 720 1008
* 1980 524
s 1981
= 201 1982
imp 1983 76
all 1984
imp 1985 76
* 1638 605
s 1987
* 1988 5
+ 1989 17
= 1 1990
imp 1991 76
imp 1986 1992
imp 1993 76
imp 870 1994
imp 855 1995
imp 840 1996
imp 1979 1997
all 1998
all 1999
all 2000
all 2001
imp 2002 76
imp 1975 2003
imp 2004 76
imp 2005 76
imp 639 2006
imp 2007 76
imp 2008 76
imp 1963 2009
imp 2010 76
imp 2011 76
imp 1859 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
all 2018
imp 2019 76
imp 2020 76
all 2021
imp 2022 76
imp 2023 76
all 2024
imp 2025 76
imp 2026 76
all 2027
imp 2028 76
imp 2029 76
all 2030
imp 2031 76
imp 2032 76
all 2033
imp 2034 76
imp 2035 76
all 2036
imp 2037 76
imp 2038 76
imp 942 2039
imp 2040 76
imp 254 2041
imp 420 2042
all 2043
all 2044
imp 2045 76
all 2046
imp 2047 76
imp 2048 76
all 2049
imp 2050 76
imp 1833 2051
all 2052
imp 271 2053
all 2054
imp 1133 593
all 2056
all 2057
all 2058
all 2059
imp 2060 76
imp 1473 2061
imp 2062 76
imp 2063 76
imp 503 2064
imp 2065 76
imp 1554 740
imp 2067 76
imp 2068 76
imp 1539 2069
imp 2070 76
imp 2071 76
all 2072
imp 2073 76
imp 2074 76
all 2075
imp 2076 76
imp 2077 76
all 2078
imp 2079 76
imp 2080 76
all 2081
imp 2082 76
imp 2083 776
imp 2084 76
imp 2085 76
imp 397 2086
imp 2087 76
imp 2088 76
all 2089
imp 2090 76
imp 2091 76
all 2092
imp 2093 76
imp 1520 2094
all 2095
imp 2096 76
imp 1516 2097
imp 2098 76
imp 2099 76
imp 639 2100
imp 2101 76
imp 2102 76
all 2103
imp 2104 76
imp 2105 76
all 2106
imp 2107 76
imp 624 2108
imp 1500 2109
all 2110
all 2111
* 1008 605
* 2113 577
s 2114
= 201 2115
imp 2116 76
all 2117
imp 2118 76
* 958 577
* 2120 583
s 2121
* 2122 5
+ 2123 17
= 1 2124
imp 2125 76
imp 2119 2126
imp 2127 76
imp 870 2128
imp 855 2129
imp 840 2130
imp 1637 2131
all 2132
all 2133
all 2134
all 2135
imp 2136 76
imp 1633 2137
imp 2138 76
imp 2139 76
imp 639 2140
imp 2141 76
imp 2142 76
imp 2112 2143
imp 2144 76
imp 2145 76
imp 2066 2146
imp 2147 76
imp 2148 76
all 2149
imp 2150 76
imp 2151 76
all 2152
imp 2153 76
imp 2154 76
all 2155
imp 2156 76
imp 2157 76
all 2158
imp 2159 76
imp 2160 76
all 2161
imp 2162 76
imp 2163 76
all 2164
imp 2165 76
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
all 2170
imp 2171 76
imp 2172 76
imp 488 2173
imp 2174 76
imp 2175 76
all 2176
imp 2177 76
imp 328 2178
all 2179
* 1262 333
s 2181
= 506 2182
imp 2183 76
all 2184
imp 2185 76
* 1 2182
+ 2187 504
= 218 2188
imp 2189 76
all 2190
imp 2191 76
imp 2192 76
imp 2186 2193
imp 2194 76
imp 1979 976
all 2196
all 2197
all 2198
all 2199
imp 2200 76
imp 2195 2201
imp 2202 76
imp 2203 76
imp 503 2204
imp 2205 76
= 156 720
imp 2207 76
all 2208
imp 2209 76
s 715
* 2211 5
s 2212
= 201 2213
imp 2214 76
all 2215
imp 2216 76
* 1 2213
+ 2218 99
= 17 2219
imp 2220 76
all 2221
imp 2222 76
imp 2223 76
imp 2217 2224
imp 2225 76
= 7 1052
imp 2227 76
all 2228
imp 2229 76
* 529 672
+ 2231 223
s 2232
* 2233 1893
s 2234
= 332 2235
imp 2236 76
all 2237
imp 2238 76
v n36
* 1 2235
+ 2241 114
= 2240 2242
imp 2243 76
all 2244
imp 2245 76
imp 2246 76
imp 2239 2247
imp 2248 76
* 2233 1023
s 2250
= 201 2251
imp 2252 76
all 2253
imp 2254 76
* 1 2251
+ 2256 99
= 1530 2257
imp 2258 76
all 2259
imp 2260 76
imp 2261 76
imp 2255 2262
imp 2263 76
imp 2264 1069
imp 2265 76
imp 2266 76
imp 2249 2267
imp 2268 76
imp 2269 76
all 2270
imp 2271 76
imp 2272 76
all 2273
imp 2274 76
imp 2275 76
all 2276
imp 2277 76
imp 2278 76
all 2279
imp 2280 76
imp 2281 776
imp 2282 76
imp 2283 76
imp 397 2284
imp 2285 76
imp 2286 76
all 2287
imp 2288 76
imp 2289 76
all 2290
imp 2291 76
imp 2230 2292
all 2293
imp 2294 76
imp 2226 2295
imp 2296 76
imp 2297 76
imp 639 2298
imp 2299 76
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
all 2304
imp 2305 76
imp 624 2306
imp 2210 2307
all 2308
all 2309
= 807 994
imp 2311 76
all 2312
imp 2313 76
+ 999 427
= 17 2315
imp 2316 76
all 2317
imp 2318 76
imp 2319 76
imp 2314 2320
imp 2321 76
= 332 1052
imp 2323 76
all 2324
imp 2325 76
* 715 656
* 2327 524
s 2328
= 201 2329
imp 2330 76
all 2331
imp 2332 76
* 720 524
* 2334 605
s 2335
* 2336 5
+ 2337 17
= 1 2338
imp 2339 76
imp 2333 2340
imp 2341 76
imp 870 2342
imp 855 2343
imp 840 2344
imp 2326 2345
all 2346
all 2347
all 2348
all 2349
imp 2350 76
imp 2322 2351
imp 2352 76
imp 2353 76
imp 639 2354
imp 2355 76
imp 2356 76
imp 2310 2357
imp 2358 76
imp 2359 76
imp 2206 2360
imp 2361 76
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
all 2366
imp 2367 76
imp 2368 76
all 2369
imp 2370 76
imp 2371 76
all 2372
imp 2373 76
imp 2374 76
all 2375
imp 2376 76
imp 2377 76
all 2378
imp 2379 76
imp 2380 76
all 2381
imp 2382 76
imp 2383 76
all 2384
imp 2385 76
imp 2386 76
imp 942 2387
imp 2388 76
imp 254 2389
imp 420 2390
all 2391
all 2392
imp 2393 76
all 2394
imp 2395 76
imp 2396 76
all 2397
imp 2398 76
imp 2180 2399
all 2400
imp 271 2401
all 2402
all 2403
* 664 1530
s 2405
= 332 2406
imp 2407 76
all 2408
imp 2409 76
* 1 2406
+ 2411 114
= 1893 2412
imp 2413 76
all 2414
imp 2415 76
imp 2416 76
imp 2410 2417
imp 2418 76
* 664 1016
s 2420
= 201 2421
imp 2422 76
all 2423
imp 2424 76
* 1 2421
+ 2426 99
= 1023 2427
imp 2428 76
all 2429
imp 2430 76
imp 2431 76
imp 2425 2432
imp 2433 76
imp 2434 740
imp 2435 76
imp 2436 76
imp 2419 2437
imp 2438 76
imp 2439 76
all 2440
imp 2441 76
imp 2442 76
all 2443
imp 2444 76
imp 2445 76
all 2446
imp 2447 76
imp 2448 76
all 2449
imp 2450 76
imp 2451 776
imp 2452 76
imp 2453 76
imp 397 2454
imp 2455 76
imp 2456 76
all 2457
imp 2458 76
imp 2459 76
all 2460
imp 2461 76
imp 660 2462
all 2463
imp 2464 76
imp 655 2465
imp 2466 76
imp 2467 76
imp 639 2468
imp 2469 76
imp 2470 76
all 2471
imp 2472 76
imp 2473 76
all 2474
imp 2475 76
imp 624 2476
imp 1863 2477
all 2478
all 2479
imp 1979 889
all 2481
all 2482
all 2483
all 2484
imp 2485 76
imp 1975 2486
imp 2487 76
imp 2488 76
imp 639 2489
imp 2490 76
imp 2491 76
imp 2480 2492
imp 2493 76
imp 2494 76
imp 604 2495
imp 2496 76
imp 2497 76
all 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 76
all 2504
imp 2505 76
imp 2506 76
all 2507
imp 2508 76
imp 2509 76
all 2510
imp 2511 76
imp 2512 76
all 2513
imp 2514 76
imp 2515 76
all 2516
imp 2517 76
imp 2518 76
all 2519
imp 2520 76
imp 2521 76
imp 488 2522
imp 2523 76
imp 2524 76
all 2525
imp 2526 76
imp 328 2527
all 2528
= 156 715
imp 2530 76
all 2531
imp 2532 76
* 1015 2240
s 2534
= 332 2535
imp 2536 76
all 2537
imp 2538 76
v n37
* 1 2535
+ 2541 114
= 2540 2542
imp 2543 76
all 2544
imp 2545 76
imp 2546 76
imp 2539 2547
imp 2548 76
* 1015 1530
s 2550
= 201 2551
imp 2552 76
all 2553
imp 2554 76
* 1 2551
+ 2556 99
= 1893 2557
imp 2558 76
all 2559
imp 2560 76
imp 2561 76
imp 2555 2562
imp 2563 76
imp 2564 1069
imp 2565 76
imp 2566 76
imp 2549 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
imp 2575 76
all 2576
imp 2577 76
imp 2578 76
all 2579
imp 2580 76
imp 2581 776
imp 2582 76
imp 2583 76
imp 397 2584
imp 2585 76
imp 2586 76
all 2587
imp 2588 76
imp 2589 76
all 2590
imp 2591 76
imp 1012 2592
all 2593
imp 2594 76
imp 1007 2595
imp 2596 76
imp 2597 76
imp 639 2598
imp 2599 76
imp 2600 76
all 2601
imp 2602 76
imp 2603 76
all 2604
imp 2605 76
imp 624 2606
imp 2533 2607
all 2608
all 2609
= 807 1503
imp 2611 76
all 2612
imp 2613 76
+ 1508 427
= 17 2615
imp 2616 76
all 2617
imp 2618 76
imp 2619 76
imp 2614 2620
imp 2621 76
= 332 661
imp 2623 76
all 2624
imp 2625 76
imp 2626 1152
all 2627
all 2628
all 2629
all 2630
imp 2631 76
imp 2622 2632
imp 2633 76
imp 2634 76
imp 639 2635
imp 2636 76
imp 2637 76
imp 2610 2638
imp 2639 76
imp 2640 76
imp 987 2641
imp 2642 76
imp 2643 76
all 2644
imp 2645 76
imp 2646 76
all 2647
imp 2648 76
imp 2649 76
all 2650
imp 2651 76
imp 2652 76
all 2653
imp 2654 76
imp 2655 76
all 2656
imp 2657 76
imp 2658 76
all 2659
imp 2660 76
imp 2661 76
all 2662
imp 2663 76
imp 2664 76
all 2665
imp 2666 76
imp 2667 76
imp 942 2668
imp 2669 76
imp 254 2670
imp 420 2671
all 2672
all 2673
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
all 2678
imp 2679 76
imp 2529 2680
all 2681
imp 271 2682
all 2683
all 2684
all 2685
* 664 1893
s 2687
= 332 2688
imp 2689 76
all 2690
imp 2691 76
* 1 2688
+ 2693 114
= 2240 2694
imp 2695 76
all 2696
imp 2697 76
imp 2698 76
imp 2692 2699
imp 2700 76
* 664 1023
s 2702
= 201 2703
imp 2704 76
all 2705
imp 2706 76
* 1 2703
+ 2708 99
= 1530 2709
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
imp 2707 2714
imp 2715 76
imp 2716 740
imp 2717 76
imp 2718 76
imp 2701 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
all 2725
imp 2726 76
imp 2727 76
all 2728
imp 2729 76
imp 2730 76
all 2731
imp 2732 76
imp 2733 776
imp 2734 76
imp 2735 76
imp 397 2736
imp 2737 76
imp 2738 76
all 2739
imp 2740 76
imp 2741 76
all 2742
imp 2743 76
imp 660 2744
all 2745
imp 2746 76
imp 655 2747
imp 2748 76
imp 2749 76
imp 639 2750
imp 2751 76
imp 2752 76
all 2753
imp 2754 76
imp 2755 76
all 2756
imp 2757 76
imp 624 2758
imp 609 2759
all 2760
all 2761
imp 2762 901
imp 2763 76
imp 2764 76
imp 604 2765
imp 2766 76
imp 2767 76
all 2768
imp 2769 76
imp 2770 76
all 2771
imp 2772 76
imp 2773 76
all 2774
imp 2775 76
imp 2776 76
all 2777
imp 2778 76
imp 2779 76
all 2780
imp 2781 76
imp 2782 76
all 2783
imp 2784 76
imp 2785 76
all 2786
imp 2787 76
imp 2788 76
all 2789
imp 2790 76
imp 2791 76
imp 488 2792
imp 2793 76
imp 2794 76
all 2795
imp 2796 76
imp 328 2797
all 2798
* 1015 2540
s 2800
= 332 2801
imp 2802 76
all 2803
imp 2804 76
v n38
* 1 2801
+ 2807 114
= 2806 2808
imp 2809 76
all 2810
imp 2811 76
imp 2812 76
imp 2805 2813
imp 2814 76
* 1015 1893
s 2816
= 201 2817
imp 2818 76
all 2819
imp 2820 76
* 1 2817
+ 2822 99
= 2240 2823
imp 2824 76
all 2825
imp 2826 76
imp 2827 76
imp 2821 2828
imp 2829 76
imp 2830 1069
imp 2831 76
imp 2832 76
imp 2815 2833
imp 2834 76
imp 2835 76
all 2836
imp 2837 76
imp 2838 76
all 2839
imp 2840 76
imp 2841 76
all 2842
imp 2843 76
imp 2844 76
all 2845
imp 2846 76
imp 2847 776
imp 2848 76
imp 2849 76
imp 397 2850
imp 2851 76
imp 2852 76
all 2853
imp 2854 76
imp 2855 76
all 2856
imp 2857 76
imp 1012 2858
all 2859
imp 2860 76
imp 1007 2861
imp 2862 76
imp 2863 76
imp 639 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 2869 76
all 2870
imp 2871 76
imp 624 2872
imp 991 2873
all 2874
all 2875
imp 2876 1164
imp 2877 76
imp 2878 76
imp 987 2879
imp 2880 76
imp 2881 76
all 2882
imp 2883 76
imp 2884 76
all 2885
imp 2886 76
imp 2887 76
all 2888
imp 2889 76
imp 2890 76
all 2891
imp 2892 76
imp 2893 76
all 2894
imp 2895 76
imp 2896 76
all 2897
imp 2898 76
imp 2899 76
all 2900
imp 2901 76
imp 2902 76
all 2903
imp 2904 76
imp 2905 76
imp 942 2906
imp 2907 76
imp 254 2908
imp 420 2909
all 2910
all 2911
imp 2912 76
all 2913
imp 2914 76
imp 2915 76
all 2916
imp 2917 76
imp 2799 2918
all 2919
imp 271 2920
all 2921
all 2922
all 2923
all 2924
* 664 2240
s 2926
= 332 2927
imp 2928 76
all 2929
imp 2930 76
* 1 2927
+ 2932 114
= 2540 2933
imp 2934 76
all 2935
imp 2936 76
imp 2937 76
imp 2931 2938
imp 2939 76
= 1893 691
imp 2941 76
all 2942
imp 2943 76
imp 2944 76
imp 688 2945
imp 2946 76
imp 2947 740
imp 2948 76
imp 2949 76
imp 2940 2950
imp 2951 76
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
all 2956
imp 2957 76
imp 2958 76
all 2959
imp 2960 76
imp 2961 76
all 2962
imp 2963 76
imp 2964 776
imp 2965 76
imp 2966 76
imp 397 2967
imp 2968 76
imp 2969 76
all 2970
imp 2971 76
imp 2972 76
all 2973
imp 2974 76
imp 660 2975
all 2976
imp 2977 76
imp 655 2978
imp 2979 76
imp 2980 76
imp 639 2981
imp 2982 76
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
all 2987
imp 2988 76
imp 624 2989
imp 609 2990
all 2991
all 2992
imp 2993 901
imp 2994 76
imp 2995 76
imp 604 2996
imp 2997 76
imp 2998 76
all 2999
imp 3000 76
imp 3001 76
all 3002
imp 3003 76
imp 3004 76
all 3005
imp 3006 76
imp 3007 76
all 3008
imp 3009 76
imp 3010 76
all 3011
imp 3012 76
imp 3013 76
all 3014
imp 3015 76
imp 3016 76
all 3017
imp 3018 76
imp 3019 76
all 3020
imp 3021 76
imp 3022 76
imp 488 3023
imp 3024 76
imp 3025 76
all 3026
imp 3027 76
imp 328 3028
all 3029
* 1015 2806
s 3031
= 332 3032
imp 3033 76
all 3034
imp 3035 76
v n39
* 1 3032
+ 3038 114
= 3037 3039
imp 3040 76
all 3041
imp 3042 76
imp 3043 76
imp 3036 3044
imp 3045 76
= 2540 1040
imp 3047 76
all 3048
imp 3049 76
imp 3050 76
imp 1038 3051
imp 3052 76
imp 3053 1069
imp 3054 76
imp 3055 76
imp 3046 3056
imp 3057 76
imp 3058 76
all 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 3064 76
all 3065
imp 3066 76
imp 3067 76
all 3068
imp 3069 76
imp 3070 776
imp 3071 76
imp 3072 76
imp 397 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3078 76
all 3079
imp 3080 76
imp 1012 3081
all 3082
imp 3083 76
imp 1007 3084
imp 3085 76
imp 3086 76
imp 639 3087
imp 3088 76
imp 3089 76
all 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 624 3095
imp 991 3096
all 3097
all 3098
imp 3099 1164
imp 3100 76
imp 3101 76
imp 987 3102
imp 3103 76
imp 3104 76
all 3105
imp 3106 76
imp 3107 76
all 3108
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 3113 76
all 3114
imp 3115 76
imp 3116 76
all 3117
imp 3118 76
imp 3119 76
all 3120
imp 3121 76
imp 3122 76
all 3123
imp 3124 76
imp 3125 76
all 3126
imp 3127 76
imp 3128 76
imp 942 3129
imp 3130 76
imp 254 3131
imp 420 3132
all 3133
all 3134
imp 3135 76
all 3136
imp 3137 76
imp 3138 76
all 3139
imp 3140 76
imp 3030 3141
all 3142
imp 271 3143
all 3144
all 3145
all 3146
all 3147
all 3148
* 664 2540
s 3150
= 332 3151
imp 3152 76
all 3153
imp 3154 76
* 1 3151
+ 3156 114
= 2806 3157
imp 3158 76
all 3159
imp 3160 76
imp 3161 76
imp 3155 3162
imp 3163 76
imp 3164 743
imp 3165 76
imp 3166 76
all 3167
imp 3168 76
imp 3169 76
all 3170
imp 3171 76
imp 3172 76
all 3173
imp 3174 76
imp 3175 76
all 3176
imp 3177 76
imp 3178 776
imp 3179 76
imp 3180 76
imp 397 3181
imp 3182 76
imp 3183 76
all 3184
imp 3185 76
imp 3186 76
all 3187
imp 3188 76
imp 660 3189
all 3190
imp 3191 76
imp 655 3192
imp 3193 76
imp 3194 76
imp 639 3195
imp 3196 76
imp 3197 76
all 3198
imp 3199 76
imp 3200 76
all 3201
imp 3202 76
imp 624 3203
imp 609 3204
all 3205
all 3206
imp 3207 901
imp 3208 76
imp 3209 76
imp 604 3210
imp 3211 76
imp 3212 76
all 3213
imp 3214 76
imp 3215 76
all 3216
imp 3217 76
imp 3218 76
all 3219
imp 3220 76
imp 3221 76
all 3222
imp 3223 76
imp 3224 76
all 3225
imp 3226 76
imp 3227 76
all 3228
imp 3229 76
imp 3230 76
all 3231
imp 3232 76
imp 3233 76
all 3234
imp 3235 76
imp 3236 76
imp 488 3237
imp 3238 76
imp 3239 76
all 3240
imp 3241 76
imp 328 3242
all 3243
* 1015 3037
s 3245
= 332 3246
imp 3247 76
all 3248
imp 3249 76
v n40
* 1 3246
+ 3252 114
= 3251 3253
imp 3254 76
all 3255
imp 3256 76
imp 3257 76
imp 3250 3258
imp 3259 76
imp 3260 1072
imp 3261 76
imp 3262 76
all 3263
imp 3264 76
imp 3265 76
all 3266
imp 3267 76
imp 3268 76
all 3269
imp 3270 76
imp 3271 76
all 3272
imp 3273 76
imp 3274 776
imp 3275 76
imp 3276 76
imp 397 3277
imp 3278 76
imp 3279 76
all 3280
imp 3281 76
imp 3282 76
all 3283
imp 3284 76
imp 1012 3285
all 3286
imp 3287 76
imp 1007 3288
imp 3289 76
imp 3290 76
imp 639 3291
imp 3292 76
imp 3293 76
all 3294
imp 3295 76
imp 3296 76
all 3297
imp 3298 76
imp 624 3299
imp 991 3300
all 3301
all 3302
imp 3303 1164
imp 3304 76
imp 3305 76
imp 987 3306
imp 3307 76
imp 3308 76
all 3309
imp 3310 76
imp 3311 76
all 3312
imp 3313 76
imp 3314 76
all 3315
imp 3316 76
imp 3317 76
all 3318
imp 3319 76
imp 3320 76
all 3321
imp 3322 76
imp 3323 76
all 3324
imp 3325 76
imp 3326 76
all 3327
imp 3328 76
imp 3329 76
all 3330
imp 3331 76
imp 3332 76
imp 942 3333
imp 3334 76
imp 254 3335
imp 420 3336
all 3337
all 3338
imp 3339 76
all 3340
imp 3341 76
imp 3342 76
all 3343
imp 3344 76
imp 3244 3345
all 3346
imp 271 3347
all 3348
all 3349
all 3350
all 3351
all 3352
all 3353
= 3037 674
imp 3355 76
all 3356
imp 3357 76
imp 3358 76
imp 671 3359
imp 3360 76
imp 3361 743
imp 3362 76
imp 3363 76
all 3364
imp 3365 76
imp 3366 76
all 3367
imp 3368 76
imp 3369 76
all 3370
imp 3371 76
imp 3372 76
all 3373
imp 3374 76
imp 3375 776
imp 3376 76
imp 3377 76
imp 397 3378
imp 3379 76
imp 3380 76
all 3381
imp 3382 76
imp 3383 76
all 3384
imp 3385 76
imp 660 3386
all 3387
imp 3388 76
imp 655 3389
imp 3390 76
imp 3391 76
imp 639 3392
imp 3393 76
imp 3394 76
all 3395
imp 3396 76
imp 3397 76
all 3398
imp 3399 76
imp 624 3400
imp 609 3401
all 3402
all 3403
imp 3404 901
imp 3405 76
imp 3406 76
imp 604 3407
imp 3408 76
imp 3409 76
all 3410
imp 3411 76
imp 3412 76
all 3413
imp 3414 76
imp 3415 76
all 3416
imp 3417 76
imp 3418 76
all 3419
imp 3420 76
imp 3421 76
all 3422
imp 3423 76
imp 3424 76
all 3425
imp 3426 76
imp 3427 76
all 3428
imp 3429 76
imp 3430 76
all 3431
imp 3432 76
imp 3433 76
imp 488 3434
imp 3435 76
imp 3436 76
all 3437
imp 3438 76
imp 328 3439
all 3440
v n41
= 3442 1025
imp 3443 76
all 3444
imp 3445 76
imp 3446 76
imp 1022 3447
imp 3448 76
imp 3449 1072
imp 3450 76
imp 3451 76
all 3452
imp 3453 76
imp 3454 76
all 3455
imp 3456 76
imp 3457 76
all 3458
imp 3459 76
imp 3460 76
all 3461
imp 3462 76
imp 3463 776
imp 3464 76
imp 3465 76
imp 397 3466
imp 3467 76
imp 3468 76
all 3469
imp 3470 76
imp 3471 76
all 3472
imp 3473 76
imp 1012 3474
all 3475
imp 3476 76
imp 1007 3477
imp 3478 76
imp 3479 76
imp 639 3480
imp 3481 76
imp 3482 76
all 3483
imp 3484 76
imp 3485 76
all 3486
imp 3487 76
imp 624 3488
imp 991 3489
all 3490
all 3491
imp 3492 1164
imp 3493 76
imp 3494 76
imp 987 3495
imp 3496 76
imp 3497 76
all 3498
imp 3499 76
imp 3500 76
all 3501
imp 3502 76
imp 3503 76
all 3504
imp 3505 76
imp 3506 76
all 3507
imp 3508 76
imp 3509 76
all 3510
imp 3511 76
imp 3512 76
all 3513
imp 3514 76
imp 3515 76
all 3516
imp 3517 76
imp 3518 76
all 3519
imp 3520 76
imp 3521 76
imp 942 3522
imp 3523 76
imp 254 3524
imp 420 3525
all 3526
all 3527
imp 3528 76
all 3529
imp 3530 76
imp 3531 76
all 3532
imp 3533 76
imp 3441 3534
all 3535
imp 271 3536
all 3537
all 3538
all 3539
all 3540
all 3541
all 3542
all 3543
hyp
spec 1217 230 3545
spec 3544 223 3546
spec 3354 218 3547
spec 3149 333 3548
spec 2925 114 3549
spec 2686 99 3550
spec 2404 17 3551
spec 2055 5 3552
spec 1710 1 3553
mp 271 3554 3545
gen 3555
gen 3556
gen 3557
gen 3558
gen 3559
gen 3560
gen 3561
gen 3562
gen 3563
intro 3564
intro 3565
= 7 155
imp 3567 76
all 3568
imp 3569 76
imp 3570 936
all 3571
= 156 334
imp 3573 76
all 3574
imp 3575 76
imp 3576 1197
all 3577
all 3578
imp 3579 76
all 3580
imp 3581 76
imp 3582 76
all 3583
imp 3584 76
imp 3572 3585
imp 1207 3586
all 3587
= 7 0
imp 3589 76
all 3590
imp 3591 76
= 7 99
imp 3593 76
all 3594
imp 3595 76
v n14
s 3597
* 3598 333
s 3599
= 506 3600
imp 3601 76
all 3602
imp 3603 76
* 1 3600
+ 3605 504
= 218 3606
imp 3607 76
all 3608
imp 3609 76
imp 3610 76
imp 3604 3611
imp 3612 76
= 332 605
imp 3614 76
all 3615
imp 3616 76
= 201 584
imp 3618 76
all 3619
imp 3620 76
* 508 5
+ 3622 17
= 1 3623
imp 3624 76
imp 3621 3625
imp 3626 76
imp 576 3627
imp 560 3628
imp 545 3629
imp 3617 3630
all 3631
all 3632
all 3633
all 3634
imp 3635 76
imp 3613 3636
imp 3637 76
imp 3638 76
imp 503 3639
imp 3640 76
= 156 577
imp 3642 76
all 3643
imp 3644 76
= 201 1116
imp 3646 76
all 3647
imp 3648 76
+ 1121 99
= 17 3650
imp 3651 76
all 3652
imp 3653 76
imp 3654 76
imp 3649 3655
imp 3656 76
= 7 524
imp 3658 76
all 3659
imp 3660 76
* 529 1052
+ 3662 223
s 3663
* 3664 689
s 3665
= 332 3666
imp 3667 76
all 3668
imp 3669 76
* 1 3666
+ 3671 114
= 665 3672
imp 3673 76
all 3674
imp 3675 76
imp 3676 76
imp 3670 3677
imp 3678 76
* 3664 1282
s 3680
= 201 3681
imp 3682 76
all 3683
imp 3684 76
* 1 3681
+ 3686 99
= 682 3687
imp 3688 76
all 3689
imp 3690 76
imp 3691 76
imp 3685 3692
imp 3693 76
= 25 720
imp 3695 76
all 3696
imp 3697 76
= 8 1008
imp 3698 3699
+ 720 1
= 3701 17
imp 3702 76
all 3703
imp 3704 76
imp 3705 170
imp 3706 76
imp 3700 3707
imp 3708 76
imp 3709 734
imp 3710 76
imp 3711 76
imp 714 3712
imp 3713 76
imp 3714 76
imp 3694 3715
imp 3716 76
imp 3717 76
imp 3679 3718
imp 3719 76
imp 3720 76
all 3721
imp 3722 76
imp 3723 76
all 3724
imp 3725 76
imp 3726 76
all 3727
imp 3728 76
imp 3729 76
all 3730
imp 3731 76
imp 3732 776
imp 3733 76
imp 3734 76
imp 397 3735
imp 3736 76
imp 3737 76
all 3738
imp 3739 76
imp 3740 76
all 3741
imp 3742 76
imp 3661 3743
all 3744
imp 3745 76
imp 3657 3746
imp 3747 76
imp 3748 76
imp 639 3749
imp 3750 76
imp 3751 76
all 3752
imp 3753 76
imp 3754 76
all 3755
imp 3756 76
imp 624 3757
imp 3645 3758
all 3759
all 3760
s 3622
= 807 3762
imp 3763 76
all 3764
imp 3765 76
* 1 3762
+ 3767 427
= 17 3768
imp 3769 76
all 3770
imp 3771 76
imp 3772 76
imp 3766 3773
imp 3774 76
= 201 880
imp 3776 76
all 3777
imp 3778 76
* 577 583
* 3780 507
s 3781
* 3782 5
+ 3783 17
= 1 3784
imp 3785 76
imp 3779 3786
imp 3787 76
imp 870 3788
imp 855 3789
imp 840 3790
imp 528 3791
all 3792
all 3793
all 3794
all 3795
imp 3796 76
imp 3775 3797
imp 3798 76
imp 3799 76
imp 639 3800
imp 3801 76
imp 3802 76
imp 3761 3803
imp 3804 76
imp 3805 76
imp 3641 3806
imp 3807 76
imp 3808 76
all 3809
imp 3810 76
imp 3811 76
all 3812
imp 3813 76
imp 3814 76
all 3815
imp 3816 76
imp 3817 76
all 3818
imp 3819 76
imp 3820 76
all 3821
imp 3822 76
imp 3823 76
all 3824
imp 3825 76
imp 3826 76
all 3827
imp 3828 76
imp 3829 76
all 3830
imp 3831 76
imp 3832 76
imp 3596 3833
imp 3834 76
imp 3835 76
all 3836
imp 3837 76
imp 3592 3838
all 3839
= 156 0
imp 3841 76
all 3842
imp 3843 76
= 7 333
imp 3845 76
all 3846
imp 3847 76
imp 3848 1451
imp 3849 76
imp 254 3850
imp 3844 3851
all 3852
all 3853
imp 3854 76
all 3855
imp 3856 76
imp 3857 76
all 3858
imp 3859 76
imp 3840 3860
ind 1207
= 0 247
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
imp 245 3867
imp 3868 76
imp 3869 933
imp 3844 3870
all 3871
all 3872
imp 3873 76
all 3874
imp 3875 76
spec 3858 0 3545
* 155 0
s 3878
= 7 3879
imp 3880 76
all 3881
imp 3882 76
* 1 3879
+ 3884 5
= 0 3885
imp 3886 76
all 3887
imp 3888 76
imp 3889 76
imp 3883 3890
imp 3891 76
imp 3892 3835
imp 3844 3893
all 3894
all 3895
spec 3874 0 3545
= 156 17
imp 3898 76
all 3899
imp 3900 76
spec 168 5 3545
= 2 17
imp 3903 76
all 3904
imp 3905 76
= 201 0
imp 3907 76
all 3908
imp 3909 76
= 201 5
imp 3911 76
all 3912
imp 3913 76
imp 84 3914
imp 3910 3915
= 332 17
imp 3917 76
all 3918
imp 3919 76
= 332 5
imp 3921 76
all 3922
imp 3923 76
imp 95 3924
imp 3920 3925
all 3926
spec 112 6 3545
spec 3927 0 3928
spec 3916 5 3929
mp 3844 3930 3545
spec 84 5 3545
mp 3906 3931 3932
mp 3901 3902 3933
intro 3934
dne 3935
intro 3936
intro 3937
gen 3938
gen 3939
mp 3896 3897 3940
intro 3941
mp 3876 3877 3942
intro 3943
intro 3944
mp 3861 3862 3945
imp 3850 76
all 3947
imp 3948 76
imp 290 3949
spec 3950 1 3545
= 25 155
imp 3952 76
all 3953
imp 3954 76
imp 108 191
imp 459 3956
= 201 17
imp 3958 76
all 3959
imp 3960 76
imp 95 3914
imp 3961 3962
all 3963
spec 112 172 3545
spec 3964 5 3965
spec 3957 6 3966
mp 328 3967 3545
spec 89 5 3545
mp 3955 3968 3969
mp 3570 3951 3970
intro 3971
gen 3972
mp 938 3545 3973
s 218
= 156 3975
imp 3976 76
all 3977
imp 3978 76
= 7 223
imp 3980 76
all 3981
imp 3982 76
imp 3983 1695
imp 3984 76
imp 254 3985
imp 3979 3986
all 3987
all 3988
imp 3989 76
all 3990
imp 3991 76
imp 3992 76
all 3993
imp 3994 76
= 156 699
imp 3996 76
all 3997
imp 3998 76
= 7 230
imp 4000 76
all 4001
imp 4002 76
= 201 992
imp 4004 76
all 4005
imp 4006 76
+ 1263 17
= 1 4008
imp 4009 76
imp 4007 4010
imp 4011 76
imp 576 4012
imp 560 4013
imp 545 4014
imp 1637 4015
all 4016
all 4017
all 4018
all 4019
imp 4020 76
imp 1848 4021
imp 4022 76
imp 4023 76
imp 503 4024
imp 4025 76
= 25 682
imp 4027 76
all 4028
imp 4029 76
= 8 1282
imp 4030 4031
+ 682 1
= 4033 17
imp 4034 76
all 4035
imp 4036 76
imp 4037 170
imp 4038 76
imp 4032 4039
imp 4040 76
imp 4041 734
imp 4042 76
imp 4043 76
imp 714 4044
imp 4045 76
imp 4046 76
imp 1917 4047
imp 4048 76
imp 4049 76
imp 1902 4050
imp 4051 76
imp 4052 76
all 4053
imp 4054 76
imp 4055 76
all 4056
imp 4057 76
imp 4058 76
all 4059
imp 4060 76
imp 4061 76
all 4062
imp 4063 76
imp 4064 776
imp 4065 76
imp 4066 76
imp 397 4067
imp 4068 76
imp 4069 76
all 4070
imp 4071 76
imp 4072 76
all 4073
imp 4074 76
imp 1883 4075
all 4076
imp 4077 76
imp 1879 4078
imp 4079 76
imp 4080 76
imp 639 4081
imp 4082 76
imp 4083 76
all 4084
imp 4085 76
imp 4086 76
all 4087
imp 4088 76
imp 624 4089
imp 1863 4090
all 4091
all 4092
* 1980 958
s 4094
= 201 4095
imp 4096 76
all 4097
imp 4098 76
* 1640 5
+ 4100 17
= 1 4101
imp 4102 76
imp 4099 4103
imp 4104 76
imp 870 4105
imp 855 4106
imp 840 4107
imp 1979 4108
all 4109
all 4110
all 4111
all 4112
imp 4113 76
imp 1975 4114
imp 4115 76
imp 4116 76
imp 639 4117
imp 4118 76
imp 4119 76
imp 4093 4120
imp 4121 76
imp 4122 76
imp 4026 4123
imp 4124 76
imp 4125 76
all 4126
imp 4127 76
imp 4128 76
all 4129
imp 4130 76
imp 4131 76
all 4132
imp 4133 76
imp 4134 76
all 4135
imp 4136 76
imp 4137 76
all 4138
imp 4139 76
imp 4140 76
all 4141
imp 4142 76
imp 4143 76
all 4144
imp 4145 76
imp 4146 76
all 4147
imp 4148 76
imp 4149 76
imp 4003 4150
imp 4151 76
imp 254 4152
imp 3999 4153
all 4154
all 4155
imp 4156 76
all 4157
imp 4158 76
imp 4159 76
all 4160
imp 4161 76
s 536
+ 4163 1
= 4164 1220
imp 4165 76
all 4166
imp 4167 76
+ 1225 536
= 218 4169
imp 4170 76
all 4171
imp 4172 76
imp 4173 76
imp 4168 4174
imp 4175 76
imp 4176 1252
imp 4177 76
imp 4178 76
imp 503 4179
imp 4180 76
imp 4181 1424
imp 4182 76
imp 4183 76
all 4184
imp 4185 76
imp 4186 76
all 4187
imp 4188 76
imp 4189 76
all 4190
imp 4191 76
imp 4192 76
all 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
all 4199
imp 4200 76
imp 4201 76
all 4202
imp 4203 76
imp 4204 76
all 4205
imp 4206 76
imp 4207 76
imp 3848 4208
imp 4209 76
imp 4210 76
all 4211
= 201 200
imp 4213 76
all 4214
imp 4215 76
= 7 202
imp 4217 76
all 4218
imp 4219 76
imp 1196 76
all 4221
imp 4222 76
imp 4220 4223
spec 4224 17 3545
spec 79 155 3545
mp 4216 4225 4226
s 230
= 156 4228
imp 4229 76
all 4230
imp 4231 76
= 7 427
imp 4233 76
all 4234
imp 4235 76
= 201 1501
imp 4237 76
all 4238
imp 4239 76
+ 993 17
= 1 4241
imp 4242 76
imp 4240 4243
imp 4244 76
imp 576 4245
imp 560 4246
imp 545 4247
imp 1979 4248
all 4249
all 4250
all 4251
all 4252
imp 4253 76
imp 2195 4254
imp 4255 76
imp 4256 76
imp 503 4257
imp 4258 76
= 25 689
imp 4260 76
all 4261
imp 4262 76
= 8 682
imp 4263 4264
+ 689 1
= 4266 17
imp 4267 76
all 4268
imp 4269 76
imp 4270 170
imp 4271 76
imp 4265 4272
imp 4273 76
imp 4274 734
imp 4275 76
imp 4276 76
imp 714 4277
imp 4278 76
imp 4279 76
imp 2264 4280
imp 4281 76
imp 4282 76
imp 2249 4283
imp 4284 76
imp 4285 76
all 4286
imp 4287 76
imp 4288 76
all 4289
imp 4290 76
imp 4291 76
all 4292
imp 4293 76
imp 4294 76
all 4295
imp 4296 76
imp 4297 776
imp 4298 76
imp 4299 76
imp 397 4300
imp 4301 76
imp 4302 76
all 4303
imp 4304 76
imp 4305 76
all 4306
imp 4307 76
imp 2230 4308
all 4309
imp 4310 76
imp 2226 4311
imp 4312 76
imp 4313 76
imp 639 4314
imp 4315 76
imp 4316 76
all 4317
imp 4318 76
imp 4319 76
all 4320
imp 4321 76
imp 624 4322
imp 2210 4323
all 4324
all 4325
* 715 720
* 4327 1008
s 4328
= 201 4329
imp 4330 76
all 4331
imp 4332 76
* 4095 5
+ 4334 17
= 1 4335
imp 4336 76
imp 4333 4337
imp 4338 76
imp 870 4339
imp 855 4340
imp 840 4341
imp 2326 4342
all 4343
all 4344
all 4345
all 4346
imp 4347 76
imp 2322 4348
imp 4349 76
imp 4350 76
imp 639 4351
imp 4352 76
imp 4353 76
imp 4326 4354
imp 4355 76
imp 4356 76
imp 4259 4357
imp 4358 76
imp 4359 76
all 4360
imp 4361 76
imp 4362 76
all 4363
imp 4364 76
imp 4365 76
all 4366
imp 4367 76
imp 4368 76
all 4369
imp 4370 76
imp 4371 76
all 4372
imp 4373 76
imp 4374 76
all 4375
imp 4376 76
imp 4377 76
all 4378
imp 4379 76
imp 4380 76
all 4381
imp 4382 76
imp 4383 76
imp 4236 4384
imp 4385 76
imp 254 4386
imp 4232 4387
all 4388
all 4389
imp 4390 76
all 4391
imp 4392 76
imp 4393 76
all 4394
imp 4395 76
* 3975 5
s 4397
= 201 4398
imp 4399 76
all 4400
imp 4401 76
* 1 4398
+ 4403 99
= 17 4404
imp 4405 76
all 4406
imp 4407 76
imp 4408 76
imp 4402 4409
imp 4410 76
= 156 230
imp 4412 76
all 4413
imp 4414 76
imp 451 254
imp 4415 4416
all 4417
all 4418
imp 4419 76
imp 4411 4420
imp 4421 76
imp 4422 76
all 4423
imp 4424 76
imp 4425 76
all 4426
* 699 5
s 4428
= 201 4429
imp 4430 76
all 4431
imp 4432 76
* 1 4429
+ 4434 99
= 17 4435
imp 4436 76
all 4437
imp 4438 76
imp 4439 76
imp 4433 4440
imp 4441 76
= 156 427
imp 4443 76
all 4444
imp 4445 76
imp 4446 255
all 4447
all 4448
imp 4449 76
imp 4442 4450
imp 4451 76
imp 4452 76
all 4453
imp 4454 76
imp 4455 76
all 4456
imp 4457 76
imp 271 4458
imp 436 254
imp 222 4460
all 4461
all 4462
imp 4463 76
imp 217 4464
imp 4465 76
imp 4466 76
all 4467
imp 4468 76
imp 4469 76
all 4470
imp 4471 76
imp 271 4472
all 4473
= 504 232
imp 4475 76
all 4476
imp 4477 76
imp 4478 76
imp 229 4479
imp 4480 76
imp 4481 254
imp 222 4482
all 4483
all 4484
imp 4485 76
imp 217 4486
imp 4487 76
imp 4488 76
all 4489
imp 4490 76
imp 4491 76
all 4492
imp 4493 76
imp 271 4494
all 4495
all 4496
spec 275 17 3545
spec 4497 5 4498
spec 4474 99 4499
spec 4459 1 4500
mp 271 4501 3545
= 156 806
imp 4503 76
all 4504
imp 4505 76
= 7 504
imp 4507 76
all 4508
imp 4509 76
* 992 333
s 4511
= 506 4512
imp 4513 76
all 4514
imp 4515 76
* 1 4512
+ 4517 504
= 218 4518
imp 4519 76
all 4520
imp 4521 76
imp 4522 76
imp 4516 4523
imp 4524 76
= 201 1864
imp 4526 76
all 4527
imp 4528 76
+ 1502 17
= 1 4530
imp 4531 76
imp 4529 4532
imp 4533 76
imp 576 4534
imp 560 4535
imp 545 4536
imp 2326 4537
all 4538
all 4539
all 4540
all 4541
imp 4542 76
imp 4525 4543
imp 4544 76
imp 4545 76
imp 503 4546
imp 4547 76
s 1052
* 4549 5
s 4550
= 201 4551
imp 4552 76
all 4553
imp 4554 76
* 1 4551
+ 4556 99
= 17 4557
imp 4558 76
all 4559
imp 4560 76
imp 4561 76
imp 4555 4562
imp 4563 76
= 7 661
imp 4565 76
all 4566
imp 4567 76
* 529 1016
+ 4569 223
s 4570
* 4571 2240
s 4572
= 332 4573
imp 4574 76
all 4575
imp 4576 76
* 1 4573
+ 4578 114
= 2540 4579
imp 4580 76
all 4581
imp 4582 76
imp 4583 76
imp 4577 4584
imp 4585 76
* 4571 1530
s 4587
= 201 4588
imp 4589 76
all 4590
imp 4591 76
* 1 4588
+ 4593 99
= 1893 4594
imp 4595 76
all 4596
imp 4597 76
imp 4598 76
imp 4592 4599
imp 4600 76
= 25 665
imp 4602 76
all 4603
imp 4604 76
= 8 689
imp 4605 4606
+ 665 1
= 4608 17
imp 4609 76
all 4610
imp 4611 76
imp 4612 170
imp 4613 76
imp 4607 4614
imp 4615 76
imp 4616 734
imp 4617 76
imp 4618 76
imp 714 4619
imp 4620 76
imp 4621 76
imp 4601 4622
imp 4623 76
imp 4624 76
imp 4586 4625
imp 4626 76
imp 4627 76
all 4628
imp 4629 76
imp 4630 76
all 4631
imp 4632 76
imp 4633 76
all 4634
imp 4635 76
imp 4636 76
all 4637
imp 4638 76
imp 4639 776
imp 4640 76
imp 4641 76
imp 397 4642
imp 4643 76
imp 4644 76
all 4645
imp 4646 76
imp 4647 76
all 4648
imp 4649 76
imp 4568 4650
all 4651
imp 4652 76
imp 4564 4653
imp 4654 76
imp 4655 76
imp 639 4656
imp 4657 76
imp 4658 76
all 4659
imp 4660 76
imp 4661 76
all 4662
imp 4663 76
imp 624 4664
imp 2533 4665
all 4666
all 4667
* 1052 715
* 4669 720
s 4670
= 201 4671
imp 4672 76
all 4673
imp 4674 76
* 4329 5
+ 4676 17
= 1 4677
imp 4678 76
imp 4675 4679
imp 4680 76
imp 870 4681
imp 855 4682
imp 840 4683
imp 2626 4684
all 4685
all 4686
all 4687
all 4688
imp 4689 76
imp 2622 4690
imp 4691 76
imp 4692 76
imp 639 4693
imp 4694 76
imp 4695 76
imp 4668 4696
imp 4697 76
imp 4698 76
imp 4548 4699
imp 4700 76
imp 4701 76
all 4702
imp 4703 76
imp 4704 76
all 4705
imp 4706 76
imp 4707 76
all 4708
imp 4709 76
imp 4710 76
all 4711
imp 4712 76
imp 4713 76
all 4714
imp 4715 76
imp 4716 76
all 4717
imp 4718 76
imp 4719 76
all 4720
imp 4721 76
imp 4722 76
all 4723
imp 4724 76
imp 4725 76
imp 4510 4726
imp 4727 76
imp 254 4728
imp 4506 4729
all 4730
all 4731
imp 4732 76
all 4733
imp 4734 76
imp 4735 76
all 4736
imp 4737 76
= 156 505
imp 4739 76
all 4740
imp 4741 76
= 7 529
imp 4743 76
all 4744
imp 4745 76
* 1501 333
s 4747
= 506 4748
imp 4749 76
all 4750
imp 4751 76
* 1 4748
+ 4753 504
= 218 4754
imp 4755 76
all 4756
imp 4757 76
imp 4758 76
imp 4752 4759
imp 4760 76
= 201 2211
imp 4762 76
all 4763
imp 4764 76
+ 1865 17
= 1 4766
imp 4767 76
imp 4765 4768
imp 4769 76
imp 576 4770
imp 560 4771
imp 545 4772
imp 2626 4773
all 4774
all 4775
all 4776
all 4777
imp 4778 76
imp 4761 4779
imp 4780 76
imp 4781 76
imp 503 4782
imp 4783 76
= 156 1052
imp 4785 76
all 4786
imp 4787 76
s 661
* 4789 5
s 4790
= 201 4791
imp 4792 76
all 4793
imp 4794 76
* 1 4791
+ 4796 99
= 17 4797
imp 4798 76
all 4799
imp 4800 76
imp 4801 76
imp 4795 4802
imp 4803 76
= 7 1282
imp 4805 76
all 4806
imp 4807 76
* 529 1023
+ 4809 223
s 4810
* 4811 2540
s 4812
= 332 4813
imp 4814 76
all 4815
imp 4816 76
* 1 4813
+ 4818 114
= 2806 4819
imp 4820 76
all 4821
imp 4822 76
imp 4823 76
imp 4817 4824
imp 4825 76
* 4811 1893
s 4827
= 201 4828
imp 4829 76
all 4830
imp 4831 76
* 1 4828
+ 4833 99
= 2240 4834
imp 4835 76
all 4836
imp 4837 76
imp 4838 76
imp 4832 4839
imp 4840 76
= 25 672
imp 4842 76
all 4843
imp 4844 76
= 8 665
imp 4845 4846
+ 672 1
= 4848 17
imp 4849 76
all 4850
imp 4851 76
imp 4852 170
imp 4853 76
imp 4847 4854
imp 4855 76
imp 4856 734
imp 4857 76
imp 4858 76
imp 714 4859
imp 4860 76
imp 4861 76
imp 4841 4862
imp 4863 76
imp 4864 76
imp 4826 4865
imp 4866 76
imp 4867 76
all 4868
imp 4869 76
imp 4870 76
all 4871
imp 4872 76
imp 4873 76
all 4874
imp 4875 76
imp 4876 76
all 4877
imp 4878 76
imp 4879 776
imp 4880 76
imp 4881 76
imp 397 4882
imp 4883 76
imp 4884 76
all 4885
imp 4886 76
imp 4887 76
all 4888
imp 4889 76
imp 4808 4890
all 4891
imp 4892 76
imp 4804 4893
imp 4894 76
imp 4895 76
imp 639 4896
imp 4897 76
imp 4898 76
all 4899
imp 4900 76
imp 4901 76
all 4902
imp 4903 76
imp 624 4904
imp 4788 4905
all 4906
all 4907
= 807 1866
imp 4909 76
all 4910
imp 4911 76
+ 1871 427
= 17 4913
imp 4914 76
all 4915
imp 4916 76
imp 4917 76
imp 4912 4918
imp 4919 76
= 332 1282
imp 4921 76
all 4922
imp 4923 76
* 661 1052
* 4925 715
s 4926
= 201 4927
imp 4928 76
all 4929
imp 4930 76
* 4671 5
+ 4932 17
= 1 4933
imp 4934 76
imp 4931 4935
imp 4936 76
imp 870 4937
imp 855 4938
imp 840 4939
imp 4924 4940
all 4941
all 4942
all 4943
all 4944
imp 4945 76
imp 4920 4946
imp 4947 76
imp 4948 76
imp 639 4949
imp 4950 76
imp 4951 76
imp 4908 4952
imp 4953 76
imp 4954 76
imp 4784 4955
imp 4956 76
imp 4957 76
all 4958
imp 4959 76
imp 4960 76
all 4961
imp 4962 76
imp 4963 76
all 4964
imp 4965 76
imp 4966 76
all 4967
imp 4968 76
imp 4969 76
all 4970
imp 4971 76
imp 4972 76
all 4973
imp 4974 76
imp 4975 76
all 4976
imp 4977 76
imp 4978 76
all 4979
imp 4980 76
imp 4981 76
imp 4746 4982
imp 4983 76
imp 254 4984
imp 4742 4985
all 4986
all 4987
imp 4988 76
all 4989
imp 4990 76
imp 4991 76
all 4992
imp 4993 76
= 333 247
imp 4995 76
all 4996
imp 4997 76
imp 4998 76
imp 245 4999
imp 5000 76
imp 5001 4728
imp 4506 5002
all 5003
all 5004
imp 5005 76
all 5006
imp 5007 76
spec 4992 5 3545
spec 5006 1 3545
= 5 223
imp 5011 76
= 201 427
imp 5013 76
all 5014
imp 5015 76
* 200 223
s 5017
= 7 5018
imp 5019 76
all 5020
imp 5021 76
* 1 5018
+ 5023 5
= 230 5024
imp 5025 76
all 5026
imp 5027 76
imp 5028 76
imp 5022 5029
imp 5030 76
s 529
+ 5032 1
= 5033 4512
imp 5034 76
all 5035
imp 5036 76
+ 4517 529
= 218 5038
imp 5039 76
all 5040
imp 5041 76
imp 5042 76
imp 5037 5043
imp 5044 76
imp 5045 4543
imp 5046 76
imp 5047 76
imp 503 5048
imp 5049 76
imp 5050 4699
imp 5051 76
imp 5052 76
all 5053
imp 5054 76
imp 5055 76
all 5056
imp 5057 76
imp 5058 76
all 5059
imp 5060 76
imp 5061 76
all 5062
imp 5063 76
imp 5064 76
all 5065
imp 5066 76
imp 5067 76
all 5068
imp 5069 76
imp 5070 76
all 5071
imp 5072 76
imp 5073 76
all 5074
imp 5075 76
imp 5076 76
imp 4510 5077
imp 5078 76
imp 5031 5079
imp 5016 5080
= 156 504
imp 5082 76
all 5083
imp 5084 76
imp 436 4984
imp 5085 5086
all 5087
spec 5088 5 3545
spec 5081 1 5089
mp 4415 5090 3545
imp 436 624
imp 5085 5092
all 5093
all 5094
= 156 529
imp 5096 76
all 5097
imp 5098 76
* 155 427
s 5100
= 7 5101
imp 5102 76
all 5103
imp 5104 76
* 1 5101
+ 5106 5
= 504 5107
imp 5108 76
all 5109
imp 5110 76
imp 5111 76
imp 5105 5112
imp 5113 76
imp 5114 451
imp 5099 5115
all 5116
all 5117
imp 409 5031
imp 5016 5119
imp 5118 5120
= 156 536
imp 5122 76
all 5123
imp 5124 76
* 155 504
s 5126
= 7 5127
imp 5128 76
all 5129
imp 5130 76
* 1 5127
+ 5132 5
= 529 5133
imp 5134 76
all 5135
imp 5136 76
imp 5137 76
imp 5131 5138
imp 5139 76
imp 5140 239
imp 5125 5141
all 5142
all 5143
imp 624 436
imp 5085 5145
imp 5144 5146
all 5147
* 155 529
s 5149
= 7 5150
imp 5151 76
all 5152
imp 5153 76
* 1 5150
+ 5155 5
= 536 5156
imp 5157 76
all 5158
imp 5159 76
imp 5160 76
imp 5154 5161
imp 5162 76
imp 5163 436
imp 420 5164
all 5165
all 5166
imp 451 5114
imp 459 5168
imp 5167 5169
all 5170
all 5171
* 155 536
s 5173
= 7 5174
imp 5175 76
all 5176
imp 5177 76
v n13
* 1 5174
+ 5180 5
= 5179 5181
imp 5182 76
all 5183
imp 5184 76
imp 5185 76
imp 5178 5186
imp 5187 76
= 504 444
imp 5189 76
all 5190
imp 5191 76
imp 5192 76
imp 442 5193
imp 5194 76
imp 5188 5195
imp 420 5196
all 5197
all 5198
= 230 467
imp 5200 76
all 5201
imp 5202 76
imp 5203 76
imp 465 5204
imp 5205 76
imp 5206 5140
imp 459 5207
imp 5199 5208
all 5209
all 5210
all 5211
* 155 5179
s 5213
= 7 5214
imp 5215 76
all 5216
imp 5217 76
* 1 5214
+ 5219 5
= 3597 5220
imp 5221 76
all 5222
imp 5223 76
imp 5224 76
imp 5218 5225
imp 5226 76
imp 5227 451
imp 420 5228
all 5229
all 5230
imp 474 5163
imp 459 5232
imp 5231 5233
all 5234
all 5235
all 5236
all 5237
= 507 429
imp 5239 76
all 5240
imp 5241 76
imp 5242 76
imp 426 5243
imp 5244 76
imp 5245 451
imp 420 5246
all 5247
all 5248
= 5179 444
imp 5250 76
all 5251
imp 5252 76
imp 5253 76
imp 442 5254
imp 5255 76
imp 474 5256
imp 459 5257
imp 5249 5258
all 5259
all 5260
all 5261
all 5262
all 5263
spec 483 218 3545
spec 5264 333 5265
spec 5238 99 5266
spec 5212 17 5267
spec 5172 223 5268
spec 5148 5 5269
spec 5121 1 5270
mp 5095 5271 3545
mp 4415 5272 3545
mp 254 5273 3545
mp 451 5091 5274
intro 5275
= 25 230
imp 5277 76
all 5278
imp 5279 76
= 17 1
imp 5281 76
imp 5282 3914
imp 108 5283
spec 194 5 3545
spec 5284 223 5285
= 201 6
imp 5287 76
all 5288
imp 5289 76
imp 5290 108
spec 278 5 3545
spec 5291 223 5292
mp 4232 5293 3545
mp 5280 5286 5294
mp 5012 5295 3545
mp 4415 5276 5296
mp 4386 3545 5297
intro 5298
= 807 4512
imp 5300 76
all 5301
imp 5302 76
+ 4517 427
= 218 5304
imp 5305 76
all 5306
imp 5307 76
imp 5308 76
imp 5303 5309
imp 5310 76
imp 5311 4543
imp 5312 76
imp 5313 76
imp 503 5314
imp 5315 76
= 506 1503
imp 5317 76
all 5318
imp 5319 76
+ 1508 504
= 17 5321
imp 5322 76
all 5323
imp 5324 76
imp 5325 76
imp 5320 5326
imp 5327 76
imp 5328 4690
imp 5329 76
imp 5330 76
imp 639 5331
imp 5332 76
imp 5333 76
imp 4668 5334
imp 5335 76
imp 5336 76
imp 5316 5337
imp 5338 76
imp 5339 76
all 5340
imp 5341 76
imp 5342 76
all 5343
imp 5344 76
imp 5345 76
all 5346
imp 5347 76
imp 5348 76
all 5349
imp 5350 76
imp 5351 76
all 5352
imp 5353 76
imp 5354 76
all 5355
imp 5356 76
imp 5357 76
all 5358
imp 5359 76
imp 5360 76
all 5361
imp 5362 76
imp 5363 76
imp 5085 5364
imp 5365 76
= 1 17
refl 5
law 5368
subst 5367 5 223 3545 5369
+ 578 1
= 5371 4512
imp 5372 76
all 5373
imp 5374 76
+ 4517 577
= 218 5376
imp 5377 76
all 5378
imp 5379 76
imp 5380 76
imp 5375 5381
imp 5382 76
imp 5383 4543
imp 5384 76
imp 5385 76
imp 503 5386
imp 5387 76
imp 5388 4699
imp 5389 76
imp 5390 76
all 5391
imp 5392 76
imp 5393 76
all 5394
imp 5395 76
imp 5396 76
all 5397
imp 5398 76
imp 5399 76
all 5400
imp 5401 76
imp 5402 76
all 5403
imp 5404 76
imp 5405 76
all 5406
imp 5407 76
imp 5408 76
all 5409
imp 5410 76
imp 5411 76
all 5412
imp 5413 76
imp 5414 76
imp 4510 5415
imp 5416 76
* 4228 99
s 5418
= 7 5419
imp 5420 76
all 5421
imp 5422 76
* 1 5419
+ 5424 5
= 114 5425
imp 5426 76
all 5427
imp 5428 76
imp 5429 76
imp 5423 5430
imp 5431 76
+ 334 1
= 5433 5419
imp 5434 76
all 5435
imp 5436 76
+ 5424 333
= 114 5438
imp 5439 76
all 5440
imp 5441 76
imp 5442 76
imp 5437 5443
imp 5444 76
+ 3975 1
* 806 114
s 5447
= 5446 5448
imp 5449 76
all 5450
imp 5451 76
* 1 5448
+ 5453 218
= 333 5454
imp 5455 76
all 5456
imp 5457 76
imp 5458 76
imp 5452 5459
imp 5460 76
= 7 5448
imp 5462 76
all 5463
imp 5464 76
+ 5453 5
= 333 5466
imp 5467 76
all 5468
imp 5469 76
imp 5470 76
imp 5465 5471
imp 5472 76
= 333 1
imp 5473 5474
imp 5461 5475
* 505 333
s 5477
= 156 5478
imp 5479 76
all 5480
imp 5481 76
* 1 5478
+ 5483 17
= 218 5484
imp 5485 76
all 5486
imp 5487 76
imp 5488 76
imp 5482 5489
imp 5490 76
= 7 5478
imp 5492 76
all 5493
imp 5494 76
+ 5483 5
= 218 5496
imp 5497 76
all 5498
imp 5499 76
imp 5500 76
imp 5495 5501
imp 5502 76
imp 5503 91
imp 5491 5504
all 5505
* 200 218
s 5507
= 156 5508
imp 5509 76
all 5510
imp 5511 76
* 1 5508
+ 5513 17
= 223 5514
imp 5515 76
all 5516
imp 5517 76
imp 5518 76
imp 5512 5519
imp 5520 76
= 7 5508
imp 5522 76
all 5523
imp 5524 76
+ 5513 5
= 223 5526
imp 5527 76
all 5528
imp 5529 76
imp 5530 76
imp 5525 5531
imp 5532 76
imp 5533 91
imp 5521 5534
all 5535
all 5536
= 230 390
imp 5538 76
all 5539
imp 5540 76
imp 5541 76
imp 388 5542
imp 5543 76
= 230 402
imp 5545 76
all 5546
imp 5547 76
imp 5548 76
imp 401 5549
imp 5550 76
imp 5551 91
imp 5544 5552
all 5553
all 5554
all 5555
spec 415 99 3545
spec 5556 17 5557
spec 5537 223 5558
spec 5506 114 5559
spec 5476 1 5560
mp 5445 5561 3545
* 6 114
s 5563
= 156 5564
imp 5565 76
all 5566
imp 5567 76
* 1 5564
+ 5569 17
= 333 5570
imp 5571 76
all 5572
imp 5573 76
imp 5574 76
imp 5568 5575
imp 5576 76
subst 5577 5 223 3545 3545
mp 5432 5562 5578
subst 5417 114 1 5579 3545
subst 5366 223 5 5370 5580
mp 4386 3545 5581
intro 5582
mp 5012 5299 5583
intro 5584
dne 5585
intro 5586
intro 5587
gen 5588
gen 5589
mp 4390 5010 5590
intro 5591
mp 5008 5009 5592
intro 5593
intro 5594
mp 4419 3545 3545
intro 5596
intro 5597
mp 4421 3545 5598
intro 5599
dne 5600
mp 4419 5595 5601
intro 5602
mp 4411 3545 3545
intro 5604
intro 5605
mp 4421 3545 5606
intro 5607
dne 5608
mp 4411 5603 5609
intro 5610
mp 4422 5611 3545
mp 4994 3545 5612
intro 5613
gen 5614
mp 4424 3545 5615
intro 5616
dne 5617
mp 4738 3545 5618
intro 5619
gen 5620
mp 4427 4502 5621
intro 5622
dne 5623
mp 4396 3545 5624
intro 5625
gen 5626
mp 4212 4227 5627
intro 5628
dne 5629
mp 4162 3545 5630
intro 5631
gen 5632
mp 1202 3545 5633
intro 5634
dne 5635
mp 3995 3545 5636
intro 5637
gen 5638
mp 1205 3974 5639
intro 5640
dne 5641
intro 5642
intro 5643
gen 5644
mp 3588 3946 5645
intro 5646
gen 5647
gen 5648
gen 5649
gen 5650
gen 5651
gen 5652
gen 5653
gen 5654
gen 5655
mp 1218 3566 5656
intro 5657
imp 5031 76
all 5659
imp 436 76
all 5661
imp 5662 76
= 504 247
imp 5664 76
all 5665
imp 5666 76
imp 5667 76
imp 245 5668
imp 5669 76
imp 5670 76
all 5671
imp 5672 76
all 5673
spec 323 218 3545
spec 5674 333 5675
spec 5663 5 5676
= 156 5018
imp 5678 76
all 5679
imp 5680 76
+ 5023 17
= 230 5682
imp 5683 76
all 5684
imp 5685 76
imp 5686 76
imp 5681 5687
imp 5688 76
* 202 230
s 5690
= 7 5691
imp 5692 76
all 5693
imp 5694 76
* 1 5691
+ 5696 5
= 427 5697
imp 5698 76
all 5699
imp 5700 76
imp 5701 76
imp 5695 5702
imp 5703 76
* 200 333
s 5705
= 156 5706
imp 5707 76
all 5708
imp 5709 76
* 1 5706
+ 5711 17
= 218 5712
imp 5713 76
all 5714
imp 5715 76
imp 5716 76
imp 5710 5717
imp 5718 76
= 7 5706
imp 5720 76
all 5721
imp 5722 76
+ 5711 5
= 218 5724
imp 5725 76
all 5726
imp 5727 76
imp 5728 76
imp 5723 5729
imp 5730 76
* 202 218
s 5732
= 156 5733
imp 5734 76
all 5735
imp 5736 76
* 1 5733
+ 5738 17
= 223 5739
imp 5740 76
all 5741
imp 5742 76
imp 5743 76
imp 5737 5744
imp 5745 76
= 7 5733
imp 5747 76
all 5748
imp 5749 76
+ 5738 5
= 223 5751
imp 5752 76
all 5753
imp 5754 76
imp 5755 76
imp 5750 5756
imp 5757 76
imp 5758 91
imp 5746 5759
* 334 223
s 5761
= 156 5762
imp 5763 76
all 5764
imp 5765 76
* 1 5762
+ 5767 17
= 230 5768
imp 5769 76
all 5770
imp 5771 76
imp 5772 76
imp 5766 5773
imp 5774 76
= 7 5762
imp 5776 76
all 5777
imp 5778 76
+ 5767 5
= 230 5780
imp 5781 76
all 5782
imp 5783 76
imp 5784 76
imp 5779 5785
imp 5786 76
imp 5787 91
imp 5775 5788
all 5789
* 200 230
s 5791
= 156 5792
imp 5793 76
all 5794
imp 5795 76
* 1 5792
+ 5797 17
= 427 5798
imp 5799 76
all 5800
imp 5801 76
imp 5802 76
imp 5796 5803
imp 5804 76
= 7 5792
imp 5806 76
all 5807
imp 5808 76
+ 5797 5
= 427 5810
imp 5811 76
all 5812
imp 5813 76
imp 5814 76
imp 5809 5815
imp 5816 76
imp 5817 91
imp 5805 5818
all 5819
all 5820
= 504 390
imp 5822 76
all 5823
imp 5824 76
imp 5825 76
imp 388 5826
imp 5827 76
= 504 402
imp 5829 76
all 5830
imp 5831 76
imp 5832 76
imp 401 5833
imp 5834 76
imp 5835 91
imp 5828 5836
all 5837
all 5838
all 5839
spec 415 333 3545
spec 5840 114 5841
spec 5821 17 5842
spec 5790 1 5843
spec 5760 5 5844
= 201 114
imp 5846 76
all 5847
imp 5848 76
= 332 333
imp 5850 76
all 5851
imp 5852 76
imp 5704 5758
imp 5853 5854
imp 5114 239
imp 222 5856
all 5857
spec 5858 17 3545
spec 5855 1 5859
mp 5849 5860 3545
mp 5031 5861 3545
mp 5731 5845 5862
mp 5719 5863 3545
subst 5704 1 5 5864 3545
mp 5689 3545 5865
intro 5866
gen 5867
mp 5660 5677 5868
intro 5869
dne 5870
intro 5871
intro 5872
intro 5873
gen 5874
gen 5875
gen 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 484 5658 5881
intro 5882
* 384 1
+ 5884 5
= 5885 333
imp 5886 76
all 5887
imp 5888 76
imp 5889 76
imp 401 5890
imp 5891 76
+ 5884 17
= 5893 333
imp 5894 76
all 5895
imp 5896 76
imp 5897 76
imp 388 5898
imp 5899 76
= 201 842
imp 5901 76
all 5902
imp 5903 76
* 842 1
+ 5905 99
= 5906 218
imp 5907 76
all 5908
imp 5909 76
imp 5910 76
imp 5904 5911
imp 5912 76
= 7 842
imp 5914 76
all 5915
imp 5916 76
+ 5905 5
= 5918 218
imp 5919 76
all 5920
imp 5921 76
imp 5922 76
imp 5917 5923
imp 5924 76
imp 5925 5281
imp 5913 5926
* 334 218
s 5928
= 156 5929
imp 5930 76
all 5931
imp 5932 76
* 5929 1
+ 5934 17
= 5935 223
imp 5936 76
all 5937
imp 5938 76
imp 5939 76
imp 5933 5940
imp 5941 76
= 7 5929
imp 5943 76
all 5944
imp 5945 76
+ 5934 5
= 5947 223
imp 5948 76
all 5949
imp 5950 76
imp 5951 76
imp 5946 5952
imp 5953 76
imp 5954 91
imp 5942 5955
all 5956
= 357 230
imp 5958 76
all 5959
imp 5960 76
imp 5961 76
imp 356 5962
imp 5963 76
= 292 230
imp 5965 76
all 5966
imp 5967 76
imp 5968 76
imp 290 5969
imp 5970 76
imp 5971 91
imp 5964 5972
all 5973
all 5974
spec 376 114 3545
spec 5975 240 5976
spec 5957 5 5977
spec 5927 1 5978
+ 847 5
= 218 5980
imp 5981 76
all 5982
imp 5983 76
imp 5984 76
imp 5917 5985
imp 5986 76
imp 5987 5925
* 438 1
+ 5989 5
= 5990 223
imp 5991 76
all 5992
imp 5993 76
imp 5994 76
imp 442 5995
imp 5996 76
imp 451 5997
all 5998
= 230 247
imp 6000 76
all 6001
imp 6002 76
imp 6003 76
imp 245 6004
imp 6005 76
= 306 230
imp 6007 76
all 6008
imp 6009 76
imp 6010 76
imp 245 6011
imp 6012 76
imp 6006 6013
all 6014
all 6015
spec 381 114 3545
spec 6016 99 6017
spec 5999 17 6018
spec 5988 5 6019
mp 397 6020 3545
mp 5900 5979 6021
spec 5988 1 6019
mp 409 6023 3545
mp 5892 6022 6024
intro 6025
intro 6026
gen 6027
gen 6028
gen 6029
gen 6030
gen 6031
mp 416 5883 6032
intro 6033
mp 245 3545 3545
intro 6035
intro 6036
mp 253 3545 6037
intro 6038
dne 6039
mp 245 3545 6040
mp 251 3545 3545
intro 6042
intro 6043
mp 253 3545 6044
intro 6045
dne 6046
spec 5895 1 3545
* 384 5
+ 6049 17
= 6050 1
= 1 333
refl 114
law 6053
subst 6052 114 247 3545 6054
= 6050 42
= 5884 389
spec 59 241 3545
spec 6057 1 6058
refl 306
law 6060
subst 6056 305 246 6059 6061
subst 6051 247 114 6055 6062
mp 307 6048 6063
intro 6064
mp 5897 3545 6065
intro 6066
gen 6067
mp 250 6047 6068
intro 6069
dne 6070
mp 310 6041 6071
intro 6072
intro 6073
gen 6074
gen 6075
gen 6076
gen 6077
mp 382 6034 6078
intro 6079
imp 343 76
all 6081
= 99 17
+ 203 17
= 339 6084
+ 1 114
+ 1 99
= 6086 6087
= 114 99
imp 6088 6089
+ 1 333
= 6091 13
= 333 5
imp 6092 6093
all 6094
spec 46 99 3545
spec 6095 17 6096
spec 6090 203 6097
* 334 17
+ 6099 114
= 6100 1
= 218 1
* 334 1
+ 6103 99
+ 6099 99
= 6104 6105
= 1 5
= 8 99
imp 6108 76
all 6109
imp 6110 76
imp 6111 5281
imp 108 6112
spec 198 5 3545
spec 6113 1 6114
= 201 334
imp 6116 76
all 6117
imp 6118 76
= 332 3975
imp 6120 76
all 6121
imp 6122 76
* 334 5
+ 6124 99
= 6125 218
+ 6103 114
= 6127 218
imp 6128 183
imp 6126 6129
imp 6123 6130
= 5433 699
imp 6132 76
all 6133
imp 6134 76
+ 4397 114
= 6136 223
* 3975 1
+ 6138 333
= 6139 223
imp 6140 183
imp 6137 6141
imp 6135 6142
all 6143
= 5446 4228
imp 6145 76
all 6146
imp 6147 76
+ 4428 333
= 6149 230
* 699 1
+ 6151 17
= 6152 230
imp 6153 183
imp 6150 6154
imp 6148 6155
all 6156
all 6157
= 332 806
imp 6159 76
all 6160
imp 6161 76
* 4228 5
+ 6163 99
= 6164 427
* 4228 1
+ 6166 17
= 6167 427
imp 6168 183
imp 6165 6169
imp 6162 6170
all 6171
all 6172
all 6173
= 339 504
= 342 504
imp 6176 183
imp 6175 6177
imp 338 6178
all 6179
all 6180
all 6181
all 6182
spec 351 333 3545
spec 6183 114 6184
spec 6174 17 6185
spec 6158 99 6186
spec 6144 1 6187
spec 6131 5 6188
mp 6119 6189 3545
mp 343 6190 3545
mp 340 6191 3545
mp 95 6115 6192
= 5433 3975
imp 6194 76
all 6195
imp 6196 76
= 6100 218
= 6104 218
imp 6199 6111
imp 6198 6200
imp 6197 6201
= 5446 699
imp 6203 76
all 6204
imp 6205 76
+ 4397 333
= 6207 223
+ 6138 114
= 6209 223
imp 6210 183
imp 6208 6211
imp 6206 6212
all 6213
+ 699 1
= 6215 4228
imp 6216 76
all 6217
imp 6218 76
+ 4428 218
= 6220 230
imp 6221 6154
imp 6219 6222
all 6223
all 6224
spec 6174 99 6185
spec 6225 17 6226
spec 6214 5 6227
spec 6202 1 6228
mp 338 6229 3545
mp 340 6230 3545
mp 343 6231 3545
mp 183 6193 6232
subst 5367 5 1 6233 5369
refl 1
law 6235
subst 6107 1 5 6234 6236
refl 6084
law 6238
subst 6106 5 1 6237 6239
= 1 6125
refl 342
law 6242
subst 6241 342 333 3545 6243
subst 6102 342 6084 6240 6244
subst 6101 333 6084 6245 3545
mp 6085 6098 6246
mp 6083 3545 6247
intro 6248
gen 6249
mp 6082 3545 6250
intro 6251
dne 6252
mp 37 3545 6253
intro 6254
gen 6255
mp 360 3545 6256
intro 6257
dne 6258
intro 6259
mp 368 3545 3545
intro 6261
intro 6262
mp 370 3545 6263
intro 6264
dne 6265
mp 368 6260 6266
intro 6267
mp 290 3545 3545
intro 6269
intro 6270
mp 370 3545 6271
intro 6272
dne 6273
mp 290 6268 6274
intro 6275
mp 371 6276 3545
intro 6277
mp 361 3545 3545
intro 6279
intro 6280
mp 363 3545 6281
intro 6282
dne 6283
mp 361 6278 6284
intro 6285
mp 356 3545 3545
intro 6287
intro 6288
mp 363 3545 6289
intro 6290
dne 6291
mp 356 6286 6292
intro 6293
mp 364 6294 3545
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
mp 377 6080 6301
intro 6302
s 6100
+ 6304 1
= 6305 6100
imp 6306 76
all 6307
imp 6308 76
spec 168 339 3545
+ 6125 1
= 6311 6100
imp 6312 76
all 6313
imp 6314 76
= 6305 6125
imp 6316 76
all 6317
imp 6318 76
* 3975 99
+ 6320 333
s 6321
+ 6322 1
* 3975 17
+ 6324 114
= 6323 6325
imp 6326 76
all 6327
imp 6328 76
+ 6325 1
= 6330 5
imp 6331 76
all 6332
imp 6333 76
= 6323 5
imp 6335 76
all 6336
imp 6337 76
imp 6334 6338
imp 6329 6339
* 699 114
+ 6341 218
s 6342
+ 6343 1
= 6344 17
imp 6345 76
all 6346
imp 6347 76
= 6344 5
imp 6349 76
all 6350
imp 6351 76
imp 95 6352
imp 6348 6353
all 6354
s 339
spec 112 6356 3545
spec 6355 342 6357
spec 6340 339 6358
+ 6099 334
+ 6360 1
= 6361 6125
imp 6362 76
all 6363
imp 6364 76
= 6305 6360
imp 6366 76
all 6367
imp 6368 76
+ 6320 3975
= 6323 6370
imp 6371 76
all 6372
imp 6373 76
+ 6370 1
= 6375 5
imp 6376 76
all 6377
imp 6378 76
imp 6379 6338
imp 6374 6380
+ 203 202
spec 6355 6382 6357
spec 6381 342 6383
+ 6099 202
+ 6385 1
= 6386 6360
imp 6387 76
all 6388
imp 6389 76
= 6305 6385
imp 6391 76
all 6392
imp 6393 76
+ 6320 334
= 6323 6395
imp 6396 76
all 6397
imp 6398 76
+ 6395 1
= 6400 5
imp 6401 76
all 6402
imp 6403 76
imp 6404 6338
imp 6399 6405
+ 203 200
spec 6355 6407 6357
spec 6406 6382 6408
= 6356 6407
= 6304 1
imp 6411 6338
spec 97 6356 3545
spec 6412 6407 6413
= 1 6385
addS 203 99
law 6416
refl 6407
law 6418
subst 6415 6407 6356 6417 6419
mp 6410 6414 6420
mp 6394 6409 6421
+ 6099 1
= 6423 6099
imp 6424 76
all 6425
imp 6426 76
+ 6320 1
= 6428 6320
imp 6429 76
all 6430
imp 6431 76
= 5433 5
imp 6433 76
all 6434
imp 6435 76
+ 6320 5
= 6400 6437
imp 6438 76
all 6439
imp 6440 76
imp 6436 6441
imp 6432 6442
+ 6341 1
= 6444 6341
imp 6445 76
all 6446
imp 6447 76
+ 6341 17
+ 6449 1
+ 6341 5
= 6450 6451
imp 6452 76
all 6453
imp 6454 76
imp 95 6455
imp 6448 6456
all 6457
* 4228 333
+ 6459 1
= 6460 99
imp 6461 76
all 6462
imp 6463 76
+ 6459 17
+ 6465 1
= 6466 122
imp 6467 76
all 6468
imp 6469 76
imp 95 6470
imp 6464 6471
all 6472
all 6473
spec 131 203 3545
spec 6474 203 6475
spec 6458 200 6476
spec 6443 202 6477
spec 79 203 3545
mp 6427 6478 6479
mp 338 6480 3545
mp 6390 6422 6481
mp 6369 6384 6482
+ 6124 1
= 6484 6125
imp 6485 76
all 6486
imp 6487 76
= 6361 6124
imp 6489 76
all 6490
imp 6491 76
= 6375 6324
imp 6493 76
all 6494
imp 6495 76
+ 6324 1
= 6497 5
imp 6498 76
all 6499
imp 6500 76
imp 6501 6379
imp 6496 6502
+ 6341 699
+ 6504 1
= 6505 17
imp 6506 76
all 6507
imp 6508 76
= 6505 5
imp 6510 76
all 6511
imp 6512 76
imp 95 6513
imp 6509 6514
all 6515
spec 112 6382 3545
spec 6516 341 6517
spec 6503 342 6518
* 334 155
+ 6520 1
= 6521 6124
imp 6522 76
all 6523
imp 6524 76
= 6361 6520
imp 6526 76
all 6527
imp 6528 76
* 3975 200
= 6375 6530
imp 6531 76
all 6532
imp 6533 76
+ 6530 1
= 6535 5
imp 6536 76
all 6537
imp 6538 76
imp 6539 6379
imp 6534 6540
* 202 6
spec 6516 6542 6517
spec 6541 341 6543
= 6382 6542
= 6360 1
imp 6546 6379
spec 97 6382 3545
spec 6547 6542 6548
= 1 6520
mulS 202 5
law 6551
refl 6542
law 6553
subst 6550 6542 6382 6552 6554
mp 6545 6549 6555
mp 6529 6544 6556
= 5433 334
imp 6558 76
all 6559
imp 6560 76
= 5446 3975
imp 6562 76
all 6563
imp 6564 76
= 6535 4397
imp 6566 76
all 6567
imp 6568 76
imp 3914 6569
imp 6565 6570
= 6215 699
imp 6572 76
all 6573
imp 6574 76
* 699 17
+ 6576 1
= 6577 4428
imp 6578 76
all 6579
imp 6580 76
imp 95 6581
imp 6575 6582
all 6583
+ 4228 1
= 6585 99
imp 6586 76
all 6587
imp 6588 76
* 4228 17
+ 6590 1
= 6591 135
imp 6592 76
all 6593
imp 6594 76
imp 95 6595
imp 6589 6596
all 6597
all 6598
spec 144 202 3545
spec 6599 202 6600
spec 6584 6 6601
spec 6571 1 6602
spec 79 202 3545
mp 6561 6603 6604
mp 191 6605 3545
mp 6525 6557 6606
mp 6492 6519 6607
= 342 342
spec 6486 17 3545
mp 6609 6610 6243
intro 6611
mp 6488 6608 6612
mp 6365 6483 6613
mp 6319 6359 6614
= 342 339
= 6125 1
imp 6617 6334
spec 97 342 3545
spec 6618 339 6619
= 1 6100
refl 339
law 6622
subst 6621 339 333 3545 6623
subst 6617 333 339 6624 3545
mp 6616 6620 6625
mp 6315 6615 6626
mp 6309 6310 6627
intro 6628
imp 183 76
spec 330 1 3545
spec 329 5 6631
mp 6630 6632 3545
mp 191 6629 6633
intro 6634
dne 6635
intro 6636
intro 6637
intro 6638
gen 6639
gen 6640
gen 6641
gen 6642
gen 6643
gen 6644
mp 352 6303 6645
intro 6646
imp 6107 76
spec 194 1 3545
spec 193 5 6649
imp 108 76
imp 6651 6111
spec 185 5 3545
spec 6652 1 6653
mp 179 6654 3545
mp 183 6650 6655
imp 5281 108
spec 97 5 3545
spec 6657 1 6658
subst 6107 1 5 3545 6236
mp 91 6659 6660
mp 95 3545 6661
intro 6662
mp 6648 6656 6663
intro 6664
gen 6665
gen 6666
mp 331 6647 6667
intro 6668
imp 313 76
all 6670
= 5885 17
imp 6672 76
all 6673
imp 6674 76
imp 6675 76
imp 401 6676
imp 6677 76
imp 6678 76
all 6679
imp 6680 76
* 172 5
spec 303 6682 3545
spec 6681 17 6683
imp 409 76
all 6685
imp 6686 76
spec 6685 1 3545
imp 5892 409
* 611 1
+ 6690 5
= 6691 218
imp 6692 76
all 6693
imp 6694 76
imp 6695 76
imp 615 6696
imp 6697 76
imp 6698 624
all 6699
= 306 223
imp 6701 76
all 6702
imp 6703 76
imp 6704 76
imp 245 6705
imp 6706 76
= 223 247
imp 6708 76
all 6709
imp 6710 76
imp 6711 76
imp 245 6712
imp 6713 76
imp 6707 6714
all 6715
all 6716
spec 317 99 3545
spec 6717 17 6718
spec 6700 5 6719
spec 6689 1 6720
mp 313 6721 3545
mp 254 6688 6722
intro 6723
mp 6687 3545 6724
intro 6725
gen 6726
mp 6671 6684 6727
intro 6728
dne 6729
gen 6730
gen 6731
gen 6732
mp 324 6669 6733
intro 6734
mp 312 3545 6037
intro 6736
dne 6737
mp 245 3545 6738
mp 310 3545 3545
intro 6740
intro 6741
mp 312 3545 6742
intro 6743
dne 6744
spec 392 1 3545
= 1 6050
subst 6747 306 114 3545 6061
subst 5474 306 247 6062 6748
mp 248 6746 6749
intro 6750
mp 394 3545 6751
intro 6752
gen 6753
mp 309 6745 6754
intro 6755
dne 6756
mp 251 6739 6757
intro 6758
intro 6759
gen 6760
gen 6761
gen 6762
gen 6763
mp 318 6735 6764
intro 6765
= 292 155
imp 6767 76
all 6768
imp 6769 76
imp 6770 76
imp 290 6771
imp 6772 76
imp 6773 76
all 6774
imp 6775 76
imp 302 6776
all 6777
* 155 1
+ 6779 5
= 6780 0
imp 6781 76
all 6782
imp 6783 76
imp 6784 76
imp 3570 6785
imp 6786 76
imp 6787 76
all 6788
imp 6789 76
ind 302
+ 51 0
= 6792 0
imp 6793 76
all 6794
imp 6795 76
imp 6796 76
imp 285 6797
imp 6798 76
spec 6788 0 3545
spec 285 1 3545
mp 285 3545 6801
* 172 0
+ 6803 0
= 6804 0
spec 6794 0 3545
* 6 0
+ 6807 0
= 6808 1
mul0 172
law 6810
add0 6803
law 6812
subst 6809 6803 0 6811 6813
mp 6805 6806 6814
intro 6815
mp 6796 6802 6816
intro 6817
mp 6799 6800 6818
intro 6819
mp 6790 6791 6820
+ 341 5
= 6822 200
imp 6823 76
all 6824
imp 6825 76
imp 6826 76
imp 4220 6827
imp 6828 76
imp 6829 76
all 6830
imp 6831 76
mp 296 3545 3545
intro 6833
intro 6834
mp 298 3545 6835
intro 6836
dne 6837
= 7 334
imp 6839 76
all 6840
imp 6841 76
+ 6103 5
= 6843 202
imp 6844 76
all 6845
imp 6846 76
imp 6847 76
imp 6842 6848
imp 6849 76
imp 6850 76
all 6851
imp 6852 76
= 6 200
imp 6854 76
s 155
+ 6856 1
= 6857 202
imp 6858 76
all 6859
imp 6860 76
+ 341 155
= 6862 200
imp 6863 76
all 6864
imp 6865 76
imp 6866 76
imp 6861 6867
imp 6868 76
spec 6851 6 3545
= 156 202
imp 6871 76
all 6872
imp 6873 76
= 155 1
imp 6875 76
+ 760 1
= 6877 5
imp 6878 76
all 6879
imp 6880 76
imp 6876 6881
imp 3914 6882
spec 194 6 3545
spec 6883 200 6884
mp 6874 6885 3545
mp 6855 6886 3545
mp 6861 3545 6887
+ 291 6
= 6889 155
spec 6864 1 3545
+ 203 155
= 6892 1
s 292
s 6084
= 6895 172
refl 6894
law 6897
subst 6896 292 17 3545 6898
addS 291 5
law 6900
subst 6893 6894 155 6899 6901
mp 6890 6891 6902
intro 6903
mp 6866 6888 6904
intro 6905
mp 6869 6870 6906
intro 6907
mp 6853 3545 6908
intro 6909
= 281 202
imp 6911 76
all 6912
imp 6913 76
+ 341 0
= 6915 200
imp 6916 76
all 6917
imp 6918 76
imp 6919 76
imp 6914 6920
imp 6921 76
spec 6851 0 3545
spec 285 99 3545
mp 6914 3545 6924
* 200 172
+ 6926 0
= 6927 155
spec 6917 172 3545
+ 6542 0
= 6930 1
+ 291 200
= 6382 1
+ 57 1
+ 57 155
= 6934 6935
= 1 202
= 1 155
refl 6
law 6939
subst 6938 6 200 3545 6940
refl 200
law 6942
subst 6937 200 6 6941 6943
+ 51 6
refl 6945
law 6946
subst 6936 6 200 6944 6947
subst 6933 6889 155 6902 6948
mulS 200 1
law 6950
add0 6926
law 6952
subst 6931 6926 6932 6951 6953
subst 6931 6932 155 6949 6954
mp 6928 6929 6955
intro 6956
mp 6919 6925 6957
intro 6958
mp 6922 6923 6959
intro 6960
mp 6853 3545 6961
intro 6962
mp 6855 6910 6963
intro 6964
dne 6965
mp 6853 3545 6966
intro 6967
gen 6968
mp 295 6838 6969
intro 6970
dne 6971
intro 6972
mp 298 3545 6271
intro 6974
dne 6975
mp 290 6973 6976
mp 6832 3545 6977
intro 6978
gen 6979
mp 301 3545 6980
intro 6981
dne 6982
intro 6983
gen 6984
mp 6778 6821 6985
gen 6986
mp 304 6766 6987
intro 6988
imp 84 285
spec 162 0 3545
spec 6990 1 6991
spec 84 1 3545
mp 84 6992 6993
gen 6994
mp 286 6989 6995
intro 6996
+ 17 280
+ 6998 1
+ 5 280
= 6999 7000
imp 7001 76
all 7002
imp 7003 76
+ 114 5
+ 7005 1
= 7006 18
imp 7007 76
all 7008
imp 7009 76
= 115 17
imp 7011 76
all 7012
imp 7013 76
imp 7010 7014
all 7015
spec 153 5 3545
spec 7016 1 7017
spec 151 280 7018
= 156 7000
imp 7020 76
all 7021
imp 7022 76
= 6999 155
imp 7024 76
all 7025
imp 7026 76
+ 99 280
+ 7028 1
= 7029 200
imp 7030 76
all 7031
imp 7032 76
= 7029 5
imp 7034 76
all 7035
imp 7036 76
imp 3914 7037
imp 7033 7038
+ 1 280
+ 114 280
+ 7041 1
= 7042 17
imp 7043 76
all 7044
imp 7045 76
= 7042 5
imp 7047 76
all 7048
imp 7049 76
imp 95 7050
imp 7046 7051
all 7052
spec 112 7000 3545
spec 7053 6 7054
spec 7039 7040 7055
= 7000 6
= 6998 1
imp 7058 7037
spec 97 7000 3545
spec 7059 6 7060
+ 280 5
= 25 42
spec 15 5 3545
spec 7063 280 7064
= 1 6998
+ 5 0
s 7067
+ 17 0
s 7069
= 7070 172
add0 5
law 7072
refl 7068
law 7074
subst 7071 7067 5 7073 7075
addS 5 0
law 7077
subst 7058 7068 6 7076 7078
refl 7000
law 7080
subst 7066 7000 6 7079 7081
subst 6875 7000 7062 7065 7082
subst 6938 6 7062 7083 6940
subst 7058 7062 6 7084 7065
mp 7057 7061 7085
mp 7027 7056 7086
= 7 7000
imp 7088 76
all 7089
imp 7090 76
= 201 155
imp 7092 76
all 7093
imp 7094 76
imp 191 3914
imp 7095 7096
spec 3927 172 3928
spec 7097 7040 7098
mp 160 7099 3545
= 172 7040
= 6 1
imp 7102 191
spec 97 172 3545
spec 7103 7040 7104
= 1 7000
spec 15 1 3545
spec 14 280 7107
refl 7040
law 7109
subst 7106 7040 281 7108 7110
= 7000 1
+ 1 0
s 7113
= 7068 172
add0 1
law 7116
refl 7114
law 7118
subst 7115 7113 1 7117 7119
addS 1 0
law 7121
subst 7112 7114 172 7120 7122
subst 7106 7040 172 7123 7110
subst 7102 7040 281 7108 7124
subst 7102 281 7040 7111 7125
mp 7101 7105 7126
mp 7091 7100 7127
mp 7023 7087 7128
mp 7004 7019 7129
intro 7130
gen 7131
gen 7132
mp 279 6997 7133
intro 7134
s 6124
= 201 7136
imp 7137 76
all 7138
imp 7139 76
* 1 7136
+ 7141 99
= 17 7142
imp 7143 76
all 7144
imp 7145 76
imp 7146 76
imp 7140 7147
imp 7148 76
= 156 223
imp 7150 76
all 7151
imp 7152 76
imp 7153 4460
all 7154
all 7155
imp 7156 76
imp 7149 7157
imp 7158 76
imp 7159 76
all 7160
imp 7161 76
imp 7162 76
all 7163
imp 7164 76
imp 5114 254
imp 222 7166
all 7167
all 7168
imp 7169 76
imp 217 7170
imp 7171 76
imp 7172 76
all 7173
imp 7174 76
imp 7175 76
all 7176
imp 7177 76
all 7178
= 529 232
imp 7180 76
all 7181
imp 7182 76
imp 7183 76
imp 229 7184
imp 7185 76
imp 7186 254
imp 222 7187
all 7188
all 7189
imp 7190 76
imp 217 7191
imp 7192 76
imp 7193 76
all 7194
imp 7195 76
imp 7196 76
all 7197
imp 7198 76
all 7199
all 7200
spec 270 99 3545
spec 7201 17 7202
spec 7179 5 7203
spec 7165 1 7204
intro 7205
gen 7206
gen 7207
gen 7208
gen 7209
mp 276 7135 7210
intro 7211
spec 3927 1 3928
spec 3963 5 7213
spec 5284 1 5285
mp 95 7215 3545
mp 187 7216 3545
mp 191 7214 7217
mp 183 7218 3545
mp 3901 3902 7219
intro 7220
dne 7221
intro 7222
intro 7223
gen 7224
gen 7225
mp 199 7212 7226
intro 7227
spec 177 1 3545
mp 171 7229 3545
= 332 99
imp 7231 76
all 7232
imp 7233 76
spec 7232 1 3545
+ 202 5
= 7236 1
= 1 99
= 1 120
refl 122
law 7240
subst 7239 122 17 3545 7241
refl 17
law 7243
subst 7238 17 122 7242 7244
= 7236 115
subst 5367 5 172 3545 5369
+ 280 6087
+ 99 172
+ 114 6
= 1 7250
= 7250 1
+ 99 281
+ 114 7062
= 7254 1
+ 280 100
+ 280 7005
= 7257 281
= 115 6086
spec 15 99 3545
spec 7259 1 7260
refl 7256
law 7262
subst 7258 100 6087 7261 7263
+ 114 281
+ 280 115
= 7265 7266
+ 333 8
+ 333 1
+ 5 7269
= 7268 7270
all 7271
spec 34 99 3545
spec 7272 280 7273
spec 7267 1 7274
subst 7255 7256 7248 7264 7275
= 7250 115
refl 7249
law 7278
subst 7277 172 281 7125 7279
subst 7252 7253 7248 7276 7280
subst 7251 7249 7248 7281 7279
+ 280 99
+ 7283 1
+ 280 114
+ 7285 5
= 7286 1
+ 7285 1
= 7288 7266
+ 7062 1
+ 280 8
= 7290 7291
all 7292
spec 23 280 3545
spec 7293 99 7294
spec 7289 1 7295
subst 7287 7256 7248 7264 7296
= 7236 13
= 202 1
spec 7259 280 7260
= 1 7041
= 7041 1
+ 99 0
s 7303
+ 114 0
s 7305
= 7306 172
add0 99
law 7308
refl 7304
law 7310
subst 7307 7303 99 7309 7311
addS 99 0
law 7313
subst 7302 7304 200 7312 7314
refl 7028
law 7316
subst 7301 7028 200 7315 7317
subst 7299 7028 7283 7300 7318
refl 201
law 7320
subst 7298 200 7283 7319 7321
subst 7237 7284 7248 7297 7322
subst 7237 7248 7249 7282 7323
subst 7246 172 5 7247 7324
subst 7237 122 17 7245 7325
mp 3958 7235 7326
intro 7327
mp 7234 3545 7328
intro 7329
gen 7330
mp 175 7230 7331
intro 7332
dne 7333
mp 3961 3545 7334
intro 7335
= 99 1
= 99 100
subst 6107 1 0 3545 6236
= 1 7303
add0 17
law 7341
refl 7069
law 7343
subst 7340 7069 17 7342 7344
subst 7338 0 1 7339 7345
subst 7337 25 5 3545 7346
mp 37 3545 7347
intro 7348
dne 7349
mp 3961 3545 7350
intro 7351
mp 171 7336 7352
intro 7353
dne 7354
mp 3961 3545 7355
intro 7356
gen 7357
mp 94 3545 7358
intro 7359
dne 7360
intro 7361
intro 7362
gen 7363
gen 7364
mp 195 7228 7365
intro 7366
imp 191 76
= 8 155
imp 7369 76
all 7370
imp 7371 76
imp 7368 7372
all 7373
imp 185 7374
all 7375
imp 84 76
= 8 0
imp 7378 76
all 7379
imp 7380 76
imp 7377 7381
all 7382
ind 185
mp 84 3545 6993
intro 7385
dne 7386
intro 7387
gen 7388
mp 7383 7384 7389
= 25 200
imp 7391 76
all 7392
imp 7393 76
= 8 202
imp 7395 76
all 7396
imp 7397 76
spec 162 1 3545
spec 161 17 7399
= 115 5
imp 7401 76
all 7402
imp 7403 76
imp 7404 76
= 8 114
imp 7406 76
all 7407
imp 7408 76
imp 7405 7409
spec 7410 1 3545
= 332 6
imp 7412 76
all 7413
imp 7414 76
imp 7404 7415
spec 162 17 3545
spec 7416 1 7417
mp 108 7418 3545
subst 3924 172 5 7247 7419
mp 3961 3545 7420
intro 7421
mp 6651 7411 7422
mp 6111 7400 7423
subst 7398 172 5 7247 7424
mp 7394 3545 7425
intro 7426
gen 7427
mp 175 7230 7428
intro 7429
dne 7430
mp 7372 3545 7431
intro 7432
= 8 200
imp 7434 76
all 7435
imp 7436 76
spec 84 6 3545
subst 7437 0 1 7339 7438
mp 7372 3545 7439
intro 7440
mp 171 7433 7441
intro 7442
dne 7443
intro 7444
gen 7445
intro 7446
gen 7447
mp 7376 7390 7448
mp 186 7367 7449
intro 7450
= 172 0
imp 7452 76
= 6 172
imp 7454 76
all 7455
imp 7456 76
imp 7453 7457
imp 177 7458
all 7459
= 0 0
imp 7461 76
= 0 172
imp 7463 76
all 7464
imp 7465 76
imp 7462 7466
ind 177
refl 0
law 7469
mp 7461 3545 7470
intro 7471
dne 7472
intro 7473
mp 7467 7468 7474
= 172 172
spec 7455 1 3545
refl 172
law 7478
mp 7476 7477 7479
intro 7480
intro 7481
intro 7482
gen 7483
mp 7460 7475 7484
mp 178 7451 7485
intro 7486
nz 1
law 7488
+ 5 172
= 7490 7067
+ 1 6
= 7492 7113
= 6 0
imp 7493 7494
+ 1 155
= 7496 13
= 155 5
imp 7497 7498
all 7499
spec 46 172 3545
spec 7500 0 7501
spec 7495 5 7502
+ 17 6
= 7504 1
+ 155 5
= 7506 1
= 1 7069
refl 7067
law 7509
subst 7508 7067 5 7073 7510
subst 7507 5 7067 7511 3545
+ 280 13
= 1 7506
+ 280 17
+ 7515 5
= 7516 1
+ 280 18
= 7518 281
spec 7063 1 7064
refl 7291
law 7521
subst 7519 8 13 7520 7522
+ 7515 1
+ 280 25
= 7524 7525
spec 7293 5 7294
spec 7526 1 7527
subst 7517 7291 7513 7523 7528
= 7506 13
refl 7
law 7531
subst 7530 6 7062 7083 7532
subst 7507 7290 7513 7529 7533
subst 7514 7 7513 7534 7532
+ 5 281
+ 17 7062
= 7537 1
+ 17 281
= 7539 7525
+ 99 8
+ 5 100
= 7541 7542
all 7543
spec 34 5 3545
spec 7544 280 7545
spec 7540 1 7546
subst 7538 7291 7513 7523 7547
= 7504 25
refl 7490
law 7550
subst 7549 172 281 7125 7551
subst 7505 7536 7513 7548 7552
subst 7505 7513 7 7535 7553
subst 7505 7 7067 7512 7554
mp 7491 7503 7555
mp 7452 7489 7556
mp 76 3545 7557
intro 7558
gen 7559
mp 166 3545 7560
intro 7561
dne 7562
intro 7563
gen 7564
mp 169 7487 7565
intro 7566
spec 7093 1 3545
+ 200 5
= 7569 172
= 1 122
refl 25
law 7572
subst 7571 25 5 3545 7573
subst 5367 5 25 7574 5369
= 7569 1
+ 280 42
s 25
s 122
= 1 7579
= 7579 1
+ 42 280
+ 5 99
+ 7583 280
= 7584 1
+ 1 7515
= 7536 7291
spec 34 1 3545
spec 33 280 7588
spec 7587 17 7589
+ 1 6998
+ 5 7028
= 7592 8
= 100 6087
spec 15 17 3545
spec 7594 280 7595
refl 7591
law 7597
subst 7593 6998 7515 7596 7598
+ 7583 1
= 7600 7542
spec 23 1 3545
spec 22 17 7602
spec 7601 280 7603
subst 7585 7591 7586 7599 7604
subst 7585 7586 7577 7590 7605
s 42
= 1 7584
+ 42 0
s 7609
+ 7583 0
s 7611
= 7612 172
add0 42
law 7614
refl 7610
law 7616
subst 7613 7609 42 7615 7617
addS 42 0
law 7619
subst 7585 7610 7607 7618 7620
refl 7582
law 7622
subst 7608 7582 7607 7621 7623
= 7579 172
spec 7594 1 7595
refl 7578
law 7627
subst 7625 25 42 7626 7628
subst 7581 7607 7582 7624 7629
subst 7581 7582 7577 7606 7630
subst 7580 7578 7577 7631 7628
+ 7283 5
= 7633 1
+ 280 122
= 7635 281
refl 7525
law 7637
subst 7636 25 42 7626 7638
= 7284 7256
spec 7293 17 7294
spec 7640 1 7641
subst 7634 7525 7577 7639 7642
= 7569 13
= 200 1
= 1 7028
= 7028 1
= 7304 172
refl 7070
law 7649
subst 7648 7069 17 7342 7650
addS 17 0
law 7652
subst 7647 7070 155 7651 7653
refl 6998
law 7655
subst 7646 6998 155 7654 7656
subst 7645 6998 7515 7596 7657
refl 156
law 7659
subst 7644 155 7515 7658 7660
subst 7576 7524 7577 7643 7661
subst 7576 7577 7578 7632 7662
subst 7570 25 5 7575 7663
mp 157 7568 7664
intro 7665
mp 7095 3545 7666
intro 7667
gen 7668
mp 94 3545 7669
intro 7670
dne 7671
intro 7672
gen 7673
gen 7674
mp 163 7567 7675
intro 7676
spec 117 1 3545
+ 100 5
= 7679 18
= 7006 100
= 7005 99
imp 7681 7682
+ 333 17
+ 7684 1
= 7685 8
= 7684 5
imp 7686 7687
all 7688
spec 40 100 3545
spec 7689 17 7690
spec 7683 5 7691
+ 7005 17
= 7693 1
+ 1 7583
+ 120 5
= 1 7696
= 7696 1
+ 17 114
+ 7699 5
= 7700 1
+ 5 6087
spec 7544 1 7545
spec 32 99 7703
+ 17 7005
= 7705 25
refl 7542
law 7707
subst 7706 100 6087 7261 7708
+ 7699 1
+ 17 115
= 7710 7711
= 146 7541
all 7713
spec 23 5 3545
spec 7714 99 7715
spec 7712 1 7716
subst 7701 7542 7702 7709 7717
subst 7701 7702 7695 7704 7718
= 7696 13
spec 7259 5 7260
refl 146
law 7722
subst 7720 122 7583 7721 7723
subst 7698 7600 7695 7719 7724
subst 7697 146 7695 7725 7723
+ 6087 5
+ 5 114
+ 7728 17
= 7729 1
+ 1 122
+ 5 120
= 7732 8
refl 7731
law 7734
subst 7733 122 7583 7721 7735
+ 7728 1
+ 5 115
= 7737 7738
spec 22 99 7602
spec 7739 5 7740
subst 7730 7731 7695 7736 7741
= 7693 42
refl 7679
law 7744
subst 7743 100 6087 7261 7745
subst 7694 7727 7695 7742 7746
subst 7694 7695 146 7726 7747
subst 7694 146 18 3545 7748
mp 7680 7692 7749
mp 101 7678 7750
intro 7751
mp 119 3545 7752
intro 7753
gen 7754
mp 149 3545 7755
intro 7756
dne 7757
intro 7758
gen 7759
gen 7760
gen 7761
mp 154 7677 7762
intro 7763
* 333 99
+ 7765 1
= 7766 133
imp 7767 76
all 7768
imp 7769 76
* 218 114
+ 7771 1
= 7772 7765
imp 7773 76
all 7774
imp 7775 76
* 5 99
* 114 1
+ 7777 7778
+ 7765 7779
= 7780 133
spec 7774 7779 3545
* 17 114
+ 7783 57
+ 7771 7784
* 1 99
= 7785 7786
+ 333 5
+ 218 17
= 1 7789
refl 7788
law 7791
subst 7790 7788 114 3545 7792
subst 6052 114 7788 7793 6054
* 7789 5
+ 7783 7795
+ 7771 7796
* 7789 1
= 7797 7798
= 1 7005
refl 100
law 7801
subst 7800 100 17 3545 7802
subst 7238 17 100 7803 7244
= 7797 1
* 1 333
* 99 333
+ 7777 7807
+ 7806 7808
+ 57 7809
* 7788 100
* 7789 7005
= 1 7812
= 7812 1
+ 5 333
* 7815 6087
+ 17 218
* 7817 7728
= 7818 1
+ 57 7777
+ 7806 7807
+ 7820 7821
* 5 17
+ 7823 7783
* 5 218
* 114 218
+ 7825 7826
+ 7824 7827
= 7828 1
+ 7777 7821
+ 57 7830
+ 7783 7827
+ 7823 7832
+ 7823 1
= 7833 7834
+ 7825 1
+ 7783 7836
+ 7783 1
+ 7825 7838
= 7837 7839
+ 7807 8
+ 7807 1
+ 5 7842
= 7841 7843
all 7844
spec 34 7777 3545
spec 7845 7806 7846
spec 7840 7807 7847
refl 7831
law 7849
subst 7835 7830 7809 7848 7850
+ 7824 1
+ 7823 7838
= 7852 7853
* 17 99
+ 7855 5
+ 7856 1
+ 7855 8
= 7857 7858
all 7859
spec 23 57 3545
spec 7860 7777 7861
spec 7854 7821 7862
subst 7829 7831 7810 7851 7863
* 5 6087
* 333 6087
+ 7865 7866
* 17 7728
* 218 7728
+ 7868 7869
= 7870 1
+ 7820 7866
+ 7824 7869
= 7873 7852
= 7869 1
* 333 1
+ 7876 7765
* 218 5
+ 7878 7771
= 7879 1
+ 7806 7765
+ 7825 7771
= 7882 7836
* 218 1
* 1 218
= 7884 7885
spec 59 333 3545
spec 7886 99 7887
refl 7881
law 7889
subst 7883 7765 7807 7888 7890
+ 1 7771
= 7879 7892
spec 7886 1 7887
refl 7877
law 7895
subst 7893 7876 7806 7894 7896
subst 7880 7881 7821 7891 7897
* 218 8
+ 7878 7884
= 7899 7900
* 223 8
* 223 5
* 223 1
+ 7903 7904
= 7902 7905
all 7906
spec 67 333 3545
spec 7907 1 7908
spec 7901 99 7909
subst 7875 7877 7821 7898 7910
refl 7872
law 7912
subst 7874 7866 7821 7911 7913
+ 1 7869
= 7870 7915
= 7868 1
+ 52 7777
+ 62 7783
+ 1 7783
= 7919 7920
* 1 17
= 63 7922
spec 59 5 3545
spec 7923 1 7924
refl 7918
law 7926
subst 7921 52 57 7925 7927
* 99 8
* 99 1
+ 135 7930
= 7929 7931
all 7932
spec 67 5 3545
spec 7933 1 7934
spec 65 99 7935
subst 7917 7918 7820 7928 7936
refl 7867
law 7938
subst 7916 7865 7820 7937 7939
subst 7871 7872 7822 7914 7940
* 7817 1
+ 63 7884
= 7942 7943
* 122 1
+ 7930 52
= 7945 7946
all 7947
spec 73 5 3545
spec 7948 333 7949
spec 7944 6087 7950
subst 7819 7867 7822 7941 7951
subst 7819 7822 7810 7864 7952
* 7815 100
* 7817 7005
= 7955 7942
refl 7954
law 7957
subst 7956 100 6087 7261 7958
* 1 7005
= 7812 7960
+ 218 1
+ 1 218
= 7962 7963
spec 15 333 3545
spec 7964 5 7965
refl 7811
law 7967
subst 7961 7788 7815 7966 7968
subst 7814 7954 7816 7959 7969
subst 7814 7816 7810 7953 7970
subst 7813 7811 7810 7971 7968
+ 7806 7777
+ 57 7973
+ 7807 7974
+ 7825 7783
+ 7823 7976
+ 7826 7977
= 7978 1
+ 7807 7973
+ 57 7980
+ 7826 7976
+ 7823 7982
= 7983 7834
= 7982 1
+ 7807 7777
+ 7806 7986
+ 7826 7783
+ 7825 7988
= 7989 7836
+ 7826 1
+ 1 7826
= 7991 7992
spec 15 7807 3545
spec 7993 7777 7994
refl 7987
law 7996
subst 7990 7986 7808 7995 7997
+ 7826 7836
+ 7825 7991
= 7999 8000
* 333 223
+ 8002 8
+ 8002 1
+ 5 8004
= 8003 8005
all 8006
spec 34 7807 3545
spec 8007 7806 8008
spec 8001 7777 8009
subst 7985 7987 7809 7998 8010
refl 7981
law 8012
subst 7984 7980 7809 8011 8013
+ 7826 7834
+ 7823 7991
= 8015 8016
spec 8007 57 8008
spec 8017 7973 8018
subst 7979 7981 7810 8014 8019
* 7788 1
+ 7777 8021
+ 7807 8022
+ 7826 7796
= 8024 7991
= 7796 1
+ 57 7806
+ 7777 8027
+ 7823 7825
+ 7783 8029
= 8030 1
+ 7777 7806
+ 57 8032
+ 7783 7825
+ 7823 8034
= 8035 7834
= 7838 7920
spec 15 7777 3545
spec 8037 7806 8038
refl 8033
law 8040
subst 8036 8032 7973 8039 8041
+ 7783 7834
= 8043 7853
spec 7845 57 7846
spec 8044 7806 8045
subst 8031 8033 7974 8042 8046
= 7796 7838
= 7795 1
* 7815 1
* 7817 5
= 8051 1
+ 52 7876
+ 62 7878
= 8054 1
+ 57 7876
+ 7823 7878
= 8057 7834
refl 8056
law 8059
subst 8058 7876 7806 7894 8060
+ 1 7878
= 8054 8062
refl 8053
law 8064
subst 8063 52 57 7925 8065
subst 8055 8056 8027 8061 8066
spec 7944 1 7950
subst 8052 8053 8027 8067 8068
= 7795 57
refl 8021
law 8071
subst 8070 7788 7815 7966 8072
subst 8049 8050 8027 8069 8073
refl 8022
law 8075
subst 8048 8021 8027 8074 8076
subst 8026 8028 7974 8047 8077
refl 8023
law 8079
subst 8025 8022 7974 8078 8080
+ 1 7796
= 7797 8082
+ 7765 8022
refl 8084
law 8085
subst 8083 7765 7807 7888 8086
subst 7805 8023 7975 8081 8087
subst 7805 7975 7810 8020 8088
subst 7805 7810 7811 7972 8089
subst 7799 100 17 7804 8090
subst 7787 7788 114 7794 8091
mp 7781 7782 8092
intro 8093
mp 7776 3545 8094
intro 8095
gen 8096
mp 103 3545 8097
intro 8098
dne 8099
mp 7770 3545 8100
intro 8101
gen 8102
mp 118 3545 8103
intro 8104
dne 8105
intro 8106
intro 8107
gen 8108
gen 8109
gen 8110
gen 8111
mp 145 7764 8112
intro 8113
+ 333 99
+ 8115 1
= 8116 120
imp 8117 76
all 8118
imp 8119 76
+ 218 114
+ 8121 1
= 8122 8115
imp 8123 76
all 8124
imp 8125 76
+ 8115 8
= 8127 120
spec 8124 8 3545
+ 8121 18
= 8130 6087
+ 7789 1
= 8130 8132
= 8130 1
+ 99 333
+ 5 8135
+ 1 8136
+ 7788 100
+ 7789 7005
= 1 8139
= 8139 1
+ 7815 6087
+ 7817 7728
= 8143 1
+ 1 8135
+ 5 8145
spec 32 8135 7703
+ 333 6087
+ 5 8148
+ 218 7728
+ 17 8150
= 8151 25
= 8150 1
+ 1 8115
+ 5 8121
= 8155 8
spec 7964 99 7965
refl 8154
law 8158
subst 8156 8115 8135 8157 8159
+ 218 8
+ 5 7962
= 8161 8162
+ 223 8
+ 223 1
+ 5 8165
= 8164 8166
all 8167
spec 34 333 3545
spec 8168 1 8169
spec 8163 99 8170
subst 8153 8154 8145 8160 8171
refl 8149
law 8173
subst 8152 8148 8145 8172 8174
+ 7817 1
+ 17 7962
= 8176 8177
spec 7714 333 7715
spec 8178 6087 8179
subst 8144 8149 8146 8175 8180
subst 8144 8146 8137 8147 8181
+ 7815 100
+ 7817 7005
= 8184 8176
refl 8183
law 8186
subst 8185 100 6087 7261 8187
+ 1 7005
= 8139 8189
refl 8138
law 8191
subst 8190 7788 7815 7966 8192
subst 8141 8183 8142 8188 8193
subst 8141 8142 8137 8182 8194
subst 8140 8138 8137 8195 8192
+ 8135 13
+ 114 218
+ 5 17
+ 8198 8199
= 8200 1
+ 1 7815
+ 99 8202
+ 5 7817
+ 114 8204
= 8205 1
+ 99 7815
+ 1 8207
+ 114 7817
+ 5 8209
= 8210 8
+ 114 25
= 8212 7711
spec 7272 5 7273
spec 8213 333 8214
refl 8208
law 8216
subst 8211 8207 8136 8215 8217
+ 114 8
= 8219 7738
spec 7272 1 7273
spec 8220 7815 8221
subst 8206 8208 8137 8218 8222
+ 333 13
+ 99 8224
+ 218 8199
+ 114 8226
= 8227 115
= 8226 1
+ 1 7788
+ 5 7789
= 8231 8
refl 8230
law 8233
subst 8232 7788 7815 7966 8234
spec 8163 5 8170
subst 8229 8230 8202 8235 8236
refl 8225
law 8238
subst 8228 8224 8202 8237 8239
+ 8198 1
+ 114 7962
= 8241 8242
+ 7788 1
= 8244 7268
all 8245
spec 23 99 3545
spec 8246 333 8247
spec 8243 13 8248
subst 8201 8225 8203 8240 8249
subst 8201 8203 8137 8223 8250
+ 8135 8
+ 8198 18
= 8253 8241
refl 8252
law 8255
subst 8254 8 13 7520 8256
+ 1 18
= 8130 8258
refl 8127
law 8260
subst 8259 8115 8135 8157 8261
subst 8134 8252 8197 8257 8262
subst 8134 8197 8137 8251 8263
subst 8134 8137 8138 8196 8264
subst 8133 100 17 7804 8265
subst 8131 7788 114 7794 8266
mp 8128 8129 8267
intro 8268
mp 8126 3545 8269
intro 8270
gen 8271
mp 103 3545 8272
intro 8273
dne 8274
mp 8120 3545 8275
intro 8276
gen 8277
mp 118 3545 8278
intro 8279
dne 8280
intro 8281
intro 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 132 8114 8287
intro 8288
= 7269 99
imp 8290 76
all 8291
imp 8292 76
= 8219 17
spec 8291 8 3545
+ 333 18
= 8296 1
= 8296 13
= 1 114
= 1 7684
refl 7005
law 8301
subst 8300 7005 99 3545 8302
refl 99
law 8304
subst 8299 99 7005 8303 8305
+ 1 7728
+ 7684 5
= 1 8308
= 8308 1
+ 17 333
+ 8311 5
= 8312 1
+ 5 6086
spec 32 114 7703
+ 17 7788
= 8316 25
= 7269 6091
spec 15 114 3545
spec 8318 1 8319
refl 7738
law 8321
subst 8317 115 6086 8320 8322
+ 8311 1
+ 17 7269
= 8324 8325
spec 7714 114 7715
spec 8326 1 8327
subst 8313 7738 8314 8323 8328
subst 8313 8314 8307 8315 8329
= 8308 13
spec 8318 5 8319
refl 7006
law 8333
subst 8331 7005 7728 8332 8334
subst 8310 7737 8307 8330 8335
subst 8309 7006 8307 8336 8334
+ 114 13
+ 333 8199
= 8339 1
+ 5 7684
= 8341 8
refl 8189
law 8343
subst 8342 7005 7728 8332 8344
all 8163
spec 34 114 3545
spec 8346 1 8347
spec 7271 5 8348
subst 8340 8189 8307 8345 8349
= 8296 7269
refl 8219
law 8352
subst 8351 8 13 7520 8353
subst 8297 8338 8307 8350 8354
subst 8297 8307 7006 8337 8355
subst 8298 7005 99 8306 8356
subst 8297 100 17 7804 8357
mp 8294 8295 8358
intro 8359
mp 8293 3545 8360
intro 8361
gen 8362
mp 103 3545 8363
intro 8364
dne 8365
mp 7014 3545 8366
intro 8367
gen 8368
mp 103 3545 8369
intro 8370
dne 8371
intro 8372
intro 8373
gen 8374
gen 8375
gen 8376
mp 113 8289 8377
intro 8378
= 7067 1
spec 93 0 3545
= 7069 1
subst 8382 5 1 3545 7073
mp 8380 8381 8383
intro 8384
intro 8385
gen 8386
gen 8387
mp 98 8379 8388
intro 8389
= 7040 172
spec 87 280 3545
= 1 6
subst 8393 172 281 7125 7479
subst 7112 281 172 8394 7108
mp 8391 8392 8395
intro 8396
gen 8397
mp 90 8390 8398
intro 8399
spec 82 1 3545
spec 3 1 3545
mp 3 8401 8402
intro 8403
gen 8404
mp 85 8400 8405
intro 8406
= 7113 1
spec 77 0 3545
mp 8408 8409 7117
intro 8410
gen 8411
mp 80 8407 8412
intro 8413
+ 99 17
* 8415 5
= 8416 1
* 1 18
* 5 8415
= 8419 1
+ 7922 57
+ 7777 7823
= 8422 1
+ 63 57
+ 135 7823
+ 135 1
= 8425 8426
spec 59 1 3545
spec 58 5 8428
refl 8424
law 8430
subst 8427 57 52 8429 8431
+ 1 7823
= 8422 8433
spec 58 17 8428
refl 8421
law 8436
subst 8434 7922 63 8435 8437
subst 8423 8424 70 8432 8438
* 5 100
+ 7777 52
= 8440 8441
spec 67 1 3545
spec 66 17 8443
spec 8442 5 8444
subst 8420 8421 70 8439 8445
* 8415 1
* 1 8415
= 8447 8448
spec 59 18 3545
spec 8449 1 8450
subst 8417 8418 70 8446 8451
gen 8452
gen 8453
gen 8454
mp 74 8414 8455
intro 8456
* 17 7490
* 17 172
+ 62 8459
= 8458 8460
imp 65 8461
all 8462
* 5 7113
* 5 0
+ 52 8465
= 8464 8466
ind 65
* 17 7067
= 8469 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 8473 8474
* 17 0
= 1 8476
mul0 5
law 8478
refl 8465
law 8480
subst 8477 8465 0 8479 8481
refl 8472
law 8483
subst 8475 0 8465 8482 8484
= 1 8473
add0 52
law 8487
subst 8486 8472 52 8488 8484
subst 8471 8472 8466 8485 8489
= 8469 63
refl 8464
law 8492
subst 8491 7113 1 7117 8493
subst 8470 52 8466 8490 8494
mp 8467 8468 8495
* 99 7504
= 8497 1
* 17 9
* 99 758
= 8500 1
+ 61 17
* 99 18
+ 8503 99
= 8504 1
+ 64 17
* 99 17
+ 8507 135
+ 8508 99
= 8509 1
+ 63 17
+ 62 8511
+ 135 99
+ 8507 8513
+ 8507 1
= 8514 8515
* 99 6
= 1 8517
mulS 17 1
law 8519
refl 8459
law 8521
subst 8518 8459 8511 8520 8522
refl 8512
law 8524
subst 8516 8511 8459 8523 8525
+ 8508 1
+ 8507 8426
= 8527 8528
* 114 99
+ 8530 5
+ 8531 1
+ 8530 8
= 8532 8533
all 8534
spec 23 62 3545
spec 8535 63 8536
spec 8529 17 8537
subst 8510 8512 8460 8526 8538
= 8504 6087
refl 8502
law 8541
subst 8540 61 64 3545 8542
subst 8505 8506 8460 8539 8543
mulS 17 8
law 8545
subst 8501 8502 8460 8544 8546
= 8497 7930
addS 5 1
law 8549
refl 8458
law 8551
subst 8548 7490 9 8550 8552
subst 8498 8499 8460 8547 8553
intro 8554
gen 8555
mp 8463 8496 8556
gen 8557
gen 8558
mp 68 8457 8559
intro 8560
* 5 172
= 8562 6682
imp 58 8563
all 8564
* 1 0
= 8566 48
ind 58
= 8465 1
* 0 5
= 1 8570
spec 49 1 3545
refl 48
law 8573
subst 8571 48 0 8572 8574
mul0 1
law 8576
subst 8569 0 48 8575 8577
mp 8567 8568 8578
* 17 6
= 8580 1
+ 52 5
+ 62 17
= 8583 1
+ 57 5
* 6 17
= 1 8586
spec 55 1 3545
spec 54 5 8588
refl 6682
law 8590
subst 8587 6682 8585 8589 8591
= 8583 42
refl 8582
law 8594
subst 8593 52 57 3545 8595
subst 8584 8585 6682 8592 8596
mulS 5 1
law 8598
subst 8581 8582 6682 8597 8599
intro 8600
gen 8601
mp 8565 8579 8602
gen 8603
mp 60 8561 8604
intro 8605
* 6 172
+ 8562 172
= 8607 8608
imp 54 8609
all 8610
+ 8566 0
= 6803 8612
ind 54
= 6807 1
= 0 1
+ 8465 0
= 1 8617
add0 8566
law 8619
refl 8612
law 8621
subst 8618 8612 8566 8620 8622
= 1 8465
refl 8566
law 8625
subst 8624 8566 0 8577 8626
subst 8616 8566 8612 8623 8627
subst 8615 0 8612 8628 6811
mp 8613 8614 8629
* 155 6
= 8631 1
* 155 5
+ 8633 155
= 8634 1
+ 53 6
+ 62 5
+ 8637 155
= 8638 1
+ 53 5
s 8640
+ 8637 17
s 8642
= 8643 1
+ 8582 1
s 8645
+ 8583 5
s 8647
= 8648 1
+ 8582 172
+ 8583 6
= 8651 7492
= 1 8580
refl 8562
law 8654
subst 8653 8562 8582 8599 8655
refl 8650
law 8657
subst 8652 8582 8562 8656 8658
= 1 8651
addS 8582 1
law 8661
subst 8660 8650 8646 8662 8658
subst 8649 8650 8608 8659 8663
= 8643 172
+ 8637 1
+ 8474 5
= 8666 8667
+ 8507 5
+ 8669 1
+ 8515 5
= 8670 8671
all 8672
spec 29 52 3545
spec 8673 1 8674
spec 8668 5 8675
refl 8641
law 8677
subst 8665 8640 8645 8676 8678
subst 8644 8646 8608 8664 8679
addS 53 5
law 8681
subst 8639 8641 8608 8680 8682
= 8634 7496
subst 8684 51 53 3545 6947
subst 8635 8636 8608 8683 8685
mulS 6 1
law 8687
subst 8632 6945 8608 8686 8688
intro 8689
gen 8690
mp 8611 8630 8691
gen 8692
mp 56 8606 8693
intro 8694
* 0 172
= 8696 0
imp 49 8697
all 8698
* 0 0
= 8700 0
ind 49
mul0 0
law 8703
mp 8701 8702 8704
* 0 6
= 8706 1
+ 48 0
+ 8570 0
= 8709 1
add0 48
law 8711
subst 8710 48 0 3545 8712
mulS 0 1
law 8714
subst 8707 8708 0 8713 8715
intro 8716
gen 8717
mp 8699 8705 8718
mp 50 8695 8719
intro 8720
= 100 25
imp 8722 6083
= 115 8
= 114 5
imp 8724 8725
all 8726
spec 40 17 3545
spec 8727 5 8728
spec 8723 1 8729
= 122 1
= 7583 1
spec 14 5 7107
subst 8732 13 8 8733 3545
subst 8731 42 8 8734 7626
mp 36 8730 8735
intro 8736
gen 8737
gen 8738
gen 8739
mp 47 8721 8740
intro 8741
+ 17 172
= 8743 7490
imp 8744 37
imp 38 8745
all 8746
= 7067 7113
imp 8748 91
ind 38
subst 8382 7113 1 7117 3545
subst 5281 7067 1 8751 7511
intro 8752
mp 8749 8750 8753
= 7578 9
inj 25 8
law 8756
+ 99 6
= 8758 1
subst 8759 7490 9 8550 3545
= 1 8758
addS 17 1
law 8762
refl 8743
law 8764
subst 8761 8743 7578 8763 8765
subst 7581 8743 9 8760 8766
mp 8755 8757 8767
mp 36 3545 8768
intro 8769
intro 8770
gen 8771
mp 8747 8754 8772
gen 8773
gen 8774
mp 41 8742 8775
intro 8776
+ 99 18
= 8778 1
+ 8415 5
= 8780 1
+ 8199 1
+ 17 99
+ 8783 1
+ 17 100
= 8784 8785
spec 7714 17 7715
spec 8786 1 8787
= 8780 13
spec 7594 5 7595
refl 19
law 8791
subst 8789 18 8199 8790 8792
subst 8781 8782 31 8788 8793
= 1 8780
+ 8415 1
+ 99 25
= 8796 8797
= 7006 8219
all 8799
spec 23 17 3545
spec 8800 5 8801
spec 8798 1 8802
subst 8795 19 20 8803 8792
subst 8779 19 31 8794 8804
gen 8805
gen 8806
gen 8807
mp 35 8777 8808
intro 8809
+ 17 13
+ 122 17
= 1 8812
spec 8800 1 8801
spec 7713 5 8814
refl 26
law 8816
subst 8813 26 8811 8815 8817
= 8778 100
refl 20
law 8820
subst 8819 8 13 7520 8821
subst 8779 8811 26 8818 8822
subst 8781 20 26 8823 8803
gen 8824
gen 8825
gen 8826
mp 30 8810 8827
intro 8828
+ 18 172
+ 17 7490
= 8830 8831
imp 21 8832
all 8833
+ 8 0
+ 5 7113
= 8835 8836
ind 21
+ 18 0
= 8839 1
= 18 25
= 1 7067
refl 7113
law 8843
subst 8842 7113 1 7117 8844
refl 8
law 8846
subst 8841 1 7113 8845 8847
add0 8
law 8849
subst 8840 8 8836 8848 8850
mp 8837 8838 8851
+ 8415 6
= 8853 1
s 19
s 8780
= 8856 1
s 20
s 8778
= 8859 1
+ 17 9
+ 99 758
= 8862 100
= 1 7504
subst 8864 7490 9 8550 7551
refl 8861
law 8866
subst 8863 9 7490 8865 8867
= 1 8862
addS 17 8
law 8870
subst 8869 8861 8858 8871 8867
subst 8860 8861 8831 8868 8872
= 8856 172
refl 8855
law 8875
subst 8874 19 20 3545 8876
subst 8857 8858 8831 8873 8877
addS 18 1
law 8879
subst 8854 8855 8831 8878 8880
intro 8881
gen 8882
mp 8834 8852 8883
gen 8884
gen 8885
mp 24 8829 8886
intro 8887
+ 172 5
= 7490 8889
imp 14 8890
all 8891
= 7113 2
ind 14
+ 0 5
= 1 8895
refl 2
law 8897
subst 8896 2 1 8402 8898
subst 8380 1 2 8899 7117
mp 8893 8894 8900
= 758 1
s 13
+ 6 17
= 1 8904
spec 11 1 3545
spec 10 5 8906
refl 8889
law 8908
subst 8905 8889 8903 8907 8909
= 758 172
refl 9
law 8912
subst 8911 8 13 3545 8913
subst 8902 8903 8889 8910 8914
subst 7505 9 8889 8915 8550
intro 8916
gen 8917
mp 8892 8901 8918
gen 8919
mp 16 8888 8920
intro 8921
+ 6 172
s 7490
= 8923 8924
imp 10 8925
all 8926
+ 172 0
= 8928 7114
ind 10
+ 6 0
= 8931 1
subst 7454 1 7113 8845 7479
add0 172
law 8934
subst 8932 172 7114 8933 8935
mp 8929 8930 8936
+ 155 6
= 8938 1
s 7
s 7506
= 8941 1
s 9
s 758
= 8944 172
refl 8943
law 8946
subst 8945 9 7490 8865 8947
= 8941 172
refl 8940
law 8950
subst 8949 7 9 3545 8951
subst 8942 8943 8924 8948 8952
addS 6 1
law 8954
subst 8939 8940 8924 8953 8955
intro 8956
gen 8957
mp 8927 8937 8958
gen 8959
mp 12 8922 8960
intro 8961
+ 0 172
= 8963 172
imp 3 8964
all 8965
+ 0 0
= 8967 0
ind 3
add0 0
law 8970
mp 8968 8969 8971
+ 0 6
= 8973 1
s 2
s 8895
= 8976 172
refl 8975
law 8978
subst 8977 2 1 3545 8979
addS 0 1
law 8981
subst 8974 8975 172 8980 8982
intro 8983
gen 8984
mp 8966 8972 8985
mp 4 8962 8986"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n5) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13))) → False)) → False) → (((∀ n24 : Nat, ((n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ n7)) → False)) → False) → ((n23 = (((Nat.succ n7) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n5) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) → False)) → False) → (((∀ n31 : Nat, ((n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) → False)) → False) → (((∀ n31 : Nat, ((n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13))) → False)) → False) → (((∀ n31 : Nat, ((n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)) → False)) → False) → False)) → False) → ((((((((∀ n31 : Nat, (((n29 + n31) = n7) → False)) → False) → ((n29 + n30) = n7)) → ((((∀ n31 : Nat, (((n7 + n31) = n29) → False)) → False) → (n30 = 0)) → False)) → False) → ((n26 = ((n27 * n29) + (n28 * n30))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n24 : Nat, ((n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n9) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n8) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n8)) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n5)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13)))) ∧ (∃ n24 : Nat, (n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ n7))) ∧ (n23 = (((Nat.succ n7) * n22) + n21))))))))))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)))) ∧ (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)))) ∧ (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n5)) → (∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1)))) ∧ (∃ n31 : Nat, (n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)))) ∧ (((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3)))) ∧ (∃ n31 : Nat, (n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)))) ∧ (((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13)))) ∧ (∃ n31 : Nat, (n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)))) ∧ ((((∃ n31 : Nat, ((n29 + n31) = n7)) → ((n29 + n30) = n7)) ∧ ((∃ n31 : Nat, ((n7 + n31) = n29)) → (n30 = 0))) ∧ (n26 = ((n27 * n29) + (n28 * n30))))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))))))))))))))))))) ∧ (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n24 : Nat, (n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21))))))))))))))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n9)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n8)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)))))))))))))))))))))))))))))))))))))))))) :=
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
