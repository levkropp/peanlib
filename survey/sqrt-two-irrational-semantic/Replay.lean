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
  peanis_table% "v n0
* 0 0
z
s 2
s 3
= 1 4
bot
imp 5 6
all 7"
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
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
* 118 17
+ 124 1
* 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
s 17
+ 137 1
= 138 6
imp 139 80
all 140
imp 141 80
imp 99 142
all 143
all 144
= 7 5
imp 146 80
all 147
imp 148 80
imp 149 80
all 150
= 138 5
imp 152 80
all 153
imp 154 80
imp 95 80
imp 155 156
all 157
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
imp 156 155
imp 99 169
all 170
all 171
+ 51 1
= 173 6
imp 174 80
all 175
imp 176 80
all 177
* 1 1
s 51
= 179 180
imp 181 80
hyp
= 1 51
imp 184 80
s 180
+ 186 1
= 187 180
imp 188 80
all 189
imp 190 80
spec 150 180 183
s 186
+ 193 1
= 194 180
imp 195 80
all 196
imp 197 80
= 187 193
imp 199 80
all 200
imp 201 80
= 194 5
imp 203 80
all 204
imp 205 80
= 187 5
imp 207 80
all 208
imp 209 80
imp 206 210
imp 202 211
= 187 17
imp 213 80
all 214
imp 215 80
imp 99 210
imp 216 217
all 218
spec 116 186 183
spec 219 193 220
spec 212 180 221
spec 93 186 183
mp 202 222 223
* 180 180
+ 225 1
= 226 180
imp 227 80
all 228
imp 229 80
= 194 225
imp 231 80
all 232
imp 233 80
= 226 5
imp 235 80
all 236
imp 237 80
imp 238 206
imp 234 239
= 194 17
imp 241 80
all 242
imp 243 80
imp 99 206
imp 244 245
all 246
spec 116 193 183
spec 247 225 248
spec 240 180 249
= 193 225
= 193 1
imp 252 206
spec 101 193 183
spec 253 225 254
+ 51 51
+ 51 256
+ 51 257
= 1 225
= 225 1
* 256 256
= 261 1
+ 256 256
+ 256 1
+ 51 173
= 264 265
+ 51 5
+ 267 1
+ 51 8
= 268 269
all 270
spec 23 51 183
spec 271 51 272
spec 266 256 273
* 51 256
+ 275 275
= 276 1
+ 256 275
= 278 264
= 275 1
* 51 51
+ 281 281
= 282 1
+ 51 281
= 284 173
spec 53 51 183
refl 284
law 287
subst 285 281 51 286 288
+ 1 281
= 282 290
refl 282
law 292
subst 291 281 51 286 293
subst 283 284 256 289 294
* 51 173
+ 281 52
= 296 297
* 51 8
* 51 5
+ 300 52
= 299 301
all 302
spec 71 51 183
spec 303 51 304
spec 298 51 305
subst 280 282 256 295 306
refl 278
law 308
subst 279 275 256 307 309
+ 1 275
= 276 311
refl 276
law 313
subst 312 275 256 307 314
subst 277 278 263 310 315
* 256 1
+ 52 52
= 317 318
* 267 1
+ 52 56
= 320 321
all 322
spec 77 51 183
spec 323 51 324
spec 319 256 325
subst 262 276 263 316 326
subst 262 263 258 274 327
* 256 180
= 329 317
= 1 256
= 256 1
+ 51 0
s 333
= 334 162
add0 51
law 336
refl 334
law 338
subst 335 333 51 337 339
addS 51 0
law 341
subst 332 334 180 340 342
refl 256
law 344
subst 331 256 180 343 345
refl 329
law 347
subst 330 180 256 346 348
* 1 180
= 225 350
refl 225
law 352
subst 351 180 256 346 353
subst 260 329 261 349 354
subst 260 261 258 328 355
subst 259 225 258 356 353
+ 257 51
= 358 1
+ 256 51
+ 51 360
= 361 173
spec 266 51 273
refl 361
law 364
subst 362 360 257 363 365
+ 257 1
+ 51 264
= 367 368
spec 271 256 272
spec 369 51 370
subst 359 361 258 366 371
s 257
= 1 358
+ 257 0
s 375
= 376 162
add0 257
law 378
refl 376
law 380
subst 377 375 257 379 381
addS 257 0
law 383
subst 359 376 373 382 384
refl 358
law 386
subst 374 358 373 385 387
= 193 162
= 186 1
s 256
= 1 360
= 360 1
+ 256 0
s 394
= 395 162
add0 256
law 397
refl 395
law 399
subst 396 394 256 398 400
addS 256 0
law 402
subst 393 395 391 401 403
refl 360
law 405
subst 392 360 391 404 406
= 186 162
refl 186
law 409
subst 408 180 256 346 410
subst 390 391 360 407 411
subst 390 360 257 363 412
refl 193
law 414
subst 389 186 257 413 415
subst 252 373 358 388 416
subst 252 358 258 372 417
subst 252 258 225 357 418
mp 251 255 419
mp 234 250 420
* 5 5
+ 422 1
= 423 180
imp 424 80
all 425
imp 426 80
= 226 422
imp 428 80
all 429
imp 430 80
* 17 17
= 226 432
imp 433 80
all 434
imp 435 80
+ 432 1
= 437 5
imp 438 80
all 439
imp 440 80
imp 441 238
imp 436 442
= 226 17
imp 444 80
all 445
imp 446 80
imp 99 238
imp 447 448
all 449
spec 116 225 183
spec 450 179 451
spec 443 180 452
+ 180 1
= 454 5
imp 455 80
all 456
imp 457 80
= 454 17
imp 459 80
all 460
imp 461 80
= 226 66
imp 463 80
all 464
imp 465 80
imp 458 466
imp 462 467
= 454 103
imp 469 80
all 470
imp 471 80
* 180 17
+ 473 1
= 474 126
imp 475 80
all 476
imp 477 80
imp 99 478
imp 472 479
all 480
all 481
spec 135 180 183
spec 482 1 483
spec 481 180 484
spec 468 1 485
= 51 1
imp 487 80
= 173 5
imp 489 80
all 490
imp 491 80
imp 488 458
imp 492 493
spec 171 51 183
spec 494 1 495
= 0 1
imp 497 80
imp 498 492
imp 88 499
spec 171 0 183
spec 500 1 501
spec 88 1 183
mp 88 502 503
refl 0
law 505
subst 160 0 1 183 506
mp 160 183 507
intro 508
mp 498 504 509
mp 492 496 510
refl 51
law 512
subst 184 51 1 183 513
mp 184 183 514
intro 515
mp 488 511 516
mp 458 486 517
mp 458 518 517
mp 431 453 519
= 422 1
imp 521 441
spec 101 179 183
spec 522 180 523
mp 181 524 183
mp 427 520 525
mp 230 421 526
mp 198 224 527
mp 191 192 528
intro 529
mp 182 183 530
intro 531
= 51 180
= 454 180
imp 534 80
all 535
imp 536 80
imp 458 488
spec 158 51 183
spec 538 180 539
spec 83 180 183
mp 537 540 541
= 281 1
= 1 422
= 422 179
refl 179
law 546
subst 545 1 51 183 547
subst 544 179 281 548 547
subst 543 179 180 183 549
= 1 281
refl 281
law 552
subst 551 281 51 286 553
subst 487 281 180 550 554
mp 533 542 555
intro 556
mp 182 183 557
intro 558
mp 185 532 559
intro 560
dne 561
mp 182 183 562
intro 563
= 0 180
= 173 180
imp 566 80
all 567
imp 568 80
imp 492 498
spec 158 0 183
spec 570 180 571
spec 177 51 183
mp 569 572 573
* 0 0
= 575 1
subst 545 1 0 183 547
subst 544 179 575 577 547
subst 576 179 180 183 578
= 1 575
mul0 0
law 581
refl 575
law 583
subst 580 575 0 582 584
subst 497 575 180 579 585
mp 565 574 586
intro 587
mp 182 183 588
intro 589
mp 161 564 590
intro 591
dne 592
gen 593
intro 594
imp 88 177
spec 144 0 183
spec 596 1 597
mp 88 598 503
gen 599
mp 178 595 600
intro 601
s 103
+ 603 1
= 604 17
imp 605 80
all 606
imp 607 80
spec 167 1 183
mp 161 609 183
s 118
+ 611 1
= 612 103
imp 613 80
all 614
imp 615 80
spec 614 1 183
+ 611 5
= 618 1
+ 103 5
= 1 103
+ 118 17
= 1 622
refl 620
law 624
subst 623 620 17 183 625
refl 17
law 627
subst 621 17 620 626 628
= 618 119
= 1 17
refl 5
law 632
subst 631 5 162 183 633
+ 1 103
+ 51 635
+ 103 162
+ 118 6
= 1 638
= 638 1
+ 103 173
+ 118 267
= 642 1
+ 51 104
+ 118 5
+ 51 645
= 646 173
+ 1 118
= 119 648
spec 15 103 183
spec 649 1 650
refl 644
law 652
subst 647 104 635 651 653
+ 118 173
+ 51 119
= 655 656
v n5
+ 658 8
+ 658 1
+ 5 660
= 659 661
all 662
spec 34 103 183
spec 663 51 664
spec 657 1 665
subst 643 644 636 654 666
= 638 119
= 6 1
+ 1 51
spec 15 1 183
spec 14 51 671
+ 5 51
= 1 673
= 673 1
+ 1 0
s 676
+ 5 0
s 678
= 679 162
add0 1
law 681
refl 677
law 683
subst 680 676 1 682 684
addS 1 0
law 686
subst 675 677 162 685 687
refl 670
law 689
subst 674 670 162 688 690
subst 669 670 173 672 691
refl 637
law 693
subst 668 162 173 692 694
subst 640 641 636 667 695
subst 639 637 636 696 694
+ 51 103
+ 698 1
+ 51 118
+ 700 5
= 701 1
+ 700 1
= 703 656
spec 271 103 272
spec 704 1 705
subst 702 644 636 654 706
= 618 13
= 611 1
+ 103 51
spec 649 51 650
+ 118 51
= 1 712
= 712 1
+ 103 0
s 715
+ 118 0
s 717
= 718 162
add0 103
law 720
refl 716
law 722
subst 719 715 103 721 723
addS 103 0
law 725
subst 714 716 603 724 726
refl 710
law 728
subst 713 710 603 727 729
subst 709 710 698 711 730
refl 604
law 732
subst 708 603 698 731 733
subst 619 699 636 707 734
subst 619 636 637 697 735
subst 630 162 5 634 736
subst 619 620 17 629 737
mp 605 617 738
intro 739
mp 616 183 740
intro 741
gen 742
mp 165 610 743
intro 744
dne 745
mp 608 183 746
intro 747
= 103 1
= 103 104
= 1 5
refl 1
law 752
subst 751 1 0 183 753
= 1 715
+ 17 0
add0 17
law 757
refl 756
law 759
subst 755 756 17 758 760
subst 750 0 1 754 761
subst 749 25 5 183 762
mp 37 183 763
intro 764
dne 765
mp 608 183 766
intro 767
mp 161 748 768
intro 769
dne 770
mp 608 183 771
intro 772
gen 773
mp 98 183 774
intro 775
dne 776
intro 777
intro 778
gen 779
gen 780
mp 172 602 781
intro 782
= 162 0
imp 784 80
= 6 162
imp 786 80
all 787
imp 788 80
imp 785 789
imp 167 790
all 791
= 0 0
imp 793 80
= 0 162
imp 795 80
all 796
imp 797 80
imp 794 798
ind 167
mp 793 183 506
intro 801
dne 802
intro 803
mp 799 800 804
= 162 162
spec 787 1 183
refl 162
law 808
mp 806 807 809
intro 810
intro 811
intro 812
gen 813
mp 792 805 814
mp 168 783 815
intro 816
= 138 17
imp 818 80
all 819
imp 820 80
spec 150 5 183
= 8 17
imp 823 80
all 824
imp 825 80
= 604 5
imp 827 80
all 828
imp 829 80
imp 99 830
imp 608 831
= 612 17
imp 833 80
all 834
imp 835 80
= 612 5
imp 837 80
all 838
imp 839 80
imp 99 840
imp 836 841
all 842
spec 116 6 183
spec 843 1 844
spec 832 5 845
mp 155 846 183
spec 101 1 183
spec 100 5 848
subst 631 5 1 183 633
mp 751 849 850
mp 826 847 851
mp 821 822 852
intro 853
intro 854
gen 855
gen 856
mp 159 817 857
intro 858
nz 1
law 860
+ 5 162
= 862 678
+ 1 6
= 864 676
= 6 0
imp 865 866
+ 1 137
= 868 13
= 137 5
imp 869 870
all 871
spec 46 162 183
spec 872 0 873
spec 867 5 874
+ 17 6
= 876 1
+ 137 5
= 878 1
= 1 756
add0 5
law 881
refl 678
law 883
subst 880 678 5 882 884
subst 879 5 678 885 183
+ 51 13
= 1 878
+ 51 17
+ 889 5
= 890 1
+ 51 18
= 892 173
= 25 42
spec 15 5 183
spec 894 1 895
refl 269
law 897
subst 893 8 13 896 898
+ 889 1
+ 51 25
= 900 901
spec 271 5 272
spec 902 1 903
subst 891 269 887 899 904
= 878 13
= 137 1
spec 894 51 895
+ 17 51
= 1 909
= 909 1
s 756
= 912 162
refl 679
law 914
subst 913 678 5 882 915
addS 5 0
law 917
subst 911 679 6 916 918
refl 673
law 920
subst 910 673 6 919 921
subst 907 673 267 908 922
refl 7
law 924
subst 906 6 267 923 925
subst 879 268 887 905 926
subst 888 7 887 927 925
+ 5 173
+ 17 267
= 930 1
+ 17 173
= 932 901
+ 103 8
+ 5 104
= 934 935
all 936
spec 34 5 183
spec 937 51 938
spec 933 1 939
subst 931 269 887 899 940
= 876 25
refl 862
law 943
subst 942 162 173 692 944
subst 877 929 887 941 945
subst 877 887 7 928 946
subst 877 7 678 886 947
mp 863 875 948
mp 784 861 949
mp 80 183 950
intro 951
gen 952
mp 148 183 953
intro 954
dne 955
intro 956
gen 957
mp 151 859 958
intro 959
= 604 137
imp 961 80
all 962
imp 963 80
spec 962 1 183
+ 603 5
= 966 162
= 1 620
refl 25
law 969
subst 968 25 5 183 970
subst 631 5 25 971 633
= 966 1
+ 51 42
s 25
s 620
= 1 976
= 976 1
+ 42 51
+ 5 103
+ 980 51
= 981 1
+ 1 889
= 929 269
spec 34 1 183
spec 33 51 985
spec 984 17 986
+ 1 909
+ 5 710
= 989 8
= 104 635
spec 15 17 183
spec 991 51 992
refl 988
law 994
subst 990 909 889 993 995
+ 980 1
= 997 935
spec 23 1 183
spec 22 17 999
spec 998 51 1000
subst 982 988 983 996 1001
subst 982 983 974 987 1002
s 42
= 1 981
+ 42 0
s 1006
+ 980 0
s 1008
= 1009 162
add0 42
law 1011
refl 1007
law 1013
subst 1010 1006 42 1012 1014
addS 42 0
law 1016
subst 982 1007 1004 1015 1017
refl 979
law 1019
subst 1005 979 1004 1018 1020
= 976 162
spec 991 1 992
refl 975
law 1024
subst 1022 25 42 1023 1025
subst 978 1004 979 1021 1026
subst 978 979 974 1003 1027
subst 977 975 974 1028 1025
+ 698 5
= 1030 1
+ 51 620
= 1032 173
refl 901
law 1034
subst 1033 25 42 1023 1035
= 699 644
spec 271 17 272
spec 1037 1 1038
subst 1031 901 974 1036 1039
= 966 13
= 603 1
= 1 710
= 710 1
= 716 162
refl 912
law 1046
subst 1045 756 17 758 1047
addS 17 0
law 1049
subst 1044 912 137 1048 1050
refl 909
law 1052
subst 1043 909 137 1051 1053
subst 1042 909 889 993 1054
refl 138
law 1056
subst 1041 137 889 1055 1057
subst 973 900 974 1040 1058
subst 973 974 975 1029 1059
subst 967 25 5 972 1060
mp 139 965 1061
intro 1062
mp 964 183 1063
intro 1064
gen 1065
mp 98 183 1066
intro 1067
dne 1068
intro 1069
gen 1070
gen 1071
mp 145 960 1072
intro 1073
* 658 103
+ 1075 1
= 1076 124
imp 1077 80
all 1078
imp 1079 80
v n6
* 1081 118
+ 1082 1
= 1083 1075
imp 1084 80
all 1085
imp 1086 80
* 5 103
* 118 1
+ 1088 1089
+ 1075 1090
= 1091 124
spec 1085 1090 183
* 17 118
+ 1094 61
+ 1082 1095
* 1 103
= 1096 1097
+ 658 5
= 1 658
+ 1081 17
= 1 1101
refl 1099
law 1103
subst 1102 1099 118 183 1104
refl 118
law 1106
subst 1100 118 1099 1105 1107
* 1101 5
+ 1094 1109
+ 1082 1110
* 1101 1
= 1111 1112
= 1 645
refl 104
law 1115
subst 1114 104 17 183 1116
subst 621 17 104 1117 628
= 1111 1
* 1 658
* 103 658
+ 1088 1121
+ 1120 1122
+ 61 1123
* 1099 104
* 1101 645
= 1 1126
= 1126 1
+ 5 658
* 1129 635
+ 17 1081
+ 5 118
* 1131 1132
= 1133 1
+ 61 1088
+ 1120 1121
+ 1135 1136
* 5 17
+ 1138 1094
* 5 1081
* 118 1081
+ 1140 1141
+ 1139 1142
= 1143 1
+ 1088 1136
+ 61 1145
+ 1094 1142
+ 1138 1147
+ 1138 1
= 1148 1149
+ 1140 1
+ 1094 1151
+ 1094 1
+ 1140 1153
= 1152 1154
+ 1121 8
+ 1121 1
+ 5 1157
= 1156 1158
all 1159
spec 34 1088 183
spec 1160 1120 1161
spec 1155 1121 1162
refl 1146
law 1164
subst 1150 1145 1123 1163 1165
+ 1139 1
+ 1138 1153
= 1167 1168
* 17 103
+ 1170 5
+ 1171 1
+ 1170 8
= 1172 1173
all 1174
spec 23 61 183
spec 1175 1088 1176
spec 1169 1136 1177
subst 1144 1146 1124 1166 1178
* 5 635
* 658 635
+ 1180 1181
* 17 1132
* 1081 1132
+ 1183 1184
= 1185 1
+ 1135 1181
+ 1139 1184
= 1188 1167
= 1184 1
* 658 1
+ 1191 1075
* 1081 5
+ 1193 1082
= 1194 1
+ 1120 1075
+ 1140 1082
= 1197 1151
* 1081 1
* 1 1081
= 1199 1200
spec 63 658 183
spec 1201 103 1202
refl 1196
law 1204
subst 1198 1075 1121 1203 1205
+ 1 1082
= 1194 1207
spec 1201 1 1202
refl 1192
law 1210
subst 1208 1191 1120 1209 1211
subst 1195 1196 1136 1206 1212
* 1081 8
+ 1193 1199
= 1214 1215
v n7
* 1217 8
* 1217 5
* 1217 1
+ 1219 1220
= 1218 1221
all 1222
spec 71 658 183
spec 1223 1 1224
spec 1216 103 1225
subst 1190 1192 1136 1213 1226
refl 1187
law 1228
subst 1189 1181 1136 1227 1229
+ 1 1184
= 1185 1231
= 1183 1
+ 56 1088
+ 66 1094
+ 1 1094
= 1235 1236
* 1 17
= 67 1238
spec 63 5 183
spec 1239 1 1240
refl 1234
law 1242
subst 1237 56 61 1241 1243
* 103 8
* 103 1
+ 126 1246
= 1245 1247
all 1248
spec 71 5 183
spec 1249 1 1250
spec 69 103 1251
subst 1233 1234 1135 1244 1252
refl 1182
law 1254
subst 1232 1180 1135 1253 1255
subst 1186 1187 1137 1230 1256
* 1131 1
+ 67 1199
= 1258 1259
* 620 1
+ 1246 56
= 1261 1262
all 1263
spec 77 5 183
spec 1264 658 1265
spec 1260 635 1266
subst 1134 1182 1137 1257 1267
subst 1134 1137 1124 1179 1268
* 1129 104
* 1131 645
= 1271 1258
refl 1270
law 1273
subst 1272 104 635 651 1274
* 1 645
= 1126 1276
+ 1081 1
+ 1 1081
= 1278 1279
spec 15 658 183
spec 1280 5 1281
refl 1125
law 1283
subst 1277 1099 1129 1282 1284
subst 1128 1270 1130 1275 1285
subst 1128 1130 1124 1269 1286
subst 1127 1125 1124 1287 1284
+ 1120 1088
+ 61 1289
+ 1121 1290
+ 1140 1094
+ 1138 1292
+ 1141 1293
= 1294 1
+ 1121 1289
+ 61 1296
+ 1141 1292
+ 1138 1298
= 1299 1149
= 1298 1
+ 1121 1088
+ 1120 1302
+ 1141 1094
+ 1140 1304
= 1305 1151
+ 1141 1
+ 1 1141
= 1307 1308
spec 15 1121 183
spec 1309 1088 1310
refl 1303
law 1312
subst 1306 1302 1122 1311 1313
+ 1141 1151
+ 1140 1307
= 1315 1316
* 658 1217
+ 1318 8
+ 1318 1
+ 5 1320
= 1319 1321
all 1322
spec 34 1121 183
spec 1323 1120 1324
spec 1317 1088 1325
subst 1301 1303 1123 1314 1326
refl 1297
law 1328
subst 1300 1296 1123 1327 1329
+ 1141 1149
+ 1138 1307
= 1331 1332
spec 1323 61 1324
spec 1333 1289 1334
subst 1295 1297 1124 1330 1335
* 1099 1
+ 1088 1337
+ 1121 1338
+ 1141 1110
= 1340 1307
= 1110 1
+ 61 1120
+ 1088 1343
+ 1138 1140
+ 1094 1345
= 1346 1
+ 1088 1120
+ 61 1348
+ 1094 1140
+ 1138 1350
= 1351 1149
= 1153 1236
spec 15 1088 183
spec 1353 1120 1354
refl 1349
law 1356
subst 1352 1348 1289 1355 1357
+ 1094 1149
= 1359 1168
spec 1160 61 1161
spec 1360 1120 1361
subst 1347 1349 1290 1358 1362
= 1110 1153
= 1109 1
* 1129 1
* 1131 5
= 1367 1
+ 56 1191
+ 66 1193
= 1370 1
+ 61 1191
+ 1138 1193
= 1373 1149
refl 1372
law 1375
subst 1374 1191 1120 1209 1376
+ 1 1193
= 1370 1378
refl 1369
law 1380
subst 1379 56 61 1241 1381
subst 1371 1372 1343 1377 1382
spec 1260 1 1266
subst 1368 1369 1343 1383 1384
= 1109 61
refl 1337
law 1387
subst 1386 1099 1129 1282 1388
subst 1365 1366 1343 1385 1389
refl 1338
law 1391
subst 1364 1337 1343 1390 1392
subst 1342 1344 1290 1363 1393
refl 1339
law 1395
subst 1341 1338 1290 1394 1396
+ 1 1110
= 1111 1398
+ 1075 1338
refl 1400
law 1401
subst 1399 1075 1121 1203 1402
subst 1119 1339 1291 1397 1403
subst 1119 1291 1124 1336 1404
subst 1119 1124 1125 1288 1405
subst 1113 104 17 1118 1406
subst 1098 1099 118 1108 1407
mp 1092 1093 1408
intro 1409
mp 1087 183 1410
intro 1411
gen 1412
mp 107 183 1413
intro 1414
dne 1415
mp 1080 183 1416
intro 1417
gen 1418
mp 122 183 1419
intro 1420
dne 1421
intro 1422
intro 1423
gen 1424
gen 1425
gen 1426
gen 1427
mp 136 1074 1428
intro 1429
= 119 17
imp 1431 80
all 1432
imp 1433 80
= 660 103
imp 1435 80
all 1436
imp 1437 80
+ 118 8
= 1439 17
spec 1436 8 183
+ 658 18
= 1442 1
= 1442 13
= 1 118
+ 658 17
= 1 1446
refl 645
law 1448
subst 1447 645 103 183 1449
refl 103
law 1451
subst 1445 103 645 1450 1452
+ 1 1132
+ 645 1
+ 1446 5
= 1 1456
= 1456 1
+ 1132 1
+ 17 658
+ 1460 5
= 1461 1
+ 5 648
spec 937 1 938
spec 32 118 1464
+ 5 119
+ 17 1099
= 1467 25
+ 1 658
= 660 1469
spec 15 118 183
spec 1470 1 1471
refl 1466
law 1473
subst 1468 119 648 1472 1474
+ 1460 1
+ 17 660
= 1476 1477
+ 620 1
= 1479 934
all 1480
spec 23 5 183
spec 1481 118 1482
spec 1478 1 1483
subst 1462 1466 1463 1475 1484
subst 1462 1463 1454 1465 1485
= 1456 13
spec 1470 5 1471
refl 1455
law 1489
subst 1487 645 1132 1488 1490
subst 1458 1459 1454 1486 1491
subst 1457 1455 1454 1492 1490
+ 118 13
+ 5 17
+ 658 1495
= 1496 1
+ 1 645
+ 5 1446
= 1499 8
refl 1498
law 1501
subst 1500 645 1132 1488 1502
+ 1081 8
+ 5 1278
= 1504 1505
all 1506
spec 34 118 183
spec 1507 1 1508
spec 662 5 1509
subst 1497 1498 1454 1503 1510
= 1442 660
refl 1439
law 1513
subst 1512 8 13 896 1514
subst 1443 1494 1454 1511 1515
subst 1443 1454 1455 1493 1516
subst 1444 645 103 1453 1517
subst 1443 104 17 1118 1518
mp 1440 1441 1519
intro 1520
mp 1438 183 1521
intro 1522
gen 1523
mp 107 183 1524
intro 1525
dne 1526
mp 1434 183 1527
intro 1528
gen 1529
mp 107 183 1530
intro 1531
dne 1532
intro 1533
intro 1534
gen 1535
gen 1536
gen 1537
mp 117 1430 1538
intro 1539
= 678 1
spec 97 0 183
= 756 1
subst 1543 5 1 183 882
mp 1541 1542 1544
intro 1545
intro 1546
gen 1547
gen 1548
mp 102 1540 1549
intro 1550
= 670 162
spec 91 51 183
= 1 6
subst 1554 162 173 692 809
subst 675 173 162 1555 672
mp 1552 1553 1556
intro 1557
gen 1558
mp 94 1551 1559
intro 1560
spec 86 1 183
spec 3 1 183
mp 3 1562 1563
intro 1564
gen 1565
mp 89 1561 1566
intro 1567
= 676 1
spec 81 0 183
mp 1569 1570 682
intro 1571
gen 1572
mp 84 1568 1573
intro 1574
+ 103 17
* 1576 5
= 1577 1
* 1 18
* 5 1576
= 1580 1
+ 1238 61
+ 1088 1138
= 1583 1
+ 67 61
+ 126 1138
+ 126 1
= 1586 1587
spec 63 1 183
spec 62 5 1589
refl 1585
law 1591
subst 1588 61 56 1590 1592
+ 1 1138
= 1583 1594
spec 62 17 1589
refl 1582
law 1597
subst 1595 1238 67 1596 1598
subst 1584 1585 74 1593 1599
* 5 104
+ 1088 56
= 1601 1602
spec 71 1 183
spec 70 17 1604
spec 1603 5 1605
subst 1581 1582 74 1600 1606
* 1576 1
* 1 1576
= 1608 1609
spec 63 18 183
spec 1610 1 1611
subst 1578 1579 74 1607 1612
gen 1613
gen 1614
gen 1615
mp 78 1575 1616
intro 1617
* 17 862
* 17 162
+ 66 1620
= 1619 1621
imp 69 1622
all 1623
* 5 676
* 5 0
+ 56 1626
= 1625 1627
ind 69
* 17 678
= 1630 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1634 1635
* 17 0
= 1 1637
mul0 5
law 1639
refl 1626
law 1641
subst 1638 1626 0 1640 1642
refl 1633
law 1644
subst 1636 0 1626 1643 1645
= 1 1634
add0 56
law 1648
subst 1647 1633 56 1649 1645
subst 1632 1633 1627 1646 1650
= 1630 67
refl 1625
law 1653
subst 1652 676 1 682 1654
subst 1631 56 1627 1651 1655
mp 1628 1629 1656
* 103 876
= 1658 1
* 17 9
s 18
* 103 1661
= 1662 1
+ 65 17
* 103 18
+ 1665 103
= 1666 1
+ 68 17
* 103 17
+ 1669 126
+ 1670 103
= 1671 1
+ 67 17
+ 66 1673
+ 126 103
+ 1669 1675
+ 1669 1
= 1676 1677
* 103 6
= 1 1679
mulS 17 1
law 1681
refl 1620
law 1683
subst 1680 1620 1673 1682 1684
refl 1674
law 1686
subst 1678 1673 1620 1685 1687
+ 1670 1
+ 1669 1587
= 1689 1690
* 118 103
+ 1692 5
+ 1693 1
+ 1692 8
= 1694 1695
all 1696
spec 23 66 183
spec 1697 67 1698
spec 1691 17 1699
subst 1672 1674 1621 1688 1700
= 1666 635
refl 1664
law 1703
subst 1702 65 68 183 1704
subst 1667 1668 1621 1701 1705
mulS 17 8
law 1707
subst 1663 1664 1621 1706 1708
= 1658 1246
addS 5 1
law 1711
refl 1619
law 1713
subst 1710 862 9 1712 1714
subst 1659 1660 1621 1709 1715
intro 1716
gen 1717
mp 1624 1657 1718
gen 1719
gen 1720
mp 72 1618 1721
intro 1722
* 5 162
* 162 5
= 1724 1725
imp 62 1726
all 1727
* 1 0
= 1729 48
ind 62
= 1626 1
* 0 5
= 1 1733
spec 49 1 183
refl 48
law 1736
subst 1734 48 0 1735 1737
mul0 1
law 1739
subst 1732 0 48 1738 1740
mp 1730 1731 1741
* 17 6
= 1743 1
+ 56 5
+ 66 17
= 1746 1
+ 61 5
* 6 17
= 1 1749
spec 59 1 183
spec 58 5 1751
refl 1725
law 1753
subst 1750 1725 1748 1752 1754
= 1746 42
refl 1745
law 1757
subst 1756 56 61 183 1758
subst 1747 1748 1725 1755 1759
mulS 5 1
law 1761
subst 1744 1745 1725 1760 1762
intro 1763
gen 1764
mp 1728 1742 1765
gen 1766
mp 64 1723 1767
intro 1768
* 6 162
+ 1724 162
= 1770 1771
imp 58 1772
all 1773
* 162 0
+ 1729 0
= 1775 1776
ind 58
* 6 0
= 1779 1
+ 1626 0
= 1 1781
add0 1729
law 1783
refl 1776
law 1785
subst 1782 1776 1729 1784 1786
= 1 1626
refl 1729
law 1789
subst 1788 1729 0 1740 1790
subst 497 1729 1776 1787 1791
mul0 162
law 1793
subst 1780 0 1776 1792 1794
mp 1777 1778 1795
* 137 6
= 1797 1
+ 55 6
* 137 5
+ 1800 137
= 1801 1
+ 57 6
+ 66 5
+ 1804 137
= 1805 1
+ 57 5
s 1807
+ 1804 17
s 1809
= 1810 1
+ 1745 1
s 1812
+ 1746 5
s 1814
= 1815 1
+ 1745 162
+ 1746 6
= 1818 864
= 1 1743
refl 1724
law 1821
subst 1820 1724 1745 1762 1822
refl 1817
law 1824
subst 1819 1745 1724 1823 1825
= 1 1818
addS 1745 1
law 1828
subst 1827 1817 1813 1829 1825
subst 1816 1817 1771 1826 1830
= 1810 162
+ 1804 1
+ 1635 5
= 1833 1834
+ 1669 5
+ 1836 1
+ 1677 5
= 1837 1838
all 1839
spec 29 56 183
spec 1840 1 1841
spec 1835 5 1842
refl 1808
law 1844
subst 1832 1807 1812 1843 1845
subst 1811 1813 1771 1831 1846
addS 57 5
law 1848
subst 1806 1808 1771 1847 1849
= 1801 868
refl 1799
law 1852
subst 1851 55 57 183 1853
subst 1802 1803 1771 1850 1854
mulS 6 1
law 1856
subst 1798 1799 1771 1855 1857
intro 1858
gen 1859
mp 1774 1796 1860
gen 1861
mp 60 1769 1862
intro 1863
* 51 162
= 1865 162
imp 53 1866
all 1867
* 51 0
= 1869 0
ind 53
mul0 51
law 1872
mp 1870 1871 1873
* 51 6
= 1875 1
+ 52 51
+ 300 51
= 1878 1
+ 52 0
s 1880
+ 300 0
s 1882
= 1883 1
s 52
s 300
= 1886 162
refl 1885
law 1888
subst 1887 52 1 183 1889
= 1883 162
add0 52
law 1892
refl 1881
law 1894
subst 1891 1880 52 1893 1895
subst 1884 1885 162 1890 1896
addS 52 0
law 1898
subst 1879 1881 162 1897 1899
mulS 51 1
law 1901
subst 1876 1877 162 1900 1902
intro 1903
gen 1904
mp 1868 1874 1905
mp 54 1864 1906
intro 1907
* 0 162
= 1909 0
imp 49 1910
all 1911
= 575 0
ind 49
mp 1913 1914 582
* 0 6
= 1916 1
+ 48 0
+ 1733 0
= 1919 1
add0 48
law 1921
subst 1920 48 0 183 1922
mulS 0 1
law 1924
subst 1917 1918 0 1923 1925
intro 1926
gen 1927
mp 1912 1915 1928
mp 50 1908 1929
intro 1930
= 104 25
= 103 17
imp 1932 1933
= 119 8
= 118 5
imp 1935 1936
all 1937
spec 40 17 183
spec 1938 5 1939
spec 1934 1 1940
= 620 1
= 980 1
spec 14 5 671
subst 1943 13 8 1944 183
subst 1942 42 8 1945 1023
mp 36 1941 1946
intro 1947
gen 1948
gen 1949
gen 1950
mp 47 1931 1951
intro 1952
+ 17 162
= 1954 862
imp 1955 37
imp 38 1956
all 1957
= 678 676
imp 1959 95
ind 38
= 17 1
subst 1543 676 1 682 183
subst 1962 678 1 1963 885
intro 1964
mp 1960 1961 1965
= 975 9
inj 25 8
law 1968
+ 103 6
= 1970 1
subst 1971 862 9 1712 183
= 1 1970
addS 17 1
law 1974
refl 1954
law 1976
subst 1973 1954 975 1975 1977
subst 978 1954 9 1972 1978
mp 1967 1969 1979
mp 36 183 1980
intro 1981
intro 1982
gen 1983
mp 1958 1966 1984
gen 1985
gen 1986
mp 41 1953 1987
intro 1988
+ 103 18
= 1990 1
+ 1576 5
= 1992 1
+ 1495 1
+ 17 103
+ 1995 1
+ 17 104
= 1996 1997
spec 1481 17 1482
spec 1998 1 1999
= 1992 13
spec 991 5 992
refl 19
law 2003
subst 2001 18 1495 2002 2004
subst 1993 1994 31 2000 2005
= 1 1992
+ 1576 1
+ 103 25
= 2008 2009
= 1455 1439
all 2011
spec 23 17 183
spec 2012 5 2013
spec 2010 1 2014
subst 2007 19 20 2015 2004
subst 1991 19 31 2006 2016
gen 2017
gen 2018
gen 2019
mp 35 1989 2020
intro 2021
+ 17 13
+ 620 17
= 1 2024
spec 2012 1 2013
spec 1480 5 2026
refl 26
law 2028
subst 2025 26 2023 2027 2029
= 1990 104
refl 20
law 2032
subst 2031 8 13 896 2033
subst 1991 2023 26 2030 2034
subst 1993 20 26 2035 2015
gen 2036
gen 2037
gen 2038
mp 30 2022 2039
intro 2040
+ 18 162
+ 17 862
= 2042 2043
imp 21 2044
all 2045
+ 8 0
+ 5 676
= 2047 2048
ind 21
+ 18 0
= 2051 1
= 18 25
= 1 678
refl 676
law 2055
subst 2054 676 1 682 2056
refl 8
law 2058
subst 2053 1 676 2057 2059
add0 8
law 2061
subst 2052 8 2048 2060 2062
mp 2049 2050 2063
+ 1576 6
= 2065 1
s 19
s 1992
= 2068 1
s 20
s 1990
= 2071 1
+ 17 9
+ 103 1661
= 2074 104
= 1 876
subst 2076 862 9 1712 944
refl 2073
law 2078
subst 2075 9 862 2077 2079
= 1 2074
addS 17 8
law 2082
subst 2081 2073 2070 2083 2079
subst 2072 2073 2043 2080 2084
= 2068 162
refl 2067
law 2087
subst 2086 19 20 183 2088
subst 2069 2070 2043 2085 2089
addS 18 1
law 2091
subst 2066 2067 2043 2090 2092
intro 2093
gen 2094
mp 2046 2064 2095
gen 2096
gen 2097
mp 24 2041 2098
intro 2099
+ 162 5
= 862 2101
imp 14 2102
all 2103
= 676 2
ind 14
+ 0 5
= 1 2107
refl 2
law 2109
subst 2108 2 1 1563 2110
subst 1541 1 2 2111 682
mp 2105 2106 2112
= 1661 1
s 13
+ 6 17
= 1 2116
spec 11 1 183
spec 10 5 2118
refl 2101
law 2120
subst 2117 2101 2115 2119 2121
= 1661 162
refl 9
law 2124
subst 2123 8 13 183 2125
subst 2114 2115 2101 2122 2126
subst 877 9 2101 2127 1712
intro 2128
gen 2129
mp 2104 2113 2130
gen 2131
mp 16 2100 2132
intro 2133
+ 6 162
s 862
= 2135 2136
imp 10 2137
all 2138
+ 162 0
= 2140 677
ind 10
+ 6 0
= 2143 1
subst 786 1 676 2057 809
add0 162
law 2146
subst 2144 162 677 2145 2147
mp 2141 2142 2148
+ 137 6
= 2150 1
s 7
s 878
= 2153 1
s 9
s 1661
= 2156 162
refl 2155
law 2158
subst 2157 9 862 2077 2159
= 2153 162
refl 2152
law 2162
subst 2161 7 9 183 2163
subst 2154 2155 2136 2160 2164
addS 6 1
law 2166
subst 2151 2152 2136 2165 2167
intro 2168
gen 2169
mp 2139 2149 2170
gen 2171
mp 12 2134 2172
intro 2173
+ 0 162
= 2175 162
imp 3 2176
all 2177
+ 0 0
= 2179 0
ind 3
add0 0
law 2182
mp 2180 2181 2183
+ 0 6
= 2185 1
s 2
s 2107
= 2188 162
refl 2187
law 2190
subst 2189 2 1 183 2191
addS 0 1
law 2193
subst 2186 2187 162 2192 2194
intro 2195
gen 2196
mp 2178 2184 2197
mp 4 2174 2198"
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
    (∀ n0 : Nat, (((n0 * n0) = (Nat.succ (Nat.succ 0))) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((n0 * n0) = (Nat.succ (Nat.succ 0))) → False)) :=
  exportedNegative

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
