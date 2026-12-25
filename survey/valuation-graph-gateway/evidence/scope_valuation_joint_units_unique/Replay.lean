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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 3
imp 9 11
v n4
= 13 3
imp 14 11
s 4
+ 16 1
v n1
* 4 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n2
* 1 20
+ 26 4
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
s 25
+ 35 1
v n9
= 36 37
imp 38 6
all 39
imp 40 6
s 18
+ 42 1
* 35 10
s 44
= 43 45
imp 46 6
all 47
imp 48 6
* 1 45
+ 50 18
= 13 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 49 56
imp 57 6
v n11
* 18 59
s 60
+ 61 1
s 35
* 63 10
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 1 65
+ 70 60
= 13 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 41 79
all 80
all 81
s 10
+ 83 1
v n7
s 85
* 86 18
s 87
= 84 88
imp 89 6
all 90
imp 91 6
* 1 88
+ 93 10
= 25 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 92 99
imp 100 6
imp 101 6
imp 82 102
imp 103 6
imp 104 6
imp 34 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
* 1 10
v n5
= 114 115
imp 116 6
imp 113 117
imp 118 6
imp 119 6
all 120
imp 121 6
= 17 0
imp 123 6
all 124
imp 125 6
imp 14 6
* 0 1
= 128 10
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 126 134
imp 135 6
imp 122 136
imp 137 6
imp 138 6
imp 15 139
imp 140 6
imp 141 6
imp 12 142
imp 143 6
= 18 3
imp 9 145
imp 14 145
= 36 85
imp 148 6
all 149
imp 150 6
imp 151 79
all 152
all 153
s 115
* 155 18
s 156
= 84 157
imp 158 6
all 159
imp 160 6
* 1 157
+ 162 10
= 25 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 161 168
imp 169 6
imp 170 6
imp 154 171
imp 172 6
imp 173 6
imp 34 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
all 180
imp 181 6
* 1 18
= 183 115
imp 184 6
imp 182 185
imp 186 6
imp 187 6
all 188
imp 189 6
= 128 18
imp 191 6
all 192
imp 193 6
imp 194 6
imp 127 195
imp 126 196
imp 197 6
imp 190 198
imp 199 6
imp 200 6
imp 147 201
imp 202 6
imp 203 6
imp 146 204
imp 205 6
= 25 1
imp 206 207
imp 144 208
all 209
all 210
all 211
all 212
all 213
all 214"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
imp 860 317
all 1042
all 1043
imp 317 1044
all 1045
= 128 51
imp 1047 89
all 1048
imp 1049 89
= 5 0
imp 1050 1051
= 17 0
imp 1053 1051
* 5 795
s 1055
+ 1056 1
= 1057 273
imp 1058 89
all 1059
imp 1060 89
+ 278 1055
= 127 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
imp 266 1069
imp 983 1070
all 1071
all 1072
imp 1073 1018
imp 1074 89
imp 1075 89
imp 247 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 64 112
imp 1085 89
imp 1084 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 232 127
imp 1092 89
all 1093
imp 1094 89
imp 1053 89
* 127 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1095 1103
imp 1104 89
imp 1091 1105
imp 1106 89
imp 1107 89
imp 1054 1108
imp 1109 89
imp 1110 89
imp 1052 1111
imp 1112 89
imp 1113 1052
all 1114
all 1115
all 1116
all 1117
+ 267 1
= 1119 51
imp 1120 89
all 1121
imp 1122 89
imp 1123 1053
= 112 0
imp 1125 1053
= 169 762
imp 1127 89
all 1128
imp 1129 89
v n10
* 5 1131
s 1132
+ 1133 1
= 1134 273
imp 1135 89
all 1136
imp 1137 89
+ 278 1132
= 127 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 266 1146
imp 1130 1147
all 1148
all 1149
* 861 5
s 1151
= 737 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 247 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 1 17
= 1178 127
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 232 267
imp 1186 89
all 1187
imp 1188 89
imp 1125 89
* 267 1
= 1191 17
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1189 1197
imp 1198 89
imp 1185 1199
imp 1200 89
imp 1201 89
imp 1126 1202
imp 1203 89
imp 1204 89
imp 1124 1205
imp 1206 89
imp 1084 317
imp 1207 1208
all 1209
all 1210
all 1211
all 1212
all 1213
= 634 1004
imp 1215 89
all 1216
imp 1217 89
+ 1009 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1002 1227
imp 1228 89
imp 1229 89
imp 247 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1029 104
imp 1238 1239
all 1240
all 1241
all 1242
all 1243
imp 1084 1085
imp 1207 1245
all 1246
all 1247
all 1248
all 1249
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 326 5
imp 1256 89
all 1257
imp 1258 89
imp 1255 1259
imp 330 1260
all 1261
all 1262
all 1263
imp 755 1070
all 1265
all 1266
imp 1267 849
imp 1268 89
imp 1269 89
imp 247 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
+ 762 584
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 1070
all 1284
all 1285
* 267 112
s 1287
+ 1288 1
+ 584 127
s 1290
* 1291 5
s 1292
= 1289 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 1287
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1286 1307
imp 1308 89
imp 1309 89
imp 247 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1278 1318
all 1319
all 1320
imp 860 1321
all 1322
all 1323
all 1324
imp 1130 1070
all 1326
all 1327
= 634 1152
imp 1329 89
all 1330
imp 1331 89
+ 1157 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1343 89
imp 247 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1084 1255
imp 1352 1353
imp 132 1354
all 1355
all 1356
all 1357
all 1358
all 1359
* 421 1
= 1361 148
imp 1362 89
all 1363
imp 1364 89
imp 1365 1255
imp 1096 1366
all 1367
all 1368
all 1369
imp 983 1147
all 1371
all 1372
imp 1373 1018
imp 1374 89
imp 1375 89
imp 247 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 1085
all 1385
= 1191 5
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
= 169 795
imp 1392 89
all 1393
imp 1394 89
imp 1395 1147
all 1396
all 1397
s 591
* 1399 5
s 1400
= 737 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 112
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 247 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 569
all 1427
= 128 17
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
imp 1432 1428
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1391 1437
imp 1386 1438
imp 1096 1439
imp 1189 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1245
imp 1113 1447
all 1448
all 1449
all 1450
all 1451
imp 1113 1104
all 1453
all 1454
all 1455
all 1456
imp 1084 569
all 1458
imp 1113 1459
all 1460
all 1461
all 1462
all 1463
= 113 51
imp 1465 89
all 1466
imp 1467 89
imp 1468 1051
= 0 0
imp 1470 1051
= 64 0
imp 1472 89
imp 1029 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 232 112
imp 1479 89
all 1480
imp 1481 89
imp 1470 89
imp 1259 89
imp 1483 1484
imp 1482 1485
imp 1486 89
imp 1478 1487
imp 1488 89
imp 1489 89
imp 1471 1490
imp 1491 89
imp 1492 89
imp 1469 1493
imp 1494 89
imp 1495 1051
all 1496
all 1497
all 1498
+ 584 1
= 1500 51
imp 1501 89
all 1502
imp 1503 89
imp 1504 1125
= 127 0
imp 1506 1125
v n11
* 5 1508
s 1509
+ 1510 1
= 1511 273
imp 1512 89
all 1513
imp 1514 89
+ 278 1509
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 266 1523
imp 1395 1524
all 1525
all 1526
imp 1527 1415
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 1030 267
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 232 584
imp 1546 89
all 1547
imp 1548 89
imp 1506 89
* 584 1
= 1551 112
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1549 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 1561 89
imp 1507 1562
imp 1563 89
imp 1564 89
imp 1505 1565
imp 1566 89
imp 1504 1051
imp 1506 1051
imp 983 1524
all 1570
all 1571
imp 1572 1018
imp 1573 89
imp 1574 89
imp 247 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 64 267
imp 1584 89
imp 1583 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 1551 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1550 1595
imp 1549 1596
imp 1597 89
imp 1590 1598
imp 1599 89
imp 1600 89
imp 1569 1601
imp 1602 89
imp 1603 89
imp 1568 1604
imp 1605 89
= 112 5
imp 1606 1607
imp 1567 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
imp 1538 89
all 1616
v n12
* 5 1618
s 1619
+ 1620 1
= 1621 273
imp 1622 89
all 1623
imp 1624 89
+ 278 1619
= 127 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 266 1633
imp 755 1634
all 1635
all 1636
imp 1637 849
imp 1638 89
imp 1639 89
imp 247 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
hyp
spec 907 267 1652
spec 1651 112 1653
spec 198 1 1652
= 0 1
imp 1656 89
imp 317 1657
spec 189 0 1652
spec 1658 1 1659
+ 591 1
= 1661 51
imp 1662 89
all 1663
imp 1664 89
imp 1665 1506
= 267 0
imp 1667 1506
= 169 1131
imp 1669 89
all 1670
imp 1671 89
imp 1672 1634
all 1673
all 1674
s 762
* 1676 5
s 1677
= 737 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 112
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 89
imp 1675 1692
imp 1693 89
imp 1694 89
imp 247 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
* 1 127
= 1704 584
imp 1705 89
imp 1703 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
= 232 591
imp 1712 89
all 1713
imp 1714 89
imp 1667 89
* 591 1
= 1717 127
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1715 1723
imp 1724 89
imp 1711 1725
imp 1726 89
imp 1727 89
imp 1668 1728
imp 1729 89
imp 1730 89
imp 1666 1731
imp 1732 89
+ 762 1
= 1734 51
imp 1735 89
all 1736
imp 1737 89
imp 1738 1667
= 584 0
imp 1740 1667
= 169 1508
imp 1742 89
all 1743
imp 1744 89
v n13
* 5 1746
s 1747
+ 1748 1
= 1749 273
imp 1750 89
all 1751
imp 1752 89
+ 278 1747
= 127 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 266 1761
imp 1745 1762
all 1763
all 1764
s 795
* 1766 5
s 1767
= 737 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 112
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1781 89
imp 1765 1782
imp 1783 89
imp 1784 89
imp 247 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
* 1 267
= 1794 591
imp 1795 89
imp 1793 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
= 232 762
imp 1802 89
all 1803
imp 1804 89
imp 1740 89
* 762 1
= 1807 267
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1805 1813
imp 1814 89
imp 1801 1815
imp 1816 89
imp 1817 89
imp 1741 1818
imp 1819 89
imp 1820 89
imp 1739 1821
imp 1822 89
imp 1703 317
imp 1823 1824
+ 795 1
= 1826 51
imp 1827 89
all 1828
imp 1829 89
imp 1830 1740
= 591 0
imp 1832 1740
= 169 1618
imp 1834 89
all 1835
imp 1836 89
v n14
* 5 1838
s 1839
+ 1840 1
= 1841 273
imp 1842 89
all 1843
imp 1844 89
+ 278 1839
= 127 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 266 1853
imp 1837 1854
all 1855
all 1856
s 1131
* 1858 5
s 1859
= 737 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 112
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1857 1874
imp 1875 89
imp 1876 89
imp 247 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 1178 762
imp 1886 89
imp 1885 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
= 232 795
imp 1893 89
all 1894
imp 1895 89
imp 1832 89
* 795 1
= 1898 17
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1896 1904
imp 1905 89
imp 1892 1906
imp 1907 89
imp 1908 89
imp 1833 1909
imp 1910 89
imp 1911 89
imp 1831 1912
imp 1913 89
imp 1793 317
imp 1914 1915
all 1916
+ 1131 1
= 1918 51
imp 1919 89
all 1920
imp 1921 89
imp 1922 1053
= 762 0
imp 1924 1053
v n15
* 5 1926
s 1927
+ 1928 1
= 1929 273
imp 1930 89
all 1931
imp 1932 89
+ 278 1927
= 127 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 266 1941
imp 1130 1942
all 1943
all 1944
imp 1945 1166
imp 1946 89
imp 1947 89
imp 247 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 1178 795
imp 1957 89
imp 1956 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 232 1131
imp 1964 89
all 1965
imp 1966 89
imp 1924 89
* 1131 1
= 1969 17
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1967 1975
imp 1976 89
imp 1963 1977
imp 1978 89
imp 1979 89
imp 1925 1980
imp 1981 89
imp 1982 89
imp 1923 1983
imp 1984 89
imp 983 1854
all 1986
all 1987
imp 1988 1018
imp 1989 89
imp 1990 89
imp 247 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 317
imp 1985 2000
all 2001
all 2002
+ 1508 1
= 2004 51
imp 2005 89
all 2006
imp 2007 89
imp 2008 1053
v n16
* 5 2010
s 2011
+ 2012 1
= 2013 273
imp 2014 89
all 2015
imp 2016 89
+ 278 2011
= 127 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 266 2025
imp 1130 2026
all 2027
all 2028
imp 2029 1166
imp 2030 89
imp 2031 89
imp 247 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 1180
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
= 232 1508
imp 2046 89
all 2047
imp 2048 89
* 1508 1
= 2050 17
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 1190 2055
imp 2049 2056
imp 2057 89
imp 2045 2058
imp 2059 89
imp 2060 89
imp 1126 2061
imp 2062 89
imp 2063 89
imp 2009 2064
imp 2065 89
imp 983 1942
all 2067
all 2068
imp 2069 1018
imp 2070 89
imp 2071 89
imp 247 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 317
imp 2066 2081
all 2082
all 2083
all 2084
spec 1213 584 1652
spec 2085 267 2086
spec 2003 127 2087
spec 1917 112 2088
spec 1825 1 2089
mp 1733 2090 1652
mp 1538 2091 1652
mp 317 1660 2092
= 1 5
refl 1
law 2095
subst 2094 1 0 1652 2096
mp 1656 2093 2097
intro 2098
mp 192 1655 2099
= 127 17
* 127 193
= 2102 220
* 267 193
* 112 193
= 2104 2105
= 267 112
imp 2106 2107
* 584 193
= 2109 221
= 584 5
imp 2110 2111
all 2112
spec 229 127 1652
spec 2113 17 2114
spec 2108 1 2115
= 1191 326
* 267 17
= 2118 1
* 5 127
* 17 267
= 2121 1
= 591 1
* 5 17
= 1 421
= 326 1030
spec 66 17 1652
spec 2126 5 2127
refl 69
law 2129
subst 2125 69 2124 2128 2130
* 17 112
= 1 2132
imp 1130 1634
all 2134
all 2135
imp 2136 1341
imp 2137 89
imp 2138 89
imp 247 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 1738 1125
imp 1740 1125
imp 1395 1762
all 2150
all 2151
imp 2152 1415
imp 2153 89
imp 2154 89
imp 247 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
= 1030 591
imp 2164 89
imp 2163 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
= 1807 112
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1806 2175
imp 1805 2176
imp 2177 89
imp 2170 2178
imp 2179 89
imp 2180 89
imp 2149 2181
imp 2182 89
imp 2183 89
imp 2148 2184
imp 2185 89
imp 1830 1506
imp 1832 1506
imp 1672 1854
all 2189
all 2190
imp 2191 1692
imp 2192 89
imp 2193 89
imp 247 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 1704 762
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 1898 127
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 1897 2214
imp 1896 2215
imp 2216 89
imp 2209 2217
imp 2218 89
imp 2219 89
imp 2188 2220
imp 2221 89
imp 2222 89
imp 2187 2223
imp 2224 89
imp 2163 2164
imp 2225 2226
imp 1922 1667
imp 1924 1667
imp 1745 1942
all 2230
all 2231
imp 2232 1782
imp 2233 89
imp 2234 89
imp 247 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 1958
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 1977
imp 2249 89
imp 2250 89
imp 2229 2251
imp 2252 89
imp 2253 89
imp 2228 2254
imp 2255 89
= 64 762
imp 2202 2257
imp 2256 2258
all 2259
= 795 0
imp 2261 1053
= 1178 1131
imp 2263 89
imp 2040 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2261 89
imp 2270 2055
imp 2049 2271
imp 2272 89
imp 2269 2273
imp 2274 89
imp 2275 89
imp 2262 2276
imp 2277 89
imp 2278 89
imp 2009 2279
imp 2280 89
= 64 795
imp 2080 2282
imp 2281 2283
all 2284
all 2285
+ 1618 1
= 2287 51
imp 2288 89
all 2289
imp 2290 89
imp 2291 1053
v n17
* 5 2293
s 2294
+ 2295 1
= 2296 273
imp 2297 89
all 2298
imp 2299 89
+ 278 2294
= 127 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 266 2308
imp 1130 2309
all 2310
all 2311
imp 2312 1166
imp 2313 89
imp 2314 89
imp 247 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 1180
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
= 232 1618
imp 2329 89
all 2330
imp 2331 89
* 1618 1
= 2333 17
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 1190 2338
imp 2332 2339
imp 2340 89
imp 2328 2341
imp 2342 89
imp 2343 89
imp 1126 2344
imp 2345 89
imp 2346 89
imp 2292 2347
imp 2348 89
imp 983 2026
all 2350
all 2351
imp 2352 1018
imp 2353 89
imp 2354 89
imp 247 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 1085
imp 2349 2364
all 2365
all 2366
all 2367
spec 1250 591 1652
spec 2368 584 2369
spec 2286 112 2370
spec 2260 17 2371
spec 2227 5 2372
mp 2186 2373 1652
imp 583 1762
all 2375
all 2376
+ 635 1
* 371 5
s 2379
= 2378 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 267
= 17 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2393 89
imp 2377 2394
imp 2395 89
imp 2396 89
imp 247 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
* 1 584
= 2406 762
imp 2407 89
imp 1885 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 1898 584
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 1897 2418
imp 1896 2419
imp 2420 89
imp 2413 2421
imp 2422 89
imp 2423 89
imp 1833 2424
imp 2425 89
imp 2426 89
imp 1831 2427
imp 2428 89
imp 2257 89
imp 2202 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 1898 5
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 1897 2440
imp 1896 2441
imp 2442 89
imp 2435 2443
imp 2444 89
imp 2445 89
imp 2188 2446
imp 2447 89
imp 2448 89
imp 2187 2449
imp 2450 89
= 584 127
imp 2451 2452
imp 2429 2453
imp 1922 1832
imp 1924 1832
= 169 1746
imp 2457 89
all 2458
imp 2459 89
imp 2460 1942
all 2461
all 2462
s 1508
* 2464 5
s 2465
= 737 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 112
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2463 2480
imp 2481 89
imp 2482 89
imp 247 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
* 1 591
= 2492 795
imp 2493 89
imp 2491 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 1969 591
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 1968 2504
imp 1967 2505
imp 2506 89
imp 2499 2507
imp 2508 89
imp 2509 89
imp 2456 2510
imp 2511 89
imp 2512 89
imp 2455 2513
imp 2514 89
imp 1922 1051
imp 1924 1051
imp 2282 89
imp 2080 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 1969 5
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 1968 2528
imp 1967 2529
imp 2530 89
imp 2523 2531
imp 2532 89
imp 2533 89
imp 2517 2534
imp 2535 89
imp 2536 89
imp 2516 2537
imp 2538 89
= 591 5
imp 2539 2540
imp 2515 2541
all 2542
imp 2008 1924
imp 2261 1924
= 169 1838
imp 2546 89
all 2547
imp 2548 89
imp 2549 2026
all 2550
all 2551
s 1618
* 2553 5
s 2554
= 737 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 112
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
imp 2552 2569
imp 2570 89
imp 2571 89
imp 247 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
= 1030 1131
imp 2581 89
imp 2580 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
= 2050 112
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2270 2592
imp 2049 2593
imp 2594 89
imp 2587 2595
imp 2596 89
imp 2597 89
imp 2545 2598
imp 2599 89
imp 2600 89
imp 2544 2601
imp 2602 89
imp 2008 1051
imp 2261 1051
= 64 1131
imp 2606 89
imp 2363 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 2050 5
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2270 2617
imp 2049 2618
imp 2619 89
imp 2612 2620
imp 2621 89
imp 2622 89
imp 2605 2623
imp 2624 89
imp 2625 89
imp 2604 2626
imp 2627 89
= 762 5
imp 2628 2629
imp 2603 2630
all 2631
all 2632
imp 2291 1125
= 1131 0
imp 2635 1125
imp 1395 2309
all 2637
all 2638
imp 2639 1415
imp 2640 89
imp 2641 89
imp 247 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 1030 1508
imp 2651 89
imp 2650 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2635 89
= 2333 112
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2658 2663
imp 2332 2664
imp 2665 89
imp 2657 2666
imp 2667 89
imp 2668 89
imp 2636 2669
imp 2670 89
imp 2671 89
imp 2634 2672
imp 2673 89
imp 2291 1051
imp 2635 1051
imp 983 2309
all 2677
all 2678
imp 2679 1018
imp 2680 89
imp 2681 89
imp 247 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 64 1508
imp 2691 89
imp 2690 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 2333 5
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2658 2702
imp 2332 2703
imp 2704 89
imp 2697 2705
imp 2706 89
imp 2707 89
imp 2676 2708
imp 2709 89
imp 2710 89
imp 2675 2711
imp 2712 89
imp 2713 1607
imp 2674 2714
all 2715
all 2716
all 2717
+ 1746 1
= 2719 51
imp 2720 89
all 2721
imp 2722 89
imp 2723 1125
v n18
* 5 2725
s 2726
+ 2727 1
= 2728 273
imp 2729 89
all 2730
imp 2731 89
+ 278 2726
= 127 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 266 2740
imp 1395 2741
all 2742
all 2743
imp 2744 1415
imp 2745 89
imp 2746 89
imp 247 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 1540
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
= 232 1746
imp 2761 89
all 2762
imp 2763 89
* 1746 1
= 2765 112
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 1550 2770
imp 2764 2771
imp 2772 89
imp 2760 2773
imp 2774 89
imp 2775 89
imp 1507 2776
imp 2777 89
imp 2778 89
imp 2724 2779
imp 2780 89
imp 2723 1051
imp 983 2741
all 2783
all 2784
imp 2785 1018
imp 2786 89
imp 2787 89
imp 247 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 1585
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
= 2765 5
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 1550 2806
imp 2764 2807
imp 2808 89
imp 2801 2809
imp 2810 89
imp 2811 89
imp 1569 2812
imp 2813 89
imp 2814 89
imp 2782 2815
imp 2816 89
imp 2817 1607
imp 2781 2818
all 2819
all 2820
all 2821
all 2822
spec 1614 591 1652
spec 2823 584 2824
spec 2718 267 2825
spec 2633 127 2826
spec 2543 112 2827
spec 2454 17 2828
mp 1823 2829 1652
mp 2186 2830 1652
subst 2405 267 112 2831 1652
mp 2147 2374 2832
refl 2124
law 2834
subst 2133 2124 584 2833 2835
subst 2123 2124 69 2131 2836
= 634 1678
imp 2838 89
all 2839
imp 2840 89
+ 1683 127
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 1675 2850
imp 2851 89
imp 2852 89
imp 247 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 1793 1795
imp 2429 2862
imp 2491 1958
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 1977
imp 2869 89
imp 2870 89
imp 2456 2871
imp 2872 89
imp 2873 89
imp 2455 2874
imp 2875 89
imp 1885 2257
imp 2876 2877
all 2878
spec 2286 267 2370
spec 2879 127 2880
spec 2863 5 2881
mp 1823 2882 1652
mp 2861 2883 1652
subst 2122 584 69 2837 2884
= 1191 1794
spec 66 127 1652
spec 2886 5 2887
subst 2119 2120 69 2885 2888
subst 2117 5 193 1652 2889
mp 2103 2116 2890
mp 2101 1652 2891
intro 2892
gen 2893
mp 196 2100 2894
intro 2895
dne 2896
mp 1607 1652 2897
intro 2898
gen 2899
mp 1617 1654 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
intro 2911
imp 1504 89
= 25 127
imp 2914 89
all 2915
imp 2916 89
= 1119 5
imp 2918 89
all 2919
imp 2920 89
= 8 267
imp 2922 89
all 2923
imp 2924 89
= 127 1
imp 2925 2926
imp 2921 2927
spec 214 112 1652
spec 2928 5 2929
= 59 584
imp 2931 89
all 2932
imp 2933 89
imp 1538 2934
all 2935
imp 2936 1432
imp 1432 2936
imp 2938 89
imp 2937 2939
imp 1583 1584
all 2941
imp 2136 1166
imp 2943 89
imp 2944 89
imp 247 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 64 584
imp 2953 2954
all 2955
= 1717 5
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
= 59 591
imp 2962 89
all 2963
imp 2964 89
imp 1703 2965
all 2966
= 1119 112
imp 2968 89
all 2969
imp 2970 89
imp 2967 2971
imp 2971 2967
imp 2973 89
imp 2972 2974
imp 2975 89
imp 2961 2976
imp 2956 2977
imp 1716 2978
imp 1715 2979
imp 983 1762
all 2981
all 2982
imp 2983 1018
imp 2984 89
imp 2985 89
imp 247 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 64 591
imp 2994 2995
all 2996
= 1807 5
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
= 59 762
imp 3003 89
all 3004
imp 3005 89
imp 1793 3006
all 3007
= 1500 17
imp 3009 89
all 3010
imp 3011 89
imp 3008 3012
imp 3012 3008
imp 3014 89
imp 3013 3015
imp 3016 89
imp 3002 3017
imp 2997 3018
imp 1806 3019
imp 1805 3020
all 3021
imp 1999 1085
all 3023
imp 1885 569
all 3025
= 1661 17
imp 3027 89
all 3028
imp 3029 89
imp 3026 3030
imp 3030 3026
imp 3032 89
imp 3031 3033
imp 3034 89
imp 2440 3035
imp 3024 3036
imp 1096 3037
imp 1896 3038
all 3039
all 3040
imp 2080 1085
all 3042
imp 1395 1942
all 3044
all 3045
imp 3046 1415
imp 3047 89
imp 3048 89
imp 247 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 569
all 3058
imp 3059 1432
imp 1432 3059
imp 3061 89
imp 3060 3062
imp 3063 89
imp 2528 3064
imp 3043 3065
imp 1096 3066
imp 1967 3067
all 3068
all 3069
all 3070
spec 1445 267 1652
spec 3071 112 3072
spec 3041 127 3073
spec 3022 5 3074
spec 2980 1 3075
= 1661 5
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
= 7 591
imp 3082 89
all 3083
imp 3084 89
imp 3081 3085
spec 631 267 1652
spec 3086 51 3087
mp 2913 3088 1652
mp 1549 3076 3089
mp 1550 3090 1652
imp 1665 1053
imp 1667 1053
imp 2954 89
imp 2953 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 1716 2961
imp 1715 3100
imp 3101 89
imp 3099 3102
imp 3103 89
imp 3104 89
imp 3093 3105
imp 3106 89
imp 3107 89
imp 3092 3108
imp 3109 89
imp 3110 2956
imp 1738 1051
imp 1740 1051
imp 2995 89
imp 2994 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 1806 3002
imp 1805 3120
imp 3121 89
imp 3119 3122
imp 3123 89
imp 3124 89
imp 3113 3125
imp 3126 89
imp 3127 89
imp 3112 3128
imp 3129 89
imp 3130 2997
all 3131
imp 1830 1051
imp 1999 1086
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 1096 2440
imp 1896 3139
imp 3140 89
imp 3138 3141
imp 3142 89
imp 3143 89
imp 1054 3144
imp 3145 89
imp 3146 89
imp 3133 3147
imp 3148 89
imp 3149 3024
all 3150
all 3151
spec 1451 267 1652
spec 3152 127 3153
spec 3132 5 3154
spec 3111 1 3155
mp 1606 3156 1652
mp 2942 3091 3157
imp 3110 3101
imp 3130 3121
all 3160
imp 3149 3140
all 3162
all 3163
spec 1456 267 1652
spec 3164 127 3165
spec 3161 5 3166
spec 3159 1 3167
mp 1606 3168 1652
mp 1549 3169 3089
mp 1550 3170 1652
mp 1595 3158 3171
mp 2937 1652 1652
intro 3173
intro 3174
mp 2940 3172 3175
intro 3176
dne 3177
imp 1703 3094
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 3102
imp 3184 89
imp 3185 89
imp 1668 3186
imp 3187 89
imp 3188 89
imp 1666 3189
imp 3190 89
imp 3191 2967
imp 2994 3006
all 3193
imp 3130 3194
all 3195
imp 1999 569
all 3197
imp 3149 3198
all 3199
all 3200
spec 1463 267 1652
spec 3201 127 3202
spec 3196 112 3203
spec 3192 17 3204
mp 1567 3205 1652
mp 2936 3178 3206
mp 1432 2930 3207
imp 1583 2934
all 3209
imp 3210 2917
imp 2917 3210
imp 3212 89
imp 3211 3213
imp 1538 1539
all 3215
imp 1703 2954
all 3217
imp 2953 2965
all 3219
= 113 267
imp 3221 89
all 3222
imp 3223 89
imp 3220 3224
imp 3224 3220
imp 3226 89
imp 3225 3227
imp 3228 89
imp 2961 3229
imp 3218 3230
imp 1716 3231
imp 1715 3232
imp 2163 3006
all 3234
imp 3235 1432
imp 1432 3235
imp 3237 89
imp 3236 3238
imp 3239 89
imp 3002 3240
imp 2997 3241
imp 1806 3242
imp 1805 3243
all 3244
imp 2202 569
all 3246
= 1119 17
imp 3248 89
all 3249
imp 3250 89
imp 3247 3251
imp 3251 3247
imp 3253 89
imp 3252 3254
imp 3255 89
imp 2440 3256
imp 3024 3257
imp 1096 3258
imp 1896 3259
all 3260
all 3261
spec 3071 5 3072
spec 3262 127 3263
spec 3245 112 3264
spec 3233 17 3265
mp 1549 3266 3089
mp 1550 3267 1652
imp 3191 3218
spec 3132 112 3154
spec 3269 17 3270
mp 1567 3271 1652
mp 3216 3268 3272
imp 3191 3101
spec 3161 112 3166
spec 3274 17 3275
mp 1567 3276 1652
mp 1549 3277 3089
mp 1550 3278 1652
mp 1556 3273 3279
mp 3211 1652 1652
intro 3281
intro 3282
mp 3214 3280 3283
intro 3284
dne 3285
imp 3110 3220
spec 3196 5 3203
spec 3287 1 3288
mp 1606 3289 1652
mp 3210 3286 3290
mp 2917 3208 3291
mp 1607 1652 3292
intro 3293
= 1 17
imp 1583 1473
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 1483 1595
imp 1549 3301
imp 3302 89
imp 3300 3303
imp 3304 89
imp 3305 89
imp 1471 3306
imp 3307 89
imp 3308 89
imp 1568 3309
imp 3310 89
imp 1470 1053
imp 2953 1473
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 1483 2961
imp 1715 3318
imp 3319 89
imp 3317 3320
imp 3321 89
imp 3322 89
imp 3312 3323
imp 3324 89
imp 3325 89
imp 3092 3326
imp 3327 89
imp 3328 1053
imp 2994 1473
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 1483 3002
imp 1805 3335
imp 3336 89
imp 3334 3337
imp 3338 89
imp 3339 89
imp 1471 3340
imp 3341 89
imp 3342 89
imp 3112 3343
imp 3344 89
imp 3345 1051
all 3346
spec 1498 267 1652
spec 3347 5 3348
spec 3329 1 3349
imp 191 1053
= 1178 5
imp 3352 89
imp 2953 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
= 1717 17
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 192 3363
imp 1715 3364
imp 3365 89
imp 3358 3366
imp 3367 89
imp 3368 89
imp 3351 3369
imp 3370 89
imp 3371 89
imp 3092 3372
imp 3373 89
subst 3374 127 0 1652 1652
mp 3311 3350 3375
refl 5
law 3377
subst 3295 5 0 3376 3378
imp 1470 1125
= 1030 0
imp 3381 89
imp 1538 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 1483 1556
imp 1549 3388
imp 3389 89
imp 3387 3390
imp 3391 89
imp 3392 89
imp 3380 3393
imp 3394 89
imp 3395 89
imp 1505 3396
imp 3397 89
imp 1470 1506
imp 1703 1473
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 3320
imp 3405 89
imp 3406 89
imp 3399 3407
imp 3408 89
imp 3409 89
imp 1666 3410
imp 3411 89
imp 3412 1506
spec 3347 112 3348
spec 3413 17 3414
imp 191 1506
= 1704 5
imp 3417 89
imp 1703 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 192 1722
imp 1715 3424
imp 3425 89
imp 3423 3426
imp 3427 89
imp 3428 89
imp 3416 3429
imp 3430 89
imp 3431 89
imp 1666 3432
imp 3433 89
subst 3434 127 0 1652 1652
mp 3398 3415 3435
subst 2926 0 5 3379 3436
mp 1607 1652 3437
intro 3438
mp 1550 3294 3439
intro 3440
dne 3441
mp 1607 1652 3442
intro 3443
imp 3110 3092
imp 3130 3112
all 3446
imp 3149 3133
all 3448
all 3449
spec 1117 267 1652
spec 3450 127 3451
spec 3447 5 3452
spec 3445 1 3453
mp 1606 3454 1652
mp 1504 3455 1652
subst 3295 5 0 3456 3378
imp 3191 1666
spec 3447 112 3452
spec 3458 17 3459
mp 1567 3460 1652
mp 1504 3461 1652
subst 2926 0 5 3457 3462
mp 1607 1652 3463
intro 3464
mp 2913 3444 3465
intro 3466
dne 3467
intro 3468
intro 3469
gen 3470
gen 3471
gen 3472
gen 3473
gen 3474
gen 3475
mp 1615 2912 3476
intro 3477
refl 0
law 3479
mp 1470 1652 3480
intro 3481
mp 1486 1652 1652
intro 3483
intro 3484
mp 1488 1652 3485
intro 3486
dne 3487
mp 1486 3482 3488
intro 3489
mp 1478 1652 1652
intro 3491
intro 3492
mp 1488 1652 3493
intro 3494
dne 3495
mp 1478 3490 3496
intro 3497
mp 1489 1652 1652
intro 3499
intro 3500
mp 1491 1652 3501
intro 3502
dne 3503
mp 1489 3498 3504
intro 3505
mp 1471 1652 1652
intro 3507
intro 3508
mp 1491 1652 3509
intro 3510
dne 3511
mp 1471 3506 3512
intro 3513
mp 1492 1652 1652
intro 3515
intro 3516
mp 1494 1652 3517
intro 3518
dne 3519
mp 1492 3514 3520
intro 3521
mp 1469 1652 1652
intro 3523
intro 3524
mp 1494 1652 3525
intro 3526
dne 3527
mp 1469 3522 3528
intro 3529
mp 1495 3530 1652
intro 3531
gen 3532
gen 3533
gen 3534
mp 1499 3478 3535
intro 3536
spec 567 5 1652
imp 1177 1179
imp 1567 3539
= 1178 584
imp 3541 89
imp 1703 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 1716 3363
imp 1715 3548
imp 3549 89
imp 3547 3550
imp 3551 89
imp 3552 89
imp 1668 3553
imp 3554 89
imp 3555 89
imp 1666 3556
imp 3557 89
imp 1538 1584
imp 3558 3559
all 3560
imp 1738 1053
imp 1740 1053
imp 1130 1762
all 3564
all 3565
imp 3566 1166
imp 3567 89
imp 3568 89
imp 247 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 1178 591
imp 3578 89
imp 3577 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
= 1807 17
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 1806 3589
imp 1805 3590
imp 3591 89
imp 3584 3592
imp 3593 89
imp 3594 89
imp 3563 3595
imp 3596 89
imp 3597 89
imp 3562 3598
imp 3599 89
imp 983 1634
all 3601
all 3602
imp 3603 1018
imp 3604 89
imp 3605 89
imp 247 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 2954
imp 3600 3615
all 3616
all 3617
imp 1830 1053
imp 1130 1854
all 3620
all 3621
imp 3622 1166
imp 3623 89
imp 3624 89
imp 247 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 1180
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 1190 1903
imp 1896 3639
imp 3640 89
imp 3638 3641
imp 3642 89
imp 3643 89
imp 1126 3644
imp 3645 89
imp 3646 89
imp 3619 3647
imp 3648 89
imp 2994 1085
imp 3649 3650
all 3651
all 3652
all 3653
spec 1250 127 1652
spec 3654 112 3655
spec 3618 17 3656
spec 3561 5 3657
spec 3540 1 3658
mp 1207 3659 1652
mp 1084 3660 1652
mp 1085 3538 3661
intro 3662
intro 3663
gen 3664
intro 3665
gen 3666
gen 3667
gen 3668
gen 3669
mp 1464 3537 3670
intro 3671
mp 1095 1652 1652
mp 1096 3673 1652
intro 3674
mp 1104 1652 1652
intro 3676
intro 3677
mp 1106 1652 3678
intro 3679
dne 3680
mp 1104 3675 3681
intro 3682
mp 1091 1652 1652
intro 3684
intro 3685
mp 1106 1652 3686
intro 3687
dne 3688
mp 1091 3683 3689
intro 3690
mp 1107 1652 1652
intro 3692
intro 3693
mp 1109 1652 3694
intro 3695
dne 3696
mp 1107 3691 3697
intro 3698
mp 1054 1652 1652
intro 3700
intro 3701
mp 1109 1652 3702
intro 3703
dne 3704
mp 1054 3699 3705
intro 3706
mp 1110 1652 1652
intro 3708
intro 3709
mp 1112 1652 3710
intro 3711
dne 3712
mp 1110 3707 3713
intro 3714
mp 1052 1652 1652
intro 3716
intro 3717
mp 1112 1652 3718
intro 3719
dne 3720
mp 1052 3715 3721
intro 3722
mp 1113 3723 1652
intro 3724
intro 3725
intro 3726
gen 3727
gen 3728
gen 3729
gen 3730
mp 1457 3672 3731
intro 3732
intro 3661
gen 3734
intro 3735
gen 3736
gen 3737
gen 3738
gen 3739
mp 1452 3733 3740
intro 3741
imp 1384 89
all 3743
imp 755 1524
all 3745
all 3746
imp 3747 849
imp 3748 89
imp 3749 89
imp 247 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
spec 907 127 1652
spec 3761 5 3762
imp 1672 1524
all 3764
all 3765
imp 3766 1692
imp 3767 89
imp 3768 89
imp 247 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
spec 1651 127 1653
= 2124 127
* 17 591
* 3782 1
= 3783 267
imp 3784 89
all 3785
imp 3786 89
= 1717 112
imp 3788 89
all 3789
imp 3790 89
= 3783 2132
imp 3792 89
all 3793
imp 3794 89
imp 1051 89
* 112 762
* 3797 1
= 3798 148
imp 3799 89
all 3800
imp 3801 89
imp 3802 3001
imp 1096 3803
* 146 1
* 127 5
= 3805 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 1255
imp 1190 3811
all 3812
spec 1369 5 1652
spec 3813 584 3814
spec 3804 17 3815
= 267 1
subst 3295 5 0 1652 3378
spec 49 17 1652
subst 3381 0 5 3818 3819
subst 2133 2124 127 1652 2835
subst 3817 2124 0 3820 3821
mp 1506 1652 3822
intro 3823
mp 3796 3816 3824
= 3798 5
imp 3826 89
all 3827
imp 3828 89
subst 3829 127 2124 3821 1652
mp 3795 3825 3830
mp 3791 1652 3831
intro 3832
= 3783 5
imp 3834 89
all 3835
imp 3836 89
= 3798 17
imp 3838 89
all 3839
imp 3840 89
imp 1255 3829
imp 3841 3842
* 127 795
* 3844 1
= 3845 17
imp 3846 89
all 3847
imp 3848 89
= 3845 5
imp 3850 89
all 3851
imp 3852 89
imp 1255 3853
imp 3849 3854
all 3855
spec 1263 909 1652
spec 3856 1 3857
spec 3843 127 3858
= 169 1676
imp 3860 89
all 3861
imp 3862 89
imp 3863 1524
all 3864
all 3865
s 3844
+ 3867 1
s 861
* 3869 5
s 3870
= 3868 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 3844
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
imp 3884 89
imp 3866 3885
imp 3886 89
imp 3887 89
imp 247 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
= 634 584
imp 3897 89
all 3898
imp 3899 89
= 2378 591
imp 3901 89
all 3902
imp 3903 89
= 169 1766
imp 3905 89
all 3906
imp 3907 89
imp 3908 1634
all 3909
all 3910
* 267 1131
s 3912
+ 3913 1
s 1399
* 3915 5
s 3916
= 3914 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 3912
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3930 89
imp 3911 3931
imp 3932 89
imp 3933 89
imp 247 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 1745 1634
all 3943
all 3944
imp 3945 1782
imp 3946 89
imp 3947 89
imp 247 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 3829
imp 3942 3957
imp 3904 3958
+ 861 1
= 3960 762
imp 3961 89
all 3962
imp 3963 89
= 169 1858
imp 3965 89
all 3966
imp 3967 89
imp 3968 1762
all 3969
all 3970
s 1676
* 3972 5
s 3973
= 634 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 127
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
imp 3971 3988
imp 3989 89
imp 3990 89
imp 247 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 1837 1762
all 4000
all 4001
imp 4002 1874
imp 4003 89
imp 4004 89
imp 247 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 1255
imp 3999 4014
imp 3964 4015
all 4016
+ 1399 1
= 4018 112
imp 4019 89
all 4020
imp 4021 89
= 169 2464
imp 4023 89
all 4024
imp 4025 89
imp 4026 1854
all 4027
all 4028
s 1766
* 4030 5
s 4031
= 634 4032
imp 4033 89
all 4034
imp 4035 89
* 1 4032
+ 4037 127
= 17 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
imp 4045 89
imp 4029 4046
imp 4047 89
imp 4048 89
imp 247 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 1999 1255
imp 4057 4058
imp 4022 4059
all 4060
all 4061
imp 1945 1341
imp 4063 89
imp 4064 89
imp 247 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 2080 1255
imp 4073 4074
imp 132 4075
all 4076
all 4077
all 4078
spec 1359 584 1652
spec 4079 371 4080
spec 4062 267 4081
spec 4017 909 4082
spec 3959 1 4083
= 1500 127
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
spec 3086 112 3087
mp 4089 4090 1652
mp 3900 4084 4091
imp 1130 1524
all 4093
all 4094
imp 4095 1341
imp 4096 89
imp 4097 89
imp 247 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 1395 1634
all 4107
all 4108
imp 4109 1415
imp 4110 89
imp 4111 89
imp 247 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
* 112 1131
s 4121
+ 4122 1
= 4123 3917
imp 4124 89
all 4125
imp 4126 89
+ 3922 4121
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 4135 89
imp 3911 4136
imp 4137 89
imp 4138 89
imp 247 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4120 4147
imp 755 1762
all 4149
all 4150
imp 4151 849
imp 4152 89
imp 4153 89
imp 247 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 865 1762
all 4163
all 4164
* 112 1508
s 4166
+ 4167 1
= 4168 874
imp 4169 89
all 4170
imp 4171 89
+ 879 4166
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 4165 4181
imp 4182 89
imp 4183 89
imp 247 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4162 4192
all 4193
spec 902 584 1652
spec 4194 112 4195
spec 4148 5 4196
mp 4106 4197 1652
mp 3896 4092 4198
mp 3777 4199 1652
mp 3837 3859 4200
imp 3956 2934
spec 4202 1 1652
mp 3777 4203 1652
mp 440 4201 4204
mp 3787 3833 4205
intro 4206
imp 4120 1539
spec 4208 5 1652
mp 4106 4209 1652
mp 3781 4207 4210
mp 89 1652 4211
intro 4212
gen 4213
mp 3779 3780 4214
intro 4215
dne 4216
mp 89 1652 4217
intro 4218
gen 4219
mp 3744 3763 4220
intro 4221
dne 4222
intro 4223
dne 4224
intro 4225
mp 1433 1652 4226
imp 4095 1166
imp 4228 89
imp 4229 89
imp 247 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
spec 1651 17 1653
= 70 267
imp 4242 89
all 4243
imp 4244 89
= 1097 17
imp 4246 89
all 4247
imp 4248 89
imp 1255 1101
imp 4249 4250
all 4251
spec 1263 5 1652
spec 4252 1 4253
spec 1261 127 4254
imp 3766 2850
imp 4256 89
imp 4257 89
imp 247 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 1661 267
imp 4267 89
all 4268
imp 4269 89
= 2378 1768
imp 4271 89
all 4272
imp 4273 89
+ 1773 267
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
imp 4282 89
imp 3945 4283
imp 4284 89
imp 4285 89
imp 247 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4120 1259
imp 4294 4295
imp 4270 4296
= 1734 584
imp 4298 89
all 4299
imp 4300 89
= 634 1860
imp 4302 89
all 4303
imp 4304 89
+ 1865 127
= 17 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4305 4311
imp 4312 89
imp 4313 89
imp 4002 4314
imp 4315 89
imp 4316 89
imp 247 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 1672 1762
all 4326
all 4327
imp 4328 1692
imp 4329 89
imp 4330 89
imp 247 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 1255
imp 4325 4340
imp 4301 4341
all 4342
= 1826 112
imp 4344 89
all 4345
imp 4346 89
imp 2460 1854
all 4348
all 4349
= 634 2466
imp 4351 89
all 4352
imp 4353 89
+ 2471 127
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4350 4363
imp 4364 89
imp 4365 89
imp 247 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 4058
imp 4347 4375
all 4376
all 4377
spec 4079 267 4080
spec 4378 112 4379
spec 4343 5 4380
spec 4297 1 4381
mp 4088 4382 1652
mp 4266 4383 1652
mp 4238 4384 1652
mp 1255 4255 4385
spec 438 17 1652
spec 4208 1 1652
mp 4238 4388 1652
mp 1179 4387 4389
intro 4390
mp 440 4386 4391
mp 4245 1652 4392
intro 4393
gen 4394
mp 4240 4241 4395
intro 4396
dne 4397
intro 4398
gen 4399
intro 4400
mp 1434 4227 4401
intro 4402
intro 4403
intro 4404
intro 4405
intro 4406
gen 4407
gen 4408
gen 4409
gen 4410
gen 4411
mp 1446 3742 4412
intro 4413
spec 328 1 1652
= 127 193
imp 4416 89
all 4417
spec 198 112 1652
mp 1190 4419 1652
= 148 17
* 148 193
= 4422 220
* 146 193
= 4424 2105
= 146 112
imp 4425 4426
* 1287 193
= 4428 221
= 1287 5
imp 4429 4430
all 4431
spec 229 148 1652
spec 4432 17 4433
spec 4427 1 4434
= 3805 326
* 146 267
= 4437 1
* 127 112
* 4439 5
* 17 127
* 267 127
* 4442 17
= 4443 1
spec 2886 17 2887
subst 4444 146 4441 4445 1652
* 112 127
* 5 4447
= 1 4443
* 4447 5
* 127 267
* 4451 17
= 4452 1
* 112 2120
* 127 2121
= 4455 1
* 5 112
* 4457 127
* 4441 1
* 17 1097
= 4459 4460
* 148 1
* 112 59
= 4462 4463
all 4464
spec 86 5 1652
spec 4465 112 4466
spec 4461 127 4467
* 148 127
= 4437 1794
= 1097 1704
spec 66 112 1652
spec 4471 5 4472
refl 4469
law 4474
subst 4470 148 4457 4473 4475
= 1 4437
* 127 70
= 3805 4478
* 267 5
* 4480 1
* 267 59
= 4481 4482
all 4483
spec 86 112 1652
spec 4484 5 4485
spec 4479 127 4486
subst 4477 4469 4454 4487 4475
subst 4456 4469 4458 4476 4488
subst 4456 4458 4448 4468 4489
* 112 3806
* 127 2118
= 4492 1097
refl 4491
law 4494
subst 4493 3806 2120 2888 4495
* 4451 1
* 127 1191
= 4497 4498
spec 4484 127 4485
spec 4499 5 4500
subst 4453 4491 4454 4496 4501
subst 4453 4454 4448 4490 4502
= 4443 1178
spec 2886 112 2887
refl 4440
law 4506
subst 4504 4439 4447 4505 4507
subst 4444 4450 4448 4503 4508
subst 4449 4440 4448 4509 4507
subst 4438 4458 4448 4468 4476
subst 4438 4448 4440 4510 4511
subst 4438 4440 4441 4446 4512
subst 4436 127 193 1652 4513
mp 4423 4435 4514
mp 4421 1652 4515
intro 4516
gen 4517
mp 4418 4420 4518
intro 4519
dne 4520
mp 1252 4415 4521
intro 4522
mp 330 1652 4523
intro 4524
gen 4525
mp 1364 1652 4526
intro 4527
dne 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
mp 1370 4414 4534
intro 4535
spec 1651 1 1653
= 1097 112
imp 4538 89
all 4539
imp 4540 89
= 2378 1401
imp 4542 89
all 4543
imp 4544 89
+ 1406 267
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 4553 89
imp 1527 4554
imp 4555 89
imp 4556 89
imp 247 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
* 584 112
s 4566
+ 4567 1
= 4568 1401
imp 4569 89
all 4570
imp 4571 89
+ 1406 4566
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 1527 4581
imp 4582 89
imp 4583 89
imp 247 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
* 591 127
s 4593
+ 4594 1
= 4595 1678
imp 4596 89
all 4597
imp 4598 89
+ 1683 4593
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 4607 89
imp 1675 4608
imp 4609 89
imp 4610 89
imp 247 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
= 3806 1
imp 1703 4620
imp 4619 4621
= 634 1768
imp 4623 89
all 4624
imp 4625 89
+ 1773 127
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
imp 1765 4635
imp 4636 89
imp 4637 89
imp 247 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 1793 104
imp 4646 4647
all 4648
imp 1988 1227
imp 4650 89
imp 4651 89
imp 247 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 1999 104
imp 4660 4661
all 4662
all 4663
spec 1243 584 1652
spec 4664 127 4665
spec 4649 326 4666
spec 4622 17 4667
imp 583 1634
all 4669
all 4670
= 4595 2380
imp 4672 89
all 4673
imp 4674 89
+ 2385 4593
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 4671 4684
imp 4685 89
imp 4686 89
imp 247 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
+ 1508 591
= 169 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 1634
all 4701
all 4702
* 591 112
s 4704
+ 4705 1
+ 795 267
s 4707
* 4708 5
s 4709
= 4706 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 4704
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 89
imp 4703 4724
imp 4725 89
imp 4726 89
imp 247 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 3614 4735
+ 1618 584
= 169 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 1762
all 4742
all 4743
* 762 112
s 4745
+ 4746 1
+ 1131 127
s 4748
* 4749 5
s 4750
= 4747 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 4745
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4744 4765
imp 4766 89
imp 4767 89
imp 247 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4162 4776
all 4777
= 3960 1678
imp 4779 89
all 4780
imp 4781 89
+ 1683 584
= 17 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
imp 4790 89
imp 3766 4791
imp 4792 89
imp 4793 89
imp 247 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 755 1854
all 4803
all 4804
imp 4805 849
imp 4806 89
imp 4807 89
imp 247 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
+ 1746 584
= 169 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 1854
all 4822
all 4823
+ 1508 127
s 4825
* 4826 5
s 4827
= 1289 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 1287
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 89
imp 4824 4842
imp 4843 89
imp 4844 89
imp 247 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4816 4853
all 4854
all 4855
imp 3956 4856
imp 755 1942
all 4858
all 4859
imp 4860 849
imp 4861 89
imp 4862 89
imp 247 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 1283 1942
all 4872
all 4873
imp 4874 1307
imp 4875 89
imp 4876 89
imp 247 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4871 4885
all 4886
all 4887
imp 4162 4888
all 4889
spec 1324 584 1652
spec 4890 267 4891
spec 4857 112 4892
mp 4802 4893 1652
spec 4778 5 4894
spec 4736 1 4895
mp 3758 4896 1652
subst 4695 547 127 1652 4897
mp 4592 4668 4898
mp 4565 4899 1652
= 326 326
= 1097 3806
imp 4902 89
spec 4903 1 1652
refl 326
law 4905
mp 4901 4904 4906
intro 4907
subst 1390 326 17 4900 4908
mp 4541 1652 4909
intro 4910
gen 4911
mp 3760 4537 4912
intro 4913
dne 4914
mp 330 1652 4915
intro 4916
gen 4917
mp 131 1652 4918
intro 4919
dne 4920
intro 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
gen 4927
gen 4928
mp 1360 4536 4929
intro 4930
imp 865 1070
all 4932
all 4933
imp 4934 968
imp 4935 89
imp 4936 89
imp 247 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
+ 762 861
= 169 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 1070
all 4951
all 4952
+ 584 633
s 4954
* 4955 5
s 4956
= 1289 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 1287
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4970 89
imp 4953 4971
imp 4972 89
imp 4973 89
imp 247 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4945 4982
all 4983
imp 1320 4984
all 4985
imp 251 999
all 4987
all 4988
imp 4989 940
imp 4990 89
imp 4991 89
imp 247 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
+ 591 0
= 169 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 999
all 5006
all 5007
s 4439
+ 5009 1
+ 267 0
s 5011
* 5012 5
s 5013
= 5010 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 4439
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 89
imp 5008 5028
imp 5029 89
imp 5030 89
imp 247 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5000 5039
all 5040
ind 1320
+ 762 0
= 169 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 1070
all 5048
all 5049
+ 584 0
s 5051
* 5052 5
s 5053
= 737 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 112
= 17 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
imp 5067 89
imp 5050 5068
imp 5069 89
imp 5070 89
imp 247 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 1 69
= 70 17
imp 251 1070
all 5082
all 5083
imp 5084 940
imp 5085 89
imp 5086 89
imp 247 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 952
spec 954 112 1652
spec 5096 1 5097
mp 5000 5098 1652
subst 2094 1 51 5099 2096
spec 53 5 1652
subst 5081 51 1 5100 5101
refl 59
law 5103
subst 5080 59 5 5102 5104
imp 583 1070
all 5106
all 5107
imp 5108 2394
imp 5109 89
imp 5110 89
imp 247 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
+ 17 0
+ 112 0
= 1 5121
add0 17
law 5123
refl 5120
law 5125
subst 5122 5120 17 5124 5126
subst 5119 17 5120 5127 1652
subst 5079 5 59 5105 5128
intro 5129
gen 5130
mp 5041 5042 5131
= 5 1794
imp 5133 89
imp 1384 5134
imp 5135 89
imp 5136 89
all 5137
= 169 1399
imp 5139 89
all 5140
imp 5141 89
imp 5142 1147
all 5143
all 5144
s 635
* 5146 5
s 5147
= 737 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 112
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
imp 5161 89
imp 5145 5162
imp 5163 89
imp 5164 89
imp 247 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
= 5 2406
imp 5174 89
imp 4238 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5173 5180
imp 865 1524
all 5182
all 5183
imp 5184 968
imp 5185 89
imp 5186 89
imp 247 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 5 2492
imp 5196 89
imp 3614 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5195 5202
all 5203
spec 1040 127 1652
spec 5204 5 5205
spec 5181 1 5206
mp 4945 5207 1652
+ 795 1399
= 169 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 1147
all 5214
all 5215
* 584 127
s 5217
+ 5218 1
+ 591 635
s 5220
* 5221 5
s 5222
= 5219 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 5217
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5216 5237
imp 5238 89
imp 5239 89
imp 247 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
+ 1131 1676
= 169 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 1524
all 5254
all 5255
s 4946
* 5257 5
s 5258
= 737 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 112
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
imp 5272 89
imp 5256 5273
imp 5274 89
imp 5275 89
imp 247 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 326 267
* 3806 584
= 5286 1
* 112 1794
* 127 909
= 5289 1097
subst 3295 5 1794 1652 3378
refl 5288
law 5292
subst 5290 1794 5 5291 5293
* 1 869
= 1 5289
= 5289 1
* 1030 267
* 2120 1
* 5 1097
= 5299 5300
spec 86 1 1652
spec 85 112 5302
spec 5301 267 5303
= 5286 2406
spec 4471 1 4472
refl 5285
law 5307
subst 5305 326 1030 5306 5308
= 1 5286
* 3806 1
* 127 59
= 5311 5312
spec 4484 1 4485
spec 5313 267 5314
subst 5310 5285 5288 5315 5308
subst 5297 5285 5298 5309 5316
subst 5297 5298 5295 5304 5317
subst 5296 5288 5295 5318 5293
subst 5287 5298 5295 5304 5309
subst 5287 5295 5288 5319 5320
subst 5287 5288 148 5294 5321
imp 583 1524
all 5323
all 5324
* 4593 795
s 5326
+ 5327 1
= 5328 2380
imp 5329 89
all 5330
imp 5331 89
+ 2385 5326
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 89
imp 5325 5341
imp 5342 89
imp 5343 89
imp 247 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
s 133
+ 127 168
+ 267 112
s 5355
= 5356 1
+ 17 127
+ 51 5358
+ 267 371
= 1 5360
= 5360 1
+ 51 17
+ 127 5363
+ 51 112
+ 267 5365
= 5366 1
+ 51 133
+ 51 5355
= 5369 304
+ 1 267
= 1119 5371
spec 15 127 1652
spec 5372 17 5373
refl 5368
law 5375
subst 5370 133 5358 5374 5376
+ 267 304
+ 51 1119
= 5378 5379
+ 584 8
+ 5 1500
= 5381 5382
all 5383
spec 34 127 1652
spec 5384 51 5385
spec 5380 17 5386
subst 5367 5368 5359 5377 5387
= 5360 1119
= 371 1
+ 17 51
+ 1 112
= 113 5392
spec 15 17 1652
spec 5393 51 5394
+ 112 51
= 1 5396
= 5396 1
s 5120
s 5121
= 5400 193
refl 5399
law 5402
subst 5401 5120 17 5124 5403
addS 17 0
law 5405
subst 5398 5399 168 5404 5406
refl 5391
law 5408
subst 5397 5391 168 5407 5409
subst 5390 5391 5363 5395 5410
refl 5354
law 5412
subst 5389 168 5363 5411 5413
subst 5362 5364 5359 5388 5414
subst 5361 5354 5359 5415 5413
+ 5358 51
+ 112 267
+ 5418 51
= 5419 1
+ 51 127
+ 17 5421
+ 112 304
+ 51 113
= 5423 5424
+ 127 8
+ 5 128
= 5426 5427
all 5428
spec 34 17 1652
spec 5429 51 5430
spec 5425 127 5431
+ 127 51
+ 17 5433
+ 267 51
+ 112 5435
= 5436 113
spec 5372 51 5373
refl 5434
law 5439
subst 5437 5433 5421 5438 5440
+ 5418 1
+ 112 1119
= 5442 5443
+ 127 5
+ 5445 1
= 5446 5426
all 5447
spec 23 17 1652
spec 5448 127 5449
spec 5444 51 5450
subst 5420 5434 5422 5441 5451
subst 5420 5422 5359 5432 5452
s 5358
= 1 5419
+ 5358 0
s 5456
+ 5418 0
s 5458
= 5459 193
add0 5358
law 5461
refl 5457
law 5463
subst 5460 5456 5358 5462 5464
addS 5358 0
law 5466
subst 5420 5457 5454 5465 5467
refl 5417
law 5469
subst 5455 5417 5454 5468 5470
= 5356 193
refl 5353
law 5473
subst 5472 133 5358 5374 5474
subst 5357 5454 5417 5471 5475
subst 5357 5417 5359 5453 5476
subst 5357 5359 5354 5416 5477
+ 795 591
= 169 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 1147
all 5484
all 5485
+ 591 267
s 5487
* 5488 5
s 5489
= 4568 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 4566
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
imp 5503 89
imp 5486 5504
imp 5505 89
imp 5506 89
imp 247 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
+ 1131 762
= 169 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 1524
all 5521
all 5522
s 1279
* 5524 5
s 5525
= 737 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 112
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
imp 5523 5540
imp 5541 89
imp 5542 89
imp 247 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
s 5516
= 169 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 1524
all 5557
all 5558
* 112 795
s 5560
+ 5561 1
s 5524
* 5563 5
s 5564
= 5562 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5560
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 89
imp 5559 5579
imp 5580 89
imp 5581 89
imp 247 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5551 5590
imp 865 1634
all 5592
all 5593
= 4123 874
imp 5595 89
all 5596
imp 5597 89
+ 879 4121
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 5594 5607
imp 5608 89
imp 5609 89
imp 247 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 1648 5618
all 5619
spec 902 267 1652
spec 5620 133 5621
spec 5591 326 5622
= 4706 5526
imp 5624 89
all 5625
imp 5626 89
+ 5531 4704
= 17 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5627 5633
imp 5634 89
imp 5635 89
imp 5523 5636
imp 5637 89
imp 5638 89
imp 247 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 4238 5647
spec 5648 1 1652
mp 1384 5649 1652
mp 5515 5623 5650
subst 5352 5353 5354 5478 5651
subst 5284 5285 148 5322 5652
intro 5653
mp 5133 1652 1652
intro 5655
intro 5656
mp 5135 1652 5657
intro 5658
dne 5659
mp 5133 5654 5660
intro 5661
mp 1384 1652 1652
intro 5663
intro 5664
mp 5135 1652 5665
intro 5666
dne 5667
mp 1384 5662 5668
intro 5669
mp 5136 5670 1652
mp 5248 1652 5671
intro 5672
gen 5673
mp 5138 5208 5674
intro 5675
dne 5676
intro 5677
gen 5678
intro 5679
gen 5680
mp 4986 5132 5681
intro 5682
gen 5683
gen 5684
gen 5685
mp 1325 4931 5686
intro 5687
= 1191 112
imp 5689 89
all 5690
imp 5691 89
= 5312 17
spec 5690 59 1652
* 267 69
= 5695 1
* 2118 5
= 5697 1
= 5697 64
refl 5311
law 5700
subst 5699 3806 112 1652 5701
subst 5698 326 17 1652 5702
= 1 5697
* 2118 1
* 267 70
= 5705 5706
* 584 5
* 5708 1
* 584 59
= 5709 5710
all 5711
spec 86 127 1652
spec 5712 5 5713
spec 5707 1 5714
subst 5704 5311 5312 5715 5701
subst 5696 5311 17 5703 5716
mp 5693 5694 5717
intro 5718
mp 5692 1652 5719
intro 5720
gen 5721
mp 329 1652 5722
intro 5723
dne 5724
mp 4249 1652 5725
intro 5726
gen 5727
mp 329 1652 5728
intro 5729
dne 5730
intro 5731
intro 5732
gen 5733
gen 5734
gen 5735
mp 1264 5688 5736
intro 5737
imp 1150 1341
imp 5739 89
imp 5740 89
imp 247 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
= 634 1401
imp 5750 89
all 5751
imp 5752 89
+ 1406 127
= 17 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
imp 5761 89
imp 1527 5762
imp 5763 89
imp 5764 89
imp 247 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 1538 104
imp 5773 5774
imp 1703 104
imp 2861 5776
all 5777
imp 2983 1227
imp 5779 89
imp 5780 89
imp 247 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 2994 104
imp 5789 5790
all 5791
all 5792
spec 1243 267 1652
spec 5793 112 5794
spec 5778 1 5795
spec 5775 5 5796
mp 1177 5797 1652
mp 5749 5798 1652
subst 1539 1 5 5799 1652
intro 5800
mp 1179 1652 1652
intro 5802
intro 5803
mp 1181 1652 5804
intro 5805
dne 5806
mp 1179 5801 5807
intro 5808
mp 1177 1652 1652
intro 5810
intro 5811
mp 1181 1652 5812
intro 5813
dne 5814
mp 1177 5809 5815
intro 5816
mp 1182 5817 1652
mp 3781 1652 5818
intro 5819
gen 5820
mp 1184 1652 5821
intro 5822
dne 5823
intro 5824
mp 1198 1652 1652
intro 5826
intro 5827
mp 1200 1652 5828
intro 5829
dne 5830
mp 1198 5825 5831
intro 5832
mp 1185 1652 1652
intro 5834
intro 5835
mp 1200 1652 5836
intro 5837
dne 5838
mp 1185 5833 5839
intro 5840
mp 1201 1652 1652
intro 5842
intro 5843
mp 1203 1652 5844
intro 5845
dne 5846
mp 1201 5841 5847
intro 5848
mp 1126 1652 1652
intro 5850
intro 5851
mp 1203 1652 5852
intro 5853
dne 5854
mp 1126 5849 5855
intro 5856
mp 1204 1652 1652
intro 5858
intro 5859
mp 1206 1652 5860
intro 5861
dne 5862
mp 1204 5857 5863
intro 5864
mp 1124 1652 1652
intro 5866
intro 5867
mp 1206 1652 5868
intro 5869
dne 5870
mp 1124 5865 5871
intro 5872
mp 1207 5873 1652
intro 5874
intro 5875
gen 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 1251 5738 5881
intro 5882
imp 5142 999
all 5884
all 5885
= 634 5148
imp 5887 89
all 5888
imp 5889 89
+ 5153 127
= 17 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5890 5896
imp 5897 89
imp 5898 89
imp 5886 5899
imp 5900 89
imp 5901 89
imp 247 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5886 5162
imp 5911 89
imp 5912 89
imp 247 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 104
imp 5910 5922
all 5923
all 5924
imp 1242 5925
all 5926
imp 251 845
all 5928
all 5929
= 634 234
imp 5931 89
all 5932
imp 5933 89
+ 239 127
= 17 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 5942 89
imp 5930 5943
imp 5944 89
imp 5945 89
imp 247 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5930 940
imp 5955 89
imp 5956 89
imp 247 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 104
imp 5954 5966
all 5967
all 5968
ind 1242
= 17 1
imp 5000 952
spec 954 17 1652
spec 5972 1 5973
mp 5965 5974 1652
subst 2094 1 51 5975 2096
spec 5972 5 5973
mp 5954 5977 1652
subst 5971 51 1 5976 5978
intro 5979
intro 5980
gen 5981
gen 5982
mp 5969 5970 5983
imp 1328 1166
imp 5985 89
imp 5986 89
imp 247 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
= 17 1704
imp 5996 89
imp 5995 5997
imp 5998 89
imp 5999 89
all 6000
imp 3863 1070
all 6002
all 6003
= 737 3871
imp 6005 89
all 6006
imp 6007 89
+ 3876 112
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 89
imp 6004 6017
imp 6018 89
imp 6019 89
imp 247 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 1426 5134
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6028 6033
imp 865 1147
all 6035
all 6036
imp 6037 968
imp 6038 89
imp 6039 89
imp 247 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 1583 5175
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6048 6053
all 6054
spec 1040 112 1652
spec 6055 17 6056
spec 6034 5 6057
mp 5910 6058 1652
= 17 1794
imp 6060 89
imp 1426 6061
imp 6062 89
imp 6063 89
all 6064
= 634 3871
imp 6066 89
all 6067
imp 6068 89
+ 3876 127
= 17 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 6077 89
imp 6004 6078
imp 6079 89
imp 6080 89
imp 247 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 3908 1147
all 6090
all 6091
= 737 3917
imp 6093 89
all 6094
imp 6095 89
+ 3922 112
= 17 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6104 89
imp 6092 6105
imp 6106 89
imp 6107 89
imp 247 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 3777 5175
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6116 6121
spec 5204 112 5205
spec 6122 5 6123
mp 6089 6124 1652
= 112 17
* 17 584
= 6127 1
= 1 112
mp 6060 1652 1652
intro 6130
intro 6131
mp 6062 1652 6132
intro 6133
dne 6134
refl 17
law 6136
subst 6129 17 1794 6135 6137
= 6127 2406
imp 1398 5762
imp 6140 89
imp 6141 89
imp 247 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
= 2378 1678
imp 6151 89
all 6152
imp 6153 89
+ 1683 267
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 89
imp 3766 6163
imp 6164 89
imp 6165 89
imp 247 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 3777 5971
imp 6174 6175
imp 3945 4635
imp 6177 89
imp 6178 89
imp 247 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 3956 104
imp 6187 6188
all 6189
spec 6190 5 1652
spec 6176 1 6191
= 112 268
imp 6193 89
imp 6150 6194
mp 6150 1652 1652
intro 6196
intro 6197
mp 6195 1652 6198
intro 6199
dne 6200
mp 6150 6192 6201
mp 1426 1652 1652
intro 6203
intro 6204
mp 6062 1652 6205
intro 6206
dne 6207
mp 1426 6202 6208
refl 268
law 6210
subst 6139 5 1 6209 6211
subst 6128 1794 17 6138 6212
mp 6193 1652 1652
intro 6214
intro 6215
mp 6195 1652 6216
intro 6217
dne 6218
subst 2926 268 17 6213 6219
mp 6126 1652 6220
intro 6221
gen 6222
mp 6065 6125 6223
intro 6224
dne 6225
mp 37 1652 6226
intro 6227
gen 6228
mp 6001 6059 6229
intro 6230
dne 6231
intro 6232
intro 6233
gen 6234
gen 6235
intro 6236
gen 6237
mp 5927 5984 6238
gen 6239
mp 1244 5883 6240
intro 6241
imp 1177 317
imp 3758 317
all 6244
= 304 267
imp 6246 89
all 6247
imp 6248 89
spec 1045 127 1652
= 0 127
imp 6251 89
= 2 267
imp 6253 89
all 6254
imp 6255 89
imp 1657 317
imp 97 6257
spec 210 0 1652
spec 6258 127 6259
spec 97 127 1652
mp 6256 6260 6261
subst 191 0 127 1652 3480
mp 1506 1652 6263
intro 6264
mp 6252 6262 6265
mp 6249 6250 6266
spec 6245 17 6267
spec 6243 1 6268
mp 1084 6269 1652
mp 317 1652 6270
intro 6271
imp 251 1147
all 6273
all 6274
imp 6275 940
imp 6276 89
imp 6277 89
imp 247 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 952
spec 954 127 1652
spec 6287 1 6288
imp 583 1147
all 6290
all 6291
= 634 2380
imp 6293 89
all 6294
imp 6295 89
+ 2385 127
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 6292 6305
imp 6306 89
imp 6307 89
imp 247 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 1538 1585
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 1598
imp 6322 89
imp 6323 89
imp 1507 6324
imp 6325 89
imp 6326 89
imp 1505 6327
imp 6328 89
imp 6329 1505
imp 1665 1051
imp 1667 1051
imp 3614 3094
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 3102
imp 6338 89
imp 6339 89
imp 6332 6340
imp 6341 89
imp 6342 89
imp 6331 6343
imp 6344 89
imp 6345 6331
all 6346
imp 2994 1086
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 1096 3002
imp 1805 6353
imp 6354 89
imp 6352 6355
imp 6356 89
imp 6357 89
imp 1054 6358
imp 6359 89
imp 6360 89
imp 3112 6361
imp 6362 89
imp 6363 3112
all 6364
all 6365
spec 1117 127 1652
spec 6366 112 6367
spec 6347 17 6368
spec 6330 5 6369
mp 1207 6370 1652
= 8 51
imp 6372 89
all 6373
imp 6374 89
= 1 267
refl 127
law 6377
subst 6376 127 0 1652 6378
spec 97 51 1652
subst 6375 0 127 6379 6380
mp 1123 6371 6381
subst 6316 17 0 6382 1652
mp 5095 6289 6383
subst 2094 1 51 6384 2096
spec 308 0 1652
subst 317 51 1 6385 6386
mp 317 1652 6387
intro 6388
mp 1550 6272 6389
intro 6390
dne 6391
intro 6392
intro 6393
gen 6394
gen 6395
gen 6396
gen 6397
gen 6398
mp 1214 6242 6399
intro 6400
mp 1050 1652 1652
intro 6402
mp 1104 6403 3681
intro 6404
mp 1091 6405 3689
intro 6406
mp 1107 6407 3697
intro 6408
mp 1054 6409 3705
intro 6410
mp 1110 6411 3713
intro 6412
mp 1052 6413 3721
intro 6414
mp 1113 6415 1652
intro 6416
intro 6417
gen 6418
gen 6419
gen 6420
gen 6421
mp 1118 6401 6422
intro 6423
imp 979 317
all 6425
imp 1043 6426
all 6427
imp 951 317
all 6429
ind 1043
imp 5965 952
spec 954 5 1652
spec 6432 1 6433
mp 951 6434 1652
subst 2094 1 51 6435 2096
spec 92 51 1652
subst 317 51 1 6436 6437
intro 6438
gen 6439
mp 6430 6431 6440
= 5 1704
imp 6442 89
imp 5995 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 5921 6448
imp 5138 89
imp 4945 6450
all 6451
spec 1040 17 1652
spec 6452 5 6453
spec 6449 1 6454
mp 979 6455 1652
mp 1031 1652 1652
intro 6457
intro 6458
mp 1033 1652 6459
intro 6460
dne 6461
subst 3295 5 1030 6462 3378
spec 324 1 1652
spec 323 112 6464
imp 5995 317
spec 6466 1 1652
mp 1029 1652 1652
intro 6468
intro 6469
mp 1033 1652 6470
intro 6471
dne 6472
mp 1029 6467 6473
mp 317 6465 6474
mp 432 6475 1652
subst 317 1030 5 6463 6476
mp 313 1652 6477
intro 6478
gen 6479
mp 1036 6456 6480
intro 6481
dne 6482
intro 6483
gen 6484
intro 6485
gen 6486
mp 6428 6441 6487
intro 6488
gen 6489
mp 1046 6424 6490
intro 6491
imp 6001 89
= 112 1794
imp 6494 89
imp 1426 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
* 635 17
s 6501
= 7 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 5
= 112 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
imp 6515 89
all 6516
= 267 259
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 257 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
all 6527
spec 408 5 1652
spec 6528 1 6529
spec 406 112 6530
= 127 2406
imp 6532 89
imp 3777 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
spec 6536 1 1652
= 127 240
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 238 6544
imp 6545 89
= 584 259
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 257 6551
imp 6552 89
= 584 1062
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 1061 6558
imp 6559 89
imp 6553 6560
imp 1130 6561
all 6562
all 6563
= 169 1152
imp 6565 89
all 6566
imp 6567 89
+ 1157 17
= 127 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
imp 6564 6577
imp 6578 89
imp 6579 89
imp 6546 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
spec 1424 17 1652
* 51 17
s 6587
= 232 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 51
= 112 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
* 271 127
s 6602
= 986 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 984
= 267 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
imp 819 6616
imp 983 6617
all 6618
all 6619
imp 6620 6516
imp 6621 89
imp 6622 89
imp 6601 6623
imp 6624 89
spec 6583 5 1652
mp 6601 1652 1652
= 737 1676
imp 6628 89
all 6629
imp 6630 89
= 7 456
imp 6632 89
all 6633
imp 6634 89
* 1 456
+ 6636 5
= 584 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
s 371
* 6645 267
s 6646
= 1057 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 1055
= 584 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
imp 6644 6660
imp 6631 6661
* 271 584
s 6663
= 1134 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 1132
= 591 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
imp 600 6677
imp 3908 6678
all 6679
spec 6680 5 1652
spec 6662 1 6681
= 1661 1399
imp 6683 89
all 6684
imp 6685 89
= 737 762
imp 6687 89
all 6688
imp 6689 89
= 1734 5
imp 6691 89
all 6692
imp 6693 89
= 737 5
imp 6695 89
all 6696
imp 6697 89
imp 6694 6698
imp 6690 6699
= 634 17
imp 6701 89
all 6702
imp 6703 89
= 634 5
imp 6705 89
all 6706
imp 6707 89
imp 108 6708
imp 6704 6709
all 6710
spec 125 6 1652
spec 6711 584 6712
spec 6700 861 6713
mp 983 6714 1652
spec 102 584 1652
mp 6686 6715 6716
mp 5142 6682 6717
mp 819 6718 1652
intro 6719
intro 6720
gen 6721
gen 6722
mp 6620 1652 6723
mp 6515 6724 1652
intro 6725
mp 6622 6627 6726
intro 6727
mp 6625 6626 6728
intro 6729
mp 6585 6586 6730
intro 6731
mp 1426 1652 6732
* 5146 17
s 6734
= 911 6735
imp 6736 89
all 6737
imp 6738 89
* 1 6735
+ 6740 909
= 112 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6739 6746
imp 6747 89
= 634 6735
imp 6749 89
all 6750
imp 6751 89
+ 6740 127
= 112 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
* 3869 112
s 6761
= 2378 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 267
= 127 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
= 7 6762
imp 6776 89
all 6777
imp 6778 89
+ 6767 5
= 127 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 2926
imp 6775 6788
* 3915 127
s 6790
= 169 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 17
= 267 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
= 7 6791
imp 6805 89
all 6806
imp 6807 89
+ 6796 5
= 267 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 104
imp 6804 6817
all 6818
= 169 456
imp 6820 89
all 6821
imp 6822 89
+ 6636 17
= 584 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6644 104
imp 6831 6832
all 6833
all 6834
= 591 534
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 532 6840
imp 6841 89
= 591 689
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 688 6847
imp 6848 89
imp 6849 104
imp 6842 6850
all 6851
all 6852
all 6853
spec 702 17 1652
spec 6854 5 6855
spec 6835 633 6856
spec 6819 112 6857
spec 6789 1794 6858
mp 6760 6859 1652
= 2378 635
imp 6861 89
all 6862
imp 6863 89
= 3960 861
imp 6865 89
all 6866
imp 6867 89
* 861 112
s 6869
= 7 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 5
= 127 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
= 832 6762
imp 6884 89
all 6885
imp 6886 89
+ 6767 830
= 127 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6883 6895
imp 6868 6896
imp 5142 6617
all 6898
spec 6899 127 1652
spec 6897 1 6900
spec 92 633 1652
mp 6864 6901 6902
mp 6515 6903 1652
mp 6748 6860 6904
mp 6494 6733 6905
intro 6906
mp 6497 6539 6907
intro 6908
mp 6538 1652 6909
intro 6910
gen 6911
mp 6517 6531 6912
intro 6913
dne 6914
intro 6915
mp 967 1652 1652
intro 6917
intro 6918
mp 969 1652 6919
intro 6920
dne 6921
mp 967 6916 6922
intro 6923
mp 868 1652 1652
intro 6925
intro 6926
mp 969 1652 6927
intro 6928
dne 6929
mp 868 6924 6930
intro 6931
mp 970 1652 1652
intro 6933
intro 6934
mp 972 1652 6935
intro 6936
dne 6937
mp 970 6932 6938
intro 6939
mp 247 1652 1652
intro 6941
intro 6942
mp 972 1652 6943
intro 6944
dne 6945
mp 247 6940 6946
intro 6947
mp 973 6948 1652
mp 6500 1652 6949
intro 6950
gen 6951
mp 975 1652 6952
intro 6953
dne 6954
mp 6493 1652 6955
intro 6956
gen 6957
mp 978 1652 6958
intro 6959
dne 6960
intro 6961
gen 6962
gen 6963
gen 6964
mp 1041 6492 6965
intro 6966
= 5 51
= 17 51
= 634 6588
imp 6970 89
all 6971
imp 6972 89
+ 6593 127
= 112 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
= 7 6588
imp 6982 89
all 6983
imp 6984 89
+ 6593 5
= 112 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6985 6991
imp 6992 89
= 112 1
imp 6993 6994
imp 6981 6995
* 51 112
s 6997
= 169 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 17
= 127 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
= 7 6998
imp 7012 89
all 7013
imp 7014 89
+ 7003 5
= 127 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
imp 7023 104
imp 7011 7024
all 7025
= 584 534
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 532 7031
imp 7032 89
= 584 689
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 688 7038
imp 7039 89
imp 7040 104
imp 7033 7041
all 7042
all 7043
all 7044
spec 702 5 1652
spec 7045 1 7046
spec 700 0 7047
spec 7026 17 7048
spec 6996 51 7049
mp 939 7050 1652
mp 247 7051 1652
intro 7052
mp 939 1652 1652
intro 7054
intro 7055
mp 941 1652 7056
intro 7057
dne 7058
mp 939 7053 7059
intro 7060
mp 927 1652 1652
intro 7062
intro 7063
mp 941 1652 7064
intro 7065
dne 7066
mp 927 7061 7067
intro 7068
mp 942 1652 1652
intro 7070
intro 7071
mp 944 1652 7072
intro 7073
dne 7074
mp 942 7069 7075
intro 7076
mp 944 1652 6943
intro 7078
dne 7079
mp 247 7077 7080
intro 7081
mp 945 7082 1652
mp 6969 1652 7083
intro 7084
gen 7085
mp 947 1652 7086
intro 7087
dne 7088
mp 6968 1652 7089
intro 7090
gen 7091
mp 950 1652 7092
intro 7093
dne 7094
intro 7095
gen 7096
gen 7097
mp 955 6967 7098
intro 7099
imp 979 89
all 7101
imp 7102 89
imp 906 7103
all 7104
imp 951 89
all 7106
imp 7107 89
ind 906
spec 7106 51 1652
spec 302 1 1652
mp 302 7110 7111
intro 7112
mp 7108 7109 7113
imp 5921 89
all 7115
imp 7116 89
spec 7115 1178 1652
* 112 584
s 7119
+ 7120 1
= 7121 5148
imp 7122 89
all 7123
imp 7124 89
+ 5153 7119
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 5886 7134
imp 7135 89
imp 7136 89
imp 247 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 1029 7145
* 112 591
s 7147
+ 7148 1
= 7149 874
imp 7150 89
all 7151
imp 7152 89
+ 879 7147
= 17 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7153 7159
imp 7160 89
imp 7161 89
imp 4934 7162
imp 7163 89
imp 7164 89
imp 247 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 1278 7173
all 7174
spec 902 17 1652
spec 7175 5 7176
spec 7146 1 7177
mp 860 7178 1652
mp 899 7118 7179
intro 7180
mp 7117 1652 7181
intro 7182
gen 7183
mp 905 1652 7184
intro 7185
dne 7186
intro 7187
gen 7188
mp 7105 7114 7189
gen 7190
mp 908 7100 7191
intro 7192
* 127 584
s 7194
+ 7195 1
= 7196 5148
imp 7197 89
all 7198
imp 7199 89
+ 5153 7194
= 17 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
imp 7208 89
imp 5886 7209
imp 7210 89
imp 7211 89
imp 247 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
* 267 591
s 7221
+ 7222 1
= 7223 3871
imp 7224 89
all 7225
imp 7226 89
+ 3876 7221
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 7235 89
imp 6004 7236
imp 7237 89
imp 7238 89
imp 247 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
= 7 453
imp 7248 89
all 7249
imp 7250 89
* 1 453
+ 7252 5
= 584 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7251 7258
imp 7259 89
imp 7260 266
imp 3863 7261
all 7262
all 7263
imp 7264 89
imp 7235 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 600 266
imp 3908 7273
all 7274
all 7275
imp 7276 89
imp 6104 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
= 795 764
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 761 7290
imp 7291 89
imp 7292 266
imp 755 7293
all 7294
all 7295
imp 7296 89
imp 751 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
all 7305
all 7306
spec 787 5 1652
spec 7307 1 7308
spec 785 371 7309
spec 7285 4441 7310
* 584 762
s 7312
+ 7313 1
= 7314 3917
imp 7315 89
all 7316
imp 7317 89
+ 3922 7312
= 17 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 89
imp 6092 7327
imp 7328 89
imp 7329 89
imp 247 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 3968 1524
all 7339
all 7340
* 591 795
s 7342
+ 7343 1
= 7344 3974
imp 7345 89
all 7346
imp 7347 89
+ 3979 7342
= 17 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 89
imp 7341 7357
imp 7358 89
imp 7359 89
imp 247 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
= 112 240
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 238 7373
imp 7374 89
= 267 1139
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 1138 7380
imp 7381 89
imp 6524 7382
imp 3908 7383
all 7384
all 7385
= 112 7319
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7318 7391
imp 7392 89
imp 7393 89
imp 7386 7394
imp 7395 89
imp 7396 89
imp 7375 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
spec 7366 5 1652
spec 7400 1 1652
= 232 6998
imp 7405 89
all 7406
imp 7407 89
+ 7003 51
= 127 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7408 7414
imp 7415 89
= 304 861
imp 7417 89
all 7418
imp 7419 89
= 304 1399
imp 7421 89
all 7422
imp 7423 89
* 51 127
s 7425
= 7 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 5
= 267 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
imp 7439 6993
imp 7424 7440
spec 7263 0 1652
spec 7441 51 7442
spec 308 267 1652
mp 7420 7443 7444
mp 7416 7445 1652
mp 247 1652 7446
= 5 591
imp 7448 89
* 271 267
s 7450
= 1057 7451
imp 7452 89
all 7453
imp 7454 89
* 1 7451
+ 7456 1055
= 584 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
+ 271 1
= 7465 1676
imp 7466 89
all 7467
imp 7468 89
+ 6645 1
= 7470 1766
imp 7471 89
all 7472
imp 7473 89
* 6645 584
s 7475
= 7 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 5
= 591 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
* 6645 127
s 7490
= 7 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 5
= 267 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
imp 7489 7504
imp 7474 7505
* 1 762
imp 771 7260
imp 3968 7508
all 7509
spec 7510 6 1652
spec 7506 7507 7511
= 7470 6
imp 7513 89
all 7514
imp 7515 89
imp 6698 7516
spec 175 6 1652
spec 7517 591 7518
mp 1130 7519 1652
mp 7469 7512 7520
= 737 795
imp 7522 89
all 7523
imp 7524 89
* 371 584
s 7526
= 7 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 5
= 591 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
= 1134 7476
imp 7541 89
all 7542
imp 7543 89
+ 7481 1132
= 591 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7544 7550
imp 7551 89
imp 7540 7552
imp 7525 7553
* 271 591
s 7555
= 1511 7556
imp 7557 89
all 7558
imp 7559 89
* 1 7556
+ 7561 1509
= 762 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7560 7567
imp 7568 89
imp 771 7569
imp 1672 7570
all 7571
spec 7572 5 1652
spec 7554 1 7573
mp 1130 7574 1652
all 7510
imp 4026 805
all 7577
all 7578
= 737 1766
imp 7580 89
all 7581
imp 7582 89
imp 696 7540
imp 7583 7584
imp 7579 7585
= 169 2553
imp 7587 89
all 7588
imp 7589 89
* 168 795
s 7591
= 7 7592
imp 7593 89
all 7594
imp 7595 89
* 1 7592
+ 7597 5
= 1131 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7596 7603
imp 7604 89
imp 7605 771
imp 7590 7606
all 7607
all 7608
imp 7260 771
imp 3968 7610
imp 7609 7611
all 7612
* 168 1131
s 7614
= 7 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 5
= 1508 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
imp 7628 804
imp 583 7629
all 7630
all 7631
imp 600 804
imp 812 7633
imp 7632 7634
all 7635
all 7636
* 168 1508
s 7638
= 7 7639
imp 7640 89
all 7641
imp 7642 89
* 1 7639
+ 7644 5
= 1618 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
= 1131 593
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 590 7657
imp 7658 89
imp 7652 7659
imp 583 7660
all 7661
all 7662
= 762 715
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 713 7668
imp 7669 89
imp 7670 7605
imp 812 7671
imp 7663 7672
all 7673
all 7674
all 7675
* 168 1618
s 7677
= 7 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 5
= 1746 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 7691 600
imp 583 7692
all 7693
all 7694
imp 819 7628
imp 812 7696
imp 7695 7697
all 7698
all 7699
all 7700
all 7701
= 1838 797
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 794 7707
imp 7708 89
imp 7709 600
imp 583 7710
all 7711
all 7712
= 1618 593
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 590 7718
imp 7719 89
imp 819 7720
imp 812 7721
imp 7713 7722
all 7723
all 7724
all 7725
all 7726
all 7727
spec 828 267 1652
spec 7728 127 7729
spec 7702 112 7730
spec 7676 17 7731
spec 7637 1399 7732
spec 7613 5 7733
spec 7586 1 7734
mp 7576 7735 1652
mp 3863 7736 1652
mp 266 7737 1652
mp 7260 7575 7738
mp 7464 7521 7739
intro 7740
= 25 762
imp 7742 89
all 7743
imp 7744 89
imp 5971 89
imp 7746 6698
imp 121 7747
spec 210 5 1652
spec 7748 591 7749
= 737 6
imp 7751 89
all 7752
imp 7753 89
imp 7754 121
spec 340 5 1652
spec 7755 591 7756
mp 3863 7757 1652
mp 7745 7750 7758
mp 7449 7759 1652
mp 1130 7741 7760
mp 1069 1652 7761
intro 7762
* 17 1131
s 7764
+ 7765 1
s 6
* 7767 127
s 7768
= 7766 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 7764
= 267 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
subst 3295 5 591 1652 3378
* 4030 127
s 7784
= 1134 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 1132
= 267 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
* 1676 112
s 7799
= 7 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 5
= 127 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 4018 7800
imp 7814 89
all 7815
imp 7816 89
+ 7805 591
= 127 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
+ 1676 1
* 1766 127
s 7827
= 7826 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 762
= 267 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
= 7 7828
imp 7842 89
all 7843
imp 7844 89
+ 7833 5
= 267 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 2123
imp 7841 7854
* 1858 267
s 7856
= 169 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 17
= 584 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
= 7 7857
imp 7871 89
all 7872
imp 7873 89
+ 7862 5
= 584 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
imp 7882 104
imp 7870 7883
all 7884
= 169 7527
imp 7886 89
all 7887
imp 7888 89
+ 7532 17
= 591 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
imp 7540 104
imp 7897 7898
all 7899
all 7900
= 762 534
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 532 7906
imp 7907 89
= 762 689
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 688 7913
imp 7914 89
imp 7915 104
imp 7908 7916
all 7917
all 7918
all 7919
spec 702 112 1652
spec 7920 17 7921
spec 7901 591 7922
spec 7885 584 7923
spec 7855 1 7924
* 1676 267
s 7926
= 4018 7927
imp 7928 89
all 7929
imp 7930 89
* 1 7927
+ 7932 591
= 584 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7931 7938
imp 7939 89
= 7826 1676
imp 7941 89
all 7942
imp 7943 89
+ 1766 1
= 7945 1766
imp 7946 89
all 7947
imp 7948 89
* 1766 584
s 7950
= 7 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 5
= 591 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 7853
imp 7949 7965
spec 7510 591 1652
spec 7966 584 7967
spec 92 1399 1652
mp 7944 7968 7969
mp 7940 7970 1652
mp 7825 7925 7971
= 169 497
imp 7973 89
all 7974
imp 7975 89
* 1 497
+ 7977 17
= 267 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
subst 7985 5 591 1652 1652
mp 7813 7972 7986
subst 7798 584 1 7987 1652
subst 7782 591 5 7783 7988
mp 1069 1652 7989
intro 7990
mp 7449 7763 7991
intro 7992
dne 7993
intro 7994
intro 7995
gen 7996
gen 7997
mp 6004 1652 7998
mp 7235 7999 1652
intro 8000
mp 7238 7447 8001
intro 8002
mp 7241 7404 8003
intro 8004
mp 7402 7403 8005
intro 8006
intro 8007
mp 7264 1652 1652
intro 8009
intro 8010
mp 7266 1652 8011
intro 8012
dne 8013
mp 7264 8008 8014
intro 8015
mp 7235 1652 1652
intro 8017
intro 8018
mp 7266 1652 8019
intro 8020
dne 8021
mp 7235 8016 8022
intro 8023
mp 7267 8024 1652
mp 7368 1652 8025
intro 8026
gen 8027
mp 7269 1652 8028
intro 8029
dne 8030
mp 7338 1652 8031
intro 8032
gen 8033
mp 7272 7311 8034
intro 8035
dne 8036
intro 8037
mp 751 1652 1652
intro 8039
intro 8040
mp 850 1652 8041
intro 8042
dne 8043
mp 751 8038 8044
intro 8045
mp 848 1652 1652
intro 8047
intro 8048
mp 850 1652 8049
intro 8050
dne 8051
mp 848 8046 8052
intro 8053
mp 851 1652 1652
intro 8055
intro 8056
mp 853 1652 8057
intro 8058
dne 8059
mp 851 8054 8060
intro 8061
mp 853 1652 6943
intro 8063
dne 8064
mp 247 8062 8065
intro 8066
mp 854 8067 1652
mp 7247 1652 8068
intro 8069
gen 8070
mp 856 1652 8071
intro 8072
dne 8073
mp 7220 1652 8074
intro 8075
gen 8076
mp 859 1652 8077
intro 8078
dne 8079
intro 8080
gen 8081
gen 8082
gen 8083
mp 903 7193 8084
intro 8085
* 371 591
s 8087
= 7 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 5
= 762 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
imp 8101 89
all 8102
imp 804 89
all 8104
imp 8105 89
= 1131 259
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 257 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
all 8116
spec 408 584 1652
spec 8117 267 8118
spec 8106 5 8119
= 169 8088
imp 8121 89
all 8122
imp 8123 89
+ 8093 17
= 762 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
* 633 762
s 8133
= 7 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 5
= 795 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
* 633 584
s 8148
= 169 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 17
= 591 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
= 7 8149
imp 8163 89
all 8164
imp 8165 89
+ 8154 5
= 591 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8174 104
imp 8162 8175
* 635 591
s 8177
= 169 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 17
= 762 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
= 7 8178
imp 8192 89
all 8193
imp 8194 89
+ 8183 5
= 762 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8195 8201
imp 8202 89
imp 8203 104
imp 8191 8204
all 8205
* 371 762
s 8207
= 169 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 17
= 795 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
= 7 8208
imp 8222 89
all 8223
imp 8224 89
+ 8213 5
= 795 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 104
imp 8221 8234
all 8235
all 8236
= 1131 534
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 532 8242
imp 8243 89
= 1131 689
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 688 8249
imp 8250 89
imp 8251 104
imp 8244 8252
all 8253
all 8254
all 8255
spec 702 267 1652
spec 8256 127 8257
spec 8237 17 8258
spec 8206 1 8259
spec 8176 5 8260
= 737 127
imp 8262 89
all 8263
imp 8264 89
= 634 267
imp 8266 89
all 8267
imp 8268 89
imp 8147 8174
imp 8269 8270
imp 755 7606
all 8272
spec 8273 17 1652
spec 8271 1 8274
mp 8265 8275 1652
mp 8101 8276 1652
mp 6644 8261 8277
mp 6831 8278 1652
subst 8147 1 5 8279 1652
mp 8132 1652 8280
intro 8281
gen 8282
mp 8103 8120 8283
intro 8284
dne 8285
intro 8286
intro 8287
intro 8288
gen 8289
gen 8290
gen 8291
gen 8292
gen 8293
gen 8294
gen 8295
mp 829 8086 8296
intro 8297
imp 436 356
imp 317 8299
all 8300
+ 267 17
+ 8302 1
= 8303 5
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
imp 8310 89
imp 317 8311
imp 8312 89
imp 8313 89
all 8314
+ 584 112
+ 8316 1
= 8317 5
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 359 8322
imp 8323 89
imp 8324 89
imp 317 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
spec 369 113 1652
spec 8330 5 8331
imp 804 266
imp 983 8333
all 8334
all 8335
imp 8336 89
imp 1226 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 771 722
imp 755 8346
all 8347
all 8348
imp 8349 89
all 8350
imp 2925 356
imp 317 8352
all 8353
= 1500 5
imp 8355 89
all 8356
imp 8357 89
imp 804 722
imp 983 8359
all 8360
all 8361
imp 8362 89
all 8363
imp 8364 89
imp 8358 8365
imp 8354 8366
imp 317 8367
imp 7605 722
imp 583 8369
all 8370
all 8371
imp 8372 89
all 8373
imp 8374 89
imp 3080 8375
imp 359 8376
imp 317 8377
all 8378
= 1508 593
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 590 8384
imp 8385 89
imp 8386 722
imp 583 8387
all 8388
all 8389
imp 8390 89
all 8391
imp 8392 89
imp 6694 8393
imp 359 8394
imp 317 8395
all 8396
all 8397
spec 735 127 1652
spec 8398 112 8399
spec 8379 17 8400
spec 8368 1 8401
mp 317 8402 1652
mp 8301 8403 1652
= 1119 8302
imp 8405 89
all 8406
imp 8407 89
= 1500 8316
imp 8409 89
all 8410
imp 8411 89
imp 8321 8358
imp 8412 8413
imp 108 3080
imp 3030 8415
all 8416
spec 125 127 1652
spec 8417 5445 8418
spec 8414 1 8419
= 5445 5445
spec 8406 5 1652
refl 5445
law 8423
mp 8421 8422 8424
intro 8425
mp 8408 8420 8426
mp 8307 8427 1652
mp 2921 8404 8428
= 2378 1152
imp 8430 89
all 8431
imp 8432 89
+ 1157 267
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 7605 266
imp 1130 8442
all 8443
all 8444
imp 8445 89
imp 8441 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
* 635 112
s 8455
= 634 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 127
= 5 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
= 127 7253
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 7251 8474
imp 8475 89
= 112 7253
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 7251 8481
imp 8482 89
imp 8476 8483
imp 983 8484
all 8485
all 8486
imp 8487 89
imp 8469 8488
imp 8489 89
imp 8490 89
all 8491
imp 2925 488
imp 317 8493
all 8494
= 8 584
imp 8496 89
all 8497
imp 8498 89
imp 8499 569
imp 317 8500
all 8501
* 861 127
s 8503
= 169 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 17
= 5 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
= 267 593
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 590 8522
imp 8523 89
imp 8524 607
imp 1130 8525
all 8526
all 8527
imp 8528 89
imp 8517 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 352 8534
imp 8502 8535
imp 565 8536
imp 352 440
imp 317 8538
all 8539
= 5 6824
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 6823 8545
imp 8546 89
= 584 764
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 761 8552
imp 8553 89
= 112 764
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 761 8559
imp 8560 89
imp 8554 8561
imp 583 8562
all 8563
all 8564
imp 8565 89
imp 8547 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 436 8571
imp 8540 8572
imp 432 8573
all 8574
spec 623 1 1652
spec 622 5 8576
spec 8575 112 8577
spec 8537 17 8578
mp 313 8579 1652
mp 8495 8580 1652
= 8317 17
imp 8582 89
all 8583
imp 8584 89
= 113 8316
imp 8586 89
all 8587
imp 8588 89
+ 591 127
= 128 8590
imp 8591 89
all 8592
imp 8593 89
+ 8590 1
= 8595 5
imp 8596 89
all 8597
imp 8598 89
imp 8599 707
imp 8594 8600
imp 108 2921
imp 3251 8602
all 8603
spec 125 17 1652
spec 8604 8302 8605
spec 8601 5 8606
+ 17 267
= 8608 8302
spec 8587 267 1652
spec 5393 267 5394
mp 8609 8610 8611
intro 8612
mp 8589 8607 8613
mp 8585 8614 1652
mp 117 8581 8615
= 3960 1401
imp 8617 89
all 8618
imp 8619 89
+ 1406 584
= 17 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
imp 7628 266
imp 1395 8629
all 8630
all 8631
imp 8632 89
imp 8628 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
spec 8639 1 1652
imp 804 8483
imp 983 8643
all 8644
all 8645
imp 8646 89
imp 8469 8647
imp 8648 89
spec 8449 17 1652
mp 8469 1652 1652
= 267 7533
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 7531 8656
imp 8657 89
= 127 7533
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 7531 8663
imp 8664 89
imp 8658 8665
imp 6690 8666
= 267 764
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 761 8672
imp 8673 89
imp 8554 8674
imp 1395 8675
all 8676
spec 8677 5 1652
spec 8667 1 8678
mp 983 8679 1652
* 371 795
s 8681
= 7 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 5
= 1131 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 8658
imp 6690 8696
imp 7628 8554
imp 1395 8698
all 8699
spec 8700 5 1652
spec 8697 1 8701
mp 983 8702 1652
mp 804 8703 1652
mp 8476 8680 8704
intro 8705
intro 8706
gen 8707
gen 8708
mp 8646 8651 8709
intro 8710
mp 8649 8650 8711
intro 8712
mp 8451 8642 8713
intro 8714
intro 8715
mp 8487 1652 1652
intro 8717
intro 8718
mp 8489 1652 8719
intro 8720
dne 8721
mp 8487 8716 8722
intro 8723
intro 8651
intro 8725
mp 8489 1652 8726
intro 8727
dne 8728
mp 8469 8724 8729
intro 8730
mp 8490 8731 1652
mp 8641 1652 8732
intro 8733
gen 8734
mp 8492 8616 8735
intro 8736
dne 8737
mp 8454 1652 8738
intro 8739
gen 8740
mp 8351 8429 8741
intro 8742
dne 8743
intro 8744
mp 8307 1652 1652
intro 8746
intro 8747
mp 8309 1652 8748
intro 8749
dne 8750
mp 8307 8745 8751
intro 8752
mp 8301 1652 1652
intro 8754
intro 8755
mp 8309 1652 8756
intro 8757
dne 8758
mp 8301 8753 8759
intro 8760
mp 8310 1652 1652
intro 8762
intro 8763
mp 8312 1652 8764
intro 8765
dne 8766
mp 8310 8761 8767
intro 8768
mp 317 1652 1652
intro 8770
intro 8771
mp 8312 1652 8772
intro 8773
dne 8774
mp 317 8769 8775
intro 8776
mp 8313 8777 1652
mp 8345 1652 8778
intro 8779
gen 8780
mp 8315 8332 8781
intro 8782
dne 8783
gen 8784
gen 8785
gen 8786
gen 8787
mp 788 8298 8788
intro 8789
= 169 127
imp 8791 89
all 8792
imp 8793 89
imp 771 8483
imp 8794 8795
all 8796
all 8797
imp 8798 89
all 8799
imp 8800 89
imp 352 8801
all 8802
= 25 17
imp 8804 89
all 8805
imp 8806 89
spec 8802 5 1652
spec 92 5 1652
mp 8807 8808 8809
intro 8810
= 169 633
imp 8812 89
all 8813
imp 8814 89
imp 8815 8795
all 8816
all 8817
imp 8818 89
all 8819
imp 8820 89
imp 495 8821
imp 8802 8822
all 8823
= 2 17
imp 8825 89
all 8826
imp 8827 89
imp 251 723
all 8829
all 8830
imp 8831 89
all 8832
imp 8833 89
imp 8828 8834
ind 8802
= 0 259
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 257 8841
imp 8842 89
imp 7260 8843
imp 251 8844
all 8845
all 8846
spec 8832 0 1652
= 169 17
imp 8849 89
all 8850
imp 8851 89
spec 181 5 1652
= 737 0
imp 8854 89
all 8855
imp 8856 89
imp 97 6698
imp 8857 8858
spec 6711 0 6712
spec 8859 5 8860
mp 251 8861 1652
spec 97 5 1652
mp 8828 8862 8863
mp 8852 8853 8864
intro 8865
dne 8866
intro 8867
intro 8868
gen 8869
gen 8870
mp 8847 8848 8871
intro 8872
intro 8873
mp 8835 8836 8874
mp 352 1652 1652
= 169 635
imp 8877 89
all 8878
imp 8879 89
imp 804 607
imp 8880 8881
all 8882
all 8883
imp 8884 89
all 8885
imp 8886 89
imp 7540 89
all 8888
imp 771 89
all 8890
imp 8891 89
= 795 259
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 257 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
all 8902
spec 408 267 1652
spec 8903 127 8904
spec 8892 5 8905
imp 7605 8561
imp 865 8907
all 8908
all 8909
imp 8910 89
all 8911
imp 8912 89
* 633 267
s 8914
= 169 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 17
= 5 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
imp 8674 8561
imp 755 8929
all 8930
all 8931
imp 8932 89
imp 8928 8933
imp 8934 89
imp 8935 89
all 8936
imp 2925 2934
imp 317 8938
all 8939
* 635 584
s 8941
= 169 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 17
= 5 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
= 584 797
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 794 8960
imp 8961 89
= 112 797
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 794 8967
imp 8968 89
imp 8962 8969
imp 983 8970
all 8971
all 8972
imp 8973 89
imp 8955 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 2925 8979
imp 8940 8980
imp 6249 8981
= 304 584
imp 8983 89
all 8984
imp 8985 89
imp 352 2965
imp 317 8987
all 8988
= 5 8125
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8124 8994
imp 8995 89
= 591 7598
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 7596 9001
imp 9002 89
= 112 7598
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 7596 9008
imp 9009 89
imp 9003 9010
imp 583 9011
all 9012
all 9013
imp 9014 89
imp 8996 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 8499 9020
imp 8989 9021
imp 8986 9022
all 9023
= 762 593
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 590 9029
imp 9030 89
imp 9031 607
imp 583 9032
all 9033
all 9034
imp 9035 89
imp 579 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 352 9041
imp 572 9042
imp 565 9043
all 9044
all 9045
spec 623 5 1652
spec 9046 112 9047
spec 9024 17 9048
spec 8982 1 9049
mp 432 9050 1652
= 8 591
imp 9052 89
all 9053
imp 9054 89
imp 9055 2934
imp 317 9056
spec 9057 1 1652
mp 317 9058 1652
= 128 584
imp 9060 89
all 9061
imp 9062 89
= 25 267
imp 9064 89
all 9065
imp 9066 89
imp 2921 108
imp 9067 9068
spec 125 1 1652
spec 124 112 9070
spec 9069 267 9071
mp 436 9072 1652
mp 9063 9073 1652
mp 8499 9059 9074
intro 9075
intro 9076
gen 9077
mp 443 9051 9078
= 1661 127
imp 9080 89
all 9081
imp 9082 89
imp 6694 108
imp 7745 9084
spec 124 584 9070
spec 9085 112 9086
* 633 591
s 9088
= 7 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 5
= 762 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
= 8 762
imp 9103 89
all 9104
imp 9105 89
imp 9102 9106
= 8 795
imp 9108 89
all 9109
imp 9110 89
imp 804 9111
all 9112
= 8 1131
imp 9114 89
all 9115
imp 9116 89
imp 8113 9117
all 9118
all 9119
spec 628 584 1652
spec 9120 267 9121
spec 9113 17 9122
spec 9107 1 9123
mp 7540 9124 1652
mp 9055 9087 9125
mp 9083 9126 1652
mp 436 9079 9127
imp 7628 8969
imp 5142 9129
all 9130
all 9131
imp 9132 89
all 9133
imp 9134 89
spec 9133 1 1652
= 5 267
imp 9137 89
= 737 591
imp 9139 89
all 9140
imp 9141 89
= 584 8226
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 8225 9147
imp 9148 89
= 127 8226
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 8225 9154
imp 9155 89
imp 9149 9156
imp 9142 9157
= 267 7598
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 7596 9163
imp 9164 89
imp 9003 9165
imp 1130 9166
all 9167
spec 9168 5 1652
spec 9158 1 9169
mp 755 9170 1652
* 371 1131
s 9172
= 7 9173
imp 9174 89
all 9175
imp 9176 89
* 1 9173
+ 9178 5
= 1508 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9177 9184
imp 9185 89
imp 9186 9149
imp 9142 9187
imp 7652 9003
imp 1130 9189
all 9190
spec 9191 5 1652
spec 9188 1 9192
mp 755 9193 1652
mp 7605 9194 1652
mp 8674 9171 9195
intro 9196
= 25 584
imp 9198 89
all 9199
imp 9200 89
spec 7748 267 7749
spec 7755 267 7756
mp 865 9203 1652
mp 9201 9202 9204
mp 9138 9205 1652
mp 755 9197 9206
mp 8561 1652 9207
intro 9208
* 6 762
s 9210
= 169 9211
imp 9212 89
all 9213
imp 9214 89
* 1 9211
+ 9216 17
= 127 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9215 9222
imp 9223 89
subst 3295 5 267 1652 3378
* 861 795
s 9226
= 7 9227
imp 9228 89
all 9229
imp 9230 89
* 1 9227
+ 9232 5
= 1131 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9231 9238
imp 9239 89
* 1399 762
s 9241
= 7 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 5
= 127 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
= 634 9227
imp 9256 89
all 9257
imp 9258 89
+ 9232 127
= 1131 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
* 1399 1131
s 9268
= 2378 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 267
= 1508 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 7 9269
imp 9283 89
all 9284
imp 9285 89
+ 9274 5
= 1508 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9294 2926
imp 9282 9295
* 1676 1508
s 9297
= 169 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 17
= 1618 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
= 7 9298
imp 9312 89
all 9313
imp 9314 89
+ 9303 5
= 1618 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
imp 9323 104
imp 9311 9324
all 9325
* 371 1618
s 9327
= 169 9328
imp 9329 89
all 9330
imp 9331 89
* 1 9328
+ 9333 17
= 1746 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
= 7 9328
imp 9342 89
all 9343
imp 9344 89
+ 9333 5
= 1746 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 104
imp 9341 9354
all 9355
all 9356
= 1838 534
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 532 9362
imp 9363 89
= 1838 689
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 688 9369
imp 9370 89
imp 9371 104
imp 9364 9372
all 9373
all 9374
all 9375
spec 702 795 1652
spec 9376 762 9377
spec 9357 267 9378
spec 9326 112 9379
spec 9296 1 9380
mp 9267 9381 1652
mp 9240 9382 1652
subst 9255 112 1 9383 1652
intro 9384
* 6 1131
s 9386
= 169 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 17
= 1508 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
= 1 584
refl 267
law 9402
subst 9401 267 5 9225 9403
subst 9400 5 267 9404 1652
mp 9240 9385 9405
subst 9224 267 5 9225 9406
mp 8561 1652 9407
intro 9408
mp 9138 9209 9409
intro 9410
dne 9411
intro 9412
intro 9413
gen 9414
gen 9415
mp 8910 9136 9416
intro 9417
intro 9418
mp 8932 1652 1652
intro 9420
intro 9421
mp 8934 1652 9422
intro 9423
dne 9424
mp 8932 9419 9425
intro 9426
mp 8928 1652 1652
intro 9428
intro 9429
mp 8934 1652 9430
intro 9431
dne 9432
mp 8928 9427 9433
intro 9434
mp 8935 9435 1652
mp 9135 1652 9436
intro 9437
gen 9438
mp 8937 9128 9439
intro 9440
dne 9441
mp 8913 1652 9442
intro 9443
gen 9444
mp 8889 8906 9445
intro 9446
dne 9447
mp 8887 1652 9448
intro 9449
gen 9450
mp 8800 8876 9451
intro 9452
dne 9453
intro 9454
= 25 168
imp 9456 89
all 9457
imp 9458 89
imp 186 108
imp 9459 9460
spec 124 193 9070
spec 9461 17 9462
spec 102 1 1652
mp 102 9463 9464
mp 495 9465 1652
mp 352 9455 9466
intro 9467
intro 9468
gen 9469
mp 8824 8875 9470
mp 8803 8811 9471
intro 9472
intro 9473
intro 9474
gen 9475
gen 9476
gen 9477
gen 9478
mp 736 8790 9479
intro 9480
+ 542 5
= 9482 267
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 688 9487
imp 9488 89
+ 542 17
= 9490 267
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 532 9495
imp 9496 89
= 737 8915
imp 9498 89
all 9499
imp 9500 89
* 8915 1
+ 9502 112
= 9503 584
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9501 9508
imp 9509 89
= 7 8915
imp 9511 89
all 9512
imp 9513 89
+ 9502 5
= 9515 584
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
imp 9522 5971
imp 9510 9523
* 8942 1
+ 9525 17
= 9526 591
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 8946 9531
imp 9532 89
= 7 8942
imp 9534 89
all 9535
imp 9536 89
+ 9525 5
= 9538 591
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9537 9543
imp 9544 89
imp 9545 104
imp 9533 9546
all 9547
= 659 762
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 658 9553
imp 9554 89
= 377 762
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 375 9560
imp 9561 89
imp 9562 104
imp 9555 9563
all 9564
all 9565
spec 678 127 1652
spec 9566 252 9567
spec 9548 5 9568
spec 9524 1 9569
+ 8920 5
= 584 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9514 9576
imp 9577 89
imp 9578 9522
* 586 1
+ 9580 5
= 9581 591
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 590 9586
imp 9587 89
imp 600 9588
all 9589
= 762 259
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 257 9595
imp 9596 89
= 391 762
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 257 9602
imp 9603 89
imp 9597 9604
all 9605
all 9606
spec 683 127 1652
spec 9607 112 9608
spec 9590 17 9609
spec 9579 5 9610
mp 541 9611 1652
mp 9497 9570 9612
spec 9579 1 9610
mp 696 9614 1652
mp 9489 9613 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
gen 9622
mp 703 9481 9623
intro 9624
mp 257 1652 1652
intro 9626
intro 9627
mp 265 1652 9628
intro 9629
dne 9630
mp 257 1652 9631
mp 263 1652 1652
intro 9633
intro 9634
mp 265 1652 9635
intro 9636
dne 9637
spec 9492 1 1652
* 500 5
+ 9640 17
= 9641 1
subst 6376 127 259 1652 6378
= 9641 42
= 542 533
spec 66 253 1652
spec 9645 1 9646
refl 391
law 9648
subst 9644 390 258 9647 9649
subst 9642 259 127 9643 9650
mp 392 9639 9651
intro 9652
mp 9494 1652 9653
intro 9654
gen 9655
mp 262 9638 9656
intro 9657
dne 9658
mp 395 9632 9659
intro 9660
intro 9661
gen 9662
gen 9663
gen 9664
gen 9665
mp 684 9625 9666
intro 9667
imp 645 89
all 9669
+ 640 17
= 641 9671
+ 1 127
= 9673 5392
= 127 112
imp 9674 9675
= 5371 13
= 267 5
imp 9677 9678
all 9679
spec 46 112 1652
spec 9680 17 9681
spec 9676 640 9682
+ 6501 127
= 9684 1
= 584 1
* 635 1
+ 9687 112
+ 6501 112
= 9688 9689
imp 352 5971
imp 121 9691
spec 214 5 1652
spec 9692 1 9693
= 737 635
imp 9695 89
all 9696
imp 9697 89
= 634 861
imp 9699 89
all 9700
imp 9701 89
+ 1003 112
= 9703 584
+ 9687 127
= 9705 584
imp 9706 204
imp 9704 9707
imp 9702 9708
= 2378 1399
imp 9710 89
all 9711
imp 9712 89
+ 1151 127
= 9714 591
* 861 1
+ 9716 267
= 9717 591
imp 9718 204
imp 9715 9719
imp 9713 9720
all 9721
= 3960 1676
imp 9723 89
all 9724
imp 9725 89
+ 1400 267
= 9727 762
* 1399 1
+ 9729 17
= 9730 762
imp 9731 204
imp 9728 9732
imp 9726 9733
all 9734
all 9735
= 634 1766
imp 9737 89
all 9738
imp 9739 89
+ 1677 112
= 9741 795
* 1676 1
+ 9743 17
= 9744 795
imp 9745 204
imp 9742 9746
imp 9740 9747
all 9748
all 9749
all 9750
= 641 1131
= 644 1131
imp 9753 204
imp 9752 9754
imp 639 9755
all 9756
all 9757
all 9758
all 9759
spec 653 267 1652
spec 9760 127 9761
spec 9751 17 9762
spec 9736 112 9763
spec 9722 1 9764
spec 9709 5 9765
mp 9698 9766 1652
mp 645 9767 1652
mp 642 9768 1652
mp 108 9694 9769
= 2378 861
imp 9771 89
all 9772
imp 9773 89
= 9684 584
= 9688 584
imp 9776 352
imp 9775 9777
imp 9774 9778
= 3960 1399
imp 9780 89
all 9781
imp 9782 89
+ 1151 267
= 9784 591
+ 9716 127
= 9786 591
imp 9787 204
imp 9785 9788
imp 9783 9789
all 9790
= 4018 1676
imp 9792 89
all 9793
imp 9794 89
+ 1400 584
= 9796 762
imp 9797 9732
imp 9795 9798
all 9799
all 9800
spec 9751 112 9762
spec 9801 17 9802
spec 9791 5 9803
spec 9779 1 9804
mp 639 9805 1652
mp 642 9806 1652
mp 645 9807 1652
mp 204 9770 9808
subst 3295 5 1 9809 3378
subst 2094 1 5 9810 2096
refl 9671
law 9812
subst 9690 5 1 9811 9813
= 1 9703
refl 644
law 9816
subst 9815 644 267 1652 9817
subst 9686 644 9671 9814 9818
subst 9685 267 9671 9819 1652
mp 9672 9683 9820
mp 6126 1652 9821
intro 9822
gen 9823
mp 9670 1652 9824
intro 9825
dne 9826
mp 37 1652 9827
intro 9828
gen 9829
mp 662 1652 9830
intro 9831
dne 9832
intro 9833
mp 670 1652 1652
intro 9835
intro 9836
mp 672 1652 9837
intro 9838
dne 9839
mp 670 9834 9840
intro 9841
mp 375 1652 1652
intro 9843
intro 9844
mp 672 1652 9845
intro 9846
dne 9847
mp 375 9842 9848
intro 9849
mp 673 9850 1652
intro 9851
mp 663 1652 1652
intro 9853
intro 9854
mp 665 1652 9855
intro 9856
dne 9857
mp 663 9852 9858
intro 9859
mp 658 1652 1652
intro 9861
intro 9862
mp 665 1652 9863
intro 9864
dne 9865
mp 658 9860 9866
intro 9867
mp 666 9868 1652
intro 9869
intro 9870
gen 9871
gen 9872
gen 9873
gen 9874
mp 679 9668 9875
intro 9876
s 9684
+ 9878 1
= 9879 9684
imp 9880 89
all 9881
imp 9882 89
spec 181 641 1652
+ 9703 1
= 9885 9684
imp 9886 89
all 9887
imp 9888 89
= 9879 9703
imp 9890 89
all 9891
imp 9892 89
+ 6869 267
s 9894
+ 9895 1
* 861 17
+ 9897 127
= 9896 9898
imp 9899 89
all 9900
imp 9901 89
+ 9898 1
= 9903 5
imp 9904 89
all 9905
imp 9906 89
= 9896 5
imp 9908 89
all 9909
imp 9910 89
imp 9907 9911
imp 9902 9912
* 1399 127
+ 9914 584
s 9915
+ 9916 1
= 9917 17
imp 9918 89
all 9919
imp 9920 89
= 9917 5
imp 9922 89
all 9923
imp 9924 89
imp 108 9925
imp 9921 9926
all 9927
s 641
spec 125 9929 1652
spec 9928 644 9930
spec 9913 641 9931
+ 6501 635
+ 9933 1
= 9934 9703
imp 9935 89
all 9936
imp 9937 89
= 9879 9933
imp 9939 89
all 9940
imp 9941 89
+ 6869 861
= 9896 9943
imp 9944 89
all 9945
imp 9946 89
+ 9943 1
= 9948 5
imp 9949 89
all 9950
imp 9951 89
imp 9952 9911
imp 9947 9953
+ 640 633
spec 9928 9955 9930
spec 9954 644 9956
+ 6501 633
+ 9958 1
= 9959 9933
imp 9960 89
all 9961
imp 9962 89
= 9879 9958
imp 9964 89
all 9965
imp 9966 89
+ 6869 635
= 9896 9968
imp 9969 89
all 9970
imp 9971 89
+ 9968 1
= 9973 5
imp 9974 89
all 9975
imp 9976 89
imp 9977 9911
imp 9972 9978
+ 640 371
spec 9928 9980 9930
spec 9979 9955 9981
= 9929 9980
= 9878 1
imp 9984 9911
spec 110 9929 1652
spec 9985 9980 9986
= 1 9958
addS 640 112
law 9989
refl 9980
law 9991
subst 9988 9980 9929 9990 9992
mp 9983 9987 9993
mp 9967 9982 9994
+ 6501 1
= 9996 6501
imp 9997 89
all 9998
imp 9999 89
+ 6869 1
= 10001 6869
imp 10002 89
all 10003
imp 10004 89
= 2378 5
imp 10006 89
all 10007
imp 10008 89
+ 6869 5
= 9973 10010
imp 10011 89
all 10012
imp 10013 89
imp 10009 10014
imp 10005 10015
+ 9914 1
= 10017 9914
imp 10018 89
all 10019
imp 10020 89
+ 9914 17
+ 10022 1
+ 9914 5
= 10023 10024
imp 10025 89
all 10026
imp 10027 89
imp 108 10028
imp 10021 10029
all 10030
+ 7926 1
= 10032 112
imp 10033 89
all 10034
imp 10035 89
+ 7926 17
+ 10037 1
= 10038 135
imp 10039 89
all 10040
imp 10041 89
imp 108 10042
imp 10036 10043
all 10044
all 10045
spec 144 640 1652
spec 10046 640 10047
spec 10031 371 10048
spec 10016 633 10049
spec 92 640 1652
mp 10000 10050 10051
mp 639 10052 1652
mp 9963 9995 10053
mp 9942 9957 10054
+ 1003 1
= 10056 9703
imp 10057 89
all 10058
imp 10059 89
= 9934 1003
imp 10061 89
all 10062
imp 10063 89
= 9948 9897
imp 10065 89
all 10066
imp 10067 89
+ 9897 1
= 10069 5
imp 10070 89
all 10071
imp 10072 89
imp 10073 9952
imp 10068 10074
+ 9914 1399
+ 10076 1
= 10077 17
imp 10078 89
all 10079
imp 10080 89
= 10077 5
imp 10082 89
all 10083
imp 10084 89
imp 108 10085
imp 10081 10086
all 10087
spec 125 9955 1652
spec 10088 643 10089
spec 10075 644 10090
* 635 168
+ 10092 1
= 10093 1003
imp 10094 89
all 10095
imp 10096 89
= 9934 10092
imp 10098 89
all 10099
imp 10100 89
* 861 371
= 9948 10102
imp 10103 89
all 10104
imp 10105 89
+ 10102 1
= 10107 5
imp 10108 89
all 10109
imp 10110 89
imp 10111 9952
imp 10106 10112
* 633 6
spec 10088 10114 10089
spec 10113 643 10115
= 9955 10114
= 9933 1
imp 10118 9952
spec 110 9955 1652
spec 10119 10114 10120
= 1 10092
mulS 633 5
law 10123
refl 10114
law 10125
subst 10122 10114 9955 10124 10126
mp 10117 10121 10127
mp 10101 10116 10128
= 10107 1151
imp 10130 89
all 10131
imp 10132 89
imp 6698 10133
imp 6868 10134
= 4018 1399
imp 10136 89
all 10137
imp 10138 89
* 1399 17
+ 10140 1
= 10141 1400
imp 10142 89
all 10143
imp 10144 89
imp 108 10145
imp 10139 10146
all 10147
= 7826 112
imp 10149 89
all 10150
imp 10151 89
* 1676 17
+ 10153 1
= 10154 148
imp 10155 89
all 10156
imp 10157 89
imp 108 10158
imp 10152 10159
all 10160
all 10161
spec 157 633 1652
spec 10162 633 10163
spec 10148 6 10164
spec 10135 1 10165
mp 6864 10166 6902
mp 186 10167 1652
mp 10097 10129 10168
mp 10064 10091 10169
= 644 644
spec 10058 17 1652
mp 10171 10172 9817
intro 10173
mp 10060 10170 10174
mp 9938 10055 10175
mp 9893 9932 10176
= 644 641
= 9703 1
imp 10179 9907
spec 110 644 1652
spec 10180 641 10181
= 1 9684
refl 641
law 10184
subst 10183 641 267 1652 10185
subst 10179 267 641 10186 1652
mp 10178 10182 10187
mp 9889 10177 10188
mp 9883 9884 10189
intro 10190
imp 204 89
spec 631 1 1652
spec 630 5 10193
mp 10192 10194 1652
mp 186 10191 10195
intro 10196
dne 10197
intro 10198
intro 10199
intro 10200
gen 10201
gen 10202
gen 10203
gen 10204
gen 10205
gen 10206
mp 654 9877 10207
intro 10208
imp 2094 89
spec 210 1 1652
spec 209 5 10211
imp 360 352
spec 206 5 1652
spec 10213 1 10214
mp 200 10215 1652
mp 204 10212 10216
imp 5971 121
spec 110 5 1652
spec 10218 1 10219
subst 2094 1 5 1652 2096
mp 104 10220 10221
mp 108 1652 10222
intro 10223
mp 10210 10217 10224
intro 10225
gen 10226
gen 10227
mp 632 10209 10228
intro 10229
+ 5 258
= 10231 127
spec 9065 258 1652
* 5 500
+ 17 10234
= 10235 1
= 25 42
spec 15 5 1652
spec 10237 258 10238
subst 10236 259 127 9643 10239
mp 10232 10233 10240
intro 10241
mp 9067 1652 10242
intro 10243
gen 10244
mp 262 9638 10245
intro 10246
dne 10247
intro 10248
gen 10249
gen 10250
gen 10251
gen 10252
mp 629 10230 10253
intro 10254
= 7 127
imp 10256 89
all 10257
imp 10258 89
* 6 267
s 10260
* 10261 1
* 8915 17
s 10263
= 10262 10264
imp 10265 89
all 10266
imp 10267 89
imp 10259 10268
all 10269
imp 10270 89
all 10271
imp 204 440
imp 317 10273
all 10274
* 6 584
s 10276
* 10277 1
* 7527 17
s 10279
= 10278 10280
imp 10281 89
all 10282
imp 10283 89
imp 495 10284
all 10285
imp 10286 89
all 10287
imp 10288 89
imp 10275 10289
imp 432 10290
spec 514 17 1652
spec 10291 5 10292
mp 565 10293 1652
mp 572 10294 1652
+ 8920 112
= 5 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 9501 10301
imp 10302 89
imp 771 8561
imp 755 10304
all 10305
all 10306
imp 10307 89
imp 10303 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
s 9640
* 499 267
+ 10315 17
* 10314 10316
+ 267 10317
= 10318 534
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 532 10323
imp 10324 89
* 8942 112
s 10326
* 8941 591
+ 10328 127
* 10327 10329
+ 591 10330
= 10331 593
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 590 10336
imp 10337 89
imp 600 10338
imp 583 10339
all 10340
all 10341
imp 10342 89
imp 10325 10343
imp 10344 89
s 390
* 252 127
+ 10347 5
* 10346 10348
+ 127 10349
spec 10311 10350 1652
= 25 499
imp 10352 89
all 10353
imp 10354 89
imp 121 7754
spec 175 5 1652
spec 10356 252 10357
= 128 499
imp 10359 89
all 10360
imp 10361 89
imp 2921 121
imp 3224 10363
imp 108 707
imp 1432 10365
all 10366
spec 125 5 1652
spec 10367 112 10368
spec 10364 252 10369
mp 2917 10370 1652
+ 7425 1
= 10372 499
imp 10373 89
all 10374
imp 10375 89
= 128 7425
imp 10377 89
all 10378
imp 10379 89
* 51 267
= 1119 10381
imp 10382 89
all 10383
imp 10384 89
+ 10381 1
= 10386 5
imp 10387 89
all 10388
imp 10389 89
imp 10390 2921
imp 10385 10391
imp 108 8358
imp 3012 10393
all 10394
spec 125 112 1652
spec 10395 6997 10396
spec 10392 252 10397
= 112 6997
imp 2926 2921
spec 110 112 1652
spec 10400 6997 10401
= 1 7425
spec 56 112 1652
refl 6997
law 10405
subst 10403 6997 112 10404 10406
mp 10399 10402 10407
mp 10380 10398 10408
= 128 127
imp 10410 89
all 10411
imp 10412 89
= 304 371
imp 10414 89
all 10415
imp 10416 89
= 304 633
imp 10418 89
all 10419
imp 10420 89
= 10386 640
imp 10422 89
all 10423
imp 10424 89
imp 2921 10425
imp 10421 10426
= 304 635
imp 10428 89
all 10429
imp 10430 89
+ 6587 1
= 10432 1003
imp 10433 89
all 10434
imp 10435 89
imp 108 10436
imp 10431 10437
all 10438
= 10432 148
imp 10440 89
all 10441
imp 10442 89
imp 108 10443
imp 565 10444
all 10445
all 10446
spec 157 51 1652
spec 10447 168 10448
spec 10439 112 10449
spec 10427 112 10450
spec 308 17 1652
mp 10417 10451 10452
spec 92 112 1652
mp 10413 10453 10454
mp 10376 10409 10455
mp 10362 10371 10456
mp 10355 10358 10457
mp 532 1652 10458
* 1 10348
+ 10460 127
* 10461 253
+ 10462 5
= 10350 10463
spec 10320 10461 1652
s 542
* 10466 10316
+ 267 10467
* 1 10316
+ 10469 267
* 10470 500
+ 10471 17
= 10468 10472
s 9502
* 8914 584
+ 10475 5
* 10474 10476
+ 584 10477
* 1 10476
+ 10479 584
* 10480 8915
+ 10481 5
= 10478 10482
all 10483
s 9525
* 8941 17
+ 10486 5
* 10485 10487
+ 17 10488
* 1 10487
+ 10490 17
* 10491 8942
+ 10492 5
= 10489 10493
all 10494
all 10495
spec 527 252 1652
spec 10496 127 10497
spec 10484 5 10498
spec 10473 1 10499
mp 10464 10465 10500
intro 10501
mp 10322 10459 10502
intro 10503
mp 10325 1652 10504
= 9580 10330
imp 10506 89
all 10507
imp 10508 89
* 8088 1
= 10510 5
imp 10511 89
all 10512
imp 10513 89
+ 762 5
= 10515 8125
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 8124 10520
imp 10521 89
imp 10514 10522
imp 8132 10523
+ 10475 112
* 10264 10525
= 169 8134
imp 10527 89
all 10528
imp 10529 89
+ 8139 17
= 795 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
* 8134 1
= 10539 5
imp 10540 89
all 10541
imp 10542 89
+ 795 5
= 10544 10531
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10530 10549
imp 10550 89
imp 10543 10551
imp 10538 10552
all 10553
= 169 8682
imp 10555 89
all 10556
imp 10557 89
+ 8687 17
= 1131 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
* 8682 1
= 10567 5
imp 10568 89
all 10569
imp 10570 89
+ 1131 5
= 10572 10559
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10558 10577
imp 10578 89
imp 10571 10579
imp 10566 10580
all 10581
all 10582
= 1508 534
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 532 10588
imp 10589 89
+ 1508 5
= 10591 534
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 532 10596
imp 10597 89
imp 546 10598
imp 10590 10599
all 10600
all 10601
all 10602
spec 560 584 1652
spec 10603 267 10604
spec 10583 5 10605
spec 10554 1 10606
spec 10524 10526 10607
mp 600 10608 1652
= 9580 10327
imp 10610 89
all 10611
imp 10612 89
* 861 591
s 10614
* 10615 127
s 10616
= 10510 10617
imp 10618 89
all 10619
imp 10620 89
* 10617 5
= 10510 10622
imp 10623 89
all 10624
imp 10625 89
imp 10621 10626
= 10539 17
imp 10628 89
all 10629
imp 10630 89
= 10539 69
imp 10632 89
all 10633
imp 10634 89
imp 10631 10635
all 10636
spec 337 10261 1652
spec 10637 10264 10638
spec 10627 10525 10639
= 7 584
imp 10641 89
all 10642
imp 10643 89
* 6 591
s 10645
* 10646 1
= 10647 10617
imp 10648 89
all 10649
imp 10650 89
imp 10644 10651
spec 10652 5 1652
mp 583 10653 1652
mp 10613 10640 10654
mp 10509 10609 10655
intro 10656
intro 10657
gen 10658
gen 10659
mp 10342 10505 10660
intro 10661
mp 10345 10351 10662
intro 10663
mp 10313 1652 10664
intro 10665
gen 10666
mp 10272 10295 10667
intro 10668
dne 10669
intro 10670
intro 10671
intro 10672
gen 10673
gen 10674
gen 10675
gen 10676
mp 624 10255 10677
intro 10678
mp 532 1652 1652
intro 10680
intro 10681
mp 540 1652 10682
intro 10683
dne 10684
mp 532 1652 10685
mp 538 1652 1652
intro 10687
intro 10688
mp 540 1652 10689
intro 10690
dne 10691
+ 584 17
= 10693 10296
imp 10694 89
all 10695
imp 10696 89
= 9502 17
imp 10698 89
all 10699
+ 591 112
+ 8947 127
= 10701 10702
imp 10703 89
all 10704
imp 10705 89
* 8 8915
+ 10707 112
= 10693 10708
spec 10704 8 1652
* 18 8942
+ 10711 127
= 5392 10712
* 5 8915
+ 10714 112
= 1 591
refl 584
law 10717
subst 10716 584 10715 1652 10718
* 17 8942
+ 10720 127
+ 10721 1
= 10722 10712
* 8942 5
= 1 10724
refl 9502
law 10726
subst 10725 9502 17 1652 10727
subst 6129 17 9502 10728 6137
+ 10721 10724
= 10730 1
* 1 4451
* 5 4451
+ 268 112
+ 10733 10734
+ 5 10735
+ 1794 10736
+ 10732 10737
+ 1 10738
= 1 10712
= 10712 1
+ 10733 268
+ 5 10742
+ 1794 10743
+ 10732 10744
+ 1 10745
+ 10746 112
* 267 584
* 5 10748
* 17 10748
+ 10750 6127
+ 17 10751
+ 909 10752
+ 10749 10753
+ 5 10754
+ 10755 127
= 10756 1
+ 10745 112
+ 1 10758
+ 10754 127
+ 5 10760
= 10761 8
= 10760 1
+ 10744 112
+ 10732 10764
+ 10753 127
+ 10749 10766
+ 10749 1
= 10767 10768
= 10766 1
+ 10743 112
+ 1794 10771
+ 10752 127
+ 909 10773
+ 909 1
= 10774 10775
= 10773 1
+ 10742 112
+ 5 10778
+ 10751 127
+ 17 10780
= 10781 25
+ 10751 1
+ 6127 1
+ 10750 10784
= 10783 10785
* 584 591
* 112 10787
+ 10788 5
+ 10789 1
+ 10788 8
= 10790 10791
all 10792
spec 23 10733 1652
spec 10793 268 10794
spec 10786 112 10795
refl 10779
law 10797
subst 10782 10778 10735 10796 10798
+ 10752 1
+ 17 10783
= 10800 10801
+ 112 8
= 159 10803
all 10804
spec 23 5 1652
spec 10805 10742 10806
spec 10802 112 10807
subst 10777 10779 10736 10799 10808
refl 10772
law 10810
subst 10776 10771 10736 10809 10811
+ 10753 1
+ 909 10800
= 10813 10814
+ 3782 5
+ 10816 1
+ 3782 8
= 10817 10818
all 10819
spec 23 1794 1652
spec 10820 10743 10821
spec 10815 112 10822
subst 10770 10772 10737 10812 10823
refl 10765
law 10825
subst 10769 10764 10737 10824 10826
+ 10754 1
+ 10749 10813
= 10828 10829
* 17 10787
+ 10831 5
+ 10832 1
+ 10831 8
= 10833 10834
all 10835
spec 23 10732 1652
spec 10836 10744 10837
spec 10830 112 10838
subst 10763 10765 10738 10827 10839
refl 10759
law 10841
subst 10762 10758 10738 10840 10842
+ 10755 1
+ 5 10828
= 10844 10845
spec 23 1 1652
spec 22 10745 10847
spec 10846 112 10848
subst 10757 10759 10739 10843 10849
= 10712 9673
= 10711 1
+ 4451 267
+ 51 10853
* 13 10854
+ 5 17
+ 10748 584
+ 51 10857
* 10856 10858
= 10859 1
+ 10732 1794
+ 1 10861
+ 10862 10743
+ 10749 909
+ 5 10864
+ 10865 10752
= 10866 1
+ 10861 10743
+ 1 10868
+ 10864 10752
+ 5 10870
= 10871 8
+ 10864 1
+ 10749 10775
= 10873 10874
spec 10836 1794 10837
spec 10875 10743 10876
refl 10869
law 10878
subst 10872 10868 10745 10877 10879
+ 10865 1
+ 5 10873
= 10881 10882
spec 22 10861 10847
spec 10883 10743 10884
subst 10867 10869 10746 10880 10885
* 1 10854
* 5 10854
+ 10887 10888
* 5 10858
* 17 10858
+ 10890 10891
= 10892 1
+ 10862 10888
+ 10865 10891
= 10895 10881
= 10891 1
* 5 51
* 5 10853
+ 10898 10899
* 17 51
* 17 10857
+ 10901 10902
= 10903 1
+ 5 10899
+ 17 10902
= 10906 25
+ 10748 1
* 17 10908
+ 10750 70
= 10909 10910
* 112 8
+ 148 326
= 10912 10913
all 10914
spec 74 5 1652
spec 10915 4451 10916
spec 10911 267 10917
refl 10905
law 10919
subst 10907 10899 10742 10918 10920
+ 1 10902
= 10903 10922
refl 10900
law 10924
subst 10923 10898 5 5101 10925
subst 10904 10905 10743 10921 10926
* 17 304
+ 10901 70
= 10928 10929
spec 10915 51 10916
spec 10930 10853 10931
subst 10897 10900 10743 10927 10932
refl 10894
law 10934
subst 10896 10888 10743 10933 10935
+ 1 10891
= 10892 10937
= 10890 1
* 1 10853
+ 52 10940
* 5 10857
+ 10898 10942
= 10943 1
+ 1 10940
+ 5 10942
= 10946 8
* 5 10908
+ 10749 59
= 10948 10949
spec 74 1 1652
spec 73 4451 10951
spec 10950 267 10952
refl 10945
law 10954
subst 10947 10940 10861 10953 10955
+ 1 10942
= 10943 10957
spec 53 1 1652
refl 10941
law 10960
subst 10958 52 1 10959 10961
subst 10944 10945 10862 10956 10962
* 5 304
+ 10898 59
= 10964 10965
spec 73 51 10951
spec 10966 10853 10967
subst 10939 10941 10862 10963 10968
refl 10889
law 10970
subst 10938 10887 10862 10969 10971
subst 10893 10894 10863 10936 10972
* 10856 1
+ 59 70
= 10974 10975
spec 80 1 1652
spec 79 5 10977
spec 10976 10854 10978
subst 10860 10889 10863 10973 10979
subst 10860 10863 10746 10886 10980
* 13 8915
* 10856 8942
= 10983 10974
= 8942 1
+ 10853 51
+ 10857 51
= 10987 1
+ 51 267
+ 4451 10989
+ 10748 304
+ 51 10908
= 10991 10992
+ 10787 8
+ 10787 1
+ 5 10995
= 10994 10996
all 10997
spec 34 4451 1652
spec 10998 51 10999
spec 10993 267 11000
+ 4451 5435
+ 584 51
+ 10748 11003
= 11004 10908
+ 1 584
= 1500 11006
spec 15 267 1652
spec 11007 51 11008
refl 11002
law 11010
subst 11005 5435 10989 11009 11011
+ 10857 1
+ 10748 1500
= 11013 11014
+ 10787 5
+ 11016 1
= 11017 10994
all 11018
spec 23 4451 1652
spec 11019 267 11020
spec 11015 51 11021
subst 10988 11002 10990 11012 11022
subst 10988 10990 10854 11001 11023
s 10853
= 1 10987
+ 10853 0
s 11027
+ 10857 0
s 11029
= 11030 193
add0 10853
law 11032
refl 11028
law 11034
subst 11031 11027 10853 11033 11035
addS 10853 0
law 11037
subst 10988 11028 11025 11036 11038
refl 10986
law 11040
subst 11026 10986 11025 11039 11041
= 8942 193
= 8941 1
* 5421 267
* 10989 584
= 11046 1
+ 267 4451
spec 11007 4451 11008
+ 10381 4451
* 51 584
+ 11051 10748
+ 1 10748
= 11052 11053
spec 56 267 1652
refl 11050
law 11056
subst 11054 10381 267 11055 11057
* 10989 1
+ 55 1191
= 11059 11060
+ 51 5
* 11062 1
+ 55 59
= 11063 11064
all 11065
spec 80 51 1652
spec 11066 127 11067
spec 11061 267 11068
subst 11047 11050 11048 11058 11069
subst 11047 11048 10853 11049 11070
= 8941 2406
= 635 1
= 1 5435
= 5435 1
+ 127 0
s 11076
= 5012 193
add0 127
law 11079
refl 11077
law 11081
subst 11078 11076 127 11080 11082
addS 127 0
law 11084
subst 11075 11077 633 11083 11085
refl 5433
law 11087
subst 11074 5433 633 11086 11088
subst 11073 5433 5421 5438 11089
refl 8914
law 11091
subst 11072 633 5421 11090 11092
subst 11044 11045 10853 11071 11093
refl 8915
law 11095
subst 11043 8914 10853 11094 11096
subst 10985 11025 10986 11042 11097
subst 10985 10986 10854 11024 11098
refl 10982
law 11100
subst 10984 8915 10854 11099 11101
= 10711 8947
spec 10237 1 10238
refl 10707
law 11105
subst 11103 8 13 11104 11106
subst 10852 10982 10855 11102 11107
subst 10852 10855 10746 10981 11108
refl 10708
law 11110
subst 10851 10707 10746 11109 11111
subst 10741 10747 10739 10850 11112
subst 10740 10708 10739 11113 11111
+ 10736 10862
+ 6127 127
+ 10750 11116
+ 17 11117
+ 11118 10865
= 11119 1
+ 1794 10735
+ 10732 11121
+ 1 11122
+ 5 11123
+ 909 11117
+ 10749 11125
+ 5 11126
+ 17 11127
= 11128 1
+ 5 11122
+ 1 11130
+ 17 11126
+ 5 11132
= 11133 8
= 11132 1
+ 5 11121
+ 10732 11136
+ 17 11125
+ 10749 11138
= 11139 10768
+ 17 10775
+ 909 25
= 11141 11142
+ 5 113
= 10803 11144
all 11145
spec 34 5 1652
spec 11146 1794 11147
spec 11143 10735 11148
refl 11137
law 11150
subst 11140 11136 10737 11149 11151
+ 17 10768
+ 10749 25
= 11153 11154
spec 11146 10732 11147
spec 11155 11121 11156
subst 11135 11137 10738 11152 11157
refl 11131
law 11159
subst 11134 11130 10738 11158 11160
spec 11146 1 11147
spec 32 11122 11162
subst 11129 11131 10739 11161 11163
+ 10735 10862
+ 5 11165
+ 11117 10865
+ 17 11167
= 11168 25
= 11167 1
+ 1794 10734
+ 10732 11171
+ 1 11172
+ 10733 11173
+ 909 11116
+ 10749 11175
+ 5 11176
+ 10750 11177
= 11178 1
+ 10733 11172
+ 1 11180
+ 10750 11176
+ 5 11182
= 11183 8
= 11182 1
+ 10733 11171
+ 10732 11186
+ 10750 11175
+ 10749 11188
= 11189 10768
+ 10750 10775
+ 10750 1
+ 909 11192
= 11191 11193
+ 10788 1
+ 5 11195
= 10791 11196
all 11197
spec 34 10733 1652
spec 11198 1794 11199
spec 11194 10734 11200
refl 11187
law 11202
subst 11190 11186 11121 11201 11203
+ 10750 10768
+ 10749 11192
= 11205 11206
spec 11198 10732 11199
spec 11207 11171 11208
subst 11185 11187 11122 11204 11209
refl 11181
law 11211
subst 11184 11180 11122 11210 11212
+ 10750 8
+ 5 11192
= 11214 11215
spec 11198 1 11199
spec 11216 11172 11217
subst 11179 11181 11123 11213 11218
+ 10734 10862
+ 10733 11220
+ 11116 10865
+ 10750 11222
= 11223 11192
= 11222 1
+ 1794 112
+ 10732 11226
+ 1 11227
+ 268 11228
+ 909 127
+ 10749 11230
+ 5 11231
+ 6127 11232
= 11233 1
+ 268 11227
+ 1 11235
+ 6127 11231
+ 5 11237
= 11238 8
= 11237 1
+ 268 11226
+ 10732 11241
+ 6127 11230
+ 10749 11243
= 11244 10768
+ 6127 10775
+ 909 10784
= 11246 11247
+ 7147 8
+ 7147 1
+ 5 11250
= 11249 11251
all 11252
spec 34 268 1652
spec 11253 1794 11254
spec 11248 112 11255
refl 11242
law 11257
subst 11245 11241 11171 11256 11258
+ 6127 10768
+ 10749 10784
= 11260 11261
spec 11253 10732 11254
spec 11262 11226 11263
subst 11240 11242 11172 11259 11264
refl 11236
law 11266
subst 11239 11235 11172 11265 11267
+ 6127 8
+ 5 10784
= 11269 11270
spec 11253 1 11254
spec 11271 11227 11272
subst 11234 11236 11173 11268 11273
+ 112 10862
+ 268 11275
+ 127 10865
+ 6127 11277
= 11278 10784
= 11277 1
+ 112 10861
+ 1 11281
+ 127 10864
+ 5 11283
= 11284 8
= 11283 1
+ 112 1794
+ 10732 11287
+ 127 909
+ 10749 11289
= 11290 10768
= 128 9673
spec 15 112 1652
spec 11292 1794 11293
refl 11288
law 11295
subst 11291 11287 11226 11294 11296
+ 127 10768
+ 10749 128
= 11298 11299
+ 267 8
+ 5 1119
= 11301 11302
all 11303
spec 34 112 1652
spec 11304 10732 11305
spec 11300 1794 11306
subst 11286 11288 11227 11297 11307
refl 11282
law 11309
subst 11285 11281 11227 11308 11310
spec 11304 1 11305
spec 5428 10861 11312
subst 11280 11282 11228 11311 11313
refl 11276
law 11315
subst 11279 11275 11228 11314 11316
+ 11116 1
+ 6127 128
= 11318 11319
+ 7147 5
+ 11321 1
= 11322 11249
all 11323
spec 23 268 1652
spec 11324 112 11325
spec 11320 10862 11326
subst 11225 11276 11229 11317 11327
subst 11225 11229 11173 11274 11328
refl 11221
law 11330
subst 11224 11220 11173 11329 11331
+ 11117 1
+ 10750 11318
= 11333 11334
spec 10793 10734 10794
spec 11335 10862 11336
subst 11170 11221 11174 11332 11337
subst 11170 11174 11123 11219 11338
refl 11166
law 11340
subst 11169 11165 11123 11339 11341
+ 11118 1
+ 17 11333
= 11343 11344
spec 10805 10735 10806
spec 11345 10862 11346
subst 11120 11166 11124 11342 11347
subst 11120 11124 10739 11164 11348
+ 10736 9502
+ 11118 10724
= 11351 11343
= 10724 1
* 10854 1
* 10858 5
= 11355 1
* 10853 1
+ 55 11357
* 10857 5
+ 233 11359
= 11360 1
+ 1 11357
+ 5 11359
= 11363 8
= 11359 1
+ 4497 1191
* 10748 5
+ 11367 5708
= 11368 1
+ 10732 1191
+ 10749 5708
= 11371 10768
= 1551 2406
spec 66 267 1652
spec 11373 1 11374
refl 11370
law 11376
subst 11372 1191 1794 11375 11377
+ 1 5708
= 11368 11379
= 11367 1
* 127 1794
* 267 909
= 11383 1
* 1704 267
* 268 1
* 5 1191
= 11386 11387
spec 85 127 5302
spec 11388 267 11389
* 1097 267
* 4480 584
= 11392 2406
spec 2886 1 2887
refl 11391
law 11395
subst 11393 1097 1704 11394 11396
= 1 11392
spec 5712 1 5713
spec 4483 267 11399
subst 11398 11391 11382 11400 11396
subst 11384 11391 11385 11397 11401
subst 11384 11385 10732 11390 11402
* 267 5708
= 11404 1191
refl 4498
law 11406
subst 11405 1191 1794 11375 11407
* 10748 1
* 267 1551
= 11409 11410
spec 5712 267 5713
spec 11411 1 11412
subst 11381 4498 11382 11408 11413
subst 11381 11382 10732 11403 11414
refl 11366
law 11416
subst 11380 4497 10732 11415 11417
subst 11369 11370 10861 11378 11418
* 10857 1
+ 11409 1551
= 11420 11421
* 11016 1
* 10787 1
+ 11424 59
= 11423 11425
all 11426
spec 80 4451 1652
spec 11427 267 11428
spec 11422 1 11429
subst 11365 11366 10861 11419 11430
refl 11362
law 11432
subst 11364 11357 10861 11431 11433
+ 1 11359
= 11360 11435
spec 56 1 1652
refl 11358
law 11438
subst 11436 55 1 11437 11439
subst 11361 11362 10862 11434 11440
* 10858 1
+ 55 11420
= 11442 11443
spec 11066 10853 11067
spec 11444 1 11445
subst 11356 11358 10862 11441 11446
= 10724 64
subst 11448 8915 10854 11099 10727
subst 11353 11354 10862 11447 11449
refl 11350
law 11451
subst 11352 9502 10862 11450 11452
+ 1 10724
= 10730 11454
= 10721 1
= 10721 9673
= 10720 1
= 10720 70
refl 10714
law 11460
subst 11459 8915 10854 11099 11461
subst 11458 10888 10743 10933 11462
refl 10715
law 11464
subst 11457 10714 10743 11463 11465
subst 11456 10771 10736 10809 11466
+ 10715 9502
refl 11468
law 11469
subst 11455 10715 10736 11467 11470
subst 10731 11350 11115 11453 11471
subst 10731 11115 10739 11349 11472
subst 10731 10739 10708 11114 11473
subst 10723 9502 17 10729 11474
subst 10713 10715 584 10719 11475
mp 10709 10710 11476
intro 11477
mp 10706 1652 11478
intro 11479
gen 11480
mp 10700 1652 11481
intro 11482
dne 11483
mp 10697 1652 11484
intro 11485
gen 11486
mp 537 10692 11487
intro 11488
dne 11489
mp 551 10686 11490
intro 11491
intro 11492
intro 11493
gen 11494
gen 11495
gen 11496
gen 11497
gen 11498
mp 561 10679 11499
intro 11500
+ 4439 17
* 738 11502
+ 112 11503
= 11504 1
* 1 4457
* 1 2132
* 112 112
* 17 11508
* 1 11509
+ 17 2132
+ 5 11511
+ 11510 11512
+ 11507 11513
+ 11506 11514
+ 64 11515
* 5 11502
+ 11517 112
* 11518 633
+ 11519 17
= 1 11520
= 11520 1
+ 11510 11511
+ 11507 11523
+ 11506 11524
+ 64 11525
+ 11526 5
* 5 4441
* 127 127
* 112 11529
* 5 11530
+ 112 4447
+ 11531 11532
+ 4448 11533
+ 11528 11534
+ 2124 11535
+ 11536 17
= 11537 1
+ 11525 5
+ 64 11539
+ 11535 17
+ 2124 11541
+ 2124 1
= 11542 11543
= 11541 1
+ 11524 5
+ 11506 11546
+ 11534 17
+ 11528 11548
+ 11528 1
= 11549 11550
= 11548 1
+ 11523 5
+ 11507 11553
+ 11533 17
+ 4448 11555
+ 4448 1
= 11556 11557
= 11555 1
+ 11511 5
+ 11510 11560
+ 11532 17
+ 11531 11562
+ 11531 1
= 11563 11564
= 11562 1
+ 5 2132
+ 17 11567
+ 112 25
+ 17 113
= 11569 11570
spec 5429 5 5430
spec 11571 2132 11572
+ 2132 5
+ 17 11574
+ 4447 17
+ 112 11576
= 11577 113
+ 4447 1
+ 1 4447
= 11579 11580
spec 15 2132 1652
spec 11581 5 11582
refl 11575
law 11584
subst 11578 11574 11567 11583 11585
+ 11532 1
+ 112 11579
= 11587 11588
spec 5448 2132 5449
spec 11589 5 11590
subst 11566 11575 11568 11586 11591
subst 11566 11568 11512 11573 11592
refl 11561
law 11594
subst 11565 11560 11512 11593 11595
+ 11533 1
+ 11531 11587
= 11597 11598
* 267 267
* 127 11600
* 17 11601
+ 11602 5
+ 11603 1
+ 11602 8
= 11604 11605
all 11606
spec 23 11510 1652
spec 11607 11511 11608
spec 11599 5 11609
subst 11559 11561 11513 11596 11610
refl 11554
law 11612
subst 11558 11553 11513 11611 11613
+ 11534 1
+ 4448 11597
= 11615 11616
* 17 4451
+ 11618 5
+ 11619 1
+ 11618 8
= 11620 11621
all 11622
spec 23 11507 1652
spec 11623 11523 11624
spec 11617 5 11625
subst 11552 11554 11514 11614 11626
refl 11547
law 11628
subst 11551 11546 11514 11627 11629
+ 11535 1
+ 11528 11615
= 11631 11632
* 17 869
+ 11634 5
+ 11635 1
+ 11634 8
= 11636 11637
all 11638
spec 23 11506 1652
spec 11639 11524 11640
spec 11633 5 11641
subst 11545 11547 11515 11630 11642
refl 11540
law 11644
subst 11544 11539 11515 11643 11645
+ 11536 1
+ 2124 11631
= 11647 11648
+ 11574 1
+ 2132 8
= 11650 11651
all 11652
spec 23 64 1652
spec 11653 11525 11654
spec 11649 5 11655
subst 11538 11540 11516 11646 11656
= 11520 42
= 11519 1
+ 11507 17
+ 64 11660
* 11661 5365
+ 4448 112
+ 2124 11663
* 11664 5421
= 11665 1
+ 64 11506
+ 11667 11524
+ 2124 11528
+ 11669 1
+ 2124 11550
= 11670 11671
spec 11653 11506 11654
spec 11672 11524 11673
* 64 5365
* 11660 5365
+ 11675 11676
* 2124 5421
* 11663 5421
+ 11678 11679
= 11680 1
+ 11667 11676
+ 11669 11679
= 11683 11670
= 11679 1
+ 11507 11510
+ 11686 11511
+ 4448 11531
+ 11688 1
+ 4448 11564
= 11689 11690
spec 11623 11510 11624
spec 11691 11511 11692
* 11507 5365
* 17 5365
+ 11694 11695
* 4448 5421
* 112 5421
+ 11697 11698
= 11699 1
+ 11686 11695
+ 11688 11698
= 11702 11689
= 11698 1
+ 10901 2132
* 112 51
+ 11706 4447
= 11707 11580
spec 53 17 1652
refl 11705
law 11710
subst 11708 10901 17 11709 11711
* 112 304
+ 11706 326
= 11713 11714
* 127 8
+ 3806 1097
= 11716 11717
all 11718
spec 74 17 1652
spec 11719 51 11720
spec 11715 112 11721
subst 11704 11705 11511 11712 11722
refl 11701
law 11724
subst 11703 11695 11511 11723 11725
+ 1 11698
= 11699 11727
= 11697 1
* 11507 51
* 11507 112
+ 11730 11731
* 4448 51
* 4448 127
+ 11733 11734
= 11735 1
+ 11507 11731
+ 4448 11734
= 11738 11557
= 11734 1
* 2132 112
* 1 11741
* 4447 127
* 5 11743
= 11744 59
* 4447 1
* 112 1097
= 11746 11747
all 5313
spec 86 17 1652
spec 11749 112 11750
spec 11748 112 11751
refl 11742
law 11753
subst 11745 11741 11509 11752 11754
* 4448 1
* 5 11746
= 11756 11757
spec 85 2132 5302
spec 11758 112 11759
subst 11740 11742 11510 11755 11760
refl 11737
law 11762
subst 11739 11731 11510 11761 11763
+ 1 11734
= 11735 11765
spec 53 11507 1652
refl 11732
law 11768
subst 11766 11730 11507 11767 11769
subst 11736 11737 11686 11764 11770
* 4448 304
+ 11733 11756
= 11772 11773
* 11618 8
* 11618 5
* 11618 1
+ 11776 11777
= 11775 11778
all 11779
spec 74 11507 1652
spec 11780 51 11781
spec 11774 112 11782
subst 11729 11732 11686 11771 11783
refl 11696
law 11785
subst 11728 11694 11686 11784 11786
subst 11700 11701 11687 11726 11787
* 11663 1
+ 11756 326
= 11789 11790
* 11619 1
+ 11777 59
= 11792 11793
all 11794
spec 80 11507 1652
spec 11795 17 11796
spec 11791 5365 11797
subst 11685 11696 11687 11788 11798
subst 11685 11687 11524 11693 11799
refl 11682
law 11801
subst 11684 11676 11524 11800 11802
+ 1 11679
= 11680 11804
= 11678 1
* 64 51
* 64 112
+ 11807 11808
* 2124 51
* 2124 127
+ 11810 11811
= 11812 1
+ 64 11808
+ 2124 11811
= 11815 11543
* 2124 1
* 5 70
= 11817 11818
spec 85 5 5302
spec 11819 112 11820
refl 11814
law 11822
subst 11816 11808 11506 11821 11823
+ 1 11811
= 11812 11825
spec 53 64 1652
refl 11809
law 11828
subst 11826 11807 64 11827 11829
subst 11813 11814 11667 11824 11830
* 2124 304
+ 11810 11817
= 11832 11833
* 2132 8
* 2132 5
* 2132 1
+ 11836 11837
= 11835 11838
all 11839
spec 74 64 1652
spec 11840 51 11841
spec 11834 112 11842
subst 11806 11809 11667 11831 11843
refl 11677
law 11845
subst 11805 11675 11667 11844 11846
subst 11681 11682 11668 11803 11847
* 11664 1
+ 11817 11789
= 11849 11850
* 11574 1
+ 11837 59
= 11852 11853
all 11854
spec 80 64 1652
spec 11855 11660 11856
spec 11851 5365 11857
subst 11666 11677 11668 11848 11858
subst 11666 11668 11526 11674 11859
* 11661 371
* 11664 633
= 11862 11849
= 633 1
spec 11292 51 11293
= 1 5433
= 5433 1
= 11077 193
add0 112
law 11869
refl 5400
law 11871
subst 11868 5121 112 11870 11872
addS 112 0
law 11874
subst 11867 5400 371 11873 11875
refl 5396
law 11877
subst 11866 5396 371 11876 11878
subst 11864 5396 5365 11865 11879
refl 11861
law 11881
subst 11863 371 5365 11880 11882
* 1 633
= 11519 11884
= 11518 1
+ 64 11507
+ 11887 17
+ 2124 4448
+ 11889 1
+ 2124 11557
= 11890 11891
spec 11653 11507 11654
spec 11892 17 11893
= 11518 5392
= 11517 1
* 1 11567
* 5 25
+ 2124 59
= 11898 11899
spec 73 5 10951
spec 11900 2132 11901
= 11517 59
= 11502 1
= 11502 42
spec 4471 17 4472
refl 517
law 11907
subst 11905 421 2132 11906 11908
subst 11904 11574 11567 11583 11909
refl 520
law 11911
subst 11903 517 11567 11910 11912
subst 11896 11897 11887 11902 11913
refl 521
law 11915
subst 11895 520 11887 11914 11916
subst 11886 11888 11661 11894 11917
refl 522
law 11919
subst 11885 521 11661 11918 11920
subst 11659 11861 11662 11883 11921
subst 11659 11662 11526 11860 11922
refl 523
law 11924
subst 11658 522 11526 11923 11925
subst 11522 11527 11516 11657 11926
subst 11521 523 11516 11927 11925
+ 11510 11567
+ 11507 11929
+ 11506 11930
+ 64 11931
+ 17 11932
+ 17 4447
+ 11531 11934
+ 4448 11935
+ 11528 11936
+ 2124 11937
+ 112 11938
= 11939 1
+ 17 11931
+ 64 11941
+ 112 11937
+ 2124 11943
= 11944 11543
= 11943 1
+ 17 11930
+ 11506 11947
+ 112 11936
+ 11528 11949
= 11950 11550
= 11949 1
+ 17 11929
+ 11507 11953
+ 112 11935
+ 4448 11955
= 11956 11557
= 11955 1
+ 11510 11568
+ 112 11934
+ 11531 11960
= 11961 11564
refl 11959
law 11963
subst 11962 11568 11512 11573 11964
+ 112 11564
+ 11531 113
= 11966 11967
spec 5429 11510 5430
spec 11968 11567 11969
subst 11958 11959 11513 11965 11970
refl 11954
law 11972
subst 11957 11953 11513 11971 11973
+ 112 11557
+ 4448 113
= 11975 11976
spec 5429 11507 5430
spec 11977 11929 11978
subst 11952 11954 11514 11974 11979
refl 11948
law 11981
subst 11951 11947 11514 11980 11982
+ 112 11550
+ 11528 113
= 11984 11985
spec 5429 11506 5430
spec 11986 11930 11987
subst 11946 11948 11515 11983 11988
refl 11942
law 11990
subst 11945 11941 11515 11989 11991
+ 112 11543
+ 2124 113
= 11993 11994
spec 5429 64 5430
spec 11995 11931 11996
subst 11940 11942 11516 11992 11997
= 11504 113
= 11503 1
+ 1 1030
+ 51 12001
* 12002 11567
+ 5 2120
+ 51 12004
* 12005 11934
= 12006 1
+ 11506 11686
+ 64 12008
+ 11567 12009
+ 11528 11688
+ 2124 12011
+ 11934 12012
= 12013 1
+ 11510 2132
+ 11507 12015
+ 11506 12016
+ 64 12017
+ 5 12018
+ 11531 4447
+ 4448 12020
+ 11528 12021
+ 2124 12022
+ 17 12023
= 12024 1
+ 5 12017
+ 64 12026
+ 17 12022
+ 2124 12028
= 12029 11543
= 12028 1
+ 5 12016
+ 11506 12032
+ 17 12021
+ 11528 12034
= 12035 11550
= 12034 1
+ 5 12015
+ 11507 12038
+ 17 12020
+ 4448 12040
= 12041 11557
+ 17 11564
+ 11531 25
= 12043 12044
spec 11146 11510 11147
spec 12045 2132 12046
refl 12039
law 12048
subst 12042 12038 11929 12047 12049
+ 17 11557
+ 4448 25
= 12051 12052
spec 11146 11507 11147
spec 12053 12015 12054
subst 12037 12039 11930 12050 12055
refl 12033
law 12057
subst 12036 12032 11930 12056 12058
+ 17 11550
+ 11528 25
= 12060 12061
spec 11146 11506 11147
spec 12062 12016 12063
subst 12031 12033 11931 12059 12064
refl 12027
law 12066
subst 12030 12026 11931 12065 12067
+ 17 11543
+ 2124 25
= 12069 12070
spec 11146 64 11147
spec 12071 12017 12072
subst 12025 12027 11932 12068 12073
+ 2132 12009
+ 5 12075
+ 4447 12012
+ 17 12077
= 12078 25
= 12077 1
+ 2132 12008
+ 64 12081
+ 4447 12011
+ 2124 12083
= 12084 11543
= 12083 1
+ 2132 11686
+ 11506 12087
+ 4447 11688
+ 11528 12089
= 12090 11550
= 12089 1
+ 2132 11510
+ 11507 12093
+ 4447 11531
+ 4448 12095
= 12096 11557
spec 11581 11510 11582
refl 12094
law 12099
subst 12097 12093 12015 12098 12100
+ 4447 11557
+ 4448 11579
= 12102 12103
+ 4451 8
+ 4451 1
+ 5 12106
= 12105 12107
all 12108
spec 34 2132 1652
spec 12109 11507 12110
spec 12104 11510 12111
subst 12092 12094 12016 12101 12112
refl 12088
law 12114
subst 12091 12087 12016 12113 12115
+ 4447 11550
+ 11528 11579
= 12117 12118
spec 12109 11506 12110
spec 12119 11686 12120
subst 12086 12088 12017 12116 12121
refl 12082
law 12123
subst 12085 12081 12017 12122 12124
+ 4447 11543
+ 2124 11579
= 12126 12127
spec 12109 64 12110
spec 12128 12008 12129
subst 12080 12082 12018 12125 12130
refl 12076
law 12132
subst 12079 12075 12018 12131 12133
+ 11934 1
+ 17 11579
= 12135 12136
spec 10805 2132 10806
spec 12137 12009 12138
subst 12014 12076 12019 12134 12139
subst 12014 12019 11932 12074 12140
* 51 11567
* 12001 11567
+ 12142 12143
* 51 11934
* 12004 11934
+ 12145 12146
= 12147 1
+ 11567 12143
+ 11934 12146
= 12150 12135
= 12146 1
+ 11506 11510
+ 11887 12153
+ 11528 11531
+ 11889 12155
= 12156 1
+ 11507 12153
+ 64 12158
+ 4448 12155
+ 2124 12160
= 12161 11543
+ 4448 11550
+ 11528 11557
= 12163 12164
+ 11618 1
+ 5 12166
= 11621 12167
all 12168
spec 34 11507 1652
spec 12169 11506 12170
spec 12165 11510 12171
refl 12159
law 12173
subst 12162 12158 12008 12172 12174
spec 11892 12153 11893
subst 12157 12159 12009 12175 12176
* 1030 11567
+ 11897 12178
* 5 11934
* 2120 11934
+ 12180 12181
= 12182 1
+ 11887 12178
+ 11889 12181
= 12185 11890
= 12181 1
* 1030 5
* 1030 2132
+ 12188 12189
* 2120 17
* 2120 4447
+ 12191 12192
= 12193 1
+ 11506 12189
+ 11528 12192
= 12196 11550
= 12192 1
* 112 2132
* 1 12199
* 127 4447
* 5 12201
= 12202 59
= 12201 1
* 421 112
* 4439 127
= 12206 1704
refl 12205
law 12208
subst 12207 421 2132 11906 12209
= 1 12206
* 4439 1
* 127 326
= 12212 12213
spec 4484 17 4485
spec 12214 112 12215
subst 12211 12205 12199 12216 12209
subst 12204 12205 11741 12210 12217
subst 12204 11741 11509 11752 12218
refl 12200
law 12220
subst 12203 12199 11509 12219 12221
spec 5301 2132 5303
subst 12198 12200 11510 12222 12223
refl 12195
law 12225
subst 12197 12189 11510 12224 12226
+ 1 12192
= 12193 12228
= 12191 1
* 1 148
* 5 146
= 12232 59
refl 12231
law 12234
subst 12233 148 4457 4473 12235
spec 5301 5 5303
subst 12230 12231 11506 12236 12237
refl 12190
law 12239
subst 12229 12188 11506 12238 12240
subst 12194 12195 12153 12227 12241
* 2120 25
+ 12191 5299
= 12243 12244
* 2121 8
* 2121 5
* 2121 1
+ 12247 12248
= 12246 12249
all 12250
spec 74 1030 1652
spec 12251 5 12252
spec 12245 2132 12253
subst 12187 12190 12153 12242 12254
refl 12184
law 12256
subst 12186 12178 12153 12255 12257
+ 1 12181
= 12182 12259
refl 12179
law 12261
subst 12260 11897 11887 11902 12262
subst 12183 12184 12154 12258 12263
* 12004 1
+ 59 5299
= 12265 12266
spec 79 1030 10977
spec 12267 11567 12268
subst 12152 12179 12154 12264 12269
subst 12152 12154 12009 12177 12270
refl 12149
law 12272
subst 12151 12143 12009 12271 12273
+ 1 12146
= 12147 12275
= 12145 1
* 51 2132
+ 233 12278
* 51 4447
+ 6587 12280
= 12281 1
+ 5 12278
+ 17 12280
= 12284 25
spec 56 2132 1652
refl 12283
law 12287
subst 12285 12278 2132 12286 12288
+ 1 12280
= 12281 12290
spec 56 5 1652
refl 12279
law 12293
subst 12291 233 5 12292 12294
subst 12282 12283 11567 12289 12295
* 51 25
+ 6587 55
= 12297 12298
* 51 8
+ 233 55
= 12300 12301
all 12302
spec 74 51 1652
spec 12303 5 12304
spec 12299 2132 12305
subst 12277 12279 11567 12296 12306
refl 12144
law 12308
subst 12276 12142 11567 12307 12309
subst 12148 12149 12010 12274 12310
* 12005 1
+ 55 12265
= 12312 12313
spec 11066 12001 11067
spec 12314 11567 12315
subst 12007 12144 12010 12311 12316
subst 12007 12010 11932 12141 12317
* 12002 517
* 12005 11502
= 12320 12312
refl 12319
law 12322
subst 12321 517 11567 11910 12323
* 1 11502
= 11503 12325
= 738 1
+ 12001 51
+ 12004 51
= 12329 1
+ 51 1030
+ 1 12331
+ 5 304
+ 51 8
= 12333 12334
spec 34 1 1652
spec 33 51 12336
spec 12335 1030 12337
+ 1030 51
+ 1 12339
+ 2120 51
+ 5 12341
= 12342 8
+ 2120 1
+ 1 2120
= 12344 12345
spec 15 1030 1652
spec 12346 51 12347
refl 12340
law 12349
subst 12343 12339 12331 12348 12350
+ 12004 1
+ 5 12344
= 12352 12353
spec 22 1030 10847
spec 12354 51 12355
subst 12330 12340 12332 12351 12356
subst 12330 12332 12002 12338 12357
s 12001
= 1 12329
+ 12001 0
s 12361
+ 12004 0
s 12363
= 12364 193
add0 12001
law 12366
refl 12362
law 12368
subst 12365 12361 12001 12367 12369
addS 12001 0
law 12371
subst 12330 12362 12359 12370 12372
refl 12328
law 12374
subst 12360 12328 12359 12373 12375
= 738 193
= 640 1
* 5365 1
* 5421 5
= 12380 1
+ 55 326
+ 233 3806
= 12383 1
+ 1 326
+ 5 3806
= 12386 8
refl 12385
law 12388
subst 12387 326 1030 5306 12389
+ 1 3806
= 12383 12391
refl 12382
law 12393
subst 12392 55 1 11437 12394
subst 12384 12385 12001 12390 12395
* 5421 1
+ 55 1097
= 12397 12398
spec 11066 112 11067
spec 12399 1 12400
subst 12381 12382 12001 12396 12401
= 640 64
refl 376
law 12404
subst 12403 371 5365 11880 12405
subst 12378 12379 12001 12402 12406
refl 516
law 12408
subst 12377 376 12001 12407 12409
subst 12327 12359 12328 12376 12410
subst 12327 12328 12002 12358 12411
refl 518
law 12413
subst 12326 516 12002 12412 12414
subst 12000 12319 12003 12324 12415
subst 12000 12003 11932 12318 12416
refl 519
law 12418
subst 11999 518 11932 12417 12419
subst 11505 11933 11516 11998 12420
subst 11505 11516 523 11928 12421
gen 12422
gen 12423
gen 12424
gen 12425
mp 528 11501 12426
intro 12427
imp 495 10268
all 12429
imp 12430 89
all 12431
imp 12432 89
imp 204 12433
all 12434
spec 12434 1 1652
spec 92 1 1652
mp 92 12436 12437
intro 12438
imp 375 10268
all 12440
imp 12441 89
all 12442
imp 12443 89
imp 451 12444
imp 12434 12445
all 12446
= 7 0
imp 12448 89
all 12449
imp 12450 89
imp 12451 506
all 12452
imp 12453 89
all 12454
imp 12455 89
imp 97 12456
ind 12434
* 6 112
s 12459
* 12460 1
* 253 0
s 12462
= 12461 12463
imp 12464 89
all 12465
imp 12466 89
imp 12451 12467
all 12468
spec 12454 0 1652
spec 181 1 1652
imp 97 186
imp 251 12472
= 737 17
imp 12474 89
all 12475
imp 12476 89
imp 108 6698
imp 12477 12478
all 12479
spec 125 193 1652
spec 12480 0 12481
spec 12473 1 12482
mp 12451 12483 1652
spec 97 1 1652
mp 97 12484 12485
mp 180 12471 12486
intro 12487
dne 12488
intro 12489
gen 12490
mp 12469 12470 12491
intro 12492
intro 12493
mp 12457 12458 12494
spec 9461 5 9462
mp 102 12496 9464
mp 451 12497 1652
mp 204 1652 12498
= 7 633
imp 12500 89
all 12501
imp 12502 89
* 8942 17
s 12504
= 10278 12505
imp 12506 89
all 12507
imp 12508 89
imp 12503 12509
all 12510
imp 12511 89
all 12512
imp 12513 89
* 456 5
= 12515 10474
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
= 113 112
imp 12522 89
all 12523
imp 12524 89
* 586 5
= 12526 10485
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 10259 12533
imp 10413 12534
imp 8940 12535
imp 6249 12536
imp 8499 2965
imp 317 12538
all 12539
* 757 5
s 10510
= 12541 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 451 12549
imp 9067 12550
imp 12540 12551
imp 8986 12552
all 12553
= 304 591
imp 12555 89
all 12556
imp 12557 89
imp 436 3006
imp 317 12559
all 12560
* 790 5
* 8208 1
s 12563
= 12562 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 451 12571
imp 447 12572
imp 12561 12573
imp 12558 12574
all 12575
all 12576
spec 472 112 1652
spec 12577 17 12578
spec 12554 17 12579
spec 12537 5 12580
mp 432 12581 1652
mp 443 12582 1652
spec 92 17 1652
mp 12525 12583 12584
mp 812 12585 1652
= 7 635
imp 12587 89
all 12588
imp 12589 89
* 10615 17
s 12591
= 10647 12592
imp 12593 89
all 12594
imp 12595 89
imp 12590 12596
all 12597
imp 12598 89
all 12599
imp 12600 89
= 7 861
imp 12602 89
all 12603
imp 12604 89
* 9211 1
* 9242 17
s 12607
= 12606 12608
imp 12609 89
all 12610
imp 12611 89
imp 12605 12612
all 12613
imp 12614 89
all 12615
imp 12616 89
* 127 12592
+ 12618 17
* 10615 12619
s 12620
= 10647 12621
imp 12622 89
all 12623
imp 12624 89
imp 12590 12625
all 12626
* 17 10474
+ 12628 1
spec 12615 12629 1652
* 790 1
= 12631 5
imp 12632 89
all 12633
imp 12634 89
s 10724
* 10327 12636
* 112 12636
+ 12638 5
* 8942 12639
s 12640
= 1 12621
* 10615 1
s 12643
* 127 12644
+ 12645 1
* 10615 12646
s 12647
* 10617 12644
= 12648 12649
* 9242 1
s 12651
* 5 12652
+ 12653 1
* 9242 12654
s 12655
* 9242 5
s 12657
* 12658 12652
= 12656 12659
all 12660
spec 483 8942 1652
spec 12661 112 12662
spec 12650 5 12663
refl 12641
law 12665
subst 12642 12641 12637 12664 12666
= 1 127
imp 12668 89
* 10617 12592
= 10647 12670
imp 12671 89
all 12672
imp 12673 89
* 9242 267
s 12675
= 12631 12676
imp 12677 89
all 12678
imp 12679 89
* 12676 5
= 12631 12681
imp 12682 89
all 12683
imp 12684 89
imp 12680 12685
= 10567 17
imp 12687 89
all 12688
imp 12689 89
= 10567 69
imp 12691 89
all 12692
imp 12693 89
imp 12690 12694
all 12695
* 193 584
s 12697
spec 337 12698 1652
spec 12696 10327 12699
spec 12686 12636 12700
= 7 267
imp 12702 89
all 12703
imp 12704 89
= 12606 12676
imp 12706 89
all 12707
imp 12708 89
imp 10644 12709
spec 12710 1 1652
spec 209 127 10211
spec 340 1 1652
spec 339 127 12713
mp 12590 12714 1652
mp 2925 12712 12715
mp 12669 12716 1652
mp 12705 12711 12717
mp 10651 12701 12718
mp 12674 1652 12719
intro 12720
* 9242 112
s 12722
* 12676 12723
= 12606 12724
imp 12725 89
all 12726
imp 12727 89
subst 2094 1 127 1652 2096
* 861 762
s 12730
* 12731 1
= 12732 5
imp 12733 89
all 12734
imp 12735 89
* 12636 10327
= 1 12670
* 10617 1
* 1 10617
= 12739 12740
spec 66 10327 1652
spec 12741 12636 12742
refl 12637
law 12744
subst 12738 12637 12737 12743 12745
* 8178 1
= 12747 12592
imp 12748 89
all 12749
imp 12750 89
= 12732 12723
imp 12752 89
all 12753
imp 12754 89
* 12723 5
= 12732 12756
imp 12757 89
all 12758
imp 12759 89
imp 12755 12760
* 1399 795
s 12762
* 12763 1
= 12764 17
imp 12765 89
all 12766
imp 12767 89
= 12764 69
imp 12769 89
all 12770
imp 12771 89
imp 12768 12772
all 12773
spec 337 8149 1652
spec 12774 12636 12775
spec 12761 10327 12776
* 8149 17
= 12778 12636
spec 12749 17 1652
mp 12779 12780 1652
intro 12781
mp 12751 12777 12782
subst 12736 12737 12637 12746 12783
subst 12728 127 1 12729 12784
mp 12674 1652 12785
intro 12786
mp 12669 12721 12787
intro 12788
dne 12789
subst 12635 12637 12641 12667 12790
intro 12791
gen 12792
mp 12627 12630 12793
intro 12794
mp 12617 1652 12795
intro 12796
gen 12797
mp 12518 1652 12798
intro 12799
dne 12800
mp 12601 1652 12801
intro 12802
gen 12803
mp 12521 12586 12804
intro 12805
dne 12806
mp 12514 1652 12807
intro 12808
gen 12809
mp 12432 12499 12810
intro 12811
dne 12812
intro 12813
intro 12814
gen 12815
mp 12447 12495 12816
mp 12435 12439 12817
intro 12818
intro 12819
gen 12820
gen 12821
mp 515 12428 12822
intro 12823
s 148
* 17 12825
+ 12826 5
* 112 12827
s 12828
= 12829 1
* 17 17
* 5 12831
* 1 12832
+ 1178 2124
+ 12833 12834
+ 51 12835
s 421
* 12837 12825
= 1 12838
= 12838 1
+ 51 2124
+ 51 1178
* 12841 12842
+ 51 2132
+ 51 4457
* 12844 12845
= 12846 1
+ 12833 2124
+ 12842 12848
* 5 11509
+ 12850 2132
+ 12845 12851
= 12852 1
+ 1178 12848
+ 51 12854
+ 4457 12851
+ 51 12856
= 12857 304
+ 12850 1
+ 4457 12859
+ 4457 1
+ 12850 12861
= 12860 12862
+ 4441 8
+ 4441 1
+ 5 12865
= 12864 12866
all 12867
spec 34 1178 1652
spec 12868 12833 12869
spec 12863 2124 12870
refl 12855
law 12872
subst 12858 12854 12835 12871 12873
+ 12845 1
+ 51 12861
= 12875 12876
+ 11062 1
= 12878 12334
all 12879
spec 23 51 1652
spec 12880 1178 12881
spec 12877 12848 12882
subst 12853 12855 12836 12874 12883
* 51 12842
* 2124 12842
+ 12885 12886
* 51 12845
* 2132 12845
+ 12888 12889
= 12890 1
+ 12842 12886
+ 12845 12889
= 12893 12875
= 12889 1
+ 2124 12833
+ 2132 1
+ 1 2132
= 12897 12898
spec 15 2124 1652
spec 12899 12833 12900
* 2124 1178
+ 11810 12902
* 2132 51
* 2132 4457
+ 12904 12905
= 12906 1
+ 2124 12902
+ 2132 12905
= 12909 12897
= 12905 1
* 1 12831
* 5 12912
* 5 11508
* 17 12914
= 12915 1
* 64 12831
spec 11819 12831 11820
* 59 12831
* 69 11508
* 1 11508
= 12920 12921
= 70 1178
spec 66 5 1652
spec 12923 1 12924
refl 12919
law 12926
subst 12922 59 64 12925 12927
= 1 12920
spec 4465 1 4466
spec 84 12831 12930
subst 12929 12919 12913 12931 12927
subst 12916 12919 12917 12928 12932
subst 12916 12917 12833 12918 12933
* 17 1178
* 5 12935
* 112 4457
* 17 12937
= 12938 70
= 12937 1
* 1178 17
* 4457 1
* 5 326
= 12942 12943
spec 85 17 5302
spec 12944 17 12945
* 70 17
* 148 112
= 12948 1030
spec 2126 1 2127
refl 12947
law 12951
subst 12949 70 1178 12950 12952
= 1 12948
spec 11749 1 11750
spec 4464 17 12955
subst 12954 12947 12935 12956 12952
subst 12940 12947 12941 12953 12957
subst 12940 12941 12912 12946 12958
refl 12936
law 12960
subst 12939 12935 12912 12959 12961
* 17 326
= 11837 12963
spec 4465 17 4466
spec 12964 1178 12965
subst 12911 12936 12913 12962 12966
subst 12911 12913 12833 12934 12967
refl 12908
law 12969
subst 12910 12902 12833 12968 12970
+ 1 12905
= 12906 12972
spec 53 2124 1652
refl 12903
law 12975
subst 12973 11810 2124 12974 12976
subst 12907 12908 12896 12971 12977
* 2132 304
+ 12904 11837
= 12979 12980
* 4447 8
+ 4450 11746
= 12982 12983
all 12984
spec 74 2124 1652
spec 12985 51 12986
spec 12981 1178 12987
subst 12895 12903 12896 12978 12988
subst 12895 12896 12848 12901 12989
refl 12892
law 12991
subst 12894 12886 12848 12990 12992
+ 1 12889
= 12890 12994
= 12888 1
* 51 51
* 51 1178
+ 12997 12998
* 51 4457
+ 12997 13000
= 13001 1
+ 51 12998
+ 51 13000
= 13004 304
spec 56 1178 1652
refl 13003
law 13007
subst 13005 12998 1178 13006 13008
+ 1 13000
= 13001 13010
spec 56 51 1652
refl 12999
law 13013
subst 13011 12997 51 13012 13014
subst 13002 13003 12842 13009 13015
* 51 304
+ 12997 55
= 13017 13018
spec 12303 51 12304
spec 13019 1178 13020
subst 12996 12999 12842 13016 13021
refl 12887
law 13023
subst 12995 12885 12842 13022 13024
subst 12891 12892 12849 12993 13025
* 12844 1
+ 55 11837
= 13027 13028
spec 11066 2124 11067
spec 13029 12842 13030
subst 12847 12887 12849 13026 13031
subst 12847 12849 12836 12884 13032
* 12841 474
* 12844 12825
= 13035 13027
= 12825 1
+ 1178 51
+ 1 4457
= 12861 13039
spec 15 1178 1652
spec 13040 51 13041
s 1178
+ 4457 51
= 1 13044
= 13044 1
+ 1178 0
s 13047
+ 4457 0
s 13049
= 13050 193
add0 1178
law 13052
refl 13048
law 13054
subst 13051 13047 1178 13053 13055
addS 1178 0
law 13057
subst 13046 13048 13043 13056 13058
refl 13038
law 13060
subst 13045 13038 13043 13059 13061
= 12825 193
refl 474
law 13064
subst 13063 70 1178 12950 13065
subst 13037 13043 13038 13062 13066
subst 13037 13038 12842 13042 13067
refl 13034
law 13069
subst 13036 474 12842 13068 13070
* 1 12825
= 12838 13072
= 12837 1
+ 2124 51
spec 12899 51 12900
s 2124
+ 2132 51
= 1 13078
= 13078 1
+ 2124 0
s 13081
+ 2132 0
s 13083
= 13084 193
add0 2124
law 13086
refl 13082
law 13088
subst 13085 13081 2124 13087 13089
addS 2124 0
law 13091
subst 13080 13082 13077 13090 13092
refl 13075
law 13094
subst 13079 13075 13077 13093 13095
= 12837 193
refl 479
law 13098
subst 13097 69 2124 2128 13099
subst 13074 13077 13075 13096 13100
subst 13074 13075 12841 13076 13101
refl 480
law 13103
subst 13073 479 12841 13102 13104
subst 12840 13034 12843 13071 13105
subst 12840 12843 12836 13033 13106
subst 12839 480 12836 13107 13104
+ 12835 51
+ 4457 2132
+ 12850 13110
+ 13111 51
= 13112 1
+ 51 12834
+ 12833 13114
+ 12850 304
+ 51 12859
= 13116 13117
* 17 11530
+ 13119 8
+ 13119 1
+ 5 13121
= 13120 13122
all 13123
spec 34 12833 1652
spec 13124 51 13125
spec 13118 12834 13126
+ 12834 51
+ 12833 13128
+ 13110 51
+ 12850 13130
= 13131 12859
= 13130 1
+ 1178 12841
+ 4457 304
= 13135 12876
spec 12868 51 12869
spec 13136 2124 13137
+ 1178 13075
+ 4457 13078
= 13140 12861
refl 13139
law 13142
subst 13141 13075 12841 13076 13143
+ 13110 1
+ 4457 12897
= 13145 13146
+ 4441 5
+ 13148 1
= 13149 12864
all 13150
spec 23 1178 1652
spec 13151 2124 13152
spec 13147 51 13153
subst 13133 13139 13134 13144 13154
subst 13133 13134 13114 13138 13155
refl 13129
law 13157
subst 13132 13128 13114 13156 13158
+ 13111 1
+ 12850 13145
= 13160 13161
+ 13119 5
+ 13163 1
= 13164 13120
all 13165
spec 23 12833 1652
spec 13166 12834 13167
spec 13162 51 13168
subst 13113 13129 13115 13159 13169
subst 13113 13115 12836 13127 13170
s 12835
= 1 13112
+ 12835 0
s 13174
+ 13111 0
s 13176
= 13177 193
add0 12835
law 13179
refl 13175
law 13181
subst 13178 13174 12835 13180 13182
addS 12835 0
law 13184
subst 13113 13175 13172 13183 13185
refl 13109
law 13187
subst 13173 13109 13172 13186 13188
= 12829 193
= 12828 1
* 1 2124
+ 13192 5
+ 1 13193
* 17 13194
* 5 2132
+ 13196 17
+ 5 13197
* 112 13198
= 13199 1
* 17 13193
+ 70 13201
* 112 13197
+ 148 13203
= 13204 1
+ 1178 13201
+ 4457 13203
= 13207 12861
= 13203 1
* 17 13192
+ 13210 69
* 112 13196
+ 13212 421
= 13213 1
+ 12833 69
+ 12850 421
= 13216 12859
refl 13215
law 13218
subst 13217 69 2124 2128 13219
+ 1 421
= 13213 13221
= 13212 1
* 17 2124
* 1 13224
* 5 12199
= 13226 59
= 12199 1
* 2124 17
spec 12964 17 12965
* 69 17
= 12205 1030
refl 13231
law 13233
subst 13232 69 2124 2128 13234
= 1 12205
* 112 70
= 1361 13237
spec 11749 5 11750
spec 13238 17 13239
subst 13236 13231 13224 13240 13234
subst 13228 13231 13229 13235 13241
subst 13228 13229 12832 13230 13242
refl 13225
law 13244
subst 13227 13224 12832 13243 13245
* 1178 2124
spec 12944 2124 12945
* 70 2124
* 148 2132
= 13250 11507
refl 13249
law 13252
subst 13251 70 1178 12950 13253
= 1 13250
spec 4464 2124 12955
subst 13255 13249 13210 13256 13253
subst 13223 13249 13247 13254 13257
subst 13223 13247 13225 13248 13258
subst 13223 13225 12833 13246 13259
refl 13211
law 13261
subst 13222 13210 12833 13260 13262
subst 13214 13215 12848 13220 13263
+ 13196 1
* 112 13265
+ 13212 326
= 13266 13267
spec 11719 13192 11720
spec 13268 5 13269
subst 13209 13211 12848 13264 13270
refl 13206
law 13272
subst 13208 13201 12848 13271 13273
+ 1 13203
= 13204 13275
refl 13202
law 13277
subst 13276 70 1178 12950 13278
subst 13205 13206 12854 13274 13279
spec 11719 1 11720
spec 10914 13193 13281
subst 13200 13202 12854 13280 13282
subst 13200 12854 12835 12871 13283
= 12828 326
= 12827 1
+ 13193 1
+ 13197 5
= 13288 1
+ 13192 13
+ 13196 8
+ 5 13265
= 13291 13292
* 17 4447
+ 13294 8
+ 13294 1
+ 5 13296
= 13295 13297
all 13298
spec 34 13192 1652
spec 13299 1 13300
spec 13293 5 13301
+ 13192 8
+ 13196 18
= 13304 13265
refl 13303
law 13306
subst 13305 8 13 11104 13307
+ 13197 1
+ 13196 25
= 13309 13310
+ 13294 5
+ 13312 1
= 13313 13295
all 13314
spec 23 13192 1652
spec 13315 5 13316
spec 13311 1 13317
subst 13289 13303 13290 13308 13318
subst 13289 13290 13194 13302 13319
= 12827 13
= 12826 1
* 5 12842
* 17 12845
= 13324 1
+ 5 13192
spec 10237 13192 10238
* 5 1178
+ 10898 13328
* 17 4457
+ 10901 13330
= 13331 1
+ 5 13328
+ 17 13330
= 13334 25
= 13330 1
* 64 17
spec 11819 17 11820
* 59 17
* 69 112
= 13340 1030
refl 13339
law 13342
subst 13341 59 64 12925 13343
= 1 13340
spec 84 17 12930
subst 13345 13339 13328 13346 13343
subst 13336 13339 13337 13344 13347
subst 13336 13337 13192 13338 13348
refl 13333
law 13350
subst 13335 13328 13192 13349 13351
+ 1 13330
= 13331 13353
refl 13329
law 13355
subst 13354 10898 5 5101 13356
subst 13332 13333 13326 13352 13357
spec 10930 1178 10931
subst 13325 13329 13326 13358 13359
subst 13325 13326 13193 13327 13360
= 12826 70
refl 475
law 13363
subst 13362 474 12842 13068 13364
subst 13322 13323 13193 13361 13365
refl 476
law 13367
subst 13321 475 13193 13366 13368
subst 13286 13287 13194 13320 13369
refl 477
law 13371
subst 13285 476 13194 13370 13372
subst 13191 13195 12835 13284 13373
refl 478
law 13375
subst 13190 477 12835 13374 13376
subst 12830 13172 13109 13189 13377
subst 12830 13109 12836 13171 13378
subst 12830 12836 480 13108 13379
gen 13380
gen 13381
gen 13382
mp 484 12824 13383
intro 13384
* 7527 5
* 8149 1
s 13387
= 13386 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
= 58 267
imp 13396 89
all 13397
spec 8939 193 1652
spec 308 1 1652
mp 308 13399 13400
= 113 127
imp 13402 89
all 13403
imp 13404 89
imp 707 186
imp 8794 13406
spec 12480 17 12481
spec 13407 112 13408
+ 193 5
= 13410 17
spec 493 5 1652
+ 6 17
= 13413 1
+ 51 13
+ 168 5
= 1 13416
= 13416 1
+ 5363 5
= 13419 1
+ 51 18
= 13421 304
refl 12334
law 13423
subst 13422 8 13 11104 13424
+ 5363 1
+ 51 25
= 13426 13427
spec 12880 5 12881
spec 13428 1 13429
subst 13420 12334 13415 13425 13430
= 13416 13
= 168 1
+ 5 51
spec 10237 51 10238
= 1 5391
= 5391 1
+ 5 0
s 13438
= 5399 193
add0 5
law 13441
refl 13439
law 13443
subst 13440 13438 5 13442 13444
addS 5 0
law 13446
subst 13437 13439 6 13445 13447
refl 13434
law 13449
subst 13436 13434 6 13448 13450
subst 13433 13434 11062 13435 13451
refl 7
law 13453
subst 13432 6 11062 13452 13454
subst 13418 12878 13415 13431 13455
subst 13417 7 13415 13456 13454
+ 304 5
spec 12880 1 12881
spec 12879 5 13459
= 13413 42
= 6 1
+ 1 51
spec 15 1 1652
spec 14 51 13464
= 1 13434
= 13434 1
+ 1 0
s 13468
= 13439 193
add0 1
law 13471
refl 13469
law 13473
subst 13470 13468 1 13472 13474
addS 1 0
law 13476
subst 13467 13469 193 13475 13477
refl 13463
law 13479
subst 13466 13463 193 13478 13480
subst 13462 13463 304 13465 13481
refl 13410
law 13483
subst 13461 193 304 13482 13484
subst 13414 13458 13415 13460 13485
subst 13414 13415 7 13457 13486
subst 13414 7 17 1652 13487
mp 13411 13412 13488
intro 13489
mp 495 13409 13490
mp 13405 13491 1652
mp 10259 13401 13492
* 9089 5
s 12747
= 13494 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
* 7527 1
* 7526 7526
* 7526 13504
s 13505
= 13503 13506
imp 13507 89
all 13508
= 304 7526
imp 13510 89
all 13511
imp 13512 89
spec 419 452 1652
= 304 640
imp 13515 89
all 13516
imp 13517 89
imp 317 13518
imp 10421 13519
spec 324 168 1652
spec 13520 267 13521
mp 10417 13522 10452
mp 8986 13523 1652
mp 13513 13514 13524
* 635 762
s 13526
* 13527 5
s 12732
= 13528 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
* 633 17
* 633 9088
* 13537 13538
+ 13539 5
* 9089 13540
= 13541 13495
imp 13542 89
all 13543
imp 13544 89
* 371 7526
* 2379 13546
+ 13547 1
spec 13534 13548 1652
* 7527 13548
* 8149 13547
s 13551
= 13550 13552
spec 13543 13547 1652
= 13541 1
* 7527 13547
+ 13556 13503
* 9089 13539
+ 13558 13494
= 13559 1
+ 13556 13506
* 9088 9088
* 9088 13562
s 13563
+ 13558 13564
= 13565 1
* 585 13547
s 13567
+ 13556 13568
* 8087 13539
s 13570
+ 13558 13571
= 13572 1
+ 7527 585
* 13574 13547
s 13575
+ 9089 8087
* 13577 13539
s 13578
* 1 13539
s 13580
= 13579 13581
= 1 8178
= 8178 1
+ 371 168
* 13585 584
s 13586
+ 633 371
* 13588 591
s 13589
= 13590 1
+ 7526 585
s 13592
= 1 13577
+ 9089 1
+ 9088 1
s 13596
= 13595 13597
spec 11 7526 1652
spec 13598 585 13599
refl 13574
law 13601
subst 13594 13574 13593 13600 13602
= 13590 193
* 13588 1
+ 643 376
= 13605 13606
+ 635 5
* 13608 1
+ 9687 59
= 13609 13610
all 13611
spec 80 371 1652
spec 13612 168 13613
spec 13607 584 13614
refl 13587
law 13616
subst 13604 13586 13592 13615 13617
subst 13591 13593 13574 13603 13618
s 2492
= 8178 13620
+ 371 17
s 13622
= 1 13588
addS 371 17
law 13625
refl 13585
law 13627
subst 13624 13585 13623 13626 13628
= 635 193
+ 633 112
= 1 13631
refl 13622
law 13633
subst 13632 13622 127 1652 13634
refl 633
law 13636
subst 13630 127 13622 13635 13637
subst 11073 13623 13585 13629 13638
refl 8149
law 13640
subst 13621 633 13585 13639 13641
subst 13584 13587 13574 13619 13642
subst 13583 8149 13574 13643 13641
refl 13576
law 13645
subst 13582 13574 8149 13644 13646
+ 13556 13567
s 13648
+ 13558 13570
s 13650
= 13651 193
= 1 13578
* 13577 1
* 9089 1
* 8087 1
+ 13655 13656
= 13654 13657
+ 13527 5
* 13659 1
* 13527 1
+ 13661 59
= 13660 13662
all 13663
spec 80 7527 1652
spec 13664 585 13665
spec 13658 13547 13666
refl 13575
law 13668
subst 13653 13575 13648 13667 13669
refl 13649
law 13671
subst 13652 13648 13575 13670 13672
addS 13556 13567
law 13674
subst 13573 13649 13576 13673 13675
subst 13573 13576 13552 13647 13676
+ 13558 193
= 13565 13678
= 1 13570
= 13570 1
* 168 2379
* 584 13546
* 13682 13683
* 591 13538
* 1 13685
= 13686 13563
* 371 13537
= 1 13688
= 13688 1
* 168 5
* 371 13691
* 371 17
* 633 13693
= 13694 643
refl 13692
law 13696
subst 13695 13691 584 1652 13697
+ 13196 4457
+ 2124 13699
+ 5 13700
= 1 13694
= 13694 1
+ 5 2124
* 5365 13704
* 5421 11511
= 13706 1
+ 13704 13699
+ 11511 1
+ 17 12897
= 13709 13710
spec 10805 2124 10806
spec 13711 13699 13712
* 51 13704
* 112 13704
+ 13714 13715
* 51 11511
* 127 11511
+ 13717 13718
= 13719 1
+ 13704 13715
+ 11511 13718
= 13722 13709
= 13718 1
+ 4457 13196
+ 1 4441
= 12865 13726
spec 15 4457 1652
spec 13727 13196 13728
* 112 2124
+ 148 13730
* 127 2132
+ 146 13732
= 13733 1
+ 4457 13730
+ 4441 13732
= 13736 12865
= 13732 1
* 5 421
* 17 4439
= 13740 70
refl 13739
law 13742
subst 13741 421 2132 11906 13743
* 4457 17
spec 4461 17 4467
* 148 17
* 146 112
= 13748 1030
refl 13747
law 13750
subst 13749 148 4457 4473 13751
= 1 13748
spec 4479 17 4486
subst 13753 13747 13730 13754 13751
subst 13738 13747 13745 13752 13755
subst 13738 13745 13739 13746 13756
subst 13738 13739 13196 13744 13757
refl 13735
law 13759
subst 13737 13730 13196 13758 13760
+ 1 13732
= 13733 13762
refl 13731
law 13764
subst 13763 148 4457 4473 13765
subst 13734 13735 13725 13761 13766
* 127 25
+ 146 1097
= 13768 13769
* 267 8
+ 4480 1191
= 13771 13772
all 13773
spec 74 112 1652
spec 13774 5 13775
spec 13770 2124 13776
subst 13724 13731 13725 13767 13777
subst 13724 13725 13699 13729 13778
refl 13721
law 13780
subst 13723 13715 13699 13779 13781
+ 1 13718
= 13719 13783
= 13717 1
* 51 2124
+ 233 13786
+ 6587 12278
= 13788 1
+ 5 13786
+ 17 12278
= 13791 25
spec 56 2124 1652
refl 13790
law 13794
subst 13792 13786 2124 13793 13795
+ 1 12278
= 13788 13797
refl 13787
law 13799
subst 13798 233 5 12292 13800
subst 13789 13790 13704 13796 13801
spec 12299 2124 12305
subst 13785 13787 13704 13802 13803
refl 13716
law 13805
subst 13784 13714 13704 13804 13806
subst 13720 13721 13708 13782 13807
spec 12399 13704 12400
subst 13707 13716 13708 13808 13809
subst 13707 13708 13701 13713 13810
* 5365 13691
* 5421 13693
= 13813 12397
= 13693 1
* 5363 5
* 5365 17
= 13817 1
+ 233 69
+ 6587 421
= 13820 1
+ 5 69
+ 17 421
= 13823 25
refl 13822
law 13825
subst 13824 69 2124 2128 13826
= 13820 13221
refl 13819
law 13829
subst 13828 233 5 12292 13830
subst 13821 13822 13704 13827 13831
= 12379 12382
spec 11066 17 11067
spec 13833 5 13834
subst 13818 13819 13704 13832 13835
= 13693 1178
refl 13691
law 13838
subst 13837 168 5363 5411 13839
subst 13815 13816 13704 13836 13840
refl 13812
law 13842
subst 13814 13691 13704 13841 13843
* 1 13693
= 13694 13845
subst 13846 371 5365 11880 13697
subst 13703 13812 13705 13844 13847
subst 13703 13705 13701 13811 13848
subst 13702 13692 13701 13849 13697
+ 5 4457
* 5363 13851
+ 17 4441
* 5365 13853
= 13854 1
+ 2124 13196
+ 13851 13856
+ 2132 13294
+ 13853 13858
= 13859 1
+ 4457 13856
+ 5 13861
+ 4441 13858
+ 17 13863
= 13864 25
= 13863 1
+ 2124 13725
+ 4441 13294
+ 2132 13868
= 13869 12897
refl 13867
law 13871
subst 13870 13725 13699 13729 13872
+ 4441 12897
+ 2132 12865
= 13874 13875
+ 869 8
+ 869 1
+ 5 13878
= 13877 13879
all 13880
spec 34 4457 1652
spec 13881 2124 13882
spec 13876 13196 13883
subst 13866 13867 13700 13873 13884
refl 13862
law 13886
subst 13865 13861 13700 13885 13887
+ 13853 1
+ 17 12865
= 13889 13890
spec 10805 4457 10806
spec 13891 13856 13892
subst 13860 13862 13701 13888 13893
* 51 13851
* 17 13851
+ 13895 13896
* 51 13853
* 112 13853
+ 13898 13899
= 13900 1
+ 13851 13896
+ 13853 13899
= 13903 13889
= 13899 1
+ 69 13330
* 112 4441
+ 421 13907
= 13908 1
+ 2124 13330
+ 2132 13907
= 13911 12897
= 13907 1
* 2124 112
spec 12964 112 12965
* 421 127
= 13916 1704
refl 13340
law 13918
subst 13917 69 2124 2128 13919
= 1 13916
spec 13238 112 13239
subst 13921 13340 13330 13922 13919
subst 13913 13340 13914 13920 13923
subst 13913 13914 13196 13915 13924
refl 13910
law 13926
subst 13912 13330 13196 13925 13927
+ 1 13907
= 13908 13929
refl 13906
law 13931
subst 13930 69 2124 2128 13932
subst 13909 13910 13856 13928 13933
* 112 25
+ 421 326
= 13935 13936
spec 11719 5 11720
spec 13937 4457 13938
subst 13905 13906 13856 13934 13939
refl 13902
law 13941
subst 13904 13896 13856 13940 13942
+ 1 13899
= 13900 13944
= 13898 1
+ 233 13000
* 51 4441
+ 6587 13948
= 13949 1
+ 5 13000
+ 17 13948
= 13952 25
spec 56 4457 1652
refl 13951
law 13955
subst 13953 13000 4457 13954 13956
+ 1 13948
= 13949 13958
refl 13947
law 13960
subst 13959 233 5 12292 13961
subst 13950 13951 13851 13957 13962
spec 12299 4457 12305
subst 13946 13947 13851 13963 13964
refl 13897
law 13966
subst 13945 13895 13851 13965 13967
subst 13901 13902 13857 13943 13968
spec 13833 13851 13834
subst 13855 13897 13857 13969 13970
subst 13855 13857 13701 13894 13971
* 5363 2379
* 5365 13537
= 13974 12379
= 13537 1
* 5365 5
* 5421 17
= 13978 1
+ 233 148
+ 6587 146
= 13981 1
+ 5 148
+ 17 146
= 13984 25
refl 13983
law 13986
subst 13985 148 4457 4473 13987
+ 1 146
= 13981 13989
refl 13980
law 13991
subst 13990 233 5 12292 13992
subst 13982 13983 13851 13988 13993
spec 12399 5 12400
subst 13979 13980 13851 13994 13995
= 13537 1178
refl 2379
law 13998
subst 13997 371 5365 11880 13999
subst 13976 13977 13851 13996 14000
refl 13973
law 14002
subst 13975 2379 13851 14001 14003
* 1 13537
= 13688 14005
refl 13682
law 14007
subst 14006 168 5363 5411 14008
subst 13690 13973 13852 14004 14009
subst 13690 13852 13701 13972 14010
subst 13690 13701 13692 13850 14011
subst 13690 13692 7526 13698 14012
subst 13689 13682 7526 14013 14008
* 9088 1
= 14015 13563
= 1 13685
= 13685 1
* 584 371
* 14019 7526
* 591 633
* 14021 9088
* 1 9088
= 14022 14023
= 1717 2492
spec 66 584 1652
spec 14025 371 14026
refl 14020
law 14028
subst 14024 14019 7526 14027 14029
= 1 14022
* 14021 1
* 591 643
= 14032 14033
* 762 5
* 14035 1
* 762 59
= 14036 14037
all 14038
spec 86 584 1652
spec 14039 371 14040
spec 14034 7526 14041
subst 14031 14020 13683 14042 14029
subst 14018 14020 13504 14030 14043
refl 13683
law 14045
subst 14017 13683 13504 14044 14046
refl 13505
law 14048
subst 14016 13504 13683 14047 14049
subst 13687 7526 13682 14014 14050
* 13537 1
* 8087 14052
* 13688 1717
= 14053 14054
* 8133 59
* 640 1807
= 14056 14057
all 14058
* 6501 59
* 1003 70
= 14060 14061
all 14062
all 14063
spec 427 168 1652
spec 14064 584 14065
spec 14059 2379 14066
spec 14055 13546 14067
subst 13681 13684 13505 14051 14068
refl 13567
law 14070
subst 13680 13567 13505 14069 14071
refl 13561
law 14073
subst 13679 13505 13567 14072 14074
subst 13566 13569 13552 13677 14075
+ 13558 1
= 13559 14077
refl 13557
law 14079
subst 14078 13503 13506 1652 14080
subst 13560 13561 13552 14076 14081
+ 13539 1
* 9089 14083
+ 13558 13655
= 14084 14085
* 13527 8
+ 13528 13661
= 14087 14088
all 14089
spec 74 7527 1652
spec 14090 13547 14091
spec 14086 1 14092
subst 13555 13557 13552 14082 14093
mp 13553 13554 14094
intro 14095
mp 13545 13549 14096
intro 14097
mp 13536 1652 14098
intro 14099
gen 14100
mp 13509 13525 14101
intro 14102
dne 14103
mp 13502 1652 14104
intro 14105
gen 14106
mp 13398 13493 14107
intro 14108
dne 14109
mp 13395 1652 14110
intro 14111
gen 14112
mp 450 1652 14113
intro 14114
dne 14115
intro 14116
intro 14117
intro 14118
intro 14119
gen 14120
gen 14121
gen 14122
gen 14123
mp 473 13385 14124
intro 14125
* 4439 69
= 14127 1
* 112 83
* 112 69
* 127 14130
= 14131 1
* 112 11818
* 146 148
= 1 14134
spec 4479 70 4486
refl 423
law 14137
subst 14135 423 14133 14136 14138
= 14131 1097
= 14130 1
* 17 148
= 1 14142
= 14142 1
= 14142 70
refl 11818
law 14146
subst 14145 70 1178 12950 14147
subst 14144 13328 13192 13349 14148
subst 14143 11818 13192 14149 14147
* 17 64
= 13730 1
* 1 69
= 13739 59
refl 14153
law 14155
subst 14154 69 2124 2128 14156
* 1178 5
spec 12944 5 12945
* 70 5
= 13747 1178
refl 14160
law 14162
subst 14161 70 1178 12950 14163
= 1 13747
spec 4464 5 12955
subst 14165 14160 14151 14166 14163
subst 14152 14160 14158 14164 14167
subst 14152 14158 14153 14159 14168
subst 14152 14153 13192 14157 14169
= 14130 326
refl 83
law 14172
subst 14171 59 64 12925 14173
subst 14141 14151 13192 14170 14174
subst 14141 13192 11818 14150 14175
refl 14129
law 14177
subst 14140 83 11818 14176 14178
subst 14132 14133 423 14139 14179
spec 12214 59 12215
subst 14128 14129 423 14180 14181
gen 14182
gen 14183
gen 14184
gen 14185
mp 428 14126 14186
intro 14187
spec 410 1 1652
mp 317 14189 1652
* 168 1
* 17 12831
s 14192
= 14191 14193
imp 14194 89
all 14195
imp 14196 89
s 59
* 6 14198
= 14199 414
spec 14195 14198 1652
s 64
* 193 14202
* 1 1
* 1 14204
s 14205
= 14203 14206
subst 3295 5 193 1652 3378
* 6 5
s 14209
* 7767 14210
= 14211 1
+ 14204 14205
+ 14204 14213
+ 14204 14214
+ 1 14215
+ 1 14216
+ 1 14217
+ 51 14218
+ 51 14219
* 193 193
* 193 14221
s 14222
* 6 6
* 6 14224
s 14225
= 1 14226
= 14226 1
+ 14219 51
+ 412 413
+ 412 14230
+ 412 14231
+ 5 14232
+ 5 14233
+ 5 14234
+ 51 14235
+ 14236 51
= 14237 1
+ 14218 51
+ 51 14239
+ 14235 51
+ 51 14241
= 14242 304
= 14241 1
+ 51 14217
+ 1 14245
spec 12335 14217 12337
+ 14217 51
+ 1 14248
+ 14234 51
+ 5 14250
= 14251 8
= 14250 1
+ 51 14216
+ 1 14254
spec 12335 14216 12337
+ 14216 51
+ 1 14257
+ 14233 51
+ 5 14259
= 14260 8
= 14259 1
+ 51 14215
+ 1 14263
spec 12335 14215 12337
+ 14215 51
+ 1 14266
+ 14232 51
+ 5 14268
= 14269 8
= 14268 1
+ 51 14214
+ 14204 14272
+ 412 304
+ 412 1
+ 51 14275
= 14274 14276
+ 12831 8
+ 12831 1
+ 5 14279
= 14278 14280
all 14281
spec 34 14204 1652
spec 14282 51 14283
spec 14277 14214 14284
+ 14214 51
+ 14204 14286
+ 14231 51
+ 412 14288
= 14289 14275
= 14288 1
+ 51 14213
+ 14204 14292
spec 14277 14213 14284
+ 14213 51
+ 14204 14295
+ 14230 51
+ 412 14297
= 14298 14275
= 14297 1
+ 51 14205
+ 14204 14301
spec 14277 14205 14284
+ 14205 51
+ 14204 14304
+ 413 51
+ 412 14306
= 14307 14275
+ 413 1
+ 1 413
= 14309 14310
spec 15 14205 1652
spec 14311 51 14312
refl 14305
law 14314
subst 14308 14304 14301 14313 14315
+ 14230 1
+ 412 14309
= 14317 14318
+ 12831 5
+ 14320 1
= 14321 14278
all 14322
spec 23 14204 1652
spec 14323 14205 14324
spec 14319 51 14325
subst 14300 14305 14302 14316 14326
subst 14300 14302 14292 14303 14327
refl 14296
law 14329
subst 14299 14295 14292 14328 14330
+ 14231 1
+ 412 14317
= 14332 14333
spec 14323 14213 14324
spec 14334 51 14335
subst 14291 14296 14293 14331 14336
subst 14291 14293 14272 14294 14337
refl 14287
law 14339
subst 14290 14286 14272 14338 14340
+ 14232 1
+ 412 14332
= 14342 14343
spec 14323 14214 14324
spec 14344 51 14345
subst 14271 14287 14273 14341 14346
subst 14271 14273 14263 14285 14347
refl 14267
law 14349
subst 14270 14266 14263 14348 14350
+ 14233 1
+ 5 14342
= 14352 14353
spec 22 14215 10847
spec 14354 51 14355
subst 14262 14267 14264 14351 14356
subst 14262 14264 14254 14265 14357
refl 14258
law 14359
subst 14261 14257 14254 14358 14360
+ 14234 1
+ 5 14352
= 14362 14363
spec 22 14216 10847
spec 14364 51 14365
subst 14253 14258 14255 14361 14366
subst 14253 14255 14245 14256 14367
refl 14249
law 14369
subst 14252 14248 14245 14368 14370
+ 14235 1
+ 5 14362
= 14372 14373
spec 22 14217 10847
spec 14374 51 14375
subst 14244 14249 14246 14371 14376
subst 14244 14246 14219 14247 14377
refl 14240
law 14379
subst 14243 14239 14219 14378 14380
+ 14236 1
+ 51 14372
= 14382 14383
spec 12880 14218 12881
spec 14384 51 14385
subst 14238 14240 14220 14381 14386
s 14219
= 1 14237
+ 14219 0
s 14390
+ 14236 0
s 14392
= 14393 193
add0 14219
law 14395
refl 14391
law 14397
subst 14394 14390 14219 14396 14398
addS 14219 0
law 14400
subst 14238 14391 14388 14399 14401
refl 14229
law 14403
subst 14389 14229 14388 14402 14404
= 14226 193
= 14225 1
+ 1 14204
+ 1 14408
+ 51 14409
* 304 14410
+ 5 412
+ 5 14412
+ 51 14413
* 11062 14414
= 14415 1
+ 1 14214
+ 14410 14417
+ 5 14231
+ 14414 14419
= 14420 1
+ 14409 14417
+ 51 14422
+ 14413 14419
+ 51 14424
= 14425 304
= 14424 1
+ 14408 14417
+ 1 14428
+ 14412 14419
+ 5 14430
= 14431 8
= 14430 1
+ 14204 14417
+ 1 14434
+ 412 14419
+ 5 14436
= 14437 8
+ 412 8
+ 5 14275
= 14439 14440
spec 14282 1 14283
spec 14441 14214 14442
refl 14435
law 14444
subst 14438 14434 14216 14443 14445
+ 14412 1
= 14447 14440
spec 22 14204 10847
spec 14448 14417 14449
subst 14433 14435 14217 14446 14450
refl 14429
law 14452
subst 14432 14428 14217 14451 14453
+ 14413 1
+ 5 14447
= 14455 14456
spec 22 14408 10847
spec 14457 14417 14458
subst 14427 14429 14218 14454 14459
refl 14423
law 14461
subst 14426 14422 14218 14460 14462
+ 14414 1
+ 51 14455
= 14464 14465
spec 12880 14409 12881
spec 14466 14417 14467
subst 14421 14423 14219 14463 14468
* 51 14410
* 1 14410
+ 14470 14471
* 51 14414
* 5 14414
+ 14473 14474
= 14475 1
+ 14410 14471
+ 14414 14474
= 14478 14464
= 14474 1
* 1 14409
+ 52 14481
* 5 14413
+ 10898 14483
= 14484 1
+ 1 14481
+ 5 14483
= 14487 8
= 14483 1
* 1 14408
+ 14204 14490
* 5 14412
+ 412 14492
= 14493 14275
* 5 8
+ 412 59
= 14495 14496
spec 73 1 10951
spec 14497 14204 14498
refl 14491
law 14500
subst 14494 14490 14213 14499 14501
spec 14497 14408 14498
subst 14489 14491 14214 14502 14503
refl 14486
law 14505
subst 14488 14481 14214 14504 14506
+ 1 14483
= 14484 14508
refl 14482
law 14510
subst 14509 52 1 10959 14511
subst 14485 14486 14417 14507 14512
spec 10966 14409 10967
subst 14480 14482 14417 14513 14514
refl 14477
law 14516
subst 14479 14471 14417 14515 14517
+ 1 14474
= 14475 14519
= 14473 1
* 51 14409
+ 12997 14522
* 51 14413
+ 12997 14524
= 14525 1
+ 51 14522
+ 51 14524
= 14528 304
= 14524 1
* 51 14408
+ 55 14531
* 51 14412
+ 233 14533
= 14534 1
+ 1 14531
+ 5 14533
= 14537 8
= 14533 1
* 51 14204
+ 55 14540
* 51 412
+ 233 14542
= 14543 1
+ 1 14540
+ 5 14542
= 14546 8
spec 56 14204 1652
refl 14545
law 14549
subst 14547 14540 14204 14548 14550
+ 1 14542
= 14543 14552
refl 14541
law 14554
subst 14553 55 1 11437 14555
subst 14544 14545 14408 14551 14556
spec 12303 1 12304
spec 12302 14204 14558
subst 14539 14541 14408 14557 14559
refl 14536
law 14561
subst 14538 14531 14408 14560 14562
+ 1 14533
= 14534 14564
refl 14532
law 14566
subst 14565 55 1 11437 14567
subst 14535 14536 14409 14563 14568
spec 12302 14408 14558
subst 14530 14532 14409 14569 14570
refl 14527
law 14572
subst 14529 14522 14409 14571 14573
+ 1 14524
= 14525 14575
refl 14523
law 14577
subst 14576 12997 51 13012 14578
subst 14526 14527 14410 14574 14579
spec 13019 14409 13020
subst 14521 14523 14410 14580 14581
refl 14472
law 14583
subst 14520 14470 14410 14582 14584
subst 14476 14477 14418 14518 14585
spec 11066 1 11067
spec 11065 14410 14587
subst 14416 14472 14418 14586 14588
subst 14416 14418 14219 14469 14589
* 304 14221
* 11062 14224
= 14592 11063
= 14224 1
* 304 304
* 11062 11062
= 14596 1
+ 304 14408
spec 12879 14408 13459
* 1 304
+ 13017 14600
* 51 11062
* 5 11062
+ 14602 14603
= 14604 1
+ 304 14600
+ 11062 14603
= 14607 12878
= 14603 1
+ 52 14204
+ 10898 412
+ 1 412
= 14611 14612
refl 14610
law 14614
subst 14613 52 1 10959 14615
spec 10966 1 10967
subst 14609 14610 14408 14616 14617
refl 14606
law 14619
subst 14608 14600 14408 14618 14620
+ 1 14603
= 14604 14622
= 14602 1
+ 12997 233
= 14625 1
+ 51 55
+ 51 233
= 14628 304
refl 14627
law 14630
subst 14629 55 1 11437 14631
+ 1 233
= 14625 14633
refl 13018
law 14635
subst 14634 12997 51 13012 14636
subst 14626 14627 304 14632 14637
spec 13019 1 13020
subst 14624 13018 304 14638 14639
refl 14601
law 14641
subst 14623 13017 304 14640 14642
subst 14605 14606 14598 14621 14643
spec 11065 304 14587
subst 14597 14601 14598 14644 14645
subst 14597 14598 14410 14599 14646
* 304 193
* 11062 6
= 14649 11063
refl 14648
law 14651
subst 14650 193 304 13482 14652
* 1 6
= 14224 14654
refl 14221
law 14656
subst 14655 193 304 13482 14657
subst 14594 14648 14595 14653 14658
subst 14594 14595 14410 14647 14659
refl 14591
law 14661
subst 14593 14221 14410 14660 14662
* 1 14224
= 14225 14664
refl 14222
law 14666
subst 14665 193 304 13482 14667
subst 14407 14591 14411 14663 14668
subst 14407 14411 14219 14590 14669
refl 14223
law 14671
subst 14406 14222 14219 14670 14672
subst 14228 14388 14229 14405 14673
subst 14228 14229 14220 14387 14674
subst 14227 14223 14220 14675 14672
+ 51 304
+ 51 14408
* 14677 14678
+ 51 11062
+ 51 14412
* 14680 14681
= 14682 1
+ 1 14417
+ 51 14684
+ 14678 14685
+ 5 14419
+ 51 14687
+ 14681 14688
= 14689 1
+ 14408 14685
+ 51 14691
+ 14412 14688
+ 51 14693
= 14694 304
= 14693 1
+ 14204 14685
+ 1 14697
+ 412 14688
+ 5 14699
= 14700 8
= 14699 1
+ 14204 14684
+ 51 14703
+ 412 14687
+ 51 14705
= 14706 304
= 14705 1
spec 14441 14417 14442
subst 14708 14435 14217 14446 14709
refl 14704
law 14711
subst 14707 14703 14217 14710 14712
spec 14277 14684 14284
subst 14702 14704 14245 14713 14714
refl 14698
law 14716
subst 14701 14697 14245 14715 14717
spec 14448 14685 14449
subst 14696 14698 14246 14718 14719
subst 14696 14246 14219 14247 14720
refl 14692
law 14722
subst 14695 14691 14219 14721 14723
+ 14681 1
+ 51 14447
= 14725 14726
spec 12880 14408 12881
spec 14727 14685 14728
subst 14690 14692 14220 14724 14729
* 51 14678
* 304 14678
+ 14731 14732
* 51 14681
* 11062 14681
+ 14734 14735
= 14736 1
+ 14678 14732
+ 14681 14735
= 14739 14725
= 14735 1
+ 1 14213
+ 14678 14742
+ 5 14230
+ 14681 14744
= 14745 1
+ 14408 14742
+ 51 14747
+ 14412 14744
+ 51 14749
= 14750 304
= 14749 1
+ 14204 14742
+ 1 14753
+ 412 14744
+ 5 14755
= 14756 8
spec 14441 14213 14442
refl 14754
law 14759
subst 14757 14753 14417 14758 14760
spec 14448 14742 14449
subst 14752 14754 14684 14761 14762
refl 14748
law 14764
subst 14751 14747 14684 14763 14765
spec 14727 14742 14728
subst 14746 14748 14685 14766 14767
* 1 14678
+ 14731 14769
* 5 14681
+ 14734 14771
= 14772 1
+ 14678 14769
+ 14681 14771
= 14775 14725
= 14771 1
+ 52 14490
+ 10898 14492
= 14779 1
+ 1 14490
+ 5 14492
= 14782 8
refl 14781
law 14784
subst 14783 14490 14213 14499 14785
+ 1 14492
= 14779 14787
refl 14778
law 14789
subst 14788 52 1 10959 14790
subst 14780 14781 14742 14786 14791
spec 10966 14408 10967
subst 14777 14778 14742 14792 14793
refl 14774
law 14795
subst 14776 14769 14742 14794 14796
+ 1 14771
= 14772 14798
= 14734 1
+ 12997 14531
+ 12997 14533
= 14802 1
+ 51 14531
+ 51 14533
= 14805 304
refl 14804
law 14807
subst 14806 14531 14408 14560 14808
= 14802 14564
refl 14801
law 14811
subst 14810 12997 51 13012 14812
subst 14803 14804 14678 14809 14813
spec 13019 14408 13020
subst 14800 14801 14678 14814 14815
refl 14770
law 14817
subst 14799 14731 14678 14816 14818
subst 14773 14774 14743 14797 14819
spec 11065 14678 14587
subst 14741 14770 14743 14820 14821
subst 14741 14743 14685 14768 14822
refl 14738
law 14824
subst 14740 14732 14685 14823 14825
+ 1 14735
= 14736 14827
refl 14733
law 14829
subst 14828 14731 14678 14816 14830
subst 14737 14738 14686 14826 14831
* 14680 1
+ 55 11063
= 14833 14834
spec 11066 304 11067
spec 14835 14678 14836
subst 14683 14733 14686 14832 14837
subst 14683 14686 14220 14730 14838
* 193 1
s 14840
* 14677 14841
* 14680 14210
= 14843 14833
= 14210 1
+ 14408 51
+ 14412 51
= 14847 1
+ 51 14204
+ 1 14849
spec 12335 14204 12337
+ 14204 51
+ 1 14852
+ 412 51
+ 5 14854
= 14855 8
= 14275 14612
spec 15 14204 1652
spec 14857 51 14858
refl 14853
law 14860
subst 14856 14852 14849 14859 14861
spec 14448 51 14449
subst 14848 14853 14850 14862 14863
subst 14848 14850 14678 14851 14864
s 14408
= 1 14847
+ 14408 0
s 14868
+ 14412 0
s 14870
= 14871 193
add0 14408
law 14873
refl 14869
law 14875
subst 14872 14868 14408 14874 14876
addS 14408 0
law 14878
subst 14848 14869 14866 14877 14879
refl 14846
law 14881
subst 14867 14846 14866 14880 14882
= 14210 193
= 14209 1
* 304 1
* 11062 5
= 14887 1
+ 55 14204
+ 233 412
= 14890 14612
refl 14889
law 14892
subst 14891 55 1 11437 14893
spec 11065 1 14587
subst 14888 14889 14408 14894 14895
= 14209 64
refl 14840
law 14898
subst 14897 193 304 13482 14899
subst 14885 14886 14408 14896 14900
refl 14841
law 14902
subst 14884 14840 14408 14901 14903
subst 14845 14866 14846 14883 14904
subst 14845 14846 14678 14865 14905
refl 14842
law 14907
subst 14844 14841 14678 14906 14908
* 1 14210
= 14211 14910
s 193
= 7767 1
+ 304 51
+ 11062 51
= 14915 1
+ 51 13463
+ 51 13434
= 14918 304
refl 14917
law 14920
subst 14919 13463 304 13465 14921
spec 12879 51 13459
subst 14916 14917 14677 14922 14923
s 304
= 1 14915
+ 304 0
s 14927
+ 11062 0
s 14929
= 14930 193
add0 304
law 14932
refl 14928
law 14934
subst 14931 14927 304 14933 14935
addS 304 0
law 14937
subst 14916 14928 14925 14936 14938
refl 14914
law 14940
subst 14926 14914 14925 14939 14941
= 7767 193
refl 14912
law 14944
subst 14943 193 304 13482 14945
subst 14913 14925 14914 14942 14946
subst 14913 14914 14677 14924 14947
* 14912 14841
refl 14949
law 14950
subst 14911 14912 14677 14948 14951
subst 14212 14842 14679 14909 14952
subst 14212 14679 14220 14839 14953
subst 14212 14220 14223 14676 14954
subst 14207 193 5 14208 14955
mp 14200 14201 14956
intro 14957
mp 14197 1652 14958
intro 14959
gen 14960
mp 196 14190 14961
intro 14962
dne 14963
intro 14964
gen 14965
mp 420 14188 14966
intro 14967
mp 317 1660 1652
mp 1656 14969 2097
intro 14970
mp 192 1655 14971
intro 14972
gen 14973
mp 411 14968 14974
intro 14975
imp 398 89
all 14977
= 9482 17
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 688 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
* 193 5
spec 388 14989 1652
spec 14988 17 14990
imp 696 89
all 14992
imp 14993 89
spec 14992 1 1652
imp 9489 696
* 453 1
+ 14997 5
= 14998 584
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 7251 15003
imp 15004 89
imp 15005 7260
all 15006
= 391 591
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 257 15012
imp 15013 89
= 591 259
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 257 15019
imp 15020 89
imp 15014 15021
all 15022
all 15023
spec 402 112 1652
spec 15024 17 15025
spec 15007 5 15026
spec 14996 1 15027
mp 398 15028 1652
mp 266 14995 15029
intro 15030
mp 14994 1652 15031
intro 15032
gen 15033
mp 14978 14991 15034
intro 15035
dne 15036
gen 15037
gen 15038
gen 15039
mp 409 14976 15040
intro 15041
mp 397 1652 9628
intro 15043
dne 15044
mp 257 1652 15045
mp 395 1652 1652
intro 15047
intro 15048
mp 397 1652 15049
intro 15050
dne 15051
spec 536 1 1652
= 1 9641
subst 15054 391 127 1652 9649
subst 3817 391 259 9650 15055
mp 260 15053 15056
intro 15057
mp 538 1652 15058
intro 15059
gen 15060
mp 394 15052 15061
intro 15062
dne 15063
mp 263 15046 15064
intro 15065
intro 15066
gen 15067
gen 15068
gen 15069
gen 15070
mp 403 15042 15071
intro 15072
= 377 168
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 375 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 387 15083
all 15084
= 7 168
imp 15086 89
all 15087
imp 15088 89
+ 14191 5
= 15090 0
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 15089 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
ind 387
+ 58 0
= 15102 0
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 308 15107
imp 15108 89
spec 15098 0 1652
mp 308 1652 13400
* 193 0
+ 15112 0
= 15113 0
spec 15104 0 1652
* 6 0
+ 15116 0
= 15117 1
mul0 193
law 15119
add0 15112
law 15121
subst 15118 15112 0 15120 15122
mp 15114 15115 15123
intro 15124
mp 15106 15111 15125
intro 15126
mp 15109 15110 15127
intro 15128
mp 15100 15101 15129
+ 643 5
= 15131 371
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 12503 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
mp 381 1652 1652
intro 15142
intro 15143
mp 383 1652 15144
intro 15145
dne 15146
+ 9687 5
= 15148 633
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 12590 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
= 6 371
imp 15159 89
= 7465 633
imp 15161 89
all 15162
imp 15163 89
+ 643 168
= 15165 371
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 15164 15170
imp 15171 89
spec 15156 6 1652
imp 13433 89
= 7470 5
imp 15175 89
all 15176
imp 15177 89
imp 15174 15178
imp 6698 15179
spec 210 6 1652
spec 15180 371 15181
mp 8815 15182 1652
mp 15160 15183 1652
mp 15164 1652 15184
+ 376 6
= 15186 168
spec 15167 1 1652
+ 640 168
= 15189 1
s 377
s 9671
= 15192 193
refl 15191
law 15194
subst 15193 377 17 1652 15195
addS 376 5
law 15197
subst 15190 15191 168 15196 15198
mp 15187 15188 15199
intro 15200
mp 15169 15185 15201
intro 15202
mp 15172 15173 15203
intro 15204
mp 15158 1652 15205
intro 15206
+ 643 0
= 15208 371
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 10421 15213
imp 15214 89
spec 15156 0 1652
spec 308 112 1652
mp 10421 1652 15217
* 371 193
+ 15219 0
= 15220 168
spec 15210 193 1652
+ 10114 0
= 15223 1
+ 376 371
= 9955 1
+ 64 1
+ 64 168
= 15227 15228
= 1 633
= 1 168
refl 6
law 15232
subst 15231 6 371 1652 15233
refl 371
law 15235
subst 15230 371 6 15234 15236
+ 58 6
refl 15238
law 15239
subst 15229 6 371 15237 15240
subst 15226 15186 168 15199 15241
mulS 371 1
law 15243
add0 15219
law 15245
subst 15224 15219 15225 15244 15246
subst 15224 15225 168 15242 15247
mp 15221 15222 15248
intro 15249
mp 15212 15218 15250
intro 15251
mp 15215 15216 15252
intro 15253
mp 15158 1652 15254
intro 15255
mp 15160 15207 15256
intro 15257
dne 15258
mp 15158 1652 15259
intro 15260
gen 15261
mp 380 15147 15262
intro 15263
dne 15264
intro 15265
mp 383 1652 9845
intro 15267
dne 15268
mp 375 15266 15269
mp 15141 1652 15270
intro 15271
gen 15272
mp 386 1652 15273
intro 15274
dne 15275
intro 15276
gen 15277
mp 15085 15130 15278
gen 15279
mp 389 15073 15280
intro 15281
= 8 371
imp 15283 89
all 15284
imp 15285 89
imp 15286 356
imp 317 15287
all 15288
imp 15289 360
imp 15290 89
imp 15291 89
imp 317 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 368 15297
all 15298
imp 216 89
all 15300
imp 15301 89
imp 15302 356
imp 317 15303
all 15304
imp 15305 200
imp 15306 89
imp 15307 89
imp 317 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
ind 368
= 59 168
imp 15315 89
all 15316
imp 15317 89
imp 15302 15318
imp 317 15319
all 15320
imp 102 89
imp 15321 15322
imp 15323 89
imp 15324 89
imp 308 15325
imp 15326 89
spec 15311 193 1652
= 304 0
imp 15329 89
all 15330
imp 15331 89
spec 181 0 1652
imp 108 317
imp 313 15334
all 15335
spec 125 51 1652
spec 15336 1 15337
spec 15335 0 15338
mp 317 15339 1652
mp 15302 15340 1652
mp 15332 15333 15341
intro 15342
dne 15343
intro 15344
intro 15345
gen 15346
mp 15321 1652 15347
mp 102 15348 9464
intro 15349
mp 15324 15111 15350
intro 15351
mp 15327 15328 15352
intro 15353
mp 15313 15314 15354
= 8 633
imp 15356 89
all 15357
imp 15358 89
imp 15359 356
imp 317 15360
all 15361
imp 707 89
imp 15362 15363
imp 15364 89
imp 15365 89
imp 317 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
* 5 168
= 304 15372
imp 15373 89
all 15374
imp 15375 89
* 17 371
= 59 15377
imp 15378 89
all 15379
imp 15380 89
imp 15286 15381
imp 317 15382
all 15383
= 113 15372
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 15384 15389
imp 15390 89
imp 15391 89
imp 15376 15392
imp 15393 89
spec 15369 14654 1652
= 304 168
imp 15396 89
all 15397
imp 15398 89
spec 323 6 6464
mp 317 15400 1652
spec 308 5 1652
mp 15399 15401 15402
mp 15376 1652 15403
imp 15231 89
= 70 112
imp 15406 89
all 15407
imp 15408 89
= 70 148
imp 15410 89
all 15411
imp 15412 89
imp 15409 15413
spec 337 1 1652
spec 336 5 15415
spec 15414 168 15416
imp 436 488
imp 317 15418
spec 15419 1 1652
mp 317 15420 1652
spec 339 17 12713
spec 209 168 10211
mp 15286 15423 1652
mp 15405 15424 1652
mp 375 15422 15425
mp 352 15421 15426
mp 356 15417 15427
mp 15381 1652 15428
intro 15429
= 64 15372
spec 15379 5 1652
= 1178 15377
subst 2094 1 168 1652 2096
* 1 371
= 376 15435
spec 66 168 1652
spec 15436 5 15437
subst 15433 168 1 15434 15438
mp 15431 15432 15439
intro 15440
mp 15381 1652 15441
intro 15442
mp 15405 15430 15443
intro 15444
dne 15445
intro 15446
intro 15447
gen 15448
mp 15384 1652 15449
= 8 15372
imp 15451 89
all 15452
imp 15453 89
spec 8604 1 8605
spec 10366 14654 15455
mp 121 15456 1652
spec 347 1 1652
spec 346 6 15458
mp 15399 15459 15402
mp 15454 15457 15460
mp 15388 15450 15461
intro 15462
mp 15391 15404 15463
intro 15464
mp 15394 15395 15465
intro 15466
intro 15467
mp 121 1652 1652
intro 15469
intro 15470
mp 361 1652 15471
intro 15472
dne 15473
mp 121 15468 15474
intro 15475
mp 359 1652 1652
intro 15477
intro 15478
mp 361 1652 15479
intro 15480
dne 15481
mp 359 15476 15482
intro 15483
mp 362 1652 1652
intro 15485
intro 15486
mp 364 1652 15487
intro 15488
dne 15489
mp 362 15484 15490
intro 15491
mp 364 1652 8772
intro 15493
dne 15494
mp 317 15492 15495
intro 15496
mp 365 15497 1652
mp 15371 1652 15498
intro 15499
gen 15500
mp 367 1652 15501
intro 15502
dne 15503
intro 15504
gen 15505
mp 15299 15355 15506
gen 15507
mp 370 15282 15508
intro 15509
+ 10901 1
= 15511 69
imp 15512 89
all 15513
imp 15514 89
= 25 10901
imp 15516 89
all 15517
imp 15518 89
= 113 11706
imp 15520 89
all 15521
imp 15522 89
+ 11706 1
= 15524 5
imp 15525 89
all 15526
imp 15527 89
imp 15528 121
imp 15523 15529
spec 10367 10898 10368
spec 15530 59 15531
= 5 10898
spec 10218 10898 10219
= 1 10901
refl 10898
law 15536
subst 15535 10898 5 5101 15537
mp 15533 15534 15538
mp 15519 15532 15539
= 15524 148
imp 15541 89
all 15542
imp 15543 89
imp 317 15544
imp 12525 15545
= 147 3806
imp 15547 89
all 15548
imp 15549 89
imp 108 15550
imp 10413 15551
all 15552
+ 2118 1
= 15554 148
imp 15555 89
all 15556
imp 15557 89
imp 108 15558
imp 2971 15559
all 15560
all 15561
spec 157 5 1652
spec 15562 5 15563
spec 15553 51 15564
spec 15546 1 15565
mp 8807 15566 8809
mp 317 15567 1652
mp 15515 15540 15568
intro 15569
gen 15570
gen 15571
mp 348 15510 15572
intro 15573
+ 5391 1
= 15575 13434
imp 15576 89
all 15577
imp 15578 89
= 5446 18
imp 15580 89
all 15581
imp 15582 89
imp 15583 1432
all 15584
spec 166 5 1652
spec 15585 1 15586
spec 164 51 15587
= 169 13434
imp 15589 89
all 15590
imp 15591 89
= 15575 168
imp 15593 89
all 15594
imp 15595 89
+ 5396 1
= 15597 371
imp 15598 89
all 15599
imp 15600 89
= 15597 5
imp 15602 89
all 15603
imp 15604 89
imp 6698 15605
imp 15601 15606
+ 5433 1
= 15608 17
imp 15609 89
all 15610
imp 15611 89
= 15608 5
imp 15613 89
all 15614
imp 15615 89
imp 108 15616
imp 15612 15617
all 15618
spec 125 13434 1652
spec 15619 6 15620
spec 15607 13463 15621
= 13434 6
imp 13437 15605
spec 110 13434 1652
spec 15624 6 15625
subst 15231 6 11062 13452 15233
subst 13437 11062 6 15627 13435
mp 15623 15626 15628
mp 15596 15622 15629
= 7 13434
imp 15631 89
all 15632
imp 15633 89
= 737 168
imp 15635 89
all 15636
imp 15637 89
imp 186 6698
imp 15638 15639
spec 6711 193 6712
spec 15640 13463 15641
mp 173 15642 1652
= 193 13463
imp 13462 186
spec 110 193 1652
spec 15645 13463 15646
subst 13466 13463 304 13465 13480
subst 13462 304 13463 15648 13482
mp 15644 15647 15649
mp 15634 15643 15650
mp 15592 15630 15651
mp 15579 15588 15652
intro 15653
gen 15654
gen 15655
mp 341 15574 15656
intro 15657
= 1097 421
imp 15659 89
all 15660
imp 15661 89
* 112 64
= 15663 69
spec 15660 64 1652
* 127 2124
= 15666 1
* 326 5
* 3806 17
= 15669 1178
refl 15668
law 15671
subst 15670 326 17 1652 15672
= 1 15669
spec 5313 5 5314
subst 15674 15668 15663 15675 15672
subst 15667 15668 69 15673 15676
mp 15664 15665 15677
intro 15678
mp 15662 1652 15679
intro 15680
gen 15681
mp 329 1652 15682
intro 15683
dne 15684
intro 15685
gen 15686
gen 15687
gen 15688
mp 338 15658 15689
intro 15690
+ 12997 1
= 15692 69
imp 15693 89
all 15694
imp 15695 89
= 304 12997
imp 15697 89
all 15698
imp 15699 89
= 15692 5
imp 15701 89
all 15702
imp 15703 89
imp 15704 317
imp 15700 15705
spec 15336 12997 15337
spec 15706 59 15707
= 51 12997
= 51 1
imp 15710 317
spec 110 51 1652
spec 15711 12997 15712
= 1 12997
refl 12997
law 15715
subst 15714 12997 51 13012 15716
mp 15709 15713 15717
mp 15700 15708 15718
= 15692 148
imp 15720 89
all 15721
imp 15722 89
imp 317 15723
imp 565 15724
= 10432 3806
imp 15726 89
all 15727
imp 15728 89
imp 108 15729
imp 432 15730
all 15731
spec 10447 5 10448
spec 15732 51 15733
spec 15725 1 15734
mp 313 15735 1652
mp 317 15736 1652
mp 15696 15719 15737
intro 15738
intro 15739
gen 15740
gen 15741
mp 325 15691 15742
intro 15743
imp 97 308
spec 175 0 1652
spec 15745 1 15746
mp 97 15747 12485
gen 15748
mp 309 15744 15749
intro 15750
= 51 240
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
imp 238 15756
imp 15757 89
= 51 259
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 257 15763
imp 15764 89
s 2120
+ 15766 1
= 15767 273
imp 15768 89
all 15769
imp 15770 89
+ 278 2120
= 51 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15771 15777
imp 15778 89
imp 15765 15779
imp 251 15780
all 15781
all 15782
imp 15758 89
imp 15783 15784
imp 15785 89
imp 15786 89
imp 15758 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
spec 300 51 1652
s 12997
= 232 15794
imp 15795 89
all 15796
imp 15797 89
* 1 15794
+ 15799 51
= 51 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15798 15805
imp 15806 89
* 168 51
s 15808
= 7 15809
imp 15810 89
all 15811
imp 15812 89
* 1 15809
+ 15814 5
= 51 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15813 15820
imp 15821 89
s 4457
+ 15823 1
* 271 51
s 15825
= 15824 15826
imp 15827 89
all 15828
imp 15829 89
* 1 15826
+ 15831 4457
= 51 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15830 15837
imp 15838 89
imp 15822 15839
imp 251 15840
all 15841
all 15842
imp 15807 89
imp 15843 15844
imp 15845 89
imp 15846 89
imp 15807 15847
imp 15848 89
spec 15790 51 1652
+ 231 0
= 15851 15794
spec 15796 0 1652
= 15851 1
+ 51 51
= 1 15794
= 15794 1
= 1 15855
= 15855 1
+ 51 0
s 15860
= 15861 193
add0 51
law 15863
refl 15861
law 15865
subst 15862 15860 51 15864 15866
addS 51 0
law 15868
subst 15859 15861 231 15867 15869
refl 15855
law 15871
subst 15858 15855 231 15870 15872
= 15794 193
refl 15794
law 15875
subst 15874 12997 51 13012 15876
subst 15857 231 15855 15873 15877
subst 15856 15794 15855 15878 15876
+ 15855 0
add0 15855
law 15881
= 15851 13468
refl 15851
law 15884
subst 15883 231 15855 15873 15885
subst 15854 15880 15855 15882 15886
subst 15854 15855 15794 15879 15887
mp 15852 15853 15888
intro 15889
mp 15798 1652 15890
* 0 15794
+ 15892 51
= 51 15893
spec 15802 0 1652
= 1 15893
= 15893 1
+ 0 51
spec 3 51 1652
= 15893 13463
= 15892 1
* 0 15855
spec 49 15855 1652
= 15892 48
refl 15892
law 15905
subst 15904 15794 15855 15878 15906
subst 15901 15902 0 15903 15907
refl 15893
law 15909
subst 15900 15892 0 15908 15910
subst 15897 15898 51 15899 15911
subst 15896 15893 51 15912 15910
mp 15894 15895 15913
intro 15914
mp 15804 15891 15915
intro 15916
mp 15807 1652 15917
mp 15843 1652 8871
mp 15807 15919 15917
intro 15920
mp 15846 15918 15921
intro 15922
mp 15849 15850 15923
intro 15924
mp 15792 15793 15925
intro 15926
gen 15927
mp 303 15751 15928
intro 15929
imp 117 89
= 221 220
= 220 2105
= 17 112
imp 15933 15934
imp 13405 15935
= 2105 221
imp 15937 1607
imp 1432 15938
all 15939
spec 226 5 1652
spec 15940 17 15941
spec 15936 1 15942
imp 15363 436
spec 206 17 1652
spec 15944 5 15945
mp 15931 15946 1652
mp 447 15943 15947
* 112 6
= 1 15949
refl 220
law 15951
subst 15950 220 221 1652 15952
mp 15932 15948 15953
subst 3295 5 17 15954 3378
mp 37 1652 15955
intro 15956
= 2105 220
imp 15958 6126
imp 132 15959
= 2102 221
= 127 5
imp 15961 15962
imp 3251 15963
all 15964
spec 226 17 1652
spec 15965 5 15966
spec 15960 1 15967
mp 117 15968 1652
mp 222 15969 1652
mp 37 1652 15970
intro 15971
mp 15931 15957 15972
intro 15973
dne 15974
intro 15975
gen 15976
gen 15977
gen 15978
mp 230 15930 15979
intro 15980
= 14654 0
= 127 128
= 1 11076
refl 5121
law 15985
subst 15984 5121 112 11870 15986
subst 15983 0 1 2097 15987
subst 2926 113 17 1652 15988
intro 15989
= 15227 0
= 11543 0
imp 15992 191
spec 218 64 1652
spec 15993 1 15994
+ 2124 5
= 15996 1
= 1 15372
mulS 1 5
law 15999
refl 14654
law 16001
subst 15998 14654 15227 16000 16002
subst 15997 14654 0 1652 16003
mp 15991 15995 16004
mp 191 15990 16005
intro 16006
+ 15949 14654
+ 15949 0
= 16008 16009
+ 1 15372
= 16011 13468
= 15372 0
imp 16012 16013
+ 1 15377
= 16015 13
= 15377 5
imp 16016 16017
all 16018
spec 46 14654 1652
spec 16019 0 16020
spec 16014 15949 16021
* 127 168
+ 16023 15372
= 16024 1
* 113 6
* 5445 168
= 16027 1
* 17 6
* 112 168
= 16030 1
+ 16023 0
= 1 16032
add0 15949
law 16034
refl 16009
law 16036
subst 16033 16009 15949 16035 16037
= 1 16023
refl 15949
law 16040
subst 16039 15949 16029 1652 16041
subst 16031 15949 16009 16038 16042
* 1 168
= 16027 16044
refl 16026
law 16046
subst 16045 113 17 1652 16047
subst 16028 16029 16009 16043 16048
+ 4457 112
+ 64 16050
+ 1 16051
= 1 16027
* 5392 11062
+ 5 127
* 16055 5363
= 16056 1
+ 1 64
+ 16058 16050
+ 13704 1
+ 5 11543
= 16060 16061
spec 22 64 10847
spec 16062 16050 16063
* 1 11062
* 112 11062
+ 16065 16066
* 5 5363
* 127 5363
+ 16068 16069
= 16070 1
+ 16058 16066
+ 13704 16069
= 16073 16060
= 16069 1
+ 112 4457
spec 11292 4457 11293
+ 11706 148
* 127 51
+ 16079 146
= 16080 1
+ 112 148
+ 127 146
= 16083 128
refl 16082
law 16085
subst 16084 148 4457 4473 16086
= 16080 13989
spec 53 112 1652
refl 16078
law 16090
subst 16088 11706 112 16089 16091
subst 16081 16082 16076 16087 16092
* 127 304
+ 16079 1097
= 16094 16095
spec 13774 51 13775
spec 16096 5 16097
subst 16075 16078 16076 16093 16098
subst 16075 16076 16050 16077 16099
refl 16072
law 16101
subst 16074 16066 16050 16100 16102
+ 1 16069
= 16070 16104
= 16068 1
+ 52 64
+ 10898 2124
+ 1 2124
= 16108 16109
refl 16107
law 16111
subst 16110 52 1 10959 16112
spec 10966 5 10967
subst 16106 16107 16058 16113 16114
refl 16067
law 16116
subst 16105 16065 16058 16115 16117
subst 16071 16072 16059 16103 16118
* 16055 1
+ 59 1097
= 16120 16121
spec 79 112 10977
spec 16122 11062 16123
subst 16057 16067 16059 16119 16124
subst 16057 16059 16052 16064 16125
* 5392 6
* 16055 168
= 16128 16120
refl 16127
law 16130
subst 16129 6 11062 13452 16131
spec 11292 1 11293
subst 16045 113 5392 16133 16047
subst 16028 16127 16054 16132 16134
subst 16028 16054 16052 16126 16135
subst 16053 16026 16052 16136 16047
+ 16050 16058
+ 4441 127
+ 16139 13704
= 16140 1
+ 64 112
+ 1 16142
+ 4457 16143
+ 2124 127
+ 5 16145
+ 4441 16146
= 16147 1
+ 4457 16142
+ 1 16149
+ 4441 16145
+ 5 16151
= 16152 8
+ 4441 11543
+ 2124 12865
= 16154 16155
spec 13881 64 13882
spec 16156 112 16157
refl 16150
law 16159
subst 16153 16149 16051 16158 16160
spec 13881 1 13882
spec 12867 16142 16162
subst 16148 16150 16052 16161 16163
+ 112 16058
+ 4457 16165
+ 127 13704
+ 4441 16167
= 16168 12865
= 16167 1
+ 112 64
+ 1 16171
+ 127 2124
+ 5 16173
= 16174 8
spec 11292 64 11293
refl 16172
law 16177
subst 16175 16171 16142 16176 16178
spec 5428 64 11312
subst 16170 16172 16143 16179 16180
refl 16166
law 16182
subst 16169 16165 16143 16181 16183
+ 16139 1
+ 4441 128
= 16185 16186
+ 869 5
+ 16188 1
= 16189 13877
all 16190
spec 23 4457 1652
spec 16191 112 16192
spec 16187 16058 16193
subst 16141 16166 16144 16184 16194
subst 16141 16144 16052 16164 16195
+ 16050 14654
+ 16139 15372
= 16198 16185
= 15372 1
= 15372 59
subst 16201 6 11062 13452 16002
subst 16200 16065 16058 16115 16202
refl 16197
law 16204
subst 16199 14654 16058 16203 16205
= 16024 16011
= 16023 1
= 16023 1097
subst 16209 6 11062 13452 16041
subst 16208 16066 16050 16100 16210
refl 16008
law 16212
subst 16207 15949 16050 16211 16213
subst 16025 16197 16138 16206 16214
subst 16025 16138 16052 16196 16215
subst 16025 16052 16026 16137 16216
subst 16025 16026 16009 16049 16217
mp 16010 16022 16218
mp 15982 16007 16219
mp 6126 1652 16220
intro 16221
gen 16222
mp 116 1652 16223
intro 16224
dne 16225
intro 16226
intro 16227
gen 16228
gen 16229
gen 16230
mp 227 15981 16231
intro 16232
+ 5 193
= 16234 0
= 193 0
imp 16235 16236
imp 217 16237
all 16238
= 13468 0
imp 16240 1470
ind 217
intro 3480
mp 16241 16242 16243
= 9 0
nz 8
law 16246
s 18
= 16248 1
+ 17 6
= 1 16250
addS 5 1
law 16252
refl 16234
law 16254
subst 16251 16234 9 16253 16255
subst 16249 16234 0 1652 16256
mp 16245 16247 16257
intro 16258
dne 16259
intro 16260
intro 16261
gen 16262
mp 16239 16244 16263
gen 16264
mp 219 16233 16265
intro 16266
spec 6711 1 6712
spec 12479 5 16268
spec 7748 1 7749
mp 108 16270 1652
mp 187 16271 1652
mp 186 16269 16272
mp 204 16273 1652
mp 8852 8853 16274
intro 16275
dne 16276
intro 16277
intro 16278
gen 16279
gen 16280
mp 215 16267 16281
intro 16282
mp 192 1655 1652
= 634 112
imp 16285 89
all 16286
imp 16287 89
spec 16286 1 1652
+ 633 5
= 16290 1
= 1 133
refl 135
law 16293
subst 16292 135 17 1652 16294
subst 6129 17 135 16295 6137
= 16290 128
+ 51 5392
+ 112 193
+ 127 6
= 1 16300
= 16300 1
+ 127 11062
= 16303 1
+ 51 5445
= 16305 304
refl 5424
law 16307
subst 16306 113 5392 16133 16308
+ 127 304
+ 51 128
= 16310 16311
spec 11304 51 11305
spec 16312 1 16313
subst 16304 5424 16298 16309 16314
= 16300 128
refl 16299
law 16317
subst 16316 193 304 13482 16318
subst 16302 5423 16298 16315 16319
subst 16301 16299 16298 16320 16318
+ 5365 1
+ 5421 5
= 16323 1
+ 5421 1
= 16325 16311
spec 12880 112 12881
spec 16326 1 16327
subst 16324 5424 16298 16309 16328
= 16290 13
refl 737
law 16331
subst 16330 371 5365 11880 16332
subst 16291 16322 16298 16329 16333
subst 16291 16298 16299 16321 16334
subst 16297 193 5 14208 16335
subst 16291 135 17 16296 16336
mp 12474 16289 16337
intro 16338
mp 16288 1652 16339
intro 16340
gen 16341
mp 196 16284 16342
intro 16343
dne 16344
mp 12477 1652 16345
intro 16346
= 112 113
subst 16348 0 1 2097 5127
subst 6994 25 5 1652 16349
mp 37 1652 16350
intro 16351
dne 16352
mp 12477 1652 16353
intro 16354
mp 192 16347 16355
intro 16356
dne 16357
mp 12477 1652 16358
intro 16359
gen 16360
mp 107 1652 16361
intro 16362
dne 16363
intro 16364
intro 16365
gen 16366
gen 16367
mp 211 16283 16368
intro 16369
imp 186 89
= 8 168
imp 16372 89
all 16373
imp 16374 89
imp 16371 16375
all 16376
imp 206 16377
all 16378
imp 97 89
imp 16380 15302
all 16381
ind 206
mp 97 1652 12485
intro 16384
dne 16385
intro 16386
gen 16387
mp 16382 16383 16388
= 25 371
imp 16390 89
all 16391
imp 16392 89
spec 175 1 1652
spec 174 17 16394
spec 15944 1 1652
= 634 6
imp 16397 89
all 16398
imp 16399 89
imp 707 16400
spec 175 17 1652
spec 16401 1 16402
mp 121 16403 1652
subst 6708 193 5 14208 16404
mp 12477 1652 16405
intro 16406
mp 360 16396 16407
mp 352 16395 16408
subst 15359 193 5 14208 16409
mp 16393 1652 16410
intro 16411
gen 16412
mp 196 16284 16413
intro 16414
dne 16415
mp 16375 1652 16416
intro 16417
spec 97 6 1652
subst 15286 0 1 2097 16419
mp 16375 1652 16420
intro 16421
mp 192 16418 16422
intro 16423
dne 16424
intro 16425
gen 16426
intro 16427
gen 16428
mp 16379 16389 16429
mp 207 16370 16430
intro 16431
imp 16236 89
= 6 193
imp 16434 89
all 16435
imp 16436 89
imp 16433 16437
imp 198 16438
all 16439
= 0 193
imp 16441 89
all 16442
imp 16443 89
imp 1483 16444
ind 198
dne 3482
intro 16447
mp 16445 16446 16448
= 193 193
spec 16435 1 1652
refl 193
law 16452
mp 16450 16451 16453
intro 16454
intro 16455
intro 16456
gen 16457
mp 16440 16449 16458
mp 199 16432 16459
intro 16460
mp 186 16269 1652
spec 110 1 1652
spec 109 5 16463
subst 3295 5 1 1652 3378
mp 2094 16464 16465
mp 204 16462 16466
mp 8852 8853 16467
intro 16468
intro 16469
gen 16470
gen 16471
mp 190 16461 16472
intro 16473
nz 1
law 16475
= 16234 13438
+ 1 6
= 16478 13468
= 6 0
imp 16479 16480
+ 1 168
= 16482 13
= 168 5
imp 16483 16484
all 16485
spec 46 193 1652
spec 16486 0 16487
spec 16481 5 16488
= 16250 1
= 1 5120
refl 13438
law 16492
subst 16491 13438 5 13442 16493
subst 13418 5 13438 16494 1652
+ 17 11062
= 16496 1
+ 17 304
= 16498 13427
spec 11146 51 11147
spec 16499 1 16500
subst 16497 12334 13415 13425 16501
= 16250 25
subst 16503 193 304 13482 16255
subst 16490 12333 13415 16502 16504
subst 16490 13415 7 13457 16505
subst 16490 7 13438 16495 16506
mp 16477 16489 16507
mp 16236 16476 16508
mp 89 1652 16509
intro 16510
gen 16511
mp 179 1652 16512
intro 16513
dne 16514
intro 16515
gen 16516
mp 182 16474 16517
intro 16518
spec 15636 1 1652
+ 371 5
= 16521 193
= 1 135
refl 25
law 16524
subst 16523 25 5 1652 16525
subst 3295 5 25 16526 3378
= 16521 1
+ 51 42
s 25
s 135
= 1 16531
= 16531 1
+ 42 51
+ 5 112
+ 16535 51
= 16536 1
+ 1 5363
spec 12335 17 12337
+ 1 5391
+ 5 5396
= 16541 8
refl 16540
law 16543
subst 16542 5391 5363 5395 16544
+ 16535 1
= 16546 11144
spec 22 17 10847
spec 16547 51 16548
subst 16537 16540 16538 16545 16549
subst 16537 16538 16529 16539 16550
s 42
= 1 16536
+ 42 0
s 16554
+ 16535 0
s 16556
= 16557 193
add0 42
law 16559
refl 16555
law 16561
subst 16558 16554 42 16560 16562
addS 42 0
law 16564
subst 16537 16555 16552 16563 16565
refl 16534
law 16567
subst 16553 16534 16552 16566 16568
= 16531 193
spec 5393 1 5394
refl 16530
law 16572
subst 16570 25 42 16571 16573
subst 16533 16552 16534 16569 16574
subst 16533 16534 16529 16551 16575
subst 16532 16530 16529 16576 16573
+ 5365 5
= 16578 1
+ 51 135
= 16580 304
refl 13427
law 16582
subst 16581 25 42 16571 16583
= 16322 5424
spec 12880 17 12881
spec 16585 1 16586
subst 16579 13427 16529 16584 16587
= 16521 13
refl 169
law 16590
subst 16589 168 5363 5411 16591
subst 16528 13426 16529 16588 16592
subst 16528 16529 16530 16577 16593
subst 16522 25 5 16527 16594
mp 170 16520 16595
intro 16596
mp 15638 1652 16597
intro 16598
gen 16599
mp 107 1652 16600
intro 16601
dne 16602
intro 16603
gen 16604
gen 16605
mp 176 16519 16606
intro 16607
spec 130 1 1652
+ 113 5
= 16610 18
= 5446 113
= 5445 112
imp 16612 16613
= 8303 8
= 8302 5
imp 16615 16616
all 16617
spec 40 113 1652
spec 16618 17 16619
spec 16614 5 16620
+ 5445 17
= 16622 1
+ 1 16535
+ 133 5
= 1 16625
= 16625 1
+ 5358 5
= 16628 1
+ 5 5392
spec 32 112 11162
+ 17 5445
= 16632 25
refl 11144
law 16634
subst 16633 113 5392 16133 16635
+ 5358 1
+ 17 128
= 16637 16638
spec 10805 112 10806
spec 16639 1 16640
subst 16629 11144 16630 16636 16641
subst 16629 16630 16624 16631 16642
= 16625 13
spec 11292 5 11293
refl 159
law 16646
subst 16644 135 16535 16645 16647
subst 16627 16546 16624 16643 16648
subst 16626 159 16624 16649 16647
+ 5392 5
+ 16055 17
= 16652 1
+ 1 135
+ 5 133
= 16655 8
refl 16654
law 16657
subst 16656 135 16535 16645 16658
+ 16055 1
= 16660 5427
spec 22 112 10847
spec 16661 5 16662
subst 16653 16654 16624 16659 16663
= 16622 42
refl 16610
law 16666
subst 16665 113 5392 16133 16667
subst 16623 16651 16624 16664 16668
subst 16623 16624 159 16650 16669
subst 16623 159 18 1652 16670
mp 16611 16621 16671
mp 114 16609 16672
intro 16673
mp 132 1652 16674
intro 16675
gen 16676
mp 162 1652 16677
intro 16678
dne 16679
intro 16680
gen 16681
gen 16682
gen 16683
mp 167 16608 16684
intro 16685
+ 1287 1
= 16687 146
imp 16688 89
all 16689
imp 16690 89
+ 5217 1
= 16692 1287
imp 16693 89
all 16694
imp 16695 89
+ 4457 1097
+ 1287 16697
= 16698 146
spec 16694 16697 1652
+ 4441 64
+ 5217 16701
= 16702 1030
= 1 10693
refl 547
law 16705
subst 16704 547 127 1652 16706
subst 6376 127 547 16707 6378
* 10693 5
+ 4441 16709
+ 5217 16710
* 10693 1
= 16711 16712
= 1 5445
refl 113
law 16715
subst 16714 113 17 1652 16716
subst 6129 17 113 16717 6137
= 16711 1
+ 4457 869
+ 1794 16720
+ 64 16721
* 547 113
* 10693 5445
= 1 16724
= 16724 1
+ 5 267
* 16727 5392
+ 17 584
* 16729 16055
= 16730 1
+ 64 4457
+ 1794 869
+ 16732 16733
+ 2124 4441
+ 909 7194
+ 16735 16736
= 16737 1
+ 4457 16733
+ 64 16739
+ 4441 16736
+ 2124 16741
= 16742 11543
+ 4441 10775
+ 909 12865
= 16744 16745
spec 13881 1794 13882
spec 16746 869 16747
refl 16740
law 16749
subst 16743 16739 16721 16748 16750
+ 16735 1
= 16752 16155
spec 11653 4457 11654
spec 16753 16733 16754
subst 16738 16740 16722 16751 16755
* 5 5392
* 267 5392
+ 16757 16758
* 17 16055
* 584 16055
+ 16760 16761
= 16762 1
+ 16732 16758
+ 16735 16761
= 16765 16752
= 16761 1
+ 1191 1287
+ 5708 5217
= 16769 1
+ 1794 1287
+ 909 5217
= 16772 10775
spec 11373 112 11374
refl 16771
law 16775
subst 16773 1287 869 16774 16776
+ 1 5217
= 16769 16778
refl 16768
law 16780
subst 16779 1191 1794 11375 16781
subst 16770 16771 16733 16777 16782
* 584 8
+ 5708 1551
= 16784 16785
* 591 8
* 591 5
+ 16788 1717
= 16787 16789
all 16790
spec 74 267 1652
spec 16791 1 16792
spec 16786 112 16793
subst 16767 16768 16733 16783 16794
refl 16764
law 16796
subst 16766 16758 16733 16795 16797
+ 1 16761
= 16762 16799
= 16760 1
+ 59 4457
+ 69 4441
= 16803 13726
refl 16802
law 16805
subst 16804 59 64 12925 16806
spec 10915 1 10916
spec 72 112 16808
subst 16801 16802 16732 16807 16809
refl 16759
law 16811
subst 16800 16757 16732 16810 16812
subst 16763 16764 16734 16798 16813
* 16729 1
+ 70 1551
= 16815 16816
* 135 1
+ 326 59
= 16818 16819
all 16820
spec 80 5 1652
spec 16821 267 16822
spec 16817 5392 16823
subst 16731 16759 16734 16814 16824
subst 16731 16734 16722 16756 16825
* 16727 113
* 16729 5445
= 16828 16815
refl 16827
law 16830
subst 16829 113 5392 16133 16831
* 1 5445
= 16724 16833
spec 11007 5 11008
refl 16723
law 16836
subst 16834 547 16727 16835 16837
subst 16726 16827 16728 16832 16838
subst 16726 16728 16722 16826 16839
subst 16725 16723 16722 16840 16837
+ 1794 4457
+ 64 16842
+ 869 16843
+ 909 4441
+ 2124 16845
+ 7194 16846
= 16847 1
+ 869 16842
+ 64 16849
+ 7194 16845
+ 2124 16851
= 16852 11543
= 16851 1
+ 869 4457
+ 1794 16855
+ 7194 4441
+ 909 16857
= 16858 10775
+ 7194 1
+ 1 7194
= 16860 16861
spec 15 869 1652
spec 16862 4457 16863
refl 16856
law 16865
subst 16859 16855 16720 16864 16866
+ 7194 10775
+ 909 16860
= 16868 16869
+ 7221 8
+ 7221 1
+ 5 16872
= 16871 16873
all 16874
spec 34 869 1652
spec 16875 1794 16876
spec 16870 4457 16877
subst 16854 16856 16721 16867 16878
refl 16850
law 16880
subst 16853 16849 16721 16879 16881
+ 7194 11543
+ 2124 16860
= 16883 16884
spec 16875 64 16876
spec 16885 16842 16886
subst 16848 16850 16722 16882 16887
* 547 1
+ 4457 16889
+ 869 16890
+ 7194 16710
= 16892 16860
= 16710 1
+ 64 1794
+ 4457 16895
+ 2124 909
+ 4441 16897
= 16898 1
+ 4457 1794
+ 64 16900
+ 4441 909
+ 2124 16902
= 16903 11543
spec 13727 1794 13728
refl 16901
law 16906
subst 16904 16900 16842 16905 16907
spec 16156 1794 16157
subst 16899 16901 16843 16908 16909
= 16710 12865
= 16709 1
* 16727 1
* 16729 5
= 16914 1
+ 59 1191
+ 69 5708
= 16917 1
+ 64 1191
+ 2124 5708
= 16920 11543
refl 16919
law 16922
subst 16921 1191 1794 11375 16923
= 16917 11379
refl 16916
law 16926
subst 16925 59 64 12925 16927
subst 16918 16919 16895 16924 16928
spec 16817 1 16823
subst 16915 16916 16895 16929 16930
= 16709 64
refl 16889
law 16933
subst 16932 547 16727 16835 16934
subst 16912 16913 16895 16931 16935
refl 16890
law 16937
subst 16911 16889 16895 16936 16938
subst 16894 16896 16843 16910 16939
refl 16891
law 16941
subst 16893 16890 16843 16940 16942
+ 1 16710
= 16711 16944
+ 1287 16890
refl 16946
law 16947
subst 16945 1287 869 16774 16948
subst 16719 16891 16844 16943 16949
subst 16719 16844 16722 16888 16950
subst 16719 16722 16723 16841 16951
subst 16713 113 17 16718 16952
subst 16703 547 127 16708 16953
mp 16699 16700 16954
intro 16955
mp 16696 1652 16956
intro 16957
gen 16958
mp 116 1652 16959
intro 16960
dne 16961
mp 16691 1652 16962
intro 16963
gen 16964
mp 131 1652 16965
intro 16966
dne 16967
intro 16968
intro 16969
gen 16970
gen 16971
gen 16972
gen 16973
mp 158 16686 16974
intro 16975
+ 5355 1
= 16977 133
imp 16978 89
all 16979
imp 16980 89
+ 1290 1
= 16982 5355
imp 16983 89
all 16984
imp 16985 89
+ 5355 8
= 16987 133
spec 16984 8 1652
+ 1290 18
= 16990 5392
+ 10693 1
= 16990 16992
= 16990 1
+ 5 5418
+ 1 16995
+ 547 113
+ 10693 5445
= 1 16998
= 16998 1
+ 16727 5392
+ 16729 16055
= 17002 1
+ 1 5418
+ 5 17004
spec 32 5418 11162
+ 267 5392
+ 5 17007
+ 584 16055
+ 17 17009
= 17010 25
= 17009 1
+ 1 5355
+ 5 1290
= 17014 8
spec 11007 112 11008
refl 17013
law 17017
subst 17015 5355 5418 17016 17018
+ 591 8
+ 5 1661
= 17020 17021
all 17022
spec 34 267 1652
spec 17023 1 17024
spec 5383 112 17025
subst 17012 17013 17004 17019 17026
refl 17008
law 17028
subst 17011 17007 17004 17027 17029
+ 16729 1
+ 17 1500
= 17031 17032
spec 10805 267 10806
spec 17033 5392 17034
subst 17003 17008 17005 17030 17035
subst 17003 17005 16996 17006 17036
+ 16727 113
+ 16729 5445
= 17039 17031
refl 17038
law 17041
subst 17040 113 5392 16133 17042
+ 1 5445
= 16998 17044
refl 16997
law 17046
subst 17045 547 16727 16835 17047
subst 17000 17038 17001 17043 17048
subst 17000 17001 16996 17037 17049
subst 16999 16997 16996 17050 17047
+ 5418 13
+ 127 584
+ 17053 10856
= 17054 1
+ 1 16727
+ 112 17056
+ 5 16729
+ 127 17058
= 17059 1
+ 112 16727
+ 1 17061
+ 127 16729
+ 5 17063
= 17064 8
+ 127 25
= 17066 16638
spec 11304 5 11305
spec 17067 267 17068
refl 17062
law 17070
subst 17065 17061 16995 17069 17071
spec 5428 16727 11312
subst 17060 17062 16996 17072 17073
+ 267 13
+ 112 17075
+ 584 10856
+ 127 17077
= 17078 128
= 17077 1
+ 1 547
+ 5 10693
= 17082 8
refl 17081
law 17084
subst 17083 547 16727 16835 17085
spec 5383 5 17025
subst 17080 17081 17056 17086 17087
refl 17076
law 17089
subst 17079 17075 17056 17088 17090
+ 17053 1
+ 127 1500
= 17092 17093
+ 547 1
= 17095 11301
all 17096
spec 23 112 1652
spec 17097 267 17098
spec 17094 13 17099
subst 17055 17076 17057 17091 17100
subst 17055 17057 16996 17074 17101
+ 5418 8
+ 17053 18
= 17104 17092
refl 17103
law 17106
subst 17105 8 13 11104 17107
+ 1 18
= 16990 17109
refl 16987
law 17111
subst 17110 5355 5418 17016 17112
subst 16994 17103 17052 17108 17113
subst 16994 17052 16996 17102 17114
subst 16994 16996 16997 17051 17115
subst 16993 113 17 16718 17116
subst 16991 547 127 16708 17117
mp 16988 16989 17118
intro 17119
mp 16986 1652 17120
intro 17121
gen 17122
mp 116 1652 17123
intro 17124
dne 17125
mp 16981 1652 17126
intro 17127
gen 17128
mp 131 1652 17129
intro 17130
dne 17131
intro 17132
intro 17133
gen 17134
gen 17135
gen 17136
gen 17137
mp 145 16976 17138
intro 17139
= 5426 17
spec 2969 8 1652
+ 267 18
= 17143 1
= 17143 13
= 1 8302
subst 17146 5445 112 1652 8424
refl 112
law 17148
subst 12668 112 5445 17147 17149
+ 1 16055
+ 8302 5
= 1 17152
= 17152 1
+ 8608 5
= 17155 1
+ 5 9673
spec 32 127 11162
+ 17 547
= 17159 25
spec 5372 1 5373
refl 5427
law 17162
subst 17160 128 9673 17161 17163
+ 8608 1
+ 17 1119
= 17165 17166
spec 10805 127 10806
spec 17167 1 17168
subst 17156 5427 17157 17164 17169
subst 17156 17157 17151 17158 17170
= 17152 13
spec 5372 5 5373
refl 5446
law 17174
subst 17172 5445 16055 17173 17175
subst 17154 16660 17151 17171 17176
subst 17153 5446 17151 17177 17175
+ 127 13
+ 267 10856
= 17180 1
+ 5 8302
= 17182 8
refl 17044
law 17184
subst 17183 5445 16055 17173 17185
spec 5384 1 5385
spec 11303 5 17187
subst 17181 17044 17151 17186 17188
= 17143 1119
refl 5426
law 17191
subst 17190 8 13 11104 17192
subst 17144 17179 17151 17189 17193
subst 17144 17151 5446 17178 17194
subst 17145 5445 112 17150 17195
subst 17144 113 17 16718 17196
mp 17141 17142 17197
intro 17198
mp 2971 1652 17199
intro 17200
gen 17201
mp 116 1652 17202
intro 17203
dne 17204
mp 1432 1652 17205
intro 17206
gen 17207
mp 116 1652 17208
intro 17209
dne 17210
intro 17211
intro 17212
gen 17213
gen 17214
gen 17215
mp 126 17140 17216
intro 17217
= 13438 1
spec 106 0 1652
= 5120 1
subst 17221 5 1 1652 13442
mp 17219 17220 17222
intro 17223
intro 17224
gen 17225
gen 17226
mp 111 17218 17227
intro 17228
= 13463 193
spec 100 51 1652
= 1 6
subst 17232 193 304 13482 16453
subst 13467 304 193 17233 13465
mp 17230 17231 17234
intro 17235
gen 17236
mp 103 17229 17237
intro 17238
spec 95 1 1652
spec 3 1 1652
mp 3 17240 17241
intro 17242
gen 17243
mp 98 17239 17244
intro 17245
= 13468 1
spec 90 0 1652
mp 17247 17248 13472
intro 17249
gen 17250
mp 93 17246 17251
intro 17252
* 69 193
* 17 221
= 17254 17255
imp 84 17256
all 17257
* 59 0
* 1 0
* 5 17260
= 17259 17261
ind 84
* 69 0
= 17264 1
* 5 0
* 17 0
= 17267 70
= 1 17266
mul0 1
law 17270
refl 17260
law 17272
subst 17269 17260 0 17271 17273
refl 17266
law 17275
subst 17268 0 17260 17274 17276
= 1 17267
mul0 5
law 17279
subst 17278 17266 0 17280 17276
subst 1656 17266 17261 17277 17281
mul0 59
law 17283
subst 17265 0 17261 17282 17284
mp 17262 17263 17285
* 421 6
= 17287 1
+ 82 69
* 421 5
+ 17290 421
= 17291 1
+ 83 69
+ 14130 421
= 17294 1
+ 59 5
* 17 17296
+ 69 17
* 112 17298
= 17299 326
= 1 16029
mulS 5 1
law 17302
refl 221
law 17304
subst 17301 221 17296 17303 17305
refl 17297
law 17307
subst 17300 17296 221 17306 17308
= 1 17299
+ 69 1
* 112 17311
+ 14130 326
= 17312 17313
spec 11719 59 11720
spec 17314 5 17315
subst 17310 17297 17293 17316 17308
subst 17295 17297 17255 17309 17317
= 17291 13221
refl 17289
law 17320
subst 17319 82 83 1652 17321
subst 17292 17293 17255 17318 17322
mulS 69 1
law 17324
subst 17288 17289 17255 17323 17325
intro 17326
gen 17327
mp 17258 17286 17328
gen 17329
gen 17330
mp 87 17253 17331
intro 17332
+ 112 17
* 17334 5
= 17335 1
* 1 18
* 5 17334
= 17338 1
+ 1178 64
+ 4457 2124
= 17341 1
+ 70 64
+ 148 2124
+ 148 1
= 17344 17345
spec 66 1 1652
spec 65 5 17347
refl 17343
law 17349
subst 17346 64 59 17348 17350
= 17341 16109
spec 65 17 17347
refl 17340
law 17354
subst 17352 1178 70 17353 17355
subst 17342 17343 77 17351 17356
* 5 113
+ 4457 59
= 17358 17359
spec 73 17 10951
spec 17360 5 17361
subst 17339 17340 77 17357 17362
* 17334 1
* 1 17334
= 17364 17365
spec 66 18 1652
spec 17366 1 17367
subst 17336 17337 77 17363 17368
gen 17369
gen 17370
gen 17371
mp 81 17333 17372
intro 17373
* 17 16234
+ 69 220
= 17375 17376
imp 72 17377
all 17378
* 5 13468
+ 59 17266
= 17380 17381
ind 72
* 17 13438
= 17384 1
= 69 1
+ 59 0
+ 69 0
= 17388 17311
refl 17387
law 17390
subst 17389 0 17266 17281 17391
= 1 17388
add0 59
law 17394
subst 17393 17387 59 17395 17391
subst 17386 17387 17381 17392 17396
= 17384 70
refl 17380
law 17399
subst 17398 13468 1 13472 17400
subst 17385 59 17381 17397 17401
mp 17382 17383 17402
* 112 16250
= 17404 1
* 17 9
* 112 16248
= 17407 1
+ 68 17
* 112 18
+ 17410 112
= 17411 1
+ 71 17
+ 421 148
+ 17414 112
= 17415 1
+ 70 17
+ 69 17417
+ 148 112
+ 421 17419
+ 421 1
= 17420 17421
mulS 17 1
law 17423
subst 15950 220 17417 17424 15952
refl 17418
law 17426
subst 17422 17417 220 17425 17427
+ 17414 1
+ 421 17345
= 17429 17430
+ 4439 5
+ 17432 1
+ 4439 8
= 17433 17434
all 17435
spec 23 69 1652
spec 17436 70 17437
spec 17431 17 17438
subst 17416 17418 17376 17428 17439
= 17411 5392
refl 17409
law 17442
subst 17441 68 71 1652 17443
subst 17412 17413 17376 17440 17444
mulS 17 8
law 17446
subst 17408 17409 17376 17445 17447
= 17404 326
refl 17375
law 17450
subst 17449 16234 9 16253 17451
subst 17405 17406 17376 17448 17452
intro 17453
gen 17454
mp 17379 17403 17455
gen 17456
gen 17457
mp 75 17374 17458
intro 17459
= 221 14989
imp 65 17461
all 17462
= 17260 48
ind 65
= 17266 1
* 0 5
= 1 17467
spec 49 1 1652
refl 48
law 17470
subst 17468 48 0 17469 17471
subst 17466 0 48 17472 17271
mp 17464 17465 17473
= 16029 1
= 17298 1
+ 64 5
* 6 17
= 1 17478
spec 62 1 1652
spec 61 5 17480
refl 14989
law 17482
subst 17479 14989 17477 17481 17483
= 17298 42
refl 17296
law 17486
subst 17485 59 64 1652 17487
subst 17476 17477 14989 17484 17488
subst 17475 17296 14989 17489 17303
intro 17490
gen 17491
mp 17463 17474 17492
gen 17493
mp 67 17460 17494
intro 17495
* 6 193
+ 221 193
= 17497 17498
imp 61 17499
all 17500
+ 17260 0
= 15112 17502
ind 61
= 15116 1
+ 17266 0
= 1 17506
add0 17260
law 17508
refl 17502
law 17510
subst 17507 17502 17260 17509 17511
subst 1656 17260 17502 17512 17274
subst 17505 0 17502 17513 15120
mp 17503 17504 17514
* 168 6
= 17516 1
+ 13691 168
= 17518 1
+ 60 6
+ 69 5
+ 17521 168
= 17522 1
+ 60 5
s 17524
+ 17521 17
s 17526
= 17527 1
+ 17296 1
s 17529
+ 17298 5
s 17531
= 17532 1
+ 17296 193
+ 17298 6
= 17535 16478
refl 17534
law 17537
subst 17536 17296 221 17306 17538
= 1 17535
addS 17296 1
law 17541
subst 17540 17534 17530 17542 17538
subst 17533 17534 17498 17539 17543
= 17527 193
+ 17521 1
+ 17311 5
= 17546 17547
+ 517 1
+ 17421 5
= 17549 17550
all 17551
spec 29 59 1652
spec 17552 1 17553
spec 17548 5 17554
refl 17525
law 17556
subst 17545 17524 17529 17555 17557
subst 17528 17530 17498 17544 17558
addS 60 5
law 17560
subst 17523 17525 17498 17559 17561
= 17518 16482
subst 17563 58 60 1652 15240
subst 17519 17520 17498 17562 17564
mulS 6 1
law 17566
subst 17517 15238 17498 17565 17567
intro 17568
gen 17569
mp 17501 17515 17570
gen 17571
mp 63 17496 17572
intro 17573
* 51 193
= 17575 193
imp 56 17576
all 17577
* 51 0
= 17579 0
ind 56
mul0 51
law 17582
mp 17580 17581 17583
* 51 6
= 17585 1
+ 55 51
+ 233 51
= 17588 1
+ 55 0
s 17590
+ 233 0
s 17592
= 17593 1
s 55
= 234 193
refl 17595
law 17597
subst 17596 55 1 1652 17598
= 17593 193
add0 55
law 17601
refl 17591
law 17603
subst 17600 17590 55 17602 17604
subst 17594 17595 193 17599 17605
addS 55 0
law 17607
subst 17589 17591 193 17606 17608
mulS 51 1
law 17610
subst 17586 17587 193 17609 17611
intro 17612
gen 17613
mp 17578 17584 17614
mp 57 17574 17615
intro 17616
= 10898 1
+ 17260 1
+ 17266 5
= 17620 1
= 17620 13
refl 17619
law 17623
subst 17622 17260 0 17271 17624
subst 17621 2 1 17241 17625
mulS 1 0
law 17627
subst 17618 17619 1 17626 17628
gen 17629
mp 54 17617 17630
intro 17631
* 0 193
= 17633 0
imp 49 17634
all 17635
* 0 0
= 17637 0
ind 49
mul0 0
law 17640
mp 17638 17639 17641
* 0 6
= 17643 1
+ 48 0
+ 17467 0
= 17646 1
add0 48
law 17648
subst 17647 48 0 1652 17649
mulS 0 1
law 17651
subst 17644 17645 0 17650 17652
intro 17653
gen 17654
mp 17636 17642 17655
mp 50 17632 17656
intro 17657
= 113 25
imp 17659 6126
= 128 8
imp 17661 15962
all 17662
spec 40 17 1652
spec 17663 5 17664
spec 17660 1 17665
= 135 1
= 16535 1
spec 14 5 13464
subst 17668 13 8 17669 1652
subst 17667 42 8 17670 16571
mp 36 17666 17671
intro 17672
gen 17673
gen 17674
gen 17675
mp 47 17658 17676
intro 17677
+ 17 193
= 17679 16234
imp 17680 37
imp 38 17681
all 17682
= 13438 13468
imp 17684 104
ind 38
subst 17221 13468 1 13472 1652
subst 5971 13438 1 17687 16494
intro 17688
mp 17685 17686 17689
= 16530 9
inj 25 8
law 17692
+ 112 6
= 17694 1
subst 17695 16234 9 16253 1652
= 1 17694
addS 17 1
law 17698
refl 17679
law 17700
subst 17697 17679 16530 17699 17701
subst 16533 17679 9 17696 17702
mp 17691 17693 17703
mp 36 1652 17704
intro 17705
intro 17706
gen 17707
mp 17683 17690 17708
gen 17709
gen 17710
mp 41 17678 17711
intro 17712
+ 112 18
= 17714 1
+ 17334 5
= 17716 1
+ 10856 1
+ 17 112
+ 17719 1
= 17720 11570
spec 10805 17 10806
spec 17721 1 17722
= 17716 13
spec 5393 5 5394
refl 19
law 17726
subst 17724 18 10856 17725 17727
subst 17717 17718 31 17723 17728
= 1 17716
+ 17334 1
= 17731 11569
spec 5448 5 5449
spec 17732 1 17733
subst 17730 19 20 17734 17727
subst 17715 19 31 17729 17735
gen 17736
gen 17737
gen 17738
mp 35 17713 17739
intro 17740
+ 17 13
+ 135 17
= 1 17743
spec 5448 1 5449
spec 10804 5 17745
refl 26
law 17747
subst 17744 26 17742 17746 17748
= 17714 113
refl 20
law 17751
subst 17750 8 13 11104 17752
subst 17715 17742 26 17749 17753
subst 17717 20 26 17754 17734
gen 17755
gen 17756
gen 17757
mp 30 17741 17758
intro 17759
+ 18 193
+ 17 16234
= 17761 17762
imp 21 17763
all 17764
+ 8 0
+ 5 13468
= 17766 17767
ind 21
+ 18 0
= 17770 1
= 18 25
= 1 13438
refl 13468
law 17774
subst 17773 13468 1 13472 17775
refl 8
law 17777
subst 17772 1 13468 17776 17778
add0 8
law 17780
subst 17771 8 17767 17779 17781
mp 17768 17769 17782
+ 17334 6
= 17784 1
s 19
s 17716
= 17787 1
s 20
s 17714
= 17790 1
+ 17 9
+ 112 16248
= 17793 113
refl 17792
law 17795
subst 17794 9 16234 16256 17796
= 1 17793
addS 17 8
law 17799
subst 17798 17792 17789 17800 17796
subst 17791 17792 17762 17797 17801
= 17787 193
refl 17786
law 17804
subst 17803 19 20 1652 17805
subst 17788 17789 17762 17802 17806
addS 18 1
law 17808
subst 17785 17786 17762 17807 17809
intro 17810
gen 17811
mp 17765 17783 17812
gen 17813
gen 17814
mp 24 17760 17815
intro 17816
= 16234 13410
imp 14 17818
all 17819
= 13468 2
ind 14
+ 0 5
= 1 17823
refl 2
law 17825
subst 17824 2 1 17241 17826
subst 17219 1 2 17827 13472
mp 17821 17822 17828
s 13
= 1 13413
spec 11 1 1652
spec 10 5 17832
subst 17831 13410 17830 17833 13484
= 16248 193
refl 9
law 17836
subst 17835 8 13 1652 17837
subst 16249 17830 13410 17834 17838
subst 16490 9 13410 17839 16253
intro 17840
gen 17841
mp 17820 17829 17842
gen 17843
mp 16 17817 17844
intro 17845
+ 6 193
s 16234
= 17847 17848
imp 10 17849
all 17850
+ 193 0
= 17852 13469
ind 10
+ 6 0
= 17855 1
subst 16434 1 13468 17776 16453
add0 193
law 17858
subst 17856 193 13469 17857 17859
mp 17853 17854 17860
+ 168 6
= 17862 1
s 7
s 13416
= 17865 1
s 9
s 16248
= 17868 193
refl 17867
law 17870
subst 17869 9 16234 16256 17871
= 17865 193
refl 17864
law 17874
subst 17873 7 9 1652 17875
subst 17866 17867 17848 17872 17876
addS 6 1
law 17878
subst 17863 17864 17848 17877 17879
intro 17880
gen 17881
mp 17851 17861 17882
gen 17883
mp 12 17846 17884
intro 17885
+ 0 193
= 17887 193
imp 3 17888
all 17889
+ 0 0
= 17891 0
ind 3
add0 0
law 17894
mp 17892 17893 17895
+ 0 6
= 17897 1
s 2
s 17823
= 17900 193
refl 17899
law 17902
subst 17901 2 1 1652 17903
addS 0 1
law 17905
subst 17898 17899 193 17904 17906
intro 17907
gen 17908
mp 17890 17896 17909
mp 4 17886 17910"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n3 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n3 = n5))))))))) :=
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
