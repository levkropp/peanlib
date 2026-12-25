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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
* 4 10
s 18
= 17 19
imp 20 6
all 21
imp 22 6
* 1 19
+ 24 4
= 13 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 23 30
imp 31 6
s 13
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 10
= 0 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n9
* 10 58
s 59
+ 60 1
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 0 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 42
+ 82 1
v n5
s 84
* 85 10
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 42
= 13 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 32 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
* 1 10
= 113 42
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 17 0
imp 121 6
all 122
imp 123 6
imp 14 6
* 0 1
= 126 10
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 15 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
all 148
all 149"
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
imp 173 108
all 216
all 217
s 51
+ 219 1
* 51 5
s 221
= 220 222
imp 223 89
all 224
imp 225 89
* 1 222
+ 227 51
= 17 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 169 0
imp 236 89
all 237
imp 238 89
* 168 112
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 127 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
v n5
* 5 255
s 256
+ 257 1
s 168
* 259 112
s 260
= 258 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 256
= 127 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 254 274
imp 239 275
all 276
all 277
imp 235 89
imp 278 279
imp 280 89
imp 281 89
imp 235 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
s 127
+ 292 1
= 293 112
imp 294 89
all 295
imp 296 89
+ 51 1
= 298 17
imp 299 89
all 300
imp 301 89
s 146
+ 303 1
= 304 148
imp 305 89
all 306
imp 307 89
imp 108 308
imp 302 309
imp 297 310
all 311
all 312
all 313
all 314
= 7 17
imp 316 89
all 317
imp 318 89
imp 200 319
all 320
all 321
= 298 6
imp 323 89
all 324
imp 325 89
all 326
= 298 5
imp 328 89
all 329
imp 330 89
= 298 69
imp 332 89
all 333
imp 334 89
imp 331 335
imp 302 336
all 337
all 338
* 112 1
= 340 17
imp 341 89
all 342
imp 343 89
= 340 69
imp 345 89
all 346
imp 347 89
imp 344 348
all 349
all 350
all 351
= 25 69
imp 353 89
all 354
imp 355 89
imp 331 356
all 357
all 358
= 8 112
imp 360 89
all 361
imp 362 89
= 59 17
imp 364 89
all 365
imp 366 89
imp 363 367
imp 331 368
all 369
imp 121 89
imp 370 371
imp 372 89
imp 373 89
imp 331 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
s 112
= 7 382
imp 383 89
all 384
imp 385 89
* 382 1
+ 387 5
= 388 17
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 395 89
all 396
imp 397 89
all 398
all 399
* 241 1
+ 401 5
= 402 127
imp 403 89
all 404
imp 405 89
imp 406 89
imp 245 407
imp 408 89
imp 409 254
all 410
all 411
all 412
all 413
imp 254 89
all 415
imp 416 89
all 417
all 418
all 419
imp 331 197
all 421
* 5 5
* 5 423
s 424
= 58 425
imp 426 89
all 427
imp 428 89
imp 331 429
all 430
* 112 17
* 432 59
* 148 70
= 433 434
all 435
all 436
all 437
all 438
= 298 127
imp 440 89
all 441
imp 442 89
= 8 127
imp 444 89
all 445
imp 446 89
= 59 255
imp 448 89
all 449
imp 450 89
imp 447 451
imp 331 452
all 453
= 25 112
imp 455 89
all 456
imp 457 89
* 168 255
s 459
* 460 5
* 382 255
s 462
* 463 1
s 464
= 461 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 319 472
imp 458 473
imp 454 474
imp 443 475
all 476
all 477
all 478
all 479
s 70
* 5 481
+ 482 1
* 17 483
s 484
s 69
* 486 481
= 485 487
all 488
all 489
all 490
= 59 112
imp 492 89
all 493
imp 494 89
imp 204 495
imp 331 496
all 497
= 7 112
imp 499 89
all 500
imp 501 89
* 6 127
s 503
* 504 1
* 382 127
s 506
* 507 17
s 508
= 505 509
imp 510 89
all 511
imp 512 89
imp 502 513
all 514
imp 515 89
all 516
imp 517 89
imp 498 518
imp 302 519
all 520
all 521
s 387
+ 432 5
* 523 524
+ 17 525
* 1 524
+ 527 17
* 528 382
+ 529 5
= 526 530
all 531
all 532
all 533
all 534
= 169 507
imp 536 89
all 537
imp 538 89
* 1 507
+ 540 17
= 255 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
* 507 1
= 549 5
imp 550 89
all 551
imp 552 89
+ 255 5
= 554 541
imp 555 89
all 556
imp 557 89
imp 558 89
imp 539 559
imp 560 89
imp 553 561
imp 548 562
all 563
all 564
all 565
all 566
all 567
= 298 112
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 363 576
imp 331 577
all 578
= 5 541
imp 580 89
all 581
imp 582 89
imp 583 89
imp 539 584
imp 585 89
= 169 255
imp 587 89
all 588
imp 589 89
v n6
* 168 591
s 592
= 7 593
imp 594 89
all 595
imp 596 89
v n7
* 1 593
+ 599 5
= 598 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 597 605
imp 606 89
= 112 600
imp 608 89
all 609
imp 610 89
imp 611 89
imp 597 612
imp 613 89
imp 607 614
imp 590 615
all 616
all 617
imp 618 89
imp 586 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 363 624
imp 579 625
imp 572 626
all 627
all 628
all 629
all 630
imp 254 447
all 632
all 633
all 634
all 635
s 255
= 293 637
imp 638 89
all 639
imp 640 89
* 292 5
+ 642 112
= 643 255
* 292 1
+ 645 17
= 646 255
imp 647 204
imp 644 648
imp 641 649
all 650
all 651
all 652
all 653
all 654
all 655
= 169 382
imp 657 89
all 658
imp 659 89
+ 387 17
= 661 127
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
= 388 127
imp 669 89
all 670
imp 671 89
imp 672 89
imp 386 673
imp 674 89
imp 675 104
imp 668 676
all 677
all 678
all 679
all 680
imp 254 409
all 682
all 683
all 684
all 685
= 7 507
imp 687 89
all 688
imp 689 89
+ 540 5
= 255 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
imp 698 104
imp 548 699
all 700
all 701
all 702
all 703
all 704
= 128 5
imp 706 89
all 707
imp 708 89
* 168 127
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 112 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
imp 607 724
imp 590 725
all 726
all 727
imp 728 89
all 729
imp 730 89
imp 709 731
imp 370 732
imp 331 733
all 734
all 735
all 736
all 737
+ 382 1
s 642
= 739 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 112
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 169 591
imp 754 89
all 755
imp 756 89
* 168 598
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n8
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
imp 773 254
imp 757 774
all 775
all 776
imp 777 89
imp 753 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
all 788
all 789
* 168 764
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n9
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 607
imp 590 807
all 808
all 809
= 169 112
imp 811 89
all 812
imp 813 89
= 255 717
imp 815 89
all 816
imp 817 89
imp 818 89
imp 715 819
imp 820 89
imp 821 607
imp 814 822
imp 810 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
* 5 598
s 832
+ 833 1
= 834 261
imp 835 89
all 836
imp 837 89
+ 266 832
= 127 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 254 846
imp 757 847
all 848
all 849
imp 753 89
imp 850 851
imp 852 89
imp 853 89
imp 235 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 591
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 847
all 868
all 869
* 112 255
s 871
+ 872 1
s 292
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 235 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
all 904
+ 255 1
= 906 51
imp 907 89
all 908
imp 909 89
= 5 0
imp 910 911
= 17 0
imp 913 911
= 169 598
imp 915 89
all 916
imp 917 89
v n10
* 5 919
s 920
+ 921 1
= 922 261
imp 923 89
all 924
imp 925 89
+ 266 920
= 127 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 254 934
imp 918 935
all 936
all 937
* 637 5
s 939
= 739 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 112
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 938 954
imp 955 89
imp 956 89
imp 235 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 64 112
imp 966 89
imp 965 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 220 255
imp 973 89
all 974
imp 975 89
imp 913 89
* 255 1
= 978 5
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 976 984
imp 985 89
imp 972 986
imp 987 89
imp 988 89
imp 914 989
imp 990 89
imp 991 89
imp 912 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 319 1000
all 1001
all 1002
= 7 6
imp 1004 89
all 1005
imp 1006 89
= 7 168
imp 1008 89
all 1009
imp 1010 89
imp 1011 1000
+ 591 1
= 1013 51
imp 1014 89
all 1015
imp 1016 89
imp 1017 911
v n11
* 5 1019
s 1020
+ 1021 1
= 1022 261
imp 1023 89
all 1024
imp 1025 89
+ 266 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 254 1034
imp 918 1035
all 1036
all 1037
imp 1038 954
imp 1039 89
imp 1040 89
imp 235 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 967
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
= 220 591
imp 1055 89
all 1056
imp 1057 89
* 591 1
= 1059 5
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 977 1064
imp 1058 1065
imp 1066 89
imp 1054 1067
imp 1068 89
imp 1069 89
imp 914 1070
imp 1071 89
imp 1072 89
imp 1018 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 319 1081
all 1082
hyp
spec 1083 193 1084
spec 1012 1 1085
spec 92 193 1084
mp 1007 1086 1087
gen 1088
intro 1089
all 1012
imp 1002 1091
all 1092
= 7 0
imp 1094 89
all 1095
imp 1096 89
= 128 51
imp 1098 89
all 1099
imp 1100 89
imp 1101 911
* 5 797
s 1103
+ 1104 1
= 1105 261
imp 1106 89
all 1107
imp 1108 89
+ 266 1103
= 127 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1109 1115
imp 1116 89
imp 254 1117
imp 918 1118
all 1119
all 1120
imp 1121 954
imp 1122 89
imp 1123 89
imp 235 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 967
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
= 220 127
imp 1138 89
all 1139
imp 1140 89
* 127 1
= 1142 5
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 977 1147
imp 1141 1148
imp 1149 89
imp 1137 1150
imp 1151 89
imp 1152 89
imp 914 1153
imp 1154 89
imp 1155 89
imp 1102 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1097 1164
all 1165
ind 1002
spec 181 1 1084
imp 97 186
imp 239 1169
= 739 17
imp 1171 89
all 1172
imp 1173 89
= 739 5
imp 1175 89
all 1176
imp 1177 89
imp 108 1178
imp 1174 1179
all 1180
spec 125 193 1084
spec 1181 0 1182
spec 1170 1 1183
mp 1097 1184 1084
spec 97 1 1084
mp 97 1185 1186
mp 180 1168 1187
intro 1188
dne 1189
intro 1190
gen 1191
mp 1166 1167 1192
= 113 51
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
= 340 5
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
= 0 0
imp 1101 1204
imp 911 1204
imp 239 1118
all 1207
all 1208
= 739 222
imp 1210 89
all 1211
imp 1212 89
+ 227 112
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
imp 1221 89
imp 1209 1222
imp 1223 89
imp 1224 89
imp 235 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
= 64 17
imp 1234 89
imp 1233 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 911 89
imp 1241 1147
imp 1141 1242
imp 1243 89
imp 1240 1244
imp 1245 89
imp 1246 89
imp 1206 1247
imp 1248 89
imp 1249 89
imp 1205 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
spec 998 0 1084
imp 1197 1204
imp 191 1204
* 5 764
s 1259
+ 1260 1
= 1261 261
imp 1262 89
all 1263
imp 1264 89
+ 266 1259
= 127 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 254 1273
imp 239 1274
all 1275
all 1276
imp 1277 1222
imp 1278 89
imp 1279 89
imp 235 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
= 64 5
imp 1289 89
imp 1288 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
= 220 112
imp 1296 89
all 1297
imp 1298 89
imp 192 1203
imp 1299 1300
imp 1301 89
imp 1295 1302
imp 1303 89
imp 1304 89
imp 1258 1305
imp 1306 89
imp 1307 89
imp 1257 1308
imp 1309 89
spec 1253 1 1084
refl 0
law 1312
intro 1313
mp 1257 1084 1314
mp 1258 1084 1314
imp 239 847
all 1317
all 1318
imp 1319 279
imp 1320 89
imp 1321 89
imp 235 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 56 89
imp 1330 1331
imp 1332 89
spec 1293 51 1084
spec 290 17 1084
mp 1330 1084 1335
spec 56 1 1084
mp 56 1336 1337
intro 1338
mp 1333 1334 1339
intro 1340
mp 1295 1084 1341
intro 1084
intro 1343
mp 1301 1342 1344
intro 1345
mp 1304 1316 1346
intro 1347
mp 1307 1315 1348
intro 1349
mp 1310 1311 1350
intro 1351
mp 1255 1256 1352
intro 1353
mp 1000 1084 1354
intro 1355
= 112 0
imp 1357 911
= 64 127
imp 1359 89
imp 1049 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1357 89
imp 1366 1064
imp 1058 1367
imp 1368 89
imp 1365 1369
imp 1370 89
imp 1371 89
imp 1358 1372
imp 1373 89
imp 1374 89
imp 1018 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
+ 598 1
= 1384 51
imp 1385 89
all 1386
imp 1387 89
imp 1388 911
v n12
* 5 1390
s 1391
+ 1392 1
= 1393 261
imp 1394 89
all 1395
imp 1396 89
+ 266 1391
= 127 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 254 1405
imp 918 1406
all 1407
all 1408
imp 1409 954
imp 1410 89
imp 1411 89
imp 235 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 967
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
= 220 598
imp 1426 89
all 1427
imp 1428 89
* 598 1
= 1430 5
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 977 1435
imp 1429 1436
imp 1437 89
imp 1425 1438
imp 1439 89
imp 1440 89
imp 914 1441
imp 1442 89
imp 1443 89
imp 1389 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 502 1452
spec 1453 1 1084
+ 222 1
= 1455 17
imp 1456 89
all 1457
imp 1458 89
= 7 222
imp 1460 89
all 1461
imp 1462 89
* 51 17
s 1464
= 169 1465
imp 1466 89
all 1467
imp 1468 89
+ 1465 1
= 1470 5
imp 1471 89
all 1472
imp 1473 89
imp 1474 186
imp 1469 1475
s 55
spec 1181 1477 1182
spec 1476 5 1478
= 193 1477
= 6 1
imp 1481 186
spec 110 193 1084
spec 1482 1477 1483
= 1 222
= 222 1
+ 1 51
spec 15 1 1084
spec 14 51 1488
+ 5 51
= 1 1490
= 1490 1
+ 1 0
s 1493
+ 5 0
s 1495
= 1496 193
add0 1
law 1498
refl 1494
law 1500
subst 1497 1493 1 1499 1501
addS 1 0
law 1503
subst 1492 1494 193 1502 1504
refl 1487
law 1506
subst 1491 1487 193 1505 1507
= 222 193
refl 1477
law 1510
subst 1509 55 1 1337 1511
subst 1486 193 1487 1508 1512
subst 1486 1487 298 1489 1513
subst 1485 1477 298 1514 1511
subst 1481 1487 298 1489 1508
subst 1481 298 1477 1515 1516
mp 1480 1484 1517
mp 1463 1479 1518
* 127 5
+ 1520 1
= 1521 17
imp 1522 89
all 1523
imp 1524 89
= 1455 1520
imp 1526 89
all 1527
imp 1528 89
* 255 17
= 1470 1530
imp 1531 89
all 1532
imp 1533 89
+ 1530 1
= 1535 5
imp 1536 89
all 1537
imp 1538 89
imp 1539 1474
imp 1534 1540
* 51 112
s 1542
+ 1543 1
= 1544 17
imp 1545 89
all 1546
imp 1547 89
= 1544 5
imp 1549 89
all 1550
imp 1551 89
imp 108 1552
imp 1548 1553
all 1554
spec 125 1477 1084
spec 1555 340 1556
spec 1541 5 1557
* 255 5
= 1470 1559
imp 1560 89
all 1561
imp 1562 89
imp 108 1563
imp 302 1564
imp 976 1565
* 591 5
= 1470 1567
imp 1568 89
all 1569
imp 1570 89
imp 108 1571
imp 302 1572
imp 1058 1573
all 1574
= 1470 148
imp 1576 89
all 1577
imp 1578 89
imp 108 1579
imp 302 1580
imp 1299 1581
all 1582
all 1583
spec 314 51 1084
spec 1584 112 1585
spec 1575 1 1586
spec 1566 1 1587
imp 1101 89
= 906 5
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
= 7 255
imp 1595 89
all 1596
imp 1597 89
imp 1594 1598
spec 321 112 1084
spec 1599 51 1600
mp 1589 1601 1084
mp 1141 1588 1602
= 0 1
imp 1604 89
imp 1605 331
imp 97 1606
spec 210 0 1084
spec 1607 1 1608
mp 97 1609 1186
= 17 1
= 1142 0
= 1 5
refl 1
law 1614
subst 1613 1 0 1084 1615
mul0 112
law 1617
subst 1612 0 1 1616 1618
= 1 1520
refl 340
law 1621
subst 1620 340 5 1084 1622
subst 1611 340 0 1619 1623
mp 911 1084 1624
intro 1625
subst 191 0 1 1084 1313
mp 191 1626 1627
intro 1628
mp 1605 1610 1629
mp 331 1603 1630
spec 92 1 1084
mp 92 1631 1632
mp 1529 1558 1633
= 1520 1
imp 1635 1539
spec 110 340 1084
spec 1636 5 1637
mp 1199 1638 1084
mp 1525 1634 1639
mp 1459 1519 1640
mp 319 1454 1641
= 127 0
imp 1643 911
= 64 255
imp 1645 89
imp 1420 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1643 89
imp 1652 1435
imp 1429 1653
imp 1654 89
imp 1651 1655
imp 1656 89
imp 1657 89
imp 1644 1658
imp 1659 89
imp 1660 89
imp 1389 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
+ 764 1
= 1670 51
imp 1671 89
all 1672
imp 1673 89
imp 1674 911
= 255 0
imp 1676 911
v n13
* 5 1678
s 1679
+ 1680 1
= 1681 261
imp 1682 89
all 1683
imp 1684 89
+ 266 1679
= 127 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
imp 254 1693
imp 918 1694
all 1695
all 1696
imp 1697 954
imp 1698 89
imp 1699 89
imp 235 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 64 591
imp 1709 89
imp 1708 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
= 220 764
imp 1716 89
all 1717
imp 1718 89
imp 1676 89
* 764 1
= 1721 5
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1719 1727
imp 1728 89
imp 1715 1729
imp 1730 89
imp 1731 89
imp 1677 1732
imp 1733 89
imp 1734 89
imp 1675 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
+ 797 1
= 1744 51
imp 1745 89
all 1746
imp 1747 89
imp 1748 911
= 591 0
imp 1750 911
v n14
* 5 1752
s 1753
+ 1754 1
= 1755 261
imp 1756 89
all 1757
imp 1758 89
+ 266 1753
= 127 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 254 1767
imp 918 1768
all 1769
all 1770
imp 1771 954
imp 1772 89
imp 1773 89
imp 235 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 64 598
imp 1783 89
imp 1782 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
= 220 797
imp 1790 89
all 1791
imp 1792 89
imp 1750 89
* 797 1
= 1795 5
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1793 1801
imp 1802 89
imp 1789 1803
imp 1804 89
imp 1805 89
imp 1751 1806
imp 1807 89
imp 1808 89
imp 1749 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
= 382 0
imp 1674 1818
imp 1676 1818
s 797
= 169 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 1694
all 1826
all 1827
s 598
s 1829
* 1830 5
s 1831
= 739 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 112
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
imp 1845 89
imp 1828 1846
imp 1847 89
imp 1848 89
imp 235 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 1710
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 1729
imp 1863 89
imp 1864 89
imp 1820 1865
imp 1866 89
imp 1867 89
imp 1819 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
spec 1815 168 1084
= 168 0
imp 1388 1875
imp 1643 1875
s 764
= 169 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 1406
all 1883
all 1884
s 863
* 1886 5
s 1887
= 739 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 112
= 17 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1901 89
imp 1885 1902
imp 1903 89
imp 1904 89
imp 235 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
* 1 17
= 1914 255
imp 1915 89
imp 1913 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
= 1430 17
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1652 1926
imp 1429 1927
imp 1928 89
imp 1921 1929
imp 1930 89
imp 1931 89
imp 1877 1932
imp 1933 89
imp 1934 89
imp 1876 1935
imp 1936 89
spec 1871 5 1084
mp 1388 1084 1084
intro 1939
dne 1940
intro 1941
mp 1876 1084 1942
mp 1643 1084 1084
intro 1944
dne 1945
intro 1946
mp 1877 1084 1947
= 169 1829
imp 1949 89
all 1950
imp 1951 89
imp 1952 1035
all 1953
all 1954
* 112 797
s 1956
+ 1957 1
s 637
* 1959 5
s 1960
= 1958 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 1956
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
imp 1974 89
imp 1955 1975
imp 1976 89
imp 1977 89
imp 235 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
* 1 591
* 1987 5
= 1988 127
imp 1989 89
imp 1986 1990
imp 1991 89
spec 1919 1987 1084
= 169 764
imp 1994 89
all 1995
imp 1996 89
imp 1997 1406
all 1998
all 1999
* 863 5
s 2001
= 739 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 112
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 2000 2016
imp 2017 89
imp 2018 89
imp 235 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
* 112 919
s 2028
+ 2029 1
= 2030 1888
imp 2031 89
all 2032
imp 2033 89
+ 1893 2028
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 1885 2043
imp 2044 89
imp 2045 89
imp 235 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2027 2054
imp 757 1694
all 2056
all 2057
imp 2058 851
imp 2059 89
imp 2060 89
imp 235 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 867 1694
all 2070
all 2071
* 112 1019
s 2073
+ 2074 1
= 2075 876
imp 2076 89
all 2077
imp 2078 89
+ 881 2073
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 2072 2088
imp 2089 89
imp 2090 89
imp 235 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2069 2099
all 2100
spec 904 591 1084
spec 2101 17 2102
spec 2055 1 2103
mp 1049 2104 1084
mp 1986 1084 2105
* 832 17
= 2107 1
* 591 64
* 5 17
* 598 2110
= 2111 1
* 591 112
= 2111 1430
refl 2109
law 2115
subst 2114 64 112 1084 2116
subst 2112 2113 127 1084 2117
* 5 591
* 1 2119
= 1 2111
* 1 1567
* 598 17
* 5 2123
= 2124 59
* 1 598
= 1430 2126
spec 66 591 1084
spec 2127 5 2128
refl 2122
law 2130
subst 2125 1567 2119 2129 2131
* 832 1
* 5 1430
= 2133 2134
spec 86 1 1084
spec 85 591 2136
spec 2135 5 2137
* 1059 5
* 598 5
* 2140 17
= 2141 1914
spec 2127 1 2128
refl 2139
law 2144
subst 2142 1059 1987 2143 2145
= 1 2141
* 2140 1
* 598 59
= 2148 2149
* 764 5
* 2151 1
* 764 59
= 2152 2153
all 2154
spec 86 591 1084
spec 2155 1 2156
spec 2150 5 2157
subst 2147 2139 2109 2158 2145
subst 2112 2139 1988 2146 2159
subst 2112 1988 2122 2138 2160
subst 2112 2122 2120 2132 2161
subst 2121 2109 2120 2162 2116
subst 2108 2122 2120 2132 2138
subst 2108 2120 2109 2163 2164
subst 2108 2109 127 2118 2165
mp 1989 2106 2166
intro 2167
mp 1992 1993 2168
intro 2169
mp 1921 1084 2170
mp 1429 1084 1084
= 255 1
= 1430 0
= 1 127
refl 112
law 2176
subst 2175 112 0 1084 2177
mul0 591
law 2179
subst 2174 0 112 2178 2180
* 598 127
= 1 2182
refl 2113
law 2184
subst 2183 2113 127 1084 2185
subst 2173 2113 0 2181 2186
mp 1643 1084 2187
intro 2188
mp 1366 2172 2189
intro 2190
intro 2191
mp 1928 2171 2192
intro 2193
mp 1931 1948 2194
intro 2195
mp 1934 1943 2196
intro 2197
mp 1937 1938 2198
intro 2199
mp 1873 1874 2200
intro 2201
intro 2202
mp 966 1084 1084
intro 2204
intro 2205
mp 1050 1084 2206
intro 2207
dne 2208
mp 966 2203 2209
intro 2210
mp 1049 1084 1084
intro 2212
intro 2213
mp 1050 1084 2214
intro 2215
dne 2216
mp 1049 2211 2217
intro 2218
mp 1051 2219 1084
mp 1817 1084 2220
intro 2221
gen 2222
mp 1053 1084 2223
intro 2224
dne 2225
intro 2226
mp 1066 1084 1084
intro 2228
intro 2229
mp 1068 1084 2230
intro 2231
dne 2232
mp 1066 2227 2233
intro 2234
mp 1054 1084 1084
intro 2236
intro 2237
mp 1068 1084 2238
intro 2239
dne 2240
mp 1054 2235 2241
intro 2242
mp 1069 1084 1084
intro 2244
intro 2245
mp 1071 1084 2246
intro 2247
dne 2248
mp 1069 2243 2249
intro 2250
mp 914 1084 1084
intro 2252
intro 2253
mp 1071 1084 2254
intro 2255
dne 2256
mp 914 2251 2257
intro 2258
mp 1072 1084 1084
intro 2260
intro 2261
mp 1074 1084 2262
intro 2263
dne 2264
mp 1072 2259 2265
intro 2266
mp 1018 1084 1084
intro 2268
intro 2269
mp 1074 1084 2270
intro 2271
dne 2272
mp 1018 2267 2273
intro 2274
mp 1075 2275 1084
mp 1743 1084 2276
intro 2277
gen 2278
mp 1077 1084 2279
intro 2280
dne 2281
mp 1669 1084 2282
intro 2283
gen 2284
mp 1080 1642 2285
intro 2286
dne 2287
mp 1383 1084 2288
intro 2289
gen 2290
mp 1201 1084 2291
intro 2292
dne 2293
mp 1000 1084 2294
intro 2295
mp 1203 1356 2296
intro 2297
dne 2298
mp 1000 1084 2299
intro 2300
mp 191 1084 1084
intro 2302
dne 2303
intro 2304
intro 2305
mp 1301 1342 2306
intro 2307
mp 1304 1316 2308
intro 2309
mp 1307 1315 2310
intro 2311
mp 1310 1311 2312
intro 2313
mp 1255 1256 2314
intro 2315
mp 1000 1084 2316
intro 2317
mp 192 2301 2318
intro 2319
dne 2320
mp 1000 1084 2321
intro 2322
= 220 51
imp 2324 89
all 2325
imp 2326 89
spec 181 51 1084
= 220 5
imp 2329 89
all 2330
imp 2331 89
imp 709 2332
imp 1141 2333
= 220 17
imp 2335 89
all 2336
imp 2337 89
imp 108 2332
imp 2338 2339
all 2340
spec 125 219 1084
spec 2341 17 2342
spec 2334 51 2343
mp 1299 2344 1084
mp 1197 2345 1084
mp 2327 2328 2346
intro 2347
dne 2348
intro 2349
intro 2350
mp 1301 1342 2351
intro 2352
mp 1304 1316 2353
intro 2354
mp 1307 1315 2355
intro 2356
mp 1310 1311 2357
intro 2358
mp 1255 1256 2359
intro 2360
mp 1000 1084 2361
intro 2362
mp 1198 2323 2363
intro 2364
dne 2365
intro 2366
= 7 127
imp 2368 89
all 2369
imp 2370 89
imp 2371 1452
spec 2372 1 1084
imp 121 186
imp 814 2374
spec 1181 5 1182
spec 2375 17 2376
mp 319 2377 1084
= 739 6
imp 2379 89
all 2380
imp 2381 89
imp 2382 121
spec 217 5 1084
spec 2383 17 2384
mp 660 2385 1084
mp 458 2378 2386
mp 502 2373 2387
intro 2388
gen 2389
mp 1083 2367 2390
intro 2391
gen 2392
intro 2393
gen 2394
mp 1093 1193 2395
mp 1003 1090 2396
gen 2397
intro 2398
imp 1952 1274
all 2400
all 2401
* 127 591
s 2403
+ 2404 1
= 2405 1961
imp 2406 89
all 2407
imp 2408 89
+ 1966 2403
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 2402 2418
imp 2419 89
imp 2420 89
imp 235 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 1882 1118
all 2430
all 2431
* 255 598
s 2433
+ 2434 1
= 2435 1888
imp 2436 89
all 2437
imp 2438 89
+ 1893 2433
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 2432 2448
imp 2449 89
imp 2450 89
imp 235 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
= 7 460
imp 2460 89
all 2461
imp 2462 89
* 1 460
+ 2464 5
= 591 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 254
imp 1882 2473
all 2474
all 2475
imp 2476 89
imp 2447 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 607 254
imp 1825 2485
all 2486
all 2487
imp 2488 89
imp 1845 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
* 17 127
= 797 766
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 763 2503
imp 2504 89
imp 2505 254
imp 757 2506
all 2507
all 2508
imp 2509 89
imp 753 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
all 2518
all 2519
spec 789 5 1084
spec 2520 1 2521
spec 787 382 2522
spec 2497 2498 2523
imp 1825 935
all 2525
all 2526
* 591 764
s 2528
+ 2529 1
= 2530 1832
imp 2531 89
all 2532
imp 2533 89
+ 1837 2528
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 2527 2543
imp 2544 89
imp 2545 89
imp 235 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
s 919
= 169 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 1035
all 2560
all 2561
* 598 797
s 2563
+ 2564 1
s 1878
* 2566 5
s 2567
= 2565 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 2563
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2562 2582
imp 2583 89
imp 2584 89
imp 235 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 112 228
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 226 2598
imp 2599 89
= 255 247
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 245 2605
imp 2606 89
= 255 927
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 926 2612
imp 2613 89
imp 2607 2614
imp 1825 2615
all 2616
all 2617
= 112 2535
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2534 2623
imp 2624 89
imp 2625 89
imp 2618 2626
imp 2627 89
imp 2628 89
imp 2600 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
spec 2591 5 1084
spec 2632 1 1084
= 220 1543
imp 2637 89
all 2638
imp 2639 89
* 1 1543
+ 2641 51
= 127 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
= 298 863
imp 2650 89
all 2651
imp 2652 89
= 298 1829
imp 2654 89
all 2655
imp 2656 89
* 51 127
s 2658
= 7 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 5
= 255 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
= 7 1465
imp 2673 89
all 2674
imp 2675 89
* 1 1465
+ 2677 5
= 112 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2672 2685
imp 2657 2686
spec 2475 0 1084
spec 2687 51 2688
spec 326 255 1084
mp 2653 2689 2690
mp 2649 2691 1084
mp 235 1084 2692
= 5 598
imp 2694 89
* 259 255
s 2696
= 1105 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 1103
= 591 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
+ 259 1
= 2711 1878
imp 2712 89
all 2713
imp 2714 89
s 382
+ 2716 1
= 2717 1821
imp 2718 89
all 2719
imp 2720 89
* 2716 591
s 2722
= 7 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 5
= 598 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
* 2716 127
s 2737
= 7 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 5
= 255 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2736 2751
imp 2721 2752
* 1 764
imp 773 2472
imp 2559 2755
all 2756
spec 2757 6 1084
spec 2753 2754 2758
= 2717 6
imp 2760 89
all 2761
imp 2762 89
imp 1178 2763
spec 175 6 1084
spec 2764 598 2765
mp 1997 2766 1084
mp 2715 2759 2767
= 739 797
imp 2769 89
all 2770
imp 2771 89
* 382 591
s 2773
= 7 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 5
= 598 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
= 922 2723
imp 2788 89
all 2789
imp 2790 89
+ 2728 920
= 598 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2791 2797
imp 2798 89
imp 2787 2799
imp 2772 2800
= 169 919
imp 2802 89
all 2803
imp 2804 89
* 259 598
s 2806
= 1022 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 1020
= 764 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
imp 773 2820
imp 2805 2821
all 2822
spec 2823 5 1084
spec 2801 1 2824
mp 1997 2825 1084
all 2757
s 1019
= 169 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 807
all 2833
all 2834
= 739 1821
imp 2836 89
all 2837
imp 2838 89
imp 698 2787
imp 2839 2840
imp 2835 2841
s 1390
= 169 2843
imp 2844 89
all 2845
imp 2846 89
* 168 797
s 2848
= 7 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 5
= 919 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2862 773
imp 2847 2863
all 2864
all 2865
imp 2472 773
imp 2559 2867
imp 2866 2868
all 2869
* 168 919
s 2871
= 7 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 5
= 1019 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 806
imp 590 2886
all 2887
all 2888
imp 607 806
imp 814 2890
imp 2889 2891
all 2892
all 2893
* 168 1019
s 2895
= 7 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 5
= 1390 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
= 919 600
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 597 2914
imp 2915 89
imp 2909 2916
imp 590 2917
all 2918
all 2919
= 764 717
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 715 2925
imp 2926 89
imp 2927 2862
imp 814 2928
imp 2920 2929
all 2930
all 2931
all 2932
* 168 1390
s 2934
= 7 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 5
= 1678 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 607
imp 590 2949
all 2950
all 2951
imp 821 2885
imp 814 2953
imp 2952 2954
all 2955
all 2956
all 2957
all 2958
= 1752 799
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 796 2964
imp 2965 89
imp 2966 607
imp 590 2967
all 2968
all 2969
= 1390 600
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 597 2975
imp 2976 89
imp 821 2977
imp 814 2978
imp 2970 2979
all 2980
all 2981
all 2982
all 2983
all 2984
spec 830 255 1084
spec 2985 127 2986
spec 2959 112 2987
spec 2933 17 2988
spec 2894 1829 2989
spec 2870 5 2990
spec 2842 1 2991
mp 2827 2992 1084
mp 1882 2993 1084
mp 254 2994 1084
mp 2472 2826 2995
mp 2710 2768 2996
intro 2997
= 25 764
imp 2999 89
all 3000
imp 3001 89
imp 1611 89
imp 3003 1178
imp 121 3004
spec 210 5 1084
spec 3005 598 3006
spec 2383 598 2384
mp 1882 3008 1084
mp 3002 3007 3009
mp 2695 3010 1084
mp 1997 2998 3011
mp 1117 1084 3012
intro 3013
* 17 919
s 3015
+ 3016 1
s 6
* 3018 127
s 3019
= 3017 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 3015
= 255 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
= 1 17
refl 5
law 3035
subst 3034 5 598 1084 3036
s 1821
* 3038 127
s 3039
= 922 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 920
= 255 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
* 1878 112
s 3054
= 7 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 5
= 127 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
+ 1829 1
= 3069 3055
imp 3070 89
all 3071
imp 3072 89
+ 3060 598
= 127 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
+ 1878 1
* 1821 127
s 3083
= 3082 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 764
= 255 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
= 7 3084
imp 3098 89
all 3099
imp 3100 89
+ 3089 5
= 255 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
= 598 1
imp 3109 3110
imp 3097 3111
* 2555 255
s 3113
= 169 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 17
= 591 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
= 7 3114
imp 3128 89
all 3129
imp 3130 89
+ 3119 5
= 591 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3131 3137
imp 3138 89
imp 3139 104
imp 3127 3140
all 3141
= 169 2774
imp 3143 89
all 3144
imp 3145 89
+ 2779 17
= 598 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
imp 2787 104
imp 3154 3155
all 3156
all 3157
= 764 541
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 539 3163
imp 3164 89
= 764 691
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 690 3170
imp 3171 89
imp 3172 104
imp 3165 3173
all 3174
all 3175
all 3176
spec 704 112 1084
spec 3177 17 3178
spec 3158 598 3179
spec 3142 591 3180
spec 3112 1 3181
* 1878 255
s 3183
= 3069 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 598
= 591 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
= 3082 1878
imp 3198 89
all 3199
imp 3200 89
+ 1821 1
= 3202 1821
imp 3203 89
all 3204
imp 3205 89
* 1821 591
s 3207
= 7 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 5
= 598 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 3221 3109
imp 3206 3222
spec 2757 598 1084
spec 3223 591 3224
spec 92 1829 1084
mp 3201 3225 3226
mp 3197 3227 1084
mp 3081 3182 3228
= 169 504
imp 3230 89
all 3231
imp 3232 89
* 1 504
+ 3234 17
= 255 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
subst 3242 5 598 1084 1084
mp 3068 3229 3243
subst 3053 591 1 3244 1084
subst 3033 598 5 3037 3245
mp 1117 1084 3246
intro 3247
mp 2695 3014 3248
intro 3249
dne 3250
intro 3251
intro 3252
gen 3253
gen 3254
mp 2432 1084 3255
mp 2447 3256 1084
intro 3257
mp 2450 2693 3258
intro 3259
mp 2453 2636 3260
intro 3261
mp 2634 2635 3262
intro 3263
intro 3264
mp 2476 1084 1084
intro 3266
intro 3267
mp 2478 1084 3268
intro 3269
dne 3270
mp 2476 3265 3271
intro 3272
mp 2447 1084 1084
intro 3274
intro 3275
mp 2478 1084 3276
intro 3277
dne 3278
mp 2447 3273 3279
intro 3280
mp 2479 3281 1084
mp 2593 1084 3282
intro 3283
gen 3284
mp 2481 1084 3285
intro 3286
dne 3287
mp 2554 1084 3288
intro 3289
gen 3290
mp 2484 2524 3291
intro 3292
dne 3293
intro 3294
mp 753 1084 1084
intro 3296
intro 3297
mp 852 1084 3298
intro 3299
dne 3300
mp 753 3295 3301
intro 3302
mp 850 1084 1084
intro 3304
intro 3305
mp 852 1084 3306
intro 3307
dne 3308
mp 850 3303 3309
intro 3310
mp 853 1084 1084
intro 3312
intro 3313
mp 855 1084 3314
intro 3315
dne 3316
mp 853 3311 3317
intro 3318
mp 235 1084 1084
intro 3320
intro 3321
mp 855 1084 3322
intro 3323
dne 3324
mp 235 3319 3325
intro 3326
mp 856 3327 1084
mp 2459 1084 3328
intro 3329
gen 3330
mp 858 1084 3331
intro 3332
dne 3333
mp 2429 1084 3334
intro 3335
gen 3336
mp 861 1084 3337
intro 3338
dne 3339
intro 3340
gen 3341
gen 3342
gen 3343
mp 905 2399 3344
intro 3345
* 382 598
s 3347
= 7 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 5
= 764 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
imp 3361 89
all 3362
imp 806 89
all 3364
imp 3365 89
= 919 247
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 245 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
all 3376
spec 419 591 1084
spec 3377 255 3378
spec 3366 5 3379
= 169 3348
imp 3381 89
all 3382
imp 3383 89
+ 3353 17
= 764 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3384 3390
imp 3391 89
* 292 764
s 3393
= 7 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 5
= 797 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
= 169 463
imp 3408 89
all 3409
imp 3410 89
* 1 463
+ 3412 17
= 591 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
= 7 463
imp 3421 89
all 3422
imp 3423 89
+ 3412 5
= 591 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
* 292 591
s 3433
= 169 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 17
= 598 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
= 7 3434
imp 3448 89
all 3449
imp 3450 89
+ 3439 5
= 598 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3459 104
imp 3447 3460
* 637 598
s 3462
= 169 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 17
= 764 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 3463
imp 3477 89
all 3478
imp 3479 89
+ 3468 5
= 764 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 104
imp 3476 3489
all 3490
* 382 764
s 3492
= 169 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 17
= 797 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 7 3493
imp 3507 89
all 3508
imp 3509 89
+ 3498 5
= 797 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 104
imp 3506 3519
all 3520
all 3521
= 919 541
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 539 3527
imp 3528 89
= 919 691
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 690 3534
imp 3535 89
imp 3536 104
imp 3529 3537
all 3538
all 3539
all 3540
spec 704 255 1084
spec 3541 127 3542
spec 3522 17 3543
spec 3491 1 3544
spec 3461 5 3545
= 739 127
imp 3547 89
all 3548
imp 3549 89
= 293 255
imp 3551 89
all 3552
imp 3553 89
imp 3407 3459
imp 3554 3555
imp 757 2863
all 3557
spec 3558 17 1084
spec 3556 1 3559
mp 3550 3560 1084
mp 3361 3561 1084
mp 3432 3546 3562
mp 3420 3563 1084
subst 3407 1 5 3564 1084
mp 3392 1084 3565
intro 3566
gen 3567
mp 3363 3380 3568
intro 3569
dne 3570
intro 3571
intro 3572
intro 3573
gen 3574
gen 3575
gen 3576
gen 3577
gen 3578
gen 3579
gen 3580
mp 831 3346 3581
intro 3582
imp 447 367
imp 331 3584
all 3585
+ 255 17
+ 3587 1
= 3588 5
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 331 3596
imp 3597 89
imp 3598 89
all 3599
+ 591 112
+ 3601 1
= 3602 5
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 370 3607
imp 3608 89
imp 3609 89
imp 331 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
spec 380 113 1084
spec 3615 5 3616
= 293 940
imp 3618 89
all 3619
imp 3620 89
+ 945 127
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 806 254
imp 918 3630
all 3631
all 3632
imp 3633 89
imp 3629 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 773 724
imp 757 3643
all 3644
all 3645
imp 3646 89
all 3647
= 8 255
imp 3649 89
all 3650
imp 3651 89
imp 3652 367
imp 331 3653
all 3654
= 1013 5
imp 3656 89
all 3657
imp 3658 89
imp 806 724
imp 918 3660
all 3661
all 3662
imp 3663 89
all 3664
imp 3665 89
imp 3659 3666
imp 3655 3667
imp 331 3668
= 1384 5
imp 3670 89
all 3671
imp 3672 89
imp 2862 724
imp 590 3674
all 3675
all 3676
imp 3677 89
all 3678
imp 3679 89
imp 3673 3680
imp 370 3681
imp 331 3682
all 3683
= 1670 5
imp 3685 89
all 3686
imp 3687 89
= 1019 600
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 597 3693
imp 3694 89
imp 3695 724
imp 590 3696
all 3697
all 3698
imp 3699 89
all 3700
imp 3701 89
imp 3688 3702
imp 370 3703
imp 331 3704
all 3705
all 3706
spec 737 127 1084
spec 3707 112 3708
spec 3684 17 3709
spec 3669 1 3710
mp 331 3711 1084
mp 3586 3712 1084
= 906 3587
imp 3714 89
all 3715
imp 3716 89
= 1013 3601
imp 3718 89
all 3719
imp 3720 89
imp 3606 3659
imp 3721 3722
= 1384 17
imp 3724 89
all 3725
imp 3726 89
imp 108 3673
imp 3727 3728
all 3729
+ 127 5
spec 125 127 1084
spec 3730 3731 3732
spec 3723 1 3733
= 3731 3731
spec 3715 5 1084
refl 3731
law 3737
mp 3735 3736 3738
intro 3739
mp 3717 3734 3740
mp 3592 3741 1084
mp 1593 3713 3742
+ 637 1
= 3744 2002
imp 3745 89
all 3746
imp 3747 89
+ 2007 255
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 2862 254
imp 1997 3757
all 3758
all 3759
imp 3760 89
imp 3756 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
* 637 112
s 3770
= 293 3771
imp 3772 89
all 3773
imp 3774 89
* 1 3771
+ 3776 127
= 5 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3775 3782
imp 3783 89
= 127 2465
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 2463 3789
imp 3790 89
= 112 2465
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 2463 3796
imp 3797 89
imp 3791 3798
imp 918 3799
all 3800
all 3801
imp 3802 89
imp 3784 3803
imp 3804 89
imp 3805 89
all 3806
imp 3652 495
imp 331 3808
all 3809
= 8 591
imp 3811 89
all 3812
imp 3813 89
imp 3814 576
imp 331 3815
all 3816
* 863 127
s 3818
= 169 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 17
= 5 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
= 255 600
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 597 3837
imp 3838 89
imp 3839 614
imp 1997 3840
all 3841
all 3842
imp 3843 89
imp 3832 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 363 3849
imp 3817 3850
imp 572 3851
imp 363 451
imp 331 3853
all 3854
= 5 3413
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3411 3860
imp 3861 89
= 591 766
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 763 3867
imp 3868 89
= 112 766
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 763 3874
imp 3875 89
imp 3869 3876
imp 590 3877
all 3878
all 3879
imp 3880 89
imp 3862 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 447 3886
imp 3855 3887
imp 443 3888
all 3889
spec 630 1 1084
spec 629 5 3891
spec 3890 112 3892
spec 3852 17 3893
mp 302 3894 1084
mp 3810 3895 1084
= 3602 17
imp 3897 89
all 3898
imp 3899 89
= 113 3601
imp 3901 89
all 3902
imp 3903 89
+ 598 127
= 128 3905
imp 3906 89
all 3907
imp 3908 89
+ 3905 1
= 3910 5
imp 3911 89
all 3912
imp 3913 89
imp 3914 709
imp 3909 3915
= 906 17
imp 3917 89
all 3918
imp 3919 89
imp 108 1593
imp 3920 3921
all 3922
spec 125 17 1084
spec 3923 3587 3924
spec 3916 5 3925
+ 17 255
= 3927 3587
spec 3902 255 1084
+ 1 112
= 113 3930
spec 15 17 1084
spec 3931 255 3932
mp 3928 3929 3933
intro 3934
mp 3904 3926 3935
mp 3900 3936 1084
mp 117 3896 3937
+ 863 1
* 1829 5
s 3940
= 3939 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 591
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
= 169 797
imp 3955 89
all 3956
imp 3957 89
imp 2885 254
imp 3958 3959
all 3960
all 3961
imp 3962 89
imp 3954 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
spec 3969 1 1084
imp 806 3798
imp 918 3973
all 3974
all 3975
imp 3976 89
imp 3784 3977
imp 3978 89
spec 3764 17 1084
mp 3784 1084 1084
= 739 764
imp 3982 89
all 3983
imp 3984 89
= 255 2780
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 2778 3990
imp 3991 89
= 127 2780
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 2778 3997
imp 3998 89
imp 3992 3999
imp 3985 4000
= 255 766
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 763 4006
imp 4007 89
imp 3869 4008
imp 3958 4009
all 4010
spec 4011 5 1084
spec 4001 1 4012
mp 918 4013 1084
* 382 797
s 4015
= 7 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 5
= 919 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
imp 4029 3992
imp 3985 4030
imp 2885 3869
imp 3958 4032
all 4033
spec 4034 5 1084
spec 4031 1 4035
mp 918 4036 1084
mp 806 4037 1084
mp 3791 4014 4038
intro 4039
intro 4040
gen 4041
gen 4042
mp 3976 3981 4043
intro 4044
mp 3979 3980 4045
intro 4046
mp 3766 3972 4047
intro 4048
intro 4049
mp 3802 1084 1084
intro 4051
intro 4052
mp 3804 1084 4053
intro 4054
dne 4055
mp 3802 4050 4056
intro 4057
intro 3981
intro 4059
mp 3804 1084 4060
intro 4061
dne 4062
mp 3784 4058 4063
intro 4064
mp 3805 4065 1084
mp 3971 1084 4066
intro 4067
gen 4068
mp 3807 3938 4069
intro 4070
dne 4071
mp 3769 1084 4072
intro 4073
gen 4074
mp 3648 3743 4075
intro 4076
dne 4077
intro 4078
mp 3592 1084 1084
intro 4080
intro 4081
mp 3594 1084 4082
intro 4083
dne 4084
mp 3592 4079 4085
intro 4086
mp 3586 1084 1084
intro 4088
intro 4089
mp 3594 1084 4090
intro 4091
dne 4092
mp 3586 4087 4093
intro 4094
mp 3595 1084 1084
intro 4096
intro 4097
mp 3597 1084 4098
intro 4099
dne 4100
mp 3595 4095 4101
intro 4102
mp 331 1084 1084
intro 4104
intro 4105
mp 3597 1084 4106
intro 4107
dne 4108
mp 331 4103 4109
intro 4110
mp 3598 4111 1084
mp 3642 1084 4112
intro 4113
gen 4114
mp 3600 3617 4115
intro 4116
dne 4117
gen 4118
gen 4119
gen 4120
gen 4121
mp 790 3583 4122
intro 4123
= 169 127
imp 4125 89
all 4126
imp 4127 89
imp 773 3798
imp 4128 4129
all 4130
all 4131
imp 4132 89
all 4133
imp 4134 89
imp 363 4135
all 4136
= 25 17
imp 4138 89
all 4139
imp 4140 89
spec 4136 5 1084
spec 92 5 1084
mp 4141 4142 4143
intro 4144
= 169 292
imp 4146 89
all 4147
imp 4148 89
imp 4149 4129
all 4150
all 4151
imp 4152 89
all 4153
imp 4154 89
imp 502 4155
imp 4136 4156
all 4157
= 2 17
imp 4159 89
all 4160
imp 4161 89
imp 239 725
all 4163
all 4164
imp 4165 89
all 4166
imp 4167 89
imp 4162 4168
ind 4136
= 0 247
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 245 4175
imp 4176 89
imp 2472 4177
imp 239 4178
all 4179
all 4180
spec 4166 0 1084
= 169 17
imp 4183 89
all 4184
imp 4185 89
spec 181 5 1084
= 739 0
imp 4188 89
all 4189
imp 4190 89
imp 97 1178
imp 4191 4192
= 293 17
imp 4194 89
all 4195
imp 4196 89
= 293 5
imp 4198 89
all 4199
imp 4200 89
imp 108 4201
imp 4197 4202
all 4203
spec 125 6 1084
spec 4204 0 4205
spec 4193 5 4206
mp 239 4207 1084
spec 97 5 1084
mp 4162 4208 4209
mp 4186 4187 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
mp 4181 4182 4217
intro 4218
intro 4219
mp 4169 4170 4220
mp 363 1084 1084
= 169 637
imp 4223 89
all 4224
imp 4225 89
imp 806 614
imp 4226 4227
all 4228
all 4229
imp 4230 89
all 4231
imp 4232 89
imp 2787 89
all 4234
imp 773 89
all 4236
imp 4237 89
= 797 247
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 245 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
all 4248
spec 419 255 1084
spec 4249 127 4250
spec 4238 5 4251
imp 2862 3876
imp 867 4253
all 4254
all 4255
imp 4256 89
all 4257
imp 4258 89
* 292 255
s 4260
= 169 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 17
= 5 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4008 3876
imp 757 4275
all 4276
all 4277
imp 4278 89
imp 4274 4279
imp 4280 89
imp 4281 89
all 4282
= 298 255
imp 4284 89
all 4285
imp 4286 89
= 59 591
imp 4288 89
all 4289
imp 4290 89
imp 3652 4291
imp 331 4292
all 4293
* 637 591
s 4295
= 169 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 17
= 5 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
= 591 799
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 796 4314
imp 4315 89
= 112 799
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 796 4321
imp 4322 89
imp 4316 4323
imp 918 4324
all 4325
all 4326
imp 4327 89
imp 4309 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 3652 4333
imp 4294 4334
imp 4287 4335
= 298 591
imp 4337 89
all 4338
imp 4339 89
= 59 598
imp 4341 89
all 4342
imp 4343 89
imp 363 4344
imp 331 4345
all 4346
= 5 3385
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 3384 4352
imp 4353 89
= 598 2855
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 2853 4359
imp 4360 89
= 112 2855
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 2853 4366
imp 4367 89
imp 4361 4368
imp 590 4369
all 4370
all 4371
imp 4372 89
imp 4354 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 3814 4378
imp 4347 4379
imp 4340 4380
all 4381
= 764 600
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 597 4387
imp 4388 89
imp 4389 614
imp 590 4390
all 4391
all 4392
imp 4393 89
imp 586 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 363 4399
imp 579 4400
imp 572 4401
all 4402
all 4403
spec 630 5 1084
spec 4404 112 4405
spec 4382 17 4406
spec 4336 1 4407
mp 443 4408 1084
= 8 598
imp 4410 89
all 4411
imp 4412 89
imp 4413 4291
imp 331 4414
spec 4415 1 1084
mp 331 4416 1084
= 128 591
imp 4418 89
all 4419
imp 4420 89
= 25 255
imp 4422 89
all 4423
imp 4424 89
imp 1593 108
imp 4425 4426
spec 125 1 1084
spec 124 112 4428
spec 4427 255 4429
mp 447 4430 1084
mp 4421 4431 1084
mp 3814 4417 4432
intro 4433
intro 4434
gen 4435
mp 454 4409 4436
= 1384 127
imp 4438 89
all 4439
imp 4440 89
imp 3688 108
imp 3002 4442
spec 124 591 4428
spec 4443 112 4444
* 292 598
s 4446
= 7 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 5
= 764 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
= 8 764
imp 4461 89
all 4462
imp 4463 89
imp 4460 4464
= 8 797
imp 4466 89
all 4467
imp 4468 89
imp 806 4469
all 4470
= 8 919
imp 4472 89
all 4473
imp 4474 89
imp 3373 4475
all 4476
all 4477
spec 635 591 1084
spec 4478 255 4479
spec 4471 17 4480
spec 4465 1 4481
mp 2787 4482 1084
mp 4413 4445 4483
mp 4441 4484 1084
mp 447 4437 4485
imp 2885 4323
imp 1952 4487
all 4488
all 4489
imp 4490 89
all 4491
imp 4492 89
spec 4491 1 1084
= 5 255
imp 4495 89
= 739 598
imp 4497 89
all 4498
imp 4499 89
= 591 3511
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 3510 4505
imp 4506 89
= 127 3511
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 3510 4512
imp 4513 89
imp 4507 4514
imp 4500 4515
= 255 2855
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 2853 4521
imp 4522 89
imp 4361 4523
imp 1997 4524
all 4525
spec 4526 5 1084
spec 4516 1 4527
mp 757 4528 1084
* 382 919
s 4530
= 7 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 5
= 1019 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
imp 4544 4507
imp 4500 4545
imp 2909 4361
imp 1997 4547
all 4548
spec 4549 5 1084
spec 4546 1 4550
mp 757 4551 1084
mp 2862 4552 1084
mp 4008 4529 4553
intro 4554
= 25 591
imp 4556 89
all 4557
imp 4558 89
spec 3005 255 3006
spec 2383 255 2384
mp 867 4561 1084
mp 4559 4560 4562
mp 4496 4563 1084
mp 757 4555 4564
mp 3876 1084 4565
intro 4566
* 6 764
s 4568
= 169 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 17
= 127 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
subst 3034 5 255 1084 3036
* 863 797
s 4584
= 7 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 5
= 919 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
* 1829 764
s 4599
= 7 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 5
= 127 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
= 293 4585
imp 4614 89
all 4615
imp 4616 89
+ 4590 127
= 919 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4617 4623
imp 4624 89
* 1829 919
s 4626
= 3744 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 255
= 1019 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
= 7 4627
imp 4641 89
all 4642
imp 4643 89
+ 4632 5
= 1019 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
= 127 1
imp 4652 4653
imp 4640 4654
* 1878 1019
s 4656
= 169 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 17
= 1390 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
= 7 4657
imp 4671 89
all 4672
imp 4673 89
+ 4662 5
= 1390 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 4682 104
imp 4670 4683
all 4684
* 382 1390
s 4686
= 169 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 17
= 1678 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
= 7 4687
imp 4701 89
all 4702
imp 4703 89
+ 4692 5
= 1678 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 104
imp 4700 4713
all 4714
all 4715
= 1752 541
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 539 4721
imp 4722 89
= 1752 691
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 690 4728
imp 4729 89
imp 4730 104
imp 4723 4731
all 4732
all 4733
all 4734
spec 704 797 1084
spec 4735 764 4736
spec 4716 255 4737
spec 4685 112 4738
spec 4655 1 4739
mp 4625 4740 1084
mp 4598 4741 1084
subst 4613 112 1 4742 1084
intro 4743
* 6 919
s 4745
= 169 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 17
= 1019 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
= 1 591
refl 255
law 4761
subst 4760 255 5 4583 4762
subst 4759 5 255 4763 1084
mp 4598 4744 4764
subst 4582 255 5 4583 4765
mp 3876 1084 4766
intro 4767
mp 4496 4567 4768
intro 4769
dne 4770
intro 4771
intro 4772
gen 4773
gen 4774
mp 4256 4494 4775
intro 4776
intro 4777
mp 4278 1084 1084
intro 4779
intro 4780
mp 4280 1084 4781
intro 4782
dne 4783
mp 4278 4778 4784
intro 4785
mp 4274 1084 1084
intro 4787
intro 4788
mp 4280 1084 4789
intro 4790
dne 4791
mp 4274 4786 4792
intro 4793
mp 4281 4794 1084
mp 4493 1084 4795
intro 4796
gen 4797
mp 4283 4486 4798
intro 4799
dne 4800
mp 4259 1084 4801
intro 4802
gen 4803
mp 4235 4252 4804
intro 4805
dne 4806
mp 4233 1084 4807
intro 4808
gen 4809
mp 4134 4222 4810
intro 4811
dne 4812
intro 4813
= 25 168
imp 4815 89
all 4816
imp 4817 89
imp 186 108
imp 4818 4819
spec 124 193 4428
spec 4820 17 4821
spec 102 1 1084
mp 102 4822 4823
mp 502 4824 1084
mp 363 4814 4825
intro 4826
intro 4827
gen 4828
mp 4158 4221 4829
mp 4137 4145 4830
intro 4831
intro 4832
intro 4833
gen 4834
gen 4835
gen 4836
gen 4837
mp 738 4124 4838
intro 4839
+ 549 5
= 4841 255
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 690 4846
imp 4847 89
+ 549 17
= 4849 255
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 539 4854
imp 4855 89
= 739 4261
imp 4857 89
all 4858
imp 4859 89
* 4261 1
+ 4861 112
= 4862 591
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
= 7 4261
imp 4870 89
all 4871
imp 4872 89
+ 4861 5
= 4874 591
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 1611
imp 4869 4882
* 4296 1
+ 4884 17
= 4885 598
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4300 4890
imp 4891 89
= 7 4296
imp 4893 89
all 4894
imp 4895 89
+ 4884 5
= 4897 598
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 104
imp 4892 4905
all 4906
= 661 764
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 660 4912
imp 4913 89
= 388 764
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 386 4919
imp 4920 89
imp 4921 104
imp 4914 4922
all 4923
all 4924
spec 680 127 1084
spec 4925 240 4926
spec 4907 5 4927
spec 4883 1 4928
+ 4266 5
= 591 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4873 4935
imp 4936 89
imp 4937 4881
* 593 1
+ 4939 5
= 4940 598
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 597 4945
imp 4946 89
imp 607 4947
all 4948
= 764 247
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 245 4954
imp 4955 89
= 402 764
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 245 4961
imp 4962 89
imp 4956 4963
all 4964
all 4965
spec 685 127 1084
spec 4966 112 4967
spec 4949 17 4968
spec 4938 5 4969
mp 548 4970 1084
mp 4856 4929 4971
spec 4938 1 4969
mp 698 4973 1084
mp 4848 4972 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 705 4840 4982
intro 4983
mp 245 1084 1084
intro 4985
intro 4986
mp 253 1084 4987
intro 4988
dne 4989
mp 245 1084 4990
mp 251 1084 1084
intro 4992
intro 4993
mp 253 1084 4994
intro 4995
dne 4996
spec 4851 1 1084
* 507 5
+ 4999 17
= 5000 1
= 1 255
refl 127
law 5003
subst 5002 127 247 1084 5004
= 5000 42
= 549 540
spec 66 241 1084
spec 5007 1 5008
refl 402
law 5010
subst 5006 401 246 5009 5011
subst 5001 247 127 5005 5012
mp 403 4998 5013
intro 5014
mp 4853 1084 5015
intro 5016
gen 5017
mp 250 4997 5018
intro 5019
dne 5020
mp 406 4991 5021
intro 5022
intro 5023
gen 5024
gen 5025
gen 5026
gen 5027
mp 686 4984 5028
intro 5029
imp 647 89
all 5031
= 112 17
+ 642 17
= 643 5034
+ 1 127
= 5036 3930
= 127 112
imp 5037 5038
+ 1 255
= 5040 13
= 255 5
imp 5041 5042
all 5043
spec 46 112 1084
spec 5044 17 5045
spec 5039 642 5046
* 637 17
+ 5048 127
= 5049 1
= 591 1
* 637 1
+ 5052 112
+ 5048 112
= 5053 5054
imp 363 1611
imp 121 5056
spec 214 5 1084
spec 5057 1 5058
= 739 637
imp 5060 89
all 5061
imp 5062 89
= 293 863
imp 5064 89
all 5065
imp 5066 89
+ 939 112
= 5068 591
+ 5052 127
= 5070 591
imp 5071 204
imp 5069 5072
imp 5067 5073
= 3744 1829
imp 5075 89
all 5076
imp 5077 89
+ 2001 127
= 5079 598
* 863 1
+ 5081 255
= 5082 598
imp 5083 204
imp 5080 5084
imp 5078 5085
all 5086
= 3939 1878
imp 5088 89
all 5089
imp 5090 89
+ 3940 255
= 5092 764
* 1829 1
+ 5094 17
= 5095 764
imp 5096 204
imp 5093 5097
imp 5091 5098
all 5099
all 5100
= 293 1821
imp 5102 89
all 5103
imp 5104 89
* 1878 5
+ 5106 112
= 5107 797
* 1878 1
+ 5109 17
= 5110 797
imp 5111 204
imp 5108 5112
imp 5105 5113
all 5114
all 5115
all 5116
= 643 919
= 646 919
imp 5119 204
imp 5118 5120
imp 641 5121
all 5122
all 5123
all 5124
all 5125
spec 655 255 1084
spec 5126 127 5127
spec 5117 17 5128
spec 5101 112 5129
spec 5087 1 5130
spec 5074 5 5131
mp 5063 5132 1084
mp 647 5133 1084
mp 644 5134 1084
mp 108 5059 5135
= 3744 863
imp 5137 89
all 5138
imp 5139 89
= 5049 591
= 5053 591
imp 5142 363
imp 5141 5143
imp 5140 5144
= 3939 1829
imp 5146 89
all 5147
imp 5148 89
+ 2001 255
= 5150 598
+ 5081 127
= 5152 598
imp 5153 204
imp 5151 5154
imp 5149 5155
all 5156
= 3069 1878
imp 5158 89
all 5159
imp 5160 89
+ 3940 591
= 5162 764
imp 5163 5097
imp 5161 5164
all 5165
all 5166
spec 5117 112 5128
spec 5167 17 5168
spec 5157 5 5169
spec 5145 1 5170
mp 641 5171 1084
mp 644 5172 1084
mp 647 5173 1084
mp 204 5136 5174
subst 3034 5 1 5175 3036
subst 1613 1 5 5176 1615
refl 5034
law 5178
subst 5055 5 1 5177 5179
= 1 5068
refl 646
law 5182
subst 5181 646 255 1084 5183
subst 5051 646 5034 5180 5184
subst 5050 255 5034 5185 1084
mp 5035 5047 5186
mp 5033 1084 5187
intro 5188
gen 5189
mp 5032 1084 5190
intro 5191
dne 5192
mp 37 1084 5193
intro 5194
gen 5195
mp 664 1084 5196
intro 5197
dne 5198
intro 5199
mp 672 1084 1084
intro 5201
intro 5202
mp 674 1084 5203
intro 5204
dne 5205
mp 672 5200 5206
intro 5207
mp 386 1084 1084
intro 5209
intro 5210
mp 674 1084 5211
intro 5212
dne 5213
mp 386 5208 5214
intro 5215
mp 675 5216 1084
intro 5217
mp 665 1084 1084
intro 5219
intro 5220
mp 667 1084 5221
intro 5222
dne 5223
mp 665 5218 5224
intro 5225
mp 660 1084 1084
intro 5227
intro 5228
mp 667 1084 5229
intro 5230
dne 5231
mp 660 5226 5232
intro 5233
mp 668 5234 1084
intro 5235
intro 5236
gen 5237
gen 5238
gen 5239
gen 5240
mp 681 5030 5241
intro 5242
s 5049
+ 5244 1
= 5245 5049
imp 5246 89
all 5247
imp 5248 89
spec 181 643 1084
+ 5068 1
= 5251 5049
imp 5252 89
all 5253
imp 5254 89
= 5245 5068
imp 5256 89
all 5257
imp 5258 89
* 863 112
+ 5260 255
s 5261
+ 5262 1
* 863 17
+ 5264 127
= 5263 5265
imp 5266 89
all 5267
imp 5268 89
+ 5265 1
= 5270 5
imp 5271 89
all 5272
imp 5273 89
= 5263 5
imp 5275 89
all 5276
imp 5277 89
imp 5274 5278
imp 5269 5279
* 1829 127
+ 5281 591
s 5282
+ 5283 1
= 5284 17
imp 5285 89
all 5286
imp 5287 89
= 5284 5
imp 5289 89
all 5290
imp 5291 89
imp 108 5292
imp 5288 5293
all 5294
s 643
spec 125 5296 1084
spec 5295 646 5297
spec 5280 643 5298
+ 5048 637
+ 5300 1
= 5301 5068
imp 5302 89
all 5303
imp 5304 89
= 5245 5300
imp 5306 89
all 5307
imp 5308 89
+ 5260 863
= 5263 5310
imp 5311 89
all 5312
imp 5313 89
+ 5310 1
= 5315 5
imp 5316 89
all 5317
imp 5318 89
imp 5319 5278
imp 5314 5320
+ 642 292
spec 5295 5322 5297
spec 5321 646 5323
+ 5048 292
+ 5325 1
= 5326 5300
imp 5327 89
all 5328
imp 5329 89
= 5245 5325
imp 5331 89
all 5332
imp 5333 89
+ 5260 637
= 5263 5335
imp 5336 89
all 5337
imp 5338 89
+ 5335 1
= 5340 5
imp 5341 89
all 5342
imp 5343 89
imp 5344 5278
imp 5339 5345
+ 642 382
spec 5295 5347 5297
spec 5346 5322 5348
= 5296 5347
= 5244 1
imp 5351 5278
spec 110 5296 1084
spec 5352 5347 5353
= 1 5325
addS 642 112
law 5356
refl 5347
law 5358
subst 5355 5347 5296 5357 5359
mp 5350 5354 5360
mp 5334 5349 5361
+ 5048 1
= 5363 5048
imp 5364 89
all 5365
imp 5366 89
+ 5260 1
= 5368 5260
imp 5369 89
all 5370
imp 5371 89
= 3744 5
imp 5373 89
all 5374
imp 5375 89
+ 5260 5
= 5340 5377
imp 5378 89
all 5379
imp 5380 89
imp 5376 5381
imp 5372 5382
+ 5281 1
= 5384 5281
imp 5385 89
all 5386
imp 5387 89
+ 5281 17
+ 5389 1
+ 5281 5
= 5390 5391
imp 5392 89
all 5393
imp 5394 89
imp 108 5395
imp 5388 5396
all 5397
+ 3183 1
= 5399 112
imp 5400 89
all 5401
imp 5402 89
+ 3183 17
+ 5404 1
= 5405 135
imp 5406 89
all 5407
imp 5408 89
imp 108 5409
imp 5403 5410
all 5411
all 5412
spec 144 642 1084
spec 5413 642 5414
spec 5398 382 5415
spec 5383 292 5416
spec 92 642 1084
mp 5367 5417 5418
mp 641 5419 1084
mp 5330 5362 5420
mp 5309 5324 5421
+ 939 1
= 5423 5068
imp 5424 89
all 5425
imp 5426 89
= 5301 939
imp 5428 89
all 5429
imp 5430 89
= 5315 5264
imp 5432 89
all 5433
imp 5434 89
+ 5264 1
= 5436 5
imp 5437 89
all 5438
imp 5439 89
imp 5440 5319
imp 5435 5441
+ 5281 1829
+ 5443 1
= 5444 17
imp 5445 89
all 5446
imp 5447 89
= 5444 5
imp 5449 89
all 5450
imp 5451 89
imp 108 5452
imp 5448 5453
all 5454
spec 125 5322 1084
spec 5455 645 5456
spec 5442 646 5457
* 637 168
+ 5459 1
= 5460 939
imp 5461 89
all 5462
imp 5463 89
= 5301 5459
imp 5465 89
all 5466
imp 5467 89
* 863 382
= 5315 5469
imp 5470 89
all 5471
imp 5472 89
+ 5469 1
= 5474 5
imp 5475 89
all 5476
imp 5477 89
imp 5478 5319
imp 5473 5479
* 292 6
spec 5455 5481 5456
spec 5480 645 5482
= 5322 5481
= 5300 1
imp 5485 5319
spec 110 5322 1084
spec 5486 5481 5487
= 1 5459
mulS 292 5
law 5490
refl 5481
law 5492
subst 5489 5481 5322 5491 5493
mp 5484 5488 5494
mp 5468 5483 5495
= 3744 637
imp 5497 89
all 5498
imp 5499 89
= 3939 863
imp 5501 89
all 5502
imp 5503 89
= 5474 2001
imp 5505 89
all 5506
imp 5507 89
imp 1178 5508
imp 5504 5509
= 3069 1829
imp 5511 89
all 5512
imp 5513 89
* 1829 17
+ 5515 1
= 5516 3940
imp 5517 89
all 5518
imp 5519 89
imp 108 5520
imp 5514 5521
all 5522
= 3082 112
imp 5524 89
all 5525
imp 5526 89
* 1878 17
+ 5528 1
= 5529 148
imp 5530 89
all 5531
imp 5532 89
imp 108 5533
imp 5527 5534
all 5535
all 5536
spec 157 292 1084
spec 5537 292 5538
spec 5523 6 5539
spec 5510 1 5540
spec 92 292 1084
mp 5500 5541 5542
mp 186 5543 1084
mp 5464 5496 5544
mp 5431 5458 5545
= 646 646
spec 5425 17 1084
mp 5547 5548 5183
intro 5549
mp 5427 5546 5550
mp 5305 5422 5551
mp 5259 5299 5552
= 646 643
= 5068 1
imp 5555 5274
spec 110 646 1084
spec 5556 643 5557
= 1 5049
refl 643
law 5560
subst 5559 643 255 1084 5561
subst 5555 255 643 5562 1084
mp 5554 5558 5563
mp 5255 5553 5564
mp 5249 5250 5565
intro 5566
imp 204 89
spec 321 1 1084
spec 320 5 5569
mp 5568 5570 1084
mp 186 5567 5571
intro 5572
dne 5573
intro 5574
intro 5575
intro 5576
gen 5577
gen 5578
gen 5579
gen 5580
gen 5581
gen 5582
mp 656 5243 5583
intro 5584
+ 5 246
= 5586 127
spec 4423 246 1084
* 5 507
+ 17 5589
= 5590 1
= 25 42
spec 15 5 1084
spec 5592 246 5593
subst 5591 247 127 5005 5594
mp 5587 5588 5595
intro 5596
mp 4425 1084 5597
intro 5598
gen 5599
mp 250 4997 5600
intro 5601
dne 5602
intro 5603
gen 5604
gen 5605
gen 5606
gen 5607
mp 636 5585 5608
intro 5609
* 6 255
s 5611
* 5612 1
* 4261 17
s 5614
= 5613 5615
imp 5616 89
all 5617
imp 5618 89
imp 2371 5619
all 5620
imp 5621 89
all 5622
imp 204 451
imp 331 5624
all 5625
* 6 591
s 5627
* 5628 1
* 2774 17
s 5630
= 5629 5631
imp 5632 89
all 5633
imp 5634 89
imp 502 5635
all 5636
imp 5637 89
all 5638
imp 5639 89
imp 5626 5640
imp 443 5641
spec 521 17 1084
spec 5642 5 5643
mp 572 5644 1084
mp 579 5645 1084
+ 4266 112
= 5 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 4860 5652
imp 5653 89
imp 773 3876
imp 757 5655
all 5656
all 5657
imp 5658 89
imp 5654 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
s 4999
* 506 255
+ 5666 17
* 5665 5667
+ 255 5668
= 5669 541
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 539 5674
imp 5675 89
* 4296 112
s 5677
* 4295 598
+ 5679 127
* 5678 5680
+ 598 5681
= 5682 600
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 597 5687
imp 5688 89
imp 607 5689
imp 590 5690
all 5691
all 5692
imp 5693 89
imp 5676 5694
imp 5695 89
s 401
* 240 127
+ 5698 5
* 5697 5699
+ 127 5700
spec 5662 5701 1084
= 25 506
imp 5703 89
all 5704
imp 5705 89
imp 121 2382
spec 175 5 1084
spec 5707 240 5708
= 128 506
imp 5710 89
all 5711
imp 5712 89
= 25 127
imp 5714 89
all 5715
imp 5716 89
= 113 255
imp 5718 89
all 5719
imp 5720 89
imp 1593 121
imp 5721 5722
= 128 17
imp 5724 89
all 5725
imp 5726 89
imp 108 709
imp 5727 5728
all 5729
spec 125 5 1084
spec 5730 112 5731
spec 5723 240 5732
mp 5717 5733 1084
+ 2658 1
= 5735 506
imp 5736 89
all 5737
imp 5738 89
= 128 2658
imp 5740 89
all 5741
imp 5742 89
* 51 255
= 906 5744
imp 5745 89
all 5746
imp 5747 89
+ 5744 1
= 5749 5
imp 5750 89
all 5751
imp 5752 89
imp 5753 1593
imp 5748 5754
= 1013 17
imp 5756 89
all 5757
imp 5758 89
imp 108 3659
imp 5759 5760
all 5761
spec 125 112 1084
spec 5762 1542 5763
spec 5755 240 5764
= 112 1542
imp 4653 1593
spec 110 112 1084
spec 5767 1542 5768
= 1 2658
spec 56 112 1084
refl 1542
law 5772
subst 5770 1542 112 5771 5773
mp 5766 5769 5774
mp 5743 5765 5775
= 128 127
imp 5777 89
all 5778
imp 5779 89
= 298 382
imp 5781 89
all 5782
imp 5783 89
= 298 292
imp 5785 89
all 5786
imp 5787 89
= 5749 642
imp 5789 89
all 5790
imp 5791 89
imp 1593 5792
imp 5788 5793
= 298 637
imp 5795 89
all 5796
imp 5797 89
+ 1464 1
= 5799 939
imp 5800 89
all 5801
imp 5802 89
imp 108 5803
imp 5798 5804
all 5805
= 5799 148
imp 5807 89
all 5808
imp 5809 89
imp 108 5810
imp 572 5811
all 5812
all 5813
spec 157 51 1084
spec 5814 168 5815
spec 5806 112 5816
spec 5794 112 5817
spec 326 17 1084
mp 5784 5818 5819
spec 92 112 1084
mp 5780 5820 5821
mp 5739 5776 5822
mp 5713 5734 5823
mp 5706 5709 5824
mp 539 1084 5825
* 1 5699
+ 5827 127
* 5828 241
+ 5829 5
= 5701 5830
spec 5671 5828 1084
s 549
* 5833 5667
+ 255 5834
* 1 5667
+ 5836 255
* 5837 507
+ 5838 17
= 5835 5839
s 4861
* 4260 591
+ 5842 5
* 5841 5843
+ 591 5844
* 1 5843
+ 5846 591
* 5847 4261
+ 5848 5
= 5845 5849
all 5850
s 4884
* 4295 17
+ 5853 5
* 5852 5854
+ 17 5855
* 1 5854
+ 5857 17
* 5858 4296
+ 5859 5
= 5856 5860
all 5861
all 5862
spec 534 240 1084
spec 5863 127 5864
spec 5851 5 5865
spec 5840 1 5866
mp 5831 5832 5867
intro 5868
mp 5673 5826 5869
intro 5870
mp 5676 1084 5871
= 4939 5681
imp 5873 89
all 5874
imp 5875 89
* 3348 1
= 5877 5
imp 5878 89
all 5879
imp 5880 89
+ 764 5
= 5882 3385
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 3384 5887
imp 5888 89
imp 5881 5889
imp 3392 5890
+ 5842 112
* 5615 5892
= 169 3394
imp 5894 89
all 5895
imp 5896 89
+ 3399 17
= 797 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
* 3394 1
= 5906 5
imp 5907 89
all 5908
imp 5909 89
+ 797 5
= 5911 5898
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5897 5916
imp 5917 89
imp 5910 5918
imp 5905 5919
all 5920
= 169 4016
imp 5922 89
all 5923
imp 5924 89
+ 4021 17
= 919 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
* 4016 1
= 5934 5
imp 5935 89
all 5936
imp 5937 89
+ 919 5
= 5939 5926
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5925 5944
imp 5945 89
imp 5938 5946
imp 5933 5947
all 5948
all 5949
= 1019 541
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 539 5955
imp 5956 89
+ 1019 5
= 5958 541
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 539 5963
imp 5964 89
imp 553 5965
imp 5957 5966
all 5967
all 5968
all 5969
spec 567 591 1084
spec 5970 255 5971
spec 5950 5 5972
spec 5921 1 5973
spec 5891 5893 5974
mp 607 5975 1084
= 4939 5678
imp 5977 89
all 5978
imp 5979 89
* 863 598
s 5981
* 5982 127
s 5983
= 5877 5984
imp 5985 89
all 5986
imp 5987 89
* 5984 5
= 5877 5989
imp 5990 89
all 5991
imp 5992 89
imp 5988 5993
= 5906 17
imp 5995 89
all 5996
imp 5997 89
= 5906 69
imp 5999 89
all 6000
imp 6001 89
imp 5998 6002
all 6003
spec 351 5612 1084
spec 6004 5615 6005
spec 5994 5892 6006
= 7 591
imp 6008 89
all 6009
imp 6010 89
* 6 598
s 6012
* 6013 1
= 6014 5984
imp 6015 89
all 6016
imp 6017 89
imp 6011 6018
spec 6019 5 1084
mp 590 6020 1084
mp 5980 6007 6021
mp 5876 5976 6022
intro 6023
intro 6024
gen 6025
gen 6026
mp 5693 5872 6027
intro 6028
mp 5696 5702 6029
intro 6030
mp 5664 1084 6031
intro 6032
gen 6033
mp 5623 5646 6034
intro 6035
dne 6036
intro 6037
intro 6038
intro 6039
gen 6040
gen 6041
gen 6042
gen 6043
mp 631 5610 6044
intro 6045
mp 539 1084 1084
intro 6047
intro 6048
mp 547 1084 6049
intro 6050
dne 6051
mp 539 1084 6052
mp 545 1084 1084
intro 6054
intro 6055
mp 547 1084 6056
intro 6057
dne 6058
+ 591 17
= 6060 5647
imp 6061 89
all 6062
imp 6063 89
= 4861 17
imp 6065 89
all 6066
+ 598 112
+ 4301 127
= 6068 6069
imp 6070 89
all 6071
imp 6072 89
* 8 4261
+ 6074 112
= 6060 6075
spec 6071 8 1084
* 18 4296
+ 6078 127
= 3930 6079
* 5 4261
+ 6081 112
= 1 598
refl 591
law 6084
subst 6083 591 6082 1084 6085
* 17 4296
+ 6087 127
+ 6088 1
= 6089 6079
= 1 112
* 4296 5
= 1 6092
refl 4861
law 6094
subst 6093 4861 17 1084 6095
refl 17
law 6097
subst 6091 17 4861 6096 6098
+ 6088 6092
= 6100 1
* 127 255
* 1 6102
* 1 255
* 5 6102
+ 256 112
+ 6105 6106
+ 5 6107
+ 6104 6108
+ 6103 6109
+ 1 6110
= 1 6079
= 6079 1
+ 6105 256
+ 5 6114
+ 6104 6115
+ 6103 6116
+ 1 6117
+ 6118 112
* 255 591
* 5 6120
* 17 6120
* 17 591
+ 6122 6123
+ 17 6124
+ 2119 6125
+ 6121 6126
+ 5 6127
+ 6128 127
= 6129 1
+ 6117 112
+ 1 6131
+ 6127 127
+ 5 6133
= 6134 8
= 6133 1
+ 6116 112
+ 6103 6137
+ 6126 127
+ 6121 6139
+ 6121 1
= 6140 6141
= 6139 1
+ 6115 112
+ 6104 6144
+ 6125 127
+ 2119 6146
+ 2119 1
= 6147 6148
= 6146 1
+ 6114 112
+ 5 6151
+ 6124 127
+ 17 6153
= 6154 25
+ 6124 1
+ 6123 1
+ 6122 6157
= 6156 6158
* 591 598
* 112 6160
+ 6161 5
+ 6162 1
+ 6161 8
= 6163 6164
all 6165
spec 23 6105 1084
spec 6166 256 6167
spec 6159 112 6168
refl 6152
law 6170
subst 6155 6151 6107 6169 6171
+ 6125 1
+ 17 6156
= 6173 6174
+ 112 8
= 159 6176
all 6177
spec 23 5 1084
spec 6178 6114 6179
spec 6175 112 6180
subst 6150 6152 6108 6172 6181
refl 6145
law 6183
subst 6149 6144 6108 6182 6184
+ 6126 1
+ 2119 6173
= 6186 6187
* 17 598
+ 6189 5
+ 6190 1
+ 6189 8
= 6191 6192
all 6193
spec 23 6104 1084
spec 6194 6115 6195
spec 6188 112 6196
subst 6143 6145 6109 6185 6197
refl 6138
law 6199
subst 6142 6137 6109 6198 6200
+ 6127 1
+ 6121 6186
= 6202 6203
* 17 6160
+ 6205 5
+ 6206 1
+ 6205 8
= 6207 6208
all 6209
spec 23 6103 1084
spec 6210 6116 6211
spec 6204 112 6212
subst 6136 6138 6110 6201 6213
refl 6132
law 6215
subst 6135 6131 6110 6214 6216
+ 6128 1
+ 5 6202
= 6218 6219
spec 23 1 1084
spec 22 6117 6221
spec 6220 112 6222
subst 6130 6132 6111 6217 6223
= 6079 5036
= 6078 1
+ 6102 255
+ 51 6227
* 13 6228
+ 5 17
+ 6120 591
+ 51 6231
* 6230 6232
= 6233 1
+ 6103 6104
+ 1 6235
+ 6236 6115
+ 6121 2119
+ 5 6238
+ 6239 6125
= 6240 1
+ 6235 6115
+ 1 6242
+ 6238 6125
+ 5 6244
= 6245 8
+ 6238 1
+ 6121 6148
= 6247 6248
spec 6210 6104 6211
spec 6249 6115 6250
refl 6243
law 6252
subst 6246 6242 6117 6251 6253
+ 6239 1
+ 5 6247
= 6255 6256
spec 22 6235 6221
spec 6257 6115 6258
subst 6241 6243 6118 6254 6259
* 1 6228
* 5 6228
+ 6261 6262
* 5 6232
* 17 6232
+ 6264 6265
= 6266 1
+ 6236 6262
+ 6239 6265
= 6269 6255
= 6265 1
* 5 51
* 5 6227
+ 6272 6273
* 17 51
* 17 6231
+ 6275 6276
= 6277 1
+ 5 6273
+ 17 6276
= 6280 25
+ 6120 1
* 17 6282
+ 6122 70
= 6283 6284
* 112 8
+ 148 340
= 6286 6287
all 6288
spec 74 5 1084
spec 6289 6102 6290
spec 6285 255 6291
refl 6279
law 6293
subst 6281 6273 6114 6292 6294
+ 1 6276
= 6277 6296
spec 53 5 1084
refl 6274
law 6299
subst 6297 6272 5 6298 6300
subst 6278 6279 6115 6295 6301
* 17 298
+ 6275 70
= 6303 6304
spec 6289 51 6290
spec 6305 6227 6306
subst 6271 6274 6115 6302 6307
refl 6268
law 6309
subst 6270 6262 6115 6308 6310
+ 1 6265
= 6266 6312
= 6264 1
* 1 6227
+ 52 6315
* 5 6231
+ 6272 6317
= 6318 1
+ 1 6315
+ 5 6317
= 6321 8
* 5 6282
+ 6121 59
= 6323 6324
spec 74 1 1084
spec 73 6102 6326
spec 6325 255 6327
refl 6320
law 6329
subst 6322 6315 6235 6328 6330
+ 1 6317
= 6318 6332
spec 53 1 1084
refl 6316
law 6335
subst 6333 52 1 6334 6336
subst 6319 6320 6236 6331 6337
* 5 298
+ 6272 59
= 6339 6340
spec 73 51 6326
spec 6341 6227 6342
subst 6314 6316 6236 6338 6343
refl 6263
law 6345
subst 6313 6261 6236 6344 6346
subst 6267 6268 6237 6311 6347
* 6230 1
+ 59 70
= 6349 6350
spec 80 1 1084
spec 79 5 6352
spec 6351 6228 6353
subst 6234 6263 6237 6348 6354
subst 6234 6237 6118 6260 6355
* 13 4261
* 6230 4296
= 6358 6349
= 4296 1
+ 6227 51
+ 6231 51
= 6362 1
+ 51 255
+ 6102 6364
+ 6120 298
+ 51 6282
= 6366 6367
+ 6160 8
+ 6160 1
+ 5 6370
= 6369 6371
all 6372
spec 34 6102 1084
spec 6373 51 6374
spec 6368 255 6375
+ 255 51
+ 6102 6377
+ 591 51
+ 6120 6379
= 6380 6282
+ 1 591
= 1013 6382
spec 15 255 1084
spec 6383 51 6384
refl 6378
law 6386
subst 6381 6377 6364 6385 6387
+ 6231 1
+ 6120 1013
= 6389 6390
+ 6160 5
+ 6392 1
= 6393 6369
all 6394
spec 23 6102 1084
spec 6395 255 6396
spec 6391 51 6397
subst 6363 6378 6365 6388 6398
subst 6363 6365 6228 6376 6399
s 6227
= 1 6362
+ 6227 0
s 6403
+ 6231 0
s 6405
= 6406 193
add0 6227
law 6408
refl 6404
law 6410
subst 6407 6403 6227 6409 6411
addS 6227 0
law 6413
subst 6363 6404 6401 6412 6414
refl 6361
law 6416
subst 6402 6361 6401 6415 6417
= 4296 193
= 4295 1
+ 51 127
* 6421 255
* 6364 591
= 6423 1
+ 255 6102
spec 6383 6102 6384
+ 5744 6102
* 51 591
+ 6428 6120
+ 1 6120
= 6429 6430
spec 56 255 1084
refl 6427
law 6433
subst 6431 5744 255 6432 6434
* 6364 1
+ 55 978
= 6436 6437
+ 51 5
* 6439 1
+ 55 59
= 6440 6441
all 6442
spec 80 51 1084
spec 6443 127 6444
spec 6438 255 6445
subst 6424 6427 6425 6435 6446
subst 6424 6425 6227 6426 6447
= 4295 1987
= 637 1
+ 127 51
= 906 5040
spec 15 127 1084
spec 6452 51 6453
= 1 6377
= 6377 1
+ 127 0
s 6457
+ 255 0
s 6459
= 6460 193
add0 127
law 6462
refl 6458
law 6464
subst 6461 6457 127 6463 6465
addS 127 0
law 6467
subst 6456 6458 292 6466 6468
refl 6451
law 6470
subst 6455 6451 292 6469 6471
subst 6450 6451 6421 6454 6472
refl 4260
law 6474
subst 6449 292 6421 6473 6475
subst 6420 6422 6227 6448 6476
refl 4261
law 6478
subst 6419 4260 6227 6477 6479
subst 6360 6401 6361 6418 6480
subst 6360 6361 6228 6400 6481
refl 6357
law 6483
subst 6359 4261 6228 6482 6484
= 6078 4301
spec 5592 1 5593
refl 6074
law 6488
subst 6486 8 13 6487 6489
subst 6226 6357 6229 6485 6490
subst 6226 6229 6118 6356 6491
refl 6075
law 6493
subst 6225 6074 6118 6492 6494
subst 6113 6119 6111 6224 6495
subst 6112 6075 6111 6496 6494
+ 6108 6236
+ 6123 127
+ 6122 6499
+ 17 6500
+ 6501 6239
= 6502 1
+ 6104 6107
+ 6103 6504
+ 1 6505
+ 5 6506
+ 2119 6500
+ 6121 6508
+ 5 6509
+ 17 6510
= 6511 1
+ 5 6505
+ 1 6513
+ 17 6509
+ 5 6515
= 6516 8
= 6515 1
+ 5 6504
+ 6103 6519
+ 17 6508
+ 6121 6521
= 6522 6141
+ 17 6148
+ 2119 25
= 6524 6525
+ 5 113
= 6176 6527
all 6528
spec 34 5 1084
spec 6529 6104 6530
spec 6526 6107 6531
refl 6520
law 6533
subst 6523 6519 6109 6532 6534
+ 17 6141
+ 6121 25
= 6536 6537
spec 6529 6103 6530
spec 6538 6504 6539
subst 6518 6520 6110 6535 6540
refl 6514
law 6542
subst 6517 6513 6110 6541 6543
spec 6529 1 6530
spec 32 6505 6545
subst 6512 6514 6111 6544 6546
+ 6107 6236
+ 5 6548
+ 6500 6239
+ 17 6550
= 6551 25
= 6550 1
+ 6104 6106
+ 6103 6554
+ 1 6555
+ 6105 6556
+ 2119 6499
+ 6121 6558
+ 5 6559
+ 6122 6560
= 6561 1
+ 6105 6555
+ 1 6563
+ 6122 6559
+ 5 6565
= 6566 8
= 6565 1
+ 6105 6554
+ 6103 6569
+ 6122 6558
+ 6121 6571
= 6572 6141
+ 6122 6148
+ 6122 1
+ 2119 6575
= 6574 6576
+ 6161 1
+ 5 6578
= 6164 6579
all 6580
spec 34 6105 1084
spec 6581 6104 6582
spec 6577 6106 6583
refl 6570
law 6585
subst 6573 6569 6504 6584 6586
+ 6122 6141
+ 6121 6575
= 6588 6589
spec 6581 6103 6582
spec 6590 6554 6591
subst 6568 6570 6505 6587 6592
refl 6564
law 6594
subst 6567 6563 6505 6593 6595
+ 6122 8
+ 5 6575
= 6597 6598
spec 6581 1 6582
spec 6599 6555 6600
subst 6562 6564 6506 6596 6601
+ 6106 6236
+ 6105 6603
+ 6499 6239
+ 6122 6605
= 6606 6575
= 6605 1
+ 6104 112
+ 6103 6609
+ 1 6610
+ 256 6611
+ 2119 127
+ 6121 6613
+ 5 6614
+ 6123 6615
= 6616 1
+ 256 6610
+ 1 6618
+ 6123 6614
+ 5 6620
= 6621 8
= 6620 1
+ 256 6609
+ 6103 6624
+ 6123 6613
+ 6121 6626
= 6627 6141
+ 6123 6148
+ 2119 6157
= 6629 6630
* 112 598
+ 6632 8
+ 6632 1
+ 5 6634
= 6633 6635
all 6636
spec 34 256 1084
spec 6637 6104 6638
spec 6631 112 6639
refl 6625
law 6641
subst 6628 6624 6554 6640 6642
+ 6123 6141
+ 6121 6157
= 6644 6645
spec 6637 6103 6638
spec 6646 6609 6647
subst 6623 6625 6555 6643 6648
refl 6619
law 6650
subst 6622 6618 6555 6649 6651
+ 6123 8
+ 5 6157
= 6653 6654
spec 6637 1 6638
spec 6655 6610 6656
subst 6617 6619 6556 6652 6657
+ 112 6236
+ 256 6659
+ 127 6239
+ 6123 6661
= 6662 6157
= 6661 1
+ 112 6235
+ 1 6665
+ 127 6238
+ 5 6667
= 6668 8
= 6667 1
+ 112 6104
+ 6103 6671
+ 127 2119
+ 6121 6673
= 6674 6141
= 128 5036
spec 15 112 1084
spec 6676 6104 6677
refl 6672
law 6679
subst 6675 6671 6609 6678 6680
+ 127 6141
+ 6121 128
= 6682 6683
+ 255 8
+ 5 906
= 6685 6686
all 6687
spec 34 112 1084
spec 6688 6103 6689
spec 6684 6104 6690
subst 6670 6672 6610 6681 6691
refl 6666
law 6693
subst 6669 6665 6610 6692 6694
+ 127 8
+ 5 128
= 6696 6697
spec 6688 1 6689
spec 6698 6235 6699
subst 6664 6666 6611 6695 6700
refl 6660
law 6702
subst 6663 6659 6611 6701 6703
+ 6499 1
+ 6123 128
= 6705 6706
+ 6632 5
+ 6708 1
= 6709 6633
all 6710
spec 23 256 1084
spec 6711 112 6712
spec 6707 6236 6713
subst 6608 6660 6612 6704 6714
subst 6608 6612 6556 6658 6715
refl 6604
law 6717
subst 6607 6603 6556 6716 6718
+ 6500 1
+ 6122 6705
= 6720 6721
spec 6166 6106 6167
spec 6722 6236 6723
subst 6553 6604 6557 6719 6724
subst 6553 6557 6506 6602 6725
refl 6549
law 6727
subst 6552 6548 6506 6726 6728
+ 6501 1
+ 17 6720
= 6730 6731
spec 6178 6107 6179
spec 6732 6236 6733
subst 6503 6549 6507 6729 6734
subst 6503 6507 6111 6547 6735
+ 6108 4861
+ 6501 6092
= 6738 6730
= 6092 1
* 6228 1
* 6232 5
= 6742 1
* 6227 1
+ 55 6744
* 6231 5
+ 221 6746
= 6747 1
+ 1 6744
+ 5 6746
= 6750 8
= 6746 1
* 6102 1
+ 6753 978
* 6120 5
+ 6755 1567
= 6756 1
+ 6103 978
+ 6121 1567
= 6759 6141
= 1059 1987
spec 66 255 1084
spec 6761 1 6762
refl 6758
law 6764
subst 6760 978 6104 6763 6765
+ 1 1567
= 6756 6767
= 6755 1
* 127 6104
* 255 2119
= 6771 1
* 1 127
* 6773 255
* 256 1
* 5 978
= 6775 6776
spec 85 127 2136
spec 6777 255 6778
* 1142 255
* 1559 591
= 6781 1987
= 978 6104
spec 66 127 1084
spec 6783 1 6784
refl 6780
law 6786
subst 6782 1142 6773 6785 6787
= 1 6781
* 1559 1
* 255 59
= 6790 6791
* 1567 1
* 591 59
= 6793 6794
all 6795
spec 86 127 1084
spec 6796 1 6797
spec 6792 255 6798
subst 6789 6780 6770 6799 6787
subst 6772 6780 6774 6788 6800
subst 6772 6774 6103 6779 6801
* 127 978
* 255 1567
= 6804 978
refl 6803
law 6806
subst 6805 978 6104 6763 6807
* 6120 1
* 255 1059
= 6809 6810
spec 6796 255 6797
spec 6811 1 6812
subst 6769 6803 6770 6808 6813
subst 6769 6770 6103 6802 6814
refl 6754
law 6816
subst 6768 6753 6103 6815 6817
subst 6757 6758 6235 6766 6818
* 6231 1
+ 6809 1059
= 6820 6821
* 6392 1
* 6160 1
+ 6824 59
= 6823 6825
all 6826
spec 80 6102 1084
spec 6827 255 6828
spec 6822 1 6829
subst 6752 6754 6235 6819 6830
refl 6749
law 6832
subst 6751 6744 6235 6831 6833
+ 1 6746
= 6747 6835
refl 6745
law 6837
subst 6836 55 1 1337 6838
subst 6748 6749 6236 6834 6839
* 6232 1
+ 55 6820
= 6841 6842
spec 6443 6227 6444
spec 6843 1 6844
subst 6743 6745 6236 6840 6845
= 6092 64
subst 6847 4261 6228 6482 6095
subst 6740 6741 6236 6846 6848
refl 6737
law 6850
subst 6739 4861 6236 6849 6851
+ 1 6092
= 6100 6853
= 6088 1
= 6088 5036
= 6087 1
= 6087 70
refl 6081
law 6859
subst 6858 4261 6228 6482 6860
subst 6857 6262 6115 6308 6861
refl 6082
law 6863
subst 6856 6081 6115 6862 6864
subst 6855 6144 6108 6182 6865
+ 6082 4861
refl 6867
law 6868
subst 6854 6082 6108 6866 6869
subst 6101 6737 6498 6852 6870
subst 6101 6498 6111 6736 6871
subst 6101 6111 6075 6497 6872
subst 6090 4861 17 6099 6873
subst 6080 6082 591 6086 6874
mp 6076 6077 6875
intro 6876
mp 6073 1084 6877
intro 6878
gen 6879
mp 6067 1084 6880
intro 6881
dne 6882
mp 6064 1084 6883
intro 6884
gen 6885
mp 544 6059 6886
intro 6887
dne 6888
mp 558 6053 6889
intro 6890
intro 6891
intro 6892
gen 6893
gen 6894
gen 6895
gen 6896
gen 6897
mp 568 6046 6898
intro 6899
* 127 112
+ 6901 17
* 740 6902
+ 112 6903
= 6904 1
* 5 112
* 1 6906
* 17 112
* 1 6908
* 112 112
* 17 6910
* 1 6911
+ 17 6908
+ 5 6913
+ 6912 6914
+ 6909 6915
+ 6907 6916
+ 64 6917
* 5 6902
+ 6919 112
* 6920 292
+ 6921 17
= 1 6922
= 6922 1
+ 6912 6913
+ 6909 6925
+ 6907 6926
+ 64 6927
+ 6928 5
* 5 2498
* 112 127
* 5 6931
* 127 127
* 112 6933
* 5 6934
+ 112 6931
+ 6935 6936
+ 6932 6937
+ 6930 6938
+ 2110 6939
+ 6940 17
= 6941 1
+ 6927 5
+ 64 6943
+ 6939 17
+ 2110 6945
+ 2110 1
= 6946 6947
= 6945 1
+ 6926 5
+ 6907 6950
+ 6938 17
+ 6930 6952
+ 6930 1
= 6953 6954
= 6952 1
+ 6925 5
+ 6909 6957
+ 6937 17
+ 6932 6959
+ 6932 1
= 6960 6961
= 6959 1
+ 6913 5
+ 6912 6964
+ 6936 17
+ 6935 6966
+ 6935 1
= 6967 6968
= 6966 1
+ 5 6908
+ 17 6971
+ 112 25
+ 17 113
= 6973 6974
all 6698
spec 34 17 1084
spec 6976 5 6977
spec 6975 6908 6978
+ 6908 5
+ 17 6980
+ 6931 17
+ 112 6982
= 6983 113
+ 6931 1
+ 1 6931
= 6985 6986
spec 15 6908 1084
spec 6987 5 6988
refl 6981
law 6990
subst 6984 6980 6971 6989 6991
+ 6936 1
+ 112 6985
= 6993 6994
+ 3731 1
= 6996 6696
all 6997
spec 23 17 1084
spec 6998 6908 6999
spec 6995 5 7000
subst 6970 6981 6972 6992 7001
subst 6970 6972 6914 6979 7002
refl 6965
law 7004
subst 6969 6964 6914 7003 7005
+ 6937 1
+ 6935 6993
= 7007 7008
* 255 255
* 127 7010
* 17 7011
+ 7012 5
+ 7013 1
+ 7012 8
= 7014 7015
all 7016
spec 23 6912 1084
spec 7017 6913 7018
spec 7009 5 7019
subst 6963 6965 6915 7006 7020
refl 6958
law 7022
subst 6962 6957 6915 7021 7023
+ 6938 1
+ 6932 7007
= 7025 7026
* 17 6102
+ 7028 5
+ 7029 1
+ 7028 8
= 7030 7031
all 7032
spec 23 6909 1084
spec 7033 6925 7034
spec 7027 5 7035
subst 6956 6958 6916 7024 7036
refl 6951
law 7038
subst 6955 6950 6916 7037 7039
+ 6939 1
+ 6930 7025
= 7041 7042
* 17 871
+ 7044 5
+ 7045 1
+ 7044 8
= 7046 7047
all 7048
spec 23 6907 1084
spec 7049 6926 7050
spec 7043 5 7051
subst 6949 6951 6917 7040 7052
refl 6944
law 7054
subst 6948 6943 6917 7053 7055
+ 6940 1
+ 2110 7041
= 7057 7058
+ 6980 1
+ 6908 8
= 7060 7061
all 7062
spec 23 64 1084
spec 7063 6927 7064
spec 7059 5 7065
subst 6942 6944 6918 7056 7066
= 6922 42
= 6921 1
+ 6909 17
+ 64 7070
+ 51 112
* 7071 7072
+ 6932 112
+ 2110 7074
* 7075 6421
= 7076 1
+ 64 6907
+ 7078 6926
+ 2110 6930
+ 7080 1
+ 2110 6954
= 7081 7082
spec 7063 6907 7064
spec 7083 6926 7084
* 64 7072
* 7070 7072
+ 7086 7087
* 2110 6421
* 7074 6421
+ 7089 7090
= 7091 1
+ 7078 7087
+ 7080 7090
= 7094 7081
= 7090 1
+ 6909 6912
+ 7097 6913
+ 6932 6935
+ 7099 1
+ 6932 6968
= 7100 7101
spec 7033 6912 7034
spec 7102 6913 7103
* 6909 7072
* 17 7072
+ 7105 7106
* 6932 6421
* 112 6421
+ 7108 7109
= 7110 1
+ 7097 7106
+ 7099 7109
= 7113 7100
= 7109 1
+ 6275 6908
* 112 51
+ 7117 6931
= 7118 6986
spec 53 17 1084
refl 7116
law 7121
subst 7119 6275 17 7120 7122
* 112 298
+ 7117 340
= 7124 7125
* 127 8
+ 1520 1142
= 7127 7128
all 7129
spec 74 17 1084
spec 7130 51 7131
spec 7126 112 7132
subst 7115 7116 6913 7123 7133
refl 7112
law 7135
subst 7114 7106 6913 7134 7136
+ 1 7109
= 7110 7138
= 7108 1
* 6909 51
* 6909 112
+ 7141 7142
* 6932 51
* 6932 127
+ 7144 7145
= 7146 1
+ 6909 7142
+ 6932 7145
= 7149 6961
= 7145 1
* 6908 112
* 1 7152
* 6931 127
* 5 7154
= 7155 59
* 6931 1
* 112 1142
= 7157 7158
* 1520 1
* 127 59
= 7160 7161
all 7162
spec 86 17 1084
spec 7163 112 7164
spec 7159 112 7165
refl 7153
law 7167
subst 7156 7152 6911 7166 7168
* 6932 1
* 5 7157
= 7170 7171
spec 85 6908 2136
spec 7172 112 7173
subst 7151 7153 6912 7169 7174
refl 7148
law 7176
subst 7150 7142 6912 7175 7177
+ 1 7145
= 7146 7179
spec 53 6909 1084
refl 7143
law 7182
subst 7180 7141 6909 7181 7183
subst 7147 7148 7097 7178 7184
* 6932 298
+ 7144 7170
= 7186 7187
* 7028 8
* 7028 5
* 7028 1
+ 7190 7191
= 7189 7192
all 7193
spec 74 6909 1084
spec 7194 51 7195
spec 7188 112 7196
subst 7140 7143 7097 7185 7197
refl 7107
law 7199
subst 7139 7105 7097 7198 7200
subst 7111 7112 7098 7137 7201
* 7074 1
+ 7170 340
= 7203 7204
* 7029 1
+ 7191 59
= 7206 7207
all 7208
spec 80 6909 1084
spec 7209 17 7210
spec 7205 7072 7211
subst 7096 7107 7098 7202 7212
subst 7096 7098 6926 7104 7213
refl 7093
law 7215
subst 7095 7087 6926 7214 7216
+ 1 7090
= 7091 7218
= 7089 1
* 64 51
* 64 112
+ 7221 7222
* 2110 51
* 2110 127
+ 7224 7225
= 7226 1
+ 64 7222
+ 2110 7225
= 7229 6947
* 2110 1
* 5 70
= 7231 7232
spec 85 5 2136
spec 7233 112 7234
refl 7228
law 7236
subst 7230 7222 6907 7235 7237
+ 1 7225
= 7226 7239
spec 53 64 1084
refl 7223
law 7242
subst 7240 7221 64 7241 7243
subst 7227 7228 7078 7238 7244
* 2110 298
+ 7224 7231
= 7246 7247
* 6908 8
* 6908 5
* 6908 1
+ 7250 7251
= 7249 7252
all 7253
spec 74 64 1084
spec 7254 51 7255
spec 7248 112 7256
subst 7220 7223 7078 7245 7257
refl 7088
law 7259
subst 7219 7086 7078 7258 7260
subst 7092 7093 7079 7217 7261
* 7075 1
+ 7231 7203
= 7263 7264
* 6980 1
+ 7251 59
= 7266 7267
all 7268
spec 80 64 1084
spec 7269 7070 7270
spec 7265 7072 7271
subst 7077 7088 7079 7262 7272
subst 7077 7079 6928 7085 7273
* 7071 382
* 7075 292
= 7276 7263
= 292 1
+ 112 51
spec 6676 51 6677
= 1 6451
= 6451 1
+ 112 0
s 7283
= 6458 193
add0 112
law 7286
refl 7284
law 7288
subst 7285 7283 112 7287 7289
addS 112 0
law 7291
subst 7282 7284 382 7290 7292
refl 7279
law 7294
subst 7281 7279 382 7293 7295
subst 7278 7279 7072 7280 7296
refl 7275
law 7298
subst 7277 382 7072 7297 7299
* 1 292
= 6921 7301
= 6920 1
+ 64 6909
+ 7304 17
+ 2110 6932
+ 7306 1
+ 2110 6961
= 7307 7308
spec 7063 6909 7064
spec 7309 17 7310
= 6920 3930
= 6919 1
* 1 6971
* 5 25
+ 2110 59
= 7315 7316
spec 73 5 6326
spec 7317 6908 7318
= 6919 59
= 6902 1
= 6902 42
= 1142 6773
spec 66 112 1084
spec 7323 17 7324
refl 524
law 7326
subst 7322 432 6908 7325 7327
subst 7321 6980 6971 6989 7328
refl 527
law 7330
subst 7320 524 6971 7329 7331
subst 7313 7314 7304 7319 7332
refl 528
law 7334
subst 7312 527 7304 7333 7335
subst 7303 7305 7071 7311 7336
refl 529
law 7338
subst 7302 528 7071 7337 7339
subst 7069 7275 7073 7300 7340
subst 7069 7073 6928 7274 7341
refl 530
law 7343
subst 7068 529 6928 7342 7344
subst 6924 6929 6918 7067 7345
subst 6923 530 6918 7346 7344
+ 6912 6971
+ 6909 7348
+ 6907 7349
+ 64 7350
+ 17 7351
+ 17 6931
+ 6935 7353
+ 6932 7354
+ 6930 7355
+ 2110 7356
+ 112 7357
= 7358 1
+ 17 7350
+ 64 7360
+ 112 7356
+ 2110 7362
= 7363 6947
= 7362 1
+ 17 7349
+ 6907 7366
+ 112 7355
+ 6930 7368
= 7369 6954
= 7368 1
+ 17 7348
+ 6909 7372
+ 112 7354
+ 6932 7374
= 7375 6961
= 7374 1
+ 6912 6972
+ 112 7353
+ 6935 7379
= 7380 6968
refl 7378
law 7382
subst 7381 6972 6914 6979 7383
+ 112 6968
+ 6935 113
= 7385 7386
spec 6976 6912 6977
spec 7387 6971 7388
subst 7377 7378 6915 7384 7389
refl 7373
law 7391
subst 7376 7372 6915 7390 7392
+ 112 6961
+ 6932 113
= 7394 7395
spec 6976 6909 6977
spec 7396 7348 7397
subst 7371 7373 6916 7393 7398
refl 7367
law 7400
subst 7370 7366 6916 7399 7401
+ 112 6954
+ 6930 113
= 7403 7404
spec 6976 6907 6977
spec 7405 7349 7406
subst 7365 7367 6917 7402 7407
refl 7361
law 7409
subst 7364 7360 6917 7408 7410
+ 112 6947
+ 2110 113
= 7412 7413
spec 6976 64 6977
spec 7414 7350 7415
subst 7359 7361 6918 7411 7416
= 6904 113
= 6903 1
* 1 112
+ 1 7420
+ 51 7421
* 7422 6971
* 5 127
+ 5 7424
+ 51 7425
* 7426 7353
= 7427 1
+ 6907 7097
+ 64 7429
+ 6971 7430
+ 6930 7099
+ 2110 7432
+ 7353 7433
= 7434 1
+ 6912 6908
+ 6909 7436
+ 6907 7437
+ 64 7438
+ 5 7439
+ 6935 6931
+ 6932 7441
+ 6930 7442
+ 2110 7443
+ 17 7444
= 7445 1
+ 5 7438
+ 64 7447
+ 17 7443
+ 2110 7449
= 7450 6947
= 7449 1
+ 5 7437
+ 6907 7453
+ 17 7442
+ 6930 7455
= 7456 6954
= 7455 1
+ 5 7436
+ 6909 7459
+ 17 7441
+ 6932 7461
= 7462 6961
+ 17 6968
+ 6935 25
= 7464 7465
spec 6529 6912 6530
spec 7466 6908 7467
refl 7460
law 7469
subst 7463 7459 7348 7468 7470
+ 17 6961
+ 6932 25
= 7472 7473
spec 6529 6909 6530
spec 7474 7436 7475
subst 7458 7460 7349 7471 7476
refl 7454
law 7478
subst 7457 7453 7349 7477 7479
+ 17 6954
+ 6930 25
= 7481 7482
spec 6529 6907 6530
spec 7483 7437 7484
subst 7452 7454 7350 7480 7485
refl 7448
law 7487
subst 7451 7447 7350 7486 7488
+ 17 6947
+ 2110 25
= 7490 7491
spec 6529 64 6530
spec 7492 7438 7493
subst 7446 7448 7351 7489 7494
+ 6908 7430
+ 5 7496
+ 6931 7433
+ 17 7498
= 7499 25
= 7498 1
+ 6908 7429
+ 64 7502
+ 6931 7432
+ 2110 7504
= 7505 6947
= 7504 1
+ 6908 7097
+ 6907 7508
+ 6931 7099
+ 6930 7510
= 7511 6954
= 7510 1
+ 6908 6912
+ 6909 7514
+ 6931 6935
+ 6932 7516
= 7517 6961
spec 6987 6912 6988
refl 7515
law 7520
subst 7518 7514 7436 7519 7521
+ 6931 6961
+ 6932 6985
= 7523 7524
+ 6102 8
+ 6102 1
+ 5 7527
= 7526 7528
all 7529
spec 34 6908 1084
spec 7530 6909 7531
spec 7525 6912 7532
subst 7513 7515 7437 7522 7533
refl 7509
law 7535
subst 7512 7508 7437 7534 7536
+ 6931 6954
+ 6930 6985
= 7538 7539
spec 7530 6907 7531
spec 7540 7097 7541
subst 7507 7509 7438 7537 7542
refl 7503
law 7544
subst 7506 7502 7438 7543 7545
+ 6931 6947
+ 2110 6985
= 7547 7548
spec 7530 64 7531
spec 7549 7429 7550
subst 7501 7503 7439 7546 7551
refl 7497
law 7553
subst 7500 7496 7439 7552 7554
+ 7353 1
+ 17 6985
= 7556 7557
spec 6178 6908 6179
spec 7558 7430 7559
subst 7435 7497 7440 7555 7560
subst 7435 7440 7351 7495 7561
* 51 6971
* 7421 6971
+ 7563 7564
* 51 7353
* 7425 7353
+ 7566 7567
= 7568 1
+ 6971 7564
+ 7353 7567
= 7571 7556
= 7567 1
+ 6907 6912
+ 7304 7574
+ 6930 6935
+ 7306 7576
= 7577 1
+ 6909 7574
+ 64 7579
+ 6932 7576
+ 2110 7581
= 7582 6947
+ 6932 6954
+ 6930 6961
= 7584 7585
+ 7028 1
+ 5 7587
= 7031 7588
all 7589
spec 34 6909 1084
spec 7590 6907 7591
spec 7586 6912 7592
refl 7580
law 7594
subst 7583 7579 7429 7593 7595
spec 7309 7574 7310
subst 7578 7580 7430 7596 7597
* 7420 6971
+ 7314 7599
* 5 7353
* 7424 7353
+ 7601 7602
= 7603 1
+ 7304 7599
+ 7306 7602
= 7606 7307
= 7602 1
* 7420 5
* 7420 6908
+ 7609 7610
* 7424 17
* 7424 6931
+ 7612 7613
= 7614 1
+ 6907 7610
+ 6930 7613
= 7617 6954
= 7613 1
* 112 6908
* 1 7620
* 127 6931
* 5 7622
= 7623 59
= 7622 1
* 432 112
* 6901 127
= 7627 6773
refl 7626
law 7629
subst 7628 432 6908 7325 7630
= 1 7627
* 6901 1
* 127 340
= 7633 7634
all 6792
spec 86 112 1084
spec 7636 17 7637
spec 7635 112 7638
subst 7632 7626 7620 7639 7630
subst 7625 7626 7152 7631 7640
subst 7625 7152 6911 7166 7641
refl 7621
law 7643
subst 7624 7620 6911 7642 7644
* 7424 1
* 5 1142
= 7646 7647
spec 85 112 2136
spec 7648 6908 7649
subst 7619 7621 6912 7645 7650
refl 7616
law 7652
subst 7618 7610 6912 7651 7653
+ 1 7613
= 7614 7655
= 7612 1
* 1 148
* 5 146
= 7659 59
spec 7323 5 7324
refl 7658
law 7662
subst 7660 148 6906 7661 7663
spec 7648 5 7649
subst 7657 7658 6907 7664 7665
refl 7611
law 7667
subst 7656 7609 6907 7666 7668
subst 7615 7616 7574 7654 7669
* 7424 25
+ 7612 7646
= 7671 7672
* 17 255
* 7674 8
* 7674 5
* 7674 1
+ 7676 7677
= 7675 7678
all 7679
spec 74 7420 1084
spec 7680 5 7681
spec 7673 6908 7682
subst 7608 7611 7574 7670 7683
refl 7605
law 7685
subst 7607 7599 7574 7684 7686
+ 1 7602
= 7603 7688
refl 7600
law 7690
subst 7689 7314 7304 7319 7691
subst 7604 7605 7575 7687 7692
* 7425 1
+ 59 7646
= 7694 7695
spec 79 7420 6352
spec 7696 6971 7697
subst 7573 7600 7575 7693 7698
subst 7573 7575 7430 7598 7699
refl 7570
law 7701
subst 7572 7564 7430 7700 7702
+ 1 7567
= 7568 7704
= 7566 1
* 51 6908
+ 221 7707
* 51 6931
+ 1464 7709
= 7710 1
+ 5 7707
+ 17 7709
= 7713 25
spec 56 6908 1084
refl 7712
law 7716
subst 7714 7707 6908 7715 7717
+ 1 7709
= 7710 7719
spec 56 5 1084
refl 7708
law 7722
subst 7720 221 5 7721 7723
subst 7711 7712 6971 7718 7724
* 51 25
+ 1464 55
= 7726 7727
* 51 8
+ 221 55
= 7729 7730
all 7731
spec 74 51 1084
spec 7732 5 7733
spec 7728 6908 7734
subst 7706 7708 6971 7725 7735
refl 7565
law 7737
subst 7705 7563 6971 7736 7738
subst 7569 7570 7431 7703 7739
* 7426 1
+ 55 7694
= 7741 7742
spec 6443 7421 6444
spec 7743 6971 7744
subst 7428 7565 7431 7740 7745
subst 7428 7431 7351 7562 7746
* 7422 524
* 7426 6902
= 7749 7741
refl 7748
law 7751
subst 7750 524 6971 7329 7752
* 1 6902
= 6903 7754
= 740 1
+ 7421 51
+ 7425 51
= 7758 1
+ 51 7420
+ 1 7760
+ 5 298
+ 51 8
= 7762 7763
spec 34 1 1084
spec 33 51 7765
spec 7764 7420 7766
+ 7420 51
+ 1 7768
+ 7424 51
+ 5 7770
= 7771 8
+ 7424 1
+ 1 7424
= 7773 7774
spec 15 7420 1084
spec 7775 51 7776
refl 7769
law 7778
subst 7772 7768 7760 7777 7779
+ 7425 1
+ 5 7773
= 7781 7782
spec 22 7420 6221
spec 7783 51 7784
subst 7759 7769 7761 7780 7785
subst 7759 7761 7422 7767 7786
s 7421
= 1 7758
+ 7421 0
s 7790
+ 7425 0
s 7792
= 7793 193
add0 7421
law 7795
refl 7791
law 7797
subst 7794 7790 7421 7796 7798
addS 7421 0
law 7800
subst 7759 7791 7788 7799 7801
refl 7757
law 7803
subst 7789 7757 7788 7802 7804
= 740 193
= 642 1
* 7072 1
* 6421 5
= 7809 1
+ 55 340
+ 221 1520
= 7812 1
+ 1 340
+ 5 1520
= 7815 8
spec 7323 1 7324
refl 7814
law 7818
subst 7816 340 7420 7817 7819
+ 1 1520
= 7812 7821
refl 7811
law 7823
subst 7822 55 1 1337 7824
subst 7813 7814 7421 7820 7825
* 6421 1
+ 55 1142
= 7827 7828
spec 6443 112 6444
spec 7829 1 7830
subst 7810 7811 7421 7826 7831
= 642 64
refl 387
law 7834
subst 7833 382 7072 7297 7835
subst 7807 7808 7421 7832 7836
refl 523
law 7838
subst 7806 387 7421 7837 7839
subst 7756 7788 7757 7805 7840
subst 7756 7757 7422 7787 7841
refl 525
law 7843
subst 7755 523 7422 7842 7844
subst 7419 7748 7423 7753 7845
subst 7419 7423 7351 7747 7846
refl 526
law 7848
subst 7418 525 7351 7847 7849
subst 6905 7352 6918 7417 7850
subst 6905 6918 530 7347 7851
gen 7852
gen 7853
gen 7854
gen 7855
mp 535 6900 7856
intro 7857
imp 502 5619
all 7859
imp 7860 89
all 7861
imp 7862 89
imp 204 7863
all 7864
spec 7864 1 1084
mp 92 7866 1632
intro 7867
imp 386 5619
all 7869
imp 7870 89
all 7871
imp 7872 89
imp 319 7873
imp 7864 7874
all 7875
imp 1097 513
all 7877
imp 7878 89
all 7879
imp 7880 89
imp 97 7881
ind 7864
* 6 112
s 7884
* 7885 1
* 241 0
s 7887
= 7886 7888
imp 7889 89
all 7890
imp 7891 89
imp 1097 7892
all 7893
spec 7879 0 1084
mp 7894 7895 1192
intro 7896
intro 7897
mp 7882 7883 7898
spec 4820 5 4821
mp 102 7900 4823
mp 319 7901 1084
mp 204 1084 7902
= 7 292
imp 7904 89
all 7905
imp 7906 89
* 4296 17
s 7908
= 5629 7909
imp 7910 89
all 7911
imp 7912 89
imp 7907 7913
all 7914
imp 7915 89
all 7916
imp 7917 89
* 463 5
= 7919 5841
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
= 113 112
imp 7926 89
all 7927
imp 7928 89
* 593 5
= 7930 5852
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 2371 7937
imp 5780 7938
imp 4294 7939
imp 4287 7940
imp 3814 4344
imp 331 7942
all 7943
* 759 5
s 5877
= 7945 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 319 7953
imp 4425 7954
imp 7944 7955
imp 4340 7956
all 7957
= 298 598
imp 7959 89
all 7960
imp 7961 89
= 59 764
imp 7963 89
all 7964
imp 7965 89
imp 447 7966
imp 331 7967
all 7968
* 792 5
* 3493 1
s 7971
= 7970 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 319 7979
imp 458 7980
imp 7969 7981
imp 7962 7982
all 7983
all 7984
spec 479 112 1084
spec 7985 17 7986
spec 7958 17 7987
spec 7941 5 7988
mp 443 7989 1084
mp 454 7990 1084
spec 92 17 1084
mp 7929 7991 7992
mp 814 7993 1084
= 7 637
imp 7995 89
all 7996
imp 7997 89
* 5982 17
s 7999
= 6014 8000
imp 8001 89
all 8002
imp 8003 89
imp 7998 8004
all 8005
imp 8006 89
all 8007
imp 8008 89
= 7 863
imp 8010 89
all 8011
imp 8012 89
* 4569 1
* 4600 17
s 8015
= 8014 8016
imp 8017 89
all 8018
imp 8019 89
imp 8013 8020
all 8021
imp 8022 89
all 8023
imp 8024 89
* 127 8000
+ 8026 17
* 5982 8027
s 8028
= 6014 8029
imp 8030 89
all 8031
imp 8032 89
imp 7998 8033
all 8034
* 17 5841
+ 8036 1
spec 8023 8037 1084
* 792 1
= 8039 5
imp 8040 89
all 8041
imp 8042 89
s 6092
* 5678 8044
* 112 8044
+ 8046 5
* 4296 8047
s 8048
= 1 8029
* 5982 1
s 8051
* 127 8052
+ 8053 1
* 5982 8054
s 8055
* 5984 8052
= 8056 8057
* 4600 1
s 8059
* 5 8060
+ 8061 1
* 4600 8062
s 8063
* 4600 5
s 8065
* 8066 8060
= 8064 8067
all 8068
spec 490 4296 1084
spec 8069 112 8070
spec 8058 5 8071
refl 8049
law 8073
subst 8050 8049 8045 8072 8074
imp 2175 89
* 5984 8000
= 6014 8077
imp 8078 89
all 8079
imp 8080 89
* 4600 255
s 8082
= 8039 8083
imp 8084 89
all 8085
imp 8086 89
* 8083 5
= 8039 8088
imp 8089 89
all 8090
imp 8091 89
imp 8087 8092
= 5934 17
imp 8094 89
all 8095
imp 8096 89
= 5934 69
imp 8098 89
all 8099
imp 8100 89
imp 8097 8101
all 8102
* 193 591
s 8104
spec 351 8105 1084
spec 8103 5678 8106
spec 8093 8044 8107
= 8014 8083
imp 8109 89
all 8110
imp 8111 89
imp 6011 8112
spec 8113 1 1084
spec 210 1 1084
spec 209 127 8115
spec 217 1 1084
spec 216 127 8117
mp 7998 8118 1084
mp 3652 8116 8119
mp 8076 8120 1084
mp 1598 8114 8121
mp 6018 8108 8122
mp 8081 1084 8123
intro 8124
* 4600 112
s 8126
* 8083 8127
= 8014 8128
imp 8129 89
all 8130
imp 8131 89
subst 1613 1 127 1084 1615
* 863 764
s 8134
* 8135 1
= 8136 5
imp 8137 89
all 8138
imp 8139 89
* 8044 5678
= 1 8077
* 5984 1
* 1 5984
= 8143 8144
spec 66 5678 1084
spec 8145 8044 8146
refl 8045
law 8148
subst 8142 8045 8141 8147 8149
* 3463 1
= 8151 8000
imp 8152 89
all 8153
imp 8154 89
= 8136 8127
imp 8156 89
all 8157
imp 8158 89
* 8127 5
= 8136 8160
imp 8161 89
all 8162
imp 8163 89
imp 8159 8164
* 1829 797
s 8166
* 8167 1
= 8168 17
imp 8169 89
all 8170
imp 8171 89
= 8168 69
imp 8173 89
all 8174
imp 8175 89
imp 8172 8176
all 8177
spec 351 3434 1084
spec 8178 8044 8179
spec 8165 5678 8180
* 3434 17
= 8182 8044
spec 8153 17 1084
mp 8183 8184 1084
intro 8185
mp 8155 8181 8186
subst 8140 8141 8045 8150 8187
subst 8132 127 1 8133 8188
mp 8081 1084 8189
intro 8190
mp 8076 8125 8191
intro 8192
dne 8193
subst 8043 8045 8049 8075 8194
intro 8195
gen 8196
mp 8035 8038 8197
intro 8198
mp 8025 1084 8199
intro 8200
gen 8201
mp 7922 1084 8202
intro 8203
dne 8204
mp 8009 1084 8205
intro 8206
gen 8207
mp 7925 7994 8208
intro 8209
dne 8210
mp 7918 1084 8211
intro 8212
gen 8213
mp 7862 7903 8214
intro 8215
dne 8216
intro 8217
intro 8218
gen 8219
mp 7876 7899 8220
mp 7865 7868 8221
intro 8222
intro 8223
gen 8224
gen 8225
mp 522 7858 8226
intro 8227
s 148
* 17 8229
+ 8230 5
* 112 8231
s 8232
= 8233 1
* 17 17
* 5 8235
* 1 8236
+ 1914 2110
+ 8237 8238
+ 51 8239
s 432
* 8241 8229
= 1 8242
= 8242 1
+ 51 2110
+ 51 1914
* 8245 8246
+ 51 6908
+ 51 6906
* 8248 8249
= 8250 1
+ 8237 2110
+ 8246 8252
* 5 6911
+ 8254 6908
+ 8249 8255
= 8256 1
+ 1914 8252
+ 51 8258
+ 6906 8255
+ 51 8260
= 8261 298
+ 8254 1
+ 6906 8263
+ 6906 1
+ 8254 8265
= 8264 8266
+ 2498 8
+ 2498 1
+ 5 8269
= 8268 8270
all 8271
spec 34 1914 1084
spec 8272 8237 8273
spec 8267 2110 8274
refl 8259
law 8276
subst 8262 8258 8239 8275 8277
+ 8249 1
+ 51 8265
= 8279 8280
+ 6439 1
= 8282 7763
all 8283
spec 23 51 1084
spec 8284 1914 8285
spec 8281 8252 8286
subst 8257 8259 8240 8278 8287
* 51 8246
* 2110 8246
+ 8289 8290
* 51 8249
* 6908 8249
+ 8292 8293
= 8294 1
+ 8246 8290
+ 8249 8293
= 8297 8279
= 8293 1
+ 2110 8237
+ 6908 1
+ 1 6908
= 8301 8302
spec 15 2110 1084
spec 8303 8237 8304
* 2110 1914
+ 7224 8306
* 6908 51
* 6908 6906
+ 8308 8309
= 8310 1
+ 2110 8306
+ 6908 8309
= 8313 8301
= 8309 1
* 1 8235
* 5 8316
* 5 6910
* 17 8318
= 8319 1
* 64 8235
spec 7233 8235 7234
* 59 8235
* 69 6910
* 1 6910
= 8324 8325
= 70 1914
spec 66 5 1084
spec 8327 1 8328
refl 8323
law 8330
subst 8326 59 64 8329 8331
= 1 8324
* 148 1
* 112 59
= 8334 8335
all 8336
spec 86 5 1084
spec 8337 1 8338
spec 84 8235 8339
subst 8333 8323 8317 8340 8331
subst 8320 8323 8321 8332 8341
subst 8320 8321 8237 8322 8342
* 17 1914
* 5 8344
* 112 6906
* 17 8346
= 8347 70
= 8346 1
* 1914 17
* 6906 1
* 5 340
= 8351 8352
spec 85 17 2136
spec 8353 17 8354
* 70 17
* 148 112
= 8357 7420
= 340 7420
spec 66 17 1084
spec 8359 1 8360
refl 8356
law 8362
subst 8358 70 1914 8361 8363
= 1 8357
spec 7163 1 7164
spec 8336 17 8366
subst 8365 8356 8344 8367 8363
subst 8349 8356 8350 8364 8368
subst 8349 8350 8316 8355 8369
refl 8345
law 8371
subst 8348 8344 8316 8370 8372
* 17 340
= 7251 8374
spec 8337 17 8338
spec 8375 1914 8376
subst 8315 8345 8317 8373 8377
subst 8315 8317 8237 8343 8378
refl 8312
law 8380
subst 8314 8306 8237 8379 8381
+ 1 8309
= 8310 8383
spec 53 2110 1084
refl 8307
law 8386
subst 8384 7224 2110 8385 8387
subst 8311 8312 8300 8382 8388
* 6908 298
+ 8308 7251
= 8390 8391
* 6931 8
* 6931 5
+ 8394 7157
= 8393 8395
all 8396
spec 74 2110 1084
spec 8397 51 8398
spec 8392 1914 8399
subst 8299 8307 8300 8389 8400
subst 8299 8300 8252 8305 8401
refl 8296
law 8403
subst 8298 8290 8252 8402 8404
+ 1 8293
= 8294 8406
= 8292 1
* 51 51
* 51 1914
+ 8409 8410
* 51 6906
+ 8409 8412
= 8413 1
+ 51 8410
+ 51 8412
= 8416 298
spec 56 1914 1084
refl 8415
law 8419
subst 8417 8410 1914 8418 8420
+ 1 8412
= 8413 8422
spec 56 51 1084
refl 8411
law 8425
subst 8423 8409 51 8424 8426
subst 8414 8415 8246 8421 8427
* 51 298
+ 8409 55
= 8429 8430
spec 7732 51 7733
spec 8431 1914 8432
subst 8408 8411 8246 8428 8433
refl 8291
law 8435
subst 8407 8289 8246 8434 8436
subst 8295 8296 8253 8405 8437
* 8248 1
+ 55 7251
= 8439 8440
spec 6443 2110 6444
spec 8441 8246 8442
subst 8251 8291 8253 8438 8443
subst 8251 8253 8240 8288 8444
* 8245 481
* 8248 8229
= 8447 8439
= 8229 1
+ 1914 51
+ 1 6906
= 8265 8451
spec 15 1914 1084
spec 8452 51 8453
s 1914
+ 6906 51
= 1 8456
= 8456 1
+ 1914 0
s 8459
+ 6906 0
s 8461
= 8462 193
add0 1914
law 8464
refl 8460
law 8466
subst 8463 8459 1914 8465 8467
addS 1914 0
law 8469
subst 8458 8460 8455 8468 8470
refl 8450
law 8472
subst 8457 8450 8455 8471 8473
= 8229 193
refl 481
law 8476
subst 8475 70 1914 8361 8477
subst 8449 8455 8450 8474 8478
subst 8449 8450 8246 8454 8479
refl 8446
law 8481
subst 8448 481 8246 8480 8482
* 1 8229
= 8242 8484
= 8241 1
+ 2110 51
spec 8303 51 8304
s 2110
+ 6908 51
= 1 8490
= 8490 1
+ 2110 0
s 8493
+ 6908 0
s 8495
= 8496 193
add0 2110
law 8498
refl 8494
law 8500
subst 8497 8493 2110 8499 8501
addS 2110 0
law 8503
subst 8492 8494 8489 8502 8504
refl 8487
law 8506
subst 8491 8487 8489 8505 8507
= 8241 193
spec 8359 5 8360
refl 486
law 8511
subst 8509 69 2110 8510 8512
subst 8486 8489 8487 8508 8513
subst 8486 8487 8245 8488 8514
refl 487
law 8516
subst 8485 486 8245 8515 8517
subst 8244 8446 8247 8483 8518
subst 8244 8247 8240 8445 8519
subst 8243 487 8240 8520 8517
+ 8239 51
+ 6906 6908
+ 8254 8523
+ 8524 51
= 8525 1
+ 51 8238
+ 8237 8527
+ 8254 298
+ 51 8263
= 8529 8530
* 17 6934
+ 8532 8
+ 8532 1
+ 5 8534
= 8533 8535
all 8536
spec 34 8237 1084
spec 8537 51 8538
spec 8531 8238 8539
+ 8238 51
+ 8237 8541
+ 8523 51
+ 8254 8543
= 8544 8263
= 8543 1
+ 1914 8245
+ 6906 298
= 8548 8280
spec 8272 51 8273
spec 8549 2110 8550
+ 1914 8487
+ 6906 8490
= 8553 8265
refl 8552
law 8555
subst 8554 8487 8245 8488 8556
+ 8523 1
+ 6906 8301
= 8558 8559
+ 2498 5
+ 8561 1
= 8562 8268
all 8563
spec 23 1914 1084
spec 8564 2110 8565
spec 8560 51 8566
subst 8546 8552 8547 8557 8567
subst 8546 8547 8527 8551 8568
refl 8542
law 8570
subst 8545 8541 8527 8569 8571
+ 8524 1
+ 8254 8558
= 8573 8574
+ 8532 5
+ 8576 1
= 8577 8533
all 8578
spec 23 8237 1084
spec 8579 8238 8580
spec 8575 51 8581
subst 8526 8542 8528 8572 8582
subst 8526 8528 8240 8540 8583
s 8239
= 1 8525
+ 8239 0
s 8587
+ 8524 0
s 8589
= 8590 193
add0 8239
law 8592
refl 8588
law 8594
subst 8591 8587 8239 8593 8595
addS 8239 0
law 8597
subst 8526 8588 8585 8596 8598
refl 8522
law 8600
subst 8586 8522 8585 8599 8601
= 8233 193
= 8232 1
* 1 2110
+ 8605 5
+ 1 8606
* 17 8607
* 5 6908
+ 8609 17
+ 5 8610
* 112 8611
= 8612 1
* 17 8606
+ 70 8614
* 112 8610
+ 148 8616
= 8617 1
+ 1914 8614
+ 6906 8616
= 8620 8265
= 8616 1
* 17 8605
+ 8623 69
* 112 8609
+ 8625 432
= 8626 1
+ 8237 69
+ 8254 432
= 8629 8263
refl 8628
law 8631
subst 8630 69 2110 8510 8632
+ 1 432
= 8626 8634
= 8625 1
* 17 2110
* 1 8637
* 5 7620
= 8639 59
= 7620 1
* 2110 17
spec 8375 17 8376
* 69 17
= 7626 7420
refl 8644
law 8646
subst 8645 69 2110 8510 8647
= 1 7626
* 432 1
* 112 70
= 8650 8651
spec 7163 5 7164
spec 8652 17 8653
subst 8649 8644 8637 8654 8647
subst 8641 8644 8642 8648 8655
subst 8641 8642 8236 8643 8656
refl 8638
law 8658
subst 8640 8637 8236 8657 8659
* 1914 2110
spec 8353 2110 8354
* 70 2110
* 148 6908
= 8664 6909
refl 8663
law 8666
subst 8665 70 1914 8361 8667
= 1 8664
spec 8336 2110 8366
subst 8669 8663 8623 8670 8667
subst 8636 8663 8661 8668 8671
subst 8636 8661 8638 8662 8672
subst 8636 8638 8237 8660 8673
refl 8624
law 8675
subst 8635 8623 8237 8674 8676
subst 8627 8628 8252 8633 8677
+ 8609 1
* 112 8679
+ 8625 340
= 8680 8681
spec 7130 8605 7131
spec 8682 5 8683
subst 8622 8624 8252 8678 8684
refl 8619
law 8686
subst 8621 8614 8252 8685 8687
+ 1 8616
= 8617 8689
refl 8615
law 8691
subst 8690 70 1914 8361 8692
subst 8618 8619 8258 8688 8693
spec 7130 1 7131
spec 6288 8606 8695
subst 8613 8615 8258 8694 8696
subst 8613 8258 8239 8275 8697
= 8232 340
= 8231 1
+ 8606 1
+ 8610 5
= 8702 1
+ 8605 13
+ 8609 8
+ 5 8679
= 8705 8706
* 17 6931
+ 8708 8
+ 8708 1
+ 5 8710
= 8709 8711
all 8712
spec 34 8605 1084
spec 8713 1 8714
spec 8707 5 8715
+ 8605 8
+ 8609 18
= 8718 8679
refl 8717
law 8720
subst 8719 8 13 6487 8721
+ 8610 1
+ 8609 25
= 8723 8724
+ 8708 5
+ 8726 1
= 8727 8709
all 8728
spec 23 8605 1084
spec 8729 5 8730
spec 8725 1 8731
subst 8703 8717 8704 8722 8732
subst 8703 8704 8607 8716 8733
= 8231 13
= 8230 1
* 5 8246
* 17 8249
= 8738 1
+ 5 8605
spec 5592 8605 5593
* 5 1914
+ 6272 8742
* 17 6906
+ 6275 8744
= 8745 1
+ 5 8742
+ 17 8744
= 8748 25
= 8744 1
* 64 17
spec 7233 17 7234
* 59 17
* 69 112
= 8754 7420
refl 8753
law 8756
subst 8755 59 64 8329 8757
= 1 8754
spec 84 17 8339
subst 8759 8753 8742 8760 8757
subst 8750 8753 8751 8758 8761
subst 8750 8751 8605 8752 8762
refl 8747
law 8764
subst 8749 8742 8605 8763 8765
+ 1 8744
= 8745 8767
refl 8743
law 8769
subst 8768 6272 5 6298 8770
subst 8746 8747 8740 8766 8771
spec 6305 1914 6306
subst 8739 8743 8740 8772 8773
subst 8739 8740 8606 8741 8774
= 8230 70
refl 482
law 8777
subst 8776 481 8246 8480 8778
subst 8736 8737 8606 8775 8779
refl 483
law 8781
subst 8735 482 8606 8780 8782
subst 8700 8701 8607 8734 8783
refl 484
law 8785
subst 8699 483 8607 8784 8786
subst 8604 8608 8239 8698 8787
refl 485
law 8789
subst 8603 484 8239 8788 8790
subst 8234 8585 8522 8602 8791
subst 8234 8522 8240 8584 8792
subst 8234 8240 487 8521 8793
gen 8794
gen 8795
gen 8796
mp 491 8228 8797
intro 8798
* 2774 5
* 3434 1
s 8801
= 8800 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
= 58 255
imp 8810 89
all 8811
spec 4293 193 1084
spec 326 1 1084
mp 326 8813 8814
= 113 127
imp 8816 89
all 8817
imp 8818 89
imp 709 186
imp 4128 8820
spec 1181 17 1182
spec 8821 112 8822
+ 193 5
= 8824 17
spec 500 5 1084
+ 6 17
= 8827 1
+ 51 13
+ 168 5
= 1 8830
= 8830 1
+ 51 17
+ 8833 5
= 8834 1
+ 51 18
= 8836 298
refl 7763
law 8838
subst 8837 8 13 6487 8839
+ 8833 1
+ 51 25
= 8841 8842
spec 8284 5 8285
spec 8843 1 8844
subst 8835 7763 8829 8840 8845
= 8830 13
= 168 1
spec 5592 51 5593
+ 17 51
= 1 8850
= 8850 1
+ 17 0
s 8853
= 8854 193
add0 5
law 8856
refl 1496
law 8858
subst 8855 1495 5 8857 8859
addS 5 0
law 8861
subst 8852 1496 6 8860 8862
refl 1490
law 8864
subst 8851 1490 6 8863 8865
subst 8848 1490 6439 8849 8866
refl 7
law 8868
subst 8847 6 6439 8867 8869
subst 8832 8282 8829 8846 8870
subst 8831 7 8829 8871 8869
+ 298 5
spec 8284 1 8285
spec 8283 5 8874
= 8827 42
refl 8824
law 8877
subst 8876 193 298 1516 8878
subst 8828 8873 8829 8875 8879
subst 8828 8829 7 8872 8880
subst 8828 7 17 1084 8881
mp 8825 8826 8882
intro 8883
mp 502 8823 8884
mp 8819 8885 1084
mp 2371 8815 8886
* 4447 5
s 8151
= 8888 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
* 2774 1
* 2773 2773
* 2773 8898
s 8899
= 8897 8900
imp 8901 89
all 8902
= 298 2773
imp 8904 89
all 8905
imp 8906 89
spec 430 459 1084
= 298 642
imp 8909 89
all 8910
imp 8911 89
imp 331 8912
imp 5788 8913
spec 338 168 1084
spec 8914 255 8915
mp 5784 8916 5819
mp 4340 8917 1084
mp 8907 8908 8918
* 637 764
s 8920
* 8921 5
s 8136
= 8922 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
* 292 17
* 292 4446
* 8931 8932
+ 8933 5
* 4447 8934
= 8935 8889
imp 8936 89
all 8937
imp 8938 89
* 382 5
* 382 2773
* 8940 8941
+ 8942 1
spec 8928 8943 1084
* 2774 8943
* 3434 8942
s 8946
= 8945 8947
spec 8937 8942 1084
= 8935 1
* 2774 8942
+ 8951 8897
* 4447 8933
+ 8953 8888
= 8954 1
+ 8951 8900
* 4446 4446
* 4446 8957
s 8958
+ 8953 8959
= 8960 1
* 592 8942
s 8962
+ 8951 8963
* 3347 8933
s 8965
+ 8953 8966
= 8967 1
+ 2774 592
* 8969 8942
s 8970
+ 4447 3347
* 8972 8933
s 8973
* 1 8933
s 8975
= 8974 8976
= 1 3463
= 3463 1
+ 382 168
* 8980 591
s 8981
+ 292 382
* 8983 598
s 8984
= 8985 1
+ 2773 592
s 8987
= 1 8972
+ 4447 1
+ 4446 1
s 8991
= 8990 8992
spec 11 2773 1084
spec 8993 592 8994
refl 8969
law 8996
subst 8989 8969 8988 8995 8997
= 8985 193
* 8983 1
+ 645 387
= 9000 9001
+ 637 5
* 9003 1
+ 5052 59
= 9004 9005
all 9006
spec 80 382 1084
spec 9007 168 9008
spec 9002 591 9009
refl 8982
law 9011
subst 8999 8981 8987 9010 9012
subst 8986 8988 8969 8998 9013
s 2126
= 3463 9015
+ 382 17
s 9017
= 1 8983
addS 382 17
law 9020
refl 8980
law 9022
subst 9019 8980 9018 9021 9023
= 637 193
+ 292 112
= 1 9026
refl 9017
law 9028
subst 9027 9017 127 1084 9029
refl 292
law 9031
subst 9025 127 9017 9030 9032
subst 6450 9018 8980 9024 9033
refl 3434
law 9035
subst 9016 292 8980 9034 9036
subst 8979 8982 8969 9014 9037
subst 8978 3434 8969 9038 9036
refl 8971
law 9040
subst 8977 8969 3434 9039 9041
+ 8951 8962
s 9043
+ 8953 8965
s 9045
= 9046 193
= 1 8973
* 8972 1
* 4447 1
* 3347 1
+ 9050 9051
= 9049 9052
+ 8921 5
* 9054 1
* 8921 1
+ 9056 59
= 9055 9057
all 9058
spec 80 2774 1084
spec 9059 592 9060
spec 9053 8942 9061
refl 8970
law 9063
subst 9048 8970 9043 9062 9064
refl 9044
law 9066
subst 9047 9043 8970 9065 9067
addS 8951 8962
law 9069
subst 8968 9044 8971 9068 9070
subst 8968 8971 8947 9042 9071
+ 8953 193
= 8960 9073
= 1 8965
= 8965 1
* 168 8940
* 591 8941
* 9077 9078
* 598 8932
* 1 9080
= 9081 8958
* 382 8931
= 1 9083
= 9083 1
* 168 5
* 382 9086
* 382 17
* 292 9088
= 9089 645
refl 9087
law 9091
subst 9090 9086 591 1084 9092
+ 8609 6906
+ 2110 9094
+ 5 9095
= 1 9089
= 9089 1
+ 5 2110
* 7072 9099
* 6421 6913
= 9101 1
+ 9099 9094
+ 6913 1
+ 17 8301
= 9104 9105
spec 6178 2110 6179
spec 9106 9094 9107
* 51 9099
* 112 9099
+ 9109 9110
* 51 6913
* 127 6913
+ 9112 9113
= 9114 1
+ 9099 9110
+ 6913 9113
= 9117 9104
= 9113 1
+ 6906 8609
+ 1 2498
= 8269 9121
spec 15 6906 1084
spec 9122 8609 9123
* 112 2110
+ 148 9125
* 127 6908
+ 146 9127
= 9128 1
+ 6906 9125
+ 2498 9127
= 9131 8269
= 9127 1
* 5 432
* 17 6901
= 9135 70
refl 9134
law 9137
subst 9136 432 6908 7325 9138
* 6906 17
* 2498 1
* 17 1142
= 9141 9142
spec 8337 112 8338
spec 9143 17 9144
* 148 17
* 146 112
= 9147 7420
refl 9146
law 9149
subst 9148 148 6906 7661 9150
= 1 9147
* 146 1
* 127 70
= 9153 9154
spec 7636 5 7637
spec 9155 17 9156
subst 9152 9146 9125 9157 9150
subst 9133 9146 9140 9151 9158
subst 9133 9140 9134 9145 9159
subst 9133 9134 8609 9139 9160
refl 9130
law 9162
subst 9132 9125 8609 9161 9163
+ 1 9127
= 9128 9165
refl 9126
law 9167
subst 9166 148 6906 7661 9168
subst 9129 9130 9120 9164 9169
* 127 25
+ 146 1142
= 9171 9172
* 255 8
+ 1559 978
= 9174 9175
all 9176
spec 74 112 1084
spec 9177 5 9178
spec 9173 2110 9179
subst 9119 9126 9120 9170 9180
subst 9119 9120 9094 9124 9181
refl 9116
law 9183
subst 9118 9110 9094 9182 9184
+ 1 9113
= 9114 9186
= 9112 1
* 51 2110
+ 221 9189
+ 1464 7707
= 9191 1
+ 5 9189
+ 17 7707
= 9194 25
spec 56 2110 1084
refl 9193
law 9197
subst 9195 9189 2110 9196 9198
+ 1 7707
= 9191 9200
refl 9190
law 9202
subst 9201 221 5 7721 9203
subst 9192 9193 9099 9199 9204
spec 7728 2110 7734
subst 9188 9190 9099 9205 9206
refl 9111
law 9208
subst 9187 9109 9099 9207 9209
subst 9115 9116 9103 9185 9210
spec 7829 9099 7830
subst 9102 9111 9103 9211 9212
subst 9102 9103 9096 9108 9213
* 7072 9086
* 6421 9088
= 9216 7827
= 9088 1
* 8833 5
* 7072 17
= 9220 1
+ 221 69
+ 1464 432
= 9223 1
+ 5 69
+ 17 432
= 9226 25
refl 9225
law 9228
subst 9227 69 2110 8510 9229
= 9223 8634
refl 9222
law 9232
subst 9231 221 5 7721 9233
subst 9224 9225 9099 9230 9234
= 7808 7811
spec 6443 17 6444
spec 9236 5 9237
subst 9221 9222 9099 9235 9238
= 9088 1914
= 382 1
spec 3931 51 3932
= 1 7279
= 7279 1
= 7284 193
add0 17
law 9246
refl 8854
law 9248
subst 9245 8853 17 9247 9249
addS 17 0
law 9251
subst 9244 8854 168 9250 9252
refl 8850
law 9254
subst 9243 8850 168 9253 9255
subst 9241 8850 8833 9242 9256
refl 9086
law 9258
subst 9240 168 8833 9257 9259
subst 9218 9219 9099 9239 9260
refl 9215
law 9262
subst 9217 9086 9099 9261 9263
* 1 9088
= 9089 9265
subst 9266 382 7072 7297 9092
subst 9098 9215 9100 9264 9267
subst 9098 9100 9096 9214 9268
subst 9097 9087 9096 9269 9092
+ 5 6906
* 8833 9271
+ 17 2498
* 7072 9273
= 9274 1
+ 2110 8609
+ 9271 9276
+ 6908 8708
+ 9273 9278
= 9279 1
+ 6906 9276
+ 5 9281
+ 2498 9278
+ 17 9283
= 9284 25
= 9283 1
+ 2110 9120
+ 2498 8708
+ 6908 9288
= 9289 8301
refl 9287
law 9291
subst 9290 9120 9094 9124 9292
+ 2498 8301
+ 6908 8269
= 9294 9295
+ 871 8
+ 871 1
+ 5 9298
= 9297 9299
all 9300
spec 34 6906 1084
spec 9301 2110 9302
spec 9296 8609 9303
subst 9286 9287 9095 9293 9304
refl 9282
law 9306
subst 9285 9281 9095 9305 9307
+ 9273 1
+ 17 8269
= 9309 9310
spec 6178 6906 6179
spec 9311 9276 9312
subst 9280 9282 9096 9308 9313
* 51 9271
* 17 9271
+ 9315 9316
* 51 9273
* 112 9273
+ 9318 9319
= 9320 1
+ 9271 9316
+ 9273 9319
= 9323 9309
= 9319 1
+ 69 8744
* 112 2498
+ 432 9327
= 9328 1
+ 2110 8744
+ 6908 9327
= 9331 8301
= 9327 1
* 2110 112
spec 8375 112 8376
* 432 127
= 9336 6773
refl 8754
law 9338
subst 9337 69 2110 8510 9339
= 1 9336
spec 8652 112 8653
subst 9341 8754 8744 9342 9339
subst 9333 8754 9334 9340 9343
subst 9333 9334 8609 9335 9344
refl 9330
law 9346
subst 9332 8744 8609 9345 9347
+ 1 9327
= 9328 9349
refl 9326
law 9351
subst 9350 69 2110 8510 9352
subst 9329 9330 9276 9348 9353
* 112 25
+ 432 340
= 9355 9356
spec 7130 5 7131
spec 9357 6906 9358
subst 9325 9326 9276 9354 9359
refl 9322
law 9361
subst 9324 9316 9276 9360 9362
+ 1 9319
= 9320 9364
= 9318 1
+ 221 8412
* 51 2498
+ 1464 9368
= 9369 1
+ 5 8412
+ 17 9368
= 9372 25
spec 56 6906 1084
refl 9371
law 9375
subst 9373 8412 6906 9374 9376
+ 1 9368
= 9369 9378
refl 9367
law 9380
subst 9379 221 5 7721 9381
subst 9370 9371 9271 9377 9382
spec 7728 6906 7734
subst 9366 9367 9271 9383 9384
refl 9317
law 9386
subst 9365 9315 9271 9385 9387
subst 9321 9322 9277 9363 9388
spec 9236 9271 9237
subst 9275 9317 9277 9389 9390
subst 9275 9277 9096 9314 9391
* 8833 8940
* 7072 8931
= 9394 7808
= 8931 1
* 7072 5
* 6421 17
= 9398 1
+ 221 148
+ 1464 146
= 9401 1
+ 5 148
+ 17 146
= 9404 25
refl 9403
law 9406
subst 9405 148 6906 7661 9407
+ 1 146
= 9401 9409
refl 9400
law 9411
subst 9410 221 5 7721 9412
subst 9402 9403 9271 9408 9413
spec 7829 5 7830
subst 9399 9400 9271 9414 9415
= 8931 1914
refl 8940
law 9418
subst 9417 382 7072 7297 9419
subst 9396 9397 9271 9416 9420
refl 9393
law 9422
subst 9395 8940 9271 9421 9423
* 1 8931
= 9083 9425
refl 9077
law 9427
subst 9426 168 8833 9257 9428
subst 9085 9393 9272 9424 9429
subst 9085 9272 9096 9392 9430
subst 9085 9096 9087 9270 9431
subst 9085 9087 2773 9093 9432
subst 9084 9077 2773 9433 9428
* 4446 1
= 9435 8958
= 1 9080
= 9080 1
* 591 382
* 9439 2773
* 598 292
* 9441 4446
* 1 4446
= 9442 9443
spec 2127 382 2128
refl 9440
law 9446
subst 9444 9439 2773 9445 9447
= 1 9442
* 9441 1
* 598 645
= 9450 9451
spec 2155 382 2156
spec 9452 2773 9453
subst 9449 9440 9078 9454 9447
subst 9438 9440 8898 9448 9455
refl 9078
law 9457
subst 9437 9078 8898 9456 9458
refl 8899
law 9460
subst 9436 8898 9078 9459 9461
subst 9082 2773 9077 9434 9462
* 8931 1
* 3347 9464
* 9083 1430
= 9465 9466
* 3393 59
* 642 1721
= 9468 9469
all 9470
* 5048 59
* 939 70
= 9472 9473
all 9474
all 9475
spec 438 168 1084
spec 9476 591 9477
spec 9471 8940 9478
spec 9467 8941 9479
subst 9076 9079 8899 9463 9480
refl 8962
law 9482
subst 9075 8962 8899 9481 9483
refl 8956
law 9485
subst 9074 8899 8962 9484 9486
subst 8961 8964 8947 9072 9487
+ 8953 1
= 8954 9489
refl 8952
law 9491
subst 9490 8897 8900 1084 9492
subst 8955 8956 8947 9488 9493
+ 8933 1
* 4447 9495
+ 8953 9050
= 9496 9497
* 8921 8
+ 8922 9056
= 9499 9500
all 9501
spec 74 2774 1084
spec 9502 8942 9503
spec 9498 1 9504
subst 8950 8952 8947 9494 9505
mp 8948 8949 9506
intro 9507
mp 8939 8944 9508
intro 9509
mp 8930 1084 9510
intro 9511
gen 9512
mp 8903 8919 9513
intro 9514
dne 9515
mp 8896 1084 9516
intro 9517
gen 9518
mp 8812 8887 9519
intro 9520
dne 9521
mp 8809 1084 9522
intro 9523
gen 9524
mp 318 1084 9525
intro 9526
dne 9527
intro 9528
intro 9529
intro 9530
intro 9531
gen 9532
gen 9533
gen 9534
gen 9535
mp 480 8799 9536
intro 9537
* 6901 69
= 9539 1
* 112 83
* 112 69
* 127 9542
= 9543 1
* 112 7232
* 146 148
= 1 9546
spec 9155 70 9156
refl 434
law 9549
subst 9547 434 9545 9548 9550
= 9543 1142
= 9542 1
* 17 148
= 1 9554
= 9554 1
= 9554 70
refl 7232
law 9558
subst 9557 70 1914 8361 9559
subst 9556 8742 8605 8763 9560
subst 9555 7232 8605 9561 9559
* 17 64
= 9125 1
* 1 69
= 9134 59
refl 9565
law 9567
subst 9566 69 2110 8510 9568
* 1914 5
spec 8353 5 8354
* 70 5
= 9146 1914
refl 9572
law 9574
subst 9573 70 1914 8361 9575
= 1 9146
spec 8336 5 8366
subst 9577 9572 9563 9578 9575
subst 9564 9572 9570 9576 9579
subst 9564 9570 9565 9571 9580
subst 9564 9565 8605 9569 9581
= 9542 340
refl 83
law 9584
subst 9583 59 64 8329 9585
subst 9553 9563 8605 9582 9586
subst 9553 8605 7232 9562 9587
refl 9541
law 9589
subst 9552 83 7232 9588 9590
subst 9544 9545 434 9551 9591
spec 7635 59 7638
subst 9540 9541 434 9592 9593
gen 9594
gen 9595
gen 9596
gen 9597
mp 439 9538 9598
intro 9599
spec 421 1 1084
mp 331 9601 1084
* 168 1
* 17 8235
s 9604
= 9603 9605
imp 9606 89
all 9607
imp 9608 89
s 59
* 6 9610
= 9611 425
spec 9607 9610 1084
s 64
* 193 9614
* 1 1
* 1 9616
s 9617
= 9615 9618
subst 3034 5 193 1084 3036
* 6 5
s 9621
* 3018 9622
= 9623 1
+ 9616 9617
+ 9616 9625
+ 9616 9626
+ 1 9627
+ 1 9628
+ 1 9629
+ 51 9630
+ 51 9631
* 193 193
* 193 9633
s 9634
* 6 6
* 6 9636
s 9637
= 1 9638
= 9638 1
+ 9631 51
+ 423 424
+ 423 9642
+ 423 9643
+ 5 9644
+ 5 9645
+ 5 9646
+ 51 9647
+ 9648 51
= 9649 1
+ 9630 51
+ 51 9651
+ 9647 51
+ 51 9653
= 9654 298
= 9653 1
+ 51 9629
+ 1 9657
spec 7764 9629 7766
+ 9629 51
+ 1 9660
+ 9646 51
+ 5 9662
= 9663 8
= 9662 1
+ 51 9628
+ 1 9666
spec 7764 9628 7766
+ 9628 51
+ 1 9669
+ 9645 51
+ 5 9671
= 9672 8
= 9671 1
+ 51 9627
+ 1 9675
spec 7764 9627 7766
+ 9627 51
+ 1 9678
+ 9644 51
+ 5 9680
= 9681 8
= 9680 1
+ 51 9626
+ 9616 9684
+ 423 298
+ 423 1
+ 51 9687
= 9686 9688
+ 8235 8
+ 8235 1
+ 5 9691
= 9690 9692
all 9693
spec 34 9616 1084
spec 9694 51 9695
spec 9689 9626 9696
+ 9626 51
+ 9616 9698
+ 9643 51
+ 423 9700
= 9701 9687
= 9700 1
+ 51 9625
+ 9616 9704
spec 9689 9625 9696
+ 9625 51
+ 9616 9707
+ 9642 51
+ 423 9709
= 9710 9687
= 9709 1
+ 51 9617
+ 9616 9713
spec 9689 9617 9696
+ 9617 51
+ 9616 9716
+ 424 51
+ 423 9718
= 9719 9687
+ 424 1
+ 1 424
= 9721 9722
spec 15 9617 1084
spec 9723 51 9724
refl 9717
law 9726
subst 9720 9716 9713 9725 9727
+ 9642 1
+ 423 9721
= 9729 9730
+ 8235 5
+ 9732 1
= 9733 9690
all 9734
spec 23 9616 1084
spec 9735 9617 9736
spec 9731 51 9737
subst 9712 9717 9714 9728 9738
subst 9712 9714 9704 9715 9739
refl 9708
law 9741
subst 9711 9707 9704 9740 9742
+ 9643 1
+ 423 9729
= 9744 9745
spec 9735 9625 9736
spec 9746 51 9747
subst 9703 9708 9705 9743 9748
subst 9703 9705 9684 9706 9749
refl 9699
law 9751
subst 9702 9698 9684 9750 9752
+ 9644 1
+ 423 9744
= 9754 9755
spec 9735 9626 9736
spec 9756 51 9757
subst 9683 9699 9685 9753 9758
subst 9683 9685 9675 9697 9759
refl 9679
law 9761
subst 9682 9678 9675 9760 9762
+ 9645 1
+ 5 9754
= 9764 9765
spec 22 9627 6221
spec 9766 51 9767
subst 9674 9679 9676 9763 9768
subst 9674 9676 9666 9677 9769
refl 9670
law 9771
subst 9673 9669 9666 9770 9772
+ 9646 1
+ 5 9764
= 9774 9775
spec 22 9628 6221
spec 9776 51 9777
subst 9665 9670 9667 9773 9778
subst 9665 9667 9657 9668 9779
refl 9661
law 9781
subst 9664 9660 9657 9780 9782
+ 9647 1
+ 5 9774
= 9784 9785
spec 22 9629 6221
spec 9786 51 9787
subst 9656 9661 9658 9783 9788
subst 9656 9658 9631 9659 9789
refl 9652
law 9791
subst 9655 9651 9631 9790 9792
+ 9648 1
+ 51 9784
= 9794 9795
spec 8284 9630 8285
spec 9796 51 9797
subst 9650 9652 9632 9793 9798
s 9631
= 1 9649
+ 9631 0
s 9802
+ 9648 0
s 9804
= 9805 193
add0 9631
law 9807
refl 9803
law 9809
subst 9806 9802 9631 9808 9810
addS 9631 0
law 9812
subst 9650 9803 9800 9811 9813
refl 9641
law 9815
subst 9801 9641 9800 9814 9816
= 9638 193
= 9637 1
+ 1 9616
+ 1 9820
+ 51 9821
* 298 9822
+ 5 423
+ 5 9824
+ 51 9825
* 6439 9826
= 9827 1
+ 1 9626
+ 9822 9829
+ 5 9643
+ 9826 9831
= 9832 1
+ 9821 9829
+ 51 9834
+ 9825 9831
+ 51 9836
= 9837 298
= 9836 1
+ 9820 9829
+ 1 9840
+ 9824 9831
+ 5 9842
= 9843 8
= 9842 1
+ 9616 9829
+ 1 9846
+ 423 9831
+ 5 9848
= 9849 8
+ 423 8
+ 5 9687
= 9851 9852
spec 9694 1 9695
spec 9853 9626 9854
refl 9847
law 9856
subst 9850 9846 9628 9855 9857
+ 9824 1
= 9859 9852
spec 22 9616 6221
spec 9860 9829 9861
subst 9845 9847 9629 9858 9862
refl 9841
law 9864
subst 9844 9840 9629 9863 9865
+ 9825 1
+ 5 9859
= 9867 9868
spec 22 9820 6221
spec 9869 9829 9870
subst 9839 9841 9630 9866 9871
refl 9835
law 9873
subst 9838 9834 9630 9872 9874
+ 9826 1
+ 51 9867
= 9876 9877
spec 8284 9821 8285
spec 9878 9829 9879
subst 9833 9835 9631 9875 9880
* 51 9822
* 1 9822
+ 9882 9883
* 51 9826
* 5 9826
+ 9885 9886
= 9887 1
+ 9822 9883
+ 9826 9886
= 9890 9876
= 9886 1
* 1 9821
+ 52 9893
* 5 9825
+ 6272 9895
= 9896 1
+ 1 9893
+ 5 9895
= 9899 8
= 9895 1
* 1 9820
+ 9616 9902
* 5 9824
+ 423 9904
= 9905 9687
* 5 8
+ 423 59
= 9907 9908
spec 73 1 6326
spec 9909 9616 9910
refl 9903
law 9912
subst 9906 9902 9625 9911 9913
spec 9909 9820 9910
subst 9901 9903 9626 9914 9915
refl 9898
law 9917
subst 9900 9893 9626 9916 9918
+ 1 9895
= 9896 9920
refl 9894
law 9922
subst 9921 52 1 6334 9923
subst 9897 9898 9829 9919 9924
spec 6341 9821 6342
subst 9892 9894 9829 9925 9926
refl 9889
law 9928
subst 9891 9883 9829 9927 9929
+ 1 9886
= 9887 9931
= 9885 1
* 51 9821
+ 8409 9934
* 51 9825
+ 8409 9936
= 9937 1
+ 51 9934
+ 51 9936
= 9940 298
= 9936 1
* 51 9820
+ 55 9943
* 51 9824
+ 221 9945
= 9946 1
+ 1 9943
+ 5 9945
= 9949 8
= 9945 1
* 51 9616
+ 55 9952
* 51 423
+ 221 9954
= 9955 1
+ 1 9952
+ 5 9954
= 9958 8
spec 56 9616 1084
refl 9957
law 9961
subst 9959 9952 9616 9960 9962
+ 1 9954
= 9955 9964
refl 9953
law 9966
subst 9965 55 1 1337 9967
subst 9956 9957 9820 9963 9968
spec 7732 1 7733
spec 7731 9616 9970
subst 9951 9953 9820 9969 9971
refl 9948
law 9973
subst 9950 9943 9820 9972 9974
+ 1 9945
= 9946 9976
refl 9944
law 9978
subst 9977 55 1 1337 9979
subst 9947 9948 9821 9975 9980
spec 7731 9820 9970
subst 9942 9944 9821 9981 9982
refl 9939
law 9984
subst 9941 9934 9821 9983 9985
+ 1 9936
= 9937 9987
refl 9935
law 9989
subst 9988 8409 51 8424 9990
subst 9938 9939 9822 9986 9991
spec 8431 9821 8432
subst 9933 9935 9822 9992 9993
refl 9884
law 9995
subst 9932 9882 9822 9994 9996
subst 9888 9889 9830 9930 9997
spec 6443 1 6444
spec 6442 9822 9999
subst 9828 9884 9830 9998 10000
subst 9828 9830 9631 9881 10001
* 298 9633
* 6439 9636
= 10004 6440
= 9636 1
* 298 298
* 6439 6439
= 10008 1
+ 298 9820
spec 8283 9820 8874
* 1 298
+ 8429 10012
* 51 6439
* 5 6439
+ 10014 10015
= 10016 1
+ 298 10012
+ 6439 10015
= 10019 8282
= 10015 1
+ 52 9616
+ 6272 423
+ 1 423
= 10023 10024
refl 10022
law 10026
subst 10025 52 1 6334 10027
spec 6341 1 6342
subst 10021 10022 9820 10028 10029
refl 10018
law 10031
subst 10020 10012 9820 10030 10032
+ 1 10015
= 10016 10034
= 10014 1
+ 8409 221
= 10037 1
+ 51 55
+ 51 221
= 10040 298
refl 10039
law 10042
subst 10041 55 1 1337 10043
+ 1 221
= 10037 10045
refl 8430
law 10047
subst 10046 8409 51 8424 10048
subst 10038 10039 298 10044 10049
spec 8431 1 8432
subst 10036 8430 298 10050 10051
refl 10013
law 10053
subst 10035 8429 298 10052 10054
subst 10017 10018 10010 10033 10055
spec 6442 298 9999
subst 10009 10013 10010 10056 10057
subst 10009 10010 9822 10011 10058
* 298 193
* 6439 6
= 10061 6440
refl 10060
law 10063
subst 10062 193 298 1516 10064
* 1 6
= 9636 10066
refl 9633
law 10068
subst 10067 193 298 1516 10069
subst 10006 10060 10007 10065 10070
subst 10006 10007 9822 10059 10071
refl 10003
law 10073
subst 10005 9633 9822 10072 10074
* 1 9636
= 9637 10076
refl 9634
law 10078
subst 10077 193 298 1516 10079
subst 9819 10003 9823 10075 10080
subst 9819 9823 9631 10002 10081
refl 9635
law 10083
subst 9818 9634 9631 10082 10084
subst 9640 9800 9641 9817 10085
subst 9640 9641 9632 9799 10086
subst 9639 9635 9632 10087 10084
+ 51 298
+ 51 9820
* 10089 10090
+ 51 6439
+ 51 9824
* 10092 10093
= 10094 1
+ 1 9829
+ 51 10096
+ 10090 10097
+ 5 9831
+ 51 10099
+ 10093 10100
= 10101 1
+ 9820 10097
+ 51 10103
+ 9824 10100
+ 51 10105
= 10106 298
= 10105 1
+ 9616 10097
+ 1 10109
+ 423 10100
+ 5 10111
= 10112 8
= 10111 1
+ 9616 10096
+ 51 10115
+ 423 10099
+ 51 10117
= 10118 298
= 10117 1
spec 9853 9829 9854
subst 10120 9847 9629 9858 10121
refl 10116
law 10123
subst 10119 10115 9629 10122 10124
spec 9689 10096 9696
subst 10114 10116 9657 10125 10126
refl 10110
law 10128
subst 10113 10109 9657 10127 10129
spec 9860 10097 9861
subst 10108 10110 9658 10130 10131
subst 10108 9658 9631 9659 10132
refl 10104
law 10134
subst 10107 10103 9631 10133 10135
+ 10093 1
+ 51 9859
= 10137 10138
spec 8284 9820 8285
spec 10139 10097 10140
subst 10102 10104 9632 10136 10141
* 51 10090
* 298 10090
+ 10143 10144
* 51 10093
* 6439 10093
+ 10146 10147
= 10148 1
+ 10090 10144
+ 10093 10147
= 10151 10137
= 10147 1
+ 1 9625
+ 10090 10154
+ 5 9642
+ 10093 10156
= 10157 1
+ 9820 10154
+ 51 10159
+ 9824 10156
+ 51 10161
= 10162 298
= 10161 1
+ 9616 10154
+ 1 10165
+ 423 10156
+ 5 10167
= 10168 8
spec 9853 9625 9854
refl 10166
law 10171
subst 10169 10165 9829 10170 10172
spec 9860 10154 9861
subst 10164 10166 10096 10173 10174
refl 10160
law 10176
subst 10163 10159 10096 10175 10177
spec 10139 10154 10140
subst 10158 10160 10097 10178 10179
* 1 10090
+ 10143 10181
* 5 10093
+ 10146 10183
= 10184 1
+ 10090 10181
+ 10093 10183
= 10187 10137
= 10183 1
+ 52 9902
+ 6272 9904
= 10191 1
+ 1 9902
+ 5 9904
= 10194 8
refl 10193
law 10196
subst 10195 9902 9625 9911 10197
+ 1 9904
= 10191 10199
refl 10190
law 10201
subst 10200 52 1 6334 10202
subst 10192 10193 10154 10198 10203
spec 6341 9820 6342
subst 10189 10190 10154 10204 10205
refl 10186
law 10207
subst 10188 10181 10154 10206 10208
+ 1 10183
= 10184 10210
= 10146 1
+ 8409 9943
+ 8409 9945
= 10214 1
+ 51 9943
+ 51 9945
= 10217 298
refl 10216
law 10219
subst 10218 9943 9820 9972 10220
= 10214 9976
refl 10213
law 10223
subst 10222 8409 51 8424 10224
subst 10215 10216 10090 10221 10225
spec 8431 9820 8432
subst 10212 10213 10090 10226 10227
refl 10182
law 10229
subst 10211 10143 10090 10228 10230
subst 10185 10186 10155 10209 10231
spec 6442 10090 9999
subst 10153 10182 10155 10232 10233
subst 10153 10155 10097 10180 10234
refl 10150
law 10236
subst 10152 10144 10097 10235 10237
+ 1 10147
= 10148 10239
refl 10145
law 10241
subst 10240 10143 10090 10228 10242
subst 10149 10150 10098 10238 10243
* 10092 1
+ 55 6440
= 10245 10246
spec 6443 298 6444
spec 10247 10090 10248
subst 10095 10145 10098 10244 10249
subst 10095 10098 9632 10142 10250
* 193 1
s 10252
* 10089 10253
* 10092 9622
= 10255 10245
= 9622 1
+ 9820 51
+ 9824 51
= 10259 1
+ 51 9616
+ 1 10261
spec 7764 9616 7766
+ 9616 51
+ 1 10264
+ 423 51
+ 5 10266
= 10267 8
= 9687 10024
spec 15 9616 1084
spec 10269 51 10270
refl 10265
law 10272
subst 10268 10264 10261 10271 10273
spec 9860 51 9861
subst 10260 10265 10262 10274 10275
subst 10260 10262 10090 10263 10276
s 9820
= 1 10259
+ 9820 0
s 10280
+ 9824 0
s 10282
= 10283 193
add0 9820
law 10285
refl 10281
law 10287
subst 10284 10280 9820 10286 10288
addS 9820 0
law 10290
subst 10260 10281 10278 10289 10291
refl 10258
law 10293
subst 10279 10258 10278 10292 10294
= 9622 193
= 9621 1
* 298 1
* 6439 5
= 10299 1
+ 55 9616
+ 221 423
= 10302 10024
refl 10301
law 10304
subst 10303 55 1 1337 10305
spec 6442 1 9999
subst 10300 10301 9820 10306 10307
= 9621 64
refl 10252
law 10310
subst 10309 193 298 1516 10311
subst 10297 10298 9820 10308 10312
refl 10253
law 10314
subst 10296 10252 9820 10313 10315
subst 10257 10278 10258 10295 10316
subst 10257 10258 10090 10277 10317
refl 10254
law 10319
subst 10256 10253 10090 10318 10320
* 1 9622
= 9623 10322
s 193
= 3018 1
+ 298 51
+ 6439 51
= 10327 1
+ 51 1487
+ 51 1490
= 10330 298
refl 10329
law 10332
subst 10331 1487 298 1489 10333
spec 8283 51 8874
subst 10328 10329 10089 10334 10335
s 298
= 1 10327
+ 298 0
s 10339
+ 6439 0
s 10341
= 10342 193
add0 298
law 10344
refl 10340
law 10346
subst 10343 10339 298 10345 10347
addS 298 0
law 10349
subst 10328 10340 10337 10348 10350
refl 10326
law 10352
subst 10338 10326 10337 10351 10353
= 3018 193
refl 10324
law 10356
subst 10355 193 298 1516 10357
subst 10325 10337 10326 10354 10358
subst 10325 10326 10089 10336 10359
* 10324 10253
refl 10361
law 10362
subst 10323 10324 10089 10360 10363
subst 9624 10254 10091 10321 10364
subst 9624 10091 9632 10251 10365
subst 9624 9632 9635 10088 10366
subst 9619 193 5 9620 10367
mp 9612 9613 10368
intro 10369
mp 9609 1084 10370
intro 10371
gen 10372
mp 196 9602 10373
intro 10374
dne 10375
intro 10376
gen 10377
mp 431 9600 10378
intro 10379
spec 198 1 1084
imp 331 1605
spec 189 0 1084
spec 10382 1 10383
mp 331 10384 1084
mp 1604 10385 1616
intro 10386
mp 192 10381 10387
intro 10388
gen 10389
mp 422 10380 10390
intro 10391
imp 409 89
all 10393
= 4841 17
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 690 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
* 193 5
spec 399 10405 1084
spec 10404 17 10406
imp 698 89
all 10408
imp 10409 89
spec 10408 1 1084
imp 4848 698
* 460 1
+ 10413 5
= 10414 591
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 2463 10419
imp 10420 89
imp 10421 2472
all 10422
= 402 598
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 245 10428
imp 10429 89
= 598 247
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 245 10435
imp 10436 89
imp 10430 10437
all 10438
all 10439
spec 413 112 1084
spec 10440 17 10441
spec 10423 5 10442
spec 10412 1 10443
mp 409 10444 1084
mp 254 10411 10445
intro 10446
mp 10410 1084 10447
intro 10448
gen 10449
mp 10394 10407 10450
intro 10451
dne 10452
gen 10453
gen 10454
gen 10455
mp 420 10392 10456
intro 10457
mp 408 1084 4987
intro 10459
dne 10460
mp 245 1084 10461
mp 406 1084 1084
intro 10463
intro 10464
mp 408 1084 10465
intro 10466
dne 10467
spec 543 1 1084
= 1 5000
subst 10470 402 127 1084 5011
subst 2173 402 247 5012 10471
mp 248 10469 10472
intro 10473
mp 545 1084 10474
intro 10475
gen 10476
mp 405 10468 10477
intro 10478
dne 10479
mp 251 10462 10480
intro 10481
intro 10482
gen 10483
gen 10484
gen 10485
gen 10486
mp 414 10458 10487
intro 10488
= 388 168
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 386 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 398 10499
all 10500
+ 9603 5
= 10502 0
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 1011 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
ind 398
+ 58 0
= 10514 0
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 326 10519
imp 10520 89
spec 10510 0 1084
mp 326 1084 8814
* 193 0
+ 10524 0
= 10525 0
spec 10516 0 1084
* 6 0
+ 10528 0
= 10529 1
mul0 193
law 10531
add0 10524
law 10533
subst 10530 10524 0 10532 10534
mp 10526 10527 10535
intro 10536
mp 10518 10523 10537
intro 10538
mp 10521 10522 10539
intro 10540
mp 10512 10513 10541
+ 645 5
= 10543 382
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 7907 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
mp 392 1084 1084
intro 10554
intro 10555
mp 394 1084 10556
intro 10557
dne 10558
+ 5052 5
= 10560 292
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 7998 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
= 6 382
imp 10571 89
= 2711 292
imp 10573 89
all 10574
imp 10575 89
+ 645 168
= 10577 382
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
spec 10568 6 1084
imp 8848 89
= 2717 5
imp 10587 89
all 10588
imp 10589 89
imp 10586 10590
imp 1178 10591
spec 210 6 1084
spec 10592 382 10593
mp 4149 10594 1084
mp 10572 10595 1084
mp 10576 1084 10596
+ 387 6
= 10598 168
spec 10579 1 1084
+ 642 168
= 10601 1
s 388
s 5034
= 10604 193
refl 10603
law 10606
subst 10605 388 17 1084 10607
addS 387 5
law 10609
subst 10602 10603 168 10608 10610
mp 10599 10600 10611
intro 10612
mp 10581 10597 10613
intro 10614
mp 10584 10585 10615
intro 10616
mp 10570 1084 10617
intro 10618
+ 645 0
= 10620 382
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 5788 10625
imp 10626 89
spec 10568 0 1084
spec 326 112 1084
mp 5788 1084 10629
* 382 193
+ 10631 0
= 10632 168
spec 10622 193 1084
+ 5481 0
= 10635 1
+ 387 382
= 5322 1
+ 64 1
+ 64 168
= 10639 10640
= 1 292
= 1 168
refl 6
law 10644
subst 10643 6 382 1084 10645
refl 382
law 10647
subst 10642 382 6 10646 10648
+ 58 6
refl 10650
law 10651
subst 10641 6 382 10649 10652
subst 10638 10598 168 10611 10653
mulS 382 1
law 10655
add0 10631
law 10657
subst 10636 10631 10637 10656 10658
subst 10636 10637 168 10654 10659
mp 10633 10634 10660
intro 10661
mp 10624 10630 10662
intro 10663
mp 10627 10628 10664
intro 10665
mp 10570 1084 10666
intro 10667
mp 10572 10619 10668
intro 10669
dne 10670
mp 10570 1084 10671
intro 10672
gen 10673
mp 391 10559 10674
intro 10675
dne 10676
intro 10677
mp 394 1084 5211
intro 10679
dne 10680
mp 386 10678 10681
mp 10553 1084 10682
intro 10683
gen 10684
mp 397 1084 10685
intro 10686
dne 10687
intro 10688
gen 10689
mp 10501 10542 10690
gen 10691
mp 400 10489 10692
intro 10693
= 8 382
imp 10695 89
all 10696
imp 10697 89
imp 10698 367
imp 331 10699
all 10700
imp 10701 371
imp 10702 89
imp 10703 89
imp 331 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 379 10709
all 10710
= 8 0
imp 10712 89
all 10713
imp 10714 89
imp 10715 367
imp 331 10716
all 10717
imp 10718 200
imp 10719 89
imp 10720 89
imp 331 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
ind 379
= 59 168
imp 10728 89
all 10729
imp 10730 89
imp 10715 10731
imp 331 10732
all 10733
imp 102 89
imp 10734 10735
imp 10736 89
imp 10737 89
imp 326 10738
imp 10739 89
spec 10724 193 1084
= 298 0
imp 10742 89
all 10743
imp 10744 89
spec 181 0 1084
imp 108 331
imp 302 10747
all 10748
spec 125 51 1084
spec 10749 1 10750
spec 10748 0 10751
mp 331 10752 1084
mp 10715 10753 1084
mp 10745 10746 10754
intro 10755
dne 10756
intro 10757
intro 10758
gen 10759
mp 10734 1084 10760
mp 102 10761 4823
intro 10762
mp 10737 10523 10763
intro 10764
mp 10740 10741 10765
intro 10766
mp 10726 10727 10767
= 8 292
imp 10769 89
all 10770
imp 10771 89
imp 10772 367
imp 331 10773
all 10774
imp 709 89
imp 10775 10776
imp 10777 89
imp 10778 89
imp 331 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
* 5 168
= 298 10785
imp 10786 89
all 10787
imp 10788 89
* 17 382
= 59 10790
imp 10791 89
all 10792
imp 10793 89
imp 10698 10794
imp 331 10795
all 10796
= 113 10785
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10797 10802
imp 10803 89
imp 10804 89
imp 10789 10805
imp 10806 89
spec 10782 10066 1084
= 298 168
imp 10809 89
all 10810
imp 10811 89
spec 338 1 1084
spec 337 6 10813
mp 331 10814 1084
spec 326 5 1084
mp 10812 10815 10816
mp 10789 1084 10817
imp 10643 89
= 70 112
imp 10820 89
all 10821
imp 10822 89
= 70 148
imp 10824 89
all 10825
imp 10826 89
imp 10823 10827
spec 351 1 1084
spec 350 5 10829
spec 10828 168 10830
imp 447 495
imp 331 10832
spec 10833 1 1084
mp 331 10834 1084
spec 216 17 8117
spec 209 168 8115
mp 10698 10837 1084
mp 10819 10838 1084
mp 386 10836 10839
mp 363 10835 10840
mp 367 10831 10841
mp 10794 1084 10842
intro 10843
= 64 10785
spec 10792 5 1084
= 1914 10790
subst 1613 1 168 1084 1615
* 1 382
= 387 10849
spec 66 168 1084
spec 10850 5 10851
subst 10847 168 1 10848 10852
mp 10845 10846 10853
intro 10854
mp 10794 1084 10855
intro 10856
mp 10819 10844 10857
intro 10858
dne 10859
intro 10860
intro 10861
gen 10862
mp 10797 1084 10863
= 8 10785
imp 10865 89
all 10866
imp 10867 89
spec 3923 1 3924
spec 5729 10066 10869
mp 121 10870 1084
spec 358 1 1084
spec 357 6 10872
mp 10812 10873 10816
mp 10868 10871 10874
mp 10801 10864 10875
intro 10876
mp 10804 10818 10877
intro 10878
mp 10807 10808 10879
intro 10880
intro 10881
mp 121 1084 1084
intro 10883
intro 10884
mp 372 1084 10885
intro 10886
dne 10887
mp 121 10882 10888
intro 10889
mp 370 1084 1084
intro 10891
intro 10892
mp 372 1084 10893
intro 10894
dne 10895
mp 370 10890 10896
intro 10897
mp 373 1084 1084
intro 10899
intro 10900
mp 375 1084 10901
intro 10902
dne 10903
mp 373 10898 10904
intro 10905
mp 375 1084 4106
intro 10907
dne 10908
mp 331 10906 10909
intro 10910
mp 376 10911 1084
mp 10784 1084 10912
intro 10913
gen 10914
mp 378 1084 10915
intro 10916
dne 10917
intro 10918
gen 10919
mp 10711 10768 10920
gen 10921
mp 381 10694 10922
intro 10923
+ 6275 1
= 10925 69
imp 10926 89
all 10927
imp 10928 89
= 25 6275
imp 10930 89
all 10931
imp 10932 89
= 113 7117
imp 10934 89
all 10935
imp 10936 89
+ 7117 1
= 10938 5
imp 10939 89
all 10940
imp 10941 89
imp 10942 121
imp 10937 10943
spec 5730 6272 5731
spec 10944 59 10945
= 5 6272
imp 1611 121
spec 110 5 1084
spec 10948 6272 10949
= 1 6275
refl 6272
law 10952
subst 10951 6272 5 6298 10953
mp 10947 10950 10954
mp 10933 10946 10955
= 10938 148
imp 10957 89
all 10958
imp 10959 89
imp 331 10960
imp 7929 10961
= 147 1520
imp 10963 89
all 10964
imp 10965 89
imp 108 10966
imp 5780 10967
all 10968
= 906 112
imp 10970 89
all 10971
imp 10972 89
= 1535 148
imp 10974 89
all 10975
imp 10976 89
imp 108 10977
imp 10973 10978
all 10979
all 10980
spec 157 5 1084
spec 10981 5 10982
spec 10969 51 10983
spec 10962 1 10984
mp 4141 10985 4143
mp 331 10986 1084
mp 10929 10956 10987
intro 10988
gen 10989
gen 10990
mp 359 10924 10991
intro 10992
= 1142 432
imp 10994 89
all 10995
imp 10996 89
* 112 64
= 10998 69
spec 10995 64 1084
* 127 2110
= 11001 1
* 340 5
* 1520 17
= 11004 1914
refl 11003
law 11006
subst 11005 340 17 1084 11007
= 1 11004
spec 7636 1 7637
spec 7162 5 11010
subst 11009 11003 10998 11011 11007
subst 11002 11003 69 11008 11012
mp 10999 11000 11013
intro 11014
mp 10997 1084 11015
intro 11016
gen 11017
mp 343 1084 11018
intro 11019
dne 11020
intro 11021
gen 11022
gen 11023
gen 11024
mp 352 10993 11025
intro 11026
+ 8409 1
= 11028 69
imp 11029 89
all 11030
imp 11031 89
= 298 8409
imp 11033 89
all 11034
imp 11035 89
= 11028 5
imp 11037 89
all 11038
imp 11039 89
imp 11040 331
imp 11036 11041
spec 10749 8409 10750
spec 11042 59 11043
= 51 8409
= 51 1
imp 11046 331
spec 110 51 1084
spec 11047 8409 11048
= 1 8409
refl 8409
law 11051
subst 11050 8409 51 8424 11052
mp 11045 11049 11053
mp 11036 11044 11054
= 11028 148
imp 11056 89
all 11057
imp 11058 89
imp 331 11059
imp 572 11060
= 5799 1520
imp 11062 89
all 11063
imp 11064 89
imp 108 11065
imp 443 11066
all 11067
spec 5814 5 5815
spec 11068 51 11069
spec 11061 1 11070
mp 302 11071 1084
mp 331 11072 1084
mp 11032 11055 11073
intro 11074
intro 11075
gen 11076
gen 11077
mp 339 11027 11078
intro 11079
imp 97 326
spec 175 0 1084
spec 11081 1 11082
mp 97 11083 1186
gen 11084
mp 327 11080 11085
intro 11086
imp 1613 89
spec 209 5 8115
imp 371 363
spec 206 5 1084
spec 11090 1 11091
mp 200 11092 1084
mp 204 11089 11093
spec 10948 1 10949
subst 1613 1 5 1084 1615
mp 104 11095 11096
mp 108 1084 11097
intro 11098
mp 11088 11094 11099
intro 11100
gen 11101
gen 11102
mp 322 11087 11103
intro 11104
+ 8931 1
= 11106 148
imp 11107 89
all 11108
imp 11109 89
= 304 8931
imp 11111 89
all 11112
imp 11113 89
* 255 112
s 11115
+ 11116 1
= 11117 3770
imp 11118 89
all 11119
imp 11120 89
+ 3770 1
= 11122 5
imp 11123 89
all 11124
imp 11125 89
= 11117 5
imp 11127 89
all 11128
imp 11129 89
imp 11126 11130
imp 11121 11131
* 591 127
s 11133
+ 11134 1
= 11135 17
imp 11136 89
all 11137
imp 11138 89
= 11135 5
imp 11140 89
all 11141
imp 11142 89
imp 108 11143
imp 11139 11144
all 11145
spec 125 8229 1084
spec 11146 8940 11147
spec 11132 70 11148
+ 146 51
+ 11150 1
= 11151 8931
imp 11152 89
all 11153
imp 11154 89
= 304 11150
imp 11156 89
all 11157
imp 11158 89
+ 11115 51
= 11117 11160
imp 11161 89
all 11162
imp 11163 89
+ 11160 1
= 11165 5
imp 11166 89
all 11167
imp 11168 89
imp 11169 11130
imp 11164 11170
+ 148 51
spec 11146 11172 11147
spec 11171 8940 11173
= 8229 11172
= 303 1
imp 11176 11130
spec 110 8229 1084
spec 11177 11172 11178
= 1 11150
= 11150 1
spec 9122 51 9123
= 11150 1487
refl 11172
law 11184
subst 11183 148 6906 7661 11185
subst 11181 8456 8249 11182 11186
subst 11180 11172 8249 11187 11185
s 6906
+ 2498 51
= 1 11190
= 11190 1
+ 2498 0
s 11193
= 11194 193
add0 6906
law 11196
refl 8462
law 11198
subst 11195 8461 6906 11197 11199
addS 6906 0
law 11201
subst 11192 8462 11189 11200 11202
refl 8456
law 11204
subst 11191 8456 11189 11203 11205
= 303 193
refl 8229
law 11208
subst 11207 148 6906 7661 11209
subst 11176 11189 8456 11206 11210
subst 11176 8456 8249 11182 11211
subst 11176 8249 11172 11188 11212
mp 11175 11179 11213
mp 11159 11174 11214
+ 146 17
+ 11216 1
= 11217 8931
imp 11218 89
all 11219
imp 11220 89
= 11151 11216
imp 11222 89
all 11223
imp 11224 89
+ 11115 112
= 11165 11226
imp 11227 89
all 11228
imp 11229 89
+ 11226 1
= 11231 5
imp 11232 89
all 11233
imp 11234 89
imp 11235 11169
imp 11230 11236
+ 11133 51
+ 11238 1
= 11239 17
imp 11240 89
all 11241
imp 11242 89
= 11239 5
imp 11244 89
all 11245
imp 11246 89
imp 108 11247
imp 11243 11248
all 11249
+ 148 5
spec 125 11172 1084
spec 11250 11251 11252
spec 11237 8940 11253
= 147 146
imp 11255 89
all 11256
imp 11257 89
+ 11115 1
= 11259 11115
imp 11260 89
all 11261
imp 11262 89
+ 11115 5
= 11165 11264
imp 11265 89
all 11266
imp 11267 89
imp 331 11268
imp 11263 11269
+ 11133 1
= 11271 11133
imp 11272 89
all 11273
imp 11274 89
+ 11133 17
+ 11276 1
+ 11133 5
= 11277 11278
imp 11279 89
all 11280
imp 11281 89
imp 108 11282
imp 11275 11283
all 11284
* 598 255
+ 11286 1
= 11287 112
imp 11288 89
all 11289
imp 11290 89
+ 11286 17
+ 11292 1
= 11293 135
imp 11294 89
all 11295
imp 11296 89
imp 108 11297
imp 11291 11298
all 11299
all 11300
spec 144 148 1084
spec 11301 148 11302
spec 11285 51 11303
spec 11270 5 11304
spec 92 148 1084
mp 11258 11305 11306
mp 302 11307 1084
mp 11225 11254 11308
= 11251 8940
= 11216 1
imp 11311 11235
spec 110 11251 1084
spec 11312 8940 11313
= 1 8931
subst 11315 8940 9271 9421 9419
+ 6906 5
spec 9122 5 9123
= 11216 42
refl 11251
law 11320
subst 11319 148 6906 7661 11321
subst 11311 11317 9271 11318 11322
subst 11311 9271 8940 11316 11323
mp 11310 11314 11324
mp 11221 11309 11325
mp 11155 11215 11326
mp 11114 11149 11327
= 3744 127
imp 11329 89
all 11330
imp 11331 89
= 11122 1520
imp 11333 89
all 11334
imp 11335 89
imp 121 11336
imp 11332 11337
= 3939 255
imp 11339 89
all 11340
imp 11341 89
= 5436 1559
imp 11343 89
all 11344
imp 11345 89
imp 108 11346
imp 11342 11347
all 11348
= 3069 112
imp 11350 89
all 11351
imp 11352 89
= 5516 148
imp 11354 89
all 11355
imp 11356 89
imp 108 11357
imp 11353 11358
all 11359
all 11360
spec 157 382 1084
spec 11361 17 11362
spec 11349 5 11363
spec 11338 1 11364
mp 297 11365 1084
mp 108 11366 1084
mp 11110 11328 11367
intro 11368
intro 11369
intro 11370
gen 11371
gen 11372
gen 11373
gen 11374
mp 315 11105 11375
intro 11376
= 51 228
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 226 11382
imp 11383 89
= 51 247
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 245 11389
imp 11390 89
s 7424
+ 11392 1
= 11393 261
imp 11394 89
all 11395
imp 11396 89
+ 266 7424
= 51 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 11391 11405
imp 239 11406
all 11407
all 11408
imp 11384 89
imp 11409 11410
imp 11411 89
imp 11412 89
imp 11384 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
spec 288 51 1084
s 8409
= 220 11420
imp 11421 89
all 11422
imp 11423 89
* 1 11420
+ 11425 51
= 51 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11424 11431
imp 11432 89
* 168 51
s 11434
= 7 11435
imp 11436 89
all 11437
imp 11438 89
* 1 11435
+ 11440 5
= 51 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11439 11446
imp 11447 89
+ 11189 1
* 259 51
s 11450
= 11449 11451
imp 11452 89
all 11453
imp 11454 89
* 1 11451
+ 11456 6906
= 51 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 11455 11462
imp 11463 89
imp 11448 11464
imp 239 11465
all 11466
all 11467
imp 11433 89
imp 11468 11469
imp 11470 89
imp 11471 89
imp 11433 11472
imp 11473 89
spec 11416 51 1084
+ 219 0
= 11476 11420
spec 11422 0 1084
= 11476 1
+ 51 51
= 1 11420
= 11420 1
= 1 11480
= 11480 1
+ 51 0
s 11485
= 11486 193
add0 51
law 11488
refl 11486
law 11490
subst 11487 11485 51 11489 11491
addS 51 0
law 11493
subst 11484 11486 219 11492 11494
refl 11480
law 11496
subst 11483 11480 219 11495 11497
= 11420 193
refl 11420
law 11500
subst 11499 8409 51 8424 11501
subst 11482 219 11480 11498 11502
subst 11481 11420 11480 11503 11501
+ 11480 0
add0 11480
law 11506
= 11476 1493
refl 11476
law 11509
subst 11508 219 11480 11498 11510
subst 11479 11505 11480 11507 11511
subst 11479 11480 11420 11504 11512
mp 11477 11478 11513
intro 11514
mp 11424 1084 11515
* 0 11420
+ 11517 51
= 51 11518
spec 11428 0 1084
= 1 11518
= 11518 1
+ 0 51
spec 3 51 1084
= 11518 1487
= 11517 1
* 0 11480
spec 49 11480 1084
= 11517 48
refl 11517
law 11530
subst 11529 11420 11480 11503 11531
subst 11526 11527 0 11528 11532
refl 11518
law 11534
subst 11525 11517 0 11533 11535
subst 11522 11523 51 11524 11536
subst 11521 11518 51 11537 11535
mp 11519 11520 11538
intro 11539
mp 11430 11516 11540
intro 11541
mp 11433 1084 11542
mp 11468 1084 4217
mp 11433 11544 11542
intro 11545
mp 11471 11543 11546
intro 11547
mp 11474 11475 11548
intro 11549
mp 11418 11419 11550
intro 11551
gen 11552
mp 291 11377 11553
intro 11554
+ 8850 1
= 11556 1490
imp 11557 89
all 11558
imp 11559 89
= 6996 18
imp 11561 89
all 11562
imp 11563 89
imp 11564 5727
all 11565
spec 166 5 1084
spec 11566 1 11567
spec 164 51 11568
= 169 1490
imp 11570 89
all 11571
imp 11572 89
= 11556 168
imp 11574 89
all 11575
imp 11576 89
+ 7279 1
= 11578 382
imp 11579 89
all 11580
imp 11581 89
= 11578 5
imp 11583 89
all 11584
imp 11585 89
imp 1178 11586
imp 11582 11587
+ 6451 1
= 11589 17
imp 11590 89
all 11591
imp 11592 89
= 11589 5
imp 11594 89
all 11595
imp 11596 89
imp 108 11597
imp 11593 11598
all 11599
spec 125 1490 1084
spec 11600 6 11601
spec 11588 1487 11602
= 1490 6
imp 8852 11586
spec 110 1490 1084
spec 11605 6 11606
subst 10643 6 6439 8867 10645
subst 8852 6439 6 11608 8849
mp 11604 11607 11609
mp 11577 11603 11610
= 7 1490
imp 11612 89
all 11613
imp 11614 89
= 739 168
imp 11616 89
all 11617
imp 11618 89
imp 186 1178
imp 11619 11620
spec 4204 193 4205
spec 11621 1487 11622
mp 173 11623 1084
= 193 1487
spec 1482 1487 1483
subst 1491 1487 298 1489 1507
subst 1481 298 1487 11627 1516
mp 11625 11626 11628
mp 11615 11624 11629
mp 11573 11611 11630
mp 11560 11569 11631
intro 11632
gen 11633
gen 11634
mp 218 11555 11635
intro 11636
spec 4204 1 4205
spec 1180 5 11638
spec 3005 1 3006
mp 108 11640 1084
mp 187 11641 1084
mp 186 11639 11642
mp 204 11643 1084
mp 4186 4187 11644
intro 11645
dne 11646
intro 11647
intro 11648
gen 11649
gen 11650
mp 215 11637 11651
intro 11652
mp 192 10381 1084
spec 295 1 1084
+ 292 5
= 11656 1
= 1 133
refl 135
law 11659
subst 11658 135 17 1084 11660
subst 6091 17 135 11661 6098
= 11656 128
+ 51 3930
+ 112 193
+ 127 6
= 1 11666
= 11666 1
+ 112 298
+ 127 6439
= 11670 1
+ 51 113
+ 51 3731
= 11673 298
spec 6676 1 6677
refl 11672
law 11676
subst 11674 113 3930 11675 11677
+ 127 298
+ 51 128
= 11679 11680
spec 6688 51 6689
spec 11681 1 11682
subst 11671 11672 11664 11678 11683
= 11666 128
refl 11665
law 11686
subst 11685 193 298 1516 11687
subst 11668 11669 11664 11684 11688
subst 11667 11665 11664 11689 11687
+ 7072 1
+ 6421 5
= 11692 1
+ 6421 1
= 11694 11680
spec 8284 112 8285
spec 11695 1 11696
subst 11693 11672 11664 11678 11697
= 11656 13
refl 739
law 11700
subst 11699 382 7072 7297 11701
subst 11657 11691 11664 11698 11702
subst 11657 11664 11665 11690 11703
subst 11663 193 5 9620 11704
subst 11657 135 17 11662 11705
mp 1171 11655 11706
intro 11707
mp 297 1084 11708
intro 11709
gen 11710
mp 196 11654 11711
intro 11712
dne 11713
mp 1174 1084 11714
intro 11715
= 112 1
= 112 113
= 1 7283
refl 8853
law 11720
subst 11719 8853 17 9247 11721
subst 11718 0 1 1616 11722
subst 11717 25 5 1084 11723
mp 37 1084 11724
intro 11725
dne 11726
mp 1174 1084 11727
intro 11728
mp 192 11716 11729
intro 11730
dne 11731
mp 1174 1084 11732
intro 11733
gen 11734
mp 107 1084 11735
intro 11736
dne 11737
intro 11738
intro 11739
gen 11740
gen 11741
mp 211 11653 11742
intro 11743
imp 186 89
= 8 168
imp 11746 89
all 11747
imp 11748 89
imp 11745 11749
all 11750
imp 206 11751
all 11752
imp 97 89
imp 11754 10715
all 11755
ind 206
mp 97 1084 1186
intro 11758
dne 11759
intro 11760
gen 11761
mp 11756 11757 11762
= 25 382
imp 11764 89
all 11765
imp 11766 89
spec 175 1 1084
spec 174 17 11768
imp 10776 447
spec 11770 1 1084
= 293 6
imp 11772 89
all 11773
imp 11774 89
imp 709 11775
spec 175 17 1084
spec 11776 1 11777
mp 121 11778 1084
subst 4201 193 5 9620 11779
mp 1174 1084 11780
intro 11781
mp 371 11771 11782
mp 363 11769 11783
subst 10772 193 5 9620 11784
mp 11767 1084 11785
intro 11786
gen 11787
mp 196 11654 11788
intro 11789
dne 11790
mp 11749 1084 11791
intro 11792
spec 97 6 1084
subst 10698 0 1 1616 11794
mp 11749 1084 11795
intro 11796
mp 192 11793 11797
intro 11798
dne 11799
intro 11800
gen 11801
intro 11802
gen 11803
mp 11753 11763 11804
mp 207 11744 11805
intro 11806
= 193 0
imp 11808 89
= 6 193
imp 11810 89
all 11811
imp 11812 89
imp 11809 11813
imp 198 11814
all 11815
imp 1204 89
= 0 193
imp 11818 89
all 11819
imp 11820 89
imp 11817 11821
ind 198
mp 1204 1084 1313
intro 11824
dne 11825
intro 11826
mp 11822 11823 11827
= 193 193
spec 11811 1 1084
refl 193
law 11831
mp 11829 11830 11832
intro 11833
intro 11834
intro 11835
gen 11836
mp 11816 11828 11837
mp 199 11807 11838
intro 11839
mp 186 11639 1084
spec 110 1 1084
spec 109 5 11842
subst 3034 5 1 1084 3036
mp 1613 11843 11844
mp 204 11841 11845
mp 4186 4187 11846
intro 11847
intro 11848
gen 11849
gen 11850
mp 190 11840 11851
intro 11852
nz 1
law 11854
+ 5 193
= 11856 1495
+ 1 6
= 11858 1493
= 6 0
imp 11859 11860
+ 1 168
= 11862 13
= 168 5
imp 11863 11864
all 11865
spec 46 193 1084
spec 11866 0 11867
spec 11861 5 11868
+ 17 6
= 11870 1
= 1 8853
refl 1495
law 11873
subst 11872 1495 5 8857 11874
subst 8832 5 1495 11875 1084
+ 17 6439
= 11877 1
+ 17 298
= 11879 8842
spec 6529 51 6530
spec 11880 1 11881
subst 11878 7763 8829 8840 11882
= 11870 25
refl 11856
law 11885
subst 11884 193 298 1516 11886
subst 11871 7762 8829 11883 11887
subst 11871 8829 7 8872 11888
subst 11871 7 1495 11876 11889
mp 11857 11869 11890
mp 11808 11855 11891
mp 89 1084 11892
intro 11893
gen 11894
mp 179 1084 11895
intro 11896
dne 11897
intro 11898
gen 11899
mp 182 11853 11900
intro 11901
spec 11617 1 1084
+ 382 5
= 11904 193
= 1 135
refl 25
law 11907
subst 11906 25 5 1084 11908
subst 3034 5 25 11909 3036
= 11904 1
+ 51 42
s 25
s 135
= 1 11914
= 11914 1
+ 42 51
+ 5 112
+ 11918 51
= 11919 1
+ 1 8833
spec 7764 17 7766
+ 1 8850
+ 5 7279
= 11924 8
refl 11923
law 11926
subst 11925 8850 8833 9242 11927
+ 11918 1
= 11929 6527
spec 22 17 6221
spec 11930 51 11931
subst 11920 11923 11921 11928 11932
subst 11920 11921 11912 11922 11933
s 42
= 1 11919
+ 42 0
s 11937
+ 11918 0
s 11939
= 11940 193
add0 42
law 11942
refl 11938
law 11944
subst 11941 11937 42 11943 11945
addS 42 0
law 11947
subst 11920 11938 11935 11946 11948
refl 11917
law 11950
subst 11936 11917 11935 11949 11951
= 11914 193
spec 3931 1 3932
refl 11913
law 11955
subst 11953 25 42 11954 11956
subst 11916 11935 11917 11952 11957
subst 11916 11917 11912 11934 11958
subst 11915 11913 11912 11959 11956
+ 7072 5
= 11961 1
+ 51 135
= 11963 298
refl 8842
law 11965
subst 11964 25 42 11954 11966
= 11691 11672
spec 8284 17 8285
spec 11968 1 11969
subst 11962 8842 11912 11967 11970
= 11904 13
refl 169
law 11973
subst 11972 168 8833 9257 11974
subst 11911 8841 11912 11971 11975
subst 11911 11912 11913 11960 11976
subst 11905 25 5 11910 11977
mp 170 11903 11978
intro 11979
mp 11619 1084 11980
intro 11981
gen 11982
mp 107 1084 11983
intro 11984
dne 11985
intro 11986
gen 11987
gen 11988
mp 176 11902 11989
intro 11990
spec 130 1 1084
+ 113 5
= 11993 18
= 6996 113
= 3731 112
imp 11995 11996
= 3588 8
= 3587 5
imp 11998 11999
all 12000
spec 40 113 1084
spec 12001 17 12002
spec 11997 5 12003
+ 3731 17
= 12005 1
+ 1 11918
+ 133 5
= 1 12008
= 12008 1
+ 17 127
+ 12011 5
= 12012 1
+ 5 3930
spec 32 112 6545
+ 17 3731
= 12016 25
refl 6527
law 12018
subst 12017 113 3930 11675 12019
+ 12011 1
+ 17 128
= 12021 12022
spec 6178 112 6179
spec 12023 1 12024
subst 12013 6527 12014 12020 12025
subst 12013 12014 12007 12015 12026
= 12008 13
spec 6676 5 6677
refl 159
law 12030
subst 12028 135 11918 12029 12031
subst 12010 11929 12007 12027 12032
subst 12009 159 12007 12033 12031
+ 3930 5
+ 5 127
+ 12036 17
= 12037 1
+ 1 135
+ 5 133
= 12040 8
refl 12039
law 12042
subst 12041 135 11918 12029 12043
+ 12036 1
= 12045 6697
spec 22 112 6221
spec 12046 5 12047
subst 12038 12039 12007 12044 12048
= 12005 42
refl 11993
law 12051
subst 12050 113 3930 11675 12052
subst 12006 12035 12007 12049 12053
subst 12006 12007 159 12034 12054
subst 12006 159 18 1084 12055
mp 11994 12004 12056
mp 114 11992 12057
intro 12058
mp 132 1084 12059
intro 12060
gen 12061
mp 162 1084 12062
intro 12063
dne 12064
intro 12065
gen 12066
gen 12067
gen 12068
mp 167 11991 12069
intro 12070
= 11259 146
imp 12072 89
all 12073
imp 12074 89
= 11271 11115
imp 12076 89
all 12077
imp 12078 89
+ 6906 1142
+ 11115 12080
= 12081 146
spec 12077 12080 1084
+ 2498 64
+ 11133 12084
= 12085 7420
= 1 6060
refl 554
law 12088
subst 12087 554 127 1084 12089
subst 5002 127 554 12090 5004
* 6060 5
+ 2498 12092
+ 11133 12093
* 6060 1
= 12094 12095
= 1 3731
refl 113
law 12098
subst 12097 113 17 1084 12099
subst 6091 17 113 12100 6098
= 12094 1
+ 6906 871
+ 6104 12103
+ 64 12104
* 554 113
* 6060 3731
= 1 12107
= 12107 1
+ 5 255
* 12110 3930
+ 17 591
* 12112 12036
= 12113 1
+ 64 6906
+ 6104 871
+ 12115 12116
+ 2110 2498
+ 2119 2403
+ 12118 12119
= 12120 1
+ 6906 12116
+ 64 12122
+ 2498 12119
+ 2110 12124
= 12125 6947
+ 2498 6148
+ 2119 8269
= 12127 12128
spec 9301 6104 9302
spec 12129 871 12130
refl 12123
law 12132
subst 12126 12122 12104 12131 12133
+ 12118 1
+ 2110 8269
= 12135 12136
spec 7063 6906 7064
spec 12137 12116 12138
subst 12121 12123 12105 12134 12139
* 5 3930
* 255 3930
+ 12141 12142
* 17 12036
* 591 12036
+ 12144 12145
= 12146 1
+ 12115 12142
+ 12118 12145
= 12149 12135
= 12145 1
+ 978 11115
+ 1567 11133
= 12153 1
+ 6104 11115
+ 2119 11133
= 12156 6148
spec 6761 112 6762
refl 12155
law 12159
subst 12157 11115 871 12158 12160
+ 1 11133
= 12153 12162
refl 12152
law 12164
subst 12163 978 6104 6763 12165
subst 12154 12155 12116 12161 12166
* 591 8
+ 1567 1059
= 12168 12169
* 598 8
+ 2140 1430
= 12171 12172
all 12173
spec 74 255 1084
spec 12174 1 12175
spec 12170 112 12176
subst 12151 12152 12116 12167 12177
refl 12148
law 12179
subst 12150 12142 12116 12178 12180
+ 1 12145
= 12146 12182
= 12144 1
+ 59 6906
+ 69 2498
= 12186 9121
refl 12185
law 12188
subst 12187 59 64 8329 12189
spec 6289 1 6290
spec 72 112 12191
subst 12184 12185 12115 12190 12192
refl 12143
law 12194
subst 12183 12141 12115 12193 12195
subst 12147 12148 12117 12181 12196
* 12112 1
+ 70 1059
= 12198 12199
* 135 1
+ 340 59
= 12201 12202
all 12203
spec 80 5 1084
spec 12204 255 12205
spec 12200 3930 12206
subst 12114 12143 12117 12197 12207
subst 12114 12117 12105 12140 12208
* 12110 113
* 12112 3731
= 12211 12198
refl 12210
law 12213
subst 12212 113 3930 11675 12214
* 1 3731
= 12107 12216
spec 6383 5 6384
refl 12106
law 12219
subst 12217 554 12110 12218 12220
subst 12109 12210 12111 12215 12221
subst 12109 12111 12105 12209 12222
subst 12108 12106 12105 12223 12220
+ 6104 6906
+ 64 12225
+ 871 12226
+ 2119 2498
+ 2110 12228
+ 2403 12229
= 12230 1
+ 871 12225
+ 64 12232
+ 2403 12228
+ 2110 12234
= 12235 6947
= 12234 1
+ 871 6906
+ 6104 12238
+ 2403 2498
+ 2119 12240
= 12241 6148
+ 2403 1
+ 1 2403
= 12243 12244
spec 15 871 1084
spec 12245 6906 12246
refl 12239
law 12248
subst 12242 12238 12103 12247 12249
+ 2403 6148
+ 2119 12243
= 12251 12252
+ 2433 8
+ 2433 1
+ 5 12255
= 12254 12256
all 12257
spec 34 871 1084
spec 12258 6104 12259
spec 12253 6906 12260
subst 12237 12239 12104 12250 12261
refl 12233
law 12263
subst 12236 12232 12104 12262 12264
+ 2403 6947
+ 2110 12243
= 12266 12267
spec 12258 64 12259
spec 12268 12225 12269
subst 12231 12233 12105 12265 12270
* 554 1
+ 6906 12272
+ 871 12273
+ 2403 12093
= 12275 12243
= 12093 1
+ 64 6104
+ 6906 12278
+ 2110 2119
+ 2498 12280
= 12281 1
+ 6906 6104
+ 64 12283
+ 2498 2119
+ 2110 12285
= 12286 6947
spec 9122 6104 9123
refl 12284
law 12289
subst 12287 12283 12225 12288 12290
+ 2498 6947
= 12292 12136
spec 9301 64 9302
spec 12293 6104 12294
subst 12282 12284 12226 12291 12295
= 12093 8269
= 12092 1
* 12110 1
* 12112 5
= 12300 1
+ 59 978
+ 69 1567
= 12303 1
+ 64 978
+ 2110 1567
= 12306 6947
refl 12305
law 12308
subst 12307 978 6104 6763 12309
= 12303 6767
refl 12302
law 12312
subst 12311 59 64 8329 12313
subst 12304 12305 12278 12310 12314
spec 12200 1 12206
subst 12301 12302 12278 12315 12316
= 12092 64
refl 12272
law 12319
subst 12318 554 12110 12218 12320
subst 12298 12299 12278 12317 12321
refl 12273
law 12323
subst 12297 12272 12278 12322 12324
subst 12277 12279 12226 12296 12325
refl 12274
law 12327
subst 12276 12273 12226 12326 12328
+ 1 12093
= 12094 12330
+ 11115 12273
refl 12332
law 12333
subst 12331 11115 871 12158 12334
subst 12102 12274 12227 12329 12335
subst 12102 12227 12105 12271 12336
subst 12102 12105 12106 12224 12337
subst 12096 113 17 12101 12338
subst 12086 554 127 12091 12339
mp 12082 12083 12340
intro 12341
mp 12079 1084 12342
intro 12343
gen 12344
mp 116 1084 12345
intro 12346
dne 12347
mp 12075 1084 12348
intro 12349
gen 12350
mp 131 1084 12351
intro 12352
dne 12353
intro 12354
intro 12355
gen 12356
gen 12357
gen 12358
gen 12359
mp 158 12071 12360
intro 12361
+ 255 112
+ 12363 1
= 12364 133
imp 12365 89
all 12366
imp 12367 89
+ 591 127
+ 12369 1
= 12370 12363
imp 12371 89
all 12372
imp 12373 89
+ 12363 8
= 12375 133
spec 12372 8 1084
+ 12369 18
= 12378 3930
+ 6060 1
= 12378 12380
= 12378 1
+ 112 255
+ 5 12383
+ 1 12384
+ 554 113
+ 6060 3731
= 1 12387
= 12387 1
+ 12110 3930
+ 12112 12036
= 12391 1
+ 1 12383
+ 5 12393
spec 32 12383 6545
+ 255 3930
+ 5 12396
+ 591 12036
+ 17 12398
= 12399 25
= 12398 1
+ 1 12363
+ 5 12369
= 12403 8
spec 6383 112 6384
refl 12402
law 12406
subst 12404 12363 12383 12405 12407
+ 591 8
+ 5 1013
= 12409 12410
+ 598 8
+ 5 1384
= 12412 12413
all 12414
spec 34 255 1084
spec 12415 1 12416
spec 12411 112 12417
subst 12401 12402 12393 12408 12418
refl 12397
law 12420
subst 12400 12396 12393 12419 12421
+ 12112 1
+ 17 1013
= 12423 12424
spec 6178 255 6179
spec 12425 3930 12426
subst 12392 12397 12394 12422 12427
subst 12392 12394 12385 12395 12428
+ 12110 113
+ 12112 3731
= 12431 12423
refl 12430
law 12433
subst 12432 113 3930 11675 12434
+ 1 3731
= 12387 12436
refl 12386
law 12438
subst 12437 554 12110 12218 12439
subst 12389 12430 12390 12435 12440
subst 12389 12390 12385 12429 12441
subst 12388 12386 12385 12442 12439
+ 12383 13
+ 127 591
+ 12445 6230
= 12446 1
+ 1 12110
+ 112 12448
+ 5 12112
+ 127 12450
= 12451 1
+ 112 12110
+ 1 12453
+ 127 12112
+ 5 12455
= 12456 8
+ 127 25
= 12458 12022
spec 6688 5 6689
spec 12459 255 12460
refl 12454
law 12462
subst 12457 12453 12384 12461 12463
spec 6698 12110 6699
subst 12452 12454 12385 12464 12465
+ 255 13
+ 112 12467
+ 591 6230
+ 127 12469
= 12470 128
= 12469 1
+ 1 554
+ 5 6060
= 12474 8
refl 12473
law 12476
subst 12475 554 12110 12218 12477
spec 12411 5 12417
subst 12472 12473 12448 12478 12479
refl 12468
law 12481
subst 12471 12467 12448 12480 12482
+ 12445 1
+ 127 1013
= 12484 12485
+ 554 1
= 12487 6685
all 12488
spec 23 112 1084
spec 12489 255 12490
spec 12486 13 12491
subst 12447 12468 12449 12483 12492
subst 12447 12449 12385 12466 12493
+ 12383 8
+ 12445 18
= 12496 12484
refl 12495
law 12498
subst 12497 8 13 6487 12499
+ 1 18
= 12378 12501
refl 12375
law 12503
subst 12502 12363 12383 12405 12504
subst 12382 12495 12444 12500 12505
subst 12382 12444 12385 12494 12506
subst 12382 12385 12386 12443 12507
subst 12381 113 17 12101 12508
subst 12379 554 127 12091 12509
mp 12376 12377 12510
intro 12511
mp 12374 1084 12512
intro 12513
gen 12514
mp 116 1084 12515
intro 12516
dne 12517
mp 12368 1084 12518
intro 12519
gen 12520
mp 131 1084 12521
intro 12522
dne 12523
intro 12524
intro 12525
gen 12526
gen 12527
gen 12528
gen 12529
mp 145 12362 12530
intro 12531
= 6696 17
spec 10971 8 1084
+ 255 18
= 12535 1
= 12535 13
= 1 3587
subst 12538 3731 112 1084 3738
subst 2175 112 3731 12539 2177
+ 1 12036
+ 3587 5
= 1 12542
= 12542 1
+ 3927 5
= 12545 1
+ 5 5036
spec 32 127 6545
+ 17 554
= 12549 25
spec 6452 1 6453
refl 6697
law 12552
subst 12550 128 5036 12551 12553
+ 3927 1
+ 17 906
= 12555 12556
spec 6178 127 6179
spec 12557 1 12558
subst 12546 6697 12547 12554 12559
subst 12546 12547 12541 12548 12560
= 12542 13
spec 6452 5 6453
refl 6996
law 12564
subst 12562 3731 12036 12563 12565
subst 12544 12045 12541 12561 12566
subst 12543 6996 12541 12567 12565
+ 127 13
+ 255 6230
= 12570 1
+ 5 3587
= 12572 8
refl 12436
law 12574
subst 12573 3731 12036 12563 12575
all 12411
spec 34 127 1084
spec 12577 1 12578
spec 6687 5 12579
subst 12571 12436 12541 12576 12580
= 12535 906
refl 6696
law 12583
subst 12582 8 13 6487 12584
subst 12536 12569 12541 12581 12585
subst 12536 12541 6996 12568 12586
subst 12537 3731 112 12540 12587
subst 12536 113 17 12101 12588
mp 12533 12534 12589
intro 12590
mp 10973 1084 12591
intro 12592
gen 12593
mp 116 1084 12594
intro 12595
dne 12596
mp 5727 1084 12597
intro 12598
gen 12599
mp 116 1084 12600
intro 12601
dne 12602
intro 12603
intro 12604
gen 12605
gen 12606
gen 12607
mp 126 12532 12608
intro 12609
= 1495 1
spec 106 0 1084
= 8853 1
subst 12613 5 1 1084 8857
mp 12611 12612 12614
intro 12615
intro 12616
gen 12617
gen 12618
mp 111 12610 12619
intro 12620
= 1487 193
spec 100 51 1084
= 1 6
subst 12624 193 298 1516 11832
subst 1492 298 193 12625 1489
mp 12622 12623 12626
intro 12627
gen 12628
mp 103 12621 12629
intro 12630
spec 95 1 1084
spec 3 1 1084
mp 3 12632 12633
intro 12634
gen 12635
mp 98 12631 12636
intro 12637
= 1493 1
spec 90 0 1084
mp 12639 12640 1499
intro 12641
gen 12642
mp 93 12638 12643
intro 12644
* 69 193
* 5 193
* 17 12647
= 12646 12648
imp 84 12649
all 12650
* 59 0
* 1 0
* 5 12653
= 12652 12654
ind 84
* 69 0
= 12657 1
* 5 0
* 17 0
= 12660 70
= 1 12659
mul0 1
law 12663
refl 12653
law 12665
subst 12662 12653 0 12664 12666
refl 12659
law 12668
subst 12661 0 12653 12667 12669
= 1 12660
mul0 5
law 12672
subst 12671 12659 0 12673 12669
subst 1604 12659 12654 12670 12674
mul0 59
law 12676
subst 12658 0 12654 12675 12677
mp 12655 12656 12678
* 432 6
= 12680 1
+ 82 69
* 432 5
+ 12683 432
= 12684 1
+ 83 69
+ 9542 432
= 12687 1
+ 59 5
* 17 12689
+ 69 17
* 112 12691
= 12692 340
* 17 6
= 1 12694
mulS 5 1
law 12696
refl 12647
law 12698
subst 12695 12647 12689 12697 12699
refl 12690
law 12701
subst 12693 12689 12647 12700 12702
= 1 12692
+ 69 1
* 112 12705
+ 9542 340
= 12706 12707
spec 7130 59 7131
spec 12708 5 12709
subst 12704 12690 12686 12710 12702
subst 12688 12690 12648 12703 12711
= 12684 8634
refl 12682
law 12714
subst 12713 82 83 1084 12715
subst 12685 12686 12648 12712 12716
mulS 69 1
law 12718
subst 12681 12682 12648 12717 12719
intro 12720
gen 12721
mp 12651 12679 12722
gen 12723
gen 12724
mp 87 12645 12725
intro 12726
+ 112 17
* 12728 5
= 12729 1
* 1 18
* 5 12728
= 12732 1
+ 1914 64
+ 6906 2110
= 12735 1
+ 70 64
+ 148 2110
+ 148 1
= 12738 12739
spec 66 1 1084
spec 65 5 12741
refl 12737
law 12743
subst 12740 64 59 12742 12744
+ 1 2110
= 12735 12746
spec 65 17 12741
refl 12734
law 12749
subst 12747 1914 70 12748 12750
subst 12736 12737 77 12745 12751
* 5 113
+ 6906 59
= 12753 12754
spec 73 17 6326
spec 12755 5 12756
subst 12733 12734 77 12752 12757
* 12728 1
* 1 12728
= 12759 12760
spec 66 18 1084
spec 12761 1 12762
subst 12730 12731 77 12758 12763
gen 12764
gen 12765
gen 12766
mp 81 12727 12767
intro 12768
* 17 11856
* 17 193
+ 69 12771
= 12770 12772
imp 72 12773
all 12774
* 5 1493
+ 59 12659
= 12776 12777
ind 72
* 17 1495
= 12780 1
= 69 1
+ 59 0
+ 69 0
= 12784 12705
refl 12783
law 12786
subst 12785 0 12659 12674 12787
= 1 12784
add0 59
law 12790
subst 12789 12783 59 12791 12787
subst 12782 12783 12777 12788 12792
= 12780 70
refl 12776
law 12795
subst 12794 1493 1 1499 12796
subst 12781 59 12777 12793 12797
mp 12778 12779 12798
* 112 11870
= 12800 1
* 17 9
s 18
* 112 12803
= 12804 1
+ 68 17
* 112 18
+ 12807 112
= 12808 1
+ 71 17
+ 432 148
+ 12811 112
= 12812 1
+ 70 17
+ 69 12814
+ 148 112
+ 432 12816
+ 432 1
= 12817 12818
* 112 6
= 1 12820
mulS 17 1
law 12822
refl 12771
law 12824
subst 12821 12771 12814 12823 12825
refl 12815
law 12827
subst 12819 12814 12771 12826 12828
+ 12811 1
+ 432 12739
= 12830 12831
+ 6901 5
+ 12833 1
+ 6901 8
= 12834 12835
all 12836
spec 23 69 1084
spec 12837 70 12838
spec 12832 17 12839
subst 12813 12815 12772 12829 12840
= 12808 3930
refl 12806
law 12843
subst 12842 68 71 1084 12844
subst 12809 12810 12772 12841 12845
mulS 17 8
law 12847
subst 12805 12806 12772 12846 12848
= 12800 340
addS 5 1
law 12851
refl 12770
law 12853
subst 12850 11856 9 12852 12854
subst 12801 12802 12772 12849 12855
intro 12856
gen 12857
mp 12775 12799 12858
gen 12859
gen 12860
mp 75 12769 12861
intro 12862
= 12647 10405
imp 65 12864
all 12865
= 12653 48
ind 65
= 12659 1
* 0 5
= 1 12870
spec 49 1 1084
refl 48
law 12873
subst 12871 48 0 12872 12874
subst 12869 0 48 12875 12664
mp 12867 12868 12876
= 12694 1
= 12691 1
+ 64 5
* 6 17
= 1 12881
spec 62 1 1084
spec 61 5 12883
refl 10405
law 12885
subst 12882 10405 12880 12884 12886
= 12691 42
refl 12689
law 12889
subst 12888 59 64 1084 12890
subst 12879 12880 10405 12887 12891
subst 12878 12689 10405 12892 12697
intro 12893
gen 12894
mp 12866 12877 12895
gen 12896
mp 67 12863 12897
intro 12898
* 6 193
+ 12647 193
= 12900 12901
imp 61 12902
all 12903
+ 12653 0
= 10524 12905
ind 61
= 10528 1
+ 12659 0
= 1 12909
add0 12653
law 12911
refl 12905
law 12913
subst 12910 12905 12653 12912 12914
subst 1604 12653 12905 12915 12667
subst 12908 0 12905 12916 10532
mp 12906 12907 12917
* 168 6
= 12919 1
+ 9086 168
= 12921 1
+ 60 6
+ 69 5
+ 12924 168
= 12925 1
+ 60 5
s 12927
+ 12924 17
s 12929
= 12930 1
+ 12689 1
s 12932
+ 12691 5
s 12934
= 12935 1
+ 12689 193
+ 12691 6
= 12938 11858
refl 12937
law 12940
subst 12939 12689 12647 12700 12941
= 1 12938
addS 12689 1
law 12944
subst 12943 12937 12933 12945 12941
subst 12936 12937 12901 12942 12946
= 12930 193
+ 12924 1
+ 12705 5
= 12949 12950
+ 524 1
+ 12818 5
= 12952 12953
all 12954
spec 29 59 1084
spec 12955 1 12956
spec 12951 5 12957
refl 12928
law 12959
subst 12948 12927 12932 12958 12960
subst 12931 12933 12901 12947 12961
addS 60 5
law 12963
subst 12926 12928 12901 12962 12964
= 12921 11862
subst 12966 58 60 1084 10652
subst 12922 12923 12901 12965 12967
mulS 6 1
law 12969
subst 12920 10650 12901 12968 12970
intro 12971
gen 12972
mp 12904 12918 12973
gen 12974
mp 63 12899 12975
intro 12976
* 51 193
= 12978 193
imp 56 12979
all 12980
* 51 0
= 12982 0
ind 56
mul0 51
law 12985
mp 12983 12984 12986
* 51 6
= 12988 1
+ 55 51
+ 221 51
= 12991 1
+ 55 0
s 12993
+ 221 0
s 12995
= 12996 1
subst 1509 55 1 1084 1511
= 12996 193
add0 55
law 13000
refl 12994
law 13002
subst 12999 12993 55 13001 13003
subst 12997 1477 193 12998 13004
addS 55 0
law 13006
subst 12992 12994 193 13005 13007
mulS 51 1
law 13009
subst 12989 12990 193 13008 13010
intro 13011
gen 13012
mp 12981 12987 13013
mp 57 12977 13014
intro 13015
= 6272 1
+ 12653 1
+ 12659 5
= 13019 1
= 13019 13
refl 13018
law 13022
subst 13021 12653 0 12664 13023
subst 13020 2 1 12633 13024
mulS 1 0
law 13026
subst 13017 13018 1 13025 13027
gen 13028
mp 54 13016 13029
intro 13030
* 0 193
= 13032 0
imp 49 13033
all 13034
* 0 0
= 13036 0
ind 49
mul0 0
law 13039
mp 13037 13038 13040
* 0 6
= 13042 1
+ 48 0
+ 12870 0
= 13045 1
add0 48
law 13047
subst 13046 48 0 1084 13048
mulS 0 1
law 13050
subst 13043 13044 0 13049 13051
intro 13052
gen 13053
mp 13035 13041 13054
mp 50 13031 13055
intro 13056
= 113 25
imp 13058 5033
= 128 8
= 127 5
imp 13060 13061
all 13062
spec 40 17 1084
spec 13063 5 13064
spec 13059 1 13065
= 135 1
= 11918 1
spec 14 5 1488
subst 13068 13 8 13069 1084
subst 13067 42 8 13070 11954
mp 36 13066 13071
intro 13072
gen 13073
gen 13074
gen 13075
mp 47 13057 13076
intro 13077
+ 17 193
= 13079 11856
imp 13080 37
imp 38 13081
all 13082
= 1495 1493
imp 13084 104
ind 38
subst 12613 1493 1 1499 1084
subst 1611 1495 1 13087 11875
intro 13088
mp 13085 13086 13089
= 11913 9
inj 25 8
law 13092
+ 112 6
= 13094 1
subst 13095 11856 9 12852 1084
= 1 13094
addS 17 1
law 13098
refl 13079
law 13100
subst 13097 13079 11913 13099 13101
subst 11916 13079 9 13096 13102
mp 13091 13093 13103
mp 36 1084 13104
intro 13105
intro 13106
gen 13107
mp 13083 13090 13108
gen 13109
gen 13110
mp 41 13078 13111
intro 13112
+ 112 18
= 13114 1
+ 12728 5
= 13116 1
+ 6230 1
+ 17 112
+ 13119 1
= 13120 6974
spec 6178 17 6179
spec 13121 1 13122
= 13116 13
spec 3931 5 3932
refl 19
law 13126
subst 13124 18 6230 13125 13127
subst 13117 13118 31 13123 13128
= 1 13116
+ 12728 1
= 13131 6973
spec 6998 5 6999
spec 13132 1 13133
subst 13130 19 20 13134 13127
subst 13115 19 31 13129 13135
gen 13136
gen 13137
gen 13138
mp 35 13113 13139
intro 13140
+ 17 13
+ 135 17
= 1 13143
spec 6998 1 6999
spec 6177 5 13145
refl 26
law 13147
subst 13144 26 13142 13146 13148
= 13114 113
refl 20
law 13151
subst 13150 8 13 6487 13152
subst 13115 13142 26 13149 13153
subst 13117 20 26 13154 13134
gen 13155
gen 13156
gen 13157
mp 30 13141 13158
intro 13159
+ 18 193
+ 17 11856
= 13161 13162
imp 21 13163
all 13164
+ 8 0
+ 5 1493
= 13166 13167
ind 21
+ 18 0
= 13170 1
= 18 25
= 1 1495
refl 1493
law 13174
subst 13173 1493 1 1499 13175
refl 8
law 13177
subst 13172 1 1493 13176 13178
add0 8
law 13180
subst 13171 8 13167 13179 13181
mp 13168 13169 13182
+ 12728 6
= 13184 1
s 19
s 13116
= 13187 1
s 20
s 13114
= 13190 1
+ 17 9
+ 112 12803
= 13193 113
= 1 11870
subst 13195 11856 9 12852 11886
refl 13192
law 13197
subst 13194 9 11856 13196 13198
= 1 13193
addS 17 8
law 13201
subst 13200 13192 13189 13202 13198
subst 13191 13192 13162 13199 13203
= 13187 193
refl 13186
law 13206
subst 13205 19 20 1084 13207
subst 13188 13189 13162 13204 13208
addS 18 1
law 13210
subst 13185 13186 13162 13209 13211
intro 13212
gen 13213
mp 13165 13183 13214
gen 13215
gen 13216
mp 24 13160 13217
intro 13218
= 11856 8824
imp 14 13220
all 13221
= 1493 2
ind 14
+ 0 5
= 1 13225
refl 2
law 13227
subst 13226 2 1 12633 13228
subst 12611 1 2 13229 1499
mp 13223 13224 13230
= 12803 1
s 13
= 1 8827
spec 11 1 1084
spec 10 5 13235
subst 13234 8824 13233 13236 8878
= 12803 193
refl 9
law 13239
subst 13238 8 13 1084 13240
subst 13232 13233 8824 13237 13241
subst 11871 9 8824 13242 12852
intro 13243
gen 13244
mp 13222 13231 13245
gen 13246
mp 16 13219 13247
intro 13248
+ 6 193
s 11856
= 13250 13251
imp 10 13252
all 13253
+ 193 0
= 13255 1494
ind 10
+ 6 0
= 13258 1
subst 11810 1 1493 13176 11832
add0 193
law 13261
subst 13259 193 1494 13260 13262
mp 13256 13257 13263
+ 168 6
= 13265 1
s 7
s 8830
= 13268 1
s 9
s 12803
= 13271 193
refl 13270
law 13273
subst 13272 9 11856 13196 13274
= 13268 193
refl 13267
law 13277
subst 13276 7 9 1084 13278
subst 13269 13270 13251 13275 13279
addS 6 1
law 13281
subst 13266 13267 13251 13280 13282
intro 13283
gen 13284
mp 13254 13264 13285
gen 13286
mp 12 13249 13287
intro 13288
+ 0 193
= 13290 193
imp 3 13291
all 13292
+ 0 0
= 13294 0
ind 3
add0 0
law 13297
mp 13295 13296 13298
+ 0 6
= 13300 1
s 2
s 13225
= 13303 193
refl 13302
law 13305
subst 13304 2 1 1084 13306
addS 0 1
law 13308
subst 13301 13302 193 13307 13309
intro 13310
gen 13311
mp 13293 13299 13312
mp 4 13289 13313"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))))) :=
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
