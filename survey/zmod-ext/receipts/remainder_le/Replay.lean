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
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
+ 0 3
= 34 22
imp 35 10
all 36
imp 37 10
imp 33 38
all 39
all 40
all 41"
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
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 1 94
imp 239 346
* 94 1
+ 348 5
= 349 109
imp 350 76
all 351
imp 352 76
imp 353 76
imp 224 354
imp 355 76
imp 245 356
imp 357 76
imp 347 358
imp 359 76
imp 360 229
imp 262 361
imp 245 362
all 363
all 364
all 365
all 366
imp 360 226
imp 262 368
all 369
all 370
all 371
all 372
imp 239 164
+ 130 1
= 375 109
imp 376 76
imp 249 377
imp 378 76
imp 379 76
all 380
imp 381 76
imp 245 382
imp 383 76
imp 374 384
imp 385 76
imp 386 76
all 387
= 225 291
imp 389 76
imp 224 390
imp 391 76
imp 392 76
all 393
imp 394 76
imp 272 395
imp 396 76
imp 268 397
imp 398 76
imp 399 76
all 400
imp 401 76
hyp
spec 280 17 403
spec 402 5 404
= 25 109
imp 406 76
all 407
imp 408 76
+ 5 63
= 410 94
spec 407 63 403
+ 17 130
= 413 1
+ 63 5
= 5 94
imp 239 416
= 142 94
imp 418 76
all 419
imp 420 76
+ 348 17
= 422 109
imp 423 76
all 424
imp 425 76
imp 426 76
imp 421 427
imp 428 76
imp 245 429
imp 430 76
imp 417 431
imp 432 76
= 94 0
imp 434 240
= 190 109
imp 436 76
all 437
imp 438 76
= 129 291
imp 440 76
imp 326 441
imp 442 76
imp 443 76
all 444
imp 445 76
imp 439 446
imp 447 76
imp 435 448
imp 449 76
= 1 109
imp 434 451
* 109 1
+ 453 5
= 454 291
imp 455 76
all 456
imp 457 76
imp 458 76
imp 249 459
imp 460 76
imp 439 461
imp 462 76
imp 452 463
imp 464 76
imp 465 376
imp 450 466
= 109 0
imp 468 240
= 190 291
imp 470 76
all 471
imp 472 76
v n6
= 7 474
imp 475 76
all 476
imp 477 76
* 291 17
+ 479 1
= 480 474
imp 481 76
imp 478 482
imp 483 76
imp 484 76
all 485
imp 486 76
imp 473 487
imp 488 76
imp 469 489
imp 490 76
= 1 291
imp 468 492
* 291 1
+ 494 5
= 495 474
imp 496 76
all 497
imp 498 76
imp 499 76
imp 326 500
imp 501 76
imp 473 502
imp 503 76
imp 493 504
imp 505 76
imp 506 329
imp 491 507
all 508
v n7
= 251 510
imp 511 76
imp 249 512
imp 513 76
imp 514 76
all 515
imp 516 76
imp 245 517
imp 518 76
imp 241 519
imp 520 76
= 1 474
imp 239 522
= 349 510
imp 524 76
all 525
imp 526 76
imp 527 76
imp 224 528
imp 529 76
imp 245 530
imp 531 76
imp 523 532
imp 533 76
= 225 474
imp 534 535
imp 521 536
all 537
all 538
spec 372 94 403
spec 539 17 540
spec 509 1 541
spec 467 5 542
mp 386 543 403
mp 433 544 403
* 1 17
+ 546 5
+ 130 17
= 1 548
= 548 42
* 1 94
= 348 551
spec 59 17 403
spec 552 1 553
refl 415
law 555
subst 550 63 546 554 556
subst 549 415 547 557 556
+ 5 546
= 25 42
spec 15 5 403
spec 560 546 561
= 413 25
refl 410
law 564
subst 563 63 546 554 565
subst 414 559 547 562 566
subst 414 547 415 558 567
subst 414 415 94 545 568
mp 411 412 569
intro 570
mp 409 403 571
intro 572
gen 573
mp 388 405 574
intro 575
dne 576
intro 577
gen 578
gen 579
gen 580
intro 581
imp 239 76
imp 434 239
+ 317 1
= 585 291
imp 586 76
imp 326 587
imp 588 76
imp 589 76
all 590
imp 591 76
imp 439 592
imp 593 76
imp 584 594
imp 595 76
imp 465 255
imp 596 597
imp 439 598
imp 506 332
imp 491 600
imp 473 601
all 602
imp 535 76
imp 224 604
imp 605 76
imp 534 606
imp 521 607
imp 245 608
all 609
all 610
spec 366 94 403
spec 611 17 612
spec 603 5 613
spec 599 1 614
= 0 17
imp 616 76
= 2 94
imp 618 76
all 619
imp 620 76
= 0 1
imp 622 76
imp 623 194
imp 84 624
spec 183 0 403
spec 625 17 626
spec 84 17 403
mp 621 627 628
refl 0
law 630
subst 164 0 17 403 631
mp 239 403 632
intro 633
mp 617 629 634
mp 245 615 635
mp 262 636 403
mp 360 637 403
mp 226 403 403
intro 639
intro 640
mp 228 638 641
intro 642
dne 643
mp 226 403 644
intro 645
+ 250 5
= 647 1
mp 347 403 403
intro 649
intro 650
mp 359 403 651
intro 652
dne 653
mp 239 654 403
spec 3 1 403
= 647 13
= 250 1
* 0 5
spec 49 5 403
= 250 546
refl 62
law 662
subst 661 17 0 403 663
subst 658 659 0 660 664
refl 225
law 666
subst 657 62 0 665 667
subst 648 2 1 656 668
subst 648 1 94 655 669
mp 226 403 670
intro 671
mp 583 646 672
intro 673
dne 674
intro 675
intro 676
gen 677
gen 678
gen 679
gen 680
mp 373 582 681
intro 682
mp 259 403 403
intro 684
intro 685
mp 261 403 686
intro 687
dne 688
mp 245 689 403
= 142 109
imp 691 76
all 692
imp 693 76
= 647 109
imp 695 76
imp 694 696
imp 697 76
+ 453 17
= 699 291
imp 700 76
all 701
imp 702 76
imp 703 76
imp 694 704
imp 705 76
imp 316 701
imp 707 76
* 291 109
+ 709 1
= 710 474
imp 711 76
imp 478 712
imp 713 76
= 94 1
= 5 17
imp 716 76
imp 715 717
= 142 291
imp 719 76
all 720
imp 721 76
+ 317 5
= 723 291
imp 724 76
imp 722 725
imp 726 76
= 312 474
imp 728 76
all 729
imp 730 76
+ 709 17
= 732 474
imp 733 76
imp 731 734
imp 735 76
* 291 5
+ 737 1
= 738 474
imp 739 76
imp 478 740
imp 741 76
= 109 5
imp 743 335
imp 744 76
imp 742 745
imp 736 746
= 290 510
imp 748 76
all 749
imp 750 76
* 474 291
+ 752 94
= 753 510
imp 754 76
imp 751 755
imp 756 76
= 7 510
imp 758 76
all 759
imp 760 76
* 474 5
+ 762 1
= 763 510
imp 764 76
imp 761 765
imp 766 76
= 291 5
imp 715 76
imp 768 769
imp 770 76
imp 767 771
imp 757 772
all 773
v n8
= 312 775
imp 776 76
all 777
imp 778 76
* 510 474
+ 780 17
= 781 775
imp 782 76
imp 779 783
imp 784 76
= 7 775
imp 786 76
all 787
imp 788 76
* 510 5
+ 790 1
= 791 775
imp 792 76
imp 789 793
imp 794 76
= 474 5
imp 796 335
imp 797 76
imp 795 798
imp 785 799
all 800
all 801
v n9
= 312 803
imp 804 76
all 805
imp 806 76
* 775 94
+ 808 17
= 809 803
imp 810 76
imp 807 811
imp 812 76
= 7 803
imp 814 76
all 815
imp 816 76
* 775 5
+ 818 1
= 819 803
imp 820 76
imp 817 821
imp 822 76
imp 823 337
imp 813 824
all 825
all 826
all 827
v n10
= 318 829
imp 830 76
imp 316 831
imp 832 76
= 328 829
imp 834 76
imp 326 835
imp 836 76
imp 837 337
imp 833 838
all 839
all 840
all 841
all 842
spec 344 291 403
spec 843 109 844
spec 828 94 845
spec 802 5 846
spec 774 1 847
spec 747 17 848
mp 727 849 403
mp 708 850 403
mp 716 403 403
intro 852
intro 853
mp 718 851 854
intro 855
dne 856
subst 714 5 17 857 403
intro 858
mp 316 403 403
mp 700 860 403
intro 861
mp 708 859 862
mp 322 403 863
intro 864
gen 865
mp 702 403 866
intro 867
dne 868
intro 869
mp 703 403 403
intro 871
intro 872
mp 705 403 873
intro 874
dne 875
mp 703 870 876
intro 877
mp 694 403 403
intro 879
intro 880
mp 705 403 881
intro 882
dne 883
mp 694 878 884
intro 885
= 5 109
imp 434 887
imp 439 706
imp 889 76
imp 888 890
mp 889 403 403
intro 892
intro 893
mp 891 403 894
intro 895
dne 896
mp 439 897 403
mp 706 886 898
intro 899
mp 252 403 403
intro 901
intro 902
mp 254 403 903
intro 904
dne 905
mp 252 900 906
intro 907
mp 249 403 403
intro 909
intro 910
mp 254 403 911
intro 912
dne 913
mp 249 908 914
intro 915
mp 255 916 403
mp 698 403 917
intro 918
gen 919
mp 257 690 920
intro 921
dne 922
intro 923
intro 924
intro 925
gen 926
gen 927
gen 928
gen 929
mp 367 683 930
intro 931
= 291 166
imp 933 76
all 934
spec 195 109 403
= 190 202
imp 937 76
all 938
imp 939 76
= 190 289
imp 941 76
all 942
imp 943 76
= 290 5
imp 945 76
all 946
imp 947 76
imp 948 194
imp 944 949
imp 90 194
imp 272 951
all 952
spec 107 189 403
spec 953 141 954
spec 950 109 955
imp 84 200
spec 148 0 403
spec 957 17 958
mp 621 959 628
mp 940 956 960
intro 860
intro 962
mp 321 403 963
intro 964
dne 965
mp 316 961 966
mp 473 936 967
= 109 17
imp 333 76
imp 969 970
imp 971 76
= 290 6
imp 973 76
all 974
imp 975 76
* 166 109
+ 977 94
= 978 474
imp 979 76
imp 976 980
imp 981 76
* 166 17
+ 983 5
= 984 474
imp 985 76
imp 146 986
imp 987 76
= 95 291
imp 989 76
all 990
imp 991 76
+ 291 1
= 993 94
imp 994 76
all 995
imp 996 76
+ 474 1
= 998 5
imp 999 76
all 1000
imp 1001 76
= 8 474
imp 1003 76
all 1004
imp 1005 76
= 291 1
imp 1006 1007
imp 1002 1008
spec 187 109 403
spec 1009 17 1010
= 312 141
imp 1012 76
all 1013
imp 1014 76
* 6 94
+ 1016 17
= 1017 510
+ 51 109
= 1019 510
= 8 109
imp 1021 76
all 1022
imp 1023 76
imp 1020 1024
imp 1018 1025
imp 1015 1026
= 290 202
imp 1028 76
all 1029
imp 1030 76
* 141 5
+ 1032 94
= 1033 775
* 141 1
+ 1035 291
= 1036 775
imp 1037 177
imp 1034 1038
imp 1031 1039
all 1040
+ 292 1
= 1042 289
imp 1043 76
all 1044
imp 1045 76
* 202 5
+ 1047 109
= 1048 803
+ 207 17
= 1050 803
imp 1051 177
imp 1049 1052
imp 1046 1053
all 1054
all 1055
= 298 829
= 301 829
imp 1058 177
imp 1057 1059
imp 296 1060
all 1061
all 1062
all 1063
v n11
= 298 1065
= 301 1065
imp 1067 177
imp 1066 1068
imp 296 1069
all 1070
all 1071
all 1072
all 1073
spec 310 474 403
spec 1074 1 1075
spec 1064 5 1076
spec 1056 94 1077
spec 1041 17 1078
spec 1027 109 1079
mp 146 1080 403
mp 985 1081 403
mp 979 1082 403
mp 997 1011 1083
= 1042 141
imp 1085 76
all 1086
imp 1087 76
* 6 291
+ 1089 109
= 1090 510
+ 51 17
= 1092 510
imp 1093 1006
imp 1091 1094
imp 1088 1095
s 474
+ 1097 1
= 1098 202
imp 1099 76
all 1100
imp 1101 76
+ 1032 291
= 1103 775
+ 1035 94
= 1105 775
imp 1106 177
imp 1104 1107
imp 1102 1108
all 1109
s 510
+ 1111 1
= 1112 289
imp 1113 76
all 1114
imp 1115 76
+ 1047 474
= 1117 803
imp 1118 1052
imp 1116 1119
all 1120
all 1121
spec 1064 94 1076
spec 1122 5 1123
spec 1110 109 1124
spec 1096 17 1125
mp 976 1126 403
mp 979 1127 403
mp 985 1128 403
mp 992 1084 1129
mp 969 403 1130
+ 977 5
= 978 1132
+ 1 109
= 1134 42
imp 1135 969
+ 1 291
= 1137 13
imp 1138 768
all 1139
spec 46 94 403
spec 1140 5 1141
spec 1136 977 1142
= 1090 1
= 510 1
= 1017 1092
refl 109
law 1147
subst 492 109 17 1130 1148
refl 984
law 1150
subst 1146 17 109 1149 1151
= 1 1017
subst 1153 984 474 403 1151
subst 1145 984 1132 1152 1154
subst 1144 474 1132 1155 403
mp 1133 1143 1156
mp 333 1131 1157
intro 1158
intro 1159
mp 985 403 403
intro 1161
intro 1162
mp 987 403 1163
intro 1164
dne 1165
mp 985 1160 1166
intro 1167
mp 146 403 403
intro 1169
intro 1170
mp 987 403 1171
intro 1172
dne 1173
mp 146 1168 1174
intro 1175
= 312 5
imp 1177 76
all 1178
imp 1179 76
+ 551 17
= 1181 510
imp 1182 76
imp 1180 1183
imp 1184 76
subst 1185 291 166 403 403
mp 988 1176 1186
intro 1187
mp 979 403 403
intro 1189
intro 1190
mp 981 403 1191
intro 1192
dne 1193
mp 979 1188 1194
intro 1195
mp 976 403 403
intro 1197
intro 1198
mp 981 403 1199
intro 1200
dne 1201
mp 976 1196 1202
intro 1203
= 1042 5
imp 1205 76
all 1206
imp 1207 76
* 1 291
+ 1209 109
= 1210 510
imp 1211 76
imp 1208 1212
imp 1213 76
subst 1214 291 166 403 403
mp 982 1204 1215
mp 972 403 1216
intro 1217
gen 1218
mp 935 968 1219
intro 1220
dne 1221
intro 1222
intro 1223
gen 1224
gen 1225
gen 1226
gen 1227
gen 1228
gen 1229
mp 345 932 1230
intro 1231
* 292 17
+ 1233 109
s 1234
+ 1235 1
= 1236 1234
imp 1237 76
all 1238
imp 1239 76
spec 154 298 403
* 292 5
+ 1242 94
+ 1243 1
= 1244 1234
imp 1245 76
all 1246
imp 1247 76
= 1236 1243
imp 1249 76
all 1250
imp 1251 76
* 1097 94
+ 1253 291
s 1254
+ 1255 1
* 1097 17
+ 1257 109
= 1256 1258
imp 1259 76
all 1260
imp 1261 76
+ 1258 1
= 1263 5
imp 1264 76
all 1265
imp 1266 76
= 1256 5
imp 1268 76
all 1269
imp 1270 76
imp 1267 1271
imp 1262 1272
* 1111 109
+ 1274 474
s 1275
+ 1276 1
= 1277 17
imp 1278 76
all 1279
imp 1280 76
= 1277 5
imp 1282 76
all 1283
imp 1284 76
imp 90 1285
imp 1281 1286
all 1287
s 298
spec 107 1289 403
spec 1288 301 1290
spec 1273 298 1291
+ 1233 292
+ 1293 1
= 1294 1243
imp 1295 76
all 1296
imp 1297 76
= 1236 1293
imp 1299 76
all 1300
imp 1301 76
+ 1253 1097
= 1256 1303
imp 1304 76
all 1305
imp 1306 76
+ 1303 1
= 1308 5
imp 1309 76
all 1310
imp 1311 76
imp 1312 1271
imp 1307 1313
+ 297 289
spec 1288 1315 1290
spec 1314 301 1316
+ 1233 289
+ 1318 1
= 1319 1293
imp 1320 76
all 1321
imp 1322 76
= 1236 1318
imp 1324 76
all 1325
imp 1326 76
+ 1253 292
= 1256 1328
imp 1329 76
all 1330
imp 1331 76
+ 1328 1
= 1333 5
imp 1334 76
all 1335
imp 1336 76
imp 1337 1271
imp 1332 1338
+ 297 202
spec 1288 1340 1290
spec 1339 1315 1341
= 1289 1340
= 1235 1
imp 1344 1271
spec 92 1289 403
spec 1345 1340 1346
= 1 1318
addS 297 94
law 1349
refl 1340
law 1351
subst 1348 1340 1289 1350 1352
mp 1343 1347 1353
mp 1327 1342 1354
+ 1233 1
= 1356 1233
imp 1357 76
all 1358
imp 1359 76
+ 1253 1
= 1361 1253
imp 1362 76
all 1363
imp 1364 76
+ 1253 5
= 1333 1366
imp 1367 76
all 1368
imp 1369 76
imp 1208 1370
imp 1365 1371
+ 1274 1
= 1373 1274
imp 1374 76
all 1375
imp 1376 76
+ 1274 17
+ 1378 1
+ 1274 5
= 1379 1380
imp 1381 76
all 1382
imp 1383 76
imp 90 1384
imp 1377 1385
all 1386
s 775
* 1388 291
+ 1389 1
= 1390 94
imp 1391 76
all 1392
imp 1393 76
+ 1389 17
+ 1395 1
= 1396 117
imp 1397 76
all 1398
imp 1399 76
imp 90 1400
imp 1394 1401
all 1402
all 1403
spec 126 297 403
spec 1404 297 1405
spec 1387 202 1406
spec 1372 289 1407
spec 79 297 403
mp 1360 1408 1409
mp 296 1410 403
mp 1323 1355 1411
mp 1302 1317 1412
+ 1242 1
= 1414 1243
imp 1415 76
all 1416
imp 1417 76
= 1294 1242
imp 1419 76
all 1420
imp 1421 76
= 1308 1257
imp 1423 76
all 1424
imp 1425 76
+ 1257 1
= 1427 5
imp 1428 76
all 1429
imp 1430 76
imp 1431 1312
imp 1426 1432
+ 1274 1111
+ 1434 1
= 1435 17
imp 1436 76
all 1437
imp 1438 76
= 1435 5
imp 1440 76
all 1441
imp 1442 76
imp 90 1443
imp 1439 1444
all 1445
spec 107 1315 403
spec 1446 300 1447
spec 1433 301 1448
* 292 141
+ 1450 1
= 1451 1242
imp 1452 76
all 1453
imp 1454 76
= 1294 1450
imp 1456 76
all 1457
imp 1458 76
* 1097 202
= 1308 1460
imp 1461 76
all 1462
imp 1463 76
+ 1460 1
= 1465 5
imp 1466 76
all 1467
imp 1468 76
imp 1469 1312
imp 1464 1470
* 289 6
spec 1446 1472 1447
spec 1471 300 1473
= 1315 1472
= 1293 1
imp 1476 1312
spec 92 1315 403
spec 1477 1472 1478
= 1 1450
mulS 289 5
law 1481
refl 1472
law 1483
subst 1480 1472 1315 1482 1484
mp 1475 1479 1485
mp 1459 1474 1486
= 1042 292
imp 1488 76
all 1489
imp 1490 76
= 1098 1097
imp 1492 76
all 1493
imp 1494 76
* 1097 5
= 1465 1496
imp 1497 76
all 1498
imp 1499 76
imp 1180 1500
imp 1495 1501
= 1112 1111
imp 1503 76
all 1504
imp 1505 76
* 1111 17
+ 1507 1
* 1111 5
= 1508 1509
imp 1510 76
all 1511
imp 1512 76
imp 90 1513
imp 1506 1514
all 1515
+ 1388 1
= 1517 94
imp 1518 76
all 1519
imp 1520 76
* 1388 17
+ 1522 1
= 1523 130
imp 1524 76
all 1525
imp 1526 76
imp 90 1527
imp 1521 1528
all 1529
all 1530
spec 139 289 403
spec 1531 289 1532
spec 1516 6 1533
spec 1502 1 1534
spec 79 289 403
mp 1491 1535 1536
mp 159 1537 403
mp 1455 1487 1538
mp 1422 1449 1539
= 301 301
spec 1416 17 403
refl 301
law 1543
mp 1541 1542 1544
intro 1545
mp 1418 1540 1546
mp 1298 1413 1547
mp 1252 1292 1548
= 301 298
= 1243 1
imp 1551 1267
spec 92 301 403
spec 1552 298 1553
= 1 1234
refl 298
law 1556
subst 1555 298 291 403 1557
subst 1551 291 298 1558 403
mp 1550 1554 1559
mp 1248 1549 1560
mp 1240 1241 1561
intro 1562
imp 177 76
spec 287 1 403
spec 286 5 1565
mp 1564 1566 403
mp 159 1563 1567
intro 1568
dne 1569
intro 1570
intro 1571
intro 1572
gen 1573
gen 1574
gen 1575
gen 1576
gen 1577
gen 1578
mp 311 1232 1579
intro 1580
= 1 5
imp 1582 76
spec 183 1 403
spec 182 5 1584
imp 103 76
= 8 94
imp 1587 76
all 1588
imp 1589 76
imp 1586 1590
spec 179 5 403
spec 1591 1 1592
mp 173 1593 403
mp 177 1585 1594
imp 334 103
spec 92 5 403
spec 1596 1 1597
refl 1
law 1599
subst 1582 1 5 403 1600
mp 86 1598 1601
mp 90 403 1602
intro 1603
mp 1583 1595 1604
intro 1605
gen 1606
gen 1607
mp 288 1581 1608
intro 1609
= 225 109
imp 1611 76
imp 224 1612
imp 1613 76
imp 1614 76
all 1615
imp 1616 76
imp 1617 76
all 1618
imp 1619 76
imp 194 1620
spec 237 5 403
spec 1621 1 1622
spec 625 1 626
spec 84 1 403
mp 84 1624 1625
subst 164 0 1 403 631
mp 164 403 1627
intro 1628
mp 623 1626 1629
mp 194 1623 1630
imp 388 76
imp 434 164
imp 332 76
all 1634
imp 1635 76
imp 439 1636
imp 1637 76
imp 1633 1638
imp 1639 76
imp 1640 76
all 1641
imp 1642 76
spec 1641 5 403
imp 255 596
imp 332 491
all 1646
imp 606 521
all 1648
all 1649
spec 266 94 403
spec 1650 17 1651
spec 1647 5 1652
spec 1645 1 1653
mp 229 1654 403
mp 262 1644 1655
intro 1656
mp 1643 403 1657
intro 1658
gen 1659
mp 231 403 1660
intro 1661
dne 1662
mp 1632 403 1663
intro 1664
gen 1665
mp 234 1631 1666
intro 1667
dne 1668
mp 279 403 1669
intro 1670
= 0 0
imp 164 1672
* 5 0
+ 1674 1
= 1675 17
imp 1676 76
imp 285 1677
imp 1678 76
imp 1679 76
all 1680
imp 1681 76
imp 194 1682
imp 1683 76
imp 1673 1684
imp 1685 76
spec 277 0 403
intro 631
mp 1673 403 1688
imp 194 623
spec 162 0 403
spec 1690 1 1691
mp 194 1692 403
subst 1582 1 0 403 1600
mp 622 1693 1694
intro 1695
dne 1696
intro 1697
mp 1683 1689 1698
intro 1699
mp 1686 1687 1700
intro 1701
mp 279 403 1702
intro 1703
mp 165 1671 1704
intro 1705
dne 1706
gen 1707
gen 1708
mp 281 1610 1709
intro 1710
spec 1690 17 1691
= 190 141
imp 1713 76
all 1714
imp 1715 76
imp 159 194
imp 1716 1717
spec 953 166 954
spec 1718 17 1719
spec 957 1 958
mp 84 1721 1625
mp 200 1720 1722
mp 224 403 403
intro 1724
intro 1725
mp 228 403 1726
intro 1727
dne 1728
mp 224 1723 1729
mp 245 1712 1730
refl 17
law 1732
subst 346 17 0 403 1733
mp 616 1731 1734
intro 1735
dne 1736
intro 1737
mp 241 403 1738
spec 256 1 403
mp 229 1740 403
intro 1741
intro 1742
mp 259 1739 1743
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 267 1711 1750
intro 1751
spec 195 1 403
mp 194 1753 403
imp 382 76
all 1755
imp 1756 76
imp 395 76
all 1758
imp 1759 76
= 1 17
refl 5
law 1762
subst 1761 5 166 403 1763
= 7 141
imp 1765 76
all 1766
imp 1767 76
+ 1035 5
= 1769 109
imp 1770 76
all 1771
imp 1772 76
imp 1773 76
imp 1768 1774
imp 1775 76
imp 1776 76
all 1777
spec 219 1 403
spec 218 17 1779
= 7 289
imp 1781 76
all 1782
imp 1783 76
+ 1047 1
= 1785 291
imp 1786 76
imp 1784 1787
imp 1788 76
imp 1789 76
all 1790
imp 1791 76
imp 1792 76
all 1793
imp 1794 76
= 7 292
imp 1796 76
all 1797
imp 1798 76
+ 297 1
= 1800 474
imp 1801 76
imp 1799 1802
imp 1803 76
imp 1804 76
all 1805
imp 1806 76
imp 1807 76
all 1808
imp 1809 76
spec 1808 1 403
= 142 202
imp 1812 76
all 1813
imp 1814 76
imp 1815 1771
imp 1816 76
spec 1790 5 403
mp 1815 403 403
mp 1770 1819 403
intro 1820
mp 1817 1818 1821
intro 1822
mp 1792 1811 1823
intro 1824
mp 1810 403 1825
intro 1826
gen 1827
mp 1772 403 1828
intro 1829
dne 1830
intro 1831
mp 1773 403 403
intro 1833
intro 1834
mp 1775 403 1835
intro 1836
dne 1837
mp 1773 1832 1838
intro 1839
mp 1768 403 403
intro 1841
intro 1842
mp 1775 403 1843
intro 1844
dne 1845
mp 1768 1840 1846
intro 1847
mp 1776 1848 403
mp 1795 403 1849
intro 1850
gen 1851
mp 1778 1780 1852
intro 1853
dne 1854
subst 1760 166 5 1764 1855
mp 1757 403 1856
intro 1857
gen 1858
mp 169 1754 1859
intro 1860
dne 1861
intro 1862
gen 1863
gen 1864
mp 238 1752 1865
intro 1866
= 208 141
imp 1868 76
all 1869
imp 1870 76
imp 1871 76
imp 206 1872
imp 1873 76
imp 1874 76
all 1875
imp 1876 76
imp 218 1877
all 1878
= 1769 0
imp 1880 76
all 1881
imp 1882 76
imp 1883 76
imp 1768 1884
imp 1885 76
imp 1886 76
all 1887
imp 1888 76
ind 218
+ 51 0
= 1891 0
imp 1892 76
all 1893
imp 1894 76
imp 1895 76
imp 200 1896
imp 1897 76
spec 1887 0 403
spec 200 1 403
mp 200 403 1900
* 166 0
+ 1902 0
= 1903 0
spec 1893 0 403
* 6 0
+ 1906 0
= 1907 1
mul0 166
law 1909
add0 1902
law 1911
subst 1908 1902 0 1910 1912
mp 1904 1905 1913
intro 1914
mp 1895 1901 1915
intro 1916
mp 1898 1899 1917
intro 1918
mp 1889 1890 1919
+ 300 5
= 1921 202
imp 1922 76
all 1923
imp 1924 76
imp 1925 76
imp 1784 1926
imp 1927 76
imp 1928 76
all 1929
imp 1930 76
mp 212 403 403
intro 1932
intro 1933
mp 214 403 1934
intro 1935
dne 1936
* 292 1
+ 1938 5
= 1939 289
imp 1940 76
all 1941
imp 1942 76
imp 1943 76
imp 1799 1944
imp 1945 76
imp 1946 76
all 1947
imp 1948 76
= 6 202
imp 1950 76
s 141
+ 1952 1
= 1953 289
imp 1954 76
all 1955
imp 1956 76
+ 300 141
= 1958 202
imp 1959 76
all 1960
imp 1961 76
imp 1962 76
imp 1957 1963
imp 1964 76
spec 1947 6 403
= 142 289
imp 1967 76
all 1968
imp 1969 76
= 141 1
imp 1971 76
s 202
+ 1973 1
= 1974 5
imp 1975 76
all 1976
imp 1977 76
imp 1972 1978
imp 1180 1979
spec 183 6 403
spec 1980 202 1981
mp 1970 1982 403
mp 1951 1983 403
mp 1957 403 1984
+ 207 6
= 1986 141
spec 1960 1 403
+ 297 141
= 1989 1
s 208
+ 297 17
s 1992
= 1993 166
refl 1991
law 1995
subst 1994 208 17 403 1996
addS 207 5
law 1998
subst 1990 1991 141 1997 1999
mp 1987 1988 2000
intro 2001
mp 1962 1985 2002
intro 2003
mp 1965 1966 2004
intro 2005
mp 1949 403 2006
intro 2007
+ 300 0
= 2009 202
imp 2010 76
all 2011
imp 2012 76
imp 2013 76
imp 944 2014
imp 2015 76
spec 1947 0 403
spec 200 94 403
mp 944 403 2018
* 202 166
+ 2020 0
= 2021 141
spec 2011 166 403
+ 1472 0
= 2024 1
+ 207 202
= 1315 1
+ 57 1
+ 57 141
= 2028 2029
= 1 289
= 1 141
refl 6
law 2033
subst 2032 6 202 403 2034
refl 202
law 2036
subst 2031 202 6 2035 2037
+ 51 6
refl 2039
law 2040
subst 2030 6 202 2038 2041
subst 2027 1986 141 2000 2042
mulS 202 1
law 2044
add0 2020
law 2046
subst 2025 2020 2026 2045 2047
subst 2025 2026 141 2043 2048
mp 2022 2023 2049
intro 2050
mp 2013 2019 2051
intro 2052
mp 2016 2017 2053
intro 2054
mp 1949 403 2055
intro 2056
mp 1951 2008 2057
intro 2058
dne 2059
mp 1949 403 2060
intro 2061
gen 2062
mp 211 1937 2063
intro 2064
dne 2065
intro 2066
mp 206 403 403
intro 2068
intro 2069
mp 214 403 2070
intro 2071
dne 2072
mp 206 2067 2073
mp 1931 403 2074
intro 2075
gen 2076
mp 217 403 2077
intro 2078
dne 2079
intro 2080
gen 2081
mp 1879 1920 2082
gen 2083
mp 220 1867 2084
intro 2085
gen 1722
mp 201 2086 2087
intro 2088
spec 171 1 403
mp 165 2090 1696
intro 2091
gen 2092
mp 196 2089 2093
intro 2094
= 142 17
imp 2096 76
all 2097
imp 2098 76
spec 154 5 403
= 312 17
imp 2101 76
all 2102
imp 2103 76
imp 90 1180
imp 2104 2105
= 290 17
imp 2107 76
all 2108
imp 2109 76
imp 90 948
imp 2110 2111
all 2112
spec 107 6 403
spec 2113 1 2114
spec 2106 5 2115
imp 335 1180
imp 103 2117
spec 183 5 403
spec 2118 1 2119
mp 90 2120 403
mp 160 2121 403
mp 159 2116 2122
mp 177 2123 403
mp 2099 2100 2124
intro 2125
dne 2126
intro 2127
intro 2128
gen 2129
gen 2130
mp 188 2095 2131
intro 2132
mp 165 2090 403
= 290 94
imp 2135 76
all 2136
imp 2137 76
spec 2136 1 403
+ 289 5
= 2140 1
= 1 115
refl 117
law 2143
subst 2142 117 17 403 2144
subst 346 17 117 2145 1733
= 2140 110
+ 1 94
+ 189 2148
+ 94 166
+ 109 6
= 1 2151
= 2151 1
+ 94 190
+ 189 5
+ 109 2155
= 2156 1
+ 189 95
+ 109 5
+ 189 2159
= 2160 190
= 110 1134
spec 15 94 403
spec 2162 1 2163
refl 2158
law 2165
subst 2161 95 2148 2164 2166
+ 109 190
+ 189 110
= 2168 2169
+ 291 8
+ 5 993
= 2171 2172
all 2173
spec 34 94 403
spec 2174 189 2175
spec 2170 1 2176
subst 2157 2158 2149 2167 2177
= 2151 110
= 6 1
+ 1 189
spec 15 1 403
spec 14 189 2182
+ 5 189
= 1 2184
= 2184 1
+ 1 0
s 2187
+ 5 0
s 2189
= 2190 166
add0 1
law 2192
refl 2188
law 2194
subst 2191 2187 1 2193 2195
addS 1 0
law 2197
subst 2186 2188 166 2196 2198
refl 2181
law 2200
subst 2185 2181 166 2199 2201
subst 2180 2181 190 2183 2202
refl 2150
law 2204
subst 2179 166 190 2203 2205
subst 2153 2154 2149 2178 2206
subst 2152 2150 2149 2207 2205
+ 189 94
+ 2209 1
+ 189 109
+ 2211 5
= 2212 1
+ 2211 1
= 2214 2169
+ 2155 1
+ 189 8
= 2216 2217
all 2218
spec 23 189 403
spec 2219 94 2220
spec 2215 1 2221
subst 2213 2158 2149 2167 2222
= 2140 13
= 289 1
+ 94 189
spec 2162 189 2163
+ 109 189
= 1 2228
= 2228 1
+ 94 0
s 2231
+ 109 0
s 2233
= 2234 166
add0 94
law 2236
refl 2232
law 2238
subst 2235 2231 94 2237 2239
addS 94 0
law 2241
subst 2230 2232 202 2240 2242
refl 2226
law 2244
subst 2229 2226 202 2243 2245
subst 2225 2226 2209 2227 2246
refl 312
law 2248
subst 2224 202 2209 2247 2249
subst 2141 2210 2149 2223 2250
subst 2141 2149 2150 2208 2251
subst 2147 166 5 1764 2252
subst 2141 117 17 2146 2253
mp 2101 2139 2254
intro 2255
mp 2138 403 2256
intro 2257
gen 2258
mp 169 2134 2259
intro 2260
dne 2261
mp 2104 403 2262
intro 2263
= 94 95
= 1 2231
+ 17 0
add0 17
law 2268
refl 2267
law 2270
subst 2266 2267 17 2269 2271
subst 2265 0 1 1694 2272
subst 715 25 5 403 2273
mp 37 403 2274
intro 2275
dne 2276
mp 2104 403 2277
intro 2278
mp 165 2264 2279
intro 2280
dne 2281
mp 2104 403 2282
intro 2283
gen 2284
mp 89 403 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
mp 184 2133 2292
intro 2293
imp 159 76
= 8 141
imp 2296 76
all 2297
imp 2298 76
imp 2295 2299
all 2300
imp 179 2301
all 2302
imp 84 76
= 8 0
imp 2305 76
all 2306
imp 2307 76
imp 2304 2308
all 2309
ind 179
mp 84 403 1625
intro 2312
dne 2313
intro 2314
gen 2315
mp 2310 2311 2316
= 25 202
imp 2318 76
all 2319
imp 2320 76
= 8 289
imp 2322 76
all 2323
imp 2324 76
spec 148 1 403
spec 147 17 2326
= 110 5
imp 2328 76
all 2329
imp 2330 76
imp 2331 76
imp 2332 1024
spec 2333 1 403
imp 2331 976
spec 148 17 403
spec 2335 1 2336
mp 103 2337 403
subst 948 166 5 1764 2338
mp 2104 403 2339
intro 2340
mp 1586 2334 2341
mp 1590 2327 2342
subst 2325 166 5 1764 2343
mp 2321 403 2344
intro 2345
gen 2346
mp 169 2134 2347
intro 2348
dne 2349
mp 2299 403 2350
intro 2351
= 8 202
imp 2353 76
all 2354
imp 2355 76
spec 84 6 403
subst 2356 0 1 1694 2357
mp 2299 403 2358
intro 2359
mp 165 2352 2360
intro 2361
dne 2362
intro 2363
gen 2364
intro 2365
gen 2366
mp 2303 2317 2367
mp 180 2294 2368
intro 2369
= 166 0
imp 2371 76
= 6 166
imp 2373 76
all 2374
imp 2375 76
imp 2372 2376
imp 171 2377
all 2378
imp 1672 76
= 0 166
imp 2381 76
all 2382
imp 2383 76
imp 2380 2384
ind 171
mp 1672 403 631
intro 2387
dne 2388
intro 2389
mp 2385 2386 2390
= 166 166
spec 2374 1 403
refl 166
law 2394
mp 2392 2393 2395
intro 2396
intro 2397
intro 2398
gen 2399
mp 2379 2391 2400
mp 172 2370 2401
intro 2402
mp 159 2116 403
spec 92 1 403
spec 91 5 2405
subst 1761 5 1 403 1763
mp 1582 2406 2407
mp 177 2404 2408
mp 2099 2100 2409
intro 2410
intro 2411
gen 2412
gen 2413
mp 163 2403 2414
intro 2415
nz 1
law 2417
+ 5 166
= 2419 2189
+ 1 6
= 2421 2187
= 6 0
imp 2422 2423
+ 1 141
= 2425 13
= 141 5
imp 2426 2427
all 2428
spec 46 166 403
spec 2429 0 2430
spec 2424 5 2431
+ 17 6
= 2433 1
+ 141 5
= 2435 1
= 1 2267
add0 5
law 2438
refl 2189
law 2440
subst 2437 2189 5 2439 2441
subst 2436 5 2189 2442 403
+ 189 13
= 1 2435
+ 189 17
+ 2446 5
= 2447 1
+ 189 18
= 2449 190
spec 560 1 561
refl 2217
law 2452
subst 2450 8 13 2451 2453
+ 2446 1
+ 189 25
= 2455 2456
spec 2219 5 2220
spec 2457 1 2458
subst 2448 2217 2444 2454 2459
= 2435 13
spec 560 189 561
+ 17 189
= 1 2463
= 2463 1
s 2267
= 2466 166
refl 2190
law 2468
subst 2467 2189 5 2439 2469
addS 5 0
law 2471
subst 2465 2190 6 2470 2472
refl 2184
law 2474
subst 2464 2184 6 2473 2475
subst 1971 2184 2155 2462 2476
refl 7
law 2478
subst 2461 6 2155 2477 2479
subst 2436 2216 2444 2460 2480
subst 2445 7 2444 2481 2479
+ 5 190
+ 17 2155
= 2484 1
+ 17 190
= 2486 2456
+ 94 8
+ 5 95
= 2488 2489
all 2490
spec 34 5 403
spec 2491 189 2492
spec 2487 1 2493
subst 2485 2217 2444 2454 2494
= 2433 25
refl 2419
law 2497
subst 2496 166 190 2203 2498
subst 2434 2483 2444 2495 2499
subst 2434 2444 7 2482 2500
subst 2434 7 2189 2443 2501
mp 2420 2432 2502
mp 2371 2418 2503
mp 76 403 2504
intro 2505
gen 2506
mp 152 403 2507
intro 2508
dne 2509
intro 2510
gen 2511
mp 155 2416 2512
intro 2513
spec 1013 1 403
+ 202 5
= 2516 166
= 1 117
refl 25
law 2519
subst 2518 25 5 403 2520
subst 1761 5 25 2521 1763
= 2516 1
+ 189 42
s 25
s 117
= 1 2526
= 2526 1
+ 42 189
+ 5 94
+ 2530 189
= 2531 1
+ 1 2446
= 2483 2217
spec 34 1 403
spec 33 189 2535
spec 2534 17 2536
+ 1 2463
+ 5 2226
= 2539 8
= 95 2148
spec 15 17 403
spec 2541 189 2542
refl 2538
law 2544
subst 2540 2463 2446 2543 2545
+ 2530 1
= 2547 2489
spec 23 1 403
spec 22 17 2549
spec 2548 189 2550
subst 2532 2538 2533 2546 2551
subst 2532 2533 2524 2537 2552
s 42
= 1 2531
+ 42 0
s 2556
+ 2530 0
s 2558
= 2559 166
add0 42
law 2561
refl 2557
law 2563
subst 2560 2556 42 2562 2564
addS 42 0
law 2566
subst 2532 2557 2554 2565 2567
refl 2529
law 2569
subst 2555 2529 2554 2568 2570
= 2526 166
spec 2541 1 2542
refl 2525
law 2574
subst 2572 25 42 2573 2575
subst 2528 2554 2529 2571 2576
subst 2528 2529 2524 2553 2577
subst 2527 2525 2524 2578 2575
+ 2209 5
= 2580 1
+ 189 117
= 2582 190
refl 2456
law 2584
subst 2583 25 42 2573 2585
= 2210 2158
spec 2219 17 2220
spec 2587 1 2588
subst 2581 2456 2524 2586 2589
= 2516 13
= 202 1
= 1 2226
= 2226 1
= 2232 166
refl 2466
law 2596
subst 2595 2267 17 2269 2597
addS 17 0
law 2599
subst 2594 2466 141 2598 2600
refl 2463
law 2602
subst 2593 2463 141 2601 2603
subst 2592 2463 2446 2543 2604
refl 142
law 2606
subst 2591 141 2446 2605 2607
subst 2523 2455 2524 2590 2608
subst 2523 2524 2525 2579 2609
subst 2517 25 5 2522 2610
mp 143 2515 2611
intro 2612
mp 1015 403 2613
intro 2614
gen 2615
mp 89 403 2616
intro 2617
dne 2618
intro 2619
gen 2620
gen 2621
mp 149 2514 2622
intro 2623
* 291 94
+ 2625 1
= 2626 128
imp 2627 76
all 2628
imp 2629 76
* 474 109
+ 2631 1
= 2632 2625
imp 2633 76
all 2634
imp 2635 76
* 5 94
+ 2637 453
+ 2625 2638
= 2639 128
spec 2634 2638 403
* 17 109
+ 2642 57
+ 2631 2643
= 2644 551
+ 291 5
+ 474 17
= 1 2647
refl 2646
law 2649
subst 2648 2646 109 403 2650
subst 492 109 2646 2651 1148
* 2647 5
+ 2642 2653
+ 2631 2654
* 2647 1
= 2655 2656
= 1 2159
refl 95
law 2659
subst 2658 95 17 403 2660
subst 346 17 95 2661 1733
= 2655 1
* 94 291
+ 2637 2664
+ 1209 2665
+ 57 2666
* 2646 95
* 2647 2159
= 1 2669
= 2669 1
+ 5 291
* 2672 2148
+ 17 474
+ 5 109
* 2674 2675
= 2676 1
+ 57 2637
+ 1209 2664
+ 2678 2679
* 5 17
+ 2681 2642
* 5 474
* 109 474
+ 2683 2684
+ 2682 2685
= 2686 1
+ 2637 2679
+ 57 2688
+ 2642 2685
+ 2681 2690
+ 2681 1
= 2691 2692
+ 2683 1
+ 2642 2694
+ 2642 1
+ 2683 2696
= 2695 2697
+ 2664 8
+ 2664 1
+ 5 2700
= 2699 2701
all 2702
spec 34 2637 403
spec 2703 1209 2704
spec 2698 2664 2705
refl 2689
law 2707
subst 2693 2688 2666 2706 2708
+ 2682 1
+ 2681 2696
= 2710 2711
* 17 94
+ 2713 5
+ 2714 1
+ 2713 8
= 2715 2716
all 2717
spec 23 57 403
spec 2718 2637 2719
spec 2712 2679 2720
subst 2687 2689 2667 2709 2721
* 5 2148
* 291 2148
+ 2723 2724
* 17 2675
* 474 2675
+ 2726 2727
= 2728 1
+ 2678 2724
+ 2682 2727
= 2731 2710
= 2727 1
+ 494 2625
+ 762 2631
= 2735 1
+ 1209 2625
+ 2683 2631
= 2738 2694
* 474 1
* 1 474
= 2740 2741
spec 59 291 403
spec 2742 94 2743
refl 2737
law 2745
subst 2739 2625 2664 2744 2746
+ 1 2631
= 2735 2748
spec 2742 1 2743
refl 2734
law 2751
subst 2749 494 1209 2750 2752
subst 2736 2737 2679 2747 2753
* 474 8
+ 762 2740
= 2755 2756
* 510 8
* 510 1
+ 790 2759
= 2758 2760
all 2761
spec 67 291 403
spec 2762 1 2763
spec 2757 94 2764
subst 2733 2734 2679 2754 2765
refl 2730
law 2767
subst 2732 2724 2679 2766 2768
+ 1 2727
= 2728 2770
= 2726 1
+ 52 2637
+ 62 2642
+ 1 2642
= 2774 2775
= 63 546
spec 59 5 403
spec 2777 1 2778
refl 2773
law 2780
subst 2776 52 57 2779 2781
* 94 8
+ 130 348
= 2783 2784
all 2785
spec 67 5 403
spec 2786 1 2787
spec 65 94 2788
subst 2772 2773 2678 2782 2789
refl 2725
law 2791
subst 2771 2723 2678 2790 2792
subst 2729 2730 2680 2769 2793
* 2674 1
+ 63 2740
= 2795 2796
* 117 1
+ 348 52
= 2798 2799
all 2800
spec 73 5 403
spec 2801 291 2802
spec 2797 2148 2803
subst 2677 2725 2680 2794 2804
subst 2677 2680 2667 2722 2805
* 2672 95
* 2674 2159
= 2808 2795
refl 2807
law 2810
subst 2809 95 2148 2164 2811
* 1 2159
= 2669 2813
+ 1 474
= 998 2815
spec 15 291 403
spec 2816 5 2817
refl 2668
law 2819
subst 2814 2646 2672 2818 2820
subst 2671 2807 2673 2812 2821
subst 2671 2673 2667 2806 2822
subst 2670 2668 2667 2823 2820
+ 1209 2637
+ 57 2825
+ 2664 2826
+ 2683 2642
+ 2681 2828
+ 2684 2829
= 2830 1
+ 2664 2825
+ 57 2832
+ 2684 2828
+ 2681 2834
= 2835 2692
= 2834 1
+ 2664 2637
+ 1209 2838
+ 2684 2642
+ 2683 2840
= 2841 2694
+ 2684 1
+ 1 2684
= 2843 2844
spec 15 2664 403
spec 2845 2637 2846
refl 2839
law 2848
subst 2842 2838 2665 2847 2849
+ 2684 2694
+ 2683 2843
= 2851 2852
* 291 510
+ 2854 8
+ 2854 1
+ 5 2856
= 2855 2857
all 2858
spec 34 2664 403
spec 2859 1209 2860
spec 2853 2637 2861
subst 2837 2839 2666 2850 2862
refl 2833
law 2864
subst 2836 2832 2666 2863 2865
+ 2684 2692
+ 2681 2843
= 2867 2868
spec 2859 57 2860
spec 2869 2825 2870
subst 2831 2833 2667 2866 2871
* 2646 1
+ 2637 2873
+ 2664 2874
+ 2684 2654
= 2876 2843
= 2654 1
+ 57 1209
+ 2637 2879
+ 2681 2683
+ 2642 2881
= 2882 1
+ 2637 1209
+ 57 2884
+ 2642 2683
+ 2681 2886
= 2887 2692
= 2696 2775
spec 15 2637 403
spec 2889 1209 2890
refl 2885
law 2892
subst 2888 2884 2825 2891 2893
+ 2642 2692
= 2895 2711
spec 2703 57 2704
spec 2896 1209 2897
subst 2883 2885 2826 2894 2898
= 2654 2696
= 2653 1
* 2672 1
* 2674 5
= 2903 1
+ 52 494
+ 62 762
= 2906 1
+ 57 494
+ 2681 762
= 2909 2692
refl 2908
law 2911
subst 2910 494 1209 2750 2912
+ 1 762
= 2906 2914
refl 2905
law 2916
subst 2915 52 57 2779 2917
subst 2907 2908 2879 2913 2918
spec 2797 1 2803
subst 2904 2905 2879 2919 2920
= 2653 57
refl 2873
law 2923
subst 2922 2646 2672 2818 2924
subst 2901 2902 2879 2921 2925
refl 2874
law 2927
subst 2900 2873 2879 2926 2928
subst 2878 2880 2826 2899 2929
refl 2875
law 2931
subst 2877 2874 2826 2930 2932
+ 1 2654
= 2655 2934
+ 2625 2874
refl 2936
law 2937
subst 2935 2625 2664 2744 2938
subst 2663 2875 2827 2933 2939
subst 2663 2827 2667 2872 2940
subst 2663 2667 2668 2824 2941
subst 2657 95 17 2662 2942
subst 2645 2646 109 2652 2943
mp 2640 2641 2944
intro 2945
mp 2636 403 2946
intro 2947
gen 2948
mp 98 403 2949
intro 2950
dne 2951
mp 2630 403 2952
intro 2953
gen 2954
mp 113 403 2955
intro 2956
dne 2957
intro 2958
intro 2959
gen 2960
gen 2961
gen 2962
gen 2963
mp 140 2624 2964
intro 2965
+ 291 94
+ 2967 1
= 2968 115
imp 2969 76
all 2970
imp 2971 76
+ 474 109
+ 2973 1
= 2974 2967
imp 2975 76
all 2976
imp 2977 76
+ 2967 8
= 2979 115
spec 2976 8 403
+ 2973 18
= 2982 2148
+ 2647 1
= 2982 2984
= 2982 1
+ 94 291
+ 5 2987
+ 1 2988
+ 2646 95
+ 2647 2159
= 1 2991
= 2991 1
+ 2672 2148
+ 2674 2675
= 2995 1
+ 1 2987
+ 5 2997
spec 2491 1 2492
spec 32 2987 2999
+ 291 2148
+ 5 3001
+ 474 2675
+ 17 3003
= 3004 25
= 3003 1
+ 1 2967
+ 5 2973
= 3008 8
spec 2816 94 2817
refl 3007
law 3011
subst 3009 2967 2987 3010 3012
+ 474 8
+ 5 998
= 3014 3015
+ 510 8
+ 510 1
+ 5 3018
= 3017 3019
all 3020
spec 34 291 403
spec 3021 1 3022
spec 3016 94 3023
subst 3006 3007 2997 3013 3024
refl 3002
law 3026
subst 3005 3001 2997 3025 3027
+ 2674 1
+ 17 998
= 3029 3030
+ 117 1
= 3032 2488
all 3033
spec 23 5 403
spec 3034 291 3035
spec 3031 2148 3036
subst 2996 3002 2998 3028 3037
subst 2996 2998 2989 3000 3038
+ 2672 95
+ 2674 2159
= 3041 3029
refl 3040
law 3043
subst 3042 95 2148 2164 3044
+ 1 2159
= 2991 3046
refl 2990
law 3048
subst 3047 2646 2672 2818 3049
subst 2993 3040 2994 3045 3050
subst 2993 2994 2989 3039 3051
subst 2992 2990 2989 3052 3049
+ 2987 13
+ 109 474
+ 5 17
+ 3055 3056
= 3057 1
+ 1 2672
+ 94 3059
+ 5 2674
+ 109 3061
= 3062 1
+ 94 2672
+ 1 3064
+ 109 2674
+ 5 3066
= 3067 8
+ 109 25
+ 17 110
= 3069 3070
spec 2174 5 2175
spec 3071 291 3072
refl 3065
law 3074
subst 3068 3064 2988 3073 3075
+ 109 8
+ 5 110
= 3077 3078
spec 2174 1 2175
spec 3079 2672 3080
subst 3063 3065 2989 3076 3081
+ 291 13
+ 94 3083
+ 474 3056
+ 109 3085
= 3086 110
= 3085 1
+ 1 2646
+ 5 2647
= 3090 8
refl 3089
law 3092
subst 3091 2646 2672 2818 3093
spec 3016 5 3023
subst 3088 3089 3059 3094 3095
refl 3084
law 3097
subst 3087 3083 3059 3096 3098
+ 3055 1
+ 109 998
= 3100 3101
+ 2646 1
= 3103 2171
all 3104
spec 23 94 403
spec 3105 291 3106
spec 3102 13 3107
subst 3058 3084 3060 3099 3108
subst 3058 3060 2989 3082 3109
+ 2987 8
+ 3055 18
= 3112 3100
refl 3111
law 3114
subst 3113 8 13 2451 3115
+ 1 18
= 2982 3117
refl 2979
law 3119
subst 3118 2967 2987 3010 3120
subst 2986 3111 3054 3116 3121
subst 2986 3054 2989 3110 3122
subst 2986 2989 2990 3053 3123
subst 2985 95 17 2662 3124
subst 2983 2646 109 2652 3125
mp 2980 2981 3126
intro 3127
mp 2978 403 3128
intro 3129
gen 3130
mp 98 403 3131
intro 3132
dne 3133
mp 2972 403 3134
intro 3135
gen 3136
mp 113 403 3137
intro 3138
dne 3139
intro 3140
intro 3141
gen 3142
gen 3143
gen 3144
gen 3145
mp 127 2966 3146
intro 3147
= 110 17
imp 3149 76
all 3150
imp 3151 76
= 3077 17
spec 995 8 403
+ 291 18
= 3155 1
= 3155 13
+ 291 17
= 1 3158
refl 2159
law 3160
subst 3159 2159 94 403 3161
refl 94
law 3163
subst 451 94 2159 3162 3164
+ 1 2675
+ 2159 1
+ 3158 5
= 1 3168
= 3168 1
+ 2675 1
+ 17 291
+ 3172 5
= 3173 1
+ 5 1134
spec 32 109 2999
+ 17 2646
= 3177 25
= 993 1137
spec 15 109 403
spec 3179 1 3180
refl 3078
law 3182
subst 3178 110 1134 3181 3183
+ 3172 1
+ 17 993
= 3185 3186
spec 3034 109 3035
spec 3187 1 3188
subst 3174 3078 3175 3184 3189
subst 3174 3175 3166 3176 3190
= 3168 13
spec 3179 5 3180
refl 3167
law 3194
subst 3192 2159 2675 3193 3195
subst 3170 3171 3166 3191 3196
subst 3169 3167 3166 3197 3195
+ 109 13
+ 291 3056
= 3200 1
+ 5 3158
= 3202 8
refl 3046
law 3204
subst 3203 2159 2675 3193 3205
all 3016
spec 34 109 403
spec 3207 1 3208
spec 2173 5 3209
subst 3201 3046 3166 3206 3210
= 3155 993
refl 3077
law 3213
subst 3212 8 13 2451 3214
subst 3156 3199 3166 3211 3215
subst 3156 3166 3167 3198 3216
subst 3157 2159 94 3165 3217
subst 3156 95 17 2662 3218
mp 3153 3154 3219
intro 3220
mp 997 403 3221
intro 3222
gen 3223
mp 98 403 3224
intro 3225
dne 3226
mp 3152 403 3227
intro 3228
gen 3229
mp 98 403 3230
intro 3231
dne 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
mp 108 3148 3238
intro 3239
= 2189 1
spec 88 0 403
= 2267 1
subst 3243 5 1 403 2439
mp 3241 3242 3244
intro 3245
intro 3246
gen 3247
gen 3248
mp 93 3240 3249
intro 3250
spec 82 1 403
mp 3 3252 656
intro 3253
gen 3254
mp 85 3251 3255
intro 3256
= 2187 1
spec 77 0 403
mp 3258 3259 2193
intro 3260
gen 3261
mp 80 3257 3262
intro 3263
+ 94 17
* 3265 5
= 3266 1
* 1 18
* 5 3265
= 3269 1
+ 546 57
+ 2637 2681
= 3272 1
+ 63 57
+ 130 2681
= 3275 375
spec 59 1 403
spec 58 5 3277
refl 3274
law 3279
subst 3276 57 52 3278 3280
+ 1 2681
= 3272 3282
spec 58 17 3277
refl 3271
law 3285
subst 3283 546 63 3284 3286
subst 3273 3274 70 3281 3287
* 5 95
+ 2637 52
= 3289 3290
spec 67 1 403
spec 66 17 3292
spec 3291 5 3293
subst 3270 3271 70 3288 3294
* 3265 1
* 1 3265
= 3296 3297
spec 59 18 403
spec 3298 1 3299
subst 3267 3268 70 3295 3300
gen 3301
gen 3302
gen 3303
mp 74 3264 3304
intro 3305
* 17 2419
* 17 166
+ 62 3308
= 3307 3309
imp 65 3310
all 3311
* 5 2187
+ 52 1674
= 3313 3314
ind 65
* 17 2189
= 3317 1
= 62 1
+ 52 0
+ 62 0
= 3321 225
* 17 0
= 1 3323
mul0 5
law 3325
refl 1674
law 3327
subst 3324 1674 0 3326 3328
refl 3320
law 3330
subst 3322 0 1674 3329 3331
= 1 3321
add0 52
law 3334
subst 3333 3320 52 3335 3331
subst 3319 3320 3314 3332 3336
= 3317 63
refl 3313
law 3339
subst 3338 2187 1 2193 3340
subst 3318 52 3314 3337 3341
mp 3315 3316 3342
* 94 2433
= 3344 1
* 17 9
s 18
* 94 3347
= 3348 1
+ 61 17
* 94 18
+ 3351 94
= 3352 1
+ 64 17
+ 250 130
+ 3355 94
= 3356 1
+ 63 17
+ 62 3358
+ 130 94
+ 250 3360
= 3361 251
* 94 6
= 1 3363
mulS 17 1
law 3365
refl 3308
law 3367
subst 3364 3308 3358 3366 3368
refl 3359
law 3370
subst 3362 3358 3308 3369 3371
+ 3355 1
+ 250 375
= 3373 3374
+ 723 1
+ 317 8
= 3376 3377
all 3378
spec 23 62 403
spec 3379 63 3380
spec 3375 17 3381
subst 3357 3359 3309 3372 3382
= 3352 2148
refl 3350
law 3385
subst 3384 61 64 403 3386
subst 3353 3354 3309 3383 3387
mulS 17 8
law 3389
subst 3349 3350 3309 3388 3390
= 3344 348
addS 5 1
law 3393
refl 3307
law 3395
subst 3392 2419 9 3394 3396
subst 3345 3346 3309 3391 3397
intro 3398
gen 3399
mp 3312 3343 3400
gen 3401
gen 3402
mp 68 3306 3403
intro 3404
* 5 166
* 166 5
= 3406 3407
imp 58 3408
all 3409
* 1 0
= 3411 48
ind 58
= 1674 1
= 1 659
spec 49 1 403
refl 48
law 3417
subst 3415 48 0 3416 3418
mul0 1
law 3420
subst 3414 0 48 3419 3421
mp 3412 3413 3422
* 17 6
= 3424 1
+ 52 5
+ 62 17
= 3427 1
+ 57 5
* 6 17
= 1 3430
spec 55 1 403
spec 54 5 3432
refl 3407
law 3434
subst 3431 3407 3429 3433 3435
= 3427 42
refl 3426
law 3438
subst 3437 52 57 403 3439
subst 3428 3429 3407 3436 3440
mulS 5 1
law 3442
subst 3425 3426 3407 3441 3443
intro 3444
gen 3445
mp 3410 3423 3446
gen 3447
mp 60 3405 3448
intro 3449
* 6 166
+ 3406 166
= 3451 3452
imp 54 3453
all 3454
+ 3411 0
= 1902 3456
ind 54
= 1906 1
+ 1674 0
= 1 3460
add0 3411
law 3462
refl 3456
law 3464
subst 3461 3456 3411 3463 3465
= 1 1674
refl 3411
law 3468
subst 3467 3411 0 3421 3469
subst 622 3411 3456 3466 3470
subst 3459 0 3456 3471 1910
mp 3457 3458 3472
* 141 6
= 3474 1
+ 1032 141
= 3476 1
+ 53 6
+ 62 5
+ 3479 141
= 3480 1
+ 53 5
s 3482
+ 3479 17
s 3484
= 3485 1
+ 3426 1
s 3487
+ 3427 5
s 3489
= 3490 1
+ 3426 166
+ 3427 6
= 3493 2421
= 1 3424
refl 3406
law 3496
subst 3495 3406 3426 3443 3497
refl 3492
law 3499
subst 3494 3426 3406 3498 3500
= 1 3493
addS 3426 1
law 3503
subst 3502 3492 3488 3504 3500
subst 3491 3492 3452 3501 3505
= 3485 166
+ 3479 1
+ 225 5
= 3508 3509
+ 647 1
+ 251 5
= 3511 3512
all 3513
spec 29 52 403
spec 3514 1 3515
spec 3510 5 3516
refl 3483
law 3518
subst 3507 3482 3487 3517 3519
subst 3486 3488 3452 3506 3520
addS 53 5
law 3522
subst 3481 3483 3452 3521 3523
= 3476 2425
subst 3525 51 53 403 2041
subst 3477 3478 3452 3524 3526
mulS 6 1
law 3528
subst 3475 2039 3452 3527 3529
intro 3530
gen 3531
mp 3455 3473 3532
gen 3533
mp 56 3450 3534
intro 3535
* 0 166
= 3537 0
imp 49 3538
all 3539
* 0 0
= 3541 0
ind 49
mul0 0
law 3544
mp 3542 3543 3545
* 0 6
= 3547 1
+ 48 0
+ 659 0
= 3550 1
add0 48
law 3552
subst 3551 48 0 403 3553
mulS 0 1
law 3555
subst 3548 3549 0 3554 3556
intro 3557
gen 3558
mp 3540 3546 3559
mp 50 3536 3560
intro 3561
= 95 25
= 94 17
imp 3563 3564
= 110 8
imp 3566 743
all 3567
spec 40 17 403
spec 3568 5 3569
spec 3565 1 3570
= 117 1
= 2530 1
spec 14 5 2182
subst 3573 13 8 3574 403
subst 3572 42 8 3575 2573
mp 36 3571 3576
intro 3577
gen 3578
gen 3579
gen 3580
mp 47 3562 3581
intro 3582
+ 17 166
= 3584 2419
imp 3585 37
imp 38 3586
all 3587
= 2189 2187
imp 3589 86
ind 38
subst 3243 2187 1 2193 403
subst 334 2189 1 3592 2442
intro 3593
mp 3590 3591 3594
= 2525 9
inj 25 8
law 3597
+ 94 6
= 3599 1
subst 3600 2419 9 3394 403
= 1 3599
addS 17 1
law 3603
refl 3584
law 3605
subst 3602 3584 2525 3604 3606
subst 2528 3584 9 3601 3607
mp 3596 3598 3608
mp 36 403 3609
intro 3610
intro 3611
gen 3612
mp 3588 3595 3613
gen 3614
gen 3615
mp 41 3583 3616
intro 3617
+ 94 18
= 3619 1
+ 3265 5
= 3621 1
+ 3056 1
+ 17 94
+ 3624 1
+ 17 95
= 3625 3626
spec 3034 17 3035
spec 3627 1 3628
= 3621 13
spec 2541 5 2542
refl 19
law 3632
subst 3630 18 3056 3631 3633
subst 3622 3623 31 3629 3634
= 1 3621
+ 3265 1
+ 94 25
= 3637 3638
= 3167 3077
all 3640
spec 23 17 403
spec 3641 5 3642
spec 3639 1 3643
subst 3636 19 20 3644 3633
subst 3620 19 31 3635 3645
gen 3646
gen 3647
gen 3648
mp 35 3618 3649
intro 3650
+ 17 13
+ 117 17
= 1 3653
spec 3641 1 3642
spec 3033 5 3655
refl 26
law 3657
subst 3654 26 3652 3656 3658
= 3619 95
refl 20
law 3661
subst 3660 8 13 2451 3662
subst 3620 3652 26 3659 3663
subst 3622 20 26 3664 3644
gen 3665
gen 3666
gen 3667
mp 30 3651 3668
intro 3669
+ 18 166
+ 17 2419
= 3671 3672
imp 21 3673
all 3674
+ 8 0
+ 5 2187
= 3676 3677
ind 21
+ 18 0
= 3680 1
= 18 25
= 1 2189
refl 2187
law 3684
subst 3683 2187 1 2193 3685
refl 8
law 3687
subst 3682 1 2187 3686 3688
add0 8
law 3690
subst 3681 8 3677 3689 3691
mp 3678 3679 3692
+ 3265 6
= 3694 1
s 19
s 3621
= 3697 1
s 20
s 3619
= 3700 1
+ 17 9
+ 94 3347
= 3703 95
= 1 2433
subst 3705 2419 9 3394 2498
refl 3702
law 3707
subst 3704 9 2419 3706 3708
= 1 3703
addS 17 8
law 3711
subst 3710 3702 3699 3712 3708
subst 3701 3702 3672 3709 3713
= 3697 166
refl 3696
law 3716
subst 3715 19 20 403 3717
subst 3698 3699 3672 3714 3718
addS 18 1
law 3720
subst 3695 3696 3672 3719 3721
intro 3722
gen 3723
mp 3675 3693 3724
gen 3725
gen 3726
mp 24 3670 3727
intro 3728
+ 166 5
= 2419 3730
imp 14 3731
all 3732
= 2187 2
ind 14
+ 0 5
= 1 3736
refl 2
law 3738
subst 3737 2 1 656 3739
subst 3241 1 2 3740 2193
mp 3734 3735 3741
= 3347 1
s 13
+ 6 17
= 1 3745
spec 11 1 403
spec 10 5 3747
refl 3730
law 3749
subst 3746 3730 3744 3748 3750
= 3347 166
refl 9
law 3753
subst 3752 8 13 403 3754
subst 3743 3744 3730 3751 3755
subst 2434 9 3730 3756 3394
intro 3757
gen 3758
mp 3733 3742 3759
gen 3760
mp 16 3729 3761
intro 3762
+ 6 166
s 2419
= 3764 3765
imp 10 3766
all 3767
+ 166 0
= 3769 2188
ind 10
+ 6 0
= 3772 1
subst 2373 1 2187 3686 2395
add0 166
law 3775
subst 3773 166 2188 3774 3776
mp 3770 3771 3777
+ 141 6
= 3779 1
s 7
s 2435
= 3782 1
s 9
s 3347
= 3785 166
refl 3784
law 3787
subst 3786 9 2419 3706 3788
= 3782 166
refl 3781
law 3791
subst 3790 7 9 403 3792
subst 3783 3784 3765 3789 3793
addS 6 1
law 3795
subst 3780 3781 3765 3794 3796
intro 3797
gen 3798
mp 3768 3778 3799
gen 3800
mp 12 3763 3801
intro 3802
+ 0 166
= 3804 166
imp 3 3805
all 3806
+ 0 0
= 3808 0
ind 3
add0 0
law 3811
mp 3809 3810 3812
+ 0 6
= 3814 1
s 2
s 3736
= 3817 166
refl 3816
law 3819
subst 3818 2 1 403 3820
addS 0 1
law 3822
subst 3815 3816 166 3821 3823
intro 3824
gen 3825
mp 3807 3813 3826
mp 4 3803 3827"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, ((n2 + n3) = n0)))))) :=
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
