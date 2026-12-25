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
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 0 2
= 10 4
imp 11 6
all 12
imp 13 6
v n2
v n1
+ 15 16
= 17 0
imp 14 18
+ 4 2
= 20 0
imp 21 6
all 22
imp 23 6
z
= 16 25
imp 24 26
imp 27 6
imp 19 28
imp 29 6
= 0 25
= 2 16
imp 31 32
s 25
+ 34 2
= 35 4
imp 36 6
all 37
imp 38 6
s 16
+ 40 2
= 41 4
imp 42 6
all 43
imp 44 6
* 4 2
+ 46 16
= 47 15
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
imp 39 54
imp 55 6
imp 33 56
imp 57 6
= 15 25
= 2 25
imp 59 60
imp 59 6
imp 62 32
imp 63 6
imp 61 64
imp 65 6
imp 58 66
imp 30 67
imp 9 68
all 69
all 70
all 71
all 72"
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
+ 118 17
+ 124 1
+ 103 5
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
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
+ 51 1
= 207 5
imp 208 80
all 209
imp 210 80
imp 211 188
all 212
= 7 17
imp 214 80
all 215
imp 216 80
imp 191 217
all 218
all 219
s 118
+ 221 1
v n5
s 223
= 222 224
imp 225 80
all 226
imp 227 80
* 221 5
+ 229 103
= 230 223
* 221 1
+ 232 17
= 233 223
imp 234 195
imp 231 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
s 103
+ 244 1
= 245 223
imp 246 80
all 247
imp 248 80
* 118 103
+ 250 17
= 251 223
imp 252 80
imp 249 253
imp 254 80
= 7 223
imp 256 80
all 257
imp 258 80
* 118 5
+ 260 1
= 261 223
imp 262 80
imp 259 263
imp 264 80
= 103 5
= 17 1
imp 267 80
imp 266 268
imp 269 80
imp 265 270
imp 255 271
all 272
all 273
all 274
all 275
all 276
all 277
= 17 0
= 5 103
imp 279 280
= 207 103
imp 282 80
all 283
imp 284 80
= 160 103
imp 286 80
all 287
imp 288 80
* 103 1
+ 290 17
= 291 118
imp 292 80
all 293
imp 294 80
imp 295 80
imp 289 296
imp 297 80
imp 285 298
imp 299 80
imp 281 300
imp 301 80
= 1 103
imp 279 303
= 7 103
imp 305 80
all 306
imp 307 80
+ 290 5
= 309 118
imp 310 80
all 311
imp 312 80
imp 313 80
imp 308 314
imp 315 80
imp 285 316
imp 317 80
imp 304 318
imp 319 80
imp 320 95
imp 302 321
all 322
all 323
all 324
all 325
= 5 0
= 1 17
imp 327 328
= 207 17
imp 330 80
all 331
imp 332 80
+ 67 5
= 334 103
imp 335 80
all 336
imp 337 80
imp 338 80
imp 217 339
imp 340 80
imp 333 341
imp 342 80
imp 329 343
imp 344 80
= 245 17
imp 346 80
all 347
imp 348 80
imp 349 328
imp 345 350
all 351
all 352
all 353
s 126
+ 355 1
= 356 18
imp 357 80
all 358
imp 359 80
imp 360 349
all 361
all 362
all 363
= 222 103
imp 365 80
all 366
imp 367 80
s 124
+ 369 1
= 370 126
imp 371 80
all 372
imp 373 80
imp 99 374
imp 368 375
all 376
all 377
all 378
all 379
imp 279 80
= 1 5
imp 381 382
imp 279 182
hyp
= 103 0
= 0 5
imp 386 387
= 207 118
imp 389 80
all 390
imp 391 80
* 118 1
+ 393 0
= 394 17
imp 395 80
all 396
imp 397 80
imp 398 80
imp 392 399
imp 400 80
imp 392 401
imp 402 80
imp 388 403
imp 404 80
imp 386 382
= 7 118
imp 407 80
all 408
imp 409 80
+ 393 5
= 411 17
imp 412 80
all 413
imp 414 80
imp 415 80
imp 410 416
imp 417 80
imp 392 418
imp 419 80
imp 406 420
imp 421 80
= 118 0
= 5 17
imp 423 424
= 207 223
imp 426 80
all 427
imp 428 80
= 160 223
imp 430 80
all 431
imp 432 80
* 223 1
+ 434 17
= 435 103
imp 436 80
all 437
imp 438 80
imp 439 80
imp 433 440
imp 441 80
imp 429 442
imp 443 80
imp 425 444
imp 445 80
imp 423 328
+ 434 5
= 448 103
imp 449 80
all 450
imp 451 80
imp 452 80
imp 259 453
imp 454 80
imp 429 455
imp 456 80
imp 447 457
imp 458 80
imp 459 95
imp 446 460
= 223 0
imp 462 280
v n6
= 207 464
imp 465 80
all 466
imp 467 80
= 160 464
imp 469 80
all 470
imp 471 80
* 464 1
+ 473 17
= 474 118
imp 475 80
all 476
imp 477 80
imp 478 80
imp 472 479
imp 480 80
imp 468 481
imp 482 80
imp 463 483
imp 484 80
imp 462 303
= 7 464
imp 487 80
all 488
imp 489 80
+ 473 5
= 491 118
imp 492 80
all 493
imp 494 80
imp 495 80
imp 490 496
imp 497 80
imp 468 498
imp 499 80
imp 486 500
imp 501 80
imp 502 95
imp 485 503
all 504
= 5 118
imp 279 506
= 291 223
imp 508 80
all 509
imp 510 80
imp 511 80
imp 289 512
imp 513 80
imp 285 514
imp 515 80
imp 507 516
imp 517 80
= 1 118
imp 279 519
= 309 223
imp 521 80
all 522
imp 523 80
imp 524 80
imp 308 525
imp 526 80
imp 285 527
imp 528 80
imp 520 529
imp 530 80
imp 531 95
imp 518 532
all 533
all 534
spec 325 5 385
spec 535 103 536
spec 505 1 537
spec 461 0 538
mp 422 539 385
= 0 103
= 0 1
imp 542 80
imp 211 543
spec 180 0 385
spec 544 103 545
= 245 118
imp 547 80
all 548
imp 549 80
= 207 244
imp 551 80
all 552
imp 553 80
= 207 221
imp 555 80
all 556
imp 557 80
= 222 5
imp 559 80
all 560
imp 561 80
imp 562 211
imp 558 563
imp 99 211
imp 333 565
all 566
spec 116 51 385
spec 567 159 568
spec 564 103 569
= 2 103
imp 571 80
all 572
imp 573 80
= 207 6
imp 575 80
all 576
imp 577 80
imp 88 578
spec 166 0 385
spec 579 17 580
spec 88 17 385
mp 574 581 582
mp 554 570 583
mp 550 584 385
mp 392 546 585
refl 103
law 587
subst 519 103 0 385 588
mp 541 586 589
intro 590
dne 591
intro 592
mp 388 385 593
mp 392 385 385
* 103 51
+ 596 0
= 597 5
spec 396 51 385
* 118 51
+ 600 0
= 601 1
refl 5
law 603
subst 328 5 103 385 604
+ 103 0
add0 103
law 607
+ 1 0
= 601 609
spec 53 103 385
refl 597
law 612
subst 610 596 103 611 613
subst 602 606 103 608 614
subst 602 103 5 605 615
mp 598 599 616
intro 617
mp 398 595 618
intro 619
intro 620
mp 402 594 621
intro 622
mp 405 540 623
intro 624
+ 0 5
+ 0 17
= 627 1
= 104 118
imp 629 80
all 630
imp 631 80
= 18 103
imp 632 633
imp 123 327
imp 635 80
imp 634 636
mp 634 385 385
intro 638
intro 639
mp 637 385 640
intro 641
dne 642
= 104 244
imp 644 80
all 645
imp 646 80
= 119 221
imp 648 80
all 649
imp 650 80
= 119 5
imp 652 80
all 653
imp 654 80
imp 562 655
imp 651 656
+ 223 1
= 658 17
imp 659 80
all 660
imp 661 80
= 658 5
imp 663 80
all 664
imp 665 80
imp 99 666
imp 662 667
all 668
spec 116 17 385
spec 669 159 670
spec 657 103 671
spec 93 17 385
mp 647 672 673
mp 550 674 385
mp 632 643 675
= 627 42
refl 17
law 678
subst 303 17 0 385 679
refl 626
law 681
subst 677 0 17 680 682
subst 628 18 103 676 683
= 1 627
spec 3 5 385
subst 685 626 5 686 682
subst 267 626 103 684 687
mp 280 625 688
intro 689
mp 384 385 690
= 160 118
imp 692 80
all 693
imp 694 80
imp 249 328
imp 459 696
imp 327 303
= 334 118
imp 699 80
all 700
imp 701 80
imp 702 80
imp 217 703
imp 704 80
imp 333 705
imp 706 80
imp 698 707
imp 708 80
= 222 17
imp 710 80
all 711
imp 712 80
imp 713 303
imp 709 714
all 715
spec 353 5 385
spec 716 103 717
spec 697 1 718
mp 422 719 385
+ 17 103
s 721
+ 722 1
+ 118 103
= 723 724
imp 725 80
all 726
imp 727 80
+ 223 5
= 356 729
imp 730 80
all 731
imp 732 80
imp 733 249
+ 118 5
s 735
+ 736 1
= 737 18
imp 738 80
all 739
imp 740 80
imp 741 713
all 742
spec 363 5 385
spec 743 103 744
spec 734 17 745
+ 223 118
= 7 747
imp 748 80
all 749
imp 750 80
+ 5 17
= 118 1
+ 1 103
= 104 754
spec 15 17 385
spec 755 5 756
+ 103 17
= 1 758
refl 18
law 760
subst 759 18 103 676 761
subst 753 18 752 757 762
+ 224 1
= 764 5
imp 765 80
all 766
imp 767 80
= 1 724
+ 1 118
= 119 770
spec 15 103 385
spec 771 17 772
refl 758
law 774
subst 769 758 721 773 775
+ 118 223
= 7 777
imp 778 80
all 779
imp 780 80
+ 0 103
spec 3 103 385
= 119 118
imp 784 80
all 785
imp 786 80
+ 0 223
s 788
+ 789 1
= 790 735
imp 791 80
all 792
imp 793 80
imp 666 794
imp 392 795
s 627
+ 797 1
= 798 729
imp 799 80
all 800
imp 801 80
imp 99 802
imp 429 803
all 804
= 798 126
imp 806 80
all 807
imp 808 80
imp 99 809
imp 285 810
all 811
all 812
spec 379 0 385
spec 813 17 814
spec 805 103 815
spec 796 103 816
= 0 17
imp 818 80
imp 543 211
imp 88 820
spec 201 0 385
spec 821 17 822
mp 574 823 582
refl 0
law 825
subst 182 0 17 385 826
mp 279 385 827
intro 828
mp 819 824 829
mp 285 817 830
spec 83 103 385
mp 787 831 832
subst 781 782 103 783 833
subst 768 721 758 776 834
subst 751 103 752 763 835
mp 728 746 836
mp 695 720 837
intro 838
mp 383 691 839
intro 840
intro 841
intro 842
intro 843
gen 844
gen 845
gen 846
gen 847
intro 848
+ 221 17
+ 850 1
= 851 126
imp 852 80
all 853
imp 854 80
= 370 850
imp 856 80
all 857
imp 858 80
+ 223 103
s 860
+ 861 1
+ 224 103
= 862 863
imp 864 80
all 865
imp 866 80
+ 863 1
= 868 5
imp 869 80
all 870
imp 871 80
= 862 5
imp 873 80
all 874
imp 875 80
imp 872 876
imp 867 877
+ 464 118
s 879
+ 880 1
= 881 17
imp 882 80
all 883
imp 884 80
= 881 5
imp 886 80
all 887
imp 888 80
imp 99 889
imp 885 890
all 891
+ 244 5
spec 116 355 385
spec 892 893 894
spec 878 25 895
= 355 893
= 369 1
imp 898 876
spec 101 355 385
spec 899 893 900
= 1 850
s 119
= 222 903
spec 11 103 385
spec 904 5 905
refl 893
law 907
subst 902 893 355 906 908
mp 897 901 909
mp 859 896 910
= 764 118
imp 912 80
all 913
imp 914 80
= 868 735
imp 916 80
all 917
imp 918 80
imp 112 919
imp 915 920
s 464
+ 922 1
= 923 223
imp 924 80
all 925
imp 926 80
+ 922 17
+ 928 1
= 929 729
imp 930 80
all 931
imp 932 80
imp 99 933
imp 927 934
all 935
v n7
s 937
+ 938 1
= 939 103
imp 940 80
all 941
imp 942 80
+ 938 17
+ 944 1
= 945 126
imp 946 80
all 947
imp 948 80
imp 99 949
imp 943 950
all 951
all 952
spec 135 244 385
spec 953 17 954
spec 936 5 955
spec 921 1 956
mp 368 957 385
mp 99 958 385
mp 855 911 959
intro 960
intro 961
gen 962
gen 963
gen 964
gen 965
mp 380 849 966
intro 967
+ 893 1
= 969 18
imp 970 80
all 971
imp 972 80
+ 221 5
+ 974 1
= 975 126
imp 976 80
all 977
imp 978 80
imp 979 368
+ 224 5
+ 981 1
= 982 18
imp 983 80
all 984
imp 985 80
= 764 17
imp 987 80
all 988
imp 989 80
imp 986 990
all 991
spec 157 159 385
spec 992 5 993
spec 980 1 994
= 969 355
imp 996 80
all 997
imp 998 80
= 851 369
imp 1000 80
all 1001
imp 1002 80
= 370 5
imp 1004 80
all 1005
imp 1006 80
= 851 5
imp 1008 80
all 1009
imp 1010 80
imp 1007 1011
imp 1003 1012
= 868 17
imp 1014 80
all 1015
imp 1016 80
imp 99 872
imp 1017 1018
all 1019
s 25
spec 116 160 385
spec 1020 1021 1022
spec 1013 8 1023
= 160 1021
= 893 1
imp 1026 1011
spec 101 160 385
spec 1027 1021 1028
s 104
= 245 1030
spec 11 17 385
spec 1031 1 1032
mp 1025 1029 1033
mp 999 1024 1034
mp 360 1035 385
mp 973 995 1036
intro 1037
gen 1038
gen 1039
gen 1040
mp 364 968 1041
intro 1042
= 17 17
imp 327 1044
+ 67 103
= 1046 103
imp 1047 80
all 1048
imp 1049 80
imp 1050 80
imp 349 1051
imp 1052 80
imp 333 1053
imp 1054 80
imp 1045 1055
imp 1056 80
imp 386 506
+ 393 17
= 1059 223
imp 1060 80
all 1061
imp 1062 80
imp 1063 80
imp 695 1064
imp 1065 80
imp 392 1066
imp 1067 80
imp 1058 1068
imp 1069 80
imp 386 519
= 411 223
imp 1072 80
all 1073
imp 1074 80
imp 1075 80
imp 410 1076
imp 1077 80
imp 392 1078
imp 1079 80
imp 1071 1080
imp 1081 80
imp 1082 95
imp 1070 1083
all 1084
= 5 223
imp 279 1086
= 291 464
imp 1088 80
all 1089
imp 1090 80
imp 1091 80
imp 289 1092
imp 1093 80
imp 285 1094
imp 1095 80
imp 1087 1096
imp 1097 80
= 1 223
imp 279 1099
= 309 464
imp 1101 80
all 1102
imp 1103 80
imp 1104 80
imp 308 1105
imp 1106 80
imp 285 1107
imp 1108 80
imp 1100 1109
imp 1110 80
imp 1111 95
imp 1098 1112
all 1113
all 1114
spec 325 17 385
spec 1115 5 1116
spec 1085 1 1117
spec 322 17 1118
mp 345 1119 385
intro 679
mp 1045 385 1121
mp 349 385 385
* 5 0
+ 1124 17
= 1125 17
spec 1048 0 385
* 17 0
+ 1128 103
= 1129 1
spec 3 17 385
= 1129 754
mul0 5
law 1133
refl 1125
law 1135
subst 1132 1124 0 1134 1136
subst 1130 627 17 1131 1137
mp 1126 1127 1138
intro 1139
mp 1050 1123 1140
intro 1141
intro 1142
mp 1054 1122 1143
intro 1144
mp 1057 1120 1145
intro 1146
intro 1147
gen 1148
gen 1149
gen 1150
mp 354 1043 1151
intro 1152
imp 550 293
imp 1154 80
= 103 17
imp 249 1061
imp 1157 80
imp 1156 80
imp 95 1159
= 222 223
imp 1161 80
all 1162
imp 1163 80
+ 260 103
= 1165 223
imp 1166 80
imp 1164 1167
imp 1168 80
= 764 464
imp 1170 80
all 1171
imp 1172 80
* 223 17
+ 1174 118
= 1175 464
imp 1176 80
imp 1173 1177
imp 1178 80
* 223 5
+ 1180 1
= 1181 464
imp 1182 80
imp 490 1183
imp 1184 80
imp 753 80
imp 37 1186
imp 1187 80
imp 1185 1188
imp 1179 1189
= 923 937
imp 1191 80
all 1192
imp 1193 80
* 464 103
+ 1195 223
= 1196 937
imp 1197 80
imp 1194 1198
imp 1199 80
= 7 937
imp 1201 80
all 1202
imp 1203 80
* 464 5
+ 1205 1
= 1206 937
imp 1207 80
imp 1204 1208
imp 1209 80
= 223 1
imp 1211 80
imp 266 1212
imp 1213 80
imp 1210 1214
imp 1200 1215
all 1216
v n8
= 245 1218
imp 1219 80
all 1220
imp 1221 80
* 937 118
+ 1223 17
= 1224 1218
imp 1225 80
imp 1222 1226
imp 1227 80
= 7 1218
imp 1229 80
all 1230
imp 1231 80
* 937 5
+ 1233 1
= 1234 1218
imp 1235 80
imp 1232 1236
imp 1237 80
= 118 5
imp 1239 268
imp 1240 80
imp 1238 1241
imp 1228 1242
all 1243
all 1244
v n9
= 245 1246
imp 1247 80
all 1248
imp 1249 80
* 1218 103
+ 1251 17
= 1252 1246
imp 1253 80
imp 1250 1254
imp 1255 80
= 7 1246
imp 1257 80
all 1258
imp 1259 80
* 1218 5
+ 1261 1
= 1262 1246
imp 1263 80
imp 1260 1264
imp 1265 80
imp 1266 270
imp 1256 1267
all 1268
all 1269
all 1270
v n10
= 251 1272
imp 1273 80
imp 249 1274
imp 1275 80
= 261 1272
imp 1277 80
imp 259 1278
imp 1279 80
imp 1280 270
imp 1276 1281
all 1282
all 1283
all 1284
all 1285
spec 277 223 385
spec 1286 118 1287
spec 1271 5 1288
spec 1245 103 1289
spec 1217 1 1290
spec 1190 17 1291
mp 1169 1292 385
mp 1158 1293 385
mp 1156 385 385
intro 1295
intro 1296
mp 1160 1294 1297
intro 1298
dne 1299
intro 1300
mp 249 385 385
mp 1060 1302 385
intro 1303
mp 1158 1301 1304
mp 1156 385 1305
intro 1306
gen 1307
mp 1062 385 1308
intro 1309
dne 1310
intro 1311
mp 1063 385 385
intro 1313
intro 1314
mp 1065 385 1315
intro 1316
dne 1317
mp 1063 1312 1318
intro 1319
mp 695 385 385
intro 1321
intro 1322
mp 1065 385 1323
intro 1324
dne 1325
mp 695 1320 1326
intro 1327
mp 1067 385 385
intro 1329
intro 1330
mp 1069 385 1331
intro 1332
dne 1333
imp 541 80
= 2 118
imp 1336 80
all 1337
imp 1338 80
spec 821 103 822
spec 88 103 385
mp 1339 1340 1341
subst 182 0 103 385 826
mp 386 385 1343
intro 1344
mp 1335 1342 1345
mp 392 1334 1346
mp 1066 1328 1347
intro 1348
mp 550 385 385
mp 292 1350 385
intro 1351
mp 1155 1349 1352
mp 37 385 1353
intro 1354
gen 1355
mp 294 385 1356
intro 1357
dne 1358
intro 1359
mp 295 385 385
intro 1361
intro 1362
mp 297 385 1363
intro 1364
dne 1365
mp 295 1360 1366
intro 1367
mp 289 385 385
intro 1369
intro 1370
mp 297 385 1371
intro 1372
dne 1373
mp 289 1368 1374
intro 1375
mp 299 385 385
intro 1377
intro 1378
mp 301 385 1379
intro 1380
dne 1381
mp 285 1382 830
mp 298 1376 1383
mp 95 385 1384
intro 1385
mp 304 385 385
intro 1387
intro 1388
mp 319 385 1389
intro 1390
dne 1391
mp 279 1392 385
refl 1
law 1394
subst 382 1 103 1393 1395
mp 281 385 385
intro 1397
intro 1398
mp 301 385 1399
intro 1400
dne 1401
mp 279 1402 385
subst 267 103 1 1396 1403
mp 95 385 1404
intro 1405
mp 381 1386 1406
intro 1407
dne 1408
intro 1409
intro 1410
gen 1411
gen 1412
gen 1413
gen 1414
mp 326 1153 1415
intro 1416
= 223 184
imp 1418 80
all 1419
spec 212 118 385
spec 564 118 569
mp 554 1422 583
intro 1302
intro 1424
mp 254 385 1425
intro 1426
dne 1427
mp 249 1423 1428
mp 429 1421 1429
= 118 17
imp 266 80
imp 1431 1432
imp 1433 80
= 222 6
imp 1435 80
all 1436
imp 1437 80
* 184 118
+ 1439 103
= 1440 464
imp 1441 80
imp 1438 1442
imp 1443 80
* 184 17
+ 1445 5
= 1446 464
imp 1447 80
imp 164 1448
imp 1449 80
= 104 223
imp 1451 80
all 1452
imp 1453 80
= 658 103
imp 1455 80
all 1456
imp 1457 80
+ 464 1
= 1459 5
imp 1460 80
all 1461
imp 1462 80
= 8 464
imp 1464 80
all 1465
imp 1466 80
imp 1467 1211
imp 1463 1468
spec 205 118 385
spec 1469 17 1470
= 245 159
imp 1472 80
all 1473
imp 1474 80
* 6 103
+ 1476 17
= 1477 937
+ 55 118
= 1479 937
= 8 118
imp 1481 80
all 1482
imp 1483 80
imp 1480 1484
imp 1478 1485
imp 1475 1486
= 222 244
imp 1488 80
all 1489
imp 1490 80
* 159 5
+ 1492 103
= 1493 1218
* 159 1
+ 1495 223
= 1496 1218
imp 1497 195
imp 1494 1498
imp 1491 1499
all 1500
= 764 221
imp 1502 80
all 1503
imp 1504 80
* 244 5
+ 1506 118
= 1507 1246
* 244 1
+ 1509 17
= 1510 1246
imp 1511 195
imp 1508 1512
imp 1505 1513
all 1514
all 1515
= 230 1272
= 233 1272
imp 1518 195
imp 1517 1519
imp 228 1520
all 1521
all 1522
all 1523
v n11
= 230 1525
= 233 1525
imp 1527 195
imp 1526 1528
imp 228 1529
all 1530
all 1531
all 1532
all 1533
spec 242 464 385
spec 1534 1 1535
spec 1524 5 1536
spec 1516 103 1537
spec 1501 17 1538
spec 1487 118 1539
mp 164 1540 385
mp 1447 1541 385
mp 1441 1542 385
mp 1458 1471 1543
= 764 159
imp 1545 80
all 1546
imp 1547 80
* 6 223
+ 1549 118
= 1550 937
+ 55 17
= 1552 937
imp 1553 1467
imp 1551 1554
imp 1548 1555
= 923 244
imp 1557 80
all 1558
imp 1559 80
+ 1492 223
= 1561 1218
+ 1495 103
= 1563 1218
imp 1564 195
imp 1562 1565
imp 1560 1566
all 1567
= 939 221
imp 1569 80
all 1570
imp 1571 80
+ 1506 464
= 1573 1246
imp 1574 1512
imp 1572 1575
all 1576
all 1577
spec 1524 103 1536
spec 1578 5 1579
spec 1568 118 1580
spec 1556 17 1581
mp 1438 1582 385
mp 1441 1583 385
mp 1447 1584 385
mp 1454 1544 1585
mp 1431 385 1586
+ 1439 5
= 1440 1588
= 770 42
imp 1590 1431
+ 1 223
= 1592 13
= 223 5
imp 1593 1594
all 1595
spec 46 103 385
spec 1596 5 1597
spec 1591 1439 1598
= 1550 1
= 937 1
= 1477 1552
refl 118
law 1603
subst 1099 118 17 1586 1604
refl 1446
law 1606
subst 1602 17 118 1605 1607
= 1 1477
subst 1609 1446 464 385 1607
subst 1601 1446 1588 1608 1610
subst 1600 464 1588 1611 385
mp 1589 1599 1612
mp 266 1587 1613
intro 1614
intro 1615
mp 1447 385 385
intro 1617
intro 1618
mp 1449 385 1619
intro 1620
dne 1621
mp 1447 1616 1622
intro 1623
mp 164 385 385
intro 1625
intro 1626
mp 1449 385 1627
intro 1628
dne 1629
mp 164 1624 1630
intro 1631
= 245 5
imp 1633 80
all 1634
imp 1635 80
* 1 103
+ 1637 17
= 1638 937
imp 1639 80
imp 1636 1640
imp 1641 80
subst 1642 223 184 385 385
mp 1450 1632 1643
intro 1644
mp 1441 385 385
intro 1646
intro 1647
mp 1443 385 1648
intro 1649
dne 1650
mp 1441 1645 1651
intro 1652
mp 1438 385 385
intro 1654
intro 1655
mp 1443 385 1656
intro 1657
dne 1658
mp 1438 1653 1659
intro 1660
* 1 223
+ 1662 118
= 1663 937
imp 1664 80
imp 768 1665
imp 1666 80
subst 1667 223 184 385 385
mp 1444 1661 1668
mp 1434 385 1669
intro 1670
gen 1671
mp 1420 1430 1672
intro 1673
dne 1674
intro 1675
intro 1676
gen 1677
gen 1678
gen 1679
gen 1680
gen 1681
gen 1682
mp 278 1417 1683
intro 1684
* 224 17
+ 1686 118
s 1687
+ 1688 1
= 1689 1687
imp 1690 80
all 1691
imp 1692 80
spec 172 230 385
* 224 5
+ 1695 103
+ 1696 1
= 1697 1687
imp 1698 80
all 1699
imp 1700 80
= 1689 1696
imp 1702 80
all 1703
imp 1704 80
* 922 103
+ 1706 223
s 1707
+ 1708 1
* 922 17
+ 1710 118
= 1709 1711
imp 1712 80
all 1713
imp 1714 80
+ 1711 1
= 1716 5
imp 1717 80
all 1718
imp 1719 80
= 1709 5
imp 1721 80
all 1722
imp 1723 80
imp 1720 1724
imp 1715 1725
* 938 118
+ 1727 464
s 1728
+ 1729 1
= 1730 17
imp 1731 80
all 1732
imp 1733 80
= 1730 5
imp 1735 80
all 1736
imp 1737 80
imp 99 1738
imp 1734 1739
all 1740
s 230
spec 116 1742 385
spec 1741 233 1743
spec 1726 230 1744
+ 1686 224
+ 1746 1
= 1747 1696
imp 1748 80
all 1749
imp 1750 80
= 1689 1746
imp 1752 80
all 1753
imp 1754 80
+ 1706 922
= 1709 1756
imp 1757 80
all 1758
imp 1759 80
+ 1756 1
= 1761 5
imp 1762 80
all 1763
imp 1764 80
imp 1765 1724
imp 1760 1766
+ 229 221
spec 1741 1768 1743
spec 1767 233 1769
+ 1686 221
+ 1771 1
= 1772 1746
imp 1773 80
all 1774
imp 1775 80
= 1689 1771
imp 1777 80
all 1778
imp 1779 80
+ 1706 224
= 1709 1781
imp 1782 80
all 1783
imp 1784 80
+ 1781 1
= 1786 5
imp 1787 80
all 1788
imp 1789 80
imp 1790 1724
imp 1785 1791
+ 229 244
spec 1741 1793 1743
spec 1792 1768 1794
= 1742 1793
= 1688 1
imp 1797 1724
spec 101 1742 385
spec 1798 1793 1799
= 1 1771
addS 229 103
law 1802
refl 1793
law 1804
subst 1801 1793 1742 1803 1805
mp 1796 1800 1806
mp 1780 1795 1807
+ 1686 1
= 1809 1686
imp 1810 80
all 1811
imp 1812 80
+ 1706 1
= 1814 1706
imp 1815 80
all 1816
imp 1817 80
+ 1706 5
= 1786 1819
imp 1820 80
all 1821
imp 1822 80
imp 768 1823
imp 1818 1824
+ 1727 1
= 1826 1727
imp 1827 80
all 1828
imp 1829 80
+ 1727 17
+ 1831 1
+ 1727 5
= 1832 1833
imp 1834 80
all 1835
imp 1836 80
imp 99 1837
imp 1830 1838
all 1839
s 1218
* 1841 223
+ 1842 1
= 1843 103
imp 1844 80
all 1845
imp 1846 80
+ 1842 17
+ 1848 1
= 1849 126
imp 1850 80
all 1851
imp 1852 80
imp 99 1853
imp 1847 1854
all 1855
all 1856
spec 135 229 385
spec 1857 229 1858
spec 1840 244 1859
spec 1825 221 1860
spec 83 229 385
mp 1813 1861 1862
mp 228 1863 385
mp 1776 1808 1864
mp 1755 1770 1865
+ 1695 1
= 1867 1696
imp 1868 80
all 1869
imp 1870 80
= 1747 1695
imp 1872 80
all 1873
imp 1874 80
= 1761 1710
imp 1876 80
all 1877
imp 1878 80
+ 1710 1
= 1880 5
imp 1881 80
all 1882
imp 1883 80
imp 1884 1765
imp 1879 1885
+ 1727 938
+ 1887 1
= 1888 17
imp 1889 80
all 1890
imp 1891 80
= 1888 5
imp 1893 80
all 1894
imp 1895 80
imp 99 1896
imp 1892 1897
all 1898
spec 116 1768 385
spec 1899 232 1900
spec 1886 233 1901
* 224 159
+ 1903 1
= 1904 1695
imp 1905 80
all 1906
imp 1907 80
= 1747 1903
imp 1909 80
all 1910
imp 1911 80
* 922 244
= 1761 1913
imp 1914 80
all 1915
imp 1916 80
+ 1913 1
= 1918 5
imp 1919 80
all 1920
imp 1921 80
imp 1922 1765
imp 1917 1923
* 221 6
spec 1899 1925 1900
spec 1924 232 1926
= 1768 1925
= 1746 1
imp 1929 1765
spec 101 1768 385
spec 1930 1925 1931
= 1 1903
mulS 221 5
law 1934
refl 1925
law 1936
subst 1933 1925 1768 1935 1937
mp 1928 1932 1938
mp 1912 1927 1939
= 764 224
imp 1941 80
all 1942
imp 1943 80
= 923 922
imp 1945 80
all 1946
imp 1947 80
* 922 5
= 1918 1949
imp 1950 80
all 1951
imp 1952 80
imp 1636 1953
imp 1948 1954
= 939 938
imp 1956 80
all 1957
imp 1958 80
* 938 17
+ 1960 1
* 938 5
= 1961 1962
imp 1963 80
all 1964
imp 1965 80
imp 99 1966
imp 1959 1967
all 1968
+ 1841 1
= 1970 103
imp 1971 80
all 1972
imp 1973 80
* 1841 17
+ 1975 1
= 1976 139
imp 1977 80
all 1978
imp 1979 80
imp 99 1980
imp 1974 1981
all 1982
all 1983
spec 148 221 385
spec 1984 221 1985
spec 1969 6 1986
spec 1955 1 1987
spec 83 221 385
mp 1944 1988 1989
mp 177 1990 385
mp 1908 1940 1991
mp 1875 1902 1992
= 233 233
spec 1869 17 385
refl 233
law 1996
mp 1994 1995 1997
intro 1998
mp 1871 1993 1999
mp 1751 1866 2000
mp 1705 1745 2001
= 233 230
= 1696 1
imp 2004 1720
spec 101 233 385
spec 2005 230 2006
= 1 1687
refl 230
law 2009
subst 2008 230 223 385 2010
subst 2004 223 230 2011 385
mp 2003 2007 2012
mp 1701 2002 2013
mp 1693 1694 2014
intro 2015
imp 195 80
spec 219 1 385
spec 218 5 2018
mp 2017 2019 385
mp 177 2016 2020
intro 2021
dne 2022
intro 2023
intro 2024
intro 2025
gen 2026
gen 2027
gen 2028
gen 2029
gen 2030
gen 2031
mp 243 1685 2032
intro 2033
imp 382 80
spec 201 1 385
spec 200 5 2036
imp 112 80
= 8 103
imp 2039 80
all 2040
imp 2041 80
imp 2038 2042
spec 197 5 385
spec 2043 1 2044
mp 191 2045 385
mp 195 2037 2046
imp 267 112
spec 101 5 385
spec 2048 1 2049
subst 382 1 5 385 1395
mp 95 2050 2051
mp 99 385 2052
intro 2053
mp 2035 2047 2054
intro 2055
gen 2056
gen 2057
mp 220 2034 2058
intro 2059
spec 189 1 385
spec 544 1 545
mp 211 2062 385
subst 382 1 0 385 1395
mp 542 2063 2064
intro 2065
mp 183 2061 2066
intro 2067
gen 2068
mp 213 2060 2069
intro 2070
= 160 17
imp 2072 80
all 2073
imp 2074 80
spec 172 5 385
imp 99 1636
imp 349 2077
imp 99 562
imp 713 2079
all 2080
spec 116 6 385
spec 2081 1 2082
spec 2078 5 2083
imp 268 1636
imp 112 2085
spec 201 5 385
spec 2086 1 2087
mp 99 2088 385
mp 178 2089 385
mp 177 2084 2090
mp 195 2091 385
mp 2075 2076 2092
intro 2093
dne 2094
intro 2095
intro 2096
gen 2097
gen 2098
mp 206 2071 2099
intro 2100
mp 183 2061 385
spec 366 1 385
= 974 1
= 1 124
refl 126
law 2106
subst 2105 126 17 385 2107
subst 303 17 126 2108 679
= 974 119
subst 328 5 184 385 604
+ 51 754
+ 103 184
+ 118 6
= 1 2114
= 2114 1
+ 103 207
+ 51 5
+ 118 2118
= 2119 1
+ 51 104
+ 51 735
= 2122 207
spec 771 1 772
refl 2121
law 2125
subst 2123 104 754 2124 2126
+ 118 207
+ 51 119
= 2128 2129
+ 223 8
+ 5 658
= 2131 2132
all 2133
spec 34 103 385
spec 2134 51 2135
spec 2130 1 2136
subst 2120 2121 2112 2127 2137
= 2114 119
= 6 1
+ 1 51
spec 15 1 385
spec 14 51 2142
+ 5 51
= 1 2144
= 2144 1
s 609
+ 5 0
s 2148
= 2149 184
add0 1
law 2151
refl 2147
law 2153
subst 2150 609 1 2152 2154
addS 1 0
law 2156
subst 2146 2147 184 2155 2157
refl 2141
law 2159
subst 2145 2141 184 2158 2160
subst 2140 2141 207 2143 2161
refl 2113
law 2163
subst 2139 184 207 2162 2164
subst 2116 2117 2112 2138 2165
subst 2115 2113 2112 2166 2164
+ 51 103
+ 2168 1
+ 51 118
+ 2170 5
= 2171 1
+ 2170 1
= 2173 2129
+ 2118 1
+ 51 8
= 2175 2176
all 2177
spec 23 51 385
spec 2178 103 2179
spec 2174 1 2180
subst 2172 2121 2112 2127 2181
= 974 13
= 221 1
+ 103 51
spec 771 51 772
+ 118 51
= 1 2187
= 2187 1
s 606
+ 118 0
s 2191
= 2192 184
refl 2190
law 2194
subst 2193 606 103 608 2195
addS 103 0
law 2197
subst 2189 2190 244 2196 2198
refl 2185
law 2200
subst 2188 2185 244 2199 2201
subst 2184 2185 2168 2186 2202
refl 245
law 2204
subst 2183 244 2168 2203 2205
subst 2104 2169 2112 2182 2206
subst 2104 2112 2113 2167 2207
subst 2110 184 5 2111 2208
subst 2104 126 17 2109 2209
mp 346 2103 2210
intro 2211
mp 368 385 2212
intro 2213
gen 2214
mp 187 2102 2215
intro 2216
dne 2217
mp 349 385 2218
intro 2219
= 103 1
= 103 104
= 1 606
+ 17 0
add0 17
law 2225
refl 2224
law 2227
subst 2223 2224 17 2226 2228
subst 2222 0 1 2064 2229
subst 2221 25 5 385 2230
mp 37 385 2231
intro 2232
dne 2233
mp 349 385 2234
intro 2235
mp 183 2220 2236
intro 2237
dne 2238
mp 349 385 2239
intro 2240
gen 2241
mp 98 385 2242
intro 2243
dne 2244
intro 2245
intro 2246
gen 2247
gen 2248
mp 202 2101 2249
intro 2250
imp 177 80
= 8 159
imp 2253 80
all 2254
imp 2255 80
imp 2252 2256
all 2257
imp 197 2258
all 2259
imp 88 80
= 8 0
imp 2262 80
all 2263
imp 2264 80
imp 2261 2265
all 2266
ind 197
spec 88 1 385
mp 88 385 2269
intro 2270
dne 2271
intro 2272
gen 2273
mp 2267 2268 2274
= 25 244
imp 2276 80
all 2277
imp 2278 80
= 8 221
imp 2280 80
all 2281
imp 2282 80
spec 166 1 385
spec 165 17 2284
imp 655 80
imp 2286 1484
spec 2287 1 385
imp 655 1438
spec 166 17 385
spec 2289 1 2290
mp 112 2291 385
subst 562 184 5 2111 2292
mp 349 385 2293
intro 2294
mp 2038 2288 2295
mp 2042 2285 2296
subst 2283 184 5 2111 2297
mp 2279 385 2298
intro 2299
gen 2300
mp 187 2102 2301
intro 2302
dne 2303
mp 2256 385 2304
intro 2305
= 8 244
imp 2307 80
all 2308
imp 2309 80
spec 88 6 385
subst 2310 0 1 2064 2311
mp 2256 385 2312
intro 2313
mp 183 2306 2314
intro 2315
dne 2316
intro 2317
gen 2318
intro 2319
gen 2320
mp 2260 2275 2321
mp 198 2251 2322
intro 2323
= 184 0
imp 2325 80
= 6 184
imp 2327 80
all 2328
imp 2329 80
imp 2326 2330
imp 189 2331
all 2332
= 0 0
imp 2334 80
= 0 184
imp 2336 80
all 2337
imp 2338 80
imp 2335 2339
ind 189
mp 2334 385 826
intro 2342
dne 2343
intro 2344
mp 2340 2341 2345
= 184 184
spec 2328 1 385
refl 184
law 2349
mp 2347 2348 2350
intro 2351
intro 2352
intro 2353
gen 2354
mp 2333 2346 2355
mp 190 2324 2356
intro 2357
mp 177 2084 385
spec 101 1 385
spec 100 5 2360
subst 328 5 1 385 604
mp 382 2361 2362
mp 195 2359 2363
mp 2075 2076 2364
intro 2365
intro 2366
gen 2367
gen 2368
mp 181 2358 2369
intro 2370
nz 1
law 2372
+ 5 184
= 2374 2148
+ 1 6
= 2376 609
= 6 0
imp 2377 2378
+ 1 159
= 2380 13
= 159 5
imp 2381 2382
all 2383
spec 46 184 385
spec 2384 0 2385
spec 2379 5 2386
+ 17 6
= 2388 1
+ 159 5
= 2390 1
= 1 2224
add0 5
law 2393
refl 2148
law 2395
subst 2392 2148 5 2394 2396
subst 2391 5 2148 2397 385
+ 51 13
= 1 2390
+ 51 17
+ 2401 5
= 2402 1
+ 51 18
= 2404 207
= 25 42
spec 15 5 385
spec 2406 1 2407
refl 2176
law 2409
subst 2405 8 13 2408 2410
+ 2401 1
+ 51 25
= 2412 2413
spec 2178 5 2179
spec 2414 1 2415
subst 2403 2176 2399 2411 2416
= 2390 13
= 159 1
spec 2406 51 2407
+ 17 51
= 1 2421
= 2421 1
s 2224
= 2424 184
refl 2149
law 2426
subst 2425 2148 5 2394 2427
addS 5 0
law 2429
subst 2423 2149 6 2428 2430
refl 2144
law 2432
subst 2422 2144 6 2431 2433
subst 2419 2144 2118 2420 2434
refl 7
law 2436
subst 2418 6 2118 2435 2437
subst 2391 2175 2399 2417 2438
subst 2400 7 2399 2439 2437
+ 5 207
+ 17 2118
= 2442 1
+ 17 207
= 2444 2413
+ 103 8
+ 5 104
= 2446 2447
all 2448
spec 34 5 385
spec 2449 51 2450
spec 2445 1 2451
subst 2443 2176 2399 2411 2452
= 2388 25
refl 2374
law 2455
subst 2454 184 207 2162 2456
subst 2389 2441 2399 2453 2457
subst 2389 2399 7 2440 2458
subst 2389 7 2148 2398 2459
mp 2375 2387 2460
mp 2325 2373 2461
mp 80 385 2462
intro 2463
gen 2464
mp 170 385 2465
intro 2466
dne 2467
intro 2468
gen 2469
mp 173 2371 2470
intro 2471
spec 1473 1 385
= 893 184
= 1 126
refl 25
law 2476
subst 2475 25 5 385 2477
subst 328 5 25 2478 604
+ 51 42
= 1 355
= 355 1
+ 42 51
+ 5 103
+ 2484 51
= 2485 1
+ 1 2401
= 2441 2176
spec 34 1 385
spec 33 51 2489
spec 2488 17 2490
+ 1 2421
+ 5 2185
= 2493 8
spec 755 51 756
refl 2492
law 2496
subst 2494 2421 2401 2495 2497
+ 2484 1
= 2499 2447
spec 23 1 385
spec 22 17 2501
spec 2500 51 2502
subst 2486 2492 2487 2498 2503
subst 2486 2487 2480 2491 2504
s 42
= 1 2485
+ 42 0
s 2508
+ 2484 0
s 2510
= 2511 184
add0 42
law 2513
refl 2509
law 2515
subst 2512 2508 42 2514 2516
addS 42 0
law 2518
subst 2486 2509 2506 2517 2519
refl 2483
law 2521
subst 2507 2483 2506 2520 2522
= 355 184
spec 755 1 756
refl 1021
law 2526
subst 2524 25 42 2525 2527
subst 2482 2506 2483 2523 2528
subst 2482 2483 2480 2505 2529
subst 2481 1021 2480 2530 2527
+ 2168 5
= 2532 1
+ 51 126
= 2534 207
refl 2413
law 2536
subst 2535 25 42 2525 2537
= 2169 2121
spec 2178 17 2179
spec 2539 1 2540
subst 2533 2413 2480 2538 2541
= 893 13
= 244 1
= 1 2185
= 2185 1
= 2190 184
refl 2424
law 2548
subst 2547 2224 17 2226 2549
addS 17 0
law 2551
subst 2546 2424 159 2550 2552
refl 2421
law 2554
subst 2545 2421 159 2553 2555
subst 2544 2421 2401 2495 2556
refl 160
law 2558
subst 2543 159 2401 2557 2559
subst 1026 2412 2480 2542 2560
subst 1026 2480 1021 2531 2561
subst 2474 25 5 2479 2562
mp 161 2473 2563
intro 2564
mp 1475 385 2565
intro 2566
gen 2567
mp 98 385 2568
intro 2569
dne 2570
intro 2571
gen 2572
gen 2573
mp 167 2472 2574
intro 2575
spec 121 1 385
+ 104 5
= 2578 18
+ 735 1
= 2580 104
= 735 103
imp 2581 2582
+ 223 17
+ 2584 1
= 2585 8
= 2584 5
imp 2586 2587
all 2588
spec 40 104 385
spec 2589 17 2590
spec 2583 5 2591
+ 735 17
= 2593 1
+ 1 2484
+ 124 5
= 1 2596
= 2596 1
+ 17 118
+ 2599 5
= 2600 1
+ 5 754
spec 2449 1 2450
spec 32 103 2603
+ 17 735
= 2605 25
refl 2447
law 2607
subst 2606 104 754 2124 2608
+ 2599 1
+ 17 119
= 2610 2611
= 150 2446
all 2613
spec 23 5 385
spec 2614 103 2615
spec 2612 1 2616
subst 2601 2447 2602 2609 2617
subst 2601 2602 2595 2604 2618
= 2596 13
spec 771 5 772
refl 150
law 2622
subst 2620 126 2484 2621 2623
subst 2598 2499 2595 2619 2624
subst 2597 150 2595 2625 2623
+ 754 5
+ 5 118
+ 2628 17
= 2629 1
+ 1 126
+ 5 124
= 2632 8
refl 2631
law 2634
subst 2633 126 2484 2621 2635
+ 2628 1
+ 5 119
= 2637 2638
spec 22 103 2501
spec 2639 5 2640
subst 2630 2631 2595 2636 2641
= 2593 42
refl 2578
law 2644
subst 2643 104 754 2124 2645
subst 2594 2627 2595 2642 2646
subst 2594 2595 150 2626 2647
subst 2594 150 18 385 2648
mp 2579 2592 2649
mp 105 2577 2650
intro 2651
mp 123 385 2652
intro 2653
gen 2654
mp 153 385 2655
intro 2656
dne 2657
intro 2658
gen 2659
gen 2660
gen 2661
mp 158 2576 2662
intro 2663
* 223 103
+ 2665 1
= 2666 137
imp 2667 80
all 2668
imp 2669 80
* 464 118
+ 2671 1
= 2672 2665
imp 2673 80
all 2674
imp 2675 80
* 5 103
+ 2677 393
+ 2665 2678
= 2679 137
spec 2674 2678 385
* 17 118
+ 2682 61
+ 2671 2683
= 2684 1637
+ 464 17
= 1 2686
refl 729
law 2688
subst 2687 729 118 385 2689
subst 1099 118 729 2690 1604
* 2686 5
+ 2682 2692
+ 2671 2693
* 2686 1
= 2694 2695
= 1 735
refl 104
law 2698
subst 2697 104 17 385 2699
subst 303 17 104 2700 679
= 2694 1
* 103 223
+ 2677 2703
+ 1662 2704
+ 61 2705
* 729 104
* 2686 735
= 1 2708
= 2708 1
+ 5 223
* 2711 754
+ 17 464
* 2713 2628
= 2714 1
+ 61 2677
+ 1662 2703
+ 2716 2717
* 5 17
+ 2719 2682
* 5 464
* 118 464
+ 2721 2722
+ 2720 2723
= 2724 1
+ 2677 2717
+ 61 2726
+ 2682 2723
+ 2719 2728
+ 2719 1
= 2729 2730
+ 2721 1
+ 2682 2732
+ 2682 1
+ 2721 2734
= 2733 2735
+ 2703 8
+ 2703 1
+ 5 2738
= 2737 2739
all 2740
spec 34 2677 385
spec 2741 1662 2742
spec 2736 2703 2743
refl 2727
law 2745
subst 2731 2726 2705 2744 2746
+ 2720 1
+ 2719 2734
= 2748 2749
* 17 103
+ 2751 5
+ 2752 1
+ 2751 8
= 2753 2754
all 2755
spec 23 61 385
spec 2756 2677 2757
spec 2750 2717 2758
subst 2725 2727 2706 2747 2759
* 5 754
* 223 754
+ 2761 2762
* 17 2628
* 464 2628
+ 2764 2765
= 2766 1
+ 2716 2762
+ 2720 2765
= 2769 2748
= 2765 1
+ 434 2665
+ 1205 2671
= 2773 1
+ 1662 2665
+ 2721 2671
= 2776 2732
* 1 464
= 473 2778
spec 63 223 385
spec 2779 103 2780
refl 2775
law 2782
subst 2777 2665 2703 2781 2783
+ 1 2671
= 2773 2785
spec 2779 1 2780
refl 2772
law 2788
subst 2786 434 1662 2787 2789
subst 2774 2775 2717 2784 2790
* 464 8
+ 1205 473
= 2792 2793
* 937 8
* 937 1
+ 1233 2796
= 2795 2797
all 2798
spec 71 223 385
spec 2799 1 2800
spec 2794 103 2801
subst 2771 2772 2717 2791 2802
refl 2768
law 2804
subst 2770 2762 2717 2803 2805
+ 1 2765
= 2766 2807
= 2764 1
+ 56 2677
+ 66 2682
+ 1 2682
= 2811 2812
* 1 17
= 67 2814
spec 63 5 385
spec 2815 1 2816
refl 2810
law 2818
subst 2813 56 61 2817 2819
* 103 8
+ 139 290
= 2821 2822
all 2823
spec 71 5 385
spec 2824 1 2825
spec 69 103 2826
subst 2809 2810 2716 2820 2827
refl 2763
law 2829
subst 2808 2761 2716 2828 2830
subst 2767 2768 2718 2806 2831
* 2713 1
+ 67 473
= 2833 2834
* 126 1
+ 290 56
= 2836 2837
all 2838
spec 77 5 385
spec 2839 223 2840
spec 2835 754 2841
subst 2715 2763 2718 2832 2842
subst 2715 2718 2706 2760 2843
* 2711 104
* 2713 735
= 2846 2833
refl 2845
law 2848
subst 2847 104 754 2124 2849
* 1 735
= 2708 2851
+ 1 464
= 1459 2853
spec 15 223 385
spec 2854 5 2855
refl 2707
law 2857
subst 2852 729 2711 2856 2858
subst 2710 2845 2712 2850 2859
subst 2710 2712 2706 2844 2860
subst 2709 2707 2706 2861 2858
+ 1662 2677
+ 61 2863
+ 2703 2864
+ 2721 2682
+ 2719 2866
+ 2722 2867
= 2868 1
+ 2703 2863
+ 61 2870
+ 2722 2866
+ 2719 2872
= 2873 2730
= 2872 1
+ 2703 2677
+ 1662 2876
+ 2722 2682
+ 2721 2878
= 2879 2732
+ 2722 1
+ 1 2722
= 2881 2882
spec 15 2703 385
spec 2883 2677 2884
refl 2877
law 2886
subst 2880 2876 2704 2885 2887
+ 2722 2732
+ 2721 2881
= 2889 2890
* 223 937
+ 2892 8
+ 2892 1
+ 5 2894
= 2893 2895
all 2896
spec 34 2703 385
spec 2897 1662 2898
spec 2891 2677 2899
subst 2875 2877 2705 2888 2900
refl 2871
law 2902
subst 2874 2870 2705 2901 2903
+ 2722 2730
+ 2719 2881
= 2905 2906
spec 2897 61 2898
spec 2907 2863 2908
subst 2869 2871 2706 2904 2909
* 729 1
+ 2677 2911
+ 2703 2912
+ 2722 2693
= 2914 2881
= 2693 1
+ 61 1662
+ 2677 2917
+ 2719 2721
+ 2682 2919
= 2920 1
+ 2677 1662
+ 61 2922
+ 2682 2721
+ 2719 2924
= 2925 2730
= 2734 2812
spec 15 2677 385
spec 2927 1662 2928
refl 2923
law 2930
subst 2926 2922 2863 2929 2931
+ 2682 2730
= 2933 2749
spec 2741 61 2742
spec 2934 1662 2935
subst 2921 2923 2864 2932 2936
= 2693 2734
= 2692 1
* 2711 1
* 2713 5
= 2941 1
+ 56 434
+ 66 1205
= 2944 1
+ 61 434
+ 2719 1205
= 2947 2730
refl 2946
law 2949
subst 2948 434 1662 2787 2950
+ 1 1205
= 2944 2952
refl 2943
law 2954
subst 2953 56 61 2817 2955
subst 2945 2946 2917 2951 2956
spec 2835 1 2841
subst 2942 2943 2917 2957 2958
= 2692 61
refl 2911
law 2961
subst 2960 729 2711 2856 2962
subst 2939 2940 2917 2959 2963
refl 2912
law 2965
subst 2938 2911 2917 2964 2966
subst 2916 2918 2864 2937 2967
refl 2913
law 2969
subst 2915 2912 2864 2968 2970
+ 1 2693
= 2694 2972
+ 2665 2912
refl 2974
law 2975
subst 2973 2665 2703 2781 2976
subst 2702 2913 2865 2971 2977
subst 2702 2865 2706 2910 2978
subst 2702 2706 2707 2862 2979
subst 2696 104 17 2701 2980
subst 2685 729 118 2691 2981
mp 2680 2681 2982
intro 2983
mp 2676 385 2984
intro 2985
gen 2986
mp 107 385 2987
intro 2988
dne 2989
mp 2670 385 2990
intro 2991
gen 2992
mp 122 385 2993
intro 2994
dne 2995
intro 2996
intro 2997
gen 2998
gen 2999
gen 3000
gen 3001
mp 149 2664 3002
intro 3003
+ 860 1
= 3005 124
imp 3006 80
all 3007
imp 3008 80
+ 879 1
= 3010 860
imp 3011 80
all 3012
imp 3013 80
+ 860 8
= 3015 124
spec 3012 8 385
+ 879 18
= 3018 754
+ 2686 1
= 3018 3020
= 3018 1
+ 103 223
+ 5 3023
+ 1 3024
+ 729 104
+ 2686 735
= 1 3027
= 3027 1
+ 2711 754
+ 2713 2628
= 3031 1
+ 1 3023
+ 5 3033
spec 32 3023 2603
+ 223 754
+ 5 3036
+ 464 2628
+ 17 3038
= 3039 25
= 3038 1
+ 1 860
+ 5 879
= 3043 8
spec 2854 103 2855
refl 3042
law 3046
subst 3044 860 3023 3045 3047
+ 464 8
+ 5 1459
= 3049 3050
+ 937 8
+ 937 1
+ 5 3053
= 3052 3054
all 3055
spec 34 223 385
spec 3056 1 3057
spec 3051 103 3058
subst 3041 3042 3033 3048 3059
refl 3037
law 3061
subst 3040 3036 3033 3060 3062
+ 2713 1
+ 17 1459
= 3064 3065
spec 2614 223 2615
spec 3066 754 3067
subst 3032 3037 3034 3063 3068
subst 3032 3034 3025 3035 3069
+ 2711 104
+ 2713 735
= 3072 3064
refl 3071
law 3074
subst 3073 104 754 2124 3075
+ 1 735
= 3027 3077
refl 3026
law 3079
subst 3078 729 2711 2856 3080
subst 3029 3071 3030 3076 3081
subst 3029 3030 3025 3070 3082
subst 3028 3026 3025 3083 3080
+ 3023 13
+ 118 464
+ 3086 752
= 3087 1
+ 1 2711
+ 103 3089
+ 5 2713
+ 118 3091
= 3092 1
+ 103 2711
+ 1 3094
+ 118 2713
+ 5 3096
= 3097 8
+ 118 25
= 3099 2611
spec 2134 5 2135
spec 3100 223 3101
refl 3095
law 3103
subst 3098 3094 3024 3102 3104
+ 118 8
= 3106 2638
spec 2134 1 2135
spec 3107 2711 3108
subst 3093 3095 3025 3105 3109
+ 223 13
+ 103 3111
+ 464 752
+ 118 3113
= 3114 119
= 3113 1
+ 1 729
+ 5 2686
= 3118 8
refl 3117
law 3120
subst 3119 729 2711 2856 3121
spec 3051 5 3058
subst 3116 3117 3089 3122 3123
refl 3112
law 3125
subst 3115 3111 3089 3124 3126
+ 3086 1
+ 118 1459
= 3128 3129
+ 729 1
= 3131 2131
all 3132
spec 23 103 385
spec 3133 223 3134
spec 3130 13 3135
subst 3088 3112 3090 3127 3136
subst 3088 3090 3025 3110 3137
+ 3023 8
+ 3086 18
= 3140 3128
refl 3139
law 3142
subst 3141 8 13 2408 3143
+ 1 18
= 3018 3145
refl 3015
law 3147
subst 3146 860 3023 3045 3148
subst 3022 3139 3085 3144 3149
subst 3022 3085 3025 3138 3150
subst 3022 3025 3026 3084 3151
subst 3021 104 17 2701 3152
subst 3019 729 118 2691 3153
mp 3016 3017 3154
intro 3155
mp 3014 385 3156
intro 3157
gen 3158
mp 107 385 3159
intro 3160
dne 3161
mp 3009 385 3162
intro 3163
gen 3164
mp 122 385 3165
intro 3166
dne 3167
intro 3168
intro 3169
gen 3170
gen 3171
gen 3172
gen 3173
mp 136 3004 3174
intro 3175
= 119 17
imp 3177 80
all 3178
imp 3179 80
= 3106 17
spec 1456 8 385
+ 223 18
= 3183 1
= 3183 13
= 1 2584
refl 735
law 3187
subst 3186 735 103 385 3188
subst 519 103 735 3189 588
+ 1 2628
+ 2584 5
= 1 3192
= 3192 1
+ 17 223
+ 3195 5
= 3196 1
+ 5 770
spec 32 118 2603
+ 17 729
= 3200 25
= 658 1592
spec 15 118 385
spec 3202 1 3203
refl 2638
law 3205
subst 3201 119 770 3204 3206
+ 3195 1
+ 17 658
= 3208 3209
spec 2614 118 2615
spec 3210 1 3211
subst 3197 2638 3198 3207 3212
subst 3197 3198 3191 3199 3213
= 3192 13
spec 3202 5 3203
refl 2580
law 3217
subst 3215 735 2628 3216 3218
subst 3194 2637 3191 3214 3219
subst 3193 2580 3191 3220 3218
+ 118 13
+ 223 752
= 3223 1
+ 5 2584
= 3225 8
refl 3077
law 3227
subst 3226 735 2628 3216 3228
all 3051
spec 34 118 385
spec 3230 1 3231
spec 2133 5 3232
subst 3224 3077 3191 3229 3233
= 3183 658
refl 3106
law 3236
subst 3235 8 13 2408 3237
subst 3184 3222 3191 3234 3238
subst 3184 3191 2580 3221 3239
subst 3185 735 103 3190 3240
subst 3184 104 17 2701 3241
mp 3181 3182 3242
intro 3243
mp 1458 385 3244
intro 3245
gen 3246
mp 107 385 3247
intro 3248
dne 3249
mp 3180 385 3250
intro 3251
gen 3252
mp 107 385 3253
intro 3254
dne 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
mp 117 3176 3261
intro 3262
= 2148 1
spec 97 0 385
= 2224 1
subst 3266 5 1 385 2394
mp 3264 3265 3267
intro 3268
intro 3269
gen 3270
gen 3271
mp 102 3263 3272
intro 3273
= 2141 184
spec 91 51 385
= 1 6
subst 3277 184 207 2162 2350
subst 2146 207 184 3278 2143
mp 3275 3276 3279
intro 3280
gen 3281
mp 94 3274 3282
intro 3283
spec 86 1 385
spec 3 1 385
mp 3 3285 3286
intro 3287
gen 3288
mp 89 3284 3289
intro 3290
= 609 1
spec 81 0 385
mp 3292 3293 2152
intro 3294
gen 3295
mp 84 3291 3296
intro 3297
* 758 5
= 3299 1
* 1 18
* 5 758
= 3302 1
+ 2814 61
+ 2677 2719
= 3305 1
+ 67 61
+ 139 2719
+ 139 1
= 3308 3309
spec 63 1 385
spec 62 5 3311
refl 3307
law 3313
subst 3310 61 56 3312 3314
+ 1 2719
= 3305 3316
spec 62 17 3311
refl 3304
law 3319
subst 3317 2814 67 3318 3320
subst 3306 3307 74 3315 3321
* 5 104
+ 2677 56
= 3323 3324
spec 71 1 385
spec 70 17 3326
spec 3325 5 3327
subst 3303 3304 74 3322 3328
* 758 1
* 1 758
= 3330 3331
spec 63 18 385
spec 3332 1 3333
subst 3300 3301 74 3329 3334
gen 3335
gen 3336
gen 3337
mp 78 3298 3338
intro 3339
* 17 2374
* 17 184
+ 66 3342
= 3341 3343
imp 69 3344
all 3345
* 5 609
+ 56 1124
= 3347 3348
ind 69
* 17 2148
= 3351 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3355 3356
= 1 1128
refl 1124
law 3359
subst 3358 1124 0 1134 3360
refl 3354
law 3362
subst 3357 0 1124 3361 3363
= 1 3355
add0 56
law 3366
subst 3365 3354 56 3367 3363
subst 3353 3354 3348 3364 3368
= 3351 67
refl 3347
law 3371
subst 3370 609 1 2152 3372
subst 3352 56 3348 3369 3373
mp 3349 3350 3374
* 103 2388
= 3376 1
* 17 9
s 18
* 103 3379
= 3380 1
+ 65 17
* 103 18
+ 3383 103
= 3384 1
+ 68 17
* 103 17
+ 3387 139
+ 3388 103
= 3389 1
+ 67 17
+ 66 3391
+ 139 103
+ 3387 3393
+ 3387 1
= 3394 3395
* 103 6
= 1 3397
mulS 17 1
law 3399
refl 3342
law 3401
subst 3398 3342 3391 3400 3402
refl 3392
law 3404
subst 3396 3391 3342 3403 3405
+ 3388 1
+ 3387 3309
= 3407 3408
+ 250 5
+ 3410 1
+ 250 8
= 3411 3412
all 3413
spec 23 66 385
spec 3414 67 3415
spec 3409 17 3416
subst 3390 3392 3343 3406 3417
= 3384 754
refl 3382
law 3420
subst 3419 65 68 385 3421
subst 3385 3386 3343 3418 3422
mulS 17 8
law 3424
subst 3381 3382 3343 3423 3425
= 3376 290
addS 5 1
law 3428
refl 3341
law 3430
subst 3427 2374 9 3429 3431
subst 3377 3378 3343 3426 3432
intro 3433
gen 3434
mp 3346 3375 3435
gen 3436
gen 3437
mp 72 3340 3438
intro 3439
* 5 184
* 184 5
= 3441 3442
imp 62 3443
all 3444
* 1 0
= 3446 48
ind 62
= 1124 1
* 0 5
= 1 3450
spec 49 1 385
refl 48
law 3453
subst 3451 48 0 3452 3454
mul0 1
law 3456
subst 3449 0 48 3455 3457
mp 3447 3448 3458
* 17 6
= 3460 1
+ 56 5
+ 66 17
= 3463 1
+ 61 5
* 6 17
= 1 3466
spec 59 1 385
spec 58 5 3468
refl 3442
law 3470
subst 3467 3442 3465 3469 3471
= 3463 42
refl 3462
law 3474
subst 3473 56 61 385 3475
subst 3464 3465 3442 3472 3476
mulS 5 1
law 3478
subst 3461 3462 3442 3477 3479
intro 3480
gen 3481
mp 3445 3459 3482
gen 3483
mp 64 3440 3484
intro 3485
* 6 184
+ 3441 184
= 3487 3488
imp 58 3489
all 3490
* 184 0
+ 3446 0
= 3492 3493
ind 58
* 6 0
= 3496 1
+ 1124 0
= 1 3498
add0 3446
law 3500
refl 3493
law 3502
subst 3499 3493 3446 3501 3503
= 1 1124
refl 3446
law 3506
subst 3505 3446 0 3457 3507
subst 542 3446 3493 3504 3508
mul0 184
law 3510
subst 3497 0 3493 3509 3511
mp 3494 3495 3512
* 159 6
= 3514 1
+ 55 6
+ 1492 159
= 3517 1
+ 57 6
+ 66 5
+ 3520 159
= 3521 1
+ 57 5
s 3523
+ 3520 17
s 3525
= 3526 1
+ 3462 1
s 3528
+ 3463 5
s 3530
= 3531 1
+ 3462 184
+ 3463 6
= 3534 2376
= 1 3460
refl 3441
law 3537
subst 3536 3441 3462 3479 3538
refl 3533
law 3540
subst 3535 3462 3441 3539 3541
= 1 3534
addS 3462 1
law 3544
subst 3543 3533 3529 3545 3541
subst 3532 3533 3488 3542 3546
= 3526 184
+ 3520 1
+ 3356 5
= 3549 3550
+ 3387 5
+ 3552 1
+ 3395 5
= 3553 3554
all 3555
spec 29 56 385
spec 3556 1 3557
spec 3551 5 3558
refl 3524
law 3560
subst 3548 3523 3528 3559 3561
subst 3527 3529 3488 3547 3562
addS 57 5
law 3564
subst 3522 3524 3488 3563 3565
= 3517 2380
refl 3516
law 3568
subst 3567 55 57 385 3569
subst 3518 3519 3488 3566 3570
mulS 6 1
law 3572
subst 3515 3516 3488 3571 3573
intro 3574
gen 3575
mp 3491 3513 3576
gen 3577
mp 60 3486 3578
intro 3579
* 5 51
= 3581 1
+ 3446 1
+ 1124 5
= 3584 1
= 3584 13
refl 3583
law 3587
subst 3586 3446 0 3457 3588
subst 3585 2 1 3286 3589
mulS 1 0
law 3591
subst 3582 3583 1 3590 3592
gen 3593
mp 54 3580 3594
intro 3595
* 0 184
= 3597 0
imp 49 3598
all 3599
* 0 0
= 3601 0
ind 49
mul0 0
law 3604
mp 3602 3603 3605
* 0 6
= 3607 1
+ 48 0
+ 3450 0
= 3610 1
add0 48
law 3612
subst 3611 48 0 385 3613
mulS 0 1
law 3615
subst 3608 3609 0 3614 3616
intro 3617
gen 3618
mp 3600 3606 3619
mp 50 3596 3620
intro 3621
= 104 25
imp 3623 1156
= 119 8
imp 3625 1239
all 3626
spec 40 17 385
spec 3627 5 3628
spec 3624 1 3629
= 126 1
= 2484 1
spec 14 5 2142
subst 3632 13 8 3633 385
subst 3631 42 8 3634 2525
mp 36 3630 3635
intro 3636
gen 3637
gen 3638
gen 3639
mp 47 3622 3640
intro 3641
+ 17 184
= 3643 2374
imp 3644 37
imp 38 3645
all 3646
= 2148 609
imp 3648 95
ind 38
subst 3266 609 1 2152 385
subst 267 2148 1 3651 2397
intro 3652
mp 3649 3650 3653
= 1021 9
inj 25 8
law 3656
+ 103 6
= 3658 1
subst 3659 2374 9 3429 385
= 1 3658
addS 17 1
law 3662
refl 3643
law 3664
subst 3661 3643 1021 3663 3665
subst 2482 3643 9 3660 3666
mp 3655 3657 3667
mp 36 385 3668
intro 3669
intro 3670
gen 3671
mp 3647 3654 3672
gen 3673
gen 3674
mp 41 3642 3675
intro 3676
+ 103 18
= 3678 1
+ 758 5
= 3680 1
+ 752 1
+ 721 1
+ 17 104
= 3683 3684
spec 2614 17 2615
spec 3685 1 3686
= 3680 13
refl 19
law 3689
subst 3688 18 752 757 3690
subst 3681 3682 31 3687 3691
= 1 3680
+ 758 1
+ 103 25
= 3694 3695
= 2580 3106
all 3697
spec 23 17 385
spec 3698 5 3699
spec 3696 1 3700
subst 3693 19 20 3701 3690
subst 3679 19 31 3692 3702
gen 3703
gen 3704
gen 3705
mp 35 3677 3706
intro 3707
+ 17 13
+ 126 17
= 1 3710
spec 3698 1 3699
spec 2613 5 3712
refl 26
law 3714
subst 3711 26 3709 3713 3715
= 3678 104
refl 20
law 3718
subst 3717 8 13 2408 3719
subst 3679 3709 26 3716 3720
subst 3681 20 26 3721 3701
gen 3722
gen 3723
gen 3724
mp 30 3708 3725
intro 3726
+ 18 184
+ 17 2374
= 3728 3729
imp 21 3730
all 3731
+ 8 0
+ 5 609
= 3733 3734
ind 21
+ 18 0
= 3737 1
= 18 25
= 1 2148
refl 609
law 3741
subst 3740 609 1 2152 3742
refl 8
law 3744
subst 3739 1 609 3743 3745
add0 8
law 3747
subst 3738 8 3734 3746 3748
mp 3735 3736 3749
+ 758 6
= 3751 1
s 19
s 3680
= 3754 1
s 20
s 3678
= 3757 1
+ 17 9
+ 103 3379
= 3760 104
= 1 2388
subst 3762 2374 9 3429 2456
refl 3759
law 3764
subst 3761 9 2374 3763 3765
= 1 3760
addS 17 8
law 3768
subst 3767 3759 3756 3769 3765
subst 3758 3759 3729 3766 3770
= 3754 184
refl 3753
law 3773
subst 3772 19 20 385 3774
subst 3755 3756 3729 3771 3775
addS 18 1
law 3777
subst 3752 3753 3729 3776 3778
intro 3779
gen 3780
mp 3732 3750 3781
gen 3782
gen 3783
mp 24 3727 3784
intro 3785
+ 184 5
= 2374 3787
imp 14 3788
all 3789
= 609 2
ind 14
= 1 626
refl 2
law 3794
subst 3793 2 1 3286 3795
subst 3264 1 2 3796 2152
mp 3791 3792 3797
= 3379 1
s 13
+ 6 17
= 1 3801
spec 11 1 385
spec 10 5 3803
refl 3787
law 3805
subst 3802 3787 3800 3804 3806
= 3379 184
refl 9
law 3809
subst 3808 8 13 385 3810
subst 3799 3800 3787 3807 3811
subst 2389 9 3787 3812 3429
intro 3813
gen 3814
mp 3790 3798 3815
gen 3816
mp 16 3786 3817
intro 3818
+ 6 184
s 2374
= 3820 3821
imp 10 3822
all 3823
+ 184 0
= 3825 2147
ind 10
+ 6 0
= 3828 1
subst 2327 1 609 3743 2350
add0 184
law 3831
subst 3829 184 2147 3830 3832
mp 3826 3827 3833
+ 159 6
= 3835 1
s 7
s 2390
= 3838 1
s 9
s 3379
= 3841 184
refl 3840
law 3843
subst 3842 9 2374 3763 3844
= 3838 184
refl 3837
law 3847
subst 3846 7 9 385 3848
subst 3839 3840 3821 3845 3849
addS 6 1
law 3851
subst 3836 3837 3821 3850 3852
intro 3853
gen 3854
mp 3824 3834 3855
gen 3856
mp 12 3819 3857
intro 3858
+ 0 184
= 3860 184
imp 3 3861
all 3862
+ 0 0
= 3864 0
ind 3
add0 0
law 3867
mp 3865 3866 3868
+ 0 6
= 3870 1
s 2
s 626
= 3873 184
refl 3872
law 3875
subst 3874 2 1 385 3876
addS 0 1
law 3878
subst 3871 3872 184 3877 3879
intro 3880
gen 3881
mp 3863 3869 3882
mp 4 3859 3883"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((((n0 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (n3 = n2)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((n0 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = n2))))) → (((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (n3 = n2)))))))))) :=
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
