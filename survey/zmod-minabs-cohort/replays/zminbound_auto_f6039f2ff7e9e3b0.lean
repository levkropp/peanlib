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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
z
s 1
s 2
v n3
* 3 4
v n2
+ 5 6
= 0 7
v n1
v n0
+ 9 10
= 11 0
s 4
+ 13 10
= 14 3
bot
imp 15 16
all 17
imp 18 16
+ 6 10
= 20 0
imp 21 16
all 22
imp 23 16
= 20 9
imp 25 16
all 26
imp 27 16
* 3 6
+ 29 10
v n5
= 30 31
imp 32 16
all 33
imp 34 16
imp 35 16
imp 28 36
imp 37 16
imp 24 38
s 0
+ 40 10
= 41 6
imp 42 16
all 43
imp 44 16
imp 12 16
all 46
imp 47 16
* 3 9
s 49
+ 50 10
= 51 31
imp 52 16
all 53
imp 54 16
imp 55 16
imp 48 56
imp 57 16
imp 45 58
imp 59 16
imp 39 60
imp 61 16
imp 19 62
imp 12 63
imp 8 64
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
v n4
s 79
+ 80 1
= 81 17
bot
imp 82 83
all 84
imp 85 83
= 8 79
imp 87 83
all 88
imp 89 83
s 51
* 91 5
s 92
+ 93 1
v n5
= 94 95
imp 96 83
all 97
imp 98 83
imp 99 83
imp 90 100
imp 101 83
imp 86 102
= 25 79
imp 104 83
all 105
imp 106 83
= 25 5
imp 108 83
all 109
imp 110 83
* 91 17
+ 112 1
= 113 95
imp 114 83
all 115
imp 116 83
imp 117 83
imp 111 118
imp 119 83
imp 107 120
hyp
v n3
+ 123 1
= 124 17
imp 125 83
all 126
imp 127 83
* 91 123
+ 129 1
v n6
= 130 131
imp 132 83
all 133
imp 134 83
imp 135 83
imp 128 136
imp 137 83
* 91 1
+ 139 123
+ 112 140
= 95 141
+ 17 140
+ 17 143
= 18 144
= 5 143
= 143 5
spec 126 140 122
= 1 17
refl 5
law 150
subst 149 5 143 122 151
mp 147 148 152
intro 153
mp 128 122 154
= 141 95
spec 133 140 122
= 1 131
refl 95
law 159
subst 158 95 141 122 160
mp 156 157 161
intro 162
mp 135 155 163
intro 164
intro 165
+ 92 79
+ 123 167
+ 1 168
= 42 169
= 17 168
imp 170 171
+ 1 123
= 173 13
= 123 5
imp 174 175
all 176
spec 46 5 122
spec 177 143 178
spec 172 17 179
mp 145 180 122
mp 146 166 181
intro 182
+ 123 17
= 184 1
= 131 1
+ 129 167
= 187 1
+ 17 123
+ 17 189
+ 1 190
+ 1 191
+ 123 168
= 1 193
= 193 1
+ 1 189
+ 1 196
+ 17 197
+ 123 79
+ 5 199
+ 5 200
+ 123 201
= 202 1
+ 17 196
+ 1 204
+ 123 200
+ 5 206
= 207 8
+ 123 8
+ 5 124
= 209 210
+ 79 8
+ 79 1
+ 5 213
= 212 214
all 215
spec 34 17 122
spec 216 1 217
spec 211 189 218
refl 205
law 220
subst 208 204 191 219 221
spec 211 196 218
subst 203 205 192 222 223
= 193 124
= 168 1
+ 1 173
+ 17 227
+ 5 79
+ 5 229
+ 123 230
= 231 1
+ 17 173
+ 1 233
+ 123 229
+ 5 235
= 236 8
spec 211 123 218
refl 234
law 239
subst 237 233 196 238 240
spec 211 173 218
subst 232 234 197 241 242
= 168 124
= 167 1
+ 1 1
+ 246 123
+ 5 5
+ 248 1
+ 5 8
= 249 250
spec 23 1 122
spec 22 1 252
spec 251 123 253
+ 1 79
= 167 255
= 92 1
+ 51 51
* 258 1
* 258 5
= 260 1
+ 52 52
* 51 5
+ 263 263
= 264 1
+ 1 52
+ 5 263
= 267 8
spec 53 1 122
refl 266
law 270
subst 268 52 1 269 271
+ 1 263
= 264 273
refl 262
law 275
subst 274 52 1 269 276
subst 265 266 246 272 277
= 259 262
+ 51 5
* 280 1
+ 52 56
= 281 282
all 283
spec 77 51 122
spec 284 51 285
spec 279 1 286
subst 261 262 246 278 287
= 92 61
= 1 258
= 258 1
+ 51 0
s 292
s 1
= 293 294
add0 51
law 296
refl 293
law 298
subst 295 292 51 297 299
addS 51 0
law 301
subst 291 293 91 300 302
refl 258
law 304
subst 290 258 91 303 305
refl 139
law 307
subst 289 91 258 306 308
subst 257 259 246 288 309
refl 140
law 311
subst 256 139 246 310 312
subst 245 247 227 254 313
refl 143
law 315
subst 244 140 227 314 316
subst 226 228 197 243 317
refl 144
law 319
subst 225 143 197 318 320
subst 195 198 192 224 321
subst 194 144 192 322 320
+ 17 17
+ 324 227
+ 123 123
+ 326 230
= 327 1
+ 17 228
+ 123 231
= 330 124
refl 329
law 332
subst 331 228 197 243 333
+ 326 1
+ 123 124
= 335 336
+ 79 5
+ 338 1
= 339 212
all 340
spec 23 17 122
spec 341 17 342
spec 337 227 343
subst 328 329 198 334 344
subst 328 198 192 224 345
+ 324 140
+ 326 167
= 348 335
refl 347
law 350
subst 349 140 227 314 351
+ 1 167
= 187 353
= 129 1
* 258 17
* 258 123
= 357 1
* 51 17
+ 359 359
* 51 123
+ 361 361
= 362 1
+ 17 359
+ 123 361
= 365 124
spec 53 17 122
refl 364
law 368
subst 366 359 17 367 369
+ 1 361
= 362 371
refl 360
law 373
subst 372 359 17 367 374
subst 363 364 324 370 375
spec 279 17 286
subst 358 360 324 376 377
* 1 123
= 129 379
refl 112
law 381
subst 380 91 258 306 382
subst 355 356 324 378 383
refl 141
law 385
subst 354 112 324 384 386
subst 188 347 325 352 387
subst 188 325 192 346 388
subst 188 192 144 323 389
subst 186 141 144 390 122
subst 185 95 144 391 122
mp 145 183 392
intro 393
* 91 79
+ 395 123
* 91 95
+ 397 79
= 398 1
* 91 25
+ 400 123
+ 123 5
* 91 402
+ 403 79
= 404 1
= 1 187
subst 406 141 192 389 386
+ 1 324
+ 1 408
+ 409 123
+ 5 326
+ 5 411
+ 412 79
= 413 1
+ 408 123
+ 1 415
+ 411 79
+ 5 417
= 418 8
= 417 1
+ 324 123
+ 1 421
+ 326 79
+ 5 423
= 424 8
spec 337 123 343
refl 422
law 427
subst 425 421 190 426 428
+ 411 1
+ 5 335
= 430 431
spec 22 324 252
spec 432 123 433
subst 420 422 191 429 434
refl 416
law 436
subst 419 415 191 435 437
+ 412 1
+ 5 430
= 439 440
spec 22 408 252
spec 441 123 442
subst 414 416 192 438 443
= 404 255
= 403 1
* 258 42
+ 5 123
* 258 448
= 449 1
+ 42 42
+ 448 448
= 452 1
+ 17 42
+ 1 454
+ 123 448
+ 5 456
= 457 8
spec 211 17 218
refl 455
law 460
subst 458 454 408 459 461
+ 448 1
= 463 210
spec 22 17 252
spec 464 42 465
subst 453 455 409 462 466
* 51 42
+ 468 468
* 51 448
+ 470 470
= 471 1
+ 42 468
+ 448 470
= 474 463
= 470 1
+ 52 359
+ 263 361
= 478 1
+ 1 359
+ 5 361
= 481 8
refl 480
law 483
subst 482 359 17 367 484
= 478 371
refl 477
law 487
subst 486 52 1 269 488
subst 479 480 42 485 489
* 51 8
+ 263 52
= 491 492
all 493
spec 71 51 122
spec 494 1 495
spec 493 17 496
subst 476 477 42 490 497
refl 473
law 499
subst 475 468 42 498 500
+ 1 470
= 471 502
refl 469
law 504
subst 503 468 42 498 505
subst 472 473 451 501 506
spec 279 42 286
subst 450 469 451 507 508
subst 450 451 409 467 509
* 258 25
* 258 402
= 512 259
= 124 173
spec 15 17 122
spec 514 1 515
refl 511
law 517
subst 513 25 42 516 518
* 1 402
= 403 520
refl 400
law 522
subst 521 91 258 306 523
subst 446 511 447 519 524
subst 446 447 409 510 525
refl 401
law 527
subst 445 400 409 526 528
subst 405 410 192 444 529
subst 405 192 141 407 530
+ 139 79
= 398 532
= 1 402
refl 25
law 535
subst 534 25 79 122 536
refl 396
law 538
subst 533 79 25 537 539
subst 399 401 141 531 540
subst 186 396 141 541 122
mp 142 394 542
mp 138 122 543
intro 544
gen 545
mp 106 122 546
intro 547
dne 548
intro 549
mp 121 122 550
s 123
+ 552 1
= 553 91
imp 554 83
all 555
= 25 95
imp 557 83
all 558
imp 559 83
s 112
+ 561 1
= 562 131
imp 563 83
all 564
imp 565 83
imp 566 83
imp 560 567
imp 568 83
+ 124 51
= 570 258
= 124 51
s 95
+ 573 1
= 574 123
imp 575 83
all 576
= 124 131
imp 578 83
all 579
imp 580 83
s 129
+ 582 1
v n7
= 583 584
imp 585 83
all 586
imp 587 83
imp 588 83
imp 581 589
imp 590 83
+ 95 51
+ 26 592
+ 95 592
= 593 594
= 26 95
+ 17 13
= 597 95
spec 579 13 122
+ 5 17
+ 123 600
= 601 1
+ 1 600
+ 402 17
= 1 604
= 604 1
+ 42 5
+ 448 17
= 608 1
+ 1 18
+ 5 184
= 611 8
spec 514 5 515
refl 610
law 614
subst 612 18 600 613 615
spec 464 5 465
subst 609 610 603 616 617
= 604 42
refl 26
law 620
subst 619 25 42 516 621
subst 606 607 603 618 622
subst 605 26 603 623 621
spec 211 5 218
subst 602 610 603 616 625
subst 602 603 26 624 626
subst 602 26 95 122 627
mp 598 599 628
intro 629
mp 581 122 630
+ 139 5
+ 561 632
= 633 131
spec 586 632 122
+ 92 17
+ 582 636
= 637 1
+ 112 51
+ 639 632
+ 129 51
+ 641 636
= 642 1
+ 112 338
+ 644 632
+ 95 17
+ 129 646
+ 647 636
= 648 1
* 91 26
+ 650 79
* 91 604
+ 652 95
= 653 1
= 1 584
refl 131
law 656
subst 655 131 398 122 657
+ 139 95
= 653 659
refl 651
law 661
subst 660 26 95 122 662
subst 654 398 131 658 663
+ 17 79
+ 17 665
+ 5 666
+ 5 667
+ 1 668
+ 1 669
= 1 653
+ 5 324
+ 5 672
+ 1 673
+ 1 674
+ 675 79
+ 17 326
+ 17 677
+ 5 678
+ 5 679
+ 680 95
= 681 1
+ 674 79
+ 1 683
+ 679 95
+ 5 685
= 686 8
= 685 1
+ 673 79
+ 1 689
+ 678 95
+ 5 691
= 692 8
= 691 1
+ 672 79
+ 5 695
+ 677 95
+ 17 697
= 698 25
= 697 1
+ 324 79
+ 5 701
+ 326 95
+ 17 703
= 704 25
spec 337 79 343
refl 702
law 707
subst 705 701 666 706 708
+ 677 1
+ 17 335
= 710 711
+ 402 1
= 713 209
all 714
spec 23 5 122
spec 715 324 716
spec 712 79 717
subst 700 702 667 709 718
refl 696
law 720
subst 699 695 667 719 721
+ 678 1
+ 17 710
= 723 724
spec 715 672 716
spec 725 79 726
subst 694 696 668 722 727
refl 690
law 729
subst 693 689 668 728 730
+ 679 1
+ 5 723
= 732 733
spec 22 673 252
spec 734 79 735
subst 688 690 669 731 736
refl 684
law 738
subst 687 683 669 737 739
+ 680 1
+ 5 732
= 741 742
spec 22 674 252
spec 743 79 744
subst 682 684 670 740 745
+ 1 95
= 653 747
= 652 1
* 258 603
+ 5 189
* 258 751
= 752 1
+ 603 603
+ 751 751
= 755 1
+ 600 603
+ 1 757
+ 189 751
+ 5 759
= 760 8
= 759 1
+ 1 672
+ 5 763
all 211
spec 34 5 122
spec 765 1 766
spec 32 672 767
+ 17 603
+ 5 769
+ 123 751
+ 17 771
= 772 25
= 771 1
+ 17 600
+ 1 775
+ 123 189
+ 5 777
= 778 8
+ 123 25
+ 17 124
= 780 781
spec 216 5 217
spec 782 17 783
refl 776
law 785
subst 779 775 672 784 786
spec 211 600 218
subst 774 776 763 787 788
refl 770
law 790
subst 773 769 763 789 791
+ 189 1
= 793 781
spec 715 17 716
spec 794 603 795
subst 762 770 764 792 796
subst 762 764 674 768 797
refl 758
law 799
subst 761 757 674 798 800
+ 751 1
+ 5 793
= 802 803
spec 22 600 252
spec 804 603 805
subst 756 758 675 801 806
* 51 603
+ 808 808
* 51 751
+ 810 810
= 811 1
+ 603 808
+ 751 810
= 814 802
= 810 1
* 51 600
+ 52 817
* 51 189
+ 263 819
= 820 1
+ 1 817
+ 5 819
= 823 8
= 819 1
+ 263 359
+ 359 361
= 827 1
+ 5 359
+ 17 361
= 830 25
refl 829
law 832
subst 831 359 17 367 833
= 827 371
spec 53 5 122
refl 826
law 837
subst 835 263 5 836 838
subst 828 829 600 834 839
* 51 25
+ 359 52
= 841 842
spec 494 5 495
spec 843 17 844
subst 825 826 600 840 845
refl 822
law 847
subst 824 817 600 846 848
+ 1 819
= 820 850
refl 818
law 852
subst 851 52 1 269 853
subst 821 822 603 849 854
spec 493 600 496
subst 816 818 603 855 856
refl 813
law 858
subst 815 808 603 857 859
+ 1 810
= 811 861
refl 809
law 863
subst 862 808 603 857 864
subst 812 813 754 860 865
spec 279 603 286
subst 753 809 754 866 867
subst 753 754 675 807 868
* 258 26
* 258 604
= 871 259
refl 870
law 873
subst 872 26 603 623 874
* 1 604
= 652 876
refl 650
law 878
subst 877 91 258 306 879
subst 749 870 750 875 880
subst 749 750 675 869 881
subst 748 650 675 882 662
subst 654 676 670 746 883
subst 671 651 670 884 662
+ 1 13
+ 667 886
+ 123 95
+ 123 888
+ 17 889
+ 5 600
+ 890 891
= 892 1
+ 1 667
+ 1 894
+ 5 895
+ 5 890
+ 5 897
+ 17 898
= 899 1
+ 5 894
+ 1 901
+ 17 897
+ 5 903
= 904 8
spec 32 667 767
refl 902
law 907
subst 905 901 669 906 908
spec 32 894 767
subst 900 902 670 909 910
+ 666 886
+ 5 912
+ 889 891
+ 17 914
= 915 25
= 914 1
+ 5 665
+ 1 918
+ 1 919
+ 17 920
+ 17 888
+ 5 922
+ 5 923
+ 123 924
= 925 1
+ 17 919
+ 1 927
+ 123 923
+ 5 929
= 930 8
= 929 1
+ 17 918
+ 1 933
+ 123 922
+ 5 935
= 936 8
spec 782 665 783
refl 934
law 939
subst 937 933 667 938 940
spec 211 918 218
subst 932 934 894 941 942
refl 928
law 944
subst 931 927 894 943 945
spec 211 919 218
subst 926 928 895 946 947
+ 665 886
+ 17 949
+ 888 891
+ 123 951
= 952 124
= 951 1
+ 1 229
+ 1 955
+ 17 956
+ 17 95
+ 5 958
+ 5 959
+ 123 960
= 961 1
+ 17 955
+ 1 963
+ 123 959
+ 5 965
= 966 8
= 965 1
+ 17 229
+ 1 969
+ 123 958
+ 5 971
= 972 8
spec 782 79 783
refl 970
law 975
subst 973 969 918 974 976
spec 211 229 218
subst 968 970 919 977 978
refl 964
law 980
subst 967 963 919 979 981
spec 211 955 218
subst 962 964 920 982 983
+ 79 886
+ 17 985
+ 95 891
+ 123 987
= 988 124
= 987 1
+ 79 13
+ 1 991
+ 95 600
+ 5 993
= 994 8
= 993 1
+ 1 338
+ 5 646
= 998 8
+ 95 1
= 1000 747
spec 15 79 122
spec 1001 5 1002
refl 997
law 1004
subst 999 338 229 1003 1005
+ 95 8
+ 5 1000
= 1007 1008
+ 131 8
+ 131 1
+ 5 1011
= 1010 1012
all 1013
spec 34 79 122
spec 1014 1 1015
spec 1009 5 1016
subst 996 997 955 1006 1017
refl 992
law 1019
subst 995 991 955 1018 1020
spec 1009 13 1016
subst 990 992 956 1021 1022
refl 986
law 1024
subst 989 985 956 1023 1025
+ 888 1
+ 123 1000
= 1027 1028
spec 341 79 342
spec 1029 886 1030
subst 954 986 957 1026 1031
subst 954 957 920 984 1032
refl 950
law 1034
subst 953 949 920 1033 1035
+ 889 1
+ 123 1027
= 1037 1038
spec 341 665 342
spec 1039 886 1040
subst 917 950 921 1036 1041
subst 917 921 895 948 1042
refl 913
law 1044
subst 916 912 895 1043 1045
+ 890 1
+ 17 1037
= 1047 1048
spec 715 666 716
spec 1049 886 1050
subst 893 913 896 1046 1051
subst 893 896 670 911 1052
+ 667 632
+ 890 636
= 1055 1047
= 636 1
+ 246 5
spec 251 5 253
= 636 42
refl 632
law 1061
subst 1060 139 246 310 1062
subst 1057 1058 886 1059 1063
refl 1054
law 1065
subst 1056 632 886 1064 1066
+ 1 636
= 648 1068
= 647 1
+ 324 229
+ 326 958
= 1072 1
+ 17 969
+ 123 971
= 1075 124
refl 1074
law 1077
subst 1076 969 918 974 1078
spec 337 229 343
subst 1073 1074 933 1079 1080
subst 1073 933 667 938 1081
+ 324 338
+ 326 646
= 1084 335
refl 1083
law 1086
subst 1085 338 229 1003 1087
+ 1 646
= 647 1089
refl 644
law 1091
subst 1090 112 324 384 1092
subst 1070 1083 1071 1088 1093
subst 1070 1071 667 1082 1094
refl 645
law 1096
subst 1069 644 667 1095 1097
subst 649 1054 887 1067 1098
subst 649 887 670 1053 1099
subst 649 670 651 885 1100
subst 649 651 131 664 1101
+ 130 636
= 642 1103
= 1 646
refl 338
law 1106
subst 1105 338 51 122 1107
refl 640
law 1109
subst 1104 51 338 1108 1110
subst 643 645 131 1102 1111
+ 1 763
+ 51 1113
= 1 642
+ 51 324
+ 1116 886
+ 51 326
+ 1118 891
= 1119 1
+ 324 886
+ 51 1121
+ 326 891
+ 51 1123
+ 51 1
= 1124 1125
= 1123 1
+ 1 603
+ 17 1128
+ 5 751
+ 123 1130
= 1131 1
+ 1 769
+ 5 771
= 1134 8
refl 1133
law 1136
subst 1135 769 763 789 1137
spec 211 603 218
subst 1132 1133 1113 1138 1139
+ 17 886
+ 17 1141
+ 123 891
+ 123 1143
= 1144 124
= 1143 1
+ 1 597
+ 5 601
= 1148 8
refl 1147
law 1150
subst 1149 597 603 626 1151
spec 211 13 218
subst 1146 1147 1128 1152 1153
refl 1142
law 1155
subst 1145 1141 1128 1154 1156
spec 337 886 343
subst 1127 1142 1129 1157 1158
subst 1127 1129 1113 1140 1159
refl 1122
law 1161
subst 1126 1121 1113 1160 1162
+ 1118 1
+ 51 335
= 1164 1165
+ 280 1
+ 51 8
= 1167 1168
all 1169
spec 23 51 122
spec 1170 324 1171
spec 1166 886 1172
subst 1120 1122 1114 1163 1173
+ 1116 632
+ 1118 636
= 1176 1164
refl 1175
law 1178
subst 1177 632 886 1064 1179
= 642 1068
= 641 1
+ 324 51
+ 326 51
= 1184 1
+ 51 17
+ 17 1186
+ 123 1125
+ 51 124
= 1188 1189
spec 216 51 217
spec 1190 17 1191
+ 17 51
+ 17 1193
+ 123 51
+ 123 1195
= 1196 124
spec 514 51 515
refl 1194
law 1199
subst 1197 1193 1186 1198 1200
spec 337 51 343
subst 1185 1194 1187 1201 1202
subst 1185 1187 1116 1192 1203
+ 1 51
= 641 1205
refl 639
law 1207
subst 1206 112 324 384 1208
subst 1182 1183 1116 1204 1209
subst 1181 639 1116 1210 1110
subst 643 1175 1117 1180 1211
subst 643 1117 1114 1174 1212
subst 1115 640 1114 1213 1110
= 637 1068
= 582 1
s 324
= 1 1184
+ 324 0
s 1219
+ 326 0
s 1221
= 1222 294
add0 324
law 1224
refl 1220
law 1226
subst 1223 1219 324 1225 1227
addS 324 0
law 1229
subst 1185 1220 1217 1228 1230
refl 1183
law 1232
subst 1218 1183 1217 1231 1233
= 582 294
refl 561
law 1236
subst 1235 112 324 384 1237
subst 1216 1217 1183 1234 1238
subst 1216 1183 1116 1204 1239
refl 633
law 1241
subst 1215 561 1116 1240 1242
subst 638 1175 1117 1180 1243
subst 638 1117 1114 1174 1244
subst 638 1114 640 1214 1245
subst 638 640 131 1112 1246
mp 634 635 1247
intro 1248
mp 588 631 1249
intro 1250
intro 1251
+ 604 1
= 1253 1011
= 604 131
imp 1254 1255
+ 79 17
+ 1257 123
+ 1258 1
= 1259 8
= 1258 5
imp 1260 1261
all 1262
spec 40 26 122
spec 1263 95 1264
spec 1256 592 1265
mp 595 1266 122
mp 596 1252 1267
intro 1268
+ 131 51
+ 604 1270
= 1271 1
+ 574 18
s 131
+ 1274 5
+ 1275 184
= 1276 1
+ 123 18
+ 79 184
= 1279 1
+ 184 5
+ 79 123
+ 1282 17
= 1283 1
+ 131 5
+ 584 17
= 1286 1
+ 398 5
* 91 131
+ 1289 95
+ 1290 17
= 1291 1
+ 397 338
+ 1289 646
= 1294 1
+ 397 51
+ 1289 51
= 1297 1
+ 95 95
+ 51 1299
+ 131 1270
= 1 1301
= 1301 1
+ 51 95
+ 95 1304
+ 131 1125
+ 51 1011
= 1306 1307
+ 584 8
+ 584 1
+ 5 1310
= 1309 1311
all 1312
spec 34 95 122
spec 1313 51 1314
spec 1308 95 1315
= 1301 1011
+ 1 131
= 1011 1318
spec 15 95 122
spec 1319 51 1320
refl 594
law 1322
subst 1317 592 1304 1321 1323
subst 1303 1305 1300 1316 1324
subst 1302 594 1300 1325 1323
+ 1299 51
+ 131 131
+ 1328 51
= 1329 1
+ 1328 1
+ 131 1011
= 1331 1332
+ 584 5
+ 1334 1
= 1335 1309
all 1336
spec 23 95 122
spec 1337 95 1338
spec 1333 51 1339
subst 1330 594 1305 1324 1340
subst 1330 1305 1300 1316 1341
= 1297 1205
= 1289 1
* 258 95
* 258 131
= 1346 1
* 51 95
+ 1348 1348
* 51 131
+ 1350 1350
= 1351 1
+ 95 1348
+ 131 1350
= 1354 1011
spec 53 95 122
refl 1353
law 1357
subst 1355 1348 95 1356 1358
+ 1 1350
= 1351 1360
refl 1349
law 1362
subst 1361 1348 95 1356 1363
subst 1352 1353 1299 1359 1364
spec 279 95 286
subst 1347 1349 1299 1365 1366
* 1 131
= 1289 1368
refl 397
law 1370
subst 1369 91 258 306 1371
subst 1344 1345 1299 1367 1372
refl 1296
law 1374
subst 1343 397 1299 1373 1375
subst 1298 1327 1300 1342 1376
subst 1298 1300 594 1326 1377
+ 1289 1
= 1294 1379
refl 1293
law 1381
subst 1380 338 51 122 1382
subst 1295 1296 594 1378 1383
+ 79 1299
+ 5 1385
= 1 1294
+ 1299 229
+ 1328 958
= 1389 1
+ 79 95
+ 5 1391
+ 95 1392
+ 95 131
+ 17 1394
+ 131 1395
= 1396 1
+ 95 1391
+ 5 1398
+ 131 1394
+ 17 1400
= 1401 25
+ 131 1000
+ 95 1011
= 1403 1404
spec 1313 79 1314
spec 1405 95 1406
refl 1399
law 1408
subst 1402 1398 1385 1407 1409
+ 131 25
+ 17 1011
= 1411 1412
spec 1313 5 1314
spec 1413 1391 1414
subst 1397 1399 1386 1410 1415
+ 95 229
+ 95 1417
+ 131 958
+ 131 1419
= 1420 1011
= 1419 1
+ 95 79
+ 5 1423
+ 131 95
+ 17 1425
= 1426 25
spec 1319 79 1320
refl 1424
law 1429
subst 1427 1423 1391 1428 1430
spec 1413 79 1414
subst 1422 1424 1392 1431 1432
refl 1418
law 1434
subst 1421 1417 1392 1433 1435
spec 1333 229 1339
subst 1390 1418 1393 1436 1437
subst 1390 1393 1386 1416 1438
+ 1299 338
+ 1328 646
= 1441 1331
refl 1440
law 1443
subst 1442 338 229 1003 1444
= 1294 1089
subst 1446 397 1299 1373 1382
subst 1295 1440 1388 1445 1447
subst 1295 1388 1386 1439 1448
subst 1387 1293 1386 1449 1382
+ 1385 5
+ 95 1328
+ 1452 17
= 1453 1
+ 5 1299
+ 79 1455
+ 95 25
+ 17 1000
= 1457 1458
spec 1014 5 1015
spec 1459 1299 1460
+ 1299 5
+ 79 1462
+ 1328 17
+ 95 1464
= 1465 1000
= 1464 1
+ 5 95
+ 95 1468
spec 1413 95 1414
+ 95 5
+ 95 1471
+ 131 17
+ 131 1473
= 1474 1011
spec 1319 5 1320
refl 1472
law 1477
subst 1475 1471 1468 1476 1478
spec 1333 5 1339
subst 1467 1472 1469 1479 1480
subst 1467 1469 1455 1470 1481
refl 1463
law 1483
subst 1466 1462 1455 1482 1484
+ 1452 1
+ 95 1331
= 1486 1487
+ 1285 1
= 1489 1010
all 1490
spec 23 79 122
spec 1491 1299 1492
spec 1488 5 1493
subst 1454 1463 1456 1485 1494
subst 1454 1456 1386 1461 1495
= 1291 42
= 1290 1
+ 1299 79
+ 1328 95
= 1500 1
+ 95 1423
+ 131 1425
= 1503 1011
refl 1502
law 1505
subst 1504 1423 1391 1428 1506
spec 1333 79 1339
subst 1501 1502 1398 1507 1508
subst 1501 1398 1385 1407 1509
= 1290 747
refl 398
law 1512
subst 1511 397 1299 1373 1513
subst 1498 1499 1385 1510 1514
refl 1288
law 1516
subst 1497 398 1385 1515 1517
subst 1292 1451 1386 1496 1518
subst 1292 1386 1293 1450 1519
subst 1292 1293 594 1384 1520
= 1286 42
refl 1285
law 1523
subst 1522 131 398 122 1524
subst 1287 1288 594 1521 1525
= 1283 42
refl 1281
law 1528
subst 1527 184 131 122 1529
subst 1284 1285 594 1526 1530
= 1 1283
+ 189 5
+ 199 17
= 1534 1
+ 17 448
spec 782 123 783
+ 17 402
+ 123 1257
= 1539 124
= 213 255
spec 15 123 122
spec 1541 5 1542
refl 1538
law 1544
subst 1540 402 448 1543 1545
+ 199 1
+ 123 213
= 1547 1548
spec 341 123 342
spec 1549 5 1550
subst 1535 1538 1536 1546 1551
subst 1535 1536 751 1537 1552
spec 1541 17 1542
subst 1527 184 189 1554 1529
subst 1284 1533 751 1553 1555
subst 1532 1281 751 1556 1529
+ 79 189
= 1558 1
+ 17 1282
= 1560 25
refl 611
law 1562
subst 1561 184 189 1554 1563
+ 79 25
+ 17 213
= 1565 1566
all 1009
spec 34 123 122
spec 1568 5 1569
spec 1567 17 1570
subst 1559 611 751 1564 1571
= 1279 213
refl 1278
law 1574
subst 1573 18 600 613 1575
subst 1280 601 751 1572 1576
subst 1280 751 1281 1557 1577
subst 1280 1281 594 1531 1578
+ 1 184
= 1276 1580
refl 1273
law 1582
subst 1581 574 123 122 1583
subst 1277 1278 594 1579 1584
+ 1 959
+ 51 1586
= 1 1276
+ 51 747
+ 1589 600
+ 5 131
+ 51 1591
+ 1592 189
= 1593 1
+ 747 600
+ 51 1595
+ 1591 189
+ 51 1597
= 1598 1125
= 1597 1
+ 1 993
+ 131 189
+ 5 1602
= 1603 8
= 1602 1
+ 131 123
+ 17 1606
= 1607 25
spec 1319 17 1320
refl 998
law 1610
subst 1608 646 958 1609 1611
spec 1413 17 1414
subst 1605 998 959 1612 1613
refl 1601
law 1615
subst 1604 993 959 1614 1616
+ 1591 1
= 1618 1012
spec 22 95 252
spec 1619 600 1620
subst 1600 1601 1586 1617 1621
refl 1596
law 1623
subst 1599 1595 1586 1622 1624
+ 1592 1
+ 51 1618
= 1626 1627
spec 1170 747 1171
spec 1628 600 1629
subst 1594 1596 1587 1625 1630
+ 1589 18
+ 1592 184
= 1633 1626
refl 1632
law 1635
subst 1634 18 600 613 1636
= 1275 1
+ 1304 1
+ 51 131
+ 1640 5
= 1641 1
+ 51 1000
+ 51 1285
= 1644 1125
spec 1319 1 1320
refl 1643
law 1647
subst 1645 1000 747 1646 1648
+ 1640 1
= 1650 1307
spec 1170 95 1171
spec 1651 1 1652
subst 1642 1643 1589 1649 1653
= 1275 13
= 1274 1
= 1 1270
= 1270 1
+ 95 0
s 1659
+ 131 0
s 1661
= 1662 294
add0 95
law 1664
refl 1660
law 1666
subst 1663 1659 95 1665 1667
addS 95 0
law 1669
subst 1658 1660 573 1668 1670
refl 592
law 1672
subst 1657 592 573 1671 1673
subst 1656 592 1304 1321 1674
refl 574
law 1676
subst 1655 573 1304 1675 1677
subst 1638 1639 1589 1654 1678
subst 1581 574 1589 1679 1583
subst 1277 1632 1590 1637 1680
subst 1277 1590 1587 1631 1681
subst 1588 1273 1587 1682 1583
+ 603 1304
+ 751 1640
= 1685 1
+ 51 959
+ 1 1687
+ 5 1125
= 1689 1168
spec 34 1 122
spec 33 51 1691
spec 1690 959 1692
+ 600 1304
+ 1 1694
+ 189 1640
+ 5 1696
= 1697 8
= 1696 1
+ 51 958
+ 5 1700
+ 17 1125
+ 51 25
= 1702 1703
spec 765 51 766
spec 1704 958 1705
+ 17 1304
+ 5 1707
+ 123 1640
+ 17 1709
= 1710 25
spec 1190 95 1191
refl 1708
law 1713
subst 1711 1707 1700 1712 1714
spec 794 1304 795
subst 1699 1708 1701 1715 1716
subst 1699 1701 1687 1706 1717
refl 1695
law 1719
subst 1698 1694 1687 1718 1720
spec 804 1304 805
subst 1686 1695 1688 1721 1722
subst 1686 1688 1587 1693 1723
+ 603 592
+ 751 1270
= 1726 802
refl 1725
law 1728
subst 1727 592 1304 1321 1729
+ 1 1270
= 1271 1731
refl 593
law 1733
subst 1732 26 603 623 1734
subst 1272 1725 1684 1730 1735
subst 1272 1684 1587 1724 1736
subst 1272 1587 1273 1683 1737
subst 1272 1273 594 1585 1738
mp 595 1269 1739
mp 591 122 1740
intro 1741
gen 1742
mp 577 122 1743
intro 1744
dne 1745
intro 1746
= 339 1125
= 338 51
imp 1748 1749
+ 646 1
= 1751 8
= 646 5
imp 1752 1753
all 1754
spec 40 124 122
spec 1755 51 1756
spec 1750 51 1757
mp 571 1758 122
mp 572 1747 1759
intro 1760
+ 338 51
= 1762 1
+ 80 5
= 1764 1
subst 1765 91 258 306 122
+ 51 173
= 1 1764
+ 51 123
+ 1769 1
+ 51 79
+ 1771 5
= 1772 1
+ 51 338
= 1774 1125
spec 1541 1 1542
refl 1189
law 1777
subst 1775 124 173 1776 1778
+ 1771 1
+ 51 213
= 1780 1781
spec 1170 123 1171
spec 1782 1 1783
subst 1773 1189 1767 1779 1784
= 1764 13
= 80 1
spec 1541 51 1542
+ 79 51
= 1 1789
= 1789 1
+ 123 0
s 1792
+ 79 0
s 1794
= 1795 294
add0 123
law 1797
refl 1793
law 1799
subst 1796 1792 123 1798 1800
addS 123 0
law 1802
subst 1791 1793 552 1801 1803
refl 1195
law 1805
subst 1790 1195 552 1804 1806
subst 1787 1195 1769 1788 1807
refl 553
law 1809
subst 1786 552 1769 1808 1810
subst 1765 1770 1767 1785 1811
subst 1768 553 1767 1812 1810
+ 173 51
+ 229 51
= 1815 1
+ 1 1769
spec 1690 123 1692
+ 1 1195
+ 5 1789
= 1820 8
refl 1819
law 1822
subst 1821 1195 1769 1788 1823
+ 229 1
= 1825 214
spec 22 123 252
spec 1826 51 1827
subst 1816 1819 1817 1824 1828
subst 1816 1817 1767 1818 1829
= 1762 1205
refl 570
law 1832
subst 1831 124 173 1776 1833
subst 1763 1814 1767 1830 1834
subst 1763 1767 553 1813 1835
subst 1763 553 258 1766 1836
mp 571 1761 1837
mp 569 122 1838
intro 1839
gen 1840
mp 556 122 1841
intro 1842
dne 1843
intro 1844
mp 103 551 1845
intro 1846
intro 1847
intro 1848
intro 1849
gen 1850
gen 1851
gen 1852
gen 1853
gen 1854
intro 1855
* 184 5
= 1857 1
* 1 18
* 5 184
= 1860 1
* 1 17
+ 1862 61
* 5 123
* 5 17
+ 1864 1865
= 1866 1
+ 67 61
* 123 5
+ 1869 1865
+ 1869 1
= 1870 1871
spec 63 1 122
spec 62 5 1873
refl 1868
law 1875
subst 1872 61 56 1874 1876
+ 1 1865
= 1866 1878
spec 62 17 1873
refl 1863
law 1881
subst 1879 1862 67 1880 1882
subst 1867 1868 74 1877 1883
* 5 124
+ 1864 56
= 1885 1886
spec 71 1 122
spec 70 17 1888
spec 1887 5 1889
subst 1861 1863 74 1884 1890
* 184 1
* 1 184
= 1892 1893
spec 63 18 122
spec 1894 1 1895
subst 1858 1859 74 1891 1896
gen 1897
gen 1898
gen 1899
mp 78 1856 1900
intro 1901
+ 5 294
* 17 1903
* 17 294
+ 66 1905
= 1904 1906
imp 69 1907
all 1908
+ 1 0
* 5 1910
* 5 0
+ 56 1912
= 1911 1913
ind 69
+ 5 0
* 17 1916
= 1917 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1921 1922
* 17 0
= 1 1924
mul0 5
law 1926
refl 1912
law 1928
subst 1925 1912 0 1927 1929
refl 1920
law 1931
subst 1923 0 1912 1930 1932
= 1 1921
add0 56
law 1935
subst 1934 1920 56 1936 1932
subst 1919 1920 1913 1933 1937
= 1917 67
add0 1
law 1940
refl 1911
law 1942
subst 1939 1910 1 1941 1943
subst 1918 56 1913 1938 1944
mp 1914 1915 1945
+ 17 6
* 123 1947
= 1948 1
* 17 9
s 18
* 123 1951
= 1952 1
+ 65 17
* 123 18
+ 1955 123
= 1956 1
+ 68 17
* 123 17
+ 1959 1869
+ 1960 123
= 1961 1
+ 67 17
+ 66 1963
+ 1869 123
+ 1959 1965
+ 1959 1
= 1966 1967
* 123 6
= 1 1969
mulS 17 1
law 1971
refl 1905
law 1973
subst 1970 1905 1963 1972 1974
refl 1964
law 1976
subst 1968 1963 1905 1975 1977
+ 1960 1
+ 1959 1871
= 1979 1980
* 79 123
+ 1982 5
+ 1983 1
+ 1982 8
= 1984 1985
all 1986
spec 23 66 122
spec 1987 67 1988
spec 1981 17 1989
subst 1962 1964 1906 1978 1990
= 1956 173
refl 1954
law 1993
subst 1992 65 68 122 1994
subst 1957 1958 1906 1991 1995
mulS 17 8
law 1997
subst 1953 1954 1906 1996 1998
* 123 1
= 1948 2000
addS 5 1
law 2002
refl 1904
law 2004
subst 2001 1903 9 2003 2005
subst 1949 1950 1906 1999 2006
intro 2007
gen 2008
mp 1909 1946 2009
gen 2010
gen 2011
mp 72 1902 2012
intro 2013
* 5 294
* 294 5
= 2015 2016
imp 62 2017
all 2018
* 1 0
= 2020 48
ind 62
= 1912 1
* 0 5
= 1 2024
spec 49 1 122
refl 48
law 2027
subst 2025 48 0 2026 2028
mul0 1
law 2030
subst 2023 0 48 2029 2031
mp 2021 2022 2032
* 17 6
= 2034 1
+ 56 5
+ 66 17
= 2037 1
+ 61 5
* 6 17
= 1 2040
spec 59 1 122
spec 58 5 2042
refl 2016
law 2044
subst 2041 2016 2039 2043 2045
= 2037 42
refl 2036
law 2048
subst 2047 56 61 122 2049
subst 2038 2039 2016 2046 2050
mulS 5 1
law 2052
subst 2035 2036 2016 2051 2053
intro 2054
gen 2055
mp 2019 2033 2056
gen 2057
mp 64 2014 2058
intro 2059
* 6 294
+ 2015 294
= 2061 2062
imp 58 2063
all 2064
* 294 0
+ 2020 0
= 2066 2067
ind 58
* 6 0
= 2070 1
= 0 1
+ 1912 0
= 1 2073
add0 2020
law 2075
refl 2067
law 2077
subst 2074 2067 2020 2076 2078
= 1 1912
refl 2020
law 2081
subst 2080 2020 0 2031 2082
subst 2072 2020 2067 2079 2083
mul0 294
law 2085
subst 2071 0 2067 2084 2086
mp 2068 2069 2087
s 17
* 2089 6
= 2090 1
+ 55 6
* 2089 5
+ 2093 2089
= 2094 1
+ 57 6
+ 66 5
+ 2097 2089
= 2098 1
+ 57 5
s 2100
+ 2097 17
s 2102
= 2103 1
+ 2036 1
s 2105
+ 2037 5
s 2107
= 2108 1
+ 2036 294
+ 2037 6
+ 1 6
= 2111 2112
= 1 2034
refl 2015
law 2115
subst 2114 2015 2036 2053 2116
refl 2110
law 2118
subst 2113 2036 2015 2117 2119
= 1 2111
addS 2036 1
law 2122
subst 2121 2110 2106 2123 2119
subst 2109 2110 2062 2120 2124
= 2103 294
+ 2097 1
+ 1922 5
= 2127 2128
+ 1959 5
+ 2130 1
+ 1967 5
= 2131 2132
all 2133
spec 29 56 122
spec 2134 1 2135
spec 2129 5 2136
refl 2101
law 2138
subst 2126 2100 2105 2137 2139
subst 2104 2106 2062 2125 2140
addS 57 5
law 2142
subst 2099 2101 2062 2141 2143
+ 1 2089
= 2094 2145
refl 2092
law 2147
subst 2146 55 57 122 2148
subst 2095 2096 2062 2144 2149
mulS 6 1
law 2151
subst 2091 2092 2062 2150 2152
intro 2153
gen 2154
mp 2065 2088 2155
gen 2156
mp 60 2060 2157
intro 2158
* 51 294
= 2160 294
imp 53 2161
all 2162
* 51 0
= 2164 0
ind 53
mul0 51
law 2167
mp 2165 2166 2168
* 51 6
= 2170 1
+ 52 51
+ 263 51
= 2173 1
+ 52 0
s 2175
+ 263 0
s 2177
= 2178 1
s 52
s 263
= 2181 294
refl 2180
law 2183
subst 2182 52 1 122 2184
= 2178 294
add0 52
law 2187
refl 2176
law 2189
subst 2186 2175 52 2188 2190
subst 2179 2180 294 2185 2191
addS 52 0
law 2193
subst 2174 2176 294 2192 2194
mulS 51 1
law 2196
subst 2171 2172 294 2195 2197
intro 2198
gen 2199
mp 2163 2169 2200
mp 54 2159 2201
intro 2202
* 0 294
= 2204 0
imp 49 2205
all 2206
* 0 0
= 2208 0
ind 49
mul0 0
law 2211
mp 2209 2210 2212
* 0 6
= 2214 1
+ 48 0
+ 2024 0
= 2217 1
add0 48
law 2219
subst 2218 48 0 122 2220
mulS 0 1
law 2222
subst 2215 2216 0 2221 2223
intro 2224
gen 2225
mp 2207 2213 2226
mp 50 2203 2227
intro 2228
= 124 25
= 123 17
imp 2230 2231
= 213 8
= 79 5
imp 2233 2234
all 2235
spec 40 17 122
spec 2236 5 2237
spec 2232 1 2238
= 402 1
= 448 1
spec 15 1 122
spec 14 5 2242
subst 2241 13 8 2243 122
subst 2240 42 8 2244 516
mp 36 2239 2245
intro 2246
gen 2247
gen 2248
gen 2249
mp 47 2229 2250
intro 2251
+ 17 294
= 2253 1903
imp 2254 37
imp 38 2255
all 2256
= 1916 1910
= 5 1
imp 2258 2259
ind 38
= 17 1
+ 17 0
= 2263 1
subst 2264 1910 1 1941 122
= 1 2263
add0 5
law 2267
refl 1916
law 2269
subst 2266 1916 5 2268 2270
subst 2262 1916 1 2265 2271
intro 2272
mp 2260 2261 2273
s 25
= 2275 9
inj 25 8
law 2277
s 402
= 2279 1
+ 123 6
= 2281 1
subst 2282 1903 9 2003 122
= 1 2281
addS 17 1
law 2285
refl 2253
law 2287
subst 2284 2253 2275 2286 2288
subst 2280 2253 9 2283 2289
mp 2276 2278 2290
mp 36 122 2291
intro 2292
intro 2293
gen 2294
mp 2257 2274 2295
gen 2296
gen 2297
mp 41 2252 2298
intro 2299
= 1278 1
= 1281 1
+ 600 1
spec 794 1 795
= 1281 13
refl 19
law 2306
subst 2305 18 600 613 2307
subst 2302 2303 31 2304 2308
= 1 1281
+ 184 1
= 2311 780
spec 341 5 342
spec 2312 1 2313
subst 2310 19 20 2314 2307
subst 2301 19 31 2309 2315
gen 2316
gen 2317
gen 2318
mp 35 2300 2319
intro 2320
spec 341 1 342
spec 714 5 2322
subst 605 26 597 2323 621
= 1278 124
= 25 42
spec 15 5 122
spec 2326 1 2327
refl 20
law 2329
subst 2325 8 13 2328 2330
subst 2301 597 26 2324 2331
subst 2302 20 26 2332 2314
gen 2333
gen 2334
gen 2335
mp 30 2321 2336
intro 2337
+ 18 294
+ 17 1903
= 2339 2340
imp 21 2341
all 2342
+ 8 0
+ 5 1910
= 2344 2345
ind 21
+ 18 0
= 2348 1
= 18 25
= 1 1916
refl 1910
law 2352
subst 2351 1910 1 1941 2353
refl 8
law 2355
subst 2350 1 1910 2354 2356
add0 8
law 2358
subst 2349 8 2345 2357 2359
mp 2346 2347 2360
+ 184 6
= 2362 1
s 19
s 1281
= 2365 1
s 20
s 1278
= 2368 1
+ 17 9
+ 123 1951
= 2371 124
= 1 1947
refl 1903
law 2374
subst 2373 1903 9 2003 2375
refl 2370
law 2377
subst 2372 9 1903 2376 2378
= 1 2371
addS 17 8
law 2381
subst 2380 2370 2367 2382 2378
subst 2369 2370 2340 2379 2383
= 2365 294
refl 2364
law 2386
subst 2385 19 20 122 2387
subst 2366 2367 2340 2384 2388
addS 18 1
law 2390
subst 2363 2364 2340 2389 2391
intro 2392
gen 2393
mp 2343 2361 2394
gen 2395
gen 2396
mp 24 2338 2397
intro 2398
+ 294 5
= 1903 2400
imp 14 2401
all 2402
= 1910 2
ind 14
= 1916 1
+ 0 5
= 1 2407
spec 3 1 122
refl 2
law 2410
subst 2408 2 1 2409 2411
subst 2406 1 2 2412 1941
mp 2404 2405 2413
= 1947 1
= 1951 1
s 13
+ 6 17
= 1 2418
spec 11 1 122
spec 10 5 2420
refl 2400
law 2422
subst 2419 2400 2417 2421 2423
= 1951 294
refl 9
law 2426
subst 2425 8 13 122 2427
subst 2416 2417 2400 2424 2428
subst 2415 9 2400 2429 2003
intro 2430
gen 2431
mp 2403 2414 2432
gen 2433
mp 16 2399 2434
intro 2435
+ 6 294
s 1903
= 2437 2438
imp 10 2439
all 2440
+ 294 0
s 1910
= 2442 2443
ind 10
+ 6 0
= 2446 1
= 6 294
refl 294
law 2449
subst 2448 1 1910 2354 2450
add0 294
law 2452
subst 2447 294 2443 2451 2453
mp 2444 2445 2454
+ 2089 6
= 2456 1
s 7
+ 2089 5
s 2459
= 2460 1
s 9
s 1951
= 2463 294
refl 2462
law 2465
subst 2464 9 1903 2376 2466
= 2460 294
refl 2458
law 2469
subst 2468 7 9 122 2470
subst 2461 2462 2438 2467 2471
addS 6 1
law 2473
subst 2457 2458 2438 2472 2474
intro 2475
gen 2476
mp 2441 2455 2477
gen 2478
mp 12 2436 2479
intro 2480
+ 0 294
= 2482 294
imp 3 2483
all 2484
+ 0 0
= 2486 0
ind 3
add0 0
law 2489
mp 2487 2488 2490
+ 0 6
= 2492 1
s 2
s 2407
= 2495 294
refl 2494
law 2497
subst 2496 2 1 122 2498
addS 0 1
law 2500
subst 2493 2494 294 2499 2501
intro 2502
gen 2503
mp 2485 2491 2504
mp 4 2481 2505"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + n2)) → (((n3 + n4) = n0) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n0) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + n2)) → (((n3 + n4) = n0) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ (Nat.succ 0)))) → (((∃ n5 : Nat, ((n3 + n5) = n1)) → ((∃ n5 : Nat, ((n3 + n5) = n4)) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n0)))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n0))))))))))))) :=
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
