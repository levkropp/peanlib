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
  peanis_table% "v n2
z
= 0 1
v n1
v n3
= 3 4
imp 2 5
s 1
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
s 0
+ 15 8
= 16 4
imp 17 11
all 18
imp 19 11
* 4 8
+ 21 0
v n4
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
= 8 3
imp 2 35
s 3
+ 37 8
= 38 4
imp 39 11
all 40
imp 41 11
+ 21 3
= 43 0
imp 44 11
all 45
imp 46 11
imp 47 11
imp 42 48
imp 49 11
imp 14 50
imp 51 11
imp 36 52
imp 53 11
imp 54 35
imp 34 55
all 56
all 57
all 58
all 59"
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
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 0
= 1 17
imp 310 311
= 190 17
imp 313 76
all 314
imp 315 76
+ 63 5
= 317 94
imp 318 76
all 319
imp 320 76
imp 321 76
imp 200 322
imp 323 76
imp 316 324
imp 325 76
imp 312 326
imp 327 76
= 228 17
imp 329 76
all 330
imp 331 76
imp 332 311
imp 328 333
all 334
all 335
all 336
imp 262 76
= 1 5
hyp
imp 262 339
= 292 17
imp 342 76
all 343
imp 344 76
imp 345 76
imp 291 346
imp 347 76
imp 268 348
imp 349 76
imp 341 350
imp 351 76
= 94 0
imp 353 311
= 190 109
imp 355 76
all 356
imp 357 76
= 7 109
imp 359 76
all 360
imp 361 76
* 109 1
+ 363 5
= 364 94
imp 365 76
all 366
imp 367 76
imp 368 76
imp 362 369
imp 370 76
imp 358 371
imp 372 76
imp 354 373
imp 374 76
= 228 109
imp 376 76
all 377
imp 378 76
imp 379 311
imp 375 380
imp 310 286
= 317 109
imp 383 76
all 384
imp 385 76
imp 386 76
imp 200 387
imp 388 76
imp 316 389
imp 390 76
imp 382 391
imp 392 76
= 205 17
imp 394 76
all 395
imp 396 76
imp 397 286
imp 393 398
all 399
spec 336 5 340
spec 400 17 401
spec 381 1 402
mp 352 403 340
mp 282 340 340
intro 405
intro 406
mp 284 340 407
intro 408
dne 409
= 0 17
imp 411 76
= 2 94
imp 413 76
all 414
imp 415 76
= 0 1
imp 417 76
imp 418 194
imp 84 419
spec 183 0 340
spec 420 17 421
spec 84 17 340
mp 416 422 423
refl 0
law 425
subst 164 0 17 340 426
mp 262 340 427
intro 428
mp 412 424 429
mp 268 410 430
mp 272 340 340
intro 432
intro 433
mp 280 431 434
intro 435
dne 436
mp 272 404 437
mp 339 340 438
intro 439
mp 341 340 340
intro 441
intro 442
mp 351 340 443
intro 444
dne 445
mp 262 446 340
mp 339 340 447
intro 448
mp 338 440 449
intro 450
dne 451
intro 452
intro 453
gen 454
gen 455
gen 456
gen 457
intro 458
= 17 17
imp 310 460
+ 63 94
= 462 94
imp 463 76
all 464
imp 465 76
imp 466 76
imp 332 467
imp 468 76
imp 316 469
imp 470 76
imp 461 471
imp 472 76
= 5 109
imp 353 474
= 142 109
imp 476 76
all 477
imp 478 76
+ 363 17
= 480 206
imp 481 76
all 482
imp 483 76
imp 484 76
imp 479 485
imp 486 76
imp 358 487
imp 488 76
imp 475 489
imp 490 76
= 1 109
imp 353 492
= 364 206
imp 494 76
all 495
imp 496 76
imp 497 76
imp 362 498
imp 499 76
imp 358 500
imp 501 76
imp 493 502
imp 503 76
imp 504 86
imp 491 505
all 506
= 5 206
imp 262 508
v n6
= 274 510
imp 511 76
all 512
imp 513 76
imp 514 76
imp 272 515
imp 516 76
imp 268 517
imp 518 76
imp 509 519
imp 520 76
= 1 206
imp 262 522
= 292 510
imp 524 76
all 525
imp 526 76
imp 527 76
imp 291 528
imp 529 76
imp 268 530
imp 531 76
imp 523 532
imp 533 76
imp 534 86
imp 521 535
all 536
all 537
spec 308 17 340
spec 538 5 539
spec 507 1 540
spec 305 17 541
mp 328 542 340
refl 17
law 544
intro 545
mp 461 340 546
mp 332 340 340
* 5 0
+ 549 17
= 550 17
spec 464 0 340
* 17 0
+ 553 94
= 554 1
+ 0 17
spec 3 17 340
+ 1 94
= 554 558
mul0 5
law 560
refl 550
law 562
subst 559 549 0 561 563
subst 555 556 17 557 564
mp 551 552 565
intro 566
mp 466 548 567
intro 568
intro 569
mp 470 547 570
intro 571
mp 473 543 572
intro 573
intro 574
gen 575
gen 576
gen 577
mp 337 459 578
intro 579
imp 379 276
imp 581 76
= 94 17
imp 232 482
imp 584 76
imp 583 76
imp 86 586
= 205 206
imp 588 76
all 589
imp 590 76
+ 243 94
= 592 206
imp 593 76
imp 591 594
imp 595 76
+ 207 1
= 597 510
imp 598 76
all 599
imp 600 76
* 206 17
+ 602 109
= 603 510
imp 604 76
imp 601 605
imp 606 76
= 7 510
imp 608 76
all 609
imp 610 76
* 206 5
+ 612 1
= 613 510
imp 614 76
imp 611 615
imp 616 76
= 109 1
imp 618 76
imp 37 619
imp 620 76
imp 617 621
imp 607 622
s 510
+ 624 1
v n7
= 625 626
imp 627 76
all 628
imp 629 76
* 510 94
+ 631 206
= 632 626
imp 633 76
imp 630 634
imp 635 76
= 7 626
imp 637 76
all 638
imp 639 76
* 510 5
+ 641 1
= 642 626
imp 643 76
imp 640 644
imp 645 76
= 206 1
imp 647 76
imp 249 648
imp 649 76
imp 646 650
imp 636 651
all 652
v n8
= 228 654
imp 655 76
all 656
imp 657 76
* 626 109
+ 659 17
= 660 654
imp 661 76
imp 658 662
imp 663 76
= 7 654
imp 665 76
all 666
imp 667 76
* 626 5
+ 669 1
= 670 654
imp 671 76
imp 668 672
imp 673 76
= 109 5
imp 675 251
imp 676 76
imp 674 677
imp 664 678
all 679
all 680
v n9
= 228 682
imp 683 76
all 684
imp 685 76
* 654 94
+ 687 17
= 688 682
imp 689 76
imp 686 690
imp 691 76
= 7 682
imp 693 76
all 694
imp 695 76
* 654 5
+ 697 1
= 698 682
imp 699 76
imp 696 700
imp 701 76
imp 702 253
imp 692 703
all 704
all 705
all 706
v n10
= 234 708
imp 709 76
imp 232 710
imp 711 76
= 244 708
imp 713 76
imp 242 714
imp 715 76
imp 716 253
imp 712 717
all 718
all 719
all 720
all 721
spec 260 206 340
spec 722 109 723
spec 707 5 724
spec 681 94 725
spec 653 1 726
spec 623 17 727
mp 596 728 340
mp 585 729 340
mp 583 340 340
intro 731
intro 732
mp 587 730 733
intro 734
dne 735
intro 736
mp 232 340 340
mp 481 738 340
intro 739
mp 585 737 740
mp 583 340 741
intro 742
gen 743
mp 483 340 744
intro 745
dne 746
intro 747
mp 484 340 340
intro 749
intro 750
mp 486 340 751
intro 752
dne 753
mp 484 748 754
intro 755
mp 479 340 340
intro 757
intro 758
mp 486 340 759
intro 760
dne 761
mp 479 756 762
intro 763
mp 488 340 340
intro 765
intro 766
mp 490 340 767
intro 768
dne 769
= 0 94
imp 771 76
= 2 109
imp 773 76
all 774
imp 775 76
spec 420 94 421
spec 84 94 340
mp 776 777 778
subst 164 0 94 340 426
mp 353 340 780
intro 781
mp 772 779 782
mp 358 770 783
mp 487 764 784
intro 785
mp 379 340 340
mp 275 787 340
intro 788
mp 582 786 789
mp 37 340 790
intro 791
gen 792
mp 277 340 793
intro 794
dne 795
intro 796
mp 278 340 340
intro 798
intro 799
mp 280 340 800
intro 801
dne 802
mp 278 797 803
intro 804
mp 280 340 434
intro 806
dne 807
mp 272 805 808
intro 809
mp 281 810 431
mp 86 340 811
intro 812
mp 287 340 340
intro 814
intro 815
mp 302 340 816
intro 817
dne 818
mp 262 819 340
refl 1
law 821
subst 339 1 94 820 822
mp 264 340 340
intro 824
intro 825
mp 284 340 826
intro 827
dne 828
mp 262 829 340
subst 250 94 1 823 830
mp 86 340 831
intro 832
mp 338 813 833
intro 834
dne 835
intro 836
intro 837
gen 838
gen 839
gen 840
gen 841
mp 309 580 842
intro 843
= 206 166
imp 845 76
all 846
= 190 206
imp 848 76
all 849
imp 850 76
spec 195 109 340
= 190 227
imp 853 76
all 854
imp 855 76
= 190 204
imp 857 76
all 858
imp 859 76
= 205 5
imp 861 76
all 862
imp 863 76
imp 864 194
imp 860 865
imp 90 194
imp 316 867
all 868
spec 107 189 340
spec 869 141 870
spec 866 109 871
= 190 6
imp 873 76
all 874
imp 875 76
imp 84 876
spec 148 0 340
spec 877 17 878
mp 416 879 423
mp 856 872 880
intro 738
intro 882
mp 237 340 883
intro 884
dne 885
mp 232 881 886
mp 851 852 887
= 109 17
imp 249 76
imp 889 890
imp 891 76
= 205 6
imp 893 76
all 894
imp 895 76
* 166 109
+ 897 94
= 898 510
imp 899 76
imp 896 900
imp 901 76
* 166 17
+ 903 5
= 904 510
imp 905 76
imp 146 906
imp 907 76
= 95 206
imp 909 76
all 910
imp 911 76
+ 206 1
= 913 94
imp 914 76
all 915
imp 916 76
+ 510 1
= 918 5
imp 919 76
all 920
imp 921 76
= 8 510
imp 923 76
all 924
imp 925 76
imp 926 647
imp 922 927
spec 187 109 340
spec 928 17 929
= 228 141
imp 931 76
all 932
imp 933 76
* 6 94
+ 935 17
= 936 626
+ 51 109
= 938 626
= 8 109
imp 940 76
all 941
imp 942 76
imp 939 943
imp 937 944
imp 934 945
= 205 227
imp 947 76
all 948
imp 949 76
* 141 5
+ 951 94
= 952 654
* 141 1
+ 954 206
= 955 654
imp 956 177
imp 953 957
imp 950 958
all 959
= 597 204
imp 961 76
all 962
imp 963 76
* 227 5
+ 965 109
= 966 682
* 227 1
+ 968 17
= 969 682
imp 970 177
imp 967 971
imp 964 972
all 973
all 974
= 213 708
= 216 708
imp 977 177
imp 976 978
imp 211 979
all 980
all 981
all 982
v n11
= 213 984
= 216 984
imp 986 177
imp 985 987
imp 211 988
all 989
all 990
all 991
all 992
spec 225 510 340
spec 993 1 994
spec 983 5 995
spec 975 94 996
spec 960 17 997
spec 946 109 998
mp 146 999 340
mp 905 1000 340
mp 899 1001 340
mp 917 930 1002
= 597 141
imp 1004 76
all 1005
imp 1006 76
* 6 206
+ 1008 109
= 1009 626
+ 51 17
= 1011 626
imp 1012 926
imp 1010 1013
imp 1007 1014
= 625 227
imp 1016 76
all 1017
imp 1018 76
+ 951 206
= 1020 654
+ 954 94
= 1022 654
imp 1023 177
imp 1021 1024
imp 1019 1025
all 1026
s 626
+ 1028 1
= 1029 204
imp 1030 76
all 1031
imp 1032 76
+ 965 510
= 1034 682
imp 1035 971
imp 1033 1036
all 1037
all 1038
spec 983 94 995
spec 1039 5 1040
spec 1027 109 1041
spec 1015 17 1042
mp 896 1043 340
mp 899 1044 340
mp 905 1045 340
mp 912 1003 1046
mp 889 340 1047
+ 897 5
= 898 1049
+ 1 109
= 1051 42
imp 1052 889
+ 1 206
= 1054 13
= 206 5
imp 1055 1056
all 1057
spec 46 94 340
spec 1058 5 1059
spec 1053 897 1060
= 1009 1
= 626 1
= 936 1011
refl 109
law 1065
subst 522 109 17 1047 1066
refl 904
law 1068
subst 1064 17 109 1067 1069
= 1 936
subst 1071 904 510 340 1069
subst 1063 904 1049 1070 1072
subst 1062 510 1049 1073 340
mp 1050 1061 1074
mp 249 1048 1075
intro 1076
intro 1077
mp 905 340 340
intro 1079
intro 1080
mp 907 340 1081
intro 1082
dne 1083
mp 905 1078 1084
intro 1085
mp 146 340 340
intro 1087
intro 1088
mp 907 340 1089
intro 1090
dne 1091
mp 146 1086 1092
intro 1093
= 228 5
imp 1095 76
all 1096
imp 1097 76
* 1 94
+ 1099 17
= 1100 626
imp 1101 76
imp 1098 1102
imp 1103 76
subst 1104 206 166 340 340
mp 908 1094 1105
intro 1106
mp 899 340 340
intro 1108
intro 1109
mp 901 340 1110
intro 1111
dne 1112
mp 899 1107 1113
intro 1114
mp 896 340 340
intro 1116
intro 1117
mp 901 340 1118
intro 1119
dne 1120
mp 896 1115 1121
intro 1122
= 597 5
imp 1124 76
all 1125
imp 1126 76
* 1 206
+ 1128 109
= 1129 626
imp 1130 76
imp 1127 1131
imp 1132 76
subst 1133 206 166 340 340
mp 902 1123 1134
mp 892 340 1135
intro 1136
gen 1137
mp 847 888 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
gen 1146
gen 1147
gen 1148
mp 261 844 1149
intro 1150
* 207 17
+ 1152 109
s 1153
+ 1154 1
= 1155 1153
imp 1156 76
all 1157
imp 1158 76
spec 154 213 340
* 207 5
+ 1161 94
+ 1162 1
= 1163 1153
imp 1164 76
all 1165
imp 1166 76
= 1155 1162
imp 1168 76
all 1169
imp 1170 76
* 624 94
+ 1172 206
s 1173
+ 1174 1
* 624 17
+ 1176 109
= 1175 1177
imp 1178 76
all 1179
imp 1180 76
+ 1177 1
= 1182 5
imp 1183 76
all 1184
imp 1185 76
= 1175 5
imp 1187 76
all 1188
imp 1189 76
imp 1186 1190
imp 1181 1191
* 1028 109
+ 1193 510
s 1194
+ 1195 1
= 1196 17
imp 1197 76
all 1198
imp 1199 76
= 1196 5
imp 1201 76
all 1202
imp 1203 76
imp 90 1204
imp 1200 1205
all 1206
s 213
spec 107 1208 340
spec 1207 216 1209
spec 1192 213 1210
+ 1152 207
+ 1212 1
= 1213 1162
imp 1214 76
all 1215
imp 1216 76
= 1155 1212
imp 1218 76
all 1219
imp 1220 76
+ 1172 624
= 1175 1222
imp 1223 76
all 1224
imp 1225 76
+ 1222 1
= 1227 5
imp 1228 76
all 1229
imp 1230 76
imp 1231 1190
imp 1226 1232
+ 212 204
spec 1207 1234 1209
spec 1233 216 1235
+ 1152 204
+ 1237 1
= 1238 1212
imp 1239 76
all 1240
imp 1241 76
= 1155 1237
imp 1243 76
all 1244
imp 1245 76
+ 1172 207
= 1175 1247
imp 1248 76
all 1249
imp 1250 76
+ 1247 1
= 1252 5
imp 1253 76
all 1254
imp 1255 76
imp 1256 1190
imp 1251 1257
+ 212 227
spec 1207 1259 1209
spec 1258 1234 1260
= 1208 1259
= 1154 1
imp 1263 1190
spec 92 1208 340
spec 1264 1259 1265
= 1 1237
addS 212 94
law 1268
refl 1259
law 1270
subst 1267 1259 1208 1269 1271
mp 1262 1266 1272
mp 1246 1261 1273
+ 1152 1
= 1275 1152
imp 1276 76
all 1277
imp 1278 76
+ 1172 1
= 1280 1172
imp 1281 76
all 1282
imp 1283 76
+ 1172 5
= 1252 1285
imp 1286 76
all 1287
imp 1288 76
imp 1127 1289
imp 1284 1290
+ 1193 1
= 1292 1193
imp 1293 76
all 1294
imp 1295 76
+ 1193 17
+ 1297 1
+ 1193 5
= 1298 1299
imp 1300 76
all 1301
imp 1302 76
imp 90 1303
imp 1296 1304
all 1305
s 654
* 1307 206
+ 1308 1
= 1309 94
imp 1310 76
all 1311
imp 1312 76
+ 1308 17
+ 1314 1
= 1315 117
imp 1316 76
all 1317
imp 1318 76
imp 90 1319
imp 1313 1320
all 1321
all 1322
spec 126 212 340
spec 1323 212 1324
spec 1306 227 1325
spec 1291 204 1326
spec 79 212 340
mp 1279 1327 1328
mp 211 1329 340
mp 1242 1274 1330
mp 1221 1236 1331
+ 1161 1
= 1333 1162
imp 1334 76
all 1335
imp 1336 76
= 1213 1161
imp 1338 76
all 1339
imp 1340 76
= 1227 1176
imp 1342 76
all 1343
imp 1344 76
+ 1176 1
= 1346 5
imp 1347 76
all 1348
imp 1349 76
imp 1350 1231
imp 1345 1351
+ 1193 1028
+ 1353 1
= 1354 17
imp 1355 76
all 1356
imp 1357 76
= 1354 5
imp 1359 76
all 1360
imp 1361 76
imp 90 1362
imp 1358 1363
all 1364
spec 107 1234 340
spec 1365 215 1366
spec 1352 216 1367
* 207 141
+ 1369 1
= 1370 1161
imp 1371 76
all 1372
imp 1373 76
= 1213 1369
imp 1375 76
all 1376
imp 1377 76
* 624 227
= 1227 1379
imp 1380 76
all 1381
imp 1382 76
+ 1379 1
= 1384 5
imp 1385 76
all 1386
imp 1387 76
imp 1388 1231
imp 1383 1389
* 204 6
spec 1365 1391 1366
spec 1390 215 1392
= 1234 1391
= 1212 1
imp 1395 1231
spec 92 1234 340
spec 1396 1391 1397
= 1 1369
mulS 204 5
law 1400
refl 1391
law 1402
subst 1399 1391 1234 1401 1403
mp 1394 1398 1404
mp 1378 1393 1405
= 597 207
imp 1407 76
all 1408
imp 1409 76
= 625 624
imp 1411 76
all 1412
imp 1413 76
* 624 5
= 1384 1415
imp 1416 76
all 1417
imp 1418 76
imp 1098 1419
imp 1414 1420
= 1029 1028
imp 1422 76
all 1423
imp 1424 76
* 1028 17
+ 1426 1
* 1028 5
= 1427 1428
imp 1429 76
all 1430
imp 1431 76
imp 90 1432
imp 1425 1433
all 1434
+ 1307 1
= 1436 94
imp 1437 76
all 1438
imp 1439 76
* 1307 17
+ 1441 1
= 1442 130
imp 1443 76
all 1444
imp 1445 76
imp 90 1446
imp 1440 1447
all 1448
all 1449
spec 139 204 340
spec 1450 204 1451
spec 1435 6 1452
spec 1421 1 1453
spec 79 204 340
mp 1410 1454 1455
mp 159 1456 340
mp 1374 1406 1457
mp 1341 1368 1458
= 216 216
spec 1335 17 340
refl 216
law 1462
mp 1460 1461 1463
intro 1464
mp 1337 1459 1465
mp 1217 1332 1466
mp 1171 1211 1467
= 216 213
= 1162 1
imp 1470 1186
spec 92 216 340
spec 1471 213 1472
= 1 1153
refl 213
law 1475
subst 1474 213 206 340 1476
subst 1470 206 213 1477 340
mp 1469 1473 1478
mp 1167 1468 1479
mp 1159 1160 1480
intro 1481
imp 177 76
spec 202 1 340
spec 201 5 1484
mp 1483 1485 340
mp 159 1482 1486
intro 1487
dne 1488
intro 1489
intro 1490
intro 1491
gen 1492
gen 1493
gen 1494
gen 1495
gen 1496
gen 1497
mp 226 1151 1498
intro 1499
imp 339 76
spec 183 1 340
spec 182 5 1502
imp 103 76
= 8 94
imp 1505 76
all 1506
imp 1507 76
imp 1504 1508
spec 179 5 340
spec 1509 1 1510
mp 173 1511 340
mp 177 1503 1512
imp 250 103
spec 92 5 340
spec 1514 1 1515
subst 339 1 5 340 822
mp 86 1516 1517
mp 90 340 1518
intro 1519
mp 1501 1513 1520
intro 1521
gen 1522
gen 1523
mp 203 1500 1524
intro 1525
spec 171 1 340
imp 194 418
spec 162 0 340
spec 1528 1 1529
mp 194 1530 340
subst 339 1 0 340 822
mp 417 1531 1532
intro 1533
mp 165 1527 1534
intro 1535
gen 1536
mp 196 1526 1537
intro 1538
= 142 17
imp 1540 76
all 1541
imp 1542 76
spec 154 5 340
imp 90 1098
imp 332 1545
imp 90 864
imp 397 1547
all 1548
spec 107 6 340
spec 1549 1 1550
spec 1546 5 1551
imp 251 1098
imp 103 1553
spec 183 5 340
spec 1554 1 1555
mp 90 1556 340
mp 160 1557 340
mp 159 1552 1558
mp 177 1559 340
mp 1543 1544 1560
intro 1561
dne 1562
intro 1563
intro 1564
gen 1565
gen 1566
mp 188 1539 1567
intro 1568
mp 165 1527 340
= 205 94
imp 1571 76
all 1572
imp 1573 76
spec 1572 1 340
+ 204 5
= 1576 1
= 1 115
refl 117
law 1579
subst 1578 117 17 340 1580
subst 286 17 117 1581 545
= 1576 110
refl 5
law 1584
subst 311 5 166 340 1585
+ 189 558
+ 94 166
+ 109 6
= 1 1589
= 1589 1
+ 94 190
+ 189 5
+ 109 1593
= 1594 1
+ 189 95
+ 109 5
+ 189 1597
= 1598 190
= 110 1051
spec 15 94 340
spec 1600 1 1601
refl 1596
law 1603
subst 1599 95 558 1602 1604
+ 109 190
+ 189 110
= 1606 1607
+ 206 8
+ 5 913
= 1609 1610
all 1611
spec 34 94 340
spec 1612 189 1613
spec 1608 1 1614
subst 1595 1596 1587 1605 1615
= 1589 110
= 6 1
+ 1 189
spec 15 1 340
spec 14 189 1620
+ 5 189
= 1 1622
= 1622 1
+ 1 0
s 1625
+ 5 0
s 1627
= 1628 166
add0 1
law 1630
refl 1626
law 1632
subst 1629 1625 1 1631 1633
addS 1 0
law 1635
subst 1624 1626 166 1634 1636
refl 1619
law 1638
subst 1623 1619 166 1637 1639
subst 1618 1619 190 1621 1640
refl 1588
law 1642
subst 1617 166 190 1641 1643
subst 1591 1592 1587 1616 1644
subst 1590 1588 1587 1645 1643
+ 189 94
+ 1647 1
+ 189 109
+ 1649 5
= 1650 1
+ 1649 1
= 1652 1607
+ 1593 1
+ 189 8
= 1654 1655
all 1656
spec 23 189 340
spec 1657 94 1658
spec 1653 1 1659
subst 1651 1596 1587 1605 1660
= 1576 13
= 204 1
+ 94 189
spec 1600 189 1601
+ 109 189
= 1 1666
= 1666 1
+ 94 0
s 1669
+ 109 0
s 1671
= 1672 166
add0 94
law 1674
refl 1670
law 1676
subst 1673 1669 94 1675 1677
addS 94 0
law 1679
subst 1668 1670 227 1678 1680
refl 1664
law 1682
subst 1667 1664 227 1681 1683
subst 1663 1664 1647 1665 1684
refl 228
law 1686
subst 1662 227 1647 1685 1687
subst 1577 1648 1587 1661 1688
subst 1577 1587 1588 1646 1689
subst 1583 166 5 1586 1690
subst 1577 117 17 1582 1691
mp 329 1575 1692
intro 1693
mp 1574 340 1694
intro 1695
gen 1696
mp 169 1570 1697
intro 1698
dne 1699
mp 332 340 1700
intro 1701
= 94 1
= 94 95
= 1 1669
+ 17 0
add0 17
law 1707
refl 1706
law 1709
subst 1705 1706 17 1708 1710
subst 1704 0 1 1532 1711
subst 1703 25 5 340 1712
mp 37 340 1713
intro 1714
dne 1715
mp 332 340 1716
intro 1717
mp 165 1702 1718
intro 1719
dne 1720
mp 332 340 1721
intro 1722
gen 1723
mp 89 340 1724
intro 1725
dne 1726
intro 1727
intro 1728
gen 1729
gen 1730
mp 184 1569 1731
intro 1732
imp 159 76
= 8 141
imp 1735 76
all 1736
imp 1737 76
imp 1734 1738
all 1739
imp 179 1740
all 1741
imp 84 76
= 8 0
imp 1744 76
all 1745
imp 1746 76
imp 1743 1747
all 1748
ind 179
spec 84 1 340
mp 84 340 1751
intro 1752
dne 1753
intro 1754
gen 1755
mp 1749 1750 1756
= 25 227
imp 1758 76
all 1759
imp 1760 76
= 8 204
imp 1762 76
all 1763
imp 1764 76
spec 148 1 340
spec 147 17 1766
= 110 5
imp 1768 76
all 1769
imp 1770 76
imp 1771 76
imp 1772 943
spec 1773 1 340
imp 1771 896
spec 148 17 340
spec 1775 1 1776
mp 103 1777 340
subst 864 166 5 1586 1778
mp 332 340 1779
intro 1780
mp 1504 1774 1781
mp 1508 1767 1782
subst 1765 166 5 1586 1783
mp 1761 340 1784
intro 1785
gen 1786
mp 169 1570 1787
intro 1788
dne 1789
mp 1738 340 1790
intro 1791
= 8 227
imp 1793 76
all 1794
imp 1795 76
spec 84 6 340
subst 1796 0 1 1532 1797
mp 1738 340 1798
intro 1799
mp 165 1792 1800
intro 1801
dne 1802
intro 1803
gen 1804
intro 1805
gen 1806
mp 1742 1757 1807
mp 180 1733 1808
intro 1809
= 166 0
imp 1811 76
= 6 166
imp 1813 76
all 1814
imp 1815 76
imp 1812 1816
imp 171 1817
all 1818
= 0 0
imp 1820 76
= 0 166
imp 1822 76
all 1823
imp 1824 76
imp 1821 1825
ind 171
mp 1820 340 426
intro 1828
dne 1829
intro 1830
mp 1826 1827 1831
= 166 166
spec 1814 1 340
refl 166
law 1835
mp 1833 1834 1836
intro 1837
intro 1838
intro 1839
gen 1840
mp 1819 1832 1841
mp 172 1810 1842
intro 1843
mp 159 1552 340
spec 92 1 340
spec 91 5 1846
subst 311 5 1 340 1585
mp 339 1847 1848
mp 177 1845 1849
mp 1543 1544 1850
intro 1851
intro 1852
gen 1853
gen 1854
mp 163 1844 1855
intro 1856
nz 1
law 1858
+ 5 166
= 1860 1627
+ 1 6
= 1862 1625
= 6 0
imp 1863 1864
+ 1 141
= 1866 13
= 141 5
imp 1867 1868
all 1869
spec 46 166 340
spec 1870 0 1871
spec 1865 5 1872
+ 17 6
= 1874 1
+ 141 5
= 1876 1
= 1 1706
add0 5
law 1879
refl 1627
law 1881
subst 1878 1627 5 1880 1882
subst 1877 5 1627 1883 340
+ 189 13
= 1 1876
+ 189 17
+ 1887 5
= 1888 1
+ 189 18
= 1890 190
= 25 42
spec 15 5 340
spec 1892 1 1893
refl 1655
law 1895
subst 1891 8 13 1894 1896
+ 1887 1
+ 189 25
= 1898 1899
spec 1657 5 1658
spec 1900 1 1901
subst 1889 1655 1885 1897 1902
= 1876 13
= 141 1
spec 1892 189 1893
+ 17 189
= 1 1907
= 1907 1
s 1706
= 1910 166
refl 1628
law 1912
subst 1911 1627 5 1880 1913
addS 5 0
law 1915
subst 1909 1628 6 1914 1916
refl 1622
law 1918
subst 1908 1622 6 1917 1919
subst 1905 1622 1593 1906 1920
refl 7
law 1922
subst 1904 6 1593 1921 1923
subst 1877 1654 1885 1903 1924
subst 1886 7 1885 1925 1923
+ 5 190
+ 17 1593
= 1928 1
+ 17 190
= 1930 1899
+ 94 8
+ 5 95
= 1932 1933
all 1934
spec 34 5 340
spec 1935 189 1936
spec 1931 1 1937
subst 1929 1655 1885 1897 1938
= 1874 25
refl 1860
law 1941
subst 1940 166 190 1641 1942
subst 1875 1927 1885 1939 1943
subst 1875 1885 7 1926 1944
subst 1875 7 1627 1884 1945
mp 1861 1873 1946
mp 1811 1859 1947
mp 76 340 1948
intro 1949
gen 1950
mp 152 340 1951
intro 1952
dne 1953
intro 1954
gen 1955
mp 155 1857 1956
intro 1957
spec 932 1 340
+ 227 5
= 1960 166
= 1 117
refl 25
law 1963
subst 1962 25 5 340 1964
subst 311 5 25 1965 1585
= 1960 1
+ 189 42
s 25
s 117
= 1 1970
= 1970 1
+ 42 189
+ 5 94
+ 1974 189
= 1975 1
+ 1 1887
= 1927 1655
spec 34 1 340
spec 33 189 1979
spec 1978 17 1980
+ 1 1907
+ 5 1664
= 1983 8
= 95 558
spec 15 17 340
spec 1985 189 1986
refl 1982
law 1988
subst 1984 1907 1887 1987 1989
+ 1974 1
= 1991 1933
spec 23 1 340
spec 22 17 1993
spec 1992 189 1994
subst 1976 1982 1977 1990 1995
subst 1976 1977 1968 1981 1996
s 42
= 1 1975
+ 42 0
s 2000
+ 1974 0
s 2002
= 2003 166
add0 42
law 2005
refl 2001
law 2007
subst 2004 2000 42 2006 2008
addS 42 0
law 2010
subst 1976 2001 1998 2009 2011
refl 1973
law 2013
subst 1999 1973 1998 2012 2014
= 1970 166
spec 1985 1 1986
refl 1969
law 2018
subst 2016 25 42 2017 2019
subst 1972 1998 1973 2015 2020
subst 1972 1973 1968 1997 2021
subst 1971 1969 1968 2022 2019
+ 1647 5
= 2024 1
+ 189 117
= 2026 190
refl 1899
law 2028
subst 2027 25 42 2017 2029
= 1648 1596
spec 1657 17 1658
spec 2031 1 2032
subst 2025 1899 1968 2030 2033
= 1960 13
= 227 1
= 1 1664
= 1664 1
= 1670 166
refl 1910
law 2040
subst 2039 1706 17 1708 2041
addS 17 0
law 2043
subst 2038 1910 141 2042 2044
refl 1907
law 2046
subst 2037 1907 141 2045 2047
subst 2036 1907 1887 1987 2048
refl 142
law 2050
subst 2035 141 1887 2049 2051
subst 1967 1898 1968 2034 2052
subst 1967 1968 1969 2023 2053
subst 1961 25 5 1966 2054
mp 143 1959 2055
intro 2056
mp 934 340 2057
intro 2058
gen 2059
mp 89 340 2060
intro 2061
dne 2062
intro 2063
gen 2064
gen 2065
mp 149 1958 2066
intro 2067
* 206 94
+ 2069 1
= 2070 128
imp 2071 76
all 2072
imp 2073 76
* 510 109
+ 2075 1
= 2076 2069
imp 2077 76
all 2078
imp 2079 76
* 5 94
+ 2081 363
+ 2069 2082
= 2083 128
spec 2078 2082 340
* 17 109
+ 2086 57
+ 2075 2087
= 2088 1099
+ 206 5
+ 510 17
= 1 2091
refl 2090
law 2093
subst 2092 2090 109 340 2094
subst 522 109 2090 2095 1066
* 2091 5
+ 2086 2097
+ 2075 2098
* 2091 1
= 2099 2100
= 1 1597
refl 95
law 2103
subst 2102 95 17 340 2104
subst 286 17 95 2105 545
= 2099 1
* 94 206
+ 2081 2108
+ 1128 2109
+ 57 2110
* 2090 95
* 2091 1597
= 1 2113
= 2113 1
+ 5 206
* 2116 558
+ 17 510
+ 5 109
* 2118 2119
= 2120 1
+ 57 2081
+ 1128 2108
+ 2122 2123
* 5 17
+ 2125 2086
* 5 510
* 109 510
+ 2127 2128
+ 2126 2129
= 2130 1
+ 2081 2123
+ 57 2132
+ 2086 2129
+ 2125 2134
+ 2125 1
= 2135 2136
+ 2127 1
+ 2086 2138
+ 2086 1
+ 2127 2140
= 2139 2141
+ 2108 8
+ 2108 1
+ 5 2144
= 2143 2145
all 2146
spec 34 2081 340
spec 2147 1128 2148
spec 2142 2108 2149
refl 2133
law 2151
subst 2137 2132 2110 2150 2152
+ 2126 1
+ 2125 2140
= 2154 2155
* 17 94
+ 2157 5
+ 2158 1
+ 2157 8
= 2159 2160
all 2161
spec 23 57 340
spec 2162 2081 2163
spec 2156 2123 2164
subst 2131 2133 2111 2153 2165
* 5 558
* 206 558
+ 2167 2168
* 17 2119
* 510 2119
+ 2170 2171
= 2172 1
+ 2122 2168
+ 2126 2171
= 2175 2154
= 2171 1
* 206 1
+ 2178 2069
+ 641 2075
= 2180 1
+ 1128 2069
+ 2127 2075
= 2183 2138
* 510 1
* 1 510
= 2185 2186
spec 59 206 340
spec 2187 94 2188
refl 2182
law 2190
subst 2184 2069 2108 2189 2191
+ 1 2075
= 2180 2193
spec 2187 1 2188
refl 2179
law 2196
subst 2194 2178 1128 2195 2197
subst 2181 2182 2123 2192 2198
* 510 8
+ 641 2185
= 2200 2201
* 626 8
* 626 1
+ 669 2204
= 2203 2205
all 2206
spec 67 206 340
spec 2207 1 2208
spec 2202 94 2209
subst 2177 2179 2123 2199 2210
refl 2174
law 2212
subst 2176 2168 2123 2211 2213
+ 1 2171
= 2172 2215
= 2170 1
+ 52 2081
+ 62 2086
+ 1 2086
= 2219 2220
* 1 17
= 63 2222
spec 59 5 340
spec 2223 1 2224
refl 2218
law 2226
subst 2221 52 57 2225 2227
* 94 8
+ 130 273
= 2229 2230
all 2231
spec 67 5 340
spec 2232 1 2233
spec 65 94 2234
subst 2217 2218 2122 2228 2235
refl 2169
law 2237
subst 2216 2167 2122 2236 2238
subst 2173 2174 2124 2214 2239
* 2118 1
+ 63 2185
= 2241 2242
* 117 1
+ 273 52
= 2244 2245
all 2246
spec 73 5 340
spec 2247 206 2248
spec 2243 558 2249
subst 2121 2169 2124 2240 2250
subst 2121 2124 2111 2166 2251
* 2116 95
* 2118 1597
= 2254 2241
refl 2253
law 2256
subst 2255 95 558 1602 2257
* 1 1597
= 2113 2259
+ 1 510
= 918 2261
spec 15 206 340
spec 2262 5 2263
refl 2112
law 2265
subst 2260 2090 2116 2264 2266
subst 2115 2253 2117 2258 2267
subst 2115 2117 2111 2252 2268
subst 2114 2112 2111 2269 2266
+ 1128 2081
+ 57 2271
+ 2108 2272
+ 2127 2086
+ 2125 2274
+ 2128 2275
= 2276 1
+ 2108 2271
+ 57 2278
+ 2128 2274
+ 2125 2280
= 2281 2136
= 2280 1
+ 2108 2081
+ 1128 2284
+ 2128 2086
+ 2127 2286
= 2287 2138
+ 2128 1
+ 1 2128
= 2289 2290
spec 15 2108 340
spec 2291 2081 2292
refl 2285
law 2294
subst 2288 2284 2109 2293 2295
+ 2128 2138
+ 2127 2289
= 2297 2298
* 206 626
+ 2300 8
+ 2300 1
+ 5 2302
= 2301 2303
all 2304
spec 34 2108 340
spec 2305 1128 2306
spec 2299 2081 2307
subst 2283 2285 2110 2296 2308
refl 2279
law 2310
subst 2282 2278 2110 2309 2311
+ 2128 2136
+ 2125 2289
= 2313 2314
spec 2305 57 2306
spec 2315 2271 2316
subst 2277 2279 2111 2312 2317
* 2090 1
+ 2081 2319
+ 2108 2320
+ 2128 2098
= 2322 2289
= 2098 1
+ 57 1128
+ 2081 2325
+ 2125 2127
+ 2086 2327
= 2328 1
+ 2081 1128
+ 57 2330
+ 2086 2127
+ 2125 2332
= 2333 2136
= 2140 2220
spec 15 2081 340
spec 2335 1128 2336
refl 2331
law 2338
subst 2334 2330 2271 2337 2339
+ 2086 2136
= 2341 2155
spec 2147 57 2148
spec 2342 1128 2343
subst 2329 2331 2272 2340 2344
= 2098 2140
= 2097 1
* 2116 1
* 2118 5
= 2349 1
+ 52 2178
+ 62 641
= 2352 1
+ 57 2178
+ 2125 641
= 2355 2136
refl 2354
law 2357
subst 2356 2178 1128 2195 2358
+ 1 641
= 2352 2360
refl 2351
law 2362
subst 2361 52 57 2225 2363
subst 2353 2354 2325 2359 2364
spec 2243 1 2249
subst 2350 2351 2325 2365 2366
= 2097 57
refl 2319
law 2369
subst 2368 2090 2116 2264 2370
subst 2347 2348 2325 2367 2371
refl 2320
law 2373
subst 2346 2319 2325 2372 2374
subst 2324 2326 2272 2345 2375
refl 2321
law 2377
subst 2323 2320 2272 2376 2378
+ 1 2098
= 2099 2380
+ 2069 2320
refl 2382
law 2383
subst 2381 2069 2108 2189 2384
subst 2107 2321 2273 2379 2385
subst 2107 2273 2111 2318 2386
subst 2107 2111 2112 2270 2387
subst 2101 95 17 2106 2388
subst 2089 2090 109 2096 2389
mp 2084 2085 2390
intro 2391
mp 2080 340 2392
intro 2393
gen 2394
mp 98 340 2395
intro 2396
dne 2397
mp 2074 340 2398
intro 2399
gen 2400
mp 113 340 2401
intro 2402
dne 2403
intro 2404
intro 2405
gen 2406
gen 2407
gen 2408
gen 2409
mp 140 2068 2410
intro 2411
+ 206 94
+ 2413 1
= 2414 115
imp 2415 76
all 2416
imp 2417 76
+ 510 109
+ 2419 1
= 2420 2413
imp 2421 76
all 2422
imp 2423 76
+ 2413 8
= 2425 115
spec 2422 8 340
+ 2419 18
= 2428 558
+ 2091 1
= 2428 2430
= 2428 1
+ 94 206
+ 5 2433
+ 1 2434
+ 2090 95
+ 2091 1597
= 1 2437
= 2437 1
+ 2116 558
+ 2118 2119
= 2441 1
+ 1 2433
+ 5 2443
spec 1935 1 1936
spec 32 2433 2445
+ 206 558
+ 5 2447
+ 510 2119
+ 17 2449
= 2450 25
= 2449 1
+ 1 2413
+ 5 2419
= 2454 8
spec 2262 94 2263
refl 2453
law 2457
subst 2455 2413 2433 2456 2458
+ 510 8
+ 5 918
= 2460 2461
+ 626 8
+ 626 1
+ 5 2464
= 2463 2465
all 2466
spec 34 206 340
spec 2467 1 2468
spec 2462 94 2469
subst 2452 2453 2443 2459 2470
refl 2448
law 2472
subst 2451 2447 2443 2471 2473
+ 2118 1
+ 17 918
= 2475 2476
+ 117 1
= 2478 1932
all 2479
spec 23 5 340
spec 2480 206 2481
spec 2477 558 2482
subst 2442 2448 2444 2474 2483
subst 2442 2444 2435 2446 2484
+ 2116 95
+ 2118 1597
= 2487 2475
refl 2486
law 2489
subst 2488 95 558 1602 2490
+ 1 1597
= 2437 2492
refl 2436
law 2494
subst 2493 2090 2116 2264 2495
subst 2439 2486 2440 2491 2496
subst 2439 2440 2435 2485 2497
subst 2438 2436 2435 2498 2495
+ 2433 13
+ 109 510
+ 5 17
+ 2501 2502
= 2503 1
+ 1 2116
+ 94 2505
+ 5 2118
+ 109 2507
= 2508 1
+ 94 2116
+ 1 2510
+ 109 2118
+ 5 2512
= 2513 8
+ 109 25
+ 17 110
= 2515 2516
spec 1612 5 1613
spec 2517 206 2518
refl 2511
law 2520
subst 2514 2510 2434 2519 2521
+ 109 8
+ 5 110
= 2523 2524
spec 1612 1 1613
spec 2525 2116 2526
subst 2509 2511 2435 2522 2527
+ 206 13
+ 94 2529
+ 510 2502
+ 109 2531
= 2532 110
= 2531 1
+ 1 2090
+ 5 2091
= 2536 8
refl 2535
law 2538
subst 2537 2090 2116 2264 2539
spec 2462 5 2469
subst 2534 2535 2505 2540 2541
refl 2530
law 2543
subst 2533 2529 2505 2542 2544
+ 2501 1
+ 109 918
= 2546 2547
+ 2090 1
= 2549 1609
all 2550
spec 23 94 340
spec 2551 206 2552
spec 2548 13 2553
subst 2504 2530 2506 2545 2554
subst 2504 2506 2435 2528 2555
+ 2433 8
+ 2501 18
= 2558 2546
refl 2557
law 2560
subst 2559 8 13 1894 2561
+ 1 18
= 2428 2563
refl 2425
law 2565
subst 2564 2413 2433 2456 2566
subst 2432 2557 2500 2562 2567
subst 2432 2500 2435 2556 2568
subst 2432 2435 2436 2499 2569
subst 2431 95 17 2106 2570
subst 2429 2090 109 2096 2571
mp 2426 2427 2572
intro 2573
mp 2424 340 2574
intro 2575
gen 2576
mp 98 340 2577
intro 2578
dne 2579
mp 2418 340 2580
intro 2581
gen 2582
mp 113 340 2583
intro 2584
dne 2585
intro 2586
intro 2587
gen 2588
gen 2589
gen 2590
gen 2591
mp 127 2412 2592
intro 2593
= 110 17
imp 2595 76
all 2596
imp 2597 76
= 2523 17
spec 915 8 340
+ 206 18
= 2601 1
= 2601 13
+ 206 17
= 1 2604
refl 1597
law 2606
subst 2605 1597 94 340 2607
refl 94
law 2609
subst 492 94 1597 2608 2610
+ 1 2119
+ 1597 1
+ 2604 5
= 1 2614
= 2614 1
+ 2119 1
+ 17 206
+ 2618 5
= 2619 1
+ 5 1051
spec 32 109 2445
+ 17 2090
= 2623 25
= 913 1054
spec 15 109 340
spec 2625 1 2626
refl 2524
law 2628
subst 2624 110 1051 2627 2629
+ 2618 1
+ 17 913
= 2631 2632
spec 2480 109 2481
spec 2633 1 2634
subst 2620 2524 2621 2630 2635
subst 2620 2621 2612 2622 2636
= 2614 13
spec 2625 5 2626
refl 2613
law 2640
subst 2638 1597 2119 2639 2641
subst 2616 2617 2612 2637 2642
subst 2615 2613 2612 2643 2641
+ 109 13
+ 206 2502
= 2646 1
+ 5 2604
= 2648 8
refl 2492
law 2650
subst 2649 1597 2119 2639 2651
all 2462
spec 34 109 340
spec 2653 1 2654
spec 1611 5 2655
subst 2647 2492 2612 2652 2656
= 2601 913
refl 2523
law 2659
subst 2658 8 13 1894 2660
subst 2602 2645 2612 2657 2661
subst 2602 2612 2613 2644 2662
subst 2603 1597 94 2611 2663
subst 2602 95 17 2106 2664
mp 2599 2600 2665
intro 2666
mp 917 340 2667
intro 2668
gen 2669
mp 98 340 2670
intro 2671
dne 2672
mp 2598 340 2673
intro 2674
gen 2675
mp 98 340 2676
intro 2677
dne 2678
intro 2679
intro 2680
gen 2681
gen 2682
gen 2683
mp 108 2594 2684
intro 2685
= 1627 1
spec 88 0 340
= 1706 1
subst 2689 5 1 340 1880
mp 2687 2688 2690
intro 2691
intro 2692
gen 2693
gen 2694
mp 93 2686 2695
intro 2696
spec 82 1 340
spec 3 1 340
mp 3 2698 2699
intro 2700
gen 2701
mp 85 2697 2702
intro 2703
= 1625 1
spec 77 0 340
mp 2705 2706 1631
intro 2707
gen 2708
mp 80 2704 2709
intro 2710
+ 94 17
* 2712 5
= 2713 1
* 1 18
* 5 2712
= 2716 1
+ 2222 57
+ 2081 2125
= 2719 1
+ 63 57
+ 130 2125
+ 130 1
= 2722 2723
spec 59 1 340
spec 58 5 2725
refl 2721
law 2727
subst 2724 57 52 2726 2728
+ 1 2125
= 2719 2730
spec 58 17 2725
refl 2718
law 2733
subst 2731 2222 63 2732 2734
subst 2720 2721 70 2729 2735
* 5 95
+ 2081 52
= 2737 2738
spec 67 1 340
spec 66 17 2740
spec 2739 5 2741
subst 2717 2718 70 2736 2742
* 2712 1
* 1 2712
= 2744 2745
spec 59 18 340
spec 2746 1 2747
subst 2714 2715 70 2743 2748
gen 2749
gen 2750
gen 2751
mp 74 2711 2752
intro 2753
* 17 1860
* 17 166
+ 62 2756
= 2755 2757
imp 65 2758
all 2759
* 5 1625
+ 52 549
= 2761 2762
ind 65
* 17 1627
= 2765 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2769 2770
= 1 553
refl 549
law 2773
subst 2772 549 0 561 2774
refl 2768
law 2776
subst 2771 0 549 2775 2777
= 1 2769
add0 52
law 2780
subst 2779 2768 52 2781 2777
subst 2767 2768 2762 2778 2782
= 2765 63
refl 2761
law 2785
subst 2784 1625 1 1631 2786
subst 2766 52 2762 2783 2787
mp 2763 2764 2788
* 94 1874
= 2790 1
* 17 9
s 18
* 94 2793
= 2794 1
+ 61 17
* 94 18
+ 2797 94
= 2798 1
+ 64 17
* 94 17
+ 2801 130
+ 2802 94
= 2803 1
+ 63 17
+ 62 2805
+ 130 94
+ 2801 2807
+ 2801 1
= 2808 2809
* 94 6
= 1 2811
mulS 17 1
law 2813
refl 2756
law 2815
subst 2812 2756 2805 2814 2816
refl 2806
law 2818
subst 2810 2805 2756 2817 2819
+ 2802 1
+ 2801 2723
= 2821 2822
+ 233 5
+ 2824 1
+ 233 8
= 2825 2826
all 2827
spec 23 62 340
spec 2828 63 2829
spec 2823 17 2830
subst 2804 2806 2757 2820 2831
= 2798 558
refl 2796
law 2834
subst 2833 61 64 340 2835
subst 2799 2800 2757 2832 2836
mulS 17 8
law 2838
subst 2795 2796 2757 2837 2839
= 2790 273
addS 5 1
law 2842
refl 2755
law 2844
subst 2841 1860 9 2843 2845
subst 2791 2792 2757 2840 2846
intro 2847
gen 2848
mp 2760 2789 2849
gen 2850
gen 2851
mp 68 2754 2852
intro 2853
* 5 166
* 166 5
= 2855 2856
imp 58 2857
all 2858
* 1 0
= 2860 48
ind 58
= 549 1
* 0 5
= 1 2864
spec 49 1 340
refl 48
law 2867
subst 2865 48 0 2866 2868
mul0 1
law 2870
subst 2863 0 48 2869 2871
mp 2861 2862 2872
* 17 6
= 2874 1
+ 52 5
+ 62 17
= 2877 1
+ 57 5
* 6 17
= 1 2880
spec 55 1 340
spec 54 5 2882
refl 2856
law 2884
subst 2881 2856 2879 2883 2885
= 2877 42
refl 2876
law 2888
subst 2887 52 57 340 2889
subst 2878 2879 2856 2886 2890
mulS 5 1
law 2892
subst 2875 2876 2856 2891 2893
intro 2894
gen 2895
mp 2859 2873 2896
gen 2897
mp 60 2854 2898
intro 2899
* 6 166
+ 2855 166
= 2901 2902
imp 54 2903
all 2904
* 166 0
+ 2860 0
= 2906 2907
ind 54
* 6 0
= 2910 1
+ 549 0
= 1 2912
add0 2860
law 2914
refl 2907
law 2916
subst 2913 2907 2860 2915 2917
= 1 549
refl 2860
law 2920
subst 2919 2860 0 2871 2921
subst 417 2860 2907 2918 2922
mul0 166
law 2924
subst 2911 0 2907 2923 2925
mp 2908 2909 2926
* 141 6
= 2928 1
+ 51 6
+ 951 141
= 2931 1
+ 53 6
+ 62 5
+ 2934 141
= 2935 1
+ 53 5
s 2937
+ 2934 17
s 2939
= 2940 1
+ 2876 1
s 2942
+ 2877 5
s 2944
= 2945 1
+ 2876 166
+ 2877 6
= 2948 1862
= 1 2874
refl 2855
law 2951
subst 2950 2855 2876 2893 2952
refl 2947
law 2954
subst 2949 2876 2855 2953 2955
= 1 2948
addS 2876 1
law 2958
subst 2957 2947 2943 2959 2955
subst 2946 2947 2902 2956 2960
= 2940 166
+ 2934 1
+ 2770 5
= 2963 2964
+ 2801 5
+ 2966 1
+ 2809 5
= 2967 2968
all 2969
spec 29 52 340
spec 2970 1 2971
spec 2965 5 2972
refl 2938
law 2974
subst 2962 2937 2942 2973 2975
subst 2941 2943 2902 2961 2976
addS 53 5
law 2978
subst 2936 2938 2902 2977 2979
= 2931 1866
refl 2930
law 2982
subst 2981 51 53 340 2983
subst 2932 2933 2902 2980 2984
mulS 6 1
law 2986
subst 2929 2930 2902 2985 2987
intro 2988
gen 2989
mp 2905 2927 2990
gen 2991
mp 56 2900 2992
intro 2993
* 0 166
= 2995 0
imp 49 2996
all 2997
* 0 0
= 2999 0
ind 49
mul0 0
law 3002
mp 3000 3001 3003
* 0 6
= 3005 1
+ 48 0
+ 2864 0
= 3008 1
add0 48
law 3010
subst 3009 48 0 340 3011
mulS 0 1
law 3013
subst 3006 3007 0 3012 3014
intro 3015
gen 3016
mp 2998 3004 3017
mp 50 2994 3018
intro 3019
= 95 25
imp 3021 583
= 110 8
imp 3023 675
all 3024
spec 40 17 340
spec 3025 5 3026
spec 3022 1 3027
= 117 1
= 1974 1
spec 14 5 1620
subst 3030 13 8 3031 340
subst 3029 42 8 3032 2017
mp 36 3028 3033
intro 3034
gen 3035
gen 3036
gen 3037
mp 47 3020 3038
intro 3039
+ 17 166
= 3041 1860
imp 3042 37
imp 38 3043
all 3044
= 1627 1625
imp 3046 86
ind 38
subst 2689 1625 1 1631 340
subst 250 1627 1 3049 1883
intro 3050
mp 3047 3048 3051
= 1969 9
inj 25 8
law 3054
+ 94 6
= 3056 1
subst 3057 1860 9 2843 340
= 1 3056
addS 17 1
law 3060
refl 3041
law 3062
subst 3059 3041 1969 3061 3063
subst 1972 3041 9 3058 3064
mp 3053 3055 3065
mp 36 340 3066
intro 3067
intro 3068
gen 3069
mp 3045 3052 3070
gen 3071
gen 3072
mp 41 3040 3073
intro 3074
+ 94 18
= 3076 1
+ 2712 5
= 3078 1
+ 2502 1
+ 17 94
+ 3081 1
+ 17 95
= 3082 3083
spec 2480 17 2481
spec 3084 1 3085
= 3078 13
spec 1985 5 1986
refl 19
law 3089
subst 3087 18 2502 3088 3090
subst 3079 3080 31 3086 3091
= 1 3078
+ 2712 1
+ 94 25
= 3094 3095
= 2613 2523
all 3097
spec 23 17 340
spec 3098 5 3099
spec 3096 1 3100
subst 3093 19 20 3101 3090
subst 3077 19 31 3092 3102
gen 3103
gen 3104
gen 3105
mp 35 3075 3106
intro 3107
+ 17 13
+ 117 17
= 1 3110
spec 3098 1 3099
spec 2479 5 3112
refl 26
law 3114
subst 3111 26 3109 3113 3115
= 3076 95
refl 20
law 3118
subst 3117 8 13 1894 3119
subst 3077 3109 26 3116 3120
subst 3079 20 26 3121 3101
gen 3122
gen 3123
gen 3124
mp 30 3108 3125
intro 3126
+ 18 166
+ 17 1860
= 3128 3129
imp 21 3130
all 3131
+ 8 0
+ 5 1625
= 3133 3134
ind 21
+ 18 0
= 3137 1
= 18 25
= 1 1627
refl 1625
law 3141
subst 3140 1625 1 1631 3142
refl 8
law 3144
subst 3139 1 1625 3143 3145
add0 8
law 3147
subst 3138 8 3134 3146 3148
mp 3135 3136 3149
+ 2712 6
= 3151 1
s 19
s 3078
= 3154 1
s 20
s 3076
= 3157 1
+ 17 9
+ 94 2793
= 3160 95
= 1 1874
subst 3162 1860 9 2843 1942
refl 3159
law 3164
subst 3161 9 1860 3163 3165
= 1 3160
addS 17 8
law 3168
subst 3167 3159 3156 3169 3165
subst 3158 3159 3129 3166 3170
= 3154 166
refl 3153
law 3173
subst 3172 19 20 340 3174
subst 3155 3156 3129 3171 3175
addS 18 1
law 3177
subst 3152 3153 3129 3176 3178
intro 3179
gen 3180
mp 3132 3150 3181
gen 3182
gen 3183
mp 24 3127 3184
intro 3185
+ 166 5
= 1860 3187
imp 14 3188
all 3189
= 1625 2
ind 14
+ 0 5
= 1 3193
refl 2
law 3195
subst 3194 2 1 2699 3196
subst 2687 1 2 3197 1631
mp 3191 3192 3198
= 2793 1
s 13
+ 6 17
= 1 3202
spec 11 1 340
spec 10 5 3204
refl 3187
law 3206
subst 3203 3187 3201 3205 3207
= 2793 166
refl 9
law 3210
subst 3209 8 13 340 3211
subst 3200 3201 3187 3208 3212
subst 1875 9 3187 3213 2843
intro 3214
gen 3215
mp 3190 3199 3216
gen 3217
mp 16 3186 3218
intro 3219
+ 6 166
s 1860
= 3221 3222
imp 10 3223
all 3224
+ 166 0
= 3226 1626
ind 10
+ 6 0
= 3229 1
subst 1813 1 1625 3143 1836
add0 166
law 3232
subst 3230 166 1626 3231 3233
mp 3227 3228 3234
+ 141 6
= 3236 1
s 7
s 1876
= 3239 1
s 9
s 2793
= 3242 166
refl 3241
law 3244
subst 3243 9 1860 3163 3245
= 3239 166
refl 3238
law 3248
subst 3247 7 9 340 3249
subst 3240 3241 3222 3246 3250
addS 6 1
law 3252
subst 3237 3238 3222 3251 3253
intro 3254
gen 3255
mp 3225 3235 3256
gen 3257
mp 12 3220 3258
intro 3259
+ 0 166
= 3261 166
imp 3 3262
all 3263
+ 0 0
= 3265 0
ind 3
add0 0
law 3268
mp 3266 3267 3269
+ 0 6
= 3271 1
s 2
s 3193
= 3274 166
refl 3273
law 3276
subst 3275 2 1 340 3277
addS 0 1
law 3279
subst 3272 3273 166 3278 3280
intro 3281
gen 3282
mp 3264 3270 3283
mp 4 3260 3284"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) :=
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
