-- Self-contained RatFLTPowPA.Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace RatFLTPowPA.Peanis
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

end RatFLTPowPA.Peanis



namespace RatFLTPowPA.Peanis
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

end RatFLTPowPA.Peanis



namespace RatFLTPowPA.Peanis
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

end RatFLTPowPA.Peanis



namespace RatFLTPowPA.Peanis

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

end RatFLTPowPA.Peanis



namespace RatFLTPowPA.Peanis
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

end RatFLTPowPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace RatFLTPowPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``RatFLTPowPA.Peanis.Term.var
  | "z" => some ``RatFLTPowPA.Peanis.Term.zero
  | "s" => some ``RatFLTPowPA.Peanis.Term.succ
  | "+" => some ``RatFLTPowPA.Peanis.Term.add
  | "*" => some ``RatFLTPowPA.Peanis.Term.mul
  | "bot" => some ``RatFLTPowPA.Peanis.Form.bot
  | "=" => some ``RatFLTPowPA.Peanis.Form.eq
  | "in" => some ``RatFLTPowPA.Peanis.Form.mem
  | "imp" => some ``RatFLTPowPA.Peanis.Form.imp
  | "all" => some ``RatFLTPowPA.Peanis.Form.allN
  | "allS" => some ``RatFLTPowPA.Peanis.Form.allS
  | "refl" => some ``RatFLTPowPA.Peanis.Law.refl
  | "inj" => some ``RatFLTPowPA.Peanis.Law.injective
  | "nz" => some ``RatFLTPowPA.Peanis.Law.nonzero
  | "add0" => some ``RatFLTPowPA.Peanis.Law.addZero
  | "addS" => some ``RatFLTPowPA.Peanis.Law.addSucc
  | "mul0" => some ``RatFLTPowPA.Peanis.Law.mulZero
  | "mulS" => some ``RatFLTPowPA.Peanis.Law.mulSucc
  | "?" => some ``RatFLTPowPA.Peanis.Proof.hole
  | "hyp" => some ``RatFLTPowPA.Peanis.Proof.hyp
  | "law" => some ``RatFLTPowPA.Peanis.Proof.law
  | "intro" => some ``RatFLTPowPA.Peanis.Proof.intro
  | "mp" => some ``RatFLTPowPA.Peanis.Proof.app
  | "dne" => some ``RatFLTPowPA.Peanis.Proof.dne
  | "gen" => some ``RatFLTPowPA.Peanis.Proof.genN
  | "genS" => some ``RatFLTPowPA.Peanis.Proof.genS
  | "spec" => some ``RatFLTPowPA.Peanis.Proof.specN
  | "specS" => some ``RatFLTPowPA.Peanis.Proof.specS
  | "subst" => some ``RatFLTPowPA.Peanis.Proof.subst
  | "ind" => some ``RatFLTPowPA.Peanis.Proof.ind
  | "comp" => some ``RatFLTPowPA.Peanis.Proof.comp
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

elab "ratfltpow_pa_table% " table:str : term => readTable constructorName table.getString

end RatFLTPowPA.Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace RatFLTPowPA.Peanis.ReplayBlock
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

end RatFLTPowPA.Peanis.ReplayBlock


namespace RatFLTPowReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : RatFLTPowPA.Peanis.Form :=
  ratfltpow_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
* 5 3
= 108 25
imp 109 9
all 110
imp 111 9
v n5
= 108 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 117 118
imp 112 119
all 120
= 24 49
imp 122 9
all 123
imp 124 9
v n9
* 5 126
s 127
+ 128 3
= 129 55
imp 130 9
all 131
imp 132 9
+ 60 127
= 39 134
imp 135 9
all 136
imp 137 9
imp 138 9
imp 133 139
imp 140 9
imp 48 141
imp 125 142
all 143
all 144
+ 75 3
s 113
* 147 5
s 148
= 146 149
imp 150 9
all 151
imp 152 9
* 3 149
+ 154 39
= 13 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 153 160
imp 161 9
imp 162 9
imp 145 163
imp 164 9
imp 165 9
imp 22 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
v n8
* 5 175
s 176
+ 177 3
= 178 55
imp 179 9
all 180
imp 181 9
+ 60 176
= 39 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 189 9
imp 48 190
imp 125 191
all 192
all 193
= 74 149
imp 195 9
all 196
imp 197 9
+ 154 32
= 13 199
imp 200 9
all 201
imp 202 9
imp 203 9
imp 198 204
imp 205 9
imp 206 9
imp 194 207
imp 208 9
imp 209 9
imp 22 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
= 108 32
imp 219 9
all 220
imp 221 9
= 108 13
imp 223 9
all 224
imp 225 9
imp 226 118
imp 222 227
all 228
imp 218 229
imp 174 230
imp 121 231
all 232
all 233
all 234
all 235
all 236
imp 237 9
imp 107 238
imp 239 9
* 126 175
* 5 241
s 242
+ 243 3
= 244 55
imp 245 9
all 246
imp 247 9
+ 60 242
= 39 249
imp 250 9
all 251
imp 252 9
imp 253 9
imp 248 254
imp 255 9
imp 48 256
imp 125 257
all 258
all 259
* 39 32
s 261
+ 262 3
= 263 149
imp 264 9
all 265
imp 266 9
+ 154 261
= 13 268
imp 269 9
all 270
imp 271 9
imp 272 9
imp 267 273
imp 274 9
imp 275 9
imp 260 276
imp 277 9
imp 278 9
imp 22 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 218 287
imp 174 288
all 289
all 290
all 291
all 292
all 293
+ 1 3
= 295 25
imp 296 9
all 297
imp 298 9
= 295 113
imp 300 9
all 301
imp 302 9
* 113 32
= 304 126
* 113 13
= 306 175
* 39 5
= 308 49
* 39 3
= 310 25
= 108 39
imp 312 9
all 313
imp 314 9
imp 315 118
imp 117 316
all 317
= 295 32
imp 319 9
all 320
imp 321 9
= 295 5
imp 323 9
all 324
imp 325 9
* 126 25
* 49 175
= 327 328
= 32 5
= 13 3
imp 331 9
imp 330 332
imp 333 9
imp 329 334
imp 334 329
imp 336 9
imp 335 337
imp 338 9
imp 326 339
imp 322 340
imp 229 341
imp 318 342
imp 311 343
imp 309 344
imp 307 345
imp 305 346
imp 303 347
imp 299 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355
all 356
all 357
all 358
imp 359 9
imp 294 360
imp 361 9
imp 362 9
imp 240 363
imp 364 9"
noncomputable def certificate : RatFLTPowPA.Peanis.Proof :=
  ratfltpow_pa_table% "z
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
imp 314 89
imp 711 434
imp 716 717
all 718
all 719
all 720
= 321 438
imp 722 89
all 723
imp 724 89
= 321 142
imp 726 89
all 727
imp 728 89
v n6
= 59 730
imp 731 89
all 732
imp 733 89
imp 512 377
imp 734 735
all 736
imp 737 89
imp 729 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
* 17 438
= 59 744
imp 745 89
all 746
imp 747 89
* 17 142
= 59 749
imp 750 89
all 751
imp 752 89
* 17 127
= 59 754
imp 755 89
all 756
imp 757 89
imp 753 758
imp 748 759
imp 743 760
all 761
all 762
all 763
all 764
all 765
imp 119 434
all 767
all 768
= 1 51
imp 254 770
imp 373 771
all 772
= 55 17
imp 774 89
all 775
imp 776 89
= 59 51
imp 778 89
all 779
imp 780 89
imp 254 781
imp 373 782
all 783
imp 784 89
imp 97 785
imp 786 89
imp 787 89
imp 777 788
imp 789 89
imp 773 790
all 791
all 792
= 321 69
imp 794 89
all 795
imp 796 89
imp 403 797
all 798
all 799
all 800
imp 373 770
imp 254 802
all 803
= 59 541
imp 805 89
all 806
imp 807 89
imp 808 373
imp 373 808
imp 810 89
imp 809 811
imp 812 89
imp 804 813
all 814
all 815
all 816
imp 377 770
imp 254 818
all 819
imp 808 254
imp 254 808
imp 822 89
imp 821 823
imp 824 89
imp 820 825
all 826
all 827
all 828
imp 377 771
all 830
imp 773 831
imp 403 832
all 833
all 834
all 835
= 184 277
imp 837 89
all 838
imp 839 89
+ 282 17
= 841 142
imp 842 89
all 843
imp 844 89
imp 845 89
imp 840 846
imp 847 89
= 283 142
imp 849 89
all 850
imp 851 89
imp 852 89
imp 281 853
imp 854 89
imp 855 119
imp 848 856
all 857
all 858
all 859
all 860
* 183 127
s 862
= 7 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 5
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 863 1
+ 877 5
= 878 142
imp 879 89
all 880
imp 881 89
imp 882 89
imp 867 883
imp 884 89
imp 876 885
all 886
all 887
all 888
all 889
* 277 142
s 891
= 184 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 17
= 438 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
= 7 892
imp 906 89
all 907
imp 908 89
+ 897 5
= 438 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 917 119
imp 905 918
all 919
all 920
all 921
all 922
all 923
s 51
+ 925 1
* 51 5
s 927
= 926 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 51
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
= 184 0
imp 942 89
all 943
imp 944 89
* 5 730
s 946
+ 947 1
s 183
* 949 127
s 950
= 948 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 946
= 142 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
imp 876 964
imp 945 965
all 966
all 967
= 594 928
imp 969 89
all 970
imp 971 89
+ 933 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 968 981
imp 982 89
imp 983 89
imp 941 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 770
all 993
all 994
= 25 69
imp 996 89
all 997
imp 998 89
imp 269 999
all 1000
all 1001
imp 207 123
imp 434 1003
all 1004
all 1005
= 48 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 206
all 1011
imp 254 119
imp 434 1013
all 1014
all 1015
imp 781 770
all 1017
imp 885 876
all 1019
all 1020
all 1021
all 1022
imp 876 89
all 1024
imp 1025 89
all 1026
all 1027
all 1028
s 730
= 184 1030
imp 1031 89
all 1032
imp 1033 89
v n7
* 5 1035
s 1036
+ 1037 1
= 1038 951
imp 1039 89
all 1040
imp 1041 89
+ 956 1036
= 142 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 876 1050
imp 1034 1051
all 1052
all 1053
s 572
* 1055 5
s 1056
= 594 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 127
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
imp 1070 89
imp 1054 1071
imp 1072 89
imp 1073 89
imp 941 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
= 184 1035
imp 1083 89
all 1084
imp 1085 89
v n8
* 5 1087
s 1088
+ 1089 1
= 1090 951
imp 1091 89
all 1092
imp 1093 89
+ 956 1088
= 142 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 876 1102
imp 1086 1103
all 1104
all 1105
* 574 5
s 1107
= 594 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 127
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
imp 1121 89
imp 1106 1122
imp 1123 89
imp 1124 89
imp 941 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
* 1 127
= 5 1134
imp 1135 89
imp 1133 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1082 1141
all 1142
all 1143
all 1144
imp 201 89
imp 1146 219
all 1147
all 1148
= 573 127
imp 1150 89
all 1151
imp 1152 89
s 161
+ 1154 1
= 1155 163
imp 1156 89
all 1157
imp 1158 89
imp 123 1159
imp 345 1160
imp 1153 1161
all 1162
all 1163
all 1164
all 1165
imp 512 818
all 1167
= 163 70
= 474 5
imp 1170 89
all 1171
imp 1172 89
imp 1169 1173
imp 1168 1174
all 1175
all 1176
all 1177
all 1178
imp 773 804
all 1180
all 1181
= 265 69
imp 1183 89
all 1184
imp 1185 89
imp 269 1186
imp 345 1187
all 1188
all 1189
* 5 438
s 1191
+ 1192 1
= 1193 951
imp 1194 89
all 1195
imp 1196 89
+ 956 1191
= 142 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 876 1205
imp 945 1206
all 1207
all 1208
imp 941 89
imp 1209 1210
imp 1211 89
imp 1212 89
imp 941 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
all 1221
= 8 127
imp 1223 89
all 1224
imp 1225 89
imp 1226 254
imp 269 1227
all 1228
imp 136 89
imp 1229 1230
imp 1231 89
imp 1232 89
imp 269 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
all 1238
all 1239
* 5 5
* 5 1241
s 1242
= 58 1243
imp 1244 89
all 1245
imp 1246 89
imp 269 1247
all 1248
* 541 59
* 163 70
= 1250 1251
all 1252
all 1253
all 1254
all 1255
= 8 142
imp 1257 89
all 1258
imp 1259 89
imp 1260 512
imp 269 1261
all 1262
* 183 438
s 1264
* 1265 5
* 277 438
s 1267
* 1268 1
s 1269
= 1266 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 349 1277
imp 692 1278
imp 1263 1279
imp 658 1280
all 1281
all 1282
all 1283
all 1284
s 70
* 5 1286
+ 1287 1
* 17 1288
s 1289
s 69
* 1291 1286
= 1290 1292
all 1293
all 1294
all 1295
imp 219 373
imp 269 1297
all 1298
* 6 142
s 1300
* 1301 1
* 892 17
s 1303
= 1302 1304
imp 1305 89
all 1306
imp 1307 89
imp 299 1308
all 1309
imp 1310 89
all 1311
imp 1312 89
imp 1299 1313
imp 345 1314
all 1315
all 1316
s 282
+ 541 5
* 1318 1319
+ 17 1320
* 1 1319
+ 1322 17
* 1323 277
+ 1324 5
= 1321 1325
all 1326
all 1327
all 1328
all 1329
* 892 1
= 1331 5
imp 1332 89
all 1333
imp 1334 89
+ 438 5
= 1336 898
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 896 1341
imp 1342 89
imp 1335 1343
imp 905 1344
all 1345
all 1346
all 1347
all 1348
all 1349
imp 1226 377
imp 269 1351
all 1352
= 5 898
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 896 1358
imp 1359 89
= 184 438
imp 1361 89
all 1362
imp 1363 89
* 183 730
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 1035 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
= 127 1372
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1370 1384
imp 1385 89
imp 1379 1386
imp 1364 1387
all 1388
all 1389
imp 1390 89
imp 1360 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1226 1396
imp 1353 1397
imp 320 1398
all 1399
all 1400
all 1401
all 1402
imp 876 1260
all 1404
all 1405
all 1406
all 1407
= 143 5
imp 1409 89
all 1410
imp 1411 89
* 183 142
s 1413
= 7 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 5
= 127 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1379 1427
imp 1364 1428
all 1429
all 1430
imp 1431 89
all 1432
imp 1433 89
imp 1412 1434
imp 1229 1435
imp 269 1436
all 1437
all 1438
all 1439
all 1440
s 579
= 594 1442
imp 1443 89
all 1444
imp 1445 89
* 1 1442
+ 1447 127
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1446 1453
imp 1454 89
= 184 730
imp 1456 89
all 1457
imp 1458 89
* 183 1035
s 1460
= 7 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 5
= 1087 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 876
imp 1459 1475
all 1476
all 1477
imp 1478 89
imp 1455 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
all 1487
all 1488
all 1489
all 1490
* 183 1087
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
v n9
* 1 1493
+ 1499 5
= 1498 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1497 1505
imp 1506 89
imp 1507 1379
imp 1364 1508
all 1509
all 1510
= 184 127
imp 1512 89
all 1513
imp 1514 89
= 438 1420
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1418 1520
imp 1521 89
imp 1522 1379
imp 1515 1523
imp 1511 1524
all 1525
all 1526
all 1527
all 1528
all 1529
all 1530
all 1531
imp 1459 1051
all 1533
all 1534
imp 1455 89
imp 1535 1536
imp 1537 89
imp 1538 89
imp 941 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
* 127 438
s 1548
+ 1549 1
= 1550 1057
imp 1551 89
all 1552
imp 1553 89
+ 1062 1548
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1562 89
imp 1054 1563
imp 1564 89
imp 1565 89
imp 941 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1547 1574
all 1575
all 1576
all 1577
imp 1547 89
all 1579
imp 1580 89
all 1581
all 1582
* 5 1498
s 1584
+ 1585 1
= 1586 951
imp 1587 89
all 1588
imp 1589 89
+ 956 1584
= 142 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 876 1598
imp 1086 1599
all 1600
all 1601
= 573 1108
imp 1603 89
all 1604
imp 1605 89
+ 1113 142
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1602 1615
imp 1616 89
imp 1617 89
imp 941 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
* 1498 1087
* 5 1627
s 1628
+ 1629 1
= 1630 951
imp 1631 89
all 1632
imp 1633 89
+ 956 1628
= 142 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 876 1642
imp 1086 1643
all 1644
all 1645
s 599
+ 1647 1
= 1648 1108
imp 1649 89
all 1650
imp 1651 89
+ 1113 599
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1646 1661
imp 1662 89
imp 1663 89
imp 941 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1133 1672
imp 1626 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 377 802
all 1680
imp 808 770
imp 377 1682
all 1683
imp 831 1684
imp 1681 1685
all 1686
all 1687
all 1688
imp 512 771
all 1690
imp 1547 1691
all 1692
all 1693
imp 773 1694
all 1695
all 1696
= 69 70
imp 1698 119
imp 320 1699
all 1700
all 1701
all 1702
* 5 17
= 321 1704
imp 1705 618
imp 269 1706
imp 320 1707
imp 773 1708
imp 1168 1709
all 1710
all 1711
all 1712
all 1713
= 265 730
imp 1715 89
all 1716
imp 1717 89
= 265 438
imp 1719 89
all 1720
imp 1721 89
* 438 127
= 1723 1498
* 438 17
= 1725 1087
= 472 1035
= 474 730
* 1498 730
* 1035 1087
= 1729 1730
imp 1731 1705
imp 1705 1731
imp 1733 89
imp 1732 1734
imp 1735 89
imp 1728 1736
imp 1727 1737
imp 1726 1738
imp 1724 1739
imp 1722 1740
imp 1718 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
imp 1731 618
imp 618 1731
imp 1754 89
imp 1753 1755
imp 1756 89
imp 269 1757
imp 320 1758
imp 773 1759
imp 1168 1760
imp 1728 1761
imp 1727 1762
imp 1726 1763
imp 1724 1764
imp 1722 1765
imp 1718 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
imp 1777 89
imp 1679 1778
imp 1779 89
imp 512 770
imp 734 1781
all 1782
imp 1133 773
imp 1626 1784
imp 1783 1785
all 1786
all 1787
all 1788
all 1789
all 1790
imp 1791 89
imp 1583 1792
imp 1793 89
hyp
mp 1583 1795 1795
= 184 1087
imp 1797 89
all 1798
imp 1799 89
imp 1800 1599
all 1801
all 1802
* 1030 5
s 1804
= 594 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1803 1819
imp 1820 89
imp 1821 89
imp 941 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 831
v n10
* 5 1832
s 1833
+ 1834 1
= 1835 951
imp 1836 89
all 1837
imp 1838 89
+ 956 1833
= 142 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 876 1847
imp 1459 1848
all 1849
all 1850
imp 1851 1536
imp 1852 89
imp 1853 89
imp 941 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 1691
all 1863
imp 373 1781
all 1865
imp 734 771
all 1867
imp 1547 1868
all 1869
all 1870
imp 831 1871
spec 1696 5 1795
spec 1872 127 1873
imp 512 802
all 1875
imp 734 770
imp 254 1877
all 1878
imp 1868 1879
spec 1181 127 1795
spec 1880 5 1881
imp 1800 1848
all 1883
all 1884
imp 1885 1819
imp 1886 89
imp 1887 89
imp 941 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 1868
v n11
* 5 1898
s 1899
+ 1900 1
= 1901 951
imp 1902 89
all 1903
imp 1904 89
+ 956 1899
= 142 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 876 1913
imp 1459 1914
all 1915
all 1916
imp 1917 1536
imp 1918 89
imp 1919 89
imp 941 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 59 1035
imp 1929 89
all 1930
imp 1931 89
imp 1932 771
all 1933
imp 1928 1934
all 1935
imp 512 1877
all 1937
= 59 1087
imp 1939 89
all 1940
imp 1941 89
imp 1942 771
all 1943
imp 1547 1944
all 1945
all 1946
imp 1868 1947
spec 1696 127 1795
spec 1948 142 1949
imp 1932 770
imp 254 1951
all 1952
imp 1934 1953
spec 1181 142 1795
spec 1954 127 1955
mp 1783 1956 1795
mp 1938 1950 1957
spec 1936 17 1958
spec 1897 5 1959
mp 1626 1960 1795
mp 1876 1882 1961
mp 1866 1874 1962
spec 1864 17 1963
spec 1831 1 1964
mp 1133 1965 1795
intro 1966
intro 1967
intro 1968
gen 1969
gen 1970
gen 1971
gen 1972
gen 1973
mp 1791 1796 1974
intro 1975
mp 1794 1795 1976
mp 1679 1795 1795
= 474 754
= 142 17
= 127 1
imp 1981 89
imp 1980 1982
imp 1983 89
imp 1979 1984
imp 269 1985
imp 658 1986
imp 831 1987
imp 1783 1988
imp 1932 1877
all 1990
* 5 142
= 441 1992
= 438 5
= 142 1
imp 1995 89
imp 1994 1996
imp 1997 89
imp 1993 1998
imp 269 1999
imp 1722 2000
imp 773 2001
imp 1991 2002
all 2003
imp 1942 818
all 2005
* 730 1
= 2007 1704
= 730 5
imp 2009 616
imp 2010 89
imp 2008 2011
imp 269 2012
imp 320 2013
imp 773 2014
imp 2006 2015
all 2016
all 2017
spec 1713 127 1795
spec 2018 17 2019
spec 2004 5 2020
spec 1989 1 2021
mp 1168 2022 1795
mp 773 2023 1795
mp 320 2024 1795
mp 269 2025 1795
= 265 1035
imp 2027 89
all 2028
imp 2029 89
* 730 142
= 2031 1832
* 730 127
= 2033 1498
= 441 1035
* 1832 1035
* 1087 1498
= 2036 2037
imp 2038 1979
imp 1979 2038
imp 2040 89
imp 2039 2041
imp 2042 89
imp 2035 2043
imp 1726 2044
imp 2034 2045
imp 2032 2046
imp 1718 2047
imp 2030 2048
= 265 1087
imp 2050 89
all 2051
imp 2052 89
* 1035 438
= 2054 1898
* 1035 142
= 2056 1832
* 730 5
= 2058 1498
= 2007 1087
* 1898 1087
* 1498 1832
= 2061 2062
imp 2063 1993
imp 1993 2063
imp 2065 89
imp 2064 2066
imp 2067 89
imp 2060 2068
imp 2059 2069
imp 2057 2070
imp 2055 2071
imp 2030 2072
imp 2053 2073
all 2074
= 265 1498
imp 2076 89
all 2077
imp 2078 89
* 1087 730
v n12
= 2080 2081
* 1087 17
= 2083 1898
* 1035 5
= 2085 1832
* 1035 1
= 2087 1498
* 2081 1498
* 1832 1898
= 2089 2090
imp 2091 2008
imp 2008 2091
imp 2093 89
imp 2092 2094
imp 2095 89
imp 2088 2096
imp 2086 2097
imp 2084 2098
imp 2082 2099
imp 2053 2100
imp 2079 2101
all 2102
all 2103
= 265 1832
imp 2105 89
all 2106
imp 2107 89
* 1498 127
v n13
= 2109 2110
* 1498 17
= 2112 2081
* 1087 5
= 2114 1898
* 1087 1
= 2116 1832
* 2110 1832
* 1898 2081
= 2118 2119
imp 2120 1705
imp 1705 2120
imp 2122 89
imp 2121 2123
imp 2124 89
imp 2117 2125
imp 2115 2126
imp 2113 2127
imp 2111 2128
imp 2079 2129
imp 2108 2130
all 2131
all 2132
all 2133
= 265 1898
imp 2135 89
all 2136
imp 2137 89
* 1832 127
v n14
= 2139 2140
* 1832 17
= 2142 2110
= 472 2081
= 474 1898
* 2140 1898
* 2081 2110
= 2146 2147
imp 2148 1705
imp 1705 2148
imp 2150 89
imp 2149 2151
imp 2152 89
imp 2145 2153
imp 2144 2154
imp 2143 2155
imp 2141 2156
imp 1722 2157
imp 2138 2158
all 2159
all 2160
all 2161
all 2162
v n15
= 1723 2164
= 1725 2140
= 472 2110
= 474 2081
* 2164 2081
* 2110 2140
= 2169 2170
imp 2171 1705
imp 1705 2171
imp 2173 89
imp 2172 2174
imp 2175 89
imp 2168 2176
imp 2167 2177
imp 2166 2178
imp 2165 2179
imp 1722 2180
imp 1718 2181
all 2182
all 2183
all 2184
all 2185
all 2186
v n16
= 1723 2188
= 1725 2164
= 472 2140
* 2188 730
* 2140 2164
= 2192 2193
imp 2194 1705
imp 1705 2194
imp 2196 89
imp 2195 2197
imp 2198 89
imp 1728 2199
imp 2191 2200
imp 2190 2201
imp 2189 2202
imp 1722 2203
imp 1718 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
v n17
= 1723 2212
= 1725 2188
* 2212 730
* 1035 2188
= 2215 2216
imp 2217 1705
imp 1705 2217
imp 2219 89
imp 2218 2220
imp 2221 89
imp 1728 2222
imp 1727 2223
imp 2214 2224
imp 2213 2225
imp 1722 2226
imp 1718 2227
all 2228
all 2229
all 2230
all 2231
all 2232
all 2233
all 2234
v n18
= 1723 2236
* 2236 730
= 2238 1730
imp 2239 1705
imp 1705 2239
imp 2241 89
imp 2240 2242
imp 2243 89
imp 1728 2244
imp 1727 2245
imp 1726 2246
imp 2237 2247
imp 1722 2248
imp 1718 2249
all 2250
all 2251
all 2252
all 2253
all 2254
all 2255
all 2256
all 2257
spec 1751 1498 1795
spec 2258 1087 2259
spec 2235 1035 2260
spec 2211 730 2261
spec 2187 438 2262
spec 2163 142 2263
spec 2134 127 2264
spec 2104 17 2265
spec 2075 5 2266
spec 2049 1 2267
mp 1718 2268 1795
mp 1722 2269 1795
mp 1724 2270 1795
mp 1726 2271 1795
mp 1727 2272 1795
mp 1728 2273 1795
mp 1732 1795 1795
intro 2275
intro 2276
mp 1735 2274 2277
intro 2278
dne 2279
mp 1731 2280 1795
mp 1705 2026 2281
intro 2282
mp 1753 1795 2283
mp 1733 1795 1795
intro 2285
intro 2286
mp 1735 2274 2287
intro 2288
dne 2289
= 472 1
mp 615 1795 1795
intro 2292
intro 2293
mp 617 1795 2294
intro 2295
dne 2296
refl 17
law 2298
subst 315 17 1 2297 2299
refl 59
law 2301
subst 1698 1 17 2300 2302
= 472 64
mp 614 1795 1795
intro 2305
intro 2306
mp 617 1795 2307
intro 2308
dne 2309
refl 321
law 2311
subst 2304 127 5 2310 2312
subst 2291 59 1704 2303 2313
mp 1705 2290 2314
intro 2315
mp 1754 2284 2316
intro 2317
intro 2318
intro 2319
intro 2320
intro 2321
intro 2322
intro 2323
intro 2324
intro 2325
intro 2326
intro 2327
gen 2328
gen 2329
gen 2330
gen 2331
gen 2332
gen 2333
gen 2334
gen 2335
gen 2336
gen 2337
mp 1777 1978 2338
intro 2339
mp 1780 1977 2340
intro 2341
intro 2342
* 438 142
* 2344 321
* 2344 1704
= 2345 2346
* 730 438
= 265 2348
imp 2349 89
all 2350
imp 2351 89
* 1035 730
= 265 2353
imp 2354 89
all 2355
imp 2356 89
* 2348 472
* 2348 1
= 2358 2359
imp 2360 2291
imp 2357 2361
* 1087 1035
= 265 2363
imp 2364 89
all 2365
imp 2366 89
* 2353 5
* 2353 1
= 2368 2369
imp 2370 119
imp 2367 2371
all 2372
spec 1702 2344 1795
spec 2373 321 2374
spec 2362 1704 2375
= 265 2085
imp 2377 89
all 2378
imp 2379 89
imp 269 2380
imp 2030 2381
spec 1189 438 1795
spec 2382 142 2383
mp 1718 2384 1795
mp 1722 2385 1795
mp 2352 2376 2386
= 2358 1
= 2036 1
* 2348 754
= 1 2390
= 2390 1
* 472 1725
* 1725 2033
= 2394 1
* 1035 1725
* 1087 2033
= 2397 2116
refl 2396
law 2399
subst 2398 1725 1087 1795 2400
* 1 2033
= 2394 2402
refl 2393
law 2404
subst 2403 472 1035 1795 2405
subst 2395 2396 1730 2401 2406
* 142 438
* 17 2408
* 5 2409
= 1 2394
* 1992 744
* 127 730
* 744 2413
= 2414 1
* 142 744
* 5 2416
* 438 2413
* 17 2418
= 2419 70
= 2418 1
* 749 438
* 1548 1
* 127 441
= 2423 2424
* 472 1
* 142 59
= 2426 2427
all 2428
spec 86 17 1795
spec 2429 142 2430
spec 2425 438 2431
* 161 438
* 1723 730
* 1 730
= 2434 2435
* 1 438
= 441 2437
spec 66 142 1795
spec 2438 17 2439
refl 2433
law 2441
subst 2436 161 749 2440 2442
= 1 2434
* 1723 1
* 438 321
= 2445 2446
* 2058 1
* 730 59
= 2448 2449
all 2450
spec 86 142 1795
spec 2451 17 2452
spec 2447 438 2453
subst 2444 2433 2416 2454 2442
subst 2421 2433 2422 2443 2455
subst 2421 2422 2409 2432 2456
refl 2417
law 2458
subst 2420 2416 2409 2457 2459
* 744 1
* 17 441
= 2461 2462
* 163 1
* 127 59
= 2464 2465
all 2466
spec 86 5 1795
spec 2467 142 2468
spec 2463 744 2469
subst 2415 2417 2410 2460 2470
* 1992 1725
* 744 2033
= 2473 2461
= 2007 2435
spec 66 438 1795
spec 2475 17 2476
refl 2472
law 2478
subst 2474 1725 744 2477 2479
spec 2438 5 2439
subst 2403 472 1992 2481 2405
subst 2395 2472 2412 2480 2482
subst 2395 2412 2410 2471 2483
subst 2411 2393 2410 2484 2405
* 2408 1704
* 438 730
* 2487 754
= 2488 1
* 5 744
* 142 2490
* 17 2413
* 438 2492
= 2493 1
* 472 744
* 1725 2413
* 1 2413
= 2496 2497
refl 2495
law 2499
subst 2498 472 1992 2481 2500
= 1 2496
* 1725 1
* 438 70
= 2503 2504
spec 2451 5 2452
spec 2505 744 2506
subst 2502 2495 2491 2507 2500
subst 2494 2495 2412 2501 2508
subst 2494 2412 2417 2470 2509
subst 2494 2417 2410 2460 2510
* 438 1704
* 142 2512
* 730 754
* 438 2514
= 2515 441
= 2514 1
* 5 1725
* 17 2033
= 2519 70
refl 2518
law 2521
subst 2520 1725 744 2477 2522
* 1191 17
* 17 730
* 2525 1
* 17 2007
= 2526 2527
spec 2467 438 2468
spec 2528 17 2529
* 439 17
* 730 17
* 2532 127
= 2533 1134
spec 2475 5 2476
refl 2531
law 2536
subst 2534 439 1191 2535 2537
= 1 2533
* 2532 1
* 730 70
= 2540 2541
* 2085 1
* 1035 59
= 2543 2544
all 2545
spec 86 438 1795
spec 2546 5 2547
spec 2542 17 2548
subst 2539 2531 2512 2549 2537
subst 2517 2531 2524 2538 2550
subst 2517 2524 2518 2530 2551
subst 2517 2518 2490 2523 2552
refl 2513
law 2554
subst 2516 2512 2490 2553 2555
* 2487 1
* 438 2007
= 2557 2558
spec 2451 438 2452
spec 2559 1704 2560
subst 2489 2513 2491 2556 2561
subst 2489 2491 2410 2511 2562
* 1 754
= 2390 2564
spec 2475 142 2476
refl 2346
law 2567
subst 2565 2344 2408 2566 2568
subst 2392 2486 2410 2563 2569
subst 2392 2410 2393 2485 2570
subst 2392 2393 1730 2407 2571
subst 2391 2346 1730 2572 2568
subst 2389 1730 2346 2573 1795
* 1723 474
* 2031 439
= 2576 1
* 1498 474
* 1832 439
* 1832 1
= 2579 2580
refl 2578
law 2582
subst 2581 474 730 1795 2583
* 1 439
= 2576 2585
refl 2575
law 2587
subst 2586 1723 1498 1795 2588
subst 2577 2578 1729 2584 2589
* 127 2408
* 1 2591
= 1 2576
* 1 142
* 1548 2594
* 142 730
* 2596 1191
= 2597 1
* 1 2408
* 127 2599
* 5 2487
* 142 2601
= 2602 1
* 1134 2408
* 1992 1
* 5 474
= 2605 2606
spec 86 1 1795
spec 85 127 2608
spec 2607 2408 2609
* 321 2408
* 472 2487
* 1 2487
= 2612 2613
= 474 2594
spec 66 127 1795
spec 2615 1 2616
refl 2611
law 2618
subst 2614 321 1134 2617 2619
= 1 2612
* 439 1
* 438 59
= 2622 2623
all 2624
spec 86 127 1795
spec 2625 1 2626
spec 2428 2408 2627
subst 2621 2611 2600 2628 2619
subst 2603 2611 2604 2620 2629
subst 2603 2604 2592 2610 2630
* 438 2594
* 127 2632
* 730 1191
* 142 2634
= 2635 474
= 2634 1
* 1 2344
* 5 2348
= 2639 59
refl 2638
law 2641
subst 2640 2344 2408 2566 2642
* 2437 142
* 946 1
* 5 2007
= 2645 2646
spec 85 438 2608
spec 2647 142 2648
* 441 142
* 2058 438
= 2651 2437
spec 2475 1 2476
refl 2650
law 2654
subst 2652 441 2437 2653 2655
= 1 2651
spec 2546 1 2547
spec 2450 142 2658
subst 2657 2650 2632 2659 2655
subst 2637 2650 2644 2656 2660
subst 2637 2644 2638 2649 2661
subst 2637 2638 2599 2643 2662
refl 2633
law 2664
subst 2636 2632 2599 2663 2665
* 2596 1
* 142 2007
= 2667 2668
spec 2625 438 2626
spec 2669 2594 2670
subst 2598 2633 2600 2666 2671
subst 2598 2600 2592 2631 2672
* 1548 474
* 2596 439
= 2675 2667
spec 2438 1 2439
refl 2674
law 2678
subst 2676 474 2594 2677 2679
spec 2475 127 2476
subst 2586 1723 1548 2681 2588
subst 2577 2674 2595 2680 2682
subst 2577 2595 2592 2673 2683
subst 2593 2575 2592 2684 2588
* 2408 1134
* 2487 1992
= 2687 1
* 1 1548
* 142 2689
* 5 2596
* 438 2691
= 2692 1
* 142 1548
* 1 2694
* 438 2596
* 5 2696
= 2697 59
= 2696 1
* 127 142
* 2700 438
* 2408 1
* 142 441
= 2702 2703
spec 2625 142 2626
spec 2704 438 2705
* 599 438
* 2344 730
= 2708 2435
spec 2438 127 2439
refl 2707
law 2711
subst 2709 599 2700 2710 2712
= 1 2708
* 2344 1
* 438 474
= 2715 2716
spec 2451 127 2452
spec 2717 438 2718
subst 2714 2707 2694 2719 2712
subst 2699 2707 2701 2713 2720
subst 2699 2701 2591 2706 2721
refl 2695
law 2723
subst 2698 2694 2591 2722 2724
* 2594 1548
* 1191 1
* 5 441
= 2727 2728
spec 85 142 2608
spec 2729 1548 2730
* 474 1548
* 439 2596
* 1 2596
= 2733 2734
refl 2732
law 2736
subst 2735 474 2594 2677 2737
= 1 2733
spec 2451 1 2452
spec 2624 1548 2740
subst 2739 2732 2690 2741 2737
subst 2693 2732 2726 2738 2742
subst 2693 2726 2695 2731 2743
subst 2693 2695 2592 2725 2744
* 438 1134
* 142 2746
* 730 1992
* 438 2748
= 2749 441
= 2748 1
* 1 1723
* 5 2031
= 2753 59
refl 2752
law 2755
subst 2754 1723 1548 2681 2756
* 2437 127
spec 2647 127 2648
* 441 127
* 2058 142
= 2761 2594
refl 2760
law 2763
subst 2762 441 2437 2653 2764
= 1 2761
spec 2450 127 2658
subst 2766 2760 2746 2767 2764
subst 2751 2760 2758 2765 2768
subst 2751 2758 2752 2759 2769
subst 2751 2752 2689 2757 2770
refl 2747
law 2772
subst 2750 2746 2689 2771 2773
spec 2559 1134 2560
subst 2688 2747 2690 2774 2775
subst 2688 2690 2592 2745 2776
* 2408 321
* 2487 472
= 2779 2557
refl 2778
law 2781
subst 2780 321 1134 2617 2782
* 1 472
= 2358 2784
refl 2345
law 2786
subst 2785 2344 2408 2566 2787
subst 2388 2778 2686 2783 2788
subst 2388 2686 2592 2777 2789
subst 2388 2592 2575 2685 2790
subst 2388 2575 1729 2590 2791
subst 2388 1729 2346 2574 2792
mp 2347 2387 2793
intro 2794
mp 1732 1795 2795
subst 2360 321 1704 1795 2787
subst 2388 2346 1730 2572 2797
= 1 2358
subst 2799 2345 1729 2792 2787
subst 2389 2345 1730 2798 2800
intro 2801
mp 1733 2796 2802
intro 2803
intro 2804
intro 2805
intro 2806
intro 2807
intro 2808
intro 2809
gen 2810
gen 2811
gen 2812
gen 2813
gen 2814
gen 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 1752 2343 2820
intro 2821
= 754 69
= 2700 321
imp 2824 1995
imp 658 2825
= 472 474
imp 2827 119
imp 1722 2828
all 2829
spec 1702 17 1795
spec 2830 127 2831
spec 2826 5 2832
mp 320 2833 1795
= 2700 1
= 599 1
= 1 541
= 321 1134
spec 66 17 1795
spec 2838 5 2839
refl 69
law 2841
subst 2837 69 1704 2840 2842
= 599 474
imp 377 1981
imp 1173 2845
spec 1015 17 1795
spec 2846 1 2847
= 69 321
imp 377 1781
all 2850
= 541 474
imp 2852 1173
imp 1938 2853
imp 734 1951
all 2855
= 472 441
= 441 5
imp 2858 89
all 2859
imp 2860 89
imp 2857 2861
imp 2856 2862
all 2863
imp 1932 818
all 2865
= 439 70
= 2007 5
imp 2868 89
all 2869
imp 2870 89
imp 2867 2871
imp 2866 2872
all 2873
all 2874
spec 1178 17 1795
spec 2875 127 2876
spec 2864 5 2877
spec 2854 1 2878
spec 1880 17 1881
mp 1168 2880 1795
mp 2851 2879 2881
= 541 1
= 1 472
subst 2884 321 1704 1795 2312
subst 2883 1704 321 2885 2840
mp 2849 2882 2886
mp 411 2848 2887
= 1134 1704
imp 373 818
all 2890
= 1992 70
imp 2892 434
imp 2891 2893
imp 2849 411
imp 2851 2895
all 2896
spec 1178 1 1795
spec 1177 5 2898
spec 2897 127 2899
spec 2894 17 2900
imp 831 820
spec 1181 5 1795
spec 2902 1 2903
mp 773 2904 1795
mp 804 2901 2905
= 1992 1
subst 2884 321 1134 2617 2312
subst 2907 321 1704 1795 2908
mp 2889 2906 2909
mp 373 2888 2910
refl 541
law 2912
subst 2844 17 1 2911 2913
subst 2836 321 1704 1795 2914
subst 2836 1704 69 2843 2915
= 1 599
spec 2615 17 2616
subst 2917 541 754 2918 2913
subst 2835 541 69 2916 2919
mp 2823 2834 2920
mp 614 1795 2921
mp 615 2922 2911
intro 2923
intro 2924
intro 2925
intro 2926
intro 2927
intro 2928
gen 2929
gen 2930
gen 2931
gen 2932
mp 1714 2822 2933
intro 2934
imp 1226 615
imp 136 2936
spec 229 5 1795
spec 2937 1 2938
imp 349 89
spec 1148 1 1795
spec 1147 5 2941
* 1 17
= 2943 1704
* 5 127
s 2945
+ 2946 1
= 2947 754
imp 2948 89
all 2949
imp 2950 89
s 749
+ 2952 1
= 2953 5
imp 2954 89
all 2955
imp 2956 89
= 2945 1
imp 2958 89
imp 2957 2959
spec 204 2943 1795
spec 2960 1704 2961
= 128 127
imp 2963 89
all 2964
imp 2965 89
= 2953 163
imp 2967 89
all 2968
imp 2969 89
imp 1412 2970
imp 658 2971
imp 1515 2972
= 594 142
imp 2974 89
all 2975
imp 2976 89
s 541
+ 2978 1
= 2979 472
imp 2980 89
all 2981
imp 2982 89
imp 123 2983
imp 345 2984
imp 2977 2985
all 2986
spec 1165 1 1795
spec 1164 5 2988
spec 2987 17 2989
spec 2973 17 2990
mp 349 2991 1795
mp 320 2992 1795
spec 107 17 1795
mp 2966 2993 2994
mp 2951 2962 2995
= 1 754
= 754 1
spec 2838 1 2839
subst 2883 70 2943 2999 1795
subst 2998 69 2943 3000 2843
refl 1704
law 3002
subst 2997 1704 2943 3001 3003
mp 2944 2996 3004
intro 3005
mp 2940 2942 3006
mp 123 2939 3007
= 594 5
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3013 1226
spec 1148 5 1795
spec 3014 1 3015
= 1704 2943
s 754
+ 3018 1
= 3019 2945
imp 3020 89
all 3021
imp 3022 89
s 2700
+ 3024 1
= 3025 5
imp 3026 89
all 3027
imp 3028 89
imp 2998 89
imp 3029 3030
spec 204 1704 1795
spec 3031 2943 3032
= 594 17
imp 3034 89
all 3035
imp 3036 89
= 3025 69
imp 3038 89
all 3039
imp 3040 89
imp 1412 3041
imp 658 3042
imp 3037 3043
+ 574 1
= 3045 127
imp 3046 89
all 3047
imp 3048 89
s 1725
+ 3050 1
= 3051 163
imp 3052 89
all 3053
imp 3054 89
imp 123 3055
imp 345 3056
imp 3049 3057
all 3058
all 3059
spec 1165 5 1795
spec 3060 1 3061
spec 1163 17 3062
spec 3044 17 3063
mp 201 3064 1795
mp 320 3065 1795
mp 2966 3066 2994
mp 3023 3033 3067
mp 3017 3068 3001
intro 3069
mp 1146 3016 3070
mp 219 3008 3071
intro 3072
intro 3073
gen 3074
gen 3075
gen 3076
mp 1703 2935 3077
intro 3078
imp 1082 1691
all 3080
imp 1693 3081
all 3082
imp 992 831
all 3084
ind 1693
= 1 5
imp 945 1051
all 3088
all 3089
imp 3090 981
imp 3091 89
imp 3092 89
imp 941 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 770
spec 994 5 1795
spec 3102 1 3103
mp 992 3104 1795
refl 1
law 3106
subst 3087 1 51 3105 3107
spec 1017 1 1795
mp 781 3109 1795
intro 3110
intro 3111
gen 3112
subst 1691 51 1 3108 3113
intro 3114
gen 3115
mp 3085 3086 3116
s 1035
= 184 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 1103
all 3123
all 3124
s 574
* 3126 5
s 3127
= 594 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 127
= 17 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 3125 3142
imp 3143 89
imp 3144 89
imp 941 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 5 2594
imp 3154 89
imp 1830 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3153 3160
imp 1034 1599
all 3162
all 3163
imp 3164 1071
imp 3165 89
imp 3166 89
imp 941 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 1086 1848
all 3176
all 3177
imp 3178 1122
imp 3179 89
imp 3180 89
imp 941 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
= 5 2437
imp 3190 89
imp 3189 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3175 3196
all 3197
spec 1144 17 1795
spec 3198 5 3199
spec 3161 1 3200
mp 1082 3201 1795
imp 734 802
all 3203
refl 5
law 3205
subst 340 5 1134 1795 3206
imp 1932 802
all 3208
imp 1932 1682
all 3210
imp 1934 3211
imp 3209 3212
imp 1942 802
all 3214
imp 1942 1682
all 3216
imp 1944 3217
imp 3215 3218
all 3219
spec 1688 142 1795
spec 3220 1 3221
spec 3213 127 3222
imp 1830 1934
spec 3224 1 1795
mp 1133 3225 1795
mp 1868 3223 3226
mp 1783 3227 1795
subst 1934 1134 5 3207 3228
intro 3229
mp 1135 1795 1795
intro 3231
intro 3232
mp 1137 1795 3233
intro 3234
dne 3235
mp 1135 3230 3236
intro 3237
mp 1133 1795 1795
intro 3239
intro 3240
mp 1137 1795 3241
intro 3242
dne 3243
mp 1133 3238 3244
intro 3245
mp 1138 3246 1795
mp 3204 1795 3247
intro 3248
gen 3249
mp 1140 3202 3250
intro 3251
dne 3252
intro 3253
gen 3254
intro 3255
gen 3256
mp 3083 3117 3257
intro 3258
gen 3259
gen 3260
mp 1697 3079 3261
intro 3262
spec 1875 1 1795
mp 377 3264 1795
imp 254 1781
all 3266
= 59 599
imp 3268 89
all 3269
imp 3270 89
imp 3271 373
imp 373 3271
imp 3273 89
imp 3272 3274
imp 3275 89
imp 3267 3276
= 59 1725
imp 3278 89
all 3279
imp 3280 89
imp 3281 254
imp 254 3281
imp 3283 89
imp 3282 3284
imp 3285 89
imp 1879 3286
all 3287
spec 828 17 1795
spec 3288 5 3289
spec 3277 1 3290
= 70 438
imp 3292 89
all 3293
imp 3294 89
imp 1868 773
imp 3295 3296
spec 835 1 1795
spec 834 127 3298
spec 3297 17 3299
mp 377 3300 1795
mp 1168 3301 1795
mp 820 3291 3302
mp 821 1795 1795
intro 3304
intro 3305
mp 824 3303 3306
intro 3307
dne 3308
mp 808 3309 1795
mp 254 3265 3310
intro 3311
intro 3312
gen 3313
intro 3314
intro 3315
gen 3316
gen 3317
gen 3318
mp 1689 3263 3319
intro 3320
imp 3122 1599
all 3322
all 3323
= 573 3128
imp 3325 89
all 3326
imp 3327 89
+ 3133 142
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 89
imp 3324 3337
imp 3338 89
imp 3339 89
imp 941 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3122 1643
all 3349
all 3350
= 1648 3128
imp 3352 89
all 3353
imp 3354 89
+ 3133 599
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 3351 3364
imp 3365 89
imp 3366 89
imp 941 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3153 3375
imp 3348 3376
all 3377
all 3378
imp 1676 3379
all 3380
imp 945 1103
all 3382
all 3383
= 573 928
imp 3385 89
all 3386
imp 3387 89
+ 933 142
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 3384 3397
imp 3398 89
imp 3399 89
imp 941 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
* 5 2363
s 3409
+ 3410 1
= 3411 951
imp 3412 89
all 3413
imp 3414 89
+ 956 3409
= 142 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 876 3423
imp 945 3424
all 3425
all 3426
= 1648 928
imp 3428 89
all 3429
imp 3430 89
+ 933 599
= 17 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 3439 89
imp 3427 3440
imp 3441 89
imp 3442 89
imp 941 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3101 3451
imp 3408 3452
all 3453
all 3454
ind 1676
imp 945 1643
all 3457
all 3458
imp 3459 981
imp 3460 89
imp 3461 89
imp 941 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
= 1 69
= 64 51
imp 945 1599
all 3473
all 3474
imp 3475 981
imp 3476 89
imp 3477 89
imp 941 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 770
spec 994 127 1795
spec 3487 5 3488
mp 3408 3489 1795
subst 340 5 51 3490 3206
= 55 51
imp 3384 981
imp 3493 89
imp 3494 89
imp 941 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 770
spec 994 17 1795
spec 3504 1 3505
mp 3101 3506 1795
subst 3087 1 51 3507 3107
spec 56 51 1795
subst 3492 51 1 3508 3509
subst 3472 51 5 3491 3510
subst 3471 59 51 3511 2302
spec 1221 541 1795
subst 3470 51 59 3512 3513
intro 3514
intro 3515
gen 3516
gen 3517
mp 3455 3456 3518
= 17 2437
imp 3520 89
imp 1896 3521
imp 3522 89
imp 3523 89
all 3524
s 1087
= 184 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 1848
all 3531
all 3532
s 1030
* 3534 5
s 3535
= 594 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 127
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
imp 3533 3550
imp 3551 89
imp 3552 89
imp 941 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 184 1498
imp 3562 89
all 3563
imp 3564 89
imp 3565 1914
all 3566
all 3567
* 3118 5
s 3569
= 594 3570
imp 3571 89
all 3572
imp 3573 89
* 1 3570
+ 3575 127
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3574 3581
imp 3582 89
imp 3583 89
imp 3568 3584
imp 3585 89
imp 3586 89
imp 941 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 5 2435
imp 3596 89
imp 3595 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3561 3602
imp 1034 1914
all 3604
all 3605
imp 3606 1071
imp 3607 89
imp 3608 89
imp 941 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
* 5 2081
s 3618
+ 3619 1
= 3620 951
imp 3621 89
all 3622
imp 3623 89
+ 956 3618
= 142 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3624 3630
imp 3631 89
imp 876 3632
imp 1086 3633
all 3634
all 3635
imp 3636 1122
imp 3637 89
imp 3638 89
imp 941 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
* 1 1035
= 5 3648
imp 3649 89
imp 3647 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3617 3655
all 3656
spec 1144 142 1795
spec 3657 17 3658
spec 3603 5 3659
mp 3348 3660 1795
* 1832 1498
* 5 3662
s 3663
+ 3664 1
= 3665 951
imp 3666 89
all 3667
imp 3668 89
+ 956 3663
= 142 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3669 3675
imp 3676 89
imp 876 3677
imp 3530 3678
all 3679
all 3680
s 2344
+ 3682 1
= 3683 3536
imp 3684 89
all 3685
imp 3686 89
+ 3541 2344
= 17 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 89
imp 3681 3696
imp 3697 89
imp 3698 89
imp 941 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3565 1848
all 3708
all 3709
imp 3710 3584
imp 3711 89
imp 3712 89
imp 941 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 3521
imp 3722 89
imp 3723 89
all 3724
imp 3530 1599
all 3726
all 3727
= 573 3536
imp 3729 89
all 3730
imp 3731 89
+ 3541 142
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3740 89
imp 3728 3741
imp 3742 89
imp 3743 89
imp 941 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
s 1498
= 184 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 1848
all 3758
all 3759
s 3118
* 3761 5
s 3762
= 594 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 127
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
imp 3776 89
imp 3760 3777
imp 3778 89
imp 3779 89
imp 941 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
= 184 1832
imp 3789 89
all 3790
imp 3791 89
imp 3792 1914
all 3793
all 3794
* 3526 5
s 3796
= 594 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 127
= 17 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
imp 3810 89
imp 3795 3811
imp 3812 89
imp 3813 89
imp 941 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 3597
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3788 3827
spec 3657 127 3658
spec 3828 5 3829
mp 3752 3830 1795
* 1898 1832
* 5 3832
s 3833
+ 3834 1
= 3835 951
imp 3836 89
all 3837
imp 3838 89
+ 956 3833
= 142 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 876 3847
imp 3757 3848
all 3849
all 3850
s 2348
+ 3852 1
= 3853 3763
imp 3854 89
all 3855
imp 3856 89
+ 3768 2348
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 89
imp 3851 3866
imp 3867 89
imp 3868 89
imp 941 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
s 1832
= 184 3878
imp 3879 89
all 3880
imp 3881 89
* 2081 1898
* 5 3883
s 3884
+ 3885 1
= 3886 951
imp 3887 89
all 3888
imp 3889 89
+ 956 3884
= 142 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 876 3898
imp 3882 3899
all 3900
all 3901
s 3526
* 3903 5
s 3904
= 594 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 127
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3918 89
imp 3902 3919
imp 3920 89
imp 3921 89
imp 941 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
* 59 2348
* 69 2353
= 1134 3932
= 1 142
refl 127
law 3935
subst 3934 127 946 1795 3936
* 17 1035
* 3938 1
= 3939 3932
subst 315 17 2437 1795 2299
* 3938 946
= 3942 1
* 1 2601
= 1 3932
= 3932 1
* 64 2487
* 1704 1
* 5 70
= 3948 3949
spec 85 5 2608
spec 3950 2487 3951
* 64 2348
* 1704 2353
= 3954 3948
= 2087 3648
spec 66 730 1795
spec 3956 438 3957
refl 3953
law 3959
subst 3955 2348 2487 3958 3960
* 1 2353
= 3932 3962
= 70 2943
spec 66 5 1795
spec 3964 1 3965
refl 3931
law 3967
subst 3963 59 64 3966 3968
subst 3946 3953 3947 3961 3969
subst 3946 3947 3944 3952 3970
subst 3945 3931 3944 3971 3968
* 5 2613
* 730 1035
* 5 3974
* 17 3975
= 3976 1
* 59 2487
* 69 3974
* 1 3974
= 3979 3980
refl 3978
law 3982
subst 3981 59 64 3966 3983
= 1 3979
spec 2467 1 2468
spec 84 2487 3986
subst 3985 3978 3973 3987 3983
subst 3977 3978 3947 3984 3988
subst 3977 3947 3944 3952 3989
* 730 2437
* 5 3991
* 1035 946
* 17 3993
= 3994 70
= 3993 1
* 1 2348
* 5 2353
= 3998 59
refl 3997
law 4000
subst 3999 2348 2487 3958 4001
* 2435 438
* 1036 1
* 5 2087
= 4004 4005
spec 85 730 2608
spec 4006 438 4007
* 2007 438
* 2085 730
= 4010 2435
spec 3956 1 3957
refl 4009
law 4013
subst 4011 2007 2435 4012 4014
= 1 4010
* 2114 1
* 1087 59
= 4017 4018
all 4019
spec 86 730 1795
spec 4020 1 4021
spec 2545 438 4022
subst 4016 4009 3991 4023 4014
subst 3996 4009 4003 4015 4024
subst 3996 4003 3997 4008 4025
subst 3996 3997 2613 4002 4026
refl 3992
law 4028
subst 3995 3991 2613 4027 4029
* 17 2087
= 3939 4031
spec 2467 730 2468
spec 4032 2437 4033
subst 3943 3992 3973 4030 4034
subst 3943 3973 3944 3990 4035
subst 3943 3944 3931 3972 4036
subst 3940 2437 17 3941 4037
subst 3933 946 127 3937 4038
subst 2917 541 3931 4039 2913
imp 3565 3848
all 4041
all 4042
= 1648 3570
imp 4044 89
all 4045
imp 4046 89
+ 3575 599
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
imp 4055 89
imp 4043 4056
imp 4057 89
imp 4058 89
imp 941 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 3792 3899
all 4068
all 4069
imp 4070 3811
imp 4071 89
imp 4072 89
imp 941 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
* 127 3662
s 4082
+ 4083 1
= 4084 3905
imp 4085 89
all 4086
imp 4087 89
+ 3910 4082
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 3902 4097
imp 4098 89
imp 4099 89
imp 941 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4081 4108
* 2110 2081
* 5 4110
s 4111
+ 4112 1
= 4113 951
imp 4114 89
all 4115
imp 4116 89
+ 956 4111
= 142 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 876 4125
imp 1459 4126
all 4127
all 4128
imp 4129 1536
imp 4130 89
imp 4131 89
imp 941 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 1034 4126
all 4141
all 4142
* 127 3832
s 4144
+ 4145 1
= 4146 1057
imp 4147 89
all 4148
imp 4149 89
+ 1062 4144
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 4158 89
imp 4143 4159
imp 4160 89
imp 4161 89
imp 941 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4140 4170
all 4171
spec 1577 2348 1795
spec 4172 142 4173
spec 4109 59 4174
= 573 3570
imp 4176 89
all 4177
imp 4178 89
+ 3575 142
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 3568 4188
imp 4189 89
imp 4190 89
imp 941 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 3792 3633
all 4200
all 4201
= 3045 3797
imp 4203 89
all 4204
imp 4205 89
+ 3802 438
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4206 4212
imp 4213 89
imp 4214 89
imp 4202 4215
imp 4216 89
imp 4217 89
imp 941 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
s 1723
+ 4227 1
= 4228 3797
imp 4229 89
all 4230
imp 4231 89
+ 3802 1723
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4070 4241
imp 4242 89
imp 4243 89
imp 941 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 3822 4252
imp 4226 4253
= 184 1898
imp 4255 89
all 4256
imp 4257 89
* 5 2110
s 4259
+ 4260 1
= 4261 951
imp 4262 89
all 4263
imp 4264 89
+ 956 4259
= 142 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 876 4273
imp 4258 4274
all 4275
all 4276
* 3753 5
s 4278
= 573 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 142
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
imp 4277 4293
imp 4294 89
imp 4295 89
imp 941 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4258 3633
all 4305
all 4306
= 594 4279
imp 4308 89
all 4309
imp 4310 89
+ 4284 127
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 4307 4320
imp 4321 89
imp 4322 89
imp 941 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4258 4126
all 4332
all 4333
= 1648 4279
imp 4335 89
all 4336
imp 4337 89
+ 4284 599
= 17 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 89
imp 4334 4347
imp 4348 89
imp 4349 89
imp 941 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4331 4358
imp 4304 4359
all 4360
spec 4361 5 1795
spec 4254 1 4362
mp 4199 4363 1795
mp 3721 4364 1795
mp 4067 4175 4365
subst 3930 3931 541 4040 4366
intro 4367
mp 3520 1795 1795
intro 4369
intro 4370
mp 3722 1795 4371
intro 4372
dne 4373
mp 3520 4368 4374
intro 4375
mp 3721 1795 1795
intro 4377
intro 4378
mp 3722 1795 4379
intro 4380
dne 4381
mp 3721 4376 4382
intro 4383
mp 3723 4384 1795
mp 3877 1795 4385
intro 4386
gen 4387
mp 3725 3831 4388
intro 4389
dne 4390
intro 4391
mp 3522 1795 4371
intro 4393
dne 4394
mp 3520 4392 4395
intro 4396
mp 1896 1795 1795
intro 4398
intro 4399
mp 3522 1795 4400
intro 4401
dne 4402
mp 1896 4397 4403
intro 4404
mp 3523 4405 1795
mp 3707 1795 4406
intro 4407
gen 4408
mp 3525 3661 4409
intro 4410
dne 4411
intro 4412
intro 4413
gen 4414
gen 4415
intro 4416
gen 4417
mp 3381 3519 4418
gen 4419
gen 4420
mp 1679 3321 4421
intro 4422
imp 1082 89
all 4424
imp 4425 89
imp 1581 4426
all 4427
imp 992 89
all 4429
imp 4430 89
ind 1581
spec 4429 51 1795
spec 1221 1 1795
mp 1221 4433 4434
intro 4435
mp 4431 4432 4436
imp 3153 89
all 4438
imp 4439 89
spec 4438 2943 1795
s 2413
+ 4442 1
= 4443 3128
imp 4444 89
all 4445
imp 4446 89
+ 3133 2413
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 3125 4456
imp 4457 89
imp 4458 89
imp 941 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 1133 4467
imp 1459 1599
all 4469
all 4470
imp 4471 1536
imp 4472 89
imp 4473 89
imp 941 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
* 127 1035
s 4483
+ 4484 1
= 4485 1057
imp 4486 89
all 4487
imp 4488 89
+ 1062 4483
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 89
imp 3164 4498
imp 4499 89
imp 4500 89
imp 941 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4482 4509
all 4510
spec 1577 17 1795
spec 4511 5 4512
spec 4468 1 4513
mp 1547 4514 1795
mp 1574 4441 4515
intro 4516
mp 4440 1795 4517
intro 4518
gen 4519
mp 1580 1795 4520
intro 4521
dne 4522
intro 4523
gen 4524
mp 4428 4437 4525
gen 4526
mp 1583 4423 4527
intro 4528
s 2596
+ 4530 1
= 4531 3128
imp 4532 89
all 4533
imp 4534 89
+ 3133 2596
= 17 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 3125 4544
imp 4545 89
imp 4546 89
imp 941 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
* 438 1035
s 4556
+ 4557 1
= 4558 3536
imp 4559 89
all 4560
imp 4561 89
+ 3541 4556
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 4570 89
imp 3728 4571
imp 4572 89
imp 4573 89
imp 941 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 7 1265
imp 4583 89
all 4584
imp 4585 89
* 1 1265
+ 4587 5
= 730 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 876
imp 3530 4596
all 4597
all 4598
imp 4599 89
imp 4570 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 1379 876
imp 3757 4608
all 4609
all 4610
imp 4611 89
imp 3776 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 1498 1467
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 1465 4625
imp 4626 89
imp 4627 876
imp 1459 4628
all 4629
all 4630
imp 4631 89
imp 1455 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
all 4640
all 4641
spec 1490 5 1795
spec 4642 1 4643
spec 1488 277 4644
spec 4620 749 4645
* 730 1087
s 4647
+ 4648 1
= 4649 3763
imp 4650 89
all 4651
imp 4652 89
+ 3768 4647
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 3760 4662
imp 4663 89
imp 4664 89
imp 941 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 3882 1914
all 4674
all 4675
* 1035 1498
s 4677
+ 4678 1
= 4679 3905
imp 4680 89
all 4681
imp 4682 89
+ 3910 4677
= 17 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 4691 89
imp 4676 4692
imp 4693 89
imp 4694 89
imp 941 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
= 127 934
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 932 4708
imp 4709 89
= 438 869
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 867 4715
imp 4716 89
= 438 1840
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 1839 4722
imp 4723 89
imp 4717 4724
imp 3757 4725
all 4726
all 4727
= 127 4654
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4653 4733
imp 4734 89
imp 4735 89
imp 4728 4736
imp 4737 89
imp 4738 89
imp 4710 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
spec 4701 5 1795
spec 4742 1 1795
* 51 127
s 4747
= 926 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 51
= 142 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
= 265 1030
imp 4762 89
all 4763
imp 4764 89
= 265 3118
imp 4766 89
all 4767
imp 4768 89
* 51 142
s 4770
= 7 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 5
= 438 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
* 51 17
s 4785
= 7 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 5
= 127 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4784 4799
imp 4769 4800
spec 4598 0 1795
spec 4801 51 4802
spec 275 438 1795
mp 4765 4803 4804
mp 4761 4805 1795
mp 941 1795 4806
= 5 1035
imp 4808 89
* 949 438
s 4810
= 1586 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 1584
= 730 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
+ 949 1
= 4825 3526
imp 4826 89
all 4827
imp 4828 89
s 277
+ 4830 1
= 4831 3753
imp 4832 89
all 4833
imp 4834 89
* 4830 730
s 4836
= 7 4837
imp 4838 89
all 4839
imp 4840 89
* 1 4837
+ 4842 5
= 1035 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4841 4848
imp 4849 89
* 4830 142
s 4851
= 7 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 5
= 438 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4850 4865
imp 4835 4866
* 1 1087
imp 1474 4595
imp 3882 4869
all 4870
spec 4871 6 1795
spec 4867 4868 4872
= 4831 6
imp 4874 89
all 4875
imp 4876 89
imp 3012 4877
spec 190 6 1795
spec 4878 1035 4879
mp 1800 4880 1795
mp 4829 4873 4881
= 594 1498
imp 4883 89
all 4884
imp 4885 89
* 277 730
s 4887
= 7 4888
imp 4889 89
all 4890
imp 4891 89
* 1 4888
+ 4893 5
= 1035 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4892 4899
imp 4900 89
= 1835 4837
imp 4902 89
all 4903
imp 4904 89
+ 4842 1833
= 1035 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4905 4911
imp 4912 89
imp 4901 4913
imp 4886 4914
* 949 1035
s 4916
= 1901 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 1899
= 1087 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 1474 4930
imp 3792 4931
all 4932
spec 4933 5 1795
spec 4915 1 4934
mp 1800 4935 1795
all 4871
s 1898
= 184 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 1508
all 4943
all 4944
= 594 3753
imp 4946 89
all 4947
imp 4948 89
imp 917 4901
imp 4949 4950
imp 4945 4951
s 2081
= 184 4953
imp 4954 89
all 4955
imp 4956 89
* 183 1498
s 4958
= 7 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 5
= 1832 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 1474
imp 4957 4973
all 4974
all 4975
imp 4595 1474
imp 3882 4977
imp 4976 4978
all 4979
* 183 1832
s 4981
= 7 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 5
= 1898 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 1507
imp 1364 4996
all 4997
all 4998
imp 1379 1507
imp 1515 5000
imp 4999 5001
all 5002
all 5003
* 183 1898
s 5005
= 7 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 5
= 2081 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
= 1832 1372
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 1370 5024
imp 5025 89
imp 5019 5026
imp 1364 5027
all 5028
all 5029
= 1087 1420
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 1418 5035
imp 5036 89
imp 5037 4972
imp 1515 5038
imp 5030 5039
all 5040
all 5041
all 5042
* 183 2081
s 5044
= 7 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 5
= 2110 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
imp 5058 1379
imp 1364 5059
all 5060
all 5061
imp 1522 4995
imp 1515 5063
imp 5062 5064
all 5065
all 5066
all 5067
all 5068
= 2140 1500
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 1497 5074
imp 5075 89
imp 5076 1379
imp 1364 5077
all 5078
all 5079
= 2081 1372
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 1370 5085
imp 5086 89
imp 1522 5087
imp 1515 5088
imp 5080 5089
all 5090
all 5091
all 5092
all 5093
all 5094
spec 1531 438 1795
spec 5095 142 5096
spec 5069 127 5097
spec 5043 17 5098
spec 5004 3118 5099
spec 4980 5 5100
spec 4952 1 5101
mp 4937 5102 1795
mp 3530 5103 1795
mp 876 5104 1795
mp 4595 4936 5105
mp 4824 4882 5106
intro 5107
= 25 1087
imp 5109 89
all 5110
imp 5111 89
imp 616 3012
imp 136 5113
spec 225 5 1795
spec 5114 1035 5115
= 594 6
imp 5117 89
all 5118
imp 5119 89
imp 5120 136
spec 368 5 1795
spec 5121 1035 5122
mp 3530 5123 1795
mp 5112 5116 5124
mp 4809 5125 1795
mp 1800 5108 5126
mp 1598 1795 5127
intro 5128
* 17 1832
s 5130
+ 5131 1
s 6
* 5133 142
s 5134
= 5132 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 5130
= 438 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
subst 340 5 1035 1795 3206
s 3753
* 5150 142
s 5151
= 1835 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 1833
= 438 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
* 3526 127
s 5166
= 7 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 5
= 142 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
+ 3118 1
= 5181 5167
imp 5182 89
all 5183
imp 5184 89
+ 5172 1035
= 142 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
+ 3526 1
* 3753 142
s 5195
= 5194 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 1087
= 438 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
= 7 5196
imp 5210 89
all 5211
imp 5212 89
+ 5201 5
= 438 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
= 1035 1
imp 5221 5222
imp 5209 5223
* 3878 438
s 5225
= 184 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 17
= 730 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
= 7 5226
imp 5240 89
all 5241
imp 5242 89
+ 5231 5
= 730 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
imp 5251 119
imp 5239 5252
all 5253
= 184 4888
imp 5255 89
all 5256
imp 5257 89
+ 4893 17
= 1035 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5258 5264
imp 5265 89
imp 4901 119
imp 5266 5267
all 5268
all 5269
= 1087 898
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 896 5275
imp 5276 89
= 1087 910
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 909 5282
imp 5283 89
imp 5284 119
imp 5277 5285
all 5286
all 5287
all 5288
spec 923 127 1795
spec 5289 17 5290
spec 5270 1035 5291
spec 5254 730 5292
spec 5224 1 5293
* 3526 438
s 5295
= 5181 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 1035
= 730 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
= 5194 3526
imp 5310 89
all 5311
imp 5312 89
+ 3753 1
= 5314 3753
imp 5315 89
all 5316
imp 5317 89
* 3753 730
s 5319
= 7 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 5
= 1035 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 5333 5221
imp 5318 5334
spec 4871 1035 1795
spec 5335 730 5336
spec 107 3118 1795
mp 5313 5337 5338
mp 5309 5339 1795
mp 5193 5294 5340
= 184 1301
imp 5342 89
all 5343
imp 5344 89
* 1 1301
+ 5346 17
= 438 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
subst 5354 5 1035 1795 1795
mp 5180 5341 5355
subst 5165 730 1 5356 1795
subst 5148 1035 5 5149 5357
mp 1598 1795 5358
intro 5359
mp 4809 5129 5360
intro 5361
dne 5362
intro 5363
intro 5364
gen 5365
gen 5366
mp 3728 1795 5367
mp 4570 5368 1795
intro 5369
mp 4573 4807 5370
intro 5371
mp 4576 4746 5372
intro 5373
mp 4744 4745 5374
intro 5375
intro 5376
mp 4599 1795 1795
intro 5378
intro 5379
mp 4601 1795 5380
intro 5381
dne 5382
mp 4599 5377 5383
intro 5384
mp 4570 1795 1795
intro 5386
intro 5387
mp 4601 1795 5388
intro 5389
dne 5390
mp 4570 5385 5391
intro 5392
mp 4602 5393 1795
mp 4703 1795 5394
intro 5395
gen 5396
mp 4604 1795 5397
intro 5398
dne 5399
mp 4673 1795 5400
intro 5401
gen 5402
mp 4607 4646 5403
intro 5404
dne 5405
intro 5406
mp 1455 1795 1795
intro 5408
intro 5409
mp 1537 1795 5410
intro 5411
dne 5412
mp 1455 5407 5413
intro 5414
mp 1535 1795 1795
intro 5416
intro 5417
mp 1537 1795 5418
intro 5419
dne 5420
mp 1535 5415 5421
intro 5422
mp 1538 1795 1795
intro 5424
intro 5425
mp 1540 1795 5426
intro 5427
dne 5428
mp 1538 5423 5429
intro 5430
mp 941 1795 1795
intro 5432
intro 5433
mp 1540 1795 5434
intro 5435
dne 5436
mp 941 5431 5437
intro 5438
mp 1541 5439 1795
mp 4582 1795 5440
intro 5441
gen 5442
mp 1543 1795 5443
intro 5444
dne 5445
mp 4555 1795 5446
intro 5447
gen 5448
mp 1546 1795 5449
intro 5450
dne 5451
intro 5452
gen 5453
gen 5454
gen 5455
mp 1578 4529 5456
intro 5457
* 277 1035
s 5459
= 7 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 5
= 1087 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
imp 5473 89
all 5474
imp 1507 89
all 5476
imp 5477 89
= 1832 869
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 867 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
all 5488
spec 1028 730 1795
spec 5489 438 5490
spec 5478 5 5491
= 184 5460
imp 5493 89
all 5494
imp 5495 89
+ 5465 17
= 1087 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
* 572 1087
s 5505
= 7 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 5
= 1498 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
= 184 1268
imp 5520 89
all 5521
imp 5522 89
* 1 1268
+ 5524 17
= 730 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
= 7 1268
imp 5533 89
all 5534
imp 5535 89
+ 5524 5
= 730 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
* 572 730
s 5545
= 184 5546
imp 5547 89
all 5548
imp 5549 89
* 1 5546
+ 5551 17
= 1035 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5550 5557
imp 5558 89
= 7 5546
imp 5560 89
all 5561
imp 5562 89
+ 5551 5
= 1035 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 119
imp 5559 5572
* 574 1035
s 5574
= 184 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 17
= 1087 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
= 7 5575
imp 5589 89
all 5590
imp 5591 89
+ 5580 5
= 1087 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
imp 5600 119
imp 5588 5601
all 5602
* 277 1087
s 5604
= 184 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 17
= 1498 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
= 7 5605
imp 5619 89
all 5620
imp 5621 89
+ 5610 5
= 1498 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
imp 5630 119
imp 5618 5631
all 5632
all 5633
= 1832 898
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 896 5639
imp 5640 89
= 1832 910
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 909 5646
imp 5647 89
imp 5648 119
imp 5641 5649
all 5650
all 5651
all 5652
spec 923 438 1795
spec 5653 142 5654
spec 5634 17 5655
spec 5603 1 5656
spec 5573 5 5657
= 573 438
imp 5659 89
all 5660
imp 5661 89
imp 5519 5571
imp 5662 5663
imp 1459 4973
all 5665
spec 5666 17 1795
spec 5664 1 5667
mp 2977 5668 1795
mp 5473 5669 1795
mp 5544 5658 5670
mp 5532 5671 1795
subst 5519 1 5 5672 1795
mp 5504 1795 5673
intro 5674
gen 5675
mp 5475 5492 5676
intro 5677
dne 5678
intro 5679
intro 5680
intro 5681
gen 5682
gen 5683
gen 5684
gen 5685
gen 5686
gen 5687
gen 5688
mp 1532 5458 5689
intro 5690
imp 1260 254
imp 269 5692
all 5693
+ 438 17
+ 5695 1
= 5696 5
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5703 89
imp 269 5704
imp 5705 89
imp 5706 89
all 5707
+ 730 127
+ 5709 1
= 5710 5
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 1229 5715
imp 5716 89
imp 5717 89
imp 269 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
spec 1239 128 1795
spec 5723 5 5724
imp 1507 876
imp 1086 5726
all 5727
all 5728
imp 5729 89
imp 1614 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 1474 1427
imp 1459 5739
all 5740
all 5741
imp 5742 89
all 5743
+ 438 1
= 5745 5
imp 5746 89
all 5747
imp 5748 89
= 8 438
imp 5750 89
all 5751
imp 5752 89
imp 5753 254
imp 269 5754
all 5755
+ 730 1
= 5757 5
imp 5758 89
all 5759
imp 5760 89
imp 1507 1427
imp 1086 5762
all 5763
all 5764
imp 5765 89
all 5766
imp 5767 89
imp 5761 5768
imp 5756 5769
imp 269 5770
+ 1035 1
= 5772 5
imp 5773 89
all 5774
imp 5775 89
imp 4972 1427
imp 1364 5777
all 5778
all 5779
imp 5780 89
all 5781
imp 5782 89
imp 5776 5783
imp 1229 5784
imp 269 5785
all 5786
+ 1087 1
= 5788 5
imp 5789 89
all 5790
imp 5791 89
= 1898 1372
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 1370 5797
imp 5798 89
imp 5799 1427
imp 1364 5800
all 5801
all 5802
imp 5803 89
all 5804
imp 5805 89
imp 5792 5806
imp 1229 5807
imp 269 5808
all 5809
all 5810
spec 1440 142 1795
spec 5811 127 5812
spec 5787 17 5813
spec 5771 1 5814
mp 269 5815 1795
mp 5694 5816 1795
= 5745 5695
imp 5818 89
all 5819
imp 5820 89
= 5757 5709
imp 5822 89
all 5823
imp 5824 89
imp 5714 5761
imp 5825 5826
= 5772 17
imp 5828 89
all 5829
imp 5830 89
imp 123 5776
imp 5831 5832
all 5833
+ 142 5
spec 140 142 1795
spec 5834 5835 5836
spec 5827 1 5837
= 5835 5835
spec 5819 5 1795
refl 5835
law 5841
mp 5839 5840 5842
intro 5843
mp 5821 5838 5844
mp 5700 5845 1795
mp 5749 5817 5846
= 3045 1805
imp 5848 89
all 5849
imp 5850 89
+ 1810 438
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 4972 876
imp 1800 5860
all 5861
all 5862
imp 5863 89
imp 5859 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
* 574 127
s 5873
= 573 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 142
= 5 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
= 142 4588
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 4586 5892
imp 5893 89
= 127 4588
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 4586 5899
imp 5900 89
imp 5894 5901
imp 1086 5902
all 5903
all 5904
imp 5905 89
imp 5887 5906
imp 5907 89
imp 5908 89
all 5909
imp 5753 373
imp 269 5911
all 5912
= 8 730
imp 5914 89
all 5915
imp 5916 89
imp 5917 377
imp 269 5918
all 5919
* 1030 142
s 5921
= 184 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 17
= 5 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
= 438 1372
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 1370 5940
imp 5941 89
imp 5942 1386
imp 1800 5943
all 5944
all 5945
imp 5946 89
imp 5935 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 1226 5952
imp 5920 5953
imp 320 5954
imp 1226 512
imp 269 5956
all 5957
= 5 5525
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5523 5963
imp 5964 89
= 730 1467
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 1465 5970
imp 5971 89
= 127 1467
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 1465 5977
imp 5978 89
imp 5972 5979
imp 1364 5980
all 5981
all 5982
imp 5983 89
imp 5965 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 1260 5989
imp 5958 5990
imp 658 5991
all 5992
spec 1402 1 1795
spec 1401 5 5994
spec 5993 127 5995
spec 5955 17 5996
mp 345 5997 1795
mp 5913 5998 1795
= 5710 17
imp 6000 89
all 6001
imp 6002 89
= 128 5709
imp 6004 89
all 6005
imp 6006 89
+ 1035 142
= 143 6008
imp 6009 89
all 6010
imp 6011 89
+ 6008 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
imp 6017 1412
imp 6012 6018
= 5745 17
imp 6020 89
all 6021
imp 6022 89
imp 123 5749
imp 6023 6024
all 6025
spec 140 17 1795
spec 6026 5695 6027
spec 6019 5 6028
+ 17 438
= 6030 5695
spec 6005 438 1795
+ 1 127
= 128 6033
spec 15 17 1795
spec 6034 438 6035
mp 6031 6032 6036
intro 6037
mp 6007 6029 6038
mp 6003 6039 1795
mp 132 5999 6040
+ 1030 1
= 6042 3570
imp 6043 89
all 6044
imp 6045 89
+ 3575 730
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 4995 876
imp 3565 6055
all 6056
all 6057
imp 6058 89
imp 6054 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
spec 6065 1 1795
imp 1507 5901
imp 1086 6069
all 6070
all 6071
imp 6072 89
imp 5887 6073
imp 6074 89
spec 5867 17 1795
mp 5887 1795 1795
= 594 1087
imp 6078 89
all 6079
imp 6080 89
= 438 4894
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 4892 6086
imp 6087 89
= 142 4894
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 4892 6093
imp 6094 89
imp 6088 6095
imp 6081 6096
= 438 1467
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 1465 6102
imp 6103 89
imp 5972 6104
imp 3565 6105
all 6106
spec 6107 5 1795
spec 6097 1 6108
mp 1086 6109 1795
* 277 1498
s 6111
= 7 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 5
= 1832 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 6088
imp 6081 6126
imp 4995 5972
imp 3565 6128
all 6129
spec 6130 5 1795
spec 6127 1 6131
mp 1086 6132 1795
mp 1507 6133 1795
mp 5894 6110 6134
intro 6135
intro 6136
gen 6137
gen 6138
mp 6072 6077 6139
intro 6140
mp 6075 6076 6141
intro 6142
mp 5869 6068 6143
intro 6144
intro 6145
mp 5905 1795 1795
intro 6147
intro 6148
mp 5907 1795 6149
intro 6150
dne 6151
mp 5905 6146 6152
intro 6153
intro 6077
intro 6155
mp 5907 1795 6156
intro 6157
dne 6158
mp 5887 6154 6159
intro 6160
mp 5908 6161 1795
mp 6067 1795 6162
intro 6163
gen 6164
mp 5910 6041 6165
intro 6166
dne 6167
mp 5872 1795 6168
intro 6169
gen 6170
mp 5744 5847 6171
intro 6172
dne 6173
intro 6174
mp 5700 1795 1795
intro 6176
intro 6177
mp 5702 1795 6178
intro 6179
dne 6180
mp 5700 6175 6181
intro 6182
mp 5694 1795 1795
intro 6184
intro 6185
mp 5702 1795 6186
intro 6187
dne 6188
mp 5694 6183 6189
intro 6190
mp 5703 1795 1795
intro 6192
intro 6193
mp 5705 1795 6194
intro 6195
dne 6196
mp 5703 6191 6197
intro 6198
mp 269 1795 1795
intro 6200
intro 6201
mp 5705 1795 6202
intro 6203
dne 6204
mp 269 6199 6205
intro 6206
mp 5706 6207 1795
mp 5738 1795 6208
intro 6209
gen 6210
mp 5708 5725 6211
intro 6212
dne 6213
gen 6214
gen 6215
gen 6216
gen 6217
mp 1491 5691 6218
intro 6219
imp 1474 5901
imp 662 6221
all 6222
all 6223
imp 6224 89
all 6225
imp 6226 89
imp 1226 6227
all 6228
= 25 17
imp 6230 89
all 6231
imp 6232 89
spec 6228 5 1795
spec 107 5 1795
mp 6233 6234 6235
intro 6236
= 184 572
imp 6238 89
all 6239
imp 6240 89
imp 6241 6221
all 6242
all 6243
imp 6244 89
all 6245
imp 6246 89
imp 299 6247
imp 6228 6248
all 6249
= 2 17
imp 6251 89
all 6252
imp 6253 89
imp 945 1428
all 6255
all 6256
imp 6257 89
all 6258
imp 6259 89
imp 6254 6260
ind 6228
= 0 869
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 867 6267
imp 6268 89
imp 4595 6269
imp 945 6270
all 6271
all 6272
spec 6258 0 1795
= 184 17
imp 6275 89
all 6276
imp 6277 89
spec 196 5 1795
= 594 0
imp 6280 89
all 6281
imp 6282 89
imp 112 3012
imp 6283 6284
= 573 17
imp 6286 89
all 6287
imp 6288 89
= 573 5
imp 6290 89
all 6291
imp 6292 89
imp 123 6293
imp 6289 6294
all 6295
spec 140 6 1795
spec 6296 0 6297
spec 6285 5 6298
mp 945 6299 1795
spec 112 5 1795
mp 6254 6300 6301
mp 6278 6279 6302
intro 6303
dne 6304
intro 6305
intro 6306
gen 6307
gen 6308
mp 6273 6274 6309
intro 6310
intro 6311
mp 6261 6262 6312
mp 1226 1795 1795
= 184 574
imp 6315 89
all 6316
imp 6317 89
imp 1507 1386
imp 6318 6319
all 6320
all 6321
imp 6322 89
all 6323
imp 6324 89
imp 4901 89
all 6326
imp 1474 89
all 6328
imp 6329 89
= 1498 869
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 867 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
all 6340
spec 1028 438 1795
spec 6341 142 6342
spec 6330 5 6343
imp 4972 5979
imp 1034 6345
all 6346
all 6347
imp 6348 89
all 6349
imp 6350 89
* 572 438
s 6352
= 184 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 17
= 5 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
imp 6104 5979
imp 1459 6367
all 6368
all 6369
imp 6370 89
imp 6366 6371
imp 6372 89
imp 6373 89
all 6374
imp 5753 734
imp 269 6376
all 6377
* 574 730
s 6379
= 184 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 17
= 5 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
= 730 1500
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 1497 6398
imp 6399 89
= 127 1500
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 1497 6405
imp 6406 89
imp 6400 6407
imp 1086 6408
all 6409
all 6410
imp 6411 89
imp 6393 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 5753 6417
imp 6378 6418
imp 1722 6419
imp 1226 1932
imp 269 6421
all 6422
= 5 5497
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 5496 6428
imp 6429 89
= 1035 4965
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 4963 6435
imp 6436 89
= 127 4965
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 4963 6442
imp 6443 89
imp 6437 6444
imp 1364 6445
all 6446
all 6447
imp 6448 89
imp 6430 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 5917 6454
imp 6423 6455
imp 1718 6456
all 6457
= 1087 1372
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 1370 6463
imp 6464 89
imp 6465 1386
imp 1364 6466
all 6467
all 6468
imp 6469 89
imp 1360 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 1226 6475
imp 1353 6476
imp 320 6477
all 6478
all 6479
spec 1402 5 1795
spec 6480 127 6481
spec 6458 17 6482
spec 6420 1 6483
mp 658 6484 1795
= 8 1035
imp 6486 89
all 6487
imp 6488 89
imp 6489 734
imp 269 6490
spec 6491 1 1795
mp 269 6492 1795
= 143 730
imp 6494 89
all 6495
imp 6496 89
= 25 438
imp 6498 89
all 6499
imp 6500 89
imp 5749 123
imp 6501 6502
spec 140 1 1795
spec 139 127 6504
spec 6503 438 6505
mp 1260 6506 1795
mp 6497 6507 1795
mp 5917 6493 6508
intro 6509
intro 6510
gen 6511
mp 1263 6485 6512
= 5772 142
imp 6514 89
all 6515
imp 6516 89
imp 5792 123
imp 5112 6518
spec 139 730 6504
spec 6519 127 6520
* 572 1035
s 6522
= 7 6523
imp 6524 89
all 6525
imp 6526 89
* 1 6523
+ 6528 5
= 1087 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
= 8 1087
imp 6537 89
all 6538
imp 6539 89
imp 6536 6540
= 8 1498
imp 6542 89
all 6543
imp 6544 89
imp 1507 6545
all 6546
= 8 1832
imp 6548 89
all 6549
imp 6550 89
imp 5485 6551
all 6552
all 6553
spec 1407 730 1795
spec 6554 438 6555
spec 6547 17 6556
spec 6541 1 6557
mp 4901 6558 1795
mp 6489 6521 6559
mp 6517 6560 1795
mp 1260 6513 6561
imp 4995 6407
imp 3122 6563
all 6564
all 6565
imp 6566 89
all 6567
imp 6568 89
spec 6567 1 1795
= 5 438
imp 6571 89
= 594 1035
imp 6573 89
all 6574
imp 6575 89
= 730 5623
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 5622 6581
imp 6582 89
= 142 5623
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 5622 6588
imp 6589 89
imp 6583 6590
imp 6576 6591
= 438 4965
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 4963 6597
imp 6598 89
imp 6437 6599
imp 1800 6600
all 6601
spec 6602 5 1795
spec 6592 1 6603
mp 1459 6604 1795
* 277 1832
s 6606
= 7 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 5
= 1898 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
imp 6620 6583
imp 6576 6621
imp 5019 6437
imp 1800 6623
all 6624
spec 6625 5 1795
spec 6622 1 6626
mp 1459 6627 1795
mp 4972 6628 1795
mp 6104 6605 6629
intro 6630
= 25 730
imp 6632 89
all 6633
imp 6634 89
spec 5114 438 5115
spec 5121 438 5122
mp 1034 6637 1795
mp 6635 6636 6638
mp 6572 6639 1795
mp 1459 6631 6640
mp 5979 1795 6641
intro 6642
* 6 1087
s 6644
= 184 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 17
= 142 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
subst 340 5 438 1795 3206
* 1030 1498
s 6660
= 7 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 5
= 1832 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
* 3118 1087
s 6675
= 7 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 5
= 142 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
= 573 6661
imp 6690 89
all 6691
imp 6692 89
+ 6666 142
= 1832 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
* 3118 1832
s 6702
= 3045 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 438
= 1898 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
= 7 6703
imp 6717 89
all 6718
imp 6719 89
+ 6708 5
= 1898 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6720 6726
imp 6727 89
imp 6728 1995
imp 6716 6729
* 3526 1898
s 6731
= 184 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 17
= 2081 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
= 7 6732
imp 6746 89
all 6747
imp 6748 89
+ 6737 5
= 2081 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 119
imp 6745 6758
all 6759
* 277 2081
s 6761
= 184 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 17
= 2110 6768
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
= 2110 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 119
imp 6775 6788
all 6789
all 6790
= 2140 898
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 896 6796
imp 6797 89
= 2140 910
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 909 6803
imp 6804 89
imp 6805 119
imp 6798 6806
all 6807
all 6808
all 6809
spec 923 1498 1795
spec 6810 1087 6811
spec 6791 438 6812
spec 6760 127 6813
spec 6730 1 6814
mp 6701 6815 1795
mp 6674 6816 1795
subst 6689 127 1 6817 1795
intro 6818
* 6 1832
s 6820
= 184 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 17
= 1898 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
= 1 730
refl 438
law 6836
subst 6835 438 5 6659 6837
subst 6834 5 438 6838 1795
mp 6674 6819 6839
subst 6658 438 5 6659 6840
mp 5979 1795 6841
intro 6842
mp 6572 6643 6843
intro 6844
dne 6845
intro 6846
intro 6847
gen 6848
gen 6849
mp 6348 6570 6850
intro 6851
intro 6852
mp 6370 1795 1795
intro 6854
intro 6855
mp 6372 1795 6856
intro 6857
dne 6858
mp 6370 6853 6859
intro 6860
mp 6366 1795 1795
intro 6862
intro 6863
mp 6372 1795 6864
intro 6865
dne 6866
mp 6366 6861 6867
intro 6868
mp 6373 6869 1795
mp 6569 1795 6870
intro 6871
gen 6872
mp 6375 6562 6873
intro 6874
dne 6875
mp 6351 1795 6876
intro 6877
gen 6878
mp 6327 6344 6879
intro 6880
dne 6881
mp 6325 1795 6882
intro 6883
gen 6884
mp 6226 6314 6885
intro 6886
dne 6887
intro 6888
= 25 183
imp 6890 89
all 6891
imp 6892 89
imp 201 123
imp 6893 6894
spec 139 208 6504
spec 6895 17 6896
spec 117 1 1795
mp 117 6897 6898
mp 299 6899 1795
mp 1226 6889 6900
intro 6901
intro 6902
gen 6903
mp 6250 6313 6904
mp 6229 6237 6905
intro 6906
intro 6907
intro 6908
gen 6909
gen 6910
gen 6911
gen 6912
mp 1441 6220 6913
intro 6914
mp 873 1795 1795
intro 6916
intro 6917
mp 875 1795 6918
intro 6919
dne 6920
+ 5 868
= 6922 142
spec 6499 868 1795
* 5 892
+ 17 6925
= 6926 1
= 1 438
refl 142
law 6929
subst 6928 142 869 1795 6930
= 25 42
spec 15 5 1795
spec 6932 868 6933
subst 6927 869 142 6931 6934
mp 6923 6924 6935
intro 6936
mp 6501 1795 6937
intro 6938
gen 6939
mp 872 6921 6940
intro 6941
dne 6942
intro 6943
gen 6944
gen 6945
gen 6946
gen 6947
mp 1408 6915 6948
intro 6949
* 6 438
s 6951
* 6952 1
* 6353 17
s 6954
= 6953 6955
imp 6956 89
all 6957
imp 6958 89
imp 540 6959
all 6960
imp 6961 89
all 6962
imp 219 512
imp 269 6964
all 6965
* 6 730
s 6967
* 6968 1
* 4888 17
s 6970
= 6969 6971
imp 6972 89
all 6973
imp 6974 89
imp 299 6975
all 6976
imp 6977 89
all 6978
imp 6979 89
imp 6966 6980
imp 658 6981
spec 1316 17 1795
spec 6982 5 6983
mp 320 6984 1795
mp 1353 6985 1795
= 594 6353
imp 6987 89
all 6988
imp 6989 89
+ 6358 127
= 5 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 1474 5979
imp 1459 6999
all 7000
all 7001
imp 7002 89
imp 6998 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
* 892 5
s 7009
* 891 438
+ 7011 17
* 7010 7012
+ 438 7013
= 7014 898
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 896 7019
imp 7020 89
* 6380 127
s 7022
* 6379 1035
+ 7024 142
* 7023 7025
+ 1035 7026
= 7027 1372
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 1370 7032
imp 7033 89
imp 1379 7034
imp 1364 7035
all 7036
all 7037
imp 7038 89
imp 7021 7039
imp 7040 89
s 877
* 862 142
+ 7043 5
* 7042 7044
+ 142 7045
spec 7006 7046 1795
= 25 891
imp 7048 89
all 7049
imp 7050 89
imp 136 5120
spec 190 5 1795
spec 7052 862 7053
= 143 891
imp 7055 89
all 7056
imp 7057 89
= 25 142
imp 7059 89
all 7060
imp 7061 89
= 128 438
imp 7063 89
all 7064
imp 7065 89
imp 5749 136
imp 7066 7067
= 143 17
imp 7069 89
all 7070
imp 7071 89
imp 123 1412
imp 7072 7073
all 7074
spec 140 5 1795
spec 7075 127 7076
spec 7068 862 7077
mp 7062 7078 1795
+ 4770 1
= 7080 891
imp 7081 89
all 7082
imp 7083 89
= 143 4770
imp 7085 89
all 7086
imp 7087 89
* 51 438
= 5745 7089
imp 7090 89
all 7091
imp 7092 89
+ 7089 1
= 7094 5
imp 7095 89
all 7096
imp 7097 89
imp 7098 5749
imp 7093 7099
= 5757 17
imp 7101 89
all 7102
imp 7103 89
imp 123 5761
imp 7104 7105
all 7106
spec 140 127 1795
spec 7107 4747 7108
spec 7100 862 7109
= 127 4747
imp 1995 5749
spec 125 127 1795
spec 7112 4747 7113
= 1 4770
spec 56 127 1795
refl 4747
law 7117
subst 7115 4747 127 7116 7118
mp 7111 7114 7119
mp 7088 7110 7120
= 143 142
imp 7122 89
all 7123
imp 7124 89
= 265 277
imp 7126 89
all 7127
imp 7128 89
= 265 572
imp 7130 89
all 7131
imp 7132 89
= 7094 579
imp 7134 89
all 7135
imp 7136 89
imp 5749 7137
imp 7133 7138
= 265 574
imp 7140 89
all 7141
imp 7142 89
+ 4785 1
= 7144 1107
imp 7145 89
all 7146
imp 7147 89
imp 123 7148
imp 7143 7149
all 7150
= 7144 163
imp 7152 89
all 7153
imp 7154 89
imp 123 7155
imp 320 7156
all 7157
all 7158
spec 172 51 1795
spec 7159 183 7160
spec 7151 127 7161
spec 7139 127 7162
spec 275 17 1795
mp 7129 7163 7164
spec 107 127 1795
mp 7125 7165 7166
mp 7084 7121 7167
mp 7058 7079 7168
mp 7051 7054 7169
mp 896 1795 7170
* 1 7044
+ 7172 142
* 7173 863
+ 7174 5
= 7046 7175
spec 7016 7173 1795
s 1331
* 7178 7012
+ 438 7179
* 1 7012
+ 7181 438
* 7182 892
+ 7183 17
= 7180 7184
* 6353 1
s 7186
* 6352 730
+ 7188 5
* 7187 7189
+ 730 7190
* 1 7189
+ 7192 730
* 7193 6353
+ 7194 5
= 7191 7195
all 7196
* 6380 1
s 7198
* 6379 17
+ 7200 5
* 7199 7201
+ 17 7202
* 1 7201
+ 7204 17
* 7205 6380
+ 7206 5
= 7203 7207
all 7208
all 7209
spec 1329 862 1795
spec 7210 142 7211
spec 7197 5 7212
spec 7185 1 7213
mp 7176 7177 7214
intro 7215
mp 7018 7171 7216
intro 7217
mp 7021 1795 7218
* 1366 1
= 7220 7026
imp 7221 89
all 7222
imp 7223 89
* 5460 1
= 7225 5
imp 7226 89
all 7227
imp 7228 89
+ 1087 5
= 7230 5497
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 5496 7235
imp 7236 89
imp 7229 7237
imp 5504 7238
+ 7188 127
* 6955 7240
= 184 5506
imp 7242 89
all 7243
imp 7244 89
+ 5511 17
= 1498 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
* 5506 1
= 7254 5
imp 7255 89
all 7256
imp 7257 89
+ 1498 5
= 7259 7246
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7245 7264
imp 7265 89
imp 7258 7266
imp 7253 7267
all 7268
= 184 6112
imp 7270 89
all 7271
imp 7272 89
+ 6117 17
= 1832 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7273 7279
imp 7280 89
* 6112 1
= 7282 5
imp 7283 89
all 7284
imp 7285 89
+ 1832 5
= 7287 7274
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7273 7292
imp 7293 89
imp 7286 7294
imp 7281 7295
all 7296
all 7297
= 1898 898
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 896 7303
imp 7304 89
+ 1898 5
= 7306 898
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 896 7311
imp 7312 89
imp 1335 7313
imp 7305 7314
all 7315
all 7316
all 7317
spec 1349 730 1795
spec 7318 438 7319
spec 7298 5 7320
spec 7269 1 7321
spec 7239 7241 7322
mp 1379 7323 1795
= 7220 7023
imp 7325 89
all 7326
imp 7327 89
* 1030 1035
s 7329
* 7330 142
s 7331
= 7225 7332
imp 7333 89
all 7334
imp 7335 89
* 7332 5
= 7225 7337
imp 7338 89
all 7339
imp 7340 89
imp 7336 7341
= 7254 17
imp 7343 89
all 7344
imp 7345 89
= 7254 69
imp 7347 89
all 7348
imp 7349 89
imp 7346 7350
all 7351
spec 800 6952 1795
spec 7352 6955 7353
spec 7342 7240 7354
= 7 730
imp 7356 89
all 7357
imp 7358 89
* 6 1035
s 7360
* 7361 1
= 7362 7332
imp 7363 89
all 7364
imp 7365 89
imp 7359 7366
spec 7367 5 1795
mp 1364 7368 1795
mp 7328 7355 7369
mp 7224 7324 7370
intro 7371
intro 7372
gen 7373
gen 7374
mp 7038 7219 7375
intro 7376
mp 7041 7047 7377
intro 7378
mp 7008 1795 7379
intro 7380
gen 7381
mp 6963 6986 7382
intro 7383
dne 7384
intro 7385
intro 7386
intro 7387
gen 7388
gen 7389
gen 7390
gen 7391
mp 1403 6950 7392
intro 7393
mp 896 1795 1795
intro 7395
intro 7396
mp 904 1795 7397
intro 7398
dne 7399
mp 896 1795 7400
mp 902 1795 1795
intro 7402
intro 7403
mp 904 1795 7404
intro 7405
dne 7406
+ 730 17
= 7408 6991
imp 7409 89
all 7410
imp 7411 89
= 7186 17
imp 7413 89
all 7414
+ 1035 127
+ 6385 142
= 7416 7417
imp 7418 89
all 7419
imp 7420 89
* 8 6353
+ 7422 127
= 7408 7423
spec 7419 8 1795
* 18 6380
+ 7426 142
= 6033 7427
* 5 6353
+ 7429 127
= 1 1035
refl 730
law 7432
subst 7431 730 7430 1795 7433
* 17 6380
+ 7435 142
+ 7436 1
= 7437 7427
* 6380 5
= 1 7439
refl 7186
law 7441
subst 7440 7186 17 1795 7442
subst 315 17 7186 7443 2299
+ 7436 7439
= 7445 1
* 5 2408
+ 1191 127
+ 7447 7448
+ 5 7449
+ 2437 7450
+ 2599 7451
+ 1 7452
= 1 7427
= 7427 1
+ 7447 1191
+ 5 7456
+ 2437 7457
+ 2599 7458
+ 1 7459
+ 7460 127
* 17 2487
+ 7462 2525
+ 17 7463
+ 946 7464
+ 2601 7465
+ 5 7466
+ 7467 142
= 7468 1
+ 7459 127
+ 1 7470
+ 7466 142
+ 5 7472
= 7473 8
= 7472 1
+ 7458 127
+ 2599 7476
+ 7465 142
+ 2601 7478
+ 2601 1
= 7479 7480
= 7478 1
+ 7457 127
+ 2437 7483
+ 7464 142
+ 946 7485
+ 946 1
= 7486 7487
= 7485 1
+ 7456 127
+ 5 7490
+ 7463 142
+ 17 7492
= 7493 25
+ 7463 1
+ 2525 1
+ 7462 7496
= 7495 7497
* 127 3974
+ 7499 5
+ 7500 1
+ 7499 8
= 7501 7502
all 7503
spec 23 7447 1795
spec 7504 1191 7505
spec 7498 127 7506
refl 7491
law 7508
subst 7494 7490 7449 7507 7509
+ 7464 1
+ 17 7495
= 7511 7512
+ 127 8
= 174 7514
all 7515
spec 23 5 1795
spec 7516 7456 7517
spec 7513 127 7518
subst 7489 7491 7450 7510 7519
refl 7484
law 7521
subst 7488 7483 7450 7520 7522
+ 7465 1
+ 946 7511
= 7524 7525
+ 3938 5
+ 7527 1
+ 3938 8
= 7528 7529
all 7530
spec 23 2437 1795
spec 7531 7457 7532
spec 7526 127 7533
subst 7482 7484 7451 7523 7534
refl 7477
law 7536
subst 7481 7476 7451 7535 7537
+ 7466 1
+ 2601 7524
= 7539 7540
* 17 3974
+ 7542 5
+ 7543 1
+ 7542 8
= 7544 7545
all 7546
spec 23 2599 1795
spec 7547 7458 7548
spec 7541 127 7549
subst 7475 7477 7452 7538 7550
refl 7471
law 7552
subst 7474 7470 7452 7551 7553
+ 7467 1
+ 5 7539
= 7555 7556
spec 23 1 1795
spec 22 7459 7558
spec 7557 127 7559
subst 7469 7471 7453 7554 7560
+ 1 142
= 7427 7562
= 7426 1
+ 2408 438
+ 51 7565
* 13 7566
+ 5 17
+ 2487 730
+ 51 7569
* 7568 7570
= 7571 1
+ 2599 2437
+ 1 7573
+ 7574 7457
+ 2601 946
+ 5 7576
+ 7577 7464
= 7578 1
+ 7573 7457
+ 1 7580
+ 7576 7464
+ 5 7582
= 7583 8
+ 7576 1
+ 2601 7487
= 7585 7586
spec 7547 2437 7548
spec 7587 7457 7588
refl 7581
law 7590
subst 7584 7580 7459 7589 7591
+ 7577 1
+ 5 7585
= 7593 7594
spec 22 7573 7558
spec 7595 7457 7596
subst 7579 7581 7460 7592 7597
* 1 7566
* 5 7566
+ 7599 7600
* 5 7570
* 17 7570
+ 7602 7603
= 7604 1
+ 7574 7600
+ 7577 7603
= 7607 7593
= 7603 1
* 5 51
* 5 7565
+ 7610 7611
* 17 51
* 17 7569
+ 7613 7614
= 7615 1
+ 5 7611
+ 17 7614
= 7618 25
+ 2487 1
* 17 7620
+ 7462 70
= 7621 7622
* 127 8
+ 163 321
= 7624 7625
all 7626
spec 74 5 1795
spec 7627 2408 7628
spec 7623 438 7629
refl 7617
law 7631
subst 7619 7611 7456 7630 7632
+ 1 7614
= 7615 7634
spec 53 5 1795
refl 7612
law 7637
subst 7635 7610 5 7636 7638
subst 7616 7617 7457 7633 7639
* 17 265
+ 7613 70
= 7641 7642
spec 7627 51 7628
spec 7643 7565 7644
subst 7609 7612 7457 7640 7645
refl 7606
law 7647
subst 7608 7600 7457 7646 7648
+ 1 7603
= 7604 7650
= 7602 1
* 1 7565
+ 52 7653
* 5 7569
+ 7610 7655
= 7656 1
+ 1 7653
+ 5 7655
= 7659 8
* 5 7620
+ 2601 59
= 7661 7662
spec 74 1 1795
spec 73 2408 7664
spec 7663 438 7665
refl 7658
law 7667
subst 7660 7653 7573 7666 7668
+ 1 7655
= 7656 7670
spec 53 1 1795
refl 7654
law 7673
subst 7671 52 1 7672 7674
subst 7657 7658 7574 7669 7675
* 5 265
+ 7610 59
= 7677 7678
spec 73 51 7664
spec 7679 7565 7680
subst 7652 7654 7574 7676 7681
refl 7601
law 7683
subst 7651 7599 7574 7682 7684
subst 7605 7606 7575 7649 7685
* 7568 1
+ 59 70
= 7687 7688
spec 80 1 1795
spec 79 5 7690
spec 7689 7566 7691
subst 7572 7601 7575 7686 7692
subst 7572 7575 7460 7598 7693
* 13 6353
* 7568 6380
= 7696 7687
= 6380 1
+ 7565 51
+ 7569 51
= 7700 1
+ 51 438
+ 2408 7702
+ 2487 265
+ 51 7620
= 7704 7705
+ 3974 8
+ 3974 1
+ 5 7708
= 7707 7709
all 7710
spec 34 2408 1795
spec 7711 51 7712
spec 7706 438 7713
+ 438 51
+ 2408 7715
+ 730 51
+ 2487 7717
= 7718 7620
+ 1 730
= 5757 7720
spec 15 438 1795
spec 7721 51 7722
refl 7716
law 7724
subst 7719 7715 7702 7723 7725
+ 7569 1
+ 2487 5757
= 7727 7728
+ 3974 5
+ 7730 1
= 7731 7707
all 7732
spec 23 2408 1795
spec 7733 438 7734
spec 7729 51 7735
subst 7701 7716 7703 7726 7736
subst 7701 7703 7566 7714 7737
s 7565
= 1 7700
+ 7565 0
s 7741
+ 7569 0
s 7743
= 7744 208
add0 7565
law 7746
refl 7742
law 7748
subst 7745 7741 7565 7747 7749
addS 7565 0
law 7751
subst 7701 7742 7739 7750 7752
refl 7699
law 7754
subst 7740 7699 7739 7753 7755
= 6380 208
= 6379 1
+ 51 142
* 7759 438
* 7702 730
= 7761 1
+ 438 2408
spec 7721 2408 7722
+ 7089 2408
* 51 730
+ 7766 2487
+ 1 2487
= 7767 7768
spec 56 438 1795
refl 7765
law 7771
subst 7769 7089 438 7770 7772
* 7702 1
+ 55 441
= 7774 7775
+ 51 5
* 7777 1
+ 55 59
= 7778 7779
all 7780
spec 80 51 1795
spec 7781 142 7782
spec 7776 438 7783
subst 7762 7765 7763 7773 7784
subst 7762 7763 7565 7764 7785
= 6379 2435
= 574 1
+ 142 51
+ 1 438
= 5745 7790
spec 15 142 1795
spec 7791 51 7792
= 1 7715
= 7715 1
+ 142 0
s 7796
+ 438 0
s 7798
= 7799 208
add0 142
law 7801
refl 7797
law 7803
subst 7800 7796 142 7802 7804
addS 142 0
law 7806
subst 7795 7797 572 7805 7807
refl 7789
law 7809
subst 7794 7789 572 7808 7810
subst 7788 7789 7759 7793 7811
refl 6352
law 7813
subst 7787 572 7759 7812 7814
subst 7758 7760 7565 7786 7815
refl 6353
law 7817
subst 7757 6352 7565 7816 7818
subst 7698 7739 7699 7756 7819
subst 7698 7699 7566 7738 7820
refl 7695
law 7822
subst 7697 6353 7566 7821 7823
= 7426 6385
spec 6932 1 6933
refl 7422
law 7827
subst 7825 8 13 7826 7828
subst 7564 7695 7567 7824 7829
subst 7564 7567 7460 7694 7830
refl 7423
law 7832
subst 7563 7422 7460 7831 7833
subst 7455 7461 7453 7561 7834
subst 7454 7423 7453 7835 7833
+ 7450 7574
+ 2525 142
+ 7462 7838
+ 17 7839
+ 7840 7577
= 7841 1
+ 2437 7449
+ 2599 7843
+ 1 7844
+ 5 7845
+ 946 7839
+ 2601 7847
+ 5 7848
+ 17 7849
= 7850 1
+ 5 7844
+ 1 7852
+ 17 7848
+ 5 7854
= 7855 8
= 7854 1
+ 5 7843
+ 2599 7858
+ 17 7847
+ 2601 7860
= 7861 7480
+ 17 7487
+ 946 25
= 7863 7864
+ 5 128
= 7514 7866
all 7867
spec 34 5 1795
spec 7868 2437 7869
spec 7865 7449 7870
refl 7859
law 7872
subst 7862 7858 7451 7871 7873
+ 17 7480
+ 2601 25
= 7875 7876
spec 7868 2599 7869
spec 7877 7843 7878
subst 7857 7859 7452 7874 7879
refl 7853
law 7881
subst 7856 7852 7452 7880 7882
spec 7868 1 7869
spec 32 7844 7884
subst 7851 7853 7453 7883 7885
+ 7449 7574
+ 5 7887
+ 7839 7577
+ 17 7889
= 7890 25
= 7889 1
+ 2437 7448
+ 2599 7893
+ 1 7894
+ 7447 7895
+ 946 7838
+ 2601 7897
+ 5 7898
+ 7462 7899
= 7900 1
+ 7447 7894
+ 1 7902
+ 7462 7898
+ 5 7904
= 7905 8
= 7904 1
+ 7447 7893
+ 2599 7908
+ 7462 7897
+ 2601 7910
= 7911 7480
+ 7462 7487
+ 7462 1
+ 946 7914
= 7913 7915
+ 7499 1
+ 5 7917
= 7502 7918
all 7919
spec 34 7447 1795
spec 7920 2437 7921
spec 7916 7448 7922
refl 7909
law 7924
subst 7912 7908 7843 7923 7925
+ 7462 7480
+ 2601 7914
= 7927 7928
spec 7920 2599 7921
spec 7929 7893 7930
subst 7907 7909 7844 7926 7931
refl 7903
law 7933
subst 7906 7902 7844 7932 7934
+ 7462 8
+ 5 7914
= 7936 7937
spec 7920 1 7921
spec 7938 7894 7939
subst 7901 7903 7845 7935 7940
+ 7448 7574
+ 7447 7942
+ 7838 7577
+ 7462 7944
= 7945 7914
= 7944 1
+ 2437 127
+ 2599 7948
+ 1 7949
+ 1191 7950
+ 946 142
+ 2601 7952
+ 5 7953
+ 2525 7954
= 7955 1
+ 1191 7949
+ 1 7957
+ 2525 7953
+ 5 7959
= 7960 8
= 7959 1
+ 1191 7948
+ 2599 7963
+ 2525 7952
+ 2601 7965
= 7966 7480
+ 2525 7487
+ 946 7496
= 7968 7969
+ 4483 8
+ 4483 1
+ 5 7972
= 7971 7973
all 7974
spec 34 1191 1795
spec 7975 2437 7976
spec 7970 127 7977
refl 7964
law 7979
subst 7967 7963 7893 7978 7980
+ 2525 7480
+ 2601 7496
= 7982 7983
spec 7975 2599 7976
spec 7984 7948 7985
subst 7962 7964 7894 7981 7986
refl 7958
law 7988
subst 7961 7957 7894 7987 7989
+ 2525 8
+ 5 7496
= 7991 7992
spec 7975 1 7976
spec 7993 7949 7994
subst 7956 7958 7895 7990 7995
+ 127 7574
+ 1191 7997
+ 142 7577
+ 2525 7999
= 8000 7496
= 7999 1
+ 127 7573
+ 1 8003
+ 142 7576
+ 5 8005
= 8006 8
= 8005 1
+ 127 2437
+ 2599 8009
+ 142 946
+ 2601 8011
= 8012 7480
= 143 7562
spec 15 127 1795
spec 8014 2437 8015
refl 8010
law 8017
subst 8013 8009 7948 8016 8018
+ 142 7480
+ 2601 143
= 8020 8021
+ 438 8
+ 5 5745
= 8023 8024
all 8025
spec 34 127 1795
spec 8026 2599 8027
spec 8022 2437 8028
subst 8008 8010 7949 8019 8029
refl 8004
law 8031
subst 8007 8003 7949 8030 8032
+ 142 8
+ 5 143
= 8034 8035
spec 8026 1 8027
spec 8036 7573 8037
subst 8002 8004 7950 8033 8038
refl 7998
law 8040
subst 8001 7997 7950 8039 8041
+ 7838 1
+ 2525 143
= 8043 8044
+ 4483 5
+ 8046 1
= 8047 7971
all 8048
spec 23 1191 1795
spec 8049 127 8050
spec 8045 7574 8051
subst 7947 7998 7951 8042 8052
subst 7947 7951 7895 7996 8053
refl 7943
law 8055
subst 7946 7942 7895 8054 8056
+ 7839 1
+ 7462 8043
= 8058 8059
spec 7504 7448 7505
spec 8060 7574 8061
subst 7892 7943 7896 8057 8062
subst 7892 7896 7845 7941 8063
refl 7888
law 8065
subst 7891 7887 7845 8064 8066
+ 7840 1
+ 17 8058
= 8068 8069
spec 7516 7449 7517
spec 8070 7574 8071
subst 7842 7888 7846 8067 8072
subst 7842 7846 7453 7886 8073
+ 7450 7186
+ 7840 7439
= 8076 8068
= 7439 1
* 7566 1
* 7570 5
= 8080 1
* 7565 1
+ 55 8082
* 7569 5
+ 927 8084
= 8085 1
+ 1 8082
+ 5 8084
= 8088 8
= 8084 1
+ 2702 441
* 2487 5
+ 8092 2058
= 8093 1
+ 2599 441
+ 2601 2058
= 8096 7480
refl 8095
law 8098
subst 8097 441 2437 2653 8099
+ 1 2058
= 8093 8101
= 8092 1
* 142 2437
* 438 946
= 8105 1
* 2594 438
spec 2729 438 2730
* 474 438
* 439 730
= 8110 2435
refl 8109
law 8112
subst 8111 474 2594 2677 8113
= 1 8110
spec 2624 438 2740
subst 8115 8109 8104 8116 8113
subst 8106 8109 8107 8114 8117
subst 8106 8107 2599 8108 8118
* 438 2058
= 8120 441
refl 2703
law 8122
subst 8121 441 2437 2653 8123
spec 2559 1 2560
subst 8103 2703 8104 8124 8125
subst 8103 8104 2599 8119 8126
refl 8091
law 8128
subst 8102 2702 2599 8127 8129
subst 8094 8095 7573 8100 8130
* 7569 1
+ 2557 2007
= 8132 8133
* 7730 1
* 3974 1
+ 8136 59
= 8135 8137
all 8138
spec 80 2408 1795
spec 8139 438 8140
spec 8134 1 8141
subst 8090 8091 7573 8131 8142
refl 8087
law 8144
subst 8089 8082 7573 8143 8145
+ 1 8084
= 8085 8147
spec 56 1 1795
refl 8083
law 8150
subst 8148 55 1 8149 8151
subst 8086 8087 7574 8146 8152
* 7570 1
+ 55 8132
= 8154 8155
spec 7781 7565 7782
spec 8156 1 8157
subst 8081 8083 7574 8153 8158
= 7439 64
subst 8160 6353 7566 7821 7442
subst 8078 8079 7574 8159 8161
refl 8075
law 8163
subst 8077 7186 7574 8162 8164
+ 1 7439
= 7445 8166
= 7436 1
= 7436 7562
= 7435 1
= 7435 70
refl 7429
law 8172
subst 8171 6353 7566 7821 8173
subst 8170 7600 7457 7646 8174
refl 7430
law 8176
subst 8169 7429 7457 8175 8177
subst 8168 7483 7450 7520 8178
+ 7430 7186
refl 8180
law 8181
subst 8167 7430 7450 8179 8182
subst 7446 8075 7837 8165 8183
subst 7446 7837 7453 8074 8184
subst 7446 7453 7423 7836 8185
subst 7438 7186 17 7444 8186
subst 7428 7430 730 7434 8187
mp 7424 7425 8188
intro 8189
mp 7421 1795 8190
intro 8191
gen 8192
mp 7415 1795 8193
intro 8194
dne 8195
mp 7412 1795 8196
intro 8197
gen 8198
mp 901 7407 8199
intro 8200
dne 8201
mp 1340 7401 8202
intro 8203
intro 8204
intro 8205
gen 8206
gen 8207
gen 8208
gen 8209
gen 8210
mp 1350 7394 8211
intro 8212
* 1442 600
+ 127 8214
= 8215 1
* 1 2945
* 127 127
* 17 8218
* 1 8219
+ 17 754
+ 5 8221
+ 8220 8222
+ 2564 8223
+ 8217 8224
+ 64 8225
* 5 600
+ 8227 127
* 8228 572
+ 8229 17
= 1 8230
= 8230 1
+ 8220 8221
+ 2564 8233
+ 8217 8234
+ 64 8235
+ 8236 5
* 5 749
* 5 2700
* 142 142
* 127 8240
* 5 8241
+ 127 2700
+ 8242 8243
+ 8239 8244
+ 8238 8245
+ 1704 8246
+ 8247 17
= 8248 1
+ 8235 5
+ 64 8250
+ 8246 17
+ 1704 8252
+ 1704 1
= 8253 8254
= 8252 1
+ 8234 5
+ 8217 8257
+ 8245 17
+ 8238 8259
+ 8238 1
= 8260 8261
= 8259 1
+ 8233 5
+ 2564 8264
+ 8244 17
+ 8239 8266
+ 8239 1
= 8267 8268
= 8266 1
+ 8221 5
+ 8220 8271
+ 8243 17
+ 8242 8273
+ 8242 1
= 8274 8275
= 8273 1
+ 5 754
+ 17 8278
+ 127 25
+ 17 128
= 8280 8281
all 8036
spec 34 17 1795
spec 8283 5 8284
spec 8282 754 8285
+ 754 5
+ 17 8287
+ 2700 17
+ 127 8289
= 8290 128
+ 2700 1
+ 1 2700
= 8292 8293
spec 15 754 1795
spec 8294 5 8295
refl 8288
law 8297
subst 8291 8287 8278 8296 8298
+ 8243 1
+ 127 8292
= 8300 8301
+ 5835 1
= 8303 8034
all 8304
spec 23 17 1795
spec 8305 754 8306
spec 8302 5 8307
subst 8277 8288 8279 8299 8308
subst 8277 8279 8222 8286 8309
refl 8272
law 8311
subst 8276 8271 8222 8310 8312
+ 8244 1
+ 8242 8300
= 8314 8315
* 438 438
* 142 8317
* 17 8318
+ 8319 5
+ 8320 1
+ 8319 8
= 8321 8322
all 8323
spec 23 8220 1795
spec 8324 8221 8325
spec 8316 5 8326
subst 8270 8272 8223 8313 8327
refl 8265
law 8329
subst 8269 8264 8223 8328 8330
+ 8245 1
+ 8239 8314
= 8332 8333
+ 2409 5
+ 8335 1
+ 2409 8
= 8336 8337
all 8338
spec 23 2564 1795
spec 8339 8233 8340
spec 8334 5 8341
subst 8263 8265 8224 8331 8342
refl 8258
law 8344
subst 8262 8257 8224 8343 8345
+ 8246 1
+ 8238 8332
= 8347 8348
* 17 1548
+ 8350 5
+ 8351 1
+ 8350 8
= 8352 8353
all 8354
spec 23 8217 1795
spec 8355 8234 8356
spec 8349 5 8357
subst 8256 8258 8225 8346 8358
refl 8251
law 8360
subst 8255 8250 8225 8359 8361
+ 8247 1
+ 1704 8347
= 8363 8364
+ 8287 1
+ 754 8
= 8366 8367
all 8368
spec 23 64 1795
spec 8369 8235 8370
spec 8365 5 8371
subst 8249 8251 8226 8362 8372
= 8230 42
= 8229 1
+ 2564 17
+ 64 8376
+ 51 127
* 8377 8378
+ 8239 127
+ 1704 8380
* 8381 7759
= 8382 1
+ 64 8217
+ 8384 8234
+ 1704 8238
+ 8386 1
+ 1704 8261
= 8387 8388
spec 8369 8217 8370
spec 8389 8234 8390
* 64 8378
* 8376 8378
+ 8392 8393
* 1704 7759
* 8380 7759
+ 8395 8396
= 8397 1
+ 8384 8393
+ 8386 8396
= 8400 8387
= 8396 1
+ 2564 8220
+ 8403 8221
+ 8239 8242
+ 8405 1
+ 8239 8275
= 8406 8407
spec 8339 8220 8340
spec 8408 8221 8409
* 2564 8378
* 17 8378
+ 8411 8412
* 8239 7759
* 127 7759
+ 8414 8415
= 8416 1
+ 8403 8412
+ 8405 8415
= 8419 8406
= 8415 1
+ 7613 754
* 127 51
+ 8423 2700
= 8424 8293
spec 53 17 1795
refl 8422
law 8427
subst 8425 7613 17 8426 8428
* 127 265
+ 8423 321
= 8430 8431
* 142 8
+ 472 474
= 8433 8434
all 8435
spec 74 17 1795
spec 8436 51 8437
spec 8432 127 8438
subst 8421 8422 8221 8429 8439
refl 8418
law 8441
subst 8420 8412 8221 8440 8442
+ 1 8415
= 8416 8444
= 8414 1
* 2564 51
* 2564 127
+ 8447 8448
* 8239 51
* 8239 142
+ 8450 8451
= 8452 1
+ 2564 8448
+ 8239 8451
= 8455 8268
= 8451 1
* 754 127
* 1 8458
* 2700 142
* 5 8460
= 8461 59
* 2700 1
* 127 474
= 8463 8464
spec 2429 127 2430
spec 8465 127 8466
refl 8459
law 8468
subst 8462 8458 8219 8467 8469
* 8239 1
* 5 8463
= 8471 8472
spec 85 754 2608
spec 8473 127 8474
subst 8457 8459 8220 8470 8475
refl 8454
law 8477
subst 8456 8448 8220 8476 8478
+ 1 8451
= 8452 8480
spec 53 2564 1795
refl 8449
law 8483
subst 8481 8447 2564 8482 8484
subst 8453 8454 8403 8479 8485
* 8239 265
+ 8450 8471
= 8487 8488
* 2409 8
* 2409 5
* 2409 1
+ 8491 8492
= 8490 8493
all 8494
spec 74 2564 1795
spec 8495 51 8496
spec 8489 127 8497
subst 8446 8449 8403 8486 8498
refl 8413
law 8500
subst 8445 8411 8403 8499 8501
subst 8417 8418 8404 8443 8502
* 8380 1
+ 8471 321
= 8504 8505
* 8335 1
+ 8492 59
= 8507 8508
all 8509
spec 80 2564 1795
spec 8510 17 8511
spec 8506 8378 8512
subst 8402 8413 8404 8503 8513
subst 8402 8404 8234 8410 8514
refl 8399
law 8516
subst 8401 8393 8234 8515 8517
+ 1 8396
= 8397 8519
= 8395 1
* 64 51
* 64 127
+ 8522 8523
* 1704 51
* 1704 142
+ 8525 8526
= 8527 1
+ 64 8523
+ 1704 8526
= 8530 8254
spec 3950 127 3951
refl 8529
law 8533
subst 8531 8523 8217 8532 8534
+ 1 8526
= 8527 8536
spec 53 64 1795
refl 8524
law 8539
subst 8537 8522 64 8538 8540
subst 8528 8529 8384 8535 8541
* 1704 265
+ 8525 3948
= 8543 8544
* 754 8
* 754 5
* 754 1
+ 8547 8548
= 8546 8549
all 8550
spec 74 64 1795
spec 8551 51 8552
spec 8545 127 8553
subst 8521 8524 8384 8542 8554
refl 8394
law 8556
subst 8520 8392 8384 8555 8557
subst 8398 8399 8385 8518 8558
* 8381 1
+ 3948 8504
= 8560 8561
* 8287 1
+ 8548 59
= 8563 8564
all 8565
spec 80 64 1795
spec 8566 8376 8567
spec 8562 8378 8568
subst 8383 8394 8385 8559 8569
subst 8383 8385 8236 8391 8570
* 8377 277
* 8381 572
= 8573 8560
= 572 1
+ 127 51
spec 8014 51 8015
= 1 7789
= 7789 1
+ 127 0
s 8580
= 7797 208
add0 127
law 8583
refl 8581
law 8585
subst 8582 8580 127 8584 8586
addS 127 0
law 8588
subst 8579 8581 277 8587 8589
refl 8576
law 8591
subst 8578 8576 277 8590 8592
subst 8575 8576 8378 8577 8593
refl 8572
law 8595
subst 8574 277 8378 8594 8596
* 1 572
= 8229 8598
= 8228 1
+ 64 2564
+ 8601 17
+ 1704 8239
+ 8603 1
+ 1704 8268
= 8604 8605
spec 8369 2564 8370
spec 8606 17 8607
= 8228 6033
= 8227 1
* 1 8278
* 5 25
+ 1704 59
= 8612 8613
spec 73 5 7664
spec 8614 754 8615
= 8227 59
= 600 1
= 600 42
refl 1319
law 8620
subst 8619 541 754 2918 8621
subst 8618 8287 8278 8296 8622
refl 1322
law 8624
subst 8617 1319 8278 8623 8625
subst 8610 8611 8601 8616 8626
refl 1323
law 8628
subst 8609 1322 8601 8627 8629
subst 8600 8602 8377 8608 8630
refl 1324
law 8632
subst 8599 1323 8377 8631 8633
subst 8375 8572 8379 8597 8634
subst 8375 8379 8236 8571 8635
refl 1325
law 8637
subst 8374 1324 8236 8636 8638
subst 8232 8237 8226 8373 8639
subst 8231 1325 8226 8640 8638
+ 8220 8278
+ 2564 8642
+ 8217 8643
+ 64 8644
+ 17 8645
+ 17 2700
+ 8242 8647
+ 8239 8648
+ 8238 8649
+ 1704 8650
+ 127 8651
= 8652 1
+ 17 8644
+ 64 8654
+ 127 8650
+ 1704 8656
= 8657 8254
= 8656 1
+ 17 8643
+ 8217 8660
+ 127 8649
+ 8238 8662
= 8663 8261
= 8662 1
+ 17 8642
+ 2564 8666
+ 127 8648
+ 8239 8668
= 8669 8268
= 8668 1
+ 8220 8279
+ 127 8647
+ 8242 8673
= 8674 8275
refl 8672
law 8676
subst 8675 8279 8222 8286 8677
+ 127 8275
+ 8242 128
= 8679 8680
spec 8283 8220 8284
spec 8681 8278 8682
subst 8671 8672 8223 8678 8683
refl 8667
law 8685
subst 8670 8666 8223 8684 8686
+ 127 8268
+ 8239 128
= 8688 8689
spec 8283 2564 8284
spec 8690 8642 8691
subst 8665 8667 8224 8687 8692
refl 8661
law 8694
subst 8664 8660 8224 8693 8695
+ 127 8261
+ 8238 128
= 8697 8698
spec 8283 8217 8284
spec 8699 8643 8700
subst 8659 8661 8225 8696 8701
refl 8655
law 8703
subst 8658 8654 8225 8702 8704
+ 127 8254
+ 1704 128
= 8706 8707
spec 8283 64 8284
spec 8708 8644 8709
subst 8653 8655 8226 8705 8710
= 8215 128
= 8214 1
+ 1 1134
+ 51 8714
* 8715 8278
+ 5 1992
+ 51 8717
* 8718 8647
= 8719 1
+ 8217 8403
+ 64 8721
+ 8278 8722
+ 8238 8405
+ 1704 8724
+ 8647 8725
= 8726 1
+ 8220 754
+ 2564 8728
+ 8217 8729
+ 64 8730
+ 5 8731
+ 8242 2700
+ 8239 8733
+ 8238 8734
+ 1704 8735
+ 17 8736
= 8737 1
+ 5 8730
+ 64 8739
+ 17 8735
+ 1704 8741
= 8742 8254
= 8741 1
+ 5 8729
+ 8217 8745
+ 17 8734
+ 8238 8747
= 8748 8261
= 8747 1
+ 5 8728
+ 2564 8751
+ 17 8733
+ 8239 8753
= 8754 8268
+ 17 8275
+ 8242 25
= 8756 8757
spec 7868 8220 7869
spec 8758 754 8759
refl 8752
law 8761
subst 8755 8751 8642 8760 8762
+ 17 8268
+ 8239 25
= 8764 8765
spec 7868 2564 7869
spec 8766 8728 8767
subst 8750 8752 8643 8763 8768
refl 8746
law 8770
subst 8749 8745 8643 8769 8771
+ 17 8261
+ 8238 25
= 8773 8774
spec 7868 8217 7869
spec 8775 8729 8776
subst 8744 8746 8644 8772 8777
refl 8740
law 8779
subst 8743 8739 8644 8778 8780
+ 17 8254
+ 1704 25
= 8782 8783
spec 7868 64 7869
spec 8784 8730 8785
subst 8738 8740 8645 8781 8786
+ 754 8722
+ 5 8788
+ 2700 8725
+ 17 8790
= 8791 25
= 8790 1
+ 754 8721
+ 64 8794
+ 2700 8724
+ 1704 8796
= 8797 8254
= 8796 1
+ 754 8403
+ 8217 8800
+ 2700 8405
+ 8238 8802
= 8803 8261
= 8802 1
+ 754 8220
+ 2564 8806
+ 2700 8242
+ 8239 8808
= 8809 8268
spec 8294 8220 8295
refl 8807
law 8812
subst 8810 8806 8728 8811 8813
+ 2700 8268
+ 8239 8292
= 8815 8816
+ 2408 8
+ 2408 1
+ 5 8819
= 8818 8820
all 8821
spec 34 754 1795
spec 8822 2564 8823
spec 8817 8220 8824
subst 8805 8807 8729 8814 8825
refl 8801
law 8827
subst 8804 8800 8729 8826 8828
+ 2700 8261
+ 8238 8292
= 8830 8831
spec 8822 8217 8823
spec 8832 8403 8833
subst 8799 8801 8730 8829 8834
refl 8795
law 8836
subst 8798 8794 8730 8835 8837
+ 2700 8254
+ 1704 8292
= 8839 8840
spec 8822 64 8823
spec 8841 8721 8842
subst 8793 8795 8731 8838 8843
refl 8789
law 8845
subst 8792 8788 8731 8844 8846
+ 8647 1
+ 17 8292
= 8848 8849
spec 7516 754 7517
spec 8850 8722 8851
subst 8727 8789 8732 8847 8852
subst 8727 8732 8645 8787 8853
* 51 8278
* 8714 8278
+ 8855 8856
* 51 8647
* 8717 8647
+ 8858 8859
= 8860 1
+ 8278 8856
+ 8647 8859
= 8863 8848
= 8859 1
+ 8217 8220
+ 8601 8866
+ 8238 8242
+ 8603 8868
= 8869 1
+ 2564 8866
+ 64 8871
+ 8239 8868
+ 1704 8873
= 8874 8254
+ 8239 8261
+ 8238 8268
= 8876 8877
+ 2409 1
+ 5 8879
= 8337 8880
all 8881
spec 34 2564 1795
spec 8882 8217 8883
spec 8878 8220 8884
refl 8872
law 8886
subst 8875 8871 8721 8885 8887
spec 8606 8866 8607
subst 8870 8872 8722 8888 8889
* 1134 8278
+ 8611 8891
* 5 8647
* 1992 8647
+ 8893 8894
= 8895 1
+ 8601 8891
+ 8603 8894
= 8898 8604
= 8894 1
* 1134 5
* 1134 754
+ 8901 8902
* 1992 17
* 1992 2700
+ 8904 8905
= 8906 1
+ 8217 8902
+ 8238 8905
= 8909 8261
= 8905 1
* 127 754
* 1 8912
* 142 2700
* 5 8914
= 8915 59
= 8914 1
* 541 127
* 599 142
= 8919 2594
refl 8918
law 8921
subst 8920 541 754 2918 8922
= 1 8919
* 599 1
* 142 321
= 8925 8926
spec 2625 17 2626
spec 8927 127 8928
subst 8924 8918 8912 8929 8922
subst 8917 8918 8458 8923 8930
subst 8917 8458 8219 8467 8931
refl 8913
law 8933
subst 8916 8912 8219 8932 8934
spec 2607 754 2609
subst 8911 8913 8220 8935 8936
refl 8908
law 8938
subst 8910 8902 8220 8937 8939
+ 1 8905
= 8906 8941
= 8904 1
* 1 163
* 5 161
= 8945 59
spec 2615 5 2616
refl 8944
law 8948
subst 8946 163 2945 8947 8949
spec 2607 5 2609
subst 8943 8944 8217 8950 8951
refl 8903
law 8953
subst 8942 8901 8217 8952 8954
subst 8907 8908 8866 8940 8955
* 1992 25
+ 8904 2605
= 8957 8958
* 744 8
* 744 5
+ 8961 2461
= 8960 8962
all 8963
spec 74 1134 1795
spec 8964 5 8965
spec 8959 754 8966
subst 8900 8903 8866 8956 8967
refl 8897
law 8969
subst 8899 8891 8866 8968 8970
+ 1 8894
= 8895 8972
refl 8892
law 8974
subst 8973 8611 8601 8616 8975
subst 8896 8897 8867 8971 8976
* 8717 1
+ 59 2605
= 8978 8979
spec 79 1134 7690
spec 8980 8278 8981
subst 8865 8892 8867 8977 8982
subst 8865 8867 8722 8890 8983
refl 8862
law 8985
subst 8864 8856 8722 8984 8986
+ 1 8859
= 8860 8988
= 8858 1
* 51 754
+ 927 8991
* 51 2700
+ 4785 8993
= 8994 1
+ 5 8991
+ 17 8993
= 8997 25
spec 56 754 1795
refl 8996
law 9000
subst 8998 8991 754 8999 9001
+ 1 8993
= 8994 9003
spec 56 5 1795
refl 8992
law 9006
subst 9004 927 5 9005 9007
subst 8995 8996 8278 9002 9008
* 51 25
+ 4785 55
= 9010 9011
* 51 8
+ 927 55
= 9013 9014
all 9015
spec 74 51 1795
spec 9016 5 9017
spec 9012 754 9018
subst 8990 8992 8278 9009 9019
refl 8857
law 9021
subst 8989 8855 8278 9020 9022
subst 8861 8862 8723 8987 9023
* 8718 1
+ 55 8978
= 9025 9026
spec 7781 8714 7782
spec 9027 8278 9028
subst 8720 8857 8723 9024 9029
subst 8720 8723 8645 8854 9030
* 8715 1319
* 8718 600
= 9033 9025
refl 9032
law 9035
subst 9034 1319 8278 8623 9036
* 1 600
= 8214 9038
= 1442 1
+ 8714 51
+ 8717 51
= 9042 1
+ 51 1134
+ 1 9044
+ 5 265
+ 51 8
= 9046 9047
spec 34 1 1795
spec 33 51 9049
spec 9048 1134 9050
+ 1134 51
+ 1 9052
+ 1992 51
+ 5 9054
= 9055 8
+ 1992 1
+ 1 1992
= 9057 9058
spec 15 1134 1795
spec 9059 51 9060
refl 9053
law 9062
subst 9056 9052 9044 9061 9063
+ 8717 1
+ 5 9057
= 9065 9066
spec 22 1134 7558
spec 9067 51 9068
subst 9043 9053 9045 9064 9069
subst 9043 9045 8715 9051 9070
s 8714
= 1 9042
+ 8714 0
s 9074
+ 8717 0
s 9076
= 9077 208
add0 8714
law 9079
refl 9075
law 9081
subst 9078 9074 8714 9080 9082
addS 8714 0
law 9084
subst 9043 9075 9072 9083 9085
refl 9041
law 9087
subst 9073 9041 9072 9086 9088
= 1442 208
= 579 1
* 8378 1
* 7759 5
= 9093 1
+ 55 321
+ 927 472
= 9096 1
+ 1 321
+ 5 472
= 9099 8
refl 9098
law 9101
subst 9100 321 1134 2617 9102
+ 1 472
= 9096 9104
refl 9095
law 9106
subst 9105 55 1 8149 9107
subst 9097 9098 8714 9103 9108
* 7759 1
+ 55 474
= 9110 9111
spec 7781 127 7782
spec 9112 1 9113
subst 9094 9095 8714 9109 9114
= 579 64
refl 282
law 9117
subst 9116 277 8378 8594 9118
subst 9091 9092 8714 9115 9119
refl 1318
law 9121
subst 9090 282 8714 9120 9122
subst 9040 9072 9041 9089 9123
subst 9040 9041 8715 9071 9124
refl 1320
law 9126
subst 9039 1318 8715 9125 9127
subst 8713 9032 8716 9037 9128
subst 8713 8716 8645 9031 9129
refl 1321
law 9131
subst 8712 1320 8645 9130 9132
subst 8216 8646 8226 8711 9133
subst 8216 8226 1325 8641 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 1330 8213 9139
intro 9140
imp 299 6959
all 9142
imp 9143 89
all 9144
imp 9145 89
imp 219 9146
all 9147
spec 9147 1 1795
spec 107 1 1795
mp 107 9149 9150
intro 9151
imp 281 6959
all 9153
imp 9154 89
all 9155
imp 9156 89
imp 349 9157
imp 9147 9158
all 9159
= 7 0
imp 9161 89
all 9162
imp 9163 89
imp 9164 1308
all 9165
imp 9166 89
all 9167
imp 9168 89
imp 112 9169
ind 9147
* 6 127
s 9172
* 9173 1
* 863 0
s 9175
= 9174 9176
imp 9177 89
all 9178
imp 9179 89
imp 9164 9180
all 9181
spec 9167 0 1795
spec 196 1 1795
imp 112 201
imp 945 9185
imp 123 3012
imp 3037 9187
all 9188
spec 140 208 1795
spec 9189 0 9190
spec 9186 1 9191
mp 9164 9192 1795
spec 112 1 1795
mp 112 9193 9194
mp 195 9184 9195
intro 9196
dne 9197
intro 9198
gen 9199
mp 9182 9183 9200
intro 9201
intro 9202
mp 9170 9171 9203
spec 6895 5 6896
mp 117 9205 6898
mp 349 9206 1795
mp 219 1795 9207
= 7 572
imp 9209 89
all 9210
imp 9211 89
* 6380 17
s 9213
= 6969 9214
imp 9215 89
all 9216
imp 9217 89
imp 9212 9218
all 9219
imp 9220 89
all 9221
imp 9222 89
* 1268 5
= 9224 7187
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
* 1366 5
= 9231 7199
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 540 9238
imp 7125 9239
imp 6378 9240
imp 1722 9241
imp 5917 1932
imp 269 9243
all 9244
* 1461 5
s 7225
= 9246 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 349 9254
imp 6501 9255
imp 9245 9256
imp 1718 9257
all 9258
imp 1260 1942
imp 269 9260
all 9261
* 1493 5
* 5605 1
s 9264
= 9263 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 349 9272
imp 692 9273
imp 9262 9274
imp 2030 9275
all 9276
all 9277
spec 1284 127 1795
spec 9278 17 9279
spec 9259 17 9280
spec 9242 5 9281
mp 658 9282 1795
mp 1263 9283 1795
mp 2966 9284 2994
mp 1515 9285 1795
= 7 574
imp 9287 89
all 9288
imp 9289 89
* 7330 17
s 9291
= 7362 9292
imp 9293 89
all 9294
imp 9295 89
imp 9290 9296
all 9297
imp 9298 89
all 9299
imp 9300 89
= 7 1030
imp 9302 89
all 9303
imp 9304 89
* 6645 1
* 6676 17
s 9307
= 9306 9308
imp 9309 89
all 9310
imp 9311 89
imp 9305 9312
all 9313
imp 9314 89
all 9315
imp 9316 89
* 142 9292
+ 9318 17
* 7330 9319
s 9320
= 7362 9321
imp 9322 89
all 9323
imp 9324 89
imp 9290 9325
all 9326
* 17 7187
+ 9328 1
spec 9315 9329 1795
* 1493 1
= 9331 5
imp 9332 89
all 9333
imp 9334 89
s 7439
* 7023 9336
* 127 9336
+ 9338 5
* 6380 9339
s 9340
= 1 9321
* 7330 1
s 9343
* 142 9344
+ 9345 1
* 7330 9346
s 9347
* 7332 9344
= 9348 9349
* 6676 1
s 9351
* 5 9352
+ 9353 1
* 6676 9354
s 9355
* 6676 5
s 9357
* 9358 9352
= 9356 9359
all 9360
spec 1295 6380 1795
spec 9361 127 9362
spec 9350 5 9363
refl 9341
law 9365
subst 9342 9341 9337 9364 9366
imp 3934 89
* 7332 9292
= 7362 9369
imp 9370 89
all 9371
imp 9372 89
* 6676 438
s 9374
= 9331 9375
imp 9376 89
all 9377
imp 9378 89
* 9375 5
= 9331 9380
imp 9381 89
all 9382
imp 9383 89
imp 9379 9384
= 7282 17
imp 9386 89
all 9387
imp 9388 89
= 7282 69
imp 9390 89
all 9391
imp 9392 89
imp 9389 9393
all 9394
* 208 730
s 9396
spec 800 9397 1795
spec 9395 7023 9398
spec 9385 9336 9399
= 9306 9375
imp 9401 89
all 9402
imp 9403 89
imp 7359 9404
spec 9405 1 1795
spec 225 1 1795
spec 224 142 9407
spec 368 1 1795
spec 367 142 9409
mp 9290 9410 1795
mp 5753 9408 9411
mp 9368 9412 1795
mp 608 9406 9413
mp 7366 9400 9414
mp 9373 1795 9415
intro 9416
* 6676 127
s 9418
* 9375 9419
= 9306 9420
imp 9421 89
all 9422
imp 9423 89
subst 3087 1 142 1795 3107
* 1030 1087
s 9426
* 9427 1
= 9428 5
imp 9429 89
all 9430
imp 9431 89
* 9336 7023
= 1 9369
* 7332 1
* 1 7332
= 9435 9436
spec 66 7023 1795
spec 9437 9336 9438
refl 9337
law 9440
subst 9434 9337 9433 9439 9441
* 5575 1
= 9443 9292
imp 9444 89
all 9445
imp 9446 89
= 9428 9419
imp 9448 89
all 9449
imp 9450 89
* 9419 5
= 9428 9452
imp 9453 89
all 9454
imp 9455 89
imp 9451 9456
* 3118 1498
s 9458
* 9459 1
= 9460 17
imp 9461 89
all 9462
imp 9463 89
= 9460 69
imp 9465 89
all 9466
imp 9467 89
imp 9464 9468
all 9469
spec 800 5546 1795
spec 9470 9336 9471
spec 9457 7023 9472
* 5546 17
= 9474 9336
spec 9445 17 1795
mp 9475 9476 1795
intro 9477
mp 9447 9473 9478
subst 9432 9433 9337 9442 9479
subst 9424 142 1 9425 9480
mp 9373 1795 9481
intro 9482
mp 9368 9417 9483
intro 9484
dne 9485
subst 9335 9337 9341 9367 9486
intro 9487
gen 9488
mp 9327 9330 9489
intro 9490
mp 9317 1795 9491
intro 9492
gen 9493
mp 9227 1795 9494
intro 9495
dne 9496
mp 9301 1795 9497
intro 9498
gen 9499
mp 9230 9286 9500
intro 9501
dne 9502
mp 9223 1795 9503
intro 9504
gen 9505
mp 9145 9208 9506
intro 9507
dne 9508
intro 9509
intro 9510
gen 9511
mp 9160 9204 9512
mp 9148 9152 9513
intro 9514
intro 9515
gen 9516
gen 9517
mp 1317 9141 9518
intro 9519
s 163
* 17 9521
+ 9522 5
* 127 9523
s 9524
= 9525 1
* 17 17
* 5 9527
* 1 9528
+ 2943 1704
+ 9529 9530
+ 51 9531
* 2978 9521
= 1 9533
= 9533 1
+ 51 1704
+ 51 2943
* 9536 9537
+ 51 754
+ 51 2945
* 9539 9540
= 9541 1
+ 9529 1704
+ 9537 9543
* 5 8219
+ 9545 754
+ 9540 9546
= 9547 1
+ 2943 9543
+ 51 9549
+ 2945 9546
+ 51 9551
= 9552 265
+ 9545 1
+ 2945 9554
+ 2945 1
+ 9545 9556
= 9555 9557
+ 749 8
+ 749 1
+ 5 9560
= 9559 9561
all 9562
spec 34 2943 1795
spec 9563 9529 9564
spec 9558 1704 9565
refl 9550
law 9567
subst 9553 9549 9531 9566 9568
+ 9540 1
+ 51 9556
= 9570 9571
+ 7777 1
= 9573 9047
all 9574
spec 23 51 1795
spec 9575 2943 9576
spec 9572 9543 9577
subst 9548 9550 9532 9569 9578
* 51 9537
* 1704 9537
+ 9580 9581
* 51 9540
* 754 9540
+ 9583 9584
= 9585 1
+ 9537 9581
+ 9540 9584
= 9588 9570
= 9584 1
+ 1704 9529
+ 754 1
+ 1 754
= 9592 9593
spec 15 1704 1795
spec 9594 9529 9595
* 1704 2943
+ 8525 9597
* 754 51
* 754 2945
+ 9599 9600
= 9601 1
+ 1704 9597
+ 754 9600
= 9604 9592
= 9600 1
* 1 9527
* 5 9607
* 5 8218
* 17 9609
= 9610 1
* 64 9527
spec 3950 9527 3951
* 59 9527
* 69 8218
* 1 8218
= 9615 9616
refl 9614
law 9618
subst 9617 59 64 3966 9619
= 1 9615
spec 84 9527 3986
subst 9621 9614 9608 9622 9619
subst 9611 9614 9612 9620 9623
subst 9611 9612 9529 9613 9624
* 17 2943
* 5 9626
* 127 2945
* 17 9628
= 9629 70
= 9628 1
* 2943 17
* 2945 1
* 5 321
= 9633 9634
spec 85 17 2608
spec 9635 17 9636
* 70 17
* 163 127
= 9639 1134
refl 9638
law 9641
subst 9640 70 2943 2999 9642
= 1 9639
spec 2429 1 2430
spec 2466 17 9645
subst 9644 9638 9626 9646 9642
subst 9631 9638 9632 9643 9647
subst 9631 9632 9607 9637 9648
refl 9627
law 9650
subst 9630 9626 9607 9649 9651
* 17 321
= 8548 9653
spec 2467 17 2468
spec 9654 2943 9655
subst 9606 9627 9608 9652 9656
subst 9606 9608 9529 9625 9657
refl 9603
law 9659
subst 9605 9597 9529 9658 9660
+ 1 9600
= 9601 9662
spec 53 1704 1795
refl 9598
law 9665
subst 9663 8525 1704 9664 9666
subst 9602 9603 9591 9661 9667
* 754 265
+ 9599 8548
= 9669 9670
* 2700 8
* 2700 5
+ 9673 8463
= 9672 9674
all 9675
spec 74 1704 1795
spec 9676 51 9677
spec 9671 2943 9678
subst 9590 9598 9591 9668 9679
subst 9590 9591 9543 9596 9680
refl 9587
law 9682
subst 9589 9581 9543 9681 9683
+ 1 9584
= 9585 9685
= 9583 1
* 51 51
* 51 2943
+ 9688 9689
* 51 2945
+ 9688 9691
= 9692 1
+ 51 9689
+ 51 9691
= 9695 265
spec 56 2943 1795
refl 9694
law 9698
subst 9696 9689 2943 9697 9699
+ 1 9691
= 9692 9701
refl 9690
law 9703
subst 9702 9688 51 3509 9704
subst 9693 9694 9537 9700 9705
* 51 265
+ 9688 55
= 9707 9708
spec 9016 51 9017
spec 9709 2943 9710
subst 9687 9690 9537 9706 9711
refl 9582
law 9713
subst 9686 9580 9537 9712 9714
subst 9586 9587 9544 9684 9715
* 9539 1
+ 55 8548
= 9717 9718
spec 7781 1704 7782
spec 9719 9537 9720
subst 9542 9582 9544 9716 9721
subst 9542 9544 9532 9579 9722
* 9536 1286
* 9539 9521
= 9725 9717
= 9521 1
+ 2943 51
+ 1 2945
= 9556 9729
spec 15 2943 1795
spec 9730 51 9731
s 2943
+ 2945 51
= 1 9734
= 9734 1
+ 2943 0
s 9737
+ 2945 0
s 9739
= 9740 208
add0 2943
law 9742
refl 9738
law 9744
subst 9741 9737 2943 9743 9745
addS 2943 0
law 9747
subst 9736 9738 9733 9746 9748
refl 9728
law 9750
subst 9735 9728 9733 9749 9751
= 9521 208
refl 1286
law 9754
subst 9753 70 2943 2999 9755
subst 9727 9733 9728 9752 9756
subst 9727 9728 9537 9732 9757
refl 9724
law 9759
subst 9726 1286 9537 9758 9760
* 1 9521
= 9533 9762
= 2978 1
+ 1704 51
spec 9594 51 9595
s 1704
+ 754 51
= 1 9768
= 9768 1
+ 1704 0
s 9771
+ 754 0
s 9773
= 9774 208
add0 1704
law 9776
refl 9772
law 9778
subst 9775 9771 1704 9777 9779
addS 1704 0
law 9781
subst 9770 9772 9767 9780 9782
refl 9765
law 9784
subst 9769 9765 9767 9783 9785
= 2978 208
refl 1291
law 9788
subst 9787 69 1704 2840 9789
subst 9764 9767 9765 9786 9790
subst 9764 9765 9536 9766 9791
refl 1292
law 9793
subst 9763 1291 9536 9792 9794
subst 9535 9724 9538 9761 9795
subst 9535 9538 9532 9723 9796
subst 9534 1292 9532 9797 9794
+ 9531 51
+ 2945 754
+ 9545 9800
+ 9801 51
= 9802 1
+ 51 9530
+ 9529 9804
+ 9545 265
+ 51 9554
= 9806 9807
* 17 8241
+ 9809 8
+ 9809 1
+ 5 9811
= 9810 9812
all 9813
spec 34 9529 1795
spec 9814 51 9815
spec 9808 9530 9816
+ 9530 51
+ 9529 9818
+ 9800 51
+ 9545 9820
= 9821 9554
= 9820 1
+ 2943 9536
+ 2945 265
= 9825 9571
spec 9563 51 9564
spec 9826 1704 9827
+ 2943 9765
+ 2945 9768
= 9830 9556
refl 9829
law 9832
subst 9831 9765 9536 9766 9833
+ 9800 1
+ 2945 9592
= 9835 9836
+ 749 5
+ 9838 1
= 9839 9559
all 9840
spec 23 2943 1795
spec 9841 1704 9842
spec 9837 51 9843
subst 9823 9829 9824 9834 9844
subst 9823 9824 9804 9828 9845
refl 9819
law 9847
subst 9822 9818 9804 9846 9848
+ 9801 1
+ 9545 9835
= 9850 9851
+ 9809 5
+ 9853 1
= 9854 9810
all 9855
spec 23 9529 1795
spec 9856 9530 9857
spec 9852 51 9858
subst 9803 9819 9805 9849 9859
subst 9803 9805 9532 9817 9860
s 9531
= 1 9802
+ 9531 0
s 9864
+ 9801 0
s 9866
= 9867 208
add0 9531
law 9869
refl 9865
law 9871
subst 9868 9864 9531 9870 9872
addS 9531 0
law 9874
subst 9803 9865 9862 9873 9875
refl 9799
law 9877
subst 9863 9799 9862 9876 9878
= 9525 208
= 9524 1
* 1 1704
+ 9882 5
+ 1 9883
* 17 9884
* 5 754
+ 9886 17
+ 5 9887
* 127 9888
= 9889 1
* 17 9883
+ 70 9891
* 127 9887
+ 163 9893
= 9894 1
+ 2943 9891
+ 2945 9893
= 9897 9556
= 9893 1
* 17 9882
+ 9900 69
* 127 9886
+ 9902 541
= 9903 1
+ 9529 69
+ 9545 541
= 9906 9554
refl 9905
law 9908
subst 9907 69 1704 2840 9909
+ 1 541
= 9903 9911
= 9902 1
* 17 1704
* 1 9914
* 5 8912
= 9916 59
= 8912 1
* 1704 17
spec 9654 17 9655
* 69 17
= 8918 1134
refl 9921
law 9923
subst 9922 69 1704 2840 9924
= 1 8918
* 127 70
= 707 9927
spec 2429 5 2430
spec 9928 17 9929
subst 9926 9921 9914 9930 9924
subst 9918 9921 9919 9925 9931
subst 9918 9919 9528 9920 9932
refl 9915
law 9934
subst 9917 9914 9528 9933 9935
* 2943 1704
spec 9635 1704 9636
* 70 1704
* 163 754
= 9940 2564
refl 9939
law 9942
subst 9941 70 2943 2999 9943
= 1 9940
spec 2466 1704 9645
subst 9945 9939 9900 9946 9943
subst 9913 9939 9937 9944 9947
subst 9913 9937 9915 9938 9948
subst 9913 9915 9529 9936 9949
refl 9901
law 9951
subst 9912 9900 9529 9950 9952
subst 9904 9905 9543 9910 9953
+ 9886 1
* 127 9955
+ 9902 321
= 9956 9957
spec 8436 9882 8437
spec 9958 5 9959
subst 9899 9901 9543 9954 9960
refl 9896
law 9962
subst 9898 9891 9543 9961 9963
+ 1 9893
= 9894 9965
refl 9892
law 9967
subst 9966 70 2943 2999 9968
subst 9895 9896 9549 9964 9969
spec 8436 1 8437
spec 7626 9883 9971
subst 9890 9892 9549 9970 9972
subst 9890 9549 9531 9566 9973
= 9524 321
= 9523 1
+ 9883 1
+ 9887 5
= 9978 1
+ 9882 13
+ 9886 8
+ 5 9955
= 9981 9982
* 17 2700
+ 9984 8
+ 9984 1
+ 5 9986
= 9985 9987
all 9988
spec 34 9882 1795
spec 9989 1 9990
spec 9983 5 9991
+ 9882 8
+ 9886 18
= 9994 9955
refl 9993
law 9996
subst 9995 8 13 7826 9997
+ 9887 1
+ 9886 25
= 9999 10000
+ 9984 5
+ 10002 1
= 10003 9985
all 10004
spec 23 9882 1795
spec 10005 5 10006
spec 10001 1 10007
subst 9979 9993 9980 9998 10008
subst 9979 9980 9884 9992 10009
= 9523 13
= 9522 1
* 5 9537
* 17 9540
= 10014 1
+ 5 9882
spec 6932 9882 6933
* 5 2943
+ 7610 10018
* 17 2945
+ 7613 10020
= 10021 1
+ 5 10018
+ 17 10020
= 10024 25
= 10020 1
* 64 17
spec 3950 17 3951
* 59 17
* 69 127
= 10030 1134
refl 10029
law 10032
subst 10031 59 64 3966 10033
= 1 10030
spec 84 17 3986
subst 10035 10029 10018 10036 10033
subst 10026 10029 10027 10034 10037
subst 10026 10027 9882 10028 10038
refl 10023
law 10040
subst 10025 10018 9882 10039 10041
+ 1 10020
= 10021 10043
refl 10019
law 10045
subst 10044 7610 5 7636 10046
subst 10022 10023 10016 10042 10047
spec 7643 2943 7644
subst 10015 10019 10016 10048 10049
subst 10015 10016 9883 10017 10050
= 9522 70
refl 1287
law 10053
subst 10052 1286 9537 9758 10054
subst 10012 10013 9883 10051 10055
refl 1288
law 10057
subst 10011 1287 9883 10056 10058
subst 9976 9977 9884 10010 10059
refl 1289
law 10061
subst 9975 1288 9884 10060 10062
subst 9881 9885 9531 9974 10063
refl 1290
law 10065
subst 9880 1289 9531 10064 10066
subst 9526 9862 9799 9879 10067
subst 9526 9799 9532 9861 10068
subst 9526 9532 1292 9798 10069
gen 10070
gen 10071
gen 10072
mp 1296 9520 10073
intro 10074
* 4888 5
* 5546 1
s 10077
= 10076 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
= 58 438
imp 10086 89
all 10087
spec 6377 208 1795
spec 275 1 1795
mp 275 10089 10090
= 128 142
imp 10092 89
all 10093
imp 10094 89
imp 1412 201
imp 662 10096
spec 9189 17 9190
spec 10097 127 10098
+ 208 5
= 10100 17
spec 297 5 1795
+ 6 17
= 10103 1
+ 51 13
+ 183 5
= 1 10106
= 10106 1
+ 51 17
+ 10109 5
= 10110 1
+ 51 18
= 10112 265
refl 9047
law 10114
subst 10113 8 13 7826 10115
+ 10109 1
+ 51 25
= 10117 10118
spec 9575 5 9576
spec 10119 1 10120
subst 10111 9047 10105 10116 10121
= 10106 13
= 183 1
+ 5 51
spec 6932 51 6933
+ 17 51
= 1 10127
= 10127 1
+ 5 0
s 10130
+ 17 0
s 10132
= 10133 208
add0 5
law 10135
refl 10131
law 10137
subst 10134 10130 5 10136 10138
addS 5 0
law 10140
subst 10129 10131 6 10139 10141
refl 10125
law 10143
subst 10128 10125 6 10142 10144
subst 10124 10125 7777 10126 10145
refl 7
law 10147
subst 10123 6 7777 10146 10148
subst 10108 9573 10105 10122 10149
subst 10107 7 10105 10150 10148
+ 265 5
spec 9575 1 9576
spec 9574 5 10153
= 10103 42
= 6 1
+ 1 51
spec 15 1 1795
spec 14 51 10158
= 1 10125
= 10125 1
+ 1 0
s 10162
= 10131 208
add0 1
law 10165
refl 10163
law 10167
subst 10164 10162 1 10166 10168
addS 1 0
law 10170
subst 10161 10163 208 10169 10171
refl 10157
law 10173
subst 10160 10157 208 10172 10174
subst 10156 10157 265 10159 10175
refl 10100
law 10177
subst 10155 208 265 10176 10178
subst 10104 10152 10105 10154 10179
subst 10104 10105 7 10151 10180
subst 10104 7 17 1795 10181
mp 10101 10102 10182
intro 10183
mp 299 10099 10184
mp 10095 10185 1795
mp 540 10091 10186
* 6523 5
s 9443
= 10188 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
* 4888 1
* 4887 4887
* 4887 10198
s 10199
= 10197 10200
imp 10201 89
all 10202
= 265 4887
imp 10204 89
all 10205
imp 10206 89
spec 1248 1264 1795
= 265 579
imp 10209 89
all 10210
imp 10211 89
imp 269 10212
imp 7133 10213
spec 1189 183 1795
spec 10214 438 10215
mp 7129 10216 7164
mp 1718 10217 1795
mp 10207 10208 10218
* 574 1087
s 10220
* 10221 5
s 9428
= 10222 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
* 572 17
* 572 6522
* 10231 10232
+ 10233 5
* 6523 10234
= 10235 10189
imp 10236 89
all 10237
imp 10238 89
* 277 5
* 277 4887
* 10240 10241
+ 10242 1
spec 10228 10243 1795
* 4888 10243
* 5546 10242
s 10246
= 10245 10247
spec 10237 10242 1795
= 10235 1
* 4888 10242
+ 10251 10197
* 6523 10233
+ 10253 10188
= 10254 1
+ 10251 10200
* 6522 6522
* 6522 10257
s 10258
+ 10253 10259
= 10260 1
* 1365 10242
s 10262
+ 10251 10263
* 5459 10233
s 10265
+ 10253 10266
= 10267 1
+ 4888 1365
* 10269 10242
s 10270
+ 6523 5459
* 10272 10233
s 10273
* 1 10233
s 10275
= 10274 10276
= 1 5575
= 5575 1
+ 277 183
* 10280 730
s 10281
+ 572 277
* 10283 1035
s 10284
= 10285 1
+ 4887 1365
s 10287
= 1 10272
+ 6523 1
+ 6522 1
s 10291
= 10290 10292
spec 11 4887 1795
spec 10293 1365 10294
refl 10269
law 10296
subst 10289 10269 10288 10295 10297
= 10285 208
* 10283 1
+ 582 282
= 10300 10301
+ 574 5
* 10303 1
* 574 1
+ 10305 59
= 10304 10306
all 10307
spec 80 277 1795
spec 10308 183 10309
spec 10302 730 10310
refl 10282
law 10312
subst 10299 10281 10287 10311 10313
subst 10286 10288 10269 10298 10314
s 3648
= 5575 10316
+ 277 17
s 10318
= 1 10283
addS 277 17
law 10321
refl 10280
law 10323
subst 10320 10280 10319 10322 10324
= 574 208
+ 572 127
= 1 10327
refl 10318
law 10329
subst 10328 10318 142 1795 10330
refl 572
law 10332
subst 10326 142 10318 10331 10333
subst 7788 10319 10280 10325 10334
refl 5546
law 10336
subst 10317 572 10280 10335 10337
subst 10279 10282 10269 10315 10338
subst 10278 5546 10269 10339 10337
refl 10271
law 10341
subst 10277 10269 5546 10340 10342
+ 10251 10262
s 10344
+ 10253 10265
s 10346
= 10347 208
= 1 10273
* 10272 1
* 6523 1
* 5459 1
+ 10351 10352
= 10350 10353
+ 10221 5
* 10355 1
* 10221 1
+ 10357 59
= 10356 10358
all 10359
spec 80 4888 1795
spec 10360 1365 10361
spec 10354 10242 10362
refl 10270
law 10364
subst 10349 10270 10344 10363 10365
refl 10345
law 10367
subst 10348 10344 10270 10366 10368
addS 10251 10262
law 10370
subst 10268 10345 10271 10369 10371
subst 10268 10271 10247 10343 10372
+ 10253 208
= 10260 10374
= 1 10265
= 10265 1
* 183 10240
* 730 10241
* 10378 10379
* 1035 10232
* 1 10381
= 10382 10258
* 277 10231
= 1 10384
= 10384 1
* 183 5
* 277 10387
* 277 17
* 572 10389
= 10390 582
refl 10388
law 10392
subst 10391 10387 730 1795 10393
+ 9886 2945
+ 1704 10395
+ 5 10396
= 1 10390
= 10390 1
+ 5 1704
* 8378 10400
* 7759 8221
= 10402 1
+ 10400 10395
+ 8221 1
+ 17 9592
= 10405 10406
spec 7516 1704 7517
spec 10407 10395 10408
* 51 10400
* 127 10400
+ 10410 10411
* 51 8221
* 142 8221
+ 10413 10414
= 10415 1
+ 10400 10411
+ 8221 10414
= 10418 10405
= 10414 1
+ 2945 9886
+ 1 749
= 9560 10422
spec 15 2945 1795
spec 10423 9886 10424
* 127 1704
+ 163 10426
* 142 754
+ 161 10428
= 10429 1
+ 2945 10426
+ 749 10428
= 10432 9560
= 10428 1
* 5 541
* 17 599
= 10436 70
refl 10435
law 10438
subst 10437 541 754 2918 10439
* 2945 17
* 749 1
* 17 474
= 10442 10443
spec 2467 127 2468
spec 10444 17 10445
* 163 17
* 161 127
= 10448 1134
refl 10447
law 10450
subst 10449 163 2945 8947 10451
= 1 10448
* 161 1
* 142 70
= 10454 10455
spec 2625 5 2626
spec 10456 17 10457
subst 10453 10447 10426 10458 10451
subst 10434 10447 10441 10452 10459
subst 10434 10441 10435 10446 10460
subst 10434 10435 9886 10440 10461
refl 10431
law 10463
subst 10433 10426 9886 10462 10464
+ 1 10428
= 10429 10466
refl 10427
law 10468
subst 10467 163 2945 8947 10469
subst 10430 10431 10421 10465 10470
* 142 25
+ 161 474
= 10472 10473
* 438 8
+ 439 441
= 10475 10476
all 10477
spec 74 127 1795
spec 10478 5 10479
spec 10474 1704 10480
subst 10420 10427 10421 10471 10481
subst 10420 10421 10395 10425 10482
refl 10417
law 10484
subst 10419 10411 10395 10483 10485
+ 1 10414
= 10415 10487
= 10413 1
* 51 1704
+ 927 10490
+ 4785 8991
= 10492 1
+ 5 10490
+ 17 8991
= 10495 25
spec 56 1704 1795
refl 10494
law 10498
subst 10496 10490 1704 10497 10499
+ 1 8991
= 10492 10501
refl 10491
law 10503
subst 10502 927 5 9005 10504
subst 10493 10494 10400 10500 10505
spec 9012 1704 9018
subst 10489 10491 10400 10506 10507
refl 10412
law 10509
subst 10488 10410 10400 10508 10510
subst 10416 10417 10404 10486 10511
spec 9112 10400 9113
subst 10403 10412 10404 10512 10513
subst 10403 10404 10397 10409 10514
* 8378 10387
* 7759 10389
= 10517 9110
= 10389 1
* 10109 5
* 8378 17
= 10521 1
+ 927 69
+ 4785 541
= 10524 1
+ 5 69
+ 17 541
= 10527 25
refl 10526
law 10529
subst 10528 69 1704 2840 10530
= 10524 9911
refl 10523
law 10533
subst 10532 927 5 9005 10534
subst 10525 10526 10400 10531 10535
= 9092 9095
spec 7781 17 7782
spec 10537 5 10538
subst 10522 10523 10400 10536 10539
= 10389 2943
= 277 1
spec 6034 51 6035
= 1 8576
= 8576 1
= 8581 208
add0 17
law 10547
refl 10133
law 10549
subst 10546 10132 17 10548 10550
addS 17 0
law 10552
subst 10545 10133 183 10551 10553
refl 10127
law 10555
subst 10544 10127 183 10554 10556
subst 10542 10127 10109 10543 10557
refl 10387
law 10559
subst 10541 183 10109 10558 10560
subst 10519 10520 10400 10540 10561
refl 10516
law 10563
subst 10518 10387 10400 10562 10564
* 1 10389
= 10390 10566
subst 10567 277 8378 8594 10393
subst 10399 10516 10401 10565 10568
subst 10399 10401 10397 10515 10569
subst 10398 10388 10397 10570 10393
+ 5 2945
* 10109 10572
+ 17 749
* 8378 10574
= 10575 1
+ 1704 9886
+ 10572 10577
+ 754 9984
+ 10574 10579
= 10580 1
+ 2945 10577
+ 5 10582
+ 749 10579
+ 17 10584
= 10585 25
= 10584 1
+ 1704 10421
+ 749 9984
+ 754 10589
= 10590 9592
refl 10588
law 10592
subst 10591 10421 10395 10425 10593
+ 749 9592
+ 754 9560
= 10595 10596
+ 1548 8
+ 1548 1
+ 5 10599
= 10598 10600
all 10601
spec 34 2945 1795
spec 10602 1704 10603
spec 10597 9886 10604
subst 10587 10588 10396 10594 10605
refl 10583
law 10607
subst 10586 10582 10396 10606 10608
+ 10574 1
+ 17 9560
= 10610 10611
spec 7516 2945 7517
spec 10612 10577 10613
subst 10581 10583 10397 10609 10614
* 51 10572
* 17 10572
+ 10616 10617
* 51 10574
* 127 10574
+ 10619 10620
= 10621 1
+ 10572 10617
+ 10574 10620
= 10624 10610
= 10620 1
+ 69 10020
* 127 749
+ 541 10628
= 10629 1
+ 1704 10020
+ 754 10628
= 10632 9592
= 10628 1
* 1704 127
spec 9654 127 9655
* 541 142
= 10637 2594
refl 10030
law 10639
subst 10638 69 1704 2840 10640
= 1 10637
spec 9928 127 9929
subst 10642 10030 10020 10643 10640
subst 10634 10030 10635 10641 10644
subst 10634 10635 9886 10636 10645
refl 10631
law 10647
subst 10633 10020 9886 10646 10648
+ 1 10628
= 10629 10650
refl 10627
law 10652
subst 10651 69 1704 2840 10653
subst 10630 10631 10577 10649 10654
* 127 25
+ 541 321
= 10656 10657
spec 8436 5 8437
spec 10658 2945 10659
subst 10626 10627 10577 10655 10660
refl 10623
law 10662
subst 10625 10617 10577 10661 10663
+ 1 10620
= 10621 10665
= 10619 1
+ 927 9691
* 51 749
+ 4785 10669
= 10670 1
+ 5 9691
+ 17 10669
= 10673 25
spec 56 2945 1795
refl 10672
law 10676
subst 10674 9691 2945 10675 10677
+ 1 10669
= 10670 10679
refl 10668
law 10681
subst 10680 927 5 9005 10682
subst 10671 10672 10572 10678 10683
spec 9012 2945 9018
subst 10667 10668 10572 10684 10685
refl 10618
law 10687
subst 10666 10616 10572 10686 10688
subst 10622 10623 10578 10664 10689
spec 10537 10572 10538
subst 10576 10618 10578 10690 10691
subst 10576 10578 10397 10615 10692
* 10109 10240
* 8378 10231
= 10695 9092
= 10231 1
* 8378 5
* 7759 17
= 10699 1
+ 927 163
+ 4785 161
= 10702 1
+ 5 163
+ 17 161
= 10705 25
refl 10704
law 10707
subst 10706 163 2945 8947 10708
+ 1 161
= 10702 10710
refl 10701
law 10712
subst 10711 927 5 9005 10713
subst 10703 10704 10572 10709 10714
spec 9112 5 9113
subst 10700 10701 10572 10715 10716
= 10231 2943
refl 10240
law 10719
subst 10718 277 8378 8594 10720
subst 10697 10698 10572 10717 10721
refl 10694
law 10723
subst 10696 10240 10572 10722 10724
* 1 10231
= 10384 10726
refl 10378
law 10728
subst 10727 183 10109 10558 10729
subst 10386 10694 10573 10725 10730
subst 10386 10573 10397 10693 10731
subst 10386 10397 10388 10571 10732
subst 10386 10388 4887 10394 10733
subst 10385 10378 4887 10734 10729
* 6522 1
= 10736 10258
= 1 10381
= 10381 1
* 730 277
* 10740 4887
* 1035 572
* 10742 6522
* 1 6522
= 10743 10744
spec 3956 277 3957
refl 10741
law 10747
subst 10745 10740 4887 10746 10748
= 1 10743
* 10742 1
* 1035 582
= 10751 10752
spec 4020 277 4021
spec 10753 4887 10754
subst 10750 10741 10379 10755 10748
subst 10739 10741 10198 10749 10756
refl 10379
law 10758
subst 10738 10379 10198 10757 10759
refl 10199
law 10761
subst 10737 10198 10379 10760 10762
subst 10383 4887 10378 10735 10763
* 10231 1
* 5459 10765
* 10384 2087
= 10766 10767
* 5505 59
* 579 2116
= 10769 10770
all 10771
* 574 17
* 10773 59
* 1107 70
= 10774 10775
all 10776
all 10777
spec 1255 183 1795
spec 10778 730 10779
spec 10772 10240 10780
spec 10768 10241 10781
subst 10377 10380 10199 10764 10782
refl 10262
law 10784
subst 10376 10262 10199 10783 10785
refl 10256
law 10787
subst 10375 10199 10262 10786 10788
subst 10261 10264 10247 10373 10789
+ 10253 1
= 10254 10791
refl 10252
law 10793
subst 10792 10197 10200 1795 10794
subst 10255 10256 10247 10790 10795
+ 10233 1
* 6523 10797
+ 10253 10351
= 10798 10799
* 10221 8
+ 10222 10357
= 10801 10802
all 10803
spec 74 4888 1795
spec 10804 10242 10805
spec 10800 1 10806
subst 10250 10252 10247 10796 10807
mp 10248 10249 10808
intro 10809
mp 10239 10244 10810
intro 10811
mp 10230 1795 10812
intro 10813
gen 10814
mp 10203 10219 10815
intro 10816
dne 10817
mp 10196 1795 10818
intro 10819
gen 10820
mp 10088 10187 10821
intro 10822
dne 10823
mp 10085 1795 10824
intro 10825
gen 10826
mp 348 1795 10827
intro 10828
dne 10829
intro 10830
intro 10831
intro 10832
intro 10833
gen 10834
gen 10835
gen 10836
gen 10837
mp 1285 10075 10838
intro 10839
* 599 69
= 10841 1
* 127 83
* 127 69
* 142 10844
= 10845 1
* 127 3949
* 161 163
= 1 10848
spec 10456 70 10457
refl 1251
law 10851
subst 10849 1251 10847 10850 10852
= 10845 474
= 10844 1
* 17 163
= 1 10856
= 10856 1
= 10856 70
refl 3949
law 10860
subst 10859 70 2943 2999 10861
subst 10858 10018 9882 10039 10862
subst 10857 3949 9882 10863 10861
* 17 64
= 10426 1
* 1 69
= 10435 59
refl 10867
law 10869
subst 10868 69 1704 2840 10870
* 2943 5
spec 9635 5 9636
* 70 5
= 10447 2943
refl 10874
law 10876
subst 10875 70 2943 2999 10877
= 1 10447
spec 2466 5 9645
subst 10879 10874 10865 10880 10877
subst 10866 10874 10872 10878 10881
subst 10866 10872 10867 10873 10882
subst 10866 10867 9882 10871 10883
= 10844 321
refl 83
law 10886
subst 10885 59 64 3966 10887
subst 10855 10865 9882 10884 10888
subst 10855 9882 3949 10864 10889
refl 10843
law 10891
subst 10854 83 3949 10890 10892
subst 10846 10847 1251 10853 10893
spec 8927 59 8928
subst 10842 10843 1251 10894 10895
gen 10896
gen 10897
gen 10898
gen 10899
mp 1256 10840 10900
intro 10901
spec 270 1 1795
mp 269 10903 1795
* 183 1
* 17 9527
s 10906
= 10905 10907
imp 10908 89
all 10909
imp 10910 89
s 59
* 6 10912
= 10913 1243
spec 10909 10912 1795
s 64
* 208 10916
* 1 1
* 1 10918
s 10919
= 10917 10920
subst 340 5 208 1795 3206
* 6 5
s 10923
* 5133 10924
= 10925 1
+ 10918 10919
+ 10918 10927
+ 10918 10928
+ 1 10929
+ 1 10930
+ 1 10931
+ 51 10932
+ 51 10933
* 208 208
* 208 10935
s 10936
* 6 6
* 6 10938
s 10939
= 1 10940
= 10940 1
+ 10933 51
+ 1241 1242
+ 1241 10944
+ 1241 10945
+ 5 10946
+ 5 10947
+ 5 10948
+ 51 10949
+ 10950 51
= 10951 1
+ 10932 51
+ 51 10953
+ 10949 51
+ 51 10955
= 10956 265
= 10955 1
+ 51 10931
+ 1 10959
spec 9048 10931 9050
+ 10931 51
+ 1 10962
+ 10948 51
+ 5 10964
= 10965 8
= 10964 1
+ 51 10930
+ 1 10968
spec 9048 10930 9050
+ 10930 51
+ 1 10971
+ 10947 51
+ 5 10973
= 10974 8
= 10973 1
+ 51 10929
+ 1 10977
spec 9048 10929 9050
+ 10929 51
+ 1 10980
+ 10946 51
+ 5 10982
= 10983 8
= 10982 1
+ 51 10928
+ 10918 10986
+ 1241 265
+ 1241 1
+ 51 10989
= 10988 10990
+ 9527 8
+ 9527 1
+ 5 10993
= 10992 10994
all 10995
spec 34 10918 1795
spec 10996 51 10997
spec 10991 10928 10998
+ 10928 51
+ 10918 11000
+ 10945 51
+ 1241 11002
= 11003 10989
= 11002 1
+ 51 10927
+ 10918 11006
spec 10991 10927 10998
+ 10927 51
+ 10918 11009
+ 10944 51
+ 1241 11011
= 11012 10989
= 11011 1
+ 51 10919
+ 10918 11015
spec 10991 10919 10998
+ 10919 51
+ 10918 11018
+ 1242 51
+ 1241 11020
= 11021 10989
+ 1242 1
+ 1 1242
= 11023 11024
spec 15 10919 1795
spec 11025 51 11026
refl 11019
law 11028
subst 11022 11018 11015 11027 11029
+ 10944 1
+ 1241 11023
= 11031 11032
+ 9527 5
+ 11034 1
= 11035 10992
all 11036
spec 23 10918 1795
spec 11037 10919 11038
spec 11033 51 11039
subst 11014 11019 11016 11030 11040
subst 11014 11016 11006 11017 11041
refl 11010
law 11043
subst 11013 11009 11006 11042 11044
+ 10945 1
+ 1241 11031
= 11046 11047
spec 11037 10927 11038
spec 11048 51 11049
subst 11005 11010 11007 11045 11050
subst 11005 11007 10986 11008 11051
refl 11001
law 11053
subst 11004 11000 10986 11052 11054
+ 10946 1
+ 1241 11046
= 11056 11057
spec 11037 10928 11038
spec 11058 51 11059
subst 10985 11001 10987 11055 11060
subst 10985 10987 10977 10999 11061
refl 10981
law 11063
subst 10984 10980 10977 11062 11064
+ 10947 1
+ 5 11056
= 11066 11067
spec 22 10929 7558
spec 11068 51 11069
subst 10976 10981 10978 11065 11070
subst 10976 10978 10968 10979 11071
refl 10972
law 11073
subst 10975 10971 10968 11072 11074
+ 10948 1
+ 5 11066
= 11076 11077
spec 22 10930 7558
spec 11078 51 11079
subst 10967 10972 10969 11075 11080
subst 10967 10969 10959 10970 11081
refl 10963
law 11083
subst 10966 10962 10959 11082 11084
+ 10949 1
+ 5 11076
= 11086 11087
spec 22 10931 7558
spec 11088 51 11089
subst 10958 10963 10960 11085 11090
subst 10958 10960 10933 10961 11091
refl 10954
law 11093
subst 10957 10953 10933 11092 11094
+ 10950 1
+ 51 11086
= 11096 11097
spec 9575 10932 9576
spec 11098 51 11099
subst 10952 10954 10934 11095 11100
s 10933
= 1 10951
+ 10933 0
s 11104
+ 10950 0
s 11106
= 11107 208
add0 10933
law 11109
refl 11105
law 11111
subst 11108 11104 10933 11110 11112
addS 10933 0
law 11114
subst 10952 11105 11102 11113 11115
refl 10943
law 11117
subst 11103 10943 11102 11116 11118
= 10940 208
= 10939 1
+ 1 10918
+ 1 11122
+ 51 11123
* 265 11124
+ 5 1241
+ 5 11126
+ 51 11127
* 7777 11128
= 11129 1
+ 1 10928
+ 11124 11131
+ 5 10945
+ 11128 11133
= 11134 1
+ 11123 11131
+ 51 11136
+ 11127 11133
+ 51 11138
= 11139 265
= 11138 1
+ 11122 11131
+ 1 11142
+ 11126 11133
+ 5 11144
= 11145 8
= 11144 1
+ 10918 11131
+ 1 11148
+ 1241 11133
+ 5 11150
= 11151 8
+ 1241 8
+ 5 10989
= 11153 11154
spec 10996 1 10997
spec 11155 10928 11156
refl 11149
law 11158
subst 11152 11148 10930 11157 11159
+ 11126 1
= 11161 11154
spec 22 10918 7558
spec 11162 11131 11163
subst 11147 11149 10931 11160 11164
refl 11143
law 11166
subst 11146 11142 10931 11165 11167
+ 11127 1
+ 5 11161
= 11169 11170
spec 22 11122 7558
spec 11171 11131 11172
subst 11141 11143 10932 11168 11173
refl 11137
law 11175
subst 11140 11136 10932 11174 11176
+ 11128 1
+ 51 11169
= 11178 11179
spec 9575 11123 9576
spec 11180 11131 11181
subst 11135 11137 10933 11177 11182
* 51 11124
* 1 11124
+ 11184 11185
* 51 11128
* 5 11128
+ 11187 11188
= 11189 1
+ 11124 11185
+ 11128 11188
= 11192 11178
= 11188 1
* 1 11123
+ 52 11195
* 5 11127
+ 7610 11197
= 11198 1
+ 1 11195
+ 5 11197
= 11201 8
= 11197 1
* 1 11122
+ 10918 11204
* 5 11126
+ 1241 11206
= 11207 10989
* 5 8
+ 1241 59
= 11209 11210
spec 73 1 7664
spec 11211 10918 11212
refl 11205
law 11214
subst 11208 11204 10927 11213 11215
spec 11211 11122 11212
subst 11203 11205 10928 11216 11217
refl 11200
law 11219
subst 11202 11195 10928 11218 11220
+ 1 11197
= 11198 11222
refl 11196
law 11224
subst 11223 52 1 7672 11225
subst 11199 11200 11131 11221 11226
spec 7679 11123 7680
subst 11194 11196 11131 11227 11228
refl 11191
law 11230
subst 11193 11185 11131 11229 11231
+ 1 11188
= 11189 11233
= 11187 1
* 51 11123
+ 9688 11236
* 51 11127
+ 9688 11238
= 11239 1
+ 51 11236
+ 51 11238
= 11242 265
= 11238 1
* 51 11122
+ 55 11245
* 51 11126
+ 927 11247
= 11248 1
+ 1 11245
+ 5 11247
= 11251 8
= 11247 1
* 51 10918
+ 55 11254
* 51 1241
+ 927 11256
= 11257 1
+ 1 11254
+ 5 11256
= 11260 8
spec 56 10918 1795
refl 11259
law 11263
subst 11261 11254 10918 11262 11264
+ 1 11256
= 11257 11266
refl 11255
law 11268
subst 11267 55 1 8149 11269
subst 11258 11259 11122 11265 11270
spec 9016 1 9017
spec 9015 10918 11272
subst 11253 11255 11122 11271 11273
refl 11250
law 11275
subst 11252 11245 11122 11274 11276
+ 1 11247
= 11248 11278
refl 11246
law 11280
subst 11279 55 1 8149 11281
subst 11249 11250 11123 11277 11282
spec 9015 11122 11272
subst 11244 11246 11123 11283 11284
refl 11241
law 11286
subst 11243 11236 11123 11285 11287
+ 1 11238
= 11239 11289
refl 11237
law 11291
subst 11290 9688 51 3509 11292
subst 11240 11241 11124 11288 11293
spec 9709 11123 9710
subst 11235 11237 11124 11294 11295
refl 11186
law 11297
subst 11234 11184 11124 11296 11298
subst 11190 11191 11132 11232 11299
spec 7781 1 7782
spec 7780 11124 11301
subst 11130 11186 11132 11300 11302
subst 11130 11132 10933 11183 11303
* 265 10935
* 7777 10938
= 11306 7778
= 10938 1
* 265 265
* 7777 7777
= 11310 1
+ 265 11122
spec 9574 11122 10153
* 1 265
+ 9707 11314
* 51 7777
* 5 7777
+ 11316 11317
= 11318 1
+ 265 11314
+ 7777 11317
= 11321 9573
= 11317 1
+ 52 10918
+ 7610 1241
+ 1 1241
= 11325 11326
refl 11324
law 11328
subst 11327 52 1 7672 11329
spec 7679 1 7680
subst 11323 11324 11122 11330 11331
refl 11320
law 11333
subst 11322 11314 11122 11332 11334
+ 1 11317
= 11318 11336
= 11316 1
+ 9688 927
= 11339 1
+ 51 55
+ 51 927
= 11342 265
refl 11341
law 11344
subst 11343 55 1 8149 11345
+ 1 927
= 11339 11347
refl 9708
law 11349
subst 11348 9688 51 3509 11350
subst 11340 11341 265 11346 11351
spec 9709 1 9710
subst 11338 9708 265 11352 11353
refl 11315
law 11355
subst 11337 9707 265 11354 11356
subst 11319 11320 11312 11335 11357
spec 7780 265 11301
subst 11311 11315 11312 11358 11359
subst 11311 11312 11124 11313 11360
* 265 208
* 7777 6
= 11363 7778
refl 11362
law 11365
subst 11364 208 265 10176 11366
* 1 6
= 10938 11368
refl 10935
law 11370
subst 11369 208 265 10176 11371
subst 11308 11362 11309 11367 11372
subst 11308 11309 11124 11361 11373
refl 11305
law 11375
subst 11307 10935 11124 11374 11376
* 1 10938
= 10939 11378
refl 10936
law 11380
subst 11379 208 265 10176 11381
subst 11121 11305 11125 11377 11382
subst 11121 11125 10933 11304 11383
refl 10937
law 11385
subst 11120 10936 10933 11384 11386
subst 10942 11102 10943 11119 11387
subst 10942 10943 10934 11101 11388
subst 10941 10937 10934 11389 11386
+ 51 265
+ 51 11122
* 11391 11392
+ 51 7777
+ 51 11126
* 11394 11395
= 11396 1
+ 1 11131
+ 51 11398
+ 11392 11399
+ 5 11133
+ 51 11401
+ 11395 11402
= 11403 1
+ 11122 11399
+ 51 11405
+ 11126 11402
+ 51 11407
= 11408 265
= 11407 1
+ 10918 11399
+ 1 11411
+ 1241 11402
+ 5 11413
= 11414 8
= 11413 1
+ 10918 11398
+ 51 11417
+ 1241 11401
+ 51 11419
= 11420 265
= 11419 1
spec 11155 11131 11156
subst 11422 11149 10931 11160 11423
refl 11418
law 11425
subst 11421 11417 10931 11424 11426
spec 10991 11398 10998
subst 11416 11418 10959 11427 11428
refl 11412
law 11430
subst 11415 11411 10959 11429 11431
spec 11162 11399 11163
subst 11410 11412 10960 11432 11433
subst 11410 10960 10933 10961 11434
refl 11406
law 11436
subst 11409 11405 10933 11435 11437
+ 11395 1
+ 51 11161
= 11439 11440
spec 9575 11122 9576
spec 11441 11399 11442
subst 11404 11406 10934 11438 11443
* 51 11392
* 265 11392
+ 11445 11446
* 51 11395
* 7777 11395
+ 11448 11449
= 11450 1
+ 11392 11446
+ 11395 11449
= 11453 11439
= 11449 1
+ 1 10927
+ 11392 11456
+ 5 10944
+ 11395 11458
= 11459 1
+ 11122 11456
+ 51 11461
+ 11126 11458
+ 51 11463
= 11464 265
= 11463 1
+ 10918 11456
+ 1 11467
+ 1241 11458
+ 5 11469
= 11470 8
spec 11155 10927 11156
refl 11468
law 11473
subst 11471 11467 11131 11472 11474
spec 11162 11456 11163
subst 11466 11468 11398 11475 11476
refl 11462
law 11478
subst 11465 11461 11398 11477 11479
spec 11441 11456 11442
subst 11460 11462 11399 11480 11481
* 1 11392
+ 11445 11483
* 5 11395
+ 11448 11485
= 11486 1
+ 11392 11483
+ 11395 11485
= 11489 11439
= 11485 1
+ 52 11204
+ 7610 11206
= 11493 1
+ 1 11204
+ 5 11206
= 11496 8
refl 11495
law 11498
subst 11497 11204 10927 11213 11499
+ 1 11206
= 11493 11501
refl 11492
law 11503
subst 11502 52 1 7672 11504
subst 11494 11495 11456 11500 11505
spec 7679 11122 7680
subst 11491 11492 11456 11506 11507
refl 11488
law 11509
subst 11490 11483 11456 11508 11510
+ 1 11485
= 11486 11512
= 11448 1
+ 9688 11245
+ 9688 11247
= 11516 1
+ 51 11245
+ 51 11247
= 11519 265
refl 11518
law 11521
subst 11520 11245 11122 11274 11522
= 11516 11278
refl 11515
law 11525
subst 11524 9688 51 3509 11526
subst 11517 11518 11392 11523 11527
spec 9709 11122 9710
subst 11514 11515 11392 11528 11529
refl 11484
law 11531
subst 11513 11445 11392 11530 11532
subst 11487 11488 11457 11511 11533
spec 7780 11392 11301
subst 11455 11484 11457 11534 11535
subst 11455 11457 11399 11482 11536
refl 11452
law 11538
subst 11454 11446 11399 11537 11539
+ 1 11449
= 11450 11541
refl 11447
law 11543
subst 11542 11445 11392 11530 11544
subst 11451 11452 11400 11540 11545
* 11394 1
+ 55 7778
= 11547 11548
spec 7781 265 7782
spec 11549 11392 11550
subst 11397 11447 11400 11546 11551
subst 11397 11400 10934 11444 11552
* 208 1
s 11554
* 11391 11555
* 11394 10924
= 11557 11547
= 10924 1
+ 11122 51
+ 11126 51
= 11561 1
+ 51 10918
+ 1 11563
spec 9048 10918 9050
+ 10918 51
+ 1 11566
+ 1241 51
+ 5 11568
= 11569 8
= 10989 11326
spec 15 10918 1795
spec 11571 51 11572
refl 11567
law 11574
subst 11570 11566 11563 11573 11575
spec 11162 51 11163
subst 11562 11567 11564 11576 11577
subst 11562 11564 11392 11565 11578
s 11122
= 1 11561
+ 11122 0
s 11582
+ 11126 0
s 11584
= 11585 208
add0 11122
law 11587
refl 11583
law 11589
subst 11586 11582 11122 11588 11590
addS 11122 0
law 11592
subst 11562 11583 11580 11591 11593
refl 11560
law 11595
subst 11581 11560 11580 11594 11596
= 10924 208
= 10923 1
* 265 1
* 7777 5
= 11601 1
+ 55 10918
+ 927 1241
= 11604 11326
refl 11603
law 11606
subst 11605 55 1 8149 11607
spec 7780 1 11301
subst 11602 11603 11122 11608 11609
= 10923 64
refl 11554
law 11612
subst 11611 208 265 10176 11613
subst 11599 11600 11122 11610 11614
refl 11555
law 11616
subst 11598 11554 11122 11615 11617
subst 11559 11580 11560 11597 11618
subst 11559 11560 11392 11579 11619
refl 11556
law 11621
subst 11558 11555 11392 11620 11622
* 1 10924
= 10925 11624
s 208
= 5133 1
+ 265 51
+ 7777 51
= 11629 1
+ 51 10157
+ 51 10125
= 11632 265
refl 11631
law 11634
subst 11633 10157 265 10159 11635
spec 9574 51 10153
subst 11630 11631 11391 11636 11637
s 265
= 1 11629
+ 265 0
s 11641
+ 7777 0
s 11643
= 11644 208
add0 265
law 11646
refl 11642
law 11648
subst 11645 11641 265 11647 11649
addS 265 0
law 11651
subst 11630 11642 11639 11650 11652
refl 11628
law 11654
subst 11640 11628 11639 11653 11655
= 5133 208
refl 11626
law 11658
subst 11657 208 265 10176 11659
subst 11627 11639 11628 11656 11660
subst 11627 11628 11391 11638 11661
* 11626 11555
refl 11663
law 11664
subst 11625 11626 11391 11662 11665
subst 10926 11556 11393 11623 11666
subst 10926 11393 10934 11553 11667
subst 10926 10934 10937 11390 11668
subst 10921 208 5 10922 11669
mp 10914 10915 11670
intro 11671
mp 10911 1795 11672
intro 11673
gen 11674
mp 211 10904 11675
intro 11676
dne 11677
intro 11678
gen 11679
mp 1249 10902 11680
intro 11681
= 8 277
imp 11683 89
all 11684
imp 11685 89
imp 11686 254
imp 269 11687
all 11688
imp 11689 1230
imp 11690 89
imp 11691 89
imp 269 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 1238 11697
all 11698
imp 248 254
imp 269 11700
all 11701
imp 11702 215
imp 11703 89
imp 11704 89
imp 269 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
ind 1238
= 59 183
imp 11712 89
all 11713
imp 11714 89
imp 248 11715
imp 269 11716
all 11717
imp 117 89
imp 11718 11719
imp 11720 89
imp 11721 89
imp 275 11722
imp 11723 89
spec 11708 208 1795
mp 275 1795 10090
= 265 0
imp 11727 89
all 11728
imp 11729 89
spec 196 0 1795
imp 123 269
imp 345 11732
all 11733
spec 140 51 1795
spec 11734 1 11735
spec 11733 0 11736
mp 269 11737 1795
mp 248 11738 1795
mp 11730 11731 11739
intro 11740
dne 11741
intro 11742
intro 11743
gen 11744
mp 11718 1795 11745
mp 117 11746 6898
intro 11747
mp 11721 11726 11748
intro 11749
mp 11724 11725 11750
intro 11751
mp 11710 11711 11752
= 8 572
imp 11754 89
all 11755
imp 11756 89
imp 11757 254
imp 269 11758
all 11759
imp 1412 89
imp 11760 11761
imp 11762 89
imp 11763 89
imp 269 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
* 5 183
= 265 11770
imp 11771 89
all 11772
imp 11773 89
* 17 277
= 59 11775
imp 11776 89
all 11777
imp 11778 89
imp 11686 11779
imp 269 11780
all 11781
= 128 11770
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11782 11787
imp 11788 89
imp 11789 89
imp 11774 11790
imp 11791 89
spec 11767 11368 1795
= 265 183
imp 11794 89
all 11795
imp 11796 89
spec 1189 1 1795
spec 1188 6 11798
mp 269 11799 1795
spec 275 5 1795
mp 11797 11800 11801
mp 11774 1795 11802
= 1 183
imp 11804 89
= 70 127
imp 11806 89
all 11807
imp 11808 89
= 70 163
imp 11810 89
all 11811
imp 11812 89
imp 11809 11813
spec 800 1 1795
spec 799 5 11815
spec 11814 183 11816
imp 1260 373
imp 269 11818
spec 11819 1 1795
mp 269 11820 1795
spec 367 17 9409
spec 224 183 9407
mp 11686 11823 1795
mp 11805 11824 1795
mp 281 11822 11825
mp 1226 11821 11826
mp 254 11817 11827
mp 11779 1795 11828
intro 11829
= 64 11770
spec 11777 5 1795
= 2943 11775
subst 3087 1 183 1795 3107
* 1 277
= 282 11835
spec 66 183 1795
spec 11836 5 11837
subst 11833 183 1 11834 11838
mp 11831 11832 11839
intro 11840
mp 11779 1795 11841
intro 11842
mp 11805 11830 11843
intro 11844
dne 11845
intro 11846
intro 11847
gen 11848
mp 11782 1795 11849
= 8 11770
imp 11851 89
all 11852
imp 11853 89
spec 6026 1 6027
spec 7074 11368 11855
mp 136 11856 1795
spec 1001 1 1795
spec 1000 6 11858
mp 11797 11859 11801
mp 11854 11857 11860
mp 11786 11850 11861
intro 11862
mp 11789 11803 11863
intro 11864
mp 11792 11793 11865
intro 11866
intro 11867
mp 136 1795 1795
intro 11869
intro 11870
mp 1231 1795 11871
intro 11872
dne 11873
mp 136 11868 11874
intro 11875
mp 1229 1795 1795
intro 11877
intro 11878
mp 1231 1795 11879
intro 11880
dne 11881
mp 1229 11876 11882
intro 11883
mp 1232 1795 1795
intro 11885
intro 11886
mp 1234 1795 11887
intro 11888
dne 11889
mp 1232 11884 11890
intro 11891
mp 1234 1795 6202
intro 11893
dne 11894
mp 269 11892 11895
intro 11896
mp 1235 11897 1795
mp 11769 1795 11898
intro 11899
gen 11900
mp 1237 1795 11901
intro 11902
dne 11903
intro 11904
gen 11905
mp 11699 11753 11906
gen 11907
mp 1240 11682 11908
intro 11909
= 51 934
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 932 11915
imp 11916 89
= 51 869
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 867 11922
imp 11923 89
s 1992
+ 11925 1
= 11926 951
imp 11927 89
all 11928
imp 11929 89
+ 956 1992
= 51 11931
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11930 11936
imp 11937 89
imp 11924 11938
imp 945 11939
all 11940
all 11941
imp 11917 89
imp 11942 11943
imp 11944 89
imp 11945 89
imp 11917 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
spec 1219 51 1795
s 9688
= 926 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 51
= 51 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
* 183 51
s 11967
= 7 11968
imp 11969 89
all 11970
imp 11971 89
* 1 11968
+ 11973 5
= 51 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11972 11979
imp 11980 89
* 949 51
s 11982
= 2947 11983
imp 11984 89
all 11985
imp 11986 89
* 1 11983
+ 11988 2945
= 51 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11987 11994
imp 11995 89
imp 11981 11996
imp 945 11997
all 11998
all 11999
imp 11966 89
imp 12000 12001
imp 12002 89
imp 12003 89
imp 11966 12004
imp 12005 89
spec 11949 51 1795
+ 925 0
= 12008 11953
spec 11955 0 1795
= 12008 1
+ 51 51
= 1 11953
= 11953 1
= 1 12012
= 12012 1
+ 51 0
s 12017
= 12018 208
add0 51
law 12020
refl 12018
law 12022
subst 12019 12017 51 12021 12023
addS 51 0
law 12025
subst 12016 12018 925 12024 12026
refl 12012
law 12028
subst 12015 12012 925 12027 12029
= 11953 208
refl 11953
law 12032
subst 12031 9688 51 3509 12033
subst 12014 925 12012 12030 12034
subst 12013 11953 12012 12035 12033
+ 12012 0
add0 12012
law 12038
= 12008 10162
refl 12008
law 12041
subst 12040 925 12012 12030 12042
subst 12011 12037 12012 12039 12043
subst 12011 12012 11953 12036 12044
mp 12009 12010 12045
intro 12046
mp 11957 1795 12047
* 0 11953
+ 12049 51
= 51 12050
spec 11961 0 1795
= 1 12050
= 12050 1
+ 0 51
spec 3 51 1795
= 12050 10157
= 12049 1
* 0 12012
spec 49 12012 1795
= 12049 48
refl 12049
law 12062
subst 12061 11953 12012 12035 12063
subst 12058 12059 0 12060 12064
refl 12050
law 12066
subst 12057 12049 0 12065 12067
subst 12054 12055 51 12056 12068
subst 12053 12050 51 12069 12067
mp 12051 12052 12070
intro 12071
mp 11963 12048 12072
intro 12073
mp 11966 1795 12074
mp 12000 1795 6309
mp 11966 12076 12074
intro 12077
mp 12003 12075 12078
intro 12079
mp 12006 12007 12080
intro 12081
mp 11951 11952 12082
intro 12083
gen 12084
mp 1222 11910 12085
intro 12086
+ 9688 1
= 12088 69
imp 12089 89
all 12090
imp 12091 89
= 265 9688
imp 12093 89
all 12094
imp 12095 89
= 12088 5
imp 12097 89
all 12098
imp 12099 89
imp 12100 269
imp 12096 12101
spec 11734 9688 11735
spec 12102 59 12103
= 51 9688
= 51 1
imp 12106 269
spec 125 51 1795
spec 12107 9688 12108
= 1 9688
refl 9688
law 12111
subst 12110 9688 51 3509 12112
mp 12105 12109 12113
mp 12096 12104 12114
= 12088 163
imp 12116 89
all 12117
imp 12118 89
imp 269 12119
imp 320 12120
= 7144 472
imp 12122 89
all 12123
imp 12124 89
imp 123 12125
imp 658 12126
all 12127
spec 7159 5 7160
spec 12128 51 12129
spec 12121 1 12130
mp 345 12131 1795
mp 269 12132 1795
mp 12092 12115 12133
intro 12134
intro 12135
gen 12136
gen 12137
mp 1190 12087 12138
intro 12139
spec 1680 1 1795
mp 373 12141 1795
mp 254 12142 1795
intro 12143
intro 12144
gen 12145
intro 12146
gen 12147
gen 12148
mp 1182 12140 12149
intro 12150
= 474 2945
imp 12152 89
all 12153
imp 12154 89
imp 12155 1173
imp 1173 12155
imp 12157 89
imp 12156 12158
imp 753 254
imp 254 753
imp 12161 89
imp 12160 12162
imp 12163 89
imp 3267 12164
spec 816 1 1795
spec 815 17 12166
spec 12165 127 12167
mp 1168 12168 1795
mp 12156 1795 1795
intro 12170
intro 12171
mp 12159 12169 12172
intro 12173
dne 12174
= 163 2943
spec 12153 5 1795
= 161 1
subst 12178 70 2943 2999 1795
mp 12176 12177 12179
intro 12180
mp 12155 12175 12181
intro 12182
intro 12183
gen 12184
gen 12185
gen 12186
gen 12187
mp 1179 12151 12188
intro 12189
+ 10231 1
= 12191 163
imp 12192 89
all 12193
imp 12194 89
= 1155 10231
imp 12196 89
all 12197
imp 12198 89
= 4228 5873
imp 12200 89
all 12201
imp 12202 89
+ 5873 1
= 12204 5
imp 12205 89
all 12206
imp 12207 89
= 4228 5
imp 12209 89
all 12210
imp 12211 89
imp 12208 12212
imp 12203 12213
s 2031
+ 12215 1
= 12216 17
imp 12217 89
all 12218
imp 12219 89
= 12216 5
imp 12221 89
all 12222
imp 12223 89
imp 123 12224
imp 12220 12225
all 12226
spec 140 9521 1795
spec 12227 10240 12228
spec 12214 70 12229
+ 161 51
+ 12231 1
= 12232 10231
imp 12233 89
all 12234
imp 12235 89
= 1155 12231
imp 12237 89
all 12238
imp 12239 89
+ 1723 51
= 4228 12241
imp 12242 89
all 12243
imp 12244 89
+ 12241 1
= 12246 5
imp 12247 89
all 12248
imp 12249 89
imp 12250 12212
imp 12245 12251
+ 163 51
spec 12227 12253 12228
spec 12252 10240 12254
= 9521 12253
= 1154 1
imp 12257 12212
spec 125 9521 1795
spec 12258 12253 12259
= 1 12231
= 12231 1
spec 10423 51 10424
= 12231 10157
refl 12253
law 12265
subst 12264 163 2945 8947 12266
subst 12262 9734 9540 12263 12267
subst 12261 12253 9540 12268 12266
+ 749 51
= 1 12270
= 12270 1
+ 749 0
s 12273
= 12274 208
add0 2945
law 12276
refl 9740
law 12278
subst 12275 9739 2945 12277 12279
addS 2945 0
law 12281
subst 12272 9740 2946 12280 12282
refl 9734
law 12284
subst 12271 9734 2946 12283 12285
= 1154 208
refl 9521
law 12288
subst 12287 163 2945 8947 12289
subst 12257 2946 9734 12286 12290
subst 12257 9734 9540 12263 12291
subst 12257 9540 12253 12269 12292
mp 12256 12260 12293
mp 12240 12255 12294
+ 161 17
+ 12296 1
= 12297 10231
imp 12298 89
all 12299
imp 12300 89
= 12232 12296
imp 12302 89
all 12303
imp 12304 89
+ 1723 127
= 12246 12306
imp 12307 89
all 12308
imp 12309 89
+ 12306 1
= 12311 5
imp 12312 89
all 12313
imp 12314 89
imp 12315 12250
imp 12310 12316
+ 2031 51
+ 12318 1
= 12319 17
imp 12320 89
all 12321
imp 12322 89
= 12319 5
imp 12324 89
all 12325
imp 12326 89
imp 123 12327
imp 12323 12328
all 12329
+ 163 5
spec 140 12253 1795
spec 12330 12331 12332
spec 12317 10240 12333
= 162 161
imp 12335 89
all 12336
imp 12337 89
+ 1723 1
= 12339 1723
imp 12340 89
all 12341
imp 12342 89
+ 1723 5
= 12246 12344
imp 12345 89
all 12346
imp 12347 89
imp 269 12348
imp 12343 12349
+ 2031 1
= 12351 2031
imp 12352 89
all 12353
imp 12354 89
+ 2031 17
+ 12356 1
+ 2031 5
= 12357 12358
imp 12359 89
all 12360
imp 12361 89
imp 123 12362
imp 12355 12363
all 12364
+ 2054 1
= 12366 127
imp 12367 89
all 12368
imp 12369 89
+ 2054 17
+ 12371 1
= 12372 150
imp 12373 89
all 12374
imp 12375 89
imp 123 12376
imp 12370 12377
all 12378
all 12379
spec 159 163 1795
spec 12380 163 12381
spec 12365 51 12382
spec 12350 5 12383
spec 107 163 1795
mp 12338 12384 12385
mp 345 12386 1795
mp 12305 12334 12387
= 12331 10240
= 12296 1
imp 12390 12315
spec 125 12331 1795
spec 12391 10240 12392
= 1 10231
subst 12394 10240 10572 10722 10720
+ 2945 5
spec 10423 5 10424
= 12296 42
refl 12331
law 12399
subst 12398 163 2945 8947 12400
subst 12390 12396 10572 12397 12401
subst 12390 10572 10240 12395 12402
mp 12389 12393 12403
mp 12301 12388 12404
mp 12236 12295 12405
mp 12199 12230 12406
= 3045 142
imp 12408 89
all 12409
imp 12410 89
= 12204 472
imp 12412 89
all 12413
imp 12414 89
imp 136 12415
imp 12411 12416
= 6042 438
imp 12418 89
all 12419
imp 12420 89
* 1030 17
+ 12422 1
= 12423 439
imp 12424 89
all 12425
imp 12426 89
imp 123 12427
imp 12421 12428
all 12429
= 5181 127
imp 12431 89
all 12432
imp 12433 89
* 3118 17
+ 12435 1
= 12436 163
imp 12437 89
all 12438
imp 12439 89
imp 123 12440
imp 12434 12441
all 12442
all 12443
spec 172 277 1795
spec 12444 17 12445
spec 12430 5 12446
spec 12417 1 12447
mp 1153 12448 1795
mp 123 12449 1795
mp 12195 12407 12450
intro 12451
intro 12452
intro 12453
gen 12454
gen 12455
gen 12456
gen 12457
mp 1166 12190 12458
intro 12459
imp 219 89
spec 570 1 1795
spec 569 5 12462
mp 12461 12463 1795
mp 201 1795 12464
intro 12465
dne 12466
intro 12467
gen 12468
gen 12469
mp 1149 12460 12470
intro 12471
= 17 2594
imp 12473 89
imp 1830 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
= 127 2437
imp 12480 89
imp 3721 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
s 10773
= 7 12487
imp 12488 89
all 12489
imp 12490 89
* 1 12487
+ 12492 5
= 127 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12491 12498
imp 12499 89
imp 12500 89
all 12501
imp 4717 89
all 12503
imp 12504 89
all 12505
spec 1028 5 1795
spec 12506 1 12507
spec 1026 127 12508
= 142 2435
imp 12510 89
imp 3822 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
spec 12514 1 1795
= 142 934
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 932 12522
imp 12523 89
= 730 869
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 867 12529
imp 12530 89
= 730 1591
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 1590 12536
imp 12537 89
imp 12531 12538
imp 1800 12539
all 12540
all 12541
= 184 1805
imp 12543 89
all 12544
imp 12545 89
+ 1810 17
= 142 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12554 89
imp 12542 12555
imp 12556 89
imp 12557 89
imp 12524 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
spec 3719 17 1795
= 926 4786
imp 12565 89
all 12566
imp 12567 89
+ 4791 51
= 127 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12568 12574
imp 12575 89
* 949 142
s 12577
= 1090 12578
imp 12579 89
all 12580
imp 12581 89
* 1 12578
+ 12583 1088
= 438 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12582 12589
imp 12590 89
imp 1522 12591
imp 1086 12592
all 12593
all 12594
imp 12595 12501
imp 12596 89
imp 12597 89
imp 12576 12598
imp 12599 89
spec 12561 5 1795
mp 12576 1795 1795
= 594 3526
imp 12603 89
all 12604
imp 12605 89
* 4830 438
s 12607
= 1586 12608
imp 12609 89
all 12610
imp 12611 89
* 1 12608
+ 12613 1584
= 730 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12612 12619
imp 12620 89
imp 5544 12621
imp 12606 12622
* 949 730
s 12624
= 1835 12625
imp 12626 89
all 12627
imp 12628 89
* 1 12625
+ 12630 1833
= 1035 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12629 12636
imp 12637 89
imp 1379 12638
imp 3757 12639
all 12640
spec 12641 5 1795
spec 12623 1 12642
= 5772 3118
imp 12644 89
all 12645
imp 12646 89
imp 5792 3012
imp 6081 12648
spec 6296 730 6297
spec 12649 1030 12650
mp 1086 12651 1795
spec 117 730 1795
mp 12647 12652 12653
mp 3122 12643 12654
mp 1522 12655 1795
intro 12656
intro 12657
gen 12658
gen 12659
mp 12595 1795 12660
mp 12500 12661 1795
intro 12662
mp 12597 12602 12663
intro 12664
mp 12600 12601 12665
intro 12666
mp 12563 12564 12667
intro 12668
mp 3721 1795 12669
* 3126 17
s 12671
= 948 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 946
= 127 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
= 573 12672
imp 12686 89
all 12687
imp 12688 89
+ 12677 142
= 127 12690
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
imp 12689 12695
imp 12696 89
* 3534 127
s 12698
= 3045 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 438
= 142 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
= 7 12699
imp 12713 89
all 12714
imp 12715 89
+ 12704 5
= 142 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
imp 12724 1995
imp 12712 12725
* 3761 142
s 12727
= 184 12728
imp 12729 89
all 12730
imp 12731 89
* 1 12728
+ 12733 17
= 438 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12732 12739
imp 12740 89
= 7 12728
imp 12742 89
all 12743
imp 12744 89
+ 12733 5
= 438 12746
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 12745 12751
imp 12752 89
imp 12753 119
imp 12741 12754
all 12755
imp 5544 119
imp 5532 12757
all 12758
all 12759
= 1035 898
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 896 12765
imp 12766 89
= 1035 910
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 909 12772
imp 12773 89
imp 12774 119
imp 12767 12775
all 12776
all 12777
all 12778
spec 923 17 1795
spec 12779 5 12780
spec 12760 572 12781
spec 12756 127 12782
spec 12726 2437 12783
mp 12697 12784 1795
= 3045 574
imp 12786 89
all 12787
imp 12788 89
= 6042 1030
imp 12790 89
all 12791
imp 12792 89
* 1030 127
s 12794
= 7 12795
imp 12796 89
all 12797
imp 12798 89
* 1 12795
+ 12800 5
= 142 12801
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 12799 12806
imp 12807 89
= 1038 12699
imp 12809 89
all 12810
imp 12811 89
+ 12704 1036
= 142 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12812 12818
imp 12819 89
imp 12808 12820
imp 12793 12821
imp 3122 12592
all 12823
spec 12824 142 1795
spec 12822 1 12825
spec 107 572 1795
mp 12789 12826 12827
mp 12500 12828 1795
mp 12685 12785 12829
mp 12480 12670 12830
intro 12831
mp 12483 12517 12832
intro 12833
mp 12516 1795 12834
intro 12835
gen 12836
mp 12502 12509 12837
intro 12838
dne 12839
intro 12840
mp 1070 1795 1795
intro 12842
intro 12843
mp 1072 1795 12844
intro 12845
dne 12846
mp 1070 12841 12847
intro 12848
mp 1054 1795 1795
intro 12850
intro 12851
mp 1072 1795 12852
intro 12853
dne 12854
mp 1054 12849 12855
intro 12856
mp 1073 1795 1795
intro 12858
intro 12859
mp 1075 1795 12860
intro 12861
dne 12862
mp 1073 12857 12863
intro 12864
mp 1075 1795 5434
intro 12866
dne 12867
mp 941 12865 12868
intro 12869
mp 1076 12870 1795
mp 12486 1795 12871
intro 12872
gen 12873
mp 1078 1795 12874
intro 12875
dne 12876
mp 12479 1795 12877
intro 12878
gen 12879
mp 1081 1795 12880
intro 12881
dne 12882
intro 12883
gen 12884
gen 12885
gen 12886
mp 1145 12472 12887
intro 12888
imp 885 89
all 12890
+ 1331 5
= 12892 17
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 909 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
* 208 5
spec 294 12903 1795
spec 12902 17 12904
imp 917 89
all 12906
imp 12907 89
spec 12906 1 1795
= 12892 438
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 909 12914
imp 12915 89
imp 12916 917
* 1265 1
+ 12918 5
= 12919 730
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 4586 12924
imp 12925 89
imp 12926 4595
all 12927
= 878 1035
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 867 12933
imp 12934 89
= 1035 869
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 867 12940
imp 12941 89
imp 12935 12942
all 12943
all 12944
spec 1022 127 1795
spec 12945 17 12946
spec 12928 5 12947
spec 12917 1 12948
mp 885 12949 1795
mp 876 12909 12950
intro 12951
mp 12908 1795 12952
intro 12953
gen 12954
mp 12891 12905 12955
intro 12956
dne 12957
gen 12958
gen 12959
gen 12960
mp 1029 12889 12961
intro 12962
mp 867 1795 1795
intro 12964
intro 12965
mp 884 1795 12966
intro 12967
dne 12968
mp 867 1795 12969
mp 882 1795 1795
intro 12971
intro 12972
mp 884 1795 12973
intro 12974
dne 12975
spec 900 1 1795
= 438 1
+ 7009 17
= 12979 42
= 1331 897
spec 66 863 1795
spec 12981 1 12982
refl 878
law 12984
subst 12980 877 868 12983 12985
= 1 12979
subst 12987 878 142 1795 12985
subst 12978 878 869 12986 12988
mp 870 12977 12989
intro 12990
mp 902 1795 12991
intro 12992
gen 12993
mp 881 12976 12994
intro 12995
dne 12996
mp 873 12970 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
gen 13003
mp 1023 12963 13004
intro 13005
spec 1015 1 1795
spec 1014 51 13007
mp 781 13008 1795
spec 97 1 1795
mp 97 13009 13010
intro 13011
gen 13012
mp 1018 13006 13013
intro 13014
imp 339 89
imp 207 136
imp 411 13017
spec 1005 5 1795
spec 13018 1 13019
mp 434 13020 1795
mp 207 13021 1795
mp 123 2939 13022
spec 1005 1 1795
spec 1004 5 13024
mp 254 13025 1795
mp 13016 13026 1795
mp 219 13023 13027
mp 119 1795 13028
intro 13029
subst 340 5 0 1795 3206
subst 119 0 5 13031 1795
intro 13032
= 48 17
imp 13034 89
all 13035
imp 13036 89
spec 1011 5 1795
subst 373 1 0 1795 1795
mp 13037 13038 13039
mp 339 13033 13040
subst 3087 1 5 13041 3107
mp 119 1795 13042
intro 13043
mp 207 13030 13044
intro 13045
dne 13046
mp 119 1795 13047
intro 13048
subst 3087 1 0 1795 3107
subst 615 0 1 13050 1795
intro 13051
spec 1011 1 1795
subst 254 5 0 1795 1795
mp 1010 13053 13054
mp 206 13052 13055
mp 119 1795 13056
intro 13057
mp 13016 13049 13058
intro 13059
dne 13060
intro 13061
intro 13062
gen 13063
gen 13064
mp 1016 13015 13065
intro 13066
spec 49 1 1795
* 0 5
= 1 13069
refl 48
law 13071
subst 13070 48 5 1795 13072
subst 615 48 0 13068 13073
mp 339 1795 13074
intro 13075
gen 13076
mp 1009 1795 13077
intro 13078
dne 13079
intro 13080
gen 13081
mp 1012 13067 13082
intro 13083
+ 163 1
= 13085 17
imp 13086 89
all 13087
imp 13088 89
= 128 163
imp 13090 89
all 13091
imp 13092 89
= 143 161
imp 13094 89
all 13095
imp 13096 89
= 162 5
imp 13098 89
all 13099
imp 13100 89
imp 13101 1412
imp 13097 13102
spec 6026 70 6027
spec 13103 5 13104
= 143 472
imp 13106 89
all 13107
imp 13108 89
imp 269 13109
spec 1001 17 1795
spec 13110 1 13111
= 0 1
imp 13113 89
imp 13114 269
imp 112 13115
spec 225 0 1795
spec 13116 1 13117
mp 112 13118 9194
refl 0
law 13120
subst 206 0 1 1795 13121
mp 206 1795 13122
intro 13123
mp 13114 13119 13124
mp 269 13112 13125
mp 13093 13105 13126
= 163 1
imp 13128 13101
spec 125 70 1795
spec 13129 5 13130
mp 431 13131 1795
mp 13089 13127 13132
intro 13133
* 17 0
mul0 17
law 13136
= 163 321
refl 70
law 13139
subst 13138 1 0 1795 13140
subst 13128 13135 0 13137 13141
= 1 163
subst 13143 70 5 1795 13140
subst 615 70 0 13142 13144
mp 339 1795 13145
intro 13146
mp 207 13134 13147
mp 132 1795 13148
intro 13149
gen 13150
mp 433 1795 13151
intro 13152
dne 13153
intro 13154
intro 13155
gen 13156
gen 13157
mp 1006 13084 13158
intro 13159
+ 7613 1
= 13161 69
imp 13162 89
all 13163
imp 13164 89
= 25 7613
imp 13166 89
all 13167
imp 13168 89
= 128 8423
imp 13170 89
all 13171
imp 13172 89
+ 8423 1
= 13174 5
imp 13175 89
all 13176
imp 13177 89
imp 13178 136
imp 13173 13179
spec 7075 7610 7076
spec 13180 59 13181
= 5 7610
imp 615 136
spec 125 5 1795
spec 13184 7610 13185
= 1 7613
refl 7610
law 13188
subst 13187 7610 5 7636 13189
mp 13183 13186 13190
mp 13169 13182 13191
= 13174 163
imp 13193 89
all 13194
imp 13195 89
imp 269 13196
imp 2966 13197
= 162 472
imp 13199 89
all 13200
imp 13201 89
imp 123 13202
imp 7125 13203
all 13204
= 5745 127
imp 13206 89
all 13207
imp 13208 89
+ 1725 1
= 13210 163
imp 13211 89
all 13212
imp 13213 89
imp 123 13214
imp 13209 13215
all 13216
all 13217
spec 172 5 1795
spec 13218 5 13219
spec 13205 51 13220
spec 13198 1 13221
mp 6233 13222 6235
mp 269 13223 1795
mp 13165 13192 13224
intro 13225
gen 13226
gen 13227
mp 1002 13160 13228
intro 13229
= 5 51
= 17 51
= 573 4786
imp 13233 89
all 13234
imp 13235 89
+ 4791 142
= 127 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13236 13242
imp 13243 89
imp 4799 1981
imp 13244 13245
= 184 4748
imp 13247 89
all 13248
imp 13249 89
+ 4753 17
= 142 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13250 13256
imp 13257 89
= 7 4748
imp 13259 89
all 13260
imp 13261 89
+ 4753 5
= 142 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
imp 13270 119
imp 13258 13271
all 13272
= 730 898
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 896 13278
imp 13279 89
= 730 910
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 909 13285
imp 13286 89
imp 13287 119
imp 13280 13288
all 13289
all 13290
all 13291
spec 923 5 1795
spec 13292 1 13293
spec 921 0 13294
spec 13273 17 13295
spec 13246 51 13296
mp 980 13297 1795
mp 941 13298 1795
intro 13299
mp 980 1795 1795
intro 13301
intro 13302
mp 982 1795 13303
intro 13304
dne 13305
mp 980 13300 13306
intro 13307
mp 968 1795 1795
intro 13309
intro 13310
mp 982 1795 13311
intro 13312
dne 13313
mp 968 13308 13314
intro 13315
mp 983 1795 1795
intro 13317
intro 13318
mp 985 1795 13319
intro 13320
dne 13321
mp 983 13316 13322
intro 13323
mp 985 1795 5434
intro 13325
dne 13326
mp 941 13324 13327
intro 13328
mp 986 13329 1795
mp 13232 1795 13330
intro 13331
gen 13332
mp 988 1795 13333
intro 13334
dne 13335
mp 13231 1795 13336
intro 13337
gen 13338
mp 991 1795 13339
intro 13340
dne 13341
intro 13342
gen 13343
gen 13344
mp 995 13230 13345
intro 13346
+ 1331 17
= 13348 438
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 896 13353
imp 13354 89
+ 7186 127
= 13356 730
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 6990 13361
imp 13362 89
= 7 6353
imp 13364 89
all 13365
imp 13366 89
+ 7186 5
= 13368 730
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 13375 615
imp 13363 13376
+ 7198 17
= 13378 1035
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 6384 13383
imp 13384 89
= 7 6380
imp 13386 89
all 13387
imp 13388 89
+ 7198 5
= 13390 1035
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13389 13395
imp 13396 89
imp 13397 119
imp 13385 13398
all 13399
= 841 1087
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 840 13405
imp 13406 89
= 283 1087
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 281 13412
imp 13413 89
imp 13414 119
imp 13407 13415
all 13416
all 13417
spec 860 142 1795
spec 13418 862 13419
spec 13400 5 13420
spec 13377 1 13421
+ 6358 5
= 730 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13367 13428
imp 13429 89
imp 13430 13375
+ 7220 5
= 13432 1035
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 1370 13437
imp 13438 89
imp 1379 13439
all 13440
= 1087 869
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 867 13446
imp 13447 89
= 878 1087
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 867 13453
imp 13454 89
imp 13448 13455
all 13456
all 13457
spec 889 142 1795
spec 13458 127 13459
spec 13441 17 13460
spec 13431 5 13461
mp 905 13462 1795
mp 13355 13422 13463
spec 13431 1 13461
mp 917 13465 1795
mp 12916 13464 13466
intro 13467
intro 13468
gen 13469
gen 13470
gen 13471
gen 13472
gen 13473
mp 924 13347 13474
intro 13475
mp 875 1795 12966
intro 13477
dne 13478
mp 867 1795 13479
spec 13350 1 1795
= 12979 1
subst 13482 869 142 6931 12986
mp 879 13481 13483
intro 13484
mp 13352 1795 13485
intro 13486
gen 13487
mp 872 6921 13488
intro 13489
dne 13490
mp 882 13480 13491
intro 13492
intro 13493
gen 13494
gen 13495
gen 13496
gen 13497
mp 890 13476 13498
intro 13499
imp 584 89
all 13501
= 127 17
+ 579 17
= 580 13504
= 7562 6033
= 142 127
imp 13506 13507
= 7790 13
imp 13509 1994
all 13510
spec 46 127 1795
spec 13511 17 13512
spec 13508 579 13513
+ 10773 142
= 13515 1
= 730 1
+ 10305 127
+ 10773 127
= 13518 13519
= 594 574
imp 13521 89
all 13522
imp 13523 89
= 573 1030
imp 13525 89
all 13526
imp 13527 89
+ 1107 127
= 13529 730
+ 10305 142
= 13531 730
imp 13532 219
imp 13530 13533
imp 13528 13534
= 3045 3118
imp 13536 89
all 13537
imp 13538 89
+ 1804 142
= 13540 1035
* 1030 1
+ 13542 438
= 13543 1035
imp 13544 219
imp 13541 13545
imp 13539 13546
all 13547
= 6042 3526
imp 13549 89
all 13550
imp 13551 89
+ 3569 438
= 13553 1087
* 3118 1
+ 13555 17
= 13556 1087
imp 13557 219
imp 13554 13558
imp 13552 13559
all 13560
all 13561
= 573 3753
imp 13563 89
all 13564
imp 13565 89
+ 3796 127
= 13567 1498
* 3526 1
+ 13569 17
= 13570 1498
imp 13571 219
imp 13568 13572
imp 13566 13573
all 13574
all 13575
all 13576
= 580 1832
= 583 1832
imp 13579 219
imp 13578 13580
imp 578 13581
all 13582
all 13583
all 13584
all 13585
spec 592 438 1795
spec 13586 142 13587
spec 13577 17 13588
spec 13562 127 13589
spec 13548 1 13590
spec 13535 5 13591
mp 13524 13592 1795
mp 584 13593 1795
mp 581 13594 1795
mp 123 2939 13595
= 3045 1030
imp 13597 89
all 13598
imp 13599 89
= 13515 730
= 13518 730
imp 13602 1226
imp 13601 13603
imp 13600 13604
= 6042 3118
imp 13606 89
all 13607
imp 13608 89
+ 1804 438
= 13610 1035
+ 13542 142
= 13612 1035
imp 13613 219
imp 13611 13614
imp 13609 13615
all 13616
= 5181 3526
imp 13618 89
all 13619
imp 13620 89
+ 3569 730
= 13622 1087
imp 13623 13558
imp 13621 13624
all 13625
all 13626
spec 13577 127 13588
spec 13627 17 13628
spec 13617 5 13629
spec 13605 1 13630
mp 578 13631 1795
mp 581 13632 1795
mp 584 13633 1795
mp 219 13596 13634
subst 340 5 1 13635 3206
subst 3087 1 5 13636 3107
refl 13504
law 13638
subst 13520 5 1 13637 13639
= 1 13529
refl 583
law 13642
subst 13641 583 438 1795 13643
subst 13517 583 13504 13640 13644
subst 13516 438 13504 13645 1795
mp 13505 13514 13646
mp 13503 1795 13647
intro 13648
gen 13649
mp 13502 1795 13650
intro 13651
dne 13652
mp 37 1795 13653
intro 13654
gen 13655
mp 844 1795 13656
intro 13657
dne 13658
intro 13659
mp 852 1795 1795
intro 13661
intro 13662
mp 854 1795 13663
intro 13664
dne 13665
mp 852 13660 13666
intro 13667
mp 281 1795 1795
intro 13669
intro 13670
mp 854 1795 13671
intro 13672
dne 13673
mp 281 13668 13674
intro 13675
mp 855 13676 1795
intro 13677
mp 845 1795 1795
intro 13679
intro 13680
mp 847 1795 13681
intro 13682
dne 13683
mp 845 13678 13684
intro 13685
mp 840 1795 1795
intro 13687
intro 13688
mp 847 1795 13689
intro 13690
dne 13691
mp 840 13686 13692
intro 13693
mp 848 13694 1795
intro 13695
intro 13696
gen 13697
gen 13698
gen 13699
gen 13700
mp 861 13500 13701
intro 13702
imp 2861 434
imp 3295 13704
spec 705 1 1795
spec 704 127 13706
spec 13705 17 13707
mp 377 13708 1795
mp 499 13709 1795
mp 373 12141 13710
mp 254 13711 1795
intro 13712
intro 13713
gen 13714
intro 13715
intro 13716
gen 13717
gen 13718
gen 13719
mp 836 13703 13720
intro 13721
imp 758 254
imp 254 758
imp 13724 89
imp 13723 13725
= 59 2700
imp 13727 89
all 13728
imp 13729 89
imp 13730 373
imp 373 13730
imp 13732 89
imp 13731 13733
imp 13734 89
imp 3267 13735
= 59 161
imp 13737 89
all 13738
imp 13739 89
imp 13740 377
imp 377 13740
imp 13742 89
imp 13741 13743
imp 13744 89
imp 804 13745
all 13746
spec 816 5 1795
spec 13747 17 13748
spec 13736 1 13749
mp 820 13750 1795
mp 13723 1795 1795
intro 13752
intro 13753
mp 13726 13751 13754
intro 13755
dne 13756
subst 434 69 1704 2840 1795
mp 758 13757 13758
intro 13759
mp 821 1795 13760
spec 11814 17 11816
mp 254 13762 1795
subst 434 1704 69 2843 13763
intro 13764
mp 822 13761 13765
intro 13766
intro 13767
gen 13768
gen 13769
gen 13770
mp 829 13722 13771
intro 13772
= 59 163
imp 13774 89
all 13775
imp 13776 89
imp 373 781
imp 254 13778
all 13779
imp 13780 89
imp 777 13781
imp 13782 89
imp 13783 89
imp 97 13784
imp 13785 89
= 55 127
imp 13787 89
all 13788
imp 13789 89
imp 377 781
imp 373 13791
all 13792
imp 13793 89
imp 13790 13794
imp 13795 89
imp 13796 89
imp 777 13797
imp 13798 89
* 142 51
= 59 13800
imp 13801 89
all 13802
imp 13803 89
imp 3271 13804
imp 13740 13805
imp 13799 13806
= 55 142
imp 13808 89
all 13809
imp 13810 89
imp 512 781
imp 377 13812
all 13813
imp 13814 89
imp 13811 13815
imp 13816 89
imp 13817 89
imp 13790 13818
imp 13819 89
= 59 7613
imp 13821 89
all 13822
imp 13823 89
imp 753 13824
imp 758 13825
imp 13820 13826
all 13827
imp 734 377
imp 512 13829
all 13830
imp 13831 89
imp 725 13832
imp 13833 89
imp 13834 89
imp 729 13835
imp 13836 89
imp 748 758
imp 753 13838
imp 13837 13839
all 13840
all 13841
spec 765 1 1795
spec 764 5 13843
spec 13842 51 13844
spec 13828 17 13845
spec 13807 1 13846
spec 792 1 1795
spec 791 5 13848
mp 804 13849 1795
mp 13786 13847 13850
= 2943 70
spec 13775 17 1795
subst 13143 70 2943 2999 13140
mp 13852 13853 13854
intro 13855
mp 13777 13851 13856
mp 808 13857 1795
subst 434 7613 17 8426 13858
intro 13859
mp 809 1795 13860
= 70 142
imp 13862 89
all 13863
imp 13864 89
= 70 472
imp 13866 89
all 13867
imp 13868 89
imp 13865 13869
spec 799 17 11815
spec 13870 5 13871
mp 373 13872 1795
intro 13873
mp 810 13861 13874
intro 13875
intro 13876
gen 13877
gen 13878
gen 13879
mp 817 13773 13880
intro 13881
= 474 541
imp 13883 89
all 13884
imp 13885 89
* 127 64
= 13887 69
spec 13884 64 1795
* 142 1704
= 13890 1
* 321 5
* 472 17
= 13893 2943
refl 13892
law 13895
subst 13894 321 17 1795 13896
= 1 13893
spec 2428 5 2627
subst 13898 13892 13887 13899 13896
subst 13891 13892 69 13897 13900
mp 13888 13889 13901
intro 13902
mp 13886 1795 13903
intro 13904
gen 13905
mp 402 1795 13906
intro 13907
dne 13908
intro 13909
gen 13910
gen 13911
gen 13912
mp 801 13882 13913
intro 13914
spec 97 5 1795
mp 777 1795 13916
mp 97 1795 13010
spec 768 1 1795
spec 767 51 13919
mp 770 13920 12143
intro 13921
intro 13922
gen 13923
mp 784 13918 13924
intro 13925
mp 787 13917 13926
intro 13927
intro 13928
gen 13929
gen 13930
mp 793 13915 13931
intro 13932
spec 92 5 1795
subst 411 5 1 1795 13934
intro 13935
gen 13936
gen 13937
mp 769 13933 13938
intro 13939
= 59 2413
imp 13941 89
all 13942
imp 13943 89
= 59 1548
imp 13945 89
all 13946
imp 13947 89
* 142 1035
= 59 13949
imp 13950 89
all 13951
imp 13952 89
= 59 2596
imp 13954 89
all 13955
imp 13956 89
imp 13957 254
imp 13953 13958
all 13959
imp 13960 89
imp 13948 13961
imp 13962 89
imp 13963 89
imp 13944 13964
imp 13965 89
imp 13966 89
all 13967
* 438 1087
= 59 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 378
all 13974
imp 13975 89
imp 254 13976
imp 13977 89
imp 13978 89
imp 13953 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
spec 700 1992 1795
spec 13984 2945 13985
= 70 2700
imp 13987 89
all 13988
imp 13989 89
= 321 1548
imp 13991 89
all 13992
imp 13993 89
= 321 2413
imp 13995 89
all 13996
imp 13997 89
mp 13963 1795 1795
intro 13999
intro 14000
mp 13965 1795 14001
intro 14002
dne 14003
mp 13960 1795 1795
intro 14005
intro 14006
mp 13962 14004 14007
intro 14008
dne 14009
spec 13959 17 14010
= 744 744
spec 13996 438 1795
refl 744
law 14014
mp 14012 14013 14015
intro 14016
mp 13998 14011 14017
= 749 749
spec 13992 142 1795
refl 749
law 14021
mp 14019 14020 14022
intro 14023
mp 13994 14018 14024
= 321 2408
imp 14026 89
all 14027
imp 14028 89
= 70 2408
imp 14030 89
all 14031
imp 14032 89
imp 411 1173
imp 499 14034
= 441 17
imp 14036 89
all 14037
imp 14038 89
imp 434 2861
imp 14039 14040
all 14041
spec 705 17 1795
spec 14042 5 14043
spec 14035 2700 14044
= 321 2596
imp 14046 89
all 14047
imp 14048 89
= 321 13949
imp 14050 89
all 14051
imp 14052 89
= 59 4556
imp 14054 89
all 14055
imp 14056 89
imp 14057 373
imp 13973 14058
= 70 2596
imp 14060 89
all 14061
imp 14062 89
all 14059
imp 14064 89
imp 14063 14065
= 70 13949
imp 14067 89
all 14068
imp 14069 89
imp 14066 89
imp 14071 89
imp 14070 14072
mp 14071 1795 1795
intro 14074
intro 14075
mp 14073 1795 14076
intro 14077
dne 14078
mp 14064 1795 1795
intro 14080
intro 14081
mp 14066 14079 14082
intro 14083
dne 14084
spec 14059 17 14085
mp 14053 14086 1795
mp 14049 14087 1795
mp 403 14045 14088
= 59 2487
imp 14090 89
all 14091
imp 14092 89
= 2503 439
imp 14094 89
all 14095
imp 14096 89
imp 434 14097
= 2540 2058
imp 14099 89
all 14100
imp 14101 89
imp 434 14102
all 14103
spec 714 127 1795
spec 14104 1 14105
spec 14098 142 14106
imp 1932 734
imp 1942 14108
= 441 730
imp 14110 89
all 14111
imp 14112 89
all 14109
imp 14114 89
imp 14113 14115
imp 2035 89
all 14117
imp 14118 89
imp 14116 89
imp 14120 89
imp 14119 14121
mp 14120 1795 1795
intro 14123
intro 14124
mp 14122 1795 14125
intro 14126
dne 14127
mp 14114 1795 1795
intro 14129
intro 14130
mp 14116 14128 14131
intro 14132
dne 14133
spec 14109 1 14134
= 2426 13949
imp 14136 89
all 14137
imp 14138 89
imp 652 89
= 142 0
imp 14141 89
imp 14097 434
imp 14142 14143
= 438 0
imp 14145 89
imp 14102 434
imp 14146 14147
all 14148
spec 720 127 1795
spec 14149 1 14150
spec 14144 730 14151
mp 14140 14152 1795
subst 2884 321 5 1795 2312
mp 14070 1795 1795
intro 14155
intro 14156
mp 14073 1795 14157
intro 14158
dne 14159
subst 13973 5 321 14154 14160
mp 14139 14153 14161
mp 1932 14135 14162
= 2426 2596
imp 14164 89
all 14165
imp 14166 89
spec 14144 438 14151
mp 14140 14168 1795
mp 14063 1795 1795
intro 14170
intro 14171
mp 14066 14079 14172
intro 14173
dne 14174
subst 14057 5 321 14154 14175
mp 14167 14169 14176
mp 734 14163 14177
mp 512 14107 14178
subst 14093 321 5 1795 14179
mp 14033 14089 14180
mp 14029 1795 14181
intro 14182
gen 14183
mp 410 14025 14184
intro 14185
dne 14186
mp 13990 1795 14187
intro 14188
gen 14189
mp 13968 13986 14190
intro 14191
dne 14192
mp 758 1795 14193
intro 14194
= 1134 0
spec 49 17 1795
subst 14196 0 5 13031 14197
subst 2997 1704 0 14198 3003
spec 102 1 1795
subst 434 0 1704 14199 14200
mp 758 1795 14201
intro 14202
mp 13016 14195 14203
intro 14204
dne 14205
intro 14206
intro 14207
intro 14208
gen 14209
gen 14210
gen 14211
gen 14212
gen 14213
mp 766 13940 14214
intro 14215
spec 401 1 1795
= 142 208
imp 14218 89
all 14219
spec 213 127 1795
mp 14140 14221 1795
= 163 17
* 163 208
= 14224 235
* 161 208
* 127 208
= 14226 14227
= 161 127
imp 14228 14229
* 1723 208
= 14231 236
= 1723 5
imp 14232 14233
all 14234
spec 244 163 1795
spec 14235 17 14236
spec 14230 1 14237
= 10454 321
= 2433 1
* 599 5
* 2344 17
= 14242 1
subst 14243 161 749 2440 1795
= 1 14242
* 2408 17
= 14246 1
* 127 1992
= 2416 1
* 2945 142
spec 10444 142 10445
* 163 142
= 2433 2437
refl 14252
law 14254
subst 14253 163 2945 8947 14255
= 1 2433
spec 10456 142 10457
subst 14257 14252 14248 14258 14255
subst 14249 14252 14250 14256 14259
subst 14249 14250 8239 14251 14260
* 127 472
* 142 1725
= 14263 474
refl 14262
law 14265
subst 14264 472 1992 2481 14266
spec 2704 5 2705
subst 14247 14262 14248 14267 14268
subst 14247 14248 8239 14261 14269
= 14242 2943
refl 14241
law 14272
subst 14271 599 2700 2710 14273
subst 14243 9673 8239 14270 14274
subst 14245 14241 8239 14275 14273
subst 14240 14250 8239 14251 14256
subst 14240 8239 14241 14276 14277
subst 14240 14241 749 14244 14278
subst 14239 142 208 1795 14279
mp 14225 14238 14280
mp 14223 1795 14281
intro 14282
gen 14283
mp 14220 14222 14284
intro 14285
dne 14286
mp 431 14217 14287
intro 14288
mp 403 1795 14289
intro 14290
gen 14291
mp 710 1795 14292
intro 14293
dne 14294
intro 14295
intro 14296
gen 14297
gen 14298
gen 14299
mp 721 14216 14300
intro 14301
= 8925 161
imp 14303 89
all 14304
imp 14305 89
spec 14304 1 1795
= 14241 1
* 142 163
= 14309 474
refl 9927
law 14311
subst 14310 70 5 1795 14312
= 1 14309
= 14309 1
* 127 2943
* 142 2945
= 14317 1
* 1 541
* 5 599
= 14320 59
refl 14319
law 14322
subst 14321 541 754 2918 14323
* 1134 17
spec 2607 17 2609
* 321 17
* 472 127
= 14328 1134
refl 14327
law 14330
subst 14329 321 1134 2617 14331
= 1 14328
spec 2428 17 2627
subst 14333 14327 14316 14334 14331
subst 14318 14327 14325 14332 14335
subst 14318 14325 14319 14326 14336
subst 14318 14319 2564 14324 14337
subst 14310 70 2943 2999 14312
subst 14315 14316 2564 14338 14339
subst 14314 9927 2564 14340 14312
= 9673 1
* 17 1134
= 14248 1
* 2943 127
spec 9635 127 9636
* 70 127
= 14252 2594
refl 14347
law 14349
subst 14348 70 2943 2999 14350
= 1 14252
spec 2466 127 9645
subst 14352 14347 14343 14353 14350
subst 14344 14347 14345 14351 14354
subst 14344 14345 2564 14346 14355
= 14262 321
refl 9653
law 14358
subst 14357 321 1134 2617 14359
spec 8465 1 8466
subst 14342 9653 14343 14360 14361
subst 14342 14343 2564 14356 14362
= 14241 64
refl 707
law 14365
subst 14364 541 754 2918 14366
subst 14308 8548 2564 14363 14367
subst 14308 2564 9927 14341 14368
subst 14308 9927 163 14313 14369
mp 708 14307 14370
intro 14371
mp 14306 1795 14372
intro 14373
gen 14374
mp 433 1795 14375
intro 14376
dne 14377
intro 14378
gen 14379
gen 14380
gen 14381
mp 715 14302 14382
intro 14383
= 474 17
imp 14385 89
all 14386
imp 14387 89
= 441 127
imp 14389 89
all 14390
imp 14391 89
= 2427 17
spec 14390 59 1795
* 438 69
= 14395 1
* 1725 5
= 14397 1
= 14397 64
refl 2426
law 14400
subst 14399 472 127 1795 14401
subst 14398 321 17 1795 14402
= 1 14397
spec 2505 1 2506
subst 14404 2426 2427 14405 14401
subst 14396 2426 17 14403 14406
mp 14393 14394 14407
intro 14408
mp 14392 1795 14409
intro 14410
gen 14411
mp 402 1795 14412
intro 14413
dne 14414
mp 14388 1795 14415
intro 14416
gen 14417
mp 402 1795 14418
intro 14419
dne 14420
intro 14421
intro 14422
gen 14423
gen 14424
gen 14425
mp 706 14384 14426
intro 14427
imp 512 378
all 14429
imp 14430 89
imp 254 14431
imp 14432 89
imp 14433 89
imp 377 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 2966 14439
imp 7062 695
all 14441
spec 698 5 1795
spec 14442 5 14443
spec 14440 1 14444
mp 6233 14445 6235
gen 14446
gen 14447
mp 701 14428 14448
intro 14449
= 25 277
imp 14451 89
all 14452
imp 14453 89
imp 14454 695
all 14455
all 14456
imp 698 14457
all 14458
= 25 0
imp 14460 89
all 14461
imp 14462 89
imp 14463 695
all 14464
all 14465
ind 698
imp 373 255
all 14468
imp 14469 89
imp 92 14470
imp 14471 89
imp 14472 89
imp 254 14473
imp 14474 89
spec 693 1 1795
= 70 17
imp 14477 89
all 14478
imp 14479 89
imp 373 373
imp 254 14481
all 14482
imp 14483 89
imp 14480 14484
imp 14485 89
imp 14486 89
imp 434 14487
imp 14488 89
spec 249 5 1795
mp 14463 14490 1795
subst 340 5 0 14491 3206
spec 263 1 1795
subst 14489 0 5 14492 14493
mp 14475 14476 14494
intro 14495
intro 14496
gen 14497
gen 14498
mp 14466 14467 14499
imp 314 3087
= 322 17
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 299 14506
imp 14507 89
imp 320 14508
imp 14509 89
imp 14501 14510
imp 14511 89
imp 14512 89
all 14513
spec 365 1 1795
spec 364 5 14515
imp 682 89
all 14517
imp 14518 89
imp 529 89
all 14520
imp 6501 695
imp 6635 695
all 14523
spec 14524 1 1795
spec 14522 17 14525
spec 367 127 9409
= 128 572
imp 14528 89
all 14529
imp 14530 89
spec 10097 277 10098
mp 14509 1795 1795
intro 14533
intro 14534
mp 14511 1795 14535
intro 14536
dne 14537
= 0 17
imp 14539 89
= 2 127
imp 14541 89
all 14542
imp 14543 89
spec 13116 17 13117
spec 112 17 1795
mp 14544 14545 14546
subst 206 0 17 1795 13121
mp 314 1795 14548
intro 14549
mp 14540 14547 14550
mp 320 14538 14551
mp 299 1795 1795
intro 14553
intro 14554
mp 14507 14552 14555
intro 14556
dne 14557
mp 299 14532 14558
mp 14531 14559 1795
mp 9212 14527 14560
mp 1260 14526 14561
imp 734 513
all 14563
imp 14564 89
imp 377 14565
imp 14566 89
imp 14567 89
imp 512 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
spec 14571 1 1795
= 17 127
imp 14141 14575
+ 441 127
= 14577 142
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 598 14582
imp 14583 89
imp 1722 14584
imp 14585 89
imp 14576 14586
imp 14587 89
imp 734 254
imp 377 14589
all 14590
imp 14591 89
imp 512 14592
imp 14593 89
imp 14594 89
imp 373 14595
imp 14596 89
imp 14597 14570
imp 14588 14598
= 5 142
imp 14145 14600
+ 2007 17
= 14602 438
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 1459 14607
imp 14608 89
imp 1718 14609
imp 14610 89
imp 14601 14611
imp 14612 89
imp 1932 254
imp 373 14614
all 14615
imp 14616 89
imp 734 14617
imp 14618 89
imp 14619 89
imp 254 14620
imp 14621 89
imp 1932 14589
all 14623
imp 14624 89
imp 512 14625
imp 14626 89
imp 14627 89
imp 734 14628
imp 14629 89
imp 14622 14630
imp 14613 14631
all 14632
= 730 0
imp 14634 653
+ 2087 17
= 14636 127
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 1086 14641
imp 14642 89
imp 2030 14643
imp 14644 89
imp 14635 14645
imp 14646 89
imp 1942 254
imp 373 14648
all 14649
imp 14650 89
imp 1932 14651
imp 14652 89
imp 14653 89
imp 254 14654
imp 14655 89
imp 1942 387
all 14657
imp 14658 89
imp 373 14659
imp 14660 89
imp 14661 89
imp 1932 14662
imp 14663 89
imp 14656 14664
imp 14647 14665
all 14666
all 14667
spec 687 127 1795
spec 14668 17 14669
spec 14633 5 14670
spec 14599 1 14671
mp 674 14672 1795
mp 529 14673 1795
mp 682 14574 14674
intro 14675
mp 14573 1795 14676
intro 14677
gen 14678
mp 14521 14562 14679
intro 14680
dne 14681
mp 14519 1795 14682
intro 14683
gen 14684
mp 14514 14516 14685
intro 14686
dne 14687
mp 695 1795 14688
intro 14689
subst 14489 0 5 13031 14493
mp 14475 14476 14691
intro 14692
mp 695 1795 14693
intro 14694
mp 13016 14690 14695
intro 14696
dne 14697
intro 14698
gen 14699
gen 14700
intro 14701
gen 14702
mp 14459 14500 14703
mp 699 14450 14704
intro 14705
imp 512 14589
all 14707
imp 14708 89
imp 512 14709
imp 14710 89
imp 14711 89
imp 377 14712
imp 14713 89
imp 14714 14570
imp 734 378
all 14716
imp 14717 89
imp 254 14718
imp 14719 89
imp 14720 89
imp 512 14721
imp 14722 89
imp 373 14589
all 14724
imp 14725 89
imp 512 14726
imp 14727 89
imp 14728 89
imp 254 14729
imp 14730 89
imp 14723 14731
all 14732
spec 398 17 1795
spec 14733 127 14734
spec 14715 1 14735
+ 142 441
= 450 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
+ 142 2058
+ 438 2007
= 14745 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14597 14714
imp 14753 14754
+ 438 2085
+ 127 2087
= 14756 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 512 14614
all 14765
imp 14766 89
imp 734 14767
imp 14768 89
imp 14769 89
imp 377 14770
imp 14771 89
imp 14772 14622
imp 14764 14773
all 14774
+ 142 2114
+ 127 2116
= 14776 14777
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 377 14648
all 14785
imp 14786 89
imp 1932 14787
imp 14788 89
imp 14789 89
imp 373 14790
imp 14791 89
imp 14792 14656
imp 14784 14793
all 14794
all 14795
spec 534 127 1795
spec 14796 5 14797
spec 14775 17 14798
spec 14755 1 14799
imp 14141 315
+ 441 5
= 14802 142
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 608 14807
imp 14808 89
imp 1722 14809
imp 14810 89
imp 14801 14811
imp 14812 89
+ 17 2058
= 14814 14746
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14813 14821
imp 339 3934
= 350 438
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 349 14828
imp 14829 89
imp 345 14830
imp 14831 89
imp 14823 14832
imp 14833 89
+ 730 321
= 422 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14834 14842
all 14843
spec 650 17 1795
spec 14844 127 14845
spec 14822 5 14846
mp 674 14847 1795
mp 14744 14800 14848
mp 529 14849 1795
mp 521 14736 14850
intro 14851
intro 14852
gen 14853
gen 14854
gen 14855
gen 14856
mp 688 14706 14857
intro 14858
imp 314 206
= 13085 142
imp 14861 89
imp 540 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 320 14867
imp 14868 89
imp 14860 14869
imp 14870 89
imp 14871 89
all 14872
= 300 438
imp 14874 89
imp 299 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 345 14880
imp 14881 89
imp 559 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
spec 567 17 1795
spec 14887 5 14888
+ 438 474
= 473 14890
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
spec 14895 1 1795
+ 5 70
+ 127 13135
= 14899 14900
spec 642 0 1795
= 422 1
+ 163 17
= 14904 1
* 127 0
+ 142 14906
= 1 14907
= 14907 1
= 14907 143
refl 14900
law 14911
subst 14910 13135 0 13137 14912
subst 14909 8580 127 8584 14913
subst 14908 14900 127 14914 14912
= 5 127
imp 314 14916
+ 321 17
= 14918 142
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 1515 14923
imp 14924 89
imp 320 14925
imp 14926 89
imp 14917 14927
imp 14928 89
imp 652 339
= 162 438
imp 14931 89
imp 608 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 658 14937
imp 14938 89
imp 14930 14939
imp 14940 89
imp 652 3934
+ 474 5
= 14943 438
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 540 14948
imp 14949 89
imp 658 14950
imp 14951 89
imp 14942 14952
imp 14953 89
imp 14954 14861
imp 14941 14955
imp 14141 339
= 13210 730
imp 14958 89
imp 7359 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 1722 14964
imp 14965 89
imp 14957 14966
imp 14967 89
imp 14141 6928
= 14802 730
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 608 14974
imp 14975 89
imp 1722 14976
imp 14977 89
imp 14969 14978
imp 14979 89
imp 14980 610
imp 14968 14981
all 14982
= 542 1035
imp 14984 89
imp 540 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 320 14990
imp 14991 89
imp 536 14992
imp 14993 89
imp 314 6835
= 322 1035
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 299 15000
imp 15001 89
imp 320 15002
imp 15003 89
imp 14995 15004
imp 15005 89
= 300 730
imp 15006 15007
imp 14994 15008
all 15009
all 15010
spec 638 127 1795
spec 15011 17 15012
spec 14983 1 15013
spec 14956 5 15014
mp 14871 15015 1795
mp 14929 15016 1795
subst 14905 127 14900 14915 15017
+ 2943 5
= 1 14904
= 14904 42
refl 350
law 15022
subst 15021 70 2943 2999 15023
subst 15020 350 15019 15024 15023
+ 5 2943
spec 6932 2943 6933
= 422 25
refl 14899
law 15029
subst 15028 70 2943 2999 15030
subst 14903 15026 15019 15027 15031
subst 14903 15019 350 15025 15032
subst 14903 350 14900 15018 15033
mp 14901 14902 15034
intro 15035
mp 644 14898 15036
intro 15037
mp 14897 1795 15038
intro 15039
gen 15040
mp 14873 14889 15041
intro 15042
dne 15043
intro 15044
gen 15045
gen 15046
gen 15047
mp 651 14859 15048
intro 15049
imp 652 314
+ 599 1
= 15052 438
imp 15053 89
imp 608 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 658 15059
imp 15060 89
imp 15051 15061
imp 15062 89
imp 14954 546
imp 15063 15064
imp 658 15065
imp 14980 613
imp 14968 15067
imp 1722 15068
all 15069
imp 15007 89
imp 299 15071
imp 15072 89
imp 15006 15073
imp 14994 15074
imp 320 15075
all 15076
all 15077
spec 632 127 1795
spec 15078 17 15079
spec 15070 5 15080
spec 15066 1 15081
mp 320 15082 14551
mp 553 15083 1795
mp 333 15084 1795
mp 301 1795 1795
intro 15086
intro 15087
mp 303 15085 15088
intro 15089
dne 15090
mp 301 1795 15091
intro 15092
= 1319 1
mp 316 1795 1795
intro 15095
intro 15096
mp 332 1795 15097
intro 15098
dne 15099
mp 314 15100 1795
spec 3 1 1795
= 1319 13
spec 49 5 1795
= 541 2943
subst 15105 17 0 1795 2842
subst 2883 13069 0 15104 15106
refl 300
law 15108
subst 15103 69 0 15107 15109
subst 15094 2 1 15102 15110
subst 15094 1 127 15101 15111
mp 301 1795 15112
intro 15113
mp 716 15093 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
gen 15120
gen 15121
gen 15122
mp 639 15050 15123
intro 15124
mp 550 1795 1795
intro 15126
intro 15127
mp 552 1795 15128
intro 15129
dne 15130
mp 320 15131 1795
= 1319 142
imp 15133 89
imp 662 15134
imp 15135 89
= 663 438
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 662 15141
imp 15142 89
imp 598 15138
imp 15144 89
+ 2344 1
= 15146 730
imp 15147 89
imp 7359 15148
imp 15149 89
imp 653 89
imp 1981 15151
+ 599 5
= 15153 438
imp 15154 89
imp 1364 15155
imp 15156 89
= 594 730
imp 15158 89
all 15159
imp 15160 89
+ 2344 17
= 15162 730
imp 15163 89
imp 15161 15164
imp 15165 89
+ 439 1
= 15167 730
imp 15168 89
imp 7359 15169
imp 15170 89
= 142 5
imp 15172 616
imp 15173 89
imp 15171 15174
imp 15166 15175
= 573 1035
imp 15177 89
all 15178
imp 15179 89
+ 2348 127
= 15181 1035
imp 15182 89
imp 15180 15183
imp 15184 89
= 7 1035
imp 15186 89
all 15187
imp 15188 89
+ 2058 1
= 15190 1035
imp 15191 89
imp 15189 15192
imp 15193 89
imp 1994 1982
imp 15195 89
imp 15194 15196
imp 15185 15197
all 15198
+ 2353 17
= 15200 1087
imp 15201 89
imp 6081 15202
imp 15203 89
= 7 1087
imp 15205 89
all 15206
imp 15207 89
+ 2085 1
= 15209 1087
imp 15210 89
imp 15208 15211
imp 15212 89
imp 15213 2011
imp 15204 15214
all 15215
all 15216
* 1087 127
+ 15218 17
= 15219 1498
imp 15220 89
imp 4886 15221
imp 15222 89
= 7 1498
imp 15224 89
all 15225
imp 15226 89
+ 2114 1
= 15228 1498
imp 15229 89
imp 15227 15230
imp 15231 89
imp 15232 618
imp 15223 15233
all 15234
all 15235
all 15236
= 600 1832
imp 15238 89
imp 598 15239
imp 15240 89
= 609 1832
imp 15242 89
imp 608 15243
imp 15244 89
imp 15245 618
imp 15241 15246
all 15247
all 15248
all 15249
all 15250
spec 625 438 1795
spec 15251 142 15252
spec 15237 127 15253
spec 15217 5 15254
spec 15199 1 15255
spec 15176 17 15256
mp 15157 15257 1795
mp 15145 15258 1795
mp 653 1795 1795
intro 15260
intro 15261
mp 15152 15259 15262
intro 15263
dne 15264
subst 15150 5 17 15265 1795
intro 15266
mp 598 1795 1795
mp 15137 15268 1795
intro 15269
mp 15145 15267 15270
mp 604 1795 15271
intro 15272
gen 15273
mp 15139 1795 15274
intro 15275
dne 15276
intro 15277
mp 15140 1795 1795
intro 15279
intro 15280
mp 15142 1795 15281
intro 15282
dne 15283
mp 15140 15278 15284
intro 15285
mp 662 1795 1795
intro 15287
intro 15288
mp 15142 1795 15289
intro 15290
dne 15291
mp 662 15286 15292
intro 15293
imp 652 14600
imp 658 15143
imp 15296 89
imp 15295 15297
mp 15296 1795 1795
intro 15299
intro 15300
mp 15298 1795 15301
intro 15302
dne 15303
mp 658 15304 1795
mp 15143 15294 15305
intro 15306
mp 543 1795 1795
intro 15308
intro 15309
mp 545 1795 15310
intro 15311
dne 15312
mp 543 15307 15313
intro 15314
mp 540 1795 1795
intro 15316
intro 15317
mp 545 1795 15318
intro 15319
dne 15320
mp 540 15315 15321
intro 15322
mp 546 15323 1795
mp 15136 1795 15324
intro 15325
gen 15326
mp 548 15132 15327
intro 15328
dne 15329
intro 15330
intro 15331
intro 15332
gen 15333
gen 15334
gen 15335
gen 15336
mp 633 15125 15337
intro 15338
= 438 208
imp 15340 89
all 15341
spec 270 142 1795
imp 6293 269
imp 7133 15344
spec 11734 183 11735
spec 15345 142 15346
imp 112 275
spec 190 0 1795
spec 15348 17 15349
mp 14544 15350 14546
mp 7129 15347 15351
intro 15268
intro 15353
mp 603 1795 15354
intro 15355
dne 15356
mp 598 15352 15357
mp 1722 15343 15358
imp 614 89
imp 1980 15360
imp 15361 89
= 573 6
imp 15363 89
all 15364
imp 15365 89
* 208 142
+ 15367 127
= 15368 730
imp 15369 89
imp 15366 15370
imp 15371 89
* 208 17
+ 15373 5
= 15374 730
imp 15375 89
imp 188 15376
imp 15377 89
imp 5917 12978
imp 5761 15379
spec 229 142 1795
spec 15380 17 15381
= 594 183
imp 15383 89
all 15384
imp 15385 89
+ 9172 17
= 15387 1035
+ 58 142
= 15389 1035
imp 15390 1260
imp 15388 15391
imp 15386 15392
= 573 277
imp 15394 89
all 15395
imp 15396 89
+ 10387 127
= 15398 1087
+ 10905 438
= 15400 1087
imp 15401 219
imp 15399 15402
imp 15397 15403
all 15404
= 3045 572
imp 15406 89
all 15407
imp 15408 89
+ 10240 142
= 15410 1498
= 841 1498
imp 15412 219
imp 15411 15413
imp 15409 15414
all 15415
all 15416
= 580 1898
= 583 1898
imp 15419 219
imp 15418 15420
imp 578 15421
all 15422
all 15423
all 15424
all 15425
spec 592 730 1795
spec 15426 1 15427
spec 13585 5 15428
spec 15417 127 15429
spec 15405 17 15430
spec 15393 142 15431
mp 188 15432 1795
mp 15375 15433 1795
mp 15369 15434 1795
mp 13209 15382 15435
= 3045 183
imp 15437 89
all 15438
imp 15439 89
+ 6951 142
= 15441 1035
+ 58 17
= 15443 1035
imp 15444 5917
imp 15442 15445
imp 15440 15446
= 6042 277
imp 15448 89
all 15449
imp 15450 89
+ 10387 438
= 15452 1087
+ 10905 127
= 15454 1087
imp 15455 219
imp 15453 15456
imp 15451 15457
all 15458
= 5181 572
imp 15460 89
all 15461
imp 15462 89
+ 10240 730
= 15464 1498
imp 15465 15413
imp 15463 15466
all 15467
all 15468
spec 13585 127 15428
spec 15469 5 15470
spec 15459 142 15471
spec 15447 17 15472
mp 15366 15473 1795
mp 15369 15474 1795
mp 15375 15475 1795
mp 7066 15436 15476
mp 1980 1795 15477
+ 15367 5
= 15368 15479
= 7562 42
imp 15481 1980
spec 13511 5 13512
spec 15482 15367 15483
= 15441 1
= 15387 15443
subst 6928 142 17 15477 6930
refl 15374
law 15488
subst 15486 17 142 15487 15489
= 1 15387
subst 15491 15374 730 1795 15489
subst 5222 15374 15479 15490 15492
subst 15485 730 15479 15493 1795
mp 15480 15484 15494
mp 614 15478 15495
intro 15496
intro 15497
mp 15375 1795 1795
intro 15499
intro 15500
mp 15377 1795 15501
intro 15502
dne 15503
mp 15375 15498 15504
intro 15505
mp 188 1795 1795
intro 15507
intro 15508
mp 15377 1795 15509
intro 15510
dne 15511
mp 188 15506 15512
intro 15513
+ 1134 17
= 15515 1035
imp 15516 89
imp 3012 15517
imp 15518 89
subst 15519 438 208 1795 1795
mp 15378 15514 15520
intro 15521
mp 15369 1795 1795
intro 15523
intro 15524
mp 15371 1795 15525
intro 15526
dne 15527
mp 15369 15522 15528
intro 15529
mp 15366 1795 1795
intro 15531
intro 15532
mp 15371 1795 15533
intro 15534
dne 15535
mp 15366 15530 15536
intro 15537
= 3045 5
imp 15539 89
all 15540
imp 15541 89
+ 2437 142
= 15543 1035
imp 15544 89
imp 15542 15545
imp 15546 89
subst 15547 438 208 1795 1795
mp 15372 15538 15548
mp 15362 1795 15549
intro 15550
gen 15551
mp 15342 15359 15552
intro 15553
dne 15554
intro 15555
intro 15556
gen 15557
gen 15558
gen 15559
gen 15560
gen 15561
gen 15562
mp 626 15339 15563
intro 15564
s 13515
+ 15566 1
= 15567 13515
imp 15568 89
all 15569
imp 15570 89
spec 196 580 1795
+ 13529 1
= 15573 13515
imp 15574 89
all 15575
imp 15576 89
= 15567 13529
imp 15578 89
all 15579
imp 15580 89
+ 12794 438
s 15582
+ 15583 1
+ 12422 142
= 15584 15585
imp 15586 89
all 15587
imp 15588 89
+ 15585 1
= 15590 5
imp 15591 89
all 15592
imp 15593 89
= 15584 5
imp 15595 89
all 15596
imp 15597 89
imp 15594 15598
imp 15589 15599
* 3118 142
+ 15601 730
s 15602
+ 15603 1
= 15604 17
imp 15605 89
all 15606
imp 15607 89
= 15604 5
imp 15609 89
all 15610
imp 15611 89
imp 123 15612
imp 15608 15613
all 15614
s 580
spec 140 15616 1795
spec 15615 583 15617
spec 15600 580 15618
+ 10773 574
+ 15620 1
= 15621 13529
imp 15622 89
all 15623
imp 15624 89
= 15567 15620
imp 15626 89
all 15627
imp 15628 89
+ 12794 1030
= 15584 15630
imp 15631 89
all 15632
imp 15633 89
+ 15630 1
= 15635 5
imp 15636 89
all 15637
imp 15638 89
imp 15639 15598
imp 15634 15640
+ 579 572
spec 15615 15642 15617
spec 15641 583 15643
+ 10773 572
+ 15645 1
= 15646 15620
imp 15647 89
all 15648
imp 15649 89
= 15567 15645
imp 15651 89
all 15652
imp 15653 89
+ 12794 574
= 15584 15655
imp 15656 89
all 15657
imp 15658 89
+ 15655 1
= 15660 5
imp 15661 89
all 15662
imp 15663 89
imp 15664 15598
imp 15659 15665
+ 579 277
spec 15615 15667 15617
spec 15666 15642 15668
= 15616 15667
= 15566 1
imp 15671 15598
spec 125 15616 1795
spec 15672 15667 15673
= 1 15645
addS 579 127
law 15676
refl 15667
law 15678
subst 15675 15667 15616 15677 15679
mp 15670 15674 15680
mp 15654 15669 15681
+ 10773 1
= 15683 10773
imp 15684 89
all 15685
imp 15686 89
+ 12794 1
= 15688 12794
imp 15689 89
all 15690
imp 15691 89
+ 12794 5
= 15660 15693
imp 15694 89
all 15695
imp 15696 89
imp 15542 15697
imp 15692 15698
+ 15601 1
= 15700 15601
imp 15701 89
all 15702
imp 15703 89
+ 15601 17
+ 15705 1
+ 15601 5
= 15706 15707
imp 15708 89
all 15709
imp 15710 89
imp 123 15711
imp 15704 15712
all 15713
+ 5295 1
= 15715 127
imp 15716 89
all 15717
imp 15718 89
+ 5295 17
+ 15720 1
= 15721 150
imp 15722 89
all 15723
imp 15724 89
imp 123 15725
imp 15719 15726
all 15727
all 15728
spec 159 579 1795
spec 15729 579 15730
spec 15714 277 15731
spec 15699 572 15732
spec 107 579 1795
mp 15687 15733 15734
mp 578 15735 1795
mp 15650 15682 15736
mp 15629 15644 15737
+ 1107 1
= 15739 13529
imp 15740 89
all 15741
imp 15742 89
= 15621 1107
imp 15744 89
all 15745
imp 15746 89
= 15635 12422
imp 15748 89
all 15749
imp 15750 89
= 12423 5
imp 15752 89
all 15753
imp 15754 89
imp 15755 15639
imp 15751 15756
+ 15601 3118
+ 15758 1
= 15759 17
imp 15760 89
all 15761
imp 15762 89
= 15759 5
imp 15764 89
all 15765
imp 15766 89
imp 123 15767
imp 15763 15768
all 15769
spec 140 15642 1795
spec 15770 582 15771
spec 15757 583 15772
* 574 183
+ 15774 1
= 15775 1107
imp 15776 89
all 15777
imp 15778 89
= 15621 15774
imp 15780 89
all 15781
imp 15782 89
* 1030 277
= 15635 15784
imp 15785 89
all 15786
imp 15787 89
+ 15784 1
= 15789 5
imp 15790 89
all 15791
imp 15792 89
imp 15793 15639
imp 15788 15794
* 572 6
spec 15770 15796 15771
spec 15795 582 15797
= 15642 15796
= 15620 1
imp 15800 15639
spec 125 15642 1795
spec 15801 15796 15802
= 1 15774
mulS 572 5
law 15805
refl 15796
law 15807
subst 15804 15796 15642 15806 15808
mp 15799 15803 15809
mp 15783 15798 15810
= 15789 1804
imp 15812 89
all 15813
imp 15814 89
imp 3012 15815
imp 12793 15816
= 5181 3118
imp 15818 89
all 15819
imp 15820 89
= 12436 3569
imp 15822 89
all 15823
imp 15824 89
imp 123 15825
imp 15821 15826
all 15827
= 5194 127
imp 15829 89
all 15830
imp 15831 89
* 3526 17
+ 15833 1
= 15834 163
imp 15835 89
all 15836
imp 15837 89
imp 123 15838
imp 15832 15839
all 15840
all 15841
spec 172 572 1795
spec 15842 572 15843
spec 15828 6 15844
spec 15817 1 15845
mp 12789 15846 12827
mp 201 15847 1795
mp 15779 15811 15848
mp 15747 15773 15849
= 583 583
spec 15741 17 1795
mp 15851 15852 13643
intro 15853
mp 15743 15850 15854
mp 15625 15738 15855
mp 15581 15619 15856
= 583 580
= 13529 1
imp 15859 15594
spec 125 583 1795
spec 15860 580 15861
= 1 13515
refl 580
law 15864
subst 15863 580 438 1795 15865
subst 15859 438 580 15866 1795
mp 15858 15862 15867
mp 15577 15857 15868
mp 15571 15572 15869
intro 15870
mp 201 15871 12464
intro 15872
dne 15873
intro 15874
intro 15875
intro 15876
gen 15877
gen 15878
gen 15879
gen 15880
gen 15881
gen 15882
mp 593 15565 15883
intro 15884
imp 3087 89
spec 224 5 9407
imp 1230 1226
spec 221 5 1795
spec 15888 1 15889
mp 215 15890 1795
mp 219 15887 15891
spec 13184 1 13185
subst 3087 1 5 1795 3107
mp 119 15893 15894
mp 123 1795 15895
intro 15896
mp 15886 15892 15897
intro 15898
gen 15899
gen 15900
mp 571 15885 15901
intro 15902
= 300 142
imp 15904 89
imp 299 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 269 15913
spec 312 5 1795
spec 15914 1 15915
mp 269 15916 13125
imp 14873 89
imp 652 206
imp 613 89
all 15920
imp 15921 89
imp 658 15922
imp 15923 89
imp 15919 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
spec 15927 5 1795
imp 546 15063
imp 613 14968
all 15932
imp 15073 14994
all 15934
all 15935
spec 557 127 1795
spec 15936 17 15937
spec 15933 5 15938
spec 15931 1 15939
mp 304 15940 1795
mp 553 15930 15941
intro 15942
mp 15929 1795 15943
intro 15944
gen 15945
mp 306 1795 15946
intro 15947
dne 15948
mp 15918 1795 15949
intro 15950
gen 15951
mp 309 15917 15952
intro 15953
dne 15954
mp 566 1795 15955
intro 15956
= 0 0
imp 206 15958
* 5 0
+ 15960 1
= 15961 17
imp 15962 89
imp 349 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 269 15968
imp 15969 89
imp 15959 15970
imp 15971 89
spec 564 0 1795
intro 13121
mp 15959 1795 15974
imp 269 13114
spec 204 0 1795
spec 15976 1 15977
mp 269 15978 1795
mp 13113 15979 13050
intro 15980
dne 15981
intro 15982
mp 15969 15975 15983
intro 15984
mp 15972 15973 15985
intro 15986
mp 566 1795 15987
intro 15988
mp 207 15957 15989
intro 15990
dne 15991
gen 15992
gen 15993
mp 568 15903 15994
intro 15995
spec 15976 17 15977
imp 201 269
imp 11797 15998
spec 11734 208 11735
spec 15999 17 16000
spec 15348 1 15349
mp 112 16002 9194
mp 275 16001 16003
mp 303 1795 14555
intro 16005
dne 16006
mp 299 16004 16007
mp 320 15997 16008
subst 315 17 0 1795 2299
mp 14539 16009 16010
intro 16011
dne 16012
intro 16013
mp 536 1795 16014
spec 547 1 1795
mp 304 16016 1795
intro 16017
intro 16018
mp 550 16015 16019
intro 16020
intro 16021
gen 16022
gen 16023
gen 16024
gen 16025
mp 558 15996 16026
intro 16027
+ 127 69
+ 0 70
= 16029 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
spec 436 1 1795
spec 435 5 16038
+ 142 69
= 16040 16030
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
+ 142 70
= 16029 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
+ 142 163
+ 438 321
= 16056 16057
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
+ 438 163
+ 17 321
= 16065 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
= 16056 16066
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16073 16080
imp 16064 16081
+ 438 472
= 16083 484
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
= 16083 475
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 482 16097
imp 16090 16098
all 16099
spec 470 1 1795
spec 469 5 16101
spec 16100 17 16102
spec 16082 0 16103
+ 127 70
= 16040 16105
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
= 422 16057
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16073 16119
spec 494 1 1795
spec 493 17 16121
spec 16120 5 16122
+ 438 2058
+ 17 2007
= 16124 16125
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16132 16073
imp 3295 16133
= 321 730
imp 16135 89
all 16136
imp 16137 89
+ 127 2085
+ 17 2087
= 16139 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 16147 482
imp 16138 16148
all 16149
spec 504 1 1795
spec 503 127 16151
spec 16150 17 16152
spec 16134 5 16153
mp 518 1795 1795
intro 16155
intro 16156
mp 520 1795 16157
intro 16158
dne 16159
mp 377 1795 1795
intro 16161
intro 16162
mp 517 16160 16163
intro 16164
dne 16165
mp 377 16154 16166
mp 449 16167 1795
mp 16112 16123 16168
mp 16055 16104 16169
spec 507 1 1795
spec 506 17 16171
mp 373 1795 1795
intro 16173
intro 16174
mp 520 1795 16175
intro 16176
dne 16177
mp 373 16172 16178
mp 16047 16170 16179
mp 16037 16039 16180
mp 254 1795 16181
mp 377 1795 16166
imp 734 373
imp 512 16184
all 16185
imp 16186 89
imp 3295 16187
imp 16188 89
imp 16189 89
imp 13865 16190
mp 16189 1795 1795
intro 16192
intro 16193
mp 16191 1795 16194
intro 16195
dne 16196
mp 16186 1795 1795
intro 16198
intro 16199
mp 16188 16197 16200
intro 16201
dne 16202
spec 16185 1 16203
+ 438 69
= 16205 16030
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
spec 435 127 16038
= 16205 16048
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
+ 730 163
= 16221 16057
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
= 16221 16066
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16073 16235
imp 16228 16236
+ 1035 472
= 16238 484
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
= 16238 475
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 482 16252
imp 16245 16253
all 16254
spec 469 127 16101
spec 16255 17 16256
spec 16237 0 16257
+ 438 70
= 16040 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
spec 16120 127 16122
= 70 730
imp 16268 89
all 16269
imp 16270 89
= 14756 16140
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 16073
imp 16271 16279
= 321 1035
imp 16281 89
all 16282
imp 16283 89
+ 127 2114
+ 17 2116
= 16285 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 482
imp 16284 16294
all 16295
spec 503 142 16151
spec 16296 17 16297
spec 16280 127 16298
mp 512 16299 1795
+ 142 2007
= 16124 16301
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
+ 730 2085
= 16309 16140
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
+ 17 2085
+ 730 2087
= 16317 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 16316 16325
+ 17 2114
= 16327 14777
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16293 16334
all 16335
spec 494 142 1795
spec 16336 127 16337
spec 16326 17 16338
mp 16308 16339 1795
mp 14753 16300 16340
mp 16266 16267 16341
mp 16220 16258 16342
mp 373 16172 1795
mp 16047 16343 16344
mp 16212 16213 16345
mp 377 16204 16346
mp 512 16347 1795
intro 16348
intro 16349
gen 16350
mp 523 16183 16351
intro 16352
mp 526 16182 16353
intro 16354
intro 16355
intro 16356
gen 16357
gen 16358
gen 16359
gen 16360
mp 535 16028 16361
intro 16362
+ 0 474
= 473 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
+ 17 14906
= 16372 423
imp 16373 89
all 16374
imp 16375 89
spec 16369 0 1795
+ 5 13135
= 16378 16030
spec 16374 1 1795
= 16372 1
+ 0 163
= 1 16382
= 16382 1
+ 0 2943
spec 3 2943 1795
= 16382 2
refl 16030
law 16388
subst 16387 70 2943 2999 16389
subst 16384 16385 2943 16386 16390
subst 16383 16030 2943 16391 16389
subst 13128 2943 16030 16392 2999
subst 615 70 16030 16393 13144
= 16372 25
refl 16378
law 16396
subst 16395 13135 0 13137 16397
subst 16381 10130 5 10136 16398
subst 16381 5 16030 16394 16399
mp 16379 16380 16400
intro 16401
mp 16376 16377 16402
intro 16403
mp 16371 1795 16404
intro 16405
gen 16406
mp 433 1795 16407
intro 16408
dne 16409
intro 16410
gen 16411
gen 16412
mp 508 16363 16413
intro 16414
+ 127 2007
= 14745 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
+ 142 2087
= 14756 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
+ 730 2114
+ 438 2116
= 16432 16433
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
* 1035 541
+ 438 16441
= 16442 16424
imp 16443 89
all 16444
imp 16445 89
spec 16438 69 1795
* 730 69
+ 142 16448
+ 127 2541
= 16449 16450
spec 16444 70 1795
= 16442 1
* 2532 5
+ 142 16454
* 1035 127
* 16456 17
+ 438 16457
= 16458 1
+ 438 2532
= 16460 1
= 14745 1
+ 127 2540
* 16456 5
+ 142 16464
= 16465 1
* 1 2525
+ 16467 127
* 1035 163
+ 142 16469
= 1 16470
= 16470 1
+ 127 16467
spec 8014 16467 8015
= 16470 143
= 16469 1
* 730 2943
* 1035 2945
= 16478 1
* 1 2532
* 5 16456
= 16481 59
spec 3956 17 3957
refl 16480
law 16484
subst 16482 2532 2525 16483 16485
* 2435 17
spec 4006 17 4007
* 2007 17
* 2085 127
= 16490 1134
refl 16489
law 16492
subst 16491 2007 2435 4012 16493
= 1 16490
spec 2545 17 4022
subst 16495 16489 16477 16496 16493
subst 16479 16489 16487 16494 16497
subst 16479 16487 16480 16488 16498
subst 16479 16480 16467 16486 16499
= 16469 2087
refl 2541
law 16502
subst 16501 70 2943 2999 16503
subst 16476 16477 16467 16500 16504
refl 16450
law 16506
subst 16475 2541 16467 16505 16507
subst 16472 16473 16468 16474 16508
subst 16471 16450 16468 16509 16507
= 16465 143
= 16464 1
* 4483 5
= 16513 1
* 17 2435
* 127 1036
= 16516 1
* 2943 730
spec 9635 730 9636
* 70 730
* 163 1035
= 16521 3648
refl 16520
law 16523
subst 16522 70 2943 2999 16524
= 1 16521
spec 2466 730 9645
subst 16526 16520 16515 16527 16524
subst 16517 16520 16518 16525 16528
subst 16517 16518 16467 16519 16529
* 127 2085
= 16531 321
refl 2527
law 16533
subst 16532 2007 2435 4012 16534
* 4483 1
* 127 2087
= 16536 16537
spec 2429 730 2430
spec 16538 1 16539
subst 16514 2527 16515 16535 16540
subst 16514 16515 16467 16530 16541
= 16464 64
refl 2540
law 16544
subst 16543 2532 2525 16483 16545
subst 16512 2526 16467 16542 16546
refl 16463
law 16548
subst 16511 2540 16467 16547 16549
subst 16466 16473 16468 16474 16550
subst 16466 16468 16450 16510 16551
+ 142 64
= 14745 16553
= 1 16456
refl 2532
law 16556
subst 16555 2532 438 1795 16557
refl 442
law 16559
subst 16554 438 2532 16558 16560
subst 16462 16463 16450 16552 16561
subst 16461 442 16450 16562 1795
+ 438 2943
= 16458 16564
refl 16455
law 16566
subst 16565 2532 438 1795 16567
subst 16459 440 16450 16563 16568
* 5 2525
+ 16570 142
= 1 16458
+ 142 16570
spec 7791 16570 7792
= 16458 5745
= 16457 1
* 2525 5
* 4483 17
= 16578 1
* 17 946
* 127 3938
= 16581 1
* 1704 730
spec 9654 730 9655
* 69 730
* 541 1035
= 16586 3648
refl 16585
law 16588
subst 16587 69 1704 2840 16589
= 1 16586
spec 9928 730 9929
subst 16591 16585 16580 16592 16589
subst 16582 16585 16583 16590 16593
subst 16582 16583 16570 16584 16594
* 17 2058
* 1035 17
* 127 16597
= 16598 321
spec 3956 5 3957
refl 16596
law 16601
subst 16599 2058 946 16600 16602
spec 16538 5 16539
subst 16579 16596 16580 16603 16604
subst 16579 16580 16570 16595 16605
= 16457 2943
refl 16454
law 16608
subst 16607 2532 2525 16483 16609
subst 16576 16577 16570 16606 16610
subst 16575 16454 16570 16611 16567
subst 16459 16573 16571 16574 16612
subst 16572 16455 16571 16613 16567
= 16442 5745
= 16441 1
* 730 1704
* 1035 754
= 16618 1
* 5 2532
* 17 16456
= 16621 70
refl 16620
law 16623
subst 16622 2532 2525 16483 16624
* 946 17
spec 4032 17 4033
* 2058 17
* 16597 127
= 16629 1134
refl 16628
law 16631
subst 16630 2058 946 16600 16632
= 1 16629
* 16597 1
* 1035 70
= 16635 16636
spec 4020 5 4021
spec 16637 17 16638
subst 16634 16628 16617 16639 16632
subst 16619 16628 16626 16633 16640
subst 16619 16626 16620 16627 16641
subst 16619 16620 16570 16625 16642
= 16441 2087
refl 16448
law 16645
subst 16644 69 1704 2840 16646
subst 16616 16617 16570 16643 16647
refl 16449
law 16649
subst 16615 16448 16570 16648 16650
subst 16453 16573 16571 16574 16651
subst 16453 16571 16455 16614 16652
subst 16453 16455 16450 16569 16653
mp 16451 16452 16654
intro 16655
mp 16446 16447 16656
intro 16657
mp 16440 1795 16658
intro 16659
gen 16660
mp 445 1795 16661
intro 16662
dne 16663
mp 16431 1795 16664
intro 16665
gen 16666
mp 448 1795 16667
intro 16668
dne 16669
mp 16423 1795 16670
intro 16671
gen 16672
mp 498 1795 16673
intro 16674
dne 16675
intro 16676
intro 16677
gen 16678
gen 16679
gen 16680
gen 16681
mp 505 16415 16682
intro 16683
spec 14751 1 1795
= 475 473
spec 14739 5 1795
+ 142 1725
= 1 16688
refl 473
law 16690
subst 16689 473 475 1795 16691
mp 16686 16687 16692
intro 16693
mp 14741 16685 16694
intro 16695
mp 14753 1795 16696
intro 16697
gen 16698
mp 478 1795 16699
intro 16700
dne 16701
mp 14744 1795 16702
intro 16703
gen 16704
mp 481 1795 16705
intro 16706
dne 16707
intro 16708
gen 16709
gen 16710
gen 16711
mp 495 16684 16712
intro 16713
= 16124 16416
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
= 16309 16424
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
+ 1035 2114
= 16729 16433
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
* 1498 5
+ 1087 16737
* 1498 1
+ 730 16739
= 16738 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
* 1087 148
+ 1035 16748
= 16749 16433
imp 16750 89
all 16751
imp 16752 89
spec 16745 150 1795
* 1035 150
+ 730 16755
* 1035 25
+ 142 16757
= 16756 16758
spec 16751 25 1795
= 16749 1
+ 730 16456
+ 16762 2085
* 1087 142
+ 1035 16764
+ 16765 2083
= 16766 1
+ 438 16597
+ 16768 2085
+ 730 15218
+ 16770 2083
= 16771 1
+ 14756 16597
+ 730 2083
+ 16774 15218
= 16775 1
+ 16424 16597
+ 438 2114
+ 16778 15218
= 16779 1
+ 3938 142
+ 3648 16781
* 1087 150
+ 438 16783
= 1 16784
= 16784 1
+ 3648 3938
+ 142 16787
* 127 1087
+ 1088 16789
+ 438 16790
= 16791 1
+ 142 3938
+ 3648 16793
+ 438 16789
+ 1088 16795
+ 1088 1
= 16796 16797
spec 7791 3938 7792
refl 16794
law 16800
subst 16798 16793 16781 16799 16801
+ 438 16797
+ 1088 5745
= 16803 16804
+ 730 8
+ 5 5757
= 16806 16807
all 16808
spec 34 142 1795
spec 16809 3648 16810
spec 16805 3938 16811
subst 16792 16794 16782 16802 16812
= 16784 5745
= 16783 1
* 1035 42
+ 5 127
* 1087 16817
= 16818 1
+ 2087 16597
+ 2114 15218
= 16821 1
+ 3648 16597
+ 1088 15218
= 16824 16797
= 2116 4868
spec 66 1035 1795
spec 16826 17 16827
refl 16823
law 16829
subst 16825 16597 3938 16828 16830
+ 1 15218
= 16821 16832
spec 16826 1 16827
refl 16820
law 16835
subst 16833 2087 3648 16834 16836
subst 16822 16823 16787 16831 16837
* 1087 8
+ 2114 2116
= 16839 16840
* 1498 8
+ 16737 16739
= 16842 16843
all 16844
spec 74 1035 1795
spec 16845 1 16846
spec 16841 17 16847
subst 16819 16820 16787 16838 16848
= 16783 2116
spec 6034 1 6035
refl 16757
law 16852
subst 16850 25 42 16851 16853
subst 16815 16816 16787 16849 16854
refl 16758
law 16856
subst 16814 16757 16787 16855 16857
subst 16786 16788 16782 16813 16858
subst 16785 16758 16782 16859 16857
+ 3648 142
+ 16861 3938
+ 1088 438
+ 16863 16789
= 16864 1
+ 16863 1
= 16866 16804
* 17 1498
+ 16868 5
+ 16869 1
+ 16868 8
= 16870 16871
all 16872
spec 23 3648 1795
spec 16873 142 16874
spec 16867 3938 16875
subst 16865 16794 16782 16802 16876
+ 16861 16597
+ 16863 15218
= 16879 16866
refl 16878
law 16881
subst 16880 16597 3938 16828 16882
= 16779 16832
= 16778 1
+ 142 3648
spec 7791 3648 7792
= 16778 5745
refl 16424
law 16889
subst 16888 2087 3648 16834 16890
subst 16885 16886 16861 16887 16891
refl 16777
law 16893
subst 16884 16424 16861 16892 16894
subst 16780 16878 16862 16883 16895
subst 16780 16862 16782 16877 16896
subst 16780 16782 16758 16860 16897
= 16775 16832
refl 16773
law 16900
subst 16899 14756 16424 1795 16901
subst 16776 16777 16758 16898 16902
+ 3938 438
+ 1036 16904
= 1 16775
+ 1036 438
+ 16907 3938
* 17 1087
+ 16909 730
+ 16910 16789
= 16911 1
+ 438 3938
+ 1036 16913
+ 730 16789
+ 16909 16915
+ 16909 1
= 16916 16917
spec 7721 3938 7722
refl 16914
law 16920
subst 16918 16913 16904 16919 16921
+ 16910 1
+ 16909 5757
= 16923 16924
* 127 1498
+ 16926 5
+ 16927 1
+ 16926 8
= 16928 16929
all 16930
spec 23 1036 1795
spec 16931 438 16932
spec 16925 3938 16933
subst 16912 16914 16905 16922 16934
+ 16907 16597
+ 16910 15218
= 16937 16923
refl 16936
law 16939
subst 16938 16597 3938 16828 16940
= 16774 1
+ 438 1036
spec 7721 1036 7722
= 16774 5757
spec 16826 5 16827
refl 14756
law 16947
subst 16945 2085 1036 16946 16948
subst 16942 16943 16907 16944 16949
subst 16899 14756 16907 16950 16901
subst 16776 16936 16908 16941 16951
subst 16776 16908 16905 16935 16952
subst 16906 16773 16905 16953 16901
+ 16904 1036
+ 16789 730
+ 16956 16909
= 16957 1
+ 3938 16907
+ 16789 16917
+ 16789 1
+ 16909 16961
= 16960 16962
* 142 1498
+ 16964 8
+ 16964 1
+ 5 16966
= 16965 16967
all 16968
spec 34 3938 1795
spec 16969 1036 16970
spec 16963 438 16971
+ 3938 16943
+ 730 16909
+ 16789 16974
= 16975 16961
refl 16973
law 16977
subst 16976 16943 16907 16944 16978
+ 16956 1
+ 16789 5757
= 16980 16981
+ 16964 5
+ 16983 1
= 16984 16965
all 16985
spec 23 3938 1795
spec 16986 438 16987
spec 16982 1036 16988
subst 16958 16973 16959 16979 16989
subst 16958 16959 16905 16972 16990
+ 16904 2085
+ 16956 2083
= 16993 16980
refl 16992
law 16995
subst 16994 2085 1036 16946 16996
+ 1 2083
= 16771 16998
= 16770 1
= 16770 5757
refl 16768
law 17002
subst 17001 16597 3938 16828 17003
subst 17000 16913 16904 16919 17004
refl 16769
law 17006
subst 16999 16768 16904 17005 17007
subst 16772 16992 16955 16997 17008
subst 16772 16955 16905 16991 17009
subst 16772 16905 16773 16954 17010
subst 16772 16773 16758 16903 17011
= 16766 16998
refl 16763
law 17014
subst 17013 16762 16768 1795 17015
subst 16767 16769 16758 17012 17016
+ 4483 730
+ 1036 17018
= 1 16766
+ 17018 1036
* 142 1087
+ 17022 1035
+ 17023 16909
= 17024 1
+ 1036 730
+ 4483 17026
+ 17022 16917
+ 17022 1
+ 16909 17029
= 17028 17030
* 438 1498
+ 17032 8
+ 17032 1
+ 5 17034
= 17033 17035
all 17036
spec 34 4483 1795
spec 17037 1036 17038
spec 17031 730 17039
+ 730 1036
+ 4483 17041
+ 1035 16909
+ 17022 17043
= 17044 17029
+ 1 1035
= 5772 17046
spec 15 730 1795
spec 17047 1036 17048
refl 17042
law 17050
subst 17045 17041 17026 17049 17051
+ 17023 1
+ 17022 5772
= 17053 17054
+ 17032 5
+ 17056 1
= 17057 17033
all 17058
spec 23 4483 1795
spec 17059 730 17060
spec 17055 1036 17061
subst 17025 17042 17027 17052 17062
subst 17025 17027 17019 17040 17063
+ 17018 2085
+ 17023 2083
= 17066 17053
refl 17065
law 17068
subst 17067 2085 1036 16946 17069
= 16765 1
+ 730 4483
spec 17047 4483 17048
= 16765 5772
spec 16826 127 16827
refl 16762
law 17076
subst 17074 16456 4483 17075 17077
subst 17071 17072 17018 17073 17078
subst 17013 16762 17018 17079 17015
subst 16767 17065 17021 17070 17080
subst 16767 17021 17019 17064 17081
subst 17020 16763 17019 17082 17015
+ 1036 4483
+ 730 17084
+ 16909 17022
+ 1035 17086
= 17087 1
+ 1036 17072
+ 1035 17022
+ 16909 17090
= 17091 16917
refl 17089
law 17093
subst 17092 17072 17018 17073 17094
+ 1035 16917
+ 16909 5772
= 17096 17097
+ 1087 8
+ 5 5788
= 17099 17100
all 17101
spec 34 730 1795
spec 17102 1036 17103
spec 17098 4483 17104
subst 17088 17089 17019 17095 17105
= 16749 5772
= 16748 1
* 1035 16817
+ 17 142
* 1087 17110
= 17111 1
+ 2085 16456
+ 2083 16764
= 17114 1
+ 1036 16456
+ 16909 16764
= 17117 16917
refl 17116
law 17119
subst 17118 16456 4483 17075 17120
+ 1 16764
= 17114 17122
refl 17113
law 17124
subst 17123 2085 1036 16946 17125
subst 17115 17116 17084 17121 17126
* 1087 25
+ 2083 2116
= 17128 17129
spec 16845 5 16846
spec 17130 127 17131
subst 17112 17113 17084 17127 17132
= 16748 2116
spec 8014 5 8015
refl 16755
law 17136
subst 17134 150 16817 17135 17137
subst 17108 17109 17084 17133 17138
refl 16756
law 17140
subst 17107 16755 17084 17139 17141
subst 16761 17085 17019 17106 17142
subst 16761 17019 16763 17083 17143
subst 16761 16763 16758 17017 17144
mp 16759 16760 17145
intro 17146
mp 16753 16754 17147
intro 17148
mp 16747 1795 17149
intro 17150
gen 17151
mp 16427 1795 17152
intro 17153
dne 17154
mp 16736 1795 17155
intro 17156
gen 17157
mp 16430 1795 17158
intro 17159
dne 17160
mp 16728 1795 17161
intro 17162
gen 17163
mp 445 1795 17164
intro 17165
dne 17166
mp 16721 1795 17167
intro 17168
gen 17169
mp 448 1795 17170
intro 17171
dne 17172
intro 17173
intro 17174
gen 17175
gen 17176
gen 17177
gen 17178
mp 471 16714 17179
intro 17180
+ 127 161
= 474 17182
imp 17183 89
all 17184
imp 17185 89
= 474 161
imp 17187 89
all 17188
imp 17189 89
= 441 5835
imp 17191 89
all 17192
imp 17193 89
= 441 142
imp 17195 89
all 17196
imp 17197 89
imp 17194 17198
imp 2861 17199
= 2007 18
imp 17201 89
all 17202
imp 17203 89
= 2007 17
imp 17205 89
all 17206
imp 17207 89
imp 17204 17208
imp 2871 17209
all 17210
spec 420 127 1795
spec 17211 17 17212
spec 17200 163 17213
= 163 163
spec 17188 5 1795
refl 163
law 17217
mp 17215 17216 17218
intro 17219
mp 17190 17214 17220
= 321 422
spec 17184 1 1795
= 1 17182
refl 422
law 17225
subst 17224 422 423 1795 17226
+ 0 472
= 1 17228
= 17228 1
+ 0 1134
spec 3 1134 1795
= 17228 2
refl 423
law 17234
subst 17233 321 1134 2617 17235
subst 17230 17231 1134 17232 17236
subst 17229 423 1134 17237 17235
subst 2291 1134 423 17238 2617
subst 2291 423 422 17227 17239
mp 17222 17223 17240
intro 17241
mp 17186 17221 17242
mp 499 1795 17243
intro 17244
gen 17245
mp 426 1795 17246
intro 17247
dne 17248
mp 403 1795 17249
intro 17250
gen 17251
mp 429 1795 17252
intro 17253
dne 17254
intro 17255
gen 17256
gen 17257
mp 437 17181 17258
intro 17259
= 321 7568
imp 17261 89
all 17262
imp 17263 89
= 474 18
imp 17265 89
all 17266
imp 17267 89
imp 17268 1173
imp 14388 17269
= 441 18
imp 17271 89
all 17272
imp 17273 89
imp 17274 2861
imp 14039 17275
all 17276
spec 415 17 1795
spec 17277 1 17278
spec 17270 5 17279
mp 411 17280 1795
subst 1173 8 13 7826 1795
mp 17264 17281 17282
intro 17283
intro 17284
gen 17285
gen 17286
gen 17287
mp 421 17260 17288
intro 17289
+ 127 17
= 474 17291
imp 17292 89
all 17293
+ 142 127
+ 17295 1
= 17296 142
imp 17297 89
all 17298
imp 17299 89
spec 102 142 1795
subst 2871 0 17 16010 17301
intro 17302
= 128 0
imp 17304 89
all 17305
imp 17306 89
spec 249 17 1795
+ 127 142
+ 17309 1
+ 0 142
= 17310 17311
imp 17312 89
all 17313
imp 17314 89
+ 0 5
= 8303 17316
imp 17317 89
all 17318
imp 17319 89
= 143 0
imp 17321 89
all 17322
imp 17323 89
imp 17320 17324
+ 1336 1
= 17326 18
imp 17327 89
all 17328
imp 17329 89
imp 17330 6023
all 17331
spec 181 17 1795
spec 17332 0 17333
spec 17325 127 17334
= 17296 17311
imp 17336 89
all 17337
imp 17338 89
= 17310 17295
imp 17340 89
all 17341
imp 17342 89
+ 142 438
+ 17344 1
+ 438 142
= 17345 17346
imp 17347 89
all 17348
imp 17349 89
+ 17346 1
= 17351 5
imp 17352 89
all 17353
imp 17354 89
= 17345 5
imp 17356 89
all 17357
imp 17358 89
imp 17355 17359
imp 17350 17360
+ 0 127
+ 438 730
+ 17363 1
= 17364 17
imp 17365 89
all 17366
imp 17367 89
= 17364 5
imp 17369 89
all 17370
imp 17371 89
imp 123 17372
imp 17368 17373
all 17374
+ 17 127
spec 140 17376 1795
spec 17375 17291 17377
spec 17361 17362 17378
= 17376 17291
= 17309 1
imp 17381 17359
spec 125 17376 1795
spec 17382 17291 17383
= 1 17295
spec 8014 17 8015
refl 17291
law 17387
subst 17385 17291 17376 17386 17388
mp 17380 17384 17389
mp 17343 17379 17390
= 143 17311
imp 17392 89
all 17393
imp 17394 89
= 17351 438
imp 17396 89
all 17397
imp 17398 89
imp 5749 17355
imp 17399 17400
+ 730 438
+ 17402 1
= 17403 17
imp 17404 89
all 17405
imp 17406 89
= 17403 5
imp 17408 89
all 17409
imp 17410 89
imp 123 17411
imp 17407 17412
all 17413
spec 140 17291 1795
spec 17414 127 17415
spec 17401 17362 17416
mp 17300 17417 1795
= 127 17362
spec 7112 17362 7113
= 1 17311
spec 3 127 1795
refl 17362
law 17423
subst 17421 17362 127 17422 17424
mp 17419 17420 17425
mp 17395 17418 17426
mp 17339 17391 17427
mp 17315 17335 17428
mp 17307 17308 17429
mp 314 17303 17430
intro 17431
= 15167 142
imp 17433 89
all 17434
imp 17435 89
= 17296 439
imp 17437 89
all 17438
imp 17439 89
= 17351 2532
imp 17441 89
all 17442
imp 17443 89
+ 2532 1
= 17445 5
imp 17446 89
all 17447
imp 17448 89
imp 17449 17355
imp 17444 17450
spec 17414 474 17415
spec 17451 127 17452
= 17291 474
= 17295 1
imp 17455 17355
spec 125 17291 1795
spec 17456 474 17457
= 1 439
refl 474
law 17460
subst 17459 474 17291 1795 17461
mp 17454 17458 17462
mp 17440 17453 17463
= 13210 142
imp 17465 89
all 17466
imp 17467 89
= 15167 1725
imp 17469 89
all 17470
imp 17471 89
= 17445 2033
imp 17473 89
all 17474
imp 17475 89
+ 2033 1
= 17477 5
imp 17478 89
all 17479
imp 17480 89
imp 17481 17449
imp 17476 17482
+ 16456 1
= 17484 17
imp 17485 89
all 17486
imp 17487 89
= 17484 5
imp 17489 89
all 17490
imp 17491 89
imp 123 17492
imp 17488 17493
all 17494
spec 140 474 1795
spec 17495 472 17496
spec 17483 127 17497
= 5745 438
imp 17499 89
all 17500
imp 17501 89
= 5757 730
imp 17503 89
all 17504
imp 17505 89
= 17445 2058
imp 17507 89
all 17508
imp 17509 89
imp 123 17510
imp 17506 17511
= 5772 1035
imp 17513 89
all 17514
imp 17515 89
+ 16597 1
= 17517 2085
imp 17518 89
all 17519
imp 17520 89
imp 123 17521
imp 17516 17522
all 17523
= 5788 127
imp 17525 89
all 17526
imp 17527 89
+ 2083 1
= 17529 163
imp 17530 89
all 17531
imp 17532 89
imp 123 17533
imp 17528 17534
all 17535
all 17536
spec 172 142 1795
spec 17537 142 17538
spec 17524 1 17539
spec 17512 5 17540
spec 107 142 1795
mp 17502 17541 17542
mp 219 17543 15891
mp 17472 17498 17544
= 472 127
= 1725 1
imp 17547 17481
spec 125 472 1795
spec 17548 127 17549
mp 17546 17550 1795
mp 17468 17545 17551
mp 17436 17464 17552
mp 17300 17432 17553
mp 14392 1795 17554
intro 17555
= 2007 142
imp 17557 89
all 17558
imp 17559 89
spec 17558 1 1795
= 14737 17295
= 8101 7562
= 2058 142
imp 17563 17564
+ 1 16597
= 17566 13
= 16597 5
imp 17567 17568
all 17569
spec 46 441 1795
spec 17570 127 17571
spec 17565 142 17572
= 16124 1
+ 1725 441
+ 2033 2058
= 17576 1
* 438 25
* 730 150
= 17579 1
= 17579 2007
refl 17578
law 17582
subst 17581 25 5 1795 17583
subst 17580 439 17295 1795 17584
= 1 17579
* 730 128
+ 2033 2007
= 17587 17588
* 1035 8
+ 2085 2087
= 17590 17591
all 17592
spec 74 438 1795
spec 17593 17 17594
spec 17589 1 17595
subst 17586 17578 17575 17596 17583
subst 17577 17578 17295 17585 17597
= 16124 8101
= 1 2033
refl 1725
law 17601
subst 17600 1725 142 1795 17602
refl 14737
law 17604
subst 17599 142 1725 17603 17605
subst 17574 17575 17295 17598 17606
mp 17562 17573 17607
mp 14389 17561 17608
intro 17609
mp 17560 1795 17610
intro 17611
gen 17612
mp 122 1795 17613
intro 17614
dne 17615
mp 14392 1795 17616
intro 17617
mp 215 17556 17618
intro 17619
dne 17620
mp 14392 1795 17621
intro 17622
gen 17623
mp 17294 1795 17624
intro 17625
dne 17626
mp 14388 1795 17627
intro 17628
gen 17629
mp 402 1795 17630
intro 17631
dne 17632
intro 17633
intro 17634
gen 17635
gen 17636
gen 17637
mp 416 17290 17638
intro 17639
mp 383 1795 1795
intro 17641
intro 17642
mp 385 1795 17643
intro 17644
dne 17645
mp 254 1795 1795
intro 17647
intro 17648
mp 382 17646 17649
intro 17650
dne 17651
mp 254 1795 17652
mp 385 1795 16175
intro 17654
dne 17655
mp 373 1795 17656
imp 377 373
imp 512 17658
all 17659
imp 17660 89
imp 11809 17661
imp 17662 89
imp 17663 89
imp 13865 17664
mp 17663 1795 1795
intro 17666
intro 17667
mp 17665 1795 17668
intro 17669
dne 17670
mp 17660 1795 1795
intro 17672
intro 17673
mp 17662 17671 17674
intro 17675
dne 17676
spec 17659 1 17677
mp 377 17678 1795
mp 373 17679 1795
intro 17680
intro 17681
gen 17682
mp 389 17657 17683
intro 17684
mp 392 17653 17685
intro 17686
intro 17687
gen 17688
gen 17689
gen 17690
mp 399 17640 17691
intro 17692
+ 10127 1
= 17694 10125
imp 17695 89
all 17696
imp 17697 89
= 8303 18
imp 17699 89
all 17700
imp 17701 89
imp 17702 7072
all 17703
spec 181 5 1795
spec 17704 1 17705
spec 179 51 17706
= 184 10125
imp 17708 89
all 17709
imp 17710 89
= 17694 183
imp 17712 89
all 17713
imp 17714 89
+ 8576 1
= 17716 277
imp 17717 89
all 17718
imp 17719 89
= 17716 5
imp 17721 89
all 17722
imp 17723 89
imp 3012 17724
imp 17720 17725
+ 7789 1
= 17727 17
imp 17728 89
all 17729
imp 17730 89
= 17727 5
imp 17732 89
all 17733
imp 17734 89
imp 123 17735
imp 17731 17736
all 17737
spec 140 10125 1795
spec 17738 6 17739
spec 17726 10157 17740
= 10125 6
imp 10129 17724
spec 125 10125 1795
spec 17743 6 17744
refl 6
law 17746
subst 11804 6 7777 10146 17747
subst 10129 7777 6 17748 10126
mp 17742 17745 17749
mp 17715 17741 17750
= 7 10125
imp 17752 89
all 17753
imp 17754 89
imp 201 3012
imp 15386 17756
spec 6296 208 6297
spec 17757 10157 17758
mp 188 17759 1795
= 208 10157
imp 10156 201
spec 125 208 1795
spec 17762 10157 17763
subst 10160 10157 265 10159 10174
subst 10156 265 10157 17765 10176
mp 17761 17764 17766
mp 17755 17760 17767
mp 17711 17751 17768
mp 17698 17707 17769
intro 17770
gen 17771
gen 17772
mp 369 17693 17773
intro 17774
imp 333 89
all 17776
imp 17777 89
imp 14954 89
all 17779
imp 17780 89
spec 17779 1 1795
imp 546 14954
imp 613 14980
all 17784
imp 15073 15006
all 17786
all 17787
spec 337 127 1795
spec 17788 17 17789
spec 17785 5 17790
spec 17783 1 17791
mp 304 17792 1795
mp 333 17782 17793
intro 17794
mp 17781 1795 17795
intro 17796
gen 17797
mp 306 1795 17798
intro 17799
dne 17800
mp 17778 1795 17801
intro 17802
gen 17803
mp 309 15917 17804
intro 17805
dne 17806
mp 364 1795 17807
intro 17808
= 5 5
imp 206 17810
+ 59 17
= 17812 17
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 201 17817
imp 17818 89
imp 269 17819
imp 17820 89
imp 17811 17821
imp 17822 89
spec 362 5 1795
intro 3206
mp 17811 1795 17825
mp 17820 17826 15983
intro 17827
mp 17823 17824 17828
intro 17829
mp 364 1795 17830
intro 17831
mp 207 17809 17832
intro 17833
dne 17834
gen 17835
gen 17836
mp 366 17775 17837
intro 17838
mp 316 1795 16014
mp 299 1795 16007
spec 324 5 1795
mp 303 1795 15088
intro 17843
dne 17844
mp 301 17842 17845
intro 17846
mp 326 17841 17847
intro 17848
intro 17849
mp 330 17840 17850
intro 17851
intro 17852
gen 17853
gen 17854
gen 17855
gen 17856
mp 338 17839 17857
intro 17858
imp 14867 89
all 17860
imp 17861 89
imp 14880 89
all 17863
imp 17864 89
= 7 183
imp 17866 89
all 17867
imp 17868 89
+ 10905 5
= 17870 142
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
imp 17869 17875
imp 17876 89
imp 17877 89
all 17878
spec 294 1 1795
spec 293 17 17880
+ 10240 1
= 17882 438
imp 17883 89
imp 9212 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
+ 579 1
= 17893 730
imp 17894 89
imp 9290 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
spec 17901 1 1795
imp 840 17872
imp 17905 89
spec 17887 5 1795
mp 17871 13687 1795
intro 17908
mp 17906 17907 17909
intro 17910
mp 17889 17904 17911
intro 17912
mp 17903 1795 17913
intro 17914
gen 17915
mp 17873 1795 17916
intro 17917
dne 17918
intro 17919
mp 17874 1795 1795
intro 17921
intro 17922
mp 17876 1795 17923
intro 17924
dne 17925
mp 17874 17920 17926
intro 17927
mp 17869 1795 1795
intro 17929
intro 17930
mp 17876 1795 17931
intro 17932
dne 17933
mp 17869 17928 17934
intro 17935
mp 17877 17936 1795
mp 17892 1795 17937
intro 17938
gen 17939
mp 17879 17881 17940
intro 17941
dne 17942
subst 17865 208 5 10922 17943
mp 17862 1795 17944
intro 17945
gen 17946
mp 211 10904 17947
intro 17948
dne 17949
intro 17950
gen 17951
gen 17952
mp 313 17859 17953
intro 17954
= 283 183
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 281 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 293 17965
all 17966
= 17870 0
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 17869 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
ind 293
+ 58 0
= 17979 0
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
imp 275 17984
imp 17985 89
spec 17975 0 1795
* 208 0
+ 17988 0
= 17989 0
spec 17981 0 1795
* 6 0
+ 17992 0
= 17993 1
mul0 208
law 17995
add0 17988
law 17997
subst 17994 17988 0 17996 17998
mp 17990 17991 17999
intro 18000
mp 17983 11726 18001
intro 18002
mp 17986 17987 18003
intro 18004
mp 17977 17978 18005
+ 582 5
= 18007 277
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 9212 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
mp 287 1795 1795
intro 18018
intro 18019
mp 289 1795 18020
intro 18021
dne 18022
+ 10305 5
= 18024 572
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
imp 9290 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
= 6 277
imp 18035 89
= 4825 572
imp 18037 89
all 18038
imp 18039 89
+ 582 183
= 18041 277
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 18040 18046
imp 18047 89
spec 18032 6 1795
imp 10124 89
= 4831 5
imp 18051 89
all 18052
imp 18053 89
imp 18050 18054
imp 3012 18055
spec 225 6 1795
spec 18056 277 18057
mp 6241 18058 1795
mp 18036 18059 1795
mp 18040 1795 18060
+ 282 6
= 18062 183
spec 18043 1 1795
+ 579 183
= 18065 1
s 283
s 13504
= 18068 208
refl 18067
law 18070
subst 18069 283 17 1795 18071
addS 282 5
law 18073
subst 18066 18067 183 18072 18074
mp 18063 18064 18075
intro 18076
mp 18045 18061 18077
intro 18078
mp 18048 18049 18079
intro 18080
mp 18034 1795 18081
intro 18082
+ 582 0
= 18084 277
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 7133 18089
imp 18090 89
spec 18032 0 1795
spec 275 127 1795
mp 7133 1795 18093
* 277 208
+ 18095 0
= 18096 183
spec 18086 208 1795
+ 15796 0
= 18099 1
+ 282 277
= 15642 1
+ 64 1
+ 64 183
= 18103 18104
= 1 572
subst 11804 6 277 1795 17747
refl 277
law 18108
subst 18106 277 6 18107 18109
+ 58 6
refl 18111
law 18112
subst 18105 6 277 18110 18113
subst 18102 18062 183 18075 18114
mulS 277 1
law 18116
add0 18095
law 18118
subst 18100 18095 18101 18117 18119
subst 18100 18101 183 18115 18120
mp 18097 18098 18121
intro 18122
mp 18088 18094 18123
intro 18124
mp 18091 18092 18125
intro 18126
mp 18034 1795 18127
intro 18128
mp 18036 18083 18129
intro 18130
dne 18131
mp 18034 1795 18132
intro 18133
gen 18134
mp 286 18023 18135
intro 18136
dne 18137
intro 18138
mp 289 1795 13671
intro 18140
dne 18141
mp 281 18139 18142
mp 18017 1795 18143
intro 18144
gen 18145
mp 292 1795 18146
intro 18147
dne 18148
intro 18149
gen 18150
mp 17967 18006 18151
gen 18152
mp 295 17955 18153
intro 18154
gen 16003
mp 276 18155 18156
intro 18157
spec 213 1 1795
mp 207 18159 15981
intro 18160
gen 18161
mp 271 18158 18162
intro 18163
mp 102 1795 14200
spec 92 1 1795
mp 92 1795 18166
intro 1795
intro 18168
gen 18169
mp 257 18167 18170
intro 18171
mp 260 18165 18172
intro 18173
gen 18174
mp 264 18164 18175
intro 18176
spec 229 1 1795
spec 228 0 18178
mp 248 18179 1795
mp 112 18180 9194
intro 18181
gen 18182
mp 250 18177 18183
intro 18184
imp 132 89
= 236 235
= 235 14227
imp 18188 14575
imp 10095 18189
= 14227 236
imp 18191 614
imp 7072 18192
all 18193
spec 241 5 1795
spec 18194 17 18195
spec 18190 1 18196
imp 11761 1260
spec 221 17 1795
spec 18198 5 18199
mp 18186 18200 1795
mp 692 18197 18201
* 127 6
= 1 18203
refl 235
law 18205
subst 18204 235 236 1795 18206
mp 18187 18202 18207
subst 340 5 17 18208 3206
mp 37 1795 18209
intro 18210
= 14227 235
imp 18212 13503
imp 147 18213
* 142 208
= 18215 236
imp 18216 15172
imp 6023 18217
all 18218
spec 241 17 1795
spec 18219 5 18220
spec 18214 1 18221
mp 132 18222 1795
mp 237 18223 1795
mp 37 1795 18224
intro 18225
mp 18186 18211 18226
intro 18227
dne 18228
intro 18229
gen 18230
gen 18231
gen 18232
mp 245 18185 18233
intro 18234
= 11368 0
= 142 143
= 1 7796
refl 8580
law 18239
subst 18238 8580 127 8584 18240
subst 18237 0 1 13050 18241
subst 1995 128 17 1795 18242
intro 18243
= 18103 0
= 8254 0
imp 18246 206
spec 233 64 1795
spec 18247 1 18248
+ 1704 5
= 18250 1
= 1 11770
mulS 1 5
law 18253
refl 11368
law 18255
subst 18252 11368 18103 18254 18256
subst 18251 11368 0 1795 18257
mp 18245 18249 18258
mp 206 18244 18259
intro 18260
+ 18203 11368
+ 18203 0
= 18262 18263
+ 1 11770
= 18265 10162
= 11770 0
imp 18266 18267
+ 1 11775
= 18269 13
= 11775 5
imp 18270 18271
all 18272
spec 46 11368 1795
spec 18273 0 18274
spec 18268 18203 18275
* 142 183
+ 18277 11770
= 18278 1
* 128 6
* 5835 183
= 18281 1
* 17 6
* 127 183
= 18284 1
+ 18277 0
= 1 18286
add0 18203
law 18288
refl 18263
law 18290
subst 18287 18263 18203 18289 18291
= 1 18277
refl 18203
law 18294
subst 18293 18203 18283 1795 18295
subst 18285 18203 18263 18292 18296
* 1 183
= 18281 18298
refl 18280
law 18300
subst 18299 128 17 1795 18301
subst 18282 18283 18263 18297 18302
+ 2945 127
+ 64 18304
+ 1 18305
= 1 18281
* 6033 7777
+ 5 142
* 18309 10109
= 18310 1
+ 1 64
+ 18312 18304
+ 10400 1
+ 5 8254
= 18314 18315
spec 22 64 7558
spec 18316 18304 18317
* 1 7777
* 127 7777
+ 18319 18320
* 5 10109
* 142 10109
+ 18322 18323
= 18324 1
+ 18312 18320
+ 10400 18323
= 18327 18314
= 18323 1
+ 127 2945
spec 8014 2945 8015
+ 8423 163
+ 13800 161
= 18333 1
+ 127 163
+ 142 161
= 18336 143
refl 18335
law 18338
subst 18337 163 2945 8947 18339
= 18333 10710
spec 53 127 1795
refl 18332
law 18343
subst 18341 8423 127 18342 18344
subst 18334 18335 18330 18340 18345
* 142 265
+ 13800 474
= 18347 18348
spec 10478 51 10479
spec 18349 5 18350
subst 18329 18332 18330 18346 18351
subst 18329 18330 18304 18331 18352
refl 18326
law 18354
subst 18328 18320 18304 18353 18355
+ 1 18323
= 18324 18357
= 18322 1
+ 52 64
+ 7610 1704
+ 1 1704
= 18361 18362
refl 18360
law 18364
subst 18363 52 1 7672 18365
spec 7679 5 7680
subst 18359 18360 18312 18366 18367
refl 18321
law 18369
subst 18358 18319 18312 18368 18370
subst 18325 18326 18313 18356 18371
* 18309 1
+ 59 474
= 18373 18374
spec 79 127 7690
spec 18375 7777 18376
subst 18311 18321 18313 18372 18377
subst 18311 18313 18306 18318 18378
* 6033 6
* 18309 183
= 18381 18373
refl 18380
law 18383
subst 18382 6 7777 10146 18384
spec 8014 1 8015
subst 18299 128 6033 18386 18301
subst 18282 18380 18308 18385 18387
subst 18282 18308 18306 18379 18388
subst 18307 18280 18306 18389 18301
+ 18304 18312
+ 749 142
+ 18392 10400
= 18393 1
+ 64 127
+ 1 18395
+ 2945 18396
+ 1704 142
+ 5 18398
+ 749 18399
= 18400 1
+ 2945 18395
+ 1 18402
+ 749 18398
+ 5 18404
= 18405 8
+ 749 8254
+ 1704 9560
= 18407 18408
spec 10602 64 10603
spec 18409 127 18410
refl 18403
law 18412
subst 18406 18402 18305 18411 18413
spec 10602 1 10603
spec 9562 18395 18415
subst 18401 18403 18306 18414 18416
+ 127 18312
+ 2945 18418
+ 142 10400
+ 749 18420
= 18421 9560
= 18420 1
+ 127 64
+ 1 18424
+ 142 1704
+ 5 18426
= 18427 8
spec 8014 64 8015
refl 18425
law 18430
subst 18428 18424 18395 18429 18431
spec 8036 64 8037
subst 18423 18425 18396 18432 18433
refl 18419
law 18435
subst 18422 18418 18396 18434 18436
+ 18392 1
+ 749 143
= 18438 18439
+ 1548 5
+ 18441 1
= 18442 10598
all 18443
spec 23 2945 1795
spec 18444 127 18445
spec 18440 18312 18446
subst 18394 18419 18397 18437 18447
subst 18394 18397 18306 18417 18448
+ 18304 11368
+ 18392 11770
= 18451 18438
= 11770 1
= 11770 59
subst 18454 6 7777 10146 18256
subst 18453 18319 18312 18368 18455
refl 18450
law 18457
subst 18452 11368 18312 18456 18458
= 18278 18265
= 18277 1
= 18277 474
subst 18462 6 7777 10146 18295
subst 18461 18320 18304 18353 18463
refl 18262
law 18465
subst 18460 18203 18304 18464 18466
subst 18279 18450 18391 18459 18467
subst 18279 18391 18306 18449 18468
subst 18279 18306 18280 18390 18469
subst 18279 18280 18263 18303 18470
mp 18264 18276 18471
mp 18236 18261 18472
mp 13503 1795 18473
intro 18474
gen 18475
mp 131 1795 18476
intro 18477
dne 18478
intro 18479
intro 18480
gen 18481
gen 18482
gen 18483
mp 242 18235 18484
intro 18485
+ 5 208
= 18487 0
= 208 0
imp 18488 18489
imp 232 18490
all 18491
= 10162 0
imp 18493 15958
ind 232
mp 18494 18495 15974
= 9 0
nz 8
law 18498
s 18
= 18500 1
+ 17 6
= 1 18502
addS 5 1
law 18504
refl 18487
law 18506
subst 18503 18487 9 18505 18507
subst 18501 18487 0 1795 18508
mp 18497 18499 18509
intro 18510
dne 18511
intro 18512
intro 18513
gen 18514
mp 18492 18496 18515
gen 18516
mp 234 18486 18517
intro 18518
spec 6296 1 6297
spec 9188 5 18520
spec 5114 1 5115
mp 123 18522 1795
mp 202 18523 1795
mp 201 18521 18524
mp 219 18525 1795
mp 6278 6279 18526
intro 18527
dne 18528
intro 18529
intro 18530
gen 18531
gen 18532
mp 230 18519 18533
intro 18534
mp 207 18159 1795
spec 1151 1 1795
+ 572 5
= 18538 1
= 1 148
refl 150
law 18541
subst 18540 150 17 1795 18542
subst 315 17 150 18543 2299
= 18538 143
+ 51 6033
+ 127 208
+ 142 6
= 1 18548
= 18548 1
+ 127 265
+ 142 7777
= 18552 1
+ 51 128
+ 51 5835
= 18555 265
refl 18554
law 18557
subst 18556 128 6033 18386 18558
+ 142 265
+ 51 143
= 18560 18561
spec 8026 51 8027
spec 18562 1 18563
subst 18553 18554 18546 18559 18564
= 18548 143
refl 18547
law 18567
subst 18566 208 265 10176 18568
subst 18550 18551 18546 18565 18569
subst 18549 18547 18546 18570 18568
+ 8378 1
+ 7759 5
= 18573 1
+ 7759 1
= 18575 18561
spec 9575 127 9576
spec 18576 1 18577
subst 18574 18554 18546 18559 18578
= 18538 13
refl 594
law 18581
subst 18580 277 8378 8594 18582
subst 18539 18572 18546 18579 18583
subst 18539 18546 18547 18571 18584
subst 18545 208 5 10922 18585
subst 18539 150 17 18544 18586
mp 3034 18537 18587
intro 18588
mp 1153 1795 18589
intro 18590
gen 18591
mp 211 18536 18592
intro 18593
dne 18594
mp 3037 1795 18595
intro 18596
= 127 128
= 1 8580
refl 10132
law 18600
subst 18599 10132 17 10548 18601
subst 18598 0 1 13050 18602
subst 1981 25 5 1795 18603
mp 37 1795 18604
intro 18605
dne 18606
mp 3037 1795 18607
intro 18608
mp 207 18597 18609
intro 18610
dne 18611
mp 3037 1795 18612
intro 18613
gen 18614
mp 122 1795 18615
intro 18616
dne 18617
intro 18618
intro 18619
gen 18620
gen 18621
mp 226 18535 18622
intro 18623
= 8 183
imp 18625 89
all 18626
imp 18627 89
imp 1146 18628
all 18629
imp 221 18630
all 18631
imp 112 89
imp 18633 248
all 18634
ind 221
mp 112 1795 9194
intro 18637
dne 18638
intro 18639
gen 18640
mp 18635 18636 18641
spec 190 1 1795
spec 189 17 18643
spec 18198 1 1795
imp 1412 15366
spec 190 17 1795
spec 18646 1 18647
mp 136 18648 1795
subst 6293 208 5 10922 18649
mp 3037 1795 18650
intro 18651
mp 1230 18645 18652
mp 1226 18644 18653
subst 11757 208 5 10922 18654
mp 14454 1795 18655
intro 18656
gen 18657
mp 211 18536 18658
intro 18659
dne 18660
mp 18628 1795 18661
intro 18662
spec 112 6 1795
subst 11686 0 1 13050 18664
mp 18628 1795 18665
intro 18666
mp 207 18663 18667
intro 18668
dne 18669
intro 18670
gen 18671
intro 18672
gen 18673
mp 18632 18642 18674
mp 222 18624 18675
intro 18676
imp 18489 89
= 6 208
imp 18679 89
all 18680
imp 18681 89
imp 18678 18682
imp 213 18683
all 18684
imp 15958 89
= 0 208
imp 18687 89
all 18688
imp 18689 89
imp 18686 18690
ind 213
mp 15958 1795 13121
intro 18693
dne 18694
intro 18695
mp 18691 18692 18696
= 208 208
spec 18680 1 1795
refl 208
law 18700
mp 18698 18699 18701
intro 18702
intro 18703
intro 18704
gen 18705
mp 18685 18697 18706
mp 214 18677 18707
intro 18708
mp 201 18521 1795
spec 125 1 1795
spec 124 5 18711
subst 340 5 1 1795 3206
mp 3087 18712 18713
mp 219 18710 18714
mp 6278 6279 18715
intro 18716
intro 18717
gen 18718
gen 18719
mp 205 18709 18720
intro 18721
nz 1
law 18723
= 18487 10130
+ 1 6
= 18726 10162
= 6 0
imp 18727 18728
+ 1 183
= 18730 13
= 183 5
imp 18731 18732
all 18733
spec 46 208 1795
spec 18734 0 18735
spec 18729 5 18736
= 18502 1
= 1 10132
refl 10130
law 18740
subst 18739 10130 5 10136 18741
subst 10108 5 10130 18742 1795
+ 17 7777
= 18744 1
+ 17 265
= 18746 10118
spec 7868 51 7869
spec 18747 1 18748
subst 18745 9047 10105 10116 18749
= 18502 25
subst 18751 208 265 10176 18507
subst 18738 9046 10105 18750 18752
subst 18738 10105 7 10151 18753
subst 18738 7 10130 18743 18754
mp 18725 18737 18755
mp 18489 18724 18756
mp 89 1795 18757
intro 18758
gen 18759
mp 194 1795 18760
intro 18761
dne 18762
intro 18763
gen 18764
mp 197 18722 18765
intro 18766
spec 15384 1 1795
+ 277 5
= 18769 208
= 1 150
refl 25
law 18772
subst 18771 25 5 1795 18773
subst 340 5 25 18774 3206
= 18769 1
+ 51 42
s 25
s 150
= 1 18779
= 18779 1
+ 42 51
+ 16817 51
= 18783 1
+ 1 10109
spec 9048 17 9050
+ 1 10127
+ 5 8576
= 18788 8
refl 18787
law 18790
subst 18789 10127 10109 10543 18791
+ 16817 1
= 18793 7866
spec 22 17 7558
spec 18794 51 18795
subst 18784 18787 18785 18792 18796
subst 18784 18785 18777 18786 18797
s 42
= 1 18783
+ 42 0
s 18801
+ 16817 0
s 18803
= 18804 208
add0 42
law 18806
refl 18802
law 18808
subst 18805 18801 42 18807 18809
addS 42 0
law 18811
subst 18784 18802 18799 18810 18812
refl 18782
law 18814
subst 18800 18782 18799 18813 18815
= 18779 208
refl 18778
law 18818
subst 18817 25 42 16851 18819
subst 18781 18799 18782 18816 18820
subst 18781 18782 18777 18798 18821
subst 18780 18778 18777 18822 18819
+ 8378 5
= 18824 1
+ 51 150
= 18826 265
refl 10118
law 18828
subst 18827 25 42 16851 18829
= 18572 18554
spec 9575 17 9576
spec 18831 1 18832
subst 18825 10118 18777 18830 18833
= 18769 13
refl 184
law 18836
subst 18835 183 10109 10558 18837
subst 18776 10117 18777 18834 18838
subst 18776 18777 18778 18823 18839
subst 18770 25 5 18775 18840
mp 185 18768 18841
intro 18842
mp 15386 1795 18843
intro 18844
gen 18845
mp 122 1795 18846
intro 18847
dne 18848
intro 18849
gen 18850
gen 18851
mp 191 18767 18852
intro 18853
spec 145 1 1795
+ 128 5
= 18856 18
= 8303 128
= 5835 127
imp 18858 18859
= 5696 8
= 5695 5
imp 18861 18862
all 18863
spec 40 128 1795
spec 18864 17 18865
spec 18860 5 18866
+ 5835 17
= 18868 1
+ 1 16817
+ 148 5
= 1 18871
= 18871 1
+ 17110 5
= 18874 1
+ 5 6033
spec 32 127 7884
+ 17 5835
= 18878 25
refl 7866
law 18880
subst 18879 128 6033 18386 18881
+ 17110 1
+ 17 143
= 18883 18884
spec 7516 127 7517
spec 18885 1 18886
subst 18875 7866 18876 18882 18887
subst 18875 18876 18870 18877 18888
= 18871 13
refl 174
law 18891
subst 18890 150 16817 17135 18892
subst 18873 18793 18870 18889 18893
subst 18872 174 18870 18894 18892
+ 6033 5
+ 18309 17
= 18897 1
+ 1 150
+ 5 148
= 18900 8
refl 18899
law 18902
subst 18901 150 16817 17135 18903
+ 18309 1
= 18905 8035
spec 22 127 7558
spec 18906 5 18907
subst 18898 18899 18870 18904 18908
= 18868 42
refl 18856
law 18911
subst 18910 128 6033 18386 18912
subst 18869 18896 18870 18909 18913
subst 18869 18870 174 18895 18914
subst 18869 174 18 1795 18915
mp 18857 18867 18916
mp 129 18855 18917
intro 18918
mp 147 1795 18919
intro 18920
gen 18921
mp 177 1795 18922
intro 18923
dne 18924
intro 18925
gen 18926
gen 18927
gen 18928
mp 182 18854 18929
intro 18930
= 12339 161
imp 18932 89
all 18933
imp 18934 89
= 12351 1723
imp 18936 89
all 18937
imp 18938 89
+ 2945 474
+ 1723 18940
= 18941 161
spec 18937 18940 1795
+ 749 64
+ 2031 18944
= 18945 1134
= 1 7408
refl 1336
law 18948
subst 18947 1336 142 1795 18949
subst 6928 142 1336 18950 6930
* 7408 5
+ 749 18952
+ 2031 18953
* 7408 1
= 18954 18955
= 1 5835
refl 128
law 18958
subst 18957 128 17 1795 18959
subst 315 17 128 18960 2299
= 18954 1
+ 2945 1548
+ 2437 18963
+ 64 18964
* 1336 128
* 7408 5835
= 1 18967
= 18967 1
+ 5 438
* 18970 6033
+ 17 730
* 18972 18309
= 18973 1
+ 64 2945
+ 2437 1548
+ 18975 18976
+ 1704 749
+ 946 2596
+ 18978 18979
= 18980 1
+ 2945 18976
+ 64 18982
+ 749 18979
+ 1704 18984
= 18985 8254
+ 749 7487
+ 946 9560
= 18987 18988
spec 10602 2437 10603
spec 18989 1548 18990
refl 18983
law 18992
subst 18986 18982 18964 18991 18993
+ 18978 1
= 18995 18408
spec 8369 2945 8370
spec 18996 18976 18997
subst 18981 18983 18965 18994 18998
* 5 6033
* 438 6033
+ 19000 19001
* 17 18309
* 730 18309
+ 19003 19004
= 19005 1
+ 18975 19001
+ 18978 19004
= 19008 18995
= 19004 1
+ 441 1723
+ 2058 2031
= 19012 1
+ 2437 1723
+ 946 2031
= 19015 7487
refl 19014
law 19017
subst 19016 1723 1548 2681 19018
+ 1 2031
= 19012 19020
refl 19011
law 19022
subst 19021 441 2437 2653 19023
subst 19013 19014 18976 19019 19024
* 730 8
+ 2058 2007
= 19026 19027
spec 17593 1 17594
spec 19028 127 19029
subst 19010 19011 18976 19025 19030
refl 19007
law 19032
subst 19009 19001 18976 19031 19033
+ 1 19004
= 19005 19035
= 19003 1
+ 59 2945
+ 69 749
= 19039 10422
refl 19038
law 19041
subst 19040 59 64 3966 19042
spec 7627 1 7628
spec 72 127 19044
subst 19037 19038 18975 19043 19045
refl 19002
law 19047
subst 19036 19000 18975 19046 19048
subst 19006 19007 18977 19034 19049
* 18972 1
+ 70 2007
= 19051 19052
* 150 1
+ 321 59
= 19054 19055
all 19056
spec 80 5 1795
spec 19057 438 19058
spec 19053 6033 19059
subst 18974 19002 18977 19050 19060
subst 18974 18977 18965 18999 19061
* 18970 128
* 18972 5835
= 19064 19051
refl 19063
law 19066
subst 19065 128 6033 18386 19067
* 1 5835
= 18967 19069
spec 7721 5 7722
refl 18966
law 19072
subst 19070 1336 18970 19071 19073
subst 18969 19063 18971 19068 19074
subst 18969 18971 18965 19062 19075
subst 18968 18966 18965 19076 19073
+ 2437 2945
+ 64 19078
+ 1548 19079
+ 946 749
+ 1704 19081
+ 2596 19082
= 19083 1
+ 1548 19078
+ 64 19085
+ 2596 19081
+ 1704 19087
= 19088 8254
= 19087 1
+ 1548 2945
+ 2437 19091
+ 2596 749
+ 946 19093
= 19094 7487
+ 2596 1
+ 1 2596
= 19096 19097
spec 15 1548 1795
spec 19098 2945 19099
refl 19092
law 19101
subst 19095 19091 18963 19100 19102
+ 2596 7487
+ 946 19096
= 19104 19105
+ 4556 8
+ 4556 1
+ 5 19108
= 19107 19109
all 19110
spec 34 1548 1795
spec 19111 2437 19112
spec 19106 2945 19113
subst 19090 19092 18964 19103 19114
refl 19086
law 19116
subst 19089 19085 18964 19115 19117
+ 2596 8254
+ 1704 19096
= 19119 19120
spec 19111 64 19112
spec 19121 19078 19122
subst 19084 19086 18965 19118 19123
* 1336 1
+ 2945 19125
+ 1548 19126
+ 2596 18953
= 19128 19096
= 18953 1
+ 64 2437
+ 2945 19131
+ 1704 946
+ 749 19133
= 19134 1
+ 2945 2437
+ 64 19136
+ 749 946
+ 1704 19138
= 19139 8254
spec 10423 2437 10424
refl 19137
law 19142
subst 19140 19136 19078 19141 19143
spec 18409 2437 18410
subst 19135 19137 19079 19144 19145
= 18953 9560
= 18952 1
* 18970 1
* 18972 5
= 19150 1
+ 59 441
+ 69 2058
= 19153 1
+ 64 441
+ 1704 2058
= 19156 8254
refl 19155
law 19158
subst 19157 441 2437 2653 19159
= 19153 8101
refl 19152
law 19162
subst 19161 59 64 3966 19163
subst 19154 19155 19131 19160 19164
spec 19053 1 19059
subst 19151 19152 19131 19165 19166
= 18952 64
refl 19125
law 19169
subst 19168 1336 18970 19071 19170
subst 19148 19149 19131 19167 19171
refl 19126
law 19173
subst 19147 19125 19131 19172 19174
subst 19130 19132 19079 19146 19175
refl 19127
law 19177
subst 19129 19126 19079 19176 19178
+ 1 18953
= 18954 19180
+ 1723 19126
refl 19182
law 19183
subst 19181 1723 1548 2681 19184
subst 18962 19127 19080 19179 19185
subst 18962 19080 18965 19124 19186
subst 18962 18965 18966 19077 19187
subst 18956 128 17 18961 19188
subst 18946 1336 142 18951 19189
mp 18942 18943 19190
intro 19191
mp 18939 1795 19192
intro 19193
gen 19194
mp 131 1795 19195
intro 19196
dne 19197
mp 18935 1795 19198
intro 19199
gen 19200
mp 146 1795 19201
intro 19202
dne 19203
intro 19204
intro 19205
gen 19206
gen 19207
gen 19208
gen 19209
mp 173 18931 19210
intro 19211
+ 438 127
+ 19213 1
= 19214 148
imp 19215 89
all 19216
imp 19217 89
+ 730 142
+ 19219 1
= 19220 19213
imp 19221 89
all 19222
imp 19223 89
+ 19213 8
= 19225 148
spec 19222 8 1795
+ 19219 18
= 19228 6033
+ 7408 1
= 19228 19230
= 19228 1
+ 127 438
+ 5 19233
+ 1 19234
+ 1336 128
+ 7408 5835
= 1 19237
= 19237 1
+ 18970 6033
+ 18972 18309
= 19241 1
+ 1 19233
+ 5 19243
spec 32 19233 7884
+ 438 6033
+ 5 19246
+ 730 18309
+ 17 19248
= 19249 25
= 19248 1
+ 1 19213
+ 5 19219
= 19253 8
spec 7721 127 7722
refl 19252
law 19256
subst 19254 19213 19233 19255 19257
+ 1035 8
+ 5 5772
= 19259 19260
all 19261
spec 34 438 1795
spec 19262 1 19263
spec 16808 127 19264
subst 19251 19252 19243 19258 19265
refl 19247
law 19267
subst 19250 19246 19243 19266 19268
+ 18972 1
+ 17 5757
= 19270 19271
spec 7516 438 7517
spec 19272 6033 19273
subst 19242 19247 19244 19269 19274
subst 19242 19244 19235 19245 19275
+ 18970 128
+ 18972 5835
= 19278 19270
refl 19277
law 19280
subst 19279 128 6033 18386 19281
+ 1 5835
= 19237 19283
refl 19236
law 19285
subst 19284 1336 18970 19071 19286
subst 19239 19277 19240 19282 19287
subst 19239 19240 19235 19276 19288
subst 19238 19236 19235 19289 19286
+ 19233 13
+ 142 730
+ 19292 7568
= 19293 1
+ 1 18970
+ 127 19295
+ 5 18972
+ 142 19297
= 19298 1
+ 127 18970
+ 1 19300
+ 142 18972
+ 5 19302
= 19303 8
+ 142 25
= 19305 18884
spec 8026 5 8027
spec 19306 438 19307
refl 19301
law 19309
subst 19304 19300 19234 19308 19310
spec 8036 18970 8037
subst 19299 19301 19235 19311 19312
+ 438 13
+ 127 19314
+ 730 7568
+ 142 19316
= 19317 143
= 19316 1
+ 1 1336
+ 5 7408
= 19321 8
refl 19320
law 19323
subst 19322 1336 18970 19071 19324
spec 16808 5 19264
subst 19319 19320 19295 19325 19326
refl 19315
law 19328
subst 19318 19314 19295 19327 19329
+ 19292 1
+ 142 5757
= 19331 19332
= 17326 8023
all 19334
spec 23 127 1795
spec 19335 438 19336
spec 19333 13 19337
subst 19294 19315 19296 19330 19338
subst 19294 19296 19235 19313 19339
+ 19233 8
+ 19292 18
= 19342 19331
refl 19341
law 19344
subst 19343 8 13 7826 19345
+ 1 18
= 19228 19347
refl 19225
law 19349
subst 19348 19213 19233 19255 19350
subst 19232 19341 19291 19346 19351
subst 19232 19291 19235 19340 19352
subst 19232 19235 19236 19290 19353
subst 19231 128 17 18961 19354
subst 19229 1336 142 18951 19355
mp 19226 19227 19356
intro 19357
mp 19224 1795 19358
intro 19359
gen 19360
mp 131 1795 19361
intro 19362
dne 19363
mp 19218 1795 19364
intro 19365
gen 19366
mp 146 1795 19367
intro 19368
dne 19369
intro 19370
intro 19371
gen 19372
gen 19373
gen 19374
gen 19375
mp 160 19212 19376
intro 19377
= 8034 17
spec 13207 8 1795
+ 438 18
= 19381 1
= 19381 13
= 1 5695
subst 19384 5835 127 1795 5842
subst 3934 127 5835 19385 3936
+ 1 18309
+ 5695 5
= 1 19388
= 19388 1
+ 6030 5
= 19391 1
+ 5 7562
spec 32 142 7884
+ 17 1336
= 19395 25
spec 7791 1 7792
refl 8035
law 19398
subst 19396 143 7562 19397 19399
+ 6030 1
+ 17 5745
= 19401 19402
spec 7516 142 7517
spec 19403 1 19404
subst 19392 8035 19393 19400 19405
subst 19392 19393 19387 19394 19406
= 19388 13
spec 7791 5 7792
refl 8303
law 19410
subst 19408 5835 18309 19409 19411
subst 19390 18905 19387 19407 19412
subst 19389 8303 19387 19413 19411
+ 142 13
+ 438 7568
= 19416 1
+ 5 5695
= 19418 8
refl 19283
law 19420
subst 19419 5835 18309 19409 19421
spec 16809 1 16810
spec 8025 5 19423
subst 19417 19283 19387 19422 19424
= 19381 5745
refl 8034
law 19427
subst 19426 8 13 7826 19428
subst 19382 19415 19387 19425 19429
subst 19382 19387 8303 19414 19430
subst 19383 5835 127 19386 19431
subst 19382 128 17 18961 19432
mp 19379 19380 19433
intro 19434
mp 13209 1795 19435
intro 19436
gen 19437
mp 131 1795 19438
intro 19439
dne 19440
mp 7072 1795 19441
intro 19442
gen 19443
mp 131 1795 19444
intro 19445
dne 19446
intro 19447
intro 19448
gen 19449
gen 19450
gen 19451
mp 141 19378 19452
intro 19453
= 10130 1
spec 121 0 1795
= 10132 1
subst 19457 5 1 1795 10136
mp 19455 19456 19458
intro 19459
intro 19460
gen 19461
gen 19462
mp 126 19454 19463
intro 19464
= 10157 208
spec 115 51 1795
= 1 6
subst 19468 208 265 10176 18701
subst 10161 265 208 19469 10159
mp 19466 19467 19470
intro 19471
gen 19472
mp 118 19465 19473
intro 19474
spec 110 1 1795
mp 3 19476 15102
intro 19477
gen 19478
mp 113 19475 19479
intro 19480
= 10162 1
spec 105 0 1795
mp 19482 19483 10166
intro 19484
gen 19485
mp 108 19481 19486
intro 19487
* 1 0
= 19489 0
spec 100 0 1795
mul0 1
law 19492
mp 19490 19491 19493
intro 19494
gen 19495
mp 103 19488 19496
intro 19497
spec 95 1 1795
mp 56 19499 8149
intro 19500
gen 19501
mp 98 19498 19502
intro 19503
spec 90 51 1795
mp 53 19505 7672
intro 19506
gen 19507
mp 93 19504 19508
intro 19509
* 69 208
* 17 236
= 19511 19512
imp 84 19513
all 19514
* 59 0
* 5 19489
= 19516 19517
ind 84
* 69 0
= 19520 1
= 13135 70
= 1 15960
refl 19489
law 19524
subst 19523 19489 0 19493 19525
refl 15960
law 19527
subst 19522 0 19489 19526 19528
= 1 13135
mul0 5
law 19531
subst 19530 15960 0 19532 19528
subst 13113 15960 19517 19529 19533
mul0 59
law 19535
subst 19521 0 19517 19534 19536
mp 19518 19519 19537
* 541 6
= 19539 1
+ 82 69
* 541 5
+ 19542 541
= 19543 1
+ 83 69
+ 10844 541
= 19546 1
+ 59 5
* 17 19548
+ 69 17
* 127 19550
= 19551 321
= 1 18283
mulS 5 1
law 19554
refl 236
law 19556
subst 19553 236 19548 19555 19557
refl 19549
law 19559
subst 19552 19548 236 19558 19560
= 1 19551
* 127 300
+ 10844 321
= 19563 19564
spec 8436 59 8437
spec 19565 5 19566
subst 19562 19549 19545 19567 19560
subst 19547 19549 19512 19561 19568
= 19543 9911
refl 19541
law 19571
subst 19570 82 83 1795 19572
subst 19544 19545 19512 19569 19573
mulS 69 1
law 19575
subst 19540 19541 19512 19574 19576
intro 19577
gen 19578
mp 19515 19538 19579
gen 19580
gen 19581
mp 87 19510 19582
intro 19583
* 17291 5
= 19585 1
* 1 18
* 5 17291
= 19588 1
+ 2943 64
+ 2945 1704
= 19591 1
+ 70 64
+ 163 1704
= 19594 13085
spec 66 1 1795
spec 65 5 19596
refl 19593
law 19598
subst 19595 64 59 19597 19599
= 19591 18362
spec 65 17 19596
refl 19590
law 19603
subst 19601 2943 70 19602 19604
subst 19592 19593 77 19600 19605
* 5 128
+ 2945 59
= 19607 19608
spec 73 17 7664
spec 19609 5 19610
subst 19589 19590 77 19606 19611
* 17291 1
* 1 17291
= 19613 19614
spec 66 18 1795
spec 19615 1 19616
subst 19586 19587 77 19612 19617
gen 19618
gen 19619
gen 19620
mp 81 19584 19621
intro 19622
* 17 18487
+ 69 235
= 19624 19625
imp 72 19626
all 19627
* 5 10162
+ 59 15960
= 19629 19630
ind 72
* 17 10130
= 19633 1
= 69 1
+ 59 0
+ 69 0
= 19637 300
refl 19636
law 19639
subst 19638 0 15960 19533 19640
= 1 19637
add0 59
law 19643
subst 19642 19636 59 19644 19640
subst 19635 19636 19630 19641 19645
= 19633 70
refl 19629
law 19648
subst 19647 10162 1 10166 19649
subst 19634 59 19630 19646 19650
mp 19631 19632 19651
* 127 18502
= 19653 1
* 17 9
* 127 18500
= 19656 1
+ 68 17
* 127 18
+ 19659 127
= 19660 1
+ 71 17
+ 541 163
+ 19663 127
= 19664 1
+ 70 17
+ 69 19666
+ 163 127
+ 541 19668
= 19669 542
mulS 17 1
law 19671
subst 18204 235 19666 19672 18206
refl 19667
law 19674
subst 19670 19666 235 19673 19675
+ 19663 1
+ 541 13085
= 19677 19678
+ 15153 1
+ 599 8
= 19680 19681
all 19682
spec 23 69 1795
spec 19683 70 19684
spec 19679 17 19685
subst 19665 19667 19625 19676 19686
= 19660 6033
refl 19658
law 19689
subst 19688 68 71 1795 19690
subst 19661 19662 19625 19687 19691
mulS 17 8
law 19693
subst 19657 19658 19625 19692 19694
= 19653 321
refl 19624
law 19697
subst 19696 18487 9 18505 19698
subst 19654 19655 19625 19695 19699
intro 19700
gen 19701
mp 19628 19652 19702
gen 19703
gen 19704
mp 75 19623 19705
intro 19706
= 236 12903
imp 65 19708
all 19709
= 19489 48
ind 65
= 15960 1
subst 13070 48 0 13068 13072
subst 19713 0 48 19714 19493
mp 19711 19712 19715
= 18283 1
= 19550 1
+ 64 5
* 6 17
= 1 19720
spec 62 1 1795
spec 61 5 19722
refl 12903
law 19724
subst 19721 12903 19719 19723 19725
= 19550 42
refl 19548
law 19728
subst 19727 59 64 1795 19729
subst 19718 19719 12903 19726 19730
subst 19717 19548 12903 19731 19555
intro 19732
gen 19733
mp 19710 19716 19734
gen 19735
mp 67 19707 19736
intro 19737
* 6 208
+ 236 208
= 19739 19740
imp 61 19741
all 19742
+ 19489 0
= 17988 19744
ind 61
= 17992 1
+ 15960 0
= 1 19748
add0 19489
law 19750
refl 19744
law 19752
subst 19749 19744 19489 19751 19753
subst 13113 19489 19744 19754 19526
subst 19747 0 19744 19755 17996
mp 19745 19746 19756
* 183 6
= 19758 1
+ 10387 183
= 19760 1
+ 60 6
+ 69 5
+ 19763 183
= 19764 1
+ 60 5
s 19766
+ 19763 17
s 19768
= 19769 1
+ 19548 1
s 19771
+ 19550 5
s 19773
= 19774 1
+ 19548 208
+ 19550 6
= 19777 18726
refl 19776
law 19779
subst 19778 19548 236 19558 19780
= 1 19777
addS 19548 1
law 19783
subst 19782 19776 19772 19784 19780
subst 19775 19776 19740 19781 19785
= 19769 208
+ 19763 1
+ 300 5
= 19788 19789
+ 1319 1
+ 542 5
= 19791 19792
all 19793
spec 29 59 1795
spec 19794 1 19795
spec 19790 5 19796
refl 19767
law 19798
subst 19787 19766 19771 19797 19799
subst 19770 19772 19740 19786 19800
addS 60 5
law 19802
subst 19765 19767 19740 19801 19803
= 19760 18730
subst 19805 58 60 1795 18113
subst 19761 19762 19740 19804 19806
mulS 6 1
law 19808
subst 19759 18111 19740 19807 19809
intro 19810
gen 19811
mp 19743 19757 19812
gen 19813
mp 63 19738 19814
intro 19815
* 51 208
= 19817 208
imp 56 19818
all 19819
* 51 0
= 19821 0
ind 56
mul0 51
law 19824
mp 19822 19823 19825
* 51 6
= 19827 1
+ 55 51
+ 927 51
= 19830 1
+ 55 0
s 19832
+ 927 0
s 19834
= 19835 1
s 55
= 928 208
refl 19837
law 19839
subst 19838 55 1 1795 19840
= 19835 208
add0 55
law 19843
refl 19833
law 19845
subst 19842 19832 55 19844 19846
subst 19836 19837 208 19841 19847
addS 55 0
law 19849
subst 19831 19833 208 19848 19850
mulS 51 1
law 19852
subst 19828 19829 208 19851 19853
intro 19854
gen 19855
mp 19820 19826 19856
mp 57 19816 19857
intro 19858
= 7610 1
+ 19489 1
+ 15960 5
= 19862 1
= 19862 13
refl 19861
law 19865
subst 19864 19489 0 19493 19866
subst 19863 2 1 15102 19867
mulS 1 0
law 19869
subst 19860 19861 1 19868 19870
gen 19871
mp 54 19859 19872
intro 19873
* 0 208
= 19875 0
imp 49 19876
all 19877
* 0 0
= 19879 0
ind 49
mul0 0
law 19882
mp 19880 19881 19883
* 0 6
= 19885 1
+ 48 0
+ 13069 0
= 19888 1
add0 48
law 19890
subst 19889 48 0 1795 19891
mulS 0 1
law 19893
subst 19886 19887 0 19892 19894
intro 19895
gen 19896
mp 19878 19884 19897
mp 50 19874 19898
intro 19899
= 128 25
imp 19901 13503
= 143 8
imp 19903 15172
all 19904
spec 40 17 1795
spec 19905 5 19906
spec 19902 1 19907
= 150 1
= 16817 1
spec 14 5 10158
subst 19910 13 8 19911 1795
subst 19909 42 8 19912 16851
mp 36 19908 19913
intro 19914
gen 19915
gen 19916
gen 19917
mp 47 19900 19918
intro 19919
+ 17 208
= 19921 18487
imp 19922 37
imp 38 19923
all 19924
= 10130 10162
imp 19926 119
ind 38
subst 19457 10162 1 10166 1795
subst 615 10130 1 19929 18742
intro 19930
mp 19927 19928 19931
= 18778 9
inj 25 8
law 19934
+ 127 6
= 19936 1
subst 19937 18487 9 18505 1795
= 1 19936
addS 17 1
law 19940
refl 19921
law 19942
subst 19939 19921 18778 19941 19943
subst 18781 19921 9 19938 19944
mp 19933 19935 19945
mp 36 1795 19946
intro 19947
intro 19948
gen 19949
mp 19925 19932 19950
gen 19951
gen 19952
mp 41 19920 19953
intro 19954
+ 127 18
= 19956 1
+ 17291 5
= 19958 1
+ 7568 1
+ 17376 1
= 19961 8281
spec 7516 17 7517
spec 19962 1 19963
= 19958 13
spec 6034 5 6035
refl 19
law 19967
subst 19965 18 7568 19966 19968
subst 19959 19960 31 19964 19969
= 1 19958
+ 17291 1
= 19972 8280
spec 8305 5 8306
spec 19973 1 19974
subst 19971 19 20 19975 19968
subst 19957 19 31 19970 19976
gen 19977
gen 19978
gen 19979
mp 35 19955 19980
intro 19981
+ 17 13
+ 150 17
= 1 19984
spec 8305 1 8306
spec 7515 5 19986
refl 26
law 19988
subst 19985 26 19983 19987 19989
= 19956 128
refl 20
law 19992
subst 19991 8 13 7826 19993
subst 19957 19983 26 19990 19994
subst 19959 20 26 19995 19975
gen 19996
gen 19997
gen 19998
mp 30 19982 19999
intro 20000
+ 18 208
+ 17 18487
= 20002 20003
imp 21 20004
all 20005
+ 8 0
+ 5 10162
= 20007 20008
ind 21
+ 18 0
= 20011 1
= 18 25
= 1 10130
refl 10162
law 20015
subst 20014 10162 1 10166 20016
refl 8
law 20018
subst 20013 1 10162 20017 20019
add0 8
law 20021
subst 20012 8 20008 20020 20022
mp 20009 20010 20023
+ 17291 6
= 20025 1
s 19
s 19958
= 20028 1
s 20
s 19956
= 20031 1
+ 17 9
+ 127 18500
= 20034 128
refl 20033
law 20036
subst 20035 9 18487 18508 20037
= 1 20034
addS 17 8
law 20040
subst 20039 20033 20030 20041 20037
subst 20032 20033 20003 20038 20042
= 20028 208
refl 20027
law 20045
subst 20044 19 20 1795 20046
subst 20029 20030 20003 20043 20047
addS 18 1
law 20049
subst 20026 20027 20003 20048 20050
intro 20051
gen 20052
mp 20006 20024 20053
gen 20054
gen 20055
mp 24 20001 20056
intro 20057
= 18487 10100
imp 14 20059
all 20060
= 10162 2
ind 14
= 1 17316
refl 2
law 20065
subst 20064 2 1 15102 20066
subst 19455 1 2 20067 10166
mp 20062 20063 20068
s 13
= 1 10103
spec 11 1 1795
spec 10 5 20072
subst 20071 10100 20070 20073 10178
= 18500 208
refl 9
law 20076
subst 20075 8 13 1795 20077
subst 18501 20070 10100 20074 20078
subst 18738 9 10100 20079 18505
intro 20080
gen 20081
mp 20061 20069 20082
gen 20083
mp 16 20058 20084
intro 20085
+ 6 208
s 18487
= 20087 20088
imp 10 20089
all 20090
+ 208 0
= 20092 10163
ind 10
+ 6 0
= 20095 1
subst 18679 1 10162 20017 18701
add0 208
law 20098
subst 20096 208 10163 20097 20099
mp 20093 20094 20100
+ 183 6
= 20102 1
s 7
s 10106
= 20105 1
s 9
s 18500
= 20108 208
refl 20107
law 20110
subst 20109 9 18487 18508 20111
= 20105 208
refl 20104
law 20114
subst 20113 7 9 1795 20115
subst 20106 20107 20088 20112 20116
addS 6 1
law 20118
subst 20103 20104 20088 20117 20119
intro 20120
gen 20121
mp 20091 20101 20122
gen 20123
mp 12 20086 20124
intro 20125
+ 0 208
= 20127 208
imp 3 20128
all 20129
+ 0 0
= 20131 0
ind 3
add0 0
law 20134
mp 20132 20133 20135
+ 0 6
= 20137 1
s 2
s 17316
= 20140 208
refl 20139
law 20142
subst 20141 2 1 1795 20143
addS 0 1
law 20145
subst 20138 20139 208 20144 20146
intro 20147
gen 20148
mp 20130 20136 20149
mp 4 20126 20150"
open RatFLTPowPA.Peanis.ReplayBlock
theorem goalOk : allowed RatFLTPowPA.Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take RatFLTPowPA.Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take RatFLTPowPA.Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take RatFLTPowPA.Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take RatFLTPowPA.Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take RatFLTPowPA.Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take RatFLTPowPA.Peanis.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take RatFLTPowPA.Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take RatFLTPowPA.Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take RatFLTPowPA.Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take RatFLTPowPA.Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take RatFLTPowPA.Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take RatFLTPowPA.Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take RatFLTPowPA.Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take RatFLTPowPA.Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take RatFLTPowPA.Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done RatFLTPowPA.Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : RatFLTPowPA.Peanis.accept RatFLTPowPA.Peanis.Theory.pa target certificate := 
  finish RatFLTPowPA.Peanis.Theory.pa target certificate goalOk
    (link RatFLTPowPA.Peanis.Theory.pa target (start certificate) 24 result0
    (link RatFLTPowPA.Peanis.Theory.pa target part0.rest 11 result1
    (link RatFLTPowPA.Peanis.Theory.pa target part1.rest 12 result2
    (link RatFLTPowPA.Peanis.Theory.pa target part2.rest 7 result3
    (link RatFLTPowPA.Peanis.Theory.pa target part3.rest 8 result4
    (link RatFLTPowPA.Peanis.Theory.pa target part4.rest 14 result5
    (link RatFLTPowPA.Peanis.Theory.pa target part5.rest 14 result6
    (link RatFLTPowPA.Peanis.Theory.pa target part6.rest 5 result7
    (link RatFLTPowPA.Peanis.Theory.pa target part7.rest 2 result8
    (link RatFLTPowPA.Peanis.Theory.pa target part8.rest 2 result9
    (link RatFLTPowPA.Peanis.Theory.pa target part9.rest 2 result10
    (link RatFLTPowPA.Peanis.Theory.pa target part10.rest 3 result11
    (link RatFLTPowPA.Peanis.Theory.pa target part11.rest 5 result12
    (link RatFLTPowPA.Peanis.Theory.pa target part12.rest 5 result13
    (link RatFLTPowPA.Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (n10 = (Nat.succ 0))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n9) → False)) → False) → (((((n0 * n3) = (n2 * n1)) → (((n6 = n8) → ((n7 = n9) → False)) → False)) → (((((n6 = n8) → ((n7 = n9) → False)) → False) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))))))) → False)) → False) → False)) → False) :=
  RatFLTPowPA.Peanis.export_negative verified RatFLTPowPA.Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → ((∃ n11 : Nat, ((n10 * n11) = n7)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n8)) → ((∃ n11 : Nat, ((n10 * n11) = n9)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n9)) → ((((n0 * n3) = (n2 * n1)) → ((n6 = n8) ∧ (n7 = n9))) ∧ (((n6 = n8) ∧ (n7 = n9)) → ((n0 * n3) = (n2 * n1)))))))))))))))))))))))))) :=
  RatFLTPowPA.Peanis.export_correct verified RatFLTPowPA.Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end RatFLTPowReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace RatFLTPowReplay
open RatFLTPowPA.Peanis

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

end RatFLTPowReplay
