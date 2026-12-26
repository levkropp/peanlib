-- Self-contained FermatStandalonePeanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatStandalonePeanis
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

end FermatStandalonePeanis



namespace FermatStandalonePeanis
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

end FermatStandalonePeanis



namespace FermatStandalonePeanis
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

end FermatStandalonePeanis



namespace FermatStandalonePeanis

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

end FermatStandalonePeanis



namespace FermatStandalonePeanis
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

end FermatStandalonePeanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatStandalonePeanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatStandalonePeanis.Term.var
  | "z" => some ``FermatStandalonePeanis.Term.zero
  | "s" => some ``FermatStandalonePeanis.Term.succ
  | "+" => some ``FermatStandalonePeanis.Term.add
  | "*" => some ``FermatStandalonePeanis.Term.mul
  | "bot" => some ``FermatStandalonePeanis.Form.bot
  | "=" => some ``FermatStandalonePeanis.Form.eq
  | "in" => some ``FermatStandalonePeanis.Form.mem
  | "imp" => some ``FermatStandalonePeanis.Form.imp
  | "all" => some ``FermatStandalonePeanis.Form.allN
  | "allS" => some ``FermatStandalonePeanis.Form.allS
  | "refl" => some ``FermatStandalonePeanis.Law.refl
  | "inj" => some ``FermatStandalonePeanis.Law.injective
  | "nz" => some ``FermatStandalonePeanis.Law.nonzero
  | "add0" => some ``FermatStandalonePeanis.Law.addZero
  | "addS" => some ``FermatStandalonePeanis.Law.addSucc
  | "mul0" => some ``FermatStandalonePeanis.Law.mulZero
  | "mulS" => some ``FermatStandalonePeanis.Law.mulSucc
  | "?" => some ``FermatStandalonePeanis.Proof.hole
  | "hyp" => some ``FermatStandalonePeanis.Proof.hyp
  | "law" => some ``FermatStandalonePeanis.Proof.law
  | "intro" => some ``FermatStandalonePeanis.Proof.intro
  | "mp" => some ``FermatStandalonePeanis.Proof.app
  | "dne" => some ``FermatStandalonePeanis.Proof.dne
  | "gen" => some ``FermatStandalonePeanis.Proof.genN
  | "genS" => some ``FermatStandalonePeanis.Proof.genS
  | "spec" => some ``FermatStandalonePeanis.Proof.specN
  | "specS" => some ``FermatStandalonePeanis.Proof.specS
  | "subst" => some ``FermatStandalonePeanis.Proof.subst
  | "ind" => some ``FermatStandalonePeanis.Proof.ind
  | "comp" => some ``FermatStandalonePeanis.Proof.comp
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

end FermatStandalonePeanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FermatStandalonePeanis.ReplayBlock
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

end FermatStandalonePeanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatStandalonePeanis.Form :=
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
z
s 82
s 83
+ 84 2
= 85 6
imp 86 10
all 87
imp 88 10
* 6 2
= 90 14
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 6
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
* 83 6
s 104
= 85 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 83
= 14 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
= 25 33
imp 119 10
all 120
imp 121 10
* 6 26
s 123
+ 124 2
s 24
* 126 0
s 127
= 125 128
imp 129 10
all 130
imp 131 10
* 2 128
+ 133 123
= 4 134
imp 135 10
all 136
imp 137 10
imp 138 10
imp 132 139
imp 140 10
imp 64 141
imp 122 142
all 143
all 144
v n5
s 146
* 147 6
s 148
= 3 149
imp 150 10
all 151
imp 152 10
* 2 149
+ 154 0
= 14 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
imp 162 10
imp 145 163
imp 164 10
imp 165 10
imp 118 166
imp 167 10
imp 168 10
all 169
imp 170 10
imp 171 10
all 172
imp 173 10
* 4 6
+ 14 175
* 4 2
+ 0 177
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
all 183
imp 184 10
imp 174 185
all 186
all 187
imp 103 188
all 189
= 85 4
imp 191 10
all 192
imp 193 10
= 90 146
imp 195 10
all 196
imp 197 10
= 2 4
imp 96 199
imp 198 200
all 201
imp 202 10
imp 194 203
imp 204 10
= 90 4
imp 206 10
all 207
imp 208 10
imp 198 95
imp 209 210
all 211
+ 83 2
= 213 4
imp 214 10
all 215
imp 216 10
+ 83 6
= 218 0
imp 217 219
+ 4 2
= 221 83
imp 222 10
all 223
imp 224 10
= 6 82
imp 225 226
imp 227 10
imp 220 228
imp 229 10
* 6 33
s 231
+ 232 2
= 233 128
imp 234 10
all 235
imp 236 10
+ 133 231
= 4 238
imp 239 10
all 240
imp 241 10
imp 242 10
imp 237 243
imp 244 10
imp 64 245
imp 30 246
all 247
all 248
imp 23 10
imp 249 250
imp 251 10
imp 252 10
imp 118 253
imp 254 10
imp 255 10
all 256
imp 257 10
imp 258 10
all 259
imp 260 10
* 146 6
+ 14 262
* 146 2
+ 83 264
= 263 265
imp 266 10
all 267
imp 268 10
imp 269 10
all 270
imp 271 10
imp 261 272
imp 230 273
imp 212 274
imp 205 275
all 276
all 277
all 278
all 279
= 85 146
imp 281 10
all 282
imp 283 10
= 90 26
imp 285 10
all 286
imp 287 10
= 2 146
imp 96 289
imp 288 290
all 291
imp 292 10
imp 284 293
imp 294 10
imp 288 95
imp 198 296
all 297
= 213 146
imp 299 10
all 300
imp 301 10
+ 83 14
= 303 4
imp 302 304
+ 146 2
= 306 83
imp 307 10
all 308
imp 309 10
= 14 82
imp 310 311
imp 312 10
imp 305 313
imp 314 10
* 6 40
s 316
+ 317 2
= 318 128
imp 319 10
all 320
imp 321 10
+ 133 316
= 4 323
imp 324 10
all 325
imp 326 10
imp 327 10
imp 322 328
imp 329 10
imp 64 330
imp 122 331
all 332
all 333
+ 5 2
= 335 149
imp 336 10
all 337
imp 338 10
+ 154 4
= 14 340
imp 341 10
all 342
imp 343 10
imp 344 10
imp 339 345
imp 346 10
imp 347 10
imp 334 348
imp 349 10
imp 350 10
imp 118 351
imp 352 10
imp 353 10
all 354
imp 355 10
imp 356 10
all 357
imp 358 10
= 213 14
imp 360 10
all 361
imp 362 10
= 213 6
imp 363 364
+ 14 2
= 366 83
imp 367 10
all 368
imp 369 10
= 2 82
imp 370 371
imp 372 10
imp 365 373
imp 374 10
* 26 6
+ 14 376
* 26 2
+ 82 378
= 377 379
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 375 386
imp 359 387
imp 315 388
imp 298 389
imp 295 390
all 391
all 392
all 393
all 394
all 395
imp 396 10
imp 280 397
imp 398 10
imp 399 10
imp 190 400
imp 401 10
imp 402 10
imp 81 403
imp 404 10"
noncomputable def certificate : FermatStandalonePeanis.Proof :=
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
s 51
+ 747 1
* 51 5
s 749
= 748 750
imp 751 89
all 752
imp 753 89
* 1 750
+ 755 51
= 17 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 754 761
imp 762 89
s 542
= 184 764
imp 765 89
all 766
imp 767 89
* 5 549
s 769
+ 770 1
s 183
* 772 127
s 773
= 771 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 769
= 142 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
imp 355 787
imp 768 788
all 789
all 790
s 591
* 792 5
s 793
= 695 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 127
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
imp 807 89
imp 791 808
imp 809 89
imp 810 89
imp 763 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
= 184 549
imp 820 89
all 821
imp 822 89
* 5 720
s 824
+ 825 1
= 826 774
imp 827 89
all 828
imp 829 89
+ 779 824
= 142 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 830 836
imp 837 89
imp 355 838
imp 823 839
all 840
all 841
* 593 5
s 843
= 695 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 127
= 17 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 857 89
imp 842 858
imp 859 89
imp 860 89
imp 763 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
* 1 127
= 5 870
imp 871 89
imp 869 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 819 877
all 878
all 879
all 880
* 5 0
s 882
+ 883 1
= 884 774
imp 885 89
all 886
imp 887 89
+ 779 882
= 142 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 888 894
imp 895 89
imp 355 896
imp 768 897
all 898
all 899
imp 900 808
imp 901 89
imp 902 89
imp 763 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 206
all 912
all 913
+ 17 163
+ 17 268
= 915 916
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
all 923
all 924
= 184 0
imp 926 89
all 927
imp 928 89
* 5 394
s 930
+ 931 1
= 932 774
imp 933 89
all 934
imp 935 89
+ 779 930
= 142 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 355 944
imp 929 945
all 946
all 947
imp 763 89
imp 948 949
imp 950 89
imp 951 89
imp 763 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
* 183 720
s 962
= 7 963
imp 964 89
all 965
imp 966 89
v n9
* 1 963
+ 969 5
= 968 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 967 975
imp 976 89
imp 977 558
imp 541 978
all 979
all 980
= 184 127
imp 982 89
all 983
imp 984 89
= 394 673
imp 986 89
all 987
imp 988 89
imp 989 89
imp 671 990
imp 991 89
imp 992 558
imp 985 993
imp 981 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
imp 713 788
all 1003
all 1004
imp 709 89
imp 1005 1006
imp 1007 89
imp 1008 89
imp 763 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
* 127 394
s 1018
+ 1019 1
= 1020 794
imp 1021 89
all 1022
imp 1023 89
+ 799 1018
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 1032 89
imp 791 1033
imp 1034 89
imp 1035 89
imp 763 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1017 1044
all 1045
all 1046
all 1047
imp 1017 89
all 1049
imp 1050 89
all 1051
all 1052
* 394 5
+ 142 1054
* 394 1
+ 127 1056
= 1055 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
+ 127 1054
+ 17 1056
= 1065 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 1055 1066
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1073 1080
imp 1064 1081
all 1082
all 1083
all 1084
all 1085
= 246 750
imp 1087 89
all 1088
imp 1089 89
+ 755 0
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
= 7 0
imp 1099 89
all 1100
imp 1101 89
s 968
+ 1103 1
= 1104 394
imp 1105 89
all 1106
imp 1107 89
= 5 0
imp 1108 1109
+ 394 1
= 1111 968
imp 1112 89
all 1113
imp 1114 89
+ 720 127
v n12
= 1116 1117
v n17
= 184 1119
imp 1120 89
all 1121
imp 1122 89
* 183 5
s 1124
+ 1125 1
= 1126 774
imp 1127 89
all 1128
imp 1129 89
+ 779 1124
= 142 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 355 1138
imp 1123 1139
all 1140
all 1141
+ 593 1
v n15
s 1144
* 1145 5
s 1146
= 1143 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 394
= 17 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 89
imp 1142 1161
imp 1162 89
imp 1163 89
imp 763 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
v n13
= 184 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 1139
all 1178
all 1179
v n11
s 1181
* 1182 5
s 1183
= 592 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 142
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 89
imp 1180 1198
imp 1199 89
imp 1200 89
imp 763 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 184 720
imp 1210 89
all 1211
imp 1212 89
imp 1213 1139
all 1214
all 1215
* 764 5
s 1217
= 695 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 127
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1216 1232
imp 1233 89
imp 1234 89
imp 763 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
* 59 394
= 1244 17
imp 1245 89
imp 1243 1246
imp 1247 89
imp 1248 89
imp 1209 1249
imp 1250 89
imp 1251 89
imp 1172 1252
imp 1253 89
imp 1254 89
imp 1118 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1115 1269
imp 1270 89
imp 1110 1271
imp 1272 89
= 184 968
imp 1274 89
all 1275
imp 1276 89
* 5 1117
s 1278
+ 1279 1
= 1280 774
imp 1281 89
all 1282
imp 1283 89
+ 779 1278
= 142 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 355 1292
imp 1277 1293
all 1294
all 1295
s 549
* 1297 5
s 1298
= 695 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 127
= 17 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
imp 1296 1313
imp 1314 89
imp 1315 89
imp 763 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
= 17 59
imp 1325 89
imp 1324 1326
imp 1327 89
imp 1328 89
imp 1273 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
s 18
+ 1338 1
s 313
* 1340 142
s 1341
= 1339 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 18
= 394 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1337 1356
imp 1357 89
imp 1358 89
imp 499 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1102 1367
all 1368
imp 1369 89
imp 1098 1370
imp 1371 89
imp 1372 89
imp 1098 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
all 1381
all 1382
= 0 0
imp 201 1384
+ 142 127
= 1386 394
v n10
= 184 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 1139
all 1393
all 1394
s 720
* 1396 5
s 1397
= 1143 1398
imp 1399 89
all 1400
imp 1401 89
* 1 1398
+ 1403 394
= 17 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1402 1409
imp 1410 89
imp 1411 89
imp 1395 1412
imp 1413 89
imp 1414 89
imp 763 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1277 1139
all 1424
all 1425
= 592 1299
imp 1427 89
all 1428
imp 1429 89
+ 1304 142
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 1438 89
imp 1426 1439
imp 1440 89
imp 1441 89
imp 763 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
* 59 0
= 1451 17
imp 1452 89
imp 1243 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 1423 1459
imp 1460 89
imp 1461 89
imp 1387 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 219 1476
imp 1477 89
imp 1385 1478
imp 1479 89
imp 201 1480
all 1481
all 1482
imp 929 1139
all 1484
all 1485
imp 1486 949
imp 1487 89
imp 1488 89
imp 763 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 713 1139
all 1498
all 1499
imp 1500 1006
imp 1501 89
imp 1502 89
imp 763 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 768 1139
all 1512
all 1513
* 591 127
s 1515
+ 1516 1
= 1517 794
imp 1518 89
all 1519
imp 1520 89
+ 799 1515
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 1529 89
imp 1514 1530
imp 1531 89
imp 1532 89
imp 763 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1511 1541
all 1542
all 1543
imp 1511 89
all 1545
imp 1546 89
all 1547
+ 394 127
= 1549 542
= 184 1181
imp 1551 89
all 1552
imp 1553 89
imp 1554 1139
all 1555
all 1556
* 1103 5
s 1558
= 1143 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 394
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1557 1573
imp 1574 89
imp 1575 89
imp 763 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 592 1398
imp 1585 89
all 1586
imp 1587 89
+ 1403 142
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1395 1597
imp 1598 89
imp 1599 89
imp 763 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
* 59 142
= 1609 17
+ 1297 1
= 1611 542
imp 1612 89
all 1613
imp 1614 89
= 142 0
imp 1615 1616
+ 542 1
= 1618 549
imp 1619 89
all 1620
imp 1621 89
+ 968 127
= 1623 1388
= 184 1144
imp 1625 89
all 1626
imp 1627 89
imp 1628 1139
all 1629
all 1630
s 1173
* 1632 5
s 1633
= 1143 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 394
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 89
imp 1631 1648
imp 1649 89
imp 1650 89
imp 763 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
v n14
= 184 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 1139
all 1665
all 1666
s 1117
* 1668 5
s 1669
= 592 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 142
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 763 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
* 59 720
= 1696 17
imp 1697 89
imp 1243 1698
imp 1699 89
imp 1700 89
imp 1695 1701
imp 1702 89
imp 1703 89
imp 1659 1704
imp 1705 89
imp 1706 89
imp 1624 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1622 1721
imp 1722 89
imp 1617 1723
imp 1724 89
imp 1610 1725
imp 1243 1726
imp 1608 1727
imp 1584 1728
imp 1550 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
= 51 0
imp 1102 1738
+ 0 127
= 1740 142
= 1143 1299
imp 1742 89
all 1743
imp 1744 89
+ 1304 394
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 1753 89
imp 1426 1754
imp 1755 89
imp 1756 89
imp 763 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 592 750
imp 1766 89
all 1767
imp 1768 89
+ 755 142
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 1777 89
imp 1486 1778
imp 1779 89
imp 1780 89
imp 763 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
* 59 51
= 1790 17
imp 1791 89
imp 1243 1792
imp 1793 89
imp 1794 89
imp 1789 1795
imp 1796 89
imp 1797 89
imp 1765 1798
imp 1799 89
imp 1800 89
imp 1741 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 112 1815
imp 1816 89
imp 1739 1817
imp 1818 89
all 1819
imp 201 89
imp 1821 219
all 1822
all 1823
= 695 750
imp 1825 89
all 1826
imp 1827 89
+ 755 127
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1486 1837
imp 1838 89
imp 1839 89
imp 763 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 1 51
imp 1848 1849
all 1850
imp 1514 808
imp 1852 89
imp 1853 89
imp 763 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 823 1139
all 1863
all 1864
imp 1865 858
imp 1866 89
imp 1867 89
imp 763 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
* 183 1
= 5 1877
imp 1878 89
imp 1876 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1862 1884
all 1885
all 1886
= 592 844
imp 1888 89
all 1889
imp 1890 89
+ 849 142
= 17 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 89
imp 1865 1900
imp 1901 89
imp 1902 89
imp 763 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1876 119
imp 1911 1912
all 1913
all 1914
all 1915
imp 1243 1610
imp 1608 1917
imp 1584 1918
imp 1550 1919
imp 1725 1920
all 1921
all 1922
all 1923
all 1924
all 1925
all 1926
all 1927
+ 313 17
= 1929 142
= 1143 142
imp 1931 89
all 1932
imp 1933 89
imp 1934 1109
= 143 394
imp 1936 89
all 1937
imp 1938 89
+ 549 127
= 1940 720
= 1143 1184
imp 1942 89
all 1943
imp 1944 89
+ 1189 394
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 89
imp 1180 1954
imp 1955 89
imp 1956 89
imp 763 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
= 184 1117
imp 1966 89
all 1967
imp 1968 89
imp 1969 1139
all 1970
all 1971
s 1388
* 1973 5
s 1974
= 592 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 142
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
imp 1988 89
imp 1972 1989
imp 1990 89
imp 1991 89
imp 763 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 1249
imp 2001 89
imp 2002 89
imp 1965 2003
imp 2004 89
imp 2005 89
imp 1941 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1939 2020
imp 2021 89
imp 1935 2022
imp 2023 89
= 1143 591
imp 2025 89
all 2026
imp 2027 89
imp 2028 206
= 592 394
imp 2030 89
all 2031
imp 2032 89
+ 1297 127
= 2034 720
= 184 1668
imp 2036 89
all 2037
imp 2038 89
imp 2039 1139
all 2040
all 2041
s 1973
* 2043 5
s 2044
= 592 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 142
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 89
imp 2042 2059
imp 2060 89
imp 2061 89
imp 763 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 1610 89
imp 1243 2071
imp 2072 89
imp 2073 89
imp 2070 2074
imp 2075 89
imp 2076 89
imp 1965 2077
imp 2078 89
imp 2079 89
imp 2035 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2033 2094
imp 2095 89
imp 2029 2096
imp 2097 89
s 593
+ 2099 1
= 2100 591
imp 2101 89
all 2102
imp 2103 89
imp 2104 231
= 2034 1396
= 184 1632
imp 2107 89
all 2108
imp 2109 89
imp 2110 1139
all 2111
all 2112
s 1182
* 2114 5
s 2115
= 1143 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 394
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2113 2130
imp 2131 89
imp 2132 89
imp 763 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
+ 394 142
* 59 2142
= 2143 17
imp 2144 89
imp 1243 2145
imp 2146 89
imp 2147 89
imp 2070 2148
imp 2149 89
imp 2150 89
imp 2141 2151
imp 2152 89
imp 2153 89
imp 2106 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 597 2168
imp 2169 89
imp 2105 2170
imp 2171 89
imp 2098 2172
imp 2024 2173
imp 1930 2174
all 2175
all 2176
all 2177
all 2178
all 2179
imp 1511 259
all 2181
all 2182
= 695 17
imp 2184 89
all 2185
imp 2186 89
imp 2187 206
imp 1608 2074
imp 2189 89
imp 2190 89
imp 1584 2191
imp 2192 89
imp 2193 89
imp 1550 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 405 2208
imp 2209 89
imp 2188 2210
imp 2211 89
imp 2212 206
imp 2187 2213
all 2214
all 2215
all 2216
= 592 127
imp 2218 89
all 2219
imp 2220 89
imp 2221 1109
= 128 142
imp 2223 89
all 2224
imp 2225 89
+ 542 127
= 2227 549
= 1143 1975
imp 2229 89
all 2230
imp 2231 89
+ 1980 394
= 17 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
imp 2240 89
imp 1972 2241
imp 2242 89
imp 2243 89
imp 763 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
= 592 1559
imp 2253 89
all 2254
imp 2255 89
+ 1564 142
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 1557 2265
imp 2266 89
imp 2267 89
imp 763 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 1249
imp 2277 89
imp 2278 89
imp 2252 2279
imp 2280 89
imp 2281 89
imp 2228 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2226 2296
imp 2297 89
imp 2222 2298
imp 2299 89
imp 2221 206
imp 2276 2074
imp 2302 89
imp 2303 89
imp 2252 2304
imp 2305 89
imp 2306 89
imp 2228 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2226 2321
imp 2322 89
imp 2301 2323
imp 2324 89
imp 2325 119
imp 2300 2326
all 2327
all 2328
all 2329
all 2330
imp 195 1738
= 1386 142
imp 1450 1795
imp 2334 89
imp 2335 89
imp 1765 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 107 2353
imp 2354 89
imp 2332 2355
imp 2356 89
all 2357
= 592 313
imp 2359 89
all 2360
imp 2361 89
imp 2362 206
= 695 142
imp 2364 89
all 2365
imp 2366 89
+ 764 127
= 2368 549
= 184 1182
imp 2370 89
all 2371
imp 2372 89
imp 2373 1139
all 2374
all 2375
s 1103
* 2377 5
s 2378
= 592 2379
imp 2380 89
all 2381
imp 2382 89
* 1 2379
+ 2384 142
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 2376 2393
imp 2394 89
imp 2395 89
imp 763 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 2074
imp 2405 89
imp 2406 89
imp 2252 2407
imp 2408 89
imp 2409 89
imp 2369 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2367 2424
imp 2425 89
imp 2363 2426
imp 2427 89
+ 792 1
= 2429 313
imp 2430 89
all 2431
imp 2432 89
imp 2433 231
= 695 591
imp 2435 89
all 2436
imp 2437 89
= 2368 1297
= 1143 2045
imp 2440 89
all 2441
imp 2442 89
+ 2050 394
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 2042 2452
imp 2453 89
imp 2454 89
imp 763 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2404 2148
imp 2464 89
imp 2465 89
imp 2463 2466
imp 2467 89
imp 2468 89
imp 2439 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2438 2483
imp 2484 89
imp 2434 2485
imp 2486 89
imp 2428 2487
imp 2300 2488
all 2489
all 2490
all 2491
all 2492
imp 2212 89
all 2494
imp 2495 89
all 2496
all 2497
= 7 542
imp 2499 89
all 2500
imp 2501 89
+ 1668 1
= 2503 394
imp 2504 89
all 2505
imp 2506 89
imp 2507 1109
= 1111 1117
imp 2509 89
all 2510
imp 2511 89
= 1116 1144
v n20
= 184 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 1139
all 2519
all 2520
v n18
s 2522
* 2523 5
s 2524
= 1143 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 394
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2538 89
imp 2521 2539
imp 2540 89
imp 2541 89
imp 763 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 1252
imp 2551 89
imp 2552 89
imp 2513 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2512 2567
imp 2568 89
imp 2508 2569
imp 2570 89
* 5 1144
s 2572
+ 2573 1
= 2574 774
imp 2575 89
all 2576
imp 2577 89
+ 779 2572
= 142 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 355 2586
imp 1277 2587
all 2588
all 2589
imp 2590 1313
imp 2591 89
imp 2592 89
imp 763 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 1326
imp 2602 89
imp 2603 89
imp 2571 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 1356
imp 2613 89
imp 2614 89
imp 499 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2502 2623
all 2624
imp 2625 89
imp 1899 2626
imp 2627 89
imp 2628 89
imp 1098 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 1611 394
imp 2638 89
all 2639
imp 2640 89
imp 2641 1109
= 1111 549
imp 2643 89
all 2644
imp 2645 89
= 1116 1388
imp 1659 1252
imp 2648 89
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2646 2664
imp 2665 89
imp 2642 2666
imp 2667 89
* 5 1388
s 2669
+ 2670 1
= 2671 774
imp 2672 89
all 2673
imp 2674 89
+ 779 2669
= 142 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2682 89
imp 355 2683
imp 1277 2684
all 2685
all 2686
imp 2687 1313
imp 2688 89
imp 2689 89
imp 763 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 1326
imp 2699 89
imp 2700 89
imp 2668 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
s 1386
+ 2710 1
* 2099 5
s 2712
= 2711 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 1386
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
= 7 764
imp 2727 89
all 2728
imp 2729 89
imp 2730 2623
all 2731
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 89
imp 1098 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2709 2744
imp 2637 2745
all 2746
all 2747
all 2748
all 2749
all 2750
= 7 394
imp 2752 89
all 2753
imp 2754 89
+ 1182 1
= 2756 394
imp 2757 89
all 2758
imp 2759 89
imp 2760 1109
= 1111 1181
imp 2762 89
all 2763
imp 2764 89
= 1116 1660
v n19
= 184 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 1139
all 2772
all 2773
s 1119
* 2775 5
s 2776
= 1143 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 394
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2774 2791
imp 2792 89
imp 2793 89
imp 763 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 1252
imp 2803 89
imp 2804 89
imp 2766 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2765 2819
imp 2820 89
imp 2761 2821
imp 2822 89
* 5 1660
s 2824
+ 2825 1
= 2826 774
imp 2827 89
all 2828
imp 2829 89
+ 779 2824
= 142 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 355 2838
imp 1277 2839
all 2840
all 2841
imp 2842 1313
imp 2843 89
imp 2844 89
imp 763 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 1326
imp 2854 89
imp 2855 89
imp 2823 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 1356
imp 2865 89
imp 2866 89
imp 499 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2755 2875
all 2876
imp 2877 89
imp 709 2878
imp 2879 89
imp 2880 89
imp 1098 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
all 2892
all 2893
all 2894
= 7 593
imp 2896 89
all 2897
imp 2898 89
imp 2899 2875
all 2900
imp 2901 89
imp 807 2902
imp 2903 89
imp 2904 89
imp 1098 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
= 592 1218
imp 2914 89
all 2915
imp 2916 89
+ 1223 142
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
= 7 549
imp 2926 89
all 2927
imp 2928 89
+ 1632 1
= 2930 394
imp 2931 89
all 2932
imp 2933 89
imp 2934 1109
= 1111 1173
imp 2936 89
all 2937
imp 2938 89
v n16
= 1116 2940
v n21
= 184 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 1139
all 2947
all 2948
s 2767
* 2950 5
s 2951
= 1143 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 394
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2949 2966
imp 2967 89
imp 2968 89
imp 763 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 1252
imp 2978 89
imp 2979 89
imp 2941 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2939 2994
imp 2995 89
imp 2935 2996
imp 2997 89
* 5 2940
s 2999
+ 3000 1
= 3001 774
imp 3002 89
all 3003
imp 3004 89
+ 779 2999
= 142 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 355 3013
imp 1277 3014
all 3015
all 3016
imp 3017 1313
imp 3018 89
imp 3019 89
imp 763 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 1326
imp 3029 89
imp 3030 89
imp 2998 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 1356
imp 3040 89
imp 3041 89
imp 499 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2929 3050
all 3051
imp 3052 89
imp 2925 3053
imp 3054 89
imp 3055 89
imp 1098 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 1396 1
= 3065 542
imp 3066 89
all 3067
imp 3068 89
imp 3069 1109
= 1618 720
imp 3071 89
all 3072
imp 3073 89
= 1623 1181
= 184 2940
imp 3076 89
all 3077
imp 3078 89
imp 3079 1139
all 3080
all 3081
s 1660
* 3083 5
s 3084
= 1143 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 394
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 89
imp 3082 3099
imp 3100 89
imp 3101 89
imp 763 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 1695 1249
imp 3111 89
imp 3112 89
imp 3110 3113
imp 3114 89
imp 3115 89
imp 3075 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3074 3130
imp 3131 89
imp 3070 3132
imp 3133 89
* 5 1181
s 3135
+ 3136 1
= 3137 774
imp 3138 89
all 3139
imp 3140 89
+ 779 3135
= 142 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 355 3149
imp 1392 3150
all 3151
all 3152
= 695 1398
imp 3154 89
all 3155
imp 3156 89
+ 1403 127
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 3165 89
imp 3153 3166
imp 3167 89
imp 3168 89
imp 763 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 1326
imp 3178 89
imp 3179 89
imp 3134 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
= 17 8
imp 3189 89
imp 3188 3190
imp 3191 89
imp 3192 89
imp 3064 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 2913 3201
all 3202
all 3203
all 3204
all 3205
* 5 542
s 3207
+ 3208 1
= 3209 774
imp 3210 89
all 3211
imp 3212 89
+ 779 3207
= 142 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3213 3219
imp 3220 89
imp 355 3221
imp 929 3222
all 3223
all 3224
imp 3225 1837
imp 3226 89
imp 3227 89
imp 763 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 1849
all 3237
all 3238
imp 842 1900
imp 3240 89
imp 3241 89
imp 763 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 869 119
imp 3250 3251
all 3252
all 3253
all 3254
all 3255
+ 1973 1
= 3257 394
imp 3258 89
all 3259
imp 3260 89
imp 3261 1109
= 1111 1388
imp 3263 89
all 3264
imp 3265 89
= 1116 1173
= 184 2522
imp 3268 89
all 3269
imp 3270 89
imp 3271 1139
all 3272
all 3273
s 2940
* 3275 5
s 3276
= 1143 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 394
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 89
imp 3274 3291
imp 3292 89
imp 3293 89
imp 763 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 1252
imp 3303 89
imp 3304 89
imp 3267 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3266 3319
imp 3320 89
imp 3262 3321
imp 3322 89
* 5 1173
s 3324
+ 3325 1
= 3326 774
imp 3327 89
all 3328
imp 3329 89
+ 779 3324
= 142 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 355 3338
imp 1277 3339
all 3340
all 3341
imp 3342 1313
imp 3343 89
imp 3344 89
imp 763 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 1326
imp 3354 89
imp 3355 89
imp 3323 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 1356
imp 3365 89
imp 3366 89
imp 499 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 1102 3375
all 3376
imp 3377 89
imp 1836 3378
imp 3379 89
imp 3380 89
imp 1098 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 206
all 3390
all 3391
all 3392
= 1143 0
imp 3394 89
all 3395
imp 3396 89
imp 3397 1109
= 2 394
imp 3399 89
all 3400
imp 3401 89
= 1740 720
imp 1789 1249
imp 3404 89
imp 3405 89
imp 1965 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3402 3423
imp 3424 89
imp 3398 3425
imp 3426 89
imp 929 839
all 3428
all 3429
imp 3430 1837
imp 3431 89
imp 3432 89
imp 763 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 1326
imp 3442 89
imp 3443 89
imp 3427 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 1849
all 3453
all 3454
all 3455
* 747 5
s 3457
= 695 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 127
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
= 7 51
imp 3472 89
all 3473
imp 3474 89
imp 3475 3375
all 3476
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 1098 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 1849
all 3490
all 3491
all 3492
= 17 0
imp 2104 3494
* 59 542
= 3496 17
imp 3497 89
imp 1243 3498
imp 3499 89
imp 3500 89
imp 2070 3501
imp 3502 89
imp 3503 89
imp 2141 3504
imp 3505 89
imp 3506 89
imp 2106 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 597 3521
imp 3522 89
imp 3495 3523
imp 3524 89
imp 2098 3189
imp 2024 3526
imp 3525 3527
all 3528
all 3529
all 3530
all 3531
all 3532
= 184 1297
imp 3534 89
all 3535
imp 3536 89
imp 3537 839
all 3538
all 3539
= 695 2713
imp 3541 89
all 3542
imp 3543 89
+ 2718 127
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 3540 3553
imp 3554 89
imp 3555 89
imp 763 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
* 5 127
= 1 3565
imp 3564 3566
imp 3250 3567
all 3568
all 3569
all 3570
all 3571
s 1396
+ 3573 1
= 3574 764
imp 3575 89
all 3576
imp 3577 89
imp 3578 1109
+ 764 1
= 3580 1396
imp 3581 89
all 3582
imp 3583 89
+ 1103 127
= 3585 1182
= 184 3275
imp 3587 89
all 3588
imp 3589 89
imp 3590 1139
all 3591
all 3592
s 3083
* 3594 5
s 3595
= 1143 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 394
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3609 89
imp 3593 3610
imp 3611 89
imp 3612 89
imp 763 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 184 3083
imp 3622 89
all 3623
imp 3624 89
imp 3625 1139
all 3626
all 3627
s 1668
* 3629 5
s 3630
= 592 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 142
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3628 3645
imp 3646 89
imp 3647 89
imp 763 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 1249
imp 3657 89
imp 3658 89
imp 3621 3659
imp 3660 89
imp 3661 89
imp 3586 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3584 3676
imp 3677 89
imp 3579 3678
imp 3679 89
= 184 1973
imp 3681 89
all 3682
imp 3683 89
imp 3684 3150
all 3685
all 3686
* 3573 5
s 3688
= 695 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 127
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 89
imp 3687 3703
imp 3704 89
imp 3705 89
imp 763 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
= 142 59
imp 3715 89
imp 3714 3716
imp 3717 89
imp 3718 89
imp 3680 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 3065 764
imp 3728 89
all 3729
imp 3730 89
imp 3731 1109
= 3580 720
imp 3733 89
all 3734
imp 3735 89
= 3585 1181
imp 3110 3659
imp 3738 89
imp 3739 89
imp 3737 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3736 3754
imp 3755 89
imp 3732 3756
imp 3757 89
= 127 59
imp 3759 89
imp 3714 3760
imp 3761 89
imp 3762 89
imp 3758 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
* 142 1
+ 5 3772
= 17 3773
imp 3188 3774
imp 3771 3775
imp 3727 3776
all 3777
all 3778
all 3779
all 3780
all 3781
all 3782
s 764
* 3784 5
s 3785
= 1143 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 394
= 17 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
= 7 1297
imp 3800 89
all 3801
imp 3802 89
s 1632
+ 3804 1
= 3805 394
imp 3806 89
all 3807
imp 3808 89
imp 3809 1109
= 1111 1632
imp 3811 89
all 3812
imp 3813 89
= 1116 3275
s 2942
= 184 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 1139
all 3821
all 3822
s 2950
* 3824 5
s 3825
= 1143 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 394
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3823 3840
imp 3841 89
imp 3842 89
imp 763 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 1252
imp 3852 89
imp 3853 89
imp 3815 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3814 3868
imp 3869 89
imp 3810 3870
imp 3871 89
imp 3872 3031
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 1356
imp 3881 89
imp 3882 89
imp 499 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3803 3891
all 3892
imp 3893 89
imp 3799 3894
imp 3895 89
imp 3896 89
imp 1098 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 592 3786
imp 3906 89
all 3907
imp 3908 89
+ 3791 142
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3803 3050
all 3918
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3922 89
imp 1098 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 1231 3053
imp 3932 89
imp 3933 89
imp 1098 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 3774
imp 3931 3943
imp 3905 3944
all 3945
all 3946
all 3947
all 3948
all 3949
all 3950
imp 857 2626
imp 3952 89
imp 3953 89
imp 1098 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 119
imp 2637 3963
all 3964
all 3965
all 3966
all 3967
all 3968
= 592 17
imp 3970 89
all 3971
imp 3972 89
= 3580 142
imp 3974 89
all 3975
imp 3976 89
imp 3977 1109
= 143 542
imp 3979 89
all 3980
imp 3981 89
= 1940 968
= 1143 1670
imp 3984 89
all 3985
imp 3986 89
+ 1675 394
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 1667 3996
imp 3997 89
imp 3998 89
imp 763 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 2003
imp 4008 89
imp 4009 89
imp 3983 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3982 4024
imp 4025 89
imp 3978 4026
imp 4027 89
* 5 968
s 4029
+ 4030 1
= 4031 774
imp 4032 89
all 4033
imp 4034 89
+ 779 4029
= 142 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
imp 355 4043
imp 1213 4044
all 4045
all 4046
imp 4047 1232
imp 4048 89
imp 4049 89
imp 763 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 1326
imp 4059 89
imp 4060 89
imp 4028 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 206
imp 3973 4070
all 4071
all 4072
all 4073
all 4074
imp 1273 2856
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 1356
imp 4084 89
imp 4085 89
imp 499 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 2899 4094
all 4095
imp 4096 89
imp 807 4097
imp 4098 89
imp 4099 89
imp 1098 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
* 5 1297
s 4109
+ 4110 1
= 4111 774
imp 4112 89
all 4113
imp 4114 89
+ 779 4109
= 142 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4115 4121
imp 4122 89
imp 355 4123
imp 713 4124
all 4125
all 4126
imp 4127 1006
imp 4128 89
imp 4129 89
imp 763 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4108 4138
all 4139
all 4140
all 4141
+ 148 1054
+ 127 17
+ 4144 1056
= 4143 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 1064 4152
all 4153
all 4154
all 4155
all 4156
+ 17 142
+ 4158 1054
+ 17 127
+ 4160 1056
= 4159 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 1064 4168
all 4169
all 4170
all 4171
all 4172
* 542 5
+ 394 4174
* 542 1
+ 142 4176
= 4175 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
+ 127 4174
+ 17 4176
= 4185 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
+ 1549 4174
+ 148 4176
= 4194 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4193 4202
imp 4184 4203
all 4204
all 4205
all 4206
all 4207
all 4208
= 70 5
imp 4210 89
all 4211
imp 4212 89
+ 0 268
= 915 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4213 4221
all 4222
all 4223
imp 405 216
imp 132 206
imp 4226 89
imp 4225 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
all 4232
all 4233
imp 231 89
all 4235
imp 4236 89
imp 4237 206
all 4238
imp 298 298
imp 102 4240
all 4241
imp 4242 89
imp 92 4243
imp 4244 89
imp 4245 89
imp 102 4246
imp 4247 89
all 4248
+ 69 1
= 4250 127
imp 4251 89
imp 453 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 259 4260
all 4261
all 4262
= 1 127
imp 3494 4264
+ 268 5
= 4266 142
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 453 4271
imp 4272 89
imp 523 4273
imp 4274 89
imp 4265 4275
imp 4276 89
imp 4254 4277
all 4278
all 4279
all 4280
all 4281
= 1 17
imp 1109 4283
+ 70 5
= 4285 127
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 409 4290
imp 4291 89
imp 255 4292
imp 4293 89
imp 4284 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
all 4299
all 4300
imp 446 298
imp 527 4302
all 4303
imp 4304 89
imp 298 4305
imp 4306 89
imp 4307 89
imp 446 4308
imp 4309 89
imp 527 298
imp 446 4311
all 4312
imp 4313 89
imp 446 4314
imp 4315 89
imp 4316 89
imp 298 4317
imp 4318 89
imp 4310 4319
all 4320
all 4321
all 4322
= 268 18
imp 4324 89
all 4325
imp 4326 89
= 268 5
imp 4328 89
all 4329
imp 4330 89
imp 4327 4331
imp 272 4332
all 4333
all 4334
all 4335
imp 4327 272
imp 4331 4337
all 4338
all 4339
all 4340
imp 4221 4213
all 4342
all 4343
* 142 5
+ 127 4345
+ 17 3772
= 4346 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
+ 17 4345
+ 127 3772
= 4355 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4354 4363
all 4364
all 4365
all 4366
= 3772 127
imp 4368 89
all 4369
imp 4370 89
imp 4354 1073
imp 4371 4372
all 4373
all 4374
all 4375
all 4376
imp 398 298
imp 527 4378
all 4379
imp 4380 89
imp 527 4381
imp 4382 89
imp 4383 89
imp 446 4384
imp 4385 89
imp 446 4378
all 4387
imp 4388 89
imp 527 4389
imp 4390 89
imp 4391 89
imp 298 4392
imp 4393 89
imp 4386 4394
imp 1064 4395
all 4396
all 4397
all 4398
all 4399
imp 3494 1109
= 7 142
imp 4402 89
all 4403
imp 4404 89
+ 378 1
= 4406 142
imp 4407 89
imp 4405 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 523 4413
imp 4414 89
imp 4401 4415
imp 4416 89
imp 4254 4417
all 4418
all 4419
all 4420
all 4421
imp 1109 206
imp 255 4257
imp 4424 89
imp 4423 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
all 4430
all 4431
= 695 394
imp 4433 89
all 4434
imp 4435 89
* 142 127
+ 4437 17
= 4438 394
imp 4439 89
imp 4436 4440
imp 4441 89
+ 4345 1
= 4443 394
imp 4444 89
imp 2755 4445
imp 4446 89
= 127 5
= 17 1
imp 4449 89
imp 4448 4450
imp 4451 89
imp 4447 4452
imp 4442 4453
all 4454
all 4455
all 4456
all 4457
all 4458
all 4459
imp 4277 4254
imp 4417 4461
imp 523 4462
all 4463
all 4464
all 4465
all 4466
imp 4277 4251
imp 4417 4468
all 4469
all 4470
all 4471
all 4472
+ 142 268
= 915 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4296 4481
all 4482
all 4483
all 4484
= 127 0
= 5 17
imp 4486 4487
= 184 142
imp 4489 89
all 4490
imp 4491 89
+ 3772 17
= 4493 127
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 389 4500
imp 4501 89
imp 4488 4502
imp 4503 89
imp 398 4311
all 4505
imp 4506 89
imp 446 4507
imp 4508 89
imp 4509 89
imp 527 4510
imp 4511 89
imp 4394 4512
imp 4504 4513
all 4514
all 4515
all 4516
all 4517
imp 4310 89
all 4519
imp 4520 89
imp 405 4521
all 4522
all 4523
all 4524
all 4521
all 4526
imp 4213 4331
imp 272 4528
all 4529
all 4530
all 4531
* 378 1
= 4533 163
imp 4534 89
all 4535
imp 4536 89
imp 4213 4537
all 4538
all 4539
all 4540
imp 3494 89
imp 4537 4213
imp 4542 4543
all 4544
all 4545
all 4546
= 268 394
imp 4548 89
all 4549
imp 4550 89
= 268 142
imp 4552 89
all 4553
imp 4554 89
= 59 542
imp 4556 89
all 4557
imp 4558 89
imp 398 527
imp 4559 4560
all 4561
imp 4562 89
imp 4555 4563
imp 4564 89
imp 4565 89
imp 4551 4566
imp 4567 89
* 17 394
= 59 4569
imp 4570 89
all 4571
imp 4572 89
* 17 142
= 59 4574
imp 4575 89
all 4576
imp 4577 89
* 17 127
= 59 4579
imp 4580 89
all 4581
imp 4582 89
imp 4578 4583
imp 4573 4584
imp 4568 4585
all 4586
all 4587
all 4588
all 4589
all 4590
imp 119 4213
all 4592
all 4593
imp 298 1849
imp 446 4595
all 4596
= 55 17
imp 4598 89
all 4599
imp 4600 89
= 59 51
imp 4602 89
all 4603
imp 4604 89
imp 298 4605
imp 446 4606
all 4607
imp 4608 89
imp 97 4609
imp 4610 89
imp 4611 89
imp 4601 4612
imp 4613 89
imp 4597 4614
all 4615
all 4616
imp 446 1849
imp 298 4618
all 4619
= 59 378
imp 4621 89
all 4622
imp 4623 89
imp 4624 446
imp 446 4624
imp 4626 89
imp 4625 4627
imp 4628 89
imp 4620 4629
all 4630
all 4631
all 4632
imp 207 123
imp 4213 4634
all 4635
all 4636
= 48 5
imp 4638 89
all 4639
imp 4640 89
imp 4641 206
all 4642
imp 298 119
imp 4213 4644
all 4645
all 4646
imp 4605 1849
all 4648
= 748 5
imp 4650 89
all 4651
imp 4652 89
imp 1849 89
= 1 5
imp 4654 4655
imp 298 4656
all 4657
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4605 89
imp 4661 4662
all 4663
imp 527 1849
imp 298 4665
all 4666
imp 4624 298
imp 298 4624
imp 4669 89
imp 4668 4670
imp 4671 89
imp 4667 4672
all 4673
all 4674
all 4675
imp 4331 132
imp 1511 4677
all 4678
all 4679
imp 4661 4680
all 4681
imp 1511 4213
imp 255 4683
all 4684
all 4685
+ 720 542
= 184 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 1139
all 4692
all 4693
+ 542 142
s 4695
* 4696 5
s 4697
= 695 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 127
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 89
imp 4694 4712
imp 4713 89
imp 4714 89
imp 763 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 4331
all 4724
all 4725
imp 1511 4726
all 4727
all 4728
imp 2925 89
imp 1216 4730
imp 4731 89
imp 4732 89
imp 763 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 1876 4213
imp 4741 4742
all 4743
all 4744
imp 123 4745
all 4746
all 4747
imp 1511 4331
all 4749
imp 123 4750
imp 255 4751
all 4752
all 4753
= 748 394
imp 4755 89
all 4756
imp 4757 89
= 1 394
imp 4654 4759
imp 4559 4760
all 4761
imp 4762 89
imp 4758 4763
imp 4764 89
= 1111 17
imp 4766 89
all 4767
imp 4768 89
= 4144 5
imp 4492 206
= 143 17
imp 4772 89
all 4773
imp 4774 89
= 1940 394
imp 2000 2074
imp 4777 89
imp 4778 89
imp 1423 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4775 4796
imp 4797 89
imp 4771 4798
imp 4799 89
= 1056 5
imp 4801 89
all 4802
imp 4803 89
imp 4800 4804
imp 4770 4805
imp 4769 4806
imp 4436 4807
imp 2033 4808
imp 4765 4809
all 4810
all 4811
all 4812
all 4813
all 4814
= 748 127
imp 4816 89
all 4817
imp 4818 89
imp 4654 4264
imp 527 4820
all 4821
imp 4822 89
imp 4819 4823
imp 4824 89
imp 132 120
imp 405 206
imp 4827 89
imp 4826 4828
imp 4829 89
imp 4830 4405
all 4831
imp 985 206
= 2227 394
imp 1423 2304
imp 4835 89
imp 4836 89
imp 4834 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 132 4851
imp 4852 89
imp 4833 4853
imp 4854 89
= 3772 5
imp 4856 89
all 4857
imp 4858 89
imp 4855 4859
all 4860
imp 136 4861
imp 4832 4862
imp 985 4863
imp 4825 4864
all 4865
all 4866
all 4867
= 748 17
imp 4869 89
all 4870
imp 4871 89
imp 4654 4283
imp 446 4873
all 4874
imp 4875 89
imp 4872 4876
imp 4877 89
imp 2212 4331
all 4879
imp 409 4880
imp 207 4881
imp 4878 4882
all 4883
all 4884
= 748 142
imp 4886 89
all 4887
imp 4888 89
= 1 142
imp 4654 4890
imp 398 4891
all 4892
imp 4893 89
imp 4889 4894
imp 4895 89
imp 4069 4859
imp 4492 4897
imp 255 4898
imp 4896 4899
all 4900
all 4901
all 4902
all 4903
+ 17 1054
+ 51 1056
= 4905 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 2913 4913
all 4914
imp 453 4915
all 4916
imp 4878 4917
all 4918
all 4919
= 184 17
imp 4921 89
all 4922
imp 4923 89
imp 4924 206
= 25 17
imp 4926 89
all 4927
imp 4928 89
= 1549 394
imp 1423 2191
imp 4931 89
imp 4932 89
imp 4930 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4929 4947
imp 4948 89
imp 4925 4949
imp 4950 89
imp 4951 1849
all 4952
all 4953
= 3580 542
imp 4955 89
all 4956
imp 4957 89
imp 4958 1109
= 1618 542
imp 4960 89
all 4961
imp 4962 89
= 1623 968
imp 4007 3113
imp 4965 89
imp 4966 89
imp 4964 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4963 4981
imp 4982 89
imp 4959 4983
imp 4984 89
imp 1392 4044
all 4986
all 4987
imp 4988 3166
imp 4989 89
imp 4990 89
imp 763 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 3760
imp 5000 89
imp 5001 89
imp 4985 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 1213 788
all 5011
all 5012
imp 5013 1232
imp 5014 89
imp 5015 89
imp 763 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 119
imp 5010 5025
all 5026
all 5027
all 5028
all 5029
imp 1213 4124
all 5031
all 5032
imp 5033 4730
imp 5034 89
imp 5035 89
imp 763 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
+ 183 1056
= 1065 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5024 5052
imp 5044 5053
imp 4896 5054
all 5055
all 5056
all 5057
all 5058
imp 823 3222
all 5060
all 5061
imp 5062 858
imp 5063 89
imp 5064 89
imp 763 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 4363
all 5074
all 5075
imp 4661 5076
all 5077
imp 4168 1064
all 5079
all 5080
all 5081
all 5082
+ 4144 3772
= 4346 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 4331
imp 4331 5091
imp 5093 89
imp 5092 5094
imp 5095 89
all 5096
all 5097
all 5098
imp 1064 4859
imp 4859 1064
imp 5101 89
imp 5100 5102
imp 5103 89
imp 120 5104
all 5105
all 5106
all 5107
all 5108
+ 1018 4174
* 127 142
+ 5111 4176
= 5110 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
= 4176 163
imp 5120 89
all 5121
imp 5122 89
imp 5123 4213
all 5124
+ 394 69
+ 142 70
= 5126 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5125 5134
imp 5119 5135
all 5136
all 5137
all 5138
all 5139
all 5140
imp 398 4595
all 5142
+ 4574 1054
+ 4579 1056
= 5144 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 1064
imp 5143 5153
all 5154
all 5155
all 5156
all 5157
imp 4371 89
+ 51 5
= 5160 127
imp 389 5161
= 143 51
imp 5163 89
all 5164
imp 5165 89
imp 5166 1109
imp 5167 89
imp 5162 5168
imp 5169 89
imp 1017 4913
imp 5170 5171
imp 5159 5172
imp 4896 5173
all 5174
all 5175
all 5176
all 5177
imp 4213 89
imp 4597 5179
imp 5179 4597
imp 5181 89
imp 5180 5182
imp 5183 89
imp 4878 5184
all 5185
all 5186
imp 4597 4620
all 5188
all 5189
imp 398 1849
imp 527 5191
all 5192
imp 5193 5172
imp 4896 5194
all 5195
all 5196
all 5197
all 5198
imp 4830 4859
all 5200
imp 4354 5201
all 5202
all 5203
all 5204
imp 4559 1849
imp 398 5206
all 5207
= 246 394
imp 5209 89
all 5210
imp 5211 89
+ 51 17
= 5213 142
imp 5212 5214
= 1111 51
imp 5216 89
all 5217
imp 5218 89
imp 5219 3494
imp 5220 89
imp 5215 5221
imp 5222 89
imp 255 256
= 25 51
imp 5225 89
all 5226
imp 5227 89
imp 5228 206
imp 5229 89
imp 5224 5230
imp 5231 89
+ 17 4174
+ 0 4176
= 5233 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5232 5241
imp 3250 5242
imp 5223 5243
imp 5208 5244
imp 4765 5245
all 5246
all 5247
all 5248
all 5249
all 5250
imp 5251 89
imp 5199 5252
imp 5253 89
imp 5254 89
imp 5078 5255
imp 5256 89
hyp
mp 746 5258 5258
mp 5078 5258 5258
mp 5199 5258 5258
mp 5251 5261 5258
intro 5262
mp 5254 5260 5263
intro 5264
mp 5257 5259 5265
intro 5266
intro 5267
= 4176 5
imp 5269 89
all 5270
imp 5271 89
* 549 5
+ 17 5273
* 549 1
+ 0 5275
= 5274 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5272 5283
spec 4223 142 5258
spec 5284 1 5285
imp 523 252
= 128 51
imp 5288 89
all 5289
imp 5290 89
imp 5291 206
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 5272
+ 51 4174
+ 127 4176
= 5297 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
+ 51 5273
+ 17 5275
= 5306 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
= 5275 5
imp 5315 89
all 5316
imp 5317 89
imp 5232 5318
all 5319
imp 5314 5320
* 720 5
+ 127 5322
* 720 1
+ 17 5324
= 5323 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
= 5324 5
imp 5333 89
all 5334
imp 5335 89
imp 4830 5336
all 5337
imp 5332 5338
all 5339
spec 5204 142 5258
spec 5340 51 5341
spec 5321 5 5342
+ 51 4176
= 4185 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
+ 142 5273
= 5352 5307
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
+ 142 5275
= 5274 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5359 5367
+ 17 5322
+ 127 5324
= 5369 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5332 5377
all 5378
spec 4366 142 5258
spec 5379 5 5380
spec 5368 51 5381
= 748 542
imp 5383 89
all 5384
imp 5385 89
= 59 549
imp 5387 89
all 5388
imp 5389 89
= 1 542
imp 4654 5391
imp 5390 5392
all 5393
imp 5394 89
imp 5386 5395
imp 5396 89
imp 5390 1849
imp 4559 5398
all 5399
= 246 542
imp 5401 89
all 5402
imp 5403 89
+ 51 127
= 5405 394
imp 5404 5406
= 1618 51
imp 5408 89
all 5409
imp 5410 89
imp 5411 4486
imp 5412 89
imp 5407 5413
imp 5414 89
+ 51 5275
= 5274 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 4058 5423
imp 5415 5424
imp 5400 5425
imp 5397 5426
= 748 549
imp 5428 89
all 5429
imp 5430 89
= 59 720
imp 5432 89
all 5433
imp 5434 89
= 1 549
imp 4654 5436
imp 5435 5437
all 5438
imp 5439 89
imp 5431 5440
imp 5441 89
imp 5435 1849
imp 5390 5443
all 5444
= 246 549
imp 5446 89
all 5447
imp 5448 89
= 5160 542
imp 5449 5450
+ 549 1
= 5452 51
imp 5453 89
all 5454
imp 5455 89
imp 5456 1109
imp 5457 89
imp 5451 5458
imp 5459 89
imp 713 2684
all 5461
all 5462
imp 5463 1006
imp 5464 89
imp 5465 89
imp 763 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
+ 51 5324
= 5369 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5474 5482
imp 5460 5483
imp 5445 5484
imp 5442 5485
all 5486
= 748 720
imp 5488 89
all 5489
imp 5490 89
= 59 968
imp 5492 89
all 5493
imp 5494 89
= 1 720
imp 4654 5496
imp 5495 5497
all 5498
imp 5499 89
imp 5491 5500
imp 5501 89
imp 5495 1849
imp 527 5503
all 5504
= 246 720
imp 5506 89
all 5507
imp 5508 89
= 5160 549
imp 5509 5510
+ 720 1
= 5512 51
imp 5513 89
all 5514
imp 5515 89
imp 5516 1109
imp 5517 89
imp 5511 5518
imp 5519 89
* 968 5
+ 17 5521
* 968 1
+ 51 5523
= 5522 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 1017 5531
imp 5520 5532
imp 5505 5533
imp 5502 5534
all 5535
all 5536
spec 5198 142 5258
spec 5537 127 5538
spec 5487 17 5539
spec 5427 5 5540
mp 4765 5541 5258
mp 5208 5542 5258
mp 5223 5543 5258
mp 3250 5544 5258
mp 5351 5382 5545
mp 5305 5343 5546
spec 5296 1 5547
mp 5232 5548 5258
mp 4804 5286 5549
intro 5550
intro 5551
intro 5552
intro 5553
intro 5554
gen 5555
gen 5556
gen 5557
gen 5558
gen 5559
mp 5251 5268 5560
intro 5561
imp 132 89
mp 4827 5258 5258
intro 5564
intro 5565
mp 4829 5258 5566
intro 5567
dne 5568
imp 665 89
imp 5570 393
spec 221 17 5258
spec 5571 5 5572
mp 5563 5573 5258
mp 405 5569 5574
refl 1
law 5576
subst 4655 1 0 5575 5577
spec 102 127 5258
subst 4804 0 1 5578 5579
mp 4859 5258 5580
intro 5581
+ 148 1056
= 1055 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 4859
imp 4859 5590
imp 5592 89
imp 5591 5593
+ 394 17
+ 5595 4176
= 4175 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 4804
imp 4804 5603
imp 5605 89
imp 5604 5606
imp 5607 89
+ 127 5273
+ 4144 5275
= 5609 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 5272
imp 5272 5617
imp 5619 89
imp 5618 5620
imp 5621 89
all 5622
spec 5098 127 5258
spec 5623 17 5624
spec 5608 1 5625
mp 5591 5258 5258
intro 5627
intro 5628
mp 5594 5626 5629
intro 5630
dne 5631
= 4175 4186
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
= 1 150
mp 4826 5258 5258
intro 5641
intro 5642
mp 4829 5258 5643
intro 5644
dne 5645
mp 132 5646 5258
refl 25
law 5648
subst 5640 25 5 5647 5649
subst 5639 5 25 5650 5258
mp 5590 5632 5651
mp 4859 5258 5652
intro 5653
mp 5563 5582 5654
intro 5655
dne 5656
intro 5657
gen 5658
intro 5659
gen 5660
gen 5661
gen 5662
mp 5205 5562 5663
intro 5664
= 1056 142
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
= 5233 5344
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 869 5677
imp 5223 5678
imp 5670 5679
imp 4765 5680
= 4176 394
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
= 5160 394
imp 5404 5687
imp 5411 1109
imp 5689 89
imp 5688 5690
imp 5691 89
imp 713 4044
all 5693
all 5694
imp 5695 1006
imp 5696 89
imp 5697 89
imp 763 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 5423
imp 5692 5707
imp 5686 5708
imp 5397 5709
all 5710
= 5275 127
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 1017 5482
imp 5460 5717
imp 5716 5718
imp 5442 5719
all 5720
all 5721
spec 5177 127 5258
spec 5722 17 5723
spec 5711 5 5724
spec 5681 1 5725
mp 4896 5726 5258
imp 398 4665
all 5728
imp 5729 5159
imp 5159 5729
imp 5731 89
imp 5730 5732
imp 4559 4595
all 5734
imp 4804 89
imp 5735 5736
imp 5736 5735
imp 5738 89
imp 5737 5739
imp 5740 89
imp 4765 5741
spec 5186 127 5258
spec 5742 17 5743
mp 4896 5744 5258
mp 5730 5258 5258
intro 5746
intro 5747
mp 5733 5745 5748
intro 5749
dne 5750
imp 298 5191
all 5752
imp 5143 5753
spec 5189 17 5258
spec 5754 127 5755
mp 5193 5756 5258
mp 5729 5751 5757
mp 5159 5727 5758
mp 5170 5759 5258
mp 1017 5760 5258
intro 5761
intro 5762
intro 5763
intro 5764
gen 5765
gen 5766
gen 5767
gen 5768
mp 5199 5665 5769
intro 5770
imp 527 4618
spec 5772 1 5258
mp 446 5773 5258
mp 298 5774 5258
intro 5775
intro 5776
gen 5777
intro 5778
gen 5779
gen 5780
mp 5190 5771 5781
intro 5782
= 5 51
= 51 5
= 51 1
imp 5786 89
imp 4653 5787
spec 204 51 5258
spec 5788 5 5789
mp 4872 5258 5258
intro 5791
intro 5792
mp 4877 5258 5793
intro 5794
dne 5795
mp 4872 5790 5796
refl 5
law 5798
subst 4283 5 51 5258 5799
mp 5785 5797 5800
intro 5801
= 70 17
imp 5803 89
all 5804
imp 5805 89
spec 4596 5 5258
spec 92 5 5258
mp 5806 5807 5808
mp 4213 5809 5258
mp 5784 5802 5810
intro 5811
intro 5812
mp 5180 5258 5813
mp 4822 5258 5258
intro 5815
intro 5816
mp 4824 5258 5817
intro 5818
dne 5819
spec 4821 1 5820
mp 446 5821 5258
mp 4654 5822 5258
subst 446 1 17 5823 5258
mp 272 5258 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
intro 5830
mp 5181 5814 5831
intro 5832
intro 5833
gen 5834
gen 5835
mp 5187 5783 5836
intro 5837
+ 161 1054
* 142 51
+ 5840 1056
= 5839 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
+ 4579 4174
* 17 51
+ 5850 4176
= 5849 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 5351
imp 5735 5859
imp 5390 4595
all 5861
+ 4574 5273
+ 4579 5275
= 5863 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 127 5275
= 5352 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5871 5879
imp 5862 5880
all 5881
imp 5435 4595
all 5883
+ 4574 5322
+ 4579 5324
= 5885 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
+ 142 5322
= 5894 5370
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5893 5901
imp 5884 5902
all 5903
all 5904
spec 5157 127 5258
spec 5905 1 5906
spec 5882 51 5907
spec 5860 17 5908
mp 4762 5258 5258
intro 5910
intro 5911
mp 4764 5258 5912
intro 5913
dne 5914
spec 4761 1 5915
mp 398 5916 5258
mp 4654 5917 5258
subst 398 1 142 5918 5258
mp 5669 5258 5919
intro 5920
dne 5921
intro 5922
intro 5923
gen 5924
mp 5729 5909 5925
* 394 51
+ 5927 4176
= 5233 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
* 1 17
= 1 163
= 268 870
spec 66 17 5258
spec 5938 1 5939
refl 70
law 5941
subst 5937 70 5936 5940 5942
= 5110 4186
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
* 127 51
= 1 5951
spec 53 17 5258
refl 5850
law 5954
subst 5952 5850 17 5953 5955
= 1020 1218
imp 5957 89
all 5958
imp 5959 89
+ 1223 1018
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 89
imp 5013 5969
imp 5970 89
imp 5971 89
imp 763 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 1277 839
all 5981
all 5982
imp 5983 1313
imp 5984 89
imp 5985 89
imp 763 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
+ 394 4176
= 5233 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5994 6002
imp 1392 3222
all 6004
all 6005
imp 6006 3166
imp 6007 89
imp 6008 89
imp 763 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
= 5274 5872
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6017 6024
all 6025
spec 5077 127 5258
mp 4896 6027 5258
spec 6026 17 6028
spec 6003 5936 6029
imp 541 839
all 6031
all 6032
* 142 542
s 6034
+ 6035 1
* 313 5
s 6037
= 6036 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 6034
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6033 6052
imp 6053 89
imp 6054 89
imp 763 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
= 183 1
mp 5162 5258 5258
intro 6065
intro 6066
mp 5169 5258 6067
intro 6068
dne 6069
= 246 747
imp 6071 89
all 6072
imp 6073 89
imp 4653 259
imp 6074 6075
imp 123 259
imp 255 6077
all 6078
spec 140 51 5258
spec 6079 747 6080
spec 6076 127 6081
spec 117 51 5258
mp 6074 6082 6083
mp 4889 5258 5258
intro 6085
intro 6086
mp 4895 5258 6087
intro 6088
dne 6089
mp 4889 6084 6090
mp 389 6070 6091
+ 5 51
= 25 42
spec 15 5 5258
spec 6094 51 6095
+ 17 51
= 1 6097
= 6097 1
+ 5 0
s 6100
+ 17 0
s 6102
= 6103 208
add0 5
law 6105
refl 6101
law 6107
subst 6104 6100 5 6106 6108
addS 5 0
law 6110
subst 6099 6101 6 6109 6111
refl 6093
law 6113
subst 6098 6093 6 6112 6114
subst 6064 6093 5160 6096 6115
subst 6064 5160 127 6092 6116
* 127 542
s 6118
+ 6119 1
= 6120 2713
imp 6121 89
all 6122
imp 6123 89
+ 2718 6118
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 89
imp 3540 6133
imp 6134 89
imp 6135 89
imp 763 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 869 6144
imp 768 4044
all 6146
all 6147
* 127 549
s 6149
+ 6150 1
= 6151 794
imp 6152 89
all 6153
imp 6154 89
+ 799 6149
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
imp 6163 89
imp 6148 6164
imp 6165 89
imp 6166 89
imp 763 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 5706 6175
all 6176
spec 1047 17 5258
spec 6177 5 6178
spec 6145 1 6179
mp 1017 6180 5258
subst 6063 6 127 6117 6181
mp 5980 6030 6182
subst 5950 17 5850 5956 6183
subst 5935 5936 70 5943 6184
mp 5848 5926 6185
intro 6186
intro 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
gen 6193
mp 5178 5838 6194
intro 6195
= 1056 69
imp 6197 89
all 6198
imp 6199 89
imp 6200 4804
all 6201
+ 6118 5273
+ 1018 5275
= 6203 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
= 5275 163
imp 6212 89
all 6213
imp 6214 89
imp 6215 4213
all 6216
+ 542 69
+ 394 70
= 6218 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6217 6226
imp 6211 6227
all 6228
+ 6149 5322
+ 5111 5324
= 6230 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
= 5324 163
imp 6239 89
all 6240
imp 6241 89
imp 6242 4213
all 6243
+ 549 69
= 6245 5127
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6244 6252
imp 6238 6253
all 6254
all 6255
+ 1018 5521
+ 5111 5523
= 6257 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
= 5523 163
imp 6266 89
all 6267
imp 6268 89
imp 6269 4213
all 6270
imp 6271 5134
imp 6265 6272
all 6273
all 6274
all 6275
spec 5140 127 5258
spec 6276 17 6277
spec 6256 5 6278
spec 6229 1 6279
spec 5136 127 6280
mp 5152 6281 5258
* 5 17
= 1056 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 4804
imp 4804 6287
imp 6289 89
imp 6288 6290
imp 4559 4618
all 6292
imp 4583 298
imp 298 4583
imp 6295 89
imp 6294 6296
imp 6297 89
imp 4667 6298
spec 4632 1 5258
spec 4631 5 6300
spec 6299 142 6301
mp 6293 6302 5258
mp 6288 5258 5258
intro 6304
intro 6305
mp 6291 6303 6306
intro 6307
dne 6308
= 70 5936
spec 66 5 5258
spec 6310 1 6311
subst 5272 59 64 6312 5258
mp 6287 6309 6313
intro 6314
gen 6315
mp 6202 6282 6316
intro 6317
intro 6318
gen 6319
gen 6320
gen 6321
gen 6322
mp 5158 6196 6323
intro 6324
imp 147 89
+ 142 69
= 6327 6219
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
+ 394 163
= 6335 916
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
+ 394 268
= 915 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6342 6350
spec 4366 1 5258
spec 4365 17 6352
spec 6351 127 6353
= 1111 5
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
= 8 394
imp 6360 89
all 6361
imp 6362 89
imp 6359 6363
spec 221 127 5258
spec 6364 17 6365
mp 6326 6366 5258
+ 542 268
= 6335 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 4213
imp 4213 6375
imp 6377 89
imp 6376 6378
+ 542 4345
+ 549 3772
= 6380 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 4331
imp 4331 6388
imp 6390 89
imp 6389 6391
imp 6392 89
imp 1936 6393
+ 549 1054
= 6395 1057
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 4859
imp 4859 6402
imp 6404 89
imp 6403 6405
imp 6406 89
imp 6355 6407
all 6408
+ 142 4174
= 6410 5298
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 4804
imp 4804 6417
imp 6419 89
imp 6418 6420
imp 6421 89
imp 120 6422
all 6423
all 6424
spec 5108 5 5258
spec 6425 127 6426
spec 6409 142 6427
spec 6394 1 6428
mp 2223 6429 5258
mp 6377 5258 5258
intro 6431
intro 6432
mp 6379 6430 6433
intro 6434
dne 6435
= 5275 4345
imp 6437 89
all 6438
imp 6439 89
imp 6440 4331
spec 6441 1 5258
* 142 394
+ 6443 5273
+ 6034 5275
= 6444 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 5123
imp 5123 6452
imp 6454 89
imp 6453 6455
+ 4579 70
= 6457 4574
+ 5111 1
= 6459 1018
* 394 542
+ 6461 5322
* 394 549
+ 6463 5324
= 6462 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 5318
imp 5318 6471
imp 6473 89
imp 6472 6474
imp 6475 89
imp 6460 6476
+ 6443 1
= 6478 5
* 542 549
+ 6480 5521
+ 127 5523
= 6481 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 5336
imp 5336 6489
imp 6491 89
imp 6490 6492
imp 6493 89
imp 6479 6494
all 6495
* 1388 5
+ 142 6497
* 1388 1
+ 127 6499
= 6498 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
= 5523 5
imp 6508 89
all 6509
imp 6510 89
imp 6507 6511
imp 6511 6507
imp 6513 89
imp 6512 6514
imp 6515 89
imp 120 6516
all 6517
all 6518
spec 5108 394 5258
spec 6519 4579 6520
spec 6496 4574 6521
spec 6477 70 6522
+ 5111 163
= 6524 1
* 17 128
+ 142 5
* 127 6527
= 6528 268
refl 6526
law 6530
subst 6529 128 142 5258 6531
+ 5936 4579
= 1 6528
= 6528 1
+ 1 127
* 17 6536
+ 5 142
* 127 6538
= 6539 1
+ 70 4579
+ 163 5111
+ 1 5111
= 6542 6543
refl 6541
law 6545
subst 6544 70 5936 5940 6546
* 127 8
+ 163 268
= 6548 6549
* 142 8
+ 4345 3772
= 6551 6552
all 6553
spec 74 17 5258
spec 6554 1 6555
spec 6550 127 6556
subst 6540 6541 6533 6547 6557
+ 1 142
= 143 6559
spec 15 127 5258
spec 6560 1 6561
subst 6529 128 6536 6562 6531
subst 6535 6537 6533 6558 6563
subst 6534 6526 6533 6564 6531
+ 4579 5936
= 6459 6543
spec 15 4579 5258
spec 6567 5936 6568
= 6524 6459
refl 6457
law 6571
subst 6570 70 5936 5940 6572
subst 6525 6566 6533 6569 6573
subst 6525 6533 6526 6565 6574
subst 6525 6526 4574 6532 6575
mp 6458 6523 6576
mp 6453 5258 5258
intro 6578
intro 6579
mp 6456 6577 6580
intro 6581
dne 6582
+ 6034 5273
+ 6443 5275
= 6584 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
+ 6463 5322
= 6593 5325
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
= 5369 6464
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6600 6607
+ 127 5521
+ 17 5523
= 6609 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
= 5522 6482
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6617 6624
all 6625
spec 4366 394 5258
spec 6626 4574 6627
spec 6608 4579 6628
mp 6592 6629 5258
mp 6452 6583 6630
mp 5123 6442 6631
mp 4213 6436 6632
mp 6375 5258 6633
intro 6634
gen 6635
mp 2225 6367 6636
intro 6637
dne 6638
mp 6334 6354 6639
mp 5134 5258 6640
intro 6641
+ 542 163
= 6643 6343
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 4213
imp 4213 6650
imp 6652 89
imp 6651 6653
= 1111 142
+ 549 4345
+ 542 3772
= 6656 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 4331
imp 4331 6664
imp 6666 89
imp 6665 6667
imp 6668 89
imp 6655 6669
= 1618 5
+ 720 1054
= 6672 1057
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 4859
imp 4859 6679
imp 6681 89
imp 6680 6682
imp 6683 89
imp 6671 6684
all 6685
spec 6425 142 6426
spec 6686 127 6687
spec 6670 1 6688
mp 144 6689 5258
mp 6652 5258 5258
intro 6691
intro 6692
mp 6654 6690 6693
intro 6694
dne 6695
imp 6592 5123
imp 5123 6592
imp 6698 89
imp 6697 6699
+ 4574 70
= 6701 4579
+ 1018 1
= 6703 5111
+ 6461 5324
= 6593 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 5318
imp 5318 6712
imp 6714 89
imp 6713 6715
imp 6716 89
imp 6704 6717
+ 6034 1
= 6719 5
* 542 720
+ 6721 5521
= 6722 6482
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 5336
imp 5336 6729
imp 6731 89
imp 6730 6732
imp 6733 89
imp 6720 6734
all 6735
spec 6519 4574 6520
spec 6736 4579 6737
spec 6718 70 6738
+ 1018 163
= 6740 1
* 17 143
* 127 505
= 6743 268
refl 6742
law 6745
subst 6744 143 127 5258 6746
+ 5936 4574
= 1 6743
= 6743 1
* 17 6559
+ 5 394
* 127 6752
= 6753 1
+ 70 4574
+ 163 1018
+ 1 1018
= 6756 6757
refl 6755
law 6759
subst 6758 70 5936 5940 6760
spec 6550 142 6556
subst 6754 6755 6748 6761 6762
+ 1 394
= 1111 6764
spec 15 142 5258
spec 6765 1 6766
subst 6744 143 6559 6767 6746
subst 6750 6751 6748 6763 6768
subst 6749 6742 6748 6769 6746
+ 4574 5936
= 6703 6757
spec 15 4574 5258
spec 6772 5936 6773
= 6740 6703
refl 6701
law 6776
subst 6775 70 5936 5940 6777
subst 6741 6771 6748 6774 6778
subst 6741 6748 6742 6770 6779
subst 6741 6742 4579 6747 6780
mp 6702 6739 6781
mp 6697 5258 5258
intro 6783
intro 6784
mp 6700 6782 6785
intro 6786
dne 6787
mp 6592 6788 5258
mp 5123 6442 6789
mp 4213 6696 6790
mp 6650 5258 6791
intro 6792
gen 6793
mp 146 5258 6794
intro 6795
dne 6796
mp 5134 5258 6797
intro 6798
mp 6326 6642 6799
intro 6800
dne 6801
intro 6802
intro 6803
gen 6804
gen 6805
gen 6806
gen 6807
gen 6808
mp 5141 6325 6809
intro 6810
subst 5640 25 5 5258 5649
subst 5639 5 25 6812 5258
mp 5590 5632 6813
intro 6814
mp 5100 5258 6815
mp 5592 5258 5258
intro 6817
intro 6818
mp 5594 5626 6819
intro 6820
dne 6821
mp 4859 6822 5258
subst 5639 25 5 5258 6823
intro 6824
mp 5101 6816 6825
intro 6826
intro 6827
gen 6828
gen 6829
gen 6830
gen 6831
mp 5109 6811 6832
intro 6833
+ 0 3772
= 4355 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
+ 0 1056
= 4905 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 4859
spec 4343 17 5258
spec 6851 1 6852
+ 4144 4345
+ 127 0
+ 6855 3772
= 6854 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
+ 4160 1054
+ 6102 1056
= 6864 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
= 1065 6843
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6872 6879
+ 4158 4174
+ 4160 4176
= 6881 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 6417
all 6890
+ 4158 5273
+ 4160 5275
= 6892 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 5879
all 6901
all 6902
spec 5082 17 5258
spec 6903 1 6904
spec 6891 0 6905
spec 6880 5 6906
+ 1386 1054
= 6908 1066
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
= 1 6102
refl 6100
law 6917
subst 6916 6100 5 6106 6918
+ 142 1056
= 4905 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
refl 8
law 6928
imp 1080 6927
= 5233 5298
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 4193 6937
all 6938
spec 4366 17 5258
spec 6939 5 6940
spec 6930 8 6941
mp 5091 6942 5258
subst 6927 8 8 6929 6943
subst 6915 5 6100 6919 6944
mp 6863 6907 6945
mp 6842 6853 6946
intro 6947
mp 5092 5258 6948
= 6854 4356
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
+ 1386 1056
= 4905 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6915 6964
spec 6939 8 6940
spec 6965 5 6966
+ 142 0
+ 6968 1056
= 4905 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6879 6872
imp 6417 6889
all 6978
imp 5879 6900
all 6980
all 6981
spec 4172 17 5258
spec 6982 1 6983
spec 6979 0 6984
spec 6977 5 6985
imp 4859 6850
spec 4223 17 5258
spec 6987 1 6988
mp 4331 6989 5258
mp 6842 6986 6990
subst 6976 8 8 6929 6991
subst 6915 6100 5 6106 6992
mp 6956 6967 6993
intro 6994
mp 5093 6949 6995
intro 6996
gen 6997
gen 6998
gen 6999
mp 5099 6834 7000
intro 7001
+ 542 5273
+ 394 5275
= 7003 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
* 542 17
+ 394 7012
= 7013 4177
imp 7014 89
all 7015
imp 7016 89
spec 7009 5 5258
spec 7015 1 5258
+ 17 1055
+ 17 1057
= 7020 7021
+ 1 7013
+ 1 6410
= 7023 7024
= 7013 6410
imp 7025 7026
* 549 127
+ 542 7028
+ 1 7029
= 7030 13
= 7029 5
imp 7031 7032
all 7033
spec 46 1055 5258
spec 7034 1057 7035
spec 7027 17 7036
+ 127 7013
= 7038 1
+ 127 394
+ 7040 7012
= 7041 1
+ 127 142
+ 7043 4174
= 7044 1
* 1 394
+ 7046 4160
+ 127 6410
= 1 7048
= 7048 1
+ 7046 127
+ 17 7051
+ 3207 1
+ 127 7053
+ 3207 128
= 7054 7055
+ 142 8
+ 5 143
= 7057 7058
all 7059
spec 34 17 5258
spec 7060 7046 7061
spec 7056 127 7062
= 7048 128
= 6410 1
+ 127 7046
spec 6560 7046 6561
= 6410 143
* 1 542
= 4176 7069
spec 66 394 5258
spec 7070 1 7071
refl 1057
law 7073
subst 7068 1056 7046 7072 7074
subst 7065 7066 7051 7067 7075
refl 7021
law 7077
subst 7064 1057 7051 7076 7078
subst 7050 7052 7047 7063 7079
subst 7049 7021 7047 7080 7078
+ 4160 7046
+ 7043 3207
= 7083 1
+ 17 7066
+ 142 3207
+ 127 7086
= 7087 128
refl 7085
law 7089
subst 7088 7066 7051 7067 7090
+ 7043 1
+ 127 143
= 7092 7093
+ 6527 1
= 7095 7057
all 7096
spec 23 17 5258
spec 7097 127 7098
spec 7094 7046 7099
subst 7084 7085 7052 7091 7100
subst 7084 7052 7047 7063 7101
= 7044 7092
refl 4161
law 7104
subst 7103 1056 7046 7072 7105
subst 7045 7082 7047 7102 7106
subst 7045 7047 7021 7081 7107
subst 7042 4161 7021 7108 5258
+ 930 4158
= 1 7041
+ 4158 930
* 17 542
+ 7040 7113
= 7114 1
+ 930 142
+ 17 7116
+ 7113 1
+ 127 7118
+ 7113 128
= 7119 7120
spec 7060 930 7061
spec 7121 142 7122
+ 142 930
+ 17 7124
+ 394 7113
+ 127 7126
= 7127 128
spec 6765 930 6766
refl 7125
law 7130
subst 7128 7124 7116 7129 7131
+ 7040 1
+ 127 1111
= 7133 7134
spec 7097 142 7098
spec 7135 930 7136
subst 7115 7125 7117 7132 7137
subst 7115 7117 7110 7123 7138
= 7041 7133
spec 7070 5 7071
refl 4159
law 7142
subst 7140 1054 930 7141 7143
subst 7042 7112 7110 7139 7144
subst 7111 4159 7110 7145 7143
= 7038 128
= 7013 1
= 7013 1111
refl 1055
law 7150
subst 7149 1054 930 7141 7151
subst 7148 7124 7116 7129 7152
refl 7020
law 7154
subst 7147 1055 7116 7153 7155
subst 7039 7117 7110 7123 7156
subst 7039 7110 4159 7146 7157
subst 7039 4159 7021 7109 7158
mp 7022 7037 7159
mp 1058 7019 7160
intro 7161
mp 7017 7018 7162
intro 7163
mp 7011 5258 7164
intro 7165
gen 7166
mp 4164 5258 7167
intro 7168
dne 7169
mp 4184 5258 7170
intro 7171
gen 7172
mp 4167 5258 7173
intro 7174
dne 7175
intro 7176
gen 7177
gen 7178
gen 7179
gen 7180
mp 5083 7002 7181
intro 7182
* 5 764
s 7184
+ 7185 1
= 7186 774
imp 7187 89
all 7188
imp 7189 89
+ 779 7184
= 142 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7190 7196
imp 7197 89
imp 355 7198
imp 823 7199
all 7200
all 7201
imp 7202 858
imp 7203 89
imp 7204 89
imp 763 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
+ 313 3772
= 4355 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7213 7221
all 7222
imp 5075 7223
all 7224
imp 713 897
all 7226
all 7227
imp 7228 1006
imp 7229 89
imp 7230 89
imp 763 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 4221
all 7240
ind 5075
= 17 208
imp 7243 89
all 7244
spec 367 5 5258
spec 6076 5 6081
mp 6074 7247 6083
mp 4872 7248 5796
mp 255 7246 7249
= 4346 6835
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
= 184 593
imp 7258 89
all 7259
imp 7260 89
imp 7261 897
all 7262
all 7263
* 1340 5
s 7265
= 592 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 142
= 17 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
imp 7279 89
imp 7264 7280
imp 7281 89
imp 7282 89
imp 763 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
spec 913 1 5258
spec 912 5 7292
imp 541 897
all 7294
all 7295
= 1143 6038
imp 7297 89
all 7298
imp 7299 89
+ 6043 394
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 89
imp 7296 7309
imp 7310 89
imp 7311 89
imp 763 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
subst 7320 17 208 5258 5258
mp 7291 7293 7321
subst 4283 5 0 7322 5799
= 4905 1066
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
spec 924 17 5258
spec 7330 0 7331
subst 6850 0 5 7323 7332
mp 7257 5258 7333
intro 7334
gen 7335
mp 7245 7250 7336
intro 7337
dne 7338
intro 7339
gen 7340
mp 7241 7242 7341
imp 5024 89
all 7343
imp 713 839
all 7345
all 7346
imp 7347 1006
imp 7348 89
imp 7349 89
imp 763 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
spec 1052 5 5258
spec 7361 17 7362
+ 591 1056
= 1065 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
+ 183 1054
= 7372 7364
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
+ 313 4176
= 6410 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
+ 313 4174
= 7388 4186
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
= 6410 4186
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7395 7402
imp 7387 7403
+ 394 5273
= 7405 5872
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
= 5609 5307
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
= 7405 5307
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7419 7426
imp 7412 7427
all 7428
= 5894 5325
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 5332 7436
imp 5901 7437
all 7438
all 7439
spec 1085 127 5258
spec 7440 5 7441
spec 7429 208 7442
spec 7404 183 7443
* 5 1396
s 7445
+ 7446 1
= 7447 774
imp 7448 89
all 7449
imp 7450 89
+ 779 7445
= 142 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
imp 355 7459
imp 1277 7460
all 7461
all 7462
imp 7463 1754
imp 7464 89
imp 7465 89
imp 763 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
+ 183 4176
= 6410 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 5994 7482
imp 7474 7483
imp 4765 7484
* 5 1103
s 7486
+ 7487 1
= 7488 774
imp 7489 89
all 7490
imp 7491 89
+ 779 7486
= 142 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7492 7498
imp 7499 89
imp 355 7500
imp 1392 7501
all 7502
all 7503
imp 7504 1597
imp 7505 89
imp 7506 89
imp 763 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
+ 183 5275
= 5609 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 4999 7523
imp 7515 7524
imp 5397 7525
all 7526
imp 1554 4124
all 7528
all 7529
imp 7530 2265
imp 7531 89
imp 7532 89
imp 763 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 1554 788
all 7542
all 7543
= 695 1559
imp 7545 89
all 7546
imp 7547 89
+ 1564 127
= 17 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7548 7554
imp 7555 89
imp 7556 89
imp 7544 7557
imp 7558 89
imp 7559 89
imp 763 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
+ 183 5324
= 5323 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7568 7576
imp 7541 7577
imp 5442 7578
all 7579
all 7580
spec 5058 127 5258
spec 7581 17 7582
spec 7527 5 7583
spec 7485 1 7584
mp 4896 7585 5258
mp 5044 7586 5258
mp 5024 7587 5258
mp 5052 7444 7588
+ 593 4176
= 5233 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
+ 1 51
= 6093 1
= 1 6
= 6 1
spec 15 1 5258
spec 14 51 7602
= 1 6093
+ 1 0
s 7605
= 6101 208
add0 1
law 7608
refl 7606
law 7610
subst 7607 7605 1 7609 7611
addS 1 0
law 7613
subst 7599 7606 208 7612 7614
refl 7598
law 7616
subst 7604 7598 208 7615 7617
subst 7601 7598 246 7603 7618
refl 208
law 7620
subst 7600 208 246 7619 7621
subst 7599 246 208 7622 7603
+ 127 51
+ 7624 4174
= 7625 4186
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
= 7624 1
= 1 313
= 313 1
= 128 6536
spec 15 17 5258
spec 7636 51 7637
= 1 7624
s 6855
= 7640 208
add0 17
law 7642
refl 6103
law 7644
subst 7641 6102 17 7643 7645
addS 17 0
law 7647
subst 7633 6103 183 7646 7648
refl 6097
law 7650
subst 7639 6097 183 7649 7651
subst 7635 6097 5213 7638 7652
refl 183
law 7654
subst 7634 183 5213 7653 7655
subst 7633 5213 183 7656 7638
+ 51 1054
= 7658 4906
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
= 4185 5995
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
= 5297 4186
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
= 7625 5596
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7679 7686
imp 7672 7687
+ 542 5275
= 5352 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
+ 1386 5273
+ 542 17
+ 7698 5275
= 7697 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7419 7706
imp 7696 7707
all 7708
+ 394 5322
+ 142 5324
= 7710 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
+ 1549 5322
+ 148 5324
= 7719 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 5332 7727
imp 7718 7728
all 7729
all 7730
+ 394 5521
+ 142 5523
= 7732 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
+ 1549 5521
+ 148 5523
= 7741 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 6617 7749
imp 7740 7750
all 7751
all 7752
all 7753
spec 4208 127 5258
spec 7754 1 7755
spec 7731 17 7756
spec 7709 51 7757
spec 7688 51 7758
spec 6003 1 5258
mp 5024 7760 5258
mp 6927 7759 7761
= 5233 4186
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
spec 924 127 5258
spec 7769 51 7770
mp 7665 7762 7771
subst 7632 6097 183 7657 7772
subst 7597 7598 208 7623 7773
mp 7379 7589 7774
mp 7371 5258 7775
intro 7776
gen 7777
mp 7344 7363 7778
intro 7779
dne 7780
intro 7781
gen 7782
intro 7783
gen 7784
mp 7225 7342 7785
intro 7786
gen 7787
mp 5078 7183 7788
intro 7789
s 1297
* 7791 5
s 7792
= 695 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 127
= 17 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
= 7 1396
imp 7807 89
all 7808
imp 7809 89
imp 7810 2623
all 7811
imp 7812 89
imp 7806 7813
imp 7814 89
imp 7815 89
imp 1098 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 2755 3050
all 7827
imp 7828 89
imp 709 7829
imp 7830 89
imp 7831 89
imp 1098 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
+ 3083 1
= 7844 394
imp 7845 89
all 7846
imp 7847 89
imp 7848 1109
= 1111 1660
imp 7850 89
all 7851
imp 7852 89
= 1116 1119
v n22
= 184 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 1139
all 7860
all 7861
s 2514
* 7863 5
s 7864
= 1143 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 394
= 17 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
imp 7878 89
imp 7862 7879
imp 7880 89
imp 7881 89
imp 763 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 1252
imp 7891 89
imp 7892 89
imp 7854 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7853 7907
imp 7908 89
imp 7849 7909
imp 7910 89
imp 7911 2856
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 1356
imp 7920 89
imp 7921 89
imp 499 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 2755 7930
all 7931
imp 7932 89
imp 709 7933
imp 7934 89
imp 7935 89
imp 1098 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
all 7947
spec 2894 127 5258
spec 7948 17 7949
spec 7843 313 7950
= 7 1388
imp 7952 89
all 7953
imp 7954 89
* 5 1119
s 7956
+ 7957 1
= 7958 774
imp 7959 89
all 7960
imp 7961 89
+ 779 7956
= 142 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7962 7968
imp 7969 89
imp 355 7970
imp 1277 7971
all 7972
all 7973
imp 7974 1313
imp 7975 89
imp 7976 89
imp 763 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 1326
imp 7986 89
imp 7987 89
imp 7911 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 1356
imp 7997 89
imp 7998 89
imp 499 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7955 8007
all 8008
imp 8009 89
imp 2264 8010
imp 8011 89
imp 8012 89
imp 1098 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
= 1104 968
imp 8022 89
all 8023
imp 8024 89
imp 8025 1109
+ 968 1
= 8027 968
imp 8028 89
all 8029
imp 8030 89
+ 1117 127
= 8032 1117
= 592 1147
imp 8034 89
all 8035
imp 8036 89
+ 1152 142
= 17 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8037 8043
imp 8044 89
imp 8045 89
imp 1142 8046
imp 8047 89
imp 8048 89
imp 763 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 1249
imp 8058 89
imp 8059 89
imp 1172 8060
imp 8061 89
imp 8062 89
imp 8033 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8031 8077
imp 8078 89
imp 8026 8079
imp 8080 89
imp 1177 1293
all 8082
all 8083
= 695 1184
imp 8085 89
all 8086
imp 8087 89
+ 1189 127
= 17 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8088 8094
imp 8095 89
imp 8096 89
imp 8084 8097
imp 8098 89
imp 8099 89
imp 763 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 1326
imp 8109 89
imp 8110 89
imp 8081 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 3190
imp 8120 89
imp 8121 89
imp 8021 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
= 7 1103
imp 8130 89
all 8131
imp 8132 89
imp 8133 3050
all 8134
imp 8135 89
imp 3702 8136
imp 8137 89
imp 8138 89
imp 1098 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
= 7 1181
imp 8148 89
all 8149
imp 8150 89
+ 1145 1
= 8152 394
imp 8153 89
all 8154
imp 8155 89
imp 8156 1109
= 1111 1144
imp 8158 89
all 8159
imp 8160 89
= 1116 2522
v n23
= 184 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 1139
all 8168
all 8169
* 3816 5
s 8171
= 1143 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 394
= 17 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
imp 8185 89
imp 8170 8186
imp 8187 89
imp 8188 89
imp 763 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 1252
imp 8198 89
imp 8199 89
imp 8162 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8161 8214
imp 8215 89
imp 8157 8216
imp 8217 89
* 5 2522
s 8219
+ 8220 1
= 8221 774
imp 8222 89
all 8223
imp 8224 89
+ 779 8219
= 142 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 355 8233
imp 1277 8234
all 8235
all 8236
imp 8237 1313
imp 8238 89
imp 8239 89
imp 763 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 1326
imp 8249 89
imp 8250 89
imp 8218 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 1356
imp 8260 89
imp 8261 89
imp 499 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8151 8270
all 8271
imp 8272 89
imp 1988 8273
imp 8274 89
imp 8275 89
imp 1098 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
= 3257 1388
imp 8285 89
all 8286
imp 8287 89
imp 8288 1109
+ 1388 1
= 8290 1388
imp 8291 89
all 8292
imp 8293 89
+ 1173 127
= 8295 1173
= 592 3277
imp 8297 89
all 8298
imp 8299 89
+ 3282 142
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 3274 8309
imp 8310 89
imp 8311 89
imp 763 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 1249
imp 8321 89
imp 8322 89
imp 3302 8323
imp 8324 89
imp 8325 89
imp 8296 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8294 8340
imp 8341 89
imp 8289 8342
imp 8343 89
imp 1664 3339
all 8345
all 8346
= 695 1670
imp 8348 89
all 8349
imp 8350 89
+ 1675 127
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 8347 8360
imp 8361 89
imp 8362 89
imp 763 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 1326
imp 8372 89
imp 8373 89
imp 8344 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 3190
imp 8383 89
imp 8384 89
imp 8284 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8147 8393
imp 2899 8007
all 8395
imp 8396 89
imp 807 8397
imp 8398 89
imp 8399 89
imp 1098 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
+ 3275 1
= 8409 394
imp 8410 89
all 8411
imp 8412 89
imp 8413 1109
= 1111 2940
imp 8415 89
all 8416
imp 8417 89
= 1116 2767
v n24
= 184 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 1139
all 8425
all 8426
s 7855
* 8428 5
s 8429
= 1143 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 394
= 17 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
imp 8443 89
imp 8427 8444
imp 8445 89
imp 8446 89
imp 763 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 1252
imp 8456 89
imp 8457 89
imp 8419 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8418 8472
imp 8473 89
imp 8414 8474
imp 8475 89
* 5 2767
s 8477
+ 8478 1
= 8479 774
imp 8480 89
all 8481
imp 8482 89
+ 779 8477
= 142 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8483 8489
imp 8490 89
imp 355 8491
imp 1277 8492
all 8493
all 8494
imp 8495 1313
imp 8496 89
imp 8497 89
imp 763 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 1326
imp 8507 89
imp 8508 89
imp 8476 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 1356
imp 8518 89
imp 8519 89
imp 499 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 2929 8528
all 8529
imp 8530 89
imp 2925 8531
imp 8532 89
imp 8533 89
imp 1098 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
= 2756 542
imp 8543 89
all 8544
imp 8545 89
imp 8546 1109
= 1618 1181
imp 8548 89
all 8549
imp 8550 89
= 1623 1660
imp 2802 3113
imp 8553 89
imp 8554 89
imp 8552 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8551 8569
imp 8570 89
imp 8547 8571
imp 8572 89
imp 1392 2839
all 8574
all 8575
imp 8576 3166
imp 8577 89
imp 8578 89
imp 763 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 1326
imp 8588 89
imp 8589 89
imp 8573 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 3190
imp 8599 89
imp 8600 89
imp 8542 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8408 8609
all 8610
imp 8218 2856
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 1356
imp 8620 89
imp 8621 89
imp 499 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 2899 8630
all 8631
imp 8632 89
imp 807 8633
imp 8634 89
imp 8635 89
imp 1098 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
+ 2775 1
= 8645 394
imp 8646 89
all 8647
imp 8648 89
imp 8649 1109
= 1111 1119
imp 8651 89
all 8652
imp 8653 89
= 1116 2514
v n25
= 184 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 1139
all 8661
all 8662
s 8163
* 8664 5
s 8665
= 1143 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 394
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
imp 8679 89
imp 8663 8680
imp 8681 89
imp 8682 89
imp 763 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 1252
imp 8692 89
imp 8693 89
imp 8655 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8654 8708
imp 8709 89
imp 8650 8710
imp 8711 89
imp 8712 3031
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 1356
imp 8721 89
imp 8722 89
imp 499 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 2929 8731
all 8732
imp 8733 89
imp 2925 8734
imp 8735 89
imp 8736 89
imp 1098 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
= 2503 542
imp 8746 89
all 8747
imp 8748 89
imp 8749 1109
= 1618 1117
imp 8751 89
all 8752
imp 8753 89
= 1623 1144
imp 2550 3113
imp 8756 89
imp 8757 89
imp 8755 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8754 8772
imp 8773 89
imp 8750 8774
imp 8775 89
imp 8776 3180
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 3190
imp 8785 89
imp 8786 89
imp 8745 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8644 8795
all 8796
all 8797
spec 3205 142 5258
spec 8798 127 8799
spec 8611 142 8800
spec 8394 1 8801
mp 7824 8802 5258
+ 591 5275
= 7405 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
+ 542 5322
+ 593 5324
= 8812 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
+ 764 5523
= 5522 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
* 5 1973
s 8829
+ 8830 1
= 8831 774
imp 8832 89
all 8833
imp 8834 89
+ 779 8829
= 142 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 355 8843
imp 1554 8844
all 8845
all 8846
imp 8847 1573
imp 8848 89
imp 8849 89
imp 763 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
= 1611 1559
imp 8859 89
all 8860
imp 8861 89
+ 1564 549
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
imp 8870 89
imp 8847 8871
imp 8872 89
imp 8873 89
imp 763 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
* 5 1182
s 8883
+ 8884 1
= 8885 774
imp 8886 89
all 8887
imp 8888 89
+ 779 8883
= 142 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 355 8897
imp 1969 8898
all 8899
all 8900
= 3065 1975
imp 8902 89
all 8903
imp 8904 89
+ 1980 720
= 17 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8905 8911
imp 8912 89
imp 8913 89
imp 8901 8914
imp 8915 89
imp 8916 89
imp 763 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
= 695 1975
imp 8926 89
all 8927
imp 8928 89
+ 1980 127
= 17 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 8937 89
imp 8901 8938
imp 8939 89
imp 8940 89
imp 763 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
= 394 1
imp 8949 8950
imp 8925 8951
* 5 1668
s 8953
+ 8954 1
= 8955 774
imp 8956 89
all 8957
imp 8958 89
+ 779 8953
= 142 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 355 8967
imp 1177 8968
all 8969
all 8970
imp 8971 1198
imp 8972 89
imp 8973 89
imp 763 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8971 8097
imp 8983 89
imp 8984 89
imp 763 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 119
imp 8982 8994
all 8995
* 5 1632
s 8997
+ 8998 1
= 8999 774
imp 9000 89
all 9001
imp 9002 89
+ 779 8997
= 142 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 355 9011
imp 823 9012
all 9013
all 9014
imp 9015 1900
imp 9016 89
imp 9017 89
imp 763 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9015 858
imp 9027 89
imp 9028 89
imp 763 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 119
imp 9026 9038
all 9039
all 9040
spec 3255 593 5258
spec 9041 542 9042
spec 8996 142 9043
spec 8952 17 9044
mp 8882 9045 5258
= 1143 2379
imp 9047 89
all 9048
imp 9049 89
+ 2384 394
= 17 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9050 9056
imp 9057 89
= 7 1973
imp 9059 89
all 9060
imp 9061 89
imp 9062 8007
all 9063
imp 9064 89
imp 9058 9065
imp 9066 89
imp 9067 89
imp 1098 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 695 2045
imp 9077 89
all 9078
imp 9079 89
+ 2050 127
= 17 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
= 7 1182
imp 9089 89
all 9090
imp 9091 89
imp 9092 8270
all 9093
imp 9094 89
imp 9088 9095
imp 9096 89
imp 9097 89
imp 1098 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 8949
imp 1273 8509
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 1356
imp 9116 89
imp 9117 89
imp 499 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 2899 9126
all 9127
imp 9128 89
imp 807 9129
imp 9130 89
imp 9131 89
imp 1098 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 713 8968
all 9141
all 9142
imp 9143 1006
imp 9144 89
imp 9145 89
imp 763 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9140 9154
all 9155
spec 4141 394 5258
spec 9156 542 9157
spec 9107 17 9158
mp 9076 9159 5258
mp 8858 9046 9160
refl 142
law 9162
subst 4759 142 17 9161 9163
refl 17
law 9165
subst 4264 17 8 5258 9166
+ 1386 5521
= 9168 6610
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
= 1 591
= 591 1
spec 6560 51 6561
+ 142 51
= 1 9179
= 9179 1
s 6968
= 9182 208
add0 127
law 9184
refl 7640
law 9186
subst 9183 6855 127 9185 9187
addS 127 0
law 9189
subst 9181 7640 313 9188 9190
refl 7624
law 9192
subst 9180 7624 313 9191 9193
subst 9177 7624 5405 9178 9194
refl 313
law 9196
subst 9176 313 5405 9195 9197
+ 394 5324
= 5369 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
= 5323 5475
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
+ 142 5521
= 9214 5524
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
+ 5213 5523
= 9168 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 6617 9229
imp 9221 9230
+ 394 6497
+ 51 6499
= 9232 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
+ 127 6497
+ 17 6499
= 9241 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
+ 1549 6497
+ 5213 6499
= 9250 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9249 9258
imp 9240 9259
all 9260
* 1181 5
+ 542 9262
* 1181 1
+ 142 9264
= 9263 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
+ 127 9262
+ 17 9264
= 9273 9274
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
+ 2227 9262
+ 148 9264
= 9282 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9281 9290
imp 9272 9291
all 9292
all 9293
* 1117 5
+ 394 9295
* 1117 1
+ 142 9297
= 9296 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
+ 127 9295
+ 17 9297
= 9306 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
+ 1549 9295
+ 148 9297
= 9315 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9314 9323
imp 9305 9324
all 9325
all 9326
all 9327
spec 4208 542 5258
spec 9328 5 9329
spec 9294 51 9330
spec 9261 1 9331
spec 9231 127 9332
= 549 208
imp 9334 89
all 9335
spec 367 542 5258
spec 6076 542 6081
mp 6074 9338 6083
mp 5431 5258 5258
intro 9340
intro 9341
mp 5441 5258 9342
intro 9343
dne 9344
mp 5431 9339 9345
mp 5449 9337 9346
= 1143 7266
imp 9348 89
all 9349
imp 9350 89
+ 7271 394
= 17 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9351 9357
imp 9358 89
= 7 591
imp 9360 89
all 9361
imp 9362 89
imp 9363 8270
all 9364
imp 9365 89
imp 9359 9366
imp 9367 89
imp 9368 89
imp 1098 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 2899 8528
all 9378
imp 9379 89
imp 807 9380
imp 9381 89
imp 9382 89
imp 1098 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
+ 17 6497
= 9392 9233
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9391 9399
= 7 720
imp 9401 89
all 9402
imp 9403 89
= 7 968
imp 9405 89
all 9406
imp 9407 89
* 5 2514
s 9409
+ 9410 1
= 9411 774
imp 9412 89
all 9413
imp 9414 89
+ 779 9409
= 142 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9415 9421
imp 9422 89
imp 355 9423
imp 1277 9424
all 9425
all 9426
imp 9427 1313
imp 9428 89
imp 9429 89
imp 763 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 1326
imp 9439 89
imp 9440 89
imp 8712 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 1356
imp 9450 89
imp 9451 89
imp 499 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 2899 9460
all 9461
imp 9462 89
imp 807 9463
imp 9464 89
imp 9465 89
imp 1098 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
+ 17 9262
+ 51 9264
= 9475 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9474 9483
all 9484
imp 9408 9485
= 748 968
imp 9487 89
all 9488
imp 9489 89
= 59 1388
imp 9491 89
all 9492
imp 9493 89
= 1 968
imp 4654 9495
imp 9494 9496
all 9497
imp 9498 89
imp 9490 9499
imp 9500 89
+ 2523 1
= 9502 394
imp 9503 89
all 9504
imp 9505 89
imp 9506 1109
= 1111 2522
imp 9508 89
all 9509
imp 9510 89
= 1116 2942
v n26
= 184 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 1139
all 9518
all 9519
s 8420
* 9521 5
s 9522
= 1143 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 394
= 17 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
imp 9536 89
imp 9520 9537
imp 9538 89
imp 9539 89
imp 763 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 1252
imp 9549 89
imp 9550 89
imp 9512 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9511 9565
imp 9566 89
imp 9507 9567
imp 9568 89
imp 9569 2856
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 1356
imp 9578 89
imp 9579 89
imp 499 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 2899 9588
all 9589
imp 9590 89
imp 807 9591
imp 9592 89
imp 9593 89
imp 1098 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
+ 17 9295
+ 51 9297
= 9603 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9602 9611
all 9612
imp 7955 9613
all 9614
imp 9501 9615
spec 4919 549 5258
spec 9616 542 9617
mp 5502 9618 5258
spec 9486 1 9619
refl 549
law 9621
subst 5496 549 208 5258 9622
spec 107 208 5258
subst 201 208 549 9623 9624
mp 9404 9620 9625
spec 9400 17 9626
= 3580 6038
imp 9628 89
all 9629
imp 9630 89
+ 6043 542
= 17 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9631 9637
imp 9638 89
imp 4405 8528
all 9640
imp 9641 89
imp 9639 9642
imp 9643 89
imp 9644 89
imp 1098 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
subst 9653 549 208 5258 5258
mp 9377 9627 9654
mp 9221 5258 9655
intro 9656
gen 9657
mp 9336 9347 9658
intro 9659
dne 9660
mp 9213 9333 9661
imp 1554 2684
all 9663
all 9664
= 3580 1559
imp 9666 89
all 9667
imp 9668 89
+ 1564 542
= 17 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9669 9675
imp 9676 89
imp 9677 89
imp 9665 9678
imp 9679 89
imp 9680 89
imp 763 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 8371 3760
imp 9690 89
imp 9691 89
imp 8344 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 1969 3150
all 9701
all 9702
imp 9703 8938
imp 9704 89
imp 9705 89
imp 763 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 119
imp 9700 9715
= 2756 1181
imp 9717 89
all 9718
imp 9719 89
imp 9720 1109
+ 1181 1
= 9722 1181
imp 9723 89
all 9724
imp 9725 89
+ 1660 127
= 9727 1660
= 592 2777
imp 9729 89
all 9730
imp 9731 89
+ 2782 142
= 17 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9732 9738
imp 9739 89
imp 9740 89
imp 2774 9741
imp 9742 89
imp 9743 89
imp 763 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 1249
imp 9753 89
imp 9754 89
imp 2802 9755
imp 9756 89
imp 9757 89
imp 9728 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9726 9772
imp 9773 89
imp 9721 9774
imp 9775 89
imp 1628 2839
all 9777
all 9778
= 695 1634
imp 9780 89
all 9781
imp 9782 89
+ 1639 127
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 89
imp 9779 9792
imp 9793 89
imp 9794 89
imp 763 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 3760
imp 9804 89
imp 9805 89
imp 9776 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 8108 119
imp 9814 9815
all 9816
= 2503 1117
imp 9818 89
all 9819
imp 9820 89
imp 9821 1109
+ 1117 1
= 9823 1117
imp 9824 89
all 9825
imp 9826 89
+ 1144 127
= 9828 1144
= 592 2525
imp 9830 89
all 9831
imp 9832 89
+ 2530 142
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 89
imp 2521 9842
imp 9843 89
imp 9844 89
imp 763 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 1249
imp 9854 89
imp 9855 89
imp 2550 9856
imp 9857 89
imp 9858 89
imp 9829 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9827 9873
imp 9874 89
imp 9822 9875
imp 9876 89
imp 3079 4044
all 9878
all 9879
= 695 3085
imp 9881 89
all 9882
imp 9883 89
+ 3090 127
= 17 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9884 9890
imp 9891 89
imp 9892 89
imp 9880 9893
imp 9894 89
imp 9895 89
imp 763 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 3760
imp 9905 89
imp 9906 89
imp 9877 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 1664 788
all 9916
all 9917
imp 9918 8360
imp 9919 89
imp 9920 89
imp 763 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 119
imp 9915 9930
all 9931
all 9932
spec 5029 542 5258
spec 9933 394 9934
spec 9817 1 9935
spec 9716 127 9936
mp 8119 9937 5258
mp 9689 9938 5258
= 5522 6610
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
spec 924 542 5258
spec 9946 1 9947
subst 6617 1 127 9939 9948
mp 9206 9662 9949
subst 9175 5405 313 9198 9950
subst 8828 8 17 9167 9951
subst 8828 17 142 9164 9952
intro 9953
mp 3189 5258 5258
intro 9955
intro 9956
mp 8120 5258 9957
intro 9958
dne 9959
mp 3189 9954 9960
intro 9961
mp 8119 5258 5258
intro 9963
intro 9964
mp 8120 5258 9965
intro 9966
dne 9967
mp 8119 9962 9968
intro 9969
mp 8121 5258 5258
intro 9971
intro 9972
mp 8123 5258 9973
intro 9974
dne 9975
mp 8121 9970 9976
intro 9977
mp 8021 5258 5258
intro 9979
intro 9980
mp 8123 5258 9981
intro 9982
dne 9983
mp 8021 9978 9984
intro 9985
mp 8124 9986 5258
mp 8820 5258 9987
intro 9988
gen 9989
mp 8126 5258 9990
intro 9991
dne 9992
mp 8811 5258 9993
intro 9994
gen 9995
mp 8129 8803 9996
intro 9997
dne 9998
mp 7387 5258 9999
intro 10000
gen 10001
mp 7826 7951 10002
intro 10003
dne 10004
intro 10005
intro 10006
intro 10007
gen 10008
gen 10009
gen 10010
gen 10011
mp 5059 7790 10012
intro 10013
= 127 17
= 142 1
= 69 1
= 749 1
* 51 17
spec 56 17 5258
= 749 55
imp 4988 1412
imp 10022 89
imp 10023 89
imp 763 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 9665 2265
imp 10033 89
imp 10034 89
imp 763 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 9665 7557
imp 10044 89
imp 10045 89
imp 763 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 119
imp 10043 10055
imp 9703 1989
imp 10057 89
imp 10058 89
imp 763 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 9715
all 10068
imp 823 1293
all 10070
all 10071
imp 10072 1900
imp 10073 89
imp 10074 89
imp 763 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10072 858
imp 10084 89
imp 10085 89
imp 763 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 119
imp 10083 10095
all 10096
all 10097
spec 3255 142 5258
spec 10098 394 10099
spec 10069 1 10100
spec 10056 17 10101
mp 4999 10102 5258
mp 10032 10103 5258
refl 55
law 10105
subst 10021 1 17 10104 10106
subst 10018 10019 17 10020 10107
= 69 64
= 1611 549
imp 10110 89
all 10111
imp 10112 89
imp 10113 206
= 5452 549
imp 10115 89
all 10116
imp 10117 89
+ 1388 127
= 10119 1388
= 592 1634
imp 10121 89
all 10122
imp 10123 89
+ 1639 142
= 17 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10124 10130
imp 10131 89
imp 10132 89
imp 1631 10133
imp 10134 89
imp 10135 89
imp 763 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 2074
imp 10145 89
imp 10146 89
imp 1659 10147
imp 10148 89
imp 10149 89
imp 10120 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10118 10164
imp 10165 89
imp 10114 10166
imp 10167 89
imp 10168 1849
spec 4953 394 5258
spec 10169 5 10170
mp 4985 10171 5258
refl 59
law 10173
subst 10109 5 51 10172 10174
subst 10017 55 17 10108 10175
subst 10016 59 17 10176 5258
intro 10177
mp 3759 5258 5258
intro 10179
intro 10180
mp 5000 5258 10181
intro 10182
dne 10183
mp 3759 10178 10184
intro 10185
mp 4999 5258 5258
intro 10187
intro 10188
mp 5000 5258 10189
intro 10190
dne 10191
mp 4999 10186 10192
intro 10193
mp 5001 5258 5258
intro 10195
intro 10196
mp 5003 5258 10197
intro 10198
dne 10199
mp 5001 10194 10200
intro 10201
mp 4985 5258 5258
intro 10203
intro 10204
mp 5003 5258 10205
intro 10206
dne 10207
mp 4985 10202 10208
intro 10209
mp 5004 10210 5258
mp 10015 5258 10211
intro 10212
gen 10213
mp 5006 5258 10214
intro 10215
dne 10216
mp 37 5258 10217
intro 10218
gen 10219
mp 5009 5258 10220
intro 10221
dne 10222
intro 10223
intro 10224
gen 10225
gen 10226
gen 10227
gen 10228
mp 5030 10014 10229
intro 10230
imp 4924 1738
imp 1608 1795
imp 10233 89
imp 10234 89
imp 1423 10235
imp 10236 89
imp 10237 89
imp 4930 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 4929 10252
imp 10253 89
imp 10232 10254
imp 10255 89
= 695 127
imp 10257 89
all 10258
imp 10259 89
imp 10260 1109
= 128 127
imp 10262 89
all 10263
imp 10264 89
= 2227 542
imp 1584 2279
imp 10267 89
imp 10268 89
imp 10266 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10265 10283
imp 10284 89
imp 10261 10285
imp 10286 89
imp 10260 206
imp 1584 2304
imp 10289 89
imp 10290 89
imp 10266 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10265 10305
imp 10306 89
imp 10288 10307
imp 10308 89
imp 10309 119
imp 10287 10310
= 592 142
imp 10312 89
all 10313
imp 10314 89
imp 10315 1109
= 143 142
imp 10317 89
all 10318
imp 10319 89
= 1940 549
imp 2252 2003
imp 10322 89
imp 10323 89
imp 10321 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10320 10338
imp 10339 89
imp 10316 10340
imp 10341 89
imp 10315 206
imp 2252 4779
imp 10344 89
imp 10345 89
imp 10321 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10320 10360
imp 10361 89
imp 10343 10362
imp 10363 89
imp 10364 119
imp 10342 10365
all 10366
= 1143 127
imp 10368 89
all 10369
imp 10370 89
imp 10371 1109
= 128 394
imp 10373 89
all 10374
imp 10375 89
= 2227 720
imp 1965 2279
imp 10378 89
imp 10379 89
imp 10377 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10376 10394
imp 10395 89
imp 10372 10396
imp 10397 89
imp 10371 206
imp 1965 2304
imp 10400 89
imp 10401 89
imp 10377 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10376 10416
imp 10417 89
imp 10399 10418
imp 10419 89
imp 10420 119
imp 10398 10421
all 10422
all 10423
spec 2330 5 5258
spec 10424 5 10425
spec 10367 1 10426
spec 10311 51 10427
mp 4951 10428 5258
spec 2357 5 5258
mp 10256 10429 10430
intro 10431
gen 10432
gen 10433
mp 4954 10231 10434
intro 10435
s 6
+ 10437 1
= 10438 127
imp 10439 89
all 10440
imp 10441 89
s 792
* 10443 5
s 10444
= 695 10445
imp 10446 89
all 10447
imp 10448 89
* 1 10445
+ 10450 127
= 17 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
= 7 2099
imp 10459 89
all 10460
imp 10461 89
imp 10462 2875
all 10463
imp 10464 89
imp 10458 10465
imp 10466 89
imp 10467 89
imp 1098 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 4913
all 10477
imp 10442 10478
imp 4916 10479
all 10480
+ 51 3772
= 4355 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 3489 10489
all 10490
imp 255 10491
ind 4916
imp 3475 2875
all 10494
imp 10495 89
imp 3471 10496
imp 10497 89
imp 10498 89
imp 1098 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 1849
imp 2571 3356
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 1356
imp 10517 89
imp 10518 89
imp 499 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 3475 10527
all 10528
imp 10529 89
imp 3471 10530
imp 10531 89
imp 10532 89
imp 1098 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 1849
all 10542
spec 3492 17 5258
spec 10543 5 10544
spec 10508 1 10545
mp 3489 10546 5258
subst 4655 1 51 10547 5577
spec 7330 51 7331
subst 4913 51 1 10548 10549
intro 10550
gen 10551
intro 10552
mp 10492 10493 10553
imp 3714 1326
imp 10555 89
imp 10556 89
imp 3758 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 3190
imp 10566 89
imp 10567 89
imp 3931 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
s 2099
* 10576 5
s 10577
= 695 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 127
= 17 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
= 7 3784
imp 10592 89
all 10593
imp 10594 89
imp 10595 2623
all 10596
imp 10597 89
imp 10591 10598
imp 10599 89
imp 10600 89
imp 1098 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
= 592 7793
imp 10610 89
all 10611
imp 10612 89
+ 7798 142
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
imp 7810 8007
all 10622
imp 10623 89
imp 10621 10624
imp 10625 89
imp 10626 89
imp 1098 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
= 1104 1297
imp 10636 89
all 10637
imp 10638 89
imp 10639 1109
= 1611 968
imp 10641 89
all 10642
imp 10643 89
+ 1973 127
= 10645 1117
= 184 1145
imp 10647 89
all 10648
imp 10649 89
imp 10650 1139
all 10651
all 10652
* 3804 5
s 10654
= 592 10655
imp 10656 89
all 10657
imp 10658 89
* 1 10655
+ 10660 142
= 17 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10659 10666
imp 10667 89
imp 10668 89
imp 10653 10669
imp 10670 89
imp 10671 89
imp 763 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 1249
imp 10681 89
imp 10682 89
imp 1172 10683
imp 10684 89
imp 10685 89
imp 10646 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10644 10700
imp 10701 89
imp 10640 10702
imp 10703 89
imp 2373 1293
all 10705
all 10706
= 695 2379
imp 10708 89
all 10709
imp 10710 89
+ 2384 127
= 17 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
imp 10719 89
imp 10707 10720
imp 10721 89
imp 10722 89
imp 763 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 1326
imp 10732 89
imp 10733 89
imp 10704 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 3190
imp 10743 89
imp 10744 89
imp 10635 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10609 10753
imp 2899 3050
all 10755
imp 10756 89
imp 807 10757
imp 10758 89
imp 10759 89
imp 1098 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 2929 8270
all 10769
imp 10770 89
imp 2925 10771
imp 10772 89
imp 10773 89
imp 1098 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
= 3257 542
imp 10783 89
all 10784
imp 10785 89
imp 10786 1109
= 1618 1388
imp 10788 89
all 10789
imp 10790 89
= 1623 1173
imp 3302 3113
imp 10793 89
imp 10794 89
imp 10792 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10791 10809
imp 10810 89
imp 10787 10811
imp 10812 89
imp 1392 3339
all 10814
all 10815
imp 10816 3166
imp 10817 89
imp 10818 89
imp 763 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 1326
imp 10828 89
imp 10829 89
imp 10813 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 3190
imp 10839 89
imp 10840 89
imp 10782 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10768 10849
all 10850
imp 2899 7930
all 10852
imp 10853 89
imp 807 10854
imp 10855 89
imp 10856 89
imp 1098 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 8476 3031
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 1356
imp 10874 89
imp 10875 89
imp 499 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 2929 10884
all 10885
imp 10886 89
imp 2925 10887
imp 10888 89
imp 10889 89
imp 1098 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 8573 3180
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 3190
imp 10907 89
imp 10908 89
imp 10898 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10865 10917
all 10918
all 10919
spec 3205 127 5258
spec 10920 17 10921
spec 10851 6 10922
spec 10754 1 10923
mp 10476 10924 5258
= 5352 5416
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
+ 1386 5322
= 10933 5325
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
+ 51 0
add0 51
law 10942
= 5609 5416
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
= 5894 5475
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
+ 5213 5324
= 10933 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 5332 10965
imp 10957 10966
= 7732 5524
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
= 7741 9222
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 6617 10981
imp 10974 10982
all 10983
+ 542 6497
+ 142 6499
= 10985 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
+ 2227 6497
+ 148 6499
= 10994 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 9249 11002
imp 10993 11003
all 11004
all 11005
+ 394 9262
= 11007 9265
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
+ 1549 9262
= 11015 9283
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 9281 11022
imp 11014 11023
all 11024
all 11025
all 11026
spec 4208 394 5258
spec 11027 5 11028
spec 11006 51 11029
spec 10984 1 11030
spec 10967 0 11031
imp 7806 10624
imp 11033 89
imp 11034 89
imp 1098 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 5482
= 592 542
imp 11045 89
all 11046
imp 11047 89
= 2429 542
imp 11049 89
all 11050
imp 11051 89
= 592 792
imp 11053 89
all 11054
imp 11055 89
= 1143 2099
imp 11057 89
all 11058
imp 11059 89
= 2100 5
imp 11061 89
all 11062
imp 11063 89
= 1143 5
imp 11065 89
all 11066
imp 11067 89
imp 11064 11068
imp 11060 11069
= 3580 17
imp 11071 89
all 11072
imp 11073 89
= 3580 5
imp 11075 89
all 11076
imp 11077 89
imp 123 11078
imp 11074 11079
all 11080
spec 140 313 5258
spec 11081 1340 11082
spec 11070 394 11083
spec 117 313 5258
mp 11056 11084 11085
mp 11052 11086 5258
mp 11048 5258 11087
spec 11044 5 11088
mp 3931 11089 5258
mp 10950 11032 11090
+ 0 5324
= 5369 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 5318 11099
spec 4223 394 5258
spec 11100 1 11101
= 246 591
imp 11103 89
all 11104
imp 11105 89
= 246 593
imp 11107 89
all 11108
imp 11109 89
= 2100 549
imp 11111 89
all 11112
imp 11113 89
imp 10742 5318
imp 11114 11115
imp 11110 11116
imp 5442 11117
= 3257 142
imp 11119 89
all 11120
imp 11121 89
imp 11122 1109
= 143 1388
imp 11124 89
all 11125
imp 11126 89
= 1940 1173
imp 3302 2003
imp 11129 89
imp 11130 89
imp 11128 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11127 11145
imp 11146 89
imp 11123 11147
imp 11148 89
imp 1213 3339
all 11150
all 11151
imp 11152 1232
imp 11153 89
imp 11154 89
imp 763 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 1326
imp 11164 89
imp 11165 89
imp 11149 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 5336
imp 1213 11175
imp 255 11176
imp 5502 11177
all 11178
= 2756 142
imp 11180 89
all 11181
imp 11182 89
imp 11183 1109
= 143 1181
imp 11185 89
all 11186
imp 11187 89
= 1940 1660
imp 2802 2003
imp 11190 89
imp 11191 89
imp 11189 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11188 11206
imp 11207 89
imp 11184 11208
imp 11209 89
imp 11210 4061
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 6511
imp 1277 11219
imp 255 11220
imp 9501 11221
all 11222
all 11223
spec 4903 394 5258
spec 11224 142 11225
spec 11179 313 11226
spec 11118 1 11227
mp 5397 11228 5258
spec 250 127 5258
mp 11106 11229 11230
mp 11052 11231 5258
mp 10565 11232 5258
mp 5272 11102 11233
mp 5283 11091 11234
subst 10940 10941 51 10943 11235
subst 5482 8 17 9167 11236
intro 11237
mp 10566 5258 9957
intro 11239
dne 11240
mp 3189 11238 11241
intro 11242
mp 10565 5258 5258
intro 11244
intro 11245
mp 10566 5258 11246
intro 11247
dne 11248
mp 10565 11243 11249
intro 11250
mp 10567 5258 5258
intro 11252
intro 11253
mp 10569 5258 11254
intro 11255
dne 11256
mp 10567 11251 11257
intro 11258
mp 3931 5258 5258
intro 11260
intro 11261
mp 10569 5258 11262
intro 11263
dne 11264
mp 3931 11259 11265
intro 11266
mp 10570 11267 5258
mp 10932 5258 11268
intro 11269
gen 11270
mp 10572 5258 11271
intro 11272
dne 11273
mp 5351 5258 11274
intro 11275
gen 11276
mp 10575 10925 11277
intro 11278
dne 11279
intro 11280
gen 11281
intro 11282
intro 11283
gen 11284
mp 10481 10554 11285
intro 11286
gen 11287
gen 11288
mp 4920 10436 11289
intro 11290
= 1056 17
imp 11292 89
all 11293
imp 11294 89
= 4176 127
imp 11296 89
all 11297
imp 11298 89
subst 4264 17 59 5258 9166
= 4176 17
imp 11301 89
all 11302
imp 11303 89
imp 5715 6215
= 5324 17
imp 11306 89
all 11307
imp 11308 89
= 5324 69
imp 11310 89
all 11311
imp 11312 89
imp 11309 11313
all 11314
spec 279 394 5258
spec 11315 5 11316
spec 11305 1 11317
imp 2641 206
imp 1209 2074
imp 11320 89
imp 11321 89
imp 1659 11322
imp 11323 89
imp 11324 89
imp 2647 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 2646 11339
imp 11340 89
imp 11319 11341
imp 11342 89
imp 11343 5318
imp 4486 89
= 3065 17
imp 11346 89
all 11347
imp 11348 89
imp 11349 206
= 25 720
imp 11351 89
all 11352
imp 11353 89
= 1549 1181
imp 3110 2191
imp 11356 89
imp 11357 89
imp 11355 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11354 11372
imp 11373 89
imp 11350 11374
imp 11375 89
imp 11376 5336
all 11377
imp 2929 11378
imp 207 11379
imp 5442 11380
spec 4884 394 5258
spec 11381 127 11382
mp 5397 11383 5258
= 0 127
= 0 1
imp 11386 89
imp 259 11387
spec 204 0 5258
spec 11388 127 11389
mp 389 11390 5258
refl 127
law 11392
subst 4890 127 0 5258 11393
mp 11385 11391 11394
intro 11395
mp 11345 11384 11396
mp 11048 11397 5258
spec 11344 5 11398
mp 4028 11399 5258
mp 11304 11318 11400
subst 5318 59 17 11300 11401
intro 11402
mp 1325 5258 5258
intro 11404
intro 11405
mp 4059 5258 11406
intro 11407
dne 11408
mp 1325 11403 11409
intro 11410
mp 4058 5258 5258
intro 11412
intro 11413
mp 4059 5258 11414
intro 11415
dne 11416
mp 4058 11411 11417
intro 11418
mp 4060 5258 5258
intro 11420
intro 11421
mp 4062 5258 11422
intro 11423
dne 11424
mp 4060 11419 11425
intro 11426
mp 4028 5258 5258
intro 11428
intro 11429
mp 4062 5258 11430
intro 11431
dne 11432
mp 4028 11427 11433
intro 11434
mp 4063 11435 5258
mp 11299 5258 11436
intro 11437
gen 11438
mp 4065 5258 11439
intro 11440
dne 11441
mp 11295 5258 11442
intro 11443
gen 11444
mp 4068 5258 11445
intro 11446
dne 11447
intro 11448
intro 11449
intro 11450
intro 11451
gen 11452
gen 11453
gen 11454
gen 11455
mp 4904 11291 11456
intro 11457
imp 4229 453
all 11459
imp 4830 2755
all 11461
imp 4855 4804
all 11463
imp 665 11464
imp 11462 11465
imp 4492 11466
imp 4896 11467
all 11468
spec 4867 5 5258
spec 11469 1 11470
spec 4865 5 11471
mp 4878 11472 5258
mp 409 11473 5258
+ 5160 1
= 11475 127
imp 11476 89
all 11477
imp 11478 89
= 7 5160
imp 11480 89
all 11481
imp 11482 89
= 184 5213
imp 11484 89
all 11485
imp 11486 89
+ 5213 1
= 11488 5
imp 11489 89
all 11490
imp 11491 89
imp 11492 201
imp 11487 11493
= 695 5
imp 11495 89
all 11496
imp 11497 89
imp 123 11498
imp 2187 11499
all 11500
spec 140 208 5258
spec 11501 246 11502
spec 11494 17 11503
= 208 246
imp 7601 201
spec 125 208 5258
spec 11506 246 11507
mp 11505 11508 7619
mp 11483 11504 11509
= 19 127
imp 11511 89
all 11512
imp 11513 89
= 11475 18
imp 11515 89
all 11516
imp 11517 89
= 11488 4144
imp 11519 89
all 11520
imp 11521 89
+ 4144 1
= 11523 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 11492
imp 11522 11528
+ 5405 1
= 11530 17
imp 11531 89
all 11532
imp 11533 89
= 11530 5
imp 11535 89
all 11536
imp 11537 89
imp 123 11538
imp 11534 11539
all 11540
spec 140 246 5258
spec 11541 8 11542
spec 11529 17 11543
= 11488 150
imp 11545 89
all 11546
imp 11547 89
imp 123 11548
imp 523 11549
= 11488 6527
imp 11551 89
all 11552
imp 11553 89
imp 123 11554
imp 389 11555
all 11556
all 11550
all 11558
spec 159 51 5258
spec 11559 5 11560
spec 11557 1 11561
spec 11550 1 11562
= 0 5
imp 11564 89
= 2 17
imp 11566 89
all 11567
imp 11568 89
imp 11387 259
imp 112 11570
spec 225 0 5258
spec 11571 5 11572
spec 112 5 5258
mp 11569 11573 11574
refl 0
law 11576
subst 206 0 5 5258 11577
mp 1109 5258 11578
intro 11579
mp 11565 11575 11580
mp 255 11563 11581
spec 107 1 5258
mp 107 11582 11583
mp 11518 11544 11584
= 18 1
imp 11586 11527
spec 125 8 5258
spec 11587 17 11588
mp 4225 5258 5258
intro 11590
intro 11591
mp 4228 5258 11592
intro 11593
dne 11594
= 25 183
imp 11596 89
all 11597
imp 11598 89
= 128 313
imp 11600 89
all 11601
imp 11602 89
imp 11498 136
imp 11603 11604
imp 123 665
imp 4775 11606
all 11607
spec 140 5 5258
spec 11608 6 11609
spec 11605 17 11610
spec 117 5 5258
mp 11599 11611 11612
mp 985 11613 5258
mp 405 11595 11614
mp 216 11589 11615
mp 11514 11585 11616
mp 11479 11510 11617
intro 11618
gen 11619
mp 11460 11474 11620
spec 107 5 5258
mp 4929 11621 11622
intro 11623
intro 11624
intro 11625
gen 11626
gen 11627
mp 4885 11458 11628
intro 11629
imp 147 129
imp 2226 206
imp 11632 89
imp 11631 11633
imp 11634 89
imp 11635 89
all 11636
= 25 142
imp 11638 89
all 11639
imp 11640 89
imp 11641 291
imp 4775 206
imp 11643 89
imp 11642 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
spec 4233 5 5258
spec 11649 17 11650
imp 2367 1109
= 1940 542
imp 1584 2003
imp 11654 89
imp 11655 89
imp 11653 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 147 11670
imp 11671 89
imp 11652 11672
imp 11673 89
= 1111 127
imp 11675 89
all 11676
imp 11677 89
= 1143 542
imp 11679 89
all 11680
imp 11681 89
= 1618 142
imp 11683 89
all 11684
imp 11685 89
= 6527 127
imp 2033 206
imp 6655 89
all 11689
imp 11690 89
= 1116 549
imp 2252 11322
imp 11693 89
imp 11694 89
imp 11692 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11691 11709
imp 11710 89
imp 11688 11711
imp 11712 89
imp 11713 5272
imp 11687 11714
imp 11686 11715
imp 713 11716
imp 11682 11717
imp 5397 11718
= 3580 549
imp 11720 89
all 11721
imp 11722 89
= 695 549
imp 11724 89
all 11725
imp 11726 89
= 5452 17
imp 11728 89
all 11729
imp 11730 89
= 5595 5
imp 713 206
= 1618 17
imp 11734 89
all 11735
imp 11736 89
= 1623 394
imp 1695 2074
imp 11739 89
imp 11740 89
imp 1423 11741
imp 11742 89
imp 11743 89
imp 11738 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11737 11758
imp 11759 89
imp 11733 11760
imp 11761 89
imp 11762 5318
imp 11732 11763
imp 11731 11764
imp 11727 11765
imp 11723 11766
imp 5442 11767
all 11768
= 1611 720
imp 11770 89
all 11771
imp 11772 89
= 695 720
imp 11774 89
all 11775
imp 11776 89
= 5512 17
imp 11778 89
all 11779
imp 11780 89
= 7698 5
imp 823 206
= 10119 394
imp 1423 10147
imp 11785 89
imp 11786 89
imp 11784 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11731 11801
imp 11802 89
imp 11783 11803
imp 11804 89
imp 11805 5336
imp 11782 11806
imp 11781 11807
imp 11777 11808
imp 11773 11809
imp 5502 11810
all 11811
all 11812
= 592 968
imp 11814 89
all 11815
imp 11816 89
= 695 968
imp 11818 89
all 11819
imp 11820 89
= 8027 17
imp 11822 89
all 11823
imp 11824 89
imp 4800 6511
imp 4770 11826
imp 11825 11827
imp 11821 11828
imp 11817 11829
imp 9501 11830
all 11831
all 11832
all 11833
spec 4814 142 5258
spec 11834 127 11835
spec 11813 1 11836
spec 11769 17 11837
spec 11719 5 11838
mp 4765 11839 5258
mp 2033 11840 5258
imp 11691 144
imp 1939 206
imp 11843 89
imp 11842 11844
imp 11845 89
imp 11846 2502
spec 11847 1 5258
mp 11635 11848 5258
mp 2755 11841 11849
mp 11678 11850 5258
mp 11631 5258 5258
intro 11852
intro 11853
mp 11634 5258 11854
intro 11855
dne 11856
= 143 591
imp 11858 89
all 11859
imp 11860 89
= 1111 593
imp 11862 89
all 11863
imp 11864 89
imp 11068 6358
imp 11865 11866
imp 6671 89
all 11868
imp 11869 89
imp 123 11870
imp 11737 11871
all 11872
spec 140 127 5258
spec 11873 313 11874
spec 11867 17 11875
spec 117 127 5258
mp 11861 11876 11877
imp 11870 11068
imp 11682 11879
spec 11081 142 11082
spec 11880 17 11881
mp 2033 11882 5258
mp 11678 11883 5258
mp 2221 11878 11884
mp 147 11857 11885
mp 129 11851 11886
mp 11674 11887 5258
mp 11295 5258 11888
intro 11889
gen 11890
mp 11637 11651 11891
intro 11892
dne 11893
intro 11894
gen 11895
intro 11896
intro 11897
intro 11898
intro 11899
gen 11900
gen 11901
gen 11902
mp 4868 11630 11903
intro 11904
imp 1876 89
all 11906
spec 1547 5 5258
imp 1395 3166
imp 11909 89
imp 11910 89
imp 763 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
spec 1547 142 5258
= 5324 142
imp 11923 89
all 11924
imp 11925 89
= 5324 4345
imp 11927 89
all 11928
imp 11929 89
imp 11930 11926
imp 11926 11930
imp 11932 89
imp 11931 11933
imp 5495 4595
all 11935
* 394 17
= 59 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 398
imp 398 11941
imp 11943 89
imp 11942 11944
imp 11945 89
imp 4620 11946
= 59 7012
imp 11948 89
all 11949
imp 11950 89
imp 11951 4559
imp 4559 11951
imp 11953 89
imp 11952 11954
imp 11955 89
imp 4620 11956
all 11957
spec 4632 127 5258
spec 11958 1 11959
spec 11947 549 11960
= 5523 17
imp 11962 89
all 11963
imp 11964 89
spec 196 542 5258
= 8027 549
imp 11967 89
all 11968
imp 11969 89
= 3065 1388
imp 11971 89
all 11972
imp 11973 89
= 8290 5
imp 11975 89
all 11976
imp 11977 89
= 3065 5
imp 11979 89
all 11980
imp 11981 89
imp 11978 11982
imp 11974 11983
= 1104 17
imp 11985 89
all 11986
imp 11987 89
= 1104 5
imp 11989 89
all 11990
imp 11991 89
imp 123 11992
imp 11988 11993
all 11994
spec 140 764 5258
spec 11995 720 11996
spec 11984 542 11997
mp 10644 11998 5258
imp 1972 8938
imp 12000 89
imp 12001 89
imp 763 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
= 6499 5
imp 12011 89
all 12012
imp 12013 89
= 8290 720
imp 12015 89
all 12016
imp 12017 89
imp 12014 12018
imp 12010 12019
= 9264 5
imp 12021 89
all 12022
imp 12023 89
= 9722 17
imp 12025 89
all 12026
imp 12027 89
imp 12024 12028
imp 1511 12029
all 12030
spec 4681 720 5258
mp 9501 12032 5258
spec 12031 542 12033
spec 12020 5 12034
mp 2276 12035 5258
mp 11965 12036 5258
mp 11970 11999 12037
mp 10113 11966 12038
intro 12039
mp 9498 5258 5258
intro 12041
intro 12042
mp 9500 5258 12043
intro 12044
dne 12045
spec 9497 1 12046
mp 5495 12047 5258
mp 4654 12048 5258
subst 446 1 720 12049 5258
mp 11965 12040 12050
intro 12051
dne 12052
intro 12053
intro 12054
gen 12055
mp 11936 11961 12056
mp 11931 5258 5258
intro 12058
intro 12059
mp 11934 12057 12060
intro 12061
dne 12062
* 4345 17
= 5324 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 11930
imp 11930 12068
imp 12070 89
imp 12069 12071
imp 5495 4618
all 12073
* 11937 127
= 59 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 11941
imp 11941 12079
imp 12081 89
imp 12080 12082
imp 12083 89
imp 4667 12084
* 542 127
* 12086 17
= 59 12087
imp 12088 89
all 12089
imp 12090 89
= 59 12086
imp 12092 89
all 12093
imp 12094 89
imp 12091 12095
imp 12095 12091
imp 12097 89
imp 12096 12098
imp 12099 89
imp 4620 12100
all 12101
spec 4632 268 5258
spec 12102 5 12103
spec 12085 549 12104
= 5523 127
imp 12106 89
all 12107
imp 12108 89
= 3065 720
imp 12110 89
all 12111
imp 12112 89
spec 196 549 5258
= 8027 720
imp 12115 89
all 12116
imp 12117 89
= 3065 968
imp 12119 89
all 12120
imp 12121 89
= 1104 1388
imp 12123 89
all 12124
imp 12125 89
imp 11978 11992
imp 12126 12127
= 3257 17
imp 12129 89
all 12130
imp 12131 89
= 3257 5
imp 12133 89
all 12134
imp 12135 89
imp 123 12136
imp 12132 12137
all 12138
spec 140 1297 5258
spec 12139 720 12140
spec 12128 549 12141
mp 12122 12142 5258
imp 1180 8097
imp 12144 89
imp 12145 89
imp 763 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
= 8290 968
imp 12155 89
all 12156
imp 12157 89
imp 12014 12158
imp 12154 12159
spec 12031 549 12033
spec 12160 17 12161
mp 2252 12162 5258
mp 12109 12163 5258
mp 12118 12143 12164
mp 12113 12114 12165
intro 12166
subst 527 1 720 12049 5258
mp 12109 12167 12168
intro 12169
dne 12170
intro 12171
intro 12172
gen 12173
mp 12074 12105 12174
mp 12069 5258 5258
intro 12176
intro 12177
mp 12072 12175 12178
intro 12179
dne 12180
* 59 127
* 268 5
* 69 142
= 12184 1
* 1 3565
= 1 12064
= 12064 1
* 870 5
* 5 142
* 12190 17
= 12191 1
* 1 163
* 5 161
= 12194 59
* 1 142
= 3772 12196
spec 66 127 5258
spec 12197 5 12198
refl 12193
law 12200
subst 12195 163 3565 12199 12201
* 12190 1
* 5 3772
= 12203 12204
spec 86 1 5258
spec 85 127 12206
spec 12205 5 12207
subst 12192 12193 12186 12202 12208
= 12064 5936
spec 12197 1 12198
refl 12183
law 12212
subst 12210 268 870 12211 12213
subst 12188 12189 12186 12209 12214
subst 12187 12183 12186 12215 12213
* 64 127
* 6283 1
* 5 70
= 12218 12219
spec 85 5 12206
spec 12220 127 12221
= 12184 12196
refl 12182
law 12224
subst 12223 59 64 6312 12225
subst 12185 12217 12186 12222 12226
subst 12185 12186 12183 12216 12227
= 1 12184
+ 542 394
= 12230 142
= 1143 549
imp 12232 89
all 12233
imp 12234 89
imp 12235 4486
= 5452 394
imp 12237 89
all 12238
imp 12239 89
= 10119 720
* 59 549
= 12242 17
imp 12243 89
imp 1243 12244
imp 12245 89
imp 12246 89
imp 10144 12247
imp 12248 89
imp 12249 89
imp 1965 12250
imp 12251 89
imp 12252 89
imp 12241 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12240 12267
imp 12268 89
imp 12236 12269
imp 12270 89
imp 3736 1616
= 5512 542
imp 12273 89
all 12274
imp 12275 89
+ 1181 127
= 12277 968
= 592 3085
imp 12279 89
all 12280
imp 12281 89
+ 3090 142
= 17 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 89
imp 3082 12291
imp 12292 89
imp 12293 89
imp 763 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 1701
imp 12303 89
imp 12304 89
imp 4007 12305
imp 12306 89
imp 12307 89
imp 12278 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12276 12322
imp 12323 89
imp 12272 12324
imp 12325 89
+ 549 542
= 12327 394
= 3580 1398
imp 12329 89
all 12330
imp 12331 89
+ 1403 542
= 17 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
imp 1395 12341
imp 12342 89
imp 12343 89
imp 763 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 1557 7557
imp 12353 89
imp 12354 89
imp 763 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
* 70 142
= 12364 127
imp 12363 12365
imp 2252 12366
imp 12352 12367
imp 12328 12368
imp 12326 12369
= 394 0
imp 10644 12371
= 8032 1388
* 59 968
= 12374 17
imp 12375 89
imp 1243 12376
imp 12377 89
imp 12378 89
imp 8057 12379
imp 12380 89
imp 12381 89
imp 1659 12382
imp 12383 89
imp 12384 89
imp 12373 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 11970 12399
imp 12400 89
imp 12372 12401
imp 12402 89
+ 720 549
= 12404 542
imp 1557 8871
imp 12406 89
imp 12407 89
imp 763 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
= 1244 142
imp 12010 12417
imp 1209 12418
imp 12416 12419
imp 12405 12420
imp 12403 12421
all 12422
= 542 0
imp 11974 12424
= 8295 1181
* 59 1388
= 12427 17
imp 12428 89
imp 1243 12429
imp 12430 89
imp 12431 89
imp 8320 12432
imp 12433 89
imp 12434 89
imp 3110 12435
imp 12436 89
imp 12437 89
imp 12426 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12018 12452
imp 12453 89
imp 12425 12454
imp 12455 89
+ 968 720
= 12457 549
imp 12154 3497
imp 1695 12459
imp 2252 12460
imp 12458 12461
imp 12456 12462
all 12463
all 12464
= 1104 1181
imp 12466 89
all 12467
imp 12468 89
= 549 0
imp 12469 12470
= 9722 968
imp 12472 89
all 12473
imp 12474 89
= 9727 1117
* 59 1181
= 12477 17
imp 12478 89
imp 1243 12479
imp 12480 89
imp 12481 89
imp 9752 12482
imp 12483 89
imp 12484 89
imp 1172 12485
imp 12486 89
imp 12487 89
imp 12476 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12475 12502
imp 12503 89
imp 12471 12504
imp 12505 89
imp 1243 12243
imp 10144 12507
imp 1965 12508
imp 12241 12509
imp 12506 12510
all 12511
all 12512
all 12513
= 3257 1117
imp 12515 89
all 12516
imp 12517 89
imp 12518 1616
= 9823 1388
imp 12520 89
all 12521
imp 12522 89
= 9828 1173
imp 9853 1701
imp 12525 89
imp 12526 89
imp 3302 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 12523 12544
imp 12545 89
imp 12519 12546
imp 12547 89
imp 12302 1917
imp 4007 12549
imp 12278 12550
imp 12548 12551
all 12552
all 12553
all 12554
all 12555
imp 8546 1616
imp 2802 1704
imp 12558 89
imp 12559 89
imp 8552 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 8551 12574
imp 12575 89
imp 12557 12576
imp 12577 89
= 1549 1388
imp 1659 1918
imp 12579 12580
imp 12578 12581
all 12582
all 12583
all 12584
all 12585
all 12586
spec 1927 142 5258
spec 12587 542 12588
spec 12556 127 12589
spec 12514 394 12590
spec 12465 17 12591
spec 12423 5 12592
spec 12370 1 12593
mp 12271 12594 5258
mp 12231 12595 5258
mp 1765 12596 5258
mp 2276 12597 5258
mp 11919 12598 5258
subst 12229 12182 17 12599 12225
imp 11919 6511
= 5512 394
imp 12602 89
all 12603
imp 12604 89
= 246 968
imp 12606 89
all 12607
imp 12608 89
= 8027 5
imp 12610 89
all 12611
imp 12612 89
imp 1511 12014
all 12614
imp 12613 12615
imp 12609 12616
spec 4753 549 5258
spec 12617 142 12618
spec 6076 549 6081
mp 6074 12620 6083
mp 5491 5258 5258
intro 12622
intro 12623
mp 5501 5258 12624
intro 12625
dne 12626
mp 5491 12621 12627
mp 5509 12619 12628
mp 12605 12629 5258
spec 12601 17 12630
mp 1765 12631 5258
subst 6511 17 12182 12600 12632
subst 6511 12182 12183 12228 12633
mp 12068 12181 12634
mp 11930 12063 12635
mp 11926 5258 12636
intro 12637
gen 12638
mp 11921 11922 12639
intro 12640
dne 12641
mp 5715 5258 12642
intro 12643
gen 12644
mp 11921 11922 12645
intro 12646
dne 12647
mp 11304 5258 12648
intro 12649
gen 12650
mp 11907 11908 12651
intro 12652
dne 12653
intro 12654
intro 12655
intro 12656
intro 12657
intro 12658
intro 12659
gen 12660
gen 12661
gen 12662
gen 12663
gen 12664
mp 4815 11905 12665
intro 12666
imp 1243 89
all 12668
spec 1547 17 5258
= 3772 17
imp 12671 89
all 12672
imp 12673 89
imp 4213 4804
imp 11295 12675
imp 4213 5272
imp 11304 12677
all 12678
spec 4531 127 5258
spec 12679 1 12680
spec 12676 5 12681
imp 1426 1313
imp 12683 89
imp 12684 89
imp 763 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 4804
imp 5212 12694
spec 4685 127 5258
spec 12695 1 12696
mp 389 12697 5258
mp 1243 12698 5258
mp 4859 12682 12699
imp 1243 4213
imp 1450 12701
imp 12693 4213
imp 1608 12703
all 12704
imp 2276 4742
all 12706
all 12707
imp 6358 12708
spec 4747 127 5258
spec 12709 17 12710
mp 147 12711 5258
spec 12705 1 12712
spec 12702 5 12713
mp 1243 12714 5258
mp 1911 12715 5258
mp 298 12700 12716
mp 12674 5258 12717
intro 12718
gen 12719
mp 12669 12670 12720
intro 12721
dne 12722
intro 12723
gen 12724
intro 12725
intro 12726
gen 12727
gen 12728
mp 4754 12667 12729
intro 12730
+ 968 394
= 184 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 1139
all 12737
all 12738
s 1940
* 12740 5
s 12741
= 592 12742
imp 12743 89
all 12744
imp 12745 89
* 1 12742
+ 12747 142
= 17 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12746 12753
imp 12754 89
imp 12755 89
imp 12739 12756
imp 12757 89
imp 12758 89
imp 763 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
+ 1388 542
= 184 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 1139
all 12773
all 12774
+ 720 142
s 12776
* 12777 5
s 12778
= 695 12779
imp 12780 89
all 12781
imp 12782 89
* 1 12779
+ 12784 127
= 17 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12783 12790
imp 12791 89
imp 12792 89
imp 12775 12793
imp 12794 89
imp 12795 89
imp 763 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 4859
+ 1181 542
= 184 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 1139
all 12811
all 12812
+ 968 142
s 12814
* 12815 5
s 12816
= 695 12817
imp 12818 89
all 12819
imp 12820 89
* 1 12817
+ 12822 127
= 17 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12821 12828
imp 12829 89
imp 12830 89
imp 12813 12831
imp 12832 89
imp 12833 89
imp 763 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 4804
all 12843
+ 1117 542
= 184 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 1139
all 12850
all 12851
+ 1388 142
s 12853
* 12854 5
s 12855
= 695 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 127
= 17 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
imp 12869 89
imp 12852 12870
imp 12871 89
imp 12872 89
imp 763 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 4331
all 12882
all 12883
imp 11919 12884
spec 4728 142 5258
spec 12885 17 12886
mp 1765 12887 5258
spec 12844 1 12888
spec 12805 5 12889
imp 541 1139
all 12891
all 12892
imp 12893 7309
imp 12894 89
imp 12895 89
imp 763 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
= 1 505
refl 143
law 12906
subst 12905 143 127 5258 12907
subst 12904 127 143 12908 5258
mp 12767 12890 12909
mp 272 5258 12910
intro 12911
gen 12912
mp 146 5258 12913
intro 12914
dne 12915
intro 12916
intro 12917
gen 12918
gen 12919
intro 12920
gen 12921
gen 12922
mp 4748 12731 12923
intro 12924
+ 720 764
= 184 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 1139
all 12931
all 12932
+ 542 591
s 12934
* 12935 5
s 12936
= 695 12937
imp 12938 89
all 12939
imp 12940 89
* 1 12937
+ 12942 127
= 17 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12941 12948
imp 12949 89
imp 12950 89
imp 12933 12951
imp 12952 89
imp 12953 89
imp 763 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 4331
all 12963
imp 4725 12964
all 12965
+ 549 0
= 184 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 1139
all 12972
all 12973
+ 394 0
s 12975
* 12976 5
s 12977
= 695 12978
imp 12979 89
all 12980
imp 12981 89
* 1 12978
+ 12983 127
= 17 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12982 12989
imp 12990 89
imp 12991 89
imp 12974 12992
imp 12993 89
imp 12994 89
imp 763 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 4213
all 13004
ind 4725
imp 4449 4331
spec 4593 5 5258
spec 13007 1 13008
= 1143 1218
imp 13010 89
all 13011
imp 13012 89
+ 1223 394
= 17 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13013 13019
imp 13020 89
imp 13021 89
imp 1216 13022
imp 13023 89
imp 13024 89
imp 763 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 1243 4449
imp 13033 13034
imp 12693 119
imp 1450 13036
all 13037
spec 1915 17 5258
spec 13038 5 13039
spec 13035 1 13040
mp 1911 13041 5258
= 592 6038
imp 13043 89
all 13044
imp 13045 89
+ 6043 142
= 17 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13046 13052
imp 13053 89
imp 13054 89
imp 12893 13055
imp 13056 89
imp 13057 89
imp 763 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
subst 13066 6102 17 7643 5258
mp 1876 13042 13067
mp 119 13009 13068
intro 13069
gen 13070
mp 13005 13006 13071
+ 968 549
= 184 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 1139
all 13078
all 13079
+ 549 394
s 13081
* 13082 5
s 13083
= 695 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 127
= 17 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
imp 13097 89
imp 13080 13098
imp 13099 89
imp 13100 89
imp 763 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
s 148
* 13110 1
= 5 13111
imp 13112 89
imp 13109 13113
imp 13114 89
imp 13115 89
all 13116
s 4687
= 184 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 1139
all 13123
all 13124
s 4696
* 13126 5
s 13127
= 695 13128
imp 13129 89
all 13130
imp 13131 89
* 1 13128
+ 13133 127
= 17 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13132 13139
imp 13140 89
imp 13141 89
imp 13125 13142
imp 13143 89
imp 13144 89
imp 763 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
s 13073
= 184 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 1139
all 13159
all 13160
s 13082
* 13162 5
s 13163
= 695 13164
imp 13165 89
all 13166
imp 13167 89
* 1 13164
+ 13169 127
= 17 13170
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13168 13175
imp 13176 89
imp 13177 89
imp 13161 13178
imp 13179 89
imp 13180 89
imp 763 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
+ 1388 720
= 184 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 1139
all 13195
all 13196
* 13118 5
s 13198
= 695 13199
imp 13200 89
all 13201
imp 13202 89
* 1 13199
+ 13204 127
= 17 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13203 13210
imp 13211 89
imp 13212 89
imp 13197 13213
imp 13214 89
imp 13215 89
imp 763 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
s 1549
* 13225 1
= 5 13226
imp 13227 89
imp 13224 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13189 13233
spec 1886 150 5258
spec 13234 1 13235
+ 127 6
s 150
+ 142 183
= 13239 1
+ 5 127
+ 51 13241
= 1 13110
= 13110 1
+ 13241 51
+ 4158 51
= 13246 1
+ 5 5405
+ 17 246
+ 51 25
= 13249 13250
+ 127 8
+ 5 128
= 13252 13253
all 13254
spec 34 5 5258
spec 13255 51 13256
spec 13251 127 13257
+ 5 7624
+ 17 9179
= 13260 25
refl 13259
law 13262
subst 13261 7624 5405 9178 13263
+ 4158 1
+ 17 143
= 13265 13266
= 174 13252
all 13268
spec 23 5 5258
spec 13269 127 13270
spec 13267 51 13271
subst 13247 13259 13248 13264 13272
subst 13247 13248 13242 13258 13273
s 13241
= 1 13246
+ 13241 0
s 13277
+ 4158 0
s 13279
= 13280 208
add0 13241
law 13282
refl 13278
law 13284
subst 13281 13277 13241 13283 13285
addS 13241 0
law 13287
subst 13247 13278 13275 13286 13288
refl 13245
law 13290
subst 13276 13245 13275 13289 13291
= 13110 208
spec 6560 5 6561
refl 13238
law 13295
subst 13293 150 13241 13294 13296
subst 13244 13275 13245 13292 13297
subst 13244 13245 13242 13274 13298
subst 13243 13238 13242 13299 13296
+ 127 5160
+ 142 5213
= 13302 1
+ 51 150
+ 51 148
= 13305 246
refl 13304
law 13307
subst 13306 150 13241 13294 13308
+ 142 246
+ 51 143
= 13310 13311
+ 394 8
+ 5 1111
= 13313 13314
all 13315
spec 34 127 5258
spec 13316 51 13317
spec 13312 5 13318
subst 13303 13304 13242 13309 13319
= 13239 143
refl 13237
law 13322
subst 13321 6 5160 6116 13323
subst 13240 13301 13242 13320 13324
subst 13240 13242 13238 13300 13325
subst 13066 13237 13238 13326 5258
mp 13153 13236 13327
subst 4283 5 13111 5258 5799
* 1 13110
* 5 13225
= 13331 1
+ 5936 12196
+ 1 13333
* 13225 5
= 1 13335
= 13335 1
+ 51 4158
* 13338 1
+ 51 7040
* 13340 5
= 13341 1
* 4158 1
+ 55 13343
* 7040 5
+ 749 13345
= 13346 1
+ 1 13343
+ 5 13345
= 13349 8
= 13345 1
+ 70 3772
+ 163 1054
= 13353 1
+ 5936 3772
+ 3565 1054
+ 3565 1
= 13356 13357
= 1056 7046
spec 66 142 5258
spec 13359 1 13360
refl 13355
law 13362
subst 13358 3772 12196 13361 13363
+ 1 1054
= 13353 13365
refl 13352
law 13367
subst 13366 70 5936 5940 13368
subst 13354 13355 13333 13364 13369
* 7040 1
+ 268 1056
= 13371 13372
* 6527 1
+ 3772 59
= 13374 13375
all 13376
spec 80 17 5258
spec 13377 142 13378
spec 13373 1 13379
subst 13351 13352 13333 13370 13380
refl 13348
law 13382
subst 13350 13343 13333 13381 13383
+ 1 13345
= 13346 13385
spec 56 1 5258
refl 13344
law 13388
subst 13386 55 1 13387 13389
subst 13347 13348 13334 13384 13390
* 13340 1
+ 55 13371
= 13392 13393
* 5160 1
+ 55 59
= 13395 13396
all 13397
spec 80 51 5258
spec 13398 4158 13399
spec 13394 1 13400
subst 13342 13344 13334 13391 13401
= 13335 64
= 13225 1
+ 7040 51
= 13405 1
+ 51 142
+ 17 13407
+ 127 246
+ 51 128
= 13409 13410
spec 7060 51 7061
spec 13411 142 13412
+ 394 51
+ 127 13414
= 13415 128
spec 6765 51 6766
refl 13260
law 13418
subst 13416 9179 13407 13417 13419
spec 7135 51 7136
subst 13406 13260 13408 13420 13421
subst 13406 13408 13338 13413 13422
s 4158
= 1 13405
+ 7040 0
s 13426
= 13427 208
add0 4158
law 13429
refl 13280
law 13431
subst 13428 13279 4158 13430 13432
addS 4158 0
law 13434
subst 13406 13280 13424 13433 13435
refl 13246
law 13437
subst 13425 13246 13424 13436 13438
= 13225 208
spec 6765 17 6766
refl 13110
law 13442
subst 13440 148 4158 13441 13443
subst 13404 13424 13246 13439 13444
subst 13404 13246 13338 13423 13445
refl 13111
law 13447
subst 13403 13110 13338 13446 13448
subst 13337 13339 13334 13402 13449
subst 13336 13111 13334 13450 13448
* 1 13338
* 5 13340
= 13453 1
* 1 4158
+ 52 13455
* 5 51
* 5 7040
+ 13457 13458
= 13459 1
+ 1 13455
+ 5 13458
= 13462 8
* 5 128
+ 3565 59
= 13464 13465
spec 74 1 5258
spec 73 17 13467
spec 13466 142 13468
refl 13461
law 13470
subst 13463 13455 13333 13469 13471
+ 1 13458
= 13459 13473
spec 53 1 5258
refl 13456
law 13476
subst 13474 52 1 13475 13477
subst 13460 13461 13334 13472 13478
* 5 246
+ 13457 59
= 13480 13481
spec 73 51 13467
spec 13482 4158 13483
subst 13454 13456 13334 13479 13484
= 13331 59
refl 13330
law 13487
subst 13486 13110 13338 13446 13488
subst 13332 13452 13334 13485 13489
subst 13332 13334 13111 13451 13490
imp 11295 6200
= 4176 69
imp 13493 89
all 13494
imp 13495 89
imp 11304 13496
all 13497
spec 279 127 5258
spec 13498 1 13499
spec 13492 13110 13500
imp 13224 4804
spec 13502 1 5258
mp 13109 13503 5258
mp 4859 13501 13504
subst 4804 13330 13111 13491 13505
subst 4804 13111 5 13329 13506
intro 13507
mp 13112 5258 5258
intro 13509
intro 13510
mp 13114 5258 13511
intro 13512
dne 13513
mp 13112 13508 13514
intro 13515
mp 13109 5258 5258
intro 13517
intro 13518
mp 13114 5258 13519
intro 13520
dne 13521
mp 13109 13516 13522
intro 13523
mp 13115 13524 5258
mp 12674 5258 13525
intro 13526
gen 13527
mp 13117 13328 13528
intro 13529
dne 13530
intro 13531
gen 13532
intro 13533
gen 13534
mp 12966 13072 13535
intro 13536
gen 13537
gen 13538
mp 4729 12925 13539
intro 13540
mp 255 7246 5258
= 17 58
imp 13543 89
imp 1511 13544
imp 13545 89
imp 13546 89
all 13547
imp 7261 1139
all 13549
all 13550
imp 13551 7280
imp 13552 89
imp 13553 89
imp 763 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
spec 1886 1 5258
spec 1885 5 13563
subst 12904 17 208 5258 5258
mp 13562 13564 13565
spec 4369 1 5258
= 4345 1
subst 4264 17 58 5258 9166
= 4345 64
refl 268
law 13571
subst 13570 127 6 5258 13572
subst 13568 58 17 13569 13573
mp 269 13567 13574
intro 13575
intro 13576
mp 13543 5258 5258
intro 13578
intro 13579
mp 13545 5258 13580
intro 13581
dne 13582
mp 13543 13577 13583
intro 13584
mp 1511 5258 5258
intro 13586
intro 13587
mp 13545 5258 13588
intro 13589
dne 13590
mp 1511 13585 13591
intro 13592
mp 13546 13593 5258
mp 4371 5258 13594
intro 13595
gen 13596
mp 13548 13566 13597
intro 13598
dne 13599
mp 272 5258 13600
intro 13601
gen 13602
mp 7245 13542 13603
intro 13604
dne 13605
intro 13606
intro 13607
gen 13608
gen 13609
mp 4686 13541 13610
intro 13611
= 128 183
imp 13613 89
all 13614
imp 13615 89
imp 4331 13616
imp 1862 13617
all 13618
imp 4679 13619
all 13620
= 25 0
imp 13622 89
all 13623
imp 13624 89
imp 4213 13625
imp 1848 13626
all 13627
ind 4679
= 70 51
imp 13630 89
all 13631
imp 13632 89
spec 4663 5 5258
mp 4878 13634 5258
spec 1850 1 5258
mp 1848 13636 5258
subst 4331 1 51 13637 5258
mp 13633 13635 13638
intro 13639
dne 13640
intro 13641
intro 13642
gen 13643
mp 13628 13629 13644
imp 3537 1139
all 13646
all 13647
imp 13648 3553
imp 13649 89
imp 13650 89
imp 763 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
= 5 318
imp 13660 89
imp 1243 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13659 13666
spec 1886 5 5258
spec 13667 1 13668
mp 1862 13669 5258
= 143 313
imp 13671 89
all 13672
imp 13673 89
= 3772 313
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 665 6358
imp 11691 13680
spec 11873 17 11874
spec 13681 183 13682
imp 4804 11691
imp 1243 13684
spec 13685 1 5258
mp 1876 13686 5258
= 3772 6037
imp 13688 89
all 13689
imp 13690 89
imp 13691 4859
imp 4859 13691
imp 13693 89
imp 13692 13694
= 59 591
imp 13696 89
all 13697
imp 13698 89
imp 13699 1849
imp 398 13700
all 13701
= 59 593
imp 13703 89
all 13704
imp 13705 89
imp 13706 1849
imp 298 13707
all 13708
* 591 17
= 59 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 298
imp 298 13714
imp 13716 89
imp 13715 13717
imp 13718 89
imp 13709 13719
= 59 764
imp 13721 89
all 13722
imp 13723 89
imp 13724 1849
imp 298 13725
all 13726
* 593 17
= 59 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 298
imp 298 13732
imp 13734 89
imp 13733 13735
imp 13736 89
imp 13727 13737
all 13738
spec 4675 183 5258
spec 13739 1 13740
spec 13720 127 13741
= 1056 591
imp 13743 89
all 13744
imp 13745 89
subst 13706 1 142 5918 5258
mp 13746 5258 13747
intro 13748
dne 13749
intro 13750
intro 13751
gen 13752
mp 13702 13742 13753
mp 13692 5258 5258
intro 13755
intro 13756
mp 13695 13754 13757
intro 13758
dne 13759
subst 4804 5 1877 5258 5258
mp 13691 13760 13761
mp 4859 13687 13762
mp 147 13683 13763
spec 117 17 5258
mp 11603 13764 13765
mp 13674 5258 13766
intro 13767
= 183 0
imp 13769 89
imp 207 6358
imp 4804 13771
spec 4636 127 5258
spec 13772 183 13773
mp 13678 13774 5258
nz 17
law 13776
mp 13770 13775 13777
mp 13674 5258 13778
intro 13779
mp 13679 13768 13780
intro 13781
dne 13782
intro 13783
mp 1878 5258 5258
intro 13785
intro 13786
mp 1880 5258 13787
intro 13788
dne 13789
mp 1878 13784 13790
intro 13791
mp 1876 5258 5258
intro 13793
intro 13794
mp 1880 5258 13795
intro 13796
dne 13797
mp 1876 13792 13798
intro 13799
mp 1881 13800 5258
mp 13674 5258 13801
intro 13802
gen 13803
mp 1883 13670 13804
intro 13805
dne 13806
intro 13807
intro 13808
gen 13809
intro 13810
gen 13811
mp 13621 13645 13812
intro 13813
gen 13814
mp 4682 13612 13815
intro 13816
= 59 5111
imp 13818 89
all 13819
imp 13820 89
imp 13821 446
imp 446 13821
imp 13823 89
imp 13822 13824
imp 13825 89
imp 5753 13826
= 59 161
imp 13828 89
all 13829
imp 13830 89
imp 13831 527
imp 527 13831
imp 13833 89
imp 13832 13834
imp 13835 89
imp 4620 13836
all 13837
spec 4632 5 5258
spec 13838 17 13839
spec 13827 1 13840
mp 4667 13841 5258
mp 6294 5258 5258
intro 13843
intro 13844
mp 6297 13842 13845
intro 13846
dne 13847
spec 5938 5 5939
subst 4213 69 6283 13849 5258
mp 4583 13848 13850
intro 13851
mp 4668 5258 13852
= 1 378
refl 69
law 13855
subst 13854 69 6283 13849 13856
= 70 127
imp 13858 89
all 13859
imp 13860 89
= 70 163
imp 13862 89
all 13863
imp 13864 89
imp 13861 13865
spec 279 1 5258
spec 278 5 13867
spec 13866 17 13868
mp 298 13869 5258
subst 4213 6283 69 13857 13870
intro 13871
mp 4669 13853 13872
intro 13873
intro 13874
gen 13875
gen 13876
gen 13877
mp 4676 13817 13878
intro 13879
spec 5788 1 5789
mp 4653 5258 5258
intro 13882
intro 13883
mp 4660 5258 13884
intro 13885
dne 13886
mp 4653 13881 13887
subst 4655 1 51 5258 5577
mp 5786 13888 13889
intro 13890
spec 4648 1 5258
mp 4605 13892 5258
mp 1849 13891 13893
intro 13894
intro 13895
gen 13896
mp 4664 13880 13897
intro 13898
spec 4646 1 5258
spec 4645 51 13900
mp 4605 13901 5258
spec 97 1 5258
mp 97 13902 13903
intro 13904
gen 13905
mp 4649 13899 13906
intro 13907
imp 1109 89
imp 294 4449
imp 136 13910
spec 229 5 5258
spec 13911 1 13912
imp 207 136
imp 4331 13914
spec 4636 5 5258
spec 13915 1 13916
mp 4213 13917 5258
mp 207 13918 5258
mp 123 13913 13919
spec 4636 1 5258
spec 4635 5 13921
mp 298 13922 5258
mp 13909 13923 5258
mp 219 13920 13924
mp 119 5258 13925
intro 13926
subst 4283 5 0 5258 5799
subst 119 0 5 13928 5258
intro 13929
= 48 17
imp 13931 89
all 13932
imp 13933 89
spec 4642 5 5258
subst 446 1 0 5258 5258
mp 13934 13935 13936
mp 1109 13930 13937
subst 4655 1 5 13938 5577
mp 119 5258 13939
intro 13940
mp 207 13927 13941
intro 13942
dne 13943
mp 119 5258 13944
intro 13945
subst 4655 1 0 5258 5577
subst 4449 0 1 13947 5258
intro 13948
spec 4642 1 5258
subst 298 5 0 5258 5258
mp 4641 13950 13951
mp 206 13949 13952
mp 119 5258 13953
intro 13954
mp 13909 13946 13955
intro 13956
dne 13957
intro 13958
intro 13959
gen 13960
gen 13961
mp 4647 13908 13962
intro 13963
spec 49 1 5258
* 0 5
= 1 13966
refl 48
law 13968
subst 13967 48 5 5258 13969
subst 4449 48 0 13965 13970
mp 1109 5258 13971
intro 13972
gen 13973
mp 4640 5258 13974
intro 13975
dne 13976
intro 13977
gen 13978
mp 4643 13964 13979
intro 13980
+ 163 1
= 13982 17
imp 13983 89
all 13984
imp 13985 89
= 128 163
imp 13987 89
all 13988
imp 13989 89
= 143 161
imp 13991 89
all 13992
imp 13993 89
= 162 5
imp 13995 89
all 13996
imp 13997 89
imp 13998 665
imp 13994 13999
imp 123 6358
imp 4769 14001
all 14002
spec 140 17 5258
spec 14003 70 14004
spec 14000 5 14005
= 143 4345
imp 14007 89
all 14008
imp 14009 89
imp 259 14010
spec 289 17 5258
spec 14011 1 14012
spec 11571 1 11572
spec 112 1 5258
mp 112 14014 14015
subst 206 0 1 5258 11577
mp 206 5258 14017
intro 14018
mp 11387 14016 14019
mp 259 14013 14020
mp 13990 14006 14021
= 163 1
imp 14023 13998
spec 125 70 5258
spec 14024 5 14025
mp 4210 14026 5258
mp 13986 14022 14027
intro 14028
* 17 0
mul0 17
law 14031
= 163 268
subst 14033 1 0 5258 5942
subst 14023 14030 0 14032 14034
subst 5937 70 5 5258 5942
subst 4449 70 0 14035 14036
mp 1109 5258 14037
intro 14038
mp 207 14029 14039
mp 132 5258 14040
intro 14041
gen 14042
mp 4212 5258 14043
intro 14044
dne 14045
intro 14046
intro 14047
gen 14048
gen 14049
mp 4637 13981 14050
intro 14051
= 59 163
imp 14053 89
all 14054
imp 14055 89
imp 446 4605
imp 298 14057
all 14058
imp 14059 89
imp 4601 14060
imp 14061 89
imp 14062 89
imp 97 14063
imp 14064 89
= 55 127
imp 14066 89
all 14067
imp 14068 89
imp 527 4605
imp 446 14070
all 14071
imp 14072 89
imp 14069 14073
imp 14074 89
imp 14075 89
imp 4601 14076
imp 14077 89
= 59 4437
imp 14079 89
all 14080
imp 14081 89
= 59 5840
imp 14083 89
all 14084
imp 14085 89
imp 14082 14086
imp 13831 14087
imp 14078 14088
= 55 142
imp 14090 89
all 14091
imp 14092 89
imp 398 4605
imp 527 14094
all 14095
imp 14096 89
imp 14093 14097
imp 14098 89
imp 14099 89
imp 14069 14100
imp 14101 89
= 59 5850
imp 14103 89
all 14104
imp 14105 89
imp 4578 14106
imp 4583 14107
imp 14102 14108
all 14109
imp 4559 527
imp 398 14111
all 14112
imp 14113 89
imp 4551 14114
imp 14115 89
imp 14116 89
imp 4555 14117
imp 14118 89
imp 4573 4583
imp 4578 14120
imp 14119 14121
all 14122
all 14123
spec 4590 1 5258
spec 4589 5 14125
spec 14124 51 14126
spec 14110 17 14127
spec 14089 1 14128
spec 4616 1 5258
spec 4615 5 14130
mp 4620 14131 5258
mp 14065 14129 14132
= 5936 70
spec 14054 17 5258
mp 14134 14135 5943
intro 14136
mp 14056 14133 14137
mp 4624 14138 5258
subst 4213 5850 17 5953 14139
intro 14140
mp 4625 5258 14141
= 70 142
imp 14143 89
all 14144
imp 14145 89
= 70 4345
imp 14147 89
all 14148
imp 14149 89
imp 14146 14150
spec 278 17 13867
spec 14151 5 14152
mp 446 14153 5258
intro 14154
mp 4626 14142 14155
intro 14156
intro 14157
gen 14158
gen 14159
gen 14160
mp 4633 14052 14161
intro 14162
spec 97 5 5258
mp 4601 5258 14164
mp 97 5258 13903
spec 4593 1 5258
spec 4592 51 14167
mp 1849 14168 5775
intro 14169
intro 14170
gen 14171
mp 4608 14166 14172
intro 14173
mp 4611 14165 14174
intro 14175
intro 14176
gen 14177
gen 14178
mp 4617 14163 14179
intro 14180
subst 4331 5 1 5258 5808
intro 14182
gen 14183
gen 14184
mp 4594 14181 14185
intro 14186
= 59 6118
imp 14188 89
all 14189
imp 14190 89
= 59 1018
imp 14192 89
all 14193
imp 14194 89
* 142 549
= 59 14196
imp 14197 89
all 14198
imp 14199 89
= 59 6034
imp 14201 89
all 14202
imp 14203 89
imp 14204 298
imp 14200 14205
all 14206
imp 14207 89
imp 14195 14208
imp 14209 89
imp 14210 89
imp 14191 14211
imp 14212 89
imp 14213 89
all 14214
* 394 720
= 59 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 4302
all 14221
imp 14222 89
imp 298 14223
imp 14224 89
imp 14225 89
imp 14200 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
spec 4526 12190 5258
spec 14231 3565 14232
= 70 5111
imp 14234 89
all 14235
imp 14236 89
= 268 1018
imp 14238 89
all 14239
imp 14240 89
= 268 6118
imp 14242 89
all 14243
imp 14244 89
mp 14210 5258 5258
intro 14246
intro 14247
mp 14212 5258 14248
intro 14249
dne 14250
mp 14207 5258 5258
intro 14252
intro 14253
mp 14209 14251 14254
intro 14255
dne 14256
spec 14206 17 14257
= 4569 4569
spec 14243 394 5258
refl 4569
law 14261
mp 14259 14260 14262
intro 14263
mp 14245 14258 14264
= 4574 4574
spec 14239 142 5258
refl 4574
law 14268
mp 14266 14267 14269
intro 14270
mp 14241 14265 14271
= 268 6443
imp 14273 89
all 14274
imp 14275 89
= 70 6443
imp 14277 89
all 14278
imp 14279 89
imp 4331 4859
imp 4371 14281
all 12676
spec 4531 17 5258
spec 14283 5 14284
spec 14282 5111 14285
= 268 6034
imp 14287 89
all 14288
imp 14289 89
= 268 14196
imp 14291 89
all 14292
imp 14293 89
= 59 6463
imp 14295 89
all 14296
imp 14297 89
imp 14298 446
imp 14220 14299
= 70 6034
imp 14301 89
all 14302
imp 14303 89
all 14300
imp 14305 89
imp 14304 14306
= 70 14196
imp 14308 89
all 14309
imp 14310 89
imp 14307 89
imp 14312 89
imp 14311 14313
mp 14312 5258 5258
intro 14315
intro 14316
mp 14314 5258 14317
intro 14318
dne 14319
mp 14305 5258 5258
intro 14321
intro 14322
mp 14307 14320 14323
intro 14324
dne 14325
spec 14300 17 14326
mp 14294 14327 5258
mp 14290 14328 5258
mp 272 14286 14329
= 59 6461
imp 14331 89
all 14332
imp 14333 89
* 11937 1
= 14335 1054
imp 14336 89
all 14337
imp 14338 89
imp 4213 14339
* 7012 1
= 14341 4174
imp 14342 89
all 14343
imp 14344 89
imp 4213 14345
all 14346
spec 4540 127 5258
spec 14347 1 14348
spec 14340 142 14349
imp 5390 4559
imp 5435 14351
= 1056 542
imp 14353 89
all 14354
imp 14355 89
all 14352
imp 14357 89
imp 14356 14358
= 1056 549
imp 14360 89
all 14361
imp 14362 89
imp 14359 89
imp 14364 89
imp 14363 14365
mp 14364 5258 5258
intro 14367
intro 14368
mp 14366 5258 14369
intro 14370
dne 14371
mp 14357 5258 5258
intro 14373
intro 14374
mp 14359 14372 14375
intro 14376
dne 14377
spec 14352 1 14378
* 4345 1
= 14380 14196
imp 14381 89
all 14382
imp 14383 89
imp 1616 89
imp 14339 4213
imp 14385 14386
imp 12371 89
imp 14345 4213
imp 14388 14389
all 14390
spec 4546 127 5258
spec 14391 1 14392
spec 14387 542 14393
mp 11345 14394 5258
= 1 4345
subst 14396 268 5 5258 13572
mp 14311 5258 5258
intro 14398
intro 14399
mp 14314 5258 14400
intro 14401
dne 14402
subst 14220 5 268 14397 14403
mp 14384 14395 14404
mp 5390 14379 14405
= 14380 6034
imp 14407 89
all 14408
imp 14409 89
spec 14387 394 14393
mp 11345 14411 5258
mp 14304 5258 5258
intro 14413
intro 14414
mp 14307 14320 14415
intro 14416
dne 14417
subst 14298 5 268 14397 14418
mp 14410 14412 14419
mp 4559 14406 14420
mp 398 14350 14421
subst 14334 268 5 5258 14422
mp 14280 14330 14423
mp 14276 5258 14424
intro 14425
gen 14426
mp 4330 14272 14427
intro 14428
dne 14429
mp 14237 5258 14430
intro 14431
gen 14432
mp 14215 14233 14433
intro 14434
dne 14435
mp 4583 5258 14436
intro 14437
= 1 4579
= 870 0
spec 49 17 5258
subst 14440 0 5 13928 14441
refl 6283
law 14443
subst 14439 6283 0 14442 14444
spec 102 1 5258
subst 4213 0 6283 14445 14446
mp 4583 5258 14447
intro 14448
mp 13909 14438 14449
intro 14450
dne 14451
intro 14452
intro 14453
intro 14454
gen 14455
gen 14456
gen 14457
gen 14458
gen 14459
mp 4591 14187 14460
intro 14461
spec 270 1 5258
= 142 208
imp 14464 89
all 14465
spec 213 127 5258
mp 11345 14467 5258
= 163 17
* 163 208
= 14470 235
* 161 208
* 127 208
= 14472 14473
= 161 127
imp 14474 14475
* 394 127
* 14477 208
= 14478 236
= 14477 5
imp 14479 14480
all 14481
spec 244 163 5258
spec 14482 17 14483
spec 14476 1 14484
* 161 1
= 14486 268
* 161 394
= 14488 1
* 4437 5
* 394 142
* 14491 17
= 14492 1
spec 13359 17 13360
subst 14493 161 4574 14494 5258
* 5 5111
= 1 14492
* 5111 5
* 6443 17
= 14499 1
* 127 12190
* 142 4569
= 14502 1
* 3565 142
* 4574 1
* 17 3772
= 14505 14506
* 163 1
* 127 59
= 14508 14509
all 14510
spec 86 5 5258
spec 14511 127 14512
spec 14507 142 14513
* 163 142
= 14488 7046
refl 14515
law 14517
subst 14516 163 3565 12199 14518
= 1 14488
* 142 70
= 14486 14521
* 1054 1
* 394 59
= 14523 14524
all 14525
spec 86 127 5258
spec 14526 5 14527
spec 14522 142 14528
subst 14520 14515 14501 14529 14518
subst 14503 14515 14504 14519 14530
subst 14503 14504 14496 14514 14531
* 127 4345
* 142 11937
= 14534 3772
spec 13359 5 13360
refl 14533
law 14537
subst 14535 4345 12190 14536 14538
* 6443 1
* 142 1056
= 14540 14541
spec 14526 142 14527
spec 14542 5 14543
subst 14500 14533 14501 14539 14544
subst 14500 14501 14496 14532 14545
= 14492 5936
spec 13359 127 13360
refl 14490
law 14549
subst 14547 4437 5111 14548 14550
subst 14493 14498 14496 14546 14551
subst 14497 14490 14496 14552 14550
subst 14489 14504 14496 14514 14519
subst 14489 14496 14490 14553 14554
subst 14489 14490 4574 14495 14555
subst 14487 142 208 5258 14556
mp 14471 14485 14557
mp 14469 5258 14558
intro 14559
gen 14560
mp 14466 14468 14561
intro 14562
dne 14563
mp 4210 14463 14564
intro 14565
mp 272 5258 14566
intro 14567
gen 14568
mp 4536 5258 14569
intro 14570
dne 14571
intro 14572
intro 14573
gen 14574
gen 14575
gen 14576
mp 4547 14462 14577
intro 14578
* 4437 1
= 14580 161
imp 14581 89
all 14582
imp 14583 89
spec 14582 1 5258
= 14490 1
* 127 70
* 142 163
= 14588 3772
refl 14587
law 14590
subst 14589 70 5 5258 14591
* 1 4579
= 1 14588
= 14588 1
* 127 5936
* 142 3565
= 14597 1
* 1 378
* 5 4437
= 14600 59
spec 12197 17 12198
refl 14599
law 14603
subst 14601 378 4579 14602 14604
* 870 17
spec 12205 17 12207
* 268 17
* 4345 127
= 14609 870
refl 14608
law 14611
subst 14610 268 870 12211 14612
= 1 14609
* 142 59
= 14380 14615
spec 14526 1 14527
spec 14616 17 14617
subst 14614 14608 14596 14618 14612
subst 14598 14608 14606 14613 14619
subst 14598 14606 14599 14607 14620
subst 14598 14599 14593 14605 14621
subst 14589 70 5936 5940 14591
subst 14595 14596 14593 14622 14623
subst 14594 14587 14593 14624 14591
* 4579 1
= 14498 1
* 17 870
= 14501 1
* 5936 127
* 3565 1
* 5 268
= 14631 14632
spec 85 17 12206
spec 14633 127 14634
* 70 127
= 14515 12196
refl 14636
law 14638
subst 14637 70 5936 5940 14639
= 1 14515
all 14616
spec 86 17 5258
spec 14642 1 14643
spec 14510 127 14644
subst 14641 14636 14628 14645 14639
subst 14629 14636 14630 14640 14646
subst 14629 14630 14593 14635 14647
* 17 268
= 14533 268
refl 14649
law 14651
subst 14650 268 870 12211 14652
* 5111 1
* 127 3772
= 14654 14655
spec 14642 127 14643
spec 14656 1 14657
subst 14627 14649 14628 14653 14658
subst 14627 14628 14593 14648 14659
= 14490 64
refl 4533
law 14662
subst 14661 378 4579 14602 14663
subst 14586 14626 14593 14660 14664
subst 14586 14593 14587 14625 14665
subst 14586 14587 163 14592 14666
mp 4534 14585 14667
intro 14668
mp 14584 5258 14669
intro 14670
gen 14671
mp 4212 5258 14672
intro 14673
dne 14674
intro 14675
gen 14676
gen 14677
gen 14678
mp 4541 14579 14679
intro 14680
= 1056 127
imp 14682 89
all 14683
imp 14684 89
= 14615 17
spec 14683 59 5258
* 394 69
= 14688 1
* 11937 5
= 14690 1
= 14690 64
refl 14380
law 14693
subst 14692 4345 127 5258 14694
subst 14691 268 17 5258 14695
= 1 14690
* 394 70
= 14335 14698
* 4174 1
* 542 59
= 14700 14701
all 14702
spec 86 142 5258
spec 14703 5 14704
spec 14699 1 14705
subst 14697 14380 14615 14706 14694
subst 14689 14380 17 14696 14707
mp 14686 14687 14708
intro 14709
mp 14685 5258 14710
intro 14711
gen 14712
mp 271 5258 14713
intro 14714
dne 14715
mp 12674 5258 14716
intro 14717
gen 14718
mp 271 5258 14719
intro 14720
dne 14721
intro 14722
intro 14723
gen 14724
gen 14725
gen 14726
mp 4532 14681 14727
intro 14728
imp 398 4302
all 14730
imp 14731 89
imp 298 14732
imp 14733 89
imp 14734 89
imp 527 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 10265 14740
imp 11641 4521
all 14742
spec 4524 5 5258
spec 14743 5 14744
spec 14741 1 14745
mp 4929 14746 11622
gen 14747
gen 14748
mp 4527 14729 14749
intro 14750
= 25 313
imp 14752 89
all 14753
imp 14754 89
imp 14755 4521
all 14756
all 14757
imp 4524 14758
all 14759
imp 13625 4521
all 14761
all 14762
ind 4524
imp 446 4240
all 14765
imp 14766 89
imp 92 14767
imp 14768 89
imp 14769 89
imp 298 14770
imp 14771 89
spec 4519 1 5258
imp 446 446
imp 298 14774
all 14775
imp 14776 89
imp 5806 14777
imp 14778 89
imp 14779 89
imp 4213 14780
imp 14781 89
spec 4238 5 5258
mp 13625 14783 5258
subst 4283 5 0 14784 5799
spec 4248 1 5258
subst 14782 0 5 14785 14786
mp 14772 14773 14787
intro 14788
intro 14789
gen 14790
gen 14791
mp 14763 14764 14792
imp 3494 4655
= 4266 17
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 453 14799
imp 14800 89
imp 523 14801
imp 14802 89
imp 14794 14803
imp 14804 89
imp 14805 89
all 14806
spec 4300 1 5258
spec 4299 5 14808
imp 4512 89
all 14810
imp 14811 89
imp 4394 89
all 14813
= 25 394
imp 14815 89
all 14816
imp 14817 89
imp 14818 4521
= 25 542
imp 14820 89
all 14821
imp 14822 89
imp 14823 4521
all 14824
spec 14825 1 5258
spec 14819 17 14826
spec 282 1 5258
spec 281 127 14828
= 128 591
imp 14830 89
all 14831
imp 14832 89
imp 665 201
imp 4492 14834
spec 11501 17 11502
spec 14835 313 14836
mp 14802 5258 5258
intro 14838
intro 14839
mp 14804 5258 14840
intro 14841
dne 14842
= 0 17
imp 14844 89
= 2 127
imp 14846 89
all 14847
imp 14848 89
spec 11571 17 11572
spec 112 17 5258
mp 14849 14850 14851
subst 206 0 17 5258 11577
mp 3494 5258 14853
intro 14854
mp 14845 14852 14855
mp 523 14843 14856
mp 453 5258 5258
intro 14858
intro 14859
mp 14800 14857 14860
intro 14861
dne 14862
mp 453 14837 14863
mp 14833 14864 5258
mp 9363 14829 14865
mp 393 14827 14866
imp 4559 4378
all 14868
imp 14869 89
imp 527 14870
imp 14871 89
imp 14872 89
imp 398 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
spec 14876 1 5258
= 17 127
imp 1616 14880
+ 1056 127
= 14882 142
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 4436 14887
imp 14888 89
imp 5212 14889
imp 14890 89
imp 14881 14891
imp 14892 89
imp 4559 298
imp 527 14894
all 14895
imp 14896 89
imp 398 14897
imp 14898 89
imp 14899 89
imp 446 14900
imp 14901 89
imp 14902 14875
imp 14893 14903
= 5 142
imp 12371 14905
+ 4176 17
= 14907 394
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 713 14912
imp 14913 89
imp 5404 14914
imp 14915 89
imp 14906 14916
imp 14917 89
imp 5390 298
imp 446 14919
all 14920
imp 14921 89
imp 4559 14922
imp 14923 89
imp 14924 89
imp 298 14925
imp 14926 89
imp 5390 14894
all 14928
imp 14929 89
imp 398 14930
imp 14931 89
imp 14932 89
imp 4559 14933
imp 14934 89
imp 14927 14935
imp 14918 14936
all 14937
imp 12424 4487
+ 5275 17
= 14940 127
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 823 14945
imp 14946 89
imp 5449 14947
imp 14948 89
imp 14939 14949
imp 14950 89
imp 5435 298
imp 446 14952
all 14953
imp 14954 89
imp 5390 14955
imp 14956 89
imp 14957 89
imp 298 14958
imp 14959 89
imp 5435 4311
all 14961
imp 14962 89
imp 446 14963
imp 14964 89
imp 14965 89
imp 5390 14966
imp 14967 89
imp 14960 14968
imp 14951 14969
all 14970
all 14971
spec 4517 127 5258
spec 14972 17 14973
spec 14938 5 14974
spec 14904 1 14975
mp 4504 14976 5258
mp 4394 14977 5258
mp 4512 14879 14978
intro 14979
mp 14878 5258 14980
intro 14981
gen 14982
mp 14814 14867 14983
intro 14984
dne 14985
mp 14812 5258 14986
intro 14987
gen 14988
mp 14807 14809 14989
intro 14990
dne 14991
mp 4521 5258 14992
intro 14993
subst 14782 0 5 13928 14786
mp 14772 14773 14995
intro 14996
mp 4521 5258 14997
intro 14998
mp 13909 14994 14999
intro 15000
dne 15001
intro 15002
gen 15003
gen 15004
intro 15005
gen 15006
mp 14760 14793 15007
mp 4525 14751 15008
intro 15009
imp 398 14894
all 15011
imp 15012 89
imp 398 15013
imp 15014 89
imp 15015 89
imp 527 15016
imp 15017 89
imp 15018 14875
imp 4559 4302
all 15020
imp 15021 89
imp 298 15022
imp 15023 89
imp 15024 89
imp 398 15025
imp 15026 89
imp 446 14894
all 15028
imp 15029 89
imp 398 15030
imp 15031 89
imp 15032 89
imp 298 15033
imp 15034 89
imp 15027 15035
all 15036
spec 4322 17 5258
spec 15037 127 15038
spec 15019 1 15039
= 1065 6920
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
= 6410 5995
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 14902 15018
imp 15054 15055
imp 398 14919
all 15057
imp 15058 89
imp 4559 15059
imp 15060 89
imp 15061 89
imp 527 15062
imp 15063 89
imp 15064 14927
imp 7412 15065
all 15066
imp 527 14952
all 15068
imp 15069 89
imp 5390 15070
imp 15071 89
imp 15072 89
imp 446 15073
imp 15074 89
imp 15075 14960
imp 5901 15076
all 15077
all 15078
spec 4399 127 5258
spec 15079 5 15080
spec 15067 17 15081
spec 15056 1 15082
imp 1616 4264
+ 1056 5
= 15085 142
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 2755 15090
imp 15091 89
imp 5212 15092
imp 15093 89
imp 15084 15094
imp 15095 89
imp 15096 6002
imp 1109 4890
= 4285 394
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 409 15103
imp 15104 89
imp 255 15105
imp 15106 89
imp 15098 15107
imp 15108 89
= 915 6368
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15109 15116
all 15117
spec 4484 17 5258
spec 15118 127 15119
spec 15097 5 15120
mp 4504 15121 5258
mp 15047 15083 15122
mp 4394 15123 5258
mp 4386 15040 15124
intro 15125
intro 15126
gen 15127
gen 15128
gen 15129
gen 15130
mp 4518 15010 15131
intro 15132
imp 3494 206
= 13982 142
imp 15135 89
imp 4405 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 523 15141
imp 15142 89
imp 15134 15143
imp 15144 89
imp 15145 89
all 15146
= 4250 394
imp 15148 89
imp 453 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 255 15154
imp 15155 89
imp 4423 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
spec 4431 17 5258
spec 15161 5 15162
+ 394 3772
= 4346 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
spec 15169 1 5258
+ 5 70
+ 127 14030
= 15173 15174
spec 4476 0 5258
= 915 1
+ 163 17
= 15178 1
* 127 0
+ 142 15180
= 1 15181
= 15181 1
= 15181 143
refl 15174
law 15185
subst 15184 14030 0 14032 15186
subst 15183 6855 127 9185 15187
subst 15182 15174 127 15188 15186
= 5 127
imp 3494 15190
+ 268 17
= 15192 142
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 985 15197
imp 15198 89
imp 523 15199
imp 15200 89
imp 15191 15201
imp 15202 89
imp 4486 1109
= 162 394
imp 15205 89
imp 2755 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 389 15211
imp 15212 89
imp 15204 15213
imp 15214 89
imp 4486 4890
+ 3772 5
= 15217 394
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 4405 15222
imp 15223 89
imp 389 15224
imp 15225 89
imp 15216 15226
imp 15227 89
imp 15228 15135
imp 15215 15229
imp 1616 1109
+ 11937 1
= 15232 542
imp 15233 89
imp 2502 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 5212 15239
imp 15240 89
imp 15231 15241
imp 15242 89
imp 1616 4759
= 15085 542
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 2755 15249
imp 15250 89
imp 5212 15251
imp 15252 89
imp 15244 15253
imp 15254 89
imp 15255 4444
imp 15243 15256
all 15257
= 4406 549
imp 15259 89
imp 4405 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 523 15265
imp 15266 89
imp 4401 15267
imp 15268 89
imp 3494 5391
= 4266 549
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 453 15275
imp 15276 89
imp 523 15277
imp 15278 89
imp 15270 15279
imp 15280 89
= 4250 542
imp 15281 15282
imp 15269 15283
all 15284
all 15285
spec 4472 127 5258
spec 15286 17 15287
spec 15258 1 15288
spec 15230 5 15289
mp 15145 15290 5258
mp 15203 15291 5258
subst 15179 127 15174 15189 15292
+ 5936 5
= 1 15178
= 15178 42
refl 4285
law 15297
subst 15296 70 5936 5940 15298
subst 15295 4285 15294 15299 15298
+ 5 5936
spec 6094 5936 6095
= 915 25
refl 15173
law 15304
subst 15303 70 5936 5940 15305
subst 15177 15301 15294 15302 15306
subst 15177 15294 4285 15300 15307
subst 15177 4285 15174 15293 15308
mp 15175 15176 15309
intro 15310
mp 4478 15172 15311
intro 15312
mp 15171 5258 15313
intro 15314
gen 15315
mp 15147 15163 15316
intro 15317
dne 15318
intro 15319
gen 15320
gen 15321
gen 15322
mp 4485 15133 15323
intro 15324
imp 4486 3494
+ 4437 1
= 15327 394
imp 15328 89
imp 2755 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 389 15334
imp 15335 89
imp 15326 15336
imp 15337 89
imp 15228 4410
imp 15338 15339
imp 389 15340
imp 15255 4447
imp 15243 15342
imp 5212 15343
all 15344
imp 15282 89
imp 453 15346
imp 15347 89
imp 15281 15348
imp 15269 15349
imp 523 15350
all 15351
all 15352
spec 4466 127 5258
spec 15353 17 15354
spec 15345 5 15355
spec 15341 1 15356
mp 523 15357 14856
mp 4417 15358 5258
mp 4277 15359 5258
mp 4251 5258 5258
intro 15361
intro 15362
mp 4253 15360 15363
intro 15364
dne 15365
mp 4251 5258 15366
intro 15367
= 475 1
mp 4265 5258 5258
intro 15370
intro 15371
mp 4276 5258 15372
intro 15373
dne 15374
mp 3494 15375 5258
spec 3 1 5258
= 475 13
= 378 1
spec 49 5 5258
= 378 5936
subst 15381 17 0 5258 13856
subst 15379 13966 0 15380 15382
refl 4250
law 15384
subst 15378 69 0 15383 15385
subst 15369 2 1 15377 15386
subst 15369 1 127 15376 15387
mp 4251 5258 15388
intro 15389
mp 4542 15368 15390
intro 15391
dne 15392
intro 15393
intro 15394
gen 15395
gen 15396
gen 15397
gen 15398
mp 4473 15325 15399
intro 15400
mp 4414 5258 5258
intro 15402
intro 15403
mp 4416 5258 15404
intro 15405
dne 15406
mp 523 15407 5258
= 475 142
imp 15409 89
imp 4492 15410
imp 15411 89
= 4493 394
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 4492 15417
imp 15418 89
imp 4436 15414
imp 15420 89
+ 14491 1
= 15422 542
imp 15423 89
imp 2502 15424
imp 15425 89
= 127 1
imp 4487 89
imp 15427 15428
+ 4437 5
= 15430 394
imp 15431 89
imp 541 15432
imp 15433 89
= 695 542
imp 15435 89
all 15436
imp 15437 89
+ 14491 17
= 15439 542
imp 15440 89
imp 15438 15441
imp 15442 89
+ 1054 1
= 15444 542
imp 15445 89
imp 2502 15446
imp 15447 89
= 142 5
imp 15449 4450
imp 15450 89
imp 15448 15451
imp 15443 15452
= 592 549
imp 15454 89
all 15455
imp 15456 89
* 542 394
+ 15458 127
= 15459 549
imp 15460 89
imp 15457 15461
imp 15462 89
+ 4174 1
= 15464 549
imp 15465 89
imp 2929 15466
imp 15467 89
= 394 5
imp 15427 89
imp 15469 15470
imp 15471 89
imp 15468 15472
imp 15463 15473
all 15474
* 549 542
+ 15476 17
= 15477 720
imp 15478 89
imp 11777 15479
imp 15480 89
+ 5273 1
= 15482 720
imp 15483 89
imp 9404 15484
imp 15485 89
= 542 5
imp 15487 4450
imp 15488 89
imp 15486 15489
imp 15481 15490
all 15491
all 15492
* 720 127
+ 15494 17
= 15495 968
imp 15496 89
imp 11821 15497
imp 15498 89
+ 5322 1
= 15500 968
imp 15501 89
imp 9408 15502
imp 15503 89
imp 15504 4452
imp 15499 15505
all 15506
all 15507
all 15508
= 4438 1388
imp 15510 89
imp 4436 15511
imp 15512 89
= 4443 1388
imp 15514 89
imp 2755 15515
imp 15516 89
imp 15517 4452
imp 15513 15518
all 15519
all 15520
all 15521
all 15522
spec 4459 394 5258
spec 15523 142 15524
spec 15509 127 15525
spec 15493 5 15526
spec 15475 1 15527
spec 15453 17 15528
mp 15434 15529 5258
mp 15421 15530 5258
mp 4487 5258 5258
intro 15532
intro 15533
mp 15429 15531 15534
intro 15535
dne 15536
subst 15426 5 17 15537 5258
intro 15538
mp 4436 5258 5258
mp 15413 15540 5258
intro 15541
mp 15421 15539 15542
mp 4442 5258 15543
intro 15544
gen 15545
mp 15415 5258 15546
intro 15547
dne 15548
intro 15549
mp 15416 5258 5258
intro 15551
intro 15552
mp 15418 5258 15553
intro 15554
dne 15555
mp 15416 15550 15556
intro 15557
mp 4492 5258 5258
intro 15559
intro 15560
mp 15418 5258 15561
intro 15562
dne 15563
mp 4492 15558 15564
intro 15565
imp 4486 14905
imp 389 15419
imp 15568 89
imp 15567 15569
mp 15568 5258 5258
intro 15571
intro 15572
mp 15570 5258 15573
intro 15574
dne 15575
mp 389 15576 5258
mp 15419 15566 15577
intro 15578
mp 4407 5258 5258
intro 15580
intro 15581
mp 4409 5258 15582
intro 15583
dne 15584
mp 4407 15579 15585
intro 15586
mp 4405 5258 5258
intro 15588
intro 15589
mp 4409 5258 15590
intro 15591
dne 15592
mp 4405 15587 15593
intro 15594
mp 4410 15595 5258
mp 15412 5258 15596
intro 15597
gen 15598
mp 4412 15408 15599
intro 15600
dne 15601
intro 15602
intro 15603
intro 15604
gen 15605
gen 15606
gen 15607
gen 15608
mp 4467 15401 15609
intro 15610
= 394 208
imp 15612 89
all 15613
spec 367 142 5258
= 246 313
imp 15616 89
all 15617
imp 15618 89
= 592 5
imp 15620 89
all 15621
imp 15622 89
imp 15623 259
imp 11106 15624
spec 6079 183 6080
spec 15625 142 15626
imp 112 250
spec 190 0 5258
spec 15628 17 15629
mp 14849 15630 14851
mp 15619 15627 15631
intro 15540
intro 15633
mp 4441 5258 15634
intro 15635
dne 15636
mp 4436 15632 15637
mp 5212 15615 15638
= 142 17
imp 4448 89
imp 15640 15641
imp 15642 89
= 592 6
imp 15644 89
all 15645
imp 15646 89
* 208 142
+ 15648 127
= 15649 542
imp 15650 89
imp 15647 15651
imp 15652 89
* 208 17
+ 15654 5
= 15655 542
imp 15656 89
imp 188 15657
imp 15658 89
= 8 542
imp 15660 89
all 15661
imp 15662 89
imp 15663 8950
imp 11870 15664
spec 229 142 5258
spec 15665 17 15666
= 695 183
imp 15668 89
all 15669
imp 15670 89
* 6 127
+ 15672 17
= 15673 549
+ 58 142
= 15675 549
imp 15676 393
imp 15674 15677
imp 15671 15678
+ 1124 127
= 15680 720
+ 1877 394
= 15682 720
imp 15683 219
imp 15681 15684
imp 2362 15685
all 15686
+ 6037 142
= 15688 968
= 617 968
imp 15690 219
imp 15689 15691
imp 2028 15692
all 15693
all 15694
= 599 1388
= 602 1388
imp 15697 219
imp 15696 15698
imp 597 15699
all 15700
all 15701
all 15702
= 599 1181
= 602 1181
imp 15705 219
imp 15704 15706
imp 597 15707
all 15708
all 15709
all 15710
all 15711
spec 611 542 5258
spec 15712 1 15713
spec 15703 5 15714
spec 15695 127 15715
spec 15687 17 15716
spec 15679 142 15717
mp 188 15718 5258
mp 15656 15719 5258
mp 15650 15720 5258
mp 11678 15667 15721
= 1143 183
imp 15723 89
all 15724
imp 15725 89
* 6 394
+ 15727 142
= 15728 549
+ 58 17
= 15730 549
imp 15731 15663
imp 15729 15732
imp 15726 15733
= 3580 313
imp 15735 89
all 15736
imp 15737 89
+ 1124 394
= 15739 720
+ 1877 127
= 15741 720
imp 15742 219
imp 15740 15743
imp 15738 15744
all 15745
= 1611 591
imp 15747 89
all 15748
imp 15749 89
+ 6037 542
= 15751 968
imp 15752 15691
imp 15750 15753
all 15754
all 15755
spec 15703 127 15714
spec 15756 5 15757
spec 15746 142 15758
spec 15734 17 15759
mp 15647 15760 5258
mp 15650 15761 5258
mp 15656 15762 5258
mp 10376 15722 15763
mp 15640 5258 15764
+ 15648 5
= 15649 15766
= 6559 42
imp 15768 15640
= 6764 13
imp 15770 15469
all 15771
spec 46 127 5258
spec 15772 5 15773
spec 15769 15648 15774
= 15728 1
= 549 1
= 15673 15730
subst 4759 142 17 15764 9163
refl 15655
law 15780
subst 15778 17 142 15779 15781
= 1 15673
subst 15783 15655 542 5258 15781
subst 15777 15655 15766 15782 15784
subst 15776 542 15766 15785 5258
mp 15767 15775 15786
mp 4448 15765 15787
intro 15788
intro 15789
mp 15656 5258 5258
intro 15791
intro 15792
mp 15658 5258 15793
intro 15794
dne 15795
mp 15656 15790 15796
intro 15797
mp 188 5258 5258
intro 15799
intro 15800
mp 15658 5258 15801
intro 15802
dne 15803
mp 188 15798 15804
intro 15805
+ 870 17
= 15807 549
imp 15808 89
imp 11498 15809
imp 15810 89
subst 15811 394 208 5258 5258
mp 15659 15806 15812
intro 15813
mp 15650 5258 5258
intro 15815
intro 15816
mp 15652 5258 15817
intro 15818
dne 15819
mp 15650 15814 15820
intro 15821
mp 15647 5258 5258
intro 15823
intro 15824
mp 15652 5258 15825
intro 15826
dne 15827
mp 15647 15822 15828
intro 15829
+ 7046 142
= 15831 549
imp 15832 89
imp 11068 15833
imp 15834 89
subst 15835 394 208 5258 5258
mp 15653 15830 15836
mp 15643 5258 15837
intro 15838
gen 15839
mp 15614 15639 15840
intro 15841
dne 15842
intro 15843
intro 15844
gen 15845
gen 15846
gen 15847
gen 15848
gen 15849
gen 15850
mp 4460 15611 15851
intro 15852
= 4250 142
imp 15854 89
imp 453 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 259 15863
spec 4262 5 5258
spec 15864 1 15865
mp 259 15866 14020
imp 15147 89
imp 4486 206
imp 4447 89
all 15870
imp 15871 89
imp 389 15872
imp 15873 89
imp 15869 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
spec 15877 5 5258
imp 4410 15338
imp 4447 15243
all 15882
imp 15348 15269
all 15884
all 15885
spec 4421 127 5258
spec 15886 17 15887
spec 15883 5 15888
spec 15881 1 15889
mp 4254 15890 5258
mp 4417 15880 15891
intro 15892
mp 15879 5258 15893
intro 15894
gen 15895
mp 4256 5258 15896
intro 15897
dne 15898
mp 15868 5258 15899
intro 15900
gen 15901
mp 4259 15867 15902
intro 15903
dne 15904
mp 4430 5258 15905
intro 15906
imp 206 1384
+ 882 1
= 15909 17
imp 15910 89
imp 409 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 259 15916
imp 15917 89
imp 15908 15918
imp 15919 89
spec 4428 0 5258
intro 11577
mp 15908 5258 15922
spec 11388 1 11389
mp 259 15924 5258
mp 11386 15925 13947
intro 15926
dne 15927
intro 15928
mp 15917 15923 15929
intro 15930
mp 15920 15921 15931
intro 15932
mp 4430 5258 15933
intro 15934
mp 207 15907 15935
intro 15936
dne 15937
gen 15938
gen 15939
mp 4432 15853 15940
intro 15941
spec 11388 17 11389
= 246 183
imp 15944 89
all 15945
imp 15946 89
imp 201 259
imp 15947 15948
spec 6079 208 6080
spec 15949 17 15950
spec 15628 1 15629
mp 112 15952 14015
mp 250 15951 15953
mp 4253 5258 14860
intro 15955
dne 15956
mp 453 15954 15957
mp 523 15943 15958
subst 4264 17 0 5258 9166
mp 14844 15959 15960
intro 15961
dne 15962
intro 15963
mp 4401 5258 15964
spec 4411 1 5258
mp 4254 15966 5258
intro 15967
intro 15968
mp 4414 15965 15969
intro 15970
intro 15971
gen 15972
gen 15973
gen 15974
gen 15975
mp 4422 15942 15976
intro 15977
+ 127 69
+ 0 70
= 15979 15980
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
spec 4343 1 5258
spec 4342 5 15988
= 6327 15980
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
= 15979 5127
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
+ 142 163
= 16004 6343
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
= 16004 916
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 6342 16018
imp 16011 16019
+ 394 4345
= 16021 4356
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
= 16021 4347
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 4354 16035
imp 16028 16036
all 16037
spec 1085 1 5258
spec 1084 5 16039
spec 16038 17 16040
spec 16020 0 16041
+ 127 70
= 6327 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
spec 6351 5 6353
= 70 394
imp 16052 89
all 16053
imp 16054 89
imp 5639 6342
imp 16055 16056
= 268 542
imp 16058 89
all 16059
imp 16060 89
imp 7419 4354
imp 16061 16062
all 16063
spec 4376 1 5258
spec 4375 127 16065
spec 16064 17 16066
spec 16057 5 16067
mp 4383 5258 5258
intro 16069
intro 16070
mp 4385 5258 16071
intro 16072
dne 16073
mp 527 5258 5258
intro 16075
intro 16076
mp 4382 16074 16077
intro 16078
dne 16079
mp 527 16068 16080
mp 1064 16081 5258
mp 16050 16051 16082
mp 16003 16042 16083
spec 4223 1 5258
spec 4222 17 16085
mp 446 5258 5258
intro 16087
intro 16088
mp 4385 5258 16089
intro 16090
dne 16091
mp 446 16086 16092
mp 15996 16084 16093
mp 15987 15989 16094
mp 298 5258 16095
mp 527 5258 16080
imp 4559 446
imp 398 16098
all 16099
imp 16100 89
imp 16055 16101
imp 16102 89
imp 16103 89
imp 14146 16104
mp 16103 5258 5258
intro 16106
intro 16107
mp 16105 5258 16108
intro 16109
dne 16110
mp 16100 5258 5258
intro 16112
intro 16113
mp 16102 16111 16114
intro 16115
dne 16116
spec 16099 1 16117
= 5126 15980
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
spec 4342 127 15988
= 6643 916
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 6342 16133
imp 6650 16134
= 6656 4356
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
= 6656 4347
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 4354 16149
imp 16142 16150
all 16151
spec 1084 127 16039
spec 16152 17 16153
spec 16135 0 16154
= 70 542
imp 16156 89
all 16157
imp 16158 89
imp 7426 6342
imp 16159 16160
= 268 549
imp 16162 89
all 16163
imp 16164 89
imp 5332 4354
imp 16165 16166
all 16167
spec 4375 142 16065
spec 16168 17 16169
spec 16161 127 16170
mp 398 16171 5258
= 7003 5307
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
= 5274 7689
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 16179 16186
spec 5379 127 5380
spec 16187 17 16188
mp 4184 16189 5258
mp 15054 16172 16190
mp 6334 6354 16191
mp 5134 16155 16192
mp 446 16086 5258
mp 15996 16193 16194
mp 16125 16126 16195
mp 527 16118 16196
mp 398 16197 5258
intro 16198
intro 16199
gen 16200
mp 4388 16097 16201
intro 16202
mp 4391 16096 16203
intro 16204
intro 16205
intro 16206
gen 16207
gen 16208
gen 16209
gen 16210
mp 4400 15978 16211
intro 16212
= 7405 5360
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
= 8812 9199
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
* 549 378
+ 394 16228
= 16229 5360
imp 16230 89
all 16231
imp 16232 89
spec 16225 69 5258
* 542 69
+ 142 16235
* 542 70
+ 127 16237
= 16236 16238
spec 16231 70 5258
= 16229 1
* 7012 5
+ 142 16242
* 7028 17
+ 394 16244
= 16245 1
+ 127 14341
* 7028 5
+ 142 16248
= 16249 1
* 1 7113
+ 16251 127
* 549 163
+ 142 16253
= 1 16254
= 16254 1
+ 127 16251
spec 6560 16251 6561
= 16254 143
= 16253 1
* 542 5936
* 549 3565
= 16262 1
* 1 7012
* 5 7028
= 16265 59
* 1 549
= 5275 16267
spec 66 542 5258
spec 16268 17 16269
refl 16264
law 16271
subst 16266 7012 7113 16270 16272
* 7069 17
* 769 1
* 5 5275
= 16275 16276
spec 85 542 12206
spec 16277 17 16278
* 4176 17
* 5273 127
= 16281 870
spec 16268 1 16269
refl 16280
law 16284
subst 16282 4176 7069 16283 16285
= 1 16281
* 5273 1
* 549 59
= 16288 16289
* 5322 1
* 720 59
= 16291 16292
all 16293
spec 86 542 5258
spec 16294 1 16295
spec 16290 17 16296
subst 16287 16280 16261 16297 16285
subst 16263 16280 16274 16286 16298
subst 16263 16274 16264 16279 16299
subst 16263 16264 16251 16273 16300
= 16253 5275
refl 16237
law 16303
subst 16302 70 5936 5940 16304
subst 16260 16261 16251 16301 16305
refl 16238
law 16307
subst 16259 16237 16251 16306 16308
subst 16256 16257 16252 16258 16309
subst 16255 16238 16252 16310 16308
= 16249 143
= 16248 1
* 7113 1
* 6149 5
= 16315 1
* 17 7069
* 127 769
= 16318 1
* 5936 542
spec 14633 542 14634
* 70 542
* 163 549
= 16323 16267
refl 16322
law 16325
subst 16324 70 5936 5940 16326
= 1 16323
spec 14510 542 14644
subst 16328 16322 16317 16329 16326
subst 16319 16322 16320 16327 16330
subst 16319 16320 16251 16321 16331
* 17 4176
* 127 5273
= 16334 268
refl 16333
law 16336
subst 16335 4176 7069 16283 16337
* 6149 1
* 127 5275
= 16339 16340
spec 14642 542 14643
spec 16341 1 16342
subst 16316 16333 16317 16338 16343
subst 16316 16317 16251 16332 16344
= 16248 64
refl 14341
law 16347
subst 16346 7012 7113 16270 16348
subst 16313 16314 16251 16345 16349
refl 16247
law 16351
subst 16312 14341 16251 16350 16352
subst 16250 16257 16252 16258 16353
subst 16250 16252 16238 16311 16354
+ 142 64
= 6410 16356
= 1 7028
refl 7012
law 16359
subst 16358 7012 394 5258 16360
subst 16357 394 7012 16361 7074
subst 7065 16247 16238 16355 16362
subst 7148 1057 16238 16363 5258
+ 394 5936
= 16245 16365
refl 16243
law 16367
subst 16366 7012 394 5258 16368
subst 16246 1055 16238 16364 16369
* 5 7113
+ 16371 142
= 1 16245
+ 142 16371
spec 6765 16371 6766
= 16245 1111
= 16244 1
* 7113 5
* 6149 17
= 16379 1
* 17 3207
* 17 549
* 127 16382
= 16383 1
* 6283 542
= 14626 14649
spec 14511 17 14512
spec 16386 542 16387
* 69 542
* 378 549
= 16390 16267
refl 16389
law 16392
subst 16391 69 6283 13849 16393
= 1 16390
= 4533 14587
spec 14642 5 14643
spec 16396 542 16397
subst 16395 16389 16381 16398 16393
subst 16384 16389 16385 16394 16399
subst 16384 16385 16371 16388 16400
* 17 4174
* 549 17
* 127 16403
= 16404 268
spec 16268 5 16269
refl 16402
law 16407
subst 16405 4174 3207 16406 16408
spec 16341 5 16342
subst 16380 16402 16381 16409 16410
subst 16380 16381 16371 16401 16411
= 16244 5936
refl 16242
law 16414
subst 16413 7012 7113 16270 16415
subst 16377 16378 16371 16412 16416
subst 16376 16242 16371 16417 16368
subst 16246 16374 16372 16375 16418
subst 16373 16243 16372 16419 16368
= 16229 1111
= 16228 1
* 542 6283
* 549 4579
= 16424 1
* 5 7012
* 17 7028
= 16427 70
refl 16426
law 16429
subst 16428 7012 7113 16270 16430
* 3207 17
* 16382 1
* 17 5275
= 16433 16434
spec 14511 542 14512
spec 16435 17 16436
* 4174 17
* 16403 127
= 16439 870
refl 16438
law 16441
subst 16440 4174 3207 16406 16442
= 1 16439
* 16403 1
* 549 70
= 16445 16446
spec 16294 5 16295
spec 16447 17 16448
subst 16444 16438 16423 16449 16442
subst 16425 16438 16432 16443 16450
subst 16425 16432 16426 16437 16451
subst 16425 16426 16371 16431 16452
= 16228 5275
refl 16235
law 16455
subst 16454 69 6283 13849 16456
subst 16422 16423 16371 16453 16457
refl 16236
law 16459
subst 16421 16235 16371 16458 16460
subst 16241 16374 16372 16375 16461
subst 16241 16372 16243 16420 16462
subst 16241 16243 16238 16370 16463
mp 16239 16240 16464
intro 16465
mp 16233 16234 16466
intro 16467
mp 16227 5258 16468
intro 16469
gen 16470
mp 1060 5258 16471
intro 16472
dne 16473
mp 16220 5258 16474
intro 16475
gen 16476
mp 1063 5258 16477
intro 16478
dne 16479
mp 6417 5258 16480
intro 16481
gen 16482
mp 4370 5258 16483
intro 16484
dne 16485
intro 16486
intro 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 4377 16213 16492
intro 16493
spec 15052 1 5258
= 4347 4346
spec 15042 5 5258
+ 142 11937
= 1 16498
refl 4346
law 16500
subst 16499 4346 4347 5258 16501
mp 16496 16497 16502
intro 16503
mp 15044 16495 16504
intro 16505
mp 15054 5258 16506
intro 16507
gen 16508
mp 4350 5258 16509
intro 16510
dne 16511
mp 15047 5258 16512
intro 16513
gen 16514
mp 4353 5258 16515
intro 16516
dne 16517
intro 16518
gen 16519
gen 16520
gen 16521
mp 4367 16494 16522
intro 16523
+ 127 161
= 3772 16525
imp 16526 89
all 16527
imp 16528 89
= 3772 161
imp 16530 89
all 16531
imp 16532 89
= 1056 6527
imp 16534 89
all 16535
imp 16536 89
imp 16537 5669
imp 4804 16538
= 4176 18
imp 16540 89
all 16541
imp 16542 89
imp 16543 11304
imp 5272 16544
all 16545
spec 4340 127 5258
spec 16546 17 16547
spec 16539 163 16548
= 163 163
spec 16531 5 5258
refl 163
law 16552
mp 16550 16551 16553
intro 16554
mp 16533 16549 16555
= 268 915
spec 16527 1 5258
= 1 16525
refl 915
law 16560
subst 16559 915 4214 5258 16561
+ 0 4345
= 1 16563
= 16563 1
+ 0 870
spec 3 870 5258
= 16563 2
refl 4214
law 16569
subst 16568 268 870 12211 16570
subst 16565 16566 870 16567 16571
subst 16564 4214 870 16572 16570
subst 13568 870 4214 16573 12211
subst 13568 4214 915 16562 16574
mp 16557 16558 16575
intro 16576
mp 16529 16556 16577
mp 4371 5258 16578
intro 16579
gen 16580
mp 4217 5258 16581
intro 16582
dne 16583
mp 272 5258 16584
intro 16585
gen 16586
mp 4220 5258 16587
intro 16588
dne 16589
intro 16590
gen 16591
gen 16592
mp 4344 16524 16593
intro 16594
+ 5 17
= 268 16596
imp 16597 89
all 16598
imp 16599 89
= 3772 18
imp 16601 89
all 16602
imp 16603 89
imp 16604 4859
imp 12674 16605
= 1056 18
imp 16607 89
all 16608
imp 16609 89
imp 16610 4804
imp 11295 16611
all 16612
spec 4335 17 5258
spec 16613 1 16614
spec 16606 5 16615
mp 4331 16616 5258
spec 6094 1 6095
subst 4859 8 13 16618 5258
mp 16600 16617 16619
intro 16620
intro 16621
gen 16622
gen 16623
gen 16624
mp 4341 16595 16625
intro 16626
= 3772 4144
imp 16628 89
all 16629
+ 1386 1
= 16631 142
imp 16632 89
all 16633
imp 16634 89
spec 102 142 5258
subst 5272 0 17 15960 16636
intro 16637
= 128 0
imp 16639 89
all 16640
imp 16641 89
spec 4238 17 5258
+ 0 142
= 7092 16644
imp 16645 89
all 16646
imp 16647 89
+ 0 5
= 7095 16649
imp 16650 89
all 16651
imp 16652 89
= 143 0
imp 16654 89
all 16655
imp 16656 89
imp 16653 16657
+ 505 1
= 16659 18
imp 16660 89
all 16661
imp 16662 89
imp 16663 4769
all 16664
spec 181 17 5258
spec 16665 0 16666
spec 16658 127 16667
= 16631 16644
imp 16669 89
all 16670
imp 16671 89
= 7092 1386
imp 16673 89
all 16674
imp 16675 89
+ 142 394
+ 16677 1
= 16678 2142
imp 16679 89
all 16680
imp 16681 89
+ 2142 1
= 16683 5
imp 16684 89
all 16685
imp 16686 89
= 16678 5
imp 16688 89
all 16689
imp 16690 89
imp 16687 16691
imp 16682 16692
+ 394 542
+ 16694 1
= 16695 17
imp 16696 89
all 16697
imp 16698 89
= 16695 5
imp 16700 89
all 16701
imp 16702 89
imp 123 16703
imp 16699 16704
all 16705
spec 140 4160 5258
spec 16706 4144 16707
spec 16693 1740 16708
= 4160 4144
= 7043 1
imp 16711 16691
spec 125 4160 5258
spec 16712 4144 16713
= 1 1386
spec 6560 17 6561
refl 4144
law 16717
subst 16715 4144 4160 16716 16718
mp 16710 16714 16719
mp 16676 16709 16720
= 143 16644
imp 16722 89
all 16723
imp 16724 89
= 16683 394
imp 16726 89
all 16727
imp 16728 89
imp 6358 16687
imp 16729 16730
+ 12230 1
= 16732 17
imp 16733 89
all 16734
imp 16735 89
= 16732 5
imp 16737 89
all 16738
imp 16739 89
imp 123 16740
imp 16736 16741
all 16742
spec 140 4144 5258
spec 16743 127 16744
spec 16731 1740 16745
mp 16635 16746 5258
= 127 1740
imp 10016 6358
spec 125 127 5258
spec 16749 1740 16750
= 1 16644
spec 3 127 5258
refl 1740
law 16754
subst 16752 1740 127 16753 16755
mp 16748 16751 16756
mp 16725 16747 16757
mp 16672 16721 16758
mp 16648 16668 16759
mp 16642 16643 16760
mp 3494 16638 16761
intro 16762
= 15444 142
imp 16764 89
all 16765
imp 16766 89
= 16631 1054
imp 16768 89
all 16769
imp 16770 89
= 16683 7012
imp 16772 89
all 16773
imp 16774 89
+ 7012 1
= 16776 5
imp 16777 89
all 16778
imp 16779 89
imp 16780 16687
imp 16775 16781
spec 16743 3772 16744
spec 16782 127 16783
= 4144 3772
= 1386 1
imp 16786 16687
spec 125 4144 5258
spec 16787 3772 16788
= 1 1054
refl 3772
law 16791
subst 16790 3772 4144 5258 16792
mp 16785 16789 16793
mp 16771 16784 16794
= 15232 142
imp 16796 89
all 16797
imp 16798 89
= 15444 11937
imp 16800 89
all 16801
imp 16802 89
= 16776 12086
imp 16804 89
all 16805
imp 16806 89
+ 12086 1
= 16808 5
imp 16809 89
all 16810
imp 16811 89
imp 16812 16780
imp 16807 16813
+ 7028 1
= 16815 17
imp 16816 89
all 16817
imp 16818 89
= 16815 5
imp 16820 89
all 16821
imp 16822 89
imp 123 16823
imp 16819 16824
all 16825
spec 140 3772 5258
spec 16826 4345 16827
spec 16814 127 16828
= 1111 394
imp 16830 89
all 16831
imp 16832 89
= 16776 4174
imp 16834 89
all 16835
imp 16836 89
imp 123 16837
imp 4963 16838
+ 16403 1
= 16840 5273
imp 16841 89
all 16842
imp 16843 89
imp 123 16844
imp 10118 16845
all 16846
= 5512 127
imp 16848 89
all 16849
imp 16850 89
* 720 17
+ 16852 1
= 16853 163
imp 16854 89
all 16855
imp 16856 89
imp 123 16857
imp 16851 16858
all 16859
all 16860
spec 172 142 5258
spec 16861 142 16862
spec 16847 1 16863
spec 16839 5 16864
spec 107 142 5258
mp 16833 16865 16866
imp 302 294
spec 221 5 5258
spec 16868 1 16869
mp 215 16870 5258
mp 219 16867 16871
mp 16803 16829 16872
= 4345 127
= 11937 1
imp 16875 16812
spec 125 4345 5258
spec 16876 127 16877
mp 16874 16878 5258
mp 16799 16873 16879
mp 16767 16795 16880
mp 16635 16763 16881
mp 14685 5258 16882
intro 16883
= 4176 142
imp 16885 89
all 16886
imp 16887 89
spec 16886 1 5258
= 6920 1386
+ 1 4174
= 16891 6559
= 4174 142
imp 16892 16893
+ 1 16403
= 16895 13
= 16403 5
imp 16896 16897
all 16898
spec 46 1056 5258
spec 16899 127 16900
spec 16894 142 16901
= 4175 1
+ 11937 1056
+ 12086 4174
= 16905 1
* 394 25
* 542 150
= 16908 1
= 16908 4176
refl 16907
law 16911
subst 16910 25 5 5258 16912
subst 16909 1054 1386 5258 16913
= 1 16908
* 542 128
+ 12086 4176
= 16916 16917
* 549 8
+ 5273 5275
= 16919 16920
all 16921
spec 74 394 5258
spec 16922 17 16923
spec 16918 1 16924
subst 16915 16907 16904 16925 16912
subst 16906 16907 1386 16914 16926
= 4175 16891
= 1 12086
refl 11937
law 16930
subst 16929 11937 142 5258 16931
refl 6920
law 16933
subst 16928 142 11937 16932 16934
subst 16903 16904 1386 16927 16935
mp 16890 16902 16936
mp 14682 16889 16937
intro 16938
mp 16888 5258 16939
intro 16940
gen 16941
mp 122 5258 16942
intro 16943
dne 16944
mp 14685 5258 16945
intro 16946
mp 215 16884 16947
intro 16948
dne 16949
mp 14685 5258 16950
intro 16951
gen 16952
mp 16630 5258 16953
intro 16954
dne 16955
mp 12674 5258 16956
intro 16957
gen 16958
mp 271 5258 16959
intro 16960
dne 16961
intro 16962
intro 16963
gen 16964
gen 16965
gen 16966
mp 4336 16627 16967
intro 16968
mp 4307 5258 5258
intro 16970
intro 16971
mp 4309 5258 16972
intro 16973
dne 16974
mp 298 5258 5258
intro 16976
intro 16977
mp 4306 16975 16978
intro 16979
dne 16980
mp 298 5258 16981
mp 4309 5258 16089
intro 16983
dne 16984
mp 446 5258 16985
imp 527 446
imp 398 16987
all 16988
imp 16989 89
imp 13861 16990
imp 16991 89
imp 16992 89
imp 14146 16993
mp 16992 5258 5258
intro 16995
intro 16996
mp 16994 5258 16997
intro 16998
dne 16999
mp 16989 5258 5258
intro 17001
intro 17002
mp 16991 17000 17003
intro 17004
dne 17005
spec 16988 1 17006
mp 527 17007 5258
mp 446 17008 5258
intro 17009
intro 17010
gen 17011
mp 4313 16986 17012
intro 17013
mp 4316 16982 17014
intro 17015
intro 17016
gen 17017
gen 17018
gen 17019
mp 4323 16969 17020
intro 17021
imp 4277 89
all 17023
imp 17024 89
imp 15228 89
all 17026
imp 17027 89
spec 17026 1 5258
imp 4410 15228
imp 4447 15255
all 17031
imp 15348 15281
all 17033
all 17034
spec 4281 127 5258
spec 17035 17 17036
spec 17032 5 17037
spec 17030 1 17038
mp 4254 17039 5258
mp 4277 17029 17040
intro 17041
mp 17028 5258 17042
intro 17043
gen 17044
mp 4256 5258 17045
intro 17046
dne 17047
mp 17025 5258 17048
intro 17049
gen 17050
mp 4259 15867 17051
intro 17052
dne 17053
mp 4299 5258 17054
intro 17055
= 5 5
imp 206 17057
+ 59 17
= 17059 17
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 201 17064
imp 17065 89
imp 259 17066
imp 17067 89
imp 17058 17068
imp 17069 89
spec 4297 5 5258
intro 5799
mp 17058 5258 17072
mp 17067 17073 15929
intro 17074
mp 17070 17071 17075
intro 17076
mp 4299 5258 17077
intro 17078
mp 207 17056 17079
intro 17080
dne 17081
gen 17082
gen 17083
mp 4301 17022 17084
intro 17085
mp 4265 5258 15964
mp 453 5258 15957
spec 4268 5 5258
mp 4253 5258 15363
intro 17090
dne 17091
mp 4251 17089 17092
intro 17093
mp 4270 17088 17094
intro 17095
intro 17096
mp 4274 17087 17097
intro 17098
intro 17099
gen 17100
gen 17101
gen 17102
gen 17103
mp 4282 17086 17104
intro 17105
spec 367 1 5258
mp 259 17107 5258
imp 15141 89
all 17109
imp 17110 89
imp 15154 89
all 17112
imp 17113 89
subst 4283 5 208 5258 5799
= 7 183
imp 17116 89
all 17117
imp 17118 89
+ 1877 5
= 17120 142
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17119 17125
imp 17126 89
imp 17127 89
all 17128
spec 330 1 5258
spec 329 17 17130
+ 6037 1
= 17132 394
imp 17133 89
imp 9363 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
+ 598 1
= 17143 542
imp 17144 89
imp 2899 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
spec 17151 1 5258
imp 616 17122
imp 17155 89
spec 17137 5 5258
mp 616 5258 5258
mp 17121 17158 5258
intro 17159
mp 17156 17157 17160
intro 17161
mp 17139 17154 17162
intro 17163
mp 17153 5258 17164
intro 17165
gen 17166
mp 17123 5258 17167
intro 17168
dne 17169
intro 17170
mp 17124 5258 5258
intro 17172
intro 17173
mp 17126 5258 17174
intro 17175
dne 17176
mp 17124 17171 17177
intro 17178
mp 17119 5258 5258
intro 17180
intro 17181
mp 17126 5258 17182
intro 17183
dne 17184
mp 17119 17179 17185
intro 17186
mp 17127 17187 5258
mp 17142 5258 17188
intro 17189
gen 17190
mp 17129 17131 17191
intro 17192
dne 17193
subst 17114 208 5 17115 17194
mp 17111 5258 17195
intro 17196
gen 17197
mp 211 17108 17198
intro 17199
dne 17200
intro 17201
gen 17202
gen 17203
mp 4263 17106 17204
intro 17205
mp 102 5258 14446
spec 92 1 5258
mp 92 5258 17208
intro 5258
intro 17210
gen 17211
mp 4242 17209 17212
intro 17213
mp 4245 17207 17214
intro 17215
gen 17216
mp 4249 17206 17217
intro 17218
spec 229 1 5258
spec 228 0 17220
mp 4237 17221 5258
mp 112 17222 14015
intro 17223
gen 17224
mp 4239 17219 17225
intro 17226
imp 2226 402
imp 147 206
imp 17229 89
imp 17228 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
spec 17233 1 5258
mp 4225 5258 17210
mp 132 5258 5258
intro 17238
dne 17239
intro 17240
mp 4226 17237 17241
intro 17242
mp 4229 17236 17243
intro 17244
mp 17235 5258 17245
intro 17246
gen 17247
mp 218 16871 17248
intro 17249
dne 17250
mp 4232 5258 17251
intro 17252
= 7605 5
imp 219 17254
imp 123 1384
imp 17256 89
imp 17255 17257
imp 17258 89
spec 4230 0 5258
= 6100 1
spec 228 5 17220
mp 219 17262 5258
mp 123 17263 5258
subst 17261 1 5 17264 7609
intro 17265
mp 17255 5258 17266
mp 17256 17267 15922
intro 17268
mp 17259 17260 17269
intro 17270
mp 4232 5258 17271
intro 17272
mp 215 17253 17273
intro 17274
dne 17275
gen 17276
gen 17277
mp 4234 17227 17278
intro 17279
+ 17 15180
= 17281 4214
imp 17282 89
all 17283
imp 17284 89
spec 7255 0 5258
+ 5 14030
= 17287 15980
spec 17283 1 5258
= 17281 1
+ 0 163
= 1 17291
= 17291 1
+ 0 5936
spec 3 5936 5258
= 17291 2
refl 15980
law 17297
subst 17296 70 5936 5940 17298
subst 17293 17294 5936 17295 17299
subst 17292 15980 5936 17300 17298
subst 14023 5936 15980 17301 5940
subst 4449 70 15980 17302 14036
= 17281 25
refl 17287
law 17305
subst 17304 14030 0 14032 17306
subst 17290 6100 5 6106 17307
subst 17290 5 15980 17303 17308
mp 17288 17289 17309
intro 17310
mp 17285 17286 17311
intro 17312
mp 7257 5258 17313
intro 17314
gen 17315
mp 4212 5258 17316
intro 17317
dne 17318
intro 17319
gen 17320
gen 17321
mp 4224 17280 17322
intro 17323
+ 1386 4174
= 17325 4195
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
+ 1386 4176
= 4194 17333
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
+ 4695 5273
+ 2142 5275
= 17341 17342
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
+ 2142 5273
= 17350 5307
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
= 17341 5307
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17357 17364
imp 17349 17365
+ 13081 5322
= 17367 5370
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
= 17367 5325
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 5332 17381
imp 17374 17382
all 17383
= 9214 6482
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
= 9214 6610
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 6617 17398
imp 17391 17399
all 17400
all 17401
spec 1085 142 5258
spec 17402 150 17403
spec 17384 18 17404
spec 17366 25 17405
+ 7698 5273
+ 5595 5275
= 17407 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 7011 17415
+ 549 5322
= 17417 5370
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
+ 549 17
+ 17425 5322
+ 4144 5324
= 17426 17427
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17424 17434
all 17435
+ 148 5521
+ 4144 5523
= 17437 17438
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17391 17445
all 17446
all 17447
spec 4156 142 5258
spec 17448 127 17449
spec 17436 17 17450
spec 17416 5 17451
mp 4184 17452 5258
mp 17340 17406 17453
= 7710 5370
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
+ 17 394
+ 17462 5322
+ 4160 5324
= 17463 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17461 17471
all 17472
+ 4158 5521
+ 4160 5523
= 17474 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17391 17482
all 17483
all 17484
spec 4172 142 5258
spec 17485 5 17486
spec 17473 1 17487
spec 6980 17 17488
mp 4193 17489 5258
mp 17332 17454 17490
intro 17491
intro 17492
gen 17493
gen 17494
gen 17495
gen 17496
gen 17497
mp 4209 17324 17498
intro 17499
+ 7040 4174
+ 7043 4176
= 17501 17502
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
+ 142 542
+ 17510 5273
+ 16677 5275
= 17511 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
= 7041 17502
imp 17520 89
all 17521
imp 17522 89
spec 17517 5 5258
spec 17521 1 5258
= 1 7044
subst 17526 4161 7047 7107 7105
subst 7050 7047 4161 17527 7080
subst 7147 1055 1057 5258 7155
subst 7039 7021 4161 17528 17529
= 1 7038
subst 17531 7020 7110 7157 7155
subst 7042 7110 7020 17532 7145
subst 7042 7020 4161 17530 17533
mp 4162 17525 17534
intro 17535
mp 17523 17524 17536
intro 17537
mp 17519 5258 17538
intro 17539
gen 17540
mp 1060 5258 17541
intro 17542
dne 17543
mp 17509 5258 17544
intro 17545
gen 17546
mp 1063 5258 17547
intro 17548
dne 17549
intro 17550
gen 17551
gen 17552
gen 17553
gen 17554
mp 4173 17500 17555
intro 17556
+ 1549 7012
= 17558 17333
imp 17559 89
all 17560
imp 17561 89
spec 17347 5 5258
spec 17560 1 5258
= 17558 1
+ 1055 17
+ 7013 127
= 17567 1
+ 1057 17
+ 6410 127
= 17570 1
= 1 17325
= 17325 1
= 17325 16891
refl 4145
law 17575
subst 17574 4144 4160 16716 17576
subst 17573 4161 7082 7106 17577
subst 17573 7082 7047 7102 17578
subst 17572 4145 7047 17579 17576
+ 7051 17
+ 3207 142
+ 17582 127
= 17583 1
+ 7046 4144
+ 3207 1386
= 17586 7053
refl 17585
law 17588
subst 17587 4144 4160 16716 17589
+ 17582 1
+ 3207 143
= 17591 17592
+ 16382 5
+ 17594 1
+ 16382 8
= 17595 17596
all 17597
spec 23 7046 5258
spec 17598 127 17599
spec 17593 17 17600
subst 17584 17585 7047 17590 17601
= 17570 6536
refl 17569
law 17604
subst 17603 1057 7051 7076 17605
subst 17571 17581 7047 17602 17606
subst 17571 7047 4145 17580 17607
= 17567 6536
refl 17566
law 17610
subst 17609 1055 1057 5258 17611
subst 17568 17569 4145 17608 17612
= 1 17567
+ 7116 17
+ 7113 394
+ 17616 127
= 17617 1
+ 930 148
+ 7113 1549
= 17620 7118
refl 17619
law 17622
subst 17621 148 4158 13441 17623
+ 17616 1
+ 7113 1111
= 17625 17626
+ 6149 5
+ 17628 1
+ 6149 8
= 17629 17630
all 17631
spec 23 930 5258
spec 17632 142 17633
spec 17627 17 17634
subst 17618 17619 7110 17624 17635
subst 17609 1055 7116 7153 17611
subst 17568 17615 7110 17636 17637
subst 17614 17566 7110 17638 17611
+ 1 7012
= 17558 17640
refl 4143
law 17642
subst 17641 148 4158 13441 17643
subst 17565 4159 7112 7144 17644
subst 17565 7112 7110 7139 17645
subst 17565 7110 17566 17639 17646
subst 17565 17566 4145 17613 17647
mp 4146 17564 17648
intro 17649
mp 17562 17563 17650
intro 17651
mp 17349 5258 17652
intro 17653
gen 17654
mp 1060 5258 17655
intro 17656
dne 17657
mp 17340 5258 17658
intro 17659
gen 17660
mp 1063 5258 17661
intro 17662
dne 17663
intro 17664
gen 17665
gen 17666
gen 17667
gen 17668
mp 4157 17557 17669
intro 17670
+ 2377 1
= 17672 394
imp 17673 89
all 17674
imp 17675 89
imp 17676 1109
= 1111 1103
imp 17678 89
all 17679
imp 17680 89
= 1116 1668
= 184 2775
imp 17683 89
all 17684
imp 17685 89
imp 17686 1139
all 17687
all 17688
s 1145
* 17690 5
s 17691
= 1143 17692
imp 17693 89
all 17694
imp 17695 89
* 1 17692
+ 17697 394
= 17 17698
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 17696 17703
imp 17704 89
imp 17705 89
imp 17689 17706
imp 17707 89
imp 17708 89
imp 763 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 1252
imp 17718 89
imp 17719 89
imp 17682 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17681 17734
imp 17735 89
imp 17677 17736
imp 17737 89
imp 17738 2856
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 1356
imp 17747 89
imp 17748 89
imp 499 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 10462 17757
all 17758
imp 17759 89
imp 10458 17760
imp 17761 89
imp 17762 89
imp 1098 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 768 4124
all 17772
all 17773
imp 17774 808
imp 17775 89
imp 17776 89
imp 763 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17771 17785
all 17786
imp 4140 17787
all 17788
imp 5212 1109
= 1111 0
imp 17791 89
all 17792
imp 17793 89
= 1116 0
= 1143 750
imp 17796 89
all 17797
imp 17798 89
+ 755 394
= 17 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17799 17805
imp 17806 89
imp 17807 89
imp 1486 17808
imp 17809 89
imp 17810 89
imp 763 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 1252
imp 17820 89
imp 17821 89
imp 17795 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17794 17836
imp 17837 89
imp 17790 17838
imp 17839 89
imp 17840 3356
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 1356
imp 17849 89
imp 17850 89
imp 499 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 3475 17859
all 17860
imp 17861 89
imp 3471 17862
imp 17863 89
imp 17864 89
imp 1098 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 929 7199
all 17874
all 17875
imp 17876 1837
imp 17877 89
imp 17878 89
imp 763 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17873 17887
all 17888
ind 4140
imp 929 4124
all 17891
all 17892
imp 17893 1837
imp 17894 89
imp 17895 89
imp 763 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17840 2856
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 1356
imp 17913 89
imp 17914 89
imp 499 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 3475 17923
all 17924
imp 17925 89
imp 3471 17926
imp 17927 89
imp 17928 89
imp 1098 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 1849
imp 17873 1849
all 17939
spec 3492 0 5258
spec 17940 5 17941
spec 17938 1 17942
mp 17873 17943 5258
subst 4655 1 51 17944 5577
spec 960 6 5258
subst 17904 51 1 17945 17946
intro 17947
gen 17948
mp 17889 17890 17949
imp 3323 2604
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 1356
imp 17959 89
imp 17960 89
imp 499 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 2730 17969
all 17970
imp 17971 89
imp 3552 17972
imp 17973 89
imp 17974 89
imp 1098 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 2823 3031
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 1356
imp 17994 89
imp 17995 89
imp 499 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 2755 18004
all 18005
imp 18006 89
imp 709 18007
imp 18008 89
imp 18009 89
imp 1098 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 2571 2856
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 18029 1356
imp 18030 89
imp 18031 89
imp 499 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 2755 18040
all 18041
imp 18042 89
imp 709 18043
imp 18044 89
imp 18045 89
imp 1098 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
all 18057
spec 2894 5 5258
spec 18058 17 18059
spec 18021 6 18060
imp 3537 7460
all 18062
all 18063
= 592 2713
imp 18065 89
all 18066
imp 18067 89
+ 2718 142
= 17 18069
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 18068 18074
imp 18075 89
imp 18076 89
imp 18064 18077
imp 18078 89
imp 18079 89
imp 763 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
s 3784
* 18089 5
s 18090
= 695 18091
imp 18092 89
all 18093
imp 18094 89
* 1 18091
+ 18096 127
= 17 18097
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 18095 18102
imp 18103 89
= 7 7791
imp 18105 89
all 18106
imp 18107 89
imp 18108 18004
all 18109
imp 18110 89
imp 18104 18111
imp 18112 89
imp 18113 89
imp 1098 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
all 18123
imp 2571 7988
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 1356
imp 18133 89
imp 18134 89
imp 499 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 2755 18143
all 18144
imp 18145 89
imp 709 18146
imp 18147 89
imp 18148 89
imp 1098 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 2998 2856
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 1356
imp 18169 89
imp 18170 89
imp 499 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 2755 18179
all 18180
imp 18181 89
imp 709 18182
imp 18183 89
imp 18184 89
imp 1098 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
all 18196
spec 2894 17 5258
spec 18197 127 18198
spec 18160 772 18199
= 184 1396
imp 18201 89
all 18202
imp 18203 89
imp 18204 7501
all 18205
all 18206
imp 3799 89
imp 18207 18208
imp 18209 89
imp 18210 89
imp 763 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
= 592 3689
imp 18220 89
all 18221
imp 18222 89
+ 3694 142
= 17 18224
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 18223 18229
imp 18230 89
imp 2998 8251
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 1356
imp 18240 89
imp 18241 89
imp 499 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 8133 18250
all 18251
imp 18252 89
imp 18231 18253
imp 18254 89
imp 18255 89
imp 1098 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
= 3065 1396
imp 18265 89
all 18266
imp 18267 89
imp 18268 1109
+ 1182 127
= 18270 1181
= 592 3596
imp 18272 89
all 18273
imp 18274 89
+ 3601 142
= 17 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18275 18281
imp 18282 89
imp 18283 89
imp 3593 18284
imp 18285 89
imp 18286 89
imp 763 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 1249
imp 18296 89
imp 18297 89
imp 3110 18298
imp 18299 89
imp 18300 89
imp 18271 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 12113 18315
imp 18316 89
imp 18269 18317
imp 18318 89
imp 2039 3339
all 18320
all 18321
imp 9088 89
imp 18322 18323
imp 18324 89
imp 18325 89
imp 763 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 1326
imp 18335 89
imp 18336 89
imp 18319 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 3190
imp 18346 89
imp 18347 89
imp 18264 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
s 7791
* 18356 5
s 18357
= 695 18358
imp 18359 89
all 18360
imp 18361 89
* 1 18358
+ 18363 127
= 17 18364
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18362 18369
imp 18370 89
= 7 3573
imp 18372 89
all 18373
imp 18374 89
imp 18375 18143
all 18376
imp 18377 89
imp 18371 18378
imp 18379 89
imp 18380 89
imp 1098 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 7911 8509
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 1356
imp 18398 89
imp 18399 89
imp 499 18400
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 9062 18408
all 18409
imp 18410 89
imp 2392 18411
imp 18412 89
imp 18413 89
imp 1098 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
= 1104 1103
imp 18423 89
all 18424
imp 18425 89
imp 18426 1109
+ 1668 127
= 18428 1117
= 592 17692
imp 18430 89
all 18431
imp 18432 89
+ 17697 142
= 17 18434
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 18433 18439
imp 18440 89
imp 18441 89
imp 17689 18442
imp 18443 89
imp 18444 89
imp 763 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 1249
imp 18454 89
imp 18455 89
imp 1172 18456
imp 18457 89
imp 18458 89
imp 18429 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 8025 18473
imp 18474 89
imp 18427 18475
imp 18476 89
imp 2110 2839
all 18478
all 18479
= 695 2116
imp 18481 89
all 18482
imp 18483 89
+ 2121 127
= 17 18485
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
imp 18484 18490
imp 18491 89
imp 18492 89
imp 18480 18493
imp 18494 89
imp 18495 89
imp 763 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 1326
imp 18505 89
imp 18506 89
imp 18477 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 3190
imp 18516 89
imp 18517 89
imp 18422 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18389 18526
imp 2899 18250
all 18528
imp 18529 89
imp 807 18530
imp 18531 89
imp 18532 89
imp 1098 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 8218 9441
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 1356
imp 18550 89
imp 18551 89
imp 499 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 2929 18560
all 18561
imp 18562 89
imp 2925 18563
imp 18564 89
imp 18565 89
imp 1098 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 1392 2587
all 18575
all 18576
imp 18577 3166
imp 18578 89
imp 18579 89
imp 763 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 1326
imp 18589 89
imp 18590 89
imp 10813 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 3190
imp 18600 89
imp 18601 89
imp 18574 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18541 18610
all 18611
spec 10920 142 10921
spec 18612 313 18613
spec 18527 1 18614
mp 18122 18615 5258
= 184 1103
imp 18617 89
all 18618
imp 18619 89
imp 18620 8844
all 18621
all 18622
= 3580 7793
imp 18624 89
all 18625
imp 18626 89
+ 7798 542
= 17 18628
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
imp 18627 18633
imp 18634 89
imp 18635 89
imp 18623 18636
imp 18637 89
imp 18638 89
imp 763 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 3684 8898
all 18648
all 18649
= 1611 3689
imp 18651 89
all 18652
imp 18653 89
+ 3694 549
= 17 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18654 18660
imp 18661 89
imp 18662 89
imp 18650 18663
imp 18664 89
imp 18665 89
imp 763 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 2373 8968
all 18675
all 18676
imp 18677 10720
imp 18678 89
imp 18679 89
imp 763 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
* 127 764
+ 17 12086
* 549 142
+ 127 18691
= 18692 1
+ 127 12086
+ 142 18691
= 18695 1
+ 127 6118
* 142 1297
= 1 18698
= 18698 1
+ 51 542
* 127 18701
+ 51 549
* 142 18703
= 18704 1
+ 5951 6118
+ 5840 14196
+ 1 14196
= 18707 18708
spec 53 127 5258
refl 18706
law 18711
subst 18709 5951 127 18710 18712
* 142 246
+ 5840 3772
= 18714 18715
* 394 8
+ 1054 1056
= 18717 18718
all 18719
spec 74 127 5258
spec 18720 51 18721
spec 18716 542 18722
subst 18705 18706 18697 18713 18723
= 18698 3772
= 1297 1
+ 542 51
+ 1 549
= 5452 18728
spec 15 542 5258
spec 18729 51 18730
+ 549 51
= 1 18732
= 18732 1
+ 542 0
s 18735
s 12967
= 18737 208
add0 542
law 18739
refl 18736
law 18741
subst 18738 18735 542 18740 18742
addS 542 0
law 18744
subst 18734 18736 764 18743 18745
refl 18727
law 18747
subst 18733 18727 764 18746 18748
subst 18726 18727 18701 18731 18749
refl 18689
law 18751
subst 18725 764 18701 18750 18752
subst 18700 18702 18697 18724 18753
subst 18699 18689 18697 18754 18752
= 18695 143
spec 16268 127 16269
refl 18694
law 18758
subst 18756 12086 6118 18757 18759
subst 18696 18697 18689 18755 18760
+ 1 18691
= 18692 18762
= 6527 1
= 6527 143
= 3580 764
imp 18766 89
all 18767
imp 18768 89
= 1611 1297
imp 18770 89
all 18771
imp 18772 89
imp 18515 206
imp 18773 18774
imp 1213 2587
all 18776
all 18777
imp 18778 1232
imp 18779 89
imp 18780 89
imp 763 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 1326
imp 18790 89
imp 18791 89
imp 11149 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 206
imp 11349 18801
all 18802
imp 11218 206
imp 11988 18804
all 18805
all 18806
spec 4074 394 5258
spec 18807 542 18808
spec 18803 593 18809
spec 18775 1 18810
spec 107 593 5258
mp 18769 18811 18812
mp 18345 18813 5258
refl 128
law 18815
subst 18765 1 0 18814 18816
subst 18764 6855 127 9185 18817
= 18 13
= 3580 3689
imp 18820 89
all 18821
imp 18822 89
+ 3694 542
= 17 18824
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
imp 18823 18829
imp 18830 89
imp 18831 18253
imp 18832 89
imp 18833 89
imp 1098 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 9058 18411
imp 18843 89
imp 18844 89
imp 1098 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 10719 18411
imp 18854 89
imp 18855 89
imp 1098 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 4449
imp 18853 18865
imp 9092 18560
all 18867
imp 18868 89
imp 2058 18869
imp 18870 89
imp 18871 89
imp 1098 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 9088 18869
imp 18881 89
imp 18882 89
imp 1098 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 119
imp 18880 18892
all 18893
* 5 2942
s 18895
+ 18896 1
= 18897 774
imp 18898 89
all 18899
imp 18900 89
+ 779 18895
= 142 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18901 18907
imp 18908 89
imp 355 18909
imp 1277 18910
all 18911
all 18912
imp 18913 1313
imp 18914 89
imp 18915 89
imp 763 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 1326
imp 18925 89
imp 18926 89
imp 8476 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 18935 1356
imp 18936 89
imp 18937 89
imp 499 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 2502 18946
all 18947
imp 18948 89
imp 1899 18949
imp 18950 89
imp 18951 89
imp 1098 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 857 18949
imp 18961 89
imp 18962 89
imp 1098 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 119
imp 18960 18972
all 18973
all 18974
imp 8712 2604
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 1356
imp 18984 89
imp 18985 89
imp 499 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 2502 18994
all 18995
imp 18996 89
imp 1899 18997
imp 18998 89
imp 18999 89
imp 1098 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 857 18997
imp 19009 89
imp 19010 89
imp 1098 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 119
imp 19008 19020
all 19021
all 19022
all 19023
spec 3968 394 5258
spec 19024 542 19025
spec 18975 593 19026
spec 18894 5 19027
spec 18866 127 19028
mp 18264 19029 5258
mp 18842 19030 5258
subst 18819 5 127 19031 6929
subst 11586 128 127 18818 19032
subst 15427 8 127 19033 5258
refl 18690
law 19035
subst 18763 17 127 19034 19036
subst 18693 18694 18689 18761 19037
s 3573
* 19039 5
s 19040
= 1143 19041
imp 19042 89
all 19043
imp 19044 89
* 1 19041
+ 19046 394
= 17 19047
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 19045 19052
imp 19053 89
= 7 2377
imp 19055 89
all 19056
imp 19057 89
imp 19058 18250
all 19059
imp 19060 89
imp 19054 19061
imp 19062 89
imp 19063 89
imp 1098 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
= 1611 19041
imp 19073 89
all 19074
imp 19075 89
+ 19046 549
= 17 19077
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 19076 19082
imp 19083 89
imp 3872 8251
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 19092 1356
imp 19093 89
imp 19094 89
imp 499 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19058 19103
all 19104
imp 19105 89
imp 19084 19106
imp 19107 89
imp 19108 89
imp 1098 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
s 2377
* 19118 5
s 19119
= 3065 19120
imp 19121 89
all 19122
imp 19123 89
* 1 19120
+ 19125 720
= 17 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 19124 19131
imp 19132 89
= 7 2043
imp 19134 89
all 19135
imp 19136 89
+ 3594 1
= 19138 394
imp 19139 89
all 19140
imp 19141 89
imp 19142 1109
= 1111 3083
imp 19144 89
all 19145
imp 19146 89
= 1116 2775
= 184 8428
imp 19149 89
all 19150
imp 19151 89
imp 19152 1139
all 19153
all 19154
s 7863
* 19156 5
s 19157
= 1143 19158
imp 19159 89
all 19160
imp 19161 89
* 1 19158
+ 19163 394
= 17 19164
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 19162 19169
imp 19170 89
imp 19171 89
imp 19155 19172
imp 19173 89
imp 19174 89
imp 763 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 1252
imp 19184 89
imp 19185 89
imp 19148 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19147 19200
imp 19201 89
imp 19143 19202
imp 19203 89
imp 19204 8509
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
imp 19212 1356
imp 19213 89
imp 19214 89
imp 499 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
imp 19137 19223
all 19224
imp 19225 89
imp 19133 19226
imp 19227 89
imp 19228 89
imp 1098 19229
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
= 3580 19120
imp 19238 89
all 19239
imp 19240 89
+ 19125 542
= 17 19242
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 19241 19247
imp 19248 89
imp 19137 18408
all 19250
imp 19251 89
imp 19249 19252
imp 19253 89
imp 19254 89
imp 1098 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
= 394 5872
imp 18864 19264
imp 19263 19265
imp 19237 19266
s 2043
* 19268 5
s 19269
= 1104 19270
imp 19271 89
all 19272
imp 19273 89
* 1 19270
+ 19275 968
= 17 19276
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 19274 19281
imp 19282 89
= 7 2114
imp 19284 89
all 19285
imp 19286 89
+ 17690 1
= 19288 394
imp 19289 89
all 19290
imp 19291 89
imp 19292 1109
= 1111 1145
imp 19294 89
all 19295
imp 19296 89
= 1116 2523
= 184 8664
imp 19299 89
all 19300
imp 19301 89
imp 19302 1139
all 19303
all 19304
s 3816
* 19306 5
s 19307
= 1143 19308
imp 19309 89
all 19310
imp 19311 89
* 1 19308
+ 19313 394
= 17 19314
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 19312 19319
imp 19320 89
imp 19321 89
imp 19305 19322
imp 19323 89
imp 19324 89
imp 763 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 1252
imp 19334 89
imp 19335 89
imp 19298 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19297 19350
imp 19351 89
imp 19293 19352
imp 19353 89
imp 19354 9441
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 1356
imp 19363 89
imp 19364 89
imp 499 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19287 19373
all 19374
imp 19375 89
imp 19283 19376
imp 19377 89
imp 19378 89
imp 1098 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
= 592 19270
imp 19388 89
all 19389
imp 19390 89
+ 19275 142
= 17 19392
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 19391 19397
imp 19398 89
imp 19287 18560
all 19400
imp 19401 89
imp 19399 19402
imp 19403 89
imp 19404 89
imp 1098 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
+ 5 5324
= 542 19414
imp 18891 19415
imp 19413 19416
imp 19387 19417
all 19418
s 2114
* 19420 5
s 19421
= 1143 19422
imp 19423 89
all 19424
imp 19425 89
* 1 19422
+ 19427 394
= 17 19428
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 19426 19433
imp 19434 89
= 7 3629
imp 19436 89
all 19437
imp 19438 89
s 3275
+ 19440 1
= 19441 394
imp 19442 89
all 19443
imp 19444 89
imp 19445 1109
= 1111 3275
imp 19447 89
all 19448
imp 19449 89
= 1116 2950
= 184 9521
imp 19452 89
all 19453
imp 19454 89
imp 19455 1139
all 19456
all 19457
s 8428
* 19459 5
s 19460
= 1143 19461
imp 19462 89
all 19463
imp 19464 89
* 1 19461
+ 19466 394
= 17 19467
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
imp 19465 19472
imp 19473 89
imp 19474 89
imp 19458 19475
imp 19476 89
imp 19477 89
imp 763 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 1252
imp 19487 89
imp 19488 89
imp 19451 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19450 19503
imp 19504 89
imp 19446 19505
imp 19506 89
imp 19507 18927
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 1356
imp 19516 89
imp 19517 89
imp 499 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19439 19526
all 19527
imp 19528 89
imp 19435 19529
imp 19530 89
imp 19531 89
imp 1098 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
= 592 19422
imp 19541 89
all 19542
imp 19543 89
+ 19427 142
= 17 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 19544 19550
imp 19551 89
imp 19439 18946
all 19553
imp 19554 89
imp 19552 19555
imp 19556 89
imp 19557 89
imp 1098 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
= 7 1668
imp 19567 89
all 19568
imp 19569 89
imp 19570 18946
all 19571
imp 19572 89
imp 18492 19573
imp 19574 89
imp 19575 89
imp 1098 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
+ 5 5523
= 17 19585
imp 19584 19586
imp 19566 19587
imp 19540 19588
all 19589
all 19590
s 2775
+ 19592 1
= 19593 394
imp 19594 89
all 19595
imp 19596 89
imp 19597 1109
= 1111 2775
imp 19599 89
all 19600
imp 19601 89
= 1116 7863
s 8656
= 184 19604
imp 19605 89
all 19606
imp 19607 89
imp 19608 1139
all 19609
all 19610
s 8664
* 19612 5
s 19613
= 1143 19614
imp 19615 89
all 19616
imp 19617 89
* 1 19614
+ 19619 394
= 17 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 19618 19625
imp 19626 89
imp 19627 89
imp 19611 19628
imp 19629 89
imp 19630 89
imp 763 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 19639 1252
imp 19640 89
imp 19641 89
imp 19603 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19602 19656
imp 19657 89
imp 19598 19658
imp 19659 89
* 5 7855
s 19661
+ 19662 1
= 19663 774
imp 19664 89
all 19665
imp 19666 89
+ 779 19661
= 142 19668
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 19667 19673
imp 19674 89
imp 355 19675
imp 1277 19676
all 19677
all 19678
imp 19679 1313
imp 19680 89
imp 19681 89
imp 763 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 1326
imp 19691 89
imp 19692 89
imp 19660 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
imp 19701 1356
imp 19702 89
imp 19703 89
imp 499 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 3803 19712
all 19713
imp 19714 89
imp 3799 19715
imp 19716 89
imp 19717 89
imp 1098 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 8712 19693
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 1356
imp 19735 89
imp 19736 89
imp 499 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 3803 19745
all 19746
imp 19747 89
imp 3917 19748
imp 19749 89
imp 19750 89
imp 1098 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
imp 2929 19745
all 19760
imp 19761 89
imp 1231 19762
imp 19763 89
imp 19764 89
imp 1098 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
+ 5 6499
= 17 19774
imp 19773 19775
imp 19759 19776
imp 19726 19777
all 19778
all 19779
all 19780
s 2523
+ 19782 1
= 19783 394
imp 19784 89
all 19785
imp 19786 89
imp 19787 1109
= 1111 2523
imp 19789 89
all 19790
imp 19791 89
= 1116 3816
s 9513
= 184 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 1139
all 19799
all 19800
s 9521
* 19802 5
s 19803
= 1143 19804
imp 19805 89
all 19806
imp 19807 89
* 1 19804
+ 19809 394
= 17 19810
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 19808 19815
imp 19816 89
imp 19817 89
imp 19801 19818
imp 19819 89
imp 19820 89
imp 763 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19829 1252
imp 19830 89
imp 19831 89
imp 19793 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19792 19846
imp 19847 89
imp 19788 19848
imp 19849 89
imp 19850 3031
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 19858 1356
imp 19859 89
imp 19860 89
imp 499 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 3803 19869
all 19870
imp 19871 89
imp 3799 19872
imp 19873 89
imp 19874 89
imp 1098 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 9569 3031
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
imp 19891 1356
imp 19892 89
imp 19893 89
imp 499 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 3803 19902
all 19903
imp 19904 89
imp 3917 19905
imp 19906 89
imp 19907 89
imp 1098 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 2929 19902
all 19917
imp 19918 89
imp 1231 19919
imp 19920 89
imp 19921 89
imp 1098 19922
imp 19923 89
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 19930 3774
imp 19916 19931
imp 19883 19932
all 19933
all 19934
all 19935
all 19936
spec 3950 394 5258
spec 19937 542 19938
spec 19781 593 19939
spec 19591 142 19940
spec 19419 17 19941
spec 19267 127 19942
mp 19117 19943 5258
mp 19072 19944 5258
mp 18842 19945 5258
subst 8950 18690 18689 19038 19946
subst 4759 142 18689 19947 9163
imp 1392 8898
all 19949
all 19950
imp 19951 12341
imp 19952 89
imp 19953 89
imp 763 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 1554 8968
all 19963
all 19964
imp 19965 7557
imp 19966 89
imp 19967 89
imp 763 19968
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
* 127 1973
s 19977
+ 19978 1
= 19979 2379
imp 19980 89
all 19981
imp 19982 89
+ 2384 19977
= 17 19984
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
imp 19983 19989
imp 19990 89
imp 19991 89
imp 18677 19992
imp 19993 89
imp 19994 89
imp 763 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
all 20001
imp 20002 89
imp 19976 20003
imp 713 9012
all 20005
all 20006
imp 20007 1006
imp 20008 89
imp 20009 89
imp 763 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 768 9012
all 20019
all 20020
* 127 1182
s 20022
+ 20023 1
= 20024 794
imp 20025 89
all 20026
imp 20027 89
+ 799 20022
= 17 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20028 20034
imp 20035 89
imp 20036 89
imp 20021 20037
imp 20038 89
imp 20039 89
imp 763 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 20018 20048
all 20049
spec 1047 764 5258
spec 20050 394 20051
spec 20004 127 20052
imp 18864 19976
spec 20054 127 5258
mp 18842 20055 5258
mp 19962 20053 20056
subst 18688 18689 142 19948 20057
intro 20058
mp 18346 5258 9957
intro 20060
dne 20061
mp 3189 20059 20062
intro 20063
mp 18345 5258 5258
intro 20065
intro 20066
mp 18346 5258 20067
intro 20068
dne 20069
mp 18345 20064 20070
intro 20071
mp 18347 5258 5258
intro 20073
intro 20074
mp 18349 5258 20075
intro 20076
dne 20077
mp 18347 20072 20078
intro 20079
mp 18264 5258 5258
intro 20081
intro 20082
mp 18349 5258 20083
intro 20084
dne 20085
mp 18264 20080 20086
intro 20087
mp 18350 20088 5258
mp 18674 5258 20089
intro 20090
gen 20091
mp 18352 5258 20092
intro 20093
dne 20094
mp 18647 5258 20095
intro 20096
gen 20097
mp 18355 18616 20098
intro 20099
dne 20100
mp 18219 5258 20101
intro 20102
gen 20103
mp 18124 18200 20104
intro 20105
dne 20106
mp 18088 5258 20107
intro 20108
gen 20109
mp 17985 18061 20110
intro 20111
dne 20112
intro 20113
gen 20114
intro 20115
gen 20116
mp 17789 17950 20117
gen 20118
mp 4142 17671 20119
intro 20120
imp 11343 206
imp 2641 20122
imp 11376 206
imp 11349 20124
all 20125
spec 2216 394 5258
spec 20126 127 20127
spec 20123 5 20128
mp 3977 20129 5258
mp 4028 20130 5258
subst 10109 5 0 20131 10174
subst 10017 48 0 13965 20132
subst 15427 59 0 20133 5258
intro 20134
mp 1325 20135 11409
intro 20136
mp 4058 20137 11417
intro 20138
mp 4060 20139 11425
intro 20140
mp 4028 20141 11433
intro 20142
mp 4063 20143 5258
mp 3494 5258 20144
intro 20145
gen 20146
mp 4065 5258 20147
intro 20148
dne 20149
mp 1109 5258 20150
intro 20151
gen 20152
mp 4068 5258 20153
intro 20154
dne 20155
intro 20156
intro 20157
gen 20158
gen 20159
gen 20160
gen 20161
mp 4075 20121 20162
intro 20163
imp 18076 2733
imp 20165 89
imp 20166 89
imp 1098 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 3552 2733
imp 20176 89
imp 20177 89
imp 1098 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 20186 119
imp 20175 20187
all 20188
all 20189
imp 3966 20190
all 20191
imp 1102 2875
all 20193
imp 20194 89
imp 1777 20195
imp 20196 89
imp 20197 89
imp 1098 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 1836 20195
imp 20207 89
imp 20208 89
imp 1098 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 119
imp 20206 20218
all 20219
all 20220
ind 3966
imp 1102 2623
all 20223
imp 20224 89
imp 1836 20225
imp 20226 89
imp 20227 89
imp 1098 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 206
imp 2998 3356
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 1356
imp 20246 89
imp 20247 89
imp 499 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 1102 20256
all 20257
imp 20258 89
imp 1836 20259
imp 20260 89
imp 20261 89
imp 1098 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
all 20268
imp 20269 89
imp 20270 206
all 20271
spec 3392 127 5258
spec 20272 17 20273
spec 20237 1 20274
mp 20217 20275 5258
subst 4655 1 0 20276 5577
spec 20237 5 20274
mp 20206 20278 5258
subst 4449 0 1 20277 20279
intro 20280
intro 20281
gen 20282
gen 20283
mp 20221 20222 20284
imp 9404 8007
all 20286
imp 20287 89
imp 1438 20288
imp 20289 89
imp 20290 89
imp 1098 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
all 20297
imp 20298 89
= 1104 549
imp 20300 89
all 20301
imp 20302 89
imp 20303 1109
= 5452 968
imp 20305 89
all 20306
imp 20307 89
= 10119 1117
imp 10144 1249
imp 20310 89
imp 20311 89
imp 1172 20312
imp 20313 89
imp 20314 89
imp 20309 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20308 20329
imp 20330 89
imp 20304 20331
imp 20332 89
imp 1554 1293
all 20334
all 20335
imp 20336 7557
imp 20337 89
imp 20338 89
imp 763 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 20347 1326
imp 20348 89
imp 20349 89
imp 20333 20350
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
= 127 8
imp 20359 89
imp 20358 20360
imp 20361 89
imp 20362 89
imp 20299 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
= 695 3786
imp 20371 89
all 20372
imp 20373 89
+ 3791 127
= 17 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20374 20380
imp 20381 89
imp 20382 3920
imp 20383 89
imp 20384 89
imp 1098 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 9408 8270
all 20394
imp 20395 89
imp 1596 20396
imp 20397 89
imp 20398 89
imp 1098 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
all 20405
imp 20406 89
= 3257 720
imp 20408 89
all 20409
imp 20410 89
imp 20411 1109
= 5512 1388
imp 20413 89
all 20414
imp 20415 89
= 12277 1173
imp 12302 1249
imp 20418 89
imp 20419 89
imp 3302 20420
imp 20421 89
imp 20422 89
imp 20417 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 20416 20437
imp 20438 89
imp 20412 20439
imp 20440 89
imp 1969 3339
all 20442
all 20443
imp 20444 8938
imp 20445 89
imp 20446 89
imp 763 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
imp 20455 1326
imp 20456 89
imp 20457 89
imp 20441 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20466 3190
imp 20467 89
imp 20468 89
imp 20407 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20393 20477
spec 8611 17 8800
spec 20478 5 20479
mp 20175 20480 5258
imp 7955 8528
all 20482
imp 20483 89
imp 2264 20484
imp 20485 89
imp 20486 89
imp 1098 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
= 2756 968
imp 20496 89
all 20497
imp 20498 89
imp 20499 1109
= 8027 1181
imp 20501 89
all 20502
imp 20503 89
= 8032 1660
imp 2802 8060
imp 20506 89
imp 20507 89
imp 20505 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20504 20522
imp 20523 89
imp 20500 20524
imp 20525 89
imp 1177 2839
all 20527
all 20528
imp 20529 8097
imp 20530 89
imp 20531 89
imp 763 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 20540 1326
imp 20541 89
imp 20542 89
imp 20526 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
= 142 8
imp 20552 89
imp 20551 20553
imp 20554 89
imp 20555 89
imp 20495 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
= 1143 7793
imp 20564 89
all 20565
imp 20566 89
+ 7798 394
= 17 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20567 20573
imp 20574 89
imp 20575 10624
imp 20576 89
imp 20577 89
imp 1098 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
imp 8133 8270
all 20587
imp 20588 89
imp 3702 20589
imp 20590 89
imp 20591 89
imp 1098 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 8151 9460
all 20601
imp 20602 89
imp 1988 20603
imp 20604 89
imp 20605 89
imp 1098 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
= 2503 1388
imp 20615 89
all 20616
imp 20617 89
imp 20618 1109
= 8290 1117
imp 20620 89
all 20621
imp 20622 89
= 8295 1144
imp 2550 8323
imp 20625 89
imp 20626 89
imp 20624 20627
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20623 20641
imp 20642 89
imp 20619 20643
imp 20644 89
imp 1664 2587
all 20646
all 20647
imp 20648 8360
imp 20649 89
imp 20650 89
imp 763 20651
imp 20652 89
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20659 1326
imp 20660 89
imp 20661 89
imp 20645 20662
imp 20663 89
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 20670 3190
imp 20671 89
imp 20672 89
imp 20614 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20600 20681
imp 9569 18927
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 1356
imp 20691 89
imp 20692 89
imp 499 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 2929 20701
all 20702
imp 20703 89
imp 2925 20704
imp 20705 89
imp 20706 89
imp 1098 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
= 2930 542
imp 20716 89
all 20717
imp 20718 89
imp 20719 1109
= 1618 1173
imp 20721 89
all 20722
imp 20723 89
= 1623 2940
imp 2977 3113
imp 20726 89
imp 20727 89
imp 20725 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20724 20742
imp 20743 89
imp 20720 20744
imp 20745 89
imp 1392 3014
all 20747
all 20748
imp 20749 3166
imp 20750 89
imp 20751 89
imp 763 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 1326
imp 20761 89
imp 20762 89
imp 20746 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 3190
imp 20772 89
imp 20773 89
imp 20715 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 9391 20782
all 20783
imp 8712 2856
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 20792 1356
imp 20793 89
imp 20794 89
imp 499 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 2899 20803
all 20804
imp 20805 89
imp 807 20806
imp 20807 89
imp 20808 89
imp 1098 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
+ 2950 1
= 20818 394
imp 20819 89
all 20820
imp 20821 89
imp 20822 1109
= 1111 2767
imp 20824 89
all 20825
imp 20826 89
= 1116 7855
v n27
= 184 20829
imp 20830 89
all 20831
imp 20832 89
imp 20833 1139
all 20834
all 20835
* 19604 5
s 20837
= 1143 20838
imp 20839 89
all 20840
imp 20841 89
* 1 20838
+ 20843 394
= 17 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20842 20849
imp 20850 89
imp 20851 89
imp 20836 20852
imp 20853 89
imp 20854 89
imp 763 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 20863 1252
imp 20864 89
imp 20865 89
imp 20828 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20827 20880
imp 20881 89
imp 20823 20882
imp 20883 89
imp 20884 3031
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 1356
imp 20893 89
imp 20894 89
imp 499 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 2929 20903
all 20904
imp 20905 89
imp 2925 20906
imp 20907 89
imp 20908 89
imp 1098 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
= 7844 542
imp 20918 89
all 20919
imp 20920 89
imp 20921 1109
= 1618 1660
imp 20923 89
all 20924
imp 20925 89
= 1623 1119
imp 7890 3113
imp 20928 89
imp 20929 89
imp 20927 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20926 20944
imp 20945 89
imp 20922 20946
imp 20947 89
imp 20948 3180
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 3190
imp 20957 89
imp 20958 89
imp 20917 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 20817 20967
all 20968
all 20969
spec 3205 542 5258
spec 20970 394 20971
spec 20784 142 20972
spec 20682 17 20973
mp 20586 20974 5258
= 142 127
= 394 142
= 542 1
subst 4759 142 8 5258 9163
= 6536 18
imp 9677 20484
imp 20981 89
imp 20982 89
imp 1098 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
= 1611 1975
imp 20992 89
all 20993
imp 20994 89
+ 1980 549
= 17 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 20995 21001
imp 21002 89
imp 21003 20603
imp 21004 89
imp 21005 89
imp 1098 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 8937 20603
imp 21015 89
imp 21016 89
imp 1098 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 10016
imp 21014 21026
= 7 1117
imp 21028 89
all 21029
imp 21030 89
imp 21031 20701
all 21032
imp 21033 89
imp 1197 21034
imp 21035 89
imp 21036 89
imp 1098 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 8096 21034
imp 21046 89
imp 21047 89
imp 1098 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 119
imp 21045 21057
all 21058
spec 21059 127 5258
spec 21027 5 21060
mp 20991 21061 5258
mp 20495 21062 5258
subst 4890 127 5 21063 11393
= 25 18
imp 20540 3716
imp 21066 89
imp 21067 89
imp 20526 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
all 21074
= 2930 1181
imp 21076 89
all 21077
imp 21078 89
imp 21079 1109
= 9722 1173
imp 21081 89
all 21082
imp 21083 89
= 9727 2940
imp 2977 9755
imp 21086 89
imp 21087 89
imp 21085 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21084 21102
imp 21103 89
imp 21080 21104
imp 21105 89
imp 1628 3014
all 21107
all 21108
imp 21109 9792
imp 21110 89
imp 21111 89
imp 763 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
imp 21120 3716
imp 21121 89
imp 21122 89
imp 21106 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
imp 21128 89
all 21129
= 394 127
= 542 142
= 4437 1
= 4579 1
subst 4759 142 59 5258 9163
= 4579 70
imp 21109 1648
imp 21137 89
imp 21138 89
imp 763 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 3079 7971
all 21148
all 21149
= 3580 3085
imp 21151 89
all 21152
imp 21153 89
+ 3090 542
= 17 21155
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 21154 21160
imp 21161 89
imp 21162 89
imp 21150 21163
imp 21164 89
imp 21165 89
imp 763 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 21150 9893
imp 21175 89
imp 21176 89
imp 763 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
imp 21185 15427
imp 21174 21186
imp 1123 8234
all 21188
all 21189
imp 21190 8046
imp 21191 89
imp 21192 89
imp 763 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
= 695 1147
imp 21202 89
all 21203
imp 21204 89
+ 1152 127
= 17 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 21205 21211
imp 21212 89
imp 21213 89
imp 21190 21214
imp 21215 89
imp 21216 89
imp 763 21217
imp 21218 89
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
all 21223
imp 21224 89
imp 21225 119
imp 21201 21226
all 21227
imp 823 8492
all 21229
all 21230
imp 21231 1900
imp 21232 89
imp 21233 89
imp 763 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
imp 21231 858
imp 21243 89
imp 21244 89
imp 763 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
all 21251
imp 21252 89
imp 21253 119
imp 21242 21254
all 21255
all 21256
spec 3255 1181 5258
spec 21257 1388 21258
spec 21228 17 21259
spec 21187 1 21260
mp 21147 21261 5258
mp 21120 21262 5258
subst 21136 17 1 21263 14444
subst 21134 59 142 21135 21264
= 4437 870
imp 21079 4486
imp 9752 12247
imp 21268 89
imp 21269 89
imp 2977 21270
imp 21271 89
imp 21272 89
imp 21085 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21084 21287
imp 21288 89
imp 21267 21289
imp 21290 89
= 7844 1117
imp 21292 89
all 21293
imp 21294 89
imp 21295 1616
= 9823 1660
imp 21297 89
all 21298
imp 21299 89
= 9828 1119
imp 7890 12527
imp 21302 89
imp 21303 89
imp 21301 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21300 21318
imp 21319 89
imp 21296 21320
imp 21321 89
imp 21295 206
imp 9853 2074
imp 21324 89
imp 21325 89
imp 7890 21326
imp 21327 89
imp 21328 89
imp 21301 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21300 21343
imp 21344 89
imp 21323 21345
imp 21346 89
imp 21347 10016
imp 21322 21348
= 8152 1173
imp 21350 89
all 21351
imp 21352 89
imp 21353 1109
+ 1173 1
= 21355 1144
imp 21356 89
all 21357
imp 21358 89
+ 2940 127
= 21360 2522
= 592 2952
imp 21362 89
all 21363
imp 21364 89
+ 2957 142
= 17 21366
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 21365 21371
imp 21372 89
imp 21373 89
imp 2949 21374
imp 21375 89
imp 21376 89
imp 763 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21385 1249
imp 21386 89
imp 21387 89
imp 8197 21388
imp 21389 89
imp 21390 89
imp 21361 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 21359 21405
imp 21406 89
imp 21354 21407
imp 21408 89
imp 21353 206
imp 21385 2074
imp 21411 89
imp 21412 89
imp 8197 21413
imp 21414 89
imp 21415 89
imp 21361 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21359 21430
imp 21431 89
imp 21410 21432
imp 21433 89
imp 21434 119
imp 21409 21435
all 21436
= 8409 127
imp 21438 89
all 21439
imp 21440 89
imp 21441 1109
= 128 2940
imp 21443 89
all 21444
imp 21445 89
= 2227 2767
imp 8455 2279
imp 21448 89
imp 21449 89
imp 21447 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21446 21464
imp 21465 89
imp 21442 21466
imp 21467 89
imp 21441 206
imp 8455 2304
imp 21470 89
imp 21471 89
imp 21447 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
imp 21446 21486
imp 21487 89
imp 21469 21488
imp 21489 89
imp 21490 119
imp 21468 21491
all 21492
all 21493
spec 2330 1117 5258
spec 21494 1388 21495
spec 21437 127 21496
spec 21349 5 21497
mp 21291 21498 5258
mp 21106 21499 5258
refl 378
law 21501
subst 21266 127 5 21500 21502
subst 21133 6283 142 21265 21503
subst 15777 378 142 21504 5258
intro 21505
mp 3715 5258 5258
intro 21507
intro 21508
mp 21121 5258 21509
intro 21510
dne 21511
mp 3715 21506 21512
intro 21513
mp 21120 5258 5258
intro 21515
intro 21516
mp 21121 5258 21517
intro 21518
dne 21519
mp 21120 21514 21520
intro 21521
mp 21122 5258 5258
intro 21523
intro 21524
mp 21124 5258 21525
intro 21526
dne 21527
mp 21122 21522 21528
intro 21529
mp 21106 5258 5258
intro 21531
intro 21532
mp 21124 5258 21533
intro 21534
dne 21535
mp 21106 21530 21536
intro 21537
mp 21125 21538 5258
mp 21132 5258 21539
intro 21540
gen 21541
mp 21127 5258 21542
intro 21543
dne 21544
mp 21131 5258 21545
intro 21546
gen 21547
mp 21130 5258 21548
intro 21549
dne 21550
intro 21551
mp 21066 5258 21509
intro 21553
dne 21554
mp 3715 21552 21555
intro 21556
mp 20540 5258 5258
intro 21558
intro 21559
mp 21066 5258 21560
intro 21561
dne 21562
mp 20540 21557 21563
intro 21564
mp 21067 5258 5258
intro 21566
intro 21567
mp 21069 5258 21568
intro 21569
dne 21570
mp 21067 21565 21571
intro 21572
mp 20526 5258 5258
intro 21574
intro 21575
mp 21069 5258 21576
intro 21577
dne 21578
mp 20526 21573 21579
intro 21580
mp 21070 21581 5258
mp 15640 5258 21582
intro 21583
gen 21584
mp 21072 5258 21585
intro 21586
dne 21587
mp 4448 5258 21588
intro 21589
gen 21590
mp 21075 5258 21591
intro 21592
dne 21593
subst 4264 17 1 21594 9166
subst 21065 1 17 21595 6929
subst 20980 5 127 21064 21596
subst 16786 8 142 20979 21597
subst 20978 4144 142 21598 5258
intro 21599
mp 20552 5258 5258
intro 21601
intro 21602
mp 20554 5258 21603
intro 21604
dne 21605
mp 20552 21600 21606
intro 21607
mp 20551 5258 5258
intro 21609
intro 21610
mp 20554 5258 21611
intro 21612
dne 21613
mp 20551 21608 21614
intro 21615
mp 20555 5258 5258
intro 21617
intro 21618
mp 20557 5258 21619
intro 21620
dne 21621
mp 20555 21616 21622
intro 21623
mp 20495 5258 5258
intro 21625
intro 21626
mp 20557 5258 21627
intro 21628
dne 21629
mp 20495 21624 21630
intro 21631
mp 20558 21632 5258
mp 20977 5258 21633
intro 21634
gen 21635
mp 20560 5258 21636
intro 21637
dne 21638
mp 20976 5258 21639
intro 21640
gen 21641
mp 20563 20975 21642
intro 21643
dne 21644
intro 21645
mp 20359 5258 5258
intro 21647
intro 21648
mp 20361 5258 21649
intro 21650
dne 21651
mp 20359 21646 21652
intro 21653
mp 20358 5258 5258
intro 21655
intro 21656
mp 20361 5258 21657
intro 21658
dne 21659
mp 20358 21654 21660
intro 21661
mp 20362 5258 5258
intro 21663
intro 21664
mp 20364 5258 21665
intro 21666
dne 21667
mp 20362 21662 21668
intro 21669
mp 20299 5258 5258
intro 21671
intro 21672
mp 20364 5258 21673
intro 21674
dne 21675
mp 20299 21670 21676
intro 21677
mp 20365 21678 5258
mp 10015 5258 21679
intro 21680
gen 21681
mp 20367 5258 21682
intro 21683
dne 21684
mp 37 5258 21685
intro 21686
gen 21687
mp 20370 20481 21688
intro 21689
dne 21690
intro 21691
intro 21692
gen 21693
gen 21694
intro 21695
gen 21696
mp 20192 20285 21697
gen 21698
gen 21699
mp 3969 20164 21700
intro 21701
= 1143 18091
imp 21703 89
all 21704
imp 21705 89
+ 18096 394
= 17 21707
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
imp 21706 21712
imp 21713 89
imp 18108 3891
all 21715
imp 21716 89
imp 21714 21717
imp 21718 89
imp 21719 89
imp 1098 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
all 21726
imp 21727 89
= 592 18091
imp 21729 89
all 21730
imp 21731 89
+ 18096 142
= 17 21733
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
imp 21732 21738
imp 21739 89
imp 18108 3050
all 21741
imp 21742 89
imp 21740 21743
imp 21744 89
imp 21745 89
imp 1098 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 20393 3774
imp 21754 21755
imp 21728 21756
all 21757
all 21758
all 21759
imp 3948 21760
all 21761
= 1143 3458
imp 21763 89
all 21764
imp 21765 89
+ 3463 394
= 17 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 21766 21772
imp 21773 89
+ 3629 1
= 21775 394
imp 21776 89
all 21777
imp 21778 89
imp 21779 1109
= 1111 1668
imp 21781 89
all 21782
imp 21783 89
= 1116 1145
= 184 7863
imp 21786 89
all 21787
imp 21788 89
imp 21789 1139
all 21790
all 21791
* 19782 5
s 21793
= 1143 21794
imp 21795 89
all 21796
imp 21797 89
* 1 21794
+ 21799 394
= 17 21800
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 21798 21805
imp 21806 89
imp 21807 89
imp 21792 21808
imp 21809 89
imp 21810 89
imp 763 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 1252
imp 21820 89
imp 21821 89
imp 21785 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21784 21836
imp 21837 89
imp 21780 21838
imp 21839 89
imp 21840 2604
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21848 1356
imp 21849 89
imp 21850 89
imp 499 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 3475 21859
all 21860
imp 21861 89
imp 21774 21862
imp 21863 89
imp 21864 89
imp 1098 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
= 592 3458
imp 21874 89
all 21875
imp 21876 89
+ 3463 142
= 17 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 21877 21883
imp 21884 89
imp 3475 2623
all 21886
imp 21887 89
imp 21885 21888
imp 21889 89
imp 21890 89
imp 1098 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
+ 5 268
= 17 21900
imp 20236 21901
imp 21899 21902
imp 21873 21903
all 21904
all 21905
all 21906
ind 3948
+ 51 15180
* 142 0
+ 51 21910
= 21911 1
+ 5 15180
+ 17 21910
= 21914 4347
imp 1102 3050
all 21916
imp 21917 89
imp 1836 21918
imp 21919 89
imp 21920 89
imp 1098 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 206
imp 7911 3356
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 1356
imp 21939 89
imp 21940 89
imp 499 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
imp 1102 21949
all 21950
imp 21951 89
imp 1836 21952
imp 21953 89
imp 21954 89
imp 1098 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 21963 206
all 21964
spec 3392 142 5258
spec 21965 127 21966
spec 21930 1 21967
mp 20236 21968 5258
subst 4655 1 0 21969 5577
refl 21913
law 21971
subst 21915 0 1 21970 21972
+ 1 21910
= 21911 21974
imp 3475 3050
all 21976
imp 21977 89
imp 3471 21978
imp 21979 89
imp 21980 89
imp 1098 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 1849
imp 3475 21949
all 21991
imp 21992 89
imp 3471 21993
imp 21994 89
imp 21995 89
imp 1098 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 22004 1849
all 22005
spec 3492 142 5258
spec 22006 127 22007
spec 21990 5 22008
mp 21899 22009 5258
subst 4283 5 51 22010 5799
refl 21909
law 22012
subst 21975 51 5 22011 22013
subst 21912 21913 21900 21973 22014
= 1 21911
= 21911 246
mul0 127
law 22018
subst 22017 15180 0 22019 22013
subst 21912 10941 51 10943 22020
subst 22016 21909 51 22021 22013
subst 5786 21909 21900 22015 22022
imp 3475 3891
all 22024
imp 22025 89
imp 3471 22026
imp 22027 89
imp 22028 89
imp 1098 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22037 1849
imp 19204 3356
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
imp 22046 1356
imp 22047 89
imp 22048 89
imp 499 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
imp 3475 22057
all 22058
imp 22059 89
imp 3471 22060
imp 22061 89
imp 22062 89
imp 1098 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 1849
all 22072
spec 3492 591 5258
spec 22073 127 22074
spec 22038 17 22075
mp 21873 22076 5258
subst 15427 51 21900 22023 22077
intro 22078
intro 22079
intro 22080
gen 22081
gen 22082
gen 22083
mp 21907 21908 22084
imp 19354 8251
imp 22086 89
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 22093 1356
imp 22094 89
imp 22095 89
imp 499 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 8133 22104
all 22105
imp 22106 89
imp 18231 22107
imp 22108 89
imp 22109 89
imp 1098 22110
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
+ 2043 1
= 22119 1396
imp 22120 89
all 22121
imp 22122 89
imp 22123 1109
= 3065 1973
imp 22125 89
all 22126
imp 22127 89
= 18270 1632
= 184 2523
imp 22130 89
all 22131
imp 22132 89
imp 22133 1139
all 22134
all 22135
* 19440 5
s 22137
= 1143 22138
imp 22139 89
all 22140
imp 22141 89
* 1 22138
+ 22143 394
= 17 22144
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 22142 22149
imp 22150 89
imp 22151 89
imp 22136 22152
imp 22153 89
imp 22154 89
imp 763 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 22163 18298
imp 22164 89
imp 22165 89
imp 22129 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
imp 22128 22180
imp 22181 89
imp 22124 22182
imp 22183 89
imp 22184 18337
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
imp 22192 20553
imp 22193 89
imp 22194 89
imp 22118 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
imp 22200 89
all 22201
imp 19204 7988
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
imp 22210 1356
imp 22211 89
imp 22212 89
imp 499 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
imp 18375 22221
all 22222
imp 22223 89
imp 18371 22224
imp 22225 89
imp 22226 89
imp 1098 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 19507 8509
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 22243 1356
imp 22244 89
imp 22245 89
imp 499 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 9062 22254
all 22255
imp 22256 89
imp 2392 22257
imp 22258 89
imp 22259 89
imp 1098 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
+ 2114 1
= 22269 1103
imp 22270 89
all 22271
imp 22272 89
imp 22273 1109
= 1104 1182
imp 22275 89
all 22276
imp 22277 89
= 18428 3083
= 184 2950
imp 22280 89
all 22281
imp 22282 89
imp 22283 1139
all 22284
all 22285
* 19592 5
s 22287
= 1143 22288
imp 22289 89
all 22290
imp 22291 89
* 1 22288
+ 22293 394
= 17 22294
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
imp 22292 22299
imp 22300 89
imp 22301 89
imp 22286 22302
imp 22303 89
imp 22304 89
imp 763 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
imp 22313 18456
imp 22314 89
imp 22315 89
imp 22279 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22278 22330
imp 22331 89
imp 22274 22332
imp 22333 89
imp 22334 18507
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 3190
imp 22343 89
imp 22344 89
imp 22268 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
imp 22235 22353
imp 2899 22104
all 22355
imp 22356 89
imp 807 22357
imp 22358 89
imp 22359 89
imp 1098 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 19660 9441
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 22376 1356
imp 22377 89
imp 22378 89
imp 499 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 2929 22387
all 22388
imp 22389 89
imp 2925 22390
imp 22391 89
imp 22392 89
imp 1098 22393
imp 22394 89
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
= 21775 542
imp 22402 89
all 22403
imp 22404 89
imp 22405 1109
= 1618 1668
imp 22407 89
all 22408
imp 22409 89
= 1623 1145
imp 21819 3113
imp 22412 89
imp 22413 89
imp 22411 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 22410 22428
imp 22429 89
imp 22406 22430
imp 22431 89
imp 22432 18591
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
imp 22440 3190
imp 22441 89
imp 22442 89
imp 22401 22443
imp 22444 89
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 22368 22451
all 22452
imp 19507 2856
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 22461 1356
imp 22462 89
imp 22463 89
imp 499 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
imp 2899 22472
all 22473
imp 22474 89
imp 807 22475
imp 22476 89
imp 22477 89
imp 1098 22478
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 2929 19869
all 22487
imp 22488 89
imp 2925 22489
imp 22490 89
imp 22491 89
imp 1098 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
= 3805 542
imp 22501 89
all 22502
imp 22503 89
imp 22504 1109
= 1618 1632
imp 22506 89
all 22507
imp 22508 89
= 1623 3275
imp 3851 3113
imp 22511 89
imp 22512 89
imp 22510 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22509 22527
imp 22528 89
imp 22505 22529
imp 22530 89
imp 22531 3180
imp 22532 89
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
all 22537
imp 22538 89
imp 22539 3190
imp 22540 89
imp 22541 89
imp 22500 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 22547 89
all 22548
imp 22549 89
imp 22486 22550
all 22551
all 22552
spec 3205 593 5258
spec 22553 142 22554
spec 22453 313 22555
spec 22354 17 22556
mp 21728 22557 5258
= 127 4905
+ 127 7012
= 142 22560
imp 9092 9460
all 22562
imp 22563 89
imp 2058 22564
imp 22565 89
imp 22566 89
imp 1098 22567
imp 22568 89
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
= 2503 1973
imp 22576 89
all 22577
imp 22578 89
imp 22579 1109
+ 1632 127
= 22581 1144
= 592 22138
imp 22583 89
all 22584
imp 22585 89
+ 22143 142
= 17 22587
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
imp 22586 22592
imp 22593 89
imp 22594 89
imp 22136 22595
imp 22596 89
imp 22597 89
imp 763 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22606 1249
imp 22607 89
imp 22608 89
imp 2550 22609
imp 22610 89
imp 22611 89
imp 22582 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 12518 22626
imp 22627 89
imp 22580 22628
imp 22629 89
imp 3625 2587
all 22631
all 22632
= 695 3631
imp 22634 89
all 22635
imp 22636 89
+ 3636 127
= 17 22638
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22637 22643
imp 22644 89
imp 22645 89
imp 22633 22646
imp 22647 89
imp 22648 89
imp 763 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 1326
imp 22658 89
imp 22659 89
imp 22630 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
= 394 8
imp 22669 89
imp 22668 22670
imp 22671 89
imp 22672 89
imp 22575 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
all 22679
= 3580 19041
imp 22681 89
all 22682
imp 22683 89
+ 19046 542
= 17 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22684 22690
imp 22691 89
imp 19058 8270
all 22693
imp 22694 89
imp 22692 22695
imp 22696 89
imp 22697 89
imp 1098 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
= 695 19120
imp 22707 89
all 22708
imp 22709 89
+ 19125 127
= 17 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 22710 22716
imp 22717 89
imp 19137 8528
all 22719
imp 22720 89
imp 22718 22721
imp 22722 89
imp 22723 89
imp 1098 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
= 592 2116
imp 22733 89
all 22734
imp 22735 89
+ 2121 142
= 17 22737
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 22736 22742
imp 22743 89
imp 19570 20701
all 22745
imp 22746 89
imp 22744 22747
imp 22748 89
imp 22749 89
imp 1098 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
= 2930 1182
imp 22759 89
all 22760
imp 22761 89
imp 22762 1109
= 2756 1173
imp 22764 89
all 22765
imp 22766 89
+ 3083 127
= 22768 2940
= 592 22288
imp 22770 89
all 22771
imp 22772 89
+ 22293 142
= 17 22774
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
imp 22773 22779
imp 22780 89
imp 22781 89
imp 22286 22782
imp 22783 89
imp 22784 89
imp 763 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
imp 22793 1249
imp 22794 89
imp 22795 89
imp 2977 22796
imp 22797 89
imp 22798 89
imp 22769 22799
imp 22800 89
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 22767 22813
imp 22814 89
imp 22763 22815
imp 22816 89
imp 10650 3014
all 22818
all 22819
= 695 10655
imp 22821 89
all 22822
imp 22823 89
+ 10660 127
= 17 22825
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
imp 22824 22830
imp 22831 89
imp 22832 89
imp 22820 22833
imp 22834 89
imp 22835 89
imp 763 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 1326
imp 22845 89
imp 22846 89
imp 22817 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
imp 22855 3190
imp 22856 89
imp 22857 89
imp 22758 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 22732 22866
imp 20884 19693
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
imp 22875 1356
imp 22876 89
imp 22877 89
imp 499 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
all 22884
imp 22885 89
imp 2929 22886
all 22887
imp 22888 89
imp 2925 22889
imp 22890 89
imp 22891 89
imp 1098 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 1392 7971
all 22901
all 22902
imp 22903 3166
imp 22904 89
imp 22905 89
imp 763 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 22914 1326
imp 22915 89
imp 22916 89
imp 20948 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 3190
imp 22926 89
imp 22927 89
imp 22900 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 9474 22936
all 22937
+ 7863 1
= 22939 394
imp 22940 89
all 22941
imp 22942 89
imp 22943 1109
= 1111 2514
imp 22945 89
all 22946
imp 22947 89
= 1116 8163
v n28
= 184 22950
imp 22951 89
all 22952
imp 22953 89
imp 22954 1139
all 22955
all 22956
* 19794 5
s 22958
= 1143 22959
imp 22960 89
all 22961
imp 22962 89
* 1 22959
+ 22964 394
= 17 22965
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
imp 22963 22970
imp 22971 89
imp 22972 89
imp 22957 22973
imp 22974 89
imp 22975 89
imp 763 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 1252
imp 22985 89
imp 22986 89
imp 22949 22987
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
imp 22948 23001
imp 23002 89
imp 22944 23003
imp 23004 89
imp 23005 3031
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 1356
imp 23014 89
imp 23015 89
imp 499 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 2929 23024
all 23025
imp 23026 89
imp 2925 23027
imp 23028 89
imp 23029 89
imp 1098 23030
imp 23031 89
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
= 8152 542
imp 23039 89
all 23040
imp 23041 89
imp 23042 1109
= 1618 1144
imp 23044 89
all 23045
imp 23046 89
= 1623 2522
imp 8197 3113
imp 23049 89
imp 23050 89
imp 23048 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23047 23065
imp 23066 89
imp 23043 23067
imp 23068 89
imp 23069 3180
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 3190
imp 23078 89
imp 23079 89
imp 23038 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 9602 23088
all 23089
all 23090
spec 3205 549 5258
spec 23091 542 23092
spec 22938 593 23093
spec 22867 127 23094
mp 22706 23095 5258
+ 142 7028
= 394 23097
* 720 142
+ 394 23099
= 542 23100
= 7 1173
imp 23102 89
all 23103
imp 23104 89
imp 23105 22886
all 23106
imp 23107 89
imp 1683 23108
imp 23109 89
imp 23110 89
imp 1098 23111
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
imp 21295 1109
imp 7890 9856
imp 23121 89
imp 23122 89
imp 21301 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 21300 23137
imp 23138 89
imp 23120 23139
imp 23140 89
imp 21185 1326
imp 23142 89
imp 23143 89
imp 23141 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
= 542 8
imp 23153 89
imp 23152 23154
imp 23155 89
imp 23156 89
imp 23119 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
= 1611 2045
imp 23165 89
all 23166
imp 23167 89
+ 2050 549
= 17 23169
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 23168 23174
imp 23175 89
imp 23176 22564
imp 23177 89
imp 23178 89
imp 1098 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 18492 22747
imp 23188 89
imp 23189 89
imp 1098 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
= 7 1660
imp 23199 89
all 23200
imp 23201 89
* 5 8163
s 23203
+ 23204 1
= 23205 774
imp 23206 89
all 23207
imp 23208 89
+ 779 23203
= 142 23210
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23209 23215
imp 23216 89
imp 355 23217
imp 1277 23218
all 23219
all 23220
imp 23221 1313
imp 23222 89
imp 23223 89
imp 763 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 1326
imp 23233 89
imp 23234 89
imp 23005 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 23243 1356
imp 23244 89
imp 23245 89
imp 499 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
all 23252
imp 23253 89
imp 23202 23254
all 23255
imp 23256 89
imp 10132 23257
imp 23258 89
imp 23259 89
imp 1098 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 21225 1326
imp 23269 89
imp 23270 89
imp 21409 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23279 3190
imp 23280 89
imp 23281 89
imp 23268 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23198 23290
imp 2899 22886
all 23292
imp 23293 89
imp 807 23294
imp 23295 89
imp 23296 89
imp 1098 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
+ 3816 1
= 23306 394
imp 23307 89
all 23308
imp 23309 89
imp 23310 1109
= 1111 2942
imp 23312 89
all 23313
imp 23314 89
= 1116 8420
v n29
= 184 23317
imp 23318 89
all 23319
imp 23320 89
imp 23321 1139
all 23322
all 23323
s 20829
* 23325 5
s 23326
= 1143 23327
imp 23328 89
all 23329
imp 23330 89
* 1 23327
+ 23332 394
= 17 23333
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
imp 23331 23338
imp 23339 89
imp 23340 89
imp 23324 23341
imp 23342 89
imp 23343 89
imp 763 23344
imp 23345 89
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
all 23350
imp 23351 89
imp 23352 1252
imp 23353 89
imp 23354 89
imp 23316 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23315 23369
imp 23370 89
imp 23311 23371
imp 23372 89
* 5 8420
s 23374
+ 23375 1
= 23376 774
imp 23377 89
all 23378
imp 23379 89
+ 779 23374
= 142 23381
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 23380 23386
imp 23387 89
imp 355 23388
imp 1277 23389
all 23390
all 23391
imp 23392 1313
imp 23393 89
imp 23394 89
imp 763 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 1326
imp 23404 89
imp 23405 89
imp 23373 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 23414 1356
imp 23415 89
imp 23416 89
imp 499 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 2929 23425
all 23426
imp 23427 89
imp 2925 23428
imp 23429 89
imp 23430 89
imp 1098 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
= 8409 542
imp 23440 89
all 23441
imp 23442 89
imp 23443 1109
= 1618 2940
imp 23445 89
all 23446
imp 23447 89
= 1623 2767
imp 8455 3113
imp 23450 89
imp 23451 89
imp 23449 23452
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 23448 23466
imp 23467 89
imp 23444 23468
imp 23469 89
imp 1392 8492
all 23471
all 23472
imp 23473 3166
imp 23474 89
imp 23475 89
imp 763 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 23484 1326
imp 23485 89
imp 23486 89
imp 23470 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 3190
imp 23496 89
imp 23497 89
imp 23439 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23305 23506
all 23507
imp 23005 2856
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 1356
imp 23517 89
imp 23518 89
imp 499 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 2899 23527
all 23528
imp 23529 89
imp 807 23530
imp 23531 89
imp 23532 89
imp 1098 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
+ 8428 1
= 23542 394
imp 23543 89
all 23544
imp 23545 89
imp 23546 1109
= 1111 7855
imp 23548 89
all 23549
imp 23550 89
= 1116 8656
v n30
= 184 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 1139
all 23558
all 23559
s 22950
* 23561 5
s 23562
= 1143 23563
imp 23564 89
all 23565
imp 23566 89
* 1 23563
+ 23568 394
= 17 23569
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
imp 23567 23574
imp 23575 89
imp 23576 89
imp 23560 23577
imp 23578 89
imp 23579 89
imp 763 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
imp 23588 1252
imp 23589 89
imp 23590 89
imp 23552 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23551 23605
imp 23606 89
imp 23547 23607
imp 23608 89
imp 23609 3031
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
all 23615
imp 23616 89
imp 23617 1356
imp 23618 89
imp 23619 89
imp 499 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 2929 23628
all 23629
imp 23630 89
imp 2925 23631
imp 23632 89
imp 23633 89
imp 1098 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
= 8645 542
imp 23643 89
all 23644
imp 23645 89
imp 23646 1109
= 1618 1119
imp 23648 89
all 23649
imp 23650 89
= 1623 2514
imp 8691 3113
imp 23653 89
imp 23654 89
imp 23652 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23651 23669
imp 23670 89
imp 23647 23671
imp 23672 89
imp 23673 3180
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 23681 3190
imp 23682 89
imp 23683 89
imp 23642 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 23541 23692
all 23693
all 23694
spec 3205 968 5258
spec 23695 720 23696
spec 23508 549 23697
spec 23291 142 23698
mp 23187 23699 5258
* 968 394
+ 542 23701
= 549 23702
* 1388 542
+ 549 23704
= 720 23705
= 968 1
= 12230 1
+ 9241 142
* 1181 17
+ 142 23710
+ 23711 394
= 23712 1
+ 9241 9242
+ 23711 9273
= 23715 1
* 1388 8
+ 4144 23717
* 1181 18
+ 1386 23719
= 23720 1
+ 549 23717
+ 720 23719
+ 720 9264
= 23723 23724
refl 542
law 23726
subst 5436 542 8 5258 23727
refl 23722
law 23729
subst 23725 8 542 23728 23730
+ 1 23719
= 23720 23732
subst 5496 549 4144 5258 9622
refl 23718
law 23735
subst 23733 4144 549 23734 23736
subst 23721 23722 23705 23731 23737
* 1 1388
+ 2669 4160
+ 23739 23740
= 1 23720
+ 23739 2669
+ 4160 23743
* 17 1181
+ 3135 23745
+ 7043 23746
= 23747 1
+ 2669 127
+ 23739 23749
+ 17 23750
+ 23745 142
+ 3135 23752
+ 127 23753
= 23754 1
+ 17 23749
+ 23739 23756
+ 127 23752
+ 3135 23758
+ 3135 1
= 23759 23760
+ 23745 1
+ 127 23762
+ 23745 128
= 23763 23764
spec 7060 2669 7061
spec 23765 127 23766
refl 23757
law 23768
subst 23761 23756 23740 23767 23769
+ 127 23760
+ 3135 128
= 23771 23772
spec 7060 23739 7061
spec 23773 23749 23774
subst 23755 23757 23741 23770 23775
+ 127 23743
+ 17 23777
+ 142 23746
+ 127 23779
= 23780 128
= 23779 1
+ 127 2669
+ 23739 23783
+ 142 23745
+ 3135 23785
= 23786 23760
spec 6560 2669 6561
refl 23784
law 23789
subst 23787 23783 23749 23788 23790
+ 142 23760
+ 3135 143
= 23792 23793
spec 13316 23739 13317
spec 23794 2669 23795
subst 23782 23784 23750 23791 23796
refl 23778
law 23798
subst 23781 23777 23750 23797 23799
spec 7094 23743 7099
subst 23748 23778 23751 23800 23801
subst 23748 23751 23741 23776 23802
+ 4160 23717
+ 7043 23719
= 23805 7092
= 23719 1
* 1388 13
* 1181 16596
= 23809 1
+ 6499 6497
+ 9262 23710
= 23812 1
+ 23739 6497
+ 3135 23710
= 23815 23760
* 1 1181
= 9264 23817
spec 66 1388 5258
spec 23818 5 23819
refl 23814
law 23821
subst 23816 6497 2669 23820 23822
+ 1 23710
= 23812 23824
spec 23818 1 23819
refl 23811
law 23827
subst 23825 6499 23739 23826 23828
subst 23813 23814 23743 23823 23829
* 1181 8
+ 9262 9264
= 23831 23832
* 1117 8
+ 9295 9297
= 23834 23835
all 23836
spec 74 1388 5258
spec 23837 1 23838
spec 23833 5 23839
subst 23810 23811 23743 23830 23840
= 23719 9264
refl 23717
law 23843
subst 23842 8 13 16618 23844
subst 23807 23808 23743 23841 23845
refl 23804
law 23847
subst 23806 23717 23743 23846 23848
subst 23733 4144 4160 16716 23736
subst 23721 23804 23744 23849 23850
subst 23721 23744 23741 23803 23851
subst 23742 23718 23741 23852 23736
+ 23739 17
+ 23749 23854
+ 3135 127
+ 23752 23856
= 23857 1
+ 23739 4160
+ 2669 23859
+ 23745 23760
+ 3135 23762
= 23861 23862
* 127 1117
+ 23864 8
+ 23864 1
+ 5 23866
= 23865 23867
all 23868
spec 34 2669 5258
spec 23869 23739 23870
spec 23863 4160 23871
+ 127 23854
+ 2669 23873
+ 142 23856
+ 23745 23875
= 23876 23762
= 23875 1
+ 23739 4144
+ 3135 1386
= 23880 23760
refl 23879
law 23882
subst 23881 4144 4160 16716 23883
spec 23794 17 23795
subst 23878 23879 23859 23884 23885
refl 23874
law 23887
subst 23877 23873 23859 23886 23888
+ 23752 1
+ 23745 143
= 23890 23891
+ 23864 5
+ 23893 1
= 23894 23865
all 23895
spec 23 2669 5258
spec 23896 127 23897
spec 23892 23854 23898
subst 23858 23874 23860 23889 23899
subst 23858 23860 23741 23872 23900
+ 23749 9242
+ 23752 9273
= 23903 23890
= 9273 1
+ 17 23739
spec 7636 23739 7637
= 9273 128
refl 9242
law 23909
subst 23908 6499 23739 23826 23910
subst 23905 23906 23854 23907 23911
refl 23902
law 23913
subst 23904 9242 23854 23912 23914
+ 1 9273
= 23715 23916
= 23711 1
= 23711 143
refl 9241
law 23920
subst 23919 6497 2669 23820 23921
subst 23918 23783 23749 23788 23922
refl 23714
law 23924
subst 23917 9241 23749 23923 23925
subst 23716 23902 23855 23915 23926
subst 23716 23855 23741 23901 23927
subst 23716 23741 23718 23853 23928
subst 23716 23718 23705 23738 23929
+ 23711 1
= 23712 23931
= 7844 1668
imp 23933 89
all 23934
imp 23935 89
imp 23936 1109
= 2503 1660
imp 23938 89
all 23939
imp 23940 89
+ 1145 127
= 23942 1119
= 592 21794
imp 23944 89
all 23945
imp 23946 89
+ 21799 142
= 17 23948
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
imp 23947 23953
imp 23954 89
imp 23955 89
imp 21792 23956
imp 23957 89
imp 23958 89
imp 763 23959
imp 23960 89
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
imp 23967 1249
imp 23968 89
imp 23969 89
imp 7890 23970
imp 23971 89
imp 23972 89
imp 23943 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
imp 23941 23987
imp 23988 89
imp 23937 23989
imp 23990 89
imp 3590 7971
all 23992
all 23993
= 695 3596
imp 23995 89
all 23996
imp 23997 89
+ 3601 127
= 17 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23998 24004
imp 24005 89
imp 24006 89
imp 23994 24007
imp 24008 89
imp 24009 89
imp 763 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 24018 3716
imp 24019 89
imp 24020 89
imp 23991 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
= 19138 1668
imp 24030 89
all 24031
imp 24032 89
imp 24033 1109
= 2503 3083
imp 24035 89
all 24036
imp 24037 89
= 23942 2775
imp 19183 23970
imp 24040 89
imp 24041 89
imp 24039 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24038 24056
imp 24057 89
imp 24034 24058
imp 24059 89
= 542 59
imp 24061 89
imp 24018 24062
imp 24063 89
imp 24064 89
imp 24060 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
= 19288 1632
imp 24074 89
all 24075
imp 24076 89
imp 24077 1109
= 2930 1145
imp 24079 89
all 24080
imp 24081 89
+ 3275 127
= 24083 2523
= 592 3826
imp 24085 89
all 24086
imp 24087 89
+ 3831 142
= 17 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 24088 24094
imp 24095 89
imp 24096 89
imp 3823 24097
imp 24098 89
imp 24099 89
imp 763 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
imp 24108 1249
imp 24109 89
imp 24110 89
imp 19333 24111
imp 24112 89
imp 24113 89
imp 24084 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 24082 24128
imp 24129 89
imp 24078 24130
imp 24131 89
imp 17686 8234
all 24133
all 24134
= 695 17692
imp 24136 89
all 24137
imp 24138 89
+ 17697 127
= 17 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24139 24145
imp 24146 89
imp 24147 89
imp 24135 24148
imp 24149 89
imp 24150 89
imp 763 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
= 549 59
imp 24160 89
imp 24159 24161
imp 24162 89
imp 24163 89
imp 24132 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
= 8152 1632
imp 24173 89
all 24174
imp 24175 89
imp 24176 1109
= 2930 1144
imp 24178 89
all 24179
imp 24180 89
= 24083 2522
imp 8197 24111
imp 24183 89
imp 24184 89
imp 24182 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24181 24199
imp 24200 89
imp 24177 24201
imp 24202 89
= 394 59
imp 24204 89
imp 24159 24205
imp 24206 89
imp 24207 89
imp 24203 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
+ 127 9264
= 394 24217
imp 23279 24218
imp 24216 24219
imp 24172 24220
= 19441 3083
imp 24222 89
all 24223
imp 24224 89
imp 24225 1109
= 7844 3275
imp 24227 89
all 24228
imp 24229 89
+ 2775 127
= 24231 2950
= 592 19158
imp 24233 89
all 24234
imp 24235 89
+ 19163 142
= 17 24237
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
imp 24236 24242
imp 24243 89
imp 24244 89
imp 19155 24245
imp 24246 89
imp 24247 89
imp 763 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 24256 1249
imp 24257 89
imp 24258 89
imp 19486 24259
imp 24260 89
imp 24261 89
imp 24232 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 24230 24276
imp 24277 89
imp 24226 24278
imp 24279 89
imp 22133 8492
all 24281
all 24282
= 695 22138
imp 24284 89
all 24285
imp 24286 89
+ 22143 127
= 17 24288
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 24287 24293
imp 24294 89
imp 24295 89
imp 24283 24296
imp 24297 89
imp 24298 89
imp 763 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
all 24305
imp 24306 89
= 720 59
imp 24308 89
imp 24307 24309
imp 24310 89
imp 24311 89
imp 24280 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
= 8409 3083
imp 24321 89
all 24322
imp 24323 89
imp 24324 1109
= 7844 2940
imp 24326 89
all 24327
imp 24328 89
= 24231 2767
imp 8455 24259
imp 24331 89
imp 24332 89
imp 24330 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24329 24347
imp 24348 89
imp 24325 24349
imp 24350 89
imp 24307 3760
imp 24352 89
imp 24353 89
imp 24351 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
= 8409 1660
imp 24363 89
all 24364
imp 24365 89
imp 24366 1109
+ 1660 1
= 24368 2940
imp 24369 89
all 24370
imp 24371 89
+ 1119 127
= 24373 2767
= 592 7865
imp 24375 89
all 24376
imp 24377 89
+ 7870 142
= 17 24379
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 24378 24384
imp 24385 89
imp 24386 89
imp 7862 24387
imp 24388 89
imp 24389 89
imp 763 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
imp 24398 1249
imp 24399 89
imp 24400 89
imp 8455 24401
imp 24402 89
imp 24403 89
imp 24374 24404
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24372 24418
imp 24419 89
imp 24367 24420
imp 24421 89
imp 3271 8492
all 24423
all 24424
= 695 3277
imp 24426 89
all 24427
imp 24428 89
+ 3282 127
= 17 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 24429 24435
imp 24436 89
imp 24437 89
imp 24425 24438
imp 24439 89
imp 24440 89
imp 763 24441
imp 24442 89
imp 24443 89
all 24444
imp 24445 89
imp 24446 89
all 24447
imp 24448 89
imp 24449 1326
imp 24450 89
imp 24451 89
imp 24422 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
+ 5 9297
= 542 24461
imp 24460 24462
imp 24362 24463
imp 24320 24464
all 24465
= 19593 1145
imp 24467 89
all 24468
imp 24469 89
imp 24470 1109
= 8152 2775
imp 24472 89
all 24473
imp 24474 89
+ 2523 127
= 24476 7863
= 592 19308
imp 24478 89
all 24479
imp 24480 89
+ 19313 142
= 17 24482
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
imp 24481 24487
imp 24488 89
imp 24489 89
imp 19305 24490
imp 24491 89
imp 24492 89
imp 763 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 24501 1249
imp 24502 89
imp 24503 89
imp 19639 24504
imp 24505 89
imp 24506 89
imp 24477 24507
imp 24508 89
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 24518 89
all 24519
imp 24520 89
imp 24475 24521
imp 24522 89
imp 24471 24523
imp 24524 89
imp 22283 9424
all 24526
all 24527
= 695 22288
imp 24529 89
all 24530
imp 24531 89
+ 22293 127
= 17 24533
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
imp 24532 24538
imp 24539 89
imp 24540 89
imp 24528 24541
imp 24542 89
imp 24543 89
imp 763 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 3716
imp 24553 89
imp 24554 89
imp 24525 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
= 8645 1145
imp 24564 89
all 24565
imp 24566 89
imp 24567 1109
= 8152 1119
imp 24569 89
all 24570
imp 24571 89
= 24476 2514
imp 8691 24504
imp 24574 89
imp 24575 89
imp 24573 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24572 24590
imp 24591 89
imp 24568 24592
imp 24593 89
imp 24552 3760
imp 24595 89
imp 24596 89
imp 24594 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
= 8645 1144
imp 24606 89
all 24607
imp 24608 89
imp 24609 1109
+ 1144 1
= 24611 1119
imp 24612 89
all 24613
imp 24614 89
+ 2522 127
= 24616 2514
= 592 8172
imp 24618 89
all 24619
imp 24620 89
+ 8177 142
= 17 24622
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
imp 24621 24627
imp 24628 89
imp 24629 89
imp 8170 24630
imp 24631 89
imp 24632 89
imp 763 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
imp 24641 1249
imp 24642 89
imp 24643 89
imp 8691 24644
imp 24645 89
imp 24646 89
imp 24617 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24615 24661
imp 24662 89
imp 24610 24663
imp 24664 89
imp 2771 9424
all 24666
all 24667
= 695 2777
imp 24669 89
all 24670
imp 24671 89
+ 2782 127
= 17 24673
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
imp 24672 24678
imp 24679 89
imp 24680 89
imp 24668 24681
imp 24682 89
imp 24683 89
imp 763 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24692 1326
imp 24693 89
imp 24694 89
imp 24665 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
* 1173 1
+ 5 24704
= 17 24705
imp 24703 24706
imp 24605 24707
imp 24563 24708
all 24709
all 24710
= 19783 764
imp 24712 89
all 24713
imp 24714 89
imp 24715 1109
= 3580 2523
imp 24717 89
all 24718
imp 24719 89
= 3585 3816
imp 19829 3659
imp 24722 89
imp 24723 89
imp 24721 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
imp 24720 24738
imp 24739 89
imp 24716 24740
imp 24741 89
imp 3684 18910
all 24743
all 24744
imp 24745 3703
imp 24746 89
imp 24747 89
imp 763 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
imp 24756 3716
imp 24757 89
imp 24758 89
imp 24742 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
= 9502 764
imp 24768 89
all 24769
imp 24770 89
imp 24771 1109
= 3580 2522
imp 24773 89
all 24774
imp 24775 89
= 3585 2942
imp 9548 3659
imp 24778 89
imp 24779 89
imp 24777 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
imp 24776 24794
imp 24795 89
imp 24772 24796
imp 24797 89
imp 24756 3760
imp 24799 89
imp 24800 89
imp 24798 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
= 9502 542
imp 24810 89
all 24811
imp 24812 89
imp 24813 1109
= 1618 2522
imp 24815 89
all 24816
imp 24817 89
= 1623 2942
imp 9548 3113
imp 24820 89
imp 24821 89
imp 24819 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
imp 24818 24836
imp 24837 89
imp 24814 24838
imp 24839 89
imp 1392 18910
all 24841
all 24842
imp 24843 3166
imp 24844 89
imp 24845 89
imp 763 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
imp 24854 1326
imp 24855 89
imp 24856 89
imp 24840 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
* 1660 1
+ 5 24866
= 17 24867
imp 24865 24868
imp 24809 24869
imp 24767 24870
all 24871
all 24872
all 24873
+ 3824 1
= 24875 764
imp 24876 89
all 24877
imp 24878 89
imp 24879 1109
= 3580 2950
imp 24881 89
all 24882
imp 24883 89
= 3585 8428
= 184 23325
imp 24886 89
all 24887
imp 24888 89
imp 24889 1139
all 24890
all 24891
s 19604
* 24893 5
s 24894
= 1143 24895
imp 24896 89
all 24897
imp 24898 89
* 1 24895
+ 24900 394
= 17 24901
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
imp 24899 24906
imp 24907 89
imp 24908 89
imp 24892 24909
imp 24910 89
imp 24911 89
imp 763 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
imp 24920 3659
imp 24921 89
imp 24922 89
imp 24885 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
imp 24884 24937
imp 24938 89
imp 24880 24939
imp 24940 89
imp 24941 3719
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
= 20818 764
imp 24950 89
all 24951
imp 24952 89
imp 24953 1109
= 3580 2767
imp 24955 89
all 24956
imp 24957 89
= 3585 7855
imp 20863 3659
imp 24960 89
imp 24961 89
imp 24959 24962
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 24967 89
all 24968
imp 24969 89
imp 24970 89
all 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
imp 24958 24976
imp 24977 89
imp 24954 24978
imp 24979 89
imp 24980 3763
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
= 20818 542
imp 24989 89
all 24990
imp 24991 89
imp 24992 1109
= 1618 2767
imp 24994 89
all 24995
imp 24996 89
= 1623 7855
imp 20863 3113
imp 24999 89
imp 25000 89
imp 24998 25001
imp 25002 89
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 24997 25015
imp 25016 89
imp 24993 25017
imp 25018 89
imp 25019 3180
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
imp 25027 3774
imp 24988 25028
imp 24949 25029
all 25030
all 25031
all 25032
all 25033
spec 3782 1181 5258
spec 25034 1388 25035
spec 24874 968 25036
spec 24711 142 25037
spec 24466 17 25038
spec 24221 1 25039
mp 24073 25040 5258
mp 24029 25041 5258
mp 23152 25042 5258
refl 23709
law 25044
subst 23932 142 9242 25043 25045
subst 23713 23714 23705 23930 25046
= 12230 6764
= 3580 3631
imp 25049 89
all 25050
imp 25051 89
+ 3636 542
= 17 25053
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 25052 25058
imp 25059 89
= 7 1632
imp 25061 89
all 25062
imp 25063 89
imp 25064 22886
all 25065
imp 25066 89
imp 25060 25067
imp 25068 89
imp 25069 89
imp 1098 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
= 3065 3631
imp 25079 89
all 25080
imp 25081 89
+ 3636 720
= 17 25083
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 25082 25088
imp 25089 89
= 24875 394
imp 25091 89
all 25092
imp 25093 89
imp 25094 1109
= 1111 2950
imp 25096 89
all 25097
imp 25098 89
= 1116 8428
imp 24920 1252
imp 25101 89
imp 25102 89
imp 25100 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
imp 25099 25117
imp 25118 89
imp 25095 25119
imp 25120 89
imp 25121 19693
imp 25122 89
imp 25123 89
all 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 1356
imp 25130 89
imp 25131 89
imp 499 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
all 25138
imp 25139 89
imp 25064 25140
all 25141
imp 25142 89
imp 25090 25143
imp 25144 89
imp 25145 89
imp 1098 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
= 1104 10655
imp 25155 89
all 25156
imp 25157 89
+ 10660 968
= 17 25159
imp 25160 89
all 25161
imp 25162 89
imp 25163 89
imp 25158 25164
imp 25165 89
= 7 3083
imp 25167 89
all 25168
imp 25169 89
+ 19156 1
= 25171 394
imp 25172 89
all 25173
imp 25174 89
imp 25175 1109
= 1111 7863
imp 25177 89
all 25178
imp 25179 89
= 1116 8664
= 184 23561
imp 25182 89
all 25183
imp 25184 89
imp 25185 1139
all 25186
all 25187
s 19794
* 25189 5
s 25190
= 1143 25191
imp 25192 89
all 25193
imp 25194 89
* 1 25191
+ 25196 394
= 17 25197
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
imp 25195 25202
imp 25203 89
imp 25204 89
imp 25188 25205
imp 25206 89
imp 25207 89
imp 763 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25216 1252
imp 25217 89
imp 25218 89
imp 25181 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
all 25228
imp 25229 89
imp 25230 89
all 25231
imp 25232 89
imp 25180 25233
imp 25234 89
imp 25176 25235
imp 25236 89
imp 25237 23235
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 1356
imp 25246 89
imp 25247 89
imp 499 25248
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
imp 25170 25256
all 25257
imp 25258 89
imp 25166 25259
imp 25260 89
imp 25261 89
imp 1098 25262
imp 25263 89
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
all 25268
imp 25269 89
= 1611 10655
imp 25271 89
all 25272
imp 25273 89
+ 10660 549
= 17 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 25274 25280
imp 25281 89
imp 25170 23254
all 25283
imp 25284 89
imp 25282 25285
imp 25286 89
imp 25287 89
imp 1098 25288
imp 25289 89
imp 25290 89
all 25291
imp 25292 89
imp 25293 89
all 25294
imp 25295 89
imp 9791 23257
imp 25297 89
imp 25298 89
imp 1098 25299
imp 25300 89
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
= 542 9265
imp 25307 25308
imp 25296 25309
imp 25270 25310
= 3257 3596
imp 25312 89
all 25313
imp 25314 89
+ 3601 1388
= 17 25316
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25315 25321
imp 25322 89
= 7 1145
imp 25324 89
all 25325
imp 25326 89
+ 19306 1
= 25328 394
imp 25329 89
all 25330
imp 25331 89
imp 25332 1109
= 1111 3816
imp 25334 89
all 25335
imp 25336 89
= 1116 9521
s 23317
= 184 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 1139
all 25344
all 25345
s 23325
* 25347 5
s 25348
= 1143 25349
imp 25350 89
all 25351
imp 25352 89
* 1 25349
+ 25354 394
= 17 25355
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 25353 25360
imp 25361 89
imp 25362 89
imp 25346 25363
imp 25364 89
imp 25365 89
imp 763 25366
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 25374 1252
imp 25375 89
imp 25376 89
imp 25338 25377
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
imp 25337 25391
imp 25392 89
imp 25333 25393
imp 25394 89
imp 25395 23406
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 25403 1356
imp 25404 89
imp 25405 89
imp 499 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25327 25414
all 25415
imp 25416 89
imp 25323 25417
imp 25418 89
imp 25419 89
imp 1098 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 25327 23425
all 25429
imp 25430 89
imp 18283 25431
imp 25432 89
imp 25433 89
imp 1098 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
= 7 1144
imp 25443 89
all 25444
imp 25445 89
imp 25446 23425
all 25447
imp 25448 89
imp 9892 25449
imp 25450 89
imp 25451 89
imp 1098 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
= 549 24461
imp 25460 25461
imp 25442 25462
imp 25428 25463
all 25464
= 7 3275
imp 25466 89
all 25467
imp 25468 89
+ 19459 1
= 25470 394
imp 25471 89
all 25472
imp 25473 89
imp 25474 1109
= 1111 8428
imp 25476 89
all 25477
imp 25478 89
= 1116 19604
s 23553
= 184 25481
imp 25482 89
all 25483
imp 25484 89
imp 25485 1139
all 25486
all 25487
s 23561
* 25489 5
s 25490
= 1143 25491
imp 25492 89
all 25493
imp 25494 89
* 1 25491
+ 25496 394
= 17 25497
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 25495 25502
imp 25503 89
imp 25504 89
imp 25488 25505
imp 25506 89
imp 25507 89
imp 763 25508
imp 25509 89
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 25516 1252
imp 25517 89
imp 25518 89
imp 25480 25519
imp 25520 89
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
all 25531
imp 25532 89
imp 25479 25533
imp 25534 89
imp 25475 25535
imp 25536 89
* 5 8656
s 25538
+ 25539 1
= 25540 774
imp 25541 89
all 25542
imp 25543 89
+ 779 25538
= 142 25545
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 25544 25550
imp 25551 89
imp 355 25552
imp 1277 25553
all 25554
all 25555
imp 25556 1313
imp 25557 89
imp 25558 89
imp 763 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 25567 1326
imp 25568 89
imp 25569 89
imp 25537 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
all 25576
imp 25577 89
imp 25578 1356
imp 25579 89
imp 25580 89
imp 499 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
all 25587
imp 25588 89
imp 25469 25589
all 25590
imp 25591 89
imp 17705 25592
imp 25593 89
imp 25594 89
imp 1098 25595
imp 25596 89
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
all 25601
imp 25602 89
imp 23609 25570
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 25611 1356
imp 25612 89
imp 25613 89
imp 499 25614
imp 25615 89
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 25469 25622
all 25623
imp 25624 89
imp 18441 25625
imp 25626 89
imp 25627 89
imp 1098 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
= 7 2940
imp 25637 89
all 25638
imp 25639 89
imp 25640 25622
all 25641
imp 25642 89
imp 21213 25643
imp 25644 89
imp 25645 89
imp 1098 25646
imp 25647 89
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
all 25652
imp 25653 89
imp 25654 24706
imp 25636 25655
imp 25603 25656
all 25657
all 25658
spec 25659 394 5258
spec 25465 127 25660
spec 25311 5 25661
mp 25154 25662 5258
mp 25078 25663 5258
mp 23119 25664 5258
refl 2142
law 25666
subst 25048 394 9241 25665 25667
subst 23708 23709 23705 25047 25668
subst 23707 2142 23705 25669 5258
intro 25670
mp 23153 5258 5258
intro 25672
intro 25673
mp 23155 5258 25674
intro 25675
dne 25676
mp 23153 25671 25677
intro 25678
mp 23152 5258 5258
intro 25680
intro 25681
mp 23155 5258 25682
intro 25683
dne 25684
mp 23152 25679 25685
intro 25686
mp 23156 5258 5258
intro 25688
intro 25689
mp 23158 5258 25690
intro 25691
dne 25692
mp 23156 25687 25693
intro 25694
mp 23119 5258 5258
intro 25696
intro 25697
mp 23158 5258 25698
intro 25699
dne 25700
mp 23119 25695 25701
intro 25702
mp 23159 25703 5258
mp 23706 5258 25704
intro 25705
gen 25706
mp 23161 5258 25707
intro 25708
dne 25709
mp 23703 5258 25710
intro 25711
gen 25712
mp 23164 23700 25713
intro 25714
dne 25715
intro 25716
mp 22669 5258 5258
intro 25718
intro 25719
mp 22671 5258 25720
intro 25721
dne 25722
mp 22669 25717 25723
intro 25724
mp 22668 5258 5258
intro 25726
intro 25727
mp 22671 5258 25728
intro 25729
dne 25730
mp 22668 25725 25731
intro 25732
mp 22672 5258 5258
intro 25734
intro 25735
mp 22674 5258 25736
intro 25737
dne 25738
mp 22672 25733 25739
intro 25740
mp 22575 5258 5258
intro 25742
intro 25743
mp 22674 5258 25744
intro 25745
dne 25746
mp 22575 25741 25747
intro 25748
mp 22675 25749 5258
mp 23101 5258 25750
intro 25751
gen 25752
mp 22677 5258 25753
intro 25754
dne 25755
mp 23098 5258 25756
intro 25757
gen 25758
mp 22680 23096 25759
intro 25760
dne 25761
intro 25762
mp 22193 5258 21603
intro 25764
dne 25765
mp 20552 25763 25766
intro 25767
mp 22192 5258 5258
intro 25769
intro 25770
mp 22193 5258 25771
intro 25772
dne 25773
mp 22192 25768 25774
intro 25775
mp 22194 5258 5258
intro 25777
intro 25778
mp 22196 5258 25779
intro 25780
dne 25781
mp 22194 25776 25782
intro 25783
mp 22118 5258 5258
intro 25785
intro 25786
mp 22196 5258 25787
intro 25788
dne 25789
mp 22118 25784 25790
intro 25791
mp 22197 25792 5258
mp 22561 5258 25793
intro 25794
gen 25795
mp 22199 5258 25796
intro 25797
dne 25798
mp 22559 5258 25799
intro 25800
gen 25801
mp 22202 22558 25802
intro 25803
dne 25804
intro 25805
intro 25806
intro 25807
gen 25808
gen 25809
gen 25810
intro 25811
gen 25812
mp 21762 22085 25813
gen 25814
gen 25815
mp 3951 21702 25816
intro 25817
= 3257 1396
imp 25819 89
all 25820
imp 25821 89
imp 25822 1109
= 18270 1173
imp 3302 18298
imp 25825 89
imp 25826 89
imp 25824 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 11974 25841
imp 25842 89
imp 25823 25843
imp 25844 89
imp 18334 24205
imp 25846 89
imp 25847 89
imp 25845 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25853 89
all 25854
imp 20659 24062
imp 25856 89
imp 25857 89
imp 20645 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
imp 25863 89
all 25864
= 15458 1
* 13241 142
* 4158 394
= 25868 1
+ 5111 12190
+ 6443 4569
= 25871 1
+ 378 12190
+ 4437 4569
= 25874 1
* 5 23739
+ 378 25876
* 17 3135
+ 4437 25878
= 25879 1
* 1388 59
+ 378 25881
* 1181 69
+ 4437 25883
= 25884 1
+ 549 25881
+ 720 25883
= 25887 23724
subst 5436 542 59 5258 23727
refl 25886
law 25890
subst 25888 59 542 25889 25891
+ 1 25883
= 25884 25893
subst 5496 549 378 5258 9622
refl 25882
law 25896
subst 25894 378 549 25895 25897
subst 25885 25886 23705 25892 25898
* 1 2669
+ 25900 4579
= 1 25884
+ 4579 25900
spec 6567 25900 6568
+ 4579 25881
+ 5111 25883
= 25906 6459
= 25883 1
* 1388 64
* 1181 6283
= 25910 1
* 1 6497
* 5 23710
= 25913 59
refl 25912
law 25915
subst 25914 6497 2669 23820 25916
* 23739 5
* 3135 1
* 5 9264
= 25919 25920
spec 85 1388 12206
spec 25921 5 25922
* 6499 5
* 9262 17
= 25925 5936
refl 25924
law 25927
subst 25926 6499 23739 23826 25928
= 1 25925
* 9262 1
* 1181 59
= 25931 25932
* 9295 1
* 1117 59
= 25934 25935
all 25936
spec 86 1388 5258
spec 25937 1 25938
spec 25933 5 25939
subst 25930 25924 25909 25940 25928
subst 25911 25924 25918 25929 25941
subst 25911 25918 25912 25923 25942
subst 25911 25912 25900 25917 25943
= 25883 9264
refl 25881
law 25946
subst 25945 59 64 6312 25947
subst 25908 25909 25900 25944 25948
refl 25905
law 25950
subst 25907 25881 25900 25949 25951
subst 25894 378 4579 14602 25897
subst 25885 25905 25903 25952 25953
subst 25885 25903 25901 25904 25954
subst 25902 25882 25901 25955 25897
+ 4579 25876
+ 5111 25878
= 25958 6459
= 25878 1
* 64 1388
spec 12220 1388 12221
* 69 1181
= 25963 23817
refl 12427
law 25965
subst 25964 59 64 6312 25966
= 1 25963
spec 14511 1 14512
spec 84 1388 25969
subst 25968 12427 25876 25970 25966
subst 25960 12427 25961 25967 25971
subst 25960 25961 25900 25962 25972
refl 25957
law 25974
subst 25959 25876 25900 25973 25975
+ 1 25878
= 25879 25977
refl 25877
law 25979
subst 25978 378 4579 14602 25980
subst 25880 25957 25903 25976 25981
subst 25880 25903 25901 25904 25982
subst 25880 25901 25882 25956 25983
subst 25880 25882 23705 25899 25984
+ 4437 70
= 25874 25986
= 1611 3631
imp 25988 89
all 25989
imp 25990 89
+ 3636 549
= 17 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 25991 25997
imp 25998 89
imp 25999 89
imp 22633 26000
imp 26001 89
imp 26002 89
imp 763 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 26010 89
imp 21109 10133
imp 26012 89
imp 26013 89
imp 763 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
all 26020
imp 26021 89
= 1 3135
imp 22844 26023
imp 26022 26024
imp 21150 12291
imp 26026 89
imp 26027 89
imp 763 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
= 1 1278
imp 24018 26037
imp 26036 26038
all 26039
imp 823 8234
all 26041
all 26042
imp 26043 1900
imp 26044 89
imp 26045 89
imp 763 26046
imp 26047 89
imp 26048 89
all 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 3537 8234
all 26055
all 26056
imp 26057 3553
imp 26058 89
imp 26059 89
imp 763 26060
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
= 1 3324
imp 26068 26069
imp 26054 26070
all 26071
all 26072
spec 3571 1388 5258
spec 26073 968 26074
spec 26040 1 26075
spec 26025 142 26076
mp 20659 26077 5258
mp 26011 26078 5258
refl 25873
law 26080
subst 25987 142 23739 26079 26081
subst 25875 25877 23705 25985 26082
+ 3772 4569
= 25871 26084
= 1143 3631
imp 26086 89
all 26087
imp 26088 89
+ 3636 394
= 17 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26089 26095
imp 26096 89
imp 26097 89
imp 22633 26098
imp 26099 89
imp 26100 89
imp 763 26101
imp 26102 89
imp 26103 89
all 26104
imp 26105 89
imp 26106 89
all 26107
imp 26108 89
= 3065 10655
imp 26110 89
all 26111
imp 26112 89
+ 10660 720
= 17 26114
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 26113 26119
imp 26120 89
imp 26121 89
imp 22820 26122
imp 26123 89
imp 26124 89
imp 763 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
imp 22844 8950
imp 26133 26134
imp 23994 18284
imp 26136 89
imp 26137 89
imp 763 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
imp 24018 119
imp 26146 26147
all 26148
imp 26043 858
imp 26150 89
imp 26151 89
imp 763 26152
imp 26153 89
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
all 26158
imp 26159 89
imp 26160 119
imp 26054 26161
all 26162
all 26163
spec 3255 1388 5258
spec 26164 1103 26165
spec 26149 142 26166
spec 26135 17 26167
mp 26011 26168 5258
mp 26109 26169 5258
refl 25870
law 26171
subst 26085 142 17 26170 26172
subst 25872 25873 23705 26083 26173
+ 12190 5111
= 1 25871
+ 1 6443
= 6478 26177
spec 15 5111 5258
spec 26178 12190 26179
subst 26176 25870 26175 26180 26172
= 13343 13352
* 150 1
+ 268 59
= 26183 26184
all 26185
spec 80 5 5258
spec 26186 127 26187
spec 26182 142 26188
subst 25869 26175 25870 26181 26189
subst 25869 25870 23705 26174 26190
= 15458 7046
imp 22579 4486
imp 22606 12247
imp 26194 89
imp 26195 89
imp 2550 26196
imp 26197 89
imp 26198 89
imp 22582 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
all 26211
imp 26212 89
imp 12518 26213
imp 26214 89
imp 26193 26215
imp 26216 89
= 21775 1973
imp 26218 89
all 26219
imp 26220 89
imp 26221 12371
= 3257 1668
imp 26223 89
all 26224
imp 26225 89
= 22581 1145
imp 22606 12379
imp 26228 89
imp 26229 89
imp 21819 26230
imp 26231 89
imp 26232 89
imp 26227 26233
imp 26234 89
imp 26235 89
all 26236
imp 26237 89
imp 26238 89
all 26239
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
all 26245
imp 26246 89
imp 26226 26247
imp 26248 89
imp 26222 26249
imp 26250 89
= 3805 1182
imp 26252 89
all 26253
imp 26254 89
imp 26255 12424
= 2756 1632
imp 26257 89
all 26258
imp 26259 89
= 22768 3275
imp 22793 12432
imp 26262 89
imp 26263 89
imp 3851 26264
imp 26265 89
imp 26266 89
imp 26261 26267
imp 26268 89
imp 26269 89
all 26270
imp 26271 89
imp 26272 89
all 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
all 26279
imp 26280 89
imp 26260 26281
imp 26282 89
imp 26256 26283
imp 26284 89
imp 21079 3494
imp 9752 3501
imp 26287 89
imp 26288 89
imp 2977 26289
imp 26290 89
imp 26291 89
imp 21085 26292
imp 26293 89
imp 26294 89
all 26295
imp 26296 89
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
imp 21084 26306
imp 26307 89
imp 26286 26308
imp 26309 89
imp 22762 206
imp 22793 2074
imp 26312 89
imp 26313 89
imp 2977 26314
imp 26315 89
imp 26316 89
imp 22769 26317
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
imp 22767 26331
imp 26332 89
imp 26311 26333
imp 26334 89
= 542 25
imp 26335 26336
imp 26310 26337
imp 26285 26338
imp 24033 12470
imp 23967 12482
imp 26341 89
imp 26342 89
imp 19183 26343
imp 26344 89
imp 26345 89
imp 24039 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
all 26352
imp 26353 89
imp 26354 89
all 26355
imp 26356 89
imp 26357 89
all 26358
imp 26359 89
imp 24038 26360
imp 26361 89
imp 26340 26362
imp 26363 89
imp 23936 206
imp 23967 2074
imp 26366 89
imp 26367 89
imp 7890 26368
imp 26369 89
imp 26370 89
imp 23943 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
all 26383
imp 26384 89
imp 23941 26385
imp 26386 89
imp 26365 26387
imp 26388 89
= 549 8
imp 26389 26390
imp 23141 26391
imp 26364 26392
all 26393
imp 24077 3494
imp 24108 3501
imp 26396 89
imp 26397 89
imp 19333 26398
imp 26399 89
imp 26400 89
imp 24084 26401
imp 26402 89
imp 26403 89
all 26404
imp 26405 89
imp 26406 89
all 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 24082 26415
imp 26416 89
imp 26395 26417
imp 26418 89
imp 24176 206
imp 24108 2074
imp 26421 89
imp 26422 89
imp 8197 26423
imp 26424 89
imp 26425 89
imp 24182 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
imp 26437 89
all 26438
imp 26439 89
imp 24181 26440
imp 26441 89
imp 26420 26442
imp 26443 89
imp 26444 3189
imp 21409 26445
imp 26419 26446
all 26447
all 26448
= 19441 591
imp 26450 89
all 26451
imp 26452 89
imp 26453 3494
= 592 3275
imp 26455 89
all 26456
imp 26457 89
= 2034 2950
imp 19486 3504
imp 26460 89
imp 26461 89
imp 26459 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 26458 26476
imp 26477 89
imp 26454 26478
imp 26479 89
= 8409 142
imp 26481 89
all 26482
imp 26483 89
imp 26484 1109
= 143 2940
imp 26486 89
all 26487
imp 26488 89
= 1940 2767
imp 8455 2003
imp 26491 89
imp 26492 89
imp 26490 26493
imp 26494 89
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
imp 26504 89
all 26505
imp 26506 89
imp 26489 26507
imp 26508 89
imp 26485 26509
imp 26510 89
= 8409 591
imp 26512 89
all 26513
imp 26514 89
imp 26515 206
= 592 2940
imp 26517 89
all 26518
imp 26519 89
= 2034 2767
imp 8455 2077
imp 26522 89
imp 26523 89
imp 26521 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
imp 26532 89
all 26533
imp 26534 89
imp 26535 89
all 26536
imp 26537 89
imp 26520 26538
imp 26539 89
imp 26516 26540
imp 26541 89
imp 26542 3189
imp 26511 26543
imp 26480 26544
all 26545
all 26546
all 26547
spec 3532 1181 5258
spec 26548 968 26549
spec 26449 394 26550
spec 26394 5 26551
spec 26339 127 26552
mp 26251 26553 5258
mp 20645 26554 5258
mp 26217 26555 5258
refl 14491
law 26557
subst 26192 394 13241 26556 26558
subst 25866 25867 23705 26191 26559
subst 23707 14491 23705 26560 5258
intro 26561
mp 24061 5258 5258
intro 26563
intro 26564
mp 25856 5258 26565
intro 26566
dne 26567
mp 24061 26562 26568
intro 26569
mp 20659 5258 5258
intro 26571
intro 26572
mp 25856 5258 26573
intro 26574
dne 26575
mp 20659 26570 26576
intro 26577
mp 25857 5258 5258
intro 26579
intro 26580
mp 25859 5258 26581
intro 26582
dne 26583
mp 25857 26578 26584
intro 26585
mp 20645 5258 5258
intro 26587
intro 26588
mp 25859 5258 26589
intro 26590
dne 26591
mp 20645 26586 26592
intro 26593
mp 25860 26594 5258
mp 23706 5258 26595
intro 26596
gen 26597
mp 25862 5258 26598
intro 26599
dne 26600
mp 23703 5258 26601
intro 26602
gen 26603
mp 25865 5258 26604
intro 26605
dne 26606
intro 26607
mp 24204 5258 5258
intro 26609
intro 26610
mp 25846 5258 26611
intro 26612
dne 26613
mp 24204 26608 26614
intro 26615
mp 18334 5258 5258
intro 26617
intro 26618
mp 25846 5258 26619
intro 26620
dne 26621
mp 18334 26616 26622
intro 26623
mp 25847 5258 5258
intro 26625
intro 26626
mp 25849 5258 26627
intro 26628
dne 26629
mp 25847 26624 26630
intro 26631
mp 25845 5258 5258
intro 26633
intro 26634
mp 25849 5258 26635
intro 26636
dne 26637
mp 25845 26632 26638
intro 26639
mp 25850 26640 5258
mp 23101 5258 26641
intro 26642
gen 26643
mp 25852 5258 26644
intro 26645
dne 26646
mp 23098 5258 26647
intro 26648
gen 26649
mp 25855 5258 26650
intro 26651
dne 26652
intro 26653
mp 3717 5258 21509
intro 26655
dne 26656
mp 3715 26654 26657
intro 26658
mp 3714 5258 5258
intro 26660
intro 26661
mp 3717 5258 26662
intro 26663
dne 26664
mp 3714 26659 26665
intro 26666
mp 3718 5258 5258
intro 26668
intro 26669
mp 3720 5258 26670
intro 26671
dne 26672
mp 3718 26667 26673
intro 26674
mp 3680 5258 5258
intro 26676
intro 26677
mp 3720 5258 26678
intro 26679
dne 26680
mp 3680 26675 26681
intro 26682
mp 3721 26683 5258
mp 22561 5258 26684
intro 26685
gen 26686
mp 3723 5258 26687
intro 26688
dne 26689
mp 22559 5258 26690
intro 26691
gen 26692
mp 3726 5258 26693
intro 26694
dne 26695
intro 26696
intro 26697
intro 26698
gen 26699
gen 26700
gen 26701
gen 26702
gen 26703
gen 26704
mp 3783 25818 26705
intro 26706
= 6036 2713
imp 26708 89
all 26709
imp 26710 89
+ 2718 6034
= 17 26712
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
imp 26711 26717
imp 26718 89
imp 26719 89
imp 3540 26720
imp 26721 89
imp 26722 89
imp 763 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26728 89
all 26729
imp 26730 89
imp 18204 4044
all 26732
all 26733
imp 3917 89
imp 26734 26735
imp 26736 89
imp 26737 89
imp 763 26738
imp 26739 89
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
all 26744
imp 26745 89
imp 20382 89
imp 26734 26747
imp 26748 89
imp 26749 89
imp 763 26750
imp 26751 89
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 26758 119
imp 26746 26759
imp 18620 2684
all 26761
all 26762
imp 10621 89
imp 26763 26764
imp 26765 89
imp 26766 89
imp 763 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
all 26773
imp 26774 89
imp 7806 89
imp 26763 26776
imp 26777 89
imp 26778 89
imp 763 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 26787 119
imp 26775 26788
all 26789
imp 823 3150
all 26791
all 26792
imp 26793 1900
imp 26794 89
imp 26795 89
imp 763 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26793 858
imp 26805 89
imp 26806 89
imp 763 26807
imp 26808 89
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
all 26813
imp 26814 89
imp 26815 119
imp 26804 26816
all 26817
all 26818
spec 3255 127 5258
spec 26819 183 26820
spec 26790 1 26821
spec 26760 3565 26822
mp 3564 26823 5258
= 6151 3786
imp 26825 89
all 26826
imp 26827 89
+ 3791 6149
= 17 26829
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
imp 26828 26834
imp 26835 89
imp 26836 89
imp 26734 26837
imp 26838 89
imp 26839 89
imp 763 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
imp 4058 26848
imp 768 2684
all 26850
all 26851
* 127 720
s 26853
+ 26854 1
= 26855 794
imp 26856 89
all 26857
imp 26858 89
+ 799 26853
= 17 26860
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
imp 26859 26865
imp 26866 89
imp 26867 89
imp 26852 26868
imp 26869 89
imp 26870 89
imp 763 26871
imp 26872 89
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
all 26877
imp 26878 89
imp 5474 26879
all 26880
spec 1047 127 5258
spec 26881 17 26882
spec 26849 5 26883
mp 3250 26884 5258
mp 26731 26824 26885
intro 26886
intro 26887
gen 26888
gen 26889
gen 26890
gen 26891
mp 3572 26707 26892
intro 26893
+ 3784 1
= 26895 593
imp 26896 89
all 26897
imp 26898 89
imp 26899 4486
= 1143 764
imp 26901 89
all 26902
imp 26903 89
+ 1396 127
= 26905 1103
imp 3628 26098
imp 26907 89
imp 26908 89
imp 763 26909
imp 26910 89
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
all 26915
imp 26916 89
imp 22744 89
imp 2113 26918
imp 26919 89
imp 26920 89
imp 763 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
imp 26926 89
all 26927
imp 26928 89
imp 26929 12247
imp 26930 89
imp 26931 89
imp 26917 26932
imp 26933 89
imp 26934 89
imp 26906 26935
imp 26936 89
imp 26937 89
all 26938
imp 26939 89
imp 26940 89
all 26941
imp 26942 89
imp 26943 89
all 26944
imp 26945 89
imp 26946 89
all 26947
imp 26948 89
imp 26904 26949
imp 26950 89
imp 26900 26951
imp 26952 89
imp 26899 206
imp 26929 2074
imp 26955 89
imp 26956 89
imp 26917 26957
imp 26958 89
imp 26959 89
imp 26906 26960
imp 26961 89
imp 26962 89
all 26963
imp 26964 89
imp 26965 89
all 26966
imp 26967 89
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
imp 26904 26974
imp 26975 89
imp 26954 26976
imp 26977 89
imp 26978 15427
imp 26953 26979
+ 7791 1
= 26981 764
imp 26982 89
all 26983
imp 26984 89
imp 26985 1109
= 3580 1297
imp 26987 89
all 26988
imp 26989 89
= 3585 1973
= 1143 10655
imp 26992 89
all 26993
imp 26994 89
+ 10660 394
= 17 26996
imp 26997 89
all 26998
imp 26999 89
imp 27000 89
imp 26995 27001
imp 27002 89
imp 27003 89
imp 10653 27004
imp 27005 89
imp 27006 89
imp 763 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
imp 27012 89
all 27013
imp 27014 89
imp 27015 3659
imp 27016 89
imp 27017 89
imp 26991 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
imp 26990 27032
imp 27033 89
imp 26986 27034
imp 27035 89
imp 26985 206
imp 3656 2074
imp 27038 89
imp 27039 89
imp 27015 27040
imp 27041 89
imp 27042 89
imp 26991 27043
imp 27044 89
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 27054 89
all 27055
imp 27056 89
imp 26990 27057
imp 27058 89
imp 27037 27059
imp 27060 89
imp 27061 119
imp 27036 27062
all 27063
= 3574 127
imp 27065 89
all 27066
imp 27067 89
imp 27068 1109
= 128 1396
imp 27070 89
all 27071
imp 27072 89
= 2227 1182
imp 3621 2279
imp 27075 89
imp 27076 89
imp 27074 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
all 27089
imp 27090 89
imp 27073 27091
imp 27092 89
imp 27069 27093
imp 27094 89
imp 27068 206
imp 3621 2304
imp 27097 89
imp 27098 89
imp 27074 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
all 27111
imp 27112 89
imp 27073 27113
imp 27114 89
imp 27096 27115
imp 27116 89
imp 27117 119
imp 27095 27118
all 27119
all 27120
spec 2330 591 5258
spec 27121 313 27122
spec 27064 17 27123
spec 26980 8 27124
mp 3525 27125 5258
= 3580 394
imp 27127 89
all 27128
imp 27129 89
imp 27130 3494
= 1111 542
imp 27132 89
all 27133
imp 27134 89
= 1116 968
imp 1209 3501
imp 27137 89
imp 27138 89
imp 4007 27139
imp 27140 89
imp 27141 89
imp 27136 27142
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 27135 27156
imp 27157 89
imp 27131 27158
imp 27159 89
= 3580 593
imp 27161 89
all 27162
imp 27163 89
imp 27164 206
= 26905 968
imp 4007 26957
imp 27167 89
imp 27168 89
imp 27166 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
imp 27177 89
all 27178
imp 27179 89
imp 27180 89
all 27181
imp 27182 89
imp 11682 27183
imp 27184 89
imp 27165 27185
imp 27186 89
imp 26899 13622
* 59 4695
= 27189 17
imp 27190 89
imp 1243 27191
imp 27192 89
imp 27193 89
imp 26929 27194
imp 27195 89
imp 27196 89
imp 26917 27197
imp 27198 89
imp 27199 89
imp 26906 27200
imp 27201 89
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
all 27212
imp 27213 89
imp 26904 27214
imp 27215 89
imp 27188 27216
imp 27217 89
imp 27187 27218
imp 27160 27219
imp 1615 1109
imp 1659 3113
imp 27222 89
imp 27223 89
imp 1624 27224
imp 27225 89
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
all 27236
imp 27237 89
imp 1622 27238
imp 27239 89
imp 27221 27240
imp 27241 89
= 1611 764
imp 27243 89
all 27244
imp 27245 89
imp 27246 206
= 3585 1388
imp 1659 27040
imp 27249 89
imp 27250 89
imp 27248 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
all 27260
imp 27261 89
imp 27262 89
all 27263
imp 27264 89
imp 11723 27265
imp 27266 89
imp 27247 27267
imp 27268 89
imp 26985 231
imp 3656 2148
imp 27271 89
imp 27272 89
imp 27015 27273
imp 27274 89
imp 27275 89
imp 26991 27276
imp 27277 89
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
all 27282
imp 27283 89
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
all 27288
imp 27289 89
imp 26990 27290
imp 27291 89
imp 27270 27292
imp 27293 89
imp 27269 27294
imp 27242 27295
all 27296
= 3065 127
imp 27298 89
all 27299
imp 27300 89
imp 27301 1109
= 128 720
imp 27303 89
all 27304
imp 27305 89
= 2227 1181
imp 3110 2279
imp 27308 89
imp 27309 89
imp 27307 27310
imp 27311 89
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
all 27319
imp 27320 89
imp 27321 89
all 27322
imp 27323 89
imp 27306 27324
imp 27325 89
imp 27302 27326
imp 27327 89
= 3065 313
imp 27329 89
all 27330
imp 27331 89
imp 27332 206
= 2368 1181
imp 3110 2407
imp 27335 89
imp 27336 89
imp 27334 27337
imp 27338 89
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
all 27346
imp 27347 89
imp 27348 89
all 27349
imp 27350 89
imp 11777 27351
imp 27352 89
imp 27333 27353
imp 27354 89
= 3574 313
imp 27356 89
all 27357
imp 27358 89
imp 27359 231
= 695 1396
imp 27361 89
all 27362
imp 27363 89
= 2368 1182
imp 3621 2466
imp 27366 89
imp 27367 89
imp 27365 27368
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
imp 27364 27382
imp 27383 89
imp 27360 27384
imp 27385 89
imp 27355 27386
imp 27328 27387
all 27388
all 27389
spec 2492 142 5258
spec 27390 127 27391
spec 27297 5 27392
spec 27220 1 27393
mp 2024 27394 5258
mp 2098 27395 5258
mp 2172 27126 27396
intro 27397
intro 27398
intro 27399
gen 27400
gen 27401
gen 27402
gen 27403
gen 27404
mp 3533 26894 27405
intro 27406
imp 1777 20225
imp 27408 89
imp 27409 89
imp 1098 27410
imp 27411 89
imp 27412 89
all 27413
imp 27414 89
imp 27415 89
all 27416
imp 27417 89
= 1611 0
imp 27419 89
all 27420
imp 27421 89
imp 27422 1109
= 2 549
imp 27424 89
all 27425
imp 27426 89
= 1740 1388
imp 1659 3406
imp 27429 89
imp 27430 89
imp 27428 27431
imp 27432 89
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
imp 27427 27445
imp 27446 89
imp 27423 27447
imp 27448 89
imp 929 2684
all 27450
all 27451
imp 27452 1837
imp 27453 89
imp 27454 89
imp 763 27455
imp 27456 89
imp 27457 89
all 27458
imp 27459 89
imp 27460 89
all 27461
imp 27462 89
imp 27463 1326
imp 27464 89
imp 27465 89
imp 27449 27466
imp 27467 89
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
imp 27474 3190
imp 27475 89
imp 27476 89
imp 27418 27477
imp 27478 89
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
all 27483
imp 1777 21918
imp 27485 89
imp 27486 89
imp 1098 27487
imp 27488 89
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
all 27493
imp 27494 89
= 3065 0
imp 27496 89
all 27497
imp 27498 89
imp 27499 1109
= 2 720
imp 27501 89
all 27502
imp 27503 89
= 1740 1181
imp 3110 3406
imp 27506 89
imp 27507 89
imp 27505 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
all 27520
imp 27521 89
imp 27504 27522
imp 27523 89
imp 27500 27524
imp 27525 89
imp 929 3150
all 27527
all 27528
imp 27529 1837
imp 27530 89
imp 27531 89
imp 763 27532
imp 27533 89
imp 27534 89
all 27535
imp 27536 89
imp 27537 89
all 27538
imp 27539 89
imp 27540 1326
imp 27541 89
imp 27542 89
imp 27526 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
all 27549
imp 27550 89
imp 27551 3190
imp 27552 89
imp 27553 89
imp 27495 27554
imp 27555 89
imp 27556 89
all 27557
imp 27558 89
imp 27559 89
all 27560
imp 27561 89
imp 10507 27562
imp 2899 2623
all 27564
imp 27565 89
imp 807 27566
imp 27567 89
imp 27568 89
imp 1098 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
imp 2929 8007
all 27578
imp 27579 89
imp 2925 27580
imp 27581 89
imp 27582 89
imp 1098 27583
imp 27584 89
imp 27585 89
all 27586
imp 27587 89
imp 27588 89
all 27589
imp 27590 89
= 1104 542
imp 27592 89
all 27593
imp 27594 89
imp 27595 1109
= 1618 968
imp 27597 89
all 27598
imp 27599 89
= 1623 1117
imp 1172 3113
imp 27602 89
imp 27603 89
imp 27601 27604
imp 27605 89
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
all 27613
imp 27614 89
imp 27615 89
all 27616
imp 27617 89
imp 27600 27618
imp 27619 89
imp 27596 27620
imp 27621 89
imp 1392 1293
all 27623
all 27624
imp 27625 3166
imp 27626 89
imp 27627 89
imp 763 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
all 27634
imp 27635 89
imp 27636 1326
imp 27637 89
imp 27638 89
imp 27622 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 27644 89
all 27645
imp 27646 89
imp 27647 3190
imp 27648 89
imp 27649 89
imp 27591 27650
imp 27651 89
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
all 27656
imp 27657 89
imp 27577 27658
all 27659
imp 2899 18179
all 27661
imp 27662 89
imp 807 27663
imp 27664 89
imp 27665 89
imp 1098 27666
imp 27667 89
imp 27668 89
all 27669
imp 27670 89
imp 27671 89
all 27672
imp 27673 89
imp 8218 3031
imp 27675 89
imp 27676 89
all 27677
imp 27678 89
imp 27679 89
all 27680
imp 27681 89
imp 27682 1356
imp 27683 89
imp 27684 89
imp 499 27685
imp 27686 89
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
all 27691
imp 27692 89
imp 2929 27693
all 27694
imp 27695 89
imp 2925 27696
imp 27697 89
imp 27698 89
imp 1098 27699
imp 27700 89
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
all 27705
imp 27706 89
imp 10813 3180
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
all 27713
imp 27714 89
imp 27715 3190
imp 27716 89
imp 27717 89
imp 27707 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27674 27726
all 27727
all 27728
spec 3205 17 5258
spec 27729 5 27730
spec 27660 0 27731
spec 27563 1 27732
mp 3489 27733 5258
= 17 51
= 16649 1
+ 0 51
spec 3 51 5258
= 16649 2
imp 27551 1849
= 1104 0
imp 27741 89
all 27742
imp 27743 89
imp 27744 1109
= 2 968
imp 27746 89
all 27747
imp 27748 89
= 1740 1117
imp 1172 3406
imp 27751 89
imp 27752 89
imp 27750 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
all 27765
imp 27766 89
imp 27749 27767
imp 27768 89
imp 27745 27769
imp 27770 89
imp 27771 3444
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
imp 27779 1849
all 27780
spec 3455 142 5258
spec 27781 127 27782
spec 27740 1 27783
mp 27474 27784 5258
refl 2
law 27786
subst 27739 1 51 27785 27787
subst 27736 27737 51 27738 27788
spec 21930 5 21967
mp 27418 27790 5258
subst 18819 5 0 27791 6929
subst 11586 2 51 27789 27792
subst 15427 8 51 27793 5258
intro 27794
mp 27475 5258 9957
intro 27796
dne 27797
mp 3189 27795 27798
intro 27799
mp 27474 5258 5258
intro 27801
intro 27802
mp 27475 5258 27803
intro 27804
dne 27805
mp 27474 27800 27806
intro 27807
mp 27476 5258 5258
intro 27809
intro 27810
mp 27478 5258 27811
intro 27812
dne 27813
mp 27476 27808 27814
intro 27815
mp 27418 5258 5258
intro 27817
intro 27818
mp 27478 5258 27819
intro 27820
dne 27821
mp 27418 27816 27822
intro 27823
mp 27479 27824 5258
mp 27735 5258 27825
intro 27826
gen 27827
mp 27481 5258 27828
intro 27829
dne 27830
mp 5784 5258 27831
intro 27832
gen 27833
mp 27484 27734 27834
intro 27835
dne 27836
intro 27837
gen 27838
gen 27839
gen 27840
mp 3493 27407 27841
intro 27842
* 51 51
spec 56 51 5258
imp 929 4044
all 27846
all 27847
imp 27848 1837
imp 27849 89
imp 27850 89
imp 763 27851
imp 27852 89
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
all 27857
imp 27858 89
imp 27859 1849
spec 3238 127 5258
spec 27860 1 27861
mp 3441 27862 5258
subst 10021 1 51 27863 10106
subst 10018 27844 51 27845 27864
imp 3397 1738
imp 1965 1798
imp 27867 89
imp 27868 89
imp 3403 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
all 27875
imp 27876 89
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 3402 27883
imp 27884 89
imp 27866 27885
imp 27886 89
= 3580 0
imp 27888 89
all 27889
imp 27890 89
imp 27891 3494
= 2 542
imp 27893 89
all 27894
imp 27895 89
= 1740 968
imp 1789 3501
imp 27898 89
imp 27899 89
imp 4007 27900
imp 27901 89
imp 27902 89
imp 27897 27903
imp 27904 89
imp 27905 89
all 27906
imp 27907 89
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
imp 27914 89
all 27915
imp 27916 89
imp 27896 27917
imp 27918 89
imp 27892 27919
imp 27920 89
imp 27891 206
imp 1789 2074
imp 27923 89
imp 27924 89
imp 4007 27925
imp 27926 89
imp 27927 89
imp 27897 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
imp 27933 89
all 27934
imp 27935 89
imp 27936 89
all 27937
imp 27938 89
imp 27939 89
all 27940
imp 27941 89
imp 27896 27942
imp 27943 89
imp 27922 27944
imp 27945 89
imp 27946 4449
imp 27921 27947
imp 27422 206
imp 1659 27925
imp 27950 89
imp 27951 89
imp 27428 27952
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
imp 27957 89
all 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
imp 27427 27966
imp 27967 89
imp 27949 27968
imp 27969 89
imp 27970 119
imp 27449 27971
all 27972
imp 27301 206
imp 3110 2304
imp 27975 89
imp 27976 89
imp 27307 27977
imp 27978 89
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 27985 89
all 27986
imp 27987 89
imp 27988 89
all 27989
imp 27990 89
imp 27306 27991
imp 27992 89
imp 27974 27993
imp 27994 89
imp 27995 119
imp 27328 27996
all 27997
all 27998
spec 2330 142 5258
spec 27999 0 28000
spec 27973 5 28001
spec 27948 51 28002
mp 3427 28003 5258
spec 1819 142 5258
mp 27887 28004 28005
subst 10109 5 51 28006 10174
subst 10017 55 51 27865 28007
subst 15427 59 51 28008 5258
intro 28009
mp 3442 5258 11406
intro 28011
dne 28012
mp 1325 28010 28013
intro 28014
mp 3441 5258 5258
intro 28016
intro 28017
mp 3442 5258 28018
intro 28019
dne 28020
mp 3441 28015 28021
intro 28022
mp 3443 5258 5258
intro 28024
intro 28025
mp 3445 5258 28026
intro 28027
dne 28028
mp 3443 28023 28029
intro 28030
mp 3427 5258 5258
intro 28032
intro 28033
mp 3445 5258 28034
intro 28035
dne 28036
mp 3427 28031 28037
intro 28038
mp 3446 28039 5258
mp 27735 5258 28040
intro 28041
gen 28042
mp 3448 5258 28043
intro 28044
dne 28045
mp 5784 5258 28046
intro 28047
gen 28048
mp 3451 5258 28049
intro 28050
dne 28051
intro 28052
gen 28053
gen 28054
gen 28055
mp 3456 27843 28056
intro 28057
s 10019
= 592 28059
imp 28060 89
all 28061
imp 28062 89
* 1 28059
+ 28064 142
= 127 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28063 28070
imp 28071 89
= 7 28059
imp 28073 89
all 28074
imp 28075 89
+ 28064 5
= 127 28077
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 28076 28082
imp 28083 89
imp 28084 15427
imp 28072 28085
* 51 127
s 28087
= 184 28088
imp 28089 89
all 28090
imp 28091 89
* 1 28088
+ 28093 17
= 142 28094
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
imp 28092 28099
imp 28100 89
= 7 28088
imp 28102 89
all 28103
imp 28104 89
+ 28093 5
= 142 28106
imp 28107 89
all 28108
imp 28109 89
imp 28110 89
imp 28105 28111
imp 28112 89
imp 28113 119
imp 28101 28114
all 28115
= 542 492
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
imp 490 28121
imp 28122 89
= 542 647
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
imp 646 28128
imp 28129 89
imp 28130 119
imp 28123 28131
all 28132
all 28133
all 28134
spec 660 5 5258
spec 28135 1 28136
spec 658 0 28137
spec 28116 17 28138
spec 28086 0 28139
mp 1836 28140 5258
mp 1098 28141 5258
intro 28142
mp 3377 5258 5258
intro 28144
intro 28145
mp 3379 5258 28146
intro 28147
dne 28148
mp 3377 28143 28149
intro 28150
mp 1836 5258 5258
intro 28152
intro 28153
mp 3379 5258 28154
intro 28155
dne 28156
mp 1836 28151 28157
intro 28158
mp 3380 5258 5258
intro 28160
intro 28161
mp 3382 5258 28162
intro 28163
dne 28164
mp 3380 28159 28165
intro 28166
mp 1098 5258 5258
intro 28168
intro 28169
mp 3382 5258 28170
intro 28171
dne 28172
mp 1098 28167 28173
intro 28174
mp 3383 28175 5258
mp 3494 5258 28176
intro 28177
gen 28178
mp 3385 5258 28179
intro 28180
dne 28181
mp 1109 5258 28182
intro 28183
gen 28184
mp 3388 5258 28185
intro 28186
dne 28187
intro 28188
gen 28189
gen 28190
gen 28191
mp 3393 28058 28192
intro 28193
imp 3540 18077
imp 28195 89
imp 28196 89
imp 763 28197
imp 28198 89
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
imp 3564 119
imp 28205 28206
all 28207
all 28208
imp 3254 28209
all 28210
imp 929 788
all 28212
all 28213
imp 28214 1778
imp 28215 89
imp 28216 89
imp 763 28217
imp 28218 89
imp 28219 89
all 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 28214 1837
imp 28226 89
imp 28227 89
imp 763 28228
imp 28229 89
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
imp 28236 119
imp 28225 28237
all 28238
all 28239
ind 3254
imp 3441 1849
spec 3238 17 5258
spec 28242 1 28243
mp 28236 28244 5258
subst 4655 1 51 28245 5577
spec 28242 5 28243
mp 28225 28247 5258
subst 4449 51 1 28246 28248
intro 28249
intro 28250
gen 28251
gen 28252
mp 28240 28241 28253
= 17 12196
imp 28255 89
imp 4058 28256
imp 28257 89
imp 28258 89
all 28259
= 5 7046
imp 28261 89
imp 2698 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
imp 26758 28267
imp 26852 808
imp 28269 89
imp 28270 89
imp 763 28271
imp 28272 89
imp 28273 89
all 28274
imp 28275 89
imp 28276 89
all 28277
imp 28278 89
= 5 7069
imp 28280 89
imp 26815 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
imp 28279 28286
all 28287
spec 880 127 5258
spec 28288 17 28289
spec 28268 5 28290
mp 28205 28291 5258
= 17 7046
imp 28293 89
imp 2698 28294
imp 28295 89
imp 28296 89
all 28297
imp 3177 28281
imp 28299 89
imp 28300 89
all 28301
imp 28302 89
imp 26787 28303
imp 768 3150
all 28305
all 28306
imp 28307 808
imp 28308 89
imp 28309 89
imp 763 28310
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
= 5 16267
imp 28319 89
imp 10094 28320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
imp 28318 28325
all 28326
spec 880 142 5258
spec 28327 127 28328
spec 28304 5 28329
mp 26746 28330 5258
= 7113 1
mp 28293 5258 5258
intro 28333
intro 28334
mp 28295 5258 28335
intro 28336
dne 28337
subst 4264 17 7046 28338 9166
= 7113 7069
imp 2687 1439
imp 28341 89
imp 28342 89
imp 763 28343
imp 28344 89
imp 28345 89
all 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
imp 3153 1412
imp 28352 89
imp 28353 89
imp 763 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 3177 4449
imp 28362 28363
imp 20336 2265
imp 28365 89
imp 28366 89
imp 763 28367
imp 28368 89
imp 28369 89
all 28370
imp 28371 89
imp 28372 89
all 28373
imp 28374 89
imp 20347 119
imp 28375 28376
all 28377
spec 28378 5 5258
spec 28364 1 28379
= 127 930
imp 28381 89
imp 28351 28382
mp 28351 5258 5258
intro 28384
intro 28385
mp 28383 5258 28386
intro 28387
dne 28388
mp 28351 28380 28389
mp 2698 5258 5258
intro 28391
intro 28392
mp 28295 5258 28393
intro 28394
dne 28395
mp 2698 28390 28396
refl 930
law 28398
subst 28340 5 1 28397 28399
subst 28332 7046 17 28339 28400
mp 28381 5258 5258
intro 28402
intro 28403
mp 28383 5258 28404
intro 28405
dne 28406
subst 10016 930 17 28401 28407
mp 10015 5258 28408
intro 28409
gen 28410
mp 28298 28331 28411
intro 28412
dne 28413
mp 37 5258 28414
intro 28415
gen 28416
mp 28260 28292 28417
intro 28418
dne 28419
intro 28420
intro 28421
gen 28422
gen 28423
intro 28424
gen 28425
mp 28211 28254 28426
gen 28427
mp 3256 28194 28428
intro 28429
spec 28086 51 28139
mp 1836 28431 5258
mp 763 28432 5258
intro 28433
mp 3226 5258 28154
intro 28435
dne 28436
mp 1836 28434 28437
intro 28438
mp 3225 5258 5258
intro 28440
intro 28441
mp 3226 5258 28442
intro 28443
dne 28444
mp 3225 28439 28445
intro 28446
mp 3227 5258 5258
intro 28448
intro 28449
mp 3229 5258 28450
intro 28451
dne 28452
mp 3227 28447 28453
intro 28454
mp 763 5258 5258
intro 28456
intro 28457
mp 3229 5258 28458
intro 28459
dne 28460
mp 763 28455 28461
intro 28462
mp 3230 28463 5258
mp 27735 5258 28464
intro 28465
gen 28466
mp 3232 5258 28467
intro 28468
dne 28469
mp 5784 5258 28470
intro 28471
gen 28472
mp 3235 5258 28473
intro 28474
dne 28475
intro 28476
gen 28477
gen 28478
mp 3239 28430 28479
intro 28480
imp 20370 89
imp 20466 20553
imp 28483 89
imp 28484 89
imp 20407 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
* 764 127
s 28494
= 184 28495
imp 28496 89
all 28497
imp 28498 89
* 1 28495
+ 28500 17
= 142 28501
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
imp 28499 28506
imp 28507 89
* 3784 127
s 28509
= 1339 28510
imp 28511 89
all 28512
imp 28513 89
* 1 28510
+ 28515 18
= 142 28516
imp 28517 89
all 28518
imp 28519 89
imp 28520 89
imp 28514 28521
imp 28522 89
imp 28523 89
imp 20466 28524
imp 28525 89
imp 28526 89
imp 28508 28527
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
all 28533
= 592 591
imp 28535 89
all 28536
imp 28537 89
spec 2900 127 5258
spec 107 313 5258
mp 28538 28539 28540
imp 20551 22670
imp 28542 89
imp 28543 89
imp 20495 28544
imp 28545 89
imp 28546 89
all 28547
imp 28548 89
imp 28549 89
all 28550
imp 28551 89
imp 20670 23154
imp 28553 89
imp 28554 89
imp 20614 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
imp 1572 20484
imp 28564 89
imp 28565 89
imp 1098 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
all 28572
imp 28573 89
= 394 25
imp 28575 89
imp 20551 28576
imp 28577 89
imp 28578 89
imp 28574 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
spec 28561 5 5258
spec 28582 1 5258
= 394 1091
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
imp 1090 28591
imp 28592 89
= 394 1305
imp 28594 89
all 28595
imp 28596 89
imp 28597 89
imp 1303 28598
imp 28599 89
= 720 492
imp 28601 89
all 28602
imp 28603 89
imp 28604 89
imp 490 28605
imp 28606 89
= 720 1348
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 1346 28612
imp 28613 89
imp 28614 89
imp 7996 28615
imp 28616 89
imp 28617 89
imp 28607 28618
imp 28619 89
imp 28620 89
all 28621
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 9404 28626
all 28627
imp 28628 89
imp 28600 28629
imp 28630 89
imp 28631 89
imp 28593 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
spec 20405 127 5258
= 246 28088
imp 28639 89
all 28640
imp 28641 89
+ 28093 0
= 142 28643
imp 28644 89
all 28645
imp 28646 89
imp 28647 89
imp 28642 28648
imp 28649 89
* 313 542
s 28651
= 184 28652
imp 28653 89
all 28654
imp 28655 89
* 1 28652
+ 28657 17
= 549 28658
imp 28659 89
all 28660
imp 28661 89
imp 28662 89
imp 28656 28663
imp 28664 89
* 1340 542
s 28666
= 1339 28667
imp 28668 89
all 28669
imp 28670 89
* 1 28667
+ 28672 18
= 549 28673
imp 28674 89
all 28675
imp 28676 89
imp 28677 89
imp 28671 28678
imp 28679 89
imp 28680 89
imp 3039 28681
imp 28682 89
imp 28683 89
imp 28665 28684
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
imp 28689 89
all 28690
imp 28691 89
imp 2929 28692
all 28693
imp 28694 89
imp 28508 28695
imp 28696 89
imp 28697 89
imp 28650 28698
imp 28699 89
spec 28635 17 5258
mp 28650 5258 5258
mp 28508 5258 5258
* 313 549
s 28704
= 184 28705
imp 28706 89
all 28707
imp 28708 89
* 1 28705
+ 28710 17
= 720 28711
imp 28712 89
all 28713
imp 28714 89
imp 28715 89
imp 28709 28716
imp 28717 89
* 1340 549
s 28719
= 1339 28720
imp 28721 89
all 28722
imp 28723 89
* 1 28720
+ 28725 18
= 720 28726
imp 28727 89
all 28728
imp 28729 89
imp 28730 89
imp 28724 28731
imp 28732 89
imp 28733 89
imp 7996 28734
imp 28735 89
imp 28736 89
imp 28718 28737
imp 28738 89
imp 28739 89
all 28740
imp 28741 89
imp 28742 89
all 28743
imp 28744 89
imp 7810 28745
spec 28746 1 5258
= 5452 1297
imp 28748 89
all 28749
imp 28750 89
= 5512 5
imp 28752 89
all 28753
imp 28754 89
imp 28755 201
imp 1213 28756
spec 11501 542 11502
spec 28757 764 28758
mp 2929 28759 5258
spec 117 542 5258
mp 28751 28760 28761
mp 3803 28747 28762
intro 28763
gen 28764
mp 28694 28703 28765
intro 28766
mp 28697 28702 28767
intro 28768
mp 28700 28701 28769
intro 28770
mp 28637 28638 28771
intro 28772
mp 20407 5258 28773
mp 20466 5258 5258
= 1143 28510
imp 28776 89
all 28777
imp 28778 89
+ 28515 394
= 142 28780
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
imp 28779 28785
imp 28786 89
* 7791 142
s 28788
= 3580 28789
imp 28790 89
all 28791
imp 28792 89
* 1 28789
+ 28794 542
= 394 28795
imp 28796 89
all 28797
imp 28798 89
imp 28799 89
imp 28793 28800
imp 28801 89
= 7 28789
imp 28803 89
all 28804
imp 28805 89
+ 28794 5
= 394 28807
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 28806 28812
imp 28813 89
imp 28814 8950
imp 28802 28815
* 3573 394
s 28817
= 184 28818
imp 28819 89
all 28820
imp 28821 89
* 1 28818
+ 28823 17
= 542 28824
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
imp 28822 28829
imp 28830 89
= 7 28818
imp 28832 89
all 28833
imp 28834 89
+ 28823 5
= 542 28836
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 28835 28841
imp 28842 89
imp 28843 119
imp 28831 28844
all 28845
= 7 28652
imp 28847 89
all 28848
imp 28849 89
+ 28657 5
= 549 28851
imp 28852 89
all 28853
imp 28854 89
imp 28855 89
imp 28850 28856
imp 28857 89
imp 28858 119
imp 28665 28859
all 28860
all 28861
= 720 647
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
imp 646 28867
imp 28868 89
imp 28869 119
imp 28607 28870
all 28871
all 28872
all 28873
spec 660 127 5258
spec 28874 17 28875
spec 28862 593 28876
spec 28846 142 28877
spec 28816 8 28878
mp 28787 28879 5258
mp 28523 28880 5258
mp 20552 28775 28881
intro 28882
mp 28484 28774 28883
intro 28884
mp 28487 28586 28885
intro 28886
mp 28584 28585 28887
intro 28888
intro 28889
mp 28523 5258 5258
intro 28891
intro 28892
mp 28525 5258 28893
intro 28894
dne 28895
mp 28523 28890 28896
intro 28897
intro 28775
intro 28899
mp 28525 5258 28900
intro 28901
dne 28902
mp 20466 28898 28903
intro 28904
mp 28526 5258 5258
intro 28906
intro 28907
mp 28528 5258 28908
intro 28909
dne 28910
mp 28526 28905 28911
intro 28912
intro 28703
intro 28914
mp 28528 5258 28915
intro 28916
dne 28917
mp 28508 28913 28918
intro 28919
mp 28529 28920 5258
mp 28563 5258 28921
intro 28922
gen 28923
mp 28531 5258 28924
intro 28925
dne 28926
mp 28552 5258 28927
intro 28928
gen 28929
mp 28534 28541 28930
intro 28931
dne 28932
intro 28933
mp 2901 5258 5258
intro 28935
intro 28936
mp 2903 5258 28937
intro 28938
dne 28939
mp 2901 28934 28940
intro 28941
mp 807 5258 5258
intro 28943
intro 28944
mp 2903 5258 28945
intro 28946
dne 28947
mp 807 28942 28948
intro 28949
mp 2904 5258 5258
intro 28951
intro 28952
mp 2906 5258 28953
intro 28954
dne 28955
mp 2904 28950 28956
intro 28957
mp 2906 5258 28170
intro 28959
dne 28960
mp 1098 28958 28961
intro 28962
mp 2907 28963 5258
mp 28493 5258 28964
intro 28965
gen 28966
mp 2909 5258 28967
intro 28968
dne 28969
mp 28482 5258 28970
intro 28971
gen 28972
mp 2912 5258 28973
intro 28974
dne 28975
intro 28976
gen 28977
gen 28978
gen 28979
gen 28980
mp 3206 28481 28981
intro 28982
imp 2913 89
all 28984
imp 28985 89
imp 2892 28986
all 28987
imp 3389 89
all 28989
imp 28990 89
ind 2892
spec 28989 0 5258
imp 3323 1329
imp 28994 89
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
all 28999
imp 29000 89
imp 29001 1356
imp 29002 89
imp 29003 89
imp 499 29004
imp 29005 89
imp 29006 89
all 29007
imp 29008 89
imp 29009 89
all 29010
imp 29011 89
imp 1102 29012
all 29013
imp 29014 89
imp 1098 29015
imp 29016 89
imp 29017 89
imp 1098 29018
imp 29019 89
imp 29020 89
all 29021
imp 29022 89
imp 29023 89
all 29024
imp 29025 89
spec 1382 5 5258
spec 29026 1 29027
mp 1381 28993 29028
intro 29029
mp 28991 28992 29030
imp 20186 89
all 29032
imp 29033 89
imp 2709 89
all 29035
imp 10420 89
all 29037
imp 11074 206
= 1549 968
imp 4007 2191
imp 29041 89
imp 29042 89
imp 29040 29043
imp 29044 89
imp 29045 89
all 29046
imp 29047 89
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
all 29052
imp 29053 89
imp 29054 89
all 29055
imp 29056 89
imp 14823 29057
imp 29058 89
imp 29039 29059
imp 29060 89
imp 29061 89
all 29062
imp 29063 89
spec 2497 127 5258
spec 29064 5 29065
imp 3188 89
all 29067
imp 29068 89
imp 4058 89
all 29070
imp 5474 89
all 29072
imp 29073 89
spec 1052 127 5258
spec 29074 17 29075
imp 20358 89
all 29077
imp 29078 89
= 378 59
imp 29080 89
imp 3177 29081
imp 29082 89
imp 29083 89
imp 3134 29084
imp 29085 89
imp 29086 89
all 29087
imp 29088 89
imp 29089 89
all 29090
imp 29091 89
spec 29077 59 5258
imp 2641 3494
imp 1659 27139
imp 29095 89
imp 29096 89
imp 2647 29097
imp 29098 89
imp 29099 89
all 29100
imp 29101 89
imp 29102 89
all 29103
imp 29104 89
imp 29105 89
all 29106
imp 29107 89
imp 29108 89
all 29109
imp 29110 89
imp 2646 29111
imp 29112 89
imp 29094 29113
imp 29114 89
= 69 70
imp 29116 89
imp 2698 29117
imp 29118 89
imp 29119 89
imp 29115 29120
imp 29121 89
imp 29122 89
all 29123
imp 29124 89
spec 29090 5 5258
= 59 59
imp 29127 89
imp 4058 29128
imp 29129 89
imp 29130 89
imp 4028 29131
imp 29132 89
spec 29123 1 5258
mp 29127 11412 10174
intro 29135
mp 29130 11428 29136
intro 29137
mp 29133 29134 29138
intro 29139
mp 29125 29126 29140
intro 29141
mp 29092 29093 29142
intro 29143
mp 29079 5258 29144
intro 29145
gen 29146
mp 29071 29076 29147
intro 29148
dne 29149
mp 29069 5258 29150
intro 29151
gen 29152
mp 29038 29066 29153
intro 29154
dne 29155
imp 20393 89
all 29157
imp 29158 89
spec 29157 8 5258
imp 13021 3053
imp 29161 89
imp 29162 89
imp 1098 29163
imp 29164 89
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
all 29169
imp 29170 89
+ 13225 1
= 29172 3786
imp 29173 89
all 29174
imp 29175 89
+ 3791 1549
= 17 29177
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
imp 29176 29182
imp 29183 89
imp 29184 3920
imp 29185 89
imp 29186 89
imp 1098 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 3188 29195
imp 29171 29196
= 2711 7793
imp 29198 89
all 29199
imp 29200 89
+ 7798 1386
= 17 29202
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
imp 29201 29207
imp 29208 89
imp 29209 10624
imp 29210 89
imp 29211 89
imp 1098 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
all 29218
imp 29219 89
imp 20358 29220
imp 20299 29221
all 29222
imp 2502 8270
all 29224
imp 29225 89
imp 1899 29226
imp 29227 89
imp 29228 89
imp 1098 29229
imp 29230 89
imp 29231 89
all 29232
imp 29233 89
imp 29234 89
all 29235
imp 29236 89
imp 2730 8270
all 29238
imp 29239 89
imp 2726 29240
imp 29241 89
imp 29242 89
imp 1098 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 3364 29251
imp 29237 29252
all 29253
all 29254
imp 8476 2604
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
imp 29263 1356
imp 29264 89
imp 29265 89
imp 499 29266
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
imp 29271 89
all 29272
imp 29273 89
imp 2502 29274
all 29275
imp 29276 89
imp 1899 29277
imp 29278 89
imp 29279 89
imp 1098 29280
imp 29281 89
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
all 29286
imp 29287 89
imp 2823 2701
imp 29289 89
imp 29290 89
all 29291
imp 29292 89
imp 29293 89
all 29294
imp 29295 89
imp 2730 29274
all 29297
imp 29298 89
imp 2726 29299
imp 29300 89
imp 29301 89
imp 1098 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
all 29308
imp 29309 89
imp 29296 29310
imp 29288 29311
all 29312
all 29313
all 29314
spec 2750 142 5258
spec 29315 127 29316
spec 29255 17 29317
spec 29223 5 29318
spec 29197 1 29319
mp 2637 29320 5258
mp 2709 29321 5258
mp 2744 29160 29322
intro 29323
mp 29159 5258 29324
intro 29325
gen 29326
mp 29036 29156 29327
intro 29328
dne 29329
mp 29034 5258 29330
intro 29331
gen 29332
mp 2891 5258 29333
intro 29334
dne 29335
intro 29336
gen 29337
mp 28988 29031 29338
gen 29339
gen 29340
mp 2895 28983 29341
intro 29342
s 2142
+ 29344 1
= 29345 3786
imp 29346 89
all 29347
imp 29348 89
+ 3791 2142
= 17 29350
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
imp 29349 29355
imp 29356 89
imp 29357 3920
imp 29358 89
imp 29359 89
imp 1098 29360
imp 29361 89
imp 29362 89
all 29363
imp 29364 89
imp 29365 89
all 29366
imp 29367 89
s 12230
+ 29369 1
= 29370 7793
imp 29371 89
all 29372
imp 29373 89
+ 7798 12230
= 17 29375
imp 29376 89
all 29377
imp 29378 89
imp 29379 89
imp 29374 29380
imp 29381 89
imp 29382 10624
imp 29383 89
imp 29384 89
imp 1098 29385
imp 29386 89
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
all 29391
imp 29392 89
= 7 411
imp 29394 89
all 29395
imp 29396 89
* 1 411
+ 29398 5
= 542 29399
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
imp 29397 29404
imp 29405 89
imp 29406 355
imp 18620 29407
all 29408
all 29409
imp 29410 89
imp 29382 29411
imp 29412 89
imp 29413 89
all 29414
imp 29415 89
imp 29416 89
all 29417
imp 558 355
imp 3684 29419
all 29420
all 29421
imp 29422 89
imp 3702 29423
imp 29424 89
imp 29425 89
all 29426
imp 29427 89
imp 29428 89
all 29429
imp 29430 89
= 968 722
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
imp 719 29436
imp 29437 89
imp 29438 355
imp 713 29439
all 29440
all 29441
imp 29442 89
imp 709 29443
imp 29444 89
imp 29445 89
all 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
all 29451
all 29452
spec 745 5 5258
spec 29453 1 29454
spec 743 591 29455
spec 29431 4144 29456
s 12327
+ 29458 1
= 29459 3689
imp 29460 89
all 29461
imp 29462 89
+ 3694 12327
= 17 29464
imp 29465 89
all 29466
imp 29467 89
imp 29468 89
imp 29463 29469
imp 29470 89
imp 29471 20589
imp 29472 89
imp 29473 89
imp 1098 29474
imp 29475 89
imp 29476 89
all 29477
imp 29478 89
imp 29479 89
all 29480
imp 29481 89
s 12404
+ 29483 1
= 29484 2379
imp 29485 89
all 29486
imp 29487 89
+ 2384 12404
= 17 29489
imp 29490 89
all 29491
imp 29492 89
imp 29493 89
imp 29488 29494
imp 29495 89
imp 9062 8528
all 29497
imp 29498 89
imp 29496 29499
imp 29500 89
imp 29501 89
imp 1098 29502
imp 29503 89
imp 29504 89
all 29505
imp 29506 89
imp 29507 89
all 29508
imp 29509 89
= 127 1091
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
imp 1090 29515
imp 29516 89
= 127 29464
imp 29518 89
all 29519
imp 29520 89
imp 29521 89
imp 29463 29522
imp 29523 89
= 542 1348
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
imp 1346 29529
imp 29530 89
imp 29531 89
imp 8259 29532
imp 29533 89
imp 29534 89
imp 28123 29535
imp 29536 89
imp 29537 89
all 29538
imp 29539 89
imp 29540 89
all 29541
imp 29542 89
imp 8133 29543
all 29544
imp 29545 89
imp 29524 29546
imp 29547 89
imp 29548 89
imp 29517 29549
imp 29550 89
imp 29551 89
all 29552
imp 29553 89
spec 29508 5 5258
spec 29552 1 5258
= 246 1297
imp 29557 89
all 29558
imp 29559 89
= 246 1396
imp 29561 89
all 29562
imp 29563 89
* 51 142
s 29565
= 7 29566
imp 29567 89
all 29568
imp 29569 89
* 1 29566
+ 29571 5
= 394 29572
imp 29573 89
all 29574
imp 29575 89
imp 29576 89
imp 29570 29577
imp 29578 89
imp 29579 28084
imp 29564 29580
spec 29409 0 5258
spec 29581 0 29582
spec 250 542 5258
mp 29560 29583 29584
mp 28650 29585 5258
mp 1098 5258 29586
mp 29382 5258 5258
imp 5436 89
imp 7996 28681
imp 29590 89
imp 29591 89
imp 28665 29592
imp 29593 89
imp 29594 89
all 29595
imp 29596 89
imp 29597 89
all 29598
imp 8259 28734
imp 29600 89
imp 29601 89
imp 28718 29602
imp 29603 89
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 9408 29610
spec 29611 1 5258
mp 9404 29612 5258
* 591 394
s 29614
= 184 29615
imp 29616 89
all 29617
imp 29618 89
* 1 29615
+ 29620 17
= 542 29621
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
imp 29619 29626
imp 29627 89
imp 1392 8234
all 29629
all 29630
imp 29631 3166
imp 29632 89
imp 29633 89
imp 763 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
imp 29642 1326
imp 29643 89
imp 29644 89
imp 23069 29645
imp 29646 89
imp 29647 89
all 29648
imp 29649 89
imp 29650 89
all 29651
imp 29652 89
* 792 394
s 29654
= 1339 29655
imp 29656 89
all 29657
imp 29658 89
* 1 29655
+ 29660 18
= 542 29661
imp 29662 89
all 29663
imp 29664 89
imp 29665 89
imp 29659 29666
imp 29667 89
imp 29668 89
imp 29653 29669
imp 29670 89
imp 29671 89
imp 29628 29672
imp 29673 89
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
all 29678
imp 29679 89
* 593 542
s 29681
= 184 29682
imp 29683 89
all 29684
imp 29685 89
* 1 29682
+ 29687 17
= 549 29688
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
imp 29686 29693
imp 29694 89
= 8409 549
imp 29696 89
all 29697
imp 29698 89
imp 29699 1109
= 5452 2940
imp 29701 89
all 29702
imp 29703 89
= 10119 2767
imp 8455 20312
imp 29706 89
imp 29707 89
imp 29705 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
imp 29716 89
all 29717
imp 29718 89
imp 29719 89
all 29720
imp 29721 89
imp 29704 29722
imp 29723 89
imp 29700 29724
imp 29725 89
imp 1554 8492
all 29727
all 29728
imp 29729 7557
imp 29730 89
imp 29731 89
imp 763 29732
imp 29733 89
imp 29734 89
all 29735
imp 29736 89
imp 29737 89
all 29738
imp 29739 89
imp 29740 1326
imp 29741 89
imp 29742 89
imp 29726 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
* 2099 542
s 29752
= 1339 29753
imp 29754 89
all 29755
imp 29756 89
* 1 29753
+ 29758 18
= 549 29759
imp 29760 89
all 29761
imp 29762 89
imp 29763 89
imp 29757 29764
imp 29765 89
imp 29766 89
imp 29751 29767
imp 29768 89
imp 29769 89
imp 29695 29770
imp 29771 89
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
= 695 29615
imp 29779 89
all 29780
imp 29781 89
+ 29620 127
= 542 29783
imp 29784 89
all 29785
imp 29786 89
imp 29787 89
imp 29782 29788
imp 29789 89
+ 13238 1
= 29791 29655
imp 29792 89
all 29793
imp 29794 89
+ 29660 150
= 542 29796
imp 29797 89
all 29798
imp 29799 89
imp 29800 89
imp 29795 29801
imp 29802 89
imp 29803 89
imp 29653 29804
imp 29805 89
imp 29806 89
imp 29790 29807
imp 29808 89
imp 29809 89
all 29810
imp 29811 89
spec 29776 5 5258
spec 29810 1 5258
= 695 1973
imp 29815 89
all 29816
imp 29817 89
= 592 1182
imp 29819 89
all 29820
imp 29821 89
* 591 549
s 29823
= 7 29824
imp 29825 89
all 29826
imp 29827 89
* 1 29824
+ 29829 5
= 720 29830
imp 29831 89
all 29832
imp 29833 89
imp 29834 89
imp 29828 29835
imp 29836 89
= 7 29615
imp 29838 89
all 29839
imp 29840 89
+ 29620 5
= 542 29842
imp 29843 89
all 29844
imp 29845 89
imp 29846 89
imp 29841 29847
imp 29848 89
imp 29837 29849
imp 29822 29850
imp 2039 978
all 29852
spec 29853 17 5258
spec 29851 5 29854
mp 29818 29855 5258
mp 28665 29856 5258
mp 499 5258 29857
mp 7996 5258 5258
+ 1340 1
= 29860 1973
imp 29861 89
all 29862
imp 29863 89
= 2429 1182
imp 29865 89
all 29866
imp 29867 89
* 792 549
s 29869
= 7 29870
imp 29871 89
all 29872
imp 29873 89
* 1 29870
+ 29875 5
= 720 29876
imp 29877 89
all 29878
imp 29879 89
imp 29880 89
imp 29874 29881
imp 29882 89
= 7 29655
imp 29884 89
all 29885
imp 29886 89
+ 29660 5
= 542 29888
imp 29889 89
all 29890
imp 29891 89
imp 29892 89
imp 29887 29893
imp 29894 89
imp 29883 29895
imp 29868 29896
spec 29853 183 5258
spec 29897 8 29898
= 695 1388
imp 29900 89
all 29901
imp 29902 89
= 2429 6
imp 29904 89
all 29905
imp 29906 89
imp 15623 29907
spec 190 183 5258
spec 29908 968 29909
mp 29903 29910 5258
mp 29864 29899 29911
mp 28680 29912 5258
mp 1355 29859 29913
intro 29914
mp 7998 29858 29915
intro 29916
mp 8001 29814 29917
intro 29918
mp 29812 29813 29919
intro 29920
intro 29921
mp 28680 5258 5258
intro 29923
intro 29924
mp 29590 5258 29925
intro 29926
dne 29927
mp 28680 29922 29928
intro 29929
intro 29859
intro 29931
mp 29590 5258 29932
intro 29933
dne 29934
mp 7996 29930 29935
intro 29936
mp 29591 5258 5258
intro 29938
intro 29939
mp 29593 5258 29940
intro 29941
dne 29942
mp 29591 29937 29943
intro 29944
mp 28665 5258 5258
intro 29946
intro 29947
mp 29593 5258 29948
intro 29949
dne 29950
mp 28665 29945 29951
intro 29952
mp 29594 29953 5258
mp 29778 5258 29954
intro 29955
gen 29956
mp 29596 5258 29957
intro 29958
dne 29959
mp 29680 5258 29960
intro 29961
gen 29962
mp 29599 29613 29963
intro 29964
dne 29965
intro 29966
= 8 720
imp 29968 89
all 29969
imp 29970 89
spec 225 1 5258
spec 224 549 29972
spec 281 549 14828
mp 7810 29974 5258
mp 29971 29973 29975
mp 29589 29976 5258
mp 9404 29967 29977
mp 8007 5258 29978
intro 29979
= 184 414
imp 29981 89
all 29982
imp 29983 89
* 1 414
+ 29985 17
= 542 29986
imp 29987 89
all 29988
imp 29989 89
imp 29990 89
imp 29984 29991
imp 29992 89
* 1340 394
s 29994
= 1339 29995
imp 29996 89
all 29997
imp 29998 89
* 1 29995
+ 30000 18
= 542 30001
imp 30002 89
all 30003
imp 30004 89
imp 30005 89
imp 29999 30006
imp 30007 89
imp 30008 89
imp 8259 30009
imp 30010 89
imp 30011 89
imp 29993 30012
imp 30013 89
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
subst 4655 1 549 5258 5577
* 1103 127
s 30022
= 3065 30023
imp 30024 89
all 30025
imp 30026 89
* 1 30023
+ 30028 720
= 142 30029
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
imp 30027 30034
imp 30035 89
imp 21120 1326
imp 30037 89
imp 30038 89
imp 21106 30039
imp 30040 89
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
all 30045
imp 30046 89
+ 720 5
s 30048
+ 30049 1
* 2377 127
s 30051
= 30050 30052
imp 30053 89
all 30054
imp 30055 89
* 1 30052
+ 30057 30048
= 142 30058
imp 30059 89
all 30060
imp 30061 89
imp 30062 89
imp 30056 30063
imp 30064 89
imp 30065 89
imp 30047 30066
imp 30067 89
imp 30068 89
imp 30036 30069
imp 30070 89
imp 30071 89
all 30072
imp 30073 89
* 1973 142
s 30075
= 184 30076
imp 30077 89
all 30078
imp 30079 89
* 1 30076
+ 30081 17
= 394 30082
imp 30083 89
all 30084
imp 30085 89
imp 30086 89
imp 30080 30087
imp 30088 89
* 2043 142
s 30090
= 1339 30091
imp 30092 89
all 30093
imp 30094 89
* 1 30091
+ 30096 18
= 394 30097
imp 30098 89
all 30099
imp 30100 89
imp 30101 89
imp 30095 30102
imp 30103 89
imp 30104 89
imp 23152 30105
imp 30106 89
imp 30107 89
imp 30089 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
spec 30114 542 5258
* 1396 17
s 30116
= 1611 30117
imp 30118 89
all 30119
imp 30120 89
* 1 30117
+ 30122 549
= 127 30123
imp 30124 89
all 30125
imp 30126 89
imp 30127 89
imp 30121 30128
imp 30129 89
imp 20659 24161
imp 30131 89
imp 30132 89
imp 20645 30133
imp 30134 89
imp 30135 89
all 30136
imp 30137 89
imp 30138 89
all 30139
imp 30140 89
* 3573 17
s 30142
= 29459 30143
imp 30144 89
all 30145
imp 30146 89
* 1 30143
+ 30148 12327
= 127 30149
imp 30150 89
all 30151
imp 30152 89
imp 30153 89
imp 30147 30154
imp 30155 89
imp 30156 89
imp 30141 30157
imp 30158 89
imp 30159 89
imp 30130 30160
imp 30161 89
spec 30072 394 5258
* 1396 142
s 30164
= 1611 30165
imp 30166 89
all 30167
imp 30168 89
* 1 30165
+ 30170 549
= 394 30171
imp 30172 89
all 30173
imp 30174 89
imp 30175 89
imp 30169 30176
imp 30177 89
* 1103 394
s 30179
= 7 30180
imp 30181 89
all 30182
imp 30183 89
* 1 30180
+ 30185 5
= 542 30186
imp 30187 89
all 30188
imp 30189 89
imp 30190 89
imp 30184 30191
imp 30192 89
= 7 30023
imp 30194 89
all 30195
imp 30196 89
+ 30028 5
= 142 30198
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
imp 30197 30203
imp 30204 89
imp 30193 30205
imp 18426 30206
imp 558 992
imp 3684 30208
all 30209
spec 30210 549 5258
spec 30207 542 30211
spec 107 1297 5258
mp 18268 30212 30213
mp 30178 30214 5258
mp 30130 5258 30215
mp 30141 5258 5258
mp 30156 30217 5258
intro 30218
mp 30159 30216 30219
intro 30220
mp 30162 30163 30221
intro 30222
mp 30074 30115 30223
intro 30224
subst 30020 549 1 30021 30225
mp 8007 5258 30226
intro 30227
mp 29589 29980 30228
intro 30229
dne 30230
intro 30231
gen 30232
mp 10623 29588 30233
intro 30234
mp 29384 29587 30235
intro 30236
mp 29387 29556 30237
intro 30238
mp 29554 29555 30239
intro 30240
intro 30241
mp 29410 5258 5258
intro 30243
intro 30244
mp 29412 5258 30245
intro 30246
dne 30247
mp 29410 30242 30248
intro 30249
intro 29588
intro 30251
mp 29412 5258 30252
intro 30253
dne 30254
mp 29382 30250 30255
intro 30256
mp 29413 30257 5258
mp 29510 5258 30258
intro 30259
gen 30260
mp 29415 5258 30261
intro 30262
dne 30263
mp 29482 5258 30264
intro 30265
gen 30266
mp 29418 29457 30267
intro 30268
dne 30269
intro 30270
mp 2625 5258 5258
intro 30272
intro 30273
mp 2627 5258 30274
intro 30275
dne 30276
mp 2625 30271 30277
intro 30278
mp 1899 5258 5258
intro 30280
intro 30281
mp 2627 5258 30282
intro 30283
dne 30284
mp 1899 30279 30285
intro 30286
mp 2628 5258 5258
intro 30288
intro 30289
mp 2630 5258 30290
intro 30291
dne 30292
mp 2628 30287 30293
intro 30294
mp 2630 5258 28170
intro 30296
dne 30297
mp 1098 30295 30298
intro 30299
mp 2631 30300 5258
mp 29393 5258 30301
intro 30302
gen 30303
mp 2633 5258 30304
intro 30305
dne 30306
mp 29368 5258 30307
intro 30308
gen 30309
mp 2636 5258 30310
intro 30311
dne 30312
intro 30313
intro 30314
gen 30315
gen 30316
gen 30317
gen 30318
gen 30319
mp 2751 29343 30320
intro 30321
= 29860 17
imp 30323 89
all 30324
imp 30325 89
imp 30326 206
= 1549 764
imp 9058 89
imp 2376 30329
imp 30330 89
imp 30331 89
imp 763 30332
imp 30333 89
imp 30334 89
all 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30340 2191
imp 30341 89
imp 30342 89
imp 30328 30343
imp 30344 89
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
all 30355
imp 30356 89
imp 14755 30357
imp 30358 89
imp 30327 30359
imp 30360 89
imp 30361 89
all 30362
imp 30363 89
all 30364
imp 2497 30365
all 30366
imp 255 206
= 1549 0
imp 17819 2191
imp 30370 89
imp 30371 89
imp 30369 30372
imp 30373 89
imp 30374 89
all 30375
imp 30376 89
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 13625 30386
imp 30387 89
imp 30368 30388
imp 30389 89
imp 30390 89
all 30391
imp 30392 89
all 30393
ind 2497
imp 259 1384
= 1386 0
imp 17819 1459
imp 30398 89
imp 30399 89
imp 30397 30400
imp 30401 89
imp 30402 89
all 30403
imp 30404 89
imp 30405 89
all 30406
imp 30407 89
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
all 30412
imp 30413 89
imp 4237 30414
imp 30415 89
imp 30396 30416
imp 30417 89
spec 30391 0 5258
imp 259 30418
spec 1482 0 5258
spec 30420 1 30421
mp 259 30422 14020
mp 30418 30419 30423
intro 30424
mp 30393 5258 30425
intro 30426
imp 259 1738
imp 17819 2336
imp 30429 89
imp 30430 89
imp 30397 30431
imp 30432 89
imp 30433 89
all 30434
imp 30435 89
imp 30436 89
all 30437
imp 30438 89
imp 30439 89
all 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
imp 4237 30445
imp 30446 89
imp 30428 30447
imp 30448 89
spec 30391 51 5258
spec 1819 0 5258
subst 30449 0 1 13947 30451
mp 30449 30450 30452
intro 30453
mp 30393 5258 30454
intro 30455
mp 207 30427 30456
intro 30457
dne 30458
gen 30459
mp 30394 30395 30460
spec 213 1 5258
mp 207 30462 5258
= 2429 127
imp 30464 89
all 30465
imp 30466 89
imp 30467 206
= 2227 1297
imp 2463 2304
imp 30470 89
imp 30471 89
imp 30469 30472
imp 30473 89
imp 30474 89
all 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 14833 30486
imp 30487 89
imp 30468 30488
imp 30489 89
imp 30490 89
all 30491
imp 30492 89
imp 3973 206
= 1549 549
imp 2252 2191
imp 30496 89
imp 30497 89
imp 30495 30498
imp 30499 89
imp 30500 89
all 30501
imp 30502 89
imp 30503 89
all 30504
imp 30505 89
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
all 30510
imp 30511 89
imp 11641 30512
imp 30513 89
imp 30494 30514
imp 30515 89
imp 30516 89
all 30517
= 1143 17
imp 30519 89
all 30520
imp 30521 89
imp 30522 206
= 1549 720
imp 1965 2191
imp 30525 89
imp 30526 89
imp 30524 30527
imp 30528 89
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
all 30533
imp 30534 89
imp 30535 89
all 30536
imp 30537 89
imp 30538 89
all 30539
imp 30540 89
imp 14818 30541
imp 30542 89
imp 30523 30543
imp 30544 89
imp 30545 89
all 30546
imp 30547 89
spec 30548 1 5258
= 2100 142
imp 30550 89
all 30551
imp 30552 89
imp 30553 206
= 143 593
imp 30555 89
all 30556
imp 30557 89
= 1940 1396
imp 2141 4779
imp 30560 89
imp 30561 89
imp 30559 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
imp 30567 89
all 30568
imp 30569 89
imp 30570 89
all 30571
imp 30572 89
imp 30573 89
all 30574
imp 30575 89
imp 30558 30576
imp 30577 89
imp 30554 30578
imp 30579 89
imp 30580 89
all 30581
imp 30582 89
= 1143 313
imp 30584 89
all 30585
imp 30586 89
imp 30587 206
= 2368 720
imp 1965 2407
imp 30590 89
imp 30591 89
imp 30589 30592
imp 30593 89
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
all 30598
imp 30599 89
imp 30600 89
all 30601
imp 30602 89
imp 30603 89
all 30604
imp 30605 89
imp 4436 30606
imp 30607 89
imp 30588 30608
imp 30609 89
imp 30610 89
all 30611
spec 29064 6 5258
= 26895 394
imp 30614 89
all 30615
imp 30616 89
imp 30617 206
= 1111 764
imp 30619 89
all 30620
imp 30621 89
= 1116 1103
imp 26917 11322
imp 30624 89
imp 30625 89
imp 30623 30626
imp 30627 89
imp 30628 89
all 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
imp 30622 30640
imp 30641 89
imp 30618 30642
imp 30643 89
imp 30644 89
all 30645
imp 30646 89
imp 30553 231
imp 2000 2148
imp 30649 89
imp 30650 89
imp 2141 30651
imp 30652 89
imp 30653 89
imp 30559 30654
imp 30655 89
imp 30656 89
all 30657
imp 30658 89
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
all 30663
imp 30664 89
imp 30665 89
all 30666
imp 30667 89
imp 30558 30668
imp 30669 89
imp 30648 30670
imp 30671 89
spec 30645 8 5258
= 26895 5
imp 30674 89
all 30675
imp 30676 89
= 18 0
imp 30677 30678
= 8 764
imp 30680 89
all 30681
imp 30682 89
= 1386 1103
* 59 12230
= 30685 17
imp 30686 89
imp 1243 30687
imp 30688 89
imp 30689 89
imp 1450 30690
imp 30691 89
imp 30692 89
imp 26917 30693
imp 30694 89
imp 30695 89
imp 30684 30696
imp 30697 89
imp 30698 89
all 30699
imp 30700 89
imp 30701 89
all 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30683 30710
imp 30711 89
imp 30679 30712
imp 30713 89
subst 4890 127 183 5258 11393
imp 3977 3494
imp 2000 3501
imp 30717 89
imp 30718 89
imp 4007 30719
imp 30720 89
imp 30721 89
imp 3983 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
imp 30727 89
all 30728
imp 30729 89
imp 30730 89
all 30731
imp 30732 89
imp 30733 89
all 30734
imp 30735 89
imp 3982 30736
imp 30737 89
imp 30716 30738
imp 30739 89
= 3580 591
imp 30741 89
all 30742
imp 30743 89
imp 30744 206
= 2034 968
imp 4007 2077
imp 30747 89
imp 30748 89
imp 30746 30749
imp 30750 89
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
all 30755
imp 30756 89
imp 30757 89
all 30758
imp 30759 89
imp 30760 89
all 30761
imp 30762 89
imp 11048 30763
imp 30764 89
imp 30745 30765
imp 30766 89
= 26895 591
imp 30768 89
all 30769
imp 30770 89
imp 30771 13622
= 592 764
imp 30773 89
all 30774
imp 30775 89
= 2034 1103
imp 2070 27194
imp 30778 89
imp 30779 89
imp 26917 30780
imp 30781 89
imp 30782 89
imp 30777 30783
imp 30784 89
imp 30785 89
all 30786
imp 30787 89
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
imp 30794 89
all 30795
imp 30796 89
imp 30776 30797
imp 30798 89
imp 30772 30799
imp 30800 89
imp 30767 30801
imp 30740 30802
= 1611 593
imp 30804 89
all 30805
imp 30806 89
imp 30807 206
= 26905 1388
imp 1659 26957
imp 30810 89
imp 30811 89
imp 30809 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
imp 30820 89
all 30821
imp 30822 89
imp 30823 89
all 30824
imp 30825 89
imp 12235 30826
imp 30827 89
imp 30808 30828
imp 30829 89
= 26981 593
imp 30831 89
all 30832
imp 30833 89
imp 30834 231
= 1143 1297
imp 30836 89
all 30837
imp 30838 89
= 26905 1973
imp 26929 2148
imp 30841 89
imp 30842 89
imp 27015 30843
imp 30844 89
imp 30845 89
imp 30840 30846
imp 30847 89
imp 30848 89
all 30849
imp 30850 89
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
imp 30857 89
all 30858
imp 30859 89
imp 30839 30860
imp 30861 89
imp 30835 30862
imp 30863 89
imp 30830 30864
imp 2668 30865
all 30866
spec 27390 17 27391
spec 30867 5 30868
spec 30803 1 30869
mp 10398 30870 5258
mp 30610 30871 5258
subst 30714 183 127 30715 30872
mp 30672 30673 30873
intro 30874
mp 30647 5258 30875
intro 30876
gen 30877
mp 30612 30613 30878
intro 30879
dne 30880
mp 30583 5258 30881
intro 30882
gen 30883
mp 30518 30549 30884
intro 30885
dne 30886
mp 30493 5258 30887
intro 30888
gen 30889
mp 211 30463 30890
intro 30891
dne 30892
mp 30364 5258 30893
intro 30894
+ 772 1
= 30896 5
imp 30897 89
all 30898
imp 30899 89
imp 30900 1738
= 8 183
imp 30902 89
all 30903
imp 30904 89
= 1386 593
imp 3684 1139
all 30907
all 30908
= 1143 3689
imp 30910 89
all 30911
imp 30912 89
+ 3694 394
= 17 30914
imp 30915 89
all 30916
imp 30917 89
imp 30918 89
imp 30913 30919
imp 30920 89
imp 30921 89
imp 30909 30922
imp 30923 89
imp 30924 89
imp 763 30925
imp 30926 89
imp 30927 89
all 30928
imp 30929 89
imp 30930 89
all 30931
imp 30932 89
imp 30933 2336
imp 30934 89
imp 30935 89
imp 30906 30936
imp 30937 89
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
imp 30905 30950
imp 30951 89
imp 30901 30952
imp 30953 89
spec 30362 51 5258
= 29860 5
imp 30956 89
all 30957
imp 30958 89
imp 30959 1738
= 8 313
imp 30961 89
all 30962
imp 30963 89
= 1386 764
imp 30340 2336
imp 30966 89
imp 30967 89
imp 30965 30968
imp 30969 89
imp 30970 89
all 30971
imp 30972 89
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
all 30977
imp 30978 89
imp 30979 89
all 30980
imp 30981 89
imp 30964 30982
imp 30983 89
imp 30960 30984
imp 30985 89
spec 1819 6 5258
subst 30986 0 1 13947 30987
mp 30954 30955 30988
intro 30989
mp 30364 5258 30990
intro 30991
mp 207 30895 30992
intro 30993
dne 30994
gen 30995
intro 30996
gen 30997
mp 30367 30461 30998
mp 2498 30322 30999
intro 31000
imp 2221 89
imp 10015 89
imp 14880 89
imp 15470 15623
imp 665 31005
spec 225 17 5258
spec 31006 127 31007
imp 11068 89
imp 31009 6363
spec 1823 127 5258
spec 31010 17 31011
mp 31002 31012 5258
mp 2226 31008 31013
subst 4264 17 127 5258 9166
mp 10015 5258 31015
intro 31016
mp 31004 31014 31017
imp 2104 30678
imp 2070 30690
imp 31020 89
imp 31021 89
imp 2141 31022
imp 31023 89
imp 31024 89
imp 2106 31025
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
imp 31030 89
all 31031
imp 31032 89
imp 31033 89
all 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
imp 597 31039
imp 31040 89
imp 31019 31041
imp 31042 89
imp 2028 1109
imp 2070 1249
imp 31045 89
imp 31046 89
imp 1965 31047
imp 31048 89
imp 31049 89
imp 2035 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
imp 31055 89
all 31056
imp 31057 89
imp 31058 89
all 31059
imp 31060 89
imp 31061 89
all 31062
imp 31063 89
imp 2033 31064
imp 31065 89
imp 31044 31066
imp 31067 89
imp 1934 3494
imp 1965 30719
imp 31070 89
imp 31071 89
imp 1941 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 1939 31086
imp 31087 89
imp 31069 31088
imp 31089 89
+ 591 5
= 31091 394
imp 27130 4486
imp 1209 12247
imp 31094 89
imp 31095 89
imp 4007 31096
imp 31097 89
imp 31098 89
imp 27136 31099
imp 31100 89
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 27135 31113
imp 31114 89
imp 31093 31115
imp 31116 89
imp 26899 16639
+ 549 142
* 59 31119
= 31120 17
imp 31121 89
imp 1243 31122
imp 31123 89
imp 31124 89
imp 26929 31125
imp 31126 89
imp 31127 89
imp 26917 31128
imp 31129 89
imp 31130 89
imp 26906 31131
imp 31132 89
imp 31133 89
all 31134
imp 31135 89
imp 31136 89
all 31137
imp 31138 89
imp 31139 89
all 31140
imp 31141 89
imp 31142 89
all 31143
imp 31144 89
imp 26904 31145
imp 31146 89
imp 31118 31147
imp 31148 89
imp 27187 31149
imp 31117 31150
imp 31092 31151
+ 593 17
= 31153 542
imp 31154 27296
all 31155
+ 764 17
= 31157 549
= 3065 549
imp 31159 89
all 31160
imp 31161 89
imp 31162 1109
= 5452 720
imp 31164 89
all 31165
imp 31166 89
= 10119 1181
imp 3110 20312
imp 31169 89
imp 31170 89
imp 31168 31171
imp 31172 89
imp 31173 89
all 31174
imp 31175 89
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
imp 31182 89
all 31183
imp 31184 89
imp 31167 31185
imp 31186 89
imp 31163 31187
imp 31188 89
= 3065 1297
imp 31190 89
all 31191
imp 31192 89
imp 31193 206
= 10645 1181
imp 10680 2074
imp 31196 89
imp 31197 89
imp 3110 31198
imp 31199 89
imp 31200 89
imp 31195 31201
imp 31202 89
imp 31203 89
all 31204
imp 31205 89
imp 31206 89
all 31207
imp 31208 89
imp 31209 89
all 31210
imp 31211 89
imp 31212 89
all 31213
imp 31214 89
imp 11773 31215
imp 31216 89
imp 31194 31217
imp 31218 89
= 3574 1297
imp 31220 89
all 31221
imp 31222 89
imp 31223 231
= 1611 1396
imp 31225 89
all 31226
imp 31227 89
= 10645 1182
imp 10680 2148
imp 31230 89
imp 31231 89
imp 3621 31232
imp 31233 89
imp 31234 89
imp 31229 31235
imp 31236 89
imp 31237 89
all 31238
imp 31239 89
imp 31240 89
all 31241
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
all 31247
imp 31248 89
imp 31228 31249
imp 31250 89
imp 31224 31251
imp 31252 89
imp 31219 31253
imp 31189 31254
imp 31158 31255
all 31256
all 31257
= 1929 720
= 1104 142
imp 31260 89
all 31261
imp 31262 89
imp 31263 1109
= 143 968
imp 31265 89
all 31266
imp 31267 89
= 1940 1117
imp 1172 2003
imp 31270 89
imp 31271 89
imp 31269 31272
imp 31273 89
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
all 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
imp 31283 89
all 31284
imp 31285 89
imp 31268 31286
imp 31287 89
imp 31264 31288
imp 31289 89
= 1104 591
imp 31291 89
all 31292
imp 31293 89
imp 31294 206
= 2034 1117
imp 1172 2077
imp 31297 89
imp 31298 89
imp 31296 31299
imp 31300 89
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
imp 31310 89
all 31311
imp 31312 89
imp 11817 31313
imp 31314 89
imp 31295 31315
imp 31316 89
= 17672 591
imp 31318 89
all 31319
imp 31320 89
imp 31321 231
= 592 1103
imp 31323 89
all 31324
imp 31325 89
= 2034 1668
imp 17717 2151
imp 31328 89
imp 31329 89
imp 31327 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 31335 89
all 31336
imp 31337 89
imp 31338 89
all 31339
imp 31340 89
imp 31341 89
all 31342
imp 31343 89
imp 31326 31344
imp 31345 89
imp 31322 31346
imp 31347 89
imp 31317 31348
imp 31290 31349
imp 31259 31350
all 31351
all 31352
all 31353
spec 2179 142 5258
spec 31354 127 31355
spec 31258 1 31356
spec 31156 17 31357
spec 31152 5 31358
mp 2364 31359 5258
mp 31090 31360 5258
mp 31068 31361 5258
mp 31043 5258 31362
intro 31363
gen 31364
mp 2366 31018 31365
intro 31366
dne 31367
mp 2487 5258 31368
intro 31369
imp 2104 206
imp 2141 2077
imp 31372 89
imp 31373 89
imp 2106 31374
imp 31375 89
imp 31376 89
all 31377
imp 31378 89
imp 31379 89
all 31380
imp 31381 89
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
all 31386
imp 31387 89
imp 597 31388
imp 31389 89
imp 31371 31390
imp 31391 89
= 1 18
= 13 51
imp 10260 1738
imp 2276 1795
imp 31396 89
imp 31397 89
imp 1584 31398
imp 31399 89
imp 31400 89
imp 10266 31401
imp 31402 89
imp 31403 89
all 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
all 31410
imp 31411 89
imp 31412 89
all 31413
imp 31414 89
imp 10265 31415
imp 31416 89
imp 31395 31417
imp 31418 89
imp 10315 3494
imp 2252 30719
imp 31421 89
imp 31422 89
imp 10321 31423
imp 31424 89
imp 31425 89
all 31426
imp 31427 89
imp 31428 89
all 31429
imp 31430 89
imp 31431 89
all 31432
imp 31433 89
imp 31434 89
all 31435
imp 31436 89
imp 10320 31437
imp 31438 89
imp 31420 31439
imp 31440 89
imp 10364 4449
imp 31441 31442
= 1143 394
imp 31444 89
all 31445
imp 31446 89
imp 31447 1109
= 1116 720
imp 1965 1252
imp 31450 89
imp 31451 89
imp 31449 31452
imp 31453 89
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
all 31458
imp 31459 89
imp 31460 89
all 31461
imp 31462 89
imp 31463 89
all 31464
imp 31465 89
imp 16833 31466
imp 31467 89
imp 31448 31468
imp 31469 89
imp 31447 206
imp 1965 11322
imp 31472 89
imp 31473 89
imp 31449 31474
imp 31475 89
imp 31476 89
all 31477
imp 31478 89
imp 31479 89
all 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
all 31486
imp 31487 89
imp 16833 31488
imp 31489 89
imp 31471 31490
imp 31491 89
imp 31492 119
imp 31470 31493
all 31494
= 3580 127
imp 31496 89
all 31497
imp 31498 89
imp 31499 1109
= 128 542
imp 31501 89
all 31502
imp 31503 89
= 2227 968
imp 4007 2279
imp 31506 89
imp 31507 89
imp 31505 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 31513 89
all 31514
imp 31515 89
imp 31516 89
all 31517
imp 31518 89
imp 31519 89
all 31520
imp 31521 89
imp 31504 31522
imp 31523 89
imp 31500 31524
imp 31525 89
imp 31499 206
imp 4007 2304
imp 31528 89
imp 31529 89
imp 31505 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
all 31539
imp 31540 89
imp 31541 89
all 31542
imp 31543 89
imp 31504 31544
imp 31545 89
imp 31527 31546
imp 31547 89
imp 31548 119
imp 31526 31549
all 31550
all 31551
spec 2330 17 5258
spec 31552 17 31553
spec 31495 5 31554
spec 31443 51 31555
imp 4405 3494
= 1940 142
imp 1765 30719
imp 31559 89
imp 31560 89
imp 31558 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
imp 31566 89
all 31567
imp 31568 89
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
all 31573
imp 31574 89
imp 665 31575
imp 31576 89
imp 31557 31577
imp 31578 89
subst 31579 127 17 5258 5258
mp 10287 31556 31580
spec 2357 17 5258
mp 31419 31581 31582
subst 4283 5 51 31583 5799
= 246 51
imp 2098 206
imp 2028 31586
imp 29061 206
imp 11074 31588
all 31589
spec 2216 127 5258
spec 31590 183 31591
spec 31587 1 31592
subst 4890 127 17 5258 11393
spec 107 183 5258
subst 9363 17 127 31594 31595
mp 2362 31593 31596
mp 2428 31597 5258
subst 4655 1 0 31598 5577
subst 31585 0 1 31599 10943
subst 31394 51 5 31584 31600
subst 31393 8 51 31601 6929
imp 9363 1738
= 2034 142
imp 2070 1795
imp 31605 89
imp 31606 89
imp 1765 31607
imp 31608 89
imp 31609 89
imp 31604 31610
imp 31611 89
imp 31612 89
all 31613
imp 31614 89
imp 31615 89
all 31616
imp 31617 89
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
all 31622
imp 31623 89
imp 15623 31624
imp 31625 89
imp 31603 31626
imp 31627 89
= 313 208
subst 31629 17 127 31594 7655
spec 2357 183 5258
subst 31628 183 313 31630 31631
subst 31392 51 8 31602 31632
mp 2487 5258 31633
intro 31634
mp 31003 31370 31635
intro 31636
dne 31637
mp 2487 5258 31638
intro 31639
= 13 0
imp 1934 206
imp 1965 4779
imp 31643 89
imp 31644 89
imp 1941 31645
imp 31646 89
imp 31647 89
all 31648
imp 31649 89
imp 31650 89
all 31651
imp 31652 89
imp 31653 89
all 31654
imp 31655 89
imp 31656 89
all 31657
imp 31658 89
imp 1939 31659
imp 31660 89
imp 31642 31661
imp 31662 89
imp 31663 206
imp 1934 31664
spec 31590 17 31591
spec 31665 5 31666
mp 2221 31667 5258
mp 2300 31668 5258
subst 4283 5 0 31669 5799
= 2 0
imp 665 11068
imp 1934 31672
spec 11081 17 11082
spec 31673 183 31674
mp 2221 31675 5258
mp 11603 31676 13765
mp 2362 31593 31677
mp 2428 31678 5258
subst 4655 1 0 31679 5577
add0 0
law 31681
subst 31671 0 1 31680 31682
subst 31641 0 5 31670 31683
subst 31393 8 0 31684 6929
imp 11064 1384
= 8 593
imp 31687 89
all 31688
imp 31689 89
= 1386 1396
imp 2141 1459
imp 31692 89
imp 31693 89
imp 31691 31694
imp 31695 89
imp 31696 89
all 31697
imp 31698 89
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
imp 31705 89
all 31706
imp 31707 89
imp 31690 31708
imp 31709 89
imp 31686 31710
imp 31711 89
imp 11064 31712
spec 1482 313 5258
spec 31713 183 31714
= 2100 6
imp 31716 89
all 31717
imp 31718 89
imp 11068 31719
spec 190 313 5258
spec 31720 17 31721
mp 2221 31722 5258
mp 2433 31715 31723
subst 31392 0 8 31685 31724
mp 2487 5258 31725
intro 31726
mp 31002 31640 31727
intro 31728
dne 31729
intro 31730
intro 31731
gen 31732
gen 31733
gen 31734
gen 31735
mp 2493 31001 31736
intro 31737
spec 1547 1 5258
* 52 51
= 31740 1
= 6100 5
= 6102 17
= 1790 5
imp 31744 31419
imp 1848 31745
imp 1911 31746
imp 1911 31747
imp 31743 31748
= 6855 127
imp 10315 1738
imp 2000 1795
imp 31752 89
imp 31753 89
imp 2252 31754
imp 31755 89
imp 31756 89
imp 10321 31757
imp 31758 89
imp 31759 89
all 31760
imp 31761 89
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
all 31766
imp 31767 89
imp 31768 89
all 31769
imp 31770 89
imp 10320 31771
imp 31772 89
imp 31751 31773
imp 31774 89
imp 1791 31775
imp 1848 31776
imp 4741 31777
imp 13033 31778
imp 31750 31779
all 31780
= 6968 142
imp 31447 1738
imp 1209 1795
imp 31784 89
imp 31785 89
imp 1965 31786
imp 31787 89
imp 31788 89
imp 31449 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
imp 31794 89
all 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 16833 31803
imp 31804 89
imp 31783 31805
imp 31806 89
imp 1791 31807
imp 1848 31808
imp 1450 31809
imp 1765 31810
imp 31782 31811
all 31812
all 31813
imp 4958 1738
imp 1695 1795
imp 31816 89
imp 31817 89
imp 4007 31818
imp 31819 89
imp 31820 89
imp 4964 31821
imp 31822 89
imp 31823 89
all 31824
imp 31825 89
imp 31826 89
all 31827
imp 31828 89
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
all 31833
imp 31834 89
imp 4963 31835
imp 31836 89
imp 31815 31837
imp 31838 89
imp 1791 31839
imp 1243 31840
imp 1608 31841
imp 1423 31842
imp 4930 31843
all 31844
all 31845
all 31846
imp 10113 1616
imp 10144 1701
imp 31849 89
imp 31850 89
imp 1659 31851
imp 31852 89
imp 31853 89
imp 10120 31854
imp 31855 89
imp 31856 89
all 31857
imp 31858 89
imp 31859 89
all 31860
imp 31861 89
imp 31862 89
all 31863
imp 31864 89
imp 31865 89
all 31866
imp 31867 89
imp 10118 31868
imp 31869 89
imp 31848 31870
imp 31871 89
imp 1610 31872
imp 1243 31873
imp 2276 31874
imp 1584 31875
imp 10266 31876
all 31877
all 31878
all 31879
all 31880
imp 3069 1616
imp 3110 1704
imp 31883 89
imp 31884 89
imp 3075 31885
imp 31886 89
imp 31887 89
all 31888
imp 31889 89
imp 31890 89
all 31891
imp 31892 89
imp 31893 89
all 31894
imp 31895 89
imp 31896 89
all 31897
imp 31898 89
imp 3074 31899
imp 31900 89
imp 31882 31901
imp 31902 89
imp 1610 31903
imp 1243 31904
imp 1608 31905
imp 2252 31906
imp 30495 31907
all 31908
all 31909
all 31910
all 31911
all 31912
spec 1736 5 5258
spec 31913 5 31914
spec 31881 51 31915
spec 31847 0 31916
spec 31814 1 31917
spec 31781 1 31918
spec 31749 51 31919
mp 31742 31920 6106
mp 1511 31921 5258
mp 1511 31922 5258
mp 1497 31923 5258
* 13457 51
= 31925 1
= 31925 52
refl 31740
law 31928
subst 31927 52 1 13475 31929
subst 31926 52 1 13475 31930
mp 31741 31924 31931
mp 10256 5258 31932
intro 31933
gen 31934
mp 1546 31739 31935
intro 31936
dne 31937
gen 31938
mp 2358 31738 31939
intro 31940
= 69 208
imp 31942 89
all 31943
spec 213 59 5258
= 0 59
spec 11388 59 11389
= 246 163
imp 31948 89
all 31949
imp 31950 89
imp 259 31951
imp 523 31952
spec 266 5 5258
spec 31953 1 31954
imp 12010 259
spec 2182 542 5258
spec 31956 5 31957
mp 2276 31958 5258
mp 255 31955 31959
imp 12693 259
spec 2182 127 5258
spec 31961 1 31962
mp 1243 31963 5258
mp 259 31960 31964
mp 263 31947 31965
= 1 69
subst 31967 59 0 5258 10174
mp 31946 31966 31968
intro 31969
mp 100 31945 31970
= 542 394
* 542 208
* 394 208
= 31973 31974
* 549 208
= 31976 31973
= 549 542
imp 31977 31978
* 720 208
= 31980 236
= 720 5
imp 31981 31982
all 31983
spec 244 542 5258
spec 31984 394 31985
spec 31979 1 31986
= 5275 4176
= 16390 1
* 69 394
* 378 542
= 31991 1
* 5 4569
* 542 378
= 1 31994
= 31994 1
* 394 6283
* 542 4579
= 31998 1
* 5 11937
* 17 12086
= 32001 70
spec 7070 17 7071
refl 32000
law 32004
subst 32002 11937 4569 32003 32005
* 930 17
= 16314 16333
spec 14511 394 14512
spec 32008 17 32009
* 1054 17
* 7012 127
= 32012 870
refl 32011
law 32014
subst 32013 1054 930 7141 32015
= 1 32012
= 14341 16237
all 16290
spec 86 394 5258
spec 32019 5 32020
spec 32018 17 32021
subst 32017 32011 31997 32022 32015
subst 31999 32011 32007 32016 32023
subst 31999 32007 32000 32010 32024
subst 31999 32000 31993 32006 32025
= 31994 4176
refl 14688
law 32028
subst 32027 69 6283 13849 32029
subst 31996 31997 31993 32026 32030
subst 31995 14688 31993 32031 32029
* 6283 394
spec 16386 394 16387
= 31991 7069
refl 31990
law 32036
subst 32035 69 6283 13849 32037
subst 31992 32033 31993 32034 32038
subst 31992 31993 14688 32032 32039
= 1 31991
= 3580 1184
imp 32042 89
all 32043
imp 32044 89
+ 1189 542
= 17 32046
imp 32047 89
all 32048
imp 32049 89
imp 32050 89
imp 32045 32051
imp 32052 89
imp 32053 89
imp 1180 32054
imp 32055 89
imp 32056 89
imp 763 32057
imp 32058 89
imp 32059 89
all 32060
imp 32061 89
imp 32062 89
all 32063
imp 32064 89
= 31119 720
= 1104 720
imp 32067 89
all 32068
imp 32069 89
imp 32070 12371
= 5512 968
imp 32072 89
all 32073
imp 32074 89
= 12277 1117
imp 12302 12379
imp 32077 89
imp 32078 89
imp 1172 32079
imp 32080 89
imp 32081 89
imp 32076 32082
imp 32083 89
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
imp 32075 32096
imp 32097 89
imp 32071 32098
imp 32099 89
= 3257 968
imp 32101 89
all 32102
imp 32103 89
imp 32104 12424
= 8027 1388
imp 32106 89
all 32107
imp 32108 89
= 8032 1173
imp 8057 12432
imp 32111 89
imp 32112 89
imp 3302 32113
imp 32114 89
imp 32115 89
imp 32110 32116
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 32121 89
all 32122
imp 32123 89
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
all 32128
imp 32129 89
imp 32109 32130
imp 32131 89
imp 32105 32132
imp 32133 89
+ 720 394
= 32135 968
= 1611 1670
imp 32137 89
all 32138
imp 32139 89
+ 1675 549
= 17 32141
imp 32142 89
all 32143
imp 32144 89
imp 32145 89
imp 32140 32146
imp 32147 89
imp 32148 89
imp 1667 32149
imp 32150 89
imp 32151 89
imp 763 32152
imp 32153 89
imp 32154 89
all 32155
imp 32156 89
imp 32157 89
all 32158
imp 32159 89
* 268 542
= 32161 142
imp 11919 32162
imp 32065 32163
imp 32160 32164
imp 32136 32165
imp 32134 32166
= 2756 1388
imp 32168 89
all 32169
imp 32170 89
imp 32171 12470
= 8290 1181
imp 32173 89
all 32174
imp 32175 89
= 8295 1660
imp 8320 12482
imp 32178 89
imp 32179 89
imp 2802 32180
imp 32181 89
imp 32182 89
imp 32177 32183
imp 32184 89
imp 32185 89
all 32186
imp 32187 89
imp 32188 89
all 32189
imp 32190 89
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
all 32195
imp 32196 89
imp 32176 32197
imp 32198 89
imp 32172 32199
imp 32200 89
+ 968 542
= 32202 1388
= 3065 1634
imp 32204 89
all 32205
imp 32206 89
+ 1639 720
= 17 32208
imp 32209 89
all 32210
imp 32211 89
imp 32212 89
imp 32207 32213
imp 32214 89
imp 32215 89
imp 1631 32216
imp 32217 89
imp 32218 89
imp 763 32219
imp 32220 89
imp 32221 89
all 32222
imp 32223 89
imp 32224 89
all 32225
imp 32226 89
= 12242 394
imp 12363 32228
imp 1695 32229
imp 32227 32230
imp 32203 32231
imp 32201 32232
all 32233
= 2503 1181
imp 32235 89
all 32236
imp 32237 89
= 720 0
imp 32238 32239
= 9722 1117
imp 32241 89
all 32242
imp 32243 89
= 9727 1144
* 59 1117
= 32246 17
imp 32247 89
imp 1243 32248
imp 32249 89
imp 32250 89
imp 9752 32251
imp 32252 89
imp 32253 89
imp 2550 32254
imp 32255 89
imp 32256 89
imp 32245 32257
imp 32258 89
imp 32259 89
all 32260
imp 32261 89
imp 32262 89
all 32263
imp 32264 89
imp 32265 89
all 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32244 32271
imp 32272 89
imp 32240 32273
imp 32274 89
+ 1388 549
= 32276 1181
imp 12010 1697
imp 10144 32278
imp 3110 32279
imp 32277 32280
imp 32275 32281
all 32282
all 32283
= 2930 1117
imp 32285 89
all 32286
imp 32287 89
= 968 0
imp 32288 32289
= 9823 1173
imp 32291 89
all 32292
imp 32293 89
= 9828 2940
* 59 1173
= 32296 17
imp 32297 89
imp 1243 32298
imp 32299 89
imp 32300 89
imp 9853 32301
imp 32302 89
imp 32303 89
imp 2977 32304
imp 32305 89
imp 32306 89
imp 32295 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
all 32316
imp 32317 89
imp 32318 89
all 32319
imp 32320 89
imp 32294 32321
imp 32322 89
imp 32290 32323
imp 32324 89
imp 1243 12375
imp 12302 32326
imp 1172 32327
imp 32076 32328
imp 32325 32329
all 32330
all 32331
all 32332
= 7844 1173
imp 32334 89
all 32335
imp 32336 89
imp 32337 1616
= 21355 1660
imp 32339 89
all 32340
imp 32341 89
= 21360 1119
imp 21385 1701
imp 32344 89
imp 32345 89
imp 7890 32346
imp 32347 89
imp 32348 89
imp 32343 32349
imp 32350 89
imp 32351 89
all 32352
imp 32353 89
imp 32354 89
all 32355
imp 32356 89
imp 32357 89
all 32358
imp 32359 89
imp 32360 89
all 32361
imp 32362 89
imp 32342 32363
imp 32364 89
imp 32338 32365
imp 32366 89
imp 8057 1917
imp 3302 32368
imp 32110 32369
imp 32367 32370
all 32371
all 32372
all 32373
all 32374
imp 23042 1616
imp 8197 1704
imp 32377 89
imp 32378 89
imp 23048 32379
imp 32380 89
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
all 32391
imp 32392 89
imp 23047 32393
imp 32394 89
imp 32376 32395
imp 32396 89
= 1549 1660
imp 2802 1918
imp 32398 32399
imp 32397 32400
all 32401
all 32402
all 32403
all 32404
all 32405
spec 1927 720 5258
spec 32406 549 32407
spec 32375 394 32408
spec 32333 142 32409
spec 32284 127 32410
spec 32234 17 32411
spec 32167 5 32412
mp 32100 32413 5258
mp 32066 32414 5258
mp 32065 32415 5258
mp 2252 32416 5258
mp 1450 32417 5258
subst 32041 31990 127 32418 32037
subst 10016 31990 14688 32040 32419
imp 32070 12424
imp 12302 12432
imp 32422 89
imp 32423 89
imp 1172 32424
imp 32425 89
imp 32426 89
imp 32076 32427
imp 32428 89
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
all 32436
imp 32437 89
imp 32438 89
all 32439
imp 32440 89
imp 32075 32441
imp 32442 89
imp 32421 32443
imp 32444 89
imp 32104 12470
imp 8057 12482
imp 32447 89
imp 32448 89
imp 3302 32449
imp 32450 89
imp 32451 89
imp 32110 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 32457 89
all 32458
imp 32459 89
imp 32460 89
all 32461
imp 32462 89
imp 32463 89
all 32464
imp 32465 89
imp 32109 32466
imp 32467 89
imp 32446 32468
imp 32469 89
* 268 549
= 32471 142
imp 11919 32472
imp 32065 32473
imp 32160 32474
imp 32136 32475
imp 32470 32476
imp 32171 32239
imp 8320 32251
imp 32479 89
imp 32480 89
imp 2802 32481
imp 32482 89
imp 32483 89
imp 32177 32484
imp 32485 89
imp 32486 89
all 32487
imp 32488 89
imp 32489 89
all 32490
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
imp 32495 89
all 32496
imp 32497 89
imp 32176 32498
imp 32499 89
imp 32478 32500
imp 32501 89
= 1696 394
imp 12363 32503
imp 1695 32504
imp 32227 32505
imp 32203 32506
imp 32502 32507
all 32508
imp 32238 32289
imp 9752 32301
imp 32511 89
imp 32512 89
imp 2550 32513
imp 32514 89
imp 32515 89
imp 32245 32516
imp 32517 89
imp 32518 89
all 32519
imp 32520 89
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
all 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32244 32530
imp 32531 89
imp 32510 32532
imp 32533 89
imp 12010 12375
imp 10144 32535
imp 3110 32536
imp 32277 32537
imp 32534 32538
all 32539
all 32540
= 1388 0
imp 32288 32542
* 59 1660
= 32544 17
imp 32545 89
imp 1243 32546
imp 32547 89
imp 32548 89
imp 9853 32549
imp 32550 89
imp 32551 89
imp 2977 32552
imp 32553 89
imp 32554 89
imp 32295 32555
imp 32556 89
imp 32557 89
all 32558
imp 32559 89
imp 32560 89
all 32561
imp 32562 89
imp 32563 89
all 32564
imp 32565 89
imp 32566 89
all 32567
imp 32568 89
imp 32294 32569
imp 32570 89
imp 32543 32571
imp 32572 89
imp 1243 12428
imp 12302 32574
imp 1172 32575
imp 32076 32576
imp 32573 32577
all 32578
all 32579
all 32580
spec 32375 542 32408
spec 32581 142 32582
spec 32541 127 32583
spec 32509 17 32584
spec 32477 5 32585
mp 32445 32586 5258
mp 32066 32587 5258
mp 32065 32588 5258
mp 2252 32589 5258
mp 1450 32590 5258
subst 31989 127 14688 32420 32591
subst 31989 16385 16371 16388 16394
subst 16395 16389 16371 32593 16393
subst 16422 16371 16389 32594 16458
subst 16422 16389 14688 32592 32595
subst 31988 69 208 5258 32596
mp 31975 31987 32597
mp 31972 5258 32598
intro 32599
gen 32600
mp 31944 31971 32601
intro 32602
dne 32603
mp 20977 5258 32604
intro 32605
gen 32606
mp 12669 12670 32607
intro 32608
dne 32609
mp 20976 5258 32610
intro 32611
gen 32612
mp 11921 11922 32613
intro 32614
dne 32615
mp 10015 5258 32616
intro 32617
gen 32618
mp 11921 11922 32619
intro 32620
dne 32621
mp 37 5258 32622
intro 32623
gen 32624
mp 2225 31013 32625
intro 32626
dne 32627
mp 119 5258 32628
intro 32629
spec 31665 1 31666
mp 2221 32631 5258
mp 2325 32632 5258
subst 4655 1 0 32633 5577
subst 4449 0 1 32634 31669
mp 119 5258 32635
intro 32636
mp 31002 32630 32637
intro 32638
dne 32639
intro 32640
intro 32641
gen 32642
gen 32643
gen 32644
gen 32645
mp 2331 31941 32646
intro 32647
mp 2188 5258 5258
intro 32649
intro 32650
mp 2211 5258 32651
intro 32652
dne 32653
mp 2187 32654 5258
intro 32655
intro 32656
gen 32657
gen 32658
gen 32659
mp 2217 32648 32660
intro 32661
imp 1862 259
all 32663
imp 2182 32664
all 32665
imp 1848 259
all 32667
ind 2182
subst 4655 1 51 13637 5577
spec 250 0 5258
subst 259 51 1 32670 32671
intro 32672
gen 32673
mp 32668 32669 32674
subst 4283 5 1877 5258 5799
= 246 598
imp 32677 89
all 32678
imp 32679 89
imp 259 32680
imp 11106 32681
spec 266 183 5258
spec 32682 1 32683
spec 250 17 5258
mp 15619 32684 32685
imp 1243 259
spec 32687 1 5258
mp 1876 32688 5258
mp 259 32686 32689
subst 259 1877 5 32676 32690
intro 32691
mp 1878 32692 13790
intro 32693
mp 1876 32694 13798
intro 32695
mp 1881 32696 5258
mp 255 5258 32697
intro 32698
gen 32699
mp 1883 13670 32700
intro 32701
dne 32702
intro 32703
gen 32704
intro 32705
gen 32706
mp 32666 32675 32707
mp 2183 32662 32708
intro 32709
imp 26899 30678
imp 26929 30690
imp 32712 89
imp 32713 89
imp 26917 32714
imp 32715 89
imp 32716 89
imp 26906 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
imp 32725 89
all 32726
imp 32727 89
imp 32728 89
all 32729
imp 32730 89
imp 26904 32731
imp 32732 89
imp 32711 32733
imp 32734 89
= 4144 0
imp 26985 32736
* 59 12327
= 32738 17
imp 32739 89
imp 1243 32740
imp 32741 89
imp 32742 89
imp 3656 32743
imp 32744 89
imp 32745 89
imp 27015 32746
imp 32747 89
imp 32748 89
imp 26991 32749
imp 32750 89
imp 32751 89
all 32752
imp 32753 89
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
all 32761
imp 32762 89
imp 26990 32763
imp 32764 89
imp 32737 32765
imp 32766 89
imp 31223 30397
* 59 12404
= 32769 17
imp 32770 89
imp 1243 32771
imp 32772 89
imp 32773 89
imp 10680 32774
imp 32775 89
imp 32776 89
imp 3621 32777
imp 32778 89
imp 32779 89
imp 31229 32780
imp 32781 89
imp 32782 89
all 32783
imp 32784 89
imp 32785 89
all 32786
imp 32787 89
imp 32788 89
all 32789
imp 32790 89
imp 32791 89
all 32792
imp 32793 89
imp 31228 32794
imp 32795 89
imp 32768 32796
imp 32797 89
* 593 1
* 1217 32799
* 32800 1386
* 1297 17
= 32801 32802
* 1396 127
s 32804
+ 32805 1
= 32806 3689
imp 32807 89
all 32808
imp 32809 89
+ 3694 32804
= 17 32811
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
imp 32810 32816
imp 32817 89
imp 32818 89
imp 30909 32819
imp 32820 89
imp 32821 89
imp 763 32822
imp 32823 89
imp 32824 89
all 32825
imp 32826 89
imp 32827 89
all 32828
imp 32829 89
* 1103 142
s 32831
+ 32832 1
= 32833 2379
imp 32834 89
all 32835
imp 32836 89
+ 2384 32831
= 17 32838
imp 32839 89
all 32840
imp 32841 89
imp 32842 89
imp 32837 32843
imp 32844 89
imp 32845 89
imp 2376 32846
imp 32847 89
imp 32848 89
imp 763 32849
imp 32850 89
imp 32851 89
all 32852
imp 32853 89
imp 32854 89
all 32855
imp 32856 89
* 1973 394
s 32858
+ 32859 1
= 32860 2045
imp 32861 89
all 32862
imp 32863 89
+ 2050 32858
= 17 32865
imp 32866 89
all 32867
imp 32868 89
imp 32869 89
imp 32864 32870
imp 32871 89
imp 32872 89
imp 2042 32873
imp 32874 89
imp 32875 89
imp 763 32876
imp 32877 89
imp 32878 89
all 32879
imp 32880 89
imp 32881 89
all 32882
imp 32883 89
+ 764 593
= 32885 1297
+ 1297 764
= 32887 1396
* 1182 542
s 32889
+ 32890 1
= 32891 2116
imp 32892 89
all 32893
imp 32894 89
+ 2121 32889
= 17 32896
imp 32897 89
all 32898
imp 32899 89
imp 32900 89
imp 32895 32901
imp 32902 89
imp 32903 89
imp 2113 32904
imp 32905 89
imp 32906 89
imp 763 32907
imp 32908 89
imp 32909 89
all 32910
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
imp 2376 10720
imp 32916 89
imp 32917 89
imp 763 32918
imp 32919 89
imp 32920 89
all 32921
imp 32922 89
imp 32923 89
all 32924
imp 32925 89
* 32802 1
* 32927 2142
= 32928 32804
= 17672 1396
imp 32930 89
all 32931
imp 32932 89
= 2142 0
imp 32933 32934
= 3065 1103
imp 32936 89
all 32937
imp 32938 89
= 18270 1668
* 59 12457
= 32941 17
imp 32942 89
imp 1243 32943
imp 32944 89
imp 32945 89
imp 18295 32946
imp 32947 89
imp 32948 89
imp 17717 32949
imp 32950 89
imp 32951 89
imp 32940 32952
imp 32953 89
imp 32954 89
all 32955
imp 32956 89
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
all 32961
imp 32962 89
imp 32963 89
all 32964
imp 32965 89
imp 32939 32966
imp 32967 89
imp 32935 32968
imp 32969 89
imp 32929 32970
imp 32926 32971
imp 32884 32972
imp 32915 32973
imp 32888 32974
+ 1396 1297
= 32976 1103
* 1668 549
s 32978
+ 32979 1
= 32980 3631
imp 32981 89
all 32982
imp 32983 89
+ 3636 32978
= 17 32985
imp 32986 89
all 32987
imp 32988 89
imp 32989 89
imp 32984 32990
imp 32991 89
imp 32992 89
imp 3628 32993
imp 32994 89
imp 32995 89
imp 763 32996
imp 32997 89
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
all 33002
imp 33003 89
imp 2042 18323
imp 33005 89
imp 33006 89
imp 763 33007
imp 33008 89
imp 33009 89
all 33010
imp 33011 89
imp 33012 89
all 33013
imp 33014 89
= 30685 32831
= 22119 1103
imp 33017 89
all 33018
imp 33019 89
= 12230 0
imp 33020 33021
= 1104 1973
imp 33023 89
all 33024
imp 33025 89
= 18428 1632
+ 1388 968
* 59 33028
= 33029 17
imp 33030 89
imp 1243 33031
imp 33032 89
imp 33033 89
imp 18453 33034
imp 33035 89
imp 33036 89
imp 22163 33037
imp 33038 89
imp 33039 89
imp 33027 33040
imp 33041 89
imp 33042 89
all 33043
imp 33044 89
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
all 33049
imp 33050 89
imp 33051 89
all 33052
imp 33053 89
imp 33026 33054
imp 33055 89
imp 33022 33056
imp 33057 89
imp 33016 33058
imp 33015 33059
imp 26929 33060
imp 33004 33061
imp 32977 33062
all 33063
+ 1103 1396
= 33065 1973
imp 2113 18493
imp 33067 89
imp 33068 89
imp 763 33069
imp 33070 89
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
all 33075
imp 33076 89
= 22269 1973
imp 33078 89
all 33079
imp 33080 89
= 12327 0
imp 33081 33082
= 3257 1182
imp 33084 89
all 33085
imp 33086 89
= 22581 3083
+ 1181 1388
* 59 33089
= 33090 17
imp 33091 89
imp 1243 33092
imp 33093 89
imp 33094 89
imp 22606 33095
imp 33096 89
imp 33097 89
imp 22313 33098
imp 33099 89
imp 33100 89
imp 33088 33101
imp 33102 89
imp 33103 89
all 33104
imp 33105 89
imp 33106 89
all 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
all 33113
imp 33114 89
imp 33087 33115
imp 33116 89
imp 33083 33117
imp 33118 89
imp 32739 33119
imp 33077 33120
imp 3656 33121
imp 27015 33122
imp 33066 33123
all 33124
all 33125
= 21775 1182
imp 33127 89
all 33128
imp 33129 89
= 12404 0
imp 33130 33131
= 2756 1668
imp 33133 89
all 33134
imp 33135 89
= 22768 1145
+ 1117 1181
* 59 33138
= 33139 17
imp 33140 89
imp 1243 33141
imp 33142 89
imp 33143 89
imp 22793 33144
imp 33145 89
imp 33146 89
imp 21819 33147
imp 33148 89
imp 33149 89
imp 33137 33150
imp 33151 89
imp 33152 89
all 33153
imp 33154 89
imp 33155 89
all 33156
imp 33157 89
imp 33158 89
all 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
imp 33136 33164
imp 33165 89
imp 33132 33166
imp 33167 89
imp 32770 33168
imp 1243 33169
imp 10680 33170
imp 3621 33171
imp 31229 33172
all 33173
all 33174
all 33175
= 3805 1668
imp 33177 89
all 33178
imp 33179 89
imp 33180 1616
= 2503 1632
imp 33182 89
all 33183
imp 33184 89
= 23942 3275
imp 23967 1701
imp 33187 89
imp 33188 89
imp 3851 33189
imp 33190 89
imp 33191 89
imp 33186 33192
imp 33193 89
imp 33194 89
all 33195
imp 33196 89
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
all 33201
imp 33202 89
imp 33203 89
all 33204
imp 33205 89
imp 33185 33206
imp 33207 89
imp 33181 33208
imp 33209 89
imp 1610 33210
imp 1243 33211
imp 18295 33212
imp 17717 33213
imp 32940 33214
all 33215
all 33216
all 33217
all 33218
= 1549 1632
= 19138 542
imp 33221 89
all 33222
imp 33223 89
imp 33224 1616
= 1618 3083
imp 33226 89
all 33227
imp 33228 89
= 1623 2775
imp 19183 1704
imp 33231 89
imp 33232 89
imp 33230 33233
imp 33234 89
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
all 33239
imp 33240 89
imp 33241 89
all 33242
imp 33243 89
imp 33244 89
all 33245
imp 33246 89
imp 33229 33247
imp 33248 89
imp 33225 33249
imp 33250 89
imp 1610 33251
imp 1243 33252
imp 1608 33253
imp 22163 33254
imp 33220 33255
all 33256
all 33257
all 33258
all 33259
all 33260
spec 1736 1297 5258
spec 33261 764 33262
spec 33219 1386 33263
spec 33176 593 33264
spec 33126 32802 33265
spec 33064 1217 33266
spec 32975 32799 33267
= 32887 1
+ 764 394
s 33270
+ 1297 542
s 33272
= 33273 208
refl 33271
law 33275
subst 33274 33270 549 5258 33276
+ 51 16694
+ 51 33278
= 1 33273
= 33273 1
+ 33278 51
+ 542 549
+ 51 33283
+ 33284 51
= 33285 1
+ 16694 51
+ 51 33287
+ 33283 51
+ 51 33289
= 33290 246
= 33289 1
+ 394 18701
+ 542 246
+ 51 1618
= 33294 33295
+ 549 8
+ 5 5452
= 33297 33298
all 33299
spec 34 394 5258
spec 33300 51 33301
spec 33296 542 33302
+ 394 18727
+ 542 18732
= 33305 1618
refl 33304
law 33307
subst 33306 18727 18701 18731 33308
+ 33283 1
+ 542 5452
= 33310 33311
+ 549 5
+ 33313 1
= 33314 33297
all 33315
spec 23 394 5258
spec 33316 542 33317
spec 33312 51 33318
subst 33292 33304 33293 33309 33319
subst 33292 33293 33278 33303 33320
refl 33288
law 33322
subst 33291 33287 33278 33321 33323
+ 33284 1
+ 51 33310
= 33325 33326
+ 51 8
= 11475 33328
all 33329
spec 23 51 5258
spec 33330 16694 33331
spec 33327 51 33332
subst 33286 33288 33279 33324 33333
s 33278
= 1 33285
+ 33278 0
s 33337
+ 33284 0
s 33339
= 33340 208
add0 33278
law 33342
refl 33338
law 33344
subst 33341 33337 33278 33343 33345
addS 33278 0
law 33347
subst 33286 33338 33335 33346 33348
refl 33282
law 33350
subst 33336 33282 33335 33349 33351
= 33272 1
+ 18701 394
+ 18703 542
= 33355 1
+ 51 12230
+ 51 12327
= 33358 246
spec 18729 394 18730
refl 33357
law 33361
subst 33359 12230 16694 33360 33362
+ 18703 1
+ 51 5452
= 33364 33365
spec 33330 542 33331
spec 33366 394 33367
subst 33356 33357 33278 33363 33368
+ 1 542
= 33272 33370
refl 33270
law 33372
subst 33371 764 18701 18750 33373
subst 33353 33354 33278 33369 33374
subst 33274 33270 33278 33375 33276
subst 33281 33335 33282 33352 33376
subst 33281 33282 33279 33334 33377
subst 33280 33271 33279 33378 33276
+ 51 394
+ 18701 33380
+ 18703 18701
= 33382 1
+ 542 33380
+ 51 33384
+ 549 18701
+ 51 33386
= 33387 246
= 33386 1
+ 549 246
= 33390 33365
+ 720 8
+ 5 5512
= 33392 33393
all 33394
spec 34 542 5258
spec 33395 51 33396
spec 33391 394 33397
subst 33389 33357 33278 33363 33398
refl 33385
law 33400
subst 33388 33384 33278 33399 33401
spec 33366 33380 33367
subst 33383 33385 33279 33402 33403
+ 18701 593
+ 18703 764
= 33406 33364
= 764 1
= 1618 33370
spec 15 394 5258
spec 33409 51 33410
= 1 18727
= 18727 1
= 18736 208
add0 394
law 33415
refl 12976
law 33417
subst 33414 12975 394 33416 33418
addS 394 0
law 33420
subst 33413 12976 593 33419 33421
refl 13414
law 33423
subst 33412 13414 593 33422 33424
subst 33408 13414 33380 33411 33425
refl 33405
law 33427
subst 33407 593 33380 33426 33428
+ 1 764
= 32887 33430
refl 32885
law 33432
subst 33431 764 18701 18750 33433
subst 33269 33405 33381 33429 33434
subst 33269 33381 33279 33404 33435
subst 33269 33279 33271 33379 33436
subst 33269 33271 1297 33277 33437
mp 32886 33268 33438
* 1182 127
s 33440
+ 33441 1
= 33442 2116
imp 33443 89
all 33444
imp 33445 89
+ 2121 33440
= 17 33447
imp 33448 89
all 33449
imp 33450 89
imp 33451 89
imp 33446 33452
imp 33453 89
imp 33454 89
imp 2113 33455
imp 33456 89
imp 33457 89
imp 763 33458
imp 33459 89
imp 33460 89
all 33461
imp 33462 89
imp 33463 89
all 33464
imp 33465 89
imp 12154 33466
spec 1543 549 5258
spec 33467 17 33468
mp 2252 33469 5258
mp 32884 33439 33470
* 1973 127
s 33472
+ 33473 1
= 33474 2045
imp 33475 89
all 33476
imp 33477 89
+ 2050 33472
= 17 33479
imp 33480 89
all 33481
imp 33482 89
imp 33483 89
imp 33478 33484
imp 33485 89
imp 33486 89
imp 2042 33487
imp 33488 89
imp 33489 89
imp 763 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
imp 33495 89
all 33496
imp 33497 89
imp 12010 33498
spec 1543 542 5258
spec 33499 5 33500
mp 2276 33501 5258
mp 32857 33471 33502
+ 30023 1
= 33504 2379
imp 33505 89
all 33506
imp 33507 89
+ 2384 30022
= 17 33509
imp 33510 89
all 33511
imp 33512 89
imp 33513 89
imp 33508 33514
imp 33515 89
imp 33516 89
imp 2376 33517
imp 33518 89
imp 33519 89
imp 763 33520
imp 33521 89
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
all 33526
imp 33527 89
imp 12363 33528
spec 1543 394 5258
spec 33529 1 33530
mp 11919 33531 5258
mp 32830 33503 33532
* 32802 1217
* 33534 2142
= 33535 1
* 5 32799
* 33537 142
* 764 33538
* 1217 1
* 33540 127
* 593 33541
+ 33539 33542
* 17 1217
* 33544 394
* 1297 33545
* 32802 5
* 33547 142
* 764 33548
+ 33546 33549
= 33550 1
* 764 17
+ 33552 13728
* 1297 127
+ 33554 28494
* 208 127
= 33555 33556
= 1 33272
subst 33558 33270 549 5258 33373
subst 5496 549 33270 33559 9622
= 33555 1
+ 4569 7113
+ 17 33562
+ 17 33563
* 33271 17
* 33273 127
= 1 33566
= 33566 1
* 33279 17
+ 51 33284
* 33570 127
= 33571 1
* 33278 17
+ 10019 33573
* 33284 127
+ 28087 33575
= 33576 1
+ 17 33573
+ 127 33575
= 33579 128
= 33575 1
* 16694 17
+ 10019 33582
* 33283 127
+ 28087 33584
= 33585 1
+ 17 33582
+ 127 33584
= 33588 128
= 33584 1
+ 11937 7012
+ 12086 7028
= 33592 1
+ 4569 7012
+ 6118 7028
+ 6118 1
= 33595 33596
refl 33594
law 33598
subst 33597 7012 7113 16270 33599
+ 1 7028
= 33592 33601
refl 33591
law 33603
subst 33602 11937 4569 32003 33604
subst 33593 33594 33562 33600 33605
* 33283 1
+ 4176 5275
= 33607 33608
* 33313 1
+ 5275 59
= 33610 33611
all 33612
spec 80 394 5258
spec 33613 542 33614
spec 33609 17 33615
subst 33590 33591 33562 33606 33616
refl 33587
law 33618
subst 33589 33582 33562 33617 33619
+ 1 33584
= 33585 33621
refl 33583
law 33623
subst 33622 10019 17 10020 33624
subst 33586 33587 33563 33620 33625
* 33284 1
+ 55 33607
= 33627 33628
spec 13398 16694 13399
spec 33629 17 33630
subst 33581 33583 33563 33626 33631
refl 33578
law 33633
subst 33580 33573 33563 33632 33634
+ 1 33575
= 33576 33636
refl 33574
law 33638
subst 33637 10019 17 10020 33639
subst 33577 33578 33564 33635 33640
* 33570 1
+ 55 33627
= 33642 33643
spec 13398 33278 13399
spec 33644 17 33645
subst 33572 33574 33564 33641 33646
= 33566 870
refl 33565
law 33649
subst 33648 33271 33279 33378 33650
subst 33568 33569 33564 33647 33651
subst 33567 33565 33564 33652 33650
+ 17 7113
+ 17 4569
+ 33654 33655
+ 127 6149
+ 33657 18697
= 33658 1
+ 7113 33655
+ 17 33660
+ 6149 18697
+ 127 33662
= 33663 128
= 33662 1
+ 7113 4569
+ 17 33666
+ 6149 6118
+ 127 33668
= 33669 128
+ 6149 1
+ 1 6149
= 33671 33672
spec 15 7113 5258
spec 33673 4569 33674
refl 33667
law 33676
subst 33670 33666 33562 33675 33677
+ 6149 128
+ 127 33671
= 33679 33680
* 142 720
+ 33682 8
+ 33682 1
+ 5 33684
= 33683 33685
all 33686
spec 34 7113 5258
spec 33687 17 33688
spec 33681 4569 33689
subst 33665 33667 33563 33678 33690
refl 33661
law 33692
subst 33664 33660 33563 33691 33693
+ 33657 1
= 33695 33680
spec 7097 7113 7098
spec 33696 33655 33697
subst 33659 33661 33564 33694 33698
+ 33654 13728
+ 33657 28494
= 33701 33695
= 28494 1
* 33380 17
* 18701 127
= 33705 1
+ 10019 11937
+ 28087 12086
= 33708 1
+ 17 11937
= 18694 128
refl 33710
law 33712
subst 33711 11937 4569 32003 33713
+ 1 12086
= 33708 33715
refl 33707
law 33717
subst 33716 10019 17 10020 33718
subst 33709 33710 33655 33714 33719
* 18701 1
+ 55 4176
= 33721 33722
spec 13398 394 13399
spec 33723 17 33724
subst 33706 33707 33655 33720 33725
= 28494 870
refl 13728
law 33728
subst 33727 593 33380 33426 33729
subst 33703 33704 33655 33726 33730
refl 33700
law 33732
subst 33702 13728 33655 33731 33733
+ 1 28494
= 33555 33735
= 33554 1
* 18701 17
* 18703 127
= 33739 1
+ 10019 7012
+ 28087 7028
= 33742 1
+ 17 7012
+ 127 7028
= 33745 128
refl 33744
law 33747
subst 33746 7012 7113 16270 33748
= 33742 33601
refl 33741
law 33751
subst 33750 10019 17 10020 33752
subst 33743 33744 33654 33749 33753
* 18703 1
+ 55 5275
= 33755 33756
spec 13398 542 13399
spec 33757 17 33758
subst 33740 33741 33654 33754 33759
= 33554 870
refl 33552
law 33762
subst 33761 764 18701 18750 33763
subst 33737 33738 33654 33760 33764
refl 33553
law 33766
subst 33736 33552 33654 33765 33767
subst 33561 33700 33656 33734 33768
subst 33561 33656 33564 33699 33769
subst 33561 33564 33565 33653 33770
subst 33557 33270 549 33560 33771
* 1297 1
+ 33773 33549
= 33774 33555
= 1 33545
+ 542 593
= 33777 549
imp 31162 1616
imp 3110 31851
imp 33780 89
imp 33781 89
imp 31168 33782
imp 33783 89
imp 33784 89
all 33785
imp 33786 89
imp 33787 89
all 33788
imp 33789 89
imp 33790 89
all 33791
imp 33792 89
imp 33793 89
all 33794
imp 33795 89
imp 31167 33796
imp 33797 89
imp 33779 33798
imp 33799 89
+ 549 764
= 33801 720
* 70 394
= 33803 127
imp 32926 33804
imp 2252 33805
imp 32065 33806
imp 33802 33807
imp 32100 33808
+ 720 1297
= 33810 968
= 3496 142
imp 33015 33812
imp 1209 33813
imp 32160 33814
imp 33811 33815
imp 32134 33816
all 33817
+ 968 1396
= 33819 1388
imp 33077 12243
imp 1695 33821
imp 1659 33822
imp 33820 33823
imp 32201 33824
all 33825
all 33826
imp 1243 1697
imp 10144 33828
imp 3110 33829
imp 31168 33830
imp 32275 33831
all 33832
all 33833
all 33834
imp 32288 1616
imp 2977 12527
imp 33837 89
imp 33838 89
imp 32295 33839
imp 33840 89
imp 33841 89
all 33842
imp 33843 89
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
all 33848
imp 33849 89
imp 33850 89
all 33851
imp 33852 89
imp 32294 33853
imp 33854 89
imp 33836 33855
imp 33856 89
imp 1172 12549
imp 32076 33858
imp 33857 33859
all 33860
all 33861
all 33862
all 33863
imp 20921 1616
imp 7890 1704
imp 33866 89
imp 33867 89
imp 20927 33868
imp 33869 89
imp 33870 89
all 33871
imp 33872 89
imp 33873 89
all 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
all 33880
imp 33881 89
imp 20926 33882
imp 33883 89
imp 33865 33884
imp 33885 89
= 1549 1173
imp 3302 1918
imp 33887 33888
imp 33886 33889
all 33890
all 33891
all 33892
all 33893
all 33894
spec 1927 549 5258
spec 33895 542 33896
spec 33864 142 33897
spec 33835 593 33898
spec 33827 17 33899
spec 33818 5 33900
spec 33809 32799 33901
mp 33800 33902 5258
= 33801 1
subst 33558 33270 33278 33375 33373
= 33801 5452
refl 33777
law 33907
subst 33906 593 33380 33426 33908
subst 33904 33384 33278 33399 33909
subst 33904 33278 33270 33905 33910
subst 33904 33270 549 5258 33911
mp 33778 33903 33912
mp 2252 33913 5258
mp 2276 33914 5258
mp 32830 33915 33532
refl 33538
law 33917
subst 33776 33538 17 33916 33918
* 764 1
+ 33554 33920
= 33921 33555
= 1 33548
= 33270 549
imp 31193 4486
imp 10680 12247
imp 33926 89
imp 33927 89
imp 3110 33928
imp 33929 89
imp 33930 89
imp 31195 33931
imp 33932 89
imp 33933 89
all 33934
imp 33935 89
imp 33936 89
all 33937
imp 33938 89
imp 33939 89
all 33940
imp 33941 89
imp 33942 89
all 33943
imp 33944 89
imp 11773 33945
imp 33946 89
imp 33925 33947
imp 33948 89
= 1104 1396
imp 33950 89
all 33951
imp 33952 89
imp 33953 1616
= 18270 1117
imp 18295 1701
imp 33956 89
imp 33957 89
imp 1172 33958
imp 33959 89
imp 33960 89
imp 33955 33961
imp 33962 89
imp 33963 89
all 33964
imp 33965 89
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
all 33973
imp 33974 89
imp 12122 33975
imp 33976 89
imp 33954 33977
imp 33978 89
= 33272 720
* 32927 142
= 33981 127
imp 12363 33982
imp 32884 33983
imp 32065 33984
imp 33980 33985
imp 33979 33986
= 3257 1103
imp 33988 89
all 33989
imp 33990 89
imp 33991 12371
= 18428 1173
imp 18453 12379
imp 33994 89
imp 33995 89
imp 3302 33996
imp 33997 89
imp 33998 89
imp 33993 33999
imp 34000 89
imp 34001 89
all 34002
imp 34003 89
imp 34004 89
all 34005
imp 34006 89
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
all 34011
imp 34012 89
imp 12126 34013
imp 34014 89
imp 33992 34015
imp 34016 89
+ 1396 549
= 34018 968
imp 26929 12418
imp 32160 34020
imp 34019 34021
imp 34017 34022
all 34023
= 2756 1973
imp 34025 89
all 34026
imp 34027 89
imp 34028 12424
= 3257 1181
imp 34030 89
all 34031
imp 34032 89
= 22581 1660
imp 22606 12432
imp 34035 89
imp 34036 89
imp 2802 34037
imp 34038 89
imp 34039 89
imp 34034 34040
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
all 34049
imp 34050 89
imp 34051 89
all 34052
imp 34053 89
imp 34033 34054
imp 34055 89
imp 34029 34056
imp 34057 89
+ 1103 720
= 34059 1388
imp 3656 12459
imp 1659 34061
imp 34060 34062
imp 34058 34063
all 34064
all 34065
= 2503 1182
imp 34067 89
all 34068
imp 34069 89
imp 34070 12470
= 2756 1117
imp 34072 89
all 34073
imp 34074 89
= 22768 1144
imp 22793 12482
imp 34077 89
imp 34078 89
imp 2550 34079
imp 34080 89
imp 34081 89
imp 34076 34082
imp 34083 89
imp 34084 89
all 34085
imp 34086 89
imp 34087 89
all 34088
imp 34089 89
imp 34090 89
all 34091
imp 34092 89
imp 34093 89
all 34094
imp 34095 89
imp 34075 34096
imp 34097 89
imp 34071 34098
imp 34099 89
imp 10680 12507
imp 3110 34101
imp 31195 34102
imp 34100 34103
all 34104
all 34105
all 34106
= 2930 1668
imp 34108 89
all 34109
imp 34110 89
imp 34111 1616
= 2503 1173
imp 34113 89
all 34114
imp 34115 89
= 23942 2940
imp 2977 33189
imp 34118 89
imp 34119 89
imp 34117 34120
imp 34121 89
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
imp 34116 34134
imp 34135 89
imp 34112 34136
imp 34137 89
imp 18295 1917
imp 1172 34139
imp 33955 34140
imp 34138 34141
all 34142
all 34143
all 34144
all 34145
spec 33895 764 33896
spec 34146 127 34147
spec 34107 394 34148
spec 34066 17 34149
spec 34024 1217 34150
spec 33987 1 34151
mp 33949 34152 5258
mp 33924 34153 5258
mp 2252 34154 5258
mp 32857 34155 33502
mp 11919 34156 5258
refl 33541
law 34158
subst 33923 33541 17 34157 34159
subst 33922 17 33541 34160 33767
subst 33775 17 33538 33919 34161
subst 33551 33553 32802 33772 34162
* 5 1018
* 1 34164
* 127 6461
* 5 34166
* 1 34167
* 5 6118
* 1 34169
* 1 12190
* 5 6443
* 1 34172
* 142 6461
* 5 34174
* 1 34175
* 5 6034
* 1 34177
+ 34176 34178
+ 34173 34179
+ 34171 34180
+ 34170 34181
+ 34168 34182
+ 34165 34183
+ 12186 34184
= 1 33550
+ 34168 34170
+ 34165 34187
+ 12186 34188
+ 34181 34189
* 17 6461
* 5 34191
* 394 6480
* 17 34193
* 5 34194
* 17 6463
* 5 34196
+ 34195 34197
+ 34192 34198
+ 31993 34199
* 5 4574
* 17 6034
* 5 34202
* 142 6480
* 17 34204
* 5 34205
* 17 14196
* 5 34207
+ 34206 34208
+ 34203 34209
+ 34201 34210
+ 34200 34211
= 34212 1
+ 34170 34180
+ 34168 34214
+ 34165 34215
+ 12186 34216
+ 34171 34217
+ 34208 34199
+ 34206 34219
+ 34203 34220
+ 34201 34221
+ 31993 34222
= 34223 1
+ 34171 34216
+ 12186 34225
+ 31993 34221
+ 34201 34227
+ 34201 1
= 34228 34229
= 34227 1
+ 34171 34215
+ 34165 34232
+ 31993 34220
+ 34203 34234
+ 34203 1
= 34235 34236
= 34234 1
+ 34171 34214
+ 34168 34239
+ 31993 34219
+ 34206 34241
+ 34206 1
= 34242 34243
+ 34208 1
+ 31993 34245
+ 31993 1
+ 34208 34247
= 34246 34248
* 17 6118
+ 34250 8
+ 34250 1
+ 5 34252
= 34251 34253
all 34254
spec 34 34171 5258
spec 34255 34170 34256
spec 34249 34180 34257
refl 34240
law 34259
subst 34244 34239 34182 34258 34260
+ 31993 34243
+ 34206 34247
= 34262 34263
spec 34255 34168 34256
spec 34264 34214 34265
subst 34238 34240 34183 34261 34266
refl 34233
law 34268
subst 34237 34232 34183 34267 34269
+ 31993 34236
+ 34203 34247
= 34271 34272
spec 34255 34165 34256
spec 34273 34215 34274
subst 34231 34233 34184 34270 34275
refl 34226
law 34277
subst 34230 34225 34184 34276 34278
+ 31993 34229
+ 34201 34247
= 34280 34281
spec 34255 12186 34256
spec 34282 34216 34283
subst 34224 34226 34185 34279 34284
+ 34180 34189
+ 34171 34286
+ 34199 34211
+ 31993 34288
= 34289 34247
= 34288 1
+ 34170 34179
+ 34168 34292
+ 34165 34293
+ 12186 34294
+ 34173 34295
+ 34208 34198
+ 34206 34297
+ 34203 34298
+ 34201 34299
+ 34192 34300
= 34301 1
+ 34173 34294
+ 12186 34303
+ 34192 34299
+ 34201 34305
= 34306 34229
= 34305 1
+ 34173 34293
+ 34165 34309
+ 34192 34298
+ 34203 34311
= 34312 34236
= 34311 1
+ 34173 34292
+ 34168 34315
+ 34192 34297
+ 34206 34317
= 34318 34243
+ 34192 34245
+ 34192 1
+ 34208 34321
= 34320 34322
* 127 6480
* 17 34324
+ 34325 8
+ 34325 1
+ 5 34327
= 34326 34328
all 34329
spec 34 34173 5258
spec 34330 34170 34331
spec 34323 34179 34332
refl 34316
law 34334
subst 34319 34315 34214 34333 34335
+ 34192 34243
+ 34206 34321
= 34337 34338
spec 34330 34168 34331
spec 34339 34292 34340
subst 34314 34316 34215 34336 34341
refl 34310
law 34343
subst 34313 34309 34215 34342 34344
+ 34192 34236
+ 34203 34321
= 34346 34347
spec 34330 34165 34331
spec 34348 34293 34349
subst 34308 34310 34216 34345 34350
refl 34304
law 34352
subst 34307 34303 34216 34351 34353
+ 34192 34229
+ 34201 34321
= 34355 34356
spec 34330 12186 34331
spec 34357 34294 34358
subst 34302 34304 34217 34354 34359
+ 34179 34189
+ 34173 34361
+ 34198 34211
+ 34192 34363
= 34364 34321
= 34363 1
+ 34170 34178
+ 34168 34367
+ 34165 34368
+ 12186 34369
+ 34176 34370
+ 34208 34197
+ 34206 34372
+ 34203 34373
+ 34201 34374
+ 34195 34375
= 34376 1
+ 34176 34369
+ 12186 34378
+ 34195 34374
+ 34201 34380
= 34381 34229
= 34380 1
+ 34176 34368
+ 34165 34384
+ 34195 34373
+ 34203 34386
= 34387 34236
= 34386 1
+ 34176 34367
+ 34168 34390
+ 34195 34372
+ 34206 34392
= 34393 34243
+ 34195 34245
+ 34195 1
+ 34208 34396
= 34395 34397
* 549 720
* 542 34399
* 127 34400
* 17 34401
+ 34402 8
+ 34402 1
+ 5 34404
= 34403 34405
all 34406
spec 34 34176 5258
spec 34407 34170 34408
spec 34398 34178 34409
refl 34391
law 34411
subst 34394 34390 34292 34410 34412
+ 34195 34243
+ 34206 34396
= 34414 34415
spec 34407 34168 34408
spec 34416 34367 34417
subst 34389 34391 34293 34413 34418
refl 34385
law 34420
subst 34388 34384 34293 34419 34421
+ 34195 34236
+ 34203 34396
= 34423 34424
spec 34407 34165 34408
spec 34425 34368 34426
subst 34383 34385 34294 34422 34427
refl 34379
law 34429
subst 34382 34378 34294 34428 34430
+ 34195 34229
+ 34201 34396
= 34432 34433
spec 34407 12186 34408
spec 34434 34369 34435
subst 34377 34379 34295 34431 34436
+ 34178 34189
+ 34176 34438
+ 34197 34211
+ 34195 34440
= 34441 34396
= 34440 1
+ 34178 34188
+ 12186 34444
+ 34197 34210
+ 34201 34446
= 34447 34229
= 34446 1
+ 34178 34187
+ 34165 34450
+ 34197 34209
+ 34203 34452
= 34453 34236
= 34452 1
+ 34178 34170
+ 34168 34456
+ 34197 34208
+ 34206 34458
= 34459 34243
+ 34197 1
+ 1 34197
= 34461 34462
spec 15 34178 5258
spec 34463 34170 34464
refl 34457
law 34466
subst 34460 34456 34367 34465 34467
+ 34197 34243
+ 34206 34461
= 34469 34470
* 127 6721
* 17 34472
+ 34473 8
+ 34473 1
+ 5 34475
= 34474 34476
all 34477
spec 34 34178 5258
spec 34478 34168 34479
spec 34471 34170 34480
subst 34455 34457 34368 34468 34481
refl 34451
law 34483
subst 34454 34450 34368 34482 34484
+ 34197 34236
+ 34203 34461
= 34486 34487
spec 34478 34165 34479
spec 34488 34187 34489
subst 34449 34451 34369 34485 34490
refl 34445
law 34492
subst 34448 34444 34369 34491 34493
+ 34197 34229
+ 34201 34461
= 34495 34496
spec 34478 12186 34479
spec 34497 34188 34498
subst 34443 34445 34370 34494 34499
refl 34439
law 34501
subst 34442 34438 34370 34500 34502
+ 34198 1
+ 34195 34461
= 34504 34505
+ 34402 5
+ 34507 1
= 34508 34403
all 34509
spec 23 34176 5258
spec 34510 34178 34511
spec 34506 34189 34512
subst 34366 34439 34371 34503 34513
subst 34366 34371 34295 34437 34514
refl 34362
law 34516
subst 34365 34361 34295 34515 34517
+ 34199 1
+ 34192 34504
= 34519 34520
+ 34325 5
+ 34522 1
= 34523 34326
all 34524
spec 23 34173 5258
spec 34525 34179 34526
spec 34521 34189 34527
subst 34291 34362 34296 34518 34528
subst 34291 34296 34217 34360 34529
refl 34287
law 34531
subst 34290 34286 34217 34530 34532
+ 34200 1
+ 31993 34519
= 34534 34535
+ 34250 5
+ 34537 1
= 34538 34251
all 34539
spec 23 34171 5258
spec 34540 34180 34541
spec 34536 34189 34542
subst 34213 34287 34218 34533 34543
subst 34213 34218 34185 34285 34544
+ 34181 33542
+ 34200 33549
= 34547 34534
= 33549 1
+ 12186 34170
* 33380 34550
+ 34201 34208
* 18701 34552
= 34553 1
+ 34165 34168
+ 34550 34555
+ 34203 34206
+ 34552 34557
= 34558 1
+ 34170 34555
+ 12186 34560
+ 34208 34557
+ 34201 34562
= 34563 34229
= 34562 1
+ 34170 34168
+ 34165 34566
+ 34208 34206
+ 34203 34568
= 34569 34236
+ 1 34208
= 34245 34571
spec 15 34170 5258
spec 34572 34168 34573
refl 34567
law 34575
subst 34570 34566 34187 34574 34576
+ 34208 34236
+ 34203 34245
= 34578 34579
* 127 14216
* 17 34581
+ 34582 8
+ 34582 1
+ 5 34584
= 34583 34585
all 34586
spec 34 34170 5258
spec 34587 34165 34588
spec 34580 34168 34589
subst 34565 34567 34188 34577 34590
refl 34561
law 34592
subst 34564 34560 34188 34591 34593
+ 34552 1
+ 34201 34245
= 34595 34596
* 17 1018
+ 34598 5
+ 34599 1
+ 34598 8
= 34600 34601
all 34602
spec 23 12186 5258
spec 34603 34170 34604
spec 34597 34555 34605
subst 34559 34561 34189 34594 34606
* 51 34550
* 394 34550
+ 34608 34609
* 51 34552
* 542 34552
+ 34611 34612
= 34613 1
+ 34550 34609
+ 34552 34612
= 34616 34595
= 34612 1
* 394 12186
* 394 34170
+ 34619 34620
* 542 34201
* 542 34208
+ 34622 34623
= 34624 1
+ 34165 34620
+ 34203 34623
= 34627 34236
= 34623 1
* 394 34169
* 1 34630
* 542 34207
* 5 34632
= 34633 59
= 34632 1
* 394 6118
* 5 34636
* 542 14196
* 17 34638
= 34639 70
= 34638 1
* 1018 542
* 6034 1
* 142 4176
= 34643 34644
spec 14526 394 14527
spec 34645 542 34646
* 14477 542
* 542 142
* 34649 549
= 34650 16267
spec 7070 127 7071
refl 34648
law 34653
subst 34651 14477 1018 34652 34654
= 1 34650
* 34649 1
* 542 3772
= 34657 34658
spec 32019 127 32020
spec 34659 542 34660
subst 34656 34648 34636 34661 34654
subst 34641 34648 34642 34655 34662
subst 34641 34642 34166 34647 34663
refl 34637
law 34665
subst 34640 34636 34166 34664 34666
* 930 6118
spec 32008 6118 32009
* 1054 6118
* 7012 14196
* 1 14196
= 34671 34672
refl 34670
law 34674
subst 34673 1054 930 7141 34675
= 1 34671
spec 32018 6118 32021
subst 34677 34670 34630 34678 34675
subst 34635 34670 34668 34676 34679
subst 34635 34668 34637 34669 34680
subst 34635 34637 34167 34667 34681
refl 34631
law 34683
subst 34634 34630 34167 34682 34684
* 7046 34169
* 3207 1
* 5 4176
= 34687 34688
spec 85 394 12206
spec 34689 34169 34690
* 1056 34169
* 4174 34207
* 1 34207
= 34693 34694
refl 34692
law 34696
subst 34695 1056 7046 7072 34697
= 1 34693
spec 32019 1 32020
spec 14702 34169 34700
subst 34699 34692 34620 34701 34697
subst 34629 34692 34686 34698 34702
subst 34629 34686 34631 34691 34703
subst 34629 34631 34168 34685 34704
refl 34626
law 34706
subst 34628 34620 34168 34705 34707
+ 1 34623
= 34624 34709
= 34622 1
* 394 3565
* 1 34712
* 542 4574
* 5 34714
= 34715 59
= 34714 1
* 5 14477
* 17 34649
= 34719 70
refl 34718
law 34721
subst 34720 14477 1018 34652 34722
* 930 127
spec 32008 127 32009
* 1054 127
* 7012 142
= 34727 12196
refl 34726
law 34729
subst 34728 1054 930 7141 34730
= 1 34727
spec 32018 127 32021
subst 34732 34726 34712 34733 34730
subst 34717 34726 34724 34731 34734
subst 34717 34724 34718 34725 34735
subst 34717 34718 34164 34723 34736
refl 34713
law 34738
subst 34716 34712 34164 34737 34739
* 7046 3565
spec 34689 3565 34690
* 1056 3565
* 4174 4574
* 1 4574
= 34744 34745
refl 34743
law 34747
subst 34746 1056 7046 7072 34748
= 1 34744
spec 14702 3565 34700
subst 34750 34743 34619 34751 34748
subst 34711 34743 34741 34749 34752
subst 34711 34741 34713 34742 34753
subst 34711 34713 34165 34740 34754
refl 34621
law 34756
subst 34710 34619 34165 34755 34757
subst 34625 34626 34555 34708 34758
* 542 34229
+ 34622 4176
= 34760 34761
spec 16922 12186 16923
spec 34762 34170 34763
subst 34618 34621 34555 34759 34764
refl 34615
law 34766
subst 34617 34609 34555 34765 34767
+ 1 34612
= 34613 34769
= 34611 1
* 51 12186
* 51 34170
+ 34772 34773
* 51 34201
* 51 34208
+ 34775 34776
= 34777 1
+ 12186 34773
+ 34201 34776
= 34780 34229
spec 56 34170 5258
refl 34779
law 34783
subst 34781 34773 34170 34782 34784
+ 1 34776
= 34777 34786
spec 56 12186 5258
refl 34774
law 34789
subst 34787 34772 12186 34788 34790
subst 34778 34779 34550 34785 34791
* 51 34229
+ 34775 55
= 34793 34794
* 51 8
+ 749 55
= 34796 34797
all 34798
spec 74 51 5258
spec 34799 12186 34800
spec 34795 34170 34801
subst 34771 34774 34550 34792 34802
refl 34610
law 34804
subst 34770 34608 34550 34803 34805
subst 34614 34615 34556 34768 34806
spec 33723 34550 33724
subst 34554 34610 34556 34807 34808
subst 34554 34556 34189 34607 34809
* 33380 33541
* 18701 33548
= 34812 33721
= 33548 1
* 1 3207
+ 64 34815
* 34816 127
* 5 16382
+ 6283 34818
* 34819 142
= 34820 1
* 34815 127
+ 12217 34822
* 6283 142
* 34818 142
+ 34824 34825
= 34826 1
+ 12186 34822
+ 34201 34825
= 34829 34229
= 34825 1
* 3207 127
* 1 34832
* 16382 142
* 5 34834
= 34835 59
= 34834 1
* 5 12086
* 17 18691
= 34839 70
refl 34838
law 34841
subst 34840 12086 6118 18757 34842
spec 16435 127 16436
subst 34837 34838 34169 34843 34844
refl 34833
law 34846
subst 34836 34832 34169 34845 34847
* 34818 1
* 5 16433
= 34849 34850
spec 85 3207 12206
spec 34851 127 34852
subst 34831 34833 34170 34848 34853
refl 34828
law 34855
subst 34830 34822 34170 34854 34856
+ 1 34825
= 34826 34858
refl 34823
law 34860
subst 34859 12217 12186 12222 34861
subst 34827 34828 34550 34857 34862
* 34819 1
+ 12218 34849
= 34864 34865
+ 4579 5
* 34867 1
+ 14626 59
= 34868 34869
all 34870
spec 80 64 5258
spec 34871 34815 34872
spec 34866 127 34873
subst 34821 34823 34550 34863 34874
= 33548 12196
= 33547 1
+ 5 3207
* 34878 1
+ 17 16382
* 34880 5
= 34881 1
+ 59 34687
* 16382 5
+ 69 34884
= 34885 1
+ 64 34687
+ 6283 34884
+ 6283 1
= 34888 34889
= 34884 1
* 5 7069
* 17 769
= 34893 1
* 64 542
spec 12220 542 12221
* 69 549
= 34897 16267
refl 3496
law 34899
subst 34898 59 64 6312 34900
= 1 34897
spec 84 542 25969
subst 34902 3496 34892 34903 34900
subst 34894 3496 34895 34901 34904
subst 34894 34895 34815 34896 34905
* 17 5273
= 34907 70
refl 34688
law 34909
subst 34908 4176 7069 16283 34910
spec 16435 1 16436
subst 34891 34688 34892 34911 34912
subst 34891 34892 34815 34906 34913
refl 34887
law 34915
subst 34890 34687 34815 34914 34916
+ 1 34884
= 34885 34918
refl 34883
law 34920
subst 34919 59 64 6312 34921
subst 34886 34887 34816 34917 34922
* 34880 1
+ 70 16433
= 34924 34925
spec 26186 3207 26187
spec 34926 1 34927
subst 34882 34883 34816 34923 34928
= 33547 64
= 32802 1
* 18701 5
* 18703 17
= 34933 1
+ 749 4174
+ 10019 16403
= 34936 1
+ 5 4174
+ 17 16403
= 34939 25
refl 34938
law 34941
subst 34940 4174 3207 16406 34942
= 34936 16895
spec 56 5 5258
refl 34935
law 34946
subst 34944 749 5 34945 34947
subst 34937 34938 34878 34943 34948
spec 33757 5 33758
subst 34934 34935 34878 34949 34950
= 32802 5936
refl 1217
law 34953
subst 34952 764 18701 18750 34954
subst 34931 34932 34878 34951 34955
refl 33540
law 34957
subst 34930 1217 34878 34956 34958
subst 34877 34879 34816 34929 34959
subst 34876 33540 34816 34960 34159
subst 34814 34817 34550 34875 34961
refl 34811
law 34963
subst 34813 33541 34550 34962 34964
* 1 33548
= 33549 34966
refl 33542
law 34968
subst 34967 593 33380 33426 34969
subst 34549 34811 34551 34965 34970
subst 34549 34551 34189 34810 34971
refl 34546
law 34973
subst 34548 33542 34189 34972 34974
+ 1 33549
= 33550 34976
= 33546 1
+ 34171 34173
* 18701 34979
+ 31993 34192
* 18703 34981
= 34982 1
+ 34979 34179
+ 34981 1
+ 31993 34321
= 34985 34986
spec 34540 34173 34541
spec 34987 34179 34988
* 51 34979
* 542 34979
+ 34990 34991
* 51 34981
* 549 34981
+ 34993 34994
= 34995 1
+ 34979 34991
+ 34981 34994
= 34998 34985
= 34994 1
+ 34178 34176
spec 34463 34176 34464
* 542 34171
* 542 34173
+ 35003 35004
* 549 31993
* 549 34192
+ 35006 35007
= 35008 1
+ 34178 35004
+ 34197 35007
= 35011 34461
= 35007 1
* 542 34172
* 1 35014
* 549 34191
* 5 35016
= 35017 59
= 35016 1
* 542 6443
* 5 35020
* 549 6461
* 17 35022
= 35023 70
= 35022 1
* 142 15458
* 394 15476
= 35027 1056
spec 16268 394 16269
refl 35026
law 35030
subst 35028 15458 6461 35029 35031
* 6034 394
* 6463 1
* 394 5275
= 35034 35035
spec 14703 542 14704
spec 35036 394 35037
* 34649 394
* 549 394
* 35040 542
= 35041 7069
spec 16268 142 16269
refl 35039
law 35044
subst 35042 34649 6034 35043 35045
= 1 35041
* 35040 1
* 549 1056
= 35048 35049
spec 16294 142 16295
spec 35050 394 35051
subst 35047 35039 35020 35052 35045
subst 35025 35039 35033 35046 35053
subst 35025 35033 35026 35038 35054
subst 35025 35026 34174 35032 35055
refl 35021
law 35057
subst 35024 35020 34174 35056 35058
* 3207 6443
spec 16435 6443 16436
* 4174 6443
* 16403 6461
* 1 6461
= 35063 35064
refl 35062
law 35066
subst 35065 4174 3207 16406 35067
= 1 35063
spec 16447 6443 16448
subst 35069 35062 35014 35070 35067
subst 35019 35062 35060 35068 35071
subst 35019 35060 35021 35061 35072
subst 35019 35021 34175 35059 35073
refl 35015
law 35075
subst 35018 35014 34175 35074 35076
* 7069 34172
spec 16277 34172 16278
* 4176 34172
* 5273 34191
* 1 34191
= 35081 35082
refl 35080
law 35084
subst 35083 4176 7069 16283 35085
= 1 35081
spec 16290 34172 16296
subst 35087 35080 35004 35088 35085
subst 35013 35080 35078 35086 35089
subst 35013 35078 35015 35079 35090
subst 35013 35015 34176 35077 35091
refl 35010
law 35093
subst 35012 35004 34176 35092 35094
+ 1 35007
= 35008 35096
= 35006 1
* 542 12190
* 1 35099
* 549 4569
* 5 35101
= 35102 59
= 35101 1
* 5 34649
* 17 35040
= 35106 70
refl 35105
law 35108
subst 35107 34649 6034 35043 35109
* 3207 142
spec 16435 142 16436
* 4174 142
* 16403 394
= 35114 7046
refl 35113
law 35116
subst 35115 4174 3207 16406 35117
= 1 35114
spec 16447 142 16448
subst 35119 35113 35099 35120 35117
subst 35104 35113 35111 35118 35121
subst 35104 35111 35105 35112 35122
subst 35104 35105 34177 35110 35123
refl 35100
law 35125
subst 35103 35099 34177 35124 35126
* 7069 12190
spec 16277 12190 16278
* 4176 12190
* 5273 4569
* 1 4569
= 35131 35132
refl 35130
law 35134
subst 35133 4176 7069 16283 35135
= 1 35131
spec 16290 12190 16296
subst 35137 35130 35003 35138 35135
subst 35098 35130 35128 35136 35139
subst 35098 35128 35100 35129 35140
subst 35098 35100 34178 35127 35141
refl 35005
law 35143
subst 35097 35003 34178 35142 35144
subst 35009 35010 35001 35095 35145
* 549 34247
+ 35006 5275
= 35147 35148
* 720 8
+ 5322 5324
= 35150 35151
all 35152
spec 74 542 5258
spec 35153 34171 35154
spec 35149 34173 35155
subst 35000 35005 35001 35146 35156
subst 35000 35001 34179 35002 35157
refl 34997
law 35159
subst 34999 34991 34179 35158 35160
+ 1 34994
= 34995 35162
= 34993 1
* 51 34171
* 51 34173
+ 35165 35166
* 51 31993
* 51 34192
+ 35168 35169
= 35170 1
+ 34171 35166
+ 31993 35169
= 35173 34247
spec 56 34173 5258
refl 35172
law 35176
subst 35174 35166 34173 35175 35177
+ 1 35169
= 35170 35179
spec 56 34171 5258
refl 35167
law 35182
subst 35180 35165 34171 35181 35183
subst 35171 35172 34979 35178 35184
* 51 34247
+ 35168 55
= 35186 35187
spec 34799 34171 34800
spec 35188 34173 35189
subst 35164 35167 34979 35185 35190
refl 34992
law 35192
subst 35163 34990 34979 35191 35193
subst 34996 34997 34984 35161 35194
spec 33757 34979 33758
subst 34983 34992 34984 35195 35196
subst 34983 34984 34181 34989 35197
* 18701 33538
* 18703 33545
= 35200 33755
= 33545 1
* 1 930
+ 64 35203
* 35204 142
+ 6283 16371
* 35206 394
= 35207 1
* 64 142
* 35203 142
+ 35209 35210
* 16371 394
+ 32033 35212
= 35213 1
+ 34171 35210
+ 31993 35212
= 35216 34247
= 35212 1
* 930 142
* 1 35219
* 7113 394
* 5 35221
= 35222 59
= 35221 1
* 5 14491
* 17 15458
= 35226 70
spec 7070 142 7071
refl 35225
law 35229
subst 35227 14491 6443 35228 35230
spec 32008 142 32009
subst 35224 35225 34172 35231 35232
refl 35220
law 35234
subst 35223 35219 34172 35233 35235
* 16371 1
* 5 16314
= 35237 35238
spec 85 930 12206
spec 35239 142 35240
subst 35218 35220 34173 35236 35241
refl 35215
law 35243
subst 35217 35210 34173 35242 35244
+ 1 35212
= 35213 35246
spec 12220 142 12221
refl 35211
law 35249
subst 35247 35209 34171 35248 35250
subst 35214 35215 34979 35245 35251
* 35206 1
+ 12218 35237
= 35253 35254
spec 34871 35203 34872
spec 35255 142 35256
subst 35208 35211 34979 35252 35257
= 33545 7046
= 33544 1
+ 1 7046
* 5 35261
* 17 34878
= 35263 1
* 5 7046
+ 59 35265
+ 69 16381
= 35267 1
+ 64 35265
+ 6283 16381
= 35270 34889
= 16381 1
* 64 394
spec 12220 394 12221
= 16389 7069
refl 1244
law 35276
subst 35275 59 64 6312 35277
= 1 16389
spec 84 394 25969
subst 35279 1244 35265 35280 35277
subst 35272 1244 35273 35278 35281
subst 35272 35273 35203 35274 35282
refl 35269
law 35284
subst 35271 35265 35203 35283 35285
+ 1 16381
= 35267 35287
refl 35266
law 35289
subst 35288 59 64 6312 35290
subst 35268 35269 35204 35286 35291
all 6550
spec 74 5 5258
spec 35293 1 35294
spec 72 7046 35295
subst 35264 35266 35204 35292 35296
= 33544 70
= 1217 1
* 33380 1
= 34932 1
+ 55 1056
= 34935 1
+ 1 1056
= 34938 8
refl 35304
law 35306
subst 35305 1056 7046 7072 35307
= 34935 16891
refl 35302
law 35310
subst 35309 55 1 13387 35311
subst 35303 35304 35261 35308 35312
spec 33723 1 33724
subst 35301 35302 35261 35313 35314
= 1217 64
refl 32799
law 35317
subst 35316 593 33380 33426 35318
subst 35299 35300 35261 35315 35319
refl 33537
law 35321
subst 35298 32799 35261 35320 35322
subst 35260 35262 35204 35297 35323
subst 35259 33537 35204 35324 33918
subst 35202 35205 34979 35258 35325
refl 35199
law 35327
subst 35201 33538 34979 35326 35328
* 1 33545
= 33546 35330
refl 33539
law 35332
subst 35331 764 18701 18750 35333
subst 34978 35199 34980 35329 35334
subst 34978 34980 34181 35198 35335
refl 33543
law 35337
subst 34977 33539 34181 35336 35338
subst 33551 34546 34190 34975 35339
subst 33551 34190 34185 34545 35340
subst 34186 33543 34185 35341 35338
* 5 6461
* 1 35343
+ 35344 34815
+ 35203 35345
+ 64 35346
* 35347 7043
* 17 6480
* 5 35349
+ 35350 34818
+ 16371 35351
+ 6283 35352
* 35353 16677
= 35354 1
+ 12186 34171
+ 35356 34216
+ 34201 31993
+ 35358 34221
= 35359 1
+ 35358 1
= 35361 34281
spec 34603 34171 34604
spec 35362 34216 35363
subst 35360 34226 34185 34279 35364
* 64 7043
* 35346 7043
+ 35366 35367
* 6283 16677
* 35352 16677
+ 35369 35370
= 35371 1
+ 35356 35367
+ 35358 35370
= 35374 35361
= 35370 1
+ 34165 34173
+ 35377 34293
+ 34203 34192
+ 35379 34298
= 35380 1
+ 35379 1
= 35382 34347
* 127 6463
* 17 35384
+ 35385 5
+ 35386 1
+ 35385 8
= 35387 35388
all 35389
spec 23 34165 5258
spec 35390 34173 35391
spec 35383 34293 35392
subst 35381 34310 34216 34345 35393
* 35203 7043
* 35345 7043
+ 35395 35396
* 16371 16677
* 35351 16677
+ 35398 35399
= 35400 1
+ 35377 35396
+ 35379 35399
= 35403 35382
= 35399 1
+ 34168 34176
+ 35406 34367
+ 34206 34195
+ 35408 34372
= 35409 1
+ 35408 1
= 35411 34415
* 394 34399
* 127 35413
* 17 35414
+ 35415 5
+ 35416 1
+ 35415 8
= 35417 35418
all 35419
spec 23 34168 5258
spec 35420 34176 35421
spec 35412 34367 35422
subst 35410 34391 34293 34413 35423
* 35344 7043
* 34815 7043
+ 35425 35426
* 35350 16677
* 34818 16677
+ 35428 35429
= 35430 1
+ 35406 35426
+ 35408 35429
= 35433 35411
= 35429 1
* 34815 142
+ 34822 35436
* 34818 394
+ 34825 35438
= 35439 1
+ 34170 35436
+ 34208 35438
= 35442 34245
= 35438 1
* 1 35111
* 16382 394
* 5 35446
= 35447 59
= 35446 1
subst 35449 35105 34177 35110 35112
refl 35445
law 35451
subst 35448 35111 34177 35450 35452
spec 34851 142 34852
subst 35444 35445 34178 35453 35454
refl 35441
law 35456
subst 35443 35436 34178 35455 35457
+ 1 35438
= 35439 35459
refl 35437
law 35461
subst 35460 34822 34170 34854 35462
subst 35440 35441 34367 35458 35463
* 34818 143
+ 34825 34849
= 35465 35466
* 17 26853
* 35468 8
* 35468 5
* 35468 1
+ 35470 35471
= 35469 35472
all 35473
spec 74 34815 5258
spec 35474 127 35475
spec 35467 142 35476
subst 35435 35437 34367 35464 35477
refl 35432
law 35479
subst 35434 35426 34367 35478 35480
+ 1 35429
= 35430 35482
= 35428 1
* 35344 127
* 35344 142
+ 35485 35486
* 35350 142
* 35350 394
+ 35488 35489
= 35490 1
+ 34168 35486
+ 34206 35489
= 35493 34243
= 35489 1
* 35343 142
* 1 35496
* 35349 394
* 5 35498
= 35499 59
= 35498 1
* 6461 142
* 5 35502
* 6480 394
* 17 35504
= 35505 70
= 35504 1
* 394 6034
* 542 6463
= 35509 1
* 6443 542
* 6461 1
* 394 4176
= 35512 35513
spec 14703 394 14704
spec 35514 542 35515
* 14491 542
* 15458 549
= 35518 16267
refl 35517
law 35520
subst 35519 14491 6443 35228 35521
= 1 35518
* 15458 1
* 542 1056
= 35524 35525
spec 32019 142 32020
spec 35526 542 35527
subst 35523 35517 35508 35528 35521
subst 35510 35517 35511 35522 35529
subst 35510 35511 34174 35516 35530
* 394 34649
* 542 35040
= 35533 4176
refl 35532
law 35535
subst 35534 34649 6034 35043 35536
* 6480 1
* 542 5275
= 35538 35539
spec 32019 542 32020
spec 35540 142 35541
subst 35507 35532 35508 35537 35542
subst 35507 35508 34174 35531 35543
refl 35503
law 35545
subst 35506 35502 34174 35544 35546
* 35349 1
* 17 35538
= 35548 35549
spec 14511 6461 14512
spec 35550 142 35551
subst 35501 35503 34175 35547 35552
refl 35497
law 35554
subst 35500 35496 34175 35553 35555
* 35350 1
* 5 35548
= 35557 35558
spec 85 35343 12206
spec 35559 142 35560
subst 35495 35497 34176 35556 35561
refl 35492
law 35563
subst 35494 35486 34176 35562 35564
+ 1 35489
= 35490 35566
= 35488 1
* 35343 127
* 1 35569
* 35349 142
* 5 35571
= 35572 59
= 35571 1
* 6461 127
* 5 35575
* 6480 142
* 17 35577
= 35578 70
= 35577 1
* 394 12086
* 542 18691
= 35582 4176
refl 35581
law 35584
subst 35583 12086 6118 18757 35585
spec 35540 127 35541
subst 35580 35581 34636 35586 35587
subst 35580 34636 34166 34664 35588
refl 35576
law 35590
subst 35579 35575 34166 35589 35591
spec 35550 127 35551
subst 35574 35576 34167 35592 35593
refl 35570
law 35595
subst 35573 35569 34167 35594 35596
spec 35559 127 35560
subst 35568 35570 34168 35597 35598
refl 35487
law 35600
subst 35567 35485 34168 35599 35601
subst 35491 35492 35406 35565 35602
* 35350 143
+ 35488 35557
= 35604 35605
* 127 34399
* 17 35607
* 35608 8
* 35608 5
* 35608 1
+ 35610 35611
= 35609 35612
all 35613
spec 74 35344 5258
spec 35614 127 35615
spec 35606 142 35616
subst 35484 35487 35406 35603 35617
refl 35427
law 35619
subst 35483 35425 35406 35618 35620
subst 35431 35432 35407 35481 35621
* 35351 1
+ 35557 34849
= 35623 35624
+ 35608 5
* 35626 1
+ 35611 59
= 35627 35628
all 35629
spec 80 35344 5258
spec 35630 34815 35631
spec 35625 7043 35632
subst 35405 35427 35407 35622 35633
subst 35405 35407 34293 35424 35634
refl 35402
law 35636
subst 35404 35396 34293 35635 35637
+ 1 35399
= 35400 35639
= 35398 1
* 35203 127
+ 35642 35210
* 16371 142
+ 35644 35212
= 35645 1
+ 34165 35210
+ 34203 35212
= 35648 34236
refl 35647
law 35650
subst 35649 35210 34173 35242 35651
= 35645 35246
= 35644 1
* 1 34724
* 7113 142
* 5 35656
= 35657 59
= 35656 1
subst 35659 34718 34164 34723 34725
refl 35655
law 35661
subst 35658 34724 34164 35660 35662
spec 35239 127 35240
subst 35654 35655 34165 35663 35664
refl 35643
law 35666
subst 35653 35642 34165 35665 35667
subst 35646 35647 35377 35652 35668
* 16371 143
+ 35644 35237
= 35670 35671
* 17 6149
* 35673 8
* 35673 5
* 35673 1
+ 35675 35676
= 35674 35677
all 35678
spec 74 35203 5258
spec 35679 127 35680
spec 35672 142 35681
subst 35641 35643 35377 35669 35682
refl 35397
law 35684
subst 35640 35395 35377 35683 35685
subst 35401 35402 35378 35638 35686
* 35352 1
+ 35237 35623
= 35688 35689
+ 35673 5
* 35691 1
+ 35676 59
= 35692 35693
all 35694
spec 80 35203 5258
spec 35695 35345 35696
spec 35690 7043 35697
subst 35376 35397 35378 35687 35698
subst 35376 35378 34216 35394 35699
refl 35373
law 35701
subst 35375 35367 34216 35700 35702
+ 1 35370
= 35371 35704
= 35369 1
+ 12217 35209
+ 34824 32033
= 35708 1
+ 12186 35209
+ 34201 32033
= 35711 34229
refl 35710
law 35713
subst 35712 35209 34171 35248 35714
+ 1 32033
= 35708 35716
refl 35707
law 35718
subst 35717 12217 12186 12222 35719
subst 35709 35710 35356 35715 35720
* 6283 143
+ 34824 12218
= 35722 35723
* 4579 8
* 4579 5
+ 35726 14626
= 35725 35727
all 35728
spec 74 64 5258
spec 35729 127 35730
spec 35724 142 35731
subst 35706 35707 35356 35721 35732
refl 35368
law 35734
subst 35705 35366 35356 35733 35735
subst 35372 35373 35357 35703 35736
* 35353 1
+ 12218 35688
= 35738 35739
spec 34871 35346 34872
spec 35740 7043 35741
subst 35355 35368 35357 35737 35742
subst 35355 35357 34185 35365 35743
* 35347 1386
* 35353 2142
= 35746 35738
spec 6765 127 6766
refl 35745
law 35749
subst 35747 1386 7043 35748 35750
* 1 2142
= 33535 35752
= 33534 1
* 34878 35261
* 34880 34878
= 35756 1
+ 35204 35345
+ 35206 1
+ 16371 1
+ 6283 35760
= 35759 35761
+ 34867 1
+ 4579 8
= 35763 35764
all 35765
spec 23 64 5258
spec 35766 35203 35767
spec 35762 35345 35768
* 3207 35261
+ 35262 35770
* 16382 34878
+ 35263 35772
= 35773 1
+ 35204 35770
+ 35206 35772
= 35776 35759
= 35772 1
+ 34815 35344
+ 34818 1
+ 1 34818
= 35780 35781
spec 15 34815 5258
spec 35782 35344 35783
* 3207 7046
+ 34687 35785
* 16382 3207
+ 34884 35787
= 35788 1
+ 34815 35785
+ 34818 35787
= 35791 35780
= 35787 1
* 5 35064
* 5 6480
* 17 35795
= 35796 1
* 64 6461
spec 12220 6461 12221
* 59 6461
* 69 6480
* 1 6480
= 35801 35802
refl 35800
law 35804
subst 35803 59 64 6312 35805
= 1 35801
spec 84 6461 25969
subst 35807 35800 35794 35808 35805
subst 35797 35800 35798 35806 35809
subst 35797 35798 35344 35799 35810
* 542 7046
* 5 35812
* 549 3207
* 17 35814
= 35815 70
= 35814 1
* 1 15458
* 5 15476
= 35819 59
refl 35818
law 35821
subst 35820 15458 6461 35029 35822
* 7069 394
spec 16277 394 16278
* 4176 394
* 5273 542
= 35827 7069
refl 35826
law 35829
subst 35828 4176 7069 16283 35830
= 1 35827
spec 16290 394 16296
subst 35832 35826 35812 35833 35830
subst 35817 35826 35824 35831 35834
subst 35817 35824 35818 35825 35835
subst 35817 35818 35064 35823 35836
refl 35813
law 35838
subst 35816 35812 35064 35837 35839
spec 16435 7046 16436
subst 35793 35813 35794 35840 35841
subst 35793 35794 35344 35811 35842
refl 35790
law 35844
subst 35792 35785 35344 35843 35845
+ 1 35787
= 35788 35847
refl 35786
law 35849
subst 35848 34687 34815 34914 35850
subst 35789 35790 35779 35846 35851
* 16382 8
+ 34884 16433
= 35853 35854
* 26853 8
* 26853 5
* 26853 1
+ 35857 35858
= 35856 35859
all 35860
spec 74 3207 5258
spec 35861 1 35862
spec 35855 7046 35863
subst 35778 35786 35779 35852 35864
subst 35778 35779 35345 35784 35865
refl 35775
law 35867
subst 35777 35770 35345 35866 35868
+ 1 35772
= 35773 35870
refl 35771
law 35872
subst 35871 35262 35204 35297 35873
subst 35774 35775 35758 35869 35874
spec 34926 35261 34927
subst 35757 35771 35758 35875 35876
subst 35757 35758 35347 35769 35877
* 34878 32799
* 34880 1217
= 35880 34924
refl 35879
law 35882
subst 35881 32799 35261 35320 35883
* 1 1217
= 33534 35885
refl 32800
law 35887
subst 35886 1217 34878 34956 35888
subst 35754 35879 35755 35884 35889
subst 35754 35755 35347 35878 35890
refl 32801
law 35892
subst 35753 32800 35347 35891 35893
subst 33536 35745 35348 35751 35894
subst 33536 35348 34185 35744 35895
subst 33536 34185 33543 35342 35896
subst 33536 33543 32802 34163 35897
mp 32803 33533 35898
mp 32798 5258 35899
intro 35900
gen 35901
mp 11921 11922 35902
intro 35903
dne 35904
mp 32767 5258 35905
intro 35906
gen 35907
mp 11921 11922 35908
intro 35909
dne 35910
mp 32735 5258 35911
intro 35912
gen 35913
mp 11921 11922 35914
intro 35915
dne 35916
intro 35917
intro 35918
intro 35919
gen 35920
gen 35921
gen 35922
gen 35923
gen 35924
mp 2180 32710 35925
intro 35926
mp 1722 5258 5258
intro 35928
intro 35929
mp 1724 5258 35930
intro 35931
dne 35932
spec 1620 127 5258
mp 1550 35934 5258
intro 35935
mp 1622 35933 35936
= 31990 127
= 31991 142
* 4437 549
= 35940 394
* 14491 720
= 35942 542
* 15458 968
= 35944 1
= 1104 1634
imp 35946 89
all 35947
imp 35948 89
+ 1639 968
= 17 35950
imp 35951 89
all 35952
imp 35953 89
imp 35954 89
imp 35949 35955
imp 35956 89
imp 35957 89
imp 1631 35958
imp 35959 89
imp 35960 89
imp 763 35961
imp 35962 89
imp 35963 89
all 35964
imp 35965 89
imp 35966 89
all 35967
imp 35968 89
= 3257 3085
imp 35970 89
all 35971
imp 35972 89
+ 3090 1388
= 17 35974
imp 35975 89
all 35976
imp 35977 89
imp 35978 89
imp 35973 35979
imp 35980 89
imp 35981 89
imp 3082 35982
imp 35983 89
imp 35984 89
imp 763 35985
imp 35986 89
imp 35987 89
all 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
imp 3082 9893
imp 35994 89
imp 35995 89
imp 763 35996
imp 35997 89
imp 35998 89
all 35999
imp 36000 89
imp 36001 89
all 36002
imp 36003 89
imp 36004 15777
imp 35993 36005
imp 1142 21214
imp 36007 89
imp 36008 89
imp 763 36009
imp 36010 89
imp 36011 89
all 36012
imp 36013 89
imp 36014 89
all 36015
imp 36016 89
imp 36017 119
imp 8057 36018
all 36019
spec 1915 1388 5258
spec 36020 542 36021
spec 36006 17 36022
mp 35969 36023 5258
mp 1659 36024 5258
subst 5436 542 17 36025 23727
* 7046 968
= 36027 127
= 3065 1670
imp 36029 89
all 36030
imp 36031 89
+ 1675 720
= 17 36033
imp 36034 89
all 36035
imp 36036 89
imp 36037 89
imp 36032 36038
imp 36039 89
imp 36040 89
imp 1667 36041
imp 36042 89
imp 36043 89
imp 763 36044
imp 36045 89
imp 36046 89
all 36047
imp 36048 89
imp 36049 89
all 36050
imp 36051 89
imp 1631 9792
imp 36053 89
imp 36054 89
imp 763 36055
imp 36056 89
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
all 36061
imp 36062 89
imp 36063 20978
imp 35969 36064
imp 36004 119
imp 12302 36066
all 36067
spec 1915 968 5258
spec 36068 394 36069
spec 36065 5 36070
mp 36052 36071 5258
mp 1695 36072 5258
refl 394
law 36074
subst 5391 394 5 36073 36075
* 70 968
= 36077 127
imp 21003 89
imp 1972 36079
imp 36080 89
imp 36081 89
imp 763 36082
imp 36083 89
imp 36084 89
all 36085
imp 36086 89
imp 36087 89
all 36088
imp 36089 89
= 3065 1184
imp 36091 89
all 36092
imp 36093 89
+ 1189 720
= 17 36095
imp 36096 89
all 36097
imp 36098 89
imp 36099 89
imp 36094 36100
imp 36101 89
imp 36102 89
imp 1180 36103
imp 36104 89
imp 36105 89
imp 763 36106
imp 36107 89
imp 36108 89
all 36109
imp 36110 89
imp 36111 89
all 36112
imp 36113 89
imp 12154 8950
imp 36114 36115
imp 1667 8360
imp 36117 89
imp 36118 89
imp 763 36119
imp 36120 89
imp 36121 89
all 36122
imp 36123 89
imp 36124 89
all 36125
imp 36126 89
imp 36127 119
imp 1695 36128
all 36129
spec 1915 549 5258
spec 36130 142 36131
spec 36116 1 36132
mp 36090 36133 5258
= 1623 13073
+ 1 720
= 6559 36136
= 142 720
imp 36137 36138
spec 15772 549 15773
spec 36139 968 36140
= 12853 1
= 1 13190
refl 13073
law 36144
subst 36143 13073 1388 5258 36145
subst 36142 1388 13073 36146 5258
mp 36135 36141 36147
subst 13066 127 549 36148 5258
mp 12010 36134 36149
subst 4759 142 1 36150 9163
subst 36078 1 142 36151 5258
subst 36028 5 394 36076 36152
subst 35945 17 542 36026 36153
intro 36154
mp 1697 5258 5258
intro 36156
intro 36157
mp 1699 5258 36158
intro 36159
dne 36160
mp 1697 36155 36161
intro 36162
mp 1243 5258 5258
intro 36164
intro 36165
mp 1699 5258 36166
intro 36167
dne 36168
mp 1243 36163 36169
intro 36170
mp 1700 5258 5258
intro 36172
intro 36173
mp 1702 5258 36174
intro 36175
dne 36176
mp 1700 36171 36177
intro 36178
mp 1695 5258 5258
intro 36180
intro 36181
mp 1702 5258 36182
intro 36183
dne 36184
mp 1695 36179 36185
intro 36186
mp 1703 5258 5258
intro 36188
intro 36189
mp 1705 5258 36190
intro 36191
dne 36192
mp 1703 36187 36193
intro 36194
mp 1659 5258 5258
intro 36196
intro 36197
mp 1705 5258 36198
intro 36199
dne 36200
mp 1659 36195 36201
intro 36202
mp 1706 5258 5258
intro 36204
intro 36205
mp 1708 5258 36206
intro 36207
dne 36208
mp 1706 36203 36209
intro 36210
mp 1624 5258 5258
intro 36212
intro 36213
mp 1708 5258 36214
intro 36215
dne 36216
mp 1624 36211 36217
intro 36218
mp 1709 36219 5258
mp 35943 5258 36220
intro 36221
gen 36222
mp 1711 5258 36223
intro 36224
dne 36225
mp 35941 5258 36226
intro 36227
gen 36228
mp 1714 5258 36229
intro 36230
dne 36231
mp 35939 5258 36232
intro 36233
gen 36234
mp 1717 5258 36235
intro 36236
dne 36237
mp 35938 5258 36238
intro 36239
gen 36240
mp 1720 35937 36241
intro 36242
dne 36243
intro 36244
intro 36245
intro 36246
intro 36247
intro 36248
gen 36249
gen 36250
gen 36251
gen 36252
gen 36253
gen 36254
gen 36255
mp 1928 35927 36256
intro 36257
imp 13648 18077
imp 36259 89
imp 36260 89
imp 763 36261
imp 36262 89
imp 36263 89
all 36264
imp 36265 89
imp 36266 89
all 36267
imp 36268 89
imp 13659 119
imp 36269 36270
all 36271
all 36272
imp 1915 36273
all 36274
imp 1848 119
imp 1789 36276
all 36277
all 36278
ind 1915
spec 1850 5 5258
mp 1789 36281 5258
subst 4449 51 1 32670 36282
intro 36283
intro 36284
gen 36285
gen 36286
mp 36279 36280 36287
= 17 318
imp 36289 89
imp 1243 36290
imp 36291 89
imp 36292 89
all 36293
imp 18204 1139
all 36295
all 36296
imp 36297 26747
imp 36298 89
imp 36299 89
imp 763 36300
imp 36301 89
imp 36302 89
all 36303
imp 36304 89
imp 36305 89
all 36306
imp 36307 89
= 5 601
imp 36309 89
imp 12693 36310
imp 36311 89
imp 36312 89
all 36313
imp 36314 89
imp 36308 36315
spec 1886 17 5258
spec 36316 5 36317
mp 36269 36318 5258
= 17 601
imp 36320 89
imp 12693 36321
imp 36322 89
imp 36323 89
all 36324
imp 36297 26735
imp 36326 89
imp 36327 89
imp 763 36328
imp 36329 89
imp 36330 89
all 36331
imp 36332 89
imp 36333 89
all 36334
imp 36335 89
imp 18620 1139
all 36337
all 36338
imp 36339 26776
imp 36340 89
imp 36341 89
imp 763 36342
imp 36343 89
imp 36344 89
all 36345
imp 36346 89
imp 36347 89
all 36348
imp 36349 89
= 5 32799
imp 36351 89
imp 11919 36352
imp 36353 89
imp 36354 89
all 36355
imp 36356 89
imp 36350 36357
spec 1886 127 5258
spec 36358 5 36359
mp 36336 36360 5258
= 13728 1
mp 36320 5258 5258
intro 36363
intro 36364
mp 36322 5258 36365
intro 36366
dne 36367
subst 4264 17 601 36368 9166
= 13728 32799
imp 11919 4449
imp 1423 36371
imp 12363 119
imp 2276 36373
all 36374
spec 36375 5 5258
spec 36372 1 36376
= 127 598
imp 36378 89
imp 1450 36379
mp 1450 5258 5258
intro 36381
intro 36382
mp 36380 5258 36383
intro 36384
dne 36385
mp 1450 36377 36386
mp 12693 5258 5258
intro 36388
intro 36389
mp 36322 5258 36390
intro 36391
dne 36392
mp 12693 36387 36393
refl 598
law 36395
subst 36370 5 1 36394 36396
subst 36362 601 17 36369 36397
mp 36378 5258 5258
intro 36399
intro 36400
mp 36380 5258 36401
intro 36402
dne 36403
subst 10016 598 17 36398 36404
mp 10015 5258 36405
intro 36406
gen 36407
mp 36325 36361 36408
intro 36409
dne 36410
mp 37 5258 36411
intro 36412
gen 36413
mp 36294 36319 36414
intro 36415
dne 36416
intro 36417
intro 36418
gen 36419
gen 36420
intro 36421
gen 36422
mp 36275 36288 36423
mp 1916 36258 36424
intro 36425
imp 36294 89
= 127 601
imp 36428 89
imp 12693 36429
imp 36430 89
imp 36431 89
all 36432
imp 36433 89
s 13728
= 7 36435
imp 36436 89
all 36437
imp 36438 89
* 1 36435
+ 36440 5
= 127 36441
imp 36442 89
all 36443
imp 36444 89
imp 36445 89
imp 36439 36446
imp 36447 89
imp 36448 89
all 36449
= 394 348
imp 36451 89
all 36452
imp 36453 89
imp 36454 89
imp 337 36455
imp 36456 89
imp 36457 89
all 36458
imp 36459 89
all 36460
spec 365 5 5258
spec 36461 1 36462
spec 363 127 36463
= 142 32799
imp 36465 89
imp 11919 36466
imp 36467 89
imp 36468 89
all 36469
imp 36470 89
spec 36469 1 5258
= 142 756
imp 36473 89
all 36474
imp 36475 89
imp 36476 89
imp 754 36477
imp 36478 89
= 542 348
imp 36480 89
all 36481
imp 36482 89
imp 36483 89
imp 337 36484
imp 36485 89
= 542 1131
imp 36487 89
all 36488
imp 36489 89
imp 36490 89
imp 1130 36491
imp 36492 89
imp 36486 36493
imp 1213 36494
all 36495
all 36496
= 184 1218
imp 36498 89
all 36499
imp 36500 89
+ 1223 17
= 142 36502
imp 36503 89
all 36504
imp 36505 89
imp 36506 89
imp 36501 36507
imp 36508 89
imp 36509 89
imp 36497 36510
imp 36511 89
imp 36512 89
imp 36479 36513
imp 36514 89
imp 36515 89
all 36516
imp 36517 89
spec 12691 17 5258
= 748 28059
imp 36520 89
all 36521
imp 36522 89
+ 28064 51
= 127 36524
imp 36525 89
all 36526
imp 36527 89
imp 36528 89
imp 36523 36529
imp 36530 89
* 772 142
s 36532
= 1126 36533
imp 36534 89
all 36535
imp 36536 89
* 1 36533
+ 36538 1124
= 394 36539
imp 36540 89
all 36541
imp 36542 89
imp 36543 89
imp 36537 36544
imp 36545 89
imp 992 36546
imp 823 36547
all 36548
all 36549
imp 36550 36449
imp 36551 89
imp 36552 89
imp 36531 36553
imp 36554 89
spec 36516 5 5258
mp 36531 5258 5258
= 7 414
imp 36558 89
all 36559
imp 36560 89
+ 29985 5
= 542 36562
imp 36563 89
all 36564
imp 36565 89
imp 36566 89
imp 36561 36567
imp 36568 89
+ 6038 1
= 36570 29995
imp 36571 89
all 36572
imp 36573 89
+ 30000 6037
= 542 36575
imp 36576 89
all 36577
imp 36578 89
imp 36579 89
imp 36574 36580
imp 36581 89
imp 36569 36582
imp 27364 36583
* 772 542
s 36585
= 1126 36586
imp 36587 89
all 36588
imp 36589 89
* 1 36586
+ 36591 1124
= 549 36592
imp 36593 89
all 36594
imp 36595 89
imp 36596 89
imp 36590 36597
imp 36598 89
imp 558 36599
imp 18620 36600
all 36601
spec 36602 5 5258
spec 36584 1 36603
imp 28755 11498
imp 11777 36605
imp 123 15623
imp 3973 36607
all 36608
spec 140 6 5258
spec 36609 542 36610
spec 36606 764 36611
mp 823 36612 5258
mp 28751 36613 28761
mp 3537 36604 36614
mp 992 36615 5258
intro 36616
intro 36617
gen 36618
gen 36619
mp 36550 5258 36620
mp 36448 36621 5258
intro 36622
mp 36552 36557 36623
intro 36624
mp 36555 36556 36625
intro 36626
mp 36518 36519 36627
intro 36628
mp 12693 5258 36629
+ 844 1
* 2099 17
s 36632
= 36631 36633
imp 36634 89
all 36635
imp 36636 89
* 1 36633
+ 36638 843
= 127 36639
imp 36640 89
all 36641
imp 36642 89
imp 36643 89
imp 36637 36644
imp 36645 89
= 592 36633
imp 36647 89
all 36648
imp 36649 89
+ 36638 142
= 127 36651
imp 36652 89
all 36653
imp 36654 89
imp 36655 89
imp 36650 36656
imp 36657 89
= 7 28510
imp 36659 89
all 36660
imp 36661 89
+ 28515 5
= 142 36663
imp 36664 89
all 36665
imp 36666 89
imp 36667 89
imp 36662 36668
imp 36669 89
imp 36670 10016
imp 28787 36671
= 184 28789
imp 36673 89
all 36674
imp 36675 89
+ 28794 17
= 394 36677
imp 36678 89
all 36679
imp 36680 89
imp 36681 89
imp 36676 36682
imp 36683 89
imp 28814 119
imp 36684 36685
all 36686
imp 36569 119
imp 29993 36688
all 36689
all 36690
= 549 492
imp 36692 89
all 36693
imp 36694 89
imp 36695 89
imp 490 36696
imp 36697 89
= 549 647
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
imp 646 36703
imp 36704 89
imp 36705 119
imp 36698 36706
all 36707
all 36708
all 36709
spec 660 17 5258
spec 36710 5 36711
spec 36691 591 36712
spec 36687 127 36713
spec 36672 601 36714
mp 36658 36715 5258
= 1143 593
imp 36717 89
all 36718
imp 36719 89
= 7 28495
imp 36721 89
all 36722
imp 36723 89
+ 28500 5
= 142 36725
imp 36726 89
all 36727
imp 36728 89
imp 36729 89
imp 36724 36730
imp 36731 89
+ 1218 1
= 36733 28510
imp 36734 89
all 36735
imp 36736 89
+ 28515 1217
= 142 36738
imp 36739 89
all 36740
imp 36741 89
imp 36742 89
imp 36737 36743
imp 36744 89
imp 36732 36745
imp 18769 36746
imp 3537 36547
all 36748
spec 36749 142 5258
spec 36747 1 36750
spec 107 591 5258
mp 36720 36751 36752
mp 36448 36753 5258
mp 36646 36716 36754
mp 36428 36630 36755
intro 36756
mp 36431 36472 36757
intro 36758
mp 36471 5258 36759
intro 36760
gen 36761
mp 36450 36464 36762
intro 36763
dne 36764
intro 36765
mp 1852 5258 28945
intro 36767
dne 36768
mp 807 36766 36769
intro 36770
mp 1514 5258 5258
intro 36772
intro 36773
mp 1852 5258 36774
intro 36775
dne 36776
mp 1514 36771 36777
intro 36778
mp 1853 5258 5258
intro 36780
intro 36781
mp 1855 5258 36782
intro 36783
dne 36784
mp 1853 36779 36785
intro 36786
mp 1855 5258 28458
intro 36788
dne 36789
mp 763 36787 36790
intro 36791
mp 1856 36792 5258
mp 36434 5258 36793
intro 36794
gen 36795
mp 1858 5258 36796
intro 36797
dne 36798
mp 36427 5258 36799
intro 36800
gen 36801
mp 1861 5258 36802
intro 36803
dne 36804
intro 36805
gen 36806
gen 36807
mp 1887 36426 36808
intro 36809
mp 1838 5258 28154
intro 36811
dne 36812
mp 1836 28434 36813
intro 36814
mp 1486 5258 5258
intro 36816
intro 36817
mp 1838 5258 36818
intro 36819
dne 36820
mp 1486 36815 36821
intro 36822
mp 1839 5258 5258
intro 36824
intro 36825
mp 1841 5258 36826
intro 36827
dne 36828
mp 1839 36823 36829
intro 36830
mp 1841 5258 28458
intro 36832
dne 36833
mp 763 36831 36834
intro 36835
mp 1842 36836 5258
mp 27735 5258 36837
intro 36838
gen 36839
mp 1844 5258 36840
intro 36841
dne 36842
mp 5784 5258 36843
intro 36844
gen 36845
mp 1847 5258 36846
intro 36847
dne 36848
intro 36849
gen 36850
mp 1851 36810 36851
intro 36852
imp 219 89
spec 589 1 5258
spec 588 5 36855
mp 36854 36856 5258
mp 201 5258 36857
intro 36858
dne 36859
intro 36860
gen 36861
gen 36862
mp 1824 36853 36863
intro 36864
imp 929 1738
= 1740 394
imp 1423 1798
imp 36868 89
imp 36869 89
imp 36867 36870
imp 36871 89
imp 36872 89
all 36873
imp 36874 89
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
all 36879
imp 36880 89
imp 36881 89
all 36882
imp 36883 89
imp 11569 36884
imp 36885 89
imp 36866 36886
imp 36887 89
* 55 51
= 36889 1
= 16649 5
+ 0 17
= 36892 17
= 36889 5
= 695 0
imp 36895 89
all 36896
imp 36897 89
imp 36898 1738
= 1740 542
imp 1584 1798
imp 36901 89
imp 36902 89
imp 36900 36903
imp 36904 89
imp 36905 89
all 36906
imp 36907 89
imp 36908 89
all 36909
imp 36910 89
imp 36911 89
all 36912
imp 36913 89
imp 36914 89
all 36915
imp 36916 89
imp 14849 36917
imp 36918 89
imp 36899 36919
imp 36920 89
imp 36894 36921
imp 1876 36922
imp 1497 36923
imp 1911 36924
imp 36893 36925
= 1740 127
= 592 0
imp 36928 89
all 36929
imp 36930 89
imp 36931 1738
= 2 142
imp 36933 89
all 36934
imp 36935 89
= 1740 549
imp 2252 1798
imp 36938 89
imp 36939 89
imp 36937 36940
imp 36941 89
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
all 36946
imp 36947 89
imp 36948 89
all 36949
imp 36950 89
imp 36951 89
all 36952
imp 36953 89
imp 36936 36954
imp 36955 89
imp 36932 36956
imp 36957 89
imp 1791 36958
imp 1243 36959
imp 1789 36960
imp 13033 36961
imp 36927 36962
all 36963
= 16644 142
imp 1791 27887
imp 12693 36966
imp 1789 36967
imp 1765 36968
imp 36965 36969
all 36970
all 36971
imp 27891 1738
imp 4007 1798
imp 36974 89
imp 36975 89
imp 27897 36976
imp 36977 89
imp 36978 89
all 36979
imp 36980 89
imp 36981 89
all 36982
imp 36983 89
imp 36984 89
all 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
imp 27896 36990
imp 36991 89
imp 36973 36992
imp 36993 89
imp 1791 36994
imp 1243 36995
imp 1789 36996
imp 1423 36997
imp 36867 36998
all 36999
all 37000
all 37001
imp 27422 1616
imp 1789 1701
imp 37004 89
imp 37005 89
imp 1659 37006
imp 37007 89
imp 37008 89
imp 27428 37009
imp 37010 89
imp 37011 89
all 37012
imp 37013 89
imp 37014 89
all 37015
imp 37016 89
imp 37017 89
all 37018
imp 37019 89
imp 37020 89
all 37021
imp 37022 89
imp 27427 37023
imp 37024 89
imp 37003 37025
imp 37026 89
imp 1610 37027
imp 1243 37028
imp 1789 37029
imp 1584 37030
imp 36900 37031
all 37032
all 37033
all 37034
all 37035
spec 31913 0 31914
spec 37036 51 37037
spec 37002 5 37038
spec 36972 1 37039
spec 36964 51 37040
spec 36926 1 37041
spec 3 5 5258
mp 36891 37042 37043
mp 1511 37044 5258
mp 1497 37045 5258
mp 1511 37046 5258
* 749 51
= 37048 1
= 37048 52
refl 36889
law 37051
subst 37050 55 1 13387 37052
subst 37049 52 1 13475 37053
mp 36890 37047 37054
mp 36888 5258 37055
intro 37056
gen 37057
mp 1546 31739 37058
intro 37059
dne 37060
gen 37061
mp 1820 36865 37062
intro 37063
= 5452 5
imp 37065 89
all 37066
imp 37067 89
imp 37068 11982
imp 31162 37069
spec 11995 394 11996
spec 37070 542 37071
mp 1615 37072 5258
mp 1622 37073 35936
mp 10113 11966 37074
intro 37075
dne 37076
intro 37077
mp 1617 5258 37078
= 4687 968
imp 12363 12244
imp 37081 89
imp 37082 89
imp 1209 37083
imp 37084 89
imp 37085 89
imp 4007 37086
imp 37087 89
imp 37088 89
imp 37080 37089
imp 37090 89
imp 37091 89
all 37092
imp 37093 89
imp 37094 89
all 37095
imp 37096 89
imp 37097 89
all 37098
imp 37099 89
spec 1719 127 5258
= 13081 720
= 1611 1184
imp 37103 89
all 37104
imp 37105 89
+ 1189 549
= 17 37107
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
imp 37106 37112
imp 37113 89
imp 37114 89
imp 1180 37115
imp 37116 89
imp 37117 89
imp 763 37118
imp 37119 89
imp 37120 89
all 37121
imp 37122 89
imp 37123 89
all 37124
imp 37125 89
imp 33812 89
imp 11919 37127
imp 37128 89
imp 37129 89
imp 2000 37130
imp 37131 89
imp 37132 89
imp 37126 37133
imp 37134 89
imp 37135 89
imp 37102 37136
imp 37137 89
imp 37138 89
all 37139
imp 37140 89
imp 37141 89
all 37142
imp 37143 89
spec 37098 17 5258
= 4695 549
= 3580 1975
imp 37147 89
all 37148
imp 37149 89
+ 1980 542
= 17 37151
imp 37152 89
all 37153
imp 37154 89
imp 37155 89
imp 37150 37156
imp 37157 89
imp 37158 89
imp 1972 37159
imp 37160 89
imp 37161 89
imp 763 37162
imp 37163 89
imp 37164 89
all 37165
imp 37166 89
imp 37167 89
all 37168
imp 37169 89
imp 33804 89
imp 12693 37171
imp 37172 89
imp 37173 89
imp 1584 37174
imp 37175 89
imp 37176 89
imp 37170 37177
imp 37178 89
imp 37179 89
imp 37146 37180
imp 37181 89
imp 37182 89
all 37183
imp 37184 89
spec 37142 5 5258
spec 37183 1 5258
mp 1550 5258 5258
mp 1584 5258 5258
mp 1608 5258 5258
mp 1610 36164 5258
intro 37191
mp 2073 37190 37192
intro 37193
mp 2190 37189 37194
intro 37195
mp 2193 37188 37196
intro 37197
mp 2196 37187 37198
intro 37199
mp 37185 37186 37200
intro 37201
mp 37144 37145 37202
intro 37203
mp 37100 37101 37204
intro 37205
intro 37206
mp 1722 37079 37207
intro 37208
intro 37209
intro 37210
intro 37211
intro 37212
intro 37213
gen 37214
gen 37215
gen 37216
gen 37217
gen 37218
gen 37219
gen 37220
mp 1737 37064 37221
intro 37222
imp 1862 89
all 37224
imp 37225 89
imp 1547 37226
all 37227
imp 1848 89
all 37229
imp 37230 89
ind 1547
spec 37229 51 5258
mp 1497 37233 5258
intro 37234
mp 37231 37232 37235
imp 13659 89
all 37237
imp 37238 89
spec 37237 58 5258
* 593 127
s 37241
+ 37242 1
= 37243 2713
imp 37244 89
all 37245
imp 37246 89
+ 2718 37241
= 17 37248
imp 37249 89
all 37250
imp 37251 89
imp 37252 89
imp 37247 37253
imp 37254 89
imp 37255 89
imp 13648 37256
imp 37257 89
imp 37258 89
imp 763 37259
imp 37260 89
imp 37261 89
all 37262
imp 37263 89
imp 37264 89
all 37265
imp 37266 89
imp 1876 37267
spec 1543 5 5258
spec 37268 1 37269
mp 1511 37270 5258
mp 1541 37240 37271
intro 37272
mp 37239 5258 37273
intro 37274
gen 37275
mp 1546 5258 37276
intro 37277
dne 37278
intro 37279
gen 37280
mp 37228 37236 37281
mp 1548 37223 37282
intro 37283
* 593 142
s 37285
+ 37286 1
= 37287 2713
imp 37288 89
all 37289
imp 37290 89
+ 2718 37285
= 17 37292
imp 37293 89
all 37294
imp 37295 89
imp 37296 89
imp 37291 37297
imp 37298 89
imp 37299 89
imp 13648 37300
imp 37301 89
imp 37302 89
imp 763 37303
imp 37304 89
imp 37305 89
all 37306
imp 37307 89
imp 37308 89
all 37309
imp 37310 89
* 764 394
s 37312
+ 37313 1
= 37314 3786
imp 37315 89
all 37316
imp 37317 89
+ 3791 37312
= 17 37319
imp 37320 89
all 37321
imp 37322 89
imp 37323 89
imp 37318 37324
imp 37325 89
imp 37326 89
imp 36297 37327
imp 37328 89
imp 37329 89
imp 763 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
imp 37335 89
all 37336
imp 37337 89
imp 18204 29407
all 37339
all 37340
imp 37341 89
imp 37326 37342
imp 37343 89
imp 37344 89
all 37345
imp 37346 89
imp 37347 89
all 37348
imp 18620 29419
all 37350
all 37351
imp 37352 89
imp 7806 37353
imp 37354 89
imp 37355 89
all 37356
imp 37357 89
imp 37358 89
all 37359
imp 37360 89
* 313 17
spec 743 313 29455
spec 37361 37362 37363
* 1297 542
s 37365
+ 37366 1
= 37367 7793
imp 37368 89
all 37369
imp 37370 89
+ 7798 37365
= 17 37372
imp 37373 89
all 37374
imp 37375 89
imp 37376 89
imp 37371 37377
imp 37378 89
imp 37379 89
imp 36339 37380
imp 37381 89
imp 37382 89
imp 763 37383
imp 37384 89
imp 37385 89
all 37386
imp 37387 89
imp 37388 89
all 37389
imp 37390 89
* 1396 549
s 37392
+ 37393 1
= 37394 3689
imp 37395 89
all 37396
imp 37397 89
+ 3694 37392
= 17 37399
imp 37400 89
all 37401
imp 37402 89
imp 37403 89
imp 37398 37404
imp 37405 89
imp 37406 89
imp 30909 37407
imp 37408 89
imp 37409 89
imp 763 37410
imp 37411 89
imp 37412 89
all 37413
imp 37414 89
imp 37415 89
all 37416
imp 37417 89
= 127 756
imp 37419 89
all 37420
imp 37421 89
imp 37422 89
imp 754 37423
imp 37424 89
= 394 1131
imp 37426 89
all 37427
imp 37428 89
imp 37429 89
imp 1130 37430
imp 37431 89
imp 36457 37432
imp 18620 37433
all 37434
all 37435
= 127 37372
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
imp 37371 37441
imp 37442 89
imp 37443 89
imp 37436 37444
imp 37445 89
imp 37446 89
imp 37425 37447
imp 37448 89
imp 37449 89
all 37450
imp 37451 89
spec 37416 5 5258
spec 37450 1 5258
= 748 28088
imp 37455 89
all 37456
imp 37457 89
+ 28093 51
= 142 37459
imp 37460 89
all 37461
imp 37462 89
imp 37463 89
imp 37458 37464
imp 37465 89
= 246 764
imp 37467 89
all 37468
imp 37469 89
imp 29560 29580
spec 37340 0 5258
spec 37471 51 37472
spec 250 394 5258
mp 37470 37473 37474
mp 37466 37475 5258
mp 763 5258 37476
= 5 549
imp 37478 89
* 772 394
s 37480
= 1126 37481
imp 37482 89
all 37483
imp 37484 89
* 1 37481
+ 37486 1124
= 542 37487
imp 37488 89
all 37489
imp 37490 89
imp 37491 89
imp 37485 37492
imp 37493 89
= 30896 1396
imp 37495 89
all 37496
imp 37497 89
= 29860 1103
imp 37499 89
all 37500
imp 37501 89
= 7 28667
imp 37503 89
all 37504
imp 37505 89
+ 28672 5
= 549 37507
imp 37508 89
all 37509
imp 37510 89
imp 37511 89
imp 37506 37512
imp 37513 89
= 7 1342
imp 37515 89
all 37516
imp 37517 89
+ 1347 5
= 394 37519
imp 37520 89
all 37521
imp 37522 89
imp 37523 89
imp 37518 37524
imp 37525 89
imp 37514 37526
imp 37502 37527
imp 729 29406
imp 3684 37529
all 37530
spec 37531 6 5258
spec 37528 58 37532
= 29860 6
imp 37534 89
all 37535
imp 37536 89
imp 11498 37537
spec 190 6 5258
spec 37538 549 37539
mp 1213 37540 5258
mp 37498 37533 37541
= 36570 28667
imp 37543 89
all 37544
imp 37545 89
+ 28672 6037
= 549 37547
imp 37548 89
all 37549
imp 37550 89
imp 37551 89
imp 37546 37552
imp 37553 89
imp 28858 37554
imp 11821 37555
* 772 549
s 37557
= 1126 37558
imp 37559 89
all 37560
imp 37561 89
* 1 37558
+ 37563 1124
= 720 37564
imp 37565 89
all 37566
imp 37567 89
imp 37568 89
imp 37562 37569
imp 37570 89
imp 729 37571
imp 1392 37572
all 37573
spec 37574 5 5258
spec 37556 1 37575
mp 1213 37576 5258
all 37531
imp 2373 978
all 37579
all 37580
= 695 1103
imp 37582 89
all 37583
imp 37584 89
imp 654 28858
imp 37585 37586
imp 37581 37587
* 183 968
s 37589
= 7 37590
imp 37591 89
all 37592
imp 37593 89
* 1 37590
+ 37595 5
= 1388 37596
imp 37597 89
all 37598
imp 37599 89
imp 37600 89
imp 37594 37601
imp 37602 89
imp 37603 729
imp 2039 37604
all 37605
all 37606
imp 29406 729
imp 3684 37608
imp 37607 37609
all 37610
* 183 1388
s 37612
= 7 37613
imp 37614 89
all 37615
imp 37616 89
* 1 37613
+ 37618 5
= 1181 37619
imp 37620 89
all 37621
imp 37622 89
imp 37623 89
imp 37617 37624
imp 37625 89
imp 37626 977
imp 541 37627
all 37628
all 37629
imp 558 977
imp 985 37631
imp 37630 37632
all 37633
all 37634
* 183 1181
s 37636
= 7 37637
imp 37638 89
all 37639
imp 37640 89
* 1 37637
+ 37642 5
= 1117 37643
imp 37644 89
all 37645
imp 37646 89
imp 37647 89
imp 37641 37648
imp 37649 89
= 1388 551
imp 37651 89
all 37652
imp 37653 89
imp 37654 89
imp 548 37655
imp 37656 89
imp 37650 37657
imp 541 37658
all 37659
all 37660
= 720 673
imp 37662 89
all 37663
imp 37664 89
imp 37665 89
imp 671 37666
imp 37667 89
imp 37668 37603
imp 985 37669
imp 37661 37670
all 37671
all 37672
all 37673
* 183 1117
s 37675
= 7 37676
imp 37677 89
all 37678
imp 37679 89
* 1 37676
+ 37681 5
= 1173 37682
imp 37683 89
all 37684
imp 37685 89
imp 37686 89
imp 37680 37687
imp 37688 89
imp 37689 558
imp 541 37690
all 37691
all 37692
imp 992 37626
imp 985 37694
imp 37693 37695
all 37696
all 37697
all 37698
all 37699
= 1660 970
imp 37701 89
all 37702
imp 37703 89
imp 37704 89
imp 967 37705
imp 37706 89
imp 37707 558
imp 541 37708
all 37709
all 37710
= 1117 551
imp 37712 89
all 37713
imp 37714 89
imp 37715 89
imp 548 37716
imp 37717 89
imp 992 37718
imp 985 37719
imp 37711 37720
all 37721
all 37722
all 37723
all 37724
all 37725
spec 1001 394 5258
spec 37726 142 37727
spec 37700 127 37728
spec 37674 17 37729
spec 37635 1297 37730
spec 37611 5 37731
spec 37588 1 37732
mp 37578 37733 5258
mp 18204 37734 5258
mp 355 37735 5258
mp 29406 37577 37736
mp 37494 37542 37737
intro 37738
imp 4450 11498
imp 136 37740
spec 225 5 5258
spec 37741 549 37742
= 695 6
imp 37744 89
all 37745
imp 37746 89
imp 37747 136
spec 282 5 5258
spec 37748 549 37749
mp 18204 37750 5258
mp 11354 37743 37751
mp 37479 37752 5258
mp 1213 37739 37753
mp 1138 5258 37754
intro 37755
* 6 17
s 37757
+ 37758 1
* 10437 142
s 37760
= 37759 37761
imp 37762 89
all 37763
imp 37764 89
* 1 37761
+ 37766 37757
= 394 37767
imp 37768 89
all 37769
imp 37770 89
imp 37771 89
imp 37765 37772
imp 37773 89
subst 4283 5 549 5258 5799
+ 1559 1
* 2377 142
s 37777
= 37776 37778
imp 37779 89
all 37780
imp 37781 89
* 1 37778
+ 37783 1558
= 394 37784
imp 37785 89
all 37786
imp 37787 89
imp 37788 89
imp 37782 37789
imp 37790 89
= 7 32805
imp 37792 89
all 37793
imp 37794 89
* 1 32805
+ 37796 5
= 142 37797
imp 37798 89
all 37799
imp 37800 89
imp 37801 89
imp 37795 37802
imp 37803 89
= 1611 32805
imp 37805 89
all 37806
imp 37807 89
+ 37796 549
= 142 37809
imp 37810 89
all 37811
imp 37812 89
imp 37813 89
imp 37808 37814
imp 37815 89
= 3065 32832
imp 37817 89
all 37818
imp 37819 89
* 1 32832
+ 37821 720
= 394 37822
imp 37823 89
all 37824
imp 37825 89
imp 37826 89
imp 37820 37827
imp 37828 89
= 7 32832
imp 37830 89
all 37831
imp 37832 89
+ 37821 5
= 394 37834
imp 37835 89
all 37836
imp 37837 89
imp 37838 89
imp 37833 37839
imp 37840 89
imp 37841 15777
imp 37829 37842
= 184 32859
imp 37844 89
all 37845
imp 37846 89
* 1 32859
+ 37848 17
= 542 37849
imp 37850 89
all 37851
imp 37852 89
imp 37853 89
imp 37847 37854
imp 37855 89
= 7 32859
imp 37857 89
all 37858
imp 37859 89
+ 37848 5
= 542 37861
imp 37862 89
all 37863
imp 37864 89
imp 37865 89
imp 37860 37866
imp 37867 89
imp 37868 119
imp 37856 37869
all 37870
spec 28862 549 28876
spec 37871 542 37872
spec 37843 1 37873
* 1396 394
s 37875
= 1611 37876
imp 37877 89
all 37878
imp 37879 89
* 1 37876
+ 37881 549
= 542 37882
imp 37883 89
all 37884
imp 37885 89
imp 37886 89
imp 37880 37887
imp 37888 89
* 1103 542
s 37890
= 7 37891
imp 37892 89
all 37893
imp 37894 89
* 1 37891
+ 37896 5
= 549 37897
imp 37898 89
all 37899
imp 37900 89
imp 37901 89
imp 37895 37902
imp 37903 89
imp 37904 37841
imp 18426 37905
spec 37531 549 5258
spec 37906 542 37907
mp 18268 37908 30213
mp 37889 37909 5258
mp 37816 37874 37910
= 184 455
imp 37912 89
all 37913
imp 37914 89
* 1 455
+ 37916 17
= 394 37917
imp 37918 89
all 37919
imp 37920 89
imp 37921 89
imp 37915 37922
imp 37923 89
subst 37924 5 549 5258 5258
mp 37804 37911 37925
subst 37791 542 1 37926 5258
subst 37774 549 5 37775 37927
mp 1138 5258 37928
intro 37929
mp 37479 37756 37930
intro 37931
dne 37932
intro 37933
intro 37934
gen 37935
gen 37936
mp 36297 5258 37937
mp 37326 37938 5258
intro 37939
mp 37329 37477 37940
intro 37941
mp 37332 37454 37942
intro 37943
mp 37452 37453 37944
intro 37945
intro 37946
mp 37341 5258 5258
intro 37948
intro 37949
mp 37343 5258 37950
intro 37951
dne 37952
mp 37341 37947 37953
intro 37954
mp 37326 5258 5258
intro 37956
intro 37957
mp 37343 5258 37958
intro 37959
dne 37960
mp 37326 37955 37961
intro 37962
mp 37344 37963 5258
mp 37418 5258 37964
intro 37965
gen 37966
mp 37346 5258 37967
intro 37968
dne 37969
mp 37391 5258 37970
intro 37971
gen 37972
mp 37349 37364 37973
intro 37974
dne 37975
intro 37976
mp 709 5258 5258
intro 37978
intro 37979
mp 1501 5258 37980
intro 37981
dne 37982
mp 709 37977 37983
intro 37984
mp 1500 5258 5258
intro 37986
intro 37987
mp 1501 5258 37988
intro 37989
dne 37990
mp 1500 37985 37991
intro 37992
mp 1502 5258 5258
intro 37994
intro 37995
mp 1504 5258 37996
intro 37997
dne 37998
mp 1502 37993 37999
intro 38000
mp 1504 5258 28458
intro 38002
dne 38003
mp 763 38001 38004
intro 38005
mp 1505 38006 5258
mp 37338 5258 38007
intro 38008
gen 38009
mp 1507 5258 38010
intro 38011
dne 38012
mp 37311 5258 38013
intro 38014
gen 38015
mp 1510 5258 38016
intro 38017
dne 38018
intro 38019
gen 38020
gen 38021
mp 1544 37284 38022
intro 38023
= 51 756
imp 38025 89
all 38026
imp 38027 89
imp 38028 89
imp 754 38029
imp 38030 89
= 51 348
imp 38032 89
all 38033
imp 38034 89
imp 38035 89
imp 337 38036
imp 38037 89
= 51 1131
imp 38039 89
all 38040
imp 38041 89
imp 38042 89
imp 1130 38043
imp 38044 89
imp 38038 38045
imp 929 38046
all 38047
all 38048
imp 38031 89
imp 38049 38050
imp 38051 89
imp 38052 89
imp 38031 38053
imp 38054 89
imp 38055 89
all 38056
imp 38057 89
spec 1495 51 5258
s 27844
= 748 38060
imp 38061 89
all 38062
imp 38063 89
* 1 38060
+ 38065 51
= 51 38066
imp 38067 89
all 38068
imp 38069 89
imp 38070 89
imp 38064 38071
imp 38072 89
* 183 51
s 38074
= 7 38075
imp 38076 89
all 38077
imp 38078 89
* 1 38075
+ 38080 5
= 51 38081
imp 38082 89
all 38083
imp 38084 89
imp 38085 89
imp 38079 38086
imp 38087 89
* 772 51
s 38089
= 1126 38090
imp 38091 89
all 38092
imp 38093 89
* 1 38090
+ 38095 1124
= 51 38096
imp 38097 89
all 38098
imp 38099 89
imp 38100 89
imp 38094 38101
imp 38102 89
imp 38088 38103
imp 929 38104
all 38105
all 38106
imp 38073 89
imp 38107 38108
imp 38109 89
imp 38110 89
imp 38073 38111
imp 38112 89
spec 38056 51 5258
+ 747 0
= 38115 38060
spec 38062 0 5258
= 38115 1
+ 51 51
= 1 38060
= 38060 1
= 1 38119
= 38119 1
s 10941
= 38124 208
refl 38124
law 38126
subst 38125 10941 51 10943 38127
addS 51 0
law 38129
subst 38123 38124 747 38128 38130
refl 38119
law 38132
subst 38122 38119 747 38131 38133
= 38060 208
refl 38060
law 38136
subst 38135 27844 51 27845 38137
subst 38121 747 38119 38134 38138
subst 38120 38060 38119 38139 38137
+ 38119 0
add0 38119
law 38142
= 38115 7605
refl 38115
law 38145
subst 38144 747 38119 38134 38146
subst 38118 38141 38119 38143 38147
subst 38118 38119 38060 38140 38148
mp 38116 38117 38149
intro 38150
mp 38064 5258 38151
* 0 38060
+ 38153 51
= 51 38154
spec 38068 0 5258
= 1 38154
= 38154 1
= 38154 7598
= 38153 1
* 0 38119
spec 49 38119 5258
= 38153 48
refl 38153
law 38164
subst 38163 38060 38119 38139 38165
subst 38160 38161 0 38162 38166
refl 38154
law 38168
subst 38159 38153 0 38167 38169
subst 38158 27737 51 27738 38170
subst 38157 38154 51 38171 38169
mp 38155 38156 38172
intro 38173
mp 38070 38152 38174
intro 38175
mp 38073 5258 38176
spec 196 5 5258
imp 112 11498
imp 36898 38179
spec 36609 0 36610
spec 38180 5 38181
mp 929 38182 5258
mp 11569 38183 11574
mp 4924 38178 38184
intro 38185
dne 38186
intro 38187
intro 38188
gen 38189
gen 38190
mp 38107 5258 38191
mp 38073 38192 38176
intro 38193
mp 38110 38177 38194
intro 38195
mp 38113 38114 38196
intro 38197
mp 38058 38059 38198
intro 38199
mp 1497 38024 38200
intro 38201
mp 1385 5258 15922
spec 36609 1 36610
spec 11500 5 38204
mp 201 38205 5258
mp 219 38206 5258
mp 4924 38178 38207
intro 38208
dne 38209
intro 38210
mp 1477 38203 38211
intro 38212
intro 38213
gen 38214
gen 38215
mp 1483 38202 38216
intro 38217
= 0 1091
imp 38219 89
all 38220
imp 38221 89
imp 38222 89
imp 1090 38223
imp 38224 89
= 0 492
imp 38226 89
all 38227
imp 38228 89
imp 38229 89
imp 490 38230
imp 38231 89
= 3065 394
imp 38233 89
all 38234
imp 38235 89
imp 38236 1109
= 1111 720
imp 38238 89
all 38239
imp 38240 89
= 1116 1181
imp 3110 1252
imp 38243 89
imp 38244 89
imp 38242 38245
imp 38246 89
imp 38247 89
all 38248
imp 38249 89
imp 38250 89
all 38251
imp 38252 89
imp 38253 89
all 38254
imp 38255 89
imp 38256 89
all 38257
imp 38258 89
imp 38241 38259
imp 38260 89
imp 38237 38261
imp 38262 89
imp 1277 3150
all 38264
all 38265
imp 38266 1313
imp 38267 89
imp 38268 89
imp 763 38269
imp 38270 89
imp 38271 89
all 38272
imp 38273 89
imp 38274 89
all 38275
imp 38276 89
imp 38277 1326
imp 38278 89
imp 38279 89
imp 38263 38280
imp 38281 89
imp 38282 89
all 38283
imp 38284 89
imp 38285 89
all 38286
imp 38287 89
= 0 1348
imp 38289 89
all 38290
imp 38291 89
imp 38292 89
imp 1346 38293
imp 38294 89
imp 38295 89
imp 38288 38296
imp 38297 89
imp 38298 89
imp 38232 38299
imp 38300 89
imp 38301 89
all 38302
imp 38303 89
imp 38304 89
all 38305
imp 38306 89
imp 1102 38307
all 38308
imp 38309 89
imp 38225 38310
imp 38311 89
imp 38312 89
imp 38225 38313
imp 38314 89
imp 38315 89
all 38316
imp 38317 89
spec 1379 0 5258
* 51 0
s 38320
= 246 38321
imp 38322 89
all 38323
imp 38324 89
* 1 38321
+ 38326 0
= 0 38327
imp 38328 89
all 38329
imp 38330 89
imp 38331 89
imp 38325 38332
imp 38333 89
* 313 0
s 38335
= 184 38336
imp 38337 89
all 38338
imp 38339 89
* 1 38336
+ 38341 17
= 0 38342
imp 38343 89
all 38344
imp 38345 89
imp 38346 89
imp 38340 38347
imp 38348 89
* 1340 0
s 38350
= 1339 38351
imp 38352 89
all 38353
imp 38354 89
* 1 38351
+ 38356 18
= 0 38357
imp 38358 89
all 38359
imp 38360 89
imp 38361 89
imp 38355 38362
imp 38363 89
imp 38364 89
imp 2709 38365
imp 38366 89
imp 38367 89
imp 38349 38368
imp 38369 89
imp 38370 89
all 38371
imp 38372 89
imp 38373 89
all 38374
imp 38375 89
imp 1102 38376
all 38377
imp 38378 89
imp 38334 38379
imp 38380 89
imp 38381 89
imp 38334 38382
imp 38383 89
spec 38316 0 5258
spec 250 38320 5258
mp 38325 5258 38386
* 0 38321
+ 38388 0
= 0 38389
spec 38329 0 5258
= 1 38389
= 38389 1
+ 0 0
= 38389 7605
= 38388 1
* 0 51
spec 49 51 5258
= 38388 48
= 38321 208
mul0 51
law 38401
refl 38321
law 38403
subst 38400 38320 0 38402 38404
refl 38388
law 38406
subst 38399 38321 51 38405 38407
subst 38396 38397 0 38398 38408
refl 38389
law 38410
subst 38395 38388 0 38409 38411
subst 38393 38394 0 31682 38412
subst 38392 38389 0 38413 38411
mp 38390 38391 38414
intro 38415
mp 38331 38387 38416
intro 38417
mp 38334 5258 38418
spec 196 1 5258
imp 112 201
imp 929 38421
spec 11501 0 11502
spec 38422 1 38423
mp 1102 38424 5258
mp 112 38425 14015
mp 195 38420 38426
intro 38427
dne 38428
intro 38429
gen 38430
mp 38378 38419 38431
intro 38432
mp 38381 38419 38433
intro 38434
mp 38384 38385 38435
intro 38436
mp 38318 38319 38437
intro 38438
gen 38439
gen 38440
mp 1383 38218 38441
intro 38442
= 4175 5298
imp 38444 89
all 38445
imp 38446 89
imp 38447 89
all 38448
imp 38449 89
= 7003 5360
imp 38451 89
all 38452
imp 38453 89
imp 38454 89
all 38455
imp 38456 89
= 17417 9199
imp 38458 89
all 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
+ 720 5521
+ 542 5523
= 38465 38466
imp 38467 89
all 38468
imp 38469 89
imp 38470 89
all 38471
imp 38472 89
* 720 148
+ 549 38474
= 38475 9199
imp 38476 89
all 38477
imp 38478 89
spec 38471 150 5258
* 549 150
+ 542 38481
* 549 25
+ 142 38483
= 38482 38484
spec 38477 25 5258
= 38475 1
+ 7029 5273
+ 549 23099
+ 38489 16852
= 38490 1
+ 394 16403
+ 38492 5273
+ 542 15494
+ 38494 16852
= 38495 1
+ 7405 16403
+ 542 16852
+ 38498 15494
= 38499 1
+ 5360 16403
+ 7710 15494
= 38502 1
+ 16382 142
+ 16267 38504
* 720 150
+ 394 38506
= 1 38507
= 38507 1
+ 16267 16382
+ 142 38510
+ 824 26853
+ 394 38512
= 38513 1
+ 142 16382
+ 16267 38515
+ 394 26853
+ 824 38517
+ 824 1
= 38518 38519
spec 6765 16382 6766
refl 38516
law 38522
subst 38520 38515 38504 38521 38523
+ 394 38519
+ 824 1111
= 38525 38526
+ 542 8
+ 5 1618
= 38528 38529
all 38530
spec 34 142 5258
spec 38531 16267 38532
spec 38527 16382 38533
subst 38514 38516 38505 38524 38534
= 38507 1111
= 38506 1
* 549 42
* 720 13241
= 38539 1
+ 5275 16403
+ 5322 15494
= 38542 1
+ 16267 16403
+ 824 15494
= 38545 38519
* 1 720
= 5324 38547
spec 66 549 5258
spec 38548 17 38549
refl 38544
law 38551
subst 38546 16403 16382 38550 38552
+ 1 15494
= 38542 38554
spec 38548 1 38549
refl 38541
law 38557
subst 38555 5275 16267 38556 38558
subst 38543 38544 38510 38553 38559
* 968 8
+ 5521 5523
= 38561 38562
all 38563
spec 74 549 5258
spec 38564 1 38565
spec 35152 17 38566
subst 38540 38541 38510 38560 38567
= 38506 5324
spec 7636 1 7637
refl 38483
law 38571
subst 38569 25 42 38570 38572
subst 38537 38538 38510 38568 38573
refl 38484
law 38575
subst 38536 38483 38510 38574 38576
subst 38509 38511 38505 38535 38577
subst 38508 38484 38505 38578 38576
+ 16267 142
+ 38580 16382
+ 824 394
+ 38582 26853
= 38583 1
+ 38582 1
= 38585 38526
* 17 968
+ 38587 5
+ 38588 1
+ 38587 8
= 38589 38590
all 38591
spec 23 16267 5258
spec 38592 142 38593
spec 38586 16382 38594
subst 38584 38516 38505 38524 38595
+ 38580 16403
+ 38582 15494
= 38598 38585
refl 38597
law 38600
subst 38599 16403 16382 38550 38601
= 38502 38554
= 7710 1
+ 142 16267
spec 6765 16267 6766
= 7710 1111
refl 5360
law 38608
subst 38607 5275 16267 38556 38609
subst 38604 38605 38580 38606 38610
refl 38501
law 38612
subst 38603 5360 38580 38611 38613
subst 38503 38597 38581 38602 38614
subst 38503 38581 38505 38596 38615
subst 38503 38505 38484 38579 38616
= 38499 38554
refl 38497
law 38619
subst 38618 7405 5360 5258 38620
subst 38500 38501 38484 38617 38621
+ 16382 394
+ 769 38623
= 1 38499
+ 769 394
+ 38626 16382
* 17 720
+ 38628 542
+ 38629 26853
= 38630 1
+ 394 16382
+ 769 38632
+ 542 26853
+ 38628 38634
+ 38628 1
= 38635 38636
spec 33409 16382 33410
refl 38633
law 38639
subst 38637 38632 38623 38638 38640
+ 38629 1
+ 38628 1618
= 38642 38643
* 127 968
+ 38645 5
+ 38646 1
+ 38645 8
= 38647 38648
all 38649
spec 23 769 5258
spec 38650 394 38651
spec 38644 16382 38652
subst 38631 38633 38624 38641 38653
+ 38626 16403
+ 38629 15494
= 38656 38642
refl 38655
law 38658
subst 38657 16403 16382 38550 38659
= 38498 1
+ 394 769
spec 33409 769 33410
= 38498 1618
spec 38548 5 38549
refl 7405
law 38666
subst 38664 5273 769 38665 38667
subst 38661 38662 38626 38663 38668
subst 38618 7405 38626 38669 38620
subst 38500 38655 38627 38660 38670
subst 38500 38627 38624 38654 38671
subst 38625 38497 38624 38672 38620
+ 38623 769
+ 26853 542
+ 38675 38628
= 38676 1
+ 16382 38626
+ 26853 38636
+ 26853 1
+ 38628 38680
= 38679 38681
* 142 968
+ 38683 8
+ 38683 1
+ 5 38685
= 38684 38686
all 38687
spec 34 16382 5258
spec 38688 769 38689
spec 38682 394 38690
+ 16382 38662
+ 542 38628
+ 26853 38693
= 38694 38680
refl 38692
law 38696
subst 38695 38662 38626 38663 38697
+ 38675 1
+ 26853 1618
= 38699 38700
+ 38683 5
+ 38702 1
= 38703 38684
all 38704
spec 23 16382 5258
spec 38705 394 38706
spec 38701 769 38707
subst 38677 38692 38678 38698 38708
subst 38677 38678 38624 38691 38709
+ 38623 5273
+ 38675 16852
= 38712 38699
refl 38711
law 38714
subst 38713 5273 769 38665 38715
+ 1 16852
= 38495 38717
= 38494 1
= 38494 1618
refl 38492
law 38721
subst 38720 16403 16382 38550 38722
subst 38719 38632 38623 38638 38723
refl 38493
law 38725
subst 38718 38492 38623 38724 38726
subst 38496 38711 38674 38716 38727
subst 38496 38674 38624 38710 38728
subst 38496 38624 38497 38673 38729
subst 38496 38497 38484 38622 38730
= 38490 38717
refl 38488
law 38733
subst 38732 7029 38492 5258 38734
subst 38491 38493 38484 38731 38735
+ 6149 542
+ 769 38737
= 1 38490
+ 38737 769
+ 33682 549
+ 38741 38628
= 38742 1
+ 769 542
+ 6149 38744
+ 33682 38636
+ 38628 33684
= 38746 38747
* 394 968
+ 38749 8
+ 38749 1
+ 5 38751
= 38750 38752
all 38753
spec 34 6149 5258
spec 38754 769 38755
spec 38748 542 38756
+ 542 769
+ 6149 38758
+ 549 38628
+ 33682 38760
= 38761 33684
spec 18729 769 18730
refl 38759
law 38764
subst 38762 38758 38744 38763 38765
+ 38741 1
+ 33682 5452
= 38767 38768
+ 38749 5
+ 38770 1
= 38771 38750
all 38772
spec 23 6149 5258
spec 38773 542 38774
spec 38769 769 38775
subst 38743 38759 38745 38766 38776
subst 38743 38745 38738 38757 38777
+ 38737 5273
+ 38741 16852
= 38780 38767
refl 38779
law 38782
subst 38781 5273 769 38665 38783
= 38489 1
+ 542 6149
spec 18729 6149 18730
= 38489 5452
spec 38548 127 38549
refl 7029
law 38790
subst 38788 7028 6149 38789 38791
subst 38785 38786 38737 38787 38792
subst 38732 7029 38737 38793 38734
subst 38491 38779 38740 38784 38794
subst 38491 38740 38738 38778 38795
subst 38739 38488 38738 38796 38734
+ 769 6149
+ 542 38798
+ 38628 33682
+ 549 38800
= 38801 1
+ 769 38786
+ 549 33682
+ 38628 38804
= 38805 38636
refl 38803
law 38807
subst 38806 38786 38737 38787 38808
+ 549 38636
+ 38628 5452
= 38810 38811
spec 33395 769 33396
spec 38812 6149 38813
subst 38802 38803 38738 38809 38814
= 38475 5452
= 38474 1
* 549 13241
* 720 4158
= 38819 1
+ 5273 7028
+ 16852 23099
= 38822 1
+ 769 7028
+ 38628 23099
= 38825 38636
refl 38824
law 38827
subst 38826 7028 6149 38789 38828
+ 1 23099
= 38822 38830
refl 38821
law 38832
subst 38831 5273 769 38665 38833
subst 38823 38824 38798 38829 38834
* 720 25
+ 16852 5324
= 38836 38837
spec 38564 5 38565
spec 38838 127 38839
subst 38820 38821 38798 38835 38840
= 38474 5324
refl 38481
law 38843
subst 38842 150 13241 13294 38844
subst 38817 38818 38798 38841 38845
refl 38482
law 38847
subst 38816 38481 38798 38846 38848
subst 38487 38799 38738 38815 38849
subst 38487 38738 38488 38797 38850
subst 38487 38488 38484 38736 38851
mp 38485 38486 38852
intro 38853
mp 38479 38480 38854
intro 38855
mp 38473 5258 38856
intro 38857
gen 38858
mp 16216 5258 38859
intro 38860
dne 38861
mp 38464 5258 38862
intro 38863
gen 38864
mp 16219 5258 38865
intro 38866
dne 38867
mp 38457 5258 38868
intro 38869
gen 38870
mp 1060 5258 38871
intro 38872
dne 38873
mp 38450 5258 38874
intro 38875
gen 38876
mp 1063 5258 38877
intro 38878
dne 38879
intro 38880
intro 38881
gen 38882
gen 38883
gen 38884
gen 38885
mp 1086 38443 38886
intro 38887
imp 819 89
all 38889
imp 38890 89
imp 1051 38891
all 38892
imp 3236 89
all 38894
imp 38895 89
ind 1051
spec 38894 51 5258
spec 960 1 5258
mp 960 38898 38899
intro 38900
mp 38896 38897 38901
imp 3564 89
all 38903
imp 38904 89
spec 38903 5936 5258
mp 1044 38906 6181
intro 38907
mp 38905 5258 38908
intro 38909
gen 38910
mp 1050 5258 38911
intro 38912
dne 38913
intro 38914
gen 38915
mp 38893 38902 38916
gen 38917
mp 1053 38888 38918
intro 38919
s 6463
+ 38921 1
= 38922 3786
imp 38923 89
all 38924
imp 38925 89
+ 3791 6463
= 17 38927
imp 38928 89
all 38929
imp 38930 89
imp 38931 89
imp 38926 38932
imp 38933 89
imp 38934 89
imp 26734 38935
imp 38936 89
imp 38937 89
imp 763 38938
imp 38939 89
imp 38940 89
all 38941
imp 38942 89
imp 38943 89
all 38944
imp 38945 89
imp 38934 37342
imp 38947 89
imp 38948 89
all 38949
imp 38950 89
imp 38951 89
all 38952
spec 37361 4574 37363
s 6721
+ 38955 1
= 38956 7793
imp 38957 89
all 38958
imp 38959 89
+ 7798 6721
= 17 38961
imp 38962 89
all 38963
imp 38964 89
imp 38965 89
imp 38960 38966
imp 38967 89
imp 38968 89
imp 26763 38969
imp 38970 89
imp 38971 89
imp 763 38972
imp 38973 89
imp 38974 89
all 38975
imp 38976 89
imp 38977 89
all 38978
imp 38979 89
* 549 968
s 38981
+ 38982 1
= 38983 3689
imp 38984 89
all 38985
imp 38986 89
+ 3694 38981
= 17 38988
imp 38989 89
all 38990
imp 38991 89
imp 38992 89
imp 38987 38993
imp 38994 89
imp 38995 89
imp 3687 38996
imp 38997 89
imp 38998 89
imp 763 38999
imp 39000 89
imp 39001 89
all 39002
imp 39003 89
imp 39004 89
all 39005
imp 39006 89
= 394 2676
imp 39008 89
all 39009
imp 39010 89
imp 39011 89
imp 2675 39012
imp 39013 89
imp 36457 39014
imp 18620 39015
all 39016
all 39017
= 127 38961
imp 39019 89
all 39020
imp 39021 89
imp 39022 89
imp 38960 39023
imp 39024 89
imp 39025 89
imp 39018 39026
imp 39027 89
imp 39028 89
imp 37425 39029
imp 39030 89
imp 39031 89
all 39032
imp 39033 89
spec 39005 5 5258
spec 39032 1 5258
= 4031 37481
imp 39037 89
all 39038
imp 39039 89
+ 37486 4029
= 542 39041
imp 39042 89
all 39043
imp 39044 89
imp 39045 89
imp 39040 39046
imp 39047 89
spec 37528 38547 37532
mp 37498 39049 37541
= 2671 28667
imp 39051 89
all 39052
imp 39053 89
+ 28672 2669
= 549 39055
imp 39056 89
all 39057
imp 39058 89
imp 39059 89
imp 39054 39060
imp 39061 89
imp 28858 39062
imp 11821 39063
= 3137 37558
imp 39065 89
all 39066
imp 39067 89
+ 37563 3135
= 720 39069
imp 39070 89
all 39071
imp 39072 89
imp 39073 89
imp 39068 39074
imp 39075 89
imp 729 39076
imp 1392 39077
all 39078
spec 39079 5 5258
spec 39064 1 39080
mp 1213 39081 5258
mp 29406 39082 37736
mp 39048 39050 39083
intro 39084
mp 1213 39085 37753
mp 4043 5258 39086
intro 39087
* 17 1388
s 39089
+ 39090 1
= 39091 37761
imp 39092 89
all 39093
imp 39094 89
+ 37766 39089
= 394 39096
imp 39097 89
all 39098
imp 39099 89
imp 39100 89
imp 39095 39101
imp 39102 89
= 2671 37778
imp 39104 89
all 39105
imp 39106 89
+ 37783 2669
= 394 39108
imp 39109 89
all 39110
imp 39111 89
imp 39112 89
imp 39107 39113
imp 39114 89
subst 39115 542 1 37926 5258
subst 39103 549 5 37775 39116
mp 4043 5258 39117
intro 39118
mp 37479 39088 39119
intro 39120
dne 39121
intro 39122
intro 39123
gen 39124
gen 39125
mp 26734 5258 39126
mp 38934 39127 5258
intro 39128
mp 38937 37477 39129
intro 39130
mp 38940 39036 39131
intro 39132
mp 39034 39035 39133
intro 39134
intro 39135
mp 38947 5258 37950
intro 39137
dne 39138
mp 37341 39136 39139
intro 39140
mp 38934 5258 5258
intro 39142
intro 39143
mp 38947 5258 39144
intro 39145
dne 39146
mp 38934 39141 39147
intro 39148
mp 38948 39149 5258
mp 39007 5258 39150
intro 39151
gen 39152
mp 38950 5258 39153
intro 39154
dne 39155
mp 38980 5258 39156
intro 39157
gen 39158
mp 38953 38954 39159
intro 39160
dne 39161
intro 39162
mp 1007 5258 37980
intro 39164
dne 39165
mp 709 39163 39166
intro 39167
mp 1005 5258 5258
intro 39169
intro 39170
mp 1007 5258 39171
intro 39172
dne 39173
mp 1005 39168 39174
intro 39175
mp 1008 5258 5258
intro 39177
intro 39178
mp 1010 5258 39179
intro 39180
dne 39181
mp 1008 39176 39182
intro 39183
mp 1010 5258 28458
intro 39185
dne 39186
mp 763 39184 39187
intro 39188
mp 1011 39189 5258
mp 38946 5258 39190
intro 39191
gen 39192
mp 1013 5258 39193
intro 39194
dne 39195
mp 26731 5258 39196
intro 39197
gen 39198
mp 1016 5258 39199
intro 39200
dne 39201
intro 39202
gen 39203
gen 39204
gen 39205
mp 1048 38920 39206
intro 39207
= 7 28705
imp 39209 89
all 39210
imp 39211 89
+ 28710 5
= 720 39213
imp 39214 89
all 39215
imp 39216 89
imp 39217 89
imp 39212 39218
imp 39219 89
imp 39220 89
all 39221
imp 977 89
all 39223
imp 39224 89
= 1388 348
imp 39226 89
all 39227
imp 39228 89
imp 39229 89
imp 337 39230
imp 39231 89
imp 39232 89
all 39233
imp 39234 89
all 39235
spec 365 542 5258
spec 39236 394 39237
spec 39225 5 39238
* 591 720
s 39240
= 7 39241
imp 39242 89
all 39243
imp 39244 89
* 1 39241
+ 39246 5
= 968 39247
imp 39248 89
all 39249
imp 39250 89
imp 39251 89
imp 39245 39252
imp 39253 89
* 591 542
s 39255
= 184 39256
imp 39257 89
all 39258
imp 39259 89
* 1 39256
+ 39261 17
= 549 39262
imp 39263 89
all 39264
imp 39265 89
imp 39266 89
imp 39260 39267
imp 39268 89
= 7 39256
imp 39270 89
all 39271
imp 39272 89
+ 39261 5
= 549 39274
imp 39275 89
all 39276
imp 39277 89
imp 39278 89
imp 39273 39279
imp 39280 89
imp 39281 119
imp 39269 39282
* 593 549
s 39284
= 184 39285
imp 39286 89
all 39287
imp 39288 89
* 1 39285
+ 39290 17
= 720 39291
imp 39292 89
all 39293
imp 39294 89
imp 39295 89
imp 39289 39296
imp 39297 89
= 7 39285
imp 39299 89
all 39300
imp 39301 89
+ 39290 5
= 720 39303
imp 39304 89
all 39305
imp 39306 89
imp 39307 89
imp 39302 39308
imp 39309 89
imp 39310 119
imp 39298 39311
all 39312
* 313 720
s 39314
= 184 39315
imp 39316 89
all 39317
imp 39318 89
* 1 39315
+ 39320 17
= 968 39321
imp 39322 89
all 39323
imp 39324 89
imp 39325 89
imp 39319 39326
imp 39327 89
= 7 39315
imp 39329 89
all 39330
imp 39331 89
+ 39320 5
= 968 39333
imp 39334 89
all 39335
imp 39336 89
imp 39337 89
imp 39332 39338
imp 39339 89
imp 39340 119
imp 39328 39341
all 39342
all 39343
= 1388 492
imp 39345 89
all 39346
imp 39347 89
imp 39348 89
imp 490 39349
imp 39350 89
= 1388 647
imp 39352 89
all 39353
imp 39354 89
imp 39355 89
imp 646 39356
imp 39357 89
imp 39358 119
imp 39351 39359
all 39360
all 39361
all 39362
spec 660 394 5258
spec 39363 142 39364
spec 39344 17 39365
spec 39313 1 39366
spec 39283 5 39367
imp 39254 39281
imp 2033 39369
imp 713 37604
all 39371
spec 39372 17 5258
spec 39370 1 39373
mp 2367 39374 5258
mp 39220 39375 5258
mp 36569 39368 39376
mp 29993 39377 5258
subst 39254 1 5 39378 5258
mp 28718 5258 39379
intro 39380
gen 39381
mp 39222 39239 39382
intro 39383
dne 39384
intro 39385
intro 39386
intro 39387
gen 39388
gen 39389
gen 39390
gen 39391
gen 39392
gen 39393
gen 39394
mp 1002 39208 39395
intro 39396
s 12190
+ 39398 1
= 39399 774
imp 39400 89
all 39401
imp 39402 89
+ 779 12190
= 51 39404
imp 39405 89
all 39406
imp 39407 89
imp 39408 89
imp 39403 39409
imp 39410 89
imp 38038 39411
imp 929 39412
all 39413
all 39414
imp 39415 38050
imp 39416 89
imp 39417 89
imp 38031 39418
imp 39419 89
imp 39420 89
all 39421
imp 39422 89
spec 958 51 5258
s 3565
+ 39425 1
= 39426 38090
imp 39427 89
all 39428
imp 39429 89
+ 38095 3565
= 51 39431
imp 39432 89
all 39433
imp 39434 89
imp 39435 89
imp 39430 39436
imp 39437 89
imp 38088 39438
imp 929 39439
all 39440
all 39441
imp 39442 38108
imp 39443 89
imp 39444 89
imp 38073 39445
imp 39446 89
spec 39421 51 5258
mp 39442 5258 38191
mp 38073 39449 38176
intro 39450
mp 39444 38177 39451
intro 39452
mp 39447 39448 39453
intro 39454
mp 39423 39424 39455
intro 39456
gen 39457
mp 961 39397 39458
intro 39459
= 17287 15173
imp 39461 89
all 39462
imp 39463 89
spec 921 0 5258
+ 1 882
= 39466 39466
spec 39462 0 5258
refl 39466
law 39469
mp 39467 39468 39470
intro 39471
mp 39464 39465 39472
intro 39473
gen 39474
gen 39475
mp 925 39460 39476
intro 39477
imp 823 897
all 39479
all 39480
imp 39481 858
imp 39482 89
imp 39483 89
imp 763 39484
imp 39485 89
imp 39486 89
all 39487
imp 39488 89
imp 39489 89
all 39490
imp 39491 89
* 1 0
= 5 39493
imp 39494 89
imp 39492 39495
imp 39496 89
imp 39497 89
all 39498
imp 3537 897
all 39500
all 39501
imp 39502 3553
imp 39503 89
imp 39504 89
imp 763 39505
imp 39506 89
imp 39507 89
all 39508
imp 39509 89
imp 39510 89
all 39511
imp 39512 89
imp 1213 897
all 39514
all 39515
imp 39516 1232
imp 39517 89
imp 39518 89
imp 763 39519
imp 39520 89
imp 39521 89
all 39522
imp 39523 89
imp 39524 89
all 39525
imp 39526 89
imp 39527 39495
imp 39528 89
imp 39529 89
all 39530
imp 39531 89
imp 39513 39532
imp 39499 89
imp 911 39534
all 39535
spec 880 0 5258
spec 39536 5 39537
spec 39533 1 39538
mp 911 39539 5258
mul0 1
law 39541
subst 4449 39493 0 39542 5258
intro 39543
mp 39494 5258 5258
intro 39545
intro 39546
mp 39496 5258 39547
intro 39548
dne 39549
mp 39494 39544 39550
intro 39551
mp 39492 5258 5258
intro 39553
intro 39554
mp 39496 5258 39555
intro 39556
dne 39557
mp 39492 39552 39558
intro 39559
mp 39497 39560 5258
mp 1109 5258 39561
intro 39562
gen 39563
mp 39499 39540 39564
intro 39565
dne 39566
intro 39567
gen 39568
gen 39569
mp 914 39478 39570
intro 39571
imp 28260 89
= 127 7046
imp 39574 89
imp 2698 39575
imp 39576 89
imp 39577 89
all 39578
imp 39579 89
= 142 7069
imp 39581 89
imp 3177 39582
imp 39583 89
imp 39584 89
all 39585
imp 39586 89
spec 39585 1 5258
= 542 4036
imp 39589 89
all 39590
imp 39591 89
imp 39592 89
imp 4035 39593
imp 39594 89
imp 36486 39595
imp 1213 39596
all 39597
all 39598
imp 39599 36510
imp 39600 89
imp 39601 89
imp 36479 39602
imp 39603 89
imp 39604 89
all 39605
imp 39606 89
spec 2696 17 5258
= 826 36533
imp 39609 89
all 39610
imp 39611 89
+ 36538 824
= 394 39613
imp 39614 89
all 39615
imp 39616 89
imp 39617 89
imp 39612 39618
imp 39619 89
imp 992 39620
imp 823 39621
all 39622
all 39623
imp 39624 36449
imp 39625 89
imp 39626 89
imp 36531 39627
imp 39628 89
spec 39605 5 5258
= 4031 29995
imp 39631 89
all 39632
imp 39633 89
+ 30000 4029
= 542 39635
imp 39636 89
all 39637
imp 39638 89
imp 39639 89
imp 39634 39640
imp 39641 89
imp 36569 39642
imp 27364 39643
= 2671 36586
imp 39645 89
all 39646
imp 39647 89
+ 36591 2669
= 549 39649
imp 39650 89
all 39651
imp 39652 89
imp 39653 89
imp 39648 39654
imp 39655 89
imp 558 39656
imp 18620 39657
all 39658
spec 39659 5 5258
spec 39644 1 39660
mp 3537 39661 36614
mp 992 39662 5258
intro 39663
intro 39664
gen 39665
gen 39666
mp 39624 5258 39667
mp 36448 39668 5258
intro 39669
mp 39626 36557 39670
intro 39671
mp 39629 39630 39672
intro 39673
mp 39607 39608 39674
intro 39675
mp 2698 5258 39676
= 3209 36633
imp 39678 89
all 39679
imp 39680 89
+ 36638 3207
= 127 39682
imp 39683 89
all 39684
imp 39685 89
imp 39686 89
imp 39681 39687
imp 39688 89
spec 36672 7046 36714
mp 36658 39690 5258
= 771 28510
imp 39692 89
all 39693
imp 39694 89
+ 28515 769
= 142 39696
imp 39697 89
all 39698
imp 39699 89
imp 39700 89
imp 39695 39701
imp 39702 89
imp 36732 39703
imp 18769 39704
imp 3537 39621
all 39706
spec 39707 142 5258
spec 39705 1 39708
mp 36720 39709 36752
mp 36448 39710 5258
mp 39689 39691 39711
mp 39574 39677 39712
intro 39713
mp 39577 39588 39714
intro 39715
mp 39587 5258 39716
intro 39717
gen 39718
mp 36450 36464 39719
intro 39720
dne 39721
intro 39722
mp 809 5258 28945
intro 39724
dne 39725
mp 807 39723 39726
intro 39727
mp 791 5258 5258
intro 39729
intro 39730
mp 809 5258 39731
intro 39732
dne 39733
mp 791 39728 39734
intro 39735
mp 810 5258 5258
intro 39737
intro 39738
mp 812 5258 39739
intro 39740
dne 39741
mp 810 39736 39742
intro 39743
mp 812 5258 28458
intro 39745
dne 39746
mp 763 39744 39747
intro 39748
mp 813 39749 5258
mp 39580 5258 39750
intro 39751
gen 39752
mp 815 5258 39753
intro 39754
dne 39755
mp 39573 5258 39756
intro 39757
gen 39758
mp 818 5258 39759
intro 39760
dne 39761
intro 39762
gen 39763
gen 39764
gen 39765
mp 881 39572 39766
intro 39767
imp 393 298
imp 259 39769
all 39770
+ 5595 1
= 39772 5
imp 39773 89
all 39774
imp 39775 89
imp 39776 89
imp 39771 39777
imp 39778 89
imp 39779 89
imp 259 39780
imp 39781 89
imp 39782 89
all 39783
+ 2227 1
= 39785 5
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
imp 301 39790
imp 39791 89
imp 39792 89
imp 259 39793
imp 39794 89
imp 39795 89
all 39796
imp 39797 89
spec 311 128 5258
spec 39798 5 39799
imp 977 355
imp 823 39801
all 39802
all 39803
imp 39804 89
imp 1899 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
imp 39810 89
all 39811
imp 39812 89
imp 729 680
imp 713 39814
all 39815
all 39816
imp 39817 89
all 39818
imp 6363 298
imp 259 39820
all 39821
imp 977 680
imp 823 39823
all 39824
all 39825
imp 39826 89
all 39827
imp 39828 89
imp 11870 39829
imp 39822 39830
imp 259 39831
imp 37603 680
imp 541 39833
all 39834
all 39835
imp 39836 89
all 39837
imp 39838 89
imp 37068 39839
imp 301 39840
imp 259 39841
all 39842
= 1181 551
imp 39844 89
all 39845
imp 39846 89
imp 39847 89
imp 548 39848
imp 39849 89
imp 39850 680
imp 541 39851
all 39852
all 39853
imp 39854 89
all 39855
imp 39856 89
imp 28755 39857
imp 301 39858
imp 259 39859
all 39860
all 39861
spec 693 142 5258
spec 39862 127 39863
spec 39843 17 39864
spec 39832 1 39865
mp 259 39866 5258
mp 39771 39867 5258
= 1111 5595
imp 39869 89
all 39870
imp 39871 89
= 1618 2227
imp 39873 89
all 39874
imp 39875 89
imp 39789 11870
imp 39876 39877
imp 123 37068
imp 11731 39879
all 39880
spec 140 142 5258
spec 39881 6527 39882
spec 39878 1 39883
= 6527 6527
spec 39870 5 5258
refl 6527
law 39887
mp 39885 39886 39888
intro 39889
mp 39872 39884 39890
mp 39776 39891 5258
mp 6358 39868 39892
imp 37603 355
imp 1213 39894
all 39895
all 39896
imp 39897 89
imp 13021 39898
imp 39899 89
imp 39900 89
all 39901
imp 39902 89
imp 39903 89
all 39904
imp 39905 89
= 592 37242
imp 39907 89
all 39908
imp 39909 89
* 1 37242
+ 39911 142
= 5 39912
imp 39913 89
all 39914
imp 39915 89
imp 39916 89
imp 39910 39917
imp 39918 89
= 142 29399
imp 39920 89
all 39921
imp 39922 89
imp 39923 89
imp 29397 39924
imp 39925 89
= 127 29399
imp 39927 89
all 39928
imp 39929 89
imp 39930 89
imp 29397 39931
imp 39932 89
imp 39926 39933
imp 823 39934
all 39935
all 39936
imp 39937 89
imp 39919 39938
imp 39939 89
imp 39940 89
all 39941
imp 6363 446
imp 259 39943
all 39944
imp 15663 527
imp 259 39946
all 39947
* 764 142
s 39949
= 184 39950
imp 39951 89
all 39952
imp 39953 89
* 1 39950
+ 39955 17
= 5 39956
imp 39957 89
all 39958
imp 39959 89
imp 39960 89
imp 39954 39961
imp 39962 89
= 394 551
imp 39964 89
all 39965
imp 39966 89
imp 39967 89
imp 548 39968
imp 39969 89
imp 39970 565
imp 1213 39971
all 39972
all 39973
imp 39974 89
imp 39963 39975
imp 39976 89
imp 39977 89
all 39978
imp 39979 89
imp 294 39980
imp 39948 39981
imp 523 39982
imp 294 398
imp 259 39984
all 39985
= 5 29986
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
imp 29984 39991
imp 39992 89
= 542 722
imp 39994 89
all 39995
imp 39996 89
imp 39997 89
imp 719 39998
imp 39999 89
= 127 722
imp 40001 89
all 40002
imp 40003 89
imp 40004 89
imp 719 40005
imp 40006 89
imp 40000 40007
imp 541 40008
all 40009
all 40010
imp 40011 89
imp 39993 40012
imp 40013 89
imp 40014 89
all 40015
imp 40016 89
imp 393 40017
imp 39986 40018
imp 389 40019
all 40020
spec 581 1 5258
spec 580 5 40022
spec 40021 127 40023
spec 39983 17 40024
mp 255 40025 5258
mp 39945 40026 5258
= 39785 17
imp 40028 89
all 40029
imp 40030 89
= 128 2227
imp 40032 89
all 40033
imp 40034 89
= 143 31119
imp 40036 89
all 40037
imp 40038 89
+ 31119 1
= 40040 5
imp 40041 89
all 40042
imp 40043 89
imp 40044 665
imp 40039 40045
spec 14003 5595 14004
spec 40046 5 40047
= 17462 5595
spec 40033 394 5258
spec 7636 394 7637
mp 40049 40050 40051
intro 40052
mp 40035 40048 40053
mp 40031 40054 5258
mp 132 40027 40055
= 3580 1299
imp 40057 89
all 40058
imp 40059 89
+ 1304 542
= 17 40061
imp 40062 89
all 40063
imp 40064 89
imp 40065 89
imp 40060 40066
imp 40067 89
imp 37626 355
imp 1277 40069
all 40070
all 40071
imp 40072 89
imp 40068 40073
imp 40074 89
imp 40075 89
all 40076
imp 40077 89
imp 40078 89
all 40079
imp 40080 89
spec 40079 1 5258
imp 977 39933
imp 823 40083
all 40084
all 40085
imp 40086 89
imp 39919 40087
imp 40088 89
spec 39901 17 5258
mp 39919 5258 5258
= 394 28851
imp 40092 89
all 40093
imp 40094 89
imp 40095 89
imp 28850 40096
imp 40097 89
= 142 28851
imp 40099 89
all 40100
imp 40101 89
imp 40102 89
imp 28850 40103
imp 40104 89
imp 40098 40105
imp 11777 40106
= 394 722
imp 40108 89
all 40109
imp 40110 89
imp 40111 89
imp 719 40112
imp 40113 89
imp 40000 40114
imp 1277 40115
all 40116
spec 40117 5 5258
spec 40107 1 40118
mp 823 40119 5258
* 313 968
s 40121
= 7 40122
imp 40123 89
all 40124
imp 40125 89
* 1 40122
+ 40127 5
= 1388 40128
imp 40129 89
all 40130
imp 40131 89
imp 40132 89
imp 40126 40133
imp 40134 89
imp 40135 40098
imp 11777 40136
imp 37626 40000
imp 1277 40138
all 40139
spec 40140 5 5258
spec 40137 1 40141
mp 823 40142 5258
mp 977 40143 5258
mp 39926 40120 40144
intro 40145
intro 40146
gen 40147
gen 40148
mp 40086 40091 40149
intro 40150
mp 40089 40090 40151
intro 40152
mp 39903 40082 40153
intro 40154
intro 40155
mp 39937 5258 5258
intro 40157
intro 40158
mp 39939 5258 40159
intro 40160
dne 40161
mp 39937 40156 40162
intro 40163
intro 40091
intro 40165
mp 39939 5258 40166
intro 40167
dne 40168
mp 39919 40164 40169
intro 40170
mp 39940 40171 5258
mp 40081 5258 40172
intro 40173
gen 40174
mp 39942 40056 40175
intro 40176
dne 40177
mp 39906 5258 40178
intro 40179
gen 40180
mp 39819 39893 40181
intro 40182
dne 40183
intro 40184
mp 39776 5258 5258
intro 40186
intro 40187
mp 39778 5258 40188
intro 40189
dne 40190
mp 39776 40185 40191
intro 40192
mp 39771 5258 5258
intro 40194
intro 40195
mp 39778 5258 40196
intro 40197
dne 40198
mp 39771 40193 40199
intro 40200
mp 39779 5258 5258
intro 40202
intro 40203
mp 39781 5258 40204
intro 40205
dne 40206
mp 39779 40201 40207
intro 40208
mp 259 5258 5258
intro 40210
intro 40211
mp 39781 5258 40212
intro 40213
dne 40214
mp 259 40209 40215
intro 40216
mp 39782 40217 5258
mp 39813 5258 40218
intro 40219
gen 40220
mp 39784 39800 40221
intro 40222
dne 40223
gen 40224
gen 40225
gen 40226
gen 40227
mp 746 39768 40228
intro 40229
imp 729 39933
imp 4492 40231
all 40232
all 40233
imp 40234 89
all 40235
imp 40236 89
imp 294 40237
all 40238
spec 40238 5 5258
mp 4929 40240 11622
intro 40241
= 184 591
imp 40243 89
all 40244
imp 40245 89
imp 40246 40231
all 40247
all 40248
imp 40249 89
all 40250
imp 40251 89
imp 453 40252
imp 40238 40253
all 40254
imp 929 681
all 40256
all 40257
imp 40258 89
all 40259
imp 40260 89
imp 11569 40261
ind 40238
= 0 348
imp 40264 89
all 40265
imp 40266 89
imp 40267 89
imp 337 40268
imp 40269 89
imp 29406 40270
imp 929 40271
all 40272
all 40273
spec 40259 0 5258
mp 40274 40275 38191
intro 40276
intro 40277
mp 40262 40263 40278
mp 294 5258 5258
imp 977 565
imp 7261 40281
all 40282
all 40283
imp 40284 89
all 40285
imp 40286 89
imp 28858 89
all 40288
imp 729 89
all 40290
imp 40291 89
= 968 348
imp 40293 89
all 40294
imp 40295 89
imp 40296 89
imp 337 40297
imp 40298 89
imp 40299 89
all 40300
imp 40301 89
all 40302
spec 365 394 5258
spec 40303 142 40304
spec 40292 5 40305
imp 37603 40007
imp 768 40307
all 40308
all 40309
imp 40310 89
all 40311
imp 40312 89
= 5 29621
imp 40314 89
all 40315
imp 40316 89
imp 40317 89
imp 29619 40318
imp 40319 89
imp 40114 40007
imp 713 40321
all 40322
all 40323
imp 40324 89
imp 40320 40325
imp 40326 89
imp 40327 89
all 40328
imp 6363 4559
imp 259 40330
all 40331
= 5 29688
imp 40333 89
all 40334
imp 40335 89
imp 40336 89
imp 29686 40337
imp 40338 89
= 542 970
imp 40340 89
all 40341
imp 40342 89
imp 40343 89
imp 967 40344
imp 40345 89
= 127 970
imp 40347 89
all 40348
imp 40349 89
imp 40350 89
imp 967 40351
imp 40352 89
imp 40346 40353
imp 823 40354
all 40355
all 40356
imp 40357 89
imp 40339 40358
imp 40359 89
imp 40360 89
all 40361
imp 40362 89
imp 6363 40363
imp 40332 40364
imp 5212 40365
imp 294 5390
imp 259 40367
all 40368
= 5 28711
imp 40370 89
all 40371
imp 40372 89
imp 40373 89
imp 28709 40374
imp 40375 89
= 549 37596
imp 40377 89
all 40378
imp 40379 89
imp 40380 89
imp 37594 40381
imp 40382 89
= 127 37596
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
imp 37594 40388
imp 40389 89
imp 40383 40390
imp 541 40391
all 40392
all 40393
imp 40394 89
imp 40376 40395
imp 40396 89
imp 40397 89
all 40398
imp 40399 89
imp 15663 40400
imp 40369 40401
imp 5404 40402
all 40403
= 720 551
imp 40405 89
all 40406
imp 40407 89
imp 40408 89
imp 548 40409
imp 40410 89
imp 40411 565
imp 541 40412
all 40413
all 40414
imp 40415 89
imp 537 40416
imp 40417 89
imp 40418 89
all 40419
imp 40420 89
imp 294 40421
imp 530 40422
imp 523 40423
all 40424
all 40425
spec 581 5 5258
spec 40426 127 40427
spec 40404 17 40428
spec 40366 1 40429
mp 389 40430 5258
= 8 549
imp 40432 89
all 40433
imp 40434 89
imp 40435 4559
imp 259 40436
spec 40437 1 5258
mp 259 40438 5258
imp 6358 123
imp 14818 40440
spec 140 1 5258
spec 139 127 40442
spec 40441 394 40443
mp 393 40444 5258
mp 3982 40445 5258
mp 15663 40439 40446
intro 40447
intro 40448
gen 40449
mp 401 40431 40450
= 5452 142
imp 40452 89
all 40453
imp 40454 89
imp 28755 123
imp 11354 40456
spec 139 542 40442
spec 40457 127 40458
imp 29837 29971
= 8 968
imp 40461 89
all 40462
imp 40463 89
imp 977 40464
all 40465
= 8 1388
imp 40467 89
all 40468
imp 40469 89
imp 39232 40470
all 40471
all 40472
spec 586 542 5258
spec 40473 394 40474
spec 40466 17 40475
spec 40460 1 40476
mp 28858 40477 5258
mp 40435 40459 40478
mp 40455 40479 5258
mp 393 40451 40480
imp 37626 40353
imp 3537 40482
all 40483
all 40484
imp 40485 89
all 40486
imp 40487 89
spec 40486 1 5258
= 5 394
imp 40490 89
= 542 39333
imp 40492 89
all 40493
imp 40494 89
imp 40495 89
imp 39332 40496
imp 40497 89
= 142 39333
imp 40499 89
all 40500
imp 40501 89
imp 40502 89
imp 39332 40503
imp 40504 89
imp 40498 40505
imp 11727 40506
= 394 37596
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
imp 37594 40512
imp 40513 89
imp 40383 40514
imp 1213 40515
all 40516
spec 40517 5 5258
spec 40507 1 40518
mp 713 40519 5258
* 313 1388
s 40521
= 7 40522
imp 40523 89
all 40524
imp 40525 89
* 1 40522
+ 40527 5
= 1181 40528
imp 40529 89
all 40530
imp 40531 89
imp 40532 89
imp 40526 40533
imp 40534 89
imp 40535 40498
imp 11727 40536
imp 37650 40383
imp 1213 40538
all 40539
spec 40540 5 5258
spec 40537 1 40541
mp 713 40542 5258
mp 37603 40543 5258
mp 40114 40520 40544
intro 40545
spec 37741 394 37742
spec 37748 394 37749
mp 768 40548 5258
mp 14823 40547 40549
mp 40491 40550 5258
mp 713 40546 40551
mp 40007 5258 40552
intro 40553
* 6 720
s 40555
= 184 40556
imp 40557 89
all 40558
imp 40559 89
* 1 40556
+ 40561 17
= 142 40562
imp 40563 89
all 40564
imp 40565 89
imp 40566 89
imp 40560 40567
imp 40568 89
subst 4283 5 394 5258 5799
* 764 968
s 40571
= 7 40572
imp 40573 89
all 40574
imp 40575 89
* 1 40572
+ 40577 5
= 1388 40578
imp 40579 89
all 40580
imp 40581 89
imp 40582 89
imp 40576 40583
imp 40584 89
* 1297 720
s 40586
= 7 40587
imp 40588 89
all 40589
imp 40590 89
* 1 40587
+ 40592 5
= 142 40593
imp 40594 89
all 40595
imp 40596 89
imp 40597 89
imp 40591 40598
imp 40599 89
= 592 40572
imp 40601 89
all 40602
imp 40603 89
+ 40577 142
= 1388 40605
imp 40606 89
all 40607
imp 40608 89
imp 40609 89
imp 40604 40610
imp 40611 89
* 1297 1388
s 40613
= 1143 40614
imp 40615 89
all 40616
imp 40617 89
* 1 40614
+ 40619 394
= 1181 40620
imp 40621 89
all 40622
imp 40623 89
imp 40624 89
imp 40618 40625
imp 40626 89
= 7 40614
imp 40628 89
all 40629
imp 40630 89
+ 40619 5
= 1181 40632
imp 40633 89
all 40634
imp 40635 89
imp 40636 89
imp 40631 40637
imp 40638 89
imp 40639 10016
imp 40627 40640
* 1396 1181
s 40642
= 184 40643
imp 40644 89
all 40645
imp 40646 89
* 1 40643
+ 40648 17
= 1117 40649
imp 40650 89
all 40651
imp 40652 89
imp 40653 89
imp 40647 40654
imp 40655 89
= 7 40643
imp 40657 89
all 40658
imp 40659 89
+ 40648 5
= 1117 40661
imp 40662 89
all 40663
imp 40664 89
imp 40665 89
imp 40660 40666
imp 40667 89
imp 40668 119
imp 40656 40669
all 40670
* 313 1117
s 40672
= 184 40673
imp 40674 89
all 40675
imp 40676 89
* 1 40673
+ 40678 17
= 1173 40679
imp 40680 89
all 40681
imp 40682 89
imp 40683 89
imp 40677 40684
imp 40685 89
= 7 40673
imp 40687 89
all 40688
imp 40689 89
+ 40678 5
= 1173 40691
imp 40692 89
all 40693
imp 40694 89
imp 40695 89
imp 40690 40696
imp 40697 89
imp 40698 119
imp 40686 40699
all 40700
all 40701
= 1660 492
imp 40703 89
all 40704
imp 40705 89
imp 40706 89
imp 490 40707
imp 40708 89
= 1660 647
imp 40710 89
all 40711
imp 40712 89
imp 40713 89
imp 646 40714
imp 40715 89
imp 40716 119
imp 40709 40717
all 40718
all 40719
all 40720
spec 660 968 5258
spec 40721 720 40722
spec 40702 394 40723
spec 40671 127 40724
spec 40641 1 40725
mp 40612 40726 5258
mp 40585 40727 5258
subst 40600 127 1 40728 5258
intro 40729
* 6 1388
s 40731
= 184 40732
imp 40733 89
all 40734
imp 40735 89
* 1 40732
+ 40737 17
= 1181 40738
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
imp 40736 40743
imp 40744 89
subst 5391 394 5 40570 36075
subst 40745 5 394 40746 5258
mp 40585 40730 40747
subst 40569 394 5 40570 40748
mp 40007 5258 40749
intro 40750
mp 40491 40554 40751
intro 40752
dne 40753
intro 40754
intro 40755
gen 40756
gen 40757
mp 40310 40489 40758
intro 40759
intro 40760
mp 40324 5258 5258
intro 40762
intro 40763
mp 40326 5258 40764
intro 40765
dne 40766
mp 40324 40761 40767
intro 40768
mp 40320 5258 5258
intro 40770
intro 40771
mp 40326 5258 40772
intro 40773
dne 40774
mp 40320 40769 40775
intro 40776
mp 40327 40777 5258
mp 40488 5258 40778
intro 40779
gen 40780
mp 40329 40481 40781
intro 40782
dne 40783
mp 40313 5258 40784
intro 40785
gen 40786
mp 40289 40306 40787
intro 40788
dne 40789
mp 40287 5258 40790
intro 40791
gen 40792
mp 40236 40280 40793
intro 40794
dne 40795
intro 40796
imp 201 123
imp 11599 40798
spec 139 208 40442
spec 40799 17 40800
spec 117 1 5258
mp 117 40801 40802
mp 453 40803 5258
mp 294 40797 40804
intro 40805
intro 40806
gen 40807
mp 40255 40279 40808
mp 40239 40242 40809
intro 40810
intro 40811
intro 40812
gen 40813
gen 40814
gen 40815
gen 40816
mp 694 40230 40817
intro 40818
+ 500 5
= 40820 394
imp 40821 89
all 40822
imp 40823 89
imp 40824 89
imp 646 40825
imp 40826 89
+ 500 17
= 40828 394
imp 40829 89
all 40830
imp 40831 89
imp 40832 89
imp 490 40833
imp 40834 89
* 29615 1
+ 40836 127
= 40837 542
imp 40838 89
all 40839
imp 40840 89
imp 40841 89
imp 29782 40842
imp 40843 89
+ 40836 5
= 40845 542
imp 40846 89
all 40847
imp 40848 89
imp 40849 89
imp 29841 40850
imp 40851 89
imp 40852 4449
imp 40844 40853
* 29682 1
+ 40855 17
= 40856 549
imp 40857 89
all 40858
imp 40859 89
imp 40860 89
imp 29686 40861
imp 40862 89
= 7 29682
imp 40864 89
all 40865
imp 40866 89
+ 40855 5
= 40868 549
imp 40869 89
all 40870
imp 40871 89
imp 40872 89
imp 40867 40873
imp 40874 89
imp 40875 119
imp 40863 40876
all 40877
= 617 720
imp 40879 89
all 40880
imp 40881 89
imp 40882 89
imp 616 40883
imp 40884 89
= 319 720
imp 40886 89
all 40887
imp 40888 89
imp 40889 89
imp 317 40890
imp 40891 89
imp 40892 119
imp 40885 40893
all 40894
all 40895
spec 636 142 5258
spec 40896 332 40897
spec 40878 5 40898
spec 40854 1 40899
imp 29849 40852
* 544 1
+ 40902 5
= 40903 549
imp 40904 89
all 40905
imp 40906 89
imp 40907 89
imp 548 40908
imp 40909 89
imp 558 40910
all 40911
= 720 348
imp 40913 89
all 40914
imp 40915 89
imp 40916 89
imp 337 40917
imp 40918 89
= 339 720
imp 40920 89
all 40921
imp 40922 89
imp 40923 89
imp 337 40924
imp 40925 89
imp 40919 40926
all 40927
all 40928
spec 641 142 5258
spec 40929 127 40930
spec 40912 17 40931
spec 40901 5 40932
mp 499 40933 5258
mp 40835 40900 40934
spec 40901 1 40932
mp 654 40936 5258
mp 40827 40935 40937
intro 40938
intro 40939
gen 40940
gen 40941
gen 40942
gen 40943
gen 40944
mp 661 40819 40945
intro 40946
mp 337 5258 5258
intro 40948
intro 40949
mp 354 5258 40950
intro 40951
dne 40952
mp 337 5258 40953
mp 352 5258 5258
intro 40955
intro 40956
mp 354 5258 40957
intro 40958
dne 40959
spec 40830 1 5258
* 458 5
+ 40962 17
= 40963 1
subst 4759 142 348 5258 9163
= 40963 42
= 500 491
spec 66 333 5258
spec 40967 1 40968
refl 339
law 40970
subst 40966 338 347 40969 40971
subst 40964 348 142 40965 40972
mp 340 40961 40973
intro 40974
mp 40832 5258 40975
intro 40976
gen 40977
mp 351 40960 40978
intro 40979
dne 40980
mp 343 40954 40981
intro 40982
intro 40983
gen 40984
gen 40985
gen 40986
gen 40987
mp 642 40947 40988
intro 40989
imp 603 89
all 40991
+ 598 17
= 599 40993
= 6559 6536
imp 40995 20976
spec 15772 17 15773
spec 40996 598 40997
+ 13728 142
= 40999 1
+ 32799 127
+ 13728 127
= 41001 41002
= 695 593
imp 41004 89
all 41005
imp 41006 89
+ 843 127
= 41008 542
+ 32799 142
= 41010 542
imp 41011 219
imp 41009 41012
imp 30776 41013
+ 1217 142
= 41015 549
+ 33920 394
= 41017 549
imp 41018 219
imp 41016 41019
imp 30839 41020
all 41021
+ 1298 394
= 41023 720
+ 33773 17
= 41025 720
imp 41026 219
imp 41024 41027
imp 3584 41028
all 41029
all 41030
+ 1397 127
= 41032 968
* 1396 1
+ 41034 17
= 41035 968
imp 41036 219
imp 41033 41037
imp 31326 41038
all 41039
all 41040
all 41041
all 15703
spec 611 394 5258
spec 41043 142 41044
spec 41042 17 41045
spec 41031 127 41046
spec 41022 1 41047
spec 41014 5 41048
mp 41007 41049 5258
mp 603 41050 5258
mp 600 41051 5258
mp 123 13913 41052
= 40999 542
= 41001 542
imp 41055 294
imp 41054 41056
imp 26904 41057
+ 1217 394
= 41059 549
+ 33920 142
= 41061 549
imp 41062 219
imp 41060 41063
imp 26990 41064
all 41065
+ 1298 542
= 41067 720
imp 41068 41027
imp 31228 41069
all 41070
all 41071
spec 41042 127 41045
spec 41072 17 41073
spec 41066 5 41074
spec 41058 1 41075
mp 597 41076 5258
mp 600 41077 5258
mp 603 41078 5258
mp 219 41053 41079
subst 4283 5 1 41080 5799
subst 4655 1 5 41081 5577
refl 40993
law 41083
subst 41003 5 1 41082 41084
= 1 41008
refl 602
law 41087
subst 41086 602 394 5258 41088
subst 20978 602 40993 41085 41089
subst 41000 394 40993 41090 5258
mp 40994 40998 41091
mp 10015 5258 41092
intro 41093
gen 41094
mp 40992 5258 41095
intro 41096
dne 41097
mp 37 5258 41098
intro 41099
gen 41100
mp 620 5258 41101
intro 41102
dne 41103
intro 41104
mp 628 5258 5258
intro 41106
intro 41107
mp 630 5258 41108
intro 41109
dne 41110
mp 628 41105 41111
intro 41112
mp 317 5258 5258
intro 41114
intro 41115
mp 630 5258 41116
intro 41117
dne 41118
mp 317 41113 41119
intro 41120
mp 631 41121 5258
intro 41122
mp 621 5258 5258
intro 41124
intro 41125
mp 623 5258 41126
intro 41127
dne 41128
mp 621 41123 41129
intro 41130
intro 17158
intro 41132
mp 623 5258 41133
intro 41134
dne 41135
mp 616 41131 41136
intro 41137
mp 624 41138 5258
intro 41139
intro 41140
gen 41141
gen 41142
gen 41143
gen 41144
mp 637 40990 41145
intro 41146
s 40999
+ 41148 1
= 41149 40999
imp 41150 89
all 41151
imp 41152 89
spec 196 599 5258
+ 41008 1
= 41155 40999
imp 41156 89
all 41157
imp 41158 89
= 41149 41008
imp 41160 89
all 41161
imp 41162 89
+ 28494 394
s 41164
+ 41165 1
+ 33552 142
= 41166 41167
imp 41168 89
all 41169
imp 41170 89
+ 41167 1
= 41172 5
imp 41173 89
all 41174
imp 41175 89
= 41166 5
imp 41177 89
all 41178
imp 41179 89
imp 41176 41180
imp 41171 41181
* 1297 142
+ 41183 542
s 41184
+ 41185 1
= 41186 17
imp 41187 89
all 41188
imp 41189 89
= 41186 5
imp 41191 89
all 41192
imp 41193 89
imp 123 41194
imp 41190 41195
all 41196
s 599
spec 140 41198 5258
spec 41197 602 41199
spec 41182 599 41200
+ 13728 593
+ 41202 1
= 41203 41008
imp 41204 89
all 41205
imp 41206 89
= 41149 41202
imp 41208 89
all 41209
imp 41210 89
+ 28494 764
= 41166 41212
imp 41213 89
all 41214
imp 41215 89
+ 41212 1
= 41217 5
imp 41218 89
all 41219
imp 41220 89
imp 41221 41180
imp 41216 41222
+ 598 591
spec 41197 41224 41199
spec 41223 602 41225
+ 13728 591
+ 41227 1
= 41228 41202
imp 41229 89
all 41230
imp 41231 89
= 41149 41227
imp 41233 89
all 41234
imp 41235 89
+ 28494 593
= 41166 41237
imp 41238 89
all 41239
imp 41240 89
+ 41237 1
= 41242 5
imp 41243 89
all 41244
imp 41245 89
imp 41246 41180
imp 41241 41247
+ 598 313
spec 41197 41249 41199
spec 41248 41224 41250
= 41198 41249
= 41148 1
imp 41253 41180
spec 125 41198 5258
spec 41254 41249 41255
= 1 41227
addS 598 127
law 41258
refl 41249
law 41260
subst 41257 41249 41198 41259 41261
mp 41252 41256 41262
mp 41236 41251 41263
+ 13728 1
= 41265 13728
imp 41266 89
all 41267
imp 41268 89
+ 28494 1
= 41270 28494
imp 41271 89
all 41272
imp 41273 89
+ 28494 5
= 41242 41275
imp 41276 89
all 41277
imp 41278 89
imp 11068 41279
imp 41274 41280
+ 41183 1
= 41282 41183
imp 41283 89
all 41284
imp 41285 89
+ 41183 17
+ 41287 1
+ 41183 5
= 41288 41289
imp 41290 89
all 41291
imp 41292 89
imp 123 41293
imp 41286 41294
all 41295
+ 37875 1
= 41297 127
imp 41298 89
all 41299
imp 41300 89
+ 37875 17
+ 41302 1
= 41303 150
imp 41304 89
all 41305
imp 41306 89
imp 123 41307
imp 41301 41308
all 41309
all 41310
spec 159 598 5258
spec 41311 598 41312
spec 41296 313 41313
spec 41281 591 41314
spec 107 598 5258
mp 41269 41315 41316
mp 597 41317 5258
mp 41232 41264 41318
mp 41211 41226 41319
+ 843 1
= 41321 41008
imp 41322 89
all 41323
imp 41324 89
= 41203 843
imp 41326 89
all 41327
imp 41328 89
= 41217 33552
imp 41330 89
all 41331
imp 41332 89
+ 33552 1
= 41334 5
imp 41335 89
all 41336
imp 41337 89
imp 41338 41221
imp 41333 41339
+ 41183 1297
+ 41341 1
= 41342 17
imp 41343 89
all 41344
imp 41345 89
= 41342 5
imp 41347 89
all 41348
imp 41349 89
imp 123 41350
imp 41346 41351
all 41352
spec 140 41224 5258
spec 41353 601 41354
spec 41340 602 41355
* 593 183
+ 41357 1
= 41358 843
imp 41359 89
all 41360
imp 41361 89
= 41203 41357
imp 41363 89
all 41364
imp 41365 89
* 764 313
= 41217 41367
imp 41368 89
all 41369
imp 41370 89
+ 41367 1
= 41372 5
imp 41373 89
all 41374
imp 41375 89
imp 41376 41221
imp 41371 41377
* 591 6
spec 41353 41379 41354
spec 41378 601 41380
= 41224 41379
= 41202 1
imp 41383 41221
spec 125 41224 5258
spec 41384 41379 41385
= 1 41357
mulS 591 5
law 41388
refl 41379
law 41390
subst 41387 41379 41224 41389 41391
mp 41382 41386 41392
mp 41366 41381 41393
= 41372 1217
imp 41395 89
all 41396
imp 41397 89
imp 11498 41398
imp 18769 41399
+ 32802 1
= 41401 1298
imp 41402 89
all 41403
imp 41404 89
imp 123 41405
imp 18773 41406
all 41407
+ 30116 1
= 41409 163
imp 41410 89
all 41411
imp 41412 89
imp 123 41413
imp 27301 41414
all 41415
all 41416
spec 172 591 5258
spec 41417 591 41418
spec 41408 6 41419
spec 41400 1 41420
mp 36720 41421 36752
mp 201 41422 5258
mp 41362 41394 41423
mp 41329 41356 41424
= 602 602
spec 41323 17 5258
mp 41426 41427 41088
intro 41428
mp 41325 41425 41429
mp 41207 41320 41430
mp 41163 41201 41431
= 602 599
= 41008 1
imp 41434 41176
spec 125 602 5258
spec 41435 599 41436
= 1 40999
refl 599
law 41439
subst 41438 599 394 5258 41440
subst 41434 394 599 41441 5258
mp 41433 41437 41442
mp 41159 41432 41443
mp 41153 41154 41444
intro 41445
mp 201 41446 36857
intro 41447
dne 41448
intro 41449
intro 41450
intro 41451
gen 41452
gen 41453
gen 41454
gen 41455
gen 41456
gen 41457
mp 612 41147 41458
intro 41459
imp 4655 89
spec 224 5 29972
mp 219 41462 16871
imp 4449 136
spec 125 5 5258
spec 41464 1 41465
subst 4655 1 5 5258 5577
mp 119 41466 41467
mp 123 5258 41468
intro 41469
mp 41461 41463 41470
intro 41471
gen 41472
gen 41473
mp 590 41460 41474
intro 41475
+ 5 347
= 41477 142
spec 14816 347 5258
* 5 458
+ 17 41480
= 41481 1
spec 6094 347 6095
subst 41482 348 142 40965 41483
mp 41478 41479 41484
intro 41485
mp 14818 5258 41486
intro 41487
gen 41488
mp 351 40960 41489
intro 41490
dne 41491
intro 41492
gen 41493
gen 41494
gen 41495
gen 41496
mp 587 41476 41497
intro 41498
s 15727
* 41500 1
* 29615 17
s 41502
= 41501 41503
imp 41504 89
all 41505
imp 41506 89
imp 4405 41507
all 41508
imp 41509 89
all 41510
imp 219 398
imp 259 41512
all 41513
* 6 542
s 41515
* 41516 1
* 28652 17
s 41518
= 41517 41519
imp 41520 89
all 41521
imp 41522 89
imp 453 41523
all 41524
imp 41525 89
all 41526
imp 41527 89
imp 41514 41528
imp 389 41529
spec 472 17 5258
spec 41530 5 41531
mp 523 41532 5258
mp 530 41533 5258
= 5 29783
imp 41535 89
all 41536
imp 41537 89
imp 41538 89
imp 29782 41539
imp 41540 89
imp 729 40007
imp 713 41542
all 41543
all 41544
imp 41545 89
imp 41541 41546
imp 41547 89
imp 41548 89
all 41549
imp 41550 89
s 40962
* 457 394
+ 41553 17
* 41552 41554
+ 394 41555
= 41556 492
imp 41557 89
all 41558
imp 41559 89
imp 41560 89
imp 490 41561
imp 41562 89
* 29682 127
s 41564
* 29681 549
+ 41566 142
* 41565 41567
+ 549 41568
= 41569 551
imp 41570 89
all 41571
imp 41572 89
imp 41573 89
imp 548 41574
imp 41575 89
imp 558 41576
imp 541 41577
all 41578
all 41579
imp 41580 89
imp 41563 41581
imp 41582 89
s 338
* 332 142
+ 41585 5
* 41584 41586
+ 142 41587
spec 41549 41588 5258
= 25 457
imp 41590 89
all 41591
imp 41592 89
imp 136 37747
spec 190 5 5258
spec 41594 332 41595
= 143 457
imp 41597 89
all 41598
imp 41599 89
imp 6358 136
imp 10376 41601
spec 11608 127 11609
spec 41602 332 41603
mp 11641 41604 5258
+ 29565 1
= 41606 457
imp 41607 89
all 41608
imp 41609 89
= 143 29565
imp 41611 89
all 41612
imp 41613 89
* 51 394
= 1111 41615
imp 41616 89
all 41617
imp 41618 89
+ 41615 1
= 41620 5
imp 41621 89
all 41622
imp 41623 89
imp 41624 6358
imp 41619 41625
spec 11873 28087 11874
spec 41626 332 41627
= 127 28087
spec 16749 28087 16750
= 1 29565
spec 56 127 5258
refl 28087
law 41633
subst 41631 28087 127 41632 41634
mp 41629 41630 41635
mp 41614 41628 41636
= 41620 598
imp 41638 89
all 41639
imp 41640 89
imp 6358 41641
imp 11106 41642
+ 10019 1
= 41644 843
imp 41645 89
all 41646
imp 41647 89
imp 123 41648
imp 11110 41649
all 41650
= 41644 163
imp 41652 89
all 41653
imp 41654 89
imp 123 41655
imp 523 41656
all 41657
all 41658
spec 172 51 5258
spec 41659 183 41660
spec 41651 127 41661
spec 41643 127 41662
mp 15619 41663 32685
spec 107 127 5258
mp 10320 41664 41665
mp 41610 41637 41666
mp 41600 41605 41667
mp 41593 41596 41668
mp 490 5258 41669
* 1 41586
+ 41671 142
* 41672 333
+ 41673 5
= 41588 41674
spec 41558 41672 5258
s 500
* 41677 41554
+ 394 41678
* 1 41554
+ 41680 394
* 41681 458
+ 41682 17
= 41679 41683
s 40836
* 29614 542
+ 41686 5
* 41685 41687
+ 542 41688
* 1 41687
+ 41690 542
* 41691 29615
+ 41692 5
= 41689 41693
all 41694
s 40855
* 29681 17
+ 41697 5
* 41696 41698
+ 17 41699
* 1 41698
+ 41701 17
* 41702 29682
+ 41703 5
= 41700 41704
all 41705
all 41706
spec 485 332 5258
spec 41707 142 41708
spec 41695 5 41709
spec 41684 1 41710
mp 41675 41676 41711
intro 41712
mp 41560 41670 41713
intro 41714
mp 41563 5258 41715
= 40902 41568
imp 41717 89
all 41718
imp 41719 89
* 28705 1
= 41721 5
imp 41722 89
all 41723
imp 41724 89
= 30048 28711
imp 41726 89
all 41727
imp 41728 89
imp 41729 89
imp 28709 41730
imp 41731 89
imp 41725 41732
imp 28718 41733
+ 41686 127
* 41503 41735
= 184 39241
imp 41737 89
all 41738
imp 41739 89
+ 39246 17
= 968 41741
imp 41742 89
all 41743
imp 41744 89
imp 41745 89
imp 41740 41746
imp 41747 89
* 39241 1
= 41749 5
imp 41750 89
all 41751
imp 41752 89
+ 968 5
= 41754 41741
imp 41755 89
all 41756
imp 41757 89
imp 41758 89
imp 41740 41759
imp 41760 89
imp 41753 41761
imp 41748 41762
all 41763
= 184 40122
imp 41765 89
all 41766
imp 41767 89
+ 40127 17
= 1388 41769
imp 41770 89
all 41771
imp 41772 89
imp 41773 89
imp 41768 41774
imp 41775 89
* 40122 1
= 41777 5
imp 41778 89
all 41779
imp 41780 89
+ 1388 5
= 41782 41769
imp 41783 89
all 41784
imp 41785 89
imp 41786 89
imp 41768 41787
imp 41788 89
imp 41781 41789
imp 41776 41790
all 41791
all 41792
= 1181 492
imp 41794 89
all 41795
imp 41796 89
imp 41797 89
imp 490 41798
imp 41799 89
+ 1181 5
= 41801 492
imp 41802 89
all 41803
imp 41804 89
imp 41805 89
imp 490 41806
imp 41807 89
imp 504 41808
imp 41800 41809
all 41810
all 41811
all 41812
spec 518 542 5258
spec 41813 394 41814
spec 41793 5 41815
spec 41764 1 41816
spec 41734 41736 41817
mp 558 41818 5258
= 40902 41565
imp 41820 89
all 41821
imp 41822 89
* 764 549
s 41824
* 41825 142
s 41826
= 41721 41827
imp 41828 89
all 41829
imp 41830 89
* 41827 5
= 41721 41832
imp 41833 89
all 41834
imp 41835 89
imp 41831 41836
= 41749 17
imp 41838 89
all 41839
imp 41840 89
= 41749 69
imp 41842 89
all 41843
imp 41844 89
imp 41841 41845
all 41846
spec 279 41500 5258
spec 41847 41503 41848
spec 41837 41735 41849
* 6 549
s 41851
* 41852 1
= 41853 41827
imp 41854 89
all 41855
imp 41856 89
imp 2502 41857
spec 41858 5 5258
mp 541 41859 5258
mp 41823 41850 41860
mp 41720 41819 41861
intro 41862
intro 41863
gen 41864
gen 41865
mp 41580 41716 41866
intro 41867
mp 41583 41589 41868
intro 41869
mp 41551 5258 41870
intro 41871
gen 41872
mp 41511 41534 41873
intro 41874
dne 41875
intro 41876
intro 41877
intro 41878
gen 41879
gen 41880
gen 41881
gen 41882
mp 582 41499 41883
intro 41884
mp 490 5258 5258
intro 41886
intro 41887
mp 498 5258 41888
intro 41889
dne 41890
mp 490 5258 41891
mp 496 5258 5258
intro 41893
intro 41894
mp 498 5258 41895
intro 41896
dne 41897
= 7698 29783
imp 41899 89
all 41900
imp 41901 89
= 40836 17
imp 41903 89
all 41904
+ 29687 142
= 1940 41906
imp 41907 89
all 41908
imp 41909 89
* 8 29615
+ 41911 127
= 7698 41912
spec 41908 8 5258
* 18 29682
+ 41915 142
= 6536 41916
* 5 29615
+ 41918 127
subst 5436 542 41919 5258 23727
* 17 29682
+ 41921 142
+ 41922 1
= 41923 41916
* 29682 5
= 1 41925
refl 40836
law 41927
subst 41926 40836 17 5258 41928
subst 4264 17 40836 41929 9166
+ 41922 41925
= 41931 1
* 1 6443
+ 930 127
+ 34172 41934
+ 5 41935
+ 7046 41936
+ 41933 41937
+ 1 41938
= 1 41916
= 41916 1
+ 34172 930
+ 5 41942
+ 7046 41943
+ 41933 41944
+ 1 41945
+ 41946 127
+ 34191 7113
+ 17 41948
+ 3207 41949
+ 35343 41950
+ 5 41951
+ 41952 142
= 41953 1
+ 41945 127
+ 1 41955
+ 41951 142
+ 5 41957
= 41958 8
= 41957 1
+ 41944 127
+ 41933 41961
+ 41950 142
+ 35343 41963
+ 35343 1
= 41964 41965
= 41963 1
+ 41943 127
+ 7046 41968
+ 41949 142
+ 3207 41970
= 41971 7053
= 41970 1
+ 41942 127
+ 5 41974
+ 41948 142
+ 17 41976
= 41977 25
+ 41948 1
+ 34191 7118
= 41979 41980
+ 34324 5
+ 41982 1
+ 34324 8
= 41983 41984
all 41985
spec 23 34172 5258
spec 41986 930 41987
spec 41981 127 41988
refl 41975
law 41990
subst 41978 41974 41935 41989 41991
+ 41949 1
+ 17 41979
= 41993 41994
spec 13269 41942 13270
spec 41995 127 41996
subst 41973 41975 41936 41992 41997
refl 41969
law 41999
subst 41972 41968 41936 41998 42000
+ 41950 1
+ 3207 41993
= 42002 42003
spec 17598 41943 17599
spec 42004 127 42005
subst 41967 41969 41937 42001 42006
refl 41962
law 42008
subst 41966 41961 41937 42007 42009
+ 41951 1
+ 35343 42002
= 42011 42012
+ 35349 5
+ 42014 1
+ 35349 8
= 42015 42016
all 42017
spec 23 41933 5258
spec 42018 41944 42019
spec 42013 127 42020
subst 41960 41962 41938 42010 42021
refl 41956
law 42023
subst 41959 41955 41938 42022 42024
+ 41952 1
+ 5 42011
= 42026 42027
spec 23 1 5258
spec 22 41945 42029
spec 42028 127 42030
subst 41954 41956 41939 42025 42031
= 41916 6559
= 41915 1
+ 6443 394
+ 51 42035
* 13 42036
+ 6461 542
+ 51 42038
* 16596 42039
= 42040 1
+ 41933 7046
+ 1 42042
+ 42043 41943
+ 35343 3207
+ 5 42045
+ 42046 41949
= 42047 1
+ 42042 41943
+ 1 42049
+ 42045 41949
+ 5 42051
= 42052 8
+ 42045 1
+ 35343 7053
= 42054 42055
spec 42018 7046 42019
spec 42056 41943 42057
refl 42050
law 42059
subst 42053 42049 41945 42058 42060
+ 42046 1
+ 5 42054
= 42062 42063
spec 22 42042 42029
spec 42064 41943 42065
subst 42048 42050 41946 42061 42066
* 1 42036
* 5 42036
+ 42068 42069
* 5 42039
* 17 42039
+ 42071 42072
= 42073 1
+ 42043 42069
+ 42046 42072
= 42076 42062
= 42072 1
* 5 42035
+ 13457 42079
* 17 42038
+ 5850 42081
= 42082 1
+ 5 42079
+ 17 42081
= 42085 25
+ 6461 1
* 17 42087
+ 34191 70
= 42088 42089
spec 35293 6443 35294
spec 42090 394 42091
refl 42084
law 42093
subst 42086 42079 41942 42092 42094
+ 1 42081
= 42082 42096
spec 53 5 5258
refl 42080
law 42099
subst 42097 13457 5 42098 42100
subst 42083 42084 41943 42095 42101
* 17 246
+ 5850 70
= 42103 42104
spec 35293 51 35294
spec 42105 42035 42106
subst 42078 42080 41943 42102 42107
refl 42075
law 42109
subst 42077 42069 41943 42108 42110
+ 1 42072
= 42073 42112
= 42071 1
* 1 42035
+ 52 42115
* 5 42038
+ 13457 42117
= 42118 1
+ 1 42115
+ 5 42117
= 42121 8
* 5 42087
+ 35343 59
= 42123 42124
spec 73 6443 13467
spec 42125 394 42126
refl 42120
law 42128
subst 42122 42115 42042 42127 42129
+ 1 42117
= 42118 42131
refl 42116
law 42133
subst 42132 52 1 13475 42134
subst 42119 42120 42043 42130 42135
spec 13482 42035 13483
subst 42114 42116 42043 42136 42137
refl 42070
law 42139
subst 42113 42068 42043 42138 42140
subst 42074 42075 42044 42111 42141
* 16596 1
+ 59 70
= 42143 42144
spec 80 1 5258
spec 79 5 42146
spec 42145 42036 42147
subst 42041 42070 42044 42142 42148
subst 42041 42044 41946 42067 42149
* 13 29615
* 16596 29682
= 42152 42143
= 29682 1
+ 42035 51
+ 42038 51
= 42156 1
+ 6443 33380
+ 6461 246
+ 51 42087
= 42159 42160
+ 6480 8
+ 6480 1
+ 5 42163
= 42162 42164
all 42165
spec 34 6443 5258
spec 42166 51 42167
spec 42161 394 42168
+ 6443 13414
+ 6461 18727
= 42171 42087
refl 42170
law 42173
subst 42172 13414 33380 33411 42174
+ 42038 1
+ 6461 1618
= 42176 42177
+ 6480 5
+ 42179 1
= 42180 42162
all 42181
spec 23 6443 5258
spec 42182 394 42183
spec 42178 51 42184
subst 42157 42170 42158 42175 42185
subst 42157 42158 42036 42169 42186
s 42035
= 1 42156
+ 42035 0
s 42190
+ 42038 0
s 42192
= 42193 208
add0 42035
law 42195
refl 42191
law 42197
subst 42194 42190 42035 42196 42198
addS 42035 0
law 42200
subst 42157 42191 42188 42199 42201
refl 42155
law 42203
subst 42189 42155 42188 42202 42204
= 29682 208
= 29681 1
* 13407 394
* 33380 542
= 42209 1
+ 394 6443
spec 33409 6443 33410
+ 41615 6443
* 51 542
+ 42214 6461
+ 1 6461
= 42215 42216
spec 56 394 5258
refl 42213
law 42219
subst 42217 41615 394 42218 42220
= 35300 35302
spec 13398 142 13399
spec 42222 394 42223
subst 42210 42213 42211 42221 42224
subst 42210 42211 42035 42212 42225
= 29681 7069
= 593 1
= 1 13414
= 13414 1
= 12976 208
add0 142
law 42232
refl 9182
law 42234
subst 42231 6968 142 42233 42235
addS 142 0
law 42237
subst 42230 9182 591 42236 42238
refl 9179
law 42240
subst 42229 9179 591 42239 42241
subst 42228 9179 13407 13417 42242
refl 29614
law 42244
subst 42227 591 13407 42243 42245
subst 42207 42208 42035 42226 42246
refl 29615
law 42248
subst 42206 29614 42035 42247 42249
subst 42154 42188 42155 42205 42250
subst 42154 42155 42036 42187 42251
refl 42151
law 42253
subst 42153 29615 42036 42252 42254
= 41915 29687
refl 41911
law 42257
subst 42256 8 13 16618 42258
subst 42034 42151 42037 42255 42259
subst 42034 42037 41946 42150 42260
refl 41912
law 42262
subst 42033 41911 41946 42261 42263
subst 41941 41947 41939 42032 42264
subst 41940 41912 41939 42265 42263
+ 41936 42043
+ 7113 142
+ 34191 42268
+ 17 42269
+ 42270 42046
= 42271 1
+ 7046 41935
+ 41933 42273
+ 1 42274
+ 5 42275
+ 3207 42269
+ 35343 42277
+ 5 42278
+ 17 42279
= 42280 1
+ 5 42274
+ 1 42282
+ 17 42278
+ 5 42284
= 42285 8
= 42284 1
+ 5 42273
+ 41933 42288
+ 17 42277
+ 35343 42290
= 42291 41965
+ 17 7053
+ 3207 25
= 42293 42294
spec 13255 7046 13256
spec 42295 41935 42296
refl 42289
law 42298
subst 42292 42288 41937 42297 42299
+ 17 41965
+ 35343 25
= 42301 42302
spec 13255 41933 13256
spec 42303 42273 42304
subst 42287 42289 41938 42300 42305
refl 42283
law 42307
subst 42286 42282 41938 42306 42308
spec 13255 1 13256
spec 32 42274 42310
subst 42281 42283 41939 42309 42311
+ 41935 42043
+ 5 42313
+ 42269 42046
+ 17 42315
= 42316 25
= 42315 1
+ 7046 41934
+ 41933 42319
+ 1 42320
+ 34172 42321
+ 3207 42268
+ 35343 42323
+ 5 42324
+ 34191 42325
= 42326 1
+ 34172 42320
+ 1 42328
+ 34191 42324
+ 5 42330
= 42331 8
= 42330 1
+ 34172 42319
+ 41933 42334
+ 34191 42323
+ 35343 42336
= 42337 41965
+ 34191 7053
+ 34191 1
+ 3207 42340
= 42339 42341
+ 34324 1
+ 5 42343
= 41984 42344
all 42345
spec 34 34172 5258
spec 42346 7046 42347
spec 42342 41934 42348
refl 42335
law 42350
subst 42338 42334 42273 42349 42351
+ 34191 41965
+ 35343 42340
= 42353 42354
spec 42346 41933 42347
spec 42355 42319 42356
subst 42333 42335 42274 42352 42357
refl 42329
law 42359
subst 42332 42328 42274 42358 42360
+ 34191 8
+ 5 42340
= 42362 42363
spec 42346 1 42347
spec 42364 42320 42365
subst 42327 42329 42275 42361 42366
+ 41934 42043
+ 34172 42368
+ 42268 42046
+ 34191 42370
= 42371 42340
= 42370 1
+ 41933 7051
+ 1 42374
+ 930 42375
+ 35343 17582
+ 5 42377
+ 7113 42378
= 42379 1
+ 930 42374
+ 1 42381
+ 7113 42377
+ 5 42383
= 42384 8
= 42383 1
+ 930 7051
+ 41933 42387
+ 7113 17582
+ 35343 42389
= 42390 41965
+ 7113 7053
+ 3207 7118
= 42392 42393
+ 5 33671
= 17630 42395
all 42396
spec 34 930 5258
spec 42397 7046 42398
spec 42394 127 42399
refl 42388
law 42401
subst 42391 42387 42319 42400 42402
+ 7113 41965
+ 35343 7118
= 42404 42405
spec 42397 41933 42398
spec 42406 7051 42407
subst 42386 42388 42320 42403 42408
refl 42382
law 42410
subst 42385 42381 42320 42409 42411
+ 7113 8
+ 5 7118
= 42413 42414
spec 42397 1 42398
spec 42415 42374 42416
subst 42380 42382 42321 42412 42417
+ 127 42043
+ 930 42419
+ 142 42046
+ 7113 42421
= 42422 7118
= 42421 1
+ 127 42042
+ 1 42425
+ 142 42045
+ 5 42427
= 42428 8
= 42427 1
+ 41933 7066
+ 35343 7086
= 42432 41965
refl 42431
law 42434
subst 42433 7066 7051 7067 42435
+ 142 41965
+ 35343 143
= 42437 42438
spec 13316 41933 13317
spec 42439 7046 42440
subst 42430 42431 42374 42436 42441
refl 42426
law 42443
subst 42429 42425 42374 42442 42444
spec 13316 1 13317
spec 7059 42042 42446
subst 42424 42426 42375 42445 42447
refl 42420
law 42449
subst 42423 42419 42375 42448 42450
+ 42268 1
+ 7113 143
= 42452 42453
spec 17632 127 17633
spec 42454 42043 42455
subst 42373 42420 42376 42451 42456
subst 42373 42376 42321 42418 42457
refl 42369
law 42459
subst 42372 42368 42321 42458 42460
+ 42269 1
+ 34191 42452
= 42462 42463
spec 41986 41934 41987
spec 42464 42043 42465
subst 42318 42369 42322 42461 42466
subst 42318 42322 42275 42367 42467
refl 42314
law 42469
subst 42317 42313 42275 42468 42470
+ 42270 1
+ 17 42462
= 42472 42473
spec 13269 41935 13270
spec 42474 42043 42475
subst 42272 42314 42276 42471 42476
subst 42272 42276 41939 42312 42477
+ 41936 40836
+ 42270 41925
= 42480 42472
= 41925 1
* 42036 1
* 42039 5
= 42484 1
* 42035 1
+ 55 42486
* 42038 5
+ 749 42488
= 42489 1
+ 1 42486
+ 5 42488
= 42492 8
= 42488 1
+ 14540 1056
* 6461 5
+ 42496 4174
= 42497 1
+ 41933 1056
+ 35343 4174
= 42500 41965
refl 42499
law 42502
subst 42501 1056 7046 7072 42503
= 42497 16891
= 42496 1
* 142 7046
* 394 3207
= 42508 1
* 12196 394
* 930 1
* 5 1056
= 42511 42512
spec 85 142 12206
spec 42513 394 42514
* 3772 394
* 1054 542
= 42517 7069
refl 42516
law 42519
subst 42518 3772 12196 13361 42520
= 1 42517
spec 14703 1 14704
spec 14525 394 42523
subst 42522 42516 42507 42524 42520
subst 42509 42516 42510 42521 42525
subst 42509 42510 41933 42515 42526
* 394 4174
= 42528 1056
refl 14541
law 42530
subst 42529 1056 7046 7072 42531
spec 35514 1 35515
subst 42506 14541 42507 42532 42533
subst 42506 42507 41933 42527 42534
refl 42495
law 42536
subst 42505 14540 41933 42535 42537
subst 42498 42499 42042 42504 42538
* 42038 1
+ 35512 4176
= 42540 42541
* 42179 1
+ 35538 59
= 42543 42544
all 42545
spec 80 6443 5258
spec 42546 394 42547
spec 42542 1 42548
subst 42494 42495 42042 42539 42549
refl 42491
law 42551
subst 42493 42486 42042 42550 42552
+ 1 42488
= 42489 42554
refl 42487
law 42556
subst 42555 55 1 13387 42557
subst 42490 42491 42043 42553 42558
* 42039 1
+ 55 42540
= 42560 42561
spec 13398 42035 13399
spec 42562 1 42563
subst 42485 42487 42043 42559 42564
= 41925 64
subst 42566 29615 42036 42252 41928
subst 42482 42483 42043 42565 42567
refl 42479
law 42569
subst 42481 40836 42043 42568 42570
+ 1 41925
= 41931 42572
= 41922 1
= 41922 6559
= 41921 1
= 41921 70
refl 41918
law 42578
subst 42577 29615 42036 42252 42579
subst 42576 42069 41943 42108 42580
refl 41919
law 42582
subst 42575 41918 41943 42581 42583
subst 42574 41968 41936 41998 42584
+ 41919 40836
refl 42586
law 42587
subst 42573 41919 41936 42585 42588
subst 41932 42479 42267 42571 42589
subst 41932 42267 41939 42478 42590
subst 41932 41939 41912 42266 42591
subst 41924 40836 17 41930 42592
subst 41917 41919 542 41920 42593
mp 41913 41914 42594
intro 42595
mp 41910 5258 42596
intro 42597
gen 42598
mp 41905 5258 42599
intro 42600
dne 42601
mp 41902 5258 42602
intro 42603
gen 42604
mp 495 41898 42605
intro 42606
dne 42607
mp 509 41892 42608
intro 42609
intro 42610
intro 42611
gen 42612
gen 42613
gen 42614
gen 42615
gen 42616
mp 519 41885 42617
intro 42618
* 696 4438
+ 127 42620
= 42621 1
* 127 127
* 17 42623
* 1 42624
+ 17 4579
+ 5 42626
+ 42625 42627
+ 14593 42628
+ 12186 42629
+ 64 42630
* 5 4438
+ 42632 127
* 42633 591
+ 42634 17
= 1 42635
= 42635 1
+ 42625 42626
+ 14593 42638
+ 12186 42639
+ 64 42640
+ 42641 5
* 142 142
* 127 42643
* 5 42644
+ 127 5111
+ 42645 42646
+ 14496 42647
+ 34201 42648
+ 6283 42649
+ 42650 17
= 42651 1
+ 42640 5
+ 64 42653
+ 42649 17
+ 6283 42655
= 42656 34889
= 42655 1
+ 42639 5
+ 12186 42659
+ 42648 17
+ 34201 42661
= 42662 34229
= 42661 1
+ 42638 5
+ 14593 42665
+ 42647 17
+ 14496 42667
+ 14496 1
= 42668 42669
= 42667 1
+ 42626 5
+ 42625 42672
+ 42646 17
+ 42645 42674
+ 42645 1
= 42675 42676
= 42674 1
+ 5 4579
+ 17 42679
+ 127 25
+ 17 128
= 42681 42682
spec 7060 5 7061
spec 42683 4579 42684
+ 17 34867
+ 5111 17
+ 127 42687
= 42688 128
spec 6567 5 6568
refl 42686
law 42691
subst 42689 34867 42679 42690 42692
+ 42646 1
+ 127 6459
= 42694 42695
spec 7097 4579 7098
spec 42696 5 42697
subst 42678 42686 42680 42693 42698
subst 42678 42680 42627 42685 42699
refl 42673
law 42701
subst 42677 42672 42627 42700 42702
+ 42647 1
+ 42645 42694
= 42704 42705
* 394 394
* 142 42707
* 17 42708
+ 42709 5
+ 42710 1
+ 42709 8
= 42711 42712
all 42713
spec 23 42625 5258
spec 42714 42626 42715
spec 42706 5 42716
subst 42671 42673 42628 42703 42717
refl 42666
law 42719
subst 42670 42665 42628 42718 42720
+ 42648 1
+ 14496 42704
= 42722 42723
* 17 6443
+ 42725 5
+ 42726 1
+ 42725 8
= 42727 42728
all 42729
spec 23 14593 5258
spec 42730 42638 42731
spec 42724 5 42732
subst 42664 42666 42629 42721 42733
refl 42660
law 42735
subst 42663 42659 42629 42734 42736
+ 42649 1
+ 34201 42722
= 42738 42739
spec 34603 42639 34604
spec 42740 5 42741
subst 42658 42660 42630 42737 42742
refl 42654
law 42744
subst 42657 42653 42630 42743 42745
+ 42650 1
+ 6283 42738
= 42747 42748
spec 35766 42640 35767
spec 42749 5 42750
subst 42652 42654 42631 42746 42751
= 42635 42
= 42634 1
+ 14593 17
+ 64 42755
* 42756 5405
+ 14496 127
+ 6283 42758
* 42759 13407
= 42760 1
+ 64 12186
+ 42762 42639
+ 6283 34201
+ 42764 1
+ 6283 34229
= 42765 42766
spec 35766 12186 35767
spec 42767 42639 42768
* 64 5405
* 42755 5405
+ 42770 42771
* 6283 13407
* 42758 13407
+ 42773 42774
= 42775 1
+ 42762 42771
+ 42764 42774
= 42778 42765
= 42774 1
+ 14593 42625
+ 42781 42626
+ 14496 42645
+ 42783 1
+ 14496 42676
= 42784 42785
spec 42730 42625 42731
spec 42786 42626 42787
* 14593 5405
* 17 5405
+ 42789 42790
* 14496 13407
* 127 13407
+ 42792 42793
= 42794 1
+ 42781 42790
+ 42783 42793
= 42797 42784
= 42793 1
+ 5850 4579
+ 5951 5111
= 42801 6543
refl 42800
law 42803
subst 42802 5850 17 5953 42804
* 127 246
+ 5951 268
= 42806 42807
spec 6554 51 6555
spec 42808 127 42809
subst 42799 42800 42626 42805 42810
refl 42796
law 42812
subst 42798 42790 42626 42811 42813
+ 1 42793
= 42794 42815
= 42792 1
* 14593 51
* 14593 127
+ 42818 42819
* 14496 51
* 14496 142
+ 42821 42822
= 42823 1
+ 14593 42819
+ 14496 42822
= 42826 42669
= 42822 1
* 4579 127
* 1 42829
* 5111 142
* 5 42831
= 42832 59
spec 14656 127 14657
refl 42830
law 42835
subst 42833 42829 42624 42834 42836
* 14496 1
* 5 14654
= 42838 42839
spec 85 4579 12206
spec 42840 127 42841
subst 42828 42830 42625 42837 42842
refl 42825
law 42844
subst 42827 42819 42625 42843 42845
+ 1 42822
= 42823 42847
spec 53 14593 5258
refl 42820
law 42850
subst 42848 42818 14593 42849 42851
subst 42824 42825 42781 42846 42852
* 14496 246
+ 42821 42838
= 42854 42855
* 42725 8
* 42725 5
* 42725 1
+ 42858 42859
= 42857 42860
all 42861
spec 74 14593 5258
spec 42862 51 42863
spec 42856 127 42864
subst 42817 42820 42781 42853 42865
refl 42791
law 42867
subst 42816 42789 42781 42866 42868
subst 42795 42796 42782 42814 42869
* 42758 1
+ 42838 268
= 42871 42872
* 42726 1
+ 42859 59
= 42874 42875
all 42876
spec 80 14593 5258
spec 42877 17 42878
spec 42873 5405 42879
subst 42780 42791 42782 42870 42880
subst 42780 42782 42639 42788 42881
refl 42777
law 42883
subst 42779 42771 42639 42882 42884
+ 1 42774
= 42775 42886
= 42773 1
* 64 51
+ 42889 12217
* 6283 51
+ 42891 34824
= 42892 1
+ 64 12217
+ 6283 34824
= 42895 34889
refl 42894
law 42897
subst 42896 12217 12186 12222 42898
+ 1 34824
= 42892 42900
spec 53 64 5258
refl 42890
law 42903
subst 42901 42889 64 42902 42904
subst 42893 42894 42762 42899 42905
* 6283 246
+ 42891 12218
= 42907 42908
spec 35729 51 35730
spec 42909 127 42910
subst 42888 42890 42762 42906 42911
refl 42772
law 42913
subst 42887 42770 42762 42912 42914
subst 42776 42777 42763 42885 42915
* 42759 1
+ 12218 42871
= 42917 42918
spec 34871 42755 34872
spec 42919 5405 42920
subst 42761 42772 42763 42916 42921
subst 42761 42763 42641 42769 42922
* 42756 313
* 42759 591
= 42925 42917
refl 42924
law 42927
subst 42926 313 5405 9195 42928
* 1 591
= 42634 42930
= 42633 1
+ 64 14593
+ 42933 17
+ 6283 14496
+ 42935 1
+ 6283 42669
= 42936 42937
spec 35766 14593 35767
spec 42938 17 42939
= 42633 6536
= 42632 1
* 1 42679
* 5 25
+ 6283 59
= 42944 42945
spec 73 5 13467
spec 42946 4579 42947
= 42632 59
= 4438 1
= 4438 42
refl 475
law 42952
subst 42951 378 4579 14602 42953
subst 42950 34867 42679 42690 42954
refl 478
law 42956
subst 42949 475 42679 42955 42957
subst 42942 42943 42933 42948 42958
refl 479
law 42960
subst 42941 478 42933 42959 42961
subst 42932 42934 42756 42940 42962
refl 480
law 42964
subst 42931 479 42756 42963 42965
subst 42754 42924 42757 42929 42966
subst 42754 42757 42641 42923 42967
refl 481
law 42969
subst 42753 480 42641 42968 42970
subst 42637 42642 42631 42752 42971
subst 42636 481 42631 42972 42970
+ 42625 42679
+ 14593 42974
+ 12186 42975
+ 64 42976
+ 17 42977
+ 17 5111
+ 42645 42979
+ 14496 42980
+ 34201 42981
+ 6283 42982
+ 127 42983
= 42984 1
+ 17 42976
+ 64 42986
+ 127 42982
+ 6283 42988
= 42989 34889
= 42988 1
+ 17 42975
+ 12186 42992
+ 127 42981
+ 34201 42994
= 42995 34229
= 42994 1
+ 17 42974
+ 14593 42998
+ 127 42980
+ 14496 43000
= 43001 42669
= 43000 1
+ 42625 42680
+ 127 42979
+ 42645 43005
= 43006 42676
refl 43004
law 43008
subst 43007 42680 42627 42685 43009
+ 127 42676
+ 42645 128
= 43011 43012
spec 7060 42625 7061
spec 43013 42679 43014
subst 43003 43004 42628 43010 43015
refl 42999
law 43017
subst 43002 42998 42628 43016 43018
+ 127 42669
+ 14496 128
= 43020 43021
spec 7060 14593 7061
spec 43022 42974 43023
subst 42997 42999 42629 43019 43024
refl 42993
law 43026
subst 42996 42992 42629 43025 43027
+ 127 34229
+ 34201 128
= 43029 43030
spec 7060 12186 7061
spec 43031 42975 43032
subst 42991 42993 42630 43028 43033
refl 42987
law 43035
subst 42990 42986 42630 43034 43036
+ 127 34889
+ 6283 128
= 43038 43039
spec 7060 64 7061
spec 43040 42976 43041
subst 42985 42987 42631 43037 43042
= 42621 128
= 42620 1
+ 1 870
+ 51 43046
* 43047 42679
+ 5 12190
+ 51 43049
* 43050 42979
= 43051 1
+ 12186 42781
+ 64 43053
+ 42679 43054
+ 34201 42783
+ 6283 43056
+ 42979 43057
= 43058 1
+ 42625 4579
+ 14593 43060
+ 12186 43061
+ 64 43062
+ 5 43063
+ 42645 5111
+ 14496 43065
+ 34201 43066
+ 6283 43067
+ 17 43068
= 43069 1
+ 5 43062
+ 64 43071
+ 17 43067
+ 6283 43073
= 43074 34889
= 43073 1
+ 5 43061
+ 12186 43077
+ 17 43066
+ 34201 43079
= 43080 34229
= 43079 1
+ 5 43060
+ 14593 43083
+ 17 43065
+ 14496 43085
= 43086 42669
+ 17 42676
+ 42645 25
= 43088 43089
spec 13255 42625 13256
spec 43090 4579 43091
refl 43084
law 43093
subst 43087 43083 42974 43092 43094
+ 17 42669
+ 14496 25
= 43096 43097
spec 13255 14593 13256
spec 43098 43060 43099
subst 43082 43084 42975 43095 43100
refl 43078
law 43102
subst 43081 43077 42975 43101 43103
+ 17 34229
+ 34201 25
= 43105 43106
spec 13255 12186 13256
spec 43107 43061 43108
subst 43076 43078 42976 43104 43109
refl 43072
law 43111
subst 43075 43071 42976 43110 43112
+ 17 34889
+ 6283 25
= 43114 43115
spec 13255 64 13256
spec 43116 43062 43117
subst 43070 43072 42977 43113 43118
+ 4579 43054
+ 5 43120
+ 5111 43057
+ 17 43122
= 43123 25
= 43122 1
+ 4579 43053
+ 64 43126
+ 5111 43056
+ 6283 43128
= 43129 34889
= 43128 1
+ 4579 42781
+ 12186 43132
+ 5111 42783
+ 34201 43134
= 43135 34229
= 43134 1
+ 4579 42625
+ 14593 43138
+ 5111 42645
+ 14496 43140
= 43141 42669
spec 6567 42625 6568
refl 43139
law 43144
subst 43142 43138 43060 43143 43145
+ 5111 42669
+ 14496 6459
= 43147 43148
+ 6443 8
+ 5 6478
= 43150 43151
all 43152
spec 34 4579 5258
spec 43153 14593 43154
spec 43149 42625 43155
subst 43137 43139 43061 43146 43156
refl 43133
law 43158
subst 43136 43132 43061 43157 43159
+ 5111 34229
+ 34201 6459
= 43161 43162
spec 43153 12186 43154
spec 43163 42781 43164
subst 43131 43133 43062 43160 43165
refl 43127
law 43167
subst 43130 43126 43062 43166 43168
+ 5111 34889
+ 6283 6459
= 43170 43171
spec 43153 64 43154
spec 43172 43053 43173
subst 43125 43127 43063 43169 43174
refl 43121
law 43176
subst 43124 43120 43063 43175 43177
+ 42979 1
+ 17 6459
= 43179 43180
spec 13269 4579 13270
spec 43181 43054 43182
subst 43059 43121 43064 43178 43183
subst 43059 43064 42977 43119 43184
* 51 42679
* 43046 42679
+ 43186 43187
* 51 42979
* 43049 42979
+ 43189 43190
= 43191 1
+ 42679 43187
+ 42979 43190
= 43194 43179
= 43190 1
+ 12186 42625
+ 42933 43197
+ 34201 42645
+ 42935 43199
= 43200 1
+ 14593 43197
+ 64 43202
+ 14496 43199
+ 6283 43204
= 43205 34889
+ 14496 34229
+ 34201 42669
= 43207 43208
+ 42725 1
+ 5 43210
= 42728 43211
all 43212
spec 34 14593 5258
spec 43213 12186 43214
spec 43209 42625 43215
refl 43203
law 43217
subst 43206 43202 43053 43216 43218
spec 42938 43197 42939
subst 43201 43203 43054 43219 43220
* 870 42679
+ 42943 43222
* 5 42979
* 12190 42979
+ 43224 43225
= 43226 1
+ 42933 43222
+ 42935 43225
= 43229 42936
= 43225 1
* 870 4579
+ 12189 43232
* 12190 5111
+ 12191 43234
= 43235 1
+ 12186 43232
+ 34201 43234
= 43238 34229
= 43234 1
* 127 4579
* 1 43241
* 142 5111
* 5 43243
= 43244 59
= 43243 1
* 378 127
* 4437 142
= 43248 12196
refl 43247
law 43250
subst 43249 378 4579 14602 43251
= 1 43248
* 142 268
= 14580 43254
spec 14526 17 14527
spec 43255 127 43256
subst 43253 43247 43241 43257 43251
subst 43246 43247 42829 43252 43258
subst 43246 42829 42624 42834 43259
refl 43242
law 43261
subst 43245 43241 42624 43260 43262
spec 12205 4579 12207
subst 43240 43242 42625 43263 43264
refl 43237
law 43266
subst 43239 43232 42625 43265 43267
+ 1 43234
= 43235 43269
refl 43233
law 43271
subst 43270 12189 12186 12209 43272
subst 43236 43237 43197 43268 43273
* 12190 25
+ 12191 12203
= 43275 43276
* 4569 8
* 4569 5
* 4569 1
+ 43279 43280
= 43278 43281
all 43282
spec 74 870 5258
spec 43283 5 43284
spec 43277 4579 43285
subst 43231 43233 43197 43274 43286
refl 43228
law 43288
subst 43230 43222 43197 43287 43289
+ 1 43225
= 43226 43291
refl 43223
law 43293
subst 43292 42943 42933 42948 43294
subst 43227 43228 43198 43290 43295
* 43049 1
+ 59 12203
= 43297 43298
spec 79 870 42146
spec 43299 42679 43300
subst 43196 43223 43198 43296 43301
subst 43196 43198 43054 43221 43302
refl 43193
law 43304
subst 43195 43187 43054 43303 43305
+ 1 43190
= 43191 43307
= 43189 1
* 51 4579
+ 749 43310
* 51 5111
+ 10019 43312
= 43313 1
+ 5 43310
+ 17 43312
= 43316 25
spec 56 4579 5258
refl 43315
law 43319
subst 43317 43310 4579 43318 43320
+ 1 43312
= 43313 43322
refl 43311
law 43324
subst 43323 749 5 34945 43325
subst 43314 43315 42679 43321 43326
* 51 25
+ 10019 55
= 43328 43329
spec 34799 5 34800
spec 43330 4579 43331
subst 43309 43311 42679 43327 43332
refl 43188
law 43334
subst 43308 43186 42679 43333 43335
subst 43192 43193 43055 43306 43336
* 43050 1
+ 55 43297
= 43338 43339
spec 13398 43046 13399
spec 43340 42679 43341
subst 43052 43188 43055 43337 43342
subst 43052 43055 42977 43185 43343
* 43047 475
* 43050 4438
= 43346 43338
refl 43345
law 43348
subst 43347 475 42679 42955 43349
* 1 4438
= 42620 43351
= 696 1
+ 43046 51
+ 43049 51
= 43355 1
+ 51 870
+ 1 43357
+ 5 246
= 43359 33328
spec 34 1 5258
spec 33 51 43361
spec 43360 870 43362
+ 870 51
+ 1 43364
+ 12190 51
+ 5 43366
= 43367 8
+ 12190 1
+ 1 12190
= 43369 43370
spec 15 870 5258
spec 43371 51 43372
refl 43365
law 43374
subst 43368 43364 43357 43373 43375
+ 43049 1
+ 5 43369
= 43377 43378
spec 22 870 42029
spec 43379 51 43380
subst 43356 43365 43358 43376 43381
subst 43356 43358 43047 43363 43382
s 43046
= 1 43355
+ 43046 0
s 43386
+ 43049 0
s 43388
= 43389 208
add0 43046
law 43391
refl 43387
law 43393
subst 43390 43386 43046 43392 43394
addS 43046 0
law 43396
subst 43356 43387 43384 43395 43397
refl 43354
law 43399
subst 43385 43354 43384 43398 43400
= 696 208
= 598 1
* 5405 1
* 13407 5
= 43405 1
+ 55 268
+ 749 4345
= 43408 1
+ 1 268
+ 5 4345
= 43411 8
refl 43410
law 43413
subst 43412 268 870 12211 43414
+ 1 4345
= 43408 43416
refl 43407
law 43418
subst 43417 55 1 13387 43419
subst 43409 43410 43046 43415 43420
* 13407 1
+ 55 3772
= 43422 43423
spec 13398 127 13399
spec 43424 1 43425
subst 43406 43407 43046 43421 43426
= 598 64
refl 318
law 43429
subst 43428 313 5405 9195 43430
subst 43403 43404 43046 43427 43431
refl 474
law 43433
subst 43402 318 43046 43432 43434
subst 43353 43384 43354 43401 43435
subst 43353 43354 43047 43383 43436
refl 476
law 43438
subst 43352 474 43047 43437 43439
subst 43045 43345 43048 43350 43440
subst 43045 43048 42977 43344 43441
refl 477
law 43443
subst 43044 476 42977 43442 43444
subst 42622 42978 42631 43043 43445
subst 42622 42631 481 42973 43446
gen 43447
gen 43448
gen 43449
gen 43450
mp 486 42619 43451
intro 43452
imp 453 41507
all 43454
imp 43455 89
all 43456
imp 43457 89
imp 219 43458
all 43459
spec 43459 1 5258
mp 107 43461 11583
intro 43462
imp 317 41507
all 43464
imp 43465 89
all 43466
imp 43467 89
imp 409 43468
imp 43459 43469
all 43470
imp 1102 464
all 43472
imp 43473 89
all 43474
imp 43475 89
imp 112 43476
ind 43459
s 15672
* 43479 1
* 333 0
s 43481
= 43480 43482
imp 43483 89
all 43484
imp 43485 89
imp 1102 43486
all 43487
spec 43474 0 5258
mp 43488 43489 38431
intro 43490
intro 43491
mp 43477 43478 43492
spec 40799 5 40800
mp 117 43494 40802
mp 409 43495 5258
mp 219 5258 43496
* 29682 17
s 43498
= 41517 43499
imp 43500 89
all 43501
imp 43502 89
imp 9363 43503
all 43504
imp 43505 89
all 43506
imp 43507 89
* 414 5
= 43509 41685
imp 43510 89
all 43511
imp 43512 89
imp 43513 89
all 43514
* 544 5
= 43516 41696
imp 43517 89
all 43518
imp 43519 89
imp 43520 89
all 43521
imp 43522 89
imp 4405 43523
imp 10320 43524
imp 40332 43525
imp 5212 43526
imp 15663 5390
imp 259 43528
all 43529
* 715 5
s 41721
= 43531 43532
imp 43533 89
all 43534
imp 43535 89
imp 43536 89
all 43537
imp 43538 89
imp 409 43539
imp 14818 43540
imp 43530 43541
imp 5404 43542
all 43543
imp 393 5435
imp 259 43545
all 43546
* 963 5
* 39315 1
s 43549
= 43548 43550
imp 43551 89
all 43552
imp 43553 89
imp 43554 89
all 43555
imp 43556 89
imp 409 43557
imp 405 43558
imp 43547 43559
imp 5449 43560
all 43561
all 43562
spec 430 127 5258
spec 43563 17 43564
spec 43544 17 43565
spec 43527 5 43566
mp 389 43567 5258
mp 401 43568 5258
spec 107 17 5258
mp 10265 43569 43570
mp 985 43571 5258
* 41825 17
s 43573
= 41853 43574
imp 43575 89
all 43576
imp 43577 89
imp 2899 43578
all 43579
imp 43580 89
all 43581
imp 43582 89
* 40556 1
* 40587 17
s 43585
= 43584 43586
imp 43587 89
all 43588
imp 43589 89
imp 2730 43590
all 43591
imp 43592 89
all 43593
imp 43594 89
* 142 43574
+ 43596 17
* 41825 43597
s 43598
= 41853 43599
imp 43600 89
all 43601
imp 43602 89
imp 2899 43603
all 43604
* 17 41685
+ 43606 1
spec 43593 43607 5258
* 963 1
= 43609 5
imp 43610 89
all 43611
imp 43612 89
s 41925
* 41565 43614
* 127 43614
+ 43616 5
* 29682 43617
s 43618
= 1 43599
* 41825 1
s 43621
* 142 43622
+ 43623 1
* 41825 43624
s 43625
* 41827 43622
= 43626 43627
* 40587 1
s 43629
* 5 43630
+ 43631 1
* 40587 43632
s 43633
* 40587 5
s 43635
* 43636 43630
= 43634 43637
all 43638
spec 441 29682 5258
spec 43639 127 43640
spec 43628 5 43641
refl 43619
law 43643
subst 43620 43619 43615 43642 43644
imp 4890 89
* 41827 43574
= 41853 43647
imp 43648 89
all 43649
imp 43650 89
* 40587 394
s 43652
= 43609 43653
imp 43654 89
all 43655
imp 43656 89
* 43653 5
= 43609 43658
imp 43659 89
all 43660
imp 43661 89
imp 43657 43662
= 41777 17
imp 43664 89
all 43665
imp 43666 89
= 41777 69
imp 43668 89
all 43669
imp 43670 89
imp 43667 43671
all 43672
* 208 542
s 43674
spec 279 43675 5258
spec 43673 41565 43676
spec 43663 43614 43677
= 43584 43653
imp 43679 89
all 43680
imp 43681 89
imp 2502 43682
spec 43683 1 5258
spec 224 142 29972
spec 281 142 14828
mp 2899 43686 5258
mp 6363 43685 43687
mp 43646 43688 5258
mp 2755 43684 43689
mp 41857 43678 43690
mp 43651 5258 43691
intro 43692
* 40587 127
s 43694
* 43653 43695
= 43584 43696
imp 43697 89
all 43698
imp 43699 89
subst 4655 1 142 5258 5577
* 764 720
s 43702
* 43703 1
= 43704 5
imp 43705 89
all 43706
imp 43707 89
* 43614 41565
= 1 43647
* 41827 1
* 1 41827
= 43711 43712
spec 66 41565 5258
spec 43713 43614 43714
refl 43615
law 43716
subst 43710 43615 43709 43715 43717
* 39285 1
= 43719 43574
imp 43720 89
all 43721
imp 43722 89
= 43704 43695
imp 43724 89
all 43725
imp 43726 89
* 43695 5
= 43704 43728
imp 43729 89
all 43730
imp 43731 89
imp 43727 43732
* 1297 968
s 43734
* 43735 1
= 43736 17
imp 43737 89
all 43738
imp 43739 89
= 43736 69
imp 43741 89
all 43742
imp 43743 89
imp 43740 43744
all 43745
spec 279 39256 5258
spec 43746 43614 43747
spec 43733 41565 43748
* 39256 17
= 43750 43614
spec 43721 17 5258
mp 43751 43752 5258
intro 43753
mp 43723 43749 43754
subst 43708 43709 43615 43718 43755
subst 43700 142 1 43701 43756
mp 43651 5258 43757
intro 43758
mp 43646 43693 43759
intro 43760
dne 43761
subst 43613 43615 43619 43645 43762
intro 43763
gen 43764
mp 43605 43608 43765
intro 43766
mp 43595 5258 43767
intro 43768
gen 43769
mp 43512 5258 43770
intro 43771
dne 43772
mp 43583 5258 43773
intro 43774
gen 43775
mp 43515 43572 43776
intro 43777
dne 43778
mp 43508 5258 43779
intro 43780
gen 43781
mp 43457 43497 43782
intro 43783
dne 43784
intro 43785
intro 43786
gen 43787
mp 43471 43493 43788
mp 43460 43463 43789
intro 43790
intro 43791
gen 43792
gen 43793
mp 473 43453 43794
intro 43795
s 163
* 17 43797
+ 43798 5
* 127 43799
s 43800
= 43801 1
* 17 17
* 5 43803
* 1 43804
+ 5936 6283
+ 43805 43806
+ 51 43807
s 378
* 43809 43797
= 1 43810
= 43810 1
+ 51 6283
+ 51 5936
* 43813 43814
+ 51 4579
+ 51 3565
* 43816 43817
= 43818 1
+ 43805 6283
+ 43814 43820
* 5 42624
+ 43822 4579
+ 43817 43823
= 43824 1
+ 5936 43820
+ 51 43826
+ 3565 43823
+ 51 43828
= 43829 246
+ 43822 1
+ 3565 43831
+ 43822 13357
= 43832 43833
+ 4574 8
+ 4574 1
+ 5 43836
= 43835 43837
all 43838
spec 34 5936 5258
spec 43839 43805 43840
spec 43834 6283 43841
refl 43827
law 43843
subst 43830 43826 43807 43842 43844
+ 43817 1
+ 51 13357
= 43846 43847
spec 33330 5936 33331
spec 43848 43820 43849
subst 43825 43827 43808 43845 43850
* 51 43814
* 6283 43814
+ 43852 43853
* 51 43817
* 4579 43817
+ 43855 43856
= 43857 1
+ 43814 43853
+ 43817 43856
= 43860 43846
= 43856 1
+ 6283 43805
+ 4579 1
+ 1 4579
= 43864 43865
spec 15 6283 5258
spec 43866 43805 43867
* 6283 5936
+ 42891 43869
* 4579 51
* 4579 3565
+ 43871 43872
= 43873 1
+ 6283 43869
+ 4579 43872
= 43876 43864
= 43872 1
* 1 43803
* 5 43879
* 5 42623
* 17 43881
= 43882 1
* 64 43803
spec 12220 43803 12221
* 59 43803
* 69 42623
* 1 42623
= 43887 43888
refl 43886
law 43890
subst 43889 59 64 6312 43891
= 1 43887
spec 84 43803 25969
subst 43893 43886 43880 43894 43891
subst 43883 43886 43884 43892 43895
subst 43883 43884 43805 43885 43896
* 17 5936
* 5 43898
* 127 3565
* 17 43900
= 43901 70
= 43900 1
* 5936 17
spec 14633 17 14634
* 70 17
* 163 127
= 43907 870
refl 43906
law 43909
subst 43908 70 5936 5940 43910
= 1 43907
spec 14510 17 14644
subst 43912 43906 43898 43913 43910
subst 43903 43906 43904 43911 43914
subst 43903 43904 43879 43905 43915
refl 43899
law 43917
subst 43902 43898 43879 43916 43918
spec 16386 5936 16387
subst 43878 43899 43880 43919 43920
subst 43878 43880 43805 43897 43921
refl 43875
law 43923
subst 43877 43869 43805 43922 43924
+ 1 43872
= 43873 43926
spec 53 6283 5258
refl 43870
law 43929
subst 43927 42891 6283 43928 43930
subst 43874 43875 43863 43925 43931
* 4579 246
+ 43871 14626
= 43933 43934
* 5111 8
+ 14498 14654
= 43936 43937
all 43938
spec 74 6283 5258
spec 43939 51 43940
spec 43935 5936 43941
subst 43862 43870 43863 43932 43942
subst 43862 43863 43820 43868 43943
refl 43859
law 43945
subst 43861 43853 43820 43944 43946
+ 1 43856
= 43857 43948
= 43855 1
* 51 5936
+ 27844 43951
* 51 3565
+ 27844 43953
= 43954 1
+ 51 43951
+ 51 43953
= 43957 246
spec 56 5936 5258
refl 43956
law 43960
subst 43958 43951 5936 43959 43961
+ 1 43953
= 43954 43963
refl 43952
law 43965
subst 43964 27844 51 27845 43966
subst 43955 43956 43814 43962 43967
* 51 246
+ 27844 55
= 43969 43970
spec 34799 51 34800
spec 43971 5936 43972
subst 43950 43952 43814 43968 43973
refl 43854
law 43975
subst 43949 43852 43814 43974 43976
subst 43858 43859 43821 43947 43977
* 43816 1
+ 55 14626
= 43979 43980
spec 13398 6283 13399
spec 43981 43814 43982
subst 43819 43854 43821 43978 43983
subst 43819 43821 43808 43851 43984
* 43813 432
* 43816 43797
= 43987 43979
= 43797 1
+ 5936 51
+ 1 3565
= 13357 43991
spec 15 5936 5258
spec 43992 51 43993
s 5936
+ 3565 51
= 1 43996
= 43996 1
+ 5936 0
s 43999
+ 3565 0
s 44001
= 44002 208
add0 5936
law 44004
refl 44000
law 44006
subst 44003 43999 5936 44005 44007
addS 5936 0
law 44009
subst 43998 44000 43995 44008 44010
refl 43990
law 44012
subst 43997 43990 43995 44011 44013
= 43797 208
refl 432
law 44016
subst 44015 70 5936 5940 44017
subst 43989 43995 43990 44014 44018
subst 43989 43990 43814 43994 44019
refl 43986
law 44021
subst 43988 432 43814 44020 44022
* 1 43797
= 43810 44024
= 43809 1
+ 6283 51
spec 43866 51 43867
s 6283
+ 4579 51
= 1 44030
= 44030 1
+ 6283 0
s 44033
+ 4579 0
s 44035
= 44036 208
add0 6283
law 44038
refl 44034
law 44040
subst 44037 44033 6283 44039 44041
addS 6283 0
law 44043
subst 44032 44034 44029 44042 44044
refl 44027
law 44046
subst 44031 44027 44029 44045 44047
= 43809 208
refl 437
law 44050
subst 44049 69 6283 13849 44051
subst 44026 44029 44027 44048 44052
subst 44026 44027 43813 44028 44053
refl 438
law 44055
subst 44025 437 43813 44054 44056
subst 43812 43986 43815 44023 44057
subst 43812 43815 43808 43985 44058
subst 43811 438 43808 44059 44056
+ 43807 51
+ 3565 4579
+ 43822 44062
+ 44063 51
= 44064 1
+ 51 43806
+ 43805 44066
+ 43822 246
+ 51 43831
= 44068 44069
* 17 42644
+ 44071 8
+ 44071 1
+ 5 44073
= 44072 44074
all 44075
spec 34 43805 5258
spec 44076 51 44077
spec 44070 43806 44078
+ 43806 51
+ 43805 44080
+ 44062 51
+ 43822 44082
= 44083 43831
= 44082 1
+ 5936 43813
+ 3565 246
= 44087 43847
spec 43839 51 43840
spec 44088 6283 44089
+ 5936 44027
+ 3565 44030
= 44092 13357
refl 44091
law 44094
subst 44093 44027 43813 44028 44095
+ 44062 1
+ 3565 43864
= 44097 44098
+ 4574 5
+ 44100 1
= 44101 43835
all 44102
spec 23 5936 5258
spec 44103 6283 44104
spec 44099 51 44105
subst 44085 44091 44086 44096 44106
subst 44085 44086 44066 44090 44107
refl 44081
law 44109
subst 44084 44080 44066 44108 44110
+ 44063 1
+ 43822 44097
= 44112 44113
+ 44071 5
+ 44115 1
= 44116 44072
all 44117
spec 23 43805 5258
spec 44118 43806 44119
spec 44114 51 44120
subst 44065 44081 44067 44111 44121
subst 44065 44067 43808 44079 44122
s 43807
= 1 44064
+ 43807 0
s 44126
+ 44063 0
s 44128
= 44129 208
add0 43807
law 44131
refl 44127
law 44133
subst 44130 44126 43807 44132 44134
addS 43807 0
law 44136
subst 44065 44127 44124 44135 44137
refl 44061
law 44139
subst 44125 44061 44124 44138 44140
= 43801 208
= 43800 1
* 1 6283
+ 44144 5
+ 1 44145
* 17 44146
* 5 4579
+ 44148 17
+ 5 44149
* 127 44150
= 44151 1
* 17 44145
+ 70 44153
* 127 44149
+ 163 44155
= 44156 1
+ 5936 44153
+ 3565 44155
= 44159 13357
= 44155 1
* 17 44144
+ 44162 69
* 127 44148
+ 44164 378
= 44165 1
+ 43805 69
+ 43822 378
= 44168 43831
refl 44167
law 44170
subst 44169 69 6283 13849 44171
+ 1 378
= 44165 44173
= 44164 1
* 17 6283
* 1 44176
* 5 43241
= 44178 59
= 43241 1
* 6283 17
spec 16386 17 16387
* 69 17
= 43247 870
refl 44183
law 44185
subst 44184 69 6283 13849 44186
= 1 43247
spec 16396 17 16397
subst 44188 44183 44176 44189 44186
subst 44180 44183 44181 44187 44190
subst 44180 44181 43804 44182 44191
refl 44177
law 44193
subst 44179 44176 43804 44192 44194
* 5936 6283
spec 14633 6283 14634
* 70 6283
* 163 4579
= 44199 14593
refl 44198
law 44201
subst 44200 70 5936 5940 44202
= 1 44199
spec 14510 6283 14644
subst 44204 44198 44162 44205 44202
subst 44175 44198 44196 44203 44206
subst 44175 44196 44177 44197 44207
subst 44175 44177 43805 44195 44208
refl 44163
law 44210
subst 44174 44162 43805 44209 44211
subst 44166 44167 43820 44172 44212
+ 44148 1
* 127 44214
+ 44164 268
= 44215 44216
spec 6554 44144 6555
spec 44217 5 44218
subst 44161 44163 43820 44213 44219
refl 44158
law 44221
subst 44160 44153 43820 44220 44222
+ 1 44155
= 44156 44224
refl 44154
law 44226
subst 44225 70 5936 5940 44227
subst 44157 44158 43826 44223 44228
spec 6550 44145 6556
subst 44152 44154 43826 44229 44230
subst 44152 43826 43807 43842 44231
= 43800 268
= 43799 1
+ 44145 1
+ 44149 5
= 44236 1
+ 44144 13
+ 44148 8
+ 5 44214
= 44239 44240
* 17 5111
+ 44242 8
+ 44242 1
+ 5 44244
= 44243 44245
all 44246
spec 34 44144 5258
spec 44247 1 44248
spec 44241 5 44249
+ 44144 8
+ 44148 18
= 44252 44214
refl 44251
law 44254
subst 44253 8 13 16618 44255
+ 44149 1
+ 44148 25
= 44257 44258
+ 44242 5
+ 44260 1
= 44261 44243
all 44262
spec 23 44144 5258
spec 44263 5 44264
spec 44259 1 44265
subst 44237 44251 44238 44256 44266
subst 44237 44238 44146 44250 44267
= 43799 13
= 43798 1
* 5 43814
* 17 43817
= 44272 1
+ 5 44144
spec 6094 44144 6095
* 5 5936
+ 13457 44276
* 17 3565
+ 5850 44278
= 44279 1
+ 5 44276
+ 17 44278
= 44282 25
= 44278 1
* 64 17
spec 12220 17 12221
* 59 17
* 69 127
= 44288 870
refl 44287
law 44290
subst 44289 59 64 6312 44291
= 1 44288
spec 84 17 25969
subst 44293 44287 44276 44294 44291
subst 44284 44287 44285 44292 44295
subst 44284 44285 44144 44286 44296
refl 44281
law 44298
subst 44283 44276 44144 44297 44299
+ 1 44278
= 44279 44301
refl 44277
law 44303
subst 44302 13457 5 42098 44304
subst 44280 44281 44274 44300 44305
spec 42105 5936 42106
subst 44273 44277 44274 44306 44307
subst 44273 44274 44145 44275 44308
= 43798 70
refl 433
law 44311
subst 44310 432 43814 44020 44312
subst 44270 44271 44145 44309 44313
refl 434
law 44315
subst 44269 433 44145 44314 44316
subst 44234 44235 44146 44268 44317
refl 435
law 44319
subst 44233 434 44146 44318 44320
subst 44143 44147 43807 44232 44321
refl 436
law 44323
subst 44142 435 43807 44322 44324
subst 43802 44124 44061 44141 44325
subst 43802 44061 43808 44123 44326
subst 43802 43808 438 44060 44327
gen 44328
gen 44329
gen 44330
mp 442 43796 44331
intro 44332
* 28652 5
* 39256 1
s 44335
= 44334 44336
imp 44337 89
all 44338
imp 44339 89
imp 44340 89
all 44341
imp 44342 89
= 58 394
imp 44344 89
all 44345
spec 40331 208 5258
spec 250 1 5258
mp 250 44347 44348
spec 14835 127 14836
+ 208 5
= 44351 17
spec 451 5 5258
+ 6 17
= 44354 1
+ 51 13
+ 183 5
= 1 44357
= 44357 1
+ 5213 5
= 44360 1
+ 51 18
= 44362 246
refl 33328
law 44364
subst 44363 8 13 16618 44365
= 11488 13250
spec 33330 5 33331
spec 44367 1 44368
subst 44361 33328 44356 44366 44369
= 44357 13
refl 7
law 44372
subst 44371 6 5160 6116 44373
subst 44359 11475 44356 44370 44374
subst 44358 7 44356 44375 44373
+ 246 5
spec 33330 1 33331
spec 33329 5 44378
= 44354 42
refl 44351
law 44381
subst 44380 208 246 7619 44382
subst 44355 44377 44356 44379 44383
subst 44355 44356 7 44376 44384
subst 44355 7 17 5258 44385
mp 44352 44353 44386
intro 44387
mp 453 44350 44388
mp 2226 44389 5258
mp 4405 44349 44390
* 29824 5
s 43719
= 44392 44393
imp 44394 89
all 44395
imp 44396 89
imp 44397 89
all 44398
imp 44399 89
* 28652 1
* 28651 28651
* 28651 44402
s 44403
= 44401 44404
imp 44405 89
all 44406
= 246 28651
imp 44408 89
all 44409
imp 44410 89
spec 376 410 5258
spec 32682 394 32683
mp 15619 44413 32685
mp 5404 44414 5258
mp 44411 44412 44415
* 593 720
s 44417
* 44418 5
s 43704
= 44419 44420
imp 44421 89
all 44422
imp 44423 89
imp 44424 89
all 44425
imp 44426 89
* 591 29823
* 13710 44428
+ 44429 5
* 29824 44430
= 44431 44393
imp 44432 89
all 44433
imp 44434 89
* 313 28651
* 6037 44436
+ 44437 1
spec 44425 44438 5258
* 28652 44438
* 39256 44437
s 44441
= 44440 44442
spec 44433 44437 5258
= 44431 1
* 28652 44437
+ 44446 44401
* 29824 44429
+ 44448 44392
= 44449 1
+ 44446 44404
* 29823 29823
* 29823 44452
s 44453
+ 44448 44454
= 44455 1
* 543 44437
s 44457
+ 44446 44458
* 28704 44429
s 44460
+ 44448 44461
= 44462 1
+ 28652 543
* 44464 44437
s 44465
+ 29824 28704
* 44467 44429
s 44468
* 1 44429
s 44470
= 44469 44471
= 1 39285
= 39285 1
+ 313 183
* 44475 542
s 44476
+ 591 313
* 44478 549
s 44479
= 44480 1
+ 28651 543
s 44482
= 1 44467
+ 29824 1
+ 29823 1
s 44486
= 44485 44487
spec 11 28651 5258
spec 44488 543 44489
refl 44464
law 44491
subst 44484 44464 44483 44490 44492
= 44480 208
* 44478 1
+ 601 318
= 44495 44496
+ 593 5
* 44498 1
+ 32799 59
= 44499 44500
all 44501
spec 80 313 5258
spec 44502 183 44503
spec 44497 542 44504
refl 44477
law 44506
subst 44494 44476 44482 44505 44507
subst 44481 44483 44464 44493 44508
s 16267
= 39285 44510
s 1929
= 1 44478
addS 313 17
law 44514
refl 44475
law 44516
subst 44513 44475 44512 44515 44517
= 593 208
+ 591 127
= 1 44520
refl 1929
law 44522
subst 44521 1929 142 5258 44523
refl 591
law 44525
subst 44519 142 1929 44524 44526
subst 42228 44512 44475 44518 44527
refl 39256
law 44529
subst 44511 591 44475 44528 44530
subst 44474 44477 44464 44509 44531
subst 44473 39256 44464 44532 44530
refl 44466
law 44534
subst 44472 44464 39256 44533 44535
+ 44446 44457
s 44537
+ 44448 44460
s 44539
= 44540 208
= 1 44468
* 44467 1
* 29824 1
* 28704 1
+ 44544 44545
= 44543 44546
+ 44418 5
* 44548 1
* 44418 1
+ 44550 59
= 44549 44551
all 44552
spec 80 28652 5258
spec 44553 543 44554
spec 44547 44437 44555
refl 44465
law 44557
subst 44542 44465 44537 44556 44558
refl 44538
law 44560
subst 44541 44537 44465 44559 44561
addS 44446 44457
law 44563
subst 44463 44538 44466 44562 44564
subst 44463 44466 44442 44536 44565
+ 44448 208
= 44455 44567
= 1 44460
= 44460 1
* 183 6037
* 542 44436
* 44571 44572
* 549 44428
* 1 44574
= 44575 44453
* 313 13710
= 1 44577
= 44577 1
* 313 1124
* 591 37362
= 44581 601
refl 44580
law 44583
subst 44582 1124 542 5258 44584
+ 44148 3565
+ 6283 44586
+ 5 44587
= 1 44581
= 44581 1
+ 5 6283
* 5405 44591
* 13407 42626
= 44593 1
+ 44591 44586
+ 42626 1
+ 17 43864
= 44596 44597
spec 13269 6283 13270
spec 44598 44586 44599
* 51 44591
* 127 44591
+ 44601 44602
* 51 42626
* 142 42626
+ 44604 44605
= 44606 1
+ 44591 44602
+ 42626 44605
= 44609 44596
= 44605 1
+ 3565 44148
+ 1 4574
= 43836 44613
spec 15 3565 5258
spec 44614 44148 44615
* 127 6283
+ 163 44617
* 142 4579
+ 161 44619
= 44620 1
+ 3565 44617
+ 4574 44619
= 44623 43836
= 44619 1
* 5 378
* 17 4437
= 44627 70
refl 44626
law 44629
subst 44628 378 4579 14602 44630
* 3565 17
spec 14507 17 14513
* 163 17
* 161 127
= 44635 870
refl 44634
law 44637
subst 44636 163 3565 12199 44638
= 1 44635
spec 14522 17 14528
subst 44640 44634 44617 44641 44638
subst 44625 44634 44632 44639 44642
subst 44625 44632 44626 44633 44643
subst 44625 44626 44148 44631 44644
refl 44622
law 44646
subst 44624 44617 44148 44645 44647
+ 1 44619
= 44620 44649
refl 44618
law 44651
subst 44650 163 3565 12199 44652
subst 44621 44622 44612 44648 44653
* 142 25
+ 161 3772
= 44655 44656
spec 18720 5 18721
spec 44657 6283 44658
subst 44611 44618 44612 44654 44659
subst 44611 44612 44586 44616 44660
refl 44608
law 44662
subst 44610 44602 44586 44661 44663
+ 1 44605
= 44606 44665
= 44604 1
* 51 6283
+ 749 44668
+ 10019 43310
= 44670 1
+ 5 44668
+ 17 43310
= 44673 25
spec 56 6283 5258
refl 44672
law 44676
subst 44674 44668 6283 44675 44677
+ 1 43310
= 44670 44679
refl 44669
law 44681
subst 44680 749 5 34945 44682
subst 44671 44672 44591 44678 44683
spec 43330 6283 43331
subst 44667 44669 44591 44684 44685
refl 44603
law 44687
subst 44666 44601 44591 44686 44688
subst 44607 44608 44595 44664 44689
spec 43424 44591 43425
subst 44594 44603 44595 44690 44691
subst 44594 44595 44588 44600 44692
* 5405 1124
* 13407 37362
= 44695 43422
= 37362 1
* 5213 5
* 5405 17
= 44699 1
+ 749 69
+ 10019 378
= 44702 1
+ 5 69
+ 17 378
= 44705 25
refl 44704
law 44707
subst 44706 69 6283 13849 44708
= 44702 44173
refl 44701
law 44711
subst 44710 749 5 34945 44712
subst 44703 44704 44591 44709 44713
= 43404 43407
spec 13398 17 13399
spec 44715 5 44716
subst 44700 44701 44591 44714 44717
= 37362 5936
refl 1124
law 44720
subst 44719 183 5213 7653 44721
subst 44697 44698 44591 44718 44722
refl 44694
law 44724
subst 44696 1124 44591 44723 44725
* 1 37362
= 44581 44727
subst 44728 313 5405 9195 44584
subst 44590 44694 44592 44726 44729
subst 44590 44592 44588 44693 44730
subst 44589 44580 44588 44731 44584
+ 5 3565
* 5213 44733
+ 17 4574
* 5405 44735
= 44736 1
+ 6283 44148
+ 44733 44738
+ 4579 44242
+ 44735 44740
= 44741 1
+ 3565 44738
+ 5 44743
+ 4574 44740
+ 17 44745
= 44746 25
= 44745 1
+ 6283 44612
+ 4574 44242
+ 4579 44750
= 44751 43864
refl 44749
law 44753
subst 44752 44612 44586 44616 44754
+ 4574 43864
+ 4579 43836
= 44756 44757
+ 1018 8
+ 5 6703
= 44759 44760
all 44761
spec 34 3565 5258
spec 44762 6283 44763
spec 44758 44148 44764
subst 44748 44749 44587 44755 44765
refl 44744
law 44767
subst 44747 44743 44587 44766 44768
+ 44735 1
+ 17 43836
= 44770 44771
spec 13269 3565 13270
spec 44772 44738 44773
subst 44742 44744 44588 44769 44774
* 51 44733
* 17 44733
+ 44776 44777
* 51 44735
* 127 44735
+ 44779 44780
= 44781 1
+ 44733 44777
+ 44735 44780
= 44784 44770
= 44780 1
+ 69 44278
* 127 4574
+ 378 44788
= 44789 1
+ 6283 44278
+ 4579 44788
= 44792 43864
= 44788 1
* 6283 127
spec 16386 127 16387
* 378 142
= 44797 12196
refl 44288
law 44799
subst 44798 69 6283 13849 44800
= 1 44797
spec 16396 127 16397
subst 44802 44288 44278 44803 44800
subst 44794 44288 44795 44801 44804
subst 44794 44795 44148 44796 44805
refl 44791
law 44807
subst 44793 44278 44148 44806 44808
+ 1 44788
= 44789 44810
refl 44787
law 44812
subst 44811 69 6283 13849 44813
subst 44790 44791 44738 44809 44814
* 127 25
+ 378 268
= 44816 44817
spec 6554 5 6555
spec 44818 3565 44819
subst 44786 44787 44738 44815 44820
refl 44783
law 44822
subst 44785 44777 44738 44821 44823
+ 1 44780
= 44781 44825
= 44779 1
+ 749 43953
* 51 4574
+ 10019 44829
= 44830 1
+ 5 43953
+ 17 44829
= 44833 25
spec 56 3565 5258
refl 44832
law 44836
subst 44834 43953 3565 44835 44837
+ 1 44829
= 44830 44839
refl 44828
law 44841
subst 44840 749 5 34945 44842
subst 44831 44832 44733 44838 44843
spec 43330 3565 43331
subst 44827 44828 44733 44844 44845
refl 44778
law 44847
subst 44826 44776 44733 44846 44848
subst 44782 44783 44739 44824 44849
spec 44715 44733 44716
subst 44737 44778 44739 44850 44851
subst 44737 44739 44588 44775 44852
* 5213 6037
* 5405 13710
= 44855 43404
= 13710 1
* 5405 5
* 13407 17
= 44859 1
+ 749 163
+ 10019 161
= 44862 1
+ 5 163
+ 17 161
= 44865 25
refl 44864
law 44867
subst 44866 163 3565 12199 44868
+ 1 161
= 44862 44870
refl 44861
law 44872
subst 44871 749 5 34945 44873
subst 44863 44864 44733 44869 44874
spec 43424 5 43425
subst 44860 44861 44733 44875 44876
= 13710 5936
refl 6037
law 44879
subst 44878 313 5405 9195 44880
subst 44857 44858 44733 44877 44881
refl 44854
law 44883
subst 44856 6037 44733 44882 44884
* 1 13710
= 44577 44886
refl 44571
law 44888
subst 44887 183 5213 7653 44889
subst 44579 44854 44734 44885 44890
subst 44579 44734 44588 44853 44891
subst 44579 44588 44580 44732 44892
subst 44579 44580 28651 44585 44893
subst 44578 44571 28651 44894 44889
* 29823 1
= 44896 44453
= 1 44574
= 44574 1
* 542 313
* 44900 28651
* 549 591
* 44902 29823
* 1 29823
= 44903 44904
spec 16268 313 16269
refl 44901
law 44907
subst 44905 44900 28651 44906 44908
= 1 44903
* 44902 1
* 549 601
= 44911 44912
spec 16294 313 16295
spec 44913 28651 44914
subst 44910 44901 44572 44915 44908
subst 44899 44901 44402 44909 44916
refl 44572
law 44918
subst 44898 44572 44402 44917 44919
refl 44403
law 44921
subst 44897 44402 44572 44920 44922
subst 44576 28651 44571 44895 44923
* 13710 1
* 28704 44925
* 44577 5275
= 44926 44927
* 39240 59
* 598 5324
= 44929 44930
all 44931
* 13728 59
* 843 70
= 44933 44934
all 44935
all 44936
spec 384 183 5258
spec 44937 542 44938
spec 44932 6037 44939
spec 44928 44436 44940
subst 44570 44573 44403 44924 44941
refl 44457
law 44943
subst 44569 44457 44403 44942 44944
refl 44451
law 44946
subst 44568 44403 44457 44945 44947
subst 44456 44459 44442 44566 44948
+ 44448 1
= 44449 44950
refl 44447
law 44952
subst 44951 44401 44404 5258 44953
subst 44450 44451 44442 44949 44954
+ 44429 1
* 29824 44956
+ 44448 44544
= 44957 44958
* 44418 8
+ 44419 44550
= 44960 44961
all 44962
spec 74 28652 5258
spec 44963 44437 44964
spec 44959 1 44965
subst 44445 44447 44442 44955 44966
mp 44443 44444 44967
intro 44968
mp 44435 44439 44969
intro 44970
mp 44427 5258 44971
intro 44972
gen 44973
mp 44407 44416 44974
intro 44975
dne 44976
mp 44400 5258 44977
intro 44978
gen 44979
mp 44346 44391 44980
intro 44981
dne 44982
mp 44343 5258 44983
intro 44984
gen 44985
mp 408 5258 44986
intro 44987
dne 44988
intro 44989
intro 44990
intro 44991
intro 44992
gen 44993
gen 44994
gen 44995
gen 44996
mp 431 44333 44997
intro 44998
* 4437 69
= 45000 1
* 127 83
* 127 69
* 142 45003
= 45004 1
* 127 12219
* 161 163
= 1 45007
spec 14522 70 14528
refl 380
law 45010
subst 45008 380 45006 45009 45011
= 45004 3772
= 45003 1
* 17 163
= 1 45015
= 45015 1
= 45015 70
refl 12219
law 45019
subst 45018 70 5936 5940 45020
subst 45017 44276 44144 44297 45021
subst 45016 12219 44144 45022 45020
* 17 64
= 44617 1
* 1 69
= 44626 59
refl 45026
law 45028
subst 45027 69 6283 13849 45029
* 5936 5
spec 14633 5 14634
* 70 5
= 44634 5936
refl 45033
law 45035
subst 45034 70 5936 5940 45036
= 1 44634
spec 14510 5 14644
subst 45038 45033 45024 45039 45036
subst 45025 45033 45031 45037 45040
subst 45025 45031 45026 45032 45041
subst 45025 45026 44144 45030 45042
= 45003 268
refl 83
law 45045
subst 45044 59 64 6312 45046
subst 45014 45024 44144 45043 45047
subst 45014 44144 12219 45023 45048
refl 45002
law 45050
subst 45013 83 12219 45049 45051
subst 45005 45006 380 45012 45052
spec 43255 59 43256
subst 45001 45002 380 45053 45054
gen 45055
gen 45056
gen 45057
gen 45058
mp 385 44999 45059
intro 45060
* 17 43803
s 45062
= 1877 45063
imp 45064 89
all 45065
imp 45066 89
s 59
* 6 45068
= 45069 371
spec 45065 45068 5258
s 64
* 208 45072
* 1 1
* 1 45074
s 45075
= 45073 45076
* 6 5
s 45078
* 10437 45079
= 45080 1
+ 45074 45075
+ 45074 45082
+ 45074 45083
+ 1 45084
+ 1 45085
+ 1 45086
+ 51 45087
+ 51 45088
* 208 208
* 208 45090
s 45091
* 6 6
* 6 45093
s 45094
= 1 45095
= 45095 1
+ 45088 51
+ 369 370
+ 369 45099
+ 369 45100
+ 5 45101
+ 5 45102
+ 5 45103
+ 51 45104
+ 45105 51
= 45106 1
+ 45087 51
+ 51 45108
+ 45104 51
+ 51 45110
= 45111 246
= 45110 1
+ 51 45086
+ 1 45114
spec 43360 45086 43362
+ 45086 51
+ 1 45117
+ 45103 51
+ 5 45119
= 45120 8
= 45119 1
+ 51 45085
+ 1 45123
spec 43360 45085 43362
+ 45085 51
+ 1 45126
+ 45102 51
+ 5 45128
= 45129 8
= 45128 1
+ 51 45084
+ 1 45132
spec 43360 45084 43362
+ 45084 51
+ 1 45135
+ 45101 51
+ 5 45137
= 45138 8
= 45137 1
+ 51 45083
+ 45074 45141
+ 369 246
+ 369 1
+ 51 45144
= 45143 45145
+ 43803 8
+ 43803 1
+ 5 45148
= 45147 45149
all 45150
spec 34 45074 5258
spec 45151 51 45152
spec 45146 45083 45153
+ 45083 51
+ 45074 45155
+ 45100 51
+ 369 45157
= 45158 45144
= 45157 1
+ 51 45082
+ 45074 45161
spec 45146 45082 45153
+ 45082 51
+ 45074 45164
+ 45099 51
+ 369 45166
= 45167 45144
= 45166 1
+ 51 45075
+ 45074 45170
spec 45146 45075 45153
+ 45075 51
+ 45074 45173
+ 370 51
+ 369 45175
= 45176 45144
+ 370 1
+ 1 370
= 45178 45179
spec 15 45075 5258
spec 45180 51 45181
refl 45174
law 45183
subst 45177 45173 45170 45182 45184
+ 45099 1
+ 369 45178
= 45186 45187
+ 43803 5
+ 45189 1
= 45190 45147
all 45191
spec 23 45074 5258
spec 45192 45075 45193
spec 45188 51 45194
subst 45169 45174 45171 45185 45195
subst 45169 45171 45161 45172 45196
refl 45165
law 45198
subst 45168 45164 45161 45197 45199
+ 45100 1
+ 369 45186
= 45201 45202
spec 45192 45082 45193
spec 45203 51 45204
subst 45160 45165 45162 45200 45205
subst 45160 45162 45141 45163 45206
refl 45156
law 45208
subst 45159 45155 45141 45207 45209
+ 45101 1
+ 369 45201
= 45211 45212
spec 45192 45083 45193
spec 45213 51 45214
subst 45140 45156 45142 45210 45215
subst 45140 45142 45132 45154 45216
refl 45136
law 45218
subst 45139 45135 45132 45217 45219
+ 45102 1
+ 5 45211
= 45221 45222
spec 22 45084 42029
spec 45223 51 45224
subst 45131 45136 45133 45220 45225
subst 45131 45133 45123 45134 45226
refl 45127
law 45228
subst 45130 45126 45123 45227 45229
+ 45103 1
+ 5 45221
= 45231 45232
spec 22 45085 42029
spec 45233 51 45234
subst 45122 45127 45124 45230 45235
subst 45122 45124 45114 45125 45236
refl 45118
law 45238
subst 45121 45117 45114 45237 45239
+ 45104 1
+ 5 45231
= 45241 45242
spec 22 45086 42029
spec 45243 51 45244
subst 45113 45118 45115 45240 45245
subst 45113 45115 45088 45116 45246
refl 45109
law 45248
subst 45112 45108 45088 45247 45249
+ 45105 1
+ 51 45241
= 45251 45252
spec 33330 45087 33331
spec 45253 51 45254
subst 45107 45109 45089 45250 45255
s 45088
= 1 45106
+ 45088 0
s 45259
+ 45105 0
s 45261
= 45262 208
add0 45088
law 45264
refl 45260
law 45266
subst 45263 45259 45088 45265 45267
addS 45088 0
law 45269
subst 45107 45260 45257 45268 45270
refl 45098
law 45272
subst 45258 45098 45257 45271 45273
= 45095 208
= 45094 1
+ 1 45074
+ 1 45277
+ 51 45278
* 246 45279
+ 5 369
+ 5 45281
+ 51 45282
* 5160 45283
= 45284 1
+ 1 45083
+ 45279 45286
+ 5 45100
+ 45283 45288
= 45289 1
+ 45278 45286
+ 51 45291
+ 45282 45288
+ 51 45293
= 45294 246
= 45293 1
+ 45277 45286
+ 1 45297
+ 45281 45288
+ 5 45299
= 45300 8
= 45299 1
+ 45074 45286
+ 1 45303
+ 369 45288
+ 5 45305
= 45306 8
+ 369 8
+ 5 45144
= 45308 45309
spec 45151 1 45152
spec 45310 45083 45311
refl 45304
law 45313
subst 45307 45303 45085 45312 45314
+ 45281 1
= 45316 45309
spec 22 45074 42029
spec 45317 45286 45318
subst 45302 45304 45086 45315 45319
refl 45298
law 45321
subst 45301 45297 45086 45320 45322
+ 45282 1
+ 5 45316
= 45324 45325
spec 22 45277 42029
spec 45326 45286 45327
subst 45296 45298 45087 45323 45328
refl 45292
law 45330
subst 45295 45291 45087 45329 45331
+ 45283 1
+ 51 45324
= 45333 45334
spec 33330 45278 33331
spec 45335 45286 45336
subst 45290 45292 45088 45332 45337
* 51 45279
* 1 45279
+ 45339 45340
* 51 45283
* 5 45283
+ 45342 45343
= 45344 1
+ 45279 45340
+ 45283 45343
= 45347 45333
= 45343 1
* 1 45278
+ 52 45350
* 5 45282
+ 13457 45352
= 45353 1
+ 1 45350
+ 5 45352
= 45356 8
= 45352 1
* 1 45277
+ 45074 45359
* 5 45281
+ 369 45361
= 45362 45144
* 5 8
+ 369 59
= 45364 45365
spec 73 1 13467
spec 45366 45074 45367
refl 45360
law 45369
subst 45363 45359 45082 45368 45370
spec 45366 45277 45367
subst 45358 45360 45083 45371 45372
refl 45355
law 45374
subst 45357 45350 45083 45373 45375
+ 1 45352
= 45353 45377
refl 45351
law 45379
subst 45378 52 1 13475 45380
subst 45354 45355 45286 45376 45381
spec 13482 45278 13483
subst 45349 45351 45286 45382 45383
refl 45346
law 45385
subst 45348 45340 45286 45384 45386
+ 1 45343
= 45344 45388
= 45342 1
* 51 45278
+ 27844 45391
* 51 45282
+ 27844 45393
= 45394 1
+ 51 45391
+ 51 45393
= 45397 246
= 45393 1
* 51 45277
+ 55 45400
* 51 45281
+ 749 45402
= 45403 1
+ 1 45400
+ 5 45402
= 45406 8
= 45402 1
* 51 45074
+ 55 45409
* 51 369
+ 749 45411
= 45412 1
+ 1 45409
+ 5 45411
= 45415 8
spec 56 45074 5258
refl 45414
law 45418
subst 45416 45409 45074 45417 45419
+ 1 45411
= 45412 45421
refl 45410
law 45423
subst 45422 55 1 13387 45424
subst 45413 45414 45277 45420 45425
spec 34799 1 34800
spec 34798 45074 45427
subst 45408 45410 45277 45426 45428
refl 45405
law 45430
subst 45407 45400 45277 45429 45431
+ 1 45402
= 45403 45433
refl 45401
law 45435
subst 45434 55 1 13387 45436
subst 45404 45405 45278 45432 45437
spec 34798 45277 45427
subst 45399 45401 45278 45438 45439
refl 45396
law 45441
subst 45398 45391 45278 45440 45442
+ 1 45393
= 45394 45444
refl 45392
law 45446
subst 45445 27844 51 27845 45447
subst 45395 45396 45279 45443 45448
spec 43971 45278 43972
subst 45390 45392 45279 45449 45450
refl 45341
law 45452
subst 45389 45339 45279 45451 45453
subst 45345 45346 45287 45387 45454
spec 13398 1 13399
spec 13397 45279 45456
subst 45285 45341 45287 45455 45457
subst 45285 45287 45088 45338 45458
* 246 45090
* 5160 45093
= 45461 13395
= 45093 1
* 246 246
* 5160 5160
= 45465 1
+ 246 45277
spec 33329 45277 44378
* 1 246
+ 43969 45469
* 51 5160
* 5 5160
+ 45471 45472
= 45473 1
+ 246 45469
+ 5160 45472
= 45476 11475
= 45472 1
+ 52 45074
+ 13457 369
+ 1 369
= 45480 45481
refl 45479
law 45483
subst 45482 52 1 13475 45484
spec 13482 1 13483
subst 45478 45479 45277 45485 45486
refl 45475
law 45488
subst 45477 45469 45277 45487 45489
+ 1 45472
= 45473 45491
= 45471 1
+ 27844 749
= 45494 1
+ 51 55
+ 51 749
= 45497 246
refl 45496
law 45499
subst 45498 55 1 13387 45500
+ 1 749
= 45494 45502
refl 43970
law 45504
subst 45503 27844 51 27845 45505
subst 45495 45496 246 45501 45506
spec 43971 1 43972
subst 45493 43970 246 45507 45508
refl 45470
law 45510
subst 45492 43969 246 45509 45511
subst 45474 45475 45467 45490 45512
spec 13397 246 45456
subst 45466 45470 45467 45513 45514
subst 45466 45467 45279 45468 45515
* 246 208
* 5160 6
= 45518 13395
refl 45517
law 45520
subst 45519 208 246 7619 45521
* 1 6
= 45093 45523
refl 45090
law 45525
subst 45524 208 246 7619 45526
subst 45463 45517 45464 45522 45527
subst 45463 45464 45279 45516 45528
refl 45460
law 45530
subst 45462 45090 45279 45529 45531
* 1 45093
= 45094 45533
refl 45091
law 45535
subst 45534 208 246 7619 45536
subst 45276 45460 45280 45532 45537
subst 45276 45280 45088 45459 45538
refl 45092
law 45540
subst 45275 45091 45088 45539 45541
subst 45097 45257 45098 45274 45542
subst 45097 45098 45089 45256 45543
subst 45096 45092 45089 45544 45541
+ 51 246
+ 51 45277
* 45546 45547
+ 51 5160
+ 51 45281
* 45549 45550
= 45551 1
+ 1 45286
+ 51 45553
+ 45547 45554
+ 5 45288
+ 51 45556
+ 45550 45557
= 45558 1
+ 45277 45554
+ 51 45560
+ 45281 45557
+ 51 45562
= 45563 246
= 45562 1
+ 45074 45554
+ 1 45566
+ 369 45557
+ 5 45568
= 45569 8
= 45568 1
+ 45074 45553
+ 51 45572
+ 369 45556
+ 51 45574
= 45575 246
= 45574 1
spec 45310 45286 45311
subst 45577 45304 45086 45315 45578
refl 45573
law 45580
subst 45576 45572 45086 45579 45581
spec 45146 45553 45153
subst 45571 45573 45114 45582 45583
refl 45567
law 45585
subst 45570 45566 45114 45584 45586
spec 45317 45554 45318
subst 45565 45567 45115 45587 45588
subst 45565 45115 45088 45116 45589
refl 45561
law 45591
subst 45564 45560 45088 45590 45592
+ 45550 1
+ 51 45316
= 45594 45595
spec 33330 45277 33331
spec 45596 45554 45597
subst 45559 45561 45089 45593 45598
* 51 45547
* 246 45547
+ 45600 45601
* 51 45550
* 5160 45550
+ 45603 45604
= 45605 1
+ 45547 45601
+ 45550 45604
= 45608 45594
= 45604 1
+ 1 45082
+ 45547 45611
+ 5 45099
+ 45550 45613
= 45614 1
+ 45277 45611
+ 51 45616
+ 45281 45613
+ 51 45618
= 45619 246
= 45618 1
+ 45074 45611
+ 1 45622
+ 369 45613
+ 5 45624
= 45625 8
spec 45310 45082 45311
refl 45623
law 45628
subst 45626 45622 45286 45627 45629
spec 45317 45611 45318
subst 45621 45623 45553 45630 45631
refl 45617
law 45633
subst 45620 45616 45553 45632 45634
spec 45596 45611 45597
subst 45615 45617 45554 45635 45636
* 1 45547
+ 45600 45638
* 5 45550
+ 45603 45640
= 45641 1
+ 45547 45638
+ 45550 45640
= 45644 45594
= 45640 1
+ 52 45359
+ 13457 45361
= 45648 1
+ 1 45359
+ 5 45361
= 45651 8
refl 45650
law 45653
subst 45652 45359 45082 45368 45654
+ 1 45361
= 45648 45656
refl 45647
law 45658
subst 45657 52 1 13475 45659
subst 45649 45650 45611 45655 45660
spec 13482 45277 13483
subst 45646 45647 45611 45661 45662
refl 45643
law 45664
subst 45645 45638 45611 45663 45665
+ 1 45640
= 45641 45667
= 45603 1
+ 27844 45400
+ 27844 45402
= 45671 1
+ 51 45400
+ 51 45402
= 45674 246
refl 45673
law 45676
subst 45675 45400 45277 45429 45677
= 45671 45433
refl 45670
law 45680
subst 45679 27844 51 27845 45681
subst 45672 45673 45547 45678 45682
spec 43971 45277 43972
subst 45669 45670 45547 45683 45684
refl 45639
law 45686
subst 45668 45600 45547 45685 45687
subst 45642 45643 45612 45666 45688
spec 13397 45547 45456
subst 45610 45639 45612 45689 45690
subst 45610 45612 45554 45637 45691
refl 45607
law 45693
subst 45609 45601 45554 45692 45694
+ 1 45604
= 45605 45696
refl 45602
law 45698
subst 45697 45600 45547 45685 45699
subst 45606 45607 45555 45695 45700
* 45549 1
+ 55 13395
= 45702 45703
spec 13398 246 13399
spec 45704 45547 45705
subst 45552 45602 45555 45701 45706
subst 45552 45555 45089 45599 45707
* 208 1
s 45709
* 45546 45710
* 45549 45079
= 45712 45702
= 45079 1
+ 45277 51
+ 45281 51
= 45716 1
+ 51 45074
+ 1 45718
spec 43360 45074 43362
+ 45074 51
+ 1 45721
+ 369 51
+ 5 45723
= 45724 8
= 45144 45481
spec 15 45074 5258
spec 45726 51 45727
refl 45722
law 45729
subst 45725 45721 45718 45728 45730
spec 45317 51 45318
subst 45717 45722 45719 45731 45732
subst 45717 45719 45547 45720 45733
s 45277
= 1 45716
+ 45277 0
s 45737
+ 45281 0
s 45739
= 45740 208
add0 45277
law 45742
refl 45738
law 45744
subst 45741 45737 45277 45743 45745
addS 45277 0
law 45747
subst 45717 45738 45735 45746 45748
refl 45715
law 45750
subst 45736 45715 45735 45749 45751
= 45079 208
= 45078 1
* 246 1
* 5160 5
= 45756 1
+ 55 45074
+ 749 369
= 45759 45481
refl 45758
law 45761
subst 45760 55 1 13387 45762
spec 13397 1 45456
subst 45757 45758 45277 45763 45764
= 45078 64
refl 45709
law 45767
subst 45766 208 246 7619 45768
subst 45754 45755 45277 45765 45769
refl 45710
law 45771
subst 45753 45709 45277 45770 45772
subst 45714 45735 45715 45752 45773
subst 45714 45715 45547 45734 45774
refl 45711
law 45776
subst 45713 45710 45547 45775 45777
* 1 45079
= 45080 45779
s 208
= 10437 1
+ 246 51
+ 5160 51
= 45784 1
+ 51 7598
+ 51 6093
= 45787 246
refl 45786
law 45789
subst 45788 7598 246 7603 45790
spec 33329 51 44378
subst 45785 45786 45546 45791 45792
s 246
= 1 45784
+ 246 0
s 45796
+ 5160 0
s 45798
= 45799 208
add0 246
law 45801
refl 45797
law 45803
subst 45800 45796 246 45802 45804
addS 246 0
law 45806
subst 45785 45797 45794 45805 45807
refl 45783
law 45809
subst 45795 45783 45794 45808 45810
= 10437 208
refl 45781
law 45813
subst 45812 208 246 7619 45814
subst 45782 45794 45783 45811 45815
subst 45782 45783 45546 45793 45816
* 45781 45710
refl 45818
law 45819
subst 45780 45781 45546 45817 45820
subst 45081 45711 45548 45778 45821
subst 45081 45548 45089 45708 45822
subst 45081 45089 45092 45545 45823
subst 45077 208 5 17115 45824
mp 45070 45071 45825
intro 45826
mp 45067 5258 45827
intro 45828
gen 45829
mp 211 17108 45830
intro 45831
dne 45832
intro 45833
gen 45834
mp 377 45061 45835
intro 45836
mp 207 30462 15927
intro 45838
gen 45839
mp 368 45837 45840
intro 45841
imp 346 89
all 45843
= 40820 17
imp 45845 89
all 45846
imp 45847 89
imp 45848 89
imp 646 45849
imp 45850 89
imp 45851 89
all 45852
imp 45853 89
* 208 5
spec 330 45855 5258
spec 45854 17 45856
imp 654 89
all 45858
imp 45859 89
spec 45858 1 5258
imp 40827 654
* 411 1
+ 45863 5
= 45864 542
imp 45865 89
all 45866
imp 45867 89
imp 45868 89
imp 29397 45869
imp 45870 89
imp 45871 29406
all 45872
= 339 549
imp 45874 89
all 45875
imp 45876 89
imp 45877 89
imp 337 45878
imp 45879 89
= 549 348
imp 45881 89
all 45882
imp 45883 89
imp 45884 89
imp 337 45885
imp 45886 89
imp 45880 45887
all 45888
all 45889
spec 359 127 5258
spec 45890 17 45891
spec 45873 5 45892
spec 45862 1 45893
mp 346 45894 5258
mp 355 45861 45895
intro 45896
mp 45860 5258 45897
intro 45898
gen 45899
mp 45844 45857 45900
intro 45901
dne 45902
gen 45903
gen 45904
gen 45905
mp 366 45842 45906
intro 45907
mp 345 5258 40950
intro 45909
dne 45910
mp 337 5258 45911
mp 343 5258 5258
intro 45913
intro 45914
mp 345 5258 45915
intro 45916
dne 45917
spec 494 1 5258
= 1 40963
subst 45920 339 142 5258 40971
subst 8950 339 348 40972 45921
mp 349 45919 45922
intro 45923
mp 496 5258 45924
intro 45925
gen 45926
mp 342 45918 45927
intro 45928
dne 45929
mp 352 45912 45930
intro 45931
intro 45932
gen 45933
gen 45934
gen 45935
gen 45936
mp 360 45908 45937
intro 45938
= 319 183
imp 45940 89
all 45941
imp 45942 89
imp 45943 89
imp 317 45944
imp 45945 89
imp 45946 89
all 45947
imp 45948 89
imp 329 45949
all 45950
= 17120 0
imp 45952 89
all 45953
imp 45954 89
imp 45955 89
imp 17119 45956
imp 45957 89
imp 45958 89
all 45959
imp 45960 89
ind 329
+ 58 0
= 45963 0
imp 45964 89
all 45965
imp 45966 89
imp 45967 89
imp 250 45968
imp 45969 89
spec 45959 0 5258
mp 250 5258 44348
* 208 0
+ 45973 0
= 45974 0
spec 45965 0 5258
* 6 0
+ 45977 0
= 45978 1
mul0 208
law 45980
add0 45973
law 45982
subst 45979 45973 0 45981 45983
mp 45975 45976 45984
intro 45985
mp 45967 45972 45986
intro 45987
mp 45970 45971 45988
intro 45989
mp 45961 45962 45990
+ 601 5
= 45992 313
imp 45993 89
all 45994
imp 45995 89
imp 45996 89
imp 9363 45997
imp 45998 89
imp 45999 89
all 46000
imp 46001 89
mp 323 5258 5258
intro 46003
intro 46004
mp 325 5258 46005
intro 46006
dne 46007
+ 32799 5
= 46009 591
imp 46010 89
all 46011
imp 46012 89
imp 46013 89
imp 2899 46014
imp 46015 89
imp 46016 89
all 46017
imp 46018 89
= 6 313
imp 46020 89
= 30896 591
imp 46022 89
all 46023
imp 46024 89
+ 601 183
= 46026 313
imp 46027 89
all 46028
imp 46029 89
imp 46030 89
imp 46025 46031
imp 46032 89
spec 46017 6 5258
imp 6064 89
imp 46035 30959
imp 11498 46036
spec 225 6 5258
spec 46037 313 46038
mp 40246 46039 5258
mp 46021 46040 5258
mp 46025 5258 46041
+ 318 6
= 46043 183
spec 46028 1 5258
+ 598 183
= 46046 1
s 319
s 40993
= 46049 208
refl 46048
law 46051
subst 46050 319 17 5258 46052
addS 318 5
law 46054
subst 46047 46048 183 46053 46055
mp 46044 46045 46056
intro 46057
mp 46030 46042 46058
intro 46059
mp 46033 46034 46060
intro 46061
mp 46019 5258 46062
intro 46063
+ 601 0
= 46065 313
imp 46066 89
all 46067
imp 46068 89
imp 46069 89
imp 11106 46070
imp 46071 89
spec 46017 0 5258
mp 11106 5258 11230
* 313 208
+ 46075 0
= 46076 183
spec 46067 208 5258
+ 41379 0
= 46079 1
+ 318 313
= 41224 1
+ 64 1
+ 64 183
= 46083 46084
= 1 183
refl 6
law 46087
subst 46086 6 313 5258 46088
subst 9176 313 6 46089 9197
+ 58 6
refl 46091
law 46092
subst 46085 6 313 46090 46093
subst 46082 46043 183 46056 46094
mulS 313 1
law 46096
add0 46075
law 46098
subst 46080 46075 46081 46097 46099
subst 46080 46081 183 46095 46100
mp 46077 46078 46101
intro 46102
mp 46069 46074 46103
intro 46104
mp 46072 46073 46105
intro 46106
mp 46019 5258 46107
intro 46108
mp 46021 46064 46109
intro 46110
dne 46111
mp 46019 5258 46112
intro 46113
gen 46114
mp 322 46008 46115
intro 46116
dne 46117
intro 46118
mp 325 5258 41116
intro 46120
dne 46121
mp 317 46119 46122
mp 46002 5258 46123
intro 46124
gen 46125
mp 328 5258 46126
intro 46127
dne 46128
intro 46129
gen 46130
mp 45951 45991 46131
gen 46132
mp 331 45939 46133
intro 46134
imp 30964 298
imp 259 46136
all 46137
imp 46138 302
imp 46139 89
imp 46140 89
imp 259 46141
imp 46142 89
imp 46143 89
all 46144
imp 46145 89
imp 310 46146
all 46147
imp 4237 298
imp 259 46149
all 46150
imp 46151 215
imp 46152 89
imp 46153 89
imp 259 46154
imp 46155 89
imp 46156 89
all 46157
imp 46158 89
ind 310
= 59 183
imp 46161 89
all 46162
imp 46163 89
imp 4237 46164
imp 259 46165
all 46166
imp 117 89
imp 46167 46168
imp 46169 89
imp 46170 89
imp 250 46171
imp 46172 89
spec 46157 208 5258
= 246 0
imp 46175 89
all 46176
imp 46177 89
spec 196 0 5258
spec 6079 1 6080
spec 6078 0 46180
mp 259 46181 5258
mp 4237 46182 5258
mp 46178 46179 46183
intro 46184
dne 46185
intro 46186
intro 46187
gen 46188
mp 46167 5258 46189
mp 117 46190 40802
intro 46191
mp 46170 45972 46192
intro 46193
mp 46173 46174 46194
intro 46195
mp 46159 46160 46196
= 8 591
imp 46198 89
all 46199
imp 46200 89
imp 46201 298
imp 259 46202
all 46203
imp 46204 5570
imp 46205 89
imp 46206 89
imp 259 46207
imp 46208 89
imp 46209 89
all 46210
imp 46211 89
* 5 183
= 246 46213
imp 46214 89
all 46215
imp 46216 89
* 17 313
= 59 46218
imp 46219 89
all 46220
imp 46221 89
imp 30964 46222
imp 259 46223
all 46224
= 128 46213
imp 46226 89
all 46227
imp 46228 89
imp 46229 89
imp 46225 46230
imp 46231 89
imp 46232 89
imp 46217 46233
imp 46234 89
spec 46210 45523 5258
spec 266 1 5258
spec 265 6 46237
mp 259 46238 5258
spec 250 5 5258
mp 15947 46239 46240
mp 46217 5258 46241
imp 46086 89
spec 13866 183 13868
imp 393 446
imp 259 46245
spec 46246 1 5258
mp 259 46247 5258
spec 281 17 14828
spec 224 183 29972
mp 30964 46250 5258
mp 46243 46251 5258
mp 317 46249 46252
mp 294 46248 46253
mp 298 46244 46254
mp 46222 5258 46255
intro 46256
= 64 46213
spec 46220 5 5258
= 5936 46218
subst 4655 1 183 5258 5577
* 1 313
= 318 46262
spec 66 183 5258
spec 46263 5 46264
subst 46260 183 1 46261 46265
mp 46258 46259 46266
intro 46267
mp 46222 5258 46268
intro 46269
mp 46243 46257 46270
intro 46271
dne 46272
intro 46273
intro 46274
gen 46275
mp 46225 5258 46276
= 8 46213
imp 46278 89
all 46279
imp 46280 89
spec 14003 1 14004
spec 11607 45523 46282
mp 136 46283 5258
spec 289 1 5258
spec 288 6 46285
mp 15947 46286 46240
mp 46281 46284 46287
mp 46229 46277 46288
intro 46289
mp 46232 46242 46290
intro 46291
mp 46235 46236 46292
intro 46293
intro 46294
mp 136 5258 5258
intro 46296
intro 46297
mp 303 5258 46298
intro 46299
dne 46300
mp 136 46295 46301
intro 46302
mp 301 5258 5258
intro 46304
intro 46305
mp 303 5258 46306
intro 46307
dne 46308
mp 301 46303 46309
intro 46310
mp 304 5258 5258
intro 46312
intro 46313
mp 306 5258 46314
intro 46315
dne 46316
mp 304 46311 46317
intro 46318
mp 306 5258 40212
intro 46320
dne 46321
mp 259 46319 46322
intro 46323
mp 307 46324 5258
mp 46212 5258 46325
intro 46326
gen 46327
mp 309 5258 46328
intro 46329
dne 46330
intro 46331
gen 46332
mp 46148 46197 46333
gen 46334
mp 312 46135 46335
intro 46336
+ 5850 1
= 46338 69
imp 46339 89
all 46340
imp 46341 89
= 25 5850
imp 46343 89
all 46344
imp 46345 89
= 128 5951
imp 46347 89
all 46348
imp 46349 89
+ 5951 1
= 46351 5
imp 46352 89
all 46353
imp 46354 89
imp 46355 136
imp 46350 46356
spec 11608 13457 11609
spec 46357 59 46358
= 5 13457
spec 41464 13457 41465
= 1 5850
refl 13457
law 46363
subst 46362 13457 5 42098 46364
mp 46360 46361 46365
mp 46346 46359 46366
= 46351 163
imp 46368 89
all 46369
imp 46370 89
imp 259 46371
imp 10265 46372
= 162 4345
imp 46374 89
all 46375
imp 46376 89
imp 123 46377
imp 10320 46378
all 46379
= 15232 163
imp 46381 89
all 46382
imp 46383 89
imp 123 46384
imp 11678 46385
all 46386
all 46387
spec 172 5 5258
spec 46388 5 46389
spec 46380 51 46390
spec 46373 1 46391
mp 4929 46392 11622
mp 259 46393 5258
mp 46342 46367 46394
intro 46395
gen 46396
gen 46397
mp 290 46337 46398
intro 46399
+ 6097 1
= 46401 6093
imp 46402 89
all 46403
imp 46404 89
= 7095 18
imp 46406 89
all 46407
imp 46408 89
imp 46409 4775
all 46410
spec 181 5 5258
spec 46411 1 46412
spec 179 51 46413
= 184 6093
imp 46415 89
all 46416
imp 46417 89
= 46401 183
imp 46419 89
all 46420
imp 46421 89
+ 7624 1
= 46423 313
imp 46424 89
all 46425
imp 46426 89
= 46423 5
imp 46428 89
all 46429
imp 46430 89
imp 11498 46431
imp 46427 46432
+ 9179 1
= 46434 17
imp 46435 89
all 46436
imp 46437 89
= 46434 5
imp 46439 89
all 46440
imp 46441 89
imp 123 46442
imp 46438 46443
all 46444
spec 140 6093 5258
spec 46445 6 46446
spec 46433 7598 46447
= 6093 6
imp 6099 46431
spec 125 6093 5258
spec 46450 6 46451
subst 46086 6 5160 6116 46088
subst 6099 5160 6 46453 6096
mp 46449 46452 46454
mp 46422 46448 46455
= 7 6093
imp 46457 89
all 46458
imp 46459 89
imp 201 11498
imp 15671 46461
spec 36609 208 36610
spec 46462 7598 46463
mp 188 46464 5258
= 208 7598
spec 11506 7598 11507
subst 7604 7598 246 7603 7617
subst 7601 246 7598 46468 7619
mp 46466 46467 46469
mp 46460 46465 46470
mp 46418 46456 46471
mp 46405 46414 46472
intro 46473
gen 46474
gen 46475
mp 283 46400 46476
intro 46477
= 3772 378
imp 46479 89
all 46480
imp 46481 89
* 127 64
= 46483 69
spec 46480 64 5258
* 142 6283
= 46486 1
subst 12210 268 17 5258 12213
spec 14616 5 14617
subst 12187 12183 46483 46489 12213
subst 46487 12183 69 46488 46490
mp 46484 46485 46491
intro 46492
mp 46482 5258 46493
intro 46494
gen 46495
mp 271 5258 46496
intro 46497
dne 46498
intro 46499
gen 46500
gen 46501
gen 46502
mp 280 46478 46503
intro 46504
+ 27844 1
= 46506 69
imp 46507 89
all 46508
imp 46509 89
= 246 27844
imp 46511 89
all 46512
imp 46513 89
= 46506 5
imp 46515 89
all 46516
imp 46517 89
imp 46518 259
imp 46514 46519
spec 6079 27844 6080
spec 46520 59 46521
= 51 27844
imp 5786 259
spec 125 51 5258
spec 46524 27844 46525
= 1 27844
refl 27844
law 46528
subst 46527 27844 51 27845 46529
mp 46523 46526 46530
mp 46514 46522 46531
= 46506 163
imp 46533 89
all 46534
imp 46535 89
imp 259 46536
imp 523 46537
= 41644 4345
imp 46539 89
all 46540
imp 46541 89
imp 123 46542
imp 389 46543
all 46544
spec 41659 5 41660
spec 46545 51 46546
spec 46538 1 46547
mp 255 46548 5258
mp 259 46549 5258
mp 46510 46532 46550
intro 46551
intro 46552
gen 46553
gen 46554
mp 267 46505 46555
intro 46556
gen 15953
mp 251 46557 46558
intro 46559
= 236 235
= 235 14473
imp 46562 14880
imp 2226 46563
= 14473 236
imp 46565 4448
imp 4775 46566
all 46567
spec 241 5 5258
spec 46568 17 46569
spec 46564 1 46570
mp 405 46571 5574
* 127 6
= 1 46573
refl 235
law 46575
subst 46574 235 236 5258 46576
mp 46561 46572 46577
subst 4283 5 17 46578 5799
mp 37 5258 46579
intro 46580
= 14473 235
imp 46582 10015
imp 147 46583
* 142 208
= 46585 236
imp 46586 15449
imp 4769 46587
all 46588
spec 241 17 5258
spec 46589 5 46590
spec 46584 1 46591
mp 132 46592 5258
mp 237 46593 5258
mp 37 5258 46594
intro 46595
mp 5563 46581 46596
intro 46597
dne 46598
intro 46599
gen 46600
gen 46601
gen 46602
mp 245 46560 46603
intro 46604
= 45523 0
= 142 143
= 1 6968
refl 6855
law 46609
subst 46608 6855 127 9185 46610
subst 46607 0 1 13947 46611
subst 10016 128 17 5258 46612
intro 46613
= 46083 0
= 34889 0
imp 46616 206
spec 233 64 5258
spec 46617 1 46618
+ 6283 5
= 46620 1
= 1 46213
mulS 1 5
law 46623
refl 45523
law 46625
subst 46622 45523 46083 46624 46626
subst 46621 45523 0 5258 46627
mp 46615 46619 46628
mp 206 46614 46629
intro 46630
+ 46573 45523
+ 46573 0
= 46632 46633
+ 1 46213
= 46635 7605
= 46213 0
imp 46636 46637
+ 1 46218
= 46639 13
= 46218 5
imp 46640 46641
all 46642
spec 46 45523 5258
spec 46643 0 46644
spec 46638 46573 46645
* 142 183
+ 46647 46213
= 46648 1
* 128 6
* 6527 183
= 46651 1
* 17 6
* 127 183
= 46654 1
+ 46647 0
= 1 46656
add0 46573
law 46658
refl 46633
law 46660
subst 46657 46633 46573 46659 46661
= 1 46647
refl 46573
law 46664
subst 46663 46573 46653 5258 46665
subst 46655 46573 46633 46662 46666
* 1 183
= 46651 46668
refl 46650
law 46670
subst 46669 128 17 5258 46671
subst 46652 46653 46633 46667 46672
+ 3565 127
+ 64 46674
+ 1 46675
= 1 46651
* 6536 5160
* 6538 5213
= 46679 1
+ 1 64
+ 46681 46674
+ 44591 1
+ 5 34889
= 46683 46684
spec 22 64 42029
spec 46685 46674 46686
* 1 5160
* 127 5160
+ 46688 46689
* 5 5213
* 142 5213
+ 46691 46692
= 46693 1
+ 46681 46689
+ 44591 46692
= 46696 46683
= 46692 1
+ 127 3565
spec 6560 3565 6561
+ 5951 163
+ 5840 161
= 46702 1
+ 127 163
+ 142 161
= 46705 143
refl 46704
law 46707
subst 46706 163 3565 12199 46708
= 46702 44870
refl 46701
law 46711
subst 46710 5951 127 18710 46712
subst 46703 46704 46699 46709 46713
spec 18716 5 18722
subst 46698 46701 46699 46714 46715
subst 46698 46699 46674 46700 46716
refl 46695
law 46718
subst 46697 46689 46674 46717 46719
+ 1 46692
= 46693 46721
= 46691 1
+ 52 64
+ 13457 6283
+ 1 6283
= 46725 46726
refl 46724
law 46728
subst 46727 52 1 13475 46729
spec 13482 5 13483
subst 46723 46724 46681 46730 46731
refl 46690
law 46733
subst 46722 46688 46681 46732 46734
subst 46694 46695 46682 46720 46735
* 6538 1
+ 59 3772
= 46737 46738
spec 79 127 42146
spec 46739 5160 46740
subst 46680 46690 46682 46736 46741
subst 46680 46682 46676 46687 46742
* 6536 6
* 6538 183
= 46745 46737
refl 46744
law 46747
subst 46746 6 5160 6116 46748
subst 46669 128 6536 6562 46671
subst 46652 46744 46678 46749 46750
subst 46652 46678 46676 46743 46751
subst 46677 46650 46676 46752 46671
+ 46674 46681
+ 4574 142
+ 46755 44591
= 46756 1
+ 64 127
+ 1 46758
+ 3565 46759
+ 6283 142
+ 5 46761
+ 4574 46762
= 46763 1
+ 3565 46758
+ 1 46765
+ 4574 46761
+ 5 46767
= 46768 8
+ 4574 34889
+ 6283 43836
= 46770 46771
spec 44762 64 44763
spec 46772 127 46773
refl 46766
law 46775
subst 46769 46765 46675 46774 46776
spec 44762 1 44763
spec 43838 46758 46778
subst 46764 46766 46676 46777 46779
+ 127 46681
+ 3565 46781
+ 142 44591
+ 4574 46783
= 46784 43836
= 46783 1
+ 127 64
+ 1 46787
+ 142 6283
+ 5 46789
= 46790 8
spec 6560 64 6561
refl 46788
law 46793
subst 46791 46787 46758 46792 46794
spec 7059 64 42446
subst 46786 46788 46759 46795 46796
refl 46782
law 46798
subst 46785 46781 46759 46797 46799
+ 46755 1
+ 4574 143
= 46801 46802
+ 1018 5
+ 46804 1
= 46805 44759
all 46806
spec 23 3565 5258
spec 46807 127 46808
spec 46803 46681 46809
subst 46757 46782 46760 46800 46810
subst 46757 46760 46676 46780 46811
+ 46674 45523
+ 46755 46213
= 46814 46801
= 46213 1
= 46213 59
subst 46817 6 5160 6116 46626
subst 46816 46688 46681 46732 46818
refl 46813
law 46820
subst 46815 45523 46681 46819 46821
= 46648 46635
= 46647 1
= 46647 3772
subst 46825 6 5160 6116 46665
subst 46824 46689 46674 46717 46826
refl 46632
law 46828
subst 46823 46573 46674 46827 46829
subst 46649 46813 46754 46822 46830
subst 46649 46754 46676 46812 46831
subst 46649 46676 46650 46753 46832
subst 46649 46650 46633 46673 46833
mp 46634 46646 46834
mp 46606 46631 46835
mp 10015 5258 46836
intro 46837
gen 46838
mp 131 5258 46839
intro 46840
dne 46841
intro 46842
intro 46843
gen 46844
gen 46845
gen 46846
mp 242 46605 46847
intro 46848
+ 5 208
= 46850 0
= 208 0
imp 46851 46852
imp 232 46853
all 46854
= 7605 0
imp 46856 1384
ind 232
mp 46857 46858 15922
= 9 0
nz 8
law 46861
= 1338 1
+ 17 6
= 1 46864
addS 5 1
law 46866
refl 46850
law 46868
subst 46865 46850 9 46867 46869
subst 46863 46850 0 5258 46870
mp 46860 46862 46871
intro 46872
dne 46873
intro 46874
intro 46875
gen 46876
mp 46855 46859 46877
gen 46878
mp 234 46849 46879
intro 46880
spec 37741 1 37742
mp 123 46882 5258
mp 202 46883 5258
mp 201 38205 46884
mp 219 46885 5258
mp 4924 38178 46886
intro 46887
dne 46888
intro 46889
intro 46890
gen 46891
gen 46892
mp 230 46881 46893
intro 46894
spec 2219 1 5258
= 31091 1
= 1 148
refl 150
law 46899
subst 46898 150 17 5258 46900
subst 4264 17 150 46901 9166
= 31091 143
+ 51 6536
+ 127 208
+ 142 6
= 1 46906
= 46906 1
+ 142 5160
= 46909 1
+ 51 6527
= 46911 246
refl 13410
law 46913
subst 46912 128 6536 6562 46914
spec 13312 1 13318
subst 46910 13410 46904 46915 46916
= 46906 143
refl 46905
law 46919
subst 46918 208 246 7619 46920
subst 46908 13409 46904 46917 46921
subst 46907 46905 46904 46922 46920
+ 13407 5
= 46924 1
+ 13407 1
= 46926 13311
spec 33330 127 33331
spec 46927 1 46928
subst 46925 13410 46904 46915 46929
= 31091 13
refl 695
law 46932
subst 46931 313 5405 9195 46933
subst 46897 11530 46904 46930 46934
subst 46897 46904 46905 46923 46935
subst 46903 208 5 17115 46936
subst 46897 150 17 46902 46937
mp 2184 46896 46938
intro 46939
mp 2221 5258 46940
intro 46941
gen 46942
mp 211 30463 46943
intro 46944
dne 46945
mp 2187 5258 46946
intro 46947
= 127 128
= 1 6855
refl 6102
law 46951
subst 46950 6102 17 7643 46952
subst 46949 0 1 13947 46953
subst 15427 25 5 5258 46954
mp 37 5258 46955
intro 46956
dne 46957
mp 2187 5258 46958
intro 46959
mp 207 46948 46960
intro 46961
dne 46962
mp 2187 5258 46963
intro 46964
gen 46965
mp 122 5258 46966
intro 46967
dne 46968
intro 46969
intro 46970
gen 46971
gen 46972
mp 226 46895 46973
intro 46974
imp 1821 30905
all 46976
imp 221 46977
all 46978
imp 112 89
imp 46980 4237
all 46981
ind 221
mp 112 5258 14015
intro 46984
dne 46985
intro 46986
gen 46987
mp 46982 46983 46988
spec 190 1 5258
spec 189 17 46990
spec 5571 1 5258
imp 665 15647
spec 190 17 5258
spec 46993 1 46994
mp 136 46995 5258
subst 15623 208 5 17115 46996
mp 2187 5258 46997
intro 46998
mp 302 46992 46999
mp 294 46991 47000
subst 46201 208 5 17115 47001
mp 14755 5258 47002
intro 47003
gen 47004
mp 211 30463 47005
intro 47006
dne 47007
mp 30905 5258 47008
intro 47009
spec 112 6 5258
subst 30964 0 1 13947 47011
mp 30905 5258 47012
intro 47013
mp 207 47010 47014
intro 47015
dne 47016
intro 47017
gen 47018
intro 47019
gen 47020
mp 46979 46989 47021
mp 222 46975 47022
intro 47023
imp 46852 89
= 6 208
imp 47026 89
all 47027
imp 47028 89
imp 47025 47029
imp 213 47030
all 47031
imp 1384 89
= 0 208
imp 47034 89
all 47035
imp 47036 89
imp 47033 47037
ind 213
mp 1384 5258 11577
intro 47040
dne 47041
intro 47042
mp 47038 47039 47043
= 208 208
spec 47027 1 5258
mp 47045 47046 7621
intro 47047
intro 47048
intro 47049
gen 47050
mp 47032 47044 47051
mp 214 47024 47052
intro 47053
spec 125 1 5258
spec 124 5 47055
subst 4283 5 1 5258 5799
mp 4655 47056 47057
mp 219 38206 47058
mp 4924 38178 47059
intro 47060
intro 47061
gen 47062
gen 47063
mp 205 47054 47064
intro 47065
nz 1
law 47067
= 46850 6100
+ 1 6
= 47070 7605
= 6 0
imp 47071 47072
+ 1 183
= 47074 13
= 183 5
imp 47075 47076
all 47077
spec 46 208 5258
spec 47078 0 47079
spec 47073 5 47080
= 46864 1
subst 44359 5 6100 6919 5258
+ 17 5160
= 47084 1
spec 13251 1 13257
subst 47085 33328 44356 44366 47086
= 46864 25
subst 47088 208 246 7619 46869
subst 47082 43359 44356 47087 47089
subst 47082 44356 7 44376 47090
subst 47082 7 6100 47083 47091
mp 47069 47081 47092
mp 46852 47068 47093
mp 89 5258 47094
intro 47095
gen 47096
mp 194 5258 47097
intro 47098
dne 47099
intro 47100
gen 47101
mp 197 47066 47102
intro 47103
spec 15669 1 5258
+ 313 5
= 47106 208
subst 4283 5 25 6812 5799
= 47106 1
+ 51 42
s 25
= 1 13238
= 13238 1
+ 42 51
= 13245 1
+ 1 5213
spec 43360 17 43362
+ 1 6097
= 13259 8
refl 47118
law 47120
subst 47119 6097 5213 7638 47121
+ 13241 1
= 47123 13253
spec 22 17 42029
spec 47124 51 47125
subst 47115 47118 47116 47122 47126
subst 47115 47116 47110 47117 47127
s 42
= 1 13245
+ 42 0
s 47131
= 13278 208
add0 42
law 47134
refl 47132
law 47136
subst 47133 47131 42 47135 47137
addS 42 0
law 47139
subst 47115 47132 47129 47138 47140
refl 47114
law 47142
subst 47130 47114 47129 47141 47143
= 13238 208
refl 47111
law 47146
subst 47145 25 42 38570 47147
subst 47113 47129 47114 47144 47148
subst 47113 47114 47110 47128 47149
subst 47112 47111 47110 47150 47147
+ 5405 5
= 47152 1
= 13304 246
refl 13250
law 47155
subst 47154 25 42 38570 47156
= 11530 13410
spec 33330 17 33331
spec 47158 1 47159
subst 47153 13250 47110 47157 47160
= 47106 13
refl 184
law 47163
subst 47162 183 5213 7653 47164
subst 47109 11488 47110 47161 47165
subst 47109 47110 47111 47151 47166
subst 47107 25 5 47108 47167
mp 185 47105 47168
intro 47169
mp 15671 5258 47170
intro 47171
gen 47172
mp 122 5258 47173
intro 47174
dne 47175
intro 47176
gen 47177
gen 47178
mp 191 47104 47179
intro 47180
spec 145 1 5258
+ 128 5
= 47183 18
= 7095 128
imp 47185 11687
= 39772 8
imp 47187 11732
all 47188
spec 40 128 5258
spec 47189 17 47190
spec 47186 5 47191
+ 6527 17
= 47193 1
+ 1 13241
+ 148 5
= 1 47196
= 47196 1
+ 4158 5
= 47199 1
+ 5 6536
spec 32 127 42310
+ 17 6527
= 47203 25
refl 13253
law 47205
subst 47204 128 6536 6562 47206
spec 13267 1 13271
subst 47200 13253 47201 47207 47208
subst 47200 47201 47195 47202 47209
= 47196 13
refl 174
law 47212
subst 47211 150 13241 13294 47213
subst 47198 47123 47195 47210 47214
subst 47197 174 47195 47215 47213
+ 6536 5
+ 6538 17
= 47218 1
+ 1 150
+ 5 148
= 47221 8
refl 47220
law 47223
subst 47222 150 13241 13294 47224
+ 6538 1
= 47226 7058
spec 22 127 42029
spec 47227 5 47228
subst 47219 47220 47195 47225 47229
= 47193 42
refl 47183
law 47232
subst 47231 128 6536 6562 47233
subst 47194 47217 47195 47230 47234
subst 47194 47195 174 47216 47235
subst 47194 174 18 5258 47236
mp 47184 47192 47237
mp 129 47182 47238
intro 47239
mp 147 5258 47240
intro 47241
gen 47242
mp 177 5258 47243
intro 47244
dne 47245
intro 47246
gen 47247
gen 47248
gen 47249
mp 182 47181 47250
intro 47251
+ 14477 1
= 47253 161
imp 47254 89
all 47255
imp 47256 89
+ 34649 1
= 47258 14477
imp 47259 89
all 47260
imp 47261 89
+ 3565 3772
+ 14477 47263
= 47264 161
spec 47260 47263 5258
+ 4574 64
+ 34649 47267
= 47268 870
= 1 7698
refl 505
law 47271
subst 47270 505 142 5258 47272
subst 4759 142 505 47273 9163
* 7698 5
+ 4574 47275
+ 34649 47276
* 7698 1
= 47277 47278
= 1 6527
subst 47280 128 17 5258 18816
subst 4264 17 128 47281 9166
= 47277 1
+ 3565 1018
+ 7046 47284
+ 64 47285
* 505 128
* 7698 6527
= 1 47288
= 47288 1
* 6752 6536
+ 17 542
* 47292 6538
= 47293 1
+ 64 3565
+ 7046 1018
+ 47295 47296
+ 6283 4574
+ 3207 6034
+ 47298 47299
= 47300 1
+ 3565 47296
+ 64 47302
+ 4574 47299
+ 6283 47304
= 47305 34889
+ 4574 7053
+ 3207 43836
= 47307 47308
spec 44762 7046 44763
spec 47309 1018 47310
refl 47303
law 47312
subst 47306 47302 47285 47311 47313
+ 47298 1
= 47315 46771
spec 35766 3565 35767
spec 47316 47296 47317
subst 47301 47303 47286 47314 47318
* 5 6536
* 394 6536
+ 47320 47321
* 17 6538
* 542 6538
+ 47323 47324
= 47325 1
+ 47295 47321
+ 47298 47324
= 47328 47315
= 47324 1
+ 1056 14477
+ 4174 34649
= 47332 1
+ 7046 14477
+ 3207 34649
= 47335 7053
refl 47334
law 47337
subst 47336 14477 1018 34652 47338
+ 1 34649
= 47332 47340
refl 47331
law 47342
subst 47341 1056 7046 7072 47343
subst 47333 47334 47296 47339 47344
* 542 8
+ 4174 4176
= 47346 47347
spec 16922 1 16923
spec 47348 127 47349
subst 47330 47331 47296 47345 47350
refl 47327
law 47352
subst 47329 47321 47296 47351 47353
+ 1 47324
= 47325 47355
= 47323 1
+ 59 3565
+ 69 4574
= 47359 44613
refl 47358
law 47361
subst 47360 59 64 6312 47362
spec 72 127 35295
subst 47357 47358 47295 47363 47364
refl 47322
law 47366
subst 47356 47320 47295 47365 47367
subst 47326 47327 47297 47354 47368
* 47292 1
+ 70 4176
= 47370 47371
spec 26186 394 26187
spec 47372 6536 47373
subst 47294 47322 47297 47369 47374
subst 47294 47297 47286 47319 47375
* 6752 128
* 47292 6527
= 47378 47370
refl 47377
law 47380
subst 47379 128 6536 6562 47381
* 1 6527
= 47288 47383
spec 33409 5 33410
refl 47287
law 47386
subst 47384 505 6752 47385 47387
subst 47290 47377 47291 47382 47388
subst 47290 47291 47286 47376 47389
subst 47289 47287 47286 47390 47387
+ 7046 3565
+ 64 47392
+ 1018 47393
+ 3207 4574
+ 6283 47395
+ 6034 47396
= 47397 1
+ 1018 47392
+ 64 47399
+ 6034 47395
+ 6283 47401
= 47402 34889
= 47401 1
+ 1018 3565
+ 7046 47405
+ 6034 4574
+ 3207 47407
= 47408 7053
+ 1 6034
= 6719 47410
spec 15 1018 5258
spec 47411 3565 47412
refl 47406
law 47414
subst 47409 47405 47284 47413 47415
+ 6034 7053
+ 3207 6719
= 47417 47418
+ 6463 8
+ 6463 1
+ 5 47421
= 47420 47422
all 47423
spec 34 1018 5258
spec 47424 7046 47425
spec 47419 3565 47426
subst 47404 47406 47285 47416 47427
refl 47400
law 47429
subst 47403 47399 47285 47428 47430
+ 6034 34889
+ 6283 6719
= 47432 47433
spec 47424 64 47425
spec 47434 47392 47435
subst 47398 47400 47286 47431 47436
* 505 1
+ 3565 47438
+ 1018 47439
+ 6034 47276
= 47441 6719
= 47276 1
+ 64 7046
+ 3565 47444
+ 6283 3207
+ 4574 47446
= 47447 1
+ 3565 7046
+ 64 47449
+ 4574 3207
+ 6283 47451
= 47452 34889
spec 44614 7046 44615
refl 47450
law 47455
subst 47453 47449 47392 47454 47456
spec 46772 7046 46773
subst 47448 47450 47393 47457 47458
= 47276 43836
= 47275 1
* 6752 1
* 47292 5
= 47463 1
+ 59 1056
+ 69 4174
= 47466 1
+ 64 1056
+ 6283 4174
= 47469 34889
refl 47468
law 47471
subst 47470 1056 7046 7072 47472
= 47466 16891
refl 47465
law 47475
subst 47474 59 64 6312 47476
subst 47467 47468 47444 47473 47477
spec 47372 1 47373
subst 47464 47465 47444 47478 47479
= 47275 64
refl 47438
law 47482
subst 47481 505 6752 47385 47483
subst 47461 47462 47444 47480 47484
refl 47439
law 47486
subst 47460 47438 47444 47485 47487
subst 47443 47445 47393 47459 47488
refl 47440
law 47490
subst 47442 47439 47393 47489 47491
+ 1 47276
= 47277 47493
+ 14477 47439
refl 47495
law 47496
subst 47494 14477 1018 34652 47497
subst 47283 47440 47394 47492 47498
subst 47283 47394 47286 47437 47499
subst 47283 47286 47287 47391 47500
subst 47279 128 17 47282 47501
subst 47269 505 142 47274 47502
mp 47265 47266 47503
intro 47504
mp 47262 5258 47505
intro 47506
gen 47507
mp 131 5258 47508
intro 47509
dne 47510
mp 47257 5258 47511
intro 47512
gen 47513
mp 146 5258 47514
intro 47515
dne 47516
intro 47517
intro 47518
gen 47519
gen 47520
gen 47521
gen 47522
mp 173 47252 47523
intro 47524
+ 1549 1
= 47526 148
imp 47527 89
all 47528
imp 47529 89
+ 4695 1
= 47531 1549
imp 47532 89
all 47533
imp 47534 89
+ 1549 8
= 47536 148
spec 47533 8 5258
+ 4695 18
= 47539 6536
+ 7698 1
= 47539 47541
= 47539 1
+ 5 7040
+ 1 47544
+ 505 128
+ 7698 6527
= 1 47547
= 47547 1
+ 6752 6536
+ 47292 6538
= 47551 1
+ 1 7040
+ 5 47553
spec 32 7040 42310
+ 394 6536
+ 5 47556
+ 542 6538
+ 17 47558
= 47559 25
= 47558 1
+ 1 1549
+ 5 4695
= 47563 8
spec 33409 127 33410
refl 47562
law 47566
subst 47564 1549 7040 47565 47567
spec 33300 1 33301
spec 38530 127 47569
subst 47561 47562 47553 47568 47570
refl 47557
law 47572
subst 47560 47556 47553 47571 47573
+ 47292 1
+ 17 1618
= 47575 47576
spec 13269 394 13270
spec 47577 6536 47578
subst 47552 47557 47554 47574 47579
subst 47552 47554 47545 47555 47580
+ 6752 128
+ 47292 6527
= 47583 47575
refl 47582
law 47585
subst 47584 128 6536 6562 47586
+ 1 6527
= 47547 47588
refl 47546
law 47590
subst 47589 505 6752 47385 47591
subst 47549 47582 47550 47587 47592
subst 47549 47550 47545 47581 47593
subst 47548 47546 47545 47594 47591
+ 7040 13
+ 17510 16596
= 47597 1
+ 1 6752
+ 127 47599
+ 5 47292
+ 142 47601
= 47602 1
+ 127 6752
+ 1 47604
+ 142 47292
+ 5 47606
= 47607 8
+ 142 25
= 47609 13266
spec 13316 5 13317
spec 47610 394 47611
refl 47605
law 47613
subst 47608 47604 47544 47612 47614
spec 7059 6752 42446
subst 47603 47605 47545 47615 47616
+ 394 13
+ 127 47618
+ 542 16596
+ 142 47620
= 47621 143
= 47620 1
+ 1 505
+ 5 7698
= 47625 8
refl 47624
law 47627
subst 47626 505 6752 47385 47628
spec 38530 5 47569
subst 47623 47624 47599 47629 47630
refl 47619
law 47632
subst 47622 47618 47599 47631 47633
+ 17510 1
+ 142 1618
= 47635 47636
= 16659 13313
all 47638
spec 23 127 5258
spec 47639 394 47640
spec 47637 13 47641
subst 47598 47619 47600 47634 47642
subst 47598 47600 47545 47617 47643
+ 7040 8
+ 17510 18
= 47646 47635
refl 47645
law 47648
subst 47647 8 13 16618 47649
+ 1 18
= 47539 47651
refl 47536
law 47653
subst 47652 1549 7040 47565 47654
subst 47543 47645 47596 47650 47655
subst 47543 47596 47545 47644 47656
subst 47543 47545 47546 47595 47657
subst 47542 128 17 47282 47658
subst 47540 505 142 47274 47659
mp 47537 47538 47660
intro 47661
mp 47535 5258 47662
intro 47663
gen 47664
mp 131 5258 47665
intro 47666
dne 47667
mp 47530 5258 47668
intro 47669
gen 47670
mp 146 5258 47671
intro 47672
dne 47673
intro 47674
intro 47675
gen 47676
gen 47677
gen 47678
gen 47679
mp 160 47525 47680
intro 47681
= 7057 17
spec 11676 8 5258
+ 394 18
= 47685 1
= 47685 13
= 1 5595
subst 47688 6527 127 5258 39888
subst 4890 127 6527 47689 11393
+ 1 6538
+ 5595 5
= 1 47692
= 47692 1
+ 17462 5
= 47695 1
+ 5 6559
spec 32 142 42310
+ 17 505
= 47699 25
refl 7058
law 47701
subst 47700 143 6559 6767 47702
+ 17462 1
+ 17 1111
= 47704 47705
spec 13269 142 13270
spec 47706 1 47707
subst 47696 7058 47697 47703 47708
subst 47696 47697 47691 47698 47709
= 47692 13
spec 6765 5 6766
refl 7095
law 47713
subst 47711 6527 6538 47712 47714
subst 47694 47226 47691 47710 47715
subst 47693 7095 47691 47716 47714
+ 142 13
+ 394 16596
= 47719 1
+ 5 5595
= 47721 8
refl 47588
law 47723
subst 47722 6527 6538 47712 47724
spec 38531 1 38532
spec 13315 5 47726
subst 47720 47588 47691 47725 47727
= 47685 1111
refl 7057
law 47730
subst 47729 8 13 16618 47731
subst 47686 47718 47691 47728 47732
subst 47686 47691 7095 47717 47733
subst 47687 6527 127 47690 47734
subst 47686 128 17 47282 47735
mp 47683 47684 47736
intro 47737
mp 11678 5258 47738
intro 47739
gen 47740
mp 131 5258 47741
intro 47742
dne 47743
mp 4775 5258 47744
intro 47745
gen 47746
mp 131 5258 47747
intro 47748
dne 47749
intro 47750
intro 47751
gen 47752
gen 47753
gen 47754
mp 141 47682 47755
intro 47756
spec 121 0 5258
= 6102 1
subst 47759 5 1 5258 6106
mp 17261 47758 47760
intro 47761
intro 47762
gen 47763
gen 47764
mp 126 47757 47765
intro 47766
= 7598 208
spec 115 51 5258
mp 47768 47769 7623
intro 47770
gen 47771
mp 118 47767 47772
intro 47773
spec 110 1 5258
mp 3 47775 15377
intro 47776
gen 47777
mp 113 47774 47778
intro 47779
= 7605 1
spec 105 0 5258
mp 47781 47782 7609
intro 47783
gen 47784
mp 108 47780 47785
intro 47786
= 39493 0
spec 100 0 5258
mp 47788 47789 39542
intro 47790
gen 47791
mp 103 47787 47792
intro 47793
spec 95 1 5258
mp 56 47795 13387
intro 47796
gen 47797
mp 98 47794 47798
intro 47799
spec 90 51 5258
mp 53 47801 13475
intro 47802
gen 47803
mp 93 47800 47804
intro 47805
* 69 208
* 17 236
= 47807 47808
imp 84 47809
all 47810
* 5 39493
= 1451 47812
ind 84
* 69 0
= 47815 1
= 14030 70
= 1 882
refl 39493
law 47819
subst 47818 39493 0 39542 47820
refl 882
law 47822
subst 47817 0 39493 47821 47823
= 1 14030
mul0 5
law 47826
subst 47825 882 0 47827 47823
subst 11386 882 47812 47824 47828
mul0 59
law 47830
subst 47816 0 47812 47829 47831
mp 47813 47814 47832
* 378 6
= 47834 1
+ 82 69
* 378 5
+ 47837 378
= 47838 1
+ 83 69
+ 45003 378
= 47841 1
+ 59 5
* 17 47843
+ 69 17
* 127 47845
= 47846 268
= 1 46653
mulS 5 1
law 47849
refl 236
law 47851
subst 47848 236 47843 47850 47852
refl 47844
law 47854
subst 47847 47843 236 47853 47855
= 1 47846
* 127 4250
+ 45003 268
= 47858 47859
spec 6554 59 6555
spec 47860 5 47861
subst 47857 47844 47840 47862 47855
subst 47842 47844 47808 47856 47863
= 47838 44173
refl 47836
law 47866
subst 47865 82 83 5258 47867
subst 47839 47840 47808 47864 47868
mulS 69 1
law 47870
subst 47835 47836 47808 47869 47871
intro 47872
gen 47873
mp 47811 47833 47874
gen 47875
gen 47876
mp 87 47806 47877
intro 47878
* 4144 5
= 47880 1
* 1 18
* 5 4144
= 47883 1
+ 5936 64
+ 3565 6283
= 47886 1
+ 70 64
+ 163 6283
= 47889 13982
spec 66 1 5258
spec 65 5 47891
refl 47888
law 47893
subst 47890 64 59 47892 47894
= 47886 46726
spec 65 17 47891
refl 47885
law 47898
subst 47896 5936 70 47897 47899
subst 47887 47888 77 47895 47900
spec 13466 5 13468
subst 47884 47885 77 47901 47902
* 4144 1
* 1 4144
= 47904 47905
spec 66 18 5258
spec 47906 1 47907
subst 47881 47882 77 47903 47908
gen 47909
gen 47910
gen 47911
mp 81 47879 47912
intro 47913
* 17 46850
+ 69 235
= 47915 47916
imp 72 47917
all 47918
* 5 7605
+ 59 882
= 47920 47921
ind 72
* 17 6100
= 47924 1
+ 59 0
+ 69 0
= 47927 4250
refl 47926
law 47929
subst 47928 0 882 47828 47930
= 1 47927
add0 59
law 47933
subst 47932 47926 59 47934 47930
subst 10017 47926 47921 47931 47935
= 47924 70
refl 47920
law 47938
subst 47937 7605 1 7609 47939
subst 47925 59 47921 47936 47940
mp 47922 47923 47941
* 127 46864
= 47943 1
* 17 9
* 127 1338
= 47946 1
+ 68 17
* 127 18
+ 47949 127
= 47950 1
+ 71 17
+ 378 163
+ 47953 127
= 47954 1
+ 70 17
+ 69 47956
+ 163 127
+ 378 47958
= 47959 4406
mulS 17 1
law 47961
subst 46574 235 47956 47962 46576
refl 47957
law 47964
subst 47960 47956 235 47963 47965
+ 47953 1
+ 378 13982
= 47967 47968
+ 15430 1
+ 4437 8
= 47970 47971
all 47972
spec 23 69 5258
spec 47973 70 47974
spec 47969 17 47975
subst 47955 47957 47916 47966 47976
= 47950 6536
refl 47948
law 47979
subst 47978 68 71 5258 47980
subst 47951 47952 47916 47977 47981
mulS 17 8
law 47983
subst 47947 47948 47916 47982 47984
= 47943 268
refl 47915
law 47987
subst 47986 46850 9 46867 47988
subst 47944 47945 47916 47985 47989
intro 47990
gen 47991
mp 47919 47942 47992
gen 47993
gen 47994
mp 75 47914 47995
intro 47996
= 236 45855
imp 65 47998
all 47999
= 39493 48
ind 65
= 882 1
subst 13967 48 0 13965 13969
subst 48003 0 48 48004 39542
mp 48001 48002 48005
= 46653 1
= 47845 1
+ 64 5
= 1 37757
spec 62 1 5258
spec 61 5 48011
refl 45855
law 48013
subst 48010 45855 48009 48012 48014
= 47845 42
refl 47843
law 48017
subst 48016 59 64 5258 48018
subst 48008 48009 45855 48015 48019
subst 48007 47843 45855 48020 47850
intro 48021
gen 48022
mp 48000 48006 48023
gen 48024
mp 67 47997 48025
intro 48026
* 6 208
+ 236 208
= 48028 48029
imp 61 48030
all 48031
+ 39493 0
= 45973 48033
ind 61
= 45977 1
+ 882 0
= 1 48037
add0 39493
law 48039
refl 48033
law 48041
subst 48038 48033 39493 48040 48042
subst 11386 39493 48033 48043 47821
subst 48036 0 48033 48044 45981
mp 48034 48035 48045
* 183 6
= 48047 1
+ 1124 183
= 48049 1
+ 60 6
+ 69 5
+ 48052 183
= 48053 1
+ 60 5
s 48055
+ 48052 17
s 48057
= 48058 1
+ 47843 1
s 48060
+ 47845 5
s 48062
= 48063 1
+ 47843 208
+ 47845 6
= 48066 47070
refl 48065
law 48068
subst 48067 47843 236 47853 48069
= 1 48066
addS 47843 1
law 48072
subst 48071 48065 48061 48073 48069
subst 48064 48065 48029 48070 48074
= 48058 208
+ 48052 1
+ 4250 5
= 48077 48078
+ 475 1
+ 4406 5
= 48080 48081
all 48082
spec 29 59 5258
spec 48083 1 48084
spec 48079 5 48085
refl 48056
law 48087
subst 48076 48055 48060 48086 48088
subst 48059 48061 48029 48075 48089
addS 60 5
law 48091
subst 48054 48056 48029 48090 48092
= 48049 47074
subst 48094 58 60 5258 46093
subst 48050 48051 48029 48093 48095
mulS 6 1
law 48097
subst 48048 46091 48029 48096 48098
intro 48099
gen 48100
mp 48032 48046 48101
gen 48102
mp 63 48027 48103
intro 48104
* 51 208
= 48106 208
imp 56 48107
all 48108
= 38320 0
ind 56
mp 48110 48111 38402
* 51 6
= 48113 1
+ 55 51
+ 749 51
= 48116 1
+ 55 0
s 48118
+ 749 0
s 48120
= 48121 1
s 55
= 750 208
refl 48123
law 48125
subst 48124 55 1 5258 48126
= 48121 208
add0 55
law 48129
refl 48119
law 48131
subst 48128 48118 55 48130 48132
subst 48122 48123 208 48127 48133
addS 55 0
law 48135
subst 48117 48119 208 48134 48136
mulS 51 1
law 48138
subst 48114 48115 208 48137 48139
intro 48140
gen 48141
mp 48109 48112 48142
mp 57 48105 48143
intro 48144
= 13457 1
+ 39493 1
+ 882 5
= 48148 1
= 48148 13
refl 48147
law 48151
subst 48150 39493 0 39542 48152
subst 48149 2 1 15377 48153
mulS 1 0
law 48155
subst 48146 48147 1 48154 48156
gen 48157
mp 54 48145 48158
intro 48159
* 0 208
= 48161 0
imp 49 48162
all 48163
* 0 0
= 48165 0
ind 49
mul0 0
law 48168
mp 48166 48167 48169
* 0 6
= 48171 1
+ 48 0
+ 13966 0
= 48174 1
add0 48
law 48176
subst 48175 48 0 5258 48177
mulS 0 1
law 48179
subst 48172 48173 0 48178 48180
intro 48181
gen 48182
mp 48164 48170 48183
mp 50 48160 48184
intro 48185
= 128 25
imp 48187 10015
= 143 8
imp 48189 15449
all 48190
spec 40 17 5258
spec 48191 5 48192
spec 48188 1 48193
= 150 1
= 13241 1
spec 14 5 7602
subst 48196 13 8 48197 5258
subst 48195 42 8 48198 38570
mp 36 48194 48199
intro 48200
gen 48201
gen 48202
gen 48203
mp 47 48186 48204
intro 48205
+ 17 208
= 48207 46850
imp 48208 37
imp 38 48209
all 48210
= 6100 7605
imp 48212 119
ind 38
subst 47759 7605 1 7609 5258
subst 4449 6100 1 48215 6919
intro 48216
mp 48213 48214 48217
= 47111 9
inj 25 8
law 48220
= 13237 1
subst 48222 46850 9 46867 5258
= 1 13237
addS 17 1
law 48225
refl 48207
law 48227
subst 48224 48207 47111 48226 48228
subst 47113 48207 9 48223 48229
mp 48219 48221 48230
mp 36 5258 48231
intro 48232
intro 48233
gen 48234
mp 48211 48218 48235
gen 48236
gen 48237
mp 41 48206 48238
intro 48239
+ 127 18
= 48241 1
+ 4144 5
= 48243 1
+ 16596 1
+ 4160 1
= 48246 42682
spec 13269 17 13270
spec 48247 1 48248
= 48243 13
spec 7636 5 7637
refl 19
law 48252
subst 48250 18 16596 48251 48253
subst 48244 48245 31 48249 48254
= 1 48243
= 11523 42681
spec 7097 5 7098
spec 48257 1 48258
subst 48256 19 20 48259 48253
subst 48242 19 31 48255 48260
gen 48261
gen 48262
gen 48263
mp 35 48240 48264
intro 48265
+ 17 13
+ 150 17
= 1 48268
spec 7097 1 7098
spec 13268 5 48270
refl 26
law 48272
subst 48269 26 48267 48271 48273
= 48241 128
refl 20
law 48276
subst 48275 8 13 16618 48277
subst 48242 48267 26 48274 48278
subst 48244 20 26 48279 48259
gen 48280
gen 48281
gen 48282
mp 30 48266 48283
intro 48284
+ 18 208
+ 17 46850
= 48286 48287
imp 21 48288
all 48289
+ 8 0
+ 5 7605
= 48291 48292
ind 21
+ 18 0
= 48295 1
= 18 25
= 1 6100
refl 7605
law 48299
subst 48298 7605 1 7609 48300
subst 48297 1 7605 48301 6929
add0 8
law 48303
subst 48296 8 48292 48302 48304
mp 48293 48294 48305
+ 4144 6
= 48307 1
s 19
s 48243
= 48310 1
s 20
s 48241
= 48313 1
+ 17 9
+ 127 1338
= 48316 128
refl 48315
law 48318
subst 48317 9 46850 46870 48319
= 1 48316
addS 17 8
law 48322
subst 48321 48315 48312 48323 48319
subst 48314 48315 48287 48320 48324
= 48310 208
refl 48309
law 48327
subst 48326 19 20 5258 48328
subst 48311 48312 48287 48325 48329
addS 18 1
law 48331
subst 48308 48309 48287 48330 48332
intro 48333
gen 48334
mp 48290 48306 48335
gen 48336
gen 48337
mp 24 48285 48338
intro 48339
= 46850 44351
imp 14 48341
all 48342
= 7605 2
ind 14
= 1 16649
subst 48346 2 1 15377 27787
subst 17261 1 2 48347 7609
mp 48344 48345 48348
s 13
= 1 44354
spec 11 1 5258
spec 10 5 48352
subst 48351 44351 48350 48353 44382
= 1338 208
refl 9
law 48356
subst 48355 8 13 5258 48357
subst 46863 48350 44351 48354 48358
subst 47082 9 44351 48359 46867
intro 48360
gen 48361
mp 48343 48349 48362
gen 48363
mp 16 48340 48364
intro 48365
+ 6 208
s 46850
= 48367 48368
imp 10 48369
all 48370
+ 208 0
= 48372 7606
ind 10
+ 6 0
= 48375 1
subst 47026 1 7605 48301 7621
add0 208
law 48378
subst 48376 208 7606 48377 48379
mp 48373 48374 48380
+ 183 6
= 48382 1
s 7
s 44357
= 48385 1
s 9
s 1338
= 48388 208
refl 48387
law 48390
subst 48389 9 46850 46870 48391
= 48385 208
refl 48384
law 48394
subst 48393 7 9 5258 48395
subst 48386 48387 48368 48392 48396
addS 6 1
law 48398
subst 48383 48384 48368 48397 48399
intro 48400
gen 48401
mp 48371 48381 48402
gen 48403
mp 12 48366 48404
intro 48405
+ 0 208
= 48407 208
imp 3 48408
all 48409
= 38394 0
ind 3
mp 48411 48412 31682
+ 0 6
= 48414 1
s 2
s 16649
= 48417 208
refl 48416
law 48419
subst 48418 2 1 5258 48420
addS 0 1
law 48422
subst 48415 48416 208 48421 48423
intro 48424
gen 48425
mp 48410 48413 48426
mp 4 48406 48427"
open FermatStandalonePeanis.ReplayBlock
theorem goalOk : allowed FermatStandalonePeanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take FermatStandalonePeanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FermatStandalonePeanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FermatStandalonePeanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FermatStandalonePeanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FermatStandalonePeanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FermatStandalonePeanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FermatStandalonePeanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FermatStandalonePeanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FermatStandalonePeanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FermatStandalonePeanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FermatStandalonePeanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FermatStandalonePeanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take FermatStandalonePeanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take FermatStandalonePeanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take FermatStandalonePeanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take FermatStandalonePeanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take FermatStandalonePeanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take FermatStandalonePeanis.Theory.pa part16.rest 8
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take FermatStandalonePeanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take FermatStandalonePeanis.Theory.pa part18.rest 14
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take FermatStandalonePeanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take FermatStandalonePeanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take FermatStandalonePeanis.Theory.pa part21.rest 10
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take FermatStandalonePeanis.Theory.pa part22.rest 2
theorem result23 : part23.passed := by decide +kernel
theorem bodyOk : done FermatStandalonePeanis.Theory.pa target part23.rest := by decide +kernel
theorem verified : FermatStandalonePeanis.accept FermatStandalonePeanis.Theory.pa target certificate := 
  finish FermatStandalonePeanis.Theory.pa target certificate goalOk
    (link FermatStandalonePeanis.Theory.pa target (start certificate) 24 result0
    (link FermatStandalonePeanis.Theory.pa target part0.rest 11 result1
    (link FermatStandalonePeanis.Theory.pa target part1.rest 12 result2
    (link FermatStandalonePeanis.Theory.pa target part2.rest 2 result3
    (link FermatStandalonePeanis.Theory.pa target part3.rest 2 result4
    (link FermatStandalonePeanis.Theory.pa target part4.rest 2 result5
    (link FermatStandalonePeanis.Theory.pa target part5.rest 5 result6
    (link FermatStandalonePeanis.Theory.pa target part6.rest 8 result7
    (link FermatStandalonePeanis.Theory.pa target part7.rest 6 result8
    (link FermatStandalonePeanis.Theory.pa target part8.rest 9 result9
    (link FermatStandalonePeanis.Theory.pa target part9.rest 2 result10
    (link FermatStandalonePeanis.Theory.pa target part10.rest 1 result11
    (link FermatStandalonePeanis.Theory.pa target part11.rest 6 result12
    (link FermatStandalonePeanis.Theory.pa target part12.rest 5 result13
    (link FermatStandalonePeanis.Theory.pa target part13.rest 6 result14
    (link FermatStandalonePeanis.Theory.pa target part14.rest 2 result15
    (link FermatStandalonePeanis.Theory.pa target part15.rest 10 result16
    (link FermatStandalonePeanis.Theory.pa target part16.rest 8 result17
    (link FermatStandalonePeanis.Theory.pa target part17.rest 8 result18
    (link FermatStandalonePeanis.Theory.pa target part18.rest 14 result19
    (link FermatStandalonePeanis.Theory.pa target part19.rest 7 result20
    (link FermatStandalonePeanis.Theory.pa target part20.rest 7 result21
    (link FermatStandalonePeanis.Theory.pa target part21.rest 10 result22
    (link FermatStandalonePeanis.Theory.pa target part22.rest 2 result23 bodyOk))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (n4 = (Nat.succ 0))))) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (0 + (n0 * n6))) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  FermatStandalonePeanis.export_negative verified FermatStandalonePeanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = (n1 + (n0 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → (n4 = (Nat.succ 0))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (n5 = (Nat.succ 0))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ 0))) → (n4 = 0))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (0 + (n0 * n6)))))))))))))))))) :=
  FermatStandalonePeanis.export_correct verified FermatStandalonePeanis.emptyEnv em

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
open FermatStandalonePeanis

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
