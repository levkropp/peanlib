-- Self-contained GosperProdPA.Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GosperProdPA.Peanis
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

end GosperProdPA.Peanis



namespace GosperProdPA.Peanis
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

end GosperProdPA.Peanis



namespace GosperProdPA.Peanis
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

end GosperProdPA.Peanis



namespace GosperProdPA.Peanis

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

end GosperProdPA.Peanis



namespace GosperProdPA.Peanis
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

end GosperProdPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GosperProdPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GosperProdPA.Peanis.Term.var
  | "z" => some ``GosperProdPA.Peanis.Term.zero
  | "s" => some ``GosperProdPA.Peanis.Term.succ
  | "+" => some ``GosperProdPA.Peanis.Term.add
  | "*" => some ``GosperProdPA.Peanis.Term.mul
  | "bot" => some ``GosperProdPA.Peanis.Form.bot
  | "=" => some ``GosperProdPA.Peanis.Form.eq
  | "in" => some ``GosperProdPA.Peanis.Form.mem
  | "imp" => some ``GosperProdPA.Peanis.Form.imp
  | "all" => some ``GosperProdPA.Peanis.Form.allN
  | "allS" => some ``GosperProdPA.Peanis.Form.allS
  | "refl" => some ``GosperProdPA.Peanis.Law.refl
  | "inj" => some ``GosperProdPA.Peanis.Law.injective
  | "nz" => some ``GosperProdPA.Peanis.Law.nonzero
  | "add0" => some ``GosperProdPA.Peanis.Law.addZero
  | "addS" => some ``GosperProdPA.Peanis.Law.addSucc
  | "mul0" => some ``GosperProdPA.Peanis.Law.mulZero
  | "mulS" => some ``GosperProdPA.Peanis.Law.mulSucc
  | "?" => some ``GosperProdPA.Peanis.Proof.hole
  | "hyp" => some ``GosperProdPA.Peanis.Proof.hyp
  | "law" => some ``GosperProdPA.Peanis.Proof.law
  | "intro" => some ``GosperProdPA.Peanis.Proof.intro
  | "mp" => some ``GosperProdPA.Peanis.Proof.app
  | "dne" => some ``GosperProdPA.Peanis.Proof.dne
  | "gen" => some ``GosperProdPA.Peanis.Proof.genN
  | "genS" => some ``GosperProdPA.Peanis.Proof.genS
  | "spec" => some ``GosperProdPA.Peanis.Proof.specN
  | "specS" => some ``GosperProdPA.Peanis.Proof.specS
  | "subst" => some ``GosperProdPA.Peanis.Proof.subst
  | "ind" => some ``GosperProdPA.Peanis.Proof.ind
  | "comp" => some ``GosperProdPA.Peanis.Proof.comp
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

elab "gosperprod_pa_table% " table:str : term => readTable constructorName table.getString

end GosperProdPA.Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace GosperProdPA.Peanis.ReplayBlock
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

end GosperProdPA.Peanis.ReplayBlock


namespace GosperProdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GosperProdPA.Peanis.Form :=
  gosperprod_pa_table% "v n1
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169"
noncomputable def certificate : GosperProdPA.Peanis.Proof :=
  gosperprod_pa_table% "z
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
= 59 122
imp 241 89
all 242
imp 243 89
= 59 17
imp 245 89
all 246
imp 247 89
= 1 51
imp 248 249
imp 244 250
all 251
imp 244 249
imp 248 253
all 254
imp 252 255
all 256
all 257
imp 226 89
all 259
imp 260 89
imp 261 201
all 262
imp 248 248
imp 102 264
all 265
imp 266 89
imp 92 267
imp 268 89
imp 269 89
imp 102 270
imp 271 89
all 272
+ 51 1
= 274 5
imp 275 89
all 276
imp 277 89
imp 278 207
all 279
= 274 6
imp 281 89
all 282
imp 283 89
all 284
s 122
= 7 286
imp 287 89
all 288
imp 289 89
* 286 1
+ 291 5
= 292 17
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
all 303
= 7 122
imp 305 89
all 306
imp 307 89
+ 69 1
= 309 122
imp 310 89
imp 308 311
imp 312 89
imp 313 89
all 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 278 319
all 320
all 321
= 17 0
= 1 122
imp 323 324
= 274 122
imp 326 89
all 327
imp 328 89
* 122 1
+ 330 5
= 331 137
imp 332 89
all 333
imp 334 89
imp 335 89
imp 308 336
imp 337 89
imp 329 338
imp 339 89
imp 325 340
imp 341 89
imp 313 342
all 343
all 344
all 345
all 346
= 5 0
= 1 17
imp 348 349
= 274 17
imp 351 89
all 352
imp 353 89
= 7 17
imp 355 89
all 356
imp 357 89
+ 70 5
= 359 122
imp 360 89
all 361
imp 362 89
imp 363 89
imp 358 364
imp 365 89
imp 354 366
imp 367 89
imp 350 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
imp 183 118
all 376
all 377
= 59 137
imp 379 89
all 380
imp 381 89
imp 244 248
imp 382 383
all 384
imp 385 89
imp 248 386
imp 387 89
imp 388 89
imp 244 389
imp 390 89
imp 382 248
imp 244 392
all 393
imp 394 89
imp 244 395
imp 396 89
imp 397 89
imp 248 398
imp 399 89
imp 391 400
all 401
all 402
all 403
= 330 17
imp 405 89
all 406
imp 407 89
= 330 18
imp 409 89
all 410
imp 411 89
= 330 5
imp 413 89
all 414
imp 415 89
imp 412 416
imp 408 417
all 418
all 419
all 420
imp 412 408
imp 416 422
all 423
all 424
all 425
+ 17 158
+ 0 330
= 427 428
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
= 70 5
imp 436 89
all 437
imp 438 89
imp 435 439
all 440
all 441
v n5
* 443 5
+ 137 444
* 443 1
+ 122 446
= 445 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
+ 122 444
+ 17 446
= 455 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
= 445 456
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 463 470
imp 454 471
all 472
all 473
all 474
all 475
* 137 5
+ 122 477
* 137 1
+ 17 479
= 478 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
+ 17 477
+ 122 479
= 488 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 487 496
all 497
all 498
all 499
= 479 122
imp 501 89
all 502
imp 503 89
imp 487 463
imp 504 505
all 506
all 507
all 508
all 509
imp 439 435
all 511
all 512
= 59 443
imp 514 89
all 515
imp 516 89
imp 517 248
imp 382 518
all 519
imp 520 89
imp 382 521
imp 522 89
imp 523 89
imp 244 524
imp 525 89
imp 244 518
all 527
imp 528 89
imp 382 529
imp 530 89
imp 531 89
imp 248 532
imp 533 89
imp 526 534
imp 454 535
all 536
all 537
all 538
all 539
imp 323 348
= 7 137
imp 542 89
all 543
imp 544 89
* 122 17
+ 546 1
= 547 137
imp 548 89
imp 545 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 329 554
imp 555 89
imp 541 556
imp 557 89
imp 313 558
all 559
all 560
all 561
all 562
imp 348 201
imp 354 316
imp 565 89
imp 564 566
imp 567 89
imp 568 89
all 569
imp 570 89
all 571
all 572
imp 210 358
all 574
all 575
s 137
+ 577 1
s 443
= 578 579
imp 580 89
all 581
imp 582 89
* 577 5
+ 584 122
= 585 443
* 577 1
+ 587 17
= 588 443
imp 589 214
imp 586 590
imp 583 591
all 592
all 593
all 594
all 595
all 596
all 597
+ 286 1
= 599 443
imp 600 89
all 601
imp 602 89
* 137 122
+ 604 17
= 605 443
imp 606 89
imp 603 607
imp 608 89
= 7 443
imp 610 89
all 611
imp 612 89
+ 477 1
= 614 443
imp 615 89
imp 613 616
imp 617 89
= 122 5
= 17 1
imp 620 89
imp 619 621
imp 622 89
imp 618 623
imp 609 624
all 625
all 626
all 627
all 628
all 629
all 630
imp 342 313
imp 558 632
imp 329 633
all 634
all 635
all 636
all 637
imp 342 310
imp 558 639
all 640
all 641
all 642
all 643
+ 137 330
= 427 645
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 370 652
all 653
all 654
all 655
= 122 0
= 5 17
imp 657 658
= 274 137
imp 660 89
all 661
imp 662 89
= 179 137
imp 664 89
all 665
imp 666 89
+ 479 17
= 668 122
imp 669 89
all 670
imp 671 89
imp 672 89
imp 667 673
imp 674 89
imp 663 675
imp 676 89
imp 659 677
imp 678 89
imp 517 392
all 680
imp 681 89
imp 244 682
imp 683 89
imp 684 89
imp 382 685
imp 686 89
imp 534 687
imp 679 688
all 689
all 690
all 691
all 692
= 25 122
imp 694 89
all 695
imp 696 89
imp 391 89
all 698
imp 699 89
imp 697 700
all 701
all 702
all 703
all 700
all 705
imp 439 416
imp 408 707
all 708
all 709
all 710
* 546 1
= 712 158
imp 713 89
all 714
imp 715 89
imp 439 716
all 717
all 718
all 719
imp 323 89
imp 716 439
imp 721 722
all 723
all 724
all 725
= 330 443
imp 727 89
all 728
imp 729 89
= 330 137
imp 731 89
all 732
imp 733 89
v n6
= 59 735
imp 736 89
all 737
imp 738 89
imp 517 382
imp 739 740
all 741
imp 742 89
imp 734 743
imp 744 89
imp 745 89
imp 730 746
imp 747 89
* 17 443
= 59 749
imp 750 89
all 751
imp 752 89
* 17 137
= 59 754
imp 755 89
all 756
imp 757 89
* 17 122
= 59 759
imp 760 89
all 761
imp 762 89
imp 758 763
imp 753 764
imp 748 765
all 766
all 767
all 768
all 769
all 770
imp 114 439
all 772
all 773
= 55 17
imp 775 89
all 776
imp 777 89
= 59 51
imp 779 89
all 780
imp 781 89
imp 248 782
imp 244 783
all 784
imp 785 89
imp 97 786
imp 787 89
imp 788 89
imp 778 789
imp 790 89
imp 252 791
all 792
all 793
= 330 69
imp 795 89
all 796
imp 797 89
imp 408 798
all 799
all 800
all 801
= 59 546
imp 803 89
all 804
imp 805 89
imp 806 244
imp 244 806
imp 808 89
imp 807 809
imp 810 89
imp 255 811
all 812
all 813
all 814
imp 382 249
imp 248 816
all 817
imp 806 248
imp 248 806
imp 820 89
imp 819 821
imp 822 89
imp 818 823
all 824
all 825
all 826
imp 382 250
all 828
imp 252 829
imp 408 830
all 831
all 832
all 833
= 59 604
imp 835 89
all 836
imp 837 89
imp 838 250
all 839
imp 252 840
imp 829 841
all 842
all 843
all 844
imp 517 253
all 846
imp 382 253
all 848
imp 517 250
all 850
* 443 137
= 59 852
imp 853 89
all 854
imp 855 89
imp 806 249
imp 856 857
all 858
imp 829 859
imp 851 860
imp 849 861
imp 847 862
all 863
all 864
all 865
all 866
imp 829 847
imp 439 868
imp 504 869
all 870
all 871
all 872
all 873
= 25 69
imp 875 89
all 876
imp 877 89
imp 278 878
all 879
all 880
imp 202 118
imp 439 882
all 883
all 884
= 48 5
imp 886 89
all 887
imp 888 89
imp 889 201
all 890
imp 248 114
imp 439 892
all 893
all 894
imp 782 249
all 896
= 69 137
= 70 122
imp 899 252
imp 898 900
imp 329 901
imp 748 902
all 903
all 904
all 905
all 906
all 907
= 70 137
imp 909 89
all 910
imp 911 89
imp 899 89
all 913
imp 914 89
imp 382 244
imp 517 916
all 917
imp 918 89
imp 915 919
imp 920 89
imp 921 89
imp 912 922
imp 923 89
* 5 17
* 925 1
* 5 137
= 926 927
imp 928 89
all 929
imp 930 89
* 5 122
= 926 932
imp 933 89
all 934
imp 935 89
all 765
imp 937 89
imp 936 938
imp 939 89
imp 940 89
imp 931 941
imp 942 89
imp 924 943
all 944
all 945
all 946
all 947
* 735 443
* 949 1
v n10
v n9
* 951 952
= 950 953
imp 954 89
all 955
imp 956 89
v n8
v n7
* 958 959
= 950 960
imp 961 89
all 962
imp 963 89
v n11
* 965 951
= 59 966
imp 967 89
all 968
imp 969 89
* 952 958
= 59 971
imp 972 89
all 973
imp 974 89
* 959 735
= 59 976
imp 977 89
all 978
imp 979 89
imp 975 980
imp 970 981
all 982
imp 983 89
imp 964 984
imp 985 89
imp 986 89
imp 957 987
imp 988 89
hyp
imp 739 816
all 991
imp 517 816
all 993
imp 739 250
all 995
= 59 949
imp 997 89
all 998
imp 999 89
= 59 156
imp 1001 89
all 1002
imp 1003 89
imp 1004 249
imp 1000 1005
all 1006
imp 851 1007
imp 996 1008
imp 994 1009
imp 992 1010
= 59 959
imp 1012 89
all 1013
imp 1014 89
imp 1015 253
all 1016
imp 739 253
all 1018
imp 1015 250
all 1020
imp 980 857
all 1022
imp 996 1023
imp 1021 1024
imp 1019 1025
imp 1017 1026
all 1027
= 59 958
imp 1029 89
all 1030
imp 1031 89
imp 1032 253
all 1033
imp 1032 250
all 1035
* 958 137
= 59 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 857
all 1042
imp 829 1043
imp 1036 1044
imp 849 1045
imp 1034 1046
all 1047
all 1048
spec 866 122 990
spec 1049 17 1050
spec 1028 5 1051
spec 1011 1 1052
= 59 965
imp 1054 89
all 1055
imp 1056 89
= 59 952
imp 1058 89
all 1059
imp 1060 89
imp 1061 249
imp 1057 1062
all 1063
= 70 958
imp 1065 89
all 1066
imp 1067 89
= 479 951
imp 1069 89
all 1070
imp 1071 89
= 446 965
imp 1073 89
all 1074
imp 1075 89
v n12
= 59 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 250
all 1082
imp 1083 992
imp 416 1084
imp 1076 1085
* 735 1
= 1087 1077
imp 1088 89
all 1089
imp 1090 89
v n13
= 59 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 250
all 1097
imp 1098 1017
imp 439 1099
imp 1091 1100
all 1101
* 959 1
= 1103 122
imp 1104 89
all 1105
imp 1106 89
imp 829 1034
imp 439 1108
imp 1107 1109
all 1110
all 1111
spec 873 122 990
spec 1112 952 1113
spec 1102 5 1114
spec 1086 959 1115
* 122 443
= 1117 952
spec 1070 443 990
* 137 735
= 1120 1
* 443 122
* 735 137
= 1 1123
* 1 735
= 1087 1125
spec 66 443 990
spec 1126 122 1127
refl 1122
law 1129
subst 1124 1122 1117 1128 1130
subst 1121 1122 952 990 1131
mp 1118 1119 1132
intro 1133
mp 1072 1116 1134
= 927 959
spec 1066 137 990
= 749 1
* 443 17
= 1 1139
* 1 443
= 446 1141
spec 66 137 990
spec 1142 5 1143
refl 477
law 1145
subst 1140 477 927 1144 1146
subst 1138 477 959 990 1147
mp 1136 1137 1148
intro 1149
mp 1068 1135 1150
mp 1064 1151 990
mp 847 1053 1152
= 477 959
= 156 958
= 274 443
imp 1156 89
all 1157
imp 1158 89
= 446 952
imp 1160 89
all 1161
imp 1162 89
= 446 958
imp 1164 89
all 1165
imp 1166 89
= 59 951
imp 1168 89
all 1169
imp 1170 89
imp 1061 739
imp 1171 1172
all 1173
imp 1174 89
imp 1167 1175
imp 1176 89
imp 1177 89
imp 1163 1178
imp 1179 89
= 1087 951
imp 1181 89
all 1182
imp 1183 89
= 1087 952
imp 1185 89
all 1186
imp 1187 89
imp 1171 1015
imp 1057 1189
all 1190
imp 1191 89
imp 1188 1192
imp 1193 89
imp 1194 89
imp 1184 1195
imp 1196 89
= 274 735
imp 1198 89
all 1199
imp 1200 89
= 1122 952
imp 1164 851
imp 1202 1203
imp 1201 1204
imp 1197 1205
= 1103 965
imp 1207 89
all 1208
imp 1209 89
= 1103 951
imp 1211 89
all 1212
imp 1213 89
imp 1057 1032
imp 1081 1215
all 1216
imp 1217 89
imp 1214 1218
imp 1219 89
imp 1220 89
imp 1210 1221
imp 1222 89
= 274 959
imp 1224 89
all 1225
imp 1226 89
* 735 5
= 1228 951
imp 1185 252
imp 1229 1230
imp 1227 1231
imp 1223 1232
all 1233
= 330 1077
imp 1235 89
all 1236
imp 1237 89
= 330 965
imp 1239 89
all 1240
imp 1241 89
imp 1081 382
imp 1096 1243
all 1244
imp 1245 89
imp 1242 1246
imp 1247 89
imp 1248 89
imp 1238 1249
imp 1250 89
= 69 965
= 70 951
imp 1253 252
imp 1252 1254
imp 329 1255
imp 1251 1256
all 1257
all 1258
= 330 1092
imp 1260 89
all 1261
imp 1262 89
v n14
= 59 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 740
all 1269
imp 1270 89
imp 734 1271
imp 1272 89
imp 1273 89
imp 1263 1274
imp 1275 89
= 69 1077
imp 1277 900
imp 329 1278
imp 1276 1279
all 1280
all 1281
all 1282
spec 907 958 990
spec 1283 959 1284
spec 1259 137 1285
spec 1234 17 1286
spec 1206 5 1287
mp 1180 1288 990
mp 1159 1289 990
mp 1155 1290 990
mp 1154 1291 990
mp 849 1153 1292
= 446 735
= 1087 959
imp 1295 89
all 1296
imp 1297 89
imp 1032 1015
imp 1057 1299
all 1300
imp 1301 89
imp 1298 1302
imp 1303 89
imp 1304 89
imp 1184 1305
imp 1306 89
= 1103 958
imp 1308 89
all 1309
imp 1310 89
imp 1061 1032
imp 1081 1312
all 1313
imp 1314 89
imp 1311 1315
imp 1316 89
imp 1317 89
imp 1210 1318
imp 1319 89
= 1123 951
imp 1295 996
imp 1321 1322
imp 1227 1323
imp 1320 1324
* 958 1
= 1326 1077
imp 1327 89
all 1328
imp 1329 89
= 1326 952
imp 1331 89
all 1332
imp 1333 89
imp 1171 1061
imp 1096 1335
all 1336
imp 1337 89
imp 1334 1338
imp 1339 89
imp 1340 89
imp 1330 1341
imp 1342 89
= 274 958
imp 1344 89
all 1345
imp 1346 89
* 959 5
= 1348 965
imp 1308 252
imp 1349 1350
imp 1347 1351
imp 1343 1352
all 1353
= 330 951
imp 1355 89
all 1356
imp 1357 89
imp 1057 382
imp 1268 1359
all 1360
imp 1361 89
imp 1358 1362
imp 1363 89
imp 1364 89
imp 1263 1365
imp 1366 89
= 70 952
imp 1368 252
imp 1277 1369
imp 329 1370
imp 1367 1371
all 1372
all 1373
= 330 1264
imp 1375 89
all 1376
imp 1377 89
v n15
= 59 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 740
all 1384
imp 1385 89
imp 734 1386
imp 1387 89
imp 1388 89
imp 1378 1389
imp 1390 89
= 69 1092
imp 1392 900
imp 329 1393
imp 1391 1394
all 1395
all 1396
all 1397
spec 907 952 990
spec 1398 735 1399
spec 1374 443 1400
spec 1354 122 1401
spec 1325 1 1402
mp 1307 1403 990
mp 1201 1404 990
mp 1202 1405 990
mp 1294 1406 990
mp 851 1293 1407
imp 1032 249
imp 1171 1409
all 1410
= 330 952
imp 1412 89
all 1413
imp 1414 89
imp 1057 250
all 1416
imp 1417 847
imp 439 1418
imp 1072 1419
imp 1083 1019
imp 439 1421
imp 1076 1422
all 1423
= 1087 122
imp 1425 89
all 1426
imp 1427 89
imp 829 1017
imp 439 1429
imp 1428 1430
all 1431
all 1432
spec 873 17 990
spec 1433 958 1434
spec 1424 1 1435
spec 1420 735 1436
= 754 958
spec 1413 137 990
= 1117 1
= 1 1122
spec 1142 17 1143
refl 156
law 1443
subst 1441 156 754 1442 1444
subst 1440 156 958 990 1445
mp 1438 1439 1446
intro 1447
mp 1415 1437 1448
= 1141 735
spec 1013 443 990
* 5 735
= 1452 1
= 1 1228
spec 1126 1 1127
refl 446
law 1456
subst 1454 446 1141 1455 1457
subst 1453 446 735 990 1458
mp 1450 1451 1459
intro 1460
mp 1015 1449 1461
mp 1411 1462 990
mp 829 1408 1463
mp 859 990 1464
* 1077 965
= 59 1466
imp 1467 89
all 1468
imp 1469 89
= 59 953
imp 1471 89
all 1472
imp 1473 89
imp 1474 248
imp 1470 1475
all 1476
imp 1477 89
imp 975 1478
imp 1479 89
imp 1480 89
imp 970 1481
imp 1482 89
* 852 51
* 949 51
= 1485 1
* 137 443
= 1 949
spec 1126 137 1127
refl 852
law 1490
subst 1488 852 1487 1489 1491
* 1487 51
spec 53 1487 990
= 1485 52
refl 1484
law 1496
subst 1495 852 1487 1489 1497
subst 1486 1493 1487 1494 1498
subst 1486 1487 852 1492 1499
* 976 51
* 1501 1
= 1502 966
imp 1503 89
all 1504
imp 1505 89
= 1502 5
imp 1507 89
all 1508
imp 1509 89
* 960 51
= 59 1511
imp 1512 89
all 1513
imp 1514 89
imp 248 1515
imp 1470 1516
all 1517
imp 1518 89
imp 1510 1519
imp 1520 89
imp 1521 89
imp 1506 1522
imp 1523 89
* 852 59
* 949 69
= 1526 1
* 477 446
* 1139 1228
= 1529 1
* 959 446
* 958 1228
= 1532 1326
refl 1531
law 1534
subst 1533 446 735 990 1535
* 1 1228
= 1529 1537
refl 1528
law 1539
subst 1538 477 959 990 1540
subst 1530 1531 976 1536 1541
* 5 1487
* 1 1543
= 1 1529
* 927 1141
* 749 1452
= 1547 1
* 1 1487
* 5 1549
* 443 735
* 5 1551
* 17 1552
= 1553 1
* 64 1487
* 5 70
= 926 1556
spec 86 1 990
spec 85 5 1558
spec 1557 1487 1559
* 59 1487
* 69 1551
* 1 1551
= 1562 1563
* 1 17
= 70 1565
spec 66 5 990
spec 1566 1 1567
refl 1561
law 1569
subst 1564 59 64 1568 1570
= 1 1562
* 158 1
* 122 59
= 1573 1574
all 1575
spec 86 5 990
spec 1576 1 1577
spec 84 1487 1578
subst 1572 1561 1550 1579 1570
subst 1554 1561 1555 1571 1580
subst 1554 1555 1544 1560 1581
* 137 1141
* 5 1583
* 443 1452
* 17 1585
= 1586 70
= 1585 1
* 1 137
* 1589 443
* 5 443
* 1591 1
* 5 446
= 1592 1593
spec 85 137 1558
spec 1594 443 1595
* 479 443
* 444 735
= 1598 1125
spec 1142 1 1143
refl 1597
law 1601
subst 1599 479 1589 1600 1602
= 1 1598
* 444 1
* 443 59
= 1605 1606
* 1228 1
* 735 59
= 1608 1609
all 1610
spec 86 137 990
spec 1611 1 1612
spec 1607 443 1613
subst 1604 1597 1583 1614 1602
subst 1588 1597 1590 1603 1615
subst 1588 1590 1549 1596 1616
refl 1584
law 1618
subst 1587 1583 1549 1617 1619
* 749 1
* 17 446
= 1621 1622
spec 1576 137 1577
spec 1623 1141 1624
subst 1548 1584 1550 1620 1625
subst 1548 1550 1544 1582 1626
* 927 446
* 749 1228
= 1629 1621
refl 1628
law 1631
subst 1630 446 1141 1455 1632
subst 1538 477 927 1144 1540
subst 1530 1628 1546 1633 1634
subst 1530 1546 1544 1627 1635
subst 1545 1528 1544 1636 1540
* 1487 64
* 1551 925
= 1639 1
* 1 1591
* 137 1641
* 17 735
* 5 1643
* 443 1644
= 1645 1
* 137 1591
* 1 1647
* 443 1643
* 5 1649
= 1650 59
= 1649 1
* 927 443
spec 1623 443 1624
* 477 443
* 1139 735
= 1656 1125
refl 1655
law 1658
subst 1657 477 927 1144 1659
= 1 1656
* 1139 1
* 443 70
= 1662 1663
spec 1611 5 1612
spec 1664 443 1665
subst 1661 1655 1647 1666 1659
subst 1652 1655 1653 1660 1667
subst 1652 1653 1543 1654 1668
refl 1648
law 1670
subst 1651 1647 1543 1669 1671
* 1589 1591
spec 1594 1591 1595
* 479 1591
* 444 1643
* 1 1643
= 1676 1677
refl 1675
law 1679
subst 1678 479 1589 1600 1680
= 1 1676
spec 1607 1591 1613
subst 1682 1675 1642 1683 1680
subst 1646 1675 1673 1681 1684
subst 1646 1673 1648 1674 1685
subst 1646 1648 1544 1672 1686
* 443 64
* 137 1688
* 735 925
* 443 1690
= 1691 446
= 1690 1
* 1 444
* 735 17
* 5 1695
= 1696 59
spec 1126 5 1127
refl 1694
law 1699
subst 1697 444 1591 1698 1700
* 1141 5
* 1452 1
* 5 1087
= 1703 1704
spec 85 443 1558
spec 1705 5 1706
* 446 5
* 1228 17
= 1709 1565
refl 1708
law 1711
subst 1710 446 1141 1455 1712
= 1 1709
* 1348 1
* 959 59
= 1715 1716
all 1717
spec 86 443 990
spec 1718 1 1719
spec 1610 5 1720
subst 1714 1708 1688 1721 1712
subst 1693 1708 1702 1713 1722
subst 1693 1702 1694 1707 1723
subst 1693 1694 1641 1701 1724
refl 1689
law 1726
subst 1692 1688 1641 1725 1727
* 1551 1
* 443 1087
= 1729 1730
spec 1611 443 1612
spec 1731 64 1732
subst 1640 1689 1642 1728 1733
subst 1640 1642 1544 1687 1734
* 1487 59
* 1551 69
= 1737 1729
refl 1736
law 1739
subst 1738 59 64 1568 1740
* 1 69
= 1526 1742
refl 1525
law 1744
subst 1743 852 1487 1489 1745
subst 1527 1736 1638 1741 1746
subst 1527 1638 1544 1735 1747
subst 1527 1544 1528 1637 1748
subst 1527 1528 976 1542 1749
* 976 546
= 1502 1751
imp 1752 89
all 1753
imp 1754 89
* 960 604
= 59 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 1515
imp 248 1761
all 1762
imp 1763 89
imp 1755 1764
imp 1765 89
imp 1766 89
imp 1510 1767
imp 1768 89
* 852 546
* 949 604
= 1771 1
* 1122 156
* 1123 1122
= 1774 1
* 952 156
* 951 1122
* 951 1
= 1777 1778
refl 1776
law 1780
subst 1779 156 958 990 1781
* 1 1122
= 1774 1783
refl 1773
law 1785
subst 1784 1122 952 990 1786
subst 1775 1776 971 1782 1787
* 122 1487
* 17 1789
= 1 1774
* 1117 754
* 1120 1117
= 1793 1
* 17 1487
* 122 1795
* 122 1551
* 137 1797
= 1798 1
* 759 1487
* 122 137
* 1801 1
* 122 479
= 1802 1803
* 477 1
* 137 59
= 1805 1806
all 1807
spec 86 17 990
spec 1808 122 1809
spec 1804 1487 1810
* 546 1487
* 604 1551
= 1813 1563
= 479 1589
spec 66 122 990
spec 1815 17 1816
refl 1812
law 1818
subst 1814 546 759 1817 1819
= 1 1813
* 604 1
* 137 330
= 1822 1823
all 1607
spec 86 122 990
spec 1825 17 1826
spec 1824 1487 1827
subst 1821 1812 1796 1828 1819
subst 1799 1812 1800 1820 1829
subst 1799 1800 1790 1811 1830
* 443 754
* 122 1832
* 735 1117
* 137 1834
= 1835 479
= 1834 1
* 17 852
* 122 949
= 1839 330
refl 1838
law 1841
subst 1840 852 1487 1489 1842
* 749 137
* 122 735
* 1845 1
* 122 1087
= 1846 1847
spec 1808 443 1809
spec 1848 137 1849
* 1139 137
* 735 122
* 1852 443
= 1853 1141
spec 1126 17 1127
refl 1851
law 1856
subst 1854 1139 749 1855 1857
= 1 1853
* 1852 1
* 735 330
= 1860 1861
spec 1718 17 1719
spec 1862 137 1863
subst 1859 1851 1832 1864 1857
subst 1837 1851 1844 1858 1865
subst 1837 1844 1838 1850 1866
subst 1837 1838 1795 1843 1867
refl 1833
law 1869
subst 1836 1832 1795 1868 1870
* 1120 1
* 137 1087
= 1872 1873
spec 1825 443 1826
spec 1874 754 1875
subst 1794 1833 1796 1871 1876
subst 1794 1796 1790 1831 1877
* 1117 156
* 1120 1122
= 1880 1872
refl 1879
law 1882
subst 1881 156 754 1442 1883
subst 1784 1122 1117 1128 1786
subst 1775 1879 1792 1884 1885
subst 1775 1792 1790 1878 1886
subst 1791 1773 1790 1887 1786
* 1487 759
* 1551 1801
= 1890 1
* 17 1117
* 137 1892
* 122 1120
* 443 1894
= 1895 1
* 137 1117
* 17 1897
* 443 1120
* 122 1899
= 1900 330
= 1899 1
* 1801 443
* 1487 1
* 137 446
= 1904 1905
spec 1825 137 1826
spec 1906 443 1907
* 604 443
* 852 735
= 1910 1125
spec 1142 122 1143
refl 1909
law 1913
subst 1911 604 1801 1912 1914
= 1 1910
* 852 1
* 443 479
= 1917 1918
spec 1611 122 1612
spec 1919 443 1920
subst 1916 1909 1897 1921 1914
subst 1902 1909 1903 1915 1922
subst 1902 1903 1789 1908 1923
refl 1898
law 1925
subst 1901 1897 1789 1924 1926
* 754 1117
* 1117 1
* 122 446
= 1929 1930
spec 1808 137 1809
spec 1931 1117 1932
* 156 1117
* 1122 1120
* 1 1120
= 1935 1936
refl 1934
law 1938
subst 1937 156 754 1442 1939
= 1 1935
* 1122 1
* 443 330
= 1942 1943
spec 1611 17 1612
spec 1944 1117 1945
subst 1941 1934 1893 1946 1939
subst 1896 1934 1928 1940 1947
subst 1896 1928 1898 1933 1948
subst 1896 1898 1790 1927 1949
* 443 759
* 137 1951
* 735 1801
* 443 1953
= 1954 446
= 1953 1
* 17 1122
* 122 1123
= 1958 330
refl 1957
law 1960
subst 1959 1122 1117 1128 1961
* 749 122
spec 1848 122 1849
* 1139 122
* 1852 137
= 1966 1589
refl 1965
law 1968
subst 1967 1139 749 1855 1969
= 1 1966
spec 1862 122 1863
subst 1971 1965 1951 1972 1969
subst 1956 1965 1963 1970 1973
subst 1956 1963 1957 1964 1974
subst 1956 1957 1892 1962 1975
refl 1952
law 1977
subst 1955 1951 1892 1976 1978
spec 1731 759 1732
subst 1891 1952 1893 1979 1980
subst 1891 1893 1790 1950 1981
* 1487 546
* 1551 604
= 1984 1729
refl 1983
law 1986
subst 1985 546 759 1817 1987
* 1 604
= 1771 1989
refl 1770
law 1991
subst 1990 852 1487 1489 1992
subst 1772 1983 1889 1988 1993
subst 1772 1889 1790 1982 1994
subst 1772 1790 1773 1888 1995
subst 1772 1773 971 1788 1996
= 55 604
imp 1998 89
all 1999
imp 2000 89
= 55 69
imp 2002 89
all 2003
imp 2004 89
imp 806 782
imp 856 2006
all 2007
imp 2008 89
imp 2005 2009
imp 2010 89
imp 2011 89
imp 2001 2012
imp 2013 89
= 55 852
imp 2015 89
all 2016
imp 2017 89
= 55 546
imp 2019 89
all 2020
imp 2021 89
imp 838 782
imp 1000 2023
all 2024
imp 2025 89
imp 2022 2026
imp 2027 89
imp 2028 89
imp 2018 2029
imp 2030 89
* 5 51
* 2032 1
* 5 852
= 2033 2034
imp 2035 89
all 2036
imp 2037 89
* 5 546
= 2033 2039
imp 2040 89
all 2041
imp 2042 89
* 17 949
= 59 2044
imp 2045 89
all 2046
imp 2047 89
* 17 604
= 59 2049
imp 2050 89
all 2051
imp 2052 89
* 17 51
= 59 2054
imp 2055 89
all 2056
imp 2057 89
imp 2053 2058
imp 2048 2059
all 2060
imp 2061 89
imp 2043 2062
imp 2063 89
imp 2064 89
imp 2038 2065
imp 2066 89
imp 2031 2067
= 70 949
imp 2069 89
all 2070
imp 2071 89
= 70 604
imp 2073 89
all 2074
imp 2075 89
imp 856 244
imp 980 2077
all 2078
imp 2079 89
imp 2076 2080
imp 2081 89
imp 2082 89
imp 2072 2083
imp 2084 89
* 5 949
= 926 2086
imp 2087 89
all 2088
imp 2089 89
* 5 604
= 926 2091
imp 2092 89
all 2093
imp 2094 89
* 17 976
= 59 2096
imp 2097 89
all 2098
imp 2099 89
= 59 1838
imp 2101 89
all 2102
imp 2103 89
imp 2104 763
imp 2100 2105
all 2106
imp 2107 89
imp 2095 2108
imp 2109 89
imp 2110 89
imp 2090 2111
imp 2112 89
imp 2085 2113
all 2114
= 70 976
imp 2116 89
all 2117
imp 2118 89
= 59 960
imp 2120 89
all 2121
imp 2122 89
imp 2123 916
all 2124
imp 2125 89
imp 915 2126
imp 2127 89
imp 2128 89
imp 2119 2129
imp 2130 89
* 5 976
= 926 2132
imp 2133 89
all 2134
imp 2135 89
* 17 960
= 59 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 764
all 2142
imp 2143 89
imp 936 2144
imp 2145 89
imp 2146 89
imp 2136 2147
imp 2148 89
imp 2131 2149
all 2150
all 2151
spec 947 546 990
spec 2152 59 2153
spec 2115 51 2154
spec 2068 852 2155
imp 1000 250
all 2157
imp 1000 783
all 2159
imp 2160 89
imp 97 2161
imp 2162 89
imp 2163 89
imp 2018 2164
imp 2165 89
imp 2158 2166
spec 793 546 990
spec 2167 59 2168
mp 859 2169 1464
mp 2014 2156 2170
subst 1769 1770 971 1997 2171
subst 1524 1525 976 1750 2172
subst 1483 1484 852 1500 2173
mp 989 1465 2174
intro 2175
intro 2176
intro 2177
intro 2178
intro 2179
intro 2180
intro 2181
intro 2182
intro 2183
intro 2184
intro 2185
gen 2186
gen 2187
gen 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
gen 2194
gen 2195
intro 2196
* 759 1
= 2198 69
imp 2199 89
all 2200
imp 2201 89
imp 416 2202
spec 719 1 990
spec 718 5 2204
spec 2203 122 2205
mp 912 990 990
intro 2207
intro 2208
mp 923 990 2209
intro 2210
dne 2211
mp 912 2206 2212
mp 931 990 2213
spec 2203 17 2205
mp 921 990 990
intro 2216
intro 2217
mp 923 990 2218
intro 2219
dne 2220
mp 915 990 990
intro 2222
intro 2223
mp 920 2221 2224
intro 2225
dne 2226
mp 915 2215 2227
mp 936 990 2228
= 479 735
imp 2230 89
all 2231
imp 2232 89
= 479 443
imp 2234 89
all 2235
imp 2236 89
imp 739 517
imp 1015 2238
all 2239
imp 2240 89
imp 2237 2241
imp 2242 89
imp 2243 89
imp 2233 2244
imp 2245 89
= 59 1845
imp 2247 89
all 2248
imp 2249 89
= 59 1117
imp 2251 89
all 2252
imp 2253 89
= 59 1801
imp 2255 89
all 2256
imp 2257 89
imp 2254 2258
imp 2250 2259
imp 2246 2260
= 446 959
imp 2262 89
all 2263
imp 2264 89
imp 1294 89
all 2266
imp 2267 89
imp 1015 739
imp 1032 2269
all 2270
imp 2271 89
imp 2268 2272
imp 2273 89
imp 2274 89
imp 2265 2275
imp 2276 89
* 17 959
= 59 2278
imp 2279 89
all 2280
imp 2281 89
= 59 1643
imp 2283 89
all 2284
imp 2285 89
imp 2286 753
imp 2282 2287
imp 2277 2288
all 2289
= 330 958
imp 2291 89
all 2292
imp 2293 89
= 330 959
imp 2295 89
all 2296
imp 2297 89
imp 1032 382
imp 1061 2299
all 2300
imp 2301 89
imp 2298 2302
imp 2303 89
imp 2304 89
imp 2294 2305
imp 2306 89
* 17 958
= 59 2308
imp 2309 89
all 2310
imp 2311 89
imp 2282 763
imp 2312 2313
imp 2307 2314
all 2315
all 2316
imp 1171 740
all 2318
imp 2319 89
imp 734 2320
imp 2321 89
imp 2322 89
imp 1415 2323
imp 2324 89
* 17 952
= 59 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 764
imp 2325 2331
all 2332
all 2333
all 2334
spec 770 137 990
spec 2335 122 2336
spec 2317 17 2337
spec 2290 5 2338
spec 2261 1 2339
mp 748 2340 990
mp 753 2341 990
mp 758 2342 990
intro 2343
intro 2344
gen 2345
mp 937 2229 2346
intro 2347
mp 940 2214 2348
intro 2349
intro 2350
gen 2351
gen 2352
gen 2353
gen 2354
mp 948 2197 2355
intro 2356
spec 896 1 990
* 137 51
= 1805 2359
imp 2360 89
all 2361
imp 2362 89
imp 657 89
= 137 0
imp 2365 89
= 1662 444
imp 2367 89
all 2368
imp 2369 89
imp 2370 439
imp 2366 2371
= 443 0
imp 2373 89
* 1695 1
= 2375 1228
imp 2376 89
all 2377
imp 2378 89
imp 2379 439
imp 2374 2380
all 2381
spec 725 122 990
spec 2382 1 2383
spec 2372 51 2384
= 0 122
= 0 1
imp 2387 89
imp 278 2388
spec 199 0 990
spec 2389 122 2390
mp 663 2391 990
= 1 137
refl 122
law 2394
subst 2393 122 0 990 2395
mp 2386 2392 2396
intro 2397
mp 2364 2385 2398
= 1662 5
imp 2400 89
all 2401
imp 2402 89
* 122 51
= 1 2359
spec 53 122 990
refl 2404
law 2407
subst 2405 2404 122 2406 2408
= 1805 443
imp 2410 89
all 2411
imp 2412 89
= 1805 735
imp 2414 89
all 2415
imp 2416 89
mp 2243 990 990
intro 2418
intro 2419
mp 2245 990 2420
intro 2421
dne 2422
mp 2240 990 990
intro 2424
intro 2425
mp 2242 2423 2426
intro 2427
dne 2428
spec 2239 330 2429
imp 439 2370
imp 439 2379
all 2432
spec 719 122 990
spec 2433 1 2434
spec 2431 17 2435
mp 244 2436 990
subst 2403 546 443 990 2437
mp 2417 2430 2438
spec 2431 5 2435
mp 248 2440 990
subst 2403 158 137 990 2441
mp 2413 2439 2442
subst 2403 122 2404 2409 2443
mp 2363 2399 2444
mp 782 2358 2445
intro 2446
intro 2447
gen 2448
intro 2449
intro 2450
intro 2451
intro 2452
gen 2453
gen 2454
gen 2455
gen 2456
gen 2457
mp 908 2357 2458
intro 2459
spec 894 1 990
spec 893 51 2461
mp 782 2462 990
spec 97 1 990
mp 97 2463 2464
intro 2465
gen 2466
mp 897 2460 2467
intro 2468
imp 348 89
= 8 122
imp 2471 89
all 2472
imp 2473 89
imp 2474 620
imp 131 2475
spec 224 5 990
spec 2476 1 2477
imp 202 131
imp 416 2479
spec 884 5 990
spec 2480 1 2481
mp 439 2482 990
mp 202 2483 990
mp 118 2478 2484
spec 884 1 990
spec 883 5 2486
mp 248 2487 990
mp 2470 2488 990
mp 214 2485 2489
mp 114 990 2490
intro 2491
= 1 5
refl 5
law 2494
subst 349 5 0 990 2495
subst 114 0 5 2496 990
intro 2497
= 48 17
imp 2499 89
all 2500
imp 2501 89
spec 890 5 990
subst 244 1 0 990 990
mp 2502 2503 2504
mp 348 2498 2505
refl 1
law 2507
subst 2493 1 5 2506 2508
mp 114 990 2509
intro 2510
mp 202 2492 2511
intro 2512
dne 2513
mp 114 990 2514
intro 2515
subst 2493 1 0 990 2508
subst 620 0 1 2517 990
intro 2518
spec 890 1 990
subst 248 5 0 990 990
mp 889 2520 2521
mp 201 2519 2522
mp 114 990 2523
intro 2524
mp 2470 2516 2525
intro 2526
dne 2527
intro 2528
intro 2529
gen 2530
gen 2531
mp 895 2469 2532
intro 2533
spec 49 1 990
* 0 5
= 1 2536
refl 48
law 2538
subst 2537 48 5 990 2539
subst 620 48 0 2535 2540
mp 348 990 2541
intro 2542
gen 2543
mp 888 990 2544
intro 2545
dne 2546
intro 2547
gen 2548
mp 891 2534 2549
intro 2550
+ 158 1
= 2552 17
imp 2553 89
all 2554
imp 2555 89
= 123 158
imp 2557 89
all 2558
imp 2559 89
= 138 156
imp 2561 89
all 2562
imp 2563 89
= 157 5
imp 2565 89
all 2566
imp 2567 89
= 138 5
imp 2569 89
all 2570
imp 2571 89
imp 2568 2572
imp 2564 2573
+ 443 1
= 2575 17
imp 2576 89
all 2577
imp 2578 89
= 2575 5
imp 2580 89
all 2581
imp 2582 89
imp 118 2583
imp 2579 2584
all 2585
spec 135 17 990
spec 2586 70 2587
spec 2574 5 2588
= 138 477
imp 2590 89
all 2591
imp 2592 89
imp 278 2593
spec 880 17 990
spec 2594 1 2595
imp 2388 278
imp 112 2597
spec 220 0 990
spec 2598 1 2599
spec 112 1 990
mp 112 2600 2601
refl 0
law 2603
subst 201 0 1 990 2604
mp 201 990 2605
intro 2606
mp 2388 2602 2607
mp 278 2596 2608
mp 2560 2589 2609
= 158 1
imp 2611 2568
spec 120 70 990
spec 2612 5 2613
mp 436 2614 990
mp 2556 2610 2615
intro 2616
* 17 0
mul0 17
law 2619
= 158 330
refl 70
law 2622
subst 2621 1 0 990 2623
subst 2611 2618 0 2620 2624
= 1 158
subst 2626 70 5 990 2623
subst 620 70 0 2625 2627
mp 348 990 2628
intro 2629
mp 202 2617 2630
mp 127 990 2631
intro 2632
gen 2633
mp 438 990 2634
intro 2635
dne 2636
intro 2637
intro 2638
gen 2639
gen 2640
mp 885 2551 2641
intro 2642
+ 2054 1
= 2644 69
imp 2645 89
all 2646
imp 2647 89
= 25 2054
imp 2649 89
all 2650
imp 2651 89
= 123 2404
imp 2653 89
all 2654
imp 2655 89
+ 2404 1
= 2657 5
imp 2658 89
all 2659
imp 2660 89
imp 2661 131
imp 2656 2662
= 138 17
imp 2664 89
all 2665
imp 2666 89
imp 118 2572
imp 2667 2668
all 2669
spec 135 5 990
spec 2670 2032 2671
spec 2663 59 2672
= 5 2032
imp 620 131
spec 120 5 990
spec 2675 2032 2676
= 1 2054
spec 53 5 990
refl 2032
law 2680
subst 2678 2032 5 2679 2681
mp 2674 2677 2682
mp 2652 2673 2683
= 25 17
imp 2685 89
all 2686
imp 2687 89
= 123 122
imp 2689 89
all 2690
imp 2691 89
= 2657 158
imp 2693 89
all 2694
imp 2695 89
imp 278 2696
imp 2692 2697
= 138 137
imp 2699 89
all 2700
imp 2701 89
= 157 477
imp 2703 89
all 2704
imp 2705 89
imp 118 2706
imp 2702 2707
all 2708
= 2575 122
imp 2710 89
all 2711
imp 2712 89
+ 1139 1
= 2714 158
imp 2715 89
all 2716
imp 2717 89
imp 118 2718
imp 2713 2719
all 2720
all 2721
spec 167 5 990
spec 2722 5 2723
spec 2709 51 2724
spec 2698 1 2725
spec 107 5 990
mp 2688 2726 2727
mp 278 2728 990
mp 2648 2684 2729
intro 2730
gen 2731
gen 2732
mp 881 2643 2733
intro 2734
spec 846 1 990
= 446 137
imp 2737 89
all 2738
imp 2739 89
= 70 735
imp 2741 89
all 2742
imp 2743 89
= 1087 5
imp 2745 89
all 2746
imp 2747 89
imp 2748 439
imp 2744 2749
spec 710 1 990
spec 709 137 2751
spec 2750 122 2752
mp 517 2753 990
mp 2740 2754 990
mp 382 2736 2755
= 479 5
imp 2757 89
all 2758
imp 2759 89
imp 2760 439
imp 912 2761
spec 709 17 2751
spec 2762 5 2763
mp 244 2764 990
mp 408 2765 990
mp 248 2756 2766
intro 2767
intro 2768
gen 2769
intro 2770
intro 2771
intro 2772
gen 2773
gen 2774
gen 2775
gen 2776
mp 874 2735 2777
intro 2778
imp 856 249
imp 806 2780
all 2781
imp 838 249
imp 248 2783
all 2784
imp 840 2785
spec 257 59 990
spec 2786 546 2787
imp 248 2780
all 2789
imp 244 2780
all 2791
= 59 1122
imp 2793 89
all 2794
imp 2795 89
imp 2796 250
all 2797
imp 252 2798
imp 851 2799
all 2800
spec 844 5 990
spec 2801 1 2802
spec 842 546 2803
imp 856 253
all 2805
imp 1000 249
imp 248 2807
all 2808
imp 2158 2809
spec 257 546 990
spec 2810 5 2811
imp 851 2158
imp 996 2813
* 959 122
= 59 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 250
all 2820
imp 252 2821
imp 1021 2822
all 2823
spec 844 122 990
spec 2824 17 2825
spec 2814 5 2826
mp 847 2827 990
mp 849 2828 990
mp 2806 2812 2829
mp 2792 2804 2830
imp 856 250
all 2832
spec 2810 1 2811
spec 2814 1 2826
mp 851 2835 990
mp 829 2836 990
mp 2833 2834 2837
mp 2790 2831 2838
mp 2782 2788 2839
intro 2840
intro 2841
intro 2842
intro 2843
gen 2844
gen 2845
gen 2846
gen 2847
mp 867 2779 2848
intro 2849
spec 848 1 990
imp 838 244
imp 244 838
imp 2853 89
imp 2852 2854
imp 517 249
imp 248 2856
all 2857
imp 739 249
imp 248 2859
all 2860
imp 856 382
imp 382 856
imp 2863 89
imp 2862 2864
imp 2865 89
imp 2861 2866
imp 1015 249
imp 248 2868
all 2869
= 59 1695
imp 2871 89
all 2872
imp 2873 89
imp 2874 248
imp 248 2874
imp 2876 89
imp 2875 2877
imp 2878 89
imp 2870 2879
all 2880
spec 826 122 990
spec 2881 17 2882
spec 2867 1 2883
imp 244 2856
all 2885
imp 829 252
imp 915 2887
spec 833 1 990
spec 832 5 2889
spec 2888 122 2890
mp 248 2891 990
imp 996 2861
spec 257 122 990
spec 2893 5 2894
mp 847 2895 990
mp 2886 2892 2896
mp 2858 2884 2897
mp 2852 990 990
intro 2899
intro 2900
mp 2855 2898 2901
intro 2902
dne 2903
mp 838 2904 990
mp 244 2851 2905
mp 248 2906 990
intro 2907
intro 2908
gen 2909
intro 2910
intro 2911
gen 2912
gen 2913
gen 2914
mp 845 2850 2915
intro 2916
= 70 443
imp 2918 89
all 2919
imp 2920 89
= 446 5
imp 2922 89
all 2923
imp 2924 89
imp 2925 439
imp 2921 2926
spec 709 122 2751
spec 2927 17 2928
mp 382 2929 990
mp 504 2930 990
mp 244 2851 2931
mp 248 2932 990
intro 2933
intro 2934
gen 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
mp 834 2917 2941
intro 2942
imp 763 248
imp 248 763
imp 2945 89
imp 2944 2946
imp 2258 244
imp 244 2258
imp 2949 89
imp 2948 2950
imp 2951 89
imp 2858 2952
imp 1004 382
imp 382 1004
imp 2955 89
imp 2954 2956
imp 2957 89
imp 255 2958
all 2959
spec 814 5 990
spec 2960 17 2961
spec 2953 1 2962
mp 818 2963 990
mp 2944 990 990
intro 2965
intro 2966
mp 2947 2964 2967
intro 2968
dne 2969
* 1 122
= 330 2971
spec 66 17 990
spec 2972 5 2973
subst 439 69 925 2974 990
mp 763 2970 2975
intro 2976
mp 819 990 2977
= 1 546
refl 69
law 2980
subst 2979 69 925 2974 2981
= 70 158
imp 2983 89
all 2984
imp 2985 89
imp 915 2986
spec 801 1 990
spec 800 5 2988
spec 2987 17 2989
mp 248 2990 990
subst 439 925 69 2982 2991
intro 2992
mp 820 2978 2993
intro 2994
intro 2995
gen 2996
gen 2997
gen 2998
mp 827 2943 2999
intro 3000
spec 53 17 990
= 59 158
imp 3003 89
all 3004
imp 3005 89
imp 244 782
imp 248 3007
all 3008
imp 3009 89
imp 778 3010
imp 3011 89
imp 3012 89
imp 97 3013
imp 3014 89
= 55 122
imp 3016 89
all 3017
imp 3018 89
imp 382 782
imp 244 3020
all 3021
imp 3022 89
imp 3019 3023
imp 3024 89
imp 3025 89
imp 778 3026
imp 3027 89
= 59 2359
imp 3029 89
all 3030
imp 3031 89
imp 838 3032
imp 1004 3033
imp 3028 3034
= 55 137
imp 3036 89
all 3037
imp 3038 89
imp 517 782
imp 382 3040
all 3041
imp 3042 89
imp 3039 3043
imp 3044 89
imp 3045 89
imp 3019 3046
imp 3047 89
imp 758 2058
imp 763 3049
imp 3048 3050
all 3051
imp 739 382
imp 517 3053
all 3054
imp 3055 89
imp 730 3056
imp 3057 89
imp 3058 89
imp 734 3059
imp 3060 89
imp 753 763
imp 758 3062
imp 3061 3063
all 3064
all 3065
spec 770 1 990
spec 769 5 3067
spec 3066 51 3068
spec 3052 17 3069
spec 3035 1 3070
spec 793 1 990
spec 792 5 3072
mp 255 3073 990
mp 3015 3071 3074
= 1565 70
spec 3004 17 990
spec 2972 1 2973
subst 2626 70 1565 3078 2623
mp 3076 3077 3079
intro 3080
mp 3006 3075 3081
mp 806 3082 990
subst 439 2054 17 3002 3083
intro 3084
mp 807 990 3085
= 70 477
imp 3087 89
all 3088
imp 3089 89
imp 912 3090
spec 800 17 2988
spec 3091 5 3092
mp 244 3093 990
intro 3094
mp 808 3086 3095
intro 3096
intro 3097
gen 3098
gen 3099
gen 3100
mp 815 3001 3101
intro 3102
= 479 546
imp 3104 89
all 3105
imp 3106 89
* 122 64
= 3108 69
spec 3105 64 990
* 137 925
= 3111 1
* 330 5
* 477 17
= 3114 1565
refl 3113
law 3116
subst 3115 330 17 990 3117
= 1 3114
spec 1825 1 1826
spec 1807 5 3120
subst 3119 3113 3108 3121 3117
subst 3112 3113 69 3118 3122
mp 3109 3110 3123
intro 3124
mp 3107 990 3125
intro 3126
gen 3127
mp 407 990 3128
intro 3129
dne 3130
intro 3131
gen 3132
gen 3133
gen 3134
mp 802 3103 3135
intro 3136
spec 97 5 990
mp 778 990 3138
mp 97 990 2464
spec 773 1 990
spec 772 51 3141
mp 244 2851 990
mp 248 3143 990
mp 249 3142 3144
intro 3145
intro 3146
gen 3147
mp 785 3140 3148
intro 3149
mp 788 3139 3150
intro 3151
intro 3152
gen 3153
gen 3154
mp 794 3137 3155
intro 3156
spec 92 5 990
subst 416 5 1 990 3158
intro 3159
gen 3160
gen 3161
mp 774 3157 3162
intro 3163
* 137 959
= 59 3165
imp 3166 89
all 3167
imp 3168 89
= 59 1120
imp 3170 89
all 3171
imp 3172 89
imp 3173 248
imp 3169 3174
all 3175
imp 3176 89
imp 2254 3177
imp 3178 89
imp 3179 89
imp 2250 3180
imp 3181 89
imp 3182 89
all 3183
* 443 958
= 59 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 383
all 3190
imp 3191 89
imp 248 3192
imp 3193 89
imp 3194 89
imp 3169 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
spec 705 927 990
spec 3200 932 3201
= 70 1801
imp 3203 89
all 3204
imp 3205 89
= 330 1117
imp 3207 89
all 3208
imp 3209 89
= 330 1845
imp 3211 89
all 3212
imp 3213 89
mp 3179 990 990
intro 3215
intro 3216
mp 3181 990 3217
intro 3218
dne 3219
mp 3176 990 990
intro 3221
intro 3222
mp 3178 3220 3223
intro 3224
dne 3225
spec 3175 17 3226
= 749 749
spec 3212 443 990
refl 749
law 3230
mp 3228 3229 3231
intro 3232
mp 3214 3227 3233
= 754 754
spec 3208 137 990
refl 754
law 3237
mp 3235 3236 3238
intro 3239
mp 3210 3234 3240
= 330 1487
imp 3242 89
all 3243
imp 3244 89
= 70 1487
imp 3246 89
all 3247
imp 3248 89
imp 416 2760
imp 504 3250
= 446 17
imp 3252 89
all 3253
imp 3254 89
imp 439 2925
imp 3255 3256
all 3257
spec 710 17 990
spec 3258 5 3259
spec 3251 1801 3260
= 330 1120
imp 3262 89
all 3263
imp 3264 89
= 330 3165
imp 3266 89
all 3267
imp 3268 89
* 443 959
= 59 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 244
imp 3189 3275
= 70 1120
imp 3277 89
all 3278
imp 3279 89
all 3276
imp 3281 89
imp 3280 3282
= 70 3165
imp 3284 89
all 3285
imp 3286 89
imp 3283 89
imp 3288 89
imp 3287 3289
mp 3288 990 990
intro 3291
intro 3292
mp 3290 990 3293
intro 3294
dne 3295
mp 3281 990 990
intro 3297
intro 3298
mp 3283 3296 3299
intro 3300
dne 3301
spec 3276 17 3302
mp 3269 3303 990
mp 3265 3304 990
mp 408 3261 3305
= 59 1551
imp 3307 89
all 3308
imp 3309 89
spec 2431 137 2435
mp 2274 990 990
intro 3312
intro 3313
mp 2276 990 3314
intro 3315
dne 3316
mp 2271 990 990
intro 3318
intro 3319
mp 2273 3317 3320
intro 3321
dne 3322
spec 2270 1 3323
= 1805 3165
imp 3325 89
all 3326
imp 3327 89
spec 2372 735 2384
mp 2364 3329 990
= 1 477
refl 330
law 3332
subst 3331 330 5 990 3333
mp 3287 990 990
intro 3335
intro 3336
mp 3290 990 3337
intro 3338
dne 3339
subst 3189 5 330 3334 3340
mp 3328 3330 3341
mp 1015 3324 3342
= 1805 1120
imp 3344 89
all 3345
imp 3346 89
spec 2372 443 2384
mp 2364 3348 990
mp 3280 990 990
intro 3350
intro 3351
mp 3283 3296 3352
intro 3353
dne 3354
subst 3274 5 330 3334 3355
mp 3347 3349 3356
mp 739 3343 3357
mp 517 3311 3358
subst 3310 330 5 990 3359
mp 3249 3306 3360
mp 3245 990 3361
intro 3362
gen 3363
mp 415 3241 3364
intro 3365
dne 3366
mp 3206 990 3367
intro 3368
gen 3369
mp 3184 3202 3370
intro 3371
dne 3372
mp 763 990 3373
intro 3374
= 1 759
= 2971 0
spec 49 17 990
subst 3377 0 5 2496 3378
refl 925
law 3380
subst 3376 925 0 3379 3381
spec 102 1 990
subst 439 0 925 3382 3383
mp 763 990 3384
intro 3385
mp 2470 3375 3386
intro 3387
dne 3388
intro 3389
intro 3390
intro 3391
gen 3392
gen 3393
gen 3394
gen 3395
gen 3396
mp 771 3164 3397
intro 3398
spec 406 1 990
= 137 203
imp 3401 89
all 3402
spec 208 122 990
mp 2364 3404 990
= 158 17
* 158 203
= 3407 230
* 156 203
* 122 203
= 3409 3410
= 156 122
imp 3411 3412
* 1122 203
= 3414 231
= 1122 5
imp 3415 3416
all 3417
spec 239 158 990
spec 3418 17 3419
spec 3413 1 3420
* 156 1
= 3422 330
* 156 443
= 3424 1
* 604 5
* 852 17
= 3427 1
subst 3428 156 754 1442 990
* 5 1801
= 1 3427
* 1801 5
* 1487 17
= 3433 1
* 122 927
* 137 749
= 3436 1
* 932 137
* 754 1
* 17 479
= 3439 3440
spec 1576 122 1577
spec 3441 137 3442
* 158 137
= 3424 1141
spec 1815 5 1816
refl 3444
law 3447
subst 3445 158 932 3446 3448
= 1 3424
* 137 70
= 3422 3451
spec 1825 5 1826
spec 3452 137 3453
subst 3450 3444 3435 3454 3448
subst 3437 3444 3438 3449 3455
subst 3437 3438 3430 3443 3456
* 122 477
* 137 1139
= 3459 479
refl 3458
law 3461
subst 3460 477 927 1144 3462
spec 1906 5 1907
subst 3434 3458 3435 3463 3464
subst 3434 3435 3430 3457 3465
= 3427 1565
refl 3426
law 3468
subst 3467 604 1801 1912 3469
subst 3428 3432 3430 3466 3470
subst 3431 3426 3430 3471 3469
subst 3425 3438 3430 3443 3449
subst 3425 3430 3426 3472 3473
subst 3425 3426 754 3429 3474
subst 3423 137 203 990 3475
mp 3408 3421 3476
mp 3406 990 3477
intro 3478
gen 3479
mp 3403 3405 3480
intro 3481
dne 3482
mp 436 3400 3483
intro 3484
mp 408 990 3485
intro 3486
gen 3487
mp 715 990 3488
intro 3489
dne 3490
intro 3491
intro 3492
gen 3493
gen 3494
gen 3495
mp 726 3399 3496
intro 3497
= 1822 156
imp 3499 89
all 3500
imp 3501 89
spec 3500 1 990
= 3426 1
* 122 70
* 137 158
= 3506 479
refl 3505
law 3508
subst 3507 70 5 990 3509
* 1 759
= 1 3506
= 3506 1
* 122 1565
* 137 932
= 3515 1
* 1 546
= 2091 59
refl 3517
law 3519
subst 3518 546 759 1817 3520
* 2971 17
* 927 1
* 5 479
= 3523 3524
spec 85 122 1558
spec 3525 17 3526
* 330 17
* 477 122
= 3529 2971
spec 1815 1 1816
refl 3528
law 3532
subst 3530 330 2971 3531 3533
= 1 3529
spec 1807 17 3120
subst 3535 3528 3514 3536 3533
subst 3516 3528 3522 3534 3537
subst 3516 3522 3517 3527 3538
subst 3516 3517 3511 3521 3539
subst 3507 70 1565 3078 3509
subst 3513 3514 3511 3540 3541
subst 3512 3505 3511 3542 3509
= 3432 1
* 17 2971
= 3435 1
* 1565 122
* 932 1
* 5 330
= 3548 3549
spec 85 17 1558
spec 3550 122 3551
* 70 122
= 3444 1589
refl 3553
law 3555
subst 3554 70 1565 3078 3556
= 1 3444
spec 1808 1 1809
spec 1575 122 3559
subst 3558 3553 3545 3560 3556
subst 3546 3553 3547 3557 3561
subst 3546 3547 3511 3552 3562
* 17 330
= 3458 330
refl 3564
law 3566
subst 3565 330 2971 3531 3567
spec 1804 1 1810
subst 3544 3564 3545 3568 3569
subst 3544 3545 3511 3563 3570
= 3426 64
refl 712
law 3573
subst 3572 546 759 1817 3574
subst 3504 2198 3511 3571 3575
subst 3504 3511 3505 3543 3576
subst 3504 3505 158 3510 3577
mp 713 3503 3578
intro 3579
mp 3502 990 3580
intro 3581
gen 3582
mp 438 990 3583
intro 3584
dne 3585
intro 3586
gen 3587
gen 3588
gen 3589
mp 720 3498 3590
intro 3591
= 479 17
imp 3593 89
all 3594
imp 3595 89
= 446 122
imp 3597 89
all 3598
imp 3599 89
= 1806 17
spec 3598 59 990
* 443 69
= 3603 1
* 1139 5
= 3605 1
= 3605 64
refl 1805
law 3608
subst 3607 477 122 990 3609
subst 3606 330 17 990 3610
= 1 3605
spec 1664 1 1665
subst 3612 1805 1806 3613 3609
subst 3604 1805 17 3611 3614
mp 3601 3602 3615
intro 3616
mp 3600 990 3617
intro 3618
gen 3619
mp 407 990 3620
intro 3621
dne 3622
mp 3596 990 3623
intro 3624
gen 3625
mp 407 990 3626
intro 3627
dne 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
mp 711 3592 3634
intro 3635
imp 517 383
all 3637
imp 3638 89
imp 248 3639
imp 3640 89
imp 3641 89
imp 382 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 2692 3647
= 25 137
imp 3649 89
all 3650
imp 3651 89
imp 3652 700
all 3653
spec 703 5 990
spec 3654 5 3655
spec 3648 1 3656
mp 2688 3657 2727
gen 3658
gen 3659
mp 706 3636 3660
intro 3661
= 25 286
imp 3663 89
all 3664
imp 3665 89
imp 3666 700
all 3667
all 3668
imp 703 3669
all 3670
= 25 0
imp 3672 89
all 3673
imp 3674 89
imp 3675 700
all 3676
all 3677
ind 703
imp 244 264
all 3680
imp 3681 89
imp 92 3682
imp 3683 89
imp 3684 89
imp 248 3685
imp 3686 89
spec 698 1 990
= 70 17
imp 3689 89
all 3690
imp 3691 89
imp 244 244
imp 248 3693
all 3694
imp 3695 89
imp 3692 3696
imp 3697 89
imp 3698 89
imp 439 3699
imp 3700 89
spec 262 5 990
mp 3675 3702 990
subst 349 5 0 3703 2495
spec 272 1 990
subst 3701 0 5 3704 3705
mp 3687 3688 3706
intro 3707
intro 3708
gen 3709
gen 3710
mp 3678 3679 3711
imp 323 2493
= 331 17
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 308 3718
imp 3719 89
imp 329 3720
imp 3721 89
imp 3713 3722
imp 3723 89
imp 3724 89
all 3725
spec 374 1 990
spec 373 5 3727
imp 687 89
all 3729
imp 3730 89
imp 534 89
all 3732
= 8 137
imp 3734 89
all 3735
imp 3736 89
= 25 443
imp 3738 89
all 3739
imp 3740 89
imp 3741 700
= 25 735
imp 3743 89
all 3744
imp 3745 89
imp 3746 700
all 3747
spec 3748 1 990
spec 3742 17 3749
= 7 577
imp 3751 89
all 3752
imp 3753 89
spec 377 1 990
spec 376 122 3755
= 123 577
imp 3757 89
all 3758
imp 3759 89
imp 2572 196
imp 667 3761
= 599 17
imp 3763 89
all 3764
imp 3765 89
= 599 5
imp 3767 89
all 3768
imp 3769 89
imp 118 3770
imp 3766 3771
all 3772
spec 135 203 990
spec 3773 17 3774
spec 3762 286 3775
mp 3721 990 990
intro 3777
intro 3778
mp 3723 990 3779
intro 3780
dne 3781
= 0 17
imp 3783 89
= 2 122
imp 3785 89
all 3786
imp 3787 89
spec 2598 17 2599
spec 112 17 990
mp 3788 3789 3790
subst 201 0 17 990 2604
mp 323 990 3792
intro 3793
mp 3784 3791 3794
mp 329 3782 3795
mp 308 990 990
intro 3797
intro 3798
mp 3719 3796 3799
intro 3800
dne 3801
mp 308 3776 3802
mp 3760 3803 990
mp 3754 3756 3804
mp 3737 3750 3805
imp 739 518
all 3807
imp 3808 89
imp 382 3809
imp 3810 89
imp 3811 89
imp 517 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
spec 3815 1 990
= 17 122
imp 2365 3819
+ 446 122
= 3821 137
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 603 3826
imp 3827 89
imp 1159 3828
imp 3829 89
imp 3820 3830
imp 3831 89
imp 739 248
imp 382 3833
all 3834
imp 3835 89
imp 517 3836
imp 3837 89
imp 3838 89
imp 244 3839
imp 3840 89
imp 3841 3814
imp 3832 3842
= 5 137
imp 2373 3844
= 179 735
imp 3846 89
all 3847
imp 3848 89
+ 1087 17
= 3850 443
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 1201 3857
imp 3858 89
imp 3845 3859
imp 3860 89
imp 1015 248
imp 244 3862
all 3863
imp 3864 89
imp 739 3865
imp 3866 89
imp 3867 89
imp 248 3868
imp 3869 89
imp 1015 3833
all 3871
imp 3872 89
imp 517 3873
imp 3874 89
imp 3875 89
imp 739 3876
imp 3877 89
imp 3870 3878
imp 3861 3879
all 3880
= 735 0
imp 3882 658
= 179 959
imp 3884 89
all 3885
imp 3886 89
+ 1103 17
= 3888 122
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
imp 1227 3895
imp 3896 89
imp 3883 3897
imp 3898 89
imp 1032 248
imp 244 3900
all 3901
imp 3902 89
imp 1015 3903
imp 3904 89
imp 3905 89
imp 248 3906
imp 3907 89
imp 1032 392
all 3909
imp 3910 89
imp 244 3911
imp 3912 89
imp 3913 89
imp 1015 3914
imp 3915 89
imp 3908 3916
imp 3899 3917
all 3918
all 3919
spec 692 122 990
spec 3920 17 3921
spec 3881 5 3922
spec 3843 1 3923
mp 679 3924 990
mp 534 3925 990
mp 687 3818 3926
intro 3927
mp 3817 990 3928
intro 3929
gen 3930
mp 3733 3806 3931
intro 3932
dne 3933
mp 3731 990 3934
intro 3935
gen 3936
mp 3726 3728 3937
intro 3938
dne 3939
mp 700 990 3940
intro 3941
subst 3701 0 5 2496 3705
mp 3687 3688 3943
intro 3944
mp 700 990 3945
intro 3946
mp 2470 3942 3947
intro 3948
dne 3949
intro 3950
gen 3951
gen 3952
intro 3953
gen 3954
mp 3671 3712 3955
mp 704 3662 3956
intro 3957
imp 517 3833
all 3959
imp 3960 89
imp 517 3961
imp 3962 89
imp 3963 89
imp 382 3964
imp 3965 89
imp 3966 3814
imp 739 383
all 3968
imp 3969 89
imp 248 3970
imp 3971 89
imp 3972 89
imp 517 3973
imp 3974 89
imp 244 3833
all 3976
imp 3977 89
imp 517 3978
imp 3979 89
imp 3980 89
imp 248 3981
imp 3982 89
imp 3975 3983
all 3984
spec 403 17 990
spec 3985 122 3986
spec 3967 1 3987
+ 137 446
= 455 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
+ 137 1228
+ 443 1087
= 3997 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 3841 3966
imp 4005 4006
+ 443 1348
+ 122 1103
= 4008 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 517 3862
all 4017
imp 4018 89
imp 739 4019
imp 4020 89
imp 4021 89
imp 382 4022
imp 4023 89
imp 4024 3870
imp 4016 4025
all 4026
* 958 5
+ 137 4028
+ 122 1326
= 4029 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 382 3900
all 4038
imp 4039 89
imp 1015 4040
imp 4041 89
imp 4042 89
imp 244 4043
imp 4044 89
imp 4045 3908
imp 4037 4046
all 4047
all 4048
spec 539 122 990
spec 4049 5 4050
spec 4027 17 4051
spec 4007 1 4052
imp 2365 324
+ 446 5
= 4055 137
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 613 4060
imp 4061 89
imp 1159 4062
imp 4063 89
imp 4054 4064
imp 4065 89
+ 17 1228
= 4067 3998
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4066 4074
imp 348 2393
= 359 443
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 358 4081
imp 4082 89
imp 354 4083
imp 4084 89
imp 4076 4085
imp 4086 89
+ 735 330
= 427 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4087 4095
all 4096
spec 655 17 990
spec 4097 122 4098
spec 4075 5 4099
mp 679 4100 990
mp 3996 4053 4101
mp 534 4102 990
mp 526 3988 4103
intro 4104
intro 4105
gen 4106
gen 4107
gen 4108
gen 4109
mp 693 3958 4110
intro 4111
imp 323 201
= 2552 137
imp 4114 89
imp 545 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 329 4120
imp 4121 89
imp 4113 4122
imp 4123 89
imp 4124 89
all 4125
= 309 443
imp 4127 89
imp 308 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 354 4133
imp 4134 89
imp 564 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
spec 572 17 990
spec 4140 5 4141
+ 443 479
= 478 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
spec 4148 1 990
+ 5 70
+ 122 2618
= 4152 4153
spec 647 0 990
= 427 1
+ 158 17
= 4157 1
* 122 0
+ 137 4159
= 1 4160
= 4160 1
+ 122 0
add0 122
law 4164
= 4160 138
refl 4153
law 4167
subst 4166 2618 0 2620 4168
subst 4162 4163 122 4165 4169
subst 4161 4153 122 4170 4168
= 5 122
imp 323 4172
= 179 122
imp 4174 89
all 4175
imp 4176 89
+ 330 17
= 4178 137
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 329 4185
imp 4186 89
imp 4173 4187
imp 4188 89
imp 657 348
= 157 443
imp 4191 89
imp 613 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 663 4197
imp 4198 89
imp 4190 4199
imp 4200 89
imp 657 2393
+ 479 5
= 4203 443
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 545 4208
imp 4209 89
imp 663 4210
imp 4211 89
imp 4202 4212
imp 4213 89
imp 4214 4114
imp 4201 4215
imp 2365 348
= 7 735
imp 4218 89
all 4219
imp 4220 89
= 2714 735
imp 4222 89
imp 4221 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 1159 4228
imp 4229 89
imp 4217 4230
imp 4231 89
= 1 443
imp 2365 4233
= 4055 735
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 613 4239
imp 4240 89
imp 1159 4241
imp 4242 89
imp 4234 4243
imp 4244 89
imp 4245 615
imp 4232 4246
all 4247
= 547 959
imp 4249 89
imp 545 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 329 4255
imp 4256 89
imp 541 4257
imp 4258 89
= 1 735
imp 323 4260
= 331 959
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 308 4266
imp 4267 89
imp 329 4268
imp 4269 89
imp 4261 4270
imp 4271 89
= 309 735
imp 4272 4273
imp 4259 4274
all 4275
all 4276
spec 643 122 990
spec 4277 17 4278
spec 4248 1 4279
spec 4216 5 4280
mp 4124 4281 990
mp 4189 4282 990
subst 4158 122 4153 4171 4283
+ 1565 5
= 1 4157
= 4157 42
refl 359
law 4288
subst 4287 70 1565 3078 4289
subst 4286 359 4285 4290 4289
+ 5 1565
= 25 42
spec 15 5 990
spec 4293 1565 4294
= 427 25
refl 4152
law 4297
subst 4296 70 1565 3078 4298
subst 4156 4292 4285 4295 4299
subst 4156 4285 359 4291 4300
subst 4156 359 4153 4284 4301
mp 4154 4155 4302
intro 4303
mp 649 4151 4304
intro 4305
mp 4150 990 4306
intro 4307
gen 4308
mp 4126 4142 4309
intro 4310
dne 4311
intro 4312
gen 4313
gen 4314
gen 4315
mp 656 4112 4316
intro 4317
imp 657 323
+ 604 1
= 4320 443
imp 4321 89
imp 613 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 663 4327
imp 4328 89
imp 4319 4329
imp 4330 89
imp 4214 551
imp 4331 4332
imp 663 4333
imp 4245 618
imp 4232 4335
imp 1159 4336
all 4337
imp 4273 89
imp 308 4339
imp 4340 89
imp 4272 4341
imp 4259 4342
imp 329 4343
all 4344
all 4345
spec 637 122 990
spec 4346 17 4347
spec 4338 5 4348
spec 4334 1 4349
mp 329 4350 3795
mp 558 4351 990
mp 342 4352 990
mp 310 990 990
intro 4354
intro 4355
mp 312 4353 4356
intro 4357
dne 4358
mp 310 990 4359
intro 4360
+ 546 5
= 4362 1
mp 325 990 990
intro 4364
intro 4365
mp 341 990 4366
intro 4367
dne 4368
mp 323 4369 990
spec 3 1 990
= 4362 13
= 546 1
spec 49 5 990
= 546 1565
subst 4375 17 0 990 2981
subst 4373 2536 0 4374 4376
refl 309
law 4378
subst 4372 69 0 4377 4379
subst 4363 2 1 4371 4380
subst 4363 1 122 4370 4381
mp 310 990 4382
intro 4383
mp 721 4361 4384
intro 4385
dne 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
gen 4392
mp 644 4318 4393
intro 4394
mp 555 990 990
intro 4396
intro 4397
mp 557 990 4398
intro 4399
dne 4400
mp 329 4401 990
= 4362 137
imp 4403 89
imp 667 4404
imp 4405 89
= 668 443
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 667 4411
imp 4412 89
imp 603 4408
imp 4414 89
+ 852 1
= 4416 735
imp 4417 89
imp 4221 4418
imp 4419 89
= 122 1
imp 658 89
imp 4421 4422
= 179 443
imp 4424 89
all 4425
imp 4426 89
+ 604 5
= 4428 443
imp 4429 89
imp 4427 4430
imp 4431 89
= 599 735
imp 4433 89
all 4434
imp 4435 89
+ 852 17
= 4437 735
imp 4438 89
imp 4436 4439
imp 4440 89
+ 444 1
= 4442 735
imp 4443 89
imp 4221 4444
imp 4445 89
= 137 5
imp 4447 621
imp 4448 89
imp 4446 4449
imp 4441 4450
= 578 959
imp 4452 89
all 4453
imp 4454 89
+ 949 122
= 4456 959
imp 4457 89
imp 4455 4458
imp 4459 89
= 7 959
imp 4461 89
all 4462
imp 4463 89
+ 1228 1
= 4465 959
imp 4466 89
imp 4464 4467
imp 4468 89
= 443 5
imp 4421 89
imp 4470 4471
imp 4472 89
imp 4469 4473
imp 4460 4474
all 4475
= 599 958
imp 4477 89
all 4478
imp 4479 89
+ 976 17
= 4481 958
imp 4482 89
imp 4480 4483
imp 4484 89
= 7 958
imp 4486 89
all 4487
imp 4488 89
+ 1348 1
= 4490 958
imp 4491 89
imp 4489 4492
imp 4493 89
= 735 5
imp 4495 621
imp 4496 89
imp 4494 4497
imp 4485 4498
all 4499
all 4500
= 599 952
imp 4502 89
all 4503
imp 4504 89
* 958 122
+ 4506 17
= 4507 952
imp 4508 89
imp 4505 4509
imp 4510 89
= 7 952
imp 4512 89
all 4513
imp 4514 89
+ 4028 1
= 4516 952
imp 4517 89
imp 4515 4518
imp 4519 89
imp 4520 623
imp 4511 4521
all 4522
all 4523
all 4524
= 605 951
imp 4526 89
imp 603 4527
imp 4528 89
= 614 951
imp 4530 89
imp 613 4531
imp 4532 89
imp 4533 623
imp 4529 4534
all 4535
all 4536
all 4537
all 4538
spec 630 443 990
spec 4539 137 4540
spec 4525 122 4541
spec 4501 5 4542
spec 4476 1 4543
spec 4451 17 4544
mp 4432 4545 990
mp 4415 4546 990
mp 658 990 990
intro 4548
intro 4549
mp 4423 4547 4550
intro 4551
dne 4552
subst 4420 5 17 4553 990
intro 4554
mp 603 990 990
mp 4407 4556 990
intro 4557
mp 4415 4555 4558
mp 609 990 4559
intro 4560
gen 4561
mp 4409 990 4562
intro 4563
dne 4564
intro 4565
mp 4410 990 990
intro 4567
intro 4568
mp 4412 990 4569
intro 4570
dne 4571
mp 4410 4566 4572
intro 4573
mp 667 990 990
intro 4575
intro 4576
mp 4412 990 4577
intro 4578
dne 4579
mp 667 4574 4580
intro 4581
imp 657 3844
imp 663 4413
imp 4584 89
imp 4583 4585
mp 4584 990 990
intro 4587
intro 4588
mp 4586 990 4589
intro 4590
dne 4591
mp 663 4592 990
mp 4413 4582 4593
intro 4594
mp 548 990 990
intro 4596
intro 4597
mp 550 990 4598
intro 4599
dne 4600
mp 548 4595 4601
intro 4602
mp 545 990 990
intro 4604
intro 4605
mp 550 990 4606
intro 4607
dne 4608
mp 545 4603 4609
intro 4610
mp 551 4611 990
mp 4406 990 4612
intro 4613
gen 4614
mp 553 4402 4615
intro 4616
dne 4617
intro 4618
intro 4619
intro 4620
gen 4621
gen 4622
gen 4623
gen 4624
mp 638 4395 4625
intro 4626
= 443 203
imp 4628 89
all 4629
spec 279 137 990
= 274 286
imp 4632 89
all 4633
imp 4634 89
= 274 577
imp 4636 89
all 4637
imp 4638 89
= 578 5
imp 4640 89
all 4641
imp 4642 89
imp 4643 278
imp 4639 4644
imp 118 278
imp 354 4646
all 4647
spec 135 51 990
spec 4648 178 4649
spec 4645 137 4650
imp 112 284
spec 185 0 990
spec 4652 17 4653
mp 3788 4654 3790
mp 4635 4651 4655
intro 4556
intro 4657
mp 608 990 4658
intro 4659
dne 4660
mp 603 4656 4661
mp 1159 4631 4662
= 137 17
imp 619 89
imp 4664 4665
imp 4666 89
= 578 6
imp 4668 89
all 4669
imp 4670 89
* 203 137
+ 4672 122
= 4673 735
imp 4674 89
imp 4671 4675
imp 4676 89
* 203 17
+ 4678 5
= 4679 735
imp 4680 89
imp 183 4681
imp 4682 89
= 123 443
imp 4684 89
all 4685
imp 4686 89
+ 735 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
= 8 735
imp 4693 89
all 4694
imp 4695 89
= 443 1
imp 4696 4697
imp 4692 4698
spec 224 137 990
spec 4699 17 4700
= 599 178
imp 4702 89
all 4703
imp 4704 89
* 6 122
+ 4706 17
= 4707 959
+ 58 137
= 4709 959
imp 4710 3737
imp 4708 4711
imp 4705 4712
= 578 286
imp 4714 89
all 4715
imp 4716 89
* 178 5
+ 4718 122
= 4719 958
* 178 1
+ 4721 443
= 4722 958
imp 4723 214
imp 4720 4724
imp 4717 4725
all 4726
+ 579 1
= 4728 577
imp 4729 89
all 4730
imp 4731 89
* 286 5
+ 4733 137
= 4734 952
+ 291 17
= 4736 952
imp 4737 214
imp 4735 4738
imp 4732 4739
all 4740
all 4741
= 585 951
= 588 951
imp 4744 214
imp 4743 4745
imp 583 4746
all 4747
all 4748
all 4749
= 585 965
= 588 965
imp 4752 214
imp 4751 4753
imp 583 4754
all 4755
all 4756
all 4757
all 4758
spec 597 735 990
spec 4759 1 4760
spec 4750 5 4761
spec 4742 122 4762
spec 4727 17 4763
spec 4713 137 4764
mp 183 4765 990
mp 4680 4766 990
mp 4674 4767 990
mp 2713 4701 4768
= 4728 178
imp 4770 89
all 4771
imp 4772 89
* 6 443
+ 4774 137
= 4775 959
+ 58 17
= 4777 959
imp 4778 4696
imp 4776 4779
imp 4773 4780
s 735
+ 4782 1
= 4783 286
imp 4784 89
all 4785
imp 4786 89
+ 4718 443
= 4788 958
+ 4721 122
= 4790 958
imp 4791 214
imp 4789 4792
imp 4787 4793
all 4794
s 959
+ 4796 1
= 4797 577
imp 4798 89
all 4799
imp 4800 89
+ 4733 735
= 4802 952
imp 4803 4738
imp 4801 4804
all 4805
all 4806
spec 4750 122 4761
spec 4807 5 4808
spec 4795 137 4809
spec 4781 17 4810
mp 4671 4811 990
mp 4674 4812 990
mp 4680 4813 990
mp 4687 4769 4814
mp 4664 990 4815
+ 4672 5
= 4673 4817
+ 1 137
= 4819 42
imp 4820 4664
+ 1 443
= 4822 13
imp 4823 4470
all 4824
spec 46 122 990
spec 4825 5 4826
spec 4821 4672 4827
= 4775 1
= 959 1
= 4707 4777
refl 137
law 4832
subst 4233 137 17 4815 4833
refl 4679
law 4835
subst 4831 17 137 4834 4836
= 1 4707
subst 4838 4679 735 990 4836
subst 4830 4679 4817 4837 4839
subst 4829 735 4817 4840 990
mp 4818 4828 4841
mp 619 4816 4842
intro 4843
intro 4844
mp 4680 990 990
intro 4846
intro 4847
mp 4682 990 4848
intro 4849
dne 4850
mp 4680 4845 4851
intro 4852
mp 183 990 990
intro 4854
intro 4855
mp 4682 990 4856
intro 4857
dne 4858
mp 183 4853 4859
intro 4860
+ 2971 17
= 4862 959
imp 4863 89
imp 3770 4864
imp 4865 89
subst 4866 443 203 990 990
mp 4683 4861 4867
intro 4868
mp 4674 990 990
intro 4870
intro 4871
mp 4676 990 4872
intro 4873
dne 4874
mp 4674 4869 4875
intro 4876
mp 4671 990 990
intro 4878
intro 4879
mp 4676 990 4880
intro 4881
dne 4882
mp 4671 4877 4883
intro 4884
= 4728 5
imp 4886 89
all 4887
imp 4888 89
+ 1141 137
= 4890 959
imp 4891 89
imp 4889 4892
imp 4893 89
subst 4894 443 203 990 990
mp 4677 4885 4895
mp 4667 990 4896
intro 4897
gen 4898
mp 4630 4663 4899
intro 4900
dne 4901
intro 4902
intro 4903
gen 4904
gen 4905
gen 4906
gen 4907
gen 4908
gen 4909
mp 631 4627 4910
intro 4911
* 579 17
+ 4913 137
s 4914
+ 4915 1
= 4916 4914
imp 4917 89
all 4918
imp 4919 89
spec 191 585 990
* 579 5
+ 4922 122
+ 4923 1
= 4924 4914
imp 4925 89
all 4926
imp 4927 89
= 4916 4923
imp 4929 89
all 4930
imp 4931 89
* 4782 122
+ 4933 443
s 4934
+ 4935 1
* 4782 17
+ 4937 137
= 4936 4938
imp 4939 89
all 4940
imp 4941 89
+ 4938 1
= 4943 5
imp 4944 89
all 4945
imp 4946 89
= 4936 5
imp 4948 89
all 4949
imp 4950 89
imp 4947 4951
imp 4942 4952
* 4796 137
+ 4954 735
s 4955
+ 4956 1
= 4957 17
imp 4958 89
all 4959
imp 4960 89
= 4957 5
imp 4962 89
all 4963
imp 4964 89
imp 118 4965
imp 4961 4966
all 4967
s 585
spec 135 4969 990
spec 4968 588 4970
spec 4953 585 4971
+ 4913 579
+ 4973 1
= 4974 4923
imp 4975 89
all 4976
imp 4977 89
= 4916 4973
imp 4979 89
all 4980
imp 4981 89
+ 4933 4782
= 4936 4983
imp 4984 89
all 4985
imp 4986 89
+ 4983 1
= 4988 5
imp 4989 89
all 4990
imp 4991 89
imp 4992 4951
imp 4987 4993
+ 584 577
spec 4968 4995 4970
spec 4994 588 4996
+ 4913 577
+ 4998 1
= 4999 4973
imp 5000 89
all 5001
imp 5002 89
= 4916 4998
imp 5004 89
all 5005
imp 5006 89
+ 4933 579
= 4936 5008
imp 5009 89
all 5010
imp 5011 89
+ 5008 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
imp 5017 4951
imp 5012 5018
+ 584 286
spec 4968 5020 4970
spec 5019 4995 5021
= 4969 5020
= 4915 1
imp 5024 4951
spec 120 4969 990
spec 5025 5020 5026
= 1 4998
addS 584 122
law 5029
refl 5020
law 5031
subst 5028 5020 4969 5030 5032
mp 5023 5027 5033
mp 5007 5022 5034
+ 4913 1
= 5036 4913
imp 5037 89
all 5038
imp 5039 89
+ 4933 1
= 5041 4933
imp 5042 89
all 5043
imp 5044 89
+ 4933 5
= 5013 5046
imp 5047 89
all 5048
imp 5049 89
imp 4889 5050
imp 5045 5051
+ 4954 1
= 5053 4954
imp 5054 89
all 5055
imp 5056 89
+ 4954 17
+ 5058 1
+ 4954 5
= 5059 5060
imp 5061 89
all 5062
imp 5063 89
imp 118 5064
imp 5057 5065
all 5066
s 958
* 5068 443
+ 5069 1
= 5070 122
imp 5071 89
all 5072
imp 5073 89
+ 5069 17
+ 5075 1
= 5076 145
imp 5077 89
all 5078
imp 5079 89
imp 118 5080
imp 5074 5081
all 5082
all 5083
spec 154 584 990
spec 5084 584 5085
spec 5067 286 5086
spec 5052 577 5087
spec 107 584 990
mp 5040 5088 5089
mp 583 5090 990
mp 5003 5035 5091
mp 4982 4997 5092
+ 4922 1
= 5094 4923
imp 5095 89
all 5096
imp 5097 89
= 4974 4922
imp 5099 89
all 5100
imp 5101 89
= 4988 4937
imp 5103 89
all 5104
imp 5105 89
+ 4937 1
= 5107 5
imp 5108 89
all 5109
imp 5110 89
imp 5111 4992
imp 5106 5112
+ 4954 4796
+ 5114 1
= 5115 17
imp 5116 89
all 5117
imp 5118 89
= 5115 5
imp 5120 89
all 5121
imp 5122 89
imp 118 5123
imp 5119 5124
all 5125
spec 135 4995 990
spec 5126 587 5127
spec 5113 588 5128
* 579 178
+ 5130 1
= 5131 4922
imp 5132 89
all 5133
imp 5134 89
= 4974 5130
imp 5136 89
all 5137
imp 5138 89
* 4782 286
= 4988 5140
imp 5141 89
all 5142
imp 5143 89
+ 5140 1
= 5145 5
imp 5146 89
all 5147
imp 5148 89
imp 5149 4992
imp 5144 5150
* 577 6
spec 5126 5152 5127
spec 5151 587 5153
= 4995 5152
= 4973 1
imp 5156 4992
spec 120 4995 990
spec 5157 5152 5158
= 1 5130
mulS 577 5
law 5161
refl 5152
law 5163
subst 5160 5152 4995 5162 5164
mp 5155 5159 5165
mp 5139 5154 5166
= 4728 579
imp 5168 89
all 5169
imp 5170 89
= 4783 4782
imp 5172 89
all 5173
imp 5174 89
* 4782 5
= 5145 5176
imp 5177 89
all 5178
imp 5179 89
imp 3770 5180
imp 5175 5181
= 4797 4796
imp 5183 89
all 5184
imp 5185 89
* 4796 17
+ 5187 1
* 4796 5
= 5188 5189
imp 5190 89
all 5191
imp 5192 89
imp 118 5193
imp 5186 5194
all 5195
+ 5068 1
= 5197 122
imp 5198 89
all 5199
imp 5200 89
* 5068 17
+ 5202 1
= 5203 158
imp 5204 89
all 5205
imp 5206 89
imp 118 5207
imp 5201 5208
all 5209
all 5210
spec 167 577 990
spec 5211 577 5212
spec 5196 6 5213
spec 5182 1 5214
spec 107 577 990
mp 5171 5215 5216
mp 196 5217 990
mp 5135 5167 5218
mp 5102 5129 5219
= 588 588
spec 5096 17 990
refl 588
law 5223
mp 5221 5222 5224
intro 5225
mp 5098 5220 5226
mp 4978 5093 5227
mp 4932 4972 5228
= 588 585
= 4923 1
imp 5231 4947
spec 120 588 990
spec 5232 585 5233
= 1 4914
refl 585
law 5236
subst 5235 585 443 990 5237
subst 5231 443 585 5238 990
mp 5230 5234 5239
mp 4928 5229 5240
mp 4920 4921 5241
intro 5242
imp 214 89
spec 575 1 990
spec 574 5 5245
mp 5244 5246 990
mp 196 5243 5247
intro 5248
dne 5249
intro 5250
intro 5251
intro 5252
gen 5253
gen 5254
gen 5255
gen 5256
gen 5257
gen 5258
mp 598 4912 5259
intro 5260
imp 2493 89
spec 220 1 990
spec 219 5 5263
imp 131 89
imp 5265 2474
spec 216 5 990
spec 5266 1 5267
mp 210 5268 990
mp 214 5264 5269
spec 2675 1 2676
subst 2493 1 5 990 2508
mp 114 5271 5272
mp 118 990 5273
intro 5274
mp 5262 5270 5275
intro 5276
gen 5277
gen 5278
mp 576 5261 5279
intro 5280
= 309 137
imp 5282 89
imp 308 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 278 5291
spec 321 5 990
spec 5292 1 5293
mp 278 5294 2608
imp 4126 89
imp 657 201
imp 618 89
all 5298
imp 5299 89
imp 663 5300
imp 5301 89
imp 5297 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
spec 5305 5 990
imp 551 4331
imp 618 4232
all 5310
imp 4341 4259
all 5312
all 5313
spec 562 122 990
spec 5314 17 5315
spec 5311 5 5316
spec 5309 1 5317
mp 313 5318 990
mp 558 5308 5319
intro 5320
mp 5307 990 5321
intro 5322
gen 5323
mp 315 990 5324
intro 5325
dne 5326
mp 5296 990 5327
intro 5328
gen 5329
mp 318 5295 5330
intro 5331
dne 5332
mp 571 990 5333
intro 5334
= 0 0
imp 201 5336
* 5 0
+ 5338 1
= 5339 17
imp 5340 89
imp 358 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 278 5346
imp 5347 89
imp 5337 5348
imp 5349 89
spec 569 0 990
intro 2604
mp 5337 990 5352
spec 2389 1 2390
mp 278 5354 990
mp 2387 5355 2517
intro 5356
dne 5357
intro 5358
mp 5347 5353 5359
intro 5360
mp 5350 5351 5361
intro 5362
mp 571 990 5363
intro 5364
mp 202 5335 5365
intro 5366
dne 5367
gen 5368
gen 5369
mp 573 5281 5370
intro 5371
spec 2389 17 2390
= 274 178
imp 5374 89
all 5375
imp 5376 89
imp 196 278
imp 5377 5378
spec 4648 203 4649
spec 5379 17 5380
spec 4652 1 4653
mp 112 5382 2601
mp 284 5381 5383
mp 312 990 3799
intro 5385
dne 5386
mp 308 5384 5387
mp 329 5373 5388
refl 17
law 5390
subst 324 17 0 990 5391
mp 3783 5389 5392
intro 5393
dne 5394
intro 5395
mp 541 990 5396
spec 552 1 990
mp 313 5398 990
intro 5399
intro 5400
mp 555 5397 5401
intro 5402
intro 5403
gen 5404
gen 5405
gen 5406
gen 5407
mp 563 5372 5408
intro 5409
+ 122 69
+ 0 70
= 5411 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
spec 441 1 990
spec 440 5 5420
+ 137 69
= 5422 5412
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
+ 137 70
= 5411 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
+ 137 158
+ 443 330
= 5438 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
+ 443 158
+ 17 330
= 5447 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
= 5438 5448
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5455 5462
imp 5446 5463
+ 443 477
= 5465 489
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
= 5465 480
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 487 5479
imp 5472 5480
all 5481
spec 475 1 990
spec 474 5 5483
spec 5482 17 5484
spec 5464 0 5485
+ 122 70
= 5422 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
= 427 5439
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5455 5501
spec 499 1 990
spec 498 17 5503
spec 5502 5 5504
+ 443 1228
+ 17 1087
= 5506 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 5455
imp 2921 5515
= 330 735
imp 5517 89
all 5518
imp 5519 89
+ 122 1348
+ 17 1103
= 5521 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 487
imp 5520 5530
all 5531
spec 509 1 990
spec 508 122 5533
spec 5532 17 5534
spec 5516 5 5535
mp 523 990 990
intro 5537
intro 5538
mp 525 990 5539
intro 5540
dne 5541
mp 382 990 990
intro 5543
intro 5544
mp 522 5542 5545
intro 5546
dne 5547
mp 382 5536 5548
mp 454 5549 990
mp 5494 5505 5550
mp 5437 5486 5551
spec 512 1 990
spec 511 17 5553
mp 244 990 990
intro 5555
intro 5556
mp 525 990 5557
intro 5558
dne 5559
mp 244 5554 5560
mp 5429 5552 5561
mp 5419 5421 5562
mp 248 990 5563
mp 382 990 5548
imp 739 244
imp 517 5566
all 5567
imp 5568 89
imp 2921 5569
imp 5570 89
imp 5571 89
imp 912 5572
mp 5571 990 990
intro 5574
intro 5575
mp 5573 990 5576
intro 5577
dne 5578
mp 5568 990 990
intro 5580
intro 5581
mp 5570 5579 5582
intro 5583
dne 5584
spec 5567 1 5585
+ 443 69
= 5587 5412
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
spec 440 122 5420
= 5587 5430
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
+ 735 158
= 5603 5439
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 5603 5448
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5455 5617
imp 5610 5618
+ 959 477
= 5620 489
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
= 5620 480
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 487 5634
imp 5627 5635
all 5636
spec 474 122 5483
spec 5637 17 5638
spec 5619 0 5639
+ 443 70
= 5422 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
spec 5502 122 5504
= 4008 5522
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 5455
imp 2744 5657
+ 122 4028
+ 17 1326
= 5659 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 487
imp 2298 5668
all 5669
spec 508 137 5533
spec 5670 17 5671
spec 5658 122 5672
mp 517 5673 990
+ 137 1087
= 5506 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
+ 735 1348
= 5683 5522
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
+ 17 1348
+ 735 1103
= 5691 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5690 5699
+ 17 4028
= 5701 4030
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5667 5708
all 5709
spec 499 137 990
spec 5710 122 5711
spec 5700 17 5712
mp 5682 5713 990
mp 4005 5674 5714
mp 5648 5649 5715
mp 5602 5640 5716
mp 244 5554 990
mp 5429 5717 5718
mp 5594 5595 5719
mp 382 5586 5720
mp 517 5721 990
intro 5722
intro 5723
gen 5724
mp 528 5565 5725
intro 5726
mp 531 5564 5727
intro 5728
intro 5729
intro 5730
gen 5731
gen 5732
gen 5733
gen 5734
mp 540 5410 5735
intro 5736
+ 0 479
= 478 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
+ 17 4159
= 5746 428
imp 5747 89
all 5748
imp 5749 89
spec 5743 0 990
+ 5 2618
= 5752 5412
spec 5748 1 990
= 5746 1
+ 0 158
= 1 5756
= 5756 1
+ 0 1565
spec 3 1565 990
= 5756 2
refl 5412
law 5762
subst 5761 70 1565 3078 5763
subst 5758 5759 1565 5760 5764
subst 5757 5412 1565 5765 5763
subst 2611 1565 5412 5766 3078
subst 620 70 5412 5767 2627
+ 5 0
add0 5
law 5770
= 5746 25
refl 5752
law 5773
subst 5772 2618 0 2620 5774
subst 5755 5769 5 5771 5775
subst 5755 5 5412 5768 5776
mp 5753 5754 5777
intro 5778
mp 5750 5751 5779
intro 5780
mp 5745 990 5781
intro 5782
gen 5783
mp 438 990 5784
intro 5785
dne 5786
intro 5787
gen 5788
gen 5789
mp 513 5737 5790
intro 5791
+ 122 1087
= 3997 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
+ 137 1103
= 4008 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 735 4028
+ 443 1326
= 5809 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
* 959 546
+ 443 5818
= 5819 5801
imp 5820 89
all 5821
imp 5822 89
spec 5815 69 990
* 735 69
+ 137 5825
* 735 70
+ 122 5827
= 5826 5828
spec 5821 70 990
= 5819 1
* 1695 5
+ 137 5832
* 2815 17
+ 443 5834
= 5835 1
+ 443 1695
= 5837 1
= 3997 1
+ 122 2375
* 2815 5
+ 137 5841
= 5842 1
+ 1677 122
* 959 158
+ 137 5845
= 1 5846
= 5846 1
+ 122 1677
= 138 4819
spec 15 122 990
spec 5850 1677 5851
= 5846 138
= 5845 1
* 735 1565
* 959 932
= 5856 1
* 1 1695
* 5 2815
= 5859 59
* 1 959
= 1103 5861
spec 66 735 990
spec 5862 17 5863
refl 5858
law 5865
subst 5860 1695 1643 5864 5866
* 1125 17
* 5 959
* 5869 1
* 5 1103
= 5870 5871
spec 85 735 1558
spec 5872 17 5873
* 1087 17
* 1348 122
= 5876 2971
spec 5862 1 5863
refl 5875
law 5879
subst 5877 1087 1125 5878 5880
= 1 5876
* 4028 1
* 958 59
= 5883 5884
all 5885
spec 86 735 990
spec 5886 1 5887
spec 1717 17 5888
subst 5882 5875 5855 5889 5880
subst 5857 5875 5868 5881 5890
subst 5857 5868 5858 5874 5891
subst 5857 5858 1677 5867 5892
= 5845 1103
refl 5827
law 5895
subst 5894 70 1565 3078 5896
subst 5854 5855 1677 5893 5897
refl 5828
law 5899
subst 5853 5827 1677 5898 5900
subst 5848 5849 5844 5852 5901
subst 5847 5828 5844 5902 5900
= 5842 138
= 5841 1
* 1643 1
* 122 959
* 5907 5
= 5908 1
* 17 1125
* 122 5869
= 5911 1
* 1565 735
spec 3550 735 3551
* 70 735
* 158 959
= 5916 5861
refl 5915
law 5918
subst 5917 70 1565 3078 5919
= 1 5916
spec 1575 735 3559
subst 5921 5915 5910 5922 5919
subst 5912 5915 5913 5920 5923
subst 5912 5913 1677 5914 5924
* 17 1087
* 122 1348
= 5927 330
refl 5926
law 5929
subst 5928 1087 1125 5878 5930
* 5907 1
* 122 1103
= 5932 5933
spec 1808 735 1809
spec 5934 1 5935
subst 5909 5926 5910 5931 5936
subst 5909 5910 1677 5925 5937
= 5841 64
refl 2375
law 5940
subst 5939 1695 1643 5864 5941
subst 5905 5906 1677 5938 5942
refl 5840
law 5944
subst 5904 2375 1677 5943 5945
subst 5843 5849 5844 5852 5946
subst 5843 5844 5828 5903 5947
+ 137 64
= 3997 5949
= 1 2815
refl 1695
law 5952
subst 5951 1695 443 990 5953
refl 447
law 5955
subst 5950 443 1695 5954 5956
subst 5839 5840 5828 5948 5957
subst 5838 447 5828 5958 990
+ 443 1565
= 5835 5960
refl 5833
law 5962
subst 5961 1695 443 990 5963
subst 5836 445 5828 5959 5964
+ 1644 137
= 1 5835
+ 137 1644
= 2575 4822
spec 15 137 990
spec 5969 1644 5970
= 5835 2575
= 5834 1
* 1643 5
* 5907 17
= 5975 1
* 17 1452
* 122 2278
= 5978 1
* 925 735
= 2198 3564
spec 1576 17 1577
spec 5981 735 5982
* 69 735
* 546 959
= 5985 5861
refl 5984
law 5987
subst 5986 69 925 2974 5988
= 1 5985
= 712 3505
spec 1808 5 1809
spec 5991 735 5992
subst 5990 5984 5977 5993 5988
subst 5979 5984 5980 5989 5994
subst 5979 5980 1644 5983 5995
* 17 1228
* 959 17
* 122 5998
= 5999 330
spec 5862 5 5863
refl 5997
law 6002
subst 6000 1228 1452 6001 6003
spec 5934 5 5935
subst 5976 5997 5977 6004 6005
subst 5976 5977 1644 5996 6006
= 5834 1565
refl 5832
law 6009
subst 6008 1695 1643 5864 6010
subst 5973 5974 1644 6007 6011
subst 5972 5832 1644 6012 5963
subst 5836 5968 5966 5971 6013
subst 5967 5833 5966 6014 5963
= 5819 2575
= 5818 1
* 959 759
= 6018 1
* 17 2815
= 6020 70
refl 1696
law 6022
subst 6021 1695 1643 5864 6023
* 1452 17
* 2278 1
* 17 1103
= 6026 6027
spec 1576 735 1577
spec 6028 17 6029
* 5998 122
= 6031 2971
refl 1709
law 6033
subst 6032 1228 1452 6001 6034
= 1 6031
* 5998 1
* 959 70
= 6037 6038
spec 5886 5 5887
spec 6039 17 6040
subst 6036 1709 1690 6041 6034
subst 6019 1709 6025 6035 6042
subst 6019 6025 1696 6030 6043
subst 6019 1696 1644 6024 6044
= 5818 1103
refl 5825
law 6047
subst 6046 69 925 2974 6048
subst 6017 1690 1644 6045 6049
refl 5826
law 6051
subst 6016 5825 1644 6050 6052
subst 5831 5968 5966 5971 6053
subst 5831 5966 5833 6015 6054
subst 5831 5833 5828 5965 6055
mp 5829 5830 6056
intro 6057
mp 5823 5824 6058
intro 6059
mp 5817 990 6060
intro 6061
gen 6062
mp 450 990 6063
intro 6064
dne 6065
mp 5808 990 6066
intro 6067
gen 6068
mp 453 990 6069
intro 6070
dne 6071
mp 5800 990 6072
intro 6073
gen 6074
mp 503 990 6075
intro 6076
dne 6077
intro 6078
intro 6079
gen 6080
gen 6081
gen 6082
gen 6083
mp 510 5792 6084
intro 6085
spec 4003 1 990
= 480 478
spec 3991 5 990
+ 137 1139
= 1 6090
refl 478
law 6092
subst 6091 478 480 990 6093
mp 6088 6089 6094
intro 6095
mp 3993 6087 6096
intro 6097
mp 4005 990 6098
intro 6099
gen 6100
mp 483 990 6101
intro 6102
dne 6103
mp 3996 990 6104
intro 6105
gen 6106
mp 486 990 6107
intro 6108
dne 6109
intro 6110
gen 6111
gen 6112
gen 6113
mp 500 6086 6114
intro 6115
= 5506 5793
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
= 5683 5801
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
+ 959 4028
= 6131 5810
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
* 952 5
+ 958 6139
* 952 1
+ 735 6141
= 6140 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
* 958 143
+ 959 6150
= 6151 5810
imp 6152 89
all 6153
imp 6154 89
spec 6147 145 990
* 959 145
+ 735 6157
* 959 25
+ 137 6159
= 6158 6160
spec 6153 25 990
= 6151 1
+ 735 2815
+ 6164 1348
+ 959 1037
* 958 17
+ 6166 6167
= 6168 1
+ 443 5998
+ 6170 1348
+ 735 4506
+ 6172 6167
= 6173 1
+ 4008 5998
+ 735 6167
+ 6176 4506
= 6177 1
+ 5801 5998
+ 443 4028
+ 6180 4506
= 6181 1
+ 2278 137
+ 5861 6183
* 958 145
+ 443 6185
= 1 6186
= 6186 1
+ 5861 2278
+ 137 6189
* 5 958
* 122 958
+ 6191 6192
+ 443 6193
= 6194 1
+ 137 2278
+ 5861 6196
+ 443 6192
+ 6191 6198
+ 6191 1
= 6199 6200
spec 5969 2278 5970
refl 6197
law 6203
subst 6201 6196 6183 6202 6204
+ 443 6200
+ 6191 2575
= 6206 6207
+ 735 8
+ 5 4688
= 6209 6210
all 6211
spec 34 137 990
spec 6212 5861 6213
spec 6208 2278 6214
subst 6195 6197 6184 6205 6215
= 6186 2575
= 6185 1
* 959 42
+ 5 122
* 958 6220
= 6221 1
+ 1103 5998
+ 4028 4506
= 6224 1
+ 5861 5998
+ 6191 4506
= 6227 6200
* 1 958
= 1326 6229
spec 66 959 990
spec 6230 17 6231
refl 6226
law 6233
subst 6228 5998 2278 6232 6234
+ 1 4506
= 6224 6236
spec 6230 1 6231
refl 6223
law 6239
subst 6237 1103 5861 6238 6240
subst 6225 6226 6189 6235 6241
* 958 8
+ 4028 1326
= 6243 6244
* 952 8
+ 6139 6141
= 6246 6247
all 6248
spec 74 959 990
spec 6249 1 6250
spec 6245 17 6251
subst 6222 6223 6189 6242 6252
= 6185 1326
+ 1 122
= 123 6255
spec 15 17 990
spec 6256 1 6257
refl 6159
law 6259
subst 6254 25 42 6258 6260
subst 6218 6219 6189 6253 6261
refl 6160
law 6263
subst 6217 6159 6189 6262 6264
subst 6188 6190 6184 6216 6265
subst 6187 6160 6184 6266 6264
+ 5861 137
+ 6268 2278
+ 6191 443
+ 6270 6192
= 6271 1
+ 6270 1
= 6273 6207
+ 2326 5
+ 6275 1
+ 2326 8
= 6276 6277
all 6278
spec 23 5861 990
spec 6279 137 6280
spec 6274 2278 6281
subst 6272 6197 6184 6205 6282
+ 6268 5998
+ 6270 4506
= 6285 6273
refl 6284
law 6287
subst 6286 5998 2278 6232 6288
= 6181 6236
= 6180 1
+ 137 5861
spec 5969 5861 5970
= 6180 2575
refl 5801
law 6295
subst 6294 1103 5861 6238 6296
subst 6291 6292 6268 6293 6297
refl 6179
law 6299
subst 6290 5801 6268 6298 6300
subst 6182 6284 6269 6289 6301
subst 6182 6269 6184 6283 6302
subst 6182 6184 6160 6267 6303
= 6177 6236
refl 6175
law 6306
subst 6305 4008 5801 990 6307
subst 6178 6179 6160 6304 6308
+ 2278 443
+ 5869 6310
= 1 6177
+ 5869 443
+ 6313 2278
+ 2308 735
+ 6315 6192
= 6316 1
+ 443 2278
+ 5869 6318
+ 735 6192
+ 2308 6320
+ 2308 1
= 6321 6322
+ 1 735
= 4688 6324
spec 15 443 990
spec 6325 2278 6326
refl 6319
law 6328
subst 6323 6318 6310 6327 6329
+ 6315 1
+ 2308 4688
= 6331 6332
* 122 952
+ 6334 5
+ 6335 1
+ 6334 8
= 6336 6337
all 6338
spec 23 5869 990
spec 6339 443 6340
spec 6333 2278 6341
subst 6317 6319 6311 6330 6342
+ 6313 5998
+ 6315 4506
= 6345 6331
refl 6344
law 6347
subst 6346 5998 2278 6232 6348
= 6176 1
+ 443 5869
spec 6325 5869 6326
= 6176 4688
spec 6230 5 6231
refl 4008
law 6355
subst 6353 1348 5869 6354 6356
subst 6350 6351 6313 6352 6357
subst 6305 4008 6313 6358 6307
subst 6178 6344 6314 6349 6359
subst 6178 6314 6311 6343 6360
subst 6312 6175 6311 6361 6307
+ 6310 5869
+ 6192 735
+ 6364 2308
= 6365 1
+ 2278 6313
+ 6192 6322
+ 6192 1
+ 2308 6369
= 6368 6370
* 137 952
+ 6372 8
+ 6372 1
+ 5 6374
= 6373 6375
all 6376
spec 34 2278 990
spec 6377 5869 6378
spec 6371 443 6379
+ 2278 6351
+ 735 2308
+ 6192 6382
= 6383 6369
refl 6381
law 6385
subst 6384 6351 6313 6352 6386
+ 6364 1
+ 6192 4688
= 6388 6389
+ 6372 5
+ 6391 1
= 6392 6373
all 6393
spec 23 2278 990
spec 6394 443 6395
spec 6390 5869 6396
subst 6366 6381 6367 6387 6397
subst 6366 6367 6311 6380 6398
+ 6310 1348
+ 6364 6167
= 6401 6388
refl 6400
law 6403
subst 6402 1348 5869 6354 6404
+ 1 6167
= 6173 6406
= 6172 1
= 6172 4688
refl 6170
law 6410
subst 6409 5998 2278 6232 6411
subst 6408 6318 6310 6327 6412
refl 6171
law 6414
subst 6407 6170 6310 6413 6415
subst 6174 6400 6363 6405 6416
subst 6174 6363 6311 6399 6417
subst 6174 6311 6175 6362 6418
subst 6174 6175 6160 6309 6419
= 6168 6406
refl 6165
law 6422
subst 6421 6164 6170 990 6423
subst 6169 6171 6160 6420 6424
+ 5907 735
+ 5869 6426
= 1 6168
+ 6426 5869
* 137 958
+ 6430 959
+ 6431 2308
= 6432 1
+ 5869 735
+ 5907 6434
+ 6430 6322
+ 6430 1
+ 2308 6437
= 6436 6438
* 443 952
+ 6440 8
+ 6440 1
+ 5 6442
= 6441 6443
all 6444
spec 34 5907 990
spec 6445 5869 6446
spec 6439 735 6447
+ 735 5869
+ 5907 6449
+ 959 2308
+ 6430 6451
= 6452 6437
+ 959 1
+ 1 959
= 6454 6455
spec 15 735 990
spec 6456 5869 6457
refl 6450
law 6459
subst 6453 6449 6434 6458 6460
+ 6431 1
+ 6430 6454
= 6462 6463
+ 6440 5
+ 6465 1
= 6466 6441
all 6467
spec 23 5907 990
spec 6468 735 6469
spec 6464 5869 6470
subst 6433 6450 6435 6461 6471
subst 6433 6435 6427 6448 6472
+ 6426 1348
+ 6431 6167
= 6475 6462
refl 6474
law 6477
subst 6476 1348 5869 6354 6478
= 6166 1
+ 735 5907
spec 6456 5907 6457
= 6166 6454
spec 6230 122 6231
refl 6164
law 6485
subst 6483 2815 5907 6484 6486
subst 6480 6481 6426 6482 6487
subst 6421 6164 6426 6488 6423
subst 6169 6474 6429 6479 6489
subst 6169 6429 6427 6473 6490
subst 6428 6165 6427 6491 6423
+ 5869 5907
+ 735 6493
+ 2308 6430
+ 959 6495
= 6496 1
+ 5869 6481
+ 959 6430
+ 2308 6499
= 6500 6322
refl 6498
law 6502
subst 6501 6481 6426 6482 6503
+ 959 6322
+ 2308 6454
= 6505 6506
+ 958 8
+ 958 1
+ 5 6509
= 6508 6510
all 6511
spec 34 735 990
spec 6512 5869 6513
spec 6507 5907 6514
subst 6497 6498 6427 6504 6515
= 6151 6454
= 6150 1
* 959 6220
+ 17 137
* 958 6520
= 6521 1
+ 1348 2815
+ 6167 1037
= 6524 1
+ 5869 2815
+ 2308 1037
= 6527 6322
refl 6526
law 6529
subst 6528 2815 5907 6484 6530
+ 1 1037
= 6524 6532
refl 6523
law 6534
subst 6533 1348 5869 6354 6535
subst 6525 6526 6493 6531 6536
* 958 25
+ 6167 1326
= 6538 6539
spec 6249 5 6250
spec 6540 122 6541
subst 6522 6523 6493 6537 6542
= 6150 1326
spec 5850 5 5851
refl 6157
law 6546
subst 6544 145 6220 6545 6547
subst 6518 6519 6493 6543 6548
refl 6158
law 6550
subst 6517 6157 6493 6549 6551
subst 6163 6494 6427 6516 6552
subst 6163 6427 6165 6492 6553
subst 6163 6165 6160 6425 6554
mp 6161 6162 6555
intro 6556
mp 6155 6156 6557
intro 6558
mp 6149 990 6559
intro 6560
gen 6561
mp 5804 990 6562
intro 6563
dne 6564
mp 6138 990 6565
intro 6566
gen 6567
mp 5807 990 6568
intro 6569
dne 6570
mp 6130 990 6571
intro 6572
gen 6573
mp 450 990 6574
intro 6575
dne 6576
mp 6123 990 6577
intro 6578
gen 6579
mp 453 990 6580
intro 6581
dne 6582
intro 6583
intro 6584
gen 6585
gen 6586
gen 6587
gen 6588
mp 476 6116 6589
intro 6590
+ 122 156
= 479 6592
imp 6593 89
all 6594
imp 6595 89
= 479 156
imp 6597 89
all 6598
imp 6599 89
+ 137 5
= 446 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 2740
imp 2925 6606
= 1087 18
imp 6608 89
all 6609
imp 6610 89
= 1087 17
imp 6612 89
all 6613
imp 6614 89
imp 6611 6615
imp 2748 6616
all 6617
spec 425 122 990
spec 6618 17 6619
spec 6607 158 6620
= 158 158
spec 6598 5 990
refl 158
law 6624
mp 6622 6623 6625
intro 6626
mp 6600 6621 6627
= 330 427
spec 6594 1 990
= 477 1
= 1 6592
refl 427
law 6633
subst 6632 427 428 990 6634
+ 0 477
= 1 6636
= 6636 1
+ 0 2971
spec 3 2971 990
= 6636 2
refl 428
law 6642
subst 6641 330 2971 3531 6643
subst 6638 6639 2971 6640 6644
subst 6637 428 2971 6645 6643
subst 6631 2971 428 6646 3531
subst 6631 428 427 6635 6647
mp 6629 6630 6648
intro 6649
mp 6596 6628 6650
mp 504 990 6651
intro 6652
gen 6653
mp 431 990 6654
intro 6655
dne 6656
mp 408 990 6657
intro 6658
gen 6659
mp 434 990 6660
intro 6661
dne 6662
intro 6663
gen 6664
gen 6665
mp 442 6591 6666
intro 6667
+ 5 17
= 330 6669
imp 6670 89
all 6671
imp 6672 89
= 479 18
imp 6674 89
all 6675
imp 6676 89
imp 6677 2760
imp 3596 6678
= 446 18
imp 6680 89
all 6681
imp 6682 89
imp 6683 2925
imp 3255 6684
all 6685
spec 420 17 990
spec 6686 1 6687
spec 6679 5 6688
mp 416 6689 990
spec 4293 1 4294
subst 2760 8 13 6691 990
mp 6673 6690 6692
intro 6693
intro 6694
gen 6695
gen 6696
gen 6697
mp 426 6668 6698
intro 6699
+ 122 17
= 479 6701
imp 6702 89
all 6703
+ 137 122
+ 6705 1
= 6706 137
imp 6707 89
all 6708
imp 6709 89
spec 102 137 990
subst 2748 0 17 5392 6711
intro 6712
= 123 0
imp 6714 89
all 6715
imp 6716 89
spec 262 17 990
+ 122 137
+ 6719 1
+ 0 137
= 6720 6721
imp 6722 89
all 6723
imp 6724 89
+ 6601 1
+ 0 5
= 6726 6727
imp 6728 89
all 6729
imp 6730 89
= 138 0
imp 6732 89
all 6733
imp 6734 89
imp 6731 6735
+ 443 5
+ 6737 1
= 6738 18
imp 6739 89
all 6740
imp 6741 89
imp 6742 2579
all 6743
spec 176 17 990
spec 6744 0 6745
spec 6736 122 6746
= 6706 6721
imp 6748 89
all 6749
imp 6750 89
= 6720 6705
imp 6752 89
all 6753
imp 6754 89
+ 137 443
+ 6756 1
+ 443 137
= 6757 6758
imp 6759 89
all 6760
imp 6761 89
+ 6758 1
= 6763 5
imp 6764 89
all 6765
imp 6766 89
= 6757 5
imp 6768 89
all 6769
imp 6770 89
imp 6767 6771
imp 6762 6772
+ 0 122
+ 443 735
+ 6775 1
= 6776 17
imp 6777 89
all 6778
imp 6779 89
= 6776 5
imp 6781 89
all 6782
imp 6783 89
imp 118 6784
imp 6780 6785
all 6786
+ 17 122
spec 135 6788 990
spec 6787 6701 6789
spec 6773 6774 6790
= 6788 6701
= 6719 1
imp 6793 6771
spec 120 6788 990
spec 6794 6701 6795
= 1 6705
spec 5850 17 5851
refl 6701
law 6799
subst 6797 6701 6788 6798 6800
mp 6792 6796 6801
mp 6755 6791 6802
= 138 6721
imp 6804 89
all 6805
imp 6806 89
= 6763 443
imp 6808 89
all 6809
imp 6810 89
imp 2583 6767
imp 6811 6812
+ 735 443
+ 6814 1
= 6815 17
imp 6816 89
all 6817
imp 6818 89
= 6815 5
imp 6820 89
all 6821
imp 6822 89
imp 118 6823
imp 6819 6824
all 6825
spec 135 6701 990
spec 6826 122 6827
spec 6813 6774 6828
mp 6710 6829 990
= 122 6774
= 137 1
imp 6832 2583
spec 120 122 990
spec 6833 6774 6834
= 1 6721
spec 3 122 990
refl 6774
law 6838
subst 6836 6774 122 6837 6839
mp 6831 6835 6840
mp 6807 6830 6841
mp 6751 6803 6842
mp 6725 6747 6843
mp 6717 6718 6844
mp 323 6713 6845
intro 6846
= 4442 137
imp 6848 89
all 6849
imp 6850 89
= 6706 444
imp 6852 89
all 6853
imp 6854 89
= 6763 1695
imp 6856 89
all 6857
imp 6858 89
+ 1695 1
= 6860 5
imp 6861 89
all 6862
imp 6863 89
imp 6864 6767
imp 6859 6865
spec 6826 479 6827
spec 6866 122 6867
= 6701 479
= 6705 1
imp 6870 6767
spec 120 6701 990
spec 6871 479 6872
= 1 444
refl 479
law 6875
subst 6874 479 6701 990 6876
mp 6869 6873 6877
mp 6855 6868 6878
= 2714 137
imp 6880 89
all 6881
imp 6882 89
= 4442 1139
imp 6884 89
all 6885
imp 6886 89
= 6860 1852
imp 6888 89
all 6889
imp 6890 89
+ 1852 1
= 6892 5
imp 6893 89
all 6894
imp 6895 89
imp 6896 6864
imp 6891 6897
+ 2815 1
= 6899 17
imp 6900 89
all 6901
imp 6902 89
= 6899 5
imp 6904 89
all 6905
imp 6906 89
imp 118 6907
imp 6903 6908
all 6909
spec 135 479 990
spec 6910 477 6911
spec 6898 122 6912
= 2575 443
imp 6914 89
all 6915
imp 6916 89
= 4688 735
imp 6918 89
all 6919
imp 6920 89
= 6860 1228
imp 6922 89
all 6923
imp 6924 89
imp 118 6925
imp 6921 6926
= 6454 959
imp 6928 89
all 6929
imp 6930 89
+ 5998 1
= 6932 1348
imp 6933 89
all 6934
imp 6935 89
imp 118 6936
imp 6931 6937
all 6938
= 6509 122
imp 6940 89
all 6941
imp 6942 89
+ 6167 1
= 6944 158
imp 6945 89
all 6946
imp 6947 89
imp 118 6948
imp 6943 6949
all 6950
all 6951
spec 167 137 990
spec 6952 137 6953
spec 6939 1 6954
spec 6927 5 6955
spec 107 137 990
mp 6917 6956 6957
mp 214 6958 5269
mp 6887 6913 6959
= 477 122
= 1139 1
imp 6962 6896
spec 120 477 990
spec 6963 122 6964
mp 6961 6965 990
mp 6883 6960 6966
mp 6851 6879 6967
mp 6710 6847 6968
mp 3600 990 6969
intro 6970
= 1087 137
imp 6972 89
all 6973
imp 6974 89
spec 6973 1 990
= 3989 6705
+ 1 1228
= 6978 4819
= 1228 137
imp 6979 6980
+ 1 5998
= 6982 13
= 5998 5
imp 6983 6984
all 6985
spec 46 446 990
spec 6986 122 6987
spec 6981 137 6988
= 5506 1
+ 1139 446
+ 1852 1228
= 6992 1
* 443 25
* 735 145
= 6995 1
= 6995 1087
refl 6994
law 6998
subst 6997 25 5 990 6999
subst 6996 444 6705 990 7000
= 1 6995
* 735 123
+ 1852 1087
= 7003 7004
* 959 8
+ 1348 1103
= 7006 7007
all 7008
spec 74 443 990
spec 7009 17 7010
spec 7005 1 7011
subst 7002 6994 6991 7012 6999
subst 6993 6994 6705 7001 7013
= 5506 6978
= 1 1852
refl 1139
law 7017
subst 7016 1139 137 990 7018
refl 3989
law 7020
subst 7015 137 1139 7019 7021
subst 6990 6991 6705 7014 7022
mp 6977 6989 7023
mp 3597 6976 7024
intro 7025
mp 6975 990 7026
intro 7027
gen 7028
mp 117 990 7029
intro 7030
dne 7031
mp 3600 990 7032
intro 7033
mp 210 6971 7034
intro 7035
dne 7036
mp 3600 990 7037
intro 7038
gen 7039
mp 6704 990 7040
intro 7041
dne 7042
mp 3596 990 7043
intro 7044
gen 7045
mp 407 990 7046
intro 7047
dne 7048
intro 7049
intro 7050
gen 7051
gen 7052
gen 7053
mp 421 6700 7054
intro 7055
mp 388 990 990
intro 7057
intro 7058
mp 390 990 7059
intro 7060
dne 7061
mp 248 990 990
intro 7063
intro 7064
mp 387 7062 7065
intro 7066
dne 7067
mp 248 990 7068
mp 390 990 5557
intro 7070
dne 7071
mp 244 990 7072
mp 918 990 990
intro 7074
intro 7075
mp 920 2221 7076
intro 7077
dne 7078
spec 917 1 7079
mp 382 7080 990
mp 244 7081 990
intro 7082
intro 7083
gen 7084
mp 394 7073 7085
intro 7086
mp 397 7069 7087
intro 7088
intro 7089
gen 7090
gen 7091
gen 7092
mp 404 7056 7093
intro 7094
+ 17 51
+ 7096 1
+ 5 51
= 7097 7098
imp 7099 89
all 7100
imp 7101 89
= 6726 18
imp 7103 89
all 7104
imp 7105 89
imp 7106 2667
all 7107
spec 176 5 990
spec 7108 1 7109
spec 174 51 7110
= 179 7098
imp 7112 89
all 7113
imp 7114 89
= 7097 178
imp 7116 89
all 7117
imp 7118 89
+ 122 51
+ 7120 1
= 7121 286
imp 7122 89
all 7123
imp 7124 89
= 7121 5
imp 7126 89
all 7127
imp 7128 89
imp 3770 7129
imp 7125 7130
+ 1 51
+ 137 51
+ 7133 1
= 7134 17
imp 7135 89
all 7136
imp 7137 89
= 7134 5
imp 7139 89
all 7140
imp 7141 89
imp 118 7142
imp 7138 7143
all 7144
spec 135 7098 990
spec 7145 6 7146
spec 7131 7132 7147
= 7098 6
= 7096 1
imp 7150 7129
spec 120 7098 990
spec 7151 6 7152
+ 51 5
= 1 178
= 178 1
spec 4293 51 4294
= 1 7096
s 5769
+ 17 0
s 7160
= 7161 203
refl 7159
law 7163
subst 7162 5769 5 5771 7164
addS 5 0
law 7166
subst 7150 7159 6 7165 7167
refl 7098
law 7169
subst 7158 7098 6 7168 7170
subst 7156 7098 7154 7157 7171
refl 6
law 7173
subst 7155 6 7154 7172 7174
subst 7150 7154 6 7175 7157
mp 7149 7153 7176
mp 7119 7148 7177
= 7 7098
imp 7179 89
all 7180
imp 7181 89
imp 196 3770
imp 4705 7183
= 578 17
imp 7185 89
all 7186
imp 7187 89
imp 118 4643
imp 7188 7189
all 7190
spec 135 6 990
spec 7191 203 7192
spec 7184 7132 7193
mp 183 7194 990
= 203 7132
= 6 1
imp 7197 196
spec 120 203 990
spec 7198 7132 7199
= 1 7098
spec 15 1 990
spec 14 51 7202
refl 7132
law 7204
subst 7201 7132 274 7203 7205
= 7098 1
+ 1 0
s 7208
= 7159 203
add0 1
law 7211
refl 7209
law 7213
subst 7210 7208 1 7212 7214
addS 1 0
law 7216
subst 7207 7209 203 7215 7217
subst 7201 7132 203 7218 7205
subst 7197 7132 274 7203 7219
subst 7197 274 7132 7206 7220
mp 7196 7200 7221
mp 7182 7195 7222
mp 7115 7178 7223
mp 7102 7111 7224
intro 7225
gen 7226
gen 7227
mp 378 7095 7228
intro 7229
imp 342 89
all 7231
imp 7232 89
imp 4214 89
all 7234
imp 7235 89
spec 7234 1 990
imp 551 4214
imp 618 4245
all 7239
imp 4341 4272
all 7241
all 7242
spec 346 122 990
spec 7243 17 7244
spec 7240 5 7245
spec 7238 1 7246
mp 313 7247 990
mp 342 7237 7248
intro 7249
mp 7236 990 7250
intro 7251
gen 7252
mp 315 990 7253
intro 7254
dne 7255
mp 7233 990 7256
intro 7257
gen 7258
mp 318 5295 7259
intro 7260
dne 7261
mp 373 990 7262
intro 7263
= 5 5
imp 201 7265
+ 59 17
= 7267 17
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 196 7272
imp 7273 89
imp 278 7274
imp 7275 89
imp 7266 7276
imp 7277 89
spec 371 5 990
intro 2495
mp 7266 990 7280
mp 7275 7281 5359
intro 7282
mp 7278 7279 7283
intro 7284
mp 373 990 7285
intro 7286
mp 202 7264 7287
intro 7288
dne 7289
gen 7290
gen 7291
mp 375 7230 7292
intro 7293
mp 325 990 5396
mp 308 990 5387
spec 333 5 990
mp 312 990 4356
intro 7298
dne 7299
mp 310 7297 7300
intro 7301
mp 335 7296 7302
intro 7303
intro 7304
mp 339 7295 7305
intro 7306
intro 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 347 7294 7312
intro 7313
spec 279 1 990
mp 278 7315 990
imp 4120 89
all 7317
imp 7318 89
imp 4133 89
all 7320
imp 7321 89
subst 349 5 203 990 2495
= 7 178
imp 7324 89
all 7325
imp 7326 89
+ 4721 5
= 7328 137
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 89
all 7336
spec 303 1 990
spec 302 17 7338
+ 4733 1
= 7340 443
imp 7341 89
imp 3754 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 7 579
imp 7351 89
all 7352
imp 7353 89
+ 584 1
= 7355 735
imp 7356 89
imp 7354 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
spec 7363 1 990
= 179 286
imp 7367 89
all 7368
imp 7369 89
imp 7370 7330
imp 7371 89
spec 7345 5 990
mp 7370 990 990
mp 7329 7374 990
intro 7375
mp 7372 7373 7376
intro 7377
mp 7347 7366 7378
intro 7379
mp 7365 990 7380
intro 7381
gen 7382
mp 7331 990 7383
intro 7384
dne 7385
intro 7386
mp 7332 990 990
intro 7388
intro 7389
mp 7334 990 7390
intro 7391
dne 7392
mp 7332 7387 7393
intro 7394
mp 7327 990 990
intro 7396
intro 7397
mp 7334 990 7398
intro 7399
dne 7400
mp 7327 7395 7401
intro 7402
mp 7335 7403 990
mp 7350 990 7404
intro 7405
gen 7406
mp 7337 7339 7407
intro 7408
dne 7409
subst 7322 203 5 7323 7410
mp 7319 990 7411
intro 7412
gen 7413
mp 206 7316 7414
intro 7415
dne 7416
intro 7417
gen 7418
gen 7419
mp 322 7314 7420
intro 7421
= 292 178
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 290 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 302 7432
all 7433
= 7328 0
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7327 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
ind 302
+ 58 0
= 7446 0
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 284 7451
imp 7452 89
spec 7442 0 990
spec 284 1 990
mp 284 990 7455
* 203 0
+ 7457 0
= 7458 0
spec 7448 0 990
* 6 0
+ 7461 0
= 7462 1
mul0 203
law 7464
add0 7457
law 7466
subst 7463 7457 0 7465 7467
mp 7459 7460 7468
intro 7469
mp 7450 7456 7470
intro 7471
mp 7453 7454 7472
intro 7473
mp 7444 7445 7474
+ 587 5
= 7476 286
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 3754 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
mp 296 990 990
intro 7487
intro 7488
mp 298 990 7489
intro 7490
dne 7491
* 579 1
+ 7493 5
= 7494 577
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7354 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
= 6 286
imp 7505 89
s 178
+ 7507 1
= 7508 577
imp 7509 89
all 7510
imp 7511 89
+ 587 178
= 7513 286
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
spec 7502 6 990
= 179 577
imp 7522 89
all 7523
imp 7524 89
imp 7156 89
s 286
+ 7527 1
= 7528 5
imp 7529 89
all 7530
imp 7531 89
imp 7526 7532
imp 3770 7533
spec 220 6 990
spec 7534 286 7535
mp 7525 7536 990
mp 7506 7537 990
mp 7512 990 7538
+ 291 6
= 7540 178
spec 7515 1 990
+ 584 178
= 7543 1
s 292
+ 584 17
s 7546
= 7547 203
refl 7545
law 7549
subst 7548 292 17 990 7550
addS 291 5
law 7552
subst 7544 7545 178 7551 7553
mp 7541 7542 7554
intro 7555
mp 7517 7539 7556
intro 7557
mp 7520 7521 7558
intro 7559
mp 7504 990 7560
intro 7561
+ 587 0
= 7563 286
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 4639 7568
imp 7569 89
spec 7502 0 990
spec 284 122 990
mp 4639 990 7572
* 286 203
+ 7574 0
= 7575 178
spec 7565 203 990
+ 5152 0
= 7578 1
+ 291 286
= 4995 1
+ 64 1
+ 64 178
= 7582 7583
= 1 577
subst 7155 6 286 990 7174
refl 286
law 7587
subst 7585 286 6 7586 7588
+ 58 6
refl 7590
law 7591
subst 7584 6 286 7589 7592
subst 7581 7540 178 7554 7593
mulS 286 1
law 7595
add0 7574
law 7597
subst 7579 7574 7580 7596 7598
subst 7579 7580 178 7594 7599
mp 7576 7577 7600
intro 7601
mp 7567 7573 7602
intro 7603
mp 7570 7571 7604
intro 7605
mp 7504 990 7606
intro 7607
mp 7506 7562 7608
intro 7609
dne 7610
mp 7504 990 7611
intro 7612
gen 7613
mp 295 7492 7614
intro 7615
dne 7616
intro 7617
mp 290 990 990
intro 7619
intro 7620
mp 298 990 7621
intro 7622
dne 7623
mp 290 7618 7624
mp 7486 990 7625
intro 7626
gen 7627
mp 301 990 7628
intro 7629
dne 7630
intro 7631
gen 7632
mp 7434 7475 7633
gen 7634
mp 304 7422 7635
intro 7636
gen 5383
mp 285 7637 7638
intro 7639
spec 208 1 990
mp 202 7641 5357
intro 7642
gen 7643
mp 280 7640 7644
intro 7645
mp 102 990 3383
spec 92 1 990
mp 92 990 7648
intro 990
intro 7650
gen 7651
mp 266 7649 7652
intro 7653
mp 269 7647 7654
intro 7655
gen 7656
mp 273 7646 7657
intro 7658
spec 224 1 990
spec 223 0 7660
mp 261 7661 990
mp 112 7662 2601
intro 7663
gen 7664
mp 263 7659 7665
intro 7666
intro 3144
intro 7668
gen 7669
intro 7670
gen 7671
gen 7672
mp 258 7667 7673
intro 7674
imp 127 89
= 231 230
= 123 137
imp 7678 89
all 7679
imp 7680 89
= 230 3410
imp 7682 3819
imp 7681 7683
= 3410 231
imp 7685 619
imp 2667 7686
all 7687
spec 236 5 990
spec 7688 17 7689
spec 7684 1 7690
imp 2572 89
imp 7692 3737
spec 216 17 990
spec 7693 5 7694
mp 7676 7695 990
mp 697 7691 7696
* 122 6
= 1 7698
refl 230
law 7700
subst 7699 230 231 990 7701
mp 7677 7697 7702
subst 349 5 17 7703 2495
mp 37 990 7704
intro 7705
= 3410 230
= 122 17
imp 7707 7708
imp 142 7709
* 137 203
= 7711 231
imp 7712 4447
imp 2579 7713
all 7714
spec 236 17 990
spec 7715 5 7716
spec 7710 1 7717
mp 127 7718 990
mp 232 7719 990
mp 37 990 7720
intro 7721
mp 7676 7706 7722
intro 7723
dne 7724
intro 7725
gen 7726
gen 7727
gen 7728
mp 240 7675 7729
intro 7730
* 1 6
= 7732 0
= 137 138
+ 137 0
= 1 7735
refl 4163
law 7737
subst 7736 4163 122 4165 7738
subst 7734 0 1 2517 7739
subst 6832 123 17 990 7740
intro 7741
= 7582 0
+ 925 1
= 7744 0
imp 7745 201
spec 228 64 990
spec 7746 1 7747
+ 925 5
= 7749 1
* 5 178
= 1 7751
mulS 1 5
law 7753
refl 7732
law 7755
subst 7752 7732 7582 7754 7756
subst 7750 7732 0 990 7757
mp 7743 7748 7758
mp 201 7742 7759
intro 7760
+ 7698 7732
+ 7698 0
= 7762 7763
+ 1 7751
= 7765 7208
= 7751 0
imp 7766 7767
* 17 286
+ 1 7769
= 7770 13
= 7769 5
imp 7771 7772
all 7773
spec 46 7732 990
spec 7774 0 7775
spec 7768 7698 7776
* 137 178
+ 7778 7751
= 7779 1
* 123 6
* 6601 178
= 7782 1
* 17 6
* 122 178
= 7785 1
+ 7778 0
= 1 7787
add0 7698
law 7789
refl 7763
law 7791
subst 7788 7763 7698 7790 7792
= 1 7778
refl 7698
law 7795
subst 7794 7698 7784 990 7796
subst 7786 7698 7763 7793 7797
* 1 178
= 7782 7799
refl 7781
law 7801
subst 7800 123 17 990 7802
subst 7783 7784 7763 7798 7803
+ 932 122
+ 64 7805
+ 1 7806
= 1 7782
* 6255 7154
+ 5 137
+ 51 17
* 7810 7811
= 7812 1
+ 1 64
+ 7814 7805
+ 5 925
+ 7816 1
+ 5 7744
= 7817 7818
spec 23 1 990
spec 22 64 7820
spec 7819 7805 7821
* 1 7154
* 122 7154
+ 7823 7824
* 5 7811
* 137 7811
+ 7826 7827
= 7828 1
+ 7814 7824
+ 7816 7827
= 7831 7817
= 7827 1
+ 122 932
spec 5850 932 5851
+ 2404 158
+ 2359 156
= 7837 1
+ 122 158
+ 137 156
= 7840 138
refl 7839
law 7842
subst 7841 158 932 3446 7843
+ 1 156
= 7837 7845
refl 7836
law 7847
subst 7846 2404 122 2406 7848
subst 7838 7839 7834 7844 7849
* 137 274
+ 2359 479
= 7851 7852
* 443 8
+ 444 446
= 7854 7855
all 7856
spec 74 122 990
spec 7857 51 7858
spec 7853 5 7859
subst 7833 7836 7834 7850 7860
subst 7833 7834 7805 7835 7861
refl 7830
law 7863
subst 7832 7824 7805 7862 7864
+ 1 7827
= 7828 7866
= 7826 1
+ 52 64
+ 2032 925
+ 1 925
= 7870 7871
spec 53 1 990
refl 7869
law 7874
subst 7872 52 1 7873 7875
* 5 274
+ 2032 59
= 7877 7878
spec 74 1 990
spec 73 51 7880
spec 7879 5 7881
subst 7868 7869 7814 7876 7882
refl 7825
law 7884
subst 7867 7823 7814 7883 7885
subst 7829 7830 7815 7865 7886
* 7810 1
+ 59 479
= 7888 7889
spec 80 1 990
spec 79 122 7891
spec 7890 7154 7892
subst 7813 7825 7815 7887 7893
subst 7813 7815 7807 7822 7894
* 6255 6
* 7810 178
= 7897 7888
refl 7896
law 7899
subst 7898 6 7154 7172 7900
spec 5850 1 5851
subst 7800 123 6255 7902 7802
subst 7783 7896 7809 7901 7903
subst 7783 7809 7807 7895 7904
subst 7808 7781 7807 7905 7802
+ 7805 7814
+ 754 137
+ 7908 7816
= 7909 1
+ 64 122
+ 1 7911
+ 932 7912
+ 925 137
+ 5 7914
+ 754 7915
= 7916 1
+ 932 7911
+ 1 7918
+ 754 7914
+ 5 7920
= 7921 8
+ 754 7744
+ 754 1
+ 925 7924
= 7923 7925
+ 1117 8
+ 1117 1
+ 5 7928
= 7927 7929
all 7930
spec 34 932 990
spec 7931 64 7932
spec 7926 122 7933
refl 7919
law 7935
subst 7922 7918 7806 7934 7936
+ 754 8
+ 5 7924
= 7938 7939
spec 7931 1 7932
spec 7940 7911 7941
subst 7917 7919 7807 7937 7942
+ 122 7814
+ 932 7944
+ 137 7816
+ 754 7946
= 7947 7924
= 7946 1
+ 122 64
+ 1 7950
+ 137 925
+ 5 7952
= 7953 8
spec 5850 64 5851
refl 7951
law 7956
subst 7954 7950 7911 7955 7957
+ 137 8
+ 5 138
= 7959 7960
+ 443 8
+ 5 2575
= 7962 7963
all 7964
spec 34 122 990
spec 7965 1 7966
spec 7961 64 7967
subst 7949 7951 7912 7958 7968
refl 7945
law 7970
subst 7948 7944 7912 7969 7971
+ 7908 1
+ 754 138
= 7973 7974
+ 1117 5
+ 7976 1
= 7977 7927
all 7978
spec 23 932 990
spec 7979 122 7980
spec 7975 7814 7981
subst 7910 7945 7913 7972 7982
subst 7910 7913 7807 7943 7983
+ 7805 7732
+ 7908 7751
= 7986 7973
= 7751 1
= 7751 59
subst 7989 6 7154 7172 7756
subst 7988 7823 7814 7883 7990
refl 7985
law 7992
subst 7987 7732 7814 7991 7993
= 7779 7765
= 7778 1
= 7778 479
subst 7997 6 7154 7172 7796
subst 7996 7824 7805 7862 7998
refl 7762
law 8000
subst 7995 7698 7805 7999 8001
subst 7780 7985 7907 7994 8002
subst 7780 7907 7807 7984 8003
subst 7780 7807 7781 7906 8004
subst 7780 7781 7763 7804 8005
mp 7764 7777 8006
mp 7733 7761 8007
mp 7708 990 8008
intro 8009
gen 8010
mp 126 990 8011
intro 8012
dne 8013
intro 8014
intro 8015
gen 8016
gen 8017
gen 8018
mp 237 7731 8019
intro 8020
+ 5 203
= 8022 0
= 203 0
imp 8023 8024
imp 227 8025
all 8026
= 7208 0
imp 8028 5336
ind 227
mp 8029 8030 5352
= 9 0
nz 8
law 8033
s 18
= 8035 1
+ 17 6
= 1 8037
addS 5 1
law 8039
refl 8022
law 8041
subst 8038 8022 9 8040 8042
subst 8036 8022 0 990 8043
mp 8032 8034 8044
intro 8045
dne 8046
intro 8047
intro 8048
gen 8049
mp 8027 8031 8050
gen 8051
mp 229 8021 8052
intro 8053
= 179 17
imp 8055 89
all 8056
imp 8057 89
spec 191 5 990
spec 7191 1 7192
spec 3772 5 8060
imp 621 3770
imp 131 8062
spec 220 5 990
spec 8063 1 8064
mp 118 8065 990
mp 197 8066 990
mp 196 8061 8067
mp 214 8068 990
mp 8058 8059 8069
intro 8070
dne 8071
intro 8072
intro 8073
gen 8074
gen 8075
mp 225 8054 8076
intro 8077
mp 202 7641 990
= 578 122
imp 8080 89
all 8081
imp 8082 89
spec 8081 1 990
+ 577 5
= 8085 1
= 1 143
refl 145
law 8088
subst 8087 145 17 990 8089
subst 324 17 145 8090 5391
= 8085 138
+ 51 6255
+ 122 203
+ 137 6
= 1 8095
= 8095 1
+ 122 274
+ 137 7154
= 8099 1
+ 51 123
+ 51 6601
= 8102 274
refl 8101
law 8104
subst 8103 123 6255 7902 8105
+ 137 274
+ 51 138
= 8107 8108
spec 7965 51 7966
spec 8109 1 8110
subst 8100 8101 8093 8106 8111
= 8095 138
refl 8094
law 8114
subst 8113 203 274 7220 8115
subst 8097 8098 8093 8112 8116
subst 8096 8094 8093 8117 8115
+ 51 122
+ 8119 1
+ 51 137
+ 8121 5
= 8122 1
+ 8121 1
= 8124 8108
+ 7154 1
+ 51 8
= 8126 8127
all 8128
spec 23 51 990
spec 8129 122 8130
spec 8125 1 8131
subst 8123 8101 8093 8106 8132
= 8085 13
= 577 1
spec 5850 51 5851
= 1 7133
= 7133 1
s 4163
s 7735
= 8140 203
refl 8139
law 8142
subst 8141 4163 122 4165 8143
addS 122 0
law 8145
subst 8138 8139 286 8144 8146
refl 7120
law 8148
subst 8137 7120 286 8147 8149
subst 8135 7120 8119 8136 8150
refl 599
law 8152
subst 8134 286 8119 8151 8153
subst 8086 8120 8093 8133 8154
subst 8086 8093 8094 8118 8155
subst 8092 203 5 7323 8156
subst 8086 145 17 8091 8157
mp 3763 8084 8158
intro 8159
mp 8083 990 8160
intro 8161
gen 8162
mp 206 8079 8163
intro 8164
dne 8165
mp 3766 990 8166
intro 8167
= 122 123
= 1 4163
add0 17
law 8171
refl 7160
law 8173
subst 8170 7160 17 8172 8174
subst 8169 0 1 2517 8175
subst 4421 25 5 990 8176
mp 37 990 8177
intro 8178
dne 8179
mp 3766 990 8180
intro 8181
mp 202 8168 8182
intro 8183
dne 8184
mp 3766 990 8185
intro 8186
gen 8187
mp 117 990 8188
intro 8189
dne 8190
intro 8191
intro 8192
gen 8193
gen 8194
mp 221 8078 8195
intro 8196
imp 196 89
= 8 178
imp 8199 89
all 8200
imp 8201 89
imp 8198 8202
all 8203
imp 216 8204
all 8205
imp 112 89
imp 8207 261
all 8208
ind 216
mp 112 990 2601
intro 8211
dne 8212
intro 8213
gen 8214
mp 8209 8210 8215
= 8 577
imp 8217 89
all 8218
imp 8219 89
spec 185 1 990
spec 184 17 8221
spec 7693 1 990
imp 2572 4671
spec 185 17 990
spec 8224 1 8225
mp 131 8226 990
subst 4643 203 5 7323 8227
mp 3766 990 8228
intro 8229
mp 5265 8223 8230
mp 2474 8222 8231
subst 8220 203 5 7323 8232
mp 3666 990 8233
intro 8234
gen 8235
mp 206 8079 8236
intro 8237
dne 8238
mp 8202 990 8239
intro 8240
= 8 286
imp 8242 89
all 8243
imp 8244 89
spec 112 6 990
subst 8245 0 1 2517 8246
mp 8202 990 8247
intro 8248
mp 202 8241 8249
intro 8250
dne 8251
intro 8252
gen 8253
intro 8254
gen 8255
mp 8206 8216 8256
mp 217 8197 8257
intro 8258
imp 8024 89
= 6 203
imp 8261 89
all 8262
imp 8263 89
imp 8260 8264
imp 208 8265
all 8266
imp 5336 89
= 0 203
imp 8269 89
all 8270
imp 8271 89
imp 8268 8272
ind 208
mp 5336 990 2604
intro 8275
dne 8276
intro 8277
mp 8273 8274 8278
= 203 203
spec 8262 1 990
refl 203
law 8282
mp 8280 8281 8283
intro 8284
intro 8285
intro 8286
gen 8287
mp 8267 8279 8288
mp 209 8259 8289
intro 8290
mp 196 8061 990
spec 120 1 990
spec 119 5 8293
subst 349 5 1 990 2495
mp 2493 8294 8295
mp 214 8292 8296
mp 8058 8059 8297
intro 8298
intro 8299
gen 8300
gen 8301
mp 200 8291 8302
intro 8303
nz 1
law 8305
= 8022 5769
+ 1 6
= 8308 7208
= 6 0
imp 8309 8310
+ 1 178
= 8312 13
= 178 5
imp 8313 8314
all 8315
spec 46 203 990
spec 8316 0 8317
spec 8311 5 8318
= 8037 1
+ 178 5
= 8321 1
= 1 7160
refl 5769
law 8324
subst 8323 5769 5 5771 8325
subst 8322 5 5769 8326 990
+ 51 13
= 1 8321
+ 7811 5
= 8330 1
+ 51 18
= 8332 274
refl 8127
law 8334
subst 8333 8 13 6691 8335
+ 7811 1
+ 51 25
= 8337 8338
spec 8129 5 8130
spec 8339 1 8340
subst 8331 8127 8328 8336 8341
= 8321 13
refl 7
law 8344
subst 8343 6 7154 7172 8345
subst 8322 8126 8328 8342 8346
subst 8329 7 8328 8347 8345
+ 5 274
+ 17 7154
= 8350 1
+ 17 274
= 8352 8338
+ 122 8
+ 5 123
= 8354 8355
all 8356
spec 34 5 990
spec 8357 51 8358
spec 8353 1 8359
subst 8351 8127 8328 8336 8360
= 8037 25
subst 8362 203 274 7220 8042
subst 8320 8349 8328 8361 8363
subst 8320 8328 7 8348 8364
subst 8320 7 5769 8327 8365
mp 8307 8319 8366
mp 8024 8306 8367
mp 89 990 8368
intro 8369
gen 8370
mp 189 990 8371
intro 8372
dne 8373
intro 8374
gen 8375
mp 192 8304 8376
intro 8377
spec 4703 1 990
+ 286 5
= 8380 203
= 1 145
refl 25
law 8383
subst 8382 25 5 990 8384
subst 349 5 25 8385 2495
= 8380 1
+ 51 42
s 25
s 145
= 1 8390
= 8390 1
+ 42 51
+ 6220 51
= 8394 1
+ 1 7811
= 8349 8127
spec 34 1 990
spec 33 51 8398
spec 8397 17 8399
+ 1 7096
+ 5 7120
= 8402 8
spec 6256 51 6257
refl 8401
law 8405
subst 8403 7096 7811 8404 8406
+ 6220 1
= 8408 8355
spec 22 17 7820
spec 8409 51 8410
subst 8395 8401 8396 8407 8411
subst 8395 8396 8388 8400 8412
s 42
= 1 8394
+ 42 0
s 8416
+ 6220 0
s 8418
= 8419 203
add0 42
law 8421
refl 8417
law 8423
subst 8420 8416 42 8422 8424
addS 42 0
law 8426
subst 8395 8417 8414 8425 8427
refl 8393
law 8429
subst 8415 8393 8414 8428 8430
= 8390 203
refl 8389
law 8433
subst 8432 25 42 6258 8434
subst 8392 8414 8393 8431 8435
subst 8392 8393 8388 8413 8436
subst 8391 8389 8388 8437 8434
+ 8119 5
= 8439 1
+ 51 145
= 8441 274
refl 8338
law 8443
subst 8442 25 42 6258 8444
= 8120 8101
spec 8129 17 8130
spec 8446 1 8447
subst 8440 8338 8388 8445 8448
= 8380 13
= 286 1
= 1 7120
= 7120 1
= 8139 203
refl 7161
law 8455
subst 8454 7160 17 8172 8456
addS 17 0
law 8458
subst 8453 7161 178 8457 8459
refl 7096
law 8461
subst 8452 7096 178 8460 8462
subst 8451 7096 7811 8404 8463
refl 179
law 8465
subst 8450 178 7811 8464 8466
subst 8387 8337 8388 8449 8467
subst 8387 8388 8389 8438 8468
subst 8381 25 5 8386 8469
mp 180 8379 8470
intro 8471
mp 4705 990 8472
intro 8473
gen 8474
mp 117 990 8475
intro 8476
dne 8477
intro 8478
gen 8479
gen 8480
mp 186 8378 8481
intro 8482
spec 140 1 990
+ 123 5
= 8485 18
= 6726 123
= 6601 122
imp 8487 8488
+ 443 17
+ 8490 1
= 8491 8
= 8490 5
imp 8492 8493
all 8494
spec 40 123 990
spec 8495 17 8496
spec 8489 5 8497
+ 6601 17
= 8499 1
+ 1 6220
+ 143 5
= 1 8502
= 8502 1
+ 6520 5
= 8505 1
+ 5 6255
spec 8357 1 8358
spec 32 122 8508
+ 17 6601
= 8510 25
refl 8355
law 8512
subst 8511 123 6255 7902 8513
+ 6520 1
+ 17 138
= 8515 8516
= 169 8354
all 8518
spec 23 5 990
spec 8519 122 8520
spec 8517 1 8521
subst 8506 8355 8507 8514 8522
subst 8506 8507 8501 8509 8523
= 8502 13
refl 169
law 8526
subst 8525 145 6220 6545 8527
subst 8504 8408 8501 8524 8528
subst 8503 169 8501 8529 8527
+ 6255 5
+ 7810 17
= 8532 1
+ 1 145
+ 5 143
= 8535 8
refl 8534
law 8537
subst 8536 145 6220 6545 8538
+ 7810 1
= 8540 7960
spec 22 122 7820
spec 8541 5 8542
subst 8533 8534 8501 8539 8543
= 8499 42
refl 8485
law 8546
subst 8545 123 6255 7902 8547
subst 8500 8531 8501 8544 8548
subst 8500 8501 169 8530 8549
subst 8500 169 18 990 8550
mp 8486 8498 8551
mp 124 8484 8552
intro 8553
mp 142 990 8554
intro 8555
gen 8556
mp 172 990 8557
intro 8558
dne 8559
intro 8560
gen 8561
gen 8562
gen 8563
mp 177 8483 8564
intro 8565
+ 1122 1
= 8567 156
imp 8568 89
all 8569
imp 8570 89
+ 1123 1
= 8572 1122
imp 8573 89
all 8574
imp 8575 89
+ 932 479
+ 1122 8577
= 8578 156
spec 8574 8577 990
+ 754 64
+ 1123 8581
= 8582 2971
+ 735 17
= 1 8584
refl 6737
law 8586
subst 8585 6737 137 990 8587
subst 4233 137 6737 8588 4833
* 8584 5
+ 754 8590
+ 1123 8591
* 8584 1
= 8592 8593
= 1 6601
refl 123
law 8596
subst 8595 123 17 990 8597
subst 324 17 123 8598 5391
= 8592 1
+ 932 1117
+ 1141 8601
+ 64 8602
* 6737 123
* 8584 6601
= 1 8605
= 8605 1
+ 5 443
* 8608 6255
+ 17 735
* 8610 7810
= 8611 1
+ 64 932
+ 1141 1117
+ 8613 8614
+ 925 754
+ 1452 1120
+ 8616 8617
= 8618 1
+ 932 8614
+ 64 8620
+ 754 8617
+ 925 8622
= 8623 7744
+ 1452 1
+ 754 8625
+ 1452 7924
= 8626 8627
spec 7931 1141 7932
spec 8628 1117 8629
refl 8621
law 8631
subst 8624 8620 8602 8630 8632
+ 8616 1
= 8634 7925
+ 759 5
+ 8636 1
+ 759 8
= 8637 8638
all 8639
spec 23 64 990
spec 8640 932 8641
spec 8635 8614 8642
subst 8619 8621 8603 8633 8643
* 5 6255
* 443 6255
+ 8645 8646
* 17 7810
* 735 7810
+ 8648 8649
= 8650 1
+ 8613 8646
+ 8616 8649
= 8653 8634
= 8649 1
+ 446 1122
+ 1228 1123
= 8657 1
+ 1141 1122
+ 1452 1123
= 8660 8625
refl 8659
law 8662
subst 8661 1122 1117 1128 8663
+ 1 1123
= 8657 8665
refl 8656
law 8667
subst 8666 446 1141 1455 8668
subst 8658 8659 8614 8664 8669
* 735 8
+ 1228 1087
= 8671 8672
spec 7009 1 7010
spec 8673 122 8674
subst 8655 8656 8614 8670 8675
refl 8652
law 8677
subst 8654 8646 8614 8676 8678
+ 1 8649
= 8650 8680
= 8648 1
+ 59 932
+ 69 754
+ 1 754
= 8684 8685
refl 8683
law 8687
subst 8686 59 64 1568 8688
* 122 8
+ 158 330
= 8690 8691
all 8692
spec 74 5 990
spec 8693 1 8694
spec 72 122 8695
subst 8682 8683 8613 8689 8696
refl 8647
law 8698
subst 8681 8645 8613 8697 8699
subst 8651 8652 8615 8679 8700
* 8610 1
+ 70 1087
= 8702 8703
* 145 1
+ 330 59
= 8705 8706
all 8707
spec 80 5 990
spec 8708 443 8709
spec 8704 6255 8710
subst 8612 8647 8615 8701 8711
subst 8612 8615 8603 8644 8712
* 8608 123
* 8610 6601
= 8715 8702
refl 8714
law 8717
subst 8716 123 6255 7902 8718
* 1 6601
= 8605 8720
spec 6325 5 6326
refl 8604
law 8723
subst 8721 6737 8608 8722 8724
subst 8607 8714 8609 8719 8725
subst 8607 8609 8603 8713 8726
subst 8606 8604 8603 8727 8724
+ 1141 932
+ 64 8729
+ 1117 8730
+ 1452 754
+ 925 8732
+ 1120 8733
= 8734 1
+ 1117 8729
+ 64 8736
+ 1120 8732
+ 925 8738
= 8739 7744
= 8738 1
+ 1117 932
+ 1141 8742
+ 1120 754
+ 1452 8744
= 8745 8625
+ 1120 1
+ 1 1120
= 8747 8748
spec 15 1117 990
spec 8749 932 8750
refl 8743
law 8752
subst 8746 8742 8601 8751 8753
+ 1120 8625
+ 1452 8747
= 8755 8756
+ 3270 8
+ 3270 1
+ 5 8759
= 8758 8760
all 8761
spec 34 1117 990
spec 8762 1141 8763
spec 8757 932 8764
subst 8741 8743 8602 8754 8765
refl 8737
law 8767
subst 8740 8736 8602 8766 8768
+ 1120 7744
+ 925 8747
= 8770 8771
spec 8762 64 8763
spec 8772 8729 8773
subst 8735 8737 8603 8769 8774
* 6737 1
+ 932 8776
+ 1117 8777
+ 1120 8591
= 8779 8747
= 8591 1
+ 64 1141
+ 932 8782
+ 925 1452
+ 754 8784
= 8785 1
+ 932 1141
+ 64 8787
+ 754 1452
+ 925 8789
= 8790 7744
= 7924 8685
spec 15 932 990
spec 8792 1141 8793
refl 8788
law 8795
subst 8791 8787 8729 8794 8796
spec 7926 1141 7933
subst 8786 8788 8730 8797 8798
= 8591 7924
= 8590 1
* 8608 1
* 8610 5
= 8803 1
+ 59 446
+ 69 1228
= 8806 1
+ 64 446
+ 925 1228
= 8809 7744
refl 8808
law 8811
subst 8810 446 1141 1455 8812
= 8806 6978
refl 8805
law 8815
subst 8814 59 64 1568 8816
subst 8807 8808 8782 8813 8817
spec 8704 1 8710
subst 8804 8805 8782 8818 8819
= 8590 64
refl 8776
law 8822
subst 8821 6737 8608 8722 8823
subst 8801 8802 8782 8820 8824
refl 8777
law 8826
subst 8800 8776 8782 8825 8827
subst 8781 8783 8730 8799 8828
refl 8778
law 8830
subst 8780 8777 8730 8829 8831
+ 1 8591
= 8592 8833
+ 1122 8777
refl 8835
law 8836
subst 8834 1122 1117 1128 8837
subst 8600 8778 8731 8832 8838
subst 8600 8731 8603 8775 8839
subst 8600 8603 8604 8728 8840
subst 8594 123 17 8599 8841
subst 8583 6737 137 8589 8842
mp 8579 8580 8843
intro 8844
mp 8576 990 8845
intro 8846
gen 8847
mp 126 990 8848
intro 8849
dne 8850
mp 8571 990 8851
intro 8852
gen 8853
mp 141 990 8854
intro 8855
dne 8856
intro 8857
intro 8858
gen 8859
gen 8860
gen 8861
gen 8862
mp 168 8566 8863
intro 8864
+ 443 122
+ 8866 1
= 8867 143
imp 8868 89
all 8869
imp 8870 89
+ 735 137
+ 8872 1
= 8873 8866
imp 8874 89
all 8875
imp 8876 89
+ 8866 8
= 8878 143
spec 8875 8 990
+ 8872 18
= 8881 6255
+ 8584 1
= 8881 8883
= 8881 1
+ 122 443
+ 5 8886
+ 1 8887
+ 6737 123
+ 8584 6601
= 1 8890
= 8890 1
+ 8608 6255
+ 8610 7810
= 8894 1
+ 1 8886
+ 5 8896
spec 32 8886 8508
+ 443 6255
+ 5 8899
+ 735 7810
+ 17 8901
= 8902 25
= 8901 1
+ 1 8866
+ 5 8872
= 8906 8
spec 6325 122 6326
refl 8905
law 8909
subst 8907 8866 8886 8908 8910
+ 959 8
+ 5 6454
= 8912 8913
all 8914
spec 34 443 990
spec 8915 1 8916
spec 6211 122 8917
subst 8904 8905 8896 8911 8918
refl 8900
law 8920
subst 8903 8899 8896 8919 8921
+ 8610 1
+ 17 4688
= 8923 8924
spec 8519 443 8520
spec 8925 6255 8926
subst 8895 8900 8897 8922 8927
subst 8895 8897 8888 8898 8928
+ 8608 123
+ 8610 6601
= 8931 8923
refl 8930
law 8933
subst 8932 123 6255 7902 8934
+ 1 6601
= 8890 8936
refl 8889
law 8938
subst 8937 6737 8608 8722 8939
subst 8892 8930 8893 8935 8940
subst 8892 8893 8888 8929 8941
subst 8891 8889 8888 8942 8939
+ 8886 13
+ 137 735
+ 8945 6669
= 8946 1
+ 1 8608
+ 122 8948
+ 5 8610
+ 137 8950
= 8951 1
+ 122 8608
+ 1 8953
+ 137 8610
+ 5 8955
= 8956 8
+ 137 25
= 8958 8516
spec 7965 5 7966
spec 8959 443 8960
refl 8954
law 8962
subst 8957 8953 8887 8961 8963
spec 7961 8608 7967
subst 8952 8954 8888 8964 8965
+ 443 13
+ 122 8967
+ 735 6669
+ 137 8969
= 8970 138
= 8969 1
+ 1 6737
+ 5 8584
= 8974 8
refl 8973
law 8976
subst 8975 6737 8608 8722 8977
spec 6211 5 8917
subst 8972 8973 8948 8978 8979
refl 8968
law 8981
subst 8971 8967 8948 8980 8982
+ 8945 1
+ 137 4688
= 8984 8985
= 6738 7962
all 8987
spec 23 122 990
spec 8988 443 8989
spec 8986 13 8990
subst 8947 8968 8949 8983 8991
subst 8947 8949 8888 8966 8992
+ 8886 8
+ 8945 18
= 8995 8984
refl 8994
law 8997
subst 8996 8 13 6691 8998
+ 1 18
= 8881 9000
refl 8878
law 9002
subst 9001 8866 8886 8908 9003
subst 8885 8994 8944 8999 9004
subst 8885 8944 8888 8993 9005
subst 8885 8888 8889 8943 9006
subst 8884 123 17 8599 9007
subst 8882 6737 137 8589 9008
mp 8879 8880 9009
intro 9010
mp 8877 990 9011
intro 9012
gen 9013
mp 126 990 9014
intro 9015
dne 9016
mp 8871 990 9017
intro 9018
gen 9019
mp 141 990 9020
intro 9021
dne 9022
intro 9023
intro 9024
gen 9025
gen 9026
gen 9027
gen 9028
mp 155 8865 9029
intro 9030
= 7959 17
spec 2711 8 990
+ 443 18
= 9034 1
= 9034 13
= 1 8490
refl 6601
law 9038
subst 9037 6601 122 990 9039
subst 2393 122 6601 9040 2395
+ 1 7810
+ 8490 5
= 1 9043
= 9043 1
+ 17 443
+ 9046 5
= 9047 1
+ 5 4819
spec 32 137 8508
+ 17 6737
= 9051 25
spec 5969 1 5970
refl 7960
law 9054
subst 9052 138 4819 9053 9055
+ 9046 1
+ 17 2575
= 9057 9058
spec 8519 137 8520
spec 9059 1 9060
subst 9048 7960 9049 9056 9061
subst 9048 9049 9042 9050 9062
= 9043 13
spec 5969 5 5970
refl 6726
law 9066
subst 9064 6601 7810 9065 9067
subst 9045 8540 9042 9063 9068
subst 9044 6726 9042 9069 9067
+ 137 13
+ 443 6669
= 9072 1
+ 5 8490
= 9074 8
refl 8936
law 9076
subst 9075 6601 7810 9065 9077
spec 6212 1 6213
spec 7964 5 9079
subst 9073 8936 9042 9078 9080
= 9034 2575
refl 7959
law 9083
subst 9082 8 13 6691 9084
subst 9035 9071 9042 9081 9085
subst 9035 9042 6726 9070 9086
subst 9036 6601 122 9041 9087
subst 9035 123 17 8599 9088
mp 9032 9033 9089
intro 9090
mp 2713 990 9091
intro 9092
gen 9093
mp 126 990 9094
intro 9095
dne 9096
mp 2667 990 9097
intro 9098
gen 9099
mp 126 990 9100
intro 9101
dne 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
mp 136 9031 9108
intro 9109
= 5769 1
spec 116 0 990
= 7160 1
subst 9113 5 1 990 5771
mp 9111 9112 9114
intro 9115
intro 9116
gen 9117
gen 9118
mp 121 9110 9119
intro 9120
spec 110 1 990
mp 3 9122 4371
intro 9123
gen 9124
mp 113 9121 9125
intro 9126
= 7208 1
spec 105 0 990
mp 9128 9129 7212
intro 9130
gen 9131
mp 108 9127 9132
intro 9133
* 1 0
= 9135 0
spec 100 0 990
mul0 1
law 9138
mp 9136 9137 9139
intro 9140
gen 9141
mp 103 9134 9142
intro 9143
spec 95 1 990
spec 56 1 990
mp 56 9145 9146
intro 9147
gen 9148
mp 98 9144 9149
intro 9150
spec 90 51 990
mp 53 9152 7873
intro 9153
gen 9154
mp 93 9151 9155
intro 9156
* 69 203
* 17 231
= 9158 9159
imp 84 9160
all 9161
* 59 0
* 5 9135
= 9163 9164
ind 84
* 69 0
= 9167 1
= 2618 70
= 1 5338
refl 9135
law 9171
subst 9170 9135 0 9139 9172
refl 5338
law 9174
subst 9169 0 9135 9173 9175
= 1 2618
mul0 5
law 9178
subst 9177 5338 0 9179 9175
subst 2387 5338 9164 9176 9180
mul0 59
law 9182
subst 9168 0 9164 9181 9183
mp 9165 9166 9184
* 546 6
= 9186 1
+ 82 69
* 546 5
+ 9189 546
= 9190 1
+ 83 69
* 122 69
+ 9193 546
= 9194 1
+ 59 5
* 17 9196
+ 69 17
* 122 9198
= 9199 330
= 1 7784
mulS 5 1
law 9202
refl 231
law 9204
subst 9201 231 9196 9203 9205
refl 9197
law 9207
subst 9200 9196 231 9206 9208
= 1 9199
* 122 309
+ 9193 330
= 9211 9212
* 137 8
+ 477 479
= 9214 9215
all 9216
spec 74 17 990
spec 9217 59 9218
spec 9213 5 9219
subst 9210 9197 9192 9220 9208
subst 9195 9197 9159 9209 9221
+ 1 546
= 9190 9223
refl 9188
law 9225
subst 9224 82 83 990 9226
subst 9191 9192 9159 9222 9227
mulS 69 1
law 9229
subst 9187 9188 9159 9228 9230
intro 9231
gen 9232
mp 9162 9185 9233
gen 9234
gen 9235
mp 87 9157 9236
intro 9237
* 6701 5
= 9239 1
* 1 18
* 5 6701
= 9242 1
+ 1565 64
+ 932 925
= 9245 1
+ 70 64
+ 158 925
= 9248 2552
spec 66 1 990
spec 65 5 9250
refl 9247
law 9252
subst 9249 64 59 9251 9253
= 9245 7871
spec 65 17 9250
refl 9244
law 9257
subst 9255 1565 70 9256 9258
subst 9246 9247 77 9254 9259
* 5 123
+ 932 59
= 9261 9262
spec 73 17 7880
spec 9263 5 9264
subst 9243 9244 77 9260 9265
* 6701 1
* 1 6701
= 9267 9268
spec 66 18 990
spec 9269 1 9270
subst 9240 9241 77 9266 9271
gen 9272
gen 9273
gen 9274
mp 81 9238 9275
intro 9276
* 17 8022
+ 69 230
= 9278 9279
imp 72 9280
all 9281
* 5 7208
+ 59 5338
= 9283 9284
ind 72
* 17 5769
= 9287 1
= 69 1
+ 59 0
+ 69 0
= 9291 309
refl 9290
law 9293
subst 9292 0 5338 9180 9294
= 1 9291
add0 59
law 9297
subst 9296 9290 59 9298 9294
subst 9289 9290 9284 9295 9299
= 9287 70
refl 9283
law 9302
subst 9301 7208 1 7212 9303
subst 9288 59 9284 9300 9304
mp 9285 9286 9305
* 122 8037
= 9307 1
* 17 9
* 122 8035
= 9310 1
+ 68 17
* 122 18
+ 9313 122
= 9314 1
+ 71 17
+ 546 158
+ 9317 122
= 9318 1
+ 70 17
+ 69 9320
+ 158 122
+ 546 9322
= 9323 547
mulS 17 1
law 9325
subst 7699 230 9320 9326 7701
refl 9321
law 9328
subst 9324 9320 230 9327 9329
+ 9317 1
+ 546 2552
= 9331 9332
+ 4428 1
+ 604 8
= 9334 9335
all 9336
spec 23 69 990
spec 9337 70 9338
spec 9333 17 9339
subst 9319 9321 9279 9330 9340
= 9314 6255
refl 9312
law 9343
subst 9342 68 71 990 9344
subst 9315 9316 9279 9341 9345
mulS 17 8
law 9347
subst 9311 9312 9279 9346 9348
= 9307 330
refl 9278
law 9351
subst 9350 8022 9 8040 9352
subst 9308 9309 9279 9349 9353
intro 9354
gen 9355
mp 9282 9306 9356
gen 9357
gen 9358
mp 75 9277 9359
intro 9360
* 203 5
= 231 9362
imp 65 9363
all 9364
= 9135 48
ind 65
= 5338 1
subst 2537 48 0 2535 2539
subst 9368 0 48 9369 9139
mp 9366 9367 9370
= 7784 1
= 9198 1
+ 64 5
* 6 17
= 1 9375
spec 62 1 990
spec 61 5 9377
refl 9362
law 9379
subst 9376 9362 9374 9378 9380
= 9198 42
refl 9196
law 9383
subst 9382 59 64 990 9384
subst 9373 9374 9362 9381 9385
subst 9372 9196 9362 9386 9203
intro 9387
gen 9388
mp 9365 9371 9389
gen 9390
mp 67 9361 9391
intro 9392
* 6 203
+ 231 203
= 9394 9395
imp 61 9396
all 9397
+ 9135 0
= 7457 9399
ind 61
= 7461 1
+ 5338 0
= 1 9403
add0 9135
law 9405
refl 9399
law 9407
subst 9404 9399 9135 9406 9408
subst 2387 9135 9399 9409 9173
subst 9402 0 9399 9410 7465
mp 9400 9401 9411
* 178 6
= 9413 1
+ 4718 178
= 9415 1
+ 60 6
+ 69 5
+ 9418 178
= 9419 1
+ 60 5
s 9421
+ 9418 17
s 9423
= 9424 1
+ 9196 1
s 9426
+ 9198 5
s 9428
= 9429 1
+ 9196 203
+ 9198 6
= 9432 8308
refl 9431
law 9434
subst 9433 9196 231 9206 9435
= 1 9432
addS 9196 1
law 9438
subst 9437 9431 9427 9439 9435
subst 9430 9431 9395 9436 9440
= 9424 203
+ 9418 1
+ 309 5
= 9443 9444
+ 4362 1
+ 547 5
= 9446 9447
all 9448
spec 29 59 990
spec 9449 1 9450
spec 9445 5 9451
refl 9422
law 9453
subst 9442 9421 9426 9452 9454
subst 9425 9427 9395 9441 9455
addS 60 5
law 9457
subst 9420 9422 9395 9456 9458
= 9415 8312
subst 9460 58 60 990 7592
subst 9416 9417 9395 9459 9461
mulS 6 1
law 9463
subst 9414 7590 9395 9462 9464
intro 9465
gen 9466
mp 9398 9412 9467
gen 9468
mp 63 9393 9469
intro 9470
* 51 203
= 9472 203
imp 56 9473
all 9474
* 51 0
= 9476 0
ind 56
mul0 51
law 9479
mp 9477 9478 9480
* 51 6
= 9482 1
+ 55 51
* 51 5
+ 9485 51
= 9486 1
+ 55 0
s 9488
+ 9485 0
s 9490
= 9491 1
s 55
s 9485
= 9494 203
refl 9493
law 9496
subst 9495 55 1 990 9497
= 9491 203
add0 55
law 9500
refl 9489
law 9502
subst 9499 9488 55 9501 9503
subst 9492 9493 203 9498 9504
addS 55 0
law 9506
subst 9487 9489 203 9505 9507
mulS 51 1
law 9509
subst 9483 9484 203 9508 9510
intro 9511
gen 9512
mp 9475 9481 9513
mp 57 9471 9514
intro 9515
= 2032 1
+ 9135 1
+ 5338 5
= 9519 1
= 9519 13
refl 9518
law 9522
subst 9521 9135 0 9139 9523
subst 9520 2 1 4371 9524
mulS 1 0
law 9526
subst 9517 9518 1 9525 9527
gen 9528
mp 54 9516 9529
intro 9530
* 0 203
= 9532 0
imp 49 9533
all 9534
* 0 0
= 9536 0
ind 49
mul0 0
law 9539
mp 9537 9538 9540
* 0 6
= 9542 1
+ 48 0
+ 2536 0
= 9545 1
add0 48
law 9547
subst 9546 48 0 990 9548
mulS 0 1
law 9550
subst 9543 9544 0 9549 9551
intro 9552
gen 9553
mp 9535 9541 9554
mp 50 9531 9555
intro 9556
= 123 25
imp 9558 7708
= 138 8
imp 9560 4447
all 9561
spec 40 17 990
spec 9562 5 9563
spec 9559 1 9564
= 145 1
= 6220 1
spec 14 5 7202
subst 9567 13 8 9568 990
subst 9566 42 8 9569 6258
mp 36 9565 9570
intro 9571
gen 9572
gen 9573
gen 9574
mp 47 9557 9575
intro 9576
+ 17 203
= 9578 8022
imp 9579 37
imp 38 9580
all 9581
= 5769 7208
imp 9583 114
ind 38
subst 9113 7208 1 7212 990
subst 620 5769 1 9586 8326
intro 9587
mp 9584 9585 9588
= 8389 9
inj 25 8
law 9591
+ 122 6
= 9593 1
subst 9594 8022 9 8040 990
= 1 9593
addS 17 1
law 9597
refl 9578
law 9599
subst 9596 9578 8389 9598 9600
subst 8392 9578 9 9595 9601
mp 9590 9592 9602
mp 36 990 9603
intro 9604
intro 9605
gen 9606
mp 9582 9589 9607
gen 9608
gen 9609
mp 41 9577 9610
intro 9611
+ 122 18
= 9613 1
+ 6701 5
= 9615 1
+ 6669 1
+ 6788 1
+ 17 123
= 9618 9619
spec 8519 17 8520
spec 9620 1 9621
= 9615 13
spec 6256 5 6257
refl 19
law 9625
subst 9623 18 6669 9624 9626
subst 9616 9617 31 9622 9627
= 1 9615
+ 6701 1
+ 122 25
= 9630 9631
= 6726 7959
all 9633
spec 23 17 990
spec 9634 5 9635
spec 9632 1 9636
subst 9629 19 20 9637 9626
subst 9614 19 31 9628 9638
gen 9639
gen 9640
gen 9641
mp 35 9612 9642
intro 9643
+ 17 13
+ 145 17
= 1 9646
spec 9634 1 9635
spec 8518 5 9648
refl 26
law 9650
subst 9647 26 9645 9649 9651
= 9613 123
refl 20
law 9654
subst 9653 8 13 6691 9655
subst 9614 9645 26 9652 9656
subst 9616 20 26 9657 9637
gen 9658
gen 9659
gen 9660
mp 30 9644 9661
intro 9662
+ 18 203
+ 17 8022
= 9664 9665
imp 21 9666
all 9667
+ 8 0
+ 5 7208
= 9669 9670
ind 21
+ 18 0
= 9673 1
= 18 25
= 1 5769
refl 7208
law 9677
subst 9676 7208 1 7212 9678
refl 8
law 9680
subst 9675 1 7208 9679 9681
add0 8
law 9683
subst 9674 8 9670 9682 9684
mp 9671 9672 9685
+ 6701 6
= 9687 1
s 19
s 9615
= 9690 1
s 20
s 9613
= 9693 1
+ 17 9
+ 122 8035
= 9696 123
refl 9695
law 9698
subst 9697 9 8022 8043 9699
= 1 9696
addS 17 8
law 9702
subst 9701 9695 9692 9703 9699
subst 9694 9695 9665 9700 9704
= 9690 203
refl 9689
law 9707
subst 9706 19 20 990 9708
subst 9691 9692 9665 9705 9709
addS 18 1
law 9711
subst 9688 9689 9665 9710 9712
intro 9713
gen 9714
mp 9668 9686 9715
gen 9716
gen 9717
mp 24 9663 9718
intro 9719
+ 203 5
= 8022 9721
imp 14 9722
all 9723
= 7208 2
ind 14
= 1 6727
refl 2
law 9728
subst 9727 2 1 4371 9729
subst 9111 1 2 9730 7212
mp 9725 9726 9731
s 13
+ 6 17
= 1 9734
spec 11 1 990
spec 10 5 9736
refl 9721
law 9738
subst 9735 9721 9733 9737 9739
= 8035 203
refl 9
law 9742
subst 9741 8 13 990 9743
subst 8036 9733 9721 9740 9744
subst 8320 9 9721 9745 8040
intro 9746
gen 9747
mp 9724 9732 9748
gen 9749
mp 16 9720 9750
intro 9751
+ 6 203
s 8022
= 9753 9754
imp 10 9755
all 9756
+ 203 0
= 9758 7209
ind 10
+ 6 0
= 9761 1
subst 8261 1 7208 9679 8283
add0 203
law 9764
subst 9762 203 7209 9763 9765
mp 9759 9760 9766
+ 178 6
= 9768 1
s 7
s 8321
= 9771 1
s 9
s 8035
= 9774 203
refl 9773
law 9776
subst 9775 9 8022 8043 9777
= 9771 203
refl 9770
law 9780
subst 9779 7 9 990 9781
subst 9772 9773 9754 9778 9782
addS 6 1
law 9784
subst 9769 9770 9754 9783 9785
intro 9786
gen 9787
mp 9757 9767 9788
gen 9789
mp 12 9752 9790
intro 9791
+ 0 203
= 9793 203
imp 3 9794
all 9795
+ 0 0
= 9797 0
ind 3
add0 0
law 9800
mp 9798 9799 9801
+ 0 6
= 9803 1
s 2
s 6727
= 9806 203
refl 9805
law 9808
subst 9807 2 1 990 9809
addS 0 1
law 9811
subst 9804 9805 203 9810 9812
intro 9813
gen 9814
mp 9796 9802 9815
mp 4 9792 9816"
open GosperProdPA.Peanis.ReplayBlock
theorem goalOk : allowed GosperProdPA.Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take GosperProdPA.Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take GosperProdPA.Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take GosperProdPA.Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take GosperProdPA.Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take GosperProdPA.Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take GosperProdPA.Peanis.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take GosperProdPA.Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done GosperProdPA.Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : GosperProdPA.Peanis.accept GosperProdPA.Peanis.Theory.pa target certificate := 
  finish GosperProdPA.Peanis.Theory.pa target certificate goalOk
    (link GosperProdPA.Peanis.Theory.pa target (start certificate) 24 result0
    (link GosperProdPA.Peanis.Theory.pa target part0.rest 10 result1
    (link GosperProdPA.Peanis.Theory.pa target part1.rest 13 result2
    (link GosperProdPA.Peanis.Theory.pa target part2.rest 7 result3
    (link GosperProdPA.Peanis.Theory.pa target part3.rest 8 result4
    (link GosperProdPA.Peanis.Theory.pa target part4.rest 14 result5
    (link GosperProdPA.Peanis.Theory.pa target part5.rest 10 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) :=
  GosperProdPA.Peanis.export_negative verified GosperProdPA.Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) :=
  GosperProdPA.Peanis.export_correct verified GosperProdPA.Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end GosperProdReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace GosperProdReplay
open GosperProdPA.Peanis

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

end GosperProdReplay
