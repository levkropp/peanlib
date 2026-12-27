-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdAntiReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdAntiPA.Peanis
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

end ZsqrtdAntiPA.Peanis



namespace ZsqrtdAntiPA.Peanis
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

end ZsqrtdAntiPA.Peanis



namespace ZsqrtdAntiPA.Peanis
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

end ZsqrtdAntiPA.Peanis



namespace ZsqrtdAntiPA.Peanis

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

end ZsqrtdAntiPA.Peanis



namespace ZsqrtdAntiPA.Peanis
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

end ZsqrtdAntiPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdAntiPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdAntiPA.Peanis.Term.var
  | "z" => some ``ZsqrtdAntiPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdAntiPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdAntiPA.Peanis.Term.add
  | "*" => some ``ZsqrtdAntiPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdAntiPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdAntiPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdAntiPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdAntiPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdAntiPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdAntiPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdAntiPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdAntiPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdAntiPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdAntiPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdAntiPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdAntiPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdAntiPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdAntiPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdAntiPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdAntiPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdAntiPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdAntiPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdAntiPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdAntiPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdAntiPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdAntiPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdAntiPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdAntiPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdAntiPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdAntiPA.Peanis.Proof.comp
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

elab "zsqrtd_anti_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdAntiPA.Peanis.Export



namespace ZsqrtdAntiPA.PeanisMeta.Direct
open ZsqrtdAntiPA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : ZsqrtdAntiPA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : ZsqrtdAntiPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdAntiPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdAntiPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdAntiPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdAntiPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdAntiPA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end ZsqrtdAntiPA.PeanisMeta.Direct

open ZsqrtdAntiPA.Peanis Lean
namespace ZsqrtdAntiPA.PeanisMeta.Checked
open ZsqrtdAntiPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdAntiPA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdAntiPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdAntiPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdAntiPA.PeanisMeta.Checked

namespace ZsqrtdAntiPA.PeanisMeta.Checked
open ZsqrtdAntiPA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end ZsqrtdAntiPA.PeanisMeta.Checked



namespace ZsqrtdAntiReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdAntiPA.Peanis.Form :=
  zsqrtd_anti_pa_table% "v n5
v n0
* 1 1
= 0 2
bot
imp 3 4
all 5
v n2
z
= 7 8
imp 9 4
= 1 8
imp 10 11
s 8
v n3
* 13 14
* 15 14
+ 16 1
* 0 7
* 18 7
= 17 19
imp 20 4
all 21
imp 22 4
imp 10 23
imp 11 4
v n1
* 0 26
* 27 26
+ 28 1
v n4
* 13 30
* 31 30
= 29 32
imp 33 4
all 34
imp 35 4
imp 25 36
imp 37 4
imp 24 38
imp 39 4
imp 40 4
imp 12 41
imp 42 4
= 14 8
imp 44 4
= 26 8
imp 45 46
+ 32 1
= 48 28
imp 49 4
all 50
imp 51 4
imp 45 52
imp 46 4
+ 19 1
= 55 16
imp 56 4
all 57
imp 58 4
imp 54 59
imp 60 4
imp 53 61
imp 62 4
imp 63 4
imp 47 64
imp 65 4
imp 46 25
imp 67 4
imp 68 4
imp 9 69
imp 70 4
imp 71 4
imp 44 72
imp 73 4
imp 66 74
imp 43 75
imp 6 76
all 77
all 78
all 79
all 80
all 81"
noncomputable def certificate : ZsqrtdAntiPA.Peanis.Proof :=
  zsqrtd_anti_pa_table% "z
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
= 246 17
imp 247 89
all 248
imp 249 89
= 246 5
imp 251 89
all 252
imp 253 89
= 246 69
imp 255 89
all 256
imp 257 89
imp 254 258
imp 250 259
all 260
all 261
imp 188 123
all 263
all 264
s 51
+ 266 1
= 267 5
imp 268 89
all 269
imp 270 89
= 59 17
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 5
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
imp 284 89
imp 278 89
imp 286 89
imp 277 287
imp 288 89
imp 289 89
imp 275 290
imp 291 89
imp 292 89
all 293
imp 294 89
imp 285 295
imp 271 296
all 297
= 48 5
imp 299 89
all 300
imp 301 89
imp 302 206
all 303
= 70 5
imp 305 89
all 306
imp 307 89
= 5 0
imp 309 89
imp 207 310
imp 308 311
all 312
all 313
= 25 69
imp 315 89
all 316
imp 317 89
imp 254 318
all 319
all 320
imp 207 123
imp 308 322
all 323
all 324
= 7 17
imp 326 89
all 327
imp 328 89
imp 329 89
imp 271 330
imp 331 89
imp 332 89
imp 275 333
imp 334 89
imp 335 89
all 336
imp 337 89
imp 285 338
imp 271 339
all 340
* 127 1
= 342 17
imp 343 89
all 344
imp 345 89
= 342 5
imp 347 89
all 348
imp 349 89
imp 308 350
imp 346 351
all 352
all 353
all 354
* 0 0
+ 356 1
= 357 0
imp 358 89
all 359
imp 360 89
* 51 51
= 246 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 215 329
all 370
all 371
imp 201 89
imp 373 219
all 374
all 375
* 5 5
s 377
+ 378 1
* 6 6
= 379 380
imp 381 89
all 382
imp 383 89
all 384
+ 377 1
= 386 377
imp 387 89
all 388
imp 389 89
imp 384 89
imp 390 391
imp 392 89
all 393
= 386 17
imp 395 89
all 396
imp 397 89
= 184 380
imp 399 89
all 400
imp 401 89
imp 402 89
imp 398 403
imp 404 89
s 127
= 386 406
imp 407 89
all 408
imp 409 89
s 406
+ 411 1
= 412 380
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 405 422
all 423
all 424
imp 405 89
all 426
imp 427 89
all 428
= 5 51
imp 430 89
imp 202 285
imp 431 432
imp 308 433
all 434
all 435
= 267 17
imp 437 89
all 438
imp 439 89
imp 201 285
imp 440 441
imp 308 442
all 443
all 444
s 142
+ 446 1
= 447 127
imp 448 89
all 449
imp 450 89
s 161
+ 452 1
= 453 163
imp 454 89
all 455
imp 456 89
imp 123 457
imp 250 458
imp 451 459
all 460
all 461
all 462
all 463
= 7 377
imp 465 89
all 466
imp 467 89
imp 271 468
all 469
imp 405 329
imp 440 471
all 472
all 473
all 471
imp 271 475
all 476
* 17 17
+ 478 1
= 479 127
imp 480 89
all 481
imp 482 89
= 386 127
imp 484 89
all 485
imp 486 89
+ 406 1
= 488 380
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 123
imp 483 496
all 497
all 498
all 499
all 496
imp 275 89
imp 501 502
imp 271 503
all 504
imp 505 89
imp 271 506
imp 507 89
imp 284 508
imp 508 284
imp 510 89
imp 509 511
imp 512 89
all 513
= 59 127
imp 515 89
all 516
imp 517 89
imp 518 89
imp 219 519
imp 271 520
all 521
= 1 17
imp 277 523
imp 518 524
all 525
imp 526 89
imp 440 527
imp 528 89
imp 522 529
imp 402 530
imp 440 531
all 532
all 533
= 267 266
imp 535 89
all 536
imp 537 89
= 59 266
imp 539 89
all 540
imp 541 89
= 1 266
imp 277 543
imp 542 544
all 545
imp 546 89
imp 538 547
imp 548 89
imp 284 502
imp 550 89
imp 551 89
all 552
imp 553 89
imp 277 554
all 555
= 342 69
imp 557 89
all 558
imp 559 89
imp 346 560
all 561
all 562
all 563
imp 231 89
all 565
imp 566 89
imp 567 206
all 568
imp 275 275
imp 102 570
all 571
imp 572 89
imp 92 573
imp 574 89
imp 575 89
imp 102 576
imp 577 89
all 578
imp 254 212
all 580
= 246 6
imp 582 89
all 583
imp 584 89
all 585
= 7 406
imp 587 89
all 588
imp 589 89
* 406 1
+ 591 5
= 592 17
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 599 89
all 600
imp 601 89
all 602
all 603
= 7 127
imp 605 89
all 606
imp 607 89
+ 69 1
= 609 127
imp 610 89
imp 608 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 254 619
all 620
all 621
= 17 0
= 1 127
imp 623 624
= 246 127
imp 626 89
all 627
imp 628 89
+ 342 5
= 630 142
imp 631 89
all 632
imp 633 89
imp 634 89
imp 608 635
imp 636 89
imp 629 637
imp 638 89
imp 625 639
imp 640 89
imp 613 641
all 642
all 643
all 644
all 645
imp 309 523
+ 70 5
= 648 127
imp 649 89
all 650
imp 651 89
imp 652 89
imp 329 653
imp 654 89
imp 250 655
imp 656 89
imp 647 657
imp 658 89
imp 659 89
all 660
imp 661 89
all 662
all 663
= 59 142
imp 665 89
all 666
imp 667 89
imp 518 275
imp 668 669
all 670
imp 671 89
imp 275 672
imp 673 89
imp 674 89
imp 518 675
imp 676 89
imp 668 275
imp 518 678
all 679
imp 680 89
imp 518 681
imp 682 89
imp 683 89
imp 275 684
imp 685 89
imp 677 686
all 687
all 688
all 689
= 342 18
imp 691 89
all 692
imp 693 89
imp 694 350
imp 346 695
all 696
all 697
all 698
imp 694 346
imp 350 700
all 701
all 702
all 703
+ 17 163
+ 0 342
= 705 706
imp 707 89
all 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 308
all 714
all 715
v n5
* 717 5
+ 142 718
* 717 1
+ 127 720
= 719 721
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
+ 127 718
+ 17 720
= 729 730
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
= 719 730
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 737 744
imp 728 745
all 746
all 747
all 748
all 749
* 142 5
+ 127 751
* 142 1
+ 17 753
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
+ 17 751
+ 127 753
= 762 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 761 770
all 771
all 772
all 773
= 753 127
imp 775 89
all 776
imp 777 89
imp 761 737
imp 778 779
all 780
all 781
all 782
all 783
imp 308 713
all 785
all 786
= 59 717
imp 788 89
all 789
imp 790 89
imp 791 275
imp 668 792
all 793
imp 794 89
imp 668 795
imp 796 89
imp 797 89
imp 518 798
imp 799 89
imp 518 792
all 801
imp 802 89
imp 668 803
imp 804 89
imp 805 89
imp 275 806
imp 807 89
imp 800 808
imp 728 809
all 810
all 811
all 812
all 813
imp 623 309
= 7 142
imp 816 89
all 817
imp 818 89
* 127 17
+ 820 1
= 821 142
imp 822 89
imp 819 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 629 828
imp 829 89
imp 815 830
imp 831 89
imp 613 832
all 833
all 834
all 835
all 836
imp 309 206
imp 250 616
imp 839 89
imp 838 840
imp 841 89
imp 842 89
all 843
imp 844 89
all 845
all 846
s 717
= 447 848
imp 849 89
all 850
imp 851 89
* 446 5
+ 853 127
= 854 717
* 446 1
+ 856 17
= 857 717
imp 858 219
imp 855 859
imp 852 860
all 861
all 862
all 863
all 864
all 865
all 866
= 488 717
imp 868 89
all 869
imp 870 89
* 142 127
+ 872 17
= 873 717
imp 874 89
imp 871 875
imp 876 89
= 7 717
imp 878 89
all 879
imp 880 89
+ 751 1
= 882 717
imp 883 89
imp 881 884
imp 885 89
= 127 5
= 17 1
imp 888 89
imp 887 889
imp 890 89
imp 886 891
imp 877 892
all 893
all 894
all 895
all 896
all 897
all 898
imp 641 613
imp 832 900
imp 629 901
all 902
all 903
all 904
all 905
imp 641 610
imp 832 907
all 908
all 909
all 910
all 911
+ 142 342
= 705 913
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 659 920
all 921
all 922
all 923
= 127 0
= 5 17
imp 925 926
= 246 142
imp 928 89
all 929
imp 930 89
= 184 142
imp 932 89
all 933
imp 934 89
+ 753 17
= 936 127
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 931 943
imp 944 89
imp 927 945
imp 946 89
imp 791 678
all 948
imp 949 89
imp 518 950
imp 951 89
imp 952 89
imp 668 953
imp 954 89
imp 808 955
imp 947 956
all 957
all 958
all 959
all 960
= 25 127
imp 962 89
all 963
imp 964 89
imp 677 89
all 966
imp 967 89
imp 965 968
all 969
all 970
all 971
all 968
all 973
* 820 1
= 975 163
imp 976 89
all 977
imp 978 89
imp 308 979
all 980
all 981
all 982
imp 623 89
imp 979 308
imp 984 985
all 986
all 987
all 988
= 342 717
imp 990 89
all 991
imp 992 89
= 342 142
imp 994 89
all 995
imp 996 89
v n6
= 59 998
imp 999 89
all 1000
imp 1001 89
imp 791 668
imp 1002 1003
all 1004
imp 1005 89
imp 997 1006
imp 1007 89
imp 1008 89
imp 993 1009
imp 1010 89
* 17 717
= 59 1012
imp 1013 89
all 1014
imp 1015 89
* 17 142
= 59 1017
imp 1018 89
all 1019
imp 1020 89
* 17 127
= 59 1022
imp 1023 89
all 1024
imp 1025 89
imp 1021 1026
imp 1016 1027
imp 1011 1028
all 1029
all 1030
all 1031
all 1032
all 1033
imp 119 308
all 1035
all 1036
imp 275 276
imp 518 1038
all 1039
= 55 17
imp 1041 89
all 1042
imp 1043 89
= 59 51
imp 1045 89
all 1046
imp 1047 89
imp 275 1048
imp 518 1049
all 1050
imp 1051 89
imp 97 1052
imp 1053 89
imp 1054 89
imp 1044 1055
imp 1056 89
imp 1040 1057
all 1058
all 1059
imp 518 276
imp 275 1061
all 1062
= 59 820
imp 1064 89
all 1065
imp 1066 89
imp 1067 518
imp 518 1067
imp 1069 89
imp 1068 1070
imp 1071 89
imp 1063 1072
all 1073
all 1074
all 1075
imp 668 276
imp 275 1077
all 1078
imp 1067 275
imp 275 1067
imp 1081 89
imp 1080 1082
imp 1083 89
imp 1079 1084
all 1085
all 1086
all 1087
* 1 1
= 1089 0
imp 1090 89
imp 207 1091
all 1092
imp 1090 206
all 1094
* 478 1
= 1096 377
imp 1097 89
all 1098
imp 1099 89
imp 1100 308
all 1101
all 1102
= 820 0
+ 127 1089
= 142 1105
imp 1106 89
all 1107
* 17 1089
+ 377 1109
* 127 1089
= 1110 1111
imp 309 207
imp 1113 89
imp 1112 1114
imp 1108 1115
imp 1104 1116
all 1117
all 1118
all 1119
all 1120
= 127 1089
imp 1122 89
all 1123
= 377 1109
imp 1125 1114
imp 1124 1126
all 1127
all 1128
all 1129
imp 984 206
* 51 127
* 1132 127
+ 1133 1
* 717 17
* 1135 17
= 1134 1136
imp 1137 89
all 1138
imp 1139 89
imp 984 1140
* 718 5
+ 1142 1
* 51 142
* 1144 142
= 1143 1145
imp 1146 89
all 1147
imp 1148 89
imp 207 1149
imp 1150 89
imp 1141 1151
imp 1152 89
imp 1153 89
imp 1131 1154
imp 1155 89
imp 925 89
imp 1157 309
+ 1145 1
= 1159 1142
imp 1160 89
all 1161
imp 1162 89
imp 1157 1163
+ 1136 1
= 1165 1133
imp 1166 89
all 1167
imp 1168 89
imp 310 1169
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
imp 1158 1174
imp 1175 89
imp 925 207
imp 1177 89
imp 623 310
imp 1179 89
imp 1114 89
imp 623 1181
imp 1182 89
hyp
mp 925 1184 1184
mp 623 1184 1184
mp 309 1184 1184
mp 206 1187 1184
intro 1188
mp 1114 1186 1189
intro 1190
mp 1183 1185 1191
intro 1192
intro 1193
intro 1187
intro 1195
mp 1179 1184 1196
intro 1197
dne 1198
mp 309 1194 1199
intro 1200
intro 1186
intro 1202
mp 1179 1184 1203
intro 1204
dne 1205
mp 623 1201 1206
intro 1207
* 142 377
= 478 1209
= 717 1089
imp 1211 89
all 1212
= 998 1089
imp 1214 89
all 1215
* 127 127
* 717 1089
= 1217 1218
imp 1219 1178
imp 1216 1220
v n7
= 1222 1089
imp 1223 89
all 1224
* 998 1089
= 377 1226
imp 1227 1114
imp 1225 1228
all 1229
spec 1129 142 1184
spec 1230 17 1231
spec 1221 5 1232
mp 1213 1233 1184
* 717 478
+ 1235 1
= 1236 1217
imp 1237 89
all 1238
imp 1239 89
+ 1217 1
= 1241 1235
imp 1242 89
all 1243
imp 1244 89
* 142 142
+ 1246 1
= 1247 5
imp 1248 89
all 1249
imp 1250 89
= 8 1246
imp 1252 89
all 1253
imp 1254 89
= 1217 1
imp 1255 1256
imp 1251 1257
spec 229 478 1184
spec 1258 1209 1259
= 1134 1235
imp 1261 89
all 1262
imp 1263 89
= 1241 1133
imp 1265 89
all 1266
imp 1267 89
= 1247 1145
imp 1269 89
all 1270
imp 1271 89
= 1159 5
imp 1273 89
all 1274
imp 1275 89
imp 1276 1251
imp 1272 1277
* 717 717
+ 1279 1
= 1280 17
imp 1281 89
all 1282
imp 1283 89
= 1280 5
imp 1285 89
all 1286
imp 1287 89
imp 123 1288
imp 1284 1289
all 1290
* 51 17
* 1292 17
spec 140 478 1184
spec 1291 1293 1294
spec 1278 1209 1295
= 478 1293
imp 1256 1251
spec 125 478 1184
spec 1298 1293 1299
= 1 1133
* 1 127
= 1133 1302
spec 56 17 1184
refl 1293
law 1305
subst 1303 1292 17 1304 1306
subst 1301 1293 478 1307 1306
mp 1297 1300 1308
mp 1268 1296 1309
= 1165 1235
imp 1311 89
all 1312
imp 1313 89
* 998 127
* 1315 127
= 1159 1316
imp 1317 89
all 1318
imp 1319 89
+ 1316 1
= 1321 5
imp 1322 89
all 1323
imp 1324 89
imp 1325 1276
imp 1320 1326
* 51 717
* 1328 717
+ 1329 1
= 1330 17
imp 1331 89
all 1332
imp 1333 89
= 1330 5
imp 1335 89
all 1336
imp 1337 89
imp 123 1338
imp 1334 1339
all 1340
* 751 5
spec 140 1293 1184
spec 1341 1342 1343
spec 1327 1209 1344
mp 984 1184 1184
mp 1140 1345 1346
= 1342 1209
= 1136 1
imp 1349 1325
spec 125 1342 1184
spec 1350 1209 1351
* 5 142
* 5 1353
= 1 1235
= 1235 1
* 5 751
* 17 1135
= 1358 70
* 1 717
= 720 1360
spec 66 142 1184
spec 1361 5 1362
refl 1357
law 1364
subst 1359 751 1353 1363 1365
* 1353 5
* 1012 1
* 17 720
= 1368 1369
* 163 1
* 127 59
= 1371 1372
all 1373
spec 86 5 1184
spec 1374 142 1375
spec 1370 5 1376
* 1 17
= 1136 1378
refl 1342
law 1380
subst 1379 751 1353 1363 1381
= 1 1136
* 1135 1
* 717 70
= 1384 1385
* 998 5
* 1387 1
* 998 59
= 1388 1389
all 1390
spec 86 142 1184
spec 1391 5 1392
spec 1386 5 1393
subst 1383 1342 1209 1394 1381
subst 1356 1342 1367 1382 1395
subst 1356 1367 1357 1377 1396
subst 1356 1357 1354 1366 1397
refl 1209
law 1399
subst 1355 1209 1354 1398 1400
* 1012 17
= 1402 1
subst 1403 1357 1354 1366 1377
subst 1349 1367 1354 1404 1382
subst 1349 1354 1209 1401 1405
mp 1348 1352 1406
mp 1314 1347 1407
mp 1264 1310 1408
mp 1245 1184 1409
intro 1410
* 998 1217
= 386 1412
imp 1413 89
all 1414
imp 1415 89
refl 17
law 1417
subst 624 17 0 1184 1418
= 8 1412
imp 1420 89
all 1421
imp 1422 89
= 1 356
mul0 0
law 1425
refl 356
law 1427
subst 1424 356 0 1426 1428
spec 112 1209 1184
subst 1423 0 356 1429 1430
subst 1416 0 17 1419 1431
mp 1245 1184 1432
intro 1433
mp 984 1411 1434
intro 1435
dne 1436
mp 1245 1260 1437
= 1165 1217
imp 1439 89
all 1440
imp 1441 89
= 1236 1136
imp 1443 89
all 1444
imp 1445 89
+ 1412 1
= 1447 1316
imp 1448 89
all 1449
imp 1450 89
= 1447 5
imp 1452 89
all 1453
imp 1454 89
imp 1325 1455
imp 1451 1456
* 1222 1246
+ 1458 1
= 1459 17
imp 1460 89
all 1461
imp 1462 89
= 1459 5
imp 1464 89
all 1465
imp 1466 89
imp 123 1467
imp 1463 1468
all 1469
spec 140 1209 1184
spec 1470 1342 1471
spec 1457 478 1472
= 1209 1342
imp 1356 1455
spec 125 1209 1184
spec 1475 1342 1476
subst 1383 1342 1354 1405 1381
subst 1356 1354 1342 1478 1398
mp 1474 1477 1479
mp 1446 1473 1480
= 1134 1217
imp 1482 89
all 1483
imp 1484 89
= 1321 1145
imp 1486 89
all 1487
imp 1488 89
imp 1276 1325
imp 1489 1490
* 1222 142
* 1492 142
+ 1493 1
= 1494 17
imp 1495 89
all 1496
imp 1497 89
= 1494 5
imp 1499 89
all 1500
imp 1501 89
imp 123 1502
imp 1498 1503
all 1504
spec 140 1342 1184
spec 1505 1293 1506
spec 1491 478 1507
mp 310 1184 1184
mp 1169 1508 1509
= 1293 478
= 1133 1
imp 1512 1276
spec 125 1293 1184
spec 1513 478 1514
mp 1511 1515 1307
mp 1485 1510 1516
mp 1442 1481 1517
mp 1240 1184 1518
intro 1519
* 998 377
+ 1521 1
= 1522 1246
imp 1523 89
all 1524
imp 1525 89
refl 5
law 1527
subst 523 5 0 1184 1528
* 142 356
* 717 356
= 1 1531
= 1531 1
* 142 0
mul0 142
law 1535
= 1531 720
refl 1530
law 1538
subst 1537 356 0 1426 1539
subst 1533 1534 0 1536 1540
subst 1532 1530 0 1541 1539
spec 112 478 1184
subst 1255 0 1530 1542 1543
subst 1526 0 5 1529 1544
mp 1240 1184 1545
intro 1546
mp 310 1520 1547
intro 1548
dne 1549
mp 1240 1438 1550
mp 1210 1234 1551
mp 1180 1208 1552
intro 1553
mp 206 1184 1184
intro 1555
intro 1556
mp 1177 1184 1557
intro 1558
dne 1559
mp 206 1554 1560
intro 1561
intro 1185
intro 1563
mp 1177 1184 1564
intro 1565
dne 1566
mp 925 1562 1567
intro 1568
* 142 1089
= 1217 1570
= 1246 1218
= 142 0
imp 1573 207
imp 1574 89
imp 1572 1575
imp 1216 1576
spec 1230 127 1231
spec 1577 1 1578
mp 1213 1579 1184
* 717 377
+ 1581 1
= 1582 1246
imp 1583 89
all 1584
imp 1585 89
= 1247 1581
imp 1587 89
all 1588
imp 1589 89
= 8 1279
imp 1591 89
all 1592
imp 1593 89
= 1246 1
imp 1594 1595
imp 1288 1596
spec 229 1217 1184
spec 1597 1570 1598
= 1159 1581
imp 1600 89
all 1601
imp 1602 89
= 1280 1329
imp 1604 89
all 1605
imp 1606 89
imp 1338 1288
imp 1607 1608
* 998 998
+ 1610 1
= 1611 17
imp 1612 89
all 1613
imp 1614 89
= 1611 5
imp 1616 89
all 1617
imp 1618 89
imp 123 1619
imp 1615 1620
all 1621
spec 140 1217 1184
spec 1622 1133 1623
spec 1609 1570 1624
= 1217 1133
imp 1595 1288
spec 125 1217 1184
spec 1627 1133 1628
= 1 1145
* 1 142
= 1145 1631
spec 56 127 1184
refl 1133
law 1634
subst 1632 1132 127 1633 1635
subst 1630 1133 1217 1636 1635
mp 1626 1629 1637
mp 1272 1625 1638
= 1143 1581
imp 1640 89
all 1641
imp 1642 89
* 998 17
* 1644 17
= 1330 1645
imp 1646 89
all 1647
imp 1648 89
+ 1645 1
= 1650 5
imp 1651 89
all 1652
imp 1653 89
imp 1654 1338
imp 1649 1655
* 51 998
* 1657 998
+ 1658 1
= 1659 17
imp 1660 89
all 1661
imp 1662 89
= 1659 5
imp 1664 89
all 1665
imp 1666 89
imp 123 1667
imp 1663 1668
all 1669
* 753 1
spec 140 1133 1184
spec 1670 1671 1672
spec 1656 1570 1673
mp 1157 1184 1184
mp 1163 1674 1675
= 1671 1570
= 1142 1
imp 1678 1654
spec 125 1671 1184
spec 1679 1570 1680
* 1 1631
= 1 1581
= 1581 1
* 1 753
* 5 718
= 1686 59
spec 1361 1 1362
refl 1685
law 1689
subst 1687 753 1631 1688 1690
* 1631 1
* 5 717
* 1693 1
* 5 720
= 1694 1695
spec 86 1 1184
spec 85 142 1697
spec 1696 1 1698
= 1142 64
refl 1671
law 1701
subst 1700 753 1631 1688 1702
= 1 1142
* 718 1
* 717 59
= 1705 1706
spec 1391 1 1392
spec 1707 1 1708
subst 1704 1671 1570 1709 1702
subst 1684 1671 1692 1703 1710
subst 1684 1692 1685 1699 1711
subst 1684 1685 1682 1691 1712
refl 1570
law 1714
subst 1683 1570 1682 1713 1715
* 1693 5
= 1717 1
subst 1718 1685 1682 1691 1699
subst 1678 1692 1682 1719 1703
subst 1678 1682 1570 1716 1720
mp 1677 1681 1721
mp 1643 1676 1722
mp 1603 1639 1723
mp 1590 1184 1724
intro 1725
* 998 478
= 386 1727
imp 1728 89
all 1729
imp 1730 89
= 1 142
refl 127
law 1733
subst 1732 127 0 1184 1734
= 8 1727
imp 1736 89
all 1737
imp 1738 89
spec 112 1570 1184
subst 1739 0 356 1429 1740
subst 1731 0 127 1735 1741
mp 1590 1184 1742
intro 1743
mp 1157 1726 1744
intro 1745
dne 1746
mp 1590 1599 1747
= 1143 1246
imp 1749 89
all 1750
imp 1751 89
= 1582 1142
imp 1753 89
all 1754
imp 1755 89
+ 1727 1
= 1757 1645
imp 1758 89
all 1759
imp 1760 89
= 1757 5
imp 1762 89
all 1763
imp 1764 89
imp 1654 1765
imp 1761 1766
* 1222 1217
+ 1768 1
= 1769 17
imp 1770 89
all 1771
imp 1772 89
= 1769 5
imp 1774 89
all 1775
imp 1776 89
imp 123 1777
imp 1773 1778
all 1779
spec 140 1570 1184
spec 1780 1671 1781
spec 1767 1217 1782
= 1570 1671
imp 1684 1765
spec 125 1570 1184
spec 1785 1671 1786
subst 1704 1671 1682 1720 1702
subst 1684 1682 1671 1788 1713
mp 1784 1787 1789
mp 1756 1783 1790
= 1159 1246
imp 1792 89
all 1793
imp 1794 89
= 1650 1329
imp 1796 89
all 1797
imp 1798 89
imp 1338 1654
imp 1799 1800
* 1222 127
* 1802 127
+ 1803 1
= 1804 17
imp 1805 89
all 1806
imp 1807 89
= 1804 5
imp 1809 89
all 1810
imp 1811 89
imp 123 1812
imp 1808 1813
all 1814
spec 140 1671 1184
spec 1815 1133 1816
spec 1801 1217 1817
mp 207 1184 1184
mp 1149 1818 1819
= 1133 1217
= 1145 1
imp 1822 1338
spec 125 1133 1184
spec 1823 1217 1824
mp 1821 1825 1636
mp 1795 1820 1826
mp 1752 1791 1827
mp 1586 1184 1828
intro 1829
= 1522 1279
imp 1831 89
all 1832
imp 1833 89
refl 1
law 1835
subst 278 1 0 1184 1836
spec 112 1217 1184
subst 1594 0 1530 1542 1838
subst 1834 0 1 1837 1839
mp 1586 1184 1840
intro 1841
mp 207 1830 1842
intro 1843
dne 1844
mp 1586 1748 1845
mp 1571 1580 1846
mp 1178 1569 1847
intro 1848
mp 1170 1184 1184
intro 1850
intro 1851
mp 1172 1184 1852
intro 1853
dne 1854
mp 1170 1849 1855
intro 1856
mp 1164 1184 1184
intro 1858
intro 1859
mp 1172 1184 1860
intro 1861
dne 1862
mp 1164 1857 1863
intro 1864
mp 1173 1184 1184
intro 1866
intro 1867
mp 1175 1184 1868
intro 1869
dne 1870
mp 1173 1865 1871
intro 1872
mp 1158 1184 1184
intro 1874
intro 1875
mp 1175 1184 1876
intro 1877
dne 1878
mp 1158 1873 1879
intro 1880
mp 1176 1881 1184
intro 1882
mp 1150 1184 1184
intro 1884
intro 1885
mp 1152 1184 1886
intro 1887
dne 1888
mp 1150 1883 1889
intro 1890
mp 1141 1184 1184
intro 1892
intro 1893
mp 1152 1184 1894
intro 1895
dne 1896
mp 1141 1891 1897
intro 1898
mp 1153 1184 1184
intro 1900
intro 1901
mp 1155 1184 1902
intro 1903
dne 1904
mp 1153 1899 1905
intro 1906
mp 1131 1184 1184
intro 1908
intro 1909
mp 1155 1184 1910
intro 1911
dne 1912
mp 1131 1907 1913
intro 1914
mp 1156 1915 1184
intro 1916
intro 1917
intro 1918
gen 1919
gen 1920
gen 1921
gen 1922
gen 1923
intro 1924
* 0 1089
+ 377 1926
= 1927 1109
+ 0 1089
= 127 1929
imp 1930 89
all 1931
* 17 0
= 1933 0
* 127 0
= 1935 0
= 142 1929
imp 1937 89
all 1938
+ 478 1926
= 1940 1111
imp 623 207
imp 1942 89
imp 1941 1943
imp 1939 1944
imp 1936 1945
= 1534 0
= 717 1929
imp 1948 89
all 1949
= 1927 1570
imp 1951 1114
imp 1950 1952
imp 1947 1953
all 1954
= 1135 0
= 998 1105
imp 1957 89
all 1958
= 1110 1218
imp 1960 1114
imp 1959 1961
imp 1956 1962
all 1963
all 1964
spec 1120 17 1184
spec 1965 0 1966
spec 1955 5 1967
spec 1946 1 1968
mul0 17
law 1970
mp 1934 1969 1971
= 142 1089
imp 1973 89
spec 1974 1 1184
= 142 1
spec 3 1089 1184
subst 1976 1929 1089 1977 1184
mp 1122 1975 1978
intro 1979
gen 1980
mp 1932 1972 1981
* 0 377
+ 478 1983
= 1984 1
+ 377 0
add0 377
law 1987
= 1984 479
spec 49 1089 1184
refl 1927
law 1991
subst 1989 1926 0 1990 1992
subst 1985 1986 377 1988 1993
subst 1985 377 1109 1184 1994
mp 1928 1982 1995
intro 1996
intro 1997
gen 1998
gen 1999
gen 2000
mp 1130 1925 2001
intro 2002
= 377 1111
* 377 1
= 2005 478
imp 2006 89
all 2007
imp 2008 89
spec 1102 1 1184
spec 1101 5 2010
* 1089 127
= 2012 377
spec 2007 127 1184
* 377 142
= 2015 1
= 1 478
refl 377
law 2018
subst 2017 377 1111 1184 2019
* 1 1302
= 1 1209
= 1209 1
* 1 342
= 1357 59
= 753 1631
spec 66 127 1184
spec 2026 1 2027
refl 2024
law 2029
subst 2025 342 1302 2028 2030
* 1302 1
* 1353 1
* 5 753
= 2033 2034
spec 85 127 1697
spec 2035 1 2036
* 342 1
= 1342 64
refl 2038
law 2040
subst 2039 342 1302 2028 2041
= 1 1342
* 751 1
* 142 59
= 2044 2045
all 1707
spec 86 127 1184
spec 2047 1 2048
spec 2046 1 2049
subst 2043 2038 1111 2050 2041
subst 2023 2038 2032 2042 2051
subst 2023 2032 2024 2037 2052
subst 2023 2024 2021 2031 2053
refl 1111
law 2055
subst 2022 1111 2021 2054 2056
* 5 59
= 2005 2058
spec 85 1 1697
spec 2059 127 2060
subst 2016 2021 1111 2057 2061
subst 2016 1111 377 2020 2062
mp 2013 2014 2063
intro 2064
mp 2009 2011 2065
+ 142 1089
= 717 2067
imp 2068 89
spec 2069 1 1184
= 717 1
+ 1 377
= 377 2072
+ 0 377
= 1 2074
refl 1929
law 2076
subst 2075 1929 1089 1977 2077
subst 2073 0 127 1735 2078
subst 2071 1089 1105 2079 1184
mp 1106 2070 2080
intro 2081
dne 2082
intro 2083
= 478 208
imp 2085 89
all 2086
= 377 0
imp 2088 89
spec 213 377 1184
spec 1092 5 1184
mp 310 2091 1184
mp 2089 2090 2092
= 717 377
* 717 208
* 377 208
= 2095 2096
* 998 208
* 478 208
= 2098 2099
= 998 478
imp 2100 2101
* 1222 208
= 2103 236
= 1222 5
imp 2104 2105
all 2106
spec 244 717 1184
spec 2107 377 2108
spec 2102 1 2109
* 998 1
= 2111 1096
= 1412 1
* 377 478
* 69 69
* 820 820
= 2116 1
* 5 478
* 5 2118
* 478 1217
= 1 2120
* 17 70
= 1096 2122
spec 1374 5 1375
spec 2123 478 2124
refl 2114
law 2126
subst 2121 2114 2119 2125 2127
* 5 17
* 2129 2129
* 1022 1022
= 2131 1
* 17 2129
* 5 2133
* 127 1022
* 17 2135
= 2136 70
= 2135 1
* 2129 17
* 1022 1
* 17 342
= 2140 2141
spec 1374 17 1375
spec 2142 17 2143
* 69 17
* 820 127
= 2146 1302
= 342 1302
spec 66 17 1184
spec 2148 5 2149
refl 2145
law 2151
subst 2147 69 2129 2150 2152
= 1 2146
* 127 70
= 975 2155
all 2046
spec 86 17 1184
spec 2157 5 2158
spec 2156 17 2159
subst 2154 2145 2133 2160 2152
subst 2138 2145 2139 2153 2161
subst 2138 2139 2118 2144 2162
refl 2134
law 2164
subst 2137 2133 2118 2163 2165
spec 2142 2129 2143
subst 2132 2134 2119 2166 2167
* 2129 69
* 1022 820
= 2170 2140
refl 2169
law 2172
subst 2171 69 2129 2150 2173
* 1 820
= 2116 2175
refl 2115
law 2177
subst 2176 69 2129 2150 2178
subst 2117 2169 2130 2174 2179
subst 2117 2130 2119 2168 2180
subst 2117 2119 2114 2128 2181
= 1089 2116
= 1 820
refl 69
law 2185
subst 2184 69 127 1184 2186
subst 1732 127 69 2187 1734
subst 2183 69 127 2188 2178
subst 1595 2115 2114 2182 2189
= 1 1246
refl 1217
law 2192
subst 2191 1217 1235 1184 2193
subst 2113 1217 2114 2190 2194
subst 2112 478 208 1184 2195
mp 2097 2110 2196
mp 2094 1184 2197
intro 2198
gen 2199
mp 2087 2093 2200
intro 2201
dne 2202
mp 1973 2084 2203
mp 1180 1184 2204
intro 2205
gen 2206
mp 274 2066 2207
intro 2208
dne 2209
intro 2210
= 478 1
* 1 377
+ 478 2213
= 478 2214
= 1 1984
subst 2216 1927 377 1994 1992
subst 2215 0 17 1419 2217
subst 2212 1110 1111 1184 2218
mp 2004 2211 2219
intro 2220
= 0 820
= 246 872
imp 2223 89
all 2224
imp 2225 89
= 0 1
imp 2227 89
imp 254 2228
spec 204 0 1184
spec 2229 820 2230
= 246 717
imp 2232 89
all 2233
imp 2234 89
= 246 718
imp 2236 89
all 2237
imp 2238 89
imp 254 2239
imp 2235 2240
spec 261 127 1184
spec 2241 17 2242
= 0 127
imp 2244 89
= 2 142
imp 2246 89
all 2247
imp 2248 89
imp 2228 254
imp 112 2250
spec 225 0 1184
spec 2251 127 2252
spec 112 127 1184
mp 2249 2253 2254
refl 0
law 2256
subst 206 0 127 1184 2257
mp 925 1184 2258
intro 2259
mp 2245 2255 2260
mp 931 2243 2261
= 0 17
imp 2263 89
= 2 127
imp 2265 89
all 2266
imp 2267 89
spec 2251 17 2252
spec 112 17 1184
mp 2268 2269 2270
subst 206 0 17 1184 2257
mp 623 1184 2272
intro 2273
mp 2264 2271 2274
mp 629 2262 2275
mp 2226 2231 2276
= 1 872
refl 820
law 2279
subst 2278 820 0 1184 2280
mp 2222 2277 2281
intro 2282
dne 2283
mp 623 2221 2284
mp 1114 1184 2285
intro 2286
= 1110 0
= 1109 0
+ 17 356
= 127 2290
spec 1107 0 1184
+ 1 356
= 0 2293
+ 0 356
= 1 2295
= 2295 1
+ 0 0
add0 0
law 2299
= 2295 2
refl 2295
law 2302
subst 2301 356 0 1426 2303
subst 2297 2298 0 2300 2304
subst 2296 2295 0 2305 2303
subst 2294 0 17 1419 2306
subst 1976 0 2290 2307 1184
mp 2291 2292 2308
intro 2309
dne 2310
intro 2311
= 0 1109
* 127 377
= 246 2314
imp 2315 89
all 2316
imp 2317 89
spec 2229 1109 2230
= 246 377
imp 2320 89
all 2321
imp 2322 89
= 246 751
imp 2324 89
all 2325
imp 2326 89
imp 254 2327
imp 931 2328
spec 261 17 1184
spec 2329 1089 2330
mp 629 2331 2275
spec 261 1 1184
spec 260 1 2333
spec 2251 1 2252
spec 112 1 1184
mp 112 2335 2336
subst 206 0 1 1184 2257
mp 206 1184 2338
intro 2339
mp 2228 2337 2340
mp 254 2334 2341
mp 254 2342 2341
mp 2323 2332 2343
mp 2318 2319 2344
= 1 2314
refl 1109
law 2347
subst 2346 1109 0 1184 2348
mp 2313 2345 2349
intro 2350
dne 2351
mp 623 2312 2352
intro 2353
= 2 2314
imp 2355 89
all 2356
imp 2357 89
+ 2314 1
= 2359 0
imp 2360 89
all 2361
imp 2362 89
* 142 478
+ 2364 1
= 2365 5
imp 2366 89
all 2367
imp 2368 89
= 8 2364
imp 2370 89
all 2371
imp 2372 89
= 2314 1
imp 2373 2374
imp 2369 2375
spec 229 1109 1184
spec 2376 0 2377
+ 478 2314
+ 2379 1
= 2380 0
imp 2381 89
all 2382
imp 2383 89
= 2359 2379
imp 2385 89
all 2386
imp 2387 89
+ 1217 2364
= 2365 2389
imp 2390 89
all 2391
imp 2392 89
+ 2389 1
= 2394 5
imp 2395 89
all 2396
imp 2397 89
imp 2398 2369
imp 2393 2399
* 717 1217
+ 2401 1
= 2402 17
imp 2403 89
all 2404
imp 2405 89
= 2402 5
imp 2407 89
all 2408
imp 2409 89
imp 123 2410
imp 2406 2411
all 2412
spec 140 1109 1184
spec 2413 1110 2414
spec 2400 0 2415
+ 1109 377
= 2417 1110
spec 2386 377 1184
+ 2314 478
= 2420 1
* 1 1378
+ 2422 377
= 1 2379
= 2379 1
+ 377 2422
+ 1 478
= 479 2427
spec 15 377 1184
spec 2428 2422 2429
= 2379 479
* 1 70
* 5 163
= 2433 59
spec 2148 1 2149
refl 2432
law 2436
subst 2434 70 1378 2435 2437
* 1378 1
* 5 127
* 2440 1
* 5 342
= 2441 2442
spec 85 17 1697
spec 2443 1 2444
* 70 1
* 163 5
= 2447 64
refl 2446
law 2449
subst 2448 70 1378 2435 2450
= 1 2447
spec 2157 1 2158
spec 1373 1 2453
subst 2452 2446 1109 2454 2450
subst 2374 2446 2439 2451 2455
subst 2374 2439 2432 2445 2456
subst 2374 2432 2422 2438 2457
refl 1110
law 2459
subst 2431 1109 2422 2458 2460
subst 2425 2426 2423 2430 2461
subst 2424 1110 2423 2462 2460
= 2420 2427
refl 2417
law 2465
subst 2464 1109 2422 2458 2466
subst 2421 2423 1110 2463 2467
mp 2418 2419 2468
intro 2469
mp 2388 2416 2470
imp 2425 2398
spec 125 1110 1184
spec 2472 0 2473
mp 2288 2474 1184
mp 2384 2471 2475
mp 2363 2378 2476
spec 112 1109 1184
mp 2358 2477 2478
mp 2289 2354 2479
intro 2480
= 2213 0
subst 2482 0 127 1735 1990
subst 2425 1111 0 2483 1184
mp 2288 2481 2484
mp 1114 1184 2485
intro 2486
mp 1157 2287 2487
intro 2488
dne 2489
mp 1114 1184 2490
intro 2491
spec 1094 5 1184
= 1570 0
= 1530 1
mul0 127
law 2496
= 1530 753
* 127 356
refl 2499
law 2500
subst 2498 356 0 1426 2501
subst 2495 1935 0 2497 2502
subst 2494 0 1 1837 2503
subst 2425 1111 0 2504 1184
+ 478 1111
= 478 2506
+ 478 2499
= 1 2508
* 17 356
+ 377 2510
= 2508 1
= 2508 479
= 2499 1
= 2499 342
refl 2510
law 2516
subst 2515 356 0 1426 2517
subst 2514 1933 0 1971 2518
refl 2511
law 2520
subst 2513 2510 0 2519 2521
subst 2512 1986 377 1988 2522
subst 2509 2511 377 2523 2521
subst 2507 0 1 1837 2524
subst 2212 1110 0 2505 2525
mp 2088 2493 2526
mp 309 1184 2527
mp 206 2528 1184
intro 2529
mp 1114 1184 2530
intro 2531
mp 207 2492 2532
intro 2533
dne 2534
intro 2535
intro 2536
intro 2537
gen 2538
gen 2539
gen 2540
gen 2541
mp 1121 2003 2542
intro 2543
imp 329 1102
all 2545
all 2546
= 7 6
imp 2548 89
all 2549
imp 2550 89
= 7 183
imp 2552 89
all 2553
imp 2554 89
imp 2555 1102
spec 2546 208 1184
spec 2556 1 2557
spec 107 208 1184
mp 2551 2558 2559
gen 2560
intro 2561
all 2556
imp 2546 2563
all 2564
= 7 0
imp 2566 89
all 2567
imp 2568 89
imp 2569 1102
all 2570
ind 2546
spec 196 1 1184
= 184 0
imp 2574 89
all 2575
imp 2576 89
imp 112 201
imp 2577 2578
= 488 17
imp 2580 89
all 2581
imp 2582 89
= 488 5
imp 2584 89
all 2585
imp 2586 89
imp 123 2587
imp 2583 2588
all 2589
spec 140 208 1184
spec 2590 0 2591
spec 2579 1 2592
mp 2569 2593 1184
mp 112 2594 2336
mp 195 2573 2595
intro 2596
dne 2597
intro 2598
gen 2599
mp 2571 2572 2600
imp 284 519
imp 2602 89
imp 2603 89
all 2604
spec 555 5 1184
mp 431 2606 1184
= 70 127
imp 2608 89
all 2609
imp 2610 89
= 720 142
imp 2612 89
all 2613
imp 2614 89
= 2111 5
imp 2616 89
all 2617
imp 2618 89
= 59 161
imp 2620 89
all 2621
imp 2622 89
* 872 1
= 2624 751
imp 2625 89
all 2626
imp 2627 89
imp 350 2628
= 1384 718
imp 2630 89
all 2631
imp 2632 89
imp 308 2633
all 2634
spec 982 17 1184
spec 2635 5 2636
spec 2629 1 2637
* 1217 1
= 2639 377
imp 2640 89
all 2641
imp 2642 89
imp 2643 350
= 184 717
imp 2645 89
all 2646
imp 2647 89
= 7 998
imp 2649 89
all 2650
imp 2651 89
imp 2652 1102
spec 2653 5 1184
= 7 872
imp 2655 89
all 2656
imp 2657 89
* 51 5
spec 56 5 1184
= 25 17
imp 2661 89
all 2662
imp 2663 89
= 267 127
imp 2665 89
all 2666
imp 2667 89
= 267 142
imp 2669 89
all 2670
imp 2671 89
s 1132
+ 2673 1
= 2674 751
imp 2675 89
all 2676
imp 2677 89
imp 136 2678
imp 629 2679
imp 2672 2680
= 267 717
imp 2682 89
all 2683
imp 2684 89
s 1292
+ 2686 1
= 2687 718
imp 2688 89
all 2689
imp 2690 89
imp 123 2691
imp 250 2692
imp 2685 2693
all 2694
= 2687 163
imp 2696 89
all 2697
imp 2698 89
imp 123 2699
imp 250 2700
imp 2668 2701
all 2702
all 2703
spec 463 51 1184
spec 2704 17 2705
spec 2695 5 2706
spec 2681 5 2707
imp 277 624
imp 668 2709
all 2710
imp 2711 89
imp 2668 2712
mp 2668 1184 1184
intro 2714
intro 2715
mp 2713 1184 2716
intro 2717
dne 2718
mp 2668 2708 2719
= 0 5
imp 2721 89
= 2 17
imp 2723 89
all 2724
imp 2725 89
spec 2251 5 2252
spec 112 5 1184
mp 2726 2727 2728
= 820 1
= 342 1935
refl 1933
law 2732
subst 2731 0 5 1529 2733
subst 2730 1933 0 1971 2734
subst 2184 69 142 1184 2186
subst 2071 69 0 2735 2736
mp 1573 1184 2737
intro 2738
subst 206 0 5 1184 2257
mp 309 2739 2740
intro 2741
mp 2722 2729 2742
mp 250 2720 2743
spec 107 5 1184
mp 2664 2744 2745
subst 2658 2659 5 2660 2746
subst 2587 69 142 1184 2747
mp 2648 2654 2748
spec 2644 1 2749
* 1217 478
* 2751 1
* 1217 377
= 2752 2753
imp 2754 89
all 2755
imp 2756 89
= 478 0
imp 2758 89
= 1217 0
imp 2760 89
* 1246 1217
* 2762 1
* 1246 5
= 2763 2764
imp 2765 89
all 2766
imp 2767 89
= 2639 5
imp 2769 89
all 2770
imp 2771 89
imp 2768 2772
imp 2761 2773
= 1246 0
imp 2775 89
* 1279 17
* 2777 1
* 1279 5
= 2778 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 308
imp 2776 2784
all 2785
spec 988 478 1184
spec 2786 377 2787
spec 2774 1089 2788
spec 1092 17 1184
spec 2229 17 2230
= 246 51
imp 2792 89
all 2793
imp 2794 89
imp 254 254
imp 2795 2796
imp 123 254
imp 250 2798
all 2799
spec 140 51 1184
spec 2800 51 2801
spec 2797 17 2802
+ 51 0
= 2804 51
spec 2793 0 1184
add0 51
law 2807
mp 2805 2806 2808
intro 2809
mp 2795 2803 2810
= 246 266
imp 2812 89
all 2813
imp 2814 89
imp 271 254
imp 2815 2816
spec 2800 266 2801
spec 2817 17 2818
spec 117 51 1184
mp 2815 2819 2820
mp 2668 2821 2719
mp 629 2811 2822
mp 629 2791 2823
mp 2263 2824 1419
intro 2825
mp 984 2790 2826
mp 2759 2789 2827
= 2763 5
imp 2829 89
all 2830
imp 2831 89
* 478 1089
* 70 70
* 163 163
= 2835 1
* 1 478
* 1 2837
= 1 2753
= 2753 1
* 17 2422
* 5 2440
* 127 2842
= 2843 1
* 17 1378
* 1 2845
* 127 2440
* 5 2847
= 2848 59
= 2847 1
* 1378 17
spec 2443 17 2444
* 70 17
* 163 127
= 2854 1302
refl 2853
law 2856
subst 2855 70 1378 2435 2857
= 1 2854
spec 1373 17 2453
subst 2859 2853 2845 2860 2857
subst 2850 2853 2851 2858 2861
subst 2850 2851 2837 2852 2862
refl 2846
law 2864
subst 2849 2845 2837 2863 2865
* 1378 1378
spec 2443 1378 2444
* 70 1378
* 163 2440
* 1 2440
= 2870 2871
refl 2869
law 2873
subst 2872 70 1378 2435 2874
= 1 2870
spec 1373 1378 2453
subst 2876 2869 2841 2877 2874
subst 2844 2869 2867 2875 2878
subst 2844 2867 2846 2868 2879
subst 2844 2846 2838 2866 2880
* 17 1109
* 127 2314
= 2883 342
refl 2882
law 2885
subst 2884 1109 2422 2458 2886
* 127 342
= 2639 2888
spec 2157 17 2158
spec 2889 1089 2890
subst 2840 2882 2841 2887 2891
subst 2840 2841 2838 2881 2892
refl 2833
law 2894
subst 2839 2833 2838 2893 2895
* 2440 2440
= 2897 1
subst 2898 2846 2838 2866 2868
* 1378 70
* 2440 163
= 2901 2441
refl 2900
law 2903
subst 2902 70 1378 2435 2904
* 1 163
= 2835 2906
refl 2834
law 2908
subst 2907 70 1378 2435 2909
subst 2836 2900 2867 2905 2910
subst 2836 2867 2838 2899 2911
subst 2836 2838 2833 2896 2912
= 1089 2835
= 1 163
refl 70
law 2916
subst 2915 70 127 1184 2917
subst 1732 127 70 2918 1734
subst 2914 70 127 2919 2909
subst 1595 2834 2833 2913 2920
= 59 1279
imp 2922 89
all 2923
imp 2924 89
* 478 377
= 1279 1
= 1 2751
= 2751 1
* 5 2129
* 17 2930
* 17 1022
* 127 2932
= 2933 1
* 69 2129
* 820 1022
* 1 1022
= 2936 2937
refl 2935
law 2939
subst 2938 69 2129 2150 2940
= 1 2936
spec 2156 2129 2159
subst 2942 2935 2931 2943 2940
subst 2934 2935 2130 2941 2944
subst 2934 2130 2134 2167 2945
subst 2934 2134 2119 2166 2946
* 17 377
* 17 2948
* 127 478
* 127 2950
= 2951 342
= 2950 1
* 5 69
* 17 820
= 2955 70
refl 2954
law 2957
subst 2956 69 2129 2150 2958
* 2129 5
spec 2142 5 2143
* 69 5
* 820 17
= 2963 1378
refl 2962
law 2965
subst 2964 69 2129 2150 2966
= 1 2963
spec 2156 5 2159
subst 2968 2962 2948 2969 2966
subst 2953 2962 2960 2967 2970
subst 2953 2960 2954 2961 2971
subst 2953 2954 2930 2959 2972
refl 2949
law 2974
subst 2952 2948 2930 2973 2975
spec 2889 377 2890
subst 2929 2949 2931 2976 2977
subst 2929 2931 2119 2947 2978
refl 2926
law 2980
subst 2928 2926 2119 2979 2981
subst 2117 2119 2926 2982 2181
= 1 717
refl 142
law 2985
subst 2984 142 69 2736 2986
subst 2183 69 142 2987 2178
subst 2927 2115 2926 2983 2988
subst 2925 1246 2926 2989 1184
subst 2832 1217 2833 2921 2990
mp 2757 2828 2991
mp 1100 2750 2992
mp 308 2638 2993
subst 2623 69 142 1184 2994
subst 2619 70 127 1184 2995
mp 2615 1184 2996
intro 2997
gen 2998
mp 2610 1184 2999
intro 3000
dne 3001
intro 3002
= 70 1217
imp 3004 89
all 3005
imp 3006 89
imp 2611 89
imp 3007 2611
imp 2611 3007
imp 3010 89
imp 3009 3011
imp 518 1077
all 3013
imp 791 276
imp 275 3015
all 3016
= 59 1246
imp 3018 89
all 3019
imp 3020 89
imp 3021 668
imp 668 3021
imp 3023 89
imp 3022 3024
imp 3025 89
imp 3017 3026
imp 1002 276
imp 275 3028
all 3029
= 59 1135
imp 3031 89
all 3032
imp 3033 89
imp 3034 275
imp 275 3034
imp 3036 89
imp 3035 3037
imp 3038 89
imp 3030 3039
all 3040
spec 1087 17 1184
spec 3041 17 3042
spec 3027 5 3043
mp 2711 1184 1184
intro 3045
intro 3046
mp 2713 1184 3047
intro 3048
dne 3049
spec 2710 1 3050
mp 518 3051 1184
mp 277 3052 1184
subst 791 1 17 3053 1184
mp 997 1184 3054
intro 3055
dne 3056
intro 3057
intro 3058
gen 3059
mp 3014 3044 3060
mp 3009 1184 1184
intro 3062
intro 3063
mp 3012 3061 3064
intro 3065
dne 3066
mp 3007 3067 1184
mp 2611 1184 3068
intro 3069
mp 2611 1184 1184
intro 3071
mp 3008 3070 3072
intro 3073
dne 3074
intro 3075
* 1246 1
= 3077 1217
imp 3078 89
all 3079
imp 3080 89
= 70 1246
imp 3082 89
all 3083
imp 3084 89
= 342 1279
imp 3086 89
all 3087
imp 3088 89
* 1279 1
= 3090 5
imp 3091 89
all 3092
imp 3093 89
imp 3094 350
imp 3089 3095
= 753 17
imp 3097 89
all 3098
imp 3099 89
= 753 5
imp 3101 89
all 3102
imp 3103 89
imp 308 3104
imp 3100 3105
all 3106
spec 354 5 1184
spec 3107 1217 3108
spec 3096 478 3109
= 70 142
imp 3111 89
all 3112
imp 3113 89
= 342 718
imp 3115 89
all 3116
imp 3117 89
imp 993 3118
= 753 69
imp 3120 89
all 3121
imp 3122 89
imp 3100 3123
all 3124
spec 563 5 1184
spec 3125 127 3126
spec 3119 127 3127
mp 3114 3128 1184
mp 3085 3110 3129
mp 3081 3130 1184
mp 3007 3076 3131
mp 2611 3003 3132
mp 778 1184 3133
intro 3134
gen 3135
mp 517 1184 3136
intro 3137
dne 3138
intro 3139
mp 518 1184 1184
intro 3141
intro 3142
mp 2602 1184 3143
intro 3144
dne 3145
mp 518 3140 3146
intro 3147
mp 284 1184 1184
intro 3149
intro 3150
mp 2602 1184 3151
intro 3152
dne 3153
mp 284 3148 3154
intro 3155
mp 2603 3156 1184
mp 346 1184 3157
intro 3158
gen 3159
mp 2605 2607 3160
intro 3161
dne 3162
mp 308 1184 3163
intro 3164
subst 523 5 51 1184 1528
spec 97 1 1184
subst 275 51 5 3166 3167
mp 308 1184 3168
intro 3169
mp 431 3165 3170
intro 3171
dne 3172
mp 308 1184 3173
intro 3174
= 48 377
imp 3176 89
all 3177
imp 3178 89
* 5 0
= 3180 1
spec 306 0 1184
= 1933 1
spec 1094 1 1184
mp 1090 3184 1184
subst 278 1 0 3185 1836
mul0 5
law 3187
subst 3183 0 1 3186 3188
mp 3181 3182 3189
intro 3190
intro 3191
spec 303 1089 1184
mp 3179 3193 1184
mp 1090 3192 3194
intro 3195
= 59 478
imp 3197 89
all 3198
imp 3199 89
= 1089 356
subst 3201 0 5 1529 1428
subst 2212 356 0 1426 3202
subst 3200 377 0 3203 1184
mp 3179 3196 3204
mp 308 1184 3205
intro 3206
mp 310 3175 3207
intro 3208
dne 3209
intro 3210
gen 3211
intro 3212
imp 819 1102
spec 3214 1 1184
= 184 127
imp 3216 89
all 3217
imp 3218 89
imp 136 201
imp 3219 3220
spec 2590 5 2591
spec 3221 17 3222
mp 329 3223 1184
= 184 406
imp 3225 89
all 3226
imp 3227 89
= 488 6
imp 3229 89
all 3230
imp 3231 89
imp 3232 136
spec 264 5 1184
spec 3233 17 3234
mp 3228 3235 1184
mp 965 3224 3236
mp 608 3215 3237
intro 3238
gen 3239
mp 2546 3213 3240
intro 3241
gen 3242
intro 3243
gen 3244
mp 2565 2601 3245
mp 2547 2562 3246
mp 1103 2544 3247
intro 3248
spec 1092 1 1184
mp 207 3250 1184
mp 1090 3251 1184
intro 3252
dne 3253
mp 206 1184 3254
intro 3255
mp 207 3256 1556
intro 3257
dne 3258
intro 3259
gen 3260
mp 1095 3249 3261
intro 3262
= 0 1089
spec 2229 1089 2230
mp 2323 3265 2343
= 1 377
refl 1089
law 3268
subst 3267 1089 0 1184 3269
mp 3264 3266 3270
intro 3271
intro 3272
gen 3273
mp 1093 3263 3274
intro 3275
imp 1026 275
imp 275 1026
imp 3278 89
imp 3277 3279
* 127 142
= 59 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 518
imp 518 3285
imp 3287 89
imp 3286 3288
imp 3289 89
imp 3017 3290
imp 2623 668
imp 668 2623
imp 3293 89
imp 3292 3294
imp 3295 89
imp 1063 3296
all 3297
spec 1075 5 1184
spec 3298 17 3299
spec 3291 1 3300
mp 1079 3301 1184
mp 3277 1184 1184
intro 3303
intro 3304
mp 3280 3302 3305
intro 3306
dne 3307
subst 308 69 2129 2150 1184
mp 1026 3308 3309
intro 3310
mp 1080 1184 3311
subst 2184 69 2129 2150 2186
= 70 163
imp 3314 89
all 3315
imp 3316 89
imp 2611 3317
spec 563 1 1184
spec 562 5 3319
spec 3318 17 3320
mp 275 3321 1184
subst 308 2129 69 3313 3322
intro 3323
mp 1081 3312 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
mp 1088 3276 3330
intro 3331
* 17 51
spec 53 17 1184
= 59 163
imp 3335 89
all 3336
imp 3337 89
imp 518 1048
imp 275 3339
all 3340
imp 3341 89
imp 1044 3342
imp 3343 89
imp 3344 89
imp 97 3345
imp 3346 89
= 55 127
imp 3348 89
all 3349
imp 3350 89
imp 668 1048
imp 518 3352
all 3353
imp 3354 89
imp 3351 3355
imp 3356 89
imp 3357 89
imp 1044 3358
imp 3359 89
= 59 872
imp 3361 89
all 3362
imp 3363 89
* 142 51
= 59 3365
imp 3366 89
all 3367
imp 3368 89
imp 3364 3369
imp 2623 3370
imp 3360 3371
= 55 142
imp 3373 89
all 3374
imp 3375 89
imp 791 1048
imp 668 3377
all 3378
imp 3379 89
imp 3376 3380
imp 3381 89
imp 3382 89
imp 3351 3383
imp 3384 89
= 59 3333
imp 3386 89
all 3387
imp 3388 89
imp 1021 3389
imp 1026 3390
imp 3385 3391
all 3392
imp 1002 668
imp 791 3394
all 3395
imp 3396 89
imp 993 3397
imp 3398 89
imp 3399 89
imp 997 3400
imp 3401 89
imp 1016 1026
imp 1021 3403
imp 3402 3404
all 3405
all 3406
spec 1033 1 1184
spec 1032 5 3408
spec 3407 51 3409
spec 3393 17 3410
spec 3372 1 3411
spec 1059 1 1184
spec 1058 5 3413
mp 1063 3414 1184
mp 3347 3412 3415
= 1378 70
spec 3336 17 1184
subst 2915 70 1378 2435 2917
mp 3417 3418 3419
intro 3420
mp 3338 3416 3421
mp 1067 3422 1184
subst 308 3333 17 3334 3423
intro 3424
mp 1068 1184 3425
= 70 751
imp 3427 89
all 3428
imp 3429 89
imp 3114 3430
spec 562 17 3319
spec 3431 5 3432
mp 518 3433 1184
intro 3434
mp 1069 3426 3435
intro 3436
intro 3437
gen 3438
gen 3439
gen 3440
mp 1076 3332 3441
intro 3442
spec 97 5 1184
mp 1044 1184 3444
mp 97 1184 3167
spec 1036 1 1184
spec 1035 51 3447
imp 668 1061
spec 3449 1 1184
mp 518 3450 1184
mp 275 3451 1184
mp 276 3448 3452
intro 3453
intro 3454
gen 3455
mp 1051 3446 3456
intro 3457
mp 1054 3445 3458
intro 3459
intro 3460
gen 3461
gen 3462
mp 1060 3443 3463
intro 3464
spec 92 5 1184
subst 350 5 1 1184 3466
intro 3467
gen 3468
gen 3469
mp 1037 3465 3470
intro 3471
* 127 998
= 59 3473
imp 3474 89
all 3475
imp 3476 89
* 127 717
= 59 3478
imp 3479 89
all 3480
imp 3481 89
* 142 1222
= 59 3483
imp 3484 89
all 3485
imp 3486 89
* 142 998
= 59 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 275
imp 3487 3493
all 3494
imp 3495 89
imp 3482 3496
imp 3497 89
imp 3498 89
imp 3477 3499
imp 3500 89
imp 3501 89
all 3502
v n8
* 717 3504
= 59 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 669
all 3510
imp 3511 89
imp 275 3512
imp 3513 89
imp 3514 89
imp 3487 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
spec 973 1353 1184
spec 3520 2440 3521
= 70 3281
imp 3523 89
all 3524
imp 3525 89
= 342 3478
imp 3527 89
all 3528
imp 3529 89
= 342 3473
imp 3531 89
all 3532
imp 3533 89
mp 3498 1184 1184
intro 3535
intro 3536
mp 3500 1184 3537
intro 3538
dne 3539
mp 3495 1184 1184
intro 3541
intro 3542
mp 3497 3540 3543
intro 3544
dne 3545
spec 3494 17 3546
= 1012 1012
spec 3532 717 1184
refl 1012
law 3550
mp 3548 3549 3551
intro 3552
mp 3534 3547 3553
= 1017 1017
spec 3528 142 1184
refl 1017
law 3557
mp 3555 3556 3558
intro 3559
mp 3530 3554 3560
* 142 717
= 342 3562
imp 3563 89
all 3564
imp 3565 89
= 70 3562
imp 3567 89
all 3568
imp 3569 89
imp 350 3104
imp 778 3571
= 720 17
imp 3573 89
all 3574
imp 3575 89
= 720 5
imp 3577 89
all 3578
imp 3579 89
imp 308 3580
imp 3576 3581
all 3582
spec 354 17 1184
spec 3583 5 3584
spec 3572 3281 3585
= 342 3488
imp 3587 89
all 3588
imp 3589 89
= 342 3483
imp 3591 89
all 3592
imp 3593 89
* 717 1222
= 59 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 518
imp 3509 3600
= 70 3488
imp 3602 89
all 3603
imp 3604 89
all 3601
imp 3606 89
imp 3605 3607
= 70 3483
imp 3609 89
all 3610
imp 3611 89
imp 3608 89
imp 3613 89
imp 3612 3614
mp 3613 1184 1184
intro 3616
intro 3617
mp 3615 1184 3618
intro 3619
dne 3620
mp 3606 1184 1184
intro 3622
intro 3623
mp 3608 3621 3624
intro 3625
dne 3626
spec 3601 17 3627
mp 3594 3628 1184
mp 3590 3629 1184
mp 346 3586 3630
* 717 998
= 59 3632
imp 3633 89
all 3634
imp 3635 89
* 1644 1
= 3637 1387
imp 3638 89
all 3639
imp 3640 89
imp 308 3641
all 3642
spec 982 127 1184
spec 3643 1 3644
spec 2634 142 3645
= 59 1222
imp 3647 89
all 3648
imp 3649 89
= 59 3504
imp 3651 89
all 3652
imp 3653 89
imp 3650 1002
imp 3654 3655
= 720 998
imp 3657 89
all 3658
imp 3659 89
all 3656
imp 3661 89
imp 3660 3662
= 720 1222
imp 3664 89
all 3665
imp 3666 89
imp 3663 89
imp 3668 89
imp 3667 3669
mp 3668 1184 1184
intro 3671
intro 3672
mp 3670 1184 3673
intro 3674
dne 3675
mp 3661 1184 1184
intro 3677
intro 3678
mp 3663 3676 3679
intro 3680
dne 3681
spec 3656 1 3682
= 2044 3483
imp 3684 89
all 3685
imp 3686 89
imp 1573 89
imp 2633 308
imp 3688 3689
= 717 0
imp 3691 89
imp 3641 308
imp 3692 3693
all 3694
spec 988 127 1184
spec 3695 1 3696
spec 3690 998 3697
mp 1157 3698 1184
= 1 751
refl 342
law 3701
subst 3700 342 5 1184 3702
mp 3612 1184 1184
intro 3704
intro 3705
mp 3615 1184 3706
intro 3707
dne 3708
subst 3509 5 342 3703 3709
mp 3687 3699 3710
mp 3650 3683 3711
= 2044 3488
imp 3713 89
all 3714
imp 3715 89
spec 3690 717 3697
mp 1157 3717 1184
mp 3605 1184 1184
intro 3719
intro 3720
mp 3608 3621 3721
intro 3722
dne 3723
subst 3599 5 342 3703 3724
mp 3716 3718 3725
mp 1002 3712 3726
mp 791 3646 3727
subst 3636 342 5 1184 3728
mp 3570 3631 3729
mp 3566 1184 3730
intro 3731
gen 3732
mp 349 3561 3733
intro 3734
dne 3735
mp 3526 1184 3736
intro 3737
gen 3738
mp 3503 3522 3739
intro 3740
dne 3741
mp 1026 1184 3742
intro 3743
= 1 1022
= 1302 0
spec 49 17 1184
subst 3746 0 5 1529 3747
refl 2129
law 3749
subst 3745 2129 0 3748 3750
spec 102 1 1184
subst 308 0 2129 3751 3752
mp 1026 1184 3753
intro 3754
mp 310 3744 3755
intro 3756
dne 3757
intro 3758
intro 3759
intro 3760
gen 3761
gen 3762
gen 3763
gen 3764
gen 3765
mp 1034 3472 3766
intro 3767
spec 344 1 1184
= 142 208
imp 3770 89
all 3771
spec 213 127 1184
mp 1157 3773 1184
= 163 17
* 163 208
= 3776 235
* 161 208
* 127 208
= 3778 3779
= 161 127
imp 3780 3781
* 717 127
* 3783 208
= 3784 236
= 3783 5
imp 3785 3786
all 3787
spec 244 163 1184
spec 3788 17 3789
spec 3782 1 3790
* 161 1
= 3792 342
* 161 717
= 3794 1
* 872 5
* 717 142
* 3797 17
= 3798 1
spec 1361 17 1362
subst 3799 161 1017 3800 1184
* 5 3281
= 1 3798
* 3281 5
* 3562 17
= 3805 1
* 127 1353
* 142 1012
= 3808 1
* 2440 142
* 1017 1
* 17 753
= 3811 3812
spec 1374 127 1375
spec 3813 142 3814
* 163 142
= 3794 1360
spec 2026 5 2027
refl 3816
law 3819
subst 3817 163 2440 3818 3820
= 1 3794
* 142 70
= 3792 3823
spec 2047 5 2048
spec 3824 142 3825
subst 3822 3816 3807 3826 3820
subst 3809 3816 3810 3821 3827
subst 3809 3810 3802 3815 3828
* 127 751
* 142 1135
= 3831 753
refl 3830
law 3833
subst 3832 751 1353 1363 3834
* 3562 1
* 142 720
= 3836 3837
spec 2047 142 2048
spec 3838 5 3839
subst 3806 3830 3807 3835 3840
subst 3806 3807 3802 3829 3841
= 3798 1378
spec 1361 127 1362
refl 3796
law 3845
subst 3843 872 3281 3844 3846
subst 3799 3804 3802 3842 3847
subst 3803 3796 3802 3848 3846
subst 3795 3810 3802 3815 3821
subst 3795 3802 3796 3849 3850
subst 3795 3796 1017 3801 3851
subst 3793 142 208 1184 3852
mp 3777 3791 3853
mp 3775 1184 3854
intro 3855
gen 3856
mp 3772 3774 3857
intro 3858
dne 3859
mp 305 3769 3860
intro 3861
mp 346 1184 3862
intro 3863
gen 3864
mp 978 1184 3865
intro 3866
dne 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
mp 989 3768 3873
intro 3874
= 2624 161
imp 3876 89
all 3877
imp 3878 89
spec 3877 1 1184
= 3796 1
* 142 163
= 3882 753
refl 2155
law 3884
subst 3883 70 5 1184 3885
= 1 3882
= 3882 1
* 127 1378
* 142 2440
= 3890 1
* 5 872
= 3892 59
spec 2026 17 2027
refl 2175
law 3895
subst 3893 820 1022 3894 3896
* 1302 17
spec 2035 17 2036
* 342 17
* 751 127
= 3901 1302
refl 3900
law 3903
subst 3902 342 1302 2028 3904
= 1 3901
spec 2046 17 2049
subst 3906 3900 3889 3907 3904
subst 3891 3900 3898 3905 3908
subst 3891 3898 2175 3899 3909
subst 3891 2175 2937 3897 3910
subst 3883 70 1378 2435 3885
subst 3888 3889 2937 3911 3912
subst 3887 2155 2937 3913 3885
= 3804 1
* 17 1302
= 3807 1
* 1378 127
spec 2443 127 2444
* 70 127
= 3816 1631
refl 3920
law 3922
subst 3921 70 1378 2435 3923
= 1 3816
spec 1373 127 2453
subst 3925 3920 3916 3926 3923
subst 3917 3920 3918 3924 3927
subst 3917 3918 2937 3919 3928
= 3830 342
refl 2141
law 3931
subst 3930 342 1302 2028 3932
* 3281 1
* 127 753
= 3934 3935
spec 2157 127 2158
spec 3936 1 3937
subst 3915 2141 3916 3933 3938
subst 3915 3916 2937 3929 3939
= 3796 64
refl 975
law 3942
subst 3941 820 1022 3894 3943
subst 3881 2140 2937 3940 3944
subst 3881 2937 2155 3914 3945
subst 3881 2155 163 3886 3946
mp 976 3880 3947
intro 3948
mp 3879 1184 3949
intro 3950
gen 3951
mp 307 1184 3952
intro 3953
dne 3954
intro 3955
gen 3956
gen 3957
gen 3958
mp 983 3875 3959
intro 3960
= 128 127
imp 3962 89
all 3963
imp 3964 89
imp 791 669
all 3966
imp 3967 89
imp 275 3968
imp 3969 89
imp 3970 89
imp 668 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3965 3976
= 25 142
imp 3978 89
all 3979
imp 3980 89
imp 3981 968
all 3982
spec 971 5 1184
spec 3983 5 3984
spec 3977 1 3985
mp 2664 3986 2745
gen 3987
gen 3988
mp 974 3961 3989
intro 3990
= 25 406
imp 3992 89
all 3993
imp 3994 89
imp 3995 968
all 3996
all 3997
imp 971 3998
all 3999
= 25 0
imp 4001 89
all 4002
imp 4003 89
imp 4004 968
all 4005
all 4006
ind 971
imp 518 570
all 4009
imp 4010 89
imp 92 4011
imp 4012 89
imp 4013 89
imp 275 4014
imp 4015 89
spec 966 1 1184
= 70 17
imp 4018 89
all 4019
imp 4020 89
imp 518 518
imp 275 4022
all 4023
imp 4024 89
imp 4021 4025
imp 4026 89
imp 4027 89
imp 308 4028
imp 4029 89
spec 568 5 1184
mp 4004 4031 1184
subst 523 5 0 4032 1528
spec 578 1 1184
subst 4030 0 5 4033 4034
mp 4016 4017 4035
intro 4036
intro 4037
gen 4038
gen 4039
mp 4007 4008 4040
imp 623 278
= 630 17
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 608 4047
imp 4048 89
imp 629 4049
imp 4050 89
imp 4042 4051
imp 4052 89
imp 4053 89
all 4054
spec 663 1 1184
spec 662 5 4056
imp 955 89
all 4058
imp 4059 89
imp 808 89
all 4061
= 8 142
imp 4063 89
all 4064
imp 4065 89
= 25 717
imp 4067 89
all 4068
imp 4069 89
imp 4070 968
= 25 998
imp 4072 89
all 4073
imp 4074 89
imp 4075 968
all 4076
spec 4077 1 1184
spec 4071 17 4078
= 7 446
imp 4080 89
all 4081
imp 4082 89
spec 264 1 1184
spec 263 127 4084
= 128 446
imp 4086 89
all 4087
imp 4088 89
= 143 5
imp 4090 89
all 4091
imp 4092 89
imp 4093 201
imp 935 4094
spec 2590 17 2591
spec 4095 406 4096
mp 4050 1184 1184
intro 4098
intro 4099
mp 4052 1184 4100
intro 4101
dne 4102
mp 629 4103 2275
mp 608 1184 1184
intro 4105
intro 4106
mp 4048 4104 4107
intro 4108
dne 4109
mp 608 4097 4110
mp 4089 4111 1184
mp 4083 4085 4112
mp 4066 4079 4113
imp 1002 792
all 4115
imp 4116 89
imp 668 4117
imp 4118 89
imp 4119 89
imp 791 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
spec 4123 1 1184
= 17 127
imp 1573 4127
+ 720 127
= 4129 142
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 871 4134
imp 4135 89
imp 2235 4136
imp 4137 89
imp 4128 4138
imp 4139 89
imp 1002 275
imp 668 4141
all 4142
imp 4143 89
imp 791 4144
imp 4145 89
imp 4146 89
imp 518 4147
imp 4148 89
imp 4149 4122
imp 4140 4150
= 5 142
imp 3691 4152
= 246 998
imp 4154 89
all 4155
imp 4156 89
= 184 998
imp 4158 89
all 4159
imp 4160 89
+ 2111 17
= 4162 717
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4157 4169
imp 4170 89
imp 4153 4171
imp 4172 89
imp 3650 275
imp 518 4174
all 4175
imp 4176 89
imp 1002 4177
imp 4178 89
imp 4179 89
imp 275 4180
imp 4181 89
imp 3650 4141
all 4183
imp 4184 89
imp 791 4185
imp 4186 89
imp 4187 89
imp 1002 4188
imp 4189 89
imp 4182 4190
imp 4173 4191
all 4192
= 998 0
imp 4194 926
= 246 1222
imp 4196 89
all 4197
imp 4198 89
= 184 1222
imp 4200 89
all 4201
imp 4202 89
* 1222 1
+ 4204 17
= 4205 127
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4203 4210
imp 4211 89
imp 4199 4212
imp 4213 89
imp 4195 4214
imp 4215 89
imp 3654 275
imp 518 4217
all 4218
imp 4219 89
imp 3650 4220
imp 4221 89
imp 4222 89
imp 275 4223
imp 4224 89
imp 3654 678
all 4226
imp 4227 89
imp 518 4228
imp 4229 89
imp 4230 89
imp 3650 4231
imp 4232 89
imp 4225 4233
imp 4216 4234
all 4235
all 4236
spec 960 127 1184
spec 4237 17 4238
spec 4193 5 4239
spec 4151 1 4240
mp 947 4241 1184
mp 808 4242 1184
mp 955 4126 4243
intro 4244
mp 4125 1184 4245
intro 4246
gen 4247
mp 4062 4114 4248
intro 4249
dne 4250
mp 4060 1184 4251
intro 4252
gen 4253
mp 4055 4057 4254
intro 4255
dne 4256
mp 968 1184 4257
intro 4258
subst 4030 0 5 1529 4034
mp 4016 4017 4260
intro 4261
mp 968 1184 4262
intro 4263
mp 310 4259 4264
intro 4265
dne 4266
intro 4267
gen 4268
gen 4269
intro 4270
gen 4271
mp 4000 4041 4272
mp 972 3991 4273
intro 4274
imp 791 4141
all 4276
imp 4277 89
imp 791 4278
imp 4279 89
imp 4280 89
imp 668 4281
imp 4282 89
imp 4283 4122
imp 1002 669
all 4285
imp 4286 89
imp 275 4287
imp 4288 89
imp 4289 89
imp 791 4290
imp 4291 89
imp 518 4141
all 4293
imp 4294 89
imp 791 4295
imp 4296 89
imp 4297 89
imp 275 4298
imp 4299 89
imp 4292 4300
all 4301
spec 689 17 1184
spec 4302 127 4303
spec 4284 1 4304
+ 142 720
= 729 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
+ 142 1387
+ 717 2111
= 4314 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4149 4283
imp 4322 4323
* 1222 5
+ 717 4325
+ 127 4204
= 4326 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 791 4174
all 4335
imp 4336 89
imp 1002 4337
imp 4338 89
imp 4339 89
imp 668 4340
imp 4341 89
imp 4342 4182
imp 4334 4343
all 4344
* 3504 5
+ 142 4346
* 3504 1
+ 127 4348
= 4347 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 668 4217
all 4357
imp 4358 89
imp 3650 4359
imp 4360 89
imp 4361 89
imp 518 4362
imp 4363 89
imp 4364 4225
imp 4356 4365
all 4366
all 4367
spec 813 127 1184
spec 4368 5 4369
spec 4345 17 4370
spec 4324 1 4371
imp 1573 624
+ 720 5
= 4374 142
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 881 4379
imp 4380 89
imp 2235 4381
imp 4382 89
imp 4373 4383
imp 4384 89
+ 17 1387
= 4386 4315
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4385 4393
imp 309 1732
= 648 717
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 329 4400
imp 4401 89
imp 250 4402
imp 4403 89
imp 4395 4404
imp 4405 89
+ 998 342
= 705 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4406 4414
all 4415
spec 923 17 1184
spec 4416 127 4417
spec 4394 5 4418
mp 947 4419 1184
mp 4313 4372 4420
mp 808 4421 1184
mp 800 4305 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 961 4275 4429
intro 4430
imp 623 206
+ 163 1
= 4433 142
imp 4434 89
imp 819 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 629 4440
imp 4441 89
imp 4432 4442
imp 4443 89
imp 4444 89
all 4445
= 609 717
imp 4447 89
imp 608 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 250 4453
imp 4454 89
imp 838 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
spec 846 17 1184
spec 4460 5 4461
+ 717 753
= 752 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
spec 4468 1 1184
+ 5 70
+ 127 1933
= 4472 4473
spec 915 0 1184
= 705 1
+ 163 17
= 4477 1
+ 142 1935
= 1 4479
= 4479 1
+ 127 0
add0 127
law 4483
= 4479 143
refl 4473
law 4486
subst 4485 1933 0 1971 4487
subst 4481 4482 127 4484 4488
subst 4480 4473 127 4489 4487
= 5 127
imp 623 4491
+ 342 17
= 4493 142
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 3219 4498
imp 4499 89
imp 629 4500
imp 4501 89
imp 4492 4502
imp 4503 89
imp 925 309
= 162 717
imp 4506 89
imp 881 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 931 4512
imp 4513 89
imp 4505 4514
imp 4515 89
imp 925 1732
+ 753 5
= 4518 717
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 819 4523
imp 4524 89
imp 931 4525
imp 4526 89
imp 4517 4527
imp 4528 89
imp 4529 4434
imp 4516 4530
imp 1573 309
+ 1135 1
= 4533 998
imp 4534 89
imp 2652 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 2235 4540
imp 4541 89
imp 4532 4542
imp 4543 89
imp 1573 2984
= 4374 998
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 881 4550
imp 4551 89
imp 2235 4552
imp 4553 89
imp 4545 4554
imp 4555 89
imp 4556 883
imp 4544 4557
all 4558
= 821 1222
imp 4560 89
imp 819 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 629 4566
imp 4567 89
imp 815 4568
imp 4569 89
= 1 998
imp 623 4571
= 630 1222
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 608 4577
imp 4578 89
imp 629 4579
imp 4580 89
imp 4572 4581
imp 4582 89
= 609 998
imp 4583 4584
imp 4570 4585
all 4586
all 4587
spec 911 127 1184
spec 4588 17 4589
spec 4559 1 4590
spec 4531 5 4591
mp 4444 4592 1184
mp 4504 4593 1184
subst 4478 127 4473 4490 4594
+ 1378 5
= 1 4477
= 4477 42
refl 648
law 4599
subst 4598 70 1378 2435 4600
subst 4597 648 4596 4601 4600
+ 5 1378
= 25 42
spec 15 5 1184
spec 4604 1378 4605
= 705 25
refl 4472
law 4608
subst 4607 70 1378 2435 4609
subst 4476 4603 4596 4606 4610
subst 4476 4596 648 4602 4611
subst 4476 648 4473 4595 4612
mp 4474 4475 4613
intro 4614
mp 917 4471 4615
intro 4616
mp 4470 1184 4617
intro 4618
gen 4619
mp 4446 4462 4620
intro 4621
dne 4622
intro 4623
gen 4624
gen 4625
gen 4626
mp 924 4431 4627
intro 4628
imp 925 623
+ 872 1
= 4631 717
imp 4632 89
imp 881 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 931 4638
imp 4639 89
imp 4630 4640
imp 4641 89
imp 4529 825
imp 4642 4643
imp 931 4644
imp 4556 886
imp 4544 4646
imp 2235 4647
all 4648
imp 4584 89
imp 608 4650
imp 4651 89
imp 4583 4652
imp 4570 4653
imp 629 4654
all 4655
all 4656
spec 905 127 1184
spec 4657 17 4658
spec 4649 5 4659
spec 4645 1 4660
mp 629 4661 2275
mp 832 4662 1184
mp 641 4663 1184
mp 610 1184 1184
intro 4665
intro 4666
mp 612 4664 4667
intro 4668
dne 4669
mp 610 1184 4670
intro 4671
+ 820 5
= 4673 1
mp 625 1184 1184
intro 4675
intro 4676
mp 640 1184 4677
intro 4678
dne 4679
mp 623 4680 1184
spec 3 1 1184
= 4673 13
* 0 5
spec 49 5 1184
= 820 1378
subst 4686 17 0 1184 2186
subst 2730 4684 0 4685 4687
refl 609
law 4689
subst 4683 69 0 4688 4690
subst 4674 2 1 4682 4691
subst 4674 1 127 4681 4692
mp 610 1184 4693
intro 4694
mp 984 4672 4695
intro 4696
dne 4697
intro 4698
intro 4699
gen 4700
gen 4701
gen 4702
gen 4703
mp 912 4629 4704
intro 4705
mp 829 1184 1184
intro 4707
intro 4708
mp 831 1184 4709
intro 4710
dne 4711
mp 629 4712 1184
= 4673 142
imp 4714 89
imp 935 4715
imp 4716 89
= 936 717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 935 4722
imp 4723 89
imp 871 4719
imp 4725 89
+ 3797 1
= 4727 998
imp 4728 89
imp 2652 4729
imp 4730 89
= 127 1
imp 926 89
imp 4732 4733
+ 872 5
= 4735 717
imp 4736 89
imp 2648 4737
imp 4738 89
= 488 998
imp 4740 89
all 4741
imp 4742 89
+ 3797 17
= 4744 998
imp 4745 89
imp 4743 4746
imp 4747 89
+ 718 1
= 4749 998
imp 4750 89
imp 2652 4751
imp 4752 89
= 142 5
imp 4754 889
imp 4755 89
imp 4753 4756
imp 4748 4757
= 447 1222
imp 4759 89
all 4760
imp 4761 89
* 998 717
+ 4763 127
= 4764 1222
imp 4765 89
imp 4762 4766
imp 4767 89
= 7 1222
imp 4769 89
all 4770
imp 4771 89
+ 1387 1
= 4773 1222
imp 4774 89
imp 4772 4775
imp 4776 89
= 717 5
imp 4732 89
imp 4778 4779
imp 4780 89
imp 4777 4781
imp 4768 4782
all 4783
= 488 3504
imp 4785 89
all 4786
imp 4787 89
* 1222 998
+ 4789 17
= 4790 3504
imp 4791 89
imp 4788 4792
imp 4793 89
= 7 3504
imp 4795 89
all 4796
imp 4797 89
+ 4325 1
= 4799 3504
imp 4800 89
imp 4798 4801
imp 4802 89
= 998 5
imp 4804 889
imp 4805 89
imp 4803 4806
imp 4794 4807
all 4808
all 4809
v n9
= 488 4811
imp 4812 89
all 4813
imp 4814 89
* 3504 127
+ 4816 17
= 4817 4811
imp 4818 89
imp 4815 4819
imp 4820 89
= 7 4811
imp 4822 89
all 4823
imp 4824 89
+ 4346 1
= 4826 4811
imp 4827 89
imp 4825 4828
imp 4829 89
imp 4830 891
imp 4821 4831
all 4832
all 4833
all 4834
v n10
= 873 4836
imp 4837 89
imp 871 4838
imp 4839 89
= 882 4836
imp 4841 89
imp 881 4842
imp 4843 89
imp 4844 891
imp 4840 4845
all 4846
all 4847
all 4848
all 4849
spec 898 717 1184
spec 4850 142 4851
spec 4835 127 4852
spec 4810 5 4853
spec 4784 1 4854
spec 4758 17 4855
mp 4739 4856 1184
mp 4726 4857 1184
mp 926 1184 1184
intro 4859
intro 4860
mp 4734 4858 4861
intro 4862
dne 4863
subst 4731 5 17 4864 1184
intro 4865
mp 871 1184 1184
mp 4718 4867 1184
intro 4868
mp 4726 4866 4869
mp 877 1184 4870
intro 4871
gen 4872
mp 4720 1184 4873
intro 4874
dne 4875
intro 4876
mp 4721 1184 1184
intro 4878
intro 4879
mp 4723 1184 4880
intro 4881
dne 4882
mp 4721 4877 4883
intro 4884
mp 935 1184 1184
intro 4886
intro 4887
mp 4723 1184 4888
intro 4889
dne 4890
mp 935 4885 4891
intro 4892
imp 925 4152
imp 931 4724
imp 4895 89
imp 4894 4896
mp 4895 1184 1184
intro 4898
intro 4899
mp 4897 1184 4900
intro 4901
dne 4902
mp 931 4903 1184
mp 4724 4893 4904
intro 4905
mp 822 1184 1184
intro 4907
intro 4908
mp 824 1184 4909
intro 4910
dne 4911
mp 822 4906 4912
intro 4913
mp 819 1184 1184
intro 4915
intro 4916
mp 824 1184 4917
intro 4918
dne 4919
mp 819 4914 4920
intro 4921
mp 825 4922 1184
mp 4717 1184 4923
intro 4924
gen 4925
mp 827 4713 4926
intro 4927
dne 4928
intro 4929
intro 4930
intro 4931
gen 4932
gen 4933
gen 4934
gen 4935
mp 906 4706 4936
intro 4937
= 717 208
imp 4939 89
all 4940
spec 580 142 1184
= 246 406
imp 4943 89
all 4944
imp 4945 89
= 246 446
imp 4947 89
all 4948
imp 4949 89
= 447 5
imp 4951 89
all 4952
imp 4953 89
imp 4954 254
imp 4950 4955
spec 2800 183 2801
spec 4956 142 4957
imp 112 585
spec 190 0 1184
spec 4959 17 4960
mp 2268 4961 2270
mp 4946 4958 4962
intro 4867
intro 4964
mp 876 1184 4965
intro 4966
dne 4967
mp 871 4963 4968
mp 2235 4942 4969
= 142 17
imp 887 89
imp 4971 4972
imp 4973 89
= 447 6
imp 4975 89
all 4976
imp 4977 89
* 208 142
+ 4979 127
= 4980 998
imp 4981 89
imp 4978 4982
imp 4983 89
* 208 17
+ 4985 5
= 4986 998
imp 4987 89
imp 188 4988
imp 4989 89
= 128 717
imp 4991 89
all 4992
imp 4993 89
+ 717 1
= 4995 127
imp 4996 89
all 4997
imp 4998 89
+ 998 1
= 5000 5
imp 5001 89
all 5002
imp 5003 89
= 8 998
imp 5005 89
all 5006
imp 5007 89
imp 5008 2071
imp 5004 5009
spec 229 142 1184
spec 5010 17 5011
= 488 183
imp 5013 89
all 5014
imp 5015 89
* 6 127
+ 5017 17
= 5018 1222
+ 58 142
= 5020 1222
imp 5021 4066
imp 5019 5022
imp 5016 5023
= 447 406
imp 5025 89
all 5026
imp 5027 89
* 183 5
+ 5029 127
= 5030 3504
* 183 1
+ 5032 717
= 5033 3504
imp 5034 219
imp 5031 5035
imp 5028 5036
all 5037
+ 848 1
= 5039 446
imp 5040 89
all 5041
imp 5042 89
* 406 5
+ 5044 142
= 5045 4811
+ 591 17
= 5047 4811
imp 5048 219
imp 5046 5049
imp 5043 5050
all 5051
all 5052
= 854 4836
= 857 4836
imp 5055 219
imp 5054 5056
imp 852 5057
all 5058
all 5059
all 5060
v n11
= 854 5062
= 857 5062
imp 5064 219
imp 5063 5065
imp 852 5066
all 5067
all 5068
all 5069
all 5070
spec 866 998 1184
spec 5071 1 5072
spec 5061 5 5073
spec 5053 127 5074
spec 5038 17 5075
spec 5024 142 5076
mp 188 5077 1184
mp 4987 5078 1184
mp 4981 5079 1184
mp 4999 5012 5080
= 5039 183
imp 5082 89
all 5083
imp 5084 89
* 6 717
+ 5086 142
= 5087 1222
+ 58 17
= 5089 1222
imp 5090 5008
imp 5088 5091
imp 5085 5092
s 998
+ 5094 1
= 5095 406
imp 5096 89
all 5097
imp 5098 89
+ 5029 717
= 5100 3504
+ 5032 127
= 5102 3504
imp 5103 219
imp 5101 5104
imp 5099 5105
all 5106
s 1222
+ 5108 1
= 5109 446
imp 5110 89
all 5111
imp 5112 89
+ 5044 998
= 5114 4811
imp 5115 5049
imp 5113 5116
all 5117
all 5118
spec 5061 127 5073
spec 5119 5 5120
spec 5107 142 5121
spec 5093 17 5122
mp 4978 5123 1184
mp 4981 5124 1184
mp 4987 5125 1184
mp 4994 5081 5126
mp 4971 1184 5127
+ 4979 5
= 4980 5129
+ 1 142
= 5131 42
imp 5132 4971
+ 1 717
= 5134 13
imp 5135 4778
all 5136
spec 46 127 1184
spec 5137 5 5138
spec 5133 4979 5139
= 5087 1
= 1222 1
= 5018 5089
subst 2984 142 17 5127 2986
refl 4986
law 5145
subst 5143 17 142 5144 5146
= 1 5018
subst 5148 4986 998 1184 5146
subst 5142 4986 5129 5147 5149
subst 5141 998 5129 5150 1184
mp 5130 5140 5151
mp 887 5128 5152
intro 5153
intro 5154
mp 4987 1184 1184
intro 5156
intro 5157
mp 4989 1184 5158
intro 5159
dne 5160
mp 4987 5155 5161
intro 5162
mp 188 1184 1184
intro 5164
intro 5165
mp 4989 1184 5166
intro 5167
dne 5168
mp 188 5163 5169
intro 5170
+ 1302 17
= 5172 1222
imp 5173 89
imp 2587 5174
imp 5175 89
subst 5176 717 208 1184 1184
mp 4990 5171 5177
intro 5178
mp 4981 1184 1184
intro 5180
intro 5181
mp 4983 1184 5182
intro 5183
dne 5184
mp 4981 5179 5185
intro 5186
mp 4978 1184 1184
intro 5188
intro 5189
mp 4983 1184 5190
intro 5191
dne 5192
mp 4978 5187 5193
intro 5194
= 5039 5
imp 5196 89
all 5197
imp 5198 89
+ 1360 142
= 5200 1222
imp 5201 89
imp 5199 5202
imp 5203 89
subst 5204 717 208 1184 1184
mp 4984 5195 5205
mp 4974 1184 5206
intro 5207
gen 5208
mp 4941 4970 5209
intro 5210
dne 5211
intro 5212
intro 5213
gen 5214
gen 5215
gen 5216
gen 5217
gen 5218
gen 5219
mp 899 4938 5220
intro 5221
* 848 17
+ 5223 142
s 5224
+ 5225 1
= 5226 5224
imp 5227 89
all 5228
imp 5229 89
spec 196 854 1184
* 848 5
+ 5232 127
+ 5233 1
= 5234 5224
imp 5235 89
all 5236
imp 5237 89
= 5226 5233
imp 5239 89
all 5240
imp 5241 89
* 5094 127
+ 5243 717
s 5244
+ 5245 1
* 5094 17
+ 5247 142
= 5246 5248
imp 5249 89
all 5250
imp 5251 89
+ 5248 1
= 5253 5
imp 5254 89
all 5255
imp 5256 89
= 5246 5
imp 5258 89
all 5259
imp 5260 89
imp 5257 5261
imp 5252 5262
* 5108 142
+ 5264 998
s 5265
+ 5266 1
= 5267 17
imp 5268 89
all 5269
imp 5270 89
= 5267 5
imp 5272 89
all 5273
imp 5274 89
imp 123 5275
imp 5271 5276
all 5277
s 854
spec 140 5279 1184
spec 5278 857 5280
spec 5263 854 5281
+ 5223 848
+ 5283 1
= 5284 5233
imp 5285 89
all 5286
imp 5287 89
= 5226 5283
imp 5289 89
all 5290
imp 5291 89
+ 5243 5094
= 5246 5293
imp 5294 89
all 5295
imp 5296 89
+ 5293 1
= 5298 5
imp 5299 89
all 5300
imp 5301 89
imp 5302 5261
imp 5297 5303
+ 853 446
spec 5278 5305 5280
spec 5304 857 5306
+ 5223 446
+ 5308 1
= 5309 5283
imp 5310 89
all 5311
imp 5312 89
= 5226 5308
imp 5314 89
all 5315
imp 5316 89
+ 5243 848
= 5246 5318
imp 5319 89
all 5320
imp 5321 89
+ 5318 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
imp 5327 5261
imp 5322 5328
+ 853 406
spec 5278 5330 5280
spec 5329 5305 5331
= 5279 5330
= 5225 1
imp 5334 5261
spec 125 5279 1184
spec 5335 5330 5336
= 1 5308
addS 853 127
law 5339
refl 5330
law 5341
subst 5338 5330 5279 5340 5342
mp 5333 5337 5343
mp 5317 5332 5344
+ 5223 1
= 5346 5223
imp 5347 89
all 5348
imp 5349 89
+ 5243 1
= 5351 5243
imp 5352 89
all 5353
imp 5354 89
+ 5243 5
= 5323 5356
imp 5357 89
all 5358
imp 5359 89
imp 5199 5360
imp 5355 5361
+ 5264 1
= 5363 5264
imp 5364 89
all 5365
imp 5366 89
+ 5264 17
+ 5368 1
+ 5264 5
= 5369 5370
imp 5371 89
all 5372
imp 5373 89
imp 123 5374
imp 5367 5375
all 5376
s 3504
* 5378 717
+ 5379 1
= 5380 127
imp 5381 89
all 5382
imp 5383 89
+ 5379 17
+ 5385 1
= 5386 150
imp 5387 89
all 5388
imp 5389 89
imp 123 5390
imp 5384 5391
all 5392
all 5393
spec 159 853 1184
spec 5394 853 5395
spec 5377 406 5396
spec 5362 446 5397
spec 107 853 1184
mp 5350 5398 5399
mp 852 5400 1184
mp 5313 5345 5401
mp 5292 5307 5402
+ 5232 1
= 5404 5233
imp 5405 89
all 5406
imp 5407 89
= 5284 5232
imp 5409 89
all 5410
imp 5411 89
= 5298 5247
imp 5413 89
all 5414
imp 5415 89
+ 5247 1
= 5417 5
imp 5418 89
all 5419
imp 5420 89
imp 5421 5302
imp 5416 5422
+ 5264 5108
+ 5424 1
= 5425 17
imp 5426 89
all 5427
imp 5428 89
= 5425 5
imp 5430 89
all 5431
imp 5432 89
imp 123 5433
imp 5429 5434
all 5435
spec 140 5305 1184
spec 5436 856 5437
spec 5423 857 5438
* 848 183
+ 5440 1
= 5441 5232
imp 5442 89
all 5443
imp 5444 89
= 5284 5440
imp 5446 89
all 5447
imp 5448 89
* 5094 406
= 5298 5450
imp 5451 89
all 5452
imp 5453 89
+ 5450 1
= 5455 5
imp 5456 89
all 5457
imp 5458 89
imp 5459 5302
imp 5454 5460
* 446 6
spec 5436 5462 5437
spec 5461 856 5463
= 5305 5462
= 5283 1
imp 5466 5302
spec 125 5305 1184
spec 5467 5462 5468
= 1 5440
mulS 446 5
law 5471
refl 5462
law 5473
subst 5470 5462 5305 5472 5474
mp 5465 5469 5475
mp 5449 5464 5476
= 5039 848
imp 5478 89
all 5479
imp 5480 89
= 5095 5094
imp 5482 89
all 5483
imp 5484 89
* 5094 5
= 5455 5486
imp 5487 89
all 5488
imp 5489 89
imp 2587 5490
imp 5485 5491
= 5109 5108
imp 5493 89
all 5494
imp 5495 89
* 5108 17
+ 5497 1
* 5108 5
= 5498 5499
imp 5500 89
all 5501
imp 5502 89
imp 123 5503
imp 5496 5504
all 5505
+ 5378 1
= 5507 127
imp 5508 89
all 5509
imp 5510 89
* 5378 17
+ 5512 1
= 5513 163
imp 5514 89
all 5515
imp 5516 89
imp 123 5517
imp 5511 5518
all 5519
all 5520
spec 172 446 1184
spec 5521 446 5522
spec 5506 6 5523
spec 5492 1 5524
spec 107 446 1184
mp 5481 5525 5526
mp 201 5527 1184
mp 5445 5477 5528
mp 5412 5439 5529
= 857 857
spec 5406 17 1184
refl 857
law 5533
mp 5531 5532 5534
intro 5535
mp 5408 5530 5536
mp 5288 5403 5537
mp 5242 5282 5538
= 857 854
= 5233 1
imp 5541 5257
spec 125 857 1184
spec 5542 854 5543
= 1 5224
refl 854
law 5546
subst 5545 854 717 1184 5547
subst 5541 717 854 5548 1184
mp 5540 5544 5549
mp 5238 5539 5550
mp 5230 5231 5551
intro 5552
imp 219 89
spec 371 1 1184
spec 370 5 5555
mp 5554 5556 1184
mp 201 5553 5557
intro 5558
dne 5559
intro 5560
intro 5561
intro 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
mp 867 5222 5569
intro 5570
= 609 142
imp 5572 89
imp 608 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 254 5581
spec 621 5 1184
spec 5582 1 5583
mp 254 5584 2341
imp 4446 89
imp 925 206
imp 886 89
all 5588
imp 5589 89
imp 931 5590
imp 5591 89
imp 5587 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
spec 5595 5 1184
imp 825 4642
imp 886 4544
all 5600
imp 4652 4570
all 5602
all 5603
spec 836 127 1184
spec 5604 17 5605
spec 5601 5 5606
spec 5599 1 5607
mp 613 5608 1184
mp 832 5598 5609
intro 5610
mp 5597 1184 5611
intro 5612
gen 5613
mp 615 1184 5614
intro 5615
dne 5616
mp 5586 1184 5617
intro 5618
gen 5619
mp 618 5585 5620
intro 5621
dne 5622
mp 845 1184 5623
intro 5624
= 0 0
imp 206 5626
+ 3180 1
= 5628 17
imp 5629 89
imp 329 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 254 5635
imp 5636 89
imp 5627 5637
imp 5638 89
spec 843 0 1184
intro 2257
mp 5627 1184 5641
spec 2229 1 2230
mp 254 5643 1184
mp 2227 5644 1837
intro 5645
dne 5646
intro 5647
mp 5636 5642 5648
intro 5649
mp 5639 5640 5650
intro 5651
mp 845 1184 5652
intro 5653
mp 207 5625 5654
intro 5655
dne 5656
gen 5657
gen 5658
mp 847 5571 5659
intro 5660
= 246 183
imp 5662 89
all 5663
imp 5664 89
imp 201 254
imp 5665 5666
spec 2800 208 2801
spec 5667 17 5668
spec 4959 1 4960
mp 112 5670 2336
mp 585 5669 5671
mp 612 1184 4107
intro 5673
dne 5674
mp 608 5672 5675
mp 629 2791 5676
mp 2263 5677 1419
intro 5678
dne 5679
intro 5680
mp 815 1184 5681
spec 826 1 1184
mp 613 5683 1184
intro 5684
intro 5685
mp 829 5682 5686
intro 5687
intro 5688
gen 5689
gen 5690
gen 5691
gen 5692
mp 837 5661 5693
intro 5694
+ 127 69
+ 0 70
= 5696 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
spec 715 1 1184
spec 714 5 5705
+ 142 69
= 5707 5697
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
+ 142 70
= 5696 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
+ 142 163
+ 717 342
= 5723 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
+ 717 163
+ 17 342
= 5732 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
= 5723 5733
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5740 5747
imp 5731 5748
+ 717 751
= 5750 763
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
= 5750 754
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 761 5764
imp 5757 5765
all 5766
spec 749 1 1184
spec 748 5 5768
spec 5767 17 5769
spec 5749 0 5770
+ 127 70
= 5707 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
= 705 5724
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5740 5786
spec 773 1 1184
spec 772 17 5788
spec 5787 5 5789
= 70 717
imp 5791 89
all 5792
imp 5793 89
+ 717 1387
+ 17 2111
= 5795 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 5740
imp 5794 5804
= 342 998
imp 5806 89
all 5807
imp 5808 89
+ 127 4325
+ 17 4204
= 5810 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 761
imp 5809 5819
all 5820
spec 783 1 1184
spec 782 127 5822
spec 5821 17 5823
spec 5805 5 5824
mp 797 1184 1184
intro 5826
intro 5827
mp 799 1184 5828
intro 5829
dne 5830
mp 668 1184 1184
intro 5832
intro 5833
mp 796 5831 5834
intro 5835
dne 5836
mp 668 5825 5837
mp 728 5838 1184
mp 5779 5790 5839
mp 5722 5771 5840
spec 786 1 1184
spec 785 17 5842
mp 799 1184 3143
intro 5844
dne 5845
mp 518 5843 5846
mp 5714 5841 5847
mp 5704 5706 5848
mp 275 1184 5849
mp 668 1184 5837
imp 1002 518
imp 791 5852
all 5853
imp 5854 89
imp 5794 5855
imp 5856 89
imp 5857 89
imp 3114 5858
mp 5857 1184 1184
intro 5860
intro 5861
mp 5859 1184 5862
intro 5863
dne 5864
mp 5854 1184 1184
intro 5866
intro 5867
mp 5856 5865 5868
intro 5869
dne 5870
spec 5853 1 5871
+ 717 69
= 5873 5697
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
spec 714 127 5705
= 5873 5715
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
+ 998 163
= 5889 5724
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
= 5889 5733
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5740 5903
imp 5896 5904
+ 1222 751
= 5906 763
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
= 5906 754
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 761 5920
imp 5913 5921
all 5922
spec 748 127 5768
spec 5923 17 5924
spec 5905 0 5925
+ 717 70
= 5707 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
spec 5787 127 5789
= 70 998
imp 5936 89
all 5937
imp 5938 89
= 4326 5811
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 5740
imp 5939 5947
= 342 1222
imp 5949 89
all 5950
imp 5951 89
+ 127 4346
+ 17 4348
= 5953 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 761
imp 5952 5962
all 5963
spec 782 142 5822
spec 5964 17 5965
spec 5948 127 5966
mp 791 5967 1184
+ 142 2111
= 5795 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
+ 998 4325
= 5977 5811
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
+ 17 4325
+ 998 4204
= 5985 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5984 5993
+ 17 4346
= 5995 4349
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5961 6002
all 6003
spec 773 142 1184
spec 6004 127 6005
spec 5994 17 6006
mp 5976 6007 1184
mp 4322 5968 6008
mp 5934 5935 6009
mp 5888 5926 6010
mp 518 5843 1184
mp 5714 6011 6012
mp 5880 5881 6013
mp 668 5872 6014
mp 791 6015 1184
intro 6016
intro 6017
gen 6018
mp 802 5851 6019
intro 6020
mp 805 5850 6021
intro 6022
intro 6023
intro 6024
gen 6025
gen 6026
gen 6027
gen 6028
mp 814 5695 6029
intro 6030
+ 0 753
= 752 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
+ 17 1935
= 6040 706
imp 6041 89
all 6042
imp 6043 89
spec 6037 0 1184
+ 5 1933
= 6046 5697
spec 6042 1 1184
= 6040 1
= 163 1
+ 0 163
= 1 6051
= 6051 1
+ 0 1378
spec 3 1378 1184
= 6051 2
refl 5697
law 6057
subst 6056 70 1378 2435 6058
subst 6053 6054 1378 6055 6059
subst 6052 5697 1378 6060 6058
subst 6050 1378 5697 6061 2435
subst 2915 70 5 1184 2917
subst 888 70 5697 6062 6063
+ 5 0
add0 5
law 6066
= 6040 25
refl 6046
law 6069
subst 6068 1933 0 1971 6070
subst 6049 6065 5 6067 6071
subst 6049 5 5697 6064 6072
mp 6047 6048 6073
intro 6074
mp 6044 6045 6075
intro 6076
mp 6039 1184 6077
intro 6078
gen 6079
mp 307 1184 6080
intro 6081
dne 6082
intro 6083
gen 6084
gen 6085
mp 787 6031 6086
intro 6087
+ 127 2111
= 4314 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
+ 142 4204
= 4326 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
+ 998 4346
+ 717 4348
= 6105 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
* 1222 820
+ 717 6114
= 6115 6097
imp 6116 89
all 6117
imp 6118 89
spec 6111 69 1184
* 998 69
+ 142 6121
* 998 70
+ 127 6123
= 6122 6124
spec 6117 70 1184
= 6115 1
* 1644 5
+ 142 6128
* 1802 17
+ 717 6130
= 6131 1
+ 717 1644
= 6133 1
= 4314 1
+ 127 3637
* 1802 5
+ 142 6137
= 6138 1
* 17 998
* 1 6140
+ 6141 127
* 1222 163
+ 142 6143
= 1 6144
= 6144 1
+ 127 6141
= 143 5131
spec 15 127 1184
spec 6148 6141 6149
= 6144 143
= 6143 1
* 998 1378
* 1222 2440
= 6154 1
* 1 1644
* 5 1802
= 6157 59
* 1 1222
= 4204 6159
spec 66 998 1184
spec 6160 17 6161
refl 6156
law 6163
subst 6158 1644 6140 6162 6164
* 1 998
* 6166 17
* 5 1222
* 6168 1
* 5 4204
= 6169 6170
spec 85 998 1697
spec 6171 17 6172
* 2111 17
* 4325 127
= 6175 1302
spec 6160 1 6161
refl 6174
law 6178
subst 6176 2111 6166 6177 6179
= 1 6175
* 4325 1
* 1222 59
= 6182 6183
* 4346 1
* 3504 59
= 6185 6186
all 6187
spec 86 998 1184
spec 6188 1 6189
spec 6184 17 6190
subst 6181 6174 6153 6191 6179
subst 6155 6174 6167 6180 6192
subst 6155 6167 6156 6173 6193
subst 6155 6156 6141 6165 6194
= 6143 4204
refl 6123
law 6197
subst 6196 70 1378 2435 6198
subst 6152 6153 6141 6195 6199
refl 6124
law 6201
subst 6151 6123 6141 6200 6202
subst 6146 6147 6142 6150 6203
subst 6145 6124 6142 6204 6202
= 6138 143
= 6137 1
* 6140 1
* 127 1222
* 6209 5
= 6210 1
* 17 6166
* 127 6168
= 6213 1
* 1378 998
spec 2443 998 2444
* 70 998
* 163 1222
= 6218 6159
refl 6217
law 6220
subst 6219 70 1378 2435 6221
= 1 6218
spec 1373 998 2453
subst 6223 6217 6212 6224 6221
subst 6214 6217 6215 6222 6225
subst 6214 6215 6141 6216 6226
* 17 2111
* 127 4325
= 6229 342
refl 6228
law 6231
subst 6230 2111 6166 6177 6232
* 6209 1
* 127 4204
= 6234 6235
spec 2157 998 2158
spec 6236 1 6237
subst 6211 6228 6212 6233 6238
subst 6211 6212 6141 6227 6239
= 6137 64
refl 3637
law 6242
subst 6241 1644 6140 6162 6243
subst 6207 6208 6141 6240 6244
refl 6136
law 6246
subst 6206 3637 6141 6245 6247
subst 6139 6147 6142 6150 6248
subst 6139 6142 6124 6205 6249
+ 142 64
= 4314 6251
= 1 1802
refl 1644
law 6254
subst 6253 1644 717 1184 6255
refl 721
law 6257
subst 6252 717 1644 6256 6258
subst 6135 6136 6124 6250 6259
subst 6134 721 6124 6260 1184
+ 717 1378
= 6131 6262
refl 6129
law 6264
subst 6263 1644 717 1184 6265
subst 6132 719 6124 6261 6266
* 5 6140
+ 6268 142
= 1 6131
+ 142 6268
= 4995 5134
spec 15 142 1184
spec 6272 6268 6273
= 6131 4995
= 6130 1
* 6140 5
* 6209 17
= 6278 1
* 5 998
* 17 6280
* 17 1222
* 127 6282
= 6283 1
* 2129 998
spec 2142 998 2143
* 69 998
* 820 1222
= 6288 6159
refl 6287
law 6290
subst 6289 69 2129 2150 6291
= 1 6288
spec 2156 998 2159
subst 6293 6287 6281 6294 6291
subst 6284 6287 6285 6292 6295
subst 6284 6285 6268 6286 6296
* 17 1387
* 1222 17
* 127 6299
= 6300 342
spec 6160 5 6161
refl 6298
law 6303
subst 6301 1387 6280 6302 6304
spec 6236 5 6237
subst 6279 6298 6281 6305 6306
subst 6279 6281 6268 6297 6307
= 6130 1378
refl 6128
law 6310
subst 6309 1644 6140 6162 6311
subst 6276 6277 6268 6308 6312
subst 6275 6128 6268 6313 6265
subst 6132 6271 6269 6274 6314
subst 6270 6129 6269 6315 6265
= 6115 4995
= 6114 1
* 998 2129
* 1222 1022
= 6320 1
* 5 1644
* 17 1802
= 6323 70
refl 6322
law 6325
subst 6324 1644 6140 6162 6326
* 6280 17
* 6282 1
* 17 4204
= 6329 6330
spec 1374 998 1375
spec 6331 17 6332
* 1387 17
* 6299 127
= 6335 1302
refl 6334
law 6337
subst 6336 1387 6280 6302 6338
= 1 6335
* 6299 1
* 1222 70
= 6341 6342
spec 6188 5 6189
spec 6343 17 6344
subst 6340 6334 6319 6345 6338
subst 6321 6334 6328 6339 6346
subst 6321 6328 6322 6333 6347
subst 6321 6322 6268 6327 6348
= 6114 4204
refl 6121
law 6351
subst 6350 69 2129 2150 6352
subst 6318 6319 6268 6349 6353
refl 6122
law 6355
subst 6317 6121 6268 6354 6356
subst 6127 6271 6269 6274 6357
subst 6127 6269 6129 6316 6358
subst 6127 6129 6124 6267 6359
mp 6125 6126 6360
intro 6361
mp 6119 6120 6362
intro 6363
mp 6113 1184 6364
intro 6365
gen 6366
mp 724 1184 6367
intro 6368
dne 6369
mp 6104 1184 6370
intro 6371
gen 6372
mp 727 1184 6373
intro 6374
dne 6375
mp 6096 1184 6376
intro 6377
gen 6378
mp 777 1184 6379
intro 6380
dne 6381
intro 6382
intro 6383
gen 6384
gen 6385
gen 6386
gen 6387
mp 784 6088 6388
intro 6389
spec 4320 1 1184
= 754 752
spec 4308 5 1184
+ 142 1135
= 1 6394
refl 752
law 6396
subst 6395 752 754 1184 6397
mp 6392 6393 6398
intro 6399
mp 4310 6391 6400
intro 6401
mp 4322 1184 6402
intro 6403
gen 6404
mp 757 1184 6405
intro 6406
dne 6407
mp 4313 1184 6408
intro 6409
gen 6410
mp 760 1184 6411
intro 6412
dne 6413
intro 6414
gen 6415
gen 6416
gen 6417
mp 774 6390 6418
intro 6419
= 5795 6089
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 5977 6097
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
+ 1222 4346
= 6435 6106
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
* 4811 5
+ 3504 6443
* 4811 1
+ 998 6445
= 6444 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
* 3504 148
+ 1222 6454
= 6455 6106
imp 6456 89
all 6457
imp 6458 89
spec 6451 150 1184
* 1222 150
+ 998 6461
* 1222 25
+ 142 6463
= 6462 6464
spec 6457 25 1184
= 6455 1
+ 998 1802
+ 6468 4325
* 3504 142
+ 1222 6470
* 3504 17
+ 6471 6472
= 6473 1
+ 717 6299
+ 6475 4325
+ 998 4816
+ 6477 6472
= 6478 1
+ 4326 6299
+ 998 6472
+ 6481 4816
= 6482 1
+ 6097 6299
+ 717 4346
+ 6485 4816
= 6486 1
+ 6282 142
+ 6159 6488
* 3504 150
+ 717 6490
= 1 6491
= 6491 1
+ 6159 6282
+ 142 6494
* 5 3504
* 127 3504
+ 6496 6497
+ 717 6498
= 6499 1
+ 142 6282
+ 6159 6501
+ 717 6497
+ 6496 6503
+ 6496 1
= 6504 6505
spec 6272 6282 6273
refl 6502
law 6508
subst 6506 6501 6488 6507 6509
+ 717 6505
+ 6496 4995
= 6511 6512
+ 998 8
+ 5 5000
= 6514 6515
all 6516
spec 34 142 1184
spec 6517 6159 6518
spec 6513 6282 6519
subst 6500 6502 6489 6510 6520
= 6491 4995
= 6490 1
* 1222 42
+ 5 127
* 3504 6525
= 6526 1
+ 4204 6299
+ 4346 4816
= 6529 1
+ 6159 6299
+ 6496 4816
= 6532 6505
* 1 3504
= 4348 6534
spec 66 1222 1184
spec 6535 17 6536
refl 6531
law 6538
subst 6533 6299 6282 6537 6539
+ 1 4816
= 6529 6541
spec 6535 1 6536
refl 6528
law 6544
subst 6542 4204 6159 6543 6545
subst 6530 6531 6494 6540 6546
* 3504 8
+ 4346 4348
= 6548 6549
* 4811 8
+ 6443 6445
= 6551 6552
all 6553
spec 74 1222 1184
spec 6554 1 6555
spec 6550 17 6556
subst 6527 6528 6494 6547 6557
= 6490 4348
+ 1 127
= 128 6560
spec 15 17 1184
spec 6561 1 6562
refl 6463
law 6564
subst 6559 25 42 6563 6565
subst 6523 6524 6494 6558 6566
refl 6464
law 6568
subst 6522 6463 6494 6567 6569
subst 6493 6495 6489 6521 6570
subst 6492 6464 6489 6571 6569
+ 6159 142
+ 6573 6282
+ 6496 717
+ 6575 6497
= 6576 1
+ 6575 1
= 6578 6512
* 17 4811
+ 6580 5
+ 6581 1
+ 6580 8
= 6582 6583
all 6584
spec 23 6159 1184
spec 6585 142 6586
spec 6579 6282 6587
subst 6577 6502 6489 6510 6588
+ 6573 6299
+ 6575 4816
= 6591 6578
refl 6590
law 6593
subst 6592 6299 6282 6537 6594
= 6486 6541
= 6485 1
+ 142 6159
spec 6272 6159 6273
= 6485 4995
refl 6097
law 6601
subst 6600 4204 6159 6543 6602
subst 6597 6598 6573 6599 6603
refl 6484
law 6605
subst 6596 6097 6573 6604 6606
subst 6487 6590 6574 6595 6607
subst 6487 6574 6489 6589 6608
subst 6487 6489 6464 6572 6609
= 6482 6541
refl 6480
law 6612
subst 6611 4326 6097 1184 6613
subst 6483 6484 6464 6610 6614
+ 6282 717
+ 6168 6616
= 1 6482
+ 6168 717
+ 6619 6282
* 17 3504
+ 6621 998
+ 6622 6497
= 6623 1
+ 717 6282
+ 6168 6625
+ 998 6497
+ 6621 6627
+ 6621 1
= 6628 6629
+ 1 998
= 5000 6631
spec 15 717 1184
spec 6632 6282 6633
refl 6626
law 6635
subst 6630 6625 6616 6634 6636
+ 6622 1
+ 6621 5000
= 6638 6639
* 127 4811
+ 6641 5
+ 6642 1
+ 6641 8
= 6643 6644
all 6645
spec 23 6168 1184
spec 6646 717 6647
spec 6640 6282 6648
subst 6624 6626 6617 6637 6649
+ 6619 6299
+ 6622 4816
= 6652 6638
refl 6651
law 6654
subst 6653 6299 6282 6537 6655
= 6481 1
+ 717 6168
spec 6632 6168 6633
= 6481 5000
spec 6535 5 6536
refl 4326
law 6662
subst 6660 4325 6168 6661 6663
subst 6657 6658 6619 6659 6664
subst 6611 4326 6619 6665 6613
subst 6483 6651 6620 6656 6666
subst 6483 6620 6617 6650 6667
subst 6618 6480 6617 6668 6613
+ 6616 6168
+ 6497 998
+ 6671 6621
= 6672 1
+ 6282 6619
+ 6497 6629
+ 6497 1
+ 6621 6676
= 6675 6677
* 142 4811
+ 6679 8
+ 6679 1
+ 5 6681
= 6680 6682
all 6683
spec 34 6282 1184
spec 6684 6168 6685
spec 6678 717 6686
+ 6282 6658
+ 998 6621
+ 6497 6689
= 6690 6676
refl 6688
law 6692
subst 6691 6658 6619 6659 6693
+ 6671 1
+ 6497 5000
= 6695 6696
+ 6679 5
+ 6698 1
= 6699 6680
all 6700
spec 23 6282 1184
spec 6701 717 6702
spec 6697 6168 6703
subst 6673 6688 6674 6694 6704
subst 6673 6674 6617 6687 6705
+ 6616 4325
+ 6671 6472
= 6708 6695
refl 6707
law 6710
subst 6709 4325 6168 6661 6711
+ 1 6472
= 6478 6713
= 6477 1
= 6477 5000
refl 6475
law 6717
subst 6716 6299 6282 6537 6718
subst 6715 6625 6616 6634 6719
refl 6476
law 6721
subst 6714 6475 6616 6720 6722
subst 6479 6707 6670 6712 6723
subst 6479 6670 6617 6706 6724
subst 6479 6617 6480 6669 6725
subst 6479 6480 6464 6615 6726
= 6473 6713
refl 6469
law 6729
subst 6728 6468 6475 1184 6730
subst 6474 6476 6464 6727 6731
+ 6209 998
+ 6168 6733
= 1 6473
+ 6733 6168
* 142 3504
+ 6737 1222
+ 6738 6621
= 6739 1
+ 6168 998
+ 6209 6741
+ 6737 6629
+ 6737 1
+ 6621 6744
= 6743 6745
* 717 4811
+ 6747 8
+ 6747 1
+ 5 6749
= 6748 6750
all 6751
spec 34 6209 1184
spec 6752 6168 6753
spec 6746 998 6754
+ 998 6168
+ 6209 6756
+ 1222 6621
+ 6737 6758
= 6759 6744
+ 1222 1
+ 1 1222
= 6761 6762
spec 15 998 1184
spec 6763 6168 6764
refl 6757
law 6766
subst 6760 6756 6741 6765 6767
+ 6738 1
+ 6737 6761
= 6769 6770
+ 6747 5
+ 6772 1
= 6773 6748
all 6774
spec 23 6209 1184
spec 6775 998 6776
spec 6771 6168 6777
subst 6740 6757 6742 6768 6778
subst 6740 6742 6734 6755 6779
+ 6733 4325
+ 6738 6472
= 6782 6769
refl 6781
law 6784
subst 6783 4325 6168 6661 6785
= 6471 1
+ 998 6209
spec 6763 6209 6764
= 6471 6761
spec 6535 127 6536
refl 6468
law 6792
subst 6790 1802 6209 6791 6793
subst 6787 6788 6733 6789 6794
subst 6728 6468 6733 6795 6730
subst 6474 6781 6736 6786 6796
subst 6474 6736 6734 6780 6797
subst 6735 6469 6734 6798 6730
+ 6168 6209
+ 998 6800
+ 6621 6737
+ 1222 6802
= 6803 1
+ 6168 6788
+ 1222 6737
+ 6621 6806
= 6807 6629
refl 6805
law 6809
subst 6808 6788 6733 6789 6810
+ 1222 6629
+ 6621 6761
= 6812 6813
+ 3504 8
+ 3504 1
+ 5 6816
= 6815 6817
all 6818
spec 34 998 1184
spec 6819 6168 6820
spec 6814 6209 6821
subst 6804 6805 6734 6811 6822
= 6455 6761
= 6454 1
* 1222 6525
+ 17 142
* 3504 6827
= 6828 1
+ 4325 1802
+ 6472 6470
= 6831 1
+ 6168 1802
+ 6621 6470
= 6834 6629
refl 6833
law 6836
subst 6835 1802 6209 6791 6837
+ 1 6470
= 6831 6839
refl 6830
law 6841
subst 6840 4325 6168 6661 6842
subst 6832 6833 6800 6838 6843
* 3504 25
+ 6472 4348
= 6845 6846
spec 6554 5 6555
spec 6847 127 6848
subst 6829 6830 6800 6844 6849
= 6454 4348
spec 6148 5 6149
refl 6461
law 6853
subst 6851 150 6525 6852 6854
subst 6825 6826 6800 6850 6855
refl 6462
law 6857
subst 6824 6461 6800 6856 6858
subst 6467 6801 6734 6823 6859
subst 6467 6734 6469 6799 6860
subst 6467 6469 6464 6732 6861
mp 6465 6466 6862
intro 6863
mp 6459 6460 6864
intro 6865
mp 6453 1184 6866
intro 6867
gen 6868
mp 6100 1184 6869
intro 6870
dne 6871
mp 6442 1184 6872
intro 6873
gen 6874
mp 6103 1184 6875
intro 6876
dne 6877
mp 6434 1184 6878
intro 6879
gen 6880
mp 724 1184 6881
intro 6882
dne 6883
mp 6427 1184 6884
intro 6885
gen 6886
mp 727 1184 6887
intro 6888
dne 6889
intro 6890
intro 6891
gen 6892
gen 6893
gen 6894
gen 6895
mp 750 6420 6896
intro 6897
+ 127 161
= 753 6899
imp 6900 89
all 6901
imp 6902 89
= 753 161
imp 6904 89
all 6905
imp 6906 89
+ 142 5
= 720 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 2615
imp 3580 6913
= 2111 18
imp 6915 89
all 6916
imp 6917 89
= 2111 17
imp 6919 89
all 6920
imp 6921 89
imp 6918 6922
imp 2619 6923
all 6924
spec 703 127 1184
spec 6925 17 6926
spec 6914 163 6927
= 163 163
spec 6905 5 1184
refl 163
law 6931
mp 6929 6930 6932
intro 6933
mp 6907 6928 6934
= 342 705
spec 6901 1 1184
= 751 1
= 1 6899
refl 705
law 6940
subst 6939 705 706 1184 6941
+ 0 751
= 1 6943
= 6943 1
+ 0 1302
spec 3 1302 1184
= 6943 2
refl 706
law 6949
subst 6948 342 1302 2028 6950
subst 6945 6946 1302 6947 6951
subst 6944 706 1302 6952 6950
subst 6938 1302 706 6953 2028
subst 6938 706 705 6942 6954
mp 6936 6937 6955
intro 6956
mp 6903 6935 6957
mp 778 1184 6958
intro 6959
gen 6960
mp 709 1184 6961
intro 6962
dne 6963
mp 346 1184 6964
intro 6965
gen 6966
mp 712 1184 6967
intro 6968
dne 6969
intro 6970
gen 6971
gen 6972
mp 716 6898 6973
intro 6974
+ 5 17
= 342 6976
imp 6977 89
all 6978
imp 6979 89
= 753 18
imp 6981 89
all 6982
imp 6983 89
imp 6984 3104
imp 3100 6985
= 720 18
imp 6987 89
all 6988
imp 6989 89
imp 6990 3580
imp 3576 6991
all 6992
spec 698 17 1184
spec 6993 1 6994
spec 6986 5 6995
mp 350 6996 1184
spec 4604 1 4605
subst 3104 8 13 6998 1184
mp 6980 6997 6999
intro 7000
intro 7001
gen 7002
gen 7003
gen 7004
mp 704 6975 7005
intro 7006
+ 127 17
= 753 7008
imp 7009 89
all 7010
= 720 127
imp 7012 89
all 7013
imp 7014 89
+ 142 127
+ 7016 1
= 7017 142
imp 7018 89
all 7019
imp 7020 89
spec 102 142 1184
subst 2619 0 17 1419 7022
intro 7023
= 128 0
imp 7025 89
all 7026
imp 7027 89
spec 568 17 1184
+ 127 142
+ 7030 1
+ 0 142
= 7031 7032
imp 7033 89
all 7034
imp 7035 89
+ 6908 1
+ 0 5
= 7037 7038
imp 7039 89
all 7040
imp 7041 89
= 143 0
imp 7043 89
all 7044
imp 7045 89
imp 7042 7046
+ 717 5
+ 7048 1
= 7049 18
imp 7050 89
all 7051
imp 7052 89
= 4995 17
imp 7054 89
all 7055
imp 7056 89
imp 7053 7057
all 7058
spec 181 17 1184
spec 7059 0 7060
spec 7047 127 7061
= 7017 7032
imp 7063 89
all 7064
imp 7065 89
= 7031 7016
imp 7067 89
all 7068
imp 7069 89
+ 142 717
+ 7071 1
+ 717 142
= 7072 7073
imp 7074 89
all 7075
imp 7076 89
+ 7073 1
= 7078 5
imp 7079 89
all 7080
imp 7081 89
= 7072 5
imp 7083 89
all 7084
imp 7085 89
imp 7082 7086
imp 7077 7087
+ 0 127
+ 717 998
+ 7090 1
= 7091 17
imp 7092 89
all 7093
imp 7094 89
= 7091 5
imp 7096 89
all 7097
imp 7098 89
imp 123 7099
imp 7095 7100
all 7101
+ 17 127
spec 140 7103 1184
spec 7102 7008 7104
spec 7088 7089 7105
= 7103 7008
= 7030 1
imp 7108 7086
spec 125 7103 1184
spec 7109 7008 7110
= 1 7016
spec 6148 17 6149
refl 7008
law 7114
subst 7112 7008 7103 7113 7115
mp 7107 7111 7116
mp 7070 7106 7117
= 143 7032
imp 7119 89
all 7120
imp 7121 89
= 7078 717
imp 7123 89
all 7124
imp 7125 89
= 4995 5
imp 7127 89
all 7128
imp 7129 89
imp 7130 7082
imp 7126 7131
+ 998 717
+ 7133 1
= 7134 17
imp 7135 89
all 7136
imp 7137 89
= 7134 5
imp 7139 89
all 7140
imp 7141 89
imp 123 7142
imp 7138 7143
all 7144
spec 140 7008 1184
spec 7145 127 7146
spec 7132 7089 7147
mp 7021 7148 1184
= 127 7089
imp 1976 7130
spec 125 127 1184
spec 7151 7089 7152
= 1 7032
spec 3 127 1184
refl 7089
law 7156
subst 7154 7089 127 7155 7157
mp 7150 7153 7158
mp 7122 7149 7159
mp 7066 7118 7160
mp 7036 7062 7161
mp 7028 7029 7162
mp 623 7024 7163
intro 7164
= 4749 142
imp 7166 89
all 7167
imp 7168 89
= 7017 718
imp 7170 89
all 7171
imp 7172 89
= 7078 1644
imp 7174 89
all 7175
imp 7176 89
+ 1644 1
= 7178 5
imp 7179 89
all 7180
imp 7181 89
imp 7182 7082
imp 7177 7183
spec 7145 753 7146
spec 7184 127 7185
= 7008 753
= 7016 1
imp 7188 7082
spec 125 7008 1184
spec 7189 753 7190
= 1 718
refl 753
law 7193
subst 7192 753 7008 1184 7194
mp 7187 7191 7195
mp 7173 7186 7196
= 4533 142
imp 7198 89
all 7199
imp 7200 89
= 4749 1135
imp 7202 89
all 7203
imp 7204 89
= 7178 1315
imp 7206 89
all 7207
imp 7208 89
+ 1315 1
= 7210 5
imp 7211 89
all 7212
imp 7213 89
imp 7214 7182
imp 7209 7215
+ 1802 1
= 7217 17
imp 7218 89
all 7219
imp 7220 89
= 7217 5
imp 7222 89
all 7223
imp 7224 89
imp 123 7225
imp 7221 7226
all 7227
spec 140 753 1184
spec 7228 751 7229
spec 7216 127 7230
= 4995 717
imp 7232 89
all 7233
imp 7234 89
= 5000 998
imp 7236 89
all 7237
imp 7238 89
= 7178 1387
imp 7240 89
all 7241
imp 7242 89
imp 123 7243
imp 7239 7244
= 6761 1222
imp 7246 89
all 7247
imp 7248 89
+ 6299 1
= 7250 4325
imp 7251 89
all 7252
imp 7253 89
imp 123 7254
imp 7249 7255
all 7256
= 6816 127
imp 7258 89
all 7259
imp 7260 89
+ 6472 1
= 7262 163
imp 7263 89
all 7264
imp 7265 89
imp 123 7266
imp 7261 7267
all 7268
all 7269
spec 172 142 1184
spec 7270 142 7271
spec 7257 1 7272
spec 7245 5 7273
spec 107 142 1184
mp 7235 7274 7275
imp 136 89
= 8 127
imp 7278 89
all 7279
imp 7280 89
imp 7277 7281
spec 221 5 1184
spec 7282 1 7283
mp 215 7284 1184
mp 219 7276 7285
mp 7205 7231 7286
= 751 127
= 1135 1
imp 7289 7214
spec 125 751 1184
spec 7290 127 7291
mp 7288 7292 1184
mp 7201 7287 7293
mp 7169 7197 7294
mp 7021 7165 7295
mp 7015 1184 7296
intro 7297
= 2111 142
imp 7299 89
all 7300
imp 7301 89
spec 7300 1 1184
= 4306 7016
+ 1 1387
= 7305 5131
= 1387 142
imp 7306 7307
+ 1 6299
= 7309 13
= 6299 5
imp 7310 7311
all 7312
spec 46 720 1184
spec 7313 127 7314
spec 7308 142 7315
= 5795 1
+ 1135 720
+ 1315 1387
= 7319 1
* 717 25
* 998 150
= 7322 1
= 7322 2111
refl 7321
law 7325
subst 7324 25 5 1184 7326
subst 7323 718 7016 1184 7327
= 1 7322
* 998 128
+ 1315 2111
= 7330 7331
* 1222 8
+ 4325 4204
= 7333 7334
all 7335
spec 74 717 1184
spec 7336 17 7337
spec 7332 1 7338
subst 7329 7321 7318 7339 7326
subst 7320 7321 7016 7328 7340
= 5795 7305
= 1 1315
refl 1135
law 7344
subst 7343 1135 142 1184 7345
refl 4306
law 7347
subst 7342 142 1135 7346 7348
subst 7317 7318 7016 7341 7349
mp 7304 7316 7350
mp 7012 7303 7351
intro 7352
mp 7302 1184 7353
intro 7354
gen 7355
mp 122 1184 7356
intro 7357
dne 7358
mp 7015 1184 7359
intro 7360
mp 215 7298 7361
intro 7362
dne 7363
mp 7015 1184 7364
intro 7365
gen 7366
mp 7011 1184 7367
intro 7368
dne 7369
mp 3100 1184 7370
intro 7371
gen 7372
mp 345 1184 7373
intro 7374
dne 7375
intro 7376
intro 7377
gen 7378
gen 7379
gen 7380
mp 699 7007 7381
intro 7382
mp 674 1184 1184
intro 7384
intro 7385
mp 676 1184 7386
intro 7387
dne 7388
mp 275 1184 1184
intro 7390
intro 7391
mp 673 7389 7392
intro 7393
dne 7394
mp 275 1184 7395
mp 676 1184 3143
intro 7397
dne 7398
mp 518 1184 7399
imp 668 518
imp 791 7401
all 7402
imp 7403 89
imp 2611 7404
imp 7405 89
imp 7406 89
imp 3114 7407
mp 7406 1184 1184
intro 7409
intro 7410
mp 7408 1184 7411
intro 7412
dne 7413
mp 7403 1184 1184
intro 7415
intro 7416
mp 7405 7414 7417
intro 7418
dne 7419
spec 7402 1 7420
mp 668 7421 1184
mp 518 7422 1184
intro 7423
intro 7424
gen 7425
mp 680 7400 7426
intro 7427
mp 683 7396 7428
intro 7429
intro 7430
gen 7431
gen 7432
gen 7433
mp 690 7383 7434
intro 7435
imp 641 89
all 7437
imp 7438 89
imp 4529 89
all 7440
imp 7441 89
spec 7440 1 1184
imp 825 4529
imp 886 4556
all 7445
imp 4652 4583
all 7447
all 7448
spec 645 127 1184
spec 7449 17 7450
spec 7446 5 7451
spec 7444 1 7452
mp 613 7453 1184
mp 641 7443 7454
intro 7455
mp 7442 1184 7456
intro 7457
gen 7458
mp 615 1184 7459
intro 7460
dne 7461
mp 7439 1184 7462
intro 7463
gen 7464
mp 618 5585 7465
intro 7466
dne 7467
mp 662 1184 7468
intro 7469
= 5 5
imp 206 7471
+ 59 17
= 7473 17
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 201 7478
imp 7479 89
imp 254 7480
imp 7481 89
imp 7472 7482
imp 7483 89
spec 660 5 1184
intro 1528
mp 7472 1184 7486
mp 7481 7487 5648
intro 7488
mp 7484 7485 7489
intro 7490
mp 662 1184 7491
intro 7492
mp 207 7470 7493
intro 7494
dne 7495
gen 7496
gen 7497
mp 664 7436 7498
intro 7499
mp 625 1184 5681
mp 608 1184 5675
spec 632 5 1184
mp 612 1184 4667
intro 7504
dne 7505
mp 610 7503 7506
intro 7507
mp 634 7502 7508
intro 7509
intro 7510
mp 638 7501 7511
intro 7512
intro 7513
gen 7514
gen 7515
gen 7516
gen 7517
mp 646 7500 7518
intro 7519
spec 580 1 1184
mp 254 7521 1184
imp 4440 89
all 7523
imp 7524 89
imp 4453 89
all 7526
imp 7527 89
subst 523 5 208 1184 1528
+ 5032 5
= 7530 142
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 2555 7535
imp 7536 89
imp 7537 89
all 7538
spec 603 1 1184
spec 602 17 7540
+ 5044 1
= 7542 717
imp 7543 89
imp 4083 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
= 7 848
imp 7553 89
all 7554
imp 7555 89
+ 853 1
= 7557 998
imp 7558 89
imp 7556 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
spec 7565 1 1184
imp 3228 7532
imp 7569 89
spec 7547 5 1184
mp 3228 1184 1184
mp 7531 7572 1184
intro 7573
mp 7570 7571 7574
intro 7575
mp 7549 7568 7576
intro 7577
mp 7567 1184 7578
intro 7579
gen 7580
mp 7533 1184 7581
intro 7582
dne 7583
intro 7584
mp 7534 1184 1184
intro 7586
intro 7587
mp 7536 1184 7588
intro 7589
dne 7590
mp 7534 7585 7591
intro 7592
mp 2555 1184 1184
intro 7594
intro 7595
mp 7536 1184 7596
intro 7597
dne 7598
mp 2555 7593 7599
intro 7600
mp 7537 7601 1184
mp 7552 1184 7602
intro 7603
gen 7604
mp 7539 7541 7605
intro 7606
dne 7607
subst 7528 208 5 7529 7608
mp 7525 1184 7609
intro 7610
gen 7611
mp 211 7522 7612
intro 7613
dne 7614
intro 7615
gen 7616
gen 7617
mp 622 7520 7618
intro 7619
= 592 183
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 590 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 602 7630
all 7631
= 7530 0
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 2555 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
ind 602
+ 58 0
= 7644 0
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 585 7649
imp 7650 89
spec 7640 0 1184
spec 585 1 1184
mp 585 1184 7653
* 208 0
+ 7655 0
= 7656 0
spec 7646 0 1184
* 6 0
+ 7659 0
= 7660 1
mul0 208
law 7662
add0 7655
law 7664
subst 7661 7655 0 7663 7665
mp 7657 7658 7666
intro 7667
mp 7648 7654 7668
intro 7669
mp 7651 7652 7670
intro 7671
mp 7642 7643 7672
+ 856 5
= 7674 406
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 4083 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
mp 596 1184 1184
intro 7685
intro 7686
mp 598 1184 7687
intro 7688
dne 7689
* 848 1
+ 7691 5
= 7692 446
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7556 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 6 406
imp 7703 89
s 183
+ 7705 1
= 7706 446
imp 7707 89
all 7708
imp 7709 89
+ 856 183
= 7711 406
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7710 7716
imp 7717 89
spec 7700 6 1184
= 184 446
imp 7720 89
all 7721
imp 7722 89
= 183 1
imp 7724 89
= 412 5
imp 7726 89
all 7727
imp 7728 89
imp 7725 7729
imp 2587 7730
spec 225 6 1184
spec 7731 406 7732
mp 7723 7733 1184
mp 7704 7734 1184
mp 7710 1184 7735
+ 591 6
= 7737 183
spec 7713 1 1184
+ 853 183
= 7740 1
s 592
+ 853 17
s 7743
= 7744 208
refl 7742
law 7746
subst 7745 592 17 1184 7747
addS 591 5
law 7749
subst 7741 7742 183 7748 7750
mp 7738 7739 7751
intro 7752
mp 7715 7736 7753
intro 7754
mp 7718 7719 7755
intro 7756
mp 7702 1184 7757
intro 7758
+ 856 0
= 7760 406
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 4950 7765
imp 7766 89
spec 7700 0 1184
spec 585 127 1184
mp 4950 1184 7769
* 406 208
+ 7771 0
= 7772 183
spec 7762 208 1184
+ 5462 0
= 7775 1
+ 591 406
= 5305 1
+ 64 1
+ 64 183
= 7779 7780
= 1 446
= 1 183
refl 6
law 7784
subst 7783 6 406 1184 7785
refl 406
law 7787
subst 7782 406 6 7786 7788
+ 58 6
refl 7790
law 7791
subst 7781 6 406 7789 7792
subst 7778 7737 183 7751 7793
mulS 406 1
law 7795
add0 7771
law 7797
subst 7776 7771 7777 7796 7798
subst 7776 7777 183 7794 7799
mp 7773 7774 7800
intro 7801
mp 7764 7770 7802
intro 7803
mp 7767 7768 7804
intro 7805
mp 7702 1184 7806
intro 7807
mp 7704 7759 7808
intro 7809
dne 7810
mp 7702 1184 7811
intro 7812
gen 7813
mp 595 7690 7814
intro 7815
dne 7816
intro 7817
mp 590 1184 1184
intro 7819
intro 7820
mp 598 1184 7821
intro 7822
dne 7823
mp 590 7818 7824
mp 7684 1184 7825
intro 7826
gen 7827
mp 601 1184 7828
intro 7829
dne 7830
intro 7831
gen 7832
mp 7632 7673 7833
gen 7834
mp 604 7620 7835
intro 7836
gen 5671
mp 586 7837 7838
intro 7839
spec 213 1 1184
mp 207 7841 5646
intro 7842
gen 7843
mp 581 7840 7844
intro 7845
mp 102 1184 3752
spec 92 1 1184
mp 92 1184 7848
intro 1184
intro 7850
gen 7851
mp 572 7849 7852
intro 7853
mp 575 7847 7854
intro 7855
gen 7856
mp 579 7846 7857
intro 7858
spec 229 1 1184
spec 228 0 7860
mp 567 7861 1184
mp 112 7862 2336
intro 7863
gen 7864
mp 569 7859 7865
intro 7866
= 753 820
imp 7868 89
all 7869
imp 7870 89
* 127 64
= 7872 69
spec 7869 64 1184
* 142 2129
= 7875 1
* 342 5
* 751 17
= 7878 1378
refl 7877
law 7880
subst 7879 342 17 1184 7881
= 1 7878
spec 2046 5 2049
subst 7883 7877 7872 7884 7881
subst 7876 7877 69 7882 7885
mp 7873 7874 7886
intro 7887
mp 7871 1184 7888
intro 7889
gen 7890
mp 345 1184 7891
intro 7892
dne 7893
intro 7894
gen 7895
gen 7896
gen 7897
mp 564 7867 7898
intro 7899
imp 329 555
all 7901
all 7902
imp 2555 555
spec 7902 208 1184
spec 7904 1 7905
mp 2551 7906 2559
gen 7907
intro 7908
all 7904
imp 7902 7910
all 7911
imp 2569 555
all 7913
ind 7902
mp 7914 7915 2600
spec 340 1 1184
= 51 1
imp 7918 89
imp 7919 271
imp 254 7920
spec 225 51 1184
spec 7921 1 7922
mp 254 7923 2341
refl 51
law 7925
subst 276 51 1 1184 7926
mp 276 1184 7927
intro 7928
mp 7919 7924 7929
mp 271 7917 7930
mp 285 7931 1184
imp 2605 89
imp 608 555
spec 7934 1 1184
mp 329 7935 1184
imp 271 7919
spec 204 51 1184
spec 7937 1 7938
mp 271 7939 1184
subst 278 1 51 1184 1836
mp 7918 7940 7941
intro 7942
mp 277 7936 7943
imp 668 89
imp 284 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
spec 7948 1 1184
imp 350 308
imp 2611 7952
spec 354 1 1184
spec 353 5 7954
spec 7953 17 7955
mp 275 7956 1184
mp 2611 7957 1184
mp 518 3149 7958
intro 7959
mp 2603 7951 7960
intro 7961
intro 7962
mp 550 1184 7392
intro 7964
dne 7965
mp 275 7963 7966
intro 7967
mp 550 1184 3151
intro 7969
dne 7970
mp 284 7968 7971
intro 7972
mp 551 7973 1184
mp 7950 1184 7974
intro 7975
gen 7976
mp 553 7944 7977
intro 7978
dne 7979
intro 7980
mp 329 1184 1184
intro 7982
intro 7983
mp 331 1184 7984
intro 7985
dne 7986
mp 329 7981 7987
intro 7988
mp 271 1184 1184
intro 7990
intro 7991
mp 331 1184 7992
intro 7993
dne 7994
mp 271 7989 7995
intro 7996
mp 332 1184 1184
intro 7998
intro 7999
mp 334 1184 8000
intro 8001
dne 8002
mp 332 7997 8003
intro 8004
mp 334 1184 7392
intro 8006
dne 8007
mp 275 8005 8008
intro 8009
mp 335 8010 1184
mp 7933 1184 8011
intro 8012
gen 8013
mp 337 7932 8014
intro 8015
dne 8016
mp 554 1184 8017
intro 8018
imp 92 89
imp 284 8020
imp 8021 89
spec 552 1 1184
mp 92 3149 7848
intro 8024
mp 8022 8023 8025
intro 8026
mp 554 1184 8027
intro 8028
mp 285 8019 8029
intro 8030
dne 8031
mp 554 1184 8032
intro 8033
* 266 1
= 8035 5
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 549 8040
imp 8041 89
spec 552 266 1184
mp 549 1184 1184
spec 102 266 1184
subst 8039 0 1 1837 8045
mp 8039 8044 8046
intro 8047
mp 8042 8043 8048
intro 8049
mp 554 1184 8050
intro 8051
mp 207 8034 8052
intro 8053
dne 8054
intro 8055
intro 8056
imp 819 555
spec 8058 1 1184
mp 608 8059 3237
intro 8060
gen 8061
mp 7902 8057 8062
intro 8063
gen 8064
intro 8065
gen 8066
mp 7912 7916 8067
mp 7903 7909 8068
mp 556 7900 8069
intro 8070
= 8 51
imp 8072 89
all 8073
imp 8074 89
imp 542 89
imp 8075 8076
imp 271 8077
all 8078
s 266
+ 8080 1
* 266 266
= 8081 8082
imp 8083 89
all 8084
imp 8085 89
= 8081 380
imp 8087 89
all 8088
imp 8089 89
imp 219 8076
imp 271 8091
all 8092
imp 8093 549
imp 8090 8094
imp 538 8095
spec 533 266 1184
spec 8096 51 8097
+ 266 0
= 8099 266
spec 536 0 1184
= 8099 1
+ 51 51
= 1 8103
= 8103 1
s 2804
= 8106 208
refl 8106
law 8108
subst 8107 2804 51 2808 8109
addS 51 0
law 8111
subst 8105 8106 266 8110 8112
refl 8103
law 8114
subst 8104 8103 266 8113 8115
refl 266
law 8117
subst 543 266 8103 8116 8118
+ 8103 0
add0 8103
law 8121
+ 1 0
= 8099 8123
refl 8099
law 8125
subst 8124 266 8103 8116 8126
subst 8102 8120 8103 8122 8127
subst 8102 8103 266 8119 8128
mp 8100 8101 8129
intro 8130
mp 538 8098 8131
+ 8080 51
= 8133 8082
spec 8084 51 1184
= 8133 1
+ 51 8103
+ 51 8137
= 1 8082
= 8082 1
* 8103 8103
= 8141 1
+ 8103 8103
+ 8103 1
+ 51 246
= 8144 8145
+ 51 5
+ 8147 1
+ 51 8
= 8148 8149
all 8150
spec 23 51 1184
spec 8151 51 8152
spec 8146 8103 8153
* 51 8103
+ 8155 8155
= 8156 1
+ 8103 8155
= 8158 8144
= 8155 1
+ 362 362
= 8161 1
+ 51 362
= 8163 246
spec 56 51 1184
refl 8163
law 8166
subst 8164 362 51 8165 8167
+ 1 362
= 8161 8169
refl 8161
law 8171
subst 8170 362 51 8165 8172
subst 8162 8163 8103 8168 8173
* 51 246
+ 362 55
= 8175 8176
* 51 8
+ 2659 55
= 8178 8179
all 8180
spec 74 51 1184
spec 8181 51 8182
spec 8177 51 8183
subst 8160 8161 8103 8174 8184
refl 8158
law 8186
subst 8159 8155 8103 8185 8187
+ 1 8155
= 8156 8189
refl 8156
law 8191
subst 8190 8155 8103 8185 8192
subst 8157 8158 8143 8188 8193
* 8103 1
+ 55 55
= 8195 8196
* 8147 1
+ 55 59
= 8198 8199
all 8200
spec 80 51 1184
spec 8201 51 8202
spec 8197 8103 8203
subst 8142 8156 8143 8194 8204
subst 8142 8143 8138 8154 8205
* 8103 266
= 8207 8195
refl 8207
law 8209
subst 8208 266 8103 8116 8210
* 1 266
= 8082 8212
refl 8082
law 8214
subst 8213 266 8103 8116 8215
subst 8140 8207 8141 8211 8216
subst 8140 8141 8138 8206 8217
subst 8139 8082 8138 8218 8215
+ 8137 51
= 8220 1
+ 8103 51
+ 51 8222
= 8223 246
spec 8146 51 8153
refl 8223
law 8226
subst 8224 8222 8137 8225 8227
+ 8137 1
+ 51 8144
= 8229 8230
spec 8151 8103 8152
spec 8231 51 8232
subst 8221 8223 8138 8228 8233
+ 1 51
= 8133 8235
= 8080 1
s 8103
= 1 8222
= 8222 1
s 8120
= 8241 208
refl 8241
law 8243
subst 8242 8120 8103 8122 8244
addS 8103 0
law 8246
subst 8240 8241 8238 8245 8247
refl 8222
law 8249
subst 8239 8222 8238 8248 8250
= 8080 208
refl 8080
law 8253
subst 8252 266 8103 8116 8254
subst 8237 8238 8222 8251 8255
subst 8237 8222 8137 8225 8256
refl 8133
law 8258
subst 8236 8080 8137 8257 8259
subst 8136 8220 8138 8234 8260
subst 8136 8138 8082 8219 8261
mp 8134 8135 8262
intro 8263
mp 8086 8132 8264
= 267 51
imp 8266 89
all 8267
imp 8268 89
spec 196 51 1184
imp 123 271
imp 440 8271
all 8272
spec 140 266 1184
spec 8273 1 8274
spec 8272 51 8275
mp 271 8276 1184
mp 8075 8277 1184
mp 8269 8270 8278
intro 8279
intro 8280
intro 8281
gen 8282
mp 8079 8265 8283
mp 549 8071 8284
intro 8285
= 386 142
imp 8287 89
all 8288
imp 8289 89
= 447 380
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8290 8295
imp 8296 89
imp 8297 123
all 8298
imp 8299 519
imp 271 8300
all 8301
imp 8302 89
imp 440 8303
imp 8304 89
imp 529 8305
imp 8305 529
imp 8307 89
imp 8306 8308
spec 513 5 1184
mp 8307 1184 1184
intro 8311
intro 8312
mp 8309 8310 8313
intro 8314
dne 8315
mp 440 1184 1184
imp 7281 7945
imp 271 8318
spec 8319 1 1184
mp 271 8320 1184
imp 2587 89
imp 8322 7281
spec 375 5 1184
spec 8323 1 8324
imp 8297 89
all 8326
spec 428 17 1184
= 447 142
imp 8329 89
all 8330
imp 8331 89
spec 196 127 1184
* 406 406
+ 8334 1
= 8335 142
imp 8336 89
all 8337
imp 8338 89
= 447 8334
imp 8340 89
all 8341
imp 8342 89
* 446 446
= 5039 8344
imp 8345 89
all 8346
imp 8347 89
+ 8344 1
= 8349 5
imp 8350 89
all 8351
imp 8352 89
imp 8353 5199
imp 8348 8354
= 5095 17
imp 8356 89
all 8357
imp 8358 89
= 5095 5
imp 8360 89
all 8361
imp 8362 89
imp 123 8363
imp 8359 8364
all 8365
* 183 183
spec 140 406 1184
spec 8366 8367 8368
spec 8355 127 8369
mp 8343 8370 1184
= 8335 377
imp 8372 89
all 8373
imp 8374 89
= 8349 478
imp 8376 89
all 8377
imp 8378 89
= 479 5
imp 8380 89
all 8381
imp 8382 89
imp 8383 8353
imp 8379 8384
* 848 848
+ 8386 1
= 8387 17
imp 8388 89
all 8389
imp 8390 89
= 8387 5
imp 8392 89
all 8393
imp 8394 89
imp 123 8395
imp 8391 8396
all 8397
spec 140 8367 1184
spec 8398 1089 8399
spec 8385 127 8400
= 447 17
imp 8402 89
all 8403
imp 8404 89
= 8349 69
imp 8406 89
all 8407
imp 8408 89
imp 4954 8409
imp 8405 8410
= 5039 127
imp 8412 89
all 8413
imp 8414 89
= 5346 163
imp 8416 89
all 8417
imp 8418 89
imp 123 8419
imp 8415 8420
all 8421
= 5095 127
imp 8423 89
all 8424
imp 8425 89
= 5417 163
imp 8427 89
all 8428
imp 8429 89
imp 123 8430
imp 8426 8431
all 8432
all 8433
spec 172 183 1184
spec 8434 1 8435
spec 8422 183 8436
spec 8411 1 8437
imp 136 4954
imp 451 8439
= 5039 17
imp 8441 89
all 8442
imp 8443 89
imp 123 5199
imp 8444 8445
all 8446
spec 140 183 1184
spec 8447 5 8448
spec 8440 1 8449
mp 2583 8450 1184
= 386 717
imp 8452 89
all 8453
imp 8454 89
= 5039 380
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8455 8460
imp 8461 89
imp 8462 136
spec 8463 1 1184
mp 8297 8464 1184
mp 123 8451 8465
mp 2587 8438 8466
mp 2587 8467 8466
mp 8375 8401 8468
mp 8290 1184 1184
intro 8470
intro 8471
mp 8296 1184 8472
intro 8473
dne 8474
mp 8290 8469 8475
mp 8339 8371 8476
mp 8332 8333 8477
mp 89 1184 8478
intro 8479
gen 8480
mp 8327 8328 8481
intro 8482
dne 8483
intro 8484
mp 373 8325 8485
mp 219 8321 8486
mp 518 8487 1184
intro 8488
intro 8489
intro 8490
gen 8491
mp 8302 8317 8492
intro 8493
mp 8305 8316 8494
intro 8495
intro 8496
intro 8497
gen 8498
gen 8499
mp 534 8286 8500
intro 8501
mp 283 1184 7992
intro 8503
dne 8504
mp 271 1184 8505
imp 495 89
all 8507
spec 428 5 1184
imp 2713 89
imp 2587 285
imp 2668 8511
imp 350 8512
spec 444 5 1184
spec 8513 17 8514
mp 2611 8515 1184
mp 440 8516 1184
imp 201 2587
imp 5016 8518
imp 123 4954
imp 8405 8520
all 8521
spec 140 6 1184
spec 8522 208 8523
spec 8519 17 8524
imp 136 3232
spec 190 5 1184
spec 8526 1 8527
imp 8297 136
spec 8529 1 1184
mp 495 8530 1184
mp 123 8528 8531
mp 188 8525 8532
imp 8297 819
spec 476 17 1184
mp 2668 8535 2719
spec 8534 1 8536
mp 495 8537 1184
mp 608 8533 8538
mp 3219 8517 8539
mp 8510 8540 1184
mp 89 1184 8541
intro 8542
gen 8543
mp 8508 8509 8544
intro 8545
dne 8546
intro 8547
intro 8548
intro 8549
gen 8550
mp 505 8506 8551
intro 8552
intro 8553
mp 509 1184 8554
mp 271 7917 1184
mp 285 8556 1184
imp 8462 123
all 8558
imp 8559 7945
imp 271 8560
spec 8561 1 1184
spec 313 1 1184
spec 312 17 8563
= 64 17
spec 516 5 1184
= 2129 1
= 1 69
= 70 1378
spec 66 5 1184
spec 8569 1 8570
refl 59
law 8572
subst 8568 59 64 8571 8573
subst 8567 59 17 1184 8574
mp 8565 8566 8575
intro 8576
mp 518 8564 8577
mp 2668 2821 1184
mp 629 2791 8579
mp 2263 8580 1419
intro 8581
mp 984 8578 8582
mp 206 8583 2338
intro 8584
mp 2228 2337 8585
mp 254 7923 8586
imp 2587 889
spec 204 5 1184
spec 8588 17 8589
mp 3219 8590 1184
spec 53 5 1184
subst 4018 51 1 7941 8592
subst 8568 59 5 8593 8573
subst 888 59 17 1184 8594
mp 926 8591 8595
intro 8596
mp 276 8597 7927
intro 8598
mp 7919 8587 8599
mp 271 8562 8600
= 479 142
imp 8602 89
all 8603
imp 8604 89
= 1241 717
imp 8606 89
all 8607
imp 8608 89
imp 8609 8463
= 479 998
imp 8611 89
all 8612
imp 8613 89
= 386 998
imp 8615 89
all 8616
imp 8617 89
= 5095 380
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8618 8623
imp 8624 89
imp 8625 123
imp 8614 8626
all 8627
spec 499 127 1184
spec 8628 5 8629
spec 8610 1 8630
all 823
imp 8632 89
= 479 820
imp 8634 89
all 8635
imp 8636 89
= 1241 872
imp 8638 89
all 8639
imp 8640 89
= 4631 5
imp 8642 89
all 8643
imp 8644 89
= 1241 5
imp 8646 89
all 8647
imp 8648 89
imp 8645 8649
imp 8641 8650
= 1247 17
imp 8652 89
all 8653
imp 8654 89
imp 123 1251
imp 8655 8656
all 8657
spec 140 377 1184
spec 8658 69 8659
spec 8651 127 8660
= 128 142
imp 8662 89
all 8663
imp 8664 89
= 1241 751
imp 8666 89
all 8667
imp 8668 89
imp 136 8669
imp 8665 8670
= 143 717
imp 8672 89
all 8673
imp 8674 89
= 162 718
imp 8676 89
all 8677
imp 8678 89
imp 123 8679
imp 8675 8680
all 8681
= 4533 163
imp 8683 89
all 8684
imp 8685 89
imp 123 8686
imp 4999 8687
all 8688
all 8689
spec 172 5 1184
spec 8690 17 8691
spec 8682 5 8692
spec 8671 5 8693
imp 132 89
imp 4093 89
imp 8696 4066
spec 221 17 1184
spec 8697 5 8698
mp 8695 8699 1184
mp 965 8694 8700
mp 2664 8701 2745
mp 8637 8661 8702
= 69 127
imp 2730 8645
spec 125 69 1184
spec 8705 127 8706
mp 8704 8707 1184
mp 8633 8703 8708
mp 8605 8631 8709
mp 8297 8710 1184
intro 8711
gen 8712
mp 8299 8601 8713
mp 518 8714 8577
mp 89 1184 8715
intro 8716
all 8529
spec 8561 5 1184
mp 440 8719 1184
= 1241 142
imp 8721 89
all 8722
imp 8723 89
= 1247 717
imp 8725 89
all 8726
imp 8727 89
imp 8462 4093
imp 8728 8729
spec 8628 17 8629
spec 8730 1 8731
= 1241 820
imp 8733 89
all 8734
imp 8735 89
= 1247 872
imp 8737 89
all 8738
imp 8739 89
imp 8645 1251
imp 8740 8741
spec 1291 69 1294
spec 8742 127 8743
= 143 142
imp 8745 89
all 8746
imp 8747 89
= 1247 751
imp 8749 89
all 8750
imp 8751 89
imp 4093 8752
imp 8748 8753
= 4533 718
imp 8755 89
all 8756
imp 8757 89
imp 123 8758
imp 7235 8759
all 8760
= 5000 127
imp 8762 89
all 8763
imp 8764 89
= 7178 163
imp 8766 89
all 8767
imp 8768 89
imp 123 8769
imp 8765 8770
all 8771
all 8772
spec 172 17 1184
spec 8773 17 8774
spec 8761 17 8775
spec 8754 5 8776
spec 107 17 1184
mp 3965 8777 8778
mp 132 8779 1184
mp 8736 8744 8780
mp 8633 8781 8708
mp 8724 8732 8782
mp 8297 8783 1184
intro 8784
gen 8785
mp 8718 8720 8786
mp 2611 8787 1184
mp 89 1184 8788
intro 8789
mp 215 8717 8790
intro 8791
dne 8792
mp 89 1184 8793
intro 8794
gen 8795
mp 274 1184 8796
intro 8797
dne 8798
intro 8799
mp 329 8800 7987
intro 8801
mp 271 8802 7995
intro 8803
mp 332 8804 8003
intro 8805
mp 275 8806 8008
intro 8807
mp 335 8808 1184
mp 89 1184 8809
intro 8810
gen 8811
mp 337 8557 8812
intro 8813
dne 8814
intro 8815
dne 8816
intro 8817
mp 505 1184 1184
intro 8819
intro 8820
mp 507 1184 8821
intro 8822
dne 8823
mp 505 8818 8824
intro 8825
mp 507 1184 7992
intro 8827
dne 8828
mp 271 8826 8829
intro 8830
mp 508 8831 1184
intro 8832
mp 510 8555 8833
intro 8834
gen 8835
mp 514 8502 8836
intro 8837
spec 375 1 1184
spec 374 5 8839
= 488 127
imp 8841 89
all 8842
imp 8843 89
spec 196 17 1184
+ 380 1
= 8846 127
imp 8847 89
all 8848
imp 8849 89
= 447 8367
imp 8851 89
all 8852
imp 8853 89
+ 8367 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
imp 8859 4954
imp 8854 8860
* 208 208
spec 8447 8862 8448
spec 8861 17 8863
mp 492 1184 1184
intro 8865
intro 8866
mp 494 1184 8867
intro 8868
dne 8869
mp 492 8864 8870
= 8846 478
imp 8872 89
all 8873
imp 8874 89
= 8855 1217
imp 8876 89
all 8877
imp 8878 89
imp 8649 8859
imp 8879 8880
= 8335 17
imp 8882 89
all 8883
imp 8884 89
= 8335 5
imp 8886 89
all 8887
imp 8888 89
imp 123 8889
imp 8885 8890
all 8891
spec 140 8862 1184
spec 8892 377 8893
spec 8881 17 8894
= 8855 163
imp 8896 89
all 8897
imp 8898 89
imp 201 8899
imp 3219 8900
= 488 142
imp 8902 89
all 8903
imp 8904 89
* 406 17
+ 8906 1
= 8907 751
imp 8908 89
all 8909
imp 8910 89
imp 123 8911
imp 8905 8912
all 8913
* 446 17
+ 8915 1
= 8916 163
imp 8917 89
all 8918
imp 8919 89
imp 123 8920
imp 451 8921
all 8922
all 8923
spec 172 208 1184
spec 8924 5 8925
spec 8914 208 8926
spec 8901 5 8927
mp 329 8928 1184
mp 329 8929 1184
mp 8875 8895 8930
mp 483 8931 1184
mp 8850 8871 8932
mp 8844 8845 8933
intro 8934
mp 330 8840 8935
intro 8936
intro 8937
gen 8938
gen 8939
gen 8940
mp 500 8838 8941
intro 8942
imp 495 608
imp 2668 8944
spec 473 5 1184
spec 8945 1 8946
mp 440 8947 1184
mp 405 8948 1184
intro 8949
gen 8950
intro 8951
gen 8952
mp 477 8943 8953
intro 8954
imp 7277 608
spec 371 5 1184
spec 8956 1 8957
= 184 17
imp 8959 89
all 8960
imp 8961 89
spec 196 5 1184
= 479 17
imp 8964 89
all 8965
imp 8966 89
= 184 478
imp 8968 89
all 8969
imp 8970 89
= 488 1217
imp 8972 89
all 8973
imp 8974 89
imp 8649 2587
imp 8975 8976
spec 8522 377 8523
spec 8977 5 8978
spec 469 5 1184
mp 440 8980 1184
mp 8971 8979 8981
= 479 377
imp 8983 89
all 8984
imp 8985 89
= 1241 478
imp 8987 89
all 8988
imp 8989 89
imp 8383 8649
imp 8990 8991
spec 8658 1089 8659
spec 8992 5 8993
= 1241 69
imp 8995 89
all 8996
imp 8997 89
imp 136 8998
imp 132 8999
spec 8690 1 8691
spec 170 5 9001
spec 9000 1 9002
mp 123 9003 1184
mp 123 9004 1184
mp 8986 8994 9005
mp 398 1184 1184
intro 9007
intro 9008
mp 404 1184 9009
intro 9010
dne 9011
mp 398 9006 9012
mp 8967 8982 9013
mp 8962 8963 9014
intro 9015
mp 215 8958 9016
intro 9017
intro 9018
gen 9019
gen 9020
mp 474 8955 9021
intro 9022
s 2659
+ 9024 1
= 9025 377
imp 9026 89
all 9027
imp 9028 89
= 7 9024
imp 9030 89
all 9031
imp 9032 89
= 184 2686
imp 9034 89
all 9035
imp 9036 89
= 2687 5
imp 9038 89
all 9039
imp 9040 89
imp 9041 201
imp 9037 9042
s 55
spec 2590 9044 2591
spec 9043 1089 9045
= 208 9044
= 6 1
imp 9048 201
spec 125 208 1184
spec 9049 9044 9050
= 1 9024
= 9024 1
spec 15 1 1184
spec 14 51 9054
+ 5 51
= 1 9056
= 9056 1
s 8123
s 6065
= 9060 208
add0 1
law 9062
refl 9059
law 9064
subst 9061 8123 1 9063 9065
addS 1 0
law 9067
subst 9058 9059 208 9066 9068
refl 8235
law 9070
subst 9057 8235 208 9069 9071
= 9024 208
spec 56 1 1184
refl 9044
law 9075
subst 9073 55 1 9074 9076
subst 9053 208 8235 9072 9077
subst 9053 8235 246 9055 9078
subst 9052 9044 246 9079 9076
subst 9048 8235 246 9055 9072
subst 9048 246 9044 9080 9081
mp 9047 9051 9082
mp 9033 9046 9083
= 2687 478
imp 9085 89
all 9086
imp 9087 89
imp 8383 9041
imp 9088 9089
= 2674 17
imp 9091 89
all 9092
imp 9093 89
= 2674 5
imp 9095 89
all 9096
imp 9097 89
imp 123 9098
imp 9094 9099
all 9100
spec 140 9044 1184
spec 9101 1089 9102
spec 9090 1089 9103
= 2687 69
imp 9105 89
all 9106
imp 9107 89
imp 123 9108
imp 250 9109
imp 440 9110
spec 2704 1 2705
spec 2703 1 9112
spec 9111 1 9113
mp 271 9114 1184
spec 2817 1 2818
mp 2815 9116 2820
mp 271 9117 1184
mp 254 9115 9118
spec 107 1 1184
mp 107 9119 9120
mp 9029 9104 9121
= 1089 1089
= 377 1
imp 9124 8383
spec 125 1089 1184
spec 9125 1089 9126
mp 9123 9127 3269
mp 390 9122 9128
mp 9029 9084 9129
intro 9130
gen 9131
mp 470 9023 9132
intro 9133
= 453 8915
imp 9135 89
all 9136
imp 9137 89
s 3783
+ 9139 1
* 848 127
= 9140 9141
imp 9142 89
all 9143
imp 9144 89
+ 9141 1
= 9146 5
imp 9147 89
all 9148
imp 9149 89
= 9140 5
imp 9151 89
all 9152
imp 9153 89
imp 9150 9154
imp 9145 9155
* 998 142
s 9157
+ 9158 1
= 9159 17
imp 9160 89
all 9161
imp 9162 89
= 9159 5
imp 9164 89
all 9165
imp 9166 89
imp 123 9167
imp 9163 9168
all 9169
s 163
spec 140 9171 1184
spec 9170 5044 9172
spec 9156 70 9173
+ 161 51
+ 9175 1
= 9176 8915
imp 9177 89
all 9178
imp 9179 89
= 453 9175
imp 9181 89
all 9182
imp 9183 89
+ 3783 51
= 9140 9185
imp 9186 89
all 9187
imp 9188 89
+ 9185 1
= 9190 5
imp 9191 89
all 9192
imp 9193 89
imp 9194 9154
imp 9189 9195
+ 163 51
spec 9170 9197 9172
spec 9196 5044 9198
= 9171 9197
= 452 1
imp 9201 9154
spec 125 9171 1184
spec 9202 9197 9203
+ 51 2440
= 1 9175
= 9175 1
+ 2440 51
+ 1017 1
+ 1 1017
= 9209 9210
spec 15 2440 1184
spec 9211 51 9212
= 9175 8235
refl 9197
law 9215
subst 9214 163 2440 3818 9216
subst 9207 9208 9205 9213 9217
subst 9206 9197 9205 9218 9216
s 2440
+ 1017 51
= 1 9221
= 9221 1
+ 2440 0
s 9224
+ 1017 0
s 9226
= 9227 208
add0 2440
law 9229
refl 9225
law 9231
subst 9228 9224 2440 9230 9232
addS 2440 0
law 9234
subst 9223 9225 9220 9233 9235
refl 9208
law 9237
subst 9222 9208 9220 9236 9238
= 452 208
refl 9171
law 9241
subst 9240 163 2440 3818 9242
subst 9201 9220 9208 9239 9243
subst 9201 9208 9205 9213 9244
subst 9201 9205 9197 9219 9245
mp 9200 9204 9246
mp 9184 9199 9247
+ 161 17
+ 9249 1
= 9250 8915
imp 9251 89
all 9252
imp 9253 89
= 9176 9249
imp 9255 89
all 9256
imp 9257 89
+ 3783 127
= 9190 9259
imp 9260 89
all 9261
imp 9262 89
+ 9259 1
= 9264 5
imp 9265 89
all 9266
imp 9267 89
imp 9268 9194
imp 9263 9269
+ 9157 51
+ 9271 1
= 9272 17
imp 9273 89
all 9274
imp 9275 89
= 9272 5
imp 9277 89
all 9278
imp 9279 89
imp 123 9280
imp 9276 9281
all 9282
+ 163 5
spec 140 9197 1184
spec 9283 9284 9285
spec 9270 5044 9286
= 162 161
imp 9288 89
all 9289
imp 9290 89
+ 3783 1
= 9292 3783
imp 9293 89
all 9294
imp 9295 89
+ 3783 5
= 9190 9297
imp 9298 89
all 9299
imp 9300 89
imp 254 9301
imp 9296 9302
+ 9157 1
= 9304 9157
imp 9305 89
all 9306
imp 9307 89
+ 9157 17
+ 9309 1
+ 9157 5
= 9310 9311
imp 9312 89
all 9313
imp 9314 89
imp 123 9315
imp 9308 9316
all 9317
* 1222 717
+ 9319 1
= 9320 127
imp 9321 89
all 9322
imp 9323 89
+ 9319 17
+ 9325 1
= 9326 150
imp 9327 89
all 9328
imp 9329 89
imp 123 9330
imp 9324 9331
all 9332
all 9333
spec 159 163 1184
spec 9334 163 9335
spec 9318 51 9336
spec 9303 5 9337
spec 107 163 1184
mp 9291 9338 9339
mp 250 9340 1184
mp 9258 9287 9341
= 9284 5044
= 9249 1
imp 9344 9268
spec 125 9284 1184
spec 9345 5044 9346
+ 5 2440
= 1 8915
= 8915 1
+ 51 127
* 9351 5
+ 51 142
* 9353 17
= 9354 1
+ 2659 163
+ 1292 161
= 9357 1
+ 5 163
+ 17 161
= 9360 25
refl 9359
law 9362
subst 9361 163 2440 3818 9363
+ 1 161
= 9357 9365
refl 9356
law 9367
subst 9366 2659 5 2660 9368
subst 9358 9359 9348 9364 9369
* 9353 1
+ 55 753
= 9371 9372
spec 8201 127 8202
spec 9373 5 9374
subst 9355 9356 9348 9370 9375
= 8915 1378
= 446 1
+ 127 51
spec 6148 51 6149
+ 142 51
= 1 9381
= 9381 1
s 4482
+ 142 0
s 9385
= 9386 208
refl 9384
law 9388
subst 9387 4482 127 4484 9389
addS 127 0
law 9391
subst 9383 9384 406 9390 9392
refl 9379
law 9394
subst 9382 9379 406 9393 9395
subst 9378 9379 9351 9380 9396
refl 5044
law 9398
subst 9377 406 9351 9397 9399
subst 9350 9352 9348 9376 9400
subst 9349 5044 9348 9401 9399
+ 2440 5
spec 9211 5 9212
= 9249 42
refl 9284
law 9406
subst 9405 163 2440 3818 9407
subst 9344 9403 9348 9404 9408
subst 9344 9348 5044 9402 9409
mp 9343 9347 9410
mp 9254 9342 9411
mp 9180 9248 9412
mp 9138 9174 9413
= 5039 142
imp 9415 89
all 9416
imp 9417 89
= 9146 751
imp 9419 89
all 9420
imp 9421 89
imp 136 9422
imp 9418 9423
= 5095 717
imp 9425 89
all 9426
imp 9427 89
= 5417 718
imp 9429 89
all 9430
imp 9431 89
imp 123 9432
imp 9428 9433
all 9434
= 5109 127
imp 9436 89
all 9437
imp 9438 89
= 5498 163
imp 9440 89
all 9441
imp 9442 89
imp 123 9443
imp 9439 9444
all 9445
all 9446
spec 172 406 1184
spec 9447 17 9448
spec 9435 5 9449
spec 9424 1 9450
mp 451 9451 1184
mp 123 9452 1184
mp 8920 9414 9453
intro 9454
intro 9455
intro 9456
gen 9457
gen 9458
gen 9459
gen 9460
mp 464 9134 9461
intro 9462
= 17 51
imp 9464 89
imp 889 285
imp 9465 9466
imp 350 9467
spec 435 5 1184
spec 9468 1 9469
mp 308 9470 1184
= 51 5
spec 7937 5 7938
mp 440 9473 1184
mp 9472 9474 3166
intro 9475
mp 431 9471 9476
spec 8588 1 8589
mp 201 9478 1184
mp 202 9477 9479
intro 9480
intro 9481
intro 9482
gen 9483
gen 9484
mp 445 9463 9485
intro 9486
mp 281 1184 1184
intro 9488
intro 9489
mp 283 1184 9490
intro 9491
dne 9492
spec 280 5 9493
mp 308 9494 1184
mp 431 9495 1184
mp 119 1184 9496
intro 9497
intro 9498
intro 9499
intro 9500
gen 9501
gen 9502
mp 436 9487 9503
intro 9504
= 386 183
imp 9506 89
all 9507
imp 9508 89
= 7706 380
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9509 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 428 9519
all 9520
= 386 0
imp 9522 89
all 9523
imp 9524 89
= 246 380
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9525 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
ind 428
spec 9533 0 1184
mp 369 9537 1184
intro 9538
mp 9535 9536 9539
= 386 446
imp 9541 89
all 9542
imp 9543 89
s 446
+ 9545 1
= 9546 380
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 495 9556
spec 424 5 1184
spec 9557 1 9558
mp 405 9559 1184
mp 422 1184 9560
intro 9561
gen 9562
mp 427 1184 9563
intro 9564
dne 9565
intro 9566
gen 9567
mp 9521 9540 9568
mp 429 9505 9569
intro 9570
= 8846 183
imp 9572 89
all 9573
imp 9574 89
s 6
* 9576 9576
= 7706 9577
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 9575 9582
imp 9583 89
spec 420 208 1184
* 7705 7705
= 7 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 8859 9591
imp 9592 89
= 8 8367
imp 9594 89
all 9595
imp 9596 89
= 380 1
imp 9597 9598
imp 8859 9599
spec 229 8862 1184
spec 9600 6 9601
imp 7729 89
= 8 406
imp 9604 89
all 9605
imp 9606 89
imp 9603 9607
spec 375 6 1184
spec 9608 8862 9609
mp 9514 9610 1184
mp 9575 9602 9611
mp 402 1184 1184
intro 9613
intro 9614
mp 404 1184 9615
intro 9616
dne 9617
mp 402 9612 9618
spec 393 208 1184
subst 9593 8862 6 9619 9620
mp 9584 9585 9621
intro 9622
mp 422 1184 9623
intro 9624
spec 420 1 1184
= 25 183
imp 9627 89
all 9628
imp 9629 89
imp 136 8383
imp 483 9631
= 1241 17
imp 9633 89
all 9634
imp 9635 89
imp 123 8649
imp 9636 9637
all 9638
spec 140 1089 1184
spec 9639 5 9640
spec 9632 6 9641
mp 398 9642 9012
spec 117 5 1184
mp 9630 9643 9644
mp 9509 1184 9645
mp 9513 9646 1184
intro 9647
mp 9516 9626 9648
intro 9649
mp 422 1184 9650
intro 9651
mp 9514 9625 9652
intro 9653
dne 9654
intro 9655
gen 9656
gen 9657
mp 425 9571 9658
intro 9659
spec 107 1089 1184
mp 390 1184 9661
spec 384 1 1184
mp 384 9662 9663
intro 9664
gen 9665
mp 394 9660 9666
intro 9667
s 1089
+ 1 1
+ 9669 9670
= 9671 8862
spec 382 9670 1184
+ 5 5
+ 378 9674
= 9675 1
+ 1 1089
+ 1 9677
+ 51 9678
= 1 380
* 246 246
* 8147 8147
= 9682 1
+ 246 9677
spec 8151 1 8152
spec 8150 9677 9685
* 1 246
+ 8175 9687
* 51 8147
* 5 8147
+ 9689 9690
= 9691 1
+ 246 9687
+ 8147 9690
= 9694 8148
= 9690 1
+ 52 1089
* 5 51
+ 9698 377
= 9699 2072
spec 53 1 1184
refl 9697
law 9702
subst 9700 52 1 9701 9703
* 5 246
+ 9698 59
= 9705 9706
spec 74 1 1184
spec 73 51 9708
spec 9707 1 9709
subst 9696 9697 9677 9704 9710
refl 9693
law 9712
subst 9695 9687 9677 9711 9713
+ 1 9690
= 9691 9715
= 9689 1
+ 362 2659
= 9718 1
+ 51 55
+ 51 2659
= 9721 246
refl 9720
law 9723
subst 9722 55 1 9074 9724
+ 1 2659
= 9718 9726
refl 8176
law 9728
subst 9727 362 51 8165 9729
subst 9719 9720 246 9725 9730
spec 8177 1 8183
subst 9717 8176 246 9731 9732
refl 9688
law 9734
subst 9716 8175 246 9733 9735
subst 9692 9693 9684 9714 9736
spec 8201 1 8202
spec 8200 246 9738
subst 9683 9688 9684 9737 9739
subst 9683 9684 9679 9686 9740
* 246 208
* 8147 6
= 9743 8198
refl 9742
law 9745
subst 9744 208 246 9081 9746
* 1 6
= 380 9748
refl 8862
law 9750
subst 9749 208 246 9081 9751
subst 9598 9742 9681 9747 9752
subst 9598 9681 9679 9741 9753
subst 9680 8862 9679 9754 9751
+ 51 1089
+ 9756 9670
+ 51 377
+ 9758 9674
= 9759 1
+ 1089 9670
+ 51 9761
+ 377 9674
+ 51 9763
= 9764 246
= 9763 1
+ 1089 1
+ 1 9767
+ 377 5
+ 5 9769
= 9770 8
= 386 2072
spec 15 1089 1184
spec 9772 1 9773
refl 9768
law 9775
subst 9771 9767 9677 9774 9776
+ 377 8
+ 5 386
= 9778 9779
+ 478 8
+ 5 479
= 9781 9782
all 9783
spec 34 1089 1184
spec 9784 1 9785
spec 9780 1 9786
subst 9766 9768 9678 9777 9787
refl 9762
law 9789
subst 9765 9761 9678 9788 9790
+ 9758 1
+ 51 386
= 9792 9793
spec 8151 1089 8152
spec 9794 9670 9795
subst 9760 9762 9679 9791 9796
+ 1 9674
= 9675 9798
= 378 1
+ 1089 51
spec 9772 51 9773
+ 377 51
= 1 9803
= 9803 1
+ 1089 0
s 9806
s 1986
= 9808 208
add0 1089
law 9810
refl 9807
law 9812
subst 9809 9806 1089 9811 9813
addS 1089 0
law 9815
subst 9805 9807 9669 9814 9816
refl 9801
law 9818
subst 9804 9801 9669 9817 9819
subst 9800 9801 9756 9802 9820
refl 9671
law 9822
subst 9799 9669 9756 9821 9823
subst 9676 9757 9679 9797 9824
subst 9676 9679 8862 9755 9825
mp 9672 9673 9826
intro 9827
gen 9828
mp 385 9668 9829
intro 9830
mp 201 1184 5557
intro 9832
dne 9833
intro 9834
gen 9835
gen 9836
mp 376 9831 9837
intro 9838
spec 225 1 1184
spec 224 5 9840
mp 219 9841 7285
imp 888 136
spec 125 5 1184
spec 9843 1 9844
subst 278 1 5 1184 1836
mp 119 9845 9846
mp 123 1184 9847
intro 9848
mp 286 9842 9849
intro 9850
gen 9851
gen 9852
mp 372 9839 9853
intro 9854
+ 356 0
= 9856 0
spec 359 0 1184
= 9856 1
= 9856 8123
refl 9856
law 9861
subst 9860 356 0 1426 9862
subst 9859 2298 0 2300 9863
mp 9857 9858 9864
intro 9865
mp 361 1184 9866
= 2804 362
spec 364 0 1184
= 2804 1
= 1 362
refl 362
law 9872
subst 9871 362 51 8165 9873
subst 9870 51 362 9874 2808
mp 9868 9869 9875
intro 9876
mp 366 9867 9877
intro 9878
mp 369 9855 9879
intro 9880
= 2045 17
spec 7013 59 1184
* 717 69
= 9884 1
* 1135 5
= 9886 1
= 9886 64
refl 2044
law 9889
subst 9888 751 127 1184 9890
subst 9887 342 17 1184 9891
= 1 9886
spec 1386 1 1393
subst 9893 2044 2045 9894 9890
subst 9885 2044 17 9892 9895
mp 9882 9883 9896
intro 9897
mp 7015 1184 9898
intro 9899
gen 9900
mp 345 1184 9901
intro 9902
dne 9903
mp 3100 1184 9904
intro 9905
gen 9906
mp 345 1184 9907
intro 9908
dne 9909
intro 9910
intro 9911
gen 9912
gen 9913
gen 9914
mp 355 9881 9915
intro 9916
spec 297 1 1184
mp 271 9918 1184
mp 285 9919 1184
imp 608 89
imp 271 9921
imp 9922 89
imp 9923 89
imp 518 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
spec 9927 1 1184
spec 312 5 8563
mp 275 9931 1184
spec 2229 5 2230
spec 2817 5 2818
mp 2815 9934 2820
mp 440 9935 1184
mp 250 9933 9936
mp 2721 9937 1529
intro 9938
mp 310 9932 9939
mp 206 9940 2338
intro 9941
mp 2228 2337 9942
mp 254 7923 9943
mp 7919 9944 7929
mp 271 1184 9945
spec 324 1 1184
spec 323 5 9947
mp 275 9948 1184
mp 310 9949 9939
mp 219 9841 9950
mp 286 9951 1184
mp 329 9946 9952
intro 9953
mp 332 7390 9954
intro 9955
mp 335 9930 9956
intro 9957
intro 9958
mp 286 1184 1184
intro 9960
intro 9961
mp 288 1184 9962
intro 9963
dne 9964
mp 286 9959 9965
intro 9966
mp 277 1184 1184
intro 9968
intro 9969
mp 288 1184 9970
intro 9971
dne 9972
mp 277 9967 9973
intro 9974
mp 289 1184 1184
intro 9976
intro 9977
mp 291 1184 9978
intro 9979
dne 9980
mp 289 9975 9981
intro 9982
mp 291 1184 7392
intro 9984
dne 9985
mp 275 9983 9986
intro 9987
mp 292 9988 1184
mp 9929 1184 9989
intro 9990
gen 9991
mp 294 9920 9992
intro 9993
dne 9994
intro 9995
intro 9996
gen 9997
mp 341 9917 9998
intro 9999
= 4433 17
imp 10001 89
all 10002
imp 10003 89
= 128 163
imp 10005 89
all 10006
imp 10007 89
= 143 161
imp 10009 89
all 10010
imp 10011 89
= 162 5
imp 10013 89
all 10014
imp 10015 89
imp 10016 4093
imp 10012 10017
imp 123 7130
imp 7057 10019
all 10020
spec 140 17 1184
spec 10021 70 10022
spec 10018 5 10023
= 143 751
imp 10025 89
all 10026
imp 10027 89
imp 254 10028
spec 320 17 1184
spec 10029 1 10030
mp 254 10031 2341
mp 10008 10024 10032
imp 6050 10016
spec 125 70 1184
spec 10034 5 10035
mp 305 10036 1184
mp 10004 10033 10037
intro 10038
= 163 342
subst 10040 1 0 1184 2917
subst 6050 1933 0 1971 10041
subst 888 70 0 10042 6063
mp 309 1184 10043
intro 10044
mp 207 10039 10045
mp 132 1184 10046
intro 10047
gen 10048
mp 307 1184 10049
intro 10050
dne 10051
intro 10052
intro 10053
gen 10054
gen 10055
mp 325 10000 10056
intro 10057
+ 3333 1
= 10059 69
imp 10060 89
all 10061
imp 10062 89
= 25 3333
imp 10064 89
all 10065
imp 10066 89
* 127 51
= 128 10068
imp 10069 89
all 10070
imp 10071 89
+ 10068 1
= 10073 5
imp 10074 89
all 10075
imp 10076 89
imp 10077 136
imp 10072 10078
= 143 17
imp 10080 89
all 10081
imp 10082 89
imp 123 4093
imp 10083 10084
all 10085
spec 140 5 1184
spec 10086 9698 10087
spec 10079 59 10088
= 5 9698
spec 9843 9698 9844
= 1 3333
refl 9698
law 10093
subst 10092 9698 5 8592 10094
mp 10090 10091 10095
mp 10067 10089 10096
= 10073 163
imp 10098 89
all 10099
imp 10100 89
imp 254 10101
imp 3965 10102
= 162 751
imp 10104 89
all 10105
imp 10106 89
imp 123 10107
imp 8748 10108
all 10109
spec 8690 5 8691
spec 10110 51 10111
spec 10103 1 10112
mp 2664 10113 2745
mp 254 10114 1184
mp 10063 10097 10115
intro 10116
gen 10117
gen 10118
mp 321 10058 10119
intro 10120
spec 303 1 1184
subst 275 5 0 1184 1184
mp 302 10122 10123
mp 206 1184 10124
intro 10125
intro 10126
intro 10127
gen 10128
gen 10129
mp 314 10121 10130
intro 10131
spec 49 1 1184
= 1 4684
refl 48
law 10135
subst 10134 48 5 1184 10136
subst 888 48 0 10133 10137
mp 309 1184 10138
intro 10139
gen 10140
mp 301 1184 10141
intro 10142
dne 10143
intro 10144
gen 10145
mp 304 10132 10146
intro 10147
imp 523 89
imp 10149 89
imp 277 10150
imp 10151 89
imp 10152 89
imp 518 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
spec 10156 1 1184
mp 286 9968 1184
intro 10160
mp 289 7390 10161
intro 10162
mp 292 10159 10163
intro 10164
mp 10158 1184 10165
intro 10166
dne 10167
intro 10168
intro 10169
gen 10170
mp 281 7990 10171
intro 10172
mp 284 1184 10173
intro 10174
dne 10175
intro 10176
intro 10177
gen 10178
mp 298 10148 10179
intro 10180
+ 17 51
+ 10182 1
= 10183 9056
imp 10184 89
all 10185
imp 10186 89
= 7037 18
imp 10188 89
all 10189
imp 10190 89
imp 10191 10083
all 10192
spec 181 5 1184
spec 10193 1 10194
spec 179 51 10195
= 184 9056
imp 10197 89
all 10198
imp 10199 89
= 10183 183
imp 10201 89
all 10202
imp 10203 89
+ 9379 1
= 10205 406
imp 10206 89
all 10207
imp 10208 89
= 10205 5
imp 10210 89
all 10211
imp 10212 89
imp 2587 10213
imp 10209 10214
+ 9381 1
= 10216 17
imp 10217 89
all 10218
imp 10219 89
= 10216 5
imp 10221 89
all 10222
imp 10223 89
imp 123 10224
imp 10220 10225
all 10226
spec 140 9056 1184
spec 10227 6 10228
spec 10215 8235 10229
= 9056 6
= 10182 1
imp 10232 10213
spec 125 9056 1184
spec 10233 6 10234
spec 4604 51 4605
= 1 10182
+ 17 0
s 10238
= 10239 208
refl 9060
law 10241
subst 10240 6065 5 6067 10242
addS 5 0
law 10244
subst 10232 9060 6 10243 10245
refl 9056
law 10247
subst 10237 9056 6 10246 10248
subst 7724 9056 8147 10236 10249
subst 7783 6 8147 10250 7785
subst 10232 8147 6 10251 10236
mp 10231 10235 10252
mp 10204 10230 10253
= 7 9056
imp 10255 89
all 10256
imp 10257 89
spec 8519 8235 8524
mp 188 10259 1184
= 208 8235
spec 9049 8235 9050
subst 9057 8235 246 9055 9071
subst 9048 246 8235 10263 9081
mp 10261 10262 10264
mp 10258 10260 10265
mp 10200 10254 10266
mp 10187 10196 10267
intro 10268
gen 10269
gen 10270
mp 265 10181 10271
intro 10272
+ 362 1
= 10274 69
imp 10275 89
all 10276
imp 10277 89
= 10274 5
imp 10279 89
all 10280
imp 10281 89
imp 10282 254
imp 366 10283
spec 2800 362 2801
spec 10284 59 10285
= 51 362
imp 7918 254
spec 125 51 1184
spec 10288 362 10289
mp 10287 10290 9874
mp 366 10286 10291
= 10274 163
imp 10293 89
all 10294
imp 10295 89
imp 254 10296
imp 629 10297
+ 1292 1
= 10299 751
imp 10300 89
all 10301
imp 10302 89
imp 123 10303
imp 931 10304
all 10305
= 10299 163
imp 10307 89
all 10308
imp 10309 89
imp 123 10310
imp 629 10311
all 10312
all 10313
spec 172 51 1184
spec 10314 5 10315
spec 10306 51 10316
spec 10298 1 10317
mp 250 10318 1184
mp 254 10319 1184
mp 10278 10292 10320
intro 10321
intro 10322
gen 10323
gen 10324
mp 262 10273 10325
intro 10326
= 236 235
= 235 3779
imp 10329 4127
imp 8665 10330
= 3779 236
imp 10332 887
imp 10083 10333
all 10334
spec 241 5 1184
spec 10335 17 10336
spec 10331 1 10337
mp 965 10338 8700
* 127 6
= 1 10340
refl 235
law 10342
subst 10341 235 236 1184 10343
mp 10328 10339 10344
subst 523 5 17 10345 1528
mp 37 1184 10346
intro 10347
= 3779 235
= 127 17
imp 10349 10350
imp 147 10351
* 142 208
= 10353 236
imp 10354 4754
imp 7057 10355
all 10356
spec 241 17 1184
spec 10357 5 10358
spec 10352 1 10359
mp 132 10360 1184
mp 237 10361 1184
mp 37 1184 10362
intro 10363
mp 8695 10348 10364
intro 10365
dne 10366
intro 10367
gen 10368
gen 10369
gen 10370
mp 245 10327 10371
intro 10372
= 9748 0
= 142 143
= 1 9385
refl 4482
law 10377
subst 10376 4482 127 4484 10378
subst 10375 0 1 1837 10379
subst 1976 128 17 1184 10380
intro 10381
= 7779 0
+ 2129 1
= 10384 0
imp 10385 206
spec 233 64 1184
spec 10386 1 10387
+ 2129 5
= 10389 1
* 5 183
= 1 10391
mulS 1 5
law 10393
refl 9748
law 10395
subst 10392 9748 7779 10394 10396
subst 10390 9748 0 1184 10397
mp 10383 10388 10398
mp 206 10382 10399
intro 10400
+ 10340 9748
+ 10340 0
= 10402 10403
+ 1 10391
= 10405 8123
= 10391 0
imp 10406 10407
* 17 406
+ 1 10409
= 10410 13
= 10409 5
imp 10411 10412
all 10413
spec 46 9748 1184
spec 10414 0 10415
spec 10408 10340 10416
* 142 183
+ 10418 10391
= 10419 1
* 128 6
* 6908 183
= 10422 1
* 17 6
* 127 183
= 10425 1
+ 10418 0
= 1 10427
add0 10340
law 10429
refl 10403
law 10431
subst 10428 10403 10340 10430 10432
= 1 10418
refl 10340
law 10435
subst 10434 10340 10424 1184 10436
subst 10426 10340 10403 10433 10437
* 1 183
= 10422 10439
refl 10421
law 10441
subst 10440 128 17 1184 10442
subst 10423 10424 10403 10438 10443
+ 2440 127
+ 64 10445
+ 1 10446
= 1 10422
* 6560 8147
+ 5 142
+ 51 17
* 10450 10451
= 10452 1
+ 1 64
+ 10454 10445
+ 5 2129
+ 10456 1
+ 5 10384
= 10457 10458
spec 23 1 1184
spec 22 64 10460
spec 10459 10445 10461
* 1 8147
* 127 8147
+ 10463 10464
* 5 10451
* 142 10451
+ 10466 10467
= 10468 1
+ 10454 10464
+ 10456 10467
= 10471 10457
= 10467 1
+ 127 2440
spec 6148 2440 6149
+ 10068 163
+ 3365 161
= 10477 1
+ 127 163
+ 142 161
= 10480 143
refl 10479
law 10482
subst 10481 163 2440 3818 10483
= 10477 9365
spec 53 127 1184
refl 10476
law 10487
subst 10485 10068 127 10486 10488
subst 10478 10479 10474 10484 10489
* 142 246
+ 3365 753
= 10491 10492
* 717 8
+ 718 720
= 10494 10495
all 10496
spec 74 127 1184
spec 10497 51 10498
spec 10493 5 10499
subst 10473 10476 10474 10490 10500
subst 10473 10474 10445 10475 10501
refl 10470
law 10503
subst 10472 10464 10445 10502 10504
+ 1 10467
= 10468 10506
= 10466 1
+ 52 64
+ 9698 2129
+ 1 2129
= 10510 10511
refl 10509
law 10513
subst 10512 52 1 9701 10514
spec 9707 5 9709
subst 10508 10509 10454 10515 10516
refl 10465
law 10518
subst 10507 10463 10454 10517 10519
subst 10469 10470 10455 10505 10520
* 10450 1
+ 59 753
= 10522 10523
spec 80 1 1184
spec 79 127 10525
spec 10524 8147 10526
subst 10453 10465 10455 10521 10527
subst 10453 10455 10447 10462 10528
* 6560 6
* 10450 183
= 10531 10522
refl 10530
law 10533
subst 10532 6 8147 10250 10534
spec 6148 1 6149
subst 10440 128 6560 10536 10442
subst 10423 10530 10449 10535 10537
subst 10423 10449 10447 10529 10538
subst 10448 10421 10447 10539 10442
+ 10445 10454
+ 1017 142
+ 10542 10456
= 10543 1
+ 64 127
+ 1 10545
+ 2440 10546
+ 2129 142
+ 5 10548
+ 1017 10549
= 10550 1
+ 2440 10545
+ 1 10552
+ 1017 10548
+ 5 10554
= 10555 8
+ 1017 10384
+ 2129 9209
= 10557 10558
+ 3478 8
+ 3478 1
+ 5 10561
= 10560 10562
all 10563
spec 34 2440 1184
spec 10564 64 10565
spec 10559 127 10566
refl 10553
law 10568
subst 10556 10552 10446 10567 10569
+ 1017 8
+ 5 9209
= 10571 10572
spec 10564 1 10565
spec 10573 10545 10574
subst 10551 10553 10447 10570 10575
+ 127 10454
+ 2440 10577
+ 142 10456
+ 1017 10579
= 10580 9209
= 10579 1
+ 127 64
+ 1 10583
+ 142 2129
+ 5 10585
= 10586 8
spec 6148 64 6149
refl 10584
law 10589
subst 10587 10583 10545 10588 10590
+ 142 8
+ 5 143
= 10592 10593
+ 717 8
+ 5 4995
= 10595 10596
all 10597
spec 34 127 1184
spec 10598 1 10599
spec 10594 64 10600
subst 10582 10584 10546 10591 10601
refl 10578
law 10603
subst 10581 10577 10546 10602 10604
+ 10542 1
+ 1017 143
= 10606 10607
+ 3478 5
+ 10609 1
= 10610 10560
all 10611
spec 23 2440 1184
spec 10612 127 10613
spec 10608 10454 10614
subst 10544 10578 10547 10605 10615
subst 10544 10547 10447 10576 10616
+ 10445 9748
+ 10542 10391
= 10619 10606
= 10391 1
= 10391 59
subst 10622 6 8147 10250 10396
subst 10621 10463 10454 10517 10623
refl 10618
law 10625
subst 10620 9748 10454 10624 10626
= 10419 10405
= 10418 1
= 10418 753
subst 10630 6 8147 10250 10436
subst 10629 10464 10445 10502 10631
refl 10402
law 10633
subst 10628 10340 10445 10632 10634
subst 10420 10618 10541 10627 10635
subst 10420 10541 10447 10617 10636
subst 10420 10447 10421 10540 10637
subst 10420 10421 10403 10444 10638
mp 10404 10417 10639
mp 10374 10401 10640
mp 10350 1184 10641
intro 10642
gen 10643
mp 131 1184 10644
intro 10645
dne 10646
intro 10647
intro 10648
gen 10649
gen 10650
gen 10651
mp 242 10373 10652
intro 10653
+ 5 208
= 10655 0
= 208 0
imp 10656 10657
imp 232 10658
all 10659
= 8123 0
imp 10661 5626
ind 232
mp 10662 10663 5641
= 9 0
nz 8
law 10666
s 18
= 10668 1
+ 17 6
= 1 10670
addS 5 1
law 10672
refl 10655
law 10674
subst 10671 10655 9 10673 10675
subst 10669 10655 0 1184 10676
mp 10665 10667 10677
intro 10678
dne 10679
intro 10680
intro 10681
gen 10682
mp 10660 10664 10683
gen 10684
mp 234 10654 10685
intro 10686
spec 8522 1 8523
spec 2589 5 10688
imp 889 2587
imp 136 10690
spec 225 5 1184
spec 10691 1 10692
mp 123 10693 1184
mp 202 10694 1184
mp 201 10689 10695
mp 219 10696 1184
mp 8962 8963 10697
intro 10698
dne 10699
intro 10700
intro 10701
gen 10702
gen 10703
mp 230 10687 10704
intro 10705
mp 207 7841 1184
spec 449 1 1184
+ 446 5
= 10709 1
= 1 148
refl 150
law 10712
subst 10711 150 17 1184 10713
subst 624 17 150 10714 1418
= 10709 143
+ 51 6560
+ 127 208
+ 142 6
= 1 10719
= 10719 1
+ 127 246
+ 142 8147
= 10723 1
+ 51 128
+ 51 6908
= 10726 246
refl 10725
law 10728
subst 10727 128 6560 10536 10729
+ 142 246
+ 51 143
= 10731 10732
spec 10598 51 10599
spec 10733 1 10734
subst 10724 10725 10717 10730 10735
= 10719 143
refl 10718
law 10738
subst 10737 208 246 9081 10739
subst 10721 10722 10717 10736 10740
subst 10720 10718 10717 10741 10739
+ 9351 1
+ 9353 5
= 10744 1
+ 9353 1
= 10746 10732
spec 8151 127 8152
spec 10747 1 10748
subst 10745 10725 10717 10730 10749
= 10709 13
refl 488
law 10752
subst 10751 406 9351 9397 10753
subst 10710 10743 10717 10750 10754
subst 10710 10717 10718 10742 10755
subst 10716 208 5 7529 10756
subst 10710 150 17 10715 10757
mp 2580 10708 10758
intro 10759
mp 451 1184 10760
intro 10761
gen 10762
mp 211 10707 10763
intro 10764
dne 10765
mp 2583 1184 10766
intro 10767
= 127 128
= 1 4482
add0 17
law 10771
refl 10238
law 10773
subst 10770 10238 17 10772 10774
subst 10769 0 1 1837 10775
subst 4732 25 5 1184 10776
mp 37 1184 10777
intro 10778
dne 10779
mp 2583 1184 10780
intro 10781
mp 207 10768 10782
intro 10783
dne 10784
mp 2583 1184 10785
intro 10786
gen 10787
mp 122 1184 10788
intro 10789
dne 10790
intro 10791
intro 10792
gen 10793
gen 10794
mp 226 10706 10795
intro 10796
= 8 183
imp 10798 89
all 10799
imp 10800 89
imp 373 10801
all 10802
imp 221 10803
all 10804
imp 112 89
imp 10806 567
all 10807
ind 221
mp 112 1184 2336
intro 10810
dne 10811
intro 10812
gen 10813
mp 10808 10809 10814
= 8 446
imp 10816 89
all 10817
imp 10818 89
spec 190 1 1184
spec 189 17 10820
spec 8697 1 1184
imp 4093 4978
spec 190 17 1184
spec 10823 1 10824
mp 136 10825 1184
subst 4954 208 5 7529 10826
mp 2583 1184 10827
intro 10828
mp 7277 10822 10829
mp 7281 10821 10830
subst 10819 208 5 7529 10831
mp 3995 1184 10832
intro 10833
gen 10834
mp 211 10707 10835
intro 10836
dne 10837
mp 10801 1184 10838
intro 10839
spec 112 6 1184
subst 9607 0 1 1837 10841
mp 10801 1184 10842
intro 10843
mp 207 10840 10844
intro 10845
dne 10846
intro 10847
gen 10848
intro 10849
gen 10850
mp 10805 10815 10851
mp 222 10797 10852
intro 10853
imp 10657 89
= 6 208
imp 10856 89
all 10857
imp 10858 89
imp 10855 10859
imp 213 10860
all 10861
imp 5626 89
= 0 208
imp 10864 89
all 10865
imp 10866 89
imp 10863 10867
ind 213
mp 5626 1184 2257
intro 10870
dne 10871
intro 10872
mp 10868 10869 10873
= 208 208
spec 10857 1 1184
refl 208
law 10877
mp 10875 10876 10878
intro 10879
intro 10880
intro 10881
gen 10882
mp 10862 10874 10883
mp 214 10854 10884
intro 10885
mp 201 10689 1184
spec 125 1 1184
spec 124 5 10888
subst 523 5 1 1184 1528
mp 278 10889 10890
mp 219 10887 10891
mp 8962 8963 10892
intro 10893
intro 10894
gen 10895
gen 10896
mp 205 10886 10897
intro 10898
nz 1
law 10900
= 10655 6065
+ 1 6
= 10903 8123
= 6 0
imp 10904 10905
+ 1 183
= 10907 13
= 183 5
imp 10908 10909
all 10910
spec 46 208 1184
spec 10911 0 10912
spec 10906 5 10913
= 10670 1
+ 183 5
= 10916 1
= 1 10238
refl 6065
law 10919
subst 10918 6065 5 6067 10920
subst 10917 5 6065 10921 1184
+ 51 13
= 1 10916
+ 10451 5
= 10925 1
+ 51 18
= 10927 246
refl 8149
law 10929
subst 10928 8 13 6998 10930
+ 10451 1
+ 51 25
= 10932 10933
spec 8151 5 8152
spec 10934 1 10935
subst 10926 8149 10923 10931 10936
= 10916 13
refl 7
law 10939
subst 10938 6 8147 10250 10940
subst 10917 8148 10923 10937 10941
subst 10924 7 10923 10942 10940
+ 5 246
+ 17 8147
= 10945 1
+ 17 246
= 10947 10933
+ 127 8
+ 5 128
= 10949 10950
all 10951
spec 34 5 1184
spec 10952 51 10953
spec 10948 1 10954
subst 10946 8149 10923 10931 10955
= 10670 25
subst 10957 208 246 9081 10675
subst 10915 10944 10923 10956 10958
subst 10915 10923 7 10943 10959
subst 10915 7 6065 10922 10960
mp 10902 10914 10961
mp 10657 10901 10962
mp 89 1184 10963
intro 10964
gen 10965
mp 194 1184 10966
intro 10967
dne 10968
intro 10969
gen 10970
mp 197 10899 10971
intro 10972
spec 5014 1 1184
+ 406 5
= 10975 208
= 1 150
refl 25
law 10978
subst 10977 25 5 1184 10979
subst 523 5 25 10980 1528
= 10975 1
+ 51 42
s 25
s 150
= 1 10985
= 10985 1
+ 42 51
+ 6525 51
= 10989 1
+ 1 10451
= 10944 8149
spec 34 1 1184
spec 33 51 10993
spec 10992 17 10994
+ 1 10182
+ 5 9379
= 10997 8
spec 6561 51 6562
refl 10996
law 11000
subst 10998 10182 10451 10999 11001
+ 6525 1
= 11003 10950
spec 22 17 10460
spec 11004 51 11005
subst 10990 10996 10991 11002 11006
subst 10990 10991 10983 10995 11007
s 42
= 1 10989
+ 42 0
s 11011
+ 6525 0
s 11013
= 11014 208
add0 42
law 11016
refl 11012
law 11018
subst 11015 11011 42 11017 11019
addS 42 0
law 11021
subst 10990 11012 11009 11020 11022
refl 10988
law 11024
subst 11010 10988 11009 11023 11025
= 10985 208
refl 10984
law 11028
subst 11027 25 42 6563 11029
subst 10987 11009 10988 11026 11030
subst 10987 10988 10983 11008 11031
subst 10986 10984 10983 11032 11029
+ 9351 5
= 11034 1
+ 51 150
= 11036 246
refl 10933
law 11038
subst 11037 25 42 6563 11039
= 10743 10725
spec 8151 17 8152
spec 11041 1 11042
subst 11035 10933 10983 11040 11043
= 10975 13
= 406 1
= 1 9379
= 9379 1
= 9384 208
refl 10239
law 11050
subst 11049 10238 17 10772 11051
addS 17 0
law 11053
subst 11048 10239 183 11052 11054
refl 10182
law 11056
subst 11047 10182 183 11055 11057
subst 11046 10182 10451 10999 11058
refl 184
law 11060
subst 11045 183 10451 11059 11061
subst 10982 10932 10983 11044 11062
subst 10982 10983 10984 11033 11063
subst 10976 25 5 10981 11064
mp 185 10974 11065
intro 11066
mp 5016 1184 11067
intro 11068
gen 11069
mp 122 1184 11070
intro 11071
dne 11072
intro 11073
gen 11074
gen 11075
mp 191 10973 11076
intro 11077
spec 145 1 1184
+ 128 5
= 11080 18
= 7037 128
= 6908 127
imp 11082 11083
+ 717 17
+ 11085 1
= 11086 8
= 11085 5
imp 11087 11088
all 11089
spec 40 128 1184
spec 11090 17 11091
spec 11084 5 11092
+ 6908 17
= 11094 1
+ 1 6525
+ 148 5
= 1 11097
= 11097 1
+ 6827 5
= 11100 1
+ 5 6560
spec 10952 1 10953
spec 32 127 11103
+ 17 6908
= 11105 25
refl 10950
law 11107
subst 11106 128 6560 10536 11108
+ 6827 1
+ 17 143
= 11110 11111
= 174 10949
all 11113
spec 23 5 1184
spec 11114 127 11115
spec 11112 1 11116
subst 11101 10950 11102 11109 11117
subst 11101 11102 11096 11104 11118
= 11097 13
refl 174
law 11121
subst 11120 150 6525 6852 11122
subst 11099 11003 11096 11119 11123
subst 11098 174 11096 11124 11122
+ 6560 5
+ 10450 17
= 11127 1
+ 1 150
+ 5 148
= 11130 8
refl 11129
law 11132
subst 11131 150 6525 6852 11133
+ 10450 1
= 11135 10593
spec 22 127 10460
spec 11136 5 11137
subst 11128 11129 11096 11134 11138
= 11094 42
refl 11080
law 11141
subst 11140 128 6560 10536 11142
subst 11095 11126 11096 11139 11143
subst 11095 11096 174 11125 11144
subst 11095 174 18 1184 11145
mp 11081 11093 11146
mp 129 11079 11147
intro 11148
mp 147 1184 11149
intro 11150
gen 11151
mp 177 1184 11152
intro 11153
dne 11154
intro 11155
gen 11156
gen 11157
gen 11158
mp 182 11078 11159
intro 11160
= 9292 161
imp 11162 89
all 11163
imp 11164 89
= 9304 3783
imp 11166 89
all 11167
imp 11168 89
+ 2440 753
+ 3783 11170
= 11171 161
spec 11167 11170 1184
+ 1017 64
+ 9157 11174
= 11175 1302
+ 998 17
= 1 11177
refl 7048
law 11179
subst 11178 7048 142 1184 11180
subst 2984 142 7048 11181 2986
* 11177 5
+ 1017 11183
+ 9157 11184
* 11177 1
= 11185 11186
= 1 6908
refl 128
law 11189
subst 11188 128 17 1184 11190
subst 624 17 128 11191 1418
= 11185 1
+ 2440 3478
+ 1360 11194
+ 64 11195
* 7048 128
* 11177 6908
= 1 11198
= 11198 1
+ 5 717
* 11201 6560
+ 17 998
* 11203 10450
= 11204 1
+ 64 2440
+ 1360 3478
+ 11206 11207
+ 2129 1017
+ 6280 3488
+ 11209 11210
= 11211 1
+ 2440 11207
+ 64 11213
+ 1017 11210
+ 2129 11215
= 11216 10384
+ 6280 1
+ 1017 11218
+ 6280 9209
= 11219 11220
spec 10564 1360 10565
spec 11221 3478 11222
refl 11214
law 11224
subst 11217 11213 11195 11223 11225
+ 11209 1
= 11227 10558
+ 1022 5
+ 11229 1
+ 1022 8
= 11230 11231
all 11232
spec 23 64 1184
spec 11233 2440 11234
spec 11228 11207 11235
subst 11212 11214 11196 11226 11236
* 5 6560
* 717 6560
+ 11238 11239
* 17 10450
* 998 10450
+ 11241 11242
= 11243 1
+ 11206 11239
+ 11209 11242
= 11246 11227
= 11242 1
+ 720 3783
+ 1387 9157
= 11250 1
+ 1360 3783
+ 6280 9157
= 11253 11218
= 2111 6166
spec 66 717 1184
spec 11255 127 11256
refl 11252
law 11258
subst 11254 3783 3478 11257 11259
+ 1 9157
= 11250 11261
spec 11255 1 11256
refl 11249
law 11264
subst 11262 720 1360 11263 11265
subst 11251 11252 11207 11260 11266
* 998 8
+ 1387 2111
= 11268 11269
spec 7336 1 7337
spec 11270 127 11271
subst 11248 11249 11207 11267 11272
refl 11245
law 11274
subst 11247 11239 11207 11273 11275
+ 1 11242
= 11243 11277
= 11241 1
+ 59 2440
+ 69 1017
= 11281 9210
refl 11280
law 11283
subst 11282 59 64 8571 11284
* 127 8
+ 163 342
= 11286 11287
all 11288
spec 74 5 1184
spec 11289 1 11290
spec 72 127 11291
subst 11279 11280 11206 11285 11292
refl 11240
law 11294
subst 11278 11238 11206 11293 11295
subst 11244 11245 11208 11276 11296
* 11203 1
+ 70 2111
= 11298 11299
* 150 1
+ 342 59
= 11301 11302
all 11303
spec 80 5 1184
spec 11304 717 11305
spec 11300 6560 11306
subst 11205 11240 11208 11297 11307
subst 11205 11208 11196 11237 11308
* 11201 128
* 11203 6908
= 11311 11298
refl 11310
law 11313
subst 11312 128 6560 10536 11314
* 1 6908
= 11198 11316
spec 6632 5 6633
refl 11197
law 11319
subst 11317 7048 11201 11318 11320
subst 11200 11310 11202 11315 11321
subst 11200 11202 11196 11309 11322
subst 11199 11197 11196 11323 11320
+ 1360 2440
+ 64 11325
+ 3478 11326
+ 6280 1017
+ 2129 11328
+ 3488 11329
= 11330 1
+ 3478 11325
+ 64 11332
+ 3488 11328
+ 2129 11334
= 11335 10384
= 11334 1
+ 3478 2440
+ 1360 11338
+ 3488 1017
+ 6280 11340
= 11341 11218
+ 3488 1
+ 1 3488
= 11343 11344
spec 15 3478 1184
spec 11345 2440 11346
refl 11339
law 11348
subst 11342 11338 11194 11347 11349
+ 3488 11218
+ 6280 11343
= 11351 11352
+ 3595 8
+ 3595 1
+ 5 11355
= 11354 11356
all 11357
spec 34 3478 1184
spec 11358 1360 11359
spec 11353 2440 11360
subst 11337 11339 11195 11350 11361
refl 11333
law 11363
subst 11336 11332 11195 11362 11364
+ 3488 10384
+ 2129 11343
= 11366 11367
spec 11358 64 11359
spec 11368 11325 11369
subst 11331 11333 11196 11365 11370
* 7048 1
+ 2440 11372
+ 3478 11373
+ 3488 11184
= 11375 11343
= 11184 1
+ 64 1360
+ 2440 11378
+ 2129 6280
+ 1017 11380
= 11381 1
+ 2440 1360
+ 64 11383
+ 1017 6280
+ 2129 11385
= 11386 10384
spec 9211 1360 9212
refl 11384
law 11389
subst 11387 11383 11325 11388 11390
spec 10559 1360 10566
subst 11382 11384 11326 11391 11392
= 11184 9209
= 11183 1
* 11201 1
* 11203 5
= 11397 1
+ 59 720
+ 69 1387
= 11400 1
+ 64 720
+ 2129 1387
= 11403 10384
refl 11402
law 11405
subst 11404 720 1360 11263 11406
= 11400 7305
refl 11399
law 11409
subst 11408 59 64 8571 11410
subst 11401 11402 11378 11407 11411
spec 11300 1 11306
subst 11398 11399 11378 11412 11413
= 11183 64
refl 11372
law 11416
subst 11415 7048 11201 11318 11417
subst 11395 11396 11378 11414 11418
refl 11373
law 11420
subst 11394 11372 11378 11419 11421
subst 11377 11379 11326 11393 11422
refl 11374
law 11424
subst 11376 11373 11326 11423 11425
+ 1 11184
= 11185 11427
+ 3783 11373
refl 11429
law 11430
subst 11428 3783 3478 11257 11431
subst 11193 11374 11327 11426 11432
subst 11193 11327 11196 11371 11433
subst 11193 11196 11197 11324 11434
subst 11187 128 17 11192 11435
subst 11176 7048 142 11182 11436
mp 11172 11173 11437
intro 11438
mp 11169 1184 11439
intro 11440
gen 11441
mp 131 1184 11442
intro 11443
dne 11444
mp 11165 1184 11445
intro 11446
gen 11447
mp 146 1184 11448
intro 11449
dne 11450
intro 11451
intro 11452
gen 11453
gen 11454
gen 11455
gen 11456
mp 173 11161 11457
intro 11458
+ 717 127
+ 11460 1
= 11461 148
imp 11462 89
all 11463
imp 11464 89
+ 998 142
+ 11466 1
= 11467 11460
imp 11468 89
all 11469
imp 11470 89
+ 11460 8
= 11472 148
spec 11469 8 1184
+ 11466 18
= 11475 6560
+ 11177 1
= 11475 11477
= 11475 1
+ 127 717
+ 5 11480
+ 1 11481
+ 7048 128
+ 11177 6908
= 1 11484
= 11484 1
+ 11201 6560
+ 11203 10450
= 11488 1
+ 1 11480
+ 5 11490
spec 32 11480 11103
+ 717 6560
+ 5 11493
+ 998 10450
+ 17 11495
= 11496 25
= 11495 1
+ 1 11460
+ 5 11466
= 11500 8
spec 6632 127 6633
refl 11499
law 11503
subst 11501 11460 11480 11502 11504
+ 1222 8
+ 5 6761
= 11506 11507
all 11508
spec 34 717 1184
spec 11509 1 11510
spec 6516 127 11511
subst 11498 11499 11490 11505 11512
refl 11494
law 11514
subst 11497 11493 11490 11513 11515
+ 11203 1
+ 17 5000
= 11517 11518
spec 11114 717 11115
spec 11519 6560 11520
subst 11489 11494 11491 11516 11521
subst 11489 11491 11482 11492 11522
+ 11201 128
+ 11203 6908
= 11525 11517
refl 11524
law 11527
subst 11526 128 6560 10536 11528
+ 1 6908
= 11484 11530
refl 11483
law 11532
subst 11531 7048 11201 11318 11533
subst 11486 11524 11487 11529 11534
subst 11486 11487 11482 11523 11535
subst 11485 11483 11482 11536 11533
+ 11480 13
+ 142 998
+ 11539 6976
= 11540 1
+ 1 11201
+ 127 11542
+ 5 11203
+ 142 11544
= 11545 1
+ 127 11201
+ 1 11547
+ 142 11203
+ 5 11549
= 11550 8
+ 142 25
= 11552 11111
spec 10598 5 10599
spec 11553 717 11554
refl 11548
law 11556
subst 11551 11547 11481 11555 11557
spec 10594 11201 10600
subst 11546 11548 11482 11558 11559
+ 717 13
+ 127 11561
+ 998 6976
+ 142 11563
= 11564 143
= 11563 1
+ 1 7048
+ 5 11177
= 11568 8
refl 11567
law 11570
subst 11569 7048 11201 11318 11571
spec 6516 5 11511
subst 11566 11567 11542 11572 11573
refl 11562
law 11575
subst 11565 11561 11542 11574 11576
+ 11539 1
+ 142 5000
= 11578 11579
= 7049 10595
all 11581
spec 23 127 1184
spec 11582 717 11583
spec 11580 13 11584
subst 11541 11562 11543 11577 11585
subst 11541 11543 11482 11560 11586
+ 11480 8
+ 11539 18
= 11589 11578
refl 11588
law 11591
subst 11590 8 13 6998 11592
+ 1 18
= 11475 11594
refl 11472
law 11596
subst 11595 11460 11480 11502 11597
subst 11479 11588 11538 11593 11598
subst 11479 11538 11482 11587 11599
subst 11479 11482 11483 11537 11600
subst 11478 128 17 11192 11601
subst 11476 7048 142 11182 11602
mp 11473 11474 11603
intro 11604
mp 11471 1184 11605
intro 11606
gen 11607
mp 131 1184 11608
intro 11609
dne 11610
mp 11465 1184 11611
intro 11612
gen 11613
mp 146 1184 11614
intro 11615
dne 11616
intro 11617
intro 11618
gen 11619
gen 11620
gen 11621
gen 11622
mp 160 11459 11623
intro 11624
= 10592 17
spec 4997 8 1184
+ 717 18
= 11628 1
= 11628 13
= 1 11085
refl 6908
law 11632
subst 11631 6908 127 1184 11633
subst 1732 127 6908 11634 1734
+ 1 10450
+ 11085 5
= 1 11637
= 11637 1
+ 17 717
+ 11640 5
= 11641 1
+ 5 5131
spec 32 142 11103
+ 17 7048
= 11645 25
spec 6272 1 6273
refl 10593
law 11648
subst 11646 143 5131 11647 11649
+ 11640 1
+ 17 4995
= 11651 11652
spec 11114 142 11115
spec 11653 1 11654
subst 11642 10593 11643 11650 11655
subst 11642 11643 11636 11644 11656
= 11637 13
spec 6272 5 6273
refl 7037
law 11660
subst 11658 6908 10450 11659 11661
subst 11639 11135 11636 11657 11662
subst 11638 7037 11636 11663 11661
+ 142 13
+ 717 6976
= 11666 1
+ 5 11085
= 11668 8
refl 11530
law 11670
subst 11669 6908 10450 11659 11671
spec 6517 1 6518
spec 10597 5 11673
subst 11667 11530 11636 11672 11674
= 11628 4995
refl 10592
law 11677
subst 11676 8 13 6998 11678
subst 11629 11665 11636 11675 11679
subst 11629 11636 7037 11664 11680
subst 11630 6908 127 11635 11681
subst 11629 128 17 11192 11682
mp 11626 11627 11683
intro 11684
mp 4999 1184 11685
intro 11686
gen 11687
mp 131 1184 11688
intro 11689
dne 11690
mp 10083 1184 11691
intro 11692
gen 11693
mp 131 1184 11694
intro 11695
dne 11696
intro 11697
intro 11698
gen 11699
gen 11700
gen 11701
mp 141 11625 11702
intro 11703
= 6065 1
spec 121 0 1184
= 10238 1
subst 11707 5 1 1184 6067
mp 11705 11706 11708
intro 11709
intro 11710
gen 11711
gen 11712
mp 126 11704 11713
intro 11714
= 8235 208
spec 115 51 1184
= 1 6
subst 11718 208 246 9081 10878
subst 9058 246 208 11719 9055
mp 11716 11717 11720
intro 11721
gen 11722
mp 118 11715 11723
intro 11724
spec 110 1 1184
mp 3 11726 4682
intro 11727
gen 11728
mp 113 11725 11729
intro 11730
= 8123 1
spec 105 0 1184
mp 11732 11733 9063
intro 11734
gen 11735
mp 108 11731 11736
intro 11737
* 1 0
= 11739 0
spec 100 0 1184
mul0 1
law 11742
mp 11740 11741 11743
intro 11744
gen 11745
mp 103 11738 11746
intro 11747
spec 95 1 1184
mp 56 11749 9074
intro 11750
gen 11751
mp 98 11748 11752
intro 11753
spec 90 51 1184
mp 53 11755 9701
intro 11756
gen 11757
mp 93 11754 11758
intro 11759
* 69 208
* 17 236
= 11761 11762
imp 84 11763
all 11764
* 59 0
* 5 11739
= 11766 11767
ind 84
* 69 0
= 11770 1
= 1933 70
= 1 3180
refl 11739
law 11774
subst 11773 11739 0 11743 11775
refl 3180
law 11777
subst 11772 0 11739 11776 11778
= 1 1933
subst 11780 3180 0 3188 11778
subst 2227 3180 11767 11779 11781
mul0 59
law 11783
subst 11771 0 11767 11782 11784
mp 11768 11769 11785
* 820 6
= 11787 1
+ 82 69
* 820 5
+ 11790 820
= 11791 1
+ 83 69
* 127 69
+ 11794 820
= 11795 1
+ 59 5
* 17 11797
+ 69 17
* 127 11799
= 11800 342
= 1 10424
mulS 5 1
law 11803
refl 236
law 11805
subst 11802 236 11797 11804 11806
refl 11798
law 11808
subst 11801 11797 236 11807 11809
= 1 11800
* 127 609
+ 11794 342
= 11812 11813
* 142 8
+ 751 753
= 11815 11816
all 11817
spec 74 17 1184
spec 11818 59 11819
spec 11814 5 11820
subst 11811 11798 11793 11821 11809
subst 11796 11798 11762 11810 11822
+ 1 820
= 11791 11824
refl 11789
law 11826
subst 11825 82 83 1184 11827
subst 11792 11793 11762 11823 11828
mulS 69 1
law 11830
subst 11788 11789 11762 11829 11831
intro 11832
gen 11833
mp 11765 11786 11834
gen 11835
gen 11836
mp 87 11760 11837
intro 11838
* 7008 5
= 11840 1
* 1 18
* 5 7008
= 11843 1
+ 1378 64
+ 2440 2129
= 11846 1
+ 70 64
+ 163 2129
= 11849 4433
spec 66 1 1184
spec 65 5 11851
refl 11848
law 11853
subst 11850 64 59 11852 11854
= 11846 10511
spec 65 17 11851
refl 11845
law 11858
subst 11856 1378 70 11857 11859
subst 11847 11848 77 11855 11860
* 5 128
+ 2440 59
= 11862 11863
spec 73 17 9708
spec 11864 5 11865
subst 11844 11845 77 11861 11866
* 7008 1
* 1 7008
= 11868 11869
spec 66 18 1184
spec 11870 1 11871
subst 11841 11842 77 11867 11872
gen 11873
gen 11874
gen 11875
mp 81 11839 11876
intro 11877
* 17 10655
+ 69 235
= 11879 11880
imp 72 11881
all 11882
* 5 8123
+ 59 3180
= 11884 11885
ind 72
* 17 6065
= 11888 1
= 69 1
+ 59 0
+ 69 0
= 11892 609
refl 11891
law 11894
subst 11893 0 3180 11781 11895
= 1 11892
add0 59
law 11898
subst 11897 11891 59 11899 11895
subst 11890 11891 11885 11896 11900
= 11888 70
refl 11884
law 11903
subst 11902 8123 1 9063 11904
subst 11889 59 11885 11901 11905
mp 11886 11887 11906
* 127 10670
= 11908 1
* 17 9
* 127 10668
= 11911 1
+ 68 17
* 127 18
+ 11914 127
= 11915 1
+ 71 17
+ 820 163
+ 11918 127
= 11919 1
+ 70 17
+ 69 11921
+ 163 127
+ 820 11923
= 11924 821
mulS 17 1
law 11926
subst 10341 235 11921 11927 10343
refl 11922
law 11929
subst 11925 11921 235 11928 11930
+ 11918 1
+ 820 4433
= 11932 11933
+ 4735 1
+ 872 8
= 11935 11936
all 11937
spec 23 69 1184
spec 11938 70 11939
spec 11934 17 11940
subst 11920 11922 11880 11931 11941
= 11915 6560
refl 11913
law 11944
subst 11943 68 71 1184 11945
subst 11916 11917 11880 11942 11946
mulS 17 8
law 11948
subst 11912 11913 11880 11947 11949
= 11908 342
refl 11879
law 11952
subst 11951 10655 9 10673 11953
subst 11909 11910 11880 11950 11954
intro 11955
gen 11956
mp 11883 11907 11957
gen 11958
gen 11959
mp 75 11878 11960
intro 11961
* 208 5
= 236 11963
imp 65 11964
all 11965
= 11739 48
ind 65
subst 10134 48 0 10133 10136
subst 3181 0 48 11969 11743
mp 11967 11968 11970
= 10424 1
= 11799 1
+ 64 5
* 6 17
= 1 11975
spec 62 1 1184
spec 61 5 11977
refl 11963
law 11979
subst 11976 11963 11974 11978 11980
= 11799 42
refl 11797
law 11983
subst 11982 59 64 1184 11984
subst 11973 11974 11963 11981 11985
subst 11972 11797 11963 11986 11804
intro 11987
gen 11988
mp 11966 11971 11989
gen 11990
mp 67 11962 11991
intro 11992
* 6 208
+ 236 208
= 11994 11995
imp 61 11996
all 11997
+ 11739 0
= 7655 11999
ind 61
= 7659 1
+ 3180 0
= 1 12003
add0 11739
law 12005
refl 11999
law 12007
subst 12004 11999 11739 12006 12008
subst 2227 11739 11999 12009 11776
subst 12002 0 11999 12010 7663
mp 12000 12001 12011
* 183 6
= 12013 1
+ 5029 183
= 12015 1
+ 60 6
+ 69 5
+ 12018 183
= 12019 1
+ 60 5
s 12021
+ 12018 17
s 12023
= 12024 1
+ 11797 1
s 12026
+ 11799 5
s 12028
= 12029 1
+ 11797 208
+ 11799 6
= 12032 10903
refl 12031
law 12034
subst 12033 11797 236 11807 12035
= 1 12032
addS 11797 1
law 12038
subst 12037 12031 12027 12039 12035
subst 12030 12031 11995 12036 12040
= 12024 208
+ 12018 1
+ 609 5
= 12043 12044
+ 4673 1
+ 821 5
= 12046 12047
all 12048
spec 29 59 1184
spec 12049 1 12050
spec 12045 5 12051
refl 12022
law 12053
subst 12042 12021 12026 12052 12054
subst 12025 12027 11995 12041 12055
addS 60 5
law 12057
subst 12020 12022 11995 12056 12058
= 12015 10907
subst 12060 58 60 1184 7792
subst 12016 12017 11995 12059 12061
mulS 6 1
law 12063
subst 12014 7790 11995 12062 12064
intro 12065
gen 12066
mp 11998 12012 12067
gen 12068
mp 63 11993 12069
intro 12070
* 51 208
= 12072 208
imp 56 12073
all 12074
* 51 0
= 12076 0
ind 56
mul0 51
law 12079
mp 12077 12078 12080
* 51 6
= 12082 1
+ 55 51
+ 2659 51
= 12085 1
+ 55 0
s 12087
+ 2659 0
s 12089
= 12090 1
subst 9073 55 1 1184 9076
= 12090 208
add0 55
law 12094
refl 12088
law 12096
subst 12093 12087 55 12095 12097
subst 12091 9044 208 12092 12098
addS 55 0
law 12100
subst 12086 12088 208 12099 12101
mulS 51 1
law 12103
subst 12083 12084 208 12102 12104
intro 12105
gen 12106
mp 12075 12081 12107
mp 57 12071 12108
intro 12109
= 9698 1
+ 11739 1
+ 3180 5
= 12113 1
= 12113 13
refl 12112
law 12116
subst 12115 11739 0 11743 12117
subst 12114 2 1 4682 12118
mulS 1 0
law 12120
subst 12111 12112 1 12119 12121
gen 12122
mp 54 12110 12123
intro 12124
* 0 208
= 12126 0
imp 49 12127
all 12128
= 356 0
ind 49
mp 12130 12131 1426
* 0 6
= 12133 1
+ 48 0
+ 4684 0
= 12136 1
add0 48
law 12138
subst 12137 48 0 1184 12139
mulS 0 1
law 12141
subst 12134 12135 0 12140 12142
intro 12143
gen 12144
mp 12129 12132 12145
mp 50 12125 12146
intro 12147
= 128 25
imp 12149 10350
= 143 8
imp 12151 4754
all 12152
spec 40 17 1184
spec 12153 5 12154
spec 12150 1 12155
= 150 1
= 6525 1
spec 14 5 9054
subst 12158 13 8 12159 1184
subst 12157 42 8 12160 6563
mp 36 12156 12161
intro 12162
gen 12163
gen 12164
gen 12165
mp 47 12148 12166
intro 12167
+ 17 208
= 12169 10655
imp 12170 37
imp 38 12171
all 12172
= 6065 8123
imp 12174 119
ind 38
subst 11707 8123 1 9063 1184
subst 888 6065 1 12177 10921
intro 12178
mp 12175 12176 12179
= 10984 9
inj 25 8
law 12182
+ 127 6
= 12184 1
subst 12185 10655 9 10673 1184
= 1 12184
addS 17 1
law 12188
refl 12169
law 12190
subst 12187 12169 10984 12189 12191
subst 10987 12169 9 12186 12192
mp 12181 12183 12193
mp 36 1184 12194
intro 12195
intro 12196
gen 12197
mp 12173 12180 12198
gen 12199
gen 12200
mp 41 12168 12201
intro 12202
+ 127 18
= 12204 1
+ 7008 5
= 12206 1
+ 6976 1
+ 7103 1
+ 17 128
= 12209 12210
spec 11114 17 11115
spec 12211 1 12212
= 12206 13
spec 6561 5 6562
refl 19
law 12216
subst 12214 18 6976 12215 12217
subst 12207 12208 31 12213 12218
= 1 12206
+ 7008 1
+ 127 25
= 12221 12222
= 7037 10592
all 12224
spec 23 17 1184
spec 12225 5 12226
spec 12223 1 12227
subst 12220 19 20 12228 12217
subst 12205 19 31 12219 12229
gen 12230
gen 12231
gen 12232
mp 35 12203 12233
intro 12234
+ 17 13
+ 150 17
= 1 12237
spec 12225 1 12226
spec 11113 5 12239
refl 26
law 12241
subst 12238 26 12236 12240 12242
= 12204 128
refl 20
law 12245
subst 12244 8 13 6998 12246
subst 12205 12236 26 12243 12247
subst 12207 20 26 12248 12228
gen 12249
gen 12250
gen 12251
mp 30 12235 12252
intro 12253
+ 18 208
+ 17 10655
= 12255 12256
imp 21 12257
all 12258
+ 8 0
+ 5 8123
= 12260 12261
ind 21
+ 18 0
= 12264 1
= 18 25
= 1 6065
refl 8123
law 12268
subst 12267 8123 1 9063 12269
refl 8
law 12271
subst 12266 1 8123 12270 12272
add0 8
law 12274
subst 12265 8 12261 12273 12275
mp 12262 12263 12276
+ 7008 6
= 12278 1
s 19
s 12206
= 12281 1
s 20
s 12204
= 12284 1
+ 17 9
+ 127 10668
= 12287 128
refl 12286
law 12289
subst 12288 9 10655 10676 12290
= 1 12287
addS 17 8
law 12293
subst 12292 12286 12283 12294 12290
subst 12285 12286 12256 12291 12295
= 12281 208
refl 12280
law 12298
subst 12297 19 20 1184 12299
subst 12282 12283 12256 12296 12300
addS 18 1
law 12302
subst 12279 12280 12256 12301 12303
intro 12304
gen 12305
mp 12259 12277 12306
gen 12307
gen 12308
mp 24 12254 12309
intro 12310
+ 208 5
= 10655 12312
imp 14 12313
all 12314
= 8123 2
ind 14
= 1 7038
refl 2
law 12319
subst 12318 2 1 4682 12320
subst 11705 1 2 12321 9063
mp 12316 12317 12322
s 13
+ 6 17
= 1 12325
spec 11 1 1184
spec 10 5 12327
refl 12312
law 12329
subst 12326 12312 12324 12328 12330
= 10668 208
refl 9
law 12333
subst 12332 8 13 1184 12334
subst 10669 12324 12312 12331 12335
subst 10915 9 12312 12336 10673
intro 12337
gen 12338
mp 12315 12323 12339
gen 12340
mp 16 12311 12341
intro 12342
+ 6 208
s 10655
= 12344 12345
imp 10 12346
all 12347
+ 208 0
= 12349 9059
ind 10
+ 6 0
= 12352 1
subst 10856 1 8123 12270 10878
add0 208
law 12355
subst 12353 208 9059 12354 12356
mp 12350 12351 12357
+ 183 6
= 12359 1
s 7
s 10916
= 12362 1
s 9
s 10668
= 12365 208
refl 12364
law 12367
subst 12366 9 10655 10676 12368
= 12362 208
refl 12361
law 12371
subst 12370 7 9 1184 12372
subst 12363 12364 12345 12369 12373
addS 6 1
law 12375
subst 12360 12361 12345 12374 12376
intro 12377
gen 12378
mp 12348 12358 12379
gen 12380
mp 12 12343 12381
intro 12382
+ 0 208
= 12384 208
imp 3 12385
all 12386
= 2298 0
ind 3
mp 12388 12389 2300
+ 0 6
= 12391 1
s 2
s 7038
= 12394 208
refl 12393
law 12396
subst 12395 2 1 1184 12397
addS 0 1
law 12399
subst 12392 12393 208 12398 12400
intro 12401
gen 12402
mp 12387 12390 12403
mp 4 12383 12404"
run_cmd ZsqrtdAntiPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdAntiReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdAntiPA.Peanis.Derives .pa [] target :=
  (ZsqrtdAntiPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdAntiPA.Peanis.Env) : ZsqrtdAntiPA.Peanis.Holds ρ target :=
  ZsqrtdAntiPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdAntiPA.Peanis.Derives .pa [] .bot := ZsqrtdAntiPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((n0 = (n5 * n5)) → False)) → ((((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * n2) * n2) + n5) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n5 : Nat, (((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False) → ((((((n1 = 0) → False) → (n3 = 0)) → ((((((n1 = 0) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n4) * n4)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n5 : Nat, (((((n0 * n3) * n3) + n5) = (((Nat.succ 0) * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → (((n1 = 0) → ((((n2 = 0) → ((((n3 = 0) → ((n4 = 0) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  ZsqrtdAntiPA.Peanis.export_negative verified ZsqrtdAntiPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((n0 = (n5 * n5)) → False)) → (((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n5 : Nat, (((((Nat.succ 0) * n2) * n2) + n5) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n5 : Nat, ((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n1) * n1)))))) → (((((n1 = 0) → False) → (n3 = 0)) ∧ ((((n1 = 0) → False) → (∃ n5 : Nat, (((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n4) * n4)))) ∧ (((n3 = 0) → False) → (∃ n5 : Nat, ((((n0 * n3) * n3) + n5) = (((Nat.succ 0) * n2) * n2)))))) → ((n1 = 0) ∧ ((n2 = 0) ∧ ((n3 = 0) ∧ (n4 = 0)))))))))))) :=
  ZsqrtdAntiPA.Peanis.export_correct verified ZsqrtdAntiPA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ZsqrtdAntiReplay
