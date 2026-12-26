-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FactorizationCardReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorizationCardKernel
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

end FactorizationCardKernel



namespace FactorizationCardKernel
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

end FactorizationCardKernel



namespace FactorizationCardKernel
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

end FactorizationCardKernel



namespace FactorizationCardKernel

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

end FactorizationCardKernel



namespace FactorizationCardKernel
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

end FactorizationCardKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorizationCardKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorizationCardKernel.Term.var
  | "z" => some ``FactorizationCardKernel.Term.zero
  | "s" => some ``FactorizationCardKernel.Term.succ
  | "+" => some ``FactorizationCardKernel.Term.add
  | "*" => some ``FactorizationCardKernel.Term.mul
  | "bot" => some ``FactorizationCardKernel.Form.bot
  | "=" => some ``FactorizationCardKernel.Form.eq
  | "in" => some ``FactorizationCardKernel.Form.mem
  | "imp" => some ``FactorizationCardKernel.Form.imp
  | "all" => some ``FactorizationCardKernel.Form.allN
  | "allS" => some ``FactorizationCardKernel.Form.allS
  | "refl" => some ``FactorizationCardKernel.Law.refl
  | "inj" => some ``FactorizationCardKernel.Law.injective
  | "nz" => some ``FactorizationCardKernel.Law.nonzero
  | "add0" => some ``FactorizationCardKernel.Law.addZero
  | "addS" => some ``FactorizationCardKernel.Law.addSucc
  | "mul0" => some ``FactorizationCardKernel.Law.mulZero
  | "mulS" => some ``FactorizationCardKernel.Law.mulSucc
  | "?" => some ``FactorizationCardKernel.Proof.hole
  | "hyp" => some ``FactorizationCardKernel.Proof.hyp
  | "law" => some ``FactorizationCardKernel.Proof.law
  | "intro" => some ``FactorizationCardKernel.Proof.intro
  | "mp" => some ``FactorizationCardKernel.Proof.app
  | "dne" => some ``FactorizationCardKernel.Proof.dne
  | "gen" => some ``FactorizationCardKernel.Proof.genN
  | "genS" => some ``FactorizationCardKernel.Proof.genS
  | "spec" => some ``FactorizationCardKernel.Proof.specN
  | "specS" => some ``FactorizationCardKernel.Proof.specS
  | "subst" => some ``FactorizationCardKernel.Proof.subst
  | "ind" => some ``FactorizationCardKernel.Proof.ind
  | "comp" => some ``FactorizationCardKernel.Proof.comp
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

end FactorizationCardKernel.Export



namespace FactorizationCardMeta.Direct
open FactorizationCardKernel Lean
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
  | term (t : FactorizationCardKernel.Term)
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

def termM : FactorizationCardKernel.Term → M Expr
  | .var n => do aM ``FactorizationCardKernel.Term.var #[← natM n]
  | .zero => cM ``FactorizationCardKernel.Term.zero
  | .succ x => do aM ``FactorizationCardKernel.Term.succ #[← termM x]
  | .add x y => do aM ``FactorizationCardKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FactorizationCardKernel.Term.mul #[← termM x,← termM y]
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

end FactorizationCardMeta.Direct

open FactorizationCardKernel Lean
namespace FactorizationCardMeta.Checked
open FactorizationCardMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FactorizationCardKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FactorizationCardKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FactorizationCardKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FactorizationCardMeta.Checked

namespace FactorizationCardMeta.Checked
open FactorizationCardKernel Lean Direct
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
end FactorizationCardMeta.Checked



namespace FactorizationCardReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorizationCardKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n3
= 27 0
imp 28 7
s 11
= 30 27
+ 13 3
= 32 1
imp 33 7
all 34
imp 35 7
imp 36 28
v n4
= 38 0
imp 39 28
* 1 11
s 41
= 4 42
imp 43 7
all 44
imp 45 7
v n2
* 3 42
+ 48 1
= 47 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 46 54
imp 55 7
s 47
+ 57 3
v n9
= 58 59
imp 60 7
all 61
imp 62 7
+ 30 3
* 57 27
s 65
= 64 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 11
= 38 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n11
* 11 80
s 81
+ 82 3
s 57
* 84 27
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 38 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 63 100
all 101
all 102
s 27
+ 104 3
v n7
s 106
* 107 11
s 108
= 105 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 27
= 47 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 103 123
imp 124 7
imp 125 7
imp 56 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
* 3 11
= 135 5
imp 136 7
imp 134 137
imp 138 7
imp 139 7
all 140
imp 141 7
= 4 13
imp 143 7
all 144
imp 145 7
imp 39 7
* 13 3
= 148 11
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 146 154
imp 155 7
imp 142 156
imp 157 7
imp 158 7
imp 40 159
imp 160 7
imp 161 7
imp 37 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 26 167
imp 26 7
= 47 0
imp 169 170
imp 171 7
imp 168 172
imp 173 7
+ 1 3
= 175 42
imp 176 7
all 177
imp 178 7
+ 48 0
= 47 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
s 38
* 188 11
s 189
= 105 190
imp 191 7
all 192
imp 193 7
* 3 190
+ 195 27
= 47 196
imp 197 7
all 198
imp 199 7
imp 200 7
imp 194 201
imp 202 7
= 58 13
imp 204 7
all 205
imp 206 7
= 58 107
imp 208 7
all 209
imp 210 7
v n14
* 11 212
s 213
+ 214 3
= 215 86
imp 216 7
all 217
imp 218 7
+ 91 213
= 38 220
imp 221 7
all 222
imp 223 7
imp 224 7
imp 219 225
imp 226 7
imp 79 227
imp 211 228
all 229
all 230
s 5
s 232
* 233 11
s 234
= 105 235
imp 236 7
all 237
imp 238 7
* 3 235
+ 240 27
= 47 241
imp 242 7
all 243
imp 244 7
imp 245 7
imp 239 246
imp 247 7
imp 248 7
imp 231 249
imp 250 7
imp 251 7
imp 56 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 257 7
all 258
imp 259 7
= 12 59
imp 261 7
all 262
imp 263 7
+ 84 3
s 104
* 266 38
s 267
= 265 268
imp 269 7
all 270
imp 271 7
* 3 268
+ 273 57
= 5 274
imp 275 7
all 276
imp 277 7
imp 278 7
imp 272 279
imp 280 7
imp 264 281
imp 264 7
= 58 268
imp 284 7
all 285
imp 286 7
+ 273 47
= 5 288
imp 289 7
all 290
imp 291 7
imp 292 7
imp 287 293
imp 294 7
imp 283 295
imp 296 7
imp 282 297
imp 298 7
imp 299 7
imp 260 300
imp 301 7
imp 302 7
all 303
imp 304 7
imp 79 305
imp 207 306
all 307
all 308
imp 309 7
imp 203 310
imp 311 7
imp 312 7
imp 187 313
imp 314 7
imp 315 7
all 316
imp 317 7
imp 318 7
all 319
imp 320 7
= 3 47
imp 321 322
imp 174 323
imp 31 324
imp 29 325
imp 26 326
all 327
all 328
all 329
all 330
all 331
= 12 106
imp 333 7
all 334
imp 335 7
= 3 13
imp 19 337
imp 336 338
all 339
imp 340 7
imp 146 341
imp 342 7
+ 106 3
= 344 1
imp 345 7
all 346
imp 347 7
imp 348 39
= 5 0
imp 350 39
v n10
= 58 352
imp 353 7
all 354
imp 355 7
v n12
* 11 357
s 358
+ 359 3
= 360 86
imp 361 7
all 362
imp 363 7
+ 91 358
= 38 365
imp 366 7
all 367
imp 368 7
imp 369 7
imp 364 370
imp 371 7
imp 79 372
imp 356 373
all 374
all 375
v n8
s 377
* 378 11
s 379
= 105 380
imp 381 7
all 382
imp 383 7
* 3 380
+ 385 27
= 47 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 56 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 135 13
imp 406 7
imp 405 407
imp 408 7
imp 409 7
all 410
imp 411 7
= 4 106
imp 413 7
all 414
imp 415 7
imp 350 7
* 106 3
= 418 11
imp 419 7
all 420
imp 421 7
imp 422 7
imp 417 423
imp 416 424
imp 425 7
imp 412 426
imp 427 7
imp 428 7
imp 351 429
imp 430 7
imp 431 7
imp 349 432
imp 433 7
imp 434 7
all 435
imp 436 7
imp 343 437
imp 343 7
imp 439 28
imp 440 7
imp 438 441
imp 442 7
* 11 352
s 444
+ 445 3
= 446 86
imp 447 7
all 448
imp 449 7
+ 91 444
= 38 451
imp 452 7
all 453
imp 454 7
imp 455 7
imp 450 456
imp 457 7
imp 79 458
imp 211 459
all 460
all 461
imp 462 249
imp 463 7
imp 464 7
imp 56 465
imp 466 7
imp 467 7
all 468
imp 469 7
imp 470 7
all 471
imp 472 7
+ 232 3
= 474 11
imp 475 7
all 476
imp 477 7
+ 188 3
* 232 11
s 480
= 479 481
imp 482 7
all 483
imp 484 7
* 3 481
+ 486 38
= 47 487
imp 488 7
all 489
imp 490 7
imp 491 7
imp 485 492
imp 493 7
= 58 106
imp 495 7
all 496
imp 497 7
v n15
* 11 499
s 500
+ 501 3
= 502 86
imp 503 7
all 504
imp 505 7
+ 91 500
= 38 507
imp 508 7
all 509
imp 510 7
imp 511 7
imp 506 512
imp 513 7
imp 79 514
imp 211 515
all 516
all 517
imp 518 249
imp 519 7
imp 520 7
imp 56 521
imp 522 7
imp 523 7
all 524
imp 525 7
imp 526 7
all 527
imp 528 7
= 12 352
imp 530 7
all 531
imp 532 7
imp 533 281
imp 533 7
imp 535 295
imp 536 7
imp 534 537
imp 538 7
imp 539 7
imp 529 540
imp 541 7
imp 542 7
all 543
imp 544 7
imp 79 545
imp 498 546
all 547
all 548
imp 549 7
imp 494 550
imp 551 7
imp 552 7
imp 187 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 558 7
all 559
imp 560 7
= 11 27
imp 561 562
imp 478 563
imp 473 564
imp 443 565
imp 147 566
imp 343 567
all 568
all 569
all 570
all 571
all 572
all 573
imp 574 7
imp 332 575
imp 576 7"
noncomputable def certificate : FactorizationCardKernel.Proof :=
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
= 356 6
imp 357 89
all 358
imp 359 89
all 360
= 279 17
imp 362 89
all 363
imp 364 89
imp 365 89
imp 278 366
imp 367 89
imp 368 89
all 369
imp 370 89
all 371
all 372
imp 316 307
all 374
all 375
all 376
all 377
imp 307 89
all 379
imp 380 89
all 381
all 382
all 383
s 51
+ 385 1
* 51 5
s 387
= 386 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 51
= 17 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
= 169 0
imp 402 89
all 403
imp 404 89
* 5 240
s 406
+ 407 1
s 168
* 409 112
s 410
= 408 411
imp 412 89
all 413
imp 414 89
* 1 411
+ 416 406
= 127 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
imp 307 424
imp 405 425
all 426
all 427
imp 401 89
imp 428 429
imp 430 89
imp 431 89
imp 401 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
= 356 17
imp 442 89
all 443
imp 444 89
= 356 5
imp 446 89
all 447
imp 448 89
= 356 69
imp 450 89
all 451
imp 452 89
imp 449 453
imp 445 454
all 455
all 456
* 112 1
= 458 17
imp 459 89
all 460
imp 461 89
= 458 69
imp 463 89
all 464
imp 465 89
imp 462 466
all 467
all 468
all 469
imp 173 108
all 471
all 472
= 25 69
imp 474 89
all 475
imp 476 89
imp 449 477
all 478
all 479
= 8 112
imp 481 89
all 482
imp 483 89
= 59 17
imp 485 89
all 486
imp 487 89
imp 484 488
imp 449 489
all 490
imp 121 89
imp 491 492
imp 493 89
imp 494 89
imp 449 495
imp 496 89
imp 497 89
all 498
imp 499 89
all 500
all 501
imp 449 197
all 503
* 5 5
* 5 505
s 506
= 58 507
imp 508 89
all 509
imp 510 89
imp 449 511
all 512
* 112 17
* 514 59
* 148 70
= 515 516
all 517
all 518
all 519
all 520
= 356 127
imp 522 89
all 523
imp 524 89
= 8 127
imp 526 89
all 527
imp 528 89
= 59 240
imp 530 89
all 531
imp 532 89
imp 529 533
imp 449 534
all 535
= 25 112
imp 537 89
all 538
imp 539 89
* 168 240
s 541
* 542 5
* 261 240
s 544
* 545 1
s 546
= 543 547
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 234 554
imp 540 555
imp 536 556
imp 525 557
all 558
all 559
all 560
all 561
s 70
* 5 563
+ 564 1
* 17 565
s 566
s 69
* 568 563
= 567 569
all 570
all 571
all 572
= 59 112
imp 574 89
all 575
imp 576 89
imp 204 577
imp 449 578
all 579
= 7 112
imp 581 89
all 582
imp 583 89
* 6 127
s 585
* 586 1
* 323 17
s 588
= 587 589
imp 590 89
all 591
imp 592 89
imp 584 593
all 594
imp 595 89
all 596
imp 597 89
imp 580 598
imp 445 599
all 600
all 601
s 266
+ 514 5
* 603 604
+ 17 605
* 1 604
+ 607 17
* 608 261
+ 609 5
= 606 610
all 611
all 612
all 613
all 614
* 323 1
= 616 5
imp 617 89
all 618
imp 619 89
+ 240 5
= 621 329
imp 622 89
all 623
imp 624 89
imp 625 89
imp 327 626
imp 627 89
imp 620 628
imp 336 629
all 630
all 631
all 632
all 633
all 634
= 356 112
imp 636 89
all 637
imp 638 89
= 59 127
imp 640 89
all 641
imp 642 89
imp 484 643
imp 449 644
all 645
= 5 329
imp 647 89
all 648
imp 649 89
imp 650 89
imp 327 651
imp 652 89
= 169 240
imp 654 89
all 655
imp 656 89
v n6
* 168 658
s 659
= 7 660
imp 661 89
all 662
imp 663 89
v n7
* 1 660
+ 666 5
= 665 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 664 672
imp 673 89
= 112 667
imp 675 89
all 676
imp 677 89
imp 678 89
imp 664 679
imp 680 89
imp 674 681
imp 657 682
all 683
all 684
imp 685 89
imp 653 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 484 691
imp 646 692
imp 639 693
all 694
all 695
all 696
all 697
imp 307 529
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
imp 674 722
imp 657 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 491 730
imp 449 731
all 732
all 733
all 734
all 735
+ 261 1
s 246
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
= 169 658
imp 752 89
all 753
imp 754 89
* 168 665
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
imp 771 307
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
imp 804 674
imp 657 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 240 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 674
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 665
s 830
+ 831 1
= 832 411
imp 833 89
all 834
imp 835 89
+ 416 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 307 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 401 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 658
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 240
s 869
+ 870 1
s 238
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
imp 401 891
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
= 70 5
imp 909 89
all 910
imp 911 89
= 458 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 462 917
all 918
all 919
all 920
* 5 658
s 922
+ 923 1
= 924 411
imp 925 89
all 926
imp 927 89
+ 416 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 307 936
imp 405 937
all 938
all 939
= 737 388
imp 941 89
all 942
imp 943 89
+ 393 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 401 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 401 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 665
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 411
imp 1000 89
all 1001
imp 1002 89
+ 416 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 307 1011
imp 996 1012
all 1013
all 1014
* 241 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 401 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 239 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 401 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 411
imp 1088 89
all 1089
imp 1090 89
+ 416 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 307 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 401 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 658
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 240 112
s 1123
+ 1124 1
+ 658 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 401 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 239 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 401 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 401 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 514 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 386 240
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 411
imp 1238 89
all 1239
imp 1240 89
+ 416 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 307 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 401 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 240 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 665
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 401 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 643
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 240 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 401 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 386 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
= 239 112
imp 1441 89
all 1442
imp 1443 89
s 146
+ 1445 1
= 1446 148
imp 1447 89
all 1448
imp 1449 89
imp 108 1450
imp 445 1451
imp 1444 1452
all 1453
all 1454
all 1455
all 1456
imp 1429 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
all 1464
= 386 112
imp 1466 89
all 1467
imp 1468 89
imp 1042 488
all 1470
imp 1333 1400
imp 1264 1403
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1219 1273
imp 1233 1478
imp 1479 89
imp 1477 1480
imp 1481 89
imp 1482 89
imp 1402 1483
imp 1484 89
imp 1485 89
imp 1472 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 121
all 1492
imp 1471 1493
imp 1493 1471
imp 1495 89
imp 1494 1496
imp 1497 89
imp 192 1498
imp 1469 1499
all 1500
all 1501
all 1502
= 386 17
imp 1504 89
all 1505
imp 1506 89
imp 965 89
= 1 17
imp 1508 1509
imp 577 1510
all 1511
imp 1512 89
imp 1507 1513
imp 1514 89
= 113 51
imp 1516 89
all 1517
imp 1518 89
imp 1519 1400
imp 1335 1400
= 64 127
imp 1522 89
imp 1042 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 916 89
imp 1372 1529
imp 1469 1530
imp 1531 89
imp 1528 1532
imp 1533 89
imp 1534 89
imp 1521 1535
imp 1536 89
imp 1537 89
imp 1520 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1515 1543
imp 1515 89
imp 1545 191
imp 1546 89
imp 1544 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
all 1552
all 1553
imp 1209 643
all 1555
imp 1429 1556
all 1557
all 1558
all 1559
all 1560
= 0 0
imp 1562 1400
= 64 0
imp 1564 89
imp 1042 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 89
imp 1571 1529
imp 1469 1572
imp 1573 89
imp 1570 1574
imp 1575 89
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1579 89
imp 1520 1580
imp 1581 89
imp 1582 1400
all 1583
all 1584
all 1585
imp 1429 1401
all 1587
all 1588
all 1589
all 1590
+ 658 1
= 1592 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1335
= 127 0
imp 1598 1335
v n11
* 5 1600
s 1601
+ 1602 1
= 1603 411
imp 1604 89
all 1605
imp 1606 89
+ 416 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 307 1615
imp 1277 1616
all 1617
all 1618
imp 1619 1297
imp 1620 89
imp 1621 89
imp 401 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1043 240
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 386 658
imp 1638 89
all 1639
imp 1640 89
imp 1598 89
* 658 1
= 1643 112
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1599 1654
imp 1655 89
imp 1656 89
imp 1597 1657
imp 1658 89
imp 1596 1400
imp 1598 1400
imp 996 1616
all 1662
all 1663
imp 1664 1031
imp 1665 89
imp 1666 89
imp 401 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 64 240
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1643 5
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1642 1687
imp 1641 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1661 1693
imp 1694 89
imp 1695 89
imp 1660 1696
imp 1697 89
= 112 5
imp 1698 1699
imp 1659 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
imp 1363 1523
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1372 1273
imp 1233 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1336 1718
imp 1719 89
imp 1720 89
imp 1334 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1264 1523
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1521 1734
imp 1735 89
imp 1736 89
imp 1472 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 104
imp 1726 1743
all 1744
all 1745
all 1746
all 1747
= 1 112
imp 1508 1749
imp 643 1750
all 1751
imp 1752 89
imp 1469 1753
imp 1754 89
= 1 127
imp 1508 1756
imp 533 1757
all 1758
imp 1759 89
imp 1412 1760
imp 1761 89
imp 1762 1491
imp 1762 89
imp 1764 191
imp 1765 89
imp 1763 1766
imp 1767 89
imp 1768 121
all 1769
imp 1471 1770
imp 1770 1471
imp 1772 89
imp 1771 1773
imp 1774 89
imp 192 1775
imp 1755 1776
all 1777
all 1778
all 1779
imp 1399 1218
imp 1598 1218
imp 1168 1352
imp 1783 89
imp 1784 89
imp 401 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 1677
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1642 1418
imp 1412 1799
imp 1800 89
imp 1798 1801
imp 1802 89
imp 1803 89
imp 1782 1804
imp 1805 89
imp 1806 89
imp 1781 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1755 1812
imp 1755 89
imp 1814 1400
imp 1815 89
imp 1813 1816
imp 1817 89
imp 1209 1677
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 1801
imp 1824 89
imp 1825 89
imp 1661 1826
imp 1827 89
imp 1828 89
imp 1401 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1755 1834
imp 1814 191
imp 1836 89
imp 1835 1837
imp 1838 89
imp 1839 104
imp 1818 1840
all 1841
all 1842
all 1843
all 1844
= 59 658
imp 1846 89
all 1847
imp 1848 89
= 1 240
imp 1508 1850
imp 1849 1851
all 1852
imp 1853 89
imp 1233 1854
imp 1855 89
imp 1630 1677
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 1690
imp 1862 89
imp 1863 89
imp 1599 1864
imp 1865 89
imp 1866 89
imp 1597 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1856 1872
imp 1856 89
imp 1874 1218
imp 1875 89
imp 1873 1876
imp 1877 89
imp 643 540
imp 540 643
imp 1880 89
imp 1879 1881
imp 1882 89
imp 1114 1883
imp 1878 1884
imp 1372 1885
imp 1856 1886
all 1887
all 1888
all 1889
all 1890
all 1891
= 356 388
imp 1893 89
all 1894
imp 1895 89
+ 393 0
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
= 169 1281
imp 1905 89
all 1906
imp 1907 89
v n14
* 5 1909
s 1910
+ 1911 1
= 1912 411
imp 1913 89
all 1914
imp 1915 89
+ 416 1910
= 127 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 307 1924
imp 1908 1925
all 1926
all 1927
s 241
* 1929 5
s 1930
= 737 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 112
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
imp 1944 89
imp 1928 1945
imp 1946 89
imp 1947 89
imp 401 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 59 795
imp 1957 89
all 1958
imp 1959 89
+ 409 1
s 261
* 1962 127
s 1963
= 1961 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 168
= 240 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1960 1977
imp 1960 89
= 169 1964
imp 1980 89
all 1981
imp 1982 89
+ 1969 17
= 240 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1979 1991
imp 1992 89
imp 1978 1993
imp 1994 89
imp 1995 89
imp 1956 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 307 2001
imp 755 2002
all 2003
all 2004
imp 2005 89
imp 751 2006
imp 2007 89
imp 2008 89
imp 1904 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 1509
imp 117 2018
imp 1878 2019
imp 1372 2020
imp 1856 2021
all 2022
all 2023
all 2024
all 2025
all 2026
imp 860 449
all 2028
all 2029
imp 449 2030
all 2031
imp 192 108
imp 912 2033
all 2034
all 2035
= 356 240
imp 2037 89
all 2038
imp 2039 89
imp 1209 108
imp 1195 2041
imp 132 2042
imp 2040 2043
all 2044
all 2045
all 2046
all 2047
all 2048
imp 1209 186
imp 1195 2050
imp 1444 2051
imp 1233 2052
all 2053
all 2054
all 2055
all 2056
all 2057
= 386 5
imp 2059 89
all 2060
imp 2061 89
imp 860 186
all 2063
all 2064
imp 2062 2065
all 2066
imp 1460 234
all 2068
imp 192 2069
all 2070
all 2071
imp 1400 89
imp 1549 584
all 2074
imp 2073 2075
all 2076
all 2077
= 6 112
imp 1878 2018
imp 2079 2080
imp 1372 2081
imp 1856 2082
all 2083
all 2084
all 2085
all 2086
all 2087
= 59 665
imp 2089 89
all 2090
imp 2091 89
= 1 658
imp 1508 2093
imp 2092 2094
all 2095
imp 2096 89
imp 1641 2097
imp 2098 89
+ 665 1
= 2100 51
imp 2101 89
all 2102
imp 2103 89
imp 2104 1598
= 240 0
imp 2106 1598
= 169 1234
imp 2108 89
all 2109
imp 2110 89
v n12
* 5 2112
s 2113
+ 2114 1
= 2115 411
imp 2116 89
all 2117
imp 2118 89
+ 416 2113
= 127 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 307 2127
imp 2111 2128
all 2129
all 2130
s 762
* 2132 5
s 2133
= 737 2134
imp 2135 89
all 2136
imp 2137 89
* 1 2134
+ 2139 112
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
imp 2147 89
imp 2131 2148
imp 2149 89
imp 2150 89
imp 401 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 64 658
imp 2160 89
imp 2159 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
= 386 665
imp 2167 89
all 2168
imp 2169 89
imp 2106 89
* 665 1
= 2172 5
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2170 2178
imp 2179 89
imp 2166 2180
imp 2181 89
imp 2182 89
imp 2107 2183
imp 2184 89
imp 2185 89
imp 2105 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2099 2191
imp 2099 89
imp 2193 1335
imp 2194 89
imp 2192 2195
imp 2196 89
imp 1908 1250
all 2198
all 2199
imp 2200 1945
imp 2201 89
imp 2202 89
imp 401 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
+ 241 1
= 2212 5
imp 2213 89
all 2214
imp 2215 89
v n15
* 5 2217
s 2218
+ 2219 1
= 2220 411
imp 2221 89
all 2222
imp 2223 89
+ 416 2218
= 127 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 307 2232
imp 1908 2233
all 2234
all 2235
imp 2236 1945
imp 2237 89
imp 2238 89
imp 401 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 59 1234
imp 2248 89
all 2249
imp 2250 89
imp 2251 1977
imp 2251 89
imp 2253 1991
imp 2254 89
imp 2252 2255
imp 2256 89
imp 2257 89
imp 2247 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 307 2263
imp 996 2264
all 2265
all 2266
imp 2267 89
imp 1066 2268
imp 2269 89
imp 2270 89
imp 1904 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
= 5 112
imp 2279 2280
imp 2216 2281
imp 2211 2282
imp 2197 2283
imp 1642 2284
imp 2099 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
hyp
mp 2088 2293 2293
mp 2292 2294 2293
intro 2295
intro 2296
= 59 762
imp 2298 89
all 2299
imp 2300 89
= 1 665
imp 1508 2302
imp 2301 2303
all 2304
imp 2305 89
imp 2170 2306
imp 2307 89
+ 762 1
= 2309 51
imp 2310 89
all 2311
imp 2312 89
imp 2313 2106
= 658 0
imp 2315 2106
= 169 1600
imp 2317 89
all 2318
imp 2319 89
v n13
* 5 2321
s 2322
+ 2323 1
= 2324 411
imp 2325 89
all 2326
imp 2327 89
+ 416 2322
= 127 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 307 2336
imp 2320 2337
all 2338
all 2339
s 795
* 2341 5
s 2342
= 737 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 112
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2340 2357
imp 2358 89
imp 2359 89
imp 401 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 64 665
imp 2369 89
imp 2368 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
= 386 762
imp 2376 89
all 2377
imp 2378 89
imp 2315 89
* 762 1
= 2381 5
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2379 2387
imp 2388 89
imp 2375 2389
imp 2390 89
imp 2391 89
imp 2316 2392
imp 2393 89
imp 2394 89
imp 2314 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2308 2400
imp 2308 89
imp 2402 1598
imp 2403 89
imp 2401 2404
imp 2405 89
= 1329 127
imp 2407 89
all 2408
imp 2409 89
v n16
* 5 2411
s 2412
+ 2413 1
= 2414 411
imp 2415 89
all 2416
imp 2417 89
+ 416 2412
= 127 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 307 2426
imp 1908 2427
all 2428
all 2429
imp 2430 1945
imp 2431 89
imp 2432 89
imp 401 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 59 1600
imp 2442 89
all 2443
imp 2444 89
imp 2445 1977
imp 2445 89
imp 2447 1991
imp 2448 89
imp 2446 2449
imp 2450 89
imp 2451 89
imp 2441 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 307 2457
imp 1165 2458
all 2459
all 2460
imp 2461 89
imp 1351 2462
imp 2463 89
imp 2464 89
imp 1904 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 1756
imp 2410 2474
imp 2406 2475
imp 2171 2476
imp 2308 2477
= 1 762
imp 1508 2479
imp 1960 2480
all 2481
imp 2482 89
imp 2379 2483
imp 2484 89
+ 795 1
= 2486 51
imp 2487 89
all 2488
imp 2489 89
imp 2490 2315
= 665 0
imp 2492 2315
= 169 2112
imp 2494 89
all 2495
imp 2496 89
imp 2497 1925
all 2498
all 2499
s 1234
* 2501 5
s 2502
= 737 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 112
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 2500 2517
imp 2518 89
imp 2519 89
imp 401 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
= 64 762
imp 2529 89
imp 2528 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 386 795
imp 2536 89
all 2537
imp 2538 89
imp 2492 89
* 795 1
= 2541 5
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2539 2547
imp 2548 89
imp 2535 2549
imp 2550 89
imp 2551 89
imp 2493 2552
imp 2553 89
imp 2554 89
imp 2491 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2485 2560
imp 2485 89
imp 2562 2106
imp 2563 89
imp 2561 2564
imp 2565 89
= 1592 17
imp 2567 89
all 2568
imp 2569 89
v n17
* 5 2571
s 2572
+ 2573 1
= 2574 411
imp 2575 89
all 2576
imp 2577 89
+ 416 2572
= 127 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 307 2586
imp 1908 2587
all 2588
all 2589
imp 2590 1945
imp 2591 89
imp 2592 89
imp 401 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 59 2112
imp 2602 89
all 2603
imp 2604 89
imp 2605 1977
imp 2605 89
imp 2607 1991
imp 2608 89
imp 2606 2609
imp 2610 89
imp 2611 89
imp 2601 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 307 2617
imp 755 2618
all 2619
all 2620
imp 2621 89
imp 751 2622
imp 2623 89
imp 2624 89
imp 1904 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 1850
imp 2570 2634
imp 2566 2635
imp 2380 2636
imp 2485 2637
all 2638
= 1 795
imp 1508 2640
imp 2251 2641
all 2642
imp 2643 89
imp 2539 2644
imp 2645 89
+ 1234 1
= 2647 51
imp 2648 89
all 2649
imp 2650 89
imp 2651 1335
= 762 0
imp 2653 1335
imp 1277 2233
all 2655
all 2656
imp 2657 1297
imp 2658 89
imp 2659 89
imp 401 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
= 64 795
imp 2669 89
imp 2668 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
= 386 1234
imp 2676 89
all 2677
imp 2678 89
imp 2653 89
* 1234 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2679 2687
imp 2688 89
imp 2675 2689
imp 2690 89
imp 2691 89
imp 2654 2692
imp 2693 89
imp 2694 89
imp 2652 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2646 2700
imp 2646 89
imp 2702 1218
imp 2703 89
imp 2701 2704
imp 2705 89
v n18
* 5 2707
s 2708
+ 2709 1
= 2710 411
imp 2711 89
all 2712
imp 2713 89
+ 416 2708
= 127 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 307 2722
imp 1908 2723
all 2724
all 2725
imp 2726 1945
imp 2727 89
imp 2728 89
imp 401 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 59 2321
imp 2738 89
all 2739
imp 2740 89
imp 2741 1977
imp 2741 89
imp 2743 1991
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
imp 2737 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 307 2753
imp 755 2754
all 2755
all 2756
imp 2757 89
imp 751 2758
imp 2759 89
imp 2760 89
imp 1904 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 1509
imp 117 2770
imp 2706 2771
imp 2540 2772
imp 2646 2773
all 2774
all 2775
= 1 1234
imp 1508 2777
imp 2445 2778
all 2779
imp 2780 89
imp 2679 2781
imp 2782 89
+ 1600 1
= 2784 51
imp 2785 89
all 2786
imp 2787 89
imp 2788 1335
imp 1277 2427
all 2790
all 2791
imp 2792 1297
imp 2793 89
imp 2794 89
imp 401 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 1677
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
= 386 1600
imp 2809 89
all 2810
imp 2811 89
* 1600 1
= 2813 5
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 1642 2818
imp 2812 2819
imp 2820 89
imp 2808 2821
imp 2822 89
imp 2823 89
imp 1599 2824
imp 2825 89
imp 2826 89
imp 2789 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2783 2832
imp 2783 89
imp 2834 1218
imp 2835 89
imp 2833 2836
imp 2837 89
v n19
* 5 2839
s 2840
+ 2841 1
= 2842 411
imp 2843 89
all 2844
imp 2845 89
+ 416 2840
= 127 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
imp 307 2854
imp 1908 2855
all 2856
all 2857
imp 2858 1945
imp 2859 89
imp 2860 89
imp 401 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 1996
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 307 2874
imp 755 2875
all 2876
all 2877
imp 2878 89
imp 751 2879
imp 2880 89
imp 2881 89
imp 1904 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 1509
imp 117 2891
imp 2838 2892
imp 1372 2893
imp 2783 2894
all 2895
all 2896
all 2897
spec 2026 240 2293
spec 2898 127 2899
spec 2776 112 2900
spec 2639 17 2901
spec 2478 5 2902
mp 2099 2903 2293
mp 1642 2904 2293
mp 2197 2905 2293
= 239 261
imp 2907 89
all 2908
imp 2909 89
= 2212 6
imp 2911 89
all 2912
imp 2913 89
= 1329 5
imp 2915 89
all 2916
imp 2917 89
imp 2914 2918
spec 472 112 2293
spec 2919 17 2920
= 737 127
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
= 239 5
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
= 7 238
imp 2932 89
all 2933
imp 2934 89
imp 2931 2935
spec 236 168 2293
spec 2936 112 2937
= 2212 240
imp 2939 89
all 2940
imp 2941 89
spec 181 127 2293
= 8 240
imp 2944 89
all 2945
imp 2946 89
+ 861 1
= 2948 17
imp 2949 89
all 2950
imp 2951 89
= 2948 5
imp 2953 89
all 2954
imp 2955 89
imp 108 2956
imp 2952 2957
+ 1281 1
= 2959 17
imp 2960 89
all 2961
imp 2962 89
= 2959 5
imp 2964 89
all 2965
imp 2966 89
imp 108 2967
imp 2963 2968
all 2969
spec 125 238 2293
spec 2970 1 2971
spec 2958 127 2972
mp 2216 2973 2293
spec 2035 1 2293
spec 2034 127 2975
imp 533 2925
imp 2925 533
imp 2978 89
imp 2977 2979
= 169 2132
imp 2981 89
all 2982
imp 2983 89
imp 2984 1616
all 2985
all 2986
s 861
* 2988 5
s 2989
= 737 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 112
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
imp 2987 3004
imp 3005 89
imp 3006 89
imp 401 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 239 240
imp 3016 89
all 3017
imp 3018 89
imp 1849 3019
imp 3019 1849
imp 3021 89
imp 3020 3022
imp 3023 89
imp 3015 3024
imp 2406 3025
imp 2171 3026
imp 2308 3027
imp 755 2128
all 3029
all 3030
imp 3031 849
imp 3032 89
imp 3033 89
imp 401 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 25 658
imp 3043 89
all 3044
imp 3045 89
imp 2092 3046
imp 3046 2092
imp 3048 89
imp 3047 3049
imp 3050 89
imp 3042 3051
imp 2566 3052
imp 2380 3053
imp 2485 3054
all 3055
imp 755 2337
all 3057
all 3058
imp 3059 849
imp 3060 89
imp 3061 89
imp 401 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 2301 540
imp 540 2301
imp 3072 89
imp 3071 3073
imp 3074 89
imp 3070 3075
imp 2706 3076
imp 2540 3077
imp 2646 3078
all 3079
all 3080
imp 755 1925
all 3082
all 3083
imp 3084 849
imp 3085 89
imp 3086 89
imp 401 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 1883
imp 2838 3096
imp 1372 3097
imp 2783 3098
all 3099
all 3100
all 3101
spec 1891 240 2293
spec 3102 127 3103
spec 3081 112 3104
spec 3056 168 3105
spec 3028 1 3106
mp 2099 3107 2293
mp 1642 3108 2293
mp 2197 3109 2293
mp 2211 3110 2293
mp 2978 2293 2293
intro 3112
intro 3113
mp 2980 3111 3114
intro 3115
dne 3116
mp 2925 3117 2293
mp 533 2976 3118
mp 1642 3119 2293
mp 2947 2974 3120
mp 2942 2943 3121
intro 3122
mp 2926 2938 3123
mp 2910 2921 3124
mp 132 2906 3125
mp 2279 3126 2293
intro 3127
intro 3128
intro 3129
intro 3130
intro 3131
intro 3132
gen 3133
gen 3134
gen 3135
gen 3136
gen 3137
gen 3138
mp 2292 2297 3139
intro 3140
imp 1030 2268
imp 3142 89
imp 3143 89
imp 1904 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 1749
imp 132 3153
imp 2197 3154
imp 1642 3155
imp 2099 3156
= 1329 17
imp 3158 89
all 3159
imp 3160 89
imp 755 2458
all 3162
all 3163
imp 3164 89
imp 751 3165
imp 3166 89
imp 3167 89
imp 1904 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 1756
imp 3161 3177
imp 2406 3178
imp 2171 3179
imp 2308 3180
all 3181
imp 2490 1335
imp 2492 1335
imp 1277 1925
all 3185
all 3186
imp 3187 1297
imp 3188 89
imp 3189 89
imp 401 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 2530
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 2549
imp 3204 89
imp 3205 89
imp 3184 3206
imp 3207 89
imp 3208 89
imp 3183 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 2485 3214
imp 2562 1218
imp 3216 89
imp 3215 3217
imp 3218 89
imp 2633 1509
imp 117 3220
imp 3219 3221
imp 2380 3222
imp 2485 3223
all 3224
all 3225
imp 2668 1677
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 1642 2686
imp 2679 3232
imp 3233 89
imp 3231 3234
imp 3235 89
imp 3236 89
imp 1599 3237
imp 3238 89
imp 3239 89
imp 2652 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 2646 3245
imp 3246 2704
imp 3247 89
imp 2737 1996
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 307 3253
imp 755 3254
all 3255
all 3256
imp 3257 89
imp 751 3258
imp 3259 89
imp 3260 89
imp 1904 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 1509
imp 117 3270
imp 3248 3271
imp 1372 3272
imp 2646 3273
all 3274
all 3275
all 3276
spec 2026 127 2293
spec 3277 112 3278
spec 3226 17 3279
spec 3182 5 3280
spec 3157 1 3281
mp 1856 3282 2293
mp 1372 3283 2293
mp 1878 3284 2293
= 737 168
imp 3286 89
all 3287
imp 3288 89
= 239 6
imp 3290 89
all 3291
imp 3292 89
imp 3293 707
spec 472 17 2293
spec 3294 5 3295
= 1 168
refl 6
law 3298
subst 3297 6 112 2293 3299
imp 2104 1400
imp 2106 1400
imp 996 2128
all 3303
all 3304
imp 3305 1031
imp 3306 89
imp 3307 89
imp 401 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 2161
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 2180
imp 3322 89
imp 3323 89
imp 3302 3324
imp 3325 89
imp 3326 89
imp 3301 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 2099 3332
imp 2193 191
imp 3334 89
imp 3333 3335
imp 3336 89
= 7 240
imp 3338 89
all 3339
imp 3340 89
imp 3337 3341
imp 2315 1400
imp 1042 2370
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 2380 1529
imp 1469 3349
imp 3350 89
imp 3348 3351
imp 3352 89
imp 3353 89
imp 3343 3354
imp 3355 89
imp 3356 89
imp 1520 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 1515 3362
imp 3363 1547
imp 3364 89
= 7 658
imp 3366 89
all 3367
imp 3368 89
imp 3365 3369
all 3370
imp 1642 3371
spec 2077 112 2293
spec 3372 127 3373
mp 1372 3374 2293
spec 3342 17 3375
mp 1878 3376 2293
subst 2930 112 6 3300 3377
mp 3289 3296 3378
mp 117 3285 3379
mp 2017 3380 2293
intro 3381
intro 3382
intro 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 2088 3141 3391
intro 3392
= 7 127
imp 3394 89
all 3395
imp 3396 89
= 1 5
mp 1546 2293 2293
intro 3399
intro 3400
mp 1548 2293 3401
intro 3402
dne 3403
mp 1545 3404 2293
refl 1
law 3406
subst 3398 1 0 3405 3407
= 0 17
imp 3409 89
= 2 112
imp 3411 89
all 3412
imp 3413 89
= 0 1
imp 3415 89
imp 3416 449
imp 97 3417
spec 210 0 2293
spec 3418 17 3419
spec 97 17 2293
mp 3414 3420 3421
refl 0
law 3423
subst 191 0 17 2293 3424
mp 1218 2293 3425
intro 3426
mp 3410 3422 3427
subst 3397 0 1 3408 3428
mp 584 2293 3429
intro 3430
imp 1834 3397
imp 1491 234
all 3433
imp 192 3434
spec 2071 5 2293
spec 3435 17 3436
mp 1219 3437 2293
spec 3432 1 3438
mp 1544 2293 2293
intro 3440
intro 3441
mp 1548 2293 3442
intro 3443
dne 3444
mp 1515 3445 2293
mp 1543 3439 3446
mp 584 2293 3447
intro 3448
mp 1545 3431 3449
intro 3450
dne 3451
intro 3452
gen 3453
intro 3454
gen 3455
gen 3456
mp 2078 3393 3457
intro 3458
imp 1399 89
imp 1209 89
all 3461
imp 755 1250
all 3463
all 3464
imp 3465 849
imp 3466 89
imp 3467 89
imp 401 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
spec 907 112 2293
spec 3479 5 3480
= 737 5
imp 3482 89
all 3483
imp 3484 89
= 239 17
imp 3486 89
all 3487
imp 3488 89
imp 108 2930
imp 3489 3490
= 2212 17
imp 3492 89
all 3493
imp 3494 89
imp 108 2216
imp 3495 3496
all 3497
spec 125 168 2293
spec 3498 1 3499
spec 3491 112 3500
imp 1363 2930
imp 755 1616
all 3503
all 3504
imp 3505 849
imp 3506 89
imp 3507 89
imp 401 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 186
all 3517
spec 2066 127 2293
imp 1333 89
= 1592 5
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3525 3369
spec 236 127 2293
spec 3526 51 3527
mp 3520 3528 2293
mp 1233 3519 3529
spec 3518 17 3530
spec 3502 1 3531
mp 1209 3532 2293
mp 3485 3501 3533
spec 2034 112 2975
spec 641 5 2293
imp 1363 1365
imp 1659 3537
= 1364 658
imp 3539 89
imp 2159 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
= 2172 17
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 2171 3550
imp 2170 3551
imp 3552 89
imp 3545 3553
imp 3554 89
imp 3555 89
imp 2107 3556
imp 3557 89
imp 3558 89
imp 2105 3559
imp 3560 89
imp 1630 1676
imp 3561 3562
all 3563
imp 2313 1218
imp 2315 1218
imp 1165 2337
all 3567
all 3568
imp 3569 1352
imp 3570 89
imp 3571 89
imp 401 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 1364 665
imp 3581 89
imp 3580 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 2381 17
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 2380 3592
imp 2379 3593
imp 3594 89
imp 3587 3595
imp 3596 89
imp 3597 89
imp 3566 3598
imp 3599 89
imp 3600 89
imp 3565 3601
imp 3602 89
imp 3316 2160
imp 3603 3604
all 3605
all 3606
imp 2490 1218
imp 1165 1925
all 3609
all 3610
imp 3611 1352
imp 3612 89
imp 3613 89
imp 401 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 1366
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
= 2541 17
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 1372 3632
imp 2539 3633
imp 3634 89
imp 3627 3635
imp 3636 89
imp 3637 89
imp 1336 3638
imp 3639 89
imp 3640 89
imp 3608 3641
imp 3642 89
imp 996 2337
all 3644
all 3645
imp 3646 1031
imp 3647 89
imp 3648 89
imp 401 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 1265
imp 3643 3658
all 3659
all 3660
all 3661
spec 1394 127 2293
spec 3662 112 3663
spec 3607 17 3664
spec 3564 5 3665
spec 3538 1 3666
mp 1388 3667 2293
mp 1209 3668 2293
mp 1265 3536 3669
intro 3670
mp 643 3535 3671
mp 1372 3672 2293
mp 529 3534 3673
mp 2925 2293 3674
intro 3675
gen 3676
mp 3462 3481 3677
intro 3678
dne 3679
mp 812 2293 3680
intro 3681
imp 1723 1334
imp 1698 1660
all 3684
imp 3316 1403
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 1219 2177
imp 2170 3691
imp 3692 89
imp 3690 3693
imp 3694 89
imp 3695 89
imp 1402 3696
imp 3697 89
imp 3698 89
imp 3301 3699
imp 3700 89
imp 3701 3301
all 3702
all 3703
spec 1590 112 2293
spec 3704 17 3705
spec 3685 5 3706
spec 3683 1 3707
mp 1429 3708 2293
mp 1399 3709 2293
refl 5
law 3711
subst 1509 5 0 3710 3712
subst 3397 0 5 3713 3428
mp 812 2293 3714
intro 3715
mp 3460 3682 3716
intro 3717
dne 3718
mp 812 2293 3719
intro 3720
gen 3721
mp 1459 2293 3722
intro 3723
dne 3724
intro 3725
gen 3726
intro 3727
gen 3728
gen 3729
mp 2072 3459 3730
intro 3731
= 1961 5
imp 3733 89
all 3734
imp 3735 89
imp 992 3736
all 3737
imp 2064 3738
all 3739
imp 964 449
all 3741
ind 2064
imp 405 845
all 3744
all 3745
imp 3746 953
imp 3747 89
imp 3748 89
imp 401 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 965
spec 967 5 2293
spec 3758 1 3759
mp 964 3760 2293
subst 3398 1 51 3761 3407
spec 92 51 2293
subst 449 51 1 3762 3763
intro 3764
gen 3765
mp 3742 3743 3766
imp 1042 89
all 3768
imp 1114 89
all 3770
imp 3771 89
spec 907 17 2293
spec 3772 5 3773
+ 1962 1
= 3775 17
imp 3776 89
all 3777
imp 3778 89
= 3775 6
imp 3780 89
all 3781
imp 3782 89
+ 872 1
= 3784 168
imp 3785 89
all 3786
imp 3787 89
= 3784 5
imp 3789 89
all 3790
imp 3791 89
imp 186 3792
imp 3788 3793
+ 1929 1
= 3795 17
imp 3796 89
all 3797
imp 3798 89
= 3795 5
imp 3800 89
all 3801
imp 3802 89
imp 108 3803
imp 3799 3804
all 3805
spec 125 409 2293
spec 3806 193 3807
spec 3794 5 3808
= 3784 6
imp 3810 89
all 3811
imp 3812 89
imp 2930 3813
spec 175 168 2293
spec 3814 1 3815
imp 1793 2930
spec 3817 1 2293
mp 1042 3818 2293
mp 3485 3816 3819
mp 3783 3809 3820
imp 1908 1012
all 3822
all 3823
= 239 1931
imp 3825 89
all 3826
imp 3827 89
+ 1936 127
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 3824 3837
imp 3838 89
imp 3839 89
imp 401 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
= 737 261
imp 3849 89
all 3850
imp 3851 89
= 239 238
imp 3853 89
all 3854
imp 3855 89
imp 2984 1100
all 3857
all 3858
imp 3859 3004
imp 3860 89
imp 3861 89
imp 401 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 186
imp 1195 3871
imp 3856 3872
imp 1233 3873
= 2212 241
imp 3875 89
all 3876
imp 3877 89
= 239 1283
imp 3879 89
all 3880
imp 3881 89
+ 1288 127
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 89
imp 1280 3891
imp 3892 89
imp 3893 89
imp 401 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
= 169 2341
imp 3903 89
all 3904
imp 3905 89
imp 3906 1250
all 3907
all 3908
s 1281
* 3910 5
s 3911
= 737 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 112
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3909 3926
imp 3927 89
imp 3928 89
imp 401 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 186
imp 3902 3938
imp 3878 3939
imp 1641 3940
all 3941
= 2948 112
imp 3943 89
all 3944
imp 3945 89
imp 2111 1616
all 3947
all 3948
= 239 2134
imp 3950 89
all 3951
imp 3952 89
+ 2139 127
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3961 89
imp 3949 3962
imp 3963 89
imp 3964 89
imp 401 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 1675 186
imp 3973 3974
imp 3946 3975
imp 2170 3976
all 3977
all 3978
imp 1165 2128
all 3980
all 3981
imp 3982 1184
imp 3983 89
imp 3984 89
imp 401 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3316 186
imp 3993 3994
imp 1444 3995
imp 2379 3996
all 3997
all 3998
all 3999
spec 2057 112 2293
spec 4000 17 4001
spec 3979 168 4002
spec 3942 1 4003
spec 3874 5 4004
mp 1412 4005 2293
spec 92 168 2293
mp 3852 4006 4007
mp 1042 4008 2293
mp 3848 4009 2293
mp 234 3821 4010
mp 3779 2293 4011
intro 4012
gen 4013
mp 3769 3774 4014
intro 4015
dne 4016
intro 4017
gen 4018
intro 4019
gen 4020
mp 3740 3767 4021
intro 4022
gen 4023
mp 2067 3732 4024
intro 4025
* 17 240
+ 4027 1
= 4028 5
imp 4029 89
all 4030
imp 4031 89
= 169 4027
imp 4033 89
all 4034
imp 4035 89
* 112 658
= 737 4037
imp 4038 89
all 4039
imp 4040 89
+ 4037 1
= 4042 5
imp 4043 89
all 4044
imp 4045 89
imp 4046 3485
imp 4041 4047
all 3491
* 5 127
spec 125 6 2293
spec 4049 4050 4051
spec 4048 1 4052
* 51 17
s 4054
+ 4055 1
= 4056 4027
imp 4057 89
all 4058
imp 4059 89
= 169 4055
imp 4061 89
all 4062
imp 4063 89
* 51 112
s 4065
= 737 4066
imp 4067 89
all 4068
imp 4069 89
+ 4066 1
= 4071 5
imp 4072 89
all 4073
imp 4074 89
imp 4075 3485
imp 4070 4076
spec 4049 388 4051
spec 4077 4050 4078
= 6 388
= 168 1
imp 4081 3485
spec 110 6 2293
spec 4082 388 4083
+ 51 5
= 1 4055
= 4055 1
+ 5 51
= 25 42
spec 15 5 2293
spec 4089 51 4090
+ 17 51
= 1 4092
= 4092 1
+ 5 0
s 4095
+ 17 0
s 4097
= 4098 193
add0 5
law 4100
refl 4096
law 4102
subst 4099 4095 5 4101 4103
addS 5 0
law 4105
subst 4094 4096 6 4104 4106
refl 4088
law 4108
subst 4093 4088 6 4107 4109
= 4055 193
spec 56 5 2293
refl 388
law 4113
subst 4111 387 5 4112 4114
subst 4087 6 4088 4110 4115
subst 4087 4088 4085 4091 4116
subst 4086 388 4085 4117 4114
subst 4081 4088 4085 4091 4110
subst 4081 4085 388 4118 4119
mp 4080 4084 4120
mp 4064 4079 4121
* 240 17
+ 4123 1
= 4124 4027
imp 4125 89
all 4126
imp 4127 89
= 4056 4123
imp 4129 89
all 4130
imp 4131 89
* 658 112
= 4071 4133
imp 4134 89
all 4135
imp 4136 89
+ 4133 1
= 4138 5
imp 4139 89
all 4140
imp 4141 89
imp 4142 4075
imp 4137 4143
* 51 127
s 4145
+ 4146 1
= 4147 17
imp 4148 89
all 4149
imp 4150 89
= 4147 5
imp 4152 89
all 4153
imp 4154 89
imp 108 4155
imp 4151 4156
all 4157
* 127 5
spec 125 388 2293
spec 4158 4159 4160
spec 4144 4050 4161
= 25 17
imp 4163 89
all 4164
imp 4165 89
* 658 5
= 4071 4167
imp 4168 89
all 4169
imp 4170 89
imp 121 4171
imp 639 4172
imp 1641 4173
* 665 5
= 4056 4175
imp 4176 89
all 4177
imp 4178 89
imp 108 4179
imp 445 4180
imp 2170 4181
all 4182
= 4056 148
imp 4184 89
all 4185
imp 4186 89
imp 108 4187
imp 445 4188
imp 1469 4189
all 4190
all 4191
spec 1456 51 2293
spec 4192 127 4193
spec 4183 5 4194
spec 4174 5 4195
mp 1233 4196 2293
imp 1308 449
imp 3516 449
all 4199
spec 2031 127 2293
= 356 385
imp 4202 89
all 4203
imp 4204 89
imp 2062 449
imp 4205 4206
imp 108 449
imp 445 4208
all 4209
spec 125 51 2293
spec 4210 385 4211
spec 4207 127 4212
spec 102 51 2293
mp 4205 4213 4214
mp 1233 4215 2293
mp 2040 4201 4216
spec 4200 112 4217
spec 4198 5 4218
mp 1195 4219 2293
mp 445 4197 4220
spec 92 5 2293
mp 4166 4221 4222
mp 4132 4162 4223
= 4159 4050
= 4123 1
imp 4226 4142
spec 110 4159 2293
spec 4227 4050 4228
* 1 240
= 1268 4230
spec 66 127 2293
spec 4231 5 4232
mp 4225 4229 4233
mp 4128 4224 4234
mp 4060 4122 4235
mp 4036 4053 4236
* 127 665
s 4238
+ 4239 1
= 4240 2990
imp 4241 89
all 4242
imp 4243 89
+ 2995 4238
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 3859 4253
imp 4254 89
imp 4255 89
imp 401 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
= 356 658
imp 4265 89
all 4266
imp 4267 89
= 2212 127
imp 4269 89
all 4270
imp 4271 89
* 240 762
s 4273
+ 4274 1
= 4275 3912
imp 4276 89
all 4277
imp 4278 89
+ 3917 4273
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
imp 4287 89
imp 3909 4288
imp 4289 89
imp 4290 89
imp 401 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 1363 4046
imp 4299 4300
imp 4272 4301
imp 4268 4302
= 356 665
imp 4304 89
all 4305
imp 4306 89
= 2948 240
imp 4308 89
all 4309
imp 4310 89
= 169 2501
imp 4312 89
all 4313
imp 4314 89
imp 4315 1616
all 4316
all 4317
s 2132
* 4319 5
s 4320
= 239 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 127
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4318 4335
imp 4336 89
imp 4337 89
imp 401 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 1630 108
imp 4346 4347
imp 4311 4348
imp 4307 4349
all 4350
= 356 762
imp 4352 89
all 4353
imp 4354 89
= 2959 112
imp 4356 89
all 4357
imp 4358 89
s 1600
= 169 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 2128
all 4365
all 4366
s 2341
* 4368 5
s 4369
= 239 4370
imp 4371 89
all 4372
imp 4373 89
* 1 4370
+ 4375 127
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
imp 4383 89
imp 4367 4384
imp 4385 89
imp 4386 89
imp 401 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 3316 108
imp 4395 4396
imp 4359 4397
imp 4355 4398
all 4399
all 4400
= 356 795
imp 4402 89
all 4403
imp 4404 89
imp 3569 1184
imp 4406 89
imp 4407 89
imp 401 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 3657 108
imp 4416 4417
imp 132 4418
imp 4405 4419
all 4420
all 4421
all 4422
spec 2048 127 2293
spec 4423 261 4424
spec 4401 17 4425
spec 4351 4050 4426
spec 4303 1 4427
mp 2040 4428 4216
mp 1444 4429 2293
* 112 762
s 4431
+ 4432 1
= 4433 3912
imp 4434 89
all 4435
imp 4436 89
+ 3917 4431
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 4445 89
imp 3909 4446
imp 4447 89
imp 4448 89
imp 401 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 1308 4457
imp 865 1616
all 4459
all 4460
* 112 795
s 4462
+ 4463 1
= 4464 874
imp 4465 89
all 4466
imp 4467 89
+ 879 4462
= 17 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 89
imp 4461 4477
imp 4478 89
imp 4479 89
imp 401 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 3516 4488
all 4489
spec 902 127 2293
spec 4490 112 4491
spec 4458 5 4492
mp 1195 4493 2293
mp 4264 4430 4494
mp 1209 4495 2293
mp 4032 4237 4496
intro 4497
intro 4498
intro 4499
intro 4500
gen 4501
gen 4502
gen 4503
gen 4504
gen 4505
mp 2058 4026 4506
intro 4507
imp 192 121
imp 916 4509
spec 2035 5 2293
spec 4510 1 4511
= 2212 1283
imp 4513 89
all 4514
imp 4515 89
+ 1288 240
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 1280 4525
imp 4526 89
imp 4527 89
imp 401 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 1363 916
imp 4536 4537
imp 2410 4538
= 1592 240
imp 4540 89
all 4541
imp 4542 89
imp 1630 912
imp 3973 4544
imp 4543 4545
all 4546
= 2100 112
imp 4548 89
all 4549
imp 4550 89
imp 2320 2128
all 4552
all 4553
= 239 2343
imp 4555 89
all 4556
imp 4557 89
+ 2348 127
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
imp 4566 89
imp 4554 4567
imp 4568 89
imp 4569 89
imp 401 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 3316 912
imp 4578 4579
imp 4551 4580
all 4581
all 4582
imp 3657 912
imp 4416 4584
imp 132 4585
all 4586
all 4587
all 4588
spec 1216 127 2293
spec 4589 112 4590
spec 4583 17 4591
spec 4547 5 4592
spec 4539 1 4593
mp 132 4594 2293
mp 1195 4595 2293
mp 1209 4596 2293
mp 912 4512 4597
imp 449 3416
spec 189 0 2293
spec 4599 1 4600
imp 1363 449
mp 2040 4201 2293
spec 4200 17 4603
spec 4602 1 4604
mp 1209 4605 2293
mp 449 4601 4606
subst 3398 1 0 2293 3407
mp 3415 4607 4608
intro 4609
mp 192 4598 4610
intro 4611
intro 4612
intro 4613
intro 4614
gen 4615
gen 4616
gen 4617
gen 4618
gen 4619
mp 2049 4508 4620
intro 4621
+ 148 1
= 4623 17
imp 4624 89
all 4625
imp 4626 89
= 113 148
imp 4628 89
all 4629
imp 4630 89
= 128 146
imp 4632 89
all 4633
imp 4634 89
= 147 5
imp 4636 89
all 4637
imp 4638 89
imp 4639 707
imp 4635 4640
imp 108 2918
imp 3161 4642
all 4643
spec 125 17 2293
spec 4644 70 4645
spec 4641 5 4646
= 128 4159
imp 4648 89
all 4649
imp 4650 89
imp 449 4651
spec 479 17 2293
spec 4652 1 4653
spec 3418 1 3419
spec 97 1 2293
mp 97 4655 4656
subst 191 0 1 2293 3424
mp 191 2293 4658
intro 4659
mp 3416 4657 4660
mp 449 4654 4661
mp 4631 4647 4662
= 148 1
imp 4664 4639
spec 110 70 2293
spec 4665 5 4666
mp 909 4667 2293
mp 4627 4663 4668
intro 4669
= 17 1
* 17 0
mul0 17
law 4673
= 148 458
refl 70
law 4676
subst 4675 1 0 2293 4677
subst 4664 4672 0 4674 4678
= 1 148
subst 4680 70 5 2293 4677
subst 4671 70 0 4679 4681
mp 1400 2293 4682
intro 4683
mp 192 4670 4684
mp 117 2293 4685
intro 4686
gen 4687
mp 911 2293 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
mp 2036 4622 4695
intro 4696
imp 992 449
all 4698
imp 2029 4699
all 4700
ind 2029
mp 3742 4702 3766
imp 3824 1945
imp 4704 89
imp 4705 89
imp 401 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
* 1 127
= 5 4715
imp 4716 89
imp 1793 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4714 4722
imp 865 1100
all 4724
all 4725
imp 4726 981
imp 4727 89
imp 4728 89
imp 401 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
= 5 4230
imp 4738 89
imp 1264 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4737 4744
all 4745
spec 1053 17 2293
spec 4746 5 4747
spec 4723 1 4748
mp 992 4749 2293
mp 1044 2293 2293
intro 4751
intro 4752
mp 1046 2293 4753
intro 4754
dne 4755
subst 1509 5 1043 4756 3712
spec 456 1 2293
spec 455 112 4758
imp 1793 449
spec 4760 1 2293
mp 1042 2293 2293
intro 4762
intro 4763
mp 1046 2293 4764
intro 4765
dne 4766
mp 1042 4761 4767
mp 449 4759 4768
mp 525 4769 2293
subst 449 1043 5 4757 4770
mp 445 2293 4771
intro 4772
gen 4773
mp 1049 4750 4774
intro 4775
dne 4776
intro 4777
gen 4778
intro 4779
gen 4780
mp 4701 4703 4781
intro 4782
gen 4783
mp 2032 4697 4784
intro 4785
= 17 127
= 25 665
imp 4788 89
all 4789
imp 4790 89
imp 4791 3398
= 2100 17
imp 4793 89
all 4794
imp 4795 89
imp 4796 2093
imp 4797 89
imp 4792 4798
imp 4799 89
imp 307 4800
all 4801
imp 2947 4802
all 4803
= 128 240
imp 4805 89
all 4806
imp 4807 89
= 17 112
imp 4808 4809
imp 2410 4787
imp 4811 89
imp 4810 4812
* 241 17
s 4814
= 7 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 5
= 112 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
= 1329 658
imp 4829 89
all 4830
imp 4831 89
imp 4832 1756
imp 4543 1850
imp 4834 89
imp 4833 4835
imp 4836 89
imp 4828 4837
= 128 127
imp 4839 89
all 4840
imp 4841 89
spec 4803 112 2293
spec 92 112 2293
mp 4842 4843 4844
spec 4838 17 4845
mp 751 4846 2293
mp 4811 2293 2293
intro 4848
intro 4849
mp 4813 4847 4850
intro 4851
dne 4852
mp 2410 4853 2293
intro 4854
= 7 411
imp 4856 89
all 4857
imp 4858 89
+ 416 5
= 127 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
= 1 6
imp 996 4868
= 2100 168
imp 4870 89
all 4871
imp 4872 89
imp 4873 2093
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4867 4877
all 4878
imp 3341 4879
imp 4803 4880
all 4881
= 2 127
imp 4883 89
all 4884
imp 4885 89
= 7 4055
imp 4887 89
all 4888
imp 4889 89
* 1 4055
+ 4891 5
= 112 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4890 4897
imp 4898 89
= 2 658
imp 4900 89
all 4901
imp 4902 89
imp 4903 191
= 1592 0
imp 4905 89
all 4906
imp 4907 89
imp 4908 1850
imp 4909 89
imp 4904 4910
imp 4911 89
imp 4899 4912
all 4913
imp 4886 4914
ind 4803
= 356 4055
imp 4917 89
all 4918
imp 4919 89
+ 4891 0
= 112 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
= 169 4066
imp 4929 89
all 4930
imp 4931 89
* 1 4066
+ 4933 17
= 127 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
= 7 4066
imp 4942 89
all 4943
imp 4944 89
+ 4933 5
= 127 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
imp 4953 104
imp 4941 4954
= 169 4146
imp 4956 89
all 4957
imp 4958 89
* 1 4146
+ 4960 17
= 240 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
= 7 4146
imp 4969 89
all 4970
imp 4971 89
+ 4960 5
= 240 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 104
imp 4968 4981
all 4982
= 169 545
imp 4984 89
all 4985
imp 4986 89
* 1 545
+ 4988 17
= 658 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
= 7 545
imp 4997 89
all 4998
imp 4999 89
+ 4988 5
= 658 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 104
imp 4996 5009
all 5010
all 5011
= 665 329
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 327 5017
imp 5018 89
= 665 341
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 340 5024
imp 5025 89
imp 5026 104
imp 5019 5027
all 5028
all 5029
all 5030
spec 354 17 2293
spec 5031 5 5032
spec 5012 0 5033
spec 4983 1 5034
spec 4955 0 5035
mp 4899 5036 2293
mp 4928 5037 2293
intro 5038
mp 4904 2293 5039
imp 216 89
all 5041
imp 5042 89
imp 5043 3415
imp 97 5044
spec 214 0 2293
spec 5045 240 5046
spec 97 240 2293
mp 4903 5047 5048
mp 4908 5049 2293
subst 104 0 240 5050 5038
intro 5051
mp 4909 5040 5052
intro 5053
intro 5054
gen 5055
intro 5056
mp 4915 4916 5057
imp 348 89
all 5059
= 7 542
imp 5061 89
all 5062
imp 5063 89
* 1 542
+ 5065 5
= 658 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
= 665 300
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 298 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
all 5086
spec 383 112 2293
spec 5087 17 5088
spec 5076 5 5089
= 737 762
imp 5091 89
all 5092
imp 5093 89
= 5 168
imp 5094 5095
= 2309 261
imp 5097 89
all 5098
imp 5099 89
= 5 665
imp 5100 5101
imp 5102 89
imp 5096 5103
imp 5104 89
imp 2984 2233
all 5106
all 5107
imp 5108 3004
imp 5109 89
imp 5110 89
imp 401 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
* 872 240
s 5120
= 1961 5121
imp 5122 89
all 5123
imp 5124 89
* 1 5121
+ 5126 168
= 658 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5125 5132
imp 5133 89
imp 2251 5134
= 169 5121
imp 5136 89
all 5137
imp 5138 89
+ 5126 17
= 658 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 2253 5147
imp 5148 89
imp 5135 5149
imp 5150 89
imp 5151 89
imp 5119 5152
imp 5153 89
imp 5154 89
all 5155
= 737 665
imp 5157 89
all 5158
imp 5159 89
= 239 762
imp 5161 89
all 5162
imp 5163 89
* 238 240
s 5165
= 7 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 5
= 658 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 3906 2427
all 5180
all 5181
imp 5182 3926
imp 5183 89
imp 5184 89
imp 401 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
* 1929 658
s 5194
= 1961 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 168
= 665 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 2445 5208
= 169 5195
imp 5210 89
all 5211
imp 5212 89
+ 5200 17
= 665 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 2447 5221
imp 5222 89
imp 5209 5223
imp 5224 89
imp 5225 89
imp 5193 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5179 5231
imp 5164 5232
* 1962 665
s 5234
= 1961 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 168
= 762 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 2605 5248
= 169 5235
imp 5250 89
all 5251
imp 5252 89
+ 5240 17
= 762 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 2607 5261
imp 5262 89
imp 5249 5263
imp 5264 89
imp 5265 89
imp 2601 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 674 5271
imp 1277 5272
all 5273
spec 5274 17 2293
spec 5233 1 5275
mp 5160 5276 2293
mp 348 5277 2293
= 239 795
imp 5279 89
all 5280
imp 5281 89
= 17 261
imp 5282 5283
= 2486 238
imp 5285 89
all 5286
imp 5287 89
= 17 762
imp 5288 5289
imp 5290 89
imp 5284 5291
imp 5292 89
= 128 795
imp 5294 89
all 5295
imp 5296 89
imp 5297 2280
= 2486 127
imp 5299 89
all 5300
imp 5301 89
= 5 762
imp 5302 5303
imp 5304 89
imp 5298 5305
imp 5306 89
imp 5282 89
mp 5282 2293 2293
intro 5309
dne 5310
intro 5311
mp 5284 2293 5312
= 112 1
mp 5304 2293 2293
intro 5315
intro 5316
mp 5306 2293 5317
intro 5318
dne 5319
+ 2341 1
= 5321 238
imp 5322 89
all 5323
imp 5324 89
+ 2501 1
= 5326 6
imp 5327 89
all 5328
imp 5329 89
= 2647 5
imp 5331 89
all 5332
imp 5333 89
imp 5330 5334
spec 472 762 2293
spec 5335 112 5336
imp 2216 89
= 7 241
imp 5339 89
all 5340
imp 5341 89
imp 5338 5342
spec 236 261 2293
spec 5343 762 5344
mp 5308 5345 2293
mp 5325 5337 5346
mp 5302 5320 5347
= 737 5121
imp 5349 89
all 5350
imp 5351 89
+ 5126 112
= 658 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
= 239 5195
imp 5361 89
all 5362
imp 5363 89
+ 5200 127
= 665 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
= 7 5195
imp 5373 89
all 5374
imp 5375 89
+ 5200 5
= 665 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5376 5382
imp 5383 89
imp 5384 5314
imp 5372 5385
* 2988 665
s 5387
= 169 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 17
= 762 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
= 7 5388
imp 5402 89
all 5403
imp 5404 89
+ 5393 5
= 762 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5405 5411
imp 5412 89
imp 5413 104
imp 5401 5414
all 5415
* 261 762
s 5417
= 169 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 17
= 795 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
= 7 5418
imp 5432 89
all 5433
imp 5434 89
+ 5423 5
= 795 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 104
imp 5431 5444
all 5445
all 5446
= 1234 329
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 327 5452
imp 5453 89
= 1234 341
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 340 5459
imp 5460 89
imp 5461 104
imp 5454 5462
all 5463
all 5464
all 5465
spec 354 240 2293
spec 5466 127 5467
spec 5447 261 5468
spec 5416 17 5469
spec 5386 5 5470
mp 5360 5471 2293
imp 2251 5282
imp 5282 2251
imp 5474 89
imp 5473 5475
= 1 1600
imp 1508 5477
imp 2605 5478
all 5479
imp 5480 89
imp 2812 5481
imp 5482 89
+ 2112 1
= 5484 51
imp 5485 89
all 5486
imp 5487 89
= 795 0
imp 5488 5489
= 1234 0
imp 5491 5489
= 169 2217
imp 5493 89
all 5494
imp 5495 89
imp 5496 2587
all 5497
all 5498
s 2321
* 5500 5
s 5501
= 737 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 112
= 17 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
imp 5515 89
imp 5499 5516
imp 5517 89
imp 5518 89
imp 401 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
= 64 1600
imp 5528 89
imp 5527 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
= 386 2112
imp 5535 89
all 5536
imp 5537 89
imp 5491 89
* 2112 1
= 5540 5
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5538 5546
imp 5547 89
imp 5534 5548
imp 5549 89
imp 5550 89
imp 5492 5551
imp 5552 89
imp 5553 89
imp 5490 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5483 5559
imp 5483 89
imp 5561 2653
imp 5562 89
imp 5560 5563
imp 5564 89
imp 5489 89
= 1 2112
imp 1508 5567
imp 2741 5568
all 5569
imp 5570 89
imp 5538 5571
imp 5572 89
+ 2321 1
= 5574 51
imp 5575 89
all 5576
imp 5577 89
imp 5578 5491
= 1600 0
imp 5580 5491
= 169 2411
imp 5582 89
all 5583
imp 5584 89
imp 5585 2723
all 5586
all 5587
s 1909
* 5589 5
s 5590
= 737 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 112
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5588 5605
imp 5606 89
imp 5607 89
imp 401 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
= 64 2112
imp 5617 89
imp 5616 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
= 386 2321
imp 5624 89
all 5625
imp 5626 89
imp 5580 89
* 2321 1
= 5629 5
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5627 5635
imp 5636 89
imp 5623 5637
imp 5638 89
imp 5639 89
imp 5581 5640
imp 5641 89
imp 5642 89
imp 5579 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5573 5648
imp 5573 89
imp 5650 5489
imp 5651 89
imp 5649 5652
imp 5653 89
= 2212 1234
imp 5655 89
all 5656
imp 5657 89
imp 2445 5658
imp 5658 2445
imp 5660 89
imp 5659 5661
imp 5662 89
imp 5193 5663
imp 5654 5664
imp 5539 5665
imp 5573 5666
= 59 1909
imp 5668 89
all 5669
imp 5670 89
= 1 2321
imp 1508 5672
imp 5671 5673
all 5674
imp 5675 89
imp 5627 5676
imp 5677 89
+ 1909 1
= 5679 51
imp 5680 89
all 5681
imp 5682 89
imp 5683 5580
= 2112 0
imp 5685 5580
= 169 2571
imp 5687 89
all 5688
imp 5689 89
imp 5690 2855
all 5691
all 5692
s 2217
* 5694 5
s 5695
= 737 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 112
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
imp 5709 89
imp 5693 5710
imp 5711 89
imp 5712 89
imp 401 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
= 64 2321
imp 5722 89
imp 5721 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
= 386 1909
imp 5729 89
all 5730
imp 5731 89
imp 5685 89
* 1909 1
= 5734 5
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5732 5740
imp 5741 89
imp 5728 5742
imp 5743 89
imp 5744 89
imp 5686 5745
imp 5746 89
imp 5747 89
imp 5684 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5678 5753
imp 5678 89
imp 5755 5491
imp 5756 89
imp 5754 5757
imp 5758 89
imp 755 2587
all 5760
all 5761
imp 5762 849
imp 5763 89
imp 5764 89
imp 401 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
= 25 1600
imp 5774 89
all 5775
imp 5776 89
imp 2605 5777
imp 5777 2605
imp 5779 89
imp 5778 5780
imp 5781 89
imp 5773 5782
imp 5759 5783
imp 5628 5784
imp 5678 5785
all 5786
= 59 2217
imp 5788 89
all 5789
imp 5790 89
= 1 1909
imp 1508 5792
imp 5791 5793
all 5794
imp 5795 89
imp 5732 5796
imp 5797 89
+ 2217 1
= 5799 51
imp 5800 89
all 5801
imp 5802 89
imp 5803 1335
= 2321 0
imp 5805 1335
v n20
* 5 5807
s 5808
+ 5809 1
= 5810 411
imp 5811 89
all 5812
imp 5813 89
+ 416 5808
= 127 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 307 5822
imp 1277 5823
all 5824
all 5825
imp 5826 1297
imp 5827 89
imp 5828 89
imp 401 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
= 64 1909
imp 5838 89
imp 5837 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
= 386 2217
imp 5845 89
all 5846
imp 5847 89
imp 5805 89
* 2217 1
= 5850 5
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5848 5856
imp 5857 89
imp 5844 5858
imp 5859 89
imp 5860 89
imp 5806 5861
imp 5862 89
imp 5863 89
imp 5804 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5798 5869
imp 5798 89
imp 5871 1218
imp 5872 89
imp 5870 5873
imp 5874 89
imp 755 2723
all 5876
all 5877
imp 5878 849
imp 5879 89
imp 5880 89
imp 401 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 2741 540
imp 540 2741
imp 5891 89
imp 5890 5892
imp 5893 89
imp 5889 5894
imp 5875 5895
imp 5733 5896
imp 5798 5897
all 5898
all 5899
= 59 2411
imp 5901 89
all 5902
imp 5903 89
= 1 2217
imp 1508 5905
imp 5904 5906
all 5907
imp 5908 89
imp 5848 5909
imp 5910 89
+ 2411 1
= 5912 51
imp 5913 89
all 5914
imp 5915 89
imp 5916 1335
v n21
* 5 5918
s 5919
+ 5920 1
= 5921 411
imp 5922 89
all 5923
imp 5924 89
+ 416 5919
= 127 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 307 5933
imp 1277 5934
all 5935
all 5936
imp 5937 1297
imp 5938 89
imp 5939 89
imp 401 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 1677
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
= 386 2411
imp 5954 89
all 5955
imp 5956 89
* 2411 1
= 5958 5
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 1642 5963
imp 5957 5964
imp 5965 89
imp 5953 5966
imp 5967 89
imp 5968 89
imp 1599 5969
imp 5970 89
imp 5971 89
imp 5917 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5911 5977
imp 5911 89
imp 5979 1218
imp 5980 89
imp 5978 5981
imp 5982 89
imp 755 2855
all 5984
all 5985
imp 5986 849
imp 5987 89
imp 5988 89
imp 401 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 1883
imp 5983 5998
imp 1372 5999
imp 5911 6000
all 6001
all 6002
all 6003
spec 1891 1234 2293
spec 6004 795 6005
spec 5900 762 6006
spec 5787 261 6007
spec 5667 1 6008
mp 5483 6009 2293
mp 5566 6010 2293
mp 5565 6011 2293
mp 5119 6012 2293
mp 5473 2293 2293
intro 6014
intro 6015
mp 5476 6013 6016
intro 6017
dne 6018
mp 2251 6019 2293
mp 5282 2293 6020
intro 6021
mp 2253 2293 6022
mp 5147 5472 6023
subst 5314 5 762 5348 6024
intro 6025
mp 5290 5313 6026
intro 6027
mp 5293 2293 6028
intro 6029
= 193 238
mp 5298 2293 2293
intro 6032
intro 6033
mp 5306 2293 6034
intro 6035
dne 6036
= 128 238
imp 6038 89
all 6039
imp 6040 89
= 1329 241
imp 6042 89
all 6043
imp 6044 89
imp 2216 2918
imp 6045 6046
imp 108 3524
imp 2570 6048
all 6049
spec 125 112 2293
spec 6050 261 6051
spec 6047 762 6052
spec 102 112 2293
mp 6041 6053 6054
mp 5282 6055 2293
mp 5297 6037 6056
subst 1509 5 112 6057 3712
refl 261
law 6059
subst 6031 112 5 6058 6060
spec 5386 6 5470
mp 5360 6062 2293
mp 5474 2293 2293
intro 6064
intro 6065
mp 5476 6013 6066
intro 6067
dne 6068
mp 5282 6069 2293
mp 2251 2293 6070
mp 5134 6063 6071
subst 5314 6 261 6061 6072
intro 6073
mp 5284 2293 6074
= 8 241
imp 6076 89
all 6077
imp 6078 89
= 238 1
imp 6079 6080
imp 2216 6081
spec 214 261 2293
spec 6082 762 6083
mp 5282 6084 2293
mp 5288 6085 2293
subst 5314 261 762 6086 6073
intro 6087
mp 5290 6075 6088
intro 6089
mp 5293 2293 6090
intro 6091
mp 5308 6030 6092
intro 6093
dne 6094
intro 6095
= 169 5166
imp 6097 89
all 6098
imp 6099 89
+ 5171 17
= 658 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
* 241 658
s 6109
= 7 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 5
= 665 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
= 1329 1234
imp 6124 89
all 6125
imp 6126 89
imp 6127 1756
= 2647 240
imp 6129 89
all 6130
imp 6131 89
imp 6132 2640
imp 6133 89
imp 6128 6134
imp 6135 89
imp 6123 6136
= 128 762
imp 6138 89
all 6139
imp 6140 89
spec 6047 665 6052
mp 6041 6142 6054
mp 5164 6143 2293
mp 6141 2293 6144
spec 6137 5 6145
mp 6108 6146 2293
mp 5307 6096 6147
intro 6148
mp 5148 2293 2293
intro 6150
intro 6151
mp 5150 2293 6152
intro 6153
dne 6154
mp 5148 6149 6155
intro 6156
mp 5135 2293 2293
intro 6158
intro 6159
mp 5150 2293 6160
intro 6161
dne 6162
mp 5135 6157 6163
intro 6164
mp 5151 2293 2293
intro 6166
intro 6167
mp 5153 2293 6168
intro 6169
dne 6170
mp 5151 6165 6171
intro 6172
mp 5119 2293 2293
intro 6174
intro 6175
mp 5153 2293 6176
intro 6177
dne 6178
mp 5119 6173 6179
intro 6180
mp 5154 6181 2293
mp 5293 2293 6182
intro 6183
gen 6184
mp 5156 5278 6185
intro 6186
dne 6187
mp 5105 2293 6188
intro 6189
gen 6190
mp 5060 5090 6191
intro 6192
dne 6193
intro 6194
gen 6195
intro 6196
intro 6197
gen 6198
mp 4882 5058 6199
mp 4804 4855 6200
intro 6201
mp 2005 2293 2293
intro 6203
intro 6204
mp 2007 2293 6205
intro 6206
dne 6207
mp 2005 6202 6208
intro 6209
mp 751 2293 2293
intro 6211
intro 6212
mp 2007 2293 6213
intro 6214
dne 6215
mp 751 6210 6216
intro 6217
mp 2008 2293 2293
intro 6219
intro 6220
mp 2010 2293 6221
intro 6222
dne 6223
mp 2008 6218 6224
intro 6225
mp 1904 2293 2293
intro 6227
intro 6228
mp 2010 2293 6229
intro 6230
dne 6231
mp 1904 6226 6232
intro 6233
mp 2011 6234 2293
mp 4787 2293 6235
intro 6236
gen 6237
mp 2013 2293 6238
intro 6239
dne 6240
mp 2280 2293 6241
intro 6242
gen 6243
mp 2016 2293 6244
intro 6245
dne 6246
intro 6247
intro 6248
intro 6249
intro 6250
intro 6251
gen 6252
gen 6253
gen 6254
gen 6255
gen 6256
mp 2027 4786 6257
intro 6258
imp 3337 121
imp 1264 533
all 6261
all 6260
imp 6262 6263
imp 6263 6262
imp 6265 89
imp 6264 6266
imp 1165 1616
all 6268
all 6269
imp 6270 1352
imp 6271 89
imp 6272 89
imp 401 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 488
all 6282
imp 2313 1400
imp 3657 1403
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 1219 2386
imp 2379 6290
imp 6291 89
imp 6289 6292
imp 6293 89
imp 6294 89
imp 1402 6295
imp 6296 89
imp 6297 89
imp 6284 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 2308 6303
imp 2402 191
imp 6305 89
imp 6304 6306
imp 6307 89
imp 6308 707
all 6309
imp 6283 6310
imp 6310 6283
imp 6312 89
imp 6311 6313
imp 6314 89
imp 192 6315
imp 2099 6316
imp 3316 488
all 6318
imp 2490 1400
imp 996 1925
all 6321
all 6322
imp 6323 1031
imp 6324 89
imp 6325 89
imp 401 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 1403
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 1219 2546
imp 2539 6340
imp 6341 89
imp 6339 6342
imp 6343 89
imp 6344 89
imp 1402 6345
imp 6346 89
imp 6347 89
imp 6320 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 2485 6353
imp 2562 191
imp 6355 89
imp 6354 6356
imp 6357 89
imp 6358 121
all 6359
imp 6319 6360
imp 6360 6319
imp 6362 89
imp 6361 6363
imp 6364 89
imp 192 6365
imp 2308 6366
all 6367
spec 1779 127 2293
spec 6368 5 6369
spec 6317 112 6370
mp 1856 6371 2293
mp 1372 6372 2293
mp 6264 2293 2293
intro 6374
intro 6375
mp 6267 6373 6376
intro 6377
dne 6378
imp 1253 1067
imp 6380 89
imp 6381 89
imp 401 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
= 2212 1170
imp 6391 89
all 6392
imp 6393 89
+ 1175 240
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 89
imp 6270 6403
imp 6404 89
imp 6405 89
imp 401 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6281 4671
imp 6414 6415
imp 1277 2128
all 6417
all 6418
imp 6419 3891
imp 6420 89
imp 6421 89
imp 401 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6419 1297
imp 6431 89
imp 6432 89
imp 401 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 104
imp 6430 6442
all 6443
imp 3646 1067
imp 6445 89
imp 6446 89
imp 401 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 3657 104
imp 6455 6456
all 6457
all 6458
spec 1083 240 2293
spec 6459 17 6460
spec 6444 5 6461
spec 6416 1 6462
mp 6390 6463 2293
mp 1264 6464 2293
subst 1849 5 1 6465 2293
intro 6466
gen 6467
mp 6262 6379 6468
spec 6260 17 6469
mp 1878 6470 2293
intro 6471
mp 1879 2293 6472
mp 6265 2293 2293
intro 6474
intro 6475
mp 6267 6373 6476
intro 6477
dne 6478
imp 3657 2370
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 2389
imp 6485 89
imp 6486 89
imp 3343 6487
imp 6488 89
imp 6489 89
imp 6284 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 2308 6495
imp 6496 6306
imp 6497 89
= 127 1
imp 6498 6499
imp 2406 6500
imp 2492 1218
imp 3622 2530
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 2549
imp 6508 89
imp 6509 89
imp 6502 6510
imp 6511 89
imp 6512 89
imp 3608 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 2485 6518
imp 2562 1400
imp 6520 89
imp 6519 6521
imp 6522 89
imp 2492 1400
imp 6334 2530
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 2549
imp 6530 89
imp 6531 89
imp 6524 6532
imp 6533 89
imp 6534 89
imp 6320 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 2485 6540
imp 6541 6356
imp 6542 89
imp 6543 104
imp 6523 6544
all 6545
imp 2653 1218
imp 1793 2670
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 2680 1418
imp 1412 6553
imp 6554 89
imp 6552 6555
imp 6556 89
imp 6557 89
imp 6547 6558
imp 6559 89
imp 6560 89
imp 1781 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 1755 6566
imp 6567 1816
imp 6568 89
imp 2653 1400
imp 1209 2670
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 6555
imp 6576 89
imp 6577 89
imp 6570 6578
imp 6579 89
imp 6580 89
imp 1401 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 1755 6586
imp 6587 1837
imp 6588 89
imp 6589 104
imp 6569 6590
all 6591
all 6592
spec 1844 127 2293
spec 6593 240 6594
spec 6546 112 6595
spec 6501 1 6596
mp 2197 6597 2293
mp 3337 6598 2293
subst 707 112 1 6599 2293
intro 6600
gen 6601
mp 6263 6479 6602
spec 6261 1 6603
mp 1114 6604 2293
intro 6605
mp 1880 6473 6606
intro 6607
intro 6608
intro 6609
intro 6610
intro 6611
gen 6612
gen 6613
gen 6614
gen 6615
gen 6616
mp 1892 6259 6617
intro 6618
mp 1836 2293 2293
intro 6620
intro 6621
mp 1838 2293 6622
intro 6623
dne 6624
mp 1814 6625 2293
subst 3398 1 0 6626 3407
mp 1815 2293 2293
intro 6628
intro 6629
mp 1817 2293 6630
intro 6631
dne 6632
mp 1814 6633 2293
subst 4671 0 1 6627 6634
mp 104 2293 6635
intro 6636
imp 1333 1335
imp 2106 1335
imp 1308 2161
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 2171 1273
imp 1233 6645
imp 6646 89
imp 6644 6647
imp 6648 89
imp 6649 89
imp 6639 6650
imp 6651 89
imp 6652 89
imp 6638 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 1264 2161
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 6647
imp 6664 89
imp 6665 89
imp 3302 6666
imp 6667 89
imp 6668 89
imp 1472 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 4671
imp 6658 6675
imp 1596 1218
imp 6281 2370
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 2380 1687
imp 1641 6683
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 89
imp 3566 6688
imp 6689 89
imp 6690 89
imp 6677 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 1675 2370
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 6685
imp 6702 89
imp 6703 89
imp 3343 6704
imp 6705 89
imp 6706 89
imp 1660 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 104
imp 6696 6713
all 6714
imp 2104 1218
imp 3982 1352
imp 6717 89
imp 6718 89
imp 401 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 1523
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 1372 2177
imp 2170 6733
imp 6734 89
imp 6732 6735
imp 6736 89
imp 6737 89
imp 1336 6738
imp 6739 89
imp 6740 89
imp 6716 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 3316 1523
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 6735
imp 6752 89
imp 6753 89
imp 1521 6754
imp 6755 89
imp 6756 89
imp 3301 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 104
imp 6746 6763
all 6764
all 6765
spec 1747 17 2293
spec 6766 112 6767
spec 6715 5 6768
spec 6676 1 6769
mp 1813 2293 2293
intro 6771
intro 6772
mp 1817 2293 6773
intro 6774
dne 6775
mp 1755 6776 2293
mp 1812 6770 6777
mp 1835 2293 2293
intro 6779
intro 6780
mp 1838 2293 6781
intro 6782
dne 6783
mp 1755 6784 2293
mp 1834 6778 6785
mp 104 2293 6786
intro 6787
mp 1814 6637 6788
intro 6789
dne 6790
intro 6791
intro 6792
gen 6793
gen 6794
gen 6795
gen 6796
mp 1845 6619 6797
intro 6798
imp 1675 1523
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 1372 1687
imp 1641 6805
imp 6806 89
imp 6804 6807
imp 6808 89
imp 6809 89
imp 1521 6810
imp 6811 89
imp 6812 89
imp 1660 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 707
spec 6819 1 2293
mp 1763 2293 2293
intro 6821
intro 6822
mp 1767 2293 6823
intro 6824
dne 6825
mp 1762 6826 2293
mp 1491 6820 6827
intro 6828
gen 6829
intro 6830
imp 1793 488
all 6832
imp 1675 1403
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 1219 1687
imp 1641 6839
imp 6840 89
imp 6838 6841
imp 6842 89
imp 6843 89
imp 1402 6844
imp 6845 89
imp 6846 89
imp 1660 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 707
all 6853
imp 6833 6854
imp 6854 6833
imp 6856 89
imp 6855 6857
imp 6858 89
imp 192 6859
imp 1412 6860
imp 1264 488
all 6862
imp 3701 89
all 6864
imp 6865 89
imp 6866 121
all 6867
imp 6863 6868
imp 6868 6863
imp 6870 89
imp 6869 6871
imp 6872 89
imp 192 6873
imp 1233 6874
all 6875
spec 1502 17 2293
spec 6876 5 6877
spec 6861 1 6878
mp 1469 2293 2293
intro 6880
intro 6881
mp 1754 2293 6882
intro 6883
dne 6884
mp 1469 6879 6885
mp 192 6886 2293
mp 1494 2293 2293
intro 6888
intro 6889
mp 1497 6887 6890
intro 6891
dne 6892
mp 1471 6893 2293
mp 1493 6831 6894
intro 6895
mp 1771 2293 6896
mp 1495 2293 2293
intro 6898
intro 6899
mp 1497 6887 6900
intro 6901
dne 6902
imp 1856 6818
imp 1874 191
imp 6905 89
imp 6904 6906
imp 6907 89
imp 6908 89
all 6909
imp 1042 1677
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 1642 1529
imp 1469 6916
imp 6917 89
imp 6915 6918
imp 6919 89
imp 6920 89
imp 1661 6921
imp 6922 89
imp 6923 89
imp 1520 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 1515 6929
imp 6930 1547
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
spec 1553 5 2293
spec 6935 112 6936
imp 6281 1523
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 6807
imp 6943 89
imp 6944 89
imp 1336 6945
imp 6946 89
imp 6947 89
imp 6677 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6727 1677
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 1642 2177
imp 2170 6959
imp 6960 89
imp 6958 6961
imp 6962 89
imp 6963 89
imp 1782 6964
imp 6965 89
imp 6966 89
imp 6716 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 3316 1677
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 6961
imp 6978 89
imp 6979 89
imp 1661 6980
imp 6981 89
imp 6982 89
imp 3301 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 104
imp 6972 6989
imp 2106 1218
imp 3580 2161
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 2171 2386
imp 2379 6997
imp 6998 89
imp 6996 6999
imp 7000 89
imp 7001 89
imp 6991 7002
imp 7003 89
imp 7004 89
imp 3565 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 3657 2161
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 6999
imp 7016 89
imp 7017 89
imp 3302 7018
imp 7019 89
imp 7020 89
imp 6284 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 104
imp 7010 7027
all 7028
imp 3622 1523
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 1372 2546
imp 2539 7035
imp 7036 89
imp 7034 7037
imp 7038 89
imp 7039 89
imp 1336 7040
imp 7041 89
imp 7042 89
imp 3608 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 6334 1523
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 7037
imp 7054 89
imp 7055 89
imp 1521 7056
imp 7057 89
imp 7058 89
imp 6320 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 104
imp 7048 7065
all 7066
all 7067
spec 1747 127 2293
spec 7068 17 7069
spec 7029 1 7070
spec 6990 5 7071
mp 6904 2293 2293
intro 7073
intro 7074
mp 6907 2293 7075
intro 7076
dne 7077
mp 1856 7078 2293
mp 6818 7072 7079
mp 6953 7080 2293
imp 2099 6988
imp 7082 3335
imp 7083 89
imp 7084 2918
spec 7085 1 2293
mp 6908 7086 2293
subst 2918 1 5 7081 7087
mp 1314 2293 7088
intro 7089
gen 7090
mp 6910 6937 7091
intro 7092
dne 7093
intro 7094
gen 7095
mp 1493 6903 7096
intro 7097
mp 1772 6897 7098
intro 7099
intro 7100
intro 7101
gen 7102
gen 7103
gen 7104
mp 1780 6799 7105
intro 7106
imp 6281 1677
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 1690
imp 7113 89
imp 7114 89
imp 1782 7115
imp 7116 89
imp 7117 89
imp 6677 7118
imp 7119 89
imp 7120 89
all 7121
= 112 17
= 1364 240
imp 7124 89
imp 1630 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
= 1643 17
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 1642 7135
imp 1641 7136
imp 7137 89
imp 7130 7138
imp 7139 89
imp 7140 89
imp 1599 7141
imp 7142 89
imp 7143 89
imp 1597 7144
imp 7145 89
= 1043 658
imp 7147 89
imp 2159 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
= 2172 112
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 2171 7158
imp 2170 7159
imp 7160 89
imp 7153 7161
imp 7162 89
imp 7163 89
imp 2107 7164
imp 7165 89
imp 7166 89
imp 2105 7167
imp 7168 89
imp 2104 1335
imp 6441 2161
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 2180
imp 7176 89
imp 7177 89
imp 6639 7178
imp 7179 89
imp 7180 89
imp 7170 7181
imp 7182 89
= 127 112
imp 7183 7184
imp 7169 7185
= 4715 665
imp 7187 89
imp 2368 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
= 2381 127
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 2380 7198
imp 2379 7199
imp 7200 89
imp 7193 7201
imp 7202 89
imp 7203 89
imp 2316 7204
imp 7205 89
imp 7206 89
imp 2314 7207
imp 7208 89
= 240 5
imp 6492 7210
imp 7209 7211
all 7212
= 1043 762
imp 7214 89
imp 2528 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
= 2541 112
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 2540 7225
imp 2539 7226
imp 7227 89
imp 7220 7228
imp 7229 89
imp 7230 89
imp 2493 7231
imp 7232 89
imp 7233 89
imp 2491 7234
imp 7235 89
= 658 5
imp 6537 7237
imp 7236 7238
all 7239
all 7240
= 1043 795
imp 7242 89
imp 2668 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
= 2681 112
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 2680 7253
imp 2679 7254
imp 7255 89
imp 7248 7256
imp 7257 89
imp 7258 89
imp 2654 7259
imp 7260 89
imp 7261 89
imp 2652 7262
imp 7263 89
imp 2651 1400
imp 996 2233
all 7266
all 7267
imp 7268 1031
imp 7269 89
imp 7270 89
imp 401 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 2670
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 2689
imp 7285 89
imp 7286 89
imp 6570 7287
imp 7288 89
imp 7289 89
imp 7265 7290
imp 7291 89
imp 7292 1699
imp 7264 7293
all 7294
all 7295
all 7296
imp 2803 1632
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
= 2813 112
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 1642 7307
imp 2812 7308
imp 7309 89
imp 7302 7310
imp 7311 89
imp 7312 89
imp 1599 7313
imp 7314 89
imp 7315 89
imp 2789 7316
imp 7317 89
imp 2788 1400
imp 996 2427
all 7320
all 7321
imp 7322 1031
imp 7323 89
imp 7324 89
imp 401 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 1677
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 2821
imp 7339 89
imp 7340 89
imp 1661 7341
imp 7342 89
imp 7343 89
imp 7319 7344
imp 7345 89
imp 7346 1699
imp 7318 7347
all 7348
all 7349
all 7350
all 7351
spec 1706 240 2293
spec 7352 127 7353
spec 7297 112 7354
spec 7241 5 7355
spec 7213 17 7356
spec 7186 1 7357
mp 7146 7358 2293
mp 7120 7359 2293
mp 7123 2293 7360
intro 7361
gen 7362
mp 7122 2293 7363
intro 7364
dne 7365
mp 37 2293 7366
intro 7367
gen 7368
mp 1725 2293 7369
intro 7370
dne 7371
intro 7372
intro 7373
gen 7374
gen 7375
gen 7376
gen 7377
mp 1748 7107 7378
intro 7379
imp 1596 89
= 25 127
imp 7382 89
all 7383
imp 7384 89
imp 2947 6499
imp 2918 7386
spec 214 112 2293
spec 7387 5 7388
imp 1630 1849
all 7390
imp 7391 1314
imp 1314 7391
imp 7393 89
imp 7392 7394
imp 1675 1676
all 7396
imp 6727 2160
all 7398
imp 2159 2092
all 7400
= 1329 112
imp 7402 89
all 7403
imp 7404 89
imp 7401 7405
imp 7405 7401
imp 7407 89
imp 7406 7408
imp 7409 89
imp 2177 7410
imp 7399 7411
imp 2171 7412
imp 2170 7413
imp 3657 2369
all 7415
imp 2368 2301
all 7417
imp 7418 2570
imp 2570 7418
imp 7420 89
imp 7419 7421
imp 7422 89
imp 2386 7423
imp 7416 7424
imp 2380 7425
imp 2379 7426
all 7427
imp 6334 1265
all 7429
imp 2528 643
all 7431
imp 7432 4796
imp 4796 7432
imp 7434 89
imp 7433 7435
imp 7436 89
imp 2546 7437
imp 7430 7438
imp 1219 7439
imp 2539 7440
all 7441
all 7442
imp 7279 1265
all 7444
imp 2668 643
all 7446
imp 7447 1314
imp 1314 7447
imp 7449 89
imp 7448 7450
imp 7451 89
imp 2686 7452
imp 7445 7453
imp 1219 7454
imp 2679 7455
all 7456
all 7457
all 7458
spec 1327 240 2293
spec 7459 112 7460
spec 7443 127 7461
spec 7428 5 7462
spec 7414 1 7463
= 2100 5
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
= 7 665
imp 7470 89
all 7471
imp 7472 89
imp 7469 7473
spec 236 240 2293
spec 7474 51 7475
mp 7381 7476 2293
mp 1641 7464 7477
mp 1642 7478 2293
imp 6727 2161
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 2180
imp 7485 89
imp 7486 89
imp 6991 7487
imp 7488 89
imp 7489 89
imp 6716 7490
imp 7491 89
imp 7492 7399
imp 6492 7416
all 7494
imp 6350 7430
all 7496
all 7497
spec 1434 240 2293
spec 7498 127 7499
spec 7495 5 7500
spec 7493 1 7501
mp 1698 7502 2293
mp 7397 7479 7503
imp 7492 2179
imp 6492 2388
all 7506
imp 6350 6341
all 7508
all 7509
spec 1439 240 2293
spec 7510 127 7511
spec 7507 5 7512
spec 7505 1 7513
mp 1698 7514 2293
mp 1641 7515 7477
mp 1642 7516 2293
mp 1687 7504 7517
mp 7392 2293 2293
intro 7519
intro 7520
mp 7395 7518 7521
intro 7522
dne 7523
imp 2188 7401
imp 3657 2301
all 7526
imp 6492 7527
all 7528
imp 6334 643
all 7530
imp 6350 7531
all 7532
all 7533
spec 1560 240 2293
spec 7534 127 7535
spec 7529 112 7536
spec 7525 17 7537
mp 1659 7538 2293
mp 7391 7524 7539
mp 1314 7389 7540
imp 1675 1849
all 7542
imp 7543 7385
imp 7385 7543
imp 7545 89
imp 7544 7546
imp 1630 1631
all 7548
imp 2159 2160
all 7550
imp 6727 2092
all 7552
= 113 240
imp 7554 89
all 7555
imp 7556 89
imp 7553 7557
imp 7557 7553
imp 7559 89
imp 7558 7560
imp 7561 89
imp 2177 7562
imp 7551 7563
imp 2171 7564
imp 2170 7565
imp 1277 2337
all 7567
all 7568
imp 7569 1297
imp 7570 89
imp 7571 89
imp 401 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 2301
all 7581
imp 7582 1314
imp 1314 7582
imp 7584 89
imp 7583 7585
imp 7586 89
imp 2386 7587
imp 7416 7588
imp 2380 7589
imp 2379 7590
all 7591
imp 2111 1925
all 7593
all 7594
imp 7595 2148
imp 7596 89
imp 7597 89
imp 401 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 643
all 7607
imp 7608 3161
imp 3161 7608
imp 7610 89
imp 7609 7611
imp 7612 89
imp 2546 7613
imp 7430 7614
imp 1219 7615
imp 2539 7616
all 7617
all 7618
spec 7459 5 7460
spec 7619 127 7620
spec 7592 112 7621
spec 7566 17 7622
mp 1641 7623 7477
mp 1642 7624 2293
imp 2188 7551
spec 7495 112 7500
spec 7626 17 7627
mp 1659 7628 2293
mp 7549 7625 7629
imp 2188 2179
spec 7507 112 7512
spec 7631 17 7632
mp 1659 7633 2293
mp 1641 7634 7477
mp 1642 7635 2293
mp 1648 7630 7636
mp 7544 2293 2293
intro 7638
intro 7639
mp 7547 7637 7640
intro 7641
dne 7642
imp 7492 7553
spec 7529 5 7536
spec 7644 1 7645
mp 1698 7646 2293
mp 7543 7643 7647
mp 7385 7541 7648
mp 1699 2293 7649
intro 7650
imp 1675 1565
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 1571 1687
imp 1641 7657
imp 7658 89
imp 7656 7659
imp 7660 89
imp 7661 89
imp 1563 7662
imp 7663 89
imp 7664 89
imp 1660 7665
imp 7666 89
imp 1562 1218
imp 6727 1565
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 1571 2177
imp 2170 7674
imp 7675 89
imp 7673 7676
imp 7677 89
imp 7678 89
imp 7668 7679
imp 7680 89
imp 7681 89
imp 6716 7682
imp 7683 89
imp 7684 1218
imp 3657 1565
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 1571 2386
imp 2379 7691
imp 7692 89
imp 7690 7693
imp 7694 89
imp 7695 89
imp 1563 7696
imp 7697 89
imp 7698 89
imp 6284 7699
imp 7700 89
imp 7701 1400
all 7702
spec 1585 240 2293
spec 7703 5 7704
spec 7685 1 7705
imp 191 1218
= 1364 5
imp 7708 89
imp 6727 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 192 3550
imp 2170 7715
imp 7716 89
imp 7714 7717
imp 7718 89
imp 7719 89
imp 7707 7720
imp 7721 89
imp 7722 89
imp 6716 7723
imp 7724 89
subst 7725 127 0 2293 2293
mp 7667 7706 7726
subst 1509 5 0 7727 3712
imp 1562 1335
= 1043 0
imp 7730 89
imp 1630 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 1571 1648
imp 1641 7737
imp 7738 89
imp 7736 7739
imp 7740 89
imp 7741 89
imp 7729 7742
imp 7743 89
imp 7744 89
imp 1597 7745
imp 7746 89
imp 1562 1598
imp 2159 1565
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 7676
imp 7754 89
imp 7755 89
imp 7748 7756
imp 7757 89
imp 7758 89
imp 2105 7759
imp 7760 89
imp 7761 1598
spec 7703 112 7704
spec 7762 17 7763
imp 191 1598
= 4715 5
imp 7766 89
imp 2159 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 2172 127
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 192 7777
imp 2170 7778
imp 7779 89
imp 7772 7780
imp 7781 89
imp 7782 89
imp 7765 7783
imp 7784 89
imp 7785 89
imp 2105 7786
imp 7787 89
subst 7788 127 0 2293 2293
mp 7747 7764 7789
subst 6499 0 5 7728 7790
mp 1699 2293 7791
intro 7792
mp 1642 7651 7793
intro 7794
dne 7795
mp 1699 2293 7796
intro 7797
imp 7492 6716
imp 6492 6284
all 7800
imp 6350 6320
all 7802
all 7803
spec 1590 240 2293
spec 7804 127 7805
spec 7801 5 7806
spec 7799 1 7807
mp 1698 7808 2293
mp 1596 7809 2293
subst 1509 5 0 7810 3712
imp 2188 2105
spec 7801 112 7806
spec 7812 17 7813
mp 1659 7814 2293
mp 1596 7815 2293
subst 6499 0 5 7811 7816
mp 1699 2293 7817
intro 7818
mp 7381 7798 7819
intro 7820
dne 7821
intro 7822
intro 7823
gen 7824
gen 7825
gen 7826
gen 7827
gen 7828
gen 7829
mp 1707 7380 7830
intro 7831
mp 1399 2293 2293
intro 7833
mp 1420 2293 2293
intro 7835
intro 7836
mp 1422 2293 7837
intro 7838
dne 7839
mp 1420 7834 7840
intro 7841
mp 1408 2293 2293
intro 7843
intro 7844
mp 1422 2293 7845
intro 7846
dne 7847
mp 1408 7842 7848
intro 7849
mp 1423 2293 2293
intro 7851
intro 7852
mp 1425 2293 7853
intro 7854
dne 7855
mp 1423 7850 7856
intro 7857
mp 1402 2293 2293
intro 7859
intro 7860
mp 1425 2293 7861
intro 7862
dne 7863
mp 1402 7858 7864
intro 7865
mp 1426 2293 2293
intro 7867
intro 7868
mp 1428 2293 7869
intro 7870
dne 7871
mp 1426 7866 7872
intro 7873
mp 1401 2293 2293
intro 7875
intro 7876
mp 1428 2293 7877
intro 7878
dne 7879
mp 1401 7874 7880
intro 7881
mp 1429 7882 2293
intro 7883
intro 7884
gen 7885
gen 7886
gen 7887
gen 7888
mp 1591 7832 7889
intro 7890
mp 1562 2293 3424
intro 7892
mp 1573 2293 2293
intro 7894
intro 7895
mp 1575 2293 7896
intro 7897
dne 7898
mp 1573 7893 7899
intro 7900
mp 1570 2293 2293
intro 7902
intro 7903
mp 1575 2293 7904
intro 7905
dne 7906
mp 1570 7901 7907
intro 7908
mp 1576 2293 2293
intro 7910
intro 7911
mp 1578 2293 7912
intro 7913
dne 7914
mp 1576 7909 7915
intro 7916
mp 1563 2293 2293
intro 7918
intro 7919
mp 1578 2293 7920
intro 7921
dne 7922
mp 1563 7917 7923
intro 7924
mp 1579 2293 2293
intro 7926
intro 7927
mp 1581 2293 7928
intro 7929
dne 7930
mp 1579 7925 7931
intro 7932
mp 1520 2293 2293
intro 7934
intro 7935
mp 1581 2293 7936
intro 7937
dne 7938
mp 1520 7933 7939
intro 7940
mp 1582 7941 2293
intro 7942
gen 7943
gen 7944
gen 7945
mp 1586 7891 7946
intro 7947
intro 3671
gen 7949
intro 7950
gen 7951
gen 7952
gen 7953
gen 7954
mp 1561 7948 7955
intro 7956
imp 1508 3398
imp 488 7958
all 7959
imp 7960 89
imp 2062 7961
imp 7962 89
imp 7963 89
= 25 51
imp 7965 89
all 7966
imp 7967 89
imp 7968 1562
imp 1218 1562
imp 3757 1403
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 912 89
imp 1219 7976
imp 1507 7977
imp 7978 89
imp 7975 7979
imp 7980 89
imp 7981 89
imp 7970 7982
imp 7983 89
imp 7984 89
imp 7969 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7963 7990
imp 7964 1562
imp 7992 89
imp 7991 7993
imp 7994 89
spec 1550 0 2293
mp 7963 2293 2293
intro 7997
dne 7998
intro 7999
mp 7991 2293 8000
intro 3424
mp 7992 8001 8002
intro 8003
mp 7995 7996 8004
intro 8005
mp 1552 2293 8006
intro 8007
imp 1543 89
all 8009
spec 1464 1 2293
spec 1463 5 8011
imp 1839 89
all 8013
imp 8014 89
spec 8013 1 2293
intro 2293
mp 1544 2293 8017
mp 1515 2293 2293
intro 8019
dne 8020
intro 8021
mp 1546 8018 8022
intro 8023
mp 1549 8016 8024
intro 8025
mp 8015 2293 8026
intro 8027
gen 8028
mp 8010 8012 8029
intro 8030
dne 8031
mp 1552 2293 8032
intro 8033
mp 7964 8008 8034
intro 8035
dne 8036
gen 8037
gen 8038
mp 1554 7957 8039
intro 8040
imp 1491 89
all 8042
imp 8043 89
spec 1464 5 2293
spec 8044 1 8045
imp 1742 89
all 8047
imp 8048 89
imp 1698 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
spec 8053 5 2293
spec 1724 1 2293
mp 1429 8057 2293
intro 8058
mp 1726 8056 8059
intro 8060
mp 8055 2293 8061
intro 8062
gen 8063
mp 1459 2293 8064
intro 8065
dne 8066
mp 8049 2293 8067
intro 8068
gen 8069
mp 1462 8046 8070
intro 8071
dne 8072
gen 8073
gen 8074
mp 1465 8041 8075
intro 8076
imp 6281 1522
all 8078
imp 3949 2148
imp 8080 89
imp 8081 89
imp 401 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 533
all 8091
imp 8092 7405
imp 7405 8092
imp 8094 89
imp 8093 8095
imp 8096 89
imp 1687 8097
imp 8079 8098
imp 1372 8099
imp 1641 8100
imp 3316 1676
all 8102
imp 4554 2357
imp 8104 89
imp 8105 89
imp 401 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 1849
all 8115
imp 8116 2570
imp 2570 8116
imp 8118 89
imp 8117 8119
imp 8120 89
imp 2177 8121
imp 8103 8122
imp 1642 8123
imp 2170 8124
all 8125
all 3658
imp 2497 2337
all 8128
all 8129
imp 8130 2517
imp 8131 89
imp 8132 89
imp 401 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 643
all 8142
imp 8143 4796
imp 4796 8143
imp 8145 89
imp 8144 8146
imp 8147 89
imp 2386 8148
imp 8127 8149
imp 1219 8150
imp 2379 8151
all 8152
all 8153
imp 3198 643
all 8155
imp 8156 1314
imp 1314 8156
imp 8158 89
imp 8157 8159
imp 8160 89
imp 2546 8161
imp 7430 8162
imp 1219 8163
imp 2539 8164
all 8165
all 8166
all 8167
spec 1327 127 2293
spec 8168 112 8169
spec 8154 17 8170
spec 8126 5 8171
spec 8101 1 8172
mp 1233 8173 2293
mp 1219 8174 2293
imp 6950 8079
imp 6985 8103
all 8177
imp 6300 8127
all 8179
all 8180
spec 1434 127 2293
spec 8181 17 8182
spec 8178 5 8183
spec 8176 1 8184
mp 1488 8185 2293
mp 1267 8175 8186
imp 6950 6806
imp 6985 6960
all 8189
imp 6300 6291
all 8191
all 8192
spec 1439 127 2293
spec 8193 17 8194
spec 8190 5 8195
spec 8188 1 8196
mp 1488 8197 2293
mp 1233 8198 2293
mp 1219 8199 2293
mp 1273 8187 8200
mp 1315 2293 2293
intro 8202
intro 8203
mp 1318 8201 8204
intro 8205
dne 8206
mp 1310 8207 2293
mp 1314 2293 8208
intro 8209
gen 8210
mp 1490 2293 8211
intro 8212
dne 8213
intro 8214
gen 8215
intro 8216
mp 1494 2293 8217
imp 6852 89
all 8219
imp 8220 89
spec 1464 17 2293
spec 8221 1 8222
imp 1793 577
all 8224
mp 1316 2293 2293
intro 8226
intro 8227
mp 1318 8201 8228
intro 8229
dne 8230
imp 6988 2918
spec 8232 5 2293
spec 6951 1 2293
mp 1488 8234 2293
intro 8235
mp 6953 8233 8236
mp 1314 8231 8237
mp 1310 2293 8238
intro 8239
gen 8240
mp 1490 2293 8241
intro 8242
dne 8243
mp 8225 2293 8244
intro 8245
gen 8246
mp 8043 8223 8247
intro 8248
dne 8249
intro 8250
mp 1495 8218 8251
intro 8252
intro 8253
intro 8254
gen 8255
gen 8256
gen 8257
mp 1503 8077 8258
intro 8259
imp 234 8044
all 8261
all 8262
= 7 6
imp 8264 89
all 8265
imp 8266 89
= 7 168
imp 8268 89
all 8269
imp 8270 89
imp 8271 8044
imp 234 8221
all 8273
spec 8274 193 2293
spec 8272 1 8275
spec 92 193 2293
mp 8267 8276 8277
gen 8278
intro 8279
all 8272
imp 8262 8281
all 8282
= 7 0
imp 8284 89
all 8285
imp 8286 89
imp 8287 1463
all 8288
ind 8262
spec 181 1 2293
imp 97 186
imp 405 8292
= 737 17
imp 8294 89
all 8295
imp 8296 89
imp 108 3485
imp 8297 8298
all 8299
spec 125 193 2293
spec 8300 0 8301
spec 8293 1 8302
mp 8287 8303 2293
mp 97 8304 4656
mp 180 8291 8305
intro 8306
dne 8307
intro 8308
gen 8309
mp 8289 8290 8310
imp 1519 89
imp 1399 1562
imp 1400 1562
imp 405 1100
all 8315
all 8316
imp 8317 953
imp 8318 89
imp 8319 89
imp 401 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 64 17
imp 8329 89
imp 8328 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 2073 1418
imp 1412 8336
imp 8337 89
imp 8335 8338
imp 8339 89
imp 8340 89
imp 8314 8341
imp 8342 89
imp 8343 89
imp 8313 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
spec 8042 0 2293
imp 1519 1562
imp 191 1562
imp 405 1012
all 8353
all 8354
imp 8355 953
imp 8356 89
imp 8357 89
imp 401 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
= 64 5
imp 8367 89
imp 8366 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 192 1529
imp 1469 8374
imp 8375 89
imp 8373 8376
imp 8377 89
imp 8378 89
imp 8352 8379
imp 8380 89
imp 8381 89
imp 8351 8382
imp 8383 89
spec 8347 1 2293
mp 8351 2293 8002
mp 8352 2293 8002
imp 3746 429
imp 8388 89
imp 8389 89
imp 401 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 56 89
imp 8398 8399
imp 8400 89
spec 8371 51 2293
spec 440 17 2293
mp 8398 2293 8403
spec 56 1 2293
mp 56 8404 8405
intro 8406
mp 8401 8402 8407
intro 8408
mp 8373 2293 8409
intro 8017
mp 8375 8410 8411
intro 8412
mp 8378 8387 8413
intro 8414
mp 8381 8386 8415
intro 8416
mp 8384 8385 8417
intro 8418
mp 8349 8350 8419
intro 8420
mp 8044 2293 8421
intro 8422
imp 6818 89
all 8424
imp 8425 89
imp 6866 89
all 8427
imp 8428 89
imp 584 8429
spec 8430 1 2293
+ 388 1
= 8432 17
imp 8433 89
all 8434
imp 8435 89
= 7 388
imp 8437 89
all 8438
imp 8439 89
= 4056 5
imp 8441 89
all 8442
imp 8443 89
imp 8444 186
imp 4064 8445
s 55
spec 8300 8447 8301
spec 8446 5 8448
= 193 8447
= 6 1
imp 8451 186
spec 110 193 2293
spec 8452 8447 8453
= 1 388
= 388 1
+ 1 51
spec 15 1 2293
spec 14 51 8458
= 1 4088
= 4088 1
+ 1 0
s 8462
= 4096 193
add0 1
law 8465
refl 8463
law 8467
subst 8464 8462 1 8466 8468
addS 1 0
law 8470
subst 8461 8463 193 8469 8471
refl 8457
law 8473
subst 8460 8457 193 8472 8474
= 388 193
refl 8447
law 8477
subst 8476 55 1 8405 8478
subst 8456 193 8457 8475 8479
subst 8456 8457 356 8459 8480
subst 8455 8447 356 8481 8478
subst 8451 8457 356 8459 8475
subst 8451 356 8447 8482 8483
mp 8450 8454 8484
mp 8440 8449 8485
+ 4159 1
= 8487 17
imp 8488 89
all 8489
imp 8490 89
= 8432 4159
imp 8492 89
all 8493
imp 8494 89
= 4124 5
imp 8496 89
all 8497
imp 8498 89
imp 8499 8444
imp 4132 8500
= 4071 17
imp 8502 89
all 8503
imp 8504 89
imp 108 4075
imp 8505 8506
all 8507
spec 125 8447 2293
spec 8508 458 8509
spec 8501 5 8510
* 240 5
= 4056 8512
imp 8513 89
all 8514
imp 8515 89
imp 108 8516
imp 445 8517
imp 1233 8518
= 4056 4167
imp 8520 89
all 8521
imp 8522 89
imp 108 8523
imp 445 8524
imp 1641 8525
all 8526
spec 4192 112 4193
spec 8527 1 8528
spec 8519 1 8529
imp 2918 89
imp 8531 3341
spec 236 112 2293
spec 8532 51 8533
mp 3460 8534 2293
mp 1412 8530 8535
= 1413 0
mul0 112
law 8538
subst 8537 0 1 4608 8539
= 1 4159
refl 458
law 8542
subst 8541 458 5 2293 8543
subst 4671 458 0 8540 8544
mp 1400 2293 8545
intro 8546
mp 191 8547 4658
intro 8548
mp 3416 4657 8549
mp 449 8536 8550
spec 92 1 2293
mp 92 8551 8552
mp 8495 8511 8553
= 4159 1
imp 8555 8499
spec 110 458 2293
spec 8556 5 8557
mp 913 8558 2293
mp 8491 8554 8559
mp 8436 8486 8560
mp 234 8431 8561
imp 6988 89
all 8563
imp 8564 89
imp 7026 89
all 8566
imp 8567 89
imp 6334 2370
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 2380 2546
imp 2539 8574
imp 8575 89
imp 8573 8576
imp 8577 89
imp 8578 89
imp 3343 8579
imp 8580 89
imp 8581 89
imp 6320 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
= 261 0
imp 2313 8591
imp 2106 8591
imp 3906 2337
all 8594
all 8595
imp 8596 3926
imp 8597 89
imp 8598 89
imp 401 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 2161
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 6999
imp 8613 89
imp 8614 89
imp 8593 8615
imp 8616 89
imp 8617 89
imp 8592 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
spec 8588 168 2293
= 168 0
imp 2104 8625
imp 1598 8625
imp 2984 2128
all 8628
all 8629
imp 8630 3004
imp 8631 89
imp 8632 89
imp 401 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 7125
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 1642 3550
imp 2170 8647
imp 8648 89
imp 8646 8649
imp 8650 89
imp 8651 89
imp 8627 8652
imp 8653 89
imp 8654 89
imp 8626 8655
imp 8656 89
spec 8621 5 2293
mp 2104 2293 2293
intro 8659
dne 8660
intro 8661
mp 8626 2293 8662
mp 1598 2293 2293
intro 8664
dne 8665
intro 8666
mp 8627 2293 8667
imp 1908 1616
all 8669
all 8670
= 4464 1931
imp 8672 89
all 8673
imp 8674 89
+ 1936 4462
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
imp 8671 8684
imp 8685 89
imp 8686 89
imp 401 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
* 1 658
* 8696 5
= 8697 127
imp 8698 89
imp 8695 8699
imp 8700 89
spec 8644 8696 2293
* 112 1234
s 8703
+ 8704 1
= 8705 2990
imp 8706 89
all 8707
imp 8708 89
+ 2995 8703
= 17 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 89
imp 8630 8718
imp 8719 89
imp 8720 89
imp 401 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 6727 8729
imp 865 2337
all 8731
all 8732
* 112 1600
s 8734
+ 8735 1
= 8736 874
imp 8737 89
all 8738
imp 8739 89
+ 879 8734
= 17 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8740 8746
imp 8747 89
imp 8748 89
imp 8733 8749
imp 8750 89
imp 8751 89
imp 401 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 3070 8760
all 8761
spec 902 658 2293
spec 8762 17 8763
spec 8730 1 8764
mp 1675 8765 2293
mp 8695 2293 8766
* 830 17
= 8768 1
* 658 64
* 5 17
* 665 8771
= 8772 1
= 8772 2172
refl 8770
law 8775
subst 8774 64 112 2293 8776
subst 8773 4133 127 2293 8777
* 1 922
= 1 8772
* 1 4167
* 665 17
* 5 8782
= 8783 59
* 1 665
= 2172 8785
spec 66 658 2293
spec 8786 5 8787
refl 8781
law 8789
subst 8784 4167 922 8788 8790
* 830 1
* 5 2172
= 8792 8793
spec 86 1 2293
spec 85 658 8795
spec 8794 5 8796
* 1643 5
* 4175 17
= 8799 1364
spec 8786 1 8787
refl 8798
law 8802
subst 8800 1643 8696 8801 8803
= 1 8799
* 4175 1
* 665 59
= 8806 8807
* 762 5
* 8809 1
* 762 59
= 8810 8811
all 8812
spec 86 658 2293
spec 8813 1 8814
spec 8808 5 8815
subst 8805 8798 8770 8816 8803
subst 8773 8798 8697 8804 8817
subst 8773 8697 8781 8797 8818
subst 8773 8781 8779 8791 8819
subst 8780 8770 8779 8820 8776
subst 8769 8781 8779 8791 8797
subst 8769 8779 8770 8821 8822
subst 8769 8770 127 8778 8823
mp 8698 8767 8824
intro 8825
mp 8701 8702 8826
intro 8827
mp 8646 2293 8828
mp 2170 2293 2293
= 240 1
= 2172 0
refl 112
law 8833
subst 1756 112 0 2293 8834
mul0 658
law 8836
subst 8832 0 112 8835 8837
* 665 127
= 1 8839
refl 4133
law 8841
subst 8840 4133 127 2293 8842
subst 8831 4133 0 8838 8843
mp 1598 2293 8844
intro 8845
mp 1372 8830 8846
intro 8847
intro 8848
mp 8648 8829 8849
intro 8850
mp 8651 8668 8851
intro 8852
mp 8654 8663 8853
intro 8854
mp 8657 8658 8855
intro 8856
mp 8623 8624 8857
intro 8858
intro 8859
mp 1265 2293 2293
intro 8861
intro 8862
mp 6834 2293 8863
intro 8864
dne 8865
mp 1265 8860 8866
intro 8867
mp 1675 2293 2293
intro 8869
intro 8870
mp 6834 2293 8871
intro 8872
dne 8873
mp 1675 8868 8874
intro 8875
mp 6835 8876 2293
mp 8590 2293 8877
intro 8878
gen 8879
mp 6837 2293 8880
intro 8881
dne 8882
intro 8883
mp 6840 2293 2293
intro 8885
intro 8886
mp 6842 2293 8887
intro 8888
dne 8889
mp 6840 8884 8890
intro 8891
mp 6838 2293 2293
intro 8893
intro 8894
mp 6842 2293 8895
intro 8896
dne 8897
mp 6838 8892 8898
intro 8899
mp 6843 2293 2293
intro 8901
intro 8902
mp 6845 2293 8903
intro 8904
dne 8905
mp 6843 8900 8906
intro 8907
mp 6845 2293 7861
intro 8909
dne 8910
mp 1402 8908 8911
intro 8912
mp 6846 2293 2293
intro 8914
intro 8915
mp 6848 2293 8916
intro 8917
dne 8918
mp 6846 8913 8919
intro 8920
mp 1660 2293 2293
intro 8922
intro 8923
mp 6848 2293 8924
intro 8925
dne 8926
mp 1660 8921 8927
intro 8928
mp 6849 8929 2293
mp 8568 2293 8930
intro 8931
gen 8932
mp 6851 2293 8933
intro 8934
dne 8935
mp 8565 2293 8936
intro 8937
gen 8938
mp 8220 8562 8939
intro 8940
dne 8941
mp 8426 2293 8942
intro 8943
gen 8944
mp 915 2293 8945
intro 8946
dne 8947
mp 8044 2293 8948
intro 8949
mp 1529 8423 8950
intro 8951
dne 8952
mp 8044 2293 8953
intro 8954
mp 191 2293 2293
intro 8956
dne 8957
intro 8958
intro 8959
mp 8375 8410 8960
intro 8961
mp 8378 8387 8962
intro 8963
mp 8381 8386 8964
intro 8965
mp 8384 8385 8966
intro 8967
mp 8349 8350 8968
intro 8969
mp 8044 2293 8970
intro 8971
mp 192 8955 8972
intro 8973
dne 8974
mp 8044 2293 8975
intro 8976
= 386 51
imp 8978 89
all 8979
imp 8980 89
spec 181 51 2293
imp 707 2062
imp 1412 8983
imp 108 2062
imp 1507 8985
all 8986
spec 125 385 2293
spec 8987 17 8988
spec 8984 51 8989
mp 1469 8990 2293
mp 1519 8991 2293
mp 8981 8982 8992
intro 8993
dne 8994
intro 8995
intro 8996
mp 8375 8410 8997
intro 8998
mp 8378 8387 8999
intro 9000
mp 8381 8386 9001
intro 9002
mp 8384 8385 9003
intro 9004
mp 8349 8350 9005
intro 9006
mp 8044 2293 9007
intro 9008
mp 8312 8977 9009
intro 9010
dne 9011
intro 9012
imp 3397 8429
spec 9014 1 2293
imp 121 186
imp 812 9016
spec 8300 5 8301
spec 9017 17 9018
mp 234 9019 2293
= 737 6
imp 9021 89
all 9022
imp 9023 89
imp 9024 121
spec 472 5 2293
spec 9025 17 9026
mp 265 9027 2293
mp 540 9020 9028
mp 584 9015 9029
intro 9030
gen 9031
mp 8274 9013 9032
intro 9033
gen 9034
intro 9035
gen 9036
mp 8283 8311 9037
mp 8263 8280 9038
gen 9039
mp 1465 8260 9040
intro 9041
* 238 17
+ 9043 1
= 9044 148
imp 9045 89
all 9046
imp 9047 89
= 1446 9043
imp 9049 89
all 9050
imp 9051 89
* 241 112
= 1125 9053
imp 9054 89
all 9055
imp 9056 89
+ 9053 1
= 9058 5
imp 9059 89
all 9060
imp 9061 89
= 1125 5
imp 9063 89
all 9064
imp 9065 89
imp 9062 9066
imp 9057 9067
* 658 127
s 9069
+ 9070 1
= 9071 17
imp 9072 89
all 9073
imp 9074 89
= 9071 5
imp 9076 89
all 9077
imp 9078 89
imp 108 9079
imp 9075 9080
all 9081
* 261 5
s 148
spec 125 9084 2293
spec 9082 9083 9085
spec 9068 70 9086
+ 146 51
+ 9088 1
= 9089 9043
imp 9090 89
all 9091
imp 9092 89
= 1446 9088
imp 9094 89
all 9095
imp 9096 89
+ 1123 51
= 1125 9098
imp 9099 89
all 9100
imp 9101 89
+ 9098 1
= 9103 5
imp 9104 89
all 9105
imp 9106 89
imp 9107 9066
imp 9102 9108
+ 148 51
spec 9082 9110 9085
spec 9109 9083 9111
= 9084 9110
= 1445 1
imp 9114 9066
spec 110 9084 2293
spec 9115 9110 9116
* 5 112
+ 51 9118
= 1 9088
= 9088 1
+ 9118 51
* 17 127
+ 9123 1
+ 1 9123
= 9124 9125
spec 15 9118 2293
spec 9126 51 9127
= 9088 8457
= 1413 4715
spec 66 112 2293
spec 9130 5 9131
refl 9110
law 9133
subst 9129 148 9118 9132 9134
subst 9121 9122 9119 9128 9135
subst 9120 9110 9119 9136 9134
s 9118
+ 9123 51
= 1 9139
= 9139 1
+ 9118 0
s 9142
+ 9123 0
s 9144
= 9145 193
add0 9118
law 9147
refl 9143
law 9149
subst 9146 9142 9118 9148 9150
addS 9118 0
law 9152
subst 9141 9143 9138 9151 9153
refl 9122
law 9155
subst 9140 9122 9138 9154 9156
= 1445 193
refl 9084
law 9159
subst 9158 148 9118 9132 9160
subst 9114 9138 9122 9157 9161
subst 9114 9122 9119 9128 9162
subst 9114 9119 9110 9137 9163
mp 9113 9117 9164
mp 9097 9112 9165
+ 146 17
+ 9167 1
= 9168 9043
imp 9169 89
all 9170
imp 9171 89
= 9089 9167
imp 9173 89
all 9174
imp 9175 89
+ 1123 112
= 9103 9177
imp 9178 89
all 9179
imp 9180 89
+ 9177 1
= 9182 5
imp 9183 89
all 9184
imp 9185 89
imp 9186 9107
imp 9181 9187
+ 9069 51
+ 9189 1
= 9190 17
imp 9191 89
all 9192
imp 9193 89
= 9190 5
imp 9195 89
all 9196
imp 9197 89
imp 108 9198
imp 9194 9199
all 9200
+ 148 5
spec 125 9110 2293
spec 9201 9202 9203
spec 9188 9083 9204
= 147 146
imp 9206 89
all 9207
imp 9208 89
+ 1123 1
= 9210 1123
imp 9211 89
all 9212
imp 9213 89
+ 1123 5
= 9103 9215
imp 9216 89
all 9217
imp 9218 89
imp 449 9219
imp 9214 9220
+ 9069 1
= 9222 9069
imp 9223 89
all 9224
imp 9225 89
+ 9069 17
+ 9227 1
+ 9069 5
= 9228 9229
imp 9230 89
all 9231
imp 9232 89
imp 108 9233
imp 9226 9234
all 9235
* 665 240
+ 9237 1
= 9238 112
imp 9239 89
all 9240
imp 9241 89
+ 9237 17
+ 9243 1
= 9244 135
imp 9245 89
all 9246
imp 9247 89
imp 108 9248
imp 9242 9249
all 9250
all 9251
spec 144 148 2293
spec 9252 148 9253
spec 9236 51 9254
spec 9221 5 9255
spec 92 148 2293
mp 9209 9256 9257
mp 445 9258 2293
mp 9176 9205 9259
= 9202 9083
= 9167 1
imp 9262 9186
spec 110 9202 2293
spec 9263 9083 9264
+ 5 9118
= 1 9043
= 9043 1
+ 51 112
* 9269 5
+ 51 127
* 9271 17
= 9272 1
+ 387 148
+ 4054 146
= 9275 1
+ 5 148
+ 17 146
= 9278 25
refl 9277
law 9280
subst 9279 148 9118 9132 9281
+ 1 146
= 9275 9283
refl 9274
law 9285
subst 9284 387 5 4112 9286
subst 9276 9277 9266 9282 9287
* 9271 1
+ 55 1413
= 9289 9290
* 4085 1
+ 55 59
= 9292 9293
all 9294
spec 80 51 2293
spec 9295 112 9296
spec 9291 5 9297
subst 9273 9274 9266 9288 9298
= 9043 1364
+ 112 51
+ 1 127
= 128 9302
spec 15 112 2293
spec 9303 51 9304
+ 127 51
= 1 9306
= 9306 1
+ 112 0
s 9309
+ 127 0
s 9311
= 9312 193
add0 112
law 9314
refl 9310
law 9316
subst 9313 9309 112 9315 9317
addS 112 0
law 9319
subst 9308 9310 261 9318 9320
refl 9301
law 9322
subst 9307 9301 261 9321 9323
subst 6080 9301 9269 9305 9324
refl 9083
law 9326
subst 9300 261 9269 9325 9327
subst 9268 9270 9266 9299 9328
subst 9267 9083 9266 9329 9327
+ 9118 5
spec 9126 5 9127
= 9167 42
refl 9202
law 9334
subst 9333 148 9118 9132 9335
subst 9262 9331 9266 9332 9336
subst 9262 9266 9083 9330 9337
mp 9261 9265 9338
mp 9172 9260 9339
mp 9093 9166 9340
mp 9052 9087 9341
= 9058 4159
imp 9343 89
all 9344
imp 9345 89
imp 121 9346
imp 4272 9347
* 861 17
+ 9349 1
= 9350 8512
imp 9351 89
all 9352
imp 9353 89
imp 108 9354
imp 4311 9355
all 9356
* 1281 17
+ 9358 1
= 9359 148
imp 9360 89
all 9361
imp 9362 89
imp 108 9363
imp 4359 9364
all 9365
all 9366
spec 157 261 2293
spec 9367 17 9368
spec 9357 5 9369
spec 9348 1 9370
mp 1444 9371 2293
mp 108 9372 2293
mp 9048 9342 9373
intro 9374
intro 9375
intro 9376
gen 9377
gen 9378
gen 9379
gen 9380
mp 1457 9042 9381
intro 9382
mp 1412 2293 2293
mp 1219 9384 2293
intro 9385
mp 1420 9386 7840
intro 9387
mp 1408 9388 7848
intro 9389
mp 1423 9390 7856
intro 9391
mp 1402 9392 7864
intro 9393
mp 1426 9394 7872
intro 9395
mp 1401 9396 7880
intro 9397
mp 1429 9398 2293
intro 9399
intro 9400
intro 9401
gen 9402
gen 9403
gen 9404
gen 9405
mp 1440 9383 9406
intro 9407
intro 3669
gen 9409
intro 9410
gen 9411
gen 9412
gen 9413
gen 9414
mp 1435 9408 9415
intro 9416
= 8771 127
imp 1339 1184
imp 9419 89
imp 9420 89
imp 401 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 1619 3891
imp 9430 89
imp 9431 89
imp 401 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 1630 104
imp 9440 9441
imp 2131 3962
imp 9443 89
imp 9444 89
imp 401 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 2159 104
imp 9453 9454
all 9455
spec 6459 112 6460
spec 9456 1 9457
spec 9442 5 9458
mp 1363 9459 2293
mp 9429 9460 2293
subst 1631 1 5 9461 2293
intro 9462
mp 1365 2293 2293
intro 9464
intro 9465
mp 1367 2293 9466
intro 9467
dne 9468
mp 1365 9463 9469
intro 9470
mp 1363 2293 2293
intro 9472
intro 9473
mp 1367 2293 9474
intro 9475
dne 9476
mp 1363 9471 9477
intro 9478
mp 1368 9479 2293
mp 9418 2293 9480
intro 9481
gen 9482
mp 1370 2293 9483
intro 9484
dne 9485
intro 9486
mp 1379 2293 2293
intro 9488
intro 9489
mp 1381 2293 9490
intro 9491
dne 9492
mp 1379 9487 9493
intro 9494
mp 1371 2293 2293
intro 9496
intro 9497
mp 1381 2293 9498
intro 9499
dne 9500
mp 1371 9495 9501
intro 9502
mp 1382 2293 2293
intro 9504
intro 9505
mp 1384 2293 9506
intro 9507
dne 9508
mp 1382 9503 9509
intro 9510
mp 1336 2293 2293
intro 9512
intro 9513
mp 1384 2293 9514
intro 9515
dne 9516
mp 1336 9511 9517
intro 9518
mp 1385 2293 2293
intro 9520
intro 9521
mp 1387 2293 9522
intro 9523
dne 9524
mp 1385 9519 9525
intro 9526
mp 1334 2293 2293
intro 9528
intro 9529
mp 1387 2293 9530
intro 9531
dne 9532
mp 1334 9527 9533
intro 9534
mp 1388 9535 2293
intro 9536
intro 9537
gen 9538
gen 9539
gen 9540
gen 9541
gen 9542
mp 1395 9417 9543
intro 9544
imp 1264 89
all 9546
imp 3516 89
all 9548
imp 9549 89
spec 907 127 2293
spec 9550 5 9551
imp 8090 89
all 9553
imp 3042 89
all 9555
imp 9556 89
spec 907 240 2293
spec 9557 127 9558
* 17 665
* 9560 1
= 9561 240
imp 9562 89
all 9563
imp 9564 89
* 17 112
= 9561 9566
imp 9567 89
all 9568
imp 9569 89
* 4431 1
= 9571 148
imp 9572 89
all 9573
imp 9574 89
imp 9575 2385
imp 1219 9576
* 146 1
= 9578 4159
imp 9579 89
all 9580
imp 9581 89
imp 9582 912
imp 1372 9583
all 9584
spec 1228 5 2293
spec 9585 658 9586
spec 9577 17 9587
subst 1509 5 0 2293 3712
spec 49 17 2293
subst 7730 0 5 9589 9590
= 1 9566
refl 8771
law 9593
subst 9592 8771 127 2293 9594
subst 8831 8771 0 9591 9595
mp 1598 2293 9596
intro 9597
mp 2073 9588 9598
= 9571 5
imp 9600 89
all 9601
imp 9602 89
subst 9603 127 8771 9595 2293
mp 9570 9599 9604
mp 7157 2293 9605
intro 9606
= 9561 5
imp 9608 89
all 9609
imp 9610 89
= 9571 17
imp 9612 89
all 9613
imp 9614 89
imp 912 9603
imp 9615 9616
* 127 795
* 9618 1
= 9619 17
imp 9620 89
all 9621
imp 9622 89
= 9619 5
imp 9624 89
all 9625
imp 9626 89
imp 912 9627
imp 9623 9628
all 9629
spec 920 922 2293
spec 9630 1 9631
spec 9617 127 9632
s 9618
+ 9634 1
= 9635 2990
imp 9636 89
all 9637
imp 9638 89
+ 2995 9618
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 89
imp 2987 9648
imp 9649 89
imp 9650 89
imp 401 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
= 239 658
imp 9660 89
all 9661
imp 9662 89
= 2212 665
imp 9664 89
all 9665
imp 9666 89
imp 3906 2128
all 9668
all 9669
* 240 1234
s 9671
+ 9672 1
= 9673 3912
imp 9674 89
all 9675
imp 9676 89
+ 3917 9671
= 17 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
imp 9685 89
imp 9670 9686
imp 9687 89
imp 9688 89
imp 401 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 8114 9603
imp 9697 9698
imp 9667 9699
= 2948 762
imp 9701 89
all 9702
imp 9703 89
imp 4315 2337
all 9705
all 9706
imp 9707 4335
imp 9708 89
imp 9709 89
imp 401 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 8141 912
imp 9718 9719
imp 9704 9720
all 9721
imp 4364 1925
all 9723
all 9724
imp 9725 4384
imp 9726 89
imp 9727 89
imp 401 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 6334 912
imp 9736 9737
imp 4359 9738
all 9739
all 9740
imp 1165 2233
all 9742
all 9743
imp 9744 1184
imp 9745 89
imp 9746 89
imp 401 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 7279 912
imp 9755 9756
imp 132 9757
all 9758
all 9759
all 9760
spec 1216 658 2293
spec 9761 261 9762
spec 9741 240 9763
spec 9722 922 9764
spec 9700 1 9765
= 1592 127
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
spec 7474 112 7475
mp 9771 9772 2293
mp 9663 9766 9773
imp 6270 1184
imp 9775 89
imp 9776 89
imp 401 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
= 8705 3912
imp 9786 89
all 9787
imp 9788 89
+ 3917 8703
= 17 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9789 9795
imp 9796 89
imp 9797 89
imp 9670 9798
imp 9799 89
imp 9800 89
imp 401 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 6441 9809
spec 8762 112 8763
spec 9810 5 9811
mp 9785 9812 2293
mp 9659 9774 9813
mp 8090 9814 2293
mp 9611 9633 9815
spec 8115 1 2293
mp 8090 9817 2293
mp 533 9816 9818
mp 9565 9607 9819
intro 9820
imp 6441 1631
spec 9822 5 2293
mp 9785 9823 2293
mp 9418 9821 9824
mp 89 2293 9825
intro 9826
gen 9827
mp 9554 9559 9828
intro 9829
dne 9830
mp 89 2293 9831
intro 9832
gen 9833
mp 9547 9552 9834
intro 9835
dne 9836
intro 9837
dne 9838
intro 9839
mp 1315 2293 9840
imp 6281 89
all 9842
spec 9557 17 9558
= 70 240
imp 9845 89
all 9846
imp 9847 89
= 1413 17
imp 9849 89
all 9850
imp 9851 89
imp 912 1417
imp 9852 9853
all 9854
spec 920 5 2293
spec 9855 1 9856
spec 918 127 9857
= 2100 240
imp 9859 89
all 9860
imp 9861 89
= 2212 2343
imp 9863 89
all 9864
imp 9865 89
+ 2348 240
= 17 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9866 9872
imp 9873 89
imp 9874 89
imp 4554 9875
imp 9876 89
imp 9877 89
imp 401 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 6441 916
imp 9886 9887
imp 9862 9888
= 2309 658
imp 9890 89
all 9891
imp 9892 89
= 239 2503
imp 9894 89
all 9895
imp 9896 89
+ 2508 127
= 17 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9897 9903
imp 9904 89
imp 9905 89
imp 8130 9906
imp 9907 89
imp 9908 89
imp 401 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 2111 2337
all 9918
all 9919
imp 9920 2148
imp 9921 89
imp 9922 89
imp 401 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 912
imp 9917 9932
imp 9893 9933
all 9934
= 2486 112
imp 9936 89
all 9937
imp 9938 89
= 169 2321
imp 9940 89
all 9941
imp 9942 89
imp 9943 1925
all 9944
all 9945
* 4360 5
s 9947
= 239 9948
imp 9949 89
all 9950
imp 9951 89
* 1 9948
+ 9953 127
= 17 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
imp 9961 89
imp 9946 9962
imp 9963 89
imp 9964 89
imp 401 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 9737
imp 9939 9974
all 9975
all 9976
spec 9761 240 9762
spec 9977 112 9978
spec 9935 5 9979
spec 9889 1 9980
mp 9770 9981 2293
mp 3973 9982 2293
mp 6281 9983 2293
mp 912 9858 9984
spec 531 17 2293
spec 9822 1 2293
mp 6281 9987 2293
mp 1365 9986 9988
intro 9989
mp 533 9985 9990
mp 9848 2293 9991
intro 9992
gen 9993
mp 9843 9844 9994
intro 9995
dne 9996
intro 9997
gen 9998
intro 9999
mp 1316 9841 10000
intro 10001
intro 10002
intro 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
gen 10009
gen 10010
mp 1328 9545 10011
intro 10012
spec 460 1 2293
= 127 193
imp 10015 89
all 10016
spec 198 112 2293
mp 1372 10018 2293
= 148 17
* 148 193
= 10021 220
* 146 193
* 112 193
= 10023 10024
= 146 112
imp 10025 10026
* 1123 193
= 10028 221
= 1123 5
imp 10029 10030
all 10031
spec 229 148 2293
spec 10032 17 10033
spec 10027 1 10034
= 9578 458
* 146 240
= 10037 1
* 127 112
* 10039 5
* 240 127
* 10041 17
= 10042 1
spec 4231 17 4232
subst 10043 146 9123 10044 2293
* 112 127
* 5 10046
= 1 10042
* 10046 5
* 127 240
* 10050 17
= 10051 1
* 112 4050
* 127 4027
= 10054 1
* 9118 127
* 9123 1
* 17 1413
= 10057 10058
* 148 1
* 112 59
= 10060 10061
all 10062
spec 86 5 2293
spec 10063 112 10064
spec 10059 127 10065
* 148 127
= 10037 4230
refl 10067
law 10069
subst 10068 148 9118 9132 10070
= 1 10037
* 127 70
= 9578 10073
* 8512 1
* 240 59
= 10075 10076
all 10077
spec 86 112 2293
spec 10078 5 10079
spec 10074 127 10080
subst 10072 10067 10053 10081 10070
subst 10055 10067 10056 10071 10082
subst 10055 10056 10047 10066 10083
* 112 4159
* 127 4123
= 10086 1413
refl 10085
law 10088
subst 10087 4159 4050 4233 10089
* 10050 1
* 127 1268
= 10091 10092
spec 10078 127 10079
spec 10093 5 10094
subst 10052 10085 10053 10090 10095
subst 10052 10053 10047 10084 10096
= 10042 1364
spec 4231 112 4232
refl 10040
law 10100
subst 10098 10039 10046 10099 10101
subst 10043 10049 10047 10097 10102
subst 10048 10040 10047 10103 10101
subst 10038 10056 10047 10066 10071
subst 10038 10047 10040 10104 10105
subst 10038 10040 9123 10045 10106
subst 10036 127 193 2293 10107
mp 10022 10035 10108
mp 10020 2293 10109
intro 10110
gen 10111
mp 10017 10019 10112
intro 10113
dne 10114
mp 909 10014 10115
intro 10116
mp 462 2293 10117
intro 10118
gen 10119
mp 1223 2293 10120
intro 10121
dne 10122
intro 10123
intro 10124
gen 10125
gen 10126
gen 10127
mp 1229 10013 10128
intro 10129
spec 9557 1 9558
= 1413 112
imp 10132 89
all 10133
imp 10134 89
imp 1619 4525
imp 10136 89
imp 10137 89
imp 401 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
s 4133
+ 10147 1
= 10148 1283
imp 10149 89
all 10150
imp 10151 89
+ 1288 4133
= 17 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
imp 1619 10161
imp 10162 89
imp 10163 89
imp 401 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
s 8839
+ 10173 1
= 10174 2134
imp 10175 89
all 10176
imp 10177 89
+ 2139 8839
= 17 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 89
imp 2131 10187
imp 10188 89
imp 10189 89
imp 401 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 2159 8555
imp 10198 10199
imp 2340 4567
imp 10201 89
imp 10202 89
imp 401 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 2368 104
imp 10211 10212
all 10213
imp 6323 1067
imp 10215 89
imp 10216 89
imp 401 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 6334 104
imp 10225 10226
all 10227
all 10228
spec 1083 658 2293
spec 10229 127 10230
spec 10214 458 10231
spec 10200 17 10232
imp 657 2128
all 10234
all 10235
s 9083
= 10174 10237
imp 10238 89
all 10239
imp 10240 89
* 1 10237
+ 10242 8839
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10241 10248
imp 10249 89
imp 10250 89
imp 10236 10251
imp 10252 89
imp 10253 89
imp 401 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
+ 1600 665
= 169 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 2128
all 10268
all 10269
* 665 112
s 10271
+ 10272 1
+ 795 240
s 10274
* 10275 5
s 10276
= 10273 10277
imp 10278 89
all 10279
imp 10280 89
* 1 10277
+ 10282 10271
= 17 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 10281 10288
imp 10289 89
imp 10290 89
imp 10270 10291
imp 10292 89
imp 10293 89
imp 401 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 3316 10302
+ 2112 658
= 169 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 2337
all 10309
all 10310
* 762 112
s 10312
+ 10313 1
+ 1234 127
s 10315
* 10316 5
s 10317
= 10314 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 10312
= 17 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 10331 89
imp 10311 10332
imp 10333 89
imp 10334 89
imp 401 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 3070 10343
all 10344
= 2948 2134
imp 10346 89
all 10347
imp 10348 89
+ 2139 658
= 17 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10349 10355
imp 10356 89
imp 10357 89
imp 3949 10358
imp 10359 89
imp 10360 89
imp 401 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
+ 2321 658
= 169 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 1925
all 10375
all 10376
+ 1600 127
s 10378
* 10379 5
s 10380
= 1125 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 1123
= 17 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 89
imp 10377 10395
imp 10396 89
imp 10397 89
imp 401 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 3095 10406
all 10407
all 10408
imp 8114 10409
imp 755 2233
all 10411
all 10412
imp 10413 849
imp 10414 89
imp 10415 89
imp 401 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 1119 2233
all 10425
all 10426
imp 10427 1143
imp 10428 89
imp 10429 89
imp 401 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10424 10438
all 10439
all 10440
imp 3070 10441
all 10442
spec 1160 658 2293
spec 10443 240 10444
spec 10410 112 10445
mp 10369 10446 2293
spec 10345 5 10447
spec 10303 1 10448
mp 3516 10449 2293
subst 10262 621 127 2293 10450
mp 10172 10233 10451
mp 10146 10452 2293
= 458 458
= 1413 4159
imp 10455 89
spec 10456 1 2293
mp 10454 10457 8543
intro 10458
subst 1272 458 17 10453 10459
mp 10135 2293 10460
intro 10461
gen 10462
mp 9549 10131 10463
intro 10464
dne 10465
mp 462 2293 10466
intro 10467
gen 10468
mp 131 2293 10469
intro 10470
dne 10471
intro 10472
intro 10473
intro 10474
gen 10475
gen 10476
gen 10477
gen 10478
gen 10479
mp 1217 10130 10480
intro 10481
+ 762 861
= 169 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 1100
all 10488
all 10489
+ 658 238
s 10491
* 10492 5
s 10493
= 1125 10494
imp 10495 89
all 10496
imp 10497 89
* 1 10494
+ 10499 1123
= 17 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10498 10505
imp 10506 89
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10510 89
imp 401 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 4737 10519
all 10520
imp 1156 10521
all 10522
+ 665 0
= 169 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 1012
all 10529
all 10530
s 10039
+ 10532 1
+ 240 0
s 10534
* 10535 5
s 10536
= 10533 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 10039
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10550 89
imp 10531 10551
imp 10552 89
imp 10553 89
imp 401 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 8366 10562
all 10563
ind 1156
+ 762 0
= 169 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 1100
all 10571
all 10572
+ 658 0
s 10574
* 10575 5
s 10576
= 737 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 112
= 17 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
imp 10590 89
imp 10573 10591
imp 10592 89
imp 10593 89
imp 401 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
= 1 69
= 70 17
imp 8328 965
spec 967 112 2293
spec 10605 1 10606
mp 8366 10607 2293
subst 3398 1 51 10608 3407
spec 53 5 2293
subst 10604 51 1 10609 10610
refl 59
law 10612
subst 10603 59 5 10611 10613
imp 657 1100
all 10615
all 10616
= 2212 10237
imp 10618 89
all 10619
imp 10620 89
+ 10242 240
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
imp 10617 10630
imp 10631 89
imp 10632 89
imp 401 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
= 1 9309
add0 17
law 10643
refl 4097
law 10645
subst 10642 4097 17 10644 10646
subst 10641 17 4097 10647 2293
subst 10602 5 59 10614 10648
intro 10649
gen 10650
mp 10564 10565 10651
= 5 8696
imp 10653 89
imp 6281 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 2211 10659
imp 4461 981
imp 10661 89
imp 10662 89
imp 401 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
= 5 8785
imp 10672 89
imp 3316 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10671 10678
all 10679
spec 1053 127 2293
spec 10680 5 10681
spec 10660 1 10682
mp 4737 10683 2293
+ 795 1281
= 169 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 1250
all 10690
all 10691
+ 665 241
s 10693
* 10694 5
s 10695
= 9071 10696
imp 10697 89
all 10698
imp 10699 89
* 1 10696
+ 10701 9069
= 17 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10700 10707
imp 10708 89
imp 10709 89
imp 10692 10710
imp 10711 89
imp 10712 89
imp 401 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
+ 1234 2132
= 169 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 1616
all 10727
all 10728
s 10483
* 10730 5
s 10731
= 737 10732
imp 10733 89
all 10734
imp 10735 89
* 1 10732
+ 10737 112
= 17 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 10736 10743
imp 10744 89
imp 10745 89
imp 10729 10746
imp 10747 89
imp 10748 89
imp 401 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
* 458 240
* 4159 658
= 10759 1
* 112 4230
* 127 922
= 10762 1413
subst 1509 5 4230 2293 3712
refl 10761
law 10765
subst 10763 4230 5 10764 10766
* 1 869
= 1 10762
= 10762 1
* 1043 240
* 4050 1
* 5 1413
= 10772 10773
spec 85 112 8795
spec 10774 240 10775
= 10759 8696
spec 9130 1 9131
refl 10758
law 10779
subst 10777 458 1043 10778 10780
= 1 10759
* 4159 1
* 127 59
= 10783 10784
spec 10078 1 10079
spec 10785 240 10786
subst 10782 10758 10761 10787 10780
subst 10770 10758 10771 10781 10788
subst 10770 10771 10768 10776 10789
subst 10769 10761 10768 10790 10766
subst 10760 10771 10768 10776 10781
subst 10760 10768 10761 10791 10792
subst 10760 10761 148 10767 10793
imp 657 1616
all 10795
all 10796
* 8839 795
s 10798
+ 10799 1
= 10800 10237
imp 10801 89
all 10802
imp 10803 89
+ 10242 10798
= 17 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
imp 10812 89
imp 10797 10813
imp 10814 89
imp 10815 89
imp 401 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
s 133
+ 127 168
+ 240 112
s 10827
= 10828 1
+ 17 127
+ 51 10830
+ 240 261
= 1 10832
= 10832 1
+ 51 17
+ 127 10835
+ 240 9269
= 10837 1
+ 51 133
+ 51 10827
= 10840 356
+ 1 240
= 1329 10842
spec 15 127 2293
spec 10843 17 10844
refl 10839
law 10846
subst 10841 133 10830 10845 10847
+ 240 356
+ 51 1329
= 10849 10850
+ 658 8
+ 5 1592
= 10852 10853
all 10854
spec 34 127 2293
spec 10855 51 10856
spec 10851 17 10857
subst 10838 10839 10831 10848 10858
= 10832 1329
= 261 1
+ 1 112
= 113 10862
spec 15 17 2293
spec 10863 51 10864
= 1 9301
= 9301 1
= 9310 193
refl 4098
law 10869
subst 10868 4097 17 10644 10870
addS 17 0
law 10872
subst 10867 4098 168 10871 10873
refl 4092
law 10875
subst 10866 4092 168 10874 10876
subst 10861 4092 10835 10865 10877
refl 10826
law 10879
subst 10860 168 10835 10878 10880
subst 10834 10836 10831 10859 10881
subst 10833 10826 10831 10882 10880
+ 10830 51
+ 112 240
+ 10885 51
= 10886 1
+ 17 9271
+ 112 356
+ 51 113
= 10889 10890
+ 127 8
+ 5 128
= 10892 10893
all 10894
spec 34 17 2293
spec 10895 51 10896
spec 10891 127 10897
+ 17 9306
+ 240 51
+ 112 10900
= 10901 113
spec 10843 51 10844
refl 10899
law 10904
subst 10902 9306 9271 10903 10905
+ 10885 1
+ 112 1329
= 10907 10908
+ 127 5
+ 10910 1
= 10911 10892
all 10912
spec 23 17 2293
spec 10913 127 10914
spec 10909 51 10915
subst 10887 10899 10888 10906 10916
subst 10887 10888 10831 10898 10917
s 10830
= 1 10886
+ 10830 0
s 10921
+ 10885 0
s 10923
= 10924 193
add0 10830
law 10926
refl 10922
law 10928
subst 10925 10921 10830 10927 10929
addS 10830 0
law 10931
subst 10887 10922 10919 10930 10932
refl 10884
law 10934
subst 10920 10884 10919 10933 10935
= 10828 193
refl 10825
law 10938
subst 10937 133 10830 10845 10939
subst 10829 10919 10884 10936 10940
subst 10829 10884 10831 10918 10941
subst 10829 10831 10826 10883 10942
+ 795 665
= 169 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 1250
all 10949
all 10950
+ 665 240
s 10952
* 10953 5
s 10954
= 10148 10955
imp 10956 89
all 10957
imp 10958 89
* 1 10955
+ 10960 4133
= 17 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
imp 10968 89
imp 10951 10969
imp 10970 89
imp 10971 89
imp 401 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
+ 1234 762
= 169 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 1616
all 10986
all 10987
s 1115
* 10989 5
s 10990
= 737 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 112
= 17 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
imp 11004 89
imp 10988 11005
imp 11006 89
imp 11007 89
imp 401 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
s 10981
= 169 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 1616
all 11022
all 11023
s 10989
* 11025 5
s 11026
= 4464 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 4462
= 17 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
imp 11040 89
imp 11024 11041
imp 11042 89
imp 11043 89
imp 401 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11016 11052
imp 865 2128
all 11054
all 11055
= 8705 874
imp 11057 89
all 11058
imp 11059 89
+ 879 8703
= 17 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
imp 11068 89
imp 11056 11069
imp 11070 89
imp 11071 89
imp 401 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 3042 11080
all 11081
spec 902 240 2293
spec 11082 133 11083
spec 11053 458 11084
= 10273 10991
imp 11086 89
all 11087
imp 11088 89
+ 10996 10271
= 17 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11089 11095
imp 11096 89
imp 11097 89
imp 10988 11098
imp 11099 89
imp 11100 89
imp 401 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 6281 11109
spec 11110 1 2293
mp 1264 11111 2293
mp 10980 11085 11112
subst 10824 10825 10826 10943 11113
subst 10757 10758 148 10794 11114
intro 11115
mp 4738 2293 2293
intro 11117
intro 11118
mp 4740 2293 11119
intro 11120
dne 11121
mp 4738 11116 11122
intro 11123
mp 1264 2293 2293
intro 11125
intro 11126
mp 4740 2293 11127
intro 11128
dne 11129
mp 1264 11124 11130
intro 11131
mp 4741 11132 2293
mp 10721 2293 11133
intro 11134
gen 11135
mp 4743 10684 11136
intro 11137
dne 11138
intro 11139
gen 11140
intro 11141
gen 11142
mp 10523 10652 11143
intro 11144
gen 11145
gen 11146
gen 11147
mp 1161 10482 11148
intro 11149
imp 4714 104
imp 3848 11151
all 11152
all 11153
imp 1082 11154
all 11155
= 239 388
imp 11157 89
all 11158
imp 11159 89
+ 393 127
= 17 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11160 11166
imp 11167 89
imp 11168 89
imp 3746 11169
imp 11170 89
imp 11171 89
imp 401 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 3757 104
imp 11180 11181
all 11182
all 11183
ind 1082
imp 8366 965
spec 967 17 2293
spec 11186 1 11187
mp 3757 11188 2293
subst 3398 1 51 11189 3407
spec 11186 5 11187
mp 11180 11191 2293
subst 4671 51 1 11190 11192
intro 11193
intro 11194
gen 11195
gen 11196
mp 11184 11185 11197
= 17 4715
imp 11199 89
imp 1793 11200
imp 11201 89
imp 11202 89
all 11203
imp 1308 4739
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 3870 11209
imp 865 1250
all 11211
all 11212
imp 11213 981
imp 11214 89
imp 11215 89
imp 401 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 1675 10654
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11224 11229
all 11230
spec 1053 112 2293
spec 11231 17 11232
spec 11210 5 11233
mp 3848 11234 2293
= 17 4230
imp 11236 89
imp 1308 11237
imp 11238 89
imp 11239 89
all 11240
= 239 2990
imp 11242 89
all 11243
imp 11244 89
+ 2995 127
= 17 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
imp 11253 89
imp 3859 11254
imp 11255 89
imp 11256 89
imp 401 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 8090 10654
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 3937 11270
spec 10680 112 10681
spec 11271 5 11272
mp 11265 11273 2293
* 17 658
= 11275 1
mp 11236 2293 2293
intro 11277
intro 11278
mp 11238 2293 11279
intro 11280
dne 11281
refl 17
law 11283
subst 1749 17 4230 11282 11284
= 11275 8696
= 2212 2134
imp 11287 89
all 11288
imp 11289 89
+ 2139 240
= 17 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
imp 11298 89
imp 3949 11299
imp 11300 89
imp 11301 89
imp 401 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 8090 4671
imp 11310 11311
imp 8114 104
imp 4578 11313
all 11314
spec 11315 5 2293
spec 11312 1 11316
= 112 406
imp 11318 89
imp 3902 11319
mp 3902 2293 2293
intro 11321
intro 11322
mp 11320 2293 11323
intro 11324
dne 11325
mp 3902 11317 11326
mp 1308 2293 2293
intro 11328
intro 11329
mp 11238 2293 11330
intro 11331
dne 11332
mp 1308 11327 11333
refl 406
law 11335
subst 11286 5 1 11334 11336
subst 11276 4230 17 11285 11337
mp 11318 2293 2293
intro 11339
intro 11340
mp 11320 2293 11341
intro 11342
dne 11343
subst 6499 406 17 11338 11344
mp 7123 2293 11345
intro 11346
gen 11347
mp 11241 11274 11348
intro 11349
dne 11350
mp 37 2293 11351
intro 11352
gen 11353
mp 11204 11235 11354
intro 11355
dne 11356
intro 11357
intro 11358
gen 11359
gen 11360
intro 11361
gen 11362
mp 11156 11198 11363
gen 11364
mp 1084 11150 11365
intro 11366
imp 11204 89
= 112 4230
imp 11369 89
imp 1308 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 4828 89
all 11376
= 240 300
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 298 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
all 11387
spec 383 5 2293
spec 11388 1 11389
spec 381 112 11390
= 127 8696
imp 11392 89
imp 8090 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
spec 11396 1 2293
= 127 394
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 392 11404
imp 11405 89
= 658 300
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 298 11411
imp 11412 89
= 658 1092
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 1091 11418
imp 11419 89
imp 11413 11420
imp 1165 11421
all 11422
all 11423
= 169 1170
imp 11425 89
all 11426
imp 11427 89
+ 1175 17
= 127 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 89
imp 11424 11437
imp 11438 89
imp 11439 89
imp 11406 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
spec 1306 17 2293
= 386 4055
imp 11447 89
all 11448
imp 11449 89
+ 4891 51
= 112 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
* 409 127
s 11459
= 999 11460
imp 11461 89
all 11462
imp 11463 89
* 1 11460
+ 11465 997
= 240 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11464 11471
imp 11472 89
imp 819 11473
imp 996 11474
all 11475
all 11476
imp 11477 11376
imp 11478 89
imp 11479 89
imp 11458 11480
imp 11481 89
spec 11443 5 2293
mp 11458 2293 2293
= 737 2132
imp 11485 89
all 11486
imp 11487 89
* 1962 240
s 11489
= 1087 11490
imp 11491 89
all 11492
imp 11493 89
* 1 11490
+ 11495 1085
= 658 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11494 11501
imp 11502 89
imp 5008 11503
imp 11488 11504
* 409 658
s 11506
= 1237 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 1235
= 665 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
imp 674 11520
imp 3906 11521
all 11522
spec 11523 5 2293
spec 11505 1 11524
= 2100 1281
imp 11526 89
all 11527
imp 11528 89
= 2309 5
imp 11530 89
all 11531
imp 11532 89
imp 11533 3485
imp 5094 11534
spec 4049 658 4051
spec 11535 861 11536
mp 996 11537 2293
spec 102 658 2293
mp 11529 11538 11539
mp 1908 11525 11540
mp 819 11541 2293
intro 11542
intro 11543
gen 11544
gen 11545
mp 11477 2293 11546
mp 4828 11547 2293
intro 11548
mp 11479 11484 11549
intro 11550
mp 11482 11483 11551
intro 11552
mp 11445 11446 11553
intro 11554
mp 1308 2293 11555
* 1929 17
s 11557
= 924 11558
imp 11559 89
all 11560
imp 11561 89
* 1 11558
+ 11563 922
= 112 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11562 11569
imp 11570 89
= 239 11558
imp 11572 89
all 11573
imp 11574 89
+ 11563 127
= 112 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11575 11581
imp 11582 89
* 2988 112
s 11584
= 2212 11585
imp 11586 89
all 11587
imp 11588 89
* 1 11585
+ 11590 240
= 127 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11589 11596
imp 11597 89
= 7 11585
imp 11599 89
all 11600
imp 11601 89
+ 11590 5
= 127 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11602 11608
imp 11609 89
imp 11610 6499
imp 11598 11611
* 3910 127
s 11613
= 169 11614
imp 11615 89
all 11616
imp 11617 89
* 1 11614
+ 11619 17
= 240 11620
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 11618 11625
imp 11626 89
= 7 11614
imp 11628 89
all 11629
imp 11630 89
+ 11619 5
= 240 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 104
imp 11627 11640
all 11641
spec 5012 238 5033
spec 11642 112 11643
spec 11612 4230 11644
mp 11583 11645 2293
= 2948 861
imp 11647 89
all 11648
imp 11649 89
* 861 112
s 11651
= 7 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 5
= 127 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
= 832 11585
imp 11666 89
all 11667
imp 11668 89
+ 11590 830
= 127 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
imp 11665 11677
imp 11650 11678
imp 1908 11474
all 11680
spec 11681 127 2293
spec 11679 1 11682
spec 92 238 2293
mp 3878 11683 11684
mp 4828 11685 2293
mp 11571 11646 11686
mp 11369 11556 11687
intro 11688
mp 11372 11399 11689
intro 11690
mp 11398 2293 11691
intro 11692
gen 11693
mp 11377 11391 11694
intro 11695
dne 11696
intro 11697
mp 980 2293 2293
intro 11699
intro 11700
mp 982 2293 11701
intro 11702
dne 11703
mp 980 11698 11704
intro 11705
mp 868 2293 2293
intro 11707
intro 11708
mp 982 2293 11709
intro 11710
dne 11711
mp 868 11706 11712
intro 11713
mp 983 2293 2293
intro 11715
intro 11716
mp 985 2293 11717
intro 11718
dne 11719
mp 983 11714 11720
intro 11721
mp 401 2293 2293
intro 11723
intro 11724
mp 985 2293 11725
intro 11726
dne 11727
mp 401 11722 11728
intro 11729
mp 986 11730 2293
mp 11375 2293 11731
intro 11732
gen 11733
mp 988 2293 11734
intro 11735
dne 11736
mp 11368 2293 11737
intro 11738
gen 11739
mp 991 2293 11740
intro 11741
dne 11742
intro 11743
gen 11744
gen 11745
gen 11746
mp 1054 11367 11747
intro 11748
= 5 51
= 17 51
= 239 4055
imp 11752 89
all 11753
imp 11754 89
+ 4891 127
= 112 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11755 11761
imp 11762 89
imp 4899 5314
imp 11763 11764
all 4955
= 658 329
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 327 11771
imp 11772 89
= 658 341
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 340 11778
imp 11779 89
imp 11780 104
imp 11773 11781
all 11782
all 11783
all 11784
spec 354 5 2293
spec 11785 1 11786
spec 352 0 11787
spec 11766 17 11788
spec 11765 51 11789
mp 952 11790 2293
mp 401 11791 2293
intro 11792
mp 952 2293 2293
intro 11794
intro 11795
mp 954 2293 11796
intro 11797
dne 11798
mp 952 11793 11799
intro 11800
mp 940 2293 2293
intro 11802
intro 11803
mp 954 2293 11804
intro 11805
dne 11806
mp 940 11801 11807
intro 11808
mp 955 2293 2293
intro 11810
intro 11811
mp 957 2293 11812
intro 11813
dne 11814
mp 955 11809 11815
intro 11816
mp 957 2293 11725
intro 11818
dne 11819
mp 401 11817 11820
intro 11821
mp 958 11822 2293
mp 11751 2293 11823
intro 11824
gen 11825
mp 960 2293 11826
intro 11827
dne 11828
mp 11750 2293 11829
intro 11830
gen 11831
mp 963 2293 11832
intro 11833
dne 11834
intro 11835
gen 11836
gen 11837
mp 968 11749 11838
intro 11839
= 1268 112
imp 11841 89
all 11842
imp 11843 89
= 10784 17
spec 11842 59 2293
* 240 69
= 11847 1
* 4123 5
= 11849 1
= 11849 64
refl 10783
law 11852
subst 11851 4159 112 2293 11853
subst 11850 458 17 2293 11854
= 1 11849
* 4123 1
* 240 70
= 11857 11858
* 4167 1
* 658 59
= 11860 11861
all 11862
spec 86 127 2293
spec 11863 5 11864
spec 11859 1 11865
subst 11856 10783 10784 11866 11853
subst 11848 10783 17 11855 11867
mp 11845 11846 11868
intro 11869
mp 11844 2293 11870
intro 11871
gen 11872
mp 461 2293 11873
intro 11874
dne 11875
mp 9852 2293 11876
intro 11877
gen 11878
mp 461 2293 11879
intro 11880
dne 11881
intro 11882
intro 11883
gen 11884
gen 11885
gen 11886
mp 921 11840 11887
intro 11888
imp 992 89
all 11890
imp 11891 89
imp 906 11892
all 11893
imp 964 89
all 11895
imp 11896 89
ind 906
spec 11895 51 2293
spec 440 1 2293
mp 440 11899 11900
intro 11901
mp 11897 11898 11902
imp 4714 89
all 11904
imp 11905 89
spec 11904 1364 2293
s 4037
+ 11908 1
= 11909 1931
imp 11910 89
all 11911
imp 11912 89
+ 1936 4037
= 17 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
imp 11921 89
imp 3824 11922
imp 11923 89
imp 11924 89
imp 401 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 1042 11933
* 112 665
s 11935
+ 11936 1
= 11937 874
imp 11938 89
all 11939
imp 11940 89
+ 879 11935
= 17 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11941 11947
imp 11948 89
imp 11949 89
imp 4726 11950
imp 11951 89
imp 11952 89
imp 401 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 1114 11961
all 11962
spec 902 17 2293
spec 11963 5 11964
spec 11934 1 11965
mp 860 11966 2293
mp 899 11907 11967
intro 11968
mp 11906 2293 11969
intro 11970
gen 11971
mp 905 2293 11972
intro 11973
dne 11974
intro 11975
gen 11976
mp 11894 11903 11977
gen 11978
mp 908 11889 11979
intro 11980
* 127 658
s 11982
+ 11983 1
= 11984 1931
imp 11985 89
all 11986
imp 11987 89
+ 1936 11982
= 17 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11988 11994
imp 11995 89
imp 11996 89
imp 3824 11997
imp 11998 89
imp 11999 89
imp 401 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
* 240 665
s 12009
+ 12010 1
= 12011 2990
imp 12012 89
all 12013
imp 12014 89
+ 2995 12009
= 17 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 12023 89
imp 3859 12024
imp 12025 89
imp 12026 89
imp 401 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 5073 307
imp 2984 12036
all 12037
all 12038
imp 12039 89
imp 12023 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 674 307
imp 3906 12048
all 12049
all 12050
imp 12051 89
imp 3925 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
= 795 764
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 761 12065
imp 12066 89
imp 12067 307
imp 755 12068
all 12069
all 12070
imp 12071 89
imp 751 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
all 12080
all 12081
spec 787 5 2293
spec 12082 1 12083
spec 785 261 12084
spec 12060 9123 12085
* 658 762
s 12087
+ 12088 1
= 12089 3912
imp 12090 89
all 12091
imp 12092 89
+ 3917 12087
= 17 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
imp 12101 89
imp 3909 12102
imp 12103 89
imp 12104 89
imp 401 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
* 665 795
s 12114
+ 12115 1
= 12116 4321
imp 12117 89
all 12118
imp 12119 89
+ 4326 12114
= 17 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12120 12126
imp 12127 89
imp 12128 89
imp 4318 12129
imp 12130 89
imp 12131 89
imp 401 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
= 112 394
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
imp 392 12145
imp 12146 89
= 240 1242
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 1241 12152
imp 12153 89
imp 11384 12154
imp 3906 12155
all 12156
all 12157
= 112 12094
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12093 12163
imp 12164 89
imp 12165 89
imp 12158 12166
imp 12167 89
imp 12168 89
imp 12147 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
spec 12138 5 2293
spec 12172 1 2293
= 386 4066
imp 12177 89
all 12178
imp 12179 89
+ 4933 51
= 127 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12180 12186
imp 12187 89
= 356 861
imp 12189 89
all 12190
imp 12191 89
= 356 1281
imp 12193 89
all 12194
imp 12195 89
imp 4980 4899
imp 12196 12197
spec 12038 0 2293
spec 12198 51 12199
spec 360 240 2293
mp 12192 12200 12201
mp 12188 12202 2293
mp 401 2293 12203
imp 5101 89
* 409 240
s 12206
= 1087 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 1085
= 658 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
= 1961 2132
imp 12221 89
all 12222
imp 12223 89
= 3775 2341
imp 12225 89
all 12226
imp 12227 89
* 1962 658
s 12229
= 7 12230
imp 12231 89
all 12232
imp 12233 89
* 1 12230
+ 12235 5
= 665 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12234 12241
imp 12242 89
= 7 1964
imp 12244 89
all 12245
imp 12246 89
+ 1969 5
= 240 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
imp 12243 12255
imp 12228 12256
* 1 762
imp 771 5073
imp 4315 12259
all 12260
spec 12261 6 2293
spec 12257 12258 12262
imp 3485 3783
spec 175 6 2293
spec 12264 665 12265
mp 1165 12266 2293
mp 12224 12263 12267
= 737 795
imp 12269 89
all 12270
imp 12271 89
* 261 658
s 12273
= 7 12274
imp 12275 89
all 12276
imp 12277 89
* 1 12274
+ 12279 5
= 665 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 12278 12285
imp 12286 89
= 1237 12230
imp 12288 89
all 12289
imp 12290 89
+ 12235 1235
= 665 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
imp 12287 12299
imp 12272 12300
* 409 665
s 12302
= 1603 12303
imp 12304 89
all 12305
imp 12306 89
* 1 12303
+ 12308 1601
= 762 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12307 12314
imp 12315 89
imp 771 12316
imp 2111 12317
all 12318
spec 12319 5 2293
spec 12301 1 12320
mp 1165 12321 2293
all 12261
imp 4364 805
all 12324
all 12325
= 737 2341
imp 12327 89
all 12328
imp 12329 89
imp 348 12287
imp 12330 12331
imp 12326 12332
s 2112
= 169 12334
imp 12335 89
all 12336
imp 12337 89
* 168 795
s 12339
= 7 12340
imp 12341 89
all 12342
imp 12343 89
* 1 12340
+ 12345 5
= 1234 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12344 12351
imp 12352 89
imp 12353 771
imp 12338 12354
all 12355
all 12356
imp 5073 771
imp 4315 12358
imp 12357 12359
all 12360
* 168 1234
s 12362
= 7 12363
imp 12364 89
all 12365
imp 12366 89
* 1 12363
+ 12368 5
= 1600 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 12367 12374
imp 12375 89
imp 12376 804
imp 657 12377
all 12378
all 12379
imp 674 804
imp 812 12381
imp 12380 12382
all 12383
all 12384
* 168 1600
s 12386
= 7 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 5
= 2112 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
= 1234 667
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 664 12405
imp 12406 89
imp 12400 12407
imp 657 12408
all 12409
all 12410
= 762 715
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 713 12416
imp 12417 89
imp 12418 12353
imp 812 12419
imp 12411 12420
all 12421
all 12422
all 12423
* 168 2112
s 12425
= 7 12426
imp 12427 89
all 12428
imp 12429 89
* 1 12426
+ 12431 5
= 2321 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12430 12437
imp 12438 89
imp 12439 674
imp 657 12440
all 12441
all 12442
imp 819 12376
imp 812 12444
imp 12443 12445
all 12446
all 12447
all 12448
all 12449
= 1909 797
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 794 12455
imp 12456 89
imp 12457 674
imp 657 12458
all 12459
all 12460
= 2112 667
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 664 12466
imp 12467 89
imp 819 12468
imp 812 12469
imp 12461 12470
all 12471
all 12472
all 12473
all 12474
all 12475
spec 828 240 2293
spec 12476 127 12477
spec 12450 112 12478
spec 12424 17 12479
spec 12385 1281 12480
spec 12361 5 12481
spec 12333 1 12482
mp 12323 12483 2293
mp 2984 12484 2293
mp 307 12485 2293
mp 5073 12322 12486
mp 12220 12268 12487
intro 12488
= 25 762
imp 12490 89
all 12491
imp 12492 89
imp 4671 89
imp 12494 3485
imp 121 12495
spec 210 5 2293
spec 12496 665 12497
spec 9025 665 9026
mp 2984 12499 2293
mp 12493 12498 12500
mp 12205 12501 2293
mp 1165 12489 12502
mp 1099 2293 12503
intro 12504
* 17 1234
s 12506
+ 12507 1
s 6
* 12509 127
s 12510
= 12508 12511
imp 12512 89
all 12513
imp 12514 89
* 1 12511
+ 12516 12506
= 240 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
subst 1509 5 665 2293 3712
* 4368 127
s 12526
= 1237 12527
imp 12528 89
all 12529
imp 12530 89
* 1 12527
+ 12532 1235
= 240 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12531 12538
imp 12539 89
* 2132 112
s 12541
= 7 12542
imp 12543 89
all 12544
imp 12545 89
* 1 12542
+ 12547 5
= 127 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12546 12553
imp 12554 89
= 2959 12542
imp 12556 89
all 12557
imp 12558 89
+ 12547 665
= 127 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
+ 2132 1
* 2341 127
s 12569
= 12568 12570
imp 12571 89
all 12572
imp 12573 89
* 1 12570
+ 12575 762
= 240 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12574 12581
imp 12582 89
= 7 12570
imp 12584 89
all 12585
imp 12586 89
+ 12575 5
= 240 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12587 12593
imp 12594 89
= 665 1
imp 12595 12596
imp 12583 12597
* 2501 240
s 12599
= 169 12600
imp 12601 89
all 12602
imp 12603 89
* 1 12600
+ 12605 17
= 658 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12604 12611
imp 12612 89
= 7 12600
imp 12614 89
all 12615
imp 12616 89
+ 12605 5
= 658 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12617 12623
imp 12624 89
imp 12625 104
imp 12613 12626
all 12627
= 169 12274
imp 12629 89
all 12630
imp 12631 89
+ 12279 17
= 665 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12287 104
imp 12640 12641
all 12642
all 12643
= 762 329
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 327 12649
imp 12650 89
= 762 341
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 340 12656
imp 12657 89
imp 12658 104
imp 12651 12659
all 12660
all 12661
all 12662
spec 354 112 2293
spec 12663 17 12664
spec 12644 665 12665
spec 12628 658 12666
spec 12598 1 12667
* 2132 240
s 12669
= 2959 12670
imp 12671 89
all 12672
imp 12673 89
* 1 12670
+ 12675 665
= 658 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12674 12681
imp 12682 89
= 12568 2132
imp 12684 89
all 12685
imp 12686 89
= 5321 2341
imp 12688 89
all 12689
imp 12690 89
* 2341 658
s 12692
= 7 12693
imp 12694 89
all 12695
imp 12696 89
* 1 12693
+ 12698 5
= 665 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12697 12704
imp 12705 89
imp 12706 12595
imp 12691 12707
spec 12261 665 2293
spec 12708 658 12709
spec 92 1281 2293
mp 12687 12710 12711
mp 12683 12712 2293
mp 12567 12668 12713
= 169 586
imp 12715 89
all 12716
imp 12717 89
* 1 586
+ 12719 17
= 240 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12718 12725
imp 12726 89
subst 12727 5 665 2293 2293
mp 12555 12714 12728
subst 12540 658 1 12729 2293
subst 12524 665 5 12525 12730
mp 1099 2293 12731
intro 12732
mp 12205 12505 12733
intro 12734
dne 12735
intro 12736
intro 12737
gen 12738
gen 12739
mp 3859 2293 12740
mp 12023 12741 2293
intro 12742
mp 12026 12204 12743
intro 12744
mp 12029 12176 12745
intro 12746
mp 12174 12175 12747
intro 12748
intro 12749
mp 12039 2293 2293
intro 12751
intro 12752
mp 12041 2293 12753
intro 12754
dne 12755
mp 12039 12750 12756
intro 12757
mp 12023 2293 2293
intro 12759
intro 12760
mp 12041 2293 12761
intro 12762
dne 12763
mp 12023 12758 12764
intro 12765
mp 12042 12766 2293
mp 12140 2293 12767
intro 12768
gen 12769
mp 12044 2293 12770
intro 12771
dne 12772
mp 12113 2293 12773
intro 12774
gen 12775
mp 12047 12086 12776
intro 12777
dne 12778
intro 12779
mp 850 2293 6213
intro 12781
dne 12782
mp 751 12780 12783
intro 12784
mp 848 2293 2293
intro 12786
intro 12787
mp 850 2293 12788
intro 12789
dne 12790
mp 848 12785 12791
intro 12792
mp 851 2293 2293
intro 12794
intro 12795
mp 853 2293 12796
intro 12797
dne 12798
mp 851 12793 12799
intro 12800
mp 853 2293 11725
intro 12802
dne 12803
mp 401 12801 12804
intro 12805
mp 854 12806 2293
mp 12035 2293 12807
intro 12808
gen 12809
mp 856 2293 12810
intro 12811
dne 12812
mp 12008 2293 12813
intro 12814
gen 12815
mp 859 2293 12816
intro 12817
dne 12818
intro 12819
gen 12820
gen 12821
gen 12822
mp 903 11981 12823
intro 12824
* 261 665
s 12826
= 7 12827
imp 12828 89
all 12829
imp 12830 89
* 1 12827
+ 12832 5
= 762 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12831 12838
imp 12839 89
imp 12840 89
all 12841
imp 804 89
all 12843
imp 12844 89
= 1234 300
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 298 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
all 12855
spec 383 658 2293
spec 12856 240 12857
spec 12845 5 12858
= 169 12827
imp 12860 89
all 12861
imp 12862 89
+ 12832 17
= 762 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
* 238 762
s 12872
= 7 12873
imp 12874 89
all 12875
imp 12876 89
* 1 12873
+ 12878 5
= 795 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12877 12884
imp 12885 89
* 238 658
s 12887
= 169 12888
imp 12889 89
all 12890
imp 12891 89
* 1 12888
+ 12893 17
= 665 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12892 12899
imp 12900 89
= 7 12888
imp 12902 89
all 12903
imp 12904 89
+ 12893 5
= 665 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12905 12911
imp 12912 89
imp 12913 104
imp 12901 12914
* 241 665
s 12916
= 169 12917
imp 12918 89
all 12919
imp 12920 89
* 1 12917
+ 12922 17
= 762 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
= 7 12917
imp 12931 89
all 12932
imp 12933 89
+ 12922 5
= 762 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 12934 12940
imp 12941 89
imp 12942 104
imp 12930 12943
all 12944
spec 5447 17 5468
spec 12945 1 12946
spec 12915 5 12947
imp 12886 12913
imp 3019 12949
imp 755 12354
all 12951
spec 12952 17 2293
spec 12950 1 12953
mp 2925 12954 2293
mp 12840 12955 2293
mp 5008 12948 12956
mp 4996 12957 2293
subst 12886 1 5 12958 2293
mp 12871 2293 12959
intro 12960
gen 12961
mp 12842 12859 12962
intro 12963
dne 12964
intro 12965
intro 12966
intro 12967
gen 12968
gen 12969
gen 12970
gen 12971
gen 12972
gen 12973
gen 12974
mp 829 12825 12975
intro 12976
imp 529 488
imp 449 12978
all 12979
+ 240 17
+ 12981 1
= 12982 5
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
imp 12989 89
imp 449 12990
imp 12991 89
imp 12992 89
all 12993
+ 658 112
+ 12995 1
= 12996 5
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 491 13001
imp 13002 89
imp 13003 89
imp 449 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
spec 501 113 2293
spec 13009 5 13010
imp 804 307
imp 996 13012
all 13013
all 13014
imp 13015 89
imp 1066 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 771 722
imp 755 13025
all 13026
all 13027
imp 13028 89
all 13029
imp 2947 488
imp 449 13031
all 13032
imp 804 722
imp 996 13034
all 13035
all 13036
imp 13037 89
all 13038
imp 13039 89
imp 3524 13040
imp 13033 13041
imp 449 13042
imp 12353 722
imp 657 13044
all 13045
all 13046
imp 13047 89
all 13048
imp 13049 89
imp 7468 13050
imp 491 13051
imp 449 13052
all 13053
= 1600 667
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 664 13059
imp 13060 89
imp 13061 722
imp 657 13062
all 13063
all 13064
imp 13065 89
all 13066
imp 13067 89
imp 11533 13068
imp 491 13069
imp 449 13070
all 13071
all 13072
spec 735 127 2293
spec 13073 112 13074
spec 13054 17 13075
spec 13043 1 13076
mp 449 13077 2293
mp 12980 13078 2293
= 1329 12981
imp 13080 89
all 13081
imp 13082 89
= 1592 12995
imp 13084 89
all 13085
imp 13086 89
imp 13000 3524
imp 13087 13088
imp 108 7468
imp 4796 13090
all 13091
spec 125 127 2293
spec 13092 10910 13093
spec 13089 1 13094
= 10910 10910
spec 13081 5 2293
refl 10910
law 13098
mp 13096 13097 13099
intro 13100
mp 13083 13095 13101
mp 12986 13102 2293
mp 2918 13079 13103
imp 12353 307
imp 1165 13105
all 13106
all 13107
imp 13108 89
imp 6402 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
s 9053
= 239 13118
imp 13119 89
all 13120
imp 13121 89
* 1 13118
+ 13123 127
= 5 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 13122 13129
imp 13130 89
= 127 5066
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 5064 13136
imp 13137 89
= 112 5066
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 5064 13143
imp 13144 89
imp 13138 13145
imp 996 13146
all 13147
all 13148
imp 13149 89
imp 13131 13150
imp 13151 89
imp 13152 89
all 13153
imp 2947 577
imp 449 13155
all 13156
= 8 658
imp 13158 89
all 13159
imp 13160 89
imp 13161 643
imp 449 13162
all 13163
* 861 127
s 13165
= 169 13166
imp 13167 89
all 13168
imp 13169 89
* 1 13166
+ 13171 17
= 5 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13170 13177
imp 13178 89
= 240 667
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 664 13184
imp 13185 89
imp 13186 681
imp 1165 13187
all 13188
all 13189
imp 13190 89
imp 13179 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 484 13196
imp 13164 13197
imp 639 13198
imp 484 533
imp 449 13200
all 13201
= 5 4989
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 4987 13207
imp 13208 89
= 658 764
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 761 13214
imp 13215 89
= 112 764
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 761 13221
imp 13222 89
imp 13216 13223
imp 657 13224
all 13225
all 13226
imp 13227 89
imp 13209 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 529 13233
imp 13202 13234
imp 525 13235
all 13236
spec 697 1 2293
spec 696 5 13238
spec 13237 112 13239
spec 13199 17 13240
mp 445 13241 2293
mp 13157 13242 2293
= 12996 17
imp 13244 89
all 13245
imp 13246 89
= 113 12995
imp 13248 89
all 13249
imp 13250 89
+ 665 127
= 128 13252
imp 13253 89
all 13254
imp 13255 89
+ 13252 1
= 13257 5
imp 13258 89
all 13259
imp 13260 89
imp 13261 707
imp 13256 13262
spec 4644 12981 4645
spec 13263 5 13264
+ 17 240
= 13266 12981
spec 13249 240 2293
spec 10863 240 10864
mp 13267 13268 13269
intro 13270
mp 13251 13265 13271
mp 13247 13272 2293
mp 117 13243 13273
= 2948 1283
imp 13275 89
all 13276
imp 13277 89
+ 1288 658
= 17 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
imp 12376 307
imp 1277 13287
all 13288
all 13289
imp 13290 89
imp 13286 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
spec 13297 1 2293
imp 804 13145
imp 996 13301
all 13302
all 13303
imp 13304 89
imp 13131 13305
imp 13306 89
spec 13112 17 2293
mp 13131 2293 2293
= 240 12280
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 12278 13314
imp 13315 89
= 127 12280
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 12278 13321
imp 13322 89
imp 13316 13323
imp 5094 13324
= 240 764
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 761 13330
imp 13331 89
imp 13216 13332
imp 1277 13333
all 13334
spec 13335 5 2293
spec 13325 1 13336
mp 996 13337 2293
* 261 795
s 13339
= 7 13340
imp 13341 89
all 13342
imp 13343 89
* 1 13340
+ 13345 5
= 1234 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13344 13351
imp 13352 89
imp 13353 13316
imp 5094 13354
imp 12376 13216
imp 1277 13356
all 13357
spec 13358 5 2293
spec 13355 1 13359
mp 996 13360 2293
mp 804 13361 2293
mp 13138 13338 13362
intro 13363
intro 13364
gen 13365
gen 13366
mp 13304 13309 13367
intro 13368
mp 13307 13308 13369
intro 13370
mp 13114 13300 13371
intro 13372
intro 13373
mp 13149 2293 2293
intro 13375
intro 13376
mp 13151 2293 13377
intro 13378
dne 13379
mp 13149 13374 13380
intro 13381
intro 13309
intro 13383
mp 13151 2293 13384
intro 13385
dne 13386
mp 13131 13382 13387
intro 13388
mp 13152 13389 2293
mp 13299 2293 13390
intro 13391
gen 13392
mp 13154 13274 13393
intro 13394
dne 13395
mp 13117 2293 13396
intro 13397
gen 13398
mp 13030 13104 13399
intro 13400
dne 13401
intro 13402
mp 12986 2293 2293
intro 13404
intro 13405
mp 12988 2293 13406
intro 13407
dne 13408
mp 12986 13403 13409
intro 13410
mp 12980 2293 2293
intro 13412
intro 13413
mp 12988 2293 13414
intro 13415
dne 13416
mp 12980 13411 13417
intro 13418
mp 12989 2293 2293
intro 13420
intro 13421
mp 12991 2293 13422
intro 13423
dne 13424
mp 12989 13419 13425
intro 13426
mp 449 2293 2293
intro 13428
intro 13429
mp 12991 2293 13430
intro 13431
dne 13432
mp 449 13427 13433
intro 13434
mp 12992 13435 2293
mp 13024 2293 13436
intro 13437
gen 13438
mp 12994 13011 13439
intro 13440
dne 13441
gen 13442
gen 13443
gen 13444
gen 13445
mp 788 12977 13446
intro 13447
= 169 127
imp 13449 89
all 13450
imp 13451 89
imp 771 13145
imp 13452 13453
all 13454
all 13455
imp 13456 89
all 13457
imp 13458 89
imp 484 13459
all 13460
spec 13460 5 2293
mp 4166 13462 4222
intro 13463
= 169 238
imp 13465 89
all 13466
imp 13467 89
imp 13468 13453
all 13469
all 13470
imp 13471 89
all 13472
imp 13473 89
imp 584 13474
imp 13460 13475
all 13476
= 2 17
imp 13478 89
all 13479
imp 13480 89
imp 405 723
all 13482
all 13483
imp 13484 89
all 13485
imp 13486 89
imp 13481 13487
ind 13460
= 0 300
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 298 13494
imp 13495 89
imp 5073 13496
imp 405 13497
all 13498
all 13499
spec 13485 0 2293
= 169 17
imp 13502 89
all 13503
imp 13504 89
spec 181 5 2293
= 737 0
imp 13507 89
all 13508
imp 13509 89
imp 97 3485
imp 13510 13511
spec 4049 0 4051
spec 13512 5 13513
mp 405 13514 2293
spec 97 5 2293
mp 13481 13515 13516
mp 13505 13506 13517
intro 13518
dne 13519
intro 13520
intro 13521
gen 13522
gen 13523
mp 13500 13501 13524
intro 13525
intro 13526
mp 13488 13489 13527
mp 484 2293 2293
= 169 241
imp 13530 89
all 13531
imp 13532 89
imp 804 681
imp 13533 13534
all 13535
all 13536
imp 13537 89
all 13538
imp 13539 89
imp 12287 89
all 13541
imp 771 89
all 13543
imp 13544 89
= 795 300
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 298 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
all 13555
spec 383 240 2293
spec 13556 127 13557
spec 13545 5 13558
imp 12353 13223
imp 865 13560
all 13561
all 13562
imp 13563 89
all 13564
imp 13565 89
= 5 6101
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 6100 13571
imp 13572 89
imp 13332 13223
imp 755 13574
all 13575
all 13576
imp 13577 89
imp 13573 13578
imp 13579 89
imp 13580 89
all 13581
imp 2947 1849
imp 449 13583
all 13584
= 169 6110
imp 13586 89
all 13587
imp 13588 89
+ 6115 17
= 5 13590
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 13589 13595
imp 13596 89
= 658 797
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 794 13602
imp 13603 89
= 112 797
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 794 13609
imp 13610 89
imp 13604 13611
imp 996 13612
all 13613
all 13614
imp 13615 89
imp 13597 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 2947 13621
imp 13585 13622
imp 2040 13623
imp 484 2092
imp 449 13625
all 13626
= 5 12864
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 12863 13632
imp 13633 89
= 665 12346
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 12344 13639
imp 13640 89
= 112 12346
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 12344 13646
imp 13647 89
imp 13641 13648
imp 657 13649
all 13650
all 13651
imp 13652 89
imp 13634 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13161 13658
imp 13627 13659
imp 4268 13660
all 13661
= 762 667
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 664 13667
imp 13668 89
imp 13669 681
imp 657 13670
all 13671
all 13672
imp 13673 89
imp 653 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 484 13679
imp 646 13680
imp 639 13681
all 13682
all 13683
spec 697 5 2293
spec 13684 112 13685
spec 13662 17 13686
spec 13624 1 13687
mp 525 13688 2293
= 8 665
imp 13690 89
all 13691
imp 13692 89
imp 13693 1849
imp 449 13694
spec 13695 1 2293
mp 449 13696 2293
= 128 658
imp 13698 89
all 13699
imp 13700 89
= 25 240
imp 13702 89
all 13703
imp 13704 89
imp 2918 108
imp 13705 13706
spec 125 1 2293
spec 124 112 13708
spec 13707 240 13709
mp 529 13710 2293
mp 13701 13711 2293
mp 13161 13697 13712
intro 13713
intro 13714
gen 13715
mp 536 13689 13716
= 2100 127
imp 13718 89
all 13719
imp 13720 89
imp 11533 108
imp 12493 13722
spec 124 658 13708
spec 13723 112 13724
* 238 665
s 13726
= 7 13727
imp 13728 89
all 13729
imp 13730 89
* 1 13727
+ 13732 5
= 762 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13731 13738
imp 13739 89
= 8 762
imp 13741 89
all 13742
imp 13743 89
imp 13740 13744
= 8 795
imp 13746 89
all 13747
imp 13748 89
imp 804 13749
all 13750
= 8 1234
imp 13752 89
all 13753
imp 13754 89
imp 12852 13755
all 13756
all 13757
spec 702 658 2293
spec 13758 240 13759
spec 13751 17 13760
spec 13745 1 13761
mp 12287 13762 2293
mp 13693 13725 13763
mp 13721 13764 2293
mp 529 13717 13765
imp 12376 13611
imp 1908 13767
all 13768
all 13769
imp 13770 89
all 13771
imp 13772 89
spec 13771 1 2293
= 5 240
imp 13775 89
= 658 5436
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 5435 13781
imp 13782 89
= 127 5436
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 5435 13788
imp 13789 89
imp 13783 13790
imp 5160 13791
= 240 12346
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 12344 13797
imp 13798 89
imp 13641 13799
imp 1165 13800
all 13801
spec 13802 5 2293
spec 13792 1 13803
mp 755 13804 2293
* 261 1234
s 13806
= 7 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 5
= 1600 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
imp 13820 13783
imp 5160 13821
imp 12400 13641
imp 1165 13823
all 13824
spec 13825 5 2293
spec 13822 1 13826
mp 755 13827 2293
mp 12353 13828 2293
mp 13332 13805 13829
intro 13830
spec 12496 240 12497
spec 9025 240 9026
mp 865 13833 2293
mp 3046 13832 13834
mp 13776 13835 2293
mp 755 13831 13836
mp 13223 2293 13837
intro 13838
* 6 762
s 13840
= 169 13841
imp 13842 89
all 13843
imp 13844 89
* 1 13841
+ 13846 17
= 127 13847
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 13845 13852
imp 13853 89
subst 1509 5 240 2293 3712
* 861 795
s 13856
= 7 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 5
= 1234 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
* 1281 762
s 13871
= 7 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 5
= 127 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
= 239 13857
imp 13886 89
all 13887
imp 13888 89
+ 13862 127
= 1234 13890
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13889 13895
imp 13896 89
* 1281 1234
s 13898
= 2212 13899
imp 13900 89
all 13901
imp 13902 89
* 1 13899
+ 13904 240
= 1600 13905
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 13903 13910
imp 13911 89
= 7 13899
imp 13913 89
all 13914
imp 13915 89
+ 13904 5
= 1600 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13916 13922
imp 13923 89
imp 13924 6499
imp 13912 13925
* 2132 1600
s 13927
= 169 13928
imp 13929 89
all 13930
imp 13931 89
* 1 13928
+ 13933 17
= 2112 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13932 13939
imp 13940 89
= 7 13928
imp 13942 89
all 13943
imp 13944 89
+ 13933 5
= 2112 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
imp 13953 104
imp 13941 13954
all 13955
* 261 2112
s 13957
= 169 13958
imp 13959 89
all 13960
imp 13961 89
* 1 13958
+ 13963 17
= 2321 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13962 13969
imp 13970 89
= 7 13958
imp 13972 89
all 13973
imp 13974 89
+ 13963 5
= 2321 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
imp 13983 104
imp 13971 13984
all 13985
all 13986
= 1909 329
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 327 13992
imp 13993 89
= 1909 341
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 340 13999
imp 14000 89
imp 14001 104
imp 13994 14002
all 14003
all 14004
all 14005
spec 354 795 2293
spec 14006 762 14007
spec 13987 240 14008
spec 13956 112 14009
spec 13926 1 14010
mp 13897 14011 2293
mp 13870 14012 2293
subst 13885 112 1 14013 2293
intro 14014
* 6 1234
s 14016
= 169 14017
imp 14018 89
all 14019
imp 14020 89
* 1 14017
+ 14022 17
= 1600 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14021 14028
imp 14029 89
refl 240
law 14031
subst 2093 240 5 13855 14032
subst 14030 5 240 14033 2293
mp 13870 14015 14034
subst 13854 240 5 13855 14035
mp 13223 2293 14036
intro 14037
mp 13776 13839 14038
intro 14039
dne 14040
intro 14041
intro 14042
gen 14043
gen 14044
mp 13563 13774 14045
intro 14046
intro 14047
mp 13577 2293 2293
intro 14049
intro 14050
mp 13579 2293 14051
intro 14052
dne 14053
mp 13577 14048 14054
intro 14055
mp 13573 2293 2293
intro 14057
intro 14058
mp 13579 2293 14059
intro 14060
dne 14061
mp 13573 14056 14062
intro 14063
mp 13580 14064 2293
mp 13773 2293 14065
intro 14066
gen 14067
mp 13582 13766 14068
intro 14069
dne 14070
mp 13566 2293 14071
intro 14072
gen 14073
mp 13542 13559 14074
intro 14075
dne 14076
mp 13540 2293 14077
intro 14078
gen 14079
mp 13458 13529 14080
intro 14081
dne 14082
intro 14083
= 25 168
imp 14085 89
all 14086
imp 14087 89
imp 186 108
imp 14088 14089
spec 124 193 13708
spec 14090 17 14091
spec 102 1 2293
mp 102 14092 14093
mp 584 14094 2293
mp 484 14084 14095
intro 14096
intro 14097
gen 14098
mp 13477 13528 14099
mp 13461 13464 14100
intro 14101
intro 14102
intro 14103
gen 14104
gen 14105
gen 14106
gen 14107
mp 736 13448 14108
intro 14109
mp 304 2293 2293
intro 14111
intro 14112
mp 306 2293 14113
intro 14114
dne 14115
+ 5 299
= 14117 127
spec 13703 299 2293
* 5 323
+ 17 14120
= 14121 1
refl 127
law 14123
subst 1850 127 300 2293 14124
spec 4089 299 4090
subst 14122 300 127 14125 14126
mp 14118 14119 14127
intro 14128
mp 13705 2293 14129
intro 14130
gen 14131
mp 303 14116 14132
intro 14133
dne 14134
intro 14135
gen 14136
gen 14137
gen 14138
gen 14139
mp 703 14110 14140
intro 14141
* 6 240
s 14143
* 14144 1
* 5166 17
s 14146
= 14145 14147
imp 14148 89
all 14149
imp 14150 89
imp 3397 14151
all 14152
imp 14153 89
all 14154
imp 204 533
imp 449 14156
all 14157
* 6 658
s 14159
* 14160 1
* 12274 17
s 14162
= 14161 14163
imp 14164 89
all 14165
imp 14166 89
imp 584 14167
all 14168
imp 14169 89
all 14170
imp 14171 89
imp 14158 14172
imp 525 14173
spec 601 17 2293
spec 14174 5 14175
mp 639 14176 2293
mp 646 14177 2293
= 737 5166
imp 14179 89
all 14180
imp 14181 89
+ 5171 112
= 5 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14182 14188
imp 14189 89
imp 771 13223
imp 755 14191
all 14192
all 14193
imp 14194 89
imp 14190 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
* 323 5
s 14201
* 322 240
+ 14203 17
* 14202 14204
+ 240 14205
= 14206 329
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 327 14211
imp 14212 89
* 6110 112
s 14214
* 6109 665
+ 14216 127
* 14215 14217
+ 665 14218
= 14219 667
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 664 14224
imp 14225 89
imp 674 14226
imp 657 14227
all 14228
all 14229
imp 14230 89
imp 14213 14231
imp 14232 89
s 308
* 293 127
+ 14235 5
* 14234 14236
+ 127 14237
spec 14198 14238 2293
= 25 322
imp 14240 89
all 14241
imp 14242 89
imp 121 9024
spec 175 5 2293
spec 14244 293 14245
= 128 322
imp 14247 89
all 14248
imp 14249 89
imp 2918 121
imp 7557 14251
imp 108 707
imp 1314 14253
all 14254
spec 125 5 2293
spec 14255 112 14256
spec 14252 293 14257
mp 7385 14258 2293
+ 4145 1
= 14260 322
imp 14261 89
all 14262
imp 14263 89
= 128 4145
imp 14265 89
all 14266
imp 14267 89
* 51 240
= 1329 14269
imp 14270 89
all 14271
imp 14272 89
+ 14269 1
= 14274 5
imp 14275 89
all 14276
imp 14277 89
imp 14278 2918
imp 14273 14279
spec 6050 4065 6051
spec 14280 293 14281
= 112 4065
imp 6499 2918
spec 110 112 2293
spec 14284 4065 14285
= 1 4145
spec 56 112 2293
refl 4065
law 14289
subst 14287 4065 112 14288 14290
mp 14283 14286 14291
mp 14268 14282 14292
= 356 261
imp 14294 89
all 14295
imp 14296 89
= 356 238
imp 14298 89
all 14299
imp 14300 89
= 14274 246
imp 14302 89
all 14303
imp 14304 89
imp 2918 14305
imp 14301 14306
= 356 241
imp 14308 89
all 14309
imp 14310 89
+ 4054 1
= 14312 1016
imp 14313 89
all 14314
imp 14315 89
imp 108 14316
imp 14311 14317
all 14318
= 14312 148
imp 14320 89
all 14321
imp 14322 89
imp 108 14323
imp 639 14324
all 14325
all 14326
spec 157 51 2293
spec 14327 168 14328
spec 14319 112 14329
spec 14307 112 14330
spec 360 17 2293
mp 14297 14331 14332
mp 4842 14333 4844
mp 14264 14293 14334
mp 14250 14259 14335
mp 14243 14246 14336
mp 327 2293 14337
* 1 14236
+ 14339 127
* 14340 294
+ 14341 5
= 14238 14342
spec 14208 14340 2293
s 616
* 14345 14204
+ 240 14346
* 1 14204
+ 14348 240
* 14349 323
+ 14350 17
= 14347 14351
* 5166 1
s 14353
* 5165 658
+ 14355 5
* 14354 14356
+ 658 14357
* 1 14356
+ 14359 658
* 14360 5166
+ 14361 5
= 14358 14362
all 14363
* 6110 1
s 14365
* 6109 17
+ 14367 5
* 14366 14368
+ 17 14369
* 1 14368
+ 14371 17
* 14372 6110
+ 14373 5
= 14370 14374
all 14375
all 14376
spec 614 293 2293
spec 14377 127 14378
spec 14364 5 14379
spec 14352 1 14380
mp 14343 14344 14381
intro 14382
mp 14210 14338 14383
intro 14384
mp 14213 2293 14385
* 660 1
= 14387 14218
imp 14388 89
all 14389
imp 14390 89
* 12827 1
= 14392 5
imp 14393 89
all 14394
imp 14395 89
+ 762 5
= 14397 12864
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 12863 14402
imp 14403 89
imp 14396 14404
imp 12871 14405
+ 14355 112
* 14147 14407
= 169 12873
imp 14409 89
all 14410
imp 14411 89
+ 12878 17
= 795 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14412 14418
imp 14419 89
* 12873 1
= 14421 5
imp 14422 89
all 14423
imp 14424 89
+ 795 5
= 14426 14413
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14412 14431
imp 14432 89
imp 14425 14433
imp 14420 14434
all 14435
= 169 13340
imp 14437 89
all 14438
imp 14439 89
+ 13345 17
= 1234 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14440 14446
imp 14447 89
* 13340 1
= 14449 5
imp 14450 89
all 14451
imp 14452 89
+ 1234 5
= 14454 14441
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 14440 14459
imp 14460 89
imp 14453 14461
imp 14448 14462
all 14463
all 14464
= 1600 329
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 327 14470
imp 14471 89
+ 1600 5
= 14473 329
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 327 14478
imp 14479 89
imp 620 14480
imp 14472 14481
all 14482
all 14483
all 14484
spec 634 658 2293
spec 14485 240 14486
spec 14465 5 14487
spec 14436 1 14488
spec 14406 14408 14489
mp 674 14490 2293
= 14387 14215
imp 14492 89
all 14493
imp 14494 89
* 861 665
s 14496
* 14497 127
s 14498
= 14392 14499
imp 14500 89
all 14501
imp 14502 89
* 14499 5
= 14392 14504
imp 14505 89
all 14506
imp 14507 89
imp 14503 14508
= 14421 17
imp 14510 89
all 14511
imp 14512 89
= 14421 69
imp 14514 89
all 14515
imp 14516 89
imp 14513 14517
all 14518
spec 469 14144 2293
spec 14519 14147 14520
spec 14509 14407 14521
* 6 665
s 14523
* 14524 1
= 14525 14499
imp 14526 89
all 14527
imp 14528 89
imp 3369 14529
spec 14530 5 2293
mp 657 14531 2293
mp 14495 14522 14532
mp 14391 14491 14533
intro 14534
intro 14535
gen 14536
gen 14537
mp 14230 14386 14538
intro 14539
mp 14233 14239 14540
intro 14541
mp 14200 2293 14542
intro 14543
gen 14544
mp 14155 14178 14545
intro 14546
dne 14547
intro 14548
intro 14549
intro 14550
gen 14551
gen 14552
gen 14553
gen 14554
mp 698 14142 14555
intro 14556
mp 327 2293 2293
intro 14558
intro 14559
mp 335 2293 14560
intro 14561
dne 14562
mp 327 2293 14563
mp 333 2293 2293
intro 14565
intro 14566
mp 335 2293 14567
intro 14568
dne 14569
+ 658 17
= 14571 14183
imp 14572 89
all 14573
imp 14574 89
= 14353 17
imp 14576 89
all 14577
+ 665 112
+ 6115 127
= 14579 14580
imp 14581 89
all 14582
imp 14583 89
* 8 5166
+ 14585 112
= 14571 14586
spec 14582 8 2293
* 18 6110
+ 14589 127
= 10862 14590
* 5 5166
+ 14592 112
refl 658
law 14594
subst 2302 658 14593 2293 14595
* 17 6110
+ 14597 127
+ 14598 1
= 14599 14590
* 6110 5
= 1 14601
refl 14353
law 14603
subst 14602 14353 17 2293 14604
subst 1749 17 14353 14605 11284
+ 14598 14601
= 14607 1
* 1 10050
* 5 10050
+ 406 112
+ 14610 14611
+ 5 14612
+ 4230 14613
+ 14609 14614
+ 1 14615
= 1 14590
= 14590 1
+ 14610 406
+ 5 14619
+ 4230 14620
+ 14609 14621
+ 1 14622
+ 14623 112
* 240 658
* 5 14625
* 17 14625
+ 14627 11275
+ 17 14628
+ 922 14629
+ 14626 14630
+ 5 14631
+ 14632 127
= 14633 1
+ 14622 112
+ 1 14635
+ 14631 127
+ 5 14637
= 14638 8
= 14637 1
+ 14621 112
+ 14609 14641
+ 14630 127
+ 14626 14643
+ 14626 1
= 14644 14645
= 14643 1
+ 14620 112
+ 4230 14648
+ 14629 127
+ 922 14650
+ 922 1
= 14651 14652
= 14650 1
+ 14619 112
+ 5 14655
+ 14628 127
+ 17 14657
= 14658 25
+ 14628 1
+ 11275 1
+ 14627 14661
= 14660 14662
* 658 665
* 112 14664
+ 14665 5
+ 14666 1
+ 14665 8
= 14667 14668
all 14669
spec 23 14610 2293
spec 14670 406 14671
spec 14663 112 14672
refl 14656
law 14674
subst 14659 14655 14612 14673 14675
+ 14629 1
+ 17 14660
= 14677 14678
+ 112 8
= 159 14680
all 14681
spec 23 5 2293
spec 14682 14619 14683
spec 14679 112 14684
subst 14654 14656 14613 14676 14685
refl 14649
law 14687
subst 14653 14648 14613 14686 14688
+ 14630 1
+ 922 14677
= 14690 14691
+ 9560 5
+ 14693 1
+ 9560 8
= 14694 14695
all 14696
spec 23 4230 2293
spec 14697 14620 14698
spec 14692 112 14699
subst 14647 14649 14614 14689 14700
refl 14642
law 14702
subst 14646 14641 14614 14701 14703
+ 14631 1
+ 14626 14690
= 14705 14706
* 17 14664
+ 14708 5
+ 14709 1
+ 14708 8
= 14710 14711
all 14712
spec 23 14609 2293
spec 14713 14621 14714
spec 14707 112 14715
subst 14640 14642 14615 14704 14716
refl 14636
law 14718
subst 14639 14635 14615 14717 14719
+ 14632 1
+ 5 14705
= 14721 14722
spec 23 1 2293
spec 22 14622 14724
spec 14723 112 14725
subst 14634 14636 14616 14720 14726
= 14590 9302
= 14589 1
+ 10050 240
+ 51 14730
* 13 14731
+ 5 17
+ 14625 658
+ 51 14734
* 14733 14735
= 14736 1
+ 14609 4230
+ 1 14738
+ 14739 14620
+ 14626 922
+ 5 14741
+ 14742 14629
= 14743 1
+ 14738 14620
+ 1 14745
+ 14741 14629
+ 5 14747
= 14748 8
+ 14741 1
+ 14626 14652
= 14750 14751
spec 14713 4230 14714
spec 14752 14620 14753
refl 14746
law 14755
subst 14749 14745 14622 14754 14756
+ 14742 1
+ 5 14750
= 14758 14759
spec 22 14738 14724
spec 14760 14620 14761
subst 14744 14746 14623 14757 14762
* 1 14731
* 5 14731
+ 14764 14765
* 5 14735
* 17 14735
+ 14767 14768
= 14769 1
+ 14739 14765
+ 14742 14768
= 14772 14758
= 14768 1
* 5 51
* 5 14730
+ 14775 14776
* 17 51
* 17 14734
+ 14778 14779
= 14780 1
+ 5 14776
+ 17 14779
= 14783 25
+ 14625 1
* 17 14785
+ 14627 70
= 14786 14787
* 112 8
+ 148 458
= 14789 14790
all 14791
spec 74 5 2293
spec 14792 10050 14793
spec 14788 240 14794
refl 14782
law 14796
subst 14784 14776 14619 14795 14797
+ 1 14779
= 14780 14799
refl 14777
law 14801
subst 14800 14775 5 10610 14802
subst 14781 14782 14620 14798 14803
* 17 356
+ 14778 70
= 14805 14806
spec 14792 51 14793
spec 14807 14730 14808
subst 14774 14777 14620 14804 14809
refl 14771
law 14811
subst 14773 14765 14620 14810 14812
+ 1 14768
= 14769 14814
= 14767 1
* 1 14730
+ 52 14817
* 5 14734
+ 14775 14819
= 14820 1
+ 1 14817
+ 5 14819
= 14823 8
* 5 14785
+ 14626 59
= 14825 14826
spec 74 1 2293
spec 73 10050 14828
spec 14827 240 14829
refl 14822
law 14831
subst 14824 14817 14738 14830 14832
+ 1 14819
= 14820 14834
spec 53 1 2293
refl 14818
law 14837
subst 14835 52 1 14836 14838
subst 14821 14822 14739 14833 14839
* 5 356
+ 14775 59
= 14841 14842
spec 73 51 14828
spec 14843 14730 14844
subst 14816 14818 14739 14840 14845
refl 14766
law 14847
subst 14815 14764 14739 14846 14848
subst 14770 14771 14740 14813 14849
* 14733 1
+ 59 70
= 14851 14852
spec 80 1 2293
spec 79 5 14854
spec 14853 14731 14855
subst 14737 14766 14740 14850 14856
subst 14737 14740 14623 14763 14857
* 13 5166
* 14733 6110
= 14860 14851
= 6110 1
+ 14730 51
+ 14734 51
= 14864 1
+ 51 240
+ 10050 14866
+ 14625 356
+ 51 14785
= 14868 14869
+ 14664 8
+ 14664 1
+ 5 14872
= 14871 14873
all 14874
spec 34 10050 2293
spec 14875 51 14876
spec 14870 240 14877
+ 10050 10900
+ 658 51
+ 14625 14880
= 14881 14785
+ 1 658
= 1592 14883
spec 15 240 2293
spec 14884 51 14885
refl 14879
law 14887
subst 14882 10900 14866 14886 14888
+ 14734 1
+ 14625 1592
= 14890 14891
+ 14664 5
+ 14893 1
= 14894 14871
all 14895
spec 23 10050 2293
spec 14896 240 14897
spec 14892 51 14898
subst 14865 14879 14867 14889 14899
subst 14865 14867 14731 14878 14900
s 14730
= 1 14864
+ 14730 0
s 14904
+ 14734 0
s 14906
= 14907 193
add0 14730
law 14909
refl 14905
law 14911
subst 14908 14904 14730 14910 14912
addS 14730 0
law 14914
subst 14865 14905 14902 14913 14915
refl 14863
law 14917
subst 14903 14863 14902 14916 14918
= 6110 193
= 6109 1
* 9271 240
* 14866 658
= 14923 1
+ 240 10050
spec 14884 10050 14885
+ 14269 10050
* 51 658
+ 14928 14625
+ 1 14625
= 14929 14930
spec 56 240 2293
refl 14927
law 14933
subst 14931 14269 240 14932 14934
* 14866 1
+ 55 1268
= 14936 14937
spec 9295 127 9296
spec 14938 240 14939
subst 14924 14927 14925 14935 14940
subst 14924 14925 14730 14926 14941
= 6109 8696
= 241 1
= 1 10900
= 10900 1
= 10535 193
add0 127
law 14948
refl 9312
law 14950
subst 14947 9311 127 14949 14951
addS 127 0
law 14953
subst 14946 9312 238 14952 14954
refl 9306
law 14956
subst 14945 9306 238 14955 14957
subst 14944 9306 9271 10903 14958
refl 5165
law 14960
subst 14943 238 9271 14959 14961
subst 14921 14922 14730 14942 14962
refl 5166
law 14964
subst 14920 5165 14730 14963 14965
subst 14862 14902 14863 14919 14966
subst 14862 14863 14731 14901 14967
refl 14859
law 14969
subst 14861 5166 14731 14968 14970
= 14589 6115
spec 4089 1 4090
refl 14585
law 14974
subst 14972 8 13 14973 14975
subst 14729 14859 14732 14971 14976
subst 14729 14732 14623 14858 14977
refl 14586
law 14979
subst 14728 14585 14623 14978 14980
subst 14618 14624 14616 14727 14981
subst 14617 14586 14616 14982 14980
+ 14613 14739
+ 11275 127
+ 14627 14985
+ 17 14986
+ 14987 14742
= 14988 1
+ 4230 14612
+ 14609 14990
+ 1 14991
+ 5 14992
+ 922 14986
+ 14626 14994
+ 5 14995
+ 17 14996
= 14997 1
+ 5 14991
+ 1 14999
+ 17 14995
+ 5 15001
= 15002 8
= 15001 1
+ 5 14990
+ 14609 15005
+ 17 14994
+ 14626 15007
= 15008 14645
+ 17 14652
+ 922 25
= 15010 15011
+ 5 113
= 14680 15013
all 15014
spec 34 5 2293
spec 15015 4230 15016
spec 15012 14612 15017
refl 15006
law 15019
subst 15009 15005 14614 15018 15020
+ 17 14645
+ 14626 25
= 15022 15023
spec 15015 14609 15016
spec 15024 14990 15025
subst 15004 15006 14615 15021 15026
refl 15000
law 15028
subst 15003 14999 14615 15027 15029
spec 15015 1 15016
spec 32 14991 15031
subst 14998 15000 14616 15030 15032
+ 14612 14739
+ 5 15034
+ 14986 14742
+ 17 15036
= 15037 25
= 15036 1
+ 4230 14611
+ 14609 15040
+ 1 15041
+ 14610 15042
+ 922 14985
+ 14626 15044
+ 5 15045
+ 14627 15046
= 15047 1
+ 14610 15041
+ 1 15049
+ 14627 15045
+ 5 15051
= 15052 8
= 15051 1
+ 14610 15040
+ 14609 15055
+ 14627 15044
+ 14626 15057
= 15058 14645
+ 14627 14652
+ 14627 1
+ 922 15061
= 15060 15062
+ 14665 1
+ 5 15064
= 14668 15065
all 15066
spec 34 14610 2293
spec 15067 4230 15068
spec 15063 14611 15069
refl 15056
law 15071
subst 15059 15055 14990 15070 15072
+ 14627 14645
+ 14626 15061
= 15074 15075
spec 15067 14609 15068
spec 15076 15040 15077
subst 15054 15056 14991 15073 15078
refl 15050
law 15080
subst 15053 15049 14991 15079 15081
+ 14627 8
+ 5 15061
= 15083 15084
spec 15067 1 15068
spec 15085 15041 15086
subst 15048 15050 14992 15082 15087
+ 14611 14739
+ 14610 15089
+ 14985 14742
+ 14627 15091
= 15092 15061
= 15091 1
+ 4230 112
+ 14609 15095
+ 1 15096
+ 406 15097
+ 922 127
+ 14626 15099
+ 5 15100
+ 11275 15101
= 15102 1
+ 406 15096
+ 1 15104
+ 11275 15100
+ 5 15106
= 15107 8
= 15106 1
+ 406 15095
+ 14609 15110
+ 11275 15099
+ 14626 15112
= 15113 14645
+ 11275 14652
+ 922 14661
= 15115 15116
+ 11935 8
+ 11935 1
+ 5 15119
= 15118 15120
all 15121
spec 34 406 2293
spec 15122 4230 15123
spec 15117 112 15124
refl 15111
law 15126
subst 15114 15110 15040 15125 15127
+ 11275 14645
+ 14626 14661
= 15129 15130
spec 15122 14609 15123
spec 15131 15095 15132
subst 15109 15111 15041 15128 15133
refl 15105
law 15135
subst 15108 15104 15041 15134 15136
+ 11275 8
+ 5 14661
= 15138 15139
spec 15122 1 15123
spec 15140 15096 15141
subst 15103 15105 15042 15137 15142
+ 112 14739
+ 406 15144
+ 127 14742
+ 11275 15146
= 15147 14661
= 15146 1
+ 112 14738
+ 1 15150
+ 127 14741
+ 5 15152
= 15153 8
= 15152 1
+ 112 4230
+ 14609 15156
+ 127 922
+ 14626 15158
= 15159 14645
spec 9303 4230 9304
refl 15157
law 15162
subst 15160 15156 15095 15161 15163
+ 127 14645
+ 14626 128
= 15165 15166
+ 240 8
+ 5 1329
= 15168 15169
all 15170
spec 34 112 2293
spec 15171 14609 15172
spec 15167 4230 15173
subst 15155 15157 15096 15164 15174
refl 15151
law 15176
subst 15154 15150 15096 15175 15177
spec 15171 1 15172
spec 10894 14738 15179
subst 15149 15151 15097 15178 15180
refl 15145
law 15182
subst 15148 15144 15097 15181 15183
+ 14985 1
+ 11275 128
= 15185 15186
+ 11935 5
+ 15188 1
= 15189 15118
all 15190
spec 23 406 2293
spec 15191 112 15192
spec 15187 14739 15193
subst 15094 15145 15098 15184 15194
subst 15094 15098 15042 15143 15195
refl 15090
law 15197
subst 15093 15089 15042 15196 15198
+ 14986 1
+ 14627 15185
= 15200 15201
spec 14670 14611 14671
spec 15202 14739 15203
subst 15039 15090 15043 15199 15204
subst 15039 15043 14992 15088 15205
refl 15035
law 15207
subst 15038 15034 14992 15206 15208
+ 14987 1
+ 17 15200
= 15210 15211
spec 14682 14612 14683
spec 15212 14739 15213
subst 14989 15035 14993 15209 15214
subst 14989 14993 14616 15033 15215
+ 14613 14353
+ 14987 14601
= 15218 15210
= 14601 1
* 14731 1
* 14735 5
= 15222 1
* 14730 1
+ 55 15224
* 14734 5
+ 387 15226
= 15227 1
+ 1 15224
+ 5 15226
= 15230 8
= 15226 1
+ 10091 1268
* 14625 5
+ 15234 4167
= 15235 1
+ 14609 1268
+ 14626 4167
= 15238 14645
= 1643 8696
spec 66 240 2293
spec 15240 1 15241
refl 15237
law 15243
subst 15239 1268 4230 15242 15244
+ 1 4167
= 15235 15246
= 15234 1
* 127 4230
* 240 922
= 15250 1
* 4715 240
* 406 1
* 5 1268
= 15253 15254
spec 85 127 8795
spec 15255 240 15256
* 1413 240
* 8512 658
= 15259 8696
spec 4231 1 4232
refl 15258
law 15262
subst 15260 1413 4715 15261 15263
= 1 15259
spec 11863 1 11864
spec 10077 240 15266
subst 15265 15258 15249 15267 15263
subst 15251 15258 15252 15264 15268
subst 15251 15252 14609 15257 15269
* 240 4167
= 15271 1268
refl 10092
law 15273
subst 15272 1268 4230 15242 15274
* 14625 1
* 240 1643
= 15276 15277
spec 11863 240 11864
spec 15278 1 15279
subst 15248 10092 15249 15275 15280
subst 15248 15249 14609 15270 15281
refl 15233
law 15283
subst 15247 10091 14609 15282 15284
subst 15236 15237 14738 15245 15285
* 14734 1
+ 15276 1643
= 15287 15288
* 14893 1
* 14664 1
+ 15291 59
= 15290 15292
all 15293
spec 80 10050 2293
spec 15294 240 15295
spec 15289 1 15296
subst 15232 15233 14738 15286 15297
refl 15229
law 15299
subst 15231 15224 14738 15298 15300
+ 1 15226
= 15227 15302
refl 15225
law 15304
subst 15303 55 1 8405 15305
subst 15228 15229 14739 15301 15306
* 14735 1
+ 55 15287
= 15308 15309
spec 9295 14730 9296
spec 15310 1 15311
subst 15223 15225 14739 15307 15312
= 14601 64
subst 15314 5166 14731 14968 14604
subst 15220 15221 14739 15313 15315
refl 15217
law 15317
subst 15219 14353 14739 15316 15318
+ 1 14601
= 14607 15320
= 14598 1
= 14598 9302
= 14597 1
= 14597 70
refl 14592
law 15326
subst 15325 5166 14731 14968 15327
subst 15324 14765 14620 14810 15328
refl 14593
law 15330
subst 15323 14592 14620 15329 15331
subst 15322 14648 14613 14686 15332
+ 14593 14353
refl 15334
law 15335
subst 15321 14593 14613 15333 15336
subst 14608 15217 14984 15319 15337
subst 14608 14984 14616 15216 15338
subst 14608 14616 14586 14983 15339
subst 14600 14353 17 14606 15340
subst 14591 14593 658 14596 15341
mp 14587 14588 15342
intro 15343
mp 14584 2293 15344
intro 15345
gen 15346
mp 14578 2293 15347
intro 15348
dne 15349
mp 14575 2293 15350
intro 15351
gen 15352
mp 332 14570 15353
intro 15354
dne 15355
mp 625 14564 15356
intro 15357
intro 15358
intro 15359
gen 15360
gen 15361
gen 15362
gen 15363
gen 15364
mp 635 14557 15365
intro 15366
+ 10039 17
* 738 15368
+ 112 15369
= 15370 1
* 1 9118
* 1 9566
* 112 112
* 17 15374
* 1 15375
+ 17 9566
+ 5 15377
+ 15376 15378
+ 15373 15379
+ 15372 15380
+ 64 15381
* 5 15368
+ 15383 112
* 15384 238
+ 15385 17
= 1 15386
= 15386 1
+ 15376 15377
+ 15373 15389
+ 15372 15390
+ 64 15391
+ 15392 5
* 5 9123
* 127 127
* 112 15395
* 5 15396
+ 112 10046
+ 15397 15398
+ 10047 15399
+ 15394 15400
+ 8771 15401
+ 15402 17
= 15403 1
+ 15391 5
+ 64 15405
+ 15401 17
+ 8771 15407
+ 8771 1
= 15408 15409
= 15407 1
+ 15390 5
+ 15372 15412
+ 15400 17
+ 15394 15414
+ 15394 1
= 15415 15416
= 15414 1
+ 15389 5
+ 15373 15419
+ 15399 17
+ 10047 15421
+ 10047 1
= 15422 15423
= 15421 1
+ 15377 5
+ 15376 15426
+ 15398 17
+ 15397 15428
+ 15397 1
= 15429 15430
= 15428 1
+ 5 9566
+ 17 15433
+ 112 25
+ 17 113
= 15435 15436
spec 10895 5 10896
spec 15437 9566 15438
+ 9566 5
+ 17 15440
+ 10046 17
+ 112 15442
= 15443 113
+ 10046 1
+ 1 10046
= 15445 15446
spec 15 9566 2293
spec 15447 5 15448
refl 15441
law 15450
subst 15444 15440 15433 15449 15451
+ 15398 1
+ 112 15445
= 15453 15454
spec 10913 9566 10914
spec 15455 5 15456
subst 15432 15441 15434 15452 15457
subst 15432 15434 15378 15439 15458
refl 15427
law 15460
subst 15431 15426 15378 15459 15461
+ 15399 1
+ 15397 15453
= 15463 15464
* 240 240
* 127 15466
* 17 15467
+ 15468 5
+ 15469 1
+ 15468 8
= 15470 15471
all 15472
spec 23 15376 2293
spec 15473 15377 15474
spec 15465 5 15475
subst 15425 15427 15379 15462 15476
refl 15420
law 15478
subst 15424 15419 15379 15477 15479
+ 15400 1
+ 10047 15463
= 15481 15482
* 17 10050
+ 15484 5
+ 15485 1
+ 15484 8
= 15486 15487
all 15488
spec 23 15373 2293
spec 15489 15389 15490
spec 15483 5 15491
subst 15418 15420 15380 15480 15492
refl 15413
law 15494
subst 15417 15412 15380 15493 15495
+ 15401 1
+ 15394 15481
= 15497 15498
* 17 869
+ 15500 5
+ 15501 1
+ 15500 8
= 15502 15503
all 15504
spec 23 15372 2293
spec 15505 15390 15506
spec 15499 5 15507
subst 15411 15413 15381 15496 15508
refl 15406
law 15510
subst 15410 15405 15381 15509 15511
+ 15402 1
+ 8771 15497
= 15513 15514
+ 15440 1
+ 9566 8
= 15516 15517
all 15518
spec 23 64 2293
spec 15519 15391 15520
spec 15515 5 15521
subst 15404 15406 15382 15512 15522
= 15386 42
= 15385 1
+ 15373 17
+ 64 15526
* 15527 9269
+ 10047 112
+ 8771 15529
* 15530 9271
= 15531 1
+ 64 15372
+ 15533 15390
+ 8771 15394
+ 15535 1
+ 8771 15416
= 15536 15537
spec 15519 15372 15520
spec 15538 15390 15539
* 64 9269
* 15526 9269
+ 15541 15542
* 8771 9271
* 15529 9271
+ 15544 15545
= 15546 1
+ 15533 15542
+ 15535 15545
= 15549 15536
= 15545 1
+ 15373 15376
+ 15552 15377
+ 10047 15397
+ 15554 1
+ 10047 15430
= 15555 15556
spec 15489 15376 15490
spec 15557 15377 15558
* 15373 9269
* 17 9269
+ 15560 15561
* 10047 9271
* 112 9271
+ 15563 15564
= 15565 1
+ 15552 15561
+ 15554 15564
= 15568 15555
= 15564 1
+ 14778 9566
* 112 51
+ 15572 10046
= 15573 15446
spec 53 17 2293
refl 15571
law 15576
subst 15574 14778 17 15575 15577
* 112 356
+ 15572 458
= 15579 15580
* 127 8
+ 4159 1413
= 15582 15583
all 15584
spec 74 17 2293
spec 15585 51 15586
spec 15581 112 15587
subst 15570 15571 15377 15578 15588
refl 15567
law 15590
subst 15569 15561 15377 15589 15591
+ 1 15564
= 15565 15593
= 15563 1
* 15373 51
* 15373 112
+ 15596 15597
* 10047 51
* 10047 127
+ 15599 15600
= 15601 1
+ 15373 15597
+ 10047 15600
= 15604 15423
= 15600 1
* 9566 112
* 1 15607
* 10046 127
* 5 15609
= 15610 59
* 10046 1
* 112 1413
= 15612 15613
all 10785
spec 86 17 2293
spec 15615 112 15616
spec 15614 112 15617
refl 15608
law 15619
subst 15611 15607 15375 15618 15620
* 10047 1
* 5 15612
= 15622 15623
spec 85 9566 8795
spec 15624 112 15625
subst 15606 15608 15376 15621 15626
refl 15603
law 15628
subst 15605 15597 15376 15627 15629
+ 1 15600
= 15601 15631
spec 53 15373 2293
refl 15598
law 15634
subst 15632 15596 15373 15633 15635
subst 15602 15603 15552 15630 15636
* 10047 356
+ 15599 15622
= 15638 15639
* 15484 8
* 15484 5
* 15484 1
+ 15642 15643
= 15641 15644
all 15645
spec 74 15373 2293
spec 15646 51 15647
spec 15640 112 15648
subst 15595 15598 15552 15637 15649
refl 15562
law 15651
subst 15594 15560 15552 15650 15652
subst 15566 15567 15553 15592 15653
* 15529 1
+ 15622 458
= 15655 15656
* 15485 1
+ 15643 59
= 15658 15659
all 15660
spec 80 15373 2293
spec 15661 17 15662
spec 15657 9269 15663
subst 15551 15562 15553 15654 15664
subst 15551 15553 15390 15559 15665
refl 15548
law 15667
subst 15550 15542 15390 15666 15668
+ 1 15545
= 15546 15670
= 15544 1
* 64 51
* 64 112
+ 15673 15674
* 8771 51
* 8771 127
+ 15676 15677
= 15678 1
+ 64 15674
+ 8771 15677
= 15681 15409
* 8771 1
* 5 70
= 15683 15684
spec 85 5 8795
spec 15685 112 15686
refl 15680
law 15688
subst 15682 15674 15372 15687 15689
+ 1 15677
= 15678 15691
spec 53 64 2293
refl 15675
law 15694
subst 15692 15673 64 15693 15695
subst 15679 15680 15533 15690 15696
* 8771 356
+ 15676 15683
= 15698 15699
* 9566 8
* 9566 5
* 9566 1
+ 15702 15703
= 15701 15704
all 15705
spec 74 64 2293
spec 15706 51 15707
spec 15700 112 15708
subst 15672 15675 15533 15697 15709
refl 15543
law 15711
subst 15671 15541 15533 15710 15712
subst 15547 15548 15534 15669 15713
* 15530 1
+ 15683 15655
= 15715 15716
* 15440 1
+ 15703 59
= 15718 15719
all 15720
spec 80 64 2293
spec 15721 15526 15722
spec 15717 9269 15723
subst 15532 15543 15534 15714 15724
subst 15532 15534 15392 15540 15725
* 15527 261
* 15530 238
= 15728 15715
refl 15727
law 15730
subst 15729 261 9269 9325 15731
* 1 238
= 15385 15733
= 15384 1
+ 64 15373
+ 15736 17
+ 8771 10047
+ 15738 1
+ 8771 15423
= 15739 15740
spec 15519 15373 15520
spec 15741 17 15742
= 15384 10862
= 15383 1
* 1 15433
* 5 25
+ 8771 59
= 15747 15748
spec 73 5 14828
spec 15749 9566 15750
= 15383 59
= 15368 1
= 15368 42
spec 9130 17 9131
refl 604
law 15756
subst 15754 514 9566 15755 15757
subst 15753 15440 15433 15449 15758
refl 607
law 15760
subst 15752 604 15433 15759 15761
subst 15745 15746 15736 15751 15762
refl 608
law 15764
subst 15744 607 15736 15763 15765
subst 15735 15737 15527 15743 15766
refl 609
law 15768
subst 15734 608 15527 15767 15769
subst 15525 15727 15528 15732 15770
subst 15525 15528 15392 15726 15771
refl 610
law 15773
subst 15524 609 15392 15772 15774
subst 15388 15393 15382 15523 15775
subst 15387 610 15382 15776 15774
+ 15376 15433
+ 15373 15778
+ 15372 15779
+ 64 15780
+ 17 15781
+ 17 10046
+ 15397 15783
+ 10047 15784
+ 15394 15785
+ 8771 15786
+ 112 15787
= 15788 1
+ 17 15780
+ 64 15790
+ 112 15786
+ 8771 15792
= 15793 15409
= 15792 1
+ 17 15779
+ 15372 15796
+ 112 15785
+ 15394 15798
= 15799 15416
= 15798 1
+ 17 15778
+ 15373 15802
+ 112 15784
+ 10047 15804
= 15805 15423
= 15804 1
+ 15376 15434
+ 112 15783
+ 15397 15809
= 15810 15430
refl 15808
law 15812
subst 15811 15434 15378 15439 15813
+ 112 15430
+ 15397 113
= 15815 15816
spec 10895 15376 10896
spec 15817 15433 15818
subst 15807 15808 15379 15814 15819
refl 15803
law 15821
subst 15806 15802 15379 15820 15822
+ 112 15423
+ 10047 113
= 15824 15825
spec 10895 15373 10896
spec 15826 15778 15827
subst 15801 15803 15380 15823 15828
refl 15797
law 15830
subst 15800 15796 15380 15829 15831
+ 112 15416
+ 15394 113
= 15833 15834
spec 10895 15372 10896
spec 15835 15779 15836
subst 15795 15797 15381 15832 15837
refl 15791
law 15839
subst 15794 15790 15381 15838 15840
+ 112 15409
+ 8771 113
= 15842 15843
spec 10895 64 10896
spec 15844 15780 15845
subst 15789 15791 15382 15841 15846
= 15370 113
= 15369 1
+ 1 1043
+ 51 15850
* 15851 15433
+ 5 4050
+ 51 15853
* 15854 15783
= 15855 1
+ 15372 15552
+ 64 15857
+ 15433 15858
+ 15394 15554
+ 8771 15860
+ 15783 15861
= 15862 1
+ 15376 9566
+ 15373 15864
+ 15372 15865
+ 64 15866
+ 5 15867
+ 15397 10046
+ 10047 15869
+ 15394 15870
+ 8771 15871
+ 17 15872
= 15873 1
+ 5 15866
+ 64 15875
+ 17 15871
+ 8771 15877
= 15878 15409
= 15877 1
+ 5 15865
+ 15372 15881
+ 17 15870
+ 15394 15883
= 15884 15416
= 15883 1
+ 5 15864
+ 15373 15887
+ 17 15869
+ 10047 15889
= 15890 15423
+ 17 15430
+ 15397 25
= 15892 15893
spec 15015 15376 15016
spec 15894 9566 15895
refl 15888
law 15897
subst 15891 15887 15778 15896 15898
+ 17 15423
+ 10047 25
= 15900 15901
spec 15015 15373 15016
spec 15902 15864 15903
subst 15886 15888 15779 15899 15904
refl 15882
law 15906
subst 15885 15881 15779 15905 15907
+ 17 15416
+ 15394 25
= 15909 15910
spec 15015 15372 15016
spec 15911 15865 15912
subst 15880 15882 15780 15908 15913
refl 15876
law 15915
subst 15879 15875 15780 15914 15916
+ 17 15409
+ 8771 25
= 15918 15919
spec 15015 64 15016
spec 15920 15866 15921
subst 15874 15876 15781 15917 15922
+ 9566 15858
+ 5 15924
+ 10046 15861
+ 17 15926
= 15927 25
= 15926 1
+ 9566 15857
+ 64 15930
+ 10046 15860
+ 8771 15932
= 15933 15409
= 15932 1
+ 9566 15552
+ 15372 15936
+ 10046 15554
+ 15394 15938
= 15939 15416
= 15938 1
+ 9566 15376
+ 15373 15942
+ 10046 15397
+ 10047 15944
= 15945 15423
spec 15447 15376 15448
refl 15943
law 15948
subst 15946 15942 15864 15947 15949
+ 10046 15423
+ 10047 15445
= 15951 15952
+ 10050 8
+ 10050 1
+ 5 15955
= 15954 15956
all 15957
spec 34 9566 2293
spec 15958 15373 15959
spec 15953 15376 15960
subst 15941 15943 15865 15950 15961
refl 15937
law 15963
subst 15940 15936 15865 15962 15964
+ 10046 15416
+ 15394 15445
= 15966 15967
spec 15958 15372 15959
spec 15968 15552 15969
subst 15935 15937 15866 15965 15970
refl 15931
law 15972
subst 15934 15930 15866 15971 15973
+ 10046 15409
+ 8771 15445
= 15975 15976
spec 15958 64 15959
spec 15977 15857 15978
subst 15929 15931 15867 15974 15979
refl 15925
law 15981
subst 15928 15924 15867 15980 15982
+ 15783 1
+ 17 15445
= 15984 15985
spec 14682 9566 14683
spec 15986 15858 15987
subst 15863 15925 15868 15983 15988
subst 15863 15868 15781 15923 15989
* 51 15433
* 15850 15433
+ 15991 15992
* 51 15783
* 15853 15783
+ 15994 15995
= 15996 1
+ 15433 15992
+ 15783 15995
= 15999 15984
= 15995 1
+ 15372 15376
+ 15736 16002
+ 15394 15397
+ 15738 16004
= 16005 1
+ 15373 16002
+ 64 16007
+ 10047 16004
+ 8771 16009
= 16010 15409
+ 10047 15416
+ 15394 15423
= 16012 16013
+ 15484 1
+ 5 16015
= 15487 16016
all 16017
spec 34 15373 2293
spec 16018 15372 16019
spec 16014 15376 16020
refl 16008
law 16022
subst 16011 16007 15857 16021 16023
spec 15741 16002 15742
subst 16006 16008 15858 16024 16025
* 1043 15433
+ 15746 16027
* 5 15783
* 4050 15783
+ 16029 16030
= 16031 1
+ 15736 16027
+ 15738 16030
= 16034 15739
= 16030 1
* 1043 5
* 1043 9566
+ 16037 16038
* 4050 17
* 4050 10046
+ 16040 16041
= 16042 1
+ 15372 16038
+ 15394 16041
= 16045 15416
= 16041 1
* 112 9566
* 1 16048
* 127 10046
* 5 16050
= 16051 59
= 16050 1
* 514 112
* 10039 127
= 16055 4715
refl 16054
law 16057
subst 16056 514 9566 15755 16058
= 1 16055
* 10039 1
* 127 458
= 16061 16062
spec 10078 17 10079
spec 16063 112 16064
subst 16060 16054 16048 16065 16058
subst 16053 16054 15607 16059 16066
subst 16053 15607 15375 15618 16067
refl 16049
law 16069
subst 16052 16048 15375 16068 16070
spec 10774 9566 10775
subst 16047 16049 15376 16071 16072
refl 16044
law 16074
subst 16046 16038 15376 16073 16075
+ 1 16041
= 16042 16077
= 16040 1
* 1 148
* 5 146
= 16081 59
refl 16080
law 16083
subst 16082 148 9118 9132 16084
spec 10774 5 10775
subst 16079 16080 15372 16085 16086
refl 16039
law 16088
subst 16078 16037 15372 16087 16089
subst 16043 16044 16002 16076 16090
* 4050 25
+ 16040 10772
= 16092 16093
* 4027 8
* 4027 5
* 4027 1
+ 16096 16097
= 16095 16098
all 16099
spec 74 1043 2293
spec 16100 5 16101
spec 16094 9566 16102
subst 16036 16039 16002 16091 16103
refl 16033
law 16105
subst 16035 16027 16002 16104 16106
+ 1 16030
= 16031 16108
refl 16028
law 16110
subst 16109 15746 15736 15751 16111
subst 16032 16033 16003 16107 16112
* 15853 1
+ 59 10772
= 16114 16115
spec 79 1043 14854
spec 16116 15433 16117
subst 16001 16028 16003 16113 16118
subst 16001 16003 15858 16026 16119
refl 15998
law 16121
subst 16000 15992 15858 16120 16122
+ 1 15995
= 15996 16124
= 15994 1
* 51 9566
+ 387 16127
* 51 10046
+ 4054 16129
= 16130 1
+ 5 16127
+ 17 16129
= 16133 25
spec 56 9566 2293
refl 16132
law 16136
subst 16134 16127 9566 16135 16137
+ 1 16129
= 16130 16139
refl 16128
law 16141
subst 16140 387 5 4112 16142
subst 16131 16132 15433 16138 16143
* 51 25
+ 4054 55
= 16145 16146
* 51 8
+ 387 55
= 16148 16149
all 16150
spec 74 51 2293
spec 16151 5 16152
spec 16147 9566 16153
subst 16126 16128 15433 16144 16154
refl 15993
law 16156
subst 16125 15991 15433 16155 16157
subst 15997 15998 15859 16123 16158
* 15854 1
+ 55 16114
= 16160 16161
spec 9295 15850 9296
spec 16162 15433 16163
subst 15856 15993 15859 16159 16164
subst 15856 15859 15781 15990 16165
* 15851 604
* 15854 15368
= 16168 16160
refl 16167
law 16170
subst 16169 604 15433 15759 16171
* 1 15368
= 15369 16173
= 738 1
+ 15850 51
+ 15853 51
= 16177 1
+ 51 1043
+ 1 16179
+ 5 356
+ 51 8
= 16181 16182
spec 34 1 2293
spec 33 51 16184
spec 16183 1043 16185
+ 1043 51
+ 1 16187
+ 4050 51
+ 5 16189
= 16190 8
+ 4050 1
+ 1 4050
= 16192 16193
spec 15 1043 2293
spec 16194 51 16195
refl 16188
law 16197
subst 16191 16187 16179 16196 16198
+ 15853 1
+ 5 16192
= 16200 16201
spec 22 1043 14724
spec 16202 51 16203
subst 16178 16188 16180 16199 16204
subst 16178 16180 15851 16186 16205
s 15850
= 1 16177
+ 15850 0
s 16209
+ 15853 0
s 16211
= 16212 193
add0 15850
law 16214
refl 16210
law 16216
subst 16213 16209 15850 16215 16217
addS 15850 0
law 16219
subst 16178 16210 16207 16218 16220
refl 16176
law 16222
subst 16208 16176 16207 16221 16223
= 738 193
= 246 1
* 9269 1
* 9271 5
= 16228 1
+ 55 458
+ 387 4159
= 16231 1
+ 1 458
+ 5 4159
= 16234 8
refl 16233
law 16236
subst 16235 458 1043 10778 16237
+ 1 4159
= 16231 16239
refl 16230
law 16241
subst 16240 55 1 8405 16242
subst 16232 16233 15850 16238 16243
spec 9291 1 9297
subst 16229 16230 15850 16244 16245
= 246 64
refl 266
law 16248
subst 16247 261 9269 9325 16249
subst 16226 16227 15850 16246 16250
refl 603
law 16252
subst 16225 266 15850 16251 16253
subst 16175 16207 16176 16224 16254
subst 16175 16176 15851 16206 16255
refl 605
law 16257
subst 16174 603 15851 16256 16258
subst 15849 16167 15852 16172 16259
subst 15849 15852 15781 16166 16260
refl 606
law 16262
subst 15848 605 15781 16261 16263
subst 15371 15782 15382 15847 16264
subst 15371 15382 610 15777 16265
gen 16266
gen 16267
gen 16268
gen 16269
mp 615 15367 16270
intro 16271
imp 584 14151
all 16273
imp 16274 89
all 16275
imp 16276 89
imp 204 16277
all 16278
spec 16278 1 2293
mp 92 16280 8552
intro 16281
imp 278 14151
all 16283
imp 16284 89
all 16285
imp 16286 89
imp 234 16287
imp 16278 16288
all 16289
imp 8287 593
all 16291
imp 16292 89
all 16293
imp 16294 89
imp 97 16295
ind 16278
* 6 112
s 16298
* 16299 1
* 294 0
s 16301
= 16300 16302
imp 16303 89
all 16304
imp 16305 89
imp 8287 16306
all 16307
spec 16293 0 2293
mp 16308 16309 8310
intro 16310
intro 16311
mp 16296 16297 16312
spec 14090 5 14091
mp 102 16314 14093
mp 234 16315 2293
mp 204 2293 16316
* 6110 17
s 16318
= 14161 16319
imp 16320 89
all 16321
imp 16322 89
imp 2935 16323
all 16324
imp 16325 89
all 16326
imp 16327 89
* 545 5
= 16329 14354
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
all 16334
= 113 112
imp 16336 89
all 16337
imp 16338 89
* 660 5
= 16340 14366
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 3397 16347
imp 4842 16348
imp 13585 16349
imp 2040 16350
imp 13161 2092
imp 449 16352
all 16353
* 757 5
s 14392
= 16355 16356
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 234 16363
imp 13705 16364
imp 16354 16365
imp 4268 16366
all 16367
imp 529 2301
imp 449 16369
all 16370
* 790 5
* 5418 1
s 16373
= 16372 16374
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 234 16381
imp 540 16382
imp 16371 16383
imp 4307 16384
all 16385
all 16386
spec 561 112 2293
spec 16387 17 16388
spec 16368 17 16389
spec 16351 5 16390
mp 525 16391 2293
mp 536 16392 2293
spec 92 17 2293
mp 16339 16393 16394
mp 812 16395 2293
* 14497 17
s 16397
= 14525 16398
imp 16399 89
all 16400
imp 16401 89
imp 5342 16402
all 16403
imp 16404 89
all 16405
imp 16406 89
= 7 861
imp 16408 89
all 16409
imp 16410 89
* 13841 1
* 13872 17
s 16413
= 16412 16414
imp 16415 89
all 16416
imp 16417 89
imp 16411 16418
all 16419
imp 16420 89
all 16421
imp 16422 89
* 127 16398
+ 16424 17
* 14497 16425
s 16426
= 14525 16427
imp 16428 89
all 16429
imp 16430 89
imp 5342 16431
all 16432
* 17 14354
+ 16434 1
spec 16421 16435 2293
* 790 1
= 16437 5
imp 16438 89
all 16439
imp 16440 89
s 14601
* 14215 16442
* 112 16442
+ 16444 5
* 6110 16445
s 16446
= 1 16427
* 14497 1
s 16449
* 127 16450
+ 16451 1
* 14497 16452
s 16453
* 14499 16450
= 16454 16455
* 13872 1
s 16457
* 5 16458
+ 16459 1
* 13872 16460
s 16461
* 13872 5
s 16463
* 16464 16458
= 16462 16465
all 16466
spec 572 6110 2293
spec 16467 112 16468
spec 16456 5 16469
refl 16447
law 16471
subst 16448 16447 16443 16470 16472
imp 1756 89
* 14499 16398
= 14525 16475
imp 16476 89
all 16477
imp 16478 89
* 13872 240
s 16480
= 16437 16481
imp 16482 89
all 16483
imp 16484 89
* 16481 5
= 16437 16486
imp 16487 89
all 16488
imp 16489 89
imp 16485 16490
= 14449 17
imp 16492 89
all 16493
imp 16494 89
= 14449 69
imp 16496 89
all 16497
imp 16498 89
imp 16495 16499
all 16500
* 193 658
s 16502
spec 469 16503 2293
spec 16501 14215 16504
spec 16491 16442 16505
= 16412 16481
imp 16507 89
all 16508
imp 16509 89
imp 3369 16510
spec 16511 1 2293
spec 210 1 2293
spec 209 127 16513
spec 472 1 2293
spec 471 127 16515
mp 5342 16516 2293
mp 2947 16514 16517
mp 16474 16518 2293
mp 3341 16512 16519
mp 14529 16506 16520
mp 16479 2293 16521
intro 16522
* 13872 112
s 16524
* 16481 16525
= 16412 16526
imp 16527 89
all 16528
imp 16529 89
subst 3398 1 127 2293 3407
* 861 762
s 16532
* 16533 1
= 16534 5
imp 16535 89
all 16536
imp 16537 89
* 16442 14215
= 1 16475
* 14499 1
* 1 14499
= 16541 16542
spec 66 14215 2293
spec 16543 16442 16544
refl 16443
law 16546
subst 16540 16443 16539 16545 16547
* 12917 1
= 16549 16398
imp 16550 89
all 16551
imp 16552 89
= 16534 16525
imp 16554 89
all 16555
imp 16556 89
* 16525 5
= 16534 16558
imp 16559 89
all 16560
imp 16561 89
imp 16557 16562
* 1281 795
s 16564
* 16565 1
= 16566 17
imp 16567 89
all 16568
imp 16569 89
= 16566 69
imp 16571 89
all 16572
imp 16573 89
imp 16570 16574
all 16575
spec 469 12888 2293
spec 16576 16442 16577
spec 16563 14215 16578
* 12888 17
= 16580 16442
spec 16551 17 2293
mp 16581 16582 2293
intro 16583
mp 16553 16579 16584
subst 16538 16539 16443 16548 16585
subst 16530 127 1 16531 16586
mp 16479 2293 16587
intro 16588
mp 16474 16523 16589
intro 16590
dne 16591
subst 16441 16443 16447 16473 16592
intro 16593
gen 16594
mp 16433 16436 16595
intro 16596
mp 16423 2293 16597
intro 16598
gen 16599
mp 16332 2293 16600
intro 16601
dne 16602
mp 16407 2293 16603
intro 16604
gen 16605
mp 16335 16396 16606
intro 16607
dne 16608
mp 16328 2293 16609
intro 16610
gen 16611
mp 16276 16317 16612
intro 16613
dne 16614
intro 16615
intro 16616
gen 16617
mp 16290 16313 16618
mp 16279 16282 16619
intro 16620
intro 16621
gen 16622
gen 16623
mp 602 16272 16624
intro 16625
* 17 9084
+ 16627 5
* 112 16628
s 16629
= 16630 1
* 17 17
* 5 16632
* 1 16633
+ 1364 8771
+ 16634 16635
+ 51 16636
s 514
* 16638 9084
= 1 16639
= 16639 1
+ 51 8771
+ 51 1364
* 16642 16643
+ 51 9566
* 16645 9119
= 16646 1
+ 16634 8771
+ 16643 16648
* 5 15375
+ 16650 9566
+ 9119 16651
= 16652 1
+ 1364 16648
+ 51 16654
+ 9118 16651
+ 51 16656
= 16657 356
+ 16650 1
+ 9118 16659
+ 9118 1
+ 16650 16661
= 16660 16662
+ 9123 8
+ 5 9124
= 16664 16665
all 16666
spec 34 1364 2293
spec 16667 16634 16668
spec 16663 8771 16669
refl 16655
law 16671
subst 16658 16654 16636 16670 16672
+ 9119 1
+ 51 16661
= 16674 16675
+ 4085 1
= 16677 16182
all 16678
spec 23 51 2293
spec 16679 1364 16680
spec 16676 16648 16681
subst 16653 16655 16637 16673 16682
* 51 16643
* 8771 16643
+ 16684 16685
* 51 9119
* 9566 9119
+ 16687 16688
= 16689 1
+ 16643 16685
+ 9119 16688
= 16692 16674
= 16688 1
+ 8771 16634
+ 9566 1
+ 1 9566
= 16696 16697
spec 15 8771 2293
spec 16698 16634 16699
* 8771 1364
+ 15676 16701
* 9566 51
* 9566 9118
+ 16703 16704
= 16705 1
+ 8771 16701
+ 9566 16704
= 16708 16696
= 16704 1
* 1 16632
* 5 16711
* 5 15374
* 17 16713
= 16714 1
* 64 16632
spec 15685 16632 15686
* 59 16632
* 69 15374
* 1 15374
= 16719 16720
= 70 1364
spec 66 5 2293
spec 16722 1 16723
refl 16718
law 16725
subst 16721 59 64 16724 16726
= 1 16719
spec 10063 1 10064
spec 84 16632 16729
subst 16728 16718 16712 16730 16726
subst 16715 16718 16716 16727 16731
subst 16715 16716 16634 16717 16732
* 17 1364
* 5 16734
* 112 9118
* 17 16736
= 16737 70
= 16736 1
* 1364 17
* 9118 1
* 5 458
= 16741 16742
spec 85 17 8795
spec 16743 17 16744
* 70 17
* 148 112
= 16747 1043
= 458 1043
spec 66 17 2293
spec 16749 1 16750
refl 16746
law 16752
subst 16748 70 1364 16751 16753
= 1 16747
spec 15615 1 15616
spec 10062 17 16756
subst 16755 16746 16734 16757 16753
subst 16739 16746 16740 16754 16758
subst 16739 16740 16711 16745 16759
refl 16735
law 16761
subst 16738 16734 16711 16760 16762
* 17 458
= 15703 16764
spec 10063 17 10064
spec 16765 1364 16766
subst 16710 16735 16712 16763 16767
subst 16710 16712 16634 16733 16768
refl 16707
law 16770
subst 16709 16701 16634 16769 16771
+ 1 16704
= 16705 16773
spec 53 8771 2293
refl 16702
law 16776
subst 16774 15676 8771 16775 16777
subst 16706 16707 16695 16772 16778
* 9566 356
+ 16703 15703
= 16780 16781
* 10046 8
+ 10049 15612
= 16783 16784
all 16785
spec 74 8771 2293
spec 16786 51 16787
spec 16782 1364 16788
subst 16694 16702 16695 16779 16789
subst 16694 16695 16648 16700 16790
refl 16691
law 16792
subst 16693 16685 16648 16791 16793
+ 1 16688
= 16689 16795
= 16687 1
* 51 51
* 51 1364
+ 16798 16799
* 51 9118
+ 16798 16801
= 16802 1
+ 51 16799
+ 51 16801
= 16805 356
spec 56 1364 2293
refl 16804
law 16808
subst 16806 16799 1364 16807 16809
+ 1 16801
= 16802 16811
spec 56 51 2293
refl 16800
law 16814
subst 16812 16798 51 16813 16815
subst 16803 16804 16643 16810 16816
* 51 356
+ 16798 55
= 16818 16819
spec 16151 51 16152
spec 16820 1364 16821
subst 16797 16800 16643 16817 16822
refl 16686
law 16824
subst 16796 16684 16643 16823 16825
subst 16690 16691 16649 16794 16826
* 16645 1
+ 55 15703
= 16828 16829
spec 9295 8771 9296
spec 16830 16643 16831
subst 16647 16686 16649 16827 16832
subst 16647 16649 16637 16683 16833
* 16642 563
* 16645 9084
= 16836 16828
= 9084 1
+ 1364 51
+ 1 9118
= 16661 16840
spec 15 1364 2293
spec 16841 51 16842
s 1364
= 1 9122
= 9122 1
+ 1364 0
s 16847
= 9143 193
add0 1364
law 16850
refl 16848
law 16852
subst 16849 16847 1364 16851 16853
addS 1364 0
law 16855
subst 16846 16848 16844 16854 16856
refl 16839
law 16858
subst 16845 16839 16844 16857 16859
= 9084 193
refl 563
law 16862
subst 16861 70 1364 16751 16863
subst 16838 16844 16839 16860 16864
subst 16838 16839 16643 16843 16865
refl 16835
law 16867
subst 16837 563 16643 16866 16868
* 1 9084
= 16639 16870
= 16638 1
+ 8771 51
spec 16698 51 16699
s 8771
+ 9566 51
= 1 16876
= 16876 1
+ 8771 0
s 16879
+ 9566 0
s 16881
= 16882 193
add0 8771
law 16884
refl 16880
law 16886
subst 16883 16879 8771 16885 16887
addS 8771 0
law 16889
subst 16878 16880 16875 16888 16890
refl 16873
law 16892
subst 16877 16873 16875 16891 16893
= 16638 193
spec 16749 5 16750
refl 568
law 16897
subst 16895 69 8771 16896 16898
subst 16872 16875 16873 16894 16899
subst 16872 16873 16642 16874 16900
refl 569
law 16902
subst 16871 568 16642 16901 16903
subst 16641 16835 16644 16869 16904
subst 16641 16644 16637 16834 16905
subst 16640 569 16637 16906 16903
+ 16636 51
+ 9118 9566
+ 16650 16909
+ 16910 51
= 16911 1
+ 51 16635
+ 16634 16913
+ 16650 356
+ 51 16659
= 16915 16916
* 17 15396
+ 16918 8
+ 16918 1
+ 5 16920
= 16919 16921
all 16922
spec 34 16634 2293
spec 16923 51 16924
spec 16917 16635 16925
+ 16635 51
+ 16634 16927
+ 16909 51
+ 16650 16929
= 16930 16659
= 16929 1
+ 1364 16642
+ 9118 356
= 16934 16675
spec 16667 51 16668
spec 16935 8771 16936
+ 1364 16873
+ 9118 16876
= 16939 16661
refl 16938
law 16941
subst 16940 16873 16642 16874 16942
+ 16909 1
+ 9118 16696
= 16944 16945
+ 9123 5
+ 16947 1
= 16948 16664
all 16949
spec 23 1364 2293
spec 16950 8771 16951
spec 16946 51 16952
subst 16932 16938 16933 16943 16953
subst 16932 16933 16913 16937 16954
refl 16928
law 16956
subst 16931 16927 16913 16955 16957
+ 16910 1
+ 16650 16944
= 16959 16960
+ 16918 5
+ 16962 1
= 16963 16919
all 16964
spec 23 16634 2293
spec 16965 16635 16966
spec 16961 51 16967
subst 16912 16928 16914 16958 16968
subst 16912 16914 16637 16926 16969
s 16636
= 1 16911
+ 16636 0
s 16973
+ 16910 0
s 16975
= 16976 193
add0 16636
law 16978
refl 16974
law 16980
subst 16977 16973 16636 16979 16981
addS 16636 0
law 16983
subst 16912 16974 16971 16982 16984
refl 16908
law 16986
subst 16972 16908 16971 16985 16987
= 16630 193
= 16629 1
* 1 8771
+ 16991 5
+ 1 16992
* 17 16993
* 5 9566
+ 16995 17
+ 5 16996
* 112 16997
= 16998 1
* 17 16992
+ 70 17000
* 112 16996
+ 148 17002
= 17003 1
+ 1364 17000
+ 9118 17002
= 17006 16661
= 17002 1
* 17 16991
+ 17009 69
* 112 16995
+ 17011 514
= 17012 1
+ 16634 69
+ 16650 514
= 17015 16659
refl 17014
law 17017
subst 17016 69 8771 16896 17018
+ 1 514
= 17012 17020
= 17011 1
* 17 8771
* 1 17023
* 5 16048
= 17025 59
= 16048 1
* 8771 17
spec 16765 17 16766
* 69 17
= 16054 1043
refl 17030
law 17032
subst 17031 69 8771 16896 17033
= 1 16054
* 112 70
= 1220 17036
spec 15615 5 15616
spec 17037 17 17038
subst 17035 17030 17023 17039 17033
subst 17027 17030 17028 17034 17040
subst 17027 17028 16633 17029 17041
refl 17024
law 17043
subst 17026 17023 16633 17042 17044
* 1364 8771
spec 16743 8771 16744
* 70 8771
* 148 9566
= 17049 15373
refl 17048
law 17051
subst 17050 70 1364 16751 17052
= 1 17049
spec 10062 8771 16756
subst 17054 17048 17009 17055 17052
subst 17022 17048 17046 17053 17056
subst 17022 17046 17024 17047 17057
subst 17022 17024 16634 17045 17058
refl 17010
law 17060
subst 17021 17009 16634 17059 17061
subst 17013 17014 16648 17019 17062
+ 16995 1
* 112 17064
+ 17011 458
= 17065 17066
spec 15585 16991 15586
spec 17067 5 17068
subst 17008 17010 16648 17063 17069
refl 17005
law 17071
subst 17007 17000 16648 17070 17072
+ 1 17002
= 17003 17074
refl 17001
law 17076
subst 17075 70 1364 16751 17077
subst 17004 17005 16654 17073 17078
spec 15585 1 15586
spec 14791 16992 17080
subst 16999 17001 16654 17079 17081
subst 16999 16654 16636 16670 17082
= 16629 458
= 16628 1
+ 16992 1
+ 16996 5
= 17087 1
+ 16991 13
+ 16995 8
+ 5 17064
= 17090 17091
* 17 10046
+ 17093 8
+ 17093 1
+ 5 17095
= 17094 17096
all 17097
spec 34 16991 2293
spec 17098 1 17099
spec 17092 5 17100
+ 16991 8
+ 16995 18
= 17103 17064
refl 17102
law 17105
subst 17104 8 13 14973 17106
+ 16996 1
+ 16995 25
= 17108 17109
+ 17093 5
+ 17111 1
= 17112 17094
all 17113
spec 23 16991 2293
spec 17114 5 17115
spec 17110 1 17116
subst 17088 17102 17089 17107 17117
subst 17088 17089 16993 17101 17118
= 16628 13
= 16627 1
* 5 16643
* 17 9119
= 17123 1
+ 5 16991
spec 4089 16991 4090
* 5 1364
+ 14775 17127
* 17 9118
+ 14778 17129
= 17130 1
+ 5 17127
+ 17 17129
= 17133 25
= 17129 1
* 64 17
spec 15685 17 15686
* 59 17
* 69 112
= 17139 1043
refl 17138
law 17141
subst 17140 59 64 16724 17142
= 1 17139
spec 84 17 16729
subst 17144 17138 17127 17145 17142
subst 17135 17138 17136 17143 17146
subst 17135 17136 16991 17137 17147
refl 17132
law 17149
subst 17134 17127 16991 17148 17150
+ 1 17129
= 17130 17152
refl 17128
law 17154
subst 17153 14775 5 10610 17155
subst 17131 17132 17125 17151 17156
spec 14807 1364 14808
subst 17124 17128 17125 17157 17158
subst 17124 17125 16992 17126 17159
= 16627 70
refl 564
law 17162
subst 17161 563 16643 16866 17163
subst 17121 17122 16992 17160 17164
refl 565
law 17166
subst 17120 564 16992 17165 17167
subst 17085 17086 16993 17119 17168
refl 566
law 17170
subst 17084 565 16993 17169 17171
subst 16990 16994 16636 17083 17172
refl 567
law 17174
subst 16989 566 16636 17173 17175
subst 16631 16971 16908 16988 17176
subst 16631 16908 16637 16970 17177
subst 16631 16637 569 16907 17178
gen 17179
gen 17180
gen 17181
mp 573 16626 17182
intro 17183
* 12274 5
* 12888 1
s 17186
= 17185 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
= 58 240
imp 17195 89
all 17196
spec 13584 193 2293
spec 360 1 2293
mp 360 17198 17199
= 113 127
imp 17201 89
all 17202
imp 17203 89
imp 707 186
imp 13452 17205
spec 8300 17 8301
spec 17206 112 17207
+ 193 5
= 17209 17
spec 582 5 2293
+ 6 17
= 17212 1
+ 51 13
+ 168 5
= 1 17215
= 17215 1
+ 10835 5
= 17218 1
+ 51 18
= 17220 356
refl 16182
law 17222
subst 17221 8 13 14973 17223
+ 10835 1
+ 51 25
= 17225 17226
spec 16679 5 16680
spec 17227 1 17228
subst 17219 16182 17214 17224 17229
= 17215 13
refl 7
law 17232
subst 17231 6 4085 4119 17233
subst 17217 16677 17214 17230 17234
subst 17216 7 17214 17235 17233
+ 356 5
spec 16679 1 16680
spec 16678 5 17238
= 17212 42
refl 17209
law 17241
subst 17240 193 356 8483 17242
subst 17213 17237 17214 17239 17243
subst 17213 17214 7 17236 17244
subst 17213 7 17 2293 17245
mp 17210 17211 17246
intro 17247
mp 584 17208 17248
mp 17204 17249 2293
mp 3397 17200 17250
* 13727 5
s 16549
= 17252 17253
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
* 12274 1
* 12273 12273
* 12273 17262
s 17263
= 17261 17264
imp 17265 89
all 17266
= 356 12273
imp 17268 89
all 17269
imp 17270 89
spec 512 541 2293
= 356 246
imp 17273 89
all 17274
imp 17275 89
imp 449 17276
imp 14301 17277
spec 456 168 2293
spec 17278 240 17279
mp 14297 17280 14332
mp 4268 17281 2293
mp 17271 17272 17282
* 241 762
s 17284
* 17285 5
s 16534
= 17286 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
* 238 13726
* 9043 17295
+ 17296 5
* 13727 17297
= 17298 17253
imp 17299 89
all 17300
imp 17301 89
* 261 12273
* 9083 17303
+ 17304 1
spec 17292 17305 2293
* 12274 17305
* 12888 17304
s 17308
= 17307 17309
spec 17300 17304 2293
= 17298 1
* 12274 17304
+ 17313 17261
* 13727 17296
+ 17315 17252
= 17316 1
+ 17313 17264
* 13726 13726
* 13726 17319
s 17320
+ 17315 17321
= 17322 1
* 659 17304
s 17324
+ 17313 17325
* 12826 17296
s 17327
+ 17315 17328
= 17329 1
+ 12274 659
* 17331 17304
s 17332
+ 13727 12826
* 17334 17296
s 17335
* 1 17296
s 17337
= 17336 17338
= 1 12917
= 12917 1
+ 261 168
* 17342 658
s 17343
+ 238 261
* 17345 665
s 17346
= 17347 1
+ 12273 659
s 17349
= 1 17334
+ 13727 1
+ 13726 1
s 17353
= 17352 17354
spec 11 12273 2293
spec 17355 659 17356
refl 17331
law 17358
subst 17351 17331 17350 17357 17359
= 17347 193
* 17345 1
+ 249 266
= 17362 17363
+ 241 5
* 17365 1
* 241 1
+ 17367 59
= 17366 17368
all 17369
spec 80 261 2293
spec 17370 168 17371
spec 17364 658 17372
refl 17344
law 17374
subst 17361 17343 17349 17373 17375
subst 17348 17350 17331 17360 17376
s 8785
= 12917 17378
+ 261 17
s 17380
= 1 17345
addS 261 17
law 17383
refl 17342
law 17385
subst 17382 17342 17381 17384 17386
= 241 193
+ 238 112
= 1 17389
refl 17380
law 17391
subst 17390 17380 127 2293 17392
refl 238
law 17394
subst 17388 127 17380 17393 17395
subst 14944 17381 17342 17387 17396
refl 12888
law 17398
subst 17379 238 17342 17397 17399
subst 17341 17344 17331 17377 17400
subst 17340 12888 17331 17401 17399
refl 17333
law 17403
subst 17339 17331 12888 17402 17404
+ 17313 17324
s 17406
+ 17315 17327
s 17408
= 17409 193
= 1 17335
* 17334 1
* 13727 1
* 12826 1
+ 17413 17414
= 17412 17415
+ 17285 5
* 17417 1
* 17285 1
+ 17419 59
= 17418 17420
all 17421
spec 80 12274 2293
spec 17422 659 17423
spec 17416 17304 17424
refl 17332
law 17426
subst 17411 17332 17406 17425 17427
refl 17407
law 17429
subst 17410 17406 17332 17428 17430
addS 17313 17324
law 17432
subst 17330 17407 17333 17431 17433
subst 17330 17333 17309 17405 17434
+ 17315 193
= 17322 17436
= 1 17327
= 17327 1
* 168 9083
* 658 17303
* 17440 17441
* 665 17295
* 1 17443
= 17444 17320
* 261 9043
= 1 17446
= 17446 1
* 168 5
* 261 17449
* 261 17
* 238 17451
= 17452 249
refl 17450
law 17454
subst 17453 17449 658 2293 17455
+ 16995 9118
+ 8771 17457
+ 5 17458
= 1 17452
= 17452 1
+ 5 8771
* 9269 17462
* 9271 15377
= 17464 1
+ 17462 17457
+ 15377 1
+ 17 16696
= 17467 17468
spec 14682 8771 14683
spec 17469 17457 17470
* 51 17462
* 112 17462
+ 17472 17473
* 51 15377
* 127 15377
+ 17475 17476
= 17477 1
+ 17462 17473
+ 15377 17476
= 17480 17467
= 17476 1
+ 9118 16995
spec 9126 16995 9127
* 112 8771
+ 148 17485
* 127 9566
+ 146 17487
= 17488 1
+ 9118 17485
+ 9123 17487
= 17491 9124
= 17487 1
* 5 514
* 17 10039
= 17495 70
refl 17494
law 17497
subst 17496 514 9566 15755 17498
* 9118 17
spec 10059 17 10065
* 148 17
* 146 112
= 17503 1043
refl 17502
law 17505
subst 17504 148 9118 9132 17506
= 1 17503
spec 10074 17 10080
subst 17508 17502 17485 17509 17506
subst 17493 17502 17500 17507 17510
subst 17493 17500 17494 17501 17511
subst 17493 17494 16995 17499 17512
refl 17490
law 17514
subst 17492 17485 16995 17513 17515
+ 1 17487
= 17488 17517
refl 17486
law 17519
subst 17518 148 9118 9132 17520
subst 17489 17490 17483 17516 17521
* 127 25
+ 146 1413
= 17523 17524
* 240 8
+ 8512 1268
= 17526 17527
all 17528
spec 74 112 2293
spec 17529 5 17530
spec 17525 8771 17531
subst 17482 17486 17483 17522 17532
subst 17482 17483 17457 17484 17533
refl 17479
law 17535
subst 17481 17473 17457 17534 17536
+ 1 17476
= 17477 17538
= 17475 1
* 51 8771
+ 387 17541
+ 4054 16127
= 17543 1
+ 5 17541
+ 17 16127
= 17546 25
spec 56 8771 2293
refl 17545
law 17549
subst 17547 17541 8771 17548 17550
+ 1 16127
= 17543 17552
refl 17542
law 17554
subst 17553 387 5 4112 17555
subst 17544 17545 17462 17551 17556
spec 16147 8771 16153
subst 17540 17542 17462 17557 17558
refl 17474
law 17560
subst 17539 17472 17462 17559 17561
subst 17478 17479 17466 17537 17562
spec 9291 17462 9297
subst 17465 17474 17466 17563 17564
subst 17465 17466 17459 17471 17565
* 9269 17449
* 9271 17451
= 17568 9289
= 17451 1
* 10835 5
* 9269 17
= 17572 1
+ 387 69
+ 4054 514
= 17575 1
+ 5 69
+ 17 514
= 17578 25
refl 17577
law 17580
subst 17579 69 8771 16896 17581
= 17575 17020
refl 17574
law 17584
subst 17583 387 5 4112 17585
subst 17576 17577 17462 17582 17586
= 16227 16230
spec 9295 17 9296
spec 17588 5 17589
subst 17573 17574 17462 17587 17590
= 17451 1364
refl 17449
law 17593
subst 17592 168 10835 10878 17594
subst 17570 17571 17462 17591 17595
refl 17567
law 17597
subst 17569 17449 17462 17596 17598
* 1 17451
= 17452 17600
subst 17601 261 9269 9325 17455
subst 17461 17567 17463 17599 17602
subst 17461 17463 17459 17566 17603
subst 17460 17450 17459 17604 17455
* 10835 9266
+ 17 9123
* 9269 17607
= 17608 1
+ 8771 16995
+ 9266 17610
+ 9566 17093
+ 17607 17612
= 17613 1
+ 9118 17610
+ 5 17615
+ 9123 17612
+ 17 17617
= 17618 25
= 17617 1
+ 8771 17483
+ 9123 17093
+ 9566 17622
= 17623 16696
refl 17621
law 17625
subst 17624 17483 17457 17484 17626
+ 9123 16696
+ 9566 9124
= 17628 17629
+ 869 8
+ 869 1
+ 5 17632
= 17631 17633
all 17634
spec 34 9118 2293
spec 17635 8771 17636
spec 17630 16995 17637
subst 17620 17621 17458 17627 17638
refl 17616
law 17640
subst 17619 17615 17458 17639 17641
+ 17607 1
+ 17 9124
= 17643 17644
spec 14682 9118 14683
spec 17645 17610 17646
subst 17614 17616 17459 17642 17647
* 51 9266
* 17 9266
+ 17649 17650
* 51 17607
* 112 17607
+ 17652 17653
= 17654 1
+ 9266 17650
+ 17607 17653
= 17657 17643
= 17653 1
+ 69 17129
* 112 9123
+ 514 17661
= 17662 1
+ 8771 17129
+ 9566 17661
= 17665 16696
= 17661 1
* 8771 112
spec 16765 112 16766
* 514 127
= 17670 4715
refl 17139
law 17672
subst 17671 69 8771 16896 17673
= 1 17670
spec 17037 112 17038
subst 17675 17139 17129 17676 17673
subst 17667 17139 17668 17674 17677
subst 17667 17668 16995 17669 17678
refl 17664
law 17680
subst 17666 17129 16995 17679 17681
+ 1 17661
= 17662 17683
refl 17660
law 17685
subst 17684 69 8771 16896 17686
subst 17663 17664 17610 17682 17687
* 112 25
+ 514 458
= 17689 17690
spec 15585 5 15586
spec 17691 9118 17692
subst 17659 17660 17610 17688 17693
refl 17656
law 17695
subst 17658 17650 17610 17694 17696
+ 1 17653
= 17654 17698
= 17652 1
+ 387 16801
* 51 9123
+ 4054 17702
= 17703 1
+ 5 16801
+ 17 17702
= 17706 25
spec 56 9118 2293
refl 17705
law 17709
subst 17707 16801 9118 17708 17710
+ 1 17702
= 17703 17712
refl 17701
law 17714
subst 17713 387 5 4112 17715
subst 17704 17705 9266 17711 17716
spec 16147 9118 16153
subst 17700 17701 9266 17717 17718
refl 17651
law 17720
subst 17699 17649 9266 17719 17721
subst 17655 17656 17611 17697 17722
spec 17588 9266 17589
subst 17609 17651 17611 17723 17724
subst 17609 17611 17459 17648 17725
* 10835 9083
* 9269 9043
= 17728 16227
refl 17727
law 17730
subst 17729 9083 9266 9329 17731
* 1 9043
= 17446 17733
refl 17440
law 17735
subst 17734 168 10835 10878 17736
subst 17448 17727 17606 17732 17737
subst 17448 17606 17459 17726 17738
subst 17448 17459 17450 17605 17739
subst 17448 17450 12273 17456 17740
subst 17447 17440 12273 17741 17736
* 13726 1
= 17743 17320
= 1 17443
= 17443 1
* 658 261
* 17747 12273
* 665 238
* 17749 13726
* 1 13726
= 17750 17751
spec 8786 261 8787
refl 17748
law 17754
subst 17752 17747 12273 17753 17755
= 1 17750
* 17749 1
* 665 249
= 17758 17759
spec 8813 261 8814
spec 17760 12273 17761
subst 17757 17748 17441 17762 17755
subst 17746 17748 17262 17756 17763
refl 17441
law 17765
subst 17745 17441 17262 17764 17766
refl 17263
law 17768
subst 17744 17262 17441 17767 17769
subst 17445 12273 17440 17742 17770
* 9043 1
* 12826 17772
* 17446 2172
= 17773 17774
* 12872 59
* 246 2381
= 17776 17777
all 17778
* 4814 59
* 1016 70
= 17780 17781
all 17782
all 17783
spec 520 168 2293
spec 17784 658 17785
spec 17779 9083 17786
spec 17775 17303 17787
subst 17439 17442 17263 17771 17788
refl 17324
law 17790
subst 17438 17324 17263 17789 17791
refl 17318
law 17793
subst 17437 17263 17324 17792 17794
subst 17323 17326 17309 17435 17795
+ 17315 1
= 17316 17797
refl 17314
law 17799
subst 17798 17261 17264 2293 17800
subst 17317 17318 17309 17796 17801
+ 17296 1
* 13727 17803
+ 17315 17413
= 17804 17805
* 17285 8
+ 17286 17419
= 17807 17808
all 17809
spec 74 12274 2293
spec 17810 17304 17811
spec 17806 1 17812
subst 17312 17314 17309 17802 17813
mp 17310 17311 17814
intro 17815
mp 17302 17306 17816
intro 17817
mp 17294 2293 17818
intro 17819
gen 17820
mp 17267 17283 17821
intro 17822
dne 17823
mp 17260 2293 17824
intro 17825
gen 17826
mp 17197 17251 17827
intro 17828
dne 17829
mp 17194 2293 17830
intro 17831
gen 17832
mp 233 2293 17833
intro 17834
dne 17835
intro 17836
intro 17837
intro 17838
intro 17839
gen 17840
gen 17841
gen 17842
gen 17843
mp 562 17184 17844
intro 17845
* 10039 69
= 17847 1
* 112 83
* 112 69
* 127 17850
= 17851 1
* 112 15684
* 146 148
= 1 17854
spec 10074 70 10080
refl 516
law 17857
subst 17855 516 17853 17856 17858
= 17851 1413
= 17850 1
* 17 148
= 1 17862
= 17862 1
= 17862 70
refl 15684
law 17866
subst 17865 70 1364 16751 17867
subst 17864 17127 16991 17148 17868
subst 17863 15684 16991 17869 17867
* 17 64
= 17485 1
* 1 69
= 17494 59
refl 17873
law 17875
subst 17874 69 8771 16896 17876
* 1364 5
spec 16743 5 16744
* 70 5
= 17502 1364
refl 17880
law 17882
subst 17881 70 1364 16751 17883
= 1 17502
spec 10062 5 16756
subst 17885 17880 17871 17886 17883
subst 17872 17880 17878 17884 17887
subst 17872 17878 17873 17879 17888
subst 17872 17873 16991 17877 17889
= 17850 458
refl 83
law 17892
subst 17891 59 64 16724 17893
subst 17861 17871 16991 17890 17894
subst 17861 16991 15684 17870 17895
refl 17849
law 17897
subst 17860 83 15684 17896 17898
subst 17852 17853 516 17859 17899
spec 16063 59 16064
subst 17848 17849 516 17900 17901
gen 17902
gen 17903
gen 17904
gen 17905
mp 521 17846 17906
intro 17907
spec 503 1 2293
mp 449 17909 2293
* 168 1
* 17 16632
s 17912
= 17911 17913
imp 17914 89
all 17915
imp 17916 89
s 59
* 6 17918
= 17919 507
spec 17915 17918 2293
s 64
* 193 17922
* 1 1
* 1 17924
s 17925
= 17923 17926
subst 1509 5 193 2293 3712
* 6 5
s 17929
* 12509 17930
= 17931 1
+ 17924 17925
+ 17924 17933
+ 17924 17934
+ 1 17935
+ 1 17936
+ 1 17937
+ 51 17938
+ 51 17939
* 193 193
* 193 17941
s 17942
* 6 6
* 6 17944
s 17945
= 1 17946
= 17946 1
+ 17939 51
+ 505 506
+ 505 17950
+ 505 17951
+ 5 17952
+ 5 17953
+ 5 17954
+ 51 17955
+ 17956 51
= 17957 1
+ 17938 51
+ 51 17959
+ 17955 51
+ 51 17961
= 17962 356
= 17961 1
+ 51 17937
+ 1 17965
spec 16183 17937 16185
+ 17937 51
+ 1 17968
+ 17954 51
+ 5 17970
= 17971 8
= 17970 1
+ 51 17936
+ 1 17974
spec 16183 17936 16185
+ 17936 51
+ 1 17977
+ 17953 51
+ 5 17979
= 17980 8
= 17979 1
+ 51 17935
+ 1 17983
spec 16183 17935 16185
+ 17935 51
+ 1 17986
+ 17952 51
+ 5 17988
= 17989 8
= 17988 1
+ 51 17934
+ 17924 17992
+ 505 356
+ 505 1
+ 51 17995
= 17994 17996
+ 16632 8
+ 16632 1
+ 5 17999
= 17998 18000
all 18001
spec 34 17924 2293
spec 18002 51 18003
spec 17997 17934 18004
+ 17934 51
+ 17924 18006
+ 17951 51
+ 505 18008
= 18009 17995
= 18008 1
+ 51 17933
+ 17924 18012
spec 17997 17933 18004
+ 17933 51
+ 17924 18015
+ 17950 51
+ 505 18017
= 18018 17995
= 18017 1
+ 51 17925
+ 17924 18021
spec 17997 17925 18004
+ 17925 51
+ 17924 18024
+ 506 51
+ 505 18026
= 18027 17995
+ 506 1
+ 1 506
= 18029 18030
spec 15 17925 2293
spec 18031 51 18032
refl 18025
law 18034
subst 18028 18024 18021 18033 18035
+ 17950 1
+ 505 18029
= 18037 18038
+ 16632 5
+ 18040 1
= 18041 17998
all 18042
spec 23 17924 2293
spec 18043 17925 18044
spec 18039 51 18045
subst 18020 18025 18022 18036 18046
subst 18020 18022 18012 18023 18047
refl 18016
law 18049
subst 18019 18015 18012 18048 18050
+ 17951 1
+ 505 18037
= 18052 18053
spec 18043 17933 18044
spec 18054 51 18055
subst 18011 18016 18013 18051 18056
subst 18011 18013 17992 18014 18057
refl 18007
law 18059
subst 18010 18006 17992 18058 18060
+ 17952 1
+ 505 18052
= 18062 18063
spec 18043 17934 18044
spec 18064 51 18065
subst 17991 18007 17993 18061 18066
subst 17991 17993 17983 18005 18067
refl 17987
law 18069
subst 17990 17986 17983 18068 18070
+ 17953 1
+ 5 18062
= 18072 18073
spec 22 17935 14724
spec 18074 51 18075
subst 17982 17987 17984 18071 18076
subst 17982 17984 17974 17985 18077
refl 17978
law 18079
subst 17981 17977 17974 18078 18080
+ 17954 1
+ 5 18072
= 18082 18083
spec 22 17936 14724
spec 18084 51 18085
subst 17973 17978 17975 18081 18086
subst 17973 17975 17965 17976 18087
refl 17969
law 18089
subst 17972 17968 17965 18088 18090
+ 17955 1
+ 5 18082
= 18092 18093
spec 22 17937 14724
spec 18094 51 18095
subst 17964 17969 17966 18091 18096
subst 17964 17966 17939 17967 18097
refl 17960
law 18099
subst 17963 17959 17939 18098 18100
+ 17956 1
+ 51 18092
= 18102 18103
spec 16679 17938 16680
spec 18104 51 18105
subst 17958 17960 17940 18101 18106
s 17939
= 1 17957
+ 17939 0
s 18110
+ 17956 0
s 18112
= 18113 193
add0 17939
law 18115
refl 18111
law 18117
subst 18114 18110 17939 18116 18118
addS 17939 0
law 18120
subst 17958 18111 18108 18119 18121
refl 17949
law 18123
subst 18109 17949 18108 18122 18124
= 17946 193
= 17945 1
+ 1 17924
+ 1 18128
+ 51 18129
* 356 18130
+ 5 505
+ 5 18132
+ 51 18133
* 4085 18134
= 18135 1
+ 1 17934
+ 18130 18137
+ 5 17951
+ 18134 18139
= 18140 1
+ 18129 18137
+ 51 18142
+ 18133 18139
+ 51 18144
= 18145 356
= 18144 1
+ 18128 18137
+ 1 18148
+ 18132 18139
+ 5 18150
= 18151 8
= 18150 1
+ 17924 18137
+ 1 18154
+ 505 18139
+ 5 18156
= 18157 8
+ 505 8
+ 5 17995
= 18159 18160
spec 18002 1 18003
spec 18161 17934 18162
refl 18155
law 18164
subst 18158 18154 17936 18163 18165
+ 18132 1
= 18167 18160
spec 22 17924 14724
spec 18168 18137 18169
subst 18153 18155 17937 18166 18170
refl 18149
law 18172
subst 18152 18148 17937 18171 18173
+ 18133 1
+ 5 18167
= 18175 18176
spec 22 18128 14724
spec 18177 18137 18178
subst 18147 18149 17938 18174 18179
refl 18143
law 18181
subst 18146 18142 17938 18180 18182
+ 18134 1
+ 51 18175
= 18184 18185
spec 16679 18129 16680
spec 18186 18137 18187
subst 18141 18143 17939 18183 18188
* 51 18130
* 1 18130
+ 18190 18191
* 51 18134
* 5 18134
+ 18193 18194
= 18195 1
+ 18130 18191
+ 18134 18194
= 18198 18184
= 18194 1
* 1 18129
+ 52 18201
* 5 18133
+ 14775 18203
= 18204 1
+ 1 18201
+ 5 18203
= 18207 8
= 18203 1
* 1 18128
+ 17924 18210
* 5 18132
+ 505 18212
= 18213 17995
* 5 8
+ 505 59
= 18215 18216
spec 73 1 14828
spec 18217 17924 18218
refl 18211
law 18220
subst 18214 18210 17933 18219 18221
spec 18217 18128 18218
subst 18209 18211 17934 18222 18223
refl 18206
law 18225
subst 18208 18201 17934 18224 18226
+ 1 18203
= 18204 18228
refl 18202
law 18230
subst 18229 52 1 14836 18231
subst 18205 18206 18137 18227 18232
spec 14843 18129 14844
subst 18200 18202 18137 18233 18234
refl 18197
law 18236
subst 18199 18191 18137 18235 18237
+ 1 18194
= 18195 18239
= 18193 1
* 51 18129
+ 16798 18242
* 51 18133
+ 16798 18244
= 18245 1
+ 51 18242
+ 51 18244
= 18248 356
= 18244 1
* 51 18128
+ 55 18251
* 51 18132
+ 387 18253
= 18254 1
+ 1 18251
+ 5 18253
= 18257 8
= 18253 1
* 51 17924
+ 55 18260
* 51 505
+ 387 18262
= 18263 1
+ 1 18260
+ 5 18262
= 18266 8
spec 56 17924 2293
refl 18265
law 18269
subst 18267 18260 17924 18268 18270
+ 1 18262
= 18263 18272
refl 18261
law 18274
subst 18273 55 1 8405 18275
subst 18264 18265 18128 18271 18276
spec 16151 1 16152
spec 16150 17924 18278
subst 18259 18261 18128 18277 18279
refl 18256
law 18281
subst 18258 18251 18128 18280 18282
+ 1 18253
= 18254 18284
refl 18252
law 18286
subst 18285 55 1 8405 18287
subst 18255 18256 18129 18283 18288
spec 16150 18128 18278
subst 18250 18252 18129 18289 18290
refl 18247
law 18292
subst 18249 18242 18129 18291 18293
+ 1 18244
= 18245 18295
refl 18243
law 18297
subst 18296 16798 51 16813 18298
subst 18246 18247 18130 18294 18299
spec 16820 18129 16821
subst 18241 18243 18130 18300 18301
refl 18192
law 18303
subst 18240 18190 18130 18302 18304
subst 18196 18197 18138 18238 18305
spec 9295 1 9296
spec 9294 18130 18307
subst 18136 18192 18138 18306 18308
subst 18136 18138 17939 18189 18309
* 356 17941
* 4085 17944
= 18312 9292
= 17944 1
* 356 356
* 4085 4085
= 18316 1
+ 356 18128
spec 16678 18128 17238
* 1 356
+ 16818 18320
* 51 4085
* 5 4085
+ 18322 18323
= 18324 1
+ 356 18320
+ 4085 18323
= 18327 16677
= 18323 1
+ 52 17924
+ 14775 505
+ 1 505
= 18331 18332
refl 18330
law 18334
subst 18333 52 1 14836 18335
spec 14843 1 14844
subst 18329 18330 18128 18336 18337
refl 18326
law 18339
subst 18328 18320 18128 18338 18340
+ 1 18323
= 18324 18342
= 18322 1
+ 16798 387
= 18345 1
+ 51 55
+ 51 387
= 18348 356
refl 18347
law 18350
subst 18349 55 1 8405 18351
+ 1 387
= 18345 18353
refl 16819
law 18355
subst 18354 16798 51 16813 18356
subst 18346 18347 356 18352 18357
spec 16820 1 16821
subst 18344 16819 356 18358 18359
refl 18321
law 18361
subst 18343 16818 356 18360 18362
subst 18325 18326 18318 18341 18363
spec 9294 356 18307
subst 18317 18321 18318 18364 18365
subst 18317 18318 18130 18319 18366
* 356 193
* 4085 6
= 18369 9292
refl 18368
law 18371
subst 18370 193 356 8483 18372
* 1 6
= 17944 18374
refl 17941
law 18376
subst 18375 193 356 8483 18377
subst 18314 18368 18315 18373 18378
subst 18314 18315 18130 18367 18379
refl 18311
law 18381
subst 18313 17941 18130 18380 18382
* 1 17944
= 17945 18384
refl 17942
law 18386
subst 18385 193 356 8483 18387
subst 18127 18311 18131 18383 18388
subst 18127 18131 17939 18310 18389
refl 17943
law 18391
subst 18126 17942 17939 18390 18392
subst 17948 18108 17949 18125 18393
subst 17948 17949 17940 18107 18394
subst 17947 17943 17940 18395 18392
+ 51 356
+ 51 18128
* 18397 18398
+ 51 4085
+ 51 18132
* 18400 18401
= 18402 1
+ 1 18137
+ 51 18404
+ 18398 18405
+ 5 18139
+ 51 18407
+ 18401 18408
= 18409 1
+ 18128 18405
+ 51 18411
+ 18132 18408
+ 51 18413
= 18414 356
= 18413 1
+ 17924 18405
+ 1 18417
+ 505 18408
+ 5 18419
= 18420 8
= 18419 1
+ 17924 18404
+ 51 18423
+ 505 18407
+ 51 18425
= 18426 356
= 18425 1
spec 18161 18137 18162
subst 18428 18155 17937 18166 18429
refl 18424
law 18431
subst 18427 18423 17937 18430 18432
spec 17997 18404 18004
subst 18422 18424 17965 18433 18434
refl 18418
law 18436
subst 18421 18417 17965 18435 18437
spec 18168 18405 18169
subst 18416 18418 17966 18438 18439
subst 18416 17966 17939 17967 18440
refl 18412
law 18442
subst 18415 18411 17939 18441 18443
+ 18401 1
+ 51 18167
= 18445 18446
spec 16679 18128 16680
spec 18447 18405 18448
subst 18410 18412 17940 18444 18449
* 51 18398
* 356 18398
+ 18451 18452
* 51 18401
* 4085 18401
+ 18454 18455
= 18456 1
+ 18398 18452
+ 18401 18455
= 18459 18445
= 18455 1
+ 1 17933
+ 18398 18462
+ 5 17950
+ 18401 18464
= 18465 1
+ 18128 18462
+ 51 18467
+ 18132 18464
+ 51 18469
= 18470 356
= 18469 1
+ 17924 18462
+ 1 18473
+ 505 18464
+ 5 18475
= 18476 8
spec 18161 17933 18162
refl 18474
law 18479
subst 18477 18473 18137 18478 18480
spec 18168 18462 18169
subst 18472 18474 18404 18481 18482
refl 18468
law 18484
subst 18471 18467 18404 18483 18485
spec 18447 18462 18448
subst 18466 18468 18405 18486 18487
* 1 18398
+ 18451 18489
* 5 18401
+ 18454 18491
= 18492 1
+ 18398 18489
+ 18401 18491
= 18495 18445
= 18491 1
+ 52 18210
+ 14775 18212
= 18499 1
+ 1 18210
+ 5 18212
= 18502 8
refl 18501
law 18504
subst 18503 18210 17933 18219 18505
+ 1 18212
= 18499 18507
refl 18498
law 18509
subst 18508 52 1 14836 18510
subst 18500 18501 18462 18506 18511
spec 14843 18128 14844
subst 18497 18498 18462 18512 18513
refl 18494
law 18515
subst 18496 18489 18462 18514 18516
+ 1 18491
= 18492 18518
= 18454 1
+ 16798 18251
+ 16798 18253
= 18522 1
+ 51 18251
+ 51 18253
= 18525 356
refl 18524
law 18527
subst 18526 18251 18128 18280 18528
= 18522 18284
refl 18521
law 18531
subst 18530 16798 51 16813 18532
subst 18523 18524 18398 18529 18533
spec 16820 18128 16821
subst 18520 18521 18398 18534 18535
refl 18490
law 18537
subst 18519 18451 18398 18536 18538
subst 18493 18494 18463 18517 18539
spec 9294 18398 18307
subst 18461 18490 18463 18540 18541
subst 18461 18463 18405 18488 18542
refl 18458
law 18544
subst 18460 18452 18405 18543 18545
+ 1 18455
= 18456 18547
refl 18453
law 18549
subst 18548 18451 18398 18536 18550
subst 18457 18458 18406 18546 18551
* 18400 1
+ 55 9292
= 18553 18554
spec 9295 356 9296
spec 18555 18398 18556
subst 18403 18453 18406 18552 18557
subst 18403 18406 17940 18450 18558
* 193 1
s 18560
* 18397 18561
* 18400 17930
= 18563 18553
= 17930 1
+ 18128 51
+ 18132 51
= 18567 1
+ 51 17924
+ 1 18569
spec 16183 17924 16185
+ 17924 51
+ 1 18572
+ 505 51
+ 5 18574
= 18575 8
= 17995 18332
spec 15 17924 2293
spec 18577 51 18578
refl 18573
law 18580
subst 18576 18572 18569 18579 18581
spec 18168 51 18169
subst 18568 18573 18570 18582 18583
subst 18568 18570 18398 18571 18584
s 18128
= 1 18567
+ 18128 0
s 18588
+ 18132 0
s 18590
= 18591 193
add0 18128
law 18593
refl 18589
law 18595
subst 18592 18588 18128 18594 18596
addS 18128 0
law 18598
subst 18568 18589 18586 18597 18599
refl 18566
law 18601
subst 18587 18566 18586 18600 18602
= 17930 193
= 17929 1
* 356 1
* 4085 5
= 18607 1
+ 55 17924
+ 387 505
= 18610 18332
refl 18609
law 18612
subst 18611 55 1 8405 18613
spec 9294 1 18307
subst 18608 18609 18128 18614 18615
= 17929 64
refl 18560
law 18618
subst 18617 193 356 8483 18619
subst 18605 18606 18128 18616 18620
refl 18561
law 18622
subst 18604 18560 18128 18621 18623
subst 18565 18586 18566 18603 18624
subst 18565 18566 18398 18585 18625
refl 18562
law 18627
subst 18564 18561 18398 18626 18628
* 1 17930
= 17931 18630
s 193
= 12509 1
+ 356 51
+ 4085 51
= 18635 1
+ 51 8457
+ 51 4088
= 18638 356
refl 18637
law 18640
subst 18639 8457 356 8459 18641
spec 16678 51 17238
subst 18636 18637 18397 18642 18643
s 356
= 1 18635
+ 356 0
s 18647
+ 4085 0
s 18649
= 18650 193
add0 356
law 18652
refl 18648
law 18654
subst 18651 18647 356 18653 18655
addS 356 0
law 18657
subst 18636 18648 18645 18656 18658
refl 18634
law 18660
subst 18646 18634 18645 18659 18661
= 12509 193
refl 18632
law 18664
subst 18663 193 356 8483 18665
subst 18633 18645 18634 18662 18666
subst 18633 18634 18397 18644 18667
* 18632 18561
refl 18669
law 18670
subst 18631 18632 18397 18668 18671
subst 17932 18562 18399 18629 18672
subst 17932 18399 17940 18559 18673
subst 17932 17940 17943 18396 18674
subst 17927 193 5 17928 18675
mp 17920 17921 18676
intro 18677
mp 17917 2293 18678
intro 18679
gen 18680
mp 196 17910 18681
intro 18682
dne 18683
intro 18684
gen 18685
mp 513 17908 18686
intro 18687
spec 198 1 2293
mp 449 4601 2293
mp 3415 18690 4608
intro 18691
mp 192 18689 18692
intro 18693
gen 18694
mp 504 18688 18695
intro 18696
= 8 261
imp 18698 89
all 18699
imp 18700 89
imp 18701 488
imp 449 18702
all 18703
imp 18704 492
imp 18705 89
imp 18706 89
imp 449 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 500 18712
all 18713
imp 5043 488
imp 449 18715
all 18716
imp 18717 200
imp 18718 89
imp 18719 89
imp 449 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
ind 500
= 59 168
imp 18727 89
all 18728
imp 18729 89
imp 5043 18730
imp 449 18731
all 18732
imp 102 89
imp 18733 18734
imp 18735 89
imp 18736 89
imp 360 18737
imp 18738 89
spec 18723 193 2293
mp 360 2293 17199
= 356 0
imp 18742 89
all 18743
imp 18744 89
spec 181 0 2293
spec 4210 1 4211
spec 4209 0 18747
mp 449 18748 2293
mp 5043 18749 2293
mp 18745 18746 18750
intro 18751
dne 18752
intro 18753
intro 18754
gen 18755
mp 18733 2293 18756
mp 102 18757 14093
intro 18758
mp 18736 18741 18759
intro 18760
mp 18739 18740 18761
intro 18762
mp 18725 18726 18763
= 8 238
imp 18765 89
all 18766
imp 18767 89
imp 18768 488
imp 449 18769
all 18770
imp 707 89
imp 18771 18772
imp 18773 89
imp 18774 89
imp 449 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
* 5 168
= 356 18781
imp 18782 89
all 18783
imp 18784 89
* 17 261
= 59 18786
imp 18787 89
all 18788
imp 18789 89
imp 18701 18790
imp 449 18791
all 18792
= 113 18781
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 18793 18798
imp 18799 89
imp 18800 89
imp 18785 18801
imp 18802 89
spec 18778 18374 2293
= 356 168
imp 18805 89
all 18806
imp 18807 89
spec 455 6 4758
mp 449 18809 2293
spec 360 5 2293
mp 18808 18810 18811
mp 18785 2293 18812
imp 3297 89
= 70 112
imp 18815 89
all 18816
imp 18817 89
= 70 148
imp 18819 89
all 18820
imp 18821 89
imp 18818 18822
spec 469 1 2293
spec 468 5 18824
spec 18823 168 18825
imp 529 577
imp 449 18827
spec 18828 1 2293
mp 449 18829 2293
spec 471 17 16515
spec 209 168 16513
mp 18701 18832 2293
mp 18814 18833 2293
mp 278 18831 18834
mp 484 18830 18835
mp 488 18826 18836
mp 18790 2293 18837
intro 18838
= 64 18781
spec 18788 5 2293
= 1364 18786
subst 3398 1 168 2293 3407
* 1 261
= 266 18844
spec 66 168 2293
spec 18845 5 18846
subst 18842 168 1 18843 18847
mp 18840 18841 18848
intro 18849
mp 18790 2293 18850
intro 18851
mp 18814 18839 18852
intro 18853
dne 18854
intro 18855
intro 18856
gen 18857
mp 18793 2293 18858
= 8 18781
imp 18860 89
all 18861
imp 18862 89
spec 4644 1 4645
spec 14254 18374 18864
mp 121 18865 2293
spec 479 1 2293
spec 478 6 18867
mp 18808 18868 18811
mp 18863 18866 18869
mp 18797 18859 18870
intro 18871
mp 18800 18813 18872
intro 18873
mp 18803 18804 18874
intro 18875
intro 18876
mp 121 2293 2293
intro 18878
intro 18879
mp 493 2293 18880
intro 18881
dne 18882
mp 121 18877 18883
intro 18884
mp 491 2293 2293
intro 18886
intro 18887
mp 493 2293 18888
intro 18889
dne 18890
mp 491 18885 18891
intro 18892
mp 494 2293 2293
intro 18894
intro 18895
mp 496 2293 18896
intro 18897
dne 18898
mp 494 18893 18899
intro 18900
mp 496 2293 13430
intro 18902
dne 18903
mp 449 18901 18904
intro 18905
mp 497 18906 2293
mp 18780 2293 18907
intro 18908
gen 18909
mp 499 2293 18910
intro 18911
dne 18912
intro 18913
gen 18914
mp 18714 18764 18915
gen 18916
mp 502 18697 18917
intro 18918
+ 14778 1
= 18920 69
imp 18921 89
all 18922
imp 18923 89
= 25 14778
imp 18925 89
all 18926
imp 18927 89
= 113 15572
imp 18929 89
all 18930
imp 18931 89
+ 15572 1
= 18933 5
imp 18934 89
all 18935
imp 18936 89
imp 18937 121
imp 18932 18938
spec 14255 14775 14256
spec 18939 59 18940
= 5 14775
imp 4671 121
spec 110 5 2293
spec 18943 14775 18944
= 1 14778
refl 14775
law 18947
subst 18946 14775 5 10610 18948
mp 18942 18945 18949
mp 18928 18941 18950
= 18933 148
imp 18952 89
all 18953
imp 18954 89
imp 449 18955
imp 16339 18956
= 147 4159
imp 18958 89
all 18959
imp 18960 89
imp 108 18961
imp 4842 18962
all 18963
= 4124 148
imp 18965 89
all 18966
imp 18967 89
imp 108 18968
imp 7405 18969
all 18970
all 18971
spec 157 5 2293
spec 18972 5 18973
spec 18964 51 18974
spec 18957 1 18975
mp 4166 18976 4222
mp 449 18977 2293
mp 18924 18951 18978
intro 18979
gen 18980
gen 18981
mp 480 18919 18982
intro 18983
+ 4092 1
= 18985 4088
imp 18986 89
all 18987
imp 18988 89
= 10911 18
imp 18990 89
all 18991
imp 18992 89
imp 18993 1314
all 18994
spec 166 5 2293
spec 18995 1 18996
spec 164 51 18997
= 169 4088
imp 18999 89
all 19000
imp 19001 89
= 18985 168
imp 19003 89
all 19004
imp 19005 89
+ 9301 1
= 19007 261
imp 19008 89
all 19009
imp 19010 89
= 19007 5
imp 19012 89
all 19013
imp 19014 89
imp 3485 19015
imp 19011 19016
+ 9306 1
= 19018 17
imp 19019 89
all 19020
imp 19021 89
= 19018 5
imp 19023 89
all 19024
imp 19025 89
imp 108 19026
imp 19022 19027
all 19028
spec 125 4088 2293
spec 19029 6 19030
spec 19017 8457 19031
= 4088 6
imp 4094 19015
spec 110 4088 2293
spec 19034 6 19035
subst 3297 6 4085 4119 3299
subst 4094 4085 6 19037 4091
mp 19033 19036 19038
mp 19006 19032 19039
= 7 4088
imp 19041 89
all 19042
imp 19043 89
imp 186 3485
imp 3289 19045
spec 4049 193 4051
spec 19046 8457 19047
mp 173 19048 2293
= 193 8457
spec 8452 8457 8453
subst 8460 8457 356 8459 8474
subst 8451 356 8457 19052 8483
mp 19050 19051 19053
mp 19044 19049 19054
mp 19002 19040 19055
mp 18989 18998 19056
intro 19057
gen 19058
gen 19059
mp 473 18984 19060
intro 19061
= 1413 514
imp 19063 89
all 19064
imp 19065 89
* 112 64
= 19067 69
spec 19064 64 2293
* 127 8771
= 19070 1
* 458 5
* 4159 17
= 19073 1364
refl 19072
law 19075
subst 19074 458 17 2293 19076
= 1 19073
spec 10785 5 10786
subst 19078 19072 19067 19079 19076
subst 19071 19072 69 19077 19080
mp 19068 19069 19081
intro 19082
mp 19066 2293 19083
intro 19084
gen 19085
mp 461 2293 19086
intro 19087
dne 19088
intro 19089
gen 19090
gen 19091
gen 19092
mp 470 19062 19093
intro 19094
+ 16798 1
= 19096 69
imp 19097 89
all 19098
imp 19099 89
= 356 16798
imp 19101 89
all 19102
imp 19103 89
= 19096 5
imp 19105 89
all 19106
imp 19107 89
imp 19108 449
imp 19104 19109
spec 4210 16798 4211
spec 19110 59 19111
= 51 16798
= 51 1
imp 19114 449
spec 110 51 2293
spec 19115 16798 19116
= 1 16798
refl 16798
law 19119
subst 19118 16798 51 16813 19120
mp 19113 19117 19121
mp 19104 19112 19122
= 19096 148
imp 19124 89
all 19125
imp 19126 89
imp 449 19127
imp 639 19128
= 14312 4159
imp 19130 89
all 19131
imp 19132 89
imp 108 19133
imp 525 19134
all 19135
spec 14327 5 14328
spec 19136 51 19137
spec 19129 1 19138
mp 445 19139 2293
mp 449 19140 2293
mp 19100 19123 19141
intro 19142
intro 19143
gen 19144
gen 19145
mp 457 19095 19146
intro 19147
= 51 394
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 392 19153
imp 19154 89
= 51 300
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 298 19160
imp 19161 89
s 4050
+ 19163 1
= 19164 411
imp 19165 89
all 19166
imp 19167 89
+ 416 4050
= 51 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 19162 19176
imp 405 19177
all 19178
all 19179
imp 19155 89
imp 19180 19181
imp 19182 89
imp 19183 89
imp 19155 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
spec 438 51 2293
s 16798
= 386 19191
imp 19192 89
all 19193
imp 19194 89
* 1 19191
+ 19196 51
= 51 19197
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19195 19202
imp 19203 89
* 168 51
s 19205
= 7 19206
imp 19207 89
all 19208
imp 19209 89
* 1 19206
+ 19211 5
= 51 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19210 19217
imp 19218 89
+ 9138 1
* 409 51
s 19221
= 19220 19222
imp 19223 89
all 19224
imp 19225 89
* 1 19222
+ 19227 9118
= 51 19228
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
imp 19226 19233
imp 19234 89
imp 19219 19235
imp 405 19236
all 19237
all 19238
imp 19204 89
imp 19239 19240
imp 19241 89
imp 19242 89
imp 19204 19243
imp 19244 89
spec 19187 51 2293
+ 385 0
= 19247 19191
spec 19193 0 2293
= 19247 1
+ 51 51
= 1 19191
= 19191 1
= 1 19251
= 19251 1
+ 51 0
s 19256
= 19257 193
add0 51
law 19259
refl 19257
law 19261
subst 19258 19256 51 19260 19262
addS 51 0
law 19264
subst 19255 19257 385 19263 19265
refl 19251
law 19267
subst 19254 19251 385 19266 19268
= 19191 193
refl 19191
law 19271
subst 19270 16798 51 16813 19272
subst 19253 385 19251 19269 19273
subst 19252 19191 19251 19274 19272
+ 19251 0
add0 19251
law 19277
= 19247 8462
refl 19247
law 19280
subst 19279 385 19251 19269 19281
subst 19250 19276 19251 19278 19282
subst 19250 19251 19191 19275 19283
mp 19248 19249 19284
intro 19285
mp 19195 2293 19286
* 0 19191
+ 19288 51
= 51 19289
spec 19199 0 2293
= 1 19289
= 19289 1
+ 0 51
spec 3 51 2293
= 19289 8457
= 19288 1
* 0 19251
spec 49 19251 2293
= 19288 48
refl 19288
law 19301
subst 19300 19191 19251 19274 19302
subst 19297 19298 0 19299 19303
refl 19289
law 19305
subst 19296 19288 0 19304 19306
subst 19293 19294 51 19295 19307
subst 19292 19289 51 19308 19306
mp 19290 19291 19309
intro 19310
mp 19201 19287 19311
intro 19312
mp 19204 2293 19313
mp 19239 2293 13524
mp 19204 19315 19313
intro 19316
mp 19242 19314 19317
intro 19318
mp 19245 19246 19319
intro 19320
mp 19189 19190 19321
intro 19322
gen 19323
mp 441 19148 19324
intro 19325
imp 316 89
all 19327
+ 616 5
= 19329 17
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 340 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
* 193 5
spec 372 19340 2293
spec 19339 17 19341
imp 5060 89
spec 5059 1 2293
= 19329 240
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 340 19349
imp 19350 89
imp 19351 348
* 542 1
+ 19353 5
= 19354 658
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 5064 19359
imp 19360 89
imp 19361 5073
all 19362
= 309 665
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 298 19368
imp 19369 89
imp 19370 5083
all 19371
all 19372
spec 377 112 2293
spec 19373 17 19374
spec 19363 5 19375
spec 19352 1 19376
mp 316 19377 2293
mp 307 19344 19378
intro 19379
mp 19343 2293 19380
intro 19381
gen 19382
mp 19328 19342 19383
intro 19384
dne 19385
gen 19386
gen 19387
gen 19388
mp 384 19326 19389
intro 19390
mp 298 2293 2293
intro 19392
intro 19393
mp 315 2293 19394
intro 19395
dne 19396
mp 298 2293 19397
mp 313 2293 2293
intro 19399
intro 19400
mp 315 2293 19401
intro 19402
dne 19403
spec 331 1 2293
+ 14201 17
= 19406 42
= 616 328
spec 66 294 2293
spec 19408 1 19409
refl 309
law 19411
subst 19407 308 299 19410 19412
= 1 19406
subst 19414 309 127 2293 19412
subst 8831 309 300 19413 19415
mp 301 19405 19416
intro 19417
mp 333 2293 19418
intro 19419
gen 19420
mp 312 19404 19421
intro 19422
dne 19423
mp 304 19398 19424
intro 19425
intro 19426
gen 19427
gen 19428
gen 19429
gen 19430
mp 378 19391 19431
intro 19432
= 279 168
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 278 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 371 19443
all 19444
+ 17911 5
= 19446 0
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
imp 8271 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
ind 371
+ 58 0
= 19458 0
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 360 19463
imp 19464 89
spec 19454 0 2293
* 193 0
+ 19467 0
= 19468 0
spec 19460 0 2293
* 6 0
+ 19471 0
= 19472 1
mul0 193
law 19474
add0 19467
law 19476
subst 19473 19467 0 19475 19477
mp 19469 19470 19478
intro 19479
mp 19462 18741 19480
intro 19481
mp 19465 19466 19482
intro 19483
mp 19456 19457 19484
+ 249 5
= 19486 261
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 2935 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
mp 365 2293 2293
intro 19497
intro 19498
mp 367 2293 19499
intro 19500
dne 19501
+ 17367 5
= 19503 238
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 5342 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
= 6 261
imp 19514 89
= 1961 238
imp 19516 89
all 19517
imp 19518 89
+ 249 168
= 19520 261
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 19519 19525
imp 19526 89
spec 19511 6 2293
imp 4081 89
= 3775 5
imp 19530 89
all 19531
imp 19532 89
imp 19529 19533
imp 3485 19534
spec 210 6 2293
spec 19535 261 19536
mp 13468 19537 2293
mp 19515 19538 2293
mp 19519 2293 19539
+ 266 6
= 19541 168
spec 19522 1 2293
+ 246 168
= 19544 1
s 279
+ 246 17
s 19547
= 19548 193
refl 19546
law 19550
subst 19549 279 17 2293 19551
addS 266 5
law 19553
subst 19545 19546 168 19552 19554
mp 19542 19543 19555
intro 19556
mp 19524 19540 19557
intro 19558
mp 19527 19528 19559
intro 19560
mp 19513 2293 19561
intro 19562
+ 249 0
= 19564 261
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 14301 19569
imp 19570 89
spec 19511 0 2293
spec 360 112 2293
mp 14301 2293 19573
* 261 193
+ 19575 0
= 19576 168
spec 19566 193 2293
* 238 6
+ 19579 0
= 19580 1
+ 266 261
+ 246 238
= 19583 1
+ 64 1
+ 64 168
= 19585 19586
= 1 238
subst 3297 6 261 2293 3299
subst 19588 261 6 19589 6060
+ 58 6
refl 19591
law 19592
subst 19587 6 261 19590 19593
subst 19584 19541 168 19555 19594
mulS 261 1
law 19596
add0 19575
law 19598
subst 19581 19575 19582 19597 19599
subst 19581 19582 168 19595 19600
mp 19577 19578 19601
intro 19602
mp 19568 19574 19603
intro 19604
mp 19571 19572 19605
intro 19606
mp 19513 2293 19607
intro 19608
mp 19515 19563 19609
intro 19610
dne 19611
mp 19513 2293 19612
intro 19613
gen 19614
mp 364 19502 19615
intro 19616
dne 19617
intro 19618
mp 278 2293 2293
intro 19620
intro 19621
mp 367 2293 19622
intro 19623
dne 19624
mp 278 19619 19625
mp 19496 2293 19626
intro 19627
gen 19628
mp 370 2293 19629
intro 19630
dne 19631
intro 19632
gen 19633
mp 19445 19485 19634
gen 19635
mp 373 19433 19636
intro 19637
imp 97 360
spec 175 0 2293
spec 19639 1 19640
mp 97 19641 4656
gen 19642
mp 361 19638 19643
intro 19644
+ 616 17
= 19646 240
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
imp 327 19651
imp 19652 89
+ 14353 112
= 19654 658
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 14182 19659
imp 19660 89
+ 14353 5
= 19662 658
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 5170 19667
imp 19668 89
imp 19669 4671
imp 19661 19670
+ 14365 17
= 19672 665
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 13589 19677
imp 19678 89
+ 14365 5
= 19680 665
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 6114 19685
imp 19686 89
imp 19687 104
imp 19679 19688
all 19689
= 267 762
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 265 19695
imp 19696 89
= 279 762
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
imp 278 19702
imp 19703 89
imp 19704 104
imp 19697 19705
all 19706
all 19707
spec 291 127 2293
spec 19708 293 19709
spec 19690 5 19710
spec 19671 1 19711
imp 5179 19669
+ 14387 5
= 19714 665
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 664 19719
imp 19720 89
imp 674 19721
all 19722
= 762 300
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 298 19728
imp 19729 89
= 309 762
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 298 19735
imp 19736 89
imp 19730 19737
all 19738
all 19739
spec 320 127 2293
spec 19740 112 19741
spec 19723 17 19742
spec 19713 5 19743
mp 336 19744 2293
mp 19653 19712 19745
spec 19713 1 19743
mp 348 19747 2293
mp 19351 19746 19748
intro 19749
intro 19750
gen 19751
gen 19752
gen 19753
gen 19754
gen 19755
mp 355 19645 19756
intro 19757
mp 306 2293 19394
intro 19759
dne 19760
mp 298 2293 19761
spec 19648 1 2293
= 19406 1
subst 19764 300 127 14125 19413
mp 310 19763 19765
intro 19766
mp 19650 2293 19767
intro 19768
gen 19769
mp 303 14116 19770
intro 19771
dne 19772
mp 313 19762 19773
intro 19774
intro 19775
gen 19776
gen 19777
gen 19778
gen 19779
mp 321 19758 19780
intro 19781
imp 251 89
all 19783
= 247 19547
= 9302 10862
imp 19786 7184
= 10842 13
imp 19788 7210
all 19789
spec 46 112 2293
spec 19790 17 19791
spec 19787 246 19792
+ 4814 127
= 19794 1
= 658 1
+ 17367 112
+ 4814 112
= 19797 19798
imp 484 4671
imp 121 19800
spec 214 5 2293
spec 19801 1 19802
= 737 241
imp 19804 89
all 19805
imp 19806 89
= 239 861
imp 19808 89
all 19809
imp 19810 89
+ 1016 112
= 19812 658
+ 17367 127
= 19814 658
imp 19815 204
imp 19813 19816
imp 19811 19817
= 2212 1281
imp 19819 89
all 19820
imp 19821 89
+ 1169 127
= 19823 665
* 861 1
+ 19825 240
= 19826 665
imp 19827 204
imp 19824 19828
imp 19822 19829
all 19830
= 2948 2132
imp 19832 89
all 19833
imp 19834 89
+ 1282 240
= 19836 762
* 1281 1
+ 19838 17
= 19839 762
imp 19840 204
imp 19837 19841
imp 19835 19842
all 19843
all 19844
= 239 2341
imp 19846 89
all 19847
imp 19848 89
+ 2133 112
= 19850 795
* 2132 1
+ 19852 17
= 19853 795
imp 19854 204
imp 19851 19855
imp 19849 19856
all 19857
all 19858
all 19859
= 247 1234
= 250 1234
imp 19862 204
imp 19861 19863
imp 245 19864
all 19865
all 19866
all 19867
all 19868
spec 259 240 2293
spec 19869 127 19870
spec 19860 17 19871
spec 19845 112 19872
spec 19831 1 19873
spec 19818 5 19874
mp 19807 19875 2293
mp 251 19876 2293
mp 248 19877 2293
mp 108 19803 19878
= 2212 861
imp 19880 89
all 19881
imp 19882 89
= 19794 658
= 19797 658
imp 19885 484
imp 19884 19886
imp 19883 19887
= 2948 1281
imp 19889 89
all 19890
imp 19891 89
+ 1169 240
= 19893 665
+ 19825 127
= 19895 665
imp 19896 204
imp 19894 19897
imp 19892 19898
all 19899
= 2959 2132
imp 19901 89
all 19902
imp 19903 89
+ 1282 658
= 19905 762
imp 19906 19841
imp 19904 19907
all 19908
all 19909
spec 19860 112 19871
spec 19910 17 19911
spec 19900 5 19912
spec 19888 1 19913
mp 245 19914 2293
mp 248 19915 2293
mp 251 19916 2293
mp 204 19879 19917
subst 1509 5 1 19918 3712
subst 3398 1 5 19919 3407
refl 19547
law 19921
subst 19799 5 1 19920 19922
= 1 19812
refl 250
law 19925
subst 19924 250 240 2293 19926
subst 19796 250 19547 19923 19927
subst 19795 240 19547 19928 2293
mp 19785 19793 19929
mp 7123 2293 19930
intro 19931
gen 19932
mp 19784 2293 19933
intro 19934
dne 19935
mp 37 2293 19936
intro 19937
gen 19938
mp 270 2293 19939
intro 19940
dne 19941
intro 19942
mp 283 2293 2293
intro 19944
intro 19945
mp 285 2293 19946
intro 19947
dne 19948
mp 283 19943 19949
intro 19950
mp 285 2293 19622
intro 19952
dne 19953
mp 278 19951 19954
intro 19955
mp 286 19956 2293
intro 19957
mp 271 2293 2293
intro 19959
intro 19960
mp 273 2293 19961
intro 19962
dne 19963
mp 271 19958 19964
intro 19965
mp 265 2293 2293
intro 19967
intro 19968
mp 273 2293 19969
intro 19970
dne 19971
mp 265 19966 19972
intro 19973
mp 274 19974 2293
intro 19975
intro 19976
gen 19977
gen 19978
gen 19979
gen 19980
mp 292 19782 19981
intro 19982
s 19794
+ 19984 1
= 19985 19794
imp 19986 89
all 19987
imp 19988 89
spec 181 247 2293
+ 19812 1
= 19991 19794
imp 19992 89
all 19993
imp 19994 89
= 19985 19812
imp 19996 89
all 19997
imp 19998 89
+ 11651 240
s 20000
+ 20001 1
+ 9349 127
= 20002 20003
imp 20004 89
all 20005
imp 20006 89
+ 20003 1
= 20008 5
imp 20009 89
all 20010
imp 20011 89
= 20002 5
imp 20013 89
all 20014
imp 20015 89
imp 20012 20016
imp 20007 20017
* 1281 127
+ 20019 658
s 20020
+ 20021 1
= 20022 17
imp 20023 89
all 20024
imp 20025 89
= 20022 5
imp 20027 89
all 20028
imp 20029 89
imp 108 20030
imp 20026 20031
all 20032
s 247
spec 125 20034 2293
spec 20033 250 20035
spec 20018 247 20036
+ 4814 241
+ 20038 1
= 20039 19812
imp 20040 89
all 20041
imp 20042 89
= 19985 20038
imp 20044 89
all 20045
imp 20046 89
+ 11651 861
= 20002 20048
imp 20049 89
all 20050
imp 20051 89
+ 20048 1
= 20053 5
imp 20054 89
all 20055
imp 20056 89
imp 20057 20016
imp 20052 20058
spec 20033 19583 20035
spec 20059 250 20060
+ 4814 238
+ 20062 1
= 20063 20038
imp 20064 89
all 20065
imp 20066 89
= 19985 20062
imp 20068 89
all 20069
imp 20070 89
+ 11651 241
= 20002 20072
imp 20073 89
all 20074
imp 20075 89
+ 20072 1
= 20077 5
imp 20078 89
all 20079
imp 20080 89
imp 20081 20016
imp 20076 20082
+ 246 261
spec 20033 20084 20035
spec 20083 19583 20085
= 20034 20084
= 19984 1
imp 20088 20016
spec 110 20034 2293
spec 20089 20084 20090
= 1 20062
addS 246 112
law 20093
refl 20084
law 20095
subst 20092 20084 20034 20094 20096
mp 20087 20091 20097
mp 20071 20086 20098
+ 4814 1
= 20100 4814
imp 20101 89
all 20102
imp 20103 89
+ 11651 1
= 20105 11651
imp 20106 89
all 20107
imp 20108 89
+ 11651 5
= 20077 20110
imp 20111 89
all 20112
imp 20113 89
imp 2216 20114
imp 20109 20115
+ 20019 1
= 20117 20019
imp 20118 89
all 20119
imp 20120 89
+ 20019 17
+ 20122 1
+ 20019 5
= 20123 20124
imp 20125 89
all 20126
imp 20127 89
imp 108 20128
imp 20121 20129
all 20130
+ 12669 1
= 20132 112
imp 20133 89
all 20134
imp 20135 89
+ 12669 17
+ 20137 1
= 20138 135
imp 20139 89
all 20140
imp 20141 89
imp 108 20142
imp 20136 20143
all 20144
all 20145
spec 144 246 2293
spec 20146 246 20147
spec 20131 261 20148
spec 20116 238 20149
spec 92 246 2293
mp 20104 20150 20151
mp 245 20152 2293
mp 20067 20099 20153
mp 20047 20061 20154
+ 1016 1
= 20156 19812
imp 20157 89
all 20158
imp 20159 89
= 20039 1016
imp 20161 89
all 20162
imp 20163 89
= 20053 9349
imp 20165 89
all 20166
imp 20167 89
= 9350 5
imp 20169 89
all 20170
imp 20171 89
imp 20172 20057
imp 20168 20173
+ 20019 1281
+ 20175 1
= 20176 17
imp 20177 89
all 20178
imp 20179 89
= 20176 5
imp 20181 89
all 20182
imp 20183 89
imp 108 20184
imp 20180 20185
all 20186
spec 125 19583 2293
spec 20187 249 20188
spec 20174 250 20189
* 241 168
+ 20191 1
= 20192 1016
imp 20193 89
all 20194
imp 20195 89
= 20039 20191
imp 20197 89
all 20198
imp 20199 89
* 861 261
= 20053 20201
imp 20202 89
all 20203
imp 20204 89
+ 20201 1
= 20206 5
imp 20207 89
all 20208
imp 20209 89
imp 20210 20057
imp 20205 20211
spec 20187 19579 20188
spec 20212 249 20213
= 19583 19579
= 20038 1
imp 20216 20057
spec 110 19583 2293
spec 20217 19579 20218
= 1 20191
mulS 238 5
law 20221
refl 19579
law 20223
subst 20220 19579 19583 20222 20224
mp 20215 20219 20225
mp 20200 20214 20226
= 20206 1169
imp 20228 89
all 20229
imp 20230 89
imp 3485 20231
imp 11650 20232
= 2959 1281
imp 20234 89
all 20235
imp 20236 89
= 9359 1282
imp 20238 89
all 20239
imp 20240 89
imp 108 20241
imp 20237 20242
all 20243
= 12568 112
imp 20245 89
all 20246
imp 20247 89
* 2132 17
+ 20249 1
= 20250 148
imp 20251 89
all 20252
imp 20253 89
imp 108 20254
imp 20248 20255
all 20256
all 20257
spec 157 238 2293
spec 20258 238 20259
spec 20244 6 20260
spec 20233 1 20261
mp 3878 20262 11684
mp 186 20263 2293
mp 20196 20227 20264
mp 20164 20190 20265
= 250 250
spec 20158 17 2293
mp 20267 20268 19926
intro 20269
mp 20160 20266 20270
mp 20043 20155 20271
mp 19999 20037 20272
= 250 247
= 19812 1
imp 20275 20012
spec 110 250 2293
spec 20276 247 20277
= 1 19794
refl 247
law 20280
subst 20279 247 240 2293 20281
subst 20275 240 247 20282 2293
mp 20274 20278 20283
mp 19995 20273 20284
mp 19989 19990 20285
intro 20286
imp 204 89
spec 236 1 2293
spec 235 5 20289
mp 20288 20290 2293
mp 186 20287 20291
intro 20292
dne 20293
intro 20294
intro 20295
intro 20296
gen 20297
gen 20298
gen 20299
gen 20300
gen 20301
gen 20302
mp 260 19983 20303
intro 20304
imp 3398 89
spec 209 5 16513
imp 492 484
spec 206 5 2293
spec 20308 1 20309
mp 200 20310 2293
mp 204 20307 20311
spec 18943 1 18944
subst 3398 1 5 2293 3407
mp 104 20313 20314
mp 108 2293 20315
intro 20316
mp 20306 20312 20317
intro 20318
gen 20319
gen 20320
mp 237 20305 20321
intro 20322
imp 117 89
= 221 220
= 220 10024
imp 20326 4809
imp 17204 20327
= 10024 221
imp 20329 1699
imp 1314 20330
all 20331
spec 226 5 2293
spec 20332 17 20333
spec 20328 1 20334
imp 18772 529
spec 206 17 2293
spec 20336 5 20337
mp 20324 20338 2293
mp 540 20335 20339
* 112 6
= 1 20341
refl 220
law 20343
subst 20342 220 221 2293 20344
mp 20325 20340 20345
subst 1509 5 17 20346 3712
mp 37 2293 20347
intro 20348
= 10024 220
imp 20350 7123
imp 132 20351
* 127 193
= 20353 221
= 127 5
imp 20354 20355
imp 3161 20356
all 20357
spec 226 17 2293
spec 20358 5 20359
spec 20352 1 20360
mp 117 20361 2293
mp 222 20362 2293
mp 37 2293 20363
intro 20364
mp 20324 20349 20365
intro 20366
dne 20367
intro 20368
gen 20369
gen 20370
gen 20371
mp 230 20323 20372
intro 20373
= 18374 0
= 127 128
= 1 9311
refl 9309
law 20378
subst 20377 9309 112 9315 20379
subst 20376 0 1 4608 20380
subst 6499 113 17 2293 20381
intro 20382
= 19585 0
= 15409 0
imp 20385 191
spec 218 64 2293
spec 20386 1 20387
+ 8771 5
= 20389 1
= 1 18781
mulS 1 5
law 20392
refl 18374
law 20394
subst 20391 18374 19585 20393 20395
subst 20390 18374 0 2293 20396
mp 20384 20388 20397
mp 191 20383 20398
intro 20399
+ 20341 18374
+ 20341 0
= 20401 20402
+ 1 18781
= 20404 8462
= 18781 0
imp 20405 20406
+ 1 18786
= 20408 13
= 18786 5
imp 20409 20410
all 20411
spec 46 18374 2293
spec 20412 0 20413
spec 20407 20341 20414
* 127 168
+ 20416 18781
= 20417 1
* 113 6
* 10910 168
= 20420 1
* 17 6
* 112 168
= 20423 1
+ 20416 0
= 1 20425
add0 20341
law 20427
refl 20402
law 20429
subst 20426 20402 20341 20428 20430
= 1 20416
refl 20341
law 20433
subst 20432 20341 20422 2293 20434
subst 20424 20341 20402 20431 20435
* 1 168
= 20420 20437
refl 20419
law 20439
subst 20438 113 17 2293 20440
subst 20421 20422 20402 20436 20441
+ 9118 112
+ 64 20443
+ 1 20444
= 1 20420
* 10862 4085
+ 5 127
* 20448 10835
= 20449 1
+ 1 64
+ 20451 20443
+ 17462 1
+ 5 15409
= 20453 20454
spec 22 64 14724
spec 20455 20443 20456
* 1 4085
* 112 4085
+ 20458 20459
* 5 10835
* 127 10835
+ 20461 20462
= 20463 1
+ 20451 20459
+ 17462 20462
= 20466 20453
= 20462 1
+ 112 9118
spec 9303 9118 9304
+ 15572 148
* 127 51
+ 20472 146
= 20473 1
+ 112 148
+ 127 146
= 20476 128
refl 20475
law 20478
subst 20477 148 9118 9132 20479
= 20473 9283
spec 53 112 2293
refl 20471
law 20483
subst 20481 15572 112 20482 20484
subst 20474 20475 20469 20480 20485
* 127 356
+ 20472 1413
= 20487 20488
spec 17529 51 17530
spec 20489 5 20490
subst 20468 20471 20469 20486 20491
subst 20468 20469 20443 20470 20492
refl 20465
law 20494
subst 20467 20459 20443 20493 20495
+ 1 20462
= 20463 20497
= 20461 1
+ 52 64
+ 14775 8771
+ 1 8771
= 20501 20502
refl 20500
law 20504
subst 20503 52 1 14836 20505
spec 14843 5 14844
subst 20499 20500 20451 20506 20507
refl 20460
law 20509
subst 20498 20458 20451 20508 20510
subst 20464 20465 20452 20496 20511
* 20448 1
+ 59 1413
= 20513 20514
spec 79 112 14854
spec 20515 4085 20516
subst 20450 20460 20452 20512 20517
subst 20450 20452 20445 20457 20518
* 10862 6
* 20448 168
= 20521 20513
refl 20520
law 20523
subst 20522 6 4085 4119 20524
spec 9303 1 9304
subst 20438 113 10862 20526 20440
subst 20421 20520 20447 20525 20527
subst 20421 20447 20445 20519 20528
subst 20446 20419 20445 20529 20440
+ 20443 20451
+ 9123 127
+ 20532 17462
= 20533 1
+ 64 112
+ 1 20535
+ 9118 20536
+ 8771 127
+ 5 20538
+ 9123 20539
= 20540 1
+ 9118 20535
+ 1 20542
+ 9123 20538
+ 5 20544
= 20545 8
+ 9123 15409
+ 8771 9124
= 20547 20548
spec 17635 64 17636
spec 20549 112 20550
refl 20543
law 20552
subst 20546 20542 20444 20551 20553
spec 17635 1 17636
spec 16666 20535 20555
subst 20541 20543 20445 20554 20556
+ 112 20451
+ 9118 20558
+ 127 17462
+ 9123 20560
= 20561 9124
= 20560 1
+ 112 64
+ 1 20564
+ 127 8771
+ 5 20566
= 20567 8
spec 9303 64 9304
refl 20565
law 20570
subst 20568 20564 20535 20569 20571
spec 10894 64 15179
subst 20563 20565 20536 20572 20573
refl 20559
law 20575
subst 20562 20558 20536 20574 20576
+ 20532 1
+ 9123 128
= 20578 20579
+ 869 5
+ 20581 1
= 20582 17631
all 20583
spec 23 9118 2293
spec 20584 112 20585
spec 20580 20451 20586
subst 20534 20559 20537 20577 20587
subst 20534 20537 20445 20557 20588
+ 20443 18374
+ 20532 18781
= 20591 20578
= 18781 1
= 18781 59
subst 20594 6 4085 4119 20395
subst 20593 20458 20451 20508 20595
refl 20590
law 20597
subst 20592 18374 20451 20596 20598
= 20417 20404
= 20416 1
= 20416 1413
subst 20602 6 4085 4119 20434
subst 20601 20459 20443 20493 20603
refl 20401
law 20605
subst 20600 20341 20443 20604 20606
subst 20418 20590 20531 20599 20607
subst 20418 20531 20445 20589 20608
subst 20418 20445 20419 20530 20609
subst 20418 20419 20402 20442 20610
mp 20403 20415 20611
mp 20375 20400 20612
mp 7123 2293 20613
intro 20614
gen 20615
mp 116 2293 20616
intro 20617
dne 20618
intro 20619
intro 20620
gen 20621
gen 20622
gen 20623
mp 227 20374 20624
intro 20625
+ 5 193
= 20627 0
= 193 0
imp 20628 20629
imp 217 20630
all 20631
= 8462 0
imp 20633 1562
ind 217
mp 20634 20635 8002
= 9 0
nz 8
law 20638
s 18
= 20640 1
+ 17 6
= 1 20642
addS 5 1
law 20644
refl 20627
law 20646
subst 20643 20627 9 20645 20647
subst 20641 20627 0 2293 20648
mp 20637 20639 20649
intro 20650
dne 20651
intro 20652
intro 20653
gen 20654
mp 20632 20636 20655
gen 20656
mp 219 20626 20657
intro 20658
spec 4049 1 4051
spec 8299 5 20660
spec 12496 1 12497
mp 108 20662 2293
mp 187 20663 2293
mp 186 20661 20664
mp 204 20665 2293
mp 13505 13506 20666
intro 20667
dne 20668
intro 20669
intro 20670
gen 20671
gen 20672
mp 215 20659 20673
intro 20674
mp 192 18689 2293
spec 1442 1 2293
+ 238 5
= 20678 1
= 1 133
refl 135
law 20681
subst 20680 135 17 2293 20682
subst 1749 17 135 20683 11284
= 20678 128
+ 51 10862
+ 112 193
+ 127 6
= 1 20688
= 20688 1
+ 127 4085
= 20691 1
+ 51 10910
= 20693 356
refl 10890
law 20695
subst 20694 113 10862 20526 20696
+ 127 356
+ 51 128
= 20698 20699
spec 15171 51 15172
spec 20700 1 20701
subst 20692 10890 20686 20697 20702
= 20688 128
refl 20687
law 20705
subst 20704 193 356 8483 20706
subst 20690 10889 20686 20703 20707
subst 20689 20687 20686 20708 20706
+ 9269 1
+ 9271 5
= 20711 1
+ 9271 1
= 20713 20699
spec 16679 112 16680
spec 20714 1 20715
subst 20712 10890 20686 20697 20716
= 20678 13
refl 737
law 20719
subst 20718 261 9269 9325 20720
subst 20679 20710 20686 20717 20721
subst 20679 20686 20687 20709 20722
subst 20685 193 5 17928 20723
subst 20679 135 17 20684 20724
mp 8294 20677 20725
intro 20726
mp 1444 2293 20727
intro 20728
gen 20729
mp 196 20676 20730
intro 20731
dne 20732
mp 8297 2293 20733
intro 20734
= 112 113
subst 20736 0 1 4608 10647
subst 5314 25 5 2293 20737
mp 37 2293 20738
intro 20739
dne 20740
mp 8297 2293 20741
intro 20742
mp 192 20735 20743
intro 20744
dne 20745
mp 8297 2293 20746
intro 20747
gen 20748
mp 107 2293 20749
intro 20750
dne 20751
intro 20752
intro 20753
gen 20754
gen 20755
mp 211 20675 20756
intro 20757
imp 186 89
= 8 168
imp 20760 89
all 20761
imp 20762 89
imp 20759 20763
all 20764
imp 206 20765
all 20766
imp 97 89
imp 20768 5043
all 20769
ind 206
mp 97 2293 4656
intro 20772
dne 20773
intro 20774
gen 20775
mp 20770 20771 20776
= 25 261
imp 20778 89
all 20779
imp 20780 89
spec 175 1 2293
spec 174 17 20782
spec 20336 1 2293
imp 707 3293
spec 175 17 2293
spec 20785 1 20786
mp 121 20787 2293
subst 2930 193 5 17928 20788
mp 8297 2293 20789
intro 20790
mp 492 20784 20791
mp 484 20783 20792
subst 18768 193 5 17928 20793
mp 20781 2293 20794
intro 20795
gen 20796
mp 196 20676 20797
intro 20798
dne 20799
mp 20763 2293 20800
intro 20801
spec 97 6 2293
subst 18701 0 1 4608 20803
mp 20763 2293 20804
intro 20805
mp 192 20802 20806
intro 20807
dne 20808
intro 20809
gen 20810
intro 20811
gen 20812
mp 20767 20777 20813
mp 207 20758 20814
intro 20815
imp 20629 89
= 6 193
imp 20818 89
all 20819
imp 20820 89
imp 20817 20821
imp 198 20822
all 20823
= 0 193
imp 20825 89
all 20826
imp 20827 89
imp 1571 20828
ind 198
dne 7893
intro 20831
mp 20829 20830 20832
= 193 193
spec 20819 1 2293
refl 193
law 20836
mp 20834 20835 20837
intro 20838
intro 20839
intro 20840
gen 20841
mp 20824 20833 20842
mp 199 20816 20843
intro 20844
mp 186 20661 2293
spec 110 1 2293
spec 109 5 20847
subst 1509 5 1 2293 3712
mp 3398 20848 20849
mp 204 20846 20850
mp 13505 13506 20851
intro 20852
intro 20853
gen 20854
gen 20855
mp 190 20845 20856
intro 20857
nz 1
law 20859
= 20627 4095
+ 1 6
= 20862 8462
= 6 0
imp 20863 20864
+ 1 168
= 20866 13
= 168 5
imp 20867 20868
all 20869
spec 46 193 2293
spec 20870 0 20871
spec 20865 5 20872
= 20642 1
= 1 4097
refl 4095
law 20876
subst 20875 4095 5 4101 20877
subst 17217 5 4095 20878 2293
+ 17 4085
= 20880 1
+ 17 356
= 20882 17226
spec 15015 51 15016
spec 20883 1 20884
subst 20881 16182 17214 17224 20885
= 20642 25
subst 20887 193 356 8483 20647
subst 20874 16181 17214 20886 20888
subst 20874 17214 7 17236 20889
subst 20874 7 4095 20879 20890
mp 20861 20873 20891
mp 20629 20860 20892
mp 89 2293 20893
intro 20894
gen 20895
mp 179 2293 20896
intro 20897
dne 20898
intro 20899
gen 20900
mp 182 20858 20901
intro 20902
spec 3287 1 2293
+ 261 5
= 20905 193
= 1 135
refl 25
law 20908
subst 20907 25 5 2293 20909
subst 1509 5 25 20910 3712
= 20905 1
+ 51 42
s 25
s 135
= 1 20915
= 20915 1
+ 42 51
+ 5 112
+ 20919 51
= 20920 1
+ 1 10835
spec 16183 17 16185
+ 1 4092
+ 5 9301
= 20925 8
refl 20924
law 20927
subst 20926 4092 10835 10865 20928
+ 20919 1
= 20930 15013
spec 22 17 14724
spec 20931 51 20932
subst 20921 20924 20922 20929 20933
subst 20921 20922 20913 20923 20934
s 42
= 1 20920
+ 42 0
s 20938
+ 20919 0
s 20940
= 20941 193
add0 42
law 20943
refl 20939
law 20945
subst 20942 20938 42 20944 20946
addS 42 0
law 20948
subst 20921 20939 20936 20947 20949
refl 20918
law 20951
subst 20937 20918 20936 20950 20952
= 20915 193
spec 10863 1 10864
refl 20914
law 20956
subst 20954 25 42 20955 20957
subst 20917 20936 20918 20953 20958
subst 20917 20918 20913 20935 20959
subst 20916 20914 20913 20960 20957
+ 9269 5
= 20962 1
+ 51 135
= 20964 356
refl 17226
law 20966
subst 20965 25 42 20955 20967
= 20710 10890
spec 16679 17 16680
spec 20969 1 20970
subst 20963 17226 20913 20968 20971
= 20905 13
refl 169
law 20974
subst 20973 168 10835 10878 20975
subst 20912 17225 20913 20972 20976
subst 20912 20913 20914 20961 20977
subst 20906 25 5 20911 20978
mp 170 20904 20979
intro 20980
mp 3289 2293 20981
intro 20982
gen 20983
mp 107 2293 20984
intro 20985
dne 20986
intro 20987
gen 20988
gen 20989
mp 176 20903 20990
intro 20991
spec 130 1 2293
+ 113 5
= 20994 18
= 10911 113
= 10910 112
imp 20996 20997
= 12982 8
= 12981 5
imp 20999 21000
all 21001
spec 40 113 2293
spec 21002 17 21003
spec 20998 5 21004
+ 10910 17
= 21006 1
+ 1 20919
+ 133 5
= 1 21009
= 21009 1
+ 10830 5
= 21012 1
+ 5 10862
spec 32 112 15031
+ 17 10910
= 21016 25
refl 15013
law 21018
subst 21017 113 10862 20526 21019
+ 10830 1
+ 17 128
= 21021 21022
spec 14682 112 14683
spec 21023 1 21024
subst 21013 15013 21014 21020 21025
subst 21013 21014 21008 21015 21026
= 21009 13
spec 9303 5 9304
refl 159
law 21030
subst 21028 135 20919 21029 21031
subst 21011 20930 21008 21027 21032
subst 21010 159 21008 21033 21031
+ 10862 5
+ 20448 17
= 21036 1
+ 1 135
+ 5 133
= 21039 8
refl 21038
law 21041
subst 21040 135 20919 21029 21042
+ 20448 1
= 21044 10893
spec 22 112 14724
spec 21045 5 21046
subst 21037 21038 21008 21043 21047
= 21006 42
refl 20994
law 21050
subst 21049 113 10862 20526 21051
subst 21007 21035 21008 21048 21052
subst 21007 21008 159 21034 21053
subst 21007 159 18 2293 21054
mp 20995 21005 21055
mp 114 20993 21056
intro 21057
mp 132 2293 21058
intro 21059
gen 21060
mp 162 2293 21061
intro 21062
dne 21063
intro 21064
gen 21065
gen 21066
gen 21067
mp 167 20992 21068
intro 21069
= 9210 146
imp 21071 89
all 21072
imp 21073 89
= 9222 1123
imp 21075 89
all 21076
imp 21077 89
+ 9118 1413
+ 1123 21079
= 21080 146
spec 21076 21079 2293
+ 9123 64
+ 9069 21083
= 21084 1043
= 1 14571
refl 621
law 21087
subst 21086 621 127 2293 21088
subst 1850 127 621 21089 14124
* 14571 5
+ 9123 21091
+ 9069 21092
* 14571 1
= 21093 21094
= 1 10910
refl 113
law 21097
subst 21096 113 17 2293 21098
subst 1749 17 113 21099 11284
= 21093 1
+ 9118 869
+ 4230 21102
+ 64 21103
* 621 113
* 14571 10910
= 1 21106
= 21106 1
+ 5 240
* 21109 10862
+ 17 658
* 21111 20448
= 21112 1
+ 64 9118
+ 4230 869
+ 21114 21115
+ 8771 9123
+ 922 11982
+ 21117 21118
= 21119 1
+ 9118 21115
+ 64 21121
+ 9123 21118
+ 8771 21123
= 21124 15409
+ 9123 14652
+ 922 9124
= 21126 21127
spec 17635 4230 17636
spec 21128 869 21129
refl 21122
law 21131
subst 21125 21121 21103 21130 21132
+ 21117 1
= 21134 20548
spec 15519 9118 15520
spec 21135 21115 21136
subst 21120 21122 21104 21133 21137
* 5 10862
* 240 10862
+ 21139 21140
* 17 20448
* 658 20448
+ 21142 21143
= 21144 1
+ 21114 21140
+ 21117 21143
= 21147 21134
= 21143 1
+ 1268 1123
+ 4167 9069
= 21151 1
+ 4230 1123
+ 922 9069
= 21154 14652
spec 15240 112 15241
refl 21153
law 21157
subst 21155 1123 869 21156 21158
+ 1 9069
= 21151 21160
refl 21150
law 21162
subst 21161 1268 4230 15242 21163
subst 21152 21153 21115 21159 21164
* 658 8
+ 4167 1643
= 21166 21167
* 665 8
+ 4175 2172
= 21169 21170
all 21171
spec 74 240 2293
spec 21172 1 21173
spec 21168 112 21174
subst 21149 21150 21115 21165 21175
refl 21146
law 21177
subst 21148 21140 21115 21176 21178
+ 1 21143
= 21144 21180
= 21142 1
+ 59 9118
+ 69 9123
= 21184 9125
refl 21183
law 21186
subst 21185 59 64 16724 21187
spec 14792 1 14793
spec 72 112 21189
subst 21182 21183 21114 21188 21190
refl 21141
law 21192
subst 21181 21139 21114 21191 21193
subst 21145 21146 21116 21179 21194
* 21111 1
+ 70 1643
= 21196 21197
* 135 1
+ 458 59
= 21199 21200
all 21201
spec 80 5 2293
spec 21202 240 21203
spec 21198 10862 21204
subst 21113 21141 21116 21195 21205
subst 21113 21116 21104 21138 21206
* 21109 113
* 21111 10910
= 21209 21196
refl 21208
law 21211
subst 21210 113 10862 20526 21212
* 1 10910
= 21106 21214
spec 14884 5 14885
refl 21105
law 21217
subst 21215 621 21109 21216 21218
subst 21108 21208 21110 21213 21219
subst 21108 21110 21104 21207 21220
subst 21107 21105 21104 21221 21218
+ 4230 9118
+ 64 21223
+ 869 21224
+ 922 9123
+ 8771 21226
+ 11982 21227
= 21228 1
+ 869 21223
+ 64 21230
+ 11982 21226
+ 8771 21232
= 21233 15409
= 21232 1
+ 869 9118
+ 4230 21236
+ 11982 9123
+ 922 21238
= 21239 14652
+ 11982 1
+ 1 11982
= 21241 21242
spec 15 869 2293
spec 21243 9118 21244
refl 21237
law 21246
subst 21240 21236 21102 21245 21247
+ 11982 14652
+ 922 21241
= 21249 21250
+ 12009 8
+ 12009 1
+ 5 21253
= 21252 21254
all 21255
spec 34 869 2293
spec 21256 4230 21257
spec 21251 9118 21258
subst 21235 21237 21103 21248 21259
refl 21231
law 21261
subst 21234 21230 21103 21260 21262
+ 11982 15409
+ 8771 21241
= 21264 21265
spec 21256 64 21257
spec 21266 21223 21267
subst 21229 21231 21104 21263 21268
* 621 1
+ 9118 21270
+ 869 21271
+ 11982 21092
= 21273 21241
= 21092 1
+ 64 4230
+ 9118 21276
+ 8771 922
+ 9123 21278
= 21279 1
+ 9118 4230
+ 64 21281
+ 9123 922
+ 8771 21283
= 21284 15409
spec 9126 4230 9127
refl 21282
law 21287
subst 21285 21281 21223 21286 21288
spec 20549 4230 20550
subst 21280 21282 21224 21289 21290
= 21092 9124
= 21091 1
* 21109 1
* 21111 5
= 21295 1
+ 59 1268
+ 69 4167
= 21298 1
+ 64 1268
+ 8771 4167
= 21301 15409
refl 21300
law 21303
subst 21302 1268 4230 15242 21304
= 21298 15246
refl 21297
law 21307
subst 21306 59 64 16724 21308
subst 21299 21300 21276 21305 21309
spec 21198 1 21204
subst 21296 21297 21276 21310 21311
= 21091 64
refl 21270
law 21314
subst 21313 621 21109 21216 21315
subst 21293 21294 21276 21312 21316
refl 21271
law 21318
subst 21292 21270 21276 21317 21319
subst 21275 21277 21224 21291 21320
refl 21272
law 21322
subst 21274 21271 21224 21321 21323
+ 1 21092
= 21093 21325
+ 1123 21271
refl 21327
law 21328
subst 21326 1123 869 21156 21329
subst 21101 21272 21225 21324 21330
subst 21101 21225 21104 21269 21331
subst 21101 21104 21105 21222 21332
subst 21095 113 17 21100 21333
subst 21085 621 127 21090 21334
mp 21081 21082 21335
intro 21336
mp 21078 2293 21337
intro 21338
gen 21339
mp 116 2293 21340
intro 21341
dne 21342
mp 21074 2293 21343
intro 21344
gen 21345
mp 131 2293 21346
intro 21347
dne 21348
intro 21349
intro 21350
gen 21351
gen 21352
gen 21353
gen 21354
mp 158 21070 21355
intro 21356
+ 10827 1
= 21358 133
imp 21359 89
all 21360
imp 21361 89
+ 1126 1
= 21363 10827
imp 21364 89
all 21365
imp 21366 89
+ 10827 8
= 21368 133
spec 21365 8 2293
+ 1126 18
= 21371 10862
+ 14571 1
= 21371 21373
= 21371 1
+ 5 10885
+ 1 21376
+ 621 113
+ 14571 10910
= 1 21379
= 21379 1
+ 21109 10862
+ 21111 20448
= 21383 1
+ 1 10885
+ 5 21385
spec 32 10885 15031
+ 240 10862
+ 5 21388
+ 658 20448
+ 17 21390
= 21391 25
= 21390 1
+ 1 10827
+ 5 1126
= 21395 8
spec 14884 112 14885
refl 21394
law 21398
subst 21396 10827 10885 21397 21399
+ 665 8
+ 5 2100
= 21401 21402
all 21403
spec 34 240 2293
spec 21404 1 21405
spec 10854 112 21406
subst 21393 21394 21385 21400 21407
refl 21389
law 21409
subst 21392 21388 21385 21408 21410
+ 21111 1
+ 17 1592
= 21412 21413
spec 14682 240 14683
spec 21414 10862 21415
subst 21384 21389 21386 21411 21416
subst 21384 21386 21377 21387 21417
+ 21109 113
+ 21111 10910
= 21420 21412
refl 21419
law 21422
subst 21421 113 10862 20526 21423
+ 1 10910
= 21379 21425
refl 21378
law 21427
subst 21426 621 21109 21216 21428
subst 21381 21419 21382 21424 21429
subst 21381 21382 21377 21418 21430
subst 21380 21378 21377 21431 21428
+ 10885 13
+ 127 658
+ 21434 14733
= 21435 1
+ 1 21109
+ 112 21437
+ 5 21111
+ 127 21439
= 21440 1
+ 112 21109
+ 1 21442
+ 127 21111
+ 5 21444
= 21445 8
+ 127 25
= 21447 21022
spec 15171 5 15172
spec 21448 240 21449
refl 21443
law 21451
subst 21446 21442 21376 21450 21452
spec 10894 21109 15179
subst 21441 21443 21377 21453 21454
+ 240 13
+ 112 21456
+ 658 14733
+ 127 21458
= 21459 128
= 21458 1
+ 1 621
+ 5 14571
= 21463 8
refl 21462
law 21465
subst 21464 621 21109 21216 21466
spec 10854 5 21406
subst 21461 21462 21437 21467 21468
refl 21457
law 21470
subst 21460 21456 21437 21469 21471
+ 21434 1
+ 127 1592
= 21473 21474
+ 621 1
= 21476 15168
all 21477
spec 23 112 2293
spec 21478 240 21479
spec 21475 13 21480
subst 21436 21457 21438 21472 21481
subst 21436 21438 21377 21455 21482
+ 10885 8
+ 21434 18
= 21485 21473
refl 21484
law 21487
subst 21486 8 13 14973 21488
+ 1 18
= 21371 21490
refl 21368
law 21492
subst 21491 10827 10885 21397 21493
subst 21375 21484 21433 21489 21494
subst 21375 21433 21377 21483 21495
subst 21375 21377 21378 21432 21496
subst 21374 113 17 21100 21497
subst 21372 621 127 21090 21498
mp 21369 21370 21499
intro 21500
mp 21367 2293 21501
intro 21502
gen 21503
mp 116 2293 21504
intro 21505
dne 21506
mp 21362 2293 21507
intro 21508
gen 21509
mp 131 2293 21510
intro 21511
dne 21512
intro 21513
intro 21514
gen 21515
gen 21516
gen 21517
gen 21518
mp 145 21357 21519
intro 21520
= 10892 17
spec 7403 8 2293
+ 240 18
= 21524 1
= 21524 13
= 1 12981
subst 21527 10910 112 2293 13099
subst 1756 112 10910 21528 8834
+ 1 20448
+ 12981 5
= 1 21531
= 21531 1
+ 13266 5
= 21534 1
+ 5 9302
spec 32 127 15031
+ 17 621
= 21538 25
spec 10843 1 10844
refl 10893
law 21541
subst 21539 128 9302 21540 21542
+ 13266 1
+ 17 1329
= 21544 21545
spec 14682 127 14683
spec 21546 1 21547
subst 21535 10893 21536 21543 21548
subst 21535 21536 21530 21537 21549
= 21531 13
spec 10843 5 10844
refl 10911
law 21553
subst 21551 10910 20448 21552 21554
subst 21533 21044 21530 21550 21555
subst 21532 10911 21530 21556 21554
+ 127 13
+ 240 14733
= 21559 1
+ 5 12981
= 21561 8
refl 21425
law 21563
subst 21562 10910 20448 21552 21564
spec 10855 1 10856
spec 15170 5 21566
subst 21560 21425 21530 21565 21567
= 21524 1329
refl 10892
law 21570
subst 21569 8 13 14973 21571
subst 21525 21558 21530 21568 21572
subst 21525 21530 10911 21557 21573
subst 21526 10910 112 21529 21574
subst 21525 113 17 21100 21575
mp 21522 21523 21576
intro 21577
mp 7405 2293 21578
intro 21579
gen 21580
mp 116 2293 21581
intro 21582
dne 21583
mp 1314 2293 21584
intro 21585
gen 21586
mp 116 2293 21587
intro 21588
dne 21589
intro 21590
intro 21591
gen 21592
gen 21593
gen 21594
mp 126 21521 21595
intro 21596
= 4095 1
spec 106 0 2293
= 4097 1
subst 21600 5 1 2293 4101
mp 21598 21599 21601
intro 21602
intro 21603
gen 21604
gen 21605
mp 111 21597 21606
intro 21607
= 8457 193
spec 100 51 2293
subst 4868 193 356 8483 20837
subst 8461 356 193 21611 8459
mp 21609 21610 21612
intro 21613
gen 21614
mp 103 21608 21615
intro 21616
spec 95 1 2293
spec 3 1 2293
mp 3 21618 21619
intro 21620
gen 21621
mp 98 21617 21622
intro 21623
= 8462 1
spec 90 0 2293
mp 21625 21626 8466
intro 21627
gen 21628
mp 93 21624 21629
intro 21630
* 69 193
* 17 221
= 21632 21633
imp 84 21634
all 21635
* 59 0
* 1 0
* 5 21638
= 21637 21639
ind 84
* 69 0
= 21642 1
* 5 0
= 4672 70
= 1 21644
mul0 1
law 21647
refl 21638
law 21649
subst 21646 21638 0 21648 21650
refl 21644
law 21652
subst 21645 0 21638 21651 21653
= 1 4672
mul0 5
law 21656
subst 21655 21644 0 21657 21653
subst 3415 21644 21639 21654 21658
mul0 59
law 21660
subst 21643 0 21639 21659 21661
mp 21640 21641 21662
* 514 6
= 21664 1
+ 82 69
* 514 5
+ 21667 514
= 21668 1
+ 83 69
+ 17850 514
= 21671 1
+ 59 5
* 17 21673
+ 69 17
* 112 21675
= 21676 458
= 1 20422
mulS 5 1
law 21679
refl 221
law 21681
subst 21678 221 21673 21680 21682
refl 21674
law 21684
subst 21677 21673 221 21683 21685
= 1 21676
+ 69 1
* 112 21688
+ 17850 458
= 21689 21690
spec 15585 59 15586
spec 21691 5 21692
subst 21687 21674 21670 21693 21685
subst 21672 21674 21633 21686 21694
= 21668 17020
refl 21666
law 21697
subst 21696 82 83 2293 21698
subst 21669 21670 21633 21695 21699
mulS 69 1
law 21701
subst 21665 21666 21633 21700 21702
intro 21703
gen 21704
mp 21636 21663 21705
gen 21706
gen 21707
mp 87 21631 21708
intro 21709
+ 112 17
* 21711 5
= 21712 1
* 1 18
* 5 21711
= 21715 1
+ 1364 64
+ 9118 8771
= 21718 1
+ 70 64
+ 148 8771
= 21721 4623
spec 66 1 2293
spec 65 5 21723
refl 21720
law 21725
subst 21722 64 59 21724 21726
= 21718 20502
spec 65 17 21723
refl 21717
law 21730
subst 21728 1364 70 21729 21731
subst 21719 21720 77 21727 21732
* 5 113
+ 9118 59
= 21734 21735
spec 73 17 14828
spec 21736 5 21737
subst 21716 21717 77 21733 21738
* 21711 1
* 1 21711
= 21740 21741
spec 66 18 2293
spec 21742 1 21743
subst 21713 21714 77 21739 21744
gen 21745
gen 21746
gen 21747
mp 81 21710 21748
intro 21749
* 17 20627
+ 69 220
= 21751 21752
imp 72 21753
all 21754
* 5 8462
+ 59 21644
= 21756 21757
ind 72
* 17 4095
= 21760 1
= 69 1
+ 59 0
+ 69 0
= 21764 21688
refl 21763
law 21766
subst 21765 0 21644 21658 21767
= 1 21764
add0 59
law 21770
subst 21769 21763 59 21771 21767
subst 21762 21763 21757 21768 21772
= 21760 70
refl 21756
law 21775
subst 21774 8462 1 8466 21776
subst 21761 59 21757 21773 21777
mp 21758 21759 21778
* 112 20642
= 21780 1
* 17 9
* 112 20640
= 21783 1
+ 68 17
* 112 18
+ 21786 112
= 21787 1
+ 71 17
+ 514 148
+ 21790 112
= 21791 1
+ 70 17
+ 69 21793
+ 148 112
+ 514 21795
+ 514 1
= 21796 21797
mulS 17 1
law 21799
subst 20342 220 21793 21800 20344
refl 21794
law 21802
subst 21798 21793 220 21801 21803
+ 21790 1
+ 514 4623
= 21805 21806
+ 10039 5
+ 21808 1
+ 10039 8
= 21809 21810
all 21811
spec 23 69 2293
spec 21812 70 21813
spec 21807 17 21814
subst 21792 21794 21752 21804 21815
= 21787 10862
refl 21785
law 21818
subst 21817 68 71 2293 21819
subst 21788 21789 21752 21816 21820
mulS 17 8
law 21822
subst 21784 21785 21752 21821 21823
= 21780 458
refl 21751
law 21826
subst 21825 20627 9 20645 21827
subst 21781 21782 21752 21824 21828
intro 21829
gen 21830
mp 21755 21779 21831
gen 21832
gen 21833
mp 75 21750 21834
intro 21835
= 221 19340
imp 65 21837
all 21838
= 21638 48
ind 65
= 21644 1
* 0 5
= 1 21843
spec 49 1 2293
refl 48
law 21846
subst 21844 48 0 21845 21847
subst 21842 0 48 21848 21648
mp 21840 21841 21849
= 20422 1
= 21675 1
+ 64 5
* 6 17
= 1 21854
spec 62 1 2293
spec 61 5 21856
refl 19340
law 21858
subst 21855 19340 21853 21857 21859
= 21675 42
refl 21673
law 21862
subst 21861 59 64 2293 21863
subst 21852 21853 19340 21860 21864
subst 21851 21673 19340 21865 21680
intro 21866
gen 21867
mp 21839 21850 21868
gen 21869
mp 67 21836 21870
intro 21871
* 6 193
+ 221 193
= 21873 21874
imp 61 21875
all 21876
+ 21638 0
= 19467 21878
ind 61
= 19471 1
+ 21644 0
= 1 21882
add0 21638
law 21884
refl 21878
law 21886
subst 21883 21878 21638 21885 21887
subst 3415 21638 21878 21888 21651
subst 21881 0 21878 21889 19475
mp 21879 21880 21890
* 168 6
= 21892 1
+ 17449 168
= 21894 1
+ 60 6
+ 69 5
+ 21897 168
= 21898 1
+ 60 5
s 21900
+ 21897 17
s 21902
= 21903 1
+ 21673 1
s 21905
+ 21675 5
s 21907
= 21908 1
+ 21673 193
+ 21675 6
= 21911 20862
refl 21910
law 21913
subst 21912 21673 221 21683 21914
= 1 21911
addS 21673 1
law 21917
subst 21916 21910 21906 21918 21914
subst 21909 21910 21874 21915 21919
= 21903 193
+ 21897 1
+ 21688 5
= 21922 21923
+ 604 1
+ 21797 5
= 21925 21926
all 21927
spec 29 59 2293
spec 21928 1 21929
spec 21924 5 21930
refl 21901
law 21932
subst 21921 21900 21905 21931 21933
subst 21904 21906 21874 21920 21934
addS 60 5
law 21936
subst 21899 21901 21874 21935 21937
= 21894 20866
subst 21939 58 60 2293 19593
subst 21895 21896 21874 21938 21940
mulS 6 1
law 21942
subst 21893 19591 21874 21941 21943
intro 21944
gen 21945
mp 21877 21891 21946
gen 21947
mp 63 21872 21948
intro 21949
* 51 193
= 21951 193
imp 56 21952
all 21953
* 51 0
= 21955 0
ind 56
mul0 51
law 21958
mp 21956 21957 21959
* 51 6
= 21961 1
+ 55 51
+ 387 51
= 21964 1
+ 55 0
s 21966
+ 387 0
s 21968
= 21969 1
subst 8476 55 1 2293 8478
= 21969 193
add0 55
law 21973
refl 21967
law 21975
subst 21972 21966 55 21974 21976
subst 21970 8447 193 21971 21977
addS 55 0
law 21979
subst 21965 21967 193 21978 21980
mulS 51 1
law 21982
subst 21962 21963 193 21981 21983
intro 21984
gen 21985
mp 21954 21960 21986
mp 57 21950 21987
intro 21988
= 14775 1
+ 21638 1
+ 21644 5
= 21992 1
= 21992 13
refl 21991
law 21995
subst 21994 21638 0 21648 21996
subst 21993 2 1 21619 21997
mulS 1 0
law 21999
subst 21990 21991 1 21998 22000
gen 22001
mp 54 21989 22002
intro 22003
* 0 193
= 22005 0
imp 49 22006
all 22007
* 0 0
= 22009 0
ind 49
mul0 0
law 22012
mp 22010 22011 22013
* 0 6
= 22015 1
+ 48 0
+ 21843 0
= 22018 1
add0 48
law 22020
subst 22019 48 0 2293 22021
mulS 0 1
law 22023
subst 22016 22017 0 22022 22024
intro 22025
gen 22026
mp 22008 22014 22027
mp 50 22004 22028
intro 22029
= 113 25
imp 22031 7123
= 128 8
imp 22033 20355
all 22034
spec 40 17 2293
spec 22035 5 22036
spec 22032 1 22037
= 135 1
= 20919 1
spec 14 5 8458
subst 22040 13 8 22041 2293
subst 22039 42 8 22042 20955
mp 36 22038 22043
intro 22044
gen 22045
gen 22046
gen 22047
mp 47 22030 22048
intro 22049
+ 17 193
= 22051 20627
imp 22052 37
imp 38 22053
all 22054
= 4095 8462
imp 22056 104
ind 38
subst 21600 8462 1 8466 2293
subst 4671 4095 1 22059 20878
intro 22060
mp 22057 22058 22061
= 20914 9
inj 25 8
law 22064
+ 112 6
= 22066 1
subst 22067 20627 9 20645 2293
= 1 22066
addS 17 1
law 22070
refl 22051
law 22072
subst 22069 22051 20914 22071 22073
subst 20917 22051 9 22068 22074
mp 22063 22065 22075
mp 36 2293 22076
intro 22077
intro 22078
gen 22079
mp 22055 22062 22080
gen 22081
gen 22082
mp 41 22050 22083
intro 22084
+ 112 18
= 22086 1
+ 21711 5
= 22088 1
+ 14733 1
+ 17 112
+ 22091 1
= 22092 15436
spec 14682 17 14683
spec 22093 1 22094
= 22088 13
spec 10863 5 10864
refl 19
law 22098
subst 22096 18 14733 22097 22099
subst 22089 22090 31 22095 22100
= 1 22088
+ 21711 1
= 22103 15435
spec 10913 5 10914
spec 22104 1 22105
subst 22102 19 20 22106 22099
subst 22087 19 31 22101 22107
gen 22108
gen 22109
gen 22110
mp 35 22085 22111
intro 22112
+ 17 13
+ 135 17
= 1 22115
spec 10913 1 10914
spec 14681 5 22117
refl 26
law 22119
subst 22116 26 22114 22118 22120
= 22086 113
refl 20
law 22123
subst 22122 8 13 14973 22124
subst 22087 22114 26 22121 22125
subst 22089 20 26 22126 22106
gen 22127
gen 22128
gen 22129
mp 30 22113 22130
intro 22131
+ 18 193
+ 17 20627
= 22133 22134
imp 21 22135
all 22136
+ 8 0
+ 5 8462
= 22138 22139
ind 21
+ 18 0
= 22142 1
= 18 25
= 1 4095
refl 8462
law 22146
subst 22145 8462 1 8466 22147
refl 8
law 22149
subst 22144 1 8462 22148 22150
add0 8
law 22152
subst 22143 8 22139 22151 22153
mp 22140 22141 22154
+ 21711 6
= 22156 1
s 19
s 22088
= 22159 1
s 20
s 22086
= 22162 1
+ 17 9
+ 112 20640
= 22165 113
refl 22164
law 22167
subst 22166 9 20627 20648 22168
= 1 22165
addS 17 8
law 22171
subst 22170 22164 22161 22172 22168
subst 22163 22164 22134 22169 22173
= 22159 193
refl 22158
law 22176
subst 22175 19 20 2293 22177
subst 22160 22161 22134 22174 22178
addS 18 1
law 22180
subst 22157 22158 22134 22179 22181
intro 22182
gen 22183
mp 22137 22155 22184
gen 22185
gen 22186
mp 24 22132 22187
intro 22188
= 20627 17209
imp 14 22190
all 22191
= 8462 2
ind 14
+ 0 5
= 1 22195
refl 2
law 22197
subst 22196 2 1 21619 22198
subst 21598 1 2 22199 8466
mp 22193 22194 22200
s 13
= 1 17212
spec 11 1 2293
spec 10 5 22204
subst 22203 17209 22202 22205 17242
= 20640 193
refl 9
law 22208
subst 22207 8 13 2293 22209
subst 20641 22202 17209 22206 22210
subst 20874 9 17209 22211 20645
intro 22212
gen 22213
mp 22192 22201 22214
gen 22215
mp 16 22189 22216
intro 22217
+ 6 193
s 20627
= 22219 22220
imp 10 22221
all 22222
+ 193 0
= 22224 8463
ind 10
+ 6 0
= 22227 1
subst 20818 1 8462 22148 20837
add0 193
law 22230
subst 22228 193 8463 22229 22231
mp 22225 22226 22232
+ 168 6
= 22234 1
s 7
s 17215
= 22237 1
s 9
s 20640
= 22240 193
refl 22239
law 22242
subst 22241 9 20627 20648 22243
= 22237 193
refl 22236
law 22246
subst 22245 7 9 2293 22247
subst 22238 22239 22220 22244 22248
addS 6 1
law 22250
subst 22235 22236 22220 22249 22251
intro 22252
gen 22253
mp 22223 22233 22254
gen 22255
mp 12 22218 22256
intro 22257
+ 0 193
= 22259 193
imp 3 22260
all 22261
+ 0 0
= 22263 0
ind 3
add0 0
law 22266
mp 22264 22265 22267
+ 0 6
= 22269 1
s 2
s 22195
= 22272 193
refl 22271
law 22274
subst 22273 2 1 2293 22275
addS 0 1
law 22277
subst 22270 22271 193 22276 22278
intro 22279
gen 22280
mp 22262 22268 22281
mp 4 22258 22282"
run_cmd FactorizationCardMeta.Checked.install ``target ``certificate `FactorizationCardReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FactorizationCardKernel.Derives .pa [] target :=
  (FactorizationCardKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FactorizationCardKernel.Env) : FactorizationCardKernel.Holds ρ target :=
  FactorizationCardKernel.accept_sound verified ρ
theorem paConsistent : ¬ FactorizationCardKernel.Derives .pa [] .bot := FactorizationCardKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((Nat.succ n3) = n1) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n7)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n2))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n3)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n8)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n2))))))))))))) → False)) → False) :=
  FactorizationCardKernel.export_negative verified FactorizationCardKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((n1 = 0) → False) → (((Nat.succ n3) = n1) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n7))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) + n9)))))))) ∧ (((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∃ n10 : Nat, ((n9 * n10) = n1)) → False) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))))))))) → (n4 = n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((n1 = 0) → False) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n3))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n5)))))))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n8))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n12))) + n10)))))))) ∧ (((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n11 : Nat, ((n10 * n11) = n1)) → False) → ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))))))))) → (n4 = n2)))))))))))))) :=
  FactorizationCardKernel.export_correct verified FactorizationCardKernel.emptyEnv em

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
end FactorizationCardReplay
