-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact DomainClassReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace DomainClassReplayKernel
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

end DomainClassReplayKernel



namespace DomainClassReplayKernel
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

end DomainClassReplayKernel



namespace DomainClassReplayKernel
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

end DomainClassReplayKernel



namespace DomainClassReplayKernel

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

end DomainClassReplayKernel



namespace DomainClassReplayKernel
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

end DomainClassReplayKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace DomainClassReplayKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``DomainClassReplayKernel.Term.var
  | "z" => some ``DomainClassReplayKernel.Term.zero
  | "s" => some ``DomainClassReplayKernel.Term.succ
  | "+" => some ``DomainClassReplayKernel.Term.add
  | "*" => some ``DomainClassReplayKernel.Term.mul
  | "bot" => some ``DomainClassReplayKernel.Form.bot
  | "=" => some ``DomainClassReplayKernel.Form.eq
  | "in" => some ``DomainClassReplayKernel.Form.mem
  | "imp" => some ``DomainClassReplayKernel.Form.imp
  | "all" => some ``DomainClassReplayKernel.Form.allN
  | "allS" => some ``DomainClassReplayKernel.Form.allS
  | "refl" => some ``DomainClassReplayKernel.Law.refl
  | "inj" => some ``DomainClassReplayKernel.Law.injective
  | "nz" => some ``DomainClassReplayKernel.Law.nonzero
  | "add0" => some ``DomainClassReplayKernel.Law.addZero
  | "addS" => some ``DomainClassReplayKernel.Law.addSucc
  | "mul0" => some ``DomainClassReplayKernel.Law.mulZero
  | "mulS" => some ``DomainClassReplayKernel.Law.mulSucc
  | "?" => some ``DomainClassReplayKernel.Proof.hole
  | "hyp" => some ``DomainClassReplayKernel.Proof.hyp
  | "law" => some ``DomainClassReplayKernel.Proof.law
  | "intro" => some ``DomainClassReplayKernel.Proof.intro
  | "mp" => some ``DomainClassReplayKernel.Proof.app
  | "dne" => some ``DomainClassReplayKernel.Proof.dne
  | "gen" => some ``DomainClassReplayKernel.Proof.genN
  | "genS" => some ``DomainClassReplayKernel.Proof.genS
  | "spec" => some ``DomainClassReplayKernel.Proof.specN
  | "specS" => some ``DomainClassReplayKernel.Proof.specS
  | "subst" => some ``DomainClassReplayKernel.Proof.subst
  | "ind" => some ``DomainClassReplayKernel.Proof.ind
  | "comp" => some ``DomainClassReplayKernel.Proof.comp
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

end DomainClassReplayKernel.Export



namespace DomainClassReplayMeta.Direct
open DomainClassReplayKernel Lean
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
  | term (t : DomainClassReplayKernel.Term)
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

def termM : DomainClassReplayKernel.Term → M Expr
  | .var n => do aM ``DomainClassReplayKernel.Term.var #[← natM n]
  | .zero => cM ``DomainClassReplayKernel.Term.zero
  | .succ x => do aM ``DomainClassReplayKernel.Term.succ #[← termM x]
  | .add x y => do aM ``DomainClassReplayKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``DomainClassReplayKernel.Term.mul #[← termM x,← termM y]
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

end DomainClassReplayMeta.Direct

open DomainClassReplayKernel Lean
namespace DomainClassReplayMeta.Checked
open DomainClassReplayMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (DomainClassReplayKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : DomainClassReplayKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : DomainClassReplayKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end DomainClassReplayMeta.Checked

namespace DomainClassReplayMeta.Checked
open DomainClassReplayKernel Lean Direct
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
end DomainClassReplayMeta.Checked



namespace DomainClassReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : DomainClassReplayKernel.Form :=
  peanis_table% "v n9
v n0
* 1 1
= 0 2
bot
imp 3 4
all 5
v n7
v n6
* 7 8
z
= 9 10
v n5
v n4
* 12 13
= 14 10
v n3
v n2
* 16 17
= 18 10
v n1
* 20 1
= 21 10
* 7 16
* 8 17
+ 23 24
v n8
* 26 12
* 10 13
+ 27 28
* 29 20
* 10 12
* 26 13
+ 31 32
* 33 1
+ 30 34
+ 25 35
* 8 16
* 7 17
+ 37 38
* 33 20
* 29 1
+ 40 41
+ 39 42
= 36 43
* 7 20
* 8 1
+ 45 46
* 12 16
* 13 17
+ 48 49
+ 47 50
* 8 20
* 7 1
+ 52 53
* 13 16
* 12 17
+ 55 56
+ 54 57
= 51 58
+ 7 8
= 60 10
+ 12 13
= 62 10
imp 63 4
imp 61 64
imp 65 4
imp 66 4
+ 16 17
= 68 10
+ 20 1
= 70 10
imp 71 4
imp 69 72
imp 73 4
imp 67 74
imp 59 75
imp 44 76
imp 22 77
imp 19 78
imp 15 79
imp 11 80
imp 6 81
all 82
all 83
all 84
all 85
all 86
all 87
all 88
all 89
all 90"
noncomputable def certificate : DomainClassReplayKernel.Proof :=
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
= 5 0
imp 263 89
imp 264 206
imp 99 265
all 266
all 267
imp 263 207
imp 269 89
imp 231 270
all 271
all 272
* 127 17
= 274 0
= 150 25
+ 127 17
= 277 8
imp 276 278
imp 99 279
imp 275 280
all 281
all 282
all 283
all 284
+ 163 70
* 127 1
+ 69 287
* 286 288
= 289 0
imp 99 290
imp 275 291
all 292
all 293
all 294
all 295
v n7
v n6
* 297 298
= 299 0
v n5
* 301 142
= 302 0
* 297 127
* 298 17
+ 304 305
v n8
* 307 301
* 0 142
+ 308 309
* 310 5
* 0 301
* 307 142
+ 312 313
* 314 1
+ 311 315
+ 306 316
* 298 127
* 297 17
+ 318 319
* 314 5
* 310 1
+ 321 322
+ 320 323
= 317 324
* 297 5
* 298 1
+ 326 327
* 301 127
+ 329 161
+ 328 330
* 298 5
* 297 1
+ 332 333
* 142 127
* 301 17
+ 335 336
+ 334 337
= 331 338
+ 297 298
* 340 277
+ 301 142
* 307 342
* 343 8
= 341 344
* 340 8
* 342 277
= 346 347
imp 348 89
imp 345 349
imp 350 89
imp 339 351
imp 325 352
imp 99 353
imp 275 354
imp 303 355
imp 300 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
imp 188 123
all 367
all 368
s 51
+ 370 1
= 371 5
imp 372 89
all 373
imp 374 89
= 59 17
imp 376 89
all 377
imp 378 89
= 1 51
imp 380 89
= 1 5
imp 381 382
imp 379 383
all 384
imp 385 89
imp 375 386
imp 387 89
imp 388 89
imp 382 89
imp 390 89
imp 381 391
imp 392 89
imp 393 89
imp 379 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 389 399
imp 375 400
all 401
= 48 5
imp 403 89
all 404
imp 405 89
imp 406 206
all 407
= 70 5
imp 409 89
all 410
imp 411 89
imp 207 264
imp 412 413
all 414
all 415
= 25 69
imp 417 89
all 418
imp 419 89
imp 254 420
all 421
all 422
imp 207 123
imp 412 424
all 425
all 426
= 7 17
imp 428 89
all 429
imp 430 89
imp 431 89
imp 375 432
imp 433 89
imp 434 89
imp 379 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 389 440
imp 375 441
all 442
= 287 17
imp 444 89
all 445
imp 446 89
= 287 5
imp 448 89
all 449
imp 450 89
imp 412 451
imp 447 452
all 453
all 454
all 455
* 0 0
+ 457 1
= 458 0
imp 459 89
all 460
imp 461 89
* 51 51
= 246 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 462 468
imp 469 89
imp 215 431
all 471
all 472
imp 201 89
imp 474 219
all 475
all 476
* 5 5
s 478
+ 479 1
* 6 6
= 480 481
imp 482 89
all 483
imp 484 89
all 485
+ 478 1
= 487 478
imp 488 89
all 489
imp 490 89
imp 485 89
imp 491 492
imp 493 89
all 494
= 487 17
imp 496 89
all 497
imp 498 89
= 184 481
imp 500 89
all 501
imp 502 89
imp 503 89
imp 499 504
imp 505 89
s 127
= 487 507
imp 508 89
all 509
imp 510 89
s 507
+ 512 1
= 513 481
imp 514 89
all 515
imp 516 89
imp 517 89
imp 511 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 506 523
all 524
all 525
imp 506 89
all 527
imp 528 89
all 529
= 5 51
imp 531 89
imp 202 389
imp 532 533
imp 412 534
all 535
all 536
= 371 17
imp 538 89
all 539
imp 540 89
imp 201 389
imp 541 542
imp 412 543
all 544
all 545
s 142
+ 547 1
= 548 127
imp 549 89
all 550
imp 551 89
s 161
+ 553 1
= 554 163
imp 555 89
all 556
imp 557 89
imp 123 558
imp 250 559
imp 552 560
all 561
all 562
all 563
all 564
= 7 478
imp 566 89
all 567
imp 568 89
imp 375 569
all 570
imp 506 431
imp 541 572
all 573
all 574
all 572
imp 375 576
all 577
* 17 17
+ 579 1
= 580 127
imp 581 89
all 582
imp 583 89
= 487 127
imp 585 89
all 586
imp 587 89
+ 507 1
= 589 481
imp 590 89
all 591
imp 592 89
imp 593 89
imp 588 594
imp 595 89
imp 596 123
imp 584 597
all 598
all 599
all 600
all 597
imp 379 89
imp 602 603
imp 375 604
all 605
imp 606 89
imp 375 607
imp 608 89
imp 388 609
imp 609 388
imp 611 89
imp 610 612
imp 613 89
all 614
= 59 127
imp 616 89
all 617
imp 618 89
imp 619 89
imp 219 620
imp 375 621
all 622
= 1 17
imp 381 624
imp 619 625
all 626
imp 627 89
imp 541 628
imp 629 89
imp 623 630
imp 503 631
imp 541 632
all 633
all 634
= 371 370
imp 636 89
all 637
imp 638 89
= 59 370
imp 640 89
all 641
imp 642 89
= 1 370
imp 381 644
imp 643 645
all 646
imp 647 89
imp 639 648
imp 649 89
imp 388 603
imp 651 89
imp 652 89
all 653
imp 654 89
imp 381 655
all 656
= 287 69
imp 658 89
all 659
imp 660 89
imp 447 661
all 662
all 663
all 664
imp 231 89
all 666
imp 667 89
imp 668 206
all 669
imp 379 379
imp 102 671
all 672
imp 673 89
imp 92 674
imp 675 89
imp 676 89
imp 102 677
imp 678 89
all 679
imp 254 212
all 681
= 246 6
imp 683 89
all 684
imp 685 89
all 686
= 7 507
imp 688 89
all 689
imp 690 89
* 507 1
+ 692 5
= 693 17
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
imp 700 89
all 701
imp 702 89
all 703
all 704
= 7 127
imp 706 89
all 707
imp 708 89
+ 69 1
= 710 127
imp 711 89
imp 709 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 254 720
all 721
all 722
= 17 0
= 1 127
imp 724 725
= 246 127
imp 727 89
all 728
imp 729 89
+ 287 5
= 731 142
imp 732 89
all 733
imp 734 89
imp 735 89
imp 709 736
imp 737 89
imp 730 738
imp 739 89
imp 726 740
imp 741 89
imp 714 742
all 743
all 744
all 745
all 746
imp 263 624
+ 70 5
= 749 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 431 754
imp 755 89
imp 250 756
imp 757 89
imp 748 758
imp 759 89
imp 760 89
all 761
imp 762 89
all 763
all 764
= 59 142
imp 766 89
all 767
imp 768 89
imp 619 379
imp 769 770
all 771
imp 772 89
imp 379 773
imp 774 89
imp 775 89
imp 619 776
imp 777 89
imp 769 379
imp 619 779
all 780
imp 781 89
imp 619 782
imp 783 89
imp 784 89
imp 379 785
imp 786 89
imp 778 787
all 788
all 789
all 790
= 287 18
imp 792 89
all 793
imp 794 89
imp 795 451
imp 447 796
all 797
all 798
all 799
imp 795 447
imp 451 801
all 802
all 803
all 804
+ 17 163
+ 0 287
= 806 807
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 412
all 815
all 816
* 301 5
+ 142 818
* 301 1
+ 127 820
= 819 821
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
+ 127 818
+ 17 820
= 829 830
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
= 819 830
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 837 844
imp 828 845
all 846
all 847
all 848
all 849
* 142 5
+ 127 851
* 142 1
+ 17 853
= 852 854
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
+ 17 851
+ 127 853
= 862 863
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 861 870
all 871
all 872
all 873
= 853 127
imp 875 89
all 876
imp 877 89
imp 861 837
imp 878 879
all 880
all 881
all 882
all 883
imp 412 814
all 885
all 886
= 59 301
imp 888 89
all 889
imp 890 89
imp 891 379
imp 769 892
all 893
imp 894 89
imp 769 895
imp 896 89
imp 897 89
imp 619 898
imp 899 89
imp 619 892
all 901
imp 902 89
imp 769 903
imp 904 89
imp 905 89
imp 379 906
imp 907 89
imp 900 908
imp 828 909
all 910
all 911
all 912
all 913
imp 724 263
= 7 142
imp 916 89
all 917
imp 918 89
+ 274 1
= 920 142
imp 921 89
imp 919 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 730 927
imp 928 89
imp 915 929
imp 930 89
imp 714 931
all 932
all 933
all 934
all 935
imp 263 206
imp 250 717
imp 938 89
imp 937 939
imp 940 89
imp 941 89
all 942
imp 943 89
all 944
all 945
s 301
= 548 947
imp 948 89
all 949
imp 950 89
* 547 5
+ 952 127
= 953 301
* 547 1
+ 955 17
= 956 301
imp 957 219
imp 954 958
imp 951 959
all 960
all 961
all 962
all 963
all 964
all 965
= 589 301
imp 967 89
all 968
imp 969 89
+ 335 17
= 971 301
imp 972 89
imp 970 973
imp 974 89
= 7 301
imp 976 89
all 977
imp 978 89
+ 851 1
= 980 301
imp 981 89
imp 979 982
imp 983 89
= 127 5
= 17 1
imp 986 89
imp 985 987
imp 988 89
imp 984 989
imp 975 990
all 991
all 992
all 993
all 994
all 995
all 996
imp 742 714
imp 931 998
imp 730 999
all 1000
all 1001
all 1002
all 1003
imp 742 711
imp 931 1005
all 1006
all 1007
all 1008
all 1009
+ 142 287
= 806 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 760 1018
all 1019
all 1020
all 1021
= 127 0
= 5 17
imp 1023 1024
= 246 142
imp 1026 89
all 1027
imp 1028 89
= 184 142
imp 1030 89
all 1031
imp 1032 89
+ 853 17
= 1034 127
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 1029 1041
imp 1042 89
imp 1025 1043
imp 1044 89
imp 891 779
all 1046
imp 1047 89
imp 619 1048
imp 1049 89
imp 1050 89
imp 769 1051
imp 1052 89
imp 908 1053
imp 1045 1054
all 1055
all 1056
all 1057
all 1058
= 25 127
imp 1060 89
all 1061
imp 1062 89
imp 778 89
all 1064
imp 1065 89
imp 1063 1066
all 1067
all 1068
all 1069
all 1066
all 1071
* 274 1
= 1073 163
imp 1074 89
all 1075
imp 1076 89
imp 412 1077
all 1078
all 1079
all 1080
imp 724 89
imp 1077 412
imp 1082 1083
all 1084
all 1085
all 1086
= 287 301
imp 1088 89
all 1089
imp 1090 89
= 287 142
imp 1092 89
all 1093
imp 1094 89
= 59 298
imp 1096 89
all 1097
imp 1098 89
imp 891 769
imp 1099 1100
all 1101
imp 1102 89
imp 1095 1103
imp 1104 89
imp 1105 89
imp 1091 1106
imp 1107 89
* 17 301
= 59 1109
imp 1110 89
all 1111
imp 1112 89
* 17 142
= 59 1114
imp 1115 89
all 1116
imp 1117 89
* 17 127
= 59 1119
imp 1120 89
all 1121
imp 1122 89
imp 1118 1123
imp 1113 1124
imp 1108 1125
all 1126
all 1127
all 1128
all 1129
all 1130
imp 119 412
all 1132
all 1133
imp 379 380
imp 619 1135
all 1136
= 55 17
imp 1138 89
all 1139
imp 1140 89
= 59 51
imp 1142 89
all 1143
imp 1144 89
imp 379 1145
imp 619 1146
all 1147
imp 1148 89
imp 97 1149
imp 1150 89
imp 1151 89
imp 1141 1152
imp 1153 89
imp 1137 1154
all 1155
all 1156
imp 619 380
imp 379 1158
all 1159
= 59 274
imp 1161 89
all 1162
imp 1163 89
imp 1164 619
imp 619 1164
imp 1166 89
imp 1165 1167
imp 1168 89
imp 1160 1169
all 1170
all 1171
all 1172
imp 769 380
imp 379 1174
all 1175
imp 1164 379
imp 379 1164
imp 1178 89
imp 1177 1179
imp 1180 89
imp 1176 1181
all 1182
all 1183
all 1184
* 1 1
= 1186 0
imp 1187 89
imp 207 1188
all 1189
imp 1187 206
all 1191
* 579 1
= 1193 478
imp 1194 89
all 1195
imp 1196 89
imp 1197 412
all 1198
all 1199
+ 127 1186
= 142 1201
imp 1202 89
all 1203
* 17 1186
+ 478 1205
* 127 1186
= 1206 1207
imp 1208 270
imp 1204 1209
imp 275 1210
all 1211
all 1212
all 1213
all 1214
= 127 1186
imp 1216 89
all 1217
= 478 1205
imp 1219 270
imp 1218 1220
all 1221
all 1222
all 1223
= 301 1186
imp 1225 89
all 1226
* 161 1
= 163 1228
imp 1023 1082
imp 1230 89
imp 1231 89
imp 1232 270
imp 658 1233
imp 1229 1234
imp 1227 1235
all 1236
all 1237
all 1238
all 1239
all 1240
v n9
= 1242 1186
imp 1243 89
all 1244
v n10
= 1246 1186
imp 1247 89
all 1248
+ 307 297
+ 142 127
* 1250 1251
+ 298 301
* 1242 1253
* 1254 1
= 1252 1255
* 1250 1
* 1253 1251
= 1257 1258
= 1250 0
= 1253 0
imp 1261 89
imp 1260 1262
imp 1263 89
imp 1264 89
= 1251 0
imp 1266 207
imp 1267 89
imp 1265 1268
imp 1259 1269
imp 1256 1270
imp 1249 1271
v n11
= 1273 1186
imp 1274 89
all 1275
+ 1242 307
* 1277 5
* 1246 340
* 1279 1
= 1278 1280
* 1277 1
* 340 5
= 1282 1283
= 1277 0
= 340 0
imp 1286 89
imp 1285 1287
imp 1288 89
imp 1289 89
imp 1290 270
imp 1284 1291
imp 1281 1292
imp 1276 1293
all 1294
v n12
= 1296 1186
imp 1297 89
all 1298
+ 1246 1242
* 1300 5
* 1273 17
* 1302 1
= 1301 1303
* 1300 1
= 1305 69
= 1300 0
imp 1307 1082
imp 1308 89
imp 1309 89
imp 1310 270
imp 1306 1311
imp 1304 1312
imp 1299 1313
all 1314
all 1315
v n13
= 1317 1186
imp 1318 89
all 1319
* 1296 17
* 1321 1
= 163 1322
imp 1323 1234
imp 1320 1324
all 1325
all 1326
all 1327
hyp
spec 1240 307 1329
spec 1328 340 1330
spec 1316 342 1331
spec 1295 277 1332
spec 1272 8 1333
mp 1245 1334 1329
mp 345 1335 1329
mp 348 1336 1329
intro 1337
mp 348 1329 1329
intro 1339
intro 1340
mp 350 1329 1341
intro 1342
dne 1343
mp 348 1338 1344
intro 1345
mp 345 1329 1329
intro 1347
intro 1348
mp 350 1329 1349
intro 1350
dne 1351
mp 345 1346 1352
intro 1353
* 307 297
= 1355 0
* 298 301
= 1357 0
= 335 0
= 70 0
+ 313 304
* 1242 298
+ 1362 312
* 1363 17
* 0 298
* 1242 301
+ 1365 1366
* 1367 1
+ 1364 1368
+ 1361 1369
* 297 142
* 307 127
+ 1371 1372
* 1367 17
* 1363 1
+ 1374 1375
+ 1373 1376
= 1370 1377
* 307 17
+ 1379 333
* 298 142
+ 1381 329
+ 1380 1382
* 307 1
+ 319 1384
+ 302 318
+ 1385 1386
= 1383 1387
* 1254 25
= 1252 1389
* 1250 25
= 1391 1258
imp 1392 89
imp 1390 1393
imp 1394 89
imp 1388 1395
imp 1378 1396
imp 1360 1397
imp 1359 1398
imp 1358 1399
imp 1356 1400
* 1242 307
= 1402 0
+ 1366 313
* 1246 297
+ 1405 1365
* 1406 5
* 0 297
* 1246 298
+ 1408 1409
* 1410 1
+ 1407 1411
+ 1404 1412
* 1242 142
+ 308 1414
* 1410 5
* 1406 1
+ 1416 1417
+ 1415 1418
= 1413 1419
* 1242 5
+ 1421 1384
* 297 301
+ 1423 1381
+ 1422 1424
* 307 5
* 1242 1
+ 1426 1427
+ 1357 1371
+ 1428 1429
= 1425 1430
* 1277 342
* 1279 8
= 1432 1433
* 1277 8
* 340 342
= 1435 1436
imp 1437 89
imp 1434 1438
imp 1439 89
imp 1431 1440
imp 1420 1441
imp 99 1442
imp 303 1443
imp 300 1444
imp 1403 1445
all 1446
* 1246 1242
= 1448 0
= 305 0
* 1242 17
+ 1409 1451
* 1273 307
+ 1453 1408
* 1454 5
* 0 307
* 1273 297
+ 1456 1457
* 1458 1
+ 1455 1459
+ 1452 1460
* 1246 17
+ 1362 1462
* 1458 5
* 1454 1
+ 1464 1465
+ 1463 1466
= 1461 1467
* 1246 5
+ 1469 1427
* 307 298
+ 1471 319
+ 1470 1472
* 1246 1
+ 1421 1474
+ 299 1379
+ 1475 1476
= 1473 1477
+ 298 17
* 1300 1479
* 1273 1250
* 1481 8
= 1480 1482
* 1300 8
* 1250 1479
= 1484 1485
imp 1486 89
imp 1483 1487
imp 1488 89
imp 1478 1489
imp 1468 1490
imp 99 1491
imp 1450 1492
imp 1356 1493
imp 1449 1494
all 1495
all 1496
* 1273 1246
= 1498 0
* 1273 127
+ 1500 1462
* 1296 1242
+ 1502 1456
* 1503 5
* 0 1242
* 1296 307
+ 1505 1506
* 1507 1
+ 1504 1508
+ 1501 1509
* 1246 127
+ 1511 1302
* 1507 5
* 1503 1
+ 1513 1514
+ 1512 1515
= 1510 1516
* 1273 5
+ 1518 1474
* 1242 127
+ 1520 1379
+ 1519 1521
* 1273 1
+ 1469 1523
+ 1372 1451
+ 1524 1525
= 1522 1526
+ 1273 1246
* 1528 277
* 1296 1277
* 1530 8
= 1529 1531
* 1528 8
* 1277 277
= 1533 1534
imp 1535 89
imp 1532 1536
imp 1537 89
imp 1527 1538
imp 1517 1539
imp 99 1540
imp 275 1541
imp 1403 1542
imp 1499 1543
all 1544
all 1545
all 1546
* 1296 1273
= 1548 0
* 1246 142
= 1550 0
* 1296 127
+ 1552 1302
* 1317 1246
+ 1554 309
* 1555 5
* 0 1246
* 1317 142
+ 1557 1558
* 1559 1
+ 1556 1560
+ 1553 1561
+ 1500 1321
* 1559 5
* 1555 1
+ 1564 1565
+ 1563 1566
= 1562 1567
* 1296 5
+ 1569 1523
+ 1511 161
+ 1570 1571
* 1296 1
+ 1518 1573
+ 335 1462
+ 1574 1575
= 1572 1576
+ 1296 1273
* 1578 277
+ 1246 142
* 1317 1580
* 1581 8
= 1579 1582
* 1578 8
* 1580 277
= 1584 1585
imp 1586 89
imp 1583 1587
imp 1588 89
imp 1577 1589
imp 1568 1590
imp 99 1591
imp 275 1592
imp 1551 1593
imp 1549 1594
all 1595
all 1596
all 1597
all 1598
* 1317 1296
= 1600 0
* 1317 127
+ 1602 1321
v n14
* 1604 301
+ 1605 309
* 1606 5
* 1604 142
+ 312 1608
* 1609 1
+ 1607 1610
+ 1603 1611
* 1317 17
+ 1552 1613
* 1609 5
* 1606 1
+ 1615 1616
+ 1614 1617
= 1612 1618
* 1317 5
+ 1620 1573
+ 1621 330
* 1317 1
+ 1569 1623
+ 1624 337
= 1622 1625
+ 1317 1296
* 1627 277
* 1604 342
* 1629 8
= 1628 1630
* 1627 8
= 1632 347
imp 1633 89
imp 1631 1634
imp 1635 89
imp 1626 1636
imp 1619 1637
imp 99 1638
imp 275 1639
imp 303 1640
imp 1601 1641
all 1642
all 1643
all 1644
all 1645
all 1646
* 1604 298
= 1648 0
* 1604 127
+ 1650 305
v n15
* 1652 301
+ 1653 309
* 1654 5
* 1652 142
+ 312 1656
* 1657 1
+ 1655 1658
+ 1651 1659
* 1604 17
+ 318 1661
* 1657 5
* 1654 1
+ 1663 1664
+ 1662 1665
= 1660 1666
* 1604 5
+ 1668 327
+ 1669 330
* 1604 1
+ 332 1671
+ 1672 337
= 1670 1673
+ 1604 298
* 1675 277
* 1652 342
* 1677 8
= 1676 1678
* 1675 8
= 1680 347
imp 1681 89
imp 1679 1682
imp 1683 89
imp 1674 1684
imp 1667 1685
imp 99 1686
imp 275 1687
imp 303 1688
imp 1649 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
v n16
* 1697 301
+ 1698 309
* 1699 5
* 1697 142
+ 312 1701
* 1702 1
+ 1700 1703
+ 306 1704
* 1702 5
* 1699 1
+ 1706 1707
+ 320 1708
= 1705 1709
* 1697 342
* 1711 8
= 341 1712
imp 1713 349
imp 1714 89
imp 339 1715
imp 1710 1716
imp 99 1717
imp 275 1718
imp 303 1719
imp 300 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
spec 365 307 1329
spec 1728 297 1729
spec 1696 298 1730
spec 1647 301 1731
spec 1599 142 1732
spec 1547 127 1733
spec 1497 17 1734
spec 1447 5 1735
spec 1401 1 1736
mp 300 1737 1329
mp 303 1738 1329
mp 275 1739 1329
mp 99 1740 1329
mp 325 1741 1329
mp 339 1742 1329
mp 351 1354 1743
intro 1744
intro 1745
intro 1746
intro 1747
intro 1748
intro 1749
intro 1750
gen 1751
gen 1752
gen 1753
gen 1754
gen 1755
gen 1756
gen 1757
gen 1758
gen 1759
intro 1760
* 127 127
* 142 579
= 1762 1763
= 298 1186
imp 1765 89
all 1766
* 142 142
* 301 1186
= 1768 1769
= 142 0
imp 1771 207
imp 1772 89
imp 1770 1773
imp 1767 1774
= 297 1186
imp 1776 89
all 1777
* 298 1186
= 478 1779
imp 1780 270
imp 1778 1781
all 1782
spec 1223 142 1329
spec 1783 127 1784
spec 1775 17 1785
mp 1227 1786 1329
= 17 208
imp 1788 89
all 1789
spec 213 5 1329
mp 264 1791 1329
* 301 1762
= 1768 1793
* 1768 208
* 1793 208
= 1795 1796
* 301 301
* 1798 208
* 298 1768
* 1800 208
= 1799 1801
= 1798 1800
imp 1802 1803
* 298 298
* 1805 208
= 1806 236
= 1805 5
imp 1807 1808
all 1809
spec 244 1768 1329
spec 1810 1793 1811
spec 1804 1 1812
* 1798 1
* 1800 1
= 1814 1815
* 1798 127
= 1817 1
* 142 161
* 1793 17
* 301 329
= 1821 1
* 329 5
* 142 1823
* 1381 17
* 301 1825
= 1826 1
* 329 851
* 1381 336
= 1829 1
* 329 274
* 1381 335
= 1832 1
* 127 301
* 127 1834
* 17 1835
* 1800 127
= 1 1837
= 1837 1
* 1835 17
* 142 298
* 142 1841
* 1842 127
= 1843 1
* 17 1834
* 127 1845
* 127 1841
* 142 1847
= 1848 1
* 1119 1834
* 127 142
* 1851 1
* 127 853
= 1852 1853
* 851 1
* 142 59
= 1855 1856
all 1857
spec 86 17 1329
spec 1858 127 1859
spec 1854 1834 1860
* 274 1834
* 335 1841
* 1 1841
= 1863 1864
* 1 142
= 853 1866
spec 66 127 1329
spec 1867 17 1868
refl 1862
law 1870
subst 1865 274 1119 1869 1871
= 1 1863
* 335 1
* 142 287
= 1874 1875
* 818 1
* 301 59
= 1877 1878
all 1879
spec 86 127 1329
spec 1880 17 1881
spec 1876 1834 1882
subst 1873 1862 1846 1883 1871
subst 1849 1862 1850 1872 1884
subst 1849 1850 1836 1861 1885
* 1834 17
* 127 1887
* 1841 127
* 142 1889
= 1890 853
= 1889 1
* 127 1109
* 127 298
* 142 1894
= 1895 1
* 1119 301
spec 1854 301 1860
* 274 301
* 335 298
* 1 298
= 1900 1901
refl 1899
law 1903
subst 1902 274 1119 1869 1904
= 1 1900
spec 1876 301 1882
subst 1906 1899 1893 1907 1904
subst 1896 1899 1897 1905 1908
subst 1896 1897 1845 1898 1909
* 127 336
* 142 318
= 1912 853
= 327 1901
spec 66 301 1329
spec 1914 17 1915
refl 1911
law 1917
subst 1913 336 1109 1916 1918
* 1841 1
* 142 327
= 1920 1921
spec 1880 301 1881
spec 1922 17 1923
subst 1892 1911 1893 1919 1924
subst 1892 1893 1845 1910 1925
refl 1888
law 1927
subst 1891 1887 1845 1926 1928
* 1842 1
* 142 1920
= 1930 1931
spec 1880 1834 1881
spec 1932 17 1933
subst 1844 1888 1846 1929 1934
subst 1844 1846 1836 1886 1935
* 1 127
= 1837 1937
= 1800 1
* 127 329
* 142 1381
= 1941 853
spec 1914 127 1915
refl 1940
law 1944
subst 1942 329 1834 1943 1945
* 1834 127
spec 1922 127 1923
* 329 127
* 1381 142
= 1950 1866
refl 1949
law 1952
subst 1951 329 1834 1943 1953
= 1 1950
* 1381 1
* 298 853
= 1956 1957
* 326 1
* 297 59
= 1959 1960
all 1961
spec 86 301 1329
spec 1962 127 1963
spec 1958 127 1964
subst 1955 1949 1793 1965 1953
subst 1939 1949 1947 1954 1966
subst 1939 1947 1940 1948 1967
subst 1939 1940 1835 1946 1968
refl 1820
law 1970
subst 1938 1793 1835 1969 1971
subst 1839 1840 1836 1936 1972
subst 1838 1820 1836 1973 1971
* 1834 1119
* 1841 1851
= 1976 1
* 301 1119
* 127 1978
* 298 1851
* 142 1980
= 1981 853
= 1980 1
* 17 329
* 127 1381
= 1985 287
refl 1984
law 1987
subst 1986 329 1834 1943 1988
* 1109 127
* 1894 1
* 127 327
= 1991 1992
spec 1858 301 1859
spec 1993 127 1994
* 336 127
* 318 142
= 1997 1866
refl 1996
law 1999
subst 1998 336 1109 1916 2000
= 1 1997
* 318 1
* 298 287
= 2003 2004
spec 1962 17 1963
spec 2005 127 2006
subst 2002 1996 1978 2007 2000
subst 1983 1996 1990 2001 2008
subst 1983 1990 1984 1995 2009
subst 1983 1984 1845 1989 2010
refl 1979
law 2012
subst 1982 1978 1845 2011 2013
spec 1922 1119 1923
subst 1977 1979 1846 2014 2015
subst 1977 1846 1836 1886 2016
* 1834 274
* 1841 335
= 2019 1920
refl 2018
law 2021
subst 2020 274 1119 1869 2022
* 1 335
= 1832 2024
refl 1831
law 2026
subst 2025 329 1834 1943 2027
subst 1833 2018 1975 2023 2028
subst 1833 1975 1836 2017 2029
subst 1833 1836 1820 1974 2030
= 1956 1832
= 1 336
refl 851
law 2034
subst 2033 851 274 1329 2035
subst 2032 274 851 2036 2027
subst 1830 1831 1820 2031 2037
* 142 301
* 127 2039
* 5 2040
= 1 1829
* 5 142
* 1834 2043
* 1841 1109
= 2045 1
* 5 2039
* 127 2047
* 301 298
* 17 2049
* 142 2050
= 2051 1
* 5 127
* 2053 2039
* 1114 1
* 17 853
= 2055 2056
* 163 1
* 127 59
= 2058 2059
all 2060
spec 86 5 1329
spec 2061 127 2062
spec 2057 2039 2063
* 163 2039
* 161 2049
* 1 2049
= 2066 2067
spec 1867 5 1868
refl 2065
law 2070
subst 2068 163 2053 2069 2071
= 1 2066
* 142 70
= 1228 2074
spec 1880 5 1881
spec 2075 2039 2076
subst 2073 2065 2048 2077 2071
subst 2052 2065 2054 2072 2078
subst 2052 2054 2041 2064 2079
* 301 2043
* 127 2081
* 298 1109
* 142 2083
= 2084 853
= 2083 1
* 5 302
* 17 1357
= 2088 70
spec 1914 142 1915
refl 2087
law 2091
subst 2089 302 2039 2090 2092
* 5 301
* 2094 142
* 17 298
* 2096 1
* 17 327
= 2097 2098
spec 2061 301 2062
spec 2099 142 2100
* 818 142
* 305 301
* 1 301
= 2103 2104
spec 1914 5 1915
refl 2102
law 2107
subst 2105 818 2094 2106 2108
= 1 2103
* 305 1
* 298 70
= 2111 2112
spec 1962 5 1963
spec 2113 142 2114
subst 2110 2102 2081 2115 2108
subst 2086 2102 2095 2109 2116
subst 2086 2095 2087 2101 2117
subst 2086 2087 2047 2093 2118
refl 2082
law 2120
subst 2085 2081 2047 2119 2121
spec 1922 2043 1923
subst 2046 2082 2048 2122 2123
subst 2046 2048 2041 2080 2124
* 1834 851
* 1841 336
= 2127 1920
= 820 2104
spec 66 142 1329
spec 2129 5 2130
refl 2126
law 2132
subst 2128 851 2043 2131 2133
* 1 336
= 1829 2135
refl 1828
law 2137
subst 2136 329 1834 1943 2138
subst 1830 2126 2044 2134 2139
subst 1830 2044 2041 2125 2140
subst 2042 1828 2041 2141 2138
* 5 1834
* 142 2143
* 17 1841
* 301 2145
= 2146 1
* 142 1834
* 5 2148
* 301 1841
* 17 2150
= 2151 70
= 2150 1
* 1851 301
* 2039 1
* 142 820
= 2155 2156
spec 1880 142 1881
spec 2157 301 2158
* 335 301
* 302 298
= 2161 1901
spec 2129 127 2130
refl 2160
law 2164
subst 2162 335 1851 2163 2165
= 1 2161
* 302 1
* 301 853
= 2168 2169
* 332 1
* 298 59
= 2171 2172
all 2173
spec 86 142 1329
spec 2174 127 2175
spec 2170 301 2176
subst 2167 2160 2148 2177 2165
subst 2153 2160 2154 2166 2178
subst 2153 2154 2040 2159 2179
refl 2149
law 2181
subst 2152 2148 2040 2180 2182
* 2043 1834
* 1109 1
* 17 820
= 2185 2186
spec 2061 142 2062
spec 2187 1834 2188
* 851 1834
* 336 1841
= 2191 1864
refl 2190
law 2193
subst 2192 851 2043 2131 2194
= 1 2191
* 336 1
* 301 70
= 2197 2198
spec 2174 5 2175
spec 2199 1834 2200
subst 2196 2190 2144 2201 2194
subst 2147 2190 2184 2195 2202
subst 2147 2184 2149 2189 2203
subst 2147 2149 2041 2183 2204
= 1826 820
= 1825 1
* 1834 5
* 1841 17
= 2209 1
* 127 2094
* 142 2096
= 2212 1
* 2053 301
spec 2057 301 2063
* 163 301
* 161 298
= 2217 1901
refl 2216
law 2219
subst 2218 163 2053 2069 2220
= 1 2217
spec 2075 301 2076
subst 2222 2216 2211 2223 2220
subst 2213 2216 2214 2221 2224
subst 2213 2214 2143 2215 2225
* 127 818
* 142 305
= 2228 853
refl 2227
law 2230
subst 2229 818 2094 2106 2231
spec 1922 5 1923
subst 2210 2227 2211 2232 2233
subst 2210 2211 2143 2226 2234
* 1 17
= 1825 2236
refl 1823
law 2238
subst 2237 329 1834 1943 2239
subst 2207 2208 2143 2235 2240
refl 1824
law 2242
subst 2206 1823 2143 2241 2243
subst 1827 2144 2041 2205 2244
subst 1827 2041 1828 2142 2245
subst 1827 1828 1820 2038 2246
= 820 1826
= 1 329
refl 161
law 2250
subst 2249 161 1823 1329 2251
subst 2248 1823 161 2252 2243
subst 1822 1824 1820 2247 2253
* 17 1768
= 1 1821
* 142 1114
* 301 1834
= 2258 1
* 1114 142
* 1834 1
* 127 820
= 2261 2262
spec 1858 142 1859
spec 2263 142 2264
* 161 142
* 329 301
= 2267 2104
spec 2129 17 2130
refl 2266
law 2270
subst 2268 161 1114 2269 2271
= 1 2267
* 329 1
* 301 287
= 2274 2275
spec 2174 17 2175
spec 2276 142 2277
subst 2273 2266 2257 2278 2271
subst 2259 2266 2260 2272 2279
subst 2259 2260 2255 2265 2280
= 1821 820
refl 1819
law 2283
subst 2282 161 1114 2269 2284
subst 1822 2257 2255 2281 2285
subst 2256 1819 2255 2286 2284
* 301 820
= 1814 2288
spec 2174 142 2175
spec 2289 17 2290
subst 1818 1819 2257 2285 2291
subst 1818 2257 2255 2281 2292
subst 1818 2255 1819 2287 2293
subst 1818 1819 1820 2254 2294
subst 1816 17 208 1329 2295
mp 1797 1813 2296
mp 1794 1329 2297
intro 2298
gen 2299
mp 1790 1792 2300
intro 2301
dne 2302
mp 1764 1787 2303
mp 1231 1329 2304
intro 2305
dne 2306
mp 263 1329 2307
spec 213 1 1329
mp 207 2309 1329
* 1798 17
= 2311 1
* 142 851
* 1793 5
* 301 336
= 2315 1
* 142 274
* 301 335
= 2318 1
* 127 161
* 142 329
= 2321 1
* 127 1823
* 142 1825
= 2324 1
* 5 1835
* 1800 17
= 1 2327
= 2327 1
* 1835 5
* 1842 17
= 2331 1
* 127 2143
* 142 2145
= 2334 1
* 2053 1834
spec 2057 1834 2063
* 163 1834
* 161 1841
= 2339 1864
refl 2338
law 2341
subst 2340 163 2053 2069 2342
= 1 2339
spec 2075 1834 2076
subst 2344 2338 2333 2345 2342
subst 2335 2338 2336 2343 2346
subst 2335 2336 2326 2337 2347
* 127 2208
* 142 2209
= 2350 853
refl 2349
law 2352
subst 2351 2208 2143 2235 2353
spec 1932 5 1933
subst 2332 2349 2333 2354 2355
subst 2332 2333 2326 2348 2356
= 2327 2236
refl 2314
law 2359
subst 2358 1793 1835 1969 2360
subst 2329 2330 2326 2357 2361
subst 2328 2314 2326 2362 2360
= 2324 853
refl 2323
law 2365
subst 2364 1823 2143 2241 2366
subst 2325 2333 2326 2348 2367
subst 2325 2326 2314 2363 2368
= 853 2324
subst 2370 1823 161 2252 2366
subst 2322 2323 2314 2369 2371
* 17 1851
= 1 2321
* 127 1114
= 2148 1
* 1119 142
spec 1854 142 1860
* 274 142
= 2160 2104
refl 2379
law 2381
subst 2380 274 1119 1869 2382
= 1 2160
spec 1876 142 1882
subst 2384 2379 2375 2385 2382
subst 2376 2379 2377 2383 2386
subst 2376 2377 2373 2378 2387
= 2321 853
refl 2320
law 2390
subst 2389 161 1114 2269 2391
subst 2322 2375 2373 2388 2392
subst 2374 2320 2373 2393 2391
* 142 1119
* 301 1851
= 2396 1
* 17 335
* 127 302
= 2399 287
refl 2398
law 2401
subst 2400 335 1851 2163 2402
* 1114 127
spec 2263 127 2264
* 161 127
* 329 142
= 2407 1866
refl 2406
law 2409
subst 2408 161 1114 2269 2410
= 1 2407
spec 2276 127 2277
subst 2412 2406 2395 2413 2410
subst 2397 2406 2404 2411 2414
subst 2397 2404 2398 2405 2415
subst 2397 2398 2373 2403 2416
= 2318 820
refl 2317
law 2419
subst 2418 274 1119 1869 2420
subst 2319 2395 2373 2417 2421
subst 2319 2373 2320 2394 2422
subst 2319 2320 2314 2372 2423
= 820 2318
subst 2425 274 851 2036 2420
subst 2316 2317 2314 2424 2426
* 5 1768
= 1 2315
* 142 2043
* 301 1109
= 2431 1
* 2043 142
spec 2187 142 2188
* 851 142
* 336 301
= 2436 2104
refl 2435
law 2438
subst 2437 851 2043 2131 2439
= 1 2436
spec 2199 142 2200
subst 2441 2435 2430 2442 2439
subst 2432 2435 2433 2440 2443
subst 2432 2433 2428 2434 2444
= 2315 820
refl 2313
law 2447
subst 2446 851 2043 2131 2448
subst 2316 2430 2428 2445 2449
subst 2429 2313 2428 2450 2448
spec 2289 5 2290
subst 2312 2313 2430 2449 2452
subst 2312 2430 2428 2445 2453
subst 2312 2428 2313 2451 2454
subst 2312 2313 2314 2427 2455
subst 1816 5 208 1329 2456
mp 1797 1813 2457
mp 1794 1329 2458
intro 2459
gen 2460
mp 211 2310 2461
intro 2462
dne 2463
mp 1764 1787 2464
mp 1231 1329 2465
intro 2466
dne 2467
mp 206 2308 2468
intro 2469
intro 2470
intro 2471
intro 2472
intro 2473
gen 2474
gen 2475
gen 2476
gen 2477
gen 2478
mp 1241 1761 2479
intro 2480
* 0 1186
+ 478 2482
= 2483 1205
+ 0 1186
= 127 2485
imp 2486 89
all 2487
* 17 0
= 2489 0
* 127 0
= 2491 0
= 142 2485
imp 2493 89
all 2494
+ 579 2482
= 2496 1207
imp 724 207
imp 2498 89
imp 2497 2499
imp 2495 2500
imp 2492 2501
* 142 0
= 2503 0
= 301 2485
imp 2505 89
all 2506
* 142 1186
= 2483 2508
imp 2509 270
imp 2507 2510
imp 2504 2511
all 2512
= 336 0
= 298 1201
imp 2515 89
all 2516
= 1206 1769
imp 2518 270
imp 2517 2519
imp 2514 2520
all 2521
all 2522
spec 1214 17 1329
spec 2523 0 2524
spec 2513 5 2525
spec 2502 1 2526
mul0 17
law 2528
mp 2490 2527 2529
= 142 1186
imp 2531 89
spec 2532 1 1329
= 142 1
spec 3 1186 1329
subst 2534 2485 1186 2535 1329
mp 1216 2533 2536
intro 2537
gen 2538
mp 2488 2530 2539
* 0 478
+ 579 2541
= 2542 1
+ 478 0
add0 478
law 2545
= 2542 580
spec 49 1186 1329
refl 2483
law 2549
subst 2547 2482 0 2548 2550
subst 2543 2544 478 2546 2551
subst 2543 478 1205 1329 2552
mp 2484 2540 2553
intro 2554
intro 2555
gen 2556
gen 2557
gen 2558
mp 1224 2481 2559
intro 2560
imp 1023 89
= 478 1207
* 478 1
= 2564 579
imp 2565 89
all 2566
imp 2567 89
spec 1199 1 1329
spec 1198 5 2569
* 1186 127
= 2571 478
spec 2566 127 1329
* 478 142
= 2574 1
= 1 579
refl 478
law 2577
subst 2576 478 1207 1329 2578
* 1 1937
* 142 478
= 1 2581
= 2581 1
* 1 287
* 5 851
= 2585 59
spec 1867 1 1868
refl 2584
law 2588
subst 2586 287 1937 2587 2589
* 1937 1
* 2043 1
* 5 853
= 2592 2593
spec 86 1 1329
spec 85 127 2595
spec 2594 1 2596
* 287 1
* 851 5
= 2599 64
refl 2598
law 2601
subst 2600 287 1937 2587 2602
= 1 2599
spec 1880 1 1881
spec 1857 1 2605
subst 2604 2598 1207 2606 2602
subst 2583 2598 2591 2603 2607
subst 2583 2591 2584 2597 2608
subst 2583 2584 2580 2590 2609
refl 1207
law 2611
subst 2582 1207 2580 2610 2612
* 5 59
= 2564 2614
spec 85 1 2595
spec 2615 127 2616
subst 2575 2580 1207 2613 2617
subst 2575 1207 478 2579 2618
mp 2572 2573 2619
intro 2620
mp 2568 2570 2621
imp 724 264
imp 2623 89
+ 142 1186
= 301 2625
imp 2626 89
spec 2627 1 1329
= 301 1
+ 1 478
= 478 2630
= 1 142
refl 127
law 2633
subst 2632 127 0 1329 2634
+ 0 478
= 1 2636
refl 2485
law 2638
subst 2637 2485 1186 2535 2639
subst 2631 0 127 2635 2640
subst 2629 1186 1201 2641 1329
mp 1202 2628 2642
intro 2643
dne 2644
intro 2645
= 579 208
imp 2647 89
all 2648
= 478 0
imp 2650 89
spec 213 478 1329
spec 1189 5 1329
mp 264 2653 1329
mp 2651 2652 2654
= 301 478
* 301 208
* 478 208
= 2657 2658
* 298 208
* 579 208
= 2660 2661
= 298 579
imp 2662 2663
* 297 208
= 2665 236
= 297 5
imp 2666 2667
all 2668
spec 244 301 1329
spec 2669 478 2670
spec 2664 1 2671
= 327 1193
* 298 1762
= 2674 1
* 478 579
= 1768 1
* 69 69
* 274 274
= 2679 1
* 5 579
* 5 2681
* 579 1762
= 1 2683
* 17 70
= 1193 2685
spec 2061 5 2062
spec 2686 579 2687
refl 2676
law 2689
subst 2684 2676 2682 2688 2690
* 5 17
* 2692 2692
* 1119 1119
= 2694 1
* 17 2692
* 5 2696
* 127 1119
* 17 2698
= 2699 70
= 2698 1
* 2692 17
* 1119 1
* 17 287
= 2703 2704
spec 2061 17 2062
spec 2705 17 2706
* 69 17
* 274 127
= 2709 1937
= 287 1937
spec 66 17 1329
spec 2711 5 2712
refl 2708
law 2714
subst 2710 69 2692 2713 2715
= 1 2709
* 127 70
= 1073 2718
spec 1858 5 1859
spec 2719 17 2720
subst 2717 2708 2696 2721 2715
subst 2701 2708 2702 2716 2722
subst 2701 2702 2681 2707 2723
refl 2697
law 2725
subst 2700 2696 2681 2724 2726
spec 2705 2692 2706
subst 2695 2697 2682 2727 2728
* 2692 69
* 1119 274
= 2731 2703
refl 2730
law 2733
subst 2732 69 2692 2713 2734
* 1 274
= 2679 2736
refl 2678
law 2738
subst 2737 69 2692 2713 2739
subst 2680 2730 2693 2735 2740
subst 2680 2693 2682 2729 2741
subst 2680 2682 2676 2691 2742
= 1186 2679
= 1 274
refl 69
law 2746
subst 2745 69 127 1329 2747
subst 2632 127 69 2748 2634
subst 2744 69 127 2749 2739
subst 2677 2678 2676 2743 2750
= 1 1768
* 301 579
refl 1762
law 2754
subst 2752 1762 2753 1329 2755
subst 2675 1762 2676 2751 2756
subst 2673 579 208 1329 2757
mp 2659 2672 2758
mp 2656 1329 2759
intro 2760
gen 2761
mp 2649 2655 2762
intro 2763
dne 2764
mp 2531 2646 2765
mp 2624 1329 2766
intro 2767
gen 2768
mp 378 2622 2769
intro 2770
dne 2771
intro 2772
= 579 1
* 1 478
+ 579 2775
= 579 2776
refl 17
law 2778
subst 725 17 0 1329 2779
= 1 2542
subst 2781 2483 478 2552 2550
subst 2777 0 17 2780 2782
subst 2774 1206 1207 1329 2783
mp 2563 2773 2784
intro 2785
= 0 274
= 246 335
imp 2788 89
all 2789
imp 2790 89
= 0 1
imp 2792 89
imp 254 2793
spec 204 0 1329
spec 2794 274 2795
= 246 301
imp 2797 89
all 2798
imp 2799 89
= 246 818
imp 2801 89
all 2802
imp 2803 89
imp 254 2804
imp 2800 2805
spec 261 127 1329
spec 2806 17 2807
= 0 127
imp 2809 89
= 2 142
imp 2811 89
all 2812
imp 2813 89
imp 2793 254
imp 112 2815
spec 225 0 1329
spec 2816 127 2817
spec 112 127 1329
mp 2814 2818 2819
refl 0
law 2821
subst 206 0 127 1329 2822
mp 1023 1329 2823
intro 2824
mp 2810 2820 2825
mp 1029 2808 2826
= 0 17
imp 2828 89
= 2 127
imp 2830 89
all 2831
imp 2832 89
spec 2816 17 2817
spec 112 17 1329
mp 2833 2834 2835
subst 206 0 17 1329 2822
mp 724 1329 2837
intro 2838
mp 2829 2836 2839
mp 730 2827 2840
mp 2791 2796 2841
= 1 335
refl 274
law 2844
subst 2843 274 0 1329 2845
mp 2787 2842 2846
intro 2847
dne 2848
mp 724 2786 2849
mp 270 1329 2850
intro 2851
= 1206 0
= 1205 0
+ 17 457
= 127 2855
spec 1203 0 1329
+ 1 457
= 0 2858
+ 0 457
= 1 2860
= 2860 1
+ 0 0
add0 0
law 2864
= 2860 2
mul0 0
law 2867
refl 2860
law 2869
subst 2866 457 0 2868 2870
subst 2862 2863 0 2865 2871
subst 2861 2860 0 2872 2870
subst 2859 0 17 2780 2873
subst 2534 0 2855 2874 1329
mp 2856 2857 2875
intro 2876
dne 2877
intro 2878
= 0 1205
* 127 478
= 246 2881
imp 2882 89
all 2883
imp 2884 89
spec 2794 1205 2795
= 246 478
imp 2887 89
all 2888
imp 2889 89
= 246 851
imp 2891 89
all 2892
imp 2893 89
imp 254 2894
imp 1029 2895
spec 261 17 1329
spec 2896 1186 2897
mp 730 2898 2840
spec 261 1 1329
spec 260 1 2900
spec 2816 1 2817
spec 112 1 1329
mp 112 2902 2903
subst 206 0 1 1329 2822
mp 206 1329 2905
intro 2906
mp 2793 2904 2907
mp 254 2901 2908
mp 254 2909 2908
mp 2890 2899 2910
mp 2885 2886 2911
= 1 2881
refl 1205
law 2914
subst 2913 1205 0 1329 2915
mp 2880 2912 2916
intro 2917
dne 2918
mp 724 2879 2919
intro 2920
= 2 2881
imp 2922 89
all 2923
imp 2924 89
+ 2881 1
= 2926 0
imp 2927 89
all 2928
imp 2929 89
+ 1763 1
= 2931 5
imp 2932 89
all 2933
imp 2934 89
= 8 1763
imp 2936 89
all 2937
imp 2938 89
= 2881 1
imp 2939 2940
imp 2935 2941
spec 229 1205 1329
spec 2942 0 2943
+ 579 2881
+ 2945 1
= 2946 0
imp 2947 89
all 2948
imp 2949 89
= 2926 2945
imp 2951 89
all 2952
imp 2953 89
+ 1762 1763
= 2931 2955
imp 2956 89
all 2957
imp 2958 89
+ 2955 1
= 2960 5
imp 2961 89
all 2962
imp 2963 89
imp 2964 2935
imp 2959 2965
+ 1793 1
= 2967 17
imp 2968 89
all 2969
imp 2970 89
= 2967 5
imp 2972 89
all 2973
imp 2974 89
imp 123 2975
imp 2971 2976
all 2977
spec 140 1205 1329
spec 2978 1206 2979
spec 2966 0 2980
+ 1205 478
= 2982 1206
spec 2952 478 1329
+ 2881 579
= 2985 1
* 1 2236
+ 2987 478
= 1 2945
= 2945 1
+ 478 2987
+ 1 579
= 580 2992
spec 15 478 1329
spec 2993 2987 2994
= 2945 580
* 1 70
* 5 163
= 2998 59
spec 2711 1 2712
refl 2997
law 3001
subst 2999 70 2236 3000 3002
* 2236 1
* 2053 1
* 5 287
= 3005 3006
spec 85 17 2595
spec 3007 1 3008
* 70 1
* 163 5
= 3011 64
refl 3010
law 3013
subst 3012 70 2236 3000 3014
= 1 3011
spec 1858 1 1859
spec 2060 1 3017
subst 3016 3010 1205 3018 3014
subst 2940 3010 3004 3015 3019
subst 2940 3004 2997 3009 3020
subst 2940 2997 2987 3003 3021
refl 1206
law 3023
subst 2996 1205 2987 3022 3024
subst 2990 2991 2988 2995 3025
subst 2989 1206 2988 3026 3024
= 2985 2992
refl 2982
law 3029
subst 3028 1205 2987 3022 3030
subst 2986 2988 1206 3027 3031
mp 2983 2984 3032
intro 3033
mp 2954 2981 3034
imp 2990 2964
spec 125 1206 1329
spec 3036 0 3037
mp 2853 3038 1329
mp 2950 3035 3039
mp 2930 2944 3040
spec 112 1205 1329
mp 2925 3041 3042
mp 2854 2921 3043
intro 3044
= 2775 0
subst 3046 0 127 2635 2548
subst 2990 1207 0 3047 1329
mp 2853 3045 3048
mp 270 1329 3049
intro 3050
mp 2562 2852 3051
intro 3052
dne 3053
mp 270 1329 3054
intro 3055
spec 1191 5 1329
= 2508 0
refl 1
law 3059
subst 382 1 0 1329 3060
* 142 457
= 3062 1
mul0 127
law 3064
= 3062 853
* 127 457
refl 3067
law 3068
subst 3066 457 0 2868 3069
subst 3063 2491 0 3065 3070
subst 3058 0 1 3061 3071
subst 2990 1207 0 3072 1329
+ 579 1207
= 579 3074
+ 579 3067
= 1 3076
* 17 457
+ 478 3078
= 3076 1
= 3076 580
= 3067 1
= 3067 287
refl 3078
law 3084
subst 3083 457 0 2868 3085
subst 3082 2489 0 2529 3086
refl 3079
law 3088
subst 3081 3078 0 3087 3089
subst 3080 2544 478 2546 3090
subst 3077 3079 478 3091 3089
subst 3075 0 1 3061 3092
subst 2774 1206 0 3073 3093
mp 2650 3057 3094
mp 263 1329 3095
mp 206 3096 1329
intro 3097
mp 270 1329 3098
intro 3099
mp 207 3056 3100
intro 3101
dne 3102
intro 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
gen 3109
mp 1215 2561 3110
intro 3111
imp 431 1199
all 3113
all 3114
= 7 6
imp 3116 89
all 3117
imp 3118 89
= 7 183
imp 3120 89
all 3121
imp 3122 89
imp 3123 1199
spec 3114 208 1329
spec 3124 1 3125
spec 107 208 1329
mp 3119 3126 3127
gen 3128
intro 3129
all 3124
imp 3114 3131
all 3132
= 7 0
imp 3134 89
all 3135
imp 3136 89
imp 3137 1199
all 3138
ind 3114
spec 196 1 1329
= 184 0
imp 3142 89
all 3143
imp 3144 89
imp 112 201
imp 3145 3146
= 589 17
imp 3148 89
all 3149
imp 3150 89
= 589 5
imp 3152 89
all 3153
imp 3154 89
imp 123 3155
imp 3151 3156
all 3157
spec 140 208 1329
spec 3158 0 3159
spec 3147 1 3160
mp 3137 3161 1329
mp 112 3162 2903
mp 195 3141 3163
intro 3164
dne 3165
intro 3166
gen 3167
mp 3139 3140 3168
imp 388 620
imp 3170 89
imp 3171 89
all 3172
spec 656 5 1329
mp 532 3174 1329
= 70 127
imp 3176 89
all 3177
imp 3178 89
= 820 142
imp 3180 89
all 3181
imp 3182 89
= 327 5
imp 3184 89
all 3185
imp 3186 89
= 59 161
imp 3188 89
all 3189
imp 3190 89
= 1874 851
imp 3192 89
all 3193
imp 3194 89
imp 451 3195
= 2197 818
imp 3197 89
all 3198
imp 3199 89
imp 412 3200
all 3201
spec 1080 17 1329
spec 3202 5 3203
spec 3196 1 3204
* 1762 1
= 3206 478
imp 3207 89
all 3208
imp 3209 89
imp 3210 451
= 184 301
imp 3212 89
all 3213
imp 3214 89
= 7 298
imp 3216 89
all 3217
imp 3218 89
imp 3219 1199
spec 3220 5 1329
= 7 335
imp 3222 89
all 3223
imp 3224 89
* 51 5
spec 56 5 1329
= 25 17
imp 3228 89
all 3229
imp 3230 89
= 371 127
imp 3232 89
all 3233
imp 3234 89
= 371 142
imp 3236 89
all 3237
imp 3238 89
* 51 127
s 3240
+ 3241 1
= 3242 851
imp 3243 89
all 3244
imp 3245 89
imp 136 3246
imp 730 3247
imp 3239 3248
= 371 301
imp 3250 89
all 3251
imp 3252 89
* 51 17
s 3254
+ 3255 1
= 3256 818
imp 3257 89
all 3258
imp 3259 89
imp 123 3260
imp 250 3261
imp 3253 3262
all 3263
= 3256 163
imp 3265 89
all 3266
imp 3267 89
imp 123 3268
imp 250 3269
imp 3235 3270
all 3271
all 3272
spec 564 51 1329
spec 3273 17 3274
spec 3264 5 3275
spec 3249 5 3276
imp 381 725
imp 769 3278
all 3279
imp 3280 89
imp 3235 3281
mp 3235 1329 1329
intro 3283
intro 3284
mp 3282 1329 3285
intro 3286
dne 3287
mp 3235 3277 3288
= 0 5
imp 3290 89
= 2 17
imp 3292 89
all 3293
imp 3294 89
spec 2816 5 2817
spec 112 5 1329
mp 3295 3296 3297
= 274 1
= 287 2491
refl 5
law 3301
subst 624 5 0 1329 3302
refl 2489
law 3304
subst 3300 0 5 3303 3305
subst 3299 2489 0 2529 3306
subst 2745 69 142 1329 2747
subst 2629 69 0 3307 3308
mp 1771 1329 3309
intro 3310
subst 206 0 5 1329 2822
mp 263 3311 3312
intro 3313
mp 3291 3298 3314
mp 250 3289 3315
spec 107 5 1329
mp 3231 3316 3317
subst 3225 3226 5 3227 3318
subst 3155 69 142 1329 3319
mp 3215 3221 3320
spec 3211 1 3321
* 1762 579
* 3323 1
* 1762 478
= 3324 3325
imp 3326 89
all 3327
imp 3328 89
= 579 0
imp 3330 89
= 1762 0
imp 3332 89
* 1768 1762
* 3334 1
* 1768 5
= 3335 3336
imp 3337 89
all 3338
imp 3339 89
= 3206 5
imp 3341 89
all 3342
imp 3343 89
imp 3340 3344
imp 3333 3345
= 1768 0
imp 3347 89
* 2311 1
* 1798 5
= 3349 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 412
imp 3348 3355
all 3356
spec 1086 579 1329
spec 3357 478 3358
spec 3346 1186 3359
spec 1189 17 1329
spec 2794 17 2795
= 246 51
imp 3363 89
all 3364
imp 3365 89
imp 254 254
imp 3366 3367
imp 123 254
imp 250 3369
all 3370
spec 140 51 1329
spec 3371 51 3372
spec 3368 17 3373
+ 51 0
= 3375 51
spec 3364 0 1329
add0 51
law 3378
mp 3376 3377 3379
intro 3380
mp 3366 3374 3381
= 246 370
imp 3383 89
all 3384
imp 3385 89
imp 375 254
imp 3386 3387
spec 3371 370 3372
spec 3388 17 3389
spec 117 51 1329
mp 3386 3390 3391
mp 3235 3392 3288
mp 730 3382 3393
mp 730 3362 3394
mp 2828 3395 2780
intro 3396
mp 1082 3361 3397
mp 3331 3360 3398
= 3335 5
imp 3400 89
all 3401
imp 3402 89
* 579 1186
* 70 70
* 163 163
= 3406 1
* 1 579
* 1 3408
= 1 3325
= 3325 1
* 17 2987
* 5 2053
* 127 3413
= 3414 1
* 17 2236
* 1 3416
* 127 2053
* 5 3418
= 3419 59
= 3418 1
* 2236 17
spec 3007 17 3008
* 70 17
* 163 127
= 3425 1937
refl 3424
law 3427
subst 3426 70 2236 3000 3428
= 1 3425
spec 2060 17 3017
subst 3430 3424 3416 3431 3428
subst 3421 3424 3422 3429 3432
subst 3421 3422 3408 3423 3433
refl 3417
law 3435
subst 3420 3416 3408 3434 3436
* 2236 2236
spec 3007 2236 3008
* 70 2236
* 163 2053
* 1 2053
= 3441 3442
refl 3440
law 3444
subst 3443 70 2236 3000 3445
= 1 3441
spec 2060 2236 3017
subst 3447 3440 3412 3448 3445
subst 3415 3440 3438 3446 3449
subst 3415 3438 3417 3439 3450
subst 3415 3417 3409 3437 3451
* 17 1205
* 127 2881
= 3454 287
refl 3453
law 3456
subst 3455 1205 2987 3022 3457
* 127 287
= 3206 3459
spec 1858 17 1859
spec 3460 1186 3461
subst 3411 3453 3412 3458 3462
subst 3411 3412 3409 3452 3463
refl 3404
law 3465
subst 3410 3404 3409 3464 3466
* 2053 2053
= 3468 1
subst 3469 3417 3409 3437 3439
* 2236 70
* 2053 163
= 3472 3005
refl 3471
law 3474
subst 3473 70 2236 3000 3475
* 1 163
= 3406 3477
refl 3405
law 3479
subst 3478 70 2236 3000 3480
subst 3407 3471 3438 3476 3481
subst 3407 3438 3409 3470 3482
subst 3407 3409 3404 3467 3483
= 1186 3406
= 1 163
refl 70
law 3487
subst 3486 70 127 1329 3488
subst 2632 127 70 3489 2634
subst 3485 70 127 3490 3480
subst 2677 3405 3404 3484 3491
= 59 1798
imp 3493 89
all 3494
imp 3495 89
* 579 478
= 1798 1
= 1 3323
= 3323 1
* 5 2692
* 17 3501
* 17 1119
* 127 3503
= 3504 1
* 69 2692
* 274 1119
* 1 1119
= 3507 3508
refl 3506
law 3510
subst 3509 69 2692 2713 3511
= 1 3507
spec 2719 2692 2720
subst 3513 3506 3502 3514 3511
subst 3505 3506 2693 3512 3515
subst 3505 2693 2697 2728 3516
subst 3505 2697 2682 2727 3517
* 17 478
* 17 3519
* 127 579
* 127 3521
= 3522 287
= 3521 1
* 5 69
* 17 274
= 3526 70
refl 3525
law 3528
subst 3527 69 2692 2713 3529
* 2692 5
spec 2705 5 2706
* 69 5
* 274 17
= 3534 2236
refl 3533
law 3536
subst 3535 69 2692 2713 3537
= 1 3534
spec 2719 5 2720
subst 3539 3533 3519 3540 3537
subst 3524 3533 3531 3538 3541
subst 3524 3531 3525 3532 3542
subst 3524 3525 3501 3530 3543
refl 3520
law 3545
subst 3523 3519 3501 3544 3546
spec 3460 478 3461
subst 3500 3520 3502 3547 3548
subst 3500 3502 2682 3518 3549
refl 3497
law 3551
subst 3499 3497 2682 3550 3552
subst 2680 2682 3497 3553 2742
= 1 301
refl 142
law 3556
subst 3555 142 69 3308 3557
subst 2744 69 142 3558 2739
subst 3498 2678 3497 3554 3559
subst 3496 1768 3497 3560 1329
subst 3403 1762 3404 3492 3561
mp 3329 3399 3562
mp 1197 3322 3563
mp 412 3205 3564
subst 3191 69 142 1329 3565
subst 3187 70 127 1329 3566
mp 3183 1329 3567
intro 3568
gen 3569
mp 3178 1329 3570
intro 3571
dne 3572
intro 3573
= 70 1762
imp 3575 89
all 3576
imp 3577 89
imp 3179 89
imp 3578 3179
imp 3179 3578
imp 3581 89
imp 3580 3582
imp 619 1174
all 3584
imp 891 380
imp 379 3586
all 3587
= 59 1768
imp 3589 89
all 3590
imp 3591 89
imp 3592 769
imp 769 3592
imp 3594 89
imp 3593 3595
imp 3596 89
imp 3588 3597
imp 1099 380
imp 379 3599
all 3600
= 59 336
imp 3602 89
all 3603
imp 3604 89
imp 3605 379
imp 379 3605
imp 3607 89
imp 3606 3608
imp 3609 89
imp 3601 3610
all 3611
spec 1184 17 1329
spec 3612 17 3613
spec 3598 5 3614
mp 3280 1329 1329
intro 3616
intro 3617
mp 3282 1329 3618
intro 3619
dne 3620
spec 3279 1 3621
mp 619 3622 1329
mp 381 3623 1329
subst 891 1 17 3624 1329
mp 1095 1329 3625
intro 3626
dne 3627
intro 3628
intro 3629
gen 3630
mp 3585 3615 3631
mp 3580 1329 1329
intro 3633
intro 3634
mp 3583 3632 3635
intro 3636
dne 3637
mp 3578 3638 1329
mp 3179 1329 3639
intro 3640
mp 3179 1329 1329
intro 3642
mp 3579 3641 3643
intro 3644
dne 3645
intro 3646
* 1768 1
= 3648 1762
imp 3649 89
all 3650
imp 3651 89
= 70 1768
imp 3653 89
all 3654
imp 3655 89
= 287 1798
imp 3657 89
all 3658
imp 3659 89
= 1814 5
imp 3661 89
all 3662
imp 3663 89
imp 3664 451
imp 3660 3665
= 853 17
imp 3667 89
all 3668
imp 3669 89
= 853 5
imp 3671 89
all 3672
imp 3673 89
imp 412 3674
imp 3670 3675
all 3676
spec 455 5 1329
spec 3677 1762 3678
spec 3666 579 3679
= 70 142
imp 3681 89
all 3682
imp 3683 89
= 287 818
imp 3685 89
all 3686
imp 3687 89
imp 1091 3688
= 853 69
imp 3690 89
all 3691
imp 3692 89
imp 3670 3693
all 3694
spec 664 5 1329
spec 3695 127 3696
spec 3689 127 3697
mp 3684 3698 1329
mp 3656 3680 3699
mp 3652 3700 1329
mp 3578 3647 3701
mp 3179 3574 3702
mp 878 1329 3703
intro 3704
gen 3705
mp 618 1329 3706
intro 3707
dne 3708
intro 3709
mp 619 1329 1329
intro 3711
intro 3712
mp 3170 1329 3713
intro 3714
dne 3715
mp 619 3710 3716
intro 3717
mp 388 1329 1329
intro 3719
intro 3720
mp 3170 1329 3721
intro 3722
dne 3723
mp 388 3718 3724
intro 3725
mp 3171 3726 1329
mp 447 1329 3727
intro 3728
gen 3729
mp 3173 3175 3730
intro 3731
dne 3732
mp 412 1329 3733
intro 3734
subst 624 5 51 1329 3302
spec 97 1 1329
subst 379 51 5 3736 3737
mp 412 1329 3738
intro 3739
mp 532 3735 3740
intro 3741
dne 3742
mp 412 1329 3743
intro 3744
= 48 478
imp 3746 89
all 3747
imp 3748 89
* 5 0
= 3750 1
spec 410 0 1329
= 2489 1
spec 1191 1 1329
mp 1187 3754 1329
subst 382 1 0 3755 3060
mul0 5
law 3757
subst 3753 0 1 3756 3758
mp 3751 3752 3759
intro 3760
intro 3761
spec 407 1186 1329
mp 3749 3763 1329
mp 1187 3762 3764
intro 3765
= 59 579
imp 3767 89
all 3768
imp 3769 89
= 1186 457
refl 457
law 3772
subst 3771 0 5 3303 3773
subst 2774 457 0 2868 3774
subst 3770 478 0 3775 1329
mp 3749 3766 3776
mp 412 1329 3777
intro 3778
mp 264 3745 3779
intro 3780
dne 3781
intro 3782
gen 3783
intro 3784
imp 919 1199
spec 3786 1 1329
= 184 127
imp 3788 89
all 3789
imp 3790 89
imp 136 201
imp 3791 3792
spec 3158 5 3159
spec 3793 17 3794
mp 431 3795 1329
= 184 507
imp 3797 89
all 3798
imp 3799 89
= 589 6
imp 3801 89
all 3802
imp 3803 89
imp 3804 136
spec 368 5 1329
spec 3805 17 3806
mp 3800 3807 1329
mp 1063 3796 3808
mp 709 3787 3809
intro 3810
gen 3811
mp 3114 3785 3812
intro 3813
gen 3814
intro 3815
gen 3816
mp 3133 3169 3817
mp 3115 3130 3818
mp 1200 3112 3819
intro 3820
spec 1189 1 1329
mp 207 3822 1329
mp 1187 3823 1329
intro 3824
dne 3825
mp 206 1329 3826
intro 3827
mp 206 1329 1329
intro 3829
mp 207 3828 3830
intro 3831
dne 3832
intro 3833
gen 3834
mp 1192 3821 3835
intro 3836
= 0 1186
spec 2794 1186 2795
mp 2890 3839 2910
= 1 478
refl 1186
law 3842
subst 3841 1186 0 1329 3843
mp 3838 3840 3844
intro 3845
intro 3846
gen 3847
mp 1190 3837 3848
intro 3849
imp 1123 379
imp 379 1123
imp 3852 89
imp 3851 3853
= 59 1851
imp 3855 89
all 3856
imp 3857 89
imp 3858 619
imp 619 3858
imp 3860 89
imp 3859 3861
imp 3862 89
imp 3588 3863
imp 3191 769
imp 769 3191
imp 3866 89
imp 3865 3867
imp 3868 89
imp 1160 3869
all 3870
spec 1172 5 1329
spec 3871 17 3872
spec 3864 1 3873
mp 1176 3874 1329
mp 3851 1329 1329
intro 3876
intro 3877
mp 3854 3875 3878
intro 3879
dne 3880
subst 412 69 2692 2713 1329
mp 1123 3881 3882
intro 3883
mp 1177 1329 3884
subst 2745 69 2692 2713 2747
= 70 163
imp 3887 89
all 3888
imp 3889 89
imp 3179 3890
spec 664 1 1329
spec 663 5 3892
spec 3891 17 3893
mp 379 3894 1329
subst 412 2692 69 3886 3895
intro 3896
mp 1178 3885 3897
intro 3898
intro 3899
gen 3900
gen 3901
gen 3902
mp 1185 3850 3903
intro 3904
* 17 51
spec 53 17 1329
= 59 163
imp 3908 89
all 3909
imp 3910 89
imp 619 1145
imp 379 3912
all 3913
imp 3914 89
imp 1141 3915
imp 3916 89
imp 3917 89
imp 97 3918
imp 3919 89
= 55 127
imp 3921 89
all 3922
imp 3923 89
imp 769 1145
imp 619 3925
all 3926
imp 3927 89
imp 3924 3928
imp 3929 89
imp 3930 89
imp 1141 3931
imp 3932 89
= 59 335
imp 3934 89
all 3935
imp 3936 89
* 142 51
= 59 3938
imp 3939 89
all 3940
imp 3941 89
imp 3937 3942
imp 3191 3943
imp 3933 3944
= 55 142
imp 3946 89
all 3947
imp 3948 89
imp 891 1145
imp 769 3950
all 3951
imp 3952 89
imp 3949 3953
imp 3954 89
imp 3955 89
imp 3924 3956
imp 3957 89
= 59 3906
imp 3959 89
all 3960
imp 3961 89
imp 1118 3962
imp 1123 3963
imp 3958 3964
all 3965
imp 1099 769
imp 891 3967
all 3968
imp 3969 89
imp 1091 3970
imp 3971 89
imp 3972 89
imp 1095 3973
imp 3974 89
imp 1113 1123
imp 1118 3976
imp 3975 3977
all 3978
all 3979
spec 1130 1 1329
spec 1129 5 3981
spec 3980 51 3982
spec 3966 17 3983
spec 3945 1 3984
spec 1156 1 1329
spec 1155 5 3986
mp 1160 3987 1329
mp 3920 3985 3988
= 2236 70
spec 3909 17 1329
subst 3486 70 2236 3000 3488
mp 3990 3991 3992
intro 3993
mp 3911 3989 3994
mp 1164 3995 1329
subst 412 3906 17 3907 3996
intro 3997
mp 1165 1329 3998
= 70 851
imp 4000 89
all 4001
imp 4002 89
imp 3684 4003
spec 663 17 3892
spec 4004 5 4005
mp 619 4006 1329
intro 4007
mp 1166 3999 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
mp 1173 3905 4014
intro 4015
spec 97 5 1329
mp 1141 1329 4017
mp 97 1329 3737
spec 1133 1 1329
spec 1132 51 4020
imp 769 1158
spec 4022 1 1329
mp 619 4023 1329
mp 379 4024 1329
mp 380 4021 4025
intro 4026
intro 4027
gen 4028
mp 1148 4019 4029
intro 4030
mp 1151 4018 4031
intro 4032
intro 4033
gen 4034
gen 4035
mp 1157 4016 4036
intro 4037
spec 92 5 1329
subst 451 5 1 1329 4039
intro 4040
gen 4041
gen 4042
mp 1134 4038 4043
intro 4044
= 59 1894
imp 4046 89
all 4047
imp 4048 89
= 59 1834
imp 4050 89
all 4051
imp 4052 89
* 142 297
= 59 4054
imp 4055 89
all 4056
imp 4057 89
= 59 1841
imp 4059 89
all 4060
imp 4061 89
imp 4062 379
imp 4058 4063
all 4064
imp 4065 89
imp 4053 4066
imp 4067 89
imp 4068 89
imp 4049 4069
imp 4070 89
imp 4071 89
all 4072
* 301 307
= 59 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 770
all 4079
imp 4080 89
imp 379 4081
imp 4082 89
imp 4083 89
imp 4058 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
spec 1071 2043 1329
spec 4089 2053 4090
= 70 1851
imp 4092 89
all 4093
imp 4094 89
= 287 1834
imp 4096 89
all 4097
imp 4098 89
= 287 1894
imp 4100 89
all 4101
imp 4102 89
mp 4068 1329 1329
intro 4104
intro 4105
mp 4070 1329 4106
intro 4107
dne 4108
mp 4065 1329 1329
intro 4110
intro 4111
mp 4067 4109 4112
intro 4113
dne 4114
spec 4064 17 4115
= 1109 1109
spec 4101 301 1329
refl 1109
law 4119
mp 4117 4118 4120
intro 4121
mp 4103 4116 4122
= 1114 1114
spec 4097 142 1329
refl 1114
law 4126
mp 4124 4125 4127
intro 4128
mp 4099 4123 4129
= 287 2039
imp 4131 89
all 4132
imp 4133 89
= 70 2039
imp 4135 89
all 4136
imp 4137 89
imp 451 3674
imp 878 4139
= 820 17
imp 4141 89
all 4142
imp 4143 89
= 820 5
imp 4145 89
all 4146
imp 4147 89
imp 412 4148
imp 4144 4149
all 4150
spec 455 17 1329
spec 4151 5 4152
spec 4140 1851 4153
= 287 1841
imp 4155 89
all 4156
imp 4157 89
= 287 4054
imp 4159 89
all 4160
imp 4161 89
* 301 297
= 59 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 619
imp 4078 4168
= 70 1841
imp 4170 89
all 4171
imp 4172 89
all 4169
imp 4174 89
imp 4173 4175
= 70 4054
imp 4177 89
all 4178
imp 4179 89
imp 4176 89
imp 4181 89
imp 4180 4182
mp 4181 1329 1329
intro 4184
intro 4185
mp 4183 1329 4186
intro 4187
dne 4188
mp 4174 1329 1329
intro 4190
intro 4191
mp 4176 4189 4192
intro 4193
dne 4194
spec 4169 17 4195
mp 4162 4196 1329
mp 4158 4197 1329
mp 447 4154 4198
= 59 2049
imp 4200 89
all 4201
imp 4202 89
= 2111 332
imp 4204 89
all 4205
imp 4206 89
imp 412 4207
all 4208
spec 1080 127 1329
spec 4209 1 4210
spec 3201 142 4211
= 59 297
imp 4213 89
all 4214
imp 4215 89
= 59 307
imp 4217 89
all 4218
imp 4219 89
imp 4216 1099
imp 4220 4221
= 820 298
imp 4223 89
all 4224
imp 4225 89
all 4222
imp 4227 89
imp 4226 4228
= 820 297
imp 4230 89
all 4231
imp 4232 89
imp 4229 89
imp 4234 89
imp 4233 4235
mp 4234 1329 1329
intro 4237
intro 4238
mp 4236 1329 4239
intro 4240
dne 4241
mp 4227 1329 1329
intro 4243
intro 4244
mp 4229 4242 4245
intro 4246
dne 4247
spec 4222 1 4248
= 1855 4054
imp 4250 89
all 4251
imp 4252 89
imp 1771 89
imp 3200 412
imp 4254 4255
= 301 0
imp 4257 89
imp 4207 412
imp 4258 4259
all 4260
spec 1086 127 1329
spec 4261 1 4262
spec 4256 298 4263
mp 2562 4264 1329
= 1 851
refl 287
law 4267
subst 4266 287 5 1329 4268
mp 4180 1329 1329
intro 4270
intro 4271
mp 4183 1329 4272
intro 4273
dne 4274
subst 4078 5 287 4269 4275
mp 4253 4265 4276
mp 4216 4249 4277
= 1855 1841
imp 4279 89
all 4280
imp 4281 89
spec 4256 301 4263
mp 2562 4283 1329
mp 4173 1329 1329
intro 4285
intro 4286
mp 4176 4189 4287
intro 4288
dne 4289
subst 4167 5 287 4269 4290
mp 4282 4284 4291
mp 1099 4278 4292
mp 891 4212 4293
subst 4203 287 5 1329 4294
mp 4138 4199 4295
mp 4134 1329 4296
intro 4297
gen 4298
mp 450 4130 4299
intro 4300
dne 4301
mp 4095 1329 4302
intro 4303
gen 4304
mp 4073 4091 4305
intro 4306
dne 4307
mp 1123 1329 4308
intro 4309
= 1 1119
= 1937 0
spec 49 17 1329
subst 4312 0 5 3303 4313
refl 2692
law 4315
subst 4311 2692 0 4314 4316
spec 102 1 1329
subst 412 0 2692 4317 4318
mp 1123 1329 4319
intro 4320
mp 264 4310 4321
intro 4322
dne 4323
intro 4324
intro 4325
intro 4326
gen 4327
gen 4328
gen 4329
gen 4330
gen 4331
mp 1131 4045 4332
intro 4333
spec 445 1 1329
= 142 208
imp 4336 89
all 4337
spec 213 127 1329
mp 2562 4339 1329
= 163 17
* 163 208
= 4342 235
* 161 208
* 127 208
= 4344 4345
= 161 127
imp 4346 4347
* 329 208
= 4349 236
= 329 5
imp 4350 4351
all 4352
spec 244 163 1329
spec 4353 17 4354
spec 4348 1 4355
= 1228 287
* 161 301
= 4358 1
* 335 5
* 302 17
= 4361 1
subst 4362 161 1114 2269 1329
* 5 1851
= 1 4361
* 1851 5
* 2039 17
= 4367 1
* 127 2043
* 142 1109
= 4370 1
* 2053 142
spec 2057 142 2063
* 163 142
= 4358 2104
refl 4374
law 4376
subst 4375 163 2053 2069 4377
= 1 4358
spec 2075 142 2076
subst 4379 4374 4369 4380 4377
subst 4371 4374 4372 4378 4381
subst 4371 4372 4364 4373 4382
* 127 851
* 142 336
= 4385 853
refl 4384
law 4387
subst 4386 851 2043 2131 4388
spec 2157 5 2158
subst 4368 4384 4369 4389 4390
subst 4368 4369 4364 4383 4391
= 4361 2236
refl 4360
law 4394
subst 4393 335 1851 2163 4395
subst 4362 4366 4364 4392 4396
subst 4365 4360 4364 4397 4395
subst 4359 4372 4364 4373 4378
subst 4359 4364 4360 4398 4399
subst 4359 4360 1114 4363 4400
subst 4357 142 208 1329 4401
mp 4343 4356 4402
mp 4341 1329 4403
intro 4404
gen 4405
mp 4338 4340 4406
intro 4407
dne 4408
mp 409 4335 4409
intro 4410
mp 447 1329 4411
intro 4412
gen 4413
mp 1076 1329 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
mp 1087 4334 4422
intro 4423
= 1874 161
imp 4425 89
all 4426
imp 4427 89
spec 4426 1 1329
= 4360 1
* 142 163
= 4431 853
refl 2718
law 4433
subst 4432 70 5 1329 4434
= 1 4431
= 4431 1
* 127 2236
* 142 2053
= 4439 1
* 5 335
= 4441 59
refl 2736
law 4443
subst 4442 274 1119 1869 4444
* 1937 17
spec 2594 17 2596
* 287 17
* 851 127
= 4449 1937
refl 4448
law 4451
subst 4450 287 1937 2587 4452
= 1 4449
spec 1857 17 2605
subst 4454 4448 4438 4455 4452
subst 4440 4448 4446 4453 4456
subst 4440 4446 2736 4447 4457
subst 4440 2736 3508 4445 4458
subst 4432 70 2236 3000 4434
subst 4437 4438 3508 4459 4460
subst 4436 2718 3508 4461 4434
= 4366 1
* 17 1937
= 4369 1
* 2236 127
spec 3007 127 3008
* 70 127
= 4374 1866
refl 4468
law 4470
subst 4469 70 2236 3000 4471
= 1 4374
spec 2060 127 3017
subst 4473 4468 4464 4474 4471
subst 4465 4468 4466 4472 4475
subst 4465 4466 3508 4467 4476
= 4384 287
refl 2704
law 4479
subst 4478 287 1937 2587 4480
spec 1854 1 1860
subst 4463 2704 4464 4481 4482
subst 4463 4464 3508 4477 4483
= 4360 64
refl 1073
law 4486
subst 4485 274 1119 1869 4487
subst 4430 2703 3508 4484 4488
subst 4430 3508 2718 4462 4489
subst 4430 2718 163 4435 4490
mp 1074 4429 4491
intro 4492
mp 4428 1329 4493
intro 4494
gen 4495
mp 411 1329 4496
intro 4497
dne 4498
intro 4499
gen 4500
gen 4501
gen 4502
mp 1081 4424 4503
intro 4504
= 128 127
imp 4506 89
all 4507
imp 4508 89
imp 891 770
all 4510
imp 4511 89
imp 379 4512
imp 4513 89
imp 4514 89
imp 769 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4509 4520
= 25 142
imp 4522 89
all 4523
imp 4524 89
imp 4525 1066
all 4526
spec 1069 5 1329
spec 4527 5 4528
spec 4521 1 4529
mp 3231 4530 3317
gen 4531
gen 4532
mp 1072 4505 4533
intro 4534
= 25 507
imp 4536 89
all 4537
imp 4538 89
imp 4539 1066
all 4540
all 4541
imp 1069 4542
all 4543
= 25 0
imp 4545 89
all 4546
imp 4547 89
imp 4548 1066
all 4549
all 4550
ind 1069
imp 619 671
all 4553
imp 4554 89
imp 92 4555
imp 4556 89
imp 4557 89
imp 379 4558
imp 4559 89
spec 1064 1 1329
= 70 17
imp 4562 89
all 4563
imp 4564 89
imp 619 619
imp 379 4566
all 4567
imp 4568 89
imp 4565 4569
imp 4570 89
imp 4571 89
imp 412 4572
imp 4573 89
spec 669 5 1329
mp 4548 4575 1329
subst 624 5 0 4576 3302
spec 679 1 1329
subst 4574 0 5 4577 4578
mp 4560 4561 4579
intro 4580
intro 4581
gen 4582
gen 4583
mp 4551 4552 4584
imp 724 382
= 731 17
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 709 4591
imp 4592 89
imp 730 4593
imp 4594 89
imp 4586 4595
imp 4596 89
imp 4597 89
all 4598
spec 764 1 1329
spec 763 5 4600
imp 1053 89
all 4602
imp 4603 89
imp 908 89
all 4605
= 8 142
imp 4607 89
all 4608
imp 4609 89
= 25 301
imp 4611 89
all 4612
imp 4613 89
imp 4614 1066
= 25 298
imp 4616 89
all 4617
imp 4618 89
imp 4619 1066
all 4620
spec 4621 1 1329
spec 4615 17 4622
= 7 547
imp 4624 89
all 4625
imp 4626 89
spec 368 1 1329
spec 367 127 4628
= 128 547
imp 4630 89
all 4631
imp 4632 89
= 143 5
imp 4634 89
all 4635
imp 4636 89
imp 4637 201
imp 1033 4638
spec 3158 17 3159
spec 4639 507 4640
mp 4594 1329 1329
intro 4642
intro 4643
mp 4596 1329 4644
intro 4645
dne 4646
mp 730 4647 2840
mp 709 1329 1329
intro 4649
intro 4650
mp 4592 4648 4651
intro 4652
dne 4653
mp 709 4641 4654
mp 4633 4655 1329
mp 4627 4629 4656
mp 4610 4623 4657
imp 1099 892
all 4659
imp 4660 89
imp 769 4661
imp 4662 89
imp 4663 89
imp 891 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
spec 4667 1 1329
= 17 127
imp 1771 4671
+ 820 127
= 4673 142
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 970 4678
imp 4679 89
imp 2800 4680
imp 4681 89
imp 4672 4682
imp 4683 89
imp 1099 379
imp 769 4685
all 4686
imp 4687 89
imp 891 4688
imp 4689 89
imp 4690 89
imp 619 4691
imp 4692 89
imp 4693 4666
imp 4684 4694
= 5 142
imp 4257 4696
= 246 298
imp 4698 89
all 4699
imp 4700 89
= 184 298
imp 4702 89
all 4703
imp 4704 89
+ 327 17
= 4706 301
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4701 4713
imp 4714 89
imp 4697 4715
imp 4716 89
imp 4216 379
imp 619 4718
all 4719
imp 4720 89
imp 1099 4721
imp 4722 89
imp 4723 89
imp 379 4724
imp 4725 89
imp 4216 4685
all 4727
imp 4728 89
imp 891 4729
imp 4730 89
imp 4731 89
imp 1099 4732
imp 4733 89
imp 4726 4734
imp 4717 4735
all 4736
= 298 0
imp 4738 1024
= 246 297
imp 4740 89
all 4741
imp 4742 89
= 184 297
imp 4744 89
all 4745
imp 4746 89
+ 333 17
= 4748 127
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4743 4755
imp 4756 89
imp 4739 4757
imp 4758 89
imp 4220 379
imp 619 4760
all 4761
imp 4762 89
imp 4216 4763
imp 4764 89
imp 4765 89
imp 379 4766
imp 4767 89
imp 4220 779
all 4769
imp 4770 89
imp 619 4771
imp 4772 89
imp 4773 89
imp 4216 4774
imp 4775 89
imp 4768 4776
imp 4759 4777
all 4778
all 4779
spec 1058 127 1329
spec 4780 17 4781
spec 4737 5 4782
spec 4695 1 4783
mp 1045 4784 1329
mp 908 4785 1329
mp 1053 4670 4786
intro 4787
mp 4669 1329 4788
intro 4789
gen 4790
mp 4606 4658 4791
intro 4792
dne 4793
mp 4604 1329 4794
intro 4795
gen 4796
mp 4599 4601 4797
intro 4798
dne 4799
mp 1066 1329 4800
intro 4801
subst 4574 0 5 3303 4578
mp 4560 4561 4803
intro 4804
mp 1066 1329 4805
intro 4806
mp 264 4802 4807
intro 4808
dne 4809
intro 4810
gen 4811
gen 4812
intro 4813
gen 4814
mp 4544 4585 4815
mp 1070 4535 4816
intro 4817
imp 891 4685
all 4819
imp 4820 89
imp 891 4821
imp 4822 89
imp 4823 89
imp 769 4824
imp 4825 89
imp 4826 4666
imp 1099 770
all 4828
imp 4829 89
imp 379 4830
imp 4831 89
imp 4832 89
imp 891 4833
imp 4834 89
imp 619 4685
all 4836
imp 4837 89
imp 891 4838
imp 4839 89
imp 4840 89
imp 379 4841
imp 4842 89
imp 4835 4843
all 4844
spec 790 17 1329
spec 4845 127 4846
spec 4827 1 4847
+ 142 820
= 829 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
+ 142 332
+ 301 327
= 4857 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4693 4826
imp 4865 4866
+ 301 326
+ 127 333
= 4868 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 891 4718
all 4877
imp 4878 89
imp 1099 4879
imp 4880 89
imp 4881 89
imp 769 4882
imp 4883 89
imp 4884 4726
imp 4876 4885
all 4886
+ 142 1426
+ 127 1384
= 4888 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 769 4760
all 4897
imp 4898 89
imp 4216 4899
imp 4900 89
imp 4901 89
imp 619 4902
imp 4903 89
imp 4904 4768
imp 4896 4905
all 4906
all 4907
spec 913 127 1329
spec 4908 5 4909
spec 4887 17 4910
spec 4867 1 4911
imp 1771 725
+ 820 5
= 4914 142
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 979 4919
imp 4920 89
imp 2800 4921
imp 4922 89
imp 4913 4923
imp 4924 89
+ 17 332
= 4926 4858
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4925 4933
imp 263 2632
= 749 301
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 431 4940
imp 4941 89
imp 250 4942
imp 4943 89
imp 4935 4944
imp 4945 89
+ 298 287
= 806 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4946 4954
all 4955
spec 1021 17 1329
spec 4956 127 4957
spec 4934 5 4958
mp 1045 4959 1329
mp 4856 4912 4960
mp 908 4961 1329
mp 900 4848 4962
intro 4963
intro 4964
gen 4965
gen 4966
gen 4967
gen 4968
mp 1059 4818 4969
intro 4970
imp 724 206
+ 163 1
= 4973 142
imp 4974 89
imp 919 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 730 4980
imp 4981 89
imp 4972 4982
imp 4983 89
imp 4984 89
all 4985
= 710 301
imp 4987 89
imp 709 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 250 4993
imp 4994 89
imp 937 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
spec 945 17 1329
spec 5000 5 5001
+ 301 853
= 852 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
spec 5008 1 1329
+ 5 70
+ 127 2489
= 5012 5013
spec 1013 0 1329
= 806 1
+ 163 17
= 5017 1
+ 142 2491
= 1 5019
= 5019 1
+ 127 0
add0 127
law 5023
= 5019 143
refl 5013
law 5026
subst 5025 2489 0 2529 5027
subst 5021 5022 127 5024 5028
subst 5020 5013 127 5029 5027
= 5 127
imp 724 5031
+ 287 17
= 5033 142
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 3791 5038
imp 5039 89
imp 730 5040
imp 5041 89
imp 5032 5042
imp 5043 89
imp 1023 263
= 162 301
imp 5046 89
imp 979 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 1029 5052
imp 5053 89
imp 5045 5054
imp 5055 89
imp 1023 2632
+ 853 5
= 5058 301
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 919 5063
imp 5064 89
imp 1029 5065
imp 5066 89
imp 5057 5067
imp 5068 89
imp 5069 4974
imp 5056 5070
imp 1771 263
+ 336 1
= 5073 298
imp 5074 89
imp 3219 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 2800 5080
imp 5081 89
imp 5072 5082
imp 5083 89
imp 1771 3555
= 4914 298
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 979 5090
imp 5091 89
imp 2800 5092
imp 5093 89
imp 5085 5094
imp 5095 89
imp 5096 981
imp 5084 5097
all 5098
= 920 297
imp 5100 89
imp 919 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 730 5106
imp 5107 89
imp 915 5108
imp 5109 89
= 1 298
imp 724 5111
= 731 297
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 709 5117
imp 5118 89
imp 730 5119
imp 5120 89
imp 5112 5121
imp 5122 89
= 710 298
imp 5123 5124
imp 5110 5125
all 5126
all 5127
spec 1009 127 1329
spec 5128 17 5129
spec 5099 1 5130
spec 5071 5 5131
mp 4984 5132 1329
mp 5044 5133 1329
subst 5018 127 5013 5030 5134
+ 2236 5
= 1 5017
= 5017 42
refl 749
law 5139
subst 5138 70 2236 3000 5140
subst 5137 749 5136 5141 5140
+ 5 2236
= 25 42
spec 15 5 1329
spec 5144 2236 5145
= 806 25
refl 5012
law 5148
subst 5147 70 2236 3000 5149
subst 5016 5143 5136 5146 5150
subst 5016 5136 749 5142 5151
subst 5016 749 5013 5135 5152
mp 5014 5015 5153
intro 5154
mp 1015 5011 5155
intro 5156
mp 5010 1329 5157
intro 5158
gen 5159
mp 4986 5002 5160
intro 5161
dne 5162
intro 5163
gen 5164
gen 5165
gen 5166
mp 1022 4971 5167
intro 5168
imp 1023 724
+ 335 1
= 5171 301
imp 5172 89
imp 979 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 1029 5178
imp 5179 89
imp 5170 5180
imp 5181 89
imp 5069 924
imp 5182 5183
imp 1029 5184
imp 5096 984
imp 5084 5186
imp 2800 5187
all 5188
imp 5124 89
imp 709 5190
imp 5191 89
imp 5123 5192
imp 5110 5193
imp 730 5194
all 5195
all 5196
spec 1003 127 1329
spec 5197 17 5198
spec 5189 5 5199
spec 5185 1 5200
mp 730 5201 2840
mp 931 5202 1329
mp 742 5203 1329
mp 711 1329 1329
intro 5205
intro 5206
mp 713 5204 5207
intro 5208
dne 5209
mp 711 1329 5210
intro 5211
+ 274 5
= 5213 1
mp 726 1329 1329
intro 5215
intro 5216
mp 741 1329 5217
intro 5218
dne 5219
mp 724 5220 1329
spec 3 1 1329
= 5213 13
* 0 5
spec 49 5 1329
= 274 2236
subst 5226 17 0 1329 2747
subst 3299 5224 0 5225 5227
refl 710
law 5229
subst 5223 69 0 5228 5230
subst 5214 2 1 5222 5231
subst 5214 1 127 5221 5232
mp 711 1329 5233
intro 5234
mp 1082 5212 5235
intro 5236
dne 5237
intro 5238
intro 5239
gen 5240
gen 5241
gen 5242
gen 5243
mp 1010 5169 5244
intro 5245
mp 928 1329 1329
intro 5247
intro 5248
mp 930 1329 5249
intro 5250
dne 5251
mp 730 5252 1329
= 5213 142
imp 5254 89
imp 1033 5255
imp 5256 89
= 1034 301
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 1033 5262
imp 5263 89
imp 970 5259
imp 5265 89
+ 302 1
= 5267 298
imp 5268 89
imp 3219 5269
imp 5270 89
= 127 1
imp 1024 89
imp 5272 5273
+ 335 5
= 5275 301
imp 5276 89
imp 3215 5277
imp 5278 89
= 589 298
imp 5280 89
all 5281
imp 5282 89
+ 302 17
= 5284 298
imp 5285 89
imp 5283 5286
imp 5287 89
+ 818 1
= 5289 298
imp 5290 89
imp 3219 5291
imp 5292 89
= 142 5
imp 5294 987
imp 5295 89
imp 5293 5296
imp 5288 5297
= 548 297
imp 5299 89
all 5300
imp 5301 89
+ 1357 127
= 5303 297
imp 5304 89
imp 5302 5305
imp 5306 89
= 7 297
imp 5308 89
all 5309
imp 5310 89
+ 332 1
= 5312 297
imp 5313 89
imp 5311 5314
imp 5315 89
= 301 5
imp 5272 89
imp 5317 5318
imp 5319 89
imp 5316 5320
imp 5307 5321
all 5322
= 589 307
imp 5324 89
all 5325
imp 5326 89
+ 299 17
= 5328 307
imp 5329 89
imp 5327 5330
imp 5331 89
= 7 307
imp 5333 89
all 5334
imp 5335 89
+ 326 1
= 5337 307
imp 5338 89
imp 5336 5339
imp 5340 89
= 298 5
imp 5342 987
imp 5343 89
imp 5341 5344
imp 5332 5345
all 5346
all 5347
= 589 1242
imp 5349 89
all 5350
imp 5351 89
+ 1372 17
= 5353 1242
imp 5354 89
imp 5352 5355
imp 5356 89
= 7 1242
imp 5358 89
all 5359
imp 5360 89
+ 1426 1
= 5362 1242
imp 5363 89
imp 5361 5364
imp 5365 89
imp 5366 989
imp 5357 5367
all 5368
all 5369
all 5370
= 971 1246
imp 5372 89
imp 970 5373
imp 5374 89
= 980 1246
imp 5376 89
imp 979 5377
imp 5378 89
imp 5379 989
imp 5375 5380
all 5381
all 5382
all 5383
all 5384
spec 996 301 1329
spec 5385 142 5386
spec 5371 127 5387
spec 5348 5 5388
spec 5323 1 5389
spec 5298 17 5390
mp 5279 5391 1329
mp 5266 5392 1329
mp 1024 1329 1329
intro 5394
intro 5395
mp 5274 5393 5396
intro 5397
dne 5398
subst 5271 5 17 5399 1329
intro 5400
mp 970 1329 1329
mp 5258 5402 1329
intro 5403
mp 5266 5401 5404
mp 975 1329 5405
intro 5406
gen 5407
mp 5260 1329 5408
intro 5409
dne 5410
intro 5411
mp 5261 1329 1329
intro 5413
intro 5414
mp 5263 1329 5415
intro 5416
dne 5417
mp 5261 5412 5418
intro 5419
mp 1033 1329 1329
intro 5421
intro 5422
mp 5263 1329 5423
intro 5424
dne 5425
mp 1033 5420 5426
intro 5427
imp 1023 4696
imp 1029 5264
imp 5430 89
imp 5429 5431
mp 5430 1329 1329
intro 5433
intro 5434
mp 5432 1329 5435
intro 5436
dne 5437
mp 1029 5438 1329
mp 5264 5428 5439
intro 5440
mp 921 1329 1329
intro 5442
intro 5443
mp 923 1329 5444
intro 5445
dne 5446
mp 921 5441 5447
intro 5448
mp 919 1329 1329
intro 5450
intro 5451
mp 923 1329 5452
intro 5453
dne 5454
mp 919 5449 5455
intro 5456
mp 924 5457 1329
mp 5257 1329 5458
intro 5459
gen 5460
mp 926 5253 5461
intro 5462
dne 5463
intro 5464
intro 5465
intro 5466
gen 5467
gen 5468
gen 5469
gen 5470
mp 1004 5246 5471
intro 5472
= 301 208
imp 5474 89
all 5475
spec 681 142 1329
= 246 507
imp 5478 89
all 5479
imp 5480 89
= 246 547
imp 5482 89
all 5483
imp 5484 89
= 548 5
imp 5486 89
all 5487
imp 5488 89
imp 5489 254
imp 5485 5490
spec 3371 183 3372
spec 5491 142 5492
imp 112 686
spec 190 0 1329
spec 5494 17 5495
mp 2833 5496 2835
mp 5481 5493 5497
intro 5402
intro 5499
mp 974 1329 5500
intro 5501
dne 5502
mp 970 5498 5503
mp 2800 5477 5504
= 142 17
imp 985 89
imp 5506 5507
imp 5508 89
= 548 6
imp 5510 89
all 5511
imp 5512 89
* 208 142
+ 5514 127
= 5515 298
imp 5516 89
imp 5513 5517
imp 5518 89
* 208 17
+ 5520 5
= 5521 298
imp 5522 89
imp 188 5523
imp 5524 89
= 128 301
imp 5526 89
all 5527
imp 5528 89
+ 301 1
= 5530 127
imp 5531 89
all 5532
imp 5533 89
+ 298 1
= 5535 5
imp 5536 89
all 5537
imp 5538 89
= 8 298
imp 5540 89
all 5541
imp 5542 89
imp 5543 2629
imp 5539 5544
spec 229 142 1329
spec 5545 17 5546
= 589 183
imp 5548 89
all 5549
imp 5550 89
* 6 127
+ 5552 17
= 5553 297
+ 58 142
= 5555 297
imp 5556 4610
imp 5554 5557
imp 5551 5558
= 548 507
imp 5560 89
all 5561
imp 5562 89
* 183 5
+ 5564 127
= 5565 307
* 183 1
+ 5567 301
= 5568 307
imp 5569 219
imp 5566 5570
imp 5563 5571
all 5572
+ 947 1
= 5574 547
imp 5575 89
all 5576
imp 5577 89
* 507 5
+ 5579 142
= 5580 1242
+ 692 17
= 5582 1242
imp 5583 219
imp 5581 5584
imp 5578 5585
all 5586
all 5587
= 953 1246
= 956 1246
imp 5590 219
imp 5589 5591
imp 951 5592
all 5593
all 5594
all 5595
= 953 1273
= 956 1273
imp 5598 219
imp 5597 5599
imp 951 5600
all 5601
all 5602
all 5603
all 5604
spec 965 298 1329
spec 5605 1 5606
spec 5596 5 5607
spec 5588 127 5608
spec 5573 17 5609
spec 5559 142 5610
mp 188 5611 1329
mp 5522 5612 1329
mp 5516 5613 1329
mp 5534 5547 5614
= 5574 183
imp 5616 89
all 5617
imp 5618 89
* 6 301
+ 5620 142
= 5621 297
+ 58 17
= 5623 297
imp 5624 5543
imp 5622 5625
imp 5619 5626
s 298
+ 5628 1
= 5629 507
imp 5630 89
all 5631
imp 5632 89
+ 5564 301
= 5634 307
+ 5567 127
= 5636 307
imp 5637 219
imp 5635 5638
imp 5633 5639
all 5640
s 297
+ 5642 1
= 5643 547
imp 5644 89
all 5645
imp 5646 89
+ 5579 298
= 5648 1242
imp 5649 5584
imp 5647 5650
all 5651
all 5652
spec 5596 127 5607
spec 5653 5 5654
spec 5641 142 5655
spec 5627 17 5656
mp 5513 5657 1329
mp 5516 5658 1329
mp 5522 5659 1329
mp 5529 5615 5660
mp 5506 1329 5661
+ 5514 5
= 5515 5663
+ 1 142
= 5665 42
imp 5666 5506
+ 1 301
= 5668 13
imp 5669 5317
all 5670
spec 46 127 1329
spec 5671 5 5672
spec 5667 5514 5673
= 5621 1
= 297 1
= 5553 5623
subst 3555 142 17 5661 3557
refl 5521
law 5679
subst 5677 17 142 5678 5680
= 1 5553
subst 5682 5521 298 1329 5680
subst 5676 5521 5663 5681 5683
subst 5675 298 5663 5684 1329
mp 5664 5674 5685
mp 985 5662 5686
intro 5687
intro 5688
mp 5522 1329 1329
intro 5690
intro 5691
mp 5524 1329 5692
intro 5693
dne 5694
mp 5522 5689 5695
intro 5696
mp 188 1329 1329
intro 5698
intro 5699
mp 5524 1329 5700
intro 5701
dne 5702
mp 188 5697 5703
intro 5704
+ 1937 17
= 5706 297
imp 5707 89
imp 3155 5708
imp 5709 89
subst 5710 301 208 1329 1329
mp 5525 5705 5711
intro 5712
mp 5516 1329 1329
intro 5714
intro 5715
mp 5518 1329 5716
intro 5717
dne 5718
mp 5516 5713 5719
intro 5720
mp 5513 1329 1329
intro 5722
intro 5723
mp 5518 1329 5724
intro 5725
dne 5726
mp 5513 5721 5727
intro 5728
= 5574 5
imp 5730 89
all 5731
imp 5732 89
+ 2104 142
= 5734 297
imp 5735 89
imp 5733 5736
imp 5737 89
subst 5738 301 208 1329 1329
mp 5519 5729 5739
mp 5509 1329 5740
intro 5741
gen 5742
mp 5476 5505 5743
intro 5744
dne 5745
intro 5746
intro 5747
gen 5748
gen 5749
gen 5750
gen 5751
gen 5752
gen 5753
mp 997 5473 5754
intro 5755
* 947 17
+ 5757 142
s 5758
+ 5759 1
= 5760 5758
imp 5761 89
all 5762
imp 5763 89
spec 196 953 1329
* 947 5
+ 5766 127
+ 5767 1
= 5768 5758
imp 5769 89
all 5770
imp 5771 89
= 5760 5767
imp 5773 89
all 5774
imp 5775 89
* 5628 127
+ 5777 301
s 5778
+ 5779 1
* 5628 17
+ 5781 142
= 5780 5782
imp 5783 89
all 5784
imp 5785 89
+ 5782 1
= 5787 5
imp 5788 89
all 5789
imp 5790 89
= 5780 5
imp 5792 89
all 5793
imp 5794 89
imp 5791 5795
imp 5786 5796
* 5642 142
+ 5798 298
s 5799
+ 5800 1
= 5801 17
imp 5802 89
all 5803
imp 5804 89
= 5801 5
imp 5806 89
all 5807
imp 5808 89
imp 123 5809
imp 5805 5810
all 5811
s 953
spec 140 5813 1329
spec 5812 956 5814
spec 5797 953 5815
+ 5757 947
+ 5817 1
= 5818 5767
imp 5819 89
all 5820
imp 5821 89
= 5760 5817
imp 5823 89
all 5824
imp 5825 89
+ 5777 5628
= 5780 5827
imp 5828 89
all 5829
imp 5830 89
+ 5827 1
= 5832 5
imp 5833 89
all 5834
imp 5835 89
imp 5836 5795
imp 5831 5837
+ 952 547
spec 5812 5839 5814
spec 5838 956 5840
+ 5757 547
+ 5842 1
= 5843 5817
imp 5844 89
all 5845
imp 5846 89
= 5760 5842
imp 5848 89
all 5849
imp 5850 89
+ 5777 947
= 5780 5852
imp 5853 89
all 5854
imp 5855 89
+ 5852 1
= 5857 5
imp 5858 89
all 5859
imp 5860 89
imp 5861 5795
imp 5856 5862
+ 952 507
spec 5812 5864 5814
spec 5863 5839 5865
= 5813 5864
= 5759 1
imp 5868 5795
spec 125 5813 1329
spec 5869 5864 5870
= 1 5842
addS 952 127
law 5873
refl 5864
law 5875
subst 5872 5864 5813 5874 5876
mp 5867 5871 5877
mp 5851 5866 5878
+ 5757 1
= 5880 5757
imp 5881 89
all 5882
imp 5883 89
+ 5777 1
= 5885 5777
imp 5886 89
all 5887
imp 5888 89
+ 5777 5
= 5857 5890
imp 5891 89
all 5892
imp 5893 89
imp 5733 5894
imp 5889 5895
+ 5798 1
= 5897 5798
imp 5898 89
all 5899
imp 5900 89
+ 5798 17
+ 5902 1
+ 5798 5
= 5903 5904
imp 5905 89
all 5906
imp 5907 89
imp 123 5908
imp 5901 5909
all 5910
s 307
* 5912 301
+ 5913 1
= 5914 127
imp 5915 89
all 5916
imp 5917 89
+ 5913 17
+ 5919 1
= 5920 150
imp 5921 89
all 5922
imp 5923 89
imp 123 5924
imp 5918 5925
all 5926
all 5927
spec 159 952 1329
spec 5928 952 5929
spec 5911 507 5930
spec 5896 547 5931
spec 107 952 1329
mp 5884 5932 5933
mp 951 5934 1329
mp 5847 5879 5935
mp 5826 5841 5936
+ 5766 1
= 5938 5767
imp 5939 89
all 5940
imp 5941 89
= 5818 5766
imp 5943 89
all 5944
imp 5945 89
= 5832 5781
imp 5947 89
all 5948
imp 5949 89
+ 5781 1
= 5951 5
imp 5952 89
all 5953
imp 5954 89
imp 5955 5836
imp 5950 5956
+ 5798 5642
+ 5958 1
= 5959 17
imp 5960 89
all 5961
imp 5962 89
= 5959 5
imp 5964 89
all 5965
imp 5966 89
imp 123 5967
imp 5963 5968
all 5969
spec 140 5839 1329
spec 5970 955 5971
spec 5957 956 5972
* 947 183
+ 5974 1
= 5975 5766
imp 5976 89
all 5977
imp 5978 89
= 5818 5974
imp 5980 89
all 5981
imp 5982 89
* 5628 507
= 5832 5984
imp 5985 89
all 5986
imp 5987 89
+ 5984 1
= 5989 5
imp 5990 89
all 5991
imp 5992 89
imp 5993 5836
imp 5988 5994
* 547 6
spec 5970 5996 5971
spec 5995 955 5997
= 5839 5996
= 5817 1
imp 6000 5836
spec 125 5839 1329
spec 6001 5996 6002
= 1 5974
mulS 547 5
law 6005
refl 5996
law 6007
subst 6004 5996 5839 6006 6008
mp 5999 6003 6009
mp 5983 5998 6010
= 5574 947
imp 6012 89
all 6013
imp 6014 89
= 5629 5628
imp 6016 89
all 6017
imp 6018 89
* 5628 5
= 5989 6020
imp 6021 89
all 6022
imp 6023 89
imp 3155 6024
imp 6019 6025
= 5643 5642
imp 6027 89
all 6028
imp 6029 89
* 5642 17
+ 6031 1
* 5642 5
= 6032 6033
imp 6034 89
all 6035
imp 6036 89
imp 123 6037
imp 6030 6038
all 6039
+ 5912 1
= 6041 127
imp 6042 89
all 6043
imp 6044 89
* 5912 17
+ 6046 1
= 6047 163
imp 6048 89
all 6049
imp 6050 89
imp 123 6051
imp 6045 6052
all 6053
all 6054
spec 172 547 1329
spec 6055 547 6056
spec 6040 6 6057
spec 6026 1 6058
spec 107 547 1329
mp 6015 6059 6060
mp 201 6061 1329
mp 5979 6011 6062
mp 5946 5973 6063
= 956 956
spec 5940 17 1329
refl 956
law 6067
mp 6065 6066 6068
intro 6069
mp 5942 6064 6070
mp 5822 5937 6071
mp 5776 5816 6072
= 956 953
= 5767 1
imp 6075 5791
spec 125 956 1329
spec 6076 953 6077
= 1 5758
refl 953
law 6080
subst 6079 953 301 1329 6081
subst 6075 301 953 6082 1329
mp 6074 6078 6083
mp 5772 6073 6084
mp 5764 5765 6085
intro 6086
imp 219 89
spec 472 1 1329
spec 471 5 6089
mp 6088 6090 1329
mp 201 6087 6091
intro 6092
dne 6093
intro 6094
intro 6095
intro 6096
gen 6097
gen 6098
gen 6099
gen 6100
gen 6101
gen 6102
mp 966 5756 6103
intro 6104
= 710 142
imp 6106 89
imp 709 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 254 6115
spec 722 5 1329
spec 6116 1 6117
mp 254 6118 2908
imp 4986 89
imp 1023 206
imp 984 89
all 6122
imp 6123 89
imp 1029 6124
imp 6125 89
imp 6121 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
spec 6129 5 1329
imp 924 5182
imp 984 5084
all 6134
imp 5192 5110
all 6136
all 6137
spec 935 127 1329
spec 6138 17 6139
spec 6135 5 6140
spec 6133 1 6141
mp 714 6142 1329
mp 931 6132 6143
intro 6144
mp 6131 1329 6145
intro 6146
gen 6147
mp 716 1329 6148
intro 6149
dne 6150
mp 6120 1329 6151
intro 6152
gen 6153
mp 719 6119 6154
intro 6155
dne 6156
mp 944 1329 6157
intro 6158
= 0 0
imp 206 6160
+ 3750 1
= 6162 17
imp 6163 89
imp 431 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 254 6169
imp 6170 89
imp 6161 6171
imp 6172 89
spec 942 0 1329
intro 2822
mp 6161 1329 6175
spec 2794 1 2795
mp 254 6177 1329
mp 2792 6178 3061
intro 6179
dne 6180
intro 6181
mp 6170 6176 6182
intro 6183
mp 6173 6174 6184
intro 6185
mp 944 1329 6186
intro 6187
mp 207 6159 6188
intro 6189
dne 6190
gen 6191
gen 6192
mp 946 6105 6193
intro 6194
= 246 183
imp 6196 89
all 6197
imp 6198 89
imp 201 254
imp 6199 6200
spec 3371 208 3372
spec 6201 17 6202
spec 5494 1 5495
mp 112 6204 2903
mp 686 6203 6205
mp 713 1329 4651
intro 6207
dne 6208
mp 709 6206 6209
mp 730 3362 6210
mp 2828 6211 2780
intro 6212
dne 6213
intro 6214
mp 915 1329 6215
spec 925 1 1329
mp 714 6217 1329
intro 6218
intro 6219
mp 928 6216 6220
intro 6221
intro 6222
gen 6223
gen 6224
gen 6225
gen 6226
mp 936 6195 6227
intro 6228
+ 127 69
+ 0 70
= 6230 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
spec 816 1 1329
spec 815 5 6239
+ 142 69
= 6241 6231
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
+ 142 70
= 6230 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
+ 142 163
+ 301 287
= 6257 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
+ 301 163
+ 17 287
= 6266 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
= 6257 6267
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6274 6281
imp 6265 6282
+ 301 851
= 6284 863
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
= 6284 854
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 861 6298
imp 6291 6299
all 6300
spec 849 1 1329
spec 848 5 6302
spec 6301 17 6303
spec 6283 0 6304
+ 127 70
= 6241 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
= 806 6258
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6274 6320
spec 873 1 1329
spec 872 17 6322
spec 6321 5 6323
= 70 301
imp 6325 89
all 6326
imp 6327 89
+ 301 332
+ 17 327
= 6329 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 6274
imp 6328 6338
= 287 298
imp 6340 89
all 6341
imp 6342 89
+ 127 326
+ 17 333
= 6344 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 861
imp 6343 6353
all 6354
spec 883 1 1329
spec 882 127 6356
spec 6355 17 6357
spec 6339 5 6358
mp 897 1329 1329
intro 6360
intro 6361
mp 899 1329 6362
intro 6363
dne 6364
mp 769 1329 1329
intro 6366
intro 6367
mp 896 6365 6368
intro 6369
dne 6370
mp 769 6359 6371
mp 828 6372 1329
mp 6313 6324 6373
mp 6256 6305 6374
spec 886 1 1329
spec 885 17 6376
mp 899 1329 3713
intro 6378
dne 6379
mp 619 6377 6380
mp 6248 6375 6381
mp 6238 6240 6382
mp 379 1329 6383
mp 769 1329 6371
imp 1099 619
imp 891 6386
all 6387
imp 6388 89
imp 6328 6389
imp 6390 89
imp 6391 89
imp 3684 6392
mp 6391 1329 1329
intro 6394
intro 6395
mp 6393 1329 6396
intro 6397
dne 6398
mp 6388 1329 1329
intro 6400
intro 6401
mp 6390 6399 6402
intro 6403
dne 6404
spec 6387 1 6405
+ 301 69
= 6407 6231
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
spec 815 127 6239
= 6407 6249
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
+ 298 163
= 6423 6258
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
= 6423 6267
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6274 6437
imp 6430 6438
+ 297 851
= 6440 863
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
= 6440 854
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 861 6454
imp 6447 6455
all 6456
spec 848 127 6302
spec 6457 17 6458
spec 6439 0 6459
+ 301 70
= 6241 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
spec 6321 127 6323
= 70 298
imp 6470 89
all 6471
imp 6472 89
= 4868 6345
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 6274
imp 6473 6481
= 287 297
imp 6483 89
all 6484
imp 6485 89
+ 127 1426
+ 17 1384
= 6487 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 861
imp 6486 6496
all 6497
spec 882 142 6356
spec 6498 17 6499
spec 6482 127 6500
mp 891 6501 1329
+ 142 327
= 6329 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
+ 298 326
= 6511 6345
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
+ 17 326
+ 298 333
= 6519 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6518 6527
+ 17 1426
= 6529 4889
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6495 6536
all 6537
spec 873 142 1329
spec 6538 127 6539
spec 6528 17 6540
mp 6510 6541 1329
mp 4865 6502 6542
mp 6468 6469 6543
mp 6422 6460 6544
mp 619 6377 1329
mp 6248 6545 6546
mp 6414 6415 6547
mp 769 6406 6548
mp 891 6549 1329
intro 6550
intro 6551
gen 6552
mp 902 6385 6553
intro 6554
mp 905 6384 6555
intro 6556
intro 6557
intro 6558
gen 6559
gen 6560
gen 6561
gen 6562
mp 914 6229 6563
intro 6564
+ 0 853
= 852 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
+ 17 2491
= 6574 807
imp 6575 89
all 6576
imp 6577 89
spec 6571 0 1329
+ 5 2489
= 6580 6231
spec 6576 1 1329
= 6574 1
= 163 1
+ 0 163
= 1 6585
= 6585 1
+ 0 2236
spec 3 2236 1329
= 6585 2
refl 6231
law 6591
subst 6590 70 2236 3000 6592
subst 6587 6588 2236 6589 6593
subst 6586 6231 2236 6594 6592
subst 6584 2236 6231 6595 3000
subst 3486 70 5 1329 3488
subst 986 70 6231 6596 6597
+ 5 0
add0 5
law 6600
= 6574 25
refl 6580
law 6603
subst 6602 2489 0 2529 6604
subst 6583 6599 5 6601 6605
subst 6583 5 6231 6598 6606
mp 6581 6582 6607
intro 6608
mp 6578 6579 6609
intro 6610
mp 6573 1329 6611
intro 6612
gen 6613
mp 411 1329 6614
intro 6615
dne 6616
intro 6617
gen 6618
gen 6619
mp 887 6565 6620
intro 6621
+ 127 327
= 4857 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
+ 142 333
= 4868 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
+ 298 1426
+ 301 1384
= 6639 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
* 297 274
+ 301 6648
= 6649 6631
imp 6650 89
all 6651
imp 6652 89
spec 6645 69 1329
* 298 69
+ 142 6655
+ 127 2112
= 6656 6657
spec 6651 70 1329
= 6649 1
* 305 5
+ 142 6661
* 304 17
+ 301 6663
= 6664 1
+ 301 305
= 6666 1
= 4857 1
+ 127 2111
* 304 5
+ 142 6670
= 6671 1
* 1 2096
+ 6673 127
* 297 163
+ 142 6675
= 1 6676
= 6676 1
+ 127 6673
= 143 5665
spec 15 127 1329
spec 6680 6673 6681
= 6676 143
= 6675 1
* 298 2236
* 297 2053
= 6686 1
* 1 305
* 5 304
= 6689 59
* 1 297
= 333 6691
spec 66 298 1329
spec 6692 17 6693
refl 6688
law 6695
subst 6690 305 2096 6694 6696
* 1901 17
* 5 297
* 6699 1
* 5 333
= 6700 6701
spec 85 298 2595
spec 6702 17 6703
* 327 17
* 326 127
= 6706 1937
spec 6692 1 6693
refl 6705
law 6709
subst 6707 327 1901 6708 6710
= 1 6706
* 1426 1
* 307 59
= 6713 6714
all 6715
spec 86 298 1329
spec 6716 1 6717
spec 1961 17 6718
subst 6712 6705 6685 6719 6710
subst 6687 6705 6698 6711 6720
subst 6687 6698 6688 6704 6721
subst 6687 6688 6673 6697 6722
= 6675 333
refl 2112
law 6725
subst 6724 70 2236 3000 6726
subst 6684 6685 6673 6723 6727
refl 6657
law 6729
subst 6683 2112 6673 6728 6730
subst 6678 6679 6674 6682 6731
subst 6677 6657 6674 6732 6730
= 6671 143
= 6670 1
* 127 297
* 6736 5
= 6737 1
* 17 1901
* 127 6699
= 6740 1
* 2236 298
spec 3007 298 3008
* 70 298
* 163 297
= 6745 6691
refl 6744
law 6747
subst 6746 70 2236 3000 6748
= 1 6745
spec 2060 298 3017
subst 6750 6744 6739 6751 6748
subst 6741 6744 6742 6749 6752
subst 6741 6742 6673 6743 6753
* 127 326
= 6755 287
refl 2098
law 6757
subst 6756 327 1901 6708 6758
* 6736 1
* 127 333
= 6760 6761
spec 1858 298 1859
spec 6762 1 6763
subst 6738 2098 6739 6759 6764
subst 6738 6739 6673 6754 6765
= 6670 64
refl 2111
law 6768
subst 6767 305 2096 6694 6769
subst 6735 2097 6673 6766 6770
refl 6669
law 6772
subst 6734 2111 6673 6771 6773
subst 6672 6679 6674 6682 6774
subst 6672 6674 6657 6733 6775
+ 142 64
= 4857 6777
= 1 304
refl 305
law 6780
subst 6779 305 301 1329 6781
refl 821
law 6783
subst 6778 301 305 6782 6784
subst 6668 6669 6657 6776 6785
subst 6667 821 6657 6786 1329
+ 301 2236
= 6664 6788
refl 6662
law 6790
subst 6789 305 301 1329 6791
subst 6665 819 6657 6787 6792
* 5 2096
+ 6794 142
= 1 6664
+ 142 6794
= 5530 5668
spec 15 142 1329
spec 6798 6794 6799
= 6664 5530
= 6663 1
* 2096 5
* 6736 17
= 6804 1
* 5 298
* 17 6806
* 17 297
* 127 6808
= 6809 1
* 2692 298
spec 2705 298 2706
* 69 298
* 274 297
= 6814 6691
refl 6813
law 6816
subst 6815 69 2692 2713 6817
= 1 6814
spec 2719 298 2720
subst 6819 6813 6807 6820 6817
subst 6810 6813 6811 6818 6821
subst 6810 6811 6794 6812 6822
* 17 332
* 127 319
= 6825 287
spec 6692 5 6693
refl 6824
law 6828
subst 6826 332 6806 6827 6829
spec 6762 5 6763
subst 6805 6824 6807 6830 6831
subst 6805 6807 6794 6823 6832
= 6663 2236
refl 6661
law 6835
subst 6834 305 2096 6694 6836
subst 6802 6803 6794 6833 6837
subst 6801 6661 6794 6838 6791
subst 6665 6797 6795 6800 6839
subst 6796 6662 6795 6840 6791
= 6649 5530
= 6648 1
* 298 2692
* 297 1119
= 6845 1
* 5 305
* 17 304
= 6848 70
refl 6847
law 6850
subst 6849 305 2096 6694 6851
* 6806 17
* 6808 1
* 17 333
= 6854 6855
spec 2061 298 2062
spec 6856 17 6857
* 332 17
* 319 127
= 6860 1937
refl 6859
law 6862
subst 6861 332 6806 6827 6863
= 1 6860
* 319 1
* 297 70
= 6866 6867
spec 6716 5 6717
spec 6868 17 6869
subst 6865 6859 6844 6870 6863
subst 6846 6859 6853 6864 6871
subst 6846 6853 6847 6858 6872
subst 6846 6847 6794 6852 6873
= 6648 333
refl 6655
law 6876
subst 6875 69 2692 2713 6877
subst 6843 6844 6794 6874 6878
refl 6656
law 6880
subst 6842 6655 6794 6879 6881
subst 6660 6797 6795 6800 6882
subst 6660 6795 6662 6841 6883
subst 6660 6662 6657 6793 6884
mp 6658 6659 6885
intro 6886
mp 6653 6654 6887
intro 6888
mp 6647 1329 6889
intro 6890
gen 6891
mp 824 1329 6892
intro 6893
dne 6894
mp 6638 1329 6895
intro 6896
gen 6897
mp 827 1329 6898
intro 6899
dne 6900
mp 6630 1329 6901
intro 6902
gen 6903
mp 877 1329 6904
intro 6905
dne 6906
intro 6907
intro 6908
gen 6909
gen 6910
gen 6911
gen 6912
mp 884 6622 6913
intro 6914
spec 4863 1 1329
= 854 852
spec 4851 5 1329
+ 142 336
= 1 6919
refl 852
law 6921
subst 6920 852 854 1329 6922
mp 6917 6918 6923
intro 6924
mp 4853 6916 6925
intro 6926
mp 4865 1329 6927
intro 6928
gen 6929
mp 857 1329 6930
intro 6931
dne 6932
mp 4856 1329 6933
intro 6934
gen 6935
mp 860 1329 6936
intro 6937
dne 6938
intro 6939
gen 6940
gen 6941
gen 6942
mp 874 6915 6943
intro 6944
= 6329 6623
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
= 6511 6631
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
+ 297 1426
= 6960 6640
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
+ 307 1421
+ 298 1427
= 6968 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
* 307 148
+ 297 6977
= 6978 6640
imp 6979 89
all 6980
imp 6981 89
spec 6974 150 1329
* 297 150
+ 298 6984
* 297 25
+ 142 6986
= 6985 6987
spec 6980 25 1329
= 6978 1
+ 298 304
+ 6991 326
+ 297 313
+ 6993 1379
= 6994 1
+ 301 319
+ 6996 326
+ 298 1372
+ 6998 1379
= 6999 1
+ 4868 319
+ 298 1379
+ 7002 1372
= 7003 1
+ 6631 319
+ 301 1426
+ 7006 1372
= 7007 1
+ 6808 142
+ 6691 7009
* 307 150
+ 301 7011
= 1 7012
= 7012 1
+ 6691 6808
+ 142 7015
* 5 307
* 127 307
+ 7017 7018
+ 301 7019
= 7020 1
+ 142 6808
+ 6691 7022
+ 301 7018
+ 7017 7024
+ 7017 1
= 7025 7026
spec 6798 6808 6799
refl 7023
law 7029
subst 7027 7022 7009 7028 7030
+ 301 7026
+ 7017 5530
= 7032 7033
+ 298 8
+ 5 5535
= 7035 7036
all 7037
spec 34 142 1329
spec 7038 6691 7039
spec 7034 6808 7040
subst 7021 7023 7010 7031 7041
= 7012 5530
= 7011 1
* 297 42
+ 5 127
* 307 7046
= 7047 1
+ 333 319
+ 1426 1372
= 7050 1
+ 6691 319
+ 7017 1372
= 7053 7026
* 1 307
= 1384 7055
spec 66 297 1329
spec 7056 17 7057
refl 7052
law 7059
subst 7054 319 6808 7058 7060
+ 1 1372
= 7050 7062
spec 7056 1 7057
refl 7049
law 7065
subst 7063 333 6691 7064 7066
subst 7051 7052 7015 7061 7067
* 307 8
+ 1426 1384
= 7069 7070
* 1242 8
+ 1421 1427
= 7072 7073
all 7074
spec 74 297 1329
spec 7075 1 7076
spec 7071 17 7077
subst 7048 7049 7015 7068 7078
= 7011 1384
+ 1 127
= 128 7081
spec 15 17 1329
spec 7082 1 7083
refl 6986
law 7085
subst 7080 25 42 7084 7086
subst 7044 7045 7015 7079 7087
refl 6987
law 7089
subst 7043 6986 7015 7088 7090
subst 7014 7016 7010 7042 7091
subst 7013 6987 7010 7092 7090
+ 6691 142
+ 7094 6808
+ 7017 301
+ 7096 7018
= 7097 1
+ 7096 1
= 7099 7033
* 17 1242
+ 7101 5
+ 7102 1
+ 7101 8
= 7103 7104
all 7105
spec 23 6691 1329
spec 7106 142 7107
spec 7100 6808 7108
subst 7098 7023 7010 7031 7109
+ 7094 319
+ 7096 1372
= 7112 7099
refl 7111
law 7114
subst 7113 319 6808 7058 7115
= 7007 7062
= 7006 1
+ 142 6691
spec 6798 6691 6799
= 7006 5530
refl 6631
law 7122
subst 7121 333 6691 7064 7123
subst 7118 7119 7094 7120 7124
refl 7005
law 7126
subst 7117 6631 7094 7125 7127
subst 7008 7111 7095 7116 7128
subst 7008 7095 7010 7110 7129
subst 7008 7010 6987 7093 7130
= 7003 7062
refl 7001
law 7133
subst 7132 4868 6631 1329 7134
subst 7004 7005 6987 7131 7135
+ 6808 301
+ 6699 7137
= 1 7003
+ 6699 301
+ 7140 6808
* 17 307
+ 7142 298
+ 7143 7018
= 7144 1
+ 301 6808
+ 6699 7146
+ 298 7018
+ 7142 7148
+ 7142 1
= 7149 7150
+ 1 298
= 5535 7152
spec 15 301 1329
spec 7153 6808 7154
refl 7147
law 7156
subst 7151 7146 7137 7155 7157
+ 7143 1
+ 7142 5535
= 7159 7160
* 127 1242
+ 7162 5
+ 7163 1
+ 7162 8
= 7164 7165
all 7166
spec 23 6699 1329
spec 7167 301 7168
spec 7161 6808 7169
subst 7145 7147 7138 7158 7170
+ 7140 319
+ 7143 1372
= 7173 7159
refl 7172
law 7175
subst 7174 319 6808 7058 7176
= 7002 1
+ 301 6699
spec 7153 6699 7154
= 7002 5535
spec 7056 5 7057
refl 4868
law 7183
subst 7181 326 6699 7182 7184
subst 7178 7179 7140 7180 7185
subst 7132 4868 7140 7186 7134
subst 7004 7172 7141 7177 7187
subst 7004 7141 7138 7171 7188
subst 7139 7001 7138 7189 7134
+ 7137 6699
+ 7018 298
+ 7192 7142
= 7193 1
+ 6808 7140
+ 7018 7150
+ 7018 1
+ 7142 7197
= 7196 7198
* 142 1242
+ 7200 8
+ 7200 1
+ 5 7202
= 7201 7203
all 7204
spec 34 6808 1329
spec 7205 6699 7206
spec 7199 301 7207
+ 6808 7179
+ 298 7142
+ 7018 7210
= 7211 7197
refl 7209
law 7213
subst 7212 7179 7140 7180 7214
+ 7192 1
+ 7018 5535
= 7216 7217
+ 7200 5
+ 7219 1
= 7220 7201
all 7221
spec 23 6808 1329
spec 7222 301 7223
spec 7218 6699 7224
subst 7194 7209 7195 7215 7225
subst 7194 7195 7138 7208 7226
+ 7137 326
+ 7192 1379
= 7229 7216
refl 7228
law 7231
subst 7230 326 6699 7182 7232
+ 1 1379
= 6999 7234
= 6998 1
= 6998 5535
refl 6996
law 7238
subst 7237 319 6808 7058 7239
subst 7236 7146 7137 7155 7240
refl 6997
law 7242
subst 7235 6996 7137 7241 7243
subst 7000 7228 7191 7233 7244
subst 7000 7191 7138 7227 7245
subst 7000 7138 7001 7190 7246
subst 7000 7001 6987 7136 7247
= 6994 7234
refl 6992
law 7250
subst 7249 6991 6996 1329 7251
subst 6995 6997 6987 7248 7252
+ 6736 298
+ 6699 7254
= 1 6994
+ 7254 6699
* 142 307
+ 7258 297
+ 7259 7142
= 7260 1
+ 6699 298
+ 6736 7262
+ 7258 7150
+ 7258 1
+ 7142 7265
= 7264 7266
* 301 1242
+ 7268 8
+ 7268 1
+ 5 7270
= 7269 7271
all 7272
spec 34 6736 1329
spec 7273 6699 7274
spec 7267 298 7275
+ 298 6699
+ 6736 7277
+ 297 7142
+ 7258 7279
= 7280 7265
+ 297 1
+ 1 297
= 7282 7283
spec 15 298 1329
spec 7284 6699 7285
refl 7278
law 7287
subst 7281 7277 7262 7286 7288
+ 7259 1
+ 7258 7282
= 7290 7291
+ 7268 5
+ 7293 1
= 7294 7269
all 7295
spec 23 6736 1329
spec 7296 298 7297
spec 7292 6699 7298
subst 7261 7278 7263 7289 7299
subst 7261 7263 7255 7276 7300
+ 7254 326
+ 7259 1379
= 7303 7290
refl 7302
law 7305
subst 7304 326 6699 7182 7306
= 6993 1
+ 298 6736
spec 7284 6736 7285
= 6993 7282
spec 7056 127 7057
refl 6991
law 7313
subst 7311 304 6736 7312 7314
subst 7308 7309 7254 7310 7315
subst 7249 6991 7254 7316 7251
subst 6995 7302 7257 7307 7317
subst 6995 7257 7255 7301 7318
subst 7256 6992 7255 7319 7251
+ 6699 6736
+ 298 7321
+ 7142 7258
+ 297 7323
= 7324 1
+ 6699 7309
+ 297 7258
+ 7142 7327
= 7328 7150
refl 7326
law 7330
subst 7329 7309 7254 7310 7331
+ 297 7150
+ 7142 7282
= 7333 7334
+ 307 8
+ 307 1
+ 5 7337
= 7336 7338
all 7339
spec 34 298 1329
spec 7340 6699 7341
spec 7335 6736 7342
subst 7325 7326 7255 7332 7343
= 6978 7282
= 6977 1
* 297 7046
+ 17 142
* 307 7348
= 7349 1
+ 326 304
+ 1379 313
= 7352 1
+ 6699 304
+ 7142 313
= 7355 7150
refl 7354
law 7357
subst 7356 304 6736 7312 7358
+ 1 313
= 7352 7360
refl 7351
law 7362
subst 7361 326 6699 7182 7363
subst 7353 7354 7321 7359 7364
* 307 25
+ 1379 1384
= 7366 7367
spec 7075 5 7076
spec 7368 127 7369
subst 7350 7351 7321 7365 7370
= 6977 1384
spec 6680 5 6681
refl 6984
law 7374
subst 7372 150 7046 7373 7375
subst 7346 7347 7321 7371 7376
refl 6985
law 7378
subst 7345 6984 7321 7377 7379
subst 6990 7322 7255 7344 7380
subst 6990 7255 6992 7320 7381
subst 6990 6992 6987 7253 7382
mp 6988 6989 7383
intro 7384
mp 6982 6983 7385
intro 7386
mp 6976 1329 7387
intro 7388
gen 7389
mp 6634 1329 7390
intro 7391
dne 7392
mp 6967 1329 7393
intro 7394
gen 7395
mp 6637 1329 7396
intro 7397
dne 7398
mp 6959 1329 7399
intro 7400
gen 7401
mp 824 1329 7402
intro 7403
dne 7404
mp 6952 1329 7405
intro 7406
gen 7407
mp 827 1329 7408
intro 7409
dne 7410
intro 7411
intro 7412
gen 7413
gen 7414
gen 7415
gen 7416
mp 850 6945 7417
intro 7418
+ 127 161
= 853 7420
imp 7421 89
all 7422
imp 7423 89
= 853 161
imp 7425 89
all 7426
imp 7427 89
+ 142 5
= 820 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 3183
imp 4148 7434
= 327 18
imp 7436 89
all 7437
imp 7438 89
= 327 17
imp 7440 89
all 7441
imp 7442 89
imp 7439 7443
imp 3187 7444
all 7445
spec 804 127 1329
spec 7446 17 7447
spec 7435 163 7448
= 163 163
spec 7426 5 1329
refl 163
law 7452
mp 7450 7451 7453
intro 7454
mp 7428 7449 7455
= 287 806
spec 7422 1 1329
= 851 1
= 1 7420
refl 806
law 7461
subst 7460 806 807 1329 7462
+ 0 851
= 1 7464
= 7464 1
+ 0 1937
spec 3 1937 1329
= 7464 2
refl 807
law 7470
subst 7469 287 1937 2587 7471
subst 7466 7467 1937 7468 7472
subst 7465 807 1937 7473 7471
subst 7459 1937 807 7474 2587
subst 7459 807 806 7463 7475
mp 7457 7458 7476
intro 7477
mp 7424 7456 7478
mp 878 1329 7479
intro 7480
gen 7481
mp 810 1329 7482
intro 7483
dne 7484
mp 447 1329 7485
intro 7486
gen 7487
mp 813 1329 7488
intro 7489
dne 7490
intro 7491
gen 7492
gen 7493
mp 817 7419 7494
intro 7495
+ 5 17
= 287 7497
imp 7498 89
all 7499
imp 7500 89
= 853 18
imp 7502 89
all 7503
imp 7504 89
imp 7505 3674
imp 3670 7506
= 820 18
imp 7508 89
all 7509
imp 7510 89
imp 7511 4148
imp 4144 7512
all 7513
spec 799 17 1329
spec 7514 1 7515
spec 7507 5 7516
mp 451 7517 1329
spec 5144 1 5145
subst 3674 8 13 7519 1329
mp 7501 7518 7520
intro 7521
intro 7522
gen 7523
gen 7524
gen 7525
mp 805 7496 7526
intro 7527
= 853 277
imp 7529 89
all 7530
= 820 127
imp 7532 89
all 7533
imp 7534 89
+ 1251 1
= 7536 142
imp 7537 89
all 7538
imp 7539 89
spec 102 142 1329
subst 3187 0 17 2780 7541
intro 7542
= 128 0
imp 7544 89
all 7545
imp 7546 89
spec 669 17 1329
+ 127 142
+ 7549 1
+ 0 142
= 7550 7551
imp 7552 89
all 7553
imp 7554 89
+ 7429 1
+ 0 5
= 7556 7557
imp 7558 89
all 7559
imp 7560 89
= 143 0
imp 7562 89
all 7563
imp 7564 89
imp 7561 7565
+ 301 5
+ 7567 1
= 7568 18
imp 7569 89
all 7570
imp 7571 89
= 5530 17
imp 7573 89
all 7574
imp 7575 89
imp 7572 7576
all 7577
spec 181 17 1329
spec 7578 0 7579
spec 7566 127 7580
= 7536 7551
imp 7582 89
all 7583
imp 7584 89
= 7550 1251
imp 7586 89
all 7587
imp 7588 89
+ 142 301
+ 7590 1
= 7591 342
imp 7592 89
all 7593
imp 7594 89
+ 342 1
= 7596 5
imp 7597 89
all 7598
imp 7599 89
= 7591 5
imp 7601 89
all 7602
imp 7603 89
imp 7600 7604
imp 7595 7605
+ 0 127
+ 301 298
+ 7608 1
= 7609 17
imp 7610 89
all 7611
imp 7612 89
= 7609 5
imp 7614 89
all 7615
imp 7616 89
imp 123 7617
imp 7613 7618
all 7619
+ 17 127
spec 140 7621 1329
spec 7620 277 7622
spec 7606 7607 7623
= 7621 277
= 7549 1
imp 7626 7604
spec 125 7621 1329
spec 7627 277 7628
= 1 1251
spec 6680 17 6681
refl 277
law 7632
subst 7630 277 7621 7631 7633
mp 7625 7629 7634
mp 7589 7624 7635
= 143 7551
imp 7637 89
all 7638
imp 7639 89
= 7596 301
imp 7641 89
all 7642
imp 7643 89
= 5530 5
imp 7645 89
all 7646
imp 7647 89
imp 7648 7600
imp 7644 7649
+ 1253 1
= 7651 17
imp 7652 89
all 7653
imp 7654 89
= 7651 5
imp 7656 89
all 7657
imp 7658 89
imp 123 7659
imp 7655 7660
all 7661
spec 140 277 1329
spec 7662 127 7663
spec 7650 7607 7664
mp 7540 7665 1329
= 127 7607
imp 2534 7648
spec 125 127 1329
spec 7668 7607 7669
= 1 7551
spec 3 127 1329
refl 7607
law 7673
subst 7671 7607 127 7672 7674
mp 7667 7670 7675
mp 7640 7666 7676
mp 7585 7636 7677
mp 7555 7581 7678
mp 7547 7548 7679
mp 724 7543 7680
intro 7681
= 5289 142
imp 7683 89
all 7684
imp 7685 89
= 7536 818
imp 7687 89
all 7688
imp 7689 89
= 7596 305
imp 7691 89
all 7692
imp 7693 89
+ 305 1
= 7695 5
imp 7696 89
all 7697
imp 7698 89
imp 7699 7600
imp 7694 7700
spec 7662 853 7663
spec 7701 127 7702
= 277 853
= 1251 1
imp 7705 7600
spec 125 277 1329
spec 7706 853 7707
= 1 818
refl 853
law 7710
subst 7709 853 277 1329 7711
mp 7704 7708 7712
mp 7690 7703 7713
= 5073 142
imp 7715 89
all 7716
imp 7717 89
= 5289 336
imp 7719 89
all 7720
imp 7721 89
= 7695 318
imp 7723 89
all 7724
imp 7725 89
+ 318 1
= 7727 5
imp 7728 89
all 7729
imp 7730 89
imp 7731 7699
imp 7726 7732
+ 304 1
= 7734 17
imp 7735 89
all 7736
imp 7737 89
= 7734 5
imp 7739 89
all 7740
imp 7741 89
imp 123 7742
imp 7738 7743
all 7744
spec 140 853 1329
spec 7745 851 7746
spec 7733 127 7747
= 5530 301
imp 7749 89
all 7750
imp 7751 89
= 5535 298
imp 7753 89
all 7754
imp 7755 89
= 7695 332
imp 7757 89
all 7758
imp 7759 89
imp 123 7760
imp 7756 7761
= 7282 297
imp 7763 89
all 7764
imp 7765 89
+ 319 1
= 7767 326
imp 7768 89
all 7769
imp 7770 89
imp 123 7771
imp 7766 7772
all 7773
= 7337 127
imp 7775 89
all 7776
imp 7777 89
+ 1379 1
= 7779 163
imp 7780 89
all 7781
imp 7782 89
imp 123 7783
imp 7778 7784
all 7785
all 7786
spec 172 142 1329
spec 7787 142 7788
spec 7774 1 7789
spec 7762 5 7790
spec 107 142 1329
mp 7752 7791 7792
imp 136 89
= 8 127
imp 7795 89
all 7796
imp 7797 89
imp 7794 7798
spec 221 5 1329
spec 7799 1 7800
mp 215 7801 1329
mp 219 7793 7802
mp 7722 7748 7803
= 851 127
= 336 1
imp 7806 7731
spec 125 851 1329
spec 7807 127 7808
mp 7805 7809 1329
mp 7718 7804 7810
mp 7686 7714 7811
mp 7540 7682 7812
mp 7535 1329 7813
intro 7814
= 327 142
imp 7816 89
all 7817
imp 7818 89
spec 7817 1 1329
= 4849 1251
+ 1 332
= 7822 5665
= 332 142
imp 7823 7824
+ 1 319
= 7826 13
= 319 5
imp 7827 7828
all 7829
spec 46 820 1329
spec 7830 127 7831
spec 7825 142 7832
= 6329 1
+ 336 820
+ 318 332
= 7836 1
* 301 25
* 298 150
= 7839 1
= 7839 327
refl 7838
law 7842
subst 7841 25 5 1329 7843
subst 7840 818 1251 1329 7844
= 1 7839
* 298 128
+ 318 327
= 7847 7848
* 297 8
+ 326 333
= 7850 7851
all 7852
spec 74 301 1329
spec 7853 17 7854
spec 7849 1 7855
subst 7846 7838 7835 7856 7843
subst 7837 7838 1251 7845 7857
= 6329 7822
= 1 318
refl 336
law 7861
subst 7860 336 142 1329 7862
refl 4849
law 7864
subst 7859 142 336 7863 7865
subst 7834 7835 1251 7858 7866
mp 7821 7833 7867
mp 7532 7820 7868
intro 7869
mp 7819 1329 7870
intro 7871
gen 7872
mp 122 1329 7873
intro 7874
dne 7875
mp 7535 1329 7876
intro 7877
mp 215 7815 7878
intro 7879
dne 7880
mp 7535 1329 7881
intro 7882
gen 7883
mp 7531 1329 7884
intro 7885
dne 7886
mp 3670 1329 7887
intro 7888
gen 7889
mp 446 1329 7890
intro 7891
dne 7892
intro 7893
intro 7894
gen 7895
gen 7896
gen 7897
mp 800 7528 7898
intro 7899
mp 775 1329 1329
intro 7901
intro 7902
mp 777 1329 7903
intro 7904
dne 7905
mp 379 1329 1329
intro 7907
intro 7908
mp 774 7906 7909
intro 7910
dne 7911
mp 379 1329 7912
mp 777 1329 3713
intro 7914
dne 7915
mp 619 1329 7916
imp 769 619
imp 891 7918
all 7919
imp 7920 89
imp 3179 7921
imp 7922 89
imp 7923 89
imp 3684 7924
mp 7923 1329 1329
intro 7926
intro 7927
mp 7925 1329 7928
intro 7929
dne 7930
mp 7920 1329 1329
intro 7932
intro 7933
mp 7922 7931 7934
intro 7935
dne 7936
spec 7919 1 7937
mp 769 7938 1329
mp 619 7939 1329
intro 7940
intro 7941
gen 7942
mp 781 7917 7943
intro 7944
mp 784 7913 7945
intro 7946
intro 7947
gen 7948
gen 7949
gen 7950
mp 791 7900 7951
intro 7952
imp 742 89
all 7954
imp 7955 89
imp 5069 89
all 7957
imp 7958 89
spec 7957 1 1329
imp 924 5069
imp 984 5096
all 7962
imp 5192 5123
all 7964
all 7965
spec 746 127 1329
spec 7966 17 7967
spec 7963 5 7968
spec 7961 1 7969
mp 714 7970 1329
mp 742 7960 7971
intro 7972
mp 7959 1329 7973
intro 7974
gen 7975
mp 716 1329 7976
intro 7977
dne 7978
mp 7956 1329 7979
intro 7980
gen 7981
mp 719 6119 7982
intro 7983
dne 7984
mp 763 1329 7985
intro 7986
= 5 5
imp 206 7988
+ 59 17
= 7990 17
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 201 7995
imp 7996 89
imp 254 7997
imp 7998 89
imp 7989 7999
imp 8000 89
spec 761 5 1329
intro 3302
mp 7989 1329 8003
mp 7998 8004 6182
intro 8005
mp 8001 8002 8006
intro 8007
mp 763 1329 8008
intro 8009
mp 207 7987 8010
intro 8011
dne 8012
gen 8013
gen 8014
mp 765 7953 8015
intro 8016
mp 726 1329 6215
mp 709 1329 6209
spec 733 5 1329
mp 713 1329 5207
intro 8021
dne 8022
mp 711 8020 8023
intro 8024
mp 735 8019 8025
intro 8026
intro 8027
mp 739 8018 8028
intro 8029
intro 8030
gen 8031
gen 8032
gen 8033
gen 8034
mp 747 8017 8035
intro 8036
spec 681 1 1329
mp 254 8038 1329
imp 4980 89
all 8040
imp 8041 89
imp 4993 89
all 8043
imp 8044 89
subst 624 5 208 1329 3302
+ 5567 5
= 8047 142
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 3123 8052
imp 8053 89
imp 8054 89
all 8055
spec 704 1 1329
spec 703 17 8057
+ 5579 1
= 8059 301
imp 8060 89
imp 4627 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
= 7 947
imp 8070 89
all 8071
imp 8072 89
+ 952 1
= 8074 298
imp 8075 89
imp 8073 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
spec 8082 1 1329
imp 3800 8049
imp 8086 89
spec 8064 5 1329
mp 3800 1329 1329
mp 8048 8089 1329
intro 8090
mp 8087 8088 8091
intro 8092
mp 8066 8085 8093
intro 8094
mp 8084 1329 8095
intro 8096
gen 8097
mp 8050 1329 8098
intro 8099
dne 8100
intro 8101
mp 8051 1329 1329
intro 8103
intro 8104
mp 8053 1329 8105
intro 8106
dne 8107
mp 8051 8102 8108
intro 8109
mp 3123 1329 1329
intro 8111
intro 8112
mp 8053 1329 8113
intro 8114
dne 8115
mp 3123 8110 8116
intro 8117
mp 8054 8118 1329
mp 8069 1329 8119
intro 8120
gen 8121
mp 8056 8058 8122
intro 8123
dne 8124
subst 8045 208 5 8046 8125
mp 8042 1329 8126
intro 8127
gen 8128
mp 211 8039 8129
intro 8130
dne 8131
intro 8132
gen 8133
gen 8134
mp 723 8037 8135
intro 8136
= 693 183
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 691 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 703 8147
all 8148
= 8047 0
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 3123 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
ind 703
+ 58 0
= 8161 0
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 686 8166
imp 8167 89
spec 8157 0 1329
spec 686 1 1329
mp 686 1329 8170
* 208 0
+ 8172 0
= 8173 0
spec 8163 0 1329
* 6 0
+ 8176 0
= 8177 1
mul0 208
law 8179
add0 8172
law 8181
subst 8178 8172 0 8180 8182
mp 8174 8175 8183
intro 8184
mp 8165 8171 8185
intro 8186
mp 8168 8169 8187
intro 8188
mp 8159 8160 8189
+ 955 5
= 8191 507
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 4627 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
mp 697 1329 1329
intro 8202
intro 8203
mp 699 1329 8204
intro 8205
dne 8206
* 947 1
+ 8208 5
= 8209 547
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8073 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
= 6 507
imp 8220 89
s 183
+ 8222 1
= 8223 547
imp 8224 89
all 8225
imp 8226 89
+ 955 183
= 8228 507
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
spec 8217 6 1329
= 184 547
imp 8237 89
all 8238
imp 8239 89
= 183 1
imp 8241 89
= 513 5
imp 8243 89
all 8244
imp 8245 89
imp 8242 8246
imp 3155 8247
spec 225 6 1329
spec 8248 507 8249
mp 8240 8250 1329
mp 8221 8251 1329
mp 8227 1329 8252
+ 692 6
= 8254 183
spec 8230 1 1329
+ 952 183
= 8257 1
s 693
+ 952 17
s 8260
= 8261 208
refl 8259
law 8263
subst 8262 693 17 1329 8264
addS 692 5
law 8266
subst 8258 8259 183 8265 8267
mp 8255 8256 8268
intro 8269
mp 8232 8253 8270
intro 8271
mp 8235 8236 8272
intro 8273
mp 8219 1329 8274
intro 8275
+ 955 0
= 8277 507
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 5485 8282
imp 8283 89
spec 8217 0 1329
spec 686 127 1329
mp 5485 1329 8286
* 507 208
+ 8288 0
= 8289 183
spec 8279 208 1329
+ 5996 0
= 8292 1
+ 692 507
= 5839 1
+ 64 1
+ 64 183
= 8296 8297
= 1 547
= 1 183
refl 6
law 8301
subst 8300 6 507 1329 8302
refl 507
law 8304
subst 8299 507 6 8303 8305
+ 58 6
refl 8307
law 8308
subst 8298 6 507 8306 8309
subst 8295 8254 183 8268 8310
mulS 507 1
law 8312
add0 8288
law 8314
subst 8293 8288 8294 8313 8315
subst 8293 8294 183 8311 8316
mp 8290 8291 8317
intro 8318
mp 8281 8287 8319
intro 8320
mp 8284 8285 8321
intro 8322
mp 8219 1329 8323
intro 8324
mp 8221 8276 8325
intro 8326
dne 8327
mp 8219 1329 8328
intro 8329
gen 8330
mp 696 8207 8331
intro 8332
dne 8333
intro 8334
mp 691 1329 1329
intro 8336
intro 8337
mp 699 1329 8338
intro 8339
dne 8340
mp 691 8335 8341
mp 8201 1329 8342
intro 8343
gen 8344
mp 702 1329 8345
intro 8346
dne 8347
intro 8348
gen 8349
mp 8149 8190 8350
gen 8351
mp 705 8137 8352
intro 8353
gen 6205
mp 687 8354 8355
intro 8356
mp 207 2309 6180
intro 8358
gen 8359
mp 682 8357 8360
intro 8361
mp 102 1329 4318
spec 92 1 1329
mp 92 1329 8364
intro 1329
intro 8366
gen 8367
mp 673 8365 8368
intro 8369
mp 676 8363 8370
intro 8371
gen 8372
mp 680 8362 8373
intro 8374
spec 229 1 1329
spec 228 0 8376
mp 668 8377 1329
mp 112 8378 2903
intro 8379
gen 8380
mp 670 8375 8381
intro 8382
= 853 274
imp 8384 89
all 8385
imp 8386 89
* 127 64
= 8388 69
spec 8385 64 1329
* 142 2692
= 8391 1
* 287 5
* 851 17
= 8394 2236
refl 8393
law 8396
subst 8395 287 17 1329 8397
= 1 8394
spec 1857 5 2605
subst 8399 8393 8388 8400 8397
subst 8392 8393 69 8398 8401
mp 8389 8390 8402
intro 8403
mp 8387 1329 8404
intro 8405
gen 8406
mp 446 1329 8407
intro 8408
dne 8409
intro 8410
gen 8411
gen 8412
gen 8413
mp 665 8383 8414
intro 8415
imp 431 656
all 8417
all 8418
imp 3123 656
spec 8418 208 1329
spec 8420 1 8421
mp 3119 8422 3127
gen 8423
intro 8424
all 8420
imp 8418 8426
all 8427
imp 3137 656
all 8429
ind 8418
mp 8430 8431 3168
spec 442 1 1329
= 51 1
imp 8434 89
imp 8435 375
imp 254 8436
spec 225 51 1329
spec 8437 1 8438
mp 254 8439 2908
refl 51
law 8441
subst 380 51 1 1329 8442
mp 380 1329 8443
intro 8444
mp 8435 8440 8445
mp 375 8433 8446
mp 389 8447 1329
imp 3173 89
imp 709 656
spec 8450 1 1329
mp 431 8451 1329
imp 375 8435
spec 204 51 1329
spec 8453 1 8454
mp 375 8455 1329
subst 382 1 51 1329 3060
mp 8434 8456 8457
intro 8458
mp 381 8452 8459
imp 769 89
imp 388 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
spec 8464 1 1329
imp 451 412
imp 3179 8468
spec 455 1 1329
spec 454 5 8470
spec 8469 17 8471
mp 379 8472 1329
mp 3179 8473 1329
mp 619 3719 8474
intro 8475
mp 3171 8467 8476
intro 8477
intro 8478
mp 651 1329 7909
intro 8480
dne 8481
mp 379 8479 8482
intro 8483
mp 651 1329 3721
intro 8485
dne 8486
mp 388 8484 8487
intro 8488
mp 652 8489 1329
mp 8466 1329 8490
intro 8491
gen 8492
mp 654 8460 8493
intro 8494
dne 8495
intro 8496
mp 431 1329 1329
intro 8498
intro 8499
mp 433 1329 8500
intro 8501
dne 8502
mp 431 8497 8503
intro 8504
mp 375 1329 1329
intro 8506
intro 8507
mp 433 1329 8508
intro 8509
dne 8510
mp 375 8505 8511
intro 8512
mp 434 1329 1329
intro 8514
intro 8515
mp 436 1329 8516
intro 8517
dne 8518
mp 434 8513 8519
intro 8520
mp 436 1329 7909
intro 8522
dne 8523
mp 379 8521 8524
intro 8525
mp 437 8526 1329
mp 8449 1329 8527
intro 8528
gen 8529
mp 439 8448 8530
intro 8531
dne 8532
mp 655 1329 8533
intro 8534
imp 92 89
imp 388 8536
imp 8537 89
spec 653 1 1329
mp 92 3719 8364
intro 8540
mp 8538 8539 8541
intro 8542
mp 655 1329 8543
intro 8544
mp 389 8535 8545
intro 8546
dne 8547
mp 655 1329 8548
intro 8549
* 370 1
= 8551 5
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 650 8556
imp 8557 89
spec 653 370 1329
mp 650 1329 1329
spec 102 370 1329
subst 8555 0 1 3061 8561
mp 8555 8560 8562
intro 8563
mp 8558 8559 8564
intro 8565
mp 655 1329 8566
intro 8567
mp 207 8550 8568
intro 8569
dne 8570
intro 8571
intro 8572
imp 919 656
spec 8574 1 1329
mp 709 8575 3809
intro 8576
gen 8577
mp 8418 8573 8578
intro 8579
gen 8580
intro 8581
gen 8582
mp 8428 8432 8583
mp 8419 8425 8584
mp 657 8416 8585
intro 8586
= 8 51
imp 8588 89
all 8589
imp 8590 89
imp 643 89
imp 8591 8592
imp 375 8593
all 8594
s 370
+ 8596 1
* 370 370
= 8597 8598
imp 8599 89
all 8600
imp 8601 89
= 8597 481
imp 8603 89
all 8604
imp 8605 89
imp 219 8592
imp 375 8607
all 8608
imp 8609 650
imp 8606 8610
imp 639 8611
spec 634 370 1329
spec 8612 51 8613
+ 370 0
= 8615 370
spec 637 0 1329
= 8615 1
+ 51 51
= 1 8619
= 8619 1
s 3375
= 8622 208
refl 8622
law 8624
subst 8623 3375 51 3379 8625
addS 51 0
law 8627
subst 8621 8622 370 8626 8628
refl 8619
law 8630
subst 8620 8619 370 8629 8631
refl 370
law 8633
subst 644 370 8619 8632 8634
+ 8619 0
add0 8619
law 8637
+ 1 0
= 8615 8639
refl 8615
law 8641
subst 8640 370 8619 8632 8642
subst 8618 8636 8619 8638 8643
subst 8618 8619 370 8635 8644
mp 8616 8617 8645
intro 8646
mp 639 8614 8647
+ 8596 51
= 8649 8598
spec 8600 51 1329
= 8649 1
+ 51 8619
+ 51 8653
= 1 8598
= 8598 1
* 8619 8619
= 8657 1
+ 8619 8619
+ 8619 1
+ 51 246
= 8660 8661
+ 51 5
+ 8663 1
+ 51 8
= 8664 8665
all 8666
spec 23 51 1329
spec 8667 51 8668
spec 8662 8619 8669
* 51 8619
+ 8671 8671
= 8672 1
+ 8619 8671
= 8674 8660
= 8671 1
+ 463 463
= 8677 1
+ 51 463
= 8679 246
spec 56 51 1329
refl 8679
law 8682
subst 8680 463 51 8681 8683
+ 1 463
= 8677 8685
refl 8677
law 8687
subst 8686 463 51 8681 8688
subst 8678 8679 8619 8684 8689
* 51 246
+ 463 55
= 8691 8692
* 51 8
+ 3226 55
= 8694 8695
all 8696
spec 74 51 1329
spec 8697 51 8698
spec 8693 51 8699
subst 8676 8677 8619 8690 8700
refl 8674
law 8702
subst 8675 8671 8619 8701 8703
+ 1 8671
= 8672 8705
refl 8672
law 8707
subst 8706 8671 8619 8701 8708
subst 8673 8674 8659 8704 8709
* 8619 1
+ 55 55
= 8711 8712
* 8663 1
+ 55 59
= 8714 8715
all 8716
spec 80 51 1329
spec 8717 51 8718
spec 8713 8619 8719
subst 8658 8672 8659 8710 8720
subst 8658 8659 8654 8670 8721
* 8619 370
= 8723 8711
refl 8723
law 8725
subst 8724 370 8619 8632 8726
* 1 370
= 8598 8728
refl 8598
law 8730
subst 8729 370 8619 8632 8731
subst 8656 8723 8657 8727 8732
subst 8656 8657 8654 8722 8733
subst 8655 8598 8654 8734 8731
+ 8653 51
= 8736 1
+ 8619 51
+ 51 8738
= 8739 246
spec 8662 51 8669
refl 8739
law 8742
subst 8740 8738 8653 8741 8743
+ 8653 1
+ 51 8660
= 8745 8746
spec 8667 8619 8668
spec 8747 51 8748
subst 8737 8739 8654 8744 8749
+ 1 51
= 8649 8751
= 8596 1
s 8619
= 1 8738
= 8738 1
s 8636
= 8757 208
refl 8757
law 8759
subst 8758 8636 8619 8638 8760
addS 8619 0
law 8762
subst 8756 8757 8754 8761 8763
refl 8738
law 8765
subst 8755 8738 8754 8764 8766
= 8596 208
refl 8596
law 8769
subst 8768 370 8619 8632 8770
subst 8753 8754 8738 8767 8771
subst 8753 8738 8653 8741 8772
refl 8649
law 8774
subst 8752 8596 8653 8773 8775
subst 8652 8736 8654 8750 8776
subst 8652 8654 8598 8735 8777
mp 8650 8651 8778
intro 8779
mp 8602 8648 8780
= 371 51
imp 8782 89
all 8783
imp 8784 89
spec 196 51 1329
imp 123 375
imp 541 8787
all 8788
spec 140 370 1329
spec 8789 1 8790
spec 8788 51 8791
mp 375 8792 1329
mp 8591 8793 1329
mp 8785 8786 8794
intro 8795
intro 8796
intro 8797
gen 8798
mp 8595 8781 8799
mp 650 8587 8800
intro 8801
= 487 142
imp 8803 89
all 8804
imp 8805 89
= 548 481
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8806 8811
imp 8812 89
imp 8813 123
all 8814
imp 8815 620
imp 375 8816
all 8817
imp 8818 89
imp 541 8819
imp 8820 89
imp 630 8821
imp 8821 630
imp 8823 89
imp 8822 8824
spec 614 5 1329
mp 8823 1329 1329
intro 8827
intro 8828
mp 8825 8826 8829
intro 8830
dne 8831
mp 541 1329 1329
imp 7798 8461
imp 375 8834
spec 8835 1 1329
mp 375 8836 1329
imp 3155 89
imp 8838 7798
spec 476 5 1329
spec 8839 1 8840
imp 8813 89
all 8842
spec 529 17 1329
= 548 142
imp 8845 89
all 8846
imp 8847 89
spec 196 127 1329
* 507 507
+ 8850 1
= 8851 142
imp 8852 89
all 8853
imp 8854 89
= 548 8850
imp 8856 89
all 8857
imp 8858 89
* 547 547
= 5574 8860
imp 8861 89
all 8862
imp 8863 89
+ 8860 1
= 8865 5
imp 8866 89
all 8867
imp 8868 89
imp 8869 5733
imp 8864 8870
= 5629 17
imp 8872 89
all 8873
imp 8874 89
= 5629 5
imp 8876 89
all 8877
imp 8878 89
imp 123 8879
imp 8875 8880
all 8881
* 183 183
spec 140 507 1329
spec 8882 8883 8884
spec 8871 127 8885
mp 8859 8886 1329
= 8851 478
imp 8888 89
all 8889
imp 8890 89
= 8865 579
imp 8892 89
all 8893
imp 8894 89
= 580 5
imp 8896 89
all 8897
imp 8898 89
imp 8899 8869
imp 8895 8900
* 947 947
+ 8902 1
= 8903 17
imp 8904 89
all 8905
imp 8906 89
= 8903 5
imp 8908 89
all 8909
imp 8910 89
imp 123 8911
imp 8907 8912
all 8913
spec 140 8883 1329
spec 8914 1186 8915
spec 8901 127 8916
= 548 17
imp 8918 89
all 8919
imp 8920 89
= 8865 69
imp 8922 89
all 8923
imp 8924 89
imp 5489 8925
imp 8921 8926
= 5574 127
imp 8928 89
all 8929
imp 8930 89
= 5880 163
imp 8932 89
all 8933
imp 8934 89
imp 123 8935
imp 8931 8936
all 8937
= 5629 127
imp 8939 89
all 8940
imp 8941 89
= 5951 163
imp 8943 89
all 8944
imp 8945 89
imp 123 8946
imp 8942 8947
all 8948
all 8949
spec 172 183 1329
spec 8950 1 8951
spec 8938 183 8952
spec 8927 1 8953
imp 136 5489
imp 552 8955
= 5574 17
imp 8957 89
all 8958
imp 8959 89
imp 123 5733
imp 8960 8961
all 8962
spec 140 183 1329
spec 8963 5 8964
spec 8956 1 8965
mp 3151 8966 1329
= 487 301
imp 8968 89
all 8969
imp 8970 89
= 5574 481
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8971 8976
imp 8977 89
imp 8978 136
spec 8979 1 1329
mp 8813 8980 1329
mp 123 8967 8981
mp 3155 8954 8982
mp 3155 8983 8982
mp 8891 8917 8984
mp 8806 1329 1329
intro 8986
intro 8987
mp 8812 1329 8988
intro 8989
dne 8990
mp 8806 8985 8991
mp 8855 8887 8992
mp 8848 8849 8993
mp 89 1329 8994
intro 8995
gen 8996
mp 8843 8844 8997
intro 8998
dne 8999
intro 9000
mp 474 8841 9001
mp 219 8837 9002
mp 619 9003 1329
intro 9004
intro 9005
intro 9006
gen 9007
mp 8818 8833 9008
intro 9009
mp 8821 8832 9010
intro 9011
intro 9012
intro 9013
gen 9014
gen 9015
mp 635 8802 9016
intro 9017
mp 387 1329 8508
intro 9019
dne 9020
mp 375 1329 9021
imp 596 89
all 9023
spec 529 5 1329
imp 3282 89
imp 3155 389
imp 3235 9027
imp 451 9028
spec 545 5 1329
spec 9029 17 9030
mp 3179 9031 1329
mp 541 9032 1329
imp 201 3155
imp 5551 9034
imp 123 5489
imp 8921 9036
all 9037
spec 140 6 1329
spec 9038 208 9039
spec 9035 17 9040
imp 136 3804
spec 190 5 1329
spec 9042 1 9043
imp 8813 136
spec 9045 1 1329
mp 596 9046 1329
mp 123 9044 9047
mp 188 9041 9048
imp 8813 919
spec 577 17 1329
mp 3235 9051 3288
spec 9050 1 9052
mp 596 9053 1329
mp 709 9049 9054
mp 3791 9033 9055
mp 9026 9056 1329
mp 89 1329 9057
intro 9058
gen 9059
mp 9024 9025 9060
intro 9061
dne 9062
intro 9063
intro 9064
intro 9065
gen 9066
mp 606 9022 9067
intro 9068
intro 9069
mp 610 1329 9070
mp 375 8433 1329
mp 389 9072 1329
imp 8978 123
all 9074
imp 9075 8461
imp 375 9076
spec 9077 1 1329
spec 415 1 1329
spec 414 17 9079
= 64 17
spec 617 5 1329
= 2692 1
= 1 69
= 70 2236
spec 66 5 1329
spec 9085 1 9086
refl 59
law 9088
subst 9084 59 64 9087 9089
subst 9083 59 17 1329 9090
mp 9081 9082 9091
intro 9092
mp 619 9080 9093
mp 3235 3392 1329
mp 730 3362 9095
mp 2828 9096 2780
intro 9097
mp 1082 9094 9098
mp 206 9099 2905
intro 9100
mp 2793 2904 9101
mp 254 8439 9102
imp 3155 987
spec 204 5 1329
spec 9104 17 9105
mp 3791 9106 1329
spec 53 5 1329
subst 4562 51 1 8457 9108
subst 9084 59 5 9109 9089
subst 986 59 17 1329 9110
mp 1024 9107 9111
intro 9112
mp 380 9113 8443
intro 9114
mp 8435 9103 9115
mp 375 9078 9116
= 580 142
imp 9118 89
all 9119
imp 9120 89
+ 1762 1
= 9122 301
imp 9123 89
all 9124
imp 9125 89
imp 9126 8979
= 580 298
imp 9128 89
all 9129
imp 9130 89
= 487 298
imp 9132 89
all 9133
imp 9134 89
= 5629 481
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9135 9140
imp 9141 89
imp 9142 123
imp 9131 9143
all 9144
spec 600 127 1329
spec 9145 5 9146
spec 9127 1 9147
all 922
imp 9149 89
= 580 274
imp 9151 89
all 9152
imp 9153 89
= 9122 335
imp 9155 89
all 9156
imp 9157 89
= 5171 5
imp 9159 89
all 9160
imp 9161 89
= 9122 5
imp 9163 89
all 9164
imp 9165 89
imp 9162 9166
imp 9158 9167
+ 1768 1
= 9169 17
imp 9170 89
all 9171
imp 9172 89
= 9169 5
imp 9174 89
all 9175
imp 9176 89
imp 123 9177
imp 9173 9178
all 9179
spec 140 478 1329
spec 9180 69 9181
spec 9168 127 9182
= 128 142
imp 9184 89
all 9185
imp 9186 89
= 9122 851
imp 9188 89
all 9189
imp 9190 89
imp 136 9191
imp 9187 9192
= 143 301
imp 9194 89
all 9195
imp 9196 89
= 162 818
imp 9198 89
all 9199
imp 9200 89
imp 123 9201
imp 9197 9202
all 9203
= 5073 163
imp 9205 89
all 9206
imp 9207 89
imp 123 9208
imp 5534 9209
all 9210
all 9211
spec 172 5 1329
spec 9212 17 9213
spec 9204 5 9214
spec 9193 5 9215
imp 132 89
imp 4637 89
imp 9218 4610
spec 221 17 1329
spec 9219 5 9220
mp 9217 9221 1329
mp 1063 9216 9222
mp 3231 9223 3317
mp 9154 9183 9224
= 69 127
imp 3299 9162
spec 125 69 1329
spec 9227 127 9228
mp 9226 9229 1329
mp 9150 9225 9230
mp 9121 9148 9231
mp 8813 9232 1329
intro 9233
gen 9234
mp 8815 9117 9235
mp 619 9236 9093
mp 89 1329 9237
intro 9238
all 9045
spec 9077 5 1329
mp 541 9241 1329
= 9122 142
imp 9243 89
all 9244
imp 9245 89
= 9169 301
imp 9247 89
all 9248
imp 9249 89
imp 8978 4637
imp 9250 9251
spec 9145 17 9146
spec 9252 1 9253
= 9122 274
imp 9255 89
all 9256
imp 9257 89
= 9169 335
imp 9259 89
all 9260
imp 9261 89
imp 9162 9177
imp 9262 9263
+ 1798 1
= 9265 17
imp 9266 89
all 9267
imp 9268 89
= 9265 5
imp 9270 89
all 9271
imp 9272 89
imp 123 9273
imp 9269 9274
all 9275
spec 140 579 1329
spec 9276 69 9277
spec 9264 127 9278
= 143 142
imp 9280 89
all 9281
imp 9282 89
= 9169 851
imp 9284 89
all 9285
imp 9286 89
imp 4637 9287
imp 9283 9288
= 5073 818
imp 9290 89
all 9291
imp 9292 89
imp 123 9293
imp 7752 9294
all 9295
= 5535 127
imp 9297 89
all 9298
imp 9299 89
= 7695 163
imp 9301 89
all 9302
imp 9303 89
imp 123 9304
imp 9300 9305
all 9306
all 9307
spec 172 17 1329
spec 9308 17 9309
spec 9296 17 9310
spec 9289 5 9311
spec 107 17 1329
mp 4509 9312 9313
mp 132 9314 1329
mp 9258 9279 9315
mp 9150 9316 9230
mp 9246 9254 9317
mp 8813 9318 1329
intro 9319
gen 9320
mp 9240 9242 9321
mp 3179 9322 1329
mp 89 1329 9323
intro 9324
mp 215 9239 9325
intro 9326
dne 9327
mp 89 1329 9328
intro 9329
gen 9330
mp 378 1329 9331
intro 9332
dne 9333
intro 9334
mp 431 9335 8503
intro 9336
mp 375 9337 8511
intro 9338
mp 434 9339 8519
intro 9340
mp 379 9341 8524
intro 9342
mp 437 9343 1329
mp 89 1329 9344
intro 9345
gen 9346
mp 439 9073 9347
intro 9348
dne 9349
intro 9350
dne 9351
intro 9352
mp 606 1329 1329
intro 9354
intro 9355
mp 608 1329 9356
intro 9357
dne 9358
mp 606 9353 9359
intro 9360
mp 608 1329 8508
intro 9362
dne 9363
mp 375 9361 9364
intro 9365
mp 609 9366 1329
intro 9367
mp 611 9071 9368
intro 9369
gen 9370
mp 615 9018 9371
intro 9372
spec 476 1 1329
spec 475 5 9374
= 589 127
imp 9376 89
all 9377
imp 9378 89
spec 196 17 1329
+ 481 1
= 9381 127
imp 9382 89
all 9383
imp 9384 89
= 548 8883
imp 9386 89
all 9387
imp 9388 89
+ 8883 1
= 9390 5
imp 9391 89
all 9392
imp 9393 89
imp 9394 5489
imp 9389 9395
* 208 208
spec 8963 9397 8964
spec 9396 17 9398
mp 593 1329 1329
intro 9400
intro 9401
mp 595 1329 9402
intro 9403
dne 9404
mp 593 9399 9405
= 9381 579
imp 9407 89
all 9408
imp 9409 89
= 9390 1762
imp 9411 89
all 9412
imp 9413 89
imp 9166 9394
imp 9414 9415
= 8851 17
imp 9417 89
all 9418
imp 9419 89
= 8851 5
imp 9421 89
all 9422
imp 9423 89
imp 123 9424
imp 9420 9425
all 9426
spec 140 9397 1329
spec 9427 478 9428
spec 9416 17 9429
= 9390 163
imp 9431 89
all 9432
imp 9433 89
imp 201 9434
imp 3791 9435
= 589 142
imp 9437 89
all 9438
imp 9439 89
* 507 17
+ 9441 1
= 9442 851
imp 9443 89
all 9444
imp 9445 89
imp 123 9446
imp 9440 9447
all 9448
* 547 17
+ 9450 1
= 9451 163
imp 9452 89
all 9453
imp 9454 89
imp 123 9455
imp 552 9456
all 9457
all 9458
spec 172 208 1329
spec 9459 5 9460
spec 9449 208 9461
spec 9436 5 9462
mp 431 9463 1329
mp 431 9464 1329
mp 9410 9430 9465
mp 584 9466 1329
mp 9385 9406 9467
mp 9379 9380 9468
intro 9469
mp 432 9375 9470
intro 9471
intro 9472
gen 9473
gen 9474
gen 9475
mp 601 9373 9476
intro 9477
imp 596 709
imp 3235 9479
spec 574 5 1329
spec 9480 1 9481
mp 541 9482 1329
mp 506 9483 1329
intro 9484
gen 9485
intro 9486
gen 9487
mp 578 9478 9488
intro 9489
imp 7794 709
spec 472 5 1329
spec 9491 1 9492
= 184 17
imp 9494 89
all 9495
imp 9496 89
spec 196 5 1329
= 580 17
imp 9499 89
all 9500
imp 9501 89
= 184 579
imp 9503 89
all 9504
imp 9505 89
= 589 1762
imp 9507 89
all 9508
imp 9509 89
imp 9166 3155
imp 9510 9511
spec 9038 478 9039
spec 9512 5 9513
spec 570 5 1329
mp 541 9515 1329
mp 9506 9514 9516
= 580 478
imp 9518 89
all 9519
imp 9520 89
= 9122 579
imp 9522 89
all 9523
imp 9524 89
imp 8899 9166
imp 9525 9526
spec 9180 1186 9181
spec 9527 5 9528
= 9122 69
imp 9530 89
all 9531
imp 9532 89
imp 136 9533
imp 132 9534
spec 9212 1 9213
spec 170 5 9536
spec 9535 1 9537
mp 123 9538 1329
mp 123 9539 1329
mp 9521 9529 9540
mp 499 1329 1329
intro 9542
intro 9543
mp 505 1329 9544
intro 9545
dne 9546
mp 499 9541 9547
mp 9502 9517 9548
mp 9497 9498 9549
intro 9550
mp 215 9493 9551
intro 9552
intro 9553
gen 9554
gen 9555
mp 575 9490 9556
intro 9557
s 3226
+ 9559 1
= 9560 478
imp 9561 89
all 9562
imp 9563 89
= 7 9559
imp 9565 89
all 9566
imp 9567 89
= 184 3255
imp 9569 89
all 9570
imp 9571 89
= 3256 5
imp 9573 89
all 9574
imp 9575 89
imp 9576 201
imp 9572 9577
s 55
spec 3158 9579 3159
spec 9578 1186 9580
= 208 9579
= 6 1
imp 9583 201
spec 125 208 1329
spec 9584 9579 9585
= 1 9559
= 9559 1
spec 15 1 1329
spec 14 51 9589
+ 5 51
= 1 9591
= 9591 1
s 8639
s 6599
= 9595 208
add0 1
law 9597
refl 9594
law 9599
subst 9596 8639 1 9598 9600
addS 1 0
law 9602
subst 9593 9594 208 9601 9603
refl 8751
law 9605
subst 9592 8751 208 9604 9606
= 9559 208
spec 56 1 1329
refl 9579
law 9610
subst 9608 55 1 9609 9611
subst 9588 208 8751 9607 9612
subst 9588 8751 246 9590 9613
subst 9587 9579 246 9614 9611
subst 9583 8751 246 9590 9607
subst 9583 246 9579 9615 9616
mp 9582 9586 9617
mp 9568 9581 9618
= 3256 579
imp 9620 89
all 9621
imp 9622 89
imp 8899 9576
imp 9623 9624
= 3242 17
imp 9626 89
all 9627
imp 9628 89
= 3242 5
imp 9630 89
all 9631
imp 9632 89
imp 123 9633
imp 9629 9634
all 9635
spec 140 9579 1329
spec 9636 1186 9637
spec 9625 1186 9638
= 3256 69
imp 9640 89
all 9641
imp 9642 89
imp 123 9643
imp 250 9644
imp 541 9645
spec 3273 1 3274
spec 3272 1 9647
spec 9646 1 9648
mp 375 9649 1329
spec 3388 1 3389
mp 3386 9651 3391
mp 375 9652 1329
mp 254 9650 9653
spec 107 1 1329
mp 107 9654 9655
mp 9564 9639 9656
= 1186 1186
= 478 1
imp 9659 8899
spec 125 1186 1329
spec 9660 1186 9661
mp 9658 9662 3843
mp 491 9657 9663
mp 9564 9619 9664
intro 9665
gen 9666
mp 571 9558 9667
intro 9668
= 554 9450
imp 9670 89
all 9671
imp 9672 89
s 329
+ 9674 1
* 947 127
= 9675 9676
imp 9677 89
all 9678
imp 9679 89
+ 9676 1
= 9681 5
imp 9682 89
all 9683
imp 9684 89
= 9675 5
imp 9686 89
all 9687
imp 9688 89
imp 9685 9689
imp 9680 9690
s 1381
+ 9692 1
= 9693 17
imp 9694 89
all 9695
imp 9696 89
= 9693 5
imp 9698 89
all 9699
imp 9700 89
imp 123 9701
imp 9697 9702
all 9703
s 163
spec 140 9705 1329
spec 9704 5579 9706
spec 9691 70 9707
+ 161 51
+ 9709 1
= 9710 9450
imp 9711 89
all 9712
imp 9713 89
= 554 9709
imp 9715 89
all 9716
imp 9717 89
+ 329 51
= 9675 9719
imp 9720 89
all 9721
imp 9722 89
+ 9719 1
= 9724 5
imp 9725 89
all 9726
imp 9727 89
imp 9728 9689
imp 9723 9729
+ 163 51
spec 9704 9731 9706
spec 9730 5579 9732
= 9705 9731
= 553 1
imp 9735 9689
spec 125 9705 1329
spec 9736 9731 9737
+ 51 2053
= 1 9709
= 9709 1
+ 2053 51
+ 1114 1
+ 1 1114
= 9743 9744
spec 15 2053 1329
spec 9745 51 9746
= 9709 8751
refl 9731
law 9749
subst 9748 163 2053 2069 9750
subst 9741 9742 9739 9747 9751
subst 9740 9731 9739 9752 9750
s 2053
+ 1114 51
= 1 9755
= 9755 1
+ 2053 0
s 9758
+ 1114 0
s 9760
= 9761 208
add0 2053
law 9763
refl 9759
law 9765
subst 9762 9758 2053 9764 9766
addS 2053 0
law 9768
subst 9757 9759 9754 9767 9769
refl 9742
law 9771
subst 9756 9742 9754 9770 9772
= 553 208
refl 9705
law 9775
subst 9774 163 2053 2069 9776
subst 9735 9754 9742 9773 9777
subst 9735 9742 9739 9747 9778
subst 9735 9739 9731 9753 9779
mp 9734 9738 9780
mp 9718 9733 9781
+ 161 17
+ 9783 1
= 9784 9450
imp 9785 89
all 9786
imp 9787 89
= 9710 9783
imp 9789 89
all 9790
imp 9791 89
+ 329 127
= 9724 9793
imp 9794 89
all 9795
imp 9796 89
+ 9793 1
= 9798 5
imp 9799 89
all 9800
imp 9801 89
imp 9802 9728
imp 9797 9803
+ 1381 51
+ 9805 1
= 9806 17
imp 9807 89
all 9808
imp 9809 89
= 9806 5
imp 9811 89
all 9812
imp 9813 89
imp 123 9814
imp 9810 9815
all 9816
+ 163 5
spec 140 9731 1329
spec 9817 9818 9819
spec 9804 5579 9820
= 162 161
imp 9822 89
all 9823
imp 9824 89
+ 329 1
= 9826 329
imp 9827 89
all 9828
imp 9829 89
+ 329 5
= 9724 9831
imp 9832 89
all 9833
imp 9834 89
imp 254 9835
imp 9830 9836
+ 1381 1
= 9838 1381
imp 9839 89
all 9840
imp 9841 89
+ 1381 17
+ 9843 1
+ 1381 5
= 9844 9845
imp 9846 89
all 9847
imp 9848 89
imp 123 9849
imp 9842 9850
all 9851
+ 1423 1
= 9853 127
imp 9854 89
all 9855
imp 9856 89
+ 1423 17
+ 9858 1
= 9859 150
imp 9860 89
all 9861
imp 9862 89
imp 123 9863
imp 9857 9864
all 9865
all 9866
spec 159 163 1329
spec 9867 163 9868
spec 9852 51 9869
spec 9837 5 9870
spec 107 163 1329
mp 9825 9871 9872
mp 250 9873 1329
mp 9792 9821 9874
= 9818 5579
= 9783 1
imp 9877 9802
spec 125 9818 1329
spec 9878 5579 9879
+ 5 2053
= 1 9450
= 9450 1
+ 51 127
* 9884 5
+ 51 142
* 9886 17
= 9887 1
+ 3226 163
+ 3254 161
= 9890 1
+ 5 163
+ 17 161
= 9893 25
refl 9892
law 9895
subst 9894 163 2053 2069 9896
+ 1 161
= 9890 9898
refl 9889
law 9900
subst 9899 3226 5 3227 9901
subst 9891 9892 9881 9897 9902
* 9886 1
+ 55 853
= 9904 9905
spec 8717 127 8718
spec 9906 5 9907
subst 9888 9889 9881 9903 9908
= 9450 2236
= 547 1
+ 127 51
spec 6680 51 6681
+ 142 51
= 1 9914
= 9914 1
s 5022
+ 142 0
s 9918
= 9919 208
refl 9917
law 9921
subst 9920 5022 127 5024 9922
addS 127 0
law 9924
subst 9916 9917 507 9923 9925
refl 9912
law 9927
subst 9915 9912 507 9926 9928
subst 9911 9912 9884 9913 9929
refl 5579
law 9931
subst 9910 507 9884 9930 9932
subst 9883 9885 9881 9909 9933
subst 9882 5579 9881 9934 9932
+ 2053 5
spec 9745 5 9746
= 9783 42
refl 9818
law 9939
subst 9938 163 2053 2069 9940
subst 9877 9936 9881 9937 9941
subst 9877 9881 5579 9935 9942
mp 9876 9880 9943
mp 9788 9875 9944
mp 9714 9782 9945
mp 9673 9708 9946
= 5574 142
imp 9948 89
all 9949
imp 9950 89
= 9681 851
imp 9952 89
all 9953
imp 9954 89
imp 136 9955
imp 9951 9956
= 5629 301
imp 9958 89
all 9959
imp 9960 89
= 5951 818
imp 9962 89
all 9963
imp 9964 89
imp 123 9965
imp 9961 9966
all 9967
= 5643 127
imp 9969 89
all 9970
imp 9971 89
= 6032 163
imp 9973 89
all 9974
imp 9975 89
imp 123 9976
imp 9972 9977
all 9978
all 9979
spec 172 507 1329
spec 9980 17 9981
spec 9968 5 9982
spec 9957 1 9983
mp 552 9984 1329
mp 123 9985 1329
mp 9455 9947 9986
intro 9987
intro 9988
intro 9989
gen 9990
gen 9991
gen 9992
gen 9993
mp 565 9669 9994
intro 9995
= 17 51
imp 9997 89
imp 987 389
imp 9998 9999
imp 451 10000
spec 536 5 1329
spec 10001 1 10002
mp 412 10003 1329
= 51 5
spec 8453 5 8454
mp 541 10006 1329
mp 10005 10007 3736
intro 10008
mp 532 10004 10009
spec 9104 1 9105
mp 201 10011 1329
mp 202 10010 10012
intro 10013
intro 10014
intro 10015
gen 10016
gen 10017
mp 546 9996 10018
intro 10019
mp 385 1329 1329
intro 10021
intro 10022
mp 387 1329 10023
intro 10024
dne 10025
spec 384 5 10026
mp 412 10027 1329
mp 532 10028 1329
mp 119 1329 10029
intro 10030
intro 10031
intro 10032
intro 10033
gen 10034
gen 10035
mp 537 10020 10036
intro 10037
= 487 183
imp 10039 89
all 10040
imp 10041 89
= 8223 481
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10042 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 529 10052
all 10053
= 487 0
imp 10055 89
all 10056
imp 10057 89
= 246 481
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10058 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
ind 529
spec 10066 0 1329
mp 470 10070 1329
intro 10071
mp 10068 10069 10072
= 487 547
imp 10074 89
all 10075
imp 10076 89
s 547
+ 10078 1
= 10079 481
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 596 10089
spec 525 5 1329
spec 10090 1 10091
mp 506 10092 1329
mp 523 1329 10093
intro 10094
gen 10095
mp 528 1329 10096
intro 10097
dne 10098
intro 10099
gen 10100
mp 10054 10073 10101
mp 530 10038 10102
intro 10103
= 9381 183
imp 10105 89
all 10106
imp 10107 89
s 6
* 10109 10109
= 8223 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10108 10115
imp 10116 89
spec 521 208 1329
* 8222 8222
= 7 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 9394 10124
imp 10125 89
= 8 8883
imp 10127 89
all 10128
imp 10129 89
= 481 1
imp 10130 10131
imp 9394 10132
spec 229 9397 1329
spec 10133 6 10134
imp 8246 89
= 8 507
imp 10137 89
all 10138
imp 10139 89
imp 10136 10140
spec 476 6 1329
spec 10141 9397 10142
mp 10047 10143 1329
mp 10108 10135 10144
mp 503 1329 1329
intro 10146
intro 10147
mp 505 1329 10148
intro 10149
dne 10150
mp 503 10145 10151
spec 494 208 1329
subst 10126 9397 6 10152 10153
mp 10117 10118 10154
intro 10155
mp 523 1329 10156
intro 10157
spec 521 1 1329
= 25 183
imp 10160 89
all 10161
imp 10162 89
imp 136 8899
imp 584 10164
= 9122 17
imp 10166 89
all 10167
imp 10168 89
imp 123 9166
imp 10169 10170
all 10171
spec 140 1186 1329
spec 10172 5 10173
spec 10165 6 10174
mp 499 10175 9547
spec 117 5 1329
mp 10163 10176 10177
mp 10042 1329 10178
mp 10046 10179 1329
intro 10180
mp 10049 10159 10181
intro 10182
mp 523 1329 10183
intro 10184
mp 10047 10158 10185
intro 10186
dne 10187
intro 10188
gen 10189
gen 10190
mp 526 10104 10191
intro 10192
spec 107 1186 1329
mp 491 1329 10194
spec 485 1 1329
mp 485 10195 10196
intro 10197
gen 10198
mp 495 10193 10199
intro 10200
s 1186
+ 1 1
+ 10202 10203
= 10204 9397
spec 483 10203 1329
+ 5 5
+ 479 10207
= 10208 1
+ 1 1186
+ 1 10210
+ 51 10211
= 1 481
* 246 246
* 8663 8663
= 10215 1
+ 246 10210
spec 8667 1 8668
spec 8666 10210 10218
* 1 246
+ 8691 10220
* 51 8663
* 5 8663
+ 10222 10223
= 10224 1
+ 246 10220
+ 8663 10223
= 10227 8664
= 10223 1
+ 52 1186
* 5 51
+ 10231 478
= 10232 2630
spec 53 1 1329
refl 10230
law 10235
subst 10233 52 1 10234 10236
* 5 246
+ 10231 59
= 10238 10239
spec 74 1 1329
spec 73 51 10241
spec 10240 1 10242
subst 10229 10230 10210 10237 10243
refl 10226
law 10245
subst 10228 10220 10210 10244 10246
+ 1 10223
= 10224 10248
= 10222 1
+ 463 3226
= 10251 1
+ 51 55
+ 51 3226
= 10254 246
refl 10253
law 10256
subst 10255 55 1 9609 10257
+ 1 3226
= 10251 10259
refl 8692
law 10261
subst 10260 463 51 8681 10262
subst 10252 10253 246 10258 10263
spec 8693 1 8699
subst 10250 8692 246 10264 10265
refl 10221
law 10267
subst 10249 8691 246 10266 10268
subst 10225 10226 10217 10247 10269
spec 8717 1 8718
spec 8716 246 10271
subst 10216 10221 10217 10270 10272
subst 10216 10217 10212 10219 10273
* 246 208
* 8663 6
= 10276 8714
refl 10275
law 10278
subst 10277 208 246 9616 10279
* 1 6
= 481 10281
refl 9397
law 10283
subst 10282 208 246 9616 10284
subst 10131 10275 10214 10280 10285
subst 10131 10214 10212 10274 10286
subst 10213 9397 10212 10287 10284
+ 51 1186
+ 10289 10203
+ 51 478
+ 10291 10207
= 10292 1
+ 1186 10203
+ 51 10294
+ 478 10207
+ 51 10296
= 10297 246
= 10296 1
+ 1186 1
+ 1 10300
+ 478 5
+ 5 10302
= 10303 8
= 487 2630
spec 15 1186 1329
spec 10305 1 10306
refl 10301
law 10308
subst 10304 10300 10210 10307 10309
+ 478 8
+ 5 487
= 10311 10312
+ 579 8
+ 5 580
= 10314 10315
all 10316
spec 34 1186 1329
spec 10317 1 10318
spec 10313 1 10319
subst 10299 10301 10211 10310 10320
refl 10295
law 10322
subst 10298 10294 10211 10321 10323
+ 10291 1
+ 51 487
= 10325 10326
spec 8667 1186 8668
spec 10327 10203 10328
subst 10293 10295 10212 10324 10329
+ 1 10207
= 10208 10331
= 479 1
+ 1186 51
spec 10305 51 10306
+ 478 51
= 1 10336
= 10336 1
+ 1186 0
s 10339
s 2544
= 10341 208
add0 1186
law 10343
refl 10340
law 10345
subst 10342 10339 1186 10344 10346
addS 1186 0
law 10348
subst 10338 10340 10202 10347 10349
refl 10334
law 10351
subst 10337 10334 10202 10350 10352
subst 10333 10334 10289 10335 10353
refl 10204
law 10355
subst 10332 10202 10289 10354 10356
subst 10209 10290 10212 10330 10357
subst 10209 10212 9397 10288 10358
mp 10205 10206 10359
intro 10360
gen 10361
mp 486 10201 10362
intro 10363
mp 201 1329 6091
intro 10365
dne 10366
intro 10367
gen 10368
gen 10369
mp 477 10364 10370
intro 10371
spec 225 1 1329
spec 224 5 10373
mp 219 10374 7802
imp 986 136
spec 125 5 1329
spec 10376 1 10377
subst 382 1 5 1329 3060
mp 119 10378 10379
mp 123 1329 10380
intro 10381
mp 390 10375 10382
intro 10383
gen 10384
gen 10385
mp 473 10372 10386
intro 10387
+ 457 0
= 10389 0
spec 460 0 1329
= 10389 1
= 10389 8639
refl 10389
law 10394
subst 10393 457 0 2868 10395
subst 10392 2863 0 2865 10396
mp 10390 10391 10397
intro 10398
mp 462 1329 10399
= 3375 463
spec 465 0 1329
= 3375 1
= 1 463
refl 463
law 10405
subst 10404 463 51 8681 10406
subst 10403 51 463 10407 3379
mp 10401 10402 10408
intro 10409
mp 467 10400 10410
intro 10411
mp 470 10388 10412
intro 10413
= 1856 17
spec 7533 59 1329
* 301 69
= 10417 1
* 336 5
= 10419 1
= 10419 64
refl 1855
law 10422
subst 10421 851 127 1329 10423
subst 10420 287 17 1329 10424
= 1 10419
spec 2199 1 2200
subst 10426 1855 1856 10427 10423
subst 10418 1855 17 10425 10428
mp 10415 10416 10429
intro 10430
mp 7535 1329 10431
intro 10432
gen 10433
mp 446 1329 10434
intro 10435
dne 10436
mp 3670 1329 10437
intro 10438
gen 10439
mp 446 1329 10440
intro 10441
dne 10442
intro 10443
intro 10444
gen 10445
gen 10446
gen 10447
mp 456 10414 10448
intro 10449
spec 401 1 1329
mp 375 10451 1329
mp 389 10452 1329
imp 709 89
imp 375 10454
imp 10455 89
imp 10456 89
imp 619 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
spec 10460 1 1329
spec 414 5 9079
mp 379 10464 1329
spec 2794 5 2795
spec 3388 5 3389
mp 3386 10467 3391
mp 541 10468 1329
mp 250 10466 10469
mp 3290 10470 3303
intro 10471
mp 264 10465 10472
mp 206 10473 2905
intro 10474
mp 2793 2904 10475
mp 254 8439 10476
mp 8435 10477 8445
mp 375 1329 10478
spec 426 1 1329
spec 425 5 10480
mp 379 10481 1329
mp 264 10482 10472
mp 219 10374 10483
mp 390 10484 1329
mp 431 10479 10485
intro 10486
mp 434 7907 10487
intro 10488
mp 437 10463 10489
intro 10490
intro 10491
mp 390 1329 1329
intro 10493
intro 10494
mp 392 1329 10495
intro 10496
dne 10497
mp 390 10492 10498
intro 10499
mp 381 1329 1329
intro 10501
intro 10502
mp 392 1329 10503
intro 10504
dne 10505
mp 381 10500 10506
intro 10507
mp 393 1329 1329
intro 10509
intro 10510
mp 395 1329 10511
intro 10512
dne 10513
mp 393 10508 10514
intro 10515
mp 395 1329 7909
intro 10517
dne 10518
mp 379 10516 10519
intro 10520
mp 396 10521 1329
mp 10462 1329 10522
intro 10523
gen 10524
mp 398 10453 10525
intro 10526
dne 10527
intro 10528
intro 10529
gen 10530
mp 443 10450 10531
intro 10532
= 4973 17
imp 10534 89
all 10535
imp 10536 89
= 128 163
imp 10538 89
all 10539
imp 10540 89
= 143 161
imp 10542 89
all 10543
imp 10544 89
= 162 5
imp 10546 89
all 10547
imp 10548 89
imp 10549 4637
imp 10545 10550
imp 123 7648
imp 7576 10552
all 10553
spec 140 17 1329
spec 10554 70 10555
spec 10551 5 10556
= 143 851
imp 10558 89
all 10559
imp 10560 89
imp 254 10561
spec 422 17 1329
spec 10562 1 10563
mp 254 10564 2908
mp 10541 10557 10565
imp 6584 10549
spec 125 70 1329
spec 10567 5 10568
mp 409 10569 1329
mp 10537 10566 10570
intro 10571
= 163 287
subst 10573 1 0 1329 3488
subst 6584 2489 0 2529 10574
subst 986 70 0 10575 6597
mp 263 1329 10576
intro 10577
mp 207 10572 10578
mp 132 1329 10579
intro 10580
gen 10581
mp 411 1329 10582
intro 10583
dne 10584
intro 10585
intro 10586
gen 10587
gen 10588
mp 427 10533 10589
intro 10590
+ 3906 1
= 10592 69
imp 10593 89
all 10594
imp 10595 89
= 25 3906
imp 10597 89
all 10598
imp 10599 89
* 127 51
= 128 10601
imp 10602 89
all 10603
imp 10604 89
+ 10601 1
= 10606 5
imp 10607 89
all 10608
imp 10609 89
imp 10610 136
imp 10605 10611
= 143 17
imp 10613 89
all 10614
imp 10615 89
imp 123 4637
imp 10616 10617
all 10618
spec 140 5 1329
spec 10619 10231 10620
spec 10612 59 10621
= 5 10231
spec 10376 10231 10377
= 1 3906
refl 10231
law 10626
subst 10625 10231 5 9108 10627
mp 10623 10624 10628
mp 10600 10622 10629
= 10606 163
imp 10631 89
all 10632
imp 10633 89
imp 254 10634
imp 4509 10635
= 162 851
imp 10637 89
all 10638
imp 10639 89
imp 123 10640
imp 9283 10641
all 10642
spec 9212 5 9213
spec 10643 51 10644
spec 10636 1 10645
mp 3231 10646 3317
mp 254 10647 1329
mp 10596 10630 10648
intro 10649
gen 10650
gen 10651
mp 423 10591 10652
intro 10653
spec 407 1 1329
subst 379 5 0 1329 1329
mp 406 10655 10656
mp 206 1329 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
mp 416 10654 10663
intro 10664
spec 49 1 1329
= 1 5224
refl 48
law 10668
subst 10667 48 5 1329 10669
subst 986 48 0 10666 10670
mp 263 1329 10671
intro 10672
gen 10673
mp 405 1329 10674
intro 10675
dne 10676
intro 10677
gen 10678
mp 408 10665 10679
intro 10680
imp 624 89
imp 10682 89
imp 381 10683
imp 10684 89
imp 10685 89
imp 619 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
spec 10689 1 1329
mp 390 10501 1329
intro 10693
mp 393 7907 10694
intro 10695
mp 396 10692 10696
intro 10697
mp 10691 1329 10698
intro 10699
dne 10700
intro 10701
intro 10702
gen 10703
mp 385 8506 10704
intro 10705
mp 388 1329 10706
intro 10707
dne 10708
intro 10709
intro 10710
gen 10711
mp 402 10681 10712
intro 10713
+ 17 51
+ 10715 1
= 10716 9591
imp 10717 89
all 10718
imp 10719 89
= 7556 18
imp 10721 89
all 10722
imp 10723 89
imp 10724 10616
all 10725
spec 181 5 1329
spec 10726 1 10727
spec 179 51 10728
= 184 9591
imp 10730 89
all 10731
imp 10732 89
= 10716 183
imp 10734 89
all 10735
imp 10736 89
+ 9912 1
= 10738 507
imp 10739 89
all 10740
imp 10741 89
= 10738 5
imp 10743 89
all 10744
imp 10745 89
imp 3155 10746
imp 10742 10747
+ 9914 1
= 10749 17
imp 10750 89
all 10751
imp 10752 89
= 10749 5
imp 10754 89
all 10755
imp 10756 89
imp 123 10757
imp 10753 10758
all 10759
spec 140 9591 1329
spec 10760 6 10761
spec 10748 8751 10762
= 9591 6
= 10715 1
imp 10765 10746
spec 125 9591 1329
spec 10766 6 10767
spec 5144 51 5145
= 1 10715
+ 17 0
s 10771
= 10772 208
refl 9595
law 10774
subst 10773 6599 5 6601 10775
addS 5 0
law 10777
subst 10765 9595 6 10776 10778
refl 9591
law 10780
subst 10770 9591 6 10779 10781
subst 8241 9591 8663 10769 10782
subst 8300 6 8663 10783 8302
subst 10765 8663 6 10784 10769
mp 10764 10768 10785
mp 10737 10763 10786
= 7 9591
imp 10788 89
all 10789
imp 10790 89
spec 9035 8751 9040
mp 188 10792 1329
= 208 8751
spec 9584 8751 9585
subst 9592 8751 246 9590 9606
subst 9583 246 8751 10796 9616
mp 10794 10795 10797
mp 10791 10793 10798
mp 10733 10787 10799
mp 10720 10729 10800
intro 10801
gen 10802
gen 10803
mp 369 10714 10804
intro 10805
= 1252 1
+ 306 320
+ 1361 1373
= 10809 1
+ 316 323
* 1367 5
+ 1364 10812
* 1363 5
+ 1374 10814
+ 10813 10815
= 10816 1
* 1 7258
* 1 4074
* 5 7258
* 5 4074
+ 10820 10821
+ 10819 10822
+ 10818 10823
* 1254 18
= 1 10825
= 10825 1
+ 7258 4074
* 10828 13
* 298 1242
+ 7268 10830
* 10831 7497
= 10832 1
+ 10818 10820
+ 10819 10821
+ 10834 10835
* 5 7268
* 17 7268
+ 10837 10838
* 5 10830
* 17 10830
+ 10840 10841
+ 10839 10842
= 10843 1
+ 10820 10835
+ 10818 10845
+ 10838 10842
+ 10837 10847
+ 10837 1
= 10848 10849
+ 10840 1
+ 10838 10851
+ 10838 1
+ 10840 10853
= 10852 10854
* 298 1246
* 127 10856
+ 10857 8
+ 10857 1
+ 5 10859
= 10858 10860
all 10861
spec 34 10820 1329
spec 10862 10819 10863
spec 10855 10821 10864
refl 10846
law 10866
subst 10850 10845 10823 10865 10867
+ 10839 1
+ 10837 10853
= 10869 10870
* 17 10856
+ 10872 5
+ 10873 1
+ 10872 8
= 10874 10875
all 10876
spec 23 10818 1329
spec 10877 10820 10878
spec 10871 10835 10879
subst 10844 10846 10824 10868 10880
* 7258 13
* 4074 13
+ 10882 10883
* 7268 7497
* 10830 7497
+ 10885 10886
= 10887 1
+ 10834 10883
+ 10839 10886
= 10890 10869
= 10886 1
* 4074 1
* 4074 5
+ 10893 10894
* 10830 5
* 10830 17
+ 10896 10897
= 10898 1
+ 10819 10894
+ 10840 10897
= 10901 10851
= 10897 1
* 301 7017
* 298 7101
= 10905 1
* 2094 307
spec 2099 307 2100
* 818 307
* 305 1242
* 1 1242
= 10910 10911
refl 10909
law 10913
subst 10912 818 2094 2106 10914
= 1 10910
spec 2113 307 2114
subst 10916 10909 10904 10917 10914
subst 10906 10909 10907 10915 10918
subst 10906 10907 10821 10908 10919
* 301 1426
* 298 1451
= 10922 327
= 1427 10911
spec 66 307 1329
spec 10924 5 10925
refl 10921
law 10927
subst 10923 1426 7017 10926 10928
* 10830 1
* 298 1427
= 10930 10931
spec 1962 307 1963
spec 10932 5 10933
subst 10903 10921 10904 10929 10934
subst 10903 10904 10821 10920 10935
refl 10900
law 10937
subst 10902 10894 10821 10936 10938
+ 1 10897
= 10898 10940
= 10896 1
* 301 7055
* 5 1242
* 298 10944
= 10945 1
* 2104 307
* 6806 1
* 5 327
= 10948 10949
spec 85 301 2595
spec 10950 307 10951
* 820 307
* 332 1242
= 10954 10911
spec 1914 1 1915
refl 10953
law 10957
subst 10955 820 2104 10956 10958
= 1 10954
spec 1962 1 1963
spec 2173 307 10961
subst 10960 10953 10943 10962 10958
subst 10946 10953 10947 10959 10963
subst 10946 10947 10819 10952 10964
* 301 1384
* 298 1421
= 10967 327
spec 10924 1 10925
refl 10966
law 10970
subst 10968 1384 7055 10969 10971
spec 10932 1 10933
subst 10942 10966 10943 10972 10973
subst 10942 10943 10819 10965 10974
refl 10895
law 10976
subst 10941 10893 10819 10975 10977
subst 10899 10900 10835 10939 10978
* 10830 8
+ 10896 10930
= 10980 10981
* 297 1246
* 10983 8
* 10983 5
* 10983 1
+ 10985 10986
= 10984 10987
all 10988
spec 74 4074 1329
spec 10989 1 10990
spec 10982 5 10991
subst 10892 10895 10835 10979 10992
refl 10889
law 10994
subst 10891 10883 10835 10993 10995
+ 1 10886
= 10887 10997
= 10885 1
* 7258 1
* 7258 5
+ 11000 11001
* 7268 5
* 7268 17
+ 11003 11004
= 11005 1
+ 10818 11001
+ 10837 11004
= 11008 10849
= 11004 1
* 142 7017
* 301 7101
= 11012 1
* 2043 307
spec 2187 307 2188
* 851 307
* 336 1242
= 11017 10911
refl 11016
law 11019
subst 11018 851 2043 2131 11020
= 1 11017
spec 2199 307 2200
subst 11022 11016 11011 11023 11020
subst 11013 11016 11014 11021 11024
subst 11013 11014 10820 11015 11025
* 142 1426
* 301 1451
= 11028 820
refl 11027
law 11030
subst 11029 1426 7017 10926 11031
* 7268 1
* 301 1427
= 11033 11034
spec 2174 307 2175
spec 11035 5 11036
subst 11010 11027 11011 11032 11037
subst 11010 11011 10820 11026 11038
refl 11007
law 11040
subst 11009 11001 10820 11039 11041
+ 1 11004
= 11005 11043
= 11003 1
* 142 7055
* 301 10944
= 11047 1
* 1866 307
* 2094 1
* 5 820
= 11050 11051
spec 85 142 2595
spec 11052 307 11053
* 853 307
* 818 1242
= 11056 10911
spec 2129 1 2130
refl 11055
law 11059
subst 11057 853 1866 11058 11060
= 1 11056
spec 2174 1 2175
spec 1879 307 11063
subst 11062 11055 11046 11064 11060
subst 11048 11055 11049 11061 11065
subst 11048 11049 10818 11054 11066
* 142 1384
* 301 1421
= 11069 820
refl 11068
law 11071
subst 11070 1384 7055 10969 11072
spec 11035 1 11036
subst 11045 11068 11046 11073 11074
subst 11045 11046 10818 11067 11075
refl 11002
law 11077
subst 11044 11000 10818 11076 11078
subst 11006 11007 10834 11042 11079
* 7268 8
+ 11003 11033
= 11081 11082
* 10856 8
* 10856 5
* 10856 1
+ 11085 11086
= 11084 11087
all 11088
spec 74 7258 1329
spec 11089 1 11090
spec 11083 5 11091
subst 10999 11002 10834 11080 11092
refl 10884
law 11094
subst 10998 10882 10834 11093 11095
subst 10888 10889 10836 10996 11096
* 10831 1
+ 11033 10930
= 11098 11099
+ 10856 5
* 11101 1
+ 11086 59
= 11102 11103
all 11104
spec 80 7258 1329
spec 11105 4074 11106
spec 11100 13 11107
subst 10833 10884 10836 11097 11108
subst 10833 10836 10824 10881 11109
* 10828 8
* 10831 18
= 11112 11098
refl 11111
law 11114
subst 11113 8 13 7519 11115
* 1 18
= 10825 11117
= 1254 1
* 307 7590
* 1242 7608
= 11121 1
+ 313 308
+ 1366 1362
= 11124 1
+ 7258 308
+ 7268 1362
= 11127 7270
spec 10924 301 10925
refl 11126
law 11130
subst 11128 308 4074 11129 11131
+ 1 1362
= 11124 11133
spec 10924 142 10925
refl 11123
law 11136
subst 11134 313 7258 11135 11137
subst 11125 11126 10828 11132 11138
* 1242 5530
+ 1366 1427
= 11140 11141
* 1246 8
+ 1469 1474
= 11143 11144
all 11145
spec 74 307 1329
spec 11146 142 11147
spec 11142 301 11148
subst 11122 11123 10828 11139 11149
= 1254 1427
spec 7153 142 7154
refl 343
law 11153
subst 11151 342 7590 11152 11154
subst 11119 11120 10828 11150 11155
refl 344
law 11157
subst 11118 343 10828 11156 11158
subst 10827 11111 10829 11116 11159
subst 10827 10829 10824 11110 11160
subst 10826 344 10824 11161 11158
+ 10818 10821
+ 10819 10820
+ 11163 11164
+ 10837 10841
+ 10840 10838
+ 11166 11167
= 11168 1
+ 10821 11164
+ 10818 11170
+ 10841 11167
+ 10837 11172
= 11173 10849
= 11172 1
+ 10821 10820
+ 10819 11176
+ 10841 10838
+ 10840 11178
= 11179 10851
+ 10841 1
+ 1 10841
= 11181 11182
spec 15 10821 1329
spec 11183 10820 11184
refl 11177
law 11186
subst 11180 11176 10822 11185 11187
+ 10841 10851
+ 10840 11181
= 11189 11190
* 127 10983
+ 11192 8
+ 11192 1
+ 5 11194
= 11193 11195
all 11196
spec 34 10821 1329
spec 11197 10819 11198
spec 11191 10820 11199
subst 11175 11177 10823 11188 11200
refl 11171
law 11202
subst 11174 11170 10823 11201 11203
+ 11166 1
+ 10837 11181
= 11205 11206
spec 10877 10821 10878
spec 11207 11164 11208
subst 11169 11171 10824 11204 11209
+ 11163 323
+ 11166 10815
= 11212 11205
= 10815 1
+ 10820 10819
+ 1 10838
= 10853 11216
spec 15 10820 1329
spec 11217 10819 11218
+ 10820 322
+ 10838 10814
= 11221 10853
= 10814 1
= 10814 64
= 1363 1
+ 4074 0
add0 4074
law 11227
+ 4074 309
+ 10830 312
+ 10830 1
= 11230 11231
spec 49 142 1329
refl 11229
law 11234
subst 11232 309 0 11233 11235
+ 1 312
= 1363 11237
refl 310
law 11239
subst 11238 308 4074 11129 11240
subst 11225 11229 11226 11236 11241
subst 11225 11226 4074 11228 11242
refl 322
law 11244
subst 11224 310 4074 11243 11245
subst 11223 10893 10819 10975 11246
refl 11220
law 11248
subst 11222 322 10819 11247 11249
+ 1 10814
= 10815 11251
= 1374 1
= 1374 2236
= 1367 1
+ 0 7258
spec 3 7258 1329
+ 0 313
+ 0 1366
= 11259 2
refl 11258
law 11261
subst 11260 313 7258 11135 11262
+ 1 1366
= 1367 11264
spec 49 301 1329
refl 314
law 11267
subst 11265 312 0 11266 11268
subst 11255 11258 11256 11263 11269
subst 11255 11256 7258 11257 11270
refl 321
law 11272
subst 11254 314 7258 11271 11273
subst 11253 11001 10820 11039 11274
refl 323
law 11276
subst 11252 321 10820 11275 11277
subst 11214 11220 11215 11250 11278
subst 11214 11215 11164 11219 11279
refl 11211
law 11281
subst 11213 323 11164 11280 11282
+ 1 10815
= 10816 11284
= 10813 1
+ 10821 10818
spec 11183 10818 11184
+ 10821 315
+ 10841 10812
= 11290 11181
= 10812 1
= 10812 64
refl 315
law 11294
subst 11293 314 7258 11271 11295
subst 11292 11000 10818 11076 11296
refl 11289
law 11298
subst 11291 315 10818 11297 11299
+ 1 10812
= 10813 11301
= 1364 1
= 1364 2236
refl 311
law 11305
subst 11304 310 4074 11243 11306
subst 11303 10894 10821 10936 11307
refl 316
law 11309
subst 11302 311 10821 11308 11310
subst 11286 11289 11287 11300 11311
subst 11286 11287 11163 11288 11312
refl 10811
law 11314
subst 11285 316 11163 11313 11315
subst 10817 11211 11165 11283 11316
subst 10817 11165 10824 11210 11317
subst 10817 10824 344 11162 11318
* 316 323
= 11320 0
* 306 320
= 11322 0
* 1361 1373
= 11324 0
* 10813 1
= 11326 0
+ 1361 10813
+ 1373 1
= 11328 11329
+ 10813 1
= 10809 11331
imp 11330 11332
imp 11327 11333
imp 11325 11334
* 1404 1415
= 11336 0
+ 1404 5
+ 1415 1
= 11338 11339
+ 1404 1415
= 11341 8
imp 11340 11342
imp 99 11343
imp 11337 11344
all 11345
+ 1409 1366
* 11347 17
= 11348 0
+ 11347 5
= 11350 25
+ 11347 17
= 11352 8
imp 11351 11353
imp 99 11354
imp 11349 11355
all 11356
all 11357
spec 284 306 1329
spec 11358 320 11359
spec 11346 316 11360
spec 11335 323 11361
= 853 0
+ 313 333
+ 1371 1384
* 11364 11365
= 11366 0
imp 11363 11367
imp 1356 11368
* 1422 1428
= 11370 0
imp 99 11371
imp 1403 11372
all 11373
= 1462 0
+ 1469 70
+ 69 1474
* 11376 11377
= 11378 0
imp 99 11379
imp 11375 11380
all 11381
all 11382
spec 295 297 1329
spec 11383 298 11384
spec 11374 127 11385
spec 11369 17 11386
mp 300 11387 1329
mp 275 11388 1329
mp 11323 11362 11389
* 310 314
= 11391 0
* 1363 1367
= 11393 0
* 1369 1376
= 11395 0
imp 1360 11396
imp 11394 11397
* 1406 1410
= 11399 0
* 1412 1418
= 11401 0
imp 99 11402
imp 11400 11403
all 11404
* 1454 17
= 11406 0
+ 1455 70
+ 69 1465
* 11408 11409
= 11410 0
imp 99 11411
imp 11407 11412
all 11413
all 11414
spec 295 310 1329
spec 11415 314 11416
spec 11405 5 11417
spec 11398 1 11418
* 307 0
= 11420 0
* 1242 0
= 11422 0
= 327 0
+ 1362 48
+ 1365 1427
* 11425 11426
= 11427 0
imp 11424 11428
imp 11423 11429
* 1246 0
= 11431 0
+ 1469 48
+ 5224 1474
* 11433 11434
= 11435 0
imp 99 11436
imp 11432 11437
all 11438
= 1302 0
+ 1518 70
+ 69 1523
* 11441 11442
= 11443 0
imp 99 11444
imp 11440 11445
all 11446
all 11447
spec 295 307 1329
spec 11448 0 11449
spec 11439 301 11450
spec 11430 142 11451
mul0 307
law 11453
mp 11421 11452 11454
mp 303 11455 1329
mp 11392 11419 11456
mp 99 11457 1329
mp 11321 11390 11458
mp 325 11459 1329
subst 10810 10811 344 11319 11460
+ 1894 6736
+ 6808 11462
+ 2096 11463
= 1 10809
+ 2096 6736
+ 6808 1894
+ 11466 11467
+ 6736 7258
+ 7018 4054
+ 11469 11470
= 11471 1
+ 6736 11467
+ 2096 11473
+ 7258 11470
+ 6736 11475
+ 6736 1
= 11476 11477
= 11475 1
+ 6736 1894
+ 6808 11480
+ 7258 4054
+ 7018 11482
= 11483 7197
+ 1 7258
= 7265 11485
spec 15 6736 1329
spec 11486 1894 11487
refl 11481
law 11489
subst 11484 11480 11462 11488 11490
+ 7258 7197
+ 7018 7265
= 11492 11493
spec 7273 6808 7274
spec 11494 1894 11495
subst 11479 11481 11463 11491 11496
refl 11474
law 11498
subst 11478 11473 11463 11497 11499
+ 11469 1
+ 6736 7265
= 11501 11502
+ 7258 5
+ 11504 1
+ 7258 8
= 11505 11506
all 11507
spec 23 2096 1329
spec 11508 6736 11509
spec 11503 11467 11510
subst 11472 11474 11464 11500 11511
+ 11466 320
+ 11469 1373
= 11514 11501
= 1373 1
+ 1894 6808
+ 4054 1
+ 1 4054
= 11518 11519
spec 15 1894 1329
spec 11520 6808 11521
+ 1894 319
+ 4054 1372
= 11524 11518
refl 11523
law 11526
subst 11525 319 6808 7058 11527
= 1373 7062
spec 6692 127 6693
refl 320
law 11531
subst 11529 318 1894 11530 11532
subst 11516 11523 11517 11528 11533
subst 11516 11517 11467 11522 11534
refl 11513
law 11536
subst 11515 320 11467 11535 11537
+ 1 1373
= 10809 11539
= 1361 1
+ 6736 2096
spec 11486 2096 11487
+ 6736 305
+ 7258 304
= 11545 7265
refl 11544
law 11547
subst 11546 305 2096 6694 11548
+ 1 304
= 1361 11550
refl 306
law 11552
subst 11551 304 6736 7312 11553
subst 11541 11544 11542 11549 11554
subst 11541 11542 11466 11543 11555
refl 10808
law 11557
subst 11540 306 11466 11556 11558
subst 10810 11513 11468 11538 11559
subst 10810 11468 11464 11512 11560
subst 11465 10808 11464 11561 11558
+ 298 297
* 11563 7621
+ 297 307
* 11565 7549
= 11566 1
+ 2096 1894
+ 6808 6736
+ 11568 11569
+ 6736 4054
+ 7018 7258
+ 11571 11572
= 11573 1
+ 1894 11569
+ 2096 11575
+ 4054 11572
+ 6736 11577
= 11578 11477
+ 4054 7197
+ 7018 11518
= 11580 11581
+ 4074 8
+ 4074 1
+ 5 11584
= 11583 11585
all 11586
spec 34 1894 1329
spec 11587 6808 11588
spec 11582 6736 11589
refl 11576
law 11591
subst 11579 11575 11463 11590 11592
+ 11571 1
+ 6736 11518
= 11594 11595
spec 11508 1894 11509
spec 11596 11569 11597
subst 11574 11576 11464 11593 11598
* 298 7621
* 297 7621
+ 11600 11601
* 297 7549
* 307 7549
+ 11603 11604
= 11605 1
+ 11568 11601
+ 11571 11604
= 11608 11594
= 11604 1
+ 319 304
+ 1372 313
= 11612 1
+ 6808 304
+ 7018 313
= 11615 7197
refl 11614
law 11617
subst 11616 304 6736 7312 11618
= 11612 7360
refl 11611
law 11621
subst 11620 319 6808 7058 11622
subst 11613 11614 11569 11619 11623
* 307 128
+ 1372 1384
= 11625 11626
spec 7075 17 7076
spec 11627 127 11628
subst 11610 11611 11569 11624 11629
refl 11607
law 11631
subst 11609 11601 11569 11630 11632
+ 1 11604
= 11605 11634
= 11603 1
+ 305 318
+ 304 1371
= 11638 1
+ 2096 318
+ 6736 1371
= 11641 11477
refl 11640
law 11643
subst 11642 318 1894 11530 11644
+ 1 1371
= 11638 11646
refl 11637
law 11648
subst 11647 305 2096 6694 11649
subst 11639 11640 11568 11645 11650
* 297 128
+ 304 333
= 11652 11653
all 7071
spec 74 298 1329
spec 11655 17 11656
spec 11654 127 11657
subst 11636 11637 11568 11651 11658
refl 11602
law 11660
subst 11635 11600 11568 11659 11661
subst 11606 11607 11570 11633 11662
* 11565 1
+ 333 1384
= 11664 11665
+ 307 5
* 11667 1
+ 1384 59
= 11668 11669
all 11670
spec 80 298 1329
spec 11671 297 11672
spec 11666 7621 11673
subst 11567 11602 11570 11663 11674
subst 11567 11570 11464 11599 11675
* 11563 277
* 11565 1251
= 11678 11664
refl 11677
law 11680
subst 11679 277 7621 7631 11681
* 1 1251
= 1252 11683
+ 1 307
= 7337 11685
spec 15 297 1329
spec 11686 298 11687
refl 341
law 11689
subst 11684 340 11563 11688 11690
subst 10807 11677 11564 11682 11691
subst 10807 11564 11464 11676 11692
subst 10807 11464 10808 11562 11693
subst 10807 10808 344 11461 11694
mp 345 1329 11695
* 1250 18
= 11697 1
+ 328 334
+ 1379 326
+ 319 1426
+ 11700 11701
= 11702 1
+ 330 337
+ 1382 1386
= 11705 1
+ 1851 1834
+ 1109 11707
+ 1114 11708
= 1 1258
= 1258 1
* 7590 7621
* 7608 7549
= 11713 1
+ 1114 1851
+ 1109 1834
+ 11715 11716
+ 1834 2039
+ 1894 1841
+ 11718 11719
= 11720 1
+ 1851 11716
+ 1114 11722
+ 2039 11719
+ 1834 11724
+ 1834 1
= 11725 11726
+ 1894 1
+ 2039 11728
+ 2039 1
+ 1894 11730
= 11729 11731
+ 2049 8
+ 2049 1
+ 5 11734
= 11733 11735
all 11736
spec 34 1851 1329
spec 11737 1109 11738
spec 11732 1834 11739
refl 11723
law 11741
subst 11727 11722 11708 11740 11742
+ 11718 1
+ 1834 11730
= 11744 11745
+ 1841 5
+ 11747 1
+ 1841 8
= 11748 11749
all 11750
spec 23 1114 1329
spec 11751 1851 11752
spec 11746 11716 11753
subst 11721 11723 11709 11743 11754
* 142 7621
* 301 7621
+ 11756 11757
* 301 7549
* 298 7549
+ 11759 11760
= 11761 1
+ 11715 11757
+ 11718 11760
= 11764 11744
= 11760 1
+ 336 329
+ 318 1381
= 11768 1
+ 1109 329
+ 1894 1381
= 11771 11728
refl 11770
law 11773
subst 11772 329 1834 1943 11774
+ 1 1381
= 11768 11776
refl 11767
law 11778
subst 11777 336 1109 1916 11779
subst 11769 11770 11716 11775 11780
spec 7849 127 7855
subst 11766 11767 11716 11781 11782
refl 11763
law 11784
subst 11765 11757 11716 11783 11785
+ 1 11760
= 11761 11787
= 11759 1
+ 161 335
+ 329 302
= 11791 1
+ 1114 335
+ 1834 302
= 11794 11726
refl 11793
law 11796
subst 11795 335 1851 2163 11797
+ 1 302
= 11791 11799
refl 11790
law 11801
subst 11800 161 1114 2269 11802
subst 11792 11793 11715 11798 11803
* 301 128
+ 329 820
= 11805 11806
* 298 8
+ 332 327
= 11808 11809
all 11810
spec 74 142 1329
spec 11811 17 11812
spec 11807 127 11813
subst 11789 11790 11715 11804 11814
refl 11758
law 11816
subst 11788 11756 11715 11815 11817
subst 11762 11763 11717 11786 11818
* 7608 1
+ 820 327
= 11820 11821
+ 298 5
* 11823 1
+ 327 59
= 11824 11825
all 11826
spec 80 142 1329
spec 11827 301 11828
spec 11822 7621 11829
subst 11714 11758 11717 11819 11830
subst 11714 11717 11709 11755 11831
* 7590 277
* 7608 1251
= 11834 11820
refl 11833
law 11836
subst 11835 277 7621 7631 11837
= 1258 11683
refl 347
law 11840
subst 11839 342 7590 11152 11841
subst 11711 11833 11712 11838 11842
subst 11711 11712 11709 11832 11843
subst 11710 347 11709 11844 11841
+ 1114 1834
+ 1109 1851
+ 11846 11847
+ 1834 1841
+ 1894 2039
+ 11849 11850
= 11851 1
+ 1834 11847
+ 1114 11853
+ 1841 11850
+ 1834 11855
= 11856 11726
= 11855 1
+ 1834 1851
+ 1109 11859
+ 1841 2039
+ 1894 11861
= 11862 11728
+ 1841 1
+ 1 1841
= 11864 11865
spec 15 1834 1329
spec 11866 1851 11867
refl 11860
law 11869
subst 11863 11859 11707 11868 11870
+ 1841 11728
+ 1894 11864
= 11872 11873
+ 4163 8
+ 4163 1
+ 5 11876
= 11875 11877
all 11878
spec 34 1834 1329
spec 11879 1109 11880
spec 11874 1851 11881
subst 11858 11860 11708 11871 11882
refl 11854
law 11884
subst 11857 11853 11708 11883 11885
+ 11849 1
+ 1834 11864
= 11887 11888
spec 11751 1834 11752
spec 11889 11847 11890
subst 11852 11854 11709 11886 11891
+ 11846 337
+ 11849 1386
= 11894 11887
= 1386 1
+ 1851 1109
+ 1 2039
= 11730 11898
spec 15 1851 1329
spec 11899 1109 11900
+ 1851 336
+ 2039 318
= 11903 11730
refl 11902
law 11905
subst 11904 336 1109 1916 11906
+ 1 318
= 1386 11908
refl 337
law 11910
subst 11909 335 1851 2163 11911
subst 11896 11902 11897 11907 11912
subst 11896 11897 11847 11901 11913
refl 11893
law 11915
subst 11895 337 11847 11914 11916
+ 1 1386
= 11705 11918
= 1382 1
+ 1834 1114
spec 11866 1114 11867
+ 1834 161
+ 1841 329
= 11924 11864
refl 11923
law 11926
subst 11925 161 1114 2269 11927
+ 1 329
= 1382 11929
refl 330
law 11931
subst 11930 329 1834 1943 11932
subst 11920 11923 11921 11928 11933
subst 11920 11921 11846 11922 11934
refl 11704
law 11936
subst 11919 330 11846 11935 11937
subst 11706 11893 11848 11917 11938
subst 11706 11848 11709 11892 11939
subst 11706 11709 347 11845 11940
* 330 337
= 11942 0
* 328 334
= 11944 0
* 11700 11701
= 11946 0
* 1382 1
= 11948 0
+ 11700 1382
+ 11701 1
= 11950 11951
+ 1382 1
= 11702 11953
imp 11952 11954
imp 11949 11955
imp 11947 11956
* 1521 1525
= 11958 0
+ 1521 5
+ 1525 1
= 11960 11961
+ 1521 1525
= 11963 8
imp 11962 11964
imp 99 11965
imp 11959 11966
all 11967
+ 1550 1520
* 11969 17
= 11970 0
+ 11969 5
= 11972 25
+ 11969 17
= 11974 8
imp 11973 11975
imp 99 11976
imp 11971 11977
all 11978
all 11979
spec 284 328 1329
spec 11980 334 11981
spec 11968 330 11982
spec 11957 337 11983
* 1380 1385
= 11985 0
imp 1360 11986
imp 1356 11987
spec 11374 5 11385
spec 11988 1 11989
mp 300 11990 1329
mp 99 11991 1329
mp 11945 11984 11992
+ 1381 820
+ 302 327
* 11994 11995
= 11996 0
imp 11363 11997
imp 1358 11998
imp 99 11945
imp 300 12000
all 12001
= 1379 0
+ 1426 70
+ 69 1384
* 12004 12005
= 12006 0
imp 99 12007
imp 12003 12008
all 12009
all 12010
spec 295 301 1329
spec 12011 142 12012
spec 12002 127 12013
spec 11999 17 12014
mp 303 12015 1329
mp 275 12016 1329
mp 11943 11993 12017
mp 339 12018 1329
subst 11703 11704 347 11941 12019
+ 6806 6699
+ 6691 12021
+ 1901 12022
= 1 11702
+ 1901 6699
+ 6691 6806
+ 12025 12026
+ 6699 7142
+ 7017 6808
+ 12028 12029
= 12030 1
+ 6699 12026
+ 1901 12032
+ 7142 12029
+ 6699 12034
+ 6699 1
= 12035 12036
= 12034 1
+ 6699 6806
+ 6691 12039
+ 7142 6808
+ 7017 12041
= 12042 7026
+ 1 7142
= 7150 12044
spec 15 6699 1329
spec 12045 6806 12046
refl 12040
law 12048
subst 12043 12039 12021 12047 12049
+ 7142 7026
+ 7017 7150
= 12051 12052
+ 7162 1
+ 5 12054
= 7165 12055
all 12056
spec 34 6699 1329
spec 12057 6691 12058
spec 12053 6806 12059
subst 12038 12040 12022 12050 12060
refl 12033
law 12062
subst 12037 12032 12022 12061 12063
+ 12028 1
+ 6699 7150
= 12065 12066
+ 7142 5
+ 12068 1
+ 7142 8
= 12069 12070
all 12071
spec 23 1901 1329
spec 12072 6699 12073
spec 12067 12026 12074
subst 12031 12033 12023 12064 12075
+ 12025 334
+ 12028 11701
= 12078 12065
= 11701 1
+ 6806 6691
+ 6808 1
+ 1 6808
= 12082 12083
spec 15 6806 1329
spec 12084 6691 12085
+ 6806 333
+ 6808 1426
= 12088 12082
refl 12087
law 12090
subst 12089 333 6691 7064 12091
+ 1 1426
= 11701 12093
refl 334
law 12095
subst 12094 332 6806 6827 12096
subst 12080 12087 12081 12092 12097
subst 12080 12081 12026 12086 12098
refl 12077
law 12100
subst 12079 334 12026 12099 12101
+ 1 11701
= 11702 12103
= 11700 1
+ 6699 1901
spec 12045 1901 12046
+ 6699 327
+ 7142 326
= 12109 7150
refl 12108
law 12111
subst 12110 327 1901 6708 12112
+ 1 326
= 11700 12114
refl 328
law 12116
subst 12115 326 6699 7182 12117
subst 12105 12108 12106 12113 12118
subst 12105 12106 12025 12107 12119
refl 11699
law 12121
subst 12104 328 12025 12120 12122
subst 11703 12077 12027 12102 12123
subst 11703 12027 12023 12076 12124
subst 12024 11699 12023 12125 12122
* 11563 13
* 11565 7497
= 12128 1
+ 1901 6806
+ 6691 6699
+ 12130 12131
+ 6699 6808
+ 7017 7142
+ 12133 12134
= 12135 1
+ 6806 12131
+ 1901 12137
+ 6808 12134
+ 6699 12139
= 12140 12036
+ 6808 7026
+ 7017 12082
= 12142 12143
+ 7018 8
+ 5 7197
= 12145 12146
all 12147
spec 34 6806 1329
spec 12148 6691 12149
spec 12144 6699 12150
refl 12138
law 12152
subst 12141 12137 12022 12151 12153
+ 12133 1
+ 6699 12082
= 12155 12156
spec 12072 6806 12073
spec 12157 12131 12158
subst 12136 12138 12023 12154 12159
* 298 13
* 297 13
+ 12161 12162
* 297 7497
* 307 7497
+ 12164 12165
= 12166 1
+ 12130 12162
+ 12133 12165
= 12169 12155
= 12165 1
+ 333 326
+ 1426 1379
= 12173 1
+ 6691 326
+ 7017 1379
= 12176 7026
refl 12175
law 12178
subst 12177 326 6699 7182 12179
= 12173 7234
refl 12172
law 12182
subst 12181 333 6691 7064 12183
subst 12174 12175 12131 12180 12184
spec 7071 5 7077
subst 12171 12172 12131 12185 12186
refl 12168
law 12188
subst 12170 12162 12131 12187 12189
+ 1 12165
= 12166 12191
= 12164 1
+ 327 332
+ 326 319
= 12195 1
+ 1901 332
+ 6699 319
= 12198 12036
refl 12197
law 12200
subst 12199 332 6806 6827 12201
= 12195 7826
refl 12194
law 12204
subst 12203 327 1901 6708 12205
subst 12196 12197 12130 12202 12206
spec 11655 1 11656
spec 7852 5 12208
subst 12193 12194 12130 12207 12209
refl 12163
law 12211
subst 12192 12161 12130 12210 12212
subst 12167 12168 12132 12190 12213
spec 11666 13 11673
subst 12129 12163 12132 12214 12215
subst 12129 12132 12023 12160 12216
* 11563 8
* 11565 18
= 12219 11664
refl 12218
law 12221
subst 12220 8 13 7519 12222
= 11697 11117
refl 346
law 12225
subst 12224 340 11563 11688 12226
subst 11698 12218 12127 12223 12227
subst 11698 12127 12023 12217 12228
subst 11698 12023 11699 12126 12229
subst 11698 11699 347 12020 12230
mp 348 11696 12231
intro 12232
intro 12233
intro 12234
intro 12235
intro 12236
intro 12237
intro 12238
gen 12239
gen 12240
gen 12241
gen 12242
gen 12243
gen 12244
gen 12245
gen 12246
gen 12247
mp 366 10806 12248
intro 12249
+ 161 163
+ 274 851
* 12251 12252
= 12253 1
+ 478 1186
* 274 12255
+ 1762 579
* 59 12257
+ 12256 12258
+ 579 478
* 1 12260
+ 1768 1762
* 69 12262
+ 12261 12263
= 12264 0
* 0 12260
* 1 12262
+ 12266 12267
= 12268 0
subst 9084 59 0 1329 9089
* 0 12262
+ 12266 12271
= 12272 1
* 0 12257
+ 0 12274
+ 0 12271
= 12276 2
= 12271 1
+ 579 1762
* 0 12279
spec 49 12279 1329
= 12271 48
+ 1 1768
= 9169 12283
spec 15 1762 1329
spec 12284 579 12285
refl 12274
law 12287
subst 12282 12257 12279 12286 12288
subst 12278 12280 0 12281 12289
refl 12275
law 12291
subst 12277 12274 0 12290 12292
+ 1 12271
= 12272 12294
* 0 12255
= 12266 1
+ 1186 478
* 0 12298
spec 49 12298 1329
= 12266 48
spec 2993 1186 2994
refl 12296
law 12303
subst 12301 12255 12298 12302 12304
subst 12297 12299 0 12300 12305
+ 12296 12274
refl 12307
law 12308
subst 12295 12296 0 12306 12309
subst 12273 12275 2863 12293 12310
subst 12273 2863 0 2865 12311
subst 12269 0 59 12270 12312
subst 12265 0 274 2846 12313
* 1 3508
* 1 2681
* 5 1762
* 1 12317
* 5 1119
* 5 12319
+ 12318 12320
+ 12316 12321
+ 12315 12322
* 335 12260
+ 12324 12263
= 1 12325
= 12325 1
+ 12315 12320
+ 12316 12318
+ 12328 12329
* 5 4364
* 17 2373
+ 12331 12332
* 17 1762
* 5 12334
* 5 2255
+ 12335 12336
+ 12333 12337
= 12338 1
+ 12320 12329
+ 12315 12340
+ 12332 12337
+ 12331 12342
+ 12331 1
= 12343 12344
= 12342 1
+ 12320 12318
+ 12316 12347
+ 12332 12336
+ 12335 12349
+ 12335 1
= 12350 12351
+ 12332 1
+ 1 12332
= 12353 12354
spec 15 12320 1329
spec 12355 12318 12356
refl 12348
law 12358
subst 12352 12347 12321 12357 12359
+ 12332 12351
+ 12335 12353
= 12361 12362
* 127 2040
+ 12364 8
+ 12364 1
+ 5 12366
= 12365 12367
all 12368
spec 34 12320 1329
spec 12369 12316 12370
spec 12363 12318 12371
subst 12346 12348 12322 12360 12372
refl 12341
law 12374
subst 12345 12340 12322 12373 12375
+ 12333 1
+ 12331 12353
= 12377 12378
* 17 2039
* 17 12380
+ 12381 5
+ 12382 1
+ 12381 8
= 12383 12384
all 12385
spec 23 12315 1329
spec 12386 12320 12387
spec 12379 12329 12388
subst 12339 12341 12323 12376 12389
+ 12328 12258
+ 12333 12263
= 12392 12377
= 12263 1
* 64 12279
+ 1762 1768
* 2692 12396
= 12397 1
* 64 579
* 64 1762
+ 12399 12400
* 2692 1762
* 2692 1768
+ 12402 12403
= 12404 1
+ 12316 12400
+ 12335 12403
= 12407 12351
* 2692 1
* 5 70
= 12409 12410
spec 85 5 2595
spec 12411 1762 12412
refl 12406
law 12414
subst 12408 12400 12318 12413 12415
+ 1 12403
= 12404 12417
spec 12411 579 12412
refl 12401
law 12420
subst 12418 12399 12316 12419 12421
subst 12405 12406 12329 12416 12422
* 2692 9122
+ 12402 12409
= 12424 12425
* 1119 8
* 1119 5
+ 12428 2703
= 12427 12429
all 12430
spec 74 64 1329
spec 12431 579 12432
spec 12426 1762 12433
subst 12398 12401 12329 12423 12434
* 64 12257
* 2692 12262
= 12437 12409
refl 12436
law 12439
subst 12438 12257 12279 12286 12440
= 12263 12267
refl 12258
law 12443
subst 12442 59 64 9087 12444
subst 12394 12436 12395 12441 12445
subst 12394 12395 12329 12435 12446
refl 12391
law 12448
subst 12393 12258 12329 12447 12449
+ 1 12263
= 12325 12451
= 12324 1
* 1119 12298
+ 478 579
* 1851 12455
= 12456 1
* 1119 1186
* 1119 478
+ 12458 12459
* 1851 478
* 1851 579
+ 12461 12462
= 12463 1
+ 12315 12459
+ 12331 12462
= 12466 12344
= 12462 1
* 17 3413
* 17 1114
* 127 12470
= 12471 1
* 17 2053
* 5 12473
* 17 2375
= 12475 70
= 2375 1
* 2692 127
spec 2705 127 2706
* 69 127
= 2379 1866
refl 12480
law 12482
subst 12481 69 2692 2713 12483
= 1 2379
spec 2719 127 2720
subst 12485 12480 12473 12486 12483
subst 12477 12480 12478 12484 12487
subst 12477 12478 12319 12479 12488
refl 12474
law 12490
subst 12476 12473 12319 12489 12491
* 2692 2053
spec 2705 2053 2706
* 69 2053
* 274 1114
* 1 1114
= 12496 12497
refl 12495
law 12499
subst 12498 69 2692 2713 12500
= 1 12496
spec 2719 2053 2720
subst 12502 12495 12469 12503 12500
subst 12472 12495 12493 12501 12504
subst 12472 12493 12474 12494 12505
subst 12472 12474 12320 12492 12506
* 17 2881
* 127 1763
= 12509 287
= 1763 1
* 17 161
= 12512 70
refl 2998
law 12514
subst 12513 163 2053 2069 12515
* 2053 5
spec 2057 5 2063
* 161 17
= 12519 2236
refl 3011
law 12521
subst 12520 163 2053 2069 12522
= 1 12519
spec 2075 5 2076
subst 12524 3011 2881 12525 12522
subst 12511 3011 12517 12523 12526
subst 12511 12517 2998 12518 12527
subst 12511 2998 3413 12516 12528
refl 12508
law 12530
subst 12510 2881 3413 12529 12531
spec 1854 478 1860
subst 12468 12508 12469 12532 12533
subst 12468 12469 12320 12507 12534
refl 12465
law 12536
subst 12467 12459 12320 12535 12537
+ 1 12462
= 12463 12539
= 12461 1
* 17 2580
* 5 2043
* 127 12543
= 12544 1
* 1 4464
* 5 4369
= 12547 59
refl 12546
law 12549
subst 12548 4464 3508 4477 12550
* 2236 1937
spec 3007 1937 3008
* 70 1937
* 163 2043
* 1 2043
= 12555 12556
refl 12554
law 12558
subst 12557 70 2236 3000 12559
= 1 12555
spec 2060 1937 3017
subst 12561 12554 12542 12562 12559
subst 12545 12554 12552 12560 12563
subst 12545 12552 12546 12553 12564
subst 12545 12546 12315 12551 12565
* 17 1207
* 127 2581
= 12568 287
refl 12567
law 12570
subst 12569 1207 2580 2610 12571
spec 1854 1186 1860
subst 12541 12567 12542 12572 12573
subst 12541 12542 12315 12566 12574
refl 12460
law 12576
subst 12540 12458 12315 12575 12577
subst 12464 12465 12328 12538 12578
* 1851 487
+ 12461 1852
= 12580 12581
* 2039 8
* 2039 5
+ 12584 2155
= 12583 12585
all 12586
spec 74 1119 1329
spec 12587 1186 12588
spec 12582 478 12589
subst 12457 12460 12328 12579 12590
* 1119 12255
* 1851 12260
= 12593 1852
refl 12592
law 12595
subst 12594 12255 12298 12302 12596
= 12324 12261
refl 12256
law 12599
subst 12598 274 1119 1869 12600
subst 12453 12592 12454 12597 12601
subst 12453 12454 12328 12591 12602
refl 12259
law 12604
subst 12452 12256 12328 12603 12605
subst 12327 12391 12330 12450 12606
subst 12327 12330 12323 12390 12607
subst 12326 12259 12323 12608 12605
+ 2236 2053
+ 1937 2692
* 12610 12611
+ 2053 1114
+ 2043 1119
* 12613 12614
= 12615 1
+ 12315 12316
+ 12617 12321
+ 12331 12335
+ 12619 1
+ 12331 12351
= 12620 12621
spec 12386 12316 12387
spec 12622 12321 12623
* 2236 12611
* 2053 12611
+ 12625 12626
* 2053 12614
* 1114 12614
+ 12628 12629
= 12630 1
+ 12617 12626
+ 12619 12629
= 12633 12620
= 12629 1
* 2053 1937
* 2053 2692
+ 12636 12637
* 1114 2043
* 1114 1119
+ 12639 12640
= 12641 1
+ 12318 12637
+ 12336 12640
+ 12336 1
= 12644 12645
= 12640 1
* 127 2692
* 5 12648
* 17 2395
= 12650 70
= 2395 1
* 5 274
= 2398 70
refl 12653
law 12655
subst 12654 274 1119 1869 12656
* 2053 17
spec 2057 17 2063
* 163 17
= 2406 1937
refl 12660
law 12662
subst 12661 163 2053 2069 12663
= 1 2406
spec 2075 17 2076
subst 12665 12660 12648 12666 12663
subst 12652 12660 12658 12664 12667
subst 12652 12658 12653 12659 12668
subst 12652 12653 12319 12657 12669
refl 12649
law 12671
subst 12651 12648 12319 12670 12672
spec 2057 2692 2063
subst 12647 12649 12320 12673 12674
refl 12643
law 12676
subst 12646 12637 12320 12675 12677
+ 1 12640
= 12641 12679
= 12639 1
* 1 1762
* 5 12682
* 17 2428
= 12684 1
* 59 1762
* 69 1768
* 1 1768
= 12687 12688
refl 12686
law 12690
subst 12689 59 64 9087 12691
= 1 12687
spec 2061 1 2062
spec 84 1762 12694
subst 12693 12686 12683 12695 12691
subst 12685 12686 12400 12692 12696
subst 12685 12400 12318 12413 12697
* 127 1937
* 5 12699
* 17 2430
= 12701 70
= 2430 1
* 1937 127
spec 2594 127 2596
* 287 127
= 2435 1866
refl 12706
law 12708
subst 12707 287 1937 2587 12709
= 1 2435
spec 1857 127 2605
subst 12711 12706 12699 12712 12709
subst 12703 12706 12704 12710 12713
subst 12703 12704 12682 12705 12714
refl 12700
law 12716
subst 12702 12699 12682 12715 12717
spec 2057 1937 2063
subst 12681 12700 12683 12718 12719
subst 12681 12683 12318 12698 12720
refl 12638
law 12722
subst 12680 12636 12318 12721 12723
subst 12642 12643 12321 12678 12724
+ 2043 1
* 1114 12726
+ 12639 2055
= 12727 12728
* 1834 8
+ 2208 2261
= 12730 12731
all 12732
spec 74 2053 1329
spec 12733 1937 12734
spec 12729 2692 12735
subst 12635 12638 12321 12725 12736
refl 12632
law 12738
subst 12634 12626 12321 12737 12739
+ 1 12629
= 12630 12741
= 12628 1
* 2236 2692
+ 12552 12744
* 2053 2043
* 2053 1119
+ 12746 12747
= 12748 1
+ 12315 12744
+ 12331 12747
= 12751 12344
= 12747 1
* 1 2696
* 5 2698
= 12755 59
refl 12754
law 12757
subst 12756 2696 2681 2724 12758
spec 3007 2692 3008
subst 12753 12754 12316 12759 12760
refl 12750
law 12762
subst 12752 12744 12316 12761 12763
+ 1 12747
= 12748 12765
= 12746 1
subst 12767 12546 12315 12551 12553
refl 12745
law 12769
subst 12766 12552 12315 12768 12770
subst 12749 12750 12617 12764 12771
* 2053 12726
+ 12746 3005
= 12773 12774
* 1114 8
* 1114 5
+ 12777 2055
= 12776 12778
all 12779
spec 74 2236 1329
spec 12780 1937 12781
spec 12775 2692 12782
subst 12743 12745 12617 12772 12783
refl 12627
law 12785
subst 12742 12625 12617 12784 12786
subst 12631 12632 12618 12740 12787
* 12613 1
+ 3005 2055
= 12789 12790
+ 1114 5
* 12792 1
+ 2055 59
= 12793 12794
all 12795
spec 80 2236 1329
spec 12796 2053 12797
spec 12791 12611 12798
subst 12616 12627 12618 12788 12799
subst 12616 12618 12323 12624 12800
* 12610 288
* 12613 12252
= 12803 12789
= 12252 1
+ 2692 1937
+ 1119 1
+ 1 1119
= 12807 12808
spec 15 2692 1329
spec 12809 1937 12810
+ 2692 287
+ 1119 851
= 12813 12807
refl 12812
law 12815
subst 12814 287 1937 2587 12816
+ 1 851
= 12252 12818
refl 288
law 12820
subst 12819 69 2692 2713 12821
subst 12805 12812 12806 12817 12822
subst 12805 12806 12611 12811 12823
refl 12802
law 12825
subst 12804 288 12611 12824 12826
* 1 12252
= 12253 12828
= 12251 1
+ 2053 2236
spec 9745 2236 9746
+ 2053 70
+ 1114 163
= 12834 9743
refl 12833
law 12836
subst 12835 70 2236 3000 12837
+ 1 163
= 12251 12839
refl 286
law 12841
subst 12840 163 2053 2069 12842
subst 12830 12833 12831 12838 12843
subst 12830 12831 12610 12832 12844
refl 289
law 12846
subst 12829 286 12610 12845 12847
subst 12254 12802 12612 12827 12848
subst 12254 12612 12323 12801 12849
subst 12254 12323 12259 12609 12850
subst 12254 12259 0 12314 12851
intro 12852
intro 12853
gen 12854
gen 12855
gen 12856
gen 12857
mp 296 12250 12858
intro 12859
imp 2562 724
= 150 2863
= 143 18
= 9918 25
= 150 0
imp 1023 264
imp 12866 89
= 8639 10771
= 2863 8639
refl 2863
law 12870
subst 12869 0 5 3303 12871
subst 12868 0 127 2635 12872
intro 12873
mp 263 1329 1329
intro 12875
intro 12876
mp 12866 1329 12877
intro 12878
dne 12879
mp 263 12874 12880
intro 12881
mp 1023 1329 1329
intro 12883
intro 12884
mp 12866 1329 12885
intro 12886
dne 12887
mp 1023 12882 12888
intro 12889
imp 7562 1773
spec 272 127 1329
spec 12891 5 12892
mp 12865 12893 1329
mp 12867 12890 12894
intro 12895
= 148 1
subst 12897 2863 0 2865 1329
mp 12865 12896 12898
subst 12864 0 1 3061 12899
subst 12863 0 17 2780 12900
intro 12901
= 148 2
= 148 13
subst 12904 17 0 1329 1329
subst 12903 1 0 1329 12905
mp 12862 12902 12906
intro 12907
mp 264 1329 1329
mp 206 12908 12909
mp 278 1329 12910
intro 12911
= 5022 2
= 9918 13
= 9918 1
refl 2
law 12916
subst 12915 2 2 12917 1329
refl 5022
law 12919
subst 12915 5022 2 12918 12920
subst 12914 0 5 3303 12921
subst 12863 0 17 2780 12922
intro 12923
= 143 7557
subst 12925 5 0 1329 12905
mp 12913 12924 12926
mp 278 1329 12927
intro 12928
mp 264 12912 12929
intro 12930
dne 12931
intro 12932
imp 1082 206
imp 1360 12934
spec 267 5 1329
spec 12935 1 12936
mp 99 12937 1329
mp 265 12933 12938
intro 12939
mp 2562 1329 1329
mp 724 12940 12941
mp 278 1329 12942
intro 12943
= 7557 10771
= 7081 18
= 7607 25
= 7607 1
= 5022 1
+ 0 17
= 12950 1
= 1 10771
refl 6599
law 12953
subst 12952 6599 5 6601 12954
spec 3 5 1329
subst 12951 5 6599 12955 12956
= 1 12950
refl 7557
law 12959
subst 12958 7557 10771 1329 12960
subst 12949 7557 6599 12957 12961
= 1 5022
add0 17
law 12964
refl 10771
law 12966
subst 12963 10771 17 12965 12967
spec 3 17 1329
subst 12948 17 10771 12968 12969
subst 12948 10771 6599 12962 12970
subst 12947 0 1 3061 12971
subst 12946 0 127 2635 12972
intro 12973
= 12950 128
= 42 150
subst 12976 127 0 1329 1329
subst 12975 1 0 1329 12977
mp 12945 12974 12978
intro 12979
mp 206 12980 12909
mp 278 1329 12981
intro 12982
= 2863 25
= 7607 13
= 2 7557
= 2863 2
subst 12987 0 1 3061 12871
subst 12986 0 17 2780 12988
intro 12989
intro 3830
mp 2498 1329 12991
intro 12992
dne 12993
mp 206 12990 12994
intro 12995
mp 724 1329 1329
intro 12997
intro 12998
mp 2498 1329 12999
intro 13000
dne 13001
mp 724 12996 13002
intro 13003
imp 1023 207
imp 13005 89
imp 7544 13006
spec 272 17 1329
spec 13007 1 13008
mp 4545 13009 1329
mp 2499 13004 13010
intro 13011
= 1 2863
subst 13013 2863 0 2865 12871
subst 2792 2863 25 1329 13014
subst 206 0 25 13015 2822
mp 4545 13012 13016
subst 12985 0 5 3303 13017
subst 12946 0 127 2635 13018
intro 13019
= 2 150
subst 13021 5 0 1329 12977
mp 12984 13020 13022
mp 278 1329 13023
intro 13024
mp 264 12983 13025
intro 13026
dne 13027
intro 13028
mp 265 13029 12938
mp 278 1329 13030
intro 13031
mp 2562 12944 13032
intro 13033
dne 13034
intro 13035
imp 4254 206
imp 11363 13037
spec 267 127 1329
spec 13038 17 13039
mp 275 13040 1329
mp 12861 13036 13041
intro 13042
intro 13043
intro 13044
gen 13045
gen 13046
gen 13047
gen 13048
mp 285 12860 13049
intro 13050
imp 7798 986
imp 136 13052
spec 229 5 1329
spec 13053 0 13054
+ 10771 1
= 13056 0
imp 13057 89
all 13058
imp 13059 89
= 25 10771
imp 13061 89
all 13062
imp 13063 89
= 128 5022
imp 13065 89
all 13066
imp 13067 89
+ 5022 1
= 13069 5
imp 13070 89
all 13071
imp 13072 89
imp 13073 136
imp 13068 13074
spec 10619 6599 10620
spec 13075 0 13076
= 5 6599
spec 10376 6599 10377
mp 13078 13079 12955
mp 13064 13077 13080
= 19 0
imp 13082 89
all 13083
imp 13084 89
= 13056 18
imp 13086 89
all 13087
imp 13088 89
= 13069 277
imp 13090 89
all 13091
imp 13092 89
+ 277 1
= 13094 5
imp 13095 89
all 13096
imp 13097 89
imp 13098 13073
imp 13093 13099
+ 9918 1
= 13101 17
imp 13102 89
all 13103
imp 13104 89
= 13101 5
imp 13106 89
all 13107
imp 13108 89
imp 123 13109
imp 13105 13110
all 13111
spec 140 6599 1329
spec 13112 8 13113
spec 13100 0 13114
= 13069 150
imp 13116 89
all 13117
imp 13118 89
imp 112 13119
imp 4509 13120
= 149 7429
imp 13122 89
all 13123
imp 13124 89
imp 123 13125
imp 9283 13126
all 13127
+ 301 17
+ 13129 1
= 13130 150
imp 13131 89
all 13132
imp 13133 89
imp 123 13134
imp 5534 13135
all 13136
all 13137
spec 159 5 1329
spec 13138 5 13139
spec 13128 0 13140
spec 13121 1 13141
mp 3231 13142 3317
mp 112 13143 2903
mp 13089 13115 13144
= 18 1
imp 13146 13098
spec 125 8 1329
spec 13147 0 13148
mp 231 13149 1329
mp 13085 13145 13150
mp 13060 13081 13151
mp 4548 13055 13152
mp 3295 13153 3297
mp 263 1329 13154
+ 7557 1
= 13156 0
imp 13157 89
all 13158
imp 13159 89
= 8 7557
imp 13161 89
all 13162
imp 13163 89
= 25 12950
imp 13165 89
all 13166
imp 13167 89
+ 12950 1
= 13169 5
imp 13170 89
all 13171
imp 13172 89
imp 13173 123
imp 13168 13174
spec 140 1 1329
spec 139 2 13176
spec 13175 0 13177
= 1 2
spec 125 1 1329
spec 124 2 13180
= 1 7557
subst 13182 2 1 5222 12917
mp 13179 13181 13183
mp 13164 13178 13184
= 13156 18
imp 13186 89
all 13187
imp 13188 89
= 13169 277
imp 13190 89
all 13191
imp 13192 89
imp 13098 13173
imp 13193 13194
+ 7607 1
= 13196 17
imp 13197 89
all 13198
imp 13199 89
= 13196 5
imp 13201 89
all 13202
imp 13203 89
imp 123 13204
imp 13200 13205
all 13206
spec 140 2 1329
spec 13207 8 13208
spec 13195 0 13209
= 13169 150
imp 13211 89
all 13212
imp 13213 89
imp 123 13214
imp 2833 13215
= 13169 7429
imp 13217 89
all 13218
imp 13219 89
imp 123 13220
imp 2814 13221
all 13222
all 13216
all 13224
spec 159 0 1329
spec 13225 5 13226
spec 13223 1 13227
spec 13216 1 13228
mp 3295 13229 3297
mp 107 13230 9655
mp 13189 13210 13231
mp 13085 13232 13150
mp 13160 13185 13233
mp 668 8377 13234
mp 112 13235 2903
mp 206 13155 13236
intro 13237
intro 13238
gen 13239
gen 13240
mp 273 13051 13241
intro 13242
= 0 59
spec 2794 59 2795
= 246 163
imp 13246 89
all 13247
imp 13248 89
imp 254 13249
imp 730 13250
spec 261 5 1329
spec 13251 1 13252
mp 263 1329 3312
intro 13254
mp 3291 3298 13255
mp 250 13253 13256
mp 254 13257 2908
mp 258 13245 13258
mp 13244 13259 12270
intro 13260
dne 13261
mp 206 1329 13262
intro 13263
dne 12876
mp 206 1329 13265
intro 13266
mp 264 13264 13267
intro 13268
dne 13269
intro 13270
intro 13271
gen 13272
gen 13273
mp 268 13243 13274
intro 13275
+ 463 1
= 13277 69
imp 13278 89
all 13279
imp 13280 89
= 13277 5
imp 13282 89
all 13283
imp 13284 89
imp 13285 254
imp 467 13286
spec 3371 463 3372
spec 13287 59 13288
= 51 463
imp 8434 254
spec 125 51 1329
spec 13291 463 13292
mp 13290 13293 10407
mp 467 13289 13294
= 13277 163
imp 13296 89
all 13297
imp 13298 89
imp 254 13299
imp 730 13300
+ 3254 1
= 13302 851
imp 13303 89
all 13304
imp 13305 89
imp 123 13306
imp 1029 13307
all 13308
= 13302 163
imp 13310 89
all 13311
imp 13312 89
imp 123 13313
imp 730 13314
all 13315
all 13316
spec 172 51 1329
spec 13317 5 13318
spec 13309 51 13319
spec 13301 1 13320
mp 250 13321 1329
mp 254 13322 1329
mp 13281 13295 13323
intro 13324
intro 13325
gen 13326
gen 13327
mp 262 13276 13328
intro 13329
= 236 235
= 235 4345
imp 13332 4671
imp 9187 13333
= 4345 236
imp 13335 985
imp 10616 13336
all 13337
spec 241 5 1329
spec 13338 17 13339
spec 13334 1 13340
mp 1063 13341 9222
* 127 6
= 1 13343
refl 235
law 13345
subst 13344 235 236 1329 13346
mp 13331 13342 13347
subst 624 5 17 13348 3302
mp 37 1329 13349
intro 13350
= 4345 235
= 127 17
imp 13352 13353
imp 147 13354
* 142 208
= 13356 236
imp 13357 5294
imp 7576 13358
all 13359
spec 241 17 1329
spec 13360 5 13361
spec 13355 1 13362
mp 132 13363 1329
mp 237 13364 1329
mp 37 1329 13365
intro 13366
mp 9217 13351 13367
intro 13368
dne 13369
intro 13370
gen 13371
gen 13372
gen 13373
mp 245 13330 13374
intro 13375
= 10281 0
= 142 143
= 1 9918
subst 13379 5022 127 5024 12920
subst 13378 0 1 3061 13380
subst 2534 128 17 1329 13381
intro 13382
= 8296 0
+ 2692 1
= 13385 0
imp 13386 206
spec 233 64 1329
spec 13387 1 13388
+ 2692 5
= 13390 1
* 5 183
= 1 13392
mulS 1 5
law 13394
refl 10281
law 13396
subst 13393 10281 8296 13395 13397
subst 13391 10281 0 1329 13398
mp 13384 13389 13399
mp 206 13383 13400
intro 13401
+ 13343 10281
+ 13343 0
= 13403 13404
+ 1 13392
= 13406 8639
= 13392 0
imp 13407 13408
* 17 507
+ 1 13410
= 13411 13
= 13410 5
imp 13412 13413
all 13414
spec 46 10281 1329
spec 13415 0 13416
spec 13409 13343 13417
* 142 183
+ 13419 13392
= 13420 1
* 128 6
* 7429 183
= 13423 1
* 17 6
* 127 183
= 13426 1
+ 13419 0
= 1 13428
add0 13343
law 13430
refl 13404
law 13432
subst 13429 13404 13343 13431 13433
= 1 13419
refl 13343
law 13436
subst 13435 13343 13425 1329 13437
subst 13427 13343 13404 13434 13438
* 1 183
= 13423 13440
refl 13422
law 13442
subst 13441 128 17 1329 13443
subst 13424 13425 13404 13439 13444
+ 2053 127
+ 64 13446
+ 1 13447
= 1 13423
* 7081 8663
+ 5 142
+ 51 17
* 13451 13452
= 13453 1
+ 1 64
+ 13455 13446
+ 5 2692
+ 13457 1
+ 5 13385
= 13458 13459
spec 23 1 1329
spec 22 64 13461
spec 13460 13446 13462
* 1 8663
* 127 8663
+ 13464 13465
* 5 13452
* 142 13452
+ 13467 13468
= 13469 1
+ 13455 13465
+ 13457 13468
= 13472 13458
= 13468 1
+ 127 2053
spec 6680 2053 6681
+ 10601 163
+ 3938 161
= 13478 1
+ 127 163
+ 142 161
= 13481 143
refl 13480
law 13483
subst 13482 163 2053 2069 13484
= 13478 9898
spec 53 127 1329
refl 13477
law 13488
subst 13486 10601 127 13487 13489
subst 13479 13480 13475 13485 13490
* 142 246
+ 3938 853
= 13492 13493
* 301 8
+ 818 820
= 13495 13496
all 13497
spec 74 127 1329
spec 13498 51 13499
spec 13494 5 13500
subst 13474 13477 13475 13491 13501
subst 13474 13475 13446 13476 13502
refl 13471
law 13504
subst 13473 13465 13446 13503 13505
+ 1 13468
= 13469 13507
= 13467 1
+ 52 64
+ 10231 2692
+ 1 2692
= 13511 13512
refl 13510
law 13514
subst 13513 52 1 10234 13515
spec 10240 5 10242
subst 13509 13510 13455 13516 13517
refl 13466
law 13519
subst 13508 13464 13455 13518 13520
subst 13470 13471 13456 13506 13521
* 13451 1
+ 59 853
= 13523 13524
spec 80 1 1329
spec 79 127 13526
spec 13525 8663 13527
subst 13454 13466 13456 13522 13528
subst 13454 13456 13448 13463 13529
* 7081 6
* 13451 183
= 13532 13523
refl 13531
law 13534
subst 13533 6 8663 10783 13535
spec 6680 1 6681
subst 13441 128 7081 13537 13443
subst 13424 13531 13450 13536 13538
subst 13424 13450 13448 13530 13539
subst 13449 13422 13448 13540 13443
+ 13446 13455
+ 1114 142
+ 13543 13457
= 13544 1
+ 64 127
+ 1 13546
+ 2053 13547
+ 2692 142
+ 5 13549
+ 1114 13550
= 13551 1
+ 2053 13546
+ 1 13553
+ 1114 13549
+ 5 13555
= 13556 8
+ 1114 13385
+ 2692 9743
= 13558 13559
+ 1834 8
+ 5 11726
= 13561 13562
all 13563
spec 34 2053 1329
spec 13564 64 13565
spec 13560 127 13566
refl 13554
law 13568
subst 13557 13553 13447 13567 13569
+ 1114 8
+ 5 9743
= 13571 13572
spec 13564 1 13565
spec 13573 13546 13574
subst 13552 13554 13448 13570 13575
+ 127 13455
+ 2053 13577
+ 142 13457
+ 1114 13579
= 13580 9743
= 13579 1
+ 127 64
+ 1 13583
+ 142 2692
+ 5 13585
= 13586 8
spec 6680 64 6681
refl 13584
law 13589
subst 13587 13583 13546 13588 13590
+ 142 8
+ 5 143
= 13592 13593
+ 301 8
+ 5 5530
= 13595 13596
all 13597
spec 34 127 1329
spec 13598 1 13599
spec 13594 64 13600
subst 13582 13584 13547 13591 13601
refl 13578
law 13603
subst 13581 13577 13547 13602 13604
+ 13543 1
+ 1114 143
= 13606 13607
+ 1834 5
+ 13609 1
= 13610 13561
all 13611
spec 23 2053 1329
spec 13612 127 13613
spec 13608 13455 13614
subst 13545 13578 13548 13605 13615
subst 13545 13548 13448 13576 13616
+ 13446 10281
+ 13543 13392
= 13619 13606
= 13392 1
= 13392 59
subst 13622 6 8663 10783 13397
subst 13621 13464 13455 13518 13623
refl 13618
law 13625
subst 13620 10281 13455 13624 13626
= 13420 13406
= 13419 1
= 13419 853
subst 13630 6 8663 10783 13437
subst 13629 13465 13446 13503 13631
refl 13403
law 13633
subst 13628 13343 13446 13632 13634
subst 13421 13618 13542 13627 13635
subst 13421 13542 13448 13617 13636
subst 13421 13448 13422 13541 13637
subst 13421 13422 13404 13445 13638
mp 13405 13418 13639
mp 13377 13402 13640
mp 13353 1329 13641
intro 13642
gen 13643
mp 131 1329 13644
intro 13645
dne 13646
intro 13647
intro 13648
gen 13649
gen 13650
gen 13651
mp 242 13376 13652
intro 13653
+ 5 208
= 13655 0
= 208 0
imp 13656 13657
imp 232 13658
all 13659
= 8639 0
imp 13661 6160
ind 232
mp 13662 13663 6175
= 9 0
nz 8
law 13666
s 18
= 13668 1
+ 17 6
= 1 13670
addS 5 1
law 13672
refl 13655
law 13674
subst 13671 13655 9 13673 13675
subst 13669 13655 0 1329 13676
mp 13665 13667 13677
intro 13678
dne 13679
intro 13680
intro 13681
gen 13682
mp 13660 13664 13683
gen 13684
mp 234 13654 13685
intro 13686
spec 9038 1 9039
spec 3157 5 13688
imp 987 3155
imp 136 13690
spec 225 5 1329
spec 13691 1 13692
mp 123 13693 1329
mp 202 13694 1329
mp 201 13689 13695
mp 219 13696 1329
mp 9497 9498 13697
intro 13698
dne 13699
intro 13700
intro 13701
gen 13702
gen 13703
mp 230 13687 13704
intro 13705
spec 550 1 1329
+ 547 5
= 13708 1
= 1 148
refl 150
law 13711
subst 13710 150 17 1329 13712
subst 725 17 150 13713 2779
= 13708 143
+ 51 7081
+ 127 208
+ 142 6
= 1 13718
= 13718 1
+ 127 246
+ 142 8663
= 13722 1
+ 51 128
+ 51 7429
= 13725 246
refl 13724
law 13727
subst 13726 128 7081 13537 13728
+ 142 246
+ 51 143
= 13730 13731
spec 13598 51 13599
spec 13732 1 13733
subst 13723 13724 13716 13729 13734
= 13718 143
refl 13717
law 13737
subst 13736 208 246 9616 13738
subst 13720 13721 13716 13735 13739
subst 13719 13717 13716 13740 13738
+ 9884 1
+ 9886 5
= 13743 1
+ 9886 1
= 13745 13731
spec 8667 127 8668
spec 13746 1 13747
subst 13744 13724 13716 13729 13748
= 13708 13
refl 589
law 13751
subst 13750 507 9884 9930 13752
subst 13709 13742 13716 13749 13753
subst 13709 13716 13717 13741 13754
subst 13715 208 5 8046 13755
subst 13709 150 17 13714 13756
mp 3148 13707 13757
intro 13758
mp 552 1329 13759
intro 13760
gen 13761
mp 211 2310 13762
intro 13763
dne 13764
mp 3151 1329 13765
intro 13766
= 127 128
subst 13768 0 1 3061 12968
subst 5272 25 5 1329 13769
mp 37 1329 13770
intro 13771
dne 13772
mp 3151 1329 13773
intro 13774
mp 207 13767 13775
intro 13776
dne 13777
mp 3151 1329 13778
intro 13779
gen 13780
mp 122 1329 13781
intro 13782
dne 13783
intro 13784
intro 13785
gen 13786
gen 13787
mp 226 13706 13788
intro 13789
= 8 183
imp 13791 89
all 13792
imp 13793 89
imp 474 13794
all 13795
imp 221 13796
all 13797
imp 112 89
imp 13799 668
all 13800
ind 221
mp 112 1329 2903
intro 13803
dne 13804
intro 13805
gen 13806
mp 13801 13802 13807
= 8 547
imp 13809 89
all 13810
imp 13811 89
spec 190 1 1329
spec 189 17 13813
spec 9219 1 1329
imp 4637 5513
spec 190 17 1329
spec 13816 1 13817
mp 136 13818 1329
subst 5489 208 5 8046 13819
mp 3151 1329 13820
intro 13821
mp 7794 13815 13822
mp 7798 13814 13823
subst 13812 208 5 8046 13824
mp 4539 1329 13825
intro 13826
gen 13827
mp 211 2310 13828
intro 13829
dne 13830
mp 13794 1329 13831
intro 13832
spec 112 6 1329
subst 10140 0 1 3061 13834
mp 13794 1329 13835
intro 13836
mp 207 13833 13837
intro 13838
dne 13839
intro 13840
gen 13841
intro 13842
gen 13843
mp 13798 13808 13844
mp 222 13790 13845
intro 13846
imp 13657 89
= 6 208
imp 13849 89
all 13850
imp 13851 89
imp 13848 13852
imp 213 13853
all 13854
imp 6160 89
= 0 208
imp 13857 89
all 13858
imp 13859 89
imp 13856 13860
ind 213
mp 6160 1329 2822
intro 13863
dne 13864
intro 13865
mp 13861 13862 13866
= 208 208
spec 13850 1 1329
refl 208
law 13870
mp 13868 13869 13871
intro 13872
intro 13873
intro 13874
gen 13875
mp 13855 13867 13876
mp 214 13847 13877
intro 13878
mp 201 13689 1329
spec 124 5 13180
subst 624 5 1 1329 3302
mp 382 13881 13882
mp 219 13880 13883
mp 9497 9498 13884
intro 13885
intro 13886
gen 13887
gen 13888
mp 205 13879 13889
intro 13890
nz 1
law 13892
= 13655 6599
+ 1 6
= 13895 8639
= 6 0
imp 13896 13897
+ 1 183
= 13899 13
= 183 5
imp 13900 13901
all 13902
spec 46 208 1329
spec 13903 0 13904
spec 13898 5 13905
= 13670 1
+ 183 5
= 13908 1
subst 13909 5 6599 12955 1329
+ 51 13
= 1 13908
+ 13452 5
= 13913 1
+ 51 18
= 13915 246
refl 8665
law 13917
subst 13916 8 13 7519 13918
+ 13452 1
+ 51 25
= 13920 13921
spec 8667 5 8668
spec 13922 1 13923
subst 13914 8665 13911 13919 13924
= 13908 13
refl 7
law 13927
subst 13926 6 8663 10783 13928
subst 13909 8664 13911 13925 13929
subst 13912 7 13911 13930 13928
+ 5 246
+ 17 8663
= 13933 1
+ 17 246
= 13935 13921
+ 127 8
+ 5 128
= 13937 13938
all 13939
spec 34 5 1329
spec 13940 51 13941
spec 13936 1 13942
subst 13934 8665 13911 13919 13943
= 13670 25
subst 13945 208 246 9616 13675
subst 13907 13932 13911 13944 13946
subst 13907 13911 7 13931 13947
subst 13907 7 6599 13910 13948
mp 13894 13906 13949
mp 13657 13893 13950
mp 89 1329 13951
intro 13952
gen 13953
mp 194 1329 13954
intro 13955
dne 13956
intro 13957
gen 13958
mp 197 13891 13959
intro 13960
spec 5549 1 1329
+ 507 5
= 13963 208
= 1 150
refl 25
law 13966
subst 13965 25 5 1329 13967
subst 624 5 25 13968 3302
= 13963 1
+ 51 42
s 25
s 150
= 1 13973
= 13973 1
+ 42 51
+ 7046 51
= 13977 1
+ 1 13452
= 13932 8665
spec 34 1 1329
spec 33 51 13981
spec 13980 17 13982
+ 1 10715
+ 5 9912
= 13985 8
spec 7082 51 7083
refl 13984
law 13988
subst 13986 10715 13452 13987 13989
+ 7046 1
= 13991 13938
spec 22 17 13461
spec 13992 51 13993
subst 13978 13984 13979 13990 13994
subst 13978 13979 13971 13983 13995
s 42
= 1 13977
+ 42 0
s 13999
+ 7046 0
s 14001
= 14002 208
add0 42
law 14004
refl 14000
law 14006
subst 14003 13999 42 14005 14007
addS 42 0
law 14009
subst 13978 14000 13997 14008 14010
refl 13976
law 14012
subst 13998 13976 13997 14011 14013
= 13973 208
refl 13972
law 14016
subst 14015 25 42 7084 14017
subst 13975 13997 13976 14014 14018
subst 13975 13976 13971 13996 14019
subst 13974 13972 13971 14020 14017
+ 9884 5
= 14022 1
+ 51 150
= 14024 246
refl 13921
law 14026
subst 14025 25 42 7084 14027
= 13742 13724
spec 8667 17 8668
spec 14029 1 14030
subst 14023 13921 13971 14028 14031
= 13963 13
= 507 1
= 1 9912
= 9912 1
= 9917 208
refl 10772
law 14038
subst 14037 10771 17 12965 14039
addS 17 0
law 14041
subst 14036 10772 183 14040 14042
refl 10715
law 14044
subst 14035 10715 183 14043 14045
subst 14034 10715 13452 13987 14046
refl 184
law 14048
subst 14033 183 13452 14047 14049
subst 13970 13920 13971 14032 14050
subst 13970 13971 13972 14021 14051
subst 13964 25 5 13969 14052
mp 185 13962 14053
intro 14054
mp 5551 1329 14055
intro 14056
gen 14057
mp 122 1329 14058
intro 14059
dne 14060
intro 14061
gen 14062
gen 14063
mp 191 13961 14064
intro 14065
spec 145 1 1329
+ 128 5
= 14068 18
= 7556 128
= 7429 127
imp 14070 14071
= 13130 8
= 13129 5
imp 14073 14074
all 14075
spec 40 128 1329
spec 14076 17 14077
spec 14072 5 14078
+ 7429 17
= 14080 1
+ 1 7046
+ 148 5
= 1 14083
= 14083 1
+ 7348 5
= 14086 1
+ 5 7081
spec 13940 1 13941
spec 32 127 14089
+ 17 7429
= 14091 25
refl 13938
law 14093
subst 14092 128 7081 13537 14094
+ 7348 1
+ 17 143
= 14096 14097
= 174 13937
all 14099
spec 23 5 1329
spec 14100 127 14101
spec 14098 1 14102
subst 14087 13938 14088 14095 14103
subst 14087 14088 14082 14090 14104
= 14083 13
refl 174
law 14107
subst 14106 150 7046 7373 14108
subst 14085 13991 14082 14105 14109
subst 14084 174 14082 14110 14108
+ 7081 5
+ 13451 17
= 14113 1
+ 1 150
+ 5 148
= 14116 8
refl 14115
law 14118
subst 14117 150 7046 7373 14119
+ 13451 1
= 14121 13593
spec 22 127 13461
spec 14122 5 14123
subst 14114 14115 14082 14120 14124
= 14080 42
refl 14068
law 14127
subst 14126 128 7081 13537 14128
subst 14081 14112 14082 14125 14129
subst 14081 14082 174 14111 14130
subst 14081 174 18 1329 14131
mp 14069 14079 14132
mp 129 14067 14133
intro 14134
mp 147 1329 14135
intro 14136
gen 14137
mp 177 1329 14138
intro 14139
dne 14140
intro 14141
gen 14142
gen 14143
gen 14144
mp 182 14066 14145
intro 14146
= 9826 161
imp 14148 89
all 14149
imp 14150 89
= 9838 329
imp 14152 89
all 14153
imp 14154 89
+ 2053 853
+ 329 14156
= 14157 161
spec 14153 14156 1329
+ 1114 64
+ 1381 14160
= 14161 1937
= 1 1479
refl 7567
law 14164
subst 14163 7567 142 1329 14165
subst 3555 142 7567 14166 3557
* 1479 5
+ 1114 14168
+ 1381 14169
* 1479 1
= 14170 14171
= 1 7429
refl 128
law 14174
subst 14173 128 17 1329 14175
subst 725 17 128 14176 2779
= 14170 1
+ 2053 1834
+ 2104 14179
+ 64 14180
* 7567 128
* 1479 7429
= 1 14183
= 14183 1
+ 5 301
* 14186 7081
+ 17 298
* 14188 13451
= 14189 1
+ 64 2053
+ 2104 1834
+ 14191 14192
+ 2692 1114
+ 6806 1841
+ 14194 14195
= 14196 1
+ 2053 14192
+ 64 14198
+ 1114 14195
+ 2692 14200
= 14201 13385
+ 6806 1
+ 1114 14203
+ 6806 9743
= 14204 14205
spec 13564 2104 13565
spec 14206 1834 14207
refl 14199
law 14209
subst 14202 14198 14180 14208 14210
+ 14194 1
= 14212 13559
+ 1119 5
+ 14214 1
+ 1119 8
= 14215 14216
all 14217
spec 23 64 1329
spec 14218 2053 14219
spec 14213 14192 14220
subst 14197 14199 14181 14211 14221
* 5 7081
* 301 7081
+ 14223 14224
* 17 13451
* 298 13451
+ 14226 14227
= 14228 1
+ 14191 14224
+ 14194 14227
= 14231 14212
= 14227 1
+ 820 329
+ 332 1381
= 14235 1
+ 2104 329
+ 6806 1381
= 14238 14203
refl 14237
law 14240
subst 14239 329 1834 1943 14241
= 14235 11776
refl 14234
law 14244
subst 14243 820 2104 10956 14245
subst 14236 14237 14192 14242 14246
spec 7853 1 7854
spec 11810 127 14248
subst 14233 14234 14192 14247 14249
refl 14230
law 14251
subst 14232 14224 14192 14250 14252
+ 1 14227
= 14228 14254
= 14226 1
+ 59 2053
+ 69 1114
= 14258 9744
refl 14257
law 14260
subst 14259 59 64 9087 14261
* 127 8
+ 163 287
= 14263 14264
all 14265
spec 74 5 1329
spec 14266 1 14267
spec 72 127 14268
subst 14256 14257 14191 14262 14269
refl 14225
law 14271
subst 14255 14223 14191 14270 14272
subst 14229 14230 14193 14253 14273
* 14188 1
+ 70 327
= 14275 14276
* 150 1
+ 287 59
= 14278 14279
all 14280
spec 80 5 1329
spec 14281 301 14282
spec 14277 7081 14283
subst 14190 14225 14193 14274 14284
subst 14190 14193 14181 14222 14285
* 14186 128
* 14188 7429
= 14288 14275
refl 14287
law 14290
subst 14289 128 7081 13537 14291
* 1 7429
= 14183 14293
spec 7153 5 7154
refl 14182
law 14296
subst 14294 7567 14186 14295 14297
subst 14185 14287 14187 14292 14298
subst 14185 14187 14181 14286 14299
subst 14184 14182 14181 14300 14297
+ 2104 2053
+ 64 14302
+ 1834 14303
+ 6806 1114
+ 2692 14305
+ 1841 14306
= 14307 1
+ 1834 14302
+ 64 14309
+ 1841 14305
+ 2692 14311
= 14312 13385
= 14311 1
+ 1834 2053
+ 2104 14315
+ 1841 1114
+ 6806 14317
= 14318 14203
spec 11866 2053 11867
refl 14316
law 14321
subst 14319 14315 14179 14320 14322
+ 1841 14203
+ 6806 11864
= 14324 14325
spec 11879 2104 11880
spec 14326 2053 14327
subst 14314 14316 14180 14323 14328
refl 14310
law 14330
subst 14313 14309 14180 14329 14331
+ 1841 13385
+ 2692 11864
= 14333 14334
spec 11879 64 11880
spec 14335 14302 14336
subst 14308 14310 14181 14332 14337
* 7567 1
+ 2053 14339
+ 1834 14340
+ 1841 14169
= 14342 11864
= 14169 1
+ 64 2104
+ 2053 14345
+ 2692 6806
+ 1114 14347
= 14348 1
+ 2053 2104
+ 64 14350
+ 1114 6806
+ 2692 14352
= 14353 13385
spec 9745 2104 9746
refl 14351
law 14356
subst 14354 14350 14302 14355 14357
spec 13560 2104 13566
subst 14349 14351 14303 14358 14359
= 14169 9743
= 14168 1
* 14186 1
* 14188 5
= 14364 1
+ 59 820
+ 69 332
= 14367 1
+ 64 820
+ 2692 332
= 14370 13385
refl 14369
law 14372
subst 14371 820 2104 10956 14373
= 14367 7822
refl 14366
law 14376
subst 14375 59 64 9087 14377
subst 14368 14369 14345 14374 14378
spec 14277 1 14283
subst 14365 14366 14345 14379 14380
= 14168 64
refl 14339
law 14383
subst 14382 7567 14186 14295 14384
subst 14362 14363 14345 14381 14385
refl 14340
law 14387
subst 14361 14339 14345 14386 14388
subst 14344 14346 14303 14360 14389
refl 14341
law 14391
subst 14343 14340 14303 14390 14392
+ 1 14169
= 14170 14394
+ 329 14340
refl 14396
law 14397
subst 14395 329 1834 1943 14398
subst 14178 14341 14304 14393 14399
subst 14178 14304 14181 14338 14400
subst 14178 14181 14182 14301 14401
subst 14172 128 17 14177 14402
subst 14162 7567 142 14167 14403
mp 14158 14159 14404
intro 14405
mp 14155 1329 14406
intro 14407
gen 14408
mp 131 1329 14409
intro 14410
dne 14411
mp 14151 1329 14412
intro 14413
gen 14414
mp 146 1329 14415
intro 14416
dne 14417
intro 14418
intro 14419
gen 14420
gen 14421
gen 14422
gen 14423
mp 173 14147 14424
intro 14425
+ 301 127
+ 14427 1
= 14428 148
imp 14429 89
all 14430
imp 14431 89
+ 298 142
+ 14433 1
= 14434 14427
imp 14435 89
all 14436
imp 14437 89
+ 14427 8
= 14439 148
spec 14436 8 1329
+ 14433 18
= 14442 7081
+ 1479 1
= 14442 14444
= 14442 1
+ 127 301
+ 5 14447
+ 1 14448
+ 7567 128
+ 1479 7429
= 1 14451
= 14451 1
+ 14186 7081
+ 14188 13451
= 14455 1
+ 1 14447
+ 5 14457
spec 32 14447 14089
+ 301 7081
+ 5 14460
+ 298 13451
+ 17 14462
= 14463 25
= 14462 1
+ 1 14427
+ 5 14433
= 14467 8
spec 7153 127 7154
refl 14466
law 14470
subst 14468 14427 14447 14469 14471
+ 297 8
+ 5 7282
= 14473 14474
all 14475
spec 34 301 1329
spec 14476 1 14477
spec 7037 127 14478
subst 14465 14466 14457 14472 14479
refl 14461
law 14481
subst 14464 14460 14457 14480 14482
+ 14188 1
+ 17 5535
= 14484 14485
spec 14100 301 14101
spec 14486 7081 14487
subst 14456 14461 14458 14483 14488
subst 14456 14458 14449 14459 14489
+ 14186 128
+ 14188 7429
= 14492 14484
refl 14491
law 14494
subst 14493 128 7081 13537 14495
+ 1 7429
= 14451 14497
refl 14450
law 14499
subst 14498 7567 14186 14295 14500
subst 14453 14491 14454 14496 14501
subst 14453 14454 14449 14490 14502
subst 14452 14450 14449 14503 14500
+ 14447 13
+ 142 298
+ 14506 7497
= 14507 1
+ 1 14186
+ 127 14509
+ 5 14188
+ 142 14511
= 14512 1
+ 127 14186
+ 1 14514
+ 142 14188
+ 5 14516
= 14517 8
+ 142 25
= 14519 14097
spec 13598 5 13599
spec 14520 301 14521
refl 14515
law 14523
subst 14518 14514 14448 14522 14524
spec 13594 14186 13600
subst 14513 14515 14449 14525 14526
+ 301 13
+ 127 14528
+ 298 7497
+ 142 14530
= 14531 143
= 14530 1
+ 1 7567
+ 5 1479
= 14535 8
refl 14534
law 14537
subst 14536 7567 14186 14295 14538
spec 7037 5 14478
subst 14533 14534 14509 14539 14540
refl 14529
law 14542
subst 14532 14528 14509 14541 14543
+ 14506 1
+ 142 5535
= 14545 14546
= 7568 13595
all 14548
spec 23 127 1329
spec 14549 301 14550
spec 14547 13 14551
subst 14508 14529 14510 14544 14552
subst 14508 14510 14449 14527 14553
+ 14447 8
+ 14506 18
= 14556 14545
refl 14555
law 14558
subst 14557 8 13 7519 14559
+ 1 18
= 14442 14561
refl 14439
law 14563
subst 14562 14427 14447 14469 14564
subst 14446 14555 14505 14560 14565
subst 14446 14505 14449 14554 14566
subst 14446 14449 14450 14504 14567
subst 14445 128 17 14177 14568
subst 14443 7567 142 14167 14569
mp 14440 14441 14570
intro 14571
mp 14438 1329 14572
intro 14573
gen 14574
mp 131 1329 14575
intro 14576
dne 14577
mp 14432 1329 14578
intro 14579
gen 14580
mp 146 1329 14581
intro 14582
dne 14583
intro 14584
intro 14585
gen 14586
gen 14587
gen 14588
gen 14589
mp 160 14426 14590
intro 14591
= 13592 17
spec 5532 8 1329
+ 301 18
= 14595 1
= 14595 13
= 1 13129
refl 7429
law 14599
subst 14598 7429 127 1329 14600
subst 2632 127 7429 14601 2634
+ 1 13451
+ 13129 5
= 1 14604
= 14604 1
+ 17 301
+ 14607 5
= 14608 1
+ 5 5665
spec 32 142 14089
+ 17 7567
= 14612 25
spec 6798 1 6799
refl 13593
law 14615
subst 14613 143 5665 14614 14616
+ 14607 1
+ 17 5530
= 14618 14619
spec 14100 142 14101
spec 14620 1 14621
subst 14609 13593 14610 14617 14622
subst 14609 14610 14603 14611 14623
= 14604 13
spec 6798 5 6799
refl 7556
law 14627
subst 14625 7429 13451 14626 14628
subst 14606 14121 14603 14624 14629
subst 14605 7556 14603 14630 14628
+ 142 13
+ 301 7497
= 14633 1
+ 5 13129
= 14635 8
refl 14497
law 14637
subst 14636 7429 13451 14626 14638
spec 7038 1 7039
spec 13597 5 14640
subst 14634 14497 14603 14639 14641
= 14595 5530
refl 13592
law 14644
subst 14643 8 13 7519 14645
subst 14596 14632 14603 14642 14646
subst 14596 14603 7556 14631 14647
subst 14597 7429 127 14602 14648
subst 14596 128 17 14177 14649
mp 14593 14594 14650
intro 14651
mp 5534 1329 14652
intro 14653
gen 14654
mp 131 1329 14655
intro 14656
dne 14657
mp 10616 1329 14658
intro 14659
gen 14660
mp 131 1329 14661
intro 14662
dne 14663
intro 14664
intro 14665
gen 14666
gen 14667
gen 14668
mp 141 14592 14669
intro 14670
= 6599 1
spec 121 0 1329
= 10771 1
subst 14674 5 1 1329 6601
mp 14672 14673 14675
intro 14676
intro 14677
gen 14678
gen 14679
mp 126 14671 14680
intro 14681
= 8751 208
spec 115 51 1329
= 1 6
subst 14685 208 246 9616 13871
subst 9593 246 208 14686 9590
mp 14683 14684 14687
intro 14688
gen 14689
mp 118 14682 14690
intro 14691
spec 110 1 1329
mp 3 14693 5222
intro 14694
gen 14695
mp 113 14692 14696
intro 14697
= 8639 1
spec 105 0 1329
mp 14699 14700 9598
intro 14701
gen 14702
mp 108 14698 14703
intro 14704
* 1 0
= 14706 0
spec 100 0 1329
mul0 1
law 14709
mp 14707 14708 14710
intro 14711
gen 14712
mp 103 14705 14713
intro 14714
spec 95 1 1329
mp 56 14716 9609
intro 14717
gen 14718
mp 98 14715 14719
intro 14720
spec 90 51 1329
mp 53 14722 10234
intro 14723
gen 14724
mp 93 14721 14725
intro 14726
* 69 208
* 17 236
= 14728 14729
imp 84 14730
all 14731
* 59 0
* 5 14706
= 14733 14734
ind 84
* 69 0
= 14737 1
= 2489 70
= 1 3750
refl 14706
law 14741
subst 14740 14706 0 14710 14742
refl 3750
law 14744
subst 14739 0 14706 14743 14745
= 1 2489
subst 14747 3750 0 3758 14745
subst 2792 3750 14734 14746 14748
mul0 59
law 14750
subst 14738 0 14734 14749 14751
mp 14735 14736 14752
* 274 6
= 14754 1
+ 82 69
* 274 5
+ 14757 274
= 14758 1
+ 83 69
* 127 69
+ 14761 274
= 14762 1
+ 59 5
* 17 14764
+ 69 17
* 127 14766
= 14767 287
= 1 13425
mulS 5 1
law 14770
refl 236
law 14772
subst 14769 236 14764 14771 14773
refl 14765
law 14775
subst 14768 14764 236 14774 14776
= 1 14767
* 127 710
+ 14761 287
= 14779 14780
* 142 8
+ 851 853
= 14782 14783
all 14784
spec 74 17 1329
spec 14785 59 14786
spec 14781 5 14787
subst 14778 14765 14760 14788 14776
subst 14763 14765 14729 14777 14789
+ 1 274
= 14758 14791
refl 14756
law 14793
subst 14792 82 83 1329 14794
subst 14759 14760 14729 14790 14795
mulS 69 1
law 14797
subst 14755 14756 14729 14796 14798
intro 14799
gen 14800
mp 14732 14753 14801
gen 14802
gen 14803
mp 87 14727 14804
intro 14805
* 277 5
= 14807 1
* 5 277
= 14809 1
+ 2236 64
+ 2053 2692
= 14812 1
+ 70 64
+ 163 2692
= 14815 4973
spec 66 1 1329
spec 65 5 14817
refl 14814
law 14819
subst 14816 64 59 14818 14820
= 14812 13512
spec 65 17 14817
refl 14811
law 14824
subst 14822 2236 70 14823 14825
subst 14813 14814 77 14821 14826
* 5 128
+ 2053 59
= 14828 14829
spec 73 17 10241
spec 14830 5 14831
subst 14810 14811 77 14827 14832
* 277 1
* 1 277
= 14834 14835
spec 66 18 1329
spec 14836 1 14837
subst 14808 11117 77 14833 14838
gen 14839
gen 14840
gen 14841
mp 81 14806 14842
intro 14843
* 17 13655
+ 69 235
= 14845 14846
imp 72 14847
all 14848
* 5 8639
+ 59 3750
= 14850 14851
ind 72
* 17 6599
= 14854 1
= 69 1
+ 59 0
+ 69 0
= 14858 710
refl 14857
law 14860
subst 14859 0 3750 14748 14861
= 1 14858
add0 59
law 14864
subst 14863 14857 59 14865 14861
subst 14856 14857 14851 14862 14866
= 14854 70
refl 14850
law 14869
subst 14868 8639 1 9598 14870
subst 14855 59 14851 14867 14871
mp 14852 14853 14872
* 127 13670
= 14874 1
* 17 9
* 127 13668
= 14877 1
+ 68 17
* 127 18
+ 14880 127
= 14881 1
+ 71 17
+ 274 163
+ 14884 127
= 14885 1
+ 70 17
+ 69 14887
+ 163 127
+ 274 14889
= 14890 920
mulS 17 1
law 14892
subst 13344 235 14887 14893 13346
refl 14888
law 14895
subst 14891 14887 235 14894 14896
+ 14884 1
+ 274 4973
= 14898 14899
+ 5275 1
+ 335 8
= 14901 14902
all 14903
spec 23 69 1329
spec 14904 70 14905
spec 14900 17 14906
subst 14886 14888 14846 14897 14907
= 14881 7081
refl 14879
law 14910
subst 14909 68 71 1329 14911
subst 14882 14883 14846 14908 14912
mulS 17 8
law 14914
subst 14878 14879 14846 14913 14915
= 14874 287
refl 14845
law 14918
subst 14917 13655 9 13673 14919
subst 14875 14876 14846 14916 14920
intro 14921
gen 14922
mp 14849 14873 14923
gen 14924
gen 14925
mp 75 14844 14926
intro 14927
* 208 5
= 236 14929
imp 65 14930
all 14931
= 14706 48
ind 65
subst 10667 48 0 10666 10669
subst 3751 0 48 14935 14710
mp 14933 14934 14936
= 13425 1
= 14766 1
+ 64 5
* 6 17
= 1 14941
spec 62 1 1329
spec 61 5 14943
refl 14929
law 14945
subst 14942 14929 14940 14944 14946
= 14766 42
refl 14764
law 14949
subst 14948 59 64 1329 14950
subst 14939 14940 14929 14947 14951
subst 14938 14764 14929 14952 14771
intro 14953
gen 14954
mp 14932 14937 14955
gen 14956
mp 67 14928 14957
intro 14958
* 6 208
+ 236 208
= 14960 14961
imp 61 14962
all 14963
+ 14706 0
= 8172 14965
ind 61
= 8176 1
+ 3750 0
= 1 14969
add0 14706
law 14971
refl 14965
law 14973
subst 14970 14965 14706 14972 14974
subst 2792 14706 14965 14975 14743
subst 14968 0 14965 14976 8180
mp 14966 14967 14977
* 183 6
= 14979 1
+ 5564 183
= 14981 1
+ 60 6
+ 69 5
+ 14984 183
= 14985 1
+ 60 5
s 14987
+ 14984 17
s 14989
= 14990 1
+ 14764 1
s 14992
+ 14766 5
s 14994
= 14995 1
+ 14764 208
+ 14766 6
= 14998 13895
refl 14997
law 15000
subst 14999 14764 236 14774 15001
= 1 14998
addS 14764 1
law 15004
subst 15003 14997 14993 15005 15001
subst 14996 14997 14961 15002 15006
= 14990 208
+ 14984 1
+ 710 5
= 15009 15010
+ 5213 1
+ 920 5
= 15012 15013
all 15014
spec 29 59 1329
spec 15015 1 15016
spec 15011 5 15017
refl 14988
law 15019
subst 15008 14987 14992 15018 15020
subst 14991 14993 14961 15007 15021
addS 60 5
law 15023
subst 14986 14988 14961 15022 15024
= 14981 13899
subst 15026 58 60 1329 8309
subst 14982 14983 14961 15025 15027
mulS 6 1
law 15029
subst 14980 8307 14961 15028 15030
intro 15031
gen 15032
mp 14964 14978 15033
gen 15034
mp 63 14959 15035
intro 15036
* 51 208
= 15038 208
imp 56 15039
all 15040
* 51 0
= 15042 0
ind 56
mul0 51
law 15045
mp 15043 15044 15046
* 51 6
= 15048 1
+ 55 51
+ 3226 51
= 15051 1
+ 55 0
s 15053
+ 3226 0
s 15055
= 15056 1
subst 9608 55 1 1329 9611
= 15056 208
add0 55
law 15060
refl 15054
law 15062
subst 15059 15053 55 15061 15063
subst 15057 9579 208 15058 15064
addS 55 0
law 15066
subst 15052 15054 208 15065 15067
mulS 51 1
law 15069
subst 15049 15050 208 15068 15070
intro 15071
gen 15072
mp 15041 15047 15073
mp 57 15037 15074
intro 15075
= 10231 1
+ 14706 1
+ 3750 5
= 15079 1
= 15079 13
refl 15078
law 15082
subst 15081 14706 0 14710 15083
subst 15080 2 1 5222 15084
mulS 1 0
law 15086
subst 15077 15078 1 15085 15087
gen 15088
mp 54 15076 15089
intro 15090
* 0 208
= 15092 0
imp 49 15093
all 15094
= 457 0
ind 49
mp 15096 15097 2868
* 0 6
= 15099 1
+ 48 0
+ 5224 0
= 15102 1
add0 48
law 15104
subst 15103 48 0 1329 15105
mulS 0 1
law 15107
subst 15100 15101 0 15106 15108
intro 15109
gen 15110
mp 15095 15098 15111
mp 50 15091 15112
intro 15113
= 128 25
imp 15115 13353
= 143 8
imp 15117 5294
all 15118
spec 40 17 1329
spec 15119 5 15120
spec 15116 1 15121
= 150 1
= 7046 1
spec 14 5 9589
subst 15124 13 8 15125 1329
subst 15123 42 8 15126 7084
mp 36 15122 15127
intro 15128
gen 15129
gen 15130
gen 15131
mp 47 15114 15132
intro 15133
+ 17 208
= 15135 13655
imp 15136 37
imp 38 15137
all 15138
= 6599 8639
imp 15140 119
ind 38
subst 14674 8639 1 9598 1329
subst 986 6599 1 15143 12955
intro 15144
mp 15141 15142 15145
= 13972 9
inj 25 8
law 15148
+ 127 6
= 15150 1
subst 15151 13655 9 13673 1329
= 1 15150
addS 17 1
law 15154
refl 15135
law 15156
subst 15153 15135 13972 15155 15157
subst 13975 15135 9 15152 15158
mp 15147 15149 15159
mp 36 1329 15160
intro 15161
intro 15162
gen 15163
mp 15139 15146 15164
gen 15165
gen 15166
mp 41 15134 15167
intro 15168
+ 127 18
= 15170 1
+ 277 5
= 15172 1
+ 7497 1
+ 7621 1
+ 17 128
= 15175 15176
spec 14100 17 14101
spec 15177 1 15178
= 15172 13
spec 7082 5 7083
refl 19
law 15182
subst 15180 18 7497 15181 15183
subst 15173 15174 31 15179 15184
= 1 15172
+ 127 25
= 13094 15187
= 7556 13592
all 15189
spec 23 17 1329
spec 15190 5 15191
spec 15188 1 15192
subst 15186 19 20 15193 15183
subst 15171 19 31 15185 15194
gen 15195
gen 15196
gen 15197
mp 35 15169 15198
intro 15199
+ 17 13
+ 150 17
= 1 15202
spec 15190 1 15191
spec 14099 5 15204
refl 26
law 15206
subst 15203 26 15201 15205 15207
= 15170 128
refl 20
law 15210
subst 15209 8 13 7519 15211
subst 15171 15201 26 15208 15212
subst 15173 20 26 15213 15193
gen 15214
gen 15215
gen 15216
mp 30 15200 15217
intro 15218
+ 18 208
+ 17 13655
= 15220 15221
imp 21 15222
all 15223
+ 8 0
+ 5 8639
= 15225 15226
ind 21
+ 18 0
= 15229 1
= 18 25
= 1 6599
refl 8639
law 15233
subst 15232 8639 1 9598 15234
refl 8
law 15236
subst 15231 1 8639 15235 15237
add0 8
law 15239
subst 15230 8 15226 15238 15240
mp 15227 15228 15241
+ 277 6
= 15243 1
s 19
s 15172
= 15246 1
s 20
s 15170
= 15249 1
+ 17 9
+ 127 13668
= 15252 128
refl 15251
law 15254
subst 15253 9 13655 13676 15255
= 1 15252
addS 17 8
law 15258
subst 15257 15251 15248 15259 15255
subst 15250 15251 15221 15256 15260
= 15246 208
refl 15245
law 15263
subst 15262 19 20 1329 15264
subst 15247 15248 15221 15261 15265
addS 18 1
law 15267
subst 15244 15245 15221 15266 15268
intro 15269
gen 15270
mp 15224 15242 15271
gen 15272
gen 15273
mp 24 15219 15274
intro 15275
+ 208 5
= 13655 15277
imp 14 15278
all 15279
= 8639 2
ind 14
subst 14672 1 2 13183 9598
mp 15281 15282 15283
s 13
+ 6 17
= 1 15286
spec 11 1 1329
spec 10 5 15288
refl 15277
law 15290
subst 15287 15277 15285 15289 15291
= 13668 208
refl 9
law 15294
subst 15293 8 13 1329 15295
subst 13669 15285 15277 15292 15296
subst 13907 9 15277 15297 13673
intro 15298
gen 15299
mp 15280 15284 15300
gen 15301
mp 16 15276 15302
intro 15303
+ 6 208
s 13655
= 15305 15306
imp 10 15307
all 15308
+ 208 0
= 15310 9594
ind 10
+ 6 0
= 15313 1
subst 13849 1 8639 15235 13871
add0 208
law 15316
subst 15314 208 9594 15315 15317
mp 15311 15312 15318
+ 183 6
= 15320 1
s 7
s 13908
= 15323 1
s 9
s 13668
= 15326 208
refl 15325
law 15328
subst 15327 9 13655 13676 15329
= 15323 208
refl 15322
law 15332
subst 15331 7 9 1329 15333
subst 15324 15325 15306 15330 15334
addS 6 1
law 15336
subst 15321 15322 15306 15335 15337
intro 15338
gen 15339
mp 15309 15319 15340
gen 15341
mp 12 15304 15342
intro 15343
+ 0 208
= 15345 208
imp 3 15346
all 15347
= 2863 0
ind 3
mp 15349 15350 2865
+ 0 6
= 15352 1
s 2
s 7557
= 15355 208
refl 15354
law 15357
subst 15356 2 1 1329 15358
addS 0 1
law 15360
subst 15353 15354 208 15359 15361
intro 15362
gen 15363
mp 15348 15351 15364
mp 4 15344 15365"
run_cmd DomainClassReplayMeta.Checked.install ``target ``certificate `DomainClassReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ DomainClassReplayKernel.Derives .pa [] target :=
  (DomainClassReplayKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : DomainClassReplayKernel.Env) : DomainClassReplayKernel.Holds ρ target :=
  DomainClassReplayKernel.accept_sound verified ρ
theorem paConsistent : ¬ DomainClassReplayKernel.Derives .pa [] .bot := DomainClassReplayKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, ((n0 = (n9 * n9)) → False)) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) = (((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8)))) → (((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) = (((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6)))) → ((((((n1 + n2) = 0) → (((n3 + n4) = 0) → False)) → False) → False) → ((((n5 + n6) = 0) → (((n7 + n8) = 0) → False)) → False)))))))))))))))))) :=
  DomainClassReplayKernel.export_negative verified DomainClassReplayKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, ((n0 = (n9 * n9)) → False)) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) = (((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8)))) → (((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) = (((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6)))) → (((((n1 + n2) = 0) ∧ ((n3 + n4) = 0)) → False) → (((n5 + n6) = 0) ∧ ((n7 + n8) = 0))))))))))))))))))) :=
  DomainClassReplayKernel.export_correct verified DomainClassReplayKernel.emptyEnv em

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
end DomainClassReplay
